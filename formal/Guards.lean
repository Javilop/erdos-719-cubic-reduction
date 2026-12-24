import Last

/-! Face arithmetic and exchanges on the last two rows. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

variable {x u v y : α}

/-- Omitting one specified point forces the entire complementary face. -/
theorem keeps (ht : T.card = r+1) (hi : Touch r T V)
    (hx : x ∈ T) (hn : x ∉ V) : T.erase x ⊆ V := by
  intro u hu
  obtain ⟨hne,hut⟩ := mem_erase.mp hu
  exact hits_either ht hi hut hx hn hne

theorem share (ht : T.card = r+1) (hx : x ∈ T)
    (hP : T.erase x ⊆ P) (hQ : T.erase x ⊆ Q) : Touch r P Q := by
  have he : (T.erase x).card = r := by rw [card_erase_of_mem hx,ht,Nat.add_sub_cancel]
  exact he.ge.trans (card_le_card (subset_inter hP hQ))

theorem miss_face (ht : T.card = r+1) (hx : x ∈ T) : (T.erase x).card = r := by
  rw [card_erase_of_mem hx,ht,Nat.add_sub_cancel]

/-- Three mutually compatible sets cannot replace two packed rows. -/
theorem two_conflict (h : Minimal r F M ℓ) (hR : R ∈ M) (hV : V ∈ M) (hne : R ≠ V)
    (ht : T ∈ F) (ho : ∀ X ∈ M, Touch r T X → X = R ∨ X = V)
    (hp : P ∈ pages r F M R) (hq : Q ∈ pages r F M V)
    (hpt : ¬ Touch r P T) (hqt : ¬ Touch r Q T) : Touch r P Q := by
  have htm : T ∉ M := by
    intro ht'
    rcases ho T ht' (self_touch h.unif ht) with he | he
    · exact hpt (he.symm ▸ (mem_pages.mp hp).2.2.1)
    exact hqt (he.symm ▸ (mem_pages.mp hq).2.2.1)
  have he (X Y : Finset α) (hx : X ∈ F) (hn : ¬ Touch r X Y) : X ≠ Y := by
    rintro rfl
    exact hn (self_touch h.unif hx)
  obtain ⟨hpf,hpm,_,hpo⟩ := mem_pages.mp hp
  obtain ⟨hqf,hqm,_,hqo⟩ := mem_pages.mp hq
  let L := (M.erase R).erase V
  have hl : L ⊆ M := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have away (X) (hx : X ∈ L) : X ≠ R ∧ X ≠ V :=
    ⟨(mem_erase.mp (mem_of_mem_erase hx)).1,(mem_erase.mp hx).1⟩
  have sep : Separated r L := fun A ha B hb => h.pack.sep A (hl ha) B (hl hb)
  have team := add_sep (T := T) sep (by
    intro X hx hi
    exact (ho _ (hl hx) hi).elim (away X hx).1 (away X hx).2)
  have step := add_sep (T := Q) team (by
    intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hqt
    exact fun hi => (away X hx).2 (hqo X (hl hx) hi))
  by_contra hn
  have final := add_sep (T := P) step (by
    intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hn
    rcases mem_insert.mp hx with rfl | hx
    · exact hpt
    exact fun hi => (away X hx).1 (hpo X (hl hx) hi))
  have hb := h.pack.bound _ (insert_subset hpf (insert_subset hqf
    (insert_subset ht (Subset.trans hl h.pack.sub)))) final
  have nt : T ∉ L := fun hx => htm (hl hx)
  have nq : Q ∉ insert T L := by simp [he _ _ hqf hqt,show Q ∉ L from fun hx => hqm (hl hx)]
  have np : P ∉ insert Q (insert T L) := by
    simp [he _ _ hpf hn,he _ _ hpf hpt,show P ∉ L from fun hx => hpm (hl hx)]
  rw [card_insert_of_notMem np,card_insert_of_notMem nq,card_insert_of_notMem nt] at hb
  have hv := mem_erase.mpr ⟨hne.symm,hV⟩
  unfold L at hb
  rw [card_erase_of_mem hv,card_erase_of_mem hR] at hb
  omega

end Exterior
