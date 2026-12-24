import Allot

/-!
For a packing in a family of (r+1)-sets, a member containing an exterior
point is private. All such members of one row have the same r-set base if
at least two different exterior points occur. This does not require the
family to be closed under completing a clique.
-/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

def Uniform (r : ℕ) (F : Family α) := ∀ T ∈ F, T.card = r + 1

def Touch (r : ℕ) (X Y : Finset α) := r ≤ (X ∩ Y).card

def Separated (r : ℕ) (M : Family α) :=
  ∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → ¬ Touch r X Y

structure Maximum (r : ℕ) (F M : Family α) : Prop where
  sub : M ⊆ F
  sep : Separated r M
  bound : ∀ N ⊆ F, Separated r N → N.card ≤ M.card

def Private (r : ℕ) (M : Family α) (R T : Finset α) :=
  T ∉ M ∧ Touch r T R ∧ ∀ V ∈ M, Touch r T V → V = R

def core (M : Family α) : Finset α := M.biUnion id

noncomputable def pages (r : ℕ) (F M : Family α) (R : Finset α) : Family α := by
  classical
  exact F.filter (Private r M R)

noncomputable def tips (r : ℕ) (F M : Family α) (R : Finset α) :=
  ((pages r F M R).biUnion id) \ core M

def Covers (r : ℕ) (F C : Family α) :=
  ∀ T ∈ F, ∃ B ∈ C, B.card = r ∧ B ⊆ T

variable {F M : Family α} {R V T W : Finset α} {r : ℕ} {z : α}

theorem mem_pages : T ∈ pages r F M R ↔ T ∈ F ∧ Private r M R T := by
  classical
  exact mem_filter

theorem mem_tips : z ∈ tips r F M R ↔ (∃ T ∈ pages r F M R, z ∈ T) ∧ z ∉ core M := by
  rw [tips, mem_sdiff, mem_biUnion]
  rfl

theorem mem_core (hR : R ∈ M) : R ⊆ core M :=
  fun _ hz => mem_biUnion.mpr ⟨R,hR,hz⟩

theorem core_size (hU : Uniform r M) : (core M).card ≤ (r + 1) * M.card := by
  induction M using Finset.induction_on with
  | empty => simp [core]
  | @insert R M h ih =>
    have hR := hU R (mem_insert_self _ _)
    have hM := ih fun T hT => hU T (mem_insert_of_mem hT)
    rw [core, biUnion_insert, id_eq, card_insert_of_notMem h, Nat.mul_succ]
    have hb := card_union_le R (core M)
    unfold core at hb hM
    omega

theorem touch_symm (h : Touch r T W) : Touch r W T := by
  unfold Touch at *
  rwa [inter_comm]

theorem add_sep (hs : Separated r M) (h : ∀ V ∈ M, ¬ Touch r T V) :
    Separated r (insert T M) := by
  intro X hX0 Y hY0 hxy
  rcases mem_insert.mp hX0 with rfl | hx
  · rcases mem_insert.mp hY0 with rfl | hy
    · exact (hxy rfl).elim
    · exact h Y hy
  · rcases mem_insert.mp hY0 with rfl | hy
    · exact fun a => h X hx (touch_symm a)
    · exact hs X hx Y hy hxy

theorem owner (hM : Maximum r F M) (hT : T ∈ F) (hn : T ∉ M) :
    ∃ R ∈ M, Touch r T R := by
  by_contra! h
  have hs := add_sep hM.sep h
  have hb := hM.bound _ (insert_subset hT hM.sub) hs
  rw [card_insert_of_notMem hn] at hb
  omega

theorem pages_touch (hM : Maximum r F M) (hR : R ∈ M)
    (ht : T ∈ pages r F M R) (hw : W ∈ pages r F M R) (hne : T ≠ W) :
    Touch r T W := by
  obtain ⟨htf,htm,_,htu⟩ := mem_pages.mp ht
  obtain ⟨hwf,hwm,_,hwu⟩ := mem_pages.mp hw
  by_contra h
  have hs : Separated r (M.erase R) := fun X hx Y hy hxy =>
    hM.sep X (mem_of_mem_erase hx) Y (mem_of_mem_erase hy) hxy
  have hw' : Separated r (insert W (M.erase R)) := add_sep hs fun V hv htv =>
    (mem_erase.mp hv).1 (hwu V (mem_of_mem_erase hv) htv)
  have ht' : Separated r (insert T (insert W (M.erase R))) := by
    apply add_sep hw'
    intro V hv
    rcases mem_insert.mp hv with rfl | hv
    · exact h
    · exact fun htv => (mem_erase.mp hv).1 (htu V (mem_of_mem_erase hv) htv)
  have hb := hM.bound _ (insert_subset htf (insert_subset hwf
    (Subset.trans (erase_subset _ _) hM.sub))) ht'
  have nw : W ∉ M.erase R := fun he => hwm (mem_of_mem_erase he)
  have nt : T ∉ insert W (M.erase R) := fun he =>
    (mem_insert.mp he).elim hne (fun he' => htm (mem_of_mem_erase he'))
  rw [card_insert_of_notMem nt, card_insert_of_notMem nw, card_erase_of_mem hR] at hb
  omega

theorem exterior_base (hU : Uniform r F) (hV : V ∈ M) (hT : T ∈ F)
    (hz : z ∈ T) (he : z ∉ core M) (hv : Touch r T V) :
    T.erase z ⊆ V ∧ (T.erase z).card = r := by
  have hc : (T.erase z).card = r := by rw [card_erase_of_mem hz, hU T hT, Nat.add_sub_cancel]
  have hi : T ∩ V ⊆ T.erase z := by
    intro w hw
    obtain ⟨ha,hb⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨by rintro rfl; exact he (mem_core hV hb),ha⟩
  have eq := eq_of_subset_of_card_le hi (hc ▸ hv)
  exact ⟨eq ▸ inter_subset_right,hc⟩

theorem exterior_page (hU : Uniform r F) (hM : Maximum r F M) (hT : T ∈ F)
    (hz : z ∈ T) (he : z ∉ core M) :
    ∃ R ∈ M, T ∈ pages r F M R := by
  have hn : T ∉ M := fun hm => he (mem_core hm hz)
  obtain ⟨R,hR,ht⟩ := owner hM hT hn
  refine ⟨R,hR,mem_pages.mpr ⟨hT,hn,ht,?_⟩⟩
  intro V hV hv
  obtain ⟨hs,hc⟩ := exterior_base hU hR hT hz he ht
  have hv' := (exterior_base hU hV hT hz he hv).1
  by_contra hne
  apply hM.sep V hV R hR hne
  unfold Touch
  exact hc ▸ card_le_card (subset_inter hv' hs)

end Exterior
