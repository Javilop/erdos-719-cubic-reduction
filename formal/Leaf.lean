import Reach

/-!
For a set of packed rows, all their contacts cost more than r faces per
row in a minimum violation, even with a bound on weak rows.
-/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

theorem block (h : Minimal r F M ℓ)
    (hw : W ⊆ M) (hn : W.Nonempty) (C : Family α) (hb : C.card ≤ r * W.card)
    (cover : ∀ T ∈ F, ∀ V ∈ W, Touch r T V → ∃ B ∈ C, B.card = r ∧ B ⊆ T) : False := by
  have he : (M \ W).card + W.card = M.card := card_sdiff_add_card_eq_card hw
  have hj := card_pos.mpr hn
  obtain ⟨D,hd,hcover⟩ := h.smaller _ (fun _ ht => (mem_avoiding.mp ht).1) _
    (show (M \ W).card < M.card by omega) (avoid_max h.unif h.pack hw)
    (avoid_few h.few hw)
  apply h.fails
  refine ⟨D ∪ C,?_,?_⟩
  · have hsize := (card_union_le D C).trans (Nat.add_le_add hd hb)
    rwa [← Nat.mul_add,he] at hsize
  intro T ht
  by_cases hv : ∃ V ∈ W, Touch r T V
  · obtain ⟨V,hv,hv'⟩ := hv
    obtain ⟨B,hbc,hh⟩ := cover T ht V hv hv'
    exact ⟨B,mem_union.mpr (Or.inr hbc),hh⟩
  · have ha : T ∈ avoiding r F W :=
      mem_avoiding.mpr ⟨ht,fun V hu he' => hv ⟨V,hu,he'⟩⟩
    obtain ⟨B,hbd,hh⟩ := hcover T ha
    exact ⟨B,mem_union.mpr (Or.inl hbd),hh⟩

/-- A touching set differing from a row in the point a. -/
def Drops (R : Finset α) (a : α) (T : Finset α) := a ∉ T ∧ R.erase a ⊆ T

theorem Drops.rep (h : Drops R a T) (hr : R.card = r+1)
    (ht : T.card = r+1) (ha : a ∈ R) :
    ∃ z, z ∉ R ∧ T = insert z (R.erase a) := by
  have hn : ¬ T ⊆ R := fun hs =>
    h.1 ((eq_of_subset_of_card_le hs (by omega)) ▸ ha)
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
  refine ⟨z,hz', (eq_of_subset_of_card_le (insert_subset hz h.2) ?_).symm⟩
  rw [card_insert_of_notMem (fun x => hz' (mem_of_mem_erase x)),card_erase_of_mem ha,ht,hr]; omega

theorem two_drop (hp : Drops R a P) (hq : Drops R b Q)
    (hr : R.card = r+1) (ht : P.card = r+1) (hu : Q.card = r+1)
    (ha : a ∈ R) (hb : b ∈ R) (hne : a ≠ b) (hi : Touch r P Q) :
    ∃ z, z ∉ R ∧ P = insert z (R.erase a) ∧ Q = insert z (R.erase b) := by
  obtain ⟨z,hz,hp'⟩ := hp.rep hr ht ha
  obtain ⟨w,hw,hq'⟩ := hq.rep hr hu hb
  refine ⟨z,hz,hp',?_⟩
  by_cases e : z = w
  · rwa [e]
  have hb' : b ∈ R.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
  have hc : P ∩ Q ⊆ (R.erase a).erase b := by
    intro x hx
    obtain ⟨hxp,hxq⟩ := mem_inter.mp hx
    refine mem_erase.mpr ⟨by rintro rfl; exact hq.1 hxq,?_⟩
    rw [hp'] at hxp
    rcases mem_insert.mp hxp with e' | h
    · rw [e',hq'] at hxq
      exact ((mem_insert.mp hxq).elim e (fun he => hz (mem_of_mem_erase he))).elim
    · exact h
  have h := le_trans hi (card_le_card hc)
  rw [card_erase_of_mem hb',card_erase_of_mem ha] at h
  have := card_pos.mpr ⟨b,hb'⟩
  rw [card_erase_of_mem ha] at this
  omega


theorem common_label (hr : R.card = r+1) (ha : a ∈ R) (hb : b ∈ R) (hne : a ≠ b)
    (g : Finset α → Prop) (hg : ∀ T, g T → T.card = r+1)
    (hp : ∀ T, g T → Drops R a T ∨ Drops R b T)
    (hx : ∀ T, g T → ∀ V, g V → Touch r T V) :
    ∃ B : Finset α, B.card = r ∧ ∀ T, g T → B ⊆ T := by
  by_cases e : ∃ T, g T ∧ Drops R a T
  · obtain ⟨P,hP,hpa⟩ := e
    by_cases f : ∃ T, g T ∧ Drops R b T
    · obtain ⟨Q,hQ,hqb⟩ := f
      have uniq (P T Q : Finset α) (hP : g P) (hT : g T) (hQ : g Q) (a b : α)
          (ha : a ∈ R) (hb : b ∈ R) (hne : a ≠ b) (hpa : Drops R a P)
          (hta : Drops R a T) (hqb : Drops R b Q) : P = T := by
        obtain ⟨z,_,hzP,hzQ⟩ := two_drop hpa hqb hr (hg P hP) (hg Q hQ)
          ha hb hne (hx P hP Q hQ)
        obtain ⟨w,hw,hwT,hwQ⟩ := two_drop hta hqb hr (hg T hT) (hg Q hQ)
          ha hb hne (hx T hT Q hQ)
        have h : w ∈ insert z (R.erase b) := by rw [← hzQ,hwQ]; exact mem_insert_self _ _
        have he := (mem_insert.mp h).resolve_right (fun k => hw (mem_of_mem_erase k))
        rw [hwT,hzP,he]
      refine ⟨P ∩ Q,?_,?_⟩
      · have hv := hx P hP Q hQ
        have hh : P ∩ Q ⊆ P.erase b := by
          intro w hw
          exact mem_erase.mpr ⟨by rintro rfl; exact hqb.1 (mem_inter.mp hw).2,(mem_inter.mp hw).1⟩
        have hbp := hpa.2 (mem_erase.mpr ⟨hne.symm,hb⟩)
        apply le_antisymm _ hv
        exact (card_le_card hh).trans (by rw [card_erase_of_mem hbp,hg _ hP,Nat.add_sub_cancel])
      intro T hT
      rcases hp T hT with h | h
      · rw [← uniq P T Q hP hT hQ a b ha hb hne hpa h hqb]
        exact inter_subset_left
      · rw [← uniq Q T P hQ hT hP b a hb ha hne.symm hqb h hpa]
        exact inter_subset_right
    · refine ⟨R.erase a,by rw [card_erase_of_mem ha,hr,Nat.add_sub_cancel],?_⟩
      intro T ht
      exact ((hp T ht).resolve_right (fun h => f ⟨T,ht,h⟩)).2
  · refine ⟨R.erase b,by rw [card_erase_of_mem hb,hr,Nat.add_sub_cancel],?_⟩
    intro T ht
    exact ((hp T ht).resolve_left (fun h => e ⟨T,ht,h⟩)).2

end Exterior
