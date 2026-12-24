import Leaf

/-! Any two directions include a contact with a second owner. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

def Hit (r : ℕ) (C : Family α) (T : Finset α) :=
  ∃ B ∈ C, B.card = r ∧ B ⊆ T

theorem Hit.union {C D : Family α} (h : Hit r C T) : Hit r (C ∪ D) T := by
  obtain ⟨B,hb,hs⟩ := h
  exact ⟨B,mem_union.mpr (Or.inl hb),hs⟩

theorem Hit.other {C D : Family α} (h : Hit r D T) : Hit r (C ∪ D) T := by
  rw [union_comm]
  exact h.union

theorem Hit.extra {C : Family α} (h : Hit r C T) (B : Finset α) :
    Hit r (insert B C) T := by
  obtain ⟨A,ha,hs⟩ := h
  exact ⟨A,mem_insert_of_mem ha,hs⟩

theorem Hit.label {C : Family α} (hc : R.card = r) (ht : R ⊆ T) :
    Hit r (insert R C) T :=
  ⟨R,mem_insert_self _ _,hc,ht⟩

theorem leave_two (hr : R.card = r+1) (h3 : 3 ≤ r)
    (ha : a ∈ R) (hb : b ∈ R) (hne : a ≠ b) :
    ∃ C : Family α, C.card < r ∧
      ∀ T : Finset α, T.card = r+1 → Touch r T R →
        Hit r C T ∨ Drops R a T ∨ Drops R b T := by
  let D := (R.erase a).erase b
  let C := D.image (fun d => R.erase d)
  have hc : D.card = r - 1 := by
    have hb' : b ∈ R.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
    unfold D
    rw [card_erase_of_mem hb',card_erase_of_mem ha,hr,Nat.add_sub_cancel]
  have pay (d : α) (hd : d ∈ D) (T : Finset α) (ht : R.erase d ⊆ T) : Hit r C T := by
    refine ⟨R.erase d,mem_image_of_mem (fun d => R.erase d) hd,?_,ht⟩
    rw [card_erase_of_mem (mem_of_mem_erase (mem_of_mem_erase hd)),hr,Nat.add_sub_cancel]
  refine ⟨C,lt_of_le_of_lt card_image_le (by omega),?_⟩
  intro T ht htr
  by_cases e : T = R
  · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
    exact Or.inl (pay d hd T (e.symm ▸ erase_subset d R))
  obtain ⟨d,hd,hdt,hsub⟩ := missing_point hr ht htr e
  by_cases h : d = a
  · subst d
    exact Or.inr (Or.inl ⟨hdt,hsub⟩)
  by_cases j : d = b
  · subst d
    exact Or.inr (Or.inr ⟨hdt,hsub⟩)
  exact Or.inl (pay d (mem_erase.mpr ⟨j,mem_erase.mpr ⟨h,hd⟩⟩) T hsub)

theorem second_owner (h : Minimal r F M ℓ) (h3 : 3 ≤ r) (hR : R ∈ M)
    (ha : a ∈ R) (hb : b ∈ R) (hne : a ≠ b) :
    ∃ T ∈ F, (Drops R a T ∨ Drops R b T) ∧ Touch r T R ∧
      ∃ V ∈ M, V ≠ R ∧ Touch r T V := by
  have hr := h.unif R (h.pack.sub hR)
  obtain ⟨C,hc,pay⟩ := leave_two hr h3 ha hb hne
  by_contra hn
  let g := fun T => T ∈ F ∧ (Drops R a T ∨ Drops R b T) ∧ Touch r T R
  have hp (T) (ht : g T) : T ∈ pages r F M R := by
    have he : T ≠ R := by
      intro e
      rcases ht.2.1 with h | h
      · exact h.1 (e.symm ▸ ha)
      · exact h.1 (e.symm ▸ hb)
    refine mem_pages.mpr ⟨ht.1,fun hm => h.pack.sep T hm R hR he ht.2.2,ht.2.2,?_⟩
    intro V hv hi
    by_contra ne
    exact hn ⟨T,ht.1,ht.2.1,ht.2.2,V,hv,ne,hi⟩
  obtain ⟨B,hb',hit⟩ := common_label hr ha hb hne g (fun T ht => h.unif T ht.1)
    (fun _ ht => ht.2.1) (by
      intro T ht V hv
      by_cases e : T = V
      · subst V
        exact self_touch h.unif ht.1
      exact pages_touch h.pack hR (hp T ht) (hp V hv) e)
  apply block h (singleton_subset_iff.mpr hR) (singleton_nonempty R) (insert B C)
  · rw [card_singleton,Nat.mul_one]
    exact (card_insert_le _ _).trans hc
  intro T ht V hv hi
  rw [mem_singleton.mp hv] at hi
  rcases pay T (h.unif T ht) hi with k | k
  · exact k.extra B
  exact Hit.label hb' (hit T ⟨ht,k,hi⟩)

end Exterior
