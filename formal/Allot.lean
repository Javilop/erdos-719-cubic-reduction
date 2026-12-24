import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
Select at most t exterior points per row on average.  An exceptional
subfamily retains every point, and the remaining rows get t different
representatives each, disjoint from all points of the exceptional rows.
-/

namespace Exterior
open Finset
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

theorem splitBudget (M : Finset ι) (L : ι → Finset α) (t : ℕ) :
    ∃ S ⊆ M, (S.biUnion L).card ≤ t * S.card ∧
      ∀ U ⊆ M \ S, t * U.card ≤ (U.biUnion L \ S.biUnion L).card := by
  let cost := fun T : Finset ι => (T.biUnion L).card + t * (M.card - T.card)
  obtain ⟨S, hSM, hmin⟩ := M.powerset.exists_min_image cost ⟨∅, by simp⟩
  have hs := mem_powerset.mp hSM
  have sc := card_le_card hs
  refine ⟨S, hs, ?_, ?_⟩
  · have h := hmin ∅ (by simp)
    simp [cost] at h
    have eq := Nat.mul_sub t M.card S.card
    have le := Nat.mul_le_mul_left t sc
    omega
  · intro U hu
    have hud : Disjoint U S :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hu h)).2 h'
    have hsub : U ∪ S ⊆ M :=
      union_subset (fun _ h => (mem_sdiff.mp (hu h)).1) hs
    have h := hmin (U ∪ S) (mem_powerset.mpr hsub)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hud] at hc
    simp only [cost, union_biUnion, card_union_of_disjoint hud,
      ← card_sdiff_add_card (U.biUnion L) (S.biUnion L)] at h
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_add] at h
    have le := Nat.mul_le_mul_left t hc
    rw [Nat.mul_add] at le
    omega

theorem allot (M : Finset ι) (L : ι → Finset α) (t : ℕ) :
    ∃ S ⊆ M, (S.biUnion L).card ≤ t * S.card ∧
      ∃ f : ↥(M \ S) × Fin t → α, Function.Injective f ∧
        ∀ x, f x ∈ L x.1.val \ S.biUnion L := by
  obtain ⟨S, hs, hbudget, hd⟩ := splitBudget M L t
  refine ⟨S,hs,hbudget,?_⟩
  apply (all_card_le_biUnion_card_iff_existsInjective'
    (fun x : ↥(M \ S) × Fin t => L x.1.val \ S.biUnion L)).mp
  intro T
  let R := T.image Prod.fst
  let U := R.image Subtype.val
  have hu : U ⊆ M \ S := by
    intro i hi
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    exact r.property
  have htu : T ⊆ R ×ˢ (univ : Finset (Fin t)) := by
    intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
  calc
    T.card ≤ (R ×ˢ (univ : Finset (Fin t))).card := card_le_card htu
    _ = t * U.card := by
      rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
      unfold U
      rw [card_image_of_injective _ Subtype.val_injective]
    _ ≤ (U.biUnion L \ S.biUnion L).card := hd U hu
    _ ≤ _ := by
      apply card_le_card
      intro z hz
      obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
      obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      exact mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨hzi, hn⟩⟩

end Exterior
