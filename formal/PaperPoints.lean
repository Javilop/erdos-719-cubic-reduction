import PointAudit

/-! A reader's check of the point clauses in the four-set case.
We use literal common triples, private members and triple covers below. -/
namespace PaperPoints
open Finset
variable {α : Type*} [DecidableEq α]

def touch (X Y : Finset α) : Prop :=
  ∃ B : Finset α, B.card = 3 ∧ B ⊆ X ∧ B ⊆ Y

def avoids (M : Finset (Finset α)) : Prop :=
  ∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → ¬ touch X Y

def maximum (F M : Finset (Finset α)) : Prop :=
  M ⊆ F ∧ avoids M ∧ ∀ N ⊆ F, avoids N → N.card ≤ M.card

noncomputable def weakRows (F M : Finset (Finset α)) : ℕ := by
  classical
  exact (M.filter fun R =>
    (F.filter fun T => T ∉ M ∧ touch T R ∧ ∀ V ∈ M, V ≠ R → ¬ touch T V).card ≤ 1).card

def violation (F M : Finset (Finset α)) : Prop :=
  ∀ D : Finset (Finset α), (∀ B ∈ D, B.card = 3) →
    (∀ T ∈ F, ∃ B ∈ D, B ⊆ T) → 3 * M.card < D.card

theorem touch_iff (X Y : Finset α) : touch X Y ↔ 3 ≤ (X ∩ Y).card := by
  rw [le_card_iff_exists_subset_card]
  constructor
  · rintro ⟨B,h,hx,hy⟩
    exact ⟨B,subset_inter hx hy,h⟩
  · rintro ⟨B,h,hb⟩
    exact ⟨B,hb,Subset.trans h inter_subset_left,Subset.trans h inter_subset_right⟩

variable {F M : Finset (Finset α)} {ℓ : ℕ}

theorem maximum_iff : maximum F M ↔ PointAudit.Pack 3 F M := by
  simp only [maximum, avoids, touch_iff, not_le, PointAudit.Pack]

theorem weakRows_eq : weakRows F M = PointAudit.weak 3 F M := by
  classical
  have count_match (R : Finset α) :
      (F.filter fun T => T ∉ M ∧ touch T R ∧ ∀ V ∈ M, V ≠ R → ¬ touch T V).card
        = PointAudit.count 3 F M R := by
    unfold PointAudit.count
    apply congrArg Finset.card
    ext T
    simp only [mem_filter, touch_iff, not_le]
  unfold weakRows PointAudit.weak
  apply congrArg Finset.card
  ext R
  simp only [mem_filter, count_match]

omit [DecidableEq α] in
theorem violation_iff : violation F M ↔ ¬ PointAudit.Budget 3 F (3 * M.card) := by
  constructor
  · rintro h ⟨D,hd,ht,hc⟩
    exact (Nat.not_lt_of_ge hd) (h D ht hc)
  · intro h D ht hc
    exact lt_of_not_ge (fun hd => h ⟨D,hd,ht,hc⟩)

/-- Theorem A, restricted, in subfamily form. This gives the point clause of
Theorem 1 with 3m, without asserting a bound on the packing number in terms of ℓ. -/
theorem restricted (hu : ∀ T ∈ F, T.card = 4) (hm : maximum F M)
    (hw : weakRows F M ≤ ℓ) (hf : violation F M) :
    ∃ H ⊆ F, ∃ N : Finset (Finset α), maximum H N ∧ weakRows H N ≤ ℓ ∧
      violation H N ∧ N.card ≤ M.card ∧ (H.biUnion id).card ≤ 3 * N.card := by
  simp only [maximum_iff, weakRows_eq, violation_iff] at hm hw hf ⊢
  exact PointAudit.three hu hm hw hf

/-- Theorem A, unrestricted. No bound on weak rows is preserved here. -/
theorem unrestricted (hu : ∀ T ∈ F, T.card = 4) (hm : maximum F M)
    (hf : violation F M) :
    ∃ H ⊆ F, ∃ N : Finset (Finset α), maximum H N ∧
      violation H N ∧ N.card ≤ M.card ∧ (H.biUnion id).card ≤ 2 * N.card := by
  simp only [maximum_iff, violation_iff] at hm hf ⊢
  exact PointAudit.two hu hm hf

end PaperPoints

#print axioms PaperPoints.restricted
#print axioms PaperPoints.unrestricted
