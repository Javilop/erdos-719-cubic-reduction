import Reach

/-!
Interface check. The statements below use point sets, intersection sizes,
a literal filter of rows and raw cover budgets. No predicates from the
proof development occur in the public statements.
-/

namespace PointAudit
open Finset
variable {α : Type*} [DecidableEq α]

def Pack (r : ℕ) (F M : Finset (Finset α)) :=
  M ⊆ F ∧ (∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → (X ∩ Y).card < r) ∧
  ∀ N ⊆ F, (∀ X ∈ N, ∀ Y ∈ N, X ≠ Y → (X ∩ Y).card < r) → N.card ≤ M.card

def Budget (r : ℕ) (F : Finset (Finset α)) (k : ℕ) :=
  ∃ D : Finset (Finset α), D.card ≤ k ∧ (∀ B ∈ D, B.card = r) ∧ ∀ T ∈ F, ∃ B ∈ D, B ⊆ T

noncomputable def count (r : ℕ) (F M : Finset (Finset α)) (R : Finset α) := by
  classical
  exact (F.filter fun T => T ∉ M ∧ r ≤ (T ∩ R).card ∧
    ∀ V ∈ M, V ≠ R → (T ∩ V).card < r).card

noncomputable def weak (r : ℕ) (F M : Finset (Finset α)) :=
  (M.filter fun R => count r F M R ≤ 1).card

variable {F M : Finset (Finset α)} {r k ℓ : ℕ}

open Exterior

theorem pack_iff : Pack r F M ↔ Maximum r F M := by
  have he (N : Family α) :
      (∀ X ∈ N, ∀ Y ∈ N, X ≠ Y → (X ∩ Y).card < r) ↔ Separated r N := by
    simp only [Separated, Touch, not_le]
  constructor
  · rintro ⟨hs,hp,hn⟩
    exact ⟨hs,(he _).mp hp,fun N h h' => hn N h ((he _).mpr h')⟩
  · rintro ⟨hs,hp,hn⟩
    exact ⟨hs,(he _).mpr hp,fun N h h' => hn N h ((he _).mp h')⟩

omit [DecidableEq α] in
theorem budget_iff : Budget r F k ↔ AtMost r F k := by
  constructor
  · rintro ⟨D,hd,hc,h⟩
    refine ⟨D,hd,?_⟩
    intro T ht
    obtain ⟨B,hb,hs⟩ := h T ht
    exact ⟨B,hb,hc _ hb,hs⟩
  · rintro ⟨D,hd,h⟩
    refine ⟨D.filter (fun B => B.card = r), (card_filter_le _ _).trans hd,
      fun _ hh => (mem_filter.mp hh).2,?_⟩
    intro T ht
    obtain ⟨B,hb,hc,hs⟩ := h T ht
    exact ⟨B,mem_filter.mpr ⟨hb,hc⟩,hs⟩

theorem count_eq (R : Finset α) : count r F M R = (pages r F M R).card := by
  classical
  unfold count
  congr 1
  ext T
  rw [mem_pages,mem_filter]
  constructor
  · rintro ⟨ht,hn,hi,h⟩
    exact ⟨ht,hn,hi,fun V hv hm => by
      by_contra he
      exact Nat.not_lt_of_ge hm (h V hv he)⟩
  · rintro ⟨ht,hn,hi,h⟩
    exact ⟨ht,hn,hi,fun V hv he => Nat.lt_of_not_ge (fun hm => he (h V hv hm))⟩

theorem weak_iff : weak r F M ≤ ℓ ↔ FewWeak r F M ℓ := by
  unfold weak
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    intro R hr hn
    by_contra hh
    exact hn (mem_filter.mpr ⟨hr,by rw [count_eq]; omega⟩)
  · rintro ⟨X,hx,h⟩
    apply le_trans _ hx
    apply card_le_card
    intro R hr
    obtain ⟨hm,hw⟩ := mem_filter.mp hr
    rw [count_eq] at hw
    by_contra hn
    have := h R hm hn
    omega

end PointAudit
