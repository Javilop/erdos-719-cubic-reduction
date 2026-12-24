import PairLocal

/-! A connected order and the last two rows. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

theorem prefix_exists (h : Minimal r F M ℓ) (h3 : 3 ≤ r) (k : ℕ) (hk : k ≤ M.card) :
    ∃ W ⊆ M, W.card = k ∧ (core W).card + 1 ≤ 2*k+r := by
  induction k with
  | zero =>
    exact ⟨∅,empty_subset _,card_empty,by simp [core]; omega⟩
  | succ k ih =>
    obtain ⟨W,hw,he,hb⟩ := ih (by omega)
    have hdiff := card_sdiff_add_card_eq_card hw
    have hex := card_pos.mp (show 0 < (M \ W).card by omega)
    by_cases hne : W.Nonempty
    · obtain ⟨T,ht,U,hu,V,hv,h1,h2⟩ := cut_crossing h hw hne hex
      have hv' := h.unif _ (h.pack.sub (mem_sdiff.mp hv).1)
      have hstep := extend_two hu (h.unif T ht) h1 h2 hv'
      refine ⟨insert V W,insert_subset (mem_sdiff.mp hv).1 hw,?_,by omega⟩
      rw [card_insert_of_notMem (mem_sdiff.mp hv).2,he]
    obtain ⟨V,hv⟩ := hex
    have hv' := h.unif _ (h.pack.sub (mem_sdiff.mp hv).1)
    refine ⟨insert V W,insert_subset (mem_sdiff.mp hv).1 hw,?_,?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hv).2,he]
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp [core,hv']
    omega

theorem packed_points (h : Minimal r F M ℓ) (h3 : 3 ≤ r) :
    (core M).card + 3 ≤ 2 * M.card + r := by
  by_cases hg : 1 < M.card
  · obtain ⟨W,hw,he,hb⟩ := prefix_exists h h3 (M.card-2) (by omega)
    have hh := card_sdiff_add_card_eq_card hw
    have hx : (M \ W).card = 2 := by omega
    obtain ⟨R,V,hrv,eq⟩ := card_eq_two.mp hx
    have hm : M = insert R (insert V W) := by
      calc
        M = (M \ W) ∪ W := (sdiff_union_of_subset hw).symm
        _ = _ := by rw [eq];simp
    have hr : R ∈ M := by rw [hm];simp
    have hv : V ∈ M := by rw [hm];simp
    have hs : ∀ U ∈ M, U ≠ R → U ≠ V → U ⊆ core W := by
      intro U hu hu' hu''
      rw [hm] at hu
      exact mem_core ((mem_insert.mp ((mem_insert.mp hu).resolve_left hu')).resolve_left hu'')
    have h2 := pair_local h h3 hr hv hrv hs
    have hi : core M \ core W ⊆ (R ∪ V) \ core W := by
      intro w hw'
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hw'
      obtain ⟨X,hX,k⟩ := mem_biUnion.mp h₁
      apply mem_sdiff.mpr
      refine ⟨?_,h₂⟩
      rw [hm] at hX
      rcases mem_insert.mp hX with rfl | hX
      · exact mem_union.mpr (Or.inl k)
      rcases mem_insert.mp hX with rfl | hX
      · exact mem_union.mpr (Or.inr k)
      exact (h₂ (mem_core hX k)).elim
    have h1 := (card_le_card hi).trans h2
    have h0 : (core M).card ≤ (core M \ core W).card + (core W).card :=
      card_le_card_sdiff_add_card
    omega
  by_cases em : M = ∅
  · rw [em]
    simp [core]
    omega
  obtain ⟨R,hr⟩ := nonempty_iff_ne_empty.mpr em
  have hc := one_new (W := ∅) h h3 hr (by
    intro V hv hn
    exact (hg (one_lt_card.mpr ⟨V,hv,R,hr,hn⟩)).elim)
  simp [core,h.unif R (h.pack.sub hr)] at hc
  omega

theorem restricted_points (h : Minimal r F M ℓ) (h3 : 3 ≤ r) :
    (core F).card + 3 ≤ 3 * M.card + r := by
  have h₁ := packed_points h h3
  have h₂ := exterior_size h (by omega)
  have h₃ : (core F).card ≤ (core F \ core M).card + (core M).card :=
    card_le_card_sdiff_add_card
  omega

theorem all_points {m : ℕ} (h : Critical r F m) (hr : 3 ≤ r)
    (hp : Maximum r F M) (hc : M.card = m) :
    (core F).card + 3 ≤ 2 * m + r := by
  obtain ⟨N,hn⟩ := best_exists hp
  rw [hc] at hn
  have hb := packed_points (critical_minimum h hn.pack hn.size) hr
  have hs := card_le_card (spanning h hr hn)
  rw [hn.size] at hb
  omega

end Exterior
