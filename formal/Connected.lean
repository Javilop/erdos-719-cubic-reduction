import Minimum

/-!
A minimum counterexample cannot split across a cut of the packing.
Growing one row at a time therefore costs at most two new points per row
after the first.
-/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]
variable {F M W : Family α} {U V T : Finset α} {r ℓ : ℕ}

theorem extend_two (hu : U ∈ W) (ht : T.card = r + 1)
    (hx : Touch r T U) (hy : Touch r T V) (hv : V.card = r + 1) :
    (core (insert V W)).card ≤ (core W).card + 2 := by
  have ha := card_le_card (show (T ∩ U) ∪ (T ∩ V) ⊆ T from
    union_subset inter_subset_left inter_subset_left)
  have hb : (T ∩ U) ∩ (T ∩ V) ⊆ V ∩ core W := by
    intro w hw
    obtain ⟨hl,hr⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨(mem_inter.mp hr).2,mem_core hu (mem_inter.mp hl).2⟩
  have hc := card_le_card hb
  have h₁ := card_union_add_card_inter (T ∩ U) (T ∩ V)
  have h₂ := card_union_add_card_inter V (core W)
  have he : core (insert V W) = V ∪ core W := by rw [core,biUnion_insert]; rfl
  unfold Touch at hx hy
  rw [he]
  omega

theorem connected_size (h : Minimal r F M ℓ) (hr : 0 < r) :
    (core M).card + 1 ≤ 2 * M.card + r := by
  let G := M.powerset.filter fun W => (core W).card + 1 ≤ 2 * W.card + r
  have hn : (∅ : Family α) ∈ G := by
    apply mem_filter.mpr
    exact ⟨by simp,by simpa [core] using (show 1 ≤ r by omega)⟩
  obtain ⟨W,hw,hmax⟩ := G.exists_max_image card ⟨∅,hn⟩
  obtain ⟨hm,hc⟩ := mem_filter.mp hw
  have hs := mem_powerset.mp hm
  by_cases he : M \ W = ∅
  · have hmw : M ⊆ W := by
      intro i hi
      by_contra ht
      have hh := mem_sdiff.mpr ⟨hi,ht⟩
      rw [he] at hh
      exact notMem_empty _ hh
    rwa [Subset.antisymm hmw hs]
  have hx := nonempty_iff_ne_empty.mpr he
  have improve (V : Finset α) (hv : V ∈ M \ W)
      (hg : (core (insert V W)).card + 1 ≤ 2 * (insert V W).card + r) : False := by
    have hg' : insert V W ∈ G := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hv).1 hs),hg⟩
    have hk := hmax _ hg'
    rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at hk
    omega
  by_cases hne : W.Nonempty
  · obtain ⟨T,ht,U,hu,V,hv,h1,h2⟩ := cut_crossing h hs hne hx
    have hv' := h.unif _ (h.pack.sub (mem_sdiff.mp hv).1)
    have hstep := extend_two hu (h.unif T ht) h1 h2 hv'
    refine (improve V hv ?_).elim
    rw [card_insert_of_notMem (mem_sdiff.mp hv).2]
    omega
  · obtain ⟨V,hv⟩ := hx
    have hv' := h.unif _ (h.pack.sub (mem_sdiff.mp hv).1)
    refine (improve V hv ?_).elim
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp [core,hv',Nat.add_comm]
    omega

end Exterior
