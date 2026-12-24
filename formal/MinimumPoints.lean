import DeleteTip
import Connected

/-! A sharper point bound for a minimum violation, including the weak-row constraint. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M : Family α} {r ℓ : ℕ}

theorem exterior_size (h : Minimal r F M ℓ) (hr : 0 < r) :
    (core F \ core M).card ≤ M.card := by
  by_contra! htip
  obtain ⟨P,h2,i,hs⟩ := safe_plan h.unif h.pack htip
  have he : (M.erase i.1.val).card + 1 = M.card := card_erase_add_one (P.row i)
  have hsmall := h.smaller _ (P.rest_sub i) _
    (show (M.erase i.1.val).card < M.card by omega)
    (P.rest_max i h.unif h.pack) (P.no_new_weak i h.unif h.pack h2 hs h.few)
  obtain ⟨C,hc,hcover⟩ := hsmall
  have hk : Uniform r P.kept := fun W hw => h.unif W (P.kept_sub hw)
  obtain ⟨D,hd,hc'⟩ := lift_cover hk (P.unique h.unif) (P.proxy_one h.unif h.pack h2)
    (P.pay_base i h.unif C hcover)
  apply h.fails
  refine ⟨D,?_,hc'⟩
  have ht := hd.trans (card_insert_le _ _)
  have heq := congrArg (fun x => r * x) he
  rw [Nat.mul_succ] at heq
  omega

theorem point_bound (h : Minimal r F M ℓ) (hr : 0 < r) :
    (core F).card + 1 ≤ 3 * M.card + r := by
  have h₁ := connected_size h hr
  have h₂ := exterior_size h hr
  have h₃ : (core F).card ≤ (core F \ core M).card + (core M).card :=
    card_le_card_sdiff_add_card
  omega

theorem minimum_exists (hu : Uniform r F) (hp : Maximum r F M) (hf : FewWeak r F M ℓ)
    (hbad : ¬ AtMost r F (r * M.card)) :
    ∃ H ⊆ F, ∃ N : Family α, N.card ≤ M.card ∧ Minimal r H N ℓ := by
  classical
  let G := (F.powerset ×ˢ F.powerset).filter fun d =>
    Maximum r d.1 d.2 ∧ FewWeak r d.1 d.2 ℓ ∧ ¬ AtMost r d.1 (r * d.2.card)
  have hg : (F,M) ∈ G :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr Subset.rfl,
      mem_powerset.mpr hp.sub⟩,hp,hf,hbad⟩
  obtain ⟨⟨H,N⟩,he,hmin⟩ := G.exists_min_image (fun d => d.2.card) ⟨_,hg⟩
  obtain ⟨hx,hm,hw,hn⟩ := mem_filter.mp he
  have hs : H ⊆ F := mem_powerset.mp (mem_product.mp hx).1
  refine ⟨H,hs,N,hmin _ hg,fun T ht => hu T (hs ht),hm,hw,hn,?_⟩
  intro K hk L hl hp' hf'
  by_contra h
  have hsub := Subset.trans hk hs
  have hmem : (K,L) ∈ G :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hsub,
      mem_powerset.mpr (Subset.trans hp'.sub hsub)⟩,hp',hf',h⟩
  exact (not_lt_of_ge (hmin _ hmem)) hl

theorem smaller_example (hu : Uniform r F) (hp : Maximum r F M) (hf : FewWeak r F M ℓ)
    (hr : 0 < r) (hbad : ¬ AtMost r F (r * M.card)) :
    ∃ H ⊆ F, ∃ N : Family α, Maximum r H N ∧ FewWeak r H N ℓ ∧
      ¬ AtMost r H (r * N.card) ∧ N.card ≤ M.card ∧ (core H).card + 1 ≤ 3 * N.card + r := by
  obtain ⟨H,hs,N,hc,h⟩ := minimum_exists hu hp hf hbad
  exact ⟨H,hs,N,h.pack,h.few,h.fails,hc,point_bound h hr⟩

theorem three_plus_two (hu : Uniform 3 F) (hp : Maximum 3 F M) (hf : FewWeak 3 F M ℓ)
    (hbad : ¬ AtMost 3 F (3 * M.card)) :
    ∃ H ⊆ F, ∃ N : Family α, Maximum 3 H N ∧ FewWeak 3 H N ℓ ∧
      ¬ AtMost 3 H (3 * N.card) ∧ N.card ≤ M.card ∧ (core H).card ≤ 3 * N.card + 2 := by
  obtain ⟨H,hs,N,hc,h⟩ := minimum_exists hu hp hf hbad
  have := point_bound h (by decide)
  exact ⟨H,hs,N,h.pack,h.few,h.fails,hc,by omega⟩

end Exterior
