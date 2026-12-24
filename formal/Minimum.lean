import Compression

/-! Restrictions of a minimum counterexample to two parts of its packing. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]

def FewWeak (r : ℕ) (F M : Family α) (ℓ : ℕ) :=
  ∃ X : Family α, X.card ≤ ℓ ∧ ∀ R ∈ M, R ∉ X → 2 ≤ (pages r F M R).card

structure Minimal (r : ℕ) (F M : Family α) (ℓ : ℕ) : Prop where
  unif : Uniform r F
  pack : Maximum r F M
  few : FewWeak r F M ℓ
  fails : ¬ AtMost r F (r * M.card)
  smaller : ∀ H ⊆ F, ∀ N : Family α, N.card < M.card →
    Maximum r H N → FewWeak r H N ℓ → AtMost r H (r * N.card)

noncomputable def avoiding (r : ℕ) (F W : Family α) : Family α := by
  classical
  exact F.filter fun T => ∀ V ∈ W, ¬ Touch r T V

variable {F M W H N : Family α} {R T U V : Finset α} {r ℓ : ℕ}

theorem mem_avoiding : T ∈ avoiding r F W ↔ T ∈ F ∧ ∀ V ∈ W, ¬ Touch r T V := by
  classical
  exact mem_filter

theorem self_touch (hu : Uniform r F) (ht : T ∈ F) : Touch r T T := by
  unfold Touch
  rw [inter_self,hu T ht]
  omega

theorem sep_union (hs : Separated r N) (ht : Separated r W)
    (hc : ∀ T ∈ N, ∀ V ∈ W, ¬ Touch r T V) : Separated r (N ∪ W) := by
  intro T hT V hV hne
  rcases mem_union.mp hT with h₁ | h₁ <;> rcases mem_union.mp hV with h₂ | h₂
  · exact hs T h₁ V h₂ hne
  · exact hc T h₁ V h₂
  · exact fun h => hc V h₂ T h₁ (touch_symm h)
  · exact ht T h₁ V h₂ hne

theorem avoid_max (hu : Uniform r F) (hp : Maximum r F M) (hw : W ⊆ M) :
    Maximum r (avoiding r F W) (M \ W) := by
  constructor
  · intro R hr
    obtain ⟨rm,rw⟩ := mem_sdiff.mp hr
    apply mem_avoiding.mpr
    refine ⟨hp.sub rm,?_⟩
    intro V hv
    exact hp.sep R rm V (hw hv) (fun he => rw (he.symm ▸ hv))
  · intro R hr V hv hne
    exact hp.sep R (mem_sdiff.mp hr).1 V (mem_sdiff.mp hv).1 hne
  · intro N hn hs
    have hc : ∀ T ∈ N, ∀ V ∈ W, ¬ Touch r T V :=
      fun T ht => (mem_avoiding.mp (hn ht)).2
    have hd : Disjoint N W := disjoint_left.mpr fun T ht hu' =>
      hc T ht T hu' (self_touch hu (hp.sub (hw hu')))
    have hsep : Separated r W := fun R hr V hv => hp.sep R (hw hr) V (hw hv)
    have hsub : N ∪ W ⊆ F :=
      union_subset (fun _ ht => (mem_avoiding.mp (hn ht)).1) (Subset.trans hw hp.sub)
    have hb := hp.bound _ hsub (sep_union hs hsep hc)
    rw [card_union_of_disjoint hd] at hb
    have := card_sdiff_add_card_eq_card hw
    omega

theorem avoid_few (hf : FewWeak r F M ℓ) (hw : W ⊆ M) :
    FewWeak r (avoiding r F W) (M \ W) ℓ := by
  obtain ⟨X,hx,h⟩ := hf
  refine ⟨X,hx,?_⟩
  intro R hr he
  obtain ⟨hrm,hrw⟩ := mem_sdiff.mp hr
  refine (h R hrm he).trans (card_le_card ?_)
  intro T ht
  obtain ⟨htf,htm,htr,htu⟩ := mem_pages.mp ht
  have hc : T ∈ avoiding r F W := by
    refine mem_avoiding.mpr ⟨htf,?_⟩
    intro V hv hv'
    exact hrw ((htu V (hw hv) hv') ▸ hv)
  exact mem_pages.mpr ⟨hc,fun ht' => htm (mem_sdiff.mp ht').1,htr,
    fun V hv => htu V (mem_sdiff.mp hv).1⟩

theorem cut_crossing (h : Minimal r F M ℓ)
    (hw : W ⊆ M) (hn : W.Nonempty) (hx : (M \ W).Nonempty) :
    ∃ T ∈ F, ∃ U ∈ W, ∃ V ∈ M \ W, Touch r T U ∧ Touch r T V := by
  let N := M \ W
  have hns : N ⊆ M := sdiff_subset
  have he : M \ N = W := (sdiff_sdiff_self_left M W).trans (inter_eq_right.mpr hw)
  have hc : N.card + W.card = M.card := card_sdiff_add_card_eq_card hw
  have h1 := card_pos.mpr hn
  have h2 : 0 < N.card := card_pos.mpr hx
  have ha := h.smaller _ (fun _ ht => (mem_avoiding.mp ht).1) _
    (show N.card < M.card by omega) (avoid_max h.unif h.pack hw) (avoid_few h.few hw)
  have hb := h.smaller _ (fun _ ht => (mem_avoiding.mp ht).1) _
    (show (M \ N).card < M.card by rw [he]; omega)
      (avoid_max h.unif h.pack hns) (avoid_few h.few hns)
  rw [he] at hb
  obtain ⟨C,hc₁,ha'⟩ := ha
  obtain ⟨D,hc₂,hb'⟩ := hb
  by_contra hn'
  apply h.fails
  refine ⟨C ∪ D,?_,?_⟩
  · rw [← hc,Nat.mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add hc₁ hc₂)
  intro T ht
  by_cases ht' : ∃ U ∈ W, Touch r T U
  · obtain ⟨U,hu,hut⟩ := ht'
    have havoid : T ∈ avoiding r F N := mem_avoiding.mpr
      ⟨ht,fun V hv hvt => hn' ⟨T,ht,U,hu,V,hv,hut,hvt⟩⟩
    obtain ⟨B,hbd,hh⟩ := hb' T havoid
    exact ⟨B,mem_union.mpr (Or.inr hbd),hh⟩
  · have havoid : T ∈ avoiding r F W := mem_avoiding.mpr
      ⟨ht,fun U hu hut => ht' ⟨U,hu,hut⟩⟩
    obtain ⟨B,hbc,hh⟩ := ha' T havoid
    exact ⟨B,mem_union.mpr (Or.inl hbc),hh⟩

end Exterior
