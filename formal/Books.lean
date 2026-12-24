import Compression
import Surplus

/-! Exterior pages at a row with two exterior tips share a base. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]
variable {F M : Family α} {R T W : Finset α} {r : ℕ} {z w : α}

theorem tips_le_pages (hU : Uniform r F) (hr : R ∈ M) :
    (tips r F M R).card ≤ (pages r F M R).card := by
  let D := tips r F M R
  have hp (x : ↥D) := mem_tips.mp x.property
  let g : ↥D → ↥(pages r F M R) := fun x =>
    ⟨Classical.choose (hp x).1,(Classical.choose_spec (hp x).1).1⟩
  have hg (x : ↥D) : x.val ∈ (g x).val := (Classical.choose_spec (hp x).1).2
  apply card_le_card_of_injective (f := g)
  intro x y he
  apply Subtype.ext
  exact one_tip hU hr (g y).property (hg y) (hp y).2 (he ▸ hg x) (hp x).2

theorem exterior_union (hU : Uniform r F) (hM : Maximum r F M) :
    core F \ core M = M.biUnion (tips r F M) := by
  apply Finset.ext
  intro z
  constructor
  · intro hz
    obtain ⟨hz,he⟩ := mem_sdiff.mp hz
    obtain ⟨T,ht,hzt⟩ := mem_biUnion.mp hz
    obtain ⟨R,hr,hp⟩ := exterior_page hU hM ht hzt he
    exact mem_biUnion.mpr ⟨R,hr,mem_tips.mpr ⟨⟨T,hp,hzt⟩,he⟩⟩
  · intro hz
    obtain ⟨R,_,hz⟩ := mem_biUnion.mp hz
    obtain ⟨⟨T,ht,hzt⟩,he⟩ := mem_tips.mp hz
    exact mem_sdiff.mpr ⟨mem_core (mem_pages.mp ht).1 hzt,he⟩

theorem full_base (hU : Uniform r F) (hM : Maximum r F M) (hr : R ∈ M)
    (h2 : 2 ≤ (tips r F M R).card) (ht : T ∈ pages r F M R) (hw : W ∈ pages r F M R)
    (hz : z ∈ T) (hez : z ∉ core M) (hw' : w ∈ W) (hew : w ∉ core M) :
    T.erase z ⊆ W := by
  by_cases h : z = w
  · subst w
    have hex : ∃ v ∈ tips r F M R, v ≠ z := by
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h2
      by_cases he : a = z
      · exact ⟨b,hb,he ▸ hab.symm⟩
      · exact ⟨a,ha,he⟩
    obtain ⟨v,hv,hne⟩ := hex
    obtain ⟨⟨P,hp,hvp⟩,hev⟩ := mem_tips.mp hv
    have h₁ := shared_base hU hM hr ht hp hz hez hvp hev hne.symm
    have h₂ := shared_base hU hM hr hp hw hvp hev hw' hew hne
    intro x hx
    apply h₂
    exact mem_erase.mpr ⟨by
      rintro rfl
      exact hne (one_tip hU hr ht hz hez (mem_erase.mp hx).2 hev),h₁ hx⟩
  · exact shared_base hU hM hr ht hw hz hez hw' hew h

theorem page_eq (hU : Uniform r F) (hM : Maximum r F M) (hr : R ∈ M)
    (h2 : 2 ≤ (tips r F M R).card) (ht : T ∈ pages r F M R) (hw : W ∈ pages r F M R)
    (hz : z ∈ T) (hz' : z ∈ W) (he : z ∉ core M) : T = W := by
  have hb := full_base hU hM hr h2 ht hw hz he hz' he
  have hs : T ⊆ W := by
    intro x hx
    by_cases h : x = z
    · exact h.symm ▸ hz'
    · exact hb (mem_erase.mpr ⟨h,hx⟩)
  apply eq_of_subset_of_card_le hs
  rw [hU _ (mem_pages.mp ht).1,hU _ (mem_pages.mp hw).1]

end Exterior
