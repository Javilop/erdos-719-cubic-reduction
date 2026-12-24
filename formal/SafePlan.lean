import Books

/-! A one-slot plan preserving every cover budget. The marked tip is
used by no fragile row outside its chosen owner. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]
variable {F M : Family α} {r : ℕ}

namespace Plan
variable (P : Plan r F M 1)

def Many := ∀ V ∈ M \ P.S, 2 ≤ (tips r F M V).card
def Safe (i : Slot M P.S 1) :=
  ∀ V ∈ M \ P.S, V ≠ i.1.val → P.tip i ∈ tips r F M V → 3 ≤ (pages r F M V).card

theorem proxy_one (hU : Uniform r F) (hM : Maximum r F M) (h2 : P.Many)
    (W : Finset α) (hw : W ∈ F) : ∃ T ∈ P.kept, T \ P.selected ⊆ W := by
  by_cases hk : W ∈ P.kept
  · exact ⟨W,hk,sdiff_subset⟩
  have hn : ¬ W ⊆ P.old := fun h => hk (P.mem_kept.mpr (Or.inl ⟨hw,h⟩))
  obtain ⟨w,hw',ho⟩ := not_subset.mp hn
  have he : w ∉ core M := fun h => ho (mem_union.mpr (Or.inl h))
  obtain ⟨R,hr,hp⟩ := exterior_page hU hM hw hw' he
  let row : ↥(M \ P.S) := ⟨R,mem_sdiff.mpr ⟨hr,fun h => hk (P.reserved h hp)⟩⟩
  let i : Slot M P.S 1 := (row,0)
  refine ⟨P.page i,P.assigned i,?_⟩
  have hbase := full_base hU hM hr (h2 R row.property) (P.privatePage i) hp
    (P.usesTip i) (P.ext i) hw' he
  intro z hz
  obtain ⟨hz,hs⟩ := mem_sdiff.mp hz
  exact hbase (mem_erase.mpr ⟨by rintro rfl; exact hs (mem_image_of_mem _ (mem_univ i)),hz⟩)

theorem only_assigned (hU : Uniform r F) (i : Slot M P.S 1) {T : Finset α}
    (ht : T ∈ P.kept) (hz : P.tip i ∈ T) : T = P.page i :=
  (P.unique hU _ (P.assigned i) _ (mem_image_of_mem _ (mem_univ i))
    (P.usesTip i)).1 T ht hz

end Plan

theorem safe_plan (hU : Uniform r F) (hM : Maximum r F M)
    (he : M.card < (core F \ core M).card) :
    ∃ P : Plan r F M 1, P.Many ∧ ∃ i, P.Safe i := by
  rw [exterior_union hU hM] at he
  obtain ⟨S,hs,hb,hn,hc⟩ := strict_split M (tips r F M) he
  let D := M \ S
  let A := fun V => (pages r F M V).card ≤ 2
  have ha (V : Finset α) (hv : V ∈ D) (hf : A V) : (tips r F M V).card ≤ 2 :=
    (tips_le_pages hU (mem_sdiff.mp hv).1).trans hf
  obtain ⟨R,hr,z,hz,hrare⟩ := rare_tip hc hn A ha
  let x : ↥D := ⟨R,hr⟩
  obtain ⟨g,hg,hfree,heq⟩ := force_tip hc x hz
  let f := fun i : Slot M S 1 => g i.1
  have hi : Function.Injective f := by
    intro i j h
    exact Prod.ext (hg h) (Subsingleton.elim _ _)
  have he (i : Slot M S 1) := mem_tips.mp (mem_sdiff.mp (hfree i.1)).1
  let page := fun i => Classical.choose (he i).1
  let P : Plan r F M 1 :=
    ⟨S,hs,by simpa using hb,f,hi,fun i => (mem_sdiff.mp (hfree i.1)).2,
      fun i => (he i).2,page,fun i => (Classical.choose_spec (he i).1).1,
      fun i => (Classical.choose_spec (he i).1).2⟩
  refine ⟨P,fun V hv => two_tips hc hv, (x,0),?_⟩
  intro V hv hne hvz
  change g x ∈ tips r F M V at hvz
  rw [heq] at hvz
  exact Nat.lt_of_not_ge (hrare V hv hne hvz)

end Exterior
