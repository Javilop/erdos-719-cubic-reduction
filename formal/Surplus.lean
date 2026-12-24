import Allot
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Strict Hall and the choice of a tip incident to at most one fragile row. -/
namespace Exterior
open Finset
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

def Surplus (D : Finset ι) (L : ι → Finset α) (Y : Finset α) :=
  ∀ U ⊆ D, U.Nonempty → U.card < (U.biUnion L \ Y).card

theorem strict_split (M : Finset ι) (L : ι → Finset α) (he : M.card < (M.biUnion L).card) :
    ∃ S ⊆ M, (S.biUnion L).card ≤ S.card ∧ (M \ S).Nonempty ∧
      Surplus (M \ S) L (S.biUnion L) := by
  let cost := fun T : Finset ι => (T.biUnion L).card + (M.card - T.card)
  obtain ⟨B,hb,hmin⟩ := M.powerset.exists_min_image cost ⟨∅, by simp⟩
  let W := M.powerset.filter fun T => cost T = cost B
  have hw : B ∈ W := mem_filter.mpr ⟨hb,rfl⟩
  obtain ⟨S,hs,hmax⟩ := W.exists_max_image card ⟨B,hw⟩
  obtain ⟨hs,heq⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hs
  have hs' := card_le_card hsub
  have hc : (S.biUnion L).card ≤ S.card := by
    have hz := hmin ∅ (by simp)
    rw [← heq] at hz
    simp [cost] at hz
    omega
  refine ⟨S,hsub,hc,?_,?_⟩
  · by_contra hn
    have h : M ⊆ S := by
      intro i hi
      by_contra hni
      exact hn ⟨i,mem_sdiff.mpr ⟨hi,hni⟩⟩
    have he' := Subset.antisymm hsub h
    subst S
    omega
  intro U hu hne
  have hud : Disjoint U S :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hu h)).2 h'
  have hus : U ∪ S ⊆ M :=
    union_subset (fun _ h => (mem_sdiff.mp (hu h)).1) hsub
  have hlt : cost S < cost (U ∪ S) := by
    rw [heq]
    apply lt_of_le_of_ne (hmin _ (mem_powerset.mpr hus))
    intro hi
    have h := hmax (U ∪ S) (mem_filter.mpr ⟨mem_powerset.mpr hus,hi.symm⟩)
    rw [card_union_of_disjoint hud] at h
    have := card_pos.mpr hne
    omega
  have hsize := card_le_card hus
  rw [card_union_of_disjoint hud] at hsize
  simp only [cost,union_biUnion,card_union_of_disjoint hud,
    ← card_sdiff_add_card (U.biUnion L) (S.biUnion L)] at hlt
  omega

variable {D : Finset ι} {L : ι → Finset α} {Y : Finset α}

omit [DecidableEq ι] in
theorem two_tips (hs : Surplus D L Y) {R : ι} (hr : R ∈ D) :
    2 ≤ (L R).card := by
  have hi := hs {R} (singleton_subset_iff.mpr hr) (singleton_nonempty R)
  simp at hi
  exact Nat.le_trans hi (card_le_card sdiff_subset)

theorem avoid_tip (hs : Surplus D L Y) (z : α) :
    ∃ f : ↥D → α, Function.Injective f ∧ ∀ x, f x ∈ (L x.val \ Y).erase z := by
  apply (all_card_le_biUnion_card_iff_existsInjective'
    (fun x : ↥D => (L x.val \ Y).erase z)).mp
  intro T
  by_cases hn : T.Nonempty
  · let U := T.image Subtype.val
    have hu : U ⊆ D := by
      intro i hi
      obtain ⟨r,_,rfl⟩ := mem_image.mp hi
      exact r.property
    have h1 := hs U hu (hn.image _)
    have h2 : T.card = U.card := (card_image_of_injective T Subtype.val_injective).symm
    calc
      T.card ≤ ((U.biUnion L \ Y).erase z).card := by
        by_cases hz : z ∈ U.biUnion L \ Y
        · rw [card_erase_of_mem hz]; omega
        · rw [erase_eq_of_notMem hz]; omega
      _ ≤ _ := by
        apply card_le_card
        intro w hw
        obtain ⟨hw,h'⟩ := mem_erase.mp hw
        obtain ⟨hm,hny⟩ := mem_sdiff.mp h'
        obtain ⟨i,hi,hwi⟩ := mem_biUnion.mp hm
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨hw,mem_sdiff.mpr ⟨hwi,hny⟩⟩⟩
  · simp [not_nonempty_iff_eq_empty.mp hn]

omit [DecidableEq ι] in
theorem rare_tip (hs : Surplus D L Y) (hd : D.Nonempty) (A : ι → Prop)
    (ha : ∀ i ∈ D, A i → (L i).card ≤ 2) :
    ∃ R ∈ D, ∃ z ∈ L R \ Y, ∀ V ∈ D, V ≠ R → z ∈ L V → ¬ A V := by
  classical
  let Z := D.biUnion L \ Y
  let rel := fun z : α => fun i : ι => z ∈ L i ∧ A i
  have hn : D.card < Z.card := hs D (Subset.rfl) hd
  have hb (i : ι) (hi : i ∈ D) : (Z.bipartiteBelow rel i).card ≤ 2 := by
    by_cases h : A i
    · have hsub : Z.bipartiteBelow rel i ⊆ L i := by
        intro z hz
        exact (mem_filter.mp hz).2.1
      exact (card_le_card hsub).trans (ha i hi h)
    · simp [bipartiteBelow,rel,h]
  have hx : ∃ z ∈ Z, (D.bipartiteAbove rel z).card ≤ 1 := by
    by_contra! h
    have hc : Z.card * 2 ≤ D.card * 2 :=
      card_mul_le_card_mul rel (fun z hz => h z hz) hb
    omega
  obtain ⟨z,hz,hc⟩ := hx
  obtain ⟨hm,hnz⟩ := mem_sdiff.mp hz
  obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hm
  by_cases h : (D.bipartiteAbove rel z).Nonempty
  · obtain ⟨R,hr⟩ := h
    obtain ⟨hrd,hzr,_⟩ := mem_filter.mp hr
    refine ⟨R,hrd,z,mem_sdiff.mpr ⟨hzr,hnz⟩,?_⟩
    intro V hv hne hzv hav
    exact hne (card_le_one.mp hc V (mem_filter.mpr ⟨hv,hzv,hav⟩) R hr)
  · refine ⟨i,hi,z,mem_sdiff.mpr ⟨hzi,hnz⟩,?_⟩
    intro V hv _ hzv hav
    exact h ⟨V,mem_filter.mpr ⟨hv,hzv,hav⟩⟩

theorem force_tip (hs : Surplus D L Y) (R : ↥D) {z : α} (hz : z ∈ L R.val \ Y) :
    ∃ f : ↥D → α, Function.Injective f ∧ (∀ x, f x ∈ L x.val \ Y) ∧ f R = z := by
  obtain ⟨g,hg,h⟩ := avoid_tip hs z
  let f := fun i => if i = R then z else g i
  refine ⟨f,?_,?_,by simp [f]⟩
  · intro i j
    simp only [f]
    split_ifs with hi hj hj
    · exact fun _ => hi.trans hj.symm
    · exact fun he => ((mem_erase.mp (h j)).1 he.symm).elim
    · exact fun he => ((mem_erase.mp (h i)).1 he).elim
    · exact fun he => hg he
  · intro i
    by_cases he : i = R
    · subst i
      simpa [f] using hz
    · simpa [f,he] using (mem_erase.mp (h i)).2

end Exterior
