import SafePlan
import Minimum

/-!
Remove all members containing a particular assigned tip or its base.
Any separated family of survivors extends by the assigned page. Every
cover of the survivors, enlarged by the base, covers the one-slot plan.
-/

namespace Exterior.Plan
open Finset
variable {α : Type*} [DecidableEq α] {F M : Family α} {r ℓ : ℕ}
variable (P : Plan r F M 1) (i : Slot M P.S 1) {R T V : Finset α}

def base : Finset α := (P.page i).erase (P.tip i)
noncomputable def rest : Family α := by
  classical
  exact F.filter fun T => P.tip i ∉ T ∧ ¬ P.base i ⊆ T

theorem mem_rest : T ∈ P.rest i ↔ T ∈ F ∧ P.tip i ∉ T ∧ ¬ P.base i ⊆ T := by
  classical
  exact mem_filter

theorem rest_sub : P.rest i ⊆ F := fun _ h => (P.mem_rest i |>.mp h).1

theorem base_info (hu : Uniform r F) : P.base i ⊆ i.1.val ∧ (P.base i).card = r := by
  obtain ⟨hp,_,ht,_⟩ := mem_pages.mp (P.privatePage i)
  exact exterior_base hu (P.row i) hp (P.usesTip i) (P.ext i) ht

theorem touches_owner (hu : Uniform r F) (hb : P.base i ⊆ T) : Touch r T i.1.val := by
  obtain ⟨hr,hc⟩ := P.base_info i hu
  unfold Touch
  exact hc.symm.le.trans (card_le_card (subset_inter hb hr))

theorem avoids_page (hu : Uniform r F) (ht : T ∈ P.rest i) : ¬ Touch r (P.page i) T := by
  obtain ⟨_,hz,hb⟩ := (P.mem_rest i).mp ht
  intro h
  have hs : P.page i ∩ T ⊆ P.base i := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨by rintro rfl; exact hz h₂,h₁⟩
  have he := eq_of_subset_of_card_le hs ((P.base_info i hu).2.le.trans h)
  exact hb (he ▸ inter_subset_right)

theorem rest_max (hu : Uniform r F) (hm : Maximum r F M) :
    Maximum r (P.rest i) (M.erase i.1.val) := by
  constructor
  · intro V hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    exact (P.mem_rest i).mpr ⟨hm.sub hv,fun hz => P.ext i (mem_core hv hz),
      fun hb => hm.sep V hv _ (P.row i) hne (P.touches_owner i hu hb)⟩
  · intro U hu' V hv
    exact hm.sep U (mem_of_mem_erase hu') V (mem_of_mem_erase hv)
  · intro N hn hs
    have hc := add_sep hs fun V hv => P.avoids_page i hu (hn hv)
    have hne : P.page i ∉ N := fun h =>
      ((P.mem_rest i).mp (hn h)).2.1 (P.usesTip i)
    have hb := hm.bound _ (insert_subset (mem_pages.mp (P.privatePage i)).1
      (Subset.trans hn (P.rest_sub i))) hc
    rw [card_insert_of_notMem hne] at hb
    rw [card_erase_of_mem (P.row i)]
    omega

theorem survives (hu : Uniform r F) (hv : V ≠ i.1.val) (ht : T ∈ pages r F M V)
    (hz : P.tip i ∉ T) : T ∈ pages r (P.rest i) (M.erase i.1.val) V := by
  obtain ⟨htf,htm,htv,htu⟩ := mem_pages.mp ht
  have hn : ¬ P.base i ⊆ T := fun hb =>
    hv (htu _ (P.row i) (P.touches_owner i hu hb)).symm
  exact mem_pages.mpr ⟨(P.mem_rest i).mpr ⟨htf,hz,hn⟩,fun h => htm (mem_of_mem_erase h),
    htv,fun X hx => htu X (mem_of_mem_erase hx)⟩

theorem no_new_weak (hu : Uniform r F) (hm : Maximum r F M) (h2 : P.Many)
    (hs : P.Safe i) (hf : FewWeak r F M ℓ) :
    FewWeak r (P.rest i) (M.erase i.1.val) ℓ := by
  obtain ⟨X,hx,hkeep⟩ := hf
  refine ⟨X,hx,?_⟩
  intro V hv hn
  obtain ⟨hne,hvm⟩ := mem_erase.mp hv
  by_cases hex : ∃ T ∈ pages r F M V, P.tip i ∈ T
  · obtain ⟨W,hw,hz⟩ := hex
    have ht := mem_tips.mpr ⟨⟨W,hw,hz⟩,P.ext i⟩
    have hvd : V ∈ M \ P.S :=
      mem_sdiff.mpr ⟨hvm,fun h => P.fresh i (mem_biUnion.mpr ⟨V,h,ht⟩)⟩
    have h3 := hs V hvd hne ht
    have hs' : (pages r F M V).erase W ⊆ pages r (P.rest i) (M.erase i.1.val) V := by
      intro T hT
      obtain ⟨htw,ht⟩ := mem_erase.mp hT
      exact P.survives i hu hne ht fun h => htw
        (page_eq hu hm hvm (h2 V hvd) ht hw h hz (P.ext i))
    have hc := card_le_card hs'
    rw [card_erase_of_mem hw] at hc
    omega
  · refine (hkeep V hvm hn).trans (card_le_card ?_)
    exact fun T ht => P.survives i hu hne ht fun hz => hex ⟨T,ht,hz⟩

theorem pay_base (hu : Uniform r F) (C : Family α) (hc : Covers r (P.rest i) C) :
    Covers r P.kept (insert (P.base i) C) := by
  intro T ht
  by_cases hb : P.base i ⊆ T
  · exact ⟨P.base i,mem_insert_self _ _,(P.base_info i hu).2,hb⟩
  have hz : P.tip i ∉ T := by
    intro h
    apply hb
    rw [P.only_assigned hu i ht h]
    exact erase_subset _ _
  obtain ⟨B,hbc,he⟩ := hc T ((P.mem_rest i).mpr ⟨P.kept_sub ht,hz,hb⟩)
  exact ⟨B,mem_insert_of_mem hbc,he⟩

end Exterior.Plan
