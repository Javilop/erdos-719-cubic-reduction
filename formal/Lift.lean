import ExteriorBase

/-! Lift arbitrary face covers through private representative pages. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]
variable {F M H C : Family α} {R T W : Finset α} {r : ℕ} {z w : α}

theorem one_tip (hU : Uniform r F) (hr : R ∈ M)
    (ht : T ∈ pages r F M R) (hz : z ∈ T) (hez : z ∉ core M)
    (hw : w ∈ T) (hew : w ∉ core M) : w = z := by
  obtain ⟨htf,_,htv,_⟩ := mem_pages.mp ht
  by_contra hne
  exact hew (mem_core hr ((exterior_base hU hr htf hz hez htv).1
    (mem_erase.mpr ⟨hne,hw⟩)))

theorem shared_base (hU : Uniform r F) (hM : Maximum r F M) (hr : R ∈ M)
    (ht : T ∈ pages r F M R) (hw : W ∈ pages r F M R)
    (hz : z ∈ T) (hez : z ∉ core M) (hw' : w ∈ W) (hew : w ∉ core M)
    (hne : z ≠ w) : T.erase z ⊆ W := by
  have hn : z ∉ W := fun h => hne (one_tip hU hr hw hw' hew h hez)
  have he : T ≠ W := fun h => hn (h ▸ hz)
  have hi : T ∩ W ⊆ T.erase z := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨by rintro rfl; exact hn hb, ha⟩
  have hc : (T.erase z).card = r := by
    rw [card_erase_of_mem hz, hU T (mem_pages.mp ht).1, Nat.add_sub_cancel]
  have eq := eq_of_subset_of_card_le hi (hc ▸ pages_touch hM hr ht hw he)
  exact eq ▸ inter_subset_right

/-- Each distinguished tip occurs in at most one retained member, and
that member contains no second distinguished tip. -/
def Unique (H : Family α) (Z : Finset α) :=
  ∀ T ∈ H, ∀ z ∈ Z, z ∈ T →
    (∀ W ∈ H, z ∈ W → W = T) ∧ (∀ w ∈ Z, w ∈ T → w = z)

theorem lift_face {Z B : Finset α} (hu : Uniform r H) (h : Unique H Z) :
    ∃ B' : Finset α, ∀ T ∈ H, B.card = r → B ⊆ T → B'.card = r ∧ B' ⊆ T \ Z := by
  by_cases hex : ∃ T ∈ H, B ⊆ T ∧ ∃ z ∈ Z, z ∈ B
  · obtain ⟨T,ht,hb,z,hz,hzb⟩ := hex
    obtain ⟨hone,htip⟩ := h T ht z hz (hb hzb)
    refine ⟨T.erase z, ?_⟩
    intro W hw _ hbw
    have e := hone W hw (hbw hzb)
    subst W
    constructor
    · rw [card_erase_of_mem (hb hzb), hu T ht, Nat.add_sub_cancel]
    · intro v hv
      obtain ⟨hv',hvt⟩ := mem_erase.mp hv
      exact mem_sdiff.mpr ⟨hvt,fun hvz => hv' (htip v hvz hvt)⟩
  · refine ⟨B, ?_⟩
    intro T ht hc hb
    refine ⟨hc, ?_⟩
    intro z hz
    exact mem_sdiff.mpr ⟨hb hz, fun hz' => hex ⟨T,ht,hb,z,hz',hz⟩⟩

theorem lift_cover {Z : Finset α} (hu : Uniform r H) (h : Unique H Z)
    (hs : ∀ W ∈ F, ∃ T ∈ H, T \ Z ⊆ W) (hc : Covers r H C) :
    ∃ C' : Family α, C'.card ≤ C.card ∧ Covers r F C' := by
  have hf (B : Finset α) := lift_face (B := B) hu h
  let f := fun B => Classical.choose (hf B)
  refine ⟨C.image f, card_image_le, ?_⟩
  intro W hw
  obtain ⟨T,ht,htw⟩ := hs W hw
  obtain ⟨B,hbc,hbr,hbt⟩ := hc T ht
  obtain ⟨ha,hb⟩ := Classical.choose_spec (hf B) T ht hbr hbt
  exact ⟨f B,mem_image_of_mem f hbc,ha,Subset.trans hb htw⟩

end Exterior
