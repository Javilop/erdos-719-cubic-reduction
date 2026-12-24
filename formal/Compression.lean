import SelectPages

/-!
For arbitrary face size r and threshold t ≥ 2, compression preserves
the sizes of private lists truncated at t, the maximum packing, and
the existence of face covers at every budget. The output is induced.
-/
namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]
variable {F M H : Family α} {R T : Finset α} {r t : ℕ}

namespace Plan
variable (P : Plan r F M t)

theorem assigned (i : Slot M P.S t) : P.page i ∈ P.kept :=
  P.mem_kept.mpr (Or.inr ⟨i,rfl⟩)

theorem reserved (hr : R ∈ P.S) (ht : T ∈ pages r F M R) : T ∈ P.kept := by
  refine P.mem_kept.mpr (Or.inl ⟨(mem_pages.mp ht).1, ?_⟩)
  intro z hz
  by_cases hn : z ∈ core M
  · exact mem_union.mpr (Or.inl hn)
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨R,hr,
    mem_tips.mpr ⟨⟨T,ht,hz⟩,hn⟩⟩))

theorem enough (hU : Uniform r F) (hr : R ∈ M) :
    min t (pages r F M R).card ≤ (pages r P.kept M R).card := by
  by_cases hs : R ∈ P.S
  · refine (min_le_right _ _).trans (card_le_card ?_)
    intro T ht
    exact mem_pages.mpr ⟨P.reserved hs ht,(mem_pages.mp ht).2⟩
  let row : ↥(M \ P.S) := ⟨R,mem_sdiff.mpr ⟨hr,hs⟩⟩
  let f := fun j : Fin t => P.page (row,j)
  have hi : Function.Injective f := by
    intro i j h
    exact congrArg Prod.snd (P.page_inj hU h)
  have hh : univ.image f ⊆ pages r P.kept M R := by
    intro T ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem_pages.mpr ⟨P.assigned (row,j),(mem_pages.mp (P.privatePage (row,j))).2⟩
  have hc := card_le_card hh
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hc
  exact (min_le_left _ _).trans hc

theorem proxy (hU : Uniform r F) (hM : Maximum r F M) (ht : 2 ≤ t)
    (W : Finset α) (hw : W ∈ F) : ∃ T ∈ P.kept, T \ P.selected ⊆ W := by
  by_cases hk : W ∈ P.kept
  · exact ⟨W,hk,sdiff_subset⟩
  have hn : ¬ W ⊆ P.old := fun h => hk (P.mem_kept.mpr (Or.inl ⟨hw,h⟩))
  obtain ⟨w,hw',ho⟩ := not_subset.mp hn
  have he : w ∉ core M := fun h => ho (mem_union.mpr (Or.inl h))
  obtain ⟨R,hr,hp⟩ := exterior_page hU hM hw hw' he
  let row : ↥(M \ P.S) := ⟨R,mem_sdiff.mpr ⟨hr,fun h => hk (P.reserved h hp)⟩⟩
  have hg : ∃ j : Fin t, P.tip (row,j) ≠ w := by
    let a : Fin t := ⟨0,by omega⟩
    let b : Fin t := ⟨1,by omega⟩
    by_cases h : P.tip (row,a) = w
    · refine ⟨b,fun h' => ?_⟩
      have hh := congrArg (fun x => x.2.val) (P.inj (h.trans h'.symm))
      exact Nat.zero_ne_one hh
    · exact ⟨a,h⟩
  obtain ⟨j,hj⟩ := hg
  let i : Slot M P.S t := (row,j)
  refine ⟨P.page i,P.assigned i,?_⟩
  have hbase := shared_base hU hM hr (P.privatePage i) hp
    (P.usesTip i) (P.ext i) hw' he hj
  intro z hz
  obtain ⟨hz,hs⟩ := mem_sdiff.mp hz
  exact hbase (mem_erase.mpr ⟨by rintro rfl; exact hs (mem_image_of_mem _ (mem_univ i)),hz⟩)

end Plan

noncomputable def induced (F : Family α) (V : Finset α) : Family α := by
  classical
  exact F.filter (fun T => T ⊆ V)

theorem mem_induced {V : Finset α} : T ∈ induced F V ↔ T ∈ F ∧ T ⊆ V := by
  classical
  exact mem_filter

def AtMost (r : ℕ) (F : Family α) (k : ℕ) :=
  ∃ C : Family α, C.card ≤ k ∧ Covers r F C

omit [DecidableEq α] in
theorem covers_sub {C : Family α} (hs : H ⊆ F) (hc : Covers r F C) : Covers r H C :=
  fun T ht => hc T (hs ht)

theorem pages_sub (r : ℕ) (M : Family α) (R : Finset α) (hs : H ⊆ F) :
    pages r H M R ⊆ pages r F M R := by
  intro T ht
  obtain ⟨ht,hp⟩ := mem_pages.mp ht
  exact mem_pages.mpr ⟨hs ht,hp⟩

theorem compress (hU : Uniform r F) (hM : Maximum r F M) (ht : 2 ≤ t) :
    ∃ V ⊆ core F, V.card ≤ (r + 1 + t) * M.card ∧
      Maximum r (induced F V) M ∧
      (∀ R ∈ M, min t (pages r (induced F V) M R).card = min t (pages r F M R).card) ∧
      (∀ k : ℕ, AtMost r (induced F V) k ↔ AtMost r F k) := by
  obtain ⟨P⟩ := plan_exists r F M t
  let V := core P.kept
  have hv : V ⊆ core F := by
    intro w hw
    obtain ⟨T,ht',hw'⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨T,P.kept_sub ht',hw'⟩
  have hk : P.kept ⊆ induced F V :=
    fun _ h => mem_induced.mpr ⟨P.kept_sub h,mem_core h⟩
  have hf : induced F V ⊆ F := fun _ h => (mem_induced.mp h).1
  refine ⟨V,hv,P.points hU hM,⟨Subset.trans (P.contains hM) hk,hM.sep,
    fun N hs => hM.bound N (Subset.trans hs hf)⟩,?_,?_⟩
  · intro R hr
    have h₁ := (P.enough hU hr).trans (card_le_card (pages_sub r M R hk))
    have h₂ := card_le_card (pages_sub r M R hf)
    omega
  · intro k
    constructor
    · rintro ⟨C,hc,hcover⟩
      have hu : Uniform r P.kept := fun W hw => hU W (P.kept_sub hw)
      obtain ⟨D,hd,hc'⟩ := lift_cover hu (P.unique hU) (P.proxy hU hM ht)
        (covers_sub hk hcover)
      exact ⟨D,hd.trans hc,hc'⟩
    · rintro ⟨C,hc,hcover⟩
      exact ⟨C,hc,covers_sub hf hcover⟩

theorem six_points (hU : Uniform 3 F) (hM : Maximum 3 F M) :
    ∃ V ⊆ core F, V.card ≤ 6 * M.card ∧
      Maximum 3 (induced F V) M ∧
      (∀ R ∈ M, (pages 3 (induced F V) M R).card ≤ 1 ↔ (pages 3 F M R).card ≤ 1) ∧
      (∀ k : ℕ, AtMost 3 (induced F V) k ↔ AtMost 3 F k) := by
  obtain ⟨V,hv,hb,hm,hw,hc⟩ := compress hU hM (t := 2) le_rfl
  refine ⟨V,hv,hb,hm,?_,hc⟩
  intro R hr
  have := hw R hr
  omega

end Exterior
