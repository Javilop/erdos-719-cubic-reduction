import Lift

/-! A Hall allocation of private pages outside a deficient set of rows. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]

abbrev Slot (M S : Family α) (t : ℕ) := ↥(M \ S) × Fin t

structure Plan (r : ℕ) (F M : Family α) (t : ℕ) where
  S : Family α
  sub : S ⊆ M
  small : (S.biUnion (tips r F M)).card ≤ t * S.card
  tip : Slot M S t → α
  inj : Function.Injective tip
  fresh : ∀ i, tip i ∉ S.biUnion (tips r F M)
  ext : ∀ i, tip i ∉ core M
  page : Slot M S t → Finset α
  privatePage : ∀ i, page i ∈ pages r F M i.1.val
  usesTip : ∀ i, tip i ∈ page i

variable {F M : Family α} {R T W : Finset α} {r t : ℕ} {z : α}

theorem plan_exists (r : ℕ) (F M : Family α) (t : ℕ) :
    Nonempty (Plan r F M t) := by
  obtain ⟨S,hs,hb,f,hf,hl⟩ := allot M (tips r F M) t
  have he (i : Slot M S t) := mem_tips.mp (mem_sdiff.mp (hl i)).1
  let g := fun i => Classical.choose (he i).1
  refine ⟨⟨S,hs,hb,f,hf,fun i => (mem_sdiff.mp (hl i)).2,fun i => (he i).2,g,?_,?_⟩⟩
  · exact fun i => (Classical.choose_spec (he i).1).1
  · exact fun i => (Classical.choose_spec (he i).1).2

namespace Plan
noncomputable section

variable (P : Plan r F M t)

def old : Finset α := core M ∪ P.S.biUnion (tips r F M)
def selected : Finset α := univ.image P.tip
def kept : Family α := by
  classical
  exact F.filter (fun T => T ⊆ P.old) ∪ univ.image P.page

theorem mem_kept : T ∈ P.kept ↔ (T ∈ F ∧ T ⊆ P.old) ∨ ∃ i, P.page i = T := by
  classical
  simp [kept]

theorem tip_out (i : Slot M P.S t) : P.tip i ∉ P.old :=
  fun h => (mem_union.mp h).elim (P.ext i) (P.fresh i)

theorem row (i : Slot M P.S t) : i.1.val ∈ M := (mem_sdiff.mp i.1.property).1

theorem kept_sub : P.kept ⊆ F := by
  intro T ht
  rcases P.mem_kept.mp ht with ⟨h,_⟩ | ⟨i,rfl⟩
  · exact h
  · exact (mem_pages.mp (P.privatePage i)).1

theorem contains (hM : Maximum r F M) : M ⊆ P.kept := by
  intro R hR
  apply P.mem_kept.mpr
  exact Or.inl ⟨hM.sub hR, fun _ h => mem_union.mpr (Or.inl (mem_core hR h))⟩

theorem maximal (hM : Maximum r F M) : Maximum r P.kept M :=
  ⟨P.contains hM, hM.sep, fun N h => hM.bound N (Subset.trans h P.kept_sub)⟩

theorem tip_eq (hU : Uniform r F) {i j : Slot M P.S t} (h : P.tip i ∈ P.page j) :
    i = j :=
  P.inj (one_tip hU (P.row j) (P.privatePage j) (P.usesTip j) (P.ext j) h (P.ext i))

theorem page_inj (hU : Uniform r F) : Function.Injective P.page := by
  intro i j he
  exact P.tip_eq hU (he ▸ P.usesTip i)

theorem unique (hU : Uniform r F) : Unique P.kept P.selected := by
  have hp (i : Slot M P.S t) {X : Finset α} (hx : X ∈ P.kept)
      (hz : P.tip i ∈ X) : X = P.page i := by
    rcases P.mem_kept.mp hx with ⟨_,hs⟩ | ⟨j,rfl⟩
    · exact (P.tip_out i (hs hz)).elim
    · rw [P.tip_eq hU hz]
  intro X hx z hz hzx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  have he := hp i hx hzx
  constructor
  · exact fun W hw hf => (hp i hw hf).trans he.symm
  · intro w hw hwx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact congrArg P.tip (P.page_inj hU ((hp j hx hwx).symm.trans he))

theorem points (hU : Uniform r F) (hM : Maximum r F M) :
    (core P.kept).card ≤ (r + 1 + t) * M.card := by
  have hu : Uniform r M := fun R h => hU R (hM.sub h)
  have hc : core P.kept ⊆ P.old ∪ P.selected := by
    intro w hw
    obtain ⟨T,ht,hwt⟩ := mem_biUnion.mp hw
    change w ∈ T at hwt
    rcases P.mem_kept.mp ht with ⟨_,hs⟩ | ⟨i,rfl⟩
    · exact mem_union.mpr (Or.inl (hs hwt))
    by_cases h : w ∈ core M
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
    have e := one_tip hU (P.row i) (P.privatePage i) (P.usesTip i) (P.ext i) hwt h
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))
  have hs : P.selected.card = (M \ P.S).card * t := by
    rw [selected, card_image_of_injective _ P.inj, card_univ]
    simp only [Slot, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hsum := congrArg (fun x => t * x) (card_sdiff_add_card_eq_card P.sub)
  rw [Nat.mul_add, Nat.mul_comm t (M \ P.S).card] at hsum
  have ho : P.old.card ≤ (r+1)*M.card + t*P.S.card :=
    (card_union_le _ _).trans (Nat.add_le_add (core_size hu) P.small)
  have hm := (card_le_card hc).trans (card_union_le P.old P.selected)
  rw [Nat.add_mul]
  omega

end
end Plan
end Exterior
