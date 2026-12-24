import Side

/-! All uncovered contacts of a pair can be paid with two more faces. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

variable {x u v y : α} {g : Finset α → Prop}

structure Group (r : ℕ) (F M : Family α) (R V : Finset α) (a u y : α)
    (g : Finset α → Prop) : Prop where
  row : R ∈ M
  shape : Side R V a u y
  residual : ∀ X, g X → Touch r X R → Drops R a X ∨ Drops R y X
  single : ∀ X, g X → Touch r X R → ¬ Touch r X V → X ∈ pages r F M R

namespace Group
variable (h : Minimal r F M ℓ) (left : Group r F M R V a u y g)
  (right : Group r F M V R a v z g) (ht : ∀ X, g X → X ∈ F)

include h left right ht in
theorem joint (hT : g T) (hR : Touch r T R) (hV : Touch r T V) :
    Drops R y T ∧ u ∈ T ∧ T = insert v (R.erase y) := by
  have hc := h.unif T (ht T hT)
  have hi := left.shape.unique hc hV (left.residual T hT hR)
  have hj := right.shape.unique hc hR (right.residual T hT hV)
  have hu := hi.2 (mem_erase.mpr ⟨left.shape.yu.symm,left.shape.uR⟩)
  have hv := hj.2 (mem_erase.mpr ⟨right.shape.yu.symm,right.shape.uR⟩)
  refine ⟨hi,hu,(eq_of_subset_of_card_le (insert_subset hv hi.2) ?_).symm⟩
  have hn : v ∉ R.erase y := fun e => right.shape.uV (mem_of_mem_erase e)
  rw [card_insert_of_notMem hn,miss_face (h.unif R (h.pack.sub left.row)) left.shape.yR,hc]

include h left ht in
theorem limited (e : Finset α → Prop) (sub : ∀ X, e X → g X ∧ Touch r X R)
    (hc : ∀ X, e X → ∀ Y, e Y → Touch r X Y) :
    ∃ B : Finset α, B.card = r ∧ ∀ X, e X → B ⊆ X := by
  refine common_label (h.unif R (h.pack.sub left.row)) left.shape.aR left.shape.yR left.shape.ay e
    (fun X hk => h.unif X (ht X (sub X hk).1)) ?_ hc
  intro X hx
  exact left.residual X (sub X hx).1 (sub X hx).2

include h in
theorem same (hr : R ∈ M) (hp : P ∈ pages r F M R) (hq : Q ∈ pages r F M R) :
    Touch r P Q := by
  by_cases e : P = Q
  · subst Q
    exact self_touch h.unif (mem_pages.mp hp).1
  exact pages_touch h.pack hr hp hq e

include h left right ht in
theorem either_pay :
    (∃ A B : Finset α, A.card = r ∧ B.card = r ∧
       ∀ X, g X → Touch r X R ∨ Touch r X V → A ⊆ X ∨ B ⊆ X) ∨
    (∃ T, g T ∧ Touch r T R ∧ Touch r T V ∧
      ∃ P, g P ∧ P ∈ pages r F M R ∧ ¬ Touch r P T) := by
  by_cases e : ∃ T, g T ∧ Touch r T R ∧ Touch r T V ∧
      ∃ P, g P ∧ P ∈ pages r F M R ∧ ¬ Touch r P T
  · exact Or.inr e
  apply Or.inl
  obtain ⟨A,ha,pay⟩ := limited h left ht (fun X => g X ∧ Touch r X R) (fun _ hx => hx) (by
    intro X hx Y hy
    by_cases xv : Touch r X V
    · by_cases yv : Touch r Y V
      · have ex := (joint h left right ht hx.1 hx.2 xv).2.2
        have ey := (joint h left right ht hy.1 hy.2 yv).2.2
        rw [ex.trans ey.symm]
        exact self_touch h.unif (ht Y hy.1)
      by_contra hn
      exact e ⟨X,hx.1,hx.2,xv,Y,hy.1,left.single Y hy.1 hy.2 yv,fun hi => hn (touch_symm hi)⟩
    have xp := left.single X hx.1 hx.2 xv
    by_cases yv : Touch r Y V
    · by_contra hn
      exact e ⟨Y,hy.1,hy.2,yv,X,hx.1,xp,hn⟩
    exact same h left.row xp (left.single Y hy.1 hy.2 yv))
  obtain ⟨B,hb,pay'⟩ := limited h right ht (fun X => g X ∧ Touch r X V ∧ ¬ Touch r X R)
    (fun _ hx => ⟨hx.1,hx.2.1⟩) (by
      intro X hx Y hy
      exact same h right.row (right.single X hx.1 hx.2.1 hx.2.2)
        (right.single Y hy.1 hy.2.1 hy.2.2))
  refine ⟨A,B,ha,hb,?_⟩
  intro X hx hi
  by_cases hxr : Touch r X R
  · exact Or.inl (pay X ⟨hx,hxr⟩)
  exact Or.inr (pay' X ⟨hx,hi.resolve_left hxr,hxr⟩)

end Group
end Exterior
