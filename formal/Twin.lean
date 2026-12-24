import Group

/-! The two non-contacting witnesses force a common face across the pair. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

variable {x u v y : α} {g : Finset α → Prop}
namespace Group
variable (h : Minimal r F M ℓ) (left : Group r F M R V a u y g)
  (right : Group r F M V R a v z g) (ht : ∀ X, g X → X ∈ F)

include h left right ht in
theorem pay_side (hne : R ≠ V)
    (hT : g T) (hR : Touch r T R) (hV : Touch r T V)
    (ho : ∀ U ∈ M, Touch r T U → U = R ∨ U = V)
    (gp : g P) (pp : P ∈ pages r F M R) (pnt : ¬ Touch r P T)
    (gq : g Q) (pq : Q ∈ pages r F M V) (qnt : ¬ Touch r Q T)
    (X : Finset α) (gx : g X) (xr : Touch r X R) :
    T.erase a ⊆ X ∨ Q.erase v ⊆ X := by
  obtain ⟨tr,hut,he⟩ := joint h left right ht hT hR hV
  obtain ⟨tv,hvt,_⟩ := joint h right left ht hT hV hR
  by_cases xv : Touch r X V
  · have eq := (joint h left right ht gx xr xv).2.2
    exact Or.inl (by rw [eq,← he]; exact erase_subset _ _)
  have xp := left.single X gx xr xv
  have hr := h.unif R (h.pack.sub left.row)
  have hv := h.unif V (h.pack.sub right.row)
  have hc := h.unif T (ht T hT)
  have hq := h.unif Q (ht Q gq)
  have pr := (mem_pages.mp pp).2.2.1
  have qv := (mem_pages.mp pq).2.2.1
  have ex := left.residual X gx xr
  by_cases xt : Touch r X T
  · have hp := h.unif P (ht P gp)
    obtain ⟨da,hu,hy⟩ := left.shape.avoid hr tr (left.residual P gp pr) pnt
    have huq := right.shape.split hv hc hut left.shape.uV tv (right.residual Q gq qv) qnt
    have hit := two_conflict h left.row right.row hne (ht T hT) ho pp pq pnt qnt
    have hn := left.shape.finish hp hq hu huq hy da.1 hit qv ex (same h left.row pp xp) xv
    exact Or.inl (keeps hc (touch_symm xt) (tr.2 (mem_erase.mpr
      ⟨left.shape.ay,left.shape.aR⟩)) hn)
  have hnv := left.shape.split hr hc hvt right.shape.uV tr ex xt
  have hvq := (right.shape.avoid hv tv (right.residual Q gq qv) qnt).2.1
  have hix := two_conflict h left.row right.row hne (ht T hT) ho xp pq xt qnt
  exact Or.inr (keeps hq (touch_symm hix) hvq hnv)


include h left right ht in
theorem pay_both (hne : R ≠ V)
    (owners : ∀ X, g X → Touch r X R → ∀ U ∈ M, Touch r X U → U = R ∨ U = V) :
    ∃ A B : Finset α, A.card = r ∧ B.card = r ∧
       ∀ X, g X → Touch r X R ∨ Touch r X V → A ⊆ X ∨ B ⊆ X := by
  rcases either_pay h left right ht with ok | ⟨T,hT,hR,hV,P,gp,pp,pnt⟩
  · exact ok
  rcases either_pay h right left ht with ⟨A,B,ha,hb,pay⟩ | ⟨S,hS,sV,sR,Q,gq,pq,qns⟩
  · exact ⟨A,B,ha,hb,fun X gx hx => pay X gx hx.symm⟩
  have he := (joint h left right ht hS sR sV).2.2.trans
    (joint h left right ht hT hR hV).2.2.symm
  subst S
  obtain ⟨tr,hut,_⟩ := joint h left right ht hT hR hV
  obtain ⟨tv,hvt,_⟩ := joint h right left ht hT hV hR
  have hr := h.unif R (h.pack.sub left.row)
  have hv := h.unif V (h.pack.sub right.row)
  have hc := h.unif T (ht T hT)
  have hp := h.unif P (ht P gp)
  have hq := h.unif Q (ht Q gq)
  have ep := left.residual P gp (mem_pages.mp pp).2.2.1
  have eq := right.residual Q gq (mem_pages.mp pq).2.2.1
  have huq := right.shape.split hv hc hut left.shape.uV tv eq qns
  have hup := (left.shape.avoid hr tr ep pnt).2.1
  have hvq := (right.shape.avoid hv tv eq qns).2.1
  have ho := owners T hT hR
  have hit := two_conflict h left.row right.row hne (ht T hT) ho pp pq pnt qns
  have lab : P.erase u = Q.erase v := by
    refine eq_of_subset_of_card_le ?_ (by rw [miss_face hp hup,miss_face hq hvq])
    intro w hw
    have hn := left.shape.split hr hc hvt right.shape.uV tr ep pnt
    exact mem_erase.mpr ⟨by rintro rfl; exact hn (mem_of_mem_erase hw),keeps hp hit hup huq hw⟩
  have hat := tr.2 (mem_erase.mpr ⟨left.shape.ay,left.shape.aR⟩)
  refine ⟨T.erase a,Q.erase v,miss_face hc hat,miss_face hq hvq,?_⟩
  intro X gx hx
  rcases hx with xr | xv
  · exact pay_side h left right ht hne hT hR hV ho gp pp pnt gq pq qns X gx xr
  rw [← lab]
  exact pay_side h right left ht hne.symm hT hV hR (fun U hu hi => (ho U hu hi).symm)
    gq pq qns gp pp pnt X gx xv

end Group
end Exterior
