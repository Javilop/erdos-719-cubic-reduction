import Twin

/-! Any two rows together can introduce at most two points. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

variable {x u v y : α} {g : Finset α → Prop}

theorem only_pair (h : Minimal r F M ℓ)
    (hu : u ∉ core W) (hx : x ∉ core W) (hxu : x ≠ u)
    (hs : ∀ U ∈ M, U ≠ R → U ≠ V → U ⊆ core W) (ht : T ∈ F) (hxt : x ∈ T) (hut : u ∈ T)
    (U : Finset α) (hU : U ∈ M) (hi : Touch r T U) : U = R ∨ U = V := by
  by_contra! e
  have sub := hs U hU e.1 e.2
  exact hx (sub (hits_either (h.unif T ht) hi hxt hut (fun he => hu (sub he)) hxu))

theorem prepare (h : Minimal r F M ℓ) (hR : R ∈ M) (s : Side R V a u y)
    (hu : u ∉ core W) (hx : x ∉ core W) (hxu : x ≠ u)
    (hxR : x ∈ R) (hxV : x ∈ V) (hxa : x ≠ a)
    (hs : ∀ U ∈ M, U ≠ R → U ≠ V → U ⊆ core W)
    (hf : ∀ T, g T → T ∈ F)
    (hd : ∀ T, g T → Touch r T R → Drops R a T ∨ Drops R y T) :
    Group r F M R V a u y g ∧
    ∀ T, g T → Touch r T R → ∀ U ∈ M, Touch r T U → U = R ∨ U = V := by
  have claim (T) (ht : g T) (hi : Touch r T R) :
      ∀ U ∈ M, Touch r T U → U = R ∨ U = V := by
    refine only_pair h hu hx hxu hs (hf T ht) ?_ ?_
    · rcases hd T ht hi with e | e
      · exact e.2 (mem_erase.mpr ⟨hxa,hxR⟩)
      exact e.2 (mem_erase.mpr ⟨by rintro rfl; exact s.yV hxV,hxR⟩)
    · rcases hd T ht hi with e | e
      · exact e.2 (mem_erase.mpr ⟨s.au.symm,s.uR⟩)
      exact e.2 (mem_erase.mpr ⟨s.yu.symm,s.uR⟩)
  refine ⟨⟨hR,s,hd,?_⟩,claim⟩
  intro T ht hi hn
  have he : T ≠ R := by
    intro e
    rcases hd T ht hi with hp | hp
    · exact hp.1 (e.symm ▸ s.aR)
    exact hp.1 (e.symm ▸ s.yR)
  refine mem_pages.mpr ⟨hf T ht,fun hm => h.pack.sep T hm R hR he hi,hi,?_⟩
  intro U hU hu'
  exact (claim T ht hi U hU hu').resolve_right (fun ev => hn (ev ▸ hu'))

theorem twin_delete (h : Minimal r F M ℓ) (h3 : 3 ≤ r)
    (hR : R ∈ M) (hV : V ∈ M) (hne : R ≠ V)
    (hs : ∀ U ∈ M, U ≠ R → U ≠ V → U ⊆ core W)
    (hu : u ∉ core W) (hv : v ∉ core W) (hx : x ∉ core W)
    (hxR : x ∈ R) (hxV : x ∈ V) (hxa : x ≠ a)
    (s : Side R V a u y) (t : Side V R a v z) : False := by
  obtain ⟨C,hc,pay⟩ := leave_two (h.unif R (h.pack.sub hR)) h3 s.aR s.yR s.ay
  obtain ⟨D,hd,pay'⟩ := leave_two (h.unif V (h.pack.sub hV)) h3 t.aR t.yR t.ay
  let g := fun X => X ∈ F ∧ ¬ Hit r (C ∪ D) X
  have hf : ∀ X, g X → X ∈ F := fun _ h => h.1
  obtain ⟨l,own⟩ := prepare h hR s hu hx (fun e => s.uV (e ▸ hxV)) hxR hxV hxa hs hf (by
    intro T ht hi
    exact (pay T (h.unif T ht.1) hi).resolve_left (fun k => ht.2 k.union))
  obtain ⟨j,_⟩ := prepare h hV t hv hx (fun e => t.uV (e ▸ hxR)) hxV hxR hxa
    (fun U hU n m => hs U hU m n) hf (by
      intro T ht hi
      exact (pay' T (h.unif T ht.1) hi).resolve_left (fun k => ht.2 k.other))
  obtain ⟨A,B,ha,hb,covers⟩ := Group.pay_both h l j hf hne own
  have hw : ({R,V} : Family α) ⊆ M := insert_subset hR (singleton_subset_iff.mpr hV)
  apply block h hw (insert_nonempty _ _) (insert A (insert B (C ∪ D)))
  · rw [card_insert_of_notMem (show R ∉ ({V} : Family α) by simpa using hne),card_singleton]
    have h₁ := card_insert_le A (insert B (C ∪ D))
    have h₂ := card_insert_le B (C ∪ D)
    have h₃ := card_union_le C D
    omega
  intro T ht U hu' hi
  by_cases k : Hit r (C ∪ D) T
  · exact (k.extra B).extra A
  have alt : Touch r T R ∨ Touch r T V :=
    (mem_insert.mp hu').elim (fun e => Or.inl (e ▸ hi))
      (fun hv' => Or.inr ((mem_singleton.mp hv') ▸ hi))
  rcases covers T ⟨ht,k⟩ alt with h | h
  · exact Hit.label ha h
  exact (Hit.label (C := C ∪ D) hb h).extra A

end Exterior
