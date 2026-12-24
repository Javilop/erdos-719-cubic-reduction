import Direction

/-! Growth at the last two rows. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

variable {x u v y : α}

theorem one_miss (ht : T.card = r+1) (hi : Touch r T V) : (T \ V).card ≤ 1 := by
  have hc := card_sdiff_add_card_inter T V
  unfold Touch at hi
  omega

theorem hits_either (ht : T.card = r+1) (hi : Touch r T V)
    (hx : x ∈ T) (hu : u ∈ T) (hu' : u ∉ V) (hne : x ≠ u) : x ∈ V := by
  by_contra hn
  have he := one_lt_card.mpr
    ⟨x,mem_sdiff.mpr ⟨hx,hn⟩,u,mem_sdiff.mpr ⟨hu,hu'⟩,hne⟩
  exact Nat.not_lt_of_ge (one_miss ht hi) he

theorem two_miss (hr : R.card = r+1) (ht : T.card = r+1)
    (hi : Touch r T R) (hj : Touch r T V) : (R \ V).card ≤ 2 := by
  have hs : R \ V ⊆ (R \ T) ∪ (T \ V) := by
    intro w hw
    obtain ⟨h,h'⟩ := mem_sdiff.mp hw
    by_cases e : w ∈ T
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨e,h'⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h,e⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (one_miss hr (touch_symm hi)) (one_miss ht hj)))

theorem two_free (h : Minimal r F M ℓ) (h3 : 3 ≤ r) (hR : R ∈ M)
    (hx : x ∈ R) (hu : u ∈ R) (hne : x ≠ u) :
    ∃ T ∈ F, x ∈ T ∧ u ∈ T ∧ Touch r T R ∧
      ∃ V ∈ M, V ≠ R ∧ Touch r T V := by
  have hu' := mem_erase.mpr ⟨hne.symm,hu⟩
  have hs : 1 < ((R.erase x).erase u).card := by
    rw [card_erase_of_mem hu',card_erase_of_mem hx,h.unif R (h.pack.sub hR)]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
  obtain ⟨T,ht,d,hi,k⟩ := second_owner h h3 hR (mem_of_mem_erase (mem_of_mem_erase ha))
    (mem_of_mem_erase (mem_of_mem_erase hb)) hab
  have lift (a) (ha : a ∈ (R.erase x).erase u) (hp : Drops R a T) : x ∈ T ∧ u ∈ T :=
    ⟨hp.2 (mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase ha)).1.symm,hx⟩),
     hp.2 (mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,hu⟩)⟩
  obtain ⟨hx',hu''⟩ := d.elim (lift a ha) (lift b hb)
  exact ⟨T,ht,hx',hu'',hi,k⟩

theorem one_new (h : Minimal r F M ℓ) (h3 : 3 ≤ r) (hR : R ∈ M)
    (hs : ∀ V ∈ M, V ≠ R → V ⊆ core W) :
    (R \ core W).card ≤ 1 := by
  by_contra! h'
  obtain ⟨x,hx,u,hu,hne⟩ := one_lt_card.mp h'
  obtain ⟨T,ht,hx',hu',_,V,hv,hv',hi⟩ :=
    two_free h h3 hR (mem_sdiff.mp hx).1 (mem_sdiff.mp hu).1 hne
  have hun : u ∉ V := fun hu'' => (mem_sdiff.mp hu).2 (hs V hv hv' hu'')
  exact (mem_sdiff.mp hx).2 (hs V hv hv' (hits_either (h.unif T ht) hi hx' hu' hun hne))

theorem at_two (h : Minimal r F M ℓ) (h3 : 3 ≤ r) (hR : R ∈ M) (hV : V ∈ M)
    (hne : R ≠ V) (hs : ∀ U ∈ M, U ≠ R → U ≠ V → U ⊆ core W) :
    (R \ core W).card ≤ 2 := by
  have hr := h.unif R (h.pack.sub hR)
  have he : 1 < (R \ V).card := by
    have := card_sdiff_add_card_inter R V
    have h' := h.pack.sep R hR V hV hne
    unfold Touch at h'
    omega
  obtain ⟨x,hx,u,hu,hxu⟩ := one_lt_card.mp he
  obtain ⟨T,ht,hx',hu',hr',U,hU,huR,hi⟩ :=
    two_free h h3 hR (mem_sdiff.mp hx).1 (mem_sdiff.mp hu).1 hxu
  have hUV : U ≠ V := by
    rintro rfl
    exact (mem_sdiff.mp hx).2 (hits_either (h.unif T ht) hi hx' hu' (mem_sdiff.mp hu).2 hxu)
  have sub : R \ core W ⊆ R \ U := sdiff_subset_sdiff (Subset.refl _) (hs U hU huR hUV)
  exact (card_le_card sub).trans (two_miss hr (h.unif T ht) hr' hi)

end Exterior
