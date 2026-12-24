import DeletePair

/-! Deriving the local union bound without any ordering assumption. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

variable {x u v y : α}

/-- Two points in each row are outside the other. -/
theorem spare (h : Minimal r F M ℓ) (hR : R ∈ M) (hV : V ∈ M)
    (hne : R ≠ V) (u : α) : ∃ y ∈ R, y ∉ V ∧ y ≠ u := by
  have he : 1 < (R \ V).card := by
    have := card_sdiff_add_card_inter R V
    have h' := h.pack.sep R hR V hV hne
    have hr := h.unif R (h.pack.sub hR)
    unfold Touch at h'
    omega
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp he
  by_cases e : z = u
  · subst z
    exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,hxz⟩
  exact ⟨z,(mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2,e⟩

theorem private_pick (h : Minimal r F M ℓ) (h3 : 3 ≤ r)
    (hR : R ∈ M) (hV : V ∈ M) (hne : R ≠ V)
    (hs : ∀ U ∈ M, U ≠ R → U ≠ V → U ⊆ core W)
    (hg : 2 < ((R ∪ V) \ core W).card) :
    ∃ u ∈ R, u ∉ core W ∧ u ∉ V := by
  by_contra hn
  have sub : (R ∪ V) \ core W ⊆ V \ core W := by
    intro w hw
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hw
    refine mem_sdiff.mpr ⟨?_,hb⟩
    rcases mem_union.mp ha with hr | hv
    · by_contra he
      exact hn ⟨w,hr,hb,he⟩
    exact hv
  exact Nat.not_lt_of_ge ((card_le_card sub).trans
    (at_two h h3 hV hR hne.symm (fun U hU h1 h2 => hs U hU h2 h1))) hg

theorem pair_local (h : Minimal r F M ℓ) (h3 : 3 ≤ r)
    (hR : R ∈ M) (hV : V ∈ M) (hne : R ≠ V)
    (hs : ∀ U ∈ M, U ≠ R → U ≠ V → U ⊆ core W) :
    ((R ∪ V) \ core W).card ≤ 2 := by
  by_contra! hg
  obtain ⟨u,hur,hu,huv⟩ := private_pick h h3 hR hV hne hs hg
  obtain ⟨v,hvv,hv,hvr⟩ := private_pick h h3 hV hR hne.symm
    (fun U hU h1 h2 => hs U hU h2 h1) (by rwa [union_comm])
  have hex : ∃ x ∈ R, x ∈ V ∧ x ∉ core W := by
    by_contra hn
    have small (A B : Finset α) (ha : A ∈ M) (hab : ∀ U ∈ M, U ≠ A → U ≠ B → U ⊆ core W)
        (hd : ∀ x ∈ A, x ∈ B → x ∈ core W) : (A \ core W).card ≤ 1 := by
      have hh := one_new (W := insert B W) h h3 ha (by
        intro U hU he
        by_cases e : U = B
        · exact mem_core (mem_insert.mpr (Or.inl e))
        intro w hw
        obtain ⟨L,hl,k⟩ := mem_biUnion.mp (hab U hU he e hw)
        exact mem_biUnion.mpr ⟨L,mem_insert_of_mem hl,k⟩)
      apply le_trans _ hh
      apply card_le_card
      intro w hw
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨h₁,?_⟩
      intro hw'
      obtain ⟨L,hl,k⟩ := mem_biUnion.mp hw'
      rcases mem_insert.mp hl with rfl | hl
      · exact h₂ (hd w h₁ k)
      exact h₂ (mem_biUnion.mpr ⟨L,hl,k⟩)
    have h1 := small R V hR hs (fun x ha hb => by
      by_contra he; exact hn ⟨x,ha,hb,he⟩)
    have h2 := small V R hV (fun U hU u1 u2 => hs U hU u2 u1) (fun x ha hb => by
      by_contra he; exact hn ⟨x,hb,ha,he⟩)
    rw [union_sdiff_distrib] at hg
    exact Nat.not_lt_of_ge ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) hg
  obtain ⟨x,hxr,hxv,hx⟩ := hex
  have hxu : x ≠ u := fun e => huv (e ▸ hxv)
  obtain ⟨T,ht,hxt,hut,hi,U,hU,hur',hj⟩ := two_free h h3 hR hxr hur hxu
  have e := (only_pair h hu hx hxu hs ht hxt hut U hU hj).resolve_left hur'
  subst U
  have hr := h.unif R (h.pack.sub hR)
  have he : 1 < (R ∩ V).card := by
    have hi₂ := two_miss hr (h.unif T ht) hi hj
    have := card_sdiff_add_card_inter R V
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp he
  have hex' : ∃ a ∈ R ∩ V, x ≠ a := by
    by_cases e : q = x
    · subst q; exact ⟨p,hp,hpq.symm⟩
    exact ⟨q,hq,Ne.symm e⟩
  obtain ⟨a,ha,hxa⟩ := hex'
  obtain ⟨ar,av⟩ := mem_inter.mp ha
  obtain ⟨y,hy,hy',hyu⟩ := spare h hR hV hne u
  obtain ⟨z,hz,hz',hzv⟩ := spare h hV hR hne.symm v
  exact twin_delete (y := y) (z := z) h h3 hR hV hne hs hu hv hx hxr hxv hxa
    ⟨ar,av,hy,hy',hur,huv,hyu⟩ ⟨av,ar,hz,hz',hvv,hvr,hzv⟩

end Exterior
