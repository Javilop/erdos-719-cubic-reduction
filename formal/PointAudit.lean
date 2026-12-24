import Interfaces
import Census
import LastPoints

/-! Statements in terms of raw cardinalities and literal covering faces.
No hypothesis about the order of the underlying type is needed. -/

namespace PointAudit
open Finset
variable {α : Type*} [DecidableEq α] {F M : Finset (Finset α)} {r t ℓ : ℕ}

theorem truncate (hu : ∀ T ∈ F, T.card = r + 1) (hm : Pack r F M) (ht : 2 ≤ t) :
    ∃ V ⊆ F.biUnion id, V.card ≤ (r + 1 + t) * M.card ∧
      Pack r (F.filter fun T => T ⊆ V) M ∧
      (∀ R ∈ M, min t (count r (F.filter fun T => T ⊆ V) M R) = min t (count r F M R)) ∧
      (∀ k : ℕ, Budget r (F.filter fun T => T ⊆ V) k ↔ Budget r F k) := by
  obtain ⟨V,hv,hc,hp,ht',he⟩ := Exterior.compress hu (pack_iff.mp hm) ht
  have eq : F.filter (fun T => T ⊆ V) = Exterior.induced F V := by
    ext T
    rw [mem_filter, Exterior.mem_induced]
  refine ⟨V,hv,hc,?_,?_,?_⟩
  · rw [eq,pack_iff]
    exact hp
  · intro R hr
    rw [eq,count_eq,count_eq]
    exact ht' R hr
  · intro k
    rw [eq,budget_iff,budget_iff]
    exact he k

theorem six (hu : ∀ T ∈ F, T.card = 4) (hm : Pack 3 F M) :
    ∃ V ⊆ F.biUnion id, V.card ≤ 6 * M.card ∧
      Pack 3 (F.filter fun T => T ⊆ V) M ∧
      (∀ R ∈ M, count 3 (F.filter fun T => T ⊆ V) M R ≤ 1 ↔ count 3 F M R ≤ 1) ∧
      (∀ k : ℕ, Budget 3 (F.filter fun T => T ⊆ V) k ↔ Budget 3 F k) := by
  obtain ⟨V,hv,hc,hp,h,he⟩ := truncate hu hm (t := 2) le_rfl
  refine ⟨V,hv,hc,hp,?_,he⟩
  intro R hr
  have := h R hr
  omega

theorem basic (hr : 0 < r) (hu : ∀ T ∈ F, T.card = r + 1)
    (hm : Pack r F M) (hw : weak r F M ≤ ℓ) (hf : ¬ Budget r F (r * M.card)) :
    ∃ H ⊆ F, ∃ N : Finset (Finset α), Pack r H N ∧ weak r H N ≤ ℓ ∧
      ¬ Budget r H (r * N.card) ∧ N.card ≤ M.card ∧ (H.biUnion id).card + 1 ≤ 3 * N.card + r := by
  simp only [pack_iff, weak_iff, budget_iff] at hm hf hw ⊢
  exact Exterior.smaller_example hu hm hw hr hf

theorem restricted (hr : 3 ≤ r) (hu : ∀ T ∈ F, T.card = r + 1)
    (hm : Pack r F M) (hw : weak r F M ≤ ℓ) (hf : ¬ Budget r F (r * M.card)) :
    ∃ H ⊆ F, ∃ N : Finset (Finset α), Pack r H N ∧ weak r H N ≤ ℓ ∧
      ¬ Budget r H (r * N.card) ∧ N.card ≤ M.card ∧ (H.biUnion id).card + 3 ≤ 3 * N.card + r := by
  simp only [pack_iff, weak_iff, budget_iff] at hm hf hw ⊢
  obtain ⟨H,hs,N,hc,h⟩ := Exterior.minimum_exists hu hm hw hf
  exact ⟨H,hs,N,h.pack,h.few,h.fails,hc,Exterior.restricted_points h hr⟩

theorem pair (hr : 3 ≤ r) (hu : ∀ T ∈ F, T.card = r + 1)
    (hm : Pack r F M) (hw : weak r F M ≤ ℓ) (hf : ¬ Budget r F (r * M.card))
    (hmin : ∀ H ⊆ F, ∀ N : Finset (Finset α), N.card < M.card →
      Pack r H N → weak r H N ≤ ℓ → Budget r H (r * N.card))
    (R V : Finset α) (hR : R ∈ M) (hV : V ∈ M) (hne : R ≠ V) :
    ((R ∪ V) \ ((M.erase R).erase V).biUnion id).card ≤ 2 := by
  simp only [pack_iff, budget_iff, weak_iff] at hm hw hf hmin
  have h : Exterior.Minimal r F M ℓ := ⟨hu,hm,hw,hf,hmin⟩
  apply Exterior.pair_local h hr hR hV hne
  intro U hU h1 h2
  exact Exterior.mem_core (mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,hU⟩⟩)

theorem three (hu : ∀ T ∈ F, T.card = 4)
    (hm : Pack 3 F M) (hw : weak 3 F M ≤ ℓ) (hf : ¬ Budget 3 F (3 * M.card)) :
    ∃ H ⊆ F, ∃ N : Finset (Finset α), Pack 3 H N ∧ weak 3 H N ≤ ℓ ∧
      ¬ Budget 3 H (3 * N.card) ∧ N.card ≤ M.card ∧ (H.biUnion id).card ≤ 3 * N.card := by
  obtain ⟨H,hs,N,hn,hw',hf',hc,h⟩ := restricted (by decide : 3 ≤ 3) hu hm hw hf
  exact ⟨H,hs,N,hn,hw',hf',hc,by omega⟩

theorem best (hr : 3 ≤ r) (hu : ∀ T ∈ F, T.card = r + 1)
    (hm : Pack r F M) (hf : ¬ Budget r F (r * M.card))
    (hmin : ∀ H ⊆ F, ∀ N : Finset (Finset α), N.card < M.card →
      Pack r H N → Budget r H (r * N.card))
    (hb : ∀ N, Pack r F N → (N.biUnion id).card ≤ (M.biUnion id).card) :
    F.biUnion id = M.biUnion id := by
  simp only [pack_iff, budget_iff] at hm hf hmin hb
  apply Subset.antisymm
  · exact Exterior.spanning (m := M.card) ⟨hu,hf,hmin⟩ hr ⟨hm,rfl,hb⟩
  · intro z hz
    obtain ⟨T,ht,hz'⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨T,hm.sub ht,hz'⟩

theorem unrestricted (hr : 3 ≤ r) (hu : ∀ T ∈ F, T.card = r + 1)
    (hm : Pack r F M) (hf : ¬ Budget r F (r * M.card)) :
    ∃ H ⊆ F, ∃ N : Finset (Finset α), Pack r H N ∧
      ¬ Budget r H (r * N.card) ∧ N.card ≤ M.card ∧ (H.biUnion id).card + 3 ≤ 2 * N.card + r := by
  simp only [pack_iff, budget_iff] at hm hf ⊢
  have hw : Exterior.FewWeak r F M M.card := ⟨M, le_rfl,fun _ h hn => (hn h).elim⟩
  obtain ⟨H,hs,N,hc,h⟩ := Exterior.minimum_exists hu hm hw hf
  have hd : Exterior.Critical r H N.card := by
    refine ⟨h.unif,h.fails,?_⟩
    intro G hg L hl hp
    exact h.smaller G hg L hl hp ⟨L,hl.le.trans hc,fun _ h' hn => (hn h').elim⟩
  exact ⟨H,hs,N,h.pack,h.fails,hc,Exterior.all_points hd hr h.pack rfl⟩

theorem two (hu : ∀ T ∈ F, T.card = 4)
    (hm : Pack 3 F M) (hf : ¬ Budget 3 F (3 * M.card)) :
    ∃ H ⊆ F, ∃ N : Finset (Finset α), Pack 3 H N ∧
      ¬ Budget 3 H (3 * N.card) ∧ N.card ≤ M.card ∧ (H.biUnion id).card ≤ 2 * N.card := by
  obtain ⟨H,hs,N,hn,hf',hc,h⟩ := unrestricted (by decide : 3 ≤ 3) hu hm hf
  exact ⟨H,hs,N,hn,hf',hc,by omega⟩

end PointAudit
