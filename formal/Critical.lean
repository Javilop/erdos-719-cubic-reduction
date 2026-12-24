import MinimumPoints

/-!
Unrestricted minimality uses no bound on the number of weak rows.
Deleting a patch covered with at most r faces per removed packed row
is impossible, for any maximum packing in such a family.
-/
namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M N W : Family α} {R T V : Finset α} {r : ℕ}

structure Critical (r : ℕ) (F : Family α) (m : ℕ) : Prop where
  unif : Uniform r F
  fails : ¬ AtMost r F (r * m)
  smaller : ∀ H ⊆ F, ∀ N : Family α, N.card < m →
    Maximum r H N → AtMost r H (r * N.card)

variable {m : ℕ}

theorem critical_minimum (h : Critical r F m) (hp : Maximum r F M) (hc : M.card = m) :
    Minimal r F M m := by
  refine ⟨h.unif,hp,⟨M,hc.le,?_⟩,by rw [hc]; exact h.fails,?_⟩
  · intro R hr hn
    exact (hn hr).elim
  · intro H hh N hn hmax _
    exact h.smaller H hh N (hn.trans_eq hc) hmax

theorem critical_block (h : Critical r F m) (hp : Maximum r F M) (hc : M.card = m)
    (hw : W ⊆ M) (hn : W.Nonempty) (C : Family α) (hb : C.card ≤ r * W.card)
    (cover : ∀ T ∈ F, ∀ V ∈ W, Touch r T V → ∃ B ∈ C, B.card = r ∧ B ⊆ T) : False := by
  have he : (M \ W).card + W.card = m := (card_sdiff_add_card_eq_card hw).trans hc
  have hj := card_pos.mpr hn
  obtain ⟨D,hd,hcover⟩ := h.smaller _ (fun _ ht => (mem_avoiding.mp ht).1) _
    (show (M \ W).card < m by omega) (avoid_max h.unif hp hw)
  apply h.fails
  refine ⟨D ∪ C,?_,?_⟩
  · have hsize := (card_union_le D C).trans (Nat.add_le_add hd hb)
    rwa [← Nat.mul_add,he] at hsize
  intro T ht
  by_cases hv : ∃ V ∈ W, Touch r T V
  · obtain ⟨V,hv,hv'⟩ := hv
    obtain ⟨B,hbc,hh⟩ := cover T ht V hv hv'
    exact ⟨B,mem_union.mpr (Or.inr hbc),hh⟩
  · have ha : T ∈ avoiding r F W :=
      mem_avoiding.mpr ⟨ht,fun V hu he' => hv ⟨V,hu,he'⟩⟩
    obtain ⟨B,hbd,hh⟩ := hcover T ha
    exact ⟨B,mem_union.mpr (Or.inl hbd),hh⟩

theorem critical_row (h : Critical r F m) (hp : Maximum r F M) (hc : M.card = m)
    (ht : T ∈ M) (C : Family α) (hb : C.card ≤ r)
    (cover : ∀ V ∈ F, Touch r V T → ∃ B ∈ C, B.card = r ∧ B ⊆ V) : False := by
  apply critical_block h hp hc (singleton_subset_iff.mpr ht) (singleton_nonempty T) C
  · simpa using hb
  intro V hv X hx
  rw [mem_singleton.mp hx]
  exact cover V hv

def swap (M : Family α) (R T : Finset α) := insert T (M.erase R)

theorem swap_card (hr : R ∈ M) (ht : T ∈ pages r F M R) :
    (swap M R T).card = M.card := by
  have hn : T ∉ M.erase R := fun h => (mem_pages.mp ht).2.1 (mem_of_mem_erase h)
  rw [swap,card_insert_of_notMem hn,card_erase_add_one hr]

theorem swap_max (hp : Maximum r F M) (hr : R ∈ M) (ht : T ∈ pages r F M R) :
    Maximum r F (swap M R T) := by
  obtain ⟨hf,_,_,ho⟩ := mem_pages.mp ht
  refine ⟨insert_subset hf (Subset.trans (erase_subset _ _) hp.sub),?_ ,?_⟩
  · have hs : Separated r (M.erase R) := fun U hu V hv =>
      hp.sep U (mem_of_mem_erase hu) V (mem_of_mem_erase hv)
    exact add_sep hs fun V hv htv =>
      (mem_erase.mp hv).1 (ho V (mem_of_mem_erase hv) htv)
  · rw [swap_card hr ht]
    exact hp.bound

theorem swap_diff (h : Uniform r F) (hp : Maximum r F M) (hr : R ∈ M)
    (ht : T ∈ pages r F M R) {z : α} (hz : z ∈ T) (he : z ∉ core M) :
    ∃ d ∈ R, d ∉ T ∧ R.erase d = T.erase z := by
  obtain ⟨hf,_,ha,_⟩ := mem_pages.mp ht
  obtain ⟨hs,hc⟩ := exterior_base h hr hf hz he ha
  have hd := h R (hp.sub hr)
  obtain ⟨d,hdr⟩ := sdiff_nonempty_of_card_lt_card
    (show (T.erase z).card < R.card by omega)
  obtain ⟨hd',hn⟩ := mem_sdiff.mp hdr
  have hdt : d ∉ T := fun hut => hn (mem_erase.mpr
    ⟨by rintro rfl; exact he (mem_core hr hd'),hut⟩)
  refine ⟨d,hd',hdt,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro w hw
    exact mem_erase.mpr ⟨by rintro rfl; exact hn hw, hs hw⟩
  · rw [card_erase_of_mem hd']
    omega

end Exterior
