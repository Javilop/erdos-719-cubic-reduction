import Anchors

/-! A secondary maximum keeps the number of packed points invariant under
one-row changes. The set of shared points and their incidences persist. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M N : Family α} {R T V : Finset α}
variable {r m : ℕ} {w z d : α}

structure Best (r : ℕ) (F M : Family α) (m : ℕ) : Prop where
  pack : Maximum r F M
  size : M.card = m
  best : ∀ N : Family α, Maximum r F N → (core N).card ≤ (core M).card

theorem best_exists (hp : Maximum r F M) : ∃ N, Best r F N M.card := by
  classical
  let G := F.powerset.filter (Maximum r F)
  have he : M ∈ G := mem_filter.mpr ⟨mem_powerset.mpr hp.sub,hp⟩
  obtain ⟨N,hn,h⟩ := G.exists_max_image (fun N => (core N).card) ⟨M,he⟩
  have hn' := (mem_filter.mp hn).2
  exact ⟨N,hn',le_antisymm (hp.bound N hn'.sub hn'.sep) (hn'.bound M hp.sub hp.sep),
    fun W hw => h W (mem_filter.mpr ⟨mem_powerset.mpr hw.sub,hw⟩)⟩

theorem keep_shared (hn : T ∉ M) (hs : ∀ w ∈ anchors M, w ∈ R → w ∈ T) :
    anchors M ⊆ anchors (swap M R T) := by
  intro w hw
  obtain ⟨A,ha,B,hb,hab,hw₁,hw₂⟩ := mem_anchors.mp hw
  apply mem_anchors.mpr
  by_cases ea : A = R
  · subst A
    exact ⟨T,mem_insert_self _ _,B,mem_insert_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩),
      fun e => hn (e.symm ▸ hb),hs w hw hw₁,hw₂⟩
  have ha' : A ∈ swap M R T := mem_insert_of_mem (mem_erase.mpr ⟨ea,ha⟩)
  by_cases eb : B = R
  · subst B
    exact ⟨A,ha',T,mem_insert_self _ _,fun e => hn (e ▸ ha),hw₁,hs w hw hw₂⟩
  exact ⟨A,ha',B,mem_insert_of_mem (mem_erase.mpr ⟨eb,hb⟩),hab,hw₁,hw₂⟩

theorem swap_back (hr : R ∈ M) (hn : T ∉ M) : swap (swap M R T) T R = M := by
  have hn' : T ∉ M.erase R := fun h => hn (mem_of_mem_erase h)
  rw [swap,swap,erase_insert hn',insert_erase hr]

theorem removed (hr : R ∈ M) (hn : T ∉ M) : R ∉ swap M R T := by
  intro h
  rcases mem_insert.mp h with e|h'
  · exact hn (e ▸ hr)
  · exact (mem_erase.mp h').1 rfl

theorem shared_stays (hr : R ∈ M) (hn : T ∉ M) (hd : R.erase d = T.erase z)
    (hz : z ∉ core M) (he : d ∉ core (swap M R T)) : anchors (swap M R T) = anchors M := by
  have hd' : d ∉ anchors M := by
    intro h
    obtain ⟨A,ha,B,hb,hab,hw₁,hw₂⟩ := mem_anchors.mp h
    by_cases ea : A = R
    · subst A
      exact he (mem_core (R := B) (mem_insert_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩)) hw₂)
    exact he (mem_core (R := A) (mem_insert_of_mem (mem_erase.mpr ⟨ea,ha⟩)) hw₁)
  have hz' : z ∉ anchors (swap M R T) := by
    intro h
    obtain ⟨A,ha,B,hb,hab,hw₁,hw₂⟩ := mem_anchors.mp h
    rcases mem_insert.mp ha with ea|ha'
    · rcases mem_insert.mp hb with eb|hb'
      · exact hab (ea.trans eb.symm)
      · exact hz (mem_core (mem_of_mem_erase hb') hw₂)
    · exact hz (mem_core (mem_of_mem_erase ha') hw₁)
  apply Subset.antisymm
  · nth_rw 2 [← swap_back hr hn]
    exact keep_shared (removed hr hn) fun w hw hwt => by
      have hh : w ∈ T.erase z := mem_erase.mpr ⟨show w ≠ z from fun e => hz' (e ▸ hw),hwt⟩
      rw [← hd] at hh
      exact mem_of_mem_erase hh
  · exact keep_shared hn fun w hw hwr => by
      have hh : w ∈ R.erase d := mem_erase.mpr ⟨show w ≠ d from fun e => hd' (e ▸ hw),hwr⟩
      rw [hd] at hh
      exact mem_of_mem_erase hh

structure Move (r : ℕ) (F M : Family α) (R T : Finset α) (z d : α) : Prop where
  row : R ∈ M
  page : T ∈ pages r F M R
  new : z ∈ T
  out : z ∉ core M
  old : d ∈ R
  off : d ∉ T
  eq : R.erase d = T.erase z

namespace Move
variable (p : Move r F M R T z d)
include p

theorem next_max (hb : Best r F M m) : Maximum r F (swap M R T) :=
  swap_max hb.pack p.row p.page

theorem subset : insert z (core M) ⊆ insert d (core (swap M R T)) := by
  intro w hw
  by_cases e : w = d
  · exact mem_insert.mpr (Or.inl e)
  apply mem_insert_of_mem
  have ht : T ∈ swap M R T := mem_insert_self _ _
  rcases mem_insert.mp hw with hh | hh
  · exact mem_core ht (hh.symm ▸ p.new)
  obtain ⟨X,hx,hwx⟩ := mem_biUnion.mp hh
  by_cases h : X = R
  · subst X
    have hu : w ∈ R.erase d := mem_erase.mpr ⟨e,hwx⟩
    rw [p.eq] at hu
    exact mem_core ht (mem_of_mem_erase hu)
  exact mem_core (mem_insert_of_mem (mem_erase.mpr ⟨h,hx⟩)) hwx

theorem next_best (hb : Best r F M m) : Best r F (swap M R T) m := by
  have hc := (card_le_card p.subset).trans (card_insert_le _ _)
  rw [card_insert_of_notMem p.out] at hc
  refine ⟨p.next_max hb,(swap_card p.row p.page).trans hb.size,?_⟩
  intro N hn
  exact (hb.best N hn).trans (Nat.le_of_succ_le_succ hc)

theorem exposed (hb : Best r F M m) : d ∉ core (swap M R T) := by
  intro hd
  have hc := card_le_card p.subset
  rw [card_insert_of_notMem p.out,insert_eq_of_mem hd] at hc
  exact (not_lt_of_ge (hb.best _ (p.next_max hb))) hc

theorem fixed (hb : Best r F M m) : anchors (swap M R T) = anchors M :=
  shared_stays p.row (mem_pages.mp p.page).2.1 p.eq p.out (p.exposed hb)

theorem base_id (hb : Best r F M m) (h : Critical r F m) (hr : 3 ≤ r) :
    R ∩ anchors M = T.erase z ∧ T ∩ anchors M = T.erase z := by
  have ha := shared_base_points h hr hb.pack hb.size p.row p.page p.new p.out
  have hd : d ∉ anchors M := by
    rw [← p.fixed hb]
    exact fun hd => p.exposed hb (anchors_sub _ hd)
  constructor
  · rw [← p.eq]
    apply Subset.antisymm
    · intro w hw
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨fun he => hd (he ▸ h₂),h₁⟩
    · exact subset_inter (erase_subset _ _) (p.eq.symm ▸ ha)
  · apply Subset.antisymm
    · intro w hw
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨fun e => p.out (e ▸ anchors_sub _ h₂),h₁⟩
    · exact subset_inter (erase_subset _ _) ha

end Move
end Exterior
