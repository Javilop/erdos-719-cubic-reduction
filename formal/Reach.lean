import Movement

/-! A row is active if finitely many exchanges can free an original point. -/
namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α]

inductive Reach (r : ℕ) (F M : Family α) : Family α → Prop
  | start : Reach r F M M
  | step {N : Family α} {R T : Finset α} {z d : α} (old : Reach r F M N)
      (move : Move r F N R T z d) : Reach r F M (swap N R T)

def Active (r : ℕ) (F M : Family α) (R : Finset α) :=
  ∃ N, Reach r F M N ∧ ∃ d ∈ R, d ∉ core N

variable {F M N : Family α} {R T V : Finset α} {r m : ℕ} {w z d : α}

theorem reachable_best (hb : Best r F M m) (p : Reach r F M N) :
    Best r F N m ∧ anchors N = anchors M := by
  induction p with
  | start => exact ⟨hb,rfl⟩
  | step _ move ih => exact ⟨move.next_best ih.1,(move.fixed ih.1).trans ih.2⟩

theorem heritage (h : Critical r F m) (hr : 3 ≤ r) (hb : Best r F M m)
    (p : Reach r F M N) :
    ∀ V ∈ N, ∃ U ∈ M, U ∩ anchors M = V ∩ anchors M ∧ (U = V ∨ Active r F M U) := by
  induction p with
  | start => exact fun V hv => ⟨V,hv,rfl,Or.inl rfl⟩
  | @step N R T z d old move ih =>
    intro V hv
    rcases mem_insert.mp hv with e | hv'
    · subst V
      obtain ⟨U,hu,hfixed,ha⟩ := ih R move.row
      obtain ⟨hn,he⟩ := reachable_best hb old
      obtain ⟨hleft,hright⟩ := move.base_id hn h hr
      rw [he] at hleft hright
      refine ⟨U,hu,hfixed.trans (hleft.trans hright.symm), Or.inr ?_⟩
      rcases ha with rfl | ha
      · exact ⟨_,Reach.step old move,d,move.old,move.exposed hn⟩
      exact ha
    · exact ih V (mem_of_mem_erase hv')

theorem mobile_cover (h : Critical r F m) (hr : 3 ≤ r) (hb : Best r F M m)
    (p : Reach r F M N) (ht : T ∈ F) (hz : z ∈ T) (he : z ∉ core N) :
    (T ∩ anchors M).card = r ∧
      ∃ U ∈ M, Active r F M U ∧ U ∩ anchors M = T ∩ anchors M := by
  obtain ⟨hn,ha⟩ := reachable_best hb p
  obtain ⟨V,hv,hp⟩ := exterior_page h.unif hn.pack ht hz he
  obtain ⟨d,hd,hdt,hde⟩ := swap_diff h.unif hn.pack hv hp hz he
  have move : Move r F N V T z d := ⟨hv,hp,hz,he,hd,hdt,hde⟩
  obtain ⟨hleft,hright⟩ := move.base_id hn h hr
  rw [ha] at hleft hright
  constructor
  · rw [hright,card_erase_of_mem hz,h.unif T ht,Nat.add_sub_cancel]
  · obtain ⟨U,hu,hfixed,hu'⟩ := heritage h hr hb p V hv
    refine ⟨U,hu,?_,hfixed.trans (hleft.trans hright.symm)⟩
    rcases hu' with rfl | hu'
    · exact ⟨_,Reach.step p move,d,move.old,move.exposed hn⟩
    exact hu'

theorem spanning (h : Critical r F m) (hr : 3 ≤ r) (hb : Best r F M m) :
    core F ⊆ core M := by
  classical
  intro z hz
  obtain ⟨T,ht,hzt⟩ := mem_biUnion.mp hz
  by_contra he
  let W := M.filter (Active r F M)
  let C := W.image (fun U => U ∩ anchors M)
  obtain ⟨_,U,hu,hact,_⟩ := mobile_cover h hr hb Reach.start ht hzt he
  have hn : W.Nonempty := ⟨U,mem_filter.mpr ⟨hu,hact⟩⟩
  have hsize : C.card ≤ r * W.card := calc
    C.card ≤ W.card := card_image_le
    _ ≤ r * W.card := Nat.le_mul_of_pos_left _ (by omega)
  apply critical_block h hb.pack hb.size (filter_subset _ M) hn C hsize
  intro V hv R hr' hvr
  obtain ⟨hrm,N,hp,d,hdr,hd⟩ := mem_filter.mp hr'
  by_cases hdv : d ∈ V
  · obtain ⟨hc,X,hx,hx',hxid⟩ := mobile_cover h hr hb hp hv hdv hd
    exact ⟨V ∩ anchors M,mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,hx'⟩,hxid⟩,hc,inter_subset_left⟩
  have hc := (mobile_cover h hr hb hp (hb.pack.sub hrm) hdr hd).1
  have hbase : V ∩ R ⊆ R.erase d := by
    intro w hw
    obtain ⟨hwv,hwr⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨fun e => hdv (e ▸ hwv),hwr⟩
  have hcard : (R.erase d).card = r := by
    rw [card_erase_of_mem hdr,h.unif R (hb.pack.sub hrm),Nat.add_sub_cancel]
  have hid := eq_of_subset_of_card_le hbase (hcard.le.trans hvr)
  have heq := (reachable_best hb hp).2
  have hdn : d ∉ anchors M := fun hdm => hd (anchors_sub _ (heq.symm ▸ hdm))
  refine ⟨R ∩ anchors M,mem_image_of_mem (fun A => A ∩ anchors M) hr',hc,?_⟩
  intro w hw
  obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hw
  have hu' : w ∈ R.erase d := mem_erase.mpr ⟨fun e => hdn (e ▸ hw₂),hw₁⟩
  rw [← hid] at hu'
  exact (mem_inter.mp hu').1

theorem unrestricted_points (h : Critical r F m) (hr : 3 ≤ r)
    (hp : Maximum r F M) (hc : M.card = m) :
    (core F).card + 1 ≤ 2 * m + r := by
  obtain ⟨N,hn⟩ := best_exists hp
  rw [hc] at hn
  have hb := connected_size (critical_minimum h hn.pack hn.size) (by omega)
  have hs := card_le_card (spanning h hr hn)
  rw [hn.size] at hb
  omega

theorem unrestricted_example (hu : Uniform r F) (hp : Maximum r F M)
    (hr : 3 ≤ r) (hbad : ¬ AtMost r F (r * M.card)) :
    ∃ H ⊆ F, ∃ N : Family α, Maximum r H N ∧ ¬ AtMost r H (r * N.card) ∧
      N.card ≤ M.card ∧ (core H).card + 1 ≤ 2 * N.card + r := by
  have hf : FewWeak r F M M.card := ⟨M, le_rfl,fun _ h hn => (hn h).elim⟩
  obtain ⟨H,hs,N,hc,h⟩ := minimum_exists hu hp hf hbad
  have hd : Critical r H N.card := by
    refine ⟨h.unif,h.fails,?_⟩
    intro G hg L hl hm
    exact h.smaller G hg L hl hm ⟨L,hl.le.trans hc,fun _ h' hn => (hn h').elim⟩
  exact ⟨H,hs,N,h.pack,h.fails,hc,unrestricted_points hd hr h.pack rfl⟩

theorem two_plus_two (hu : Uniform 3 F) (hp : Maximum 3 F M)
    (hbad : ¬ AtMost 3 F (3 * M.card)) :
    ∃ H ⊆ F, ∃ N : Family α, Maximum 3 H N ∧ ¬ AtMost 3 H (3 * N.card) ∧
      N.card ≤ M.card ∧ (core H).card ≤ 2 * N.card + 2 := by
  obtain ⟨H,hs,N,hm,hf,hc,h⟩ := unrestricted_example hu hp le_rfl hbad
  exact ⟨H,hs,N,hm,hf,hc,by omega⟩

end Exterior
