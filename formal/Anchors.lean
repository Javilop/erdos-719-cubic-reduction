import Critical

/-! Any exterior page in an unrestricted minimum violation has all
of its base points in at least two packed rows. -/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M : Family α} {R T U V : Finset α}
variable {r m : ℕ} {w x y z d : α}

def Shared (M : Family α) (w : α) : Prop :=
  ∃ X ∈ M, ∃ Y ∈ M, X ≠ Y ∧ w ∈ X ∧ w ∈ Y

noncomputable def anchors (M : Family α) : Finset α := by
  classical
  exact (core M).filter (Shared M)

theorem mem_anchors : w ∈ anchors M ↔ Shared M w := by
  classical
  unfold anchors
  rw [mem_filter,and_iff_right_of_imp]
  rintro ⟨X,hx,_,_,_,hw,_⟩
  exact mem_core hx hw

theorem anchors_sub (M : Family α) : anchors M ⊆ core M := by
  intro w hw
  obtain ⟨X,hx,_,_,_,h,_⟩ := mem_anchors.mp hw
  exact mem_core hx h

theorem alone (hr : R ∈ M) (hw : w ∈ R) (hn : w ∉ anchors M) :
    ∀ V ∈ M, w ∈ V → V = R := by
  intro V hv hwv
  by_contra he
  exact hn (mem_anchors.mpr ⟨V,hv,R,hr,he,hwv,hw⟩)

theorem missing_point (ht : T.card = r + 1) (hv : V.card = r + 1)
    (htv : Touch r V T) (hne : V ≠ T) :
    ∃ a ∈ T, a ∉ V ∧ T.erase a ⊆ V := by
  have hn : ¬ T ⊆ V := fun hs =>
    hne (eq_of_subset_of_card_le hs (by omega)).symm
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
  have hs : V ∩ T ⊆ T.erase a := by
    intro w hw
    obtain ⟨hwv,hwt⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨by rintro rfl; exact ha' hwv,hwt⟩
  have hc : (T.erase a).card = r := by rw [card_erase_of_mem ha,ht,Nat.add_sub_cancel]
  have he := eq_of_subset_of_card_le hs (hc.le.trans htv)
  exact ⟨a,ha,ha',he ▸ inter_subset_left⟩

theorem top_extension (h : Uniform r F) (hp : Maximum r F M) (hr : R ∈ M)
    (ht : T ∈ F) (hzt : z ∈ T) (hz : z ∉ core M)
    (hw : w ∈ R) (hn : w ∉ anchors M) (hd : R.erase d = T.erase z)
    (hv : V ∈ F) (hzv : z ∈ V) (hwv : w ∈ V) (hne : V ≠ T) : d ∈ V := by
  obtain ⟨X,hx,hp'⟩ := exterior_page h hp hv hzv hz
  have hs := (exterior_base h hx hv hzv hz (mem_pages.mp hp').2.2.1).1
  have hwz : w ≠ z := fun e => hz (e ▸ mem_core hr hw)
  have ex := alone hr hw hn X hx (hs (mem_erase.mpr ⟨hwz,hwv⟩))
  subst X
  by_contra hdv
  have hu : V ⊆ T := by
    intro a ha
    by_cases he : a = z
    · exact he.symm ▸ hzt
    have hrd : a ∈ R.erase d :=
      mem_erase.mpr ⟨by rintro rfl; exact hdv ha,hs (mem_erase.mpr ⟨he,ha⟩)⟩
    rw [hd] at hrd
    exact mem_of_mem_erase hrd
  exact hne (eq_of_subset_of_card_le hu (by rw [h _ ht,h _ hv]))

theorem shared_base_points (h : Critical r F m) (hr : 3 ≤ r)
    (hp : Maximum r F M) (hc : M.card = m) (hR : R ∈ M)
    (hT : T ∈ pages r F M R) (hz : z ∈ T) (he : z ∉ core M) :
    T.erase z ⊆ anchors M := by
  intro w hw
  by_contra hn
  obtain ⟨htf,_,htr,_⟩ := mem_pages.mp hT
  have ht := h.unif T htf
  obtain ⟨hd,hcard⟩ := exterior_base h.unif hR htf hz he htr
  obtain ⟨d,_,hdt,hde⟩ := swap_diff h.unif hp hR hT hz he
  have hcnt : 1 < ((T.erase z).erase w).card := by
    rw [card_erase_of_mem hw,hcard]
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hcnt
  have hxt := mem_of_mem_erase (mem_of_mem_erase hx)
  have hyt := mem_of_mem_erase (mem_of_mem_erase hy)
  have hyx : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm,hyt⟩
  let D := (T.erase x).erase y
  let B := insert d D
  let C := insert B (D.image (fun a => T.erase a))
  have hdc : D.card = r - 1 := by
    rw [show D = (T.erase x).erase y from rfl,card_erase_of_mem hyx,card_erase_of_mem hxt,ht]
    omega
  have hbc : B.card = r := by
    have nd : d ∉ D := fun hh => hdt (mem_of_mem_erase (mem_of_mem_erase hh))
    rw [show B = insert d D from rfl,card_insert_of_notMem nd,hdc]
    omega
  have hcost : C.card ≤ r := by
    calc
      C.card ≤ (D.image (fun a => T.erase a)).card + 1 := card_insert_le _ _
      _ ≤ D.card + 1 := Nat.add_le_add_right card_image_le _
      _ ≤ r := by omega
  have hzd : z ∈ D := mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hy)).1.symm,
    mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1.symm,hz⟩⟩
  have hwd : w ∈ D := mem_erase.mpr ⟨(mem_erase.mp hy).1.symm,
    mem_erase.mpr ⟨(mem_erase.mp hx).1.symm,mem_of_mem_erase hw⟩⟩
  have hfaces (a : α) (ha : a ∈ D) : T.erase a ∈ C :=
    mem_insert_of_mem (mem_image_of_mem (fun b => T.erase b) ha)
  apply critical_row h (swap_max hp hR hT) ((swap_card hR hT).trans hc)
    (mem_insert_self T (M.erase R)) C hcost
  intro V hv htv
  by_cases hv' : V = T
  · subst V
    exact ⟨T.erase z,hfaces z hzd,hcard,erase_subset _ _⟩
  obtain ⟨a,ha,_,hs⟩ := missing_point ht (h.unif V hv) htv hv'
  by_cases had : a ∈ D
  · exact ⟨T.erase a,hfaces a had,by rw [card_erase_of_mem ha,ht,Nat.add_sub_cancel],hs⟩
  have hdv : D ⊆ V := by
    intro b hb
    apply hs
    exact mem_erase.mpr ⟨by rintro rfl; exact had hb,mem_of_mem_erase (mem_of_mem_erase hb)⟩
  have hev := top_extension h.unif hp hR htf hz he (hd hw) hn hde hv
    (hdv hzd) (hdv hwd) hv'
  exact ⟨B,mem_insert_self _ _,hbc,insert_subset hev hdv⟩

end Exterior
