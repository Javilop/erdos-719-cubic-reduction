import Guards

/-!
Choose a shared point a and expose two directions at each of two
rows. The other exposed point y is specific to its side, as is u.
-/

namespace Exterior
open Finset
variable {α : Type*} [DecidableEq α] {F M W : Family α} {R V T P Q : Finset α}
variable {r ℓ : ℕ} {a b d z : α}

variable {x u v y : α}

structure Side (R V : Finset α) (a u y : α) : Prop where
  aR : a ∈ R
  aV : a ∈ V
  yR : y ∈ R
  yV : y ∉ V
  uR : u ∈ R
  uV : u ∉ V
  yu : y ≠ u

namespace Side

omit [DecidableEq α] in
theorem au (s : Side R V a u y) : a ≠ u :=
  fun e => s.uV (e ▸ s.aV)

omit [DecidableEq α] in
theorem ay (s : Side R V a u y) : a ≠ y :=
  fun e => s.yV (e ▸ s.aV)

theorem unique (s : Side R V a u y) (ht : T.card = r+1) (hi : Touch r T V)
    (e : Drops R a T ∨ Drops R y T) : Drops R y T := by
  apply e.resolve_left
  intro hd
  have h₁ := hd.2 (mem_erase.mpr ⟨s.au.symm,s.uR⟩)
  have h₂ := hd.2 (mem_erase.mpr ⟨s.ay.symm,s.yR⟩)
  exact s.yV (hits_either ht hi h₂ h₁ s.uV s.yu)

theorem avoid (s : Side R V a u y) (hr : R.card = r+1)
    (htr : Drops R y T) (e : Drops R a P ∨ Drops R y P) (hnt : ¬ Touch r P T) :
    Drops R a P ∧ u ∈ P ∧ y ∈ P := by
  have ha := e.resolve_right (fun k => hnt (share hr s.yR k.2 htr.2))
  exact ⟨ha,ha.2 (mem_erase.mpr ⟨s.au.symm,s.uR⟩),ha.2 (mem_erase.mpr ⟨s.ay.symm,s.yR⟩)⟩

theorem split (s : Side R V a u y) (hr : R.card = r+1) (ht : T.card = r+1)
    (hvt : v ∈ T) (hvr : v ∉ R)
    (htr : Drops R y T) (e : Drops R a P ∨ Drops R y P)
    (hnt : ¬ Touch r P T) : v ∉ P := by
  have hd := (s.avoid hr htr e hnt).1
  have hat := htr.2 (mem_erase.mpr ⟨s.ay,s.aR⟩)
  intro hv
  apply hnt
  apply share ht hat _ (erase_subset _ _)
  have sub : T.erase v ⊆ R := by
    have hh := insert_subset hvt htr.2
    have hn : v ∉ R.erase y := fun h => hvr (mem_of_mem_erase h)
    have hcard : (insert v (R.erase y)).card = T.card := by
      rw [card_insert_of_notMem hn,miss_face hr s.yR,ht]
    have eq := eq_of_subset_of_card_le hh hcard.ge
    intro w hw
    obtain ⟨ne,hwt⟩ := mem_erase.mp hw
    rw [← eq] at hwt
    exact mem_of_mem_erase ((mem_insert.mp hwt).resolve_left ne)
  intro w hw
  obtain ⟨ne,hwt⟩ := mem_erase.mp hw
  by_cases h : w = v
  · exact h.symm ▸ hv
  exact hd.2 (mem_erase.mpr ⟨ne,sub (mem_erase.mpr ⟨h,hwt⟩)⟩)

/-- A private neighbour meeting the common contact can only omit a
if both sides have a private neighbour avoiding that contact. -/
theorem finish (s : Side R V a u y) (hp : P.card = r+1) (hq : Q.card = r+1)
    (hu : u ∈ P) (huq : u ∉ Q) (hy : y ∈ P) (ha : a ∉ P)
    (hpq : Touch r P Q) (hqv : Touch r Q V) {S : Finset α}
    (hs : Drops R a S ∨ Drops R y S)
    (hps : Touch r P S) (hsv : ¬ Touch r S V) : a ∉ S := by
  intro hat
  have hn := (hs.resolve_left (fun h => h.1 hat)).1
  have sub := keeps hp hpq hu huq
  have hy' := sub (mem_erase.mpr ⟨s.yu,hy⟩)
  have vs := keeps hq hqv hy' s.yV
  have ss := keeps hp hps hy hn
  let D := (P.erase u).erase y
  have hh : insert a D ⊆ S ∩ V := by
    refine insert_subset (mem_inter.mpr ⟨hat,s.aV⟩) ?_
    intro z hz
    obtain ⟨hzy,hzp⟩ := mem_erase.mp hz
    exact mem_inter.mpr ⟨ss (mem_erase.mpr ⟨hzy,mem_of_mem_erase hzp⟩),
      vs (mem_erase.mpr ⟨hzy,sub hzp⟩)⟩
  apply hsv
  apply le_trans _ (card_le_card hh)
  have hna : a ∉ D := fun he => ha (mem_of_mem_erase (mem_of_mem_erase he))
  have hyu := mem_erase.mpr ⟨s.yu,hy⟩
  rw [card_insert_of_notMem hna,show D = (P.erase u).erase y from rfl,card_erase_of_mem hyu,
    miss_face hp hu]
  omega

end Side
end Exterior
