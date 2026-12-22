import Mathlib.Data.Finset.Card

/-!
The common exchange in §11 of "A cubic reduction" and §13 of
"Three weak rows". All rows are actual sets. Neither the two petals
nor their chosen points are assumed distinct across the two classes.
-/

namespace Crossing
open Finset

abbrev Row (α : Type*) := Finset α
variable {α : Type*} [DecidableEq α]

def Avoid (U V : Row α) : Prop := (U ∩ V).card ≤ 2

def Packing (M : Finset (Row α)) : Prop :=
  ∀ v ∈ M, ∀ w ∈ M, v ≠ w → Avoid v w

def Maximum (F M : Finset (Row α)) : Prop :=
  ∀ N ⊆ F, Packing N → N.card ≤ M.card

/-- All owners of T in the given packing belong to the indicated set.
We do not require equality of the owner set and the indicated set. -/
def Supported (F M : Finset (Row α)) (T : Row α) (byRows : Finset (Row α)) : Prop :=
  T ∈ F ∧ ∀ v ∈ M, 3 ≤ (T ∩ v).card → v ∈ byRows

theorem flip {v w : Row α} (h : Avoid v w) : Avoid w v := by
  unfold Avoid
  rw [inter_comm]
  exact h

/-- Common data for a retained arrow from K ∪ A to L ∪ A. -/
structure Arrow (α : Type*) [DecidableEq α] where
  K : Row α
  L : Row α
  A : Row α
  h : α
  g : α
  u : α
  sizeK : K.card = 2
  sizeL : L.card = 2
  sizeA : A.card = 2
  kl : Disjoint K L
  ka : Disjoint K A
  la : Disjoint L A
  hl : h ∈ L
  uk : u ∈ K
  gl : g ∉ L
  ga : g ∉ A

namespace Arrow
variable (a : Arrow α)

/-- A clean petal point. The tip g may be in K. -/
def Clean (p : α) : Prop := p ∉ a.K ∧ p ∉ a.L ∧ p ∉ a.A ∧ p ≠ a.g

/-- x is used in the original petal A and p is used in the other petal.
The unused point of that other petal is called mate. -/
structure Arm where
  x : α
  p : α
  mate : α
  xa : x ∈ a.A
  fresh : a.Clean p
  spare : a.Clean mate
  diff : p ≠ mate

def V := a.K ∪ a.A
def Z := a.L ∪ a.A
def E := insert a.u (insert a.h a.A)

def leftRow (l : a.Arm) := insert l.p (insert l.mate a.K)
def rightRow (r : a.Arm) := insert r.p (insert r.mate a.L)
def T (l : a.Arm) := insert l.x (insert l.p a.K)
def S (r : a.Arm) := insert r.x (insert r.p a.L)
def leftPage (l : a.Arm) := insert a.h (insert l.mate a.K)
def rightPage (r : a.Arm) := insert a.g (insert r.mate a.L)

def Base (F M : Finset (Row α)) : Prop :=
  a.V ∈ M ∧ a.Z ∈ M ∧ Supported F M a.E {a.V, a.Z}

def Left (F M : Finset (Row α)) (l : a.Arm) : Prop :=
  a.leftRow l ∈ M ∧ Supported F M (a.T l) {a.V, a.leftRow l} ∧
  Supported F M (a.leftPage l) {a.leftRow l}

def Right (F M : Finset (Row α)) (r : a.Arm) : Prop :=
  a.rightRow r ∈ M ∧ Supported F M (a.S r) {a.Z, a.rightRow r} ∧
  Supported F M (a.rightPage r) {a.rightRow r}

private theorem off {B C : Row α} {x y : α} (h : Disjoint B C) :
    Avoid (insert x (insert y B)) C := by
  have hs : insert x (insert y B) ∩ C ⊆ ({x, y} : Row α) := by
    intro w hw
    obtain ⟨hb, hc⟩ := mem_inter.mp hw
    simp only [mem_insert, mem_singleton] at hb ⊢
    rcases hb with g | g | g
    · exact Or.inl g
    · exact Or.inr g
    exact False.elim (disjoint_left.mp h g hc)
  exact (card_le_card hs).trans card_le_two

private theorem opposite {B C : Row α} {x y : α} (h : Disjoint B C) :
    Avoid (insert x B) (insert y C) := by
  have hs : insert x B ∩ insert y C ⊆ ({x, y} : Row α) := by
    intro w hw
    obtain ⟨hb, hc⟩ := mem_inter.mp hw
    simp only [mem_insert, mem_singleton] at hb hc ⊢
    exact hb.elim Or.inl (fun g => hc.elim Or.inr (fun q => False.elim (disjoint_left.mp h g q)))
  exact (card_le_card hs).trans card_le_two

private theorem same {B C : Row α} {x y : α} (hb : B.card = 2) (hx : x ∉ C)
    (hy : y ∉ C) : Avoid (insert x (insert y B)) C := by
  have hs : insert x (insert y B) ∩ C ⊆ B := by
    intro w hw
    obtain ⟨hh, hc⟩ := mem_inter.mp hw
    simp only [mem_insert] at hh
    rcases hh with rfl | rfl | h
    · exact False.elim (hx hc)
    · exact False.elim (hy hc)
    exact h
  exact (card_le_card hs).trans hb.le

/-- The ten required comparisons, in insertion order. -/
theorem geometry (l r : a.Arm) (diff : l.mate ≠ r.mate) :
    Avoid (a.T l) (a.S r) ∧ Avoid (a.T l) a.E ∧ Avoid (a.T l) (a.leftPage l) ∧
    Avoid (a.T l) (a.rightPage r) ∧ Avoid (a.S r) a.E ∧
    Avoid (a.S r) (a.leftPage l) ∧ Avoid (a.S r) (a.rightPage r) ∧
    Avoid a.E (a.leftPage l) ∧ Avoid a.E (a.rightPage r) ∧
    Avoid (a.leftPage l) (a.rightPage r) := by
  have hk : a.h ∉ a.K := disjoint_left.mp a.kl.symm a.hl
  have ha : a.h ∉ a.A := disjoint_left.mp a.la a.hl
  have ul : a.u ∉ a.L := disjoint_left.mp a.kl a.uk
  have xk : l.x ∉ a.K := disjoint_left.mp a.ka.symm l.xa
  have yl : r.x ∉ a.L := disjoint_left.mp a.la.symm r.xa
  have xh : l.x ≠ a.h := fun h => ha (h ▸ l.xa)
  have xm : l.x ≠ l.mate := fun h => l.spare.2.2.1 (h ▸ l.xa)
  have ph : l.p ≠ a.h := fun h => l.fresh.2.1 (h.symm ▸ a.hl)
  have yg : r.x ≠ a.g := fun h => a.ga (h ▸ r.xa)
  have yn : r.x ≠ r.mate := fun h => r.spare.2.2.1 (h ▸ r.xa)
  have zu : r.p ≠ a.u := fun h => r.fresh.1 (h.symm ▸ a.uk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply off
    rw [S, disjoint_insert_right, disjoint_insert_right]
    exact ⟨disjoint_left.mp a.ka.symm r.xa, r.fresh.1, a.kl⟩
  · apply opposite
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [ph, l.fresh.2.2.1], hk, a.ka⟩
  · apply same a.sizeK
    · simp [leftPage, xh, xm, xk]
    · simp [leftPage, ph, l.diff, l.fresh.1]
  · apply flip
    apply off
    rw [T, disjoint_insert_right, disjoint_insert_right]
    exact ⟨disjoint_left.mp a.la.symm l.xa, l.fresh.2.1, a.kl.symm⟩
  · rw [E, insert_comm]
    apply opposite
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [zu, r.fresh.2.2.1], ul, a.la⟩
  · apply flip
    apply off
    rw [S, disjoint_insert_right, disjoint_insert_right]
    exact ⟨disjoint_left.mp a.ka.symm r.xa, r.fresh.1, a.kl⟩
  · apply same a.sizeL
    · simp [rightPage, yg, yn, yl]
    · simp [rightPage, r.fresh.2.2.2, r.diff, r.fresh.2.1]
  · apply off
    rw [leftPage, disjoint_insert_right, disjoint_insert_right]
    exact ⟨ha, l.spare.2.2.1, a.ka.symm⟩
  · apply off
    rw [rightPage, disjoint_insert_right, disjoint_insert_right]
    exact ⟨a.ga, r.spare.2.2.1, a.la.symm⟩
  · apply opposite
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [diff, l.spare.2.1], r.spare.1, a.kl⟩

private def Ready (F R : Finset (Row α)) (n : ℕ) : Prop :=
  R ⊆ F ∧ Packing R ∧ R.card = n

private theorem grow {F R : Finset (Row α)} {p : Row α} {n : ℕ}
    (size : ∀ q ∈ F, q.card = 4) (hp : p ∈ F)
    (h : Ready F R n) (avoid : ∀ q ∈ R, Avoid p q) :
    Ready F (insert p R) (n + 1) := by
  have fresh : p ∉ R := by
    intro hm
    have hh := avoid p hm
    unfold Avoid at hh
    rw [inter_self, size p hp] at hh
    omega
  refine ⟨insert_subset hp h.1, ?_, by rw [card_insert_of_notMem fresh, h.2.2]⟩
  intro v hv w hw ne
  rcases mem_insert.mp hv with rfl | ha <;> rcases mem_insert.mp hw with rfl | hb
  · exact False.elim (ne rfl)
  · exact avoid w hb
  · exact flip (avoid v ha)
  exact h.2.1 v ha w hb ne

private theorem outside {F M D : Finset (Row α)} {p : Row α}
    (hp : Supported F M p D) {R : Finset (Row α)} (sub : D ⊆ R) :
    ∀ q ∈ M \ R, Avoid p q := by
  intro q hq
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hq
  have h : ¬ 3 ≤ (p ∩ q).card := fun hc => hn (sub (hp.2 q hm hc))
  unfold Avoid
  omega

variable {F M : Finset (Row α)} {l r : a.Arm}

/-- Replace the four indicated rows by five actual members.
No hypothesis of maximality is used in the construction. -/
theorem fiveForFour (size : ∀ q ∈ F, q.card = 4) (sub : M ⊆ F) (pk : Packing M)
    (base : a.Base F M) (lc : a.Left F M l) (rc : a.Right F M r)
    (diff : l.mate ≠ r.mate) :
    ∃ R ⊆ F, Packing R ∧ R.card = M.card + 1 := by
  let D : Finset (Row α) := {a.V, a.Z, a.leftRow l, a.rightRow r}
  have bound : D.card ≤ 4 := by
    have h := card_insert_le a.V ({a.Z, a.leftRow l, a.rightRow r} : Finset (Row α))
    have h' := card_insert_le a.Z ({a.leftRow l, a.rightRow r} : Finset (Row α))
    have h'' : ({a.leftRow l, a.rightRow r} : Finset (Row α)).card ≤ 2 := card_le_two
    unfold D
    omega
  have keep : M \ D ⊆ M := sdiff_subset
  have start : Ready F (M \ D) (M \ D).card :=
    ⟨keep.trans sub, fun v hv w hw => pk v (keep hv) w (keep hw), rfl⟩
  obtain ⟨ts, te, tl, tr, se, sl, sr, el, er, lr⟩ := a.geometry l r diff
  have a1 := grow size rc.2.2.1 start (outside rc.2.2 (by simp [D]))
  have a2 := grow size lc.2.2.1 a1 (by
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact lr
    exact outside lc.2.2 (R := D) (by simp [D]) q h)
  have a3 := grow size base.2.2.1 a2 (by
    intro q hq
    simp only [mem_insert] at hq
    rcases hq with rfl | rfl | h
    · exact el
    · exact er
    exact outside base.2.2 (R := D) (by simp [D]) q h)
  have a4 := grow size rc.2.1.1 a3 (by
    intro q hq
    simp only [mem_insert] at hq
    rcases hq with rfl | rfl | rfl | h
    · exact se
    · exact sl
    · exact sr
    exact outside rc.2.1 (R := D) (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [D]) q h)
  have a5 := grow size lc.2.1.1 a4 (by
    intro q hq
    simp only [mem_insert] at hq
    rcases hq with rfl | rfl | rfl | rfl | h
    · exact ts
    · exact te
    · exact tl
    · exact tr
    exact outside lc.2.1 (R := D) (by simp [D]) q h)
  obtain ⟨hsub, hpack, hcard⟩ := a5
  have hc := card_sdiff_add_card_inter M D
  have hd := card_le_card (inter_subset_right (s₁ := M) (s₂ := D))
  obtain ⟨R, hr, hR⟩ := exists_subset_card_eq ((by omega :
      M.card + 1 ≤ (M \ D).card + 1 + 1 + 1 + 1 + 1).trans hcard.ge)
  exact ⟨R, hr.trans hsub, fun v hv w hw => hpack v (hr hv) w (hr hw), hR⟩

theorem forcedMate (size : ∀ q ∈ F, q.card = 4) (sub : M ⊆ F) (pk : Packing M)
    (mx : Maximum F M) (base : a.Base F M) (lc : a.Left F M l) (rc : a.Right F M r) :
    l.mate = r.mate := by
  by_contra h
  obtain ⟨R, hr, pr, cr⟩ := a.fiveForFour size sub pk base lc rc h
  have hc := mx R hr pr
  omega

/-- If there is a left crossing, there is at most one right neighbor.
Indeed any two right neighbors contain L and the same additional point. -/
theorem uniqueRight (size : ∀ q ∈ F, q.card = 4) (sub : M ⊆ F) (pk : Packing M)
    (mx : Maximum F M) (base : a.Base F M) (lc : a.Left F M l)
    {r' : a.Arm} (rc : a.Right F M r) (rc' : a.Right F M r') :
    a.rightRow r = a.rightRow r' := by
  have he := (a.forcedMate size sub pk mx base lc rc).symm.trans
    (a.forcedMate size sub pk mx base lc rc')
  by_contra ne
  have hs : insert r.mate a.L ⊆ a.rightRow r ∩ a.rightRow r' := by
    apply subset_inter
    · exact subset_insert _ _
    rw [he]
    exact subset_insert _ _
  have bound := (card_le_card hs).trans (pk _ rc.1 _ rc'.1 ne)
  rw [card_insert_of_notMem r.spare.2.1, a.sizeL] at bound
  omega

/-- A low endpoint, counting distinct neighboring rows rather than witnesses. -/
theorem lowEndpoint (size : ∀ q ∈ F, q.card = 4) (sub : M ⊆ F) (pk : Packing M)
    (mx : Maximum F M) (base : a.Base F M) :
    (∀ i j, a.Left F M i → a.Left F M j → a.leftRow i = a.leftRow j) ∨
    (∀ i j, a.Right F M i → a.Right F M j → a.rightRow i = a.rightRow j) := by
  by_cases h : ∃ i, a.Left F M i
  · obtain ⟨i, hi⟩ := h
    exact Or.inr (fun _ _ => a.uniqueRight size sub pk mx base hi)
  exact Or.inl (fun i _ hi _ => False.elim (h ⟨i, hi⟩))

/-- The two-cycle specialization uses the same neighboring petal
in reversed order. This implies unequal unused points. -/
theorem twoCycles (size : ∀ q ∈ F, q.card = 4) (sub : M ⊆ F) (pk : Packing M)
    (base : a.Base F M) (lc : a.Left F M l) (rc : a.Right F M r)
    (reversed : r.mate = l.p) :
    ∃ R ⊆ F, Packing R ∧ R.card = M.card + 1 :=
  a.fiveForFour size sub pk base lc rc (fun h => l.diff (reversed.symm.trans h.symm))

#print axioms geometry
#print axioms fiveForFour
#print axioms forcedMate
#print axioms uniqueRight
#print axioms lowEndpoint
#print axioms twoCycles
end Arrow
end Crossing
