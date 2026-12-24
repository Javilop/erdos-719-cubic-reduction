import Interfaces
import LastPoints

/-!
Numerical consequences of the counting estimates in §§6–17 of the
original paper. The combinatorial inequalities are explicit inputs.
Here c is the number of unordered pairs of source rows. Its only use
is through the elementary upper bound 2c ≤ (p+b)².
-/

namespace PointAudit
open Exterior

theorem stability {s t b d D N a u : ℕ}
    (hD : D = d + b) (hb : b + t ≤ d)
    (hs : s ≤ N + 4 * D) (hne : D = 0 → s = 0)
    (hn : N ≤ (176 + 2 * 33) * (D * D)) (ha : a ≤ 14 * d)
    (hu : u ≤ s + t + b + a) :
    s ≤ 1000 * (d * d) ∧ s + t + b ≤ 1000 * (d * d) + d ∧ u ≤ 1015 * (d * d) := by
  have hD' : D ≤ 2 * d := by omega
  have hh := Nat.mul_le_mul hD' hD'
  rw [Nat.mul_assoc, Nat.mul_left_comm d 2 d, ← Nat.mul_assoc] at hh
  have hd : d ≤ d * d := Nat.le_mul_self d
  by_cases he : D = 0
  · have := hne he
    omega
  · omega

/-- Weak count p, rich defect d, books b, with s and t the two- and
three-mark counts. The last line of the premises is the census at §17. -/
theorem cubic_count {m ℓ p s t b d D c : ℕ}
    (hp : p ≤ ℓ) (hd : d < p) (hD : D = d + b)
    (hb : b + t ≤ d) (hs : s ≤ 1000 * (d * d))
    (hc : 2 * c ≤ (p + b) * (p + b))
    (hm : m ≤ p + s + t + b + 14 * d + 6 * (s + t) + 16 * b +
      24 * ((p + b) * s) + 9 * c + 16 * ((4 * D + 18 * D) * s) + 48 * (D * s)) :
    m ≤ 855050 * (ℓ * ℓ * ℓ) := by
  have hs' := hs.trans (Nat.mul_le_mul_left 1000 (Nat.mul_le_mul hd.le hd.le))
  have hps := Nat.mul_le_mul_left p hs'
  rw [Nat.mul_left_comm p 1000, ← Nat.mul_assoc p] at hps
  have hb' : p + b ≤ 2 * p := by omega
  have hps' := Nat.mul_le_mul_right s hb'
  rw [Nat.mul_assoc 2] at hps'
  have hc' := hc.trans (Nat.mul_le_mul hb' hb')
  rw [Nat.mul_assoc, Nat.mul_left_comm p 2 p, ← Nat.mul_assoc] at hc'
  have hDs := Nat.mul_le_mul_right s (show D ≤ 2 * p by omega)
  rw [Nat.mul_assoc 2] at hDs
  have hp2 := Nat.le_mul_self p
  have hp3 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by omega)
  have he := Nat.mul_le_mul (Nat.mul_le_mul hp hp) hp
  rw [Nat.add_mul (4 * D) (18 * D), Nat.mul_assoc 4, Nat.mul_assoc 18] at hm
  omega

variable {α : Type*} [DecidableEq α]

/-- These are hypotheses from the written parts of the paper. -/
def Census (m ℓ : ℕ) :=
  ∃ p s t b d D c N : ℕ,
    p ≤ ℓ ∧ d < p ∧ D = d + b ∧ b + t ≤ d ∧
    s ≤ N + 4 * D ∧ (D = 0 → s = 0) ∧ N ≤ (176 + 2 * 33) * (D * D) ∧
    2 * c ≤ (p + b) * (p + b) ∧
    m ≤ p + s + t + b + 14 * d + 6 * (s + t) + 16 * b +
      24 * ((p + b) * s) + 9 * c + 16 * ((4 * D + 18 * D) * s) + 48 * (D * s)

theorem conditional_cubic {F M : Family α} {ℓ : ℕ}
    (hu : ∀ T ∈ F, T.card = 4) (hm : Pack 3 F M) (hw : weak 3 F M ≤ ℓ)
    (hf : ¬ Budget 3 F (3 * M.card))
    (written : ∀ H ⊆ F, ∀ N, Minimal 3 H N ℓ → Census N.card ℓ) :
    ∃ H ⊆ F, ∃ N : Family α, Pack 3 H N ∧ weak 3 H N ≤ ℓ ∧ ¬ Budget 3 H (3 * N.card) ∧
      N.card ≤ M.card ∧ N.card ≤ 855050 * (ℓ * ℓ * ℓ) ∧
      (H.biUnion id).card ≤ 3 * N.card := by
  obtain ⟨H,hsub,N,hc,h⟩ := minimum_exists hu (pack_iff.mp hm) (weak_iff.mp hw)
    (mt budget_iff.mpr hf)
  obtain ⟨p,s,t,b,d,D,c,L,hp,hd,hD,hb,hs,hne,hn,hh,hm'⟩ := written H hsub N h
  have he := (stability (a := 0) (u := 0) hD hb hs hne hn (Nat.zero_le _) (Nat.zero_le _)).1
  have hv := restricted_points h (by decide)
  refine ⟨H,hsub,N,pack_iff.mpr h.pack,weak_iff.mpr h.few,mt budget_iff.mp h.fails,hc,
    cubic_count hp hd hD hb he hh hm',?_⟩
  change (core H).card ≤ 3 * N.card
  omega

end PointAudit
