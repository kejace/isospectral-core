module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import Mathlib.Tactic

/-!
# Traces of elements of `PSL(2, ℝ)`

The trace of a lift to `SL(2, ℝ)` of an element of order two, four or six, conjugation by an invertible matrix, and
the bound on the trace of an element which fixes a point of the hyperbolic plane.
-/

@[expose] public section

namespace IsospectralCore

open Matrix TauCeti UpperHalfPlane
open scoped MatrixGroups

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The projection to `PSL(2, ℝ)`. -/
def pr : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' _

theorem coe1 (g h : SL(2, ℝ)) : (g * h).1 = g.1 * h.1 := rfl
theorem cneg (g : SL(2, ℝ)) : (-g).1 = -g.1 := SpecialLinearGroup.coe_neg g
theorem diag_neg_one : scalar (Fin 2) (-1 : ℝ) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pr_eq_one {g : SL(2, ℝ)} : pr g = 1 ↔ g.1 = 1 ∨ g.1 = -1 := by
  rw [pr, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    have hr' : (r - 1) * (r + 1) = 0 := by
      simp only [Fintype.card_fin] at hr; linear_combination hr
    rcases mul_eq_zero.1 hr' with h' | h'
    · left; rw [← h, show r = 1 by linarith]; simp
    · right; rw [← h, show r = -1 by linarith]; exact diag_neg_one
  · rintro (h | h)
    · exact ⟨1, by simp, by rw [h]; simp⟩
    · exact ⟨-1, by simp, by rw [h]; exact diag_neg_one⟩

theorem pr_neg (g : SL(2, ℝ)) : pr (-g) = pr g := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, pr_eq_one]
  right
  have : (-g)⁻¹ * g = -1 := by
    rw [inv_mul_eq_iff_eq_mul]; simp
  rw [this]; simp

theorem sq_eq (g : M₂) (h : g.det = 1) : g * g = g.trace • g - 1 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, g = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two g⟩
  rw [det_fin_two_of] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> linarith

theorem trace_of_order_two {g : SL(2, ℝ)} (h : orderOf (pr g) = 2) : g.1.trace = 0 := by
  have h1 : pr (g * g) = 1 := by
    have := pow_orderOf_eq_one (pr g)
    rwa [h, pow_two, ← map_mul] at this
  have h0 : pr g ≠ 1 := fun e => by rw [e, orderOf_one] at h; omega
  rw [Ne, pr_eq_one, not_or] at h0
  rw [pr_eq_one, coe1, sq_eq _ g.2] at h1
  by_contra ht
  rcases h1 with h1 | h1
  · have e : g.1 = (2 / g.1.trace) • (1 : M₂) := by
      have : g.1.trace • g.1 = (2 : ℝ) • (1 : M₂) := by
        rw [sub_eq_iff_eq_add] at h1; rw [h1, two_smul]
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have hd := g.2
    set r := 2 / g.1.trace
    rw [e, det_smul, Fintype.card_fin, det_one, mul_one] at hd
    have hr' : (r - 1) * (r + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.1 hr' with h' | h'
    · exact h0.1 (by rw [e, show r = 1 by linarith, one_smul])
    · exact h0.2 (by rw [e, show r = -1 by linarith, _root_.neg_smul, one_smul])
  · have : g.1.trace • g.1 = 0 := by simpa using h1
    rcases smul_eq_zero.1 this with h' | h'
    · exact ht h'
    · have := g.2; rw [h'] at this; simp at this

theorem trace_of_order_four {g : SL(2, ℝ)} (h : orderOf (pr g) = 4) : g.1.trace ^ 2 = 2 := by
  have h1 : orderOf (pr (g * g)) = 2 := by
    rw [map_mul, ← pow_two, orderOf_pow_of_dvd (by norm_num) (by rw [h]; norm_num), h]
  have := trace_of_order_two h1
  rw [coe1, sq_eq _ g.2, trace_sub, trace_smul] at this
  simp at this; linarith

theorem trace_of_order_six {g : SL(2, ℝ)} (h : orderOf (pr g) = 6) : g.1.trace ^ 2 = 3 := by
  have h1 : orderOf (pr (g * g * g)) = 2 := by
    rw [map_mul, map_mul, ← pow_two, ← pow_succ, orderOf_pow_of_dvd (by norm_num)
      (by rw [h]; norm_num), h]
  have h2 := trace_of_order_two h1
  rw [coe1, coe1, sq_eq _ g.2, sub_mul, smul_mul_assoc,
    sq_eq _ g.2, one_mul, trace_sub, trace_smul, trace_sub, trace_smul] at h2
  simp at h2
  have h3 : g.1.trace * (g.1.trace ^ 2 - 3) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exfalso
    have : pr (g * g) = 1 := by
      rw [pr_eq_one, coe1, sq_eq _ g.2, h4]; right; simp
    rw [map_mul, ← pow_two] at this
    have := orderOf_dvd_of_pow_eq_one this
    rw [h] at this; omega
  · linarith

/-- Conjugation by an invertible matrix, on `SL(2, ℝ)`. -/
noncomputable def cj (k : M₂) (hk : k.det ≠ 0) : SL(2, ℝ) →* SL(2, ℝ) :=
  MonoidHom.mk' (fun g => ⟨k * g.1 * k⁻¹, by
    rw [det_mul, det_mul, g.2, mul_one, ← det_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk),
      det_one]⟩) (fun g h => by
    apply Subtype.ext
    change k * (g.1 * h.1) * k⁻¹ = (k * g.1 * k⁻¹) * (k * h.1 * k⁻¹)
    calc _ = k * g.1 * (k⁻¹ * k) * h.1 * k⁻¹ := by
          rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hk)]; simp only [mul_assoc, one_mul]
      _ = _ := by simp only [mul_assoc])

theorem coe_cj (k : M₂) (hk : k.det ≠ 0) (g : SL(2, ℝ)) : (cj k hk g).1 = k * g.1 * k⁻¹ := rfl

/-- A matrix fixing a point of the upper half-plane has squared trace at most four. -/
theorem trace_sq_le_of_fix (g : SL(2, ℝ)) (z : ℍ) (h : g • z = z) : g.1.trace ^ 2 ≤ 4 := by
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [UpperHalfPlane.coe_specialLinearGroup_apply] at h1
  have hd := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  have hd' : ((g.1 1 0 : ℝ) : ℂ) * z + ((g.1 1 1 : ℝ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using hd
  rw [div_eq_iff (by simpa using hd')] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  have hy := z.im_pos
  have hdet := g.2
  rw [det_fin_two] at hdet
  rw [trace_fin_two]
  set x := z.re
  set y := z.im
  set a := g.1 0 0
  set b := g.1 0 1
  set c := g.1 1 0
  set d := g.1 1 1
  have e1 : a - d = 2 * c * x := by
    have : y * (a - d - 2 * c * x) = 0 := by linear_combination him
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hy.ne'
    · linarith
  have e2 : b = -c * (x ^ 2 + y ^ 2) := by linear_combination hre - x * e1
  have : (a + d) ^ 2 = 4 - 4 * (c * y) ^ 2 := by
    calc (a + d) ^ 2 = (a - d) ^ 2 + 4 * (a * d - b * c) + 4 * b * c := by ring
      _ = _ := by rw [hdet, e1, e2]; ring
  rw [this]; nlinarith [sq_nonneg (c * y)]

end IsospectralCore
