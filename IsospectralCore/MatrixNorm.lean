module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic

/-!
# The squared Frobenius norm of a real two by two matrix

Submultiplicativity, and balancing a matrix of determinant one by conjugation, so that its norm is controlled by
its trace.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace IsospectralCore

open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The squared Frobenius norm. -/
def nsq (g : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2

theorem nsq_nonneg (g : M₂) : 0 ≤ nsq g := by unfold nsq; positivity

theorem nsq_mul_le (g h : M₂) : nsq (g * h) ≤ nsq g * nsq h := by
  simp only [nsq, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (g 0 0 * h 1 0 - g 0 1 * h 0 0), sq_nonneg (g 0 0 * h 1 1 - g 0 1 * h 0 1),
    sq_nonneg (g 1 0 * h 1 0 - g 1 1 * h 0 0), sq_nonneg (g 1 0 * h 1 1 - g 1 1 * h 0 1)]

theorem nsq_adjugate (g : M₂) : nsq g.adjugate = nsq g := by
  simp [nsq, adjugate_fin_two]; ring

/-- For determinant one, `‖g‖² = (trace g)² - 2 + (b - c)²`. -/
theorem nsq_eq (g : M₂) (h : g.det = 1) :
    nsq g = g.trace ^ 2 - 2 + (g 0 1 - g 1 0) ^ 2 := by
  rw [det_fin_two] at h
  simp only [nsq, trace_fin_two]; linear_combination -2*h

theorem two_le_nsq (g : M₂) (h : g.det = 1) : 2 ≤ nsq g := by
  rw [det_fin_two] at h
  simp only [nsq]; nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0)]

theorem scale (b c : ℝ) : ∃ l : ℝ, 0 < l ∧
    ((b * l ^ 2 - c * (l⁻¹) ^ 2) ^ 2 ≤ 1 ∨ (b * l ^ 2 - c * (l⁻¹) ^ 2) ^ 2 = -4 * (b * c)) := by
  suffices h : ∃ l : ℝ, 0 < l ∧ ((b * l - c * l⁻¹) ^ 2 ≤ 1 ∨ (b * l - c * l⁻¹) ^ 2 = -4 * (b*c)) by
    obtain ⟨l, hl, h⟩ := h
    refine ⟨√l, Real.sqrt_pos.2 hl, ?_⟩
    rwa [inv_pow, Real.sq_sqrt hl.le]
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨|c| + 1, by positivity, .inl ?_⟩
    have h : |c * (|c| + 1)⁻¹| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos (show 0 < |c| + 1 by positivity), ← div_eq_mul_inv,
        div_le_one (by positivity)]
      linarith
    have := (sq_le_one_iff_abs_le_one _).2 h
    simpa using this
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨(|b| + 1)⁻¹, by positivity, .inl ?_⟩
    have h : |b * (|b| + 1)⁻¹| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos (show 0 < |b| + 1 by positivity), ← div_eq_mul_inv,
        div_le_one (by positivity)]
      linarith
    have := (sq_le_one_iff_abs_le_one _).2 h
    simpa using this
  have hp : 0 < |c / b| := abs_pos.2 (div_ne_zero hc hb)
  refine ⟨√|c / b|, Real.sqrt_pos.2 hp, ?_⟩
  have hs : √|c / b| ^ 2 = |c / b| := Real.sq_sqrt hp.le
  have hl : √|c / b| ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  set l := √|c / b|
  rcases le_or_gt 0 (c / b) with h | h
  · left
    rw [abs_of_nonneg h] at hs
    have : b * l - c * l⁻¹ = 0 := by
      field_simp; rw [hs]; field_simp; ring
    rw [this]; norm_num
  · right
    rw [abs_of_neg h] at hs
    have : c * l⁻¹ = -(b * l) := by
      field_simp; rw [hs]; field_simp
    rw [this]
    calc (b * l - -(b * l)) ^ 2 = 4 * b ^ 2 * l ^ 2 := by ring
      _ = -4 * (b * c) := by rw [hs]; field_simp

theorem conj_diag (g : M₂) (l : ℝ) :
    (adjugate !![l⁻¹, 0; 0, l] * g * !![l⁻¹, 0; 0, l]) 0 1
      - (adjugate !![l⁻¹, 0; 0, l] * g * !![l⁻¹, 0; 0, l]) 1 0
      = g 0 1 * l ^ 2 - g 1 0 * (l⁻¹) ^ 2 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, g = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two g⟩
  simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem conj_shear (g : M₂) (hc : g 1 0 ≠ 0) (s : ℝ) (hs : s = (g 0 0 - g 1 1) / (2 * g 1 0)) :
    (adjugate !![1, s; 0, 1] * g * !![1, s; 0, 1]) 0 0
      = (adjugate !![1, s; 0, 1] * g * !![1, s; 0, 1]) 1 1 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, g = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two g⟩
  have h : 2 * c * s = a - d := by
    simp at hs hc; rw [hs]; field_simp
  simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; linarith

/-- Every determinant-one matrix is conjugate to one of norm controlled by its trace. -/
theorem balance (g : M₂) (h : g.det = 1) : ∃ k : M₂, k.det = 1 ∧
    (nsq (k.adjugate * g * k) ≤ g.trace ^ 2 - 1 ∨ nsq (k.adjugate * g * k) ≤ 2) := by
  have diag : ∀ g : M₂, g.det = 1 → (g 0 1 * g 1 0 < 0 → g 0 0 = g 1 1) →
      ∃ k : M₂, k.det = 1 ∧
      (nsq (k.adjugate * g * k) ≤ g.trace ^ 2 - 1 ∨ nsq (k.adjugate * g * k) ≤ 2) := by
    intro g h hs
    obtain ⟨l, hl, hh⟩ := scale (g 0 1) (g 1 0)
    have hl' := hl.ne'
    let k : M₂ := !![l⁻¹, 0; 0, l]
    have hk : k.det = 1 := by simp [k, det_fin_two_of, hl']
    refine ⟨k, hk, ?_⟩
    have hd : (k.adjugate * g * k).det = 1 := by simp [det_adjugate, hk, h]
    have ht : (k.adjugate * g * k).trace = g.trace := by
      rw [trace_mul_comm, ← mul_assoc, mul_adjugate, hk]; simp
    have e : (k.adjugate * g * k) 0 1 - (k.adjugate * g * k) 1 0
        = g 0 1 * l ^ 2 - g 1 0 * (l⁻¹) ^ 2 := conj_diag g l
    rw [nsq_eq _ hd, ht, e]
    rcases hh with hh | hh
    · left; linarith
    · rw [hh]
      rcases le_or_gt 0 (g 0 1 * g 1 0) with h0 | h0
      · left; linarith
      · right
        have := hs h0
        rw [det_fin_two] at h
        rw [trace_fin_two, this]; rw [this] at h
        nlinarith
  by_cases hc : g 1 0 = 0
  · exact diag g h (by simp [hc])
  · let s := (g 0 0 - g 1 1) / (2 * g 1 0)
    let k₀ : M₂ := !![1, s; 0, 1]
    have hk₀ : k₀.det = 1 := by simp [k₀, det_fin_two_of]
    obtain ⟨k, hk, H⟩ := diag (k₀.adjugate * g * k₀) (by simp [det_adjugate, hk₀, h]) (fun _ => conj_shear g hc s rfl)
    refine ⟨k₀ * k, by simp [hk, hk₀], ?_⟩
    have ht : (k₀.adjugate * g * k₀).trace = g.trace := by
      rw [trace_mul_comm, ← mul_assoc, mul_adjugate, hk₀]; simp
    rw [ht] at H
    simpa [adjugate_mul_distrib, mul_assoc] using H

end IsospectralCore
