module

public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Free actions
-/

@[expose] public section

namespace IsospectralCore

/-- Freeness from absence of fixed points. -/
theorem isCancelSMul_of {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ (g : G) (x : X), g • x = x → g = 1) : IsCancelSMul G X where
  left_cancel' g _ _ e := smul_left_cancel g e
  right_cancel' a b x e := by
    have : (b⁻¹ * a) • x = x := by
      rw [mul_smul]; exact (congrArg (b⁻¹ • ·) e).trans (inv_smul_smul b x)
    have := h _ _ this
    rwa [inv_mul_eq_one, eq_comm] at this

end IsospectralCore
