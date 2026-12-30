module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting an isometry of hyperbolic surfaces to the hyperbolic plane

Let `π₁ : ℍ → S₁` and `π₂ : ℍ → S₂` be Riemannian coverings. A Riemannian isometry `S₂ → S₁` lifts
to an isometry of `ℍ`, that is, to an element of `PGL(2, ℝ)`. If the fibres of `π₁` and `π₂` are the
orbits of two groups, the lift conjugates the second group into the first.
-/

@[expose] public section

namespace IsospectralCore

open Bundle TauCeti UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

variable {S₁ S₂ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁]
  [TopologicalSpace S₂] [ChartedSpace ℂ S₂]
  [RiemannianBundle (fun x : S₁ ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [RiemannianBundle (fun x : S₂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S₁] [IsManifold 𝓘(ℝ, ℂ) ∞ S₂]
  {π₁ : ℍ → S₁} {π₂ : ℍ → S₂}

/-- A continuous lift of a local isometry through a local isometry is a local isometry. -/
theorem lift_local (h₁ : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁) {q : ℍ → S₁}
    (hq : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q) (f : C(ℍ, ℍ)) (hf : π₁ ∘ f = q) :
    IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π₁ := h₁.isLocalDiffeomorph (by simp) le_rfl
  refine IsLocalRiemannianIsometry.of_comp_left (g := π₁) (by rw [hf]; exact hq) h₁ ?_
  have := hq.contMDiff
  rw [← hf] at this
  exact (IsLocalDiffeomorph.comp_contMDiff_iff hl f.continuous).1 this

/-- **An isometry of the quotients lifts to `PGL(2, ℝ)`.** -/
theorem exists_lift (h₁ : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁)
    (h₂ : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₂)
    (c₁ : IsCoveringMap π₁) (c₂ : IsCoveringMap π₂) (s₁ : Function.Surjective π₁)
    (F : RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S₂ S₁) :
    ∃ c : PGL(2, ℝ), ∀ z, π₁ (c • z) = F (π₂ z) := by
  have hF := F.isLocalRiemannianIsometry.comp h₂
  have hF' := F.symm.isLocalRiemannianIsometry.comp h₁
  let a₀ : ℍ := UpperHalfPlane.I
  obtain ⟨b₀, hb₀⟩ := s₁ (F (π₂ a₀))
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ := c₁.existsUnique_continuousMap_lifts
    ⟨F ∘ π₂, hF.contMDiff.continuous⟩ a₀ b₀ hb₀
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := c₂.existsUnique_continuousMap_lifts
    ⟨F.symm ∘ π₁, hF'.contMDiff.continuous⟩ b₀ a₀ (by
      change π₂ a₀ = F.symm (π₁ b₀); rw [hb₀]; simp)
  have hf' : π₁ ∘ f = F ∘ π₂ := hf
  have hg' : π₂ ∘ g = F.symm ∘ π₁ := hg
  have lf := lift_local h₁ hF f hf'
  have lg := lift_local h₂ hF' g hg'
  have gf : g ∘ f = id := by
    refine c₂.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id ?_ a₀ ?_
    · funext z
      have e1 := congrFun hg' (f z)
      have e2 := congrFun hf' z
      simp only [Function.comp_apply] at e1 e2 ⊢
      rw [e1, e2]; simp
    · simp [hf0, hg0]
  have iso : Isometry f := by
    intro x y
    apply le_antisymm
    · rw [← riemannianEDist_eq_edist, ← riemannianEDist_eq_edist]
      exact lf.riemannianEDist_le x y
    · have := lg.riemannianEDist_le (f x) (f y)
      rw [riemannianEDist_eq_edist, riemannianEDist_eq_edist] at this
      have ex : g (f x) = x := congrFun gf x
      have ey : g (f y) = y := congrFun gf y
      rwa [ex, ey] at this
  obtain ⟨c, hc⟩ := iso.exists_pgl_smul_eq
  exact ⟨c, fun z => by rw [hc]; exact congrFun hf' z⟩

omit [ChartedSpace ℂ S₁] [TopologicalSpace S₂] [ChartedSpace ℂ S₂]
  [RiemannianBundle (fun x : S₁ ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [RiemannianBundle (fun x : S₂ ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S₁] [IsManifold 𝓘(ℝ, ℂ) ∞ S₂] in
/-- **The lift conjugates the groups.** -/
theorem conj_of_lift {Γ : Type*} [Group Γ] [MulAction Γ ℍ] [ContinuousConstSMul Γ ℍ]
    (c₁ : IsCoveringMap π₁) (K₁ K₂ : Set Γ)
    (f₁ : ∀ z w, π₁ z = π₁ w → ∃ γ ∈ K₁, γ • w = z)
    (g₁ : ∀ γ ∈ K₁, ∀ z, π₁ (γ • z) = π₁ z)
    (g₂ : ∀ γ ∈ K₂, ∀ z, π₂ (γ • z) = π₂ z) (F : S₂ → S₁) (c : PGL(2, ℝ))
    (hc : ∀ z, π₁ (c • z) = F (π₂ z)) (γ : Γ) (hγ : γ ∈ K₂) :
    ∃ δ ∈ K₁, ∀ z : ℍ, c • γ • c⁻¹ • z = δ • z := by
  have key : ∀ z : ℍ, π₁ (c • γ • c⁻¹ • z) = π₁ z := fun z => by
    rw [hc, g₂ γ hγ, ← hc, smul_inv_smul]
  obtain ⟨δ, hδ, e⟩ := f₁ _ _ (key UpperHalfPlane.I)
  refine ⟨δ, hδ, fun z => ?_⟩
  have := c₁.eq_of_comp_eq (g₁ := fun z : ℍ => c • γ • c⁻¹ • z) (g₂ := fun z : ℍ => δ • z)
    (((continuous_const_smul c).comp (continuous_const_smul γ)).comp (continuous_const_smul c⁻¹))
    (continuous_const_smul δ) (by
      funext z; simp only [Function.comp_apply]; rw [key, g₁ δ hδ]) UpperHalfPlane.I e.symm
  exact congrFun this z

end IsospectralCore
