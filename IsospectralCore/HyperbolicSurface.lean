module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.Geometry.Manifold.Quotient.Isospectral.Spectrum
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass

/-!
# Closed hyperbolic surfaces

Closed orientable hyperbolic surfaces, and what it means for two of them to be isospectral or isometric.
-/

@[expose] public section

noncomputable section

namespace IsospectralCore

open Bundle TauCeti UpperHalfPlane Module
open scoped Manifold ContDiff

/-- A closed oriented hyperbolic surface: a compact connected smooth surface which is orientable,
with a smooth Riemannian metric for which it is covered by the hyperbolic plane through a local
isometry. -/
structure ClosedHyperbolicSurface where
  /-- The underlying space. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace ℂ carrier]
  [manifold : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  orientable : Nonempty (HomologicalOrientation carrier ℂ 2)
  /-- The metric. -/
  metric : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : carrier ↦ TangentSpace 𝓘(ℝ, ℂ) x)
  hyperbolic : letI : RiemannianBundle (fun x : carrier ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
      ⟨metric.toRiemannianMetric⟩
    ∃ p : ℍ → carrier, IsCoveringMap p ∧ IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p

namespace ClosedHyperbolicSurface

instance : CoeSort ClosedHyperbolicSurface Type := ⟨carrier⟩

attribute [instance] topology charted manifold t2 compact connected

variable (X : ClosedHyperbolicSurface)

instance : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨X.metric.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContMDiffRiemannianBundle X.metric
instance : IsContinuousRiemannianBundle ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  Bundle.instIsContinuousRiemannianBundle X.metric.toContinuousRiemannianMetric
instance : MeasurableSpace X := borel _
instance : BorelSpace X := ⟨rfl⟩

/-- The nonnegative self-adjoint Laplacian on `L²(X)`. -/
abbrev laplacian := Manifold.SobolevH1.negLaplacian 𝓘(ℝ, ℂ) X

/-- The `μ`-eigenspace of the Laplacian. -/
abbrev eigenspace (μ : ℝ) := (X.laplacian.subScalar μ).ker

/-- Two surfaces are isospectral if their Laplacians have the same spectrum with the same
multiplicities. -/
def Isospectral (X Y : ClosedHyperbolicSurface) : Prop :=
  X.laplacian.spectrum = Y.laplacian.spectrum ∧
    ∀ μ : ℝ, Nonempty (X.eigenspace μ ≃ₗ[ℝ] Y.eigenspace μ)

/-- Two surfaces are isometric if there is a diffeomorphism preserving the metrics. Orientation
may be reversed. -/
def Isometric (X Y : ClosedHyperbolicSurface) : Prop :=
  Nonempty (RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X Y)

end ClosedHyperbolicSurface

end IsospectralCore
