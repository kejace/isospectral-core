module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus

/-!
# The first Betti number
-/

@[expose] public section

noncomputable section

namespace IsospectralCore

open CategoryTheory AlgebraicTopology Module

/-- The first rational homology. -/
abbrev H1 (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

theorem finrank_H1_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    finrank ℚ (H1 X) = finrank ℚ (H1 Y) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).mapIso
    (TopCat.isoOfHomeo e)).toLinearEquiv.finrank_eq

end IsospectralCore
