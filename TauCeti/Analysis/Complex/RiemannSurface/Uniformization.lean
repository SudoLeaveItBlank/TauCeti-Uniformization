/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitParabolicCoordinate

/-!
# Surface uniformization: the noncompact coordinate

This file assembles the C2 conclusion of the uniformization theorem for a noncompact simply
connected Riemann surface. The remaining topology input (the existence of a bordered-disc
exhaustion, supplied by the A1/A2/A3 branches) is kept as an explicit hypothesis or as an
explicit exhaustion object, so that the final theorem contains no unproved analytic assumption.

## Main results

* `TauCeti.SurfaceUniformization.coordinateOfExhaustion`: a bordered-disc exhaustion of a simply
  connected Riemann surface determines a global holomorphic coordinate onto an open subset of `ℂ`.
* `TauCeti.SurfaceUniformization.noncompactCoordinate`: the same conclusion from the existence of
  such an exhaustion.
-/

public section

noncomputable section

open Filter IsManifold Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.SurfaceUniformization

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X]

/-- **C2 from an explicit bordered-disc exhaustion.** For a simply connected Riemann surface
equipped with a bordered-disc exhaustion, there is a biholomorphism onto an open subset of `ℂ`. -/
theorem coordinateOfExhaustion (E : TauCeti.RiemannSurface.BorderedDiscExhaustion X)
    [SimplyConnectedSpace X] :
    ∃ U : Opens ℂ,
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω) :=
  E.exists_coordinate_of_exhaustion_dichotomy

/-- **Noncompact uniformization coordinate.** If a simply connected Riemann surface admits a
bordered-disc exhaustion, then it is biholomorphic to an open subset of `ℂ`. The exhaustion
existence statement is the explicit unmerged topology interface (A1/A2/A3). -/
theorem noncompactCoordinate (hE : Nonempty (TauCeti.RiemannSurface.BorderedDiscExhaustion X))
    [SimplyConnectedSpace X] :
    ∃ U : Opens ℂ,
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω) := by
  obtain ⟨E⟩ := hE
  exact E.exists_coordinate_of_exhaustion_dichotomy

end TauCeti.SurfaceUniformization

end

end
