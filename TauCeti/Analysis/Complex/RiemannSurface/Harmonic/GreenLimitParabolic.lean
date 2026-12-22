/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitCoordinate
public import TauCeti.Analysis.Complex.Conformal.Bieberbach
public import TauCeti.Analysis.Complex.Conformal.UnivalentDistortion
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Parabolic C2: precise missing analytic input

When the conformal radii `tailDerivative n` of the exhaustion tend to `0` (the parabolic case, as
for `X = ℂ` with `U n = ball 0 n`), the normalized Green factors converge to `0`. The correct
normalization divides the `n`-th cut-off Green factor by `tailDerivative n`, so that the derivative
at the base point is `1`.

This file packages the analytic statements behind the parabolic branch of C2:

* `ParabolicLimit`: the resulting locally uniform limit `h : X → ℂ` with `h(p) = 0`, nonzero
  derivative at `p`, injectivity, and simply connected image.

The analytic inputs `BieberbachFirstCoefficient` and `UnivalentDistortionBound` are proved in
`TauCeti.Analysis.Complex.Conformal.Bieberbach` and
`TauCeti.Analysis.Complex.Conformal.UnivalentDistortion`.

Once `ParabolicLimit` is available, the final step is the Schwarz-lemma contradiction: if `h` were
not surjective, `riemannMapping_normalized` would produce a holomorphic `G : range h → 𝔻` with
`G(0) = 0` and `G'(0) ≠ 0`; restricting `G ∘ h` to the `n`-th bordered disc and composing with
the inverse Green embedding gives a self-map of `𝔻` fixing `0` with derivative of modulus
`‖G'(0)‖ ‖h'(p)‖ / tailDerivative n`, which tends to `∞` and violates the Schwarz lemma.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X] (E : BorderedDiscExhaustion X)

/-- **Normality after derivative normalization.** There is a subsequence of the rescaled cut-off
Green factors `stageFunction n / tailDerivative n` converging locally uniformly on the surface. -/
def ParabolicNormalFamily : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : X → ℂ,
    TendstoLocallyUniformlyOn (fun n => (E.tailDerivative (φ n))⁻¹ • E.stageFunction (φ n)) h
      atTop Set.univ

/-- The expected limit object in the parabolic case: a locally uniform limit of the rescaled
cut-off Green factors, with all the properties needed for the Schwarz-lemma contradiction. -/
structure ParabolicLimit where
  /-- The subsequence. -/
  φ : ℕ → ℕ
  /-- The subsequence is strictly increasing. -/
  strictMono : StrictMono φ
  /-- The limit function. -/
  h : X → ℂ
  /-- Local uniform convergence of the derivative-normalized cut-off Green factors. -/
  tendsto : TendstoLocallyUniformlyOn
    (fun n => (E.tailDerivative (φ n))⁻¹ • E.stageFunction (φ n)) h atTop Set.univ
  /-- The limit is holomorphic. -/
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h
  /-- The limit vanishes at the base point. -/
  base_zero : h E.basepoint = 0
  /-- The limit has nonzero derivative at the base point. -/
  deriv_ne_zero : deriv (fun z => h (E.chart.symm z)) (E.chart E.basepoint) ≠ 0
  /-- The limit is injective (Hurwitz). -/
  injective : Function.Injective h
  /-- The image is simply connected (it is biholomorphic to the simply connected surface). -/
  image_simplyConnected : IsSimplyConnected (Set.range h)

/-- The parabolic limit implies the normality statement. -/
theorem ParabolicLimit.parabolicNormalFamily (P : ParabolicLimit E) : E.ParabolicNormalFamily :=
  ⟨P.φ, P.strictMono, P.h, P.tendsto⟩

end BorderedDiscExhaustion

end TauCeti.RiemannSurface

end

end
