/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.EntireInjection
public import TauCeti.Analysis.Complex.RiemannSurface.A3BorderedDiscExhaustion
public import TauCeti.Analysis.Complex.RiemannSurface.CompactUniformization
public import TauCeti.Analysis.Complex.RiemannSurface.NoncompactClassification
public import TauCeti.Analysis.Complex.UnitDisc.Manifold
public import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Uniformization of simply connected Riemann surfaces

This file assembles the three-case uniformization theorem from the compact branch
(`compact_diffeomorph_onePoint`) and the noncompact branch (`noncompact_classification`), and
proves that the three models are pairwise non-biholomorphic.

The existence of a bordered-disc exhaustion `hE` is kept explicit: it is the remaining topological
input (A3 + L5 + `localBarrier`). In addition to `classification_of_exhaustion`, the theorem
`classification_of_A3Exhaustion` phrases the same conditional result directly in terms of a
topological `A3Exhaustion` together with local barriers at every frontier point.

The pairwise non-biholomorphy results are unconditional. Compactness separates the Riemann sphere
from the plane and the disc; an injective entire function is affine, hence surjective onto `ℂ`,
which separates the plane from the disc.

## Main results

* `TauCeti.SurfaceUniformization.classification_of_exhaustion`: a connected simply connected
  Riemann surface admitting a bordered-disc exhaustion is `C^ω`-diffeomorphic to exactly one of
  `Complex.UnitDisc`, `ℂ`, `OnePoint ℂ`.
* `TauCeti.SurfaceUniformization.classification_of_A3Exhaustion`: the same from an `A3Exhaustion`
  with local barriers.
* `TauCeti.SurfaceUniformization.not_nonempty_diffeomorph_onePoint_complex`,
  `not_nonempty_diffeomorph_onePoint_unitDisc`,
  `not_nonempty_diffeomorph_complex_unitDisc`: the three models are pairwise non-diffeomorphic.
* `TauCeti.SurfaceUniformization.classification_exclusive`: the exclusive three-case disjunction.
-/

public section

noncomputable section

open scoped ContDiff Manifold
open Filter Set Topology

namespace TauCeti.SurfaceUniformization

/-! ### Pairwise non-biholomorphy -/

/-- The inclusion `Complex.UnitDisc → ℂ` is holomorphic. -/
private lemma mdifferentiable_unitDisc_coe :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((↑) : Complex.UnitDisc → ℂ) := by
  intro q
  rw [← Complex.UnitDisc.extChartAt_eq_coe q]
  exact mdifferentiableAt_extChartAt (mem_chart_source ℂ q)

/-- No diffeomorphism from the Riemann sphere to the complex plane: the sphere is compact, the
plane is not. -/
theorem not_nonempty_diffeomorph_onePoint_complex :
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) ℂ ω) := by
  rintro ⟨e⟩
  have : CompactSpace ℂ := e.toHomeomorph.compactSpace
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) inferInstance

/-- No diffeomorphism from the Riemann sphere to the open unit disc: the sphere is compact, the
disc is not. -/
theorem not_nonempty_diffeomorph_onePoint_unitDisc :
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) Complex.UnitDisc ω) := by
  rintro ⟨e⟩
  have : CompactSpace Complex.UnitDisc := e.toHomeomorph.compactSpace
  exact (not_compactSpace_iff.mpr
    (inferInstance : NoncompactSpace Complex.UnitDisc)) inferInstance

/-- No biholomorphism from `ℂ` to the open unit disc: an injective entire function is affine,
hence surjective onto `ℂ`, contradicting that its image lies in `Metric.ball 0 1`. -/
theorem not_nonempty_diffeomorph_complex_unitDisc :
    ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ Complex.UnitDisc ω) := by
  rintro ⟨e⟩
  let F : ℂ → ℂ := fun z => (e z : ℂ)
  have hinj : Function.Injective F := fun z w h => e.injective (Subtype.ext h)
  have hmd_e : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hmd_F : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := mdifferentiable_unitDisc_coe.comp hmd_e
  have hdiff : Differentiable ℂ F := mdifferentiable_iff_differentiable.mp hmd_F
  obtain ⟨a, b, ha, hF⟩ := hdiff.exists_eq_mul_add_of_injective hinj
  have hsurj : Function.Surjective F := by
    intro w
    refine ⟨(w - b) / a, ?_⟩
    rw [hF]
    field_simp [ha]
    ring
  obtain ⟨z, hz⟩ := hsurj 2
  have hlt : ‖F z‖ < 1 := by
    have hzmem : (e z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := (e z).property
    simpa [F, Metric.mem_ball, dist_zero_right] using hzmem
  rw [hz] at hlt
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at hlt
  norm_num at hlt

/-! ### The conditional three-case classification -/

section Classification

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X]

/-- **Three-case uniformization from a bordered-disc exhaustion.** A connected simply connected
Riemann surface admitting a bordered-disc exhaustion is `C^ω`-diffeomorphic to `Complex.UnitDisc`,
`ℂ`, or the Riemann sphere `OnePoint ℂ`. The exhaustion `hE` is the only unproved input. -/
theorem classification_of_exhaustion
    (hE : Nonempty (TauCeti.RiemannSurface.BorderedDiscExhaustion X)) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  -- `noncompactCoordinate` needs the `C¹` complex structure; derive it from the `C^ω` one.
  have : IsManifold 𝓘(ℂ) 1 X :=
    (inferInstance : IsManifold 𝓘(ℂ) ω X).of_ne_zero (n := 1) (by simp)
  by_cases hcomp : CompactSpace X
  · -- Compact branch; `hE` is not needed here.
    have : CompactSpace X := hcomp
    exact Or.inr (Or.inr (compact_diffeomorph_onePoint (X := X)))
  · -- Noncompact branch.
    rcases noncompact_classification (X := X) hE with hℂ | h𝔻
    · exact Or.inr (Or.inl hℂ)
    · exact Or.inl h𝔻

/-- **Three-case uniformization from an `A3Exhaustion` with local barriers.** This is
`classification_of_exhaustion` with the exhaustion supplied by an explicit `A3Exhaustion` and the
local-barrier hypothesis `hbar` at every frontier point. -/
theorem classification_of_A3Exhaustion (E : TauCeti.A3Exhaustion X)
    (hbar : ∀ n, ∀ q ∈ frontier (E.stage n),
      ∃ b : X → ℝ, TauCeti.RiemannSurface.IsLocalBarrierAt (E.stage n) q b) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) :=
  classification_of_exhaustion (X := X)
    (TauCeti.nonempty_borderedDiscExhaustion_of_A3 E hbar)

/-- **Exclusive three-case classification.** Assuming a bordered-disc exhaustion, exactly one of
the three models occurs. -/
theorem classification_exclusive
    (hE : Nonempty (TauCeti.RiemannSurface.BorderedDiscExhaustion X)) :
    (Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω)) ∨
    (¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∧
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω)) ∨
    (¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∧
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω)) := by
  rcases classification_of_exhaustion (X := X) hE with h𝔻 | hℂ | hOne
  · refine Or.inl ⟨h𝔻, ?_, ?_⟩
    · rintro ⟨ψ⟩
      exact not_nonempty_diffeomorph_complex_unitDisc
        ⟨(h𝔻.some.symm.trans ψ).symm⟩
    · rintro ⟨ψ⟩
      exact not_nonempty_diffeomorph_onePoint_unitDisc
        ⟨(h𝔻.some.symm.trans ψ).symm⟩
  · refine Or.inr (Or.inl ⟨?_, hℂ, ?_⟩)
    · rintro ⟨ψ⟩
      exact not_nonempty_diffeomorph_complex_unitDisc ⟨hℂ.some.symm.trans ψ⟩
    · rintro ⟨ψ⟩
      exact not_nonempty_diffeomorph_onePoint_complex
        ⟨(hℂ.some.symm.trans ψ).symm⟩
  · refine Or.inr (Or.inr ⟨?_, ?_, hOne⟩)
    · rintro ⟨ψ⟩
      exact not_nonempty_diffeomorph_onePoint_unitDisc ⟨hOne.some.symm.trans ψ⟩
    · rintro ⟨ψ⟩
      exact not_nonempty_diffeomorph_onePoint_complex ⟨hOne.some.symm.trans ψ⟩

end Classification

end TauCeti.SurfaceUniformization
