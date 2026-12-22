/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
public import TauCeti.Analysis.Complex.RiemannSurface.Uniformization
public import TauCeti.Analysis.Complex.UnitDisc.Manifold
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Noncompact uniformization: the plane and the unit disc

This file finishes the noncompact branch of the uniformization classification. Starting from the
global holomorphic coordinate of `TauCeti.SurfaceUniformization.noncompactCoordinate` (which sends
a noncompact simply connected Riemann surface `X` biholomorphically onto an open subset `U ⊆ ℂ`
once a bordered-disc exhaustion is supplied), it packages the two remaining cases as
`C^ω`-diffeomorphisms:

* when `U = ℂ`, the inclusion `Diffeomorph.ofTop` gives `X ≃ₘ^ω ℂ`;
* when `U ≠ ℂ`, the planar Riemann mapping theorem
  (`TauCeti.exists_bijOn_ball_differentiableOn_invFunOn`) gives a biholomorphism `U ≃ 𝔻`,
  packaged as an `ω`-diffeomorphism into `Complex.UnitDisc`.

The only unproved input is the existence of a bordered-disc exhaustion `hE` (the A3 topology
branch); it remains an explicit hypothesis.

## Main results

* `TauCeti.SurfaceUniformization.nonempty_diffeomorph_unitDisc_of_isSimplyConnected`: a simply
  connected proper open subset of `ℂ` is `C^ω`-diffeomorphic to `Complex.UnitDisc`.
* `TauCeti.SurfaceUniformization.noncompact_classification`: from a bordered-disc exhaustion, a
  noncompact simply connected Riemann surface is `C^ω`-diffeomorphic to `ℂ` or to
  `Complex.UnitDisc`.
-/

public section

noncomputable section

open scoped ContDiff Manifold
open Filter Set Topology TopologicalSpace

namespace TauCeti.SurfaceUniformization

/-! ### The unit disc inclusion and the Riemann mapping theorem -/

/-- The inclusion of `Complex.UnitDisc` into `ℂ` is analytic. -/
private lemma contMDiff_unitDisc_coe :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : Complex.UnitDisc => (z : ℂ)) :=
  MDifferentiable.contMDiff (n := ω) (by
    intro x
    have hx : (fun z : Complex.UnitDisc => (z : ℂ)) = ⇑(extChartAt 𝓘(ℂ) x) := by
      funext z
      rw [Complex.UnitDisc.extChartAt_eq_coe]
    rw [hx]
    exact mdifferentiableAt_extChartAt (mem_chart_source ℂ x))

/-- **Planar Riemann mapping as an analytic diffeomorphism.** A simply connected proper open
subset of `ℂ` is `C^ω`-diffeomorphic to `Complex.UnitDisc`. -/
theorem nonempty_diffeomorph_unitDisc_of_isSimplyConnected {U : Opens ℂ}
    (hUsc : IsSimplyConnected (U : Set ℂ)) (hU : U ≠ ⊤) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥U Complex.UnitDisc ω) := by
  have hUo : IsOpen (U : Set ℂ) := U.isOpen
  have hUne : (U : Set ℂ) ≠ Set.univ := fun h => hU (Opens.ext h)
  -- The Riemann mapping theorem, with a holomorphic inverse on the disc.
  obtain ⟨f, hbij, hfd, hinvd, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hUo hUsc hUne
  -- The bijection `U ≃ 𝔻`.
  let e : ↥U ≃ Complex.UnitDisc :=
    { toFun := fun x => ⟨f x, hbij.mapsTo x.property⟩
      invFun := fun w => ⟨Function.invFunOn f (U : Set ℂ) (w : ℂ),
        Function.invFunOn_mem (hbij.surjOn w.property)⟩
      left_inv := fun x => Subtype.ext (hleft x.property)
      right_inv := fun w => Subtype.ext (hright w.property) }
  -- Holomorphy of `f` on the open subset `U`.
  have hmd_f : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : ↥U => f x) := by
    intro x
    exact (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff).mpr
      (mdifferentiableAt_iff_differentiableAt.mpr
        (hfd.differentiableAt (hUo.mem_nhds x.property)))
  have hcont_f : Continuous fun x : ↥U => f x := hfd.continuousOn.domRestrict
  have hcont_e : Continuous (e : ↥U → Complex.UnitDisc) :=
    hcont_f.subtype_mk fun x => hbij.mapsTo x.property
  -- The forward map is analytic.
  have hmd_e : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (e : ↥U → Complex.UnitDisc) := by
    intro x
    rw [contMDiffAt_iff_target]
    refine ⟨hcont_e.continuousAt, ?_⟩
    have hcomp : (extChartAt 𝓘(ℂ) (e x) ∘ (e : ↥U → Complex.UnitDisc)) =
        (fun y : ↥U => f y) := by
      funext y
      rw [Function.comp_apply, Complex.UnitDisc.extChartAt_eq_coe]
      rfl
    rw [hcomp]
    exact (MDifferentiable.contMDiff hmd_f).contMDiffAt
  -- The inverse map is analytic.
  have hmd_inv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (e.symm : Complex.UnitDisc → ↥U) := by
    intro w
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (n := ω)
      (M := Complex.UnitDisc) (M' := ℂ) U (e.symm : Complex.UnitDisc → ↥U) w]
    have hg_cont : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (Function.invFunOn f (U : Set ℂ)) (w : ℂ) := by
      rw [TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (by simp)]
      filter_upwards [Metric.isOpen_ball.mem_nhds w.property] with z hz
      exact mdifferentiableAt_iff_differentiableAt.mpr
        (hinvd.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    have hcomp_cont : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        ((Function.invFunOn f (U : Set ℂ)) ∘ (fun z : Complex.UnitDisc => (z : ℂ))) w :=
      hg_cont.comp w contMDiff_unitDisc_coe.contMDiffAt
    have hEq : (Subtype.val ∘ (e.symm : Complex.UnitDisc → ↥U)) =
        ((Function.invFunOn f (U : Set ℂ)) ∘ (fun z : Complex.UnitDisc => (z : ℂ))) := rfl
    rw [hEq]
    exact hcomp_cont
  refine ⟨Diffeomorph.mk e hmd_e hmd_inv⟩

/-! ### The noncompact classification -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X]

/-- **Noncompact classification from a bordered-disc exhaustion.** A noncompact simply connected
Riemann surface admitting a bordered-disc exhaustion is `C^ω`-diffeomorphic either to `ℂ` or to
`Complex.UnitDisc`. The exhaustion existence is the single unproved input. -/
theorem noncompact_classification
    (hE : Nonempty (TauCeti.RiemannSurface.BorderedDiscExhaustion X)) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) := by
  obtain ⟨U, ⟨Φ⟩⟩ := noncompactCoordinate hE
  by_cases hU : U = ⊤
  · exact Or.inl ⟨Φ.trans (Diffeomorph.ofTop (I := 𝓘(ℂ)) (n := ω) U hU)⟩
  · have hUsc : IsSimplyConnected (U : Set ℂ) :=
      Φ.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨Ψ⟩ := nonempty_diffeomorph_unitDisc_of_isSimplyConnected hUsc hU
    exact Or.inr ⟨Φ.trans Ψ⟩

end TauCeti.SurfaceUniformization
