/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.PDE.Harnack.StrongPrinciple

/-!
# Identity theorem and strong maximum principle for harmonic functions on Riemann surfaces

A real-valued harmonic function on a Riemann surface is real-analytic when read in a holomorphic
chart, by Mathlib's `InnerProductSpace.HarmonicAt.analyticAt` for planar harmonic functions. The
analytic identity principle, applied in charts, therefore propagates local constancy to whole
preconnected sets: two harmonic functions on a preconnected set `U` of a Riemann surface that
agree on a neighborhood of one point of `U` agree on all of `U`
(`TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_of_preconnected_of_eventuallyEq`); in particular a
harmonic function vanishing near one point of `U` vanishes on `U`.

Combining this with the planar strong maximum principle
(`TauCeti.eqOn_const_of_harmonicOnNhd_of_isLocalMax`) gives the strong maximum and minimum
principles on Riemann surfaces: a harmonic function on a preconnected set with an interior local
maximum (or minimum, or attained maximum or minimum) is constant on the set.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_of_preconnected_of_eventuallyEq`: two harmonic
  functions on a preconnected set that agree near one point agree throughout.
* `TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`: a
  harmonic function vanishing near one point of a preconnected set vanishes throughout.
* `TauCeti.RiemannSurface.HarmonicOnNhd.eqOn_const_of_isLocalMax`, `..._of_isOpen`,
  `..._of_isMaxOn`, and their minimum counterparts: the strong maximum and minimum principles.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (local behaviour of holomorphic functions; the identity theorem).
* L. C. Evans, *Partial Differential Equations*, Chapter 2, Section 2.2 (the strong maximum
  principle for harmonic functions).
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f g : X → ℝ} {U : Set X} {a : X}

/-- **Identity theorem for harmonic functions on a Riemann surface.** Two real-valued functions
harmonic on a preconnected set `U` of a Riemann surface that agree on a neighborhood of a point
`x₀ ∈ U` agree on all of `U`. -/
theorem HarmonicOnNhd.eqOn_of_preconnected_of_eventuallyEq [IsManifold 𝓘(ℂ) 1 X]
    (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g U) (hU : IsPreconnected U)
    {x₀ : X} (hx₀ : x₀ ∈ U) (hfg : f =ᶠ[𝓝 x₀] g) :
    EqOn f g U := by
  -- The set of points near which `f` and `g` agree is open; we show that its limit points in `U`
  -- belong to it, and then use preconnectedness.
  let u : Set X := {x | f =ᶠ[𝓝 x] g}
  have hu_open : IsOpen u := isOpen_setOfPred_eventually_nhds
  suffices main : closure u ∩ U ⊆ u by
    have Uu : U ⊆ u := hU.subset_of_closure_inter_subset hu_open ⟨x₀, hx₀, hfg⟩ main
    intro z hz
    exact (Uu hz).self_of_nhds
  rintro x ⟨xu, xU⟩
  -- Read `f` and `g` in the preferred chart at `x`. Their difference is harmonic, hence
  -- real-analytic, near the coordinate of `x`.
  set e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hf' : ∀ y ∈ U, HarmonicAt f y := (harmonicOnNhd_def f U).1 hf
  have hg' : ∀ y ∈ U, HarmonicAt g y := (harmonicOnNhd_def g U).1 hg
  have hfx : InnerProductSpace.HarmonicAt (f ∘ e.symm) (e x) :=
    (harmonicAt_iff_of_mem_maximalAtlas he hx).1 (hf' x xU)
  have hgx : InnerProductSpace.HarmonicAt (g ∘ e.symm) (e x) :=
    (harmonicAt_iff_of_mem_maximalAtlas he hx).1 (hg' x xU)
  have hdiff_harm : InnerProductSpace.HarmonicAt ((f ∘ e.symm) - (g ∘ e.symm)) (e x) :=
    InnerProductSpace.HarmonicAt.sub hfx hgx
  -- A ball around the coordinate of `x` on which the difference is analytic.
  obtain ⟨r, hr, hana⟩ := (_root_.HarmonicAt.analyticAt hdiff_harm).exists_ball_analyticOnNhd
  -- Choose `y ∈ u` close enough to `x` that its coordinate lies in the ball.
  have hsrc : e.source ∈ 𝓝 x := e.open_source.mem_nhds hx
  have hnear : e.source ∩ e ⁻¹' Metric.ball (e x) (r / 2) ∈ 𝓝 x :=
    Filter.inter_mem hsrc
      ((e.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds (e x) (half_pos hr)))
  obtain ⟨y, ⟨hy_src, hy_ball⟩, hy_u⟩ := mem_closure_iff_nhds.mp xu _ hnear
  have hy_ball' : e y ∈ Metric.ball (e x) r :=
    Metric.ball_subset_ball (half_le_self hr.le) hy_ball
  -- Since `f` and `g` agree near `y`, their chart difference vanishes near `e y`; the analytic
  -- identity principle makes it vanish on the whole ball.
  have hdiff_zero : ((f ∘ e.symm) - (g ∘ e.symm)) =ᶠ[𝓝 (e y)] 0 := by
    filter_upwards [hy_u.comp_tendsto (e.tendsto_symm hy_src)] with z hz
    simpa only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] using hz
  have hzero_ball : EqOn ((f ∘ e.symm) - (g ∘ e.symm)) 0 (Metric.ball (e x) r) :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (e x) r).isPreconnected
      hy_ball' hdiff_zero
  -- In particular `f = g` near `x`.
  filter_upwards [(e.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds (e x) hr),
    e.open_source.mem_nhds hx] with z hz_ball hz_src
  have h := hzero_ball hz_ball
  simpa only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, e.left_inv hz_src]
    using h

/-- **Identity theorem, vanishing form.** A real-valued function harmonic on a preconnected set `U`
of a Riemann surface that vanishes on a neighborhood of a point of `U` vanishes on all of `U`. -/
theorem HarmonicOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero [IsManifold 𝓘(ℂ) 1 X]
    (hf : HarmonicOnNhd f U) (hU : IsPreconnected U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (hf₀ : f =ᶠ[𝓝 x₀] 0) : EqOn f 0 U :=
  hf.eqOn_of_preconnected_of_eventuallyEq (harmonicOnNhd_const (0 : ℝ)) hU hx₀ hf₀

/-- **Strong maximum principle on a Riemann surface.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface has a local maximum at a point `a` around which `U` is a
neighborhood, then it is constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isLocalMax [IsManifold 𝓘(ℂ) 1 X]
    (hUa : U ∈ 𝓝 a) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmax : IsLocalMax f a) :
    EqOn f (Function.const X (f a)) U := by
  -- Read `f` in the preferred chart at `a`; a small ball in the chart target is mapped into `U`
  -- and `f` has a local maximum at the coordinate of `a`.
  set e := chartAt ℂ a
  have ha : a ∈ e.source := mem_chart_source ℂ a
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas a
  have hf' : ∀ y ∈ U, HarmonicAt f y := (harmonicOnNhd_def f U).1 hf
  have htarget : ∀ᶠ z in 𝓝 (e a), z ∈ e.target := e.open_target.mem_nhds (e.map_source ha)
  have hUsymm : ∀ᶠ z in 𝓝 (e a), e.symm z ∈ U := (e.tendsto_symm ha).eventually hUa
  have hle : ∀ᶠ z in 𝓝 (e a), f (e.symm z) ≤ f a := (e.tendsto_symm ha).eventually hmax
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (htarget.and (hUsymm.and hle))
  -- `f ∘ e.symm` is harmonic and has a local maximum at `e a` on the ball.
  have hg_harm : InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (Metric.ball (e a) r) := by
    intro z hz
    have hz' : z ∈ e.target ∧ e.symm z ∈ U ∧ f (e.symm z) ≤ f a :=
      hball (Metric.mem_ball.mp hz)
    exact (harmonicAt_symm_iff_of_mem_maximalAtlas he hz'.1).1 (hf' (e.symm z) hz'.2.1)
  have hg_max : IsLocalMax (f ∘ e.symm) (e a) := by
    filter_upwards [Metric.ball_mem_nhds (e a) hr] with z hz
    have hz' : z ∈ e.target ∧ e.symm z ∈ U ∧ f (e.symm z) ≤ f a :=
      hball (Metric.mem_ball.mp hz)
    simpa only [Function.comp_apply, e.left_inv ha] using hz'.2.2
  have hconst := eqOn_const_of_harmonicOnNhd_of_isLocalMax (f := f ∘ e.symm)
    (Ω := Metric.ball (e a) r) (a := e a) (Metric.ball_mem_nhds (e a) hr)
    (convex_ball (e a) r).isPreconnected hg_harm hg_max
  -- Pull the local constancy back to a neighborhood of `a`, then use the identity theorem.
  have hconst_near : f =ᶠ[𝓝 a] Function.const X (f a) := by
    filter_upwards [(e.continuousAt ha).preimage_mem_nhds (Metric.ball_mem_nhds (e a) hr),
      e.open_source.mem_nhds ha] with y hy_ball hy_src
    have h := hconst hy_ball
    simpa only [Function.comp_apply, Function.const_apply, e.left_inv hy_src, e.left_inv ha]
      using h
  exact hf.eqOn_of_preconnected_of_eventuallyEq (harmonicOnNhd_const (f a)) hU
    (mem_of_mem_nhds hUa) hconst_near

/-- Open-domain form of `HarmonicOnNhd.eqOn_const_of_isLocalMax`. -/
theorem HarmonicOnNhd.eqOn_const_of_isLocalMax_of_isOpen [IsManifold 𝓘(ℂ) 1 X]
    (hU : IsOpen U) (ha : a ∈ U) (hUc : IsPreconnected U) (hf : HarmonicOnNhd f U)
    (hmax : IsLocalMax f a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isLocalMax (hU.mem_nhds ha) hUc hmax

/-- **Strong maximum principle, global-extremum form.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface attains a maximum at a point `a` around which `U` is a
neighborhood, then it is constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isMaxOn [IsManifold 𝓘(ℂ) 1 X]
    (hUa : U ∈ 𝓝 a) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmax : IsMaxOn f U a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isLocalMax hUa hU (hmax.isLocalMax hUa)

/-- Open-domain form of `HarmonicOnNhd.eqOn_const_of_isMaxOn`. -/
theorem HarmonicOnNhd.eqOn_const_of_isMaxOn_of_isOpen [IsManifold 𝓘(ℂ) 1 X]
    (hU : IsOpen U) (ha : a ∈ U) (hUc : IsPreconnected U) (hf : HarmonicOnNhd f U)
    (hmax : IsMaxOn f U a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isMaxOn (hU.mem_nhds ha) hUc hmax

/-- **Strong minimum principle on a Riemann surface.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface has a local minimum at a point `a` around which `U` is a
neighborhood, then it is constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isLocalMin [IsManifold 𝓘(ℂ) 1 X]
    (hUa : U ∈ 𝓝 a) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmin : IsLocalMin f a) :
    EqOn f (Function.const X (f a)) U := by
  have h := hf.neg.eqOn_const_of_isLocalMax hUa hU hmin.neg
  intro y hy
  have h' := h hy
  simpa only [Pi.neg_apply, Function.const_apply, neg_inj] using h'

/-- Open-domain form of `HarmonicOnNhd.eqOn_const_of_isLocalMin`. -/
theorem HarmonicOnNhd.eqOn_const_of_isLocalMin_of_isOpen [IsManifold 𝓘(ℂ) 1 X]
    (hU : IsOpen U) (ha : a ∈ U) (hUc : IsPreconnected U) (hf : HarmonicOnNhd f U)
    (hmin : IsLocalMin f a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isLocalMin (hU.mem_nhds ha) hUc hmin

/-- **Strong minimum principle, global-extremum form.** If a real-valued function harmonic on a
preconnected set `U` of a Riemann surface attains a minimum at a point `a` around which `U` is a
neighborhood, then it is constant on `U`. -/
theorem HarmonicOnNhd.eqOn_const_of_isMinOn [IsManifold 𝓘(ℂ) 1 X]
    (hUa : U ∈ 𝓝 a) (hU : IsPreconnected U) (hf : HarmonicOnNhd f U) (hmin : IsMinOn f U a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isLocalMin hUa hU (hmin.isLocalMin hUa)

/-- Open-domain form of `HarmonicOnNhd.eqOn_const_of_isMinOn`. -/
theorem HarmonicOnNhd.eqOn_const_of_isMinOn_of_isOpen [IsManifold 𝓘(ℂ) 1 X]
    (hU : IsOpen U) (ha : a ∈ U) (hUc : IsPreconnected U) (hf : HarmonicOnNhd f U)
    (hmin : IsMinOn f U a) :
    EqOn f (Function.const X (f a)) U :=
  hf.eqOn_const_of_isMinOn (hU.mem_nhds ha) hUc hmin

end TauCeti.RiemannSurface
