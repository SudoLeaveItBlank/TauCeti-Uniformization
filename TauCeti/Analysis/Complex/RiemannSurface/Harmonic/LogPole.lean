/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.RemovableSingularity
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Logarithmic poles on a Riemann surface

In dimension two, `log ‖z - a‖` is harmonic away from `a` and tends to `-∞` at `a`. This file
transports the logarithmic potential to a Riemann surface through a chart: for a chart `e` and a
point `p` in its source, `x ↦ log ‖e x - e p‖` is harmonic on the punctured chart domain and
tends to `-∞` at `p`; its negative is harmonic and tends to `+∞` at `p`. These are the local
building blocks of the Green function on a Riemann surface.

## Main declarations

* `TauCeti.RiemannSurface.harmonicOnNhd_log_norm_sub`: `x ↦ log ‖e x - e p‖` is harmonic on
  `U \ {p}` when `U ⊆ e.source` and `p ∈ e.source`;
* `TauCeti.RiemannSurface.harmonicOnNhd_neg_log_norm_sub`: its negative is harmonic on `U \ {p}`;
* `TauCeti.RiemannSurface.tendsto_log_norm_sub_atBot`: `log ‖e x - e p‖ → -∞` at `p` along
  `𝓝[≠] p`;
* `TauCeti.RiemannSurface.tendsto_neg_log_norm_sub_atTop`: `-log ‖e x - e p‖ → +∞` at `p`.
* `TauCeti.RiemannSurface.exists_harmonicOnNhd_eqOn_add_log_norm_sub`: if `G` is harmonic on
  `U \ {p}` and `G + log ‖e x - e p‖` is bounded near `p`, then `G + log ‖e x - e p‖` extends
  harmonically across `p`.
-/

public section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- On a chart domain, `x ↦ log ‖e x - e p‖` is harmonic away from `p`. -/
theorem harmonicOnNhd_log_norm_sub [IsManifold 𝓘(ℂ) 1 X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X} {p : X} (hp_src : p ∈ e.source)
    (hUsrc : U ⊆ e.source) :
    HarmonicOnNhd (fun x => Real.log ‖e x - e p‖) (U \ {p}) := by
  rw [harmonicOnNhd_def]
  intro x hx
  have hx_src : x ∈ e.source := hUsrc hx.1
  have hxT : e x ∈ e.target := e.map_source hx_src
  have hxne : e x ≠ e p := by
    intro h
    apply hx.2
    calc x = e.symm (e x) := (e.left_inv hx_src).symm
      _ = e.symm (e p) := by rw [h]
      _ = p := e.left_inv hp_src
  have hfun : ((fun y => Real.log ‖e y - e p‖) ∘ e.symm)
      =ᶠ[𝓝 (e x)] fun z => Real.log ‖z - e p‖ := by
    filter_upwards [e.open_target.mem_nhds hxT] with z hzT
    simp only [Function.comp_apply, e.right_inv hzT]
  exact (harmonicAt_iff_of_mem_maximalAtlas he hx_src).2
    ((InnerProductSpace.harmonicAt_congr_nhds hfun).2
      (TauCeti.harmonicAt_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex hxne))

/-- On a chart domain, `x ↦ -log ‖e x - e p‖` is harmonic away from `p`. -/
theorem harmonicOnNhd_neg_log_norm_sub [IsManifold 𝓘(ℂ) 1 X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X} {p : X} (hp_src : p ∈ e.source)
    (hUsrc : U ⊆ e.source) :
    HarmonicOnNhd (fun x => -Real.log ‖e x - e p‖) (U \ {p}) :=
  (harmonicOnNhd_log_norm_sub he hp_src hUsrc).neg

omit [ChartedSpace ℂ X] in
/-- Along `𝓝[≠] p`, the logarithmic pole `log ‖e x - e p‖` tends to `-∞`. -/
theorem tendsto_log_norm_sub_atBot {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hp_src : p ∈ e.source) :
    Tendsto (fun x => Real.log ‖e x - e p‖) (𝓝[≠] p) atBot := by
  have hzero : Tendsto (fun x => e x - e p) (𝓝[≠] p) (𝓝 0) := by
    have hcont : Tendsto e (𝓝[≠] p) (𝓝 (e p)) :=
      ((e.continuousAt hp_src).tendsto).mono_left nhdsWithin_le_nhds
    have hconst : Tendsto (fun _ : X => e p) (𝓝[≠] p) (𝓝 (e p)) := tendsto_const_nhds
    simpa using hcont.sub hconst
  have hchart := tendsto_chart_nhdsNE hp_src
  have hne : ∀ᶠ x in 𝓝[≠] p, e x - e p ≠ 0 := by
    filter_upwards [hchart.eventually self_mem_nhdsWithin] with x hx
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_ne_zero] using hx
  have hnorm : Tendsto (fun x => ‖e x - e p‖) (𝓝[≠] p) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using hzero.norm
    · filter_upwards [hne] with x hx
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, norm_eq_zero] using hx
  exact Real.tendsto_log_nhdsNE_zero.comp hnorm

omit [ChartedSpace ℂ X] in
/-- Along `𝓝[≠] p`, the negative logarithmic pole `-log ‖e x - e p‖` tends to `+∞`. -/
theorem tendsto_neg_log_norm_sub_atTop {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hp_src : p ∈ e.source) :
    Tendsto (fun x => -Real.log ‖e x - e p‖) (𝓝[≠] p) atTop :=
  tendsto_neg_atTop_iff.mpr (tendsto_log_norm_sub_atBot hp_src)

/-- A harmonic function with a logarithmic pole on `U \ {p}` whose corrected version
`G + log ‖e x - e p‖` is bounded near `p` extends harmonically across `p` after subtracting the
logarithmic pole. -/
theorem exists_harmonicOnNhd_eqOn_add_log_norm_sub [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X}
    (hU : IsOpen U) {p : X} (hp : p ∈ U) (hUe : U ⊆ e.source) {G : X → ℝ}
    (hG : HarmonicOnNhd G (U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |G x + Real.log ‖e x - e p‖|) :
    ∃ h : X → ℝ, HarmonicOnNhd h U ∧
      EqOn h (fun x => G x + Real.log ‖e x - e p‖) (U \ {p}) := by
  classical
  let F : X → ℝ := fun x => G x + Real.log ‖e x - e p‖
  have hF : HarmonicOnNhd F (U \ {p}) :=
    hG.add (harmonicOnNhd_log_norm_sub he (hUe hp) hUe)
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |F x| := hb
  refine ⟨Function.update F p (limUnder (𝓝[≠] p) F),
    harmonicOnNhd_update_limUnder_of_isBoundedUnder hU hp hF hbdd, ?_⟩
  intro x hx
  exact Function.update_of_ne (by simpa using hx.2) (limUnder (𝓝[≠] p) F) F

end TauCeti.RiemannSurface
