/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Harnack
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

/-!
# Harnack's convergence theorem on Riemann surfaces

This file transports the Harnack convergence theorem to harmonic functions on Riemann surfaces.
The main results are:

* `TauCeti.RiemannSurface.harmonicOnNhd_of_tendstoLocallyUniformlyOn`: a locally uniform limit of
  harmonic functions on an open set of a Riemann surface is harmonic.
* `TauCeti.RiemannSurface.tendstoLocallyUniformlyOn_iSup_of_monotone`: a pointwise monotone family
  of harmonic functions on a preconnected open set, bounded above at one point, converges locally
  uniformly to its pointwise supremum.
* `TauCeti.RiemannSurface.harmonicOnNhd_iSup_of_monotone`: that supremum is harmonic.

The proof of the convergence theorem is the same chaining argument as in the planar case
(`TauCeti.tendstoLocallyUniformlyOn_iSup_of_monotone`), with the global Harnack inequality
`TauCeti.RiemannSurface.IsCompact.harnack_inequality` on the surface replacing the planar
`IsCompact.harnack_inequality`; the locally uniform limit theorem is reduced to the planar one in
chart coordinates.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 2.9.
* L. C. Evans, *Partial Differential Equations*, Section 2.2.3.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Locally uniform limits of harmonic functions on a Riemann surface are harmonic.** If
eventually along a nontrivial filter `p` the functions `F i : X → ℝ` are harmonic on the open set
`U`, and `F i` tends to `f` locally uniformly on `U`, then `f` is harmonic on `U`. -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn [IsManifold 𝓘(ℂ) 1 X]
    {ι : Type*} {p : Filter ι} [p.NeBot] {F : ι → X → ℝ} {f : X → ℝ} {U : Set X}
    (hU : IsOpen U) (hF : ∀ᶠ i in p, HarmonicOnNhd (F i) U)
    (hlim : TendstoLocallyUniformlyOn F f p U) : HarmonicOnNhd f U := by
  rw [harmonicOnNhd_def]
  intro x hx
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  -- A coordinate ball around `c x` whose inverse image lies in `U`.
  have htarget : ∀ᶠ y in 𝓝 (c x), y ∈ c.target := c.open_target.mem_nhds (c.map_source hcx)
  have hpre : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ U :=
    (c.tendsto_symm hcx).eventually (hU.mem_nhds hx)
  obtain ⟨r, hr, hprop⟩ := Metric.eventually_nhds_iff.mp (htarget.and hpre)
  have hball_target : Metric.ball (c x) r ⊆ c.target :=
    fun y hy => (hprop (Metric.mem_ball.mp hy)).1
  have hball_U : MapsTo c.symm (Metric.ball (c x) r) U :=
    fun y hy => (hprop (Metric.mem_ball.mp hy)).2
  have hcont_symm : ContinuousOn c.symm (Metric.ball (c x) r) :=
    c.continuousOn_symm.mono hball_target
  -- The pulled-back family converges locally uniformly in chart coordinates.
  have hlim_chart : TendstoLocallyUniformlyOn (fun i => F i ∘ c.symm) (f ∘ c.symm) p
      (Metric.ball (c x) r) :=
    hlim.comp c.symm hball_U hcont_symm
  have hF_chart : ∀ᶠ i in p, InnerProductSpace.HarmonicOnNhd (F i ∘ c.symm)
      (Metric.ball (c x) r) := by
    filter_upwards [hF] with i hi y hy
    exact (harmonicAt_symm_iff_of_mem_maximalAtlas hc (hball_target hy)).1
      ((harmonicOnNhd_def (F i) U).1 hi (c.symm y) (hball_U hy))
  have hplanar : InnerProductSpace.HarmonicAt (f ∘ c.symm) (c x) := by
    have h := TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn
      (E := ℂ) (p := p) isOpen_ball hF_chart hlim_chart
    exact h (c x) (mem_ball_self hr)
  have hx' : c.symm (c x) = x := c.left_inv hcx
  rw [← hx']
  exact (harmonicAt_symm_iff_of_mem_maximalAtlas hc (c.map_source hcx)).2 hplanar

/-- **Harnack's convergence theorem on a Riemann surface.** Let `F` be a family of functions
harmonic on a preconnected open set `U`, monotone at each point of `U` and bounded above at some
point `x₀ ∈ U`. Then `F` converges locally uniformly on `U` to its pointwise supremum. -/
theorem tendstoLocallyUniformlyOn_iSup_of_monotone [IsManifold 𝓘(ℂ) 1 X]
    {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {F : ι → X → ℝ} {U : Set X}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i, HarmonicOnNhd (F i) U) (hmono : ∀ x ∈ U, Monotone fun i => F i x) {x₀ : X}
    (hx₀ : x₀ ∈ U) (hbdd : BddAbove (range fun i => F i x₀)) :
    TendstoLocallyUniformlyOn F (fun x => ⨆ i, F i x) atTop U := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK => ?_
  obtain ⟨C, hC, hharnack⟩ :=
    TauCeti.RiemannSurface.IsCompact.harnack_inequality (hK.insert x₀) hU hUc
      (insert_subset_iff.2 ⟨hx₀, hKU⟩)
  -- For `m ≤ n`, Harnack's inequality for `F n - F m ≥ 0` compares its values on `K` with its
  -- value at `x₀`.
  have hcomp : ∀ m n, m ≤ n → ∀ x ∈ K, F n x - F m x ≤ C * (F n x₀ - F m x₀) := fun m n hmn x hx =>
    hharnack (F n - F m) ((hF n).sub (hF m)) (fun z hz => sub_nonneg.2 (hmono z hz hmn)) x
      (mem_insert_of_mem _ hx) x₀ (mem_insert _ _)
  have hlim₀ : Tendsto (fun i => F i x₀) atTop (𝓝 (⨆ i, F i x₀)) :=
    tendsto_atTop_ciSup (hmono x₀ hx₀) hbdd
  -- Every `F n x` with `x ∈ K` lies below `F m x + C * (⨆ i, F i x₀ - F m x₀)`.
  have hupper : ∀ m n, ∀ x ∈ K, F n x ≤ F m x + C * ((⨆ i, F i x₀) - F m x₀) := by
    intro m n x hx
    have h := hcomp m (n ⊔ m) le_sup_right x hx
    have hx₀le : F (n ⊔ m) x₀ ≤ ⨆ i, F i x₀ := le_ciSup hbdd _
    nlinarith [hmono x (hKU hx) (le_sup_left : n ≤ n ⊔ m)]
  have hbddK : ∀ x ∈ K, BddAbove (range fun i => F i x) := fun x hx =>
    ⟨_, forall_mem_range.2 fun n => hupper (Classical.arbitrary ι) n x hx⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hsmall : ∀ᶠ m in atTop, C * ((⨆ i, F i x₀) - F m x₀) < ε := by
    have : Tendsto (fun m => C * ((⨆ i, F i x₀) - F m x₀)) atTop
        (𝓝 (C * ((⨆ i, F i x₀) - ⨆ i, F i x₀))) :=
      (tendsto_const_nhds.sub hlim₀).const_mul C
    exact this.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall] with m hm x hx
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_ciSup (hbddK x hx) m))]
  linarith [ciSup_le fun n => hupper m n x hx]

/-- **The limit in Harnack's convergence theorem is harmonic on a Riemann surface.** Let `F` be
a family of functions harmonic on a preconnected open set `U`, monotone at each point of `U` and
bounded above at some point `x₀ ∈ U`. Then its pointwise supremum is harmonic on `U`. -/
theorem harmonicOnNhd_iSup_of_monotone [IsManifold 𝓘(ℂ) 1 X]
    {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {F : ι → X → ℝ} {U : Set X}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ i, HarmonicOnNhd (F i) U) (hmono : ∀ x ∈ U, Monotone fun i => F i x) {x₀ : X}
    (hx₀ : x₀ ∈ U) (hbdd : BddAbove (range fun i => F i x₀)) :
    HarmonicOnNhd (fun x => ⨆ i, F i x) U :=
  harmonicOnNhd_of_tendstoLocallyUniformlyOn hU (Filter.Eventually.of_forall hF)
    (tendstoLocallyUniformlyOn_iSup_of_monotone hU hUc hF hmono hx₀ hbdd)

end TauCeti.RiemannSurface
