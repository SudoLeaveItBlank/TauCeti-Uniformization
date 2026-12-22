/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Harmonic.Barrier
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Barrier
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.LocalBarrier
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.TangentBallBridge
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningChart
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullOneSided
public import TauCeti.Topology.FilledHullGlue

/-!
# Local barriers at regular boundary points of filled hulls

This file completes the local-barrier bridge for regular filled hulls. From a regular boundary
point of `interior (relCompactFilledHull X {g ≤ 0})` one constructs a holomorphic chart, an
implicit graph, and a complement-side tangent ball, whence
`TauCeti.RiemannSurface.isLocalBarrierAt_interior_relCompactFilledHull` produces a local barrier.

## Main results

* `TauCeti.RiemannSurface.exists_tangentBallAt_of_isRegularValue`: a regular boundary point
  admits tangent-ball data.
* `TauCeti.RiemannSurface.isLocalBarrierAt_interior_relCompactFilledHull`: every boundary point
  of the open regular filled hull admits a local barrier.
-/

public section

noncomputable section

open Filter InnerProductSpace IsManifold Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti
/-- **Graph-side sign lemma.** Let `G` be `C²` on an
open `W ∋ z₀`, `G z₀ = 0`, and let `f` be a `C²` graph (`f 0 = 0`, `deriv f 0 = 0`) such that on
`W`, `G z = 0 ↔ f (Re (α(z-z₀))) = Im (α(z-z₀))`. Assume that the transversal derivative at `z₀`
is positive: `0 < fderiv ℝ G z₀ (α⁻¹ * I)`. Then near `z₀`, `G < 0` is strictly on the lower side
of the graph:
`∃ δ > 0, ∀ z ∈ W, ‖α(z-z₀)‖ < δ → G z < 0 → Im (α(z-z₀)) < f (Re (α(z-z₀)))`.

Proof plan: put `G'(w) = G(z₀ + α⁻¹ w)` on `W' = α '' (W - z₀)`; `G'` is `C²`, its zero set is
`y = f x`; `fderiv ℝ G' ∞ 0 = α⁻¹ * ∞` and its `y`-derivative at `0` is positive. By continuity
of `fderiv ℝ G'` on a small ball, `fderiv ℝ G' (x + i y) I > 0` on a graph neighbourhood; for
fixed `x`, `y ↦ G'(x + i y)` is strictly increasing on a small interval
(`strictMonoOn_of_deriv_pos`), and it vanishes at `y = f x`; hence `G' < 0` implies `y < f x`. -/
private theorem negative_imp_im_lt_of_graph
    {G : ℂ → ℝ} {f : ℝ → ℝ} {α : ℂ} {z₀ : ℂ} {W : Set ℂ}
    (hα : α ≠ 0) (hWopen : IsOpen W) (hz₀W : z₀ ∈ W)
    (hG : ContDiffOn ℝ 2 G W) (_hG0 : G z₀ = 0)
    (hf : ContDiffOn ℝ 2 f (Ioo (-1) 1)) (hf0 : f 0 = 0) (_hfd0 : deriv f 0 = 0)
    (hgraph : ∀ z ∈ W, G z = 0 ↔ f ((α * (z - z₀)).re) = (α * (z - z₀)).im)
    (hderiv_pos : 0 < fderiv ℝ G z₀ (α⁻¹ * Complex.I)) :
    ∃ δ > 0, ∀ z ∈ W, ‖α * (z - z₀)‖ < δ → G z < 0 →
      (α * (z - z₀)).im < f ((α * (z - z₀)).re) := by
  let φ : ℂ → ℂ := fun w => z₀ + α⁻¹ * w
  let G' : ℂ → ℝ := fun w => G (φ w)
  let W' : Set ℂ := φ ⁻¹' W
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hW'open : IsOpen W' := hWopen.preimage hφ_cont
  have h0W' : (0 : ℂ) ∈ W' := by
    change φ 0 ∈ W
    simpa [φ] using hz₀W
  have hφ2 : ContDiff ℝ 2 φ := by
    dsimp only [φ]
    exact contDiff_const.add (contDiff_const.mul contDiff_id)
  have hG'2 : ContDiffOn ℝ 2 G' W' :=
    hG.comp hφ2.contDiffOn (fun _ hw => hw)
  have hgraph' : ∀ w ∈ W', G' w = 0 ↔ f w.re = w.im := by
    intro w hw
    have h := hgraph (φ w) hw
    have hφw : α * (φ w - z₀) = w := by
      dsimp only [φ]
      rw [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    change G (φ w) = 0 ↔ f ((α * (φ w - z₀)).re) = (α * (φ w - z₀)).im at h
    rw [hφw] at h
    exact h
  -- `fderiv ℝ G' 0 I = fderiv ℝ G z₀ (α⁻¹ I) > 0`.
  have hGd : HasFDerivAt G (fderiv ℝ G z₀) z₀ := by
    have hd : DifferentiableAt ℝ G z₀ :=
      (hG.contDiffAt (hWopen.mem_nhds hz₀W)).differentiableAt (by norm_num)
    exact hd.hasFDerivAt
  have hφd : HasFDerivAt φ (α⁻¹ • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 : HasFDerivAt (fun w : ℂ => α⁻¹ * w)
        (α⁻¹ • ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).const_smul α⁻¹
    simpa [φ, add_comm] using h1.const_add z₀
  have hG'd : HasFDerivAt G' ((fderiv ℝ G z₀).comp (α⁻¹ • ContinuousLinearMap.id ℝ ℂ)) 0 :=
    (show HasFDerivAt G (fderiv ℝ G z₀) (φ 0) from by simpa [φ] using hGd).comp
      (f := φ) (0 : ℂ) hφd
  have hI : fderiv ℝ G' 0 Complex.I = fderiv ℝ G z₀ (α⁻¹ * Complex.I) := by
    rw [hG'd.fderiv]
    simp
  have hpos' : 0 < fderiv ℝ G' 0 Complex.I := by rwa [hI]
  -- Continuity of `w ↦ fderiv G' w I` at `0`.
  have hcont_fderiv : ContinuousOn (fderiv ℝ G') W' :=
    hG'2.continuousOn_fderiv_of_isOpen hW'open (by norm_num)
  have hcont0 : ContinuousAt (fderiv ℝ G') 0 :=
    hcont_fderiv.continuousAt (hW'open.mem_nhds h0W')
  have hcont_apply : ContinuousAt (fun w : ℂ => fderiv ℝ G' w Complex.I) 0 :=
    hcont0.clm_apply continuousAt_const
  have hmem_pos : {w : ℂ | 0 < fderiv ℝ G' w Complex.I} ∈ 𝓝 (0 : ℂ) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (fderiv ℝ G' 0 Complex.I) :=
      isOpen_Ioi.mem_nhds hpos'
    have := hcont_apply.preimage_mem_nhds hmem
    simpa [Set.preimage, Set.mem_Ioi] using this
  obtain ⟨ρ0, hρ0pos, hρ0sub⟩ := Metric.mem_nhds_iff.mp hmem_pos
  obtain ⟨ρ1, hρ1pos, hρ1sub⟩ := Metric.mem_nhds_iff.mp (hW'open.mem_nhds h0W')
  let r1 : ℝ := min ρ0 ρ1
  have hr1pos : 0 < r1 := lt_min hρ0pos hρ1pos
  have hball_r1_W' : Metric.ball (0 : ℂ) r1 ⊆ W' := fun w hw =>
    hρ1sub (Metric.ball_subset_ball (min_le_right _ _) hw)
  have hball_r1_pos : Metric.ball (0 : ℂ) r1 ⊆ {w : ℂ | 0 < fderiv ℝ G' w Complex.I} :=
    fun w hw => hρ0sub (Metric.ball_subset_ball (min_le_left _ _) hw)
  -- Choose the final radius `ρ` so that the graph point `x + i f x` and the vertical segment
  -- stay in `ball 0 r1`, and `|f x| < r1/4` whenever `|x| < ρ`.
  have hf_cont : ContinuousAt f 0 :=
    (hf.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))).continuousAt
  have hf_small_nhds : {x : ℝ | |f x| < r1 / 4} ∈ 𝓝 (0 : ℝ) := by
    have hball : Metric.ball (0 : ℝ) (r1 / 4) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds (0 : ℝ) (by positivity)
    have hball' : Metric.ball (0 : ℝ) (r1 / 4) ∈ 𝓝 (f 0) := by simpa [hf0] using hball
    have h := hf_cont.preimage_mem_nhds hball'
    filter_upwards [h] with x hx
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨σ, hσpos, hσsub⟩ := Metric.mem_nhds_iff.mp hf_small_nhds
  let ρ : ℝ := min (r1 / 4) (min σ 1)
  have hρpos : 0 < ρ := lt_min (by positivity) (lt_min hσpos zero_lt_one)
  have hρr1 : ρ < r1 := by
    have h : ρ ≤ r1 / 4 := min_le_left _ _
    nlinarith [hr1pos, hρpos]
  have hρσ : ρ ≤ σ := le_trans (min_le_right _ _) (min_le_left _ _)
  refine ⟨ρ, hρpos, ?_⟩
  intro z _hz hw hneg
  set w : ℂ := α * (z - z₀) with hw_def
  let x : ℝ := w.re
  let y : ℝ := w.im
  have hw_small : ‖w‖ < ρ := by simpa [hw_def] using hw
  have hz_eq : z = z₀ + α⁻¹ * w := by
    rw [hw_def]
    rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
    ring
  have hG'w : G' w = G z := by
    dsimp only [G', φ]
    rw [hz_eq]
  have hneg' : G' w < 0 := by rwa [hG'w]
  have hx_abs : |x| < ρ := (Complex.abs_re_le_norm w).trans_lt hw_small
  have hy_abs : |y| < ρ := (Complex.abs_im_le_norm w).trans_lt hw_small
  have hρle : ρ ≤ r1 / 4 := min_le_left _ _
  have hx_r1 : |x| < r1 / 4 := lt_of_lt_of_le hx_abs hρle
  have hy_r1 : |y| < r1 / 4 := lt_of_lt_of_le hy_abs hρle
  have hfx_small : |f x| < r1 / 4 := by
    apply hσsub
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show x - 0 = x by ring]
    exact hx_abs.trans_le hρσ
  have hx_r1_half : |x| < r1 / 2 := by linarith [hx_r1, hr1pos]
  have hfx_r1_half : |f x| < r1 / 2 := by linarith [hfx_small, hr1pos]
  have hy_r1_half : |y| < r1 / 2 := by linarith [hy_r1, hr1pos]
  have hw_eq_xy : (x : ℂ) + (y : ℂ) * Complex.I = w := by
    apply Complex.ext <;> simp [x, y]
  -- Norm bounds: `x + i t ∈ ball 0 r1` for `|x| < r1/4`, `|t| ≤ r1/2`.
  have hnorm_bound : ∀ t : ℝ, |t| ≤ r1 / 2 →
      ‖(x : ℂ) + (t : ℂ) * Complex.I‖ < r1 := by
    intro t ht
    have h1 : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ≤ |x| + |t| := by
      calc
        ‖(x : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖(x : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x| + |t| := by
          simp [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    linarith [hx_r1_half, hr1pos]
  have hfx_mem_ball : (x : ℂ) + (f x : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) r1 := by
    rw [Metric.mem_ball, dist_zero_right]
    apply hnorm_bound
    exact le_of_lt hfx_r1_half
  have hfx_mem_Icc : f x ∈ Icc (-(r1 / 2)) (r1 / 2) :=
    abs_le.mp (le_of_lt hfx_r1_half)
  have hy_mem_Icc : y ∈ Icc (-(r1 / 2)) (r1 / 2) :=
    abs_le.mp (le_of_lt hy_r1_half)
  -- The graph point has value `0`.
  have hG'fx : G' ((x : ℂ) + (f x : ℂ) * Complex.I) = 0 := by
    have hWfx : (x : ℂ) + (f x : ℂ) * Complex.I ∈ W' := hball_r1_W' hfx_mem_ball
    have h := (hgraph' _ hWfx).mpr (by simp [x])
    exact h
  -- The vertical map `t ↦ G'(x + i t)` is strictly increasing on `[-r1/2, r1/2]`.
  let ψ : ℝ → ℝ := fun t => G' ((x : ℂ) + (t : ℂ) * Complex.I)
  have hlin_cont : ContinuousOn (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I)
      (Icc (-(r1 / 2)) (r1 / 2)) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hlin_maps : MapsTo (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I)
      (Icc (-(r1 / 2)) (r1 / 2)) W' := by
    intro t ht
    apply hball_r1_W'
    rw [Metric.mem_ball, dist_zero_right]
    exact hnorm_bound t (abs_le.mpr ht)
  have hψ_cont : ContinuousOn ψ (Icc (-(r1 / 2)) (r1 / 2)) :=
    hG'2.continuousOn.comp hlin_cont hlin_maps
  have hlin_deriv : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) t :=
      h1.mul_const Complex.I
    have h3 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I)
        ((1 : ℂ) * Complex.I) t :=
      h2.const_add (x : ℂ)
    simpa using h3
  have hψ_deriv : ∀ t ∈ interior (Icc (-(r1 / 2)) (r1 / 2)), 0 < deriv ψ t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_abs : |t| < r1 / 2 := abs_lt.mpr ht
    have ht_ball : (x : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) r1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hnorm_bound t (le_of_lt ht_abs)
    have htW' : (x : ℂ) + (t : ℂ) * Complex.I ∈ W' := hball_r1_W' ht_ball
    have hG'diff : DifferentiableAt ℝ G' ((x : ℂ) + (t : ℂ) * Complex.I) :=
      (hG'2.contDiffAt (hW'open.mem_nhds htW')).differentiableAt (by norm_num)
    have hcomp_d : HasDerivAt ψ
        (fderiv ℝ G' ((x : ℂ) + (t : ℂ) * Complex.I) Complex.I) t :=
      by
        have h := hG'diff.hasFDerivAt.comp_hasDerivAt (x := t)
          (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) (hlin_deriv t)
        exact h
    rw [hcomp_d.deriv]
    exact hball_r1_pos ht_ball
  have hψ_mono : StrictMonoOn ψ (Icc (-(r1 / 2)) (r1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hψ_cont hψ_deriv
  have hψ_fx : ψ (f x) = 0 := by
    simpa [ψ] using hG'fx
  have hψ_y : ψ y = G' w := by
    have : (x : ℂ) + (y : ℂ) * Complex.I = w := hw_eq_xy
    simp [ψ, this]
  -- Compare `y` and `f x`.
  change y < f x
  by_contra hle
  have hle' : f x ≤ y := le_of_not_gt hle
  rcases lt_or_eq_of_le hle' with hlt | heq
  · have hmono := hψ_mono hfx_mem_Icc hy_mem_Icc hlt
    rw [hψ_fx, hψ_y] at hmono
    linarith [hneg']
  · have hzero : G' w = 0 := by
      have hw_ball : w ∈ Metric.ball (0 : ℂ) r1 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hw_small.trans hρr1
      have hw_W' : w ∈ W' := hball_r1_W' hw_ball
      apply (hgraph' w hw_W').mpr
      simp [x, y, heq]
    linarith [hneg']

end TauCeti

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

theorem exists_tangentBallAt_of_isRegularValue
    [T2Space X] [LocallyConnectedSpace X]
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 g) (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0)
    (hK : FilledHullRegularity {x | g x ≤ 0})
    {q : X} (hq : q ∈ frontier (interior (relCompactFilledHull X {x | g x ≤ 0}))) :
    TangentBallAt (interior (relCompactFilledHull X {x | g x ≤ 0})) q := by
  -- Real `C¹`/`C²` structures underlying the complex structure.
  have : IsManifold 𝓘(ℝ, ℂ) 1 X :=
    IsManifold.restrictScalars_of_ne_zero (n := 1) (m := 1) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) 1 X)
  have : IsManifold 𝓘(ℝ, ℂ) 2 X :=
    IsManifold.restrictScalars_of_ne_zero (n := 2) (m := 1) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) 1 X)
  have hg1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 g := hg.of_le (by simp)
  -- `g q = 0` on the frontier.
  have hqL : q ∈ frontier (relCompactFilledHull X {x | g x ≤ 0}) := by
    have h := frontier_interior_relCompactFilledHull hK
    rwa [h] at hq
  have hqg : g q = 0 := frontier_relCompactFilledHull_subset_level hg1 hreg hqL
  -- Holomorphic chart at `q`, and the real chart representative `G = g ∘ e.symm`.
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ q
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas q
  have hqsrc : q ∈ e.source := mem_chart_source ℂ q
  have hz₀ : e q ∈ e.target := e.map_source hqsrc
  have hS : IsOpen e.target := e.open_target
  have he_real : e ∈ maximalAtlas 𝓘(ℝ, ℂ) 2 X :=
    IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero (n := 2) (m := 1)
      (by simp) he
  have hsymm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_real
  have hG : ContDiffOn ℝ 2 (fun z : ℂ => g (e.symm z)) e.target := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 (fun z : ℂ => g (e.symm z)) e.target :=
      hg.comp_contMDiffOn hsymm
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hG0 : g (e.symm (e q)) = 0 := by
    rw [e.left_inv hqsrc, hqg]
  have hdG : fderiv ℝ (fun z : ℂ => g (e.symm z)) (e q) ≠ 0 := by
    have h := TauCeti.mfderiv_chartRep_deriv_nonzero (X := X) (g := g)
      hg1 hreg hqg
    simpa [e] using h
  -- Implicit graph from `TangentBallBridgeDraft.lean` (merge/import it before this module).
  obtain ⟨α, W, f, hα, hWopen, hz₀W, hWsub, hf2, hf0, hderivf0, hgraph, hderiv_pos⟩ :=
    TauCeti.exists_implicitGraph_of_chartRep hS hz₀ hG hG0 hdG
  -- One-sided neighbourhood: `U = interior L` lies on the `{g < 0}` side near `q`.
  obtain ⟨O, hOopen, hqO, hOneg⟩ :=
    exists_open_interior_relCompactFilledHull_subset_neg hg1 hreg hK hq
  -- Graph-side sign lemma: `G < 0` is strictly below the graph.
  obtain ⟨δ, hδpos, hsign⟩ :=
    negative_imp_im_lt_of_graph (G := fun z : ℂ => g (e.symm z)) (f := f) (α := α)
      (z₀ := e q) (W := W) hα hWopen hz₀W (hG.mono hWsub) hG0 hf2 hf0 hderivf0
      hgraph hderiv_pos
  -- Flip `w ↦ -w`, `x ↦ -x` to put `U` on the upper-graph side.
  let α' : ℂ := -α
  let f' : ℝ → ℝ := fun x => -f (-x)
  have hα' : α' ≠ 0 := by simpa [α'] using neg_ne_zero.mpr hα
  have hf'0 : f' 0 = 0 := by simp [f', hf0]
  have hf'2 : ContDiffOn ℝ 2 f' (Ioo (-1) 1) := by
    have hneg : ContDiff ℝ 2 (fun x : ℝ => -x) := by
      simpa using (contDiff_const (𝕜 := ℝ) (n := 2) (c := (-1 : ℝ))).mul contDiff_id
    have hcomp : ContDiffOn ℝ 2 (fun x : ℝ => f (-x)) (Ioo (-1) 1) := by
      refine hf2.comp hneg.contDiffOn ?_
      intro x hx
      rw [mem_Ioo] at hx ⊢
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa [f'] using hcomp.neg
  have hderivf'0 : deriv f' 0 = 0 := by
    have hf_diff : DifferentiableAt ℝ f 0 :=
      (hf2.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))).differentiableAt
        (by norm_num)
    have hf_deriv : HasDerivAt f 0 0 := by
      have h := hf_diff.hasDerivAt
      rwa [hderivf0] at h
    have hneg_d : HasDerivAt (fun x : ℝ => -x) (-1) 0 := by
      have h : HasDerivAt (fun x : ℝ => x) (1 : ℝ) 0 := hasDerivAt_id 0
      exact h.neg
    have hf_deriv' : HasDerivAt f 0 (-0) := by simpa using hf_deriv
    have hcomp_d : HasDerivAt (fun x : ℝ => f (-x)) (0 * (-1)) 0 :=
      hf_deriv'.comp 0 hneg_d
    have h := (hcomp_d.neg).deriv
    simpa [f', neg_mul] using h
  -- Choose a small chart ball `V = O ∩ e.source ∩ e⁻¹'(ball (e q) r)`.
  have hWT : W ∩ e.target ∈ 𝓝 (e q) :=
    (hWopen.inter e.open_target).mem_nhds ⟨hz₀W, hz₀⟩
  obtain ⟨rW, hrWpos, hrWsub⟩ := Metric.mem_nhds_iff.mp hWT
  have hsymm_cont : ContinuousAt e.symm (e q) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz₀)
  have hO_nhds : e.symm ⁻¹' O ∈ 𝓝 (e q) := by
    have hq : e.symm (e q) = q := e.left_inv hqsrc
    have hmem : O ∈ 𝓝 (e.symm (e q)) := by simpa [hq] using hOopen.mem_nhds hqO
    exact hsymm_cont.preimage_mem_nhds hmem
  obtain ⟨rO, hrOpos, _hrOsub⟩ := Metric.mem_nhds_iff.mp hO_nhds
  have hcont_delta : ContinuousAt (fun w : ℂ => α * (w - e q)) (e q) :=
    continuous_const.mul (continuous_id.sub continuous_const) |>.continuousAt
  have hdelta_nhds : {w : ℂ | ‖α * (w - e q)‖ < δ} ∈ 𝓝 (e q) := by
    have hval : α * (e q - e q) = 0 := by simp
    have hmem : Metric.ball (0 : ℂ) δ ∈ 𝓝 (α * (e q - e q)) := by
      simpa [hval] using Metric.ball_mem_nhds (0 : ℂ) hδpos
    have hpre := hcont_delta.preimage_mem_nhds hmem
    simpa [Set.preimage, Metric.mem_ball, dist_zero_right] using hpre
  obtain ⟨rδ, hrδpos, hrδsub⟩ := Metric.mem_nhds_iff.mp hdelta_nhds
  let r : ℝ := (min (min rW rO) rδ) / 2
  have hrmin : 0 < min (min rW rO) rδ :=
    lt_min (lt_min hrWpos hrOpos) hrδpos
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrW : r < rW := by
    dsimp [r]
    have h1 : min (min rW rO) rδ ≤ min rW rO := min_le_left _ _
    have h2 : min rW rO ≤ rW := min_le_left _ _
    nlinarith [hrmin, h1, h2]
  have hrδ : r < rδ := by
    dsimp [r]
    have h1 : min (min rW rO) rδ ≤ rδ := min_le_right _ _
    nlinarith [hrmin, h1]
  let V : Set X := O ∩ (e.source ∩ e ⁻¹' Metric.ball (e q) r)
  have hVopen : IsOpen V :=
    hOopen.inter (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
  have hqV : q ∈ V := ⟨hqO, hqsrc, by
    change e q ∈ Metric.ball (e q) r
    simpa [Metric.mem_ball] using hrpos⟩
  have hVsubsource : V ⊆ e.source := fun x hx => hx.2.1
  -- `closure V` is compact and inside `e.source`.
  have hcb_sub_target : Metric.closedBall (e q) r ⊆ e.target := by
    intro w hw
    have hwle : dist w (e q) ≤ r := Metric.mem_closedBall.mp hw
    have hwlt : dist w (e q) < rW := lt_of_le_of_lt hwle hrW
    exact (hrWsub (Metric.mem_ball.mpr hwlt)).2
  let Kc : Set X := e.symm '' Metric.closedBall (e q) r
  have hKc_compact : IsCompact Kc :=
    (isCompact_closedBall (e q) r).image_of_continuousOn
      (e.symm.continuousOn.mono hcb_sub_target)
  have hV_sub_Kc : V ⊆ Kc := by
    rintro x ⟨_, hxsrc, hxball⟩
    refine ⟨e x, Metric.ball_subset_closedBall hxball, ?_⟩
    exact e.left_inv hxsrc
  have hKc_sub_source : Kc ⊆ e.source := by
    rintro y ⟨w, hw, rfl⟩
    have hw' : w ∈ e.symm.source := by simpa using hcb_sub_target hw
    have := e.symm.map_source hw'
    simpa using this
  have hclosure_compact : IsCompact (closure V) :=
    hKc_compact.of_isClosed_subset isClosed_closure
      (closure_minimal hV_sub_Kc hKc_compact.isClosed)
  have hclosure_sub_source : closure V ⊆ e.source :=
    (closure_minimal hV_sub_Kc hKc_compact.isClosed).trans hKc_sub_source
  -- Upper-graph containment on `U ∩ V`.
  have hV_upper : ∀ z ∈ e '' ((interior (relCompactFilledHull X {x | g x ≤ 0})) ∩ V),
      f' ((α' * (z - e q)).re) < (α' * (z - e q)).im := by
    rintro z ⟨x, hx, rfl⟩
    have hxU : x ∈ interior (relCompactFilledHull X {x | g x ≤ 0}) := hx.1
    have hxV : x ∈ V := hx.2
    have hxO : x ∈ O := hxV.1
    have hxsrc : x ∈ e.source := hxV.2.1
    have hxball : e x ∈ Metric.ball (e q) r := hxV.2.2
    have hxW : e x ∈ W := by
      have hlt : dist (e x) (e q) < rW := lt_of_lt_of_le (Metric.mem_ball.mp hxball) (le_of_lt hrW)
      exact (hrWsub (Metric.mem_ball.mpr hlt)).1
    have hxδ : ‖α * (e x - e q)‖ < δ := by
      apply hrδsub
      have hlt : dist (e x) (e q) < rδ :=
        lt_of_lt_of_le (Metric.mem_ball.mp hxball) (le_of_lt hrδ)
      simpa [Metric.mem_ball] using hlt
    have hGx_neg : g (e.symm (e x)) < 0 := by
      rw [e.left_inv hxsrc]
      exact hOneg ⟨hxU, hxO⟩
    have hlow := hsign (e x) hxW hxδ hGx_neg
    have hwneg : α' * (e x - e q) = -(α * (e x - e q)) := by
      dsimp [α']; ring
    have hf'eq : f' ((α' * (e x - e q)).re) = -f ((α * (e x - e q)).re) := by
      rw [hwneg, Complex.neg_re]
      simp [f']
    have him' : (α' * (e x - e q)).im = -(α * (e x - e q)).im := by
      rw [hwneg, Complex.neg_im]
    rw [hf'eq, him']
    linarith
  exact tangentBallAt_of_upperGraphData he hqsrc hq hα' hf'2 hf'0 hderivf'0
    ⟨V, hVopen, hqV, hVsubsource, hclosure_compact, hclosure_sub_source, hV_upper⟩

/-- **Local barrier at a regular boundary point of a regular filled hull** (conditional on the
tangent-ball bridge, which is the sole `sorry` above). -/
theorem isLocalBarrierAt_interior_relCompactFilledHull
    [T2Space X] [LocallyConnectedSpace X]
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 g) (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0)
    (hK : FilledHullRegularity {x | g x ≤ 0})
    {q : X} (hq : q ∈ frontier (interior (relCompactFilledHull X {x | g x ≤ 0}))) :
    ∃ b : X → ℝ, IsLocalBarrierAt (interior (relCompactFilledHull X {x | g x ≤ 0})) q b :=
  isLocalBarrierAt_of_tangentBallAt
    (exists_tangentBallAt_of_isRegularValue hg hreg hK hq)

end TauCeti.RiemannSurface

end

end
