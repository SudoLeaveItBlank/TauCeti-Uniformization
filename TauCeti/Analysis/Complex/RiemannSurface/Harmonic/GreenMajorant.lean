/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenExcision
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Green

import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# A global superharmonic majorant for the Green function

This file constructs the candidate global superharmonic majorant `greenMajorant` with a
logarithmic pole and proves its continuity and superharmonicity, together with the planar
radial comparison lemmas used in the gluing argument.

## Main declarations

* `TauCeti.RiemannSurface.greenMajorant`: the candidate majorant.
* `TauCeti.RiemannSurface.subharmonicAt_greenMajorant_sphere`: superharmonicity at the inner
  sphere.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology
open InnerProductSpace
open MeasureTheory

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The local logarithmic pole model `x ↦ -(2π)⁻¹ log ‖e x - c‖` attached to a chart `e` and a
point `c` of its target. -/
@[expose] noncomputable def greenPoleModel (e : OpenPartialHomeomorph X ℂ) (c : ℂ) : X → ℝ :=
  fun x => -(2 * Real.pi)⁻¹ * Real.log ‖e x - c‖

/-- The normalizing inner boundary value `(2π)⁻¹ (-log r + log R)` of the approximate Green
solution on the excised domain `U \ closedBall_r` inside the chart ball of radius `R`. -/
@[expose] noncomputable def greenAnnulusValue (r R : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (-Real.log r + Real.log R)

omit [ChartedSpace ℂ X] in
/-- At the centre of a coordinate disc, the coordinate Green kernel is the radial logarithmic
model. -/
theorem greenKernelCoord_center_eq {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) {x : X} (hx : x ∈ e.source) (hxc : x ≠ e.symm c) :
    greenKernelCoord e c R c x =
      greenPoleModel e c x + (2 * Real.pi)⁻¹ * Real.log R := by
  have hne : e x - c ≠ 0 := by
    intro h
    apply hxc
    have : e x = c := sub_eq_zero.mp h
    rw [← this, e.left_inv hx]
  have hnorm : ‖R⁻¹ • (e x - c)‖ = R⁻¹ * ‖e x - c‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hlog : Real.log (R⁻¹ * ‖e x - c‖) = -Real.log R + Real.log ‖e x - c‖ := by
    rw [Real.log_mul (inv_ne_zero hR.ne') (norm_ne_zero_iff.mpr hne), Real.log_inv]
  calc greenKernelCoord e c R c x
      = planarGreenKernelDisk c R c (e x) := rfl
    _ = planarNewtonianKernel (R⁻¹ • (e x - c)) := by
      rw [planarGreenKernelDisk_def, sub_self, smul_zero, planarGreenKernel_def]
      simp [planarNewtonianKernel_def]
    _ = -(2 * Real.pi)⁻¹ * Real.log (R⁻¹ * ‖e x - c‖) := by
      rw [planarNewtonianKernel_def, hnorm]
    _ = -(2 * Real.pi)⁻¹ * (-Real.log R + Real.log ‖e x - c‖) := by rw [hlog]
    _ = greenPoleModel e c x + (2 * Real.pi)⁻¹ * Real.log R := by
      rw [greenPoleModel]
      ring


/-- The normalizing inner boundary value is positive when `0 < r < R`. -/
theorem greenAnnulusValue_pos {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    0 < greenAnnulusValue r R := by
  have hlog : Real.log r < Real.log R := Real.log_lt_log hr hR
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  unfold greenAnnulusValue
  nlinarith



/-! ### Construction of the majorant -/

/-- A candidate global superharmonic majorant with a logarithmic pole: inside the coordinate ball
of radius `ρ` it is a translate of the coordinate Green kernel, outside it is a scaled normalized
approximate Green solution, and outside `U` it vanishes. -/
@[expose] noncomputable def greenMajorant (U : Set X) (e : OpenPartialHomeomorph X ℂ) (c : ℂ)
    (ρ R M : ℝ) (v : X → ℝ) : X → ℝ := by
  classical
  exact fun x => if x ∈ coordBall e c ρ then M + greenKernelCoord e c ρ c x
    else if x ∈ U then (M / greenAnnulusValue ρ R) * v x else 0

omit [ChartedSpace ℂ X] in
/-- The coordinate Green kernel is continuous at every point of the chart source away from its
pole. -/
theorem continuousAt_greenKernelCoord_center {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hcT : c ∈ e.target) {x : X} (hx : x ∈ e.source)
    (hxc : e x ≠ c) :
    ContinuousAt (greenKernelCoord e c R c) x := by
  have hsrc : e.source ∈ 𝓝 x := e.open_source.mem_nhds hx
  have hne : ∀ᶠ y in 𝓝 x, e y ≠ c :=
    (e.continuousAt hx).preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hxc)
  have hmodel : ContinuousAt (fun y => -(2 * Real.pi)⁻¹ * Real.log ‖e y - c‖) x := by
    have hsub : ContinuousAt (fun y => e y - c) x :=
      (e.continuousAt hx).sub continuousAt_const
    have hnorm : ContinuousAt (fun y => ‖e y - c‖) x :=
      ContinuousAt.comp (g := norm) (f := fun y => e y - c)
        (continuous_norm.continuousAt) hsub
    have hpos : ‖e x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc)
    have hlog : ContinuousAt (fun y => Real.log ‖e y - c‖) x :=
      hnorm.log hpos
    exact continuousAt_const.mul hlog
  have hfun : greenKernelCoord e c R c =ᶠ[𝓝 x]
      fun y => -(2 * Real.pi)⁻¹ * Real.log ‖e y - c‖ + (2 * Real.pi)⁻¹ * Real.log R := by
    filter_upwards [hsrc, hne] with y hyS hyc
    have hyne : y ≠ e.symm c := by
      intro h
      apply hyc
      rw [h]
      exact e.right_inv hcT
    rw [greenKernelCoord_center_eq hR hyS hyne, greenPoleModel]
  exact (hmodel.add continuousAt_const).congr hfun.symm

omit [ChartedSpace ℂ X] in
/-- **Continuity of the majorant away from the pole.** -/
theorem continuousAt_greenMajorant [T2Space X] {U : Set X}
    (hU : IsOpen U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hM : 0 < M) {v : X → ℝ}
    (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c ρ)))
    (hvinner : EqOn v (fun _ => greenAnnulusValue ρ R) (e.symm '' Metric.sphere c ρ))
    {x : X} (hxV : x ∈ U \ {e.symm c}) :
    ContinuousAt (greenMajorant U e c ρ R M v) x := by
  classical
  let K : Set X := e.symm '' Metric.closedBall c ρ
  have hRpos : 0 < R := hρ.trans hρR
  have hcT : c ∈ e.target := hball (Metric.mem_closedBall_self hRpos.le)
  have hc₀pos : 0 < greenAnnulusValue ρ R := greenAnnulusValue_pos hρ hρR
  have hrc : Metric.closedBall c ρ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hball
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall c ρ).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hcoord_open : coordBall e c R ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hAopen : IsOpen (U \ K) := hU.sdiff hKclosed
  by_cases hxK : x ∈ K
  · rcases hxK with ⟨z, hz, rfl⟩
    have hzT : z ∈ e.target := hrc hz
    have hx_src : e.symm z ∈ e.source := e.map_target hzT
    have hx_ne : e.symm z ≠ e.symm c := by simpa using hxV.2
    have hz_ne : z ≠ c := by
      intro h
      apply hx_ne
      rw [h]
    have hnpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hnle : ‖z - c‖ ≤ ρ := by
      have := Metric.mem_closedBall.mp hz
      simpa only [dist_eq_norm] using this
    have hxU : e.symm z ∈ U := hcoord_open ⟨z, by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith, rfl⟩
    by_cases hlt : ‖z - c‖ < ρ
    · -- inside the open coordinate ball
      have hxball : e.symm z ∈ coordBall e c ρ := by
        refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
        simpa only [dist_eq_norm] using hlt
      have hcontg : ContinuousAt (greenKernelCoord e c ρ c) (e.symm z) :=
        continuousAt_greenKernelCoord_center hρ hcT hx_src (by
          intro h
          have h' : z = c := by
            have := h
            rwa [e.right_inv hzT] at this
          have : ‖z - c‖ = 0 := by rw [h', sub_self, norm_zero]
          linarith)
      have hφeq : greenMajorant U e c ρ R M v =ᶠ[𝓝 (e.symm z)]
          fun y => M + greenKernelCoord e c ρ c y := by
        filter_upwards [(isOpen_coordBall hrc).mem_nhds hxball] with y hy
        simp [greenMajorant, hy]
      exact (continuousAt_const.add hcontg).congr hφeq.symm
    · -- on the inner sphere
      have hn_eq : ‖z - c‖ = ρ := le_antisymm hnle (le_of_not_gt hlt)
      have hz_sphere : z ∈ Metric.sphere c ρ :=
        Metric.mem_sphere.mpr (by simpa only [dist_eq_norm] using hn_eq)
      have hx_sphere : e.symm z ∈ e.symm '' Metric.sphere c ρ := ⟨z, hz_sphere, rfl⟩
      have hxfront : e.symm z ∈ frontier (U \ K) :=
        inner_sphere_mem_frontier_excised hU hρ hρR hball hcoord_open hz_sphere
      have hxclA : e.symm z ∈ closure (U \ K) := frontier_subset_closure hxfront
      have hvx : v (e.symm z) = greenAnnulusValue ρ R := hvinner hx_sphere
      have hgcont : ContinuousAt (fun y => M + greenKernelCoord e c ρ c y) (e.symm z) := by
        refine continuousAt_const.add (continuousAt_greenKernelCoord_center hρ hcT hx_src ?_)
        intro h
        have h' : z = c := by
          have := h
          rwa [e.right_inv hzT] at this
        have : ‖z - c‖ = 0 := by rw [h', sub_self, norm_zero]
        linarith
      have hgc : greenKernelCoord e c ρ c (e.symm z) = 0 := by
        rw [greenKernelCoord_center_eq hρ hx_src hx_ne]
        simp only [greenPoleModel, e.right_inv hzT, hn_eq]
        ring
      have hx_v : greenMajorant U e c ρ R M v (e.symm z) = M := by
        have hnotball : e.symm z ∉ coordBall e c ρ := by
          intro h
          rcases h with ⟨w, hw, hwe⟩
          have hzw : z = w := by
            have := congrArg e hwe
            simpa only [e.right_inv hzT, e.right_inv (hrc (Metric.ball_subset_closedBall hw))]
              using this.symm
          have hwlt : ‖w - c‖ < ρ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
          rw [← hzw] at hwlt
          linarith
        simp only [greenMajorant, hnotball, hxU, ↓reduceIte]
        rw [hvx]
        field_simp [hc₀pos.ne']
      have htendM : Tendsto (greenMajorant U e c ρ R M v) (𝓝 (e.symm z)) (𝓝 M) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hr_nonneg : 0 ≤ M / greenAnnulusValue ρ R := div_nonneg hM.le hc₀pos.le
        let ε₁ : ℝ := ε / (M / greenAnnulusValue ρ R + 1)
        have hε₁pos : 0 < ε₁ := div_pos hε (by positivity)
        have hin : ∀ᶠ y in 𝓝 (e.symm z),
            y ∈ coordBall e c ρ → |(M + greenKernelCoord e c ρ c y) - M| < ε := by
          have hdist : ∀ᶠ y in 𝓝 (e.symm z),
              dist (M + greenKernelCoord e c ρ c y) M < ε := by
            have ht := hgcont.tendsto
            rw [hgc] at ht
            simpa only [add_zero] using Metric.tendsto_nhds.mp ht ε hε
          filter_upwards [hdist] with y hy _
          simpa only [Real.dist_eq, add_sub_cancel_left] using hy
        have hvT : Tendsto v (𝓝[closure (U \ K)] (e.symm z))
            (𝓝 (greenAnnulusValue ρ R)) := by
          have h : ContinuousWithinAt v (closure (U \ e.symm '' Metric.closedBall c ρ))
              (e.symm z) := hvcont (e.symm z) hxclA
          have h' : Tendsto v (𝓝[closure (U \ e.symm '' Metric.closedBall c ρ)] (e.symm z))
              (𝓝 (v (e.symm z))) := h
          rw [hvx] at h'
          simpa only [K] using h'
        have hv_ev : ∀ᶠ y in 𝓝[closure (U \ K)] (e.symm z),
            dist (v y) (greenAnnulusValue ρ R) < ε₁ :=
          Metric.tendsto_nhds.mp hvT ε₁ hε₁pos
        rw [eventually_nhdsWithin_iff] at hv_ev
        have hevU : ∀ᶠ y in 𝓝 (e.symm z), y ∈ U := hU.mem_nhds hxU
        have hout : ∀ᶠ y in 𝓝 (e.symm z), y ∈ U → y ∉ coordBall e c ρ →
            |((M / greenAnnulusValue ρ R) * v y) - M| < ε := by
          filter_upwards [hv_ev] with y hy hyU hyNotBall
          have hycl : y ∈ closure (U \ K) := by
            by_cases hyK : y ∈ K
            · rcases hyK with ⟨w, hw, rfl⟩
              have hwle : ‖w - c‖ ≤ ρ := by
                simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
              have hwge : ρ ≤ ‖w - c‖ := by
                by_contra hlt
                rw [not_le] at hlt
                exact hyNotBall ⟨w, Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hlt),
                  rfl⟩
              have hweq : ‖w - c‖ = ρ := le_antisymm hwle hwge
              have hw_sphere : w ∈ Metric.sphere c ρ :=
                Metric.mem_sphere.mpr (by simpa only [dist_eq_norm] using hweq)
              exact frontier_subset_closure
                (inner_sphere_mem_frontier_excised hU hρ hρR hball hcoord_open hw_sphere)
            · exact subset_closure ⟨hyU, hyK⟩
          have hdist := hy hycl
          rw [Real.dist_eq] at hdist
          have hmul : ((M / greenAnnulusValue ρ R) * v y) - M =
              (M / greenAnnulusValue ρ R) * (v y - greenAnnulusValue ρ R) := by
            field_simp [hc₀pos.ne']
          rw [hmul, abs_mul, abs_of_nonneg hr_nonneg]
          have hmulε : (M / greenAnnulusValue ρ R) * ε₁ < ε := by
            dsimp only [ε₁]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < M / greenAnnulusValue ρ R + 1)]
            nlinarith [hε, hr_nonneg, hM.le]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist.le hr_nonneg) hmulε
        filter_upwards [hevU, hin, hout] with y hyU hyin hyout
        by_cases hyball : y ∈ coordBall e c ρ
        · have h := hyin hyball
          have hyval : greenMajorant U e c ρ R M v y =
              M + greenKernelCoord e c ρ c y := by
            simp [greenMajorant, hyball]
          rw [hyval]
          simpa only [Real.dist_eq] using h
        · have h := hyout hyU hyball
          have hyval : greenMajorant U e c ρ R M v y =
              (M / greenAnnulusValue ρ R) * v y := by
            simp [greenMajorant, hyball, hyU]
          rw [hyval]
          simpa only [Real.dist_eq] using h
      rw [ContinuousAt, hx_v]
      exact htendM
  · -- outside the closed ball `K`
    have hx_notK : x ∉ K := hxK
    have hxA : x ∈ U \ K := ⟨hxV.1, hx_notK⟩
    have hcontv : ContinuousAt v x :=
      hvcont.continuousAt (Filter.mem_of_superset (hAopen.mem_nhds hxA) subset_closure)
    have hφeq : greenMajorant U e c ρ R M v =ᶠ[𝓝 x]
        fun y => (M / greenAnnulusValue ρ R) * v y := by
      filter_upwards [hAopen.mem_nhds hxA] with y hy
      have hy_notball : y ∉ coordBall e c ρ := by
        intro hball_y
        apply hy.2
        rcases hball_y with ⟨w, hw, rfl⟩
        exact ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
      simp only [greenMajorant, hy_notball, hy.1, ↓reduceIte]
    exact (continuousAt_const.mul hcontv).congr hφeq.symm

/-! ### Planar auxiliary subharmonic functions -/

/-- A planar harmonic function changes only by a constant when a function is modified on an open
set. -/
theorem harmonicOnNhd_congr_planar {f g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hfg : EqOn f g U) (hf : InnerProductSpace.HarmonicOnNhd f U) :
    InnerProductSpace.HarmonicOnNhd g U := by
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hf z hz)
  filter_upwards [hU.mem_nhds hz] with w hw
  exact (hfg hw).symm

/-- The maximum of two logarithmic radial harmonic functions is subharmonic on a ball avoiding
the centre. -/
theorem subharmonicOn_planar_max_log {c : ℂ} {ρ R M δ : ℝ} (hρ : 0 < ρ)
    {y : ℂ} {r : ℝ} (havoid : ∀ w ∈ Metric.ball y r, w ≠ c) :
    TauCeti.SubharmonicOn
      (fun w => max (-M + (2 * Real.pi)⁻¹ * Real.log (‖w - c‖ / ρ))
        (-M + (M * δ / Real.log (R / ρ)) * Real.log (‖w - c‖ / ρ)))
      (Metric.ball y r) := by
  have hE2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hlog : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => Real.log ‖w - c‖)
      (Metric.ball y r) := by
    refine (TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE2 c).mono ?_
    intro w hw hwc
    exact havoid w hw hwc
  have hlogdiv : ∀ w ∈ Metric.ball y r,
      Real.log (‖w - c‖ / ρ) = Real.log ‖w - c‖ - Real.log ρ := by
    intro w hw
    have hne : ‖w - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (havoid w hw))
    exact Real.log_div hne hρ.ne'
  let L : ℝ := Real.log (R / ρ)
  let f1 : ℂ → ℝ := fun w => -M + (2 * Real.pi)⁻¹ * Real.log (‖w - c‖ / ρ)
  let f2 : ℂ → ℝ := fun w => -M + (M * δ / L) * Real.log (‖w - c‖ / ρ)
  have hf1 : InnerProductSpace.HarmonicOnNhd f1 (Metric.ball y r) := by
    have hconst : InnerProductSpace.HarmonicOnNhd
        (fun _ : ℂ => -M - (2 * Real.pi)⁻¹ * Real.log ρ) (Metric.ball y r) :=
      InnerProductSpace.harmonicOnNhd_const _
    have hsmul : InnerProductSpace.HarmonicOnNhd
        (fun w : ℂ => (2 * Real.pi)⁻¹ * Real.log ‖w - c‖) (Metric.ball y r) := by
      have := hlog.const_smul (c := (2 * Real.pi)⁻¹)
      exact harmonicOnNhd_congr_planar Metric.isOpen_ball
        (fun w _ => by simp only [Pi.smul_apply, smul_eq_mul]) this
    have hsum := hconst.add hsmul
    refine harmonicOnNhd_congr_planar Metric.isOpen_ball ?_ hsum
    intro w hw
    simp only [f1, hlogdiv w hw, Pi.add_apply]
    ring
  have hf2 : InnerProductSpace.HarmonicOnNhd f2 (Metric.ball y r) := by
    have hconst : InnerProductSpace.HarmonicOnNhd
        (fun _ : ℂ => -M - (M * δ / L) * Real.log ρ) (Metric.ball y r) :=
      InnerProductSpace.harmonicOnNhd_const _
    have hsmul : InnerProductSpace.HarmonicOnNhd
        (fun w : ℂ => (M * δ / L) * Real.log ‖w - c‖) (Metric.ball y r) := by
      have := hlog.const_smul (c := M * δ / L)
      exact harmonicOnNhd_congr_planar Metric.isOpen_ball
        (fun w _ => by simp only [Pi.smul_apply, smul_eq_mul]) this
    have hsum := hconst.add hsmul
    refine harmonicOnNhd_congr_planar Metric.isOpen_ball ?_ hsum
    intro w hw
    simp only [f2, hlogdiv w hw, Pi.add_apply]
    ring
  have hsup : TauCeti.SubharmonicOn (f1 ⊔ f2) (Metric.ball y r) :=
    (hf1.subharmonicOn.sup hf2.subharmonicOn Metric.isOpen_ball)
  refine hsup.congr Metric.isOpen_ball ?_
  intro w _
  rfl

/-- A planar harmonic function is subharmonic. -/
theorem harmonicOnNhd_planar_subharmonic {f : ℂ → ℝ} {U : Set ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f U) : TauCeti.SubharmonicOn f U :=
  hf.subharmonicOn

/-- Any affine function of `log ‖w - c‖` is planar harmonic away from `c`. -/
theorem harmonicOnNhd_planar_log_affine {c : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (havoid : ∀ w ∈ U, w ≠ c) (a b : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun w => a + b * Real.log ‖w - c‖) U := by
  have hE2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hlog : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => Real.log ‖w - c‖) U :=
    (TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE2 c).mono
      (fun w hw hwc => havoid w hw hwc)
  have hsmul : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => b * Real.log ‖w - c‖) U := by
    have := hlog.const_smul (c := b)
    exact harmonicOnNhd_congr_planar hU (fun w _ => by simp only [Pi.smul_apply, smul_eq_mul])
      this
  have hsum := (InnerProductSpace.harmonicOnNhd_const a).add hsmul
  refine harmonicOnNhd_congr_planar hU ?_ hsum
  intro w _
  simp only [Pi.add_apply]

/-- A continuous function that agrees near `z` with a planar harmonic function satisfies the
sub-mean-value inequality along a sequence of radii. -/
lemma frequently_le_setAverage_of_eventuallyEq_harmonic {w H : ℂ → ℝ} {U : Set ℂ}
    {z : ℂ} (hU : IsOpen U) (hz : z ∈ U) (hH : InnerProductSpace.HarmonicOnNhd H U)
    (heq : w =ᶠ[𝓝 z] H) :
    ∃ᶠ r in 𝓝[>] 0, w z ≤ ⨍ y in Metric.ball z r, w y := by
  have hsub := hH.subharmonicOn
  obtain ⟨ε, hε, _⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨δ, hδ, hδeq⟩ := Metric.eventually_nhds_iff.mp heq
  refine ((hsub.frequently_le_setAverage z hz).and_eventually
    (Ioo_mem_nhdsGT (lt_min hε hδ))).mono ?_
  intro r ⟨hrineq, hrlt⟩
  have hrδ : r < δ := lt_of_lt_of_le hrlt.2 (min_le_right _ _)
  have hwH : ∀ y ∈ Metric.ball z r, w y = H y := fun y hy =>
    hδeq (y := y) (lt_trans (Metric.mem_ball.mp hy) hrδ)
  have hzr : z ∈ Metric.ball z r := Metric.mem_ball_self hrlt.1
  have havg : (⨍ y in Metric.ball z r, w y) = (⨍ y in Metric.ball z r, H y) :=
    setAverage_congr_fun measurableSet_ball (ae_of_all _ fun y hy => hwH y hy)
  rw [hwH z hzr, havg]
  exact hrineq

omit [ChartedSpace ℂ X] in
/-- Geometry of a small chart ball around a point of the inner sphere. -/
private theorem greenMajorant_sphere_geometry
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    {z : ℂ} (hz : z ∈ Metric.sphere c ρ) :
    ∃ r₁ > 0, Metric.ball z r₁ ⊆ e.target ∧
      e.symm '' Metric.ball z r₁ ⊆ U \ {e.symm c} ∧
      (∀ w ∈ Metric.ball z r₁, ρ / 2 < ‖w - c‖ ∧ ‖w - c‖ < R) ∧
      (∀ w ∈ Metric.ball z r₁, ρ ≤ ‖w - c‖ → e.symm w ∉ coordBall e c ρ) := by
  classical
  let p : X := e.symm c
  have hRpos : 0 < R := hρ.trans hρR
  have hcT : c ∈ e.target := hball (Metric.mem_closedBall_self hRpos.le)
  have hrc : Metric.closedBall c ρ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hball
  have hballR : Metric.ball c R ⊆ e.target := Metric.ball_subset_closedBall.trans hball
  have hcoord_open : coordBall e c R ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcoord ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  have hn_eq : ‖z - c‖ = ρ := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
  let r₁ : ℝ := min (ρ / 2) ((R - ρ) / 2)
  have hr₁pos : 0 < r₁ := lt_min (half_pos hρ) (half_pos (sub_pos.mpr hρR))
  have hball_target : Metric.ball z r₁ ⊆ e.target := by
    intro w hw
    apply hballR
    rw [Metric.mem_ball]
    have htri : dist w c ≤ dist w z + dist z c := dist_triangle w z c
    have hwz : dist w z < r₁ := Metric.mem_ball.mp hw
    have hzd : dist z c = ρ := by simpa only [dist_eq_norm] using hn_eq
    have hr₂ : r₁ ≤ (R - ρ) / 2 := min_le_right _ _
    rw [hzd] at htri
    nlinarith
  have himg_ball : e.symm '' Metric.ball z r₁ ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    refine hcoord_open ⟨w, ?_, rfl⟩
    rw [Metric.mem_ball]
    have hwz : dist w z < r₁ := Metric.mem_ball.mp hw
    have hzd : dist z c = ρ := by simpa only [dist_eq_norm] using hn_eq
    have htri : dist w c ≤ dist w z + dist z c := dist_triangle w z c
    have hr₂ : r₁ ≤ (R - ρ) / 2 := min_le_right _ _
    rw [hzd] at htri
    nlinarith
  have hann : ∀ w ∈ Metric.ball z r₁, ρ / 2 < ‖w - c‖ ∧ ‖w - c‖ < R := by
    intro w hw
    have hwz : dist w z < r₁ := Metric.mem_ball.mp hw
    have hzd : dist z c = ρ := by simpa only [dist_eq_norm] using hn_eq
    have h1 : ρ / 2 < ‖w - c‖ := by
      have htri : dist z c ≤ dist z w + dist w c := dist_triangle z w c
      have htrin : ρ ≤ ‖w - z‖ + ‖w - c‖ := by
        simpa only [hzd, dist_comm, dist_eq_norm, norm_sub_rev] using htri
      have hwzn : ‖w - z‖ < r₁ := by simpa only [dist_eq_norm] using hwz
      have hr₁ : r₁ ≤ ρ / 2 := min_le_left _ _
      linarith
    have h2 : ‖w - c‖ < R := by
      have htri : dist w c ≤ dist w z + dist z c := dist_triangle w z c
      have htrin : ‖w - c‖ ≤ ‖w - z‖ + ρ := by
        simpa only [hzd, dist_eq_norm] using htri
      have hwzn : ‖w - z‖ < r₁ := by simpa only [dist_eq_norm] using hwz
      have hr₂ : r₁ ≤ (R - ρ) / 2 := min_le_right _ _
      linarith
    exact ⟨h1, h2⟩
  have himgV : e.symm '' Metric.ball z r₁ ⊆ U \ {p} := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨himg_ball ⟨w, hw, rfl⟩, ?_⟩
    intro h
    have hwT : w ∈ e.target := hball_target hw
    have hwc : w = c := by
      have h' : e.symm w = e.symm c := by
        simpa only [Set.mem_singleton_iff, p] using h
      have := congrArg e h'
      simpa only [e.right_inv hwT, e.right_inv hcT] using this
    have := (hann w hw).1
    rw [hwc, sub_self, norm_zero] at this
    linarith
  have hnotin_coord : ∀ w ∈ Metric.ball z r₁, ρ ≤ ‖w - c‖ → e.symm w ∉ coordBall e c ρ := by
    intro w hw hge hballw
    rcases hballw with ⟨v, hv, hve⟩
    have hwT : w ∈ e.target := hball_target hw
    have hvT : v ∈ e.target := hrc (Metric.ball_subset_closedBall hv)
    have hvw : w = v := by
      have := congrArg e hve
      simpa only [e.right_inv hwT, e.right_inv hvT] using this.symm
    have hlt : ‖v - c‖ < ρ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hv
    rw [← hvw] at hlt
    linarith
  refine ⟨r₁, hr₁pos, hball_target, ?_, hann, hnotin_coord⟩
  simpa only [p] using himgV

omit [ChartedSpace ℂ X] in
/-- Radial comparison data on a chart ball centred at a point of the inner sphere. -/
private theorem greenMajorant_sphere_data [T2Space X] {U : Set X}
    (hU : IsOpen U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {ρ R M δ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U) {v : X → ℝ}
    (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c ρ)))
    (hvinner : EqOn v (fun _ => greenAnnulusValue ρ R) (e.symm '' Metric.sphere c ρ))
    (hMpos : 0 < M)
    (hMratio : (2 * Real.pi)⁻¹ ≤ M * δ / Real.log (R / ρ))
    (hcomp : ∀ x ∈ coordBall e c R \ e.symm '' Metric.closedBall c ρ,
      δ * ((Real.log ‖e x - c‖ - Real.log ρ) / Real.log (R / ρ)) ≤
        1 - v x / greenAnnulusValue ρ R)
    {z : ℂ} (hz : z ∈ Metric.sphere c ρ) :
    ∃ r₁ > 0, ∃ Wplan : ℂ → ℝ,
      Metric.ball z r₁ ⊆ e.target ∧
      e.symm '' Metric.ball z r₁ ⊆ U \ {e.symm c} ∧
      (∀ w ∈ Metric.ball z r₁, ρ / 2 < ‖w - c‖ ∧ ‖w - c‖ < R) ∧
      TauCeti.SubharmonicOn Wplan (Metric.ball z r₁) ∧
      (∀ w ∈ Metric.ball z r₁,
        Wplan w ≤ -(greenMajorant U e c ρ R M v) (e.symm w)) ∧
      (∀ w ∈ Metric.ball z r₁, ‖w - c‖ = ρ →
        Wplan w = -(greenMajorant U e c ρ R M v) (e.symm w)) ∧
      ContinuousOn (fun w => -(greenMajorant U e c ρ R M v) (e.symm w))
        (Metric.ball z r₁) := by
  classical
  let p : X := e.symm c
  let c₀ : ℝ := greenAnnulusValue ρ R
  let L : ℝ := Real.log (R / ρ)
  let Φ : X → ℝ := fun x => -(greenMajorant U e c ρ R M v x)
  have hc₀pos : 0 < c₀ := greenAnnulusValue_pos hρ hρR
  have hrc : Metric.closedBall c ρ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hball
  obtain ⟨r₁, hr₁pos, hball_target, himgV, hann, hnotin_coord⟩ :=
    greenMajorant_sphere_geometry hρ hρR hball hcoord hz
  let Uball : Set ℂ := Metric.ball z r₁
  let Wplan : ℂ → ℝ := fun w =>
    max (-M + (2 * Real.pi)⁻¹ * Real.log (‖w - c‖ / ρ))
      (-M + (M * δ / L) * Real.log (‖w - c‖ / ρ))
  have hWsub : TauCeti.SubharmonicOn Wplan Uball :=
    subharmonicOn_planar_max_log hρ (fun w hw => by
      have := (hann w hw).1
      intro h; rw [h, sub_self, norm_zero] at this; linarith)
  have hWle : ∀ w ∈ Uball, Wplan w ≤ Φ (e.symm w) := by
    intro w hw
    have hannw := hann w hw
    have hwT : w ∈ e.target := hball_target hw
    have hxw_src : e.symm w ∈ e.source := e.map_target hwT
    have hxw_ne : e.symm w ≠ p := by
      simpa only [Set.mem_singleton_iff, p] using (himgV ⟨w, hw, rfl⟩).2
    have hwnorm : ‖e (e.symm w) - c‖ = ‖w - c‖ := by rw [e.right_inv hwT]
    by_cases hltw : ‖w - c‖ < ρ
    · have hin : e.symm w ∈ coordBall e c ρ := by
        refine ⟨w, Metric.mem_ball.mpr ?_, rfl⟩
        simpa only [dist_eq_norm] using hltw
      have hval : Φ (e.symm w) = -M + (2 * Real.pi)⁻¹ * Real.log (‖w - c‖ / ρ) := by
        have hφv : greenMajorant U e c ρ R M v (e.symm w) =
            M + greenKernelCoord e c ρ c (e.symm w) := by
          simp only [greenMajorant, hin, ↓reduceIte]
        have hgc : greenKernelCoord e c ρ c (e.symm w) =
            -(2 * Real.pi)⁻¹ * Real.log ‖w - c‖ + (2 * Real.pi)⁻¹ * Real.log ρ := by
          have := greenKernelCoord_center_eq hρ hxw_src hxw_ne
          simpa only [greenPoleModel, hwnorm] using this
        have hdiv : Real.log (‖w - c‖ / ρ) = Real.log ‖w - c‖ - Real.log ρ :=
          Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
            intro h; have := hannw.1; rw [h, sub_self, norm_zero] at this
            linarith [this, hρ]))) hρ.ne'
        simp only [Φ, hφv, hgc]
        rw [hdiv]
        ring
      have hmax : Wplan w = -M + (2 * Real.pi)⁻¹ * Real.log (‖w - c‖ / ρ) := by
        simp only [Wplan]
        refine max_eq_left ?_
        have hlogneg : Real.log (‖w - c‖ / ρ) ≤ 0 :=
          Real.log_nonpos (by positivity) (by rw [div_le_one hρ]; linarith)
        nlinarith [hlogneg, hMratio]
      rw [hmax, hval]
    · have hge : ρ ≤ ‖w - c‖ := le_of_not_gt hltw
      by_cases heq : ‖w - c‖ = ρ
      · have hnotin : e.symm w ∉ coordBall e c ρ :=
          hnotin_coord w hw heq.ge
        have hxwU : e.symm w ∈ U := (himgV ⟨w, hw, rfl⟩).1
        have hφv : greenMajorant U e c ρ R M v (e.symm w) =
            (M / c₀) * v (e.symm w) := by
          simp only [greenMajorant, hnotin, hxwU, ↓reduceIte, c₀]
        have hxw_sphere : e.symm w ∈ e.symm '' Metric.sphere c ρ := by
          refine ⟨w, Metric.mem_sphere.mpr ?_, rfl⟩
          simpa only [dist_eq_norm] using heq
        rw [hvinner hxw_sphere] at hφv
        simp only [c₀] at hφv
        have hc0ne : greenAnnulusValue ρ R ≠ 0 := by simpa only [c₀] using hc₀pos.ne'
        have hmul : (M / greenAnnulusValue ρ R) * greenAnnulusValue ρ R = M := by
          field_simp [hc0ne]
        have hval : Φ (e.symm w) = -M := by
          simp only [Φ, hφv, hmul]
        have hmax : Wplan w = -M := by
          simp only [Wplan]
          have hlog0 : Real.log (‖w - c‖ / ρ) = 0 := by
            rw [heq, div_self hρ.ne', Real.log_one]
          rw [hlog0]
          simp
        rw [hmax, hval]
      · have hgtw : ρ < ‖w - c‖ := lt_of_le_of_ne hge (Ne.symm heq)
        have hwE : e.symm w ∈ coordBall e c R \ e.symm '' Metric.closedBall c ρ := by
          refine ⟨⟨w, ?_, rfl⟩, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm]; exact hannw.2
          · rintro ⟨v, hv, hve⟩
            have hvT : v ∈ e.target := hrc hv
            have hvw : w = v := by
              have := congrArg e hve
              simpa only [e.right_inv hwT, e.right_inv hvT] using this.symm
            have hle : ‖v - c‖ ≤ ρ := by
              simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hv
            rw [← hvw] at hle
            linarith
        have hcmp := hcomp (e.symm w) hwE
        rw [e.right_inv hwT] at hcmp
        have hMnonneg : 0 ≤ M := hMpos.le
        have hbound : M * δ / L * Real.log (‖w - c‖ / ρ) ≤
            M * (1 - v (e.symm w) / c₀) := by
          have := mul_le_mul_of_nonneg_left hcmp hMnonneg
          have hleft : M * (δ * ((Real.log ‖w - c‖ - Real.log ρ) / L)) =
              M * δ / L * Real.log (‖w - c‖ / ρ) := by
            have hdiv : Real.log (‖w - c‖ / ρ) = Real.log ‖w - c‖ - Real.log ρ :=
              Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
                intro h; have := hannw.1; rw [h, sub_self, norm_zero] at this
                linarith [this, hρ]))) hρ.ne'
            rw [hdiv]; ring
          rwa [hleft] at this
        have hmax : Wplan w = -M + (M * δ / L) * Real.log (‖w - c‖ / ρ) := by
          simp only [Wplan]
          refine max_eq_right ?_
          have hlogpos : 0 ≤ Real.log (‖w - c‖ / ρ) :=
            Real.log_nonneg (by rw [one_le_div hρ]; linarith)
          nlinarith [hlogpos, hMratio]
        have hφv : greenMajorant U e c ρ R M v (e.symm w) =
            (M / c₀) * v (e.symm w) := by
          have hnotin : e.symm w ∉ coordBall e c ρ :=
            hnotin_coord w hw (le_of_lt hgtw)
          have hwU : e.symm w ∈ U := (himgV ⟨w, hw, rfl⟩).1
          simp only [greenMajorant, hnotin, hwU, ↓reduceIte, c₀]
        have hval : Φ (e.symm w) = -M + M * (1 - v (e.symm w) / c₀) := by
          simp only [Φ, hφv, c₀]
          field_simp [hc₀pos.ne']
          ring
        rw [hmax, hval]
        linarith [hbound]
  have hWeq_sphere : ∀ w0 ∈ Uball, ‖w0 - c‖ = ρ → Wplan w0 = Φ (e.symm w0) := by
    intro w0 hw0 hw0ρ
    have hnotin : e.symm w0 ∉ coordBall e c ρ :=
      hnotin_coord w0 hw0 hw0ρ.ge
    have hxwU : e.symm w0 ∈ U := (himgV ⟨w0, hw0, rfl⟩).1
    have hφv : greenMajorant U e c ρ R M v (e.symm w0) =
        (M / c₀) * v (e.symm w0) := by
      simp only [greenMajorant, hnotin, hxwU, ↓reduceIte, c₀]
    have hxw_sphere : e.symm w0 ∈ e.symm '' Metric.sphere c ρ := by
      refine ⟨w0, Metric.mem_sphere.mpr ?_, rfl⟩
      simpa only [dist_eq_norm] using hw0ρ
    rw [hvinner hxw_sphere] at hφv
    simp only [c₀] at hφv
    have hc0ne : greenAnnulusValue ρ R ≠ 0 := by simpa only [c₀] using hc₀pos.ne'
    have hmul : (M / greenAnnulusValue ρ R) * greenAnnulusValue ρ R = M := by
      field_simp [hc0ne]
    have hval : Φ (e.symm w0) = -M := by
      simp only [Φ, hφv, hmul]
    have hmax : Wplan w0 = -M := by
      simp only [Wplan]
      have hlog0 : Real.log (‖w0 - c‖ / ρ) = 0 := by
        rw [hw0ρ, div_self hρ.ne', Real.log_one]
      rw [hlog0]
      simp
    rw [hmax, hval]
  have hcont : ContinuousOn (fun w => Φ (e.symm w)) Uball := by
    intro w0 hw0
    have hw0' : w0 ∈ Metric.ball z r₁ := by simpa only [Uball] using hw0
    have hw0T : w0 ∈ e.target := hball_target hw0'
    have hx'V : e.symm w0 ∈ U \ {e.symm c} := himgV ⟨w0, hw0', rfl⟩
    have hcat : ContinuousAt (fun w => Φ (e.symm w)) w0 :=
      ContinuousAt.comp (g := Φ) (f := e.symm)
        (continuousAt_greenMajorant hU hρ hρR hball hcoord hMpos hvcont hvinner hx'V).neg
        (e.symm.continuousAt hw0T)
    exact hcat.continuousWithinAt
  refine ⟨r₁, hr₁pos, Wplan, hball_target, ?_, hann, hWsub, ?_, hWeq_sphere, ?_⟩
  · exact himgV
  · intro w hw
    have hw' : w ∈ Uball := by simpa only [Uball] using hw
    exact hWle w hw'
  · exact hcont

/-- Subharmonicity of the negative majorant at a point of the inner sphere, using the planar
radial comparison function. -/
theorem subharmonicAt_greenMajorant_sphere [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ}
    {ρ R M δ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U) {v : X → ℝ}
    (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c ρ)))
    (hvharm : HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c ρ))
    (hvinner : EqOn v (fun _ => greenAnnulusValue ρ R) (e.symm '' Metric.sphere c ρ))
    (hMpos : 0 < M)
    (hMratio : (2 * Real.pi)⁻¹ ≤ M * δ / Real.log (R / ρ))
    (hcomp : ∀ x ∈ coordBall e c R \ e.symm '' Metric.closedBall c ρ,
      δ * ((Real.log ‖e x - c‖ - Real.log ρ) / Real.log (R / ρ)) ≤
        1 - v x / greenAnnulusValue ρ R)
    {z : ℂ} (hz : z ∈ Metric.sphere c ρ) :
    SubharmonicAt (-(greenMajorant U e c ρ R M v)) (e.symm z) := by
  classical
  let Φ : X → ℝ := fun x => -(greenMajorant U e c ρ R M v x)
  let c₀ : ℝ := greenAnnulusValue ρ R
  have hrc : Metric.closedBall c ρ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hball
  obtain ⟨r₁, hr₁pos, Wplan, hball_target, himgV, hann, hWsub, hWle, hWeq, hcont⟩ :=
    greenMajorant_sphere_data (U := U) hU hρ hρR hball hcoord hvcont hvinner hMpos hMratio
      hcomp hz
  let Uball : Set ℂ := Metric.ball z r₁
  have hcont' : ContinuousOn (fun w => Φ (e.symm w)) Uball := by
    simpa only [Φ, Uball] using hcont
  have hWle' : ∀ w ∈ Uball, Wplan w ≤ Φ (e.symm w) := by
    intro w hw
    exact hWle w (by simpa only [Uball] using hw)
  have hWeq' : ∀ w ∈ Uball, ‖w - c‖ = ρ → Wplan w = Φ (e.symm w) := by
    intro w hw hwρ
    exact hWeq w (by simpa only [Uball] using hw) hwρ
  have hplansub : TauCeti.SubharmonicOn (fun w => Φ (e.symm w)) Uball := by
    refine ⟨hcont', fun w0 hw0 => ?_⟩
    by_cases hwρ : ‖w0 - c‖ = ρ
    · exact TauCeti.SubharmonicOn.frequently_le_setAverage_of_le hWsub Metric.isOpen_ball
        hcont' hWle' hw0 (hWeq' w0 hw0 hwρ).symm
    · by_cases hltw : ‖w0 - c‖ < ρ
      · obtain ⟨εU, hεUpos, hεUsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w0 hw0
        let ε : ℝ := min εU ((ρ - ‖w0 - c‖) / 2)
        have hεpos : 0 < ε := lt_min hεUpos (half_pos (sub_pos.mpr hltw))
        let V : Set ℂ := Metric.ball w0 ε
        have hVsubU : V ⊆ Metric.ball z r₁ := fun w hw => by
          simpa only [Uball] using
            (hεUsub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw)
              (min_le_left _ _))))
        have hVlt : ∀ w ∈ V, ‖w - c‖ < ρ := by
          intro w hw
          have hwz : dist w w0 < ε := Metric.mem_ball.mp hw
          have htri : dist w c ≤ dist w w0 + dist w0 c := dist_triangle w w0 c
          have hε2 : ε ≤ (ρ - ‖w0 - c‖) / 2 := min_le_right _ _
          have hwzn : ‖w - w0‖ < ε := by simpa only [dist_eq_norm] using hwz
          have htrin : ‖w - c‖ ≤ ‖w - w0‖ + ‖w0 - c‖ := by
            simpa only [dist_eq_norm] using htri
          nlinarith
        have hhav : ∀ w ∈ V, w ≠ c := fun w hw => by
          have := (hann w (hVsubU hw)).1
          intro h; rw [h, sub_self, norm_zero] at this; linarith
        let H : ℂ → ℝ := fun w =>
          (-M - (2 * Real.pi)⁻¹ * Real.log ρ) + (2 * Real.pi)⁻¹ * Real.log ‖w - c‖
        have hH : InnerProductSpace.HarmonicOnNhd H V :=
          harmonicOnNhd_planar_log_affine Metric.isOpen_ball hhav _ _
        have heq : ∀ w ∈ V, Φ (e.symm w) = H w := by
          intro w hw
          have hwT : w ∈ e.target := hball_target (hVsubU hw)
          have hxw_src : e.symm w ∈ e.source := e.map_target hwT
          have hxw_ne : e.symm w ≠ e.symm c := (himgV ⟨w, hVsubU hw, rfl⟩).2
          have hwin : e.symm w ∈ coordBall e c ρ := by
            refine ⟨w, Metric.mem_ball.mpr ?_, rfl⟩
            simpa only [dist_eq_norm] using hVlt w hw
          have hf : greenMajorant U e c ρ R M v (e.symm w) =
              M + greenKernelCoord e c ρ c (e.symm w) := by
            simp only [greenMajorant, hwin, ↓reduceIte]
          have hgc : greenKernelCoord e c ρ c (e.symm w) =
              -(2 * Real.pi)⁻¹ * Real.log ‖w - c‖ + (2 * Real.pi)⁻¹ * Real.log ρ := by
            have := greenKernelCoord_center_eq hρ hxw_src hxw_ne
            simpa only [greenPoleModel, e.right_inv hwT] using this
          simp only [Φ, H, hf, hgc]
          ring
        exact frequently_le_setAverage_of_eventuallyEq_harmonic Metric.isOpen_ball
          (Metric.mem_ball_self hεpos) hH
          (Filter.eventually_of_mem (Metric.ball_mem_nhds w0 hεpos) fun w hw => heq w hw)
      · have hgtw : ρ < ‖w0 - c‖ := lt_of_le_of_ne (le_of_not_gt hltw) (Ne.symm hwρ)
        obtain ⟨εU, hεUpos, hεUsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w0 hw0
        have houtopen : IsOpen {w : ℂ | ρ < ‖w - c‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        obtain ⟨ε2, hε2pos, hε2sub⟩ := Metric.isOpen_iff.mp houtopen w0 hgtw
        let ε : ℝ := min εU ε2
        have hεpos : 0 < ε := lt_min hεUpos hε2pos
        let V : Set ℂ := Metric.ball w0 ε
        have hVsubU : V ⊆ Metric.ball z r₁ := fun w hw => by
          simpa only [Uball] using
            (hεUsub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw)
              (min_le_left _ _))))
        have hVgt : ∀ w ∈ V, ρ < ‖w - c‖ := fun w hw =>
          hε2sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw)
            (min_le_right _ _)))
        have hVA : e.symm '' V ⊆ U \ e.symm '' Metric.closedBall c ρ := by
          rintro _ ⟨w, hw, rfl⟩
          have hwT : w ∈ e.target := hball_target (hVsubU hw)
          refine ⟨(himgV ⟨w, hVsubU hw, rfl⟩).1, ?_⟩
          rintro ⟨v, hv, hve⟩
          have hvT : v ∈ e.target := hrc hv
          have hvw : w = v := by
            have := congrArg e hve
            simpa only [e.right_inv hwT, e.right_inv hvT] using this.symm
          have hle : ‖v - c‖ ≤ ρ := by
            simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hv
          rw [← hvw] at hle
          linarith [hVgt w hw]
        have hvA : HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c ρ) := hvharm
        have hvplan : InnerProductSpace.HarmonicOnNhd (fun w => v (e.symm w)) V := by
          intro w hw
          have hwT : w ∈ e.target := hball_target (hVsubU hw)
          have hmemA : e.symm w ∈ U \ e.symm '' Metric.closedBall c ρ :=
            hVA ⟨w, hw, rfl⟩
          exact (harmonicAt_symm_iff_of_mem_maximalAtlas he hwT).1
            ((harmonicOnNhd_def v _).1 hvA (e.symm w) hmemA)
        let H : ℂ → ℝ := fun w => -(M / c₀) * v (e.symm w)
        have hH : InnerProductSpace.HarmonicOnNhd H V := by
          have h := hvplan.const_smul (c := -(M / c₀))
          refine harmonicOnNhd_congr_planar Metric.isOpen_ball ?_ h
          intro w _
          simp only [H, Pi.smul_apply, smul_eq_mul, mul_comm]
        have heq : ∀ w ∈ V, Φ (e.symm w) = H w := by
          intro w hw
          have hwT : w ∈ e.target := hball_target (hVsubU hw)
          have hwU : e.symm w ∈ U := (himgV ⟨w, hVsubU hw, rfl⟩).1
          have hnotin : e.symm w ∉ coordBall e c ρ := by
            intro h
            rcases h with ⟨v, hv, hve⟩
            have hvT : v ∈ e.target := hrc (Metric.ball_subset_closedBall hv)
            have hvw : w = v := by
              have := congrArg e hve
              simpa only [e.right_inv hwT, e.right_inv hvT] using this.symm
            have hlt : ‖v - c‖ < ρ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hv
            rw [← hvw] at hlt
            linarith [hVgt w hw]
          have hf : greenMajorant U e c ρ R M v (e.symm w) = (M / c₀) * v (e.symm w) := by
            simp only [greenMajorant, hnotin, hwU, ↓reduceIte, c₀]
          simp only [Φ, H]
          rw [hf, neg_mul]
        exact frequently_le_setAverage_of_eventuallyEq_harmonic Metric.isOpen_ball
          (Metric.mem_ball_self hεpos) hH
          (Filter.eventually_of_mem (Metric.ball_mem_nhds w0 hεpos) fun w hw => heq w hw)
  have hzT : z ∈ e.target :=
    hball (Metric.closedBall_subset_closedBall hρR.le (Metric.sphere_subset_closedBall hz))
  have hx_src : e.symm z ∈ e.source := e.map_target hzT
  have hball_target' : Metric.ball (e (e.symm z)) r₁ ⊆ e.target := by
    simpa only [e.right_inv hzT] using hball_target
  have hplansub' : TauCeti.SubharmonicOn (Φ ∘ e.symm)
      (Metric.ball (e (e.symm z)) r₁) := by
    simpa only [Function.comp_def, e.right_inv hzT, Uball, Φ] using hplansub
  have hsub : SubharmonicAt Φ (e.symm z) :=
    (subharmonicAt_iff_of_mem_maximalAtlas he hx_src).2
      ⟨r₁, hr₁pos, hball_target', hplansub'⟩
  have hsub' : SubharmonicAt (fun x => -greenMajorant U e c ρ R M v x) (e.symm z) := by
    simpa only [Φ] using hsub
  exact hsub'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

end TauCeti.RiemannSurface
