/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitParabolic
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitHurwitz
public import TauCeti.Analysis.Complex.Conformal.UnivalentDistortion
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import TauCeti.Analysis.Normed.Group.LocallyBounded
public import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping

/-!
# The parabolic limit (C2)

When the conformal radii `tailDerivative n` tend to `0`, the derivative-normalized cut-off Green
factors `(tailDerivative n)⁻¹ • stageFunction n` form a normal family. This file proves local
boundedness of that family from the coarse distortion bound `TauCeti.UnivalentDistortionBound`,
applies Arzelà--Ascoli, and shows that the resulting subsequential limit has all the properties
required by `ParabolicLimit`: holomorphy, a zero at the base point, nonzero derivative there,
injectivity, and simply connected image.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X] (E : BorderedDiscExhaustion X)

/-- The derivative-normalized cut-off Green factors whose limit is the parabolic coordinate. -/
noncomputable def scaledStageFunction (n : ℕ) : X → ℂ :=
  (E.tailDerivative n)⁻¹ • E.stageFunction n

theorem scaledStageFunction_continuous (n : ℕ) : Continuous (E.scaledStageFunction n) :=
  (E.stageFunction_continuous n).const_smul (E.tailDerivative n)⁻¹

/-- The `m`-th cut-off Green factor pulled back to the unit disc along the C1 embedding of a stage
containing stage `N`. -/
private lemma norm_deriv_stageFunctionPullback {N : ℕ}
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    (hFp : F ⟨(E.stageData N).p, (E.stageData N).p_mem⟩ = unitDiscZero) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, N ≤ m →
      ‖deriv (stageFunctionPullback E m N F) 0‖ = E.tailDerivative m * C := by
  classical
  let p : ↥(E.stageData N).U := ⟨(E.stageData N).p, (E.stageData N).p_mem⟩
  let w0 : ↥unitDiscOpens := unitDiscZero
  let G : ↥unitDiscOpens → X := fun w => ((F.symm w : ↥(E.stageData N).U) : X)
  have hGmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := by
    have hsub : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (fun y : ↥(E.stageData N).U => (y : X)) :=
      (contMDiff_subtypeVal (n := 1)
        (U := ⟨(E.stageData N).U, (E.stageData N).isOpen⟩)).mdifferentiable
        (by simp)
    have hsymm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F.symm : ↥unitDiscOpens → ↥(E.stageData N).U) :=
      (Diffeomorph.mdifferentiable (Diffeomorph.symm F) (by simp))
    exact hsub.comp hsymm
  let ψ : ℂ → ℂ := fun z =>
    if hz : z ∈ (unitDiscOpens : Set ℂ) then E.chart (G ⟨z, hz⟩) else 0
  have hG0 : G w0 = E.basepoint := by
    have h0 : F.symm w0 = p := by
      change (F.toEquiv.symm) unitDiscZero = p
      rw [← hFp]
      exact (F.toEquiv).symm_apply_apply p
    simp [G, h0, p, E.stageData_p N]
  have hchart_symm : ∀ (z : ℂ) (hz : z ∈ (unitDiscOpens : Set ℂ)),
      (chartAt ℂ w0).symm z = ⟨z, hz⟩ := by
    intro z hz
    have hleft : (chartAt ℂ w0) ⟨z, hz⟩ = z := by
      change (chartAt ℂ (⟨0, by simp [unitDiscOpens]⟩ : ↥unitDiscOpens)) ⟨z, hz⟩ = z
      rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
      simp [OpenPartialHomeomorph.subtypeRestr_coe]
    calc
      (chartAt ℂ w0).symm z
          = (chartAt ℂ w0).symm ((chartAt ℂ w0) ⟨z, hz⟩) := by rw [hleft]
      _ = ⟨z, hz⟩ := (chartAt ℂ w0).left_inv (mem_chart_source ℂ (⟨z, hz⟩ : ↥unitDiscOpens))
  have hchart0 : chartAt ℂ w0 w0 = 0 := by
    change (chartAt ℂ (⟨0, by simp [unitDiscOpens]⟩ : ↥unitDiscOpens))
      ⟨0, by simp [unitDiscOpens]⟩ = 0
    rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
    simp [OpenPartialHomeomorph.subtypeRestr_coe]
  have han := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm (f := G) (x := w0)
    (Filter.Eventually.of_forall fun y => hGmd y)
  rw [hG0, hchart0] at han
  have heq : (fun z => chartAt ℂ E.basepoint (G ((chartAt ℂ w0).symm z))) =ᶠ[𝓝 (0 : ℂ)] ψ := by
    have hmem : (unitDiscOpens : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
      rw [unitDiscOpens]
      exact Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
    filter_upwards [hmem] with z hz
    have hchart : (chartAt ℂ w0).symm z = ⟨z, hz⟩ := hchart_symm z hz
    change chartAt ℂ E.basepoint (G ((chartAt ℂ w0).symm z)) = ψ z
    rw [hchart, show chartAt ℂ E.basepoint = E.chart from rfl]
    simp only [ψ, hz, ↓reduceDIte]
  have hψ_diff : DifferentiableAt ℂ ψ 0 := (han.congr heq).differentiableAt
  let G' : ℂ → X := fun z => G ((chartAt ℂ w0).symm z)
  have hG'cont : ContinuousAt G' 0 := by
    have hchartcont : ContinuousAt (chartAt ℂ w0).symm 0 := by
      apply OpenPartialHomeomorph.continuousAt_symm
      rw [← hchart0]
      exact (chartAt ℂ w0).map_source (mem_chart_source ℂ w0)
    have hFcont : ContinuousAt
        (fun z : ℂ => F.symm ((chartAt ℂ w0).symm z)) 0 :=
      (Diffeomorph.toHomeomorph (Diffeomorph.symm F)).continuous.continuousAt.comp hchartcont
    exact continuous_subtypeVal.continuousAt.comp hFcont
  have hG'0 : G' 0 = E.basepoint := by
    have hsymm0 : (chartAt ℂ w0).symm 0 = w0 := by
      have := (chartAt ℂ w0).left_inv (mem_chart_source ℂ w0)
      rwa [hchart0] at this
    dsimp only [G']
    rw [hsymm0]
    exact hG0
  refine ⟨‖deriv ψ 0‖, norm_nonneg _, fun m hm => ?_⟩
  let d := E.stageData (m + 1)
  have hp : d.p = E.basepoint := E.stageData_p (m + 1)
  have hdU : ∀ w : ↥unitDiscOpens, G w ∈ d.U := by
    intro w
    rw [show d.U = E.U (m + 1) from E.stageData_U (m + 1)]
    have hN : G w ∈ E.U N := by
      rw [← E.stageData_U N]
      exact (F.symm w).property
    exact E.monotone (by omega) hN
  have hpole_apply : ∀ x : X, (hx : x ∈ d.U) → d.poleChart ⟨x, hx⟩ = E.chart x := by
    intro x hx
    exact poleChart_apply_of_chart (d := d) hp (e := E.chart) rfl hx
  have hpole_p : d.poleChart ⟨d.p, d.p_mem⟩ = E.chart E.basepoint := by
    have := poleChart_pole_eq_of_chart (d := d) hp (e := E.chart) rfl
    simpa [hp] using this
  let Nchart : ℂ → ℂ := fun z => d.normalizedFactor (d.poleChart.symm z)
  have htd : E.tailDerivative m = ‖d.poleDerivative‖ := by
    simpa [d] using E.tailDerivative_eq m
  have hN_analytic : AnalyticAt ℂ Nchart (d.poleChart ⟨d.p, d.p_mem⟩) := by
    have hmd : ∀ᶠ y in 𝓝 (⟨d.p, d.p_mem⟩ : ↥d.U),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) d.normalizedFactor y :=
      Filter.Eventually.of_forall d.normalizedFactor_mdifferentiable
    have h := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm (f := d.normalizedFactor)
      (x := (⟨d.p, d.p_mem⟩ : ↥d.U)) hmd
    simpa only [Nchart, d.normalizedFactor_p, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, id] using h
  have hN_diff : DifferentiableAt ℂ Nchart (d.poleChart ⟨d.p, d.p_mem⟩) :=
    hN_analytic.differentiableAt
  have hN_deriv : deriv Nchart (d.poleChart ⟨d.p, d.p_mem⟩) = (E.tailDerivative m : ℂ) := by
    have h := d.normalizedFactor_chart_deriv
    rw [show (‖d.poleDerivative‖ : ℂ) = (E.tailDerivative m : ℂ) from by rw [htd]] at h
    exact h
  let S : Set X := Subtype.val '' d.poleChart.source
  have hS_open : IsOpen S :=
    d.isOpen.isOpenMap_subtypeVal d.poleChart.source d.poleChart.open_source
  have hmemS : (⟨d.p, d.p_mem⟩ : ↥d.U) ∈ d.poleChart.source := mem_chart_source ℂ _
  have hG'0S : G' 0 ∈ S := by
    refine ⟨⟨d.p, d.p_mem⟩, hmemS, ?_⟩
    exact hp.trans hG'0.symm
  have hG'pre : G' ⁻¹' S ∈ 𝓝 (0 : ℂ) := hG'cont.preimage_mem_nhds (hS_open.mem_nhds hG'0S)
  have hψ_fun : stageFunctionPullback E m N F =ᶠ[𝓝 (0 : ℂ)] fun w => Nchart (ψ w) := by
    have hmem : (unitDiscOpens : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
      rw [unitDiscOpens]
      exact Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
    filter_upwards [hmem, hG'pre] with w hw hwS
    have hG'w : G' w = G ⟨w, hw⟩ := by
      dsimp only [G']
      rw [hchart_symm w hw]
    have hG'w_mem : G' w ∈ d.U := by
      rw [hG'w]
      exact hdU ⟨w, hw⟩
    have hsrcmem : (⟨G' w, hG'w_mem⟩ : ↥d.U) ∈ d.poleChart.source := by
      obtain ⟨y, hy, hyval⟩ := hwS
      have hy_eq : y = ⟨G' w, hG'w_mem⟩ := Subtype.ext hyval
      rwa [hy_eq] at hy
    have hFw_mem : G ⟨w, hw⟩ ∈ closure (E.U m) := by
      have hN : G ⟨w, hw⟩ ∈ E.U N := by
        rw [← E.stageData_U N]
        exact (F.symm ⟨w, hw⟩).property
      exact subset_closure (E.monotone hm hN)
    have hsp : stageFunctionPullback E m N F w = E.stageFunction m (G ⟨w, hw⟩) := by
      rw [stageFunctionPullback_apply E F hw]
    rw [hsp, E.stageFunction_eq_normalizedFactor hFw_mem]
    congr 1
    apply Subtype.ext
    have hψw : ψ w = d.poleChart ⟨G ⟨w, hw⟩, hdU ⟨w, hw⟩⟩ := by
      simp only [ψ, hw, ↓reduceDIte]
      exact (hpole_apply (G ⟨w, hw⟩) (hdU ⟨w, hw⟩)).symm
    rw [hψw]
    have hsrc : (⟨G ⟨w, hw⟩, hdU ⟨w, hw⟩⟩ : ↥d.U) ∈ d.poleChart.source := by
      have hmem_eq : (⟨G' w, hG'w_mem⟩ : ↥d.U) =
          ⟨G ⟨w, hw⟩, hdU ⟨w, hw⟩⟩ := by
        apply Subtype.ext
        exact hG'w
      rwa [hmem_eq] at hsrcmem
    exact congrArg Subtype.val (d.poleChart.left_inv hsrc).symm
  have hderiv_eq : deriv (stageFunctionPullback E m N F) 0 =
      deriv (fun w => Nchart (ψ w)) 0 := hψ_fun.deriv_eq
  have hψ0 : ψ 0 = d.poleChart ⟨d.p, d.p_mem⟩ := by
    have h0mem : (0 : ℂ) ∈ (unitDiscOpens : Set ℂ) := by simp [unitDiscOpens]
    have hval : ψ 0 = E.chart (G ⟨0, h0mem⟩) := by
      simp only [ψ, h0mem, ↓reduceDIte]
    have hG0w : G ⟨0, h0mem⟩ = E.basepoint := by
      have h0 : F.symm ⟨0, h0mem⟩ = p := by
        have : (⟨0, h0mem⟩ : ↥unitDiscOpens) = w0 := Subtype.ext rfl
        rw [this]
        change (F.toEquiv.symm) unitDiscZero = p
        rw [← hFp]
        exact (F.toEquiv).symm_apply_apply p
      simp [G, h0, p, E.stageData_p N]
    rw [hval, hG0w, hpole_p]
  have hN_has : HasDerivAt Nchart (E.tailDerivative m : ℂ) (ψ 0) := by
    have hbase : HasDerivAt Nchart (deriv Nchart (d.poleChart ⟨d.p, d.p_mem⟩))
        (d.poleChart ⟨d.p, d.p_mem⟩) := hN_diff.hasDerivAt
    rw [hψ0]
    exact hbase.congr_deriv hN_deriv
  have hchain : deriv (fun w => Nchart (ψ w)) 0 =
      (E.tailDerivative m : ℂ) * deriv ψ 0 := by
    have hψ_at : HasDerivAt ψ (deriv ψ 0) 0 := hψ_diff.hasDerivAt
    have hcomp := HasDerivAt.comp (h := ψ) 0 hN_has hψ_at
    simpa [Function.comp_def] using hcomp.deriv
  have hnorm_pole : ‖(E.tailDerivative m : ℂ)‖ = E.tailDerivative m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (E.tailDerivative_pos m).le]
  rw [hderiv_eq, hchain, norm_mul, hnorm_pole]

/-- The pullback of a cut-off Green factor vanishes at `0` when the embedding sends the pole to
`0`. -/
private lemma stageFunctionPullback_zero {m N : ℕ}
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    (hFp : F ⟨(E.stageData N).p, (E.stageData N).p_mem⟩ = unitDiscZero) :
    stageFunctionPullback E m N F 0 = 0 := by
  have h0 : (0 : ℂ) ∈ (unitDiscOpens : Set ℂ) := by simp [unitDiscOpens]
  rw [stageFunctionPullback_apply E F h0]
  have hsymm : F.symm ⟨0, h0⟩ = ⟨(E.stageData N).p, (E.stageData N).p_mem⟩ := by
    have hw : (⟨0, h0⟩ : ↥unitDiscOpens) = unitDiscZero := Subtype.ext rfl
    rw [hw, ← hFp]
    exact (F.toEquiv).symm_apply_apply _
  rw [hsymm]
  have hp : (E.stageData N).p = E.basepoint := E.stageData_p N
  change E.stageFunction m (E.stageData N).p = 0
  rw [hp]
  exact E.stageFunction_basepoint m

/-- Uniform bounds for the derivative-normalized pullbacks on a compact subdisc of the unit disc. -/
private lemma norm_scaled_stageFunctionPullback_le (N0 : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m, N0 + 1 ≤ m → ∀ w ∈ (Metric.closedBall (0 : ℂ) ρ : Set ℂ),
        ‖(E.tailDerivative m)⁻¹ •
          stageFunctionPullback E m (N0 + 1) (stageEmbedding E N0) w‖ ≤ C := by
  classical
  let F := stageEmbedding E N0
  have hFp : F ⟨(E.stageData (N0 + 1)).p, (E.stageData (N0 + 1)).p_mem⟩ =
      unitDiscZero :=
    stageEmbedding_p E N0
  obtain ⟨C0, hC0, hdist⟩ := TauCeti.univalentDistortionBound ρ hρ0 hρ1
  obtain ⟨B, hB, hderiv⟩ := E.norm_deriv_stageFunctionPullback (N := N0 + 1) F hFp
  refine ⟨C0 * (B + 1), by positivity, fun m hm w hw => ?_⟩
  let c : ℂ := (((E.tailDerivative m)⁻¹ : ℝ) : ℂ)
  let G : ℂ → ℂ := c • stageFunctionPullback E m (N0 + 1) F
  have h0unit : (0 : ℂ) ∈ (unitDiscOpens : Set ℂ) := by simp [unitDiscOpens]
  have hpull_diff : DifferentiableOn ℂ (stageFunctionPullback E m (N0 + 1) F)
      (Metric.ball (0 : ℂ) 1) := by
    simpa [unitDiscOpens] using
      (differentiableOn_stageFunctionPullback E hm F)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := by
    have h := hpull_diff.const_smul c
    exact h
  have hG_inj : Set.InjOn G (Metric.ball (0 : ℂ) 1) := by
    have hpull_inj : Set.InjOn (stageFunctionPullback E m (N0 + 1) F)
        (unitDiscOpens : Set ℂ) := stageFunctionPullback_injOn E hm F
    have hc_ne : c ≠ 0 := by
      have hpos : 0 < (E.tailDerivative m)⁻¹ := inv_pos.mpr (E.tailDerivative_pos m)
      dsimp only [c]
      exact_mod_cast hpos.ne'
    intro w1 hw1 w2 hw2 hEq
    dsimp only [G] at hEq
    simp only [Pi.smul_apply, smul_eq_mul] at hEq
    have hEq' : stageFunctionPullback E m (N0 + 1) F w1 =
        stageFunctionPullback E m (N0 + 1) F w2 := mul_left_cancel₀ hc_ne hEq
    exact hpull_inj (by simpa [unitDiscOpens] using hw1)
      (by simpa [unitDiscOpens] using hw2) hEq'
  have hG_zero : G 0 = 0 := by
    simp [G, stageFunctionPullback_zero E F hFp]
  have hboundG := hdist G hG_diff hG_inj hG_zero
  have hwG : ‖G w‖ ≤ C0 * ‖deriv G 0‖ := hboundG w hw
  have hderivG : deriv G 0 = c * deriv (stageFunctionPullback E m (N0 + 1) F) 0 := by
    have hpull_at : DifferentiableAt ℂ (stageFunctionPullback E m (N0 + 1) F) 0 :=
      differentiableAt_stageFunction_comp_diffeomorph E hm F h0unit
    have h := (hpull_at.hasDerivAt.const_smul c).deriv
    simpa only [G, smul_eq_mul] using h
  have hnorm_c : ‖c‖ = (E.tailDerivative m)⁻¹ := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (E.tailDerivative_pos m))]
  have hderiv_norm : ‖deriv G 0‖ = B := by
    rw [hderivG, norm_mul, hnorm_c, hderiv m hm]
    have hD : E.tailDerivative m ≠ 0 := (E.tailDerivative_pos m).ne'
    field_simp [hD]
  rw [hderiv_norm] at hwG
  have hsame : ‖(E.tailDerivative m)⁻¹ •
      stageFunctionPullback E m (N0 + 1) F w‖ = ‖G w‖ := by
    have hG_eq : G w = (E.tailDerivative m)⁻¹ •
        stageFunctionPullback E m (N0 + 1) F w := by
      dsimp only [G, c]
      rw [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [hG_eq]
  rw [hsame]
  exact hwG.trans (by nlinarith [hC0, hB])

/-- A local uniform bound for the derivative-normalized cut-off Green factors on the surface. -/
private lemma scaledStageFunction_local_bound (x : X) :
    ∃ N0 : ℕ, x ∈ E.U (N0 + 1) ∧
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ E.U (N0 + 1) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ n, N0 + 1 ≤ n → ∀ y ∈ V, ‖E.scaledStageFunction n y‖ ≤ C := by
  classical
  obtain ⟨N, hxN⟩ := E.covering x
  let N0 := N
  let xU : ↥(E.stageData (N0 + 1)).U :=
    ⟨x, by rw [E.stageData_U]; exact E.monotone (Nat.le_succ N0) hxN⟩
  let F := stageEmbedding E N0
  let wx : ↥unitDiscOpens := F xU
  have hwx_lt : ‖(wx : ℂ)‖ < 1 := by
    have hmem : ((wx : ℂ)) ∈ (unitDiscOpens : Set ℂ) := wx.property
    simpa [unitDiscOpens, Metric.mem_ball, dist_zero_right] using hmem
  let ρ : ℝ := (‖(wx : ℂ)‖ + 1) / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith [norm_nonneg (wx : ℂ)]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith [hwx_lt]
  obtain ⟨C, hC, hbound⟩ := E.norm_scaled_stageFunctionPullback_le N0 hρ0 hρ1
  let Uset : Set ↥(E.stageData (N0 + 1)).U :=
    {u | ((F u : ↥unitDiscOpens) : ℂ) ∈ Metric.ball (0 : ℂ) ρ}
  have hUset_open : IsOpen Uset := by
    have hcont : Continuous
        (fun u : ↥(E.stageData (N0 + 1)).U => ((F u : ↥unitDiscOpens) : ℂ)) :=
      continuous_subtypeVal.comp (Diffeomorph.toHomeomorph F).continuous
    exact Metric.isOpen_ball.preimage hcont
  let V : Set X := Subtype.val '' Uset
  have hV_open : IsOpen V :=
    (E.stageData (N0 + 1)).isOpen.isOpenMap_subtypeVal Uset hUset_open
  have hV_sub : V ⊆ E.U (N0 + 1) := by
    rintro _ ⟨u, _, rfl⟩
    rw [← E.stageData_U (N0 + 1)]
    exact u.property
  have hwx_ball : ((wx : ℂ)) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [ρ]
    linarith [norm_nonneg (wx : ℂ), hwx_lt]
  have hxUset : xU ∈ Uset := by
    change ((F xU : ↥unitDiscOpens) : ℂ) ∈ Metric.ball (0 : ℂ) ρ
    simpa [wx] using hwx_ball
  have hxV : x ∈ V := ⟨xU, hxUset, rfl⟩
  refine ⟨N0, E.monotone (Nat.le_succ N0) hxN, V, hV_open, hxV, hV_sub, C, hC,
    fun n hn y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hy
  have hu_ball : ((F u : ↥unitDiscOpens) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ :=
    Metric.ball_subset_closedBall hu
  have hpull : stageFunctionPullback E n (N0 + 1) F ((F u : ↥unitDiscOpens) : ℂ) =
      E.stageFunction n u.val := by
    rw [stageFunctionPullback_apply E F (F u).property]
    have hsys : F.symm ⟨((F u : ↥unitDiscOpens) : ℂ), (F u).property⟩ = u := by
      have hFu : (⟨((F u : ↥unitDiscOpens) : ℂ), (F u).property⟩ : ↥unitDiscOpens) = F u :=
        Subtype.ext rfl
      rw [hFu]
      exact (F.toEquiv).symm_apply_apply u
    rw [hsys]
  have hscaled_eq : E.scaledStageFunction n u.val =
      (E.tailDerivative n)⁻¹ •
        stageFunctionPullback E n (N0 + 1) F ((F u : ↥unitDiscOpens) : ℂ) := by
    change ((E.tailDerivative n)⁻¹ • E.stageFunction n) u.val = _
    rw [Pi.smul_apply, hpull]
  rw [hscaled_eq]
  exact hbound n hn ((F u : ↥unitDiscOpens) : ℂ) hu_ball

/-- Equicontinuity of the derivative-normalized cut-off Green factors at a point. -/
private lemma equicontinuousAt_scaledStageFunction_tail (x : X) {N0 : ℕ}
    (V : Set X) (hV_open : IsOpen V) (hxV : x ∈ V)
    (hV_sub : V ⊆ E.U (N0 + 1)) (C : ℝ)
    (hbound : ∀ n, N0 + 1 ≤ n → ∀ y ∈ V, ‖E.scaledStageFunction n y‖ ≤ C) :
    EquicontinuousAt (fun k => E.scaledStageFunction (k + (N0 + 1))) x := by
  classical
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ x
  let c : ℂ := e x
  obtain ⟨R, hR, hball, hcoord⟩ :=
    exists_closedBall_subset_of_mem_open (e := e) (p := x)
      (mem_chart_source ℂ x) hV_open hxV
  let Ω : Set ℂ := Metric.ball c R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_sub_closed : Ω ⊆ Metric.closedBall c R := Metric.ball_subset_closedBall
  have hΩ_target : Ω ⊆ e.target := hΩ_sub_closed.trans hball
  have hΩ_mapV : ∀ z ∈ Ω, e.symm z ∈ V := fun z hz =>
    hcoord ⟨z, hΩ_sub_closed hz, rfl⟩
  have hΩ_mapU : ∀ z ∈ Ω, e.symm z ∈ E.U (N0 + 1) := fun z hz =>
    hV_sub (hΩ_mapV z hz)
  let F : ℕ → ℂ → ℂ := fun k z => E.scaledStageFunction (k + (N0 + 1)) (e.symm z)
  have hF_diff : ∀ k, DifferentiableOn ℂ (F k) Ω := by
    intro k
    have hstage : DifferentiableOn ℂ
        (fun z => E.stageFunction (k + (N0 + 1)) (e.symm z)) Ω :=
      E.differentiableOn_stageFunction_chart e (chart_mem_maximalAtlas x) hΩ_target
        fun z hz => E.monotone (by omega : N0 + 1 ≤ k + (N0 + 1)) (hΩ_mapU z hz)
    have hfun : (fun z => E.scaledStageFunction (k + (N0 + 1)) (e.symm z)) =
        fun z => (((E.tailDerivative (k + (N0 + 1)))⁻¹ : ℝ) : ℂ) *
          E.stageFunction (k + (N0 + 1)) (e.symm z) := by
      funext z
      change (((E.tailDerivative (k + (N0 + 1)))⁻¹ • E.stageFunction (k + (N0 + 1)))
        (e.symm z)) = _
      rw [Pi.smul_apply, Complex.real_smul]
    dsimp only [F]
    rw [hfun]
    exact hstage.const_mul (((E.tailDerivative (k + (N0 + 1)))⁻¹ : ℝ) : ℂ)
  have hF_bound : IsLocallyBoundedOn F Ω :=
    isLocallyBoundedOn_of_forall_norm_le (C := C) fun k z hz =>
      hbound (k + (N0 + 1)) (by omega) (e.symm z) (hΩ_mapV z hz)
  have hF_equi : EquicontinuousOn F Ω :=
    hF_bound.equicontinuousOn Metric.isOpen_ball hF_diff
  have hS : EquicontinuousOn (fun k => E.scaledStageFunction (k + (N0 + 1)))
      (e.source ∩ e ⁻¹' Ω) := by
    refine OpenPartialHomeomorph.equicontinuousOn_source_inter_preimage (q := e) (W := Ω) ?_
    simpa [F, Function.comp_def] using hF_equi
  have hxS : x ∈ e.source ∩ e ⁻¹' Ω := by
    refine ⟨mem_chart_source ℂ x, ?_⟩
    simp only [mem_preimage, Ω, c, mem_ball_self hR]
  have hS_nhds : e.source ∩ e ⁻¹' Ω ∈ 𝓝 x := by
    have hsrc_nhds : e.source ∈ 𝓝 x := e.open_source.mem_nhds (mem_chart_source ℂ x)
    have hpre : e ⁻¹' Ω ∈ 𝓝 x := by
      have hcont : ContinuousAt (e : X → ℂ) x :=
        e.continuousOn.continuousAt hsrc_nhds
      exact hcont.preimage_mem_nhds (hΩ_open.mem_nhds (Metric.mem_ball_self hR))
    exact Filter.inter_mem hsrc_nhds hpre
  exact (hS x hxS).equicontinuousAt hS_nhds

/-- Equicontinuity of the derivative-normalized cut-off Green factors. -/
theorem equicontinuous_scaledStageFunction : Equicontinuous E.scaledStageFunction := by
  intro x
  obtain ⟨N0, _, V, hV_open, hxV, hV_sub, C, _, hbound⟩ :=
    E.scaledStageFunction_local_bound x
  have htail := E.equicontinuousAt_scaledStageFunction_tail x V hV_open hxV hV_sub C hbound
  exact TauCeti.equicontinuousAt_of_equicontinuousAt_add (N0 + 1) htail
    (fun n _ => (E.scaledStageFunction_continuous n).continuousAt)

/-- Pointwise compact bounds for the derivative-normalized cut-off Green factors. -/
private lemma scaledStageFunction_pointwise_compact (x : X) :
    ∃ Q : Set ℂ, IsCompact Q ∧ ∀ n, E.scaledStageFunction n x ∈ Q := by
  obtain ⟨N0, _, V, _, hxV, _, C, hC, hbound⟩ :=
    E.scaledStageFunction_local_bound x
  let R : ℝ := C + ∑ n ∈ Finset.range (N0 + 1), ‖E.scaledStageFunction n x‖
  refine ⟨Metric.closedBall (0 : ℂ) R, isCompact_closedBall _ _, fun n => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases lt_or_ge n (N0 + 1) with hn | hn
  · have hle : ‖E.scaledStageFunction n x‖ ≤
        ∑ k ∈ Finset.range (N0 + 1), ‖E.scaledStageFunction k x‖ :=
      Finset.single_le_sum (f := fun k => ‖E.scaledStageFunction k x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)
    dsimp only [R]
    linarith [hle, hC]
  · have hb := hbound n hn x hxV
    dsimp only [R]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (N0 + 1),
        ‖E.scaledStageFunction k x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith

/-- Arzelà--Ascoli yields a locally uniformly convergent subsequence of the derivative-normalized
cut-off Green factors. -/
theorem exists_scaledStageFunction_subseq :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : X → ℂ, ContinuousOn h Set.univ ∧
      TendstoLocallyUniformlyOn (fun n => E.scaledStageFunction (φ n)) h atTop Set.univ := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have heq : EquicontinuousOn E.scaledStageFunction Set.univ :=
    fun x _ => (E.equicontinuous_scaledStageFunction x).equicontinuousWithinAt Set.univ
  have hbd : ∀ x ∈ (Set.univ : Set X),
      ∃ Q : Set ℂ, IsCompact Q ∧ ∀ n, E.scaledStageFunction n x ∈ Q :=
    fun x _ => E.scaledStageFunction_pointwise_compact x
  exact TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    isOpen_univ heq hbd

/-- Arzelà--Ascoli applied to any strictly increasing reindexing of the derivative-normalized
cut-off Green factors. -/
private lemma exists_scaledStageFunction_subseq_of_strictMono {ψ : ℕ → ℕ} :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ h : X → ℂ, ContinuousOn h Set.univ ∧
      TendstoLocallyUniformlyOn (fun n => E.scaledStageFunction (ψ (χ n))) h atTop Set.univ := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have heq0 : EquicontinuousOn E.scaledStageFunction Set.univ :=
    fun x _ => (E.equicontinuous_scaledStageFunction x).equicontinuousWithinAt Set.univ
  have heq : EquicontinuousOn (fun n => E.scaledStageFunction (ψ n)) Set.univ :=
    heq0.comp ψ
  have hbd : ∀ x ∈ (Set.univ : Set X),
      ∃ Q : Set ℂ, IsCompact Q ∧ ∀ n, E.scaledStageFunction (ψ n) x ∈ Q :=
    fun x _ => by
      obtain ⟨Q, hQc, hQ⟩ := E.scaledStageFunction_pointwise_compact x
      exact ⟨Q, hQc, fun n => hQ (ψ n)⟩
  exact TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    isOpen_univ heq hbd

/-- A locally uniform limit of the derivative-normalized cut-off Green factors is holomorphic. -/
private lemma mdifferentiable_of_scaledStageFunction_limit {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {g : X → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => E.scaledStageFunction (φ n)) g atTop Set.univ)
    (hcont : ContinuousOn g Set.univ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
  intro x
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ x
  let c : ℂ := e x
  obtain ⟨N, hxN⟩ := E.covering x
  obtain ⟨R, hR, hball, hcoord⟩ :=
    exists_closedBall_subset_of_mem_open (e := e) (p := x)
      (mem_chart_source ℂ x) (E.isBordered N).isOpen hxN
  let Ω : Set ℂ := Metric.ball c R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_target : Ω ⊆ e.target := Metric.ball_subset_closedBall.trans hball
  have hΩ_map : ∀ z ∈ Ω, e.symm z ∈ E.U N := fun z hz =>
    hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hcomp : TendstoLocallyUniformlyOn
      (fun n => fun z => E.scaledStageFunction (φ n) (e.symm z)) (g ∘ e.symm) atTop Ω :=
    hconv.comp e.symm (by intro z _; trivial) (e.continuousOn_symm.mono hΩ_target)
  have hevφ : ∀ᶠ n in atTop, N ≤ φ n :=
    hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)
  have hF_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => E.scaledStageFunction (φ n) (e.symm z)) Ω := by
    filter_upwards [hevφ] with n hn
    have hstage : DifferentiableOn ℂ (fun z => E.stageFunction (φ n) (e.symm z)) Ω :=
      E.differentiableOn_stageFunction_chart e (chart_mem_maximalAtlas x) hΩ_target
        fun z hz => E.monotone hn (hΩ_map z hz)
    have hfun : (fun z => E.scaledStageFunction (φ n) (e.symm z)) =
        fun z => (((E.tailDerivative (φ n))⁻¹ : ℝ) : ℂ) *
          E.stageFunction (φ n) (e.symm z) := by
      funext z
      change (((E.tailDerivative (φ n))⁻¹ • E.stageFunction (φ n)) (e.symm z)) = _
      rw [Pi.smul_apply, Complex.real_smul]
    rw [hfun]
    exact hstage.const_mul (((E.tailDerivative (φ n))⁻¹ : ℝ) : ℂ)
  have hdiffΩ : DifferentiableOn ℂ (g ∘ e.symm) Ω :=
    hcomp.differentiableOn hF_diff hΩ_open
  have hgcontx : ContinuousAt g x := (continuousOn_univ.mp hcont).continuousAt
  rw [mdifferentiableAt_iff]
  refine ⟨hgcontx, ?_⟩
  have hcΩ : c ∈ Ω := Metric.mem_ball_self hR
  have hFdiff : DifferentiableAt ℂ (fun z => g (e.symm z)) c := by
    have h := hdiffΩ.differentiableAt (hΩ_open.mem_nhds hcΩ)
    simpa [Function.comp_def, e, c] using h
  have hF : DifferentiableAt ℂ
      (fun z => chartAt ℂ (g x) (g ((chartAt ℂ x).symm z))) (chartAt ℂ x x) := by
    simpa [e, c, Function.comp_def, chartAt_self_eq] using hFdiff
  simpa [writtenInExtChartAt, Function.comp_def, mfld_simps] using hF.differentiableWithinAt

/-- The derivative-normalized cut-off Green factors vanish at the base point. -/
theorem scaledStageFunction_basepoint (n : ℕ) : E.scaledStageFunction n E.basepoint = 0 := by
  change ((E.tailDerivative n)⁻¹ • E.stageFunction n) E.basepoint = 0
  rw [Pi.smul_apply, E.stageFunction_basepoint, smul_zero]

/-- The chart derivative of the derivative-normalized cut-off Green factors at the base point
is `1`. -/
theorem scaledStageFunction_chart_deriv (n : ℕ) :
    deriv (fun z => E.scaledStageFunction n (E.chart.symm z)) (E.chart E.basepoint) = 1 := by
  have hmd : ∀ᶠ y in 𝓝 E.basepoint,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.stageFunction n) y :=
    Filter.mem_of_superset
      ((E.isBordered n).isOpen.mem_nhds (E.basepoint_mem_stage n))
      fun y hy => E.mdifferentiableAt_stageFunction hy
  have hana := TauCeti.analyticAt_comp_symm (e := E.chart)
    (chart_mem_maximalAtlas E.basepoint) (mem_chart_source ℂ E.basepoint) hmd
  have hstage_has : HasDerivAt (fun z => E.stageFunction n (E.chart.symm z))
      (E.tailDerivative n : ℂ) (E.chart E.basepoint) :=
    hana.differentiableAt.hasDerivAt.congr_deriv (E.stageFunction_chart_deriv n)
  have hfun : (fun z => E.scaledStageFunction n (E.chart.symm z)) =
      fun z => (((E.tailDerivative n)⁻¹ : ℝ) : ℂ) *
        E.stageFunction n (E.chart.symm z) := by
    funext z
    change (((E.tailDerivative n)⁻¹ • E.stageFunction n) (E.chart.symm z)) = _
    rw [Pi.smul_apply, Complex.real_smul]
  rw [hfun]
  refine ((hstage_has.const_mul (((E.tailDerivative n)⁻¹ : ℝ) : ℂ)).deriv).trans ?_
  have hD : E.tailDerivative n ≠ 0 := (E.tailDerivative_pos n).ne'
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hD, Complex.ofReal_one]

/-- In the collapsing case, the derivative of the locally uniform limit at the base point is
`1`. -/
private lemma deriv_scaledStageFunction_limit_eq_one {φ : ℕ → ℕ} {g : X → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => E.scaledStageFunction (φ n)) g atTop Set.univ) :
    deriv (fun z => g (E.chart.symm z)) (E.chart E.basepoint) = 1 := by
  classical
  let p := E.basepoint
  let e0 : OpenPartialHomeomorph X ℂ := E.chart
  let c0 : ℂ := e0 p
  obtain ⟨R, hR, hball, hcoord⟩ :=
    exists_closedBall_subset_of_mem_open (e := e0) (p := p)
      (mem_chart_source ℂ p) (E.isBordered 0).isOpen E.basepoint_mem
  let Ω : Set ℂ := Metric.ball c0 R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hc0 : c0 ∈ Ω := Metric.mem_ball_self hR
  have hΩ_target : Ω ⊆ e0.target := Metric.ball_subset_closedBall.trans hball
  have hΩ_map : ∀ z ∈ Ω, e0.symm z ∈ E.U 0 := fun z hz =>
    hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hcomp : TendstoLocallyUniformlyOn
      (fun n => fun z => E.scaledStageFunction (φ n) (e0.symm z)) (g ∘ e0.symm) atTop Ω :=
    hconv.comp e0.symm (by intro z _; trivial) (e0.continuousOn_symm.mono hΩ_target)
  have hF_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => E.scaledStageFunction (φ n) (e0.symm z)) Ω := by
    filter_upwards with n
    have hstage : DifferentiableOn ℂ (fun z => E.stageFunction (φ n) (e0.symm z)) Ω :=
      E.differentiableOn_stageFunction_chart e0 (chart_mem_maximalAtlas p) hΩ_target
        fun z hz => E.monotone (Nat.zero_le (φ n)) (hΩ_map z hz)
    have hfun : (fun z => E.scaledStageFunction (φ n) (e0.symm z)) =
        fun z => (((E.tailDerivative (φ n))⁻¹ : ℝ) : ℂ) *
          E.stageFunction (φ n) (e0.symm z) := by
      funext z
      change (((E.tailDerivative (φ n))⁻¹ • E.stageFunction (φ n)) (e0.symm z)) = _
      rw [Pi.smul_apply, Complex.real_smul]
    rw [hfun]
    exact hstage.const_mul (((E.tailDerivative (φ n))⁻¹ : ℝ) : ℂ)
  have hderiv_conv := (hcomp.deriv hF_diff hΩ_open).tendsto_at hc0
  have hderiv_eq : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop
      (𝓝 (deriv (g ∘ e0.symm) c0)) := by
    refine hderiv_conv.congr' ?_
    filter_upwards with n
    have h := E.scaledStageFunction_chart_deriv (φ n)
    simpa [Function.comp_def, e0, c0] using h
  have hlim : (1 : ℂ) = deriv (g ∘ e0.symm) c0 :=
    tendsto_nhds_unique tendsto_const_nhds hderiv_eq
  simpa [Function.comp_def, e0, c0] using hlim.symm

/-- In the collapsing case, the locally uniform limit of the derivative-normalized cut-off Green
factors is injective. -/
private lemma injective_of_scaledStageFunction_limit {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {g : X → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => E.scaledStageFunction (φ n)) g atTop Set.univ)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hderiv : deriv (fun z => g (E.chart.symm z)) (E.chart E.basepoint) ≠ 0) :
    Function.Injective g := by
  classical
  have hne : ∀ x, ¬ EventuallyConst g (𝓝 x) :=
    E.not_eventuallyConst_of_deriv_ne_zero hg hderiv
  intro x y hxy
  obtain ⟨Nx, hxNx⟩ := E.covering x
  obtain ⟨Ny, hyNy⟩ := E.covering y
  let N := max Nx Ny
  have hxN : x ∈ E.U N := E.monotone (le_max_left _ _) hxNx
  have hyN : y ∈ E.U N := E.monotone (le_max_right _ _) hyNy
  let d := E.stageData N
  have hdU : d.U = E.U N := E.stageData_U N
  obtain ⟨F, _, _, _, _, _⟩ :=
    @exists_borderedDisc_embedding X _ _ _ _ (⊤ : WithTop ℕ∞) d
  let G : ℂ → ℂ := fun w => g (chartPullback E N F w)
  have hGF : ∀ z : ↥d.U, g (chartPullback E N F (F z).val) = g z.val :=
    fun z => g_chartPullback_F E N F z
  have hscaled_comp : TendstoLocallyUniformlyOn
      (fun n => fun w => E.scaledStageFunction (φ n) (chartPullback E N F w)) G
      atTop (unitDiscOpens : Set ℂ) :=
    hconv.comp (chartPullback E N F) (by intro w _; trivial) (chartPullback_continuousOn E N F)
  let c : ℕ → ℂ := fun n => (((E.tailDerivative (φ n))⁻¹ : ℝ) : ℂ)
  let Fscaled : ℕ → ℂ → ℂ := fun n w => c n * stageFunctionPullback E (φ n) N F w
  have hconvF : TendstoLocallyUniformlyOn Fscaled G atTop (unitDiscOpens : Set ℂ) := by
    refine hscaled_comp.congr fun n => ?_
    intro w hw
    have hw' : w ∈ (unitDiscOpens : Set ℂ) := hw
    dsimp only [Fscaled]
    rw [chartPullback_apply E F hw', stageFunctionPullback_apply E F hw']
    change (((E.tailDerivative (φ n))⁻¹ • E.stageFunction (φ n))
      ((F.symm ⟨w, hw'⟩ : ↥d.U) : X)) =
        c n * E.stageFunction (φ n) ((F.symm ⟨w, hw'⟩ : ↥d.U) : X)
    rw [Pi.smul_apply, Complex.real_smul]
  have hevN : ∀ᶠ n in atTop, N ≤ φ n :=
    hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)
  have hF_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (Fscaled n) (unitDiscOpens : Set ℂ) := by
    filter_upwards [hevN] with n hn
    exact (differentiableOn_stageFunctionPullback E hn F).const_mul (c n)
  have hF_inj_ev : ∀ᶠ n in atTop,
      Set.InjOn (Fscaled n) (unitDiscOpens : Set ℂ) := by
    filter_upwards [hevN] with n hn
    intro w1 hw1 w2 hw2 hEq
    have hc_ne : c n ≠ 0 := by
      dsimp only [c]
      have hpos : 0 < (E.tailDerivative (φ n))⁻¹ :=
        inv_pos.mpr (E.tailDerivative_pos (φ n))
      exact_mod_cast hpos.ne'
    dsimp only [Fscaled] at hEq
    have hEq' : stageFunctionPullback E (φ n) N F w1 =
        stageFunctionPullback E (φ n) N F w2 := mul_left_cancel₀ hc_ne hEq
    exact stageFunctionPullback_injOn E hn F hw1 hw2 hEq'
  have hF_inj : ∃ᶠ n in atTop,
      Set.InjOn (Fscaled n) (unitDiscOpens : Set ℂ) := hF_inj_ev.frequently
  have hpreconn : IsPreconnected (unitDiscOpens : Set ℂ) := by
    simpa [unitDiscOpens] using Metric.isPreconnected_ball (x := (0 : ℂ)) (r := 1)
  rcases TauCeti.hurwitz_injOn unitDiscOpens.isOpen hpreconn hF_diff hconvF hF_inj with
    hGinj | ⟨v, hv⟩
  · exact eq_of_pullback_injOn E F hGF hGinj (by rw [hdU]; exact hxN)
      (by rw [hdU]; exact hyN) hxy
  · exact (false_of_pullback_const E hne F hGF hv).elim

/-- **Existence of the parabolic limit along a subsequence with collapsing conformal radii.** -/
private lemma exists_parabolicLimit_of_subseq_tailDerivative_tendsto_zero
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hcollapse : Tendsto (fun k => E.tailDerivative (ψ k)) atTop (𝓝 0))
    [SimplyConnectedSpace X] :
    ∃ P : ParabolicLimit E,
      Tendsto (fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0) := by
  obtain ⟨χ, hχ, h, hcont, hconv⟩ := E.exists_scaledStageFunction_subseq_of_strictMono
  let φ : ℕ → ℕ := fun n => ψ (χ n)
  have hφ : StrictMono φ := hψ.comp hχ
  have hconvφ : TendstoLocallyUniformlyOn (fun n => E.scaledStageFunction (φ n)) h
      atTop Set.univ := by
    simpa [φ] using hconv
  have hMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h :=
    E.mdifferentiable_of_scaledStageFunction_limit hφ hconvφ hcont
  have hderiv_one := E.deriv_scaledStageFunction_limit_eq_one hconvφ
  have hderiv_ne : deriv (fun z => h (E.chart.symm z)) (E.chart E.basepoint) ≠ 0 := by
    rw [hderiv_one]
    norm_num
  have hinj : Function.Injective h :=
    E.injective_of_scaledStageFunction_limit hφ hconvφ hMD hderiv_ne
  have hbase : h E.basepoint = 0 := by
    have ht := hconvφ.tendsto_at (Set.mem_univ E.basepoint)
    have h0 : Tendsto (fun n => E.scaledStageFunction (φ n) E.basepoint) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards with n
      exact (E.scaledStageFunction_basepoint (φ n)).symm
    exact tendsto_nhds_unique ht h0
  have hcont' : Continuous h := continuousOn_univ.mp hcont
  have hopen : IsOpenMap h :=
    isOpenMap_of_forall_not_eventuallyConst hMD
      (E.not_eventuallyConst_of_deriv_ne_zero hMD hderiv_ne)
  have hEmb : IsOpenEmbedding h :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hcont', hinj, hopen⟩
  have hsc : SimplyConnectedSpace (Set.range h) := by
    let e := hEmb.isEmbedding.toHomeomorph
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  let P : ParabolicLimit E :=
    { φ := φ
      strictMono := hφ
      h := h
      tendsto := by simpa [scaledStageFunction] using hconvφ
      mdifferentiable := hMD
      base_zero := hbase
      deriv_ne_zero := hderiv_ne
      injective := hinj
      image_simplyConnected := hsc }
  exact ⟨P, by simpa [φ, Function.comp_def] using hcollapse.comp hχ.tendsto_atTop⟩

/-- **Existence of the parabolic limit.** When the conformal radii of the exhaustion tend to `0`
and the surface is simply connected, a subsequence of the derivative-normalized cut-off Green
factors converges locally uniformly to a `ParabolicLimit`. -/
theorem exists_parabolicLimit_of_tendsto_tailDerivative_zero
    (hcollapse : Tendsto E.tailDerivative atTop (𝓝 0)) [SimplyConnectedSpace X] :
    ∃ P : ParabolicLimit E,
      Tendsto (fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0) :=
  E.exists_parabolicLimit_of_subseq_tailDerivative_tendsto_zero (ψ := id) strictMono_id
    (by simpa using hcollapse)

omit [SecondCountableTopology X] in
/-- Without a positive lower bound on the conformal radii, there is a strictly increasing
subsequence along which they tend to `0`. -/
private lemma exists_strictMono_tailDerivative_tendsto_zero
    (hno : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E.tailDerivative n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => E.tailDerivative (ψ k)) atTop (𝓝 0) := by
  have hnext : ∀ (k prev : ℕ), ∃ m : ℕ,
      prev < m ∧ E.tailDerivative m < 1 / ((k : ℝ) + 1) := by
    intro k prev
    by_contra h
    push Not at h
    let s : Finset ℝ := (Finset.range (prev + 1)).image E.tailDerivative
    have hs : s.Nonempty := by
      refine ⟨E.tailDerivative 0, ?_⟩
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos prev), rfl⟩
    have hs_pos : 0 < s.min' hs := by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
      rw [← ha]
      exact E.tailDerivative_pos a
    have hδpos : 0 < min (1 / ((k : ℝ) + 1)) (s.min' hs) :=
      lt_min (by positivity) hs_pos
    have hδle : ∀ n, min (1 / ((k : ℝ) + 1)) (s.min' hs) ≤ E.tailDerivative n := by
      intro n
      rcases lt_or_ge prev n with hn | hn
      · exact (min_le_left _ _).trans (h n hn)
      · refine (min_le_right _ _).trans ?_
        exact Finset.min'_le s (E.tailDerivative n)
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
    exact hno ⟨min (1 / ((k : ℝ) + 1)) (s.min' hs), hδpos, hδle⟩
  let next : ℕ → ℕ → ℕ := fun k prev => Classical.choose (hnext k prev)
  have hnext_spec : ∀ k prev, prev < next k prev ∧
      E.tailDerivative (next k prev) < 1 / ((k : ℝ) + 1) :=
    fun k prev => Classical.choose_spec (hnext k prev)
  let ψ : ℕ → ℕ := fun n => Nat.rec (next 0 0) (fun k prev => next (k + 1) prev) n
  have hψ_succ : ∀ k, ψ (k + 1) = next (k + 1) (ψ k) := fun _ => rfl
  have hlt_succ : ∀ n, ψ n < ψ (n + 1) := by
    intro n
    rw [hψ_succ n]
    exact (hnext_spec (n + 1) (ψ n)).1
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ hlt_succ
  have hbound : ∀ n, E.tailDerivative (ψ n) < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => exact (hnext_spec 0 0).2
    | succ k =>
      rw [hψ_succ k]
      exact (hnext_spec (k + 1) (ψ k)).2
  refine ⟨ψ, hψ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (E.tailDerivative_pos _).le]
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    have hNn : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    exact one_div_le_one_div_of_le (by positivity) hNn
  have h2 : 1 / ((N : ℝ) + 1) < ε := by
    have hN' : 1 / ε < (N : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have := mul_lt_mul_of_pos_left hN' hε
    have hεinv : ε * (1 / ε) = 1 := by field_simp
    linarith
  exact (hbound n).trans (h1.trans_lt h2)

/-- **Existence of the parabolic limit without a positive lower bound.** For a simply connected
surface, the derivative-normalized cut-off Green factors have a subsequence with collapsing
conformal radii converging locally uniformly to a `ParabolicLimit`. -/
theorem exists_parabolicLimit_of_not_lowerBound (E : BorderedDiscExhaustion X)
    (hno : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E.tailDerivative n) [SimplyConnectedSpace X] :
    ∃ P : ParabolicLimit E,
      Tendsto (fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hcollapse⟩ := E.exists_strictMono_tailDerivative_tendsto_zero hno
  exact E.exists_parabolicLimit_of_subseq_tailDerivative_tendsto_zero hψ hcollapse

end BorderedDiscExhaustion

end TauCeti.RiemannSurface

end

end
