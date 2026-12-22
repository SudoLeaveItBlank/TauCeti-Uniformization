/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitFamily
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The normalized limit embedding (C2)

The cutoff Green factors of a bordered-disc exhaustion have a locally uniformly convergent
subsequence (`exists_stageFunction_subseq`). This file studies its limit `g`: it is holomorphic,
its derivative at the base point is nonzero in the non-parabolic case, and (under a derivative
lower bound) it is injective.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X] (E : BorderedDiscExhaustion X)

/-- A locally uniform limit of the cutoff Green factors is holomorphic. -/
theorem mdifferentiable_of_stageFunction_limit {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : X → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => E.stageFunction (φ n)) g atTop Set.univ)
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
      (fun n => fun z => E.stageFunction (φ n) (e.symm z)) (g ∘ e.symm) atTop Ω :=
    hconv.comp e.symm (by intro z _; trivial) (e.continuousOn_symm.mono hΩ_target)
  have hevφ : ∀ᶠ n in atTop, N ≤ φ n :=
    hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)
  have hF_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => E.stageFunction (φ n) (e.symm z)) Ω := by
    filter_upwards [hevφ] with n hn
    exact E.differentiableOn_stageFunction_chart e (chart_mem_maximalAtlas x) hΩ_target
      fun z hz => E.monotone hn (hΩ_map z hz)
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

/-- The `m`-th cut-off Green factor is injective on every stage `U N` with `N ≤ m`. -/
theorem stageFunction_injOn_U_of_le {m N : ℕ} (hNm : N ≤ m) :
    Set.InjOn (E.stageFunction m) (E.U N) := by
  intro x hx y hy hxy
  have hx_cl : x ∈ closure (E.U m) := subset_closure (E.monotone hNm hx)
  have hy_cl : y ∈ closure (E.U m) := subset_closure (E.monotone hNm hy)
  have hx' : x ∈ (E.stageData (m + 1)).U := by
    rw [E.stageData_U (m + 1)]
    exact E.nested m hx_cl
  have hy' : y ∈ (E.stageData (m + 1)).U := by
    rw [E.stageData_U (m + 1)]
    exact E.nested m hy_cl
  rw [E.stageFunction_eq_normalizedFactor hx_cl, E.stageFunction_eq_normalizedFactor hy_cl] at hxy
  have hsub : (⟨x, hx'⟩ : (E.stageData (m + 1)).U) = ⟨y, hy'⟩ :=
    (E.stageData (m + 1)).normalizedFactor_injective hxy
  exact congrArg Subtype.val hsub

/-- The pullback of the `m`-th cut-off Green factor to the unit disc along the inverse C1
embedding of stage `N`, extended by zero off the unit disc. -/
noncomputable def stageFunctionPullback (m N : ℕ)
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω) : ℂ → ℂ := by
  classical
  exact fun z =>
    if hz : z ∈ (unitDiscOpens : Set ℂ) then
      E.stageFunction m ((F.symm ⟨z, hz⟩ : ↥(E.stageData N).U) : X)
    else 0

/-- On the unit disc, the pullback of a cut-off Green factor is the cut-off Green factor composed
with the inverse C1 embedding. -/
theorem stageFunctionPullback_apply {m N : ℕ}
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    {w : ℂ} (hw : w ∈ (unitDiscOpens : Set ℂ)) :
    stageFunctionPullback E m N F w =
      E.stageFunction m ((F.symm ⟨w, hw⟩ : ↥(E.stageData N).U) : X) := by
  simp [stageFunctionPullback, hw]

theorem differentiableAt_stageFunction_comp_diffeomorph {m N : ℕ}
    (hNm : N ≤ m) (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    {w : ℂ} (hw : w ∈ (unitDiscOpens : Set ℂ)) :
    DifferentiableAt ℂ (stageFunctionPullback E m N F) w := by
  classical
  let Φ : ↥unitDiscOpens → ℂ := fun y =>
    E.stageFunction m ((F.symm y : ↥(E.stageData N).U) : X)
  have hmdOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (E.stageFunction m) (E.U m) :=
    fun x hx => (E.mdifferentiableAt_stageFunction hx).mdifferentiableWithinAt
  have hcontOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 (E.stageFunction m) (E.U m) :=
    hmdOn.contMDiffOn (E.isBordered m).isOpen
  have hUsub : (E.stageData N).U ⊆ E.U N := by rw [E.stageData_U N]
  have hmem : ((F.symm ⟨w, hw⟩ : ↥(E.stageData N).U) : X) ∈ E.U m :=
    E.monotone hNm (hUsub (F.symm ⟨w, hw⟩).property)
  have hamb : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (E.stageFunction m)
      ((F.symm ⟨w, hw⟩ : ↥(E.stageData N).U) : X) :=
    hcontOn.contMDiffAt ((E.isBordered m).isOpen.mem_nhds hmem)
  let UoN : Opens X := ⟨(E.stageData N).U, (E.stageData N).isOpen⟩
  have hFmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (⇑(Diffeomorph.symm F) : ↥unitDiscOpens → ↥(E.stageData N).U) :=
    (Diffeomorph.contMDiff (Diffeomorph.symm F)).mdifferentiable (by simp)
  have hFcont : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (F.symm) ⟨w, hw⟩ :=
    (MDifferentiable.contMDiff (n := 1) (f := ⇑(Diffeomorph.symm F)) hFmd) ⟨w, hw⟩
  have hsubval : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun y : ↥(E.stageData N).U => (y : X)) (F.symm ⟨w, hw⟩) :=
    (contMDiff_subtypeVal (U := UoN) (n := 1)).contMDiffAt
  have hFX : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun y : ↥unitDiscOpens => ((F.symm y : ↥(E.stageData N).U) : X)) ⟨w, hw⟩ :=
    ContMDiffAt.comp (x := (⟨w, hw⟩ : ↥unitDiscOpens)) hsubval hFcont
  have hΦ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 Φ ⟨w, hw⟩ :=
    ContMDiffAt.comp (x := (⟨w, hw⟩ : ↥unitDiscOpens)) hamb hFX
  have hExt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (Subtype.val.extend Φ (0 : ℂ → ℂ)) w := by
    simpa using ContMDiffAt.extend_subtypeVal hΦ (0 : ℂ → ℂ)
  have hdiff : DifferentiableAt ℂ (Subtype.val.extend Φ (0 : ℂ → ℂ)) w :=
    mdifferentiableAt_iff_differentiableAt.mp (hExt.mdifferentiableAt one_ne_zero)
  have heq : stageFunctionPullback E m N F =ᶠ[𝓝 w] Subtype.val.extend Φ (0 : ℂ → ℂ) := by
    filter_upwards [unitDiscOpens.isOpen.mem_nhds hw] with z hz
    have hz' : z ∈ (unitDiscOpens : Set ℂ) := hz
    have hzval : stageFunctionPullback E m N F z =
        E.stageFunction m ((F.symm ⟨z, hz'⟩ : ↥(E.stageData N).U) : X) := by
      simp [stageFunctionPullback, hz']
    rw [hzval]
    exact (Subtype.val_injective.extend_apply Φ (0 : ℂ → ℂ) ⟨z, hz'⟩).symm
  exact DifferentiableAt.congr_of_eventuallyEq hdiff heq

/-- The inverse of the C1 embedding of stage `N`, viewed as a map from the unit disc to the
surface and extended by the base point off the unit disc. -/
noncomputable def chartPullback (N : ℕ)
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω) : ℂ → X := by
  classical
  exact fun z =>
    if hz : z ∈ (unitDiscOpens : Set ℂ) then
      ((F.symm ⟨z, hz⟩ : ↥(E.stageData N).U) : X)
    else E.basepoint

omit [T2Space X] [SecondCountableTopology X] in
/-- On the unit disc, the pullback of a point along the inverse C1 embedding is the underlying
point of the inverse embedding. -/
theorem chartPullback_apply {N : ℕ}
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    {w : ℂ} (hw : w ∈ (unitDiscOpens : Set ℂ)) :
    chartPullback E N F w = ((F.symm ⟨w, hw⟩ : ↥(E.stageData N).U) : X) := by
  simp [chartPullback, hw]

omit [T2Space X] [SecondCountableTopology X] in
theorem chartPullback_continuousOn (N : ℕ)
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω) :
    ContinuousOn (chartPullback E N F) (unitDiscOpens : Set ℂ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (unitDiscOpens : Set ℂ).domRestrict (chartPullback E N F) =
      fun z : ↥unitDiscOpens => ((F.symm z : ↥(E.stageData N).U) : X) := by
    funext z
    simp [Set.domRestrict, chartPullback]
  rw [heq]
  exact continuous_subtypeVal.comp
    (Diffeomorph.toHomeomorph (Diffeomorph.symm F)).continuous

omit [T2Space X] [SecondCountableTopology X] in
theorem g_chartPullback_F (N : ℕ) {g : X → ℂ}
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    (z : ↥(E.stageData N).U) :
    g (chartPullback E N F (F z).val) = g z.val := by
  have h : chartPullback E N F (F z).val = z.val := by
    have hw : (F z).val ∈ (unitDiscOpens : Set ℂ) := (F z).property
    dsimp only [chartPullback]
    rw [dite_eq_left hw]
    have hsub : (⟨(F z).val, hw⟩ : ↥unitDiscOpens) = F z := Subtype.ext rfl
    rw [hsub]
    exact congrArg Subtype.val ((F.toEquiv).symm_apply_apply z)
  rw [h]

theorem tendsto_stageFunctionPullback {φ : ℕ → ℕ} {g : X → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => E.stageFunction (φ n)) g atTop Set.univ)
    (N : ℕ) (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω) :
    TendstoLocallyUniformlyOn (fun n => stageFunctionPullback E (φ n) N F)
      (fun w => g (chartPullback E N F w)) atTop (unitDiscOpens : Set ℂ) := by
  have h := hconv.comp (chartPullback E N F) (by intro w _; trivial)
    (chartPullback_continuousOn E N F)
  refine h.congr fun n => ?_
  intro w hw
  have hw' : w ∈ (unitDiscOpens : Set ℂ) := hw
  have h1 : stageFunctionPullback E (φ n) N F w =
      E.stageFunction (φ n) ((F.symm ⟨w, hw'⟩ : ↥(E.stageData N).U) : X) := by
    simp [stageFunctionPullback, hw']
  have h2 : chartPullback E N F w =
      ((F.symm ⟨w, hw'⟩ : ↥(E.stageData N).U) : X) := by
    dsimp only [chartPullback]
    rw [dite_eq_left hw']
  change E.stageFunction (φ n) (chartPullback E N F w) = stageFunctionPullback E (φ n) N F w
  rw [h2, h1]

theorem differentiableOn_stageFunctionPullback {m N : ℕ} (hNm : N ≤ m)
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω) :
    DifferentiableOn ℂ (stageFunctionPullback E m N F) (unitDiscOpens : Set ℂ) :=
  fun _ hw => (differentiableAt_stageFunction_comp_diffeomorph E hNm F hw).differentiableWithinAt

theorem stageFunctionPullback_injOn {m N : ℕ} (hNm : N ≤ m)
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω) :
    Set.InjOn (stageFunctionPullback E m N F) (unitDiscOpens : Set ℂ) := by
  intro w₁ hw₁ w₂ hw₂ h
  have hw₁' : w₁ ∈ (unitDiscOpens : Set ℂ) := hw₁
  have hw₂' : w₂ ∈ (unitDiscOpens : Set ℂ) := hw₂
  have h1 : stageFunctionPullback E m N F w₁ =
      E.stageFunction m ((F.symm ⟨w₁, hw₁'⟩ : ↥(E.stageData N).U) : X) := by
    simp [stageFunctionPullback, hw₁']
  have h2 : stageFunctionPullback E m N F w₂ =
      E.stageFunction m ((F.symm ⟨w₂, hw₂'⟩ : ↥(E.stageData N).U) : X) := by
    simp [stageFunctionPullback, hw₂']
  rw [h1, h2] at h
  have hUsub : (E.stageData N).U ⊆ E.U N := by rw [E.stageData_U N]
  have hx1 : ((F.symm ⟨w₁, hw₁'⟩ : ↥(E.stageData N).U) : X) ∈ E.U N :=
    hUsub (F.symm ⟨w₁, hw₁'⟩).property
  have hx2 : ((F.symm ⟨w₂, hw₂'⟩ : ↥(E.stageData N).U) : X) ∈ E.U N :=
    hUsub (F.symm ⟨w₂, hw₂'⟩).property
  have hinj := E.stageFunction_injOn_U_of_le hNm hx1 hx2 h
  have hsub : (F.symm ⟨w₁, hw₁'⟩ : ↥(E.stageData N).U) = F.symm ⟨w₂, hw₂'⟩ := Subtype.ext hinj
  have hweq : (⟨w₁, hw₁'⟩ : ↥unitDiscOpens) = ⟨w₂, hw₂'⟩ :=
    (Diffeomorph.symm F).toEquiv.injective hsub
  exact congrArg Subtype.val hweq

/-- The C1 bordered-disc embedding of the `(m + 1)`-th stage, chosen from
`exists_borderedDisc_embedding`. -/
noncomputable def stageEmbedding (E : BorderedDiscExhaustion X) (m : ℕ) :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData (m + 1)).U ↥unitDiscOpens ω :=
  Classical.choose (@exists_borderedDisc_embedding X _ _ _ _ (⊤ : WithTop ℕ∞)
    (E.stageData (m + 1)))

omit [SecondCountableTopology X] in
theorem stageEmbedding_p (E : BorderedDiscExhaustion X) (m : ℕ) :
    stageEmbedding E m ⟨(E.stageData (m + 1)).p, (E.stageData (m + 1)).p_mem⟩ =
      unitDiscZero :=
  (Classical.choose_spec (@exists_borderedDisc_embedding X _ _ _ _ (⊤ : WithTop ℕ∞)
    (E.stageData (m + 1)))).2.1

omit [SecondCountableTopology X] in
theorem stageEmbedding_norm (E : BorderedDiscExhaustion X) (m : ℕ)
    {x : ↥(E.stageData (m + 1)).U}
    (hx : x ≠ ⟨(E.stageData (m + 1)).p, (E.stageData (m + 1)).p_mem⟩) :
    ‖((stageEmbedding E m x : ↥unitDiscOpens) : ℂ)‖ =
      (E.stageData (m + 1)).greenModulus x.val :=
  (Classical.choose_spec (@exists_borderedDisc_embedding X _ _ _ _ (⊤ : WithTop ℕ∞)
    (E.stageData (m + 1)))).2.2.1 x hx

/-- In the non-parabolic case, the limit of the cutoff Green factors has nonzero derivative at the
base point. -/
theorem deriv_limit_stageFunction_ne_zero {φ : ℕ → ℕ} {g : X → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => E.stageFunction (φ n)) g atTop Set.univ)
    {δ : ℝ} (hδ : 0 < δ) (hderiv : ∀ n, δ ≤ E.tailDerivative n) :
    deriv (fun z => g (E.chart.symm z)) (E.chart E.basepoint) ≠ 0 := by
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
      (fun n => fun z => E.stageFunction (φ n) (e0.symm z)) (g ∘ e0.symm) atTop Ω :=
    hconv.comp e0.symm (by intro z _; trivial) (e0.continuousOn_symm.mono hΩ_target)
  have hF_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => E.stageFunction (φ n) (e0.symm z)) Ω :=
    Filter.Eventually.of_forall fun n =>
      E.differentiableOn_stageFunction_chart e0 (chart_mem_maximalAtlas p) hΩ_target
        fun z hz => E.monotone (Nat.zero_le (φ n)) (hΩ_map z hz)
  have hderiv_conv := (hcomp.deriv hF_diff hΩ_open).tendsto_at hc0
  have hderiv_eq : Tendsto (fun n => (E.tailDerivative (φ n) : ℂ)) atTop
      (𝓝 (deriv (g ∘ e0.symm) c0)) := by
    refine hderiv_conv.congr' ?_
    filter_upwards with n
    have h := E.stageFunction_chart_deriv (φ n)
    simpa [Function.comp_def, e0, c0] using h
  have hnorm := hderiv_eq.norm
  have hnorm_real : Tendsto (fun n => E.tailDerivative (φ n)) atTop
      (𝓝 ‖deriv (g ∘ e0.symm) c0‖) := by
    refine hnorm.congr' ?_
    filter_upwards with n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (E.tailDerivative_pos (φ n)).le]
  have hle : δ ≤ ‖deriv (g ∘ e0.symm) c0‖ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hnorm_real
      (Filter.Eventually.of_forall fun n => hderiv (φ n))
  have hne : ‖deriv (g ∘ e0.symm) c0‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ hle)
  simpa [Function.comp_def, e0, c0] using (norm_ne_zero_iff.mp hne)

/-- In the non-parabolic case (a uniform lower bound on the conformal radii of the stages), the
cutoff Green factors have a subsequence converging locally uniformly to a holomorphic function
with a simple zero at the base point. -/
theorem exists_nonparabolic_limit_embedding
    (hderiv : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E.tailDerivative n) :
    ∃ (φ : ℕ → ℕ) (g : X → ℂ),
      StrictMono φ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ g E.basepoint = 0 ∧
        deriv (fun z => g (E.chart.symm z)) (E.chart E.basepoint) ≠ 0 ∧
        TendstoLocallyUniformlyOn (fun n => E.stageFunction (φ n)) g atTop Set.univ := by
  obtain ⟨δ, hδ, hδ'⟩ := hderiv
  obtain ⟨φ, hφ, g, hgcont, hconv⟩ := E.exists_stageFunction_subseq
  have hgMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g :=
    E.mdifferentiable_of_stageFunction_limit hφ hconv hgcont
  have hp_zero : ∀ n, E.stageFunction n E.basepoint = 0 := by
    intro n
    have hp_cl : E.basepoint ∈ closure (E.U n) :=
      subset_closure (E.monotone (Nat.zero_le n) E.basepoint_mem)
    rw [E.stageFunction_eq_normalizedFactor hp_cl]
    have hval : (⟨E.basepoint,
        by rw [E.stageData_U (n + 1)]; exact E.nested n hp_cl⟩ : (E.stageData (n + 1)).U) =
        ⟨(E.stageData (n + 1)).p, (E.stageData (n + 1)).p_mem⟩ := by
      apply Subtype.ext
      exact (E.stageData_p (n + 1)).symm
    rw [hval]
    exact (E.stageData (n + 1)).normalizedFactor_p
  have hg0 : g E.basepoint = 0 := by
    have ht := hconv.tendsto_at (Set.mem_univ E.basepoint)
    have h0 : Tendsto (fun n => E.stageFunction (φ n) E.basepoint) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards with n
      exact (hp_zero (φ n)).symm
    exact tendsto_nhds_unique ht h0
  have hderiv_ne := E.deriv_limit_stageFunction_ne_zero hconv hδ hδ'
  exact ⟨φ, g, hφ, hgMD, hg0, hderiv_ne, hconv⟩

end BorderedDiscExhaustion

end TauCeti.RiemannSurface

end

end
