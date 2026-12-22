/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitParabolic
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitParabolicLimit
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitCoordinate
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Parabolic C2 reduction

Assuming a `ParabolicLimit` for a bordered-disc exhaustion and the derivative collapse
`tailDerivative n → 0`, the limit `h` is surjective. The proof restricts a Riemann map
`G : range h → 𝔻` and compares `G ∘ h` with the C1 Green embeddings of the stages: Schwarz's
lemma gives `‖G (h q)‖ ≤ ‖F_n q‖`, and the right-hand side tends to `0` because the normalized
Green factors converge locally uniformly while `tailDerivative n → 0`.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X]

omit [T2Space X] [SecondCountableTopology X] in
/-- The inverse C1 embedding extends by zero to a holomorphic map on the whole unit disc. -/
private lemma differentiableOn_pullback_extension {u : X → ℂ}
    (huMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) (d : BorderedDiscData X)
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥d.U ↥unitDiscOpens ω) :
    DifferentiableOn ℂ
      (Subtype.val.extend (fun w : ↥unitDiscOpens => u ((F.symm w : ↥d.U) : X)) (0 : ℂ → ℂ))
      (Metric.ball 0 1) := by
  intro w hw
  have hwU : w ∈ (unitDiscOpens : Set ℂ) := by simpa [unitDiscOpens] using hw
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  have hu_cont : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 u := MDifferentiable.contMDiff (n := 1) huMD
  have hFmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (⇑(Diffeomorph.symm F) : ↥unitDiscOpens → ↥d.U) :=
    (Diffeomorph.contMDiff (Diffeomorph.symm F)).mdifferentiable (by simp)
  have hFcont : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (F.symm) ⟨w, hwU⟩ :=
    (MDifferentiable.contMDiff (n := 1) (f := ⇑(Diffeomorph.symm F)) hFmd) ⟨w, hwU⟩
  have hsubval : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun y : ↥d.U => (y : X)) (F.symm ⟨w, hwU⟩) :=
    (contMDiff_subtypeVal (U := Uo) (n := 1)).contMDiffAt
  have hFX : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun y : ↥unitDiscOpens => ((F.symm y : ↥d.U) : X)) ⟨w, hwU⟩ :=
    ContMDiffAt.comp (x := (⟨w, hwU⟩ : ↥unitDiscOpens)) hsubval hFcont
  have hΦ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun y : ↥unitDiscOpens => u ((F.symm y : ↥d.U) : X)) ⟨w, hwU⟩ :=
    ContMDiffAt.comp (x := (⟨w, hwU⟩ : ↥unitDiscOpens))
      (hu_cont (F.symm ⟨w, hwU⟩).val) hFX
  have hExt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (Subtype.val.extend (fun y : ↥unitDiscOpens => u ((F.symm y : ↥d.U) : X)) (0 : ℂ → ℂ)) w :=
    ContMDiffAt.extend_subtypeVal hΦ (0 : ℂ → ℂ)
  exact (mdifferentiableAt_iff_differentiableAt.mp
    (hExt.mdifferentiableAt one_ne_zero)).differentiableWithinAt

omit [T2Space X] [SecondCountableTopology X] in
/-- Schwarz-lemma comparison: a bounded holomorphic function `u : X → ℂ` vanishing at the pole of
a bordered-disc datum `d` is bounded at `q` by the modulus of the C1 embedding `F` at `q`. -/
private lemma norm_le_of_pullback {u : X → ℂ} (huMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u)
    (hu_bound : ∀ x : X, ‖u x‖ ≤ 1) (d : BorderedDiscData X)
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥d.U ↥unitDiscOpens ω)
    (hFp : F ⟨d.p, d.p_mem⟩ = unitDiscZero)
    (hup : u ((⟨d.p, d.p_mem⟩ : ↥d.U) : X) = 0)
    {q : X} (hq : q ∈ d.U) :
    ‖u q‖ ≤ ‖((F ⟨q, hq⟩ : ↥unitDiscOpens) : ℂ)‖ := by
  classical
  let Φ : ↥unitDiscOpens → ℂ := fun w => u ((F.symm w : ↥d.U) : X)
  let T : ℂ → ℂ := Subtype.val.extend Φ (0 : ℂ → ℂ)
  have hTdiff : DifferentiableOn ℂ T (Metric.ball 0 1) := by
    simpa [T, Φ] using differentiableOn_pullback_extension huMD d F
  have hTmaps : MapsTo T (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    have hzU : z ∈ (unitDiscOpens : Set ℂ) := by simpa [unitDiscOpens] using hz
    have hTz : T z = Φ ⟨z, hzU⟩ :=
      Subtype.val_injective.extend_apply Φ (0 : ℂ → ℂ) ⟨z, hzU⟩
    rw [hTz, Metric.mem_closedBall, dist_zero_right]
    exact hu_bound _
  have hT0 : T 0 = 0 := by
    have h0U : (0 : ℂ) ∈ (unitDiscOpens : Set ℂ) := by simp [unitDiscOpens]
    have hT0' : T 0 = Φ ⟨0, h0U⟩ :=
      Subtype.val_injective.extend_apply Φ (0 : ℂ → ℂ) ⟨0, h0U⟩
    rw [hT0']
    have hzero : F.symm ⟨0, h0U⟩ = ⟨d.p, d.p_mem⟩ := by
      have h0z : (⟨0, h0U⟩ : ↥unitDiscOpens) = F ⟨d.p, d.p_mem⟩ := by
        rw [hFp]
        rfl
      rw [h0z]
      exact (F.toEquiv).symm_apply_apply ⟨d.p, d.p_mem⟩
    simp [Φ, hzero, hup]
  have hw_lt : ‖((F ⟨q, hq⟩ : ↥unitDiscOpens) : ℂ)‖ < 1 := by
    have hmem : ((F ⟨q, hq⟩ : ↥unitDiscOpens) : ℂ) ∈ (unitDiscOpens : Set ℂ) :=
      (F ⟨q, hq⟩).property
    change ((F ⟨q, hq⟩ : ↥unitDiscOpens) : ℂ) ∈ Metric.ball (0 : ℂ) 1 at hmem
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact hmem
  have hTq : T ((F ⟨q, hq⟩ : ↥unitDiscOpens) : ℂ) = u q := by
    let x : ↥unitDiscOpens := F ⟨q, hq⟩
    have hTval : T x.val = Φ x :=
      Subtype.val_injective.extend_apply Φ (0 : ℂ → ℂ) x
    have hsymm : F.symm x = ⟨q, hq⟩ := (F.toEquiv).symm_apply_apply ⟨q, hq⟩
    change T x.val = u q
    rw [hTval]
    simp [Φ, hsymm]
  have hschwarz := Complex.norm_le_norm_of_mapsTo_ball (R := 1) hTdiff hTmaps hT0 hw_lt
  simpa [hTq] using hschwarz

private lemma tendsto_stageFunction_subseq_zero (E : BorderedDiscExhaustion X)
    (P : ParabolicLimit E)
    (hcollapse : Tendsto (fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0)) (q : X) :
    Tendsto (fun n => E.stageFunction (P.φ n) q) atTop (𝓝 0) := by
  have hD0 : Tendsto (fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0) := hcollapse
  have hD0c : Tendsto (fun n => ((E.tailDerivative (P.φ n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hD0
    change Tendsto (Complex.ofReal ∘ fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0) at h
    exact h
  have hscaled := P.tendsto.tendsto_at (Set.mem_univ q)
  have hprod := hD0c.mul hscaled
  have hlim : (0 : ℂ) * P.h q = 0 := zero_mul _
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards with n
  have hinv : ((E.tailDerivative (P.φ n) : ℝ) : ℂ) *
      (((E.tailDerivative (P.φ n))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (E.tailDerivative_pos (P.φ n)).ne',
      Complex.ofReal_one]
  calc
    ((E.tailDerivative (P.φ n) : ℝ) : ℂ) *
        ((E.tailDerivative (P.φ n))⁻¹ • E.stageFunction (P.φ n) q)
        = (((E.tailDerivative (P.φ n) : ℝ) : ℂ) *
            (((E.tailDerivative (P.φ n))⁻¹ : ℝ) : ℂ)) *
            E.stageFunction (P.φ n) q := by
              simp [mul_assoc]
    _ = E.stageFunction (P.φ n) q := by rw [hinv, one_mul]

private lemma mdifferentiable_comp_riemannMap (E : BorderedDiscExhaustion X)
    (P : ParabolicLimit E) (G : ℂ → ℂ)
    (hG : IsNormalizedRiemannMapOn G (Set.range P.h) 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => G (P.h x)) := by
  have hne := E.not_eventuallyConst_of_deriv_ne_zero P.mdifferentiable P.deriv_ne_zero
  have hΩopen : IsOpen (Set.range P.h) :=
    (isOpenMap_of_forall_not_eventuallyConst P.mdifferentiable hne).isOpen_range
  intro x
  have hGat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (P.h x) :=
    mdifferentiableAt_iff_differentiableAt.mpr
      (hG.differentiableOn.differentiableAt (hΩopen.mem_nhds ⟨x, rfl⟩))
  exact hGat.comp x (P.mdifferentiable x)

private lemma norm_comp_riemannMap_le_one (E : BorderedDiscExhaustion X)
    (P : ParabolicLimit E) (G : ℂ → ℂ)
    (hG : IsNormalizedRiemannMapOn G (Set.range P.h) 0) (x : X) :
    ‖G (P.h x)‖ ≤ 1 :=
  (mem_ball_zero_iff.mp (hG.mapsTo ⟨x, rfl⟩)).le

private lemma comp_riemannMap_base (E : BorderedDiscExhaustion X)
    (P : ParabolicLimit E) (G : ℂ → ℂ)
    (hG : IsNormalizedRiemannMapOn G (Set.range P.h) 0) :
    G (P.h E.basepoint) = 0 := by
  simp [P.base_zero, hG.map_base]

private lemma norm_comp_le_stageFunction_of_le (E : BorderedDiscExhaustion X)
    (P : ParabolicLimit E) (G : ℂ → ℂ)
    (hG : IsNormalizedRiemannMapOn G (Set.range P.h) 0)
    {m N : ℕ} (hNm : N ≤ m) {q : X} (hqN : q ∈ E.U N) (hqne : P.h q ≠ 0) :
    ‖G (P.h q)‖ ≤ ‖E.stageFunction m q‖ := by
  let u : X → ℂ := fun x => G (P.h x)
  have huMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u := mdifferentiable_comp_riemannMap E P G hG
  have hubound : ∀ x : X, ‖u x‖ ≤ 1 := norm_comp_riemannMap_le_one E P G hG
  have hu0 : u E.basepoint = 0 := comp_riemannMap_base E P G hG
  have hq_cl : q ∈ closure (E.U m) := subset_closure (E.monotone hNm hqN)
  let d := E.stageData (m + 1)
  have hq_d : q ∈ d.U := by
    rw [E.stageData_U (m + 1)]
    exact E.nested m hq_cl
  have hq_ne_p : q ≠ E.basepoint := by
    intro h
    apply hqne
    rw [h]
    exact P.base_zero
  have hxp : (⟨q, hq_d⟩ : ↥d.U) ≠ ⟨d.p, d.p_mem⟩ := by
    intro h
    apply hq_ne_p
    have := congrArg Subtype.val h
    simpa [d, E.stageData_p (m + 1)] using this
  have hup : u ((⟨d.p, d.p_mem⟩ : ↥d.U) : X) = 0 := by
    have hp_eq : ((⟨d.p, d.p_mem⟩ : ↥d.U) : X) = E.basepoint := by
      simp [d, E.stageData_p (m + 1)]
    rw [hp_eq, hu0]
  have hle := norm_le_of_pullback huMD hubound d (stageEmbedding E m)
    (stageEmbedding_p E m) hup hq_d
  have hnorm : ‖((stageEmbedding E m ⟨q, hq_d⟩ : ↥unitDiscOpens) : ℂ)‖ =
      ‖E.stageFunction m q‖ := by
    rw [stageEmbedding_norm E m hxp,
      E.stageFunction_eq_normalizedFactor hq_cl, d.normalizedFactor_norm hxp]
  simpa [u, hnorm] using hle

private lemma eventually_norm_comp_le_stageFunction (E : BorderedDiscExhaustion X)
    (P : ParabolicLimit E) (G : ℂ → ℂ)
    (hG : IsNormalizedRiemannMapOn G (Set.range P.h) 0)
    {q : X} (hqne : P.h q ≠ 0) :
    ∀ᶠ n in atTop, ‖G (P.h q)‖ ≤ ‖E.stageFunction (P.φ n) q‖ := by
  obtain ⟨N, hqN⟩ := E.covering q
  have hevN : ∀ᶠ n in atTop, N ≤ P.φ n :=
    P.strictMono.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)
  filter_upwards [hevN] with n hn
  exact norm_comp_le_stageFunction_of_le E P G hG hn hqN hqne

/-- **Parabolic C2 reduction.** If the exhaustion has a `ParabolicLimit` and the conformal radii
tend to `0`, then the surface is biholomorphic to `ℂ`. -/
theorem exists_parabolic_coordinate_of_limit (E : BorderedDiscExhaustion X)
    (P : ParabolicLimit E)
    (hcollapse : Tendsto (fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0)) :
    ∃ U : Opens ℂ, Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω) := by
  classical
  let Ω : Set ℂ := Set.range P.h
  have hne : ∀ x : X, ¬ EventuallyConst P.h (𝓝 x) :=
    E.not_eventuallyConst_of_deriv_ne_zero P.mdifferentiable P.deriv_ne_zero
  have hΩopen : IsOpen Ω :=
    (isOpenMap_of_forall_not_eventuallyConst P.mdifferentiable hne).isOpen_range
  have h0mem : (0 : ℂ) ∈ Ω := ⟨E.basepoint, P.base_zero⟩
  by_cases hsurj : Function.Surjective P.h
  · obtain ⟨F, _⟩ := exists_diffeomorph_onto_complex P.mdifferentiable P.injective hsurj hne
    exact ⟨⊤, ⟨F⟩⟩
  · exfalso
    have hΩne : Ω ≠ Set.univ := by
      intro h
      apply hsurj
      intro z
      have : z ∈ Ω := by simp [h]
      exact this
    obtain ⟨G, hG, _⟩ :=
      TauCeti.riemannMapping_normalized hΩopen P.image_simplyConnected hΩne h0mem
    obtain ⟨q, hqne⟩ : ∃ q : X, P.h q ≠ 0 := by
      by_contra h
      have hall : ∀ x : X, P.h x = 0 := by
        intro x
        by_contra hx
        exact h ⟨x, hx⟩
      apply P.deriv_ne_zero
      have hzero : (fun z => P.h (E.chart.symm z)) = fun _ => 0 := by
        funext z
        exact hall _
      rw [hzero, deriv_const]
    have hbound := eventually_norm_comp_le_stageFunction E P G hG hqne
    have hlim : Tendsto (fun n => ‖E.stageFunction (P.φ n) q‖) atTop (𝓝 0) := by
      simpa using (tendsto_stageFunction_subseq_zero E P hcollapse q).norm
    have huq0 : G (P.h q) = 0 := by
      have hle0 : ‖G (P.h q)‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
    have hG0 : G 0 = 0 := hG.map_base
    exact hqne (hG.injOn ⟨q, rfl⟩ h0mem (by simpa [hG0] using huq0))

/-- **C2 conditional theorem.** For a bordered-disc exhaustion of a Riemann surface, either a
positive lower bound on the conformal radii (non-parabolic case) or a `ParabolicLimit` together
with collapsing conformal radii (parabolic case) yields a holomorphic coordinate on an open
subset of `ℂ`. -/
theorem exists_coordinate_of_exhaustion (E : BorderedDiscExhaustion X)
    (h : (∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E.tailDerivative n) ∨
      (∃ P : ParabolicLimit E,
        Tendsto (fun n => E.tailDerivative (P.φ n)) atTop (𝓝 0))) :
    ∃ U : Opens ℂ, Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω) := by
  rcases h with ⟨δ, hδ, hle⟩ | ⟨P, h0⟩
  · exact E.exists_nonparabolic_diffeomorph ⟨δ, hδ, hle⟩
  · exact E.exists_parabolic_coordinate_of_limit P h0

/-- **C2 dichotomy.** For a simply connected surface equipped with a bordered-disc exhaustion,
there is a biholomorphism onto an open subset of `ℂ`, according as the conformal radii admit a
positive lower bound or not. -/
theorem exists_coordinate_of_exhaustion_dichotomy (E : BorderedDiscExhaustion X)
    [SimplyConnectedSpace X] :
    ∃ U : Opens ℂ, Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω) := by
  by_cases hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E.tailDerivative n
  · exact E.exists_nonparabolic_diffeomorph hpos
  · obtain ⟨P, hP⟩ := E.exists_parabolicLimit_of_not_lowerBound hpos
    exact E.exists_parabolic_coordinate_of_limit P hP

end BorderedDiscExhaustion

end TauCeti.RiemannSurface

end

end
