/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitEmbedding
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Injectivity of the non-parabolic limit (C2)

The locally uniform limit `g` of the cutoff Green factors is injective in the non-parabolic case.
The proof restricts to a fixed stage `U N` containing two candidate points, pulls back along the C1
biholomorphism `U N ≃ 𝔻`, and applies Hurwitz's theorem on the disc.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X] (E : BorderedDiscExhaustion X)

omit [T2Space X] [SecondCountableTopology X] in
/-- The union of the exhausting stages is the whole surface, so the surface is preconnected. -/
theorem preconnectedSpace_of_exhaustion (E : BorderedDiscExhaustion X) : PreconnectedSpace X := by
  rw [preconnectedSpace_iff_univ]
  have hUnion : (⋃ n, E.U n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := E.covering x
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  rw [← hUnion]
  refine isPreconnected_iUnion
    ⟨E.basepoint, Set.mem_iInter.mpr fun n => E.basepoint_mem_stage n⟩ ?_
  intro n
  exact (E.isBordered n).isPreconnected

omit [T2Space X] [SecondCountableTopology X] in
/-- A holomorphic limit with nonzero derivative at the base point is nowhere locally constant. -/
theorem not_eventuallyConst_of_deriv_ne_zero {g : X → ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hderiv : deriv (fun z => g (E.chart.symm z)) (E.chart E.basepoint) ≠ 0) :
    ∀ x : X, ¬ EventuallyConst g (𝓝 x) := by
  have hpre : PreconnectedSpace X := E.preconnectedSpace_of_exhaustion
  have hne_p : ¬ EventuallyConst g (𝓝 E.basepoint) := by
    intro hconst
    obtain ⟨v, hv⟩ := hconst.eventuallyEq_const
    have hchart_tend : Tendsto E.chart.symm (𝓝 (E.chart E.basepoint)) (𝓝 E.basepoint) :=
      E.chart.tendsto_symm E.basepoint_mem_source
    have hcomp : (fun z => g (E.chart.symm z)) =ᶠ[𝓝 (E.chart E.basepoint)]
        fun _ => v := by
      have h := hv.comp_tendsto hchart_tend
      simpa [Function.comp_def] using h
    have h0 : deriv (fun z => g (E.chart.symm z)) (E.chart E.basepoint) = 0 := by
      rw [hcomp.deriv_eq, deriv_const]
    exact hderiv h0
  intro x hx
  apply hne_p
  have hconst : ∀ y, g y = g x := fun y => apply_eq_of_eventuallyConst hg hx y
  exact eventuallyConst_iff_exists_eventuallyEq.2
    ⟨g x, Filter.Eventually.of_forall fun y => hconst y⟩

omit [T2Space X] [SecondCountableTopology X] in
/-- A holomorphic function which is constant on a neighbourhood of the base point is constant on a
stage, contradicting `hne`. -/
theorem false_of_pullback_const {g : X → ℂ} (hne : ∀ x, ¬ EventuallyConst g (𝓝 x))
    {N : ℕ} (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    (hGF : ∀ z : ↥(E.stageData N).U,
      g (chartPullback E N F (F z).val) = g z.val)
    {v : ℂ} (hv : ∀ w ∈ (unitDiscOpens : Set ℂ), g (chartPullback E N F w) = v) : False := by
  let d := E.stageData N
  have hp_d : E.basepoint ∈ d.U := by
    rw [E.stageData_U N]
    exact E.basepoint_mem_stage N
  have hconst_dU : ∀ z : ↥d.U, g z.val = v := by
    intro z
    rw [← hGF z]
    exact hv (F z).val (F z).property
  apply hne E.basepoint
  refine eventuallyConst_iff_exists_eventuallyEq.2 ⟨v, ?_⟩
  filter_upwards [d.isOpen.mem_nhds hp_d] with z hz
  exact hconst_dU ⟨z, hz⟩

omit [T2Space X] [SecondCountableTopology X] in
/-- Injectivity of the pullback of `g` to the unit disc implies injectivity of `g` on the stage. -/
theorem eq_of_pullback_injOn {g : X → ℂ} {N : ℕ}
    (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥(E.stageData N).U ↥unitDiscOpens ω)
    (hGF : ∀ z : ↥(E.stageData N).U,
      g (chartPullback E N F (F z).val) = g z.val)
    (hGinj : Set.InjOn (fun w => g (chartPullback E N F w)) (unitDiscOpens : Set ℂ))
    {x y : X} (hx : x ∈ (E.stageData N).U) (hy : y ∈ (E.stageData N).U)
    (hxy : g x = g y) : x = y := by
  have hwx : (F ⟨x, hx⟩).val ∈ (unitDiscOpens : Set ℂ) := (F ⟨x, hx⟩).property
  have hwy : (F ⟨y, hy⟩).val ∈ (unitDiscOpens : Set ℂ) := (F ⟨y, hy⟩).property
  have hG_eq : g (chartPullback E N F (F ⟨x, hx⟩).val) =
      g (chartPullback E N F (F ⟨y, hy⟩).val) := by
    rw [hGF ⟨x, hx⟩, hGF ⟨y, hy⟩, hxy]
  have hw_eq : (F ⟨x, hx⟩).val = (F ⟨y, hy⟩).val := hGinj hwx hwy hG_eq
  have hF_eq : F ⟨x, hx⟩ = F ⟨y, hy⟩ := Subtype.ext hw_eq
  have hsub_eq : (⟨x, hx⟩ : ↥(E.stageData N).U) = ⟨y, hy⟩ :=
    (F.toEquiv).injective hF_eq
  exact congrArg Subtype.val hsub_eq

/-- In the non-parabolic case, the locally uniform limit of the cutoff Green factors is
injective. -/
theorem injective_of_nonparabolic_limit {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : X → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => E.stageFunction (φ n)) g atTop Set.univ)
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
  have hconvH : TendstoLocallyUniformlyOn (fun n => stageFunctionPullback E (φ n) N F) G
      atTop (unitDiscOpens : Set ℂ) :=
    tendsto_stageFunctionPullback E hconv N F
  have hevN : ∀ᶠ n in atTop, N ≤ φ n :=
    hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)
  have hF_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (stageFunctionPullback E (φ n) N F) (unitDiscOpens : Set ℂ) := by
    filter_upwards [hevN] with n hn
    exact differentiableOn_stageFunctionPullback E hn F
  have hF_inj_ev : ∀ᶠ n in atTop,
      Set.InjOn (stageFunctionPullback E (φ n) N F) (unitDiscOpens : Set ℂ) := by
    filter_upwards [hevN] with n hn
    exact stageFunctionPullback_injOn E hn F
  have hF_inj : ∃ᶠ n in atTop,
      Set.InjOn (stageFunctionPullback E (φ n) N F) (unitDiscOpens : Set ℂ) :=
    hF_inj_ev.frequently
  have hpreconn : IsPreconnected (unitDiscOpens : Set ℂ) := by
    simpa [unitDiscOpens] using Metric.isPreconnected_ball (x := (0 : ℂ)) (r := 1)
  rcases TauCeti.hurwitz_injOn unitDiscOpens.isOpen hpreconn hF_diff hconvH hF_inj with
    hGinj | ⟨v, hv⟩
  · exact eq_of_pullback_injOn E F hGF hGinj (by rw [hdU]; exact hxN)
      (by rw [hdU]; exact hyN) hxy
  · exact false_of_pullback_const E hne F hGF hv |>.elim

end BorderedDiscExhaustion

end TauCeti.RiemannSurface

end

end
