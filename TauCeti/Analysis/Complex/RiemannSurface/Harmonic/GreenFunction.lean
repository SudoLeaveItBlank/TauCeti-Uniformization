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
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Convergence
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenMajorant

/-!
# The Green function of a relatively compact domain on a Riemann surface

This file develops the global Green function of an open preconnected domain `U` with compact
closure and local barriers on its frontier, with a prescribed pole `e.symm c` in a coordinate ball
`coordBall e c R ⊆ U`.

The construction first produces a global continuous superharmonic majorant with a logarithmic pole
at `e.symm c`, by gluing the coordinate Green kernel inside a small coordinate ball with a scaled
approximate Green function outside. This supplies the uniform upper bound needed to pass the
monotone approximate Green solutions to their limit: the monotone increasing family is bounded
above by the majorant, so Harnack convergence on compact subsets produces a harmonic limit.

## Main declarations

* `TauCeti.RiemannSurface.greenPoleModel`: the local pole `-(2π)⁻¹ log ‖e x - c‖`.
* `TauCeti.RiemannSurface.greenAnnulusValue`: the normalizing inner boundary value
  `(2π)⁻¹ (-log r + log R)`.
* `TauCeti.RiemannSurface.greenMajorant`: a global continuous superharmonic majorant with a
  logarithmic pole at `e.symm c` and zero values on `frontier U`.
* `TauCeti.RiemannSurface.greenFunction`: the Green function of `U` with pole `e.symm c`.
* `TauCeti.RiemannSurface.SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg`: comparison
  principle between a subharmonic and a superharmonic function on a surface.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology
open InnerProductSpace
open MeasureTheory

open scoped ContDiff Manifold

namespace TauCeti

/-- A planar subharmonic function and the negative of a planar superharmonic function, both
continuous on a closed ball, whose difference is bounded above on the boundary sphere by its value
at the centre, have constant difference on that sphere. -/
private lemma sub_eq_of_mem_sphere_planar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]
    {u w : E → ℝ} {c : E} {r : ℝ} (hr : 0 < r)
    (hu : SubharmonicOn u (Metric.ball c r)) (huc : ContinuousOn u (Metric.closedBall c r))
    (hw : SubharmonicOn (-w) (Metric.ball c r)) (hwc : ContinuousOn w (Metric.closedBall c r))
    (hle : ∀ x ∈ Metric.sphere c r, u x - w x ≤ u c - w c) :
    ∀ x ∈ Metric.sphere c r, u x - w x = u c - w c := by
  obtain ⟨H₁, hH₁, hH₁c, hH₁u⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (huc.mono Metric.sphere_subset_closedBall)
  obtain ⟨H₂, hH₂, hH₂c, hH₂w⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hwc.neg.mono Metric.sphere_subset_closedBall)
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hH : ∀ x ∈ Metric.sphere c r, (H₁ + H₂) x = u x - w x := fun x hx => by
    rw [Pi.add_apply, hH₁u hx, hH₂w hx, Pi.neg_apply, sub_eq_add_neg]
  have hHle : ∀ x ∈ Metric.closedBall c r, (H₁ + H₂) x ≤ u c - w c :=
    (hH₁.add hH₂).subharmonicOn.le_of_le_sphere (hH₁c.add hH₂c) (harmonicOnNhd_const _)
      continuousOn_const fun x hx => (hH x hx).trans_le (hle x hx)
  have hHc : u c - w c ≤ (H₁ + H₂) c := by
    have h₁ := hu.le_of_le_sphere huc hH₁ hH₁c (fun x hx => (hH₁u hx).ge) c hc
    have h₂ := hw.le_of_le_sphere hwc.neg hH₂ hH₂c (fun x hx => (hH₂w hx).ge) c hc
    rw [Pi.neg_apply] at h₂
    rw [Pi.add_apply]
    linarith
  have hconst := (eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen Metric.isOpen_ball
    (Metric.mem_ball_self hr) (convex_ball c r).isPreconnected (hH₁.add hH₂)
    (isMaxOn_iff.2 fun x hx =>
      (hHle x (Metric.ball_subset_closedBall hx)).trans hHc)).of_subset_closure
    (hH₁c.add hH₂c) continuousOn_const Metric.ball_subset_closedBall
    (closure_ball c hr.ne').ge
  intro x hx
  rw [← hH x hx, hconst (Metric.sphere_subset_closedBall hx), Function.const_apply]
  exact le_antisymm (hHle c hc) hHc

end TauCeti

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Around a point of an open set there is a coordinate chart and an open coordinate ball whose
image lies in the chart target and whose inverse image lies in the open set. -/
private theorem exists_chart_ball_nhds [IsManifold 𝓘(ℂ) 1 X] {U : Set X}
    (hU : IsOpen U) {y : X} (hy : y ∈ U) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ), e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ y ∈ e.source ∧
      0 < r ∧ Metric.ball (e y) r ⊆ e.target ∧ e.symm '' Metric.ball (e y) r ⊆ U := by
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ y
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas y
  have hy_src : y ∈ e.source := mem_chart_source ℂ y
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e y) := by
    have hcont : ContinuousAt e.symm (e y) := e.symm.continuousAt (e.map_source hy_src)
    exact hcont.preimage_mem_nhds (by simpa only [e.left_inv hy_src] using hU.mem_nhds hy)
  have htar : e.target ∈ 𝓝 (e y) := e.open_target.mem_nhds (e.map_source hy_src)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre htar)
  refine ⟨e, r, he, hy_src, hr, fun z hz => (hball hz).2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hball hz).1

/-- **Comparison principle between a subharmonic and a superharmonic function on a Riemann
surface.** If `U` is a preconnected open subset with compact closure and nonempty frontier, `u` is
subharmonic and `w` is superharmonic on `U`, both continuous on `closure U`, and `u ≤ w` on
`frontier U`, then `u ≤ w` on `closure U`. -/
theorem SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} (hU : IsOpen U) (hUpre : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {u w : X → ℝ} (hu : SubharmonicOn u U)
    (huc : ContinuousOn u (closure U)) (hw : SubharmonicOn (-w) U)
    (hwc : ContinuousOn w (closure U))
    (hle : ∀ x ∈ frontier U, u x ≤ w x) :
    ∀ x ∈ closure U, u x ≤ w x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀cl, hx₀lt⟩ := hnot
  have hfc : ContinuousOn (fun y => u y - w y) (closure U) := huc.sub hwc
  obtain ⟨z, hzcl, hzmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀cl⟩ hfc
  have hpos : 0 < u z - w z := (sub_pos.2 hx₀lt).trans_le (hzmax hx₀cl)
  set S : Set X := closure U ∩ (fun y => u y - w y) ⁻¹' {u z - w z}
  have hSU : S ⊆ U := fun y ⟨hyc, hy⟩ => by
    by_contra hyU
    have hfront : y ∈ frontier U := hU.frontier_eq ▸ ⟨hyc, hyU⟩
    have hle' := hle y hfront
    simp only [mem_preimage, mem_singleton_iff] at hy
    linarith
  have hSc : IsClosed S :=
    hfc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have hyU : y ∈ U := hSU hy
    have hy_eq : u y - w y = u z - w z := hy.2
    obtain ⟨e, r, he, hy_src, hr, hball, hclU⟩ := exists_chart_ball_nhds hU hyU
    let B : Set X := e.symm '' Metric.ball (e y) r
    have hBopen : IsOpen B :=
      e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hball
    have hBsrc : B ⊆ e.source := by
      rintro _ ⟨v, hv, rfl⟩
      exact e.map_target (hball hv)
    have hBsub : B ⊆ U := by
      rintro _ ⟨v, hv, rfl⟩
      exact hclU ⟨v, hv, rfl⟩
    have hBimg : e '' B = Metric.ball (e y) r := by
      ext v
      constructor
      · rintro ⟨x, ⟨v', hv', rfl⟩, rfl⟩
        simpa only [e.right_inv (hball hv')] using hv'
      · intro hv
        exact ⟨e.symm v, ⟨v, hv, rfl⟩, e.right_inv (hball hv)⟩
    have huB : SubharmonicOn u B := hu.mono hBsub
    have hnegwB : SubharmonicOn (-w) B := hw.mono hBsub
    have hu' : TauCeti.SubharmonicOn (u ∘ e.symm) (Metric.ball (e y) r) := by
      have := (subharmonicOn_iff_of_mem_maximalAtlas (u := u) he hBopen hBsrc).1 huB
      rwa [hBimg] at this
    have hwneg' : TauCeti.SubharmonicOn (-(w ∘ e.symm)) (Metric.ball (e y) r) := by
      have h := (subharmonicOn_iff_of_mem_maximalAtlas (u := -w) he hBopen hBsrc).1 hnegwB
      rwa [hBimg] at h
    have hyB : y ∈ B := ⟨e y, Metric.mem_ball_self hr, e.left_inv hy_src⟩
    have hBnh : B ∈ 𝓝 y := hBopen.mem_nhds hyB
    have hBS : B ⊆ S := by
      intro x hx
      have hx_src : x ∈ e.source := hBsrc hx
      have hxU : x ∈ U := hBsub hx
      have hxcl : x ∈ closure U := subset_closure hxU
      have hexx_mem : e x ∈ Metric.ball (e y) r := by
        rcases hx with ⟨v, hv, hve⟩
        have : e x = v := by rw [← hve, e.right_inv (hball hv)]
        simpa only [this] using hv
      let s : ℝ := dist (e x) (e y)
      have hs_lt : s < r := by
        have := Metric.mem_ball.mp hexx_mem
        simpa only [s, dist_comm] using this
      have hx_eq : e.symm (e x) = x := e.left_inv hx_src
      have hy_e : e.symm (e y) = y := e.left_inv hy_src
      by_cases hs0 : s = 0
      · have hex : e x = e y := by
          have : dist (e x) (e y) = 0 := hs0
          exact dist_eq_zero.mp this
        have hxy : x = y := by
          calc x = e.symm (e x) := hx_eq.symm
            _ = e.symm (e y) := by rw [hex]
            _ = y := hy_e
        exact hxy ▸ hy
      · have hspos : 0 < s := lt_of_le_of_ne dist_nonneg (Ne.symm hs0)
        have hclosed_sub : Metric.closedBall (e y) s ⊆ Metric.ball (e y) r := by
          intro v hv
          exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv) hs_lt)
        have hsymm_cl : ∀ v ∈ Metric.closedBall (e y) s, e.symm v ∈ U := fun v hv =>
          hclU ⟨v, hclosed_sub hv, rfl⟩
        have hu_s : TauCeti.SubharmonicOn (u ∘ e.symm) (Metric.ball (e y) s) :=
          hu'.mono (Metric.ball_subset_ball hs_lt.le)
        have hwneg_s : TauCeti.SubharmonicOn (-(w ∘ e.symm)) (Metric.ball (e y) s) :=
          hwneg'.mono (Metric.ball_subset_ball hs_lt.le)
        have hu_cl : ContinuousOn (u ∘ e.symm) (Metric.closedBall (e y) s) :=
          huc.comp (e.symm.continuousOn.mono (fun v hv => hball (hclosed_sub hv)))
            (fun v hv => subset_closure (hsymm_cl v hv))
        have hw_cl : ContinuousOn (w ∘ e.symm) (Metric.closedBall (e y) s) :=
          hwc.comp (e.symm.continuousOn.mono (fun v hv => hball (hclosed_sub hv)))
            (fun v hv => subset_closure (hsymm_cl v hv))
        have hle_s : ∀ v ∈ Metric.sphere (e y) s,
            (u ∘ e.symm) v - (w ∘ e.symm) v ≤
              (u ∘ e.symm) (e y) - (w ∘ e.symm) (e y) := by
          intro v hv
          have hvball : v ∈ Metric.ball (e y) r := hclosed_sub (Metric.sphere_subset_closedBall hv)
          have hvU : e.symm v ∈ U := hclU ⟨v, hvball, rfl⟩
          have hmax := hzmax (subset_closure hvU)
          have hcenter : (u ∘ e.symm) (e y) - (w ∘ e.symm) (e y) = u z - w z := by
            simp only [Function.comp_apply, hy_e, hy_eq]
          rw [hcenter]
          exact hmax
        have heq := sub_eq_of_mem_sphere_planar hspos hu_s hu_cl hwneg_s hw_cl hle_s
        have hex_mem_sphere : e x ∈ Metric.sphere (e y) s := by
          exact Metric.mem_sphere.mpr rfl
        have hval := heq (e x) hex_mem_sphere
        refine ⟨hxcl, ?_⟩
        simp only [mem_preimage, mem_singleton_iff]
        have hcomp := congrArg (fun t : ℝ => t) hval
        simp only [Function.comp_apply, hx_eq, hy_e] at hcomp
        rw [hcomp, hy_eq]
    exact Filter.mem_of_superset hBnh hBS
  have hUS : U ⊆ S := by
    intro x hxU
    by_contra hxS
    have hneS : (U ∩ S).Nonempty := ⟨z, hSU ⟨hzcl, rfl⟩, hzcl, rfl⟩
    have hneSc : (U ∩ Sᶜ).Nonempty := ⟨x, hxU, hxS⟩
    have hcov : U ⊆ S ∪ Sᶜ := fun v _ => by
      by_cases hv : v ∈ S
      · exact Or.inl hv
      · exact Or.inr (by simpa using hv)
    obtain ⟨y', _, hy'S, hy'Sc⟩ := hUpre S Sᶜ hSo hSc.isOpen_compl hcov hneS hneSc
    exact hy'Sc hy'S
  have hS_eq : S = U := Set.Subset.antisymm hSU hUS
  obtain ⟨q, hq⟩ := hne
  have hqcl : q ∈ closure U := frontier_subset_closure hq
  have htend : Tendsto (fun y => u y - w y) (𝓝[U] q) (𝓝 (u q - w q)) :=
    (hfc q hqcl).mono subset_closure
  have htendM : Tendsto (fun y => u y - w y) (𝓝[U] q) (𝓝 (u z - w z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : y ∈ S := hS_eq ▸ hy
    exact this.2.symm
  have hnebot : (𝓝[U] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have hqval : u q - w q = u z - w z := tendsto_nhds_unique' hnebot htend htendM
  have hle' := hle q hq
  linarith

/-! ### The logarithmic pole model and the normalized approximate Green solutions -/

/-- **Normalized approximate Green solution on an excised domain.** There is a continuous function
on the closure of `U \ closedBall_r`, harmonic on the punctured domain, equal to the normalized
inner value `greenAnnulusValue r R` on the inner sphere and to `0` on the outer frontier of `U`. -/
theorem exists_greenAnnulus_solution_normalized [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) :
    ∃ v : X → ℝ, ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c r)) ∧
      HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c r) ∧
      EqOn v (fun _ => greenAnnulusValue r R) (e.symm '' Metric.sphere c r) ∧
      EqOn v 0 (frontier U) := by
  obtain ⟨u, hucont, hharm, hinner, houter⟩ :=
    exists_greenAnnulus_solution hU hUpre he hr hR hball hcoord hKcomp hfront
  let v : X → ℝ := (2 * Real.pi)⁻¹ • u
  have hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c r)) := by
    exact hucont.const_smul ((2 * Real.pi)⁻¹ : ℝ)
  have hvharm : HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c r) := by
    exact hharm.const_smul (c := (2 * Real.pi)⁻¹)
  refine ⟨v, hvcont, hvharm, ?_, ?_⟩
  · intro x hx
    have h := hinner hx
    simp only [v, Pi.smul_apply, smul_eq_mul, greenAnnulusValue]
    rw [h]
  · intro x hx
    have h := houter hx
    simp only [Pi.zero_apply] at h
    simp [v, h]

/-- **Nonnegativity of the normalized approximate Green function.** -/
theorem greenAnnulus_solution_nonneg_normalized [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) (hKcomp : IsCompact (closure U))
    {v : X → ℝ}
    (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c r)))
    (hvharm : HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c r))
    (hvinner : EqOn v (fun _ => greenAnnulusValue r R) (e.symm '' Metric.sphere c r))
    (hvouter : EqOn v 0 (frontier U)) :
    ∀ x ∈ closure (U \ e.symm '' Metric.closedBall c r), 0 ≤ v x := by
  let u : X → ℝ := (2 * Real.pi) • v
  have hucont : ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)) := by
    exact hvcont.const_smul (2 * Real.pi)
  have hharm : HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r) := by
    exact hvharm.const_smul (c := (2 * Real.pi))
  have hinner : EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r) := by
    intro x hx
    have h := hvinner hx
    simp only [u, Pi.smul_apply, smul_eq_mul, greenAnnulusValue] at h ⊢
    rw [h]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  have houter : EqOn u 0 (frontier U) := by
    intro x hx
    have h := hvouter hx
    simp only [Pi.zero_apply] at h
    simp [u, h]
  have hnonneg := greenAnnulus_solution_nonneg hU hUpre hr hR hball hcoord hKcomp
    hucont hharm hinner houter
  intro x hx
  have h := hnonneg x hx
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [u, Pi.smul_apply, smul_eq_mul] at h
  nlinarith

/-- **Positivity of the normalized approximate Green function.** -/
theorem greenAnnulus_solution_pos_normalized [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) (hKcomp : IsCompact (closure U))
    {v : X → ℝ}
    (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c r)))
    (hvharm : HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c r))
    (hvinner : EqOn v (fun _ => greenAnnulusValue r R) (e.symm '' Metric.sphere c r))
    (hvouter : EqOn v 0 (frontier U)) :
    ∀ x ∈ U \ e.symm '' Metric.closedBall c r, 0 < v x := by
  let u : X → ℝ := (2 * Real.pi) • v
  have hucont : ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)) := by
    exact hvcont.const_smul (2 * Real.pi)
  have hharm : HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r) := by
    exact hvharm.const_smul (c := (2 * Real.pi))
  have hinner : EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r) := by
    intro x hx
    have h := hvinner hx
    simp only [u, Pi.smul_apply, smul_eq_mul, greenAnnulusValue] at h ⊢
    rw [h]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  have houter : EqOn u 0 (frontier U) := by
    intro x hx
    have h := hvouter hx
    simp only [Pi.zero_apply] at h
    simp [u, h]
  have hpos := greenAnnulus_solution_pos hU hUpre hr hR hball hcoord hKcomp
    hucont hharm hinner houter
  intro x hx
  have h := hpos x hx
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [u, Pi.smul_apply, smul_eq_mul] at h
  nlinarith

/-- **Normalized monotonicity of the approximate Green functions.** -/
theorem greenAnnulus_solution_monotone_normalized [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r₁ r₂ R : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    (hR : r₁ < R) (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U)) {v₁ v₂ : X → ℝ}
    (hv₁cont : ContinuousOn v₁ (closure (U \ e.symm '' Metric.closedBall c r₁)))
    (hv₁harm : HarmonicOnNhd v₁ (U \ e.symm '' Metric.closedBall c r₁))
    (hv₁inner : EqOn v₁ (fun _ => greenAnnulusValue r₁ R) (e.symm '' Metric.sphere c r₁))
    (hv₁outer : EqOn v₁ 0 (frontier U))
    (hv₂cont : ContinuousOn v₂ (closure (U \ e.symm '' Metric.closedBall c r₂)))
    (hv₂harm : HarmonicOnNhd v₂ (U \ e.symm '' Metric.closedBall c r₂))
    (hv₂inner : EqOn v₂ (fun _ => greenAnnulusValue r₂ R) (e.symm '' Metric.sphere c r₂))
    (hv₂outer : EqOn v₂ 0 (frontier U)) :
    ∀ x ∈ U \ e.symm '' Metric.closedBall c r₁, v₁ x ≤ v₂ x := by
  let u₁ : X → ℝ := (2 * Real.pi) • v₁
  let u₂ : X → ℝ := (2 * Real.pi) • v₂
  have hu₁cont : ContinuousOn u₁ (closure (U \ e.symm '' Metric.closedBall c r₁)) := by
    exact hv₁cont.const_smul (2 * Real.pi)
  have hu₁harm : HarmonicOnNhd u₁ (U \ e.symm '' Metric.closedBall c r₁) := by
    exact hv₁harm.const_smul (c := (2 * Real.pi))
  have hu₁inner : EqOn u₁ (fun _ => -Real.log r₁ + Real.log R) (e.symm '' Metric.sphere c r₁) := by
    intro x hx
    have h := hv₁inner hx
    simp only [u₁, Pi.smul_apply, smul_eq_mul, greenAnnulusValue] at h ⊢
    rw [h]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  have hu₁outer : EqOn u₁ 0 (frontier U) := by
    intro x hx
    have h := hv₁outer hx
    simp only [Pi.zero_apply] at h
    simp [u₁, h]
  have hu₂cont : ContinuousOn u₂ (closure (U \ e.symm '' Metric.closedBall c r₂)) := by
    exact hv₂cont.const_smul (2 * Real.pi)
  have hu₂harm : HarmonicOnNhd u₂ (U \ e.symm '' Metric.closedBall c r₂) := by
    exact hv₂harm.const_smul (c := (2 * Real.pi))
  have hu₂inner : EqOn u₂ (fun _ => -Real.log r₂ + Real.log R) (e.symm '' Metric.sphere c r₂) := by
    intro x hx
    have h := hv₂inner hx
    simp only [u₂, Pi.smul_apply, smul_eq_mul, greenAnnulusValue] at h ⊢
    rw [h]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  have hu₂outer : EqOn u₂ 0 (frontier U) := by
    intro x hx
    have h := hv₂outer hx
    simp only [Pi.zero_apply] at h
    simp [u₂, h]
  have hmono := greenAnnulus_solution_monotone hU hUpre he hr₂ hr₂₁ hR hball hcoord hKcomp
    hu₁cont hu₁harm hu₁inner hu₁outer hu₂cont hu₂harm hu₂inner hu₂outer
  intro x hx
  have h := hmono x hx
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [u₁, u₂, Pi.smul_apply, smul_eq_mul] at h
  nlinarith

/-- **Normalized radial lower bound.** On a coordinate annulus, the normalized approximate Green
function dominates the coordinate Green kernel of the ambient chart ball. -/
theorem greenKernelCoord_center_le_of_greenAnnulus [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U)) {v : X → ℝ}
    (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c r)))
    (hvharm : HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c r))
    (hvinner : EqOn v (fun _ => greenAnnulusValue r R) (e.symm '' Metric.sphere c r))
    (hvouter : EqOn v 0 (frontier U)) :
    ∀ x ∈ coordBall e c R \ e.symm '' Metric.closedBall c r,
      greenKernelCoord e c R c x ≤ v x := by
  let u : X → ℝ := (2 * Real.pi) • v
  have hucont : ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)) := by
    exact hvcont.const_smul (2 * Real.pi)
  have hharm : HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r) := by
    exact hvharm.const_smul (c := (2 * Real.pi))
  have hinner : EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r) := by
    intro x hx
    have h := hvinner hx
    simp only [u, Pi.smul_apply, smul_eq_mul, greenAnnulusValue] at h ⊢
    rw [h]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
  have houter : EqOn u 0 (frontier U) := by
    intro x hx
    have h := hvouter hx
    simp only [Pi.zero_apply] at h
    simp [u, h]
  have hrad := radial_le_of_greenAnnulus_solution hU hUpre he hr hR hball hcoord hKcomp
    hucont hharm hinner houter
  intro x hx
  have hradx := hrad x hx
  have hxR : x ∈ coordBall e c R := hx.1
  have hxsrc : x ∈ e.source := by
    rcases hxR with ⟨z, hz, rfl⟩
    exact e.map_target (hball (Metric.ball_subset_closedBall hz))
  have hxne : x ≠ e.symm c := by
    intro h
    have hpK : e.symm c ∈ e.symm '' Metric.closedBall c r :=
      ⟨c, Metric.mem_closedBall_self hr.le, rfl⟩
    exact hx.2 (h ▸ hpK)
  have hRpos : 0 < R := hr.trans hR
  have hc : e (e.symm c) = c := e.right_inv (hball (Metric.mem_closedBall_self hRpos.le))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : (2 * Real.pi)⁻¹ * (-Real.log ‖e x - c‖ + Real.log R) ≤ v x := by
    have h2 := hradx
    simp only [u, Pi.smul_apply, smul_eq_mul] at h2
    rw [hc] at h2
    rw [inv_mul_le_iff₀ hpi]
    linarith
  have hformula := greenKernelCoord_center_eq hRpos hxsrc hxne
  rw [hformula, greenPoleModel]
  convert hdiv using 2
  ring

/-! ### The global superharmonic majorant with a logarithmic pole -/


/-- Harmonicity is invariant under changing a function on an open set. -/
theorem harmonicOnNhd_congr_apply {f g : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hfg : EqOn f g U) (hf : HarmonicOnNhd f U) : HarmonicOnNhd g U := by
  rw [harmonicOnNhd_def] at hf ⊢
  intro x hx
  refine (hf x hx).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (hfg hy).symm

/-- **Radial comparison on a coordinate annulus.** For a normalized approximate Green solution
`v` on `U \ closedBall_r` with `0 < r < R`, the function `1 - v / c_r` is bounded below on the outer
sphere `S_R` by a positive constant `δ`, and dominates `δ` times the normalized radial harmonic
function `(log ‖e x - c‖ - log r) / log (R / r)` on the coordinate annulus. -/
private theorem exists_radial_comparison [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U) (hKcomp : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {v : X → ℝ}
    (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c r)))
    (hvharm : HarmonicOnNhd v (U \ e.symm '' Metric.closedBall c r))
    (hvinner : EqOn v (fun _ => greenAnnulusValue r R) (e.symm '' Metric.sphere c r))
    (hvouter : EqOn v 0 (frontier U)) :
    ∃ δ > 0, ∀ x ∈ coordBall e c R \ e.symm '' Metric.closedBall c r,
      δ * ((Real.log ‖e x - c‖ - Real.log r) / Real.log (R / r)) ≤
        1 - v x / greenAnnulusValue r R := by
  let K : Set X := e.symm '' Metric.closedBall c r
  let A : Set X := U \ K
  let E : Set X := coordBall e c R \ K
  let c₀ : ℝ := greenAnnulusValue r R
  have hRpos : 0 < R := hr.trans hR
  have hc₀pos : 0 < c₀ := greenAnnulusValue_pos hr hR
  have hcoord_open : coordBall e c R ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hAopen : IsOpen A := hU.sdiff hKclosed
  have hApre : IsPreconnected A :=
    isPreconnected_sdiff_coordBall_closedBall hUpre hr hR hball hcoord_open
  have hKclosure : IsCompact (closure A) :=
    hKcomp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  obtain ⟨z₀, hz₀⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r)).mpr hr.le
  have hneA : (frontier A).Nonempty :=
    ⟨e.symm z₀, inner_sphere_mem_frontier_excised hU hr hR hball hcoord_open hz₀⟩
  -- Upper bound `v ≤ c₀` on the closure of `A`.
  have hvle : ∀ x ∈ closure A, v x ≤ c₀ := by
    refine SubharmonicOn.le_of_le_frontier hAopen hApre hKclosure hneA
      hvharm.subharmonicOn hvcont (harmonicOnNhd_const c₀) continuousOn_const ?_
    intro x hx
    rcases frontier_excised_subset hU hR hball hx with hxinner | hxouter
    · rw [hvinner hxinner]
    · rw [hvouter hxouter]
      exact hc₀pos.le
  -- `v < c₀` on the outer sphere `S_R`.
  have hSsub : e.symm '' Metric.sphere c R ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    have hzT : z ∈ e.target := hball (Metric.sphere_subset_closedBall hz)
    have hxU : e.symm z ∈ U := hcoord ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
    refine ⟨hxU, ?_⟩
    rintro ⟨w, hw, hwe⟩
    have hwT : w ∈ e.target := hrc hw
    have hzw : z = w := by
      have := congrArg e hwe
      simpa only [e.right_inv hzT, e.right_inv hwT] using this.symm
    have hle : dist z c ≤ r := by
      rw [hzw]
      exact Metric.mem_closedBall.mp hw
    have hR' : dist z c = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [hR'] at hle
    linarith
  have hSlt : ∀ x ∈ e.symm '' Metric.sphere c R, v x < c₀ := by
    intro x hx
    have hxA : x ∈ A := hSsub hx
    have hxcl : x ∈ closure A := subset_closure hxA
    have hle := hvle x hxcl
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmax : IsMaxOn v A x := fun y hy => by
      rw [heq]
      exact hvle y (subset_closure hy)
    have hconst := hvharm.subharmonicOn.eqOn_const_of_isMaxOn hAopen hApre hxA hmax
    have hconst' : EqOn v (Function.const X c₀) A := by
      intro y hy
      rw [hconst hy, heq]
    obtain ⟨q, hq⟩ := hne
    have hKsubU : K ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact hcoord ⟨z, Metric.closedBall_subset_closedBall hR.le hz, rfl⟩
    have hqfrontA : q ∈ frontier A := frontier_subset_frontier_sdiff hU hKclosed hKsubU hq
    have hqclA : q ∈ closure A := frontier_subset_closure hqfrontA
    have hnebot : (𝓝[A] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hqclA
    have htendv : Tendsto v (𝓝[A] q) (𝓝 (v q)) := (hvcont q hqclA).mono subset_closure
    have htendc : Tendsto v (𝓝[A] q) (𝓝 c₀) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hconst' hy).symm
    have hvq : v q = c₀ := tendsto_nhds_unique' hnebot htendv htendc
    have hvq0 : v q = 0 := hvouter hq
    linarith
  -- Compactness of the outer sphere and the minimum `δ`.
  let S : Set X := e.symm '' Metric.sphere c R
  have hScompact : IsCompact S := by
    refine (isCompact_sphere c R).image_of_continuousOn ?_
    exact e.symm.continuousOn.mono (fun z hz =>
      hball (Metric.sphere_subset_closedBall hz))
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := c) (r := R)).mpr hRpos.le
    refine ⟨e.symm z, z, hz, rfl⟩
  let g : X → ℝ := fun x => 1 - v x / c₀
  have hgcont : ContinuousOn g S := by
    refine continuousOn_const.sub ?_
    have hsm : S ⊆ closure A := by
      intro x hx
      exact subset_closure (hSsub hx)
    exact (hvcont.mono hsm).div continuousOn_const (fun x _ => hc₀pos.ne')
  obtain ⟨xmin, hxmin, hmin⟩ := hScompact.exists_isMinOn hSne hgcont
  let δ : ℝ := g xmin
  have hδpos : 0 < δ := by
    have hlt := hSlt xmin hxmin
    dsimp only [δ, g]
    rw [sub_pos, div_lt_one hc₀pos]
    exact hlt
  have hδle : ∀ x ∈ S, δ ≤ g x := fun x hx => hmin hx
  refine ⟨δ, hδpos, ?_⟩
  -- The radial harmonic function and its comparison with `g` on `E`.
  let L : ℝ := Real.log (R / r)
  have hLpos : 0 < L := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hr]
    linarith
  let rad : X → ℝ := fun x => -Real.log ‖e x - e (e.symm c)‖ + Real.log R
  have hc : e (e.symm c) = c := e.right_inv (hball (Metric.mem_closedBall_self hRpos.le))
  have hrad_eq : ∀ x, rad x = -Real.log ‖e x - c‖ + Real.log R := by
    intro x
    simp only [rad, hc]
  let vann : X → ℝ := fun x => (Real.log ‖e x - c‖ - Real.log r) / L
  have hvann_eq : ∀ x, vann x = ((Real.log R - Real.log r) - rad x) / L := by
    intro x
    rw [hrad_eq]
    simp only [vann, L]
    ring
  have hrad_harm : HarmonicOnNhd rad E :=
    harmonicOnNhd_coord_radial he hr hR hball
  have hrad_cont : ContinuousOn rad (closure E) := continuousOn_coord_radial hr hR hball
  have hvann_harm : HarmonicOnNhd vann E := by
    have h1 : HarmonicOnNhd (fun x => ((Real.log R - Real.log r) - rad x) / L) E := by
      have hsub := (harmonicOnNhd_const (Real.log R - Real.log r)).sub hrad_harm
      have hsmul := hsub.const_smul (c := L⁻¹)
      refine harmonicOnNhd_congr_apply (isOpen_coordBall hball |>.sdiff hKclosed) ?_ hsmul
      intro x _
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    refine harmonicOnNhd_congr_apply (isOpen_coordBall hball |>.sdiff hKclosed) ?_ h1
    intro x _
    exact (hvann_eq x).symm
  have hvann_cont : ContinuousOn vann (closure E) := by
    have h1 : ContinuousOn (fun x => ((Real.log R - Real.log r) - rad x) / L) (closure E) := by
      refine (continuousOn_const.sub hrad_cont).div continuousOn_const (fun x _ => hLpos.ne')
    refine h1.congr ?_
    intro x _
    exact hvann_eq x
  have hg_harm : HarmonicOnNhd g E := by
    have hvE : HarmonicOnNhd v E := hvharm.mono (fun x hx => ⟨hcoord_open hx.1, hx.2⟩)
    have hdiv : HarmonicOnNhd (fun x => v x / c₀) E := by
      have := hvE.const_smul (c := c₀⁻¹)
      refine harmonicOnNhd_congr_apply (isOpen_coordBall hball |>.sdiff hKclosed) ?_ this
      intro x _
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    exact (harmonicOnNhd_const (1 : ℝ)).sub hdiv
  have hg_cont : ContinuousOn g (closure E) := by
    have hvEcont : ContinuousOn v (closure E) :=
      hvcont.mono (closure_mono (fun x hx => ⟨hcoord_open hx.1, hx.2⟩))
    exact continuousOn_const.sub (hvEcont.div continuousOn_const (fun x _ => hc₀pos.ne'))
  have hEopen : IsOpen E := (isOpen_coordBall hball).sdiff hKclosed
  have hEpre : IsPreconnected E := isPreconnected_coordAnnulus hr.le hR hball
  have hEK : IsCompact (closure E) := by
    have hbig : IsCompact (closure (coordBall e c R)) := by
      rw [closure_coordBall hRpos hball]
      exact (isCompact_closedBall c R).image_of_continuousOn (e.symm.continuousOn.mono hball)
    exact hbig.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have hEne : (frontier E).Nonempty :=
    ⟨e.symm z₀, inner_sphere_mem_frontier_excised (isOpen_coordBall hball) hr hR hball
      (subset_rfl : coordBall e c R ⊆ coordBall e c R) hz₀⟩
  have hfr : ∀ x ∈ frontier E, δ * vann x ≤ g x := by
    intro x hx
    rcases frontier_coordAnnulus_subset hr hR hball hx with hxout | hxinner
    · rcases hxout with ⟨z, hz, rfl⟩
      have hzT : z ∈ e.target := hball (Metric.sphere_subset_closedBall hz)
      have hzdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hvann1 : vann (e.symm z) = 1 := by
        simp only [vann, L, e.right_inv hzT, hzdist]
        have hlog : Real.log R - Real.log r = Real.log (R / r) := by
          rw [Real.log_div hRpos.ne' hr.ne']
        rw [hlog, div_self hLpos.ne']
      rw [hvann1, mul_one]
      exact hδle (e.symm z) ⟨z, hz, rfl⟩
    · rcases hxinner with ⟨z, hz, rfl⟩
      have hzT : z ∈ e.target :=
        hball ((Metric.closedBall_subset_closedBall hR.le) (Metric.sphere_subset_closedBall hz))
      have hzdist : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hvann0 : vann (e.symm z) = 0 := by
        simp only [vann, e.right_inv hzT, hzdist]
        rw [sub_self, zero_div]
      have hg0 : g (e.symm z) = 0 := by
        simp only [g]
        rw [hvinner ⟨z, hz, rfl⟩, div_self hc₀pos.ne', sub_self]
      rw [hvann0, mul_zero, hg0]
  have hcomp := SubharmonicOn.le_of_le_frontier hEopen hEpre hEK hEne
    (hvann_harm.const_smul (c := δ)).subharmonicOn (hvann_cont.const_smul (c := δ))
    hg_harm hg_cont hfr
  intro x hx
  have h := hcomp x (subset_closure hx)
  simpa only [Pi.smul_apply, smul_eq_mul] using h

private theorem subharmonicOn_neg_greenMajorant [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ}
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
        1 - v x / greenAnnulusValue ρ R) :
    SubharmonicOn (-(greenMajorant U e c ρ R M v)) (U \ {e.symm c}) := by
  classical
  rw [subharmonicOn_def]
  intro x hxV
  let φ : X → ℝ := greenMajorant U e c ρ R M v
  let Φ : X → ℝ := fun x => -φ x
  change SubharmonicAt Φ x
  let p : X := e.symm c
  let K : Set X := e.symm '' Metric.closedBall c ρ
  let A : Set X := U \ K
  let c₀ : ℝ := greenAnnulusValue ρ R
  have hrc : Metric.closedBall c ρ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hball
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall c ρ).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hAopen : IsOpen A := hU.sdiff hKclosed
  have hballρ : Metric.closedBall c ρ ⊆ e.target := hrc
  by_cases hxK : x ∈ K
  · rcases hxK with ⟨z, hz, rfl⟩
    have hx_ne : e.symm z ≠ p := by simpa [p] using hxV.2
    have hnle : ‖z - c‖ ≤ ρ := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    by_cases hlt : ‖z - c‖ < ρ
    · -- inside the open coordinate ball: `w = -M - g_ρ` is harmonic
      have hxball : e.symm z ∈ coordBall e c ρ := by
        refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
        simpa only [dist_eq_norm] using hlt
      have hgρ : HarmonicOnNhd (greenKernelCoord e c ρ c) (coordBall e c ρ \ {p}) := by
        refine greenKernelCoord_harmonicOnNhd he hρ hballρ ?_
        simpa only [sub_self, norm_zero] using hρ
      have hwB : HarmonicOnNhd Φ (coordBall e c ρ \ {p}) := by
        have h := ((harmonicOnNhd_const M).add hgρ).neg
        have hopen : IsOpen (coordBall e c ρ \ {p}) :=
          (isOpen_coordBall hballρ).sdiff isClosed_singleton
        refine harmonicOnNhd_congr_apply hopen ?_ h
        intro y hy
        have hyball : y ∈ coordBall e c ρ := hy.1
        have hval : φ y = M + greenKernelCoord e c ρ c y := by
          simp only [φ, greenMajorant, hyball, ↓reduceIte]
        simp only [Φ, hval, Pi.neg_apply, Pi.add_apply]
      exact ((subharmonicOn_def Φ _).1 hwB.subharmonicOn) (e.symm z) ⟨hxball, hx_ne⟩
    · -- on the inner sphere
      have hn_eq : ‖z - c‖ = ρ := le_antisymm hnle (le_of_not_gt hlt)
      have hz_sphere : z ∈ Metric.sphere c ρ :=
        Metric.mem_sphere.mpr (by simpa only [dist_eq_norm] using hn_eq)
      exact subharmonicAt_greenMajorant_sphere hU he hρ hρR hball hcoord hvcont hvharm
        hvinner hMpos hMratio hcomp hz_sphere
  · -- outside the closed coordinate ball `K`
    have hxA : x ∈ A := ⟨hxV.1, hxK⟩
    have hvA : HarmonicOnNhd v A := hvharm.mono (fun y hy => ⟨hy.1, hy.2⟩)
    have hφA : HarmonicOnNhd (fun y => (M / c₀) * v y) A := by
      have h := hvA.const_smul (c := M / c₀)
      refine harmonicOnNhd_congr_apply hAopen ?_ h
      intro y _
      simp only [Pi.smul_apply, smul_eq_mul]
    have hwA : HarmonicOnNhd Φ A := by
      have h := hφA.neg
      refine harmonicOnNhd_congr_apply hAopen ?_ h
      intro y hy
      have hy_notin : y ∉ coordBall e c ρ := by
        intro hball_y
        rcases hball_y with ⟨v, hv, hve⟩
        apply hy.2
        refine ⟨v, Metric.ball_subset_closedBall hv, hve⟩
      have hval : φ y = (M / c₀) * v y := by
        simp only [φ, greenMajorant, hy_notin, hy.1, ↓reduceIte, c₀]
      simp only [Φ, hval, Pi.neg_apply]
    exact ((subharmonicOn_def Φ _).1 hwA.subharmonicOn) x hxA

omit [ChartedSpace ℂ X] in
private theorem continuousAt_greenMajorant_of_mem_frontier [T2Space X] {U : Set X}
    (hU : IsOpen U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {ρ R M : ℝ} (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    {v : X → ℝ} (hvcont : ContinuousOn v (closure (U \ e.symm '' Metric.closedBall c ρ)))
    (hvouter : EqOn v 0 (frontier U)) {x : X} (hx : x ∈ frontier U) :
    ContinuousAt (greenMajorant U e c ρ R M v) x := by
  classical
  let K : Set X := e.symm '' Metric.closedBall c ρ
  let A : Set X := U \ K
  let c₀ : ℝ := greenAnnulusValue ρ R
  have hrc : Metric.closedBall c ρ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hball
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall c ρ).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hKsubU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord ⟨z, Metric.closedBall_subset_closedBall hρR.le hz, rfl⟩
  have hxU : x ∉ U := by
    have := hx.2
    rwa [hU.interior_eq] at this
  have hxnotK : x ∉ K := fun h => hxU (hKsubU h)
  have hxfrontA : x ∈ frontier A := frontier_subset_frontier_sdiff hU hKclosed hKsubU hx
  have hxclA : x ∈ closure A := frontier_subset_closure hxfrontA
  have hvx : v x = 0 := hvouter hx
  have hvT : Tendsto v (𝓝[closure A] x) (𝓝 0) := by
    have h := hvcont x hxclA
    have h' : Tendsto v (𝓝[closure A] x) (𝓝 (v x)) := h
    rwa [hvx] at h'
  have hxnotball : x ∉ coordBall e c ρ := by
    intro hb
    rcases hb with ⟨z, hz, rfl⟩
    exact hxU (hcoord ⟨z, Metric.closedBall_subset_closedBall hρR.le
      (Metric.ball_subset_closedBall hz), rfl⟩)
  have hφx : greenMajorant U e c ρ R M v x = 0 := by
    simp only [greenMajorant, hxnotball, hxU, ↓reduceIte]
  rw [ContinuousAt, hφx, Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := |M / c₀|
  let ε' : ℝ := ε / (C + 1)
  have hε'pos : 0 < ε' := div_pos hε (by positivity)
  have hKc : Kᶜ ∈ 𝓝 x := hKclosed.isOpen_compl.mem_nhds hxnotK
  have hv_ev : ∀ᶠ y in 𝓝 x, y ∈ A → |v y| < ε' := by
    have hev := Metric.tendsto_nhds.mp hvT ε' hε'pos
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with y hy hyA
    have hdist := hy (subset_closure hyA)
    simpa only [Real.dist_eq, sub_zero] using hdist
  filter_upwards [hKc, hv_ev] with y hyK hyv
  have hdist : dist (greenMajorant U e c ρ R M v y) 0 < ε := by
    by_cases hyU : y ∈ U
    · have hyA : y ∈ A := ⟨hyU, hyK⟩
      have hyNotBall : y ∉ coordBall e c ρ := by
        intro hb
        rcases hb with ⟨z, hz, rfl⟩
        exact hyK ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
      have hφy : greenMajorant U e c ρ R M v y = (M / c₀) * v y := by
        simp only [greenMajorant, hyNotBall, hyU, ↓reduceIte, c₀]
      rw [hφy, Real.dist_eq, sub_zero, abs_mul]
      have hCnonneg : 0 ≤ C := abs_nonneg _
      have hmul : C * |v y| < ε := by
        have hC1pos : 0 < C + 1 := by positivity
        have hCε : C * ε' < ε := by
          dsimp only [ε']
          rw [mul_div_assoc', div_lt_iff₀ hC1pos]
          nlinarith [hε, hCnonneg]
        have hle : C * |v y| ≤ C * ε' := mul_le_mul_of_nonneg_left (hyv hyA).le hCnonneg
        exact lt_of_le_of_lt hle hCε
      simpa only [C] using hmul
    · have hyNotBall : y ∉ coordBall e c ρ := by
        intro hb
        rcases hb with ⟨z, hz, rfl⟩
        exact hyU (hcoord ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball hρR.le hz),
          rfl⟩)
      have hφy : greenMajorant U e c ρ R M v y = 0 := by
        simp only [greenMajorant, hyNotBall, hyU, ↓reduceIte]
      rw [hφy, Real.dist_eq, sub_zero, abs_zero]
      exact hε
  simpa only [Real.dist_eq, sub_zero] using hdist

omit [ChartedSpace ℂ X] in
private lemma not_mem_closure_sdiff_closedBall {U : Set X} {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {r R : ℝ} (hball : Metric.closedBall c R ⊆ e.target) (hr : 0 < r) (hrR : r < R) :
    e.symm c ∉ closure (U \ e.symm '' Metric.closedBall c r) := by
  let K : Set X := e.symm '' Metric.closedBall c r
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hball
  have hcoord_sub : coordBall e c r ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hpint : e.symm c ∈ interior K := by
    have hmem : e.symm c ∈ coordBall e c r := ⟨c, Metric.mem_ball_self hr, rfl⟩
    have hsub : coordBall e c r ⊆ interior K :=
      interior_maximal hcoord_sub (isOpen_coordBall hrc)
    exact hsub hmem
  have hclsub : closure (U \ K) ⊆ (interior K)ᶜ := by
    refine closure_minimal ?_ isOpen_interior.isClosed_compl
    intro x hx hxint
    exact hx.2 (interior_subset hxint)
  exact fun h => hclsub h hpint

/-- Every normalized approximate Green solution is bounded above by the superharmonic
majorant on the closure of its excised domain. -/
theorem greenAnnulus_solution_le_majorant [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {ρ R : ℝ} (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) (hKcomp : IsCompact (closure U))
    {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x)
    {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) {w : X → ℝ}
    (hwcont : ContinuousOn w (closure (U \ e.symm '' Metric.closedBall c r)))
    (hwharm : HarmonicOnNhd w (U \ e.symm '' Metric.closedBall c r))
    (hwinner : EqOn w (fun _ => greenAnnulusValue r R) (e.symm '' Metric.sphere c r))
    (hwouter : EqOn w 0 (frontier U)) :
    ∀ x ∈ closure (U \ e.symm '' Metric.closedBall c r), w x ≤ φ x := by
  let K : Set X := e.symm '' Metric.closedBall c r
  let A : Set X := U \ K
  have hrR : r < R := hrρ.trans hρR
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hball
  have hAopen : IsOpen A := hU.sdiff
    (((isCompact_closedBall c r).image_of_continuousOn
      (e.symm.continuousOn.mono hrc)).isClosed)
  have hApre : IsPreconnected A :=
    isPreconnected_sdiff_coordBall_closedBall hUpre hr hrR hball hcoord
  have hKclosure : IsCompact (closure A) :=
    hKcomp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  obtain ⟨z₀, hz₀⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r)).mpr hr.le
  have hneA : (frontier A).Nonempty :=
    ⟨e.symm z₀, inner_sphere_mem_frontier_excised hU hr hrR hball hcoord hz₀⟩
  have hφsubA : SubharmonicOn (-φ) A := by
    refine hφsub.mono fun x hx => ⟨hx.1, ?_⟩
    intro hxeq
    apply hx.2
    rw [hxeq]
    exact ⟨c, Metric.mem_closedBall_self hr.le, rfl⟩
  have hφcontA : ContinuousOn φ (closure A) := by
    have hsub : closure A ⊆ closure U \ {e.symm c} := by
      intro x hxcl
      refine ⟨closure_mono sdiff_subset hxcl, ?_⟩
      intro hxeq
      have hxeq' : x = e.symm c := by simpa only [Set.mem_singleton_iff] using hxeq
      have hxcl' : e.symm c ∈ closure A := by simpa only [hxeq'] using hxcl
      exact not_mem_closure_sdiff_closedBall hball hr hrR hxcl'
    exact hφcl.mono hsub
  have hbound : ∀ x ∈ frontier A, w x ≤ φ x := by
    intro x hx
    rcases frontier_excised_subset hU hrR hball hx with hxin | hxout
    · rw [hwinner hxin]
      exact hφinner r hr hrρ x hxin
    · have hw0 : w x = 0 := by simpa only [Pi.zero_apply] using hwouter hxout
      rw [hw0, hφfront x hxout]
  exact SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg hAopen hApre hKclosure hneA
    hwharm.subharmonicOn hwcont hφsubA hφcontA hbound

/-- **Existence of a global superharmonic majorant with a logarithmic pole.** For an open
preconnected domain `U` with compact closure and local barriers on its frontier, and a coordinate
ball of radius `R` inside `U`, there is a continuous superharmonic majorant on `U` away from the
pole `e.symm c`, vanishing on `frontier U`, nonnegative on `U`, dominating every normalized
approximate Green solution on its inner boundary, and having a logarithmic singularity at the
pole. -/
theorem exists_greenMajorant [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    ∃ (v : X → ℝ) (M : ℝ) (φ : X → ℝ),
      φ = greenMajorant U e c ρ R M v ∧
      ContinuousOn φ (closure U \ {e.symm c}) ∧
      (∀ x ∈ frontier U, φ x = 0) ∧
      (∀ x ∈ U, 0 ≤ φ x) ∧
      (∀ x ∉ U, φ x = 0) ∧
      SubharmonicOn (-φ) (U \ {e.symm c}) ∧
      (∀ x ∈ U \ e.symm '' Metric.closedBall c ρ,
        φ x = (M / greenAnnulusValue ρ R) * v x) ∧
      (∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
        greenAnnulusValue s R ≤ φ x) ∧
      (∀ x ∈ coordBall e c ρ, x ≠ e.symm c →
        φ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖ ≤ M + (2 * Real.pi)⁻¹ * Real.log ρ) ∧
      0 < M := by
  classical
  let K : Set X := e.symm '' Metric.closedBall c ρ
  let c₀ : ℝ := greenAnnulusValue ρ R
  let L : ℝ := Real.log (R / ρ)
  have hRpos : 0 < R := hρ.trans hρR
  have hc₀pos : 0 < c₀ := greenAnnulusValue_pos hρ hρR
  have hLpos : 0 < L := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hρ]
    linarith
  have hcoord_open : coordBall e c R ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hrc : Metric.closedBall c ρ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hball
  have hballρ : Metric.closedBall c ρ ⊆ e.target := hrc
  have hcT : c ∈ e.target := hball (Metric.mem_closedBall_self hRpos.le)
  have hc0L : c₀ / L = (2 * Real.pi)⁻¹ := by
    have hL : L = Real.log R - Real.log ρ := by
      dsimp only [L]
      exact Real.log_div hRpos.ne' hρ.ne'
    dsimp only [c₀]
    unfold greenAnnulusValue
    rw [hL]
    have hne : Real.log R - Real.log ρ ≠ 0 := by
      rw [← hL]
      exact hLpos.ne'
    field_simp [hne]
    ring
  obtain ⟨v, hvcont, hvharm, hvinner, hvouter⟩ :=
    exists_greenAnnulus_solution_normalized hU hUpre he hρ hρR hball hcoord_open hKcomp hfront
  obtain ⟨δ, hδpos, hrad⟩ :=
    exists_radial_comparison hU hUpre he hρ hρR hball hcoord hKcomp hne hvcont hvharm hvinner
      hvouter
  let M : ℝ := max c₀ (c₀ / δ + 1)
  have hMpos : 0 < M := lt_of_lt_of_le hc₀pos (le_max_left _ _)
  have hMge : c₀ ≤ M := le_max_left _ _
  have hMratio : (2 * Real.pi)⁻¹ ≤ M * δ / L := by
    have h1 : c₀ / δ + 1 ≤ M := le_max_right _ _
    have hMδ : c₀ ≤ M * δ := by
      have := mul_le_mul_of_nonneg_right h1 hδpos.le
      have hcalc : (c₀ / δ + 1) * δ = c₀ + δ := by
        field_simp [hδpos.ne']
      nlinarith [this, hcalc, hδpos]
    rw [← hc0L]
    exact div_le_div_of_nonneg_right hMδ hLpos.le
  let φ : X → ℝ := greenMajorant U e c ρ R M v
  have hφsub : SubharmonicOn (-φ) (U \ {e.symm c}) :=
    subharmonicOn_neg_greenMajorant hU he hρ hρR hball hcoord hvcont hvharm hvinner hMpos
      hMratio hrad
  have hgp : greenKernelCoord e c ρ c (e.symm c) = 0 := by
    simp only [greenKernelCoord, e.right_inv hcT]
    simp
  have hvnonneg : ∀ x ∈ closure (U \ K), 0 ≤ v x :=
    greenAnnulus_solution_nonneg_normalized hU hUpre hρ hρR hball hcoord_open hKcomp hvcont
      hvharm hvinner hvouter
  have hφfront : ∀ x ∈ frontier U, φ x = 0 := by
    intro x hx
    have hxU : x ∉ U := by
      have := hx.2
      rwa [hU.interior_eq] at this
    have hxnotball : x ∉ coordBall e c ρ := by
      intro hb
      apply hxU
      rcases hb with ⟨z, hz, rfl⟩
      exact hcoord_open ⟨z, Metric.ball_subset_ball hρR.le hz, rfl⟩
    simp only [φ, greenMajorant, hxnotball, hxU, ↓reduceIte]
  have hφnonneg : ∀ x ∈ U, 0 ≤ φ x := by
    intro x hxU
    by_cases hxball : x ∈ coordBall e c ρ
    · have hg : 0 ≤ greenKernelCoord e c ρ c x := by
        by_cases hxp : x = e.symm c
        · rw [hxp]
          exact hgp.ge
        · exact (greenKernelCoord_pos hρ hballρ (by simpa using hρ) hxball hxp).le
      have hval : φ x = M + greenKernelCoord e c ρ c x := by
        simp only [φ, greenMajorant, hxball, ↓reduceIte]
      rw [hval]
      linarith [hMpos, hg]
    · have hval : φ x = (M / c₀) * v x := by
        simp only [φ, greenMajorant, hxball, hxU, ↓reduceIte, c₀]
      rw [hval]
      have hvx : 0 ≤ v x := by
        by_cases hxK : x ∈ K
        · have hxsphere : x ∈ e.symm '' Metric.sphere c ρ := by
            rcases hxK with ⟨z, hz, rfl⟩
            have hnle : ‖z - c‖ ≤ ρ := by
              simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
            have hnotlt : ¬ ‖z - c‖ < ρ := by
              intro hlt
              apply hxball
              refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
              simpa only [dist_eq_norm] using hlt
            have hneq : ‖z - c‖ = ρ := le_antisymm hnle (le_of_not_gt hnotlt)
            exact ⟨z, Metric.mem_sphere.mpr (by simpa only [dist_eq_norm] using hneq), rfl⟩
          rw [hvinner hxsphere]
          exact hc₀pos.le
        · exact hvnonneg x (subset_closure ⟨hxU, hxK⟩)
      exact mul_nonneg (div_nonneg hMpos.le hc₀pos.le) hvx
  have hφoutside : ∀ x ∈ U \ K, φ x = (M / c₀) * v x := by
    intro x hx
    have hxnotball : x ∉ coordBall e c ρ := by
      intro hb
      apply hx.2
      rcases hb with ⟨z, hz, rfl⟩
      exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
    simp only [φ, greenMajorant, hxnotball, hx.1, ↓reduceIte, c₀]
  have hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x := by
    intro s hs hsρ x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hzn : ‖z - c‖ = s := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
    have hzT : z ∈ e.target := hball (Metric.closedBall_subset_closedBall
      (le_trans (le_of_lt hsρ) hρR.le) (Metric.sphere_subset_closedBall hz))
    have hxball : e.symm z ∈ coordBall e c ρ := by
      refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
      simpa only [dist_eq_norm, hzn] using hsρ
    have hxsrc : e.symm z ∈ e.source := e.map_target hzT
    have hxne : e.symm z ≠ e.symm c := by
      intro h
      have hzc : z = c := by
        have := congrArg e h
        simpa only [e.right_inv hzT, hcT, e.right_inv hcT] using this
      rw [hzc, sub_self, norm_zero] at hzn
      linarith
    have hval : φ (e.symm z) = M + greenKernelCoord e c ρ c (e.symm z) := by
      simp only [φ, greenMajorant, hxball, ↓reduceIte]
    have hg := greenKernelCoord_center_eq hρ hxsrc hxne
    rw [hval, hg, greenPoleModel]
    have hdiff : M + (-(2 * Real.pi)⁻¹ * Real.log ‖e (e.symm z) - c‖ +
        (2 * Real.pi)⁻¹ * Real.log ρ) - greenAnnulusValue s R = M - c₀ := by
      dsimp only [c₀]
      unfold greenAnnulusValue
      rw [e.right_inv hzT, hzn]
      ring
    linarith [hMge]
  have hφpole : ∀ x ∈ coordBall e c ρ, x ≠ e.symm c →
      φ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖ ≤ M + (2 * Real.pi)⁻¹ * Real.log ρ := by
    intro x hxball hxne
    have hxsrc : x ∈ e.source := by
      rcases hxball with ⟨z, hz, rfl⟩
      exact e.map_target (hball (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hρR.le hz)))
    have hval : φ x = M + greenKernelCoord e c ρ c x := by
      simp only [φ, greenMajorant, hxball, ↓reduceIte]
    rw [hval, greenKernelCoord_center_eq hρ hxsrc hxne, greenPoleModel]
    ring_nf
    exact le_rfl
  have hφzero : ∀ x ∉ U, φ x = 0 := by
    intro x hxU
    have hxnotball : x ∉ coordBall e c ρ := by
      intro hb
      apply hxU
      rcases hb with ⟨z, hz, rfl⟩
      exact hcoord_open ⟨z, Metric.ball_subset_ball hρR.le hz, rfl⟩
    simp only [φ, greenMajorant, hxnotball, hxU, ↓reduceIte]
  have hφcl : ContinuousOn φ (closure U \ {e.symm c}) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact (continuousAt_greenMajorant hU hρ hρR hball hcoord hMpos hvcont hvinner
        ⟨hxU, hx.2⟩).continuousWithinAt
    · have hxfront : x ∈ frontier U := by
        refine ⟨hx.1, ?_⟩
        rw [hU.interior_eq]
        exact hxU
      exact (continuousAt_greenMajorant_of_mem_frontier hU hρR hball hcoord hvcont hvouter
        hxfront).continuousWithinAt
  exact ⟨v, M, φ, rfl, hφcl, hφfront, hφnonneg, hφzero, hφsub, hφoutside, hφinner, hφpole,
    hMpos⟩

end TauCeti.RiemannSurface
