/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Removable isolated singularities of harmonic functions on a Riemann surface

A single point is invisible to the maximum principle on a Riemann surface, as in the plane. This
file transports the planar removable-singularity theorems of
`TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity` to Riemann surfaces through
charts: a function harmonic on a punctured neighbourhood of `p` that is locally bounded at `p`
has a limit at `p` and extends harmonically across `p`.

## Main declarations

* `TauCeti.RiemannSurface.harmonicOnNhd_update_limUnder_of_isBoundedUnder`: a bounded harmonic
  function on `U \ {p}` extends harmonically to `U` by its limit at `p`.
* `TauCeti.RiemannSurface.tendsto_limUnder_of_harmonicOnNhd_of_isBoundedUnder`: the same
  hypothesis gives the existence of the limit at `p`.
* `TauCeti.RiemannSurface.harmonicOnNhd_update_of_tendsto`: a harmonic function on `U \ {p}` with
  a limit at `p` extends harmonically by that limit.
* `TauCeti.RiemannSurface.harmonicOnNhd_sdiff_singleton_and_continuousAt_iff`: a function
  harmonic on `U \ {p}` is harmonic on `U` exactly when it is continuous at `p`.
-/

public section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Around a point of an open set there is a coordinate ball whose image closure lies in the chart
target and whose inverse image closure lies in the open set. -/
private theorem exists_chart_ball_subset [IsManifold 𝓘(ℂ) 1 X] {U : Set X}
    (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ), e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ p ∈ e.source ∧
      0 < r ∧ Metric.closedBall (e p) r ⊆ e.target ∧ e.symm '' Metric.closedBall (e p) r ⊆ U := by
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ p
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas p
  have hp_src : p ∈ e.source := mem_chart_source ℂ p
  have himg_open : IsOpen (e '' (U ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
  have hp_img : e p ∈ e '' (U ∩ e.source) := ⟨p, ⟨hp, hp_src⟩, rfl⟩
  have htar : e.target ∈ 𝓝 (e p) := e.open_target.mem_nhds (e.map_source hp_src)
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (himg_open.mem_nhds hp_img) htar)
  have hsubU : e.symm '' Metric.closedBall (e p) (r / 2) ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ e '' (U ∩ e.source) :=
      (hball (Metric.closedBall_subset_ball (by linarith : r / 2 < r) hz)).1
    rcases hz' with ⟨w, hw, rfl⟩
    simpa only [e.left_inv hw.2] using hw.1
  refine ⟨e, r / 2, he, hp_src, half_pos hr,
    fun z hz => (hball (Metric.closedBall_subset_ball (by linarith : r / 2 < r) hz)).2, hsubU⟩

omit [ChartedSpace ℂ X] in
/-- The inverse chart sends punctured neighbourhoods of `e p` to punctured neighbourhoods of
`p`. -/
theorem tendsto_chart_symm_nhdsNE {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hp_src : p ∈ e.source) : Tendsto e.symm (𝓝[≠] (e p)) (𝓝[≠] p) := by
  have hcont : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [e.left_inv hp_src] using (e.symm.continuousAt (e.map_source hp_src)).tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [e.open_target.mem_nhds (e.map_source hp_src)] with z hzT hzne
  intro hzp
  refine hzne ?_
  rw [Set.mem_singleton_iff] at hzp ⊢
  calc z = e (e.symm z) := (e.right_inv hzT).symm
    _ = e p := by rw [hzp]

omit [ChartedSpace ℂ X] in
/-- A chart sends punctured neighbourhoods of `p` to punctured neighbourhoods of `e p`. -/
theorem tendsto_chart_nhdsNE {e : OpenPartialHomeomorph X ℂ} {p : X} (hp_src : p ∈ e.source) :
    Tendsto e (𝓝[≠] p) (𝓝[≠] (e p)) := by
  have hcont : Tendsto e (𝓝 p) (𝓝 (e p)) := (e.continuousAt hp_src).tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [e.open_source.mem_nhds hp_src] with x hxS hxne
  intro hxe
  refine hxne ?_
  rw [Set.mem_singleton_iff] at hxe ⊢
  calc x = e.symm (e x) := (e.left_inv hxS).symm
    _ = e.symm (e p) := by rw [hxe]
    _ = p := e.left_inv hp_src

/-- A punctured neighbourhood of a point of a complex curve is nontrivial. -/
private theorem nhdsNE_neBot (p : X) : (𝓝[≠] p).NeBot :=
  (tendsto_chart_symm_nhdsNE (mem_chart_source ℂ p)).neBot

/-- A function on a punctured neighbourhood of `p` is harmonic there in the chart `e` iff its
chart representative is harmonic on the punctured coordinate ball. -/
private theorem chart_harmonicOnNhd_punctured [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X} {p : X}
    {r : ℝ} (hball : Metric.closedBall (e p) r ⊆ e.target)
    (hclU : e.symm '' Metric.closedBall (e p) r ⊆ U) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p})) :
    InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (Metric.ball (e p) r \ {e p}) := by
  intro z hz
  have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz.1)
  have hxU : e.symm z ∈ U \ {p} := by
    refine ⟨hclU ⟨z, Metric.ball_subset_closedBall hz.1, rfl⟩, ?_⟩
    intro hxp
    apply hz.2
    rw [Set.mem_singleton_iff, ← e.right_inv hzT, Set.mem_singleton_iff.mp hxp]
  exact (harmonicAt_symm_iff_of_mem_maximalAtlas he hzT).1
    ((harmonicOnNhd_def f (U \ {p})).1 hf (e.symm z) hxU)

omit [ChartedSpace ℂ X] in
/-- Boundedness near `p` transfers to boundedness of the chart representative near `e p`. -/
private theorem isBoundedUnder_chart_comp {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hp_src : p ∈ e.source) {f : X → ℝ}
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x|) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (e p)) fun z => |(f ∘ e.symm) z| := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, (tendsto_chart_symm_nhdsNE hp_src).eventually hC⟩

/-- The limit at `p` of a bounded harmonic function on `U \ {p}` equals the limit of its chart
representative at `e p`. -/
private theorem limUnder_eq_chart_limit [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X} {p : X}
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall (e p) r ⊆ e.target)
    (hclU : e.symm '' Metric.closedBall (e p) r ⊆ U) (hp_src : p ∈ e.source) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p})) (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x|) :
    limUnder (𝓝[≠] p) f = limUnder (𝓝[≠] (e p)) (f ∘ e.symm) := by
  have hE : 2 ≤ Module.finrank ℝ ℂ := le_of_eq Complex.finrank_real_complex.symm
  have hu := chart_harmonicOnNhd_punctured he hball hclU hf
  have hb' := isBoundedUnder_chart_comp hp_src hb
  have hu_near : ∀ᶠ z in 𝓝[≠] (e p), InnerProductSpace.HarmonicAt (f ∘ e.symm) z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (e p) hr] with z hz hzne
    exact hu z ⟨hz, hzne⟩
  have htend_u : Tendsto (f ∘ e.symm) (𝓝[≠] (e p))
      (𝓝 (limUnder (𝓝[≠] (e p)) (f ∘ e.symm))) :=
    TauCeti.tendsto_limUnder_of_harmonicAt_of_isBoundedUnder (E := ℂ) hE hu_near hb'
  have hcomp : Tendsto ((f ∘ e.symm) ∘ e) (𝓝[≠] p)
      (𝓝 (limUnder (𝓝[≠] (e p)) (f ∘ e.symm))) :=
    htend_u.comp (tendsto_chart_nhdsNE hp_src)
  have hEq : ((f ∘ e.symm) ∘ e) =ᶠ[𝓝[≠] p] f := by
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hp_src)] with x hxS
    simp only [Function.comp_apply, e.left_inv hxS]
  have hne := nhdsNE_neBot (X := X) p
  exact (hcomp.congr' hEq).limUnder_eq

/-- **Removable singularity theorem for harmonic functions on a Riemann surface.** Let `U` be an
open neighbourhood of `p` and let `f` be harmonic on `U \ {p}` and bounded near `p`. Then `f`
redefined to be `limUnder (𝓝[≠] p) f` at `p` is harmonic on `U`. -/
theorem harmonicOnNhd_update_limUnder_of_isBoundedUnder [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    [DecidableEq X]
    {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x|) :
    HarmonicOnNhd (Function.update f p (limUnder (𝓝[≠] p) f)) U := by
  obtain ⟨e, r, he, hp_src, hr, hball, hclU⟩ := exists_chart_ball_subset hU hp
  let L : ℝ := limUnder (𝓝[≠] (e p)) (f ∘ e.symm)
  have hL : limUnder (𝓝[≠] p) f = L :=
    limUnder_eq_chart_limit he hr hball hclU hp_src hf hb
  have hE : 2 ≤ Module.finrank ℝ ℂ := le_of_eq Complex.finrank_real_complex.symm
  have hupd : InnerProductSpace.HarmonicOnNhd (Function.update (f ∘ e.symm) (e p) L)
      (Metric.ball (e p) r) :=
    TauCeti.harmonicOnNhd_update_limUnder_of_isBoundedUnder (E := ℂ) hE
      (Metric.ball_mem_nhds (e p) hr) (chart_harmonicOnNhd_punctured he hball hclU hf)
      (isBoundedUnder_chart_comp hp_src hb)
  rw [harmonicOnNhd_def]
  intro x hxU
  by_cases hxp : x = p
  · subst x
    have hAt : InnerProductSpace.HarmonicAt
        (Function.update f p (limUnder (𝓝[≠] p) f) ∘ e.symm) (e p) := by
      have hEq : (Function.update f p (limUnder (𝓝[≠] p) f) ∘ e.symm)
          =ᶠ[𝓝 (e p)] Function.update (f ∘ e.symm) (e p) L := by
        filter_upwards [e.open_target.mem_nhds (e.map_source hp_src)] with z hzT
        by_cases hzp : z = e p
        · subst hzp
          simp only [Function.comp_apply, Function.update_self, e.left_inv hp_src, hL]
        · have hne : e.symm z ≠ p := by
            intro h
            apply hzp
            rw [← e.right_inv hzT, h]
          simp only [Function.comp_apply, Function.update_of_ne hne, Function.update_of_ne hzp]
      exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (hupd (e p) (Metric.mem_ball_self hr))
    exact (harmonicAt_iff_of_mem_maximalAtlas he hp_src).2 hAt
  · have hAtf : HarmonicAt f x :=
      (harmonicOnNhd_def f (U \ {p})).1 hf x ⟨hxU, hxp⟩
    refine hAtf.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hxp] with y hy
    exact Function.update_of_ne hy (limUnder (𝓝[≠] p) f) f

/-- **Existence of the limit** at a removable singularity: a harmonic function on `U \ {p}` that
is bounded near `p` tends to `limUnder (𝓝[≠] p) f` at `p` along `𝓝[≠] p`. -/
theorem tendsto_limUnder_of_harmonicOnNhd_of_isBoundedUnder [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) {f : X → ℝ}
    (hf : HarmonicOnNhd f (U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x|) :
    Tendsto f (𝓝[≠] p) (𝓝 (limUnder (𝓝[≠] p) f)) := by
  classical
  have hH := harmonicOnNhd_update_limUnder_of_isBoundedUnder hU hp hf hb
  have hcont : ContinuousAt (Function.update f p (limUnder (𝓝[≠] p) f)) p :=
    (hH.subharmonicOn.continuousOn).continuousAt (hU.mem_nhds hp)
  have hT : Tendsto (Function.update f p (limUnder (𝓝[≠] p) f)) (𝓝[≠] p)
      (𝓝 (limUnder (𝓝[≠] p) f)) := by
    simpa only [Function.update_self] using
      (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ)))
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := {p}ᶜ)] with x hx
  exact Function.update_of_ne (by simpa using hx) (limUnder (𝓝[≠] p) f) f

/-- **Singularities with a limit are removable.** A function harmonic on `U \ {p}` that tends to
`b` at `p` extends harmonically to `U` when its value at `p` is set to `b`. -/
theorem harmonicOnNhd_update_of_tendsto [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [DecidableEq X]
    {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) {f : X → ℝ} {b : ℝ}
    (hf : HarmonicOnNhd f (U \ {p})) (hb : Tendsto f (𝓝[≠] p) (𝓝 b)) :
    HarmonicOnNhd (Function.update f p b) U := by
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |f x| := hb.abs.isBoundedUnder_le
  have hne := nhdsNE_neBot (X := X) p
  have hlim : limUnder (𝓝[≠] p) f = b := hb.limUnder_eq
  simpa only [hlim] using harmonicOnNhd_update_limUnder_of_isBoundedUnder hU hp hf hbdd

/-- A function harmonic on a punctured neighbourhood `U \ {p}` of `p` is harmonic on `U` exactly
when it is continuous at `p`. -/
theorem harmonicOnNhd_sdiff_singleton_and_continuousAt_iff [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) {f : X → ℝ} :
    HarmonicOnNhd f (U \ {p}) ∧ ContinuousAt f p ↔ HarmonicOnNhd f U := by
  classical
  constructor
  · rintro ⟨hf, hc⟩
    have htend : Tendsto f (𝓝[≠] p) (𝓝 (f p)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hupd := harmonicOnNhd_update_of_tendsto hU hp hf htend
    have hself : Function.update f p (f p) = f := by
      funext x
      by_cases hxp : x = p
      · subst x
        simp
      · simp [Function.update_of_ne hxp]
    simpa only [hself] using hupd
  · intro hf
    refine ⟨hf.mono (sdiff_subset), ?_⟩
    exact (hf.subharmonicOn.continuousOn).continuousAt (hU.mem_nhds hp)

end TauCeti.RiemannSurface
