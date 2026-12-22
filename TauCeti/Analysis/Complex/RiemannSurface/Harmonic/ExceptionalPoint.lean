/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Subharmonic
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Barrier
import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Maximum principle with an exceptional point on a Riemann surface

A single point is invisible to the maximum principle on a Riemann surface as in the plane. This
file transports the planar comparison principle with an exceptional point
(`TauCeti.SubharmonicOn.le_of_le_frontier_of_isBoundedUnder`) to a domain whose closure lies in a
chart: if `u` is subharmonic and `w` superharmonic on `U \ {p}`, both are continuous on
`closure U \ {p}`, `u - w` is bounded above near `p`, and `u ≤ w` on the frontier away from `p`,
then `u ≤ w` on `closure U \ {p}`.

## Main declarations

* `TauCeti.RiemannSurface.SubharmonicOn.le_of_le_frontier_of_isBoundedUnder`: the surface maximum
  principle with an exceptional point for a chart-contained domain.
-/

public section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
/-- A chart identifies a punctured open set with the punctured image. -/
private theorem image_sdiff_singleton {e : OpenPartialHomeomorph X ℂ} {U : Set X} {p : X}
    (hDsrc : closure U ⊆ e.source) (hp : p ∈ U) :
    e '' (U \ {p}) = e '' U \ {e p} := by
  have hp_src : p ∈ e.source := hDsrc (subset_closure hp)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    intro h
    have hx' : x = p := by
      have hx_src : x ∈ e.source := hDsrc (subset_closure hx.1)
      have := congrArg e.symm h
      simpa only [e.left_inv hx_src, e.left_inv hp_src] using this
    exact hx.2 hx'
  · rintro ⟨⟨x, hxU, rfl⟩, hzne⟩
    refine ⟨x, ⟨hxU, ?_⟩, rfl⟩
    intro hxp
    have hxp' : x = p := Set.mem_singleton_iff.mp hxp
    exact hzne (by simp [hxp'])

omit [ChartedSpace ℂ X] in
/-- The inverse chart maps `e '' closure U \ {e p}` into `closure U \ {p}`. -/
private theorem mapsTo_chart_symm {e : OpenPartialHomeomorph X ℂ} {U : Set X} {p : X}
    (hDsrc : closure U ⊆ e.source) (hp : p ∈ U) :
    Set.MapsTo e.symm (e '' closure U \ {e p}) (closure U \ {p}) := by
  have hp_src : p ∈ e.source := hDsrc (subset_closure hp)
  intro z hz
  rcases hz with ⟨⟨x, hxcl, rfl⟩, hzne⟩
  have hx_src : x ∈ e.source := hDsrc hxcl
  refine ⟨?_, ?_⟩
  · simpa only [e.left_inv hx_src] using hxcl
  · intro hzp
    have hxeq : e x = e p := by
      have := congrArg e hzp
      simpa only [e.right_inv (e.map_source hx_src), e.right_inv (e.map_source hp_src)] using this
    exact hzne (by simpa using hxeq)

/-- Subharmonicity transfers to the chart on the punctured image. -/
private theorem preimage_subharmonicOn [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X} (hU : IsOpen U)
    (hDsrc : closure U ⊆ e.source) {p : X} (hp : p ∈ U) {u : X → ℝ}
    (hu : SubharmonicOn u (U \ {p})) :
    TauCeti.SubharmonicOn (u ∘ e.symm) (e '' U \ {e p}) := by
  have hDopen : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
  have hDsub : U \ {p} ⊆ e.source := fun x hx => hDsrc (subset_closure hx.1)
  have h := (subharmonicOn_iff_of_mem_maximalAtlas (u := u) he hDopen hDsub).1 hu
  rwa [image_sdiff_singleton hDsrc hp] at h

omit [ChartedSpace ℂ X] in
/-- Continuity on `closure U \ {p}` transfers to the chart. -/
private theorem continuousOn_comp_chart_symm {e : OpenPartialHomeomorph X ℂ} {U : Set X} {p : X}
    (hK : IsCompact (closure U)) (hDsrc : closure U ⊆ e.source) (hp : p ∈ U)
    {u : X → ℝ} (huc : ContinuousOn u (closure U \ {p})) :
    ContinuousOn (u ∘ e.symm) (closure (e '' U) \ {e p}) := by
  have hcl : closure (e '' U) = e '' closure U := image_closure_eq_of_closure_subset hK hDsrc
  have hmaps := mapsTo_chart_symm hDsrc hp
  have hsymm : ContinuousOn e.symm (e '' closure U \ {e p}) := by
    refine e.symm.continuousOn.mono ?_
    rintro z ⟨⟨x, hxcl, rfl⟩, _⟩
    exact e.map_source (hDsrc hxcl)
  have h := huc.comp hsymm hmaps
  rw [hcl]
  exact h

omit [ChartedSpace ℂ X] in
/-- Boundedness of `u - w` near `p` transfers to the chart near `e p`. -/
private theorem isBoundedUnder_comp_chart_symm {e : OpenPartialHomeomorph X ℂ} {U : Set X}
    {p : X} (hK : IsCompact (closure U)) (hDsrc : closure U ⊆ e.source) (hp : p ∈ U)
    {u w : X → ℝ}
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {p}] p) (fun x => u x - w x)) :
    IsBoundedUnder (· ≤ ·) (𝓝[closure (e '' U) \ {e p}] (e p))
      (fun z => (u ∘ e.symm) z - (w ∘ e.symm) z) := by
  have hp_src : p ∈ e.source := hDsrc (subset_closure hp)
  have hcl : closure (e '' U) = e '' closure U := image_closure_eq_of_closure_subset hK hDsrc
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  have htend : Tendsto e.symm (𝓝[closure (e '' U) \ {e p}] (e p)) (𝓝[closure U \ {p}] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
        simpa only [e.left_inv hp_src] using
          (e.symm.continuousAt (e.map_source hp_src)).tendsto
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hcl] at hz
      exact mapsTo_chart_symm hDsrc hp hz
  filter_upwards [htend.eventually hC] with z hz
  simpa only [Pi.sub_apply, Function.comp_apply] using hz

omit [ChartedSpace ℂ X] in
/-- Boundary comparison transports to the chart. -/
private theorem frontier_image_le {e : OpenPartialHomeomorph X ℂ} {U : Set X} {p : X}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hDsrc : closure U ⊆ e.source) {u w : X → ℝ}
    (hle : ∀ x ∈ frontier U, x ≠ p → u x ≤ w x) :
    ∀ z ∈ frontier (e '' U), z ≠ e p → (u ∘ e.symm) z ≤ (w ∘ e.symm) z := by
  intro z hz hzne
  rw [image_frontier_eq_of_closure_subset hU hK hDsrc] at hz
  rcases hz with ⟨x, hx, rfl⟩
  have hx_src : x ∈ e.source := hDsrc (frontier_subset_closure hx)
  have hxne : x ≠ p := by
    intro hxp
    exact hzne (by simp [hxp])
  simpa only [Function.comp_apply, e.left_inv hx_src] using hle x hx hxne

/-- **Maximum principle with an exceptional point on a Riemann surface.** Let `closure U` lie in
the source of a chart `e`, let `p ∈ U`, let `u` be subharmonic and `w` superharmonic on
`U \ {p}`, both continuous on `closure U \ {p}`. If `u - w` is bounded above near `p` and
`u ≤ w` on `frontier U \ {p}`, then `u ≤ w` on `closure U \ {p}`. -/
theorem SubharmonicOn.le_of_le_frontier_of_isBoundedUnder [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {U : Set X} (hU : IsOpen U) (hK : IsCompact (closure U)) (hDsrc : closure U ⊆ e.source)
    {p : X} (hp : p ∈ U) {u w : X → ℝ} (hu : SubharmonicOn u (U \ {p}))
    (huc : ContinuousOn u (closure U \ {p})) (hw : SubharmonicOn (-w) (U \ {p}))
    (hwc : ContinuousOn w (closure U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {p}] p) (fun x => u x - w x))
    (hle : ∀ x ∈ frontier U, x ≠ p → u x ≤ w x) :
    ∀ x ∈ closure U \ {p}, u x ≤ w x := by
  let Ω : Set ℂ := e '' U
  have hp_src : p ∈ e.source := hDsrc (subset_closure hp)
  have hΩopen : IsOpen Ω := e.isOpen_image_of_subset_source hU (subset_trans subset_closure hDsrc)
  have hclΩ : closure Ω = e '' closure U := image_closure_eq_of_closure_subset hK hDsrc
  have hKΩ : IsCompact (closure Ω) := by
    rw [hclΩ]
    exact hK.image_of_continuousOn (e.continuousOn.mono hDsrc)
  have hΩbounded : Bornology.IsBounded Ω := by
    have hsub : Ω ⊆ e '' closure U := by
      change e '' U ⊆ e '' closure U
      exact Set.image_mono subset_closure
    rw [← hclΩ] at hsub
    exact hKΩ.isBounded.subset hsub
  have hu0 : TauCeti.SubharmonicOn (u ∘ e.symm) (Ω \ {e p}) :=
    preimage_subharmonicOn he hU hDsrc hp hu
  have hw0 : TauCeti.SubharmonicOn (-(w ∘ e.symm)) (Ω \ {e p}) :=
    preimage_subharmonicOn he hU hDsrc hp hw
  have huc0 : ContinuousOn (u ∘ e.symm) (closure Ω \ {e p}) :=
    continuousOn_comp_chart_symm hK hDsrc hp huc
  have hwc0 : ContinuousOn (w ∘ e.symm) (closure Ω \ {e p}) :=
    continuousOn_comp_chart_symm hK hDsrc hp hwc
  have hb0 : IsBoundedUnder (· ≤ ·) (𝓝[closure Ω \ {e p}] (e p))
      (fun z => (u ∘ e.symm) z - (w ∘ e.symm) z) :=
    isBoundedUnder_comp_chart_symm hK hDsrc hp hb
  have hle0 : ∀ z ∈ frontier Ω, z ≠ e p → (u ∘ e.symm) z ≤ (w ∘ e.symm) z :=
    frontier_image_le hU hK hDsrc hle
  have hE : 2 ≤ Module.finrank ℝ ℂ := le_of_eq Complex.finrank_real_complex.symm
  have hres := TauCeti.SubharmonicOn.le_of_le_frontier_of_isBoundedUnder (E := ℂ) hE
    hΩopen hΩbounded hu0 huc0 hw0 hwc0 hb0 hle0
  intro x hx
  have hx_src : x ∈ e.source := hDsrc hx.1
  have hzcl : e x ∈ closure Ω := by
    rw [hclΩ]
    exact ⟨x, hx.1, rfl⟩
  have hzne : e x ≠ e p := by
    intro h
    apply hx.2
    calc x = e.symm (e x) := (e.left_inv hx_src).symm
      _ = e.symm (e p) := by rw [h]
      _ = p := e.left_inv hp_src
  simpa only [Function.comp_apply, e.left_inv hx_src] using hres (e x) ⟨hzcl, hzne⟩

end TauCeti.RiemannSurface
