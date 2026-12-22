/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.Complex.Harmonic.Subharmonic

/-!
# Subharmonic functions on Riemann surfaces

A real function `u : X → ℝ` on a Riemann surface `X` is **subharmonic at `x`** if, in the
preferred chart `c = chartAt ℂ x`, its representative `u ∘ c.symm` is subharmonic (in the sense of
`TauCeti.SubharmonicOn`) on some open coordinate ball `ball (c x) r` inside the chart target.
Being subharmonic on a set `U` means being subharmonic at every point of `U`.

The definition is independent of the chosen holomorphic chart: a chart transition is a
biholomorphism, and `TauCeti.SubharmonicOn.comp_localBiholomorph` shows that subharmonicity is
invariant under a holomorphic change of variables. Thus a function is subharmonic at `x` exactly
when its representative in any chart of the holomorphic maximal atlas at `x` is subharmonic on
some coordinate ball around the coordinate of `x`.

## Main declarations

* `TauCeti.RiemannSurface.SubharmonicAt`: a real function on a Riemann surface is subharmonic at
  a point.
* `TauCeti.RiemannSurface.SubharmonicOn`: it is subharmonic at every point of a set.
* `TauCeti.RiemannSurface.subharmonicAt_iff_of_mem_maximalAtlas` and
  `TauCeti.RiemannSurface.subharmonicOn_iff_of_mem_maximalAtlas`: chart independence.
* `TauCeti.RiemannSurface.HarmonicOnNhd.subharmonicOn`: harmonic functions are subharmonic.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8.
-/

public section

noncomputable section

open Filter Function IsManifold MeasureTheory Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {u : X → ℝ} {U : Set X} {x : X}

/-! ### Definitions -/

/-- A real function `u` on a Riemann surface is **subharmonic at `x`** if its representative in
the preferred chart at `x` is subharmonic on some open coordinate ball around the coordinate of
`x` inside the chart target. Any chart of the holomorphic maximal atlas at `x` gives the same
notion (`TauCeti.RiemannSurface.subharmonicAt_iff_of_mem_maximalAtlas`). -/
def SubharmonicAt (u : X → ℝ) (x : X) : Prop :=
  ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
    TauCeti.SubharmonicOn (u ∘ (chartAt ℂ x).symm) (Metric.ball (chartAt ℂ x x) r)

/-- A real function `u` on a Riemann surface is **subharmonic on a set `U`** if it is
subharmonic at every point of `U`. -/
def SubharmonicOn (u : X → ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U, SubharmonicAt u x

/-- The defining property of `TauCeti.RiemannSurface.SubharmonicOn`. -/
theorem subharmonicOn_def (u : X → ℝ) (U : Set X) :
    SubharmonicOn u U ↔ ∀ x ∈ U, SubharmonicAt u x :=
  Iff.rfl

/-! ### Chart independence -/

/-- The transition data between the coordinate balls of two charts of the holomorphic maximal
atlas at the same point: a small ball around `e₂ x` maps holomorphically into a smaller ball
around `e₁ x` (inside the given ball of radius `r`), the inverse transition is holomorphic on
that smaller ball, the map is a left inverse to the inverse transition, and the inverse chart
maps the small ball back into the source of `e₁`. -/
private theorem exists_chart_transition_ball
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ) 1 X) (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) {r : ℝ} (hr : 0 < r) :
    ∃ (r' rv : ℝ), 0 < r' ∧ 0 < rv ∧ rv ≤ r ∧
      Metric.ball (e₂ x) r' ⊆ e₂.target ∧
      AnalyticOnNhd ℂ (e₁ ∘ e₂.symm) (Metric.ball (e₂ x) r') ∧
      AnalyticOnNhd ℂ (e₂ ∘ e₁.symm) (Metric.ball (e₁ x) rv) ∧
      MapsTo (e₁ ∘ e₂.symm) (Metric.ball (e₂ x) r') (Metric.ball (e₁ x) rv) ∧
      (∀ z ∈ Metric.ball (e₂ x) r', (e₂ ∘ e₁.symm) ((e₁ ∘ e₂.symm) z) = z) ∧
      ∀ z ∈ Metric.ball (e₂ x) r', e₂.symm z ∈ e₁.source := by
  set c₁ := e₁ x
  set c₂ := e₂ x
  -- The two transition maps are holomorphic at the coordinates of `x`.
  have hmA : AnalyticAt ℂ (e₁ ∘ e₂.symm) c₂ := analyticAt_symm_trans he₂ he₁ hx₂ hx₁
  have hψA : AnalyticAt ℂ (e₂ ∘ e₁.symm) c₁ := analyticAt_symm_trans he₁ he₂ hx₁ hx₂
  obtain ⟨rₘ, hrₘ, hm_ana⟩ := hmA.exists_ball_analyticOnNhd
  obtain ⟨rψ, hrψ, hψ_ana⟩ := hψA.exists_ball_analyticOnNhd
  -- Shrink the coordinate ball so that the inverse transition is analytic on it.
  set rv : ℝ := min r rψ
  have hrv : 0 < rv := lt_min hr hrψ
  have hψV : AnalyticOnNhd ℂ (e₂ ∘ e₁.symm) (Metric.ball c₁ rv) :=
    hψ_ana.mono (Metric.ball_subset_ball (min_le_right _ _))
  -- Near `c₂`, the transition `m = e₁ ∘ e₂.symm` lands in the smaller ball and stays inside the
  -- source of `e₁`; collect the conditions in one eventual statement.
  have hm_tendsto : Tendsto (e₁ ∘ e₂.symm) (𝓝 c₂) (𝓝 c₁) := by
    simpa only [c₁, c₂, Function.comp_apply, e₂.left_inv hx₂] using hmA.continuousAt.tendsto
  have hsymm_cont : Tendsto e₂.symm (𝓝 c₂) (𝓝 x) := e₂.tendsto_symm hx₂
  have hmem_target : ∀ᶠ z in 𝓝 c₂, z ∈ e₂.target :=
    e₂.open_target.mem_nhds (e₂.map_source hx₂)
  have hmem_ballm : ∀ᶠ z in 𝓝 c₂, z ∈ Metric.ball c₂ rₘ := Metric.ball_mem_nhds c₂ hrₘ
  have hmem_ballv : ∀ᶠ z in 𝓝 c₂, (e₁ ∘ e₂.symm) z ∈ Metric.ball c₁ rv :=
    hm_tendsto.eventually (Metric.ball_mem_nhds c₁ hrv)
  have hsource : ∀ᶠ z in 𝓝 c₂, e₂.symm z ∈ e₁.source :=
    hsymm_cont.eventually (e₁.open_source.mem_nhds hx₁)
  have hev : ∀ᶠ z in 𝓝 c₂,
      z ∈ e₂.target ∧ z ∈ Metric.ball c₂ rₘ ∧ (e₁ ∘ e₂.symm) z ∈ Metric.ball c₁ rv ∧
        e₂.symm z ∈ e₁.source :=
    hmem_target.and (hmem_ballm.and (hmem_ballv.and hsource))
  obtain ⟨r', hr', hprop⟩ := Metric.eventually_nhds_iff.mp hev
  have hprop_z : ∀ z ∈ Metric.ball c₂ r',
      z ∈ e₂.target ∧ z ∈ Metric.ball c₂ rₘ ∧
        (e₁ ∘ e₂.symm) z ∈ Metric.ball c₁ rv ∧ e₂.symm z ∈ e₁.source :=
    fun z hz => hprop (Metric.mem_ball.mp hz)
  -- Apply invariance of planar subharmonicity under the local biholomorphism `m`.
  let m : ℂ → ℂ := e₁ ∘ e₂.symm
  let ψ : ℂ → ℂ := e₂ ∘ e₁.symm
  have hm_ana' : AnalyticOnNhd ℂ m (Metric.ball c₂ r') := by
    refine hm_ana.mono fun z hz => ?_
    exact (hprop_z z hz).2.1
  have hmaps : MapsTo m (Metric.ball c₂ r') (Metric.ball c₁ rv) := fun z hz =>
    (hprop_z z hz).2.2.1
  have hleft : ∀ z ∈ Metric.ball c₂ r', ψ (m z) = z := by
    intro z hz
    have hz_data := hprop_z z hz
    have hmem : e₁.symm (m z) = e₂.symm z := e₁.left_inv hz_data.2.2.2
    simp only [m, ψ, Function.comp_apply] at hmem ⊢
    rw [hmem]
    exact e₂.right_inv hz_data.1
  refine ⟨r', rv, hr', hrv, min_le_left _ _, fun z hz => (hprop_z z hz).1, hm_ana', hψV,
    hmaps, hleft, fun z hz => (hprop_z z hz).2.2.2⟩

/-- The transition between two charts of the maximal atlas carries subharmonicity of a coordinate
representative from one chart to the other. -/
private theorem subharmonicOn_ball_of_chart
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ) 1 X) (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) {r : ℝ} (hr : 0 < r)
    (hu : TauCeti.SubharmonicOn (u ∘ e₁.symm) (Metric.ball (e₁ x) r)) :
    ∃ r' > 0, Metric.ball (e₂ x) r' ⊆ e₂.target ∧
      TauCeti.SubharmonicOn (u ∘ e₂.symm) (Metric.ball (e₂ x) r') := by
  obtain ⟨r', rv, hr', _, hrv_le, htarget', hm_ana', hψ_ana', hmaps, hleft, hsource_ball⟩ :=
    exists_chart_transition_ball he₁ he₂ hx₁ hx₂ hr
  have hV_sub : Metric.ball (e₁ x) rv ⊆ Metric.ball (e₁ x) r := Metric.ball_subset_ball hrv_le
  have hcomp : TauCeti.SubharmonicOn ((u ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm))
      (Metric.ball (e₂ x) r') :=
    TauCeti.SubharmonicOn.comp_localBiholomorph (u := u ∘ e₁.symm) (m := e₁ ∘ e₂.symm)
      (ψ := e₂ ∘ e₁.symm) (U := Metric.ball (e₂ x) r') (V := Metric.ball (e₁ x) rv)
      isOpen_ball (hu.mono hV_sub) hm_ana' hψ_ana' hmaps hleft
  have hcongr : TauCeti.SubharmonicOn (u ∘ e₂.symm) (Metric.ball (e₂ x) r') := by
    refine hcomp.congr isOpen_ball fun z hz => ?_
    simp only [Function.comp_apply]
    rw [e₁.left_inv (hsource_ball z hz)]
  exact ⟨r', hr', htarget', hcongr⟩

/-- **Chart independence of subharmonicity at a point.** A function is subharmonic at `x`
exactly when its representative in some (equivalently, any) chart of the holomorphic maximal
atlas at `x` is subharmonic on some coordinate ball around the coordinate of `x`. -/
theorem subharmonicAt_iff_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) :
    SubharmonicAt u x ↔ ∃ r > 0, Metric.ball (e x) r ⊆ e.target ∧
      TauCeti.SubharmonicOn (u ∘ e.symm) (Metric.ball (e x) r) := by
  have hc : chartAt ℂ x ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  constructor
  · rintro ⟨r, hr, _, hu⟩
    exact subharmonicOn_ball_of_chart hc he hcx hx hr hu
  · rintro ⟨r, hr, _, hu⟩
    exact subharmonicOn_ball_of_chart he hc hx hcx hr hu

/-- **Chart independence of subharmonicity on a set.** On an open subset of the source of a chart
of the holomorphic maximal atlas, a function is subharmonic at every point of the set exactly when
its representative in that chart is subharmonic on the image set. -/
theorem subharmonicOn_iff_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hU : IsOpen U)
    (hUe : U ⊆ e.source) :
    SubharmonicOn u U ↔ TauCeti.SubharmonicOn (u ∘ e.symm) (e '' U) := by
  have hUimage : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU hUe
  constructor
  · intro hu
    refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun y hy => ?_
    obtain ⟨z, hzU, rfl⟩ := hy
    have hz : SubharmonicAt u z := (subharmonicOn_def u U).1 hu z hzU
    obtain ⟨r, hr, _, hsub⟩ := (subharmonicAt_iff_of_mem_maximalAtlas he (hUe hzU)).1 hz
    refine ⟨Metric.ball (e z) r, isOpen_ball, mem_ball_self hr, ?_⟩
    exact hsub.mono inter_subset_right
  · intro hu x hx
    have hxU : x ∈ U := hx
    have hx_image : e x ∈ e '' U := ⟨x, hxU, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUimage (e x) hx_image
    refine (subharmonicAt_iff_of_mem_maximalAtlas he (hUe hxU)).2
      ⟨r, hr, hball.trans (e.image_source_eq_target ▸ image_mono hUe), ?_⟩
    exact hu.mono hball

/-- **Chart independence of subharmonicity on a chart domain.** A function is subharmonic at every
point of the source of a chart of the holomorphic maximal atlas exactly when its representative
in that chart is subharmonic on the chart target. -/
theorem subharmonicOn_iff_of_mem_maximalAtlas_source [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    SubharmonicOn u e.source ↔ TauCeti.SubharmonicOn (u ∘ e.symm) e.target := by
  have h := subharmonicOn_iff_of_mem_maximalAtlas (u := u) he e.open_source subset_rfl
  rwa [e.image_source_eq_target] at h

/-! ### Elementary properties -/

/-- Subharmonicity on a set is monotone in the set. -/
theorem SubharmonicOn.mono (hu : SubharmonicOn u U) (hVU : V ⊆ U) : SubharmonicOn u V :=
  fun x hx => hu x (hVU hx)

/-- Subharmonicity is a local property: if every point of `U` has an open neighbourhood on which
the function is subharmonic (relative to `U`), then it is subharmonic on `U`. -/
theorem SubharmonicOn.of_locally {u : X → ℝ} {U : Set X}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ SubharmonicOn u (U ∩ V)) : SubharmonicOn u U :=
  fun x hx => by
    obtain ⟨V, _, hxV, huV⟩ := h x hx
    exact huV x ⟨hx, hxV⟩

/-! ### Continuity and closure properties -/

/-- A function harmonic at `x` is harmonic in the preferred chart on some coordinate ball around
the coordinate of `x`. -/
private theorem exists_ball_harmonicOnNhd (hf : HarmonicAt u x) :
    ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      InnerProductSpace.HarmonicOnNhd (u ∘ (chartAt ℂ x).symm)
        (Metric.ball (chartAt ℂ x x) r) := by
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hreal : InnerProductSpace.HarmonicAt (u ∘ c.symm) (c x) := (harmonicAt_def u x).1 hf
  have htarget : ∀ᶠ z in 𝓝 (c x), z ∈ c.target := c.open_target.mem_nhds (c.map_source hcx)
  obtain ⟨r, hr, hprop⟩ := Metric.eventually_nhds_iff.mp (htarget.and hreal.eventually)
  exact ⟨r, hr, fun z hz => (hprop (Metric.mem_ball.mp hz)).1,
    fun z hz => (hprop (Metric.mem_ball.mp hz)).2⟩

/-- A harmonic function on a Riemann surface is subharmonic. -/
theorem HarmonicOnNhd.subharmonicOn (hf : HarmonicOnNhd u U) :
    SubharmonicOn u U := by
  intro x hx
  obtain ⟨r, hr, hball, hg⟩ :=
    exists_ball_harmonicOnNhd ((harmonicOnNhd_def u U).1 hf x hx)
  exact ⟨r, hr, hball, InnerProductSpace.HarmonicOnNhd.subharmonicOn hg⟩

/-- A function subharmonic at `x` is continuous at `x`. -/
theorem SubharmonicAt.continuousAt (hf : SubharmonicAt u x) : ContinuousAt u x := by
  obtain ⟨r, hr, hball, hu⟩ := hf
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hgc : ContinuousAt (u ∘ c.symm) (c x) :=
    hu.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hr))
  have hcomp : ContinuousAt (fun y => (u ∘ c.symm) (c y)) x :=
    hgc.comp (c.continuousAt hcx)
  have heq : (fun y => (u ∘ c.symm) (c y)) =ᶠ[𝓝 x] u := by
    filter_upwards [c.open_source.mem_nhds hcx] with y hy
    simp only [Function.comp_apply]
    rw [c.left_inv hy]
  exact hcomp.congr heq

/-- A function subharmonic on a set is continuous on that set. -/
theorem SubharmonicOn.continuousOn (hu : SubharmonicOn u U) : ContinuousOn u U :=
  fun x hx => (hu x hx).continuousAt.continuousWithinAt

/-- The pointwise maximum of two functions subharmonic at `x` is subharmonic at `x`. -/
theorem SubharmonicAt.sup (hu : SubharmonicAt u x) (hv : SubharmonicAt v x) :
    SubharmonicAt (u ⊔ v) x := by
  obtain ⟨r₁, hr₁, hball₁, hsub₁⟩ := hu
  obtain ⟨r₂, hr₂, hball₂, hsub₂⟩ := hv
  set c := chartAt ℂ x
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball : Metric.ball (c x) r ⊆ c.target :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  refine ⟨r, hr, hball, ?_⟩
  have hsup := (hsub₁.mono (Metric.ball_subset_ball (min_le_left _ _))).sup
    (hsub₂.mono (Metric.ball_subset_ball (min_le_right _ _))) isOpen_ball
  refine hsup.congr isOpen_ball fun z _ => ?_
  simp only [Function.comp_apply, Pi.sup_apply]
  rfl

/-- The pointwise maximum of two subharmonic functions on a set is subharmonic. -/
theorem SubharmonicOn.sup (hu : SubharmonicOn u U) (hv : SubharmonicOn v U) :
    SubharmonicOn (u ⊔ v) U :=
  fun x hx => (hu x hx).sup (hv x hx)

/-- A nonnegative multiple of a function subharmonic at `x` is subharmonic at `x`. -/
theorem SubharmonicAt.const_smul (hu : SubharmonicAt u x) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicAt (c • u) x := by
  obtain ⟨r, hr, hball, hsub⟩ := hu
  refine ⟨r, hr, hball, ?_⟩
  refine (hsub.const_smul hc).congr isOpen_ball fun z _ => ?_
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]

/-- A nonnegative multiple of a subharmonic function on a set is subharmonic. -/
theorem SubharmonicOn.const_smul (hu : SubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicOn (c • u) U :=
  fun x hx => (hu x hx).const_smul hc

/-- Subtracting a harmonic function from a function subharmonic on `U` gives a subharmonic
function on `U`. -/
theorem SubharmonicOn.sub_harmonicOnNhd (hu : SubharmonicOn u U) (hh : HarmonicOnNhd h U) :
    SubharmonicOn (u - h) U := by
  intro x hx
  obtain ⟨r₁, hr₁, hball₁, hsub₁⟩ := hu x hx
  obtain ⟨r₂, hr₂, hball₂, hharm₂⟩ :=
    exists_ball_harmonicOnNhd (u := h) ((harmonicOnNhd_def h U).1 hh x hx)
  set c := chartAt ℂ x
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball : Metric.ball (c x) r ⊆ c.target :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  refine ⟨r, hr, hball, ?_⟩
  have hsub := (hsub₁.mono (Metric.ball_subset_ball (min_le_left _ _))).sub_harmonicOnNhd
    (hharm₂.mono (Metric.ball_subset_ball (min_le_right _ _))) isOpen_ball
  refine hsub.congr isOpen_ball fun z _ => ?_
  simp only [Function.comp_apply, Pi.sub_apply]
  rfl

/-- Two functions equal near a point have the same subharmonicity at that point. -/
theorem SubharmonicAt.congr_of_eventuallyEq (hu : SubharmonicAt u x)
    (h : v =ᶠ[𝓝 x] u) : SubharmonicAt v x := by
  obtain ⟨r, hr, hball, hsub⟩ := hu
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hchart : (v ∘ c.symm) =ᶠ[𝓝 (c x)] (u ∘ c.symm) :=
    h.comp_tendsto (c.tendsto_symm hcx)
  obtain ⟨r', hr', hprop⟩ := Metric.eventually_nhds_iff.mp
    (hchart.and (Metric.ball_mem_nhds (c x) hr))
  have hball' : Metric.ball (c x) r' ⊆ Metric.ball (c x) r := by
    intro y hy
    exact (hprop (Metric.mem_ball.mp hy)).2
  have heq' : EqOn (v ∘ c.symm) (u ∘ c.symm) (Metric.ball (c x) r') :=
    fun y hy => (hprop (Metric.mem_ball.mp hy)).1
  exact ⟨r', hr', hball'.trans hball, (hsub.mono hball').congr isOpen_ball heq'⟩

/-- On an open set, a function equal to a subharmonic function is subharmonic. -/
theorem SubharmonicOn.congr (hu : SubharmonicOn u U) (hU : IsOpen U) (h : EqOn v u U) :
    SubharmonicOn v U :=
  fun x hx => (hu x hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy => h hy)

/-! ### The strong maximum principle for subharmonic functions -/

/-- A continuous function on a closed ball that is bounded above by `M` on the open ball has
disc average at most `M`. -/
private theorem setAverage_le_of_forall_le {u : ℂ → ℝ} {x : ℂ} {r M : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (Metric.closedBall x r))
    (hle : ∀ y ∈ Metric.ball x r, u y ≤ M) :
    (⨍ y in Metric.ball x r, u y) ≤ M := by
  have hpos : 0 < (volume : Measure ℂ).real (Metric.ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hint : IntegrableOn u (Metric.ball x r) volume :=
    (hcont.integrableOn_compact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall
  have hintM : IntegrableOn (fun _ : ℂ => M) (Metric.ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
  calc ∫ y in Metric.ball x r, u y ∂volume
      ≤ ∫ _ in Metric.ball x r, M ∂volume :=
        setIntegral_mono_on hint hintM measurableSet_ball fun y hy => hle y hy
    _ = (volume : Measure ℂ).real (Metric.ball x r) * M := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private theorem eqOn_const_of_setAverage_eq {u : ℂ → ℝ} {x : ℂ} {r M : ℝ} (hr : 0 < r)
    (hcont_closed : ContinuousOn u (Metric.closedBall x r))
    (hcont_ball : ContinuousOn u (Metric.ball x r))
    (hle : ∀ y ∈ Metric.ball x r, u y ≤ M)
    (havg : (⨍ y in Metric.ball x r, u y) = M) :
    ∀ y ∈ Metric.ball x r, u y = M := by
  let g : ℂ → ℝ := fun y => M - u y
  have hg_cont : ContinuousOn g (Metric.ball x r) := continuousOn_const.sub hcont_ball
  have hg_nonneg : ∀ y ∈ Metric.ball x r, 0 ≤ g y := fun y hy => sub_nonneg.mpr (hle y hy)
  have hpos : 0 < (volume : Measure ℂ).real (Metric.ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hu_int : IntegrableOn u (Metric.ball x r) volume :=
    (hcont_closed.integrableOn_compact (isCompact_closedBall x r)).mono_set
      Metric.ball_subset_closedBall
  have hconst_int : IntegrableOn (fun _ : ℂ => M) (Metric.ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hg_int : IntegrableOn g (Metric.ball x r) volume := hconst_int.sub hu_int
  have havg_mul : (volume : Measure ℂ).real (Metric.ball x r) * M =
      ∫ y in Metric.ball x r, u y ∂volume := by
    have h := congrArg (fun a => (volume : Measure ℂ).real (Metric.ball x r) * a) havg
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h
    exact h.symm
  have hInt_zero : ∫ y in Metric.ball x r, g y ∂volume = 0 := by
    simp only [g]
    rw [integral_sub hconst_int hu_int, setIntegral_const, smul_eq_mul, havg_mul, sub_self]
  have hg_zero : g =ᵐ[volume.restrict (Metric.ball x r)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_ball hg_nonneg) hg_int).1 hInt_zero
  have hg_eqon : EqOn g 0 (Metric.ball x r) :=
    Measure.eqOn_of_ae_eq hg_zero hg_cont continuousOn_const fun y hy =>
      subset_closure (by rwa [isOpen_ball.interior_eq])
  intro y hy
  have hy0 := hg_eqon hy
  simp only [g, Pi.zero_apply, sub_eq_zero] at hy0
  exact hy0.symm

/-- **Local constancy at a maximum for planar subharmonic functions.** A subharmonic function on
an open subset of `ℂ` that attains a local maximum at `x` is constant on a neighbourhood of `x`. -/
private theorem SubharmonicOn.eqOn_const_of_isLocalMax_ball {u : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hu : TauCeti.SubharmonicOn u V) {x : ℂ} (hx : x ∈ V) (hmax : IsLocalMax u x) :
    ∃ r > 0, Metric.ball x r ⊆ V ∧ ∀ y ∈ Metric.ball x r, u y = u x := by
  have hVn : ∀ᶠ y in 𝓝 x, y ∈ V := hV.mem_nhds hx
  have hev : ∀ᶠ y in 𝓝 x, y ∈ V ∧ u y ≤ u x := hVn.and hmax
  obtain ⟨r0, hr0, hprop⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r, hmean, hr_pos, hr_lt⟩ :=
    (hu.frequently_le_setAverage x hx).and_eventually (Ioo_mem_nhdsGT hr0) |>.exists
  have hballV : Metric.ball x r ⊆ V := fun y hy => by
    have hy' : dist y x < r0 := by have := Metric.mem_ball.mp hy; linarith
    exact (hprop hy').1
  have hle : ∀ y ∈ Metric.ball x r, u y ≤ u x := fun y hy => by
    have hy' : dist y x < r0 := by have := Metric.mem_ball.mp hy; linarith
    exact (hprop hy').2
  have hcont_closed : ContinuousOn u (Metric.closedBall x r) :=
    hu.continuousOn.mono fun y hy => by
      have hy' : dist y x < r0 := by
        have := Metric.mem_closedBall.mp hy
        linarith
      exact (hprop hy').1
  have hcont_ball : ContinuousOn u (Metric.ball x r) := hu.continuousOn.mono hballV
  have havg_le : (⨍ y in Metric.ball x r, u y) ≤ u x :=
    setAverage_le_of_forall_le hr_pos hcont_closed hle
  have havg_eq : (⨍ y in Metric.ball x r, u y) = u x := le_antisymm havg_le hmean
  exact ⟨r, hr_pos, hballV, eqOn_const_of_setAverage_eq hr_pos hcont_closed hcont_ball hle havg_eq⟩

open Classical in
/-- **Local constancy at a maximum for surface subharmonic functions.** A subharmonic function on
an open subset of a Riemann surface that attains a local maximum at `x₀` is constant on a
neighbourhood of `x₀` contained in the domain. -/
theorem SubharmonicOn.exists_eqOn_const_of_isLocalMax {U : Set X} {u : X → ℝ} (hU : IsOpen U)
    (hu : SubharmonicOn u U) {x₀ : X} (hx₀ : x₀ ∈ U) (hmax : IsLocalMax u x₀) :
    ∃ V ∈ 𝓝 x₀, V ⊆ U ∧ ∀ y ∈ V, u y = u x₀ := by
  obtain ⟨r, hr, hball_target, hsub⟩ := hu x₀ hx₀
  set c := chartAt ℂ x₀
  have hcx : x₀ ∈ c.source := mem_chart_source ℂ x₀
  have hpre : ∀ᶠ z in 𝓝 (c x₀), c.symm z ∈ U :=
    (c.tendsto_symm hcx).eventually (hU.mem_nhds hx₀)
  obtain ⟨ρ, hρ, hρprop⟩ := Metric.eventually_nhds_iff.mp hpre
  set r' : ℝ := min r ρ
  have hr' : 0 < r' := lt_min hr hρ
  have hball_r' : Metric.ball (c x₀) r' ⊆ Metric.ball (c x₀) r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hpre_ball : Metric.ball (c x₀) r' ⊆ c.symm ⁻¹' U := fun z hz =>
    hρprop (by
      have hz' : dist z (c x₀) < r' := Metric.mem_ball.mp hz
      have hle : r' ≤ ρ := min_le_right _ _
      linarith)
  have hlocal_max : IsLocalMax (u ∘ c.symm) (c x₀) := by
    have h : ∀ᶠ z in 𝓝 (c x₀), u (c.symm z) ≤ u x₀ :=
      (c.tendsto_symm hcx).eventually hmax
    have hcx_eq : c.symm (c x₀) = x₀ := c.left_inv hcx
    filter_upwards [h] with z hz
    simpa only [Function.comp_apply, hcx_eq] using hz
  obtain ⟨s, hs, hball_s_target, hconst⟩ :=
    TauCeti.RiemannSurface.SubharmonicOn.eqOn_const_of_isLocalMax_ball
      (u := u ∘ c.symm) (V := Metric.ball (c x₀) r') isOpen_ball (hsub.mono hball_r')
      (mem_ball_self hr') hlocal_max
  have hs_sub : Metric.ball (c x₀) s ⊆ c.symm ⁻¹' U := by
    intro z hz
    exact hpre_ball (hball_s_target hz)
  let V : Set X := c.source ∩ c ⁻¹' Metric.ball (c x₀) s
  have hV_nhds : V ∈ 𝓝 x₀ := by
    refine Filter.inter_mem (c.open_source.mem_nhds hcx) ?_
    exact (c.continuousAt hcx).preimage_mem_nhds (Metric.ball_mem_nhds (c x₀) hs)
  refine ⟨V, hV_nhds, fun y hy => ?_, ?_⟩
  · have hyU : c.symm (c y) ∈ U := hs_sub hy.2
    simpa only [c.left_inv hy.1] using hyU
  · intro y hy
    have hy_source : y ∈ c.source := hy.1
    have hy_ball : c y ∈ Metric.ball (c x₀) s := hy.2
    have hval := hconst (c y) hy_ball
    simp only [Function.comp_apply, c.left_inv hy_source] at hval
    have hcx_eq : c.symm (c x₀) = x₀ := c.left_inv hcx
    simpa only [hcx_eq] using hval

/-- **Strong maximum principle for surface subharmonic functions.** A subharmonic function on a
preconnected open subset of a Riemann surface that attains its maximum at a point of the set is
constant on the set. -/
theorem SubharmonicOn.eqOn_const_of_isMaxOn {U : Set X} {u : X → ℝ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hu : SubharmonicOn u U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (hmax : IsMaxOn u U x₀) : EqOn u (Function.const X (u x₀)) U := by
  let S : Set X := {y | y ∈ U ∧ u y = u x₀}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hyM⟩
    have hmax_y : IsMaxOn u U y := by
      intro z hz
      rw [hyM]
      exact hmax hz
    have hloc : IsLocalMax u y := hmax_y.isLocalMax (hU.mem_nhds hyU)
    obtain ⟨V, hV, hVU, hVeq⟩ := hu.exists_eqOn_const_of_isLocalMax hU hyU hloc
    refine Filter.mem_of_superset hV fun z hz => ?_
    exact ⟨hVU hz, (hVeq z hz).trans hyM⟩
  have hS_closed : closure S ∩ U ⊆ S := by
    rintro y ⟨hycl, hyU⟩
    have hne : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
    have hcont : Tendsto u (𝓝[S] y) (𝓝 (u y)) :=
      ((hu.continuousOn.continuousAt (hU.mem_nhds hyU)).tendsto).mono_left
        nhdsWithin_le_nhds
    have hconst : Tendsto u (𝓝[S] y) (𝓝 (u x₀)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hz.2.symm
    have hy_eq : u y = u x₀ := tendsto_nhds_unique hcont hconst
    exact ⟨hyU, hy_eq⟩
  have hsub : U ⊆ S :=
    hUc.subset_of_closure_inter_subset hS_open ⟨x₀, ⟨hx₀, hx₀, rfl⟩⟩ hS_closed
  intro y hy
  exact (hsub hy).2

/-- **Comparison principle for surface subharmonic functions.** Let `U` be a preconnected open
subset of a Riemann surface with compact closure and nonempty frontier, let `u` be subharmonic on
`U` and `h` harmonic on `U`, both continuous on `closure U`. If `u ≤ h` on `frontier U`, then
`u ≤ h` on `closure U`. -/
theorem SubharmonicOn.le_of_le_frontier {U : Set X} {u h : X → ℝ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hK : IsCompact (closure U)) (hne : (frontier U).Nonempty)
    (hu : SubharmonicOn u U) (huc : ContinuousOn u (closure U)) (hh : HarmonicOnNhd h U)
    (hhc : ContinuousOn h (closure U))
    (hle : ∀ x ∈ frontier U, u x ≤ h x) :
    ∀ x ∈ closure U, u x ≤ h x := by
  let w : X → ℝ := u - h
  have hw_sub : SubharmonicOn w U := hu.sub_harmonicOnNhd hh
  have hw_cont : ContinuousOn w (closure U) := huc.sub hhc
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hxcl, hxpos⟩ := hnot
  have hwz_pos : ∃ z ∈ closure U, 0 < w z := by
    refine ⟨x, hxcl, ?_⟩
    simp only [w, Pi.sub_apply]
    linarith
  obtain ⟨z, hzcl, hzmax⟩ := hK.exists_isMaxOn ⟨x, hxcl⟩ hw_cont
  have hz_pos : 0 < w z := by
    obtain ⟨x', hx'cl, hx'pos⟩ := hwz_pos
    exact lt_of_lt_of_le hx'pos (hzmax hx'cl)
  have hzU : z ∈ U := by
    by_contra hzU
    have hzfront : z ∈ frontier U := hU.frontier_eq ▸ ⟨hzcl, hzU⟩
    have : w z ≤ 0 := by
      simp only [w, Pi.sub_apply]
      linarith [hle z hzfront]
    linarith
  have hw_max : IsMaxOn w U z := fun y hy => hzmax (subset_closure hy)
  have hconst : EqOn w (Function.const X (w z)) U :=
    hw_sub.eqOn_const_of_isMaxOn hU hUc hzU hw_max
  obtain ⟨p, hp⟩ := hne
  have hpcl : p ∈ closure U := frontier_subset_closure hp
  have hne_nhds : (𝓝[U] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have htend : Tendsto w (𝓝[U] p) (𝓝 (w p)) :=
    ((hw_cont p hpcl).mono subset_closure).tendsto
  have hconst_tend : Tendsto w (𝓝[U] p) (𝓝 (w z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hconst hy).symm
  have hp_eq : w p = w z := tendsto_nhds_unique htend hconst_tend
  have : w p ≤ 0 := by
    simp only [w, Pi.sub_apply]
    linarith [hle p hp]
  linarith

end TauCeti.RiemannSurface
