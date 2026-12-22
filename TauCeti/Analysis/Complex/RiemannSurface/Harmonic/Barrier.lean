/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Subharmonic
public import TauCeti.Analysis.Complex.Harmonic.Barrier

/-!
# Barriers and the local barrier criterion on a Riemann surface

This file defines barriers and local barriers on a Riemann surface, transports the planar local
barrier criterion to chart coordinates, and constructs concrete barriers from planar barriers on
coordinate balls.

## Main declarations

* `TauCeti.RiemannSurface.IsBarrierAt D p b`: a barrier at `p ∈ frontier D` for a domain `D` on a
  Riemann surface.
* `TauCeti.RiemannSurface.IsLocalBarrierAt U p b`: a barrier on `U ∩ V` for some neighborhood `V`
  of `p`; `IsBarrierAt.isLocalBarrierAt` and `IsLocalBarrierAt.exists_chart_ball` relate the two
  notions.
* `TauCeti.RiemannSurface.IsBarrierAt.eventually_le_of_chart` and
  `TauCeti.RiemannSurface.IsBarrierAt.eventually_le_of_chart_forall`: the chart-local upper
  barrier criterion, obtained from the planar criterion in `TauCeti.IsPlaneBarrier.eventually_le`.
* `TauCeti.RiemannSurface.isBarrierAt_chart_ball_zero_one`,
  `TauCeti.RiemannSurface.isBarrierAt_chart_of_planar_barrier` and
  `TauCeti.RiemannSurface.isBarrierAt_chart_tangentBall`: concrete barriers on coordinate balls,
  including the tangent-disc barrier `z ↦ Im z`.
* `TauCeti.RiemannSurface.IsBarrierAt.exists_pos_le_of_chart_dist_ge`: a barrier is bounded below
  away from the boundary point in chart coordinates.
-/

public section

open Filter InnerProductSpace IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A **barrier at `p` for a domain `D`** on a Riemann surface is a function harmonic on `D`,
continuous on `closure D`, vanishing at `p`, and strictly positive on `closure D \ {p}`. -/
structure IsBarrierAt (D : Set X) (p : X) (b : X → ℝ) : Prop where
  /-- The barrier is harmonic on the domain. -/
  harmonic : HarmonicOnNhd b D
  /-- The barrier is continuous up to the closure of the domain. -/
  continuousOn : ContinuousOn b (closure D)
  /-- The barrier vanishes at the boundary point. -/
  eq_zero : b p = 0
  /-- The barrier is strictly positive on the closure away from the boundary point. -/
  pos : ∀ x ∈ closure D, x ≠ p → 0 < b x

/-- A barrier is nonnegative on the closure of its domain. -/
theorem IsBarrierAt.nonneg {D : Set X} {p : X} {b : X → ℝ} (hb : IsBarrierAt D p b)
    {x : X} (hx : x ∈ closure D) : 0 ≤ b x := by
  by_cases hxp : x = p
  · rw [hxp, hb.eq_zero]
  · exact (hb.pos x hx hxp).le

/-- A barrier on a larger domain restricts to a barrier on any smaller domain. -/
theorem IsBarrierAt.mono {D E : Set X} {p : X} {b : X → ℝ} (hb : IsBarrierAt E p b)
    (hDE : D ⊆ E) : IsBarrierAt D p b where
  harmonic := hb.harmonic.mono hDE
  continuousOn := hb.continuousOn.mono (closure_mono hDE)
  eq_zero := hb.eq_zero
  pos := fun x hx hxne => hb.pos x (closure_mono hDE hx) hxne

omit [ChartedSpace ℂ X] in
/-- A chart maps the closure of a set contained in its source onto the closure of its image. -/
theorem image_closure_eq_of_closure_subset {e : OpenPartialHomeomorph X ℂ} {D : Set X}
    (hK : IsCompact (closure D)) (hDsrc : closure D ⊆ e.source) :
    closure (e '' D) = e '' closure D := by
  have hcont : ContinuousOn e (closure D) := e.continuousOn.mono hDsrc
  have hclosed : IsClosed (e '' closure D) :=
    (hK.image_of_continuousOn hcont).isClosed
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) hclosed) ?_
  rintro _ ⟨y, hycl, rfl⟩
  refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
  have hcont_y : ContinuousAt e y := e.continuousAt (hDsrc hycl)
  have hmem : {w | e w ∈ Metric.ball (e y) δ} ∈ 𝓝 y :=
    hcont_y.preimage_mem_nhds (Metric.ball_mem_nhds (e y) hδ)
  obtain ⟨w, hwev, hwD⟩ := mem_closure_iff_nhds.mp hycl _ hmem
  change e w ∈ Metric.ball (e y) δ at hwev
  exact ⟨e w, ⟨w, hwD, rfl⟩, by
    rw [Metric.mem_ball] at hwev
    rw [dist_comm (e y) (e w)]
    exact hwev⟩

omit [ChartedSpace ℂ X] in
/-- A chart maps the frontier of an open set with closure in its source onto the frontier of its
image. -/
theorem image_frontier_eq_of_closure_subset {e : OpenPartialHomeomorph X ℂ} {D : Set X}
    (hD : IsOpen D) (hK : IsCompact (closure D)) (hDsrc : closure D ⊆ e.source) :
    frontier (e '' D) = e '' frontier D := by
  have hcl : closure (e '' D) = e '' closure D :=
    image_closure_eq_of_closure_subset hK hDsrc
  have hΩopen : IsOpen (e '' D) :=
    e.isOpen_image_of_subset_source hD (subset_trans subset_closure hDsrc)
  have hDinj : Set.InjOn e (closure D) := fun x hx y hy hxy =>
    (e.left_inv (hDsrc hx)).symm.trans (by rw [hxy, e.left_inv (hDsrc hy)])
  rw [hD.frontier_eq, hΩopen.frontier_eq, hcl]
  ext z
  constructor
  · rintro ⟨⟨y, hycl, rfl⟩, hznot⟩
    have hyD : y ∉ D := fun hyD => hznot ⟨y, hyD, rfl⟩
    exact ⟨y, ⟨hycl, hyD⟩, rfl⟩
  · rintro ⟨y, ⟨hycl, hyD⟩, rfl⟩
    refine ⟨⟨y, hycl, rfl⟩, ?_⟩
    rintro ⟨w, hwD, hwe⟩
    have hwy : w = y := hDinj (subset_closure hwD) hycl hwe
    exact hyD (hwy ▸ hwD)

open Classical in
/-- The chart representative of a surface barrier is a planar barrier. -/
private theorem IsBarrierAt.isPlaneBarrier_chart [IsManifold 𝓘(ℂ) 1 X]
    {D : Set X} {p : X} {b : X → ℝ} (hb : IsBarrierAt D p b)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hDsrc : closure D ⊆ e.source) (hK : IsCompact (closure D))
    (hp : p ∈ frontier D) :
    IsPlaneBarrier (e '' D) (e p) (b ∘ e.symm) := by
  have hDsub : D ⊆ e.source := subset_trans subset_closure hDsrc
  have hp_src : p ∈ e.source := hDsrc (frontier_subset_closure hp)
  have hcl : closure (e '' D) = e '' closure D :=
    image_closure_eq_of_closure_subset hK hDsrc
  have hsymm_cont : ContinuousOn e.symm (closure (e '' D)) := by
    refine e.symm.continuousOn.mono ?_
    rw [hcl]
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source (hDsrc hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (harmonicOnNhd_iff_of_mem_maximalAtlas (f := b) he hDsub).1 hb.harmonic
  · refine hb.continuousOn.comp hsymm_cont fun z hz => ?_
    rw [hcl] at hz
    rcases hz with ⟨y, hy, rfl⟩
    simpa only [e.left_inv (hDsrc hy)] using hy
  · rw [Function.comp_apply, e.left_inv hp_src]
    exact hb.eq_zero
  · intro z hz hzne
    rw [hcl] at hz
    rcases hz with ⟨y, hy, rfl⟩
    have hysrc : y ∈ e.source := hDsrc hy
    have hb0 : b (e.symm (e y)) = b y := by rw [e.left_inv hysrc]
    have hyne : y ≠ p := fun hyp => hzne (by rw [hyp])
    have hpos : 0 < b y := hb.pos y hy hyne
    simpa only [Function.comp_apply, hb0] using hpos

omit [ChartedSpace ℂ X] in
open Classical in
/-- Pull back a boundary estimate from chart coordinates to the surface. -/
private theorem eventually_le_of_chart_pullback
    {D : Set X} {p : X} {e : OpenPartialHomeomorph X ℂ} {u g : X → ℝ}
    (hDsub : D ⊆ e.source) (hp_src : p ∈ e.source)
    (hP : ∀ ε > 0, ∀ᶠ z in 𝓝[e '' D] (e p), u (e.symm z) ≤ g p + ε) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[D] p, u x ≤ g p + ε := by
  intro ε hε
  have hP' : ∀ᶠ z in 𝓝 (e p), z ∈ e '' D → u (e.symm z) ≤ g p + ε :=
    eventually_nhdsWithin_iff.mp (hP ε hε)
  have hcont_ev : ∀ᶠ x in 𝓝 p, e x ∈ e '' D → u (e.symm (e x)) ≤ g p + ε :=
    (e.continuousAt hp_src).eventually hP'
  have hD_ev : ∀ᶠ x in 𝓝[D] p, e x ∈ e '' D → u (e.symm (e x)) ≤ g p + ε := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hcont_ev] with x hx _
    exact hx
  filter_upwards [self_mem_nhdsWithin, hD_ev] with x hxD hx
  have hxΩ : e x ∈ e '' D := ⟨x, hxD, rfl⟩
  have hval := hx hxΩ
  simpa only [e.left_inv (hDsub hxD)] using hval

open Classical in
omit [ChartedSpace ℂ X] in
/-- A function continuous within the frontier of `D` at `p` pulls back to a function continuous
within the frontier of the chart image at `e p`. -/
private theorem continuousWithinAt_comp_symm {D : Set X} {p : X}
    {e : OpenPartialHomeomorph X ℂ} (hD : IsOpen D) (hK : IsCompact (closure D))
    (hDsrc : closure D ⊆ e.source) (hp : p ∈ frontier D) {g : X → ℝ}
    (hg : ContinuousWithinAt g (frontier D) p) :
    ContinuousWithinAt (g ∘ e.symm) (frontier (e '' D)) (e p) := by
  have hp_src : p ∈ e.source := hDsrc (frontier_subset_closure hp)
  have hfr : frontier (e '' D) = e '' frontier D :=
    image_frontier_eq_of_closure_subset hD hK hDsrc
  have htend_symm : Tendsto e.symm (𝓝[frontier (e '' D)] (e p)) (𝓝[frontier D] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt e.symm (e p) := e.symm.continuousAt (e.map_source hp_src)
      have h1 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
        simpa only [e.left_inv hp_src] using hcont.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      filter_upwards with z hz
      rw [hfr] at hz
      rcases hz with ⟨x, hx, rfl⟩
      simpa only [e.left_inv (hDsrc (frontier_subset_closure hx))] using hx
  have hcomp := hg.tendsto.comp htend_symm
  have hpt : (g ∘ e.symm) (e p) = g p := by
    simp only [Function.comp_apply, e.left_inv hp_src]
  simpa only [ContinuousWithinAt, hpt] using hcomp

open Classical in
/-- **Chart-local upper barrier criterion on a Riemann surface.** If `b` is a barrier at
`p ∈ frontier D`, `u` is subharmonic on `D` and continuous on `closure D`, bounded above by `M`
on `closure D`, bounded by `g` on `frontier D`, and `g` is continuous at `p`, then `u` approaches
at most `g p` at `p` from inside `D`. The hypotheses are stated in a chart `e` containing
`closure D`; the conclusion is intrinsic. -/
theorem IsBarrierAt.eventually_le_of_chart [IsManifold 𝓘(ℂ) 1 X]
    {D : Set X} {p : X} {b : X → ℝ} (hb : IsBarrierAt D p b)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hD : IsOpen D) (hDsrc : closure D ⊆ e.source) (hK : IsCompact (closure D))
    (hp : p ∈ frontier D) {u g : X → ℝ} (hu : SubharmonicOn u D)
    (huc : ContinuousOn u (closure D)) {M : ℝ} (hM : ∀ x ∈ closure D, u x ≤ M)
    (hle : ∀ x ∈ frontier D, u x ≤ g x) (hg : ContinuousWithinAt g (frontier D) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[D] p, u x ≤ g p + ε := by
  have hDsub : D ⊆ e.source := subset_trans subset_closure hDsrc
  have hp_src : p ∈ e.source := hDsrc (frontier_subset_closure hp)
  let Ω : Set ℂ := e '' D
  have hΩopen : IsOpen Ω := e.isOpen_image_of_subset_source hD hDsub
  have hcl : closure Ω = e '' closure D := image_closure_eq_of_closure_subset hK hDsrc
  have hfr : frontier Ω = e '' frontier D :=
    image_frontier_eq_of_closure_subset hD hK hDsrc
  have hKΩ : IsCompact (closure Ω) := by
    rw [hcl]
    exact hK.image_of_continuousOn (e.continuousOn.mono hDsrc)
  have hpΩ : e p ∈ frontier Ω := by
    rw [hfr]
    exact ⟨p, hp, rfl⟩
  have hsymm_cont : ContinuousOn e.symm (closure Ω) := by
    refine e.symm.continuousOn.mono ?_
    rw [hcl]
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source (hDsrc hy)
  have hB0 : IsPlaneBarrier Ω (e p) (b ∘ e.symm) :=
    hb.isPlaneBarrier_chart he hDsrc hK hp
  have hu0 : TauCeti.SubharmonicOn (u ∘ e.symm) Ω :=
    (subharmonicOn_iff_of_mem_maximalAtlas (u := u) he hD hDsub).1 hu
  have huc0 : ContinuousOn (u ∘ e.symm) (closure Ω) := by
    refine huc.comp hsymm_cont fun z hz => ?_
    rw [hcl] at hz
    rcases hz with ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, e.left_inv (hDsrc hy)] using hy
  have hM0 : ∀ z ∈ closure Ω, u (e.symm z) ≤ M := by
    intro z hz
    rw [hcl] at hz
    rcases hz with ⟨y, hy, rfl⟩
    simpa only [e.left_inv (hDsrc hy)] using hM y hy
  have hle0 : ∀ z ∈ frontier Ω, u (e.symm z) ≤ g (e.symm z) := by
    intro z hz
    rw [hfr] at hz
    rcases hz with ⟨y, hy, rfl⟩
    simpa only [e.left_inv (hDsrc (frontier_subset_closure hy))] using hle y hy
  have hg0 : ContinuousWithinAt (g ∘ e.symm) (frontier Ω) (e p) := by
    have h := continuousWithinAt_comp_symm hD hK hDsrc hp hg
    simpa only [← hfr] using h
  have hP : ∀ ε > 0, ∀ᶠ z in 𝓝[Ω] (e p), u (e.symm z) ≤ g p + ε := by
    intro ε hε
    have hcomp : g (e.symm (e p)) = g p := by rw [e.left_inv hp_src]
    filter_upwards [hB0.eventually_le hΩopen hKΩ hpΩ hu0 huc0 hM0 hle0 hg0 ε hε] with z hz
    simpa only [Function.comp_apply, hcomp] using hz
  exact eventually_le_of_chart_pullback hDsub hp_src hP

omit [ChartedSpace ℂ X] in
open Classical in
/-- Uniform-in-family chart pullback. -/
private theorem eventually_le_of_chart_pullback_forall
    {D : Set X} {p : X} {e : OpenPartialHomeomorph X ℂ} {F : Set (X → ℝ)} {g : X → ℝ}
    (hDsub : D ⊆ e.source) (hp_src : p ∈ e.source)
    (hP : ∀ ε > 0, ∀ᶠ z in 𝓝[e '' D] (e p), ∀ v ∈ F, v (e.symm z) ≤ g p + ε) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[D] p, ∀ v ∈ F, v x ≤ g p + ε := by
  intro ε hε
  have hP' : ∀ᶠ z in 𝓝 (e p), z ∈ e '' D → ∀ v ∈ F, v (e.symm z) ≤ g p + ε :=
    eventually_nhdsWithin_iff.mp (hP ε hε)
  have hcont_ev : ∀ᶠ x in 𝓝 p, e x ∈ e '' D → ∀ v ∈ F, v (e.symm (e x)) ≤ g p + ε :=
    (e.continuousAt hp_src).eventually hP'
  have hD_ev : ∀ᶠ x in 𝓝[D] p, e x ∈ e '' D → ∀ v ∈ F, v (e.symm (e x)) ≤ g p + ε := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hcont_ev] with x hx _
    exact hx
  filter_upwards [self_mem_nhdsWithin, hD_ev] with x hxD hx
  intro v hv
  have hval := hx ⟨x, hxD, rfl⟩ v hv
  simpa only [e.left_inv (hDsub hxD)] using hval

open Classical in
/-- **Uniform chart-local upper barrier criterion on a Riemann surface.** -/
theorem IsBarrierAt.eventually_le_of_chart_forall [IsManifold 𝓘(ℂ) 1 X]
    {D : Set X} {p : X} {b : X → ℝ} (hb : IsBarrierAt D p b)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hD : IsOpen D) (hDsrc : closure D ⊆ e.source) (hK : IsCompact (closure D))
    (hp : p ∈ frontier D) {F : Set (X → ℝ)} {g : X → ℝ} {M : ℝ}
    (hsub : ∀ v ∈ F, SubharmonicOn v D)
    (hcont : ∀ v ∈ F, ContinuousOn v (closure D))
    (hM : ∀ v ∈ F, ∀ x ∈ closure D, v x ≤ M)
    (hle : ∀ v ∈ F, ∀ x ∈ frontier D, v x ≤ g x)
    (hg : ContinuousWithinAt g (frontier D) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[D] p, ∀ v ∈ F, v x ≤ g p + ε := by
  have hDsub : D ⊆ e.source := subset_trans subset_closure hDsrc
  have hp_src : p ∈ e.source := hDsrc (frontier_subset_closure hp)
  let Ω : Set ℂ := e '' D
  have hΩopen : IsOpen Ω := e.isOpen_image_of_subset_source hD hDsub
  have hcl : closure Ω = e '' closure D := image_closure_eq_of_closure_subset hK hDsrc
  have hfr : frontier Ω = e '' frontier D := image_frontier_eq_of_closure_subset hD hK hDsrc
  have hKΩ : IsCompact (closure Ω) := by
    rw [hcl]
    exact hK.image_of_continuousOn (e.continuousOn.mono hDsrc)
  have hpΩ : e p ∈ frontier Ω := by
    rw [hfr]
    exact ⟨p, hp, rfl⟩
  have hB0 : IsPlaneBarrier Ω (e p) (b ∘ e.symm) :=
    hb.isPlaneBarrier_chart he hDsrc hK hp
  let F0 : Set (ℂ → ℝ) := {u | ∃ v ∈ F, v ∘ e.symm = u}
  have hsub0 : ∀ u ∈ F0, TauCeti.SubharmonicOn u Ω := by
    rintro u ⟨v, hv, rfl⟩
    exact (subharmonicOn_iff_of_mem_maximalAtlas (u := v) he hD hDsub).1 (hsub v hv)
  have hcont0 : ∀ u ∈ F0, ContinuousOn u (closure Ω) := by
    rintro u ⟨v, hv, rfl⟩
    refine (hcont v hv).comp (e.symm.continuousOn.mono ?_) fun z hz => ?_
    · rw [hcl]
      rintro _ ⟨y, hy, rfl⟩
      exact e.map_source (hDsrc hy)
    · rw [hcl] at hz
      rcases hz with ⟨y, hy, rfl⟩
      simpa only [Function.comp_apply, e.left_inv (hDsrc hy)] using hy
  have hM0 : ∀ u ∈ F0, ∀ z ∈ closure Ω, u z ≤ M := by
    rintro u ⟨v, hv, rfl⟩ z hz
    rw [hcl] at hz
    rcases hz with ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, e.left_inv (hDsrc hy)] using hM v hv y hy
  have hle0 : ∀ u ∈ F0, ∀ z ∈ frontier Ω, u z ≤ g (e.symm z) := by
    rintro u ⟨v, hv, rfl⟩ z hz
    rw [hfr] at hz
    rcases hz with ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, e.left_inv (hDsrc (frontier_subset_closure hy))]
      using hle v hv y hy
  have hg0 : ContinuousWithinAt (g ∘ e.symm) (frontier Ω) (e p) := by
    have h := continuousWithinAt_comp_symm hD hK hDsrc hp hg
    simpa only [← hfr] using h
  have hP : ∀ ε > 0, ∀ᶠ z in 𝓝[Ω] (e p), ∀ v ∈ F, v (e.symm z) ≤ g p + ε := by
    intro ε hε
    have hcomp : g (e.symm (e p)) = g p := by rw [e.left_inv hp_src]
    filter_upwards [hB0.eventually_le_forall hΩopen hKΩ hpΩ hsub0 hcont0 hM0 hle0 hg0 ε hε]
      with z hz
    intro v hv
    have hval := hz (v ∘ e.symm) ⟨v, hv, rfl⟩
    simpa only [Function.comp_apply, hcomp] using hval
  exact eventually_le_of_chart_pullback_forall hDsub hp_src hP

/-- **Concrete barrier on a coordinate disc.** Let `e` be a chart of the maximal atlas with
`closedBall (0 : ℂ) 1 ⊆ e.target`, and `‖q‖ = 1`. Then
`x ↦ 1 - Re (q * conj (e x))` is a surface barrier at `e.symm q` on the coordinate disc
`e.symm '' ball 0 1`. -/
theorem isBarrierAt_chart_ball_zero_one [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hball : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {q : ℂ} (hq : ‖q‖ = 1) :
    IsBarrierAt (e.symm '' Metric.ball (0 : ℂ) 1) (e.symm q)
      (fun x => 1 - (q * starRingEnd ℂ (e x)).re) := by
  let D : Set X := e.symm '' Metric.ball (0 : ℂ) 1
  let b0 : ℂ → ℝ := fun z => 1 - (q * starRingEnd ℂ z).re
  have hb0 : IsPlaneBarrier (Metric.ball (0 : ℂ) 1) q b0 :=
    isPlaneBarrier_ball_zero_one hq
  have hq_cl : q ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hq.le)
  have hq_tar : q ∈ e.target := hball hq_cl
  have hDsub : D ⊆ e.source := by
    rintro x ⟨w, hw, rfl⟩
    exact e.map_target (hball (Metric.ball_subset_closedBall hw))
  have hKimg : IsCompact (e.symm '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hclsub : closure D ⊆ e.symm '' Metric.closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono Metric.ball_subset_closedBall) hKimg.isClosed
  have hDsrc : closure D ⊆ e.source := by
    refine hclsub.trans ?_
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hball hw)
  have hDimage : e '' D = Metric.ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, ⟨w, hw, hwx⟩, rfl⟩
      have hx : x = e.symm w := hwx.symm
      rw [hx, e.right_inv (hball (Metric.ball_subset_closedBall hw))]
      exact hw
    · intro hz
      refine ⟨e.symm z, ⟨z, hz, rfl⟩, ?_⟩
      exact e.right_inv (hball (Metric.ball_subset_closedBall hz))
  have hclmap : e '' closure D ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro z ⟨x, hx, rfl⟩
    rcases hclsub hx with ⟨w, hw, hwx⟩
    have hxw : x = e.symm w := hwx.symm
    rw [hxw, e.right_inv (hball hw)]
    exact hw
  change IsBarrierAt D (e.symm q) (fun x => b0 (e x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hRHS : InnerProductSpace.HarmonicOnNhd
        (fun z => b0 (e (e.symm z))) (e '' D) := by
      rw [hDimage]
      intro z hz
      have hEq : (fun w => b0 (e (e.symm w))) =ᶠ[𝓝 z] b0 := by
        filter_upwards [e.open_target.mem_nhds
          (hball (Metric.ball_subset_closedBall hz))] with w hw
        simp only [e.right_inv hw]
      exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (hb0.harmonic z hz)
    exact (harmonicOnNhd_iff_of_mem_maximalAtlas (f := fun x => b0 (e x)) he hDsub).2 hRHS
  · exact hb0.continuousOn.comp (e.continuousOn.mono hDsrc)
      (fun x hx => by
        have h := hclmap ⟨x, hx, rfl⟩
        rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
        exact h)
  · have hp : e (e.symm q) = q := e.right_inv hq_tar
    simpa only [b0, hp] using hb0.eq_zero
  · intro x hx hxne
    have hxsrc : x ∈ e.source := hDsrc hx
    have hxcl : e x ∈ Metric.closedBall (0 : ℂ) 1 := hclmap ⟨x, hx, rfl⟩
    have hexne : e x ≠ q := by
      intro h
      apply hxne
      calc x = e.symm (e x) := (e.left_inv hxsrc).symm
        _ = e.symm q := by rw [h]
    have hxcl' : e x ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact hb0.pos (e x) hxcl' hexne

/-- Transport any planar barrier on a coordinate ball to a surface barrier on the corresponding
coordinate disc. -/
theorem isBarrierAt_chart_of_planar_barrier [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {c q : ℂ} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ e.target)
    (hq : q ∈ Metric.closedBall c r) {b0 : ℂ → ℝ} (hb0 : IsPlaneBarrier (Metric.ball c r) q b0) :
    IsBarrierAt (e.symm '' Metric.ball c r) (e.symm q) (fun x => b0 (e x)) := by
  let D : Set X := e.symm '' Metric.ball c r
  have hDsub : D ⊆ e.source := by
    rintro x ⟨w, hw, rfl⟩
    exact e.map_target (hball (Metric.ball_subset_closedBall hw))
  have hKimg : IsCompact (e.symm '' Metric.closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hclsub : closure D ⊆ e.symm '' Metric.closedBall c r :=
    closure_minimal (image_mono Metric.ball_subset_closedBall) hKimg.isClosed
  have hDsrc : closure D ⊆ e.source := by
    refine hclsub.trans ?_
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hball hw)
  have hDimage : e '' D = Metric.ball c r := by
    ext z
    constructor
    · rintro ⟨x, ⟨w, hw, hwx⟩, rfl⟩
      have hx : x = e.symm w := hwx.symm
      rw [hx, e.right_inv (hball (Metric.ball_subset_closedBall hw))]
      exact hw
    · intro hz
      refine ⟨e.symm z, ⟨z, hz, rfl⟩, ?_⟩
      exact e.right_inv (hball (Metric.ball_subset_closedBall hz))
  have hclmap : e '' closure D ⊆ Metric.closedBall c r := by
    rintro z ⟨x, hx, rfl⟩
    rcases hclsub hx with ⟨w, hw, hwx⟩
    have hxw : x = e.symm w := hwx.symm
    rw [hxw, e.right_inv (hball hw)]
    exact hw
  have hq_tar : q ∈ e.target := hball hq
  change IsBarrierAt D (e.symm q) (fun x => b0 (e x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hRHS : InnerProductSpace.HarmonicOnNhd
        (fun z => b0 (e (e.symm z))) (e '' D) := by
      rw [hDimage]
      intro z hz
      have hEq : (fun w => b0 (e (e.symm w))) =ᶠ[𝓝 z] b0 := by
        filter_upwards [e.open_target.mem_nhds
          (hball (Metric.ball_subset_closedBall hz))] with w hw
        simp only [e.right_inv hw]
      exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (hb0.harmonic z hz)
    exact (harmonicOnNhd_iff_of_mem_maximalAtlas (f := fun x => b0 (e x)) he hDsub).2 hRHS
  · exact hb0.continuousOn.comp (e.continuousOn.mono hDsrc)
      (fun x hx => by
        have h := hclmap ⟨x, hx, rfl⟩
        rw [closure_ball c hr.ne']
        exact h)
  · have hp : e (e.symm q) = q := e.right_inv hq_tar
    simpa only [hp] using hb0.eq_zero
  · intro x hx hxne
    have hxsrc : x ∈ e.source := hDsrc hx
    have hxcl : e x ∈ Metric.closedBall c r := hclmap ⟨x, hx, rfl⟩
    have hexne : e x ≠ q := by
      intro h
      apply hxne
      calc x = e.symm (e x) := (e.left_inv hxsrc).symm
        _ = e.symm q := by rw [h]
    have hxcl' : e x ∈ closure (Metric.ball c r) := by
      rwa [closure_ball c hr.ne']
    exact hb0.pos (e x) hxcl' hexne

/-- The tangent-disc barrier `z ↦ Im z` transported to a surface coordinate disc. -/
theorem isBarrierAt_chart_tangentBall [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall ((r : ℂ) * Complex.I) r ⊆ e.target) :
    IsBarrierAt (e.symm '' Metric.ball ((r : ℂ) * Complex.I) r) (e.symm 0)
      (fun x => (e x).im) := by
  have h0 : (0 : ℂ) ∈ Metric.closedBall ((r : ℂ) * Complex.I) r := by
    simp [Metric.mem_closedBall, dist_eq_norm, Complex.norm_I, abs_of_pos hr]
  have h := isBarrierAt_chart_of_planar_barrier he hr hball h0 (isPlaneBarrier_tangentBall hr)
  simpa only using h

/-- Transport a planar barrier on the chart image of a chart-contained domain to a surface
barrier. -/
theorem isBarrierAt_chart_of_planar_barrier_of_closure_subset [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {D : Set X} (hK : IsCompact (closure D)) (hDsrc : closure D ⊆ e.source)
    {q : X} (hq : q ∈ frontier D) {b0 : ℂ → ℝ} (hb0 : IsPlaneBarrier (e '' D) (e q) b0) :
    IsBarrierAt D q (fun x => b0 (e x)) := by
  have hq_src : q ∈ e.source := hDsrc (frontier_subset_closure hq)
  have hDsub : D ⊆ e.source := subset_trans subset_closure hDsrc
  have hcl : closure (e '' D) = e '' closure D := image_closure_eq_of_closure_subset hK hDsrc
  refine ⟨?_, ?_, hb0.eq_zero, ?_⟩
  · rw [harmonicOnNhd_iff_of_mem_maximalAtlas (f := fun x => b0 (e x)) he hDsub]
    intro z hz
    rcases hz with ⟨x, hxD, rfl⟩
    have hzT : e x ∈ e.target := e.map_source (hDsub hxD)
    have hEq : ((fun y => b0 (e y)) ∘ e.symm) =ᶠ[𝓝 (e x)] b0 := by
      filter_upwards [e.open_target.mem_nhds hzT] with w hw
      simp only [Function.comp_apply, e.right_inv hw]
    exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (hb0.harmonic (e x) ⟨x, hxD, rfl⟩)
  · refine hb0.continuousOn.comp (e.continuousOn.mono hDsrc) ?_
    intro x hx
    rw [hcl]
    exact ⟨x, hx, rfl⟩
  · intro x hx hxne
    have hx' : e x ∈ closure (e '' D) := by
      rw [hcl]
      exact ⟨x, hx, rfl⟩
    have hxne' : e x ≠ e q := by
      intro h
      apply hxne
      calc x = e.symm (e x) := (e.left_inv (hDsrc hx)).symm
        _ = e.symm (e q) := by rw [h]
        _ = q := e.left_inv hq_src
    exact hb0.pos (e x) hx' hxne'

omit [ChartedSpace ℂ X] in
/-- A local barrier at `p` for `U`: a barrier on `U ∩ V` for some neighborhood `V` of `p`. -/
@[expose] def IsLocalBarrierAt (U : Set X) (p : X) (b : X → ℝ) : Prop :=
  ∃ V ∈ 𝓝 p, IsBarrierAt (U ∩ V) p b

/-- Removing a closed set away from `p` preserves a local barrier at `p`. -/
theorem isLocalBarrierAt_sdiff {U K : Set X} (hK : IsClosed K) {p : X} (hpK : p ∉ K)
    {b : X → ℝ} (hb : IsLocalBarrierAt U p b) : IsLocalBarrierAt (U \ K) p b := by
  rcases hb with ⟨V, hV, hbar⟩
  refine ⟨V ∩ Kᶜ, Filter.inter_mem hV (hK.isOpen_compl.mem_nhds hpK), ?_⟩
  exact hbar.mono fun x hx => ⟨hx.1.1, hx.2.1⟩

omit [ChartedSpace ℂ X] in
/-- A frontier point of `U \ K` outside a closed set `K` is a frontier point of `U`. -/
theorem frontier_sdiff_of_mem_compl {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) {p : X}
    (hp : p ∈ frontier (U \ K)) (hpK : p ∉ K) : p ∈ frontier U := by
  have hAopen : IsOpen (U \ K) := hU.sdiff hK
  rw [hAopen.frontier_eq] at hp
  have hpU : p ∉ U := fun hpU => hp.2 ⟨hpU, hpK⟩
  rw [hU.frontier_eq]
  exact ⟨closure_mono sdiff_subset hp.1, hpU⟩

omit [ChartedSpace ℂ X] in
/-- If `K ⊆ U` is closed and `U` is open, every frontier point of `U` remains a frontier point
of `U \ K`. -/
theorem frontier_subset_frontier_sdiff {U K : Set X} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) : frontier U ⊆ frontier (U \ K) := by
  intro q hq
  rw [hU.frontier_eq] at hq
  have hqU : q ∉ U := hq.2
  have hqcl : q ∈ closure U := hq.1
  have hKcompl : Kᶜ ∈ 𝓝 q := hK.isOpen_compl.mem_nhds fun hqK => hqU (hKU hqK)
  have hAopen : IsOpen (U \ K) := hU.sdiff hK
  rw [hAopen.frontier_eq]
  refine ⟨?_, fun h => hqU h.1⟩
  rw [mem_closure_iff_nhds]
  intro N hN
  have hN' : N ∩ Kᶜ ∈ 𝓝 q := Filter.inter_mem hN hKcompl
  obtain ⟨x, ⟨hxN, hxKc⟩, hxU⟩ := mem_closure_iff_nhds.mp hqcl _ hN'
  exact ⟨x, hxN, hxU, hxKc⟩

theorem IsBarrierAt.isLocalBarrierAt {U : Set X} {p : X} {b : X → ℝ}
    (hb : IsBarrierAt U p b) : IsLocalBarrierAt U p b := by
  classical
  exact ⟨Set.univ, Filter.univ_mem, by simpa using hb⟩

/-- A local barrier at `p` can be realized on a coordinate ball around `p` inside its defining
neighborhood. -/
theorem IsLocalBarrierAt.exists_chart_ball [IsManifold 𝓘(ℂ) 1 X] {U : Set X} {p : X}
    {b : X → ℝ} (hb : IsLocalBarrierAt U p b) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ), e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ p ∈ e.source ∧
      0 < r ∧ Metric.closedBall (e p) r ⊆ e.target ∧
      IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b := by
  obtain ⟨V, hV, hbar⟩ := hb
  obtain ⟨W, hWV, hWopen, hpW⟩ := mem_nhds_iff.mp hV
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ p
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas p
  have hp_src : p ∈ e.source := mem_chart_source ℂ p
  have himg_open : IsOpen (e '' (W ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hWopen.inter e.open_source) inter_subset_right
  have hp_img : e p ∈ e '' (W ∩ e.source) := ⟨p, ⟨hpW, hp_src⟩, rfl⟩
  have htar : e.target ∈ 𝓝 (e p) := e.open_target.mem_nhds (e.map_source hp_src)
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (himg_open.mem_nhds hp_img) htar)
  have hsubW : e.symm '' Metric.ball (e p) (r / 2) ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ e '' (W ∩ e.source) :=
      (hball (Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hz)).1
    rcases hz' with ⟨w, hw, rfl⟩
    simpa only [e.left_inv hw.2] using hw.1
  have hV'subV : e.symm '' Metric.ball (e p) (r / 2) ⊆ V := hsubW.trans hWV
  have hsub : U ∩ e.symm '' Metric.ball (e p) (r / 2) ⊆ U ∩ V :=
    fun x hx => ⟨hx.1, hV'subV hx.2⟩
  have hclsub : closure (U ∩ e.symm '' Metric.ball (e p) (r / 2)) ⊆ closure (U ∩ V) :=
    closure_mono hsub
  refine ⟨e, r / 2, he, hp_src, half_pos hr,
    fun z hz => (hball (Metric.closedBall_subset_ball (by linarith : r / 2 < r) hz)).2, ?_⟩
  refine ⟨hbar.harmonic.mono hsub, hbar.continuousOn.mono hclsub, hbar.eq_zero, ?_⟩
  intro x hx hxne
  exact hbar.pos x (hclsub hx) hxne

/-- In chart coordinates, away from `e p` (at distance at least `r > 0`), a barrier is bounded
below by a positive constant on the compact closure. -/
theorem IsBarrierAt.exists_pos_le_of_chart_dist_ge {D : Set X} {p : X} {b : X → ℝ}
    {e : OpenPartialHomeomorph X ℂ} (hK : IsCompact (closure D))
    (hb : IsBarrierAt D p b) (hDsrc : closure D ⊆ e.source) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ closure D, r ≤ dist (e x) (e p) → δ ≤ b x := by
  classical
  let K : Set ℂ := e '' closure D
  have hKimg : IsCompact K := hK.image_of_continuousOn (e.continuousOn.mono hDsrc)
  have hsymm_cont : ContinuousOn e.symm K := by
    refine e.symm.continuousOn.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source (hDsrc hy)
  have hbcomp : ContinuousOn (b ∘ e.symm) K :=
    hb.continuousOn.comp hsymm_cont fun z hz => by
      rcases hz with ⟨y, hy, rfl⟩
      simpa only [e.left_inv (hDsrc hy)] using hy
  let S : Set ℂ := K ∩ {z | r ≤ dist z (e p)}
  by_cases hneS : S.Nonempty
  · have hSclosed : IsClosed S :=
      IsClosed.inter hKimg.isClosed
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have hKS : IsCompact S := hKimg.of_isClosed_subset hSclosed inter_subset_left
    obtain ⟨z, hzS, hzmin⟩ :=
      hKS.exists_isMinOn hneS (hbcomp.mono inter_subset_left)
    have hzpos : 0 < (b ∘ e.symm) z := by
      rcases hzS.1 with ⟨y, hy, rfl⟩
      have hyc : y ∈ closure D := hy
      have hyne : y ≠ p := by
        intro hyp
        have hdist : r ≤ dist (e y) (e p) := hzS.2
        rw [hyp, dist_self] at hdist
        linarith
      simpa only [Function.comp_apply, e.left_inv (hDsrc hyc)] using hb.pos y hyc hyne
    refine ⟨(b ∘ e.symm) z, hzpos, fun x hxcl hxdist => ?_⟩
    have hxS : e x ∈ S := ⟨⟨x, hxcl, rfl⟩, hxdist⟩
    have hmin := hzmin hxS
    change b (e.symm z) ≤ b (e.symm (e x)) at hmin
    simpa only [Function.comp_apply, e.left_inv (hDsrc hxcl)] using hmin
  · refine ⟨1, by norm_num, fun x hxcl hxdist => ?_⟩
    exfalso
    exact hneS ⟨e x, ⟨x, hxcl, rfl⟩, hxdist⟩

end TauCeti.RiemannSurface
