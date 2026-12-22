/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningChart
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.BoundaryLoop
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Regularity of the boundary of a filled-hull complementary component (L3)

Let `g : M → ℝ` be `C¹` on a boundaryless manifold, let `0` be a regular value of `g`, and let
`L = relCompactFilledHull M {g ≤ 0}`. The frontier of the closure of a component of `Lᶜ` lies in
the regular level `{g = 0}`
(`TauCeti.frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset`).
This file shows that it is in fact **open** in the level:
`TauCeti.isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull`.

The proof is local at a point `x` of the frontier. In the submersion normal form of `g` at `x`,
a small ball around `x` meets `{g > 0}` in a connected half-ball. If that half-ball belonged to a
compact component of `{g > 0}`, it would be contained in `L`, and the points of `{g < 0}` near `x`
are also in `L`, so `x` would be an interior point of `L`, contradicting that `x` is in the
frontier of the complementary component. Hence the half-ball lies in the noncompact component `U`,
and every level point of the ball is a limit of `U` on the positive side and a limit of
`interior L` on the negative side; it is therefore in the frontier of `closure U`.

Consequently the boundary loop theorem
`TauCeti.nonempty_boundaryParametrization_of_regularLevel_open_subset` applies unconditionally to
the frontier of a complementary component of a filled hull,
`TauCeti.nonempty_boundaryParametrization_of_relCompactFilledHull_component_of_connected`.

## Main results

* `TauCeti.isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull`: the frontier
  of the closure of a complementary component of `relCompactFilledHull M {g ≤ 0}` is open in the
  regular level `{g = 0}`.
* `TauCeti.nonempty_boundaryParametrization_of_relCompactFilledHull_component_of_connected`: a
  compact connected component frontier of a compact filled hull admits a boundary loop
  parametrization.
-/

public section

open Module Set Topology
open scoped ContDiff Manifold unitInterval

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M] [T2Space M]

omit [FiniteDimensional ℝ E] [IM.Boundaryless] [IsManifold IM 1 M] [T2Space M] in
/-- A small step from a chart point `y` in direction `v`, landing in an open neighbourhood `N`
of `y` inside the chart source and in a prescribed ball around the origin. -/
private theorem exists_step_point {e : PartialDiffeomorph IM 𝓘(ℝ, E) M E 1} {y : M}
    (hye : y ∈ e.source) {r : ℝ} (hyball : e y ∈ Metric.ball (0 : E) r)
    {N : Set M} (hNopen : IsOpen N) (hyN : y ∈ N) (v : E) (s : ℝ) :
    ∃ t > 0, e y + (s * t) • v ∈ Metric.ball (0 : E) r ∧
      ∃ w ∈ N ∩ e.source, e w = e y + (s * t) • v := by
  have hVopen : IsOpen (e '' (N ∩ e.source)) :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hNopen.inter e.open_source)
      inter_subset_right
  have hyV : e y ∈ e '' (N ∩ e.source) := ⟨y, ⟨hyN, hye⟩, rfl⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.inter hVopen) (e y) ⟨hyball, hyV⟩
  set t := δ / (2 * (|s| * (‖v‖ + 1) + 1)) with htdef
  have hden : 0 < 2 * (|s| * (‖v‖ + 1) + 1) := by positivity
  have htpos : 0 < t := by rw [htdef]; positivity
  have hdist : dist (e y + (s * t) • v) (e y) < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos htpos, htdef]
    have heq : |s| * (δ / (2 * (|s| * (‖v‖ + 1) + 1))) * ‖v‖ =
        δ * (|s| * ‖v‖) / (2 * (|s| * (‖v‖ + 1) + 1)) := by
      field_simp [hden.ne']
    rw [heq, div_lt_iff₀ hden]
    nlinarith [hδ, abs_nonneg s, norm_nonneg v]
  have hzball : e y + (s * t) • v ∈ Metric.ball (e y) δ := Metric.mem_ball.mpr hdist
  obtain ⟨hzr, w, ⟨hwN, hwsrc⟩, hwe⟩ := hδsub hzball
  exact ⟨t, htpos, hzr, w, ⟨hwN, hwsrc⟩, hwe⟩

/-- **The frontier of a complementary component of a regular filled hull is open in the regular
level.** Let `g : M → ℝ` be `C¹` on a boundaryless manifold, `0` a regular value of `g`, and
`L = relCompactFilledHull M {g ≤ 0}`. For any `z₀ : M`, the frontier of the closure of the
component of `Lᶜ` through `z₀` is open in the level `{g = 0}`. -/
theorem isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull
    [LocallyConnectedSpace M] {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue IM 𝓘(ℝ) g 0) (z₀ : M) :
    IsOpen {z : {x : M // g x = 0} |
      (z : M) ∈ frontier (closure (connectedComponentIn
        (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀))} := by
  let K := {x : M | g x ≤ 0}
  let L := relCompactFilledHull M K
  let U := connectedComponentIn Lᶜ z₀
  let Z := closure U
  have hKsubL : K ⊆ L := subset_relCompactFilledHull K
  have hU_sub_Lc : U ⊆ Lᶜ := connectedComponentIn_subset Lᶜ z₀
  have hLc_sub_pos : Lᶜ ⊆ {x : M | 0 < g x} := by
    intro x hx
    have hxKc : x ∈ Kᶜ := (compl_subset_compl.mpr hKsubL) hx
    simpa [K, not_le] using hxKc
  have hdisj : interior L ∩ Z = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    have hwZ : w ∈ Z := hw.2
    have hwintL : w ∈ interior L := hw.1
    obtain ⟨u, huL, huU⟩ := mem_closure_iff.mp hwZ (interior L) isOpen_interior hwintL
    exact hU_sub_Lc huU (interior_subset huL)
  -- Local analysis at a point of `frontier Z`.
  have hlocal : ∀ x ∈ frontier Z, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, g y = 0 → y ∈ frontier Z := by
    intro x hx
    have hxlevel : x ∈ {x : M | g x = 0} :=
      frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
        hg.continuous hreg z₀ hx
    have hgx : g x = 0 := hxlevel
    have hxUcl : x ∈ closure U := by
      have h := frontier_subset_closure (s := Z) hx
      simpa [Z] using h
    -- Submersion normal form of `g` at `x`.
    obtain ⟨e, hxe, -, hex0, ℓ, hℓ, hform⟩ :=
      (hreg.isRegularPoint hgx).exists_partialDiffeomorph_normalForm (n := 1) le_rfl
        isOpen_univ hg.contMDiffOn (mem_univ x)
    have h0T : (0 : E) ∈ e.target := by rw [← hex0]; exact e.map_source hxe
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 h0T
    let W : Set E := Metric.ball (0 : E) r ∩ {z : E | 0 < ℓ z}
    have hWsubT : W ⊆ e.target := fun z hz => hball hz.1
    have hℓlin : IsLinearMap ℝ (fun z : E => ℓ z) :=
      ⟨fun a b => ℓ.map_add a b, fun c a => ℓ.map_smul c a⟩
    have hWpre : IsPreconnected W :=
      ((convex_ball (0 : E) r).inter (convex_halfSpace_gt hℓlin 0)).isPreconnected
    let O : Set M := e.source ∩ (e : M → E) ⁻¹' Metric.ball (0 : E) r
    have hOopen : IsOpen O :=
      e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hxO : x ∈ O := ⟨hxe, by
      change e x ∈ Metric.ball (0 : E) r
      rw [hex0]
      exact Metric.mem_ball_self hr⟩
    let S : Set M := O ∩ {y : M | 0 < g y}
    have hS_eq : S = e.symm '' W := by
      ext y
      constructor
      · rintro ⟨⟨hysrc, hyball⟩, hypos⟩
        refine ⟨e y, ⟨hyball, ?_⟩, e.left_inv hysrc⟩
        have hmemT : e y ∈ e.target := e.map_source hysrc
        have hy : g y = ℓ (e y) := by
          have h := hform (e y) hmemT
          simpa [e.left_inv hysrc, hgx] using h
        change 0 < ℓ (e y)
        rw [← hy]
        exact hypos
      · rintro ⟨z, ⟨hzball, hzℓ⟩, rfl⟩
        have hzT : z ∈ e.target := hball hzball
        refine ⟨⟨e.map_target hzT, ?_⟩, ?_⟩
        · change (e : M → E) (e.symm z) ∈ Metric.ball (0 : E) r
          rw [show (e : M → E) (e.symm z) = z from e.right_inv hzT]
          exact hzball
        · have h := hform z hzT
          rw [hgx, add_zero] at h
          change 0 < g (e.symm z)
          rw [show g (e.symm z) = ℓ z from h]
          exact hzℓ
    have hS_pre : IsPreconnected S := by
      rw [hS_eq]
      exact hWpre.image e.symm (e.symm.contMDiffOn.continuousOn.mono hWsubT)
    -- A noncompact complementary component is a component of `{g > 0}`.
    obtain ⟨z, hzO, hzU⟩ := mem_closure_iff.mp hxUcl O hOopen hxO
    have hzpos : 0 < g z := hLc_sub_pos (hU_sub_Lc hzU)
    have hzKc : z ∈ Kᶜ := by simpa [K, not_le] using hzpos
    have hzS : z ∈ S := ⟨hzO, hzpos⟩
    have hSU : S ⊆ U := by
      let C := connectedComponentIn Kᶜ z
      have hSsubC : S ⊆ C := by
        refine hS_pre.subset_connectedComponentIn hzS ?_
        intro y hy
        simpa [K, not_le] using hy.2
      have hCsubLc : C ⊆ Lᶜ := by
        intro w hwC
        by_contra hwLc
        have hwL : w ∈ L := by
          by_contra hwL'
          exact hwLc hwL'
        have hct : IsCompact (closure (connectedComponentIn Kᶜ w)) :=
          mem_relCompactFilledHull_iff.mp hwL
        have hCeq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w :=
          connectedComponentIn_eq hwC
        rw [← hCeq] at hct
        have hzL : z ∈ L := mem_relCompactFilledHull_iff.mpr hct
        exact hU_sub_Lc hzU hzL
      have hUC : U = connectedComponentIn Lᶜ z :=
        connectedComponentIn_eq (x := z₀) (y := z) hzU
      rw [hUC]
      exact hSsubC.trans
        ((isPreconnected_connectedComponentIn (F := Kᶜ) (x := z)).subset_connectedComponentIn
          (mem_connectedComponentIn hzKc) hCsubLc)
    -- A vector pointing to the positive side of the level.
    obtain ⟨v, hv⟩ : ∃ v : E, 0 < ℓ v := by
      by_contra h
      have hle : ∀ w : E, ℓ w ≤ 0 := fun w => not_lt.mp fun hpos => h ⟨w, hpos⟩
      have hge : ∀ w : E, 0 ≤ ℓ w := fun w => by
        have h' := hle (-w)
        rw [map_neg] at h'
        linarith
      apply hℓ
      ext w
      exact le_antisymm (hle w) (hge w)
    have hℓy_eq : ∀ y ∈ O, g y = 0 → ℓ (e y) = 0 := by
      intro y hyO hy0
      have h := hform (e y) (e.map_source hyO.1)
      have hgy : g y = ℓ (e y) := by simpa [e.left_inv hyO.1, hgx] using h
      exact hgy.symm.trans hy0
    -- A point of `S` close to a level point `y`, on the positive side.
    have hpos_side : ∀ y ∈ O, g y = 0 → ∀ N : Set M, IsOpen N → y ∈ N →
        (N ∩ S).Nonempty := by
      intro y hyO hy0 N hNopen hyN
      obtain ⟨t, htpos, hzball0, w, ⟨hwN, hwsrc⟩, hwe⟩ :=
        exists_step_point hyO.1 hyO.2 hNopen hyN v 1
      have hℓy := hℓy_eq y hyO hy0
      have hzW : e y + (1 * t) • v ∈ W := by
        refine ⟨hzball0, ?_⟩
        change 0 < ℓ (e y + (1 * t) • v)
        rw [map_add, map_smul, hℓy, zero_add, one_mul]
        exact mul_pos htpos hv
      have hwS : w ∈ S := by
        rw [hS_eq]
        refine ⟨e y + (1 * t) • v, hzW, ?_⟩
        rw [← hwe]
        exact e.left_inv hwsrc
      exact ⟨w, hwN, hwS⟩
    -- A point of `interior L` close to a level point `y`, on the negative side.
    have hneg_side : ∀ y ∈ O, g y = 0 → ∀ N : Set M, IsOpen N → y ∈ N →
        ∃ w ∈ N, g w < 0 := by
      intro y hyO hy0 N hNopen hyN
      obtain ⟨t, htpos, -, w, ⟨hwN, hwsrc⟩, hwe⟩ :=
        exists_step_point hyO.1 hyO.2 hNopen hyN v (-1)
      have hℓy := hℓy_eq y hyO hy0
      refine ⟨w, hwN, ?_⟩
      have hgw : g w = ℓ (e y + ((-1 : ℝ) * t) • v) := by
        have h := hform (e w) (e.map_source hwsrc)
        have h1 : g w = ℓ (e w) + g x := by simpa [e.left_inv hwsrc] using h
        rw [hgx, add_zero, hwe] at h1
        exact h1
      rw [hgw, map_add, map_smul, hℓy, zero_add, smul_eq_mul]
      nlinarith [mul_pos htpos hv]
    refine ⟨O, hOopen, hxO, ?_⟩
    intro y hyO hy0
    have hyZ : y ∈ Z := by
      have hyclS : y ∈ closure S := by
        rw [mem_closure_iff]
        intro N hNopen hyN
        exact hpos_side y hyO hy0 N hNopen hyN
      have hSsubZ : S ⊆ Z := hSU.trans subset_closure
      exact closure_minimal hSsubZ isClosed_closure hyclS
    have hynotint : y ∉ interior Z := by
      intro hyint
      obtain ⟨w, hwint, hwneg⟩ := hneg_side y hyO hy0 (interior Z) isOpen_interior hyint
      have hwintL : w ∈ interior L := by
        refine interior_mono hKsubL ?_
        rw [hreg.interior_setOfPred_le hg.continuous]
        exact hwneg
      have hwmem : w ∈ interior L ∩ Z := ⟨hwintL, interior_subset hwint⟩
      rw [hdisj] at hwmem
      exact hwmem
    rw [isClosed_closure.frontier_eq]
    exact ⟨hyZ, hynotint⟩
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨O, hOopen, hzO, hOsub⟩ := hlocal z.val hz
  have hVopen : IsOpen {w : {x : M // g x = 0} | (w : M) ∈ O} :=
    hOopen.preimage continuous_subtypeVal
  refine Filter.mem_of_superset (hVopen.mem_nhds hzO) ?_
  intro w hw
  exact hOsub w.val hw w.property

/-- **L3 boundary loop for a filled-hull complementary component (unconditional).** Let `g` be
`C¹` on a two-dimensional boundaryless manifold, `0` a regular value of `g`, `L =
relCompactFilledHull M {g ≤ 0}` compact, and let `Z` be the closure of the component of `Lᶜ`
through `z₀`. If `frontier Z` is connected, then `frontier Z` admits a boundary loop
parametrization. -/
theorem nonempty_boundaryParametrization_of_relCompactFilledHull_component_of_connected
    [LocallyConnectedSpace M] {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue IM 𝓘(ℝ) g 0) (hE : finrank ℝ E = 2) (z₀ : M)
    (hLcompact : IsCompact (relCompactFilledHull M {x | g x ≤ 0}))
    (hconn : IsConnected (frontier (closure (connectedComponentIn
      (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀)))) :
    Nonempty (BoundaryParametrization M
      (frontier (closure (connectedComponentIn
        (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀)))) :=
  nonempty_boundaryParametrization_of_relCompactFilledHull_component hg hreg hE z₀ hLcompact
    hconn
    (isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull hg hreg z₀)

section Decomposition

variable [LocallyConnectedSpace M]

/-- **Decomposition of the frontier of a filled hull into complementary-component frontiers.**
For `L = relCompactFilledHull M {g ≤ 0}` with `0` a regular value of `g`, the frontier of `L` is
the union of the frontiers of the closures of the components of `Lᶜ`. -/
theorem frontier_relCompactFilledHull_eq_iUnion_frontier_component {g : M → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0) :
    frontier (relCompactFilledHull M {x | g x ≤ 0}) =
      ⋃ z ∈ (relCompactFilledHull M {x | g x ≤ 0})ᶜ,
        frontier (closure (connectedComponentIn
          (relCompactFilledHull M {x | g x ≤ 0})ᶜ z)) := by
  let K := {x : M | g x ≤ 0}
  let L := relCompactFilledHull M K
  let U := fun z : M => connectedComponentIn Lᶜ z
  let Z := fun z : M => closure (U z)
  have hKclosed : IsClosed K := isClosed_le hg.continuous continuous_const
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hKsubL : K ⊆ L := subset_relCompactFilledHull K
  have hU_sub_Lc : ∀ z, U z ⊆ Lᶜ := fun z => connectedComponentIn_subset Lᶜ z
  have hLc_sub_pos : Lᶜ ⊆ {x : M | 0 < g x} := by
    intro x hx
    have hxKc : x ∈ Kᶜ := (compl_subset_compl.mpr hKsubL) hx
    simpa [K, not_le] using hxKc
  have hdisj : ∀ z, interior L ∩ Z z = ∅ := by
    intro z
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨u, huL, huU⟩ := mem_closure_iff.mp hw.2 (interior L) isOpen_interior hw.1
    exact hU_sub_Lc z huU (interior_subset huL)
  apply Subset.antisymm
  · intro x hx
    rw [hLclosed.frontier_eq] at hx
    obtain ⟨hxL, hxnotintL⟩ := hx
    have hxK : x ∈ K := frontier_relCompactFilledHull_subset hKclosed (by
      rw [hLclosed.frontier_eq]
      exact ⟨hxL, hxnotintL⟩)
    have hle : g x ≤ 0 := hxK
    have hnotlt : ¬ g x < 0 := by
      intro hlt
      have hxintK : x ∈ interior K := by
        rw [hreg.interior_setOfPred_le hg.continuous]
        exact hlt
      exact hxnotintL (interior_mono hKsubL hxintK)
    have hgx : g x = 0 := le_antisymm hle (not_lt.mp hnotlt)
    have hxclLc : x ∈ closure Lᶜ := by
      by_contra hxcl
      have hxint : x ∈ interior L := by
        have hcomp : x ∈ (closure Lᶜ)ᶜ := hxcl
        rwa [← interior_compl (s := Lᶜ), compl_compl] at hcomp
      exact hxnotintL hxint
    -- Submersion normal form of `g` at `x`.
    obtain ⟨e, hxe, -, hex0, ℓ, hℓ, hform⟩ :=
      (hreg.isRegularPoint hgx).exists_partialDiffeomorph_normalForm (n := 1) le_rfl
        isOpen_univ hg.contMDiffOn (mem_univ x)
    have h0T : (0 : E) ∈ e.target := by rw [← hex0]; exact e.map_source hxe
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 h0T
    let W : Set E := Metric.ball (0 : E) r ∩ {z : E | 0 < ℓ z}
    have hWsubT : W ⊆ e.target := fun z hz => hball hz.1
    have hℓlin : IsLinearMap ℝ (fun z : E => ℓ z) :=
      ⟨fun a b => ℓ.map_add a b, fun c a => ℓ.map_smul c a⟩
    have hWpre : IsPreconnected W :=
      ((convex_ball (0 : E) r).inter (convex_halfSpace_gt hℓlin 0)).isPreconnected
    let O : Set M := e.source ∩ (e : M → E) ⁻¹' Metric.ball (0 : E) r
    have hOopen : IsOpen O :=
      e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hxO : x ∈ O := ⟨hxe, by
      change e x ∈ Metric.ball (0 : E) r
      rw [hex0]
      exact Metric.mem_ball_self hr⟩
    let S : Set M := O ∩ {y : M | 0 < g y}
    have hS_eq : S = e.symm '' W := by
      ext y
      constructor
      · rintro ⟨⟨hysrc, hyball⟩, hypos⟩
        refine ⟨e y, ⟨hyball, ?_⟩, e.left_inv hysrc⟩
        have hmemT : e y ∈ e.target := e.map_source hysrc
        have hy : g y = ℓ (e y) := by
          have h := hform (e y) hmemT
          simpa [e.left_inv hysrc, hgx] using h
        change 0 < ℓ (e y)
        rw [← hy]
        exact hypos
      · rintro ⟨z, ⟨hzball, hzℓ⟩, rfl⟩
        have hzT : z ∈ e.target := hball hzball
        refine ⟨⟨e.map_target hzT, ?_⟩, ?_⟩
        · change (e : M → E) (e.symm z) ∈ Metric.ball (0 : E) r
          rw [show (e : M → E) (e.symm z) = z from e.right_inv hzT]
          exact hzball
        · have h := hform z hzT
          rw [hgx, add_zero] at h
          change 0 < g (e.symm z)
          rw [show g (e.symm z) = ℓ z from h]
          exact hzℓ
    have hS_pre : IsPreconnected S := by
      rw [hS_eq]
      exact hWpre.image e.symm (e.symm.contMDiffOn.continuousOn.mono hWsubT)
    have hℓx : ℓ (e x) = 0 := by
      have h := hform (e x) (e.map_source hxe)
      have h' : g x = ℓ (e x) + g x := by simpa [e.left_inv hxe] using h
      rw [hgx, add_zero] at h'
      exact h'.symm
    -- A vector pointing to the positive side of the level.
    obtain ⟨v, hv⟩ : ∃ v : E, 0 < ℓ v := by
      by_contra h
      have hle : ∀ w : E, ℓ w ≤ 0 := fun w => not_lt.mp fun hpos => h ⟨w, hpos⟩
      have hge : ∀ w : E, 0 ≤ ℓ w := fun w => by
        have h' := hle (-w)
        rw [map_neg] at h'
        linarith
      apply hℓ
      ext w
      exact le_antisymm (hle w) (hge w)
    -- The positive side of the level belongs to a noncompact component of `Lᶜ`.
    obtain ⟨z, hzO, hzLc⟩ := mem_closure_iff.mp hxclLc O hOopen hxO
    have hzpos : 0 < g z := hLc_sub_pos hzLc
    have hzS : z ∈ S := ⟨hzO, hzpos⟩
    have hzKc : z ∈ Kᶜ := by simpa [K, not_le] using hzpos
    have hSU : S ⊆ U z := by
      let C := connectedComponentIn Kᶜ z
      have hSsubC : S ⊆ C := by
        refine hS_pre.subset_connectedComponentIn hzS ?_
        intro y hy
        simpa [K, not_le] using hy.2
      have hCsubLc : C ⊆ Lᶜ := by
        intro w hwC
        by_contra hwLc
        have hwL : w ∈ L := by
          by_contra hwL'
          exact hwLc hwL'
        have hct : IsCompact (closure (connectedComponentIn Kᶜ w)) :=
          mem_relCompactFilledHull_iff.mp hwL
        have hCeq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w :=
          connectedComponentIn_eq hwC
        rw [← hCeq] at hct
        exact hzLc (mem_relCompactFilledHull_iff.mpr hct)
      exact hSsubC.trans
        ((isPreconnected_connectedComponentIn (F := Kᶜ) (x := z)).subset_connectedComponentIn
          (mem_connectedComponentIn hzKc) hCsubLc)
    have hxclS : x ∈ closure S := by
      rw [mem_closure_iff]
      intro N hNopen hxN
      obtain ⟨t, htpos, hzball0, w, ⟨hwN, hwsrc⟩, hwe⟩ :=
        exists_step_point hxe hxO.2 hNopen hxN v 1
      have hzW : e x + (1 * t) • v ∈ W := by
        refine ⟨hzball0, ?_⟩
        change 0 < ℓ (e x + (1 * t) • v)
        rw [map_add, map_smul, hℓx, zero_add, one_mul]
        exact mul_pos htpos hv
      have hwS : w ∈ S := by
        rw [hS_eq]
        refine ⟨e x + (1 * t) • v, hzW, ?_⟩
        rw [← hwe]
        exact e.left_inv hwsrc
      exact ⟨w, hwN, hwS⟩
    have hxZ : x ∈ Z z := closure_mono hSU hxclS
    have hxnotintZ : x ∉ interior (Z z) := by
      intro hxint
      obtain ⟨t, htpos, -, w, ⟨hwint, hwsrc⟩, hwe⟩ :=
        exists_step_point hxe hxO.2 isOpen_interior hxint v (-1)
      have hgw : g w = ℓ (e x + ((-1 : ℝ) * t) • v) := by
        have h := hform (e w) (e.map_source hwsrc)
        have h1 : g w = ℓ (e w) + g x := by simpa [e.left_inv hwsrc] using h
        rw [hgx, add_zero, hwe] at h1
        exact h1
      have hwneg : g w < 0 := by
        rw [hgw, map_add, map_smul, hℓx, zero_add, smul_eq_mul]
        nlinarith [mul_pos htpos hv]
      have hwintL : w ∈ interior L := by
        refine interior_mono hKsubL ?_
        rw [hreg.interior_setOfPred_le hg.continuous]
        exact hwneg
      have hwmem : w ∈ interior L ∩ Z z := ⟨hwintL, interior_subset hwint⟩
      rw [hdisj z] at hwmem
      exact hwmem
    have hxfrZ : x ∈ frontier (Z z) := by
      rw [isClosed_closure.frontier_eq]
      exact ⟨hxZ, hxnotintZ⟩
    exact mem_iUnion₂.mpr ⟨z, hzLc, hxfrZ⟩
  · intro x hx
    rw [mem_iUnion₂] at hx
    obtain ⟨z, -, hxfr⟩ := hx
    have hxL : x ∈ L := frontier_closure_connectedComponentIn_compl_subset hLclosed z hxfr
    have hxZ : x ∈ Z z := by
      have h := frontier_subset_closure (s := Z z) hxfr
      simpa [Z, U] using h
    have hxnotintL : x ∉ interior L := by
      intro hxint
      have hwmem : x ∈ interior L ∩ Z z := ⟨hxint, hxZ⟩
      rw [hdisj z] at hwmem
      exact hwmem
    rw [hLclosed.frontier_eq]
    exact ⟨hxL, hxnotintL⟩

/-- **The frontier of a filled hull is open in the regular level.** For `L = relCompactFilledHull
M {g ≤ 0}` with `0` a regular value of `g`, the frontier of `L` is open in `{g = 0}`. -/
theorem isOpen_frontier_relCompactFilledHull {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue IM 𝓘(ℝ) g 0) :
    IsOpen {z : {x : M // g x = 0} |
      (z : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component hg hreg] at hz
  obtain ⟨z₀, hz₀, hzfr⟩ := mem_iUnion₂.mp hz
  have hmem : z ∈ {w : {x : M // g x = 0} | (w : M) ∈
      frontier (closure (connectedComponentIn (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀))} :=
    hzfr
  refine Filter.mem_of_superset
    ((isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull hg hreg z₀).mem_nhds
      hmem) ?_
  intro w hw
  rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component hg hreg]
  exact mem_iUnion₂.mpr ⟨z₀, hz₀, hw⟩

omit [LocallyConnectedSpace M] in
/-- **The frontier of a filled hull is closed in the regular level.** This is immediate from
closedness of the frontier in the ambient space. -/
theorem isClosed_frontier_relCompactFilledHull {g : M → ℝ} :
    IsClosed {z : {x : M // g x = 0} | (z : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})} :=
  isClosed_frontier.preimage continuous_subtypeVal

/-- **L6 boundary connectedness from a connected regular level.** If `L = relCompactFilledHull M
{g ≤ 0}` has nonempty frontier and the regular level `{g = 0}` is preconnected, then the frontier
of `L` is connected: it is a nonempty clopen subset of the preconnected level, hence the whole
level. -/
theorem isConnected_frontier_relCompactFilledHull_of_isPreconnected_regularLevel {g : M → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hlevel : IsPreconnected {x : M | g x = 0})
    (hfront : (frontier (relCompactFilledHull M {x | g x ≤ 0})).Nonempty) :
    IsConnected (frontier (relCompactFilledHull M {x | g x ≤ 0})) := by
  have hclopen : IsClopen {z : {x : M // g x = 0} |
      (z : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})} :=
    ⟨isClosed_frontier_relCompactFilledHull (g := g),
      isOpen_frontier_relCompactFilledHull hg hreg⟩
  have hpre : PreconnectedSpace {x : M // g x = 0} :=
    isPreconnected_iff_preconnectedSpace.mp hlevel
  have hne : {z : {x : M // g x = 0} |
      (z : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})}.Nonempty := by
    obtain ⟨x, hx⟩ := hfront
    have hxlevel : g x = 0 := by
      rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component hg hreg] at hx
      obtain ⟨z, -, hz⟩ := mem_iUnion₂.mp hx
      exact frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
        hg.continuous hreg z hz
    exact ⟨⟨x, hxlevel⟩, hx⟩
  have hset : {z : {x : M // g x = 0} |
      (z : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})} = univ :=
    hclopen.eq_univ hne
  have hEq : frontier (relCompactFilledHull M {x | g x ≤ 0}) = {x : M | g x = 0} := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component hg hreg] at hx
      obtain ⟨z, -, hz⟩ := mem_iUnion₂.mp hx
      exact frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
        hg.continuous hreg z hz
    · intro x hx
      have hz : (⟨x, hx⟩ : {x : M // g x = 0}) ∈ {z : {x : M // g x = 0} |
          (z : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})} := by
        rw [hset]
        exact mem_univ _
      exact hz
  rw [hEq] at hfront ⊢
  exact ⟨hfront, hlevel⟩

end Decomposition

end TauCeti
