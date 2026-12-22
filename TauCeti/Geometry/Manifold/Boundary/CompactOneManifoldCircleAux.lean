/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircle

/-!
# Auxiliary lemmas for the circle classification

Chart reflection around a positive coordinate, convergence of chart coordinates at arc
endpoints, and uniqueness of the side of an end.  These are independent helper lemmas used by
the cyclic-order construction of `CycleDecomposition`.
-/

open TauCeti.EuclideanHalfSpace
open Set Topology Filter
open scoped Manifold

public section

namespace TauCeti

noncomputable section

/-- Reflection of the normal coordinate about `C`, as an open partial homeomorphism of the
half-line: defined where `0 < coordinate < C`, and sending the coordinate `s` to `C - s`. -/
@[expose]
def reflectChart (C : ℝ) :
    OpenPartialHomeomorph (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) where
  toFun := fun w => normalRay (C - w.val 0)
  invFun := fun w => normalRay (C - w.val 0)
  source := {w | 0 < w.val 0 ∧ w.val 0 < C}
  target := {w | 0 < w.val 0 ∧ w.val 0 < C}
  map_source' := by
    intro w hw
    change 0 < w.val 0 ∧ w.val 0 < C at hw
    change 0 < (normalRay (C - w.val 0)).val 0 ∧ (normalRay (C - w.val 0)).val 0 < C
    rw [normalRay_coe_apply, max_eq_left (by linarith [hw.2])]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  map_target' := by
    intro w hw
    change 0 < w.val 0 ∧ w.val 0 < C at hw
    change 0 < (normalRay (C - w.val 0)).val 0 ∧ (normalRay (C - w.val 0)).val 0 < C
    rw [normalRay_coe_apply, max_eq_left (by linarith [hw.2])]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  left_inv' := by
    intro w hw
    change 0 < w.val 0 ∧ w.val 0 < C at hw
    rw [normalRay_coe_apply, max_eq_left (by linarith [hw.2])]
    rw [show C - (C - w.val 0) = w.val 0 by ring, normalRay_normalCoord]
  right_inv' := by
    intro w hw
    change 0 < w.val 0 ∧ w.val 0 < C at hw
    rw [normalRay_coe_apply, max_eq_left (by linarith [hw.2])]
    rw [show C - (C - w.val 0) = w.val 0 by ring, normalRay_normalCoord]
  open_source := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact isOpen_Ioo.preimage hc
  open_target := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact isOpen_Ioo.preimage hc
  continuousOn_toFun := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact (continuous_normalRay.comp (continuous_const.sub hc)).continuousOn
  continuousOn_invFun := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact (continuous_normalRay.comp (continuous_const.sub hc)).continuousOn

/-- On the source of `reflectChart C`, the new coordinate is `C - s`. -/
lemma reflectChart_coord {C : ℝ} {w : EuclideanHalfSpace 1} (hw : 0 < w.val 0 ∧ w.val 0 < C) :
    (reflectChart C w).val 0 = C - w.val 0 := by
  change (normalRay (C - w.val 0)).val 0 = C - w.val 0
  rw [normalRay_coe_apply, max_eq_left (by linarith [hw.2])]

/-- **Convergence of the chart coordinate at an endpoint of an arc.** If an arc `K` in a chart
`e` has strictly positive coordinates, `q` lies in the closure of `K` and in the chart source,
and the coordinate of `q` is one of the two endpoints of the coordinate interval, then the
coordinate of points of `K` tends to that endpoint along `comap Subtype.val (𝓝 q)`. -/
theorem tendsto_coord_at_endpoint {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0) {q : M}
    (hqsrc : q ∈ e.source)
    (hcoord : (e q).val 0 = sInf ((fun z => (e z).val 0) '' K) ∨
      (e q).val 0 = sSup ((fun z => (e z).val 0) '' K)) :
    Tendsto (fun z : K => (e z).val 0) (comap (Subtype.val : K → M) (𝓝 q))
      (𝓝 ((e q).val 0)) := by
  set I := (fun z => (e z).val 0) '' K
  set a := sInf I
  set b := sSup I
  have hIoo : I = Ioo a b := h.toArcIn.coord_image_eq_Ioo hpos
  have hmem : ∀ z : K, a < (e z).val 0 ∧ (e z).val 0 < b := by
    intro z
    have hz : (e z).val 0 ∈ I := ⟨z.val, z.property, rfl⟩
    rw [hIoo] at hz
    exact hz
  rw [tendsto_order]
  constructor
  · intro l hl
    rcases hcoord with hc | hc
    · -- lower bound is automatic
      apply Filter.Eventually.of_forall
      intro z
      have hz := (hmem z).1
      rw [← hc] at hz
      linarith
    · -- use the open neighbourhood where the coordinate is below `b`? No: above `l`.
      rw [eventually_iff]
      apply Filter.mem_comap.2
      have hqI : l < (e q).val 0 := by rw [hc]; linarith [hl]
      have hcont : ContinuousOn (fun x : M => (e x).val 0) e.source := continuousOn_coord
      have hOpen : IsOpen (e.source ∩ (fun x : M => (e x).val 0) ⁻¹' Ioi l) :=
        hcont.isOpen_inter_preimage e.open_source (isOpen_Ioi (a := l))
      refine ⟨e.source ∩ (fun x : M => (e x).val 0) ⁻¹' Ioi l,
        hOpen.mem_nhds ⟨hqsrc, hqI⟩, ?_⟩
      intro z hz
      exact hz.2
  · intro u hu
    rcases hcoord with hc | hc
    · -- use the open neighbourhood where the coordinate is above `a`? No: below `u`.
      rw [eventually_iff]
      apply Filter.mem_comap.2
      have hqI : (e q).val 0 < u := by rw [hc]; linarith [hu]
      have hcont : ContinuousOn (fun x : M => (e x).val 0) e.source := continuousOn_coord
      have hOpen : IsOpen (e.source ∩ (fun x : M => (e x).val 0) ⁻¹' Iio u) :=
        hcont.isOpen_inter_preimage e.open_source (isOpen_Iio (a := u))
      refine ⟨e.source ∩ (fun x : M => (e x).val 0) ⁻¹' Iio u,
        hOpen.mem_nhds ⟨hqsrc, hqI⟩, ?_⟩
      intro z hz
      exact hz.2
    · -- upper bound is automatic
      apply Filter.Eventually.of_forall
      intro z
      have hz := (hmem z).2
      rw [← hc] at hz
      linarith

namespace CutData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]

/-- Two distinct ends with the same underlying point are exchanged by `flipEnds`. -/
lemma flipEnds_eq_of_endPoint_eq (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) {ω η : D.Ends hB.toFinset}
    (hp : endPoint ω.val = endPoint η.val) (hne : ω ≠ η) :
    D.flipEnds ω = η := by
  obtain ⟨c, hω, -⟩ := D.exists_side_of_end hBempty ω
  obtain ⟨d, hη, -⟩ := D.exists_side_of_end hBempty η
  have hcd : c ≠ d := by
    intro hcd
    apply hne
    apply Subtype.ext
    rw [hω, hη, hp, hcd]
  have hflip : (!c) = d := by
    cases c <;> cases d
    · exact absurd rfl hcd
    · rfl
    · rfl
    · exact absurd rfl hcd
  apply Subtype.ext
  change flipEnd ω.val = η.val
  rw [hω, hη, ← hp]
  simp only [flipEnd]
  rw [hflip]

end CutData

end

end TauCeti

end
