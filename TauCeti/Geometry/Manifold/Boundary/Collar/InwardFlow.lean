/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Boundary.Collar.Retraction
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
public import TauCeti.Topology.Retraction.InwardFlow

/-!
# Inward flow from a boundary collar

A collar of the frontier `∂L` inside a compact closed subset `L` of a Hausdorff space pushes `L`
into its interior. This file constructs `TauCeti.InwardFlowData L` from such a collar, using the
inward push of the collar and the fact that it never lands on the frontier.

## Main results

* `TauCeti.inwardFlowDataOfCollar`: a collar of `frontier L` inside `L` produces `InwardFlowData L`.
* `TauCeti.nonempty_inwardFlowData_of_isCollared_frontier`: the corresponding existence statement.
-/

public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace TauCeti

namespace IsCollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
  {c : N × Ico (0 : ℝ) 1 → M}

/-- The inner push coordinate: at time `s`, depth `t` becomes `max t (s * (1/2 - t))`. -/
@[expose]
noncomputable def collarPushCoord (s : I) (p : N × Ico (0 : ℝ) 1) : N × Ico (0 : ℝ) 1 :=
  (p.1, ⟨max p.2 (s * (1 / 2 - p.2)), le_max_of_le_left p.2.property.1,
    max_lt p.2.property.2 (by
      nlinarith [mul_nonneg s.property.1 p.2.property.1, s.property.2])⟩)

omit [TopologicalSpace M] [TopologicalSpace N] in
lemma coe_collarPushCoord_snd (s : I) (p : N × Ico (0 : ℝ) 1) :
    ((collarPushCoord s p).2 : ℝ) = max (p.2 : ℝ) (s * (1 / 2 - (p.2 : ℝ))) :=
  rfl

omit [TopologicalSpace M] [TopologicalSpace N] in
lemma le_collarPushCoord (s : I) (p : N × Ico (0 : ℝ) 1) :
    (p.2 : ℝ) ≤ (collarPushCoord s p).2 :=
  le_max_left _ _

omit [TopologicalSpace M] [TopologicalSpace N] in
lemma collarPushCoord_zero (p : N × Ico (0 : ℝ) 1) : collarPushCoord 0 p = p :=
  Prod.ext rfl (Subtype.ext (by simp [coe_collarPushCoord_snd, p.2.property.1]))

omit [TopologicalSpace M] [TopologicalSpace N] in
lemma collarPushCoord_of_le (s : I) {p : N × Ico (0 : ℝ) 1} (hp : 1 / 2 ≤ (p.2 : ℝ)) :
    collarPushCoord s p = p :=
  Prod.ext rfl (Subtype.ext (max_eq_left (by
    nlinarith [s.property.1, p.2.property.1])))

omit [TopologicalSpace M] [TopologicalSpace N] in
lemma pos_collarPushCoord_one (p : N × Ico (0 : ℝ) 1) :
    0 < ((collarPushCoord 1 p).2 : ℝ) := by
  have h₁ := le_max_left (p.2 : ℝ) (1 * (1 / 2 - p.2))
  have h₂ := le_max_right (p.2 : ℝ) (1 * (1 / 2 - p.2))
  rw [coe_collarPushCoord_snd]
  push_cast at h₁ h₂ ⊢
  linarith

/-- The inward push of the whole space at time `s`, extended by the identity outside the collar
image. -/
@[expose]
noncomputable def collarPush (c : N × Ico (0 : ℝ) 1 → M) (q : I × M) : M :=
  Function.extend c (fun p ↦ c (collarPushCoord q.1 p)) id q.2

lemma continuous_collarPushCoord :
    Continuous fun q : I × (N × Ico (0 : ℝ) 1) ↦ collarPushCoord q.1 q.2 := by
  unfold collarPushCoord
  fun_prop

omit [TopologicalSpace M] [TopologicalSpace N] in
lemma collarPush_of_notMem_range (s : I) {x : M} (hx : x ∉ range c) :
    collarPush c (s, x) = x :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩

lemma collarPush_apply (hc : IsCollar f c) (s : I) (p : N × Ico (0 : ℝ) 1) :
    collarPush c (s, c p) = c (collarPushCoord s p) :=
  hc.isOpenEmbedding.injective.extend_apply _ _ p

lemma collarPush_zero (hc : IsCollar f c) (x : M) : collarPush c (0, x) = x := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [hc.collarPush_apply, collarPushCoord_zero]
  · exact collarPush_of_notMem_range 0 hx

lemma notMem_range_of_notMem_range_collar (hc : IsCollar f c) {x : M} (hx : x ∉ range c) :
    x ∉ range f :=
  fun h => hx (hc.range_subset_range h)

lemma collarPush_of_notMem_image (hc : IsCollar f c) (s : I) {x : M}
    (hx : x ∉ c '' {p | (p.2 : ℝ) ≤ 1 / 2}) : collarPush c (s, x) = x := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.collarPush_apply, collarPushCoord_of_le s (le_of_lt (not_le.1 fun h ↦ hx ⟨p, h, rfl⟩))]
  · exact collarPush_of_notMem_range s hxc

lemma continuous_collarPush (hc : IsCollar f c) [CompactSpace N] [T2Space M] :
    Continuous (collarPush c) := by
  have he : IsOpenEmbedding (Prod.map id c : I × (N × Ico (0 : ℝ) 1) → I × M) :=
    IsOpenEmbedding.id.prodMap hc.isOpenEmbedding
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ ↦ ?_
  by_cases hx : x ∈ c '' {p | (p.2 : ℝ) ≤ 1 / 2}
  · obtain ⟨p, -, rfl⟩ := hx
    have h : collarPush c ∘ Prod.map id c = fun q ↦ c (collarPushCoord q.1 q.2) :=
      funext fun q ↦ hc.collarPush_apply q.1 q.2
    refine (he.continuousAt_iff (x := (s, p))).1 ?_
    rw [h]
    exact (hc.isOpenEmbedding.continuous.comp continuous_collarPushCoord).continuousAt
  · have hU : (univ ×ˢ (c '' {p | (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set (I × M)) ∈ 𝓝 (s, x) :=
      prod_mem_nhds Filter.univ_mem
        ((hc.isCompact_image_le (by norm_num)).isClosed.isOpen_compl.mem_nhds hx)
    refine continuousAt_snd.congr (Filter.mem_of_superset hU fun q hq ↦ ?_)
    exact (hc.collarPush_of_notMem_image q.1 hq.2).symm

/-- The inward push never moves a point onto the zero slice. -/
lemma collarPush_notMem_range (hc : IsCollar f c) (s : I) {x : M} (hx : x ∉ range f) :
    collarPush c (s, x) ∉ range f := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.collarPush_apply]
    intro hmem
    have hp : (p.2 : ℝ) = 0 := le_antisymm
      ((le_collarPushCoord s p).trans ((hc.apply_mem_range_iff).1 hmem).le) p.2.property.1
    refine hx ⟨p.1, ?_⟩
    rw [← hc.apply_zero]
    exact congrArg c (Prod.ext rfl (Subtype.ext hp.symm))
  · rw [collarPush_of_notMem_range s hxc]
    exact hc.notMem_range_of_notMem_range_collar hxc

/-- At time `1` the push moves every point off the zero slice. -/
lemma collarPush_one_notMem_range (hc : IsCollar f c) (x : M) :
    collarPush c (1, x) ∉ range f := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.collarPush_apply]
    exact fun hmem ↦ (pos_collarPushCoord_one p).ne' ((hc.apply_mem_range_iff).1 hmem)
  · rw [collarPush_of_notMem_range 1 hxc]
    exact hc.notMem_range_of_notMem_range_collar hxc

end IsCollar

/-- For a closed set `L`, the interior of `L` is `L` minus its frontier. -/
theorem interior_eq_sdiff_frontier_of_isClosed {X : Type*} [TopologicalSpace X] {L : Set X}
    (hL : IsClosed L) : interior L = L \ frontier L := by
  ext x
  constructor
  · intro hx
    exact ⟨interior_subset hx, by simp [frontier, hx]⟩
  · rintro ⟨hxL, hxfr⟩
    by_contra hxint
    exact hxfr (by rw [hL.frontier_eq]; exact ⟨hxL, hxint⟩)

/-- The inclusion of the frontier of a closed set `L` into `L`. -/
@[expose]
def frontierToL {X : Type*} [TopologicalSpace X] {L : Set X} (hL : IsClosed L) :
    ↥(frontier L) → ↥L :=
  fun x => ⟨x.val, by simpa [hL.closure_eq] using frontier_subset_closure x.property⟩

/-- **B1 collar deformation gives `InwardFlowData L`.** Let `L` be a compact closed subset of a
Hausdorff space `X`, and suppose the inclusion `frontierToL hL` has a collar `c` inside `L`:
an open embedding `c : frontier L × [0,1) → L` with zero slice the inclusion of `frontier L`.
Then the inward push along the collar defines an inward flow on `L`. -/
noncomputable def inwardFlowDataOfCollar {X : Type*} [TopologicalSpace X] [T2Space X] {L : Set X}
    (hLcompact : IsCompact L) (hLclosed : IsClosed L)
    (hcol : IsCollared (frontierToL hLclosed)) : InwardFlowData L := by
  classical
  let f : ↥(frontier L) → ↥L := frontierToL hLclosed
  let c : ↥(frontier L) × Ico (0 : ℝ) 1 → ↥L :=
    Classical.choose ((isCollared_iff).1 hcol)
  have hc : IsCollar (frontierToL hLclosed) c :=
    Classical.choose_spec ((isCollared_iff).1 hcol)
  haveI : CompactSpace ↥(frontier L) :=
    isCompact_iff_compactSpace.mp
      (hLcompact.of_isClosed_subset (isClosed_frontier (s := L))
        (by simpa [hLclosed.closure_eq] using frontier_subset_closure (s := L)))
  have hrange : ∀ y : ↥L, y ∈ range f ↔ (y : X) ∈ frontier L := by
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y.val, hy⟩, rfl⟩
  have hpush_one_mem : ∀ x : ↥L, ((IsCollar.collarPush c (1, x) : ↥L) : X) ∈ interior L := by
    intro x
    have hnotrange : (IsCollar.collarPush c (1, x) : ↥L) ∉ range f :=
      hc.collarPush_one_notMem_range x
    have hnotfr : ((IsCollar.collarPush c (1, x) : ↥L) : X) ∉ frontier L :=
      fun hfr => hnotrange ((hrange _).2 hfr)
    have hmemL : ((IsCollar.collarPush c (1, x) : ↥L) : X) ∈ L :=
      (IsCollar.collarPush c (1, x) : ↥L).property
    rw [interior_eq_sdiff_frontier_of_isClosed hLclosed]
    exact ⟨hmemL, hnotfr⟩
  let pushMap : C(↥L, ↥(interior L)) :=
    ⟨fun x => ⟨((IsCollar.collarPush c (1, x) : ↥L) : X), hpush_one_mem x⟩,
      (continuous_subtypeVal.comp (hc.continuous_collarPush.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let hom : ContinuousMap.Homotopy (ContinuousMap.id ↥L) ((interiorInclusion L).comp pushMap) :=
    { toFun := fun p => IsCollar.collarPush c (p.1, p.2)
      continuous_toFun := hc.continuous_collarPush
      map_zero_left := fun x => hc.collarPush_zero x
      map_one_left := fun x => Subtype.ext rfl }
  refine ⟨pushMap, hom, ?_⟩
  intro x t hx
  have hxnotfr : (x : X) ∉ frontier L := fun hfr => hfr.2 hx
  have hxnotrange : x ∉ range f := fun hr => hxnotfr ((hrange x).1 hr)
  have hnotrange : IsCollar.collarPush c (t, x) ∉ range f := hc.collarPush_notMem_range t hxnotrange
  have hnotfr : ((IsCollar.collarPush c (t, x) : ↥L) : X) ∉ frontier L :=
    fun hfr => hnotrange ((hrange _).2 hfr)
  have hmem : ((IsCollar.collarPush c (t, x) : ↥L) : X) ∈ interior L := by
    have h := interior_eq_sdiff_frontier_of_isClosed hLclosed
    rw [h]
    exact ⟨(IsCollar.collarPush c (t, x) : ↥L).property, hnotfr⟩
  exact hmem

/-- The `Nonempty` form of `inwardFlowDataOfCollar`. -/
theorem nonempty_inwardFlowData_of_isCollared_frontier {X : Type*} [TopologicalSpace X]
    [T2Space X] {L : Set X} (hLcompact : IsCompact L) (hLclosed : IsClosed L)
    (hcol : IsCollared (frontierToL hLclosed)) : Nonempty (InwardFlowData L) :=
  ⟨inwardFlowDataOfCollar hLcompact hLclosed hcol⟩

end TauCeti

end

end
