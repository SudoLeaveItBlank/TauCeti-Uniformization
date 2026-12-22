/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircle
public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleGluing
public import TauCeti.Topology.Retraction.BoundaryLoopSection

/-!
# Compact connected boundaryless 1-manifold `≃ AddCircle (2π)`: aligned with v11 final interface

GAP ① (`ArcIn.homeomorph_Ioo`) and the final `CycleDecomposition` interface are in
`TauCeti/Geometry/Manifold/Boundary/CompactOneManifoldCircle.lean` (v11 `a07f269644`).
This draft uses that structure directly (no wrapper) and records the length/offset
normalization used by GAP ③ (`homeomorph_addCircle_of_cycleDecomposition`).

Final `CycleDecomposition` fields used here:
`n`, `hn`, `hn2`, `p`, `K`, `e`, `a`, `b`, `hab`, `arc`, `hpos`, `p_injective`,
`p_notMem`, `coord_image_eq`, `cover`, `disjoint`, `closure_subset`, `nhds_at_cut`,
`tendsto_left`, `tendsto_right`.

The cyclic decomposition ② is imported from `CompactOneManifoldCircleGluing.lean`.
-/

open Set Topology Filter
open scoped Manifold unitInterval

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.longDeclaration false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

public section

namespace TauCeti

noncomputable section

/-- Cyclic predecessor on `Fin n` (for `0 < n`). -/
def cycPrev (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Length of arc `i` in chart coordinates. -/
def CycleDecomposition.arcLen {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) : ℝ :=
  C.b i - C.a i

lemma CycleDecomposition.arcLen_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    0 < C.arcLen i := sub_pos.mpr (C.hab i)

lemma CycleDecomposition.totalLen_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    0 < ∑ i, C.arcLen i := by
  have hne : (Finset.univ : Finset (Fin C.n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, C.hn⟩⟩
  exact Finset.sum_pos (fun i _ => C.arcLen_pos i) hne

/-- Normalized length of arc `i` (sum over all arcs is `2π`). -/
def CycleDecomposition.normLen {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) : ℝ :=
  (2 * Real.pi * (C.b i - C.a i)) / (∑ j, (C.b j - C.a j))

lemma CycleDecomposition.normLen_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    0 < C.normLen i := by
  unfold CycleDecomposition.normLen
  exact div_pos (mul_pos (by positivity) (C.arcLen_pos i)) C.totalLen_pos

lemma CycleDecomposition.sum_normLen {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    (∑ i, C.normLen i) = 2 * Real.pi := by
  have hSne : (∑ j, (C.b j - C.a j)) ≠ 0 := ne_of_gt C.totalLen_pos
  have hsum : (∑ i, 2 * Real.pi * (C.b i - C.a i)) =
      2 * Real.pi * (∑ j, (C.b j - C.a j)) := by
    rw [Finset.mul_sum]
  simp only [CycleDecomposition.normLen]
  rw [← Finset.sum_div, hsum]
  field_simp [hSne]

/-- Normalized length of the `k`-th arc, totalized to `0` outside `Fin n`. -/
def CycleDecomposition.normLenNat {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (k : ℕ) : ℝ :=
  if h : k < C.n then C.normLen ⟨k, h⟩ else 0

lemma CycleDecomposition.normLenNat_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (k : ℕ) :
    0 ≤ C.normLenNat k := by
  unfold CycleDecomposition.normLenNat
  split_ifs
  · exact (C.normLen_pos ⟨k, ‹_›⟩).le
  · exact le_rfl

lemma CycleDecomposition.sum_normLenNat_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    (∑ k ∈ Finset.range C.n, C.normLenNat k) = 2 * Real.pi := by
  have hfin : (∑ j : Fin C.n, C.normLen j) =
      ∑ k ∈ Finset.range C.n, C.normLenNat k := by
    have h1 : (∑ j : Fin C.n, C.normLen j) =
        ∑ j : Fin C.n, C.normLenNat j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp [CycleDecomposition.normLenNat, j.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => C.normLenNat k) C.n]
  rw [← hfin, C.sum_normLen]

/-- Cumulative normalized offset of arc `i` (sum of the lengths of earlier arcs). -/
def CycleDecomposition.offset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) : ℝ :=
  ∑ k ∈ Finset.range i.val, C.normLenNat k

lemma CycleDecomposition.offset_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    C.offset ⟨0, C.hn⟩ = 0 := by
  simp [CycleDecomposition.offset]

lemma CycleDecomposition.offset_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    0 ≤ C.offset i := by
  unfold CycleDecomposition.offset
  exact Finset.sum_nonneg fun k _ => C.normLenNat_nonneg k

lemma CycleDecomposition.offset_le_two_pi {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    C.offset i ≤ 2 * Real.pi := by
  unfold CycleDecomposition.offset
  rw [← C.sum_normLenNat_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt.le)
    (fun k _ _ => C.normLenNat_nonneg k)

lemma CycleDecomposition.offset_next_of_lt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    (h : i.val + 1 < C.n) :
    C.offset ⟨i.val + 1, h⟩ = C.offset i + C.normLen i := by
  unfold CycleDecomposition.offset
  rw [Finset.sum_range_succ]
  congr 2
  simp [CycleDecomposition.normLenNat, i.isLt]

lemma CycleDecomposition.offset_last_add {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    (h : i.val + 1 = C.n) :
    C.offset i + C.normLen i = 2 * Real.pi := by
  have hsum : C.offset i + C.normLen i =
      ∑ k ∈ Finset.range C.n, C.normLenNat k := by
    unfold CycleDecomposition.offset
    have hi : C.normLen i = C.normLenNat i.val := by
      simp [CycleDecomposition.normLenNat, i.isLt]
    rw [hi, ← Finset.sum_range_succ, h]
  rw [hsum]
  have hfin : (∑ j : Fin C.n, C.normLen j) =
      ∑ k ∈ Finset.range C.n, C.normLenNat k := by
    have h1 : (∑ j : Fin C.n, C.normLen j) =
        ∑ j : Fin C.n, C.normLenNat j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp [CycleDecomposition.normLenNat, j.isLt]
    rw [h1]
    rw [Fin.sum_univ_eq_sum_range (fun k => C.normLenNat k) C.n]
  rw [← hfin]
  rw [C.sum_normLen]

lemma CycleDecomposition.offset_add_normLen_le_two_pi {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    C.offset i + C.normLen i ≤ 2 * Real.pi := by
  by_cases hi : i.val + 1 < C.n
  · rw [← C.offset_next_of_lt i hi]
    exact C.offset_le_two_pi ⟨i.val + 1, hi⟩
  · have hle : i.val + 1 ≤ C.n := Nat.succ_le_of_lt i.isLt
    have heq : i.val + 1 = C.n := le_antisymm hle (le_of_not_gt hi)
    rw [C.offset_last_add i heq]

lemma CycleDecomposition.offset_lt_two_pi {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    C.offset i < 2 * Real.pi := by
  have hle := C.offset_add_normLen_le_two_pi i
  have hpos := C.normLen_pos i
  linarith

lemma CycleDecomposition.offset_lt_offset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) {i j : Fin C.n}
    (hij : i < j) : C.offset i < C.offset j := by
  set d := j.val - i.val
  have hdpos : 0 < d := by
    have : i.val < j.val := hij
    omega
  have hj : j.val = i.val + d := by
    have : i.val ≤ j.val := le_of_lt hij
    omega
  have hsumj : C.offset j = ∑ k ∈ Finset.range (i.val + d), C.normLenNat k := by
    unfold CycleDecomposition.offset
    rw [hj]
  rw [hsumj, Finset.sum_range_add]
  set tail := ∑ x ∈ Finset.range d, C.normLenNat (i.val + x)
  have htail : 0 < tail := by
    apply Finset.sum_pos
    · intro x hx
      have hxlt : x < d := Finset.mem_range.mp hx
      have hk : i.val + x < C.n := by
        have hxle : x < d := hxlt
        have hjlt : j.val < C.n := j.isLt
        omega
      simp [CycleDecomposition.normLenNat, hk, (C.normLen_pos ⟨i.val + x, hk⟩)]
    · exact ⟨0, Finset.mem_range.mpr hdpos⟩
  unfold CycleDecomposition.offset
  linarith

lemma CycleDecomposition.offset_eq_zero_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    C.offset i = 0 ↔ i = ⟨0, C.hn⟩ := by
  constructor
  · intro h
    by_contra hi
    have hpos : 0 < i.val := by
      rcases Nat.eq_zero_or_pos i.val with hv | hv
      · exact absurd (Fin.ext hv) hi
      · exact hv
    have hlt : (⟨0, C.hn⟩ : Fin C.n) < i := Fin.lt_def.mpr hpos
    have := C.offset_lt_offset hlt
    have h0 := C.offset_zero
    linarith
  · rintro rfl
    exact C.offset_zero

lemma CycleDecomposition.offset_add_normLen_le_offset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) {i j : Fin C.n}
    (hij : i < j) : C.offset i + C.normLen i ≤ C.offset j := by
  have hi1lt : i.val + 1 < C.n :=
    lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hij)) j.isLt
  let i1 : Fin C.n := ⟨i.val + 1, hi1lt⟩
  have hnext : C.offset i1 = C.offset i + C.normLen i :=
    C.offset_next_of_lt i hi1lt
  rw [← hnext]
  have hstep : i.val + 1 ≤ j.val := Nat.succ_le_of_lt (Fin.lt_def.mp hij)
  rcases lt_or_eq_of_le hstep with hlt | heq
  · have hlt' : i1 < j := by
      apply Fin.lt_def.mpr
      exact hlt
    exact le_of_lt (C.offset_lt_offset hlt')
  · have hji : j = i1 := by
      apply Fin.ext
      exact heq.symm
    rw [hji]

/-- Cyclic successor `i ↦ i+1 (mod n)` on `Fin n`. -/
def CycleDecomposition.cycNext {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) : Fin C.n :=
  ⟨(i.val + 1) % C.n, Nat.mod_lt _ C.hn⟩

lemma CycleDecomposition.cycPrev_ne_self {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    cycPrev C.n C.hn i ≠ i := by
  intro h
  have hv : (i.val + C.n - 1) % C.n = i.val := congrArg Fin.val h
  by_cases hi : i.val = 0
  · rw [hi] at hv
    have h0 : (0 + C.n - 1) % C.n = C.n - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt]; omega
    rw [h0] at hv
    have hle : C.n ≤ 1 := Nat.sub_eq_zero_iff_le.mp hv
    have hge : 2 ≤ C.n := C.hn2
    omega
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    have h0 : (i.val + C.n - 1) % C.n = i.val - 1 := by
      have h1 : i.val + C.n - 1 = (i.val - 1) + C.n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h0] at hv
    have hlt : i.val - 1 < i.val := Nat.sub_lt hpos Nat.one_pos
    have hvle : i.val ≤ i.val - 1 := le_of_eq hv.symm
    omega

lemma CycleDecomposition.cycNext_cycPrev {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    C.cycNext (cycPrev C.n C.hn i) = i := by
  apply Fin.ext
  simp only [CycleDecomposition.cycNext, cycPrev]
  by_cases hi : i.val = 0
  · rw [hi]
    have h0 : (0 + C.n - 1) % C.n = C.n - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt]; omega
    rw [h0]
    have h1 : (C.n - 1 + 1) % C.n = 0 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ C.n), Nat.mod_self]
    rw [h1]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    have h0 : (i.val + C.n - 1) % C.n = i.val - 1 := by
      have h1 : i.val + C.n - 1 = (i.val - 1) + C.n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h0]
    have h1 : (i.val - 1 + 1) % C.n = i.val := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]
    rw [h1]

/-- In `AddCircle (2π)`, the right endpoint `offset i + normLen i` of arc `i` equals the
left endpoint `offset (i+1)` of the next arc, including the wrap-around step. -/
lemma CycleDecomposition.offset_cycNext {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    (((C.offset i + C.normLen i : ℝ)) : AddCircle (2 * Real.pi)) =
      ((C.offset (C.cycNext i) : ℝ) : AddCircle (2 * Real.pi)) := by
  by_cases hi : i.val + 1 < C.n
  · have hcyc : C.cycNext i = ⟨i.val + 1, hi⟩ := by
      apply Fin.ext
      simp [CycleDecomposition.cycNext, Nat.mod_eq_of_lt hi]
    rw [hcyc, C.offset_next_of_lt i hi]
  · have hle : i.val + 1 ≤ C.n := Nat.succ_le_of_lt i.isLt
    have heq : i.val + 1 = C.n := le_antisymm hle (le_of_not_gt hi)
    have hcyc : C.cycNext i = ⟨0, C.hn⟩ := by
      apply Fin.ext
      simp [CycleDecomposition.cycNext, heq]
    rw [hcyc, C.offset_zero, C.offset_last_add i heq]
    rw [AddCircle.coe_period, AddCircle.coe_zero]

/-- Affine parametrization of arc `i` into the circle, using `offset i`, `normLen i`. -/
def CycleDecomposition.arcToCircle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    (z : C.K i) : AddCircle (2 * Real.pi) :=
  ((C.offset i + C.normLen i *
      ((((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0 - C.a i) / (C.b i - C.a i))) : ℝ)

lemma CycleDecomposition.continuous_affineArc {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    Continuous (fun t : ℝ =>
      ((C.offset i + C.normLen i * ((t - C.a i) / (C.b i - C.a i))) : ℝ)) := by
  have hden : C.b i - C.a i ≠ 0 := ne_of_gt (C.arcLen_pos i)
  have h1 : Continuous (fun t : ℝ => (t - C.a i) / (C.b i - C.a i)) :=
    (continuous_id.sub continuous_const).div continuous_const (fun _ => hden)
  exact continuous_const.add (continuous_const.mul h1)

lemma CycleDecomposition.tendsto_arcToCircle_left {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    Tendsto (C.arcToCircle i) (comap (Subtype.val : C.K i → M) (𝓝 (C.p i)))
      (𝓝 ((C.offset i : ℝ) : AddCircle (2 * Real.pi))) := by
  have hcont : Continuous (fun r : ℝ => (r : AddCircle (2 * Real.pi))) :=
    AddCircle.continuous_mk' (2 * Real.pi)
  have hφ : Tendsto (fun t : ℝ =>
      C.offset i + C.normLen i * ((t - C.a i) / (C.b i - C.a i)))
      (𝓝 (C.a i)) (𝓝 (C.offset i)) := by
    have h := (C.continuous_affineArc i).tendsto (C.a i)
    simpa [sub_self] using h
  have haff := hφ.comp (C.tendsto_left i)
  change Tendsto (fun z : C.K i =>
      (((C.offset i + C.normLen i *
        ((((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0 - C.a i) /
          (C.b i - C.a i))) : ℝ) : AddCircle (2 * Real.pi)))
    (comap (Subtype.val : C.K i → M) (𝓝 (C.p i)))
    (𝓝 ((C.offset i : ℝ) : AddCircle (2 * Real.pi)))
  exact (hcont.tendsto (C.offset i)).comp haff

lemma CycleDecomposition.tendsto_arcToCircle_right {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    Tendsto (C.arcToCircle i) (comap (Subtype.val : C.K i → M)
        (𝓝 (C.p ⟨(i.val + 1) % C.n, Nat.mod_lt _ C.hn⟩)))
      (𝓝 (((C.offset i + C.normLen i : ℝ)) : AddCircle (2 * Real.pi))) := by
  have hcont : Continuous (fun r : ℝ => (r : AddCircle (2 * Real.pi))) :=
    AddCircle.continuous_mk' (2 * Real.pi)
  have hden : C.b i - C.a i ≠ 0 := ne_of_gt (C.arcLen_pos i)
  have hφ : Tendsto (fun t : ℝ =>
      C.offset i + C.normLen i * ((t - C.a i) / (C.b i - C.a i)))
      (𝓝 (C.b i)) (𝓝 (C.offset i + C.normLen i)) := by
    have h := (C.continuous_affineArc i).tendsto (C.b i)
    have hb : C.offset i + C.normLen i * ((C.b i - C.a i) / (C.b i - C.a i)) =
        C.offset i + C.normLen i := by
      rw [div_self hden, mul_one]
    simpa [hb] using h
  have haff := hφ.comp (C.tendsto_right i)
  change Tendsto (fun z : C.K i =>
      (((C.offset i + C.normLen i *
        ((((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0 - C.a i) /
          (C.b i - C.a i))) : ℝ) : AddCircle (2 * Real.pi)))
    (comap (Subtype.val : C.K i → M)
      (𝓝 (C.p ⟨(i.val + 1) % C.n, Nat.mod_lt _ C.hn⟩)))
    (𝓝 (((C.offset i + C.normLen i : ℝ)) : AddCircle (2 * Real.pi)))
  exact (hcont.tendsto (C.offset i + C.normLen i)).comp haff

/-- Real affine parametrization underlying `arcToCircle`. -/
def CycleDecomposition.arcReal {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    (c : ℝ) : ℝ :=
  C.offset i + C.normLen i * ((c - C.a i) / (C.b i - C.a i))

lemma CycleDecomposition.arcToCircle_eq_arcReal {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    (z : C.K i) :
    C.arcToCircle i z =
      ((C.arcReal i (((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0) : ℝ) :
        AddCircle (2 * Real.pi)) := by
  rfl

lemma CycleDecomposition.arcReal_mem_Ioo {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    {c : ℝ} (hc : c ∈ Ioo (C.a i) (C.b i)) :
    C.offset i < C.arcReal i c ∧ C.arcReal i c < C.offset i + C.normLen i := by
  have hden : 0 < C.b i - C.a i := C.arcLen_pos i
  have hu0 : 0 < (c - C.a i) / (C.b i - C.a i) :=
    div_pos (sub_pos.mpr hc.1) hden
  have hu1 : (c - C.a i) / (C.b i - C.a i) < 1 := by
    rw [div_lt_one hden]
    linarith [hc.2]
  unfold CycleDecomposition.arcReal
  constructor
  · nlinarith [C.normLen_pos i]
  · nlinarith [C.normLen_pos i]

lemma CycleDecomposition.arcReal_mem_Ioc {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    {c : ℝ} (hc : c ∈ Ioo (C.a i) (C.b i)) :
    C.arcReal i c ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
  have h := C.arcReal_mem_Ioo i hc
  have hle := C.offset_add_normLen_le_two_pi i
  have hnonneg := C.offset_nonneg i
  constructor
  · linarith [h.1]
  · linarith [h.2, hle]

lemma CycleDecomposition.offset_not_mem_arcReal_Ioo {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i j : Fin C.n) :
    C.offset j ∉ Ioo (C.offset i) (C.offset i + C.normLen i) := by
  rintro ⟨h1, h2⟩
  by_cases hle : j ≤ i
  · have hle' : C.offset j ≤ C.offset i := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact le_of_lt (C.offset_lt_offset hlt)
      · rw [heq]
    linarith
  · have hij : i < j := lt_of_not_ge hle
    have := C.offset_add_normLen_le_offset hij
    linarith

lemma CycleDecomposition.arcReal_inj {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    {c d : ℝ} (hc : c ∈ Ioo (C.a i) (C.b i)) (hd : d ∈ Ioo (C.a i) (C.b i))
    (h : C.arcReal i c = C.arcReal i d) : c = d := by
  have hden : C.b i - C.a i ≠ 0 := ne_of_gt (C.arcLen_pos i)
  have hpos : C.normLen i ≠ 0 := ne_of_gt (C.normLen_pos i)
  unfold CycleDecomposition.arcReal at h
  have h1 : (c - C.a i) / (C.b i - C.a i) = (d - C.a i) / (C.b i - C.a i) := by
    apply mul_left_cancel₀ hpos
    linarith
  have h2 : (c - C.a i) = (d - C.a i) := by
    field_simp [hden] at h1
    linarith
  linarith

lemma CycleDecomposition.arcReal_of_mem_coord_image {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    (z : C.K i) :
    (((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0) ∈ Ioo (C.a i) (C.b i) := by
  have h := C.coord_image_eq i
  have hmem : (((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0) ∈
      Set.range (fun z : C.K i => (C.e i z).val 0) := ⟨z, rfl⟩
  rw [h] at hmem
  exact hmem

lemma CycleDecomposition.arcToCircle_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    Function.Injective (C.arcToCircle i) := by
  intro z w hzw
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set c := (((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0)
  set d := (((C.e i w).val : EuclideanSpace ℝ (Fin 1)).ofLp 0)
  have hc : c ∈ Ioo (C.a i) (C.b i) := C.arcReal_of_mem_coord_image i z
  have hd : d ∈ Ioo (C.a i) (C.b i) := C.arcReal_of_mem_coord_image i w
  have hcI : C.arcReal i c ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
    have h := C.arcReal_mem_Ioo i hc
    have h0 := C.offset_add_normLen_le_two_pi i
    have ho := C.offset_zero
    constructor
    · have hoff : 0 ≤ C.offset i := by
        rcases Nat.eq_zero_or_pos i.val with hi | hi
        · have : i = ⟨0, C.hn⟩ := Fin.ext hi
          subst this; rw [C.offset_zero]
        · have hlt : (⟨0, C.hn⟩ : Fin C.n) < i := by
            apply Fin.lt_def.mpr; exact hi
          have := C.offset_lt_offset hlt
          have h0 := C.offset_zero
          linarith
      linarith [h.1]
    · linarith [h.2, h0]
  have hdI : C.arcReal i d ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
    have h := C.arcReal_mem_Ioo i hd
    have h0 := C.offset_add_normLen_le_two_pi i
    have ho := C.offset_zero
    constructor
    · have hoff : 0 ≤ C.offset i := by
        rcases Nat.eq_zero_or_pos i.val with hi | hi
        · have : i = ⟨0, C.hn⟩ := Fin.ext hi
          subst this; rw [C.offset_zero]
        · have hlt : (⟨0, C.hn⟩ : Fin C.n) < i := by
            apply Fin.lt_def.mpr; exact hi
          have := C.offset_lt_offset hlt
          have h0 := C.offset_zero
          linarith
      linarith [h.1]
    · linarith [h.2, h0]
  have hcoeeq : ((C.arcReal i c : ℝ) : AddCircle (2 * Real.pi)) =
      ((C.arcReal i d : ℝ) : AddCircle (2 * Real.pi)) := by
    simpa [CycleDecomposition.arcToCircle_eq_arcReal, c, d] using hzw
  have hreq : C.arcReal i c = C.arcReal i d :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) hcI hdI).mp hcoeeq
  have hcd : c = d := C.arcReal_inj i hc hd hreq
  have hcoord : (C.e i z).val = (C.e i w).val := by
    ext j
    fin_cases j
    simpa using hcd
  have hmemz := (C.arc i).mem z z.property
  have hmemw := (C.arc i).mem w w.property
  exact Subtype.ext ((C.e i).injOn hmemz.1 hmemw.1 (Subtype.ext hcoord))

lemma CycleDecomposition.arcToCircle_ne_offset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i j : Fin C.n)
    (z : C.K i) :
    C.arcToCircle i z ≠ ((C.offset j : ℝ) : AddCircle (2 * Real.pi)) := by
  intro h
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set c := (((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0)
  have hc : c ∈ Ioo (C.a i) (C.b i) := C.arcReal_of_mem_coord_image i z
  have hrI : C.arcReal i c ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) := C.arcReal_mem_Ioc i hc
  have hreal : ((C.arcReal i c : ℝ) : AddCircle (2 * Real.pi)) =
      ((C.offset j : ℝ) : AddCircle (2 * Real.pi)) := by
    simpa [CycleDecomposition.arcToCircle_eq_arcReal, c] using h
  by_cases hzero : C.offset j = 0
  · have hrep : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        ((C.offset j : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [hzero]
      simpa using (AddCircle.coe_period (p := 2 * Real.pi)).symm
    have hI2 : (2 * Real.pi : ℝ) ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
      ⟨by positivity, by linarith⟩
    have hr2 : C.arcReal i c = 2 * Real.pi :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) hrI hI2).mp
        (hreal.trans hrep.symm)
    have hlt := (C.arcReal_mem_Ioo i hc).2
    have hle := C.offset_add_normLen_le_two_pi i
    linarith
  · have hrep : C.offset j ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
      constructor
      · exact lt_of_le_of_ne (C.offset_nonneg j) (Ne.symm hzero)
      · linarith [C.offset_lt_two_pi j]
    have hr_eq : C.arcReal i c = C.offset j :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) hrI hrep).mp hreal
    have hmem := C.arcReal_mem_Ioo i hc
    rw [hr_eq] at hmem
    exact C.offset_not_mem_arcReal_Ioo i j hmem

lemma CycleDecomposition.arcToCircle_ne_of_lt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) {i j : Fin C.n}
    (hij : i < j) (z : C.K i) (w : C.K j) :
    C.arcToCircle i z ≠ C.arcToCircle j w := by
  intro h
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set c := (((C.e i z).val : EuclideanSpace ℝ (Fin 1)).ofLp 0)
  set d := (((C.e j w).val : EuclideanSpace ℝ (Fin 1)).ofLp 0)
  have hc := C.arcReal_of_mem_coord_image i z
  have hd := C.arcReal_of_mem_coord_image j w
  have hr1I := C.arcReal_mem_Ioc i hc
  have hr2I := C.arcReal_mem_Ioc j hd
  have hcoeeq : ((C.arcReal i c : ℝ) : AddCircle (2 * Real.pi)) =
      ((C.arcReal j d : ℝ) : AddCircle (2 * Real.pi)) := by
    simpa [CycleDecomposition.arcToCircle_eq_arcReal, c, d] using h
  have hreq :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) hr1I hr2I).mp hcoeeq
  have h1 := (C.arcReal_mem_Ioo i hc).2
  have hle := C.offset_add_normLen_le_offset hij
  have h2 := (C.arcReal_mem_Ioo j hd).1
  linarith

lemma CycleDecomposition.arcToCircle_ne_of_ne {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) {i j : Fin C.n}
    (hij : i ≠ j) (z : C.K i) (w : C.K j) :
    C.arcToCircle i z ≠ C.arcToCircle j w := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact C.arcToCircle_ne_of_lt hlt z w
  · exact fun h => C.arcToCircle_ne_of_lt hgt w z h.symm

lemma CycleDecomposition.offset_coe_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    Function.Injective (fun i : Fin C.n => ((C.offset i : ℝ) : AddCircle (2 * Real.pi))) := by
  intro i j h
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  by_cases hi : C.offset i = 0
  · have hi0 : i = ⟨0, C.hn⟩ := (C.offset_eq_zero_iff i).mp hi
    by_cases hj : C.offset j = 0
    · exact hi0.trans ((C.offset_eq_zero_iff j).mp hj).symm
    · exfalso
      have h2pi : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          ((C.offset i : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [hi]
        simpa using (AddCircle.coe_period (p := 2 * Real.pi)).symm
      have hI2 : (2 * Real.pi : ℝ) ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
        ⟨by positivity, by linarith⟩
      have hjI : C.offset j ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
        ⟨lt_of_le_of_ne (C.offset_nonneg j) (Ne.symm hj),
          by linarith [C.offset_lt_two_pi j]⟩
      have hreq : (2 * Real.pi : ℝ) = C.offset j :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) hI2 hjI).mp
          (h2pi.trans h)
      have := C.offset_lt_two_pi j
      linarith
  · have hiI : C.offset i ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
      ⟨lt_of_le_of_ne (C.offset_nonneg i) (Ne.symm hi),
        by linarith [C.offset_lt_two_pi i]⟩
    by_cases hj : C.offset j = 0
    · exfalso
      have h2pi : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          ((C.offset j : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [hj]
        simpa using (AddCircle.coe_period (p := 2 * Real.pi)).symm
      have hI2 : (2 * Real.pi : ℝ) ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
        ⟨by positivity, by linarith⟩
      have hreq : (2 * Real.pi : ℝ) = C.offset i :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) hI2 hiI).mp
          (h2pi.trans h.symm)
      have := C.offset_lt_two_pi i
      linarith
    · have hjI : C.offset j ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
        ⟨lt_of_le_of_ne (C.offset_nonneg j) (Ne.symm hj),
          by linarith [C.offset_lt_two_pi j]⟩
      have hreq : C.offset i = C.offset j :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) hiI hjI).mp h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := C.offset_lt_offset hlt
        linarith
      · have := C.offset_lt_offset hlt
        linarith

lemma CycleDecomposition.p_cycNext_notMem_K {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    C.p (C.cycNext i) ∉ C.K i := by
  intro hmem
  have hcoord_in : (C.e i (C.p (C.cycNext i))).val 0 ∈ Ioo (C.a i) (C.b i) := by
    have hrange := C.coord_image_eq i
    have hmem_range : (C.e i (C.p (C.cycNext i))).val 0 ∈
        Set.range (fun z : C.K i => (C.e i z).val 0) :=
      ⟨⟨C.p (C.cycNext i), hmem⟩, rfl⟩
    rwa [hrange] at hmem_range
  have hcoord_lim : Tendsto (fun z : C.K i => (C.e i z).val 0)
      (𝓝 (⟨C.p (C.cycNext i), hmem⟩ : C.K i)) (𝓝 (C.b i)) := by
    have h1 : comap (Subtype.val : C.K i → M)
          (𝓝 (C.p ⟨(i.val + 1) % C.n, Nat.mod_lt _ C.hn⟩)) =
        𝓝 (⟨C.p (C.cycNext i), hmem⟩ : C.K i) :=
      (nhds_subtype_eq_comap).symm
    have h := C.tendsto_right i
    rwa [h1] at h
  have hcont0 : ContinuousAt (fun z : M => (C.e i z).val 0) (C.p (C.cycNext i)) :=
    (C.arc i).coord_continuousOn.continuousAt ((C.arc i).isOpen.mem_nhds hmem)
  have hlim1 : Tendsto (fun z : C.K i => (C.e i z).val 0)
      (𝓝 (⟨C.p (C.cycNext i), hmem⟩ : C.K i))
      (𝓝 ((C.e i (C.p (C.cycNext i))).val 0)) := by
    have hval : Tendsto (Subtype.val : C.K i → M)
        (𝓝 (⟨C.p (C.cycNext i), hmem⟩ : C.K i)) (𝓝 (C.p (C.cycNext i))) :=
      continuous_subtypeVal.tendsto _
    exact hcont0.tendsto.comp hval
  have heq : (C.e i (C.p (C.cycNext i))).val 0 = C.b i :=
    tendsto_nhds_unique hlim1 hcoord_lim
  linarith [hcoord_in.2]

/-- Pointwise map to the circle: on `K i` use the affine arc parametrization, on the cut
points use the cumulative offset.  `hnotmem : ∀ i j, C.p j ∉ C.K i` is the proposed
`p_notMem_all` field (or an exported lemma from ②). -/
noncomputable def CycleDecomposition.toCircle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M)
    (x : M) : AddCircle (2 * Real.pi) := by
  classical
  exact
    if hx : ∃ i, x ∈ C.K i then
      let i := Classical.choose hx
      C.arcToCircle i ⟨x, Classical.choose_spec hx⟩
    else
      let i := Classical.choose (C.cover x)
      ((C.offset i : ℝ) : AddCircle (2 * Real.pi))

lemma CycleDecomposition.toCircle_eq_arcToCircle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M)
    {x : M} {i : Fin C.n} (hx : x ∈ C.K i) :
    C.toCircle x = C.arcToCircle i ⟨x, hx⟩ := by
  have hex : ∃ j, x ∈ C.K j := ⟨i, hx⟩
  classical
  simp only [CycleDecomposition.toCircle]
  rw [dif_pos hex]
  set j := Classical.choose hex
  have hj : x ∈ C.K j := Classical.choose_spec hex
  have hji : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (C.disjoint j i hne) hj hx
  subst hji
  rfl

lemma CycleDecomposition.toCircle_eq_offset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M)
    (i : Fin C.n) :
    C.toCircle (C.p i) = ((C.offset i : ℝ) : AddCircle (2 * Real.pi)) := by
  have hno : ¬ ∃ j, C.p i ∈ C.K j := by
    rintro ⟨j, hj⟩
    exact C.p_notMem_all j i hj
  classical
  simp only [CycleDecomposition.toCircle]
  rw [dif_neg hno]
  have hji : Classical.choose (C.cover (C.p i)) = i := by
    have hj := Classical.choose_spec (C.cover (C.p i))
    rcases hj with hK | hEq
    · exact absurd hK (C.p_notMem_all _ i)
    · exact (C.p_injective hEq).symm
  rw [hji]

lemma CycleDecomposition.continuousAt_arcToCircle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n)
    {x : M} (hx : x ∈ C.K i) :
    ContinuousAt (C.arcToCircle i) ⟨x, hx⟩ := by
  have hcoord : ContinuousAt (fun z : C.K i => (C.e i z).val 0) ⟨x, hx⟩ := by
    have hcont0 : ContinuousAt (fun z : M => (C.e i z).val 0) x :=
      (C.arc i).coord_continuousOn.continuousAt ((C.arc i).isOpen.mem_nhds hx)
    exact hcont0.tendsto.comp (continuous_subtypeVal.tendsto ⟨x, hx⟩)
  have haff : ContinuousAt (fun z : C.K i =>
      C.offset i + C.normLen i *
        (((C.e i z).val 0 - C.a i) / (C.b i - C.a i))) ⟨x, hx⟩ :=
    (C.continuous_affineArc i).continuousAt.comp hcoord
  have hcircle : ContinuousAt (fun z : C.K i =>
      (((C.offset i + C.normLen i *
        (((C.e i z).val 0 - C.a i) / (C.b i - C.a i))) : ℝ) : AddCircle (2 * Real.pi)))
      ⟨x, hx⟩ :=
    (AddCircle.continuous_mk' (2 * Real.pi)).continuousAt.comp haff
  change ContinuousAt (fun z : C.K i =>
      (((C.offset i + C.normLen i *
        (((C.e i z).val 0 - C.a i) / (C.b i - C.a i))) : ℝ) :
          ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))) ⟨x, hx⟩
  exact hcircle

lemma CycleDecomposition.continuousAt_toCircle_of_mem {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M)
    {x : M} {i : Fin C.n} (hx : x ∈ C.K i) :
    ContinuousAt C.toCircle x := by
  classical
  let g : M → AddCircle (2 * Real.pi) := fun y =>
    if hy : y ∈ C.K i then C.arcToCircle i ⟨y, hy⟩ else 0
  have hg : ContinuousWithinAt g (C.K i) x := by
    rw [continuousWithinAt_iff_continuousAt_domRestrict g hx]
    have hEq : (C.K i).domRestrict g = C.arcToCircle i := by
      funext z
      simp [g, z.property]
    rw [hEq]
    exact C.continuousAt_arcToCircle i hx
  have hg_at : ContinuousAt g x := by
    rw [ContinuousAt]
    have hmem : C.K i ∈ 𝓝 x := (C.arc i).isOpen.mem_nhds hx
    rw [← nhdsWithin_eq_nhds.mpr hmem]
    exact hg
  have hev : C.toCircle =ᶠ[𝓝 x] g := by
    filter_upwards [(C.arc i).isOpen.mem_nhds hx] with y hy
    simp only [g, dif_pos hy]
    exact C.toCircle_eq_arcToCircle hy
  exact hg_at.congr hev.symm

lemma map_subtypeVal_comap_nhds {M : Type*} [TopologicalSpace M] (s : Set M) (p : M) :
    map (Subtype.val : s → M) (comap (Subtype.val : s → M) (𝓝 p)) = 𝓝[s] p := by
  rw [Filter.map_comap, Subtype.range_coe]
  rfl

lemma continuousWithinAt_of_comap {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    {s : Set M} {p : M} {f : M → Y} {g : s → Y}
    (heq : ∀ y : s, f y.val = g y)
    (h : Tendsto g (comap (Subtype.val : s → M) (𝓝 p)) (𝓝 (f p))) :
    ContinuousWithinAt f s p := by
  rw [ContinuousWithinAt]
  have hmap := map_subtypeVal_comap_nhds s p
  have hcomp : Tendsto (f ∘ Subtype.val) (comap (Subtype.val : s → M) (𝓝 p)) (𝓝 (f p)) := by
    refine h.congr' ?_
    filter_upwards with y
    exact (heq y).symm
  rw [← hmap]
  exact tendsto_map'_iff.mpr hcomp

lemma CycleDecomposition.continuousAt_toCircle_of_cut {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    ContinuousAt C.toCircle (C.p i) := by
  classical
  let prev : Fin C.n := cycPrev C.n C.hn i
  have hprev_next : C.cycNext prev = i := C.cycNext_cycPrev i
  have hprev_ne : prev ≠ i := C.cycPrev_ne_self i
  let g : M → AddCircle (2 * Real.pi) := fun y =>
    if hy1 : y ∈ C.K prev then C.arcToCircle prev ⟨y, hy1⟩
    else if hy2 : y ∈ C.K i then C.arcToCircle i ⟨y, hy2⟩
    else ((C.offset i : ℝ) : AddCircle (2 * Real.pi))
  have hgp : g (C.p i) = ((C.offset i : ℝ) : AddCircle (2 * Real.pi)) := by
    have h1 : C.p i ∉ C.K prev := C.p_notMem_all prev i
    have h2 : C.p i ∉ C.K i := C.p_notMem_all i i
    simp [g, h1, h2]
  have hKi : ContinuousWithinAt g (C.K i) (C.p i) := by
    refine continuousWithinAt_of_comap (f := g) (g := fun y : C.K i => C.arcToCircle i y) ?_ ?_
    · intro y
      have hy1 : y.val ∉ C.K prev := by
        intro h
        exact Set.disjoint_left.mp (C.disjoint prev i hprev_ne) h y.property
      simp [g, hy1, y.property]
    · have h := C.tendsto_arcToCircle_left i
      simpa [hgp] using h
  have hprev : ContinuousWithinAt g (C.K prev) (C.p i) := by
    refine continuousWithinAt_of_comap (f := g) (g := fun y : C.K prev => C.arcToCircle prev y) ?_ ?_
    · intro y
      simp [g, y.property]
    · have h := C.tendsto_arcToCircle_right prev
      change Tendsto (fun y : C.K prev => C.arcToCircle prev y)
        (comap Subtype.val (𝓝 (C.p (C.cycNext prev))))
        (𝓝 (((C.offset prev + C.normLen prev : ℝ)) : AddCircle (2 * Real.pi))) at h
      rw [hprev_next] at h
      have hoff : (((C.offset prev + C.normLen prev : ℝ)) : AddCircle (2 * Real.pi)) =
          ((C.offset i : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [C.offset_cycNext prev, hprev_next]
      rw [hoff] at h
      simpa [hgp] using h
  have hmem' : C.K prev ∪ C.K i ∪ {C.p i} ∈ 𝓝 (C.p i) := by
    simpa [prev, cycPrev] using C.nhds_at_cut i
  have hunion : ContinuousWithinAt g (C.K prev ∪ C.K i ∪ {C.p i}) (C.p i) := by
    have h := (hprev.union hKi).insert
    have hset : C.K prev ∪ C.K i ∪ {C.p i} =
        insert (C.p i) (C.K prev ∪ C.K i) := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      tauto
    rw [hset]
    exact h
  have hg_at : ContinuousAt g (C.p i) := by
    rw [ContinuousAt, ← nhdsWithin_eq_nhds.mpr hmem']
    exact hunion
  have hev : C.toCircle =ᶠ[𝓝 (C.p i)] g := by
    filter_upwards [hmem'] with y hy
    rcases hy with (hy | hy) | hy
    · have h : C.toCircle y = C.arcToCircle prev ⟨y, hy⟩ := C.toCircle_eq_arcToCircle hy
      rw [h]
      simp [g, hy]
    · have hy1 : y ∉ C.K prev := by
        intro h'
        exact Set.disjoint_left.mp (C.disjoint prev i hprev_ne) h' hy
      have h : C.toCircle y = C.arcToCircle i ⟨y, hy⟩ := C.toCircle_eq_arcToCircle hy
      rw [h]
      simp [g, hy1, hy]
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [C.toCircle_eq_offset i, hgp]
  exact hg_at.congr hev.symm

lemma CycleDecomposition.continuous_toCircle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    Continuous C.toCircle := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases C.cover x with ⟨i, hx | rfl⟩
  · exact C.continuousAt_toCircle_of_mem hx
  · exact C.continuousAt_toCircle_of_cut i

lemma CycleDecomposition.toCircle_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    Function.Injective C.toCircle := by
  intro x y h
  rcases C.cover x with ⟨i, hx | rfl⟩ <;>
    rcases C.cover y with ⟨j, hy | rfl⟩
  · rw [C.toCircle_eq_arcToCircle hx, C.toCircle_eq_arcToCircle hy] at h
    by_cases hij : i = j
    · subst hij
      exact congrArg Subtype.val (C.arcToCircle_injective i h)
    · exact absurd h (C.arcToCircle_ne_of_ne hij ⟨x, hx⟩ ⟨y, hy⟩)
  · rw [C.toCircle_eq_arcToCircle hx, C.toCircle_eq_offset j] at h
    exact absurd h (C.arcToCircle_ne_offset i j ⟨x, hx⟩)
  · rw [C.toCircle_eq_offset i, C.toCircle_eq_arcToCircle hy] at h
    exact absurd h.symm (C.arcToCircle_ne_offset j i ⟨y, hy⟩)
  · rw [C.toCircle_eq_offset i, C.toCircle_eq_offset j] at h
    exact congrArg C.p (C.offset_coe_injective h)

lemma CycleDecomposition.exists_arc_interval {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) {t : ℝ}
    (ht0 : 0 < t) (ht2 : t < 2 * Real.pi) :
    ∃ i, C.offset i < t ∧ t ≤ C.offset i + C.normLen i := by
  classical
  let S : Finset (Fin C.n) := Finset.univ.filter (fun i => C.offset i < t)
  have h0mem : (⟨0, C.hn⟩ : Fin C.n) ∈ S := by
    simp [S, C.offset_zero, ht0]
  have hne : S.Nonempty := ⟨_, h0mem⟩
  let i := S.max' hne
  have hiS : i ∈ S := Finset.max'_mem S hne
  have hilt : C.offset i < t := by simpa [S] using hiS
  refine ⟨i, hilt, ?_⟩
  by_contra hnot
  have hgt : C.offset i + C.normLen i < t := lt_of_not_ge hnot
  have hi1lt : i.val + 1 < C.n := by
    by_contra hge
    have hle : i.val + 1 ≤ C.n := Nat.succ_le_of_lt i.isLt
    have heq : i.val + 1 = C.n := le_antisymm hle (le_of_not_gt hge)
    have hlast := C.offset_last_add i heq
    linarith [ht2]
  let i1 : Fin C.n := ⟨i.val + 1, hi1lt⟩
  have hi1mem : i1 ∈ S := by
    simp [S, i1, C.offset_next_of_lt i hi1lt, hgt]
  have hlemax : i1 ≤ i := Finset.le_max' S i1 hi1mem
  have hlt : i < i1 := Fin.lt_def.mpr (Nat.lt_succ_self _)
  exact (not_le.mpr hlt) hlemax

lemma CycleDecomposition.toCircle_surjective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) :
    Function.Surjective C.toCircle := by
  intro z
  classical
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 z).val
  have htI : t ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
    (AddCircle.equivIoc (2 * Real.pi) 0 z).property
  have htz : ((t : ℝ) : AddCircle (2 * Real.pi)) = z :=
    AddCircle.coe_equivIoc
  by_cases ht2 : t = 2 * Real.pi
  · refine ⟨C.p ⟨0, C.hn⟩, ?_⟩
    rw [C.toCircle_eq_offset, C.offset_zero]
    rw [← htz, ht2]
    simpa using (AddCircle.coe_period (p := 2 * Real.pi)).symm
  · have ht0 : 0 < t := htI.1
    have htlt : t < 2 * Real.pi := by
      have hle : t ≤ 2 * Real.pi := by simpa using htI.2
      exact lt_of_le_of_ne hle ht2
    obtain ⟨i, hio, hit⟩ := C.exists_arc_interval ht0 htlt
    by_cases hteq : t = C.offset i + C.normLen i
    · have hi1lt : i.val + 1 < C.n := by
        by_contra hge
        have hle : i.val + 1 ≤ C.n := Nat.succ_le_of_lt i.isLt
        have heq : i.val + 1 = C.n := le_antisymm hle (le_of_not_gt hge)
        have hlast := C.offset_last_add i heq
        linarith [htlt, hteq, hlast]
      have hcyc : C.cycNext i = ⟨i.val + 1, hi1lt⟩ := by
        apply Fin.ext
        simp [CycleDecomposition.cycNext, Nat.mod_eq_of_lt hi1lt]
      have hoff : C.offset (C.cycNext i) = C.offset i + C.normLen i := by
        rw [hcyc, C.offset_next_of_lt i hi1lt]
      refine ⟨C.p (C.cycNext i), ?_⟩
      rw [C.toCircle_eq_offset, hoff, ← hteq, htz]
    · have htlt2 : t < C.offset i + C.normLen i := lt_of_le_of_ne hit hteq
      have hnorm := C.normLen_pos i
      set u : ℝ := (t - C.offset i) / C.normLen i
      have hu0 : 0 < u := div_pos (sub_pos.mpr hio) hnorm
      have hu1 : u < 1 := by
        rw [div_lt_one hnorm]
        linarith
      set c : ℝ := C.a i + u * (C.b i - C.a i)
      have hc : c ∈ Ioo (C.a i) (C.b i) := by
        have hden : 0 < C.b i - C.a i := C.arcLen_pos i
        constructor
        · have : c - C.a i = u * (C.b i - C.a i) := by simp [c]
          have hprod : 0 < u * (C.b i - C.a i) := mul_pos hu0 hden
          linarith
        · have : C.b i - c = (1 - u) * (C.b i - C.a i) := by simp [c]; ring
          have hprod : 0 < (1 - u) * (C.b i - C.a i) := mul_pos (by linarith) hden
          linarith
      have hc_range : c ∈ Set.range (fun y : C.K i => (C.e i y).val 0) := by
        rw [C.coord_image_eq i]
        exact hc
      obtain ⟨y, hy⟩ := hc_range
      refine ⟨y.val, ?_⟩
      rw [C.toCircle_eq_arcToCircle y.property]
      have hreal : C.arcReal i (((C.e i y).val : EuclideanSpace ℝ (Fin 1)).ofLp 0) = t := by
        have hcval : ((C.e i y).val : EuclideanSpace ℝ (Fin 1)).ofLp 0 = c := by
          simpa using hy
        rw [hcval]
        unfold CycleDecomposition.arcReal
        have hden : C.b i - C.a i ≠ 0 := ne_of_gt (C.arcLen_pos i)
        have hca : c - C.a i = u * (C.b i - C.a i) := by simp [c]
        rw [hca, mul_div_cancel_right₀ u hden]
        unfold u
        field_simp [ne_of_gt hnorm]
        ring
      rw [CycleDecomposition.arcToCircle_eq_arcReal, hreal, htz]

/-- **GAP ③a (the only remaining ③ input)**: the continuous map `toCircle` is bijective.
No inverse `G` or inverse continuity is needed: compactness of `M` and T2 of `AddCircle`
upgrade a continuous bijection to a homeomorphism via
`Continuous.homeoOfEquivCompactToT2`. -/
theorem CycleDecomposition.toCircle_bijective {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    (C : CycleDecomposition M) : Function.Bijective C.toCircle := by
  exact ⟨C.toCircle_injective, C.toCircle_surjective⟩

/-- **GAP ③ (this file)**: glue the cyclic arc parametrizations into
`M ≃ₜ AddCircle (2π)`.

The construction (fields from v11's `CycleDecomposition`):
* `normLen`/`offset` are defined above; `∑ normLen = 2π`;
* `F : M → AddCircle (2π)` is defined on `K i` by
  `off i + normLen i * ((e i x).val 0 - a i) / (b i - a i)`, and `F (p i) = off i`;
  `p_injective`, `p_notMem`, `disjoint` make the piecewise definition independent of the
  chosen index; `tendsto_left`/`tendsto_right` and `nhds_at_cut` give continuity at cut
  points;
* `G : AddCircle (2π) → M` is the inverse: use `AddCircle.equivIoc` on each cyclic interval
  `(offset i, offset (i+1))`, invert the affine normalization and use `C.e i |>.symm`
  (equivalently `coord_image_eq` + `ArcIn.homeomorph_Ioo`); endpoints map to `p i`;
  endpoint continuity uses `tendsto_left`/`tendsto_right`;
* `cover`/`disjoint`/`p_injective`/`closure_subset` give bijectivity; compactness of `M`
  and T2 of `AddCircle (2π)` finish by `Continuous.homeoOfEquivCompactToT2`. -/
theorem homeomorph_addCircle_of_cycleDecomposition
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M]
    (C : CycleDecomposition M) :
    Nonempty (M ≃ₜ AddCircle (2 * Real.pi)) := by
  let f : M ≃ AddCircle (2 * Real.pi) :=
    Equiv.ofBijective C.toCircle C.toCircle_bijective
  have hf : Continuous f := by
    simpa [f] using C.continuous_toCircle
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := f) hf⟩

/-- **Main target**. -/
theorem exists_homeomorph_addCircle_of_compactConnected_oneManifold
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M]
    (hbd : (𝓡∂ 1).boundary M = ∅) :
    Nonempty (M ≃ₜ AddCircle (2 * Real.pi)) := by
  obtain ⟨C⟩ := CutData.exists_cycleDecomposition_of_compactConnected_oneManifold hbd
  exact homeomorph_addCircle_of_cycleDecomposition C

/-- Frontier form. -/
theorem exists_homeomorph_addCircle_of_frontier
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M]
    (hbd : (𝓡∂ 1).boundary M = ∅) :
    Nonempty (M ≃ₜ AddCircle (2 * Real.pi)) :=
  exists_homeomorph_addCircle_of_compactConnected_oneManifold hbd

end

end TauCeti

end
