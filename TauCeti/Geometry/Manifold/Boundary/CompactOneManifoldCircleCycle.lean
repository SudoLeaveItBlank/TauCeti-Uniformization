/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircle

/-!
# Cyclic order of the arcs of a compact connected boundaryless one-manifold

This file starts the construction of `CycleDecomposition` (GAP ② of the circle
classification).  For a boundaryless compact connected one-manifold `M`, a cut set `P` has
nonempty finite set of sides `D.Ends`, and the fixed-point-free permutation `D.nextEnd` walks
around the arcs.  We take a base end `ω₀`, let `n` be its minimal period, and index the orbit by
`Fin n`.  The present file sets up the orbit and its basic periodicity lemmas; the open/closed
connectedness argument and the chart assembly are built on top of it.
-/

public section

open Set Topology Filter
open scoped Manifold unitInterval

namespace TauCeti

noncomputable section

namespace CutData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]

variable [T2Space M] [ConnectedSpace M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- A base end: the `true` side of any point of the nonempty cut set. -/
lemma exists_baseEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    Nonempty (D.Ends hB.toFinset) := by
  obtain ⟨p, hp⟩ := D.nonempty_P
  exact ⟨⟨.inl (p, true), (D.inl_mem_ends_iff (B := hB.toFinset)).2 hp⟩⟩

/-- The successor index on `Fin n` (cyclic). -/
def cycSucc {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- The orbit of a base end under the cyclic successor `nextEnd`. -/
def orbit (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) :
    Fin (Function.minimalPeriod (D.nextEnd hB) ω0) → D.Ends hB.toFinset :=
  fun i => (D.nextEnd hB)^[i.val] ω0

omit [ConnectedSpace M] [CompactSpace M] in
lemma orbit_injective (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) : Function.Injective (D.orbit hB ω0) := by
  intro i j hij
  apply Fin.ext
  exact Function.iterate_injOn_Iio_minimalPeriod (f := D.nextEnd hB) (x := ω0) i.isLt j.isLt hij

omit [ConnectedSpace M] [CompactSpace M] in
lemma orbit_zero (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) :
    D.orbit hB ω0 ⟨0, D.minimalPeriod_pos hB ω0⟩ = ω0 := by
  simp [orbit]

omit [ConnectedSpace M] [CompactSpace M] in
lemma orbit_next (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbit hB ω0 (cycSucc (D.minimalPeriod_pos hB ω0) i) =
      D.nextEnd hB (D.orbit hB ω0 i) := by
  have hi : i.val < Function.minimalPeriod (D.nextEnd hB) ω0 := i.isLt
  by_cases h : i.val + 1 < Function.minimalPeriod (D.nextEnd hB) ω0
  · have hmod : (i.val + 1) % Function.minimalPeriod (D.nextEnd hB) ω0 = i.val + 1 :=
      Nat.mod_eq_of_lt h
    simp only [orbit, cycSucc, hmod, Function.iterate_succ_apply']
  · have hle : i.val + 1 ≤ Function.minimalPeriod (D.nextEnd hB) ω0 := Nat.succ_le_of_lt hi
    have heq : i.val + 1 = Function.minimalPeriod (D.nextEnd hB) ω0 :=
      le_antisymm hle (Nat.le_of_not_gt h)
    have hmod : (i.val + 1) % Function.minimalPeriod (D.nextEnd hB) ω0 = 0 := by
      rw [heq, Nat.mod_self]
    simp only [orbit, cycSucc, hmod, Function.iterate_zero]
    rw [← Function.iterate_succ_apply' (D.nextEnd hB) i.val ω0]
    change id ω0 = (D.nextEnd hB)^[i.val + 1] ω0
    rw [heq, Function.iterate_minimalPeriod]
    rfl

omit [ConnectedSpace M] [CompactSpace M] in
lemma orbit_period (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) :
    (D.nextEnd hB)^[Function.minimalPeriod (D.nextEnd hB) ω0] ω0 = ω0 :=
  Function.iterate_minimalPeriod

end CutData

end

end TauCeti

end
