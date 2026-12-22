/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleCycle
public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleAux

/-!
# Connectedness of the cyclic orbit of arcs

For a compact connected boundaryless one-manifold `M` with cut data `D` and a base end `ω₀`, the
orbit of the cyclic successor `D.nextEnd` gives finitely many arcs `orbitArc i` and points
`orbitPoint i`. We prove that the union `U` of these arcs and points is open, closed and
nonempty; connectedness of `M` then gives `U = univ`. Consequently every cut point and every arc
occurs in the orbit, and the orbit points are pairwise distinct.
-/

public section

open Set Topology Filter
open scoped Manifold unitInterval

namespace TauCeti

noncomputable section

namespace CutData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] [T2Space M]

/-- The successor index on `Fin n` (cyclic). -/
@[expose] def succIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- The predecessor index on `Fin n` (cyclic). -/
@[expose] def predIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

lemma pred_mod_succ {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ((i + n - 1) % n + 1) % n = i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have h1 : (0 + n - 1) % n = n - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel hn, Nat.mod_self]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 : (j + 1 + n - 1) % n = j := by
      have h2 : j + 1 + n - 1 = j + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)

/-- The `i`-th end of the orbit of `ω0` under the cyclic successor. -/
@[expose] noncomputable def orb (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : D.Ends hB.toFinset :=
  (D.nextEnd hB)^[i.val] ω0

/-- The point of `P` underlying the `i`-th end of the orbit. -/
@[expose] def orbitPoint (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : M :=
  endPoint (D.orb hB ω0 i).val

/-- The arc of the `i`-th end of the orbit. -/
@[expose] def orbitArc (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : Set M :=
  D.arcOf (D.orb hB ω0 i).val

/-- The `i`-th arc together with its starting point. -/
@[expose] def orbitPiece (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) : Set M :=
  D.orbitArc hB ω0 i ∪ {D.orbitPoint hB ω0 i}

/-- The union of the orbit arcs and their endpoints. -/
@[expose] def orbitSet (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) : Set M :=
  ⋃ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0), D.orbitPiece hB ω0 i

lemma orb_injective (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) : Function.Injective (D.orb hB ω0) := by
  intro i j hij
  have h := Function.iterate_injOn_Iio_minimalPeriod (f := D.nextEnd hB) (x := ω0)
    (show i.val ∈ Iio (Function.minimalPeriod (D.nextEnd hB) ω0) from i.isLt)
    (show j.val ∈ Iio (Function.minimalPeriod (D.nextEnd hB) ω0) from j.isLt) hij
  exact Fin.ext h

lemma orb_succ (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orb hB ω0 (succIdx (D.minimalPeriod_pos hB ω0) i) = D.nextEnd hB (D.orb hB ω0 i) := by
  simp only [orb, succIdx]
  rw [← Function.iterate_succ_apply' (D.nextEnd hB) i.val ω0]
  rw [← Function.iterate_mod_minimalPeriod_eq (f := D.nextEnd hB) (x := ω0) (n := i.val + 1)]

lemma orb_pred_next (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.nextEnd hB (D.orb hB ω0 (predIdx (D.minimalPeriod_pos hB ω0) i)) = D.orb hB ω0 i := by
  simp only [orb, predIdx]
  rw [← Function.iterate_succ_apply' (D.nextEnd hB)
    ((i.val + Function.minimalPeriod (D.nextEnd hB) ω0 - 1) %
      Function.minimalPeriod (D.nextEnd hB) ω0) ω0]
  rw [← Function.iterate_mod_minimalPeriod_eq (f := D.nextEnd hB) (x := ω0)
    (n := (i.val + Function.minimalPeriod (D.nextEnd hB) ω0 - 1) %
      Function.minimalPeriod (D.nextEnd hB) ω0 + 1)]
  rw [pred_mod_succ (D.minimalPeriod_pos hB ω0) i.isLt]

lemma nextEnd_flipEnds (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (x : D.Ends hB.toFinset) : D.flipEnds (D.nextEnd hB x) = D.otherEnd hB x := by
  change D.flipEnds (D.flipEnds (D.otherEnd hB x)) = D.otherEnd hB x
  exact D.flipEnds_involutive _

lemma nextEnd_otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (x : D.Ends hB.toFinset) : D.nextEnd hB (D.otherEnd hB x) = D.flipEnds x := by
  change D.flipEnds (D.otherEnd hB (D.otherEnd hB x)) = D.flipEnds x
  rw [D.otherEnd_involutive hB x]

lemma orbitArc_subset_compl_P (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitArc hB ω0 i ⊆ D.Pᶜ := by
  simpa only [orbitArc] using D.arcOf_subset_compl_P (D.orb hB ω0 i).val

lemma orbitPoint_mem_P (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 i ∈ D.P := by
  simpa only [orbitPoint] using D.endPoint_mem_P hBempty (D.orb hB ω0 i)

lemma orbitArc_isOpen (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    IsOpen (D.orbitArc hB ω0 i) := by
  obtain ⟨c, hω, -⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
  have hp : D.orbitPoint hB ω0 i ∈ D.P := D.orbitPoint_mem_P hB hBempty ω0 i
  obtain ⟨e, α, β, h⟩ := D.exists_arcOf_side hp c
  have hK : D.orbitArc hB ω0 i = D.arcOf (.inl (D.orbitPoint hB ω0 i, c)) := by
    rw [orbitArc, hω]
    rfl
  rw [hK]
  exact h.isOpen

lemma orbitArc_nonempty (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    (D.orbitArc hB ω0 i).Nonempty := by
  obtain ⟨c, -, hJ⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
  have hp : D.orbitPoint hB ω0 i ∈ D.P := D.orbitPoint_mem_P hB hBempty ω0 i
  have hmem : D.q (D.orbitPoint hB ω0 i) c ∈
      D.J (D.orbitPoint hB ω0 i) c := (D.sides _ hp).mem c
  exact ⟨D.q (D.orbitPoint hB ω0 i) c, by simpa only [orbitArc] using hJ hmem⟩

lemma orbitPoint_mem_closure_orbitArc (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 i ∈ closure (D.orbitArc hB ω0 i) := by
  simpa only [orbitPoint, orbitArc] using D.endPoint_mem_closure_arcOf hBempty (D.orb hB ω0 i)

lemma orbitArc_closure_subset (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    closure (D.orbitArc hB ω0 i) ⊆
      D.orbitArc hB ω0 i ∪
        {D.orbitPoint hB ω0 i,
          D.orbitPoint hB ω0 (succIdx (D.minimalPeriod_pos hB ω0) i)} := by
  have h := D.closure_arcOf_subset hbd hB hBempty (D.orb hB ω0 i)
  rw [← D.orb_succ hB ω0 i] at h
  simpa only [orbitArc, orbitPoint] using h

lemma flipEnds_orbit_pred (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.flipEnds (D.orb hB ω0 i) =
      D.otherEnd hB (D.orb hB ω0 (predIdx (D.minimalPeriod_pos hB ω0) i)) := by
  rw [← D.orb_pred_next hB ω0 i]
  exact D.nextEnd_flipEnds hB _

/-- The union `U` of the orbit arcs and their endpoints is open. -/
lemma orbitSet_isOpen (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) :
    IsOpen (D.orbitSet hB ω0) := by
  have hn : 0 < Function.minimalPeriod (D.nextEnd hB) ω0 := D.minimalPeriod_pos hB ω0
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change x ∈ ⋃ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0), D.orbitPiece hB ω0 i at hx
  rw [mem_iUnion] at hx
  obtain ⟨i, hxi⟩ := hx
  rw [orbitPiece, mem_union, mem_singleton_iff] at hxi
  rcases hxi with hxK | rfl
  · refine Filter.mem_of_superset ((D.orbitArc_isOpen hB hBempty ω0 i).mem_nhds hxK) ?_
    intro y hy
    exact mem_iUnion.2 ⟨i, by simp only [orbitPiece, mem_union, mem_singleton_iff]; exact Or.inl hy⟩
  · set p := D.orbitPoint hB ω0 i with hpdef
    have hp : p ∈ D.P := D.orbitPoint_mem_P hB hBempty ω0 i
    have hs := D.sides p hp
    obtain ⟨c, hω, hJ⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
    have hω' : (D.orb hB ω0 i).val = (.inl (p, c) : M × Bool ⊕ M) := by
      simpa only [hpdef, orbitPoint] using hω
    have hflipval : (D.flipEnds (D.orb hB ω0 i)).val =
        (.inl (p, !c) : M × Bool ⊕ M) := by
      change (flipEnd (D.orb hB ω0 i).val) = _
      rw [hω']
      rfl
    have hpP : p ∈ D.P := hp
    have hJflip : D.J p (!c) ⊆ D.arcOf (D.flipEnds (D.orb hB ω0 i)).val := by
      have h := D.J_subset_arcOf hpP (!c)
      rwa [← hflipval] at h
    have harc : D.arcOf (D.flipEnds (D.orb hB ω0 i)).val =
        D.arcOf (D.orb hB ω0 (predIdx hn i)).val := by
      rw [D.flipEnds_orbit_pred hB ω0 i]
      exact D.otherEnd_arcOf hB _
    have hJother : D.J p (!c) ⊆ D.orbitArc hB ω0 (predIdx hn i) := by
      rw [harc] at hJflip
      simpa only [orbitArc] using hJflip
    have hJc : D.J p c ⊆ D.orbitArc hB ω0 i := by
      simpa only [orbitArc, hω', endPoint_inl] using hJ
    have hcover : D.J p true ∪ D.J p false ⊆
        D.orbitArc hB ω0 i ∪ D.orbitArc hB ω0 (predIdx hn i) := by
      cases c with
      | false =>
          intro y hy
          rcases hy with h | h
          · exact Or.inr (by simpa using hJother h)
          · exact Or.inl (hJc h)
      | true =>
          intro y hy
          rcases hy with h | h
          · exact Or.inl (hJc h)
          · exact Or.inr (by simpa using hJother h)
    have hsub : D.N p ⊆ D.orbitSet hB ω0 := by
      intro y hy
      by_cases hyp : y = p
      · rw [hyp]
        exact mem_iUnion.2 ⟨i, by rw [orbitPiece]; exact Or.inr rfl⟩
      · have hy' := hs.diff_subset ⟨hy, fun h => hyp (by simpa using h)⟩
        rcases hcover hy' with h | h
        · exact mem_iUnion.2 ⟨i, by rw [orbitPiece]; exact Or.inl h⟩
        · exact mem_iUnion.2 ⟨predIdx hn i, by rw [orbitPiece]; exact Or.inl h⟩
    exact Filter.mem_of_superset (hs.isOpen.mem_nhds hs.mem_nhds) hsub

/-- The union `U` of the orbit arcs and their endpoints is closed. -/
lemma orbitSet_isClosed (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) :
    IsClosed (D.orbitSet hB ω0) := by
  rw [← closure_subset_iff_isClosed]
  change closure (⋃ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0), D.orbitPiece hB ω0 i) ⊆
    ⋃ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0), D.orbitPiece hB ω0 i
  rw [closure_iUnion_of_finite]
  intro x hx
  rw [mem_iUnion] at hx ⊢
  obtain ⟨i, hxi⟩ := hx
  rw [orbitPiece, closure_union, closure_singleton] at hxi
  rcases hxi with hxK | hxpt
  · have hsub := D.orbitArc_closure_subset hbd hB hBempty ω0 i hxK
    rcases hsub with h | h
    · exact ⟨i, by rw [orbitPiece]; exact Or.inl h⟩
    · rw [mem_insert_iff, mem_singleton_iff] at h
      rcases h with hx | hx
      · exact ⟨i, by rw [orbitPiece]; exact Or.inr hx⟩
      · exact ⟨succIdx (D.minimalPeriod_pos hB ω0) i,
          by rw [orbitPiece]; exact Or.inr hx⟩
  · exact ⟨i, by rw [orbitPiece]; exact Or.inr hxpt⟩

lemma orbitSet_nonempty (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) : (D.orbitSet hB ω0).Nonempty := by
  have hn : 0 < Function.minimalPeriod (D.nextEnd hB) ω0 := D.minimalPeriod_pos hB ω0
  exact ⟨D.orbitPoint hB ω0 ⟨0, hn⟩,
    mem_iUnion.2 ⟨⟨0, hn⟩, by rw [orbitPiece]; exact Or.inr rfl⟩⟩

lemma mem_orbit_of_nextEnd_mem (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) {y : D.Ends hB.toFinset}
    (hy : D.nextEnd hB y ∈ Set.range (fun k : ℕ => (D.nextEnd hB)^[k] ω0)) :
    y ∈ Set.range (fun k : ℕ => (D.nextEnd hB)^[k] ω0) := by
  obtain ⟨t, ht⟩ := hy
  have hfy : D.nextEnd hB y = (D.nextEnd hB)^[t] ω0 := ht.symm
  set f := D.nextEnd hB
  set n := Function.minimalPeriod f ω0
  have hn : 0 < n := D.minimalPeriod_pos hB ω0
  have hper : f^[n] ω0 = ω0 := Function.iterate_minimalPeriod
  have h1 : f^[n] (f y) = f y := by
    rw [hfy]
    rw [← Function.iterate_add_apply (f := f) (m := n) (n := t)]
    rw [add_comm n t, Function.iterate_add_apply, hper]
  have hfix : f^[n] y = y := by
    apply (D.nextEnd_bijective hB).1
    change f (f^[n] y) = f y
    rw [← Function.iterate_succ_apply' f n y]
    rw [Function.iterate_succ_apply]
    exact h1
  refine ⟨n - 1 + t, ?_⟩
  change f^[n - 1 + t] ω0 = y
  rw [Function.iterate_add_apply]
  rw [← hfy]
  have hstep : f^[n - 1] (f y) = f^[n] y := by
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
    conv_rhs => rw [← hn1]
    rw [Function.iterate_add_apply]
    rfl
  rw [hstep, hfix]

lemma iterate_flipEnds_eq (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    ∀ (m : ℕ) (x : D.Ends hB.toFinset),
      (D.nextEnd hB)^[m] (D.flipEnds ((D.nextEnd hB)^[m] x)) = D.flipEnds x := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hstep : D.nextEnd hB (D.flipEnds (D.nextEnd hB ((D.nextEnd hB)^[m] x))) =
          D.flipEnds ((D.nextEnd hB)^[m] x) := by
        rw [D.nextEnd_flipEnds hB, D.nextEnd_otherEnd hB]
      rw [hstep]
      exact ih x

lemma orbitPoint_notMem_orbitArc (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 i ∉ D.orbitArc hB ω0 j := by
  intro hmem
  exact (D.orbitArc_subset_compl_P hB ω0 j hmem) (D.orbitPoint_mem_P hB hBempty ω0 i)

/-- The two arcs adjacent to `orbitPoint i` together with the point itself form a neighbourhood
of `orbitPoint i`. -/
lemma orbitSet_nhds_at_cut (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    (D.orbitArc hB ω0 (predIdx (D.minimalPeriod_pos hB ω0) i) ∪
        D.orbitArc hB ω0 i ∪ {D.orbitPoint hB ω0 i}) ∈ 𝓝 (D.orbitPoint hB ω0 i) := by
  have hn : 0 < Function.minimalPeriod (D.nextEnd hB) ω0 := D.minimalPeriod_pos hB ω0
  set p := D.orbitPoint hB ω0 i with hpdef
  have hp : p ∈ D.P := D.orbitPoint_mem_P hB hBempty ω0 i
  have hs := D.sides p hp
  obtain ⟨c, hω, hJ⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
  have hω' : (D.orb hB ω0 i).val = (.inl (p, c) : M × Bool ⊕ M) := by
    simpa only [hpdef, orbitPoint] using hω
  have hflipval : (D.flipEnds (D.orb hB ω0 i)).val =
      (.inl (p, !c) : M × Bool ⊕ M) := by
    change (flipEnd (D.orb hB ω0 i).val) = _
    rw [hω']
    rfl
  have hJflip : D.J p (!c) ⊆ D.arcOf (D.flipEnds (D.orb hB ω0 i)).val := by
    have h := D.J_subset_arcOf hp (!c)
    rwa [← hflipval] at h
  have harc : D.arcOf (D.flipEnds (D.orb hB ω0 i)).val =
      D.arcOf (D.orb hB ω0 (predIdx hn i)).val := by
    rw [D.flipEnds_orbit_pred hB ω0 i]
    exact D.otherEnd_arcOf hB _
  have hJother : D.J p (!c) ⊆ D.orbitArc hB ω0 (predIdx hn i) := by
    rw [harc] at hJflip
    simpa only [orbitArc] using hJflip
  have hJc : D.J p c ⊆ D.orbitArc hB ω0 i := by
    simpa only [orbitArc, hω', endPoint_inl] using hJ
  have hcover : D.J p true ∪ D.J p false ⊆
      D.orbitArc hB ω0 (predIdx hn i) ∪ D.orbitArc hB ω0 i := by
    cases c with
    | false =>
        intro y hy
        rcases hy with h | h
        · exact Or.inl (by simpa using hJother h)
        · exact Or.inr (hJc h)
    | true =>
        intro y hy
        rcases hy with h | h
        · exact Or.inr (hJc h)
        · exact Or.inl (by simpa using hJother h)
  have hNsub : D.N p ⊆
      D.orbitArc hB ω0 (predIdx hn i) ∪ D.orbitArc hB ω0 i ∪ {p} := by
    intro y hy
    by_cases hyp : y = p
    · rw [hyp]
      exact Or.inr rfl
    · have hy' := hs.diff_subset ⟨hy, fun h => hyp (by simpa using h)⟩
      rcases hcover hy' with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
  exact Filter.mem_of_superset (hs.isOpen.mem_nhds hs.mem_nhds) hNsub

lemma orbitPoint_succ_eq_endPoint_otherEnd (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset)
    (i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitPoint hB ω0 (succIdx (D.minimalPeriod_pos hB ω0) i) =
      endPoint (D.otherEnd hB (D.orb hB ω0 i)).val := by
  have h1 : D.orb hB ω0 (succIdx (D.minimalPeriod_pos hB ω0) i) =
      D.flipEnds (D.otherEnd hB (D.orb hB ω0 i)) := by
    rw [D.orb_succ hB ω0 i]
    rfl
  change endPoint (D.orb hB ω0 (succIdx (D.minimalPeriod_pos hB ω0) i)).val = _
  rw [h1, D.endPoint_flipEnds]

/-- The cyclic orbit has at least two arcs. -/
lemma minimalPeriod_ge_two (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) :
    2 ≤ Function.minimalPeriod (D.nextEnd hB) ω0 := by
  have hn : 0 < Function.minimalPeriod (D.nextEnd hB) ω0 := D.minimalPeriod_pos hB ω0
  by_contra hlt
  have hn1 : Function.minimalPeriod (D.nextEnd hB) ω0 = 1 := by omega
  let i0 : Fin (Function.minimalPeriod (D.nextEnd hB) ω0) := ⟨0, hn⟩
  have hsucc : succIdx hn i0 = i0 := by
    apply Fin.ext
    change (0 + 1) % Function.minimalPeriod (D.nextEnd hB) ω0 = 0
    rw [hn1]
  have hpt := D.orbitPoint_succ_eq_endPoint_otherEnd hB ω0 i0
  rw [hsucc] at hpt
  obtain ⟨c, hω, hJc⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i0)
  obtain ⟨d, hωd, hJd⟩ := D.exists_side_of_end hBempty (D.otherEnd hB (D.orb hB ω0 i0))
  have hω' : (D.orb hB ω0 i0).val =
      (.inl (D.orbitPoint hB ω0 i0, c) : M × Bool ⊕ M) := by
    rw [hω]
    rfl
  have hωd' : (D.otherEnd hB (D.orb hB ω0 i0)).val =
      (.inl (D.orbitPoint hB ω0 i0, d) : M × Bool ⊕ M) := by
    rw [hωd, ← hpt]
  have hEnd : endPoint (D.otherEnd hB (D.orb hB ω0 i0)).val =
      endPoint (D.orb hB ω0 i0).val := by
    rw [← hpt]
    rfl
  have hflip := D.flipEnds_eq_of_endPoint_eq hB hBempty hEnd
    (fun h => D.otherEnd_ne hB (D.orb hB ω0 i0) (congrArg Subtype.val h))
  have hflip2 : D.otherEnd hB (D.orb hB ω0 i0) = D.flipEnds (D.orb hB ω0 i0) := by
    have h := congrArg (fun x : D.Ends hB.toFinset => D.flipEnds x) hflip
    rwa [D.flipEnds_involutive] at h
  have hflipval : (D.flipEnds (D.orb hB ω0 i0)).val =
      (.inl (D.orbitPoint hB ω0 i0, !c) : M × Bool ⊕ M) := by
    change flipEnd (D.orb hB ω0 i0).val = _
    rw [hω']
    rfl
  have hd : d = !c := by
    have h1 := hωd'
    rw [hflip2, hflipval] at h1
    exact (congrArg Prod.snd (Sum.inl.inj h1)).symm
  have hp : D.orbitPoint hB ω0 i0 ∈ D.P := D.orbitPoint_mem_P hB hBempty ω0 i0
  obtain ⟨e, α, β, he0⟩ := D.exists_arcOf_side hp c
  have hK : D.arcOf (.inl (D.orbitPoint hB ω0 i0, c)) = D.orbitArc hB ω0 i0 := by
    rw [← hω']
    rfl
  have he : IsArcIn e α β (D.orbitArc hB ω0 i0) := by rwa [hK] at he0
  have hpK : D.orbitPoint hB ω0 i0 ∉ D.orbitArc hB ω0 i0 :=
    D.orbitPoint_notMem_orbitArc hB hBempty ω0 i0 i0
  have hJcK : D.J (D.orbitPoint hB ω0 i0) c ⊆ D.orbitArc hB ω0 i0 := by
    simpa only [orbitPoint, orbitArc] using hJc
  have hJdK : D.J (D.orbitPoint hB ω0 i0) d ⊆ D.orbitArc hB ω0 i0 := by
    have hJd' : D.J (D.orbitPoint hB ω0 i0) d ⊆
        D.arcOf (D.otherEnd hB (D.orb hB ω0 i0)).val := by
      simpa only [← hpt] using hJd
    rw [D.otherEnd_arcOf hB] at hJd'
    simpa only [orbitArc] using hJd'
  have hJtrue : D.J (D.orbitPoint hB ω0 i0) true ⊆ D.orbitArc hB ω0 i0 := by
    cases c with
    | true => simpa using hJcK
    | false =>
        have hd' : d = true := by simpa using hd
        simpa only [hd'] using hJdK
  have hJfalse : D.J (D.orbitPoint hB ω0 i0) false ⊆ D.orbitArc hB ω0 i0 := by
    cases c with
    | true =>
        have hd' : d = false := by simpa using hd
        simpa only [hd'] using hJdK
    | false => simpa using hJcK
  exact D.not_subset_and_subset hp he hpK hJtrue hJfalse

variable [ConnectedSpace M]

/-- The union `U` of the orbit arcs and their endpoints covers `M`. -/
lemma orbitSet_eq_univ (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) :
    D.orbitSet hB ω0 = univ := by
  have hclopen : IsClopen (D.orbitSet hB ω0) :=
    ⟨D.orbitSet_isClosed hbd hB hBempty ω0, D.orbitSet_isOpen hB hBempty ω0⟩
  rcases isClopen_iff.1 hclopen with h | h
  · exact absurd (D.orbitSet_nonempty hB ω0) (by rw [h]; exact Set.not_nonempty_empty)
  · exact h

lemma exists_orbitPiece_of_mem (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) (x : M) :
    ∃ i, x ∈ D.orbitArc hB ω0 i ∨ x = D.orbitPoint hB ω0 i := by
  have hx : x ∈ D.orbitSet hB ω0 := by
    rw [D.orbitSet_eq_univ hbd hB hBempty ω0]
    exact mem_univ x
  change x ∈ ⋃ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0), D.orbitPiece hB ω0 i at hx
  rw [mem_iUnion] at hx
  obtain ⟨i, hxi⟩ := hx
  rw [orbitPiece, mem_union, mem_singleton_iff] at hxi
  exact ⟨i, hxi⟩

lemma exists_orbitPoint_of_mem_P (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) {p : M} (hp : p ∈ D.P) :
    ∃ i, D.orbitPoint hB ω0 i = p := by
  obtain ⟨i, hxi | hxi⟩ := D.exists_orbitPiece_of_mem hbd hB hBempty ω0 p
  · exact absurd hp (D.orbitArc_subset_compl_P hB ω0 i hxi)
  · exact ⟨i, hxi.symm⟩

lemma exists_orbitArc_of_mem_ends (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    {ω : M × Bool ⊕ M} (hω : ω ∈ D.ends hB.toFinset) :
    ∃ i, D.arcOf ω = D.orbitArc hB ω0 i := by
  obtain ⟨p, c, hωp⟩ := D.exists_inl_of_mem_ends hBempty hω
  have hp : p ∈ D.P := (D.inl_mem_ends_iff (B := hB.toFinset)).1 (hωp ▸ hω)
  obtain ⟨i, hi⟩ := D.exists_orbitPoint_of_mem_P hbd hB hBempty ω0 hp
  obtain ⟨ci, hωi, -⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
  have hval : (D.orb hB ω0 i).val = (.inl (p, ci) : M × Bool ⊕ M) := by
    rw [hωi]
    exact congrArg (fun x => (Sum.inl (x, ci) : M × Bool ⊕ M)) hi
  by_cases hc : c = ci
  · refine ⟨i, ?_⟩
    have hEq : ω = (D.orb hB ω0 i).val := by
      rw [hωp, hval, hc]
    rw [hEq, orbitArc]
  · have hc' : c = !ci := by
      cases c <;> cases ci
      · exact absurd rfl hc
      · rfl
      · rfl
      · exact absurd rfl hc
    refine ⟨predIdx (D.minimalPeriod_pos hB ω0) i, ?_⟩
    have hflipval : (D.flipEnds (D.orb hB ω0 i)).val =
        (.inl (p, c) : M × Bool ⊕ M) := by
      change (flipEnd (D.orb hB ω0 i).val) = _
      rw [hval, hc']
      rfl
    have hEq : ω = (D.flipEnds (D.orb hB ω0 i)).val := by
      rw [hωp, hflipval]
    rw [hEq, D.flipEnds_orbit_pred hB ω0 i, orbitArc]
    exact D.otherEnd_arcOf hB _

lemma exists_orbitArc_of_notMem_P (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    {y : M} (hy : y ∉ D.P) :
    ∃ i, connectedComponentIn D.Pᶜ y = D.orbitArc hB ω0 i := by
  obtain ⟨e, α, β, h⟩ := D.arc y hy
  rcases D.exists_of_endpoint h
      (c := sInf ((fun z => (e z).val 0) '' connectedComponentIn D.Pᶜ y)) (Or.inl rfl) with
    ⟨z, -, hzB, -⟩ | ⟨p, hp, c, harc, -⟩
  · rw [hbd] at hzB
    exact hzB.elim
  · have hmem : (.inl (p, c) : M × Bool ⊕ M) ∈ D.ends hB.toFinset :=
      (D.inl_mem_ends_iff (B := hB.toFinset)).2 hp
    obtain ⟨i, hi⟩ := D.exists_orbitArc_of_mem_ends hbd hB hBempty ω0 hmem
    exact ⟨i, by rw [← harc, hi]⟩

lemma single_orbit_of_orbitPoint_eq (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    {i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)} (hij : i ≠ j)
    (hp : D.orbitPoint hB ω0 i = D.orbitPoint hB ω0 j) :
    ∀ ω : D.Ends hB.toFinset, ∃ k : ℕ, (D.nextEnd hB)^[k] ω0 = ω := by
  let f := D.nextEnd hB
  let O := Set.range (fun k : ℕ => f^[k] ω0)
  have hback : ∀ (m : ℕ) {y : D.Ends hB.toFinset}, f^[m] y ∈ O → y ∈ O := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih =>
        intro y hy
        apply ih
        apply D.mem_orbit_of_nextEnd_mem hB ω0
        rw [Function.iterate_succ_apply'] at hy
        exact hy
  have hOrbit_inj := D.orb_injective hB ω0
  have hne_orb : D.orb hB ω0 i ≠ D.orb hB ω0 j := fun h => hij (hOrbit_inj h)
  have hp' : endPoint (D.orb hB ω0 i).val = endPoint (D.orb hB ω0 j).val := by
    simpa only [orbitPoint] using hp
  have hflip : D.flipEnds (D.orb hB ω0 i) = D.orb hB ω0 j :=
    D.flipEnds_eq_of_endPoint_eq hB hBempty hp' hne_orb
  have hτ0 : D.flipEnds ω0 ∈ O := by
    have h1 := D.iterate_flipEnds_eq hB i.val ω0
    have h2 : f^[i.val] (D.flipEnds (D.orb hB ω0 i)) = D.flipEnds ω0 := by
      simpa only [orb] using h1
    rw [hflip] at h2
    refine ⟨i.val + j.val, ?_⟩
    change f^[i.val + j.val] ω0 = D.flipEnds ω0
    rw [Function.iterate_add_apply, ← h2]
    rfl
  have hflip_mem : ∀ k : ℕ, D.flipEnds (f^[k] ω0) ∈ O := by
    intro k
    apply hback k
    have h1 := D.iterate_flipEnds_eq hB k ω0
    rw [h1]
    exact hτ0
  intro ω
  obtain ⟨p, c, hωp⟩ := D.exists_inl_of_mem_ends hBempty ω.property
  have hpP : p ∈ D.P := (D.inl_mem_ends_iff (B := hB.toFinset)).1 (hωp ▸ ω.property)
  obtain ⟨i, hi⟩ := D.exists_orbitPoint_of_mem_P hbd hB hBempty ω0 hpP
  by_cases hEq : ω = D.orb hB ω0 i
  · exact ⟨i.val, by simpa only [orb] using hEq.symm⟩
  · have hp'' : endPoint ω.val = endPoint (D.orb hB ω0 i).val := by
      rw [hωp]
      change p = D.orbitPoint hB ω0 i
      rw [hi]
    have hflipω : D.flipEnds ω = D.orb hB ω0 i :=
      D.flipEnds_eq_of_endPoint_eq hB hBempty hp'' hEq
    have hωflip : ω = D.flipEnds (D.orb hB ω0 i) := by
      rw [← hflipω]
      exact (D.flipEnds_involutive ω).symm
    have hmem : D.flipEnds (D.orb hB ω0 i) ∈ O := by
      simpa only [orb] using hflip_mem i.val
    obtain ⟨k, hk⟩ := hmem
    have hk' : f^[k] ω0 = D.flipEnds (D.orb hB ω0 i) := hk
    exact ⟨k, by change f^[k] ω0 = ω; rw [hk', hωflip]⟩

lemma orbitPoint_injective (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) :
    Function.Injective (D.orbitPoint hB ω0) := by
  intro i j hij
  by_contra hne
  exact D.not_single_orbit hB hBempty ω0
    (D.single_orbit_of_orbitPoint_eq hbd hB hBempty ω0 hne hij)

lemma orbitArc_eq_iff (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    (i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)) :
    D.orbitArc hB ω0 i = D.orbitArc hB ω0 j ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    have hn : 0 < Function.minimalPeriod (D.nextEnd hB) ω0 := D.minimalPeriod_pos hB ω0
    have hne : D.orb hB ω0 j ≠ D.orb hB ω0 i :=
      fun he => hij (D.orb_injective hB ω0 he.symm)
    have harc : D.arcOf (D.orb hB ω0 j).val = D.arcOf (D.orb hB ω0 i).val := by
      simpa only [orbitArc] using h.symm
    have hother : D.orb hB ω0 j = D.otherEnd hB (D.orb hB ω0 i) := by
      apply Subtype.ext
      exact D.eq_otherEnd_of_mem hB (D.orb hB ω0 i) (D.orb hB ω0 j).property harc
        (fun h => hne (Subtype.ext h))
    have hpt : endPoint (D.otherEnd hB (D.orb hB ω0 i)).val =
        endPoint (D.orb hB ω0 (succIdx hn i)).val := by
      rw [← D.nextEnd_flipEnds hB (D.orb hB ω0 i), ← D.orb_succ hB ω0 i]
      exact D.endPoint_flipEnds _
    have hp : D.orbitPoint hB ω0 j = D.orbitPoint hB ω0 (succIdx hn i) := by
      change endPoint (D.orb hB ω0 j).val = endPoint (D.orb hB ω0 (succIdx hn i)).val
      rw [hother]
      exact hpt
    have hj : j = succIdx hn i := D.orbitPoint_injective hbd hB hBempty ω0 hp
    have h1 : D.orb hB ω0 (succIdx hn i) = D.otherEnd hB (D.orb hB ω0 i) := by
      rw [← hj]
      exact hother
    have h2 : D.otherEnd hB (D.orb hB ω0 i) =
        D.flipEnds (D.nextEnd hB (D.orb hB ω0 i)) :=
      (D.nextEnd_flipEnds hB (D.orb hB ω0 i)).symm
    have h3 : D.nextEnd hB (D.orb hB ω0 i) = D.orb hB ω0 (succIdx hn i) :=
      (D.orb_succ hB ω0 i).symm
    have hfix : D.orb hB ω0 (succIdx hn i) =
        D.flipEnds (D.orb hB ω0 (succIdx hn i)) := by
      calc D.orb hB ω0 (succIdx hn i)
          = D.otherEnd hB (D.orb hB ω0 i) := h1
        _ = D.flipEnds (D.nextEnd hB (D.orb hB ω0 i)) := h2
        _ = D.flipEnds (D.orb hB ω0 (succIdx hn i)) := by rw [h3]
    exact D.flipEnds_ne hBempty _ hfix.symm
  · intro h; rw [h]

lemma orbitArc_disjoint (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset)
    {i j : Fin (Function.minimalPeriod (D.nextEnd hB) ω0)} (hij : i ≠ j) :
    Disjoint (D.orbitArc hB ω0 i) (D.orbitArc hB ω0 j) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  have h1 : D.arcOf (D.orb hB ω0 i).val = connectedComponentIn D.Pᶜ y := by
    rw [CutData.arcOf]
    exact connectedComponentIn_eq (by simpa [CutData.arcOf, orbitArc] using hyi)
  have h2 : D.arcOf (D.orb hB ω0 j).val = connectedComponentIn D.Pᶜ y := by
    rw [CutData.arcOf]
    exact connectedComponentIn_eq (by simpa [CutData.arcOf, orbitArc] using hyj)
  have harc : D.orbitArc hB ω0 i = D.orbitArc hB ω0 j := by
    simpa only [orbitArc] using h1.trans h2.symm
  exact hij ((D.orbitArc_eq_iff hbd hB hBempty ω0 i j).1 harc)

end CutData

end

end TauCeti

end
