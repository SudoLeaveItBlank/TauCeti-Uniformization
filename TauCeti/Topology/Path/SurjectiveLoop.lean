/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Path

/-!
# Surjective loops from finite path covers

A compact preconnected space covered by finitely many paths is the image of a single path, and
hence of a single loop: this is the topological input needed to parametrize the boundary of a
noncompact surface by a loop (`TauCeti.BoundaryParametrization`) before cutting it open along a
proper ray. The file proves this for an arbitrary finite path cover, records the local path-cover
property `TauCeti.LocallyPathCovered`, and instantiates it for compact connected spaces modelled
on `Fin 1 → ℝ`, the model of a one-dimensional regular level (`TauCeti.regularLevelChartedSpace`)
and of the boundary of a regular sublevel of a surface.

The proof of the finite-cover step is an induction on the number of paths: if the ranges of two
paths meet, they can be merged into one path covering their union; if no two ranges meet, a range
is a nonempty proper clopen set of the preconnected space.

## Main results

* `Path.exists_range_eq_univ`: for any two points of the unit interval there is a path between
  them whose range is the whole interval.
* `Path.exists_range_eq_union_of_inter_nonempty`: two paths whose ranges meet are combined into
  one path covering the union of their ranges.
* `TauCeti.exists_surjective_of_finite_path_cover`: a compact preconnected space covered by
  finitely many paths is the image of a single path.
* `TauCeti.exists_surjective_loop_of_finite_path_cover`: the same statement with a loop.
* `TauCeti.LocallyPathCovered`: a space where every point has an open neighbourhood contained in
  the range of a path.
* `TauCeti.exists_surjective_loop_of_compact_connected`: a compact preconnected locally
  path-covered space admits a surjective loop.
* `TauCeti.locallyPathCovered_of_isOpen`: an open subset of a space modelled on `Fin 1 → ℝ` is
  locally path-covered.
-/

public section

open Set Topology
open scoped unitInterval

namespace Path

/-- The straight-line path in the unit interval from `s` to `t`. -/
def iccLine (s t : I) : Path s t where
  toFun u := ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ), by
    constructor <;> nlinarith [u.property.1, u.property.2, s.property.1, s.property.2,
      t.property.1, t.property.2]⟩
  continuous_toFun := by
    have hcont : Continuous fun u : I =>
        (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) := by fun_prop
    exact hcont.subtype_mk fun u => by
      constructor <;> nlinarith [u.property.1, u.property.2, s.property.1, s.property.2,
        t.property.1, t.property.2]
  source' := by
    apply Subtype.ext
    simp
  target' := by
    apply Subtype.ext
    simp

/-- **A path between any two points of the unit interval covers the whole interval.** -/
theorem exists_range_eq_univ (s t : I) : ∃ γ : Path s t, range γ = univ := by
  refine ⟨(iccLine s 0).trans (Path.id.trans (iccLine 1 t)), ?_⟩
  have hid : range (Path.id : Path (0 : I) 1) = univ := by
    rw [show ⇑(Path.id : Path (0 : I) 1) = id from rfl, Set.range_id]
  rw [trans_range, trans_range, hid]
  simp

/-- Precomposition of a path with a continuous map of the unit interval, with the endpoints
carried along. -/
def precompI {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) (φ : C(I, I)) :
    Path (γ (φ 0)) (γ (φ 1)) where
  toFun t := γ (φ t)
  continuous_toFun := γ.continuous.comp φ.continuous
  source' := rfl
  target' := rfl

/-- The range of a path precomposed with `φ` is the image of `range φ`. -/
theorem precompI_range {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) (φ : C(I, I)) :
    range (γ.precompI φ) = γ '' range φ := by
  have h : (γ.precompI φ : I → X) = γ ∘ (φ : I → I) := rfl
  rw [h, Set.range_comp]

/-- A path from the start point of `p` to the image under `p` of `s`, covering `range p`. -/
theorem exists_range_eq_of_range_left {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s : I) : ∃ p' : Path x (p s), range p' = range p := by
  obtain ⟨φ, hφ⟩ := exists_range_eq_univ (0 : I) s
  refine ⟨(p.precompI φ.toContinuousMap).cast ?_ ?_, ?_⟩
  · exact p.source.symm.trans (congrArg p φ.source).symm
  · exact congrArg p φ.target.symm
  · rw [cast_coe, precompI_range]
    have hφ' : range (φ.toContinuousMap : C(I, I)) = univ := hφ
    rw [hφ', image_univ]

/-- A path from the image under `q` of `t` to the end point of `q`, covering `range q`. -/
theorem exists_range_eq_of_range_right {X : Type*} [TopologicalSpace X] {x y : X}
    (q : Path x y) (t : I) : ∃ q' : Path (q t) y, range q' = range q := by
  obtain ⟨φ, hφ⟩ := exists_range_eq_univ t (1 : I)
  refine ⟨(q.precompI φ.toContinuousMap).cast ?_ ?_, ?_⟩
  · exact (congrArg q φ.source).symm
  · exact q.target.symm.trans (congrArg q φ.target).symm
  · rw [cast_coe, precompI_range]
    have hφ' : range (φ.toContinuousMap : C(I, I)) = univ := hφ
    rw [hφ', image_univ]

/-- **Two paths whose ranges meet combine into one path covering their union.** -/
theorem exists_range_eq_union_of_inter_nonempty {X : Type*} [TopologicalSpace X] {x y x' y' : X}
    (p : Path x y) (q : Path x' y') (h : (range p ∩ range q).Nonempty) :
    ∃ m : Path x y', range m = range p ∪ range q := by
  obtain ⟨z, hzp, hzq⟩ := h
  obtain ⟨s, hs⟩ := hzp
  obtain ⟨t, ht⟩ := hzq
  have hst : p s = q t := hs.trans ht.symm
  obtain ⟨p', hp'⟩ := p.exists_range_eq_of_range_left s
  obtain ⟨q', hq'⟩ := q.exists_range_eq_of_range_right t
  refine ⟨p'.trans (q'.cast hst rfl), ?_⟩
  rw [trans_range, hp', cast_coe, hq']

end Path

namespace TauCeti

section FiniteCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Merging a finite path cover.** If a nonempty preconnected space is covered by the ranges of
finitely many paths, then it is the range of a single path. -/
theorem exists_surjective_of_finite_path_cover_fin (n : ℕ) :
    ∀ [Nonempty X] (a : Fin n → C(I, X)), IsPreconnected (univ : Set X) →
      (∀ x : X, ∃ i, x ∈ range (a i)) → ∃ f : C(I, X), Function.Surjective f := by
  induction n with
  | zero =>
      intro _ a _ hcover
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨i, _⟩ := hcover x
      exact i.elim0
  | succ n ih =>
      intro _ a hpre hcover
      by_cases hone : ∃ i, range (a i) = univ
      · obtain ⟨i, hi⟩ := hone
        refine ⟨a i, fun x => ?_⟩
        have hx : x ∈ range (a i) := hi ▸ mem_univ x
        exact hx
      · -- Two ranges must meet: otherwise the first range is a nonempty proper clopen set.
        obtain ⟨j, hj0, hjinter⟩ :
            ∃ j, j ≠ 0 ∧ (range (a 0) ∩ range (a j)).Nonempty := by
          by_contra hno
          have h0 : range (a 0) ≠ univ := fun h => hone ⟨0, h⟩
          have hAclosed : IsClosed (range (a 0)) :=
            (isCompact_range (a 0).continuous).isClosed
          have hcover_compl : (range (a 0))ᶜ = ⋃ j ∈ Finset.univ.erase 0, range (a j) := by
            ext x
            constructor
            · intro hx
              obtain ⟨i, hi⟩ := hcover x
              have hi0 : i ≠ 0 := fun h => hx (h ▸ hi)
              exact mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, hi⟩
            · intro hx
              obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hx
              have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
              intro hx0
              exact hno ⟨i, hi0, x, hx0, hix⟩
          have hAcomp_closed : IsClosed (range (a 0))ᶜ := by
            rw [hcover_compl]
            exact isClosed_biUnion_finset fun i _ =>
              (isCompact_range (a i).continuous).isClosed
          have hAopen : IsOpen (range (a 0)) := by
            simpa using hAcomp_closed.isOpen_compl
          have hAcomp_open : IsOpen (range (a 0))ᶜ := hAclosed.isOpen_compl
          have hcover_univ : (univ : Set X) ⊆ range (a 0) ∪ (range (a 0))ᶜ := by
            intro x _
            by_cases hx : x ∈ range (a 0)
            · exact Or.inl hx
            · exact Or.inr hx
          have hsub : (univ : Set X) ⊆ range (a 0) :=
            hpre.subset_left_of_subset_union hAopen hAcomp_open disjoint_compl_right
              hcover_univ ⟨a 0 0, mem_univ _, mem_range_self 0⟩
          exact h0 (eq_univ_of_univ_subset hsub)
        -- Merge the paths `a 0` and `a j`.
        let P : Path (a 0 0) (a 0 1) := ⟨a 0, rfl, rfl⟩
        let Q : Path (a j 0) (a j 1) := ⟨a j, rfl, rfl⟩
        have hPQ : (range P ∩ range Q).Nonempty := by
          obtain ⟨z, hzP, hzQ⟩ := hjinter
          exact ⟨z, hzP, hzQ⟩
        obtain ⟨m, hm⟩ := P.exists_range_eq_union_of_inter_nonempty Q hPQ
        have hm_range : range (m.toContinuousMap) = range (a 0) ∪ range (a j) := by
          simpa [P, Q] using hm
        let b : Fin n → C(I, X) := fun k =>
          if k.succ = j then m.toContinuousMap else a k.succ
        have hcover_b : ∀ x : X, ∃ k : Fin n, x ∈ range (b k) := by
          intro x
          obtain ⟨i, hi⟩ := hcover x
          by_cases hi0 : i = 0
          · have hxm : x ∈ range (m.toContinuousMap) := by
              rw [hm_range]
              exact Or.inl (by rw [hi0] at hi; exact hi)
            obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := (0 : Fin (n + 1)))
              (by simpa using hj0)
            simp only [Fin.zero_succAbove] at hk
            refine ⟨k, ?_⟩
            have hb : b k = m.toContinuousMap := by simp [b, hk]
            rwa [hb]
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := i) (y := (0 : Fin (n + 1)))
              (by simpa using hi0)
            simp only [Fin.zero_succAbove] at hk
            refine ⟨k, ?_⟩
            by_cases hkj : k.succ = j
            · have hxm : x ∈ range (m.toContinuousMap) := by
                rw [hm_range]
                have hij : i = j := hk.symm.trans hkj
                exact Or.inr (by rw [hij] at hi; exact hi)
              have hb : b k = m.toContinuousMap := by simp [b, hkj]
              rwa [hb]
            · have hb : b k = a k.succ := by simp [b, hkj]
              rw [hb, hk]
              exact hi
        exact ih b hpre hcover_b

/-- **Merging a finite path cover.** If a nonempty preconnected space is covered by the ranges of
finitely many paths, then it is the range of a single path. -/
theorem exists_surjective_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i))
    (hpre : IsPreconnected (univ : Set X)) :
    ∃ f : C(I, X), Function.Surjective f := by
  have : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let b : Fin (Fintype.card ι) → C(I, X) := fun k => a (e.symm k)
  have hcover_b : ∀ x : X, ∃ k, x ∈ range (b k) := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨e i, by simpa [b] using hi⟩
  exact exists_surjective_of_finite_path_cover_fin (Fintype.card ι) b hpre hcover_b

/-- The midpoint folding map `I → I`, `t ↦ 1 - |2t - 1|`, which is a surjection with both
endpoints sent to `0`. -/
def foldToI : C(I, I) where
  toFun t := ⟨1 - |2 * (t : ℝ) - 1|, by
    constructor
    · have h : |2 * (t : ℝ) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [t.property.1, t.property.2]
      linarith
    · have h : 0 ≤ |2 * (t : ℝ) - 1| := abs_nonneg _
      linarith⟩
  continuous_toFun := by
    have hcont : Continuous fun t : I => 1 - |2 * (t : ℝ) - 1| := by fun_prop
    exact hcont.subtype_mk fun t => by
      constructor
      · have h : |2 * (t : ℝ) - 1| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [t.property.1, t.property.2]
        linarith
      · have h : 0 ≤ |2 * (t : ℝ) - 1| := abs_nonneg _
        linarith

/-- The folding map `foldToI` is surjective. -/
theorem foldToI_surjective : Function.Surjective foldToI := by
  intro t
  refine ⟨⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩, ?_⟩
  apply Subtype.ext
  change 1 - |2 * ((t : ℝ) / 2) - 1| = (t : ℝ)
  rw [mul_div_cancel₀ _ two_ne_zero]
  have ht1 : (t : ℝ) - 1 ≤ 0 := by linarith [t.property.2]
  rw [abs_of_nonpos ht1]
  ring

/-- **A compact preconnected space covered by finitely many paths admits a surjective loop.** -/
theorem exists_surjective_loop_of_finite_path_cover {ι : Type*} [Finite ι]
    [Nonempty X] (a : ι → C(I, X)) (hcover : ∀ x : X, ∃ i, x ∈ range (a i))
    (hpre : IsPreconnected (univ : Set X)) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  obtain ⟨f, hf⟩ := exists_surjective_of_finite_path_cover a hcover hpre
  refine ⟨f.comp foldToI, ?_, ?_⟩
  · intro y
    obtain ⟨t, rfl⟩ := hf y
    obtain ⟨s, rfl⟩ := foldToI_surjective t
    exact ⟨s, rfl⟩
  · change f (foldToI 0) = f (foldToI 1)
    congr 1
    apply Subtype.ext
    norm_num [foldToI]

end FiniteCover

section LocallyPathCovered

variable {X : Type*} [TopologicalSpace X]

/-- A space is locally covered by paths if every point has an open neighbourhood contained in the
range of a path. This is the local hypothesis under which compactness produces a finite path
cover. -/
def LocallyPathCovered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : C(I, X), U ⊆ range f

/-- **Compact preconnected locally path-covered spaces admit a surjective loop.** -/
theorem exists_surjective_loop_of_compact_connected [T2Space X] [CompactSpace X]
    [PreconnectedSpace X] [Nonempty X] (hX : LocallyPathCovered X) :
    ∃ γ : C(I, X), Function.Surjective γ ∧ γ 0 = γ 1 := by
  choose U hUopen hxU f hUf using hX
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let b : S → C(I, X) := fun x => f x.val
  have hcover : ∀ y : X, ∃ x : S, y ∈ range (b x) := by
    intro y
    have hy : y ∈ ⋃ x ∈ S, U x := hS (mem_univ y)
    obtain ⟨x, hxS, hyU⟩ := mem_iUnion₂.mp hy
    exact ⟨⟨x, hxS⟩, hUf x hyU⟩
  exact exists_surjective_loop_of_finite_path_cover b hcover isPreconnected_univ

section FinOne

variable [ChartedSpace (Fin 1 → ℝ) X]

private lemma finOne_norm_eq (f : Fin 1 → ℝ) : ‖f‖ = |f 0| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    fin_cases i
    simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm f 0

private lemma finOne_eq_add_smul (y c : Fin 1 → ℝ) :
    y = c + ((y 0 - c 0) • (fun _ : Fin 1 => (1 : ℝ))) := by
  funext i
  fin_cases i
  simp

/-- **An open subset of a space modelled on `Fin 1 → ℝ` is locally path-covered.** Around a point
of the subset, a chart identifies a small coordinate interval with a path contained in the open
subset. -/
theorem locallyPathCovered_of_isOpen {C : Set X} (hC : IsOpen C) : LocallyPathCovered C := by
  intro x
  let e : OpenPartialHomeomorph X (Fin 1 → ℝ) := chartAt (Fin 1 → ℝ) x.val
  have hxsrc : (x : X) ∈ e.source := mem_chart_source (Fin 1 → ℝ) x.val
  have hxmem : x.val ∈ e.source ∩ C := ⟨hxsrc, x.property⟩
  have hopen : IsOpen (e '' (e.source ∩ C)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hC) inter_subset_left
  have hxopen : e x.val ∈ e '' (e.source ∩ C) := ⟨x.val, hxmem, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (e x.val) hxopen
  set δ := r / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos hr
  have hδr : δ < r := by rw [hδdef]; linarith
  let v : Fin 1 → ℝ := fun _ => 1
  let φ : C(I, Fin 1 → ℝ) :=
    { toFun := fun t => e x.val + ((2 * (t : ℝ) - 1) * δ) • v
      continuous_toFun := by fun_prop }
  have hφ_closed : ∀ t : I, φ t ∈ Metric.closedBall (e x.val) δ := by
    intro t
    rw [Metric.mem_closedBall, dist_eq_norm, finOne_norm_eq]
    have hcoord : (φ t - e x.val) 0 = (2 * (t : ℝ) - 1) * δ := by simp [φ, v]
    rw [hcoord, abs_mul, abs_of_pos hδ]
    have ht : |2 * (t : ℝ) - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [t.property.1, t.property.2]
    nlinarith
  have hclosed : Metric.closedBall (e x.val) δ ⊆ e '' (e.source ∩ C) := fun y hy => by
    apply hball
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hδr
  have hφ_range : Metric.closedBall (e x.val) δ ⊆ φ '' univ := by
    intro y hy
    have hyabs : |y 0 - (e x.val) 0| ≤ δ := by
      have h := hy
      rw [Metric.mem_closedBall, dist_eq_norm, finOne_norm_eq] at h
      simpa using h
    have hneq : δ ≠ 0 := hδ.ne'
    let t : I := ⟨((y 0 - (e x.val) 0) / δ) / 2 + 1 / 2, by
      constructor
      · have h1 := (abs_le.mp hyabs).1
        have h2 : -(1 : ℝ) ≤ (y 0 - (e x.val) 0) / δ := (le_div_iff₀ hδ).mpr (by linarith)
        linarith
      · have h1 := (abs_le.mp hyabs).2
        have h2 : (y 0 - (e x.val) 0) / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by linarith)
        linarith⟩
    refine ⟨t, mem_univ t, ?_⟩
    have hscalar : (2 * (t : ℝ) - 1) * δ = y 0 - (e x.val) 0 := by
      change (2 * (((y 0 - (e x.val) 0) / δ) / 2 + 1 / 2) - 1) * δ = y 0 - (e x.val) 0
      field_simp
      ring
    change e x.val + ((2 * (t : ℝ) - 1) * δ) • v = y
    rw [finOne_eq_add_smul y (e x.val), hscalar]
  have hsymm_mem : ∀ t : I, e.symm (φ t) ∈ C := by
    intro t
    obtain ⟨z, hz, hze⟩ := hclosed (hφ_closed t)
    have hzsrc : z ∈ e.source := hz.1
    have hsymm : e.symm (φ t) = z := by rw [← hze]; exact e.left_inv hzsrc
    rw [hsymm]
    exact hz.2
  let p : C(I, C) :=
    { toFun := fun t => ⟨e.symm (φ t), hsymm_mem t⟩
      continuous_toFun := by
        have hcont : Continuous fun t : I => e.symm (φ t) := by
          refine e.continuousOn_symm.comp_continuous φ.continuous fun t => ?_
          obtain ⟨z, hz, hze⟩ := hclosed (hφ_closed t)
          rw [← hze]
          exact e.map_source hz.1
        exact hcont.subtype_mk hsymm_mem }
  let U : Set C := {y : C | (y : X) ∈ e.source ∧ e y.val ∈ Metric.ball (e x.val) δ}
  have hUopen : IsOpen U := by
    have hpre : U = Subtype.val ⁻¹' (e.source ∩ e ⁻¹' Metric.ball (e x.val) δ) := by
      ext y
      simp only [U, mem_ofPred_eq, mem_preimage, mem_inter_iff]
    rw [hpre]
    exact (e.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtypeVal
  refine ⟨U, hUopen, ⟨hxsrc, Metric.mem_ball_self hδ⟩, p, ?_⟩
  intro y hy
  obtain ⟨hysrc, hyball⟩ := hy
  have hycb : e y.val ∈ Metric.closedBall (e x.val) δ := Metric.ball_subset_closedBall hyball
  obtain ⟨t, -, ht⟩ := hφ_range hycb
  refine ⟨t, ?_⟩
  apply Subtype.ext
  change e.symm (φ t) = y.val
  rw [ht]
  exact e.left_inv hysrc

end FinOne

end LocallyPathCovered

end TauCeti
