/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Bicollar
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.Retraction.InwardFlow

/-!
# Global collar of the filled-hull frontier inside the filled hull

Let `L = relCompactFilledHull M {x | g x ≤ 0}` for a regular value `g` of a smooth function on a
boundaryless manifold. A global bicollar of the compact regular level restricts to a bicollar of
the frontier of `L`; one-sidedness of `interior L` near its frontier shows that the negative half
of the bicollar is disjoint from `L`, so the nonnegative half gives a collar of `frontier L` inside
`L`.

## Main results

* `TauCeti.isCollared_frontierToL_of_collarData`: half-bicollar data yields `IsCollared`.
* `TauCeti.isCollared_frontierToL_relCompactFilledHull`: the frontier inclusion of a regular filled
  hull is collared.
-/
open Set Topology
open scoped ContDiff Manifold

set_option linter.style.numericProjections false

public section

noncomputable section

namespace TauCeti

/-! ## 1. Half-bicollar data for a filled hull -/

/-- A bicollar of `frontier L` inside the ambient manifold whose zero slice is the frontier
inclusion and whose nonnegative half is exactly `L`. -/
structure FilledHullCollarData (M : Type*) [TopologicalSpace M] (L : Set M) where
  /-- The ambient bicollar map. -/
  b : ↥(frontier L) × ℝ → M
  /-- It is a bicollar of the inclusion of the frontier. -/
  isBicollar : IsBicollar (Subtype.val : ↥(frontier L) → M) b
  /-- The nonnegative half of the bicollar is exactly the filled hull. -/
  preimage_L : b ⁻¹' L = {p : ↥(frontier L) × ℝ | 0 ≤ p.2}

/-- The frontier inclusion into a closed set `L`; copied from `CollarInwardFlowDraft.frontierToL`
so this file is self-contained. -/
@[expose]
def frontierToL' {X : Type*} [TopologicalSpace X] {L : Set X} (hL : IsClosed L) :
    ↥(frontier L) → ↥L :=
  fun x => ⟨x.val, by simpa [hL.closure_eq] using frontier_subset_closure x.property⟩

/-! ## 2. From half-bicollar data to `IsCollared` -/

/-- A neighbourhood basis fact: an open subset of `α × [0,1)` is the trace on `α × [0,1)` of an
open subset of `α × ℝ`. -/
private lemma exists_open_prod_Ico {α : Type*} [TopologicalSpace α]
    {U : Set (α × Ico (0 : ℝ) 1)} (hU : IsOpen U) :
    ∃ O : Set (α × ℝ), IsOpen O ∧
      O ∩ (univ ×ˢ Ico (0 : ℝ) 1) =
        (fun p : α × Ico (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) '' U := by
  let j : α × Ico (0 : ℝ) 1 → α × ℝ := Prod.map id (Subtype.val : Ico (0 : ℝ) 1 → ℝ)
  have hj : IsEmbedding j := by
    change IsEmbedding (Prod.map (id : α → α) ((↑) : Ico (0 : ℝ) 1 → ℝ))
    exact IsEmbedding.id.prodMap
      (IsEmbedding.subtypeVal : IsEmbedding ((↑) : Ico (0 : ℝ) 1 → ℝ))
  obtain ⟨O, hOopen, hOpre⟩ := hj.isInducing.isOpen_iff.mp hU
  refine ⟨O, hOopen, ?_⟩
  ext y
  constructor
  · rintro ⟨hyO, hyIco⟩
    rcases y with ⟨a, b⟩
    have hbIco : b ∈ Ico (0 : ℝ) 1 := hyIco.2
    refine ⟨⟨a, ⟨b, hbIco⟩⟩, ?_, rfl⟩
    rw [← hOpre]
    exact hyO
  · rintro ⟨p, hpU, rfl⟩
    have hpO : j p ∈ O := by
      change p ∈ j ⁻¹' O
      rw [hOpre]
      exact hpU
    exact ⟨hpO, ⟨trivial, p.2.property⟩⟩

/-- **Half-bicollar ⇒ collar of the frontier inside `L`.** Given `b : frontier L × ℝ → M` with
`b ⁻¹' L = frontier L × [0,∞)`, the restriction `c (x, t) = b (x, t)` for `t ∈ [0,1)` is an
open embedding into `↥L` with zero slice `frontierToL`. -/
theorem isCollared_frontierToL_of_collarData {M : Type*} [TopologicalSpace M] {L : Set M}
    (hLclosed : IsClosed L) (h : FilledHullCollarData M L) :
    IsCollared (frontierToL' hLclosed) := by
  let c : ↥(frontier L) × Ico (0 : ℝ) 1 → ↥L := fun p =>
    ⟨h.b (p.1, (p.2 : ℝ)), by
      have hmem : (p.1, (p.2 : ℝ)) ∈ h.b ⁻¹' L := by
        rw [h.preimage_L]
        exact p.2.property.1
      exact hmem⟩
  have hc : IsCollar (frontierToL' hLclosed) c := by
    refine ⟨?_, ?_⟩
    · rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
      have hbcont : Continuous h.b := h.isBicollar.isOpenEmbedding.continuous
      have hcont : Continuous c := by
        have hprod : Continuous (fun p : ↥(frontier L) × Ico (0 : ℝ) 1 =>
            h.b (p.1, (p.2 : ℝ))) :=
          hbcont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
        exact hprod.subtype_mk _
      have hinj : Function.Injective c := by
        intro p q hpq
        have hval : h.b (p.1, (p.2 : ℝ)) = h.b (q.1, (q.2 : ℝ)) := congrArg Subtype.val hpq
        have hpair : (p.1, (p.2 : ℝ)) = (q.1, (q.2 : ℝ)) :=
          h.isBicollar.isOpenEmbedding.injective hval
        have h1 : p.1 = q.1 := congrArg (fun r : ↥(frontier L) × ℝ => r.1) hpair
        have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg (fun r : ↥(frontier L) × ℝ => r.2) hpair
        exact Prod.ext h1 (Subtype.ext h2)
      have hopenMap : IsOpenMap c := by
        intro U hU
        obtain ⟨O, hOopen, hOeq⟩ := exists_open_prod_Ico hU
        let O' : Set (↥(frontier L) × ℝ) := O ∩ (univ ×ˢ Iio (1 : ℝ))
        have hO'open : IsOpen O' := hOopen.inter (isOpen_univ.prod isOpen_Iio)
        have hImgOpen : IsOpen (h.b '' O') :=
          h.isBicollar.isOpenEmbedding.isOpenMap O' hO'open
        have hEq : Subtype.val '' (c '' U) = (h.b '' O') ∩ L := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨p, hpU, rfl⟩ := hz
            have hjmem : (p.1, (p.2 : ℝ)) ∈ O := by
              have hmem : (p.1, (p.2 : ℝ)) ∈
                  (fun p : ↥(frontier L) × Ico (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) '' U :=
                ⟨p, hpU, rfl⟩
              rw [← hOeq] at hmem
              exact hmem.1
            have hmemO' : (p.1, (p.2 : ℝ)) ∈ O' :=
              ⟨hjmem, trivial, p.2.property.2⟩
            refine ⟨⟨(p.1, (p.2 : ℝ)), hmemO', rfl⟩, ?_⟩
            exact (c p).property
          · rintro ⟨⟨q, hqO', rfl⟩, hbL⟩
            have hqIio : q.2 < 1 := hqO'.2.2
            have hq_nonneg : 0 ≤ q.2 := by
              have hqL : q ∈ h.b ⁻¹' L := hbL
              rwa [h.preimage_L] at hqL
            have hqIco : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq_nonneg, hqIio⟩
            have hqmem : q ∈
                (fun p : ↥(frontier L) × Ico (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) '' U := by
              rw [← hOeq]
              exact ⟨hqO'.1, trivial, hqIco⟩
            obtain ⟨p, hpU, hpj⟩ := hqmem
            refine ⟨c p, ⟨p, hpU, rfl⟩, ?_⟩
            change h.b ((fun p : ↥(frontier L) × Ico (0 : ℝ) 1 => (p.1, (p.2 : ℝ))) p) = h.b q
            rw [hpj]
        have hOpenL : IsOpen (c '' U) := by
          refine isOpen_induced_iff.mpr ⟨h.b '' O', hImgOpen, ?_⟩
          ext y
          constructor
          · intro hy
            rw [Set.mem_preimage] at hy
            have hy' : (y : M) ∈ Subtype.val '' (c '' U) := by
              rw [hEq]
              exact ⟨hy, y.property⟩
            obtain ⟨z, hz, hzy⟩ := hy'
            have : z = y := Subtype.ext hzy
            rwa [← this]
          · intro hy
            have hy' : (y : M) ∈ Subtype.val '' (c '' U) := ⟨y, hy, rfl⟩
            rw [hEq] at hy'
            rw [Set.mem_preimage]
            exact hy'.1
        exact hOpenL
      exact ⟨hcont, hinj, hopenMap⟩
    · intro x
      apply Subtype.ext
      change h.b (x, (0 : ℝ)) = x
      exact h.isBicollar.apply_zero x
  exact (isCollared_iff).mpr ⟨c, hc⟩

/-! ## 3. Producing half-bicollar data from A2 bicollars -/

/-- The frontier of a regular filled hull lies in the regular level `{g = 0}`. -/
private theorem frontier_relCompactFilledHull_subset_level
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M] [T2Space M]
    [LocallyConnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0) :
    frontier (relCompactFilledHull M {x | g x ≤ 0}) ⊆ {x | g x = 0} := by
  intro x hx
  rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component (g := g) hg hreg] at hx
  obtain ⟨z, _hz, hxz⟩ := mem_iUnion₂.mp hx
  exact frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
    hg.continuous hreg z hxz

/-- **A2 regular-level bicollar + one-sidedness ⇒ half-bicollar data for the filled hull.** Let
`g` be `C¹`, `0` a regular value with compact level `{g = 0}`, `L = relCompactFilledHull M {g ≤ 0}`,
and assume one-sidedness of `interior L` near `frontier L`:
`∀ q ∈ frontier L, ∃ O, IsOpen O ∧ q ∈ O ∧ interior L ∩ O ⊆ {g < 0}`.
Then `FilledHullCollarData M L` exists.

Ingredients (all present in a2/HEAD except the one-sidedness helper, which is proved in
`drafts/localbarrier/LocalBarrierDraft.lean` as
`exists_open_interior_relCompactFilledHull_subset_neg`; merge it):
1. `exists_isBicollar_coe_regularLevel` gives a global bicollar
   `b₀ : {g = 0} × ℝ → M` with `b₀ '' (univ ×ˢ Ioi 0) ⊆ {g < 0}` and
   `b₀ '' (univ ×ˢ Iio 0) ⊆ {g > 0}`.
2. `isOpen_frontier_relCompactFilledHull` says `frontier L` is open in `{g = 0}`; restrict `b₀`
   via `IsBicollar.restrict` and transport along the identity homeomorphism
   `↥(frontier L) ≃ₜ ↥{z : {g = 0} | (z : M) ∈ frontier L}` using `IsBicollar.comp_homeomorph`.
3. Positive side: `{g < 0} = interior {g ≤ 0} ⊆ interior L ⊆ L`.
4. Negative side: `b (x, t)` with `t < 0` has `g > 0`; show `b (x,t) ∉ L` by the connectedness
   argument in `filled-hull-collar-feasibility.md` §2 (uses one-sidedness at `x = b (x, 0)`).
   This is the sole remaining analytic/topological step encoded as `sorry` below.
-/
theorem exists_filledHullCollarData_of_regularLevel
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M] [T2Space M]
    [LocallyConnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hlevel : IsCompact {x : M | g x = 0})
    (hOneSide : ∀ q ∈ frontier (relCompactFilledHull M {x | g x ≤ 0}),
      ∃ O : Set M, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull M {x | g x ≤ 0}) ∩ O ⊆ {x | g x < 0}) :
    Nonempty (FilledHullCollarData M (relCompactFilledHull M {x | g x ≤ 0})) := by
  classical
  let L : Set M := relCompactFilledHull M {x | g x ≤ 0}
  have hLclosed : IsClosed L :=
    isClosed_relCompactFilledHull (isClosed_le hg.continuous continuous_const)
  -- Step 1: global bicollar of the compact regular level.
  obtain ⟨b₀, hb₀, hb₀_pos, hb₀_neg⟩ :=
    exists_isBicollar_coe_regularLevel (m := 1) (f := g) (a := 0) (by norm_num) hreg hg hlevel
  -- Step 2: restrict to `frontier L` (an open subset of the level) and transport along the
  -- identity homeomorphism.
  let U : Set {x : M // g x = 0} := {z | (z : M) ∈ frontier L}
  have hopen : IsOpen U := isOpen_frontier_relCompactFilledHull hg hreg
  let bU : U × ℝ → M := b₀ ∘ Prod.map ((↑) : U → {x : M // g x = 0}) id
  have hbU : IsBicollar (((Subtype.val : {x : M // g x = 0} → M) ∘
      ((↑) : U → {x : M // g x = 0}))) bU :=
    hb₀.restrict hopen
  let eF : ↥(frontier L) ≃ₜ U :=
    { toFun := fun x =>
        ⟨⟨x.1, frontier_relCompactFilledHull_subset_level hg hreg x.2⟩, x.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun z => by apply Subtype.ext; apply Subtype.ext; rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtypeVal
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtypeVal.comp continuous_subtypeVal }
  let b : ↥(frontier L) × ℝ → M :=
    fun p => b₀ (((eF p.1 : U) : {x : M // g x = 0}), p.2)
  have hb : IsBicollar (Subtype.val : ↥(frontier L) → M) b := by
    have h := hbU.comp_homeomorph eF
    simpa [b, bU, eF, U, Prod.map, Function.comp_def] using h
  have hb_pos : ∀ (x : ↥(frontier L)) (t : ℝ), 0 < t → g (b (x, t)) < 0 := by
    intro x t ht
    have h := hb₀_pos
      (show (((eF x : U) : {x : M // g x = 0}), t) ∈ univ ×ˢ Ioi (0 : ℝ) from
        ⟨mem_univ _, ht⟩)
    simpa [b, eF] using h
  have hb_neg : ∀ (x : ↥(frontier L)) (t : ℝ), t < 0 → 0 < g (b (x, t)) := by
    intro x t ht
    have h := hb₀_neg
      (show (((eF x : U) : {x : M // g x = 0}), t) ∈ univ ×ˢ Iio (0 : ℝ) from
        ⟨mem_univ _, ht⟩)
    simpa [b, eF] using h
  -- Step 3/4: `b ⁻¹' L = frontier L × [0,∞)`.
  have hpre : b ⁻¹' L = {p : ↥(frontier L) × ℝ | 0 ≤ p.2} := by
    ext p
    rcases p with ⟨x, t⟩
    constructor
    · intro htL
      by_contra hnot
      have htneg : t < 0 := lt_of_not_ge hnot
      -- Local one-sidedness at `x`.
      obtain ⟨O, hOopen, hxO, hOnegO⟩ := hOneSide x.1 x.property
      let line : ℝ → M := fun s => b (x, s)
      have hline_cont : Continuous line := by
        have hbcont : Continuous b := hb.isOpenEmbedding.continuous
        exact hbcont.comp (continuous_const.prodMk continuous_id)
      have hline0 : line 0 = x.1 := by
        simpa [line] using hb.apply_zero x
      have hO_nhds : line ⁻¹' O ∈ 𝓝 (0 : ℝ) := by
        apply (hline_cont.continuousAt).preimage_mem_nhds
        rw [hline0]
        exact hOopen.mem_nhds hxO
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hO_nhds
      let S : Set ℝ := {s | s < 0 ∧ line s ∈ L}
      have hSopen : IsOpen S := by
        have hS_eq : S = {s | s < 0} ∩ (line ⁻¹' interior L) := by
          ext s
          constructor
          · rintro ⟨hsneg, hsL⟩
            refine ⟨hsneg, ?_⟩
            have hgpos : 0 < g (line s) := hb_neg x s hsneg
            have hnotfront : line s ∉ frontier L := by
              intro hfr
              have hfrg : g (line s) = 0 :=
                frontier_relCompactFilledHull_subset_level hg hreg hfr
              linarith
            by_contra hsnotint
            exact hnotfront (by rw [hLclosed.frontier_eq]; exact ⟨hsL, hsnotint⟩)
          · rintro ⟨hsneg, hsint⟩
            exact ⟨hsneg, interior_subset hsint⟩
        rw [hS_eq]
        exact isOpen_Iio.inter (isOpen_interior.preimage hline_cont)
      have hSclosed : IsClosed S := by
        have hzero_notcl : (0 : ℝ) ∉ closure S := by
          intro h0cl
          obtain ⟨s, hsball, hsS⟩ := mem_closure_iff.mp h0cl (Metric.ball (0 : ℝ) ε)
            Metric.isOpen_ball (Metric.mem_ball_self hεpos)
          have hsO : line s ∈ O := hεsub hsball
          have hgpos : 0 < g (line s) := hb_neg x s hsS.1
          have hnotfront : line s ∉ frontier L := by
            intro hfr
            have hfrg : g (line s) = 0 :=
              frontier_relCompactFilledHull_subset_level hg hreg hfr
            linarith
          have hsint : line s ∈ interior L := by
            by_contra hsnotint
            exact hnotfront (by rw [hLclosed.frontier_eq]; exact ⟨hsS.2, hsnotint⟩)
          have hnegO : g (line s) < 0 := hOnegO ⟨hsint, hsO⟩
          linarith
        rw [← closure_subset_iff_isClosed]
        intro s hscl
        have hs_nonpos : s ≤ 0 := by
          have hsub : closure S ⊆ closure (Iio (0 : ℝ)) := closure_mono (fun u hu => hu.1)
          have hmem := hsub hscl
          rwa [closure_Iio] at hmem
        have hsne : s ≠ 0 := fun h => hzero_notcl (h ▸ hscl)
        have hsneg : s < 0 := lt_of_le_of_ne hs_nonpos hsne
        have hsL : line s ∈ L := by
          have hsub : closure S ⊆ closure (line ⁻¹' L) := closure_mono (fun u hu => hu.2)
          have hcl : IsClosed (line ⁻¹' L) := hLclosed.preimage hline_cont
          have hmem := hsub hscl
          rwa [hcl.closure_eq] at hmem
        exact ⟨hsneg, hsL⟩
      have hSclopen : IsClopen S := ⟨hSclosed, hSopen⟩
      have hSnonempty : (Iio (0 : ℝ) ∩ S).Nonempty := ⟨t, htneg, htneg, htL⟩
      have hIio_sub : Iio (0 : ℝ) ⊆ S :=
        isPreconnected_Iio.subset_isClopen hSclopen hSnonempty
      have hsIio : (-ε / 2) ∈ Iio (0 : ℝ) := by
        change -ε / 2 < 0
        linarith
      have hsS : (-ε / 2) ∈ S := hIio_sub hsIio
      have hsball : (-ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [show -ε / 2 - 0 = -ε / 2 by ring, abs_of_neg (by linarith)]
        linarith
      have hsO : line (-ε / 2) ∈ O := hεsub hsball
      have hsL : line (-ε / 2) ∈ L := hsS.2
      have hgpos : 0 < g (line (-ε / 2)) := hb_neg x (-ε / 2) hsS.1
      have hnotfront : line (-ε / 2) ∉ frontier L := by
        intro hfr
        have hfrg : g (line (-ε / 2)) = 0 :=
          frontier_relCompactFilledHull_subset_level hg hreg hfr
        linarith
      have hsint : line (-ε / 2) ∈ interior L := by
        by_contra hsnotint
        exact hnotfront (by rw [hLclosed.frontier_eq]; exact ⟨hsL, hsnotint⟩)
      have hnegO : g (line (-ε / 2)) < 0 := hOnegO ⟨hsint, hsO⟩
      linarith
    · intro ht
      change 0 ≤ t at ht
      rcases lt_or_eq_of_le ht with hpos | hzero
      · have hgneg : g (b (x, t)) < 0 := hb_pos x t hpos
        have hmemK : b (x, t) ∈ interior {y : M | g y ≤ 0} := by
          rw [hreg.interior_setOfPred_le hg.continuous]
          exact hgneg
        change b (x, t) ∈ L
        exact interior_subset (interior_mono (subset_relCompactFilledHull _) hmemK)
      · have hx : b (x, t) = x.1 := by
          rw [← hzero]
          exact hb.apply_zero x
        change b (x, t) ∈ L
        rw [hx]
        exact by simpa [hLclosed.closure_eq] using frontier_subset_closure x.2
  exact ⟨⟨b, hb, hpre⟩⟩

/-! ## 4. Main result -/

/-- **Global collar of the filled-hull frontier**, combining §3 and §2. -/
theorem isCollared_frontierToL_relCompactFilledHull
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M] [T2Space M]
    [LocallyConnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hlevel : IsCompact {x : M | g x = 0})
    (hOneSide : ∀ q ∈ frontier (relCompactFilledHull M {x | g x ≤ 0}),
      ∃ O : Set M, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull M {x | g x ≤ 0}) ∩ O ⊆ {x | g x < 0}) :
    IsCollared (frontierToL'
      (L := relCompactFilledHull M {x | g x ≤ 0})
      (isClosed_relCompactFilledHull
        (isClosed_le hg.continuous (continuous_const : Continuous fun _ : M => (0 : ℝ))))) := by
  have hLclosed : IsClosed (relCompactFilledHull M {x | g x ≤ 0}) :=
    isClosed_relCompactFilledHull (isClosed_le hg.continuous continuous_const)
  obtain ⟨h⟩ := exists_filledHullCollarData_of_regularLevel hg hreg hlevel hOneSide
  exact isCollared_frontierToL_of_collarData hLclosed h

end TauCeti

end

end
