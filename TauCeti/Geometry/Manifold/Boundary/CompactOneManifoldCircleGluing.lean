/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleCover
public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleAux

/-!
# Draft: assembly of `CycleDecomposition` from the cyclic orbit cover (GAP ②)

This file assembles a `CycleDecomposition M` from a cut datum `D`, a finite empty boundary set
`hB`, and a base end `ω0`.

The index set, points, arcs, cover, injectivity, disjointness, closure, neighbourhood and `hn2`
fields are proved from `CompactOneManifoldCircleCover`.  Chart orientation is handled here: when
`p i` is the supremum endpoint of the raw chart, the chart is reflected with
`Aux.reflectChart` and the interval and `Tendsto` data are transported by the
`ArcIn.reflect`/`reflect_coord_image`/`tendsto_reflect` helpers copied into this file.
The file has no `sorry`.
-/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.longDeclaration false

public section

open Set Topology Filter
open scoped Manifold unitInterval
open TauCeti.EuclideanHalfSpace

namespace TauCeti

noncomputable section

/-- Rebase an `IsArcIn` to its exact coordinate interval `[sInf, sSup]`. -/
theorem arcInOfIsArcIn {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) : ArcIn e (sInf ((fun z => (e z).val 0) '' K))
      (sSup ((fun z => (e z).val 0) '' K)) K where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  nonempty := h.nonempty
  target := by
    set W := (fun z => (e z).val 0) '' K
    have hne : W.Nonempty := h.nonempty.image _
    have hαs : α ≤ sInf W := le_csInf hne (by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.1)
    have hsβ : sSup W ≤ β := csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.2)
    intro s hs
    exact h.target s ⟨hαs.trans hs.1, hs.2.trans hsβ⟩
  mem := by
    set W := (fun z => (e z).val 0) '' K
    have hbdd : BddBelow W := ⟨α, by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.1⟩
    have hbddA : BddAbove W := ⟨β, by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.2⟩
    intro z hz
    refine ⟨(h.mem z hz).1, ?_⟩
    exact ⟨csInf_le hbdd ⟨z, hz, rfl⟩, le_csSup hbddA ⟨z, hz, rfl⟩⟩

lemma range_coord_eq_image {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {K : Set M} :
    Set.range (fun z : K => (e z).val 0) = (fun z => (e z).val 0) '' K := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

lemma reflectChart_symm : ∀ C : ℝ, (reflectChart C).symm = reflectChart C := by
  intro C
  rfl

lemma reflectChart_apply_normalRay (C s : ℝ) (hs : 0 ≤ s) :
    reflectChart C (normalRay s) = normalRay (C - s) := by
  change normalRay (C - (normalRay s).val 0) = _
  rw [normalRay_coe_apply, max_eq_left hs]

lemma reflectChart_symm_apply_normalRay (C s : ℝ) (hs : 0 ≤ s) :
    (reflectChart C).symm (normalRay s) = normalRay (C - s) := by
  rw [reflectChart_symm, reflectChart_apply_normalRay C s hs]

/-- Rebase an arc from `[α, β]` to its exact coordinate interval `[sInf, sSup]`. -/
theorem ArcIn.ofIsArcIn {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) : ArcIn e (sInf ((fun z => (e z).val 0) '' K))
      (sSup ((fun z => (e z).val 0) '' K)) K where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  nonempty := h.nonempty
  target := by
    set W := (fun z => (e z).val 0) '' K
    have hne : W.Nonempty := h.nonempty.image _
    have hαs : α ≤ sInf W := le_csInf hne (by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.1)
    have hsβ : sSup W ≤ β := csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.2)
    intro s hs
    exact h.target s ⟨hαs.trans hs.1, hs.2.trans hsβ⟩
  mem := by
    set W := (fun z => (e z).val 0) '' K
    have hbdd : BddBelow W := ⟨α, by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.1⟩
    have hbddA : BddAbove W := ⟨β, by rintro _ ⟨z, hz, rfl⟩; exact (h.mem z hz).2.2⟩
    intro z hz
    refine ⟨(h.mem z hz).1, ?_⟩
    exact ⟨csInf_le hbdd ⟨z, hz, rfl⟩, le_csSup hbddA ⟨z, hz, rfl⟩⟩

/-- Reflect a chart arc so that a coordinate tending to the supremum becomes one tending to
the infimum.  The new interval is `(C - β, C - α)` with `C = β + 1`. -/
theorem ArcIn.reflect {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0) (hα : 0 < α) :
    ArcIn (e.trans (reflectChart (β + 1))) ((β + 1) - β) ((β + 1) - α) K where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  nonempty := h.nonempty
  target := by
    set C : ℝ := β + 1
    have hC : β < C := by dsimp [C]; linarith
    intro s hs
    rw [OpenPartialHomeomorph.trans_target]
    constructor
    · change 0 < (normalRay s).val 0 ∧ (normalRay s).val 0 < C
      have hs0 : 0 ≤ s := by linarith [hs.1]
      rw [normalRay_coe_apply, max_eq_left hs0]
      constructor
      · linarith [hs.1]
      · have hs2 : s ≤ C - α := hs.2
        linarith [hα]
    · change (reflectChart C).symm (normalRay s) ∈ e.target
      have hs0 : 0 ≤ s := by linarith [hs.1]
      rw [reflectChart_symm_apply_normalRay C s hs0]
      apply h.target
      constructor <;> linarith [hs.1, hs.2]
  mem := by
    set C : ℝ := β + 1
    intro z hz
    have hz' := h.mem z hz
    have hzp := hpos z hz
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hz'.1, ?_⟩, ?_⟩
    · change 0 < (e z).val 0 ∧ (e z).val 0 < C
      constructor
      · exact hzp
      · have := hz'.2.2
        dsimp [C]
        linarith
    · rw [OpenPartialHomeomorph.trans_apply]
      have hcoord : (reflectChart C (e z)).val 0 = C - (e z).val 0 := by
        apply reflectChart_coord
        exact ⟨hzp, by dsimp [C]; linarith [hz'.2.2]⟩
      rw [hcoord]
      constructor <;> linarith [hz'.2.2, hz'.2.1]

lemma ArcIn.reflect_hpos {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0) {C : ℝ} (hβC : β < C) :
    ∀ z ∈ K, 0 < ((e.trans (reflectChart C)) z).val 0 := by
  intro z hz
  have hz' := h.mem z hz
  have hzp := hpos z hz
  rw [OpenPartialHomeomorph.trans_apply]
  have hc : (reflectChart C (e z)).val 0 = C - (e z).val 0 := by
    apply reflectChart_coord
    exact ⟨hzp, by linarith [hz'.2.2]⟩
  rw [hc]
  linarith [hz'.2.2]

lemma ArcIn.reflect_coord_image {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0)
    (himg : (fun z => (e z).val 0) '' K = Ioo α β) {C : ℝ}
    (hβC : β < C) :
    (fun z => ((e.trans (reflectChart C)) z).val 0) '' K = Ioo (C - β) (C - α) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := h.mem z hz
    have hzp := hpos z hz
    have hold : (e z).val 0 ∈ Ioo α β := by
      rw [← himg]
      exact ⟨z, hz, rfl⟩
    change (reflectChart C (e z)).val 0 ∈ Ioo (C - β) (C - α)
    have hc : (reflectChart C (e z)).val 0 = C - (e z).val 0 := by
      apply reflectChart_coord
      exact ⟨hzp, by linarith [hz'.2.2]⟩
    rw [hc]
    constructor <;> linarith [hold.1, hold.2]
  · rintro ⟨h1, h2⟩
    have hc : C - x ∈ Ioo α β := ⟨by linarith, by linarith⟩
    have hmem : C - x ∈ (fun z => (e z).val 0) '' K := by
      rw [himg]
      exact hc
    obtain ⟨z, hz, hzc⟩ := hmem
    have hzc' : (e z).val 0 = C - x := hzc
    refine ⟨z, hz, ?_⟩
    change (reflectChart C (e z)).val 0 = x
    have hcoord : (reflectChart C (e z)).val 0 = C - (e z).val 0 := by
      apply reflectChart_coord
      have hz' := h.mem z hz
      have hzp := hpos z hz
      exact ⟨hzp, by linarith [hz'.2.2]⟩
    rw [hcoord, hzc']
    ring

lemma ArcIn.tendsto_reflect {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0) {C : ℝ} (hβC : β < C)
    {q : M} {L : ℝ}
    (hL : Tendsto (fun z : K => (e z).val 0)
      (comap (Subtype.val : K → M) (𝓝 q)) (𝓝 L)) :
    Tendsto (fun z : K => ((e.trans (reflectChart C)) z).val 0)
      (comap (Subtype.val : K → M) (𝓝 q)) (𝓝 (C - L)) := by
  have hsub : Tendsto (fun t : ℝ => C - t) (𝓝 L) (𝓝 (C - L)) :=
    (tendsto_const_nhds (x := C)).sub tendsto_id
  have hcomp := hsub.comp hL
  refine hcomp.congr' ?_
  filter_upwards with z
  have hz' := h.mem z.val z.property
  have hzp := hpos z.val z.property
  have hcoord : (reflectChart C (e z.val)).val 0 = C - (e z.val).val 0 := by
    apply reflectChart_coord
    exact ⟨hzp, by linarith [hz'.2.2]⟩
  change C - (e z.val).val 0 = ((e.trans (reflectChart C)) z.val).val 0
  rw [OpenPartialHomeomorph.trans_apply]
  exact hcoord.symm

namespace CutData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
variable [T2Space M] [ConnectedSpace M] [CompactSpace M]

/-- Assembled `CycleDecomposition` from the orbit cover. -/
def cycleDecompositionOf (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (hbd : (𝓡∂ 1).boundary M = ∅)
    (ω0 : D.Ends hB.toFinset) : CycleDecomposition M := by
  classical
  have hchart : ∀ i : Fin (Function.minimalPeriod (D.nextEnd hB) ω0),
      ∃ (e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)) (α β : ℝ),
        IsArcIn e α β (D.orbitArc hB ω0 i) := by
    intro i
    obtain ⟨c, hω, -⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
    have hp : D.orbitPoint hB ω0 i ∈ D.P := D.orbitPoint_mem_P hB hBempty ω0 i
    obtain ⟨e, α, β, h⟩ := D.exists_arcOf_side hp c
    refine ⟨e, α, β, ?_⟩
    have hK : D.arcOf (.inl (D.orbitPoint hB ω0 i, c)) = D.orbitArc hB ω0 i := by
      unfold CutData.orbitArc CutData.orbitPoint
      rw [← hω]
    rw [← hK]
    exact h
  choose e α β hArc using hchart
  let n := Function.minimalPeriod (D.nextEnd hB) ω0
  have hn2 : 2 ≤ n := by
    have hn : 0 < n := D.minimalPeriod_pos hB ω0
    have hne1 : n ≠ 1 := by
      intro h1
      have hfix : D.nextEnd hB ω0 = ω0 := by
        have hper := Function.iterate_minimalPeriod (f := D.nextEnd hB) (x := ω0)
        simpa [n, h1] using hper
      have hother : D.otherEnd hB ω0 = D.flipEnds ω0 := by
        have h := congrArg D.flipEnds hfix
        rwa [D.nextEnd_flipEnds hB ω0] at h
      have harc : D.arcOf (D.otherEnd hB ω0).val = D.arcOf ω0.val :=
        D.otherEnd_arcOf hB ω0
      have hp : endPoint ω0.val ∈ D.P := D.endPoint_mem_P hBempty ω0
      obtain ⟨c, hωc, hJc⟩ := D.exists_side_of_end hBempty ω0
      have hflipval : (D.flipEnds ω0).val = .inl (endPoint ω0.val, !c) := by
        change flipEnd ω0.val = _
        rw [hωc]
        rfl
      have hJflip : D.J (endPoint ω0.val) (!c) ⊆ D.arcOf (D.otherEnd hB ω0).val := by
        have h := D.J_subset_arcOf hp (!c)
        rw [← hflipval] at h
        rw [← hother] at h
        exact h
      have hJother : D.J (endPoint ω0.val) (!c) ⊆ D.arcOf ω0.val := by
        rwa [harc] at hJflip
      obtain ⟨e0, α0, β0, hArc0⟩ := D.exists_arcOf_side hp c
      have hK : D.arcOf (.inl (endPoint ω0.val, c)) = D.arcOf ω0.val := by
        rw [← hωc]
      have hArc : IsArcIn e0 α0 β0 (D.arcOf ω0.val) := by
        rwa [← hK]
      have hpnot : endPoint ω0.val ∉ D.arcOf ω0.val := by
        intro hmem
        exact (D.arcOf_subset_compl_P ω0.val hmem) hp
      cases c with
      | false =>
          exact D.not_subset_and_subset hp hArc hpnot
            (by simpa using hJother) (by simpa using hJc)
      | true =>
          exact D.not_subset_and_subset hp hArc hpnot
            (by simpa using hJc) (by simpa using hJother)
    omega
  let coordImage : Fin n → Set ℝ := fun i => (fun z => (e i z).val 0) '' D.orbitArc hB ω0 i
  let a0 : Fin n → ℝ := fun i => sInf (coordImage i)
  let b0 : Fin n → ℝ := fun i => sSup (coordImage i)
  have hn0 : 0 < n := D.minimalPeriod_pos hB ω0
  -- sides of the orbit ends
  have hside : ∀ i : Fin n,
      ∃ c : Bool, (D.orb hB ω0 i).val = .inl (D.orbitPoint hB ω0 i, c) := by
    intro i
    obtain ⟨c, hω, -⟩ := D.exists_side_of_end hBempty (D.orb hB ω0 i)
    exact ⟨c, by simpa [CutData.orbitPoint] using hω⟩
  choose c hωc using hside
  have hKc : ∀ i : Fin n, D.arcOf (.inl (D.orbitPoint hB ω0 i, c i)) = D.orbitArc hB ω0 i := by
    intro i
    unfold CutData.orbitArc
    rw [← hωc i]
  -- endpoints of arc i: p i and p (succ i), both in the chart source and at the interval ends
  have hKP : ∀ i : Fin n, Disjoint (D.orbitArc hB ω0 i) D.P := fun i =>
    subset_compl_iff_disjoint_right.mp (D.orbitArc_subset_compl_P hB ω0 i)
  have hp_end : ∀ i : Fin n, D.orbitPoint hB ω0 i ∈ (e i).source ∧
      ((e i (D.orbitPoint hB ω0 i)).val 0 = a0 i ∨
        (e i (D.orbitPoint hB ω0 i)).val 0 = b0 i) := by
    intro i
    have h := D.inl_end (hArc i) (hKP i) (D.orbitPoint_mem_P hB hBempty ω0 i) (hKc i)
    exact ⟨h.2.1, h.2.2.2⟩
  have hq_end : ∀ i : Fin n,
      D.orbitPoint hB ω0 (CutData.succIdx hn0 i) ∈ (e i).source ∧
        ((e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 = a0 i ∨
          (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 = b0 i) := by
    intro i
    have hqP : D.orbitPoint hB ω0 (CutData.succIdx hn0 i) ∈ D.P :=
      D.orbitPoint_mem_P hB hBempty ω0 (CutData.succIdx hn0 i)
    have hq_eq : D.orbitPoint hB ω0 (CutData.succIdx hn0 i) =
        endPoint (D.otherEnd hB (D.orb hB ω0 i)).val :=
      D.orbitPoint_succ_eq_endPoint_otherEnd hB ω0 i
    obtain ⟨d, hωd, -⟩ := D.exists_side_of_end hBempty (D.otherEnd hB (D.orb hB ω0 i))
    have hωd' : (D.otherEnd hB (D.orb hB ω0 i)).val =
        (.inl (D.orbitPoint hB ω0 (CutData.succIdx hn0 i), d) : M × Bool ⊕ M) := by
      rw [hωd, ← hq_eq]
    have hKq : D.arcOf (.inl (D.orbitPoint hB ω0 (CutData.succIdx hn0 i), d)) =
        D.orbitArc hB ω0 i := by
      rw [← hωd', D.otherEnd_arcOf hB (D.orb hB ω0 i)]
      rfl
    have h := D.inl_end (hArc i) (hKP i) hqP hKq
    exact ⟨h.2.1, h.2.2.2⟩
  let isLeft : Fin n → Prop := fun i => (e i (D.orbitPoint hB ω0 i)).val 0 = a0 i
  let eO : Fin n → OpenPartialHomeomorph M (EuclideanHalfSpace 1) := fun i =>
    if isLeft i then e i else (e i).trans (reflectChart (b0 i + 1))
  let aO : Fin n → ℝ := fun i => if isLeft i then a0 i else (b0 i + 1) - b0 i
  let bO : Fin n → ℝ := fun i => if isLeft i then b0 i else (b0 i + 1) - a0 i
  have hleft_b : ∀ i : Fin n, isLeft i → (e i (D.orbitPoint hB ω0 i)).val 0 = a0 i :=
    fun i h => h
  have hnot_left_b : ∀ i : Fin n, ¬ isLeft i →
      (e i (D.orbitPoint hB ω0 i)).val 0 = b0 i := by
    intro i h
    rcases (hp_end i).2 with h' | h'
    · exact absurd h' h
    · exact h'
  have hsucc_ne : ∀ i : Fin n, CutData.succIdx hn0 i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    simp only [CutData.succIdx] at hv
    have hle : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · rw [heq, Nat.mod_self] at hv
      omega
  have hqcoord : ∀ i : Fin n,
      (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 =
        if isLeft i then b0 i else a0 i := by
    intro i
    have hpq : D.orbitPoint hB ω0 (CutData.succIdx hn0 i) ≠ D.orbitPoint hB ω0 i := by
      intro h
      exact hsucc_ne i (D.orbitPoint_injective hbd hB hBempty ω0 h)
    have hcoord_ne : (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 ≠
        (e i (D.orbitPoint hB ω0 i)).val 0 := by
      intro hc
      have hval : (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val =
          (e i (D.orbitPoint hB ω0 i)).val := by
        ext j
        fin_cases j
        simpa using hc
      exact hpq ((e i).injOn (hq_end i).1 (hp_end i).1 (Subtype.ext hval))
    by_cases hl : isLeft i
    · have hq : (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 = b0 i := by
        rcases (hq_end i).2 with h' | h'
        · exfalso
          exact hcoord_ne (by rw [h', hleft_b i hl])
        · exact h'
      simpa [hl] using hq
    · have hq : (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 = a0 i := by
        rcases (hq_end i).2 with h' | h'
        · exact h'
        · exfalso
          exact hcoord_ne (by rw [h', hnot_left_b i hl])
      simpa [hl] using hq
  have ha0_pos : ∀ i : Fin n, 0 < a0 i := by
    intro i
    by_cases hmem : a0 i ∈ coordImage i
    · obtain ⟨z, hz, hzc⟩ := hmem
      rw [← hzc]
      exact arcOf_hpos hbd (hArc i) z hz
    · obtain ⟨z, hzcl, -, hzsrc, hzc⟩ := (hArc i).exists_mem_closure (Or.inl rfl) hmem
      change 0 < sInf ((fun z => (e i z).val 0) '' D.orbitArc hB ω0 i)
      rw [← hzc]
      exact coord_pos_of_notMem_boundary hzsrc (by rw [hbd]; exact Set.notMem_empty z)
  have himg0 : ∀ i : Fin n, (fun z => (e i z).val 0) '' D.orbitArc hB ω0 i = Ioo (a0 i) (b0 i) :=
    fun i => (arcInOfIsArcIn (hArc i)).coord_image_eq_Ioo (arcOf_hpos hbd (hArc i))
  have habO : ∀ i : Fin n, aO i < bO i := by
    intro i
    by_cases hl : isLeft i
    · simp only [aO, bO, if_pos hl]
      exact (hArc i).sInf_lt_sSup
    · have hab0 : a0 i < b0 i := (hArc i).sInf_lt_sSup
      simp only [aO, bO, if_neg hl]
      linarith
  have hArcO : ∀ i : Fin n, ArcIn (eO i) (aO i) (bO i) (D.orbitArc hB ω0 i) := by
    intro i
    by_cases hl : isLeft i
    · simp only [eO, aO, bO, if_pos hl]
      exact arcInOfIsArcIn (hArc i)
    · have hrefl := (arcInOfIsArcIn (hArc i)).reflect (arcOf_hpos hbd (hArc i)) (ha0_pos i)
      simpa [eO, aO, bO, if_neg hl, a0, b0, coordImage] using hrefl
  have hposO : ∀ i z, z ∈ D.orbitArc hB ω0 i → 0 < (eO i z).val 0 := by
    intro i z hz
    by_cases hl : isLeft i
    · simp only [eO, if_pos hl]
      exact arcOf_hpos hbd (hArc i) z hz
    · simp only [eO, if_neg hl]
      exact (arcInOfIsArcIn (hArc i)).reflect_hpos (arcOf_hpos hbd (hArc i))
        (C := b0 i + 1) (by linarith) z hz
  have hrangeO : ∀ i : Fin n,
      Set.range (fun z : D.orbitArc hB ω0 i => (eO i z).val 0) = Ioo (aO i) (bO i) := by
    intro i
    rw [range_coord_eq_image]
    by_cases hl : isLeft i
    · simp only [eO, aO, bO, if_pos hl]
      exact himg0 i
    · have hrefl := (arcInOfIsArcIn (hArc i)).reflect_coord_image (arcOf_hpos hbd (hArc i))
        (himg0 i) (C := b0 i + 1) (by linarith)
      simpa [eO, aO, bO, if_neg hl, a0, b0, coordImage] using hrefl
  have ht_left : ∀ i : Fin n,
      Tendsto (fun z : D.orbitArc hB ω0 i => (eO i z).val 0)
        (comap (Subtype.val : D.orbitArc hB ω0 i → M) (𝓝 (D.orbitPoint hB ω0 i))) (𝓝 (aO i)) := by
    intro i
    by_cases hl : isLeft i
    · have h := tendsto_coord_at_endpoint (hArc i) (arcOf_hpos hbd (hArc i))
        (hp_end i).1 (Or.inl (hleft_b i hl))
      have h' : Tendsto (fun z : D.orbitArc hB ω0 i => (e i z).val 0)
          (comap Subtype.val (𝓝 (D.orbitPoint hB ω0 i))) (𝓝 (a0 i)) := by
        simpa [hleft_b i hl] using h
      simpa [eO, aO, if_pos hl] using h'
    · have h := tendsto_coord_at_endpoint (hArc i) (arcOf_hpos hbd (hArc i))
        (hp_end i).1 (Or.inr (hnot_left_b i hl))
      have h' : Tendsto (fun z : D.orbitArc hB ω0 i => (e i z).val 0)
          (comap Subtype.val (𝓝 (D.orbitPoint hB ω0 i))) (𝓝 (b0 i)) := by
        simpa [hnot_left_b i hl] using h
      have hrefl := ArcIn.tendsto_reflect (arcInOfIsArcIn (hArc i)) (arcOf_hpos hbd (hArc i))
        (C := b0 i + 1) (by linarith) h'
      simpa [eO, aO, if_neg hl] using hrefl
  have ht_right : ∀ i : Fin n,
      Tendsto (fun z : D.orbitArc hB ω0 i => (eO i z).val 0)
        (comap (Subtype.val : D.orbitArc hB ω0 i → M)
          (𝓝 (D.orbitPoint hB ω0 (CutData.succIdx hn0 i)))) (𝓝 (bO i)) := by
    intro i
    have hq := hqcoord i
    by_cases hl : isLeft i
    · have hq_b : (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 = b0 i := by
        simpa [hl] using hq
      have h := tendsto_coord_at_endpoint (hArc i) (arcOf_hpos hbd (hArc i))
        (hq_end i).1 (Or.inr hq_b)
      have h' : Tendsto (fun z : D.orbitArc hB ω0 i => (e i z).val 0)
          (comap Subtype.val (𝓝 (D.orbitPoint hB ω0 (CutData.succIdx hn0 i)))) (𝓝 (b0 i)) := by
        simpa [hq_b] using h
      simpa [eO, bO, if_pos hl] using h'
    · have hq_a : (e i (D.orbitPoint hB ω0 (CutData.succIdx hn0 i))).val 0 = a0 i := by
        simpa [hl] using hq
      have h := tendsto_coord_at_endpoint (hArc i) (arcOf_hpos hbd (hArc i))
        (hq_end i).1 (Or.inl hq_a)
      have h' : Tendsto (fun z : D.orbitArc hB ω0 i => (e i z).val 0)
          (comap Subtype.val (𝓝 (D.orbitPoint hB ω0 (CutData.succIdx hn0 i)))) (𝓝 (a0 i)) := by
        simpa [hq_a] using h
      have hrefl := ArcIn.tendsto_reflect (arcInOfIsArcIn (hArc i)) (arcOf_hpos hbd (hArc i))
        (C := b0 i + 1) (by linarith) h'
      simpa [eO, bO, if_neg hl] using hrefl
  refine
    { n := n
      hn := hn0
      hn2 := hn2
      p := D.orbitPoint hB ω0
      K := D.orbitArc hB ω0
      e := eO
      a := aO
      b := bO
      hab := habO
      arc := hArcO
      hpos := hposO
      p_injective := D.orbitPoint_injective hbd hB hBempty ω0
      p_notMem := fun i hmem =>
        (D.orbitArc_subset_compl_P hB ω0 i hmem) (D.orbitPoint_mem_P hB hBempty ω0 i)
      p_notMem_all := fun i j hmem =>
        (D.orbitArc_subset_compl_P hB ω0 i hmem) (D.orbitPoint_mem_P hB hBempty ω0 j)
      coord_image_eq := hrangeO
      cover := fun x => by
        obtain ⟨i, hx | hx⟩ := D.exists_orbitPiece_of_mem hbd hB hBempty ω0 x
        · exact ⟨i, Or.inl hx⟩
        · exact ⟨i, Or.inr hx⟩
      disjoint := fun i j hij => D.orbitArc_disjoint hbd hB hBempty ω0 hij
      closure_subset := fun i => by
        have h := D.orbitArc_closure_subset hbd hB hBempty ω0 i
        simpa [CutData.orbitPoint, CutData.orbitArc, CutData.succIdx] using h
      nhds_at_cut := fun i => by
        have h := D.orbitSet_nhds_at_cut hB hBempty ω0 i
        simpa [CutData.orbitPoint, CutData.orbitArc, CutData.predIdx] using h
      tendsto_left := ht_left
      tendsto_right := fun i => by
        simpa [CutData.succIdx] using ht_right i }

/-- **GAP ②**: a compact connected boundaryless one-manifold admits a cyclic decomposition
into chart arcs.  This is the assembly of the orbit cover. -/
theorem exists_cycleDecomposition_of_compactConnected_oneManifold
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M]
    (hbd : (𝓡∂ 1).boundary M = ∅) :
    Nonempty (CycleDecomposition M) := by
  classical
  obtain ⟨D⟩ := nonempty_cutData (M := M)
  have hB : ((𝓡∂ 1).boundary M).Finite :=
    ModelWithCorners.finite_boundary_euclideanHalfSpace_one (M := M)
  have hBempty : hB.toFinset = ∅ := by
    ext x
    simp [hbd]
  obtain ⟨ω0⟩ := D.exists_baseEnd hB
  exact ⟨D.cycleDecompositionOf hB hBempty hbd ω0⟩

end CutData

end

end TauCeti

end
