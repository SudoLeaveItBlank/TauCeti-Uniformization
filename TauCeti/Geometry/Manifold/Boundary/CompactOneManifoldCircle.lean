/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OneDimensional

/-!
# Public arc coordinates for compact one-dimensional manifolds

This file extracts a public, boundaryless-friendly version of the chart-arc coordinate analysis
of `TauCeti/Geometry/Manifold/Boundary/OneDimensional.lean`: an open preconnected set `K` inside
one half-space chart, whose coordinates stay in a compact interval `[α, β]` and are strictly
positive, is homeomorphic to an open interval `Ioo a b` of `ℝ`.

The positivity hypothesis `hpos` is automatic for charts of a boundaryless one-manifold read on
interior points; it is kept explicit here so that this file is independent of the boundary
bookkeeping in `OneDimensional.lean`.
-/

public section

open Set Topology Filter
open scoped Manifold unitInterval
open TauCeti.EuclideanHalfSpace

namespace TauCeti

noncomputable section

/-- An arc in a half-space chart: an open preconnected nonempty set `K` inside the chart domain,
whose coordinates lie in a compact interval `[α, β]`. -/
structure ArcIn {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)) (α β : ℝ) (K : Set M) : Prop where
  isOpen : IsOpen K
  isPreconnected : IsPreconnected K
  nonempty : K.Nonempty
  target : ∀ s ∈ Icc α β, normalRay s ∈ e.target
  mem : ∀ z ∈ K, z ∈ e.source ∧ (e z).val 0 ∈ Icc α β

lemma ArcIn.image_subset_Icc {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) : (fun z => (e z).val 0) '' K ⊆ Icc α β :=
  image_subset_iff.2 fun z hz => (h.mem z hz).2

lemma ArcIn.coord_continuousOn {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) : ContinuousOn (fun z => (e z).val 0) K := by
  have hc : Continuous fun t : EuclideanHalfSpace 1 => t.val 0 := by fun_prop
  exact hc.comp_continuousOn (e.continuousOn.mono fun z hz => (h.mem z hz).1)

/-- Around the normal coordinate of a point of an open set inside the chart domain there is a
small interval of coordinates of points of the set. -/
lemma ArcIn.exists_coord_nhds {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) {z : M} (hz : z ∈ K) :
    ∃ ε > 0, (0 < (e z).val 0 → ε < (e z).val 0) ∧
      ∀ s, 0 ≤ s → |s - (e z).val 0| ≤ ε → s ∈ (fun z => (e z).val 0) '' K := by
  have hK : IsOpen K := h.isOpen
  have hKs : K ⊆ e.source := fun w hw => (h.mem w hw).1
  set c := (e z).val 0
  have hU : IsOpen (normalRay ⁻¹' (e.target ∩ e.symm ⁻¹' K)) :=
    (e.isOpen_inter_preimage_symm hK).preimage continuous_normalRay
  have hc : c ∈ normalRay ⁻¹' (e.target ∩ e.symm ⁻¹' K) := by
    simp only [mem_preimage, mem_inter_iff, c, normalRay_normalCoord, e.left_inv (hKs hz)]
    exact ⟨e.map_source (hKs hz), hz⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hU c hc
  set ε := min (ε₀ / 2) (if 0 < c then c / 2 else ε₀)
  have hεε₀ : ε ≤ ε₀ / 2 := min_le_left _ _
  refine ⟨ε, lt_min (by positivity) (by split_ifs <;> positivity), fun hcpos => ?_, fun s hs hsz => ?_⟩
  · exact (min_le_right _ _).trans_lt (by simp only [hcpos, ↓reduceIte]; linarith)
  · have hmem : normalRay s ∈ e.target ∩ e.symm ⁻¹' K :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
    refine ⟨e.symm (normalRay s), hmem.2, ?_⟩
    change (e (e.symm (normalRay s))).val 0 = s
    rw [e.right_inv hmem.1, normalRay_coe_apply, max_eq_left hs]

/-- The coordinates of an arc with strictly positive chart coordinates form an open interval. -/
lemma ArcIn.coord_image_eq_Ioo {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0) :
    (fun z => (e z).val 0) '' K = Ioo (sInf ((fun z => (e z).val 0) '' K))
      (sSup ((fun z => (e z).val 0) '' K)) := by
  set W : Set ℝ := (fun z => (e z).val 0) '' K
  have hWne : W.Nonempty := h.nonempty.image _
  have hWbdd : BddBelow W := ⟨α, fun _ hs => (h.image_subset_Icc hs).1⟩
  have hWbddA : BddAbove W := ⟨β, fun _ hs => (h.image_subset_Icc hs).2⟩
  have hWconn : IsPreconnected W :=
    h.isPreconnected.image _ h.coord_continuousOn
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    -- use the chart-coordinate neighbourhood around `z`
    obtain ⟨ε, hε, hεlt, hcoord⟩ := h.exists_coord_nhds hz
    refine mem_nhds_iff.mpr ⟨Ioo ((e z).val 0 - ε) ((e z).val 0 + ε), ?_, isOpen_Ioo, ?_⟩
    · intro s hs
      have hs' : |s - (e z).val 0| ≤ ε := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hspos : 0 ≤ s := by
        have := hεlt (hpos z hz)
        linarith [hs.1]
      exact hcoord s hspos hs'
    · constructor <;> linarith
  ext s
  constructor
  · intro hs
    have hball := Metric.isOpen_iff.1 hWopen s hs
    obtain ⟨δ, hδ, hδW⟩ := hball
    constructor
    · by_contra hle
      have hmem : s - δ / 2 ∈ W := hδW (by
        rw [Metric.mem_ball]
        have hdist : dist (s - δ / 2) s = δ / 2 := by
          rw [Real.dist_eq]
          rw [abs_of_neg (by linarith)]
          ring
        rw [hdist]; linarith)
      have := csInf_le hWbdd hmem
      linarith
    · by_contra hge
      have hmem : s + δ / 2 ∈ W := hδW (by
        rw [Metric.mem_ball]
        have hdist : dist (s + δ / 2) s = δ / 2 := by
          rw [Real.dist_eq]
          rw [abs_of_pos (by linarith)]
          ring
        rw [hdist]; linarith)
      have := le_csSup hWbddA hmem
      linarith
  · rintro ⟨h1, h2⟩
    exact (show IsConnected W from ⟨hWne, hWconn⟩).Ioo_csInf_csSup_subset hWbdd hWbddA ⟨h1, h2⟩

/-- **Arc parametrization.** A chart arc with strictly positive chart coordinates is
homeomorphic to an open interval `Ioo a b` of `ℝ`. This is the public version of the
chart-coordinate analysis in `Boundary/OneDimensional.lean`. -/
theorem ArcIn.homeomorph_Ioo {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : ArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0) :
    ∃ a b : ℝ, a < b ∧ Nonempty (K ≃ₜ Ioo a b) := by
  set W : Set ℝ := (fun z => (e z).val 0) '' K
  have hWeq : W = Ioo (sInf W) (sSup W) := h.coord_image_eq_Ioo hpos
  have hWopen : IsOpen W := by rw [hWeq]; exact isOpen_Ioo
  have hWne : W.Nonempty := h.nonempty.image _
  have hWbdd : BddBelow W := ⟨α, fun _ hs => (h.image_subset_Icc hs).1⟩
  have hWbddA : BddAbove W := ⟨β, fun _ hs => (h.image_subset_Icc hs).2⟩
  have hlt : sInf W < sSup W := by
    obtain ⟨w, hwW⟩ := hWne
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hWopen w hwW
    have hmem : w - δ / 2 ∈ W := hδW (by
      rw [Metric.mem_ball]
      have hdist : dist (w - δ / 2) w = δ / 2 := by
        rw [Real.dist_eq]
        rw [abs_of_neg (by linarith)]
        ring
      rw [hdist]; linarith)
    have h1 : sInf W ≤ w - δ / 2 := csInf_le hWbdd hmem
    have h2 : w ≤ sSup W := le_csSup hWbddA hwW
    linarith
  -- The coordinate map is a homeomorphism from `K` onto `W`.
  have hφcont : Continuous (fun z : K => (e z.val).val 0) :=
    (continuousOn_iff_continuous_domRestrict).mp h.coord_continuousOn
  let φ : K → ↥W := fun z => ⟨(e z.val).val 0, ⟨z.val, z.property, rfl⟩⟩
  have hφcont' : Continuous φ := Continuous.subtype_mk hφcont _
  have hψbase : ContinuousOn (fun w : ℝ => e.symm (normalRay w)) W := by
    have hcomp : ContinuousOn (fun w : ℝ => normalRay w) W :=
      continuous_normalRay.continuousOn
    have hmem : ∀ w ∈ W, normalRay w ∈ e.target := by
      intro w hw
      exact h.target w (h.image_subset_Icc hw)
    exact e.continuousOn_symm.comp hcomp hmem
  have hψcont : Continuous (fun w : ↥W => e.symm (normalRay w.val)) :=
    (continuousOn_iff_continuous_domRestrict).mp hψbase
  have hψmem : ∀ w : ↥W, e.symm (normalRay w.val) ∈ K := by
    intro w
    obtain ⟨z, hzK, hzval⟩ := w.property
    have hray : normalRay w.val = e z := by
      rw [← hzval]
      exact normalRay_normalCoord (e z)
    rw [hray, e.left_inv (h.mem z hzK).1]
    exact hzK
  let ψ : ↥W → K := fun w => ⟨e.symm (normalRay w.val), hψmem w⟩
  have hψcont' : Continuous ψ := Continuous.subtype_mk hψcont _
  let F : K ≃ₜ ↥W :=
    { toFun := φ
      invFun := ψ
      left_inv := by
        intro z
        apply Subtype.ext
        change e.symm (normalRay ((e z.val).val 0)) = z.val
        rw [normalRay_normalCoord, e.left_inv (h.mem z.val z.property).1]
      right_inv := by
        intro w
        apply Subtype.ext
        change (e (e.symm (normalRay w.val))).val 0 = w.val
        have hmem : normalRay w.val ∈ e.target := h.target w (h.image_subset_Icc w.property)
        rw [e.right_inv hmem]
        change (normalRay w.val).val 0 = w.val
        obtain ⟨z0, hz0K, hz0eq⟩ := w.property
        have hw0 : 0 ≤ w.val := by
          rw [← hz0eq]
          exact le_of_lt (hpos z0 hz0K)
        rw [normalRay_coe_apply, max_eq_left hw0]
      continuous_toFun := hφcont'
      continuous_invFun := hψcont' }
  have hWinterval : W = Ioo (sInf W) (sSup W) := hWeq
  let G : K ≃ₜ Ioo (sInf W) (sSup W) :=
    F.trans (Homeomorph.setCongr hWinterval)
  exact ⟨sInf W, sSup W, hlt, ⟨G⟩⟩


/-- Conversion of the private ``IsArcIn`` of `OneDimensional.lean` to the public `ArcIn`. -/
theorem IsArcIn.toArcIn {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) : ArcIn e α β K where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  nonempty := h.nonempty
  target := h.target
  mem := h.mem

/-- A chart arc of a boundaryless compact one-dimensional manifold has strictly positive chart
coordinates, hence is homeomorphic to an open interval. -/
theorem CutData.arcIn_homeomorph_Ioo [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] [T2Space M] (D : CutData M)
    (hbd : (𝓡∂ 1).boundary M = ∅) {y : M} (hy : y ∉ D.P) :
    ∃ (e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)) (α β : ℝ)
      (K : Set M), K = connectedComponentIn D.Pᶜ y ∧ ArcIn e α β K ∧
        ∀ z ∈ K, 0 < (e z).val 0 := by
  obtain ⟨e, α, β, h⟩ := D.arc y hy
  have hpos : ∀ z ∈ connectedComponentIn D.Pᶜ y, 0 < (e z).val 0 := by
    intro z hz
    have hzb : z ∉ (𝓡∂ 1).boundary M := by rw [hbd]; exact notMem_empty _
    exact coord_pos_of_notMem_boundary (h.mem z hz).1 hzb
  exact ⟨e, α, β, connectedComponentIn D.Pᶜ y, rfl, h.toArcIn, hpos⟩

/-- A cyclic decomposition of a compact connected boundaryless one-dimensional manifold into
finitely many chart arcs, as required by the circle classification. The field `hpos` records
strict positivity of the chart coordinates on each arc (automatic for atlas charts of a
boundaryless manifold; kept explicit to match `ArcIn.homeomorph_Ioo`). -/
structure CycleDecomposition (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] where
  n : ℕ
  hn : 0 < n
  /-- Every stage has at least two arcs (a compact connected boundaryless 1-manifold cannot be
  covered by a single arc); used by the circle gluing. -/
  hn2 : 2 ≤ n
  p : Fin n → M
  K : Fin n → Set M
  e : Fin n → OpenPartialHomeomorph M (EuclideanHalfSpace 1)
  a : Fin n → ℝ
  b : Fin n → ℝ
  hab : ∀ i, a i < b i
  arc : ∀ i, ArcIn (e i) (a i) (b i) (K i)
  /-- The chart coordinates are strictly positive on each arc. -/
  hpos : ∀ i z, z ∈ K i → 0 < (e i z).val 0
  /-- Distinct cut points. -/
  p_injective : Function.Injective p
  /-- No cut point lies in its open arc. -/
  p_notMem : ∀ i, p i ∉ K i
  /-- No cut point lies in any open arc. -/
  p_notMem_all : ∀ i j, p j ∉ K i
  /-- The coordinate image of each arc is exactly the interval `(a i, b i)`. -/
  coord_image_eq : ∀ i, Set.range (fun z : K i => (e i z).val 0) = Ioo (a i) (b i)
  cover : ∀ x : M, ∃ i, x ∈ K i ∨ x = p i
  disjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  closure_subset : ∀ i, closure (K i) ⊆ K i ∪ {p i, p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩}
  /-- Around each cut point the two adjacent arcs and the point itself cover a neighbourhood. -/
  nhds_at_cut : ∀ i,
    (K ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ ∪ K i ∪ {p i}) ∈ 𝓝 (p i)
  /-- Left endpoint orientation: approaching `p i` inside `K i`, the chart coordinate tends to
  `a i`. -/
  tendsto_left : ∀ i, Tendsto (fun z : K i => (e i z).val 0)
    (comap (Subtype.val : K i → M) (𝓝 (p i))) (𝓝 (a i))
  /-- Right endpoint orientation: approaching `p (i+1)` inside `K i`, the chart coordinate tends
  to `b i`. -/
  tendsto_right : ∀ i,
    Tendsto (fun z : K i => (e i z).val 0)
      (comap (Subtype.val : K i → M) (𝓝 (p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)))
      (𝓝 (b i))

/-- Each arc of a cyclic decomposition is homeomorphic to an open interval. -/
theorem CycleDecomposition.arc_homeomorph_Ioo {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (C : CycleDecomposition M) (i : Fin C.n) :
    ∃ a b : ℝ, a < b ∧ Nonempty (C.K i ≃ₜ Ioo a b) :=
  (C.arc i).homeomorph_Ioo (C.hpos i)

/-! ## Ends and the cyclic successor on the cut set

For a cut set `P`, the ends are the two sides of each point of `P` together with the boundary
points. Every arc has exactly two ends; `otherEnd` pairs the two ends of an arc, and `nextEnd`
first moves to the other end of the arc and then switches sides at the arrival point. This is a
fixed-point-free permutation of the ends which walks from one arc to the next around the manifold.
-/

namespace CutData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]

/-- Flip the side of a cut point; boundary ends are fixed. -/
@[expose]
def flipEnd {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    (ω : M × Bool ⊕ M) : M × Bool ⊕ M :=
  match ω with
  | .inl (p, c) => .inl (p, !c)
  | .inr y => .inr y

lemma flipEnd_involutive :
    Function.Involutive (flipEnd (M := M)) := by
  rintro (⟨p, c⟩ | y)
  · cases c <;> rfl
  · rfl

lemma flipEnd_mem_ends (D : CutData M) {B : Finset M} {ω : M × Bool ⊕ M}
    (hω : ω ∈ D.ends B) : flipEnd ω ∈ D.ends B := by
  unfold CutData.ends at hω
  rcases Finset.mem_disjSum.1 hω with ⟨⟨p, c⟩, hpc, rfl⟩ | ⟨y, hy, rfl⟩
  · exact Finset.inl_mem_disjSum.2
      (Finset.mem_product.2 ⟨(Finset.mem_product.1 hpc).1, Finset.mem_univ _⟩)
  · exact Finset.inr_mem_disjSum.2 hy

/-- The ends of the cut set: the two sides of each cut point, and boundary points. -/
abbrev Ends (D : CutData M) (B : Finset M) := {ω : M × Bool ⊕ M // ω ∈ D.ends B}

lemma inl_mem_ends_iff (D : CutData M) {B : Finset M} {p : M} {c : Bool} :
    (.inl (p, c) : M × Bool ⊕ M) ∈ D.ends B ↔ p ∈ D.P := by
  simp [CutData.ends, D.finite.mem_toFinset]

/-- For a finite set of boundary points `B = ∅`, every end is a side of a cut point. -/
lemma exists_inl_of_mem_ends (D : CutData M) {B : Finset M} (hB : B = ∅) {ω : M × Bool ⊕ M}
    (hω : ω ∈ D.ends B) : ∃ p c, ω = .inl (p, c) := by
  unfold CutData.ends at hω
  rw [hB, Finset.mem_disjSum] at hω
  rcases hω with ⟨⟨p, c⟩, -, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨p, c, rfl⟩
  · simp at hy

/-- Flipping the side at the underlying end. -/
@[expose]
noncomputable def flipEnds (D : CutData M) {B : Finset M} (ω : D.Ends B) : D.Ends B :=
  ⟨flipEnd ω.val, D.flipEnd_mem_ends ω.property⟩

lemma flipEnds_involutive (D : CutData M) {B : Finset M} :
    Function.Involutive (D.flipEnds (B := B)) := by
  intro ω
  apply Subtype.ext
  exact flipEnd_involutive (M := M) ω.val

lemma flipEnds_bijective (D : CutData M) {B : Finset M} :
    Function.Bijective (D.flipEnds (B := B)) :=
  (D.flipEnds_involutive).bijective

/-! ### The underlying point of an end and the geometry of its arc -/

/-- The point of `P` (or boundary point) underlying an end. -/
@[expose] def endPoint {M : Type*} (ω : M × Bool ⊕ M) : M := Sum.elim Prod.fst id ω

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] in
lemma endPoint_inl (p : M) (c : Bool) :
    endPoint (.inl (p, c) : M × Bool ⊕ M) = p := rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] in
lemma endPoint_inr (y : M) :
    endPoint (.inr y : M × Bool ⊕ M) = y := rfl

lemma endPoint_flipEnd (ω : M × Bool ⊕ M) : endPoint (flipEnd ω) = endPoint ω := by
  rcases ω with ⟨p, c⟩ | y <;> rfl

lemma endPoint_flipEnds (D : CutData M) {B : Finset M} (ω : D.Ends B) :
    endPoint (D.flipEnds ω).val = endPoint ω.val :=
  endPoint_flipEnd ω.val

/-- With no boundary ends, flipping the side never fixes an end. -/
lemma flipEnds_ne (D : CutData M) {B : Finset M} (hB : B = ∅) (ω : D.Ends B) :
    D.flipEnds ω ≠ ω := by
  obtain ⟨p, c, hω⟩ := D.exists_inl_of_mem_ends hB ω.property
  intro h
  have hval : (D.flipEnds ω).val = ω.val := congrArg Subtype.val h
  simp only [flipEnds, flipEnd, hω] at hval
  cases c <;> simp at hval

/-- The underlying point of an end belongs to the cut set. -/
lemma endPoint_mem_P (D : CutData M) {B : Finset M} (hB : B = ∅) (ω : D.Ends B) :
    endPoint ω.val ∈ D.P := by
  obtain ⟨p, c, hω⟩ := D.exists_inl_of_mem_ends hB ω.property
  have hmem : (.inl (p, c) : M × Bool ⊕ M) ∈ D.ends B := hω ▸ ω.property
  have hp : p ∈ D.P := (D.inl_mem_ends_iff (B := B)).1 hmem
  simpa [endPoint, hω] using hp

/-- An end is a side of its point, and that side lies in its arc. -/
lemma exists_side_of_end (D : CutData M) {B : Finset M} (hB : B = ∅) (ω : D.Ends B) :
    ∃ c : Bool, ω.val = .inl (endPoint ω.val, c) ∧
      D.J (endPoint ω.val) c ⊆ D.arcOf ω.val := by
  obtain ⟨p, c, hω⟩ := D.exists_inl_of_mem_ends hB ω.property
  have hmem : (.inl (p, c) : M × Bool ⊕ M) ∈ D.ends B := hω ▸ ω.property
  have hp : p ∈ D.P := (D.inl_mem_ends_iff (B := B)).1 hmem
  refine ⟨c, ?_, ?_⟩
  · rw [hω]; rfl
  · rw [hω]
    simpa [endPoint] using D.J_subset_arcOf hp c

lemma arcOf_subset_compl_P (D : CutData M) (ω : M × Bool ⊕ M) :
    D.arcOf ω ⊆ D.Pᶜ := by
  simpa [CutData.arcOf] using connectedComponentIn_subset D.Pᶜ (D.base ω)

lemma endPoint_mem_closure_arcOf (D : CutData M) {B : Finset M} (hB : B = ∅)
    (ω : D.Ends B) : endPoint ω.val ∈ closure (D.arcOf ω.val) := by
  obtain ⟨c, -, hJ⟩ := D.exists_side_of_end hB ω
  have hp : endPoint ω.val ∈ D.P := D.endPoint_mem_P hB ω
  exact closure_mono hJ ((D.sides (endPoint ω.val) hp).mem_closure c)

/-- A chart arc of a boundaryless one-manifold has strictly positive coordinates. -/
lemma arcOf_hpos (hbd : (𝓡∂ 1).boundary M = ∅)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) : ∀ z ∈ K, 0 < (e z).val 0 := by
  intro z hz
  have hzB : z ∉ (𝓡∂ 1).boundary M := by rw [hbd]; exact Set.notMem_empty z
  exact coord_pos_of_notMem_boundary (h.mem z hz).1 hzB

/-- Every side of a cut point is an arc in a chart. -/
lemma exists_arcOf_side (D : CutData M) {p : M} (hp : p ∈ D.P) (c : Bool) :
    ∃ (e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)) (α β : ℝ),
      IsArcIn e α β (D.arcOf (.inl (p, c))) := by
  have hq : D.q p c ∉ D.P := fun h =>
    disjoint_left.1 ((D.sides p hp).disjoint c) ((D.sides p hp).mem c) h
  obtain ⟨e, α, β, h⟩ := D.arc (D.q p c) hq
  exact ⟨e, α, β, by simpa [CutData.arcOf, CutData.base] using h⟩

variable [T2Space M]

/-- Every end has another end on the same arc. -/
lemma exists_otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) :
    ∃ x, x ∈ D.ends hB.toFinset ∧ x ≠ ω.val ∧ D.arcOf x = D.arcOf ω.val := by
  classical
  let F := (D.ends hB.toFinset).filter (fun ω' => D.arcOf ω' = D.arcOf ω.val)
  have hcard : F.card = 2 := D.card_filter_arcOf_eq_two hB ω.property
  have hωF : ω.val ∈ F := by simp [F, ω.property]
  have hcard' : (F.erase ω.val).card = 1 := by
    rw [Finset.card_erase_of_mem hωF, hcard]
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (F.erase ω.val).card)
  obtain ⟨hxne, hxF⟩ := Finset.mem_erase.1 hx
  rw [Finset.mem_filter] at hxF
  exact ⟨x, hxF.1, hxne, hxF.2⟩

/-- The other end of the arc of an end. -/
noncomputable def otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : D.Ends hB.toFinset :=
  ⟨Classical.choose (D.exists_otherEnd hB ω),
    (Classical.choose_spec (D.exists_otherEnd hB ω)).1⟩

lemma otherEnd_ne (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : (D.otherEnd hB ω).val ≠ ω.val :=
  (Classical.choose_spec (D.exists_otherEnd hB ω)).2.1

lemma otherEnd_arcOf (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) :
    D.arcOf (D.otherEnd hB ω).val = D.arcOf ω.val :=
  (Classical.choose_spec (D.exists_otherEnd hB ω)).2.2

/-- An end on the same arc, different from `ω`, is the other end. -/
lemma eq_otherEnd_of_mem (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) {ω' : M × Bool ⊕ M} (hω' : ω' ∈ D.ends hB.toFinset)
    (harc : D.arcOf ω' = D.arcOf ω.val) (hne : ω' ≠ ω.val) :
    ω' = (D.otherEnd hB ω).val := by
  classical
  by_contra hne'
  let F := (D.ends hB.toFinset).filter (fun ω' => D.arcOf ω' = D.arcOf ω.val)
  have hcard : F.card = 2 := D.card_filter_arcOf_eq_two hB ω.property
  have hωF : ω.val ∈ F := by simp [F, ω.property]
  have hxF : ω' ∈ F := by simp [F, hω', harc]
  have hyF : (D.otherEnd hB ω).val ∈ F := by
    rw [Finset.mem_filter]
    exact ⟨(D.otherEnd hB ω).property, D.otherEnd_arcOf hB ω⟩
  have h1 : ω.val ≠ ω' := Ne.symm hne
  have h2 : ω.val ≠ (D.otherEnd hB ω).val := Ne.symm (D.otherEnd_ne hB ω)
  have hsub :
      ({ω.val, ω', (D.otherEnd hB ω).val} : Finset (M × Bool ⊕ M)) ⊆ F := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hωF, hxF, hyF]
  have hcard3 :
      ({ω.val, ω', (D.otherEnd hB ω).val} : Finset (M × Bool ⊕ M)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair hne']
  have := Finset.card_le_card hsub
  rw [hcard3, hcard] at this
  omega

lemma otherEnd_involutive (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    Function.Involutive (D.otherEnd hB) := by
  intro ω
  apply Subtype.ext
  exact (D.eq_otherEnd_of_mem hB (ω := D.otherEnd hB ω) ω.property
    (D.otherEnd_arcOf hB ω).symm (D.otherEnd_ne hB ω).symm).symm

lemma otherEnd_bijective (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    Function.Bijective (D.otherEnd hB) :=
  (D.otherEnd_involutive hB).bijective

/-- The cyclic successor on the ends: move to the other end of the arc, then switch sides. -/
@[expose]
noncomputable def nextEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : D.Ends hB.toFinset :=
  D.flipEnds (D.otherEnd hB ω)

lemma nextEnd_bijective (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    Function.Bijective (D.nextEnd hB) :=
  (D.flipEnds_bijective (B := hB.toFinset)).comp (D.otherEnd_bijective hB)

/-- The closure of an arc consists of the arc and its two endpoints. -/
lemma closure_arcOf_subset (D : CutData M) (hbd : (𝓡∂ 1).boundary M = ∅)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω : D.Ends hB.toFinset) :
    closure (D.arcOf ω.val) ⊆ D.arcOf ω.val ∪
      {endPoint ω.val, endPoint (D.nextEnd hB ω).val} := by
  obtain ⟨c0, hω, -⟩ := D.exists_side_of_end hBempty ω
  have hp : endPoint ω.val ∈ D.P := D.endPoint_mem_P hBempty ω
  obtain ⟨e, α, β, he0⟩ := D.exists_arcOf_side hp c0
  have hK2 : D.arcOf ω.val = D.arcOf (.inl (endPoint ω.val, c0)) := by
    rw [hω]
    simp only [endPoint_inl]
  have he : IsArcIn e α β (D.arcOf ω.val) := by rw [hK2]; exact he0
  have hbase : D.base ω.val = D.q (endPoint ω.val) c0 := by rw [hω]; rfl
  have hK : D.arcOf ω.val = connectedComponentIn D.Pᶜ (D.q (endPoint ω.val) c0) := by
    rw [CutData.arcOf, hbase]
  have he' : IsArcIn e α β (connectedComponentIn D.Pᶜ (D.q (endPoint ω.val) c0)) := by
    rw [← hK]; exact he
  have hKP : Disjoint (D.arcOf ω.val) D.P :=
    subset_compl_iff_disjoint_right.1 (D.arcOf_subset_compl_P ω.val)
  have hKP' : Disjoint (connectedComponentIn D.Pᶜ (D.q (endPoint ω.val) c0)) D.P := by
    rw [← hK]; exact hKP
  intro x hx
  by_cases hxK : x ∈ D.arcOf ω.val
  · exact Or.inl hxK
  · right
    have hxK' : x ∉ connectedComponentIn D.Pᶜ (D.q (endPoint ω.val) c0) := by
      rw [← hK]; exact hxK
    have hx' : x ∈ closure (connectedComponentIn D.Pᶜ (D.q (endPoint ω.val) c0)) := by
      rw [← hK]; exact hx
    obtain ⟨hxsrc, -, hxend⟩ := he'.coord_of_mem_closure hx' hxK'
    rcases D.exists_of_endpoint he' hxend with ⟨z, -, hzB, -⟩ | ⟨q, hqP, b, hqarc, hqcoord⟩
    · rw [hbd] at hzB
      exact hzB.elim
    · have hqend := D.inl_end he' hKP' hqP hqarc
      have hxq : x = q :=
        injOn_coord hxsrc hqend.2.1 (show (e x).val 0 = (e q).val 0 from hqcoord.symm)
      have hmem : (.inl (q, b) : M × Bool ⊕ M) ∈ D.ends hB.toFinset :=
        (D.inl_mem_ends_iff (B := hB.toFinset)).2 hqP
      have hqarc' : D.arcOf (.inl (q, b)) = D.arcOf ω.val := by
        rw [hK]; exact hqarc
      by_cases hEq : (.inl (q, b) : M × Bool ⊕ M) = ω.val
      · left
        have h1 : endPoint ω.val = q := by rw [← hEq]; rfl
        rw [hxq, ← h1]
      · right
        have hother : (.inl (q, b) : M × Bool ⊕ M) = (D.otherEnd hB ω).val :=
          D.eq_otherEnd_of_mem hB ω hmem hqarc' hEq
        have h1 : q = endPoint (D.otherEnd hB ω).val := by rw [← hother]; rfl
        have h2 : endPoint (D.otherEnd hB ω).val = endPoint (D.nextEnd hB ω).val := by
          change endPoint (D.otherEnd hB ω).val
            = endPoint (D.flipEnds (D.otherEnd hB ω)).val
          exact (D.endPoint_flipEnds (D.otherEnd hB ω)).symm
        rw [hxq, h1, h2]
        simp

omit [T2Space M] in
/-- The cut set of a compact connected one-manifold is nonempty. -/
lemma nonempty_P (D : CutData M) [ConnectedSpace M] :
    D.P.Nonempty := by
  by_contra hne
  have hP : D.P = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
  let x : M := Classical.choice (inferInstance : Nonempty M)
  have hxP : x ∉ D.P := by rw [hP]; exact Set.notMem_empty x
  obtain ⟨e, α, β, h⟩ := D.arc x hxP
  have hcomp : connectedComponentIn D.Pᶜ x = univ := by
    have hc : D.Pᶜ = univ := by rw [hP]; simp
    rw [hc, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  rw [hcomp] at h
  obtain ⟨z, -, hzK, -⟩ := h.exists_mem_closure
    (c := sSup ((fun z ↦ (e z).val 0) '' univ)) (Or.inr rfl) h.sSup_notMem
  exact hzK (mem_univ z)

/-- The cyclic successor has a positive period. -/
lemma exists_pos_period (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) :
    ∃ N, 0 < N ∧ (D.nextEnd hB)^[N] ω0 = ω0 := by
  classical
  set f := D.nextEnd hB
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card (D.Ends hB.toFinset) + 1) => f^[k.val] ω0)
    (by rw [Fintype.card_fin]; omega)
  have hinj : Function.Injective f := (D.nextEnd_bijective hB).1
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨b.val - a.val, by omega, ?_⟩
    exact Function.iterate_cancel hinj heq.symm
  · refine ⟨a.val - b.val, by omega, ?_⟩
    exact Function.iterate_cancel hinj heq

lemma minimalPeriod_pos (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω0 : D.Ends hB.toFinset) :
    0 < Function.minimalPeriod (D.nextEnd hB) ω0 := by
  obtain ⟨N, hN, hper⟩ := D.exists_pos_period hB ω0
  exact Function.IsPeriodicPt.minimalPeriod_pos hN hper

/-- The cyclic successor cannot consist of a single orbit on all ends. -/
lemma not_single_orbit (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hBempty : hB.toFinset = ∅) (ω0 : D.Ends hB.toFinset) :
    ¬ ∀ ω : D.Ends hB.toFinset, ∃ k : ℕ, (D.nextEnd hB)^[k] ω0 = ω := by
  intro hO
  let f := D.nextEnd hB
  let n := Function.minimalPeriod f ω0
  have hinj : Function.Injective f := (D.nextEnd_bijective hB).1
  have hτf : ∀ x, D.flipEnds (f x) = D.otherEnd hB x := by
    intro x
    dsimp only [f, nextEnd]
    exact D.flipEnds_involutive (D.otherEnd hB x)
  have hfσ : ∀ x, f (D.otherEnd hB x) = D.flipEnds x := by
    intro x
    dsimp only [f, nextEnd]
    rw [D.otherEnd_involutive hB x]
  obtain ⟨c0, hc0⟩ := hO (D.flipEnds ω0)
  let c := c0 % n
  have hc : D.flipEnds ω0 = f^[c] ω0 := by
    rw [← hc0]
    exact (Function.iterate_mod_minimalPeriod_eq (f := f) (x := ω0) (n := c0)).symm
  have hiter : ∀ k, k ≤ c → D.flipEnds (f^[k] ω0) = f^[c - k] ω0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hc
    | succ k ih =>
        intro hk
        have hk' : k ≤ c := Nat.le_of_succ_le hk
        rw [Function.iterate_succ_apply', hτf]
        apply hinj
        rw [hfσ (f^[k] ω0), ih hk']
        rw [← Function.iterate_succ_apply' f (c - (k + 1)) ω0]
        congr 1
        omega
  rcases Nat.even_or_odd c with hc_even | hc_odd
  · obtain ⟨r, hr⟩ := hc_even
    have hk : r ≤ c := by omega
    have hfix : D.flipEnds (f^[r] ω0) = f^[r] ω0 := by
      rw [hiter r hk]
      congr 1
      omega
    exact D.flipEnds_ne hBempty (f^[r] ω0) hfix
  · obtain ⟨r, hr⟩ := hc_odd
    have hfix : D.otherEnd hB (f^[r] ω0) = f^[r] ω0 := by
      rw [← hτf (f^[r] ω0)]
      rw [← Function.iterate_succ_apply' f r ω0]
      rw [hiter (r + 1) (by omega)]
      congr 1
      omega
    exact D.otherEnd_ne hB (f^[r] ω0) (congrArg Subtype.val hfix)

end CutData


end

end TauCeti

end
