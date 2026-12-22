module

public import TauCeti.Topology.Retraction.CutOpen
public import TauCeti.Topology.Retraction.SlitTopology
public import TauCeti.Topology.Retraction.TameBoundaryRay

/-!
# Local base cut model in the half-plane `HalfPlaneModel`

In `H = HalfPlaneModel = {q : ℝ × ℝ // 0 ≤ q.1}`, let
`Q_up = {y ≥ 0}`, `Q_down = {y ≤ 0}` (closed in `H`).  They cover `H`, intersect in the ray
`{y = 0}`, and the cut boundary locus is `S = {y = 0} ∪ {x = 0}`.  Then
`Y_base = ↥Q_up ⊕ ↥Q_down`, `q = Sum.elim Subtype.val Subtype.val`, `B = q⁻¹(S)` is a
`CutGluing HalfPlaneModel Y_base` by the existing two-closed-pieces quotient lemma.
No new structure is introduced.
-/

public section
open Set Topology Filter
open scoped unitInterval OnePoint
namespace TauCeti
noncomputable section

/-- The closed upper half of `HalfPlaneModel`. -/
@[expose]
def Qup : Set HalfPlaneModel := {q | 0 ≤ q.val.2}
/-- The closed lower half of `HalfPlaneModel`. -/
@[expose]
def Qdown : Set HalfPlaneModel := {q | q.val.2 ≤ 0}
/-- The ray part in `HalfPlaneModel` (`y = 0`). -/
def baseRayH : Set HalfPlaneModel := {q | q.val.2 = 0}
/-- The original boundary part in `HalfPlaneModel` (`x = 0`). -/
def baseBdH : Set HalfPlaneModel := {q | q.val.1 = 0}

lemma isClosed_Qup : IsClosed Qup := isClosed_le continuous_const (continuous_snd.comp continuous_subtypeVal)
lemma isClosed_Qdown : IsClosed Qdown := isClosed_le (continuous_snd.comp continuous_subtypeVal) continuous_const
lemma isClosed_baseRayH : IsClosed baseRayH := isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const
lemma isClosed_baseBdH : IsClosed baseBdH := isClosed_eq (continuous_fst.comp continuous_subtypeVal) continuous_const

lemma Qup_union_Qdown : Qup ∪ Qdown = univ := by
  ext q
  simp only [mem_union, mem_univ, iff_true]
  rcases le_total (q.val.2) 0 with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma Qup_inter_Qdown : Qup ∩ Qdown = baseRayH := by
  ext q
  simp only [mem_inter_iff, Qup, Qdown, baseRayH]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  · intro h
    exact ⟨le_of_eq h.symm, le_of_eq h⟩

/-- **Local base cut gluing** on `Q_up ⊕ Q_down` over `HalfPlaneModel`. -/
@[expose]
noncomputable def baseLocalCutGluing :
    CutGluing HalfPlaneModel (↥Qup ⊕ ↥Qdown) := by
  classical
  let q : C(↥Qup ⊕ ↥Qdown, HalfPlaneModel) :=
    ⟨Sum.elim (Subtype.val : ↥Qup → HalfPlaneModel) (Subtype.val : ↥Qdown → HalfPlaneModel),
      continuous_sumElim.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩⟩
  let S : Set HalfPlaneModel := baseRayH ∪ baseBdH
  let Bcut : Set (↥Qup ⊕ ↥Qdown) := (q : ↥Qup ⊕ ↥Qdown → HalfPlaneModel) ⁻¹' S
  have hq : IsQuotientMap (q : ↥Qup ⊕ ↥Qdown → HalfPlaneModel) :=
    isQuotientMap_sumElim_subtypeVal isClosed_Qup isClosed_Qdown (by
      intro x
      rcases le_total x.val.2 0 with h | h
      · exact Or.inr h
      · exact Or.inl h)
  have hS : IsClosed S := isClosed_baseRayH.union isClosed_baseBdH
  have hBimage : q '' Bcut = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      rcases le_total z.val.2 0 with h | h
      · refine ⟨Sum.inr ⟨z, h⟩, ?_, rfl⟩
        change z ∈ S
        exact hz
      · refine ⟨Sum.inl ⟨z, h⟩, ?_, rfl⟩
        change z ∈ S
        exact hz
  refine
    { q := q
      isQuotientMap_q := hq
      B := Bcut
      isClosed_B := hS.preimage q.continuous
      preimage_image_B_subset := ?_
      injOn_compl_B := ?_ }
  · intro y hy
    change q y ∈ q '' Bcut at hy
    rw [hBimage] at hy
    exact hy
  · intro y1 hy1 y2 hy2 hqeq
    change q y1 = q y2 at hqeq
    have hy1S : q y1 ∉ S := by
      intro h
      exact hy1 (by simpa [Bcut] using h)
    have hy2S : q y2 ∉ S := by
      intro h
      exact hy2 (by simpa [Bcut] using h)
    have hray : ∀ y, y ∉ Bcut → q y ∉ baseRayH := by
      intro y hy h
      exact hy (by simpa [Bcut, S] using Or.inl h)
    have _hbd : ∀ y, y ∉ Bcut → q y ∉ baseBdH := by
      intro y hy h
      exact hy (by simpa [Bcut, S] using Or.inr h)
    cases y1 with
    | inl a1 =>
        cases y2 with
        | inl a2 =>
            exact congrArg Sum.inl (Subtype.ext hqeq)
        | inr b2 =>
            have hval : (a1 : HalfPlaneModel) = (b2 : HalfPlaneModel) := hqeq
            have hmem : (a1 : HalfPlaneModel) ∈ Qup ∩ Qdown :=
              ⟨a1.property, by rw [hval]; exact b2.property⟩
            rw [Qup_inter_Qdown] at hmem
            exact absurd hmem (hray (Sum.inl a1) hy1)
    | inr b1 =>
        cases y2 with
        | inl a2 =>
            have hval : (b1 : HalfPlaneModel) = (a2 : HalfPlaneModel) := hqeq
            have hmem : (b1 : HalfPlaneModel) ∈ Qup ∩ Qdown :=
              ⟨by rw [hval]; exact a2.property, b1.property⟩
            rw [Qup_inter_Qdown] at hmem
            exact absurd hmem (hray (Sum.inr b1) hy1)
        | inr b2 =>
            exact congrArg Sum.inr (Subtype.ext hqeq)

namespace CutGluing

@[expose] noncomputable def restrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : CutGluing X Y) (U : Set X) (hU : IsOpen U) :
    CutGluing U (↥((G.q : Y → X) ⁻¹' U)) := by
  classical
  let q' : C(↥((G.q : Y → X) ⁻¹' U), U) :=
    (G.q : C(Y, X)).restrictPreimage U
  have hq' : IsQuotientMap (q' : ↥((G.q : Y → X) ⁻¹' U) → U) :=
    G.isQuotientMap_q.restrictPreimage_isOpen hU
  refine
    { q := q'
      isQuotientMap_q := hq'
      B := (Subtype.val : ↥((G.q : Y → X) ⁻¹' U) → Y) ⁻¹' G.B
      isClosed_B := G.isClosed_B.preimage continuous_subtypeVal
      preimage_image_B_subset := ?_
      injOn_compl_B := ?_ }
  · intro y hy
    have hmem : q' y ∈ q' '' ((Subtype.val : ↥((G.q : Y → X) ⁻¹' U) → Y) ⁻¹' G.B) := hy
    rw [Set.mem_image] at hmem
    obtain ⟨y0, hy0, hq0⟩ := hmem
    have hy0B : (y0 : Y) ∈ G.B := hy0
    have hqeq : (G.q : Y → X) (y : Y) = (G.q : Y → X) (y0 : Y) :=
      congrArg Subtype.val hq0 |>.symm
    have hyB : (y : Y) ∈ G.B := by
      by_contra hyB
      exact hyB (G.preimage_image_B_subset (by
        rw [Set.mem_preimage]
        exact ⟨y0, hy0B, hqeq.symm⟩))
    exact hyB
  · intro y1 hy1 y2 hy2 hq
    have hy1B : (y1 : Y) ∉ G.B := by
      intro h
      exact hy1 h
    have hy2B : (y2 : Y) ∉ G.B := by
      intro h
      exact hy2 h
    have hqY : (G.q : Y → X) (y1 : Y) = (G.q : Y → X) (y2 : Y) :=
      congrArg Subtype.val hq
    exact Subtype.ext (G.injOn_compl_B hy1B hy2B hqY)

@[expose] noncomputable def transportHomeomorph {X X' Y : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] (G : CutGluing X Y) (e : X ≃ₜ X') :
    CutGluing X' Y where
  q := ⟨fun y => e (G.q y), e.continuous.comp G.q.continuous⟩
  isQuotientMap_q := e.isQuotientMap.comp G.isQuotientMap_q
  B := G.B
  isClosed_B := G.isClosed_B
  preimage_image_B_subset := by
    intro y hy
    have hmem : e (G.q y) ∈ e '' (G.q '' G.B) := by
      simpa [Set.mem_image] using hy
    obtain ⟨x, ⟨y0, hy0, rfl⟩, hx⟩ := hmem
    have hq : (G.q : Y → X) y = (G.q : Y → X) y0 := (e.injective hx).symm
    exact G.preimage_image_B_subset (by
      rw [Set.mem_preimage]
      exact ⟨y0, hy0, hq.symm⟩)
  injOn_compl_B := by
    intro y1 hy1 y2 hy2 hq
    exact G.injOn_compl_B hy1 hy2 (e.injective hq)

end CutGluing

/-- The chosen base half-strip chart of a `TameBoundaryRay`. -/
@[expose]
noncomputable def baseHalfStripChart {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    (R : TameBoundaryRay Z bd p) : OpenPartialHomeomorph Z HalfPlaneModel :=
  Classical.choose R.base_halfstrip

/-- **Base-local true cut gluing transported to `baseHalfStripChart.source`.** -/
noncomputable def baseLocalCutOnSource {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    (R : TameBoundaryRay Z bd p) :
    CutGluing ↥((baseHalfStripChart R).source)
      ↥(((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹'
        (baseHalfStripChart R).target)) := by
  classical
  let φ := baseHalfStripChart R
  have htarget : IsOpen φ.target := φ.open_target
  let Gtarget : CutGluing ↥φ.target (↥((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹' φ.target)) :=
    CutGluing.restrict baseLocalCutGluing φ.target htarget
  exact Gtarget.transportHomeomorph φ.toHomeomorphSourceTarget.symm

/-- Chosen interior slice chart of a `TameBoundaryRay` at `t ∈ (0,1)`. -/
noncomputable def interiorSliceChart {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    (R : TameBoundaryRay Z bd p) (t : ↥(Ioo (0 : ℝ) 1)) :
    OpenPartialHomeomorph Z (ℝ × ℝ) :=
  Classical.choose (R.ray.interior_flat t)

lemma interiorSliceChart_mem_source {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    (R : TameBoundaryRay Z bd p) (t : ↥(Ioo (0 : ℝ) 1)) :
    R.ray.rho ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈
      (interiorSliceChart R t).source :=
  (Classical.choose_spec (R.ray.interior_flat t)).1

/-- **True interior local cut gluing from `planeSlitGluing` and an interior slice chart.** -/
noncomputable def interiorLocalCutOnSource {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    (R : TameBoundaryRay Z bd p) (t : ↥(Ioo (0 : ℝ) 1)) :
    CutGluing ↥((interiorSliceChart R t).source)
      ↥(((planeSlitGluing.q : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
        (interiorSliceChart R t).target)) := by
  classical
  let φ := interiorSliceChart R t
  have htarget : IsOpen φ.target := φ.open_target
  let Gtarget : CutGluing ↥φ.target
      (↥((planeSlitGluing.q : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹' φ.target)) :=
    CutGluing.restrict planeSlitGluing φ.target htarget
  exact Gtarget.transportHomeomorph φ.toHomeomorphSourceTarget.symm


universe u v w

section OpenCover

variable {Z : Type u} [TopologicalSpace Z] {ι : Type v}
variable (U : ι → Set Z) (Y : ι → Type w) [∀ i, TopologicalSpace (Y i)]
variable (G : ∀ i, CutGluing (U i) (Y i))

/-- The source of the glued space: the sigma of the local cut spaces. -/
abbrev GlueSource : Type (max v w) := Σ i, Y i

/-- The overlap of local cut space `i` over `U j` (inside `Y i`). -/
abbrev Overlap (i j : ι) : Type w :=
  { y : Y i // ((G i).q y : Z) ∈ U j }

/-- The quotient map `GlueSource → Z`. -/
def glueQ (p : GlueSource Y) : Z := ((G p.1).q p.2 : Z)

/-- The base relation: points over an overlap are identified by the overlap homeomorphism. -/
def GlueBaseRel
    (hq : ∀ i j : ι, Overlap U Y G i j ≃ₜ Overlap U Y G j i)
    (a b : GlueSource Y) : Prop :=
  ∃ (i j : ι) (y : Overlap U Y G i j),
    a = ⟨i, y.val⟩ ∧ b = ⟨j, (hq i j y).val⟩

/-- **Open-cover gluing of `CutGluing`s** (global closed boundary `S`).  No finiteness or local
finiteness is needed for the `CutGluing` fields. -/
theorem exists_cutGluing_of_openCover
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z : Z, ∃ i, z ∈ U i)
    (hq : ∀ i j : ι, Overlap U Y G i j ≃ₜ Overlap U Y G j i)
    (hq_comm : ∀ (i j : ι) (y : Overlap U Y G i j),
      ((G j).q (hq i j y).val : Z) = ((G i).q y.val : Z))
    (S : Set Z) (hS : IsClosed S)
    (hB : ∀ i, (G i).B = (G i).q ⁻¹' ((Subtype.val : U i → Z) ⁻¹' S)) :
    ∃ (Y' : Type (max v w)) (_ : TopologicalSpace Y'), Nonempty (CutGluing Z Y') := by
  classical
  let R : GlueSource Y → GlueSource Y → Prop := GlueBaseRel U Y G hq
  let Yq := Quotient (Relation.EqvGen.setoid R)
  let π : GlueSource Y → Yq := Quotient.mk' (s := Relation.EqvGen.setoid R)
  have hqsrc_cont : Continuous (glueQ U Y G) := by
    apply continuous_sigma
    intro i
    exact continuous_subtypeVal.comp (G i).q.continuous
  have hqsrc_const : ∀ a b : GlueSource Y, Relation.EqvGen R a b →
      glueQ U Y G a = glueQ U Y G b := by
    intro a b h
    induction h with
    | rel a b hrel =>
        rcases hrel with ⟨i, j, y, rfl, rfl⟩
        simpa [glueQ] using (hq_comm i j y).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let qglue : Yq → Z := Quotient.lift (glueQ U Y G) hqsrc_const
  have hqglue_cont : Continuous qglue := hqsrc_cont.quotient_lift hqsrc_const
  have hqsrc_quot : IsQuotientMap (glueQ U Y G) := by
    rw [isQuotientMap_iff]
    constructor
    · refine IsCoinducing.of_isOpen_preimage_iff_isOpen ?_
      intro s
      constructor
      · intro hs
        have hUi : ∀ i, IsOpen (s ∩ U i) := by
          intro i
          have hEq0 : (glueQ U Y G ∘ Sigma.mk i) ⁻¹' s =
              (G i).q ⁻¹' ((Subtype.val : U i → Z) ⁻¹' s) := by
            ext y
            rfl
          have hpre : IsOpen ((G i).q ⁻¹' ((Subtype.val : U i → Z) ⁻¹' s)) := by
            rw [← hEq0]
            exact hs.preimage (continuous_sigmaMk (i := i))
          have hV : IsOpen ((Subtype.val : U i → Z) ⁻¹' s) :=
            ((G i).isQuotientMap_q.isCoinducing.isOpen_preimage).mp hpre
          rw [isOpen_induced_iff] at hV
          obtain ⟨W, hW, hWV⟩ := hV
          have hEq : s ∩ U i = W ∩ U i := by
            ext z
            constructor
            · rintro ⟨hzS, hzU⟩
              have hzV : (⟨z, hzU⟩ : U i) ∈ (Subtype.val : U i → Z) ⁻¹' s := hzS
              rw [← hWV] at hzV
              exact ⟨hzV, hzU⟩
            · rintro ⟨hzW, hzU⟩
              have hzV : (⟨z, hzU⟩ : U i) ∈ (Subtype.val : U i → Z) ⁻¹' s := by
                rw [← hWV]
                exact hzW
              exact ⟨hzV, hzU⟩
          rw [hEq]
          exact hW.inter (hU i)
        have hs_eq : s = ⋃ i, s ∩ U i := by
          ext z
          constructor
          · intro hz
            obtain ⟨i, hi⟩ := hcover z
            exact mem_iUnion.mpr ⟨i, hz, hi⟩
          · intro hz
            rcases mem_iUnion.mp hz with ⟨i, hzS, _⟩
            exact hzS
        rw [hs_eq]
        exact isOpen_iUnion hUi
      · intro hs
        exact hs.preimage hqsrc_cont
    · intro z
      obtain ⟨i, hi⟩ := hcover z
      obtain ⟨y, hy⟩ := (G i).isQuotientMap_q.surjective ⟨z, hi⟩
      refine ⟨⟨i, y⟩, ?_⟩
      change (G i).q y = ⟨z, hi⟩ at hy
      simp [glueQ, hy]
  have hπ_quot : IsQuotientMap π := isQuotientMap_quotient_mk'
  have hqglue_quot : IsQuotientMap qglue := by
    have hcomp : qglue ∘ π = glueQ U Y G := by
      funext a
      rfl
    exact IsQuotientMap.of_comp_isQuotientMap hπ_quot (by rw [hcomp]; exact hqsrc_quot)
  refine ⟨Yq, inferInstance, ⟨?_⟩⟩
  refine
    { q := ⟨qglue, hqglue_cont⟩
      isQuotientMap_q := hqglue_quot
      B := qglue ⁻¹' S
      isClosed_B := hS.preimage hqglue_cont
      preimage_image_B_subset := ?_
      injOn_compl_B := ?_ }
  · intro y hy
    change qglue y ∈ qglue '' (qglue ⁻¹' S) at hy
    rw [Set.mem_image] at hy
    obtain ⟨y0, hy0, hq0⟩ := hy
    change qglue y0 ∈ S at hy0
    change qglue y ∈ S
    rw [← hq0]
    exact hy0
  · intro y1 hy1 y2 hy2 hqeq
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective (s := Relation.EqvGen.setoid R) y1
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective (s := Relation.EqvGen.setoid R) y2
    change qglue (π a) = qglue (π b) at hqeq
    have hqab : glueQ U Y G a = glueQ U Y G b := hqeq
    rcases a with ⟨i, yi⟩
    rcases b with ⟨j, yj⟩
    have hqval : ((G i).q yi : Z) = ((G j).q yj : Z) := hqab
    have _hxiU : ((G i).q yi : Z) ∈ U i := ((G i).q yi).property
    have hxjU : ((G j).q yj : Z) ∈ U j := ((G j).q yj).property
    have hxij : ((G i).q yi : Z) ∈ U j := by rw [hqval]; exact hxjU
    have hxnotS : ((G i).q yi : Z) ∉ S := by
      intro hxS
      apply hy1
      change qglue (π ⟨i, yi⟩) ∈ S
      change ((G i).q yi : Z) ∈ S
      exact hxS
    have hxnotSj : ((G j).q yj : Z) ∉ S := by
      intro hxS
      apply hy2
      change qglue (π ⟨j, yj⟩) ∈ S
      change ((G j).q yj : Z) ∈ S
      exact hxS
    let yi' : Overlap U Y G i j := ⟨yi, hxij⟩
    have hyj_notB : yj ∉ (G j).B := by
      rw [hB j]
      intro hmem
      exact hxnotSj hmem
    have hhy_notB : (hq i j yi').val ∉ (G j).B := by
      rw [hB j]
      intro hmem
      have hxS : ((G j).q (hq i j yi').val : Z) ∈ S := hmem
      rw [hq_comm i j yi'] at hxS
      exact hxnotS hxS
    have hhy_eq : (hq i j yi').val = yj := by
      have hqeqj : ((G j).q (hq i j yi').val : Z) = ((G j).q yj : Z) :=
        (hq_comm i j yi').trans hqval
      apply (G j).injOn_compl_B (by exact hhy_notB) (by exact hyj_notB)
      exact Subtype.ext hqeqj
    have hrel : R ⟨i, yi⟩ ⟨j, yj⟩ := by
      refine ⟨i, j, yi', rfl, ?_⟩
      exact Sigma.ext rfl (heq_of_eq hhy_eq.symm)
    exact Quotient.sound (Relation.EqvGen.rel _ _ hrel)

end OpenCover

section TameBoundaryRayCut

variable {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}

/-! ### A good base chart -/

/-- The base half-plane chart target cut off at longitudinal coordinate `δ`. -/
@[expose]
def baseTargetCut (δ : ℝ) : Set HalfPlaneModel :=
  {q : HalfPlaneModel | q.val.1 < δ}

lemma isOpen_baseTargetCut (δ : ℝ) : IsOpen (baseTargetCut δ) := by
  have hcont : Continuous fun q : HalfPlaneModel => q.val.1 :=
    continuous_fst.comp continuous_subtypeVal
  exact isOpen_Iio.preimage hcont

lemma exists_base_delta (R : TameBoundaryRay Z bd p) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1), t < δ →
      R.ray.rho ⟨t, ⟨ht0, ht1⟩⟩ ∈ (baseHalfStripChart R).source := by
  classical
  let φ := baseHalfStripChart R
  have hpsrc : p ∈ φ.source := (Classical.choose_spec R.base_halfstrip).1
  have h0mem : (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈
      R.ray.rho ⁻¹' φ.source := by
    change R.ray.rho ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ ∈ φ.source
    rw [R.ray.rho_zero]
    exact hpsrc
  have hopen : IsOpen (R.ray.rho ⁻¹' φ.source) :=
    φ.open_source.preimage R.ray.continuous_rho
  obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp hopen
  have h0O : (0 : ℝ) ∈ O := by
    have : (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈
        (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) ⁻¹' O := by
      rw [hOeq]
      exact h0mem
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hOopen.mem_nhds h0O)
  refine ⟨min (ε / 2) (1 / 2), by positivity, by
    have := min_le_right (ε / 2) (1 / 2); linarith, fun t ht0 ht1 htd => ?_⟩
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hdist : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    have hle : t < ε / 2 := lt_of_lt_of_le htd (min_le_left (ε / 2) (1 / 2))
    linarith
  have htO : t ∈ O := hball (by simpa [Metric.mem_ball] using hdist)
  have htmem : (⟨t, htI⟩ : ↥(Ico (0 : ℝ) 1)) ∈
      (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) ⁻¹' O := htO
  rw [hOeq] at htmem
  exact htmem

noncomputable def baseDelta (R : TameBoundaryRay Z bd p) : ℝ :=
  Classical.choose (exists_base_delta R)

lemma baseDelta_pos (R : TameBoundaryRay Z bd p) : 0 < baseDelta R :=
  (Classical.choose_spec (exists_base_delta R)).1

lemma baseDelta_lt_one (R : TameBoundaryRay Z bd p) : baseDelta R < 1 :=
  (Classical.choose_spec (exists_base_delta R)).2.1

lemma baseDelta_mem_source (R : TameBoundaryRay Z bd p) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (htd : t < baseDelta R) :
    R.ray.rho ⟨t, ⟨ht0, ht1⟩⟩ ∈
      (baseHalfStripChart R).source :=
  (Classical.choose_spec (exists_base_delta R)).2.2 t ht0 ht1 htd

/-- The base chart with its source shrunk to a small half-strip around the basepoint, so that the
slice locus `{y = 0}` is exactly the ray and the boundary is `{x = 0}`. -/
noncomputable def goodBaseChart (R : TameBoundaryRay Z bd p) :
    OpenPartialHomeomorph Z HalfPlaneModel :=
  let φ := baseHalfStripChart R
  let s := φ.source ∩ φ ⁻¹' baseTargetCut (baseDelta R)
  φ.restrOpen s (φ.continuousOn.isOpen_inter_preimage φ.open_source
    (isOpen_baseTargetCut (baseDelta R)))

lemma goodBaseChart_coe (R : TameBoundaryRay Z bd p) :
    ⇑(goodBaseChart R) = ⇑(baseHalfStripChart R) := by
  simp [goodBaseChart]

lemma goodBaseChart_source (R : TameBoundaryRay Z bd p) :
    (goodBaseChart R).source =
      (baseHalfStripChart R).source ∩
        (baseHalfStripChart R) ⁻¹' baseTargetCut (baseDelta R) := by
  simp [goodBaseChart]

lemma goodBaseChart_target_subset (R : TameBoundaryRay Z bd p) :
    (goodBaseChart R).target ⊆ baseTargetCut (baseDelta R) := by
  intro q hq
  let z := (goodBaseChart R).symm q
  have hz : z ∈ (goodBaseChart R).source := (goodBaseChart R).map_target hq
  have hz' : z ∈ (baseHalfStripChart R).source ∩
      (baseHalfStripChart R) ⁻¹' baseTargetCut (baseDelta R) := by
    simpa [goodBaseChart_source R] using hz
  have hval : (goodBaseChart R) z = (baseHalfStripChart R) z := by
    rw [goodBaseChart_coe]
  have hqeq : (goodBaseChart R) z = q := (goodBaseChart R).right_inv hq
  have h2 : ((goodBaseChart R) z).val.1 < baseDelta R := by
    rw [hval]
    exact hz'.2
  rw [hqeq] at h2
  exact h2

lemma goodBaseChart_p_mem (R : TameBoundaryRay Z bd p) :
    p ∈ (goodBaseChart R).source := by
  have hspec := Classical.choose_spec R.base_halfstrip
  have hps : p ∈ (baseHalfStripChart R).source := by
    have h := hspec.1
    simpa [baseHalfStripChart] using h
  rw [goodBaseChart_source]
  refine ⟨hps, ?_⟩
  have hps0 : R.ray.rho ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ ∈ (baseHalfStripChart R).source := by
    rw [R.ray.rho_zero]
    exact hps
  have hcoord := hspec.2.2 ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ hps0
  have h0 : ((baseHalfStripChart R) p).val.1 = 0 := by
    have h : ((baseHalfStripChart R) (R.ray.rho ⟨0, ⟨le_rfl, zero_lt_one⟩⟩)).val.1 = (0 : ℝ) := by
      simpa [baseHalfStripChart] using hcoord.1
    rw [R.ray.rho_zero] at h
    exact h
  change ((baseHalfStripChart R) p).val.1 < baseDelta R
  rw [h0]
  exact baseDelta_pos R

lemma goodBaseChart_mem_ray_iff (R : TameBoundaryRay Z bd p) {z : Z}
    (hz : z ∈ (goodBaseChart R).source) :
    z ∈ range R.ray.rho ↔ ((goodBaseChart R z).val).2 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    have hz' : R.ray.rho t ∈ (baseHalfStripChart R).source := by
      have h := hz
      rw [goodBaseChart_source] at h
      exact h.1
    have hcoord := (Classical.choose_spec R.base_halfstrip).2.2 t hz'
    have h2 : ((baseHalfStripChart R) (R.ray.rho t)).val.2 = 0 := by
      simpa [baseHalfStripChart] using hcoord.2
    rw [goodBaseChart_coe]
    exact h2
  · intro h
    have hz' : z ∈ (baseHalfStripChart R).source ∩
        (baseHalfStripChart R) ⁻¹' baseTargetCut (baseDelta R) := by
      simpa [goodBaseChart_source R] using hz
    let x := ((baseHalfStripChart R) z).val.1
    have hx0 : 0 ≤ x := ((baseHalfStripChart R) z).property
    have hxd : x < baseDelta R := hz'.2
    have hz2 : ((baseHalfStripChart R) z).val.2 = 0 := by
      have h' := h
      rw [goodBaseChart_coe] at h'
      exact h'
    have hxlt1 : x < 1 := lt_trans hxd (baseDelta_lt_one R)
    let xI : ↥(Ico (0 : ℝ) 1) := ⟨x, ⟨hx0, hxlt1⟩⟩
    have hrho_mem : R.ray.rho xI ∈ (baseHalfStripChart R).source :=
      baseDelta_mem_source R hx0 hxlt1 hxd
    have hcoord := (Classical.choose_spec R.base_halfstrip).2.2 xI hrho_mem
    have hc1 : ((baseHalfStripChart R) (R.ray.rho xI)).val.1 = x := by
      simpa [baseHalfStripChart, xI] using hcoord.1
    have hc2 : ((baseHalfStripChart R) (R.ray.rho xI)).val.2 = 0 := by
      simpa [baseHalfStripChart] using hcoord.2
    have hval : (baseHalfStripChart R) z =
        (baseHalfStripChart R) (R.ray.rho xI) := by
      apply Subtype.ext
      apply Prod.ext
      · show ((baseHalfStripChart R) z).val.1 =
            ((baseHalfStripChart R) (R.ray.rho xI)).val.1
        rw [hc1]
      · show ((baseHalfStripChart R) z).val.2 =
            ((baseHalfStripChart R) (R.ray.rho xI)).val.2
        rw [hc2]
        exact hz2
    have hinj := (baseHalfStripChart R).injOn hz'.1 hrho_mem hval
    exact ⟨xI, hinj.symm⟩

lemma goodBaseChart_mem_bd_iff (R : TameBoundaryRay Z bd p) {z : Z}
    (hz : z ∈ (goodBaseChart R).source) :
    z ∈ bd ↔ ((goodBaseChart R z).val).1 = 0 := by
  have hz' : z ∈ (baseHalfStripChart R).source := by
    have h := hz
    rw [goodBaseChart_source] at h
    exact h.1
  have h := (Classical.choose_spec R.base_halfstrip).2.1 z hz'
  rw [goodBaseChart_coe]
  simpa [baseHalfStripChart] using h

lemma goodBaseChart_ray_coord (R : TameBoundaryRay Z bd p) (t : ↥(Ico (0 : ℝ) 1))
    (ht : R.ray.rho t ∈ (goodBaseChart R).source) :
    ((goodBaseChart R (R.ray.rho t)).val).1 = (t : ℝ) ∧
      ((goodBaseChart R (R.ray.rho t)).val).2 = 0 := by
  have ht' : R.ray.rho t ∈ (baseHalfStripChart R).source := by
    have h := ht
    rw [goodBaseChart_source] at h
    exact h.1
  have h := (Classical.choose_spec R.base_halfstrip).2.2 t ht'
  rw [goodBaseChart_coe]
  simpa [baseHalfStripChart] using h
end TameBoundaryRayCut

section TameBoundaryRayCut2

open scoped unitInterval OnePoint

variable {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}

/-- The ray of a tame boundary ray is closed (using weak local compactness of the ambient
space, which holds for closed branches of a locally compact surface). -/
lemma isClosed_range_ray [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) :
    IsClosed (range R.ray.rho) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨K, hKcompact, hKnhds⟩ := exists_compact_mem_nhds x
  obtain ⟨R0, hR0, hesc⟩ := R.ray.escapes K hKcompact
  -- Parameterized compact subarc from `0` to `R0`.
  let f : ↥(Icc (0 : ℝ) R0) → Z := fun t =>
    R.ray.rho ⟨t.val, ⟨t.property.1, lt_of_le_of_lt t.property.2 hR0⟩⟩
  have hfcont : Continuous f := by
    refine R.ray.continuous_rho.comp ?_
    exact Continuous.subtype_mk continuous_subtypeVal
      (fun t => ⟨t.property.1, lt_of_le_of_lt t.property.2 hR0⟩)
  have hfcompact : IsCompact (range f) := isCompact_range hfcont
  have hfclosed : IsClosed (range f) := hfcompact.isClosed
  have hsub : range R.ray.rho ∩ K ⊆ range f := by
    rintro z ⟨⟨t, rfl⟩, hzK⟩
    have htle : (t : ℝ) ≤ R0 := by
      by_contra hgt
      have hlt : R0 < (t : ℝ) := lt_of_not_ge hgt
      exact hesc t hlt hzK
    refine ⟨⟨(t : ℝ), ⟨t.property.1, htle⟩⟩, ?_⟩
    change R.ray.rho ⟨(t : ℝ), ⟨t.property.1, lt_of_le_of_lt htle hR0⟩⟩ = R.ray.rho t
    rfl
  have hxcl : x ∈ closure (range R.ray.rho ∩ K) := by
    rw [mem_closure_iff] at hx ⊢
    intro o ho hxo
    obtain ⟨V, hVK, hVopen, hxV⟩ := mem_nhds_iff.mp hKnhds
    obtain ⟨y, ⟨hyo, hyV⟩, hyA⟩ := hx (o ∩ V) (ho.inter hVopen) ⟨hxo, hxV⟩
    exact ⟨y, hyo, hyA, hVK hyV⟩
  have hxrange : x ∈ range f := by
    apply (closure_minimal hsub hfclosed) hxcl
  rcases hxrange with ⟨t, ht⟩
  exact ⟨⟨(t : ℝ), ⟨t.property.1, lt_of_le_of_lt t.property.2 hR0⟩⟩, ht⟩

/-- The global cut boundary locus: the ray together with the original boundary. -/
def cutS (R : TameBoundaryRay Z bd p) : Set Z := range R.ray.rho ∪ bd

lemma isClosed_cutS [T2Space Z] [WeaklyLocallyCompactSpace Z] (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsClosed (cutS R) :=
  (isClosed_range_ray R).union hbd

/-- The interior chart at `t ∈ (0,1)`, shrunk to avoid the original boundary `bd`. -/
noncomputable def interiorChart (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : OpenPartialHomeomorph Z (ℝ × ℝ) :=
  (interiorSliceChart R t).restrOpen bdᶜ hbd.isOpen_compl

lemma interiorChart_coe (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    ⇑(interiorChart R hbd t) = ⇑(interiorSliceChart R t) := by
  simp [interiorChart]

lemma interiorChart_source (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    (interiorChart R hbd t).source = (interiorSliceChart R t).source ∩ bdᶜ := by
  simp [interiorChart]

lemma interiorSliceChart_isSliceChart (R : TameBoundaryRay Z bd p)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    IsSliceChart (interiorSliceChart R t) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
      (range R.ray.rho) :=
  (Classical.choose_spec (R.ray.interior_flat t)).2

lemma interiorChart_mem_ray_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) {z : Z} (hz : z ∈ (interiorChart R hbd t).source) :
    z ∈ range R.ray.rho ↔ (interiorChart R hbd t z).2 = 0 := by
  have hz' : z ∈ (interiorSliceChart R t).source := by
    have h := hz
    rw [interiorChart_source] at h
    exact h.1
  have hslice := (isSliceChart_iff.mp (interiorSliceChart_isSliceChart R t) z hz')
  constructor
  · intro hmem
    have hmem2 : (interiorSliceChart R t z) ∈ (univ : Set ℝ) ×ˢ ({0} : Set ℝ) :=
      hslice.mp hmem
    have h2 : (interiorSliceChart R t z).2 = 0 := hmem2.2
    rw [interiorChart_coe]
    exact h2
  · intro h
    have h2 : (interiorSliceChart R t z).2 = 0 := by
      have h' := h
      rw [interiorChart_coe] at h'
      exact h'
    apply hslice.mpr
    exact ⟨mem_univ _, h2⟩

lemma interiorChart_mem_source_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) {z : Z} :
    z ∈ (interiorChart R hbd t).source ↔
      z ∈ (interiorSliceChart R t).source ∧ z ∉ bd := by
  rw [interiorChart_source]
  simp [Set.mem_compl_iff]

lemma interiorChart_ray_mem (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    R.ray.rho ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈
      (interiorChart R hbd t).source := by
  rw [interiorChart_mem_source_iff]
  constructor
  · exact interiorSliceChart_mem_source R t
  · have htne : (t : ℝ) ≠ 0 := ne_of_gt t.property.1
    have hmem := R.boundary ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ htne
    exact hmem

lemma interiorChart_avoid_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) {z : Z} (hz : z ∈ (interiorChart R hbd t).source) :
    z ∉ bd := by
  have h := hz
  rw [interiorChart_source] at h
  exact h.2

/-- The local two-sided cut gluing over the interior chart at `t`. -/
@[expose] noncomputable def interiorLocalCut (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    CutGluing ↥((interiorChart R hbd t).source)
      ↥(((planeSlitGluing.q : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
        (interiorChart R hbd t).target)) :=
  (CutGluing.restrict planeSlitGluing (interiorChart R hbd t).target
      (interiorChart R hbd t).open_target).transportHomeomorph
    (interiorChart R hbd t).toHomeomorphSourceTarget.symm

/-- The local cut gluing over the base chart. -/
@[expose] noncomputable def baseLocalCut (R : TameBoundaryRay Z bd p) :
    CutGluing ↥((goodBaseChart R).source)
      ↥(((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹'
        (goodBaseChart R).target)) :=
  (CutGluing.restrict baseLocalCutGluing (goodBaseChart R).target
      (goodBaseChart R).open_target).transportHomeomorph
    (goodBaseChart R).toHomeomorphSourceTarget.symm

end TameBoundaryRayCut2
section TameBoundaryRayCover

open scoped unitInterval OnePoint

variable {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}

namespace CutGluing

/-- Replace the cut boundary of a gluing by `q⁻¹ S` for a closed `S` containing the old boundary
image.  This only enlarges `B`; the quotient map and the injectivity away from `B` are inherited. -/
@[expose] noncomputable def replaceB {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : CutGluing X Y) (S : Set X) (hS : IsClosed S)
    (hsub : G.B ⊆ (G.q : Y → X) ⁻¹' S) : CutGluing X Y where
  q := G.q
  isQuotientMap_q := G.isQuotientMap_q
  B := (G.q : Y → X) ⁻¹' S
  isClosed_B := hS.preimage G.q.continuous
  preimage_image_B_subset := by
    intro y hy
    rw [Set.mem_preimage] at hy
    obtain ⟨y0, hy0, hEq⟩ := hy
    have hy0S : (G.q : Y → X) y0 ∈ S := hy0
    change (G.q : Y → X) y ∈ S
    rw [← hEq]
    exact hy0S
  injOn_compl_B := by
    intro y1 hy1 y2 hy2 hq
    exact G.injOn_compl_B (fun h => hy1 (hsub h)) (fun h => hy2 (hsub h)) hq

end CutGluing

/-! ### Overlap descriptions of the local models -/

lemma planeSlitMap_snd_eq_bankCoord
    (y : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) :
    (planeSlitMap y).2 = planeSlitBankCoord y := by
  cases y with
  | inl q => rfl
  | inr q => rfl

lemma baseLocalCut_q_apply (R : TameBoundaryRay Z bd p)
    (y : ↥(((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹'
      (goodBaseChart R).target))) :
    (((baseLocalCut R).q y : ↥(goodBaseChart R).source) : Z) =
      (goodBaseChart R).symm (baseLocalCutGluing.q y.val) := rfl

lemma baseLocalCut_mem_B_iff (R : TameBoundaryRay Z bd p)
    (y : ↥(((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹'
      (goodBaseChart R).target))) :
    y ∈ (baseLocalCut R).B ↔ baseLocalCutGluing.q y.val ∈ baseRayH ∪ baseBdH := by
  rfl

lemma baseLocalCut_B_subset (R : TameBoundaryRay Z bd p) :
    (baseLocalCut R).B ⊆ (baseLocalCut R).q ⁻¹'
      ((Subtype.val : ↥(goodBaseChart R).source → Z) ⁻¹' cutS R) := by
  intro y hy
  rw [Set.mem_preimage, Set.mem_preimage]
  have hB := (baseLocalCut_mem_B_iff R y).mp hy
  have hq := baseLocalCut_q_apply R y
  change (((baseLocalCut R).q y : ↥(goodBaseChart R).source) : Z) ∈ cutS R
  rw [hq]
  set q0 : HalfPlaneModel := baseLocalCutGluing.q y.val
  have hq0target : q0 ∈ (goodBaseChart R).target := y.property
  have hmem_source : (goodBaseChart R).symm q0 ∈ (goodBaseChart R).source :=
    (goodBaseChart R).map_target hq0target
  have hchart : (goodBaseChart R) ((goodBaseChart R).symm q0) = q0 :=
    (goodBaseChart R).right_inv hq0target
  rcases hB with hray | hbdmem
  · have hmemR : (goodBaseChart R).symm q0 ∈ range R.ray.rho := by
      rw [goodBaseChart_mem_ray_iff R hmem_source]
      have h2 : ((goodBaseChart R) ((goodBaseChart R).symm q0)).val.2 = 0 := by
        rw [hchart]
        exact hray
      exact h2
    exact Or.inl hmemR
  · have hmemBd : (goodBaseChart R).symm q0 ∈ bd := by
      rw [goodBaseChart_mem_bd_iff R hmem_source]
      have h1 : ((goodBaseChart R) ((goodBaseChart R).symm q0)).val.1 = 0 := by
        rw [hchart]
        exact hbdmem
      exact h1
    exact Or.inr hmemBd

lemma interiorLocalCut_q_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1))
    (y : ↥(((planeSlitGluing.q : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
      (interiorChart R hbd t).target))) :
    (((interiorLocalCut R hbd t).q y : ↥(interiorChart R hbd t).source) : Z) =
      (interiorChart R hbd t).symm (planeSlitMap y.val) := rfl

lemma interiorLocalCut_mem_B_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1))
    (y : ↥(((planeSlitGluing.q : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
      (interiorChart R hbd t).target))) :
    y ∈ (interiorLocalCut R hbd t).B ↔ planeSlitBankCoord y.val = 0 := by
  rfl

lemma interiorLocalCut_B_subset (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    (interiorLocalCut R hbd t).B ⊆ (interiorLocalCut R hbd t).q ⁻¹'
      ((Subtype.val : ↥(interiorChart R hbd t).source → Z) ⁻¹' cutS R) := by
  intro y hy
  rw [Set.mem_preimage, Set.mem_preimage]
  rw [interiorLocalCut_q_apply R hbd t y]
  have hB : planeSlitBankCoord y.val = 0 := (interiorLocalCut_mem_B_iff R hbd t y).mp hy
  have hq0target : planeSlitMap y.val ∈ (interiorChart R hbd t).target := y.property
  have hmem_source : (interiorChart R hbd t).symm (planeSlitMap y.val) ∈
      (interiorChart R hbd t).source :=
    (interiorChart R hbd t).map_target hq0target
  have hchart : (interiorChart R hbd t) ((interiorChart R hbd t).symm (planeSlitMap y.val)) =
      planeSlitMap y.val :=
    (interiorChart R hbd t).right_inv hq0target
  have hmemR : (interiorChart R hbd t).symm (planeSlitMap y.val) ∈ range R.ray.rho := by
    rw [interiorChart_mem_ray_iff R hbd t hmem_source]
    have h2 : ((interiorChart R hbd t) ((interiorChart R hbd t).symm (planeSlitMap y.val))).2 = 0 := by
      rw [hchart, planeSlitMap_snd_eq_bankCoord]
      exact hB
    exact h2
  exact Or.inl hmemR

/-! ### The cover of `Z` by the tail, the base chart and the interior charts -/

/-- Index type of the cover: `none` is the tail `Z \ ray`, `some none` is the base chart and
`some (some t)` is the interior chart at `t ∈ (0,1)`. -/
abbrev CutIndex : Type := Option (Option ↥(Ioo (0 : ℝ) 1))

/-- The open cover of `Z` associated with a tame boundary ray. -/
@[expose] def cutCover (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : CutIndex → Set Z
  | none => (range R.ray.rho)ᶜ
  | some none => (goodBaseChart R).source
  | some (some t) => (interiorChart R hbd t).source

/-- The local cut spaces over the cover. -/
@[expose] def cutY (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : CutIndex → Type
  | none => ↥((range R.ray.rho)ᶜ)
  | some none => ↥(((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹'
      (goodBaseChart R).target))
  | some (some t) => ↥(((planeSlitGluing.q :
      (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
        (interiorChart R hbd t).target))

/-- The identity cut gluing on the tail `Z \ ray`. -/
@[expose] noncomputable def tailCutGluing [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    CutGluing ↥((range R.ray.rho)ᶜ) ↥((range R.ray.rho)ᶜ) where
  q := ⟨id, continuous_id⟩
  isQuotientMap_q := by
    simpa using (IsQuotientMap.id :
      IsQuotientMap (id : ↥((range R.ray.rho)ᶜ) → ↥((range R.ray.rho)ᶜ)))
  B := (Subtype.val : ↥((range R.ray.rho)ᶜ) → Z) ⁻¹' cutS R
  isClosed_B := (isClosed_cutS R hbd).preimage continuous_subtypeVal
  preimage_image_B_subset := by
    intro y hy
    rw [Set.mem_preimage] at hy
    obtain ⟨y0, hy0, hEq⟩ := hy
    have hEq' : y0 = y := hEq
    change y ∈ (Subtype.val : ↥((range R.ray.rho)ᶜ) → Z) ⁻¹' cutS R
    rw [← hEq']
    exact hy0
  injOn_compl_B := by
    intro y1 _ y2 _ hq
    exact hq

instance cutYTopology (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ i, TopologicalSpace (cutY R hbd i)
  | none => show TopologicalSpace ↥((range R.ray.rho)ᶜ) from inferInstance
  | some none => show TopologicalSpace ↥(((baseLocalCutGluing.q :
      (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹' (goodBaseChart R).target)) from inferInstance
  | some (some t) => show TopologicalSpace ↥(((planeSlitGluing.q :
      (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
        (interiorChart R hbd t).target)) from inferInstance

/-- The local cut gluings over the cover, with cut boundary `q⁻¹(cutS R)`. -/
@[expose] noncomputable def cutGluing [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ i, CutGluing (cutCover R hbd i) (cutY R hbd i)
  | none => tailCutGluing R hbd
  | some none => CutGluing.replaceB (baseLocalCut R)
      ((Subtype.val : ↥(goodBaseChart R).source → Z) ⁻¹' cutS R)
      ((isClosed_cutS R hbd).preimage continuous_subtypeVal)
      (baseLocalCut_B_subset R)
  | some (some t) => CutGluing.replaceB (interiorLocalCut R hbd t)
      ((Subtype.val : ↥(interiorChart R hbd t).source → Z) ⁻¹' cutS R)
      ((isClosed_cutS R hbd).preimage continuous_subtypeVal)
      (interiorLocalCut_B_subset R hbd t)

lemma isOpen_cutCover [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ i, IsOpen (cutCover R hbd i)
  | none => (isClosed_range_ray R).isOpen_compl
  | some none => (goodBaseChart R).open_source
  | some (some t) => (interiorChart R hbd t).open_source

lemma cutCover_covers [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ z : Z, ∃ i, z ∈ cutCover R hbd i := by
  intro z
  by_cases hzR : z ∈ range R.ray.rho
  · rcases hzR with ⟨t, rfl⟩
    by_cases ht0 : (t : ℝ) = 0
    · have hz_eq : R.ray.rho t = p := by
        have ht : t = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) := Subtype.ext ht0
        rw [ht]
        exact R.ray.rho_zero
      refine ⟨some none, ?_⟩
      change R.ray.rho t ∈ (goodBaseChart R).source
      rw [hz_eq]
      exact goodBaseChart_p_mem R
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      have htlt1 : (t : ℝ) < 1 := t.property.2
      let tI : ↥(Ioo (0 : ℝ) 1) := ⟨t.val, ⟨htpos, htlt1⟩⟩
      refine ⟨some (some tI), ?_⟩
      change R.ray.rho t ∈ (interiorChart R hbd tI).source
      have hrho : R.ray.rho t =
          R.ray.rho ⟨tI.val, ⟨le_of_lt tI.property.1, tI.property.2⟩⟩ := rfl
      rw [hrho]
      exact interiorChart_ray_mem R hbd tI
  · exact ⟨none, hzR⟩

/-- **Reduction of the global `CutGluing` for a tame boundary ray to the overlap homeomorphisms
between the local cut models.**  The cover, the local quotient maps and the boundary locus are
constructed here; the only hypotheses are the overlap identifications over chart intersections
and their compatibility with the folding maps. -/
theorem exists_cutGluing_of_tameBoundaryRay [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hq : ∀ i j : CutIndex,
      Overlap (cutCover R hbd) (cutY R hbd) (cutGluing R hbd) i j ≃ₜ
        Overlap (cutCover R hbd) (cutY R hbd) (cutGluing R hbd) j i)
    (hq_comm : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (cutGluing R hbd) i j),
      (((cutGluing R hbd) j).q (hq i j y).val : Z) =
        (((cutGluing R hbd) i).q y.val : Z)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y'), Nonempty (CutGluing Z Y') := by
  classical
  refine exists_cutGluing_of_openCover.{0, 0, 0} (U := cutCover R hbd) (Y := cutY R hbd)
    (G := cutGluing R hbd) (isOpen_cutCover R hbd) (cutCover_covers R hbd)
    hq hq_comm (cutS R) (isClosed_cutS R hbd) ?_
  intro i
  cases i with
  | none => rfl
  | some j =>
      cases j with
      | none => rfl
      | some t => rfl

/-! ### What remains for the global true cut space

`exists_cutGluing_of_tameBoundaryRay` reduces the global `CutGluing` to the overlap
homeomorphisms `hq` (and their compatibility `hq_comm` with the folding maps).  For the three
families of charts in `cutCover` the remaining geometric input is:

* **interior/interior** (`t, s ∈ (0,1)`): let `U = (interiorChart R hbd t).source ∩
  (interiorChart R hbd s).source`, `U_t = interiorChart R hbd t '' U`,
  `U_s = interiorChart R hbd s '' U`, and let `e = interiorChart s ∘ (interiorChart t)⁻¹` on the
  overlap.  Since both charts are slice charts, `e` maps `{y = 0}` to `{y = 0}` (and the ray to
  the ray).  The required homeomorphism is the lift of `e` to the plane slit models
  `planeSlitMap ⁻¹' U_t ≃ₜ planeSlitMap ⁻¹' U_s` over `U`, mapping the upper/lower bank over a
  ray point to the bank on the side where `e` maps the upper half-plane (this sign is locally
  constant along the ray overlap).
* **base/interior**: the same lift after identifying the base model `(↥Qup ⊕ ↥Qdown)` over
  `x > 0` with the plane slit model over `{x > 0}`; the transition
  `interiorChart t ∘ (goodBaseChart)⁻¹` maps the ray `{y = 0}` to the ray.
* **tail/anything**: canonical, via the unique preimage of `q` off the ray.
* same-chart pairs: the identity.

The two genuinely missing topological lemmas are therefore the slit-model lift lemmas
(continuity at the two banks, using local constancy of the side sign along the ray overlap).
After `hq` is supplied, the assembled quotient `Y'` is a `CutGluing`, but not yet a
`CutPresentation`: one still needs `NormalSpace Y'` (e.g. via the local Euclidean/half-plane
chart atlas and second countability/Hausdorffness of the glued quotient) and the boundary
coordinate `theta : C(G.B, I)` together with a `BoundaryLoopWithBasepoint` (or
`BoundaryLoopSection`) whose boundary limits agree with the two bank values.
-/

end TameBoundaryRayCover
end
end TauCeti
end
