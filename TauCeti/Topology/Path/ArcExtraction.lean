/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Path.LoopCancellation
import Mathlib.Topology.Order.Monotone
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Set.Countable
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extracting an injective path from a path in a Hausdorff space

Given a path `γ : Path x y` between distinct points of a Hausdorff space, we prove that there is
an injective path `δ : Path x y` with `range δ ⊆ range γ` (`Path.exists_injective_path`). The
proof deletes a maximal collection of subloops (Brazas, *Constructing arcs from paths using Zorn's
Lemma*, arXiv:2207.07242): the collapse classes are closed intervals, the quotient is
order-isomorphic to the unit interval via a maximal collapsing map, and maximality forces the
reduced path to be injective.

## Main results

* `Path.exists_injective_path`: a path between distinct points of a Hausdorff space contains an
  injective path between the same endpoints.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-! ## The collapse classes -/

omit [T2Space X] in
private lemma collapseRel_convex {U : Set ℝ} (hC : IsCollapsible U) {s a b c : ℝ}
    (ha : collapseRel U s a) (hb : collapseRel U s b) (hac : a ≤ c) (hcb : c ≤ b) :
    collapseRel U s c := by
  rcases eq_or_lt_of_le hac with rfl | hac'
  · exact ha
  rcases eq_or_lt_of_le hcb with rfl | hcb'
  · exact hb
  have hab : collapseRel U a b :=
    collapseRel_trans' hC (collapseRel_symm ha) hb
  have hIab : Ioo a b ⊆ U := (collapseRel_of_lt (hac'.trans hcb')).mp hab
  have hacR : collapseRel U a c := Or.inr (Or.inl ⟨hac', fun x hx => hIab ⟨hx.1, hx.2.trans hcb'⟩⟩)
  exact collapseRel_trans' hC ha hacR

/-- The equivalence class of a parameter under a collapsible loop-cancellation, as a set of
reals. -/
private def classSet (U : Set ℝ) (s : I) : Set ℝ :=
  {t : ℝ | t ∈ I ∧ collapseRel U (s : ℝ) t}

omit [T2Space X] in
private lemma classSet_mem_self {U : Set ℝ} (s : I) : (s : ℝ) ∈ classSet U s :=
  ⟨s.property, Or.inl rfl⟩

omit [T2Space X] in
private lemma classSet_subset_I {U : Set ℝ} {s : I} : classSet U s ⊆ I := fun _ ht => ht.1

omit [T2Space X] in
private lemma classSet_nonempty {U : Set ℝ} (s : I) : (classSet U s).Nonempty :=
  ⟨(s : ℝ), classSet_mem_self s⟩

omit [T2Space X] in
private lemma classSet_bddBelow {U : Set ℝ} (s : I) : BddBelow (classSet U s) :=
  ⟨0, fun _ ht => ht.1.1⟩

omit [T2Space X] in
private lemma classSet_bddAbove {U : Set ℝ} (s : I) : BddAbove (classSet U s) :=
  ⟨1, fun _ ht => ht.1.2⟩

omit [T2Space X] in
private lemma classSet_eq_Icc {U : Set ℝ} (hC : IsCollapsible U) (s : I) :
    classSet U s = Icc (sInf (classSet U s)) (sSup (classSet U s)) := by
  set C := classSet U s
  set lo := sInf C
  set hi := sSup C
  have hne : C.Nonempty := classSet_nonempty s
  have hbddB : BddBelow C := classSet_bddBelow s
  have hbddA : BddAbove C := classSet_bddAbove s
  have hlo_le : lo ≤ (s : ℝ) := csInf_le hbddB (classSet_mem_self s)
  have hle_hi : (s : ℝ) ≤ hi := le_csSup hbddA (classSet_mem_self s)
  have hlo_I : lo ∈ I :=
    ⟨le_csInf hne (fun z hz => hz.1.1), hlo_le.trans s.property.2⟩
  have hhi_I : hi ∈ I :=
    ⟨s.property.1.trans hle_hi, csSup_le hne (fun z hz => hz.1.2)⟩
  have hlo_mem : lo ∈ C := by
    rcases eq_or_lt_of_le hlo_le with heq | hlt
    · simpa [heq] using classSet_mem_self (U := U) s
    · have hIoo : Ioo lo (s : ℝ) ⊆ U := by
        intro y hy
        obtain ⟨z, hzC, hzy⟩ := exists_lt_of_csInf_lt hne hy.1
        have hzR : collapseRel U (s : ℝ) z := hzC.2
        have hzs : z < (s : ℝ) := lt_trans hzy hy.2
        have hI : Ioo z (s : ℝ) ⊆ U :=
          (collapseRel_of_lt hzs).mp (collapseRel_symm hzR)
        exact hI ⟨hzy, hy.2⟩
      refine ⟨hlo_I, collapseRel_symm ?_⟩
      exact Or.inr (Or.inl ⟨hlt, hIoo⟩)
  have hhi_mem : hi ∈ C := by
    rcases eq_or_lt_of_le hle_hi with heq | hlt
    · simpa [← heq] using classSet_mem_self (U := U) s
    · have hIoo : Ioo (s : ℝ) hi ⊆ U := by
        intro y hy
        obtain ⟨z, hzC, hyz⟩ := exists_lt_of_lt_csSup hne hy.2
        have hzR : collapseRel U (s : ℝ) z := hzC.2
        have hsz : (s : ℝ) < z := lt_trans hy.1 hyz
        have hI : Ioo (s : ℝ) z ⊆ U := (collapseRel_of_lt hsz).mp hzR
        exact hI ⟨hy.1, hyz⟩
      refine ⟨hhi_I, ?_⟩
      exact Or.inr (Or.inl ⟨hlt, hIoo⟩)
  apply subset_antisymm
  · intro t ht
    exact ⟨csInf_le hbddB ht, le_csSup hbddA ht⟩
  · intro t ht
    have htI : t ∈ I := ⟨hlo_I.1.trans ht.1, ht.2.trans hhi_I.2⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hlt_lo
    · exact hlo_mem
    rcases eq_or_lt_of_le ht.2 with rfl | hlt_hi
    · exact hhi_mem
    -- `t` lies strictly inside `(lo, hi)`, use convexity of `classSet`
    have hlo_hi : collapseRel U lo hi :=
      collapseRel_trans' hC (collapseRel_symm hlo_mem.2) hhi_mem.2
    have hIoo_lo_hi : Ioo lo hi ⊆ U := (collapseRel_of_lt (lt_trans hlt_lo hlt_hi)).mp hlo_hi
    have hlo_t : collapseRel U lo t :=
      Or.inr (Or.inl ⟨hlt_lo, fun x hx => hIoo_lo_hi ⟨hx.1, hx.2.trans hlt_hi⟩⟩)
    have hs_lo : collapseRel U (s : ℝ) lo := hlo_mem.2
    have hst : collapseRel U (s : ℝ) t :=
      collapseRel_trans' hC hs_lo hlo_t
    exact ⟨htI, hst⟩

omit [T2Space X] in
private lemma classSet_mem_iff {U : Set ℝ} {s t : I} :
    (t : ℝ) ∈ classSet U s ↔ collapseRel U (s : ℝ) (t : ℝ) :=
  ⟨fun h => h.2, fun h => ⟨t.property, h⟩⟩

omit [T2Space X] in
private lemma sInf_le_sSup_classSet {U : Set ℝ} (s : I) :
    sInf (classSet U s) ≤ sSup (classSet U s) :=
  (csInf_le (classSet_bddBelow s) (classSet_mem_self s)).trans
    (le_csSup (classSet_bddAbove s) (classSet_mem_self s))

omit [T2Space X] in
private lemma lo_mem_classSet {U : Set ℝ} (hC : IsCollapsible U) (s : I) :
    sInf (classSet U s) ∈ classSet U s := by
  set C := classSet U s
  have hCeq : C = Icc (sInf C) (sSup C) := classSet_eq_Icc hC s
  have hmem : sInf C ∈ Icc (sInf C) (sSup C) := ⟨le_rfl, sInf_le_sSup_classSet s⟩
  exact (congrArg (fun S => sInf C ∈ S) hCeq).mpr hmem

omit [T2Space X] in
private lemma hi_mem_classSet {U : Set ℝ} (hC : IsCollapsible U) (s : I) :
    sSup (classSet U s) ∈ classSet U s := by
  set C := classSet U s
  have hCeq : C = Icc (sInf C) (sSup C) := classSet_eq_Icc hC s
  have hmem : sSup C ∈ Icc (sInf C) (sSup C) := ⟨sInf_le_sSup_classSet s, le_rfl⟩
  exact (congrArg (fun S => sSup C ∈ S) hCeq).mpr hmem

/-- The left endpoint of the collapse class of `s`. -/
private def classLo (U : Set ℝ) (s : I) : ℝ := sInf (classSet U s)

/-- The right endpoint of the collapse class of `s`. -/
private def classHi (U : Set ℝ) (s : I) : ℝ := sSup (classSet U s)

omit [T2Space X] in
private lemma classLo_mem {U : Set ℝ} (hC : IsCollapsible U) (s : I) :
    classLo U s ∈ classSet U s := lo_mem_classSet hC s

omit [T2Space X] in
private lemma classHi_mem {U : Set ℝ} (hC : IsCollapsible U) (s : I) :
    classHi U s ∈ classSet U s := hi_mem_classSet hC s

omit [T2Space X] in
private lemma classLo_I {U : Set ℝ} (hC : IsCollapsible U) (s : I) : classLo U s ∈ I :=
  (classLo_mem hC s).1

omit [T2Space X] in
private lemma classHi_I {U : Set ℝ} (hC : IsCollapsible U) (s : I) : classHi U s ∈ I :=
  (classHi_mem hC s).1

omit [T2Space X] in
private lemma classLo_le_classHi {U : Set ℝ} (s : I) : classLo U s ≤ classHi U s :=
  sInf_le_sSup_classSet s

omit [T2Space X] in
private lemma classLo_le_self {U : Set ℝ} (s : I) : classLo U s ≤ (s : ℝ) :=
  csInf_le (classSet_bddBelow s) (classSet_mem_self s)

omit [T2Space X] in
private lemma self_le_classHi {U : Set ℝ} (s : I) : (s : ℝ) ≤ classHi U s :=
  le_csSup (classSet_bddAbove s) (classSet_mem_self s)

omit [T2Space X] in
private lemma mem_classSet_of_between {U : Set ℝ} (hC : IsCollapsible U) (s : I) {z : ℝ}
    (hzlo : classLo U s ≤ z) (hzhi : z ≤ classHi U s) : z ∈ classSet U s := by
  have hzIcc : z ∈ Icc (classLo U s) (classHi U s) := ⟨hzlo, hzhi⟩
  exact (congrArg (fun S => z ∈ S) (classSet_eq_Icc hC s)).mpr hzIcc

omit [T2Space X] in
private lemma collapseRel_iff_classSet_eq {U : Set ℝ} (hC : IsCollapsible U) {s t : I} :
    collapseRel U (s : ℝ) (t : ℝ) ↔ classSet U s = classSet U t := by
  constructor
  · intro h
    ext z
    constructor
    · rintro ⟨hzI, hsz⟩
      exact ⟨hzI, collapseRel_trans' hC (collapseRel_symm h) hsz⟩
    · rintro ⟨hzI, htz⟩
      exact ⟨hzI, collapseRel_trans' hC h htz⟩
  · intro h
    have ht : (t : ℝ) ∈ classSet U t := classSet_mem_self t
    rw [← h] at ht
    exact ht.2

omit [T2Space X] in
private lemma classLo_eq_of_rel {U : Set ℝ} (hC : IsCollapsible U) {s t : I}
    (h : collapseRel U (s : ℝ) (t : ℝ)) : classLo U s = classLo U t := by
  unfold classLo
  rw [(collapseRel_iff_classSet_eq hC).mp h]

omit [T2Space X] in
private lemma classHi_eq_of_rel {U : Set ℝ} (hC : IsCollapsible U) {s t : I}
    (h : collapseRel U (s : ℝ) (t : ℝ)) : classHi U s = classHi U t := by
  unfold classHi
  rw [(collapseRel_iff_classSet_eq hC).mp h]

omit [T2Space X] in
private lemma classHi_lt_classLo_of_lt_not_rel {U : Set ℝ} (hC : IsCollapsible U) {s t : I}
    (hst : (s : ℝ) < (t : ℝ)) (hnot : ¬ collapseRel U (s : ℝ) (t : ℝ)) :
    classHi U s < classLo U t := by
  by_contra hle
  have hle' : classLo U t ≤ classHi U s := le_of_not_gt hle
  set z := max (classLo U s) (classLo U t)
  have hz_s : z ∈ classSet U s := by
    refine mem_classSet_of_between hC s ?_ ?_
    · exact le_max_left _ _
    · exact max_le (classLo_le_classHi s) hle'
  have hz_t : z ∈ classSet U t := by
    refine mem_classSet_of_between hC t ?_ ?_
    · exact le_max_right _ _
    · refine max_le ?_ (classLo_le_classHi t)
      exact (classLo_le_self s).trans (hst.le.trans (self_le_classHi t))
  exact hnot (collapseRel_trans' hC hz_s.2 (collapseRel_symm hz_t.2))

omit [T2Space X] in
private lemma classHi_mono {U : Set ℝ} (hC : IsCollapsible U) {s t : I} (hst : s ≤ t) :
    classHi U s ≤ classHi U t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · by_cases hrel : collapseRel U (s : ℝ) (t : ℝ)
    · exact (classHi_eq_of_rel hC hrel).le
    · exact (classHi_lt_classLo_of_lt_not_rel hC hlt hrel).le.trans (classLo_le_classHi t)

omit [T2Space X] in
private lemma collapseRel_of_classHi_eq {U : Set ℝ} (hC : IsCollapsible U) {s t : I}
    (h : classHi U s = classHi U t) : collapseRel U (s : ℝ) (t : ℝ) := by
  have hs : classHi U s ∈ classSet U s := classHi_mem hC s
  have ht : classHi U t ∈ classSet U t := classHi_mem hC t
  rw [h] at hs
  exact collapseRel_trans' hC hs.2 (collapseRel_symm ht.2)

omit [T2Space X] in
private lemma classHi_eq_iff {U : Set ℝ} (hC : IsCollapsible U) {s t : I} :
    classHi U s = classHi U t ↔ collapseRel U (s : ℝ) (t : ℝ) :=
  ⟨collapseRel_of_classHi_eq hC, classHi_eq_of_rel hC⟩

/-! ## The collapse quotient -/

section CollapseQuotient

variable {x y : X} {γ : Path x y} {U : Set ℝ}

private def collapseSetoid (hC : IsCollapsible U) : Setoid I :=
  { r := fun s t => collapseRel U (s : ℝ) (t : ℝ)
    iseqv :=
      { refl := fun _ => Or.inl rfl
        symm := fun h => collapseRel_symm h
        trans := fun h₁ h₂ => collapseRel_trans' hC h₁ h₂ } }

/-- The quotient of `[0, 1]` identifying the parameters in the closure of each cancelled loop. -/
private abbrev Q (hC : IsCollapsible U) : Type := Quotient (collapseSetoid hC)

private def q (hC : IsCollapsible U) : I → Q hC :=
  fun s => @Quotient.mk I (collapseSetoid hC) s

private def hiI (hC : IsCollapsible U) (s : I) : I := ⟨classHi U s, classHi_I hC s⟩

private def hiQ (hC : IsCollapsible U) : Q hC → I :=
  fun x => @Quotient.lift I I (collapseSetoid hC) (hiI hC)
    (fun _ _ h => Subtype.ext (classHi_eq_of_rel hC h)) x

private lemma hiQ_mk (hC : IsCollapsible U) (s : I) : hiQ hC (q hC s) = hiI hC s := rfl

private lemma hiQ_injective (hC : IsCollapsible U) : Function.Injective (hiQ hC) := by
  intro x y hxy
  revert y
  refine @Quotient.ind I (collapseSetoid hC)
    (fun x => ∀ y, hiQ hC x = hiQ hC y → x = y) ?_ x
  intro s y
  refine @Quotient.ind I (collapseSetoid hC)
    (fun y => hiQ hC (q hC s) = hiQ hC y → q hC s = y) ?_ y
  intro t h
  apply @Quotient.sound I (collapseSetoid hC)
  exact collapseRel_of_classHi_eq hC (congrArg Subtype.val h)

@[instance_reducible]
private def linearOrderQ (hC : IsCollapsible U) : LinearOrder (Q hC) :=
  LinearOrder.lift' (hiQ hC) (hiQ_injective hC)

private local instance qLinearOrder (hC : IsCollapsible U) : LinearOrder (Q hC) :=
  linearOrderQ hC

private lemma q_le_iff (hC : IsCollapsible U) (s t : I) :
    q hC s ≤ q hC t ↔ classHi U s ≤ classHi U t :=
  Iff.rfl

private lemma q_lt_iff (hC : IsCollapsible U) (s t : I) :
    q hC s < q hC t ↔ classHi U s < classHi U t :=
  Iff.rfl

private lemma q_mono (hC : IsCollapsible U) {s t : I} (hst : s ≤ t) : q hC s ≤ q hC t :=
  classHi_mono hC hst

private lemma q_injective_iff (hC : IsCollapsible U) (s t : I) :
    q hC s = q hC t ↔ collapseRel U (s : ℝ) (t : ℝ) := by
  constructor
  · intro h
    exact @Quotient.exact I (collapseSetoid hC) _ _ h
  · intro h
    exact @Quotient.sound I (collapseSetoid hC) _ _ h

private lemma q_lt_of_lt_not_rel (hC : IsCollapsible U) {s t : I} (hst : (s : ℝ) < (t : ℝ))
    (hnot : ¬ collapseRel U (s : ℝ) (t : ℝ)) : q hC s < q hC t :=
  (classHi_lt_classLo_of_lt_not_rel hC hst hnot).trans_le (classLo_le_classHi t)

private lemma q_surjective (hC : IsCollapsible U) : Function.Surjective (q hC) :=
  @Quotient.exists_rep I (collapseSetoid hC)

/-! ## Rational parameters and density -/

private def zeroI : I := ⟨0, by norm_num⟩

private def oneI : I := ⟨1, by norm_num⟩

private def q0 (hC : IsCollapsible U) : Q hC := q hC zeroI

private def q1 (hC : IsCollapsible U) : Q hC := q hC oneI

private lemma q0_le (hC : IsCollapsible U) (x : Q hC) : q0 hC ≤ x := by
  obtain ⟨s, rfl⟩ := q_surjective hC x
  exact q_mono hC s.property.1

private lemma le_q1 (hC : IsCollapsible U) (x : Q hC) : x ≤ q1 hC := by
  obtain ⟨s, rfl⟩ := q_surjective hC x
  exact q_mono hC s.property.2

private lemma q0_lt_q1 (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) : q0 hC < q1 hC := by
  by_contra hnot
  have heq : q0 hC = q1 hC := le_antisymm (q0_le hC _) (le_of_not_gt hnot)
  have hrel : collapseRel U (0 : ℝ) 1 :=
    (q_injective_iff hC zeroI oneI).mp heq
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hsub : Ioo 0 1 ⊆ U := (collapseRel_of_lt h01).mp hrel
  exact hproper (subset_antisymm hC.subset hsub)

private abbrev RatUnit : Type := Set.Ioo (0 : ℚ) 1

private instance ratUnitCountable : Countable RatUnit :=
  inferInstanceAs (Countable {r : ℚ // (0 : ℚ) < r ∧ r < 1})

private def ratToI (r : RatUnit) : I :=
  ⟨(r : ℚ), by exact_mod_cast r.property.1.le, by exact_mod_cast r.property.2.le⟩

private def D0 : Set I := range ratToI

private def DQ (hC : IsCollapsible U) : Set (Q hC) := q hC '' D0

private lemma D0_countable : D0.Countable := Set.countable_range ratToI

private lemma DQ_countable (hC : IsCollapsible U) : (DQ hC).Countable :=
  D0_countable.image (q hC)

private lemma exists_rat_between_classes (hC : IsCollapsible U) {s t : I}
    (hst : (s : ℝ) < (t : ℝ)) (hnot : ¬ collapseRel U (s : ℝ) (t : ℝ)) :
    ∃ r : RatUnit, classHi U s < ((r : ℚ) : ℝ) ∧ ((r : ℚ) : ℝ) < classLo U t := by
  have hhl : classHi U s < classLo U t := classHi_lt_classLo_of_lt_not_rel hC hst hnot
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hhl
  have hr0 : (0 : ℚ) < r := by
    exact_mod_cast (lt_of_le_of_lt (classHi_I hC s).1 hr1)
  have hrle : r < 1 := by
    exact_mod_cast (lt_of_lt_of_le hr2 ((classLo_le_classHi t).trans (classHi_I hC t).2))
  exact ⟨⟨r, hr0, hrle⟩, hr1, hr2⟩

private lemma dense_DQ (hC : IsCollapsible U) :
    ∀ x y : Q hC, x < y → ∃ d ∈ DQ hC, x < d ∧ d < y := by
  intro x y hxy
  revert y hxy
  refine @Quotient.ind I (collapseSetoid hC)
    (fun x => ∀ y, x < y → ∃ d ∈ DQ hC, x < d ∧ d < y) ?_ x
  intro s y hst
  revert hst
  refine @Quotient.ind I (collapseSetoid hC)
    (fun y => q hC s < y → ∃ d ∈ DQ hC, q hC s < d ∧ d < y) ?_ y
  intro t hst
  have hhi : classHi U s < classHi U t := (q_lt_iff hC s t).mp hst
  have hnot : ¬ collapseRel U (s : ℝ) (t : ℝ) := by
    intro hrel
    rw [classHi_eq_of_rel hC hrel] at hhi
    exact lt_irrefl _ hhi
  have hslt : (s : ℝ) < (t : ℝ) := by
    by_contra hle
    have hts : t ≤ s := le_of_not_gt hle
    exact not_lt_of_ge (classHi_mono hC hts) hhi
  obtain ⟨r, hr1, hr2⟩ := exists_rat_between_classes hC hslt hnot
  let u : I := ratToI r
  have hx_lt : q hC s < q hC u := by
    rw [q_lt_iff hC]
    have := hr1.trans_le (self_le_classHi (U := U) u)
    simpa [u, ratToI] using this
  have hu_lt : q hC u < q hC t := by
    rw [q_lt_iff hC]
    have hr2' : ((r : ℚ) : ℝ) < (t : ℝ) := hr2.trans_le (classLo_le_self (U := U) t)
    have hut : (u : ℝ) < (t : ℝ) := by simpa [u, ratToI] using hr2'
    have hnotut : ¬ collapseRel U (u : ℝ) (t : ℝ) := by
      intro hrel
      have hmem : (u : ℝ) ∈ classSet U t :=
        ⟨u.property, collapseRel_symm hrel⟩
      have hle : classLo U t ≤ (u : ℝ) :=
        csInf_le (classSet_bddBelow t) hmem
      have hle' : classLo U t ≤ ((r : ℚ) : ℝ) := by simpa [u, ratToI] using hle
      linarith [hr2, hle']
    exact (classHi_lt_classLo_of_lt_not_rel hC hut hnotut).trans_le
      (classLo_le_classHi (U := U) t)
  refine ⟨q hC u, ⟨u, ⟨r, rfl⟩, rfl⟩, hx_lt, hu_lt⟩

private def DprimeSet (hC : IsCollapsible U) : Set (Q hC) :=
  {x | x ∈ DQ hC ∧ x ≠ q0 hC ∧ x ≠ q1 hC}

private abbrev Dprime (hC : IsCollapsible U) : Type := {x : Q hC // x ∈ DprimeSet hC}

@[instance_reducible]
private noncomputable def dprimeLinearOrder (hC : IsCollapsible U) : LinearOrder (Dprime hC) :=
  letI : LinearOrder (Q hC) := linearOrderQ hC
  LinearOrder.lift' (Subtype.val : Dprime hC → Q hC) (fun _ _ h => Subtype.ext h)

private local instance dprimeLinearOrderInst (hC : IsCollapsible U) : LinearOrder (Dprime hC) :=
  dprimeLinearOrder hC

private lemma DprimeSet_countable (hC : IsCollapsible U) : (DprimeSet hC).Countable :=
  (DQ_countable hC).mono (fun _ hx => hx.1)

private lemma Dprime_countable (hC : IsCollapsible U) : Countable (Dprime hC) :=
  Set.countable_coe_iff.mpr (DprimeSet_countable hC)

private lemma Dprime_denselyOrdered (hC : IsCollapsible U) : DenselyOrdered (Dprime hC) := by
  refine ⟨fun a b hab => ?_⟩
  have hab' : (a : Q hC) < (b : Q hC) := hab
  obtain ⟨d, hdDQ, had, hdb⟩ := dense_DQ hC (a : Q hC) (b : Q hC) hab'
  have hd0 : d ≠ q0 hC := by
    intro hd0
    have h0a : q0 hC ≤ (a : Q hC) := q0_le hC _
    rw [hd0] at had
    exact not_lt_of_ge h0a had
  have hd1 : d ≠ q1 hC := by
    intro hd1
    have hb1 : (b : Q hC) ≤ q1 hC := le_q1 hC _
    rw [hd1] at hdb
    exact not_lt_of_ge hb1 hdb
  refine ⟨⟨d, hdDQ, hd0, hd1⟩, ?_, ?_⟩
  · exact had
  · exact hdb

private lemma Dprime_noMinOrder (hC : IsCollapsible U) : NoMinOrder (Dprime hC) := by
  refine ⟨fun a => ?_⟩
  have hane : (a : Q hC) ≠ q0 hC := a.property.2.1
  have h0a : q0 hC < (a : Q hC) :=
    lt_of_le_of_ne (q0_le hC _) (Ne.symm hane)
  obtain ⟨d, hdDQ, h0d, hda⟩ := dense_DQ hC (q0 hC) (a : Q hC) h0a
  have hd1 : d ≠ q1 hC := by
    intro hd1
    have ha1 : (a : Q hC) ≤ q1 hC := le_q1 hC _
    rw [hd1] at hda
    exact not_lt_of_ge ha1 hda
  exact ⟨⟨d, hdDQ, h0d.ne', hd1⟩, hda⟩

private lemma Dprime_noMaxOrder (hC : IsCollapsible U) : NoMaxOrder (Dprime hC) := by
  refine ⟨fun a => ?_⟩
  have hane : (a : Q hC) ≠ q1 hC := a.property.2.2
  have ha1 : (a : Q hC) < q1 hC :=
    lt_of_le_of_ne (le_q1 hC _) hane
  obtain ⟨d, hdDQ, had, hd1⟩ := dense_DQ hC (a : Q hC) (q1 hC) ha1
  have hd0 : d ≠ q0 hC := by
    intro hd0
    have h0a : q0 hC ≤ (a : Q hC) := q0_le hC _
    rw [hd0] at had
    exact not_lt_of_ge h0a had
  exact ⟨⟨d, hdDQ, hd0, hd1.ne⟩, had⟩

private lemma Dprime_nonempty (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Nonempty (Dprime hC) := by
  have h01 : q0 hC < q1 hC := q0_lt_q1 hC hproper
  obtain ⟨d, hdDQ, h0d, hd1⟩ := dense_DQ hC (q0 hC) (q1 hC) h01
  exact ⟨⟨d, hdDQ, h0d.ne', hd1.ne⟩⟩

private noncomputable def denseOrderIso (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Dprime hC ≃o RatUnit := by
  letI : Countable (Dprime hC) := Dprime_countable hC
  letI : DenselyOrdered (Dprime hC) := Dprime_denselyOrdered hC
  letI : NoMinOrder (Dprime hC) := Dprime_noMinOrder hC
  letI : NoMaxOrder (Dprime hC) := Dprime_noMaxOrder hC
  letI : Nonempty (Dprime hC) := Dprime_nonempty hC hproper
  letI : Nonempty RatUnit := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  exact Classical.choice (Order.iso_of_countable_dense (Dprime hC) RatUnit)

private noncomputable def eFun (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1)
    (d : Dprime hC) : I :=
  let r : RatUnit := denseOrderIso hC hproper d
  ⟨((r : ℚ) : ℝ), by exact_mod_cast r.property.1.le, by exact_mod_cast r.property.2.le⟩

private lemma eFun_strictMono (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    StrictMono (eFun hC hproper) := by
  intro a b hab
  have h' : ((denseOrderIso hC hproper a : RatUnit) : ℚ) <
      ((denseOrderIso hC hproper b : RatUnit) : ℚ) :=
    (denseOrderIso hC hproper).strictMono hab
  dsimp only [eFun]
  exact Rat.cast_lt.mpr h'

private lemma eFun_injective (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Function.Injective (eFun hC hproper) :=
  (eFun_strictMono hC hproper).injective

private lemma mem_eFun_image_iff (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) {x : I} :
    x ∈ eFun hC hproper '' univ ↔ ∃ r : RatUnit, ((r : ℚ) : ℝ) = (x : ℝ) := by
  constructor
  · rintro ⟨d, _, rfl⟩
    refine ⟨denseOrderIso hC hproper d, ?_⟩
    rfl
  · rintro ⟨r, hr⟩
    obtain ⟨d, hd⟩ := (denseOrderIso hC hproper).surjective r
    refine ⟨d, mem_univ d, ?_⟩
    apply Subtype.ext
    simpa [eFun, hd] using hr

private lemma zeroI_lt_eFun (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) (d : Dprime hC) :
    zeroI < eFun hC hproper d := by
  change (0 : ℝ) < (eFun hC hproper d : ℝ)
  dsimp only [eFun]
  exact_mod_cast (denseOrderIso hC hproper d).property.1

private lemma eFun_lt_one (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) (d : Dprime hC) :
    eFun hC hproper d < oneI := by
  change (eFun hC hproper d : ℝ) < 1
  dsimp only [eFun]
  exact_mod_cast (denseOrderIso hC hproper d).property.2

private lemma dense_Dprime (hC : IsCollapsible U) :
    ∀ x y : Q hC, x < y → ∃ d : Dprime hC, x < (d : Q hC) ∧ (d : Q hC) < y := by
  intro x y hxy
  obtain ⟨d, hdDQ, hxd, hdy⟩ := dense_DQ hC x y hxy
  have hd0 : d ≠ q0 hC := by
    intro h
    rw [h] at hxd
    exact not_lt_of_ge (q0_le hC x) hxd
  have hd1 : d ≠ q1 hC := by
    intro h
    rw [h] at hdy
    exact not_lt_of_ge (le_q1 hC y) hdy
  exact ⟨⟨d, hdDQ, hd0, hd1⟩, hxd, hdy⟩

private lemma sSup_eFun_image (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    sSup (eFun hC hproper '' univ) = oneI := by
  let S : Set I := eFun hC hproper '' univ
  change sSup S = oneI
  apply le_antisymm
  · refine sSup_le fun z hz => ?_
    obtain ⟨d, _, rfl⟩ := hz
    exact (eFun_lt_one hC hproper d).le
  · by_contra hle
    have hlt : sSup S < oneI := lt_of_not_ge hle
    have hlt' : (sSup S).val < 1 := by
      have hv : (sSup S).val < (oneI : I).val := hlt
      simpa [oneI] using hv
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt'
    have hr0 : (0 : ℚ) < r := by
      have hnonneg : (0 : ℝ) ≤ (sSup S).val := (sSup S).property.1
      exact_mod_cast (lt_of_le_of_lt hnonneg hr1)
    have hr1q : r < 1 := by exact_mod_cast hr2
    let rr : RatUnit := ⟨r, hr0, hr1q⟩
    let rrI : I := ⟨((rr : ℚ) : ℝ), by exact_mod_cast hr0.le, by exact_mod_cast hr1q.le⟩
    have hmem : rrI ∈ eFun hC hproper '' univ := by
      rw [mem_eFun_image_iff hC hproper]
      exact ⟨rr, rfl⟩
    obtain ⟨d, _, hd⟩ := hmem
    have hle' : eFun hC hproper d ≤ sSup S := le_sSup ⟨d, mem_univ _, rfl⟩
    have hdval : (eFun hC hproper d).val = ((rr : ℚ) : ℝ) := congrArg Subtype.val hd
    have hle'' : (eFun hC hproper d).val ≤ (sSup S).val := hle'
    linarith

private noncomputable def collapseMap (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1)
    (x : Q hC) : I :=
  if x = q0 hC then zeroI
  else sSup (eFun hC hproper '' {d : Dprime hC | (d : Q hC) ≤ x})

private lemma collapseMap_q0 (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    collapseMap hC hproper (q0 hC) = zeroI := by
  simp [collapseMap]

private lemma collapseMap_of_ne (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1)
    {x : Q hC} (hx : x ≠ q0 hC) :
    collapseMap hC hproper x =
      sSup (eFun hC hproper '' {d : Dprime hC | (d : Q hC) ≤ x}) := by
  simp [collapseMap, hx]

private lemma collapseMap_q1 (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    collapseMap hC hproper (q1 hC) = oneI := by
  have hne : q1 hC ≠ q0 hC := (q0_lt_q1 hC hproper).ne'
  rw [collapseMap_of_ne hC hproper hne]
  have hset : {d : Dprime hC | (d : Q hC) ≤ q1 hC} = univ := by
    ext d
    exact ⟨fun _ => mem_univ _, fun _ => le_q1 hC (d : Q hC)⟩
  rw [hset, sSup_eFun_image hC hproper]

private lemma collapseMap_lt (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1)
    {x y : Q hC} (hxy : x < y) :
    collapseMap hC hproper x < collapseMap hC hproper y := by
  have hy0 : y ≠ q0 hC := by
    intro hy
    rw [hy] at hxy
    exact not_lt_of_ge (q0_le hC x) hxy
  by_cases hx0 : x = q0 hC
  · rw [hx0, collapseMap_q0, collapseMap_of_ne hC hproper hy0]
    have hq0y : q0 hC < y := by simpa [hx0] using hxy
    obtain ⟨d, _, hdy⟩ := dense_Dprime hC (q0 hC) y hq0y
    have hmem : eFun hC hproper d ∈
        eFun hC hproper '' {d : Dprime hC | (d : Q hC) ≤ y} :=
      ⟨d, hdy.le, rfl⟩
    exact (zeroI_lt_eFun hC hproper d).trans_le (le_sSup hmem)
  · rw [collapseMap_of_ne hC hproper hx0, collapseMap_of_ne hC hproper hy0]
    let Sx : Set I := eFun hC hproper '' {d : Dprime hC | (d : Q hC) ≤ x}
    let Sy : Set I := eFun hC hproper '' {d : Dprime hC | (d : Q hC) ≤ y}
    change sSup Sx < sSup Sy
    obtain ⟨d, hxd, hdy⟩ := dense_Dprime hC x y hxy
    have hdmem_y : eFun hC hproper d ∈ Sy := ⟨d, hdy.le, rfl⟩
    have hle_y : eFun hC hproper d ≤ sSup Sy := le_sSup hdmem_y
    obtain ⟨d0, hxd0, hd0d⟩ := dense_Dprime hC x d hxd
    have hupper : ∀ z ∈ Sx, z ≤ eFun hC hproper d0 := by
      rintro z ⟨d', hd'x, rfl⟩
      have hlt : d' < d0 := by
        have h1 : (d' : Q hC) < (d0 : Q hC) :=
          lt_of_le_of_lt hd'x hxd0
        exact h1
      exact (eFun_strictMono hC hproper hlt).le
    have hle_d0 : sSup Sx ≤ eFun hC hproper d0 := sSup_le hupper
    have hd0d' : eFun hC hproper d0 < eFun hC hproper d :=
      eFun_strictMono hC hproper hd0d
    exact lt_of_le_of_lt hle_d0 (lt_of_lt_of_le hd0d' hle_y)

private lemma collapseMap_injective (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Function.Injective (collapseMap hC hproper) := by
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (collapseMap_lt hC hproper hlt)) hxy
  · exact (ne_of_gt (collapseMap_lt hC hproper hgt)) hxy

private lemma exists_RatUnit_between {a b : I} (hab : a < b) :
    ∃ r : RatUnit, a < ((r : ℚ) : ℝ) ∧ ((r : ℚ) : ℝ) < b := by
  have hab' : (a : ℝ) < (b : ℝ) := hab
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab'
  have hr0 : (0 : ℚ) < r := by
    have h0 : (0 : ℝ) ≤ (a : ℝ) := a.property.1
    exact_mod_cast (lt_of_le_of_lt h0 hr1)
  have hr1' : r < 1 := by
    have h1 : (b : ℝ) ≤ 1 := b.property.2
    exact_mod_cast (lt_of_lt_of_le hr2 h1)
  exact ⟨⟨r, hr0, hr1'⟩, hr1, hr2⟩

private lemma exists_Dprime_eFun_eq (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1)
    (r : RatUnit) :
    ∃ d : Dprime hC, eFun hC hproper d =
      ⟨((r : ℚ) : ℝ), by exact_mod_cast r.property.1.le, by exact_mod_cast r.property.2.le⟩ := by
  obtain ⟨d, hd⟩ := (denseOrderIso hC hproper).surjective r
  refine ⟨d, ?_⟩
  apply Subtype.ext
  dsimp only [eFun]
  have hdval : ((denseOrderIso hC hproper d : RatUnit) : ℚ) = (r : ℚ) :=
    congrArg Subtype.val hd
  exact_mod_cast hdval

private lemma RatUnit_val_pos (r : RatUnit) : (0 : ℝ) < ((r : ℚ) : ℝ) := by
  exact_mod_cast r.property.1

private lemma RatUnit_val_lt_one (r : RatUnit) : ((r : ℚ) : ℝ) < 1 := by
  exact_mod_cast r.property.2

private noncomputable def qSup (hC : IsCollapsible U) (A : Set (Q hC)) : Q hC :=
  q hC (sSup {t : I | q hC t ∈ A})

private lemma le_qSup (hC : IsCollapsible U) {A : Set (Q hC)} {a : Q hC} (ha : a ∈ A) :
    a ≤ qSup hC A := by
  obtain ⟨s, rfl⟩ := q_surjective hC a
  have hs : s ∈ {t : I | q hC t ∈ A} := ha
  have hle : s ≤ sSup {t : I | q hC t ∈ A} := le_sSup hs
  exact q_mono hC hle

private lemma qSup_le (hC : IsCollapsible U) {A : Set (Q hC)} {b : Q hC}
    (hb : ∀ a ∈ A, a ≤ b) : qSup hC A ≤ b := by
  obtain ⟨u, rfl⟩ := q_surjective hC b
  let w : I := ⟨classHi U u, classHi_I hC u⟩
  have hbound : ∀ t ∈ {t : I | q hC t ∈ A}, t ≤ w := by
    intro t ht
    have hqt : q hC t ≤ q hC u := hb (q hC t) ht
    have hhi : classHi U t ≤ classHi U u := (q_le_iff hC t u).mp hqt
    have hts : (t : ℝ) ≤ classHi U t := self_le_classHi (U := U) t
    exact hts.trans hhi
  have hsSup_le : sSup {t : I | q hC t ∈ A} ≤ w := sSup_le hbound
  have hqle : q hC (sSup {t : I | q hC t ∈ A}) ≤ q hC w := q_mono hC hsSup_le
  have hwu : q hC w = q hC u := by
    rw [q_injective_iff hC]
    exact collapseRel_symm (classHi_mem hC u).2
  simpa [qSup, hwu] using hqle

private lemma collapseMap_surjective (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Function.Surjective (collapseMap hC hproper) := by
  intro u
  by_cases hu0 : u = zeroI
  · exact ⟨q0 hC, by rw [hu0, collapseMap_q0]⟩
  by_cases hu1 : u = oneI
  · exact ⟨q1 hC, by rw [hu1, collapseMap_q1]⟩
  have hu0' : zeroI < u := lt_of_le_of_ne u.property.1 (Ne.symm hu0)
  obtain ⟨r0, _, hr0u⟩ := exists_RatUnit_between hu0'
  obtain ⟨d0, hd0⟩ := exists_Dprime_eFun_eq hC hproper r0
  have hd0lt : eFun hC hproper d0 < u := by
    rw [hd0]
    change ((r0 : ℚ) : ℝ) < (u : ℝ)
    exact hr0u
  let A : Set (Q hC) :=
    {x | ∃ d : Dprime hC, (d : Q hC) = x ∧ eFun hC hproper d < u}
  have hd0A : (d0 : Q hC) ∈ A := ⟨d0, rfl, hd0lt⟩
  let x : Q hC := qSup hC A
  have hx0 : x ≠ q0 hC := by
    intro hx
    have hle : (d0 : Q hC) ≤ x := le_qSup hC hd0A
    rw [hx] at hle
    have h0d : q0 hC ≤ (d0 : Q hC) := q0_le hC _
    exact d0.property.2.1 (le_antisymm hle h0d)
  refine ⟨x, ?_⟩
  apply le_antisymm
  · -- `collapseMap x ≤ u`
    by_contra hnot
    have hlt : u < collapseMap hC hproper x := lt_of_not_ge hnot
    rw [collapseMap_of_ne hC hproper hx0] at hlt
    let Sx : Set I := eFun hC hproper '' {d : Dprime hC | (d : Q hC) ≤ x}
    change u < sSup Sx at hlt
    have hex : ∃ z ∈ Sx, u < z := by
      by_contra hcon
      refine not_lt_of_ge (sSup_le fun z hz => ?_) hlt
      exact le_of_not_gt fun huz => hcon ⟨z, hz, huz⟩
    obtain ⟨z, hzS, huz⟩ := hex
    obtain ⟨d, hdx, rfl⟩ := hzS
    have hupperA : ∀ a ∈ A, a ≤ (d : Q hC) := by
      rintro a ⟨da, rfl, hdau⟩
      have hda_lt : eFun hC hproper da < eFun hC hproper d := hdau.trans huz
      have hda_d : da < d := by
        rcases lt_trichotomy da d with h | rfl | hgt
        · exact h
        · exact (lt_irrefl _ hda_lt).elim
        · exact (lt_asymm (eFun_strictMono hC hproper hgt) hda_lt).elim
      exact hda_d.le
    have hxd : x ≤ (d : Q hC) := qSup_le hC hupperA
    have hdx' : (d : Q hC) ≤ x := hdx
    have hxd_eq : (d : Q hC) = x := le_antisymm hdx' hxd
    obtain ⟨r, hru, hrd⟩ := exists_RatUnit_between huz
    obtain ⟨d1, hd1⟩ := exists_Dprime_eFun_eq hC hproper r
    have hd1_lt : eFun hC hproper d1 < eFun hC hproper d := by
      rw [hd1]
      change ((r : ℚ) : ℝ) < (eFun hC hproper d : ℝ)
      exact hrd
    have hd1d : d1 < d := by
      rcases lt_trichotomy d1 d with h | rfl | hgt
      · exact h
      · exact (lt_irrefl _ hd1_lt).elim
      · exact (lt_asymm (eFun_strictMono hC hproper hgt) hd1_lt).elim
    have hupperA1 : ∀ a ∈ A, a ≤ (d1 : Q hC) := by
      rintro a ⟨da, rfl, hdau⟩
      have hlt_e : eFun hC hproper da < eFun hC hproper d1 := by
        rw [hd1]
        change (eFun hC hproper da : ℝ) < ((r : ℚ) : ℝ)
        exact lt_trans (show (eFun hC hproper da : ℝ) < (u : ℝ) from hdau) hru
      have hda_d1 : da < d1 := by
        rcases lt_trichotomy da d1 with h | rfl | hgt
        · exact h
        · exact (lt_irrefl _ hlt_e).elim
        · exact (lt_asymm (eFun_strictMono hC hproper hgt) hlt_e).elim
      exact hda_d1.le
    have hx_d1 : x ≤ (d1 : Q hC) := qSup_le hC hupperA1
    have hd_le_d1 : (d : Q hC) ≤ (d1 : Q hC) := by
      rw [hxd_eq]
      exact hx_d1
    exact not_lt_of_ge hd_le_d1 hd1d
  · -- `u ≤ collapseMap x`
    by_contra hnot
    have hlt : collapseMap hC hproper x < u := lt_of_not_ge hnot
    rw [collapseMap_of_ne hC hproper hx0] at hlt
    let Sx : Set I := eFun hC hproper '' {d : Dprime hC | (d : Q hC) ≤ x}
    change sSup Sx < u at hlt
    obtain ⟨r, hsr, hru⟩ := exists_RatUnit_between hlt
    obtain ⟨d, hd⟩ := exists_Dprime_eFun_eq hC hproper r
    have hdlt : eFun hC hproper d < u := by
      rw [hd]
      change ((r : ℚ) : ℝ) < (u : ℝ)
      exact hru
    have hdA : (d : Q hC) ∈ A := ⟨d, rfl, hdlt⟩
    have hdx : (d : Q hC) ≤ x := le_qSup hC hdA
    have hmem : eFun hC hproper d ∈ Sx := ⟨d, hdx, rfl⟩
    have hle : (eFun hC hproper d).val ≤ (sSup Sx).val := le_sSup hmem
    have hdval : (eFun hC hproper d).val = ((r : ℚ) : ℝ) := by rw [hd]
    linarith

private lemma collapseMap_mono (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1)
    {x y : Q hC} (hxy : x ≤ y) :
    collapseMap hC hproper x ≤ collapseMap hC hproper y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (collapseMap_lt hC hproper hlt).le

private noncomputable def collapseMapI (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) : I → I :=
  fun t => collapseMap hC hproper (q hC t)

private lemma collapseMapI_mono (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Monotone (collapseMapI hC hproper) :=
  fun _ _ hst => collapseMap_mono hC hproper (q_mono hC hst)

private lemma collapseMapI_surjective (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Function.Surjective (collapseMapI hC hproper) := by
  intro u
  obtain ⟨x, hx⟩ := collapseMap_surjective hC hproper u
  obtain ⟨t, rfl⟩ := q_surjective hC x
  exact ⟨t, by simp [collapseMapI, hx]⟩

private lemma collapseMapI_continuous (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    Continuous (collapseMapI hC hproper) :=
  Monotone.continuous_of_surjective (collapseMapI_mono hC hproper)
    (collapseMapI_surjective hC hproper)

private lemma collapseMapI_zero (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    collapseMapI hC hproper zeroI = zeroI := by
  change collapseMap hC hproper (q0 hC) = zeroI
  exact collapseMap_q0 hC hproper

private lemma collapseMapI_one (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    collapseMapI hC hproper oneI = oneI := by
  change collapseMap hC hproper (q1 hC) = oneI
  exact collapseMap_q1 hC hproper

private lemma collapseMapI_eq_iff (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) {s t : I} :
    collapseMapI hC hproper s = collapseMapI hC hproper t ↔
      collapseRel U (s : ℝ) (t : ℝ) := by
  constructor
  · intro h
    have hq : q hC s = q hC t := collapseMap_injective hC hproper h
    exact (q_injective_iff hC s t).mp hq
  · intro hrel
    have hq : q hC s = q hC t := (q_injective_iff hC s t).mpr hrel
    simp [collapseMapI, hq]

end CollapseQuotient

/-! ## The reduced path -/

section ReducedPath

variable {x y : X} {γ : Path x y} {U : Set ℝ}

private lemma classLo_not_mem_U (hC : IsCollapsible U) (s : I) : classLo U s ∉ U := by
  intro hloU
  have hlo0 : (0 : ℝ) < classLo U s := (hC.subset hloU).1
  have hlo1 : classLo U s ≤ 1 := (classLo_I hC s).2
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hC.isOpen (classLo U s) hloU
  let ε : ℝ := min r (classLo U s) / 2
  have hεpos : 0 < ε := by
    have hmin : 0 < min r (classLo U s) := lt_min hrpos hlo0
    dsimp [ε]; linarith
  have hεr : ε < r := by
    have hmin : min r (classLo U s) ≤ r := min_le_left _ _
    dsimp [ε]; linarith
  have hεle : ε ≤ classLo U s / 2 := by
    have hmin : min r (classLo U s) ≤ classLo U s := min_le_right _ _
    dsimp [ε]; linarith
  let z : ℝ := classLo U s - ε
  have hz_lt : z < classLo U s := by dsimp [z]; linarith
  have hzI : z ∈ I := by
    refine ⟨?_, ?_⟩
    · dsimp [z]; linarith
    · dsimp [z]; linarith
  have hIoo : Ioo z (classLo U s) ⊆ U := by
    intro w hw
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_neg (by linarith [hw.2])]
    dsimp [z] at hw
    linarith [hw.1, hεr]
  have hrel : collapseRel U (classLo U s) z :=
    Or.inr (Or.inr ⟨by dsimp [z]; linarith, hIoo⟩)
  have hzC : z ∈ classSet U s :=
    ⟨hzI, collapseRel_trans' hC (classLo_mem hC s).2 hrel⟩
  have hzIcc : z ∈ Icc (classLo U s) (classHi U s) :=
    (congrArg (fun S => z ∈ S) (classSet_eq_Icc hC s)).mp hzC
  linarith [hzIcc.1, hz_lt]

private lemma classHi_not_mem_U (hC : IsCollapsible U) (s : I) : classHi U s ∉ U := by
  intro hhiU
  have hhi1 : classHi U s < 1 := (hC.subset hhiU).2
  have hhi0 : (0 : ℝ) ≤ classHi U s := (classHi_I hC s).1
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hC.isOpen (classHi U s) hhiU
  let ε : ℝ := min r (1 - classHi U s) / 2
  have hεpos : 0 < ε := by
    have hmin : 0 < min r (1 - classHi U s) := lt_min hrpos (by linarith)
    dsimp [ε]; linarith
  have hεr : ε < r := by
    have hmin : min r (1 - classHi U s) ≤ r := min_le_left _ _
    dsimp [ε]; linarith
  have hεle : ε ≤ (1 - classHi U s) / 2 := by
    have hmin : min r (1 - classHi U s) ≤ 1 - classHi U s := min_le_right _ _
    dsimp [ε]; linarith
  let z : ℝ := classHi U s + ε
  have hd_lt : classHi U s < z := by dsimp [z]; linarith
  have hzI : z ∈ I := by
    refine ⟨?_, ?_⟩
    · dsimp [z]; linarith
    · dsimp [z]; linarith
  have hIoo : Ioo (classHi U s) z ⊆ U := by
    intro w hw
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq]
    have hpos : 0 < w - classHi U s := by linarith [hw.1]
    rw [abs_of_pos hpos]
    dsimp [z] at hw
    linarith [hw.2, hεr]
  have hrel : collapseRel U (classHi U s) z :=
    Or.inr (Or.inl ⟨by dsimp [z]; linarith, hIoo⟩)
  have hzC : z ∈ classSet U s :=
    ⟨hzI, collapseRel_trans' hC (classHi_mem hC s).2 hrel⟩
  have hzIcc : z ∈ Icc (classLo U s) (classHi U s) :=
    (congrArg (fun S => z ∈ S) (classSet_eq_Icc hC s)).mp hzC
  linarith [hzIcc.2, hd_lt]

omit [T2Space X] in
private lemma alpha_classLo_eq_alpha_classHi (hU : IsLoopCancellation γ U)
    (hC : IsCollapsible U) (s : I) :
    γ.extend (classLo U s) = γ.extend (classHi U s) := by
  rcases eq_or_lt_of_le (classLo_le_classHi (U := U) s) with heq | hlt
  · rw [heq]
  · have hrel : collapseRel U (classLo U s) (classHi U s) :=
      collapseRel_trans' hC (collapseRel_symm (classLo_mem hC s).2) (classHi_mem hC s).2
    have hIoo : Ioo (classLo U s) (classHi U s) ⊆ U := (collapseRel_of_lt hlt).mp hrel
    exact hU.2.2 (classLo U s) (classHi U s) hlt hIoo
      (classLo_not_mem_U hC s) (classHi_not_mem_U hC s)

/-- The reduction of a path after collapsing the loops of `U`. -/
private noncomputable def reduced (U : Set ℝ) (γ : Path x y) : I → X :=
  fun t => γ.extend (classLo U t)

omit [T2Space X] in
private lemma reduced_eq_of_rel (hC : IsCollapsible U) {s t : I}
    (hrel : collapseRel U (s : ℝ) (t : ℝ)) : reduced U γ s = reduced U γ t := by
  simp only [reduced, classLo_eq_of_rel hC hrel]

omit [T2Space X] in
private lemma reduced_eq_alpha_hi (hU : IsLoopCancellation γ U) (hC : IsCollapsible U) (s : I) :
    reduced U γ s = γ.extend (classHi U s) :=
  alpha_classLo_eq_alpha_classHi hU hC s

omit [T2Space X] in
private lemma reduced_eventuallyEq_of_mem_U (hC : IsCollapsible U) {t : I}
    (htU : (t : ℝ) ∈ U) : ∀ᶠ s in 𝓝 t, reduced U γ s = reduced U γ t := by
  have hne_lo : classLo U t ≠ (t : ℝ) := by
    intro h
    exact classLo_not_mem_U hC t (h ▸ htU)
  have hne_hi : classHi U t ≠ (t : ℝ) := by
    intro h
    exact classHi_not_mem_U hC t (h ▸ htU)
  have hlo_lt : classLo U t < (t : ℝ) :=
    lt_of_le_of_ne (classLo_le_self (U := U) t) hne_lo
  have hlt_hi : (t : ℝ) < classHi U t :=
    lt_of_le_of_ne (self_le_classHi (U := U) t) (Ne.symm hne_hi)
  have hopen : IsOpen {s : I | (s : ℝ) ∈ Ioo (classLo U t) (classHi U t)} :=
    isOpen_Ioo.preimage continuous_subtypeVal
  have htmem : t ∈ {s : I | (s : ℝ) ∈ Ioo (classLo U t) (classHi U t)} :=
    ⟨hlo_lt, hlt_hi⟩
  filter_upwards [hopen.mem_nhds htmem] with s hs
  have hsC : (s : ℝ) ∈ classSet U t :=
    mem_classSet_of_between hC t (le_of_lt hs.1) (le_of_lt hs.2)
  exact reduced_eq_of_rel hC (collapseRel_symm hsC.2)

omit [T2Space X] in
private lemma reduced_continuousAt_of_not_mem_U (hU : IsLoopCancellation γ U)
    (hC : IsCollapsible U) {t : I} (htU : (t : ℝ) ∉ U) :
    ContinuousAt (reduced U γ) t := by
  have hαt : reduced U γ t = γ.extend (t : ℝ) := by
    rcases eq_or_lt_of_le (classLo_le_self (U := U) t) with heq | hlt
    · simp [reduced, heq]
    · have hIoo : Ioo (classLo U t) (t : ℝ) ⊆ U :=
        (collapseRel_of_lt hlt).mp (collapseRel_symm (classLo_mem hC t).2)
      have h := hU.2.2 (classLo U t) (t : ℝ) hlt hIoo (classLo_not_mem_U hC t) htU
      simpa [reduced] using h
  rw [ContinuousAt]
  intro V hV
  rw [Filter.mem_map]
  have hVα : V ∈ 𝓝 (γ.extend (t : ℝ)) := by rwa [hαt] at hV
  have hpre : γ.extend ⁻¹' V ∈ 𝓝 (t : ℝ) :=
    (γ.continuous_extend.continuousAt (x := (t : ℝ))).preimage_mem_nhds hVα
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hW : Metric.ball (t : I) δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδpos
  filter_upwards [hW] with s hs
  change reduced U γ s ∈ V
  have hdist : |(s : ℝ) - (t : ℝ)| < δ := by
    have h1 : dist (s : I) t < δ := hs
    have h2 : dist (s : ℝ) (t : ℝ) < δ := by simpa [Subtype.dist_eq] using h1
    simpa [Real.dist_eq] using h2
  have hds : (s : ℝ) - (t : ℝ) < δ := (abs_lt.mp hdist).2
  have hdt : (t : ℝ) - (s : ℝ) < δ := by linarith [(abs_lt.mp hdist).1]
  by_cases hst : (s : ℝ) = (t : ℝ)
  · have hseq : s = t := Subtype.ext hst
    rw [hseq]
    exact mem_of_mem_nhds hV
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · by_cases hrel : collapseRel U (s : ℝ) (t : ℝ)
    · rw [reduced_eq_of_rel hC hrel]
      exact mem_of_mem_nhds hV
    · have hhi : classHi U s < classLo U t :=
        classHi_lt_classLo_of_lt_not_rel hC hlt hrel
      have hhi_le_t : classHi U s ≤ (t : ℝ) :=
        hhi.le.trans (classLo_le_self (U := U) t)
      have hhi_ge_s : (s : ℝ) ≤ classHi U s := self_le_classHi (U := U) s
      have hclose : |(classHi U s) - (t : ℝ)| < δ := by
        rw [abs_of_nonpos (by linarith)]
        linarith [hhi_ge_s, hdt]
      have hmem : (classHi U s) ∈ Metric.ball (t : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hclose
      have hVmem : γ.extend (classHi U s) ∈ V := hball hmem
      rw [reduced_eq_alpha_hi hU hC s]
      exact hVmem
  · by_cases hrel : collapseRel U (t : ℝ) (s : ℝ)
    · rw [reduced_eq_of_rel hC (collapseRel_symm hrel)]
      exact mem_of_mem_nhds hV
    · have hlo : classHi U t < classLo U s :=
        classHi_lt_classLo_of_lt_not_rel hC hgt hrel
      have hge_t : (t : ℝ) ≤ classHi U t := self_le_classHi (U := U) t
      have hle_s : classLo U s ≤ (s : ℝ) := classLo_le_self (U := U) s
      have hclose : |(classLo U s) - (t : ℝ)| < δ := by
        rw [abs_of_pos (by linarith)]
        linarith [hle_s, hds]
      have hmem : (classLo U s) ∈ Metric.ball (t : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hclose
      exact hball hmem

omit [T2Space X] in
private lemma reduced_continuous (hU : IsLoopCancellation γ U) (hC : IsCollapsible U) :
    Continuous (reduced U γ) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases htU : (t : ℝ) ∈ U
  · exact Filter.EventuallyEq.continuousAt (y := reduced U γ t)
      (reduced_eventuallyEq_of_mem_U hC htU)
  · exact reduced_continuousAt_of_not_mem_U hU hC htU

omit [T2Space X] in
private lemma reduced_eq_extend_of_not_mem_U (hU : IsLoopCancellation γ U)
    (hC : IsCollapsible U) {t : I} (htU : (t : ℝ) ∉ U) :
    reduced U γ t = γ.extend (t : ℝ) := by
  rcases eq_or_lt_of_le (classLo_le_self (U := U) t) with heq | hlt
  · simp [reduced, heq]
  · have hIoo : Ioo (classLo U t) (t : ℝ) ⊆ U :=
      (collapseRel_of_lt hlt).mp (collapseRel_symm (classLo_mem hC t).2)
    have h := hU.2.2 (classLo U t) (t : ℝ) hlt hIoo (classLo_not_mem_U hC t) htU
    simpa [reduced] using h

end ReducedPath

/-! ## Assembling the reduced path -/

section Assembly

variable {x y : X} {γ : Path x y} {U : Set ℝ}

omit [T2Space X] in
private noncomputable def collapseMapICont (hC : IsCollapsible U) (hproper : U ≠ Ioo 0 1) :
    C(I, I) :=
  ⟨collapseMapI hC hproper, collapseMapI_continuous hC hproper⟩

omit [T2Space X] in
private lemma collapseMapICont_isQuotientMap (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) :
    Topology.IsQuotientMap (collapseMapICont hC hproper) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (by simpa [collapseMapICont] using collapseMapI_surjective hC hproper)
    (collapseMapICont hC hproper).continuous

omit [T2Space X] in
private lemma reduced_factorsThrough (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) :
    Function.FactorsThrough (reduced U γ) (collapseMapICont hC hproper) := by
  intro s t hst
  have hst' : collapseMapI hC hproper s = collapseMapI hC hproper t := by
    simpa [collapseMapICont] using hst
  exact reduced_eq_of_rel hC ((collapseMapI_eq_iff hC hproper).mp hst')

omit [T2Space X] in
private noncomputable def reducedCont (hU : IsLoopCancellation γ U) (hC : IsCollapsible U) :
    C(I, X) :=
  ⟨reduced U γ, reduced_continuous hU hC⟩

omit [T2Space X] in
private noncomputable def deltaCont (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) : C(I, X) :=
  (collapseMapICont_isQuotientMap hC hproper).lift (reducedCont hU hC)
    (reduced_factorsThrough hC hproper)

omit [T2Space X] in
private lemma deltaCont_comp (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) :
    (deltaCont hU hC hproper).comp (collapseMapICont hC hproper) = reducedCont hU hC :=
  (collapseMapICont_isQuotientMap hC hproper).lift_comp _ _

omit [T2Space X] in
private lemma deltaCont_apply (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) (t : I) :
    deltaCont hU hC hproper (collapseMapI hC hproper t) = reduced U γ t := by
  have h := DFunLike.congr_fun (deltaCont_comp hU hC hproper) t
  simpa [collapseMapICont, reducedCont] using h

omit [T2Space X] in
private lemma classLo_zeroI (hC : IsCollapsible U) : classLo U zeroI = (0 : ℝ) := by
  have hle := classLo_le_self (U := U) zeroI
  have hge := (classLo_I hC zeroI).1
  exact le_antisymm (by simpa [zeroI] using hle) (by simpa [zeroI] using hge)

omit [T2Space X] in
private lemma classHi_oneI (hC : IsCollapsible U) : classHi U oneI = (1 : ℝ) := by
  have hle := self_le_classHi (U := U) oneI
  have hge := (classHi_I hC oneI).2
  exact le_antisymm (by simpa [oneI] using hge) (by simpa [oneI] using hle)

omit [T2Space X] in
private lemma reduced_zeroI (hC : IsCollapsible U) : reduced U γ zeroI = x := by
  simp [reduced, classLo_zeroI hC, γ.extend_zero]

omit [T2Space X] in
private lemma reduced_oneI (hU : IsLoopCancellation γ U) (hC : IsCollapsible U) :
    reduced U γ oneI = y := by
  rw [reduced_eq_alpha_hi hU hC oneI, classHi_oneI hC]
  simp

omit [T2Space X] in
private lemma deltaCont_zero (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) : deltaCont hU hC hproper 0 = x := by
  have h := deltaCont_apply hU hC hproper zeroI
  rw [collapseMapI_zero hC hproper, reduced_zeroI hC] at h
  simpa [zeroI] using h

omit [T2Space X] in
private lemma deltaCont_one (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) : deltaCont hU hC hproper 1 = y := by
  have h := deltaCont_apply hU hC hproper oneI
  rw [collapseMapI_one hC hproper, reduced_oneI hU hC] at h
  simpa [oneI] using h

omit [T2Space X] in
private noncomputable def deltaPath (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) : Path x y where
  toFun := deltaCont hU hC hproper
  continuous_toFun := (deltaCont hU hC hproper).continuous
  source' := deltaCont_zero hU hC hproper
  target' := deltaCont_one hU hC hproper

omit [T2Space X] in
private lemma range_deltaPath_subset (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1) : range (deltaPath hU hC hproper) ⊆ range γ := by
  rintro z ⟨s, rfl⟩
  obtain ⟨t, rfl⟩ := collapseMapI_surjective hC hproper s
  have hval : deltaPath hU hC hproper (collapseMapI hC hproper t) = reduced U γ t :=
    deltaCont_apply hU hC hproper t
  rw [hval, reduced]
  rw [← γ.extend_range]
  exact mem_range_self _

omit [T2Space X] in
private lemma deltaPath_no_collision (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1)
    (hmax : ∀ V : Set ℝ, IsLoopCancellation γ V → U ⊆ V → V ⊆ U)
    {s t : I} (hlt : s < t) :
    deltaPath hU hC hproper s ≠ deltaPath hU hC hproper t := by
  intro hδ
  let A : Set I := {u : I | s ≤ collapseMapI hC hproper u ∧ collapseMapI hC hproper u ≤ t}
  have hAne : A.Nonempty := by
    obtain ⟨u, hu⟩ := collapseMapI_surjective hC hproper s
    refine ⟨u, ?_⟩
    simp only [A, mem_ofPred_eq]
    rw [hu]
    exact ⟨le_rfl, hlt.le⟩
  have hAclosed : IsClosed A := by
    have hpre : A = (collapseMapI hC hproper) ⁻¹' Icc s t := rfl
    rw [hpre]
    exact isClosed_Icc.preimage (collapseMapI_continuous hC hproper)
  let c : I := sInf A
  let d : I := sSup A
  have hcA : c ∈ A := hAclosed.sInf_mem hAne
  have hdA : d ∈ A := hAclosed.sSup_mem hAne
  have hΓc : collapseMapI hC hproper c = s := by
    have hle : collapseMapI hC hproper c ≤ s := by
      obtain ⟨u, hu⟩ := collapseMapI_surjective hC hproper s
      have huA : u ∈ A := by
        simp only [A, mem_ofPred_eq]
        rw [hu]
        exact ⟨le_rfl, hlt.le⟩
      have hcu : c ≤ u := sInf_le huA
      have hmono := collapseMapI_mono hC hproper hcu
      simpa [hu] using hmono
    exact le_antisymm hle hcA.1
  have hΓd : collapseMapI hC hproper d = t := by
    have hge : t ≤ collapseMapI hC hproper d := by
      obtain ⟨u, hu⟩ := collapseMapI_surjective hC hproper t
      have huA : u ∈ A := by
        simp only [A, mem_ofPred_eq]
        rw [hu]
        exact ⟨hlt.le, le_rfl⟩
      have hud : u ≤ d := le_sSup huA
      have hmono := collapseMapI_mono hC hproper hud
      simpa [hu] using hmono
    exact le_antisymm hdA.2 hge
  have hcd : c < d := by
    by_contra hnot
    have hdc : d ≤ c := le_of_not_gt hnot
    have hmono := collapseMapI_mono hC hproper hdc
    rw [hΓc, hΓd] at hmono
    exact not_lt_of_ge hmono hlt
  have hcU : (c : ℝ) ∉ U := by
    intro hcU
    have hlo_lt : classLo U c < (c : ℝ) := by
      refine lt_of_le_of_ne (classLo_le_self (U := U) c) ?_
      intro heq
      exact classLo_not_mem_U hC c (by rwa [← heq] at hcU)
    let u : I := ⟨(classLo U c + (c : ℝ)) / 2, by
      refine ⟨?_, ?_⟩
      · linarith [(classLo_I hC c).1, c.property.1]
      · linarith [c.property.2, hlo_lt]⟩
    have huc : (u : ℝ) < (c : ℝ) := by dsimp [u]; linarith
    have huC : (u : ℝ) ∈ classSet U c := by
      refine mem_classSet_of_between hC c ?_ ?_
      · dsimp [u]; linarith
      · dsimp [u]; linarith [self_le_classHi (U := U) c]
    have huΓ : collapseMapI hC hproper u = s := by
      have hrel : collapseRel U (c : ℝ) (u : ℝ) := huC.2
      have heq := (collapseMapI_eq_iff hC hproper).mpr hrel
      rw [hΓc] at heq
      exact heq.symm
    have huA : u ∈ A := by
      simp only [A, mem_ofPred_eq]
      rw [huΓ]
      exact ⟨le_rfl, hlt.le⟩
    have hcu : c ≤ u := sInf_le huA
    exact not_lt_of_ge hcu huc
  have hdU : (d : ℝ) ∉ U := by
    intro hdU
    have hlt_hi : (d : ℝ) < classHi U d := by
      refine lt_of_le_of_ne (self_le_classHi (U := U) d) ?_
      intro heq
      exact classHi_not_mem_U hC d (by rwa [heq] at hdU)
    let u : I := ⟨((d : ℝ) + classHi U d) / 2, by
      refine ⟨?_, ?_⟩
      · linarith [d.property.1, hlt_hi]
      · linarith [(classHi_I hC d).2, d.property.2]⟩
    have hdu : (d : ℝ) < (u : ℝ) := by dsimp [u]; linarith
    have huC : (u : ℝ) ∈ classSet U d := by
      refine mem_classSet_of_between hC d ?_ ?_
      · dsimp [u]; linarith [classLo_le_self (U := U) d]
      · dsimp [u]; linarith
    have huΓ : collapseMapI hC hproper u = t := by
      have hrel : collapseRel U (d : ℝ) (u : ℝ) := huC.2
      have heq := (collapseMapI_eq_iff hC hproper).mpr hrel
      rw [hΓd] at heq
      exact heq.symm
    have huA : u ∈ A := by
      simp only [A, mem_ofPred_eq]
      rw [huΓ]
      exact ⟨hlt.le, le_rfl⟩
    have hud : u ≤ d := le_sSup huA
    exact not_lt_of_ge hud hdu
  have hred_eq : reduced U γ c = reduced U γ d := by
    have hδ' : deltaCont hU hC hproper (collapseMapI hC hproper c) =
        deltaCont hU hC hproper (collapseMapI hC hproper d) := by
      simpa [deltaPath, hΓc, hΓd] using hδ
    rw [deltaCont_apply hU hC hproper c, deltaCont_apply hU hC hproper d] at hδ'
    exact hδ'
  have hαeq : γ.extend (c : ℝ) = γ.extend (d : ℝ) := by
    rw [← reduced_eq_extend_of_not_mem_U hU hC hcU,
      ← reduced_eq_extend_of_not_mem_U hU hC hdU]
    exact hred_eq
  have hU' : IsLoopCancellation γ (U ∪ Ioo (c : ℝ) (d : ℝ)) :=
    isLoopCancellation_union_Ioo hU hcd hcU hdU hαeq c.property.1 d.property.2
  have hback : U ∪ Ioo (c : ℝ) (d : ℝ) ⊆ U := hmax _ hU' subset_union_left
  have hnotsub : ¬ Ioo (c : ℝ) (d : ℝ) ⊆ U := by
    intro hsub
    have hrel : collapseRel U (c : ℝ) (d : ℝ) := Or.inr (Or.inl ⟨hcd, hsub⟩)
    have hΓeq : collapseMapI hC hproper c = collapseMapI hC hproper d :=
      (collapseMapI_eq_iff hC hproper).mpr hrel
    rw [hΓc, hΓd] at hΓeq
    exact (ne_of_lt hlt) hΓeq
  obtain ⟨z, hzcd, hzU⟩ : ∃ z ∈ Ioo (c : ℝ) (d : ℝ), z ∉ U := by
    by_contra hcon
    apply hnotsub
    intro z hz
    by_contra hzU
    exact hcon ⟨z, hz, hzU⟩
  exact hzU (hback (Or.inr hzcd))

omit [T2Space X] in
private lemma deltaPath_injective (hU : IsLoopCancellation γ U) (hC : IsCollapsible U)
    (hproper : U ≠ Ioo 0 1)
    (hmax : ∀ V : Set ℝ, IsLoopCancellation γ V → U ⊆ V → V ⊆ U) :
    Function.Injective (deltaPath hU hC hproper) := by
  intro s t heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact deltaPath_no_collision hU hC hproper hmax hlt heq
  · exact deltaPath_no_collision hU hC hproper hmax hgt heq.symm

end Assembly

/-! ## Extracting an injective path -/

/-- **Arc extraction in a Hausdorff space.** A path between distinct points of a Hausdorff space
contains an injective path between the same endpoints. -/
theorem exists_injective_path {x y : X} (γ : Path x y) (hxy : x ≠ y) :
    ∃ δ : Path x y, Function.Injective δ ∧ range δ ⊆ range γ := by
  obtain ⟨U, hU, hC, hmax⟩ := exists_maximal_isLoopCancellation_collapsible γ
  have hproper : U ≠ Ioo 0 1 := by
    intro hUfull
    have h0U : (0 : ℝ) ∉ U := by rw [hUfull]; simp
    have h1U : (1 : ℝ) ∉ U := by rw [hUfull]; simp
    have hEq := hU.2.2 0 1 (by norm_num) (by rw [hUfull])
      h0U h1U
    exact hxy (γ.extend_zero.symm.trans (hEq.trans γ.extend_one))
  refine ⟨deltaPath hU hC hproper, deltaPath_injective hU hC hproper hmax,
    range_deltaPath_subset hU hC hproper⟩

end Path

end

end
