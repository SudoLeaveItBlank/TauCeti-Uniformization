/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutPresentationFromTameRay

/-!
# Auxiliary topology of the local cut models

This file proves the local separation facts for the tame cut spaces `cutY R hbd i` used to show
that the tame cut space `TameCutSpace R hbd` is Hausdorff.

For the base local cut model and the interior local cut model the local cut space is a disjoint
union of two closed half-planes (a summand `Sum.inl` and a summand `Sum.inr`).  On each summand
the folding map is injective.  We prove:

* `tameBase_q_cross`, `tameInt_q_cross`: points in different summands over the same point of `Z`
  lie over the ray;
* `tameBase_ray_preimage_interior_empty`, `tameInt_ray_preimage_interior_empty`: the preimage of
  the ray has empty interior in the local cut space;
* `injective_tameCutMk_sigma`: the quotient map is injective on every local cut space.

These facts are combined in `CutNormality` to prove `T2Space (TameCutSpace R hbd)`.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

/-! ### Injectivity from two open sides -/

lemma injective_of_two_open_sides {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {π : X → Y} (hπ_cont : Continuous π) (hπ_open : IsOpenMap π)
    {q : Y → Z} {f : X → Z} (hf : f = q ∘ π) {ray : Set Z}
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hfinjU : Set.InjOn f U) (hfinjV : Set.InjOn f V)
    (hcross : ∀ x ∈ U, ∀ y ∈ V, f x = f y → f x ∈ ray)
    (hempty : interior (f ⁻¹' ray) = ∅) :
    Function.Injective π := by
  intro a b hab
  by_contra hne
  have hf_eq : f a = f b := by rw [hf]; exact congrArg q hab
  have ha_mem : a ∈ U ∪ V := by rw [hcover]; exact mem_univ a
  have hb_mem : b ∈ U ∪ V := by rw [hcover]; exact mem_univ b
  have hnotUU : ¬ (a ∈ U ∧ b ∈ U) := fun h => hne (hfinjU h.1 h.2 hf_eq)
  have hnotVV : ¬ (a ∈ V ∧ b ∈ V) := fun h => hne (hfinjV h.1 h.2 hf_eq)
  have hopp : (a ∈ U ∧ b ∈ V) ∨ (b ∈ U ∧ a ∈ V) := by
    rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
    · exact absurd ⟨ha, hb⟩ hnotUU
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact absurd ⟨ha, hb⟩ hnotVV
  let W : Set Y := π '' U ∩ π '' V
  have hWopen : IsOpen W := (hπ_open U hU).inter (hπ_open V hV)
  have hWsub : W ⊆ q ⁻¹' ray := by
    rintro w ⟨⟨x, hxU, rfl⟩, ⟨y, hyV, hxy⟩⟩
    change q (π x) ∈ ray
    have hx_eq : f x = f y := by
      rw [hf]; change q (π x) = q (π y); rw [hxy]
    have hmem := hcross x hxU y hyV hx_eq
    rwa [hf] at hmem
  have hpreopen : IsOpen (π ⁻¹' W) := hWopen.preimage hπ_cont
  have hpresub : π ⁻¹' W ⊆ f ⁻¹' ray := by
    intro x hx
    change f x ∈ ray
    rw [hf]
    exact hWsub hx
  have hOsub : π ⁻¹' W ⊆ interior (f ⁻¹' ray) := interior_maximal hpresub hpreopen
  have hapre : a ∈ π ⁻¹' W := by
    rcases hopp with ⟨haU, hbV⟩ | ⟨hbU, haV⟩
    · exact ⟨⟨a, haU, rfl⟩, ⟨b, hbV, by rw [← hab]⟩⟩
    · exact ⟨⟨b, hbU, by rw [hab]⟩, ⟨a, haV, rfl⟩⟩
  have : a ∈ interior (f ⁻¹' ray) := hOsub hapre
  rw [hempty] at this
  exact this



/-! ### Perturbation in the local models -/

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z] {bd : Set Z}
  {p : Z}

variable (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)

@[expose] def halfPlaneAt (m : HalfPlaneModel) (t : ℝ) : HalfPlaneModel :=
  ⟨(m.val.1, t), by simpa using m.property⟩

lemma halfPlaneAt_snd (m : HalfPlaneModel) (t : ℝ) : (halfPlaneAt m t).val.2 = t := rfl

lemma dist_halfPlaneAt (m : HalfPlaneModel) (t : ℝ) (hm0 : m.val.2 = 0) :
    dist (halfPlaneAt m t) m = |t| := by
  rw [Subtype.dist_eq, Prod.dist_eq]
  have h1 : (halfPlaneAt m t).val.1 = m.val.1 := rfl
  simp [halfPlaneAt_snd, hm0, h1]

lemma exists_perturb_halfPlane_pos {T W : Set HalfPlaneModel} (hT : IsOpen T) (hW : IsOpen W)
    {m : HalfPlaneModel} (hmT : m ∈ T) (hmW : m ∈ W) (hm0 : m.val.2 = 0) :
    ∃ t : ℝ, 0 < t ∧ halfPlaneAt m t ∈ T ∧ halfPlaneAt m t ∈ W := by
  obtain ⟨εT, hεT, hballT⟩ := Metric.isOpen_iff.mp hT m hmT
  obtain ⟨εW, hεW, hballW⟩ := Metric.isOpen_iff.mp hW m hmW
  have hpos : 0 < min εT εW / 2 := by positivity
  refine ⟨min εT εW / 2, hpos, hballT ?_, hballW ?_⟩
  · rw [Metric.mem_ball, dist_halfPlaneAt m _ hm0, abs_of_pos hpos]
    have := min_le_left εT εW
    linarith
  · rw [Metric.mem_ball, dist_halfPlaneAt m _ hm0, abs_of_pos hpos]
    have := min_le_right εT εW
    linarith

lemma exists_perturb_halfPlane_neg {T W : Set HalfPlaneModel} (hT : IsOpen T) (hW : IsOpen W)
    {m : HalfPlaneModel} (hmT : m ∈ T) (hmW : m ∈ W) (hm0 : m.val.2 = 0) :
    ∃ t : ℝ, t < 0 ∧ halfPlaneAt m t ∈ T ∧ halfPlaneAt m t ∈ W := by
  obtain ⟨εT, hεT, hballT⟩ := Metric.isOpen_iff.mp hT m hmT
  obtain ⟨εW, hεW, hballW⟩ := Metric.isOpen_iff.mp hW m hmW
  have hpos : 0 < min εT εW / 2 := by positivity
  refine ⟨-(min εT εW / 2), by linarith, hballT ?_, hballW ?_⟩
  · rw [Metric.mem_ball, dist_halfPlaneAt m _ hm0, abs_neg, abs_of_pos hpos]
    have := min_le_left εT εW
    linarith
  · rw [Metric.mem_ball, dist_halfPlaneAt m _ hm0, abs_neg, abs_of_pos hpos]
    have := min_le_right εT εW
    linarith



/-! ### The base local cut model -/

lemma tameBase_q_val (y : cutY R hbd (some none)) :
    (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z) =
      (goodBaseChart R).symm (baseLocalCutGluing.q y.val) := by
  rw [tameLocalCutGluing_q_eq R hbd (some none)]
  exact cutGluing_base_q_apply R hbd y

lemma tameBase_mem_ray_iff (y : cutY R hbd (some none)) :
    (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z) ∈
        range R.ray.rho ↔
      (baseLocalCutGluing.q y.val).val.2 = 0 := by
  rw [tameBase_q_val R hbd y]
  have hzsrc : (goodBaseChart R).symm (baseLocalCutGluing.q y.val) ∈ (goodBaseChart R).source :=
    (goodBaseChart R).map_target y.property
  rw [goodBaseChart_mem_ray_iff R hzsrc, (goodBaseChart R).right_inv y.property]

@[expose] def baseUpper : Set (cutY R hbd (some none)) :=
  {y | ∃ a : ↥Qup, y.val = Sum.inl a}

@[expose] def baseLower : Set (cutY R hbd (some none)) :=
  {y | ∃ b : ↥Qdown, y.val = Sum.inr b}

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_baseUpper : IsOpen (baseUpper R hbd) := by
  have hU : IsOpen ((Sum.inl '' (univ : Set ↥Qup)) : Set (↥Qup ⊕ ↥Qdown)) := by
    simpa using (isOpenMap_inl (X := ↥Qup) (Y := ↥Qdown) (U := (univ : Set ↥Qup)) isOpen_univ)
  have h : baseUpper R hbd =
      (Subtype.val : cutY R hbd (some none) → (↥Qup ⊕ ↥Qdown)) ⁻¹'
        (Sum.inl '' (univ : Set ↥Qup)) := by
    ext y
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, mem_univ _, ha.symm⟩
    · rintro ⟨a, _, hya⟩; exact ⟨a, hya.symm⟩
  rw [h]
  exact hU.preimage continuous_subtypeVal

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_baseLower : IsOpen (baseLower R hbd) := by
  have hU : IsOpen ((Sum.inr '' (univ : Set ↥Qdown)) : Set (↥Qup ⊕ ↥Qdown)) := by
    simpa using (isOpenMap_inr (X := ↥Qup) (Y := ↥Qdown) (U := (univ : Set ↥Qdown)) isOpen_univ)
  have h : baseLower R hbd =
      (Subtype.val : cutY R hbd (some none) → (↥Qup ⊕ ↥Qdown)) ⁻¹'
        (Sum.inr '' (univ : Set ↥Qdown)) := by
    ext y
    constructor
    · rintro ⟨b, hb⟩; exact ⟨b, mem_univ _, hb.symm⟩
    · rintro ⟨b, _, hyb⟩; exact ⟨b, hyb.symm⟩
  rw [h]
  exact hU.preimage continuous_subtypeVal

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma baseUpper_union_baseLower : baseUpper R hbd ∪ baseLower R hbd = univ := by
  ext y
  simp only [mem_union, mem_univ, iff_true]
  rcases y with ⟨y, hy⟩
  rcases y with a | b
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

lemma base_q_injOn_upper :
    Set.InjOn (fun y : cutY R hbd (some none) =>
      (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z))
      (baseUpper R hbd) := by
  intro y1 hy1 y2 hy2 hq
  obtain ⟨a1, h1⟩ := hy1
  obtain ⟨a2, h2⟩ := hy2
  have hsymm : (goodBaseChart R).symm (baseLocalCutGluing.q y1.val) =
      (goodBaseChart R).symm (baseLocalCutGluing.q y2.val) := by
    rw [← tameBase_q_val R hbd y1, ← tameBase_q_val R hbd y2]
    exact hq
  have hm : baseLocalCutGluing.q y1.val = baseLocalCutGluing.q y2.val := by
    have h := congrArg (goodBaseChart R) hsymm
    simpa [(goodBaseChart R).right_inv y1.property,
      (goodBaseChart R).right_inv y2.property] using h
  rw [h1, baseLocalCutGluing_q_inl, h2, baseLocalCutGluing_q_inl] at hm
  have ha : a1 = a2 := Subtype.ext hm
  exact Subtype.ext (by rw [h1, h2, ha])

lemma base_q_injOn_lower :
    Set.InjOn (fun y : cutY R hbd (some none) =>
      (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z))
      (baseLower R hbd) := by
  intro y1 hy1 y2 hy2 hq
  obtain ⟨b1, h1⟩ := hy1
  obtain ⟨b2, h2⟩ := hy2
  have hsymm : (goodBaseChart R).symm (baseLocalCutGluing.q y1.val) =
      (goodBaseChart R).symm (baseLocalCutGluing.q y2.val) := by
    rw [← tameBase_q_val R hbd y1, ← tameBase_q_val R hbd y2]
    exact hq
  have hm : baseLocalCutGluing.q y1.val = baseLocalCutGluing.q y2.val := by
    have h := congrArg (goodBaseChart R) hsymm
    simpa [(goodBaseChart R).right_inv y1.property,
      (goodBaseChart R).right_inv y2.property] using h
  rw [h1, baseLocalCutGluing_q_inr, h2, baseLocalCutGluing_q_inr] at hm
  have hb : b1 = b2 := Subtype.ext hm
  exact Subtype.ext (by rw [h1, h2, hb])

lemma base_q_cross (y1 y2 : cutY R hbd (some none)) (hy1 : y1 ∈ baseUpper R hbd)
    (hy2 : y2 ∈ baseLower R hbd)
    (hq : (((tameLocalCutGluing R hbd (some none)).q y1 : ↥(goodBaseChart R).source) : Z) =
      (((tameLocalCutGluing R hbd (some none)).q y2 : ↥(goodBaseChart R).source) : Z)) :
    (((tameLocalCutGluing R hbd (some none)).q y1 : ↥(goodBaseChart R).source) : Z) ∈
      range R.ray.rho := by
  obtain ⟨a1, h1⟩ := hy1
  obtain ⟨b2, h2⟩ := hy2
  have hsymm : (goodBaseChart R).symm (baseLocalCutGluing.q y1.val) =
      (goodBaseChart R).symm (baseLocalCutGluing.q y2.val) := by
    rw [← tameBase_q_val R hbd y1, ← tameBase_q_val R hbd y2]
    exact hq
  have hm : baseLocalCutGluing.q y1.val = baseLocalCutGluing.q y2.val := by
    have h := congrArg (goodBaseChart R) hsymm
    simpa [(goodBaseChart R).right_inv y1.property,
      (goodBaseChart R).right_inv y2.property] using h
  rw [h1, baseLocalCutGluing_q_inl, h2, baseLocalCutGluing_q_inr] at hm
  have hcoord : (a1.val).val.2 = (b2.val).val.2 := by
    have := congrArg (fun m : HalfPlaneModel => m.val.2) hm
    simpa using this
  have ha : 0 ≤ (a1.val).val.2 := a1.property
  have hb : (b2.val).val.2 ≤ 0 := b2.property
  have hzero : (a1.val).val.2 = 0 := le_antisymm (hcoord ▸ hb) ha
  rw [tameBase_mem_ray_iff R hbd y1, h1, baseLocalCutGluing_q_inl]
  exact hzero





lemma base_ray_preimage_interior_empty :
    interior {y : cutY R hbd (some none) |
      (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z) ∈
        range R.ray.rho} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have hyS : (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z) ∈
      range R.ray.rho := interior_subset (s := {y : cutY R hbd (some none) |
        (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z) ∈
          range R.ray.rho}) hy
  obtain ⟨O, hOsub, hOopen, hyO⟩ := mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨O', hO'open, hO'pre⟩ := isOpen_induced_iff.mp hOopen
  change (Subtype.val : cutY R hbd (some none) → (↥Qup ⊕ ↥Qdown)) ⁻¹' O' = O at hO'pre
  have hyO' : y.val ∈ O' := by
    have : y ∈ (Subtype.val : cutY R hbd (some none) → (↥Qup ⊕ ↥Qdown)) ⁻¹' O' := by
      rw [hO'pre]; exact hyO
    exact this
  rcases y with ⟨yv, hyv⟩
  rcases yv with a | b
  · -- upper side
    have hmT : (a : HalfPlaneModel) ∈ (goodBaseChart R).target := by
      simpa [baseLocalCutGluing_q_inl] using hyv
    have hm0 : (a : HalfPlaneModel).val.2 = 0 := by
      have h := (tameBase_mem_ray_iff R hbd ⟨Sum.inl a, hyv⟩).mp hyS
      simpa [baseLocalCutGluing_q_inl] using h
    have hO'inl : IsOpen (Sum.inl ⁻¹' O') := (isOpen_sum_iff.mp hO'open).1
    obtain ⟨W0, hW0open, hW0pre⟩ := isOpen_induced_iff.mp hO'inl
    have haO : Sum.inl a ∈ O' := hyO'
    have hmW0 : (a : HalfPlaneModel) ∈ W0 := by
      have : a ∈ (Subtype.val : ↥Qup → HalfPlaneModel) ⁻¹' W0 := by
        rw [hW0pre]; exact haO
      exact this
    obtain ⟨t, htpos, hmtT, hmtW⟩ :=
      exists_perturb_halfPlane_pos (T := (goodBaseChart R).target) (W := W0)
        (goodBaseChart R).open_target hW0open hmT hmW0 hm0
    let au : ↥Qup := ⟨halfPlaneAt a.val t, le_of_lt htpos⟩
    let y' : cutY R hbd (some none) := ⟨Sum.inl au, by
      change baseLocalCutGluing.q (Sum.inl au) ∈ (goodBaseChart R).target
      rw [baseLocalCutGluing_q_inl]
      simpa [au] using hmtT⟩
    have hy'O : y' ∈ O := by
      rw [← hO'pre]
      change Sum.inl au ∈ O'
      have : au ∈ Sum.inl ⁻¹' O' := by
        rw [← hW0pre]
        exact hmtW
      exact this
    have hy'not : y' ∉ {y : cutY R hbd (some none) |
        (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z) ∈
          range R.ray.rho} := by
      intro hmem
      have h0 : (baseLocalCutGluing.q y'.val).val.2 = 0 :=
        (tameBase_mem_ray_iff R hbd y').mp hmem
      have hq : baseLocalCutGluing.q y'.val = (↑au : HalfPlaneModel) := by
        change baseLocalCutGluing.q (Sum.inl au) = _
        rw [baseLocalCutGluing_q_inl]
      rw [hq] at h0
      have hau : (↑au : HalfPlaneModel).val.2 = t := rfl
      rw [hau] at h0
      linarith
    exact hy'not (hOsub hy'O)
  · -- lower side
    have hmT : (b : HalfPlaneModel) ∈ (goodBaseChart R).target := by
      simpa [baseLocalCutGluing_q_inr] using hyv
    have hm0 : (b : HalfPlaneModel).val.2 = 0 := by
      have h := (tameBase_mem_ray_iff R hbd ⟨Sum.inr b, hyv⟩).mp hyS
      simpa [baseLocalCutGluing_q_inr] using h
    have hO'inr : IsOpen (Sum.inr ⁻¹' O') := (isOpen_sum_iff.mp hO'open).2
    obtain ⟨W0, hW0open, hW0pre⟩ := isOpen_induced_iff.mp hO'inr
    have hbO : Sum.inr b ∈ O' := hyO'
    have hmW0 : (b : HalfPlaneModel) ∈ W0 := by
      have : b ∈ (Subtype.val : ↥Qdown → HalfPlaneModel) ⁻¹' W0 := by
        rw [hW0pre]; exact hbO
      exact this
    obtain ⟨t, htneg, hmtT, hmtW⟩ :=
      exists_perturb_halfPlane_neg (T := (goodBaseChart R).target) (W := W0)
        (goodBaseChart R).open_target hW0open hmT hmW0 hm0
    let bt : ↥Qdown := ⟨halfPlaneAt b.val t, le_of_lt htneg⟩
    let y' : cutY R hbd (some none) := ⟨Sum.inr bt, by
      change baseLocalCutGluing.q (Sum.inr bt) ∈ (goodBaseChart R).target
      rw [baseLocalCutGluing_q_inr]
      simpa [bt] using hmtT⟩
    have hy'O : y' ∈ O := by
      rw [← hO'pre]
      change Sum.inr bt ∈ O'
      have : bt ∈ Sum.inr ⁻¹' O' := by
        rw [← hW0pre]
        exact hmtW
      exact this
    have hy'not : y' ∉ {y : cutY R hbd (some none) |
        (((tameLocalCutGluing R hbd (some none)).q y : ↥(goodBaseChart R).source) : Z) ∈
          range R.ray.rho} := by
      intro hmem
      have h0 : (baseLocalCutGluing.q y'.val).val.2 = 0 :=
        (tameBase_mem_ray_iff R hbd y').mp hmem
      have hq : baseLocalCutGluing.q y'.val = (↑bt : HalfPlaneModel) := by
        change baseLocalCutGluing.q (Sum.inr bt) = _
        rw [baseLocalCutGluing_q_inr]
      rw [hq] at h0
      have hbt : (↑bt : HalfPlaneModel).val.2 = t := rfl
      rw [hbt] at h0
      linarith
    exact hy'not (hOsub hy'O)



/-! ### The interior local cut model -/

variable (t : ↥(Ioo (0 : ℝ) 1))

lemma dist_snd_perturb (m : ℝ × ℝ) (hm0 : m.2 = 0) {s : ℝ} (hs : 0 < s) :
    dist (m.1, s) m = s := by
  rw [Prod.dist_eq]
  have h1 : dist (m.1) (m.1) = 0 := dist_self _
  have h2 : dist s (m.2) = s := by
    rw [Real.dist_eq, hm0, sub_zero, abs_of_pos hs]
  rw [h1, h2]
  exact max_eq_right (le_of_lt hs)

lemma exists_perturb_pair_pos {T W : Set (ℝ × ℝ)} (hT : IsOpen T) (hW : IsOpen W)
    {m : ℝ × ℝ} (hmT : m ∈ T) (hmW : m ∈ W) (hm0 : m.2 = 0) :
    ∃ s : ℝ, 0 < s ∧ (m.1, s) ∈ T ∧ (m.1, s) ∈ W := by
  obtain ⟨εT, hεT, hballT⟩ := Metric.isOpen_iff.mp hT m hmT
  obtain ⟨εW, hεW, hballW⟩ := Metric.isOpen_iff.mp hW m hmW
  have hpos : 0 < min εT εW / 2 := by positivity
  refine ⟨min εT εW / 2, hpos, hballT ?_, hballW ?_⟩
  · rw [Metric.mem_ball, dist_snd_perturb m hm0 hpos]
    have := min_le_left εT εW
    linarith
  · rw [Metric.mem_ball, dist_snd_perturb m hm0 hpos]
    have := min_le_right εT εW
    linarith

lemma exists_perturb_pair_neg {T W : Set (ℝ × ℝ)} (hT : IsOpen T) (hW : IsOpen W)
    {m : ℝ × ℝ} (hmT : m ∈ T) (hmW : m ∈ W) (hm0 : m.2 = 0) :
    ∃ s : ℝ, s < 0 ∧ (m.1, s) ∈ T ∧ (m.1, s) ∈ W := by
  obtain ⟨εT, hεT, hballT⟩ := Metric.isOpen_iff.mp hT m hmT
  obtain ⟨εW, hεW, hballW⟩ := Metric.isOpen_iff.mp hW m hmW
  have hpos : 0 < min εT εW / 2 := by positivity
  refine ⟨-(min εT εW / 2), by linarith, hballT ?_, hballW ?_⟩
  · rw [Metric.mem_ball]
    have hd : dist (m.1, -(min εT εW / 2)) m = min εT εW / 2 := by
      rw [Prod.dist_eq]
      have h1 : dist (m.1) (m.1) = 0 := dist_self _
      have h2 : dist (-(min εT εW / 2)) (m.2) = min εT εW / 2 := by
        rw [Real.dist_eq, hm0, sub_zero, abs_neg, abs_of_pos hpos]
      rw [h1, h2]
      exact max_eq_right (le_of_lt hpos)
    rw [hd]
    have := min_le_left εT εW
    linarith
  · rw [Metric.mem_ball]
    have hd : dist (m.1, -(min εT εW / 2)) m = min εT εW / 2 := by
      rw [Prod.dist_eq]
      have h1 : dist (m.1) (m.1) = 0 := dist_self _
      have h2 : dist (-(min εT εW / 2)) (m.2) = min εT εW / 2 := by
        rw [Real.dist_eq, hm0, sub_zero, abs_neg, abs_of_pos hpos]
      rw [h1, h2]
      exact max_eq_right (le_of_lt hpos)
    rw [hd]
    have := min_le_right εT εW
    linarith
lemma tameInt_q_val (y : cutY R hbd (some (some t))) :
    (((tameLocalCutGluing R hbd (some (some t))).q y :
        ↥(interiorChart R hbd t).source) : Z) =
      (interiorChart R hbd t).symm (planeSlitMap y.val) := by
  rw [tameLocalCutGluing_q_eq R hbd (some (some t))]
  exact cutGluing_int_q_apply R hbd t y

lemma tameInt_mem_ray_iff (y : cutY R hbd (some (some t))) :
    (((tameLocalCutGluing R hbd (some (some t))).q y :
        ↥(interiorChart R hbd t).source) : Z) ∈ range R.ray.rho ↔
      (planeSlitMap y.val).2 = 0 := by
  rw [tameInt_q_val R hbd t y]
  have hzsrc : (interiorChart R hbd t).symm (planeSlitMap y.val) ∈
      (interiorChart R hbd t).source := (interiorChart R hbd t).map_target y.property
  have hyT : planeSlitMap y.val ∈ (interiorChart R hbd t).target := y.property
  rw [interiorChart_mem_ray_iff R hbd t hzsrc, (interiorChart R hbd t).right_inv hyT]

@[expose] def intUpper : Set (cutY R hbd (some (some t))) :=
  {y | ∃ a : ↥SlitUpperHalfPlane, y.val = Sum.inl a}

@[expose] def intLower : Set (cutY R hbd (some (some t))) :=
  {y | ∃ b : ↥SlitLowerHalfPlane, y.val = Sum.inr b}

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_intUpper : IsOpen (intUpper R hbd t) := by
  have hU : IsOpen ((Sum.inl '' (univ : Set ↥SlitUpperHalfPlane)) :
      Set (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) := by
    simpa using (isOpenMap_inl (X := ↥SlitUpperHalfPlane) (Y := ↥SlitLowerHalfPlane)
      (U := (univ : Set ↥SlitUpperHalfPlane)) isOpen_univ)
  have h : intUpper R hbd t =
      (Subtype.val : cutY R hbd (some (some t)) →
          (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) ⁻¹'
        (Sum.inl '' (univ : Set ↥SlitUpperHalfPlane)) := by
    ext y
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, mem_univ _, ha.symm⟩
    · rintro ⟨a, _, hya⟩; exact ⟨a, hya.symm⟩
  rw [h]
  exact hU.preimage continuous_subtypeVal

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_intLower : IsOpen (intLower R hbd t) := by
  have hU : IsOpen ((Sum.inr '' (univ : Set ↥SlitLowerHalfPlane)) :
      Set (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) := by
    simpa using (isOpenMap_inr (X := ↥SlitUpperHalfPlane) (Y := ↥SlitLowerHalfPlane)
      (U := (univ : Set ↥SlitLowerHalfPlane)) isOpen_univ)
  have h : intLower R hbd t =
      (Subtype.val : cutY R hbd (some (some t)) →
          (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) ⁻¹'
        (Sum.inr '' (univ : Set ↥SlitLowerHalfPlane)) := by
    ext y
    constructor
    · rintro ⟨b, hb⟩; exact ⟨b, mem_univ _, hb.symm⟩
    · rintro ⟨b, _, hyb⟩; exact ⟨b, hyb.symm⟩
  rw [h]
  exact hU.preimage continuous_subtypeVal

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma intUpper_union_intLower : intUpper R hbd t ∪ intLower R hbd t = univ := by
  ext y
  simp only [mem_union, mem_univ, iff_true]
  rcases y with ⟨y, hy⟩
  rcases y with a | b
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

lemma int_q_injOn_upper :
    Set.InjOn (fun y : cutY R hbd (some (some t)) =>
      (((tameLocalCutGluing R hbd (some (some t))).q y :
        ↥(interiorChart R hbd t).source) : Z)) (intUpper R hbd t) := by
  intro y1 hy1 y2 hy2 hq
  obtain ⟨a1, h1⟩ := hy1
  obtain ⟨a2, h2⟩ := hy2
  have hsymm : (interiorChart R hbd t).symm (planeSlitMap y1.val) =
      (interiorChart R hbd t).symm (planeSlitMap y2.val) := by
    rw [← tameInt_q_val R hbd t y1, ← tameInt_q_val R hbd t y2]
    exact hq
  have hm : planeSlitMap y1.val = planeSlitMap y2.val := by
    have hy1T : planeSlitMap y1.val ∈ (interiorChart R hbd t).target := y1.property
    have hy2T : planeSlitMap y2.val ∈ (interiorChart R hbd t).target := y2.property
    have h := congrArg (interiorChart R hbd t) hsymm
    rw [(interiorChart R hbd t).right_inv hy1T,
      (interiorChart R hbd t).right_inv hy2T] at h
    exact h
  rw [h1, h2] at hm
  have ha : a1 = a2 := Subtype.ext (by simpa [planeSlitMap] using hm)
  exact Subtype.ext (by rw [h1, h2, ha])

lemma int_q_injOn_lower :
    Set.InjOn (fun y : cutY R hbd (some (some t)) =>
      (((tameLocalCutGluing R hbd (some (some t))).q y :
        ↥(interiorChart R hbd t).source) : Z)) (intLower R hbd t) := by
  intro y1 hy1 y2 hy2 hq
  obtain ⟨b1, h1⟩ := hy1
  obtain ⟨b2, h2⟩ := hy2
  have hsymm : (interiorChart R hbd t).symm (planeSlitMap y1.val) =
      (interiorChart R hbd t).symm (planeSlitMap y2.val) := by
    rw [← tameInt_q_val R hbd t y1, ← tameInt_q_val R hbd t y2]
    exact hq
  have hm : planeSlitMap y1.val = planeSlitMap y2.val := by
    have hy1T : planeSlitMap y1.val ∈ (interiorChart R hbd t).target := y1.property
    have hy2T : planeSlitMap y2.val ∈ (interiorChart R hbd t).target := y2.property
    have h := congrArg (interiorChart R hbd t) hsymm
    rw [(interiorChart R hbd t).right_inv hy1T,
      (interiorChart R hbd t).right_inv hy2T] at h
    exact h
  rw [h1, h2] at hm
  have hb : b1 = b2 := Subtype.ext (by simpa [planeSlitMap] using hm)
  exact Subtype.ext (by rw [h1, h2, hb])

lemma int_q_cross (y1 y2 : cutY R hbd (some (some t))) (hy1 : y1 ∈ intUpper R hbd t)
    (hy2 : y2 ∈ intLower R hbd t)
    (hq : (((tameLocalCutGluing R hbd (some (some t))).q y1 :
        ↥(interiorChart R hbd t).source) : Z) =
      (((tameLocalCutGluing R hbd (some (some t))).q y2 :
        ↥(interiorChart R hbd t).source) : Z)) :
    (((tameLocalCutGluing R hbd (some (some t))).q y1 :
        ↥(interiorChart R hbd t).source) : Z) ∈ range R.ray.rho := by
  obtain ⟨a1, h1⟩ := hy1
  obtain ⟨b2, h2⟩ := hy2
  have hsymm : (interiorChart R hbd t).symm (planeSlitMap y1.val) =
      (interiorChart R hbd t).symm (planeSlitMap y2.val) := by
    rw [← tameInt_q_val R hbd t y1, ← tameInt_q_val R hbd t y2]
    exact hq
  have hm : planeSlitMap y1.val = planeSlitMap y2.val := by
    have hy1T : planeSlitMap y1.val ∈ (interiorChart R hbd t).target := y1.property
    have hy2T : planeSlitMap y2.val ∈ (interiorChart R hbd t).target := y2.property
    have h := congrArg (interiorChart R hbd t) hsymm
    rw [(interiorChart R hbd t).right_inv hy1T,
      (interiorChart R hbd t).right_inv hy2T] at h
    exact h
  rw [h1, h2] at hm
  have hcoord : (a1.val).2 = (b2.val).2 := by
    have := congrArg Prod.snd hm
    simpa [planeSlitMap] using this
  have ha : 0 ≤ (a1.val).2 := a1.property
  have hb : (b2.val).2 ≤ 0 := b2.property
  have hzero : (a1.val).2 = 0 := le_antisymm (hcoord ▸ hb) ha
  rw [tameInt_mem_ray_iff R hbd t y1, h1]
  simpa [planeSlitMap] using hzero

lemma int_ray_preimage_interior_empty :
    interior {y : cutY R hbd (some (some t)) |
      (((tameLocalCutGluing R hbd (some (some t))).q y :
        ↥(interiorChart R hbd t).source) : Z) ∈ range R.ray.rho} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have hyS : (((tameLocalCutGluing R hbd (some (some t))).q y :
      ↥(interiorChart R hbd t).source) : Z) ∈ range R.ray.rho :=
    interior_subset (s := {y : cutY R hbd (some (some t)) |
      (((tameLocalCutGluing R hbd (some (some t))).q y :
        ↥(interiorChart R hbd t).source) : Z) ∈ range R.ray.rho}) hy
  obtain ⟨O, hOsub, hOopen, hyO⟩ := mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨O', hO'open, hO'pre⟩ := isOpen_induced_iff.mp hOopen
  change (Subtype.val : cutY R hbd (some (some t)) →
    (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) ⁻¹' O' = O at hO'pre
  have hyO' : y.val ∈ O' := by
    have : y ∈ (Subtype.val : cutY R hbd (some (some t)) →
        (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) ⁻¹' O' := by
      rw [hO'pre]; exact hyO
    exact this
  rcases y with ⟨yv, hyv⟩
  rcases yv with a | b
  · -- upper side
    have hmT : a.val ∈ (interiorChart R hbd t).target := by
      simpa [planeSlitMap] using hyv
    have hm0 : a.val.2 = 0 := by
      have h := (tameInt_mem_ray_iff R hbd t ⟨Sum.inl a, hyv⟩).mp hyS
      simpa [planeSlitMap] using h
    have hO'inl : IsOpen (Sum.inl ⁻¹' O') := (isOpen_sum_iff.mp hO'open).1
    obtain ⟨W0, hW0open, hW0pre⟩ := isOpen_induced_iff.mp hO'inl
    have haO : Sum.inl a ∈ O' := hyO'
    have hmW0 : a.val ∈ W0 := by
      have : a ∈ (Subtype.val : ↥SlitUpperHalfPlane → ℝ × ℝ) ⁻¹' W0 := by
        rw [hW0pre]; exact haO
      exact this
    obtain ⟨s, hspos, hmsT, hmsW⟩ :=
      exists_perturb_pair_pos (T := (interiorChart R hbd t).target) (W := W0)
        (interiorChart R hbd t).open_target hW0open hmT hmW0 hm0
    let au : ↥SlitUpperHalfPlane := ⟨(a.val.1, s), le_of_lt hspos⟩
    let y' : cutY R hbd (some (some t)) := ⟨Sum.inl au, by
      change planeSlitMap (Sum.inl au) ∈ (interiorChart R hbd t).target
      simpa [planeSlitMap, au] using hmsT⟩
    have hy'O : y' ∈ O := by
      rw [← hO'pre]
      change Sum.inl au ∈ O'
      have : au ∈ Sum.inl ⁻¹' O' := by
        rw [← hW0pre]
        simpa [au] using hmsW
      exact this
    have hy'not : y' ∉ {y : cutY R hbd (some (some t)) |
        (((tameLocalCutGluing R hbd (some (some t))).q y :
          ↥(interiorChart R hbd t).source) : Z) ∈ range R.ray.rho} := by
      intro hmem
      have h0 : (planeSlitMap y'.val).2 = 0 :=
        (tameInt_mem_ray_iff R hbd t y').mp hmem
      have hq : planeSlitMap y'.val = (a.val.1, s) := by
        change planeSlitMap (Sum.inl au) = _
        simp [planeSlitMap, au]
      rw [hq] at h0
      linarith
    exact hy'not (hOsub hy'O)
  · -- lower side
    have hmT : b.val ∈ (interiorChart R hbd t).target := by
      simpa [planeSlitMap] using hyv
    have hm0 : b.val.2 = 0 := by
      have h := (tameInt_mem_ray_iff R hbd t ⟨Sum.inr b, hyv⟩).mp hyS
      simpa [planeSlitMap] using h
    have hO'inr : IsOpen (Sum.inr ⁻¹' O') := (isOpen_sum_iff.mp hO'open).2
    obtain ⟨W0, hW0open, hW0pre⟩ := isOpen_induced_iff.mp hO'inr
    have hbO : Sum.inr b ∈ O' := hyO'
    have hmW0 : b.val ∈ W0 := by
      have : b ∈ (Subtype.val : ↥SlitLowerHalfPlane → ℝ × ℝ) ⁻¹' W0 := by
        rw [hW0pre]; exact hbO
      exact this
    obtain ⟨s, hsneg, hmsT, hmsW⟩ :=
      exists_perturb_pair_neg (T := (interiorChart R hbd t).target) (W := W0)
        (interiorChart R hbd t).open_target hW0open hmT hmW0 hm0
    let bt : ↥SlitLowerHalfPlane := ⟨(b.val.1, s), le_of_lt hsneg⟩
    let y' : cutY R hbd (some (some t)) := ⟨Sum.inr bt, by
      change planeSlitMap (Sum.inr bt) ∈ (interiorChart R hbd t).target
      simpa [planeSlitMap, bt] using hmsT⟩
    have hy'O : y' ∈ O := by
      rw [← hO'pre]
      change Sum.inr bt ∈ O'
      have : bt ∈ Sum.inr ⁻¹' O' := by
        rw [← hW0pre]
        simpa [bt] using hmsW
      exact this
    have hy'not : y' ∉ {y : cutY R hbd (some (some t)) |
        (((tameLocalCutGluing R hbd (some (some t))).q y :
          ↥(interiorChart R hbd t).source) : Z) ∈ range R.ray.rho} := by
      intro hmem
      have h0 : (planeSlitMap y'.val).2 = 0 :=
        (tameInt_mem_ray_iff R hbd t y').mp hmem
      have hq : planeSlitMap y'.val = (b.val.1, s) := by
        change planeSlitMap (Sum.inr bt) = _
        simp [planeSlitMap, bt]
      rw [hq] at h0
      linarith
    exact hy'not (hOsub hy'O)



/-! ### Injectivity of the quotient map on each local cut space -/

lemma tameCutGluing_q_mk (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameCutSource R hbd) :
    ((tameCutGluing R hbd).q (tameCutMk R hbd a) : Z) = tameGlueQ R hbd a := rfl

lemma tameCutGluing_q_tameCutMk_sigma (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (x : cutY R hbd i) :
    ((tameCutGluing R hbd).q (tameCutMk R hbd ⟨i, x⟩) : Z) =
      ((tameLocalCutGluing R hbd i).q x : Z) := rfl

lemma injective_tameCutMk_sigma_none (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Function.Injective (fun x : cutY R hbd none => tameCutMk R hbd ⟨none, x⟩) := by
  intro x1 x2 h
  have hq := congrArg (fun y => ((tameCutGluing R hbd).q y : Z)) h
  rw [tameCutGluing_q_tameCutMk_sigma, tameCutGluing_q_tameCutMk_sigma] at hq
  have e1 : ((tameLocalCutGluing R hbd none).q x1 : Z) = x1.val := by
    rw [tameLocalCutGluing_q_eq R hbd none]
    exact cutGluing_none_q_apply R hbd x1
  have e2 : ((tameLocalCutGluing R hbd none).q x2 : Z) = x2.val := by
    rw [tameLocalCutGluing_q_eq R hbd none]
    exact cutGluing_none_q_apply R hbd x2
  rw [e1, e2] at hq
  exact Subtype.ext hq

lemma continuous_tameCutMk_sigma (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) :
    Continuous (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) :=
  (isOpenQuotientMap_tameCutMk R hbd).continuous.comp continuous_sigmaMk

lemma isOpenMap_tameCutMk_sigma (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) :
    IsOpenMap (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) :=
  (isOpenMap_tameCutMk R hbd).comp isOpenMap_sigmaMk

lemma injective_tameCutMk_sigma_base (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Function.Injective (fun x : cutY R hbd (some none) =>
      tameCutMk R hbd ⟨some none, x⟩) := by
  refine injective_of_two_open_sides
    (π := fun x : cutY R hbd (some none) => tameCutMk R hbd ⟨some none, x⟩)
    (q := fun y : TameCutSpace R hbd => ((tameCutGluing R hbd).q y : Z))
    (f := fun x : cutY R hbd (some none) =>
      (((tameLocalCutGluing R hbd (some none)).q x :
        ↥(goodBaseChart R).source) : Z))
    (continuous_tameCutMk_sigma R hbd (some none)) (isOpenMap_tameCutMk_sigma R hbd (some none)) ?_
    (ray := range R.ray.rho)
    (isOpen_baseUpper R hbd) (isOpen_baseLower R hbd) (baseUpper_union_baseLower R hbd)
    (base_q_injOn_upper R hbd) (base_q_injOn_lower R hbd)
    (fun x hx y hy hq => base_q_cross R hbd x y hx hy hq)
    (base_ray_preimage_interior_empty R hbd)
  funext x
  exact (tameCutGluing_q_tameCutMk_sigma R hbd (some none) x).symm

lemma injective_tameCutMk_sigma_int (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    Function.Injective (fun x : cutY R hbd (some (some t)) =>
      tameCutMk R hbd ⟨some (some t), x⟩) := by
  refine injective_of_two_open_sides
    (π := fun x : cutY R hbd (some (some t)) => tameCutMk R hbd ⟨some (some t), x⟩)
    (q := fun y : TameCutSpace R hbd => ((tameCutGluing R hbd).q y : Z))
    (f := fun x : cutY R hbd (some (some t)) =>
      (((tameLocalCutGluing R hbd (some (some t))).q x :
        ↥(interiorChart R hbd t).source) : Z))
    (continuous_tameCutMk_sigma R hbd (some (some t)))
    (isOpenMap_tameCutMk_sigma R hbd (some (some t))) ?_
    (ray := range R.ray.rho)
    (isOpen_intUpper R hbd t) (isOpen_intLower R hbd t) (intUpper_union_intLower R hbd t)
    (int_q_injOn_upper R hbd t) (int_q_injOn_lower R hbd t)
    (fun x hx y hy hq => int_q_cross R hbd t x y hx hy hq)
    (int_ray_preimage_interior_empty R hbd t)
  funext x
  exact (tameCutGluing_q_tameCutMk_sigma R hbd (some (some t)) x).symm

lemma injective_tameCutMk_sigma (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) :
    Function.Injective (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) := by
  cases i with
  | none => exact injective_tameCutMk_sigma_none R hbd
  | some j =>
      cases j with
      | none => exact injective_tameCutMk_sigma_base R hbd
      | some t => exact injective_tameCutMk_sigma_int R hbd t

instance instT2Space_cutY (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    T2Space (cutY R hbd i) := by
  cases i with
  | none => change T2Space ↥((range R.ray.rho)ᶜ); infer_instance
  | some j =>
      cases j with
      | none =>
          change T2Space ↥(((baseLocalCutGluing.q :
            (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹' (goodBaseChart R).target))
          infer_instance
      | some t =>
          change T2Space ↥(((planeSlitGluing.q :
            (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
              (interiorChart R hbd t).target))
          infer_instance

end TauCeti

end

end
