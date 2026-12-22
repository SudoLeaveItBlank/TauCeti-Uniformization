/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.Topology.Retraction.CutPresentationFromTameRay

/-!
# Closing the boundary-coordinate inputs of the tame-ray cut presentation

This file develops the base-chart edge limits of an arbitrary boundary section
`D : BoundaryLoopSection Z bd p` at the basepoint `p`, with respect to the half-plane
chart `goodBaseChart R`.  The two limits `tameBaseEdgeUp R D` and `tameBaseEdgeDown R D`
are the values that a continuous cut-boundary coordinate must take on the two bank copies
of `p`; both are mapped to `p` by `D.gamma` and they are the limits of `D.theta` along the
two boundary arcs of the base chart.  No orientation hypothesis on the pointwise
`TameRay.interior_flat` slice charts is used here.
-/


public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}

local notation "HP" => HalfPlaneModel

lemma tameBaseChart_p_zero [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) :
    (goodBaseChart R) p = (⟨(0, 0), by simp⟩ : HP) := by
  apply Subtype.ext
  apply Prod.ext
  · have h := (goodBaseChart_mem_bd_iff R (goodBaseChart_p_mem R)).mp R.hp
    simpa using h
  · have hray : p ∈ range R.ray.rho := ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
    have h := (goodBaseChart_mem_ray_iff R (goodBaseChart_p_mem R)).mp hray
    simpa using h

lemma exists_tameBaseEdgeEps [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) :
    ∃ ε > 0, ∀ y : ℝ, |y| < ε → (⟨(0, y), by simp⟩ : HP) ∈ (goodBaseChart R).target := by
  have hmem : (⟨(0, 0), by simp⟩ : HP) ∈ (goodBaseChart R).target := by
    have h := (goodBaseChart R).map_source (goodBaseChart_p_mem R)
    rwa [tameBaseChart_p_zero R] at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((goodBaseChart R).open_target.mem_nhds hmem)
  refine ⟨ε, hε, fun y hy => hball ?_⟩
  rw [Metric.mem_ball]
  have hdist : dist (⟨(0, y), by simp⟩ : HP) (⟨(0, 0), by simp⟩ : HP) = |y| := by
    rw [Subtype.dist_eq, Prod.dist_eq]
    simp
  rwa [hdist]

@[expose] noncomputable def tameBaseEdgeEps [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) : ℝ :=
  Classical.choose (exists_tameBaseEdgeEps R)

lemma tameBaseEdgeEps_pos [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) : 0 < tameBaseEdgeEps R :=
  (Classical.choose_spec (exists_tameBaseEdgeEps R)).1

lemma tameBaseEdgeEps_spec [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) {y : ℝ} (hy : |y| < tameBaseEdgeEps R) :
    (⟨(0, y), by simp⟩ : HP) ∈ (goodBaseChart R).target :=
  (Classical.choose_spec (exists_tameBaseEdgeEps R)).2 y hy

@[expose] noncomputable def tameBaseBdZ [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (y : ℝ) : Z :=
  (goodBaseChart R).symm (⟨(0, y), by simp⟩ : HP)

lemma tameBaseBdZ_mem_source [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) {y : ℝ} (hy : |y| < tameBaseEdgeEps R) :
    tameBaseBdZ R y ∈ (goodBaseChart R).source :=
  (goodBaseChart R).map_target (tameBaseEdgeEps_spec R hy)

lemma tameBaseBdZ_chart [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) {y : ℝ} (hy : |y| < tameBaseEdgeEps R) :
    (goodBaseChart R) (tameBaseBdZ R y) = (⟨(0, y), by simp⟩ : HP) :=
  (goodBaseChart R).right_inv (tameBaseEdgeEps_spec R hy)

lemma tameBaseBdZ_mem_bd [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) {y : ℝ} (hy : |y| < tameBaseEdgeEps R) :
    tameBaseBdZ R y ∈ bd := by
  rw [goodBaseChart_mem_bd_iff R (tameBaseBdZ_mem_source R hy), tameBaseBdZ_chart R hy]

lemma tameBaseBdZ_ne_p [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) {y : ℝ} (hynz : y ≠ 0) (hy : |y| < tameBaseEdgeEps R) :
    tameBaseBdZ R y ≠ p := by
  intro hzp
  have hchart := tameBaseBdZ_chart R hy
  rw [hzp, tameBaseChart_p_zero R] at hchart
  have hy0 : y = 0 := by
    have h := congrArg (fun q : HP => q.val.2) hchart
    simpa using h.symm
  exact hynz hy0

lemma tameBaseBdZ_continuousOn [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) :
    ContinuousOn (tameBaseBdZ R) (Ioo 0 (tameBaseEdgeEps R)) := by
  have hcont : Continuous (fun y : ℝ => (⟨(0, y), by simp⟩ : HP)) :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_id) (fun _ => by simp)
  have hq : ContinuousOn (fun y : ℝ => (⟨(0, y), by simp⟩ : HP)) (Ioo 0 (tameBaseEdgeEps R)) :=
    hcont.continuousOn
  exact (goodBaseChart R).continuousOn_symm.comp hq
    (fun y hy => tameBaseEdgeEps_spec R (by rw [abs_of_pos hy.1]; exact hy.2))

@[expose] noncomputable def tameBaseBdPoint [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hp : p ∈ bd) (y : ℝ) (hynz : y ≠ 0)
    (hy : |y| < tameBaseEdgeEps R) :
    {b : bd // b ≠ ⟨p, hp⟩} :=
  ⟨⟨tameBaseBdZ R y, tameBaseBdZ_mem_bd R hy⟩,
    fun h => tameBaseBdZ_ne_p R hynz hy (congrArg Subtype.val h)⟩

lemma tameBaseBdPoint_apply [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hp : p ∈ bd) (y : ℝ) (hynz : y ≠ 0)
    (hy : |y| < tameBaseEdgeEps R) :
    ((tameBaseBdPoint R hp y hynz hy).val : Z) = tameBaseBdZ R y := rfl

noncomputable def tameBaseEdgeUpFun [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) (y : ℝ) : I :=
  if h : y ∈ Ioo (0 : ℝ) (tameBaseEdgeEps R) then
    D.theta (tameBaseBdPoint R D.hp y (ne_of_gt h.1) (by rw [abs_of_pos h.1]; exact h.2))
  else 0

lemma tameBaseEdgeUpFun_of_mem [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p)
    {y : ℝ} (h : y ∈ Ioo (0 : ℝ) (tameBaseEdgeEps R)) :
    tameBaseEdgeUpFun R D y =
      D.theta (tameBaseBdPoint R D.hp y (ne_of_gt h.1) (by rw [abs_of_pos h.1]; exact h.2)) := by
  simp [tameBaseEdgeUpFun, h]

lemma tameBaseEdgeUpFun_continuousOn [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    ContinuousOn (tameBaseEdgeUpFun R D) (Ioo 0 (tameBaseEdgeEps R)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hz : Continuous (fun y : ↥(Ioo 0 (tameBaseEdgeEps R)) => tameBaseBdZ R y.val) := by
    have h := tameBaseBdZ_continuousOn R
    rwa [continuousOn_iff_continuous_domRestrict] at h
  have hbd : Continuous (fun y : ↥(Ioo 0 (tameBaseEdgeEps R)) =>
      (⟨tameBaseBdZ R y.val, tameBaseBdZ_mem_bd R (by
        rw [abs_of_pos y.property.1]; exact y.property.2)⟩ : bd)) :=
    Continuous.subtype_mk hz (fun y => tameBaseBdZ_mem_bd R (by
      rw [abs_of_pos y.property.1]; exact y.property.2))
  have hpt : Continuous (fun y : ↥(Ioo 0 (tameBaseEdgeEps R)) =>
      tameBaseBdPoint R D.hp y.val (ne_of_gt y.property.1)
        (by rw [abs_of_pos y.property.1]; exact y.property.2)) := by
    exact Continuous.subtype_mk hbd (fun y h => tameBaseBdZ_ne_p R (ne_of_gt y.property.1)
      (by rw [abs_of_pos y.property.1]; exact y.property.2) (congrArg Subtype.val h))
  have hcont : Continuous (fun y : ↥(Ioo 0 (tameBaseEdgeEps R)) =>
      D.theta (tameBaseBdPoint R D.hp y.val (ne_of_gt y.property.1)
        (by rw [abs_of_pos y.property.1]; exact y.property.2))) :=
    D.theta.continuous.comp hpt
  refine hcont.congr ?_
  intro y
  simp only [Set.domRestrict, tameBaseEdgeUpFun, dite_eq_left y.property]

lemma tameTheta_injective (D : BoundaryLoopSection Z bd p)
    {b1 b2 : {b : bd // b ≠ ⟨p, D.hp⟩}} (h : D.theta b1 = D.theta b2) : b1 = b2 := by
  apply Subtype.ext
  apply Subtype.ext
  have h1 := D.theta_spec b1
  have h2 := D.theta_spec b2
  rw [h] at h1
  exact (congrArg Subtype.val h1).symm.trans (congrArg Subtype.val h2)

lemma tameBaseEdgeUpFun_injOn [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    Set.InjOn (tameBaseEdgeUpFun R D) (Ioo 0 (tameBaseEdgeEps R)) := by
  intro y1 hy1 y2 hy2 heq
  rw [tameBaseEdgeUpFun_of_mem R D hy1, tameBaseEdgeUpFun_of_mem R D hy2] at heq
  have hpt := tameTheta_injective D heq
  have hz : tameBaseBdZ R y1 = tameBaseBdZ R y2 := by
    have := congrArg (fun b => ((b.val : bd) : Z)) hpt
    simpa [tameBaseBdPoint] using this
  have hch1 := tameBaseBdZ_chart R (by rw [abs_of_pos hy1.1]; exact hy1.2)
  have hch2 := tameBaseBdZ_chart R (by rw [abs_of_pos hy2.1]; exact hy2.2)
  have hchart : (goodBaseChart R) (tameBaseBdZ R y1) = (goodBaseChart R) (tameBaseBdZ R y2) := by rw [hz]
  rw [hch1, hch2] at hchart
  have hval := congrArg (fun q : HP => q.val.2) hchart
  simpa using hval

lemma exists_tendsto_tameBaseEdgeUp [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    ∃ l : I, Tendsto (tameBaseEdgeUpFun R D) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  have hε := tameBaseEdgeEps_pos R
  have hne : (Ioo (0 : ℝ) (tameBaseEdgeEps R)).Nonempty :=
    ⟨tameBaseEdgeEps R / 2, by constructor <;> linarith⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo hε
      (tameBaseEdgeUpFun_continuousOn R D) (tameBaseEdgeUpFun_injOn R D) with h | h
  · exact ⟨sInf (tameBaseEdgeUpFun R D '' Ioo 0 (tameBaseEdgeEps R)),
      MonotoneOn.tendsto_nhdsWithin_Ioo_right hne h.monotoneOn (OrderBot.bddBelow _)⟩
  · exact ⟨sSup (tameBaseEdgeUpFun R D '' Ioo 0 (tameBaseEdgeEps R)),
      AntitoneOn.tendsto_nhdsWithin_Ioo_right hne h.antitoneOn (OrderTop.bddAbove _)⟩

noncomputable def tameBaseEdgeUp [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) : I :=
  Classical.choose (exists_tendsto_tameBaseEdgeUp R D)

lemma tameBaseEdgeUp_tendsto [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    Tendsto (tameBaseEdgeUpFun R D) (𝓝[>] (0 : ℝ)) (𝓝 (tameBaseEdgeUp R D)) :=
  Classical.choose_spec (exists_tendsto_tameBaseEdgeUp R D)


lemma tameBaseBdZ_continuousOn_abs [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) :
    ContinuousOn (tameBaseBdZ R) {y : ℝ | |y| < tameBaseEdgeEps R} := by
  have hcont : Continuous (fun y : ℝ => (⟨(0, y), by simp⟩ : HP)) :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_id) (fun _ => by simp)
  have hq : ContinuousOn (fun y : ℝ => (⟨(0, y), by simp⟩ : HP))
      {y : ℝ | |y| < tameBaseEdgeEps R} :=
    hcont.continuousOn
  exact (goodBaseChart R).continuousOn_symm.comp hq (fun y hy => tameBaseEdgeEps_spec R hy)

noncomputable def tameBaseEdgeDownFun [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) (t : ℝ) : I :=
  if h : t ∈ Ioo (0 : ℝ) (tameBaseEdgeEps R) then
    D.theta (tameBaseBdPoint R D.hp (-t) (by linarith [h.1])
      (by rw [abs_neg, abs_of_pos h.1]; exact h.2))
  else 0

lemma tameBaseEdgeDownFun_of_mem [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p)
    {t : ℝ} (h : t ∈ Ioo (0 : ℝ) (tameBaseEdgeEps R)) :
    tameBaseEdgeDownFun R D t =
      D.theta (tameBaseBdPoint R D.hp (-t) (by linarith [h.1])
        (by rw [abs_neg, abs_of_pos h.1]; exact h.2)) := by
  simp [tameBaseEdgeDownFun, h]

lemma tameBaseEdgeDownFun_continuousOn [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    ContinuousOn (tameBaseEdgeDownFun R D) (Ioo 0 (tameBaseEdgeEps R)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hS : Continuous (fun t : ↥(Ioo 0 (tameBaseEdgeEps R)) =>
      (⟨-t.val, by change |-t.val| < tameBaseEdgeEps R; rw [abs_neg, abs_of_pos t.property.1]; exact t.property.2⟩ :
        ↥{y : ℝ | |y| < tameBaseEdgeEps R})) :=
    Continuous.subtype_mk (continuous_neg.comp continuous_subtypeVal) (fun t => by
      change |-t.val| < tameBaseEdgeEps R
      rw [abs_neg, abs_of_pos t.property.1]; exact t.property.2)
  have hzS : Continuous (fun y : ↥{y : ℝ | |y| < tameBaseEdgeEps R} => tameBaseBdZ R y.val) := by
    have h := tameBaseBdZ_continuousOn_abs R
    rwa [continuousOn_iff_continuous_domRestrict] at h
  have hz : Continuous (fun t : ↥(Ioo 0 (tameBaseEdgeEps R)) => tameBaseBdZ R (-t.val)) :=
    hzS.comp hS
  have hbd : Continuous (fun t : ↥(Ioo 0 (tameBaseEdgeEps R)) =>
      (⟨tameBaseBdZ R (-t.val), tameBaseBdZ_mem_bd R (by
        rw [abs_neg, abs_of_pos t.property.1]; exact t.property.2)⟩ : bd)) :=
    Continuous.subtype_mk hz (fun t => tameBaseBdZ_mem_bd R (by
      rw [abs_neg, abs_of_pos t.property.1]; exact t.property.2))
  have hpt : Continuous (fun t : ↥(Ioo 0 (tameBaseEdgeEps R)) =>
      tameBaseBdPoint R D.hp (-t.val) (by linarith [t.property.1])
        (by rw [abs_neg, abs_of_pos t.property.1]; exact t.property.2)) :=
    Continuous.subtype_mk hbd (fun t h => tameBaseBdZ_ne_p R (by linarith [t.property.1])
      (by rw [abs_neg, abs_of_pos t.property.1]; exact t.property.2) (congrArg Subtype.val h))
  have hcont : Continuous (fun t : ↥(Ioo 0 (tameBaseEdgeEps R)) =>
      D.theta (tameBaseBdPoint R D.hp (-t.val) (by linarith [t.property.1])
        (by rw [abs_neg, abs_of_pos t.property.1]; exact t.property.2))) :=
    D.theta.continuous.comp hpt
  refine hcont.congr ?_
  intro t
  simp only [Set.domRestrict, tameBaseEdgeDownFun, dite_eq_left t.property]

lemma tameBaseEdgeDownFun_injOn [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    Set.InjOn (tameBaseEdgeDownFun R D) (Ioo 0 (tameBaseEdgeEps R)) := by
  intro t1 ht1 t2 ht2 heq
  rw [tameBaseEdgeDownFun_of_mem R D ht1, tameBaseEdgeDownFun_of_mem R D ht2] at heq
  have hpt := tameTheta_injective D heq
  have hz : tameBaseBdZ R (-t1) = tameBaseBdZ R (-t2) := by
    have := congrArg (fun b => ((b.val : bd) : Z)) hpt
    simpa [tameBaseBdPoint] using this
  have hch1 := tameBaseBdZ_chart R (by rw [abs_neg, abs_of_pos ht1.1]; exact ht1.2)
  have hch2 := tameBaseBdZ_chart R (by rw [abs_neg, abs_of_pos ht2.1]; exact ht2.2)
  have hchart : (goodBaseChart R) (tameBaseBdZ R (-t1)) = (goodBaseChart R) (tameBaseBdZ R (-t2)) := by
    rw [hz]
  rw [hch1, hch2] at hchart
  have hval := congrArg (fun q : HP => q.val.2) hchart
  simpa using hval

lemma exists_tendsto_tameBaseEdgeDown [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    ∃ l : I, Tendsto (tameBaseEdgeDownFun R D) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  have hε := tameBaseEdgeEps_pos R
  have hne : (Ioo (0 : ℝ) (tameBaseEdgeEps R)).Nonempty :=
    ⟨tameBaseEdgeEps R / 2, by constructor <;> linarith⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo hε
      (tameBaseEdgeDownFun_continuousOn R D) (tameBaseEdgeDownFun_injOn R D) with h | h
  · exact ⟨sInf (tameBaseEdgeDownFun R D '' Ioo 0 (tameBaseEdgeEps R)),
      MonotoneOn.tendsto_nhdsWithin_Ioo_right hne h.monotoneOn (OrderBot.bddBelow _)⟩
  · exact ⟨sSup (tameBaseEdgeDownFun R D '' Ioo 0 (tameBaseEdgeEps R)),
      AntitoneOn.tendsto_nhdsWithin_Ioo_right hne h.antitoneOn (OrderTop.bddAbove _)⟩

noncomputable def tameBaseEdgeDown [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) : I :=
  Classical.choose (exists_tendsto_tameBaseEdgeDown R D)

lemma tameBaseEdgeDown_tendsto [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    Tendsto (tameBaseEdgeDownFun R D) (𝓝[>] (0 : ℝ)) (𝓝 (tameBaseEdgeDown R D)) :=
  Classical.choose_spec (exists_tendsto_tameBaseEdgeDown R D)


lemma tameBaseBdZ_zero [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) : tameBaseBdZ R 0 = p := by
  rw [tameBaseBdZ, ← tameBaseChart_p_zero R]
  exact (goodBaseChart R).left_inv (goodBaseChart_p_mem R)

lemma tameBaseBdZ_continuousAt_zero [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) : ContinuousAt (tameBaseBdZ R) 0 := by
  have hmem : {y : ℝ | |y| < tameBaseEdgeEps R} ∈ 𝓝 (0 : ℝ) := by
    apply IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const)
    simpa using tameBaseEdgeEps_pos R
  exact (tameBaseBdZ_continuousOn_abs R).continuousAt hmem

lemma tendsto_tameBaseBdZ_zero [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) :
    Tendsto (tameBaseBdZ R) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have h := (tameBaseBdZ_continuousAt_zero R).tendsto.mono_left hle
  rwa [tameBaseBdZ_zero R] at h

lemma tameGamma_baseEdgeUp_eq [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    ((D.gamma (tameBaseEdgeUp R D) : bd) : Z) = p := by
  have hcont : Continuous (fun x : I => ((D.gamma x : bd) : Z)) :=
    continuous_subtypeVal.comp D.gamma.continuous
  have hlim1 : Tendsto (fun y : ℝ => ((D.gamma (tameBaseEdgeUpFun R D y) : bd) : Z))
      (𝓝[>] (0 : ℝ)) (𝓝 ((D.gamma (tameBaseEdgeUp R D) : bd) : Z)) :=
    (hcont.tendsto (tameBaseEdgeUp R D)).comp (tameBaseEdgeUp_tendsto R D)
  have hEq : (fun y : ℝ => ((D.gamma (tameBaseEdgeUpFun R D y) : bd) : Z)) =ᶠ[𝓝[>] (0 : ℝ)]
      tameBaseBdZ R := by
    filter_upwards [Ioo_mem_nhdsGT (tameBaseEdgeEps_pos R)] with y hy
    rw [tameBaseEdgeUpFun_of_mem R D hy]
    have hspec := D.theta_spec (tameBaseBdPoint R D.hp y (ne_of_gt hy.1)
      (by rw [abs_of_pos hy.1]; exact hy.2))
    have h := congrArg (fun b : bd => (b : Z)) hspec
    simpa [tameBaseBdPoint] using h
  have hlim2 : Tendsto (fun y : ℝ => ((D.gamma (tameBaseEdgeUpFun R D y) : bd) : Z))
      (𝓝[>] (0 : ℝ)) (𝓝 p) :=
    Filter.Tendsto.congr' hEq.symm (tendsto_tameBaseBdZ_zero R)
  exact tendsto_nhds_unique hlim1 hlim2

lemma tameGamma_baseEdgeDown_eq [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    ((D.gamma (tameBaseEdgeDown R D) : bd) : Z) = p := by
  have hcont : Continuous (fun x : I => ((D.gamma x : bd) : Z)) :=
    continuous_subtypeVal.comp D.gamma.continuous
  have hlim1 : Tendsto (fun t : ℝ => ((D.gamma (tameBaseEdgeDownFun R D t) : bd) : Z))
      (𝓝[>] (0 : ℝ)) (𝓝 ((D.gamma (tameBaseEdgeDown R D) : bd) : Z)) :=
    (hcont.tendsto (tameBaseEdgeDown R D)).comp (tameBaseEdgeDown_tendsto R D)
  have hEq : (fun t : ℝ => ((D.gamma (tameBaseEdgeDownFun R D t) : bd) : Z)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => tameBaseBdZ R (-t)) := by
    filter_upwards [Ioo_mem_nhdsGT (tameBaseEdgeEps_pos R)] with t ht
    rw [tameBaseEdgeDownFun_of_mem R D ht]
    have hspec := D.theta_spec (tameBaseBdPoint R D.hp (-t) (by linarith [ht.1])
      (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2))
    have h := congrArg (fun b : bd => (b : Z)) hspec
    simpa [tameBaseBdPoint] using h
  have hlim2 : Tendsto (fun t : ℝ => ((D.gamma (tameBaseEdgeDownFun R D t) : bd) : Z))
      (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    refine Filter.Tendsto.congr' hEq.symm ?_
    have hcont0 : Tendsto (tameBaseBdZ R) (𝓝 (0 : ℝ)) (𝓝 p) := by
      simpa [tameBaseBdZ_zero R] using (tameBaseBdZ_continuousAt_zero R).tendsto
    have hneg0 : Tendsto (fun t : ℝ => (-t : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h := (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    exact hcont0.comp hneg0
  exact tendsto_nhds_unique hlim1 hlim2




/-! ### The slice-chart witness is not orientation-determined

Reflecting the second coordinate of a slice chart for `univ × {0}` gives another slice chart for the
same set.  Hence the existential `TameBoundaryRay.interior_flat` does not determine the upper/lower
side of a chosen chart; the choice in `interiorSliceChart` is genuinely arbitrary. -/

def cutReflectSecond : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

lemma isSliceChart_cutReflectSecond {Z : Type*} [TopologicalSpace Z]
    {φ : OpenPartialHomeomorph Z (ℝ × ℝ)} {A : Set Z}
    (h : IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) A) :
    IsSliceChart (φ.trans cutReflectSecond.toOpenPartialHomeomorph)
      ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) A := by
  refine isSliceChart_iff.mpr fun y hy => ?_
  have hyφ : y ∈ φ.source := by
    have h1 := hy
    rw [OpenPartialHomeomorph.trans_source] at h1
    exact h1.1
  have hmem : cutReflectSecond (φ y) ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ↔
      φ y ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    simp [cutReflectSecond]
  rw [OpenPartialHomeomorph.trans_apply]
  change (y ∈ A) ↔ (cutReflectSecond (φ y) ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)))
  rw [hmem]
  exact h.mem_iff hyφ

lemma interiorSliceChart_reflect_mem_source {Z : Type*} [TopologicalSpace Z]
    {bd : Set Z} {p : Z} (R : TameBoundaryRay Z bd p) (t : ↥(Ioo (0 : ℝ) 1)) :
    R.ray.rho ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈
      ((interiorSliceChart R t).trans cutReflectSecond.toOpenPartialHomeomorph).source := by
  have h := interiorSliceChart_mem_source R t
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨h, ?_⟩
  simp [cutReflectSecond]

lemma interiorSliceChart_reflect_isSliceChart {Z : Type*} [TopologicalSpace Z]
    {bd : Set Z} {p : Z} (R : TameBoundaryRay Z bd p) (t : ↥(Ioo (0 : ℝ) 1)) :
    IsSliceChart ((interiorSliceChart R t).trans cutReflectSecond.toOpenPartialHomeomorph)
      ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (range R.ray.rho) :=
  isSliceChart_cutReflectSecond (interiorSliceChart_isSliceChart R t)

end
end TauCeti
