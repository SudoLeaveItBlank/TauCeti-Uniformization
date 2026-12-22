/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Harmonic.Subharmonic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Linear

/-!
# Barriers and the local barrier criterion in the plane

This file defines barriers for the Dirichlet problem on an open subset of `ℂ` and proves the
local barrier criterion: if the boundary data `g` is continuous at `p` and there is a positive
harmonic barrier at `p`, then every subharmonic function on a bounded open set `D` that is
bounded by `g` on `frontier D` approaches at most `g p` at `p` from inside `D`.

## Main declarations

* `TauCeti.IsPlaneBarrier D p b`: `b` is harmonic on `D`, continuous on `closure D`, vanishes at
  `p`, and is positive on `closure D \ {p}`.
* `TauCeti.IsPlaneBarrier.eventually_le`: the local upper barrier criterion.
-/

public section

open Filter InnerProductSpace Metric Set Topology

namespace TauCeti

/-- A **barrier at `p` for a planar domain `D`** is a function harmonic on `D`, continuous on
`closure D`, vanishing at `p`, and strictly positive on `closure D \ {p}`. -/
structure IsPlaneBarrier (D : Set ℂ) (p : ℂ) (b : ℂ → ℝ) : Prop where
  /-- The barrier is harmonic on the domain. -/
  harmonic : InnerProductSpace.HarmonicOnNhd b D
  /-- The barrier is continuous up to the closure of the domain. -/
  continuousOn : ContinuousOn b (closure D)
  /-- The barrier vanishes at the boundary point. -/
  eq_zero : b p = 0
  /-- The barrier is strictly positive on the closure away from the boundary point. -/
  pos : ∀ x ∈ closure D, x ≠ p → 0 < b x

/-- On a sphere around `p`, a barrier is bounded below by a positive constant when the domain
closure is compact. -/
private theorem IsPlaneBarrier.exists_sphere_bound {D : Set ℂ} {p : ℂ} {b : ℂ → ℝ}
    {r : ℝ} (hK : IsCompact (closure D)) (hb : IsPlaneBarrier D p b) (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ closure D, dist x p = r → δ ≤ b x := by
  classical
  by_cases hneS : (closure D ∩ Metric.sphere p r).Nonempty
  · have hSclosed : IsClosed (closure D ∩ Metric.sphere p r) :=
      IsClosed.inter isClosed_closure
        (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
    have hKS : IsCompact (closure D ∩ Metric.sphere p r) :=
      hK.of_isClosed_subset hSclosed inter_subset_left
    obtain ⟨z, hzS, hzmin⟩ :=
      hKS.exists_isMinOn hneS (hb.continuousOn.mono inter_subset_left)
    have hzpos : 0 < b z := hb.pos z hzS.1 (by
      intro hzp
      have hdist := Metric.mem_sphere.mp hzS.2
      rw [hzp, dist_self] at hdist
      linarith)
    refine ⟨b z, hzpos, fun x hxcl hxdist => ?_⟩
    exact hzmin ⟨hxcl, Metric.mem_sphere.mpr hxdist⟩
  · refine ⟨1, by norm_num, fun x hxcl hxdist => ?_⟩
    exfalso
    exact hneS ⟨x, hxcl, Metric.mem_sphere.mpr hxdist⟩

open Classical in
/-- On the frontier of the truncated domain `D ∩ ball p r`, the function `u - C b` is bounded
above by `g p + ε / 2` if `g` is below this level on the part of `frontier D` inside the ball
and `C δ` compensates the bound `M` on the inner sphere. -/
private theorem IsPlaneBarrier.frontier_le_of_bound {D : Set ℂ} {p : ℂ} {b : ℂ → ℝ}
    (hb : IsPlaneBarrier D p b) (hD : IsOpen D)
    {u g : ℂ → ℝ} {M r ε δ C : ℝ}
    (hM : ∀ x ∈ closure D, u x ≤ M) (hle : ∀ x ∈ frontier D, u x ≤ g x)
    (hr_pos : 0 < r) (hδ : ∀ x ∈ closure D, dist x p = r → δ ≤ b x)
    (hC_nonneg : 0 ≤ C) (hCδ : M - (g p + ε / 2) ≤ C * δ)
    (hgap : ∀ x ∈ frontier D, dist x p < r → g x ≤ g p + ε / 2) :
    ∀ x ∈ frontier (D ∩ Metric.ball p r), u x - C * b x ≤ g p + ε / 2 := by
  intro x hxfront
  have hxcl' : x ∈ closure (D ∩ Metric.ball p r) := frontier_subset_closure hxfront
  have hxcl : x ∈ closure D := closure_mono inter_subset_left hxcl'
  have hxD'not : x ∉ D ∩ Metric.ball p r := by
    intro hxD'
    have hxint : x ∈ interior (D ∩ Metric.ball p r) :=
      mem_interior_iff_mem_nhds.mpr ((hD.inter isOpen_ball).mem_nhds hxD')
    exact (Set.disjoint_left.mp disjoint_interior_frontier hxint) hxfront
  have hxclB : x ∈ Metric.closedBall p r := by
    have hxR : x ∈ closure (Metric.ball p r) := closure_mono inter_subset_right hxcl'
    rwa [closure_ball p hr_pos.ne'] at hxR
  by_cases hxB : x ∈ Metric.ball p r
  · have hxnotD : x ∉ D := fun hxD => hxD'not ⟨hxD, hxB⟩
    have hxfrontD : x ∈ frontier D := by
      rw [hD.frontier_eq]
      exact ⟨hxcl, hxnotD⟩
    have hgx : g x ≤ g p + ε / 2 := hgap x hxfrontD (Metric.mem_ball.mp hxB)
    have hb0 : 0 ≤ b x := by
      by_cases hxp : x = p
      · rw [hxp, hb.eq_zero]
      · exact le_of_lt (hb.pos x hxcl hxp)
    have hu_le : u x ≤ g x := hle x hxfrontD
    nlinarith [mul_nonneg hC_nonneg hb0]
  · have hxsphere : dist x p = r := by
      have hle' := Metric.mem_closedBall.mp hxclB
      have hge : r ≤ dist x p := by
        rw [Metric.mem_ball] at hxB
        exact le_of_not_gt hxB
      exact le_antisymm hle' hge
    have hbδ : δ ≤ b x := hδ x hxcl hxsphere
    have huM : u x ≤ M := hM x hxcl
    nlinarith [mul_le_mul_of_nonneg_left hbδ hC_nonneg]

open Classical in
/-- **Comparison with a barrier on a small ball.** There is a constant `C ≥ 0` such that
`u x ≤ g p + ε / 2 + C b x` throughout `D ∩ ball p r`, provided `g ≤ g p + ε / 2` on the part
of `frontier D` inside `ball p r`. -/
private theorem IsPlaneBarrier.comparison_on_ball {D : Set ℂ} {p : ℂ} {b : ℂ → ℝ}
    (hb : IsPlaneBarrier D p b) (hD : IsOpen D) (hK : IsCompact (closure D))
    {u g : ℂ → ℝ} {M r ε : ℝ}
    (hu : TauCeti.SubharmonicOn u D) (huc : ContinuousOn u (closure D))
    (hM : ∀ x ∈ closure D, u x ≤ M) (hle : ∀ x ∈ frontier D, u x ≤ g x)
    (hr_pos : 0 < r)
    (hgap : ∀ x ∈ frontier D, dist x p < r → g x ≤ g p + ε / 2) :
    ∃ C ≥ 0, ∀ x ∈ D ∩ Metric.ball p r, u x ≤ g p + ε / 2 + C * b x := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hb.exists_sphere_bound hK hr_pos
  let C : ℝ := max 0 ((M - (g p + ε / 2)) / δ)
  have hC_nonneg : 0 ≤ C := le_max_left _ _
  have hCδ : M - (g p + ε / 2) ≤ C * δ := by
    rcases le_total (M - (g p + ε / 2)) 0 with hMle | _
    · nlinarith [hC_nonneg, hδ_pos]
    · have hdiv : (M - (g p + ε / 2)) / δ ≤ C := le_max_right _ _
      have h := mul_le_mul_of_nonneg_right hdiv hδ_pos.le
      rwa [div_mul_cancel₀ _ hδ_pos.ne'] at h
  let w : ℂ → ℝ := u - C • b
  have hw_sub : TauCeti.SubharmonicOn w (D ∩ Metric.ball p r) := by
    refine (hu.mono inter_subset_left).sub_harmonicOnNhd ?_ (hD.inter isOpen_ball)
    exact (hb.harmonic.const_smul (c := C)).mono inter_subset_left
  have hw_cont : ContinuousOn w (closure (D ∩ Metric.ball p r)) := by
    have huc' : ContinuousOn u (closure (D ∩ Metric.ball p r)) :=
      huc.mono (closure_mono inter_subset_left)
    have hbc : ContinuousOn b (closure (D ∩ Metric.ball p r)) :=
      hb.continuousOn.mono (closure_mono inter_subset_left)
    exact huc'.sub (continuousOn_const.smul hbc)
  have hboundary := hb.frontier_le_of_bound hD hM hle hr_pos hδ hC_nonneg hCδ hgap
  have hcomp : ∀ x ∈ closure (D ∩ Metric.ball p r), w x ≤ g p + ε / 2 :=
    hw_sub.le_of_le_frontier (hD.inter isOpen_ball)
      (Metric.isBounded_ball.subset inter_subset_right) hw_cont
      (harmonicOnNhd_const (g p + ε / 2)) continuousOn_const hboundary
  refine ⟨C, hC_nonneg, fun x hx => ?_⟩
  have hwx := hcomp x (subset_closure hx)
  simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwx
  linarith

open Classical in
/-- **Local upper barrier criterion in the plane.** Let `D` be a bounded open set with compact
closure, `p ∈ frontier D`, and `b` a barrier at `p` on `D`. Let `u` be subharmonic on `D`,
continuous on `closure D`, bounded above by `M` on `closure D`, and bounded by the boundary data
`g` on `frontier D`. If `g` is continuous at `p`, then `u` approaches at most `g p` at `p` from
inside `D`. -/
theorem IsPlaneBarrier.eventually_le {D : Set ℂ} {p : ℂ} {b : ℂ → ℝ} (hb : IsPlaneBarrier D p b)
    (hD : IsOpen D) (hK : IsCompact (closure D)) (hp : p ∈ frontier D)
    {u g : ℂ → ℝ} (hu : TauCeti.SubharmonicOn u D) (huc : ContinuousOn u (closure D))
    {M : ℝ} (hM : ∀ x ∈ closure D, u x ≤ M) (hle : ∀ x ∈ frontier D, u x ≤ g x)
    (hg : ContinuousWithinAt g (frontier D) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[D] p, u x ≤ g p + ε := by
  intro ε hε
  have hgap_ev : ∀ᶠ x in 𝓝[frontier D] p, g x < g p + ε / 2 :=
    hg.tendsto.eventually (Iio_mem_nhds (by linarith))
  have hW : {x | x ∈ frontier D → g x < g p + ε / 2} ∈ 𝓝 p :=
    eventually_nhdsWithin_iff.mp hgap_ev
  obtain ⟨r1, hr1, hballW⟩ := Metric.mem_nhds_iff.mp hW
  set r : ℝ := r1 / 2
  have hr_pos : 0 < r := half_pos hr1
  have hr_lt : r < r1 := half_lt_self hr1
  have hgap : ∀ x ∈ frontier D, dist x p < r → g x ≤ g p + ε / 2 := by
    intro x hx hxdist
    have hx' : x ∈ Metric.ball p r1 := Metric.ball_subset_ball hr_lt.le hxdist
    exact le_of_lt ((hballW hx') hx)
  obtain ⟨C, hC_nonneg, hbound⟩ :=
    hb.comparison_on_ball hD hK hu huc hM hle hr_pos hgap
  have hpcl : p ∈ closure D := frontier_subset_closure hp
  have hpD : p ∉ D := by
    have hmem : p ∈ closure D \ D := by rwa [hD.frontier_eq] at hp
    exact hmem.2
  obtain ⟨rb, hrb, hbrb⟩ :=
    Metric.continuousWithinAt_iff.mp (hb.continuousOn p hpcl)
      (ε / (2 * (C + 1))) (by positivity)
  have hminpos : 0 < min r rb := lt_min hr_pos hrb
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p hminpos),
    self_mem_nhdsWithin] with x hxball hxD
  have hxr : x ∈ Metric.ball p r :=
    Metric.ball_subset_ball (min_le_left _ _) hxball
  have hxrb : x ∈ Metric.ball p rb :=
    Metric.ball_subset_ball (min_le_right _ _) hxball
  have hxcl : x ∈ closure D := subset_closure hxD
  have hboundx : u x ≤ g p + ε / 2 + C * b x := hbound x ⟨hxD, hxr⟩
  have hb_pos : 0 < b x := hb.pos x hxcl (fun h => hpD (h ▸ hxD))
  have hb_lt : b x < ε / (2 * (C + 1)) := by
    have hdistx : dist x p < rb := Metric.mem_ball.mp hxrb
    have hdist_b := hbrb hxcl hdistx
    rw [hb.eq_zero, dist_zero_right, Real.norm_eq_abs, abs_of_pos hb_pos] at hdist_b
    exact hdist_b
  have hCb_lt : C * b x < ε / 2 := by
    have h1 : C * b x ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hb_lt.le hC_nonneg
    have h2 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      have hCpos : 0 < C + 1 := by linarith
      have hratio : C / (C + 1) < 1 := by
        rw [div_lt_one hCpos]
        linarith
      have heq : C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) := by
        field_simp [hCpos.ne']
      rw [heq]
      calc (C / (C + 1)) * (ε / 2) < 1 * (ε / 2) := by
            exact mul_lt_mul_of_pos_right hratio (half_pos hε)
        _ = ε / 2 := one_mul _
    linarith
  linarith

open Classical in
/-- Uniform-in-family version of `comparison_on_ball`. -/
private theorem IsPlaneBarrier.comparison_on_ball_forall {D : Set ℂ} {p : ℂ} {b : ℂ → ℝ}
    (hb : IsPlaneBarrier D p b) (hD : IsOpen D) (hK : IsCompact (closure D))
    {F : Set (ℂ → ℝ)} {g : ℂ → ℝ} {M r ε : ℝ}
    (hsub : ∀ v ∈ F, TauCeti.SubharmonicOn v D)
    (hcont : ∀ v ∈ F, ContinuousOn v (closure D))
    (hM : ∀ v ∈ F, ∀ x ∈ closure D, v x ≤ M)
    (hle : ∀ v ∈ F, ∀ x ∈ frontier D, v x ≤ g x)
    (hr_pos : 0 < r)
    (hgap : ∀ x ∈ frontier D, dist x p < r → g x ≤ g p + ε / 2) :
    ∃ C ≥ 0, ∀ v ∈ F, ∀ x ∈ D ∩ Metric.ball p r,
      v x ≤ g p + ε / 2 + C * b x := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hb.exists_sphere_bound hK hr_pos
  let C : ℝ := max 0 ((M - (g p + ε / 2)) / δ)
  have hC_nonneg : 0 ≤ C := le_max_left _ _
  have hCδ : M - (g p + ε / 2) ≤ C * δ := by
    rcases le_total (M - (g p + ε / 2)) 0 with hMle | _
    · nlinarith [hC_nonneg, hδ_pos]
    · have hdiv : (M - (g p + ε / 2)) / δ ≤ C := le_max_right _ _
      have h := mul_le_mul_of_nonneg_right hdiv hδ_pos.le
      rwa [div_mul_cancel₀ _ hδ_pos.ne'] at h
  refine ⟨C, hC_nonneg, fun v hv x hx => ?_⟩
  let w : ℂ → ℝ := v - C • b
  have hw_sub : TauCeti.SubharmonicOn w (D ∩ Metric.ball p r) := by
    refine (hsub v hv |>.mono inter_subset_left).sub_harmonicOnNhd ?_ (hD.inter isOpen_ball)
    exact (hb.harmonic.const_smul (c := C)).mono inter_subset_left
  have hw_cont : ContinuousOn w (closure (D ∩ Metric.ball p r)) := by
    have hvc' : ContinuousOn v (closure (D ∩ Metric.ball p r)) :=
      (hcont v hv).mono (closure_mono inter_subset_left)
    have hbc : ContinuousOn b (closure (D ∩ Metric.ball p r)) :=
      hb.continuousOn.mono (closure_mono inter_subset_left)
    exact hvc'.sub (continuousOn_const.smul hbc)
  have hboundary :=
    hb.frontier_le_of_bound hD (hM v hv) (hle v hv) hr_pos hδ hC_nonneg hCδ hgap
  have hcomp : ∀ z ∈ closure (D ∩ Metric.ball p r), w z ≤ g p + ε / 2 :=
    hw_sub.le_of_le_frontier (hD.inter isOpen_ball)
      (Metric.isBounded_ball.subset inter_subset_right) hw_cont
      (harmonicOnNhd_const (g p + ε / 2)) continuousOn_const hboundary
  have hwx := hcomp x (subset_closure hx)
  simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwx
  linarith

open Classical in
/-- **Uniform local upper barrier criterion in the plane.** If `b` is a barrier at `p` and every
member of a family `F` is subharmonic on `D`, continuous on `closure D`, bounded above by the same
`M`, and bounded by `g` on `frontier D`, then near `p` all members of `F` are bounded by
`g p + ε`. -/
theorem IsPlaneBarrier.eventually_le_forall {D : Set ℂ} {p : ℂ} {b : ℂ → ℝ}
    (hb : IsPlaneBarrier D p b) (hD : IsOpen D) (hK : IsCompact (closure D))
    (hp : p ∈ frontier D) {F : Set (ℂ → ℝ)} {g : ℂ → ℝ} {M : ℝ}
    (hsub : ∀ v ∈ F, TauCeti.SubharmonicOn v D)
    (hcont : ∀ v ∈ F, ContinuousOn v (closure D))
    (hM : ∀ v ∈ F, ∀ x ∈ closure D, v x ≤ M)
    (hle : ∀ v ∈ F, ∀ x ∈ frontier D, v x ≤ g x)
    (hg : ContinuousWithinAt g (frontier D) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[D] p, ∀ v ∈ F, v x ≤ g p + ε := by
  intro ε hε
  have hgap_ev : ∀ᶠ x in 𝓝[frontier D] p, g x < g p + ε / 2 :=
    hg.tendsto.eventually (Iio_mem_nhds (by linarith))
  have hW : {x | x ∈ frontier D → g x < g p + ε / 2} ∈ 𝓝 p :=
    eventually_nhdsWithin_iff.mp hgap_ev
  obtain ⟨r1, hr1, hballW⟩ := Metric.mem_nhds_iff.mp hW
  set r : ℝ := r1 / 2
  have hr_pos : 0 < r := half_pos hr1
  have hr_lt : r < r1 := half_lt_self hr1
  have hgap : ∀ x ∈ frontier D, dist x p < r → g x ≤ g p + ε / 2 := by
    intro x hx hxdist
    have hx' : x ∈ Metric.ball p r1 := Metric.ball_subset_ball hr_lt.le hxdist
    exact le_of_lt ((hballW hx') hx)
  obtain ⟨C, hC_nonneg, hbound⟩ :=
    hb.comparison_on_ball_forall hD hK hsub hcont hM hle hr_pos hgap
  have hpcl : p ∈ closure D := frontier_subset_closure hp
  have hpD : p ∉ D := by
    have hmem : p ∈ closure D \ D := by rwa [hD.frontier_eq] at hp
    exact hmem.2
  obtain ⟨rb, hrb, hbrb⟩ :=
    Metric.continuousWithinAt_iff.mp (hb.continuousOn p hpcl)
      (ε / (2 * (C + 1))) (by positivity)
  have hminpos : 0 < min r rb := lt_min hr_pos hrb
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p hminpos),
    self_mem_nhdsWithin] with x hxball hxD
  have hxr : x ∈ Metric.ball p r :=
    Metric.ball_subset_ball (min_le_left _ _) hxball
  have hxrb : x ∈ Metric.ball p rb :=
    Metric.ball_subset_ball (min_le_right _ _) hxball
  have hxcl : x ∈ closure D := subset_closure hxD
  have hb_pos : 0 < b x := hb.pos x hxcl (fun h => hpD (h ▸ hxD))
  have hb_lt : b x < ε / (2 * (C + 1)) := by
    have hdistx : dist x p < rb := Metric.mem_ball.mp hxrb
    have hdist_b := hbrb hxcl hdistx
    rw [hb.eq_zero, dist_zero_right, Real.norm_eq_abs, abs_of_pos hb_pos] at hdist_b
    exact hdist_b
  have hCb_lt : C * b x < ε / 2 := by
    have h1 : C * b x ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hb_lt.le hC_nonneg
    have h2 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      have hCpos : 0 < C + 1 := by linarith
      have hratio : C / (C + 1) < 1 := by
        rw [div_lt_one hCpos]
        linarith
      have heq : C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) := by
        field_simp [hCpos.ne']
      rw [heq]
      calc (C / (C + 1)) * (ε / 2) < 1 * (ε / 2) := by
            exact mul_lt_mul_of_pos_right hratio (half_pos hε)
        _ = ε / 2 := one_mul _
    linarith
  intro v hv
  have hboundx : v x ≤ g p + ε / 2 + C * b x := hbound v hv x ⟨hxD, hxr⟩
  linarith

/-- **Concrete barrier on the unit disc.** For `p` on the unit circle,
`z ↦ 1 - Re (p * conj z)` is a harmonic barrier at `p` on the unit disc. -/
theorem isPlaneBarrier_ball_zero_one {p : ℂ} (hp : ‖p‖ = 1) :
    IsPlaneBarrier (Metric.ball (0 : ℂ) 1) p (fun z => 1 - (p * starRingEnd ℂ z).re) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hre : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => z.re) (Metric.ball (0 : ℂ) 1) :=
      Complex.reCLM.harmonicOnNhd _
    have him : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => z.im) (Metric.ball (0 : ℂ) 1) :=
      Complex.imCLM.harmonicOnNhd _
    have hlin := (hre.const_smul (c := p.re)).add (him.const_smul (c := p.im))
    have hfun : (fun z : ℂ => (p * starRingEnd ℂ z).re) =
        (fun z : ℂ => p.re * z.re + p.im * z.im) := by
      funext z
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hlin' : InnerProductSpace.HarmonicOnNhd
        (fun z : ℂ => (p * starRingEnd ℂ z).re) (Metric.ball (0 : ℂ) 1) := by
      rw [hfun]
      exact hlin
    exact (harmonicOnNhd_const (1 : ℝ)).sub hlin'
  · exact continuousOn_const.sub
      (Complex.continuous_re.comp (continuous_const.mul Complex.continuous_conj)).continuousOn
  · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
  · intro z hz hzne
    have hzcl : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rwa [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hz
    have hzle : ‖z‖ ≤ 1 := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp hzcl
    have hlt : (p * starRingEnd ℂ z).re < 1 :=
      Complex.re_mul_conj_lt_one (by linarith [hp]) hzle (Ne.symm hzne)
    exact sub_pos.mpr hlt

/-- **Concrete barrier on an arbitrary disc.** For `q` on the boundary circle of `ball c R`,
`z ↦ 1 - Re (((q - c)/R) * conj ((z - c)/R))` is a harmonic barrier at `q` on `ball c R`. -/
theorem isPlaneBarrier_ball {c q : ℂ} {R : ℝ} (hR : 0 < R) (hq : ‖q - c‖ = R) :
    IsPlaneBarrier (Metric.ball c R) q
      (fun z => 1 - (((q - c) / R) * starRingEnd ℂ ((z - c) / R)).re) := by
  let p : ℂ := (q - c) / R
  have hp : ‖p‖ = 1 := by
    dsimp only [p]
    rw [norm_div, hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_self hR.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · let a : ℝ := p.re / R
    let b : ℝ := p.im / R
    let d : ℝ := -(p.re * c.re + p.im * c.im) / R
    let ℓ : ℂ →L[ℝ] ℝ := a • Complex.reCLM + b • Complex.imCLM
    have hℓ : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => ℓ z) (Metric.ball c R) :=
      ℓ.harmonicOnNhd _
    have hlin : InnerProductSpace.HarmonicOnNhd
        (fun z : ℂ => 1 - (ℓ z + d)) (Metric.ball c R) := by
      have hsum : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => ℓ z + d)
          (Metric.ball c R) := hℓ.add (harmonicOnNhd_const d)
      have h2 : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => 1 + -(ℓ z + d))
          (Metric.ball c R) := (harmonicOnNhd_const (1 : ℝ)).add hsum.neg
      simpa only [sub_eq_add_neg] using h2
    have hfun : (fun z : ℂ => 1 - (p * starRingEnd ℂ ((z - c) / R)).re) =
        (fun z : ℂ => 1 - (ℓ z + d)) := by
      funext z
      have hℓz : ℓ z = a * z.re + b * z.im := by simp [ℓ]
      rw [hℓz]
      simp only [a, b, d, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.div_re,
        Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.normSq_ofReal]
      field_simp [hR.ne']
      ring
    rw [hfun]
    exact hlin
  · exact continuousOn_const.sub
      (Complex.continuous_re.comp
        (continuous_const.mul (Complex.continuous_conj.comp
          ((continuous_id.sub continuous_const).div_const (R : ℂ))))).continuousOn
  · have hprod : ((q - c) / R) * starRingEnd ℂ ((q - c) / R) = 1 := by
      have h := Complex.mul_conj p
      rw [Complex.normSq_eq_norm_sq, hp, one_pow, Complex.ofReal_one] at h
      simpa only [p] using h
    rw [hprod, Complex.one_re, sub_self]
  · intro z hz hzne
    have hzcl : z ∈ Metric.closedBall c R := by
      rwa [closure_ball c hR.ne'] at hz
    have hwle : ‖(z - c) / R‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_one hR]
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hzcl
    have hne : p ≠ (z - c) / R := by
      intro heq
      have hqeq : q = z := by
        have h := congrArg (fun t : ℂ => c + R * t) heq
        dsimp only [p] at h
        have hq : c + (R : ℂ) * ((q - c) / R) = q := by
          field_simp [hR.ne']
          ring
        have hz : c + (R : ℂ) * ((z - c) / R) = z := by
          field_simp [hR.ne']
          ring
        rw [hq, hz] at h
        exact h
      exact hzne hqeq.symm
    have hlt : (p * starRingEnd ℂ ((z - c) / R)).re < 1 :=
      Complex.re_mul_conj_lt_one (by linarith [hp]) hwle hne
    exact sub_pos.mpr hlt

/-- **Concrete tangent-disc (half-disc model) barrier.** For `r > 0`, the disc of radius `r`
tangent to the real axis at `0` and centred at `r * I` has `z ↦ z.im` as a barrier at `0`. -/
theorem isPlaneBarrier_tangentBall {r : ℝ} (hr : 0 < r) :
    IsPlaneBarrier (Metric.ball ((r : ℂ) * Complex.I) r) 0 (fun z => z.im) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Complex.imCLM.harmonicOnNhd _
  · exact Complex.continuous_im.continuousOn
  · norm_num
  · intro z hz hzne
    let w : ℂ := z - (r : ℂ) * Complex.I
    have hzcl : z ∈ Metric.closedBall ((r : ℂ) * Complex.I) r := by
      rwa [closure_ball ((r : ℂ) * Complex.I) hr.ne'] at hz
    have hnorm : ‖w‖ ≤ r := by
      have h := Metric.mem_closedBall.mp hzcl
      simpa [w, dist_eq_norm] using h
    have hsqnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq : w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
      nlinarith [norm_nonneg w, hnorm, hsqnorm]
    have him_eq : w.im = z.im - r := by
      simp [w]
    have hnonneg : 0 ≤ z.im := by
      have h := Complex.abs_im_le_norm w
      have h' : |w.im| ≤ r := h.trans hnorm
      have := (abs_le.mp h').1
      linarith
    by_contra hnot
    have hzero : z.im = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
    have hwim : w.im = -r := by rw [him_eq, hzero]; ring
    have hre_sq : w.re ^ 2 ≤ 0 := by
      rw [hwim] at hsq
      nlinarith
    have hre : w.re = 0 := by
      have := sq_nonneg w.re
      nlinarith
    have hw : w = -(r : ℂ) * Complex.I := by
      apply Complex.ext
      · simpa using hre
      · simp [hwim]
    have hz0 : z = 0 := by
      have : z = w + (r : ℂ) * Complex.I := by simp [w]
      rw [this, hw]
      ring
    exact hzne hz0

end TauCeti
