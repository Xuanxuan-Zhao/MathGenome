import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L221
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LTimeGroup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSameEntry
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEntrySet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M136
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDisplace
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LFixedLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSameEntry
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Function Topology Asymptotics

namespace YeChenExp

open Specs.YeChenExp.Base (planeArea unitDisk disk)
open Specs.YeChenExp.LFixedLift (QualifyingVisit)
open Specs.YeChenExp.CLiftDef (CLiftChart CLiftData endpoint)
open Specs.YeChenExp
open Specs.YeChenExp.LLiftData (LiftLebesgueSet)

private theorem qualifyingVisits_nullMeasurable
    {param w : ℂ} {E V : Set ℂ} {r η : ℝ}
    (hE : NullMeasurableSet E planeArea) (hV : IsOpen V) :
    NullMeasurableSet {x | ∃ k, QualifyingVisit param E V r w η x k} planeArea := by
  have hcont (k : ℕ) : Continuous (((Specs.YeChenExp.Exp.f param)^[k])) :=
    (show Differentiable ℂ _ from fun x => (hasDerivAt_iterate param k x).differentiableAt).continuous
  have hmeas (k : ℕ) : MeasurableSet
      {x : ℂ | ((Specs.YeChenExp.Exp.f param)^[k]) x / (r : ℂ) ∈ V ∧
        ∀ j ≤ k, ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r ≥ ‖w‖ - η} := by
    have h₁ : MeasurableSet ((fun x => ((Specs.YeChenExp.Exp.f param)^[k]) x / (r : ℂ)) ⁻¹' V) :=
      (hV.preimage ((hcont k).div_const _)).measurableSet
    have h₂ (j : ℕ) : MeasurableSet
        {x : ℂ | ‖w‖ - η ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r} :=
      (isClosed_le continuous_const ((hcont j).norm.div_const _)).measurableSet
    have heq : {x : ℂ | ∀ j ≤ k, ‖w‖ - η ≤ ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r} =
        ⋂ j : {j : ℕ // j ≤ k}, {x : ℂ | ‖w‖ - η ≤ ‖((Specs.YeChenExp.Exp.f param)^[j.val]) x‖ / r} := by
      ext x
      simp
    apply h₁.inter
    exact (congrArg (fun S : Set ℂ => MeasurableSet S) heq).mpr (MeasurableSet.iInter fun j => h₂ j.val)
  have heq : {x | ∃ k, QualifyingVisit param E V r w η x k} =
      ⋃ k : ℕ, E ∩ {x : ℂ | ((Specs.YeChenExp.Exp.f param)^[k]) x / (r : ℂ) ∈ V ∧
        ∀ j ≤ k, ‖((Specs.YeChenExp.Exp.f param)^[j]) x‖ / r ≥ ‖w‖ - η} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, QualifyingVisit]
  rw [heq]
  exact NullMeasurableSet.iUnion fun k => hE.inter (hmeas k).nullMeasurableSet

private def hitsSmallDisk (c : ℂ) (E : Set ℂ) (m : ℕ) : Set ℂ :=
  E ∩ ⋃ k : ℕ, {x | ‖((Specs.YeChenExp.Exp.f c)^[k]) x‖ < 1 / ((m : ℝ) + 1)}

private theorem hitsSmallDisk_nullMeasurable {c : ℂ} {E : Set ℂ}
    (hE : NullMeasurableSet E planeArea) (m : ℕ) :
    NullMeasurableSet (hitsSmallDisk c E m) planeArea :=
  hE.inter (MeasurableSet.iUnion fun k =>
    (isOpen_lt (((show Differentiable ℂ _ from
      fun x => (hasDerivAt_iterate c k x).differentiableAt).continuous).norm)
      continuous_const).measurableSet).nullMeasurableSet

private theorem hitsSmallDisk_antitone (c : ℂ) (E : Set ℂ) :
    Antitone (hitsSmallDisk c E) := by
  intro m n h x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx.2
  refine ⟨hx.1, mem_iUnion.mpr ⟨k, ?_⟩⟩
  change ‖((Specs.YeChenExp.Exp.f c)^[k]) x‖ < 1 / ((m : ℝ) + 1)
  exact (show ‖((Specs.YeChenExp.Exp.f c)^[k]) x‖ < 1 / ((n : ℝ) + 1) from hk).trans_le
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h))

private theorem cluster_of_hitsSmallDisk {c x : ℂ} {E : Set ℂ}
    (hx : x ∈ ⋂ m, hitsSmallDisk c E m) (hne : ∀ k : ℕ, ((Specs.YeChenExp.Exp.f c)^[k]) x ≠ 0) :
    MapClusterPt (0 : ℂ) atTop (fun k : ℕ => ((Specs.YeChenExp.Exp.f c)^[k]) x) := by
  apply mapClusterPt_iff_frequently.mpr
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  apply frequently_atTop.mpr
  intro n
  let F := Specs.YeChenExp.Exp.f c
  let B := (Finset.range (n + 1)).image (fun k => ‖(F^[k]) x‖)
  have hB : B.Nonempty := ⟨‖(F^[0]) x‖, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let δ := B.min' hB
  have hδ : 0 < δ := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem B hB)
    change 0 < B.min' hB
    rw [← hk]
    exact norm_pos_iff.mpr (hne k)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hε hδ)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hx m).2
  have hk' := (show ‖(F^[k]) x‖ < 1 / ((m : ℝ) + 1) from hk).trans hm
  refine ⟨k, ?_, hball (by simpa [Metric.mem_ball, dist_zero_right] using hk'.trans_le (min_le_left ε δ))⟩
  by_contra! hn
  have hmem : ‖(F^[k]) x‖ ∈ B := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  exact (not_lt_of_ge (Finset.min'_le B _ hmem)) (hk'.trans_le (min_le_right ε δ))


private theorem firstEntry_fiber_measurable {f : ℂ → ℂ} (hf : Continuous f)
    {D : Set ℂ} (hD : IsOpen D) (s : ℕ) :
    MeasurableSet {x | (f^[s]) x ∈ D ∧ ∀ j < s, (f^[j]) x ∉ D} := by
  have hm (j : ℕ) : MeasurableSet ((f^[j]) ⁻¹' D) :=
    (hD.preimage (hf.iterate j)).measurableSet
  have heq : {x | ∀ j < s, (f^[j]) x ∉ D} =
      ⋂ j : Fin s, ((f^[j.val]) ⁻¹' D)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_preimage]
    exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩
  apply (hm s).inter
  exact (congrArg (fun S : Set ℂ => MeasurableSet S) heq).mpr (MeasurableSet.iInter fun j => (hm j.val).compl)

private theorem area_of_lift_charts
    {param : ℂ} {D A : Set ℂ} {φ : ℂ → ℂ} {M L R : ℝ}
    (hM : 1 < M) (hA : NullMeasurableSet A planeArea)
    (hφ : D12Complex.HolomorphicOn D φ) (hmaps : MapsTo φ D unitDisk)
    (s : A → ℕ)
    (hs : ∀ x : A, ((Specs.YeChenExp.Exp.f param)^[s x]) x ∈ D ∧
      ∀ j < s x, ((Specs.YeChenExp.Exp.f param)^[j]) x ∉ D)
    (C : ∀ x : A, CLiftChart M (((Specs.YeChenExp.Exp.f param)^[s x]) ⁻¹' D)
      (φ ∘ ((Specs.YeChenExp.Exp.f param)^[s x])) x)
    (hentry : ∀ x : A, ∀ j < s x, ((Specs.YeChenExp.Exp.f param)^[j]) ((C x).J (M : ℂ)) ∉ D)
    (hR : ∀ x : A, (C x).J (M : ℂ) ∈ disk 0 R)
    (hJac : ∀ x : A, L ≤ M * ‖deriv (C x).J (M : ℂ) / deriv (C x).J 1‖ ^ 2) :
    ENNReal.ofReal L * planeArea A ≤ planeArea (disk 0 R) := by
  classical
  let f := Specs.YeChenExp.Exp.f param
  have hdiff (j : ℕ) : Differentiable ℂ (f^[j]) :=
    fun x => (hasDerivAt_iterate param j x).differentiableAt
  have hunique {x : ℂ} {i j : ℕ}
      (hi : (f^[i]) x ∈ D ∧ ∀ t < i, (f^[t]) x ∉ D)
      (hj : (f^[j]) x ∈ D ∧ ∀ t < j, (f^[t]) x ∉ D) : i = j :=
    le_antisymm (le_of_not_gt fun h => hi.2 _ h hj.1)
      (le_of_not_gt fun h => hj.2 _ h hi.1)
  let data : CLiftData M ℕ := {
    one_lt := hM
    A := A
    measurable_A := hA
    label := s
    measurable_fiber := by
      intro j
      have heq : {x : ℂ | ∃ hx : x ∈ A, s ⟨x, hx⟩ = j} =
          A ∩ {x | (f^[j]) x ∈ D ∧ ∀ t < j, (f^[t]) x ∉ D} := by
        ext x
        constructor
        · rintro ⟨hx, rfl⟩
          exact ⟨hx, hs ⟨x, hx⟩⟩
        · rintro ⟨hx, hj⟩
          exact ⟨hx, hunique (hs ⟨x, hx⟩) hj⟩
      rw [heq]
      exact hA.inter (firstEntry_fiber_measurable (by simpa using (hdiff 1).continuous) hφ.1 j).nullMeasurableSet
    U := fun j => (f^[j]) ⁻¹' D
    G := fun j => φ ∘ (f^[j])
    holomorphic := fun j => ⟨hφ.1.preimage (hdiff j).continuous,
      fun x hx => (hφ.2 _ hx).comp x (hdiff j x)⟩
    into_disk := fun _ _ hx => hmaps hx
    input_mem := fun x => (hs x).1
    chart := C }
  have hout (x : A) : (f^[s x]) (endpoint data x) ∈ D := by
    exact (C x).mapsTo ((C x).segment_subset ⟨M, ⟨hM.le, le_rfl⟩, rfl⟩)
  have hlabel (x y : A) (hxy : endpoint data x = endpoint data y) : s x = s y := by
    apply hunique (x := endpoint data x) ⟨hout x, hentry x⟩
    rw [hxy]
    exact ⟨hout y, hentry y⟩
  obtain ⟨_, _, _, hw, hbound⟩ := YeChenExp.CLiftData.lift_area data (disk 0 R) hlabel
    (fun _ ⟨x, hx⟩ => hx ▸ hR x) Metric.isOpen_ball.measurableSet.nullMeasurableSet
  let weight := fun x : ℂ => if hx : x ∈ A then
    ENNReal.ofReal (‖deriv (C ⟨x, hx⟩).J (M : ℂ) / deriv (C ⟨x, hx⟩).J 1‖ ^ 2) else 0
  change ENNReal.ofReal M * (∫⁻ x in A, weight x ∂planeArea) ≤ _ at hbound
  calc
    ENNReal.ofReal L * planeArea A = ∫⁻ _ in A, ENNReal.ofReal L ∂planeArea := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x in A, ENNReal.ofReal M * weight x ∂planeArea := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ hA] with x hx
      rw [show weight x = ENNReal.ofReal
          (‖deriv (C ⟨x, hx⟩).J (M : ℂ) / deriv (C ⟨x, hx⟩).J 1‖ ^ 2) from dite_eq_left hx,
        ← ENNReal.ofReal_mul (zero_le_one.trans hM.le)]
      exact ENNReal.ofReal_le_ofReal (hJac ⟨x, hx⟩)
    _ ≤ planeArea (disk 0 R) := by
      rw [lintegral_const_mul'' _ (show AEMeasurable weight (planeArea.restrict A) from hw.restrict)]
      exact hbound

private theorem area_tendsto_zero_of_stretch_bound
    {ι : Type} {l : Filter ι} {A : ι → Set ℂ} {B : Set ℂ}
    (hB : planeArea B ≠ ∞)
    (h : ∀ L : ℝ, 0 < L → ∀ᶠ i in l, ENNReal.ofReal L * planeArea (A i) ≤ planeArea B) :
    Tendsto (fun i => planeArea (A i)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases htop : ε = ∞
  · simp [htop]
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let L : ℝ := (planeArea B).toReal / ε.toReal + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hlarge : planeArea B < ENNReal.ofReal L * ε := by
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hL.le,
      ← ENNReal.ofReal_toReal hB]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
    dsimp [L]
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  exact (h L hL).mono fun i hi => le_of_not_gt fun ht =>
    (not_lt_of_ge hi) (hlarge.trans_le (by gcongr))

private theorem eventually_forall_of_sequences
    {l : Ultrafilter ℕ} {P Q : ℕ → ℂ → ℕ → ℕ → Prop}
    (h : ∀ (x : ℕ → ℂ) (k s : ℕ → ℕ),
      (∀ᶠ i in l.toFilter, P i (x i) (k i) (s i)) →
      ∀ᶠ i in l.toFilter, Q i (x i) (k i) (s i)) :
    ∀ᶠ i in l.toFilter, ∀ x k s, P i x k s → Q i x k s := by
  classical
  by_contra hn
  have hbad : ∀ᶠ i in l.toFilter, ∃ x k s, P i x k s ∧ ¬ Q i x k s :=
    (Ultrafilter.eventually_not.mpr hn).mono fun i hi => by push Not at hi; exact hi
  let tuple (i : ℕ) : ℂ × ℕ × ℕ :=
    if hi : ∃ t : ℂ × ℕ × ℕ, P i t.1 t.2.1 t.2.2 ∧ ¬ Q i t.1 t.2.1 t.2.2
    then hi.choose else (0, 0, 0)
  have ht : ∀ᶠ i in l.toFilter, P i (tuple i).1 (tuple i).2.1 (tuple i).2.2 ∧
      ¬ Q i (tuple i).1 (tuple i).2.1 (tuple i).2.2 := by
    filter_upwards [hbad] with i hi
    have hex : ∃ t : ℂ × ℕ × ℕ, P i t.1 t.2.1 t.2.2 ∧ ¬ Q i t.1 t.2.1 t.2.2 := by
      obtain ⟨x, k, s, h⟩ := hi
      exact ⟨(x, k, s), h⟩
    simpa only [tuple, dite_eq_left hex] using hex.choose_spec
  have hgood := h (fun i => (tuple i).1) (fun i => (tuple i).2.1)
    (fun i => (tuple i).2.2) (ht.mono fun _ hi => hi.1)
  exact (ht.and hgood).exists.elim fun _ hi => hi.1.2 hi.2

open Specs.YeChenExp.CDepthDef (depthAngle depthDelta depthHalfPlane depthLogChart)
open Specs.YeChenExp.L213 (StretchNeighborhood)


private theorem no_three_marked_of_positive_hits {c : ℂ} {μ : ℂ → ℂ} {E : Set ℂ}
    (hRegime : MRegime.MRegime c μ) (hE : NullMeasurableSet E planeArea)
    (hLeb : LiftLebesgueSet μ E) (hPos : 0 < planeArea (⋂ m, hitsSmallDisk c E m)) :
    ¬ ∃ s : ℕ → Specs.YeChenExp.MThreeData.ThreeMarkedOrbitData,
      Specs.YeChenExp.MThreeData.Admissible ⟨c, hRegime.1.1⟩ atTop s := by
  let p : Specs.YeChenExp.Exp.Parameter := ⟨c, hRegime.1.1⟩
  let S := ⋂ m, hitsSmallDisk c E m
  have hS : NullMeasurableSet S planeArea :=
    NullMeasurableSet.iInter (hitsSmallDisk_nullMeasurable hE)
  have hx0 : ∀ᵐ x : ℂ ∂planeArea, x ≠ 0 := by
    rw [ae_iff]
    simp [planeArea]
  have hMark : ∀ᵐ x ∂planeArea.restrict S,
      x ∈ Specs.YeChenExp.Julia.J p ∧ ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun k : ℕ => ((Specs.YeChenExp.Exp.f c)^[k]) x) := by
    rw [ae_restrict_iff'₀ hS]
    filter_upwards [hx0] with x hne hx
    refine ⟨by change x ∈ Specs.YeChenExp.Julia.J c; rw [hRegime.1.2.1]; trivial,
      (hLeb.2.1 x (mem_iInter.mp hx 0).1).1, cluster_of_hitsSmallDisk hx ?_⟩
    intro k
    cases k with
    | zero => exact hne
    | succ k => exact iterate_ne_zero hRegime.1.1 (Nat.succ_pos k) x
  obtain ⟨K, C, ε, _, hK, hKb, hKpos, hε, hpts, hentry⟩ :=
    exists_first_entry_set p μ S (not_hyperbolic_of_all_repelling hRegime.1.2.2.1)
      hRegime.1.2.2.2 hS hPos hMark
  refine threeMarked_obstruction p μ K C hRegime.1.2.2.2 hK.nullMeasurableSet
    (fun x hx => (hpts x hx).1) hKb hKpos
    (fun x hx => ⟨(hpts x hx).2.2.1, (hpts x hx).2.1⟩)
    ⟨ε, hε, fun x hx => (hpts x hx).2.2.2.2.1⟩ ?_
  exact ⟨ε, hε, fun s hs x hx => by
    obtain ⟨k, _, hprior, hlower, hupper⟩ := hentry s hs.1 hs.2 x hx
    exact ⟨k, hupper, hprior, hlower⟩⟩

private theorem qualifyingVisits_tendsto_zero_of_null_hits
    {c w : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {E V : Set ℂ} {R η : ℝ}
    (hr : Scales.IsScale U r) (hE : NullMeasurableSet E planeArea)
    (hR : E ⊆ disk 0 R) (hV : Bornology.IsBounded V)
    (hzero : planeArea (⋂ m, hitsSmallDisk c E m) = 0) :
    Tendsto (fun n => planeArea {x | ∃ k, QualifyingVisit c E V (r n) w η x k})
      (Limits.freeFilter U) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hV.exists_norm_le
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hfinite : ∃ m, planeArea (hitsSmallDisk c E m) ≠ ⊤ :=
    ⟨0, ne_top_of_le_ne_top (measure_ball_lt_top (μ := planeArea)).ne
      (measure_mono fun _ hx => hR hx.1)⟩
  have hlim := tendsto_measure_iInter_atTop (μ := planeArea)
    (hitsSmallDisk_nullMeasurable (c := c) hE) (hitsSmallDisk_antitone c E) hfinite
  rw [hzero] at hlim
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp hlim) ε hε).exists
  have hrsmall := (hr.2.const_mul C).eventually_lt_const
    (show C * 0 < 1 / ((m : ℝ) + 1) by rw [mul_zero]; positivity)
  filter_upwards [hrsmall] with n hn
  refine (measure_mono ?_).trans hm
  rintro x ⟨k, hx, hv, _⟩
  refine ⟨hx, mem_iUnion.mpr ⟨k, ?_⟩⟩
  have hb := (hB _ hv).trans (le_max_left B 1)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le] at hb
  exact ((div_le_iff₀ (hr.1 n)).mp hb).trans_lt hn

private theorem stretch_neighborhood (M : ℝ) (hM : 1 < M) :
    ∃ W : Set ℂ, StretchNeighborhood W ∧ Complex.ofReal '' Icc (1 : ℝ) M ⊆ W := by
  let c : ℝ := (1 + M) / 2
  let W := Metric.ball (c : ℂ) (M / 2)
  have hsub : Complex.ofReal '' Icc (1 : ℝ) M ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    change dist (t : ℂ) (c : ℂ) < M / 2
    rw [dist_eq_norm]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by dsimp [c]; linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩
  have hcl : closure W ⊆ Metric.closedBall (c : ℂ) (M / 2) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  refine ⟨W, ⟨Metric.isOpen_ball, hsub ⟨1, ⟨le_rfl, hM.le⟩, by simp⟩,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl, ?_⟩, hsub⟩
  intro z hz
  have hn : ‖z - (c : ℂ)‖ ≤ M / 2 := by simpa [dist_eq_norm] using hcl hz
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1
  change 0 < z.re
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  dsimp [c] at hre
  linarith

private theorem chart_of_stretch {param z x : ℂ} {s : ℕ} {D W : Set ℂ}
    {φ ψ J : ℂ → ℂ} {M : ℝ}
    (hφ : D12Complex.BiholomorphicPair D unitDisk φ ψ)
    (hhalf : W ⊆ depthHalfPlane) (hseg : Complex.ofReal '' Icc (1 : ℝ) M ⊆ W)
    (hδ : 0 < depthDelta φ z) (hone : J 1 = x) (hun : Specs.YeChenExp.Base.UnivalentOn W J)
    (heq : EqOn (((Specs.YeChenExp.Exp.f param)^[s]) ∘ J) (depthLogChart φ ψ z) W) :
    ∃ C : CLiftChart M (((Specs.YeChenExp.Exp.f param)^[s]) ⁻¹' D)
      (φ ∘ ((Specs.YeChenExp.Exp.f param)^[s])) x, C.J = J := by
  let e := fun V : ℂ =>
    Complex.exp (Complex.I * (depthAngle φ z : ℂ) - (depthDelta φ z : ℂ) * V)
  have he : MapsTo e W unitDisk := by
    intro V hV
    have hv : 0 < V.re := hhalf hV
    change e V ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    dsimp only [e]
    rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos hδ hv)
  have hpeq (V : ℂ) (hV : V ∈ W) :
      ((Specs.YeChenExp.Exp.f param)^[s]) (J V) = ψ (e V) := by
    dsimp only [e]
    rw [mul_comm Complex.I (depthAngle φ z : ℂ)]
    exact heq hV
  refine ⟨⟨depthAngle φ z, depthDelta φ z, hδ, W, J, hseg, hun, ?_, hone, ?_⟩, rfl⟩
  · intro V hV
    change ((Specs.YeChenExp.Exp.f param)^[s]) (J V) ∈ D
    rw [hpeq V hV]
    exact hφ.2.2.2.1 (he hV)
  · intro V hV
    change φ (((Specs.YeChenExp.Exp.f param)^[s]) (J V)) = e V
    rw [hpeq V hV]
    exact hφ.2.2.2.2.2 (he hV)


private theorem area_vanishes_from_lifted_stretches
    {l : Ultrafilter ℕ} {param : ℂ} {A D : ℕ → Set ℂ}
    {φ ψ : ℕ → ℂ → ℂ} {R : ℝ}
    (hA : ∀ i, NullMeasurableSet (A i) planeArea)
    (hR : ∀ i, A i ⊆ disk 0 R)
    (hD : ∀ᶠ i in l.toFilter, D12Complex.BiholomorphicPair (D i) unitDisk (φ i) (ψ i))
    (hfirst : ∀ᶠ i in l.toFilter, ∀ x ∈ A i,
      ∃ s, ((Specs.YeChenExp.Exp.f param)^[s]) x ∈ D i ∧
        ∀ j < s, ((Specs.YeChenExp.Exp.f param)^[j]) x ∉ D i)
    (hseq : ∀ (x : ℕ → ℂ) (s : ℕ → ℕ),
      (∀ᶠ i in l.toFilter, x i ∈ A i ∧
        ((Specs.YeChenExp.Exp.f param)^[s i]) (x i) ∈ D i ∧
        ∀ j < s i, ((Specs.YeChenExp.Exp.f param)^[j]) (x i) ∉ D i) →
      let f := Specs.YeChenExp.Exp.f param
      let z := fun i => (f^[s i]) (x i)
      ∃ J : ℕ → ℂ → ℂ,
        (∀ᶠ i in l.toFilter, 0 < depthDelta (φ i) (z i)) ∧
        (∀ W, StretchNeighborhood W → ∀ᶠ i in l.toFilter,
          J i 1 = x i ∧ Specs.YeChenExp.Base.UnivalentOn W (J i) ∧
          EqOn ((f^[s i]) ∘ J i) (depthLogChart (φ i) (ψ i) (z i)) W) ∧
        ∀ M : ℝ, 1 < M →
          (∀ᶠ i in l.toFilter, ∀ j < s i, (f^[j]) (J i (M : ℂ)) ∉ D i) ∧
          Tendsto (fun i => J i (M : ℂ) - x i) l.toFilter (𝓝 0) ∧
          (∃ F : ℕ → ℂ → ℂ,
            (∀ᶠ i in l.toFilter, Specs.YeChenExp.Base.Jac (F i) (x i) =
              M * ‖deriv (J i) (M : ℂ) / deriv (J i) 1‖ ^ 2) ∧
            Tendsto (fun i => Specs.YeChenExp.Base.Jac (F i) (x i)) l.toFilter (𝓝 M))) :
    Tendsto (fun i => planeArea (A i)) l.toFilter (𝓝 0) := by
  classical
  let f := Specs.YeChenExp.Exp.f param
  let First (i : ℕ) (x : ℂ) (s : ℕ) :=
    (f^[s]) x ∈ D i ∧ ∀ j < s, (f^[j]) x ∉ D i
  apply area_tendsto_zero_of_stretch_bound (B := disk 0 (R + 1))
    (show planeArea (disk 0 (R + 1)) ≠ ∞ from measure_ball_ne_top)
  intro L hL
  let M := L + 1
  have hM : 1 < M := by dsimp [M]; linarith
  obtain ⟨W, hW, hseg⟩ := stretch_neighborhood M hM
  let Good (i : ℕ) (x : ℂ) (s : ℕ) :=
    ∃ C : CLiftChart M ((f^[s]) ⁻¹' D i) (φ i ∘ (f^[s])) x,
      (∀ j < s, (f^[j]) (C.J (M : ℂ)) ∉ D i) ∧
      C.J (M : ℂ) ∈ disk 0 (R + 1) ∧
      L ≤ M * ‖deriv C.J (M : ℂ) / deriv C.J 1‖ ^ 2
  have hunif := eventually_forall_of_sequences (l := l)
    (P := fun i x (_ : ℕ) s => x ∈ A i ∧ First i x s)
    (Q := fun i x (_ : ℕ) s => Good i x s) (by
      intro x _ s hx
      obtain ⟨J, hδ, hJ, hN⟩ := hseq x s hx
      obtain ⟨hentry, hnear, F, hjac, hconv⟩ := hN M hM
      have hnorm : ∀ᶠ i in l.toFilter, ‖J i (M : ℂ) - x i‖ < 1 :=
        (hnear.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mono
          fun i hi => mem_ball_zero_iff.mp hi
      have hjacLower : ∀ᶠ i in l.toFilter, L < Specs.YeChenExp.Base.Jac (F i) (x i) :=
        hconv.eventually (Ioi_mem_nhds (by dsimp [M]; linarith))
      filter_upwards [hδ, hJ W hW, hD, hentry, hx, hnorm, hjac, hjacLower]
        with i hδi hJi hDi hentryi hxi hni hji hli
      have hhalf : W ⊆ depthHalfPlane := subset_closure.trans hW.2.2.2
      obtain ⟨C, hC⟩ := chart_of_stretch hDi hhalf hseg hδi hJi.1 hJi.2.1 hJi.2.2
      refine ⟨C, ?_⟩
      rw [hC]
      refine ⟨hentryi, ?_, (hji ▸ hli).le⟩
      change J i (M : ℂ) ∈ Metric.ball 0 (R + 1)
      rw [mem_ball_zero_iff]
      have hxiR : ‖x i‖ < R := mem_ball_zero_iff.mp (hR i hxi.1)
      calc
        ‖J i (M : ℂ)‖ = ‖(J i (M : ℂ) - x i) + x i‖ := by rw [sub_add_cancel]
        _ ≤ ‖J i (M : ℂ) - x i‖ + ‖x i‖ := norm_add_le _ _
        _ < R + 1 := by linarith)
  filter_upwards [hD, hfirst, hunif] with i hDi hsi hui
  have hex (x : A i) : ∃ s, First i x s := hsi x x.property
  let s := fun x => (hex x).choose
  have hs (x : A i) : First i x (s x) := (hex x).choose_spec
  have hgood (x : A i) : Good i x (s x) := hui x 0 (s x) ⟨x.property, hs x⟩
  choose C hentry htarget hlower using hgood
  exact area_of_lift_charts hM (hA i) hDi.1 hDi.2.2.1 s hs C hentry htarget hlower


open Specs.YeChenExp LReturns Limits LComponentData CPuzzleDef LLiftData L213
open CDepthDef CReturnDef CAnnulusDef LInnerKernel LLiftNormalization

private def FixedSectionRotations (U : FreeUltrafilter) (param : ℂ)
    (r : ℕ → ℝ) (P : ℂ → ℂ) : Prop :=
  ∀ (p q : ℕ → ℕ) (a b X : ℝ) (V W : ℕ → Set ℂ) (c : ℕ → ℂ)
    (φ ψ : ℕ → ℂ → ℂ),
    let f := Specs.YeChenExp.Exp.f param
    let chart := fun i Z => (r i : ℂ) * P Z
    let Φ := fun i => annulusPhi f (chart i) (V i) (W i) (p i) (q i) a b
    let D := fun i => annulusInnerDisk (Φ i) X
    let H := fun i => returnHeight (p i) (q i) a b
    0 < X → ReturnData U.1 f (Ioi 0) chart p q a b →
    IsSectionAnnulus U Φ chart f p q a b (Ioi 0) X 1 →
    (∀ᶠ i in freeFilter U, 0 ∉ closure (D i) ∧
      IsAnnulusRiemannCoordinate (D i) (c i) (φ i) (ψ i) ∧
      (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
      ∀ y ∈ D i, (f^[p i]) y = y → y = c i) →
    ∀ b₀ > (0 : ℝ),
      DepthRotationAt (freeFilter U) D φ H f 1 p (fun _ => a) b₀ ∧
      DepthRotationAt (freeFilter U) D φ H f 1 q (fun _ => -b) b₀

/-- Assemble the two frozen dynamical premises in the supplied translation
coordinates. The rotation comparison must apply to the very disk and
coordinate selected by the first-entry premise. -/
private theorem fixed_disk_vanishing_area_in_chart
    (lift : LFixedLift.fixed_disk_first_entry_lift_type)
    (same : LSameEntry.fixed_disk_same_entry_type)
    {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {mark : ℂ} {Γ E : Set ℂ} {R : ℝ}
    (hd : LComponentData param μ U r d mark) (hΓ : PuzzleBoundary param Γ)
    (hR : E ⊆ disk 0 R) (hE : NullMeasurableSet E planeArea)
    (hLeb : LiftLebesgueSet μ E)
    {G : AddSubgroup (SignedTime U)}
    (hG : (G : Set (SignedTime U)) = signedReturnTimes param U r (returnComponent param U r d mark))
    {P Q : ℂ → ℂ} {β : G →+ ℝ}
    (hP : D12Complex.BiholomorphicPair depthHalfPlane (returnComponent param U r d mark) P Q)
    (hβ : Function.Injective β) (hnd : ¬ DiscreteTopology (range β))
    (htrans : ∀ t : G,
      EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r (returnComponent param U r d mark) t) ∘ P)
        (fun Z => Z + (β t : ℂ) * Complex.I) depthHalfPlane)
    (hrotation : FixedSectionRotations U param r P) :
    ∀ w ∈ returnComponent param U r d mark, ∃ (V : Set ℂ) (η : ℝ),
      IsOpen V ∧ w ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ returnComponent param U r d mark ∧
      0 < η ∧ η < ‖w‖ ∧
      let A := fun i => {x | ∃ k, QualifyingVisit param E V (r i) w η x k}
      (∀ i, NullMeasurableSet (A i) planeArea) ∧
      Tendsto (fun i => planeArea (A i)) (freeFilter U) (𝓝 0) := by
  intro w hw
  let f := Specs.YeChenExp.Exp.f param
  let Z := Q w
  have hZ : 0 < Z.re := hP.2.2.2.1 hw
  have hPw : P Z = w := hP.2.2.2.2.2 hw
  let X := Z.re / 4
  let Xminus := Z.re / 8
  let Xplus := 3 * Z.re / 4
  have hm : 0 < Xminus := by dsimp [Xminus]; positivity
  have hmx : Xminus < X := by dsimp [Xminus, X]; linarith
  have hxp : X < Xplus := by dsimp [X, Xplus]; linarith
  have hpZ : Xplus < Z.re := by dsimp [Xplus]; linarith
  have hgap : X < Xplus - X := by dsimp [X, Xplus]; linarith
  obtain ⟨basis, p, q, V, W, center, φ, ψ, η, O,
    hb₀, hb₁, hp, hq, ha, hb, hirr, _, hret, hann, hη, hηw, hO, hwO, hcomp, hcl,
    hentries, _, hLift⟩ :=
    lift hd hΓ hLeb G hG P Q β hP hβ hnd htrans Z Xminus X Xplus hm hmx hxp hpZ hgap
  let a := β (basis 0)
  let b := -β (basis 1)
  let H := fun i => returnHeight (p i) (q i) a b
  let D := fun y i => annulusInnerDisk
    (annulusPhi f (fun z => (r i : ℂ) * P z) (V i) (W i) (p i) (q i) a b) y
  let A := fun i => {x | ∃ k, QualifyingVisit param E O (r i) w η x k}
  have hmeas i : NullMeasurableSet (A i) planeArea := qualifyingVisits_nullMeasurable hE hO
  refine ⟨O, η, hO, hPw ▸ hwO, hcomp, ?_, hη, hPw ▸ hηw, hmeas, ?_⟩
  · apply hcl.trans
    rintro _ ⟨z, hz, rfl⟩
    exact hP.2.2.1 ((hm.trans hmx).trans (hxp.trans hz))
  have hrot := hrotation p q a b X V W center φ ψ (hm.trans hmx) hret hann
    (hentries.mono fun _ hi => ⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1⟩)
  have hH : Tendsto H (freeFilter U) atTop := by
    obtain ⟨_, _, hI, hne, hord, _, _, hpos, hc, hpc, hqc, _⟩ := hret
    exact YeChenExp.returnHeight_tendsto U.1 p q a b ha hb
      (YeChenExp.returnSliceCount_tendsto U.1 f (Ioi 0) _ p q a b
        hI hne hord ha hb hpos hc hpc hqc)
  have hcoord : ∀ᶠ i in freeFilter U, D12Complex.BiholomorphicPair (D X i) unitDisk (φ i) (ψ i) :=
    hentries.mono fun _ hi => hi.2.2.1.2.1
  apply area_vanishes_from_lifted_stretches (l := U.1) (A := A) hmeas
    (fun _ _ hx => hR hx.choose_spec.1) hcoord
  · filter_upwards [hentries] with i hi x hx
    obtain ⟨k, hk⟩ := hx
    rw [← hPw] at hk
    obtain ⟨_, s, _, _, hs⟩ := hi.2.2.2.2.2 x k hk
    exact ⟨s, hs.2.1, fun j hj => (hs.2.2 j hj).1⟩
  · intro x s hsource
    classical
    let k (i : ℕ) : ℕ := if hx : x i ∈ A i then hx.choose else 0
    have hdata : ∀ᶠ i in freeFilter U, QualifyingVisit param E O (r i) (P Z) η (x i) (k i) ∧
        IsFirstLiftEntry param (D X i) (r i) (‖P Z‖ - η) (x i) (s i) ((f^[s i]) (x i)) := by
      filter_upwards [hentries, hsource] with i hi hxi
      have hk : QualifyingVisit param E O (r i) (P Z) η (x i) (k i) := by
        rw [hPw]
        simpa only [k, dite_eq_left hxi.1] using hxi.1.choose_spec
      have ⟨_, t, _, _, ht⟩ := hi.2.2.2.2.2 _ _ hk
      have he : t = s i := le_antisymm
        (le_of_not_gt fun h => (ht.2.2 _ h).1 hxi.2.1)
        (le_of_not_gt fun h => hxi.2.2 _ h ht.2.1)
      exact ⟨hk, he ▸ ht⟩
    obtain ⟨κ, hκ, hlim, hstretch⟩ := hLift x k s hdata
    obtain ⟨hδ, hδpos, J, hJ, hJN⟩ := hstretch
    have hbefore : ∀ᶠ i in freeFilter U,
        0 < depthDelta (φ i) ((f^[s i]) (x i)) ∧ x i ∈ E ∧ (f^[s i]) (x i) ∈ D X i ∧
        ∀ j < s i, (f^[j]) (x i) ∉ D X i ∧
          (f^[j]) (x i) ∉ closure (D Xminus i) \ D Xplus i := by
      filter_upwards [hδpos, hdata, hentries] with i hδi hdi hei
      obtain ⟨hband, t, ht, _, hti⟩ := hei.2.2.2.2.2 _ _ hdi.1
      have he : t = s i := le_antisymm
        (le_of_not_gt fun h => (hti.2.2 _ h).1 hdi.2.2.1)
        (le_of_not_gt fun h => (hdi.2.2.2 _ h).1 hti.2.1)
      refine ⟨hδi.1, hdi.1.1, hdi.2.2.1, fun j hj => ⟨(hdi.2.2.2 j hj).1, ?_⟩⟩
      exact hband j (hj.le.trans (he ▸ ht))
    have hHpos : ∀ᶠ i in freeFilter U, 0 < H i :=
      ((tendsto_atTop.mp hH) 1).mono fun _ hi => zero_lt_one.trans_le hi
    refine ⟨J, hδpos.mono (fun _ hi => hi.1),
      fun B hB => (hJ B hB).mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩, ?_⟩
    intro M hM
    have hsame := same hd hΓ hLeb G hG P Q β hP hβ hnd htrans basis p q
      hb₀ hb₁ hp hq ha hb hirr V W Xminus X Xplus hm hmx hxp hgap hret hann φ ψ
      (hcoord.and hHpos) hH hrot M hM x s J κ hκ hlim.2.1 hδ hbefore hJ
    obtain ⟨hnear, F, hF, hconv⟩ := hJN M hM
    exact ⟨hsame.mono (fun _ hi => hi.2), hnear, F, hF.mono (fun _ hi => hi.2.2.2.1), hconv⟩


/-- Transfer the circle-coordinate estimates once the annular section has
been identified with the disk used by the lift. At that section the center
is determined by uniqueness of the fixed point of the p-return. -/
private theorem rotation_at_of_section_agreement
    {l : Ultrafilter ℕ} {f : ℂ → ℂ} {p q : ℕ → ℕ} {a b X : ℝ}
    {H : ℕ → ℝ} {D : ℕ → Set ℂ} {Φ : (i : ℕ) → ℝ → AddCircle (H i) → ℂ}
    {c c' : ℕ → ℂ} {φ ψ : ℕ → ℂ → ℂ}
    (hAgree : ∀ᶠ i in l.toFilter, annulusInnerDisk (Φ i) X = D i)
    (hFixed : ∀ᶠ i in l.toFilter, c' i ∈ annulusInnerDisk (Φ i) X ∧ (f^[p i]) (c' i) = c' i)
    (hCoord : ∀ᶠ i in l.toFilter, IsAnnulusRiemannCoordinate (D i) (c i) (φ i) (ψ i) ∧
      ∀ z ∈ D i, (f^[p i]) z = z → z = c i)
    (hEst :
      (∀ᶠ i in l.toFilter, D12Complex.BiholomorphicPair unitDisk
        (annulusInnerDisk (Φ i) X) (ψ i) (φ i) ∧ φ i (c' i) = 0) →
      ∀ b₀ > (0 : ℝ),
        (∀ᶠ i in l.toFilter, ∀ y,
          ENNReal.ofReal b₀ ≤ depth (annulusInnerDisk (Φ i) X) (φ i) (H i) y →
          (f^[p i]) y ∈ annulusInnerDisk (Φ i) X ∧ (f^[q i]) y ∈ annulusInnerDisk (Φ i) X) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ y,
          ENNReal.ofReal b₀ ≤ depth (annulusInnerDisk (Φ i) X) (φ i) (H i) y →
          H i * ‖φ i ((f^[p i]) y) - CRotation.returnRotation (H i) 1 a * φ i y‖ ≤ ε ∧
          H i * ‖φ i ((f^[q i]) y) - CRotation.returnRotation (H i) 1 (-b) * φ i y‖ ≤ ε) :
    ∀ b₀ > (0 : ℝ),
      DepthRotationAt l.toFilter D φ H f 1 p (fun _ => a) b₀ ∧
      DepthRotationAt l.toFilter D φ H f 1 q (fun _ => -b) b₀ := by
  have hc' : ∀ᶠ i in l.toFilter,
      D12Complex.BiholomorphicPair unitDisk (annulusInnerDisk (Φ i) X) (ψ i) (φ i) ∧
        φ i (c' i) = 0 := by
    filter_upwards [hAgree, hFixed, hCoord] with i he hf hc
    rw [he]
    obtain ⟨_, ⟨hφ, hψ, hmφ, hmψ, hl, hr⟩, hzero⟩ := hc.1
    refine ⟨⟨hψ, hφ, hmψ, hmφ, hr, hl⟩, ?_⟩
    rw [hc.2 _ (he ▸ hf.1) hf.2, hzero]
  intro b₀ hb₀
  obtain ⟨hin, herror⟩ := hEst hc' b₀ hb₀
  have hin' := (hAgree.and hin).mono fun i ⟨he, hi⟩ => by simpa only [he] using hi
  have herr (ε : ℝ) (hε : 0 < ε) :=
    (hAgree.and (herror ε hε)).mono fun i ⟨he, hi⟩ => by simpa only [he] using hi
  exact ⟨⟨hin'.mono (fun _ hi y hy => (hi y hy).1),
    fun ε hε => (herr ε hε).mono (fun _ hi y hy => by
      simpa only [CRotation.returnRotation, Int.cast_one, neg_mul] using (hi y hy).1)⟩,
    ⟨hin'.mono (fun _ hi y hy => (hi y hy).2),
    fun ε hε => (herr ε hε).mono (fun _ hi y hy => by
      simpa only [CRotation.returnRotation, Int.cast_one, neg_mul] using (hi y hy).2)⟩⟩


open private upper_to_right from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)

/-- The parabolic centralizer gives a single coordinate and an additive
displacement function on any group of signed times acting isomorphically. -/
private theorem parabolic_signed_time_chart
    {A : Set ℂ} {G : Subgroup (Aut A)} {S : Type*} [AddGroup S]
    (e : Multiplicative S ≃* G)
    (hcomm : ∀ g k : G, g * k = k * g)
    (hnd : ¬ DiscreteTopology G)
    (hpara : ∀ g : G, g ≠ 1 → Specs.YeChenExp.L221.IsParabolic (g : Aut A)) :
    ∃ (P Q : ℂ → ℂ) (β : S →+ ℝ),
      D12Complex.BiholomorphicPair depthHalfPlane A P Q ∧
      Function.Injective β ∧ ¬ DiscreteTopology (range β) ∧
      ∀ t : S, EqOn (Q ∘ LAut.toPlaneMap (e (Multiplicative.ofAdd t) : Aut A) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) depthHalfPlane := by
  classical
  have hne : ∃ g : G, g ≠ 1 := by
    by_contra! h
    let : Subsingleton G := ⟨fun g k => (h g).trans (h k).symm⟩
    exact hnd inferInstance
  obtain ⟨g, hg⟩ := hne
  obtain ⟨P, Q, b, hb, hPQ, hPg⟩ := hpara g hg
  let ℍ := D12Complex.upperHalfPlane
  let U : ℂ → ℂ := fun z => Complex.I * Q z
  let V : ℂ → ℂ := fun z => P (-Complex.I * z)
  have hUV : D12Complex.BiholomorphicPair A ℍ U V :=
    pair_comp (pair_symm hPQ) (pair_symm upper_to_right)
  obtain ⟨C, hC, _, hconj⟩ := MAutomorphism.chart_conjugacy hUV
  let F : G →* Aut ℍ := C.toMonoidHom.comp G.subtype
  have hF : Function.Injective F := C.injective.comp Subtype.val_injective
  have hFc : Continuous F := hC.comp continuous_subtype_val
  have hbase : EqOn (LAut.toPlaneMap (F g)) (fun z => z + ((-b : ℝ) : ℂ)) ℍ := by
    apply (hconj (g : Aut A) _).1
    intro x hx
    have hq := hPQ.2.2.2.1 hx
    have hq' : Q x + (b : ℂ) * Complex.I ∈ depthHalfPlane := by
      change 0 < (Q x + (b : ℂ) * Complex.I).re
      change 0 < (Q x).re at hq
      simpa [Complex.mul_re] using hq
    have hgx := hPg (Q x) hq
    rw [hPQ.2.2.2.2.2 hx] at hgx
    change Complex.I * Q (LAut.toPlaneMap (g : Aut A) x) =
      Complex.I * Q x + ((-b : ℝ) : ℂ)
    rw [hgx, hPQ.2.2.2.2.1 hq', Complex.ofReal_neg]
    calc
      Complex.I * (Q x + (b : ℂ) * Complex.I) =
          Complex.I * Q x + (b : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by simp
  have hall (k : G) : ∃ a : ℝ, EqOn (LAut.toPlaneMap (F k)) (fun z => z + (a : ℂ)) ℍ := by
    apply (MAutomorphism.parabolic_centralizer (F g) (F k) (-b) (neg_ne_zero.mpr hb) hbase).1
    change F k * F g = F g * F k
    rw [← map_mul, ← map_mul, hcomm k g]
  have hI : Complex.I ∈ ℍ := by simp [ℍ, D12Complex.upperHalfPlane]
  let displacement (k : G) : ℝ := (LAut.toPlaneMap (F k) Complex.I).re
  have hd (k : G) : EqOn (LAut.toPlaneMap (F k)) (fun z => z + (displacement k : ℂ)) ℍ := by
    obtain ⟨a, ha⟩ := hall k
    have he : displacement k = a := by
      dsimp [displacement]
      rw [ha hI]
      simp
    simpa only [he] using ha
  have hdi : Function.Injective displacement := by
    intro g k he
    apply hF
    apply (Aut.ext_iff _ _).2
    intro z hz
    change LAut.toPlaneMap (F g) z = LAut.toPlaneMap (F k) z
    rw [hd g hz, hd k hz, he]
  have hdc : Continuous displacement := by
    let z : ℍ := ⟨Complex.I, hI⟩
    have hev : Continuous (fun f : ContinuousMap ℍ ℍ => f z) := continuous_eval_const z
    have hv : Continuous (fun k : G => (F k z : ℂ)) :=
      continuous_subtype_val.comp (hev.comp (Aut.continuous_toContinuousMap.comp hFc))
    exact (Complex.continuous_re.comp hv).congr fun k =>
      congrArg Complex.re (Aut.toPlaneMap_apply_of_mem (F k) hI).symm
  have hmul (k j : G) : displacement (k * j) = displacement k + displacement j := by
    change (LAut.toPlaneMap (F (k * j)) Complex.I).re = _
    rw [map_mul]
    have he : LAut.toPlaneMap (F k * F j) Complex.I =
        LAut.toPlaneMap (F k) (LAut.toPlaneMap (F j) Complex.I) :=
      Aut.mul_apply _ _ hI
    rw [he, hd k ((F j).mapsTo hI)]
    change (LAut.toPlaneMap (F j) Complex.I + (displacement k : ℂ)).re = _
    rw [hd j hI]
    simp [add_comm]
  let β : S →+ ℝ :=
    { toFun := fun t => -displacement (e (Multiplicative.ofAdd t))
      map_zero' := by
        change -displacement (e 1) = 0
        rw [map_one]
        have h := hmul 1 1
        rw [one_mul] at h
        linarith
      map_add' := fun t s => by
        change -displacement (e (Multiplicative.ofAdd t * Multiplicative.ofAdd s)) = _
        rw [map_mul, hmul]
        exact neg_add _ _ }
  have hβnd : ¬ DiscreteTopology (range β) := by
    intro h
    let := h
    have hr : range (fun k => -displacement k) = range β := by
      exact (e.surjective.comp Multiplicative.ofAdd.surjective).range_comp (fun k => -displacement k) |>.symm
    exact hnd (DiscreteTopology.of_continuous_injective
      (f := fun k => (⟨-displacement k, hr ▸ mem_range_self k⟩ : range β))
      (hdc.neg.subtype_mk _) (fun _ _ h => hdi (neg_injective (congrArg Subtype.val h))))
  refine ⟨P, Q, β, hPQ, neg_injective.comp (hdi.comp (e.injective.comp Multiplicative.ofAdd.injective)), hβnd, ?_⟩
  intro t z hz
  let k := e (Multiplicative.ofAdd t)
  have hc := (hconj (k : Aut A) (fun z => z + (displacement k : ℂ))).2 (hd k)
    (hPQ.2.2.1 hz)
  change Complex.I * Q (LAut.toPlaneMap (k : Aut A) (P z)) =
    Complex.I * Q (P z) + (displacement k : ℂ) at hc
  rw [hPQ.2.2.2.2.1 hz] at hc
  change Q (LAut.toPlaneMap (k : Aut A) (P z)) = z + ((-displacement k : ℝ) : ℂ) * Complex.I
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hc]
  calc
    Complex.I * z + (displacement k : ℂ) =
        Complex.I * z + (displacement k : ℂ) * (Complex.I * Complex.I) * (-1) := by simp
    _ = Complex.I * (z + ((-displacement k : ℝ) : ℂ) * Complex.I) := by push_cast; ring


/-- Two matching disks determine the inward sign and transfer the rotation
estimates for the second cylinder to the lift disk. -/
private theorem rotation_at_of_two_sections
    {U : FreeUltrafilter} {f : ℂ → ℂ} {p q : ℕ → ℕ} {a b X σ : ℝ}
    {chart : ℕ → ℂ → ℂ} {c c' : ℕ → ℂ} {φ ψ : ℕ → ℂ → ℂ}
    {Φ Φ' : (i : ℕ) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ}
    (hX : 0 < X)
    (hSection : IsSectionAnnulus U Φ chart f p q a b (Ioi 0) X 1)
    (hσ : σ = 1 ∨ σ = -1)
    (hc : ∀ᶠ i in freeFilter U, 0 ∉ closure (annulusInnerDisk (Φ i) X) ∧
      IsAnnulusRiemannCoordinate (annulusInnerDisk (Φ i) X) (c i) (φ i) (ψ i) ∧
      ∀ z ∈ annulusInnerDisk (Φ i) X, (f^[p i]) z = z → z = c i)
    (hnest : ∀ α γ, IsAnnulusInterval (Ioi 0) α γ →
      ∀ᶠ i in freeFilter U, CNesting.AnnulusNestingOn (Φ' i) id α γ σ)
    (ha : ∀ᶠ i in freeFilter U,
      annulusInnerDisk (Φ' i) X = annulusInnerDisk (Φ i) X ∧
      annulusInnerDisk (Φ' i) (X + 1) = annulusInnerDisk (Φ i) (X + 1))
    (hcenter' : ∀ᶠ i in freeFilter U,
      c' i ∈ annulusInnerDisk (Φ' i) X ∧ (f^[p i]) (c' i) = c' i)
    (hest : (∀ t : ℝ, 0 ≤ t → X + σ * t ∈ Ioi 0) →
      (∀ᶠ i in freeFilter U, D12Complex.BiholomorphicPair unitDisk
        (annulusInnerDisk (Φ' i) X) (ψ i) (φ i) ∧ φ i (c' i) = 0) →
      ∀ b₀ > (0 : ℝ),
        (∀ᶠ i in freeFilter U, ∀ y,
          ENNReal.ofReal b₀ ≤ depth (annulusInnerDisk (Φ' i) X) (φ i)
            (returnHeight (p i) (q i) a b) y →
          (f^[p i]) y ∈ annulusInnerDisk (Φ' i) X ∧ (f^[q i]) y ∈ annulusInnerDisk (Φ' i) X) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ i in freeFilter U, ∀ y,
          ENNReal.ofReal b₀ ≤ depth (annulusInnerDisk (Φ' i) X) (φ i)
            (returnHeight (p i) (q i) a b) y →
          returnHeight (p i) (q i) a b *
            ‖φ i ((f^[p i]) y) - CRotation.returnRotation (returnHeight (p i) (q i) a b) σ a * φ i y‖ ≤ ε ∧
          returnHeight (p i) (q i) a b *
            ‖φ i ((f^[q i]) y) - CRotation.returnRotation (returnHeight (p i) (q i) a b) σ (-b) * φ i y‖ ≤ ε) :
    ∀ b₀ > (0 : ℝ),
      DepthRotationAt (freeFilter U) (fun i => annulusInnerDisk (Φ i) X) φ
        (fun i => returnHeight (p i) (q i) a b) f 1 p (fun _ => a) b₀ ∧
      DepthRotationAt (freeFilter U) (fun i => annulusInnerDisk (Φ i) X) φ
        (fun i => returnHeight (p i) (q i) a b) f 1 q (fun _ => -b) b₀ := by
  let : (freeFilter U).NeBot := U.1.neBot
  let D := fun y i => annulusInnerDisk (Φ i) y
  let α := X / 2
  let γ := X + 2
  have hI : IsAnnulusInterval (Ioi (0 : ℝ)) α γ := by
    constructor
    · dsimp [α, γ]; linarith
    · intro x hx
      exact lt_of_lt_of_le (half_pos hX) hx.1
  have hx : X ∈ Ioo α γ := by
    dsimp [α, γ]
    exact ⟨by linarith, by linarith⟩
  have hy : X + 1 ∈ Icc α γ := by
    dsimp [α, γ]
    exact ⟨by linarith, by linarith⟩
  have hsign : σ = 1 := by
    rcases hσ with h | h
    · exact h
    exfalso
    obtain ⟨i, ⟨hi, hi'⟩, hAi, hci⟩ :=
      (((hSection.2 α γ hI hx).1.and (hnest α γ hI)).and (ha.and hc)).exists
    have hb := (hi.2.2.2 X ⟨hx.1.le, hx.2.le⟩ (X + 1) hy (by linarith)).1
    have hb' := (hi'.2.2.2 X ⟨hx.1.le, hx.2.le⟩ (X + 1) hy (by linarith)).1
    have hxy : closure (D (X + 1) i) ⊆ D X i :=
      hb.2 X ⟨le_rfl, by linarith⟩ (X + 1) ⟨by linarith, le_rfl⟩ (by linarith)
    have hyx : closure (D X i) ⊆ D (X + 1) i := by
      change closure (annulusInnerDisk (Φ i) X) ⊆ annulusInnerDisk (Φ i) (X + 1)
      rw [← hAi.1, ← hAi.2]
      exact hb'.2 (X + 1) ⟨by linarith, le_rfl⟩ X ⟨le_rfl, by linarith⟩
        (by rw [h]; linarith)
    have hclosed : IsClosed (D X i) :=
      closure_subset_iff_isClosed.mp
        (hyx.trans (subset_closure.trans hxy))
    rcases isClopen_iff.mp ⟨hclosed, hci.2.1.2.1.1.1⟩ with hempty | huniv
    · have hm : c i ∈ D X i := hci.2.1.1
      rw [hempty] at hm
      exact hm
    · have hm : (0 : ℂ) ∈ D X i := huniv ▸ mem_univ _
      exact hci.1 (subset_closure hm)
  have hray : ∀ t : ℝ, 0 ≤ t → X + σ * t ∈ Ioi 0 := by
    intro t ht
    simp only [hsign, one_mul, mem_Ioi]
    exact add_pos_of_pos_of_nonneg hX ht
  apply rotation_at_of_section_agreement (Φ := Φ') (c' := c')
    (ha.mono fun _ hi => hi.1) hcenter'
    (hc.mono fun _ hi => ⟨hi.2.1, hi.2.2⟩)
  intro hpair
  simpa only [hsign, Limits.freeFilter, YeChenExp.freeFilter] using hest hray hpair


open Asymptotics
open Specs.YeChenExp.MThreeData (ThreeMarkedOrbitData Admissible)

private theorem littleO_geometric_mean {u v : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, 0 < u n) (hv : ∀ᶠ n in atTop, 0 < v n)
    (h : u =o[atTop] v) :
    let g := fun n => Real.sqrt (u n * v n)
    (∀ᶠ n in atTop, 0 < g n) ∧ u =o[atTop] g ∧ g =o[atTop] v := by
  intro g
  have hdiv := (isLittleO_iff_tendsto' (hv.mono fun _ hn hz => (hn.ne' hz).elim)).mp h
  have hroot : Tendsto (fun n => Real.sqrt (u n / v n)) atTop (𝓝 0) := by
    simpa using hdiv.sqrt
  have hg : ∀ᶠ n in atTop, 0 < g n := (hu.and hv).mono fun _ hn =>
    Real.sqrt_pos.2 (mul_pos hn.1 hn.2)
  refine ⟨hg, (isLittleO_iff_tendsto' (hg.mono fun _ hn hz => (hn.ne' hz).elim)).mpr ?_,
    (isLittleO_iff_tendsto' (hv.mono fun _ hn hz => (hn.ne' hz).elim)).mpr ?_⟩
  · refine hroot.congr' ?_
    filter_upwards [hu, hv] with n hnu hnv
    dsimp [g]
    rw [Real.sqrt_mul hnu.le, Real.sqrt_div hnu.le]
    have hs := Real.sq_sqrt hnu.le
    have hsu := Real.sqrt_pos.2 hnu
    have hsv := Real.sqrt_pos.2 hnv
    field_simp
    nlinarith
  · refine hroot.congr' ?_
    filter_upwards [hu, hv] with n hnu hnv
    dsimp [g]
    rw [Real.sqrt_mul hnu.le, Real.sqrt_div hnu.le]
    have hs := Real.sq_sqrt hnv.le
    have hsv := Real.sqrt_pos.2 hnv
    field_simp
    nlinarith

private theorem three_marked_of_radial_returns {c : Specs.YeChenExp.Exp.Parameter}
    {a b : ℕ → ℝ} (hb0 : Tendsto b atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, 0 < a n) (hb : ∀ᶠ n in atTop, 0 < b n)
    (hab : a =o[atTop] b)
    (hreturns : ∀ᶠ n in atTop, ∀ τ : ℝ, a n < τ → τ < b n →
      ∃ (z : ℂ) (k : ℕ), 2 ≤ k ∧ (7 / 8 : ℝ) * τ ≤ ‖z‖ ∧ ‖z‖ ≤ (9 / 8 : ℝ) * τ ∧
        (∀ j : ℕ, 1 ≤ j → j < k → b n ≤ ‖((Specs.YeChenExp.Exp.f c)^[j]) z‖) ∧
        ‖((Specs.YeChenExp.Exp.f c)^[k]) z‖ ≤ a n) :
    ∃ s : ℕ → ThreeMarkedOrbitData, Admissible c atTop s := by
  classical
  let Q := fun n => Real.sqrt (a n * b n)
  let d := fun n => Real.sqrt (a n * Q n)
  obtain ⟨hQ, haQ, hQb⟩ := littleO_geometric_mean ha hb hab
  obtain ⟨hd, had, hdQ⟩ := littleO_geometric_mean ha hQ haQ
  let τ (n : ℕ) (i : Fin 3) := ![d n, 2 * d n, Q n] i
  have hsmall : ∀ᶠ n in atTop, ∀ i, a n < τ n i ∧ τ n i < b n := by
    filter_upwards [ha, hQ, hd, hb, had.def (by norm_num : 0 < (1/2 : ℝ)),
      hdQ.def (by norm_num : 0 < (1/4 : ℝ)), hQb.def (by norm_num : 0 < (1/2 : ℝ))]
      with n han hQn hdn hbn h1 h2 h3
    rw [Real.norm_of_nonneg han.le, Real.norm_of_nonneg hdn.le] at h1
    rw [Real.norm_of_nonneg hdn.le, Real.norm_of_nonneg hQn.le] at h2
    rw [Real.norm_of_nonneg hQn.le, Real.norm_of_nonneg hbn.le] at h3
    intro i
    fin_cases i <;> simp [τ] <;> constructor <;> linarith
  have hchoose : ∀ᶠ n in atTop, ∀ i : Fin 3, ∃ z k, 2 ≤ k ∧
      (7 / 8 : ℝ) * τ n i ≤ ‖z‖ ∧ ‖z‖ ≤ (9 / 8 : ℝ) * τ n i ∧
      (∀ j : ℕ, 1 ≤ j → j < k → b n ≤ ‖((Specs.YeChenExp.Exp.f c)^[j]) z‖) ∧
      ‖((Specs.YeChenExp.Exp.f c)^[k]) z‖ ≤ a n := by
    filter_upwards [hreturns, hsmall] with n h hn i
    exact h _ (hn i).1 (hn i).2
  obtain ⟨m, hm⟩ := eventually_atTop.mp hchoose
  have hsel (n : ℕ) (i : Fin 3) : ∃ z : ℂ, ∃ k : ℕ, m ≤ n →
      2 ≤ k ∧ (7 / 8 : ℝ) * τ n i ≤ ‖z‖ ∧ ‖z‖ ≤ (9 / 8 : ℝ) * τ n i ∧
      (∀ j : ℕ, 1 ≤ j → j < k → b n ≤ ‖((Specs.YeChenExp.Exp.f c)^[j]) z‖) ∧
      ‖((Specs.YeChenExp.Exp.f c)^[k]) z‖ ≤ a n := by
    by_cases h : m ≤ n
    · obtain ⟨z, k, hzk⟩ := hm n h i
      exact ⟨z, k, fun _ => hzk⟩
    · exact ⟨0, 0, fun hn => (h hn).elim⟩
  choose z k hz using hsel
  let s (n : ℕ) : ThreeMarkedOrbitData := ⟨a n, b n, z n, k n⟩
  have hbounds : ∀ᶠ n in atTop, ∀ i : Fin 3,
      (7 / 8 : ℝ) * τ n i ≤ ‖z n i‖ ∧ ‖z n i‖ ≤ (9 / 8 : ℝ) * τ n i :=
    (eventually_ge_atTop m).mono fun n hn i => ⟨(hz n i hn).2.1, (hz n i hn).2.2.1⟩
  have hsep : ∀ᶠ n in atTop, (5 / 8 : ℝ) * d n ≤ ‖z n 0 - z n 1‖ ∧
      ‖z n 0 - z n 1‖ ≤ (27 / 8 : ℝ) * d n := by
    filter_upwards [hbounds] with n h
    have h₀ := h 0
    have h₁ := h 1
    simp [τ] at h₀ h₁
    constructor
    · have ht := norm_sub_norm_le (z n 1) (z n 0)
      rw [norm_sub_rev] at ht
      linarith
    · linarith [norm_sub_le (z n 0) (z n 1)]
  refine ⟨s, hb0, ha.and hb, hab, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨9/8, by norm_num, hbounds.mono fun n hn => (hn 0).2⟩,
      ⟨8/7, by norm_num, hbounds.mono fun n hn => by
        change d n ≤ _; have h := (hn 0).1; change 7/8 * d n ≤ _ at h; linarith⟩⟩
  · exact ⟨⟨9/4, by norm_num, hbounds.mono fun n hn => by
        change ‖z n 1‖ ≤ 9/4 * d n; have h := (hn 1).2; change ‖z n 1‖ ≤ 9/8 * (2*d n) at h; linarith⟩,
      ⟨4/7, by norm_num, hbounds.mono fun n hn => by
        change d n ≤ _; have h := (hn 1).1; change 7/8 * (2*d n) ≤ _ at h; linarith⟩⟩
  · exact ⟨⟨27/8, by norm_num, hsep.mono fun _ hn => hn.2⟩,
      ⟨8/5, by norm_num, hsep.mono fun n hn => by change d n ≤ _; linarith [hn.1]⟩⟩
  · exact ⟨⟨9/8, by norm_num, hbounds.mono fun n hn => (hn 2).2⟩,
      ⟨8/7, by norm_num, hbounds.mono fun n hn => by
        change Q n ≤ _; have h := (hn 2).1; change 7/8 * Q n ≤ _ at h; linarith⟩⟩
  · exact (eventually_ge_atTop m).mono fun n hn i =>
      ⟨(hz n i hn).1, (hz n i hn).2.2.2⟩

open private sqrt_gap_small from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M136

private theorem closest_return_disk_avoidance {c : ℂ} {μ : ℂ → ℂ}
    (hregime : MRegime.MRegime c μ)
    (htriple : ¬ ∃ s : ℕ → ThreeMarkedOrbitData, Admissible ⟨c, hregime.1.1⟩ atTop s) :
    ∃ δ > (0 : ℝ), ∀ N j : ℕ, 1 ≤ j → j ≤ N → ∀ z : ℂ,
      δ * (Specs.YeChenExp.Exp.b c N).toReal ≤ max ‖z‖ ‖((Specs.YeChenExp.Exp.f c)^[j]) z‖ := by
  by_contra! h
  have hchoose (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
  choose N j hj hjN z hz using hchoose
  let M := fun n => (Specs.YeChenExp.Exp.b c (N n)).toReal
  let A := fun n => max ‖z n‖ ‖((Specs.YeChenExp.Exp.f c)^[j n]) (z n)‖
  have hM (n : ℕ) : 0 < M n :=
    ENNReal.toReal_pos (b_positive hregime.1.1 _).ne'
      (b_finite c ((hj n).trans (hjN n))).ne
  have hA (n : ℕ) : 0 < A n :=
    (norm_pos_iff.mpr (iterate_ne_zero hregime.1.1 (hj n) _)).trans_le (le_max_right _ _)
  have hao : A =o[atTop] M := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
    rw [Real.norm_of_nonneg (hA n).le, Real.norm_of_nonneg (hM n).le]
    exact (hz n).le.trans (mul_le_mul_of_nonneg_right hn.le (hM n).le)
  have hj' : ∀ᶠ n in atTop, 1 ≤ j n ∧ j n ≤ N n :=
    Eventually.of_forall fun n => ⟨hj n, hjN n⟩
  obtain ⟨_, hM0, _⟩ := small_return_limits hregime hj' hao
  let s := fun n => Real.sqrt (A n * M n)
  obtain ⟨hs, hAs, hsM⟩ := littleO_geometric_mean (Eventually.of_forall hA)
    (Eventually.of_forall hM) hao
  have hsdiv := (isLittleO_iff_tendsto' (Eventually.of_forall fun n hz => ((hM n).ne' hz).elim)).mp hsM
  have hinv : Tendsto (fun n => M n / s n) atTop atTop := by
    have hright : Tendsto (fun n => s n / M n) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsdiv, hs.mono fun n hn => div_pos hn (hM n)⟩
    simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hright
  have hlog : Tendsto (fun n => Real.log (M n / s n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv
  let L := fun n => Real.sqrt (Real.log (M n / s n))
  have hL : Tendsto L atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hmove := displace_small_return hregime hj' hao hs hAs hsM hL (sqrt_gap_small hlog)
    (1 / 8) (by norm_num)
  let a := fun n => max (A n) (s n * Real.exp (-L n))
  let b := fun n => s n / 2
  have ha : ∀ᶠ n in atTop, 0 < a n :=
    Eventually.of_forall fun n => (hA n).trans_le (le_max_left _ _)
  have hb : ∀ᶠ n in atTop, 0 < b n := hs.mono fun _ hn => half_pos hn
  have hs0 : Tendsto s atTop (𝓝 0) := hsM.tendsto_zero_of_tendsto hM0
  have hb0 : Tendsto b atTop (𝓝 0) := by simpa [b] using hs0.div_const 2
  have he : Tendsto (fun n => Real.exp (-L n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun x =>
      (hL.eventually_ge_atTop (-x)).mono fun _ hn => by simpa only [neg_neg] using neg_le_neg hn)
  have hab : a =o[atTop] b := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hs, hAs.def (half_pos hε), he.eventually_lt_const (half_pos hε)] with n hsn h₁ h₂
    rw [Real.norm_of_nonneg (hA n).le, Real.norm_of_nonneg hsn.le] at h₁
    rw [Real.norm_of_nonneg ((hA n).le.trans (le_max_left _ _)),
      Real.norm_of_nonneg (half_pos hsn).le]
    apply max_le
    · linarith
    · change s n * Real.exp (-L n) ≤ ε * (s n / 2)
      nlinarith [mul_le_mul_of_nonneg_left h₂.le hsn.le]
  apply htriple
  apply three_marked_of_radial_returns hb0 ha hb hab
  filter_upwards [hmove, hs] with n hn hsn τ hτ hτb
  have hpos := (hA n).trans (lt_of_le_of_lt (le_max_left _ _) hτ)
  obtain ⟨v, k, hk, _, hnorm, hprior, hend⟩ := hn τ
    ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hτ))
    (hτb.trans (half_lt_self hsn))
  obtain ⟨hlower, hupper⟩ := abs_lt.mp hnorm
  refine ⟨v, k, hk, ?_, ?_, ?_, hend.trans (le_max_right _ _)⟩
  · have hf := (le_div_iff₀ hpos).mp (show (7 / 8 : ℝ) ≤ ‖v‖ / τ by linarith)
    exact hf
  · exact (div_le_iff₀ hpos).mp (show ‖v‖ / τ ≤ (9 / 8 : ℝ) by linarith)
  · intro l hl hlk
    exact (show s n / 2 ≤ (1 - 1 / 8) * s n by linarith).trans (hprior l hl hlk)

private theorem radius_before_closest_return {c : ℂ} (hc : c ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ)
    (hmin : ENNReal.ofReal M ≤ Specs.YeChenExp.Exp.b c (p - 1))
    (hret : ‖Specs.YeChenExp.Exp.a c p‖ < M) :
    ∃ z : ℂ, ‖z‖ = τ ∧ ‖((Specs.YeChenExp.Exp.f c)^[p]) z‖ = ‖Specs.YeChenExp.Exp.a c p‖ := by
  let f := Specs.YeChenExp.Exp.f c
  let w := (f^[p - 1]) 0
  have hp' (x : ℂ) : (f^[p]) x = f ((f^[p - 1]) x) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    exact Function.iterate_succ_apply' _ _ _
  have hw : w ∈ YeChenExp.returnHalfPlane c M :=
    (mem_returnHalfPlane_iff hc hM).mpr (by change ‖f ((f^[p - 1]) 0)‖ < M; rwa [← hp'])
  obtain ⟨g, hg, _, _⟩ := exists_halfPlaneInverse hc hM hp hmin hw (rfl : (f^[p - 1]) 0 = w)
  let ray (t : ℝ) := w + (t : ℂ) * Complex.I
  have hre (t : ℝ) : (ray t).re = w.re := by simp [ray, Complex.mul_re]
  have hray (t : ℝ) : ray t ∈ YeChenExp.returnHalfPlane c M := by
    change (ray t).re < _
    rw [hre]
    exact hw
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) τ).image
    ((show Continuous f from continuous_const.mul Complex.continuous_exp).iterate (p - 1))).isBounded.exists_norm_le
  let t := max 0 (B - w.im + 1)
  have ht : 0 ≤ t := le_max_left _ _
  have hlarge : τ < ‖g (ray t)‖ := by
    by_contra! ht'
    have hball : g (ray t) ∈ Metric.closedBall (0 : ℂ) τ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using ht'
    have hbound := hB (ray t) ⟨g (ray t), hball, hg.2.2.2 (hray t)⟩
    have him : (ray t).im = w.im + t := by simp [ray, Complex.mul_im]
    have hn := (le_abs_self (ray t).im).trans (Complex.abs_im_le_norm (ray t))
    linarith [le_max_right 0 (B - w.im + 1)]
  have hcont : ContinuousOn (fun t => ‖g (ray t)‖) (Icc 0 t) :=
    ((show ContinuousOn g (YeChenExp.returnHalfPlane c M) from fun z hz =>
      (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt).comp
      (show Continuous ray by dsimp [ray]; fun_prop).continuousOn (fun t _ => hray t)).norm
  have hzero : g (ray 0) = 0 := by simpa [ray] using hg.2.1
  obtain ⟨t', _, ht'⟩ := intermediate_value_Icc ht hcont
    (show τ ∈ Icc ‖g (ray 0)‖ ‖g (ray t)‖ by exact ⟨by rw [hzero, norm_zero]; exact hτ.le, hlarge.le⟩)
  refine ⟨g (ray t'), ht', ?_⟩
  change ‖(f^[p]) (g (ray t'))‖ = ‖(f^[p]) 0‖
  rw [hp', hp', show (f^[p - 1]) (g (ray t')) = ray t' from hg.2.2.2 (hray t')]
  change ‖c * Complex.exp (ray t')‖ = ‖c * Complex.exp w‖
  simp only [norm_mul, Complex.norm_exp, hre]

private theorem closest_return_attained (c : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ p, 1 ≤ p ∧ p ≤ N ∧
      Specs.YeChenExp.Exp.b c N = ENNReal.ofReal ‖Specs.YeChenExp.Exp.a c p‖ := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf (Finset.Icc 1 N)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    (fun j => ENNReal.ofReal ‖Specs.YeChenExp.Exp.a c j‖)
  exact ⟨p, (Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2, heq⟩

private theorem closest_return_le_orbit (c : ℂ) {j N : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    (Specs.YeChenExp.Exp.b c N).toReal ≤ ‖Specs.YeChenExp.Exp.a c j‖ := by
  have h : Specs.YeChenExp.Exp.b c N ≤ ENNReal.ofReal ‖Specs.YeChenExp.Exp.a c j‖ :=
    Finset.inf_le (Finset.mem_Icc.mpr ⟨hj, hjN⟩)
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem adjacent_closest_returns {c : ℂ} (hc : c ≠ 0) (hrec : Specs.YeChenExp.Exp.Recurs c)
    (htriple : ¬ ∃ s : ℕ → ThreeMarkedOrbitData, Admissible ⟨c, hc⟩ atTop s)
    {δ : ℝ} (hδ : 0 < δ)
    (havoid : ∀ N j : ℕ, 1 ≤ j → j ≤ N → ∀ z : ℂ,
      δ * (Specs.YeChenExp.Exp.b c N).toReal ≤ max ‖z‖ ‖((Specs.YeChenExp.Exp.f c)^[j]) z‖) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      (Specs.YeChenExp.Exp.b c (n - 1)).toReal ≤ C * (Specs.YeChenExp.Exp.b c n).toReal := by
  by_contra! h
  have hchoose (n : ℕ) := h ((n : ℝ) + 2) (by positivity)
  choose p hp hratio using hchoose
  let B (j : ℕ) := (Specs.YeChenExp.Exp.b c j).toReal
  let M (n : ℕ) := B (p n - 1)
  let a (n : ℕ) := B (p n)
  have hB (j : ℕ) (hj : 0 < j) : 0 < B j :=
    ENNReal.toReal_pos (b_positive hc _).ne' (b_finite c hj).ne
  have hM (n : ℕ) : 0 < M n := hB _ (by have := hp n; omega)
  have ha (n : ℕ) : 0 < a n := hB _ (by have := hp n; omega)
  have hlt (n : ℕ) : a n < M n := by
    have hr := hratio n
    change ((n : ℝ) + 2) * a n < M n at hr
    nlinarith [Nat.cast_nonneg (α := ℝ) n, ha n]
  have hrecord (n : ℕ) : a n = ‖Specs.YeChenExp.Exp.a c (p n)‖ := by
    obtain ⟨j, hj, hjp, hja⟩ := closest_return_attained c (by have := hp n; omega : 1 ≤ p n)
    have hj' : j = p n := by
      by_contra! hn
      have hle : j ≤ p n - 1 := by omega
      have hB' := closest_return_le_orbit c hj hle
      have he : a n = ‖Specs.YeChenExp.Exp.a c j‖ := by
        change (Specs.YeChenExp.Exp.b c (p n)).toReal = _
        rw [hja, ENNReal.toReal_ofReal (norm_nonneg _)]
      exact (not_lt_of_ge (he ▸ hB')) (hlt n)
    change (Specs.YeChenExp.Exp.b c (p n)).toReal = _
    rw [hja, ENNReal.toReal_ofReal (norm_nonneg _), hj']
  have hao : a =o[atTop] M := by
    apply IsLittleO.of_bound
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, add_assoc, show (2 : ℝ) = 1 + 1 by norm_num] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [hlim.eventually_lt_const hε] with n hn
    rw [Real.norm_of_nonneg (ha n).le, Real.norm_of_nonneg (hM n).le]
    have hrel : a n ≤ 1 / ((n : ℝ) + 2) * M n := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      simpa [a, M, B, mul_comm] using (hratio n).le
    exact hrel.trans (mul_le_mul_of_nonneg_right hn.le (hM n).le)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hbound (n : ℕ) : M n ≤ ‖c‖ := by
      simpa [M, B, Specs.YeChenExp.Exp.a, Specs.YeChenExp.Exp.f] using
        (closest_return_le_orbit c (show 1 ≤ 1 by rfl) (by have := hp n; omega : 1 ≤ p n - 1))
    filter_upwards [hao.def (div_pos (half_pos hε) (norm_pos_iff.mpr hc))] with n hn
    rw [dist_zero_right, Real.norm_of_nonneg (ha n).le]
    rw [Real.norm_of_nonneg (ha n).le, Real.norm_of_nonneg (hM n).le] at hn
    calc
      _ ≤ _ := hn
      _ ≤ ε / 2 / ‖c‖ * ‖c‖ := mul_le_mul_of_nonneg_left (hbound n) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc)
      _ < ε := half_lt_self hε
  have hpTop : Tendsto p atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    by_cases hj : j = 0
    · simp [hj]
    have hjB := hB j (Nat.pos_of_ne_zero hj)
    filter_upwards [ha0.eventually_lt_const hjB] with n hn
    by_contra! hnj
    exact (not_lt_of_ge (ENNReal.toReal_mono (b_finite c (by have := hp n; omega)).ne
      (b_antitone c hnj.le))) hn
  have hM0 : Tendsto M atTop (𝓝 0) := by
    have hp' : Tendsto (fun n => p n - 1) atTop atTop :=
      (tendsto_atTop.mpr fun j => (hpTop.eventually_ge_atTop (j+1)).mono fun _ h => by omega)
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hrec.comp hp')
  let δ' := min δ 1
  let b := fun n => δ' * M n
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hb (n : ℕ) : 0 < b n := mul_pos hδ' (hM n)
  have hbM (n : ℕ) : b n ≤ M n := by
    simpa [b] using mul_le_mul_of_nonneg_right (min_le_right δ 1) (hM n).le
  have hab : a =o[atTop] b := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hao.def (mul_pos hε hδ')] with n hn
    rw [Real.norm_of_nonneg (ha n).le, Real.norm_of_nonneg (hM n).le] at hn
    rw [Real.norm_of_nonneg (ha n).le, Real.norm_of_nonneg (hb n).le]
    simpa [b, mul_assoc] using hn
  apply htriple
  refine three_marked_of_radial_returns (by simpa using hM0.const_mul δ')
    (Eventually.of_forall ha) (Eventually.of_forall hb) hab (Eventually.of_forall ?_)
  intro n τ hτ hτb
  have hfin := (b_finite c (show 0 < p n - 1 by have := hp n; omega)).ne
  obtain ⟨z, hz, hret⟩ := radius_before_closest_return hc (by have := hp n; omega)
    (hM n) ((ha n).trans hτ) (le_of_eq (ENNReal.ofReal_toReal hfin))
    (by rw [← hrecord]; exact hτ.trans (hτb.trans_le (hbM n)))
  refine ⟨z, p n, hp n, ?_, ?_, ?_, (hret.trans (hrecord n).symm).le⟩
  · rw [hz]; linarith [(ha n).trans hτ]
  · rw [hz]; linarith [(ha n).trans hτ]
  · intro j hj hjp
    have hδb : b n ≤ δ * M n := mul_le_mul_of_nonneg_right (min_le_left δ 1) (hM n).le
    have hh := hδb.trans (havoid (p n - 1) j hj (by omega) z)
    rw [hz] at hh
    exact (le_max_iff.mp hh).resolve_left (not_le_of_gt hτb)

private theorem doubling_of_disk_avoidance_and_adjacent {c : ℂ}
    {δ C : ℝ} (hδ : 0 < δ)
    (havoid : ∀ N j : ℕ, 1 ≤ j → j ≤ N → ∀ z : ℂ,
      δ * (Specs.YeChenExp.Exp.b c N).toReal ≤ max ‖z‖ ‖((Specs.YeChenExp.Exp.f c)^[j]) z‖)
    (hadj : ∀ n : ℕ, 2 ≤ n →
      (Specs.YeChenExp.Exp.b c (n - 1)).toReal ≤ C * (Specs.YeChenExp.Exp.b c n).toReal) :
    ∃ K > (0 : ℝ), ∀ N : ℕ, 0 < N →
      (Specs.YeChenExp.Exp.b c N).toReal ≤ K * (Specs.YeChenExp.Exp.b c (2 * N)).toReal := by
  let K := max 1 (max C (C / δ))
  refine ⟨K, zero_lt_one.trans_le (le_max_left _ _), fun N hN => ?_⟩
  obtain ⟨p, hp, hpN, hpa⟩ := closest_return_attained c (by omega : 1 ≤ 2 * N)
  have hpval : (Specs.YeChenExp.Exp.b c (2 * N)).toReal = ‖Specs.YeChenExp.Exp.a c p‖ := by
    rw [hpa, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hpb : Specs.YeChenExp.Exp.b c p = Specs.YeChenExp.Exp.b c (2 * N) := by
    apply le_antisymm _ (b_antitone c hpN)
    exact (Finset.inf_le (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)).trans_eq hpa.symm
  by_cases hpn : p ≤ N
  · rw [hpval]
    exact (closest_return_le_orbit c hp hpn).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  have hp2 : 2 ≤ p := by omega
  obtain ⟨l, hl, hlp, hlval⟩ := closest_return_attained c (by omega : 1 ≤ p - 1)
  have hprev : ‖Specs.YeChenExp.Exp.a c l‖ ≤ C * ‖Specs.YeChenExp.Exp.a c p‖ := by
    have h := hadj p hp2
    rwa [hlval, ENNReal.toReal_ofReal (norm_nonneg _), hpb, hpval] at h
  rw [hpval]
  by_cases hln : l ≤ N
  · exact ((closest_return_le_orbit c hl hln).trans hprev).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have h := havoid N (p - l) (by omega) (by omega) (Specs.YeChenExp.Exp.a c l)
  have hiterate : ((Specs.YeChenExp.Exp.f c)^[p - l]) (Specs.YeChenExp.Exp.a c l) =
      Specs.YeChenExp.Exp.a c p := by
    unfold Specs.YeChenExp.Exp.a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : l ≤ p)]
  have hnorm : ‖Specs.YeChenExp.Exp.a c p‖ ≤ ‖Specs.YeChenExp.Exp.a c l‖ := by
    rw [← hpval, ← hpb, ← ENNReal.toReal_ofReal (norm_nonneg (Specs.YeChenExp.Exp.a c l))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (Finset.inf_le (Finset.mem_Icc.mpr ⟨hl, by omega⟩))
  rw [hiterate, max_eq_left hnorm] at h
  exact ((le_div_iff₀ hδ).2 (by simpa [mul_comm] using h.trans hprev)).trans
    (calc
      _ = C / δ * ‖Specs.YeChenExp.Exp.a c p‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

open private locallyUniformly_comp locallyUniformly_of_holomorphicConvergesOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitialIso

private theorem positive_return_limit_of_difference :
    LTimeGroup.positiveReturnLimit_sub_type := by
  intro c U r A s t H K hr hA hst hs ht
  obtain ⟨i, rfl, _, _, hFi⟩ := hs
  obtain ⟨j, rfl, _, hjEff, hFj⟩ := ht
  let l := Limits.freeFilter U
  let : l.NeBot := U.1.neBot
  let F := Scales.rescaledIterate c r i
  let G := Scales.rescaledIterate c r j
  let k := fun n => j n - i n
  have hij : ∀ᶠ n in l, i n < j n := by
    have hle : ∀ᶠ n in l, ¬ (j n : ℤ) ≤ i n :=
      Ultrafilter.eventually_not.mpr (fun h =>
        (not_le_of_gt hst) (Germ.coe_le.mpr h))
    exact hle.mono fun _ h => by omega
  have hsign : signedOfNat U k = signedOfNat U j - signedOfNat U i := by
    apply Germ.coe_eq.mpr
    exact hij.mono fun n hn => Int.ofNat_sub hn.le
  rw [← hsign]
  refine ⟨k, rfl, hij.mono (fun _ h => Nat.sub_pos_of_lt h), ?_, ?_⟩
  · obtain ⟨δ, hδ, he⟩ := hjEff
    exact ⟨δ, hδ, he.mono fun n hn => hn.trans
      (YeChenExp.b_antitone c (Nat.sub_le (j n) (i n)))⟩
  have hH := Aut.biholomorphicPair hA H
  have hK := Aut.biholomorphicPair hA K
  have hDiff (n : ℕ) : Differentiable ℂ (F n) := by
    change Differentiable ℂ (fun z : ℂ => ((Specs.YeChenExp.Exp.f c)^[i n]) ((r n : ℂ) * z) / (r n : ℂ))
    have hf : Differentiable ℂ ((Specs.YeChenExp.Exp.f c)^[i n]) :=
      fun z => (hasDerivAt_iterate c (i n) z).differentiableAt
    exact (hf.comp (differentiable_id.const_mul (r n : ℂ))).div_const _
  have hF : HolomorphicConvergesOn l (fun _ => univ) A F (LAut.toPlaneMap H) := by
    refine ⟨hH.1, Eventually.of_forall (fun n => ⟨isOpen_univ, fun z _ => hDiff n z⟩), ?_⟩
    exact fun _ hL hLA => ⟨Eventually.of_forall (fun _ => subset_univ _),
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mp hFi _ hLA hL⟩
  have hInj := hH.2.2.2.2.1.injOn
  obtain ⟨_, g, J, _, _, hpair, hpairJ, hj, _⟩ := inverseOnCompacta l
    (fun _ => univ) A F (LAut.toPlaneMap H) hF hInj
  have hIm : LAut.toPlaneMap H '' A = A :=
    (show SurjOn (LAut.toPlaneMap H) A A from fun z hz =>
      ⟨LAut.toPlaneMap H⁻¹ z, hH.2.2.2.1 hz, hH.2.2.2.2.2 hz⟩).image_eq_of_mapsTo hH.2.2.1
  rw [hIm] at hpair hj
  have hInv : EqOn g (LAut.toPlaneMap H⁻¹) A := by
    intro z hz
    have he := hpair.2.2.2.2.1 (hH.2.2.2.1 hz)
    exact (congrArg g (hH.2.2.2.2.2 hz)).symm.trans he
  have hlJ : TendstoLocallyUniformlyOn J (LAut.toPlaneMap H⁻¹) l A :=
    (locallyUniformly_of_holomorphicConvergesOn hj).congr_right hInv
  have hKG := locallyUniformly_comp hA hA
    (fun z hz => (hK.1.2 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hH.2.1.2 z hz).continuousAt.continuousWithinAt)
    hH.2.2.2.1 hFj hlJ
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mpr
  intro B hBA hB
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mp hKG B hBA hB
  refine (hconv.congr_inseparable ?_).congr_right ?_
  · filter_upwards [(hj.2.2 hB hBA).1, hpairJ,
      YeChenExp.rescaledIterate_sub_comp c U r i j hr (hij.mono fun _ h => h.le)]
      with n hBJ hn hcomp z hz
    apply Inseparable.of_eq
    change G n (J n z) = Scales.rescaledIterate c r k n z
    exact (congrFun hcomp (J n z)).trans
      (congrArg (Scales.rescaledIterate c r k n) (hn.2.2.2.2.2 (hBJ hz)))
  · exact fun z hz => (Aut.mul_apply K H⁻¹ (hBA hz)).symm

private theorem positive_return_limit_of_effective_sum
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {A : Set ℂ}
    (hr : Scales.IsScale U r) (hA : IsOpen A)
    (hEff : ∀ i j : ℕ → ℕ, i ∈ Scales.effectiveTimes c U r →
      j ∈ Scales.effectiveTimes c U r → (fun n => i n + j n) ∈ Scales.effectiveTimes c U r)
    {s t : SignedTime U} {H K : Aut A}
    (hs : PositiveReturnLimit c U r A s H) (ht : PositiveReturnLimit c U r A t K) :
    PositiveReturnLimit c U r A (s + t) (H * K) := by
  obtain ⟨i, rfl, hi, hiEff, hiF⟩ := hs
  obtain ⟨j, rfl, hj, hjEff, hjF⟩ := ht
  let k := fun n => i n + j n
  have hsign : signedOfNat U k = signedOfNat U i + signedOfNat U j :=
    Germ.coe_eq.mpr (Eventually.of_forall fun n => Int.natCast_add (i n) (j n))
  refine ⟨k, hsign, hi.mono (fun n h => h.trans_le (Nat.le_add_right (i n) (j n))),
    hEff i j hiEff hjEff, ?_⟩
  have hH := Aut.biholomorphicPair hA H
  have hK := Aut.biholomorphicPair hA K
  have hcomp := locallyUniformly_comp hA hA
    (fun z hz => (hH.1.2 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hK.1.2 z hz).continuousAt.continuousWithinAt)
    hK.2.2.1 hiF hjF
  refine (hcomp.congr_inseparable ?_).congr_right (fun z hz => (Aut.mul_apply H K hz).symm)
  exact Eventually.of_forall fun n z _ =>
    Inseparable.of_eq ((congrFun (YeChenExp.rescaledIterate_add c r i j n (hr.1 n).ne') z).symm)


/-- Assemble the signed-time action from the positive sum and difference laws.
The kernel and surjectivity are the corresponding parts of the component data. -/
private theorem signed_return_action_of_effective_sum
    {c μ U r d v} (hData : LComponentData c μ U r d v)
    (hEff : ∀ i j : ℕ → ℕ, i ∈ Scales.effectiveTimes c U r →
      j ∈ Scales.effectiveTimes c U r → (fun n => i n + j n) ∈ Scales.effectiveTimes c U r) :
    let A := returnComponent c U r d v
    ∃ T : AddSubgroup (SignedTime U), (T : Set (SignedTime U)) = signedReturnTimes c U r A ∧
      ∃ e : Multiplicative T ≃* returnGroup c U r A,
        ∀ t : T, (e (Multiplicative.ofAdd t) : Aut A) = returnAutomorphism c U r A t := by
  classical
  intro A
  let R := returnGroup c U r A
  have hr := hData.2.1
  have hA : IsOpen A :=
    (YeChenExp.returnComponent_isDomain hData.2.2.2.2.1).2.1
  have hc : ∀ H J : R, H * J = J * H :=
    hData.2.2.2.2.2.2.2.2.2.2.2.1
  have hsurj : ∀ H : R, H ≠ 1 → ∃ t, PositiveReturnLimit c U r A t (H : Aut A) ∨
      PositiveReturnLimit c U r A t (H : Aut A)⁻¹ :=
    hData.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkernel : ∀ t, ¬ PositiveReturnLimit c U r A t 1 :=
    hData.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hzero : SignedReturnLimit c U r A 0 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hneg {t : SignedTime U} {H : Aut A}
      (ht : SignedReturnLimit c U r A t H) : SignedReturnLimit c U r A (-t) H⁻¹ := by
    rcases ht with ht | ⟨rfl, rfl⟩ | ht
    · exact Or.inr (Or.inr (by simpa using ht))
    · simpa using hzero
    · exact Or.inl ht
  have hpos_mem {t : SignedTime U} {H : Aut A}
      (ht : PositiveReturnLimit c U r A t H) : H ∈ R := Subgroup.subset_closure ⟨t, ht⟩
  have hmem {t : SignedTime U} {H : Aut A} (ht : SignedReturnLimit c U r A t H) :
      H ∈ R := by
    rcases ht with ht | ⟨_, rfl⟩ | ht
    · exact hpos_mem ht
    · exact R.one_mem
    · exact R.inv_mem_iff.mp (hpos_mem ht)
  have hcomm {s t : SignedTime U} {H K : Aut A}
      (hs : SignedReturnLimit c U r A s H) (ht : SignedReturnLimit c U r A t K) :
      H * K = K * H :=
    congrArg Subtype.val (hc ⟨H, hmem hs⟩ ⟨K, hmem ht⟩)
  have hsub {s t : SignedTime U} {H K : Aut A}
      (hs : PositiveReturnLimit c U r A s H) (ht : PositiveReturnLimit c U r A t K) :
      SignedReturnLimit c U r A (s - t) (H * K⁻¹) := by
    rcases lt_trichotomy t s with h | rfl | h
    · exact Or.inl (positive_return_limit_of_difference hr hA h ht hs)
    · have he := PositiveReturnLimit.unique hs ht
      simpa only [he, sub_self, mul_inv_cancel] using hzero
    · have hd' := positive_return_limit_of_difference hr hA h hs ht
      exact Or.inr (Or.inr (by simpa [neg_sub] using hd'))
  have hadd {s t : SignedTime U} {H K : Aut A}
      (hs : SignedReturnLimit c U r A s H) (ht : SignedReturnLimit c U r A t K) :
      SignedReturnLimit c U r A (s + t) (H * K) := by
    have hHK := hcomm hs ht
    rcases hs with hs | ⟨rfl, rfl⟩ | hs <;> rcases ht with ht | ⟨rfl, rfl⟩ | ht
    · exact Or.inl (positive_return_limit_of_effective_sum hr hA hEff hs ht)
    · rw [add_zero, mul_one]
      exact Or.inl hs
    · simpa only [sub_neg_eq_add, inv_inv] using hsub hs ht
    · rw [zero_add, one_mul]
      exact Or.inl ht
    · simpa using hzero
    · rw [zero_add, one_mul]
      exact Or.inr (Or.inr ht)
    · simpa only [sub_neg_eq_add, inv_inv, add_comm t s, ← hHK] using hsub ht hs
    · rw [add_zero, mul_one]
      exact Or.inr (Or.inr hs)
    · refine Or.inr (Or.inr ?_)
      simpa only [← neg_add, mul_inv_rev, add_comm t s] using
        positive_return_limit_of_effective_sum hr hA hEff ht hs
  let T : AddSubgroup (SignedTime U) :=
    { carrier := signedReturnTimes c U r A
      zero_mem' := (returnAutomorphism_spec.mp hzero).1
      add_mem' := fun hs ht => by
        obtain ⟨H, hH⟩ := mem_signedReturnTimes_iff.mp hs
        obtain ⟨K, hK⟩ := mem_signedReturnTimes_iff.mp ht
        exact (returnAutomorphism_spec.mp (hadd hH hK)).1
      neg_mem' := fun ht => by
        obtain ⟨H, hH⟩ := mem_signedReturnTimes_iff.mp ht
        exact (returnAutomorphism_spec.mp (hneg hH)).1 }
  have hact (t : T) : SignedReturnLimit c U r A t (returnAutomorphism c U r A t) :=
    returnAutomorphism_spec.mpr ⟨t.property, rfl⟩
  let action : Multiplicative T →* R :=
    { toFun := fun t => ⟨returnAutomorphism c U r A t.toAdd, hmem (hact t.toAdd)⟩
      map_one' := Subtype.ext (returnAutomorphism_zero c U r A)
      map_mul' := fun s t => Subtype.ext
        ((returnAutomorphism_spec.mp (hadd (hact s.toAdd) (hact t.toAdd))).2) }
  have hact_kernel (t : T) (ht : returnAutomorphism c U r A t = 1) :
      (t : SignedTime U) = 0 := by
    have h : SignedReturnLimit c U r A t 1 := ht ▸ hact t
    rcases h with h | ⟨h, _⟩ | h
    · exact (hkernel _ h).elim
    · exact h
    · exact (hkernel _ (by simpa only [inv_one] using h)).elim
  have ha_inj : Function.Injective action := by
    apply (injective_iff_map_eq_one action).2
    intro t ht
    have h := hact_kernel t.toAdd (congrArg Subtype.val ht)
    exact Multiplicative.toAdd.injective (Subtype.ext h)
  have ha_surj : Function.Surjective action := by
    intro H
    by_cases he : H = 1
    · exact ⟨1, by simp [he]⟩
    obtain ⟨t, hp | hp⟩ := hsurj H he
    · obtain ⟨ht, h⟩ := returnAutomorphism_spec.mp
        (Or.inl hp : SignedReturnLimit c U r A t H)
      exact ⟨Multiplicative.ofAdd ⟨t, ht⟩, Subtype.ext h⟩
    · have hh : SignedReturnLimit c U r A (-t) H := Or.inr (Or.inr (by simpa using hp))
      obtain ⟨ht, h⟩ := returnAutomorphism_spec.mp hh
      exact ⟨Multiplicative.ofAdd ⟨-t, ht⟩, Subtype.ext h⟩
  exact ⟨T, rfl, MulEquiv.ofBijective action ⟨ha_inj, ha_surj⟩, fun _ => rfl⟩


/-- The only estimate on the singular orbit needed for closure under addition
is the doubling comparison for positive times. -/
private theorem effective_sum_of_return_doubling
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    (hr : Scales.IsScale U r) (C : ℝ) (hC : 0 < C)
    (hD : ∀ n : ℕ, 0 < n →
      (Specs.YeChenExp.Exp.b c n).toReal ≤ C * (Specs.YeChenExp.Exp.b c (2 * n)).toReal)
    (i j : ℕ → ℕ) (hi : i ∈ Scales.effectiveTimes c U r)
    (hj : j ∈ Scales.effectiveTimes c U r) :
    (fun n => i n + j n) ∈ Scales.effectiveTimes c U r := by
  obtain ⟨a, ha, hi'⟩ := hi
  obtain ⟨b, hb, hj'⟩ := hj
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  refine ⟨δ / C, div_pos hδ hC, ?_⟩
  filter_upwards [hi', hj'] with n hni hnj
  let m := max (i n) (j n)
  have hmin : ENNReal.ofReal (δ * r n) ≤ Specs.YeChenExp.Exp.b c m := by
    rcases le_total (i n) (j n) with h | h
    · dsimp only [m]
      rw [max_eq_right h]
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_right a b) (hr.1 n).le)).trans hnj
    · dsimp only [m]
      rw [max_eq_left h]
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left a b) (hr.1 n).le)).trans hni
  by_cases hm : 0 < m
  · have hmin' := ENNReal.toReal_mono (YeChenExp.b_finite c hm).ne hmin
    rw [ENNReal.toReal_ofReal (mul_nonneg hδ.le (hr.1 n).le)] at hmin'
    have hdouble := hmin'.trans (hD m hm)
    have hscale : δ / C * r n ≤ (Specs.YeChenExp.Exp.b c (2 * m)).toReal := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]
      exact hdouble.trans_eq (mul_comm _ _)
    have hpos : 0 < 2 * m := Nat.mul_pos (by decide) hm
    have htime : i n + j n ≤ 2 * m := by
      simpa [two_mul] using Nat.add_le_add (le_max_left (i n) (j n)) (le_max_right (i n) (j n))
    exact ((ENNReal.ofReal_le_ofReal hscale).trans_eq
      (ENNReal.ofReal_toReal (YeChenExp.b_finite c hpos).ne)).trans
      (YeChenExp.b_antitone c htime)
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    have hi0 : i n = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ le_max_left (i n) (j n))
    have hj0 : j n = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ le_max_right (i n) (j n))
    change ENNReal.ofReal (δ / C * r n) ≤ Specs.YeChenExp.Exp.b c (i n + j n)
    rw [hi0, hj0, add_zero]
    exact (le_top.trans_eq (YeChenExp.b_zero c).symm)

/-- Closing the signed-time and fixed-section inputs gives the original
Proposition 22.1 statement, with the chart chosen from parabolicity. -/
private theorem fixed_disk_area_with_return_laws
    (lift : LFixedLift.fixed_disk_first_entry_lift_type)
    (same : LSameEntry.fixed_disk_same_entry_type)
    {param μ U r d mark Γ E R}
    (C : ℝ) (hC : 0 < C)
    (hdouble : ∀ n : ℕ, 0 < n →
      (Specs.YeChenExp.Exp.b param n).toReal ≤ C * (Specs.YeChenExp.Exp.b param (2 * n)).toReal)
    (hRot : ∀ {param μ U r d mark P Q},
      LComponentData param μ U r d mark →
      D12Complex.BiholomorphicPair depthHalfPlane (returnComponent param U r d mark) P Q →
      FixedSectionRotations U param r P) :
    LComponentData param μ U r d mark → PuzzleBoundary param Γ →
    (∀ g : returnGroup param U r (returnComponent param U r d mark), g ≠ 1 →
      L221.IsParabolic (g : LAut.Aut (returnComponent param U r d mark))) →
    E ⊆ disk 0 R → NullMeasurableSet E planeArea → LiftLebesgueSet μ E →
    ∀ w ∈ returnComponent param U r d mark, ∃ (V : Set ℂ) (η : ℝ),
      IsOpen V ∧ w ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ returnComponent param U r d mark ∧
      0 < η ∧ η < ‖w‖ ∧
      (∀ n, NullMeasurableSet {x | ∃ k, QualifyingVisit param E V (r n) w η x k} planeArea) ∧
      Tendsto (fun n => planeArea {x | ∃ k, QualifyingVisit param E V (r n) w η x k})
        (Limits.freeFilter U) (𝓝 0) := by
  intro hData hΓ hpara hR hE hLeb
  let A := returnComponent param U r d mark
  obtain ⟨G, hG, e, he⟩ := signed_return_action_of_effective_sum hData
    (fun i j => effective_sum_of_return_doubling hData.2.1 C hC hdouble i j)
  have hcomm := hData.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P, Q, β, hPQ, hβ, hβnd, hconj⟩ :=
    parabolic_signed_time_chart e hcomm hData.2.2.2.2.2.2.2.2.2.2.1 hpara
  have htrans (t : G) :
      EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) depthHalfPlane := by
    change EqOn (Q ∘ LAut.toPlaneMap
      (LReturns.returnAutomorphism param U r (LReturns.returnComponent param U r d mark) t) ∘ P)
      (fun z => z + (β t : ℂ) * Complex.I) depthHalfPlane
    simpa only [he t] using hconj t
  exact fixed_disk_vanishing_area_in_chart lift same hData hΓ hR hE hLeb hG hPQ hβ hβnd htrans
    (hRot hData hPQ)


open private annulusPhi_half_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private annulusTime_lt annulusSliceHeight_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem cylinder_coordinates_of_slice_point
    {H B α γ X X₀ s t R ε v : ℝ} {Φ : ℝ → AddCircle H → ℂ} {Ξ : ℂ → ℂ}
    {z : ℂ}
    (hX : X ∈ Icc α γ)
    (hEmb : Topology.IsEmbedding (annulusCylinderMap Φ α γ))
    (hCover : CAnnulus.AnnulusChartOn Φ id Ξ B α γ 1 X₀ s t R ε)
    (hH : 2 * (R + ε) < H) (hε : 0 < ε) (hR : 0 ≤ R)
    (hv : v ∈ Icc 0 R) (hz : z ∈ returnRectangle s t (-R) R)
    (hEq : Φ X (↑(B + v) : AddCircle H) = Ξ z) :
    |X - z.re| < ε ∧ |v - z.im| < ε := by
  obtain ⟨x, y, hx, hxr, hyi, he⟩ := hCover.1 z hz
  have hpair : ((⟨x, ⟨hx.1.le, hx.2.le⟩⟩, (↑(B + y) : AddCircle H)) :
      Icc α γ × AddCircle H) = (⟨X, hX⟩, ↑(B + v)) :=
    hEmb.injective (he.trans hEq.symm)
  have hxeq : x = X := congrArg (fun p : Icc α γ × AddCircle H => p.1.val) hpair
  have hycoe : (↑(B + y) : AddCircle H) = ↑(B + v) := congrArg Prod.snd hpair
  have lower := (abs_lt.mp hyi).1
  have upper := (abs_lt.mp hyi).2
  have him : z.im ∈ Icc (-R) R := hz.2
  have hy_mem : B + y ∈ Ico (B - (R + ε)) (B - (R + ε) + H) :=
    ⟨by linarith [him.1], by linarith [him.2]⟩
  have hv_mem : B + v ∈ Ico (B - (R + ε)) (B - (R + ε) + H) :=
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  let : Fact (0 < H) := ⟨by linarith⟩
  have hy_eq : y = v := add_left_cancel ((AddCircle.coe_eq_coe_iff_of_mem_Ico hy_mem hv_mem).mp hycoe)
  exact ⟨hxeq ▸ hxr, hy_eq ▸ hyi⟩

/-- A straight interpolation whose points in a closed rectangle avoid its
boundary has its endpoint in that rectangle. The half-open parameter
interval suffices, since an exterior endpoint forces an earlier exit. -/
private theorem segment_endpoint_in_rectangle
    {X a R : ℝ} {z : ℂ} (ha : 0 < a) (hR : 0 < R)
    (havoid : ∀ u ∈ Ico (0 : ℝ) 1,
      let w := (X : ℂ) + (u : ℂ) * (z - X)
      w ∈ returnRectangle (X - a) (X + a) (-R) R →
      |w.re - X| < a ∧ |w.im| < R) :
    z ∈ returnRectangle (X - a) (X + a) (-R) R := by
  by_contra hz
  let d := max (|z.re - X| / a) (|z.im| / R)
  have hd : 1 < d := by
    apply lt_of_not_ge
    intro hd'
    have h₁ := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hd')
    have h₂ := (div_le_iff₀ hR).mp ((le_max_right _ _).trans hd')
    rw [one_mul] at h₁ h₂
    exact hz ⟨⟨by linarith [(abs_le.mp h₁).1], by linarith [(abs_le.mp h₁).2]⟩,
      abs_le.mp h₂⟩
  have hd0 : 0 < d := zero_lt_one.trans hd
  let u : ℝ := d⁻¹
  have hu : u ∈ Ico (0 : ℝ) 1 :=
    ⟨(inv_pos.mpr hd0).le, inv_lt_one_of_one_lt₀ hd⟩
  let w := (X : ℂ) + (u : ℂ) * (z - X)
  have hwre : |w.re - X| = u * |z.re - X| := by
    dsimp [w]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, zero_mul, sub_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
  have hwim : |w.im| = u * |z.im| := by
    dsimp [w]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, zero_mul, sub_zero, add_zero, zero_add, abs_mul, abs_of_nonneg hu.1]
  have hra : |z.re - X| ≤ d * a :=
    (div_le_iff₀ ha).mp (le_max_left _ _)
  have hia : |z.im| ≤ d * R :=
    (div_le_iff₀ hR).mp (le_max_right _ _)
  have hud : u * d = 1 := inv_mul_cancel₀ hd0.ne'
  have hwr : |w.re - X| ≤ a := by
    rw [hwre]
    calc
      u * |z.re - X| ≤ u * (d * a) := mul_le_mul_of_nonneg_left hra hu.1
      _ = a := by rw [← mul_assoc, hud, one_mul]
  have hwi : |w.im| ≤ R := by
    rw [hwim]
    calc
      u * |z.im| ≤ u * (d * R) := mul_le_mul_of_nonneg_left hia hu.1
      _ = R := by rw [← mul_assoc, hud, one_mul]
  have hw : w ∈ returnRectangle (X - a) (X + a) (-R) R :=
    ⟨⟨by linarith [(abs_le.mp hwr).1], by linarith [(abs_le.mp hwr).2]⟩, abs_le.mp hwi⟩
  obtain ⟨hstrict, histrict⟩ := havoid u hu hw
  change |w.re - X| < a at hstrict
  change |w.im| < R at histrict
  rw [hwre] at hstrict
  rw [hwim] at histrict
  have hra' : |z.re - X| < d * a := by
    rw [show u = 1 / d by simp [u], div_mul_eq_mul_div, one_mul] at hstrict
    simpa only [mul_comm d a] using (div_lt_iff₀ hd0).mp hstrict
  have hia' : |z.im| < d * R := by
    rw [show u = 1 / d by simp [u], div_mul_eq_mul_div, one_mul] at histrict
    simpa only [mul_comm d R] using (div_lt_iff₀ hd0).mp histrict
  exact (lt_irrefl d) (max_lt ((div_lt_iff₀ ha).mpr hra') ((div_lt_iff₀ hR).mpr hia'))

private theorem annulus_transition_in_rectangle
    {f chart : ℂ → ℂ} {V W : Set ℂ} {p q j : ℕ}
    {a b α γ X X₀ A R ε : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j < returnSliceCount p q) (hX : X ∈ Icc α γ)
    (hε : 0 < ε) (hA : ε < A) (hR : max a b + ε < R)
    (hH : 2 * (R + ε) < returnHeight p q a b)
    (hEmb : Topology.IsEmbedding
      (annulusCylinderMap (annulusPhi f chart V W p q a b) α γ))
    (hCover : CAnnulus.AnnulusChartOn (annulusPhi f chart V W p q a b) id
      (annulusIterateChart f chart p q j) (annulusBaseHeight p q a b j)
      α γ 1 X₀ (X - A) (X + A) R ε) :
    annulusTransition f chart V W p q j (X : ℂ) ∈
      returnRectangle (X - A) (X + A) (-R) R := by
  let L := annulusSliceHeight p q a b j
  have hl : 0 < L := by
    exact annulusSliceHeight_pos ha hb _
  have hL : L ≤ max a b := by
    change (if CAnnulusDef.annulusTime p q j < q then a else b) ≤ max a b
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply segment_endpoint_in_rectangle (hε.trans hA)
    (by linarith [hl, hL])
  intro u hu
  dsimp only
  let v := u * L
  have hv : v ∈ Ico 0 L := by
    exact ⟨mul_nonneg hu.1 hl.le, by
      simpa [v] using (mul_lt_mul_of_pos_right hu.2 hl)⟩
  let Z := annulusSliceCoordinate f chart V W p q a b j X v
  have hZ : Z = (X : ℂ) + (u : ℂ) * (annulusTransition f chart V W p q j (X : ℂ) - X) := by
    change (X : ℂ) + ((v / L : ℝ) : ℂ) * _ = _
    rw [show v / L = u from mul_div_cancel_right₀ _ hl.ne']
  rw [← hZ]
  intro hz
  have hvR : v ∈ Icc 0 R := ⟨hv.1, by linarith [hv.2]⟩
  have hEq := annulusPhi_half_open (χ := chart) (U := V) (V := W) (f := f) (x := X)
    hp hq ha hb hj hv
  obtain ⟨hRe, hIm⟩ :=
    cylinder_coordinates_of_slice_point hX hEmb hCover hH hε (hvR.1.trans hvR.2) hvR hz hEq
  have hre : |Z.re - X| < A := by simpa only [abs_sub_comm] using hRe.trans hA
  have him : |Z.im| < R := by
    apply abs_lt.mpr
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hIm
    exact ⟨by linarith [hv.1, hl], by linarith [hv.2]⟩
  exact ⟨hre, him⟩


open private annulusPhi_at_base from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation

/-- Once the transition endpoint is in the holomorphic chart, continuity
identifies its image with the next seam mark. No global continuity of the
total chart representative is required. -/
private theorem annulus_transition_at_seam
    {f chart : ℂ → ℂ} {V W : Set ℂ} {p q j : ℕ}
    {a b α γ X : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j < returnSliceCount p q) (hX : X ∈ Icc α γ)
    (hf : Continuous f)
    (hχ : ContinuousAt chart (annulusTransition f chart V W p q j (X : ℂ)))
    (hΦ : Continuous (annulusCylinderMap (annulusPhi f chart V W p q a b) α γ)) :
    annulusIterateChart f chart p q j (annulusTransition f chart V W p q j (X : ℂ)) =
      annulusIterateChart f chart p q ((j : ℤ) + 1) (X : ℂ) := by
  let H := returnHeight p q a b
  let B := annulusBaseHeight p q a b j
  let L := annulusSliceHeight p q a b j
  let Z := annulusSliceCoordinate f chart V W p q a b j X
  let T := annulusTransition f chart V W p q j (X : ℂ)
  let Φ := annulusPhi f chart V W p q a b
  let F := annulusIterateChart f chart p q j
  have hL : 0 < L := annulusSliceHeight_pos ha hb _
  have hZT : Z L = T := by
    change (X : ℂ) + ((L / L : ℝ) : ℂ) * (T - X) = T
    rw [div_self hL.ne']
    simp
  let P : ℝ → ℂ := fun v => Φ X (↑(B + v) : AddCircle H)
  have hP : Continuous P := by
    let Lft : ℝ → Icc α γ × AddCircle H := fun v => (⟨X, hX⟩, ↑(B + v))
    have hlft : Continuous Lft := continuous_const.prodMk
      ((AddCircle.continuous_mk' H).comp (continuous_const.add continuous_id))
    exact hΦ.comp hlft
  have hZ : Continuous Z := by
    change Continuous (fun v : ℝ => (X : ℂ) + ((v / L : ℝ) : ℂ) * (T - X))
    fun_prop
  have hF : ContinuousAt F (Z L) := by
    rw [hZT]
    exact (hf.iterate _).continuousAt.comp hχ
  have hleft : (𝓝[Ico 0 L] L).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hL.ne]
    exact ⟨hL.le, le_rfl⟩
  have hmem : ∀ᶠ v in 𝓝[Ico 0 L] L, v ∈ Ico 0 L := self_mem_nhdsWithin
  have heq : P =ᶠ[𝓝[Ico 0 L] L] F ∘ Z :=
    hmem.mono fun _ hv => annulusPhi_half_open hp hq ha hb hj hv
  have hlim : P L = F (Z L) := tendsto_nhds_unique hP.continuousAt.continuousWithinAt
    ((hF.comp hZ.continuousAt).continuousWithinAt.tendsto.congr' heq.symm)
  have hB : B + L = annulusBaseHeight p q a b ((j : ℤ) + 1) := by
    have h := YeChenExp.annulusBaseHeight_succ p q a b j
    dsimp only [B, L]
    linarith
  have hseam := annulusPhi_at_base (f := f) (χ := chart) (U := V) (V := W)
    (x := X) hp hq ha hb (Nat.succ_le_of_lt hj)
  rw [hZT] at hlim
  have hs : P L = annulusIterateChart f chart p q ((j : ℤ) + 1) (X : ℂ) := by
    change Φ X (↑(B + L) : AddCircle H) = _
    rw [hB, ← Nat.cast_succ]
    exact hseam
  exact hlim.symm.trans hs


open private annulusPhi_eq_of_sliceMaps from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFluxTotal

/-- The covered section agrees with the section determined by local
transitions in any larger rectangle of injectivity containing the two
sets of transition endpoints. -/
private theorem annulus_section_eq_of_local_transitions
    {f chart : ℂ → ℂ} {V W K : Set ℂ} {p q : ℕ}
    {a b α γ X X₀ A R ε : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hX : X ∈ Icc α γ) (hf : Continuous f)
    (hε : 0 < ε) (hA : ε < A) (hR : max a b + ε < R)
    (hH : 2 * (R + ε) < returnHeight p q a b)
    (hsub : returnRectangle (X - A) (X + A) (-R) R ⊆ interior K)
    (hc : ContinuousOn chart K)
    (hinj : ∀ u ≤ returnTime p q, InjOn ((f^[u]) ∘ chart) K)
    (hEmb : Topology.IsEmbedding
      (annulusCylinderMap (annulusPhi f chart V W p q a b) α γ))
    (hCover : ∀ j : ℤ, CAnnulus.AnnulusChartOn (annulusPhi f chart V W p q a b) id
      (annulusIterateChart f chart p q j) (annulusBaseHeight p q a b j)
      α γ 1 X₀ (X - A) (X + A) R ε)
    (hLocal : ∀ j : ℕ, j < returnSliceCount p q →
      let T := annulusTransition f chart K K p q j (X : ℂ)
      T ∈ K ∧
      annulusIterateChart f chart p q j T = annulusIterateChart f chart p q ((j : ℤ) + 1) (X : ℂ)) :
    annulusPhi f chart V W p q a b X = annulusPhi f chart K K p q a b X := by
  apply annulusPhi_eq_of_sliceMaps
  intro j hj v hv
  have ht := hsub (annulus_transition_in_rectangle hp hq ha hb hj hX hε hA hR hH hEmb (hCover j))
  have hseam := annulus_transition_at_seam hp hq ha hb hj hX hf
    ((hc _ (interior_subset ht)).continuousAt (mem_interior_iff_mem_nhds.mp ht))
    hEmb.continuous
  obtain ⟨ht', hseam'⟩ := hLocal j hj
  have htime : annulusTime p q j ≤ returnTime p q :=
    (annulusTime_lt (Nat.add_pos_left hp q) (j : ℤ)).le
  have htransition : annulusTransition f chart V W p q j (X : ℂ) =
      annulusTransition f chart K K p q j (X : ℂ) :=
    hinj _ htime (interior_subset ht) ht' (hseam.trans hseam'.symm)
  change annulusIterateChart f chart p q j
      ((X : ℂ) + ((v / annulusSliceHeight p q a b j : ℝ) : ℂ) *
        (annulusTransition f chart V W p q j (X : ℂ) - X)) = _
  rw [htransition]
  rfl


open private eventual_rect_transitions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

/-- The covered annulus agrees at every fixed positive section with the
annulus using the exhausting rectangles of local univalence as branch
domains. Each fixed section has its own eventual bound. -/
private theorem fixed_section_eq_of_exhausting_rectangles
    {U : FreeUltrafilter} {f : ℂ → ℂ} {p q : ℕ → ℕ} {a b X : ℝ}
    {chart : ℕ → ℂ → ℂ} {V W K : ℕ → Set ℂ}
    (hData : ReturnData U.1 f (Ioi 0) chart p q a b) (hX : 0 < X)
    (hK : ∀ L : Set ℂ, IsCompact L → L ⊆ returnStrip (Ioi 0) →
      ∀ᶠ n in freeFilter U, L ⊆ interior (K n))
    (hKC : ∀ᶠ n in freeFilter U, ContinuousOn (chart n) (K n) ∧
      ∀ u ≤ returnTime (p n) (q n), InjOn ((f^[u]) ∘ chart n) (K n)) :
    let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
    let Φ' := fun n => annulusPhi f (chart n) (K n) (K n) (p n) (q n) a b
    IsSectionAnnulus U Φ chart f p q a b (Ioi 0) X 1 →
    ∀ Y > (0 : ℝ), ∀ᶠ n in freeFilter U, Φ n Y = Φ' n Y := by
  intro Φ Φ' hAnn Y hY
  have hdata := hData
  obtain ⟨hf, _, hI, hne, hord, ha, hb, hpos, hchart, hp, hq, _⟩ := hData
  let A := Y / 4
  let ε := A / 2
  let R := max a b + ε + 1
  let α := min X Y / 2
  let γ := max X Y + Y
  have hα : 0 < α := half_pos (lt_min hX hY)
  have hXα : α < X := by dsimp [α]; linarith [min_le_left X Y]
  have hαγ : X < γ := by dsimp [γ]; linarith [le_max_left X Y]
  have hαY : α < Y - A := by dsimp [α, A]; linarith [min_le_right X Y]
  have hγY : Y + A < γ := by dsimp [γ, A]; linarith [le_max_right X Y]
  have hA : 0 < A := by dsimp [A]; positivity
  have hε : 0 < ε := half_pos hA
  have hεA : ε < A := by dsimp [ε]; linarith
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left a b]
  have hJ : IsAnnulusInterval (Ioi 0) α γ :=
    ⟨le_of_lt (hXα.trans hαγ), fun _ hz => hα.trans_le hz.1⟩
  have hYJ : Y ∈ Icc α γ := ⟨by linarith, by linarith⟩
  have hex := hK (returnRectangle (Y - A) (Y + A) (-R) R) (rectangle_compact ..)
    (fun z hz => hα.trans (hαY.trans_le hz.1.1))
  obtain ⟨hnest, hcover⟩ := hAnn.2 α γ hJ ⟨hXα, hαγ⟩
  have hH := returnHeight_tendsto U.1 p q a b ha hb
    (returnSliceCount_tendsto U.1 f (Ioi 0) chart p q a b hI hne hord ha hb hpos hchart hp hq)
  have hT := eventual_rect_transitions hdata hJ hK
    (hKC.mono fun _ h => h.2) 1 zero_lt_one
  filter_upwards [hpos, hnest, hcover (Y - A) (Y + A) hαY (by linarith) hγY R hR ε hε,
    hKC, hex, hH.eventually (eventually_gt_atTop (2 * (R + ε))), hT] with
    n hn he hcov hkc hsub hHn ht
  exact annulus_section_eq_of_local_transitions hn.1 hn.2 ha hb hYJ hf.continuous hε hεA
    (by dsimp [R]; linarith) hHn hsub hkc.1 hkc.2 he.1 hcov
    (fun j _ => ⟨interior_subset (ht Y hYJ j).2.1, (ht Y hYJ j).2.2.1⟩)


open private projectedReturnData projected_annulus_agrees from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation

/-- Evaluate the depth result on a projected chart. Its branch choices are
then pinned down by the seams, and the covered annulus gives the same disks. -/
private theorem fixed_section_rotations_from_depth
    (hDepth : CDepth.annulusDepthRotations_type)
    (U : FreeUltrafilter) (param : ℂ) (r : ℕ → ℝ) (P : ℂ → ℂ) :
    FixedSectionRotations U param r P := by
  intro p q a b X V W c φ ψ f chart Φ D H hX hData hSection hc
  obtain ⟨K, ρ, hρ, hK, hKC, hProj⟩ := projectedReturnData hData
  let chart' := fun n => chart n ∘ ρ n
  obtain ⟨V', W', σ, c', hσ, hnest, hcenter, hest⟩ := hDepth hProj hX
  let Φ' := fun n => annulusPhi f (chart' n) (V' n) (W' n) (p n) (q n) a b
  have hK' : ∀ᶠ n in freeFilter U, ContinuousOn (chart n) (K n) ∧
      ∀ u ≤ returnTime (p n) (q n), InjOn ((f^[u]) ∘ chart n) (K n) := by
    filter_upwards [hKC] with n hn
    refine ⟨hn.1.continuousOn.congr (fun z hz => ?_), hn.2⟩
    change chart n z = chart n (ρ n z)
    rw [(hρ n).2.2.1 hz]
    rfl
  have hCanonical := fixed_section_eq_of_exhausting_rectangles hData hX hK hK' hSection
  have hProjected (Y : ℝ) (hY : 0 < Y) :
      ∀ᶠ n in freeFilter U,
        Φ' n Y = annulusPhi f (chart n) (K n) (K n) (p n) (q n) a b Y := by
    have hI : IsAnnulusInterval (Ioi 0) Y Y := ⟨le_rfl, by simpa using hY⟩
    have hT := eventual_rect_transitions hData hI hK (hKC.mono (fun _ h => h.2)) 1 zero_lt_one
    filter_upwards [hData.2.2.2.2.2.2.2.1, hKC, hnest Y Y hI, hT] with n hpq hn hn' ht
    exact projected_annulus_agrees hpq.1 hpq.2 hData.2.2.2.2.2.1 hData.2.2.2.2.2.2.1
      (hρ n).1 (hρ n).2.1 (hρ n).2.2.1 (hρ n).2.2.2 hn.2 hData.1.continuous
      hn.1 hn'.1.continuous
      (fun y hy j => ⟨(ht y hy j).1, (ht y hy j).2.1, (ht y hy j).2.2.1⟩)
      Y ⟨le_rfl, le_rfl⟩
  have hDisk (Y : ℝ) (hY : 0 < Y) :
      ∀ᶠ n in freeFilter U, annulusInnerDisk (Φ' n) Y = annulusInnerDisk (Φ n) Y := by
    filter_upwards [hProjected Y hY, hCanonical Y hY] with n hp hc
    exact congrArg (fun F => annulusInnerDisk (fun _ => F) Y) (hp.trans hc.symm)
  exact rotation_at_of_two_sections hX hSection hσ
    (hc.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) hnest
    ((hDisk X hX).and (hDisk (X + 1) (by linarith)))
    ((hcenter X hX (by simp)).mono fun _ h => ⟨h.1, h.2.1⟩)
    (fun hray hpair => ((hest hray).2.2.2 ψ φ hpair).2.2)


/-- Proposition 22.1 conditional on the first-entry lift and entry preservation.
If the sources with orbits accumulating at zero are null, all visits to the
shrinking neighborhoods already have vanishing area. Otherwise those sources
supply the positive-area set used in the closest-return comparison. -/
theorem fixed_disk_vanishing_area_conditional
    (lift : LFixedLift.fixed_disk_first_entry_lift_type)
    (same : LSameEntry.fixed_disk_same_entry_type) :
    Specs.YeChenExp.L221.fixed_disk_vanishing_area_type := by
  intro param μ U r d mark Γ E R hData hΓ A hpara hR hE hLeb w hw
  by_cases hzero : planeArea (⋂ m, hitsSmallDisk param E m) = 0
  · have hopen : IsOpen A := (returnComponent_isDomain hData.2.2.2.2.1).2.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen w hw
    let V := Metric.ball w (ε / 2)
    have hV : IsOpen V := Metric.isOpen_ball
    have hcl : closure V ⊆ Metric.closedBall w (ε / 2) := Metric.closure_ball_subset_closedBall
    have hwnorm : 0 < ‖w‖ :=
      norm_pos_iff.mpr (fun h => hData.2.2.2.2.2.2.2.2.1 (h ▸ hw))
    refine ⟨V, ‖w‖ / 2, hV, Metric.mem_ball_self (half_pos hε),
      (isCompact_closedBall w (ε / 2)).of_isClosed_subset isClosed_closure hcl,
      fun z hz => hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hcl hz)).trans_lt (half_lt_self hε))),
      half_pos hwnorm, half_lt_self hwnorm, fun n => qualifyingVisits_nullMeasurable hE hV, ?_⟩
    exact qualifyingVisits_tendsto_zero_of_null_hits hData.2.1 hE hR Metric.isBounded_ball hzero
  · have htriple := no_three_marked_of_positive_hits hData.1 hE hLeb (pos_iff_ne_zero.mpr hzero)
    obtain ⟨δ, hδ, havoid⟩ := closest_return_disk_avoidance hData.1 htriple
    obtain ⟨C, _, hadj⟩ := adjacent_closest_returns hData.1.1.1 hData.1.2 htriple hδ havoid
    obtain ⟨K, hK, hdouble⟩ := doubling_of_disk_avoidance_and_adjacent hδ havoid hadj
    exact fixed_disk_area_with_return_laws lift same K hK hdouble
      (fun {param _ U r _ _ P _} _ _ =>
        fixed_section_rotations_from_depth YeChenExp.annulusDepthRotations U param r P)
      hData hΓ hpara hR hE hLeb w hw

end YeChenExp

theorem _root_.«YeChenExp».«fixed_disk_vanishing_area» : _root_.«Specs».«YeChenExp».«L221».«fixed_disk_vanishing_area_type» :=
  @_root_.«YeChenExp».«fixed_disk_vanishing_area_conditional» (@_root_.«YeChenExp».«fixed_disk_first_entry_lift») (@_root_.«YeChenExp».«fixed_disk_same_entry»)
