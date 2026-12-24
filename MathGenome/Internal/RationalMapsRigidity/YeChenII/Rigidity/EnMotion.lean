import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.EnMotion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClInfconj
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClVelocityweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamAttract

open Set Filter Metric D12Complex
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec (S)
open CyclesSpec (Cycle)
open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinPhase BasinCoordinates BasinRecords ConstantBasinDataDisk
  basinMultiplier)
open ClVelocitySpec (DiskMotion)
open EnMotionSpec

open private basin_phase_neighborhood sphere_disk_basis from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private fatou_iterate_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClReturnauto


-- The quotient counts last-to-first transitions, and the remainder is the current phase.
private theorem phase_iterate {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) (j : Fin B.cycleCount)
    (i : Fin (B.period j)) {x : S}
    (hx : x ∈ (C.phaseChart ⟨j, i⟩).disk b.val (C.phaseRadius j)) (n : ℕ) :
    let p := B.period j
    let k : BasinPhase B := ⟨j, ⟨(i.val + n) % p, Nat.mod_lt _ (B.period_pos j)⟩⟩
    let multiplier := basinMultiplier B ⟨b.val, C.subset_ball b.property⟩ j
    let y := RatdefsSpec.ratIterate (C.rat b) n x
    y ∈ (C.phaseChart k).disk b.val (C.phaseRadius j) ∧
    ((C.phaseChart k).chart (b.val, y)).2 =
      multiplier ^ ((i.val + n) / p) * ((C.phaseChart ⟨j, i⟩).chart (b.val, x)).2 := by
  let p := B.period j
  have hp : 0 < p := B.period_pos j
  let k (n : ℕ) : BasinPhase B := ⟨j, ⟨(i.val + n) % p, Nat.mod_lt _ hp⟩⟩
  let multiplier := basinMultiplier B ⟨b.val, C.subset_ball b.property⟩ j
  let y (n : ℕ) := RatdefsSpec.ratIterate (C.rat b) n x
  change y n ∈ (C.phaseChart (k n)).disk b.val (C.phaseRadius j) ∧
    ((C.phaseChart (k n)).chart (b.val, y n)).2 =
      multiplier ^ ((i.val + n) / p) * ((C.phaseChart ⟨j, i⟩).chart (b.val, x)).2
  induction n with
  | zero =>
    have hk : k 0 = ⟨j, i⟩ := by
      apply congrArg (fun v : Fin p => (⟨j, v⟩ : BasinPhase B))
      apply Fin.ext
      simpa only [Nat.add_zero] using Nat.mod_eq_of_lt (show i.val < p from i.isLt)
    rw [hk]
    refine ⟨hx, ?_⟩
    change ((C.phaseChart ⟨j, i⟩).chart (b.val, x)).2 = _
    simp only [Nat.add_zero, Nat.div_eq_of_lt (show i.val < p from i.isLt), pow_zero, one_mul]
  | succ n ih =>
    have hi : (k n).2.val < p := Nat.mod_lt _ hp
    have hk : ClRecorddefsSpec.nextBasinPhase B (k n) = k (n + 1) := by
      apply congrArg (fun v : Fin p => (⟨j, v⟩ : BasinPhase B))
      apply Fin.ext
      change (((i.val + n) % p) + 1) % p = (i.val + (n + 1)) % p
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hy : y (n + 1) = (C.rat b).val (y n) := by
      exact Function.iterate_succ_apply' (C.rat b).val n x
    have ht := (C.transition b (k n) (y n)
      (image_mono ball_subset_closedBall ih.1)).self_of_nhds
    change (b.val, y n) ∈ (C.phaseChart (k n)).chart.source ∧
      (b.val, (C.rat b).val (y n)) ∈
        (C.phaseChart (ClRecorddefsSpec.nextBasinPhase B (k n))).chart.source ∧
      ((C.phaseChart (ClRecorddefsSpec.nextBasinPhase B (k n))).chart
        (b.val, (C.rat b).val (y n))).2 =
          (if (k n).2.val + 1 = p then multiplier else 1) *
            ((C.phaseChart (k n)).chart (b.val, y n)).2 at ht
    rw [hk, ← hy] at ht
    have hstep :
        ((C.phaseChart (k (n + 1))).chart (b.val, y (n + 1))).2 =
          (if (k n).2.val + 1 = p then multiplier else 1) *
            ((C.phaseChart (k n)).chart (b.val, y n)).2 := ht.2.2
    refine ⟨(BasinPhaseChart.mem_disk_iff (C.phaseChart (k (n + 1)))
      (C.contains_closedBall b (k (n + 1)))).mpr ⟨ht.2.1, ?_⟩, ?_⟩
    · rw [mem_ball, dist_zero_right, hstep, norm_mul]
      have hcoord := ((BasinPhaseChart.mem_disk_iff (C.phaseChart (k n))
        (C.contains_closedBall b (k n))).mp ih.1).2
      rw [mem_ball, dist_zero_right] at hcoord
      apply lt_of_le_of_lt _ hcoord
      apply mul_le_of_le_one_left (norm_nonneg _)
      split_ifs
      · exact (C.multiplier_bounds b j).2.le
      · simp
    · have hdiv : (i.val + (n + 1)) / p =
          (i.val + n) / p + (if (k n).2.val + 1 = p then 1 else 0) := by
        rw [← Nat.add_assoc, Nat.add_div hp]
        have hone : 1 / p + (if p ≤ (i.val + n) % p + 1 % p then 1 else 0) =
            (if (k n).2.val + 1 = p then 1 else 0) := by
          change 1 / p + (if p ≤ (k n).2.val + 1 % p then 1 else 0) = _
          by_cases hp₁ : p = 1
          · have hz : (k n).2.val = 0 := by omega
            simp [hp₁, hz]
          · rw [Nat.div_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega : 1 < p),
              Nat.zero_add]
            have he : (p ≤ (k n).2.val + 1) ↔ (k n).2.val + 1 = p := by omega
            simp only [he]
        omega
      rw [hdiv, hstep, ih.2, pow_add]
      split_ifs <;> simp [mul_comm, mul_left_comm]


private theorem phase_disk_subset_fatou {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) (j : BasinPhase B) :
    (C.phaseChart j).disk b.val (C.phaseRadius j.1) ⊆ DynSpec.fatouSet (C.rat b) := by
  rcases j with ⟨j, i⟩
  intro x hx
  let p := B.period j
  let multiplier := basinMultiplier B ⟨b.val, C.subset_ball b.property⟩ j
  let L := (C.phaseChart ⟨j, i⟩).chart
  let a := B.cyclePoint j i b.val
  let u := (L (b.val, x)).2
  let z (n : ℕ) := multiplier ^ n * u
  -- Along the subsequence of return times the same chart applies at every iterate.
  have hstep (n : ℕ) :
      RatdefsSpec.ratIterate (C.rat b) (p * n) x ∈ (C.phaseChart ⟨j, i⟩).disk b.val (C.phaseRadius j) ∧
      (L (b.val, RatdefsSpec.ratIterate (C.rat b) (p * n) x)).2 = z n := by
    have h := phase_iterate C b j i hx (p * n)
    dsimp only at h
    simpa only [p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt,
      Nat.add_mul_div_left _ _ (B.period_pos j), Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      using h
  have haL := C.centered b ⟨j, i⟩
  change (b.val, a) ∈ L.source ∧ (L (b.val, a)).2 = 0 at haL
  have haPair : L (b.val, a) = (b.val, (0 : ℂ)) :=
    Prod.ext ((C.phaseChart ⟨j, i⟩).parameter_fixed _ haL.1) haL.2
  have htarget : (b.val, (0 : ℂ)) ∈ L.target := haPair ▸ L.map_source haL.1
  have hcenter : (L.symm (b.val, (0 : ℂ))).2 = a := by
    rw [← haPair, L.left_inv haL.1]
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [z, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (C.multiplier_bounds b j).2).mul_const u
  have hinv : ContinuousAt (fun u : ℂ => (L.symm (b.val, u)).2) 0 :=
    (continuous_snd.continuousAt.comp
      (L.symm.continuousOn.continuousAt (L.open_target.mem_nhds htarget))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have htend : Tendsto (fun n => RatdefsSpec.ratIterate (C.rat b) (p * n) x) atTop (𝓝 a) := by
    rw [← hcenter]
    apply (hinv.tendsto.comp hz).congr'
    filter_upwards with n
    have hy := ((BasinPhaseChart.mem_disk_iff (C.phaseChart ⟨j, i⟩)
      (C.contains_closedBall b ⟨j, i⟩)).mp (hstep n).1).1
    have hpair : L (b.val, RatdefsSpec.ratIterate (C.rat b) (p * n) x) = (b.val, z n) :=
      Prod.ext ((C.phaseChart ⟨j, i⟩).parameter_fixed _ hy) (hstep n).2
    simp only [Function.comp_apply, ← hpair, L.left_inv hy]
  let t : ball B.center B.radius := ⟨b.val, C.subset_ball b.property⟩
  have ha : a ∈ (B.cycle t j).val := by
    rw [B.cycle_points]
    exact ⟨i, rfl⟩
  have hbasin := attracting_basin (B.cycle t j) (B.cycle_attracting t j)
  have haF : a ∈ DynSpec.fatouSet (C.rat b) := hbasin.2.2.1 (hbasin.1 ha)
  obtain ⟨n, hn⟩ := (htend.eventually ((fatouSet_open _).mem_nhds haF)).exists
  change x ∈ RatdefsSpec.ratIterate (C.rat b) (p * n) ⁻¹' DynSpec.fatouSet (C.rat b) at hn
  have hpre : RatdefsSpec.ratIterate (C.rat b) (p * n) ⁻¹' DynSpec.fatouSet (C.rat b) =
      DynSpec.fatouSet (C.rat b) := fatou_iterate_preimage (C.rat b) _
  rwa [hpre] at hn

private theorem fatou_exhausted_by_phase_disks {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) :
    DynSpec.fatouSet (C.rat b) = ⋃ n : ℕ, RatdefsSpec.ratIterate (C.rat b) n ⁻¹' C.trappingSet b := by
  let t : ball B.center B.radius := ⟨b.val, C.subset_ball b.property⟩
  have hopen : IsOpen (C.trappingSet b) :=
    isOpen_iUnion (fun j => BasinPhaseChart.isOpen_disk _ (C.contains_closedBall b j))
  apply Subset.antisymm
  · intro x hx
    obtain ⟨K, hK, hxK⟩ := parameterBall_fatou_tends_to_attracting B t x hx
    obtain ⟨j, rfl⟩ := B.cycle_exhaustive t K hK
    let i₀ : Fin (B.period j) := ⟨0, B.period_pos j⟩
    have ha₀ : B.cyclePoint j i₀ b.val ∈ (B.cycle t j).val := by
      rw [B.cycle_points]
      exact ⟨i₀, rfl⟩
    obtain ⟨U, a, _, hxU, ha, hconv⟩ := basin_phase_neighborhood
      (B.cycle t j) hK hxK ha₀ (B.cycle_exact_period t j i₀)
    rw [B.cycle_points] at ha
    obtain ⟨i, rfl⟩ := ha
    have hcenter := C.centered b ⟨j, i⟩
    have hmem : B.cyclePoint j i b.val ∈ C.trappingSet b :=
      mem_iUnion.mpr ⟨⟨j, i⟩, (BasinPhaseChart.mem_disk_iff _
        (C.contains_closedBall b ⟨j, i⟩)).mpr ⟨hcenter.1, by
          rw [hcenter.2]
          exact mem_ball_self (C.phaseRadius_pos j)⟩⟩
    obtain ⟨ε, hε, hsub⟩ := sphere_disk_basis _ (hopen.mem_nhds hmem)
    obtain ⟨n, hn⟩ := (hconv 0 ε hε).exists
    exact mem_iUnion.mpr ⟨B.period j * n + 0, hsub _ (hn x hxU)⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show RatdefsSpec.ratIterate (C.rat b) n x ∈ C.trappingSet b from hn)
    have h : x ∈ RatdefsSpec.ratIterate (C.rat b) n ⁻¹' DynSpec.fatouSet (C.rat b) :=
      phase_disk_subset_fatou C b j hj
    have hpre : RatdefsSpec.ratIterate (C.rat b) n ⁻¹' DynSpec.fatouSet (C.rat b) =
        DynSpec.fatouSet (C.rat b) := fatou_iterate_preimage (C.rat b) n
    rwa [hpre] at h

theorem constantBasinDataMotion : constantBasinDataMotion_type := by
  intro d B R base D C f X₀ b F c
  have hexh : DynSpec.fatouSet f = ⋃ n : ℕ, RatdefsSpec.ratIterate f n ⁻¹' X₀ :=
    fatou_exhausted_by_phase_disks C base
  obtain ⟨r, hrD, h, hh, hprops, hcont, heq, hcritical, _, hhol⟩ :=
    basinInfinitesimalConjugacy D hexh
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hh.1
  have hρr : ρ < r := half_lt_self hh.1
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball hρr.le
  have hhρ : DiskMotion ρ h :=
    ⟨hρ, hh.2.1.mono (prod_mono hsub Subset.rfl),
      fun t ht => hh.2.2.1 t (hsub ht), hh.2.2.2.1,
      fun p => ⟨isOpen_ball, fun t ht => (hh.2.2.2.2 p).2 t (hsub ht)⟩⟩
  refine ⟨hexh, ρ, hρr.trans_le hrD, h, hhρ, ?_, hcont, heq, hcritical, hhol,
    ClVelocityweak.motionVelocity_dbar hhρ⟩
  intro t ht
  obtain ⟨hH, hc, hp, hlabels⟩ := hprops t (hsub ht)
  refine ⟨hH, hc, hp, hlabels, ?_⟩
  have hi (n : ℕ) (p : S) : h t (RatdefsSpec.ratIterate f n p) = RatdefsSpec.ratIterate (F t) n (h t p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change h t (f.val^[n + 1] p) = (F t).val^[n + 1] (h t p)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hc _).trans (congrArg (F t).val ih)
  intro i m n p he
  rw [← hi n p, he, hi m (c i 0), hlabels i]

end YeChenII
