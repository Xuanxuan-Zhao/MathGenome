import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PairSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits.PairSupport

open NoiseDataSpec PairSupportSpec

noncomputable section

private theorem eq_dirac_of_ae_eq {ν : Measure Circle} [IsProbabilityMeasure ν]
    {z : Circle} (h : ∀ᵐ x ∂ν, x = z) : ν = Measure.dirac z := by
  have he : ν.restrict {z} = ν := Measure.restrict_eq_self_of_ae_mem h
  have hm : ν {z} = 1 := by
    have := congrArg (fun m : Measure Circle => m univ) he
    simpa using this
  rw [← he, Measure.restrict_singleton, hm, one_smul]

private theorem support_mul_mem {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → Circle} (hf : Continuous f) {F : Set Circle} (hF : IsClosed F)
    (h : ∀ᵐ z ∂μ.prod ν, f z ∈ F) {x : X} {y : Y}
    (hx : x ∈ μ.support) (hy : y ∈ ν.support) : f (x,y) ∈ F := by
  by_contra hn
  have ho : IsOpen (f ⁻¹' Fᶜ) := hF.isOpen_compl.preimage hf
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hn)
  have hp : 0 < (μ.prod ν) (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp hx U hU).ne'
      ((Measure.mem_support_iff_forall y).mp hy V hV).ne'
  have hz : μ.prod ν (f ⁻¹' Fᶜ) = 0 := ae_iff.mp h
  exact hp.ne' (measure_mono_null hUV hz)

private def mulLaw (J K : ProbabilityMeasure Circle) : ProbabilityMeasure Circle :=
  ProbabilityMeasure.map
    (⟨(J : Measure Circle).prod (K : Measure Circle), inferInstance⟩ :
      ProbabilityMeasure (Circle × Circle)) (fun z => z.1 * z.2)

private theorem mul_mem_support {J K : ProbabilityMeasure Circle} {a b : Circle}
    (ha : a ∈ (J : Measure Circle).support) (hb : b ∈ (K : Measure Circle).support) :
    a * b ∈ (mulLaw J K : Measure Circle).support := by
  let F := (mulLaw J K : Measure Circle).support
  have h : ∀ᵐ z ∂(mulLaw J K : Measure Circle), z ∈ F := Measure.support_mem_ae
  change (∀ᵐ z ∂((J : Measure Circle).prod (K : Measure Circle)).map
    (fun w => w.1 * w.2), z ∈ F) at h
  exact support_mul_mem (by fun_prop) Measure.isClosed_support
    ((ae_map_iff (by fun_prop : Measurable (fun w : Circle × Circle => w.1 * w.2)).aemeasurable
      Measure.isClosed_support.measurableSet).mp h) ha hb

private def mulPower (J : ProbabilityMeasure Circle) : ℕ → ProbabilityMeasure Circle
  | 0 => ⟨Measure.dirac 1, inferInstance⟩
  | n + 1 => mulLaw J (mulPower J n)

private theorem mulPower_jumpLaw (B : JumpMeasure) (J : ProbabilityMeasure Circle)
    (h : IsJumpLaw B J) (n : ℕ) : IsJumpLaw (n • B) (mulPower J n) := by
  induction n with
  | zero =>
    intro b
    simp [mulPower, NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, NoiseDataSpec.jumpExponent]
  | succ n ih =>
    simpa only [succ_nsmul', mulPower, mulLaw] using jumpLawConvolution B (n • B) J _ h ih

private theorem progression_mem_mulPower {J : ProbabilityMeasure Circle} {a b : Circle}
    (ha : a ∈ (J : Measure Circle).support) (hb : b ∈ (J : Measure Circle).support) :
    ∀ n j : ℕ, j ≤ n → a ^ (n - j) * b ^ j ∈ (mulPower J n : Measure Circle).support := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simp only [pow_zero, mul_one]
    exact (Measure.mem_support_iff_forall 1).mpr fun U hU => by
      change 0 < Measure.dirac (1 : Circle) U
      rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
      exact zero_lt_one
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      simpa [mulPower, pow_succ, mul_comm] using mul_mem_support ha (ih 0 (Nat.zero_le _))
    | succ j =>
      simpa [mulPower, pow_succ, mul_left_comm, mul_comm, mul_assoc] using
        mul_mem_support hb (ih j (by omega))

private theorem mulPower_dirac {J : ProbabilityMeasure Circle} {a : Circle}
    (h : (J : Measure Circle) = Measure.dirac a) :
    ∀ n, (mulPower J n : Measure Circle) = Measure.dirac (a ^ n) := by
  intro n
  induction n with
  | zero => simp [mulPower]
  | succ n ih =>
    change ((J : Measure Circle).prod (mulPower J n : Measure Circle)).map
      (fun z => z.1 * z.2) = _
    rw [h, ih, Measure.dirac_prod_dirac, Measure.map_dirac (a, a ^ n)]
    simp [pow_succ, mul_comm]

theorem jumpConstant : jumpConstantStatement := by
  intro F k γ κ _ μ Q B J hF hk hno hQ hJ hρ
  let c : ℝ≥0 := (k : ℝ≥0)⁻¹
  obtain ⟨R, hR, _⟩ := jumpLawExistsUnique (c • B)
  have hscale : k • (c • B) = B := by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, mul_inv_cancel₀, one_smul]
    exact_mod_cast (show k ≠ 0 by omega)
  have hpow := mulPower_jumpLaw (c • B) R hR k
  rw [hscale] at hpow
  have hJpow : J = mulPower R k := (jumpLawExistsUnique B).unique hJ hpow
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let f : Circle × MarkedPartition → Circle := fun z => γ * z.1 * Circle.exp (Q z.2)
  have hqm : AEMeasurable Q ν := hQ.1.aestronglyMeasurable.aemeasurable
  let q := hqm.mk Q
  have hq : Measurable q := hqm.measurable_mk
  let g : Circle × MarkedPartition → Circle := fun z => γ * z.1 * Circle.exp (q z.2)
  have hgm : Measurable g := by fun_prop
  have he : f =ᵐ[(J : Measure Circle).prod ν] g :=
    (Measure.quasiMeasurePreserving_snd.ae_eq_comp hqm.ae_eq_mk).mono
      (fun z hz => by simp [f, g] at hz ⊢; rw [hz])
  change (∀ᵐ z ∂((J : Measure Circle).prod ν).map f, z ∈ F) at hρ
  rw [Measure.map_congr he] at hρ
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ z ∂(J : Measure Circle), g (z,t) ∈ F :=
    (Measure.ae_ae_comm (p := fun z t => g (z,t) ∈ F) (hgm hF.measurableSet)).mp <|
      (Measure.ae_prod_iff_ae_ae (hgm hF.measurableSet)).mp <|
        (ae_map_iff hgm.aemeasurable hF.measurableSet).mp hρ
  have : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (markedPartitionLaw 1 κ : Measure MarkedPartition))
  obtain ⟨t, ht⟩ := hsections.exists
  let d := γ * Circle.exp (q t)
  have hsupport : ∀ z ∈ (J : Measure Circle).support, d * z ∈ F := by
    have hc : Continuous (fun z : Circle => d * z) := by fun_prop
    apply Measure.support_subset_of_isClosed (hF.preimage hc)
    filter_upwards [ht] with z hz
    change d * z ∈ F
    simpa only [g, d, mul_right_comm] using hz
  obtain ⟨a, ha⟩ := Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero (μ := (R : Measure Circle)))
  have hs : ∀ b ∈ (R : Measure Circle).support, b = a := by
    intro b hb
    by_contra hba
    let u := a⁻¹ * b
    have hu : u ≠ 1 := by simpa [u, inv_mul_eq_one, eq_comm] using hba
    obtain ⟨j, hj, hjF⟩ := hno (d * a ^ k) u hu
    apply hjF
    have hp := progression_mem_mulPower ha hb k j hj
    rw [← hJpow] at hp
    convert hsupport _ hp using 1
    have hcancel : a ^ k * (a⁻¹) ^ j = a ^ (k - j) := by
      conv_lhs => rw [show k = (k-j) + j by omega, pow_add]
      rw [inv_pow, mul_assoc, mul_inv_cancel, mul_one]
    simp only [u, mul_pow, mul_assoc]
    rw [← mul_assoc (a ^ k), hcancel]
  have hRae : ∀ᵐ b ∂(R : Measure Circle), b ∈ (R : Measure Circle).support := Measure.support_mem_ae
  have hRa : (R : Measure Circle) = Measure.dirac a := eq_dirac_of_ae_eq (hRae.mono hs)
  exact ⟨a ^ k, hJpow ▸ mulPower_dirac hRa k⟩

open ShiftLimits.ListsSpec (LengthSequence)
open NoiseSpec (PartSize poissonDirichletOne)
open MarkKernelSpec (angleAtSize MarkedSelection)
open ShiftLimits.StickIntensitySpec (simplexIntensity)

open private support_cutoff measurable_length from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
open private selectedAnglesKernel from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel
open private intensity_eq_density density measurable_density weight_ne_top
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionRemainder

private theorem measurable_centredAngleSum (μ : Measure MarkedPart) (δ : ℝ)
    (hδ : 0 < δ) : Measurable (centredAngleSum μ 1 δ) := by
  let term (p : MarkedPartition) (i : ℕ) :=
    if δ < (1 : ℝ) * p.1 i then (p.2 i : ℝ) else 0
  have hf (p : MarkedPartition) : (Function.support (term p)).Finite :=
    support_cutoff 1 δ hδ p (term p) (fun i hi => ite_eq_right hi.not_gt)
  have hm (i : ℕ) : Measurable (fun p => term p i) :=
    Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.mul ((measurable_length i).comp measurable_fst)))
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_const
  have heq (p : MarkedPartition) : (∑ᶠ i, term p i) = ∑' i, term p i :=
    (tsum_eq_finsum (hf p)).symm
  change Measurable (fun p => (∑ᶠ i, term p i) - _)
  simp_rw [heq]
  exact (Measurable.tsum hm).sub_const _

private theorem compensated_subsequence (μ : Measure MarkedPart)
    (κ : Kernel PartSize Angle) [IsMarkovKernel κ] (Q : MarkedPartition → ℝ)
    (hQ : IsCompensatedPartitionSum μ 1 κ Q) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᵐ p ∂(markedPartitionLaw 1 κ : Measure MarkedPartition),
        Tendsto (fun n => centredAngleSum μ 1 (δ n) p) atTop (𝓝 (Q p)) := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : Tendsto d atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inf.mpr ⟨ht, tendsto_principal.mpr (Eventually.of_forall hd)⟩
  have hm : TendstoInMeasure (markedPartitionLaw 1 κ : Measure MarkedPartition)
      (fun n => centredAngleSum μ 1 (d n)) atTop Q :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (hQ.2.comp hw)
  obtain ⟨r, hr, hae⟩ := hm.exists_seq_tendsto_ae
  exact ⟨d ∘ r, fun n => hd (r n), ht.comp hr.tendsto_atTop, hae⟩

private theorem truncation_split {m : ℕ} (μ : Measure MarkedPart) {δ : ℝ} (hδ : 0 < δ)
    (p q : MarkedPartition) (e : Fin m ↪ ℕ) (r : ℕ ↪ ℕ)
    (hrange : range r = (range e)ᶜ) (hsize : ∀ j, q.1 j = p.1 (r j))
    (hmark : ∀ j, q.2 j = p.2 (r j)) (hselected : ∀ i, δ < p.1 (e i)) :
    centredAngleSum μ 1 δ p = (∑ i, (p.2 (e i) : ℝ)) + centredAngleSum μ 1 δ q := by
  let f (j : ℕ) := if δ < (1 : ℝ) * p.1 j then (p.2 j : ℝ) else 0
  have hf : (Function.support f).Finite :=
    support_cutoff 1 δ hδ p f (fun i hi => ite_eq_right hi.not_gt)
  have hsplit : (∑ᶠ i, f i) = (∑ᶠ i ∈ range e, f i) + (∑ᶠ i ∈ range r, f i) := by
    rw [hrange, ← finsum_mem_union' disjoint_compl_right
      (hf.inter_of_right _) (hf.inter_of_right _), union_compl_self, finsum_mem_univ]
  rw [finsum_mem_range e.injective, finsum_mem_range r.injective, finsum_eq_sum_of_fintype (fun i : Fin m => f (e i))] at hsplit
  have hchosen : ∀ i, f (e i) = (p.2 (e i) : ℝ) := fun i => by simp [f, hselected i]
  have hrest : ∀ j, f (r j) = if δ < (1 : ℝ) * q.1 j then (q.2 j : ℝ) else 0 :=
    fun j => by rw [hsize, hmark]
  simp_rw [hchosen, hrest] at hsplit
  change (∑ᶠ i, f i) - _ = _
  rw [hsplit]
  simp only [centredAngleSum, NoiseDataSpec.centredAngleSum, NoiseDataSpec.truncatedAngleSum]
  ring

/-- A measurable version of the limit of the residual centered sums along the
chosen subsequence. Its behavior away from convergent samples is immaterial. -/
private def residualAngle (μ : Measure MarkedPart) (δ : ℕ → ℝ) (p : MarkedPartition) : ℝ :=
  (limsup (fun n => (centredAngleSum μ 1 (δ n) p : EReal)) atTop).toReal

private theorem measurable_residualAngle (μ : Measure MarkedPart) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) : Measurable (residualAngle μ δ) :=
  (Measurable.limsup (fun n => (measurable_centredAngleSum μ _ (hδ n)).coe_real_ereal)).ereal_toReal

private theorem residualAngle_eq {m : ℕ} (μ : Measure MarkedPart) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (p q : MarkedPartition) (e : Fin m ↪ ℕ) (r : ℕ ↪ ℕ)
    (hrange : range r = (range e)ᶜ) (hsize : ∀ j, q.1 j = p.1 (r j))
    (hmark : ∀ j, q.2 j = p.2 (r j)) (hpos : ∀ i, 0 < p.1 (e i)) {Q : ℝ}
    (hQ : Tendsto (fun n => centredAngleSum μ 1 (δ n) p) atTop (𝓝 Q)) :
    (∑ i, (p.2 (e i) : ℝ)) + residualAngle μ δ q = Q := by
  have he : ∀ᶠ n in atTop, ∀ i, δ n < p.1 (e i) :=
    Filter.eventually_all.mpr fun i => hd.eventually (gt_mem_nhds (hpos i))
  have hc : Tendsto (fun n => centredAngleSum μ 1 (δ n) q) atTop
      (𝓝 (Q - ∑ i, (p.2 (e i) : ℝ))) := by
    apply (hQ.sub tendsto_const_nhds).congr'
    filter_upwards [he] with n hn
    rw [truncation_split μ (hδ n) p q e r hrange hsize hmark hn]
    ring
  unfold residualAngle
  have hl : limsup (fun n => (centredAngleSum μ 1 (δ n) q : EReal)) atTop =
      (((Q - ∑ i, (p.2 (e i) : ℝ)) : ℝ) : EReal) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hc).limsup_eq
  rw [hl, EReal.toReal_coe]
  ring

open private partitionMarkKernel_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel
open private simplex measurableSet_simplex weight from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickIntensity

private theorem partitionMarkKernel_scale (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (s : ℝ) (t : LengthSequence) :
    partitionMarkKernel 1 κ (s • t) = partitionMarkKernel s κ t := by
  simp only [partitionMarkKernel_eq, lp.coeFn_smul, Pi.smul_apply, one_mul, smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- An ordered selection of distinct parts leaves an independent residual sample.
The residual phase law uses the same centering as the original sample and depends
on the selected sizes through their remaining mass. -/
private theorem ae_selected_support {m : ℕ} (hm : 0 < m)
    (κ : Kernel PartSize Angle) [IsMarkovKernel κ] (μ : Measure MarkedPart)
    (Q : MarkedPartition → ℝ) (hQ : IsCompensatedPartitionSum μ 1 κ Q)
    (d : Circle) (F : Set Circle) (hF : IsClosed F)
    (hs : ∀ᵐ p ∂(markedPartitionLaw 1 κ : Measure MarkedPartition), d * Circle.exp (Q p) ∈ F) :
    ∃ R : ℝ → ProbabilityMeasure Circle,
      ∀ᵐ x ∂(volume : Measure (Fin m → ℝ)).restrict (simplex m 1),
        ∀ w ∈ (R (1 - ∑ i, x i) : Measure Circle).support,
          ∀ᵐ y ∂Measure.infinitePi (fun i => angleAtSize κ (x i)),
            w * Circle.exp (∑ i, (y i : ℝ)) ∈ F := by
  classical
  obtain ⟨δ, hδ, hd, hQae⟩ := compensated_subsequence μ κ Q hQ
  let rem (s : ℝ) (p : MarkedPartition) := d * Circle.exp (residualAngle μ δ (s • p.1,p.2))
  have hrem (s : ℝ) : Measurable (rem s) :=
    measurable_const.mul ((show Continuous Circle.exp by fun_prop).measurable.comp
      ((measurable_residualAngle μ δ hδ).comp (by fun_prop)))
  let R (s : ℝ) := ProbabilityMeasure.map (markedPartitionLaw s κ) (rem s)
  refine ⟨R, ?_⟩
  let H (w : MarkedSelection m × MarkedPartition) : Circle :=
    d * Circle.exp ((∑ i, (w.1.2 i : ℝ)) + residualAngle μ δ w.2)
  have hH : Measurable H := by
    have hres := measurable_residualAngle μ δ hδ
    have hsum : Measurable (fun w : MarkedSelection m × MarkedPartition =>
        ∑ i, (w.1.2 i : ℝ)) :=
      Finset.measurable_sum _ fun i _ =>
        measurable_subtype_coe.comp ((measurable_pi_apply i).comp
          (measurable_snd.comp measurable_fst))
    exact measurable_const.mul ((show Continuous Circle.exp by fun_prop).measurable.comp
      (hsum.add (hres.comp measurable_snd)))
  let A := H ⁻¹' Fᶜ
  have hA : MeasurableSet A := hH hF.measurableSet.compl
  let G : MarkedSelection m × MarkedPartition → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator hA
  have hbase := Measure.ae_ae_of_ae_compProd (hs.and hQae)
  have hl :
      (∫⁻ a, ∑' e : Fin m ↪ ℕ,
        ∫⁻ y, ∫⁻ z, G (((fun i => a (e i)), y), (remainingLengths e a, z))
          ∂partitionMarkKernel 1 κ (remainingLengths e a)
          ∂selectedAnglesKernel 1 κ (fun i => a (e i))
        ∂(poissonDirichletOne : Measure LengthSequence)) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [rankedResidualMarkLaw 1 κ m, poissonDirichletOneParts, hbase] with a ha hp hb
    apply ENNReal.tsum_eq_zero.mpr
    intro e
    obtain ⟨r, hr, hlength, hmap⟩ := ha e
    let f : (ℕ → Angle) → (Fin m → Angle) × (ℕ → Angle) :=
      fun y => ((fun i => y (e i)), fun j => y (r j))
    have hf : Measurable f := by fun_prop
    let T : (Fin m → Angle) × (ℕ → Angle) → MarkedSelection m × MarkedPartition :=
      fun yz => (((fun i => a (e i)), yz.1), (remainingLengths e a, yz.2))
    have hT : Measurable T := by fun_prop
    have hsplit : (partitionMarkKernel 1 κ a).map f =
        (selectedAnglesKernel 1 κ (fun i => a (e i))).prod
          (partitionMarkKernel 1 κ (remainingLengths e a)) := hmap
    calc
      _ = ∫⁻ u, (G ∘ T) u ∂((selectedAnglesKernel 1 κ (fun i => a (e i))).prod
          (partitionMarkKernel 1 κ (remainingLengths e a))) :=
        (lintegral_prod _ (hG.comp hT).aemeasurable).symm
      _ = ∫⁻ y, (G ∘ T ∘ f) y ∂partitionMarkKernel 1 κ a := by
        rw [← hsplit, lintegral_map (hG.comp hT) hf]
        rfl
      _ = 0 := ?_
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hb] with y hy
    have hres := residualAngle_eq μ hδ hd (a,y) (remainingLengths e a, fun j => y (r j))
      e r hr hlength (fun _ => rfl) (fun i => (hp.1 (e i)).1) hy.2
    change G (T (f y)) = 0
    apply indicator_of_notMem
    change ¬ d * Circle.exp ((∑ i, (y (e i) : ℝ)) +
      residualAngle μ δ (remainingLengths e a, fun j => y (r j))) ∉ F
    exact not_not_intro (by simpa only [hres] using hy.1)
  have hfactor := markedFactorialRemainder 1 κ m (by norm_num) (by norm_num) hm G hG
  simp only [one_mul, one_smul] at hfactor
  rw [show (∫⁻ a, ∑' e : Fin m ↪ ℕ, ∫⁻ y, ∫⁻ z,
      G (((fun i => a (e i)), y), (remainingLengths e a, z))
        ∂partitionMarkKernel 1 κ (remainingLengths e a)
        ∂Measure.infinitePi (fun i => angleAtSize κ (a (e i)))
      ∂(poissonDirichletOne : Measure LengthSequence)) = 0 by
    simpa [selectedAnglesKernel] using hl] at hfactor
  let K : Kernel ((Fin m → ℝ) × LengthSequence) (Fin m → Angle) :=
    (selectedAnglesKernel (k := m) 1 κ).comap Prod.fst measurable_fst
  let L : Kernel (((Fin m → ℝ) × LengthSequence) × (Fin m → Angle)) (ℕ → Angle) :=
    (partitionMarkKernel 1 κ).comap
      (fun p : ((Fin m → ℝ) × LengthSequence) × (Fin m → Angle) => (1 - ∑ i, p.1.1 i) • p.1.2) (by
        have hsum : Measurable (fun p : ((Fin m → ℝ) × LengthSequence) × (Fin m → Angle) => ∑ i, p.1.1 i) :=
          Finset.measurable_sum _ fun i _ =>
            (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
        exact (measurable_const.sub hsum).smul (measurable_snd.comp measurable_fst))
  let V (p : (((Fin m → ℝ) × LengthSequence) × (Fin m → Angle)) × (ℕ → Angle)) : MarkedSelection m × MarkedPartition :=
    ((p.1.1.1, p.1.2), ((1 - ∑ i, p.1.1.1 i) • p.1.1.2, p.2))
  have hV : Measurable V := by
    have hsum : Measurable (fun p : (((Fin m → ℝ) × LengthSequence) × (Fin m → Angle)) × (ℕ → Angle) =>
        ∑ i, p.1.1.1 i) := Finset.measurable_sum _ fun i _ => by fun_prop
    exact (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk (measurable_fst.snd)).prodMk
      (((measurable_const.sub hsum).smul measurable_fst.fst.snd).prodMk measurable_snd)
  have hinner := (hG.comp hV).lintegral_kernel_prod_right' (κ := L)
  have hmid := hinner.lintegral_kernel_prod_right' (κ := K)
  have houter := hmid.lintegral_prod_right' (ν := (poissonDirichletOne : Measure LengthSequence))
  have hzero : ∫⁻ x, ∫⁻ a, ∫⁻ y, ∫⁻ z, G (V (((x,a),y),z))
      ∂L ((x,a),y) ∂K (x,a) ∂(poissonDirichletOne : Measure LengthSequence)
      ∂simplexIntensity 0 m = 0 := by
    simp only [V, K, L, Kernel.comap_apply, partitionMarkKernel_scale]
    convert hfactor.symm using 5; simp [selectedAnglesKernel]
  have hx := (lintegral_eq_zero_iff houter).mp hzero
  change (∀ᵐ x ∂simplexIntensity 0 m, (∫⁻ a, ∫⁻ y, ∫⁻ z, G (V (((x,a),y),z))
    ∂L ((x,a),y) ∂K (x,a) ∂(poissonDirichletOne : Measure LengthSequence)) = 0) at hx
  rw [intensity_eq_density, ae_withDensity_iff (measurable_density _ _)] at hx
  rw [ae_restrict_iff' (measurableSet_simplex m 1)]
  filter_upwards [hx] with x hx hxpos
  have hdne : density m 1 x ≠ 0 := by
    rw [density, indicator_of_mem hxpos]
    exact ENNReal.inv_ne_zero.mpr (weight_ne_top x)
  let s := 1 - ∑ i, x i
  let Y : Measure (Fin m → Angle) := Measure.infinitePi (fun i => angleAtSize κ (x i))
  have hkx (a : LengthSequence) : K (x,a) = Y := by
    change Measure.infinitePi (fun i => angleAtSize κ (1 * x i)) = _
    simp only [one_mul, Y]
  have hlx (a : LengthSequence) (y : Fin m → Angle) : L ((x,a),y) = partitionMarkKernel s κ a :=
    partitionMarkKernel_scale κ s a
  have ha := (lintegral_eq_zero_iff (hmid.comp measurable_prodMk_left)).mp (hx hdne)
  have hay : ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence), ∀ᵐ y ∂Y,
      (∫⁻ z, G (V (((x,a),y),z)) ∂L ((x,a),y)) = 0 := by
    filter_upwards [ha] with a ha
    rw [← hkx a]
    exact (lintegral_eq_zero_iff (hinner.comp measurable_prodMk_left)).mp ha
  have htest : Measurable (fun ay : LengthSequence × (Fin m → Angle) =>
      ∫⁻ z, G (V (((x,ay.1),ay.2),z)) ∂L ((x,ay.1),ay.2)) :=
    hinner.comp (by fun_prop)
  have hya := (Measure.ae_ae_comm
    (p := fun a y => (∫⁻ z, G (V (((x,a),y),z)) ∂L ((x,a),y)) = 0)
    (measurableSet_eq_fun htest measurable_const)).mp hay
  intro w hw
  filter_upwards [hya] with y hy
  have hz : ∀ᵐ p ∂(markedPartitionLaw s κ : Measure MarkedPartition),
      rem s p * Circle.exp (∑ i, (y i : ℝ)) ∈ F := by
    apply Measure.ae_compProd_of_ae_ae
    · exact (hrem s).mul_const _ hF.measurableSet
    filter_upwards [hy] with a ha
    have h0 := (lintegral_eq_zero_iff ((hG.comp hV).comp measurable_prodMk_left)).mp ha
    rw [hlx a y] at h0
    filter_upwards [h0] with z hz
    by_contra hn
    have hb : V (((x,a),y),z) ∈ A := by
      simpa only [A, H, V, s, rem, mem_preimage, mem_compl_iff, Circle.exp_add,
        mul_left_comm, mul_comm, mul_assoc] using hn
    simp [G, indicator_of_mem hb] at hz
  have hz' : ∀ᵐ v ∂(R s : Measure Circle), v * Circle.exp (∑ i, (y i : ℝ)) ∈ F := by
    change ∀ᵐ v ∂(markedPartitionLaw s κ : Measure MarkedPartition).map (rem s),
      v * Circle.exp (∑ i, (y i : ℝ)) ∈ F
    exact (ae_map_iff (hrem s).aemeasurable
      ((measurable_id.mul_const _ : Measurable (fun v : Circle => v * _)) hF.measurableSet)).mpr hz
  exact Measure.support_subset_of_isClosed
    (hF.preimage (continuous_id.mul_const _)) hz' hw

private theorem prod_two_values (a b : Circle) {k j : ℕ} (hj : j ≤ k) :
    (∏ i : Fin k, if (i : ℕ) < j then b else a) = a ^ (k-j) * b ^ j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp
  | succ k ih =>
    by_cases hj' : j ≤ k
    · rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ite_eq_right (not_lt.mpr hj'), ih hj']
      rw [show k + 1 - j = (k-j)+1 by omega, pow_succ]
      ac_rfl
    · have : j = k + 1 := by omega
      subst j
      simp only [Nat.sub_self, pow_zero, one_mul]
      simp_rw [ite_eq_left (Fin.isLt _)]
      simp

private theorem no_approximate_progressions {F : Set Circle} (hF : IsClosed F)
    {k : ℕ} (hno : NoProgression F k) {a b : Circle} (hab : a ≠ b)
    (h : ∀ ε > (0 : ℝ), ∃ w : Circle, ∀ j ≤ k,
      ∃ z : Fin k → Circle, (∀ i, dist (z i) (if (i : ℕ) < j then b else a) < ε) ∧
        w * ∏ i, z i ∈ F) : False := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose w hw using fun n => h (ε n) (hε n)
  obtain ⟨v, r, hr, hv⟩ := CompactSpace.tendsto_subseq w
  let u := a⁻¹ * b
  have hu : u ≠ 1 := by simpa [u, inv_mul_eq_one] using hab
  obtain ⟨j, hj, hjF⟩ := hno (v * a ^ k) u hu
  choose z hz hzF using fun n => hw n j hj
  have htε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht (i : Fin k) : Tendsto (fun n => z (r n) i) atTop
      (𝓝 (if (i : ℕ) < j then b else a)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hz (r n) i).le)
      (htε.comp hr.tendsto_atTop)
  have hprod := hv.mul (tendsto_finsetProd Finset.univ (fun i _ => ht i))
  have hmem := hF.mem_of_tendsto hprod (Eventually.of_forall (fun n => hzF (r n)))
  apply hjF
  rw [prod_two_values a b hj] at hmem
  have hcancel : a ^ k * (a⁻¹)^j = a ^ (k-j) := by
    conv_lhs => rw [show k = (k-j)+j by omega, pow_add]
    rw [inv_pow, mul_assoc, mul_inv_cancel, mul_one]
  simp only [u, mul_pow, mul_assoc]
  rw [← mul_assoc (a ^ k), hcancel]
  exact hmem

private def jointPairKernel (κ : Kernel PartSize Angle) : Kernel (ℝ × ℝ) Circle :=
  (((angleAtSize κ).comap Prod.snd measurable_snd).prod
    ((angleAtSize κ).comap (fun p : ℝ × ℝ => p.1 - p.2) (by fun_prop))).map
      (fun a => Circle.exp ((a.1 : ℝ) + (a.2 : ℝ)))

private theorem jointPairKernel_apply (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (s x : ℝ) : jointPairKernel κ (s,x) = pairPhaseKernel κ s x := by
  have he : Measurable (fun a : Angle × Angle => Circle.exp ((a.1 : ℝ) + (a.2 : ℝ))) := by fun_prop
  simp only [jointPairKernel, pairPhaseKernel, Kernel.map_apply _ he, Kernel.prod_apply,
    Kernel.comap_apply]

private instance (κ : Kernel PartSize Angle) [IsMarkovKernel κ] (s : ℝ) :
    IsMarkovKernel (pairPhaseKernel κ s) := by
  unfold pairPhaseKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem measurable_pairPhaseLaw (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    Measurable (pairPhaseLaw κ) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have he (s : ℝ) : pairPhaseLaw κ s A = (ENNReal.ofReal s)⁻¹ *
      ∫⁻ x, ({p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1}).indicator (fun p => jointPairKernel κ p A) (s,x) := by
    rw [pairPhaseLaw, Measure.bind_apply hA (pairPhaseKernel κ s).measurable.aemeasurable,
      lintegral_smul_measure, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    apply lintegral_congr
    intro x
    let D : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo 0 p.1}
    change (Ioo 0 s).indicator _ x = D.indicator _ (s,x)
    by_cases hx : x ∈ Ioo 0 s
    · rw [indicator_of_mem hx, indicator_of_mem (show (s,x) ∈ D from hx), jointPairKernel_apply]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (s,x) ∉ D from hx)]
  simp_rw [he]
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  exact (ENNReal.measurable_ofReal.inv).mul
    (((jointPairKernel κ).measurable_coe hA).indicator hm).lintegral_prod_right'

private theorem pairPhaseLaw_probability (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (pairPhaseLaw κ s) := by
  constructor
  rw [pairPhaseLaw, Measure.bind_apply MeasurableSet.univ
    (pairPhaseKernel κ s).measurable.aemeasurable]
  simp only [measure_univ, lintegral_const, Measure.smul_apply, Measure.restrict_apply_univ,
    one_mul, smul_eq_mul, Real.volume_Ioo, sub_zero]
  exact ENNReal.inv_mul_cancel (by simp [hs]) ENNReal.ofReal_ne_top

private theorem pairPhaseLaw_pos (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {s : ℝ} {U : Set Circle} (hU : MeasurableSet U) (hpos : 0 < pairPhaseLaw κ s U) :
    0 < volume {x : ℝ | x ∈ Ioo 0 s ∧ 0 < pairPhaseKernel κ s x U} := by
  by_contra! h
  have hz : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo 0 s), pairPhaseKernel κ s x U = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae : ∀ᵐ x ∂(volume : Measure ℝ),
        ¬ (x ∈ Ioo 0 s ∧ 0 < pairPhaseKernel κ s x U) := by
      rw [ae_iff]
      simpa only [not_not] using le_antisymm h bot_le
    filter_upwards [hae] with x hx hxI
    exact bot_unique (not_lt.mp (fun hp => hx ⟨hxI, hp⟩))
  rw [pairPhaseLaw, Measure.bind_apply hU (pairPhaseKernel κ s).measurable.aemeasurable,
    lintegral_smul_measure, lintegral_eq_zero_of_ae_eq_zero hz, smul_zero] at hpos
  exact (lt_irrefl 0) hpos

private def averagedPairKernel (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    Kernel ℝ Circle where
  toFun s := if 0 < s then pairPhaseLaw κ s else Measure.dirac 1
  measurable' := (measurable_pairPhaseLaw κ).ite measurableSet_Ioi measurable_const

private instance (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    IsMarkovKernel (averagedPairKernel κ) := by
  constructor
  intro s
  change IsProbabilityMeasure (if 0 < s then pairPhaseLaw κ s else Measure.dirac 1)
  split_ifs with hs
  · exact pairPhaseLaw_probability κ hs
  · infer_instance

private theorem averagedPairKernel_apply (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {s : ℝ} (hs : 0 < s) : averagedPairKernel κ s = pairPhaseLaw κ s :=
  ite_eq_left hs

/-- Two independent draws at a common total size give a mixture on the product
circle. An off-diagonal support point supplies a common positive-measure set of
total sizes for every pair of neighborhoods of its coordinates. -/
private theorem separated_pair_points (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {c : ℝ} (h : ¬ ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 0 c),
      ∃ z : Circle, pairPhaseLaw κ s = Measure.dirac z) :
    ∃ a b : Circle, a ≠ b ∧ ∀ ε > (0 : ℝ),
      0 < volume {s : ℝ | s ∈ Ioo 0 c ∧ 0 < pairPhaseLaw κ s (Metric.ball a ε) ∧
        0 < pairPhaseLaw κ s (Metric.ball b ε)} := by
  let K := averagedPairKernel κ
  let ν := (volume : Measure ℝ).restrict (Ioo 0 c)
  let mixture := ν.bind (K.prod K)
  have hmixture : ∀ᵐ z ∂mixture, z ∈ mixture.support := Measure.support_mem_ae
  have hne : ∃ ab ∈ mixture.support, (ab : Circle × Circle).1 ≠ ab.2 := by
    by_contra! hall
    have hae : ∀ᵐ z ∂mixture, (z : Circle × Circle).1 = z.2 := hmixture.mono hall
    have hν := Measure.ae_ae_of_ae_bind (K.prod K).measurable.aemeasurable hae
    apply h
    filter_upwards [hν, ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with s hs hsI
    rw [Kernel.prod_apply] at hs
    obtain ⟨a, ha⟩ := (Measure.ae_ae_of_ae_prod hs).exists
    have hk : K s = pairPhaseLaw κ s := averagedPairKernel_apply κ hsI.1
    exact ⟨a, hk ▸ eq_dirac_of_ae_eq (ha.mono fun _ e => e.symm)⟩
  obtain ⟨⟨a,b⟩, hab, hne⟩ := hne
  refine ⟨a, b, hne, ?_⟩
  intro ε hε
  let U := Metric.ball a ε
  let V := Metric.ball b ε
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hUV : U ×ˢ V ∈ 𝓝 (a,b) := prod_mem_nhds (Metric.ball_mem_nhds a hε)
    (Metric.ball_mem_nhds b hε)
  have hp := (Measure.mem_support_iff_forall (a,b)).mp hab _ hUV
  rw [Measure.bind_apply (hU.prod hV) (K.prod K).measurable.aemeasurable] at hp
  by_contra! hz
  have hae : ∀ᵐ s ∂(volume : Measure ℝ),
      ¬ (s ∈ Ioo 0 c ∧ 0 < pairPhaseLaw κ s U ∧ 0 < pairPhaseLaw κ s V) := by
    rw [ae_iff]
    simpa only [not_not] using le_antisymm hz bot_le
  have hzero : ∀ᵐ s ∂ν, (K.prod K) s (U ×ˢ V) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with s hs hsI
    rw [Kernel.prod_apply, Measure.prod_prod, show K s = pairPhaseLaw κ s from
      averagedPairKernel_apply κ hsI.1, mul_eq_zero]
    by_contra! hboth
    exact hs ⟨hsI, bot_lt_iff_ne_bot.mpr hboth.1, bot_lt_iff_ne_bot.mpr hboth.2⟩
  rw [lintegral_eq_zero_of_ae_eq_zero hzero] at hp
  exact (lt_irrefl 0) hp

open private splitTuple splitTuple_fst splitTuple_snd volume_splitTuple
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionRemainder

private def mergeSplits {k : ℕ} (sx : (Fin k → ℝ) × (Fin k → ℝ)) : Fin (k+k) → ℝ :=
  (splitTuple k k).symm (sx.2, sx.1 - sx.2)

private theorem mergeSplits_preserving (k : ℕ) :
    MeasurePreserving (@mergeSplits k)
      ((volume : Measure (Fin k → ℝ)).prod volume) volume :=
  ((volume_splitTuple k k).symm (splitTuple k k)).comp
    (measurePreserving_prod_sub_swap volume volume)

private theorem mergeSplits_left {k : ℕ} (sx : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    mergeSplits sx (Fin.castAdd k i) = sx.2 i := by
  have h := congrArg Prod.fst ((splitTuple k k).apply_symm_apply (sx.2,sx.1 - sx.2))
  rw [splitTuple_fst] at h
  exact congrFun h i

private theorem mergeSplits_right {k : ℕ} (sx : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    mergeSplits sx (Fin.natAdd k i) = sx.1 i - sx.2 i := by
  have h := congrArg Prod.snd ((splitTuple k k).apply_symm_apply (sx.2,sx.1 - sx.2))
  rw [splitTuple_snd] at h
  exact congrFun h i

private theorem sum_mergeSplits {k : ℕ} (sx : (Fin k → ℝ) × (Fin k → ℝ)) :
    (∑ i, mergeSplits sx i) = ∑ i, sx.1 i := by
  rw [Fin.sum_univ_add]
  simp_rw [mergeSplits_left, mergeSplits_right]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mergeSplits_mem_simplex {k : ℕ} {s x : Fin k → ℝ}
    (hx : ∀ i, x i ∈ Ioo 0 (s i)) (hs : (∑ i, s i) < 1) :
    mergeSplits (s,x) ∈ simplex (k+k) 1 := by
  refine ⟨?_, (sum_mergeSplits (s,x)).trans_lt hs⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [mergeSplits_left]
    exact (hx j).1
  · intro j
    rw [mergeSplits_right]
    exact sub_pos.mpr (hx j).2

private def phasePairs {k : ℕ} (y : Fin (k+k) → Angle) (i : Fin k) : Circle :=
  Circle.exp ((y (Fin.castAdd k i) : ℝ) + (y (Fin.natAdd k i) : ℝ))

private theorem measurable_phasePairs {k : ℕ} : Measurable (@phasePairs k) := by
  apply Measurable.of_eval
  intro i
  unfold phasePairs
  exact (show Continuous Circle.exp by fun_prop).measurable.comp
    ((measurable_subtype_coe.comp (measurable_pi_apply _)).add
      (measurable_subtype_coe.comp (measurable_pi_apply _)))

private theorem phasePairs_law {k : ℕ} (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (s x : Fin k → ℝ) :
    (Measure.infinitePi (fun i => angleAtSize κ (mergeSplits (s,x) i))).map phasePairs =
      Measure.pi (fun i => pairPhaseKernel κ (s i) (x i)) := by
  rw [Measure.infinitePi_eq_pi]
  let E : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  let M (i : Fin (k+k)) := angleAtSize κ (mergeSplits (s,x) i)
  let A (i : Fin k) := angleAtSize κ (x i)
  let B (i : Fin k) := angleAtSize κ (s i - x i)
  have hleft (i : Fin k) : M (E (Sum.inl i)) = A i := by
    simp only [E, M, A, finSumFinEquiv_apply_left, mergeSplits_left]
  have hright (i : Fin k) : M (E (Sum.inr i)) = B i := by
    simp only [E, M, B, finSumFinEquiv_apply_right, mergeSplits_right]
  have hsplit := (measurePreserving_sumPiEquivProdPi (fun i => M (E i))).comp
    (measurePreserving_piCongrLeft (fun i => M (E i)) E.symm)
  simp only [Equiv.apply_symm_apply, hleft, hright] at hsplit
  let e := MeasurableEquiv.arrowProdEquivProdArrow Angle Angle (Fin k)
  have hp := (measurePreserving_arrowProdEquivProdArrow Angle Angle (Fin k) A B).symm e
  let f (a : Angle × Angle) := Circle.exp ((a.1 : ℝ) + (a.2 : ℝ))
  have hf : Measurable f := by fun_prop
  have hmap (i : Fin k) : ((A i).prod (B i)).map f = pairPhaseKernel κ (s i) (x i) := by
    change ((A i).prod (B i)).map f =
      ((((angleAtSize κ).prod ((angleAtSize κ).comap (fun x => s i - x)
        (measurable_const.sub measurable_id))).map f) (x i))
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.comap_apply]
  have ht := measurePreserving_pi _ _ (fun i => ⟨hf, hmap i⟩)
  rw [← (ht.comp (hp.comp hsplit)).map_eq]
  congr 1
  funext y i
  have h0 : E.symm (Fin.castAdd k i) = Sum.inl i := by
    apply E.injective
    simp [E]
  have h1 : E.symm (Fin.natAdd k i) = Sum.inr i := by
    apply E.injective
    simp [E]
  change Circle.exp ((y (Fin.castAdd k i) : ℝ) + (y (Fin.natAdd k i) : ℝ)) =
    Circle.exp ((MeasurableEquiv.piCongrLeft (fun _ => Angle) E.symm y (Sum.inl i) : ℝ) +
      (MeasurableEquiv.piCongrLeft (fun _ => Angle) E.symm y (Sum.inr i) : ℝ))
  rw [← h0, ← h1, MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]

private theorem phasePairs_prod {k : ℕ} (y : Fin (k+k) → Angle) :
    (∏ i, phasePairs y i) = Circle.exp (∑ i, (y i : ℝ)) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  exact (map_sum (Circle.expHom) _ _).symm

private theorem choose_rotation (F : Set Circle) (hF : IsClosed F)
    (γ : Circle) (J : ProbabilityMeasure Circle) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (Q : MarkedPartition → ℝ) (hm : AEMeasurable Q (markedPartitionLaw 1 κ : Measure MarkedPartition))
    (h : ∀ᵐ z ∂(rotatedNoiseLaw γ J κ Q : Measure Circle), z ∈ F) :
    ∃ d : Circle, ∀ᵐ p ∂(markedPartitionLaw 1 κ : Measure MarkedPartition),
      d * Circle.exp (Q p) ∈ F := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let f : Circle × MarkedPartition → Circle := fun z => γ * z.1 * Circle.exp (Q z.2)
  have hf : AEMeasurable f ((J : Measure Circle).prod ν) :=
    (measurable_const.mul measurable_fst).aemeasurable.mul
      ((show Continuous Circle.exp by fun_prop).measurable.comp_aemeasurable
        (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  change (∀ᵐ z ∂((J : Measure Circle).prod ν).map f, z ∈ F) at h
  obtain ⟨z, hz⟩ := (Measure.ae_ae_of_ae_prod (ae_map_iff hf hF.measurableSet |>.mp h)).exists
  exact ⟨γ * z, hz⟩

set_option maxHeartbeats 1000000 in
theorem pairConstant : pairConstantStatement := by
  intro F k γ κ _ μ Q J hF hk hno _ _ hQ hρ
  obtain ⟨d, hd⟩ := choose_rotation F hF γ J κ Q hQ.1.aestronglyMeasurable.aemeasurable hρ
  obtain ⟨R, hR⟩ := ae_selected_support (m := k+k) (by omega) κ μ Q hQ d F hF hd
  by_contra hbad
  obtain ⟨a,b,hab,hsep⟩ := separated_pair_points κ hbad
  refine no_approximate_progressions hF hno hab ?_
  intro ε hε
  let c : ℝ := 1 / (k : ℝ)
  let S := {s : ℝ | s ∈ Ioo 0 c ∧ 0 < pairPhaseLaw κ s (Metric.ball a ε) ∧
    0 < pairPhaseLaw κ s (Metric.ball b ε)}
  let W : Measure (Fin k → ℝ) := volume
  have hSW : 0 < W (univ.pi fun _ => S) := by
    change 0 < Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) (univ.pi fun _ => S)
    rw [Measure.pi_pi]
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => (hsep ε hε).ne')
  rw [ae_restrict_iff' (measurableSet_simplex (k+k) 1)] at hR
  have htransfer := Measure.ae_ae_of_ae_prod
    ((mergeSplits_preserving k).quasiMeasurePreserving.tendsto_ae hR)
  obtain ⟨s, hs, hr⟩ := W.exists_mem_of_measure_ne_zero_of_ae hSW.ne'
    (htransfer.filter_mono ae_restrict_le)
  -- Choose total sizes in the positive-measure box and use Fubini for the splits.
  have hss (i : Fin k) : s i ∈ S := hs i (mem_univ i)
  have hsum : (∑ i, s i) < 1 := by
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
    calc
      _ < ∑ _ : Fin k, c := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => (hss i).1.2)
      _ = 1 := by
        simp [c, show (k : ℝ) ≠ 0 by exact_mod_cast (show k ≠ 0 by omega)]
  obtain ⟨w, hw⟩ := Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero (μ := (R (1 - ∑ i, s i) : Measure Circle)))
  refine ⟨w, ?_⟩
  intro j hj
  let U (i : Fin k) := Metric.ball (if (i : ℕ) < j then b else a) ε
  let X (i : Fin k) := {x : ℝ | x ∈ Ioo 0 (s i) ∧ 0 < pairPhaseKernel κ (s i) x (U i)}
  have hX (i : Fin k) : 0 < volume (X i) :=
    pairPhaseLaw_pos κ Metric.isOpen_ball.measurableSet (by
      by_cases hi : (i : ℕ) < j
      · simpa [U, hi] using (hss i).2.2
      · simpa [U, hi] using (hss i).2.1)
  have hWX : 0 < W (univ.pi X) := by
    change 0 < Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) (univ.pi X)
    rw [Measure.pi_pi]
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hX i).ne')
  obtain ⟨x, hx, hxr⟩ := W.exists_mem_of_measure_ne_zero_of_ae hWX.ne'
    (hr.filter_mono ae_restrict_le)
  have hxI (i : Fin k) : x i ∈ Ioo 0 (s i) := (hx i (mem_univ i)).1
  have hw' : w ∈ (R (1 - ∑ i, mergeSplits (s,x) i) : Measure Circle).support := by
    rwa [sum_mergeSplits]
  have hy := hxr (mergeSplits_mem_simplex hxI hsum) w hw'
  let Y : Measure (Fin (k+k) → Angle) :=
    Measure.infinitePi (fun i => angleAtSize κ (mergeSplits (s,x) i))
  have hY : 0 < Y (phasePairs ⁻¹' (univ.pi U)) := by
    rw [← Measure.map_apply measurable_phasePairs
      (MeasurableSet.pi countable_univ fun _ _ => Metric.isOpen_ball.measurableSet)]
    change 0 < (Y.map phasePairs) (univ.pi U)
    rw [phasePairs_law, Measure.pi_pi]
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hx i (mem_univ i)).2.ne')
  obtain ⟨y, hyU, hyF⟩ := Y.exists_mem_of_measure_ne_zero_of_ae hY.ne'
    (hy.filter_mono ae_restrict_le)
  exact ⟨phasePairs y, fun i => hyU i (mem_univ i), by rwa [phasePairs_prod]⟩

end
end ComplexShiftLimits.PairSupport
