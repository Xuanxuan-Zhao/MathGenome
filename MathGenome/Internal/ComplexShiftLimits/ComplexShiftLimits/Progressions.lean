import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Progressions
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PairSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LinearMarks
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseRepresentation
import Mathlib.Analysis.Normed.Group.Tannery
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits

open NoiseSpec NoiseDataSpec PairSupportSpec ProgressionsSpec
open ShiftLimits.ListsSpec (LengthSequence)
open private principalAngle_measurable from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Progressions
open private compensated_subsequence from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PairSupport
open private measurable_length ae_partition_parts support_cutoff from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
open private angleAtSize_apply finite_sizeStrip from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem finite_large (t : LengthSequence) {a : ℝ} (ha : 0 < a) :
    {i : ℕ | a ≤ t i}.Finite := by
  have hs : Summable (fun i => ‖t i‖) := by
    simpa using (lp.memℓp t).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  have ht := tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds ha))
  exact (Finset.range N).finite_toSet.subset (fun i hi =>
    Finset.mem_range.mpr (lt_of_not_ge fun h => (hN i h).not_ge hi))

private theorem summable_parts (t : LengthSequence) (h : ∀ i, 0 ≤ t i) :
    Summable (fun i => t i) := by
  simpa only [Real.norm_of_nonneg (h _)] using
    (show Summable (fun i => ‖t i‖) by
      simpa using (lp.memℓp t).summable (by simp : 0 < (1 : ℝ≥0∞).toReal))

theorem largePartCount : largePartCountStatement := by
  classical
  intro k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let a : ℝ := 1 / (k : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [poissonDirichletOneParts] with t ht
  let S := (finite_large t ha).toFinset
  have hS : ∀ i, i ∈ S ↔ a ≤ t i := fun i => (finite_large t ha).mem_toFinset
  have hsum := summable_parts t (fun i => (ht.1 i).1.le)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i ∉ S := by
    refine ⟨S.sup id + 1, fun h => ?_⟩
    have hle : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) h
    omega
  have hle := hsum.sum_le_tsum (insert i S) (fun j _ => (ht.1 j).1.le)
  rw [ht.2, Finset.sum_insert hi] at hle
  have hsmall : ∑ j ∈ S, t j < 1 := by linarith [(ht.1 i).1]
  have hlower : (S.card : ℝ) * a ≤ ∑ j ∈ S, t j := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => (hS j).mp hj)
  have hc : (S.card : ℝ) < k := by
    have h := hlower.trans_lt hsmall
    rwa [show (S.card : ℝ) * a = (S.card : ℝ) / k by simp [a, div_eq_mul_inv],
      div_lt_iff₀ hkR, one_mul] at h
  have hcNat : S.card < k := by exact_mod_cast hc
  exact ⟨S, hS, by omega⟩

private theorem trivialStabilizer {F : Set Circle} {k : ℕ} {ρ : ProbabilityMeasure Circle}
    (hF : IsClosed F) (hno : NoProgression F k)
    (hρ : ∀ᵐ z ∂(ρ : Measure Circle), z ∈ F) : stabilizer ρ = {1} := by
  ext u
  change rotateLaw u ρ = ρ ↔ u = 1
  constructor
  · intro hu
    have hm : Measure.map (fun z => u * z) (ρ : Measure Circle) = (ρ : Measure Circle) :=
      congrArg (fun p : ProbabilityMeasure Circle => (p : Measure Circle)) hu
    have hmem (j : ℕ) : ∀ᵐ z ∂(ρ : Measure Circle), z * u ^ j ∈ F := by
      induction j with
      | zero => simpa using hρ
      | succ j ih =>
        rw [← hm] at ih
        have hh := (ae_map_iff (by fun_prop : Measurable (fun z : Circle => u * z)).aemeasurable
          (hF.measurableSet.preimage (by fun_prop))).mp ih
        simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
    obtain ⟨z, hz⟩ := (ae_all_iff.2 hmem).exists
    by_contra h
    obtain ⟨j, _, hj⟩ := hno z u h
    exact hj (hz j)
  · rintro rfl
    change ρ.map (fun z => (1 : Circle) * z) = ρ
    apply ProbabilityMeasure.toMeasure_injective
    simp [ProbabilityMeasure.map, Measure.map_id']

private theorem constantPairMark (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (s : ℝ) (_hs : 0 < s) (z : Circle) (hz : pairPhaseLaw κ s = Measure.dirac z) :
    LinearMarksSpec.IsConstantPairMark κ s := by
  refine ⟨z, ?_⟩
  let m := (volume : Measure ℝ).restrict (Ioo 0 s)
  let c := (ENNReal.ofReal s)⁻¹
  have hae : ∀ᵐ y ∂(c • m).bind (pairPhaseKernel κ s), y = z := by
    change ∀ᵐ y ∂pairPhaseLaw κ s, y = z
    rw [hz]
    exact (ae_dirac_iff (measurableSet_singleton z)).2 rfl
  have hx := Measure.ae_ae_of_ae_bind (pairPhaseKernel κ s).measurable.aemeasurable hae
  have hc : c ≠ 0 := by simp [c]
  have hx' := (Measure.absolutelyContinuous_smul (μ := m) hc).ae_le hx
  filter_upwards [hx'] with x hx
  let f : Angle × Angle → Circle := fun p => Circle.exp ((p.1 : ℝ) + (p.2 : ℝ))
  have hf : Measurable f := by fun_prop
  change ∀ᵐ y ∂(((MarkKernelSpec.angleAtSize κ).prod ((MarkKernelSpec.angleAtSize κ).comap
    (fun z => s - z) (measurable_const.sub measurable_id))).map f) x, y = z at hx
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.comap_apply] at hx
  have he := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf measurable_const)).mp
    ((ae_map_iff hf.aemeasurable (measurableSet_singleton z)).mp hx)
  simpa only [f, Circle.exp_add, angleAtSize_apply, LinearMarksSpec.angleLawAt] using he

private theorem exp_principalAngle (z : Circle) :
    Circle.exp (principalAngle z : ℝ) = z := Circle.exp_arg z

private theorem measurable_largePartProduct {a : ℝ} (ha : 0 < a) :
    Measurable (largePartProduct a) := by
  let f (i : ℕ) (p : MarkedPartition) :=
    if a ≤ p.1 i then Circle.exp (p.2 i : ℝ) else 1
  have hm (i : ℕ) : Measurable (f i) :=
    Measurable.ite (measurableSet_le measurable_const ((measurable_length i).comp measurable_fst))
      (by fun_prop) measurable_const
  have hf (p : MarkedPartition) : (Function.mulSupport fun i => f i p).Finite :=
    (finite_large p.1 ha).subset (fun i hi => by
      by_contra h
      exact hi (ite_eq_right h))
  change Measurable (fun p => ∏ᶠ i, f i p)
  convert Measurable.tprod (L := SummationFilter.unconditional ℕ) hm using 1
  funext p
  exact (tprod_eq_finprod (hf p)).symm


private def phaseKernel (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (f : ℝ → Angle → Circle) : Kernel PartSize Circle :=
  (Kernel.id.prod κ).map (fun p => f (p.1 : ℝ) p.2)

private theorem measurable_phaseKernelFun {f : ℝ → Angle → Circle}
    (hf : Measurable (fun p : ℝ × Angle => f p.1 p.2)) :
    Measurable (fun p : PartSize × Angle => f (p.1 : ℝ) p.2) :=
  hf.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

private theorem phaseKernel_apply (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {f : ℝ → Angle → Circle} (hf : Measurable (fun p : ℝ × Angle => f p.1 p.2)) (x : PartSize) :
    phaseKernel κ f x = (κ x).map (f x) := by
  rw [phaseKernel, Kernel.map_apply _ (measurable_phaseKernelFun hf), Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.map_map (measurable_phaseKernelFun hf)
      measurable_prodMk_left]
  rfl

private theorem phaseKernel_markov (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {f : ℝ → Angle → Circle} (hf : Measurable (fun p : ℝ × Angle => f p.1 p.2)) :
    IsMarkovKernel (phaseKernel κ f) :=
  Kernel.IsMarkovKernel.map _ (measurable_phaseKernelFun hf)

private def transformMarks (f : ℝ → Angle → Circle) (p : MarkedPartition) : MarkedPartition :=
  (p.1, fun i => principalAngle (f (p.1 i) (p.2 i)))

private theorem measurable_transformMarks {f : ℝ → Angle → Circle}
    (hf : Measurable (fun p : ℝ × Angle => f p.1 p.2)) : Measurable (transformMarks f) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    principalAngle_measurable.comp (hf.comp (((measurable_length i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))))

/-- A size-dependent transformation of the marks acts coordinatewise on
the conditional product measure. -/
private theorem map_markedPartition (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (η : Kernel PartSize Angle) [IsMarkovKernel η] {f : ℝ → Angle → Circle}
    (hf : Measurable (fun p : ℝ × Angle => f p.1 p.2))
    (hη : ∀ x : PartSize, η x = (κ x).map (fun θ => principalAngle (f x θ))) :
    (markedPartitionLaw 1 κ : Measure MarkedPartition).map (transformMarks f) =
      (markedPartitionLaw 1 η : Measure MarkedPartition) := by
  ext A hA
  rw [Measure.map_apply (measurable_transformMarks hf) hA]
  change ((poissonDirichletOne : Measure LengthSequence) ⊗ₘ partitionMarkKernel 1 κ)
      ((transformMarks f) ⁻¹' A) =
    ((poissonDirichletOne : Measure LengthSequence) ⊗ₘ partitionMarkKernel 1 η) A
  rw [Measure.compProd_apply ((measurable_transformMarks hf) hA), Measure.compProd_apply hA]
  apply lintegral_congr_ae
  filter_upwards [poissonDirichletOneParts] with t ht
  let g (i : ℕ) (θ : Angle) := principalAngle (f (t i) θ)
  have hg (i : ℕ) : Measurable (g i) :=
    principalAngle_measurable.comp (hf.comp (measurable_const.prodMk measurable_id))
  have hgm : Measurable (fun v : ℕ → Angle => fun i => g i (v i)) :=
    measurable_pi_iff.mpr (fun i => (hg i).comp (measurable_pi_apply i))
  have hker : (partitionMarkKernel 1 κ t).map (fun v i => g i (v i)) =
      partitionMarkKernel 1 η t := by
    rw [partitionMarkKernelApply, partitionMarkKernelApply, Measure.infinitePi_map_pi _ hg]
    congr 1
    funext i
    have hv : (1 : ℝ) * t i ∈ Ioc (0 : ℝ) 1 := by simpa using ht.1 i
    simp only [hv, dite_true]
    simpa only [one_mul, g] using (hη ⟨t i, ht.1 i⟩).symm
  rw [← hker, Measure.map_apply hgm (measurable_prodMk_left hA)]
  rfl

private theorem largePartLaw_transform (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {a : ℝ} (ha : 0 < a) {f : ℝ → Angle → Circle}
    (hf : Measurable (fun p : ℝ × Angle => f p.1 p.2)) :
    letI := phaseKernel_markov κ hf
    (largePartLaw a (phaseKernel κ f) : Measure Circle) =
      (markedPartitionLaw 1 κ : Measure MarkedPartition).map
        (largePartProduct a ∘ transformMarks f) := by
  letI := phaseKernel_markov κ hf
  letI := Kernel.IsMarkovKernel.map (phaseKernel κ f) principalAngle_measurable
  change (markedPartitionLaw 1 ((phaseKernel κ f).map principalAngle) :
    Measure MarkedPartition).map (largePartProduct a) = _
  rw [← Measure.map_map (measurable_largePartProduct ha) (measurable_transformMarks hf)]
  congr 1
  symm
  apply map_markedPartition κ _ hf
  intro x
  have hx : Measurable (f (x : ℝ)) := hf.comp (measurable_prodMk_left (x := (x : ℝ)))
  rw [Kernel.map_apply _ principalAngle_measurable, phaseKernel_apply κ hf,
    Measure.map_map principalAngle_measurable hx]
  rfl

open private partCoordinate_ac_volume from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel

private theorem ae_linear_on_partition (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    {a b : ℝ} (h : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo 0 a),
      (LinearMarksSpec.angleLawAt κ x).map (fun θ : Angle => Circle.exp (θ : ℝ)) =
        Measure.dirac (Circle.exp (b * x))) :
    ∀ᵐ p ∂(markedPartitionLaw 1 κ : Measure MarkedPartition), ∀ i : ℕ,
      p.1 i ∈ Ioo 0 a → Circle.exp (p.2 i : ℝ) = Circle.exp (b * p.1 i) := by
  rw [ae_all_iff]
  intro i
  have hm : MeasurableSet {p : MarkedPartition | p.1 i ∈ Ioo 0 a →
      Circle.exp (p.2 i : ℝ) = Circle.exp (b * p.1 i)} := by
    have ht := (measurable_length i).comp (measurable_fst : Measurable (Prod.fst : MarkedPartition → _))
    have hmθ : Measurable (fun p : MarkedPartition => Circle.exp (p.2 i : ℝ)) := by fun_prop
    rw [show {p : MarkedPartition | p.1 i ∈ Ioo 0 a → _} =
      ((fun p : MarkedPartition => p.1 i) ⁻¹' Ioo 0 a)ᶜ ∪
        {p | Circle.exp (p.2 i : ℝ) = Circle.exp (b * p.1 i)} by
      ext p
      simp [imp_iff_not_or]]
    exact (ht measurableSet_Ioo).compl.union
      (measurableSet_eq_fun hmθ (Circle.exp.continuous.measurable.comp (ht.const_mul b)))
  change ∀ᵐ p ∂((poissonDirichletOne : Measure LengthSequence) ⊗ₘ partitionMarkKernel 1 κ),
    p.1 i ∈ Ioo 0 a → _
  rw [Measure.ae_compProd_iff hm]
  have hvol := (ae_restrict_iff' measurableSet_Ioo).mp h
  have ht := ae_of_ae_map (measurable_length i).aemeasurable
    ((partCoordinate_ac_volume i).ae_le hvol)
  filter_upwards [ht, poissonDirichletOneParts] with t ht hp
  by_cases hi : t i ∈ Ioo 0 a
  · have hvalid : (1 : ℝ) * t i ∈ Ioc 0 1 := by simpa using hp.1 i
    have hmark := ht hi
    rw [LinearMarksSpec.angleLawAt, dite_eq_left (hp.1 i)] at hmark
    have hphase : ∀ᵐ w ∂Measure.dirac (Circle.exp (b * t i)), w = Circle.exp (b * t i) :=
      (ae_dirac_iff (measurableSet_singleton _)).2 rfl
    rw [← hmark] at hphase
    have hexp : Measurable (fun θ : Angle => Circle.exp (θ : ℝ)) := by fun_prop
    have he := (ae_map_iff hexp.aemeasurable
      (measurableSet_singleton (Circle.exp (b * t i)))).mp hphase
    rw [partitionMarkKernelApply]
    have hev := Measure.infinitePi_map_eval
      (fun j : ℕ => if hj : (1 : ℝ) * t j ∈ Ioc 0 1 then κ ⟨1 * t j, hj⟩
        else Measure.dirac (principalAngle 1)) i
    simp only [hvalid, dite_true] at hev
    have hval : (⟨1 * t i, hvalid⟩ : PartSize) = ⟨t i, hp.1 i⟩ :=
      Subtype.ext (one_mul _)
    rw [← hev.trans (congrArg κ hval)] at he
    exact (ae_of_ae_map (measurable_pi_apply i).aemeasurable he).mono (fun _ h _ => h)
  · exact Eventually.of_forall fun _ h => (hi h).elim


private def shiftedPhase (b x : ℝ) (θ : Angle) : Circle :=
  Circle.exp (θ : ℝ) * Circle.exp (-(b * x))

private theorem measurable_shiftedPhase (b : ℝ) :
    Measurable (fun p : ℝ × Angle => shiftedPhase b p.1 p.2) := by
  unfold shiftedPhase
  fun_prop

private theorem exp_sum_finset (S : Finset ℕ) (f : ℕ → ℝ) :
    Circle.exp (∑ i ∈ S, f i) = ∏ i ∈ S, Circle.exp (f i) :=
  map_sum Circle.expHom f S

private theorem exp_truncated_eq {a b δ : ℝ} (hδ : 0 < δ) (hδa : δ < a)
    (p : MarkedPartition)
    (hsmall : ∀ i : ℕ, p.1 i ∈ Ioo 0 a → Circle.exp (p.2 i : ℝ) = Circle.exp (b * p.1 i)) :
    Circle.exp (truncatedAngleSum 1 δ p) =
      Circle.exp (b * ∑' i, if δ < p.1 i then p.1 i else 0) *
        largePartProduct a (transformMarks (shiftedPhase b) p) := by
  classical
  have hf : {i : ℕ | δ < p.1 i}.Finite :=
    (finite_large p.1 hδ).subset fun i (hi : δ < p.1 i) => hi.le
  let S := hf.toFinset
  have hS (i : ℕ) : i ∈ S ↔ δ < p.1 i := hf.mem_toFinset
  have hsum (f : ℕ → ℝ) : (∑ᶠ i, if δ < p.1 i then f i else 0) = ∑ i ∈ S, f i := by
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left ((hS i).mp hi)
    · intro i hi
      by_contra hn
      exact hi (ite_eq_right (fun hp => hn ((hS i).mpr hp)))
  have htsum : (∑' i, if δ < p.1 i then p.1 i else 0) = ∑ i ∈ S, p.1 i := by
    rw [tsum_eq_finsum, hsum]
    exact hf.subset fun i hi => by
      by_contra hn
      exact hi (ite_eq_right hn)
  have hprod : largePartProduct a (transformMarks (shiftedPhase b) p) =
      ∏ i ∈ S, if a ≤ p.1 i then shiftedPhase b (p.1 i) (p.2 i) else 1 := by
    unfold largePartProduct
    simp only [transformMarks, exp_principalAngle]
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro i hi
    by_contra hn
    exact hi (ite_eq_right fun h => hn ((hS i).mpr (hδa.trans_le h)))
  change Circle.exp (∑ᶠ i, if δ < (1 : ℝ) * p.1 i then (p.2 i : ℝ) else 0) = _
  simp only [one_mul]
  rw [hsum, htsum, hprod,
    Finset.mul_sum, exp_sum_finset, exp_sum_finset, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : a ≤ p.1 i
  · simp [h, shiftedPhase]
  · rw [ite_eq_right h, mul_one]
    exact hsmall i ⟨hδ.trans ((hS i).mp hi), lt_of_not_ge h⟩

/-- The retained marks absorb the linear phase. The omitted part mass tends
to its full value along the same cutoffs as the compensated sum. -/
private theorem compensated_phase_eq (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (μ : Measure MarkedPart) (Q : MarkedPartition → ℝ) {a b : ℝ} (ha : 0 < a)
    (hQ : IsCompensatedPartitionSum μ 1 κ Q)
    (hsmall : ∀ᵐ p ∂(markedPartitionLaw 1 κ : Measure MarkedPartition), ∀ i : ℕ,
      p.1 i ∈ Ioo 0 a → Circle.exp (p.2 i : ℝ) = Circle.exp (b * p.1 i)) :
    ∃ γ : Circle, ∀ᵐ p ∂(markedPartitionLaw 1 κ : Measure MarkedPartition),
      Circle.exp (Q p) = γ * largePartProduct a (transformMarks (shiftedPhase b) p) := by
  obtain ⟨δ, hδ, hδ0, hp⟩ := compensated_subsequence μ κ Q hQ
  let c (n : ℕ) := Circle.exp (-(angleCentre (μ.restrict (markStrip (δ n)))))
  obtain ⟨d, φ, hφ, hd⟩ := CompactSpace.tendsto_subseq c
  refine ⟨d * Circle.exp b, ?_⟩
  filter_upwards [hp, hsmall, ae_partition_parts 1 κ] with p hp hsmall hparts
  have hmass : Tendsto (fun n => ∑' i, if δ (φ n) < p.1 i then p.1 i else 0) atTop (𝓝 1) := by
    rw [← hparts.2]
    refine tendsto_tsum_of_dominated_convergence
      (summable_parts p.1 (fun i => (hparts.1 i).1.le)) (fun i => ?_) ?_
    · apply tendsto_const_nhds.congr'
      filter_upwards [(hδ0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (hparts.1 i).1)] with n hn
      exact (ite_eq_left hn).symm
    · exact Eventually.of_forall fun n i => by
        split_ifs <;> simp [Real.norm_of_nonneg (hparts.1 i).1.le, (hparts.1 i).1.le]
  have hl := Circle.exp.continuous.continuousAt.tendsto.comp (hp.comp hφ.tendsto_atTop)
  have hright : Tendsto (fun n => c (φ n) *
      Circle.exp (b * ∑' i, if δ (φ n) < p.1 i then p.1 i else 0) *
        largePartProduct a (transformMarks (shiftedPhase b) p)) atTop
      (𝓝 ((d * Circle.exp b) * largePartProduct a (transformMarks (shiftedPhase b) p))) := by
    simpa only [mul_one, Function.comp_def] using (hd.mul (Circle.exp.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hmass))).mul tendsto_const_nhds
  refine tendsto_nhds_unique hl (hright.congr' ?_)
  filter_upwards [(hδ0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds ha)] with n hn
  change _ = Circle.exp (centredAngleSum μ 1 (δ (φ n)) p)
  change _ = Circle.exp (truncatedAngleSum 1 (δ (φ n)) p - angleCentre (μ.restrict (markStrip (δ (φ n)))))
  rw [sub_eq_add_neg, Circle.exp_add,
    exp_truncated_eq (hδ _) hn p hsmall]
  simp [c, mul_comm, mul_left_comm]

private theorem rotatedNoiseLaw_of_dirac (γ z d : Circle)
    (J : ProbabilityMeasure Circle) (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
    (Q : MarkedPartition → ℝ) (hJ : (J : Measure Circle) = Measure.dirac z)
    {f : MarkedPartition → Circle} (hf : Measurable f)
    (h : ∀ᵐ p ∂(markedPartitionLaw 1 κ : Measure MarkedPartition), Circle.exp (Q p) = d * f p) :
    (rotatedNoiseLaw γ J κ Q : Measure Circle) =
      (markedPartitionLaw 1 κ : Measure MarkedPartition).map (fun p => (γ * z * d) * f p) := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  change ((J : Measure Circle).prod ν).map (fun p => γ * p.1 * Circle.exp (Q p.2)) = _
  have he : ∀ᵐ p ∂(J : Measure Circle).prod ν, Circle.exp (Q p.2) = d * f p.2 :=
    Measure.quasiMeasurePreserving_snd.ae h
  rw [Measure.map_congr (he.mono (fun p hp => by rw [hp])), hJ,
    Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  simp [Function.comp_def, mul_assoc, ν]

open private restrict_compProd_fst from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel

private theorem sigmaFinite_sizeIntensity : SigmaFinite sizeIntensity := by
  let V : Measure PartSize := (volume : Measure ℝ).comap Subtype.val
  have he : MeasurableEmbedding (Subtype.val : PartSize → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioc
  haveI : IsFiniteMeasure V := ⟨by
    rw [show V = (volume : Measure ℝ).comap Subtype.val from rfl, he.comap_apply,
      Set.image_univ, Subtype.range_coe]
    simp⟩
  change SigmaFinite (V.withDensity _)
  exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

private def cutoffPhase (a x : ℝ) (θ : Angle) : Circle :=
  if a ≤ x then Circle.exp (θ : ℝ) else 1

private theorem measurable_cutoffPhase (a : ℝ) :
    Measurable (fun p : ℝ × Angle => cutoffPhase a p.1 p.2) :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) (by fun_prop) measurable_const

private theorem cutoff_hasFiniteEnergy (η : Kernel PartSize Angle) [IsMarkovKernel η]
    {a : ℝ} (ha : 0 < a)
    (hη : ∀ x : PartSize, (x : ℝ) < a → η x = Measure.dirac (principalAngle 1)) :
    IsNoiseIntensity (sizeIntensity ⊗ₘ η) := by
  letI := sigmaFinite_sizeIntensity
  refine ⟨Measure.fst_compProd _ _, ?_⟩
  let A : Set PartSize := sizeStrip (a / 2)
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_subtype_coe
  letI : IsFiniteMeasure (sizeIntensity.restrict A) := finite_sizeStrip (by positivity : 0 < a / 2)
  have hθ (θ : Angle) : (θ : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    have h := abs_le.mpr θ.property
    nlinarith [sq_abs (θ : ℝ), mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg Real.pi_pos.le (abs_nonneg (θ : ℝ)))]
  unfold NoiseDataSpec.angleEnergy
  rw [Measure.lintegral_compProd (by fun_prop)]
  calc
    _ ≤ ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (Real.pi ^ 2)) x ∂sizeIntensity := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        calc
          _ ≤ ∫⁻ _ : Angle, ENNReal.ofReal (Real.pi ^ 2) ∂η x :=
            lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hθ θ)
          _ = _ := by simp
      · have hxa : (x : ℝ) < a := by
          have : ¬ a / 2 < (x : ℝ) := hx
          linarith
        rw [indicator_of_notMem hx]
        change (∫⁻ θ, ENNReal.ofReal ((θ : ℝ) ^ 2) ∂η x) ≤ 0
        rw [hη x hxa, lintegral_dirac']
        · simp [principalAngle]
        · fun_prop
    _ < ∞ := by
      rw [lintegral_indicator hA, lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem rotate_map_measure (v : Circle) (ρ : ProbabilityMeasure Circle) :
    (rotateLaw v ρ : Measure Circle) = (ρ : Measure Circle).map (fun z => v * z) := rfl

/-- Every rotated law from a positive size cutoff belongs to the noise class. -/
theorem largePartLaw_mem_circleNoise {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (γ : Circle) (K : Kernel PartSize Circle) [IsMarkovKernel K] :
    rotateLaw γ (largePartLaw a K) ∈ circleNoise := by
  let κ := K.map principalAngle
  letI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map K principalAngle_measurable
  let f := cutoffPhase a
  let hf := measurable_cutoffPhase a
  letI := phaseKernel_markov κ hf
  let η := (phaseKernel κ f).map principalAngle
  letI : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ principalAngle_measurable
  have hη (x : PartSize) :
      η x = (κ x).map (fun θ => principalAngle (f x θ)) := by
    dsimp only [η]
    have hx : Measurable (f (x : ℝ)) := hf.comp (measurable_prodMk_left (x := (x : ℝ)))
    rw [Kernel.map_apply _ principalAngle_measurable, phaseKernel_apply κ hf,
      Measure.map_map principalAngle_measurable hx]
    rfl
  have hzero (x : PartSize) (hx : (x : ℝ) < a) : η x = Measure.dirac (principalAngle 1) := by
    rw [hη]
    simp [f, cutoffPhase, hx.not_ge, Measure.map_const]
  let μ := sizeIntensity ⊗ₘ η
  letI := sigmaFinite_sizeIntensity
  have hμ : IsNoiseIntensity μ := cutoff_hasFiniteEnergy η ha hzero
  have hdis : IsNoiseDisintegration μ η := fun _ _ =>
    restrict_compProd_fst η (measurableSet_lt measurable_const measurable_subtype_coe)
  obtain ⟨Q, hQ⟩ := Compensation.compensatedSum μ η hμ hdis 1 (by norm_num) le_rfl
  have hsmall := ae_linear_on_partition η (a := a) (b := 0) (by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx => by
      have hvalid : x ∈ Ioc 0 1 := ⟨hx.1, hx.2.le.trans ha₁⟩
      rw [LinearMarksSpec.angleLawAt, dite_eq_left hvalid, hzero ⟨x, hvalid⟩ hx.2,
        Measure.map_dirac' (by fun_prop)]
      simp [exp_principalAngle])
  obtain ⟨d, hd⟩ := compensated_phase_eq η μ Q ha hQ hsmall
  have hadj (p : MarkedPartition) :
      largePartProduct a (transformMarks (shiftedPhase 0) p) = largePartProduct a p := by
    simp [largePartProduct, transformMarks, exp_principalAngle, shiftedPhase]
  have hfold (p : MarkedPartition) :
      largePartProduct a (transformMarks f p) = largePartProduct a p := by
    unfold largePartProduct
    congr 1
    funext i
    by_cases hi : a ≤ p.1 i <;> simp [transformMarks, exp_principalAngle, f, cutoffPhase, hi]
  let J : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩
  have hJ : IsJumpLaw 0 J := by
    intro b
    simp [J, NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, NoiseDataSpec.jumpExponent]
  apply noiseRepresentationMemCircleNoise
  refine ⟨μ, 0, γ * d⁻¹, η, inferInstance, Q, J, hμ, hdis, hQ, hJ, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [rotatedNoiseLaw_of_dirac _ 1 d _ _ _ rfl (measurable_largePartProduct ha)
    (hd.mono fun p h => (hadj p) ▸ h), rotate_map_measure]
  change ((markedPartitionLaw 1 κ : Measure MarkedPartition).map (largePartProduct a)).map
    (fun z => γ * z) = _
  have hγ : γ * d⁻¹ * 1 * d = γ := by simp [mul_assoc]
  rw [hγ, Measure.map_map (by fun_prop) (measurable_largePartProduct ha),
    ← map_markedPartition κ η hf hη, Measure.map_map
      ((measurable_largePartProduct ha).const_mul γ) (measurable_transformMarks hf)]
  congr 1
  funext p
  exact congrArg (γ * ·) (hfold p).symm

theorem progressions : progressionsStatement := by
  intro F k ρ hF hk hno hs
  let a : ℝ := 1 / (k : ℝ)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < k)).mpr (by linarith)
  constructor
  · intro hρ
    obtain ⟨μ, B, γ, κ, hκ, Q, J, hμ, hdis, hQ, hJ, rfl⟩ :=
      circleNoiseRepresentation ρ hρ (trivialStabilizer hF hno hs)
    obtain ⟨z, hz⟩ := PairSupport.jumpConstant F k γ κ μ Q B J hF hk hno hQ hJ hs
    have hp := PairSupport.pairConstant F k γ κ μ Q J hF hk hno hμ hdis hQ hs
    have hc : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 0 a), LinearMarksSpec.IsConstantPairMark κ s := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hp ⊢
      filter_upwards [hp] with s h hs
      obtain ⟨v, hv⟩ := h hs
      exact constantPairMark κ s hs.1 v hv
    obtain ⟨b, hb⟩ := linearMarks a ha ha₁ μ κ hμ hdis hc
    obtain ⟨d, hd⟩ := compensated_phase_eq κ μ Q ha hQ (ae_linear_on_partition κ hb)
    let hf := measurable_shiftedPhase b
    letI := phaseKernel_markov κ hf
    refine ⟨γ * z * d, phaseKernel κ (shiftedPhase b), inferInstance, ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    rw [rotatedNoiseLaw_of_dirac γ z d J κ Q hz
      ((measurable_largePartProduct ha).comp (measurable_transformMarks hf)) hd,
      rotate_map_measure, largePartLaw_transform κ ha hf,
      Measure.map_map (by fun_prop) ((measurable_largePartProduct ha).comp
        (measurable_transformMarks hf))]
    rfl
  · rintro ⟨γ, K, hK, rfl⟩
    exact largePartLaw_mem_circleNoise ha ha₁ γ K

end
end ComplexShiftLimits
