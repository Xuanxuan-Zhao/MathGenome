import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SmallPartMoments
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction

namespace ComplexShiftLimits

open SmallPartMomentsSpec

noncomputable section

private theorem smallAngles_ne_zero {K : PartSize → Circle} {δ : ℝ} {u : Angle}
    (hu : u ∈ smallAngles K δ) : (u : ℝ) ≠ 0 := by
  classical
  unfold smallAngles at hu
  split at hu
  · rename_i h
    exact (h.mem_toFinset.mp hu).2
  · simp at hu

private theorem poissonExpIntegral (r : ℝ≥0) (w : ℂ) :
    (∫ c : ℕ, Complex.exp (w * ((c : ℂ) - (r : ℝ))) ∂poissonMeasure r) =
      Complex.exp ((r : ℝ) * (Complex.exp w - 1 - w)) := by
  rw [integral_poissonMeasure r]
  have h (n : ℕ) :
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) •
          Complex.exp (w * ((n : ℂ) - (r : ℝ))) =
        Complex.exp (-(r : ℂ) - w * (r : ℝ)) *
          (((r : ℂ) * Complex.exp w) ^ n / n.factorial) := by
    rw [Complex.real_smul]
    push_cast
    rw [mul_pow, ← Complex.exp_nat_mul, Complex.exp_sub,
      mul_sub, div_eq_mul_inv]
    have he : Complex.exp (w * n - w * (r : ℝ)) =
        Complex.exp (w * n) * Complex.exp (-(w * (r : ℝ))) := by
      rw [sub_eq_add_neg, Complex.exp_add]
    rw [he, Complex.exp_neg (w * (r : ℝ)), mul_comm (n : ℂ) w]
    ring
  simp_rw [h, tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
  congr 1
  ring

open private jumpExponent_finsetSum jumpExponent_atom jumpIntegrand_eq_tail
  exponentialTail_entire continuousJumpExponent from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw

theorem smallPoissonMGFFormula : smallPoissonMGFStatement := by
  intro K δ z
  classical
  change smallPoissonMGF K δ z = Complex.exp (jumpExponent (smallEnergy K δ) z)
  rw [smallPoissonMGF, smallPoisson, smallEnergy]
  rw [jumpExponent_finsetSum]
  let f (u : smallAngles K δ) (n : ℕ) : ℂ :=
    Complex.exp ((z * ((u : Angle) : ℝ)) * ((n : ℂ) - (smallRate K δ u : ℝ)))
  have h (c : smallAngles K δ → ℕ) :
      Complex.exp (z * (smallPoissonSum K δ c : ℂ)) = ∏ u, f u (c u) := by
    simp [smallPoissonSum, f, Finset.mul_sum, Complex.exp_sum, mul_assoc]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod f, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro u _
  simp only [f]
  rw [poissonExpIntegral, jumpExponent_atom]
  congr 1
  rw [show jumpIntegrand z (u : Angle) = _ from
    ite_eq_right (smallAngles_ne_zero u.property)]
  change (↑(smallRate K δ u : ℝ) : ℂ) *
      (Complex.exp (z * ((u : Angle) : ℝ)) - 1 - z * ((u : Angle) : ℝ)) =
    (↑((smallRate K δ u : ℝ) * ((u : Angle) : ℝ) ^ 2) : ℂ) *
      ((Complex.exp (z * ((u : Angle) : ℝ)) - 1 - z * ((u : Angle) : ℝ)) /
        (↑((u : Angle) : ℝ) : ℂ) ^ 2)
  push_cast
  have hu : (((u : Angle) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (smallAngles_ne_zero u.property)
  field_simp

private instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_Icc (α := ℝ))

private theorem continuousJumpIntegrandJoint :
    Continuous (fun p : ℂ × Angle => jumpIntegrand p.1 p.2) := by
  simp_rw [jumpIntegrand_eq_tail]
  exact (continuous_fst.pow 2).mul
    (exponentialTail_entire.continuous.comp (by fun_prop))

private theorem continuousJumpExponentJoint :
    Continuous (fun p : JumpMeasure × ℂ => jumpExponent p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let f (z : ℂ) : Angle →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨jumpIntegrand z, continuousJumpIntegrand z⟩
  have hf : ContinuousAt f p.2 := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    exact Continuous.tendstoUniformly _ continuousJumpIntegrandJoint _
  have hmass : Tendsto (fun q : JumpMeasure × ℂ => (q.1 : Measure Angle).real univ)
      (𝓝 p) (𝓝 ((p.1 : Measure Angle).real univ)) := by
    have h : Continuous (fun B : JumpMeasure => ∫ _ : Angle, (1 : ℝ) ∂(B : Measure Angle)) :=
      FiniteMeasure.continuous_integral_boundedContinuousFunction (1 : Angle →ᵇ ℝ)
    simpa [ContinuousAt, Function.comp_def] using
      ((h.comp (continuous_fst : Continuous (Prod.fst : JumpMeasure × ℂ → JumpMeasure))).continuousAt (x := p))
  have hdiff : Tendsto (fun q : JumpMeasure × ℂ =>
      jumpExponent q.1 q.2 - jumpExponent q.1 p.2) (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun q : JumpMeasure × ℂ =>
      ‖f q.2 - f p.2‖ * (q.1 : Measure Angle).real univ)
    · intro q
      change ‖(∫ θ, f q.2 θ ∂(q.1 : Measure Angle)) -
          ∫ θ, f p.2 θ ∂(q.1 : Measure Angle)‖ ≤ _
      rw [← integral_sub ((f q.2).integrable (q.1 : Measure Angle)) ((f p.2).integrable (q.1 : Measure Angle))]
      apply norm_integral_le_of_norm_le_const
      exact ae_of_all _ (fun θ => (f q.2 - f p.2).norm_coe_le_norm θ)
    · simpa using (((hf.tendsto.comp continuous_snd.continuousAt).sub
        (tendsto_const_nhds : Tendsto (fun _ : JumpMeasure × ℂ => f p.2) (𝓝 p) (𝓝 (f p.2)))).norm.mul hmass)
  have hfix : Tendsto (fun q : JumpMeasure × ℂ => jumpExponent q.1 p.2)
      (𝓝 p) (𝓝 (jumpExponent p.1 p.2)) :=
    ((continuousJumpExponent p.2).comp continuous_fst).continuousAt
  simpa [ContinuousAt] using hdiff.add hfix

private theorem tendstoUniformlyOn_of_continuousFamily
    {F : JumpMeasure → ℂ → ℂ} (hF : Continuous (Function.uncurry F))
    {B : JumpMeasure} {D : ℕ → JumpMeasure} (hD : Tendsto D atTop (𝓝 B))
    {C : Set ℂ} (hC : IsCompact C) :
    TendstoUniformlyOn (fun j => F (D j)) (F B) atTop C := by
  intro U hU
  obtain ⟨V, hV, hclose⟩ :=
    hC.mem_uniformity_of_prod (s := univ) (q := B) hF.continuousOn
      (mem_univ B) (symm_le_uniformity hU)
  rw [nhdsWithin_univ] at hV
  filter_upwards [hD hV] with j hj
  exact hclose _ hj

theorem smallPoissonLogMGFLimit : smallPoissonLogMGFLimitStatement := by
  intro K δ B _ hB C hC
  exact tendstoUniformlyOn_of_continuousFamily (F := jumpExponent) continuousJumpExponentJoint hB hC

theorem smallPoissonMGFLimit : smallPoissonMGFLimitStatement := by
  intro K δ B _ hB C hC
  have hformula := smallPoissonMGFFormula
  unfold smallPoissonMGFStatement at hformula
  have he : (fun j z => smallPoissonMGF (K j) (δ j) z) =
      (fun j z => Complex.exp (jumpExponent (smallEnergy (K j) (δ j)) z)) :=
    funext fun j => funext (hformula (K j) (δ j))
  rw [he]
  exact tendstoUniformlyOn_of_continuousFamily (F := fun B z => Complex.exp (jumpExponent B z))
    (Complex.continuous_exp.comp continuousJumpExponentJoint) hB hC

open NoiseSpec (IsIntervalStepMark)
open NoiseDataSpec (principalAngle sizeIntensity stepMarkMeasure)

private theorem principalAngle_one_coe : (principalAngle 1 : ℝ) = 0 := by
  simp [NoiseDataSpec.principalAngle]

private theorem smallMark_step {K : PartSize → Circle} (hK : IsIntervalStepMark K) (δ : ℝ) :
    IsIntervalStepMark (smallMark K δ) := by
  classical
  obtain ⟨cuts, hc⟩ := hK.1
  refine ⟨⟨insert δ cuts, ?_⟩, ?_⟩
  · intro x y h
    have he : (x : ℝ) ≤ δ ↔ (y : ℝ) ≤ δ := by
      simpa only [not_lt] using (h δ (Finset.mem_insert_self _ _)).2.not
    by_cases hx : (x : ℝ) ≤ δ
    · simp only [smallMark, ite_eq_left hx, ite_eq_left (he.mp hx)]
      exact hc x y fun t ht => h t (Finset.mem_insert_of_mem ht)
    · simp [smallMark, hx, mt he.mpr hx]
  · obtain ⟨ε, hε, hzero⟩ := hK.2
    exact ⟨ε, hε, fun x hx => by simp [smallMark, hzero x hx]⟩

private theorem measurableStepMark {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Measurable K := by
  have h := (measurableExtendMark hK).comp
    (measurable_subtype_coe : Measurable (Subtype.val : PartSize → ℝ))
  convert h using 1
  funext x
  simp [NoiseSpec.extendMark, x.property]

private theorem measurablePrincipalAngle : Measurable principalAngle :=
  (Complex.measurable_arg.comp measurable_subtype_coe).subtype_mk

private theorem finiteStepRange {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    (range K).Finite := by
  classical
  obtain ⟨cuts, hc⟩ := hK.1
  let code (x : PartSize) (t : cuts) : Bool × Bool :=
    (decide ((x : ℝ) < (t : ℝ)), decide ((t : ℝ) < (x : ℝ)))
  let read (c : cuts → Bool × Bool) : Circle :=
    if h : ∃ x, code x = c then K h.choose else 1
  refine (Set.finite_range read).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨code x, ?_⟩
  have h : ∃ y, code y = code x := ⟨x, rfl⟩
  rw [show read (code x) = K h.choose from dite_eq_left h]
  apply hc
  intro t ht
  have he := congrFun h.choose_spec (⟨t, ht⟩ : cuts)
  exact ⟨by simpa [code] using congrArg Prod.fst he,
    by simpa [code] using congrArg Prod.snd he⟩

private theorem mem_smallAngles {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    (δ : ℝ) (u : Angle) :
    u ∈ smallAngles K δ ↔ u ∈ range (principalAngle ∘ smallMark K δ) ∧ (u : ℝ) ≠ 0 := by
  classical
  have h : (range (principalAngle ∘ smallMark K δ) ∩ {u | (u : ℝ) ≠ 0}).Finite :=
    (by rw [range_comp]; exact (finiteStepRange (smallMark_step hK δ)).image _
      : (range (principalAngle ∘ smallMark K δ)).Finite).subset inter_subset_left
  rw [smallAngles, dite_eq_left h, h.mem_toFinset]
  rfl

private theorem sizeIntensity_strip_lt_top {ε : ℝ} (hε : 0 < ε) :
    sizeIntensity {x | ε < (x : ℝ)} < ∞ := by
  let V := (volume : Measure ℝ).comap (Subtype.val : PartSize → ℝ)
  have hme : MeasurableEmbedding (Subtype.val : PartSize → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have hv : V univ < ∞ := by
    rw [show V univ = (volume : Measure ℝ) (Ioc 0 1) by
      dsimp only [V]
      rw [Measure.comap_apply _ hme.injective hme.measurableSet_image' _ MeasurableSet.univ,
        image_univ, Subtype.range_coe]]
    simp
  have hs : MeasurableSet {x : PartSize | ε < (x : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  change (V.withDensity _ ) _ < ∞
  rw [withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _ in {x : PartSize | ε < (x : ℝ)}, ENNReal.ofReal ε⁻¹ ∂V := by
      apply setLIntegral_mono' hs
      intro x hx
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hε (le_of_lt hx))
    _ < ∞ := by
      rw [lintegral_const]
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (subset_univ _)).trans_lt hv

private theorem smallRate_coe {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {δ : ℝ} {u : Angle} (hu : (u : ℝ) ≠ 0) :
    (smallRate K δ u : ℝ≥0∞) = sizeIntensity {x | principalAngle (smallMark K δ x) = u} := by
  obtain ⟨ε, hε, hzero⟩ := (smallMark_step hK δ).2
  have hsub : {x | principalAngle (smallMark K δ x) = u} ⊆ {x | ε < (x : ℝ)} := by
    intro x hx
    by_contra! h
    have he : principalAngle 1 = u := (congrArg principalAngle (hzero x (le_of_not_gt h))).symm.trans hx
    exact hu (by rw [← he, principalAngle_one_coe])
  exact ENNReal.coe_toNNReal (ne_of_lt ((measure_mono hsub).trans_lt (sizeIntensity_strip_lt_top hε)))

set_option backward.isDefEq.respectTransparency false in
theorem smallEnergyMarginal : smallEnergyStatement := by
  intro K hK δ
  classical
  let F (x : PartSize) : Angle := principalAngle (smallMark K δ x)
  have hF : Measurable F := measurablePrincipalAngle.comp (measurableStepMark (smallMark_step hK δ))
  let H (x : PartSize) : NoiseDataSpec.MarkedPart := (x, principalAngle (K x))
  have hH : Measurable H := measurable_id.prodMk
    (measurablePrincipalAngle.comp (measurableStepMark hK))
  let U : Set PartSize := {x | (x : ℝ) ≤ δ}
  have hU : MeasurableSet U := measurableSet_le measurable_subtype_coe measurable_const
  ext A hA
  rw [Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA)]
  rw [← lintegral_indicator (measurable_snd hA)]
  have hm : Measurable ((Prod.snd ⁻¹' A).indicator
      (fun u : NoiseDataSpec.MarkedPart => ENNReal.ofReal ((u.2 : ℝ) ^ 2))) :=
    (Measurable.ennreal_ofReal ((measurable_subtype_coe.comp measurable_snd).pow_const 2)).indicator
      (measurable_snd hA)
  change _ = ∫⁻ u, _ ∂(sizeIntensity.map H).restrict (Prod.fst ⁻¹' U)
  rw [Measure.restrict_map hH (hU.preimage measurable_fst), lintegral_map hm hH]
  change _ = ∫⁻ x in U, _ ∂sizeIntensity
  rw [← lintegral_indicator hU]
  have he (x : PartSize) :
      U.indicator (((Prod.snd ⁻¹' A).indicator
        (fun u : NoiseDataSpec.MarkedPart => ENNReal.ofReal ((u.2 : ℝ) ^ 2))) ∘ H) x =
      ∑ u : smallAngles K δ,
        ({x | F x = (u : Angle)} : Set PartSize).indicator
          (fun _ => A.indicator (fun θ : Angle => ENNReal.ofReal ((θ : ℝ) ^ 2)) u) x := by
    have hvalue : U.indicator (((Prod.snd ⁻¹' A).indicator
        (fun u : NoiseDataSpec.MarkedPart => ENNReal.ofReal ((u.2 : ℝ) ^ 2))) ∘ H) x =
        A.indicator (fun θ : Angle => ENNReal.ofReal ((θ : ℝ) ^ 2)) (F x) := by
      by_cases hx : x ∈ U
      · simp [Set.indicator_of_mem hx, F, H, smallMark, show (x : ℝ) ≤ δ from hx,
          Set.indicator_apply]
      · simp [Set.indicator_of_notMem hx, F, H, smallMark, show ¬ (x : ℝ) ≤ δ from hx,
          Set.indicator_apply, principalAngle_one_coe]
    rw [hvalue]
    by_cases hx : (F x : ℝ) = 0
    · have hn (u : smallAngles K δ) : F x ≠ (u : Angle) :=
        fun h => smallAngles_ne_zero u.property (h ▸ hx)
      simp [Set.indicator_apply, hx, hn]
    · let u : smallAngles K δ := ⟨F x, (mem_smallAngles hK δ _).2 ⟨⟨x, rfl⟩, hx⟩⟩
      rw [Finset.sum_eq_single u]
      · simp [u]
      · intro v _ hv
        have hn : F x ≠ (v : Angle) := fun h => hv (Subtype.ext h.symm)
        simp [Set.indicator_apply, hn]
      · simp
  simp only [Function.comp_def] at he
  rw [lintegral_congr he]
  rw [lintegral_finsetSum]
  · unfold smallEnergy
    simp only [FiniteMeasure.toMeasure_sum, Measure.finsetSum_apply, FiniteMeasure.toMeasure_smul,
      Measure.smul_apply]
    apply Finset.sum_congr rfl
    intro u _
    change (((smallRate K δ u * ⟨((u : Angle) : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ≥0∞) *
        Measure.dirac (u : Angle) A) = ∫⁻ a, (F ⁻¹' {(u : Angle)}).indicator
          (fun _ => A.indicator (fun θ : Angle => ENNReal.ofReal ((θ : ℝ) ^ 2)) u) a ∂sizeIntensity
    rw [lintegral_indicator (hF (measurableSet_singleton (u : Angle))),
      lintegral_const, Measure.restrict_apply_univ]
    rw [Measure.dirac_apply' _ hA]
    erw [ENNReal.coe_mul, smallRate_coe hK (smallAngles_ne_zero u.property)]
    let a : ℝ≥0 := ⟨((u : Angle) : ℝ) ^ 2, sq_nonneg _⟩
    have hcoeff : (a : ℝ≥0∞) =
        ENNReal.ofReal (((u : Angle) : ℝ) ^ 2) := ENNReal.ofReal_coe_nnreal.symm
    change sizeIntensity {x | principalAngle (smallMark K δ x) = (u : Angle)} *
      (a : ℝ≥0∞) * _ = _
    rw [hcoeff]
    by_cases hu : (u : Angle) ∈ A <;>
      simp [hu, mul_comm, F, preimage]
  · intro u _
    exact measurable_const.indicator (hF (measurableSet_singleton (u : Angle)))

private theorem poissonDescFactorial (r : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ => (n.descFactorial k : ℝ)) (poissonMeasure r) ∧
      (∫ n : ℕ, (n.descFactorial k : ℝ) ∂poissonMeasure r) = (r : ℝ) ^ k := by
  let a (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * n.descFactorial k
  have hzero (n : ℕ) (hn : n < k) : a n = 0 := by
    simp [a, Nat.descFactorial_eq_zero_iff_lt.mpr hn]
  have htail (n : ℕ) : a (n + k) =
      (r : ℝ) ^ k * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) := by
    have hfac : (n.factorial : ℝ) * ((n + k).descFactorial k : ℝ) =
        ((n + k).factorial : ℝ) := by
      exact_mod_cast (show n.factorial * (n + k).descFactorial k = (n + k).factorial by
        simpa using Nat.factorial_mul_descFactorial (n := n + k) (k := k) (by omega))
    dsimp only [a]
    rw [← hfac, pow_add]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hd : ((n + k).descFactorial k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ n + k)).ne'
    field_simp
  have hsum : HasSum (fun n => a (n + k)) ((r : ℝ) ^ k) := by
    simp_rw [htail]
    simpa using (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ k)
  have ha := (summable_nat_add_iff k).mp hsum.summable
  refine ⟨?_, ?_⟩
  · rw [integrable_poissonMeasure_iff]
    simpa [a, Real.norm_eq_abs] using ha
  · rw [integral_poissonMeasure]
    change ∑' n, a n = _
    rw [← ha.sum_add_tsum_nat_add k, hsum.tsum_eq]
    have hz : ∑ n ∈ Finset.range k, a n = 0 :=
      Finset.sum_eq_zero fun n hn => hzero n (Finset.mem_range.mp hn)
    rw [hz, zero_add]


open ShiftLimits.StickIntensitySpec (simplexIntensity)
open ShiftLimits.StickLawSpec (tupleSum)
open ShiftLimits.ListsSpec (LengthSequence)
open private lintegral_pi_prod tsum_one_binEmbeddings
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws

private theorem simplex_rectangle {n : ℕ} (A : Fin n → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i))
    (hs : ∀ x ∈ univ.pi A, (∀ i, 0 < x i) ∧ ∑ i, x i < 1) :
    simplexIntensity 0 n (univ.pi A) =
      ∏ i, ∫⁻ t in A i, (ENNReal.ofReal t)⁻¹ := by
  classical
  let f (i : Fin n) (x : ℝ) := (A i).indicator (fun t => (ENNReal.ofReal t)⁻¹) x
  have hf : ∀ i, Measurable (f i) :=
    fun i => measurable_id.ennreal_ofReal.inv.indicator (hA i)
  rw [simplexIntensity, withDensity_apply _ (MeasurableSet.univ_pi hA),
    ← lintegral_indicator (MeasurableSet.univ_pi hA)]
  have he (x : Fin n → ℝ) :
      (univ.pi A).indicator
        (fun x => if (∀ i, 0 < x i) ∧ ∑ i, x i < 1
          then ∏ i, (ENNReal.ofReal (x i))⁻¹ else 0) x = ∏ i, f i (x i) := by
    by_cases hx : x ∈ univ.pi A
    · rw [indicator_of_mem hx, ite_eq_left (hs x hx)]
      exact Finset.prod_congr rfl fun i _ => by simp [f, indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ A i := by simpa using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [he, volume_pi]
  rw [lintegral_pi_prod n _ _ hf]
  simp only [f, lintegral_indicator (hA _)]

private def angularCell {K : PartSize → Circle} {δ : ℝ}
    (u : smallAngles K δ) : Set ℝ :=
  {x | principalAngle (NoiseSpec.extendMark (smallMark K δ) x) = (u : Angle)}

private theorem angularCell_mem {K : PartSize → Circle} {δ : ℝ}
    (u : smallAngles K δ) {x : ℝ} (hx : x ∈ angularCell u) :
    x ∈ Ioc 0 1 ∧ x ≤ δ := by
  change principalAngle (NoiseSpec.extendMark (smallMark K δ) x) = (u : Angle) at hx
  unfold NoiseSpec.extendMark at hx
  have hn : principalAngle 1 ≠ (u : Angle) := by
    intro h
    exact smallAngles_ne_zero u.property (by rw [← h, principalAngle_one_coe])
  split at hx
  · rename_i hx'
    refine ⟨hx', ?_⟩
    by_contra h
    exact hn (by simpa [smallMark, h] using hx)
  · exact (hn hx).elim

private theorem measurableAngularCell {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {δ : ℝ} (u : smallAngles K δ) : MeasurableSet (angularCell u) :=
  (measurablePrincipalAngle.comp (measurableExtendMark (smallMark_step hK δ)))
    (measurableSet_singleton _)

private theorem smallRate_eq_setLIntegral {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {δ : ℝ} (u : smallAngles K δ) {s : ℝ} (hs : 0 < s) :
    (smallRate K δ u : ℝ≥0∞) =
      ∫⁻ x in (fun x => s * x) ⁻¹' angularCell u, (ENNReal.ofReal x)⁻¹ := by
  let F : Set PartSize := {x | principalAngle (smallMark K δ x) = (u : Angle)}
  have hF : MeasurableSet F :=
    (measurablePrincipalAngle.comp (measurableStepMark (smallMark_step hK δ)))
      (measurableSet_singleton _)
  have hA := measurableAngularCell hK u
  have he : (Subtype.val : PartSize → ℝ) '' F = angularCell u := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [F, angularCell, Set.mem_ofPred_eq, NoiseSpec.extendMark, dite_eq_left y.property]
        using hy
    · intro hx
      refine ⟨⟨x, (angularCell_mem u hx).1⟩, ?_, rfl⟩
      simpa only [F, angularCell, Set.mem_ofPred_eq, NoiseSpec.extendMark,
        dite_eq_left (angularCell_mem u hx).1] using hx
  have hbase : (smallRate K δ u : ℝ≥0∞) =
      ∫⁻ x in angularCell u, (ENNReal.ofReal x)⁻¹ := by
    rw [smallRate_coe hK (smallAngles_ne_zero u.property)]
    change sizeIntensity F = _
    change ((volume.comap (Subtype.val : PartSize → ℝ)).withDensity _) F = _
    rw [withDensity_apply _ hF]
    have hinv (x : PartSize) : ENNReal.ofReal ((x : ℝ)⁻¹) = (ENNReal.ofReal (x : ℝ))⁻¹ :=
      ENNReal.ofReal_inv_of_pos x.property.1
    simp_rw [hinv]
    exact (setLIntegral_subtype (μ := volume) measurableSet_Ioc F
      (fun x : ℝ => (ENNReal.ofReal x)⁻¹)).trans (congrArg (fun A => ∫⁻ x in A, (ENNReal.ofReal x)⁻¹) he)
  rw [hbase]
  let g (x : ℝ) := (angularCell u).indicator (fun t => (ENNReal.ofReal t)⁻¹) x
  have hm : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
  rw [← lintegral_indicator hA, ← lintegral_indicator (hA.preimage hm)]
  have hg : Measurable g := measurable_id.ennreal_ofReal.inv.indicator hA
  have heq (x : ℝ) :
      ((fun x => s * x) ⁻¹' angularCell u).indicator (fun t => (ENNReal.ofReal t)⁻¹) x =
        ENNReal.ofReal s * g (s * x) := by
    by_cases hx : s * x ∈ angularCell u
    · have hp : 0 < x := pos_of_mul_pos_right (angularCell_mem u hx).1.1 hs.le
      have hx' : x ∈ (fun x => s * x) ⁻¹' angularCell u := hx
      rw [indicator_of_mem hx', show g (s * x) = _ from indicator_of_mem hx _,
        ENNReal.ofReal_mul hs.le, ENNReal.mul_inv (by simp) (by simp)]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp [hs]) ENNReal.ofReal_ne_top, one_mul]
    · simp [g, hx]
  simp_rw [heq]
  change (∫⁻ x, g x) = ∫⁻ x, ENNReal.ofReal s * (g ∘ (fun x => s * x)) x
  rw [lintegral_const_mul _ (hg.comp hm)]
  simp only [Function.comp_apply]
  rw [← lintegral_map hg hm,
    Real.map_volume_mul_left hs.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hs), ← mul_assoc, ← ENNReal.ofReal_mul hs.le,
    mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]


open ShiftLimits.BinLawsSpec (Slots stickBinCounts mixedFactorial)
open NoiseSpec (poissonDirichletOne)

private theorem measurableStickCounts {r : ℕ} {A : Fin r → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (i : Fin r) :
    Measurable (fun a => stickBinCounts A a i) := by
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro j
  exact measurable_mem.mpr
    ((lp.lipschitzWith_one_eval 1 j).continuous.measurable (hA i))

set_option backward.isDefEq.respectTransparency false in
private theorem stickMixedFactorial {r : ℕ} (A : Fin r → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {ε d : ℝ} (hε : 0 < ε) (hupper : ∀ i, A i ⊆ Ioc ε d)
    (m : Fin r → ℕ) (hm : (∑ i, (m i : ℝ)) * d < 1) :
    (∫⁻ a, (mixedFactorial m (stickBinCounts A a) : ℝ≥0∞)
      ∂(poissonDirichletOne : Measure LengthSequence)) =
        ∏ i, (∫⁻ x in A i, (ENNReal.ofReal x)⁻¹) ^ m i := by
  classical
  let n := Fintype.card (Slots m)
  let t (i : Fin n) := ((Fintype.equivFin (Slots m)).symm i).1
  let R := univ.pi (fun i : Fin n => A (t i))
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun i => hA (t i)
  have hcard : n = ∑ i, m i := by simp [n, Fintype.card_sigma]
  have hnD : (n : ℝ) * d < 1 := by rw [hcard, Nat.cast_sum]; exact hm
  by_cases hn : 0 < n
  · have hp : ∀ a : LengthSequence,
        tupleSum n (fun i => a i) (R.indicator (fun _ => (1 : ℝ≥0∞))) =
          (mixedFactorial m (stickBinCounts A a) : ℝ≥0∞) := by
      intro a
      let S (j : Fin r) := {i | a i ∈ A j}
      have hf (j : Fin r) : (S j).Finite := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((lp.memℓp a).summable_of_one.tendsto_atTop_zero.eventually_lt_const hε)
        exact (finite_lt_nat N).subset fun i hi =>
          lt_of_not_ge fun h => (not_lt_of_ge (hN i h).le) (hupper j hi).1
      have hd : Pairwise (fun i j => Disjoint (S i) (S j)) :=
        fun i j hij => (hdis hij).preimage (fun i => a i)
      change _ = (mixedFactorial m (fun j => (S j).ncard) : ℝ≥0∞)
      rw [← tsum_one_binEmbeddings m S hd hf]
      unfold tupleSum
      apply tsum_congr
      intro e
      by_cases he : ∀ i, e i ∈ S (t i)
      · have hem : (fun i => a (e i)) ∈ R := fun i _ => he i
        rw [Set.indicator_of_mem hem, ite_eq_left he]
      · have hem : (fun i => a (e i)) ∉ R := fun h => he (fun i => h i (mem_univ _))
        rw [Set.indicator_of_notMem hem, ite_eq_right he]
    have hfact := poissonDirichletOneFactorialIntensity n hn (R.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hR)
    change (∫⁻ a, _ ∂(poissonDirichletOne : Measure LengthSequence)) = _ at hfact
    simp_rw [hp] at hfact
    rw [hfact, lintegral_indicator hR, lintegral_const, Measure.restrict_apply_univ, one_mul]
    have hsupport (x : Fin n → ℝ) (hx : x ∈ R) : (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
      have hx' i := hupper (t i) (hx i (mem_univ i))
      exact ⟨fun i => hε.trans (hx' i).1,
        (Finset.sum_le_sum (fun i _ => (hx' i).2)).trans_lt (by simpa using hnD)⟩
    rw [simplex_rectangle _ (fun i => hA (t i)) hsupport]
    let f (i : Fin r) := ∫⁻ x in A i, (ENNReal.ofReal x)⁻¹
    change (∏ i, f (t i)) = ∏ i, f i ^ m i
    rw [← (Fintype.equivFin (Slots m)).prod_comp (fun i => f (t i))]
    simp [t, Fintype.prod_sigma]
  · have hz (i : Fin r) : m i = 0 := by
      have he : (∑ i, m i) = 0 := hcard.symm.trans (by omega)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (m i))).mp he i
        (Finset.mem_univ _)
    simp [mixedFactorial, hz]

private def falling {ι : Type*} [Fintype ι] (m c : ι → ℕ) : ℝ :=
  ∏ i, ((c i).descFactorial (m i) : ℝ)

private def fallingSpan (ι : Type*) [Fintype ι] (k : ℕ) :
    Submodule ℝ ((ι → ℕ) → ℝ) :=
  Submodule.span ℝ {f | ∃ m : ι → ℕ, (∑ i, m i) ≤ k ∧ f = falling m}

private theorem falling_mem {ι : Type*} [Fintype ι] {m : ι → ℕ} {k : ℕ}
    (hm : (∑ i, m i) ≤ k) : falling m ∈ fallingSpan ι k :=
  Submodule.subset_span ⟨m, hm, rfl⟩

private theorem fallingSpan_mono {ι : Type*} [Fintype ι] {j k : ℕ} (h : j ≤ k) :
    fallingSpan ι j ≤ fallingSpan ι k :=
  Submodule.span_mono fun _ ⟨m, hm, hf⟩ => ⟨m, hm.trans h, hf⟩

private theorem coordinate_mul_fallingSpan {ι : Type*} [Fintype ι]
    {k : ℕ} {f : (ι → ℕ) → ℝ} (hf : f ∈ fallingSpan ι k) (i : ι) :
    (fun c => (c i : ℝ) * f c) ∈ fallingSpan ι (k + 1) := by
  classical
  apply Submodule.span_induction (p := fun f _ =>
      (fun c => (c i : ℝ) * f c) ∈ fallingSpan ι (k + 1)) _ _ _ _ hf
  · rintro _ ⟨m, hm, rfl⟩
    let m' := Function.update m i (m i + 1)
    have hi : m' i = m i + 1 := Function.update_self ..
    have hm' : ∑ j, m' j ≤ k + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hm ⊢
      have he : ∑ j ∈ Finset.univ.erase i, m' j = ∑ j ∈ Finset.univ.erase i, m j := by
        exact Finset.sum_congr rfl fun j hj =>
          Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [he, hi]
      omega
    have he : (fun c => (c i : ℝ) * falling m c) =
        falling m' + (m i : ℝ) • falling m := by
      funext c
      have hp : ∏ j ∈ Finset.univ.erase i, ((c j).descFactorial (m' j) : ℝ) =
          ∏ j ∈ Finset.univ.erase i, ((c j).descFactorial (m j) : ℝ) := by
        exact Finset.prod_congr rfl fun j hj => by
          rw [show m' j = m j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, falling]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => ((c j).descFactorial (m' j) : ℝ)) (Finset.mem_univ i),
        hp, hi]
      let P := ∏ j ∈ Finset.univ.erase i, ((c j).descFactorial (m j) : ℝ)
      change (c i : ℝ) * (((c i).descFactorial (m i) : ℝ) * P) =
        ((c i).descFactorial (m i + 1) : ℝ) * P +
          (m i : ℝ) * (((c i).descFactorial (m i) : ℝ) * P)
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_mul_self (c i) (m i))
      push_cast at h
      linear_combination P * h
    rw [he]
    exact add_mem (falling_mem hm') (Submodule.smul_mem _ _ (falling_mem (hm.trans (Nat.le_succ k))))
  · simp only [Pi.zero_apply, mul_zero]
    exact (show (0 : (ι → ℕ) → ℝ) ∈ fallingSpan ι (k + 1) from zero_mem _)
  · intro f g _ _ hf hg
    have he : (fun c => (c i : ℝ) * (f + g) c) =
        (fun c => (c i : ℝ) * f c) + (fun c => (c i : ℝ) * g c) := by
      funext c
      exact mul_add _ _ _
    rw [he]
    exact add_mem hf hg
  · intro b f _ hf
    have he : (fun c => (c i : ℝ) * (b • f) c) =
        b • (fun c => (c i : ℝ) * f c) := by
      ext c
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ hf

private theorem affinePow_mem_fallingSpan {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (q : ℝ) (l : ℕ) :
    (fun c : ι → ℕ => ((∑ i, u i * (c i : ℝ)) - q) ^ l) ∈ fallingSpan ι l := by
  induction l with
  | zero =>
    have h := falling_mem (ι := ι) (m := 0) (k := 0) (by simp)
    have he : falling (0 : ι → ℕ) = fun _ => (1 : ℝ) := by
      funext c
      simp [falling]
    simpa only [pow_zero, he] using h
  | succ l ih =>
    let f (c : ι → ℕ) := ((∑ i, u i * (c i : ℝ)) - q) ^ l
    have he : (fun c : ι → ℕ => ((∑ i, u i * (c i : ℝ)) - q) ^ (l + 1)) =
        (∑ i, u i • (fun c => (c i : ℝ) * f c)) - q • f := by
      funext c
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f, pow_succ']
      simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [he]
    refine sub_mem (Submodule.sum_mem _ fun i _ => ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.smul_mem _ _ (coordinate_mul_fallingSpan ih i)
    · exact fallingSpan_mono (Nat.le_succ l) ih

private theorem integral_eq_on_fallingSpan {X Y ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype ι] (μ : Measure X) (ν : Measure Y)
    (a : X → ι → ℕ) (b : Y → ι → ℕ) {k : ℕ}
    (h : ∀ m : ι → ℕ, ∑ i, m i ≤ k →
      Integrable (falling m ∘ a) μ ∧ Integrable (falling m ∘ b) ν ∧
        (∫ x, falling m (a x) ∂μ) = ∫ y, falling m (b y) ∂ν)
    {f : (ι → ℕ) → ℝ} (hf : f ∈ fallingSpan ι k) :
    (∫ x, f (a x) ∂μ) = ∫ y, f (b y) ∂ν := by
  let S : Submodule ℝ ((ι → ℕ) → ℝ) :=
    { carrier := {g | Integrable (g ∘ a) μ ∧ Integrable (g ∘ b) ν ∧
        (∫ x, g (a x) ∂μ) = ∫ y, g (b y) ∂ν}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg
        obtain ⟨ha, hb, he⟩ := hf
        obtain ⟨ha', hb', he'⟩ := hg
        refine ⟨ha.add ha', hb.add hb', ?_⟩
        change (∫ x, f (a x) + g (a x) ∂μ) = ∫ y, f (b y) + g (b y) ∂ν
        have hA := integral_add ha ha'
        have hB := integral_add hb hb'
        simp only [Function.comp_apply] at hA hB
        rw [hA, hB, he, he']
      smul_mem' := by
        intro r g hg
        obtain ⟨ha, hb, he⟩ := hg
        refine ⟨ha.smul r, hb.smul r, ?_⟩
        change (∫ x, r * g (a x) ∂μ) = ∫ y, r * g (b y) ∂ν
        rw [integral_const_mul, integral_const_mul, he] }
  have hle : fallingSpan ι k ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    exact h m hm
  exact (show f ∈ S from hle hf).2.2

private theorem fallingPoisson {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (m : ι → ℕ) :
    Integrable (falling m) (Measure.pi (fun i => poissonMeasure (r i))) ∧
      (∫ c, falling m c ∂Measure.pi (fun i => poissonMeasure (r i))) =
          ∏ i, (r i : ℝ) ^ m i := by
  constructor
  · exact Integrable.fintype_prod_dep fun i => (poissonDescFactorial (r i) (m i)).1
  · unfold falling
    rw [integral_fintype_prod_eq_prod (fun i (n : ℕ) => (n.descFactorial (m i) : ℝ))]
    exact Finset.prod_congr rfl fun i _ => (poissonDescFactorial (r i) (m i)).2

private theorem fallingStick {r : ℕ} (A : Fin r → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {ε d : ℝ} (hε : 0 < ε) (hupper : ∀ i, A i ⊆ Ioc ε d)
    (m : Fin r → ℕ) (hm : (∑ i, (m i : ℝ)) * d < 1)
    (p : Fin r → ℝ≥0) (hp : ∀ i, ∫⁻ x in A i, (ENNReal.ofReal x)⁻¹ = (p i : ℝ≥0∞)) :
    Integrable (falling m ∘ stickBinCounts A) (poissonDirichletOne : Measure LengthSequence) ∧
      (∫ a, falling m (stickBinCounts A a) ∂(poissonDirichletOne : Measure LengthSequence)) =
        ∏ i, (p i : ℝ) ^ m i := by
  let μ := (poissonDirichletOne : Measure LengthSequence)
  have hn : 0 ≤ᵐ[μ] (falling m ∘ stickBinCounts A) :=
    ae_of_all _ fun a => by
      change 0 ≤ ∏ i : Fin r, ((stickBinCounts A a i).descFactorial (m i) : ℝ)
      exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hmeas : Measurable (falling m ∘ stickBinCounts A) := by
    apply (Measurable.of_discrete : Measurable (falling m)).comp
    exact Measurable.of_eval (measurableStickCounts hA)
  have hcast (a : LengthSequence) : ENNReal.ofReal (falling m (stickBinCounts A a)) =
      (mixedFactorial m (stickBinCounts A a) : ℝ≥0∞) := by
    have h : falling m (stickBinCounts A a) = (mixedFactorial m (stickBinCounts A a) : ℝ) := by
      simp [falling, mixedFactorial]
    simp [h]
  have hfact := stickMixedFactorial A hA hdis hε hupper m hm
  simp_rw [hp] at hfact
  have hli : (∫⁻ a, ENNReal.ofReal ((falling m ∘ stickBinCounts A) a) ∂μ) =
      ((∏ i, p i ^ m i : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Function.comp_apply, hcast, ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow] using hfact
  refine ⟨⟨hmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hli.symm ▸ ENNReal.coe_lt_top)⟩, ?_⟩
  change (∫ a, (falling m ∘ stickBinCounts A) a ∂μ) = _
  rw [integral_eq_lintegral_of_nonneg_ae hn hmeas.aestronglyMeasurable, hli, ENNReal.coe_toReal]
  push_cast
  rfl

private theorem weighted_smallAngles {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {δ : ℝ} (u : Angle)
    (hu : (u : ℝ) ≠ 0 → u ∈ range (principalAngle ∘ smallMark K δ)) :
    (u : ℝ) = ∑ v : smallAngles K δ, if u = (v : Angle) then ((v : Angle) : ℝ) else 0 := by
  classical
  by_cases hzero : (u : ℝ) = 0
  · have hn (v : smallAngles K δ) : u ≠ (v : Angle) := fun h =>
      smallAngles_ne_zero v.property (h ▸ hzero)
    simp [hzero, hn]
  · let v : smallAngles K δ := ⟨u, (mem_smallAngles hK δ u).mpr ⟨hu hzero, hzero⟩⟩
    rw [Finset.sum_eq_single v]
    · simp [v]
    · intro w _ hw
      simp [show u ≠ (w : Angle) from fun h => hw (Subtype.ext h.symm)]
    · simp

set_option backward.isDefEq.respectTransparency false in
private theorem smallCentre_eq {K : PartSize → Circle} (hK : IsIntervalStepMark K) (δ : ℝ) :
    NoiseDataSpec.angleCentre (smallIntensity K δ) =
      ∑ u : smallAngles K δ, ((u : Angle) : ℝ) * (smallRate K δ u : ℝ) := by
  classical
  let H (x : PartSize) : NoiseDataSpec.MarkedPart := (x, principalAngle (K x))
  let U : Set PartSize := {x | (x : ℝ) ≤ δ}
  let F (x : PartSize) := principalAngle (smallMark K δ x)
  have hH : Measurable H := measurable_id.prodMk
    (measurablePrincipalAngle.comp (measurableStepMark hK))
  have hF : Measurable F := measurablePrincipalAngle.comp (measurableStepMark (smallMark_step hK δ))
  have hU : MeasurableSet U := measurableSet_le measurable_subtype_coe measurable_const
  have hv : Measurable (fun u : NoiseDataSpec.MarkedPart => (u.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  change (∫ u, (u.2 : ℝ) ∂(sizeIntensity.map H).restrict (Prod.fst ⁻¹' U)) = _
  rw [Measure.restrict_map hH (hU.preimage measurable_fst),
    integral_map hH.aemeasurable hv.aestronglyMeasurable]
  change (∫ x in U, (principalAngle (K x) : ℝ) ∂sizeIntensity) = _
  rw [← integral_indicator hU]
  have he (x : PartSize) : U.indicator (fun x => (principalAngle (K x) : ℝ)) x = (F x : ℝ) := by
    by_cases hx : (x : ℝ) ≤ δ
    · simp [U, F, smallMark, hx]
    · simp [U, F, smallMark, hx, principalAngle_one_coe]
  let cell (u : smallAngles K δ) : Set PartSize := F ⁻¹' {(u : Angle)}
  have hcell (u : smallAngles K δ) : MeasurableSet (cell u) :=
    hF (measurableSet_singleton _)
  have hm (u : smallAngles K δ) :
      (smallRate K δ u : ℝ≥0∞) = sizeIntensity (cell u) :=
    smallRate_coe hK (smallAngles_ne_zero u.property)
  have hterm (x : PartSize) : (F x : ℝ) = ∑ u : smallAngles K δ,
      (cell u).indicator (fun _ => ((u : Angle) : ℝ)) x := by
    simpa [cell, indicator_apply] using weighted_smallAngles hK (F x) (fun _ => ⟨x, rfl⟩)
  simp_rw [he, hterm]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro u _
    rw [integral_indicator (hcell u), setIntegral_const, smul_eq_mul, measureReal_def, ← hm]
    simp [mul_comm]
  · intro u _
    apply IntegrableOn.integrable_indicator _ (hcell u)
    exact integrableOn_const ((hm u) ▸ ENNReal.coe_ne_top)

private theorem smallSum_eq_counts {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {δ : ℝ} {s : ℝ} (hs : 0 < s) (a : LengthSequence) :
    smallSum K δ s a = ∑ u : smallAngles K δ,
      ((u : Angle) : ℝ) * ({i : ℕ | s * a i ∈ angularCell u}.ncard : ℝ) := by
  classical
  let F (i : ℕ) := principalAngle (NoiseSpec.extendMark (smallMark K δ) (s * a i))
  obtain ⟨ε, hε, hh⟩ := (smallMark_step hK δ).2
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((lp.memℓp a).summable_of_one.tendsto_atTop_zero.eventually_lt_const (div_pos hε hs))
  have hzero (i : ℕ) (hi : N ≤ i) : (F i : ℝ) = 0 := by
    have hle : s * a i ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hs).mp (hN i hi).le
    dsimp only [F, NoiseSpec.extendMark]
    split
    · rw [hh _ hle, principalAngle_one_coe]
    · exact principalAngle_one_coe
  have hsup : Function.support (fun i => (F i : ℝ)) ⊆ Finset.range N :=
    fun i hi => Finset.mem_range.mpr (lt_of_not_ge fun h => hi (hzero i h))
  change ∑ᶠ i, (F i : ℝ) = _
  rw [finsum_eq_finsetSum_of_support_subset _ hsup]
  have hp (i : ℕ) : (F i : ℝ) = ∑ u : smallAngles K δ,
      if s * a i ∈ angularCell u then ((u : Angle) : ℝ) else 0 := by
    have hh' : (F i : ℝ) ≠ 0 → F i ∈ range (principalAngle ∘ smallMark K δ) := by
      intro hz
      by_cases hi : s * a i ∈ Ioc 0 1
      · exact ⟨⟨s * a i, hi⟩, by
          dsimp only [Function.comp_apply, F, NoiseSpec.extendMark]
          rw [dite_eq_left hi]⟩
      · exact (hz (by
          dsimp only [F, NoiseSpec.extendMark]
          rw [dite_eq_right hi, principalAngle_one_coe])).elim
    rw [weighted_smallAngles hK (F i) hh']
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : F i = (u : Angle)
    · rw [ite_eq_left hu, ite_eq_left (show s * a i ∈ angularCell u from hu)]
    · rw [ite_eq_right hu, ite_eq_right (show s * a i ∉ angularCell u from hu)]
  simp_rw [hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have he : ((Finset.range N).filter (fun i => s * a i ∈ angularCell u) : Set ℕ) =
      {i : ℕ | s * a i ∈ angularCell u} := by
    ext i
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨And.right, fun hi => ⟨lt_of_not_ge fun hh => smallAngles_ne_zero u.property
      ((show F i = (u : Angle) from hi) ▸ hzero i hh), hi⟩⟩
  rw [← he, Set.ncard_coe_finset]


theorem smallPartMoments : smallPartMomentsStatement := by
  classical
  intro K hK δ α s k hδ hα hs hk l hl
  have hspos : 0 < s := hα.trans_le hs.1
  let ι := smallAngles K δ
  let e := (Fintype.equivFin ι).symm
  let u (j : Fin (Fintype.card ι)) : ℝ := ((e j : Angle) : ℝ)
  let r (j : Fin (Fintype.card ι)) := smallRate K δ (e j)
  let A (j : Fin (Fintype.card ι)) := (fun x : ℝ => s * x) ⁻¹' angularCell (e j)
  let C := stickBinCounts A
  let D (c : ι → ℕ) (j : Fin (Fintype.card ι)) := c (e j)
  let q : ℝ := ∑ j, u j * (r j : ℝ)
  have hmA (i : Fin (Fintype.card ι)) : MeasurableSet (A i) :=
    (measurableAngularCell hK (e i)).preimage (measurable_const.mul measurable_id)
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h : (e i : Angle) = (e j : Angle) := (show _ = (e i : Angle) from hx).symm.trans hy
    exact hij (e.injective (Subtype.ext h))
  obtain ⟨ε, hε, hz⟩ := (smallMark_step hK δ).2
  have hA (i : Fin (Fintype.card ι)) : A i ⊆ Ioc (ε / s) (δ / s) := by
    intro x hx
    have hx' : s * x ∈ angularCell (e i) := hx
    have hmem := angularCell_mem (e i) hx'
    refine ⟨(div_lt_iff₀ hspos).mpr ?_, (le_div_iff₀ hspos).mpr ?_⟩
    · rw [mul_comm]
      by_contra! hab
      have heq : principalAngle (NoiseSpec.extendMark (smallMark K δ) (s * x)) =
          principalAngle 1 := by
        rw [NoiseSpec.extendMark, dite_eq_left hmem.1, hz _ hab]
      exact smallAngles_ne_zero (e i).property
        (by rw [← (show _ = (e i : Angle) from hx'), heq, principalAngle_one_coe])
    · simpa only [mul_comm] using hmem.2
  have hr (i : Fin (Fintype.card ι)) : (∫⁻ x in A i, (ENNReal.ofReal x)⁻¹) =
      (r i : ℝ≥0∞) := (smallRate_eq_setLIntegral hK (e i) hspos).symm
  have hC (a : LengthSequence) :
      smallSum K δ s a - NoiseDataSpec.angleCentre (smallIntensity K δ) =
        (∑ i, u i * (C a i : ℝ)) - q := by
    rw [smallSum_eq_counts hK hspos, smallCentre_eq hK]
    rw [← e.sum_comp (fun v : ι => ((v : Angle) : ℝ) *
        ({i : ℕ | s * a i ∈ angularCell v}.ncard : ℝ)),
      ← e.sum_comp (fun v : ι => ((v : Angle) : ℝ) * (smallRate K δ v : ℝ))]
    rfl
  have hD (c : ι → ℕ) : smallPoissonSum K δ c = (∑ i, u i * (D c i : ℝ)) - q := by
    unfold smallPoissonSum
    rw [← e.sum_comp (fun v : ι => ((v : Angle) : ℝ) *
      ((c v : ℝ) - (smallRate K δ v : ℝ)))]
    simp only [mul_sub, Finset.sum_sub_distrib, u, D, q, r]
  simp_rw [hC, hD]
  apply integral_eq_on_fallingSpan (μ := (poissonDirichletOne : Measure LengthSequence))
    (ν := smallPoisson K δ) C D _ (affinePow_mem_fallingSpan u q l)
  intro m hm
  have hbound : (∑ i, (m i : ℝ)) * (δ / s) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hspos, one_mul]
    have hm' : (∑ i, (m i : ℝ)) ≤ (k : ℝ) := by
      exact_mod_cast hm.trans hl
    exact ((mul_le_mul_of_nonneg_right hm' hδ.le).trans_lt hk).trans_le hs.1
  obtain ⟨hid, hed⟩ := fallingStick A hmA hdis (div_pos hε hspos) hA m hbound r hr
  let m' (v : ι) := m (e.symm v)
  obtain ⟨hip, hep⟩ := fallingPoisson (fun v : ι => smallRate K δ v) m'
  have he (c : ι → ℕ) : falling m (D c) = falling m' c := by
    unfold falling
    rw [← e.prod_comp (fun v : ι => ((c v).descFactorial (m' v) : ℝ))]
    simp [D, m']
  refine ⟨hid, ?_, ?_⟩
  · rw [show falling m ∘ D = falling m' from funext he]
    exact hip
  · simp only [he, smallPoisson]
    rw [hed, hep, ← e.prod_comp (fun v : ι => ((smallRate K δ v : ℝ) ^ m' v))]
    simp [m', r]

end

end ComplexShiftLimits
