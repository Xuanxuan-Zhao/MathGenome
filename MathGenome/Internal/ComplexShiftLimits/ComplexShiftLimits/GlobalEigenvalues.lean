import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GlobalEigenvalues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedEigenvalues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ErgodicComponents
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate

namespace ComplexShiftLimits.GlobalEigenvalues

open GlobalEigenvaluesSpec AbstractMaskSpec ComplexAsMaskSpec ComplexModelSpec
open PhaseModelSpec FixedEigenvaluesSpec ShiftSpec SpectralDataSpec RawCoordinatesSpec
open LeadingErgodicSpec

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private squaredSeminorm from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ErgodicComponents

private theorem positiveKernelSpectrum {V : Type*} [MeasurableSpace V]
    (κ : Kernel V (Path ℂ)) (τ : Measure V) [IsFiniteMeasure τ]
    (hT : MeasurePreserving (shift : Path ℂ → Path ℂ) (κ ∘ₘ τ) (κ ∘ₘ τ))
    (hκ : ∀ t, MeasurePreserving (shift : Path ℂ → Path ℂ) (κ t) (κ t))
    {lam : ℂ} (h : IsShiftEigenvalue (κ ∘ₘ τ) lam) :
    0 < τ {t | IsShiftEigenvalue (κ t) lam} := by
  classical
  obtain ⟨F, hF, he⟩ := h
  let μ := κ ∘ₘ τ
  obtain ⟨f, hfm, hFf⟩ := Lp.aestronglyMeasurable F
  have hm : Measurable f := hfm.measurable
  have hf : MemLp f 2 μ := (Lp.memLp F).ae_eq hFf
  have hfe : ∀ᵐ x ∂μ, f (shift x) = lam * f x := by
    filter_upwards [he, hFf, hT.quasiMeasurePreserving.ae_eq_comp hFf] with x hx hfx hfs
    exact hfs.symm.trans (hx.trans (congrArg (lam * ·) hfx))
  have hi : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) < ∞ := by
    rw [← squaredSeminorm hfm.aestronglyMeasurable]
    exact ENNReal.pow_lt_top hf.eLpNorm_lt_top
  have hlocal : ∀ᵐ t ∂τ, MemLp f 2 (κ t) := by
    have h := ae_lt_top (μ := τ) (hm.enorm.pow_const 2).lintegral_kernel
      (by
        rw [← Measure.lintegral_bind κ.aemeasurable (hm.enorm.pow_const 2).aemeasurable]
        exact hi.ne)
    refine h.mono fun t ht => ?_
    rw [← squaredSeminorm (ν := κ t) hfm.aestronglyMeasurable] at ht
    change eLpNorm f 2 (κ t) < ∞
    by_contra! hn
    rw [top_le_iff.mp hn, ENNReal.top_pow (by decide)] at ht
    exact (lt_irrefl _ ht)
  by_contra! hn
  have hn' : ∀ᵐ t ∂τ, ¬ IsShiftEigenvalue (κ t) lam :=
    ae_iff.mpr (by simpa only [not_not] using le_antisymm hn bot_le)
  have hzero : ∀ᵐ t ∂τ, f =ᵐ[κ t] 0 := by
    filter_upwards [hn', hlocal, Measure.ae_ae_of_ae_comp hfe] with t ht hl he'
    have hz : hl.toLp f = 0 := by
      by_contra hnz
      apply ht
      refine ⟨hl.toLp f, hnz, ?_⟩
      have hpres : ∀ᵐ x ∂κ t, (hl.toLp f) (shift x) = f (shift x) := by
        exact (hκ t).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hl)
      filter_upwards [he', MemLp.coeFn_toLp hl, hpres] with x hx hy hz
      rw [hz, hy, hx]
    exact (MemLp.coeFn_toLp hl).symm.trans (hz ▸ Lp.coeFn_zero _ _ _)
  have hzero' : f =ᵐ[μ] 0 :=
    Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hm measurable_const) hzero
  exact hF (Lp.ext ((hFf.trans hzero').trans (Lp.coeFn_zero _ _ _).symm))

theorem positiveFrozenSpectrum : positiveFrozenSpectrumStatement := by
  intro M r ρ k τ lam he
  exact positiveKernelSpectrum (frozenMaskKernel M r ρ k) (τ : Measure Circle)
    ⟨ShiftLimits.measurable_shift, congrArg Subtype.val (maskStationary M r ρ k τ).2⟩
    (fun t => ⟨ShiftLimits.measurable_shift,
      congrArg Subtype.val (frozenMaskStationary M r ρ k t).2⟩) he

private def twistedAverage {X : Type*} (T : X → X) (lam : ℂ)
    (f : X → ℂ) (N : ℕ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ • ∑ j ∈ Finset.range N, conj lam ^ j • f (T^[j] x)

private theorem measurable_twistedAverage {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) (lam : ℂ) {f : X → ℂ} (hf : Measurable f) (N : ℕ) :
    Measurable (twistedAverage T lam f N) := by
  change Measurable ((N : ℂ)⁻¹ •
    fun x => ∑ j ∈ Finset.range N, (conj lam ^ j • (f ∘ T^[j])) x)
  exact (Finset.measurable_sum _ fun j _ =>
    (hf.comp (hT.iterate j)).const_smul (conj lam ^ j)).const_smul _

private theorem memLp_twistedAverage {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    (lam : ℂ) {f : X → ℂ} (hf : MemLp f 2 μ) (N : ℕ) :
    MemLp (twistedAverage T lam f N) 2 μ := by
  change MemLp ((N : ℂ)⁻¹ •
    fun x => ∑ j ∈ Finset.range N, (conj lam ^ j • (f ∘ T^[j])) x) 2 μ
  exact (memLp_finsetSum (Finset.range N)
    (fun j _ => (hf.comp_measurePreserving (hT.iterate j)).const_smul (conj lam ^ j))).const_smul _

private def twistedKoopman {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (lam : ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  conj lam • MeanProjection.Specs.koopmanValue hT

private theorem twistedKoopman_fixed_iff {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    {lam : ℂ} (hlam : ‖lam‖ = 1) (F : Lp ℂ 2 μ) :
    twistedKoopman hT lam F = F ↔ ∀ᵐ x ∂μ, F (T x) = lam * F x := by
  have hunit : conj lam * lam = 1 := by simp [Complex.conj_mul', hlam]
  have hcomp := Lp.coeFn_compMeasurePreserving F hT
  have hf : ⇑(twistedKoopman hT lam F) =ᵐ[μ] fun x => conj lam * F (T x) := by
    exact (Lp.coeFn_smul _ _).trans (hcomp.fun_comp (conj lam * ·))
  rw [Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [hf.symm.trans h] with x hx
    simpa [← mul_assoc, mul_comm lam (conj lam), hunit] using congrArg (lam * ·) hx
  · intro h
    refine hf.trans ?_
    filter_upwards [h] with x hx
    rw [hx, ← mul_assoc, hunit, one_mul]

private theorem twistedAverage_toLp {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    (lam : ℂ) {f : X → ℂ} (hf : MemLp f 2 μ) (N : ℕ) :
    (memLp_twistedAverage hT lam hf N).toLp _ =
      birkhoffAverage ℂ (twistedKoopman hT lam) id N (hf.toLp f) := by
  let U := twistedKoopman hT lam
  let F := hf.toLp f
  have hiter (j : ℕ) : ⇑(U^[j] F) =ᵐ[μ] fun x => conj lam ^ j • f (T^[j] x) := by
    induction j with
    | zero => simpa [F] using MemLp.coeFn_toLp hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simp only [Function.iterate_succ_apply, pow_succ']
      change ⇑(conj lam • Lp.compMeasurePreserving T hT (U^[j] F)) =ᵐ[μ] _
      exact (Lp.coeFn_smul _ _).trans
        (((Lp.coeFn_compMeasurePreserving _ hT).trans
          (hT.quasiMeasurePreserving.ae_eq_comp ih)).fun_comp (conj lam • ·) |>.trans
          (Filter.Eventually.of_forall fun x => (mul_smul _ _ _).symm))
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  symm
  change ⇑((N : ℂ)⁻¹ • ∑ j ∈ Finset.range N, U^[j] F) =ᵐ[μ] _
  refine (Lp.coeFn_smul _ _).trans ?_
  have hsum := (Lp.coeFn_finsetSum (Finset.range N) fun j => U^[j] F).trans
    (eventuallyEq_sum (s := Finset.range N) fun j _ => hiter j)
  filter_upwards [hsum] with x hx
  simp only [Pi.smul_apply, Finset.sum_apply] at hx ⊢
  change (N : ℂ)⁻¹ • _ = (N : ℂ)⁻¹ • _
  exact congrArg ((N : ℂ)⁻¹ • ·) hx

private def eigenProjection {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (lam : ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ((twistedKoopman hT lam).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).starProjection

private theorem tendsto_twistedNorm {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    {lam : ℂ} (hlam : ‖lam‖ = 1) {f : X → ℂ} (hf : MemLp f 2 μ) :
    Tendsto (fun N => ∫⁻ x, ‖twistedAverage T lam f N x‖ₑ ^ 2 ∂μ) atTop
      (𝓝 (‖eigenProjection hT lam (hf.toLp f)‖ₑ ^ 2)) := by
  have hU : ‖twistedKoopman hT lam‖ ≤ 1 := by
    simpa [twistedKoopman, MeanProjection.Specs.koopmanValue, norm_smul, Complex.norm_conj, hlam] using
      (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) T hT).norm_toContinuousLinearMap_le
  have ht := (twistedKoopman hT lam).tendsto_birkhoffAverage_orthogonalProjection hU (hf.toLp f)
  change Tendsto _ atTop (𝓝 (eigenProjection hT lam (hf.toLp f))) at ht
  have ht' := ht.enorm.ennrpow_const 2
  simp only [ENNReal.rpow_two] at ht'
  convert ht' using 1
  funext N
  rw [← twistedAverage_toLp hT lam hf, Lp.enorm_toLp,
    squaredSeminorm ((memLp_twistedAverage hT lam hf N).aestronglyMeasurable)]

private theorem projection_fixed {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ) (lam : ℂ)
    (F : Lp ℂ 2 μ) : twistedKoopman hT lam (eigenProjection hT lam F) =
      eigenProjection hT lam F :=
  ((twistedKoopman hT lam).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).starProjection_apply_mem F

/-- If the mixture has no eigenvector, every twisted average of a test
converges to zero in its L² space. Fatou transfers this vanishing to the
frozen laws. The same countable tests are dense for every frozen law. -/
private theorem kernelSpectrum_of_positive (κ : Kernel Circle (Path ℂ)) [IsMarkovKernel κ]
    (τ : ProbabilityMeasure Circle)
    (hT : MeasurePreserving (shift : Path ℂ → Path ℂ)
      (κ ∘ₘ (τ : Measure Circle)) (κ ∘ₘ (τ : Measure Circle)))
    (hκ : ∀ t, MeasurePreserving (shift : Path ℂ → Path ℂ) (κ t) (κ t))
    {lam : ℂ} (hlam : ‖lam‖ = 1)
    (hpos : 0 < (τ : Measure Circle) {t | IsShiftEigenvalue (κ t) lam}) :
    IsShiftEigenvalue (κ ∘ₘ (τ : Measure Circle)) lam := by
  classical
  by_contra hnone
  let μ := κ ∘ₘ (τ : Measure Circle)
  obtain ⟨f, htest⟩ := ErgodicComponents.countableTests (Ω := Path ℂ)
  obtain ⟨hf, _⟩ := htest.2.1 μ
  have hp (i : ℕ) : eigenProjection hT lam ((hf i).toLp (f i)) = 0 := by
    by_contra hn
    exact hnone ⟨_, hn, (twistedKoopman_fixed_iff hT hlam _).mp (projection_fixed hT lam _)⟩
  let E (i N : ℕ) (t : Circle) :=
    ∫⁻ x, ‖twistedAverage shift lam (f i) N x‖ₑ ^ 2 ∂κ t
  have hmeas (i N : ℕ) : Measurable (E i N) :=
    ((measurable_twistedAverage hT.measurable lam (htest.1 i).1 N).enorm.pow_const 2).lintegral_kernel
  have hz (i : ℕ) : ∀ᵐ t ∂(τ : Measure Circle), liminf (fun N => E i N t) atTop = 0 := by
    have hG := tendsto_twistedNorm hT hlam (hf i)
    rw [hp] at hG
    have hbind (N : ℕ) :
        (∫⁻ t, E i N t ∂(τ : Measure Circle)) =
          ∫⁻ x, ‖twistedAverage shift lam (f i) N x‖ₑ ^ 2 ∂μ :=
      (Measure.lintegral_bind κ.aemeasurable
        ((measurable_twistedAverage hT.measurable lam (htest.1 i).1 N).enorm.pow_const 2).aemeasurable).symm
    have hFatou := lintegral_liminf_le (μ := (τ : Measure Circle)) (u := atTop) (hmeas i)
    simp_rw [hbind] at hFatou
    rw [hG.liminf_eq, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hFatou
    exact (lintegral_eq_zero_iff (Measurable.liminf (hmeas i))).mp
      (le_antisymm hFatou bot_le)
  have hnone' : ∀ᵐ t ∂(τ : Measure Circle), ¬ IsShiftEigenvalue (κ t) lam := by
    filter_upwards [ae_all_iff.mpr hz] with t ht
    obtain ⟨htf, hdense⟩ := htest.2.1 (κ t)
    have hP (i : ℕ) : eigenProjection (hκ t) lam ((htf i).toLp (f i)) = 0 := by
      have he := (tendsto_twistedNorm (hκ t) hlam (htf i)).liminf_eq
      change liminf (fun N => E i N t) atTop = _ at he
      rw [ht i] at he
      exact enorm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp he.symm)
    have hzmap : (eigenProjection (hκ t) lam : Lp ℂ 2 (κ t) → Lp ℂ 2 (κ t)) = 0 :=
      hdense.equalizer (eigenProjection (hκ t) lam).continuous continuous_const (funext hP)
    rintro ⟨F, hF, he⟩
    have hfixed := (twistedKoopman_fixed_iff (hκ t) hlam F).mpr he
    have hPF : eigenProjection (hκ t) lam F = F :=
      Submodule.starProjection_eq_self_iff.mpr hfixed
    exact hF (hPF.symm.trans (congrFun hzmap F))
  exact hpos.ne' (by simpa only [not_not] using (ae_iff.mp hnone'))

open private countable_torsion ae_infiniteOrder from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic
open private haar_null_singletons from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop

private theorem residueValueTorsion {B : Set Nat.Primes} {a : RadialSpec.RadialLogWeights B}
    {phase : PhaseModelData} (ω : ResidueCharacter a phase) : IsOfFinOrder (ω.val 1) := by
  obtain ⟨n, hn, hp⟩ := FixedEigenvalues.residueCharacterOrder a phase ω
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hp 1⟩

/-- For a fixed nonzero exponent, two top values giving the same multiplier
with torsion residue values differ by a torsion element. -/
private theorem countableTorsionMultipliers (lam : ℂ) (b : ℤ) (hb : b ≠ 0) :
    {t : Circle | ∃ v : Circle, IsOfFinOrder v ∧ lam = ((v * t ^ b : Circle) : ℂ)}.Countable := by
  classical
  let S := {t : Circle | ∃ v : Circle, IsOfFinOrder v ∧ lam = ((v * t ^ b : Circle) : ℂ)}
  rcases S.eq_empty_or_nonempty with h | ⟨u, v₀, hv₀, hu⟩
  · change S.Countable
    rw [h]
    exact Set.countable_empty
  apply (countable_torsion.image (fun z => z * u)).mono
  rintro t ⟨v, hv, ht⟩
  have hcircle : v * t ^ b = v₀ * u ^ b :=
    Circle.coe_injective (ht.symm.trans hu)
  have heq : (t / u) ^ b = v₀ * v⁻¹ := by
    rw [div_zpow]
    calc
      t ^ b / u ^ b = (v * t ^ b) / (v * u ^ b) :=
        (mul_div_mul_left_eq_div _ _ v).symm
      _ = v₀ * v⁻¹ := by
        rw [hcircle, mul_div_mul_right_eq_div, div_eq_mul_inv]
  have hfin := hv₀.mul hv.inv
  rw [← heq] at hfin
  obtain ⟨n, hn, hp⟩ := hfin.exists_pow_eq_one
  have hp' : (t / u) ^ (b * n : ℤ) = 1 := by rw [zpow_mul, zpow_natCast, hp]
  have htu := isOfFinOrder_iff_zpow_eq_one.mpr ⟨b * n, mul_ne_zero hb (by exact_mod_cast hn.ne'), hp'⟩
  exact ⟨t / u, htu, div_mul_cancel _ _⟩

private theorem ae_no_nonzero_exponent (τ : Measure Circle) [NullSingletonClass τ] (lam : ℂ) :
    ∀ᵐ t ∂τ, ∀ (b : ℤ) (v : Circle), IsOfFinOrder v →
      lam = ((v * t ^ b : Circle) : ℂ) → b = 0 := by
  apply ae_all_iff.mpr
  intro b
  by_cases hb : b = 0
  · exact Eventually.of_forall fun _ _ _ _ => hb
  have h := countableTorsionMultipliers lam b hb
  have ha : ∀ᵐ t ∂τ, t ∉ {t : Circle | ∃ v : Circle, IsOfFinOrder v ∧
      lam = ((v * t ^ b : Circle) : ℂ)} :=
    ae_iff.mpr (by simpa only [Set.mem_ofPred_eq, not_not] using h.measure_zero τ)
  exact ha.mono fun t ht v hv hEq => False.elim (ht ⟨v, hv, hEq⟩)

private theorem movingTopDiffuse (d : ℕ+) (β : ℝ) :
    NullSingletonClass (complexTopLaw (.moving d β) : Measure Circle) := by
  change NullSingletonClass (modelTopLaw (.moving d β))
  by_cases hβ : β = 0
  · subst β
    have hμ : modelTopLaw (.moving d 0) =
        (ShiftLimits.ProcessSpec.circleHaar : Measure Circle) := by
      unfold modelTopLaw
      simp only [TopLawSpec.PhaseModel.sampleTop, ite_true]
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [hμ]
    exact haar_null_singletons
  · let a : ℝ := (-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β
    let f : ℝ → Circle := fun u => Circle.exp (a / u ^ (d : ℕ))
    have hf : Measurable f := Circle.exp.continuous.measurable.comp
      (measurable_const.div (measurable_id.pow_const _))
    have hμ : modelTopLaw (.moving d β) = WrappedDensitySpec.wrappedLaw d a := by
      unfold modelTopLaw
      simp only [TopLawSpec.PhaseModel.sampleTop, ite_eq_right hβ]
      change Measure.map (f ∘ Prod.fst) _ = _
      rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      rfl
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast (Nat.factorial_ne_zero ((d : ℕ) - 1)))) hβ
    rw [hμ]
    exact (wrappedTopIdentification d a d.property ha).2.2.1

private theorem rootedGlobal {B : Set Nat.Primes} {a : RadialSpec.RadialLogWeights B}
    {phase : PhaseModelData} {M : ResidueMask} {r : ℕ+} {ρ : MaskNoise}
    (hs : RootedSpectrum a phase M r ρ) (τ : ProbabilityMeasure Circle)
    (hτ : coordinateDegree phase = 0 ∨ NullSingletonClass (τ : Measure Circle)) (lam : ℂ) :
    IsShiftEigenvalue (maskLaw M r ρ (coordinateDegree phase) τ : Measure (Path ℂ)) lam ↔
      ∃ ω : ResidueCharacter a phase, phaseCondition ω 0 ∧ lam = (ω.val 1 : ℂ) := by
  have htop : ∀ᵐ t ∂(τ : Measure Circle), AdmissibleTop (coordinateDegree phase) t := by
    rcases hτ with hk | hdiff
    · exact Eventually.of_forall fun _ => Or.inl hk
    · let := hdiff
      exact (ae_infiniteOrder (τ : Measure Circle)).mono fun _ ht => Or.inr ht
  have hlist : ∀ᵐ t ∂(τ : Measure Circle),
      IsShiftEigenvalue (frozenMaskLaw M r ρ (coordinateDegree phase) t : Measure (Path ℂ)) lam ↔
        ∃ ω : ResidueCharacter a phase, phaseCondition ω 0 ∧ lam = (ω.val 1 : ℂ) := by
    have hkill : ∀ᵐ t ∂(τ : Measure Circle), ∀ (ω : ResidueCharacter a phase) (b : ℤ),
        phaseCondition ω b → lam = ((ω.val 1 * t ^ b : Circle) : ℂ) → b = 0 := by
      rcases hτ with hk | hdiff
      · exact Eventually.of_forall fun _ ω b h _ => by
          simpa [phaseCondition, hk] using h
      · let := hdiff
        exact (ae_no_nonzero_exponent (τ : Measure Circle) lam).mono
          fun t ht ω b _ hEq => ht b (ω.val 1) (residueValueTorsion ω) hEq
    filter_upwards [htop, hkill] with t ht hk
    have hspec := (hs t ht).1 lam
    constructor
    · intro heigen
      obtain ⟨ω, b, hc, he⟩ := hspec.mp heigen
      have hb := hk ω b hc he
      subst b
      exact ⟨ω, hc, by simpa using he⟩
    · rintro ⟨ω, hc, he⟩
      exact hspec.mpr ⟨ω, 0, hc, by simpa using he⟩
  constructor
  · intro h
    by_contra hn
    have he := positiveFrozenSpectrum M r ρ (coordinateDegree phase) τ lam h
    have hz := hlist.mono fun _ ht => fun he' => hn (ht.mp he')
    have hz' : ∀ᵐ t ∂(τ : Measure Circle),
        ¬ IsShiftEigenvalue (frozenMaskLaw M r ρ (coordinateDegree phase) t : Measure (Path ℂ)) lam :=
      hz
    exact he.ne' (by simpa only [not_not] using ae_iff.mp hz')
  · rintro ⟨ω, hw, rfl⟩
    apply kernelSpectrum_of_positive (frozenMaskKernel M r ρ (coordinateDegree phase)) τ
      ⟨ShiftLimits.measurable_shift,
        congrArg Subtype.val (maskStationary M r ρ (coordinateDegree phase) τ).2⟩
      (fun t => ⟨ShiftLimits.measurable_shift,
        congrArg Subtype.val (frozenMaskStationary M r ρ
          (coordinateDegree phase) t).2⟩) (Circle.norm_coe _)
    have he := hlist.mono fun _ ht => ht.mpr ⟨ω, hw, rfl⟩
    have hfull : (τ : Measure Circle)
        {t | IsShiftEigenvalue (frozenMaskLaw M r ρ (coordinateDegree phase) t : Measure (Path ℂ))
          (ω.val 1 : ℂ)} = 1 := by
      rw [← measure_univ (μ := (τ : Measure Circle))]
      exact measure_congr (he.mono fun _ ht => eq_true ht)
    change 0 < (τ : Measure Circle)
      {t | IsShiftEigenvalue (frozenMaskLaw M r ρ (coordinateDegree phase) t : Measure (Path ℂ))
        (ω.val 1 : ℂ)}
    rw [hfull]
    exact zero_lt_one

private theorem zeroSpectrum (lam : ℂ) :
    IsShiftEigenvalue (complexModelLaw .zero : Measure (Path ℂ)) lam ↔ lam = 1 := by
  let z : Path ℂ := 0
  change IsShiftEigenvalue (Measure.dirac z) lam ↔ _
  constructor
  · rintro ⟨F, hF, h⟩
    have hz : F z ≠ 0 := by
      intro hf
      apply hF
      apply Lp.ext
      refine (show F =ᵐ[Measure.dirac z] (0 : Path ℂ → ℂ) from ?_).trans
        (Lp.coeFn_zero _ _ _).symm
      change ∀ᵐ x ∂Measure.dirac z, F x = 0
      simpa only [ae_dirac_eq, eventually_pure] using hf
    have hzstep : shift z = z := rfl
    have hh : F z = lam * F z := by simpa only [ae_dirac_eq, eventually_pure, hzstep] using h
    exact mul_right_cancel₀ hz (hh.symm.trans (one_mul _).symm)
  · rintro rfl
    let h : MemLp (fun _ : Path ℂ => (1 : ℂ)) 2 (Measure.dirac z) := memLp_const 1
    have he := MemLp.coeFn_toLp h
    have h1 : h.toLp _ z = 1 := by simp [ae_dirac_eq] at he; exact he
    refine ⟨h.toLp _, ?_, by simp⟩
    intro hz
    have h0 := Lp.coeFn_zero ℂ 2 (Measure.dirac z)
    have h0z : (0 : Lp ℂ 2 (Measure.dirac z)) z = 0 := by simp [ae_dirac_eq] at h0; exact h0
    rw [hz, h0z] at h1
    exact zero_ne_one h1

theorem globalSpectrum : globalSpectrumStatement := by
  intro c hc lam
  cases c with
  | zero => exact zeroSpectrum lam
  | nonzero B a ℓ phase =>
    have hmask := complexModelUsesMask B a ℓ phase hc
    cases phase with
    | haar =>
      obtain ⟨M, hM, hLaw⟩ := hmask
      refine (Iff.of_eq (congrArg (fun ν : ProcessLaw ℂ =>
        SpectralDataSpec.IsShiftEigenvalue (ν : Measure (Path ℂ)) lam) hLaw)).trans ?_
      constructor
      · intro he
        obtain ⟨ω, b, hb, hl⟩ := ((FixedEigenvalues.haarSpectrum B a ℓ M hc hM).1 lam).mp he
        subst b
        exact ⟨ω, rfl, by simpa using hl⟩
      · rintro ⟨ω, _, hl⟩
        exact ((FixedEigenvalues.haarSpectrum B a ℓ M hc hM).1 lam).mpr
          ⟨ω, 0, rfl, by simpa using hl⟩
    | fixed r χ w t η =>
      obtain ⟨M, ρ, hM, hρ, hLaw⟩ := hmask
      refine (Iff.of_eq (congrArg (fun ν : ProcessLaw ℂ =>
        SpectralDataSpec.IsShiftEigenvalue (ν : Measure (Path ℂ)) lam) hLaw)).trans ?_
      exact rootedGlobal
        (FixedEigenvalues.rootedSpectrum B a ℓ (.fixed r χ w t η) hc M ρ hM hρ)
        (complexTopLaw (.fixed t η)) (Or.inl rfl) lam
    | moving r χ w d β ρ =>
      obtain ⟨M, σ, hM, hσ, hLaw⟩ := hmask
      refine (Iff.of_eq (congrArg (fun ν : ProcessLaw ℂ =>
        SpectralDataSpec.IsShiftEigenvalue (ν : Measure (Path ℂ)) lam) hLaw)).trans ?_
      exact rootedGlobal
        (FixedEigenvalues.rootedSpectrum B a ℓ (.moving r χ w d β ρ) hc M σ hM hσ)
        (complexTopLaw (.moving d β)) (Or.inr (movingTopDiffuse d β)) lam

theorem globalTorsion : globalTorsionStatement := by
  intro c hc lam he
  have h := (globalSpectrum c hc lam).mp he
  cases c with
  | zero => exact ⟨1, IsOfFinOrder.one, h⟩
  | nonzero B a ℓ phase =>
    obtain ⟨ω, _, hEq⟩ := h
    exact ⟨ω.val 1, residueValueTorsion ω, hEq⟩

end
end ComplexShiftLimits.GlobalEigenvalues
