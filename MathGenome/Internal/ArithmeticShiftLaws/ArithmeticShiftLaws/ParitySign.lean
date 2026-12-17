import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ParitySign
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelRecovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPinsker
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.ParitySign

open ParitySignSpec ResidueSpecs

noncomputable section

open private tendsto_map_of_ae_continuous
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor
open private affineCountTarget_measurable probabilityMap_comp residueFiber_clopen
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianLaw
open private stationary_pushforward residueTranslationPreserving profiniteResiduePath_translate
  measurable_profiniteResiduePath
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

private theorem normal_singleton (y : ℝ) : gaussianReal 0 1 {y} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)

private theorem measurable_sign (b : Bool) : Measurable (sign b) := by
  cases b
  · rw [show sign false = (fun y => if y < 0 then -1 else if 0 < y then 1 else -1) by
      funext y
      simp [sign]]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  · rw [show sign true = (fun y => if y < 0 then -1 else 1) by
      funext y
      simp [sign]]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem continuousAt_sign (b : Bool) {y : ℝ} (hy : y ≠ 0) :
    ContinuousAt (sign b) y := by
  rcases lt_or_gt_of_ne hy with h | h
  · apply (continuousAt_const (y := (-1 : ℝ))).congr
    filter_upwards [Iio_mem_nhds h] with u hu
    change u < 0 at hu
    simp [sign, hu]
  · apply (continuousAt_const (y := (1 : ℝ))).congr
    filter_upwards [Ioi_mem_nhds h] with u hu
    change (0 : ℝ) < u at hu
    simp [sign, not_lt.mpr hu.le, hu]

private theorem parity_open : IsOpen {z : profiniteIntValue | parity z = 0} :=
  (residueFiber_clopen 2 0).isOpen

private theorem parity_continuous : Continuous parity := by
  let : DiscreteTopology (ZMod 2) := inferInstance
  apply continuous_def.mpr
  intro U _
  rw [show parity ⁻¹' U = ⋃ r : U, {z | parity z = r.val} by ext z; simp]
  exact isOpen_iUnion fun r => (residueFiber_clopen 2 r.val).isOpen

private theorem measurable_masked : Measurable masked := by
  apply measurable_pi_iff.mpr
  intro h
  exact Measurable.ite ((measurableSet_singleton (-(h : ZMod 2))).preimage
    (parity_continuous.measurable.comp measurable_fst) |>.congr (by
      ext x
      change parity x.1 = -(h : ZMod 2) ↔ _
      exact eq_neg_iff_add_eq_zero))
    ((measurable_pi_apply h).comp measurable_snd) measurable_const

private theorem normal_restrict :
    (Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)).map
      (fun (x : ℚ → ℝ) (i : ℤ) => x (i : ℚ)) = (gaussianLimit : Measure (Path ℝ)) := by
  let e := Equiv.ofInjective (fun i : ℤ => (i : ℚ)) Int.cast_injective
  let f : (Set.range (fun i : ℤ => (i : ℚ)) → ℝ) → Path ℝ :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have he : (fun (x : ℚ → ℝ) (i : ℤ) => x (i : ℚ)) =
      f ∘ (Set.range (fun i : ℤ => (i : ℚ))).domRestrict := by
    funext x i
    have hi := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ)
      ((Set.range (fun i : ℤ => (i : ℚ))).domRestrict x) (e i)
    rw [Equiv.symm_apply_apply] at hi
    exact hi.symm
  rw [he, ← Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm).measurable
    (by fun_prop), Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => gaussianReal 0 1) e.symm

private abbrev markedTarget := GaussianLawSpec.affineCountTarget
  (fun _ : ℤ => 1) (fun _ => 1) id

private def forgetPosition (x : GaussianLawSpec.MarkedReadings ℤ) : Sample := (x.1, x.2.2)

private theorem continuous_forgetPosition : Continuous forgetPosition :=
  continuous_fst.prodMk continuous_snd.snd

private theorem markedTarget_forget : markedTarget.map forgetPosition = sample standardNormal := by
  classical
  let G := Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)
  let f (x : (profiniteIntValue × ℝ) × (ℚ → ℝ)) : GaussianLawSpec.MarkedReadings ℤ :=
    (x.1.1, x.1.2, fun i => if GaussianLawSpec.residueGate 1 i 1 x.1.1
       then x.2 ((i : ℚ) / ((1 : ℕ+).val : ℚ)) else 0)
  have hf : Measurable f := affineCountTarget_measurable (fun _ => 1) (fun _ => 1) id
  let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change Measure.map forgetPosition (Measure.map f ((haarValue.prod positionMeasureValue).prod G))
    = haarValue.prod (gaussianLimit : Measure _)
  rw [Measure.map_map continuous_forgetPosition.measurable hf]
  have he : forgetPosition ∘ f = Prod.map Prod.fst (fun (x : ℚ → ℝ) (i : ℤ) => x (i : ℚ)) := by
    funext x
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    have hg : GaussianLawSpec.residueGate 1 i 1 x.1.1 := Subsingleton.elim (α := ZMod 1) _ _
    simp [f, forgetPosition, hg]
  rw [he, ← Measure.map_prod_map _ _ measurable_fst (by fun_prop),
    Measure.map_fst_prod, measure_univ, one_smul, normal_restrict]

private def markedRow (N : ℕ+) (n : ℕ) : Sample :=
  (diagonalValue n, shiftedRow (CoreSpec.signedExtension 0 (CountRowsSpec.centeredOmega N.val)) n)

private theorem marked_convergence (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (markedRow (N j)))
      atTop (𝓝 (sample standardNormal)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (affineCountConvergenceAlong (fun _ : ℤ => 1) (fun _ => 1) (fun _ => 1) id N hN)
    continuous_forgetPosition
  rw [markedTarget_forget] at h
  apply h.congr'
  refine Eventually.of_forall fun j => ?_
  dsimp only
  unfold GaussianLawSpec.affineCountLaw
  rw [probabilityMap_comp _ (measurable_of_countable _) continuous_forgetPosition.measurable]
  congr 1
  funext n
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  change ScaleReadingsSpec.signedScaleReading 0 1 1 (CountRowsSpec.centeredOmega (N j).val)
    (((1 : ℕ+).val : ℤ) * (n : ℤ) + i) = _
  simp [markedRow, shiftedRow, ScaleReadingsSpec.signedScaleReading, ScaleReadingsSpec.scaleReading,
    ShiftLawSpec.divisibilityLift, CoreSpec.signedExtension]

private def signPath (b : Bool) (x : Sample) : Path ℝ :=
  masked (x.1, fun i => sign b (x.2 i))

private theorem measurable_signPath (b : Bool) : Measurable (signPath b) :=
  measurable_masked.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_sign b).comp ((measurable_pi_apply i).comp measurable_snd)))

private theorem ae_signPath_continuous (b : Bool) :
    ∀ᵐ x ∂(sample standardNormal : Measure Sample), ContinuousAt (signPath b) x := by
  have h (i : ℤ) : ∀ᵐ x ∂(sample standardNormal : Measure Sample), x.2 i ≠ 0 := by
    have hm : MeasurePreserving (fun x : Sample => x.2 i)
        (sample standardNormal : Measure Sample) (gaussianReal 0 1) :=
      (measurePreserving_eval_infinitePi (fun _ : ℤ => gaussianReal 0 1) i).comp
        (MeasureTheory.measurePreserving_snd (μ := haarValue) (ν := (gaussianLimit : Measure (Path ℝ))))
    have h0 : ∀ᵐ y ∂gaussianReal 0 1, y ≠ 0 := by simpa [ae_iff] using normal_singleton 0
    exact hm.quasiMeasurePreserving.ae h0
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [continuousAt_pi]
  intro i
  have hc : ContinuousAt (fun y : Sample => parity y.1 + (i : ZMod 2)) x :=
    ((parity_continuous.comp continuous_fst).add continuous_const).continuousAt
  have he : ∀ᶠ y in 𝓝 x, parity y.1 + (i : ZMod 2) = parity x.1 + (i : ZMod 2) :=
    hc (isOpen_discrete _ |>.mem_nhds (Set.mem_singleton _))
  by_cases hz : parity x.1 + (i : ZMod 2) = 0
  · have hh : ContinuousAt (fun y : Sample => y.2 i) x :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    apply ((continuousAt_sign b (hx i)).comp (f := fun y : Sample => y.2 i) hh).congr
    filter_upwards [he] with y hy
    simp [signPath, masked, hy, hz]
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [he] with y hy
    simp [signPath, masked, hy, hz]

private theorem half_gaussian : gaussianReal 0 1 (Iio 0) = (2 : ℝ≥0∞)⁻¹ ∧
    gaussianReal 0 1 (Ioi 0) = (2 : ℝ≥0∞)⁻¹ := by
  let μ := gaussianReal 0 1
  have hsym : μ.map (fun y => -y) = μ := by simp [μ, gaussianReal_map_neg]
  have hEq : μ (Iio 0) = μ (Ioi 0) := by
    rw [← hsym, Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp
  have hc : μ ((Iio 0)ᶜ) = μ (Ioi 0) := by
    have he : (Iio (0 : ℝ))ᶜ = Ioi 0 ∪ {0} := by ext x; simp
    rw [he]
    have hd : Disjoint (Ioi (0 : ℝ)) {0} := by simp
    rw [measure_union hd (measurableSet_singleton _), show μ {0} = 0 from normal_singleton 0, add_zero]
  have hm := measure_add_measure_compl (μ := μ) (measurableSet_Iio (a := (0 : ℝ)))
  rw [hc, ← hEq, measure_univ, ← two_mul] at hm
  have h := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) hm
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul, mul_one] at h
  exact ⟨h, hEq.symm.trans h⟩

private theorem sign_map_normal (b : Bool) : standardNormal.map (sign b) = fairSign := by
  obtain ⟨hneg, hpos⟩ := half_gaussian
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_sign b) hs]
  change gaussianReal 0 1 (sign b ⁻¹' s) =
    (((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 : Measure ℝ)) s
  classical
  let U : Set ℝ := if (-1 : ℝ) ∈ s then Iio 0 else ∅
  let V : Set ℝ := if (1 : ℝ) ∈ s then Ioi 0 else ∅
  have he : sign b ⁻¹' s =ᵐ[gaussianReal 0 1] U ∪ V := by
    have h0 : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by simpa [ae_iff] using normal_singleton 0
    filter_upwards [h0] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · by_cases hu : (-1 : ℝ) ∈ s <;> by_cases hv : (1 : ℝ) ∈ s <;>
        simp [sign, h, U, V, show ¬ 0 < x from not_lt.mpr h.le, hu, hv, hx]
    · by_cases hu : (-1 : ℝ) ∈ s <;> by_cases hv : (1 : ℝ) ∈ s <;>
        simp [sign, not_lt.mpr h.le, h, U, V, hu, hv, hx]
  have hd : Disjoint U V := by
    have h : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun x hx hy => lt_asymm (show x < 0 from hx) (show 0 < x from hy)
    apply h.mono
    · dsimp [U]; split_ifs <;> simp
    · dsimp [V]; split_ifs <;> simp
  have hv : MeasurableSet V := by
    dsimp [V]
    split_ifs <;> simp
  rw [he.measure_eq, measure_union hd hv]
  by_cases h₁ : (-1 : ℝ) ∈ s <;> by_cases h₂ : (1 : ℝ) ∈ s <;>
    simp [U, V, h₁, h₂, hneg, hpos, Measure.dirac_apply' _ hs, smul_eq_mul]

private theorem signPath_target (b : Bool) : (sample standardNormal).map (signPath b) = signLimit := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  let f : Path ℝ → Path ℝ := fun x i => sign b (x i)
  have hf : Measurable f := measurable_pi_iff.mpr fun i => (measurable_sign b).comp (measurable_pi_apply i)
  change Measure.map (masked ∘ Prod.map id f) (haarValue.prod (iid standardNormal : Measure _)) =
    Measure.map masked (haarValue.prod (iid fairSign : Measure _))
  rw [← Measure.map_map measurable_masked (measurable_id.prodMap hf),
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  congr 2
  change (Measure.infinitePi (fun _ : ℤ => gaussianReal 0 1)).map f = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_sign b)]
  exact congrArg Measure.infinitePi (funext fun _ => congrArg ProbabilityMeasure.toMeasure (sign_map_normal b))

private def maskedRow (b : Bool) (N : ℕ+) (z : ℤ) : ℝ :=
  if 2 ∣ z then sign b (CoreSpec.signedExtension 0 (CountRowsSpec.centeredOmega N.val) z) else 0

private theorem row_on_positive (b : Bool) (N : ℕ+) (z : ℤ) (hz : 0 < z) :
    maskedRow b N z = CountRowsSpec.parityMaskedOmegaSign b N.val z.toNat := by
  have hd : (2 : ℤ) ∣ z ↔ 2 ∣ z.toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz.le]
    rfl
  simp only [maskedRow, CoreSpec.signedExtension, hz, ite_true, hd,
    CountRowsSpec.parityMaskedOmegaSign, CountRowsSpec.omegaSign]
  congr 1
  generalize CountRowsSpec.centeredOmega N.val z.toNat = y
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [sign, h, h.ne]
  · cases b <;> simp [sign]
  · simp [sign, h, h.ne', not_lt.mpr h.le]

theorem signConvergence : signConvergenceStatement := by
  intro b d N hN
  have h := tendsto_map_of_ae_continuous (marked_convergence N hN)
    (measurable_signPath b) (ae_signPath_continuous b)
  rw [signPath_target] at h
  have h' : ShiftLimits.ProcessSpec.IsShiftLimitAlong (fun j => maskedRow b (N j)) N signLimit := by
    refine ⟨hN, h.congr' (Eventually.of_forall fun j => ?_)⟩
    unfold empiricalLaw
    rw [probabilityMap_comp _ (measurable_of_countable _) (measurable_signPath b)]
    congr 1
    funext n i
    change (if parity (diagonalValue n) + (i : ZMod 2) = 0 then _ else 0) =
      if (2 : ℤ) ∣ (n : ℤ) + i then _ else 0
    have hd : parity (diagonalValue n) + (i : ZMod 2) = 0 ↔ (2 : ℤ) ∣ (n : ℤ) + i := by
      unfold parity
      rw [show residueValue 2 (diagonalValue (n : ℤ)) = ((n : ℤ) : ZMod 2) from map_intCast (ComplexShiftLimits.ResidueSpec.residue 2) (n : ℤ),
        ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
    simp [hd, markedRow, shiftedRow]
  have h'' := (ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix (E := ℝ)
    (fun j => maskedRow b (N j)) (fun j => CoreSpec.signedExtension d (CountRowsSpec.parityMaskedOmegaSign b (N j).val))
    N signLimit (fun j z hz => by
      have hp : 0 < z := by have := hz.1; omega
      simpa [CoreSpec.signedExtension, hp] using row_on_positive b (N j) z hp)).mp h'
  exact h''

theorem gaussianConvergence : gaussianConvergenceStatement := by
  intro d N hN
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (marked_convergence N hN) (continuous_snd : Continuous (Prod.snd : Sample → Path ℝ))
  have ht : (sample standardNormal).map Prod.snd = gaussianLimit := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact (MeasureTheory.measurePreserving_snd (μ := haarValue)
      (ν := (gaussianLimit : Measure (Path ℝ)))).map_eq
  rw [ht] at h
  have h' : ShiftLimits.ProcessSpec.IsShiftLimitAlong
      (fun j => CoreSpec.signedExtension 0 (CountRowsSpec.centeredOmega (N j).val)) N gaussianLimit := by
    refine ⟨hN, h.congr' (Eventually.of_forall fun j => ?_)⟩
    unfold empiricalLaw
    rw [probabilityMap_comp _ (measurable_of_countable _) measurable_snd]
    rfl
  exact (ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix (E := ℝ) _ _ _ _ (fun j z hz => by
    have hp : 0 < z := by have := hz.1; omega
    simp [CoreSpec.signedExtension, hp])).mp h'

open private observed_all
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private measurableFiniteProduct
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private lintegral_completion_eq
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction
open private observedCongr
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
open private measurableSet_pathKernelEq
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrefixProduct

private abbrev background (x : Sample) := ComplexShiftLimits.profiniteResiduePath x.1

private theorem background_field (P : Measure Sample) :
    observedField P background univ = completedField P (MeasurableSpace.comap Prod.fst inferInstance) := by
  rw [observed_all]
  congr 1
  apply le_antisymm
  · exact measurable_profiniteResiduePath.comp
      (Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap Prod.fst inferInstance] (Prod.fst : Sample → _))
      |>.comap_le
  · have he : (Prod.fst : Sample → _) = (fun x : Path profiniteIntValue => x 0) ∘ background := by
      funext x
      change x.1 = translateValue 0 x.1
      simp [translateValue, diagonalValue]
    conv_lhs => rw [he]
    exact (measurable_pi_apply (X := fun _ : ℤ => profiniteIntValue) (0 : ℤ)).comp
      (Measurable.of_comap_le le_rfl) |>.comap_le

private theorem conditional_of_product {E : Type*} [MeasurableSpace E]
    (ρ : ProbabilityMeasure ℝ) (Y : Sample → E) (m : profiniteIntValue → ProbabilityMeasure E)
    (hY : Measurable Y) (hm : Measurable m)
    (h : ∀ z, (iid ρ).map (fun v => Y (z, v)) = m z) :
    IsConditionalLaw (sample ρ : Measure Sample)
      (observedField (sample ρ : Measure Sample) background univ) Y (m ∘ Prod.fst) := by
  let P : Measure Sample := sample ρ
  rw [background_field]
  refine ⟨(hm.comp (Measurable.of_comap_le le_rfl)).mono le_eventuallyMeasurableSpace le_rfl, ?_⟩
  intro s hs t ht
  obtain ⟨u, ⟨v, hv, rfl⟩, he⟩ := ht
  let u : Set Sample := Prod.fst ⁻¹' v
  have hU : MeasurableSet u := measurable_fst hv
  let f (x : Sample) := (m x.1 : Measure E) s
  have hf : Measurable f :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (hm.comp measurable_fst))
  have he' : t =ᵐ[P.completion] u := he
  have heI : (t ∩ Y ⁻¹' s : Set Sample) =ᵐ[P] u ∩ Y ⁻¹' s :=
    he.inter (EventuallyEq.rfl (f := Y ⁻¹' s))
  have hleft : (∫⁻ x in t, f x ∂P.completion) = ∫⁻ x, u.indicator f x ∂P := calc
    _ = ∫⁻ x in u, f x ∂P.completion := by rw [Measure.restrict_congr_set he']
    _ = ∫⁻ x, u.indicator f x ∂P.completion :=
      (lintegral_indicator hU.nullMeasurableSet f).symm
    _ = _ := lintegral_completion_eq P (hf.indicator hU)
  have hright : P.completion (t ∩ Y ⁻¹' s) = P (u ∩ Y ⁻¹' s) :=
    (Measure.completion_apply P _).trans (measure_congr heI)
  change (∫⁻ x in t, f x ∂P.completion) = P.completion (t ∩ Y ⁻¹' s)
  rw [hleft, hright]
  change (∫⁻ x, u.indicator f x ∂(haarValue.prod (iid ρ : Measure (Path ℝ)))) = _
  have hMeas : MeasurableSet (u ∩ Y ⁻¹' s) := hU.inter (hY hs)
  change (∫⁻ x, u.indicator f x ∂(haarValue.prod (iid ρ : Measure (Path ℝ)))) =
    (haarValue.prod (iid ρ : Measure (Path ℝ))) (u ∩ Y ⁻¹' s)
  rw [lintegral_prod _ (hf.indicator hU).aemeasurable, Measure.prod_apply hMeas]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ v
  · have heq : (Prod.mk z) ⁻¹' (Prod.fst ⁻¹' v ∩ Y ⁻¹' s) =
        (fun y => Y (z, y)) ⁻¹' s := by ext x; simp [hz]
    rw [heq]
    have hh : Measurable (fun y : Path ℝ => Y (z, y)) := hY.comp measurable_prodMk_left
    rw [← Measure.map_apply hh hs, ← ProbabilityMeasure.toMeasure_map, h z]
    simp [u, f, hz]
  · have heq : (Prod.mk z) ⁻¹' (Prod.fst ⁻¹' v ∩ Y ⁻¹' s) = ∅ := by ext x; simp [hz]
    simp [u, heq, hz]

private def siteMap (mask : Bool) (z : profiniteIntValue) (i : ℤ) (r : ℝ) : ℝ :=
  if mask = true ∧ parity z + (i : ZMod 2) ≠ 0 then 0 else r

private def output (mask : Bool) (x : Sample) (i : ℤ) := siteMap mask x.1 i (x.2 i)

private def siteLaw (mask : Bool) (ρ : ProbabilityMeasure ℝ) (z : profiniteIntValue) (i : ℤ) :
    ProbabilityMeasure ℝ :=
  if mask = true ∧ parity z + (i : ZMod 2) ≠ 0 then diracProba 0 else ρ

private theorem measurable_siteLaw (mask : Bool) (ρ : ProbabilityMeasure ℝ) (i : ℤ) :
    Measurable (fun z => siteLaw mask ρ z i) := by
  cases mask
  · exact measurable_const
  · simp only [siteLaw, true_and]
    have h : Measurable (fun z => parity z + (i : ZMod 2)) :=
      (parity_continuous.add continuous_const).measurable
    exact Measurable.ite (h (measurableSet_singleton 0)).compl measurable_const measurable_const

private theorem measurable_output (mask : Bool) : Measurable (output mask) := by
  cases mask
  · exact measurable_snd
  · convert measurable_masked using 1
    funext x i
    simp [output, siteMap, masked, ite_not]

private theorem siteLaw_map (mask : Bool) (ρ : ProbabilityMeasure ℝ) (z : profiniteIntValue) (i : ℤ) :
    ρ.map (siteMap mask z i) = siteLaw mask ρ z i := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  by_cases h : mask = true ∧ parity z + (i : ZMod 2) ≠ 0
  · rw [show siteMap mask z i = fun _ => (0 : ℝ) by funext r; simp [siteMap, h],
      Measure.map_const]
    simp [siteLaw, h, diracProba]
  · rw [show siteMap mask z i = id by funext r; simp [siteMap, h], Measure.map_id]
    simp [siteLaw, h]

private theorem measurable_siteMap (mask : Bool) (z : profiniteIntValue) (i : ℤ) :
    Measurable (siteMap mask z i) := by
  by_cases h : mask = true ∧ parity z + (i : ZMod 2) ≠ 0
  · convert (measurable_const (β := ℝ) (a := (0 : ℝ))) using 1
    funext r
    simp [siteMap, h]
  · convert (measurable_id : Measurable (id : ℝ → ℝ)) using 1
    funext r
    simp [siteMap, h]

private def K (mask : Bool) (ρ : ProbabilityMeasure ℝ) (x : Sample) :=
  siteLaw mask ρ x.1

private theorem product_witness (mask : Bool) (ρ : ProbabilityMeasure ℝ) :
    RecoveryBridgeSpecs.RealizationProduct (sample ρ : Measure Sample) background (output mask)
      (K mask ρ) := by
  refine ⟨fun i => ?_, fun J => ?_⟩
  · apply conditional_of_product ρ _ _ ((measurable_pi_apply i).comp (measurable_output mask))
      (measurable_siteLaw mask ρ i)
    intro z
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (iid ρ : Measure (Path ℝ)).map (siteMap mask z i ∘ (fun v => v i)) = _
    change (Measure.infinitePi (fun _ : ℤ => (ρ : Measure ℝ))).map
      (siteMap mask z i ∘ (fun v => v i)) = _
    rw [← Measure.map_map (measurable_siteMap mask z i) (measurable_pi_apply i), Measure.infinitePi_map_eval,
      ← ProbabilityMeasure.toMeasure_map, siteLaw_map]
  · let A (z : profiniteIntValue) := finiteKernelProduct (fun z => siteLaw mask ρ z) J z
    have hA : Measurable A :=
      measurableFiniteProduct (measurable_pi_iff.mpr (measurable_siteLaw mask ρ)) J
    apply conditional_of_product ρ _ A
      (measurable_pi_iff.mpr fun i : J => (measurable_pi_apply (i : ℤ)).comp (measurable_output mask))
      hA
    intro z
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    let f (v : Path ℝ) (i : ℤ) := siteMap mask z i (v i)
    have hfi := measurable_siteMap mask z
    have hf : Measurable f := measurable_pi_iff.mpr fun i => (hfi i).comp (measurable_pi_apply i)
    change (iid ρ : Measure (Path ℝ)).map (J.restrict ∘ f) = _
    rw [← Measure.map_map (Finset.measurable_restrict J) hf]
    change ((Measure.infinitePi (fun _ : ℤ => (ρ : Measure ℝ))).map f).map J.restrict = _
    rw [Measure.infinitePi_map_pi _ hfi, Measure.infinitePi_map_restrict]
    congr 1
    funext i
    rw [← ProbabilityMeasure.toMeasure_map, siteLaw_map]

private theorem lifted_stationary (mask : Bool) (ρ : ProbabilityMeasure ℝ) :
    Stationary ((sample ρ).map (fun x => pairPaths (background x) (output mask x))) := by
  apply stationary_pushforward (sample ρ)
    (residueTranslationPreserving.prod ((ShiftLimits.stationary_iff_measurePreserving _).mp
      (ShiftLimits.stationary_iid ρ)))
  · exact measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp (measurable_profiniteResiduePath.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_output mask))
  · intro x
    funext i
    apply Prod.ext (congrFun (profiniteResiduePath_translate x.1) i)
    have hr : residueValue 2 (translateValue 1 x.1) = residueValue 2 x.1 + 1 := by
      change ComplexShiftLimits.ResidueSpec.residue 2 (x.1 + (1 : ℤ)) = _
      rw [map_add, map_intCast]
      norm_num
    change siteMap mask (translateValue 1 x.1) i (x.2 (i + 1)) =
      siteMap mask x.1 (i + 1) (x.2 (i + 1))
    simp [siteMap, parity, hr, add_comm (1 : ZMod 2) (i : ZMod 2), add_assoc]

private theorem background_zero (ρ : ProbabilityMeasure ℝ) :
    processEntropy ((sample ρ).map background) = 0 := by
  change processEntropy ((sample ρ).map (ComplexShiftLimits.profiniteResiduePath ∘ Prod.fst)) = 0
  rw [← probabilityMap_comp _ measurable_fst measurable_profiniteResiduePath]
  have h : (sample ρ).map Prod.fst = (⟨haarValue, inferInstance⟩ : ProbabilityMeasure profiniteIntValue) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (haarValue.prod (iid ρ : Measure (Path ℝ))).map Prod.fst = haarValue
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [h]
  exact ComplexShiftLimits.profiniteResidueEntropyZero

private theorem measurable_lifted (mask : Bool) :
    Measurable (fun x => pairPaths (background x) (output mask x)) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp (measurable_profiniteResiduePath.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_output mask))

private theorem output_masked : output true = masked := by
  funext x i
  simp [output, siteMap, masked, ite_not]

private theorem mem_sign_support : ∀ᵐ x ∂(sample fairSign : Measure Sample),
    ∀ i : ℤ, x.2 i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  have hm : MeasurePreserving (fun x : Sample => x.2 i)
      (sample fairSign : Measure Sample) (fairSign : Measure ℝ) :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => (fairSign : Measure ℝ)) i).comp
      (MeasureTheory.measurePreserving_snd (μ := haarValue) (ν := (iid fairSign : Measure (Path ℝ))))
  have h0 : ∀ᵐ y ∂(fairSign : Measure ℝ), y ≠ 0 := by simp [fairSign]
  exact hm.quasiMeasurePreserving.ae h0

private theorem uniform_parity (r : ZMod 2) :
    haarValue {z | parity z = r} = (2 : ℝ≥0∞)⁻¹ :=
  (ResidueLimits.uniformResidues.2.2 haarValue).mp rfl 2 r

private theorem translate_zero (z : profiniteIntValue) : translateValue 0 z = z := by
  simp [translateValue, diagonalValue]

private def decodeParity (x : Path ℝ) : ZMod 2 := if x 0 = 0 then 1 else 0

private theorem measurable_decode : Measurable decodeParity :=
  Measurable.ite ((measurable_pi_apply 0) (measurableSet_singleton 0)) measurable_const measurable_const

theorem parityRecovery : parityRecoveryStatement := by
  have h : ∀ᵐ x ∂(sample fairSign : Measure Sample), ∀ i : ℤ,
      masked x i ≠ 0 ↔ parity x.1 + (i : ZMod 2) = 0 := by
    filter_upwards [mem_sign_support] with x hx
    intro i
    by_cases hi : parity x.1 + (i : ZMod 2) = 0 <;> simp [masked, hi, hx i]
  refine ⟨uniform_parity, h, decodeParity, measurable_decode, ?_⟩
  let F (x : Sample) := pairPaths (background x) (masked x)
  let V (x : Path (profiniteIntValue × ℝ)) : Path ℝ := fun i => (x i).2
  have hF : Measurable F := by simpa only [output_masked] using measurable_lifted true
  have hV : Measurable V := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).snd
  have hc : Measurable centreParity := parity_continuous.measurable.comp (measurable_pi_apply 0).fst
  change ∀ᵐ x ∂((sample fairSign).map F : Measure _), decodeParity (V x) = centreParity x
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hF.aemeasurable
    (measurableSet_eq_fun (measurable_decode.comp hV) hc)).mpr
  filter_upwards [h] with x hx
  change decodeParity (masked x) = parity (translateValue 0 x.1)
  rw [translate_zero]
  have he : masked x 0 ≠ 0 ↔ parity x.1 = 0 := by simpa using hx 0
  by_cases hz : parity x.1 = 0
  · simp [decodeParity, (he.mpr hz), hz]
  · have hx0 : masked x 0 = 0 := not_not.mp (mt he.mp hz)
    have hp : parity x.1 = 1 := by
      have : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
      exact this _ hz
    simp [decodeParity, hx0, hp]

private theorem lift_hypotheses :
    ∃ k : Path (profiniteIntValue × ℝ) → Path (ProbabilityMeasure ℝ),
      RecoveryHypotheses liftedSignLimit k ∧
      k =ᵐ[(liftedSignLimit : Measure (Path (profiniteIntValue × ℝ)))]
        fun x => siteLaw true fairSign (x 0).1 := by
  have hB : Measurable background := measurable_profiniteResiduePath.comp measurable_fst
  obtain ⟨g, hg, he, hrec⟩ :=
    (RecoveryBridge.realizationRecovery (sample fairSign) background (output true)
      hB (measurable_output true) (K true fairSign)).mp
      ⟨lifted_stationary true fairSign, background_zero fairSign, product_witness true fairSign⟩
  let g' (x : Path (profiniteIntValue × ℝ)) := g (fun h => (x h).1)
  have hg' : Measurable g' := hg.comp (measurable_pi_iff.mpr fun h => (measurable_pi_apply h).fst)
  have hs : Measurable (fun x : Path (profiniteIntValue × ℝ) => siteLaw true fairSign (x 0).1) :=
    measurable_pi_iff.mpr fun i => (measurable_siteLaw true fairSign i).comp (measurable_pi_apply 0).fst
  refine ⟨g', ?_, ?_⟩
  · change RecoveryHypotheses ( (sample fairSign).map
      (fun x => pairPaths (background x) (masked x))) g'
    rw [← output_masked]
    exact hrec
  · let F (x : Sample) := pairPaths (background x) (masked x)
    have hF : Measurable F := by simpa only [output_masked] using measurable_lifted true
    change ∀ᵐ x ∂((sample fairSign).map F : Measure _), g' x = siteLaw true fairSign (x 0).1
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hF.aemeasurable (measurableSet_pathKernelEq hg' hs)).mpr
    filter_upwards [he] with x hx
    change g (background x) = siteLaw true fairSign (translateValue 0 x.1)
    rw [translate_zero]
    exact hx.symm

private theorem parity_comap :
    MeasurableSpace.comap (fun x : Path (profiniteIntValue × ℝ) => siteLaw true fairSign (x 0).1)
        inferInstance = MeasurableSpace.comap centreParity inferInstance := by
  let f (r : ZMod 2) (i : ℤ) :=
    if r + (i : ZMod 2) = 0 then fairSign else diracProba (0 : ℝ)
  have hf : Measurable f := measurable_of_countable _
  have he : (fun x : Path (profiniteIntValue × ℝ) => siteLaw true fairSign (x 0).1) =
      f ∘ centreParity := by
    funext x i
    change (if true = true ∧ parity (x 0).1 + (i : ZMod 2) ≠ 0 then _ else _) = _
    simp only [true_and, ite_not]
    rfl
  rw [he, ← MeasurableSpace.comap_comp]
  apply le_antisymm (MeasurableSpace.comap_mono hf.comap_le)
  let D (p : Path (ProbabilityMeasure ℝ)) : ZMod 2 :=
    if (p 0 : Measure ℝ) {0} = 1 then 1 else 0
  have hD : Measurable D := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_eq_fun
      (((Measure.measurable_coe (measurableSet_singleton (0 : ℝ))).comp measurable_subtype_coe).comp
        (measurable_pi_apply 0)) measurable_const
  have hDF : D ∘ f = id := by
    funext r
    have hr : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases hr r with rfl | rfl <;>
      simp [D, f, fairSign, diracProba, Measure.dirac_apply']
  have hleft : Measurable[MeasurableSpace.comap f inferInstance] (id : ZMod 2 → ZMod 2) := by
    rw [← hDF]
    exact hD.comp (Measurable.of_comap_le le_rfl)
  exact MeasurableSpace.comap_mono (by simpa using hleft.comap_le)

theorem pinsker : pinskerStatement := by
  obtain ⟨k, hk, he⟩ := lift_hypotheses
  refine ⟨?_, ?_⟩
  · let F (x : Sample) := pairPaths (background x) (masked x)
    let V (x : Path (profiniteIntValue × ℝ)) : Path ℝ := fun i => (x i).2
    have hF : Measurable F := by simpa only [output_masked] using measurable_lifted true
    have hV : Measurable V := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).snd
    change ((sample fairSign).map F).map V = signLimit
    rw [probabilityMap_comp _ hF hV]
    rfl
  have h := ComplexShiftLimits.RecoverPinsker.pinsker liftedSignLimit k hk
  rw [show kernelField (liftedSignLimit : Measure _) k = observedField (liftedSignLimit : Measure _) k univ from rfl,
    observedCongr he, observed_all, parity_comap] at h
  exact h

private theorem entropy_fair : atomicEntropy fairSign = 1 := by
  have h₁ : (fairSign : Measure ℝ) {1} = (2 : ℝ≥0∞)⁻¹ := by
    norm_num [fairSign, Measure.dirac_apply', Pi.single_apply, smul_eq_mul]
  have h₂ : (fairSign : Measure ℝ) {-1} = (2 : ℝ≥0∞)⁻¹ := by
    norm_num [fairSign, Measure.dirac_apply', Pi.single_apply, smul_eq_mul]
  have hb : ENNReal.ofReal (-Real.logb 2 (((2 : ℝ≥0∞)⁻¹).toReal)) = 1 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num), neg_neg, ENNReal.ofReal_one]
  have hi {r : ℝ} (hr : (fairSign : Measure ℝ) {r} = (2 : ℝ≥0∞)⁻¹) :
      pointInformation fairSign r = 1 := by
    unfold pointInformation
    rw [hr, ite_eq_right (by norm_num), hb]
  unfold atomicEntropy
  change (∫⁻ x, pointInformation fairSign x
    ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1)) = 1
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, hi h₁, hi h₂, smul_eq_mul, mul_one, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem entropy_zero : atomicEntropy (diracProba (0 : ℝ)) = 0 := by
  unfold atomicEntropy
  change (∫⁻ x, pointInformation (diracProba (0 : ℝ)) x ∂Measure.dirac 0) = 0
  rw [lintegral_dirac]
  simp [pointInformation, diracProba]

private theorem entropy_normal : atomicEntropy standardNormal = ⊤ := by
  simp [atomicEntropy, pointInformation, standardNormal, normal_singleton]

private theorem entropy_formula (mask : Bool) (ρ : ProbabilityMeasure ℝ) :
    processEntropy ((sample ρ).map (output mask)) =
      ∫⁻ x, atomicEntropy (K mask ρ x 0) ∂(sample ρ : Measure Sample).completion := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ :=
    KernelRecovery.realizedRecovery (sample ρ) background (output mask)
      (measurable_profiniteResiduePath.comp measurable_fst) (measurable_output mask)
      (lifted_stationary mask ρ) (background_zero ρ) (K mask ρ) (product_witness mask ρ)
  exact h

theorem entropy : entropyStatement := by
  constructor
  · rw [signLimit, ← output_masked, entropy_formula]
    have h : (fun x : Sample => atomicEntropy (K true fairSign x 0)) =
        (Prod.fst ⁻¹' {z | parity z = 0}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x
      by_cases hz : parity x.1 = 0 <;>
        simp [K, siteLaw, hz, entropy_fair, entropy_zero]
    have hM : MeasurableSet ((Prod.fst : Sample → _) ⁻¹' {z | parity z = 0}) :=
      measurable_fst parity_open.measurableSet
    calc
      _ = ∫⁻ x, (Prod.fst ⁻¹' {z | parity z = 0}).indicator (fun _ => (1 : ℝ≥0∞)) x
          ∂(sample fairSign : Measure Sample).completion :=
        congrArg (lintegral (sample fairSign : Measure Sample).completion) h
      _ = ∫⁻ x, (Prod.fst ⁻¹' {z | parity z = 0}).indicator (fun _ => (1 : ℝ≥0∞)) x
          ∂(sample fairSign : Measure Sample) :=
        lintegral_completion_eq _ (measurable_const.indicator hM)
      _ = (sample fairSign : Measure Sample) (Prod.fst ⁻¹' {z | parity z = 0}) :=
        lintegral_indicator_one hM
      _ = _ := ((measurePreserving_fst (μ := haarValue) (ν := (iid fairSign : Measure (Path ℝ)))).measure_preimage
        parity_open.measurableSet.nullMeasurableSet).trans (uniform_parity 0)
  · have ht : (sample standardNormal).map (output false) = gaussianLimit := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact (MeasureTheory.measurePreserving_snd (μ := haarValue)
        (ν := (gaussianLimit : Measure (Path ℝ)))).map_eq
    rw [← ht, entropy_formula]
    have hμ : (sample standardNormal : Measure Sample).completion univ = 1 :=
      (Measure.completion_apply _ _).trans (measure_univ (μ := (sample standardNormal : Measure Sample)))
    simp [K, siteLaw, entropy_normal, hμ]

end
end ArithmeticShiftLaws.ParitySign
