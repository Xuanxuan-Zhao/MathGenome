import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalIIDSampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbitClosure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.OrbitCoordinates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimePowerTranslate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompensatedSeries
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeIncrements
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SupportModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitCocycle
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartialDilations
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExtendZero
import Mathlib.Probability.Independence.InfinitePi
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalLimitBridges
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.RationalIIDSampling

open CoreSpec ResidueSpecs RetainedModuleSpec PartialDilationsSpec ExtendedOrbitSpec
open RotatedScaleSpec RationalProductsSpec RationalNoiseSpec ScaleEquationSpec ScaleReadingsSpec
open LawOrbitSpec OrbitCoordinatesSpec PrimeIncrementsSpec UnitCocycleSpec
open RationalLimitBridgesSpec RationalIIDSamplingSpec

noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

open private exists_small_prime_product digit_zero_eq
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExtendZero

private theorem ae_largePrimeDivisor (c : ℝ) :
    ∀ᵐ z ∂haarValue, ∃ p : Nat.Primes, c < (p.val : ℝ) ∧
      @dividesValue p.val ⟨p.property.ne_zero⟩ z := by
  apply ae_iff.mpr
  apply le_antisymm _ bot_le
  apply le_of_not_gt
  intro hδ
  obtain ⟨S, hS, hm⟩ := exists_small_prime_product c hδ
  let digit (i : Nat.Primes × ℕ) := ComplexShiftLimits.ResidueSpec.digit i.1 i.2
  let e : Nat.Primes ↪ Nat.Primes × ℕ :=
    ⟨fun p => (p, 0), fun _ _ h => congrArg Prod.fst h⟩
  let A : Set profiniteIntValue := ⋂ i ∈ S.map e, digit i ⁻¹' ({0}ᶜ : Set (ZMod i.1.val))
  have hsub : {z : profiniteIntValue | ¬ ∃ p : Nat.Primes, c < (p.val : ℝ) ∧
      @dividesValue p.val ⟨p.property.ne_zero⟩ z} ⊆ A := by
    intro z hz
    simp only [A, mem_iInter, Finset.mem_map, mem_preimage, mem_compl_iff, mem_singleton_iff]
    rintro _ ⟨p, hp, rfl⟩ hpz
    apply hz
    refine ⟨p, hS p hp, ?_⟩
    change digit (e p) z = 0 at hpz
    change ComplexShiftLimits.ResidueSpec.residue p.val z = 0
    rw [← digit_zero_eq p z]
    exact hpz
  have hs := measure_mono (μ := haarValue) hsub
  obtain ⟨hind, hu⟩ := ComplexShiftLimits.ResidueHaar.digitLaws
  change iIndepFun digit haarValue at hind
  rw [show haarValue A = ∏ p ∈ S, (1 - (p.val : ℝ≥0∞)⁻¹) by
    dsimp only [A]
    rw [hind.measure_inter_preimage_eq_mul (S.map e)
      (fun _ _ => (measurableSet_singleton _).compl), Finset.prod_map]
    apply Finset.prod_congr rfl
    intro p _
    change ComplexShiftLimits.ResidueSpec.residueHaar
      (ComplexShiftLimits.ResidueSpec.digit p 0 ⁻¹' ({0}ᶜ : Set (ZMod p.val))) = _
    rw [← Measure.map_apply (ComplexShiftLimits.measurableDigit p 0)
      (measurableSet_singleton (0 : ZMod p.val)).compl,
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hu, measure_univ]] at hs
  exact (not_lt_of_ge hs) hm

private theorem ae_primeDivision
    (P : Space → Prop)
    (hP : ∀ᵐ x ∂(ambientMeasure.restrict (window 1)), P x)
    (hp : ∀ p : Nat.Primes,
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain p.val)),
        P (dilation 1 p.val x) → P x) :
    ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), P x := by
  let E : Set Space := univ ×ˢ Ioi (0 : ℝ)
  have hlim : ∀ᵐ x ∂(ambientMeasure.restrict E), ∀ n : ℕ, ∃ p : Nat.Primes,
      (n : ℝ) < (p.val : ℝ) ∧ @dividesValue p.val ⟨p.property.ne_zero⟩ x.1 := by
    refine Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) ?_
    apply ae_all_iff.mpr
    intro n
    exact Measure.quasiMeasurePreserving_fst.ae (ae_largePrimeDivisor (n : ℝ))
  have hback (p : Nat.Primes) :
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      ∀ᵐ x ∂(ambientMeasure.restrict E),
        x ∈ positiveDomain p.val → x.2 < (p.val : ℝ) → P x := by
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    have hP' : ∀ᵐ y ∂(ambientMeasure.restrict (positiveDomain 1)),
        y ∈ window 1 → P y := by
      have hwin : MeasurableSet (window 1) := MeasurableSet.univ.prod measurableSet_Ioo
      apply (ae_restrict_iff' hwin).mp
      rw [Measure.restrict_restrict hwin]
      have he : window 1 ∩ positiveDomain 1 = window 1 := by
        apply inter_eq_left.mpr
        intro x hx
        exact ⟨Subsingleton.elim _ _, hx.2.1⟩
      simpa only [he] using hP
    have hpull := (PartialDilations.positiveDilation 1 p.val).2.2.quasiMeasurePreserving.ae hP'
    have hz : MeasurableSet (positiveDomain p.val) :=
      (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber p.val 0).1.measurableSet.prod measurableSet_Ioi
    apply (ae_restrict_iff' hz).mp
    rw [Measure.restrict_restrict hz, inter_eq_left.mpr (show positiveDomain p.val ⊆ E from
      fun x hx => ⟨mem_univ _, hx.2⟩)]
    filter_upwards [hp p, hpull, ae_restrict_mem hz] with x h₁ h₂ hx hlt
    apply h₁
    apply h₂
    have hx0 : 0 < x.2 := hx.2
    have hpp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    refine ⟨mem_univ _, ?_, ?_⟩
    · change 0 < ratio 1 p.val * x.2
      simp only [ratio, Nat.cast_one, one_div]
      exact mul_pos (inv_pos.mpr hpp) hx0
    · change ratio 1 p.val * x.2 < (1 : ℕ+).val
      simp only [ratio, Nat.cast_one, PNat.val_ofNat, one_div, inv_mul_eq_div]
      exact (div_lt_one hpp).mpr hlt
  filter_upwards [hlim, ae_all_iff.mpr hback,
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi : MeasurableSet E)] with x h₁ h₂ hx
  obtain ⟨n, hn⟩ := exists_nat_gt x.2
  obtain ⟨p, hp', hd⟩ := h₁ n
  exact h₂ p ⟨hd, hx.2⟩ (hn.trans hp')


private theorem restrict_positive_rescaling
    {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (labels : PrimePowerLabels B) (ρ : Kernel Space E) [IsMarkovKernel ρ]
    (h : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
        ρ (dilation c d x) = pushLaw (ρ x) (rescalingMultiplier labels c d x.1)) :
    SatisfiesRescaling labels ρ := by
  intro c d _ _ hcd
  have hsub : domain c d 1 ⊆ positiveDomain d := fun _ hx => ⟨hx.1, hx.2.1⟩
  exact (h c d hcd).filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))

open private map_translate from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
open private translate_units_mul from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbitClosure

private theorem window_one : window 1 = univ ×ˢ Ioo (0 : ℝ) 1 := by
  simp [window]

private theorem positiveOrbit :
  ∀ {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (A : PrimePowerLabels B) (ρ : Kernel Space E) [IsMarkovKernel ρ],
    (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
        ρ (dilation c d x) = pushLaw (ρ x) (rescalingMultiplier A c d x.1)) →
    ∃ S : Submodule B E,
      (∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))),
        SupportModuleSpec.supportModule B (ρ x) = S) ∧
      (S = ⊥ → ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))),
        ρ x = Measure.dirac 0) ∧
      (S ≠ ⊥ →
        let D := imageAlgebra S
        let labels := mapLabels (actionHom S).rangeRestrict.toRingHom A
        ∃ (ν : ProbabilityMeasure S) (K : Subgroup Dˣ) (hK : K.Normal),
          letI := hK
          ∃ (a b : ℕ)
          (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)),
          Generates D ν ∧ IsCompact (K : Set Dˣ) ∧
          (∀ g : Dˣ, g ∈ K ↔ LawOrbitSpec.translate D ν (g : D) = ν) ∧
          ∃ (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))
            (B₀ : profiniteIntValue → GStar a b) (k : GStar a b),
            Continuous γ ∧ FactorsThroughResidue ψ ∧ energy (D := imageAlgebra S) (K := K) e labels γ ψ < ⊤ ∧
            Measurable B₀ ∧ TendstoInMeasure haarValue (compensatedSum (D := imageAlgebra S) (K := K) e labels γ ψ) atTop B₀ ∧
            let f := fun x => CompensatedSeriesSpec.translate γ ψ B₀ x + k
            Measurable f ∧
            (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
              ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
                f (dilation c d x) - f x = additiveIncrement (D := imageAlgebra S) (K := K) e labels c d x.1) ∧
            (∃ rep : GStar a b → Dˣ, @Measurable _ _ _ (borel Dˣ) rep ∧
              Function.RightInverse rep (unitClass e)) ∧
            ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), ∀ g : Dˣ,
              (e (QuotientGroup.mk g)).toAdd = f x →
                ρ x = Measure.map Subtype.val (LawOrbitSpec.translate D ν (g : D) : Measure S)) := by
  intro B E _ _ _ _ _ _ _ _ _ _ A ρ hρ hres
  obtain ⟨S, hS, hzero, hcapital⟩ := LawOrbit.fixedLaw A ρ
    (restrict_positive_rescaling A ρ hres)
  have hsupport : ∀ᵐ z ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))),
      SupportModuleSpec.supportModule B (ρ z) = S := by
    apply ae_primeDivision _ (by simpa only [window_one] using hS)
    intro p
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    filter_upwards [hres 1 p.val (Nat.coprime_one_left _)] with x hx hy
    rw [hx, SupportModule.supportModulePushLaw] at hy
    exact hy
  refine ⟨S, hsupport, ?_, ?_⟩
  · intro hbot
    filter_upwards [hsupport] with x hx
    letI : IsProbabilityMeasure (ρ x) := hρ.isProbabilityMeasure x
    exact SupportModule.supportModuleBot (ρ x) (hx.trans hbot)
  · intro hne
    obtain ⟨ν, K, hK, hν, hstab, hcompact, e, he, b, hb, hlaw, hcov, _⟩ := hcapital hne
    letI := hK
    let D := imageAlgebra S
    let L := (actionHom S).rangeRestrict.toRingHom
    let labels := mapLabels L A
    letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
    letI : FiniteDimensional ℂ S :=
      inferInstanceAs (FiniteDimensional ℂ ↥(S.restrictScalars ℂ))
    letI : FiniteDimensional ℂ D := inferInstanceAs (FiniteDimensional ℂ ↥(imageAlgebra S))
    letI : MeasurableSpace Dˣ := borel Dˣ
    letI : MeasurableSpace (Dˣ ⧸ K) := borel (Dˣ ⧸ K)
    haveI : BorelSpace (Dˣ ⧸ K) := ⟨rfl⟩
    letI : IsTopologicalAddGroup D := inferInstanceAs (IsTopologicalAddGroup ↥D.toSubmodule)
    letI : ContinuousSMul ℂ D := inferInstanceAs (ContinuousSMul ℂ ↥D.toSubmodule)
    letI : IsModuleTopology ℂ D := IsModuleTopology.iso
      (Module.finBasis ℂ D).equivFun.toContinuousLinearEquiv.symm
    obtain ⟨a, d, q, rep, hrep, hr⟩ :=
      OrbitCoordinates.quotientCoordinates D (Module.finrank_pos (R := ℂ)) K hcompact
    let f₀ (x : Space) : GStar a d := (q (b x)).toAdd
    let C : Dˣ →* Multiplicative (GStar a d) :=
      q.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' K)
    have hm (x y : Dˣ) : unitClass q (x * y) = unitClass q x + unitClass q y :=
      congrArg Multiplicative.toAdd (C.map_mul x y)
    have hf₀ : Measurable f₀ :=
      (show Continuous (fun x : Dˣ ⧸ K => (q x).toAdd) from q.continuous).measurable.comp hb
    have hinc (c d' : ℕ) [NeZero d'] (z : profiniteIntValue) :
        additiveIncrement q labels c d' z =
          unitClass q (imageUnit S (rescalingMultiplier A c d' z)) :=
      PrimeIncrements.additiveIncrement_eq_unitClass q L A c d' z
    have hsol : SatisfiesAdditiveRescaling q labels f₀ := by
      intro c d' _ _ hcd
      filter_upwards [hcov c d' hcd] with x hx
      change (q (b (dilation c d' x))).toAdd - (q (b x)).toAdd = _
      rw [hx, map_mul]
      change f₀ x + unitClass q (imageUnit S (rescalingMultiplier A c d' x.1)) - f₀ x = _
      rw [hinc, add_sub_cancel_left]
    obtain ⟨γ, ψ, hγ, hψ, henergy⟩ :=
      (PrimePowerTranslate.criterion q labels).mp ⟨f₀, hf₀, hsol⟩
    obtain ⟨F, hF, hlim, hformula⟩ :=
      PrimePowerTranslate.formula q labels γ ψ hγ hψ henergy
    obtain ⟨k, hk⟩ := (hformula f₀ hf₀).mp hsol
    let f (x : Space) := CompensatedSeriesSpec.translate γ ψ F x + k
    obtain ⟨hf, hincr, _, _, _⟩ :=
      CompensatedSeries.construction q labels γ ψ hγ hψ F hF hlim
    have hinc' (c d' : ℕ) [NeZero c] [NeZero d'] (hcd : c.Coprime d') :
        ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d')),
          f (dilation c d' x) - f x = additiveIncrement q labels c d' x.1 := by
      filter_upwards [hincr c d' hcd] with x hx
      simpa only [f, add_sub_add_right_eq_sub] using hx
    refine ⟨ν, K, hK, a, d, q, hν, hcompact, hstab, γ, ψ, F, k, hγ, hψ, henergy, hF,
      hlim, hf.add_const k, hinc', ⟨rep, hrep, hr⟩, ?_⟩
    change ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), ∀ g : Dˣ,
      unitClass q g = f x → ρ x = _
    have hbase : ∀ᵐ x ∂(ambientMeasure.restrict (window 1)), ∀ g : Dˣ,
        unitClass q g = f x →
        ρ x = Measure.map Subtype.val (LawOrbitSpec.translate D ν (g : D) : Measure S) := by
      rw [window_one]
      filter_upwards [hk, hlaw] with x hx hy g hg
      have heq' : QuotientGroup.mk g = b x := q.injective (Multiplicative.toAdd.injective (hg.trans hx.symm))
      rw [hy, ← heq', he]
    apply ae_primeDivision _ hbase
    intro p
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    have hc := Nat.coprime_one_left p.val
    filter_upwards [hres 1 p.val hc, hinc' 1 p.val hc] with x hρ' hf' hlocal g hg
    let v := rescalingMultiplier A 1 p.val x.1
    have he' : unitClass q (g * imageUnit S v) = f (dilation 1 p.val x) := by
      rw [hm, hg, ← hinc]
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp hf').symm
    rw [hρ'] at hlocal
    have hh := hlocal (g * imageUnit S v) he'
    have hmul : pushLaw (Measure.map Subtype.val (LawOrbitSpec.translate D ν (g : D) : Measure S)) v =
        Measure.map Subtype.val (LawOrbitSpec.translate D ν (↑(g * imageUnit S v) : D) : Measure S) := by
      rw [← map_translate, translate_units_mul, mul_comm]
    rw [← hmul] at hh
    have hinv (y : E) : (↑v⁻¹ : B) • ((v : B) • y) = y := by
      rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    change pushLaw (ρ x) v =
      pushLaw (Measure.map Subtype.val (LawOrbitSpec.translate D ν (g : D) : Measure S)) v at hh
    have hundo := congrArg (Measure.map (fun y : E => (↑v⁻¹ : B) • y)) hh
    have hid : (fun y : E => (↑v⁻¹ : B) • y) ∘ (fun y : E => (v : B) • y) = id :=
      funext hinv
    simpa only [pushLaw, Measure.map_map (UnitCocycle.measurableAction v⁻¹)
      (UnitCocycle.measurableAction v), hid, Measure.map_id] using hundo


private theorem conditionalEvent
    {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [mY : MeasurableSpace Y]
    {μ : Measure Ω} {field : MeasurableSpace Ω} {y : Ω → Y}
    {k : Ω → ProbabilityMeasure Y} (hk : @IsConditionalLaw Ω Y mΩ mY μ field y k)
    {s : Set Y} (hs : MeasurableSet s) {t : Set Ω} (ht : MeasurableSet[field] t)
    {a : ℝ≥0∞} (ha : ∀ᵐ x ∂μ, (k x : Measure Y) s = a) :
    μ (t ∩ y ⁻¹' s) = a * μ t := by
  letI : MeasurableSpace Ω := mΩ
  have ha' : ∀ᵐ x : NullMeasurableSpace Ω μ ∂μ.completion.restrict t,
      (k x : Measure Y) s = a :=
    (show ∀ᵐ x : NullMeasurableSpace Ω μ ∂μ.completion, (k x : Measure Y) s = a from ha).filter_mono
      (ae_mono Measure.restrict_le_self)
  have h := (hk.2 s hs t ht).symm
  rw [lintegral_congr_ae ha', lintegral_const] at h
  calc
    μ (t ∩ y ⁻¹' s) = μ.completion (t ∩ y ⁻¹' s) := rfl
    _ = a * (μ.completion.restrict t) univ := h
    _ = a * μ.completion t := congrArg (a * ·)
      (Measure.restrict_apply_univ (μ := μ.completion) (t : Set (NullMeasurableSpace Ω μ)))
    _ = a * μ t := rfl

private theorem conditionalMarginalEvent
    {Ω I Y : Type*} [mΩ : MeasurableSpace Ω] [mY : MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {field : MeasurableSpace Ω}
    {y : Ω → I → Y} {k : I → Ω → ProbabilityMeasure Y}
    (hk : @IsConditionalLaw Ω (I → Y) mΩ MeasurableSpace.pi μ field y
      (fun x => ⟨Measure.infinitePi (fun i => (k i x : Measure Y)), inferInstance⟩))
    (i : I) {s : Set Y} (hs : MeasurableSet s) {a : ℝ≥0∞}
    (ha : ∀ᵐ x ∂μ, (k i x : Measure Y) s = a) :
    μ ((fun x => y x i) ⁻¹' s) = a := by
  letI : MeasurableSpace Ω := mΩ
  have he := conditionalEvent hk ((measurable_pi_apply i) hs)
    (t := univ) MeasurableSet.univ (a := a) (by
      filter_upwards [ha] with x hx
      change (Measure.infinitePi (fun j => (k j x : Measure Y))) (Function.eval i ⁻¹' s) = a
      rw [← Measure.map_apply (measurable_pi_apply i) hs, Measure.infinitePi_map_eval]
      exact hx)
  simpa only [univ_inter, measure_univ, mul_one, preimage_preimage, Function.comp_def] using he

private theorem independentOfBackground
    {Ω Y B : Type*} [mΩ : MeasurableSpace Ω] [mY : MeasurableSpace Y] [mB : MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {field : MeasurableSpace Ω}
    {y : Ω → Y} {bg : Ω → B} {k : Ω → ProbabilityMeasure Y}
    (hy : @Measurable Ω Y mΩ mY y) (hb : Measurable[field] bg)
    (hk : @IsConditionalLaw Ω Y mΩ mY μ field y k) (ν : Measure Y)
    (hν : ∀ᵐ x ∂μ, (k x : Measure Y) = ν) :
    @IndepFun Ω Y B mΩ mY mB y bg μ ∧ @Measure.map Ω Y mΩ mY y μ = ν := by
  letI : MeasurableSpace Ω := mΩ
  have hmap : Measure.map y μ = ν := by
    ext s hs
    rw [Measure.map_apply hy hs]
    have he := conditionalEvent hk hs (t := univ) MeasurableSet.univ
      (hν.mono fun x hx => congrArg (fun M : Measure Y => M s) hx)
    simpa using he
  refine ⟨indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_, hmap⟩
  intro s t hs ht
  rw [inter_comm, conditionalEvent hk hs (hb ht)
    (hν.mono fun x hx => congrArg (fun M : Measure Y => M s) hx),
    ← hmap, Measure.map_apply hy hs]

section Inverse

variable {B E : Type*} [CommRing B] [Algebra ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]

private def retract (S : Submodule B E) (y : E) : S := by
  classical
  exact if h : y ∈ S then ⟨y, h⟩ else 0

omit [Algebra ℂ B] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E] in
private theorem retract_coe (S : Submodule B E) (y : S) : retract S y.val = y := by
  simp [retract, y.property]

private theorem measurable_retract (S : Submodule B E) : Measurable (retract S) := by
  have hS : IsClosed (S : Set E) := (S.restrictScalars ℂ).closed_of_finiteDimensional
  classical
  exact Measurable.dite (f := (id : S → S)) (g := fun _ => 0)
    measurable_id measurable_const hS.measurableSet

private def undo (S : Submodule B E) (g : (imageAlgebra S)ˣ) (y : E) : S :=
  ((g⁻¹ : (imageAlgebra S)ˣ) : imageAlgebra S) • retract S y

private theorem measurable_undo (S : Submodule B E) :
    letI : MeasurableSpace (imageAlgebra S)ˣ := borel _
    Measurable (fun p : (imageAlgebra S)ˣ × E => undo S p.1 p.2) := by
  letI : MeasurableSpace (imageAlgebra S)ˣ := borel _
  letI : BorelSpace (imageAlgebra S)ˣ := ⟨rfl⟩
  have hm : Continuous (fun g : (imageAlgebra S)ˣ => (↑(↑g⁻¹ : imageAlgebra S) : S →L[ℂ] S)) :=
    continuous_subtype_val.comp Units.continuous_coe_inv
  have hEval : Continuous (fun p : (S →L[ℂ] S) × S => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hEval.measurable.comp
    ((hm.measurable.comp measurable_fst).prodMk ((measurable_retract S).comp measurable_snd))

private theorem map_undo (S : Submodule B E) (g : (imageAlgebra S)ˣ) (ν : ProbabilityMeasure S) :
    Measure.map (undo S g)
      (Measure.map Subtype.val (LawOrbitSpec.translate (imageAlgebra S) ν (g : imageAlgebra S) :
        Measure S)) = (ν : Measure S) := by
  have hm : Measurable (undo S g) := (measurable_undo S).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map hm measurable_subtype_coe]
  change Measure.map (undo S g ∘ Subtype.val)
    (Measure.map (g : imageAlgebra S).val (ν : Measure S)) = _
  rw [Measure.map_map (hm.comp measurable_subtype_coe) (g : imageAlgebra S).val.continuous.measurable]
  have hcomp : (undo S g ∘ Subtype.val) ∘ (g : imageAlgebra S).val = id := by
    funext y
    change ((↑g⁻¹ : imageAlgebra S) • retract S ((g : imageAlgebra S) • y).val) = y
    rw [retract_coe, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [hcomp, Measure.map_id]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem undo_spec (S : Submodule B E) (g : (imageAlgebra S)ˣ) {y : E} (hy : y ∈ S) :
    (((g : imageAlgebra S) • undo S g y) : S).val = y := by
  change (((g : imageAlgebra S) • ((↑g⁻¹ : imageAlgebra S) • retract S y)) : S).val = y
  rw [← mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  simp [retract, hy]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem imageUnit_apply_coe (S : Submodule B E) (v : Bˣ) (y : S) :
    ((imageUnit S v : imageAlgebra S).val y).val = (v : B) • y.val := rfl

end Inverse


open private action_scalar finiteDimensional_retained from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit

theorem commonNoise_conditional.{u} :
    aeLocalBaseStatement.{u} →
    conditionalRotatedPathStatement.{u} →
    conditionalMappedPiStatement.{0,0,0,0,0} →
    commonNoiseStatement.{u} := by
  classical
  intro localBase rotatedLaw mapPi
  intro A _ _ _ W D G V m r b act hact C P ρ hρ hmarg hproduct hgraph hH hOne hrescale
  let E₀ := Coordinates m r
  let e : E₀ ≃ₗ[ℂ] E D G V r := b.constr ℂ
  let hom : B D G →+* Module.End ℂ E₀ :=
    e.symm.conjRingEquiv.toRingHom.comp (RetainedModule.rightAction D G act r)
  letI mod : Module (B D G) E₀ := Module.compHom _ hom
  have hs (c : ℂ) (y : E₀) : (algebraMap ℂ (B D G) c) • y = c • y := by
    apply e.injective
    change e (e.symm ((e y).comp (act (algebraMap ℂ (B D G) c)))) = _
    rw [LinearEquiv.apply_symm_apply, map_smul]
    ext x i
    simp [action_scalar D G V act hact]
  letI tower : IsScalarTower ℂ (B D G) E₀ := ⟨fun c a y => by
    rw [Algebra.smul_def, mul_smul, hs]⟩
  have hcoord (a : (B D G)ˣ) (y : E₀) :
      (a : B D G) • y = coordinateAction b act a y := by
    change e.symm ((e y).comp (act (a : B D G))) = _
    funext k
    change (b.constr ℂ).symm ((e y).comp (act (a : B D G))) k = _
    rw [Module.Basis.constr_symm_apply]
    change (b.constr ℂ y) (act (a : B D G) (b k)) = _
    simp [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, coordinateAction]
  letI : FiniteDimensional ℂ (B D G) := finiteDimensional_retained D G
  let labels := primePowerLabels D G hH hOne C
  have hres : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
        ρ (dilation c d x) = pushLaw (ρ x) (rescalingMultiplier labels c d x.1) := by
    intro c d _ _ hcd
    filter_upwards [hrescale c d hcd] with x hx
    rw [hx, pushLaw]
    congr 1
    funext y
    exact (hcoord _ y).symm
  obtain ⟨S, hS, hzero, hnonzero⟩ := positiveOrbit labels ρ hres
  let Ω := RationalSample D G m r
  let μ : Measure Ω := P
  let BG := rationalBackground (D := D) (G := G) (m := m) (r := r)
  let field := completedField μ (MeasurableSpace.comap BG inferInstance)
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let Y : Ω → ℚ → E₀ := rotated
  let k (s : ℚ) (x : Ω) : ProbabilityMeasure E₀ := ⟨ρ (localPrimitiveBase s x.1), inferInstance⟩
  have hcond : IsConditionalLaw μ field Y
      (fun x => ⟨Measure.infinitePi (fun s => (k s x : Measure E₀)), inferInstance⟩) :=
    rotatedLaw P ρ hproduct
  have hlocal (s : ℚ) (p : Space → Prop)
      (hp : ∀ᵐ z ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), p z) :
      ∀ᵐ x ∂μ, p (localPrimitiveBase s x.1) := localBase μ hmarg s p hp
  refine ⟨act, hact, mod, tower, hcoord, hH, hOne, S, hS, ?_, ?_⟩
  · intro hb
    have hzero' := hzero hb
    refine ⟨hzero', ?_⟩
    have hY0 (s : ℚ) : ∀ᵐ x ∂μ, Y x s = 0 := by
      apply ae_iff.mpr
      apply conditionalMarginalEvent hcond s (measurableSet_singleton (0 : E₀)).compl
      filter_upwards [hlocal s _ hzero'] with x hx
      change ρ (localPrimitiveBase s x.1) ({0}ᶜ : Set E₀) = 0
      rw [hx, Measure.dirac_apply' _ (measurableSet_singleton (0 : E₀)).compl]
      simp
    filter_upwards [ae_all_iff.mpr hY0, hgraph] with x hy hx s
    rw [hx s, show rotated x s = 0 from hy s, ← hcoord, smul_zero]
  · intro hne
    obtain ⟨ν, K, hK, a, d, q, _, hcompact, hstab, γ, ψ, F, c,
      hγ, hψ, henergy, hF, hlim, hf, _, ⟨rep, hrep, hr⟩, hlaw⟩ := hnonzero hne
    letI := hK
    let D' := imageAlgebra S
    letI : MeasurableSpace D'ˣ := borel D'ˣ
    let f (z : Space) := CompensatedSeriesSpec.translate γ ψ F z + c
    refine ⟨ν, K, hK, a, d, q, γ, ψ, F, c, hstab, hcompact, hγ, hψ, henergy, hF, hlim,
      ⟨rep ∘ f, hrep.comp hf, Eventually.of_forall fun z => hr (f z)⟩, ?_⟩
    intro g hg hclass
    have hlaw' : ∀ᵐ z ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))),
        ρ z = Measure.map Subtype.val (LawOrbitSpec.translate D' ν (g z : D') : Measure S) := by
      filter_upwards [hlaw, hclass] with z hz hgz
      exact hz (g z) hgz
    refine ⟨hlaw', ?_⟩
    have hsite (s : ℚ) := hlocal s _ hlaw'
    have hY : Measurable Y := Measurable.of_eval fun s =>
      measurable_snd.snd.fst.comp ((measurable_pi_apply s).comp measurable_snd)
    have hBG : Measurable BG := measurable_fst.prodMk (Measurable.of_eval fun s =>
      measurable_snd.snd.snd.comp ((measurable_pi_apply s).comp measurable_snd))
    have hBGf : Measurable[field] BG :=
      (comap_measurable BG).mono le_eventuallyMeasurableSpace le_rfl
    have hfield : field ≤ @NullMeasurableSpace.instMeasurableSpace Ω Prod.instMeasurableSpace μ :=
      fun _ ⟨t, ht, he⟩ => ⟨t, hBG.comap_le t ht, he⟩
    have hbase (s : ℚ) : Measurable (localPrimitiveBase s) := by
      have hz : Continuous (primitiveResidue s) := by
        change Continuous (fun z : profiniteIntValue => s.den • z + diagonalValue s.num)
        simp only [nsmul_eq_mul]
        exact (continuous_const.mul continuous_id).add continuous_const
      have hu : Continuous (primitivePosition s) := continuous_const.mul continuous_id
      exact hz.measurable.prodMap hu.measurable
    let Fsite (s : ℚ) (p : Space × E₀) : S := undo S (g (localPrimitiveBase s p.1)) p.2
    have hFsite (s : ℚ) : Measurable (Fsite s) :=
      (measurable_undo S).comp (((hg.comp (hbase s)).comp measurable_fst).prodMk measurable_snd)
    let noise (x : Ω) (s : ℚ) : S := Fsite s (x.1, Y x s)
    have hnoise : Measurable noise :=
      Measurable.of_eval fun s => (hFsite s).comp (measurable_fst.prodMk ((measurable_pi_apply s).comp hY))
    have hnoiseCond := mapPi P field hfield (fun x : Ω => x.1)
      hBGf.fst Y hY k hcond Fsite hFsite
    have hproductConst : ∀ᵐ x ∂μ,
        Measure.infinitePi (fun s => Measure.map (fun y => Fsite s (x.1, y)) (k s x : Measure E₀)) =
          Measure.infinitePi (fun _ : ℚ => (ν : Measure S)) := by
      filter_upwards [ae_all_iff.mpr hsite] with x hx
      congr 1
      funext s
      change Measure.map (undo S (g (localPrimitiveBase s x.1))) (ρ (localPrimitiveBase s x.1)) = _
      rw [hx s, map_undo]
    obtain ⟨hind, hmap⟩ := independentOfBackground (μ := μ) (field := field) (bg := BG)
      hnoise hBGf hnoiseCond _ hproductConst
    have hMarginal (s : ℚ) : Measure.map (fun x => noise x s) μ = (ν : Measure S) := calc
      _ = Measure.map (Function.eval s) (Measure.map noise μ) :=
        (Measure.map_map (measurable_pi_apply s) hnoise).symm
      _ = Measure.map (Function.eval s) (Measure.infinitePi (fun _ : ℚ => (ν : Measure S))) :=
        congrArg (Measure.map (Function.eval s)) hmap
      _ = _ := Measure.infinitePi_map_eval _ s
    have hIID : iIndepFun (fun s x => noise x s) μ := by
      have hm (s : ℚ) : Measurable (fun x => noise x s) := (measurable_pi_apply s).comp hnoise
      apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr
      simpa only [hMarginal] using hmap
    refine ⟨noise, hnoise, hind, hIID, fun s => Subtype.ext (hMarginal s), ?_⟩
    have hclosed : IsClosed (S : Set E₀) := (S.restrictScalars ℂ).closed_of_finiteDimensional
    have hmem (s : ℚ) : ∀ᵐ x ∂μ, Y x s ∈ S := by
      apply ae_iff.mpr
      apply conditionalMarginalEvent hcond s hclosed.measurableSet.compl
      filter_upwards [hsite s] with x hx
      change ρ (localPrimitiveBase s x.1) (S : Set E₀)ᶜ = 0
      rw [hx, Measure.map_apply measurable_subtype_coe hclosed.measurableSet.compl]
      have hempty : Subtype.val ⁻¹' (S : Set E₀)ᶜ = (∅ : Set S) := by
        ext y
        simp
      rw [hempty, measure_empty]
    filter_upwards [ae_all_iff.mpr hmem, hgraph] with x hx hrot s
    let u := g (localPrimitiveBase s x.1)
    let T := scalarUnits D G (x.2 s).2.2.2
    have he : ((u : D').val (noise x s)).val = rotated x s := undo_spec S u (hx s)
    refine ⟨he.symm, ?_⟩
    calc
      vector x s = coordinateAction b act T (rotated x s) := hrot s
      _ = (T : B D G) • rotated x s := (hcoord T _).symm
      _ = (T : B D G) • ((u : D').val (noise x s)).val :=
        congrArg (fun y : E₀ => (T : B D G) • y) he.symm
      _ = _ := (imageUnit_apply_coe S T ((u : D').val (noise x s))).symm

end

end ArithmeticShiftLaws.RationalIIDSampling

universe v8_closure_52935e076191fdfe_u0
theorem _root_.«ArithmeticShiftLaws».«RationalIIDSampling».«commonNoise» : _root_.«ArithmeticShiftLaws».«RationalIIDSamplingSpec».«commonNoiseStatement».{v8_closure_52935e076191fdfe_u0} :=
  @_root_.«ArithmeticShiftLaws».«RationalIIDSampling».«commonNoise_conditional».{v8_closure_52935e076191fdfe_u0} (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«aeLocalBase».{v8_closure_52935e076191fdfe_u0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«conditionalRotatedPath».{v8_closure_52935e076191fdfe_u0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«conditionalMappedPi».{0, 0, 0, 0, 0})
