import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ExtendedOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTight
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SupportModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompensatedSeries
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Probability.BorelCantelli
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimePowerTranslate
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BoundedContinuousFunction Classical

namespace ArithmeticShiftLaws.ExtendedOrbit

open ExtendedOrbitSpec PartialDilationsSpec ResidueSpecs
open CoreSpec ScaleEquationSpec PhaseClassSpec RetainedModuleSpec RotatedScaleSpec

noncomputable section

private theorem simultaneousSubsequence
    {ι X : Type*} [Countable ι] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (laws : ι → ℕ → ProbabilityMeasure X) (ht : ∀ q, ExtractSpec.TightLaws (laws q)) :
    ∃ (φ : ℕ → ℕ) (μ : ι → ProbabilityMeasure X), StrictMono φ ∧
      ∀ q, Tendsto (laws q ∘ φ) atTop (𝓝 (μ q)) := by
  let K (q : ι) := closure (Set.range (laws q))
  have hc (q : ι) : IsCompact (K q) := by
    apply (Extract.compactClosureIffTight (Set.range (laws q))).mpr
    convert ht q using 1
    ext ν
    simp
  have hK : IsCompact (Set.univ.pi K) := by simpa [Set.pi] using isCompact_pi_infinite hc
  obtain ⟨μ, -, φ, hφ, hμ⟩ := hK.tendsto_subseq
    (x := fun i q => laws q i) (fun i _ _ => subset_closure ⟨i, rfl⟩)
  exact ⟨φ, μ, hφ, fun q => (continuous_apply q).continuousAt.tendsto.comp hμ⟩

private def enumeratedPrime (n : ℕ) : Nat.Primes :=
  ⟨Nat.nth Nat.Prime n, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩

private theorem enumeratedPrime_bijective : Function.Bijective enumeratedPrime := by
  constructor
  · exact fun _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
      (congrArg Subtype.val h)
  · intro p
    obtain ⟨n, hn⟩ := Nat.subset_range_nth p.property
    exact ⟨n, Subtype.ext hn⟩

private theorem largePrimeDivisor :
    ∀ᵐ z ∂haarValue, ∀ u : ℝ, ∃ p : Nat.Primes, u < (p.val : ℝ) ∧
      @dividesValue p.val ⟨p.property.ne_zero⟩ z := by
  classical
  let s (n : ℕ) : Set profiniteIntValue :=
    {z | 1 ≤ valuationValue (enumeratedPrime n) (translateValue 0 z)}
  let v (n : ℕ) (z : profiniteIntValue) :=
    valuationValue (enumeratedPrime n) (translateValue 0 z)
  have hv : iIndepFun v haarValue :=
    (ComplexShiftLimits.ResidueBasics.valuationsIndependent 0).precomp
      enumeratedPrime_bijective.injective
  have hs (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_Ici.preimage
      ((ComplexShiftLimits.measurableValuation (enumeratedPrime n)).comp
        (continuous_id.add continuous_const).measurable)
  have hi : iIndepSet s haarValue := by
    rw [iIndepSet_iff_meas_biInter hs]
    intro J
    exact hv.measure_inter_preimage_eq_mul J (sets := fun _ => Ici 1) (fun _ _ => measurableSet_Ici)
  have hm (n : ℕ) : haarValue (s n) = ((enumeratedPrime n).val : ℝ≥0∞)⁻¹ := by
    simpa [s] using (ResidueLimits.valuationTails (enumeratedPrime n) 0 1).2
  have hd : (∑' n, haarValue (s n)) = ⊤ := by
    by_contra h
    have hreal := ENNReal.summable_toReal h
    have hr : Summable (fun n => (1 / ((enumeratedPrime n).val : ℝ))) := by
      simpa only [hm, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div] using hreal
    let e := Equiv.ofBijective enumeratedPrime enumeratedPrime_bijective
    exact Nat.Primes.not_summable_one_div (e.summable_iff.mp hr)
  have hae : ∀ᵐ z ∂haarValue, z ∈ limsup s atTop :=
    (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hs).nullMeasurableSet).mpr
      (by simpa using measure_limsup_eq_one hs hi hd)
  filter_upwards [hae, ResidueQuotient.coordinatesNonzero] with z hz hnz
  intro u
  obtain ⟨M, hM⟩ := exists_nat_gt u
  obtain ⟨n, hMn, hn⟩ := frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp hz) M
  let p := enumeratedPrime n
  have hnp : n ≤ p.val := Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  refine ⟨p, hM.trans_le (by exact_mod_cast hMn.trans hnp), ?_⟩
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  have hz0 : translateValue 0 z = z := by simp [translateValue, diagonalValue]
  have hval : 1 ≤ valuationValue p z := by simpa [s, p, hz0] using hn
  have he : (1 : WithTop ℤ) ≤ extendedValuationValue p z := by
    rw [show extendedValuationValue p z = ((valuationValue p z : ℤ) : WithTop ℤ) from
      ArithmeticShiftLaws.extendedValuationOfNonzero p z (hnz p)]
    exact_mod_cast hval
  have hzpow := (ComplexShiftLimits.leExtendedValuationIffResidueZero p z 1).mp he
  have hd : p.val ∣ p.val ^ 1 := by simp
  have hc := residueCompatible p.val (p.val ^ 1) hd z
  change (residueValue p.val) z = 0
  change ZMod.castHom hd (ZMod p.val) (ComplexShiftLimits.ResidueSpec.residue (p.val ^ 1) z) = _ at hc
  rw [hzpow, map_zero] at hc
  exact hc.symm

open private divisibleClopen from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

private theorem positiveDomainMeasurable (d : ℕ) [NeZero d] :
    MeasurableSet (positiveDomain d) :=
  (divisibleClopen d).1.measurableSet.prod measurableSet_Ioi

/-- Transport a property from the unit window by prime division. -/
private theorem extendFromUnitWindow (P : Space → Prop)
    (h₁ : ∀ᵐ x ∂(ambientMeasure.restrict (window 1)), P x)
    (hp : ∀ p : Nat.Primes,
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain p.val)),
        P (dilation 1 p.val x) → P x) :
    ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), P x := by
  have hwin : MeasurableSet (window 1) := MeasurableSet.univ.prod measurableSet_Ioo
  have h₁' := (ae_restrict_iff' hwin).mp h₁
  have hstep (p : Nat.Primes) :
      ∀ᵐ x ∂ambientMeasure, ∀ (hdiv : @dividesValue p.val ⟨p.property.ne_zero⟩ x.1),
        0 < x.2 → x.2 < (p.val : ℝ) → P x := by
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    have hT := (PartialDilations.positiveDilation 1 p.val).2.2
    have hgood := hT.quasiMeasurePreserving.ae (ae_restrict_of_ae h₁')
    have hgood' := (ae_restrict_iff' (positiveDomainMeasurable p.val)).mp hgood
    have hprev' := (ae_restrict_iff' (positiveDomainMeasurable p.val)).mp (hp p)
    filter_upwards [hgood', hprev'] with x hx hprev hdiv hpos hlt
    have hd : x ∈ positiveDomain p.val := ⟨hdiv, hpos⟩
    apply hprev hd
    apply hx hd
    have hcast : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    refine ⟨mem_univ _, ?_, ?_⟩
    · change 0 < ratio 1 p.val * x.2
      exact mul_pos (by simpa [ratio] using inv_pos.mpr hcast) hpos
    · change ratio 1 p.val * x.2 < ((1 : ℕ+) : ℕ)
      simpa [ratio, div_eq_mul_inv, mul_comm] using (div_lt_one hcast).mpr hlt
  have hlarge : ∀ᵐ x ∂ambientMeasure,
      ∀ u : ℝ, ∃ p : Nat.Primes, u < (p.val : ℝ) ∧
        @dividesValue p.val ⟨p.property.ne_zero⟩ x.1 :=
    Measure.quasiMeasurePreserving_fst.ae largePrimeDivisor
  apply (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr
  filter_upwards [hlarge, ae_all_iff.mpr hstep] with x hx hs hxpos
  obtain ⟨p, hlt, hdiv⟩ := hx x.2
  exact hs p hdiv hxpos.2 hlt

open LawOrbitSpec PrimeIncrementsSpec OrbitCoordinatesSpec UnitCocycleSpec

section Orbit

universe u v

variable {B : Type u} {E : Type v} [CommRing B] [Algebra ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]

private theorem orbitPushLaw (S : Submodule B E) (ν : ProbabilityMeasure S)
    (a : Bˣ) (g : (imageAlgebra S)ˣ) :
    pushLaw (Measure.map Subtype.val (LawOrbitSpec.translate (imageAlgebra S) ν (g : imageAlgebra S) :
      Measure S)) a =
    Measure.map Subtype.val
      (LawOrbitSpec.translate (imageAlgebra S) ν ((imageUnit S a * g : (imageAlgebra S)ˣ) :
        imageAlgebra S) : Measure S) := by
  rw [pushLaw, LawOrbitSpec.translate, ProbabilityMeasure.toMeasure_map, LawOrbitSpec.translate,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_subtype_coe g.val.val.continuous.measurable,
    Measure.map_map (UnitCocycle.measurableAction a)
      (measurable_subtype_coe.comp g.val.val.continuous.measurable),
    Measure.map_map measurable_subtype_coe
      (imageUnit S a * g).val.val.continuous.measurable]
  rfl

private theorem pushLawInjective (a : Bˣ) :
    Function.Injective (fun ρ : Measure E => pushLaw ρ a) := by
  intro μ ν h
  have he := congrArg (fun σ => pushLaw σ a⁻¹) h
  have hinv (σ : Measure E) : pushLaw (pushLaw σ a) a⁻¹ = σ := by
    rw [pushLaw, pushLaw, Measure.map_map (UnitCocycle.measurableAction a⁻¹)
      (UnitCocycle.measurableAction a)]
    simpa [Function.comp_def, smul_smul] using (Measure.map_id (μ := σ))
  simpa only [hinv] using he

end Orbit

set_option maxHeartbeats 2000000 in
theorem positiveOrbit_conditional.{u,v}
    (fixed : LawOrbitSpec.fixedLawStatement.{u,v})
    (criterion : PrimePowerTranslateSpec.criterionStatement.{v})
    (formula : PrimePowerTranslateSpec.formulaStatement.{v}) :
    positiveOrbitStatement.{u,v} := by
  intro B E _ _ _ _ _ _ _ _ _ _ A ρ hρ hglobal
  have hbase : SatisfiesRescaling A ρ := by
    intro c d _ _ hcd
    refine ae_mono (Measure.restrict_mono ?_ le_rfl) (hglobal c d hcd)
    exact fun _ hx => ⟨hx.1, hx.2.1⟩
  obtain ⟨S, hS, hzero, horbit⟩ := fixed A ρ hbase
  have hSglobal : ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))),
      SupportModuleSpec.supportModule B (ρ x) = S := by
    apply extendFromUnitWindow _ (by simpa [window, baseMeasure] using hS)
    intro p
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    filter_upwards [hglobal 1 p.val (Nat.coprime_one_left _)] with x hx hxt
    rwa [hx, SupportModule.supportModulePushLaw] at hxt
  refine ⟨S, hSglobal, ?_, ?_⟩
  · intro hbot
    filter_upwards [hSglobal] with x hx
    exact SupportModule.supportModuleBot (B := B) (ρ x) (hx.trans hbot)
  · intro hne
    obtain ⟨ν, K, hK, hgen, hstab, hcompact, e₀, he₀, β, hβ, hrepr, hβeq, -⟩ := horbit hne
    let D := imageAlgebra S
    letI : CommRing D := imageAlgebraCommRing S
    letI : K.Normal := hK
    letI : FiniteDimensional ℂ S :=
      (inferInstance : FiniteDimensional ℂ ↥(S.restrictScalars ℂ))
    letI : FiniteDimensional ℂ D := inferInstanceAs (FiniteDimensional ℂ (imageAlgebra S))
    haveI : Nontrivial S := by
      obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨⟨⟨x, hx⟩, 0, fun h => hx₀ (congrArg Subtype.val h)⟩⟩
    haveI : Nontrivial D := by
      refine ⟨⟨1, 0, ?_⟩⟩
      intro h
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      exact hx (congrArg (fun a : D => a.val x) h)
    letI : NormedRing D :=
      @Subalgebra.normedRing ℂ _ (S →L[ℂ] S) ContinuousLinearMap.toNormedRing _
        (imageAlgebra S)
    letI : ContinuousSMul ℂ D :=
      inferInstanceAs (ContinuousSMul ℂ ↥(imageAlgebra S))
    letI : Algebra ℂ D := (imageAlgebra S).algebra
    letI : Module ℂ D := Algebra.toModule
    letI : IsModuleTopology ℂ D := isModuleTopologyOfFiniteDimensional
    obtain ⟨a, b, e, -, -, -⟩ :=
      OrbitCoordinates.quotientCoordinates D (Module.finrank_pos : 0 < Module.finrank ℂ D)
        K hcompact
    let labels := mapLabels (actionHom S).rangeRestrict.toRingHom A
    let f₀ : Space → GStar a b := fun x => (e (β x)).toAdd
    letI : MeasurableSpace (Dˣ ⧸ K) := borel _
    letI : BorelSpace (Dˣ ⧸ K) := ⟨rfl⟩
    have hcont : Continuous (fun y : Dˣ ⧸ K => (e y).toAdd) := e.continuous
    have hf₀ : Measurable f₀ := hcont.measurable.comp hβ
    have hf₀eq : SatisfiesAdditiveRescaling e labels f₀ := by
      intro c d _ _ hcd
      filter_upwards [hβeq c d hcd] with x hx
      change (e (β (dilation c d x))).toAdd - (e (β x)).toAdd = _
      rw [hx, map_mul, PrimeIncrements.additiveIncrement_eq_unitClass]
      change (e (β x)).toAdd + unitClass e _ - (e (β x)).toAdd = unitClass e _
      abel
    obtain ⟨γ, ψ, hγ, hψ, henergy⟩ := (criterion e labels).mp ⟨f₀, hf₀, hf₀eq⟩
    obtain ⟨B₀, hB₀, hlim, hall⟩ := formula e labels γ ψ hγ hψ henergy
    obtain ⟨k, hk⟩ := (hall f₀ hf₀).mp hf₀eq
    obtain ⟨hft, hfteq, -, -, -⟩ :=
      CompensatedSeries.construction e labels γ ψ hγ hψ B₀ hB₀ hlim
    let f := fun x => CompensatedSeriesSpec.translate γ ψ B₀ x + k
    have hf : Measurable f := hft.add measurable_const
    have hfeq (c d : ℕ) [NeZero c] [NeZero d] (hcd : c.Coprime d) :
        ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
          f (dilation c d x) - f x = additiveIncrement e labels c d x.1 := by
      simpa [f, add_sub_add_right_eq_sub] using hfteq c d hcd
    refine ⟨ν, K, hK, a, b, e, hgen, hcompact, hstab, γ, ψ, B₀, k, hγ, hψ,
      henergy, hB₀, hlim, hf, hfeq, ?_⟩
    apply extendFromUnitWindow
    · change ∀ᵐ x ∂(ambientMeasure.restrict (window 1)), _
      have hk' : ∀ᵐ x ∂(ambientMeasure.restrict (window 1)), f₀ x = f x := by simpa [window, f] using hk
      have hrepr' := hrepr
      rw [show baseMeasure = ambientMeasure.restrict (window 1) by simp [window]] at hrepr'
      filter_upwards [hk', hrepr'] with x hx hrep g hg
      change (e (QuotientGroup.mk g)).toAdd = f x at hg
      have hc : (QuotientGroup.mk g : Dˣ ⧸ K) = β x :=
        e.injective (Multiplicative.toAdd.injective (hg.trans hx.symm))
      rw [hrep, ← hc, he₀ g]
    · intro p
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      have hcop : Nat.Coprime 1 p.val := Nat.coprime_one_left _
      filter_upwards [hglobal 1 p.val hcop, hfeq 1 p.val hcop] with x hres hinc hprev g hg
      let a₀ := rescalingMultiplier A 1 p.val x.1
      change (e (QuotientGroup.mk g)).toAdd = f x at hg
      change f (dilation 1 p.val x) - f x = _ at hinc
      have hi : (e (QuotientGroup.mk (imageUnit S a₀ * g))).toAdd =
          f (dilation 1 p.val x) := by
        calc
          _ = unitClass e (imageUnit S a₀) + (e (QuotientGroup.mk g)).toAdd := by
            rw [QuotientGroup.mk_mul, map_mul]
            rfl
          _ = additiveIncrement e labels 1 p.val x.1 + f x := by
            rw [hg, PrimeIncrements.additiveIncrement_eq_unitClass]
            rfl
          _ = _ := (eq_add_of_sub_eq hinc).symm
      apply pushLawInjective a₀
      change pushLaw (ρ x) a₀ = pushLaw _ a₀
      rw [show pushLaw (ρ x) a₀ = ρ (dilation 1 p.val x) from hres.symm, orbitPushLaw]
      exact hprev _ hi


private theorem compProd_restrict_base {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] {s : Set X} (hs : MeasurableSet s) :
    (μ ⊗ₘ κ).restrict (Prod.fst ⁻¹' s) = μ.restrict s ⊗ₘ κ := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.compProd_apply (ht.inter (measurable_fst hs)),
    Measure.compProd_apply ht, ← lintegral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s : Set (X × Y)) = univ := by
      ext y
      simpa using hx
    simp [he, hx]
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s : Set (X × Y)) = ∅ := by
      ext y
      simpa using hx
    simp [he, hx]

private theorem windowMeasurable (q : ℕ+) : MeasurableSet (window q) :=
  MeasurableSet.univ.prod measurableSet_Ioo

private theorem baseWindowFinite (q : ℕ+) :
    IsFiniteMeasure (ambientMeasure.restrict (window q)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  change (haarValue.prod volume) (univ ×ˢ Ioo (0 : ℝ) (q : ℕ)) < ⊤
  rw [Measure.prod_prod, Real.volume_Ioo]
  simp

private def windowIndex (x : Space) : ℕ+ := ⟨⌊x.2⌋₊ + 1, Nat.succ_pos _⟩

private theorem assembleConditionalKernels {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (κ : ℕ+ → Kernel Space Y) (hκ : ∀ q, IsMarkovKernel (κ q))
    (hagree : ∀ p q : ℕ+, p ≤ q →
      κ p =ᵐ[ambientMeasure.restrict (window p)] κ q) :
    ∃ ρ : Kernel Space Y, IsMarkovKernel ρ ∧
      ∀ q : ℕ+, ρ =ᵐ[ambientMeasure.restrict (window q)] κ q := by
  letI (q : ℕ+) : IsMarkovKernel (κ q) := hκ q
  have hm : Measurable (fun x : Space => ⌊x.2⌋₊) :=
    Nat.measurable_floor.comp measurable_snd
  let ρ : Kernel Space Y :=
    ⟨fun x => κ (windowIndex x) x,
      (measurable_from_prod_countable_right
        (f := fun x : ℕ × Space => κ ⟨x.1 + 1, Nat.succ_pos _⟩ x.2)
        (fun n => (κ ⟨n + 1, Nat.succ_pos _⟩).measurable)).comp
        (hm.prodMk measurable_id)⟩
  refine ⟨ρ, ⟨fun x => inferInstanceAs (IsProbabilityMeasure (κ (windowIndex x) x))⟩, ?_⟩
  intro q
  have he (p : ℕ+) : ∀ᵐ x ∂ambientMeasure, x ∈ window p → p ≤ q → κ p x = κ q x := by
    by_cases hp : p ≤ q
    · exact ((ae_restrict_iff' (windowMeasurable p)).mp (hagree p q hp)).mono
        (fun _ hx hxw _ => hx hxw)
    · exact Eventually.of_forall fun _ _ h => (hp h).elim
  apply (ae_restrict_iff' (windowMeasurable q)).mpr
  filter_upwards [ae_all_iff.mpr he] with x hx hxq
  apply hx (windowIndex x)
  · exact ⟨mem_univ _, hxq.2.1, Nat.lt_succ_floor x.2⟩
  · exact Nat.succ_le_of_lt ((Nat.floor_lt hxq.2.1.le).mpr hxq.2.2)

private theorem disintegrateOverWindows {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (mass : ℕ+ → Measure (Space × Y))
    (hfinite : ∀ q, IsFiniteMeasure (mass q))
    (hbase : ∀ q, (mass q).fst = ambientMeasure.restrict (window q))
    (hoverlap : ∀ p q : ℕ+, p ≤ q →
      (mass q).restrict (Prod.fst ⁻¹' window p) = mass p) :
    ∃ ρ : Kernel Space Y, IsMarkovKernel ρ ∧
      ∀ q, (ambientMeasure.restrict (window q)) ⊗ₘ ρ = mass q := by
  letI (q : ℕ+) : IsFiniteMeasure (mass q) := hfinite q
  let κ (q : ℕ+) := (mass q).condKernel
  letI (q : ℕ+) : IsMarkovKernel (κ q) := inferInstanceAs
    (IsMarkovKernel (mass q).condKernel)
  have hdis (q : ℕ+) : (ambientMeasure.restrict (window q)) ⊗ₘ κ q = mass q := by
    rw [← hbase q]
    exact (mass q).disintegrate (κ q)
  have hagree (p q : ℕ+) (hpq : p ≤ q) :
      κ p =ᵐ[ambientMeasure.restrict (window p)] κ q := by
    haveI := baseWindowFinite p
    haveI := baseWindowFinite q
    apply Kernel.ae_eq_of_compProd_eq
    rw [hdis p, ← hoverlap p q hpq, ← hdis q, compProd_restrict_base _ _ (windowMeasurable p),
      Measure.restrict_restrict_of_subset (show window p ⊆ window q from
        fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le (by exact_mod_cast hpq)⟩)]
  obtain ⟨ρ, hρ, hρeq⟩ := assembleConditionalKernels κ (fun _ => inferInstance) hagree
  exact ⟨ρ, hρ, fun q => (Measure.compProd_congr (hρeq q)).trans (hdis q)⟩

open private prefixMass mapWeak mask measurableMask continuousMask from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

private def finiteWindow (q : ℕ+) : Set Space := univ ×ˢ Ioc (0 : ℝ) (q : ℕ)

private theorem finiteWindowMeasurable (q : ℕ+) : MeasurableSet (finiteWindow q) :=
  MeasurableSet.univ.prod measurableSet_Ioc

private theorem empiricalOverlap {Y : Type*} [MeasurableSpace Y]
    (N : ℕ → ℕ+) (row : ℕ → ℕ → Y) (i : ℕ) (p q : ℕ+) (hpq : p ≤ q) :
    (((q : ℕ) : ℝ≥0∞) • (enlargedEmpirical N row q i : Measure (Space × Y))).restrict
        (Prod.fst ⁻¹' finiteWindow p) =
      ((p : ℕ) : ℝ≥0∞) • (enlargedEmpirical N row p i : Measure (Space × Y)) := by
  classical
  let F (n : ℕ) : Space × Y :=
    (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)), row i n)
  have hF : Measurable F := measurable_of_countable _
  have hN : (0 : ℝ) < (N i : ℕ) := by exact_mod_cast (N i).pos
  have hFwin (n : ℕ) : F n ∈ Prod.fst ⁻¹' finiteWindow p ↔
      0 < n ∧ n ≤ (enlargedCutoffNat (N i) p : ℕ) := by
    change (F n).1 ∈ finiteWindow p ↔ _
    have hmul : (n : ℝ) ≤ (p : ℕ) * (N i : ℕ) ↔ n ≤ (p : ℕ) * (N i : ℕ) := by
      exact_mod_cast Iff.rfl
    simp [finiteWindow, F, enlargedCutoffNat, div_pos_iff, div_le_iff₀ hN, hmul, hN,
      hN.not_gt]
  have hprefix : (enlargedCutoffNat (N i) p : ℕ) ≤ enlargedCutoffNat (N i) q :=
    Nat.mul_le_mul_right _ hpq
  ext t ht
  change ((((q : ℕ) : ℝ≥0∞) • Measure.map F (uniformPrefix _ _ : Measure ℕ)).restrict
        (Prod.fst ⁻¹' finiteWindow p)) t =
    (((p : ℕ) : ℝ≥0∞) • Measure.map F (uniformPrefix _ _ : Measure ℕ)) t
  rw [Measure.restrict_apply ht, Measure.smul_apply,
    Measure.map_apply hF (ht.inter (measurable_fst (finiteWindowMeasurable p))),
    Measure.smul_apply, Measure.map_apply hF ht, prefixMass, prefixMass]
  have hs : (Finset.Icc 1 (enlargedCutoffNat (N i) q : ℕ)).filter
      (· ∈ F ⁻¹' (t ∩ Prod.fst ⁻¹' finiteWindow p)) =
    (Finset.Icc 1 (enlargedCutoffNat (N i) p : ℕ)).filter (· ∈ F ⁻¹' t) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    change ((1 ≤ n ∧ n ≤ (enlargedCutoffNat (N i) q : ℕ)) ∧
      (F n ∈ t ∧ F n ∈ Prod.fst ⁻¹' finiteWindow p)) ↔
      ((1 ≤ n ∧ n ≤ (enlargedCutoffNat (N i) p : ℕ)) ∧ F n ∈ t)
    rw [hFwin]
    exact ⟨fun ⟨⟨h1, _⟩, ht', _, hp'⟩ => ⟨⟨h1, hp'⟩, ht'⟩,
      fun ⟨⟨h1, hp'⟩, ht'⟩ =>
        ⟨⟨h1, hp'.trans hprefix⟩, ht', h1, hp'⟩⟩
  rw [hs]
  simp only [enlargedCutoffNat, PNat.mul_coe, Nat.cast_mul, smul_eq_mul]
  simp_rw [← mul_div_assoc]
  rw [ENNReal.mul_div_mul_left _ _ (by simp [q.ne_zero]) (by simp),
    ENNReal.mul_div_mul_left _ _ (by simp [p.ne_zero]) (by simp)]

private theorem restrictedIntegralLimit {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μi : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hμ : Tendsto μi atTop (𝓝 μ)) {s : Set X} (hs : MeasurableSet s)
    (ha : ∀ᵐ x ∂(μ : Measure X), x ∉ frontier s)
    (g : X →ᵇ ℝ) :
    Tendsto (fun i => ∫ x in s, g x ∂(μi i : Measure X)) atTop
      (𝓝 (∫ x in s, g x ∂(μ : Measure X))) := by
  classical
  let z : X := Nonempty.some μ.nonempty
  let mark := mask s id z
  have hm : Measurable mark := measurableMask hs measurable_id
  have hc : ∀ᵐ x ∂(μ : Measure X), ContinuousAt mark x :=
    ha.mono fun _ hx => continuousMask hx (fun _ => continuousAt_id)
  let t : Set (Bool × X) := Prod.fst ⁻¹' {true}
  have ht : IsClopen t := (isClopen_discrete {true}).preimage continuous_fst
  let g' : (Bool × X) →ᵇ ℝ :=
    BoundedContinuousFunction.indicator t ht * g.compContinuous ⟨Prod.snd, continuous_snd⟩
  have htest (ν : ProbabilityMeasure X) :
      ∫ w, g' w ∂(ν.map mark : Measure (Bool × X)) = ∫ x in s, g x ∂(ν : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hm.aemeasurable g'.continuous.aestronglyMeasurable,
      ← integral_indicator hs]
    congr 1
    funext x
    by_cases hx : x ∈ s <;> simp [mark, mask, g', t, hx,
      BoundedContinuousFunction.indicator, BoundedContinuousFunction.compContinuous_apply]
  simpa only [htest] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (mapWeak μi μ hμ mark hm hc)) g'

private theorem overlapOfWeakLimits {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (N : ℕ → ℕ+) (row : ℕ → ℕ → Y) (μ : ℕ+ → ProbabilityMeasure (Space × Y))
    (hμ : ∀ q, Tendsto (enlargedEmpirical N row q) atTop (𝓝 (μ q)))
    (p q : ℕ+) (hpq : p ≤ q)
    (ha : ∀ᵐ x ∂(μ q : Measure (Space × Y)),
      x ∉ frontier (Prod.fst ⁻¹' finiteWindow p : Set (Space × Y))) :
    (((q : ℕ) : ℝ≥0∞) • (μ q : Measure (Space × Y))).restrict
        (Prod.fst ⁻¹' finiteWindow p) = ((p : ℕ) : ℝ≥0∞) • (μ p : Measure (Space × Y)) := by
  let s : Set (Space × Y) := Prod.fst ⁻¹' finiteWindow p
  letI := Measure.smul_finite (μ q : Measure (Space × Y)) (c := ((q : ℕ) : ℝ≥0∞)) (by simp)
  letI := Measure.smul_finite (μ p : Measure (Space × Y)) (c := ((p : ℕ) : ℝ≥0∞)) (by simp)
  let ν : FiniteMeasure (Space × Y) :=
    ⟨(((q : ℕ) : ℝ≥0∞) • (μ q : Measure (Space × Y))).restrict s, inferInstance⟩
  let ν' : FiniteMeasure (Space × Y) := ⟨((p : ℕ) : ℝ≥0∞) • (μ p : Measure (Space × Y)), inferInstance⟩
  apply congrArg FiniteMeasure.toMeasure (show ν = ν' from ?_)
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  have hq := restrictedIntegralLimit _ _ (hμ q) (measurable_fst (finiteWindowMeasurable p)) ha g
  have hp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ p) g
  have hq' := hq.const_mul ((q : ℕ) : ℝ)
  have hp' := hp.const_mul ((p : ℕ) : ℝ)
  simp only [ν, ν', FiniteMeasure.toMeasure_mk, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  apply tendsto_nhds_unique hq'
  convert hp' using 1
  funext i
  have he := congrArg (fun m : Measure (Space × Y) => ∫ x, g x ∂m)
    (empiricalOverlap N row i p q hpq)
  simpa only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul] using he

private def positionScale (a : ℝ) (x : Space) : Space := (x.1, a * x.2)

private theorem positionScaleContinuous (a : ℝ) : Continuous (positionScale a) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

open private realPushforward from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartialDilations

private theorem positionScaleVolume (q : ℕ+) :
    Measure.map (positionScale (q : ℕ)) (residuePositionLawValue : Measure Space) =
      (((q : ℕ) : ℝ≥0∞)⁻¹) • ambientMeasure.restrict (window q) := by
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  have hreal := realPushforward (q : ℕ) 1
    (A := Ioo (0 : ℝ) 1) (B := Ioo 0 (q : ℕ)) measurableSet_Ioo
    (by intro x; simp only [ratio, Nat.cast_one, div_one, mem_Ioo, mul_pos_iff_of_pos_left hq,
      mul_lt_iff_lt_one_right hq])
  have hpos : positionMeasureValue = volume.restrict (Ioo (0 : ℝ) 1) :=
    ArithmeticShiftLaws.positionMeasureOpen
  change Measure.map (Prod.map id (fun u : ℝ => (q : ℕ) * u))
    (haarValue.prod positionMeasureValue) = _
  rw [hpos, ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul _),
    Measure.map_id]
  simp only [ratio, Nat.cast_one, div_one, ENNReal.ofReal_inv_of_pos hq,
    ENNReal.ofReal_natCast] at hreal
  rw [hreal, Measure.prod_smul_right]
  congr 1
  rw [ambientMeasure, window, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem enlargedMarginal {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (N : ℕ → ℕ+) (row : ℕ → ℕ → Y) (μ : ℕ+ → ProbabilityMeasure (Space × Y))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (hμ : ∀ q, Tendsto (enlargedEmpirical N row q) atTop (𝓝 (μ q))) (q : ℕ+) :
    (((q : ℕ) : ℝ≥0∞) • (μ q : Measure (Space × Y))).fst =
      ambientMeasure.restrict (window q) := by
  let M (i : ℕ) := enlargedCutoffNat (N i) q
  have hM : Tendsto (fun i => (M i : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ q.pos) hN
  let emp (i : ℕ) := (uniformPrefix (M i) (M i).pos).map
    (fun n : ℕ => ((n : profiniteIntValue), (n : ℝ) / (M i : ℕ)))
  have hemp : Tendsto emp atTop (𝓝 residuePositionLawValue) :=
    ResidueLimits.residuePosition M hM
  have hmap := (ProbabilityMeasure.continuous_map (positionScaleContinuous (q : ℕ))).continuousAt.tendsto.comp hemp
  have hpre := (ProbabilityMeasure.continuous_map (f := Prod.fst)
    (continuous_fst : Continuous (Prod.fst : Space × Y → Space))).continuousAt.tendsto.comp (hμ q)
  have hrow (i : ℕ) :
      (emp i).map (positionScale (q : ℕ)) = (enlargedEmpirical N row q i).map Prod.fst := by
    apply Subtype.ext
    change ((emp i).map (positionScale (q : ℕ)) : Measure Space) =
      ((enlargedEmpirical N row q i).map Prod.fst : Measure Space)
    simp only [emp, enlargedEmpirical, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (positionScaleContinuous _).measurable (measurable_of_countable _),
      Measure.map_map measurable_fst (measurable_of_countable _)]
    congr 1
    funext n
    change ((n : profiniteIntValue), (q : ℝ) * ((n : ℝ) / (M i : ℕ))) =
      ((n : profiniteIntValue), (n : ℝ) / (N i : ℕ))
    congr 1
    change (q : ℝ) * ((n : ℝ) / (M i : ℕ)) = (n : ℝ) / (N i : ℕ)
    simp only [M, enlargedCutoffNat, PNat.mul_coe, Nat.cast_mul]
    field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast q.ne_zero]
  have hm := congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique (hmap.congr hrow) hpre)
  simp only [ProbabilityMeasure.toMeasure_map] at hm
  change (Measure.map Prod.fst (((q : ℕ) : ℝ≥0∞) • (μ q : Measure (Space × Y)))) = _
  rw [Measure.map_smul _ measurable_fst.aemeasurable, ← hm, positionScaleVolume, smul_smul,
    ENNReal.mul_inv_cancel (by simp [q.ne_zero]) (by simp), one_smul]

private theorem finiteWindowFrontierNull {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] (p q : ℕ+) (ν : Measure (Space × Y))
    (hbase : ν.fst = ambientMeasure.restrict (window q)) :
    ∀ᵐ x ∂ν, x ∉ frontier (Prod.fst ⁻¹' finiteWindow p : Set (Space × Y)) := by
  let proj : Space × Y → ℝ := fun x => x.1.2
  have hc : Continuous proj := continuous_snd.comp continuous_fst
  have hbase' : ∀ᵐ x ∂ν.fst, x.2 ∉ ({0, ((p : ℕ) : ℝ)} : Set ℝ) := by
    rw [hbase]
    apply ae_restrict_of_ae
    change ∀ᵐ x ∂(haarValue.prod volume), x.2 ∉ ({0, ((p : ℕ) : ℝ)} : Set ℝ)
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun y => y ∉ ({0, ((p : ℕ) : ℝ)} : Set ℝ)) ?_
    have hz (u : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ u := Measure.ae_ne volume u
    filter_upwards [hz 0, hz (p : ℕ)] with y hy hy'
    simpa using And.intro hy hy'
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hbase'] with x hx hx'
  apply hx
  have hpos : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.pos
  rw [← frontier_Ioc hpos]
  have hpre : (Prod.fst ⁻¹' finiteWindow p : Set (Space × Y)) =
      proj ⁻¹' Ioc (0 : ℝ) (p : ℕ) := by
    ext y
    simp [finiteWindow, proj]
  exact hc.frontier_preimage_subset (Ioc 0 ((p : ℕ) : ℝ)) (hpre ▸ hx')

private theorem restrictFiniteWindow {Y : Type*} [MeasurableSpace Y]
    (p q : ℕ+) (ν : Measure (Space × Y))
    (hbase : ν.fst = ambientMeasure.restrict (window q)) :
    ν.restrict (Prod.fst ⁻¹' finiteWindow p) = ν.restrict (Prod.fst ⁻¹' window p) := by
  apply Measure.restrict_congr_set
  have hbase' : ∀ᵐ x ∂ν.fst, x.2 ≠ ((p : ℕ) : ℝ) := by
    rw [hbase]
    exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.ae_ne (volume : Measure ℝ) ((p : ℕ) : ℝ)))
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hbase'] with x hx
  apply propext
  simp only [Set.mem_preimage, finiteWindow, window, mem_prod, mem_univ, mem_Ioc,
    mem_Ioo, true_and]
  exact and_congr_right fun _ => le_iff_lt_or_eq.trans (or_iff_left hx)

private theorem mapCompProdComap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (F : X → X) (hF : Measurable F) :
    Measure.map (Prod.map F id) (μ ⊗ₘ κ.comap F hF) = (μ.map F) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hF.prodMap measurable_id) hs,
    Measure.compProd_apply (hF.prodMap measurable_id hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := κ) hs) hF]
  rfl

private theorem inversePositionScale (q : ℕ+) :
    Function.LeftInverse (positionScale ((q : ℕ) : ℝ)⁻¹) (positionScale (q : ℕ)) := by
  intro x
  refine Prod.ext rfl ?_
  have hq : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  simp [positionScale, ← mul_assoc, hq]

private theorem inversePositionScale' (q : ℕ+) :
    Function.RightInverse (positionScale ((q : ℕ) : ℝ)⁻¹) (positionScale (q : ℕ)) := by
  intro x
  refine Prod.ext rfl ?_
  have hq : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  simp [positionScale, ← mul_assoc, hq]

private theorem inverseWindowVolume (q : ℕ+) :
    Measure.map (positionScale ((q : ℕ) : ℝ)⁻¹) (ambientMeasure.restrict (window q)) =
      ((q : ℕ) : ℝ≥0∞) • (residuePositionLawValue : Measure Space) := by
  have he := congrArg (fun ν => Measure.map (positionScale ((q : ℕ) : ℝ)⁻¹) ν)
    (positionScaleVolume q)
  rw [Measure.map_map (positionScaleContinuous _).measurable (positionScaleContinuous _).measurable,
    show positionScale ((q : ℕ) : ℝ)⁻¹ ∘ positionScale (q : ℕ) = id from
      funext (inversePositionScale q), Measure.map_id,
    Measure.map_smul _ (positionScaleContinuous _).measurable.aemeasurable] at he
  rw [he, smul_smul, ENNReal.mul_inv_cancel (by simp [q.ne_zero]) (by simp), one_smul]

private theorem dilationPositionScale (a : ℝ) (c d : ℕ) [NeZero d] (x : Space) :
    positionScale a (dilation c d x) = dilation c d (positionScale a x) := by
  apply Prod.ext
  · by_cases hz : dividesValue d x.1 <;> simp [positionScale, dilation, hz]
  change a * (ratio c d * x.2) = ratio c d * (a * x.2)
  ring

open private windowData from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

private theorem inverseDomainVolume (q : ℕ+) (c d : ℕ) [NeZero c] [NeZero d] :
    Measure.map (positionScale ((q : ℕ) : ℝ)⁻¹)
      (ambientMeasure.restrict (domain c d (q : ℕ))) =
    ((q : ℕ) : ℝ≥0∞) • ambientMeasure.restrict (domain c d 1) := by
  let F := positionScale ((q : ℕ) : ℝ)⁻¹
  have hF : Measurable F := (positionScaleContinuous _).measurable
  have hq : 0 < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hs : domain c d (q : ℕ) = F ⁻¹' domain c d 1 ∩ window q := by
    ext x
    have h₁ (v : ℝ) : ((q : ℕ) : ℝ)⁻¹ * v < 1 ↔ v < (q : ℕ) := by
      rw [mul_comm, ← div_eq_mul_inv, div_lt_one hq]
    simp only [domain, window, Set.mem_preimage, mem_prod, mem_ofPred_eq, mem_inter_iff,
      mem_univ, true_and, mem_Ioo, F, positionScale, h₁,
      mul_pos_iff_of_pos_left (inv_pos.mpr hq)]
    rw [mul_left_comm (ratio c d), h₁]
    tauto
  obtain ⟨hdom, -, -, -, hres, -⟩ := windowData c d
  rw [hs, ← Measure.restrict_restrict (hdom.preimage hF), ← Measure.restrict_map hF hdom,
    inverseWindowVolume, Measure.restrict_smul, hres]

set_option maxHeartbeats 1600000 in
theorem commonConditionalLaw_conditional : commonConditionalLawStatement := by
  intro A _ _ _ V hV Q hQ W hW D G hG hGval m r b act hact N L t χ μ hN hχ hμ
  dsimp only
  let Y := Coordinates m r
  let mass (q : ℕ+) : Measure (Space × Y) := ((q : ℕ) : ℝ≥0∞) • (μ q : Measure _)
  have hfinite (q : ℕ+) : IsFiniteMeasure (mass q) :=
    Measure.smul_finite (μ q : Measure (Space × Y)) (by simp)
  have hbase (q : ℕ+) : (mass q).fst = ambientMeasure.restrict (window q) :=
    enlargedMarginal N (rotatedRow b L t) μ hN hμ q
  have hoverlap (p q : ℕ+) (hpq : p ≤ q) :
      (mass q).restrict (Prod.fst ⁻¹' window p) = mass p := by
    rw [← restrictFiniteWindow p q (mass q) (hbase q)]
    apply overlapOfWeakLimits N (rotatedRow b L t) μ hμ p q hpq
    have ha := finiteWindowFrontierNull p q (mass q) (hbase q)
    exact (Measure.ae_ennreal_smul_measure_iff (by simp [q.ne_zero])).mp ha
  obtain ⟨ρ, hρ, hdis⟩ := disintegrateOverWindows mass hfinite hbase hoverlap
  letI := hρ
  have hlocal (q : ℕ+) :
      ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
        ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
          ∀ᵐ x ∂(ambientMeasure.restrict (domain c d (q : ℕ))),
            ρ (dilation c d x) =
              Measure.map (coordinateAction b act
                (rescalingMultiplier (primePowerLabels D G hH hOne χ) c d x.1)) (ρ x) := by
    let F := positionScale (q : ℕ)
    let Finv := positionScale ((q : ℕ) : ℝ)⁻¹
    let FJ := Prod.map F (id : Y → Y)
    let FinvJ := Prod.map Finv (id : Y → Y)
    have hF : Continuous F := positionScaleContinuous _
    have hFinv : Continuous Finv := positionScaleContinuous _
    have hFJ : Continuous FJ := hF.prodMap continuous_id
    have hFinvJ : Continuous FinvJ := hFinv.prodMap continuous_id
    let Nq i := enlargedCutoffNat (N i) q
    let ν := (μ q).map FinvJ
    have hNq : Tendsto (fun i => (Nq i : ℕ)) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ q.pos) hN
    have hμq : Tendsto (empirical b Nq L t) atTop (𝓝 ν) := by
      refine ((ProbabilityMeasure.continuous_map hFinvJ).continuousAt.tendsto.comp (hμ q)).congr ?_
      intro i
      apply Subtype.ext
      change ((enlargedEmpirical N (rotatedRow b L t) q i).map FinvJ : Measure (Space × Y)) =
        (empirical b Nq L t i : Measure (Space × Y))
      simp only [enlargedEmpirical, empirical, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hFinvJ.measurable (measurable_of_countable _)]
      congr 1
      funext n
      change (((n : profiniteIntValue), (((q : ℕ) : ℝ)⁻¹) * ((n : ℝ) / (N i : ℕ))),
        rotatedRow b L t i n) =
        (((n : profiniteIntValue), (n : ℝ) / (Nq i : ℕ)), rotatedRow b L t i n)
      congr 2
      change (((q : ℕ) : ℝ)⁻¹) * ((n : ℝ) / (N i : ℕ)) = (n : ℝ) / (Nq i : ℕ)
      simp only [Nq, enlargedCutoffNat, PNat.mul_coe, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    obtain ⟨hν, -, hH, hOne, hEq⟩ :=
      ScaleEquation.rescalingEquation V hV Q hQ W hW D G hG hGval b act hact Nq L t χ ν hNq hχ hμq
    let ρq := ρ.comap F hF.measurable
    haveI : IsMarkovKernel ρq := inferInstanceAs (IsMarkovKernel (ρ.comap F hF.measurable))
    letI := baseWindowFinite q
    have hdisq : (ν : Measure (Space × Y)).fst ⊗ₘ ρq = (ν : Measure (Space × Y)) := by
      have hcancel : Function.LeftInverse
          (Measure.map FinvJ) (Measure.map FJ) := by
        intro σ
        rw [Measure.map_map hFinvJ.measurable hFJ.measurable,
          show FinvJ ∘ FJ = id from funext (fun x => Prod.ext (inversePositionScale q x.1) rfl),
          Measure.map_id]
      apply hcancel.injective
      rw [hν, mapCompProdComap _ _ _ hF.measurable, positionScaleVolume,
        Measure.compProd_smul_left, hdis q]
      change _ = Measure.map FJ (Measure.map FinvJ (μ q : Measure (Space × Y)))
      rw [Measure.map_map hFJ.measurable hFinvJ.measurable,
        show FJ ∘ FinvJ = id from funext (fun x => Prod.ext (inversePositionScale' q x.1) rfl),
        Measure.map_id, smul_smul, ENNReal.inv_mul_cancel (by simp [q.ne_zero]) (by simp), one_smul]
    refine ⟨hH, hOne, ?_⟩
    intro c d _ _ hcd
    have hEq₁ := hEq ρq hdisq c d hcd
    have hEq₂ : ∀ᵐ x ∂(Measure.map Finv (ambientMeasure.restrict (domain c d (q : ℕ)))),
        ρq (dilation c d x) =
          Measure.map (coordinateAction b act
            (rescalingMultiplier (primePowerLabels D G hH hOne χ) c d x.1)) (ρq x) := by
      rw [inverseDomainVolume, Measure.ae_ennreal_smul_measure_iff (by simp [q.ne_zero])]
      exact hEq₁
    filter_upwards [ae_of_ae_map hFinv.measurable.aemeasurable hEq₂] with x hx
    change ρ (F (dilation c d (Finv x))) = _ at hx
    have he₁ : F (dilation c d (Finv x)) = dilation c d x :=
      (dilationPositionScale _ c d (Finv x)).trans (congrArg (dilation c d) (inversePositionScale' q x))
    change ρ (F (dilation c d (Finv x))) =
      Measure.map (coordinateAction b act
        (rescalingMultiplier (primePowerLabels D G hH hOne χ) c d x.1)) (ρ (F (Finv x))) at hx
    rwa [he₁, show F (Finv x) = x from inversePositionScale' q x] at hx
  obtain ⟨hH, hOne, -⟩ := hlocal 1
  refine ⟨hoverlap, ρ, hρ, hdis, hH, hOne, ?_⟩
  intro c d _ _ hcd
  rw [← (PartialDilations.exhaustion c d).2.2.1, ae_restrict_iUnion_iff]
  intro n
  let q : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
  obtain ⟨hH', hOne', hq⟩ := hlocal q
  exact hq c d hcd

open ExtractSpec ScaleReadingsSpec
open private tightPair map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

private def rowLaw {Y : Type*} [MeasurableSpace Y] (N : ℕ → ℕ+) (x : ℕ → ℕ → Y)
    (i : ℕ) : ProbabilityMeasure Y :=
  (uniformPrefix (N i) (N i).pos).map (x i)

private theorem mapRowLaw {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (N : ℕ → ℕ+) (x : ℕ → ℕ → Y) (i : ℕ) {f : Y → Z} (hf : Measurable f) :
    (rowLaw N x i).map f = rowLaw N (fun j n => f (x j n)) i :=
  map_map _ (measurable_of_countable _) hf

private theorem rowLawMass {Y : Type*} [MeasurableSpace Y] (N : ℕ → ℕ+)
    (x : ℕ → ℕ → Y) (i : ℕ) {s : Set Y} (hs : MeasurableSet s) :
    (rowLaw N x i : Measure Y) s =
      (((Finset.Icc 1 (N i : ℕ)).filter (· ∈ x i ⁻¹' s)).card : ℝ≥0∞) / (N i : ℕ) := by
  classical
  rw [rowLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hs,
    prefixMass]

private theorem normTightRow {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y] [MeasurableSpace Y] [BorelSpace Y]
    (N : ℕ → ℕ+) (x : ℕ → ℕ → Y) (hN : IsCutoffSequence (fun i => (N i : ℕ)))
    (ht : IsTight _ hN x) :
    TightLaws (rowLaw N x) := by
  rw [TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨K, hK⟩ := ht δ (by simpa using hδ)
  refine ⟨Metric.closedBall 0 K, isCompact_closedBall 0 K, ?_⟩
  rintro _ ⟨i, rfl⟩
  change (((uniformPrefix (N i) (N i).pos).map (x i) : ProbabilityMeasure Y) :
    Measure Y) (Metric.closedBall 0 K)ᶜ ≤ ε
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_of_countable _) Metric.isClosed_closedBall.measurableSet.compl]
  have hs : x i ⁻¹' (Metric.closedBall (0 : Y) K)ᶜ = {n | K < ‖x i n‖} := by
    ext n
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [hs]
  exact (hK i).le.trans hδε.le

private theorem compactRow {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] (laws : ℕ → ProbabilityMeasure Y) : TightLaws laws := by
  rw [TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  exact fun ε _ => ⟨univ, isCompact_univ, by simp⟩

private theorem mapTightRows {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (laws : ℕ → ProbabilityMeasure X)
    (h : TightLaws laws) (f : X → Y) (hf : Continuous f) :
    TightLaws (fun i => (laws i).map f) := by
  have ht := h.map hf
  convert ht using 1
  ext ν
  simp only [mem_range, mem_image, ProbabilityMeasure.toMeasure_map]
  aesop

/-- Restriction to injectively sampled arguments in a fixed larger prefix only
increases a tail bound by the ratio of the prefix lengths. -/
private theorem sampleTight {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (N : ℕ → ℕ+) (q C : ℕ+) (row : ℕ → ℕ → Y) (fallback : Y)
    (addr : ℕ → Option ℕ)
    (haddr : ∀ n k : ℕ, 1 ≤ n → ∀ i : ℕ, n ≤ (enlargedCutoffNat (N i) q : ℕ) →
      addr n = some k → 1 ≤ k ∧ k ≤ (enlargedCutoffNat (N i) C : ℕ))
    (hinj : ∀ n n' k, addr n = some k → addr n' = some k → n = n')
    (ht : TightLaws (rowLaw (fun i => enlargedCutoffNat (N i) C) row)) :
    TightLaws (rowLaw (fun i => enlargedCutoffNat (N i) q)
      (fun i n => (addr n).elim fallback (row i))) := by
  classical
  simp only [TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  let a : ℝ≥0∞ := ((C : ℕ) : ℝ≥0∞) / (q : ℕ)
  have ha₀ : a ≠ 0 := by simp [a, q.ne_zero, C.ne_zero]
  have hat : a ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp [q.ne_zero])
  obtain ⟨K, hK, hmass⟩ := ht (ε / a) (ENNReal.div_pos hε.ne' hat)
  have hK' : IsCompact (insert fallback K) := hK.insert _
  refine ⟨insert fallback K, hK', ?_⟩
  rintro _ ⟨i, rfl⟩
  let Nq (i : ℕ) := enlargedCutoffNat (N i) q
  let NC (i : ℕ) := enlargedCutoffNat (N i) C
  let src := (Finset.Icc 1 (Nq i : ℕ)).filter
    (· ∈ (fun n => (addr n).elim fallback (row i)) ⁻¹' (insert fallback K)ᶜ)
  let tgt := (Finset.Icc 1 (NC i : ℕ)).filter (· ∈ row i ⁻¹' Kᶜ)
  have hc : src.card ≤ tgt.card := by
    apply Finset.card_le_card_of_injOn (fun n => (addr n).getD 0)
    · intro n hn
      have hh : n ∈ Finset.Icc 1 (Nq i : ℕ) ∧
          (addr n).elim fallback (row i) ∉ insert fallback K := Finset.mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hh.1
      cases he : addr n with
      | none => simp [he] at hh
      | some k =>
        have hk := haddr n k hn₁ i hn₂ he
        exact Finset.mem_filter.mpr
          ⟨by simpa [he] using Finset.mem_Icc.mpr hk,
            fun h => hh.2 (by simpa [he] using Or.inr h)⟩
    · intro n hn n' hn' heq
      have hn₁ := (Finset.mem_filter.mp hn).2
      have hn₂ := (Finset.mem_filter.mp hn').2
      cases h₁ : addr n with
      | none => simp [h₁] at hn₁
      | some k =>
        cases h₂ : addr n' with
        | none => simp [h₂] at hn₂
        | some k' =>
          have hk : k = k' := by simpa [h₁, h₂] using heq
          exact hinj n n' k h₁ (hk.symm ▸ h₂)
  have hm := hmass _ (mem_range_self i)
  rw [rowLawMass _ _ _ hK.isClosed.measurableSet.compl] at hm
  rw [rowLawMass _ _ _ hK'.isClosed.measurableSet.compl]
  change (src.card : ℝ≥0∞) / (Nq i : ℕ) ≤ ε
  change (tgt.card : ℝ≥0∞) / (NC i : ℕ) ≤ ε / a at hm
  calc
    _ ≤ (tgt.card : ℝ≥0∞) / (Nq i : ℕ) :=
      ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ = a * ((tgt.card : ℝ≥0∞) / (NC i : ℕ)) := by
      simp only [a, Nq, NC, enlargedCutoffNat, PNat.mul_coe, Nat.cast_mul]
      symm
      rw [← ENNReal.mul_div_mul_comm (Or.inl (by simp [q.ne_zero])) (Or.inl (by simp)),
        mul_left_comm ((q : ℕ) : ℝ≥0∞) ((C : ℕ) : ℝ≥0∞),
        ENNReal.mul_div_mul_left _ _ (by simp [C.ne_zero]) (by simp)]
    _ ≤ a * (ε / a) := by gcongr
    _ = ε := ENNReal.mul_div_cancel ha₀ hat

private def primitiveAddress (s : ℚ) (c d : ℕ+) (n : ℕ) : Option ℕ :=
  let j := primitiveArgument s n
  if 0 < j ∧ (d : ℕ) ∣ j.toNat then some ((c : ℕ) * (j.toNat / (d : ℕ))) else none

private def addressCutoff (s : ℚ) (c q : ℕ+) : ℕ+ :=
  ⟨(c : ℕ) * ((primitiveSlope s : ℕ) * (q : ℕ) + (primitiveIntercept s).natAbs),
    Nat.mul_pos c.pos (Nat.add_pos_left (Nat.mul_pos (primitiveSlope s).pos q.pos) _)⟩

private theorem addressBound (s : ℚ) (c d q N : ℕ+) {n k : ℕ}
    (hn : n ≤ (enlargedCutoffNat N q : ℕ)) (hk : primitiveAddress s c d n = some k) :
    1 ≤ k ∧ k ≤ (enlargedCutoffNat N (addressCutoff s c q) : ℕ) := by
  simp only [primitiveAddress] at hk
  split at hk
  next h =>
    injection hk with he
    subst k
    have hpos : 0 < (primitiveArgument s n).toNat := by omega
    have hge : (d : ℕ) ≤ (primitiveArgument s n).toNat :=
      Nat.le_of_dvd hpos h.2
    have hdiv : 0 < (primitiveArgument s n).toNat / (d : ℕ) :=
      Nat.div_pos hge d.pos
    refine ⟨Nat.mul_pos c.pos hdiv, ?_⟩
    have h₀ : (primitiveArgument s n).toNat ≤
        (primitiveSlope s : ℕ) * n + (primitiveIntercept s).natAbs := by
      have hle : primitiveIntercept s ≤ ((primitiveIntercept s).natAbs : ℤ) := Int.le_natAbs
      have hle' : primitiveArgument s n ≤
          (((primitiveSlope s : ℕ) * n + (primitiveIntercept s).natAbs : ℕ) : ℤ) := by
        change ((primitiveSlope s : ℕ) : ℤ) * n + primitiveIntercept s ≤ _
        push_cast
        exact add_le_add_right (by simpa using hle) _
      simpa only [Int.toNat_natCast] using Int.toNat_le_toNat hle' 
    have h₁ : (primitiveSlope s : ℕ) * n + (primitiveIntercept s).natAbs ≤
        ((primitiveSlope s : ℕ) * (q : ℕ) + (primitiveIntercept s).natAbs) * (N : ℕ) := by
      rw [add_mul, mul_assoc]
      exact add_le_add (Nat.mul_le_mul_left _ hn)
        (Nat.le_mul_of_pos_right _ N.pos)
    have hm := Nat.mul_le_mul_left (c : ℕ) ((Nat.div_le_self _ (d : ℕ)).trans (h₀.trans h₁))
    change (c : ℕ) * ((primitiveArgument s n).toNat / (d : ℕ)) ≤
      ((c : ℕ) * ((primitiveSlope s : ℕ) * (q : ℕ) + (primitiveIntercept s).natAbs)) * (N : ℕ)
    rw [mul_assoc]
    exact hm
  next => contradiction

private theorem addressInjective (s : ℚ) (c d : ℕ+) {n n' k : ℕ}
    (hn : primitiveAddress s c d n = some k) (hn' : primitiveAddress s c d n' = some k) :
    n = n' := by
  simp only [primitiveAddress] at hn hn'
  split at hn
  next h =>
    split at hn'
    next h' =>
      injection hn with e
      injection hn' with e'
      have hd := Nat.eq_of_mul_eq_mul_left c.pos (e.trans e'.symm)
      have he : (primitiveArgument s n).toNat = (primitiveArgument s n').toNat := by
        rw [← Nat.div_mul_cancel h.2, ← Nat.div_mul_cancel h'.2, hd]
      have he' : primitiveArgument s n = primitiveArgument s n' := by omega
      change ((primitiveSlope s : ℕ) : ℤ) * n + primitiveIntercept s =
        ((primitiveSlope s : ℕ) : ℤ) * n' + primitiveIntercept s at he'
      rw [add_left_inj] at he'
      have ha : ((primitiveSlope s : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (primitiveSlope s).ne_zero
      exact_mod_cast mul_left_cancel₀ ha he'
    next => contradiction
  next => contradiction

private theorem primitiveReadAddress {Y : Type*} [Zero Y] (row : ℕ → Y) (s : ℚ)
    (c d : ℕ+) (n : ℕ) :
    primitiveReading 0 row s c d n = (primitiveAddress s c d n).elim 0 row := by
  classical
  by_cases hj : 0 < primitiveArgument s n
  · by_cases hd : (d : ℕ) ∣ (primitiveArgument s n).toNat
    · simp [ScaleReadingsSpec.primitiveReading, ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hj, primitiveAddress, hd,
        ArithmeticShiftLaws.scaleReading_eq, Nat.mul_div_assoc _ hd]
    · simp [ScaleReadingsSpec.primitiveReading, ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hj, primitiveAddress, hd,
        ArithmeticShiftLaws.scaleReading_eq]
  · simp [ScaleReadingsSpec.primitiveReading, ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hj, primitiveAddress]

private theorem primitiveBaseAddress {Y : Type*} (fallback : Y) (row : ℕ → Y)
    (s : ℚ) (n : ℕ) :
    signedExtension fallback row (primitiveArgument s n) =
      (primitiveAddress s 1 1 n).elim fallback row := by
  by_cases h : 0 < primitiveArgument s n <;> simp [primitiveAddress, CoreSpec.signedExtension, h]

private theorem indexedRowTight {ι : Type*} [Countable ι] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (N : ℕ → ℕ+) (row : ℕ → ℕ → ι → Y)
    (h : ∀ j, TightLaws (rowLaw N (fun i n => row i n j))) : TightLaws (rowLaw N row) := by
  apply Extract.tightCountableProduct
  intro j
  simpa only [mapRowLaw N row _ (measurable_pi_apply j)] using h j

private theorem pairRowTight {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (N : ℕ → ℕ+) (x : ℕ → ℕ → X) (y : ℕ → ℕ → Y)
    (hx : TightLaws (rowLaw N x)) (hy : TightLaws (rowLaw N y)) :
    TightLaws (rowLaw N (fun i n => (x i n, y i n))) := by
  apply tightPair
  · simpa only [mapRowLaw N _ _ measurable_fst] using hx
  · simpa only [mapRowLaw N _ _ measurable_snd] using hy

private theorem baseRowsTight (N : ℕ → ℕ+) (q : ℕ+) :
    TightLaws (rowLaw (fun i => enlargedCutoffNat (N i) q)
      (fun i n => ((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)))) := by
  rw [TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨univ ×ˢ Icc (0 : ℝ) (q : ℕ), isCompact_univ.prod isCompact_Icc, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [rowLawMass _ _ _ (MeasurableSet.univ.prod measurableSet_Icc).compl]
  have hz : ((Finset.Icc 1 (enlargedCutoffNat (N i) q : ℕ)).filter
      (· ∈ (fun n : ℕ => ((n : profiniteIntValue), (n : ℝ) / (N i : ℕ))) ⁻¹'
        (univ ×ˢ Icc (0 : ℝ) (q : ℕ))ᶜ)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hn, hx⟩ := Finset.mem_filter.mp hn
    have hN : (0 : ℝ) < (N i : ℕ) := by exact_mod_cast (N i).pos
    apply hx
    refine ⟨mem_univ _, by positivity, (div_le_iff₀ hN).mpr ?_⟩
    exact_mod_cast (Finset.mem_Icc.mp hn).2
  rw [hz]
  simp

open private continuousScalarAction coordinateAction_eval from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
theorem simultaneousExtraction_conditional : simultaneousExtractionStatement := by
  intro A _ _ _ V hV Q hQ W hW D G hG hGval m r b N L t χ hN ht hχ F _ _ _ _ marks hmarks
  dsimp only
  let Nq (q : ℕ+) (i : ℕ) := enlargedCutoffNat (N i) q
  let obs (i n : ℕ) := observe V (L i) n
  let ξ (i n : ℕ) (k : Fin m) := xi D G V L i n (b k)
  let T (i n : ℕ) := rotationPhase D G t i n
  let Y := rotatedRow b L t
  have hNq (q : ℕ+) : IsCutoffSequence (fun i => (Nq q i : ℕ)) :=
    ⟨fun i => (Nq q i).pos, tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ q.pos) hN.2⟩
  have hflo (q : ℕ+) (i : ℕ) : ⌊((q : ℕ) : ℝ) * (N i : ℕ)⌋₊ = (Nq q i : ℕ) := by
    simp [Nq, enlargedCutoffNat, ← Nat.cast_mul, PNat.mul_coe]
  have hq₁ (q : ℕ+) : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.pos
  have hobs (q : ℕ+) : TightLaws (rowLaw (Nq q) obs) := by
    apply normTightRow _ _ (hNq q)
    have h := ArithmeticShiftLaws.tight_enlargedPrefix V hV (fun i => (N i : ℕ)) hN L ht (q : ℕ) (hq₁ q)
    unfold IsTight at h ⊢
    simpa only [hflo] using h
  have hξ (q : ℕ+) : TightLaws (rowLaw (Nq q) ξ) := by
    apply normTightRow _ _ (hNq q)
    have h := ArithmeticShiftLaws.scaleTight V hV Q hQ W hW D G hG hGval r (fun i => (N i : ℕ)) hN L ht
      (q : ℕ) (hq₁ q) m b
    unfold IsTight at h ⊢
    simpa only [hflo] using h
  have hT (q : ℕ+) : TightLaws (rowLaw (Nq q) T) := compactRow _
  let act := RetainedModule.action D G V Q hV hQ hW
  have hact a x : (act a x : A) = (x : A) * (embed D G a : A) := rfl
  let rot : Torus D G × Coordinates m r → Coordinates m r := fun x =>
    coordinateAction b act (scalarUnits D G x.1⁻¹) x.2
  have hc : Continuous rot := by
    have hh := continuousScalarAction (r := r) b act hact (1 : (B D G)ˣ)
    simpa [rot, Function.comp_def] using
      hh.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
  have hrot (i n : ℕ) : rot (T i n, ξ i n) = Y i n := by
    change coordinateAction b act (scalarUnits D G (T i n)⁻¹) (ξ i n) = _
    rw [map_inv, show scalarUnits D G (T i n) = rotation D G t i n from rfl]
    rw [coordinateAction_eval b act _ (xi D G V L i n)]
    have hh := RotatedScale.rotatedObservationAction D G V r L t act
      (RetainedModule.rightAction D G act r) hact (fun _ _ _ => rfl) i n
    exact (congrArg (fun f k => f (b k)) hh).symm
  have hY (q : ℕ+) : TightLaws (rowLaw (Nq q) Y) := by
    have hh := mapTightRows _ (pairRowTight (Nq q) T ξ (hT q) (hξ q)) rot hc
    simpa only [mapRowLaw _ _ _ hc.measurable, hrot] using hh
  have hPrimitive (q : ℕ+) (s : ℚ) :
      TightLaws (rowLaw (Nq q) (fun i n => primitiveRow b L t i n s)) := by
    apply pairRowTight
    · apply indexedRowTight
      intro c
      apply indexedRowTight
      intro d
      simp only [primitiveReadAddress]
      exact sampleTight N q (addressCutoff s c q) obs 0 (primitiveAddress s c d)
        (fun _ _ _ _ hn hk => addressBound s c d q _ hn hk)
        (fun _ _ _ hn hn' => addressInjective s c d hn hn') (hobs _)
    · apply pairRowTight
      · simp only [primitiveBaseAddress]
        exact sampleTight N q (addressCutoff s 1 q) ξ 0 (primitiveAddress s 1 1)
          (fun _ _ _ _ hn hk => addressBound s 1 1 q _ hn hk)
          (fun _ _ _ hn hn' => addressInjective s 1 1 hn hn') (hξ _)
      · apply pairRowTight
        · simp only [primitiveBaseAddress]
          exact sampleTight N q (addressCutoff s 1 q) Y 0 (primitiveAddress s 1 1)
            (fun _ _ _ _ hn hk => addressBound s 1 1 q _ hn hk)
            (fun _ _ _ hn hn' => addressInjective s 1 1 hn hn') (hY _)
        · exact compactRow _
  let rows (i n : ℕ) := (primitiveRow b L t i n, marks i n)
  have hrows (q : ℕ+) : TightLaws (enlargedEmpirical N rows q) := by
    apply pairRowTight (Nq q) _ _ (baseRowsTight N q)
    apply pairRowTight
    · exact indexedRowTight _ _ (hPrimitive q)
    · have hh := hmarks q
      change TightLaws (fun i => (rowLaw (Nq q)
        (fun i n => (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)), marks i n)) i).map Prod.snd) at hh
      simpa only [mapRowLaw _ _ _ measurable_snd] using hh
  obtain ⟨φ, μ, hφ, hμ⟩ := simultaneousSubsequence _ hrows
  exact ⟨φ, μ, hφ, hμ, fun p => (hχ p).comp hφ.tendsto_atTop⟩

end
end ArithmeticShiftLaws.ExtendedOrbit

universe v8_closure_d0633efd0b671fa0_u0 v8_closure_d0633efd0b671fa0_u1
theorem _root_.«ArithmeticShiftLaws».«ExtendedOrbit».«commonConditionalLaw» : _root_.«ArithmeticShiftLaws».«ExtendedOrbitSpec».«commonConditionalLawStatement» :=
  @_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«commonConditionalLaw_conditional»
theorem _root_.«ArithmeticShiftLaws».«ExtendedOrbit».«positiveOrbit» : _root_.«ArithmeticShiftLaws».«ExtendedOrbitSpec».«positiveOrbitStatement».{v8_closure_d0633efd0b671fa0_u0, v8_closure_d0633efd0b671fa0_u1} :=
  @_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«positiveOrbit_conditional».{v8_closure_d0633efd0b671fa0_u0, v8_closure_d0633efd0b671fa0_u1} (@_root_.«ArithmeticShiftLaws».«LawOrbit».«fixedLaw».{v8_closure_d0633efd0b671fa0_u0, v8_closure_d0633efd0b671fa0_u1}) (@_root_.«ArithmeticShiftLaws».«PrimePowerTranslate».«criterion».{v8_closure_d0633efd0b671fa0_u1}) (@_root_.«ArithmeticShiftLaws».«PrimePowerTranslate».«formula».{v8_closure_d0633efd0b671fa0_u1})
theorem _root_.«ArithmeticShiftLaws».«ExtendedOrbit».«simultaneousExtraction» : _root_.«ArithmeticShiftLaws».«ExtendedOrbitSpec».«simultaneousExtractionStatement» :=
  @_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«simultaneousExtraction_conditional»
