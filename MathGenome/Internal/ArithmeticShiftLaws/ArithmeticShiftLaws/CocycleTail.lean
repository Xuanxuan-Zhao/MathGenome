import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CocycleTail
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CocycleCharacters
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitValuations
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set
open scoped BigOperators

namespace ArithmeticShiftLaws.CocycleTail

open ResidueSpecs PartialDilationsSpec RealUnitInvarianceSpec
open OrbitCoordinatesSpec PrimeIncrementsSpec UnitCocycleSpec CocycleTailSpec

open private law window law_eq_prod unit_domain position_ne_zero measurable_valuations
  prime_domain valuations_prime_dilation increase measurable_increase
  update_quasiMeasurePreserving from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DilationErgodic
open private unitPartUnitMul from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitValuations

noncomputable section

private abbrev V := Nat.Primes → ℕ
private abbrev valVector (z : profiniteIntValue) : V := fun p => valuationValue p z
private abbrev valLaw : Measure V := haarValue.map valVector

variable {a b : ℕ}

local instance : MeasurableSpace profiniteIntValueˣ := borel _
local instance : BorelSpace profiniteIntValueˣ := ⟨rfl⟩

private def remainder (f : Space → GStar a b) (γ : ℝ →+ GStar a b)
    (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)) (x : Space) : GStar a b :=
  f x - γ (Real.log x.2) - (ψ (unitPart x.1)).toAdd

private theorem factor_remainder
    (f : Space → GStar a b) (γ : ℝ →+ GStar a b)
    (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))
    (hf : Measurable f) (hγ : Continuous γ) (hψ : Continuous ψ)
    (hr : ∀ (r : ℝ), 0 < r →
      ∀ᵐ x ∂law (min 1 r⁻¹), f (unitDilation 1 r x) - f x = γ (Real.log r))
    (hu : ∀ u : profiniteIntValueˣ, ∀ᵐ x ∂law 1,
      f (unitDilation u 1 x) - f x = (ψ u).toAdd) :
    ∃ B : V → GStar a b, Measurable B ∧
      ∀ᵐ x ∂law 1, remainder f γ ψ x = B (valVector x.1) := by
  have hψ' : Continuous (fun u => (ψ u).toAdd) := hψ
  have hm : Measurable (remainder f γ ψ) :=
    (hf.sub (hγ.measurable.comp (Real.measurable_log.comp measurable_snd))).sub
      (hψ'.measurable.comp
        (ResidueQuotient.unitPartMeasurable.comp measurable_fst))
  rw [law_eq_prod]
  refine UnitValuations.factorsThroughValuations 1 one_pos _ hm.aemeasurable ?_ ?_
  · intro r hr0
    rw [← law_eq_prod]
    have hsub : window (min 1 r⁻¹) ⊆ window 1 :=
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le (min_le_left _ _)⟩
    have hmeas : MeasurableSet (window (min 1 r⁻¹)) :=
      MeasurableSet.univ.prod measurableSet_Ioo
    have he : ∀ᵐ x ∂law 1, x ∈ window (min 1 r⁻¹) →
        f (unitDilation 1 r x) - f x = γ (Real.log r) := by
      apply (ae_restrict_iff' hmeas).mp
      rw [Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub]
      exact hr r hr0
    filter_upwards [he, ae_restrict_mem (μ := ambientMeasure)
      (MeasurableSet.univ.prod measurableSet_Ioo : MeasurableSet (window 1))]
      with x hx hx1 hxr
    have hmem : x ∈ window (min 1 r⁻¹) :=
      ⟨mem_univ _, (unit_domain hr0 x.2).mpr ⟨hx1.2, hxr⟩⟩
    have h := sub_eq_iff_eq_add.mp (hx hmem)
    simp only [unitDilation, Units.val_one, one_mul] at h
    simp only [remainder, Real.log_mul hr0.ne' hx1.2.1.ne', map_add, h]
    abel
  · intro u
    rw [← law_eq_prod]
    have hp : ∀ᵐ x ∂law 1, unitPart ((u : profiniteIntValue) * x.1) = u * unitPart x.1 := by
      rw [law_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (unitPartUnitMul u)
    filter_upwards [hu u, hp] with x hx hp
    have h := sub_eq_iff_eq_add.mp hx
    simp only [unitDilation, one_mul] at h
    simp only [remainder, h, hp, map_mul, toAdd_mul]
    abel

variable {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ}
variable (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
variable (γ : ℝ →+ GStar a b)
    (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))

private theorem prime_support (p : Nat.Primes) :
    (p.val * 1).primeFactors.subtype Nat.Prime = {p} := by
  classical
  ext q
  simp only [mul_one, Finset.mem_subtype]
  rw [show p.val.primeFactors = {p.val} by
    simpa only [pow_one] using (Nat.primeFactors_prime_pow one_ne_zero p.prop)]
  constructor
  · intro h
    exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp h))
  · intro h
    exact Finset.mem_singleton.mpr (congrArg Subtype.val (Finset.mem_singleton.mp h))

private theorem unitPart_eq (z : profiniteIntValue) :
    unitPart z = ResidueQuotientSpec.unitPart z := rfl

private theorem unit_part_prime_dilation (p : Nat.Primes) [NeZero p.val]
    (x : Space) (hx : ∀ q, x.1 q ≠ 0) :
    unitPart (dilation p.val 1 x).1 = primeUnitPart p * unitPart x.1 := by
  have hd : dividesValue 1 x.1 := Subsingleton.elim _ _
  have h := ResidueQuotient.rescaleUnitPart p.val 1 ⟨x.1, hd⟩ hx
  rw [Nat.cast_one, div_one, ResidueQuotient.rationalUnitPartNat p.val] at h
  have he : (dilation p.val 1 x).1 = ResidueQuotientSpec.rescale p.val 1 ⟨x.1, hd⟩ := by
    simp [dilation, hd]
  rw [he]
  simpa only [primeUnitPart, unitPart_eq, diagonalValue, Int.cast_natCast] using h

private theorem valuation_step (f : Space → GStar a b) (hsol : SatisfiesAdditiveRescaling e A f)
    {B : V → GStar a b} (hB : Measurable B)
    (hfac : ∀ᵐ x ∂law 1, remainder f γ ψ x = B (valVector x.1)) (p : Nat.Primes) :
    ∀ᵐ v ∂valLaw, B (increase p v) - B v =
      primeIncrement e A γ ψ p (v p + 1) - primeIncrement e A γ ψ p (v p) := by
  classical
  let : NeZero p.val := ⟨p.prop.ne_zero⟩
  let Ω := domain p.val 1 1
  have hDom : Ω ⊆ window 1 := fun x hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩
  have hRange : range p.val 1 1 ⊆ window 1 :=
    fun x hx => ⟨mem_univ _, hx.2.1, hx.2.2.1⟩
  have h₁ := ae_mono (Measure.restrict_mono hDom le_rfl) hfac
  have h₂ := (PartialDilations.finiteDilation p.val 1 1 one_pos).2.2.quasiMeasurePreserving.ae
    (ae_mono (Measure.restrict_mono hRange le_rfl) hfac)
  have h₃ := hsol p.val 1 (Nat.coprime_one_right _)
  have hΩ : ambientMeasure.restrict Ω = law (p.val : ℝ)⁻¹ :=
    congrArg (ambientMeasure.restrict) (prime_domain p)
  have hn : ∀ᵐ x ∂ambientMeasure.restrict Ω, ∀ q, x.1 q ≠ 0 := by
    rw [hΩ, law_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae ResidueQuotient.coordinatesNonzero
  have hu : ∀ᵐ x ∂ambientMeasure.restrict Ω, 0 < x.2 := by
    rw [hΩ]
    exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono
      (fun _ hx => hx.2.1)
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have he : ∀ᵐ x ∂ambientMeasure.restrict Ω,
      B (increase p (valVector x.1)) - B (valVector x.1) =
        primeIncrement e A γ ψ p (valVector x.1 p + 1) -
          primeIncrement e A γ ψ p (valVector x.1 p) := by
    filter_upwards [h₁, h₂, h₃, hn, hu] with x hx hy hz hx0 hxu
    have hv : valVector (dilation p.val 1 x).1 = increase p (valVector x.1) :=
      valuations_prime_dilation p x hx0
    have hval : valuationValue p (dilation p.val 1 x).1 = valuationValue p x.1 + 1 := by
      simpa [increase] using congrFun hv p
    have hreal : (dilation p.val 1 x).2 = (p.val : ℝ) * x.2 := by
      simp [dilation, ratio]
    have hunit := unit_part_prime_dilation p x hx0
    change f (dilation p.val 1 x) - f x = _ at hz
    have hval' : valuationValue p (dilation p.val 1 (x.1, 0)).1 =
        valuationValue p x.1 + 1 := hval
    unfold additiveIncrement at hz
    dsimp only at hz
    erw [prime_support p, Finset.sum_singleton, hval'] at hz
    have hz' := sub_eq_iff_eq_add.mp hz
    rw [← hv, ← hy, ← hx]
    simp only [remainder, hz', hreal, Real.log_mul hp.ne' hxu.ne', map_add,
      hunit, map_mul, toAdd_mul, primeIncrement, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_nsmul, one_nsmul, valVector]
    abel
  -- The prime dilation domain contains a positive-length interval over every residue.
  rw [hΩ, law_eq_prod] at he
  have hm (d : ℕ → GStar a b) : Measurable d := Measurable.of_discrete
  apply (ae_map_iff measurable_valuations.aemeasurable
    (measurableSet_eq_fun ((hB.comp (measurable_increase p)).sub hB)
      (((hm (primeIncrement e A γ ψ p)).comp ((measurable_pi_apply p).add_const 1)).sub
        ((hm (primeIncrement e A γ ψ p)).comp (measurable_pi_apply p))))).mpr
  let : NeZero ((volume : Measure ℝ).restrict (Ioo 0 (p.val : ℝ)⁻¹)) :=
    ⟨position_ne_zero (inv_pos.mpr hp)⟩
  exact (Measure.ae_ae_of_ae_prod he).mono (fun _ hx => hx.exists.choose_spec)

private theorem fibre_increments (B : V → GStar a b) (d : Nat.Primes → ℕ → GStar a b)
    (hstep : ∀ p, ∀ᵐ v ∂valLaw, B (increase p v) - B v = d p (v p + 1) - d p (v p))
    (p : Nat.Primes) (k j : ℕ) :
    ∀ᵐ v ∂valLaw, B (Function.update v p (k + j)) - B (Function.update v p k) =
      d p (k + j) - d p k := by
  classical
  -- Prescribing one valuation preserves null sets under inverse image.
  have hs (l : ℕ) : ∀ᵐ v ∂valLaw,
      B (Function.update v p (l + 1)) - B (Function.update v p l) = d p (l + 1) - d p l := by
    filter_upwards [(update_quasiMeasurePreserving p l).ae (hstep p)] with v hv
    simpa [increase, Function.update_idem] using hv
  induction j with
  | zero => simp
  | succ j ih =>
    filter_upwards [ih, hs (k + j)] with v hv hw
    rw [← Nat.add_assoc]
    calc
      B (Function.update v p (k + j + 1)) - B (Function.update v p k) =
          (B (Function.update v p (k + j + 1)) - B (Function.update v p (k + j))) +
            (B (Function.update v p (k + j)) - B (Function.update v p k)) := by abel
      _ = d p (k + j + 1) - d p k := by rw [hw, hv]; abel

private theorem split_finite (B : V → GStar a b) (d : Nat.Primes → ℕ → GStar a b)
    (hzero : ∀ p, d p 0 = 0)
    (hinc : ∀ (p : Nat.Primes) (k j : ℕ), ∀ᵐ v ∂valLaw,
      B (Function.update v p (k + j)) - B (Function.update v p k) = d p (k + j) - d p k)
    (s : Finset Nat.Primes) :
    ∀ᵐ v ∂valLaw, B v = (∑ p ∈ s, d p (v p)) + B (fun p => if p ∈ s then 0 else v p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    filter_upwards [(update_quasiMeasurePreserving p 0).ae ih,
      ae_all_iff.mpr (hinc p 0)] with v hv hstep
    have h := sub_eq_iff_eq_add.mp (by
      simpa only [zero_add, Function.update_eq_self, hzero, sub_zero] using hstep (v p) :
        B v - B (Function.update v p 0) = d p (v p))
    rw [h, hv, Finset.sum_insert hp, add_assoc]
    have hsum : (∑ q ∈ s, d q (Function.update v p 0 q)) = ∑ q ∈ s, d q (v q) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)]
    have hreset : (fun q => if q ∈ s then 0 else Function.update v p 0 q) =
        (fun q => if q ∈ insert p s then 0 else v q) := by
      funext q
      by_cases hqp : q = p
      · subst q
        simp [hp]
      · simp [hqp, Finset.mem_insert]
    rw [hsum, hreset]

theorem decomposition : decompositionStatement := by
  classical
  intro D _ _ K a b e A f γ ψ hf hsol hγ hψ hr hu
  dsimp only
  obtain ⟨B, hB, hfac⟩ := factor_remainder f γ ψ hf hγ hψ hr hu
  have hstep := valuation_step e A γ ψ f hsol hB hfac
  have hinc := fibre_increments B (primeIncrement e A γ ψ) hstep
  refine ⟨B, hB, hfac, hinc, ?_⟩
  intro y
  -- Evaluate the remainder on the tail vector extended by zero at the lower primes.
  let fill (w : ({p : Nat.Primes // y < p.val} → ℕ)) (p : Nat.Primes) :=
    if h : y < p.val then w ⟨p, h⟩ else 0
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro p
    change Measurable (fun w : ({q : Nat.Primes // y < q.val} → ℕ) =>
      if h : y < p.val then w ⟨p, h⟩ else 0)
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  refine ⟨B ∘ fill, hB.comp hm, ?_⟩
  filter_upwards [split_finite B (primeIncrement e A γ ψ)
    (PrimeIncrements.primeIncrement_zero e A γ ψ) hinc ((Finset.range (y + 1)).subtype Nat.Prime)]
    with v hv
  rw [hv]
  simp only [Function.comp_apply]
  congr 2
  funext p
  have he : p ∈ (Finset.range (y + 1)).subtype Nat.Prime ↔ ¬ y < p.val := by
    erw [Finset.mem_subtype, Finset.mem_range]
    omega
  by_cases h : y < p.val
  · erw [ite_eq_right (fun hmem => (he.mp hmem) h)]
    simp [fill, h]
  · erw [ite_eq_left (he.mpr h)]
    simp [fill, h]

end

end ArithmeticShiftLaws.CocycleTail
