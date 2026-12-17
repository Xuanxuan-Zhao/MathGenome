import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CompensatedSeries
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeIncrements
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartialDilations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.OrbitCoordinates
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics

namespace ArithmeticShiftLaws.CompensatedSeries

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
open ResidueSpecs PartialDilationsSpec PrimeIncrementsSpec OrbitCoordinatesSpec UnitCocycleSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private unitPart_mul unitPart_nat_mul valuation_mul from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient
open private measurableClass ratio_pos from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartialDilations

variable {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
variable (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
variable (γ : ℝ →+ GStar a b)
variable (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))

private theorem measurable_unit_map (hψ : FactorsThroughResidue ψ) :
    Measurable (fun z : profiniteIntValue => (ψ (unitPart z)).toAdd) := by
  obtain ⟨m, hm, ψm, rfl⟩ := hψ
  letI : MeasurableSpace profiniteIntValueˣ := borel _
  letI : BorelSpace profiniteIntValueˣ := ⟨rfl⟩
  letI : MeasurableSpace (ZMod m)ˣ := ⊤
  let r : profiniteIntValueˣ → (ZMod m)ˣ :=
    Units.map (residueValue m).toMonoidHom
  have hr : Measurable r := by
    intro s _
    have hset : r ⁻¹' s =
        (fun w : profiniteIntValueˣ => residueValue m (w : profiniteIntValue)) ⁻¹'
          ((↑) '' s : Set (ZMod m)) := by
      ext w
      exact ⟨fun hw => ⟨r w, hw, rfl⟩, fun ⟨v, hv, he⟩ =>
        by change r w ∈ s; exact (Units.ext he : v = r w) ▸ hv⟩
    rw [hset]
    exact ((OrdinaryV89.ProfiniteInt.continuous_residue m).comp Units.continuous_val).measurable
      MeasurableSet.of_discrete
  exact (measurable_of_countable (fun w : (ZMod m)ˣ => (ψm w).toAdd)).comp
    (hr.comp ResidueQuotient.unitPartMeasurable)

private theorem unit_measurePreserving (w : profiniteIntValueˣ) :
    MeasurePreserving (fun z : profiniteIntValue => (w : profiniteIntValue) * z) haarValue haarValue := by
  let f : profiniteIntValue →+ profiniteIntValue :=
    ⟨⟨fun z => (w : profiniteIntValue) * z, mul_zero _⟩, mul_add _⟩
  apply AddMonoidHom.measurePreserving (f := f)
  · exact continuous_const.mul continuous_id
  · intro z
    exact ⟨(↑w⁻¹ : profiniteIntValue) * z, by change (w : profiniteIntValue) * ((↑w⁻¹ : profiniteIntValue) * z) = z; rw [← mul_assoc]; simp⟩
  · rfl

private theorem unit_coordinate (w : profiniteIntValueˣ) (p : Nat.Primes) :
    IsUnit ((w : profiniteIntValue) p) :=
  (MulEquiv.piUnits w p).isUnit

private theorem padicUnit_valuation (p : Nat.Primes) (v : (OrdinaryV89.PrimeIntegers p)ˣ) :
    (v : OrdinaryV89.PrimeIntegers p).valuation = 0 := by
  have h := PadicInt.valuation_mul (Units.ne_zero v) (Units.ne_zero v⁻¹)
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  omega

private theorem unit_valuation (w : profiniteIntValueˣ) (z : profiniteIntValue)
    (p : Nat.Primes) (hz : z p ≠ 0) :
    valuationValue p ((w : profiniteIntValue) * z) = valuationValue p z := by
  have hw := unit_coordinate w p
  have hv : valuationValue p (w : profiniteIntValue) = 0 := by
    change ((w : profiniteIntValue) p).valuation = 0
    exact padicUnit_valuation p (MulEquiv.piUnits w p)
  have he := valuation_mul (w : profiniteIntValue) z p hw.ne_zero hz
  simp only [hv, zero_add] at he
  exact_mod_cast he

private theorem unit_part_of_unit (w : profiniteIntValueˣ) :
    unitPart (w : profiniteIntValue) = w := by
  apply Units.ext
  funext p
  have hw := unit_coordinate w p
  have he := PadicInt.unitCoeff_spec hw.ne_zero
  have hv : ((w : profiniteIntValue) p).valuation = 0 := padicUnit_valuation p (MulEquiv.piUnits w p)
  rw [hv, pow_zero, mul_one] at he
  exact ((congrArg Units.val (PrimeIncrements.unitPartCoordinate _ _ hw.ne_zero)).trans he.symm)

private theorem unit_increment {B : profiniteIntValue → GStar a b} {n : ℕ → ℕ}
    (hB : ∀ᵐ z ∂haarValue, Tendsto (fun j => compensatedSum e A γ ψ (n j) z) atTop (𝓝 (B z)))
    (w : profiniteIntValueˣ) :
    ∀ᵐ z ∂haarValue, ∀ u : ℝ, 0 < u →
      CompensatedSeriesSpec.translate γ ψ B ((w : profiniteIntValue) * z, u) -
        CompensatedSeriesSpec.translate γ ψ B (z, u) = (ψ w).toAdd := by
  filter_upwards [hB, (unit_measurePreserving w).quasiMeasurePreserving.ae hB,
    ResidueQuotient.coordinatesNonzero] with z h₁ h₂ hz
  have hv : ∀ p, valuationValue p ((w : profiniteIntValue) * z) = valuationValue p z :=
    fun p => unit_valuation w z p (hz p)
  have hBeq : B ((w : profiniteIntValue) * z) = B z := by
    apply tendsto_nhds_unique h₂
    convert h₁ using 1
    funext j
    simp only [compensatedSum, hv]
  have hu : unitPart ((w : profiniteIntValue) * z) = w * unitPart z := by
    rw [show unitPart ((w : profiniteIntValue) * z) =
      unitPart (w : profiniteIntValue) * unitPart z from
        unitPart_mul _ _ (fun p => (unit_coordinate w p).ne_zero) hz, unit_part_of_unit]
  intro u _
  simp only [CompensatedSeriesSpec.translate, hu, hBeq, map_mul, toAdd_mul]
  abel

private theorem factorization_zero_outside {n : ℕ} {p : Nat.Primes}
    (h : p ∉ n.primeFactors.subtype Nat.Prime) : n.factorization p.val = 0 := by
  by_contra hne
  apply h
  exact Finset.mem_subtype.mpr (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)

private theorem log_on_primes (n : ℕ) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors.subtype Nat.Prime,
      (n.factorization p.val : ℝ) * Real.log (p.val : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finset.sum_subtype_of_mem _ (fun p hp => Nat.prime_of_mem_primeFactors hp)).symm

private theorem unit_on_primes (n : ℕ) [NeZero n] :
    unitPart (n : profiniteIntValue) = ∏ p ∈ n.primeFactors.subtype Nat.Prime,
      primeUnitPart p ^ n.factorization p.val := by
  have hn : ∀ (p k : ℕ), p ≠ 0 →
      unitPart ((p ^ k : ℕ) : profiniteIntValue) = unitPart (p : profiniteIntValue) ^ k := by
    intro p k hp
    letI : NeZero p := ⟨hp⟩
    induction k with
    | zero => simpa using unit_part_of_unit (1 : profiniteIntValueˣ)
    | succ k ih =>
      letI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp⟩
      rw [pow_succ]
      calc
        _ = unitPart ((p ^ k : ℕ) : profiniteIntValue) * unitPart (p : profiniteIntValue) :=
          unitPart_nat_mul (p ^ k) p
        _ = _ := by rw [ih, pow_succ]
  have hprod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
      unitPart ((∏ p ∈ s, f p : ℕ) : profiniteIntValue) =
        ∏ p ∈ s, unitPart (f p : profiniteIntValue) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using unit_part_of_unit (1 : profiniteIntValueˣ)
    | insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hrest q (hq : q ∈ s) := hf q (Finset.mem_insert_of_mem hq)
      letI : NeZero (f p) := ⟨hf p (Finset.mem_insert_self _ _)⟩
      letI : NeZero (∏ q ∈ s, f q) := ⟨Finset.prod_ne_zero_iff.mpr hrest⟩
      calc
        _ = unitPart (f p : profiniteIntValue) * unitPart ((∏ q ∈ s, f q : ℕ) : profiniteIntValue) :=
          unitPart_nat_mul (f p) (∏ q ∈ s, f q)
        _ = _ := congrArg (unitPart (f p : profiniteIntValue) * ·) (ih hrest)
  have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self (NeZero.ne n)
  conv_lhs => rw [← hnprod]
  rw [hprod _ _ (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Finset.prod_subtype_of_mem (p := Nat.Prime)
      (fun q => unitPart ((q ^ n.factorization q : ℕ) : profiniteIntValue))
      (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  apply Finset.prod_congr rfl
  intro p hp
  rw [hn p.val _ p.property.ne_zero]
  congr 1

private theorem sum_on_dilation_primes (c d n : ℕ) [NeZero c] [NeZero d]
    (hn : n = c ∨ n = d) (f : Nat.Primes → ℕ → GStar a b) (hf : ∀ p, f p 0 = 0) :
    (∑ p ∈ (c * d).primeFactors.subtype Nat.Prime, f p (n.factorization p.val)) =
      ∑ p ∈ n.primeFactors.subtype Nat.Prime, f p (n.factorization p.val) := by
  symm
  apply Finset.sum_subset
  · intro p hp
    rw [Finset.mem_subtype, Nat.primeFactors_mul (NeZero.ne c) (NeZero.ne d)]
    rcases hn with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_subtype.mp hp)
    · exact Finset.mem_union_right _ (Finset.mem_subtype.mp hp)
  · intro p _ hp
    rw [factorization_zero_outside hp, hf]

private theorem finite_change (c d : ℕ) [NeZero c] [NeZero d] (z : ResidueQuotientSpec.Divisible d)
    (hz : ∀ p, z.val p ≠ 0) (u : ℝ) (hu : 0 < u) :
    ∀ᶠ y : ℕ in atTop,
      CompensatedSeriesSpec.translate γ ψ (compensatedSum e A γ ψ y)
        (dilation c d (z.val, u)) -
      CompensatedSeriesSpec.translate γ ψ (compensatedSum e A γ ψ y) (z.val, u) =
        additiveIncrement e A c d z.val := by
  classical
  let P := (c * d).primeFactors.subtype Nat.Prime
  let z' := ResidueQuotientSpec.rescale c d z
  have hsubset : ∀ᶠ y : ℕ in atTop, P ⊆ (Finset.range (y + 1)).subtype Nat.Prime := by
    rw [eventually_atTop]
    refine ⟨P.sup Subtype.val, fun y hy p hp => ?_⟩
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.le_sup (f := Subtype.val) hp).trans hy)))
  have hv (p : Nat.Primes) : valuationValue p z' + d.factorization p.val =
      valuationValue p z.val + c.factorization p.val := by
    have he := ResidueQuotient.rescaleValuation c d z p (hz p)
    dsimp [z']
    omega
  have huv : unitPart z' = unitPart (c : profiniteIntValue) /
      unitPart (d : profiniteIntValue) * unitPart z.val := by
    exact (ResidueQuotient.rescaleUnitPart c d z hz).trans
      (congrArg (· * ResidueQuotientSpec.unitPart z.val) (ResidueQuotient.rationalUnitPartDiv c d))
  have hlog : Real.log (ratio c d * u) = Real.log (c : ℝ) - Real.log (d : ℝ) + Real.log u := by
    have hpos : 0 < ratio c d := ratio_pos c d
    have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [Real.log_mul hpos.ne' hu.ne', ratio, Real.log_div hc hd]
  let L (p : Nat.Primes) (k : ℕ) : GStar a b := γ ((k : ℝ) * Real.log (p.val : ℝ))
  let U (p : Nat.Primes) (k : ℕ) : GStar a b := k • (ψ (primeUnitPart p)).toAdd
  have hL (n : ℕ) (hn : n = c ∨ n = d) :
      γ (Real.log (n : ℝ)) = ∑ p ∈ P, L p (n.factorization p.val) := by
    rw [sum_on_dilation_primes _ _ _ hn L (by intro; simp [L]), log_on_primes, map_sum]
  have hU (n : ℕ) [NeZero n] (hn : n = c ∨ n = d) :
      (ψ (unitPart (n : profiniteIntValue))).toAdd = ∑ p ∈ P, U p (n.factorization p.val) := by
    rw [sum_on_dilation_primes _ _ _ hn U (by intro; simp [U]), unit_on_primes,
      map_prod, toAdd_prod]
    simp only [map_pow, toAdd_pow, U]
  have hpt (p : Nat.Primes) :
      primeIncrement e A γ ψ p (valuationValue p z') -
        primeIncrement e A γ ψ p (valuationValue p z.val) =
      unitClass e (A.val p (valuationValue p z')) -
        unitClass e (A.val p (valuationValue p z.val)) -
        (L p (c.factorization p.val) - L p (d.factorization p.val)) -
        (U p (c.factorization p.val) - U p (d.factorization p.val)) := by
    have hLadd (x y : ℕ) : L p (x + y) = L p x + L p y := by
      simp [L, Nat.cast_add, add_mul]
    have hUadd (x y : ℕ) : U p (x + y) = U p x + U p y := add_nsmul _ _ _
    have heL := congrArg (L p) (hv p)
    have heU := congrArg (U p) (hv p)
    simp only [hLadd] at heL
    simp only [hUadd] at heU
    change _ - _ = _
    unfold primeIncrement
    change (_ - L p _ - U p _) - (_ - L p _ - U p _) = _
    have eL : L p (valuationValue p z') =
        L p (valuationValue p z.val) + (L p (c.factorization p.val) - L p (d.factorization p.val)) := by
      rw [← add_sub_assoc, eq_sub_iff_add_eq]
      exact heL
    have eU : U p (valuationValue p z') =
        U p (valuationValue p z.val) + (U p (c.factorization p.val) - U p (d.factorization p.val)) := by
      rw [← add_sub_assoc, eq_sub_iff_add_eq]
      exact heU
    rw [eL, eU]
    abel
  filter_upwards [hsubset] with y hy
  have hsum : compensatedSum e A γ ψ y z' - compensatedSum e A γ ψ y z.val =
      ∑ p ∈ P, (primeIncrement e A γ ψ p (valuationValue p z') -
        primeIncrement e A γ ψ p (valuationValue p z.val)) := by
    simp only [compensatedSum, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
    symm
    apply Finset.sum_subset hy
    intro p _ hp
    have hp' : p ∉ P := hp
    have hz' : valuationValue p z' = valuationValue p z.val := by
      have hc := factorization_zero_outside (n := c) (p := p) (by
        intro hh
        apply hp'
        rw [Finset.mem_subtype, Nat.primeFactors_mul (NeZero.ne c) (NeZero.ne d)]
        exact Finset.mem_union_left _ (Finset.mem_subtype.mp hh))
      have hd := factorization_zero_outside (n := d) (p := p) (by
        intro hh
        apply hp'
        rw [Finset.mem_subtype, Nat.primeFactors_mul (NeZero.ne c) (NeZero.ne d)]
        exact Finset.mem_union_right _ (Finset.mem_subtype.mp hh))
      simpa [hc, hd] using hv p
    rw [hz', sub_self]
  have hr (u : ℝ) : (dilation c d (z.val, u)).1 = z' := by simp [dilation, z.property, z']
  change γ (Real.log (ratio c d * u)) + (ψ (unitPart (dilation c d (z.val, u)).1)).toAdd +
    compensatedSum e A γ ψ y (dilation c d (z.val, u)).1 -
      (γ (Real.log u) + (ψ (unitPart z.val)).toAdd + compensatedSum e A γ ψ y z.val) = _
  rw [hr, hlog, huv]
  simp only [map_add, map_sub, map_mul, map_div, toAdd_mul, toAdd_div]
  rw [show additiveIncrement e A c d z.val = ∑ p ∈ P,
      (unitClass e (A.val p (valuationValue p z')) -
        unitClass e (A.val p (valuationValue p z.val))) by unfold additiveIncrement; rw [hr 0]]
  rw [show ∀ x y z v w t : GStar a b, x + y + z - (v + w + t) =
    (x - v) + (y - w) + (z - t) by intros; abel, hsum]
  simp only [hpt, Finset.sum_sub_distrib, hL c (Or.inl rfl), hL d (Or.inr rfl),
    hU c (Or.inl rfl), hU d (Or.inr rfl)]
  abel

theorem construction : CompensatedSeriesSpec.constructionStatement := by
  intro D _ _ K a b e A γ ψ hγ hψ B hB hlim
  obtain ⟨n, hn, hna⟩ := hlim.exists_seq_tendsto_ae
  have hfull (c d : ℕ) [NeZero c] [NeZero d] :
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
        CompensatedSeriesSpec.translate γ ψ B (dilation c d x) -
          CompensatedSeriesSpec.translate γ ψ B x = additiveIncrement e A c d x.1 := by
    let μ := ambientMeasure.restrict (positiveDomain d)
    let ν := ambientMeasure.restrict (positiveDomain c)
    have hlift (k : ℕ) [NeZero k] {P : profiniteIntValue → Prop} (h : ∀ᵐ z ∂haarValue, P z) :
        ∀ᵐ x ∂ambientMeasure.restrict (positiveDomain k), P x.1 :=
      ae_mono Measure.restrict_le_self
        ((Measure.quasiMeasurePreserving_fst (μ := haarValue) (ν := volume)).ae h)
    have hset : MeasurableSet (positiveDomain d) := (measurableClass d).prod measurableSet_Ioi
    have hpres : MeasurePreserving (dilation c d) μ ν := (PartialDilations.positiveDilation c d).2.2
    filter_upwards [hlift d hna, hpres.quasiMeasurePreserving.ae (hlift c hna),
      hlift d ResidueQuotient.coordinatesNonzero, ae_restrict_mem hset] with x h₁ h₂ hx hdom
    have hfin :
        ∀ᶠ j in atTop, CompensatedSeriesSpec.translate γ ψ (compensatedSum e A γ ψ (n j))
            (dilation c d x) -
          CompensatedSeriesSpec.translate γ ψ (compensatedSum e A γ ψ (n j)) x =
            additiveIncrement e A c d x.1 := by
      obtain ⟨z, u⟩ := x
      exact hn.tendsto_atTop.eventually (finite_change e A γ ψ c d ⟨z, hdom.1⟩ hx u hdom.2)
    have H' : Tendsto
        (fun j => CompensatedSeriesSpec.translate γ ψ (compensatedSum e A γ ψ (n j))
            (dilation c d x) -
          CompensatedSeriesSpec.translate γ ψ (compensatedSum e A γ ψ (n j)) x)
        atTop (𝓝 (CompensatedSeriesSpec.translate γ ψ B (dilation c d x) -
          CompensatedSeriesSpec.translate γ ψ B x)) :=
      (tendsto_const_nhds.add h₂).sub (tendsto_const_nhds.add h₁)
    exact tendsto_nhds_unique H' ((tendsto_congr' hfin).mpr tendsto_const_nhds)
  refine ⟨?_, fun c d _ _ _ => hfull c d, ?_, ?_, unit_increment e A γ ψ hna⟩
  · exact ((hγ.measurable.comp (Real.measurable_log.comp measurable_snd)).add
      ((measurable_unit_map ψ hψ).comp measurable_fst)).add (hB.comp measurable_fst)
  · intro C c d _ _ _
    have hs : domain c d C ⊆ positiveDomain d := fun _ hx => ⟨hx.1, hx.2.1⟩
    exact ae_mono (Measure.restrict_mono_set _ hs) (hfull c d)
  · intro t ht x hx
    simp only [CompensatedSeriesSpec.translate, Real.log_mul ht.ne' hx.ne', map_add]
    abel

private abbrev Lift (a b : ℕ) := EuclideanSpace ℝ (Fin a ⊕ Fin b)

private def liftVector (x : (Fin a → ℝ) × (Fin b → ℝ)) : Lift a b :=
  WithLp.toLp 2 (Sum.elim x.1 x.2)

private def reduceVector : Lift a b →+ GStar a b where
  toFun v := reduce (fun i => v (Sum.inl i), fun j => v (Sum.inr j))
  map_zero' := by ext i <;> simp [reduce]
  map_add' x y := by ext i <;> simp [reduce]

private theorem continuous_reduceVector : Continuous (reduceVector (a := a) (b := b)) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun j => ?_)
  · exact PiLp.continuous_apply 2 (fun _ : Fin a ⊕ Fin b => ℝ) (Sum.inl i)
  · exact continuous_quotient_mk'.comp
      (PiLp.continuous_apply 2 (fun _ : Fin a ⊕ Fin b => ℝ) (Sum.inr j))

private def smallLift (p : Nat.Primes) : Lift a b :=
  if size (primeIncrement e A γ ψ p 1) ≤ 1 then
    liftVector (principalLift (primeIncrement e A γ ψ p 1))
  else 0

private theorem smallLift_bound (p : Nat.Primes) :
    ‖smallLift e A γ ψ p‖ ^ 2 ≤ min 1 (size (primeIncrement e A γ ψ p 1) ^ 2) := by
  unfold smallLift
  split
  · rename_i h
    have hsize : size (primeIncrement e A γ ψ p 1) ^ 2 ≤ 1 :=
      calc
        _ ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mpr h
        _ = _ := one_pow _
    rw [min_eq_right hsize, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    unfold size
    rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    rfl
  · simp [sq_nonneg]

open ProbabilityTheory
open scoped InnerProductSpace

private def hitSet (p : Nat.Primes) : Set profiniteIntValue := {z | 1 ≤ valuationValue p z}

private theorem hitSet_measurable (p : Nat.Primes) : MeasurableSet (hitSet p) :=
  (ComplexShiftLimits.measurableValuation p) (measurableSet_Ici : MeasurableSet (Ici (1 : ℕ)))

private def hit (p : Nat.Primes) : profiniteIntValue → ℝ := (hitSet p).indicator fun _ => 1

private def q (p : Nat.Primes) : ℝ := (p.val : ℝ)⁻¹

private theorem valuation_tail (p : Nat.Primes) (n : ℕ) :
    haarValue {z | n ≤ valuationValue p z} = ((p.val : ℝ≥0∞) ^ n)⁻¹ := by
  simpa [translateValue, diagonalValue] using (ResidueLimits.valuationTails p 0 n).2

private theorem hit_integral (p : Nat.Primes) : ∫ z, hit p z ∂haarValue = q p := by
  rw [hit, integral_indicator (hitSet_measurable p), setIntegral_const]
  have hx : haarValue (hitSet p) = (p.val : ℝ≥0∞)⁻¹ := by simpa [hitSet] using valuation_tail p 1
  simp [measureReal_def, hx, q]

private def centered (p : Nat.Primes) (z : profiniteIntValue) : ℝ := hit p z - q p

private theorem hit_MemLp (p : Nat.Primes) : MemLp (hit p) 2 haarValue :=
  (memLp_const (1 : ℝ)).indicator (hitSet_measurable p).nullMeasurableSet

private theorem centered_MemLp (p : Nat.Primes) : MemLp (centered p) 2 haarValue :=
  (hit_MemLp p).sub (memLp_const _)

private theorem centered_integral (p : Nat.Primes) :
    ∫ z, centered p z ∂haarValue = 0 := by
  unfold centered
  rw [integral_sub ((hit_MemLp p).integrable (by norm_num)) (integrable_const _),
    hit_integral]
  simp

private theorem centered_sq_integral (p : Nat.Primes) :
    ∫ z, centered p z ^ 2 ∂haarValue = q p * (1 - q p) := by
  have he (z : profiniteIntValue) :
      centered p z ^ 2 = (1 - 2 * q p) * hit p z + q p ^ 2 := by
    by_cases h : z ∈ hitSet p
    · simp [centered, hit, h]
      ring
    · simp [centered, hit, h]
  simp_rw [he]
  rw [integral_add (((hit_MemLp p).integrable (by norm_num)).const_mul _) (integrable_const _),
    integral_const_mul, hit_integral]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

private theorem centered_indep : iIndepFun centered haarValue := by
  have hind := ComplexShiftLimits.ResidueBasics.valuationsIndependent 0
  have hv : iIndepFun valuationValue haarValue := by
    simpa [ComplexShiftLimits.ResidueSpec.translate, ComplexShiftLimits.ResidueSpec.diagonal,
      valuationValue] using hind
  convert hv.comp (fun p k => (if 1 ≤ k then (1 : ℝ) else 0) - q p)
    (fun _ => measurable_of_countable _) using 1
  funext p z
  by_cases h : 1 ≤ valuationValue p z <;> simp [centered, hit, hitSet, h]

private def centeredVector (p : Nat.Primes) (z : profiniteIntValue) : Lift a b :=
  centered p z • smallLift e A γ ψ p

private theorem centeredVector_MemLp (p : Nat.Primes) :
    MemLp (centeredVector e A γ ψ p) 2 haarValue :=
  MemLp.smul (q := ∞) (centered_MemLp p) (memLp_const (smallLift e A γ ψ p))

private def centeredLp (p : Nat.Primes) : profiniteIntValue →₂[haarValue] Lift a b :=
  (centeredVector_MemLp e A γ ψ p).toLp _

private theorem centeredLp_inner (p r : Nat.Primes) :
    ⟪centeredLp e A γ ψ p, centeredLp e A γ ψ r⟫_ℝ =
      (∫ z, centered p z * centered r z ∂haarValue) *
        ⟪smallLift e A γ ψ p, smallLift e A γ ψ r⟫_ℝ := by
  rw [L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(centeredVector_MemLp e A γ ψ p).coeFn_toLp,
    (centeredVector_MemLp e A γ ψ r).coeFn_toLp] with z hp hr
  change ⟪centeredLp e A γ ψ p z, centeredLp e A γ ψ r z⟫_ℝ = _
  rw [show centeredLp e A γ ψ p z = centeredVector e A γ ψ p z from hp,
    show centeredLp e A γ ψ r z = centeredVector e A γ ψ r z from hr]
  simp [centeredVector, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

private theorem summable_centeredLp (h : Summable (energyTerm e A γ ψ)) :
    Summable (centeredLp e A γ ψ) := by
  let X := centeredLp e A γ ψ
  let V (p : Nat.Primes) := ℝ ∙ X p
  have horth : OrthogonalFamily ℝ (fun p => V p) (fun p => (V p).subtypeₗᵢ) := by
    intro p r hpr v w
    have hp := Submodule.mem_span_singleton.mp v.property
    have hr := Submodule.mem_span_singleton.mp w.property
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hr
    change ⟪v.val, w.val⟫_ℝ = 0
    rw [← hs, ← ht, real_inner_smul_left, real_inner_smul_right]
    change s * (t * ⟪centeredLp e A γ ψ p, centeredLp e A γ ψ r⟫_ℝ) = 0
    have hmean : (∫ z, centered p z * centered r z ∂haarValue) = 0 := by
      calc
        _ = (∫ z, centered p z ∂haarValue) * ∫ z, centered r z ∂haarValue :=
          (centered_indep.indepFun hpr).integral_mul_eq_mul_integral
            (centered_MemLp p).aestronglyMeasurable (centered_MemLp r).aestronglyMeasurable
        _ = 0 := by simp [centered_integral]
    rw [centeredLp_inner, hmean]
    simp
  let F (p : Nat.Primes) : V p := ⟨X p, Submodule.mem_span_singleton_self _⟩
  change Summable (fun p => (V p).subtypeₗᵢ (F p))
  apply (horth.summable_iff_norm_sq_summable F).mpr
  refine h.of_nonneg_of_le (fun _ => sq_nonneg _) fun p => ?_
  change ‖centeredLp e A γ ψ p‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, centeredLp_inner, real_inner_self_eq_norm_sq]
  simp_rw [← sq]
  rw [centered_sq_integral]
  have hp : 0 ≤ q p := inv_nonneg.mpr (Nat.cast_nonneg _)
  unfold energyTerm
  rw [div_eq_mul_inv, mul_comm (min _ _) (p.val : ℝ)⁻¹]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp (sub_le_self _ hp))
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (smallLift_bound e A γ ψ p) hp)

private def cutoff (y : ℕ) : Finset Nat.Primes := (Finset.range (y + 1)).subtype Nat.Prime

private theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro s
  refine eventually_atTop.2 ⟨s.sup Subtype.val, fun y hy p hp => ?_⟩
  exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Finset.le_sup (f := Subtype.val) hp).trans hy)))

private def centeredSum (y : ℕ) (z : profiniteIntValue) : Lift a b :=
  ∑ p ∈ cutoff y, centeredVector e A γ ψ p z

private theorem centeredSum_converges (h : Summable (energyTerm e A γ ψ)) :
    ∃ B : profiniteIntValue → Lift a b, Measurable B ∧
      TendstoInMeasure haarValue (centeredSum e A γ ψ) atTop B := by
  have hs := summable_centeredLp e A γ ψ h
  have ht := hs.hasSum.comp cutoff_tendsto
  have H := tendstoInMeasure_of_tendsto_Lp ht
  have hsum (y : ℕ) :
      ((∑ p ∈ cutoff y, centeredLp e A γ ψ p : profiniteIntValue →₂[haarValue] Lift a b) :
        profiniteIntValue → Lift a b) =ᵐ[haarValue] centeredSum e A γ ψ y := by
    apply (Lp.coeFn_finsetSum _ _).trans
    change _ =ᵐ[haarValue] (fun z => ∑ p ∈ cutoff y, centeredVector e A γ ψ p z)
    simp_rw [← Finset.sum_apply]
    exact eventuallyEq_sum fun p _ => (centeredVector_MemLp e A γ ψ p).coeFn_toLp
  let X := ∑' p, centeredLp e A γ ψ p
  have hX := (Lp.aestronglyMeasurable X).aemeasurable
  exact ⟨hX.mk _, hX.measurable_mk, TendstoInMeasure.congr hsum hX.ae_eq_mk H⟩

private def correction (p : Nat.Primes) (z : profiniteIntValue) : GStar a b :=
  primeIncrement e A γ ψ p (valuationValue p z) -
    reduceVector (hit p z • smallLift e A γ ψ p)

private theorem correction_measurable (p : Nat.Primes) :
    Measurable (correction e A γ ψ p) := by
  refine ((measurable_of_countable (primeIncrement e A γ ψ p)).comp
    (ComplexShiftLimits.measurableValuation p)).sub (continuous_reduceVector.measurable.comp ?_)
  exact (((measurable_const : Measurable (fun _ : profiniteIntValue => (1 : ℝ))).indicator
    (hitSet_measurable p)).smul measurable_const)

private theorem reduce_smallLift (p : Nat.Primes) :
    reduceVector (smallLift e A γ ψ p) =
      if size (primeIncrement e A γ ψ p 1) ≤ 1 then primeIncrement e A γ ψ p 1 else 0 := by
  unfold smallLift
  split
  · simpa [reduceVector, liftVector] using (OrbitCoordinates.principalLiftLaws a b).2.1
      (primeIncrement e A γ ψ p 1)
  · exact map_zero _

private theorem correction_zero (p : Nat.Primes) (z : profiniteIntValue)
    (h₂ : ¬ 2 ≤ valuationValue p z)
    (hbig : ¬ (1 < size (primeIncrement e A γ ψ p 1) ∧ 1 ≤ valuationValue p z)) :
    correction e A γ ψ p z = 0 := by
  have hv : valuationValue p z = 0 ∨ valuationValue p z = 1 := by omega
  rcases hv with h | h
  · simp [correction, hit, hitSet, h, PrimeIncrements.primeIncrement_zero e A γ ψ p]
  · have hsmall : size (primeIncrement e A γ ψ p 1) ≤ 1 := le_of_not_gt fun hgt =>
      hbig ⟨hgt, h.ge⟩
    simp [correction, hit, hitSet, h, reduce_smallLift, hsmall]

private theorem correction_finite (h : Summable (energyTerm e A γ ψ)) :
    ∀ᵐ z ∂haarValue, {p | correction e A γ ψ p z ≠ 0}.Finite := by
  let S (p : Nat.Primes) : Set profiniteIntValue := {z | 2 ≤ valuationValue p z}
  let T (p : Nat.Primes) : Set profiniteIntValue :=
    {z | 1 < size (primeIncrement e A γ ψ p 1) ∧ 1 ≤ valuationValue p z}
  have hS : ∑' p, haarValue (S p) ≠ ∞ := by
    have hs := ((Real.summable_nat_pow_inv (p := 2)).2 (by decide)).comp_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : Nat.Primes → ℕ))
    apply ne_of_lt
    convert hs.tsum_ofReal_lt_top using 1
    congr 1
    funext p
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    change haarValue {z | 2 ≤ valuationValue p z} = ENNReal.ofReal ((p.val : ℝ) ^ 2)⁻¹
    rw [valuation_tail, ENNReal.ofReal_inv_of_pos (pow_pos hp 2), ENNReal.ofReal_pow hp.le,
      ENNReal.ofReal_natCast]
  have hT : ∑' p, haarValue (T p) ≠ ∞ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum fun p => ?_).trans_lt h.tsum_ofReal_lt_top)
    by_cases hp : 1 < size (primeIncrement e A γ ψ p 1)
    · have hlarge : 1 ≤ size (primeIncrement e A γ ψ p 1) ^ 2 := by nlinarith
      have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
      simp only [T, hp, true_and, energyTerm, min_eq_left hlarge, one_div]
      rw [valuation_tail, pow_one, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
    · simp [T, hp]
  filter_upwards [ae_finite_setOfPred_mem hS, ae_finite_setOfPred_mem hT] with z hz ht
  exact (hz.union ht).subset fun p hp => by
    by_contra hn
    exact hp (correction_zero e A γ ψ p z
      (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)))

private def correctionSum (y : ℕ) (z : profiniteIntValue) : GStar a b :=
  ∑ p ∈ cutoff y, correction e A γ ψ p z

private theorem correctionSum_converges (h : Summable (energyTerm e A γ ψ)) :
    ∃ B : profiniteIntValue → GStar a b, Measurable B ∧
      ∀ᵐ z ∂haarValue, Tendsto (fun y => correctionSum e A γ ψ y z) atTop (𝓝 (B z)) := by
  classical
  refine measurable_limit_of_tendsto_metrizable_ae
    (fun y => (Finset.measurable_sum _ (fun p _ => correction_measurable e A γ ψ p)).aemeasurable) ?_
  filter_upwards [correction_finite e A γ ψ h] with z hz
  refine ⟨∑ p ∈ hz.toFinset, correction e A γ ψ p z, ?_⟩
  have H := (tendsto_atTop.1 cutoff_tendsto) hz.toFinset
  apply (tendsto_congr' ?_).mpr tendsto_const_nhds
  filter_upwards [H] with y hy
  symm
  apply Finset.sum_subset hy
  intro p _ hp
  by_contra hh
  exact hp ((Set.Finite.mem_toFinset _).mpr hh)

private theorem compensatedSum_split (y : ℕ) (z : profiniteIntValue) :
    compensatedSum e A γ ψ y z =
      reduceVector (centeredSum e A γ ψ y z) + correctionSum e A γ ψ y z := by
  unfold compensatedSum centeredSum correctionSum
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have he : reduceVector (q p • smallLift e A γ ψ p) = compensator e A γ ψ p := by
    by_cases hp : size (primeIncrement e A γ ψ p 1) ≤ 1 <;>
      simp [hp, smallLift, compensator, q, one_div, reduceVector, reduce, liftVector, Pi.smul_def, Pi.zero_def]
  rw [centeredVector, centered, sub_smul, map_sub, he, correction]
  abel

theorem convergence : CompensatedSeriesSpec.convergenceStatement := by
  intro D _ _ K a b e A γ ψ h
  have hs := (PrimeIncrements.energy_lt_top_iff e A γ ψ).mp h
  obtain ⟨B₁, h₁, ht₁⟩ := centeredSum_converges e A γ ψ hs
  obtain ⟨B₂, h₂, ht₂⟩ := correctionSum_converges e A γ ψ hs
  refine ⟨fun z => reduceVector (B₁ z) + B₂ z, (continuous_reduceVector.measurable.comp h₁).add h₂, ?_⟩
  apply (exists_seq_tendstoInMeasure_atTop_iff ?_).mpr
  · intro n hn
    obtain ⟨m, hm, hma⟩ := (ht₁.comp hn.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨m, hm, ?_⟩
    filter_upwards [hma, ht₂] with z hz hz'
    simp only [compensatedSum_split]
    exact (continuous_reduceVector.continuousAt.tendsto.comp hz).add
      (hz'.comp (hn.tendsto_atTop.comp hm.tendsto_atTop))
  · intro y
    unfold compensatedSum
    exact (Finset.measurable_sum _ fun p _ =>
      ((measurable_of_countable (primeIncrement e A γ ψ p)).comp
        (ComplexShiftLimits.measurableValuation p)).sub measurable_const).aestronglyMeasurable

end
end ArithmeticShiftLaws.CompensatedSeries
