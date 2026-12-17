import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineLocal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SingularProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineSplit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.AffineLocal

open AffineLocalSpec
open private affine_continuous from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SingularProduct
open private varianceSummable termMean termMemLp termVariance from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
open private radial_haar_bound from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineExtraction

noncomputable section

abbrev largePrimeCentre := AffineLocalSpec.largePrimeCentre
abbrev centredLargePrimeMean := AffineLocalSpec.centredLargePrimeMean

theorem primeMeanLimit : primeMeanLimitStatement := by
  intro H h hH hlim p
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  let r : ℝ := (p.val : ℝ)⁻¹
  have hr₀ : 0 ≤ r := by positivity
  have hr : r < 1 := inv_lt_one_of_one_lt₀ hp
  have hcast : ((p.val : ℂ)⁻¹) = (r : ℂ) := by simp [r]
  unfold AffineFactorsSpec.affinePrimeMean
  apply tendsto_const_nhds.mul
  apply tendsto_tsum_of_dominated_convergence (bound := fun v : ℕ => r ^ v)
    (summable_geometric_of_lt_one hr₀ hr)
  · intro v
    exact (hlim _).div_const _
  · apply Eventually.of_forall
    intro i v
    rw [div_eq_mul_inv, ← inv_pow, hcast, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr₀]
    exact mul_le_of_le_one_left (by positivity) (hH _ _)

theorem singularProductLimit : singularProductLimitStatement := by
  intro k H h h1 hH ht Y hY
  have hh1 (j : Fin k) : h j 1 = 1 :=
    tendsto_nhds_unique ((ht j 1).congr fun i => h1 i j) tendsto_const_nhds
  have hh (j : Fin k) (n : Positive) : ‖h j n‖ ≤ 1 :=
    le_of_tendsto (ht j n).norm (Eventually.of_forall fun i => hH i j n)
  have hfactor (p : Nat.Primes) (hp : Y < p.val) :
      Tendsto (fun i => affineSingularFactor (H i) p) atTop (𝓝 (affineSingularFactor h p)) := by
    have he (j : Fin k) :=
      primeMeanLimit (fun i => H i j) (h j) (fun i => hH i j) (ht j) p
    change Tendsto
      (fun i => (1 + ∑ j, (affinePrimeMean (H i j) p - 1)) /
        ∏ j, affinePrimeMean (H i j) p) atTop (𝓝
      ((1 + ∑ j, (affinePrimeMean (h j) p - 1)) / ∏ j, affinePrimeMean (h j) p))
    exact (tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
      (he j).sub tendsto_const_nhds)).div (tendsto_finsetProd _ fun j _ => he j)
      (Finset.prod_ne_zero_iff.mpr fun j _ =>
        (SingularProduct.affinePrimeMeanEstimate (h j) p (hh1 j) (hh j)).2 (by omega))
  obtain ⟨B, -, hB⟩ := SingularProduct.affineSingularProductEstimate k
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail : ∀ᶠ M : ℕ in atTop,
      B * (∑' p : {p : Nat.Primes // M < p.val}, ((p.val.val : ℝ)^2)⁻¹) < ε / 3 := by
    have hl := tendsto_const_nhds (x := B) |>.mul SingularProduct.tendsto_prime_inverse_square_tail
    rw [mul_zero] at hl
    exact hl.eventually_lt_const (by positivity)
  obtain ⟨M, hM, htailM⟩ := ((eventually_ge_atTop Y).and htail).exists
  let s := (primesThrough M).filter (fun p => Y < p.val)
  have ht' : Tendsto (fun i => ∏ p ∈ s, affineSingularFactor (H i) p) atTop
      (𝓝 (∏ p ∈ s, affineSingularFactor h p)) :=
    tendsto_finsetProd _ fun p hp => hfactor p (Finset.mem_filter.mp hp).2
  filter_upwards [(Metric.tendsto_nhds.mp ht') (ε / 3) (by positivity)] with i hi
  have hA := (hB (H i) (h1 i) (hH i) Y hY).2.2 M hM
  have hZ := (hB h hh1 hh Y hY).2.2 M hM
  rw [dist_eq_norm] at hi ⊢
  change ‖affineSingularProduct (H i) Y - ∏ p ∈ s, affineSingularFactor (H i) p‖ ≤ _ at hA
  change ‖affineSingularProduct h Y - ∏ p ∈ s, affineSingularFactor h p‖ ≤ _ at hZ
  calc
    _ ≤ ‖affineSingularProduct (H i) Y - ∏ p ∈ s, affineSingularFactor (H i) p‖ +
        ‖(∏ p ∈ s, affineSingularFactor (H i) p) -
          ∏ p ∈ s, affineSingularFactor h p‖ +
        ‖affineSingularProduct h Y - ∏ p ∈ s, affineSingularFactor h p‖ := by
          have ha := dist_triangle (affineSingularProduct (H i) Y)
            (∏ p ∈ s, affineSingularFactor (H i) p) (affineSingularProduct h Y)
          have hb := dist_triangle (∏ p ∈ s, affineSingularFactor (H i) p)
            (∏ p ∈ s, affineSingularFactor h p) (affineSingularProduct h Y)
          rw [dist_comm (∏ p ∈ s, affineSingularFactor h p)] at hb
          simp only [dist_eq_norm] at ha hb
          linarith
    _ < ε := by linarith

private theorem measurable_smallFactor {k : ℕ} {q₀ : Positive} (forms : AffineForms k)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h : Fin k → Positive → ℂ) (Y : ℕ) :
    Measurable (smallFactor (q₀ := q₀) forms ψ χ h Y) := by
  have hp (j : Fin k) := (affine_continuous forms j).measurable
  have hfactor (j : Fin k) : Measurable (fun z =>
      (localCharacter (χ j) (profiniteAffineArgument forms j z) : ℂ) *
        profiniteSmallPrimePart Y (h j) (profiniteAffineArgument forms j z)) := by
    apply (Circle.measurable_coe.comp ((measurableLocalCharacter _).comp (hp j))).mul
    exact Finset.measurable_prod _ fun p _ =>
      (measurable_of_countable fun v => h j (affinePrimePower p v)).comp
        ((measurableValuation p).comp (hp j))
  letI : NeZero q₀.val := ⟨q₀.ne_zero⟩
  have hw : Measurable (fun z => ψ ((residue q₀.val z).val : ℤ)) :=
    (measurable_of_countable (fun r : ZMod q₀.val => ψ (r.val : ℤ))).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue q₀.val).measurable
  exact hw.mul (Finset.measurable_prod Finset.univ fun j _ => hfactor j)

theorem smallPrimeLimit : smallPrimeLimitStatement := by
  intro k q₀ forms row ψ χ t h Y hψ hh
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  let F (i : ℕ) := smallFactor (q₀ := q₀) forms (row i).weight χ
    (affineUntwisted (row i) χ (t i)) Y
  change Tendsto (fun i => ∫ z, F i z ∂residueHaar) atTop (𝓝 _)
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun i => (measurable_smallFactor forms _ _ _ _).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    exact ae_of_all _ (SingularProduct.affineSmallPrimeFactors forms (row i) χ (t i) Y).2.2.1
  · apply ae_of_all
    intro z
    change Tendsto (fun i => F i z) atTop (𝓝 (smallFactor (q₀ := q₀) forms ψ χ h Y z))
    unfold F smallFactor AffineFactorsSpec.profiniteSmallPrimePart
    exact (hψ _).mul (tendsto_finsetProd _ fun j _ =>
      tendsto_const_nhds.mul (tendsto_finsetProd _ fun p _ => hh j _))

theorem conditioningOnMultiples : conditioningOnMultiplesStatement := by
  intro D
  let _ : NeZero D.val := ⟨D.ne_zero⟩
  exact OrdinaryV89.ApDivision.pushforward D.val

private def identityForms : AffineForms 1 where
  positiveArity := Nat.one_pos
  slope := fun _ => 1
  intercept := fun _ => 0
  distinctRatios := fun _ _ _ => Subsingleton.elim _ _

private theorem integral_prime (H : Positive → ℂ) (p : Nat.Primes)
    (hH : ∀ n, ‖H n‖ ≤ 1) :
    (∫ z, H (affinePrimePower p (valuation p z)) ∂residueHaar) = affinePrimeMean H p := by
  have hL (z : ProfiniteInt) : profiniteAffineArgument identityForms 0 z = z := by
    simp [profiniteAffineArgument, AffineFactorsSpec.profiniteAffineArgument, identityForms,
      ResidueSpec.diagonal]
  simpa only [hL] using SingularProduct.integral_affine_prime identityForms 0 p
    (show ¬ p.val ∣ 1 from fun h => p.property.ne_one (Nat.dvd_one.mp h)) H hH

private theorem exp_linear_error (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ 3 * x ^ 2 := by
  have he : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : |x| ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le (by rwa [he])).trans (by rw [he, sq_abs]; nlinarith [sq_nonneg x])
  · have h := norm_sub_le (Complex.exp ((x : ℂ) * Complex.I) - 1) ((x : ℂ) * Complex.I)
    have h₂ := norm_sub_le (Complex.exp ((x : ℂ) * Complex.I)) 1
    rw [he] at h
    rw [Complex.norm_exp_ofReal_mul_I, norm_one] at h₂
    have hp : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ |x| + 1 by positivity),
      mul_nonneg (sub_nonneg.mpr hp) (abs_nonneg x), sq_abs x]

open private exp_mul_nat from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal

private theorem primePhasePower (w : Phase) (p : Nat.Primes) (v : ℕ) :
    Circle.exp (principalAngle w p * (v : ℝ)) =
      w (affinePrimePower p v).val := by
  rw [exp_mul_nat, (principalAngleSpec w p).2]
  change w p.val ^ v = w (p.val ^ v)
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, pow_succ, ShiftLimits.Phase.map_mul w (pow_pos p.property.pos _) p.property.pos, ih]

private theorem centredPrimeMean_bound (h u : Positive → ℂ) (w : Phase)
    (hb : ∀ n, ‖h n‖ ≤ 1) (hu₁ : u 1 = 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hsplit : ∀ n : Positive, h n = (w n.val : ℂ) * u n)
    (p : Nat.Primes)
    (hr : u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ)) :
    ‖centredPrimeMean h w p - 1‖ ≤
      3 * LocalSeriesSpec.varianceWeight (principalAngle w) p +
        AffineExtractionSpec.affineRadialCost u p := by
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  let a := principalAngle w
  let V (z : ProfiniteInt) := affinePrimePower p (valuation p z)
  let X (z : ProfiniteInt) := a p * ((valuation p z : ℝ) - valuationMean p)
  let E (z : ProfiniteInt) : ℂ := Circle.exp (X z)
  let U (z : ProfiniteInt) := u (V z)
  let L (z : ProfiniteInt) : ℂ := (X z : ℂ) * Complex.I
  have hE (z : ProfiniteInt) : ‖E z‖ = 1 := Circle.norm_coe _
  have hfun : LocalSeriesSpec.centredTerm a 0 p = X := by
    funext z
    simp [LocalSeriesSpec.centredTerm, ResidueSpec.translate, ResidueSpec.diagonal, X]
  have hX : MemLp X 2 residueHaar := hfun ▸ termMemLp a 0 p
  have hXm : (∫ z, X z ∂residueHaar) = 0 := hfun ▸ termMean a 0 p
  have hXv : (∫ z, X z ^ 2 ∂residueHaar) = LocalSeriesSpec.varianceWeight a p := by
    have hv : variance X residueHaar = LocalSeriesSpec.varianceWeight a p :=
      hfun ▸ termVariance a 0 p
    simpa [variance_eq_integral hX.aemeasurable, hXm] using hv
  have hmE : Measurable E := by
    exact (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
      ((measurable_of_countable (fun n : ℕ => a p * ((n : ℝ) - valuationMean p))).comp
        (measurableValuation p))
  have hmU : Measurable U :=
    (measurable_of_countable (fun n : ℕ => u (affinePrimePower p n))).comp (measurableValuation p)
  have hiE : Integrable E residueHaar :=
    (integrable_const (1 : ℝ)).mono' hmE.aestronglyMeasurable (ae_of_all _ fun z => (hE z).le)
  have hiU : Integrable U residueHaar :=
    (integrable_const (1 : ℝ)).mono' hmU.aestronglyMeasurable (ae_of_all _ fun z => hu _)
  have hiL : Integrable L residueHaar :=
    ((hX.integrable one_le_two).ofReal).mul_const _
  have hLm : (∫ z, L z ∂residueHaar) = 0 := by
    rw [show L = fun z => (X z : ℂ) * Complex.I from rfl, integral_mul_const,
      integral_complex_ofReal, hXm]
    simp
  have hiEU : Integrable (fun z => E z * U z) residueHaar :=
    (integrable_const (1 : ℝ)).mono' (hmE.mul hmU).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [norm_mul, hE, one_mul]; exact hu _)
  have hiUsub : Integrable (fun z => U z - 1) residueHaar := hiU.sub (integrable_const _)
  have hiEUsub : Integrable (fun z => E z * U z - 1) residueHaar := hiEU.sub (integrable_const _)
  have hiSquare : Integrable (fun z => 3 * X z ^ 2) residueHaar := hX.integrable_sq.const_mul _
  have hpmean : (∫ z, E z * U z ∂residueHaar) = centredPrimeMean h w p := by
    have he (z : ProfiniteInt) : E z * U z = inversePrimeCentre w p * h (V z) := by
      unfold E U X inversePrimeCentre
      rw [show a p * ((valuation p z : ℝ) - valuationMean p) =
          -a p * valuationMean p + a p * (valuation p z : ℝ) by ring,
        Circle.exp_add, Circle.coe_mul, primePhasePower, hsplit]
      exact mul_assoc _ _ _
    simp_rw [he]
    rw [integral_const_mul, integral_prime h p hb]
    rfl
  have hcost : (∫ z, ‖U z - 1‖ ∂residueHaar) ≤ AffineExtractionSpec.affineRadialCost u p := by
    have hc : 0 ≤ AffineExtractionSpec.affineRadialCost u p := by
      unfold AffineExtractionSpec.affineRadialCost
      exact add_nonneg (div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hu _)))
        (by positivity)) (by positivity)
    apply (ENNReal.ofReal_le_ofReal_iff hc).mp
    rw [ofReal_integral_eq_lintegral_ofReal hiUsub.norm
      (ae_of_all _ fun _ => norm_nonneg _)]
    exact radial_haar_bound u hu₁ hu p hr
  have hEq : centredPrimeMean h w p - 1 = (∫ z, E z * U z - 1 - L z ∂residueHaar) := by
    rw [integral_sub hiEUsub hiL,
      integral_sub hiEU (integrable_const _), hpmean, hLm]
    simp
  rw [hEq]
  apply (norm_integral_le_integral_norm _).trans
  have hiBound : Integrable (fun z => 3 * X z ^ 2 + ‖U z - 1‖) residueHaar :=
    hiSquare.add hiUsub.norm
  have hI := integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg (E z * U z - 1 - L z))
    hiBound (ae_of_all _ fun z => show ‖E z * U z - 1 - L z‖ ≤ _ from calc
      _ = ‖(E z - 1 - L z) + E z * (U z - 1)‖ := by congr 1 <;> ring
      _ ≤ ‖E z - 1 - L z‖ + ‖E z * (U z - 1)‖ := norm_add_le _ _
      _ ≤ 3 * X z ^ 2 + ‖U z - 1‖ := by
        rw [norm_mul, hE, one_mul]
        exact add_le_add (exp_linear_error (X z)) le_rfl)
  exact hI.trans (by rw [integral_add hiSquare hiUsub.norm,
    integral_const_mul, hXv]; exact add_le_add le_rfl hcost)

theorem centredPrimeProducts : centredPrimeProductsStatement := by
  intro k h u w hh1 hh hu1 hu hsplit hdir hrad hw
  have hs (j : Fin k) : Summable (fun p : Nat.Primes => ‖centredPrimeMean (h j) (w j) p - 1‖) :=
    (((varianceSummable (hw j)).mul_left 3).add
      (affineRadialTail (u j) (hu1 j) (hu j) (hdir j) (hrad j)).1).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun p => centredPrimeMean_bound (h j) (u j) (w j)
          (hh j) (hu1 j) (hu j) (hsplit j) p (hdir j p))
  refine ⟨hs, fun Y hY => ?_⟩
  have hM (j : Fin k) : Multipliable (fun p : LargePrime Y => centredPrimeMean (h j) (w j) p.val) := by
    simpa using multipliable_one_add_of_summable
      (f := fun p : LargePrime Y => centredPrimeMean (h j) (w j) p.val - 1)
      ((hs j).subtype _)
  refine ⟨hM, ?_⟩
  obtain ⟨_, _, hR⟩ := SingularProduct.affineSingularProductEstimate k
  have hprod := hasProd_prod (s := Finset.univ) (fun j _ => (hM j).hasProd)
  have hresult := (hR h hh1 hh Y hY).1.hasProd.mul hprod
  apply hresult.congr_fun
  intro p
  have hne : (∏ j, affinePrimeMean (h j) p.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      (SingularProduct.affinePrimeMeanEstimate (h j) p.val (hh1 j) (hh j)).2 (by have := p.property; omega)
  simp [jointCentredPrimeMean, centredPrimeMean,
    AffineFactorsSpec.affineSingularFactor, Finset.prod_mul_distrib]
  field_simp


private theorem mem_primesThrough_iff (p : Nat.Primes) (B : ℕ) :
    p ∈ primesThrough B ↔ p.val ≤ B := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private theorem residue_congr_of_prime_coords {q : ℕ} [NeZero q] {z z' : ProfiniteInt}
    (heq : ∀ p : q.primeFactors, z (OrdinaryV89.ProfiniteInt.primeIndex p) =
      z' (OrdinaryV89.ProfiniteInt.primeIndex p)) : residue q z = residue q z' := by
  apply (OrdinaryV89.ProfiniteInt.crt q).injective
  funext p
  change (OrdinaryV89.ProfiniteInt.crt q) ((OrdinaryV89.ProfiniteInt.crt q).symm
    (OrdinaryV89.ProfiniteInt.localResidues q z)) p =
    (OrdinaryV89.ProfiniteInt.crt q) ((OrdinaryV89.ProfiniteInt.crt q).symm
      (OrdinaryV89.ProfiniteInt.localResidues q z')) p
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  change LocalUniformity.Compatible.residue _ _ (z (OrdinaryV89.ProfiniteInt.primeIndex p)) =
    LocalUniformity.Compatible.residue _ _ (z' (OrdinaryV89.ProfiniteInt.primeIndex p))
  rw [heq p]

open private localCharacter_coe from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem localCharacter_congr_of_prime_coords (χ : ModelCharacter) {z z' : ProfiniteInt}
    (heq : ∀ p : χ.level.val.primeFactors, z (OrdinaryV89.ProfiniteInt.primeIndex p) =
      z' (OrdinaryV89.ProfiniteInt.primeIndex p)) : localCharacter χ z = localCharacter χ z' := by
  have hd : ResidueSpec.conductorPart χ z = ResidueSpec.conductorPart χ z' := by
    unfold ResidueSpec.conductorPart
    apply Finset.prod_congr rfl
    intro p _
    simp [ResidueSpec.valuation, heq p]
  have hs : ∀ p : χ.level.val.primeFactors,
      ResidueSpec.stripConductor χ z (OrdinaryV89.ProfiniteInt.primeIndex p) =
        ResidueSpec.stripConductor χ z' (OrdinaryV89.ProfiniteInt.primeIndex p) := by
    intro p
    simp [ResidueSpec.stripConductor, hd, heq p]
  letI : NeZero χ.level.val := ⟨χ.level.ne_zero⟩
  have hr : ResidueSpec.residue χ.level.val (ResidueSpec.stripConductor χ z) =
      ResidueSpec.residue χ.level.val (ResidueSpec.stripConductor χ z') :=
    residue_congr_of_prime_coords hs
  apply Subtype.ext
  rw [localCharacter_coe, localCharacter_coe, hr]

set_option maxHeartbeats 600000 in
private theorem smallFactor_congr {k : ℕ} {q₀ : Positive}
    (forms : AffineForms k) (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter)
    (h : Fin k → Positive → ℂ) (Y : ℕ) (hq₀ : q₀.val ≤ Y)
    (hχ : ∀ j, (χ j).level.val ≤ Y) {z z' : ProfiniteInt}
    (heq : ∀ p : Nat.Primes, p.val ≤ Y → z p = z' p) :
    smallFactor (q₀ := q₀) forms ψ χ h Y z = smallFactor (q₀ := q₀) forms ψ χ h Y z' := by
  letI : NeZero q₀.val := ⟨q₀.ne_zero⟩
  have hq : residue q₀.val z = residue q₀.val z' := residue_congr_of_prime_coords
    (fun p => heq _ ((Nat.le_of_dvd q₀.pos (Nat.dvd_of_mem_primeFactors p.property)).trans hq₀))
  have hL (j : Fin k) (p : Nat.Primes) (hp : p.val ≤ Y) :
      profiniteAffineArgument forms j z p = profiniteAffineArgument forms j z' p := by
    change (ResidueSpec.diagonal _ p * z p + ResidueSpec.diagonal _ p) =
      (ResidueSpec.diagonal _ p * z' p + ResidueSpec.diagonal _ p)
    rw [heq p hp]
  have hc (j : Fin k) : localCharacter (χ j) (profiniteAffineArgument forms j z) =
      localCharacter (χ j) (profiniteAffineArgument forms j z') :=
    localCharacter_congr_of_prime_coords (χ j) (fun p => hL j _
      ((Nat.le_of_dvd (χ j).level.pos (Nat.dvd_of_mem_primeFactors p.property)).trans (hχ j)))
  have hs (j : Fin k) : profiniteSmallPrimePart Y (h j) (profiniteAffineArgument forms j z) =
      profiniteSmallPrimePart Y (h j) (profiniteAffineArgument forms j z') := by
    apply Finset.prod_congr rfl
    intro p hp
    have he : ResidueSpec.valuation p (profiniteAffineArgument forms j z) =
        ResidueSpec.valuation p (profiniteAffineArgument forms j z') :=
      congrArg (fun x : OrdinaryV89.PrimeIntegers p => x.valuation)
        (hL j p ((mem_primesThrough_iff p Y).mp hp))
    exact congrArg (fun v => h j (affinePrimePower p v)) he
  exact congrArg₂ (· * ·) (congrArg (fun r : ZMod q₀.val => ψ (r.val : ℤ)) hq)
    (Finset.prod_congr rfl fun j _ => congrArg₂ (· * ·)
      (congrArg (fun c : Circle => (c : ℂ)) (hc j)) (hs j))

open Classical in
private def insertCoordinates (s : Finset Nat.Primes) (x : (p : s) → OrdinaryV89.PrimeIntegers p.val) :
    ProfiniteInt :=
  fun p => if hp : p ∈ s then x ⟨p, hp⟩ else 0

private theorem measurable_insertCoordinates (s : Finset Nat.Primes) :
    Measurable (insertCoordinates s) := by
  apply Measurable.of_eval
  intro p
  by_cases hp : p ∈ s
  · simpa [insertCoordinates, hp] using (measurable_pi_apply (⟨p, hp⟩ : s))
  · simpa [insertCoordinates, hp] using (measurable_const (a := (0 : OrdinaryV89.PrimeIntegers p)))

private def jointLocalFactor {k : ℕ} (forms : AffineForms k) (h : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (p : Nat.Primes) (x : OrdinaryV89.PrimeIntegers p) : ℂ :=
  ∏ j, inversePrimeCentre (w j) p *
    h j (affinePrimePower p
      ((ResidueSpec.diagonal ((forms.slope j : ℕ) : ℤ) p * x +
        ResidueSpec.diagonal (forms.intercept j) p).valuation))

open private local_valuation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics

private theorem measurable_jointLocalFactor {k : ℕ} (forms : AffineForms k)
    (h : Fin k → Positive → ℂ) (w : Fin k → Phase) (p : Nat.Primes) :
    Measurable (jointLocalFactor forms h w p) := by
  apply Finset.measurable_prod
  intro j _
  apply measurable_const.mul
  exact (measurable_of_countable (fun v : ℕ => h j (affinePrimePower p v))).comp
    ((local_valuation_measurable p).comp
      ((continuous_const.mul continuous_id).add continuous_const).measurable)

theorem finiteHaarFactorization {k K Y : ℕ} {q₀ : Positive} {C : ℝ}
    (forms : AffineForms k) (hY : AffineCutoffAdmissible forms q₀ K C Y)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (hχ : ∀ j, (χ j).level.val ≤ Y)
    (hh1 : ∀ j, h j 1 = 1) (hh : ∀ j n, ‖h j n‖ ≤ 1) (B : ℕ) :
    (∫ z, smallFactor (q₀ := q₀) forms ψ χ h Y z * largeFactorThrough forms h w Y B z
      ∂residueHaar) =
    (∫ z, smallFactor (q₀ := q₀) forms ψ χ h Y z ∂residueHaar) *
      ∏ p ∈ (primesThrough B).filter (fun p => Y < p.val), jointCentredPrimeMean h w p := by
  classical
  let s := primesThrough Y
  let t := (primesThrough B).filter (fun p => Y < p.val)
  let J := jointLocalFactor forms h w
  let F := smallFactor (q₀ := q₀) forms ψ χ h Y
  let G := largeFactorThrough forms h w Y B
  have hdis : Disjoint s t := Finset.disjoint_left.mpr fun p hp ht =>
    (not_lt_of_ge ((mem_primesThrough_iff p Y).mp hp)) (Finset.mem_filter.mp ht).2
  have hmF := measurable_smallFactor (q₀ := q₀) forms ψ χ h Y
  have hmJ := measurable_jointLocalFactor forms h w
  have hmG : Measurable G :=
    Finset.measurable_prod t fun p _ => (hmJ p).comp (measurable_pi_apply p)
  have hF (z : ProfiniteInt) : F (insertCoordinates s fun p => z p.val) = F z := by
    apply smallFactor_congr forms ψ χ h Y hY.2.2.2.1 hχ
    intro p hp
    simp [insertCoordinates, (mem_primesThrough_iff p Y).mpr hp, s]
  have hG (z : ProfiniteInt) :
      (∏ p : t, J p.val ((fun p : t => z p.val) p)) = G z := by
    exact Finset.prod_coe_sort t (fun p => J p (z p))
  have hind := ResidueHaar.coordinateLaws.1.indepFun_finset s t hdis (fun p => measurable_pi_apply p)
  have hind' : IndepFun F G residueHaar := by
    have hhind : IndepFun (fun z : ProfiniteInt => F (insertCoordinates s fun p => z p.val))
        (fun z : ProfiniteInt => ∏ p : t, J p.val (z p.val)) residueHaar :=
      hind.comp (hmF.comp (measurable_insertCoordinates s))
        (Finset.measurable_prod Finset.univ fun (p : t) _ =>
          (hmJ p.val).comp (measurable_pi_apply p))
    exact hhind.congr (ae_of_all _ hF) (ae_of_all _ hG)
  change (∫ z, F z * G z ∂residueHaar) = (∫ z, F z ∂residueHaar) * _
  rw [hind'.integral_fun_mul_eq_mul_integral hmF.aestronglyMeasurable hmG.aestronglyMeasurable]
  congr 1
  have hI : iIndepFun (fun (p : t) (z : ProfiniteInt) => J p.val (z p.val)) residueHaar :=
    (ResidueHaar.coordinateLaws.1.restrict t).comp (fun p : t => J p.val)
      (fun p => hmJ p.val)
  let M (p : Nat.Primes) := ∫ z : ProfiniteInt, J p (z p) ∂residueHaar
  calc
    (∫ z, G z ∂residueHaar) = (∫ z, ∏ p : t, J p.val (z p.val) ∂residueHaar) :=
      integral_congr_ae (ae_of_all _ fun z => (hG z).symm)
    _ = ∏ p : t, M p.val := hI.integral_fun_prod_eq_prod_integral
      (fun p => ((hmJ p.val).comp (measurable_pi_apply p.val)).aestronglyMeasurable)
    _ = ∏ p ∈ t, M p := Finset.prod_coe_sort t M
    _ = _ := Finset.prod_congr rfl fun p hp => ?_
  have hloc := SingularProduct.affineJointPrimeMean forms hY h hh1 hh p (Finset.mem_filter.mp hp).2
    (fun j => principalAngle (w j) p)
  change (∫ z, ∏ j, inversePrimeCentre (w j) p *
    h j (affinePrimePower p (valuation p (profiniteAffineArgument forms j z))) ∂residueHaar) = _
  have hC (j : Fin k) : inversePrimeCentre (w j) p =
      Complex.exp ((↑(-principalAngle (w j) p / ((p.val : ℝ) - 1)) : ℂ) * Complex.I) := by
    change Complex.exp ((↑(-principalAngle (w j) p * ResidueSpec.valuationMean p) : ℂ) * Complex.I) = _
    congr 2
    simp [ResidueSpec.valuationMean, div_eq_mul_inv]
  simp_rw [hC]
  rw [hloc]
  unfold jointCentredPrimeMean
  simp_rw [hC]
  congr 1
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]


theorem largePrimeCentre_eq_div (w : Phase) {Y N : ℕ} (hYN : Y ≤ N) :
    largePrimeCentre w Y N = centreRotation w N / centreRotation w Y := by
  have hs : ((primesThrough N).filter fun p => ¬ Y < p.val) = primesThrough Y := by
    ext p
    rw [Finset.mem_filter, mem_primesThrough_iff, mem_primesThrough_iff, not_lt]
    exact ⟨And.right, fun hp => ⟨hp.trans hYN, hp⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not (primesThrough N) (fun p : Nat.Primes => Y < p.val)
    (fun p => principalAngle w p * valuationMean p)
  rw [hs] at he
  apply (eq_div_iff_mul_eq' ).mpr
  change Circle.exp _ * Circle.exp _ = Circle.exp _
  rw [← Circle.exp_add, he]

theorem largePrimeCentreUniform (w : Phase) (hw : AdmissiblePhase w)
    (Y : ℕ) (A : ℝ) (hA : 1 < A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → (M : ℝ) ≤ A * (N : ℝ) →
      dist (largePrimeCentre w Y M / largePrimeCentre w Y N) 1 < ε := by
  filter_upwards [ComplexShiftLimits.centreRotationUniform w hw A hA ε hε,
    eventually_ge_atTop Y] with N hN hYN
  intro M hNM hM
  rw [largePrimeCentre_eq_div w (hYN.trans hNM), largePrimeCentre_eq_div w hYN,
    div_div_div_cancel_right]
  exact hN M hNM hM

private theorem tendsto_prod_large_primes {Y : ℕ} {f : Nat.Primes → ℂ} {a : ℂ}
    (hf : HasProd (fun p : LargePrime Y => f p.val) a) :
    Tendsto (fun B => ∏ p ∈ (primesThrough B).filter (fun p => Y < p.val), f p) atTop (𝓝 a) := by
  let s (B : ℕ) : Finset (LargePrime Y) := (primesThrough B).subtype (fun p => Y < p.val)
  have hm (p : LargePrime Y) (B : ℕ) : p ∈ s B ↔ p.val.val ≤ B :=
    Finset.mem_subtype.trans (mem_primesThrough_iff p.val B)
  have ht : Tendsto s atTop atTop := by
    apply (show Monotone s from fun B D hBD p hp => (hm p D).mpr (((hm p B).mp hp).trans hBD)).tendsto_atTop_finset
    intro p
    exact ⟨p.val.val, (hm _ _).mpr le_rfl⟩
  have hs (B : ℕ) : (∏ p ∈ s B, f p.val) =
      ∏ p ∈ (primesThrough B).filter (fun p => Y < p.val), f p := by
    exact Finset.prod_bij' (fun p _ => p.val) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp, p.property⟩)
      (fun p hp => Finset.mem_subtype.mpr (Finset.mem_filter.mp hp).1)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact (hf.comp ht).congr hs

theorem finiteHaarLimit {k K Y : ℕ} {q₀ : Positive} {C : ℝ}
    (forms : AffineForms k) (hY : AffineCutoffAdmissible forms q₀ K C Y)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h u : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (hχ : ∀ j, (χ j).level.val ≤ Y)
    (hh1 : ∀ j, h j 1 = 1) (hh : ∀ j n, ‖h j n‖ ≤ 1)
    (hu1 : ∀ j, u j 1 = 1) (hu : ∀ j n, ‖u j n‖ ≤ 1)
    (hsplit : ∀ j (n : Positive), h j n = (w j n.val : ℂ) * u j n)
    (hdir : ∀ j p, u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ))
    (hrad : ∀ j, Summable (fun p : Nat.Primes =>
      (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ)))
    (hw : ∀ j, AdmissiblePhase (w j)) :
    Tendsto (fun B : ℕ => ∫ z, smallFactor (q₀ := q₀) forms ψ χ h Y z *
      largeFactorThrough forms h w Y B z ∂residueHaar) atTop
      (𝓝 ((∫ z, smallFactor (q₀ := q₀) forms ψ χ h Y z ∂residueHaar) *
        (affineSingularProduct h Y * ∏ j, centredLargePrimeMean (h j) (w j) Y))) := by
  have hp := ((centredPrimeProducts h u w hh1 hh hu1 hu hsplit hdir hrad hw).2 Y hY.2.1).2
  exact (tendsto_const_nhds.mul (tendsto_prod_large_primes hp)).congr
    (fun B => (finiteHaarFactorization forms hY ψ χ h w hχ hh1 hh B).symm)


open private valuation_continuousAt character_continuousAt weak_map_with_boundary
  probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private residue_prefix_unit from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
open private integral_uniformPrefix_eq_sum from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

private def finiteArithmeticFactor {k : ℕ} {q₀ : Positive} (forms : AffineForms k)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (Y B : ℕ) (z : ProfiniteInt) : ℂ :=
  smallFactor (q₀ := q₀) forms ψ χ h Y z * largeFactorThrough forms h w Y B z

private theorem finiteArithmeticFactor_measurable {k : ℕ} {q₀ : Positive}
    (forms : AffineForms k) (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter)
    (h : Fin k → Positive → ℂ) (w : Fin k → Phase) (Y B : ℕ) :
    Measurable (finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B) :=
  (measurable_smallFactor forms ψ χ h Y).mul
    (Finset.measurable_prod _ fun p _ =>
      (measurable_jointLocalFactor forms h w p).comp (measurable_pi_apply p))

private theorem norm_finsetProd_le_one {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (h : ∀ x ∈ s, ‖f x‖ ≤ 1) : ‖∏ x ∈ s, f x‖ ≤ 1 :=
  (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h)

private theorem finiteArithmeticFactor_bound {k : ℕ} {q₀ : Positive}
    (forms : AffineForms k) (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter)
    (h : Fin k → Positive → ℂ) (w : Fin k → Phase) (Y B : ℕ)
    (hψ : ∀ n, ‖ψ n‖ ≤ 1) (hh : ∀ j n, ‖h j n‖ ≤ 1) (z : ProfiniteInt) :
    ‖finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B z‖ ≤ 1 := by
  have hsmall : ‖smallFactor (q₀ := q₀) forms ψ χ h Y z‖ ≤ 1 := by
    unfold smallFactor
    rw [norm_mul]
    apply mul_le_one₀ (hψ _) (norm_nonneg _)
    apply norm_finsetProd_le_one
    intro j _
    simp only [norm_mul, Circle.norm_coe, one_mul]
    exact norm_finsetProd_le_one (fun p _ => hh j _)
  unfold finiteArithmeticFactor
  rw [norm_mul]
  apply mul_le_one₀ hsmall (norm_nonneg _)
  apply norm_finsetProd_le_one
  intro p _
  apply norm_finsetProd_le_one
  intro j _
  rw [norm_mul, show ‖inversePrimeCentre (w j) p‖ = 1 from Circle.norm_coe _, one_mul]
  exact hh j _

private theorem continuousAt_product {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → ℂ) (x : X) (h : ∀ i ∈ s, ContinuousAt (g i) x) :
    ContinuousAt (fun z => ∏ i ∈ s, g i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : X => (1 : ℂ)) x)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem finiteArithmeticFactor_continuousAt {k : ℕ} {q₀ : Positive}
    (forms : AffineForms k) (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter)
    (h : Fin k → Positive → ℂ) (w : Fin k → Phase) (Y B : ℕ) :
    ∀ᵐ z ∂residueHaar, ContinuousAt (finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B) z := by
  filter_upwards [SingularProduct.affineValuationsFinite forms] with z hz
  have hval (j : Fin k) (p : Nat.Primes) :
      ContinuousAt (fun z => h j (affinePrimePower p (valuation p
        (profiniteAffineArgument forms j z)))) z :=
    (continuous_of_discreteTopology : Continuous (fun v : ℕ => h j (affinePrimePower p v))).continuousAt.comp
      ((valuation_continuousAt p _ (hz j p)).comp (affine_continuous forms j).continuousAt)
  have hc (j : Fin k) : ContinuousAt (fun z =>
      (localCharacter (χ j) (profiniteAffineArgument forms j z) : ℂ)) z :=
    continuous_subtype_val.continuousAt.comp
      ((character_continuousAt (χ j) _ (fun p => hz j _)).comp
        (affine_continuous forms j).continuousAt)
  letI : NeZero q₀.val := ⟨q₀.ne_zero⟩
  have hψ : Continuous (fun z => ψ ((residue q₀.val z).val : ℤ)) :=
    (continuous_of_discreteTopology : Continuous (fun r : ZMod q₀.val => ψ (r.val : ℤ))).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue q₀.val)
  apply ContinuousAt.mul
  · apply hψ.continuousAt.mul
    exact continuousAt_product _ _ _ fun j _ =>
      (hc j).mul (continuousAt_product _ _ _ fun p _ => hval j p)
  · exact continuousAt_product _ _ _ fun p _ =>
      continuousAt_product _ _ _ fun j _ => continuousAt_const.mul (hval j p)

local instance (B : ℕ) : NeZero B.factorial := ⟨Nat.factorial_ne_zero B⟩

private def residueRepresentative (B : ℕ) (z : ProfiniteInt) : ProfiniteInt :=
  ((residue B.factorial z).val : ℕ)

private theorem tendsto_residueRepresentative (z : ProfiniteInt) :
    Tendsto (fun B => residueRepresentative B z) atTop (𝓝 z) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨q, hq⟩ := fiber_subset_of_mem_nhds hU
  filter_upwards [eventually_ge_atTop q.val] with B hB
  apply hq
  change residue q.val (residueRepresentative B z) = residue q.val z
  have hd : q.val ∣ B.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero q.property) hB
  have hr (x : ProfiniteInt) := OrdinaryV89.ProfiniteInt.residue_compatible _ _ hd x
  rw [← hr (residueRepresentative B z), ← hr z]
  congr 1
  rw [residueRepresentative, map_natCast, ZMod.natCast_zmod_val]

private theorem approximate_residue (F : ProfiniteInt → ℂ) (hF : Measurable F)
    (hb : ∀ z, ‖F z‖ ≤ 1) (hc : ∀ᵐ z ∂residueHaar, ContinuousAt F z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : Positive) (G : ZMod q.val → ℂ), (∀ r, ‖G r‖ ≤ 1) ∧
      (∫ z, ‖F z - G (residue q.val z)‖ ∂residueHaar) < ε := by
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  let err (B : ℕ) (z : ProfiniteInt) := ‖F z - F (residueRepresentative B z)‖
  have hm (B : ℕ) : Measurable (err B) :=
    (hF.sub (hF.comp ((measurable_of_countable fun r : ZMod B.factorial => (r.val : ProfiniteInt)).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue B.factorial).measurable))).norm
  have hl : Tendsto (fun B => ∫ z, err B z ∂residueHaar) atTop (𝓝 0) := by
    rw [← integral_zero (α := ProfiniteInt) (μ := residueHaar) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun B => (hm B).aestronglyMeasurable) (integrable_const _)
    · exact fun B => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hb z, hb (residueRepresentative B z)])
    · filter_upwards [hc] with z hz
      change Tendsto (fun B => ‖F z - F (residueRepresentative B z)‖) atTop (𝓝 0)
      have hv : Tendsto (fun B => F (residueRepresentative B z)) atTop (𝓝 (F z)) :=
        hz.tendsto.comp (tendsto_residueRepresentative z)
      have hconst : Tendsto (fun _ : ℕ => F z) atTop (𝓝 (F z)) := tendsto_const_nhds
      simpa only [sub_self, norm_zero] using (hconst.sub hv).norm
  obtain ⟨B, hB⟩ := (hl.eventually_lt_const hε).exists
  exact ⟨⟨B.factorial, Nat.factorial_pos B⟩, fun r => F r.val, fun r => hb _, hB⟩


open private prefix_initial_tendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
private theorem prefix_sum_eq_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext k; simp,
    Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

private theorem empirical_residueIntegral (f : ProfiniteInt → ℝ) (hf : Measurable f)
    (hb : ∀ z, 0 ≤ f z ∧ f z ≤ 2) (hc : ∀ᵐ z ∂residueHaar, ContinuousAt f z) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, f (n : ProfiniteInt)) / (N : ℝ))
      atTop (𝓝 (∫ z, f z ∂residueHaar)) := by
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  let μ : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let N (i : ℕ) : Positive := ⟨i + 1, Nat.succ_pos _⟩
  let ν (i : ℕ) := ShiftSpec.uniformPrefix (N i)
  have hN : Tendsto (fun i => (N i : ℕ)) atTop atTop := tendsto_add_atTop_nat 1
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (residue_prefix_unit N hN) (continuous_snd : Continuous (Prod.snd : Unit × ProfiniteInt → _))
  have hid : (μ.map (fun z => ((), z))).map Prod.snd = μ := by
    have hm : Measurable (fun z : ProfiniteInt => ((), z)) := measurable_const.prodMk measurable_id
    rw [probability_map_comp μ hm measurable_snd]
    apply Subtype.ext
    exact (ProbabilityMeasure.toMeasure_map μ (f := Prod.snd ∘ fun z => ((), z))).trans Measure.map_id
  change Tendsto (fun i => ((ν i).map (fun n : ℕ => ((), (n : ProfiniteInt)))).map Prod.snd)
    atTop (𝓝 ((μ.map fun z => ((), z)).map Prod.snd)) at ht
  rw [hid] at ht
  have ht' : Tendsto (fun i => (ν i).map (fun n : ℕ => (n : ProfiniteInt))) atTop (𝓝 μ) :=
    ht.congr fun i => probability_map_comp _ (f := fun n : ℕ => ((), (n : ProfiniteInt)))
      (measurable_of_countable _) measurable_snd
  have hpush := weak_map_with_boundary ν μ (fun _ n => (n : ProfiniteInt))
    (fun _ n => f (n : ProfiniteInt)) f hf (G := {z | ContinuousAt f z}) (fun _ hz => hz)
    hc ht' 0 (prefix_initial_tendsto N hN 0) (fun _ _ _ => rfl)
  let clip : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min x 2), continuous_const.max (continuous_id.min continuous_const)⟩ 2
    (by intro x y; change |max 0 (min x 2) - max 0 (min y 2)| ≤ 2
        exact abs_le.mpr ⟨by grind, by grind⟩)
  have hclip (z : ProfiniteInt) : clip (f z) = f z := by
    change max 0 (min (f z) 2) = f z
    rw [min_eq_left (hb z).2, max_eq_right (hb z).1]
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpush clip
  simp_rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
    clip.continuous.aestronglyMeasurable, integral_map hf.aemeasurable
      clip.continuous.aestronglyMeasurable, hclip] at hu
  have hstart : Tendsto (fun i => (∑ n ∈ Finset.Icc 1 (N i).val, f (n : ProfiniteInt)) /
      ((N i).val : ℝ)) atTop (𝓝 (∫ z, f z ∂residueHaar)) := by
    change Tendsto _ atTop (𝓝 (∫ z, f z ∂(μ : Measure ProfiniteInt)))
    simpa only [ν, integral_uniformPrefix_eq_sum, prefix_sum_eq_range] using hu
  have hsub : Tendsto (fun n : ℕ => n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩
  apply (hstart.comp hsub).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  dsimp [N]
  rw [Nat.sub_add_cancel hn]

/-- For a fixed prime truncation, finite residue tests approximate the truncated factor
in both Haar mean and prefix mean. -/
private theorem finiteArithmeticResidueApproximation {k : ℕ} {q₀ : Positive}
    (forms : AffineForms k) (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter)
    (h : Fin k → Positive → ℂ) (w : Fin k → Phase) (Y B : ℕ)
    (hψ : ∀ n, ‖ψ n‖ ≤ 1) (hh : ∀ j n, ‖h j n‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : Positive) (G : ZMod q.val → ℂ), (∀ r, ‖G r‖ ≤ 1) ∧
      (∫ z, ‖finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B z - G (residue q.val z)‖
        ∂residueHaar) < ε ∧
      ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 N,
          ‖finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B (n : ProfiniteInt) -
            G (n : ZMod q.val)‖) / (N : ℝ) < ε := by
  let F := finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B
  have hm := finiteArithmeticFactor_measurable (q₀ := q₀) forms ψ χ h w Y B
  have hc := finiteArithmeticFactor_continuousAt (q₀ := q₀) forms ψ χ h w Y B
  have hb := finiteArithmeticFactor_bound (q₀ := q₀) forms ψ χ h w Y B hψ hh
  obtain ⟨q, G, hG, hlt⟩ := approximate_residue F hm hb hc ε hε
  let f (z : ProfiniteInt) := ‖F z - G (residue q.val z)‖
  letI : NeZero q.val := ⟨q.ne_zero⟩
  have hGcont : Continuous (fun z => G (residue q.val z)) :=
    (continuous_of_discreteTopology : Continuous G).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue q.val)
  have hfm : Measurable f := (hm.sub hGcont.measurable).norm
  have hfc : ∀ᵐ z ∂residueHaar, ContinuousAt f z := by
    filter_upwards [hc] with z hz
    exact (hz.sub hGcont.continuousAt).norm
  have hfb (z : ProfiniteInt) : 0 ≤ f z ∧ f z ≤ 2 :=
    ⟨norm_nonneg _, (norm_sub_le _ _).trans (by linarith [hb z, hG (residue q.val z)])⟩
  refine ⟨q, G, hG, hlt, ?_⟩
  have hlim := (empirical_residueIntegral f hfm hfb hfc).eventually_lt_const hlt
  simpa only [f, map_natCast] using hlim


open private norm_prod_difference affine_prefix_bound from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineSplit
open private phase_exp_sum eventually_small_mean from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private radial_integer_bound from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineExtraction

private def primePart (B : ℕ) (h : Positive → ℂ) (m : Positive) : ℂ :=
  ∏ p ∈ primesThrough B, h (affinePrimePower p (m.val.factorization p.val))

private theorem primePart_full (h : Positive → ℂ) (hm : IsMultiplicative h) (h1 : h 1 = 1)
    (m : Positive) (B : ℕ) (hB : m.val ≤ B) : primePart B h m = h m := by
  let e (p : m.val.primeFactors) : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
  let s := m.val.primeFactors.attach.image e
  let f (p : Nat.Primes) := h (affinePrimePower p (m.val.factorization p.val))
  have hsub : s ⊆ primesThrough B := by
    intro p hp
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_primesThrough_iff _ _).mpr
      ((Nat.le_of_dvd m.pos (Nat.dvd_of_mem_primeFactors r.property)).trans hB)
  have hprod : (∏ p ∈ s, f p) = ∏ p ∈ m.val.primeFactors.attach, f (e p) :=
    Finset.prod_image (f := f) (fun a _ b _ hab =>
      Subtype.ext (congrArg (fun p : Nat.Primes => p.val) hab))
  change (∏ p ∈ primesThrough B, f p) = _
  rw [← Finset.prod_subset hsub (f := f) (fun p _ hp => ?_), hprod]
  · rw [← restrictAffinePrimes_zero h hm h1 m]
    exact Finset.prod_congr rfl fun p _ => (ite_eq_left (e p).property.pos).symm
  · have hd : ¬ p.val ∣ m.val := by
      intro hd
      have hp' : p.val ∈ m.val.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨p.property, hd, m.ne_zero⟩
      exact hp (Finset.mem_image.mpr ⟨⟨p.val, hp'⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
    simp [f, Nat.factorization_eq_zero_of_not_dvd hd, AffineFactorsSpec.affinePrimePower, h1]

private theorem primePart_cutoff_error (u : Positive → ℂ) (hm : IsMultiplicative u)
    (h1 : u 1 = 1) (hu : ∀ n, ‖u n‖ ≤ 1) (m : Positive)
    {B M : ℕ} (hmM : m.val ≤ M) (hBM : B ≤ M) :
    ‖u m - primePart B u m‖ ≤
      ∑ p ∈ (primesThrough M).filter (fun p => B < p.val),
        ‖u (affinePrimePower p (m.val.factorization p.val)) - 1‖ := by
  let f (p : Nat.Primes) := u (affinePrimePower p (m.val.factorization p.val))
  let s := primesThrough M
  have hs : (s.filter fun p => p.val ≤ B) = primesThrough B := by
    ext p
    rw [Finset.mem_filter, mem_primesThrough_iff, mem_primesThrough_iff]
    exact ⟨And.right, fun hp => ⟨hp.trans hBM, hp⟩⟩
  have he := norm_prod_difference s f (fun p => if p.val ≤ B then f p else 1)
    (fun p _ => hu _) (fun p _ => by split_ifs <;> simp [f, hu])
  simp only [← Finset.prod_filter, hs] at he
  rw [← primePart_full u hm h1 m M hmM]
  refine he.trans_eq ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by
    by_cases hp : p.val ≤ B
    · simp [hp, not_lt_of_ge hp]
    · simp [hp, Nat.lt_of_not_ge hp, f]

private theorem phase_exp_lipschitz (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ |a - b| := by
  have he : (Circle.exp a : ℂ) =
      (Circle.exp b : ℂ) * (Circle.exp (a - b) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    ring
  rw [he, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
  simpa only [Circle.coe_exp, mul_comm _ Complex.I, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b))

private theorem phase_part_through (h u : Positive → ℂ) (w : Phase)
    (hsplit : ∀ m : Positive, h m = (w m.val : ℂ) * u m)
    (m : Positive) (B : ℕ) :
    primePart B h m =
      (Circle.exp (∑ p ∈ primesThrough B, principalAngle w p * (m.val.factorization p.val : ℝ)) : ℂ) *
        primePart B u m := by
  unfold primePart
  rw [show (Circle.exp (∑ p ∈ primesThrough B,
    principalAngle w p * (m.val.factorization p.val : ℝ)) : ℂ) =
      ∏ p ∈ primesThrough B,
        (Circle.exp (principalAngle w p * (m.val.factorization p.val : ℝ)) : ℂ) by
          simp only [Circle.coe_exp, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => (hsplit _).trans
    (congrArg (fun c : Circle => (c : ℂ) * u (affinePrimePower p (m.val.factorization p.val)))
      (primePhasePower w p _).symm)

private theorem phase_centre_part (h u : Positive → ℂ) (w : Phase)
    (hsplit : ∀ m : Positive, h m = (w m.val : ℂ) * u m)
    (m : Positive) {Y N B : ℕ} (hYN : Y ≤ N) (hYB : Y ≤ B) :
    h m / (largePrimeCentre w Y N : ℂ) =
        (centreRotation w Y : ℂ) *
          (Circle.exp (CentredLocalSpec.integerCentred (principalAngle w) N m.val) : ℂ) * u m ∧
      primePart B h m / (largePrimeCentre w Y B : ℂ) =
        (centreRotation w Y : ℂ) *
          (Circle.exp (CentredLocalSpec.integerTruncation (principalAngle w) B m.val) : ℂ) *
            primePart B u m := by
  have hpos : 0 < (m.val : ℤ) := by exact_mod_cast m.pos
  have hrot (D : ℕ) (hD : Y ≤ D) : (largePrimeCentre w Y D : ℂ) =
      (centreRotation w D : ℂ) / (centreRotation w Y : ℂ) := by
    rw [largePrimeCentre_eq_div w hD, Circle.coe_div]
  have hh₁ : (centreRotation w Y : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hh₂ (D : ℕ) : (centreRotation w D : ℂ) ≠ 0 := Circle.coe_ne_zero _
  constructor
  · rw [hrot N hYN, hsplit, CentredLocalSpec.integerCentred, ShiftSpec.extend, dite_eq_left hpos]
    simp only [Int.toNat_natCast]
    change _ = (centreRotation w Y : ℂ) *
      (Circle.exp ((∑ p ∈ primesThrough m.val, principalAngle w p * (m.val.factorization p.val : ℝ)) -
        ∑ p ∈ primesThrough N, principalAngle w p * valuationMean p) : ℂ) * u m
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv,
      phase_exp_sum w m.val m.pos]
    change _ = (centreRotation w Y : ℂ) * ((w m.val : ℂ) * (centreRotation w N : ℂ)⁻¹) * u m
    field_simp
  · rw [hrot B hYB, phase_part_through h u w hsplit,
      CentredLocalSpec.integerTruncation, ShiftSpec.extend, dite_eq_left hpos]
    simp only [Int.toNat_natCast]
    change _ = (centreRotation w Y : ℂ) *
      (Circle.exp (∑ p ∈ primesThrough B, principalAngle w p *
        ((m.val.factorization p.val : ℝ) - valuationMean p)) : ℂ) * primePart B u m
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv]
    change _ = (centreRotation w Y : ℂ) * (_ * (centreRotation w B : ℂ)⁻¹) * _
    field_simp

private theorem singleArithmeticError (h u : Positive → ℂ) (w : Phase)
    (hum : IsMultiplicative u) (hu1 : u 1 = 1) (hu : ∀ m, ‖u m‖ ≤ 1)
    (hsplit : ∀ m : Positive, h m = (w m.val : ℂ) * u m)
    (m : Positive) {Y N B M : ℕ} (hYN : Y ≤ N) (hYB : Y ≤ B) (hBM : B ≤ M) (hmM : m.val ≤ M) :
    ‖h m / (largePrimeCentre w Y N : ℂ) - primePart B h m / (largePrimeCentre w Y B : ℂ)‖ ≤
      |CentredLocalSpec.integerCentred (principalAngle w) N m.val -
        CentredLocalSpec.integerTruncation (principalAngle w) B m.val| +
      ∑ p ∈ (primesThrough M).filter (fun p => B < p.val),
        ‖u (affinePrimePower p (m.val.factorization p.val)) - 1‖ := by
  obtain ⟨ha, hb⟩ := phase_centre_part h u w hsplit m hYN hYB
  rw [ha, hb]
  let a := (Circle.exp (CentredLocalSpec.integerCentred (principalAngle w) N m.val) : ℂ)
  let b := (Circle.exp (CentredLocalSpec.integerTruncation (principalAngle w) B m.val) : ℂ)
  let c : ℂ := centreRotation w Y
  change ‖c * a * u m - c * b * primePart B u m‖ ≤ _
  rw [show c * a * u m - c * b * primePart B u m =
      c * (a * u m - b * primePart B u m) by ring,
    norm_mul, show ‖c‖ = 1 from Circle.norm_coe _, one_mul]
  rw [show a * u m - b * primePart B u m =
    (a - b) * u m + b * (u m - primePart B u m) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, show ‖b‖ = 1 from Circle.norm_coe _, one_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hu m)).trans
    (phase_exp_lipschitz _ _)) (primePart_cutoff_error u hum hu1 hu m hmM hBM)


private theorem primePart_normalized (h : Positive → ℂ) (w : Phase) (m : Positive)
    {B Y : ℕ} (hYB : Y ≤ B) :
    primePart B h m / (largePrimeCentre w Y B : ℂ) =
      (∏ p ∈ primesThrough Y, h (affinePrimePower p (m.val.factorization p.val))) *
      ∏ p ∈ (primesThrough B).filter (fun p => Y < p.val),
        inversePrimeCentre w p * h (affinePrimePower p (m.val.factorization p.val)) := by
  let f (p : Nat.Primes) := h (affinePrimePower p (m.val.factorization p.val))
  let s := (primesThrough B).filter (fun p => Y < p.val)
  have hs : ((primesThrough B).filter (fun p => ¬ Y < p.val)) = primesThrough Y := by
    ext p
    rw [Finset.mem_filter, mem_primesThrough_iff, mem_primesThrough_iff, not_lt]
    exact ⟨And.right, fun hp => ⟨hp.trans hYB, hp⟩⟩
  have hp := Finset.prod_filter_not_mul_prod_filter (primesThrough B)
    (fun p : Nat.Primes => Y < p.val) f
  rw [hs] at hp
  change _ * (∏ p ∈ s, f p) = primePart B h m at hp
  have hcentre : (∏ p ∈ s, inversePrimeCentre w p) = (largePrimeCentre w Y B : ℂ)⁻¹ := by
    change _ = (Circle.exp (∑ p ∈ s, principalAngle w p * valuationMean p) : ℂ)⁻¹
    rw [← Circle.coe_inv, ← Circle.exp_neg, ← Finset.sum_neg_distrib]
    simp only [inversePrimeCentre, Circle.coe_exp, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum, neg_mul]
  change _ = (∏ p ∈ primesThrough Y, f p) * ∏ p ∈ s, inversePrimeCentre w p * f p
  rw [← hp, Finset.prod_mul_distrib, hcentre]
  simp only [div_eq_mul_inv]
  ring

private theorem profiniteAffineArgument_nat {k : ℕ} (forms : AffineForms k) (j : Fin k)
    (n : ℕ) (hn : 0 < affineArgument forms j (n : ℤ)) :
    profiniteAffineArgument forms j (n : ProfiniteInt) =
      ((affineArgument forms j (n : ℤ)).toNat : ProfiniteInt) := by
  calc
    _ = ((affineArgument forms j (n : ℤ) : ℤ) : ProfiniteInt) := by
      simp [AffineFactorsSpec.profiniteAffineArgument, profiniteAffineArgument,
        AffineDataSpec.affineArgument, affineArgument, ResidueSpec.diagonal]
    _ = _ := by
      exact (congrArg (fun x : ℤ => (x : ProfiniteInt)) (Int.toNat_of_nonneg hn.le)).symm.trans
        (Int.cast_natCast (R := ProfiniteInt) _)


private theorem finiteArithmeticFactor_nat {k : ℕ} {q₀ : Positive} (forms : AffineForms k)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h : Fin k → Positive → ℂ)
    (w : Fin k → Phase) {Y B : ℕ} (hYB : Y ≤ B)
    (hψ : Function.Periodic ψ (q₀.val : ℤ))
    (n : ℕ) (hn : ∀ j, 0 < affineArgument forms j (n : ℤ)) :
    finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B (n : ProfiniteInt) =
      ψ (n : ℤ) * ∏ j,
        let m : Positive := ⟨(affineArgument forms j (n : ℤ)).toNat,
          Int.pos_iff_toNat_pos.mp (hn j)⟩
        (characterStar (χ j) m.val : ℂ) * (primePart B (h j) m / (largePrimeCentre (w j) Y B : ℂ)) := by
  letI : NeZero q₀.val := ⟨q₀.ne_zero⟩
  have hwt : ψ ((residue q₀.val (n : ProfiniteInt)).val : ℤ) = ψ (n : ℤ) := by
    rw [map_natCast, ZMod.val_natCast]
    rw [Int.natCast_mod]
    let q : ℤ := q₀.val
    change ψ ((n : ℤ) % q) = ψ (n : ℤ)
    have he : (n : ℤ) % q + ((n : ℤ) / q) • q = (n : ℤ) := by
      rw [zsmul_eq_mul]
      exact Int.emod_add_ediv_mul _ _
    exact (hψ.zsmul ((n : ℤ) / q) ((n : ℤ) % q)).symm.trans (congrArg ψ he)
  let m (j : Fin k) : Positive := ⟨(affineArgument forms j (n : ℤ)).toNat,
    Int.pos_iff_toNat_pos.mp (hn j)⟩
  have hL (j : Fin k) : profiniteAffineArgument forms j (n : ProfiniteInt) = (m j).val :=
    profiniteAffineArgument_nat forms j n (hn j)
  have hv (p : Nat.Primes) (j : Fin k) :
      valuation p (profiniteAffineArgument forms j (n : ProfiniteInt)) = (m j).val.factorization p.val :=
    (congrArg (valuation p) (hL j)).trans (ResidueSampling.valuationNatCast p (m j).val)
  have hc (j : Fin k) :
      localCharacter (χ j) (profiniteAffineArgument forms j (n : ProfiniteInt)) =
        characterStar (χ j) (m j).val :=
    (congrArg (localCharacter (χ j)) (hL j)).trans
      (ResidueSampling.characterNatCast (χ j) (m j).pos)
  let s := (primesThrough B).filter (fun p => Y < p.val)
  let a (j : Fin k) := (characterStar (χ j) (m j).val : ℂ) *
    ∏ p ∈ primesThrough Y, h j (affinePrimePower p ((m j).val.factorization p.val))
  let b (p : Nat.Primes) (j : Fin k) := inversePrimeCentre (w j) p *
    h j (affinePrimePower p ((m j).val.factorization p.val))
  have hs : smallFactor (q₀ := q₀) forms ψ χ h Y (n : ProfiniteInt) =
      ψ (n : ℤ) * ∏ j, a j := by
    change ψ ((residue q₀.val (n : ProfiniteInt)).val : ℤ) * _ = _
    rw [hwt]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    change (localCharacter (χ j) (profiniteAffineArgument forms j (n : ProfiniteInt)) : ℂ) *
      (∏ p ∈ primesThrough Y, h j (affinePrimePower p
        (valuation p (profiniteAffineArgument forms j (n : ProfiniteInt))))) = _
    simp only [hc, hv, a]
  have hlarge : largeFactorThrough forms h w Y B (n : ProfiniteInt) = ∏ p ∈ s, ∏ j, b p j := by
    unfold largeFactorThrough
    simp_rw [show ∀ p j, ResidueSpec.valuation p (AffineFactorsSpec.profiniteAffineArgument forms j
      (n : ProfiniteInt)) = (m j).val.factorization p.val from hv]
    rfl
  rw [finiteArithmeticFactor, hs, hlarge, Finset.prod_comm]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change a j * (∏ p ∈ s, b p j) =
    (characterStar (χ j) (m j).val : ℂ) *
      (primePart B (h j) (m j) / (largePrimeCentre (w j) Y B : ℂ))
  rw [primePart_normalized _ _ _ hYB]
  unfold a b
  ring

private def prefixRadialError (B M : ℕ) (u : Positive → ℂ) (m : Positive) : ℝ :=
  ∑ p ∈ (primesThrough M).filter (fun p => B < p.val),
    ‖u (affinePrimePower p (m.val.factorization p.val)) - 1‖

private theorem prefixRadialError_small (u : Positive → ℂ) (hu1 : u 1 = 1)
    (hu : ∀ m, ‖u m‖ ≤ 1)
    (hdir : ∀ p, u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ))
    (hrad : Summable (fun p : Nat.Primes => (1 - (u (affinePrimePower p 1)).re) / (p.val : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ M : Positive,
      (∑ m ∈ Finset.range M.val, prefixRadialError B M.val u ⟨m + 1, Nat.succ_pos _⟩) /
        (M.val : ℝ) < ε := by
  have hs := (affineRadialTail u hu1 hu hdir hrad).1
  have hnonneg (p : Nat.Primes) : 0 ≤ AffineExtractionSpec.affineRadialCost u p :=
    add_nonneg (div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hu _))) (by positivity))
      (by positivity)
  obtain ⟨s, hs⟩ := hs.vanishing (Metric.ball_mem_nhds 0 hε)
  filter_upwards [eventually_ge_atTop (s.sup Subtype.val)] with B hB
  intro M
  let t := (primesThrough M.val).filter (fun p => B < p.val)
  have hdis : Disjoint t s := Finset.disjoint_left.mpr fun p hp hs =>
    (not_lt_of_ge ((Finset.le_sup (f := Subtype.val) hs).trans hB)) (Finset.mem_filter.mp hp).2
  have hsum := hs t hdis
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => hnonneg p)] at hsum
  unfold prefixRadialError
  rw [Finset.sum_comm, Finset.sum_div]
  exact (Finset.sum_le_sum fun p _ => radial_integer_bound u hu1 hu p (hdir p) M).trans_lt hsum


private theorem norm_div_circle_le {x : ℂ} (hx : ‖x‖ ≤ 1) (c : Circle) :
    ‖x / (c : ℂ)‖ ≤ 1 := by simpa only [norm_div, Circle.norm_coe, div_one] using hx

private theorem norm_div_circle_sub_div_circle {x : ℂ} (hx : ‖x‖ ≤ 1) (b c : Circle) :
    ‖x / (b : ℂ) - x / (c : ℂ)‖ ≤ dist (c / b) 1 := by
  have hb := Circle.coe_ne_zero b
  have hc := Circle.coe_ne_zero c
  rw [show x / (b : ℂ) - x / (c : ℂ) = (x / (c : ℂ)) * ((c : ℂ) / (b : ℂ) - 1) by
    field_simp]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_div_circle_le hx c)).trans_eq
    (by change _ = dist ((c / b : Circle) : ℂ) ((1 : Circle) : ℂ)
        rw [dist_eq_norm, Circle.coe_div, Circle.coe_one])

private def readAffine {k : ℕ} (forms : AffineForms k) (j : Fin k) (g : Positive → ℝ)
    (n : ℕ) : ℝ :=
  if hn : 0 < affineArgument forms j (n : ℤ) then
    g ⟨(affineArgument forms j (n : ℤ)).toNat, Int.pos_iff_toNat_pos.mp hn⟩
  else 0

private def errorAt (h : Positive → ℂ) (w : Phase) (Y N B : ℕ) (m : Positive) : ℝ :=
  ‖h m / (largePrimeCentre w Y N : ℂ) - primePart B h m / (largePrimeCentre w Y B : ℂ)‖

private theorem affine_single_prefixError {k : ℕ} (forms : AffineForms k) (j : Fin k)
    (h u : Positive → ℂ) (w : Phase) (Y : ℕ)
    (hh : ∀ m, ‖h m‖ ≤ 1) (hum : IsMultiplicative u) (hu1 : u 1 = 1) (hu : ∀ m, ‖u m‖ ≤ 1)
    (hsplit : ∀ m : Positive, h m = (w m.val : ℂ) * u m)
    (hdir : ∀ p, u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ))
    (hrad : Summable (fun p : Nat.Primes => (1 - (u (affinePrimePower p 1)).re) / (p.val : ℝ)))
    (hw : AdmissiblePhase w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 N, readAffine forms j (errorAt h w Y N B) n) / (N : ℝ) < ε := by
  obtain ⟨D, hD⟩ := affine_prefix_bound forms j
  have hd : (0 : ℝ) < D.val := by exact_mod_cast D.pos
  let δ := ε / (3 * (D.val : ℝ))
  have hδ : 0 < δ := by positivity
  have hco : Tendsto (fun N : ℕ => D.val * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun m hm =>
      hm.trans (by simpa using Nat.mul_le_mul_right m D.pos)⟩
  have hcentre := largePrimeCentreUniform w hw Y (D.val + 1) (by linarith) (ε / 3) (by positivity)
  filter_upwards [eventually_small_mean hw hδ, prefixRadialError_small u hu1 hu hdir hrad hδ,
    eventually_ge_atTop Y] with B hθ hU hYB
  filter_upwards [hco.eventually hθ, hcentre, eventually_ge_atTop (max 1 (max Y B))]
    with N hθN hCN hNB
  have hn : 0 < N := by omega
  let Np : Positive := ⟨N, hn⟩
  let M : Positive := D * Np
  have hNM : N ≤ M.val := by
    change N ≤ D.val * N
    simpa using Nat.mul_le_mul_right N D.pos
  have hMN : (M.val : ℝ) ≤ (D.val + 1) * (N : ℝ) := by
    change ((D.val * N : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith
  have hrot : dist (largePrimeCentre w Y M.val / largePrimeCentre w Y N) 1 < ε / 3 :=
    hCN M.val hNM hMN
  let g := errorAt h w Y M.val B
  let A (m : ℕ) := |CentredLocalSpec.integerCentred (principalAngle w) M.val (m + 1 : ℕ) -
    CentredLocalSpec.integerTruncation (principalAngle w) B (m + 1 : ℕ)|
  let U (m : ℕ) := prefixRadialError B M.val u ⟨m + 1, Nat.succ_pos _⟩
  have hmean : (∑ m ∈ Finset.range M.val, g ⟨m + 1, Nat.succ_pos _⟩) / (M.val : ℝ) < 2 * δ := by
    have hθ' : (∑ m ∈ Finset.range M.val, A m) / (M.val : ℝ) < δ := by
      rw [ShiftLimits.ValuationCostSpec.average, prefix_sum_eq_range] at hθN
      exact hθN
    have hU' : (∑ m ∈ Finset.range M.val, U m) / (M.val : ℝ) < δ := hU M
    calc
      _ ≤ (∑ m ∈ Finset.range M.val, (A m + U m)) / (M.val : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum fun m hm => singleArithmeticError h u w hum hu1 hu hsplit
          ⟨m + 1, Nat.succ_pos _⟩ (by omega) hYB (by omega)
          (by simpa [Nat.succ_le_iff] using Finset.mem_range.mp hm)
      _ < _ := by rw [Finset.sum_add_distrib, add_div]; linarith
  have hread (n : ℕ) : readAffine forms j (errorAt h w Y N B) n ≤
      readAffine forms j g n + ε / 3 := by
    unfold readAffine
    split_ifs with hp
    · let m : Positive := ⟨(affineArgument forms j (n : ℤ)).toNat, Int.pos_iff_toNat_pos.mp hp⟩
      change errorAt h w Y N B m ≤ g m + ε / 3
      have ht := dist_triangle (h m / (largePrimeCentre w Y N : ℂ))
        (h m / (largePrimeCentre w Y M.val : ℂ))
        (primePart B h m / (largePrimeCentre w Y B : ℂ))
      simp only [dist_eq_norm] at ht
      have hr := (norm_div_circle_sub_div_circle (hh m) _ _).trans hrot.le
      exact ht.trans ((add_le_add hr le_rfl).trans_eq (add_comm _ _))
    · linarith
  have hbound := hD Np g (fun _ => norm_nonneg _)
  change (∑ n ∈ Finset.range N, readAffine forms j g (n + 1)) / (N : ℝ) ≤ _ at hbound
  rw [← prefix_sum_eq_range] at hbound
  calc
    _ ≤ (∑ n ∈ Finset.Icc 1 N, (readAffine forms j g n + ε / 3)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hread n) (by positivity)
    _ = (∑ n ∈ Finset.Icc 1 N, readAffine forms j g n) / (N : ℝ) + ε / 3 := by
      rw [Finset.sum_add_distrib, add_div, Finset.sum_const]
      simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    _ < ε := by
      have hmul := mul_lt_mul_of_pos_left hmean hd
      have he : (D.val : ℝ) * (2 * δ) = 2 * ε / 3 := by dsimp [δ]; field_simp
      change _ ≤ (D.val : ℝ) * _ at hbound
      linarith


private def prefixMean (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, g n) / (N : ℝ)

private theorem prefixMean_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Finset.Icc 1 N, f n ≤ g n) :
    prefixMean N f ≤ prefixMean N g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

private theorem prefixMean_add (N : ℕ) (f g : ℕ → ℝ) :
    prefixMean N (fun n => f n + g n) = prefixMean N f + prefixMean N g := by
  unfold prefixMean
  rw [Finset.sum_add_distrib, add_div]

private theorem prefixMean_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    prefixMean N (fun n => ∑ j ∈ s, f j n) = ∑ j ∈ s, prefixMean N (f j) := by
  unfold prefixMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem affine_prefixError {k : ℕ} {q₀ : Positive} (forms : AffineForms k)
    (ψ : ℤ → ℂ) (χ : Fin k → ModelCharacter) (h u : Fin k → Positive → ℂ)
    (w : Fin k → Phase) (Y : ℕ)
    (hψp : Function.Periodic ψ (q₀.val : ℤ)) (hψ : ∀ n, ‖ψ n‖ ≤ 1)
    (hh : ∀ j m, ‖h j m‖ ≤ 1) (hum : ∀ j, IsMultiplicative (u j))
    (hu1 : ∀ j, u j 1 = 1) (hu : ∀ j m, ‖u j m‖ ≤ 1)
    (hsplit : ∀ j (m : Positive), h j m = (w j m.val : ℂ) * u j m)
    (hdir : ∀ j p, u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ))
    (hrad : ∀ j, Summable (fun p : Nat.Primes => (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ)))
    (hw : ∀ j, AdmissiblePhase (w j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop, prefixMean N (fun n =>
      ‖centredArithmeticFactor forms ψ χ h w Y N n -
        finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B (n : ProfiniteInt)‖) < ε := by
  let T := Finset.univ.sup (fun j : Fin k => (forms.intercept j).natAbs)
  let δ := ε / (2 * (k + 1 : ℕ))
  have hδ : 0 < δ := by positivity
  have hs (j : Fin k) := affine_single_prefixError forms j (h j) (u j) (w j) Y
    (hh j) (hum j) (hu1 j) (hu j) (hsplit j) (hdir j) (hrad j) (hw j) hδ
  have hT : Tendsto (fun N : ℕ => (T : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.mpr hs, eventually_ge_atTop Y] with B hB hYB
  filter_upwards [eventually_all.mpr hB, hT.eventually_lt_const (show 0 < ε / 2 by positivity)] with N hN hTN
  let e (j : Fin k) := readAffine forms j (errorAt (h j) (w j) Y N B)
  let bad (n : ℕ) : ℝ := if n ≤ T then 1 else 0
  have hb (n : ℕ) :
      ‖centredArithmeticFactor forms ψ χ h w Y N n -
        finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B (n : ProfiniteInt)‖ ≤
        (∑ j, e j n) + bad n := by
    by_cases hn : ∀ j, 0 < affineArgument forms j (n : ℤ)
    · rw [centredArithmeticFactor, dite_eq_left hn,
        finiteArithmeticFactor_nat forms ψ χ h w hYB hψp n hn]
      let m (j : Fin k) : Positive := ⟨(affineArgument forms j (n : ℤ)).toNat,
        Int.pos_iff_toNat_pos.mp (hn j)⟩
      let c (j : Fin k) : ℂ := characterStar (χ j) (m j).val
      let a (j : Fin k) := (c j * h j (m j)) / (largePrimeCentre (w j) Y N : ℂ)
      let b (j : Fin k) := c j * (primePart B (h j) (m j) / (largePrimeCentre (w j) Y B : ℂ))
      have hc (j : Fin k) : ‖c j‖ = 1 := Circle.norm_coe _
      have ha (j : Fin k) : ‖a j‖ ≤ 1 := by
        change ‖(c j * h j (m j)) / (largePrimeCentre (w j) Y N : ℂ)‖ ≤ 1
        rw [mul_div_assoc, norm_mul, hc, one_mul]
        exact norm_div_circle_le (hh j _) _
      have hb' (j : Fin k) : ‖b j‖ ≤ 1 := by
        rw [show b j = _ from rfl, norm_mul, hc, one_mul]
        exact norm_div_circle_le (norm_finsetProd_le_one (fun _ _ => hh j _)) _
      have he (j : Fin k) : ‖a j - b j‖ = e j n := by
        change ‖(c j * h j (m j)) / (largePrimeCentre (w j) Y N : ℂ) - c j * _‖ = _
        rw [mul_div_assoc, ← mul_sub, norm_mul, hc, one_mul]
        unfold e readAffine
        rw [dite_eq_left (hn j)]
        rfl
      change ‖ψ (n : ℤ) * (∏ j, a j) - ψ (n : ℤ) * (∏ j, b j)‖ ≤ _
      rw [← mul_sub, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hψ _)).trans
      apply (norm_prod_difference _ _ _ (fun j _ => ha j) (fun j _ => hb' j)).trans
      simp only [he]
      exact le_add_of_nonneg_right (by dsimp [bad]; split <;> positivity)
    · have ht : n ≤ T := by
        by_contra hnt
        apply hn
        intro j
        have hTj : (forms.intercept j).natAbs < n :=
          (Finset.le_sup (f := fun j : Fin k => (forms.intercept j).natAbs)
            (Finset.mem_univ j)).trans_lt (lt_of_not_ge hnt)
        have ha : (1 : ℤ) ≤ (forms.slope j).val := by exact_mod_cast (forms.slope j).pos
        have hprod := mul_le_mul_of_nonneg_right ha (show (0 : ℤ) ≤ n by positivity)
        have hj : -(↑(forms.intercept j).natAbs : ℤ) ≤ forms.intercept j := by omega
        change 0 < ((forms.slope j).val : ℤ) * (n : ℤ) + forms.intercept j
        exact lt_of_lt_of_le (show (0 : ℤ) < (n : ℤ) - (forms.intercept j).natAbs by omega)
          (by linarith)
      rw [centredArithmeticFactor, dite_eq_right hn, zero_sub, norm_neg, show bad n = 1 from ite_eq_left ht]
      exact (finiteArithmeticFactor_bound forms ψ χ h w Y B hψ hh _).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => by
          unfold e readAffine
          split
          · exact norm_nonneg _
          · exact le_rfl))
  have hbad : prefixMean N bad ≤ (T : ℝ) / (N : ℝ) := by
    unfold prefixMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hfilter : ((Finset.Icc 1 N).filter (fun n => n ≤ T)) ⊆ Finset.Icc 1 T := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
        (Finset.mem_filter.mp hn).2⟩
    change (∑ n ∈ Finset.Icc 1 N, if n ≤ T then (1 : ℝ) else 0) ≤ _
    rw [← Finset.sum_filter]
    simpa using (Finset.sum_le_sum_of_subset_of_nonneg hfilter
      (f := fun _ => (1 : ℝ)) fun _ _ _ => zero_le_one)
  apply (prefixMean_mono fun n _ => hb n).trans_lt
  rw [prefixMean_add, prefixMean_sum]
  have he : (∑ j, prefixMean N (e j)) ≤ k * δ := by
    calc
      _ ≤ ∑ _j : Fin k, δ := Finset.sum_le_sum (fun j _ => (show prefixMean N (e j) < δ from hN j).le)
      _ = _ := by simp
  have hδε : (k : ℝ) * δ ≤ ε / 2 := by
    dsimp [δ]
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith


private theorem lpOne_norm (f : Lp ℂ 1 residueHaar) :
    ‖f‖ = ∫ z, ‖f z‖ ∂residueHaar := by
  rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]

private theorem limit_from_prefixApproximation (A : ℕ → ℕ → ℂ)
    (T : ℕ → ProfiniteInt → ℂ)
    (hm : ∀ B, Measurable (T B)) (hb : ∀ B z, ‖T B z‖ ≤ 1)
    (hc : ∀ B, ∀ᵐ z ∂residueHaar, ContinuousAt (T B) z)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      prefixMean N (fun n => ‖A N n - T B (n : ProfiniteInt)‖) < ε) :
    ∃ F : ProfiniteInt → ℂ, Measurable F ∧ (∀ z, ‖F z‖ ≤ 1) ∧
      Tendsto (fun B : ℕ => ∫ z, ‖T B z - F z‖ ∂residueHaar) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  have hL (B : ℕ) : MemLp (T B) 1 residueHaar := memLp_one_iff_integrable.mpr
    ((integrable_const (1 : ℝ)).mono' (hm B).aestronglyMeasurable (ae_of_all _ (hb B)))
  let L (B : ℕ) : Lp ℂ 1 residueHaar := (hL B).toLp (T B)
  have hnorm (B C : ℕ) : dist (L B) (L C) = ∫ z, ‖T B z - T C z‖ ∂residueHaar := by
    rw [dist_eq_norm, lpOne_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (L B) (L C), (hL B).coeFn_toLp, (hL C).coeFn_toLp] with z hz hzB hzC
    change (L B - L C) z = L B z - L C z at hz
    rw [hz]
    exact congrArg norm (congrArg₂ (· - ·) hzB hzC)
  have hC : CauchySeq L := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (ha (ε / 3) (by positivity))
    refine ⟨B₀, fun B hB C hC => ?_⟩
    rw [hnorm]
    let d (z : ProfiniteInt) := ‖T B z - T C z‖
    have hdm : Measurable d := ((hm B).sub (hm C)).norm
    have hdc : ∀ᵐ z ∂residueHaar, ContinuousAt d z := by
      filter_upwards [hc B, hc C] with z hb hc
      exact (hb.sub hc).norm
    have hdb (z : ProfiniteInt) : 0 ≤ d z ∧ d z ≤ 2 :=
      ⟨norm_nonneg _, (norm_sub_le _ _).trans (by linarith [hb B z, hb C z])⟩
    apply lt_of_le_of_lt (le_of_tendsto (empirical_residueIntegral d hdm hdb hdc) ?_)
      (show 2 * ε / 3 < ε by linarith)
    filter_upwards [hB₀ B hB, hB₀ C hC] with N hNB hNC
    have htri := prefixMean_mono (N := N) (f := fun n => d (n : ProfiniteInt))
      (g := fun n => ‖A N n - T B (n : ProfiniteInt)‖ + ‖A N n - T C (n : ProfiniteInt)‖)
      (fun n _ => by
        have h := dist_triangle (T B (n : ProfiniteInt)) (A N n) (T C (n : ProfiniteInt))
        simp only [dist_eq_norm] at h
        rw [norm_sub_rev (T B (n : ProfiniteInt)) (A N n)] at h
        exact h)
    rw [prefixMean_add] at htri
    change prefixMean N (fun n => d (n : ProfiniteInt)) ≤ _
    linarith
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hL₀).exists_seq_tendsto_ae
  have h₀ : ∀ᵐ z ∂residueHaar, ‖L₀ z‖ ≤ 1 := by
    have he : ∀ᵐ z ∂residueHaar, ∀ i, L (φ i) z = T (φ i) z :=
      ae_all_iff.mpr (fun i => (hL (φ i)).coeFn_toLp)
    filter_upwards [he, hφ] with z hz hz'
    exact le_of_tendsto hz'.norm (Eventually.of_forall fun i => by rw [hz i]; exact hb _ _)
  have hmem := Lp.aestronglyMeasurable L₀
  let F₀ := hmem.mk L₀
  have hm₀ : Measurable F₀ := hmem.stronglyMeasurable_mk.measurable
  let F (z : ProfiniteInt) := if ‖F₀ z‖ ≤ 1 then F₀ z else 0
  have hmF : Measurable F :=
    hm₀.piecewise (measurableSet_le hm₀.norm measurable_const) measurable_const
  have hFe : ∀ᵐ z ∂residueHaar, L₀ z = F z := by
    filter_upwards [hmem.ae_eq_mk, h₀] with z he hz
    change L₀ z = F₀ z at he
    simp [F, ← he, hz]
  refine ⟨F, hmF, fun z => by dsimp [F]; split_ifs <;> simp_all, ?_⟩
  have ht := tendsto_iff_dist_tendsto_zero.mp hL₀
  apply ht.congr
  intro B
  rw [dist_eq_norm, lpOne_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (L B) L₀, (hL B).coeFn_toLp, hFe] with z hz hB hF
  change (L B - L₀) z = L B z - L₀ z at hz
  rw [hz]
  exact congrArg norm (congrArg₂ (· - ·) hB hF)

theorem affineLocalApproximation : affineLocalApproximationStatement := by
  intro k K Y q₀ C forms hY ψ χ h u w hψp hψ hχ _ hh1 hh hum hu1 hu hsplit hdir hrad hw
  let T := fun B => finiteArithmeticFactor (q₀ := q₀) forms ψ χ h w Y B
  let A := fun N => centredArithmeticFactor forms ψ χ h w Y N
  have hm (B : ℕ) := finiteArithmeticFactor_measurable (q₀ := q₀) forms ψ χ h w Y B
  have hc (B : ℕ) := finiteArithmeticFactor_continuousAt (q₀ := q₀) forms ψ χ h w Y B
  have hb (B : ℕ) := finiteArithmeticFactor_bound (q₀ := q₀) forms ψ χ h w Y B hψ hh
  have ha (ε : ℝ) (hε : 0 < ε) :=
    affine_prefixError forms ψ χ h u w Y hψp hψ hh hum hu1 hu hsplit hdir hrad hw hε
  obtain ⟨F, hmF, hbF, hFt⟩ := limit_from_prefixApproximation A T hm hb hc ha
  refine ⟨F, hmF, hbF, hFt, ?_, ?_⟩
  · apply tendsto_nhds_unique _ (finiteHaarLimit forms hY ψ χ h u w hχ hh1 hh hu1 hu hsplit hdir hrad hw)
    let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
    have intT (B : ℕ) : Integrable (T B) residueHaar :=
      (integrable_const (1 : ℝ)).mono' (hm B).aestronglyMeasurable (ae_of_all _ (hb B))
    have intF : Integrable F residueHaar :=
      (integrable_const (1 : ℝ)).mono' hmF.aestronglyMeasurable (ae_of_all _ hbF)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hFt.eventually_lt_const hε] with B hB
    change dist (∫ z, T B z ∂residueHaar) (∫ z, F z ∂residueHaar) < ε
    rw [dist_eq_norm, ← integral_sub (intT B) intF]
    exact (norm_integral_le_integral_norm _).trans_lt hB
  · intro ε hε
    let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
    obtain ⟨B, hB, haB⟩ := ((hFt.eventually_lt_const (show 0 < ε / 2 by positivity)).and
      (ha (ε / 2) (by positivity))).exists
    obtain ⟨q, G, hG, hHaar, hNat⟩ := finiteArithmeticResidueApproximation (q₀ := q₀)
      forms ψ χ h w Y B hψ hh (ε / 2) (by positivity)
    let G' (z : ProfiniteInt) := G (residue q.val z)
    have hmG : Measurable G' := (measurable_of_countable G).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue q.val).measurable
    refine ⟨q, G, hG, ?_, ?_⟩
    · have hint (g : ProfiniteInt → ℂ) (hg : Measurable g) (hgb : ∀ z, ‖g z‖ ≤ 1) :
          Integrable (fun z => ‖T B z - g z‖) residueHaar :=
        (integrable_const (2 : ℝ)).mono' ((hm B).sub hg).norm.aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans (by linarith [hb B z, hgb z]))
      have hInt₁ := hint F hmF hbF
      have hInt₂ := hint G' hmG (fun z => hG (residue q.val z))
      have hInt : Integrable (fun z => ‖T B z - F z‖ + ‖T B z - G' z‖) residueHaar :=
        hInt₁.add hInt₂
      have hTri := integral_mono_of_nonneg
        (ae_of_all _ fun z => norm_nonneg (F z - G' z)) hInt
        (ae_of_all _ fun z => by
          have h := dist_triangle (F z) (T B z) (G' z)
          rw [dist_comm (F z) (T B z)] at h
          simpa only [dist_eq_norm] using h)
      rw [integral_add hInt₁ hInt₂] at hTri
      exact hTri.trans_lt (by
        change (∫ z, ‖T B z - F z‖ ∂residueHaar) + (∫ z, ‖T B z - G' z‖ ∂residueHaar) < ε
        linarith [hB, hHaar])
    · filter_upwards [haB, hNat] with N haN hGN
      have htri := prefixMean_mono (N := N) (f := fun n => ‖A N n - G (n : ZMod q.val)‖)
        (g := fun n => ‖A N n - T B (n : ProfiniteInt)‖ + ‖T B (n : ProfiniteInt) - G (n : ZMod q.val)‖)
        (fun n _ => by
          have h := dist_triangle (A N n) (T B (n : ProfiniteInt)) (G (n : ZMod q.val))
          simpa only [dist_eq_norm] using h)
      rw [prefixMean_add] at htri
      have haN' : prefixMean N (fun n => ‖A N n - T B (n : ProfiniteInt)‖) < ε / 2 := haN
      have hGN' : prefixMean N (fun n => ‖T B (n : ProfiniteInt) - G (n : ZMod q.val)‖) < ε / 2 := hGN
      exact htri.trans_lt (by linarith)


/-- Sampling on the multiples of a fixed positive integer is exactly a
prefix sample after dividing by that integer. -/
theorem sumOnMultiples : sumOnMultiplesStatement := by
  intro E _ D N f
  symm
  refine Finset.sum_bij' (fun n _ => D.val * n) (fun m _ => m / D.val) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos D.pos h₁, Nat.mul_le_mul_left _ h₂⟩, dvd_mul_right _ _⟩
  · intro m hm
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hr
    refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_of_le_mul (by simpa [mul_comm] using hm₂)⟩
    have he := Nat.div_mul_cancel hd
    by_contra h
    have hzero : m / D.val = 0 := Nat.eq_zero_of_not_pos h
    rw [hzero, zero_mul] at he
    omega
  · intro n hn
    exact Nat.mul_div_cancel_left n D.pos
  · intro m hm
    simpa [mul_comm] using Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
  · intro n hn
    rw [Nat.mul_div_cancel_left _ D.pos]

end
end ComplexShiftLimits.AffineLocal
