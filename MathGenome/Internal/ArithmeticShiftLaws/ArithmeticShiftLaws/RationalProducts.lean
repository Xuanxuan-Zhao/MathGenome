import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalProducts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VectorRecovery
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws
import Mathlib.MeasureTheory.Constructions.Cylinders
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineIndependence
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ExtendedOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RotatedProduct
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.RationalProducts

open CoreSpec ResidueSpecs PartialDilationsSpec RetainedModuleSpec ScaleReadingsSpec
open ExtendedOrbitSpec RotatedScaleSpec ScaleEquationSpec RationalProductsSpec

noncomputable section

set_option synthInstance.maxSize 2048

private theorem multiplier_mul_den {q : ℕ+} {s : ℚ} (hs : s.den ∣ q.val) :
    primitiveMultiplier q s * s.den = q.val :=
  Nat.div_mul_cancel hs

private theorem multiplier_pos {q : ℕ+} {s : ℚ} (hs : s.den ∣ q.val) :
    0 < primitiveMultiplier q s :=
  Nat.div_pos (Nat.le_of_dvd q.pos hs) s.den_pos

private theorem primitiveArgument_mul {q : ℕ+} {s : ℚ} (hs : s.den ∣ q.val) (n : ℤ) :
    (q.val : ℤ) * n + integerSite q s =
      (primitiveMultiplier q s : ℤ) * primitiveArgument s n := by
  have h : (primitiveMultiplier q s : ℤ) * (s.den : ℤ) = (q.val : ℤ) := by
    exact_mod_cast multiplier_mul_den hs
  change (q.val : ℤ) * n + (primitiveMultiplier q s : ℤ) * s.num =
    (primitiveMultiplier q s : ℤ) * ((s.den : ℤ) * n + s.num)
  rw [mul_add, ← mul_assoc, h]

private theorem integerSite_cast {q : ℕ+} {s : ℚ} (hs : s.den ∣ q.val) :
    (integerSite q s : ℚ) = (q.val : ℚ) * s := by
  have h : (primitiveMultiplier q s : ℚ) * (s.den : ℚ) = (q.val : ℚ) := by
    exact_mod_cast multiplier_mul_den hs
  have hd : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  calc
    (integerSite q s : ℚ) = (primitiveMultiplier q s : ℚ) * (s.num : ℚ) := by
      simp [integerSite]
    _ = (q.val : ℚ) * ((s.num : ℚ) / s.den) := by rw [← h]; field_simp
    _ = (q.val : ℚ) * s := by rw [Rat.num_div_den]

theorem primitiveSites_conditional : primitiveSitesStatement := by
  intro q S hq
  constructor
  · intro s t hst
    apply Subtype.ext
    have h := congrArg (fun i : ℤ => (i : ℚ)) hst
    rw [integerSite_cast (hq s s.property), integerSite_cast (hq t t.property)] at h
    exact mul_left_cancel₀ (by exact_mod_cast q.ne_zero) h
  · intro s hs
    have hd : (primitiveMultiplier q s : ℝ) * (s.den : ℝ) = (q.val : ℝ) := by
      exact_mod_cast multiplier_mul_den (hq s hs)
    refine ⟨multiplier_pos (hq s hs), primitiveArgument_mul (hq s hs), fun u => ?_⟩
    change (q.val : ℝ) * u = (primitiveMultiplier q s : ℝ) * ((s.den : ℝ) * u)
    rw [← mul_assoc, hd]

theorem primitiveRotation_conditional : primitiveRotationStatement := by
  intro q s hs n t hn
  have hm : (0 : ℤ) < (primitiveMultiplier q s : ℤ) := by
    exact_mod_cast multiplier_pos hs
  rw [primitiveArgument_mul hs]
  rw [BackgroundSpec.frequencyPhase, ite_eq_left hn, BackgroundSpec.frequencyPhase,
    ite_eq_left (mul_pos hm hn)]
  have h₁ : (primitiveMultiplier q s : ℝ) ≠ 0 := by
    exact_mod_cast (multiplier_pos hs).ne'
  have h₂ : (primitiveArgument s n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Int.cast_mul, Int.cast_natCast, Real.log_mul h₁ h₂, mul_add, Circle.exp_add]
  change _ = (Circle.exp (t * Real.log (primitiveMultiplier q s : ℝ)))⁻¹ * _
  rw [inv_mul_cancel_left]


open scoped BigOperators in
private theorem commonDenominator (S : Finset ℚ) :
    ∃ q : ℕ+, ∀ s ∈ S, s.den ∣ q.val := by
  classical
  refine ⟨⟨∏ s ∈ S, s.den, Finset.prod_pos fun s _ => s.den_pos⟩, ?_⟩
  exact fun s hs => Finset.dvd_prod_of_mem Rat.den hs

private theorem positivePrimitiveArgument (S : Finset ℚ) :
    ∃ K : ℕ, ∀ n : ℕ, K < n → ∀ s ∈ S, 0 < primitiveArgument s n := by
  classical
  refine ⟨S.sup (fun s => s.num.natAbs), ?_⟩
  intro n hn s hs
  have hbound : s.num.natAbs < n := (Finset.le_sup (f := fun s : ℚ => s.num.natAbs) hs).trans_lt hn
  have hcast : (s.num.natAbs : ℤ) < n := by exact_mod_cast hbound
  have hpos : (1 : ℤ) ≤ (s.den : ℤ) := by exact_mod_cast s.den_pos
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
  have hm : (n : ℤ) ≤ (s.den : ℤ) * (n : ℤ) := by
    simpa using mul_le_mul_of_nonneg_right hpos hn0
  change 0 < (s.den : ℤ) * (n : ℤ) + s.num
  have hb : -(s.num.natAbs : ℤ) ≤ s.num := by
    obtain h | h := Int.natAbs_eq s.num <;> omega
  omega

private theorem globalPrimitiveBase {q : ℕ+} {s : ℚ}
    (hs : s.den ∣ q.val) (x : Space) :
    (translateValue (integerSite q s) ((q.val : profiniteIntValue) * x.1), (q.val : ℝ) * x.2) =
      ((primitiveMultiplier q s : profiniteIntValue) * (localPrimitiveBase s x).1,
        (primitiveMultiplier q s : ℝ) * (localPrimitiveBase s x).2) := by
  have hN := multiplier_mul_den hs
  have hz : (primitiveMultiplier q s : profiniteIntValue) * (s.den : profiniteIntValue) =
      (q.val : profiniteIntValue) := by
    rw [← Nat.cast_mul, hN]
  have hu : (primitiveMultiplier q s : ℝ) * (s.den : ℝ) = (q.val : ℝ) := by exact_mod_cast hN
  refine Prod.ext ?_ ?_
  · change (q.val : profiniteIntValue) * x.1 + ((integerSite q s : ℤ) : profiniteIntValue) =
      (primitiveMultiplier q s : profiniteIntValue) *
        (s.den • x.1 + (s.num : profiniteIntValue))
    rw [nsmul_eq_mul, mul_add, ← mul_assoc, hz]
    simp only [integerSite, Int.cast_mul, Int.cast_natCast]
  · change (q.val : ℝ) * x.2 = (primitiveMultiplier q s : ℝ) * ((s.den : ℝ) * x.2)
    rw [← mul_assoc, hu]

private theorem primitiveBase_dilate {q : ℕ+} {s : ℚ}
    (hs : s.den ∣ q.val) [NeZero (primitiveMultiplier q s)] (x : Space) :
    dilation 1 (primitiveMultiplier q s)
      (translateValue (integerSite q s) ((q.val : profiniteIntValue) * x.1), (q.val : ℝ) * x.2) =
        localPrimitiveBase s x := by
  classical
  rw [globalPrimitiveBase hs]
  let d := primitiveMultiplier q s
  let z := (localPrimitiveBase s x).1
  let u := (localPrimitiveBase s x).2
  have hz : dividesValue d ((d : profiniteIntValue) * z) := by
    change residueValue d ((d : profiniteIntValue) * z) = 0
    rw [map_mul, map_natCast]
    simp
  have hdiv : ResidueQuotientSpec.divide d ⟨(d : profiniteIntValue) * z, hz⟩ = z := by
    apply (OrdinaryV89.ApDivision.image d).2.1
    exact ResidueQuotient.divideMul d _
  change (if h : dividesValue d ((d : profiniteIntValue) * z) then
      ResidueQuotientSpec.rescale 1 d ⟨_, h⟩ else 0, ratio 1 d * ((d : ℝ) * u)) = (z, u)
  rw [dite_eq_left hz]
  refine Prod.ext ?_ ?_
  · simp [ResidueQuotientSpec.rescale, hdiv]
  · simp only [PartialDilationsSpec.ratio, Nat.cast_one]
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    field_simp

open private probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

section Extraction

universe u v

variable {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
variable {V : ℕ → A} {m r : ℕ}

private def centreVector (x : RationalSample D G m r) : Space × Coordinates m r :=
  (x.1, (x.2 0).2.2.1)

private theorem centreVector_continuous :
    Continuous (centreVector : RationalSample D G m r → Space × Coordinates m r) :=
  continuous_fst.prodMk (((continuous_apply 0).comp continuous_snd).snd.snd.fst)

private theorem map_centreVector (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (q : ℕ+) (i : ℕ) :
    (rationalEmpirical b N L t q i).map centreVector =
      enlargedEmpirical N (rotatedRow b L t) q i := by
  let M := enlargedCutoffNat (N i) q
  have hp : ∀ᵐ n ∂(uniformPrefix M.val M.pos : Measure ℕ), 0 < n := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 M.val), _
    exact (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _).mono fun _ hn => hn.1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rationalEmpirical, enlargedEmpirical, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map centreVector_continuous.measurable (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [hp] with n hn
  have harg : primitiveArgument 0 (n : ℤ) = n := by
    change ((0 : ℚ).den : ℤ) * (n : ℤ) + (0 : ℚ).num = _
    simp
  simp [centreVector, primitiveRow, harg, CoreSpec.signedExtension,
    hn.ne']

private theorem extract_rational_limits
    (extract : simultaneousExtractionStatement.{u,0})
    (hV : IsMultiplicative V) (Q : Finset ℕ) (hQ : StableSpanSpec.IsStablePrimeSet V Q)
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q)
    (hG : IsMultiplicative G)
    (hred : ∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n)
    (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (χ : Nat.Primes → Torus D G) (hN : IsCutoffSequence fun i => (N i : ℕ))
    (htight : PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)))
    (hχ : ∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p))) :
    ∃ (φ : ℕ → ℕ) (μ : ℕ+ → ProbabilityMeasure (RationalSample D G m r)),
      StrictMono φ ∧ (∀ q, Tendsto (rationalEmpirical b N L t q ∘ φ) atTop (𝓝 (μ q))) ∧
      ∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t (φ i) p) atTop (𝓝 (χ p)) := by
  obtain ⟨φ, μ, hφ, hμ, hprime⟩ := extract V hV Q hQ W hW D G hG hred b N L t χ hN
    htight hχ (fun _ _ => (0 : Fin 1)) (fun _ => IsTightMeasureSet.of_compactSpace)
  let project : Space × ((ℚ → PrimitiveData D G m r) × Fin 1) → RationalSample D G m r :=
    fun x => (x.1, x.2.1)
  have hp : Continuous project := continuous_fst.prodMk continuous_snd.fst
  refine ⟨φ, fun q => (μ q).map project, hφ, fun q => ?_, hprime⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hμ q) hp
  convert h using 1
  funext i
  exact (probability_map_comp _ (measurable_of_countable (f := fun (n : ℕ) =>
    (((n : profiniteIntValue), (n : ℝ) / (N (φ i) : ℕ)),
      (primitiveRow b L t (φ i) n, (0 : Fin 1))))) hp.measurable).symm

open private prefixRestrict_dvd scaledRestriction_tendsto from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineIndependence

open Set in
private theorem conditionAtMultiple {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (q : ℕ+) (N : ℕ → ℕ+) (f : ℕ → ℕ → E)
    (S : Set E) (hS : IsClopen S)
    (hclass : ∀ i n, f i n ∈ S ↔ q.val ∣ n)
    (μ : ProbabilityMeasure E)
    (hlim : Tendsto (fun i => (ShiftLimits.ProcessSpec.uniformPrefix (q * N i)).map (f i))
      atTop (𝓝 μ)) :
    ∃ μS : ProbabilityMeasure E,
      (μS : Measure E) = (q.val : ℝ≥0∞) • (μ : Measure E).restrict S ∧
      Tendsto (fun i => (ShiftLimits.ProcessSpec.uniformPrefix (N i)).map
        (fun n => f i (q.val * n))) atTop (𝓝 μS) := by
  let P i := (ShiftLimits.ProcessSpec.uniformPrefix (q * N i)).map (f i)
  let R i := (ShiftLimits.ProcessSpec.uniformPrefix (N i)).map (fun n => f i (q.val * n))
  have hpre i : (f i) ⁻¹' S = {n | q.val ∣ n} := Set.ext (hclass i)
  have he i : (R i : Measure E) = (q.val : ℝ≥0∞) • (P i : Measure E).restrict S := by
    simp only [P, R, ProbabilityMeasure.toMeasure_map]
    rw [Measure.restrict_map (measurable_of_countable _) hS.1.measurableSet,
      ← Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      hpre, prefixRestrict_dvd,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  let c : ℝ≥0∞ := q.val
  have hc₀ : c ≠ 0 := by
    change (q.val : ℝ≥0∞) ≠ 0
    exact_mod_cast q.ne_zero
  have hc_top : c ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmass i : c * (P i : Measure E) S = 1 := by
    have h := congrArg (fun ν : Measure E => ν Set.univ) (he i)
    simpa only [measure_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] using h.symm
  have hconst i : (P i : Measure E) S = c⁻¹ := by
    calc
      _ = (c⁻¹ * c) * (P i : Measure E) S := by rw [ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]
      _ = c⁻¹ := by rw [mul_assoc, hmass, mul_one]
  have hSnull : (μ : Measure E) (frontier S) = 0 := by simp [hS]
  have hslim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hSnull
  have hsmass : (μ : Measure E) S = c⁻¹ := by
    change Tendsto (fun i => (P i : Measure E) S) atTop _ at hslim
    simp_rw [hconst] at hslim
    exact tendsto_nhds_unique hslim tendsto_const_nhds
  let μS : ProbabilityMeasure E := ⟨c • (μ : Measure E).restrict S, by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hsmass,
      ENNReal.mul_inv_cancel hc₀ hc_top]⟩
  exact ⟨μS, rfl, scaledRestriction_tendsto hlim hS.1.measurableSet
    (by simp [hS.2.interior_eq]) c hc_top he rfl⟩

private theorem ae_map_of_continuous {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {f : X → Y} (hf : Continuous f) {P : Y → Prop}
    (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  obtain ⟨A, hA, hmA, hgood⟩ := h.exists_measurable_mem
  rw [ae_iff]
  by_contra hn
  obtain ⟨K, hKA, hKc, hK⟩ := hmA.exists_isCompact_sdiff_lt (measure_ne_top μ A) hn
  have him : IsCompact (f '' K) := hKc.image hf
  have hsubset : {y | ¬P y} ⊆ (f '' K)ᶜ := by
    rintro _ hb ⟨x, hx, rfl⟩
    exact hb (hgood x (hKA hx))
  have hAae : ∀ᵐ x ∂μ, x ∈ A := hA
  have hcomp : μ Kᶜ = μ (A \ K) := measure_congr (hAae.mono fun x hx => by simp [hx])
  have hbound := calc
    μ.map f {y | ¬P y} ≤ μ.map f (f '' K)ᶜ := measure_mono hsubset
    _ = μ (f ⁻¹' (f '' K)ᶜ) := Measure.map_apply hf.measurable him.isClosed.measurableSet.compl
    _ ≤ μ Kᶜ := measure_mono (by
      intro x hx hxK
      exact hx ⟨x, hxK, rfl⟩)
    _ < μ.map f {y | ¬P y} := hcomp ▸ hK
  exact (lt_irrefl _ hbound)

private theorem enlarged_cutoff (q : ℕ+) (N : ℕ → ℕ+) (hN : IsCutoffSequence fun i => (N i : ℕ)) :
    IsCutoffSequence (fun i => ((q * N i : ℕ+) : ℕ)) :=
  ⟨fun i => (q * N i).pos, tendsto_atTop_mono
    (fun i => Nat.le_mul_of_pos_left _ q.pos) hN.2⟩

private theorem enlarged_tight (hV : IsMultiplicative V) (q : ℕ+) (N : ℕ → ℕ+)
    (hN : IsCutoffSequence fun i => (N i : ℕ)) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (ht : PhaseClassSpec.IsTight _ hN (fun i => observe V (L i))) :
    PhaseClassSpec.IsTight _ (enlarged_cutoff q N hN) (fun i => observe V (L i)) := by
  have hq : (1 : ℝ) ≤ q.val := by exact_mod_cast q.pos
  intro ε hε
  obtain ⟨K, hK⟩ := tight_enlargedPrefix V hV _ hN L ht q.val hq ε hε
  refine ⟨K, fun i => ?_⟩
  simpa only [← Nat.cast_mul, Nat.floor_natCast, PNat.mul_coe] using hK i

private theorem clopen_divides (q : ℕ+) [NeZero q.val] :
    IsClopen {z : profiniteIntValue | dividesValue q.val z} :=
  (OrdinaryV89.ApDivision.image q.val).2.2.2

private def rebase {k : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (b' : Module.Basis (Fin k) ℂ (M D G V)) (y : Coordinates m r) : Coordinates k r :=
  fun j => (b.constr ℂ y : M D G V →ₗ[ℂ] (Fin r → ℂ)) (b' j)

private theorem continuous_rebase {k : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (b' : Module.Basis (Fin k) ℂ (M D G V)) :
    Continuous (rebase b b' : Coordinates m r → Coordinates k r) := by
  apply continuous_pi fun j => continuous_pi fun l => ?_
  simp only [rebase, Module.Basis.constr_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (show Continuous (fun y : Coordinates m r => y i l) from
      (continuous_apply l).comp (continuous_apply i))

private theorem rebase_eval {k : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (b' : Module.Basis (Fin k) ℂ (M D G V)) (ξ : E D G V r) :
    rebase b b' (fun i => ξ (b i)) = fun i => ξ (b' i) := by
  have h : (b.constr ℂ (fun i => ξ (b i)) : M D G V →ₗ[ℂ] (Fin r → ℂ)) = ξ :=
    b.ext (fun i => b.constr_basis ℂ _ i)
  funext i
  simp only [rebase, h]

private theorem constr_rebase {k : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (b' : Module.Basis (Fin k) ℂ (M D G V)) (y : Coordinates m r) :
    b'.constr ℂ (rebase b b' y) = b.constr ℂ y :=
  b'.ext (fun i => b'.constr_basis ℂ _ i)

private theorem rebase_rebase {k : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (b' : Module.Basis (Fin k) ℂ (M D G V)) (y : Coordinates m r) :
    rebase b' b (rebase b b' y) = y := by
  funext i
  unfold rebase at ⊢
  change (b'.constr ℂ (rebase b b' y) : M D G V →ₗ[ℂ] (Fin r → ℂ)) (b i) = y i
  rw [constr_rebase b b', b.constr_basis]

/-- Joint extraction and the common centre disintegration, keeping any specified
continuous projection of the primitive observations. -/
theorem extractCommonKernel
    (extract : simultaneousExtractionStatement.{u,0})
    (common : commonConditionalLawStatement.{u})
    (hV : IsMultiplicative V) (Q : Finset ℕ) (hQ : StableSpanSpec.IsStablePrimeSet V Q)
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q)
    (hG : IsMultiplicative G)
    (hred : ∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (χ : Nat.Primes → Torus D G) (hN : IsCutoffSequence fun i => (N i : ℕ))
    (htight : PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)))
    (hχ : ∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p)))
    {F : Type v} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [T2Space (ProbabilityMeasure F)] (f : RationalSample D G m r → F) (target : ProbabilityMeasure F)
    (hf : Continuous f)
    (hlim : Tendsto (fun i => (rationalEmpirical b N L t 1 i).map f) atTop (𝓝 target)) :
    ∃ (φ : ℕ → ℕ) (μ : ℕ+ → ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space (Coordinates m r)) (_ : IsMarkovKernel ρ),
      StrictMono φ ∧
      (∀ q, Tendsto (rationalEmpirical b N L t q ∘ φ) atTop (𝓝 (μ q))) ∧
      (μ 1).map f = target ∧
      (∀ q, (ambientMeasure.restrict (window q)) ⊗ₘ ρ =
        ((q : ℕ) : ℝ≥0∞) • ((μ q).map centreVector : Measure (Space × Coordinates m r))) ∧
      (∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
        ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
          ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
            ρ (dilation c d x) =
              Measure.map (coordinateAction b act
                (UnitCocycleSpec.rescalingMultiplier
                  (primePowerLabels D G hH hOne χ) c d x.1)) (ρ x)) := by
  obtain ⟨φ, μ, hφ, hμ, hprime⟩ :=
    extract_rational_limits extract hV Q hQ hW hG hred b N L t χ hN htight hχ
  have hweak q :
      Tendsto (enlargedEmpirical (N ∘ φ) (rotatedRow b (L ∘ φ) (t ∘ φ)) q)
        atTop (𝓝 ((μ q).map centreVector)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hμ q)
      centreVector_continuous
    change Tendsto (fun i => (rationalEmpirical b N L t q (φ i)).map centreVector) atTop _ at h
    simp only [map_centreVector] at h
    exact h
  obtain ⟨_, ρ, hρ, hmass, hcocycle⟩ :=
    common V hV Q hQ W hW D G hG hred b act hact (N ∘ φ) (L ∘ φ) (t ∘ φ) χ
      (fun q => (μ q).map centreVector) (hN.2.comp hφ.tendsto_atTop) hprime hweak
  refine ⟨φ, μ, ρ, hρ, hφ, hμ, ?_, hmass, hcocycle⟩
  exact Extract.preserveMarginal _ (μ 1) target f φ hf hφ hlim (hμ 1)

end Extraction

theorem primitiveRecovery_conditional : primitiveRecoveryStatement := by
  intro A _ _ _ V Q W D G hV hQ hW hG hred m r b
  let b' := Module.finBasis ℂ (M D G V)
  obtain ⟨recover, hrec, hu⟩ := VectorRecovery.interrecovery D G V Q hV hG hQ hW hred (r := r)
  refine ⟨fun x => rebase b' b (recover x), (continuous_rebase b' b).measurable.comp hrec, ?_⟩
  intro N L t hN μ ht hμ
  rw [ae_all_iff]
  intro s
  let q := primitiveSlope s
  let h := primitiveIntercept s
  let : NeZero q.val := ⟨q.ne_zero⟩
  let Ns := fun i => q * N i
  let E := ScaleDecodeSpec.JointSpace D G V (r := r)
  have hNs := enlarged_cutoff q N hN
  have ht' := enlarged_tight hV q N hN L ht
  obtain ⟨_, _, ⟨ν, φ, hφ, hφN, hν⟩, _⟩ :=
    VectorRecovery.extraction D G V hV L 0 0 Ns Q hNs hG hQ hW hred ht'
  have hfull := (hu L 0 0 Ns ν ⟨φ, hφ, hφN, hν⟩).1
  let S : Set E := {x | dividesValue q.val x.1}
  have hS : IsClopen S := (clopen_divides q).preimage continuous_fst
  have hclass (i n : ℕ) :
      ScaleDecodeSpec.sample D G V L 0 0 (φ i) n ∈ S ↔ q.val ∣ n := by
    change residueValue q.val (n : profiniteIntValue) = 0 ↔ q.val ∣ n
    rw [map_natCast]
    exact ZMod.natCast_eq_zero_iff _ _
  obtain ⟨νS, hνS, hνSlim⟩ := conditionAtMultiple q (N ∘ φ)
    (fun i => ScaleDecodeSpec.sample D G V L 0 0 (φ i)) S hS hclass ν hν
  have hfullS : ∀ᵐ x ∂(νS : Measure E),
      (∀ c d : ℕ+, x.2.2 (h, c, d) =
        ScaleDecodeSpec.decode D G V Q c d (translateValue h x.1)
          (ScaleDecodeSpec.ofCoordinates D G V (x.2.1 h))) ∧
      x.2.1 h = recover (translateValue h x.1, fun c d => x.2.2 (h, c, d)) := by
    rw [hνS]
    exact Measure.ae_smul_measure ((ae_restrict_of_ae hfull).mono fun x hx => hx h) _
  let F := profiniteIntValue × ScaleDecodeSpec.Coordinates D G V (r := r) × VectorRecoverySpec.Readings r
  let proj (x : E) : F :=
    (translateValue h x.1, x.2.1 h, fun c d => x.2.2 (h, c, d))
  let prim (x : RationalSample D G m r) : F :=
    (primitiveResidue s x.1.1, rebase b b' (x.2 s).2.1, (x.2 s).1)
  have hproj : Continuous proj :=
    (continuous_fst.add continuous_const).prodMk
      (((continuous_apply h).comp continuous_snd.fst).prodMk
        (continuous_pi fun c => continuous_pi fun d =>
          (continuous_apply (h,c,d)).comp continuous_snd.snd))
  have hbase : Continuous (fun x : RationalSample D G m r => primitiveResidue s x.1.1) := by
    change Continuous (fun x : RationalSample D G m r =>
      ((primitiveSlope s : ℕ) • x.1.1) + diagonalValue (primitiveIntercept s))
    rw [show (fun x : RationalSample D G m r =>
        ((primitiveSlope s : ℕ) • x.1.1) + diagonalValue (primitiveIntercept s)) =
        (fun x => ((primitiveSlope s : ℕ) : profiniteIntValue) * x.1.1 +
          diagonalValue (primitiveIntercept s)) by simp only [nsmul_eq_mul]]
    exact (continuous_const.mul continuous_fst.fst).add continuous_const
  have hsite : Continuous (fun x : RationalSample D G m r => x.2 s) :=
    (continuous_apply s).comp continuous_snd
  have hprim : Continuous prim :=
    hbase.prodMk (((continuous_rebase b b').comp hsite.snd.fst).prodMk hsite.fst)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hνSlim hproj
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hμ.comp hφ.tendsto_atTop) hprim
  have he (i n : ℕ) :
      proj (ScaleDecodeSpec.sample D G V L 0 0 (φ i) (q.val * n)) =
        prim (((n : profiniteIntValue), (n : ℝ) / (N (φ i) : ℕ)), primitiveRow b L t (φ i) n) := by
    have harg : ((q.val * n : ℕ) : ℤ) + h = primitiveArgument s (n : ℤ) := by
      rw [Nat.cast_mul]
      rfl
    change (translateValue h ((q.val * n : ℕ) : profiniteIntValue), _, _) =
      (translateValue h (q.val • (n : profiniteIntValue)), _, _)
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    congr 1
    apply Prod.ext
    · change ScaleDecodeSpec.coordinates D G V (CoreSpec.signedExtension 0
        (xi D G V L (φ i)) (((q.val * n : ℕ) : ℤ) + h)) =
        rebase b b' (CoreSpec.signedExtension 0
          (fun k l => xi D G V L (φ i) k (b l)) (primitiveArgument s n))
      rw [harg]
      unfold CoreSpec.signedExtension
      split
      · exact (rebase_eval b b' _).symm
      · exact (rebase_eval b b' (0 : RetainedModuleSpec.E D G V r)).symm
    · funext c d
      change ScaleReadingsSpec.signedScaleReading _ c d _ (((q.val * n : ℕ) : ℤ) + h) =
        primitiveReading 0 _ s c d n
      rw [harg]
      rfl
  have heq (i : ℕ) :
      ((ShiftLimits.ProcessSpec.uniformPrefix (N (φ i))).map (fun n =>
        ScaleDecodeSpec.sample D G V L 0 0 (φ i) (q.val * n))).map proj =
      (rationalEmpirical b N L t 1 (φ i)).map prim := by
    simp only [rationalEmpirical, enlargedEmpirical, enlargedCutoffNat, one_mul]
    change _ = ((CoreSpec.uniformPrefix (N (φ i)).val (N (φ i)).pos).map
      (fun n : ℕ => (((n : profiniteIntValue), (n : ℝ) / (N (φ i) : ℕ)),
        primitiveRow b L t (φ i) n))).map prim
    rw [probability_map_comp _ (measurable_of_countable _) hproj.measurable,
      probability_map_comp _ (measurable_of_countable _) hprim.measurable]
    congr 1
    funext n
    exact he i n
  have hpush : νS.map proj = μ.map prim := by
    apply tendsto_nhds_unique hl
    change Tendsto (fun i => (rationalEmpirical b N L t 1 (φ i)).map prim) atTop _ at hr
    simpa only [Function.comp_apply, heq] using hr
  let good (x : F) : Prop :=
    (∀ c d : ℕ+, x.2.2 c d = ScaleDecodeSpec.decode D G V Q c d x.1
      (ScaleDecodeSpec.ofCoordinates D G V x.2.1)) ∧ x.2.1 = recover (x.1, x.2.2)
  have hg : ∀ᵐ x ∂((νS.map proj : ProbabilityMeasure F) : Measure F), good x := by
    rw [ProbabilityMeasure.toMeasure_map]
    let : PolishSpace E := by
      change PolishSpace (OrdinaryV89.ProfiniteInt ×
        (ℤ → ScaleDecodeSpec.Coordinates D G V (r := r)) ×
        (ℤ × ℕ+ × ℕ+ → Fin r → ℂ))
      infer_instance
    exact ae_map_of_continuous _ hproj (P := good) hfullS
  rw [hpush, ProbabilityMeasure.toMeasure_map] at hg
  filter_upwards [ae_of_ae_map hprim.measurable.aemeasurable hg] with x hx
  change good (prim x) at hx
  have hd : ScaleDecodeSpec.ofCoordinates D G V (rebase b b' (x.2 s).2.1) =
      b.constr ℂ (x.2 s).2.1 := constr_rebase b b' _
  refine ⟨fun c d => ?_, ?_⟩
  · simpa only [good, prim, hd] using hx.1 c d
  · have hh := congrArg (rebase b' b) hx.2
    simpa only [prim, rebase_rebase] using hh




section IntegerProduct

open ComponentFrequencySpec CharacterDataSpec

private def integerCentre (q : ℕ+) {J : Type} {m r : ℕ}
    (x : RotatedProductSpec.Joint J m r) : Space × Coordinates m r :=
  ((x.1.1, (q.val : ℝ) * x.1.2.1), (x.2 0).2.2.2.1)

private theorem continuous_integerCentre (q : ℕ+) {J : Type} {m r : ℕ} :
    Continuous (integerCentre q : RotatedProductSpec.Joint J m r → Space × Coordinates m r) :=
  (continuous_fst.fst.prodMk (continuous_const.mul continuous_fst.snd.fst)).prodMk
    (((continuous_apply 0).comp continuous_snd).snd.snd.snd.fst)

variable {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
variable {V : ℕ → A} {m r : ℕ}

private theorem map_integerCentre (q : ℕ+) {J : Type} [Countable J]
    (b : Module.Basis (Fin m) ℂ (M D G V)) (N : ℕ → ℕ+)
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ) (i : ℕ)
    (t' : J → ℝ) (w : J → CompletePhase) (p : RotatedProductSpec.PhaseIndex → Phase)
    (X : ℕ → Coordinates m r) :
    (RotatedProductSpec.empirical (q * N i) t' w p
      (fun n => ((fun k => xi D G V L i n (b k)), X n, rotatedRow b L t i n,
        linearScaleReadings V L i n)) 0).map (integerCentre q) =
      enlargedEmpirical N (rotatedRow b L t) q i := by
  let M := q * N i
  have hp : ∀ᵐ n ∂(CoreSpec.uniformPrefix M.val M.pos : Measure ℕ), 0 < n := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 M.val), _
    exact (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _).mono fun _ hn => hn.1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [RotatedProductSpec.empirical, enlargedEmpirical, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_integerCentre q).measurable (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [hp] with n hn
  have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  change (((n : profiniteIntValue), (q.val : ℝ) * ((n : ℝ) / ((q * N i : ℕ+).val : ℝ))), _) = _
  have hu : (q.val : ℝ) * ((n : ℝ) / ((q * N i : ℕ+).val : ℝ)) =
      (n : ℝ) / (N i).val := by
    rw [show (q * N i : ℕ+).val = q.val * (N i).val from rfl, Nat.cast_mul]
    rw [← mul_div_assoc, mul_div_mul_left _ _ hq]
  rw [hu]
  simp [CoreSpec.signedExtension, hn]

set_option maxHeartbeats 600000 in
/-- Apply the integer conditional product at a chosen enlarged cutoff while
preserving the previously extracted centre marginal. -/
theorem extractIntegerProduct
    (product : RotatedProductSpec.rotatedProductStatement.{u})
    (hV : IsMultiplicative V) (Q : Finset Nat.Primes)
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image fun p => p.val))
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image fun p => p.val))
    (hG : IsMultiplicative G)
    (hred : ∀ n : ℕ, 0 < n → (G n : A) =
      StableSpanSpec.primeReducedMap V (Q.image fun p => p.val) n)
    (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (hN : IsCutoffSequence fun i => (N i : ℕ))
    (htight : PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)))
    (q : ℕ+) (μ : ProbabilityMeasure (RationalSample D G m r))
    (hμ : Tendsto (rationalEmpirical b N L t q) atTop (𝓝 μ))
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization) :
    let M := fun i => q * N i
    let J := Fin (Fintype.card (Retained D G))
    let e : Retained D G ≃ J := Fintype.equivFin _
    let v : J → CompletePhase := fun i => RotatedProductSpec.completePhase (phase D G (e.symm i))
    let tFin : ℕ → J → ℝ := fun j i => t j (e.symm i)
    let w := removeComponentFrequencies v tFin
    ∀ Γ : Submodule ℤ (CharacterExponent J),
      BackgroundSpec.HasPolynomialFrequencyGrowth M t →
      (∀ a ∈ Γ, FixedCharacterDistance M (fun j => characterMonomial (w j) a) (fun _ => 0)) →
      (∀ a ∉ Γ, ∀ C : ℕ, ∀ᶠ j in atTop, ¬ ComparisonSucceeds (M j)
        (characterMonomial (w j) a) C) →
      ∃ (φ : ℕ → ℕ) (p : ℕ → RotatedProductSpec.PhaseIndex → Phase)
        (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
        (ρq : Space → ProbabilityMeasure (Coordinates m r)),
        StrictMono φ ∧
        Tendsto (fun j => RotatedProductSpec.empirical (M (φ j)) (tFin (φ j)) (w (φ j))
          (p j) (fun n => ((fun k => xi D G V L (φ j) n (b k)),
            (fun k => RestrictedApproxSpec.rotatedXi D G V L (φ j) n (b k)), rotatedRow b L t (φ j) n,
            linearScaleReadings V L (φ j) n)) 0) atTop (𝓝 η) ∧
        η.map (integerCentre q) = μ.map centreVector ∧
        RotatedProductSpec.IsCentreLaw η (fun x h => (x.2 h).2.2.2.1) ρq ∧
        RotatedProductSpec.HasLocalProduct η (fun x h => (x.2 h).2.2.2.1) ρq := by
  dsimp only
  intro Γ htcomp hcomp hexcl
  let M := fun i => q * N i
  have hM := enlarged_cutoff q N hN
  have htM := enlarged_tight hV q N hN L htight
  obtain ⟨_, _, ⟨ν, φ, hφ, hφM, hν⟩, _⟩ :=
    VectorRecovery.extraction D G V hV L 0 0 M Q hM hG hQ hW hred htM
  let project (x : ScaleDecodeSpec.JointSpace D G V (r := r)) :
      ShiftLawSpec.Path (RotatedProductSpec.Readings r) :=
    fun h c d => x.2.2 (h, c, d)
  have hproject : Continuous project := continuous_pi fun h =>
    continuous_pi fun c => continuous_pi fun d =>
      (continuous_apply (h, c, d)).comp continuous_snd.snd
  have hread : ShiftLawSpec.IsOrdinaryShiftLimitAlong 0
      (linearScaleReadings V (L ∘ φ)) (M ∘ φ) (ν.map project) := by
    refine ⟨hφM, ?_⟩
    have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hproject
    convert hl using 1
    funext i
    simp only [Function.comp_apply, ScaleDecodeSpec.empiricalLaw]
    rw [probability_map_comp _ (measurable_of_countable _) hproject.measurable]
    unfold ShiftLawSpec.ordinaryEmpiricalLaw ShiftLimits.ProcessSpec.empiricalLaw
    congr 1
    funext n h c d
    simp only [ShiftLimits.ProcessSpec.shiftedRow, ScaleDecodeSpec.sample, Function.comp_apply,
      project, ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension]
    split <;> rfl
  have htφ : PhaseClassSpec.IsTight _ ⟨fun i => (M (φ i)).pos, hφM⟩
      (fun i => observe V ((L ∘ φ) i)) := by
    intro ε hε
    obtain ⟨K, hK⟩ := htM ε hε
    exact ⟨K, fun i => hK (φ i)⟩
  have htcompφ : BackgroundSpec.HasPolynomialFrequencyGrowth (M ∘ φ) (t ∘ φ) := by
    intro k
    obtain ⟨C, hC, h⟩ := htcomp k
    exact ⟨C, hC, fun i => h (φ i)⟩
  let J := Fin (Fintype.card (Retained D G))
  let e : Retained D G ≃ J := Fintype.equivFin _
  let w := removeComponentFrequencies
    (fun i => RotatedProductSpec.completePhase (phase D G (e.symm i))) (fun j i => t j (e.symm i))
  have hcompφ (a : CharacterExponent J) (ha : a ∈ Γ) :
      FixedCharacterDistance (M ∘ φ) (fun j => characterMonomial (w (φ j)) a) (fun _ => 0) := by
    obtain ⟨k, χ, R, h⟩ := hcomp a ha
    exact ⟨k, χ, R, hφ.tendsto_atTop.eventually h⟩
  have hexclφ (a : CharacterExponent J) (ha : a ∉ Γ) (C : ℕ) :
      ∀ᶠ j in atTop, ¬ ComparisonSucceeds (M (φ j)) (characterMonomial (w (φ j)) a) C :=
    hφ.tendsto_atTop.eventually (hexcl a ha C)
  unfold RotatedProductSpec.rotatedProductStatement at product
  have prod₁ := product V (Q.image fun p : Nat.Primes => p.val) W D G hV hQ hW hG hred r m b
    (M ∘ φ) (L ∘ φ) ⟨fun i => (M (φ i)).pos, hφM⟩ htφ
  have prod₂ := prod₁ (t ∘ φ) Γ htcompφ hcompφ hexclφ
    (show APhaseEstimatesSpec.PhaseInverseEstimate ∨ Γ = ⊤ from Or.inl hI)
  have prod := prod₂ 0 (ν.map project) hread
  obtain ⟨a, ψ, _, _, _, _, η, _, ρq, _, hψ, _, _, _, _, hη, _, _, _, hc, hprod⟩ := prod
  obtain ⟨_, _, hlocal⟩ := hprod (Or.inl hL)
  refine ⟨φ ∘ ψ, fun j => a.phase (ψ j), η, ρq, hφ.comp hψ, hη, ?_, hc, hlocal⟩
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη
    (continuous_integerCentre q)
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hμ.comp (hφ.comp hψ).tendsto_atTop) centreVector_continuous
  have he (i : ℕ) :=
    map_integerCentre q b N L t (φ (ψ i))
      (fun k : J => t (φ (ψ i)) (e.symm k)) (w (φ (ψ i))) (a.phase (ψ i))
      (fun n k => RestrictedApproxSpec.rotatedXi D G V L (φ (ψ i)) n (b k))
  have hcmp : Tendsto (fun i => enlargedEmpirical N (rotatedRow b L t) q (φ (ψ i)))
      atTop (𝓝 (η.map (integerCentre q))) := by
    convert hl using 1
    funext i
    exact (he i).symm
  exact tendsto_nhds_unique hcmp
    (by simpa only [Function.comp_apply, map_centreVector] using hr)

end IntegerProduct

open private exactObservationRatio exactMultiplier coordinateAction_eval continuousScalarAction from
  MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

section VectorTransport

variable {A : Type u} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
variable {V : ℕ → A} {m r : ℕ}

/-- The inverse rescaling of the rotated vector on the actual sampled row. -/
theorem rotatedRow_divide (hG : IsMultiplicative G)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (i n : ℕ) (hn : 0 < n) (d : ℕ+) :
    coordinateAction b act
      (UnitCocycleSpec.rescalingMultiplier
        (primePowerLabels D G hH hOne (fun p => rotationPhase D G t i p))
        1 d.val (↑(d.val * n) : profiniteIntValue))
      (rotatedRow b L t i (d.val * n)) = rotatedRow b L t i n := by
  have hm := exactMultiplier hG hH hOne t i 1 d.val (d.val * n)
    (Nat.mul_pos d.pos hn) (dvd_mul_right d.val n)
  dsimp only at hm
  rw [Nat.mul_div_cancel_left _ d.pos, one_mul] at hm
  rw [hm]
  exact exactObservationRatio b act hact L t hH i _ _

/-- At a primitive point the limiting original observation is the rotation
of the limiting rotated observation. -/
theorem primitiveVectorLinked
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (μ : ProbabilityMeasure (RationalSample D G m r))
    (hlim : Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 μ)) :
    ∀ᵐ x ∂(μ : Measure (RationalSample D G m r)), ∀ s : ℚ,
      (x.2 s).2.1 = coordinateAction b act (scalarUnits D G (x.2 s).2.2.2) (x.2 s).2.2.1 := by
  have point_link (i k : ℕ) :
      coordinateAction b act (rotation D G t i k)
        (rotatedRow b L t i k) = fun j => xi D G V L i k (b j) := by
    rw [show rotatedRow b L t i k = fun j => rotatedObservation D G V L t i k (b j) from rfl,
      coordinateAction_eval]
    funext j
    change L i ((act (rotation D G t i k : B D G) (b j) : A) *
      (embed D G (H D G k * ↑((rotation D G t i k)⁻¹)) : A)) = _
    rw [hact, mul_assoc, ← Subalgebra.coe_mul, ← RetainedModule.embed_mul]
    rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rfl
  rw [ae_all_iff]
  intro s
  let F (x : RationalSample D G m r) := (x.2 s).2.1
  let R (x : RationalSample D G m r) :=
    coordinateAction b act (scalarUnits D G (x.2 s).2.2.2) (x.2 s).2.2.1
  have hs : Continuous (fun x : RationalSample D G m r => x.2 s) :=
    (continuous_apply s).comp continuous_snd
  have hF : Continuous F := hs.snd.fst
  have hR : Continuous R := by
    have hc := (continuousScalarAction b act hact 1).comp
      (hs.snd.snd.snd.prodMk hs.snd.snd.fst)
    simpa only [Function.comp_def, one_mul] using hc
  let S : Set (RationalSample D G m r) := {x | F x = R x}
  have hS : IsClosed S := isClosed_eq hF hR
  have hmass i : (rationalEmpirical b N L t 1 i : Measure _) S = 1 := by
    apply (mem_ae_iff_prob_eq_one hS.measurableSet).mp
    change ∀ᵐ x ∂(rationalEmpirical b N L t 1 i : Measure _), x ∈ S
    simp only [rationalEmpirical, enlargedEmpirical, enlargedCutoffNat, one_mul,
      ProbabilityMeasure.toMeasure_map]
    rw [show (∀ᵐ x ∂_, x ∈ S) = (S ∈ ae ((CoreSpec.uniformPrefix (N i).val (N i).pos :
      Measure ℕ).map (fun n : ℕ => (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)),
        primitiveRow b L t i n)))) from rfl,
      mem_ae_map_iff (measurable_of_countable _).aemeasurable hS.measurableSet]
    filter_upwards with n
    change (CoreSpec.signedExtension 0 (fun k l => xi D G V L i k (b l)) (primitiveArgument s n)) =
      coordinateAction b act
        (scalarUnits D G (CoreSpec.signedExtension 1 (rotationPhase D G t i) (primitiveArgument s n)))
        (CoreSpec.signedExtension 0 (rotatedRow b L t i) (primitiveArgument s n))
    unfold CoreSpec.signedExtension
    split_ifs
    · exact (point_link i _).symm
    · funext k
      simp [ScaleEquationSpec.coordinateAction]
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hS
  simp only [hmass, limsup_const] at hb
  exact (mem_ae_iff_prob_eq_one hS.measurableSet).mpr (le_antisymm prob_le_one hb)

end VectorTransport


section Conditioning

open ComplexShiftLimits.EntropySpec (IsConditionalLaw completedField)

open private setLIntegral_completion_congr from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws

private theorem compProd_rectangle {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {b : Ω → X} (hb : Measurable b) (κ : Kernel X Y) [IsMarkovKernel κ]
    {U : Set X} (hU : MeasurableSet U) {V : Set Y} (hV : MeasurableSet V) :
    (μ.map b ⊗ₘ κ) (U ×ˢ V) = ∫⁻ x in b ⁻¹' U, κ (b x) V ∂μ := by
  rw [Measure.compProd_apply_prod hU hV, Measure.restrict_map hb hU,
    lintegral_map (κ.measurable_coe hV) hb]

private theorem conditionalLaw_iff_compProd {Ω X Y : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b : Ω → X} {y : Ω → Y} (hb : Measurable b) (hy : Measurable y)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    @IsConditionalLaw Ω Y mΩ _ μ
        (completedField μ (MeasurableSpace.comap b inferInstance)) y
        (fun x => ⟨κ (b x), inferInstance⟩) ↔
      μ.map (fun x => (b x, y x)) = μ.map b ⊗ₘ κ := by
  have hEval {t : Set Ω} {U : Set X} (hU : MeasurableSet U)
      (ht : t =ᵐ[μ] b ⁻¹' U) {V : Set Y} (hV : MeasurableSet V) :
      (∫⁻ x in t, κ (b x) V ∂μ.completion) = ∫⁻ x in b ⁻¹' U, κ (b x) V ∂μ :=
    setLIntegral_completion_congr μ (hb hU) ht ((κ.measurable_coe hV).comp hb) .rfl
  have hEvent {t : Set Ω} {U : Set X} (ht : t =ᵐ[μ] b ⁻¹' U) (V : Set Y) :
      μ.completion (t ∩ y ⁻¹' V) = μ (b ⁻¹' U ∩ y ⁻¹' V) := by
    change μ (t ∩ y ⁻¹' V) = _
    exact measure_congr (ae_eq_set_inter ht .rfl)
  constructor
  · intro h
    apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod
    · rintro _ ⟨U, hU, V, hV, rfl⟩
      have ht : MeasurableSet[MeasurableSpace.comap b inferInstance] (b ⁻¹' U) := ⟨U, hU, rfl⟩
      have he := h.2 V hV _ (le_eventuallyMeasurableSpace _ ht)
      change (∫⁻ x in b ⁻¹' U, κ (b x) V ∂μ.completion) = _ at he
      rw [Measure.map_apply (hb.prodMk hy) (hU.prod hV), compProd_rectangle μ hb κ hU hV]
      exact ((hEval hU (EventuallyEq.refl _ (b ⁻¹' U)) hV).symm.trans
        (he.trans (hEvent (EventuallyEq.refl _ (b ⁻¹' U)) V))).symm
    · simp
  · intro h
    have hcomap : @Measurable Ω X (MeasurableSpace.comap b inferInstance) _ b :=
      Measurable.of_comap_le le_rfl
    refine ⟨(κ.measurable.comp (hcomap.mono le_eventuallyMeasurableSpace le_rfl)).subtype_mk, ?_⟩
    intro V hV t ht
    obtain ⟨t₀, ⟨U, hU, rfl⟩, he⟩ := ht
    change (∫⁻ x in t, κ (b x) V ∂μ.completion) = _
    refine (hEval hU he hV).trans ?_
    rw [← compProd_rectangle μ hb κ hU hV, ← h,
      Measure.map_apply (hb.prodMk hy) (hU.prod hV)]
    exact (hEvent he V).symm

private theorem compProd_of_cylinders {Ω X Y : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {b : Ω → X} {y : Ω → Y}
    (hb : Measurable b) (hy : Measurable y) (κ : Kernel X Y) [IsMarkovKernel κ]
    (C : Set (Set X)) (hC : IsPiSystem C) (hgen : MeasurableSpace.generateFrom C = mX)
    (huniv : univ ∈ C)
    (htest : ∀ U ∈ C, ∀ V : Set Y, MeasurableSet V →
      μ (b ⁻¹' U ∩ y ⁻¹' V) = ∫⁻ x in b ⁻¹' U, κ (b x) V ∂μ) :
    μ.map (fun x => (b x, y x)) = μ.map b ⊗ₘ κ := by
  have hspan : IsCountablySpanning C := ⟨fun (_ : ℕ) => univ, fun _ => huniv, iUnion_const _⟩
  apply ext_of_generate_finite _
    (generateFrom_eq_prod hgen MeasurableSpace.generateFrom_measurableSet hspan
      isCountablySpanning_measurableSet).symm
    (hC.prod MeasurableSpace.isPiSystem_measurableSet)
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    have hUm : MeasurableSet U := hgen ▸ MeasurableSpace.measurableSet_generateFrom hU
    rw [Measure.map_apply (hb.prodMk hy) (hUm.prod hV), compProd_rectangle μ hb κ hUm hV]
    exact htest U hU V hV
  · simp


/-- Restrict to a background event, then change both the background and the
observation. The observation map may depend on the background. -/
private theorem compProd_transport {Ω X Y U V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure Ω) [IsFiniteMeasure μ] {b : Ω → X} {y : Ω → Y}
    (hb : Measurable b) (hy : Measurable y) (κ : Kernel X Y) [IsMarkovKernel κ]
    (hjoint : μ.map (fun x => (b x, y x)) = μ.map b ⊗ₘ κ)
    (A : Set X) (hA : MeasurableSet A) {g : X → U} {f : X × Y → V}
    (hg : Measurable g) (hf : Measurable f) (targetKernel : Kernel U V) [IsMarkovKernel targetKernel]
    (hk : ∀ᵐ x ∂((μ.map b).restrict A), (κ x).map (fun z => f (x,z)) = targetKernel (g x)) :
    (μ.restrict (b ⁻¹' A)).map (fun x => (g (b x), f (b x, y x))) =
      ((μ.restrict (b ⁻¹' A)).map (g ∘ b)) ⊗ₘ targetKernel := by
  classical
  let ν := (μ.map b).restrict A
  have hfibre : (μ.restrict (b ⁻¹' A)).map (fun x => (b x, y x)) = ν ⊗ₘ κ := by
    change (μ.restrict ((fun x => (b x, y x)) ⁻¹' (Prod.fst ⁻¹' A))).map
      (fun x => (b x, y x)) = _
    rw [← Measure.restrict_map (hb.prodMk hy) (measurable_fst hA), hjoint]
    ext S hS
    rw [Measure.restrict_apply hS, Measure.compProd_apply (hS.inter (measurable_fst hA)),
      Measure.compProd_apply hS, ← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    have hh : Prod.mk x ⁻¹' Prod.fst ⁻¹' A = if x ∈ A then (univ : Set Y) else ∅ := by
      ext y
      by_cases hx : x ∈ A <;> simp [hx]
    rw [preimage_inter, hh]
    by_cases hx : x ∈ A <;> simp [hx]
  let mapPair : X × Y → U × V := fun x => (g x.1, f x)
  have hm : Measurable mapPair := (hg.comp measurable_fst).prodMk hf
  change (μ.restrict (b ⁻¹' A)).map (mapPair ∘ (fun x => (b x, y x))) = _
  rw [← Measure.map_map hm (hb.prodMk hy), hfibre, ← Measure.map_map hg hb,
    ← Measure.restrict_map hb hA]
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨S, hS, T, hT, rfl⟩
    have hxS : MeasurableSet S := hS
    have hxT : MeasurableSet T := hT
    rw [Measure.map_apply hm (hxS.prod hxT), Measure.compProd_apply (hm (hxS.prod hxT)),
      Measure.compProd_apply_prod hxS hxT, Measure.restrict_map hg hxS,
      lintegral_map (targetKernel.measurable_coe hxT) hg, ← lintegral_indicator (hg hxS)]
    apply lintegral_congr_ae
    filter_upwards [hk] with x hx
    have hf' : Measurable fun z => f (x,z) := hf.comp measurable_prodMk_left
    by_cases hmem : g x ∈ S
    · have hset : Prod.mk x ⁻¹' (mapPair ⁻¹' (S ×ˢ T)) = (fun z => f (x,z)) ⁻¹' T := by
        ext z
        simp [mapPair, hmem]
      rw [hset, ← Measure.map_apply hf' hxT, hx, indicator_of_mem (show x ∈ g ⁻¹' S from hmem)]
    · have hset : Prod.mk x ⁻¹' (mapPair ⁻¹' (S ×ˢ T)) = ∅ := by
        ext z
        simp [mapPair, hmem]
      rw [hset, measure_empty, indicator_of_notMem (show x ∉ g ⁻¹' S from hmem)]
  · rw [Measure.map_apply hm MeasurableSet.univ, Measure.compProd_apply_univ,
      Measure.map_apply hg MeasurableSet.univ]
    simp only [preimage_univ, Measure.compProd_apply_univ, ν]


/-- If the enlarged one-site law has two presentations, their kernels agree
after changing the position coordinate to the common scale. -/
private theorem centreKernel_eq_after_scale {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (ν : Measure Space) [IsFiniteMeasure ν]
    (κ ρ : Kernel Space Y) [IsMarkovKernel κ] [IsMarkovKernel ρ]
    (a : ℝ≥0∞) (ha : a ≠ 0)
    {T U : Space → Space} (hT : Measurable T) (hU : Measurable U)
    (hTU : Function.LeftInverse U T)
    (σ : Measure Space) [IsFiniteMeasure σ]
    (he : a • (ν ⊗ₘ κ).map (Prod.map T id) = σ ⊗ₘ ρ) :
    ∀ᵐ x ∂ν, κ x = ρ (T x) := by
  let κ' := κ.comap U hU
  have hmap : (ν ⊗ₘ κ).map (Prod.map T id) = (ν.map T) ⊗ₘ κ' := by
    have hfst : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
    have hj : (ν ⊗ₘ κ).map (fun x => (x.1,x.2)) =
        (ν ⊗ₘ κ).map Prod.fst ⊗ₘ κ := by
      change (ν ⊗ₘ κ).map id = _
      rw [Measure.map_id, hfst]
    have h := compProd_transport (ν ⊗ₘ κ) measurable_fst measurable_snd κ hj
      univ MeasurableSet.univ hT (f := Prod.snd) measurable_snd κ'
      (Eventually.of_forall fun x => by simp [κ', hTU x])
    simp only [preimage_univ, Measure.restrict_univ] at h
    rw [← Measure.map_map hT measurable_fst, hfst] at h
    exact h
  rw [hmap, ← Measure.compProd_smul_left] at he
  have hν : a • ν.map T = σ := by
    have h := congrArg Measure.fst he
    simpa only [Measure.fst_compProd] using h
  rw [hν] at he
  have hκ : κ' =ᵐ[σ] ρ := by
    have h₁ := eq_condKernel_of_measure_eq_compProd (ρ := σ ⊗ₘ ρ) κ'
      (by rw [Measure.fst_compProd]; exact he.symm)
    have h₁' : ∀ᵐ x ∂σ, κ' x = (σ ⊗ₘ ρ).condKernel x := by
      simpa only [Measure.fst_compProd] using h₁
    exact Filter.EventuallyEq.trans h₁' (condKernel_compProd σ ρ)
  have hκ' : κ' =ᵐ[ν.map T] ρ := by
    rw [← hν] at hκ
    have hzero := ae_iff.mp hκ
    rw [Measure.smul_apply, smul_eq_mul] at hzero
    exact ae_iff.mpr ((mul_eq_zero.mp hzero).resolve_left ha)
  filter_upwards [ae_of_ae_map hT.aemeasurable hκ'] with x hx
  simpa [κ', hTU x] using hx

end Conditioning

section RationalCylinders

open ComplexShiftLimits.EntropySpec (IsConditionalLaw completedField)
open MeasureTheory ProbabilityTheory

variable {A : Type u} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
variable {m r : ℕ}

private abbrev RationalBackground := Space × (ℚ → Torus D G)

private def rationalKernel (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (S : Finset ℚ) : Kernel (RationalBackground (D := D) (G := G)) (S → Coordinates m r) where
  toFun := fun (x : RationalBackground (D := D) (G := G)) =>
    Measure.pi fun s : S => ρ (localPrimitiveBase s.val x.1)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨B, hB, rfl⟩
    simp only [Measure.pi_pi]
    apply Finset.measurable_fun_prod
    intro s _
    apply (ρ.measurable_coe (hB s (mem_univ s))).comp
    have hZ : Measurable (fun x : RationalBackground (D := D) (G := G) =>
        primitiveResidue s.val x.1.1) := by
      change Measurable (fun x : RationalBackground (D := D) (G := G) =>
        ((primitiveSlope s.val : ℕ) • x.1.1) +
        diagonalValue (primitiveIntercept s.val))
      rw [show (fun x : RationalBackground (D := D) (G := G) =>
          ((primitiveSlope s.val : ℕ) • x.1.1) + diagonalValue (primitiveIntercept s.val)) =
          (fun x => ((primitiveSlope s.val : ℕ) : profiniteIntValue) * x.1.1 +
            diagonalValue (primitiveIntercept s.val)) by simp only [nsmul_eq_mul]]
      exact (measurable_const.mul measurable_fst.fst).add measurable_const
    exact hZ.prodMk (measurable_const.mul measurable_fst.snd)

private instance rationalKernelMarkov (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (S : Finset ℚ) : IsMarkovKernel (rationalKernel (D := D) (G := G) ρ S) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

private def rationalBlock (S : Finset ℚ) (x : RationalSample D G m r) :
    S → Coordinates m r := fun s => (x.2 s.val).2.2.1

private theorem measurable_rationalBlock (S : Finset ℚ) :
    Measurable (rationalBlock S : RationalSample D G m r → _) := by
  exact measurable_pi_iff.mpr fun s => ((measurable_pi_apply s.val).comp measurable_snd).snd.snd.fst

private theorem measurable_rationalBackground :
    Measurable (rationalBackground : RationalSample D G m r → _) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun s =>
    ((measurable_pi_apply s).comp measurable_snd).snd.snd.snd)

/-- Finite rotation tests determine the conditional laws over the complete
rotation family. The test sets include the full residue and position base. -/
theorem rationalProduct_of_cylinders
    (μ : ProbabilityMeasure (RationalSample D G m r))
    (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (htest : ∀ (S R : Finset ℚ) (U : Set Space) (B : ℚ → Set (Torus D G)),
      MeasurableSet U → (∀ s, MeasurableSet (B s)) →
      ∀ V : Set (S → Coordinates m r), MeasurableSet V →
        let event := rationalBackground ⁻¹' (U ×ˢ (R : Set ℚ).pi B)
        (μ : Measure _) (event ∩ rationalBlock S ⁻¹' V) =
          ∫⁻ x in event, Measure.pi (fun s : S => ρ (localPrimitiveBase s.val x.1)) V
            ∂(μ : Measure _)) :
    HasRationalProduct μ ρ := by
  intro S
  let C : Set (Set (ℚ → Torus D G)) :=
    squareCylinders fun _ => {U | MeasurableSet U}
  let tests : Set (Set (RationalBackground (D := D) (G := G))) :=
    image2 (· ×ˢ ·) {U | MeasurableSet U} C
  have hC_univ : univ ∈ C := ⟨∅, fun _ => univ, by simp, by simp⟩
  have hC : IsPiSystem C :=
    isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => by change MeasurableSet (univ : Set (Torus D G)); exact MeasurableSet.univ)
  let κ := rationalKernel (D := D) (G := G) ρ S
  apply (conditionalLaw_iff_compProd _ measurable_rationalBackground (measurable_rationalBlock S) κ).mpr
  apply compProd_of_cylinders _ measurable_rationalBackground (measurable_rationalBlock S)
    κ tests (MeasurableSpace.isPiSystem_measurableSet.prod hC)
  · exact generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_squareCylinders
      isCountablySpanning_measurableSet
      ⟨fun (_ : ℕ) => univ, fun _ => hC_univ, iUnion_const _⟩
  · refine ⟨univ, ?_, univ, hC_univ, univ_prod_univ⟩
    change MeasurableSet (univ : Set Space)
    exact MeasurableSet.univ
  · rintro _ ⟨U, hU, _, ⟨R, B, hB, rfl⟩, rfl⟩ V hV
    exact htest S R U B hU (fun s => hB s (mem_univ s)) V hV

end RationalCylinders


/-- A primitive argument preserves null sets for residue and positive position
when pulled back to the original positive position line. -/
theorem ae_localPrimitiveBase {P : Space → Prop} (s : ℚ)
    (hP : ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), P x) :
    ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), P (localPrimitiveBase s x) := by
  classical
  let a := (primitiveSlope s).val
  let : NeZero a := ⟨(primitiveSlope s).ne_zero⟩
  let T : Space → Space := fun x => (translateValue (primitiveIntercept s) x.1, x.2)
  let S : Set Space := univ ×ˢ Ioi 0
  have hT : MeasurePreserving T (ambientMeasure.restrict S) (ambientMeasure.restrict S) := by
    rw [show ambientMeasure.restrict S = haarValue.prod (volume.restrict (Ioi (0 : ℝ))) by
      simp [ambientMeasure, S, ← Measure.prod_restrict]]
    have h := (ResidueLimits.translationInvariant (diagonalValue (primitiveIntercept s))).prod
      (MeasurePreserving.id (volume.restrict (Ioi (0 : ℝ))))
    exact h
  have hdomain : positiveDomain 1 = S := by
    have hu : {z : profiniteIntValue | dividesValue 1 z} = univ := by
      ext z
      exact iff_true_intro (Subsingleton.elim _ _)
    rw [positiveDomain, hu]
  have hsubset : positiveDomain a ⊆ S := prod_mono (subset_univ _) Subset.rfl
  have hd := (PartialDilations.positiveDilation a 1).2.2
  rw [hdomain] at hd
  have hTs := hT.quasiMeasurePreserving.ae hP
  have hrest := (ae_mono (Measure.restrict_mono hsubset le_rfl)) hTs
  have hres := hd.quasiMeasurePreserving.ae hrest
  have hf (x : Space) : T (dilation a 1 x) = localPrimitiveBase s x := by
    have hdiv : dividesValue 1 x.1 := Subsingleton.elim _ _
    have hunit : ResidueQuotientSpec.divide 1 ⟨x.1, hdiv⟩ = x.1 := by
      simpa using ResidueQuotient.divideMul 1 ⟨x.1, hdiv⟩
    change (translateValue _ (if h : dividesValue 1 x.1 then
      ResidueQuotientSpec.rescale a 1 ⟨x.1, h⟩ else 0), ratio a 1 * x.2) = _
    rw [dite_eq_left hdiv]
    simp only [ResidueQuotientSpec.rescale, hunit]
    change (translateValue _ ((a : profiniteIntValue) * x.1), ratio a 1 * x.2) =
      (translateValue _ (a • x.1), (a : ℝ) * x.2)
    simp [nsmul_eq_mul, PartialDilationsSpec.ratio]
  exact hres.mono (fun x hx => hf x ▸ hx)

section ValuationTransport

open private mapWeak mapProdDirac mapWithConstant
  dilationPrimes dilationExponents exponentReading exponentContinuousAt actionOnExponents
  continuousActionOnExponents actionOnExponents_eq from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

variable {A : Type u} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
variable {V : ℕ → A} {m r : ℕ}

private def inverseSiteAction (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1) (d : ℕ) [NeZero d]
    (x : profiniteIntValue × ((Nat.Primes → Torus D G) × Coordinates m r)) :
    Coordinates m r :=
  coordinateAction b act
    (UnitCocycleSpec.rescalingMultiplier (primePowerLabels D G hH hOne x.2.1) 1 d x.1) x.2.2

private theorem measurable_inverseSiteAction (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1) (d : ℕ) [NeZero d] :
    Measurable (inverseSiteAction (r := r) b act hH hOne d) := by
  have h (k : dilationPrimes 1 d → ℕ × ℕ) :
      Measurable (actionOnExponents (r := r) b act hH hOne k) :=
    (continuousActionOnExponents b act hact hH hOne k).measurable
  let F := fun x : (dilationPrimes 1 d → ℕ × ℕ) ×
      ((Nat.Primes → Torus D G) × Coordinates m r) =>
    actionOnExponents b act hH hOne x.1 x.2
  have hF : Measurable F := measurable_from_prod_countable_right h
  have hm := hF.comp (((exponentReading 1 d).comp measurable_fst).prodMk measurable_snd)
  convert hm using 1
  funext x
  exact (actionOnExponents_eq b act hH hOne 1 d x.2.1 x.1 x.2.2).symm

private theorem continuousAt_inverseSiteAction (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1) (d : ℕ) [NeZero d]
    (x : profiniteIntValue × ((Nat.Primes → Torus D G) × Coordinates m r))
    (hd : dividesValue d x.1) (hx : ∀ p : Nat.Primes, x.1 p ≠ 0) :
    ContinuousAt (inverseSiteAction b act hH hOne d) x := by
  have hval := (exponentContinuousAt 1 d x.1 hd hx).comp continuous_fst.continuousAt
  have he : (fun w : profiniteIntValue × ((Nat.Primes → Torus D G) × Coordinates m r) =>
      dilationExponents 1 d w.1) =ᶠ[𝓝 x] fun _ => dilationExponents 1 d x.1 :=
    hval.eventually (mem_nhds_discrete.mpr (mem_singleton _))
  apply ((continuousActionOnExponents b act hact hH hOne
    (dilationExponents 1 d x.1)).comp continuous_snd).continuousAt.congr
  filter_upwards [he] with w hw
  rw [inverseSiteAction, ← actionOnExponents_eq, hw]
  rfl

end ValuationTransport


section FiniteWindow

open private continuousDilation mapProdDirac mapWithConstant mapWeak from
  MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation

variable {A : Type u} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
variable {V : ℕ → A} {m r : ℕ}

/-- Parameters for the finitely many rotation corrections and for the
prime-power labels of the inverse action. -/
private abbrev WindowParameters (D : LocalFactorDecomposition W) (G : ℕ → W) (R : Finset ℚ) :=
  (Nat.Primes → Torus D G) × (R → Torus D G)

private abbrev Window (D : LocalFactorDecomposition W) (G : ℕ → W) (m r : ℕ)
    (S R : Finset ℚ) := (Space × (R → Torus D G)) × (S → Coordinates m r)

private def primitiveWindow (S R : Finset ℚ) (x : RationalSample D G m r) :
    Window D G m r S R :=
  ((x.1, fun s : R => (x.2 s.val).2.2.2), rationalBlock S x)

private theorem continuous_primitiveWindow (S R : Finset ℚ) :
    Continuous (primitiveWindow S R : RationalSample D G m r → _) := by
  apply Continuous.prodMk
  · exact continuous_fst.prodMk (continuous_pi fun s : R =>
      ((continuous_apply s.val).comp continuous_snd).snd.snd.snd)
  · exact continuous_pi fun s : S =>
      ((continuous_apply s.val).comp continuous_snd).snd.snd.fst

private def integerWindow {J : Type} (e : Retained D G ≃ J)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (q : ℕ+) (S R : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val)
    (p : RotatedProductSpec.Joint J m r × WindowParameters D G R) :
    Window D G m r S R :=
  letI : NeZero q.val := ⟨q.ne_zero⟩
  let x := p.1
  ((dilation 1 q.val (x.1.1, (q.val : ℝ) * x.1.2.1),
      fun s : R => fun j => x.1.2.2 (integerSite q s.val) (e j) * (p.2.2 s j)⁻¹),
    fun s : S =>
      let d := primitiveMultiplier q s.val
      letI : NeZero d := ⟨(multiplier_pos (hq s s.property)).ne'⟩
      inverseSiteAction b act hH hOne d
        (translateValue (integerSite q s.val) x.1.1, p.2.1,
          (x.2 (integerSite q s.val)).2.2.2.1))

private def siteInput {J : Type} {R : Finset ℚ} (h : ℤ)
    (p : RotatedProductSpec.Joint J m r × WindowParameters D G R) :
    profiniteIntValue × ((Nat.Primes → Torus D G) × Coordinates m r) :=
  (translateValue h p.1.1.1, p.2.1, (p.1.2 h).2.2.2.1)

private theorem continuous_siteInput {J : Type} {R : Finset ℚ} (h : ℤ) :
    Continuous (siteInput (D := D) (G := G) (J := J) (m := m) (r := r) (R := R) h) := by
  have hpath : Continuous (fun p : RotatedProductSpec.Joint J m r × WindowParameters D G R =>
      p.1.2 h) := (continuous_apply h).comp continuous_fst.snd
  exact (continuous_fst.fst.fst.add continuous_const).prodMk
    (continuous_snd.fst.prodMk hpath.snd.snd.snd.fst)

private theorem continuous_integerWindow_background {J : Type} (e : Retained D G ≃ J)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (q : ℕ+) (S R : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val) :
    Continuous (Prod.fst ∘ integerWindow (r := r) e b act hH hOne q S R hq) := by
  let : NeZero q.val := ⟨q.ne_zero⟩
  change Continuous (fun p : RotatedProductSpec.Joint J m r × WindowParameters D G R =>
    (dilation 1 q.val (p.1.1.1, (q.val : ℝ) * p.1.1.2.1),
      fun s : R => fun j => p.1.1.2.2 (integerSite q s.val) (e j) * (p.2.2 s j)⁻¹))
  apply Continuous.prodMk
  · exact (continuousDilation 1 q.val).comp
      (continuous_fst.fst.fst.prodMk (continuous_const.mul continuous_fst.fst.snd.fst))
  · apply continuous_pi fun s : R => continuous_pi fun j => ?_
    have hp : Continuous (fun p : RotatedProductSpec.Joint J m r × WindowParameters D G R =>
        p.1.1.2.2 (integerSite q s.val) (e j)) :=
      (continuous_apply (e j)).comp
        ((continuous_apply (integerSite q s.val)).comp continuous_fst.fst.snd.snd)
    have hq' : Continuous (fun p : RotatedProductSpec.Joint J m r × WindowParameters D G R =>
        p.2.2 s j) :=
      (continuous_apply j).comp ((continuous_apply s).comp continuous_snd.snd)
    exact hp.mul hq'.inv


private theorem measurable_integerWindow {J : Type} [Countable J] (e : Retained D G ≃ J)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (q : ℕ+) (S R : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val) :
    Measurable (integerWindow (r := r) e b act hH hOne q S R hq) := by
  apply Measurable.prodMk
  · exact (continuous_integerWindow_background (r := r) e b act hH hOne q S R hq).measurable
  · apply measurable_pi_iff.mpr
    intro s
    let d := primitiveMultiplier q s.val
    let : NeZero d := ⟨(multiplier_pos (hq s s.property)).ne'⟩
    exact (measurable_inverseSiteAction (r := r) b act hact hH hOne d).comp
      (continuous_siteInput (R := R) (integerSite q s.val)).measurable

private theorem continuousAt_integerWindow {J : Type} (e : Retained D G ≃ J)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (q : ℕ+) (S R : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val)
    (p : RotatedProductSpec.Joint J m r × WindowParameters D G R)
    (hdiv : ∀ s : S, letI : NeZero (primitiveMultiplier q s.val) :=
      ⟨(multiplier_pos (hq s s.property)).ne'⟩
      dividesValue (primitiveMultiplier q s.val) (translateValue (integerSite q s.val) p.1.1.1))
    (hnz : ∀ (s : S) (l : Nat.Primes), translateValue (integerSite q s.val) p.1.1.1 l ≠ 0) :
    ContinuousAt (integerWindow e b act hH hOne q S R hq) p := by
  apply ContinuousAt.prodMk
  · exact (continuous_integerWindow_background e b act hH hOne q S R hq).continuousAt
  · apply continuousAt_pi.mpr
    intro s
    let d := primitiveMultiplier q s.val
    let : NeZero d := ⟨(multiplier_pos (hq s s.property)).ne'⟩
    have hin := continuous_siteInput (D := D) (G := G) (J := J) (m := m) (r := r)
      (R := R) (integerSite q s.val)
    exact (continuousAt_inverseSiteAction b act hact hH hOne d
       (siteInput (integerSite q s.val) p) (hdiv s) (hnz s)).comp hin.continuousAt


open private sampleDilation sampleBase from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation
open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private def integerSample {J : Type} (N : ℕ+) (t : J → ℝ) (w : J → CompletePhase)
    (p : RotatedProductSpec.PhaseIndex → Phase) (O : ℕ → RotatedProductSpec.ObservationSite m r)
    (n : ℕ) : RotatedProductSpec.Joint J m r :=
  (((n : profiniteIntValue), (n : ℝ) / (N : ℕ),
    fun h i => BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h)),
   fun h =>
    let z := (n : ℤ) + h
    ((fun i => (w i).circleExtend z,
      fun i => CoreSpec.signedExtension 1 (PhaseCorrectionsSpec.completePart (p i)) z,
      fun i => CoreSpec.signedExtension 1 (p i) z),
     CoreSpec.signedExtension (0, 0, 0, 0) O z))

private def rowWindowParameters (t : ℕ → Retained D G → ℝ)
    (q : ℕ+) (R : Finset ℚ) (i : ℕ) : WindowParameters D G R :=
  (fun p => rotationPhase D G t i p, fun s => rotationPhase D G t i (primitiveMultiplier q s.val))

private def limitWindowParameters (χ : Nat.Primes → Torus D G)
    (q : ℕ+) (R : Finset ℚ) : WindowParameters D G R :=
  (χ, fun s => limitPhase D G χ (primitiveMultiplier q s.val))

private theorem tendsto_windowParameters (t : ℕ → Retained D G → ℝ)
    (q : ℕ+) (R : Finset ℚ) (χ : Nat.Primes → Torus D G)
    (hχ : ∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p))) :
    Tendsto (rowWindowParameters t q R) atTop (𝓝 (limitWindowParameters χ q R)) := by
  exact (tendsto_pi_nhds.mpr hχ).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun s => RotatedScale.limitPhaseTendsto D G t χ hχ (primitiveMultiplier q s.val)))

private theorem integerWindow_row {J : Type} (e : Retained D G ≃ J)
    (hG : IsMultiplicative G)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (t : ℕ → Retained D G → ℝ) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (N q : ℕ+) (S R : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val)
    (hqR : ∀ s ∈ R, s.den ∣ q.val)
    (i n : ℕ) (hp : ∀ s ∈ S ∪ R, 0 < primitiveArgument s n)
    (w : J → CompletePhase) (p : RotatedProductSpec.PhaseIndex → Phase)
    (X : ℕ → Coordinates m r) :
    integerWindow e b act hH hOne q S R hq
      (integerSample (q * N) (fun j => t i (e.symm j)) w p
        (fun k => ((fun j => xi D G V L i k (b j)), X k, rotatedRow b L t i k,
          linearScaleReadings V L i k)) (q.val * n), rowWindowParameters t q R i) =
      primitiveWindow S R (((n : profiniteIntValue), (n : ℝ) / N.val), primitiveRow b L t i n) := by
  classical
  let : NeZero q.val := ⟨q.ne_zero⟩
  have hcoord : (q.val : ℝ) * ((q.val * n : ℕ) / ((q * N).val : ℝ)) =
      ((q.val * n : ℕ) : ℝ) / (N.val : ℝ) := by
    have hq₀ : (q.val : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
    rw [show (q * N).val = q.val * N.val from rfl]
    simp only [Nat.cast_mul]
    rw [← mul_div_assoc, mul_div_mul_left _ _ hq₀]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change dilation 1 q.val (((q.val * n : ℕ) : profiniteIntValue),
      (q.val : ℝ) * ((q.val * n : ℕ) / ((q * N).val : ℝ))) =
      ((n : profiniteIntValue), (n : ℝ) / N.val)
    rw [hcoord]
    have h := sampleDilation N.val 1 q.val (q.val * n) (dvd_mul_right _ _)
    simpa only [sampleBase, Nat.mul_div_cancel_left _ q.pos, one_mul] using h
  · funext s j
    have hpos := hp s.val (Finset.mem_union_right S s.property)
    have h := primitiveRotation_conditional q s.val (hqR s.val s.property) n (t i j) hpos
    change BackgroundSpec.frequencyPhase (t i (e.symm (e j)))
        (((q.val * n : ℕ) : ℤ) + integerSite q s.val) *
        (ShiftLimits.Phase.twist (t i j) (primitiveMultiplier q s.val))⁻¹ =
      CoreSpec.signedExtension 1 (rotationPhase D G t i) (primitiveArgument s.val n) j
    rw [e.symm_apply_apply, Nat.cast_mul, mul_comm, ← h]
    have hc : (((primitiveArgument s.val n).toNat : ℕ) : ℝ) =
        (primitiveArgument s.val n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos.le
    simp only [BackgroundSpec.frequencyPhase, CoreSpec.signedExtension, ite_eq_left hpos]
    change Circle.exp (t i j * Real.log (primitiveArgument s.val n : ℝ)) =
      Circle.exp (t i j * Real.log ((primitiveArgument s.val n).toNat : ℝ))
    rw [hc]
  · funext s
    let d : ℕ+ := ⟨primitiveMultiplier q s.val, multiplier_pos (hq s s.property)⟩
    let k := (primitiveArgument s.val n).toNat
    have hpos := hp s.val (Finset.mem_union_left R s.property)
    have hk : 0 < k := Int.pos_iff_toNat_pos.mp hpos
    have harg : ((q.val * n : ℕ) : ℤ) + integerSite q s.val = ((d.val * k : ℕ) : ℤ) := by
      rw [Nat.cast_mul, primitiveArgument_mul (hq s s.property), Nat.cast_mul]
      congr 1
      exact (Int.toNat_of_nonneg hpos.le).symm
    have hres : translateValue (integerSite q s.val) ((q.val * n : ℕ) : profiniteIntValue) =
        ((d.val * k : ℕ) : profiniteIntValue) := by
      simpa [ResidueSpecs.translateValue, diagonalValue, Int.cast_add] using
        congrArg (fun z : ℤ => (z : profiniteIntValue)) harg
    change inverseSiteAction b act hH hOne d.val
        (translateValue (integerSite q s.val) ((q.val * n : ℕ) : profiniteIntValue),
          (rowWindowParameters t q R i).1,
          (CoreSpec.signedExtension (0, 0, 0, 0)
            (fun k => ((fun j => xi D G V L i k (b j)), X k, rotatedRow b L t i k,
              linearScaleReadings V L i k))
            (((q.val * n : ℕ) : ℤ) + integerSite q s.val)).2.2.1) =
      CoreSpec.signedExtension 0 (rotatedRow b L t i) (primitiveArgument s.val n)
    rw [harg, hres]
    simpa only [inverseSiteAction, CoreSpec.signedExtension, rowWindowParameters, ite_eq_left hpos,
      ite_eq_left (Int.natCast_pos.mpr (Nat.mul_pos d.pos hk)), Int.toNat_natCast] using
      rotatedRow_divide hG b act hact L t hH hOne i k hk d


open scoped BigOperators in
private theorem tendsto_of_bounded_endpoint_change {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (f g : ℕ → ℕ → E) (K : ℕ) (hfg : ∀ i n, K < n → f i n = g i n)
    (μ : ProbabilityMeasure E)
    (hf : Tendsto (fun i => (ShiftLimits.ProcessSpec.uniformPrefix (N i)).map (f i))
      atTop (𝓝 μ)) :
    Tendsto (fun i => (ShiftLimits.ProcessSpec.uniformPrefix (N i)).map (g i)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hf ⊢
  intro F
  simp only [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable F.continuous.measurable.aestronglyMeasurable]
    at hf ⊢
  let If (i : ℕ) := ∫ n, F (f i n) ∂(ShiftLimits.ProcessSpec.uniformPrefix (N i) : Measure ℕ)
  let Ig (i : ℕ) := ∫ n, F (g i n) ∂(ShiftLimits.ProcessSpec.uniformPrefix (N i) : Measure ℕ)
  have hbound (i : ℕ) : ‖Ig i - If i‖ ≤ ((K : ℝ) * (2 * ‖F‖)) / (N i).val := by
    let S := Finset.Icc 1 (N i).val
    let H := S.filter (fun n => n ≤ K)
    have hsum : (∑ n ∈ S, (F (g i n) - F (f i n))) =
        ∑ n ∈ H, (F (g i n) - F (f i n)) := by
      apply (Finset.sum_subset (Finset.filter_subset _ _ ) ?_).symm
      intro n hn hnh
      have hlarge : K < n := by
        exact Nat.lt_of_not_ge fun h => hnh (Finset.mem_filter.mpr ⟨hn, h⟩)
      rw [hfg i n hlarge, sub_self]
    have hcard : H.card ≤ K := by
      have hc : H ⊆ Finset.Icc 1 K := by
        intro n hn
        obtain ⟨hnS, hnK⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnS).1, hnK⟩
      exact (Finset.card_le_card hc).trans (by simp [Nat.card_Icc])
    have hsum_bound : ‖∑ n ∈ H, (F (g i n) - F (f i n))‖ ≤ (K : ℝ) * (2 * ‖F‖) := calc
      _ ≤ ∑ n ∈ H, ‖F (g i n) - F (f i n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ H, (2 * ‖F‖) := Finset.sum_le_sum fun n _ =>
        (norm_sub_le _ _).trans (by linarith [F.norm_coe_le_norm (g i n), F.norm_coe_le_norm (f i n)])
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    simp only [Ig, If, integral_uniformPrefix, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    change ‖((N i).val : ℝ)⁻¹ * ∑ n ∈ S, (F (g i n) - F (f i n))‖ ≤ _
    rw [hsum, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
  have hzero : Tendsto (fun i => Ig i - If i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hbound
      ((tendsto_const_div_atTop_nhds_zero_nat _).comp hN)
  have hfi : Tendsto If atTop (𝓝 (∫ x, F x ∂(μ : Measure E))) := by
    convert hf F using 1
    funext i
    exact (integral_map (show Measurable (f i) from measurable_of_countable _).aemeasurable
      F.continuous.measurable.aestronglyMeasurable).symm
  change Tendsto Ig atTop _
  simpa only [sub_add_cancel, zero_add] using hzero.add hfi

private theorem tendsto_map_parameter {X E P : Type} [TopologicalSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    (ν : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hν : Tendsto ν atTop (𝓝 μ)) (p : ℕ → P) (p₀ : P) (hp : Tendsto p atTop (𝓝 p₀))
    (F : X × P → E) (hF : Measurable F)
    (ha : ∀ᵐ x ∂(μ : Measure X), ContinuousAt F (x,p₀)) :
    Tendsto (fun i => (ν i).map (fun x => F (x,p i))) atTop
      (𝓝 (μ.map (fun x => F (x,p₀)))) := by
  have hdirac : Tendsto (fun i => diracProba (p i)) atTop (𝓝 (diracProba p₀)) :=
    continuous_diracProba.continuousAt.tendsto.comp hp
  have hlim : Tendsto (fun i => (ν i).prod (diracProba (p i))) atTop
      (𝓝 (μ.prod (diracProba p₀))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hν.prodMk_nhds hdirac)
  have ha' : ∀ᵐ x ∂(μ.prod (diracProba p₀) : Measure (X × P)), ContinuousAt F x := by
    rw [mapProdDirac, ProbabilityMeasure.toMeasure_map]
    let : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
    exact (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_of_continuousAt F)).mpr ha
  simpa only [mapProdDirac, mapWithConstant _ _ hF] using
    mapWeak _ _ hlim F hF ha'


private theorem integerWindow_limit {J : Type} [Countable J] (e : Retained D G ≃ J)
    (hG : IsMultiplicative G)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (t : ℕ → Retained D G → ℝ) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (N : ℕ → ℕ+) (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (q : ℕ+) (S R : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val)
    (hqR : ∀ s ∈ R, s.den ∣ q.val)
    (w : ℕ → J → CompletePhase) (p : ℕ → RotatedProductSpec.PhaseIndex → Phase)
    (X : ℕ → ℕ → Coordinates m r)
    (χ : Nat.Primes → Torus D G)
    (hχ : ∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p)))
    (μ : ProbabilityMeasure (RationalSample D G m r)) (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
    (hμ : Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 μ))
    (hη : Tendsto (fun i => RotatedProductSpec.empirical (q * N i)
      (fun j => t i (e.symm j)) (w i) (p i)
        (fun k => ((fun j => xi D G V L i k (b j)), X i k, rotatedRow b L t i k,
          linearScaleReadings V L i k)) 0) atTop (𝓝 η))
    [NeZero q.val]
    (ha : ∀ᵐ x ∂((η : Measure (RotatedProductSpec.Joint J m r)).restrict
      {x : RotatedProductSpec.Joint J m r | dividesValue q.val x.1.1}),
      ∀ s : S, letI : NeZero (primitiveMultiplier q s.val) := ⟨(multiplier_pos (hq s s.property)).ne'⟩
        dividesValue (primitiveMultiplier q s.val) (translateValue (integerSite q s.val) x.1.1) ∧
          ∀ l : Nat.Primes, translateValue (integerSite q s.val) x.1.1 l ≠ 0) :
    Measure.map (fun x : RotatedProductSpec.Joint J m r =>
      integerWindow e b act hH hOne q S R hq (x, limitWindowParameters χ q R))
      ((q.val : ℝ≥0∞) • (η : Measure (RotatedProductSpec.Joint J m r)).restrict
      {x : RotatedProductSpec.Joint J m r | dividesValue q.val x.1.1}) =
        (μ.map (primitiveWindow S R) : Measure (Window D G m r S R)) := by
  classical
  let E := RotatedProductSpec.Joint J m r
  let F := Window D G m r S R
  let P := WindowParameters D G R
  let C : Set E := {x | dividesValue q.val x.1.1}
  let rows i := integerSample (q * N i) (fun j => t i (e.symm j)) (w i) (p i)
    (fun k => ((fun j => xi D G V L i k (b j)), X i k, rotatedRow b L t i k,
      linearScaleReadings V L i k))
  have hc : IsClopen C := (clopen_divides q).preimage continuous_fst.fst
  have hclass (i n : ℕ) : rows i n ∈ C ↔ q.val ∣ n := by
    change residueValue q.val (n : profiniteIntValue) = 0 ↔ q.val ∣ n
    rw [map_natCast]
    exact ZMod.natCast_eq_zero_iff _ _
  obtain ⟨ηC, hηC, hηClim⟩ := conditionAtMultiple q N rows C hc hclass η hη
  let transport : E × P → F := integerWindow e b act hH hOne q S R hq
  have ht : Measurable transport := measurable_integerWindow e b act hact hH hOne q S R hq
  have hat : ∀ᵐ x ∂(ηC : Measure E), ContinuousAt transport (x, limitWindowParameters χ q R) := by
    rw [hηC]
    apply Measure.ae_smul_measure _ _
    filter_upwards [ha] with x hx
    exact continuousAt_integerWindow e b act hact hH hOne q S R hq _
      (fun s => (hx s).1) (fun s => (hx s).2)
  have hpar := tendsto_windowParameters t q R χ hχ
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  let : PolishSpace E := by
    unfold E RotatedProductSpec.Joint
    infer_instance
  have hmapped := tendsto_map_parameter _ _ hηClim _ _ hpar transport ht hat
  let f (i n : ℕ) := transport (rows i (q.val * n), rowWindowParameters t q R i)
  let g (i n : ℕ) := primitiveWindow S R (((n : profiniteIntValue), (n : ℝ) / (N i).val),
    primitiveRow b L t i n)
  have hf : Tendsto (fun i => (ShiftLimits.ProcessSpec.uniformPrefix (N i)).map (f i))
      atTop (𝓝 (ηC.map (fun x => transport (x, limitWindowParameters χ q R)))) := by
    convert hmapped using 1
    funext i
    exact (probability_map_comp _ (measurable_of_countable _)
      (ht.comp (measurable_id.prodMk measurable_const))).symm
  obtain ⟨K, hK⟩ := positivePrimitiveArgument (S ∪ R)
  have hg := tendsto_of_bounded_endpoint_change N hN f g K
    (fun i n hn => integerWindow_row e hG b act hact hH hOne t L (N i) q S R hq hqR i n (hK n hn)
      (w i) (p i) (X i)) _ hf
  have hprim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (continuous_primitiveWindow S R)
  have hg' : Tendsto (fun i => (ShiftLimits.ProcessSpec.uniformPrefix (N i)).map (g i))
      atTop (𝓝 (μ.map (primitiveWindow S R))) := by
    convert hprim using 1
    funext i
    simp only [rationalEmpirical, enlargedEmpirical, enlargedCutoffNat, one_mul]
    exact (probability_map_comp _ (measurable_of_countable _)
      (continuous_primitiveWindow S R).measurable).symm
  have he := tendsto_nhds_unique hg hg'
  rw [← hηC, ← ProbabilityMeasure.toMeasure_map, he]


private theorem integerSample_baseLaw {J : Type} [Countable J]
    (M : ℕ → ℕ+) (hM : Tendsto (fun i => (M i : ℕ)) atTop atTop)
    (t : ℕ → J → ℝ) (w : ℕ → J → CompletePhase) (p : ℕ → RotatedProductSpec.PhaseIndex → Phase)
    (O : ℕ → ℕ → RotatedProductSpec.ObservationSite m r)
    (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
    (hη : Tendsto (fun i => RotatedProductSpec.empirical (M i) (t i) (w i) (p i) (O i) 0)
      atTop (𝓝 η)) :
    η.map (RotatedProductSpec.centre ∘ Prod.fst) = residuePositionLawValue := by
  have hb : Continuous (RotatedProductSpec.centre ∘ Prod.fst :
      RotatedProductSpec.Joint J m r → Space) :=
    continuous_fst.fst.prodMk continuous_fst.snd.fst
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hη hb
  apply tendsto_nhds_unique hl
  have hr := ResidueLimits.residuePosition M hM
  convert hr using 1
  funext i
  unfold RotatedProductSpec.empirical
  rw [probability_map_comp _ (measurable_of_countable _) hb.measurable]
  rfl

private theorem window_residues {J : Type} [Countable J]
    (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
    (hη : η.map (RotatedProductSpec.centre ∘ Prod.fst) = residuePositionLawValue)
    (q : ℕ+) [NeZero q.val] (S : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val) :
    ∀ᵐ x ∂((η : Measure (RotatedProductSpec.Joint J m r)).restrict
      {x : RotatedProductSpec.Joint J m r | dividesValue q.val x.1.1}),
      ∀ s : S, letI : NeZero (primitiveMultiplier q s.val) := ⟨(multiplier_pos (hq s s.property)).ne'⟩
        dividesValue (primitiveMultiplier q s.val) (translateValue (integerSite q s.val) x.1.1) ∧
          ∀ l : Nat.Primes, translateValue (integerSite q s.val) x.1.1 l ≠ 0 := by
  have hZ : (η : Measure (RotatedProductSpec.Joint J m r)).map
      (fun x : RotatedProductSpec.Joint J m r => x.1.1) = haarValue := by
    change (η : Measure (RotatedProductSpec.Joint J m r)).map
      (Prod.fst ∘ (RotatedProductSpec.centre ∘ Prod.fst)) = _
    have hcentre : Measurable (RotatedProductSpec.centre ∘ Prod.fst :
        RotatedProductSpec.Joint J m r → Space) :=
      measurable_fst.fst.prodMk measurable_fst.snd.fst
    rw [← Measure.map_map measurable_fst hcentre]
    change ((η.map (RotatedProductSpec.centre ∘ Prod.fst) : ProbabilityMeasure Space) : Measure Space).fst = _
    rw [hη]
    change (haarValue.prod positionMeasureValue).fst = _
    let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
    simp
  have hclass : ∀ᵐ x ∂((η : Measure (RotatedProductSpec.Joint J m r)).restrict
      {x : RotatedProductSpec.Joint J m r | dividesValue q.val x.1.1}),
      dividesValue q.val x.1.1 := by
    exact ae_restrict_mem ((clopen_divides q).preimage
      (continuous_fst.fst : Continuous (fun x : RotatedProductSpec.Joint J m r => x.1.1))).1.measurableSet
  rw [ae_all_iff]
  intro s
  let d := primitiveMultiplier q s.val
  let : NeZero d := ⟨(multiplier_pos (hq s s.property)).ne'⟩
  have hz : ∀ᵐ x ∂(η : Measure (RotatedProductSpec.Joint J m r)), ∀ l : Nat.Primes,
      translateValue (integerSite q s.val) x.1.1 l ≠ 0 := by
    have htrans := (ResidueLimits.translationInvariant (diagonalValue (integerSite q s.val))).quasiMeasurePreserving
    have hh := htrans.ae ResidueQuotient.coordinatesNonzero
    exact ae_of_ae_map (measurable_fst.fst.aemeasurable) (hZ.symm ▸ hh)
  filter_upwards [hclass, ae_restrict_of_ae hz] with x hx hnonzero
  let z := ResidueQuotientSpec.divide q.val ⟨x.1.1, hx⟩
  have hmul : (q.val : profiniteIntValue) * z = x.1.1 := ResidueQuotient.divideMul q.val _
  have he := congrArg Prod.fst (globalPrimitiveBase (hq s s.property) (z, 0))
  dsimp only at he
  rw [hmul] at he
  refine ⟨?_, hnonzero⟩
  rw [he]
  change residueValue d ((d : profiniteIntValue) * (localPrimitiveBase s.val (z, 0)).1) = 0
  rw [map_mul, map_natCast]
  simp


private def scaleCentre (q : ℕ+) (x : Space) : Space := (x.1, (q.val : ℝ) * x.2)

private theorem continuous_scaleCentre (q : ℕ+) : Continuous (scaleCentre q) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

private theorem scaledCentreKernel {J : Type} [Countable J] (q : ℕ+)
    (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
    (ρq : Space → ProbabilityMeasure (Coordinates m r)) (hρq : Measurable ρq)
    (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (hcentre : RotatedProductSpec.IsCentreLaw η (fun x h => (x.2 h).2.2.2.1) ρq)
    (hbase : η.map (RotatedProductSpec.centre ∘ Prod.fst) = residuePositionLawValue)
    (hmass : (ambientMeasure.restrict (window q)) ⊗ₘ ρ =
      (q.val : ℝ≥0∞) • (η.map (integerCentre q) : Measure (Space × Coordinates m r))) :
    ∀ᵐ x ∂(residuePositionLawValue : Measure Space), (ρq x : Measure _) = ρ (scaleCentre q x) := by
  let E := RotatedProductSpec.Joint J m r
  let base : E → Space := RotatedProductSpec.centre ∘ Prod.fst
  let y (x : E) := (x.2 0).2.2.2.1
  have hb : Measurable base := measurable_fst.fst.prodMk measurable_fst.snd.fst
  have hy : Measurable y := ((measurable_pi_apply 0).comp measurable_snd).snd.snd.snd.fst
  let κ : Kernel Space (Coordinates m r) := ⟨fun x => (ρq x : Measure _),
    measurable_subtype_coe.comp hρq⟩
  let : IsMarkovKernel κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (ρq x : Measure (Coordinates m r)))⟩
  have hj := (conditionalLaw_iff_compProd (η : Measure E) hb hy κ).mp hcentre
  have hb' : (η : Measure E).map base = (residuePositionLawValue : Measure Space) :=
    congrArg ProbabilityMeasure.toMeasure hbase
  rw [hb'] at hj
  let U (x : Space) : Space := (x.1, x.2 / q.val)
  have hU : Measurable U := measurable_fst.prodMk (measurable_snd.div_const _)
  have hleft : Function.LeftInverse U (scaleCentre q) := by
    intro x
    have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
    exact Prod.ext rfl (mul_div_cancel_left₀ _ hq)
  have hmass' : (q.val : ℝ≥0∞) •
      ((residuePositionLawValue : Measure Space) ⊗ₘ κ).map (Prod.map (scaleCentre q) id) =
        (ambientMeasure.restrict (window q)) ⊗ₘ ρ := by
    rw [← hj, Measure.map_map ((continuous_scaleCentre q).measurable.prodMap measurable_id)
      (hb.prodMk hy)]
    exact hmass.symm
  let : IsFiniteMeasure (ambientMeasure.restrict (window q)) := by
    constructor
    simp [ambientMeasure, window, Real.volume_Ioo]
  exact centreKernel_eq_after_scale (residuePositionLawValue : Measure Space) κ ρ q.val
    (by exact_mod_cast q.ne_zero) (continuous_scaleCentre q).measurable hU hleft _ hmass'


private theorem scaledBaseMass {J : Type} [Countable J] (q : ℕ+)
    (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
    (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (hbase : η.map (RotatedProductSpec.centre ∘ Prod.fst) = residuePositionLawValue)
    (hmass : (ambientMeasure.restrict (window q)) ⊗ₘ ρ =
      (q.val : ℝ≥0∞) • (η.map (integerCentre q) : Measure (Space × Coordinates m r))) :
    (q.val : ℝ≥0∞) • (residuePositionLawValue : Measure Space).map (scaleCentre q) =
      ambientMeasure.restrict (window q) := by
  let E := RotatedProductSpec.Joint J m r
  let base : E → Space := RotatedProductSpec.centre ∘ Prod.fst
  have hb : Measurable base := measurable_fst.fst.prodMk measurable_fst.snd.fst
  have he : Prod.fst ∘ (integerCentre q : E → Space × Coordinates m r) = scaleCentre q ∘ base := rfl
  let : IsFiniteMeasure (ambientMeasure.restrict (window q)) := by
    constructor
    simp [ambientMeasure, window, Real.volume_Ioo]
  have h := congrArg Measure.fst hmass
  rw [Measure.fst_compProd] at h
  change (ambientMeasure.restrict (window q)) = Measure.map Prod.fst
    ((q.val : ℝ≥0∞) • (η : Measure E).map (integerCentre q)) at h
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst (continuous_integerCentre q).measurable, he,
    ← Measure.map_map (continuous_scaleCentre q).measurable hb] at h
  rw [show (η : Measure E).map base = (residuePositionLawValue : Measure Space) from
    congrArg ProbabilityMeasure.toMeasure hbase] at h
  exact h.symm

private theorem ae_from_scaled_prefix {P : Space → Prop} (q : ℕ+)
    (hmass : (q.val : ℝ≥0∞) • (residuePositionLawValue : Measure Space).map (scaleCentre q) =
      ambientMeasure.restrict (window q))
    (h : ∀ᵐ x ∂(ambientMeasure.restrict (window q)), P x) :
    ∀ᵐ x ∂(residuePositionLawValue : Measure Space), P (scaleCentre q x) := by
  rw [← hmass] at h
  have hh := ae_iff.mp h
  rw [Measure.smul_apply, smul_eq_mul] at hh
  have hq : (q.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast q.ne_zero
  exact ae_of_ae_map (continuous_scaleCentre q).measurable.aemeasurable
    (ae_iff.mpr ((mul_eq_zero.mp hh).resolve_left hq))

private theorem preserve_residuePosition_translate (k : ℤ) :
    MeasurePreserving (fun x : Space => (translateValue k x.1, x.2))
      (residuePositionLawValue : Measure Space) residuePositionLawValue := by
  let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
  exact (ResidueLimits.translationInvariant (diagonalValue k)).prod (MeasurePreserving.id _)

private theorem quotientCentre (q : ℕ+) [NeZero q.val] (x : Space)
    (hx : dividesValue q.val x.1) :
    let z := dilation 1 q.val (scaleCentre q x)
    (q.val : profiniteIntValue) * z.1 = x.1 ∧ z.2 = x.2 := by
  classical
  have hd : (q.val : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  constructor
  · change (q.val : profiniteIntValue) * (if h : dividesValue q.val x.1 then
      ResidueQuotientSpec.rescale 1 q.val ⟨x.1, h⟩ else 0) = x.1
    rw [dite_eq_left hx]
    simpa [ResidueQuotientSpec.rescale] using ResidueQuotient.divideMul q.val ⟨x.1,hx⟩
  · change ratio 1 q.val * ((q.val : ℝ) * x.2) = x.2
    simp only [PartialDilationsSpec.ratio, Nat.cast_one]
    field_simp

private theorem scaled_site_eq {q : ℕ+} [NeZero q.val] {s : ℚ} (hs : s.den ∣ q.val)
    (x : Space) (hx : dividesValue q.val x.1) :
    let d := primitiveMultiplier q s
    letI : NeZero d := ⟨(multiplier_pos hs).ne'⟩
    let z := dilation 1 q.val (scaleCentre q x)
    let y := scaleCentre q (translateValue (integerSite q s) x.1, x.2)
    dividesValue d y.1 ∧ dilation 1 d y = localPrimitiveBase s z := by
  dsimp only
  let d := primitiveMultiplier q s
  let : NeZero d := ⟨(multiplier_pos hs).ne'⟩
  let z := dilation 1 q.val (scaleCentre q x)
  have hz := quotientCentre q x hx
  have he : scaleCentre q (translateValue (integerSite q s) x.1, x.2) =
      (translateValue (integerSite q s) ((q.val : profiniteIntValue) * z.1),
        (q.val : ℝ) * z.2) := by
    rw [hz.1,hz.2]
    rfl
  rw [he]
  refine ⟨?_, primitiveBase_dilate hs z⟩
  rw [globalPrimitiveBase hs]
  change residueValue d ((d : profiniteIntValue) * (localPrimitiveBase s z).1) = 0
  rw [map_mul, map_natCast]
  simp


private theorem local_factor_after_division {J : Type} [Countable J] (q : ℕ+)
    (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
    (ρq : Space → ProbabilityMeasure (Coordinates m r))
    (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (hbase : η.map (RotatedProductSpec.centre ∘ Prod.fst) = residuePositionLawValue)
    (hmass : (q.val : ℝ≥0∞) • (residuePositionLawValue : Measure Space).map (scaleCentre q) =
      ambientMeasure.restrict (window q))
    (hρ : ∀ᵐ x ∂(residuePositionLawValue : Measure Space), (ρq x : Measure _) = ρ (scaleCentre q x))
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1) (χ : Nat.Primes → Torus D G)
    {s : ℚ} (hs : s.den ∣ q.val) [NeZero q.val]
    (hcocycle : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ y ∂(ambientMeasure.restrict (positiveDomain d)),
        ρ (dilation c d y) = Measure.map (coordinateAction b act
          (UnitCocycleSpec.rescalingMultiplier (primePowerLabels D G hH hOne χ) c d y.1)) (ρ y)) :
    let d := primitiveMultiplier q s
    letI : NeZero d := ⟨(multiplier_pos hs).ne'⟩
    let h := integerSite q s
    let σ := (η : Measure (RotatedProductSpec.Joint J m r)).map Prod.fst
    ∀ᵐ x ∂σ.restrict {x : BackgroundSpec.Point J | dividesValue q.val x.1},
      (ρq (RotatedProductSpec.localBase x h) : Measure (Coordinates m r)).map
        (fun v => inverseSiteAction b act hH hOne d (translateValue h x.1, χ, v)) =
        ρ (localPrimitiveBase s (dilation 1 q.val (scaleCentre q (RotatedProductSpec.centre x)))) := by
  classical
  dsimp only
  let d := primitiveMultiplier q s
  let : NeZero d := ⟨(multiplier_pos hs).ne'⟩
  let h := integerSite q s
  let σ := (η : Measure (RotatedProductSpec.Joint J m r)).map Prod.fst
  have hnorm : σ.map RotatedProductSpec.centre = (residuePositionLawValue : Measure Space) := by
    have hc : Measurable (RotatedProductSpec.centre : BackgroundSpec.Point J → Space) :=
      measurable_fst.prodMk measurable_snd.fst
    rw [Measure.map_map hc measurable_fst]
    exact congrArg ProbabilityMeasure.toMeasure hbase
  have hshift : σ.map (fun x : BackgroundSpec.Point J => RotatedProductSpec.localBase x h) =
      (residuePositionLawValue : Measure Space) := by
    change σ.map ((fun x : Space => (translateValue h x.1, x.2)) ∘ RotatedProductSpec.centre) = _
    have hcentre : Measurable (RotatedProductSpec.centre : BackgroundSpec.Point J → Space) :=
      measurable_fst.prodMk measurable_snd.fst
    rw [← Measure.map_map (preserve_residuePosition_translate h).measurable hcentre, hnorm]
    exact (preserve_residuePosition_translate h).map_eq
  have hl : Measurable (fun x : BackgroundSpec.Point J => RotatedProductSpec.localBase x h) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd.fst
  have hp : ∀ᵐ y ∂(ambientMeasure.restrict (window q)), 0 < y.2 :=
    (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun _ hy => hy.2.1
  have hdq : MeasurableSet (positiveDomain d) :=
    (OrdinaryV89.ApDivision.image d).2.2.2.1.measurableSet.prod measurableSet_Ioi
  have hcond := (ae_restrict_iff' hdq).mp (hcocycle 1 d (Nat.coprime_one_left _))
  have hcond' := ae_restrict_of_ae (s := window q) hcond
  have hsame : ∀ᵐ x ∂σ, (ρq (RotatedProductSpec.localBase x h) : Measure _) =
      ρ (scaleCentre q (RotatedProductSpec.localBase x h)) :=
    ae_of_ae_map hl.aemeasurable (hshift.symm ▸ hρ)
  have hpush := ae_of_ae_map (μ := σ) hl.aemeasurable
    (hshift.symm ▸ ae_from_scaled_prefix q hmass hcond')
  have hpos := ae_of_ae_map (μ := σ) hl.aemeasurable
    (hshift.symm ▸ ae_from_scaled_prefix q hmass hp)
  have hclass : ∀ᵐ x ∂σ.restrict {x : BackgroundSpec.Point J | dividesValue q.val x.1},
      dividesValue q.val x.1 :=
    ae_restrict_mem (measurable_fst ((clopen_divides q).1.measurableSet))
  filter_upwards [hclass, ae_restrict_of_ae hsame, ae_restrict_of_ae hpush,
    ae_restrict_of_ae hpos] with x hx hsame hpush hpos
  have he := scaled_site_eq hs (RotatedProductSpec.centre x) hx
  have hc := hpush ⟨he.1, hpos⟩
  rw [hsame]
  exact hc.symm.trans (congrArg ρ he.2)


private def integerBlockKernel {J : Type}
    (ρq : Space → ProbabilityMeasure (Coordinates m r)) (hρq : Measurable ρq) (H : Finset ℤ) :
    Kernel (BackgroundSpec.Point J) (H → Coordinates m r) where
  toFun := fun x => Measure.pi fun h : H => (ρq (RotatedProductSpec.localBase x h.val) :
    Measure (Coordinates m r))
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨B, hB, rfl⟩
    simp only [Measure.pi_pi]
    apply Finset.measurable_fun_prod
    intro h _
    have hBh : MeasurableSet (B h) := hB h (mem_univ h)
    exact (Measure.measurable_coe hBh).comp
      (measurable_subtype_coe.comp (hρq.comp
        ((measurable_fst.add measurable_const).prodMk measurable_snd.fst)))

private instance integerBlockKernel_markov {J : Type}
    (ρq : Space → ProbabilityMeasure (Coordinates m r)) (hρq : Measurable ρq) (H : Finset ℤ) :
    IsMarkovKernel (integerBlockKernel (J := J) ρq hρq H) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

private def finiteBackgroundKernel (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (S R : Finset ℚ) : Kernel (Space × (R → Torus D G)) (S → Coordinates m r) :=
  (rationalKernel (D := D) (G := G) ρ S).comap
    (fun x => (x.1, fun _ => 1)) (measurable_fst.prodMk measurable_const)

private theorem integerWindow_conditional {J : Type} [Countable J] (e : Retained D G ≃ J)
    (b : Module.Basis (Fin m) ℂ (M D G V)) (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (q : ℕ+) [NeZero q.val] (S R : Finset ℚ) (hq : ∀ s ∈ S, s.den ∣ q.val)
    (χ : Nat.Primes → Torus D G) (η : ProbabilityMeasure (RotatedProductSpec.Joint J m r))
    (ρq : Space → ProbabilityMeasure (Coordinates m r))
    (ρ : Kernel Space (Coordinates m r)) [IsMarkovKernel ρ]
    (hproduct : RotatedProductSpec.HasLocalProduct η (fun x h => (x.2 h).2.2.2.1) ρq)
    (hbase : η.map (RotatedProductSpec.centre ∘ Prod.fst) = residuePositionLawValue)
    (hmass : (q.val : ℝ≥0∞) • (residuePositionLawValue : Measure Space).map (scaleCentre q) =
      ambientMeasure.restrict (window q))
    (hρ : ∀ᵐ x ∂(residuePositionLawValue : Measure Space),
      (ρq x : Measure (Coordinates m r)) = ρ (scaleCentre q x))
    (hcocycle : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ y ∂(ambientMeasure.restrict (positiveDomain d)),
        ρ (dilation c d y) = Measure.map (coordinateAction b act
          (UnitCocycleSpec.rescalingMultiplier (primePowerLabels D G hH hOne χ) c d y.1)) (ρ y)) :
    let P := (q.val : ℝ≥0∞) • (η : Measure (RotatedProductSpec.Joint J m r)).restrict
      {x : RotatedProductSpec.Joint J m r | dividesValue q.val x.1.1}
    let out (x : RotatedProductSpec.Joint J m r) :=
      integerWindow e b act hH hOne q S R hq (x, limitWindowParameters χ q R)
    P.map out = (P.map (Prod.fst ∘ out)) ⊗ₘ finiteBackgroundKernel ρ S R := by
  classical
  dsimp only
  let E := RotatedProductSpec.Joint J m r
  let B := BackgroundSpec.Point J
  let H := S.image (integerSite q)
  let incl (s : S) : H := ⟨integerSite q s.val, Finset.mem_image.mpr ⟨s.val,s.property,rfl⟩⟩
  have hinj : Function.Injective incl := by
    intro s s' hh
    exact (primitiveSites_conditional q S hq).1 (congrArg Subtype.val hh)
  have hsurj : Function.Surjective incl := by
    intro h
    obtain ⟨s, hs, hr⟩ := Finset.mem_image.mp h.property
    exact ⟨⟨s,hs⟩, Subtype.ext hr⟩
  let equiv : S ≃ H := Equiv.ofBijective incl ⟨hinj, hsurj⟩
  let y (x : E) (h : H) := (x.2 h.val).2.2.2.1
  have hy : Measurable y := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h.val).comp measurable_snd).snd.snd.snd.fst
  let κ := integerBlockKernel (J := J) ρq hproduct.1 H
  have hj := (conditionalLaw_iff_compProd (η : Measure E) measurable_fst hy κ).mp
    (hproduct.2.2 H)
  let A₀ := {x : B | dividesValue q.val x.1}
  let g (x : B) : Space × (R → Torus D G) :=
    (dilation 1 q.val (scaleCentre q (RotatedProductSpec.centre x)),
      fun s j => x.2.2 (integerSite q s.val) (e j) * (limitPhase D G χ (primitiveMultiplier q s.val) j)⁻¹)
  have hg : Measurable g := by
    refine ((continuousDilation 1 q.val).measurable.comp
      ((continuous_scaleCentre q).measurable.comp (measurable_fst.prodMk measurable_snd.fst))).prodMk ?_
    apply measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun j => ?_
    have hm : Measurable (fun x : B => x.2.2 (integerSite q s.val) (e j)) :=
      (measurable_pi_apply (e j)).comp
        ((measurable_pi_apply (integerSite q s.val)).comp measurable_snd.snd)
    exact hm.mul measurable_const
  let action (x : B) (s : S) (v : Coordinates m r) : Coordinates m r :=
    letI : NeZero (primitiveMultiplier q s.val) := ⟨(multiplier_pos (hq s s.property)).ne'⟩
    inverseSiteAction b act hH hOne (primitiveMultiplier q s.val)
      (translateValue (integerSite q s.val) x.1, χ, v)
  let f (x : B × (H → Coordinates m r)) (s : S) := action x.1 s (x.2 (equiv s))
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro s
    letI : NeZero (primitiveMultiplier q s.val) := ⟨(multiplier_pos (hq s s.property)).ne'⟩
    exact (measurable_inverseSiteAction (r := r) b act hact hH hOne
      (primitiveMultiplier q s.val)).comp ((measurable_fst.fst.add measurable_const).prodMk
      (measurable_const.prodMk ((measurable_pi_apply (equiv s)).comp measurable_snd)))
  let target := finiteBackgroundKernel (D := D) (G := G) ρ S R
  let : IsMarkovKernel target := by dsimp [target, finiteBackgroundKernel]; infer_instance
  have hk : ∀ᵐ x ∂((η : Measure E).map Prod.fst).restrict A₀,
      (κ x).map (fun z => f (x,z)) = target (g x) := by
    have hsite (s : S) := local_factor_after_division q η ρq ρ hbase hmass hρ b act hH hOne χ
      (hq s s.property) hcocycle
    have hall : ∀ᵐ x ∂((η : Measure E).map Prod.fst).restrict A₀, ∀ s : S,
        ((ρq (RotatedProductSpec.localBase x (integerSite q s.val)) : Measure (Coordinates m r)).map
          (action x s)) = ρ (localPrimitiveBase s.val (g x).1) :=
      ae_all_iff.mpr hsite
    filter_upwards [hall] with x hx
    let reindex (z : H → Coordinates m r) (s : S) := z (equiv s)
    have hreindex_eq : (MeasurableEquiv.piCongrLeft (fun _ : S => Coordinates m r) equiv.symm :
        (H → Coordinates m r) → (S → Coordinates m r)) = reindex := by
      funext z s
      have h := MeasurableEquiv.piCongrLeft_apply_apply equiv.symm (β := fun _ : S => Coordinates m r) z (equiv s)
      simpa [reindex] using h
    have hreindex : (κ x).map reindex =
        Measure.pi fun s : S => (ρq (RotatedProductSpec.localBase x (integerSite q s.val)) :
          Measure (Coordinates m r)) := by
      rw [← hreindex_eq]
      let measures := fun s : S => (ρq (RotatedProductSpec.localBase x (integerSite q s.val)) :
        Measure (Coordinates m r))
      have hr := Measure.pi_map_piCongrLeft equiv.symm measures
      rw [show κ x = Measure.pi (fun h => measures (equiv.symm h)) by
        change (Measure.pi fun h : H => (ρq (RotatedProductSpec.localBase x h.val) :
          Measure (Coordinates m r))) = _
        congr 1
        funext h
        have heq : integerSite q (equiv.symm h).val = h.val :=
          congrArg Subtype.val (equiv.apply_symm_apply h)
        simp [measures, heq]]
      exact hr
    have ha (s : S) : Measurable (action x s) := by
      letI : NeZero (primitiveMultiplier q s.val) := ⟨(multiplier_pos (hq s s.property)).ne'⟩
      exact (measurable_inverseSiteAction (r := r) b act hact hH hOne
        (primitiveMultiplier q s.val)).comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))
    have hmeas : Measurable (fun z : S → Coordinates m r => fun s => action x s (z s)) :=
      measurable_pi_iff.mpr fun s => (ha s).comp (measurable_pi_apply s)
    change (κ x).map ((fun z : S → Coordinates m r => fun s => action x s (z s)) ∘ reindex) = _
    have hrm : Measurable reindex := measurable_pi_iff.mpr fun s => measurable_pi_apply (equiv s)
    rw [← Measure.map_map hmeas hrm, hreindex, Measure.pi_map_pi (fun s => (ha s).aemeasurable)]
    exact congrArg Measure.pi (funext hx)
  have hm := compProd_transport (η : Measure E) measurable_fst hy κ hj A₀
    (measurable_fst ((clopen_divides q).1.measurableSet)) hg hf target hk
  change Measure.map (fun x : E => (g x.1, f (x.1, y x)))
      ((q.val : ℝ≥0∞) • ((η : Measure E).restrict (Prod.fst ⁻¹' A₀))) =
    (Measure.map (g ∘ Prod.fst)
      ((q.val : ℝ≥0∞) • ((η : Measure E).restrict (Prod.fst ⁻¹' A₀)))) ⊗ₘ target
  have hout : Measurable (fun x : E => (g x.1, f (x.1, y x))) :=
    (hg.comp measurable_fst).prodMk (hf.comp (measurable_fst.prodMk hy))
  rw [Measure.map_smul _ hout.aemeasurable]
  rw [Measure.map_smul _ (hg.comp measurable_fst).aemeasurable, Measure.compProd_smul_left]
  exact congrArg (fun M : Measure (Window D G m r S R) => (q.val : ℝ≥0∞) • M) hm


open ComponentFrequencySpec CharacterDataSpec in
set_option maxHeartbeats 900000 in
theorem rationalProducts_conditional.{uA, uF}
    (extract : simultaneousExtractionStatement.{uA,0})
    (common : commonConditionalLawStatement.{uA})
    (product : RotatedProductSpec.rotatedProductStatement.{uA}) :
    rationalProductsStatement.{uA,uF} := by
  intro A _ _ _ V Q W D G hV hQ hW hG hred m r b act hact N L hN ht
  dsimp only
  intro t Γ χ hχ hcomparisons hI hL F _ _ _ _ f target hf htarget
  have build := extractCommonKernel (A := A) (W := W) (D := D) (G := G) (V := V)
    (m := m) (r := r) extract common
  have build₁ := build hV (Q.image fun p : Nat.Primes => p.val) hQ hW hG hred b act hact
  have built := build₁ N L t χ hN ht hχ (F := F) f target hf htarget
  obtain ⟨φ, μ, ρ, hρ, hφ, hμ, htarget', hmass, hscale⟩ := built
  letI : IsMarkovKernel ρ := hρ
  refine ⟨φ, μ, ρ, hρ, hφ, hμ, htarget', hmass, hscale, ?_⟩
  obtain ⟨hH, hOne, hcocycle⟩ := hscale
  apply rationalProduct_of_cylinders (μ 1) ρ
  intro S R U B hU hB Vset hVset
  obtain ⟨q, hqall⟩ := commonDenominator (S ∪ R)
  have hq s (hs : s ∈ S) := hqall s (Finset.mem_union_left R hs)
  have hqR s (hs : s ∈ R) := hqall s (Finset.mem_union_right S hs)
  let : NeZero q.val := ⟨q.ne_zero⟩
  let N' := N ∘ φ
  let L' := L ∘ φ
  let t' := t ∘ φ
  have hN' : IsCutoffSequence (fun i => (N' i : ℕ)) :=
    ⟨fun i => (N' i).pos, hN.2.comp hφ.tendsto_atTop⟩
  have ht' : PhaseClassSpec.IsTight _ hN' (fun i => observe V (L' i)) := by
    intro ε hε
    obtain ⟨K, hK⟩ := ht ε hε
    exact ⟨K, fun i => hK (φ i)⟩
  have hlimq : Tendsto (rationalEmpirical b N' L' t' q) atTop (𝓝 (μ q)) := hμ q
  obtain ⟨htcomp, hfixed, hexcl⟩ := hcomparisons q
  let J := Fin (Fintype.card (Retained D G))
  let e : Retained D G ≃ J := Fintype.equivFin _
  let residual (r : ℕ → Retained D G → ℝ) :=
    removeComponentFrequencies
      (fun i : J => RotatedProductSpec.completePhase (phase D G (e.symm i)))
      (fun j i => r j (e.symm i))
  have hpol : BackgroundSpec.HasPolynomialFrequencyGrowth (fun i => q * N' i) t' := by
    intro j
    obtain ⟨C, hC, hbnd⟩ := htcomp j
    exact ⟨C, hC, fun i => hbnd (φ i)⟩
  have hfixed' (a : CharacterExponent J) (ha : a ∈ Γ) :
      FixedCharacterDistance (fun i => q * N' i) (fun i => characterMonomial (residual t' i) a)
        (fun _ => 0) := by
    obtain ⟨k, ξ, C, hbnd⟩ := hfixed a ha
    exact ⟨k, ξ, C, hφ.tendsto_atTop.eventually hbnd⟩
  have hexcl' (a : CharacterExponent J) (ha : a ∉ Γ) (C : ℕ) :
      ∀ᶠ i in atTop, ¬ ComparisonSucceeds (q * N' i) (characterMonomial (residual t' i) a) C :=
    hφ.tendsto_atTop.eventually (hexcl a ha C)
  obtain ⟨ψ, p, η, ρq, hψ, hη, hkept, hc, hp⟩ :=
    extractIntegerProduct product hV Q hQ hW hG hred b N' L' t' hN' ht' q (μ q) hlimq hI hL
      Γ hpol hfixed' hexcl'
  let M := N' ∘ ψ
  let L₁ := L' ∘ ψ
  let t₁ := t' ∘ ψ
  have hM : Tendsto (fun i => (M i : ℕ)) atTop atTop := hN'.2.comp hψ.tendsto_atTop
  have hMq : Tendsto (fun i => ((q * M i : ℕ+) : ℕ)) atTop atTop :=
    (enlarged_cutoff q M ⟨fun i => (M i).pos, hM⟩).2
  have hμ1 : Tendsto (rationalEmpirical b M L₁ t₁ 1) atTop (𝓝 (μ 1)) :=
    (hμ 1).comp hψ.tendsto_atTop
  have hχ₁ (p : Nat.Primes) :
      Tendsto (fun i => rotationPhase D G t₁ i p) atTop (𝓝 (χ p)) :=
    (hχ p).comp (hφ.comp hψ).tendsto_atTop
  have hηbase := integerSample_baseLaw _ hMq _ _ _ _ η hη
  have hηmass : (ambientMeasure.restrict (window q)) ⊗ₘ ρ =
      (q.val : ℝ≥0∞) • (η.map (integerCentre q) : Measure (Space × Coordinates m r)) :=
    hkept ▸ hmass q
  have hscaled := scaledBaseMass q η ρ hηbase hηmass
  have hρeq := scaledCentreKernel q η ρq hp.1 ρ hc hηbase hηmass
  have hres := window_residues η hηbase q S hq
  have hwindow :=
    integerWindow_limit e hG b act hact hH hOne t₁ L₁ M hM q S R hq hqR
      (residual t₁) p (fun i n j => RestrictedApproxSpec.rotatedXi D G V L₁ i n (b j))
      χ hχ₁ (μ 1) η hμ1 hη hres
  have hproduct :=
    integerWindow_conditional e b act hact hH hOne q S R hq χ η ρq ρ hp hηbase hscaled hρeq hcocycle
  let E := RotatedProductSpec.Joint J m r
  let transport (x : E) :=
    integerWindow e b act hH hOne q S R hq (x, limitWindowParameters χ q R)
  let P : Measure E := (q.val : ℝ≥0∞) • (η : Measure E).restrict
    {x : E | dividesValue q.val x.1.1}
  let K : Kernel (Space × (R → Torus D G)) (S → Coordinates m r) := finiteBackgroundKernel ρ S R
  let : IsMarkovKernel K := by dsimp [K, finiteBackgroundKernel]; infer_instance
  have hwin : P.map transport = (μ 1 : Measure (RationalSample D G m r)).map (primitiveWindow S R) :=
    hwindow
  have hprod : P.map transport = (P.map (Prod.fst ∘ transport)) ⊗ₘ K := hproduct
  have hpr := (continuous_primitiveWindow (D := D) (G := G) (m := m) (r := r) S R).measurable
  have hout : Measurable transport :=
    (measurable_integerWindow (r := r) e b act hact hH hOne q S R hq).comp
      (measurable_id.prodMk measurable_const)
  have hmapped : (μ 1 : Measure (RationalSample D G m r)).map (primitiveWindow S R) =
      ((μ 1 : Measure (RationalSample D G m r)).map (Prod.fst ∘ primitiveWindow S R)) ⊗ₘ K := by
    have hm := congrArg (Measure.map (Prod.fst : Window D G m r S R → _)) hwin
    rw [Measure.map_map measurable_fst hout, Measure.map_map measurable_fst hpr] at hm
    rw [← hwin, hprod, hm]
  let U' : Set (Space × (R → Torus D G)) := U ×ˢ (univ.pi fun s : R => B s.val)
  have hU' : MeasurableSet U' := hU.prod (MeasurableSet.univ_pi fun s => hB s.val)
  let event : Set (RationalSample D G m r) :=
    rationalBackground ⁻¹' (U ×ˢ (R : Set ℚ).pi B)
  have hpre : ((Prod.fst ∘ primitiveWindow S R) ⁻¹' U') = event := by
    ext x
    simp [primitiveWindow, rationalBackground, Set.mem_pi, U', event]
  have hbox : primitiveWindow S R ⁻¹' (U' ×ˢ Vset) = event ∩ rationalBlock S ⁻¹' Vset := by
    rw [Set.prod_eq, preimage_inter, ← preimage_comp, ← preimage_comp, hpre]
    rfl
  have he := congrArg (fun ν : Measure (Window D G m r S R) => ν (U' ×ˢ Vset)) hmapped
  rw [Measure.map_apply hpr (hU'.prod hVset), Measure.compProd_apply_prod hU' hVset,
    Measure.restrict_map (measurable_fst.comp hpr) hU',
    lintegral_map (K.measurable_coe hVset) (measurable_fst.comp hpr), hbox, hpre] at he
  exact he

end FiniteWindow

end

end ArithmeticShiftLaws.RationalProducts

universe v8_closure_a130c1e6d05c84af_u0 v8_closure_a130c1e6d05c84af_u1
theorem _root_.«ArithmeticShiftLaws».«RationalProducts».«primitiveRecovery» : _root_.«ArithmeticShiftLaws».«RationalProductsSpec».«primitiveRecoveryStatement».{v8_closure_a130c1e6d05c84af_u0} :=
  @_root_.«ArithmeticShiftLaws».«RationalProducts».«primitiveRecovery_conditional».{v8_closure_a130c1e6d05c84af_u0}
theorem _root_.«ArithmeticShiftLaws».«RationalProducts».«primitiveRotation» : _root_.«ArithmeticShiftLaws».«RationalProductsSpec».«primitiveRotationStatement» :=
  @_root_.«ArithmeticShiftLaws».«RationalProducts».«primitiveRotation_conditional»
theorem _root_.«ArithmeticShiftLaws».«RationalProducts».«primitiveSites» : _root_.«ArithmeticShiftLaws».«RationalProductsSpec».«primitiveSitesStatement» :=
  @_root_.«ArithmeticShiftLaws».«RationalProducts».«primitiveSites_conditional»
theorem _root_.«ArithmeticShiftLaws».«RationalProducts».«rationalProducts» : _root_.«ArithmeticShiftLaws».«RationalProductsSpec».«rationalProductsStatement».{v8_closure_a130c1e6d05c84af_u0, v8_closure_a130c1e6d05c84af_u1} :=
  @_root_.«ArithmeticShiftLaws».«RationalProducts».«rationalProducts_conditional».{v8_closure_a130c1e6d05c84af_u0, v8_closure_a130c1e6d05c84af_u1} (@_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«simultaneousExtraction».{v8_closure_a130c1e6d05c84af_u0, 0}) (@_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«commonConditionalLaw».{v8_closure_a130c1e6d05c84af_u0}) (@_root_.«ArithmeticShiftLaws».«RotatedProduct».«rotatedProduct».{v8_closure_a130c1e6d05c84af_u0})
