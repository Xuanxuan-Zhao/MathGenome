import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CommonF
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VectorRecovery
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReduction
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ExtendedOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalNoise
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.CommonF

open CommonFSpec CoreSpec ResidueSpecs RetainedModuleSpec PartialDilationsSpec ExtendedOrbitSpec
open RationalProductsSpec RationalNoiseSpec ScaleReadingsSpec

noncomputable section

universe u

set_option synthInstance.maxSize 2048

theorem retainedData_conditional : retainedDataStatement.{u} := by
  classical
  intro A _ _ _ V hV
  obtain ⟨P, hP, _⟩ := exists_minimal_stablePrimeSet V
  let Q : Finset Nat.Primes := P.attach.map
    ⟨fun p : ↥P => ⟨p.val, hP.1 p.val p.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  have hQ : Q.image (fun p => p.val) = P := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x, _, he⟩ := Finset.mem_map.mp hq
      exact (congrArg (fun t : Nat.Primes => t.val) he) ▸ x.property
    · intro hp
      exact Finset.mem_image.mpr ⟨⟨p, hP.1 p hp⟩,
        Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  obtain ⟨W, hW⟩ := exists_stableSubalgebra V P hV hP
  obtain h | ⟨D, G, hG, hred⟩ := RetainedModule.stableData V P W hV hP hW
  · exact Or.inl h
  · refine Or.inr ⟨Q, W, D, G, ?_, ?_, hG, ?_⟩
    · rwa [hQ]
    · rwa [hQ]
    · simpa only [hQ] using hred

theorem vectorDimension_conditional : vectorDimensionStatement.{u} := by
  intro A _ _ _ W D G V r
  exact RetainedModule.dimension V W D G r

theorem rational_conditional
    (sampling : RationalNoiseSpec.rationalNoiseStatement.{u}) : rationalStatement.{u} :=
  sampling

theorem affineReading_conditional : affineReadingStatement.{u} := by
  intro E _ default row a c d b n
  obtain ⟨hm, h⟩ := ArithmeticShiftLaws.affine_eq_gcd_mul_primitiveArgument a b
  let m : ℕ+ := ⟨_, hm⟩
  refine ⟨m, rfl, ?_⟩
  rw [h n]
  exact ArithmeticShiftLaws.signedScaleReading_mul default row c m d _

theorem zero_conditional : zeroStatement.{u} := by
  intro A _ _ _ V r L i s c d n
  unfold ScaleReadingsSpec.primitiveReading ScaleReadingsSpec.signedScaleReading CoreSpec.signedExtension
  split
  · exact VectorRecovery.zeroAlgebra V L i _ c d
  · rfl

open RotatedScaleSpec
open private translate_units_mul from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbitClosure
open private twist_zero from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup

private theorem trivialRotation {A : Type u} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (i n : ℕ) : rotationPhase D G 0 i n = 1 := by
  funext j
  change ShiftLimits.Phase.twist 0 n = 1
  rw [twist_zero]
  rfl

private theorem rotatedRow_zero {A : Type u} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (i n : ℕ) :
    rotatedRow b L 0 i n = fun k => xi D G V L i n (b k) := by
  funext k
  change rotatedObservation D G V L 0 i n (b k) = RetainedModuleSpec.xi D G V L i n (b k)
  simp only [rotatedObservation, RetainedModuleSpec.xi, RotatedScaleSpec.rotation,
    trivialRotation, map_one, inv_one, Units.val_one, mul_one]

open LawOrbitSpec OrbitCoordinatesSpec

private theorem toPositiveFixedLaw {B : Type u} {E : Type} [CommRing B] [Algebra ℂ B]
    [FiniteDimensional ℂ B] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (orbit : positiveOrbitStatement.{u, 0}) (A : UnitCocycleSpec.PrimePowerLabels B)
    (ρ : Kernel Space E) [IsMarkovKernel ρ]
    (hρ : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
        ρ (dilation c d x) = UnitCocycleSpec.pushLaw (ρ x)
          (UnitCocycleSpec.rescalingMultiplier A c d x.1)) : PositiveFixedLaw B E ρ := by
  classical
  obtain ⟨S, hS, hzero, h⟩ := orbit A ρ hρ
  refine ⟨S, hS, hzero, ?_⟩
  intro hne
  dsimp only at h
  obtain ⟨ν, K, hK, a, d, q, _, hcompact, hstab, γ, ψ, F, k, _, _, _, _, _, hm, _, hlaw⟩ := h hne
  let D := imageAlgebra S
  letI : K.Normal := hK
  let f := fun x => CompensatedSeriesSpec.translate γ ψ F x + k
  let O := Set.range (fun g : Dˣ => LawOrbitSpec.translate D ν (g : D))
  have heq (g t : Dˣ) :
      LawOrbitSpec.translate D ν (g : D) = LawOrbitSpec.translate D ν (t : D) ↔
        (QuotientGroup.mk g : Dˣ ⧸ K) = QuotientGroup.mk t := by
    rw [QuotientGroup.eq_iff_div_mem, hstab]
    constructor
    · intro hgt
      have hh := congrArg (fun μ => LawOrbitSpec.translate D μ (↑t⁻¹ : D)) hgt
      rwa [translate_units_mul, translate_units_mul, inv_mul_cancel, Units.val_one,
        LawOrbitClosure.translate_one, mul_comm t⁻¹ g, ← div_eq_mul_inv] at hh
    · intro hgt
      have hh := congrArg (fun μ => LawOrbitSpec.translate D μ (t : D)) hgt
      rw [translate_units_mul] at hh
      have he : t * (g / t) = g := by rw [mul_comm, div_mul_cancel]
      rwa [he] at hh
  let proj (g : Dˣ) : O := ⟨LawOrbitSpec.translate D ν (g : D), g, rfl⟩
  let toOrbit : Dˣ ⧸ K → O := fun x =>
    Quotient.liftOn x proj fun g t hgt =>
      Subtype.ext ((heq g t).2 (Quotient.sound hgt))
  let e : Dˣ ⧸ K ≃ O := Equiv.ofBijective toOrbit ⟨by
    intro x y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective y
    intro ht
    exact (heq g t).mp (congrArg Subtype.val ht), by
    rintro ⟨_, g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩⟩
  let b : Space → Dˣ ⧸ K := fun x => q.symm (Multiplicative.ofAdd (f x))
  have hb : @Measurable _ _ _ (borel _) b := by
    letI : MeasurableSpace (Dˣ ⧸ K) := borel _
    letI : BorelSpace (Dˣ ⧸ K) := ⟨rfl⟩
    letI : MeasurableSpace (Multiplicative (GStar a d)) := borel _
    letI : BorelSpace (Multiplicative (GStar a d)) := ⟨rfl⟩
    exact q.continuous_symm.measurable.comp
      ((show Continuous (Multiplicative.ofAdd : GStar a d → _) from continuous_id).measurable.comp hm)
  refine ⟨ν, K, hK, hcompact, hstab, b, e, hb, fun _ => rfl, ?_⟩
  filter_upwards [hlaw] with z hz
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (b z)
  rw [← hg]
  exact hz g (by rw [hg]; exact congrArg Multiplicative.toAdd (q.apply_symm_apply _))

open private probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private prefix_mass from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VectorRecovery

private theorem prefix_ae_pos (k : ℕ+) :
    ∀ᵐ n ∂(uniformPrefix k.val k.pos : Measure ℕ), 0 < n := by
  rw [ae_iff, prefix_mass]
  have h : {n : ℕ | ¬ 0 < n} ∩ Icc 1 k.val = ∅ := by
    ext n
    simp
  rw [h]
  simp

private theorem map_prefix_eq {X : Type} [MeasurableSpace X] (k : ℕ+)
    {f g : ℕ → X} (h : ∀ n, 0 < n → f n = g n) :
    (uniformPrefix k.val k.pos).map f = (uniformPrefix k.val k.pos).map g := by
  apply Subtype.ext
  change Measure.map f _ = Measure.map g _
  exact Measure.map_congr ((prefix_ae_pos k).mono h)

private theorem extractUnrotated {A : Type u} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W)
    (hV : IsMultiplicative V)
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)))
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)))
    (hG : IsMultiplicative G)
    (hred : ∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n)
    {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (hN : IsCutoffSequence (fun i => (N i : ℕ)))
    (ht : PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)))
    (extract : simultaneousExtractionStatement.{u, 0}) :
    ∃ (φ : ℕ → ℕ) (P : ℕ+ → ProbabilityMeasure (RationalSample D G m r)),
      StrictMono φ ∧ ∀ q, Tendsto (rationalEmpirical b (N ∘ φ) (L ∘ φ) 0 q) atTop (𝓝 (P q)) := by
  classical
  have hχ (p : Nat.Primes) :
      Tendsto (fun i => rotationPhase D G 0 i p) atTop (𝓝 1) := by
    simp only [trivialRotation]
    exact tendsto_const_nhds
  let marks : ℕ → ℕ → PUnit := fun _ _ => PUnit.unit
  have hm (q : ℕ+) : ExtractSpec.TightLaws
      (fun i => (enlargedEmpirical N marks q i).map Prod.snd) :=
    IsTightMeasureSet.of_compactSpace
  obtain ⟨φ, P, hφ, hP, _⟩ :=
    extract V hV _ hQ W hW D G hG hred b N L 0 (fun _ => 1) hN ht hχ marks hm
  let f : Space × ((ℚ → PrimitiveData D G m r) × PUnit) → RationalSample D G m r :=
    fun x => (x.1, x.2.1)
  have hf : Continuous f := continuous_fst.prodMk continuous_snd.fst
  refine ⟨φ, fun q => (P q).map f, hφ, fun q => ?_⟩
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hP q) hf).congr ?_
  intro i
  dsimp only [Function.comp_apply, rationalEmpirical, enlargedEmpirical]
  rw [probability_map_comp _ (measurable_of_countable _) hf.measurable]
  rfl

/-- A fixed translation of the integer interval changes bounded tests by
an endpoint term that tends to zero. -/
private theorem shiftedPrefixTendsto {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (N : ℕ → ℕ+) (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (g : ℕ → ℤ → X) (h : ℤ) (μ : ProbabilityMeasure X)
    (hμ : Tendsto (fun i => (uniformPrefix (N i).val (N i).pos).map
      (fun n : ℕ => g i n)) atTop (𝓝 μ)) :
    Tendsto (fun i => (uniformPrefix (N i).val (N i).pos).map
      (fun n : ℕ => g i ((n : ℤ) + h))) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hμ ⊢
  intro f
  have funMap (i : ℕ) (j : ℤ) :
      (∫ x, f x ∂((uniformPrefix (N i).val (N i).pos).map
        (fun n : ℕ => g i ((n : ℤ) + j)) : Measure X)) =
        ∫ n : ℕ, f (g i ((n : ℤ) + j)) ∂(uniformPrefix (N i).val (N i).pos : Measure ℕ) := by
    change (∫ x, f x ∂Measure.map _ _) = _
    exact integral_map (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable
  have hbound (i : ℕ) :
      ‖(∫ x, f x ∂((uniformPrefix (N i).val (N i).pos).map
        (fun n : ℕ => g i ((n : ℤ) + h)) : Measure X)) -
        (∫ x, f x ∂((uniformPrefix (N i).val (N i).pos).map
        (fun n : ℕ => g i n) : Measure X))‖ ≤
        2 * (h.natAbs : ℝ) * ‖f‖ / (N i : ℕ) := by
    have hf0 := funMap i 0
    simp only [add_zero] at hf0
    rw [funMap, hf0]
    exact ShiftLimits.uniformPrefix_translation_bound
      (N i) h (fun j => f (g i j)) ‖f‖ (fun j => f.norm_coe_le_norm _)
  have hh := hμ f
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (2 * (h.natAbs : ℝ) * ‖f‖)).comp hN
  have hdiff := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound hz)
  simpa using hdiff.add hh

/-- A continuous change of coordinates with a deterministic parameter
converging to a constant commutes with the probability limit. -/
private theorem mapTendstoWithParameter {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ℕ → ProbabilityMeasure X) (P : ProbabilityMeasure X)
    (hμ : Tendsto μ atTop (𝓝 P)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (f : X × ℝ → Y) (hf : Continuous f) :
    Tendsto (fun i => (μ i).map (fun x => f (x, δ i))) atTop
      (𝓝 (P.map (fun x => f (x, 0)))) := by
  have heq (p : ProbabilityMeasure X) (t : ℝ) :
      (p.prod (diracProba t)).map f = p.map (fun x => f (x, t)) := by
    apply Subtype.ext
    change Measure.map f ((p : Measure X).prod (Measure.dirac t)) = Measure.map (fun x => f (x, t)) p
    rw [Measure.prod_dirac]
    exact Measure.map_map hf.measurable (show Measurable (fun x : X => (x, t)) from
      measurable_id.prodMk measurable_const)
  have hδ' := (continuous_diracProba (X := ℝ)).continuousAt.tendsto.comp hδ
  have hp := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hδ')
  simpa only [heq, Function.comp_apply] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hf

private theorem prefixMultipleIntegral (q N : ℕ+) (g : ℕ → ℝ) :
    (∫ n, g (q.val * n) ∂(uniformPrefix N.val N.pos : Measure ℕ)) =
      (q.val : ℝ) * ∫ n, (if q.val ∣ n then g n else 0)
        ∂(uniformPrefix (q * N).val (q * N).pos : Measure ℕ) := by
  classical
  rw [← prefixAverage_eq_integral, ← prefixAverage_eq_integral]
  have hsum : (∑ n ∈ Finset.Icc 1 N.val, g (q.val * n)) =
      ∑ n ∈ (Finset.Icc 1 (q * N).val).filter (fun n => q.val ∣ n), g n := by
    refine Finset.sum_bij (fun n _ => q.val * n) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos q.pos hn1
      · exact Nat.mul_le_mul_left _ hnN
    · intro n _ m _ hnm
      exact Nat.eq_of_mul_eq_mul_left q.pos hnm
    · intro n hn
      obtain ⟨h, k, rfl⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp h
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra! hk
        simpa [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)] using h1
      · exact Nat.le_of_mul_le_mul_left hN q.pos
    · intros
      rfl
  change (∑ n ∈ Finset.Icc 1 N.val, g (q.val * n)) / (N.val : ℝ) =
    (q.val : ℝ) * ((∑ n ∈ Finset.Icc 1 (q * N).val, if q.val ∣ n then g n else 0) /
      ((q * N).val : ℝ))
  rw [← Finset.sum_filter, ← hsum]
  change _ / (N.val : ℝ) = (q.val : ℝ) * (_ / ((q.val * N.val : ℕ) : ℝ))
  push_cast
  have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hN : (N.val : ℝ) ≠ 0 := by exact_mod_cast N.ne_zero
  field_simp

/-- Read a clopen progression in an enlarged prefix. The unnormalized
restriction is multiplied by the index of the progression. -/
private theorem prefixMultipleLimit {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : ℕ+) (N : ℕ → ℕ+) (g : ℕ → ℕ → Y) (f : Y → X) (hf : Continuous f)
    (C : Set Y) (hC : IsClopen C) (hmem : ∀ i n, g i n ∈ C ↔ q.val ∣ n)
    (P : ProbabilityMeasure X) (μ : ProbabilityMeasure Y)
    (hP : Tendsto (fun i => (uniformPrefix (N i).val (N i).pos).map
      (fun n => f (g i (q.val * n)))) atTop (𝓝 P))
    (hμ : Tendsto (fun i => (uniformPrefix (q * N i).val (q * N i).pos).map
      (g i)) atTop (𝓝 μ)) :
    (P : Measure X) = (q.val : ℝ≥0∞) • Measure.map f ((μ : Measure Y).restrict C) := by
  letI : IsFiniteMeasure (Measure.map f ((μ : Measure Y).restrict C)) :=
    Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure ((q.val : ℝ≥0∞) • Measure.map f ((μ : Measure Y).restrict C)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro v
  let w : BoundedContinuousFunction Y ℝ := BoundedContinuousFunction.indicator C hC * v.compContinuous ⟨f, hf⟩
  have hw (y : Y) : w y = C.indicator (fun y => v (f y)) y := by
    by_cases hy : y ∈ C <;> simp [w, BoundedContinuousFunction.indicator, hy]
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) v
  have hlim' := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) w).const_mul (q.val : ℝ)
  have htest (i : ℕ) :
      (∫ x, v x ∂((uniformPrefix (N i).val (N i).pos).map
        (fun n => f (g i (q.val * n))) : Measure X)) =
      (q.val : ℝ) * ∫ y, w y ∂((uniformPrefix (q * N i).val (q * N i).pos).map
        (g i) : Measure Y) := by
    change (∫ x, v x ∂Measure.map _ _) = _ * ∫ y, w y ∂Measure.map _ _
    rw [integral_map (measurable_of_countable _).aemeasurable v.continuous.aestronglyMeasurable,
        integral_map (measurable_of_countable _).aemeasurable w.continuous.aestronglyMeasurable]
    simpa only [hw, Set.indicator, hmem] using
      prefixMultipleIntegral q (N i) (fun n => v (f (g i n)))
  rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    integral_map hf.measurable.aemeasurable v.continuous.aestronglyMeasurable]
  have hwlim : (∫ y, w y ∂(μ : Measure Y)) = ∫ y in C, v (f y) ∂(μ : Measure Y) := by
    simp_rw [hw]
    exact integral_indicator hC.1.measurableSet
  rw [hwlim] at hlim'
  exact tendsto_nhds_unique hlim (hlim'.congr fun i => (htest i).symm)

private abbrev SiteData (m r : ℕ) :=
  Space × (ScaleEquationSpec.Coordinates m r × RationalNoiseSpec.Readings r)

private def siteData {A : Type u} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (s : ℚ) (x : RationalSample D G m r) : SiteData m r :=
  (localPrimitiveBase s x.1, vector x s, readings x s)

private theorem continuousSiteData {A : Type u} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (s : ℚ) : Continuous (siteData (D := D) (G := G) (m := m) (r := r) s) := by
  unfold siteData localPrimitiveBase ScaleReadingsSpec.primitiveResidue ScaleReadingsSpec.primitivePosition
    ResidueSpecs.translateValue RationalNoiseSpec.vector RationalNoiseSpec.readings
  fun_prop

private theorem primitiveArgument_int (j n : ℤ) :
    ScaleReadingsSpec.primitiveArgument (j : ℚ) n = n + j := by
  simp [ScaleReadingsSpec.primitiveArgument, ScaleReadingsSpec.primitiveSlope,
    ScaleReadingsSpec.primitiveIntercept]

private theorem primitiveBase_int (j : ℤ) (x : Space) :
    localPrimitiveBase (j : ℚ) x = (translateValue j x.1, x.2) := by
  simp [localPrimitiveBase, ScaleReadingsSpec.primitiveResidue,
    ScaleReadingsSpec.primitivePosition, ScaleReadingsSpec.primitiveIntercept, ScaleReadingsSpec.primitiveSlope]

private theorem enlargedSiteTendsto {A : Type u} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (q : ℕ+) (P : ProbabilityMeasure (RationalSample D G m r))
    (hP : Tendsto (rationalEmpirical b N L 0 q) atTop (𝓝 P)) (j : ℤ) :
    Tendsto (fun i => (rationalEmpirical b N L 0 q i).map (siteData (j : ℚ))) atTop
      (𝓝 (P.map (siteData 0))) := by
  let g (i : ℕ) (k : ℤ) : SiteData m r :=
    ((diagonalValue k, (k : ℝ) / (N i : ℕ)),
      CoreSpec.signedExtension 0 (fun n l => xi D G V L i n (b l)) k,
      fun c d => ScaleReadingsSpec.signedScaleReading 0 c d (observe V (L i)) k)
  let sample (i n : ℕ) := (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)), primitiveRow b L 0 i n)
  let move (y : SiteData m r × ℝ) : SiteData m r :=
    ((y.1.1.1, y.1.1.2 - y.2), y.1.2)
  have hmove : Continuous move := by unfold move; fun_prop
  have hrow (i n : ℕ) (k : ℤ) :
      siteData (k : ℚ) (sample i n) = move (g i ((n : ℤ) + k), (k : ℝ) / (N i : ℕ)) := by
    unfold siteData
    rw [primitiveBase_int]
    have hz : translateValue k (n : profiniteIntValue) = diagonalValue ((n : ℤ) + k) := by
      simp [ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
    have hu : ((n : ℝ) + (k : ℝ)) / (N i : ℕ) - (k : ℝ) / (N i : ℕ) =
        (n : ℝ) / (N i : ℕ) := by rw [add_div, add_sub_cancel_right]
    simp only [sample, g, move, RationalNoiseSpec.vector, RationalNoiseSpec.readings,
      primitiveRow, ScaleReadingsSpec.primitiveReading, primitiveArgument_int, Int.cast_add,
      Int.cast_natCast, hz, hu]
  have hm (i : ℕ) (j : ℤ) :
      (rationalEmpirical b N L 0 q i).map (siteData (j : ℚ)) =
        (uniformPrefix (q * N i).val (q * N i).pos).map
          (fun n : ℕ => move (g i ((n : ℤ) + j), (j : ℝ) / (N i : ℕ))) := by
    unfold rationalEmpirical enlargedEmpirical
    rw [probability_map_comp _ (measurable_of_countable _) (continuousSiteData (j : ℚ)).measurable]
    exact congrArg (fun f => (uniformPrefix (q * N i).val (q * N i).pos).map f) (funext fun n => hrow i n j)
  have hzero := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP (continuousSiteData 0)
  have hzero' : Tendsto (fun i => (uniformPrefix (q * N i).val (q * N i).pos).map
      (fun n : ℕ => g i n)) atTop (𝓝 (P.map (siteData 0))) := by
    refine hzero.congr fun i => ?_
    simpa only [Rat.intCast_zero, Int.cast_zero, zero_div, add_zero, move, sub_zero, Prod.eta] using hm i 0
  have hqN : Tendsto (fun i => (q * N i : ℕ+).val) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (N i).val q.pos) hN
  have hshift := shiftedPrefixTendsto (fun i => q * N i) hqN g j _ hzero'
  have hδ : Tendsto (fun i => (j : ℝ) / (N i : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).comp hN
  have ht := mapTendstoWithParameter _ _ hshift _ hδ move hmove
  have hmap (p : ProbabilityMeasure (SiteData m r)) :
      p.map (fun y => move (y, 0)) = p := by
    apply Subtype.ext
    change Measure.map (fun y => move (y, 0)) (p : Measure _) = _
    rw [show (fun y : SiteData m r => move (y, 0)) = id by
      funext y; simp [move], Measure.map_id]
    rfl
  rw [hmap] at ht
  refine ht.congr ?_
  intro i
  rw [hm, probability_map_comp _ (measurable_of_countable _)
    (show Measurable (fun x : SiteData m r => move (x, (j : ℝ) / (N i : ℕ))) from
      hmove.measurable.comp (measurable_id.prodMk measurable_const))]
  rfl

private def residueClass (s : ℚ) : Set Space :=
  letI : NeZero (ScaleReadingsSpec.primitiveSlope s).val := ⟨(ScaleReadingsSpec.primitiveSlope s).ne_zero⟩
  {x | residueValue (ScaleReadingsSpec.primitiveSlope s).val x.1 = (s.num : ZMod s.den)}

private theorem clopenResidueClass (s : ℚ) : IsClopen (residueClass s) := by
  letI : NeZero s.den := ⟨s.den_ne_zero⟩
  exact (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber s.den (s.num : ZMod s.den)).preimage continuous_fst

private theorem enlargedPrefix_one (N : ℕ+) :
    CoreSpec.uniformPrefix (enlargedCutoffNat N 1).val (enlargedCutoffNat N 1).pos =
      CoreSpec.uniformPrefix N.val N.pos :=
  congrArg (fun k : ℕ+ => CoreSpec.uniformPrefix k.val k.pos) (one_mul N)

private theorem primitiveSiteRestriction {A : Type u} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (P : ℕ+ → ProbabilityMeasure (RationalSample D G m r))
    (hP : ∀ q, Tendsto (rationalEmpirical b N L 0 q) atTop (𝓝 (P q))) (s : ℚ) :
    let q := ScaleReadingsSpec.primitiveSlope s
    ((P 1).map (siteData s) : Measure (SiteData m r)) =
      (q.val : ℝ≥0∞) • (((P q).map (siteData 0) : Measure (SiteData m r)).restrict
        (Prod.fst ⁻¹' residueClass s)) := by
  let q := ScaleReadingsSpec.primitiveSlope s
  let j := s.num
  letI : NeZero q.val := ⟨q.ne_zero⟩
  let sample (i n : ℕ) := (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)), primitiveRow b L 0 i n)
  let g (i n : ℕ) := siteData (j : ℚ) (sample i n)
  have hg (i n : ℕ) : g i n ∈ Prod.fst ⁻¹' residueClass s ↔ q.val ∣ n := by
    change (siteData (j : ℚ) (sample i n)).1 ∈ residueClass s ↔ _
    change localPrimitiveBase (j : ℚ) (sample i n).1 ∈ residueClass s ↔ _
    rw [primitiveBase_int]
    change residueValue q.val (translateValue j (n : profiniteIntValue)) = (j : ZMod q.val) ↔ _
    rw [ResidueSpecs.translateValue, ResidueSpecs.diagonalValue, map_add, map_intCast,
      add_eq_right, map_natCast, ZMod.natCast_eq_zero_iff]
  have hs (i n : ℕ) : siteData s (sample i n) = g i (q.val * n) := by
    have harg : ScaleReadingsSpec.primitiveArgument s (n : ℤ) =
        ScaleReadingsSpec.primitiveArgument (j : ℚ) ((q.val * n : ℕ) : ℤ) := by
      rw [primitiveArgument_int, Int.natCast_mul]
      rfl
    have hbase : localPrimitiveBase s (sample i n).1 =
        localPrimitiveBase (j : ℚ) (sample i (q.val * n)).1 := by
      rw [primitiveBase_int]
      unfold localPrimitiveBase ScaleReadingsSpec.primitiveResidue ScaleReadingsSpec.primitivePosition
      change (translateValue j (q.val • (n : profiniteIntValue)),
        (q.val : ℝ) * ((n : ℝ) / (N i : ℕ))) =
        (translateValue j ((q.val * n : ℕ) : profiniteIntValue),
          ((q.val * n : ℕ) : ℝ) / (N i : ℕ))
      simp only [Nat.cast_mul, nsmul_eq_mul, mul_div_assoc]
    unfold siteData g
    rw [hbase]
    simp only [siteData, sample, RationalNoiseSpec.readings, RationalNoiseSpec.vector, primitiveRow,
      ScaleReadingsSpec.primitiveReading, harg]
  have ht : Tendsto (fun i => (uniformPrefix (N i).val (N i).pos).map
      (fun n => g i (q.val * n))) atTop (𝓝 ((P 1).map (siteData s))) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hP 1)
      (continuousSiteData s)).congr ?_
    intro i
    unfold rationalEmpirical enlargedEmpirical
    rw [probability_map_comp _ (measurable_of_countable _) (continuousSiteData s).measurable]
    rw [enlargedPrefix_one]
    exact congrArg (fun f => (CoreSpec.uniformPrefix (N i).val (N i).pos).map f) (funext (hs i))
  have ht' : Tendsto (fun i => (uniformPrefix (q * N i).val (q * N i).pos).map (g i))
      atTop (𝓝 ((P q).map (siteData 0))) := by
    refine (enlargedSiteTendsto b N L hN q (P q) (hP q) j).congr ?_
    intro i
    unfold rationalEmpirical enlargedEmpirical
    rw [probability_map_comp _ (measurable_of_countable _) (continuousSiteData (j : ℚ)).measurable]
    rfl
  simpa only [Measure.map_id] using prefixMultipleLimit q N g id continuous_id _
    ((clopenResidueClass s).preimage continuous_fst) hg _ _ ht ht'

private def integerData {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A} {r : ℕ}
    (x : RationalSample D G (Module.finrank ℂ (M D G V)) r) :
    ScaleDecodeSpec.JointSpace D G V (r := r) :=
  (x.1.1, fun h => vector x (h : ℚ), fun p => readings x (p.1 : ℚ) p.2.1 p.2.2)

private def integerDataOfSite {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A} {r : ℕ}
    (x : SiteData (Module.finrank ℂ (M D G V)) r) :
    ScaleDecodeSpec.JointSpace D G V (r := r) :=
  (x.1.1, fun _ => x.2.1, fun p => x.2.2 p.2.1 p.2.2)

private theorem integerLimit {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A} {r : ℕ}
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) (q : ℕ+)
    (μ : ProbabilityMeasure (RationalSample D G (Module.finrank ℂ (M D G V)) r))
    (hμ : Tendsto (rationalEmpirical (Module.finBasis ℂ (M D G V)) N L 0 q) atTop (𝓝 μ)) :
    ShiftLawSpec.IsPrefixLimitAlong (fun i => q * N i)
      (ScaleDecodeSpec.empiricalLaw D G V L 0 0 (fun i => q * N i)) (μ.map integerData) := by
  have hf : Continuous (integerData (D := D) (G := G) (V := V) (r := r)) := by
    unfold integerData RationalNoiseSpec.vector RationalNoiseSpec.readings
    fun_prop
  refine ⟨tendsto_atTop_mono (fun i =>
      Nat.le_mul_of_pos_left (N i).val q.pos) hN, ?_⟩
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hf).congr ?_
  intro i
  unfold rationalEmpirical enlargedEmpirical ScaleDecodeSpec.empiricalLaw
  rw [probability_map_comp _ (measurable_of_countable _) hf.measurable]
  congr 1
  funext n
  unfold integerData RationalNoiseSpec.vector RationalNoiseSpec.readings ScaleDecodeSpec.sample
  simp only [Function.comp_apply, primitiveRow, primitiveArgument_int,
    ScaleReadingsSpec.primitiveReading, ScaleDecodeSpec.coordinates]
  congr 1
  apply Prod.ext
  · funext h l
    change CoreSpec.signedExtension 0 (fun k l => xi D G V L i k
        (Module.finBasis ℂ (M D G V) l)) ((n : ℤ) + h) l =
      ScaleDecodeSpec.coordinates D G V (CoreSpec.signedExtension 0 (xi D G V L i) ((n : ℤ) + h)) l
    unfold CoreSpec.signedExtension
    split <;> rfl
  · rfl

private theorem restrictCompProdFst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure X) [IsFiniteMeasure η] (ρ : Kernel X Y) [IsMarkovKernel ρ]
    (C : Set X) (hC : MeasurableSet C) :
    (η ⊗ₘ ρ).restrict (Prod.fst ⁻¹' C) = η.restrict C ⊗ₘ ρ := by
  apply Measure.ext_prod
  intro a b ha hb
  have he : (a ×ˢ b) ∩ Prod.fst ⁻¹' C = (a ∩ C) ×ˢ b := by ext x; simp [and_right_comm]
  rw [Measure.restrict_apply (ha.prod hb), he, Measure.compProd_apply_prod (ha.inter hC) hb,
    Measure.compProd_apply_prod ha hb, Measure.restrict_restrict ha]

private theorem restrictSiteKernel {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (S T : Measure (X × (Y × Z))) [IsFiniteMeasure T]
    (η : Measure X) [IsFiniteMeasure η] (ρ : Kernel X Y) [IsMarkovKernel ρ]
    (C : Set X) (hC : MeasurableSet C) (q : ℝ≥0∞)
    (hST : S = q • T.restrict (Prod.fst ⁻¹' C))
    (hT : η ⊗ₘ ρ = q • Measure.map (fun x => (x.1, x.2.1)) T) :
    Measure.map Prod.fst S ⊗ₘ ρ = Measure.map (fun x => (x.1, x.2.1)) S := by
  have hf : Measurable (fun x : X × (Y × Z) => (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hS : Measure.map (fun x => (x.1, x.2.1)) S = η.restrict C ⊗ₘ ρ := by
    have hr := Measure.restrict_map (μ := T) hf (hC.preimage measurable_fst)
    change (Measure.map (fun x : X × (Y × Z) => (x.1, x.2.1)) T).restrict (Prod.fst ⁻¹' C) =
      Measure.map (fun x : X × (Y × Z) => (x.1, x.2.1)) (T.restrict (Prod.fst ⁻¹' C)) at hr
    rw [hST, Measure.map_smul, ← hr, ← Measure.restrict_smul, ← hT, restrictCompProdFst _ _ _ hC]
    exact hf.aemeasurable
  have hfst := congrArg Measure.fst hS
  rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst hf] at hfst
  rw [← hfst] at hS
  exact hS.symm

open private tableReading tableReading_continuous tableReading_eq residue_marginal from
  MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleDecode


private theorem aeSiteRecovery {A : Type u} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W}
    {G : ℕ → W} {V : ℕ → A} {r : ℕ} (Q : Finset Nat.Primes) (hG : IsMultiplicative G)
    (P : ProbabilityMeasure (RationalSample D G (Module.finrank ℂ (M D G V)) r))
    (hhaar : Measure.map (fun x => x.1.1) P.toMeasure = haarValue)
    (recover : profiniteIntValue × RationalNoiseSpec.Readings r → ScaleDecodeSpec.Coordinates D G V (r := r))
    (hrec : Measurable recover)
    (hP : ∀ᵐ x ∂P.toMeasure, (∀ c d : ℕ+, readings x 0 c d =
        ScaleDecodeSpec.decode D G V Q c d x.1.1 (ScaleDecodeSpec.ofCoordinates D G V (vector x 0))) ∧
      vector x 0 = recover (x.1.1, readings x 0)) :
    ∀ᵐ x ∂(P.map (siteData 0)).toMeasure, (∀ c d : ℕ+, x.2.2 c d =
        ScaleDecodeSpec.decode D G V Q c d x.1.1 (ScaleDecodeSpec.ofCoordinates D G V x.2.1)) ∧
      x.2.1 = recover (x.1.1, x.2.2) := by
  classical
  let f := siteData (D := D) (G := G) (m := Module.finrank ℂ (M D G V)) (r := r) 0
  let T : Measure (SiteData (Module.finrank ℂ (M D G V)) r) := P.map f
  have hf := (continuousSiteData (D := D) (G := G) (m := Module.finrank ℂ (M D G V)) (r := r) 0).measurable
  have hf0 (x : RationalSample D G (Module.finrank ℂ (M D G V)) r) :
      (f x).1 = x.1 := by
    simpa [f, siteData, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue] using
      primitiveBase_int 0 x.1
  have hT : Measure.map (fun x => x.1.1) T = haarValue := by
    change Measure.map (fun x => x.1.1) (Measure.map f P.toMeasure) = _
    rw [Measure.map_map measurable_fst.fst hf]
    rw [show (fun x : SiteData (Module.finrank ℂ (M D G V)) r => x.1.1) ∘ f =
      fun x => x.1.1 from funext fun x => congrArg Prod.fst (hf0 x)]
    exact hhaar
  have ha (c d : ℕ+) : ∀ᵐ x ∂T, x.2.2 c d =
      ScaleDecodeSpec.decode D G V Q c d x.1.1 (ScaleDecodeSpec.ofCoordinates D G V x.2.1) := by
    rw [ae_iff]
    refine le_antisymm (le_of_forall_gt fun ε hε => ?_) bot_le
    letI : NeZero c.val := ⟨c.ne_zero⟩
    letI : NeZero d.val := ⟨d.ne_zero⟩
    obtain ⟨m, hm, tbl, bad, _, hme, hbad, hmass, _⟩ :=
      ScaleTables.finiteTables D G hG c.val d.val Q 0 ε hε
    letI : NeZero m := hm
    let appr := tableReading D G V (r := r) 0 d m tbl ∘ integerDataOfSite
    have haMeas : Measurable appr := by
      refine (tableReading_continuous D G V 0 d m tbl).measurable.comp ?_
      unfold integerDataOfSite
      fun_prop
    have haEq (x : SiteData (Module.finrank ℂ (M D G V)) r) (hx : x.1.1 ∉ bad) :
        appr x = ScaleDecodeSpec.decode D G V Q c d x.1.1 (ScaleDecodeSpec.ofCoordinates D G V x.2.1) := by
      have he : translateValue 0 x.1.1 = x.1.1 := by
        simp [ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
      have ht := tableReading_eq D G V Q 0 c d m tbl (integerDataOfSite x) (by
        change translateValue 0 x.1.1 ∉ _
        rw [he]
        exact fun h => hx (hbad h))
      simpa only [appr, Function.comp_apply, integerDataOfSite, he] using ht
    have hgood : ∀ᵐ x ∂T, x.1.1 ∉ bad → x.2.2 c d = appr x := by
      change ∀ᵐ x ∂Measure.map f P.toMeasure, _
      rw [ae_map_iff hf.aemeasurable]
      · filter_upwards [hP] with x hx hnot
        rw [haEq (f x) hnot, hf0]
        exact hx.1 c d
      · have heq : MeasurableSet {x : SiteData _ r | x.2.2 c d = appr x} := by
          apply measurableSet_eq_fun _ haMeas
          fun_prop
        convert (hme.preimage measurable_fst.fst).union heq using 1
        ext x
        simp only [mem_setOf_eq, mem_union, mem_preimage]
        tauto
    have hnull : T {x | ¬ (x.1.1 ∉ bad → x.2.2 c d = appr x)} = 0 := ae_iff.mp hgood
    have hb : T {x | x.1.1 ∈ bad} = haarValue bad := by
      rw [← hT, Measure.map_apply measurable_fst.fst hme]
      rfl
    calc
      T {x | ¬ x.2.2 c d = ScaleDecodeSpec.decode D G V Q c d x.1.1
                    (ScaleDecodeSpec.ofCoordinates D G V x.2.1)} ≤
          T ({x | x.1.1 ∈ bad} ∪ {x | ¬ (x.1.1 ∉ bad → x.2.2 c d = appr x)}) := by
        apply measure_mono
        intro x hx
        by_cases hb : x.1.1 ∈ bad
        · exact Or.inl hb
        · exact Or.inr (fun h => hx ((h hb).trans (haEq x hb)))
      _ < ε := (measure_union_le _ _).trans_lt (by rw [hb, hnull, add_zero]; exact hmass)
  have hr : ∀ᵐ x ∂T, x.2.1 = recover (x.1.1, x.2.2) := by
    change ∀ᵐ x ∂Measure.map f P.toMeasure, _
    rw [ae_map_iff hf.aemeasurable]
    · filter_upwards [hP] with x hx
      rw [hf0]
      exact hx.2
    · exact measurableSet_eq_fun measurable_snd.fst (hrec.comp (measurable_fst.fst.prodMk measurable_snd.snd))
  exact (ae_all_iff.mpr fun c => ae_all_iff.mpr (ha c)).and hr

open private finiteDimensional_retained from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit

set_option maxHeartbeats 1200000 in
theorem oneSite_conditional
    (common : commonConditionalLawStatement.{u})
    (orbit : positiveOrbitStatement.{u, 0})
    (extract : simultaneousExtractionStatement.{u, 0}) : oneSiteStatement.{u} := by
  classical
  intro A _ _ _ V Q W D G hV hQ hW hG hred r N L hN ht F _ _ _ _ f hf ν₀ hν₀
  let m := Module.finrank ℂ (M D G V)
  let b := Module.finBasis ℂ (M D G V)
  obtain ⟨φ, P, hφ, hP⟩ := extractUnrotated V Q W D G hV hQ hW hG hred b N L hN ht extract
  let N' := N ∘ φ
  let L' := L ∘ φ
  have hN' : Tendsto (fun i => (N' i : ℕ)) atTop atTop := hN.2.comp hφ.tendsto_atTop
  let proj : SiteData m r → Space × ScaleEquationSpec.Coordinates m r := fun x => (x.1, x.2.1)
  have hp : Continuous proj := continuous_fst.prodMk continuous_snd.fst
  let μ (q : ℕ+) := ((P q).map (siteData 0)).map proj
  have hμ (q : ℕ+) : Tendsto (enlargedEmpirical N' (rotatedRow b L' 0) q) atTop (𝓝 (μ q)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hP q) (continuousSiteData 0)) hp).congr ?_
    intro i
    unfold rationalEmpirical enlargedEmpirical
    rw [probability_map_comp _ (measurable_of_countable _) (continuousSiteData 0).measurable,
      probability_map_comp _ (measurable_of_countable _) hp.measurable]
    apply map_prefix_eq
    intro n hn
    have he : localPrimitiveBase 0 (((n : profiniteIntValue), (n : ℝ) / (N' i : ℕ))) =
        ((n : profiniteIntValue), (n : ℝ) / (N' i : ℕ)) := by
      simpa [ResidueSpecs.translateValue, ResidueSpecs.diagonalValue] using
        primitiveBase_int 0 ((n : profiniteIntValue), (n : ℝ) / (N' i : ℕ))
    change (localPrimitiveBase 0 ((n : profiniteIntValue), (n : ℝ) / (N' i : ℕ)),
        (primitiveRow b L' 0 i n 0).2.1) = _
    have hv : (primitiveRow b L' 0 i n 0).2.1 = rotatedRow b L' 0 i n := by
      have harg : primitiveArgument 0 (n : ℤ) = n := by
        simpa using primitiveArgument_int 0 (n : ℤ)
      calc
        _ = (fun k => xi D G V L' i n (b k)) := by
          simp [primitiveRow, harg, CoreSpec.signedExtension, hn]
        _ = _ := (rotatedRow_zero b L' i n).symm
    exact Prod.ext he hv
  obtain ⟨act, _, hact, _⟩ :=
    RetainedModule.actions V _ W D G r hV hQ hW
  have hz (p : Nat.Primes) :
      Tendsto (fun i => rotationPhase D G 0 i p) atTop (𝓝 ((fun _ => 1) p)) := by
    simp only [trivialRotation]
    exact tendsto_const_nhds
  obtain ⟨_, ρ, hρ, hdis, hH, hOne, hco⟩ :=
    common V hV _ hQ W hW D G hG hred b act hact N' L' 0 (fun _ => 1) μ hN' hz hμ
  letI : IsMarkovKernel ρ := hρ
  have hμ1 : Tendsto (ScaleEquationSpec.empirical b N' L' 0) atTop (𝓝 (μ 1)) := by
    refine (hμ 1).congr fun i => ?_
    unfold enlargedEmpirical ScaleEquationSpec.empirical
    rw [enlargedPrefix_one]
    rfl
  obtain ⟨hbase, _, _, _, modE, tower, hc, _⟩ :=
    LawOrbit.oneSiteFixedLaw V hV _ hQ W hW D G hG hred b act hact N' L' 0 (fun _ => 1)
      (μ 1) hN' hz hμ1
  letI := modE
  letI := tower
  letI := finiteDimensional_retained D G
  have hlaw := toPositiveFixedLaw orbit (primePowerLabels D G hH hOne (fun _ => 1)) ρ (by
    intro c d _ _ hcd
    filter_upwards [hco c d hcd] with x hx
    rw [hx, UnitCocycleSpec.pushLaw]
    congr 1
    funext y
    exact (hc _ y).symm)
  have hview : (P 1).map (fun x => f (x.1, readings x)) = ν₀ := by
    have hp' : Continuous (fun x : RationalSample D G m r => (x.1, readings x)) := by
      unfold RationalNoiseSpec.readings
      fun_prop
    have hf' := hf.comp hp'
    apply tendsto_nhds_unique _ (hν₀.comp hφ.tendsto_atTop)
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hP 1) hf').congr ?_
    intro i
    unfold rationalEmpirical enlargedEmpirical jointReadingsEmpirical
    rw [probability_map_comp _ (measurable_of_countable _) hf'.measurable, enlargedPrefix_one]
    change _ = ((CoreSpec.uniformPrefix (N' i).val (N' i).pos).map _).map f
    rw [probability_map_comp _ (measurable_of_countable _) hf.measurable]
    rfl
  have hres : Measure.map Prod.fst (P 1).toMeasure =
      (residuePositionLawValue : Measure Space) := by
    rw [← hbase]
    symm
    unfold μ Measure.fst
    change Measure.map Prod.fst (Measure.map proj (Measure.map (siteData 0) (P 1).toMeasure)) = _
    rw [Measure.map_map measurable_fst hp.measurable, Measure.map_map
      (measurable_fst.comp hp.measurable) (continuousSiteData 0).measurable]
    congr 1
    funext x
    have he := primitiveBase_int 0 x.1
    simpa [siteData, proj, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue] using he
  have hlocal (s : ℚ) := primitiveSiteRestriction b N' L' hN' P hP s
  refine ⟨φ, P 1, ρ, hρ, hφ, hP 1, hview, hres, ?_, ?_, act, hact, modE, tower, hc, hlaw⟩
  · intro s
    let q := ScaleReadingsSpec.primitiveSlope s
    letI : IsFiniteMeasure (ambientMeasure.restrict (window q)) :=
      ⟨by rw [Measure.restrict_apply_univ, window, ambientMeasure, Measure.prod_prod,
        measure_univ, one_mul, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have h := restrictSiteKernel ((P 1).map (siteData s)).toMeasure
      ((P q).map (siteData 0)).toMeasure (ambientMeasure.restrict (window q)) ρ
      (residueClass s) (clopenResidueClass s).1.measurableSet (q.val : ℝ≥0∞) (hlocal s) (hdis q)
    change Measure.map Prod.fst (Measure.map (siteData s) (P 1).toMeasure) ⊗ₘ ρ =
      Measure.map proj (Measure.map (siteData s) (P 1).toMeasure) at h
    rw [Measure.map_map measurable_fst (continuousSiteData s).measurable,
      Measure.map_map hp.measurable (continuousSiteData s).measurable] at h
    exact h
  · obtain ⟨recover, hm, hr⟩ := VectorRecovery.interrecovery D G V Q (r := r) hV hG hQ hW hred
    refine ⟨recover, hm, ae_all_iff.mpr fun s => ?_⟩
    let q := ScaleReadingsSpec.primitiveSlope s
    have hi := integerLimit N' L' hN' q (P q) (hP q)
    have ha := (hr L' 0 0 (fun i => q * N' i) _ ⟨id, strictMono_id, hi⟩).1.mono (fun x hx => hx 0)
    have hf : Measurable (integerData (D := D) (G := G) (V := V) (r := r)) := by
      unfold integerData RationalNoiseSpec.vector RationalNoiseSpec.readings
      fun_prop
    have hae := ae_of_ae_map hf.aemeasurable ha
    have hh := residue_marginal D G V L' 0 0 (fun i => q * N' i)
      ((P q).map integerData) hi
    change Measure.map Prod.fst (Measure.map integerData (P q).toMeasure) = haarValue at hh
    rw [Measure.map_map measurable_fst hf] at hh
    have hb := aeSiteRecovery Q hG (P q) hh recover hm (by
      simpa [integerData, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue] using hae)
    have hb' := Measure.ae_smul_measure (ae_restrict_of_ae (s := Prod.fst ⁻¹' residueClass s) hb) (q.val : ℝ≥0∞)
    rw [← hlocal s] at hb'
    exact ae_of_ae_map (continuousSiteData s).measurable.aemeasurable hb'

end
end ArithmeticShiftLaws.CommonF

universe v8_closure_0f1851b60bfb5ac6_u0
theorem _root_.«ArithmeticShiftLaws».«CommonF».«affineReading» : _root_.«ArithmeticShiftLaws».«CommonFSpec».«affineReadingStatement».{v8_closure_0f1851b60bfb5ac6_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonF».«affineReading_conditional».{v8_closure_0f1851b60bfb5ac6_u0}
theorem _root_.«ArithmeticShiftLaws».«CommonF».«oneSite» : _root_.«ArithmeticShiftLaws».«CommonFSpec».«oneSiteStatement».{v8_closure_0f1851b60bfb5ac6_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonF».«oneSite_conditional».{v8_closure_0f1851b60bfb5ac6_u0} (@_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«commonConditionalLaw».{v8_closure_0f1851b60bfb5ac6_u0}) (@_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«positiveOrbit».{v8_closure_0f1851b60bfb5ac6_u0, 0}) (@_root_.«ArithmeticShiftLaws».«ExtendedOrbit».«simultaneousExtraction».{v8_closure_0f1851b60bfb5ac6_u0, 0})
theorem _root_.«ArithmeticShiftLaws».«CommonF».«rational» : _root_.«ArithmeticShiftLaws».«CommonFSpec».«rationalStatement».{v8_closure_0f1851b60bfb5ac6_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonF».«rational_conditional».{v8_closure_0f1851b60bfb5ac6_u0} (@_root_.«ArithmeticShiftLaws».«RationalNoise».«rationalNoise».{v8_closure_0f1851b60bfb5ac6_u0})
theorem _root_.«ArithmeticShiftLaws».«CommonF».«retainedData» : _root_.«ArithmeticShiftLaws».«CommonFSpec».«retainedDataStatement».{v8_closure_0f1851b60bfb5ac6_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonF».«retainedData_conditional».{v8_closure_0f1851b60bfb5ac6_u0}
theorem _root_.«ArithmeticShiftLaws».«CommonF».«vectorDimension» : _root_.«ArithmeticShiftLaws».«CommonFSpec».«vectorDimensionStatement».{v8_closure_0f1851b60bfb5ac6_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonF».«vectorDimension_conditional».{v8_closure_0f1851b60bfb5ac6_u0}
theorem _root_.«ArithmeticShiftLaws».«CommonF».«zero» : _root_.«ArithmeticShiftLaws».«CommonFSpec».«zeroStatement».{v8_closure_0f1851b60bfb5ac6_u0} :=
  @_root_.«ArithmeticShiftLaws».«CommonF».«zero_conditional».{v8_closure_0f1851b60bfb5ac6_u0}
