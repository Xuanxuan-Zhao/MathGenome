import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalIIDSampling
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalReadingsDescent
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalProducts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ComponentFrequencies
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReduction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExtendZero
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PolynomialSupport

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalIIDSampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalLimitBridges
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RationalReadingsDescent
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
open ShiftLimits.ProcessSpec

namespace ArithmeticShiftLaws.RationalNoise

open CoreSpec ResidueSpecs RetainedModuleSpec ScaleReadingsSpec
open PartialDilationsSpec ExtendedOrbitSpec RotatedScaleSpec
open RationalProductsSpec RationalNoiseSpec CharacterDataSpec ComponentFrequencySpec

noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

private theorem tight_comp {E : Type*} [Norm E] {N : ℕ → ℕ+} {X : ℕ → ℕ → E}
    {hN : IsCutoffSequence (fun i => (N i : ℕ))}
    (ht : PhaseClassSpec.IsTight _ hN X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    PhaseClassSpec.IsTight _ (show IsCutoffSequence (fun i => (N (φ i) : ℕ)) from
      ⟨fun i => (N (φ i)).pos, hN.2.comp hφ.tendsto_atTop⟩) (X ∘ φ) := by
  intro ε hε
  obtain ⟨K, hK⟩ := ht ε hε
  exact ⟨K, fun i => hK (φ i)⟩

private theorem continuous_readings {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ} :
    Continuous (readings : RationalSample D G m r → ℚ → Readings r) :=
  continuous_pi fun s => continuous_fst.comp ((continuous_apply s).comp continuous_snd)

open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

private theorem map_readings_empirical {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ) (i : ℕ) :
    (rationalEmpirical b N L t 1 i).map readings = readingsEmpirical V L N i := by
  unfold rationalEmpirical enlargedEmpirical enlargedCutoffNat readingsEmpirical
  simp only [one_mul]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_readings.measurable (measurable_of_countable _)]
  rfl

open scoped MeasureTheory

private theorem extractPrimitiveProduct.{u} :
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    (hV : IsMultiplicative V) →
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val))) →
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val))) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n →
      (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀
      (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (hN : IsCutoffSequence (fun i => (N i : ℕ))),
    PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)) →
    APhaseEstimatesSpec.PhaseInverseEstimate →
    APhaseEstimatesSpec.PhaseResidualFactorization →
    ∀ ν₀ : ProbabilityMeasure (ℚ → Readings r),
    Tendsto (readingsEmpirical V L N) atTop (𝓝 ν₀) →
    ∃ (φ : ℕ → ℕ) (t : ℕ → Retained D G → ℝ) (C : Nat.Primes → Torus D G)
      (μ : ℕ+ → ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space (ScaleEquationSpec.Coordinates m r)) (_ : IsMarkovKernel ρ),
      let P := μ 1
      StrictMono φ ∧ BackgroundSpec.HasPolynomialFrequencyGrowth (N ∘ φ) t ∧
      (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (C p))) ∧
      Tendsto (rationalEmpirical b (N ∘ φ) (L ∘ φ) t 1) atTop (𝓝 P) ∧
      P.map readings = ν₀ ∧ HasRationalProduct P ρ ∧
      (∀ q, (ambientMeasure.restrict (window q)) ⊗ₘ ρ =
        ((q : ℕ) : ℝ≥0∞) • ((μ q).map
          (fun x => (x.1, rotated x 0)) : Measure (Space × ScaleEquationSpec.Coordinates m r))) ∧
      (∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
        ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
          ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
            ρ (dilation c d x) =
              Measure.map (ScaleEquationSpec.coordinateAction b
                act
                (UnitCocycleSpec.rescalingMultiplier
                  (primePowerLabels D G hH hOne C) c d x.1)) (ρ x)) := by
  classical
  intro A _ _ _ V Q W D G hV hQ hW hG hreduce m r b act hact N L hN htight hI hL ν₀ hν₀
  let J := Fin (Fintype.card (Retained D G))
  let e : Retained D G ≃ J := Fintype.equivFin _
  let v : J → CompletePhase := fun j =>
    RotatedProductSpec.completePhase (phase D G (e.symm j))
  obtain ⟨α, Γ, _, _, _, _, τ, hα, _, _, _, _, hτ⟩ :=
    ArithmeticShiftLaws.componentFrequencies N v hN.2
  let t₀ : ℕ → Retained D G → ℝ := fun i j => τ i (e j)
  obtain ⟨β, C, hβ, hC⟩ := ScaleEquation.primeRotationExtraction D G t₀
  let ψ := α ∘ β
  have hψ : StrictMono ψ := hα.comp hβ
  let t₁ := t₀ ∘ β
  let N₁ := N ∘ ψ
  let L₁ := L ∘ ψ
  let Γ₁ : Submodule ℤ (CharacterExponent J) :=
    Γ.comap (Finsupp.linearEquivFunOnFinite ℤ ℤ J).toLinearMap
  have hbound (q : ℕ+) :
      BackgroundSpec.HasPolynomialFrequencyGrowth (fun i => q * N₁ i) t₁ := by
    intro j
    obtain ⟨K, hK, h⟩ := (hτ q).1 (e j)
    exact ⟨K, hK, fun i => h (β i)⟩
  have hw (i : ℕ) :
      removeComponentFrequencies v (fun j a => t₁ j (e.symm a)) i =
        removeComponentFrequencies v τ (β i) := by
    funext a
    simp [t₁, t₀]
    rfl
  have hcomp (q : ℕ+) :
      let M := fun j => q * N₁ j
      let w := removeComponentFrequencies v (fun j a => t₁ j (e.symm a))
      BackgroundSpec.HasPolynomialFrequencyGrowth M t₁ ∧
      (∀ a ∈ Γ₁, FixedCharacterDistance M (fun j => characterMonomial (w j) a)
        (fun _ => 0)) ∧
      (∀ a ∉ Γ₁, ∀ K : ℕ, ∀ᶠ j in atTop,
        ¬ ComparisonSucceeds (M j) (characterMonomial (w j) a) K) := by
    refine ⟨hbound q, ?_, ?_⟩
    · intro a ha
      obtain ⟨d, χ, B, h⟩ := (hτ q).2.2.2.1 a ha
      refine ⟨d, χ, B, ?_⟩
      simpa only [hw, N₁, ψ, Function.comp_apply] using hβ.tendsto_atTop.eventually h
    · intro a ha K
      simpa only [hw, N₁, ψ, Function.comp_apply] using hβ.tendsto_atTop.eventually ((hτ q).2.2.2.2 a ha K)
  have hν₁ : Tendsto (fun i => (rationalEmpirical b N₁ L₁ t₁ 1 i).map readings)
      atTop (𝓝 ν₀) := by
    simp only [map_readings_empirical]
    exact hν₀.comp hψ.tendsto_atTop
  obtain ⟨η, μ, ρ, hρ, hη, hμ, hread, hmass, hcocycle, hprod⟩ :=
    RationalProducts.rationalProducts.{u,0} V Q W D G hV hQ hW hG hreduce b act hact N₁ L₁
      ⟨fun i => (N₁ i).pos, hN.2.comp hψ.tendsto_atTop⟩
      (tight_comp htight hψ) t₁ Γ₁ C hC hcomp hI hL readings ν₀ continuous_readings hν₁
  refine ⟨ψ ∘ η, t₁ ∘ η, C, μ, ρ, hρ, hψ.comp hη, ?_, ?_, ?_, hread, hprod,
    hmass, hcocycle⟩
  · intro j
    obtain ⟨K, hK, h⟩ := hbound 1 j
    exact ⟨K, hK, fun i => by simpa only [one_mul, N₁, Function.comp_apply] using h (η i)⟩
  · intro p
    exact (hC p).comp hη.tendsto_atTop
  · exact hμ 1

private theorem primitiveArgument_site (s : Fraction) (j n : ℤ) :
    primitiveArgument (site j s) n = primitiveArgument s.val (n + j) := by
  induction j using Int.induction_on generalizing n with
  | zero => simp [site]
  | succ j ih =>
    have hs : site ((j : ℤ) + 1) s = site (j : ℤ) s + 1 := by
      simp [site]
      ring
    rw [hs, ArithmeticShiftLaws.primitiveArgument_add_one, ih]
    congr 1
    ring
  | pred j ih =>
    have hs : site (-(j : ℤ)) s = site (-(j : ℤ) - 1) s + 1 := by
      simp [site]
      ring
    have h := ArithmeticShiftLaws.primitiveArgument_add_one (site (-(j : ℤ) - 1) s) (n - 1)
    rw [← hs] at h
    rw [sub_add_cancel] at h
    rw [← h, ih]
    congr 1
    ring

private theorem primitiveMarkedLimit
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ) (P : ProbabilityMeasure (RationalSample D G m r))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (hP : Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 P)) :
    let f (x : RationalSample D G m r) : profiniteIntValue × ℝ × Path (Fraction → PrimitiveData D G m r) :=
      (x.1.1, x.1.2, fun j s => x.2 (site j s))
    let row (i : ℕ) (n : ℤ) (s : Fraction) : PrimitiveData D G m r :=
      let z := primitiveArgument s.val n
      (fun c d => primitiveReading 0 (observe V (L i)) s.val c d n,
        signedExtension 0 (fun k l => xi D G V L i k (b l)) z,
        signedExtension 0 (rotatedRow b L t i) z,
        signedExtension 1 (rotationPhase D G t i) z)
    ComplexShiftLimits.ShiftSpec.IsMarkedShiftLimitAlong row N (P.map f) := by
  dsimp only
  refine ⟨hN, ?_⟩
  let f (x : RationalSample D G m r) : profiniteIntValue × ℝ × Path (Fraction → PrimitiveData D G m r) :=
    (x.1.1, x.1.2, fun j s => x.2 (site j s))
  have hf : Continuous f :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
      (continuous_pi fun j => continuous_pi fun s =>
        (continuous_apply (site j s)).comp continuous_snd))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hf
  convert h using 2
  rename_i i
  unfold rationalEmpirical enlargedEmpirical enlargedCutoffNat
    ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
  simp only [one_mul]
  rw [map_map _ (measurable_of_countable _) hf.measurable]
  congr 1
  funext n
  simp only [f, Function.comp_apply, primitiveRow,
    ScaleReadingsSpec.primitiveReading, primitiveArgument_site]
  rfl

private theorem centreMarginal
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (P : ProbabilityMeasure (RationalSample D G m r))
    (ρ : Kernel Space (ScaleEquationSpec.Coordinates m r)) [IsMarkovKernel ρ]
    (hmass : (ambientMeasure.restrict (window 1)) ⊗ₘ ρ =
      (P.map (fun x => (x.1, rotated x 0)) : Measure (Space × ScaleEquationSpec.Coordinates m r))) :
    Measure.map Prod.fst (P : Measure (RationalSample D G m r)) =
      ambientMeasure.restrict (window 1) := by
  have hmeas : Measurable (fun x : RationalSample D G m r => (x.1, rotated x 0)) :=
    measurable_fst.prodMk (measurable_snd.snd.fst.comp
      ((measurable_pi_apply (0 : ℚ)).comp measurable_snd))
  letI : SFinite (ambientMeasure.restrict (window 1)) := by
    unfold ambientMeasure
    infer_instance
  have h := congrArg Measure.fst hmass
  rw [Measure.fst_compProd, Measure.fst, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst hmeas] at h
  exact h.symm

private theorem positiveCentre
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {m r : ℕ}
    (P : ProbabilityMeasure (RationalSample D G m r))
    (hP : Measure.map Prod.fst (P : Measure (RationalSample D G m r)) =
      ambientMeasure.restrict (window 1)) :
    ∀ᵐ x ∂(P : Measure (RationalSample D G m r)), 0 < x.1.2 := by
  have hw : MeasurableSet (window 1) := MeasurableSet.univ.prod measurableSet_Ioo
  have h := (ae_map_iff measurable_fst.aemeasurable hw).mp
    (show ∀ᵐ x ∂Measure.map Prod.fst (P : Measure (RationalSample D G m r)),
      x ∈ window 1 from hP.symm ▸ ae_restrict_mem hw)
  exact h.mono fun x hx => hx.2.1


private theorem primitiveStationary
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ) (P : ProbabilityMeasure (RationalSample D G m r))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (hP : Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 P)) :
    Stationary (P.map (fun x => pairPaths (background x) (observed x))) := by
  letI : PolishSpace Circle := by
    change PolishSpace (Metric.sphere (0 : ℂ) 1)
    exact Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.polishSpace
  let F := Fraction → PrimitiveData D G m r
  let f (x : RationalSample D G m r) : profiniteIntValue × ℝ × Path F :=
    (x.1.1, x.1.2, fun j s => x.2 (site j s))
  let μ := P.map f
  have hm := ComplexShiftLimits.BackgroundJoining.markedStationary _ _ μ
    (primitiveMarkedLimit b N L t P hN hP)
  let expand (y : profiniteIntValue × ℝ × Path F) (j : ℤ) :
      (Space × (Fraction → Torus D G)) × (Fraction → Readings r) :=
    (((translateValue j y.1, y.2.1), fun s => (y.2.2 j s).2.2.2),
      fun s => (y.2.2 j s).1)
  have hf : Measurable f := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
    (Measurable.of_eval fun j => Measurable.of_eval fun s =>
      (measurable_pi_apply (site j s)).comp measurable_snd))
  have he : Measurable expand := by
    apply Measurable.of_eval
    intro j
    have ht : Measurable (fun z : profiniteIntValue => translateValue j z) :=
      (continuous_id.add continuous_const).measurable
    have h (s : Fraction) : Measurable fun y : profiniteIntValue × ℝ × Path F =>
        y.2.2 j s := (measurable_pi_apply s).comp ((measurable_pi_apply j).comp measurable_snd.snd)
    exact (((ht.comp measurable_fst).prodMk measurable_snd.fst).prodMk
      (Measurable.of_eval fun s => (h s).snd.snd.snd)).prodMk
      (Measurable.of_eval fun s => (h s).fst)
  have hshift : Measurable (ComplexShiftLimits.BackgroundJoiningSpec.markedShift (A := F)) := by
    exact ((continuous_id.add continuous_const).measurable.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (ShiftLimits.measurable_shift.comp measurable_snd.snd))
  have heq : expand ∘ ComplexShiftLimits.BackgroundJoiningSpec.markedShift = shift ∘ expand := by
    funext y j
    change (((translateValue j (translateValue 1 y.1), y.2.1),
      fun s => (y.2.2 (j + 1) s).2.2.2), fun s => (y.2.2 (j + 1) s).1) =
      expand y (j + 1)
    simp [expand, translateValue, diagonalValue, add_left_comm, add_comm]
  change (P.map (expand ∘ f)).map shift = P.map (expand ∘ f)
  rw [← map_map P hf he, map_map _ he ShiftLimits.measurable_shift, ← heq,
    ← map_map _ hshift he, hm]

open private prefixMass prefixMass_transfer from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExtendZero
open Set

private theorem polynomialPath_stride (d : ℕ) (c : Fin (d + 1) → Circle) (a : ℤ) :
    (fun h => TaylorPathsSpec.polynomialPath d c (a * h)) =
      TaylorPathsSpec.polynomialPath d (fun k => c k ^ (a ^ (k : ℕ))) := by
  funext h
  simp [TaylorPathsSpec.polynomialPath, mul_pow, zpow_mul]

private theorem rotationPhase_signed {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    (t : ℕ → Retained D G → ℝ) (i : ℕ) (z : ℤ) (l : Retained D G) :
    signedExtension 1 (rotationPhase D G t i) z l =
      (ShiftLimits.Phase.twist (t i l)).circleExtend z := by
  by_cases hz : 0 < z
  · simp [CoreSpec.signedExtension, RotatedScaleSpec.rotationPhase, ShiftLimits.Phase.circleExtend, hz]
  · simp [CoreSpec.signedExtension, ShiftLimits.Phase.circleExtend, hz,
      Int.toNat_of_nonpos (le_of_not_gt hz), ShiftLimits.Phase.twist, ShiftLimits.Phase.ofFun]

private theorem supported_of_weak_domination
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P Q : ℕ → ProbabilityMeasure E) (μ ν : ProbabilityMeasure E)
    (hP : Tendsto P atTop (𝓝 μ)) (hQ : Tendsto Q atTop (𝓝 ν)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (dom : ∀ j, (P j : Measure E) ≤ K • (Q j : Measure E))
    {S : Set E} (hS : IsClosed S) (hs : (ν : Measure E) Sᶜ = 0) :
    (μ : Measure E) Sᶜ = 0 := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable E
  let d := fun x : E => Metric.infDist x S
  have hSne : S.Nonempty := by
    by_contra! hn
    rw [hn, compl_empty, measure_univ] at hs
    exact one_ne_zero hs
  have hd : Continuous d := Metric.continuous_infDist_pt S
  have hzero (q : ℚ) (hq : 0 < q) : (μ : Measure E) {x | (q : ℝ) < d x} = 0 := by
    let O := {x | (q : ℝ) < d x}
    let F := {x | (q : ℝ) ≤ d x}
    have hO : IsOpen O := isOpen_lt continuous_const hd
    have hF : IsClosed F := isClosed_le continuous_const hd
    have hsub : F ⊆ Sᶜ := fun x hx hxs => by
      have hh : (q : ℝ) ≤ Metric.infDist x S := hx
      rw [Metric.infDist_zero_of_mem hxs] at hh
      exact (not_le_of_gt (by exact_mod_cast hq : 0 < (q : ℝ))) hh
    have hν : (ν : Measure E) F = 0 := measure_mono_null hsub hs
    have huv := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hF
    rw [hν] at huv
    have hto : Tendsto (fun j => (Q j : Measure E) F) atTop (𝓝 0) := by
      apply tendsto_order.mpr
      exact ⟨fun x hx => (not_lt_of_ge bot_le hx).elim,
        fun x hx => eventually_lt_of_limsup_lt (huv.trans_lt hx)⟩
    have hmul : Tendsto (fun j => K * (Q j : Measure E) F) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hto (Or.inr hK)
    have hh : Tendsto (fun j => (P j : Measure E) O) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ => bot_le) (fun j => (dom j O).trans (by
          rw [Measure.smul_apply, smul_eq_mul]
          gcongr
          exact fun x hx => (show (q : ℝ) ≤ d x from le_of_lt hx)))
    have ho := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hO
    rw [hh.liminf_eq] at ho
    exact le_antisymm ho bot_le
  have hcover : Sᶜ ⊆ ⋃ (q : ℚ), {x : E | 0 < q ∧ (q : ℝ) < d x} := by
    intro x hx
    have hpos : 0 < d x := lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm (fun h => hx ((hS.mem_iff_infDist_zero hSne).mpr h)))
    obtain ⟨q, hq, hqd⟩ := exists_rat_btwn hpos
    exact mem_iUnion.mpr ⟨q, by exact ⟨by exact_mod_cast hq, hqd⟩⟩
  exact measure_mono_null hcover (measure_iUnion_null fun q => by
    by_cases hq : 0 < q
    · simpa [hq] using hzero q hq
    · simp [hq])

/-- An enlarged integer prefix bounds the mass sampled on the affine progression.
Taking the stride of a polynomial phase path preserves its degree bound. -/
private theorem affinePolynomialSupport (a b : ℕ) (ha : 0 < a)
    (N : ℕ → ℕ+) (t : ℕ → ℝ) (μ : ProcessLaw Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hpoly : BackgroundSpec.HasPolynomialFrequencyGrowth N (fun j (_ : Unit) => t j))
    (hμ : Tendsto (fun j => empiricalLaw (fun n =>
      (ShiftLimits.Phase.twist (t j)).circleExtend ((a : ℤ) * n + b)) (N j))
      atTop (𝓝 μ)) :
    ∃ d : ℕ, ∀ᵐ x ∂(μ : Measure (Path Circle)),
      ∃ c : Fin (d + 1) → Circle, x = TaylorPathsSpec.polynomialPath d c := by
  let : PolishSpace Circle := by
    change PolishSpace (Metric.sphere (0 : ℂ) 1)
    exact Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.polishSpace
  obtain ⟨C, hC, ht⟩ := hpoly ()
  obtain ⟨q, hq⟩ := exists_nat_gt (max C (a + b : ℝ))
  have hqa : a + b ≤ q := by exact_mod_cast (le_max_right C (a + b : ℝ)).trans hq.le
  have hq0 : 0 < q := ha.trans_le (le_self_add.trans hqa)
  let M (j : ℕ) : ℕ+ := ⟨q * (N j : ℕ), Nat.mul_pos hq0 (N j).pos⟩
  have hNM (j : ℕ) : (N j : ℕ) ≤ (M j : ℕ) :=
    Nat.le_mul_of_pos_left _ hq0
  have hM := tendsto_atTop_mono hNM hN
  let row (j : ℕ) := (ShiftLimits.Phase.twist (t j)).circleExtend
  let laws (j : ℕ) := empiricalLaw (row j) (M j)
  have hTight : ExtractSpec.TightLaws laws :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
      fun _ _ => ⟨univ, isCompact_univ, by simp⟩
  obtain ⟨φ, ν, hφ, hν⟩ := Extract.probabilitySubsequence laws hTight
  let stride (x : Path Circle) : Path Circle := fun h => x ((a : ℤ) * h)
  have hstride : Continuous stride := continuous_pi fun _ => continuous_apply _
  obtain ⟨d, hd⟩ := exists_nat_gt (C + 1)
  have hbnd (j : ℕ) : |t (φ j)| ≤ ((M (φ j) : ℕ) : ℝ) ^ (C + 1) := by
    have hCq : C ≤ (q : ℝ) := (le_max_left _ _).trans hq.le
    have hNM' : ((N (φ j) : ℕ) : ℝ) ≤ ((M (φ j) : ℕ) : ℝ) := by exact_mod_cast hNM _
    have hC' : C ≤ ((M (φ j) : ℕ) : ℝ) := hCq.trans (by
      exact_mod_cast Nat.le_mul_of_pos_right q (N (φ j)).pos)
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    exact (ht (φ j)).trans (by
      rw [mul_comm C]
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) hNM' (by linarith)) hC'
        (by linarith) (by positivity))
  have hs := ShiftLimits.ae_polynomialPhase_of_twist_shiftLimit (C + 1) d (t ∘ φ) (M ∘ φ) ν hd hbnd
    ⟨hM.comp hφ.tendsto_atTop, hν⟩
  let S := range (TaylorPathsSpec.polynomialPath d)
  have hcont : Continuous (TaylorPathsSpec.polynomialPath d) := by
    apply continuous_pi
    intro h
    exact continuous_finsetProd _ fun k _ => (continuous_apply k).zpow _
  have hS : IsClosed S := (isCompact_range hcont).isClosed
  have hpush : ((ν.map stride : ProbabilityMeasure (Path Circle)) : Measure (Path Circle)) Sᶜ = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hstride.measurable hS.isOpen_compl.measurableSet]
    apply ae_iff.mp
    filter_upwards [hs] with x hx
    obtain ⟨c, rfl⟩ := hx
    change stride (TaylorPathsSpec.polynomialPath d c) ∈ S
    exact ⟨fun k => c k ^ ((a : ℤ) ^ (k : ℕ)), (polynomialPath_stride d c a).symm⟩
  let P (j : ℕ) := empiricalLaw (fun n => row (φ j) ((a : ℤ) * n + b)) (N (φ j))
  let Q (j : ℕ) := (laws (φ j)).map stride
  have hp : Tendsto P atTop (𝓝 μ) := hμ.comp hφ.tendsto_atTop
  have hq' : Tendsto Q atTop (𝓝 (ν.map stride)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hstride
  have hdom (j : ℕ) : (P j : Measure (Path Circle)) ≤ (q : ℝ≥0∞) • (Q j : Measure (Path Circle)) := by
    refine Measure.le_iff.mpr fun S hS => ?_
    let z := φ j
    let f (n : ℕ) : Path Circle := fun h => row z ((a : ℤ) * ((n : ℤ) + h) + b)
    let g (n : ℕ) : Path Circle := fun h => row z ((n : ℤ) + (a : ℤ) * h)
    change (((ShiftLimits.ProcessSpec.uniformPrefix (N z)).map f : ProbabilityMeasure _) : Measure _) S ≤
      ((q : ℝ≥0∞) • (((ShiftLimits.ProcessSpec.uniformPrefix (M z)).map (shiftedRow (row z))).map stride :
        Measure (Path Circle))) S
    rw [map_map _ (measurable_of_countable _) hstride.measurable]
    simp only [Measure.smul_apply, smul_eq_mul, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable _) hS]
    change prefixMass (N z) (f ⁻¹' S) ≤ (q : ℝ≥0∞) * prefixMass (M z) (g ⁻¹' S)
    apply prefixMass_transfer (fun n => a * n + b)
    · rintro n ⟨hn, hn₁, hn₂⟩
      refine ⟨?_, ?_, ?_⟩
      · have he : g (a * n + b) = f n := by
          funext h
          change row z ((↑(a * n + b) : ℤ) + (a : ℤ) * h) =
            row z ((a : ℤ) * ((n : ℤ) + h) + b)
          apply congrArg (row z)
          push_cast
          ring
        change g (a * n + b) ∈ S
        rw [he]
        exact hn
      · change 1 ≤ a * n + b
        have : 0 < a * n := Nat.mul_pos ha hn₁
        omega
      · change a * n + b ≤ q * (N z : ℕ)
        calc
          _ ≤ a * (N z : ℕ) + b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hn₂) _
          _ ≤ (a + b) * (N z : ℕ) := by
            rw [Nat.add_mul]
            exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (N z).pos) _
          _ ≤ _ := Nat.mul_le_mul_right _ hqa
    · intro n _ k _ h
      exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h)
    · simp [M]
  exact ⟨d, ae_iff.mpr (supported_of_weak_domination P Q μ (ν.map stride)
    hp hq' (by simp) hdom hS hpush) |>.mono fun x hx => by
      change x ∈ S at hx
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, hc.symm⟩⟩

private theorem rationalRotationSupport
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ) (P : ProbabilityMeasure (RationalSample D G m r))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    (hP : Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 P))
    (s : Fraction) (l : Retained D G) :
    let project (x : RationalSample D G m r) (h : ℤ) := (x.2 (site h s)).2.2.2 l
    ∃ d : ℕ, ∀ᵐ x ∂(P.map project : Measure (Path Circle)),
      ∃ c : Fin (d + 1) → Circle, x = TaylorPathsSpec.polynomialPath d c := by
  let project (x : RationalSample D G m r) (h : ℤ) := (x.2 (site h s)).2.2.2 l
  have hc : Continuous project := continuous_pi fun h =>
    (continuous_apply l).comp (continuous_snd.snd.snd.comp
      ((continuous_apply (site h s)).comp continuous_snd))
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hc
  have hb : 0 ≤ s.val.num := Rat.num_nonneg.mpr s.property.1
  have ha := s.val.den_pos
  apply affinePolynomialSupport s.val.den s.val.num.toNat ha N (fun j => t j l) _ hN
    (fun _ => ht l)
  convert hlim using 2
  rename_i i
  unfold rationalEmpirical enlargedEmpirical enlargedCutoffNat empiricalLaw
  simp only [one_mul]
  rw [map_map _ (measurable_of_countable _) hc.measurable]
  congr 1
  funext n h
  change (ShiftLimits.Phase.twist (t i l)).circleExtend
    ((s.val.den : ℤ) * ((n : ℤ) + h) + (s.val.num.toNat : ℤ)) =
    signedExtension 1 (rotationPhase D G t i) (primitiveArgument (site h s) n) l
  rw [rotationPhase_signed, primitiveArgument_site, Int.toNat_of_nonneg hb]
  rfl

open ComplexShiftLimits.EntropySpec (processEntropy)

private theorem rotationEntropyZero (μ : ProcessLaw Circle) (hs : Stationary μ)
    (d : ℕ) (h : ∀ᵐ x ∂(μ : Measure (Path Circle)),
      ∃ c : Fin (d + 1) → Circle, x = TaylorPathsSpec.polynomialPath d c) :
    processEntropy μ = 0 := by
  apply ComplexShiftLimits.polynomialRadiansEntropyZero d μ hs
  filter_upwards [h] with x hx
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun j => Complex.arg (c j : ℂ), ?_⟩
  intro j
  have hexp (f : Fin (d + 1) → ℝ) :
      Circle.exp (∑ k, f k) = ∏ k, Circle.exp (f k) := by
    classical
    have he (F : Finset (Fin (d + 1))) :
        Circle.exp (∑ k ∈ F, f k) = ∏ k ∈ F, Circle.exp (f k) := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert i F hi ih => simp [hi, ih, Circle.exp_add]
    exact he Finset.univ
  rw [hexp]
  unfold TaylorPathsSpec.polynomialPath
  apply Finset.prod_congr rfl
  intro k _
  rw [mul_comm, ← Int.cast_pow, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_arg]

private theorem rationalBackgroundEntropyZero
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ) (P : ProbabilityMeasure (RationalSample D G m r))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    (hP : Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 P))
    (hcentre : Measure.map Prod.fst (P : Measure (RationalSample D G m r)) =
      ambientMeasure.restrict (window 1))
    (hs : Stationary (P.map (fun x => pairPaths (background x) (observed x)))) :
    processEntropy (P.map background) = 0 := by
  let X := RationalSample D G m r
  let R := Fraction → Torus D G
  let bg : X → Path (Space × R) := background
  have hrot (j : ℤ) (s : Fraction) :
      Measurable (fun x : X => (x.2 (site j s)).2.2.2) :=
    measurable_snd.snd.snd.comp ((measurable_pi_apply (site j s)).comp measurable_snd)
  have hres (j : ℤ) : Measurable (fun z : profiniteIntValue => translateValue j z) :=
    (continuous_id.add continuous_const).measurable
  have hbg : Measurable bg := Measurable.of_eval fun j =>
    (((hres j).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (Measurable.of_eval (hrot j))
  have hobs : Measurable (observed : X → _) := Measurable.of_eval fun j =>
    Measurable.of_eval fun s =>
      (measurable_pi_apply (site j s)).comp continuous_readings.measurable
  have hpair : Measurable (fun x : X => pairPaths (bg x) (observed x)) :=
    Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp hbg).prodMk ((measurable_pi_apply j).comp hobs)
  let μ := P.map bg
  have hbstat : Stationary μ := by
    have hh := ShiftLimits.stationary_symbolCoding hs measurable_fst
    change Stationary (((P.map (fun x => pairPaths (bg x) (observed x))).map
      (fun y j => (y j).1))) at hh
    rw [map_map _ hpair (Measurable.of_eval fun j => (measurable_pi_apply j).fst)] at hh
    exact hh
  apply ComplexShiftLimits.processEntropyPairZero μ hbstat
  · let base := firstProcessMarginal μ
    have hb : Stationary base := ShiftLimits.stationary_symbolCoding hbstat measurable_fst
    apply ComplexShiftLimits.processEntropyPairZero base hb
    · let f (x : Path (Space × R)) (j : ℤ) := (x j).1
      let g (x : Path Space) (j : ℤ) := (x j).1
      let res (z : profiniteIntValue) (j : ℤ) := translateValue j z
      have hf : Measurable f := Measurable.of_eval fun j => (measurable_pi_apply j).fst
      have hg : Measurable g := Measurable.of_eval fun j => (measurable_pi_apply j).fst
      have hr : Measurable res := Measurable.of_eval hres
      change processEntropy (((P.map bg).map f).map g) = 0
      rw [map_map _ hbg hf, map_map _ (hf.comp hbg) hg]
      have he : (P.map (g ∘ f ∘ bg)) = (P.map (fun x => x.1.1)).map res :=
        (map_map _ measurable_fst.fst hr).symm
      rw [he]
      have hhaar : P.map (fun x => x.1.1) = (⟨haarValue, inferInstance⟩ :
          ProbabilityMeasure profiniteIntValue) := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map, show (fun x : X => x.1.1) = Prod.fst ∘ Prod.fst
          from rfl, ← Measure.map_map measurable_fst measurable_fst, hcentre]
        simp [ambientMeasure, window, ← Measure.prod_restrict, Real.volume_Ioo]
      simpa only [hhaar] using EntropyRates.residueRateZero.2
    · let f (x : Path (Space × R)) (j : ℤ) := (x j).1
      let g (x : Path Space) (j : ℤ) := (x j).2
      let constant (u : ℝ) : Path ℝ := fun _ => u
      have hf : Measurable f := Measurable.of_eval fun j => (measurable_pi_apply j).fst
      have hg : Measurable g := Measurable.of_eval fun j => (measurable_pi_apply j).snd
      have hc : Measurable constant := Measurable.of_eval fun _ => measurable_id
      change processEntropy (((P.map bg).map f).map g) = 0
      rw [map_map _ hbg hf, map_map _ (hf.comp hbg) hg]
      have he : P.map (g ∘ f ∘ bg) = (P.map (fun x => x.1.2)).map constant :=
        (map_map _ measurable_fst.snd hc).symm
      rw [he]
      exact EntropyRates.constantRateZero _
  · let rot := secondProcessMarginal μ
    have hr : Stationary rot := ShiftLimits.stationary_symbolCoding hbstat measurable_snd
    apply EntropyRates.joiningRateZero rot hr
    intro s
    let rs := processMarginal s rot
    have hrs : Stationary rs := ShiftLimits.stationary_symbolCoding hr (measurable_pi_apply s)
    apply EntropyRates.joiningRateZero rs hrs
    intro l
    let f (x : Path (Space × R)) (j : ℤ) := (x j).2
    let g (x : Path R) (j : ℤ) := x j s
    let k (x : Path (Torus D G)) (j : ℤ) := x j l
    have hf : Measurable f := Measurable.of_eval fun j => (measurable_pi_apply j).snd
    have hg : Measurable g := Measurable.of_eval fun j =>
      (measurable_pi_apply s).comp (measurable_pi_apply j)
    have hk : Measurable k := Measurable.of_eval fun j =>
      (measurable_pi_apply l).comp (measurable_pi_apply j)
    have h₁ : Stationary (processMarginal l rs) :=
      ShiftLimits.stationary_symbolCoding hrs (measurable_pi_apply l)
    have h₂ : processMarginal l rs = P.map (fun x j => (x.2 (site j s)).2.2.2 l) := by
      change ((((P.map bg).map f).map g).map k) = _
      rw [map_map _ hbg hf, map_map _ (hf.comp hbg) hg,
        map_map _ (hg.comp (hf.comp hbg)) hk]
      rfl
    rw [h₂] at h₁ ⊢
    obtain ⟨d, hpoly⟩ := rationalRotationSupport b N L t P hN ht hP s l
    exact rotationEntropyZero _ h₁ d hpoly

/-- Assemble the common sampling rule on the same subsequential limit as the
decoding, recovery, and conditional independence of the observed groups. -/
theorem rationalNoise_conditional.{u}
    (sampleNoise : RationalIIDSamplingSpec.commonNoiseStatement.{u})
    (rotationGraph : RationalLimitBridgesSpec.rotationGraphStatement.{u})
    (descendReadings : RationalReadingsDescentSpec.observedPinskerProductStatement.{u}) :
    rationalNoiseStatement.{u} := by
  intro A _ _ _ V Q W D G hV hQ hW hG hred m r b N L hN ht hI hL ν₀ hlimit
  let act := RetainedModule.action D G V (Q.image (fun p : Nat.Primes => p.val)) hV hQ hW
  have hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A) :=
    fun _ _ => rfl
  obtain ⟨φ, t, C, μ, ρ, hρ, hφ, htφ, hC, hμ, hread, hproduct, hmass,
    hH, hOne, hcocycle⟩ :=
    extractPrimitiveProduct V Q W D G hV hQ hW hG hred b act hact N L hN ht hI hL ν₀ hlimit
  let P := μ 1
  letI : IsMarkovKernel ρ := hρ
  have hc := centreMarginal P ρ (by
    simpa only [PNat.val_ofNat, Nat.cast_one, one_smul] using hmass 1)
  have hNφ : IsCutoffSequence (fun i => (N (φ i) : ℕ)) :=
    ⟨fun i => (N (φ i)).pos, hN.2.comp hφ.tendsto_atTop⟩
  have hgraph := rotationGraph b act hact (N ∘ φ) (L ∘ φ) t P hμ
  have hnoise := sampleNoise V b act hact C P ρ hc hproduct hgraph hH hOne hcocycle
  obtain ⟨recover, hrecover, hrecovery⟩ :=
    RationalProducts.primitiveRecovery.{u} V Q W D G hV hQ hW hG hred b
  have hrec := hrecovery (N ∘ φ) (L ∘ φ) t hNφ P (tight_comp ht hφ) hμ
  have hdecode := hrec.mono fun x hx s c d => (hx s).1 c d
  have hstat := primitiveStationary b (N ∘ φ) (L ∘ φ) t P hNφ.2 hμ
  have hent := rationalBackgroundEntropyZero b (N ∘ φ) (L ∘ φ) t P hNφ.2 htφ hμ hc hstat
  have hpinsker := descendReadings Q b act hact P ρ hc hproduct hgraph hG hdecode hstat hent
  exact ⟨φ, t, C, P, ρ, hρ, hφ, htφ, hC, hμ, hread, positiveCentre P hc, hproduct,
    hnoise, ⟨recover, hrecover, hrec⟩, hstat, hent, hpinsker⟩

end

end ArithmeticShiftLaws.RationalNoise

universe v8_closure_7da75ef7e25717d5_u0
theorem _root_.«ArithmeticShiftLaws».«RationalNoise».«rationalNoise» : _root_.«ArithmeticShiftLaws».«RationalNoiseSpec».«rationalNoiseStatement».{v8_closure_7da75ef7e25717d5_u0} :=
  @_root_.«ArithmeticShiftLaws».«RationalNoise».«rationalNoise_conditional».{v8_closure_7da75ef7e25717d5_u0} (@_root_.«ArithmeticShiftLaws».«RationalIIDSampling».«commonNoise».{v8_closure_7da75ef7e25717d5_u0}) (@_root_.«ArithmeticShiftLaws».«RationalLimitBridges».«rotationGraph».{v8_closure_7da75ef7e25717d5_u0}) (@_root_.«ArithmeticShiftLaws».«RationalReadingsDescent».«observedPinskerProduct».{v8_closure_7da75ef7e25717d5_u0})
