import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SignAmbiguity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient

namespace ComplexShiftLimits.SignAmbiguity

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open SignAmbiguitySpec ResidueSpec ShiftSpec
open TopCoordinatesSpec LiveModulusSpec
open scoped BigOperators

noncomputable section

private theorem unit_four {x : ZMod 4} (hx : IsUnit x) : x = 1 ∨ x = 3 := by
  revert x
  decide

theorem translationFlips : translationFlipsStatement := by
  intro x hx
  rcases unit_four hx with rfl | rfl
  · change ((-1 : ℤ) : ℂ) = -((1 : ℤ) : ℂ)
    norm_num
  · change ((1 : ℤ) : ℂ) = -((-1 : ℤ) : ℂ)
    norm_num

private theorem modulusPrimes (q : ℕ+) :
    liveModulusPrimes evenErasure 0 q = {twoPrime} := by
  ext p
  rw [ComplexShiftLimits.memLiveModulusPrimes]
  simp only [evenErasure, Set.mem_singleton_iff, Finset.mem_singleton]
  exact ⟨And.left, fun h => ⟨h, Or.inr (by subst p; decide)⟩⟩

private theorem selfModulus (χ : ModelCharacter) :
    (CosetTestSpec.comparisonModulus evenErasure 0 χ χ : ℕ) =
      2 ^ max 1 ((χ.level : ℕ).factorization 2) := by
  simp [CosetTestSpec.comparisonModulus, LiveModulusSpec.liveModulus, modulusPrimes, show χ.level.lcm χ.level = χ.level from Subtype.ext (Nat.lcm_self _)]
  rfl

private theorem modFourModulus :
    CosetTestSpec.comparisonModulus evenErasure 0 modFourCharacter modFourCharacter = 4 := by
  apply Subtype.ext
  change (CosetTestSpec.comparisonModulus evenErasure 0 modFourCharacter modFourCharacter : ℕ) = 4
  rw [selfModulus]
  have h : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  change 2 ^ max 1 ((4 : ℕ).factorization 2) = 4
  rw [h]
  rfl

private theorem sameCentre (χ : ModelCharacter) (w : Phase) :
    CosetTestSpec.comparisonCentre evenErasure χ χ w w = 1 := by
  classical
  simp [CosetTestSpec.comparisonCentre]

private theorem selfRatio (χ : ModelCharacter) (w : Phase)
    (a x : ZMod (CosetTestSpec.comparisonModulus evenErasure 0 χ χ : ℕ)) :
    CosetTestSpec.comparisonRatio evenErasure 0 χ χ w w a x =
      CosetTestSpec.residuePrimeCharacter χ twoPrime x / CosetTestSpec.residuePrimeCharacter χ twoPrime (x + a) := by
  simp [CosetTestSpec.comparisonRatio, sameCentre, modulusPrimes]

private theorem constantPolynomial (c : Circle) : IsPhasePolynomial 0 (fun _ => c) := by
  funext n
  change c / c = 1
  exact div_self' c

private theorem constantOfPolynomial {Q : Path Circle} (h : IsPhasePolynomial 0 Q) :
    ∀ n : ℤ, Q n = Q 0 := by
  obtain ⟨A, rfl, _⟩ := (ComplexShiftLimits.phasePolynomialExpansion 0 Q).mp h
  rw [ComplexShiftLimits.binomialPhaseZero]
  simp

private abbrev signModulus := CosetTestSpec.comparisonModulus evenErasure 0 modFourCharacter modFourCharacter

private theorem allowedFour {L : ℕ+} (hL : L = 4) (a : ZMod (L : ℕ)) :
    CosetTestSpec.IsAllowedDisplacement L a ↔ a = 0 ∨ a = 2 := by
  subst L
  constructor
  · intro h
    have ha : (ZMod.cast a : ZMod 2) = 0 := h twoPrime (by decide)
    exact (show ∀ x : ZMod 4, (ZMod.cast x : ZMod 2) = 0 → x = 0 ∨ x = 2 by decide) a ha
  · rintro (rfl | rfl) p hp
    · exact ZMod.cast_zero
    · have h : p.val ∣ 2 := p.prop.dvd_of_dvd_pow (n := 2) hp
      have h' : p = twoPrime := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp h)
      subst p
      decide

private theorem fourPrimeFactors : (4 : ℕ).primeFactors = {2} :=
  Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two

private theorem modFourLocalValue {L : ℕ+} (hL : L = 4) (x : ZMod (L : ℕ)) (hx : IsUnit x) :
    (CosetTestSpec.residuePrimeCharacter modFourCharacter twoPrime (L := L) x : ℂ) =
      modFourCharacter.character (ZMod.cast x) := by
  classical
  subst L
  have hcast : (ZMod.cast x : ZMod 4) = x := ZMod.cast_id 4 x
  have hp : twoPrime.val ∈ (modFourCharacter.level : ℕ).primeFactors := by
    change 2 ∈ (4 : ℕ).primeFactors
    simp [fourPrimeFactors]
  let r : (modFourCharacter.level : ℕ).primeFactors := ⟨2, hp⟩
  let : Unique (modFourCharacter.level : ℕ).primeFactors :=
    { default := r
      uniq := fun s => by
        apply Subtype.ext
        change s.val = 2
        have hs := s.prop
        change s.val ∈ (4 : ℕ).primeFactors at hs
        simpa [fourPrimeFactors] using hs }
  have hd : twoPrime.val ^ (modFourCharacter.level : ℕ).factorization twoPrime.val ∣ 4 :=
    Nat.ordProj_dvd _ r
  have h := ComplexShiftLimits.conductorPrimeCharacterProduct modFourCharacter hx.unit
  rw [Fintype.prod_unique] at h
  simp only [hx.unit_spec] at h
  exact (ComplexShiftLimits.coe_residuePrimeCharacter (L := 4) hp hd hx).trans
    (h.symm.trans (congrArg modFourCharacter.character hcast.symm))

private theorem ratioFour (w : Phase) (x : ZMod (signModulus : ℕ)) (hx : IsUnit x) :
    CosetTestSpec.comparisonRatio evenErasure 0 modFourCharacter modFourCharacter w w 2 x = -1 := by
  have hallow : CosetTestSpec.IsAllowedDisplacement signModulus 2 :=
    (allowedFour modFourModulus 2).2 (Or.inr rfl)
  have hxa := ComplexShiftLimits.isUnit_add_of_isAllowedDisplacement hallow hx
  rw [selfRatio]
  apply Subtype.ext
  change (↑(CosetTestSpec.residuePrimeCharacter modFourCharacter twoPrime x) : ℂ) /
      (↑(CosetTestSpec.residuePrimeCharacter modFourCharacter twoPrime (x + 2)) : ℂ) = -1
  rw [modFourLocalValue modFourModulus x hx, modFourLocalValue modFourModulus _ hxa]
  have hd : 4 ∣ (signModulus : ℕ) :=
    dvd_of_eq (congrArg PNat.val modFourModulus).symm
  let f := ZMod.castHom hd (ZMod 4)
  change modFourCharacter.character (f x) / modFourCharacter.character (f (x + 2)) = -1
  rw [map_add, map_ofNat, translationFlips (f x) (hx.map f)]
  exact (div_eq_iff (neg_ne_zero.mpr
    (MulChar.apply_ne_zero_iff.mpr (hx.map f)))).2 (by ring)

private theorem constantPasses (χ : ModelCharacter) (w : Phase)
    (a : ZMod (CosetTestSpec.comparisonModulus evenErasure 0 χ χ : ℕ)) (c : Circle)
    (ha : CosetTestSpec.IsAllowedDisplacement (CosetTestSpec.comparisonModulus evenErasure 0 χ χ) a)
    (h : ∀ x, IsUnit x → CosetTestSpec.comparisonRatio evenErasure 0 χ χ w w a x = c) :
    c ∈ CosetTestSpec.comparisonPhases evenErasure 0 χ χ w w := by
  exact ⟨(a, fun _ => c), ⟨ha, constantPolynomial c, fun n hn => (h n hn).symm⟩, rfl⟩

private theorem ratioZero (χ : ModelCharacter) (w : Phase)
    (x : ZMod (CosetTestSpec.comparisonModulus evenErasure 0 χ χ : ℕ)) :
    CosetTestSpec.comparisonRatio evenErasure 0 χ χ w w 0 x = 1 := by
  rw [selfRatio, add_zero, div_self']

theorem signTest : signTestStatement := by
  intro w
  have hset : CosetTestSpec.comparisonPhases evenErasure 0 modFourCharacter modFourCharacter w w =
      ({1, -1} : Set Circle) := by
    ext c
    constructor
    · rintro ⟨⟨a, Q⟩, ⟨ha, hQ, htest⟩, rfl⟩
      dsimp only at ha hQ htest
      change Q 0 ∈ ({1, -1} : Set Circle)
      have hu : IsUnit ((1 : ℤ) : ZMod (signModulus : ℕ)) := by simp
      rw [← constantOfPolynomial hQ 1, htest 1 hu]
      rcases (allowedFour modFourModulus a).1 ha with rfl | rfl
      · rw [ratioZero]; exact Set.mem_insert _ _
      · rw [ratioFour _ _ hu]; exact Set.mem_insert_of_mem _ rfl
    · intro hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact constantPasses _ w 0 1 ((allowedFour modFourModulus 0).2 (Or.inl rfl))
          (fun x _ => ratioZero _ w x)
      · rcases Set.mem_singleton_iff.mp hc with rfl
        exact constantPasses _ w 2 (-1) ((allowedFour modFourModulus 2).2 (Or.inr rfl))
          (ratioFour w)
  refine ⟨modFourModulus, hset, ?_⟩
  change (CosetTestSpec.comparisonPhases evenErasure 0 modFourCharacter modFourCharacter w w).ncard = 2
  rw [hset]
  exact Set.ncard_pair (Circle.neg_ne_self 1).symm

theorem pureMaskTest : pureMaskTestStatement := by
  intro w
  have hratio (a x : ZMod (CosetTestSpec.comparisonModulus evenErasure 0 trivialCharacter trivialCharacter : ℕ)) :
      CosetTestSpec.comparisonRatio evenErasure 0 trivialCharacter trivialCharacter w w a x = 1 := by
    rw [selfRatio]
    have hnot : twoPrime.val ∉ (trivialCharacter.level : ℕ).primeFactors := by
      change 2 ∉ (1 : ℕ).primeFactors
      simp
    simp [CosetTestSpec.residuePrimeCharacter, hnot]
  have hset : CosetTestSpec.comparisonPhases evenErasure 0 trivialCharacter trivialCharacter w w = {1} := by
    ext c
    constructor
    · rintro ⟨⟨a, Q⟩, ⟨_, hQ, htest⟩, rfl⟩
      dsimp only at hQ htest
      change Q 0 ∈ ({1} : Set Circle)
      rw [← constantOfPolynomial hQ 1, htest 1 (by simp), hratio]
      rfl
    · intro hc
      rcases Set.mem_singleton_iff.mp hc with rfl
      exact constantPasses _ w 0 1 (fun _ _ => ZMod.cast_zero) (fun x _ => hratio 0 x)
  refine ⟨hset, ?_⟩
  change (CosetTestSpec.comparisonPhases evenErasure 0 trivialCharacter trivialCharacter w w).ncard = 1
  rw [hset, Set.ncard_singleton]

private theorem degreeZeroInvariant {χ : ModelCharacter} {m : ℕ}
    (hm : ∀ w, CosetTestSpec.ambiguityOrder evenErasure 0 χ w = m) : DegreeZeroInvariant χ m := by
  intro a ℓ p hp w s ν hd hs r hr
  have h := Quotient.invariantFactor evenErasure a ℓ p hp χ w s ν hd r hr
  dsimp only at h
  simpa only [hs, hm] using h

theorem invariantSquare : invariantSquareStatement :=
  degreeZeroInvariant (fun w => (signTest w).2.2)

theorem pureMaskInvariant : pureMaskInvariantStatement :=
  degreeZeroInvariant (fun w => (pureMaskTest w).2)

open ComplexAsMaskSpec (complexTopLaw radialLiftJoint)
open AbstractMaskSpec (MaskBackground)

theorem constantTop : constantTopStatement := by
  intro a ℓ w r
  dsimp only
  refine ⟨(signTest w).2.2, ?_⟩
  have htop : (complexTopLaw (.fixed 0 1) : Measure Circle) = Measure.dirac 1 := by
    change (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod TopLawSpec.haar).map
      (fun x => (TopLawSpec.PhaseModel.fixed 0 1).sampleTop x.1 x.2)) = _
    simp [TopLawSpec.PhaseModel.sampleTop, Measure.map_const]
  have hmeas : MeasurableSet {z : Circle | z = 1} := measurableSet_singleton _
  have ha : ∀ᵐ z : Circle ∂(complexTopLaw (.fixed 0 1) : Measure Circle), z = 1 := by
    rw [htop]
    exact (ae_dirac_iff hmeas).2 rfl
  have hb : ∀ᵐ x ∂(ComplexAsMaskSpec.sourceBackground (.fixed 0 1) :
      Measure (Circle × MaskBackground)), x.1 = 1 := by
    rw [ComplexShiftLimits.sourceBackground]
    exact Measure.ae_compProd_of_ae_fst _ hmeas ha
  let e : (Circle × MaskBackground) × Path ℂ ≃ᵐ Circle × (MaskBackground × Path ℂ) :=
    MeasurableEquiv.prodAssoc
  have hc : ∀ᵐ x ∂radialLiftJoint evenErasure a ℓ modFourCharacter w r ComplexAsMaskSpec.fixedNoise (.fixed 0 1),
      x.1 = 1 := by
    unfold radialLiftJoint
    apply (ae_map_iff e.measurable.aemeasurable (measurable_fst hmeas)).2
    exact Measure.ae_compProd_of_ae_fst _ (measurable_fst hmeas) hb
  refine ⟨hc, fun n => ⟨fun _ => 1, measurable_const, ?_⟩⟩
  filter_upwards [hc] with x hx
  simp [hx]

theorem constantExampleAdmissible : constantExampleAdmissibleStatement := by
  change RadialSpec.AdmissibleRadial evenErasure (fun _ => 0) ∧ _
  have : (evenErasure : Set Nat.Primes).Finite := Set.finite_singleton twoPrime
  have hangle : ∀ p, ResidueSpec.principalAngle (1 : Phase) p = 0 := fun _ => Complex.arg_one
  refine ⟨⟨this.summable (fun p : Nat.Primes => 1 / (p.val : ℝ)), ?_⟩, ?_, ?_, ?_⟩
  · simp
  · simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights, hangle]
  · change (0, 1) ∈ cutoffClusterSet (ComplexModelSpec.complexCentrePair evenErasure (fun _ => 0) 1 0)
    let N : ℕ → Positive := fun n => ⟨n + 1, Nat.succ_pos n⟩
    refine ⟨N, ?_, ?_⟩
    · exact Filter.tendsto_atTop.2 fun b =>
        Filter.eventually_atTop.2 ⟨b, fun n hn => hn.trans (Nat.le_succ n)⟩
    · have hcentre (M : Positive) :
          ComplexModelSpec.complexCentrePair evenErasure (fun _ => 0) 1 0 M = (0, 1) := by
        have htwist : twist 0 (M : ℕ) = 1 := by
          change Circle.exp (0 * Real.log (M : ℕ)) = 1
          simp
        simp [ComplexModelSpec.complexCentrePair, RadialSpec.radialCentre, RadialSpec.smallRadialWeight,
          PhaseModelSpec.fixedPhaseCentre, ResidueSpec.centreRotation, hangle, htwist]
      simpa only [hcentre] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => ((0 : ℝ), (1 : Circle)))
          Filter.atTop (nhds (0, 1)))
  · intro p _
    rfl

end
end ComplexShiftLimits.SignAmbiguity
