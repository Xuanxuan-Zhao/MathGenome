import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseUnique
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseMarginals
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.PhaseUnique

open PhaseUniqueSpec ShiftSpec ResidueSpec PhaseModelSpec
open ComplexModelSpec ComplexAsMaskSpec RadialSpec
open LocalPairsSpec CosetTestSpec TopCoordinatesSpec FiniteTestNecessitySpec
open AbstractMaskSpec
open OrdinaryV89 (PrimeIntegers)

noncomputable section

private theorem modelCharacter_primitive (χ : ModelCharacter) :
    (⟨χ.character.conductor, χ.character.primitiveCharacter⟩ :
      Σ q : ℕ, DirichletCharacter ℂ q) = ⟨χ.level.val, χ.character⟩ := by
  have mk_eq {n m : ℕ} (e : n = m) (hd : n ∣ m) (u : DirichletCharacter ℂ n)
      (v : DirichletCharacter ℂ m) (he : DirichletCharacter.changeLevel hd u = v) :
      (⟨n, u⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨m, v⟩ := by
    subst m
    rw [DirichletCharacter.changeLevel_self] at he
    rw [he]
  exact mk_eq χ.primitive _ _ _ χ.character.changeLevel_primitiveCharacter

private theorem padicUnitOfCoprime (p : Nat.Primes) (n : ℕ) (hn : n.Coprime p.val) :
    IsUnit (n : PrimeIntegers p) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  by_contra hu
  have hd := (PadicInt.norm_lt_one_iff_dvd (n : PrimeIntegers p)).mp
    (PadicInt.not_isUnit_iff.mp hu)
  have he := map_dvd (PadicInt.toZMod (p := p.val)) hd
  simp only [map_natCast, ZMod.natCast_self, zero_dvd_iff] at he
  exact ((ZMod.isUnit_iff_coprime n p.val).mpr hn).ne_zero he

-- Extend each CRT product to the common prime set by trivial factors.
private theorem characterOnCommonLevel (χ : ModelCharacter) {q : ℕ} [NeZero q]
    (hχ : χ.level.val ∣ q) (n : ℕ) (hn : n.Coprime q)
    (u : (ZMod q)ˣ) (hu : (u : ZMod q) = n) :
    χ.character (ZMod.unitsMap hχ u) =
      ∏ p ∈ q.primeFactors.subtype Nat.Prime,
        (if hp : p.val ∣ q then
          (localUnitCharacter χ ⟨p.val, p.property⟩
            (padicUnitOfCoprime ⟨p.val, p.property⟩ n (hn.coprime_dvd_right hp)).unit : ℂ)
        else 1) := by
  classical
  rw [conductorPrimeCharacterProduct]
  let s := χ.level.val.primeFactors.subtype Nat.Prime
  have hs : s ⊆ q.primeFactors.subtype Nat.Prime := by
    intro p hp
    rw [Finset.mem_subtype] at hp ⊢
    exact Nat.mem_primeFactors.mpr ⟨p.property, (Nat.dvd_of_mem_primeFactors hp).trans hχ,
      NeZero.ne q⟩
  rw [← Finset.prod_subset hs]
  · apply Finset.prod_bij (fun p _ => (⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩ : Subtype Nat.Prime))
    · intro p _
      exact Finset.mem_subtype.mpr p.property
    · intro a _ b _ he
      exact Subtype.ext (congrArg (fun j : Subtype Nat.Prime => j.val) he)
    · intro p hp
      exact ⟨⟨p.val, Finset.mem_subtype.mp hp⟩, Finset.mem_univ _, rfl⟩
    · intro p _
      let pp : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
      have hp : pp.val ∣ q := (Nat.dvd_of_mem_primeFactors p.property).trans hχ
      rw [dite_eq_left (show p.val ∣ q from hp)]
      change _ = (LocalPairsSpec.localUnitCharacter χ pp _ : ℂ)
      rw [LocalPairsSpec.localUnitCharacter, dite_eq_left p.property]
      congr 1
      simp only [ZMod.unitsMap_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, IsUnit.unit_spec]
      rw [hu, ZMod.cast_natCast hχ, ZMod.cast_natCast (Nat.ordProj_dvd _ p), map_natCast]
  · intro p _ hp
    have hp' : p.val ∉ χ.level.val.primeFactors := fun h => hp (Finset.mem_subtype.mpr h)
    split_ifs
    · let pp : Nat.Primes := ⟨p.val, p.property⟩
      change ((LocalPairsSpec.localUnitCharacter χ pp) _ : ℂ) = 1
      rw [LocalPairsSpec.localUnitCharacter, dite_eq_right (show pp.val ∉ _ from hp')]
      rfl
    · rfl

theorem localData : localDataStatement := by
  intro χ ψ w v h
  let q := Nat.lcm χ.level.val ψ.level.val
  let : NeZero q := ⟨Nat.lcm_ne_zero χ.level.ne_zero ψ.level.ne_zero⟩
  have he (u : (ZMod q)ˣ) :
      χ.character (ZMod.unitsMap (Nat.dvd_lcm_left ..) u) =
        ψ.character (ZMod.unitsMap (Nat.dvd_lcm_right ..) u) := by
    let n := (u : ZMod q).val
    have hu : (u : ZMod q) = (n : ZMod q) := (ZMod.natCast_zmod_val _).symm
    have hn : n.Coprime q := (ZMod.isUnit_iff_coprime n q).mp (hu ▸ u.isUnit)
    rw [characterOnCommonLevel χ (Nat.dvd_lcm_left ..) n hn u hu,
      characterOnCommonLevel ψ (Nat.dvd_lcm_right ..) n hn u hu]
    apply Finset.prod_congr rfl
    intro p _
    split_ifs
    · have hp := congrArg Prod.fst (h ⟨p.val, p.property⟩)
      change localUnitCharacter χ ⟨p.val, p.property⟩ =
        localUnitCharacter ψ ⟨p.val, p.property⟩ at hp
      rw [hp]
    · rfl
  have hs := OrdinaryV89.ApConductor.primitivePairsOfAgreement (Nat.dvd_lcm_left ..)
    (Nat.dvd_lcm_right ..) χ.character ψ.character he
  rw [modelCharacter_primitive, modelCharacter_primitive] at hs
  have hχ : χ = ψ := by
    cases χ with
    | mk level χ hχ =>
      cases ψ with
      | mk d ψ hψ =>
        have hq : level = d := Subtype.ext (congrArg Sigma.fst hs)
        subst d
        have heq : χ = ψ := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
        subst ψ
        rfl
  subst ψ
  refine ⟨rfl, ShiftLimits.Phase.ext_on_primes fun p hp => ?_⟩
  have hp' := congrArg Prod.snd (h ⟨p, hp⟩)
  change LocalPairsSpec.localPhaseMultiplier χ w ⟨p, hp⟩ =
    LocalPairsSpec.localPhaseMultiplier χ v ⟨p, hp⟩ at hp'
  unfold LocalPairsSpec.localPhaseMultiplier at hp'
  split at hp'
  · exact mul_right_cancel hp'
  · exact hp'


open private phasePolynomial_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset

theorem emptyComparison : emptyComparisonStatement := by
  intro k χ ψ w v h
  obtain ⟨rfl, rfl⟩ := localData χ ψ w v h
  have hL : comparisonModulus ∅ k χ χ = 1 := liveModulusEmpty ..
  have hR (a x) : comparisonRatio ∅ k χ χ w w a x = 1 := by
    classical
    have he : LiveModulusSpec.liveModulusPrimes ∅ k (χ.level.lcm χ.level) = ∅ := by
      unfold LiveModulusSpec.liveModulusPrimes
      exact @Finset.filter_false_of_mem Nat.Primes (fun p => p ∈ (∅ : Set Nat.Primes))
        (fun p => Classical.propDecidable (p ∈ (∅ : Set Nat.Primes))) _ (fun {_} _ h => h)
    simp [CosetTestSpec.comparisonRatio, CosetTestSpec.comparisonCentre, he, Circle.exp_zero]
  refine ⟨hL, hR 0, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨⟨a, P⟩, ⟨_, _, hP⟩, rfl⟩
    have he : P = 1 := by
      funext n
      change P n = 1
      have hu : IsUnit (n : ZMod (comparisonModulus ∅ k χ χ : ℕ)) := by
        rw [hL]
        exact (isUnit_of_subsingleton _ : IsUnit (n : ZMod 1))
      exact (hP n hu).trans (hR a n)
    exact Set.mem_singleton_iff.mpr (by rw [he]; exact (phasePolynomial_one k).2)
  · intro hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    refine ⟨(0, 1), ⟨?_, (phasePolynomial_one k).1, ?_⟩, (phasePolynomial_one k).2⟩
    · intro p _
      exact ZMod.cast_zero
    · intro n _
      exact (hR _ _).symm

private theorem emptyRadial : AdmissibleRadial ∅ (fun _ => 0) := by
  constructor
  · exact (hasSum_fintype _).summable
  · simp

private theorem zeroRadialCentre (N : ℕ) : radialCentre ∅ (fun _ => 0) N = 0 := by
  classical
  simp [RadialSpec.radialCentre, RadialSpec.smallRadialWeight]

private theorem circleAdmissible (a : PhaseModelData) (ha : IsAdmissiblePhaseModel a) :
    IsAdmissibleComplexModel (.nonzero ∅ (fun _ => 0) 0 a) := by
  have hzero : (0 : ℝ) ∈ cutoffClusterSet (fun N => radialCentre ∅ (fun _ => 0) N) := by
    refine ⟨fun n => ⟨n+1, Nat.succ_pos _⟩, tendsto_atTop_mono (fun n => Nat.le_succ n)
      tendsto_id, ?_⟩
    simpa only [zeroRadialCentre] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) _ _)
  refine ⟨emptyRadial, ?_⟩
  cases a with
  | haar => exact hzero
  | fixed r χ w t η =>
    obtain ⟨hw, N, hN, hη⟩ := ha
    refine ⟨hw, ⟨N, hN, ?_⟩, by simp⟩
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    simpa only [ComplexModelSpec.complexCentrePair, zeroRadialCentre] using h0.prodMk_nhds hη
  | moving r χ w d β ρ => exact ⟨ha, hzero, by simp⟩

open private measurable_unitPhase stabilizer_rotate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private observe_law from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private move_noise from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private measurable_localFactor from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private def embedCircle (x : Path Circle) : Path ℂ := fun h => (x h : ℂ)
private def readCircle (x : Path ℂ) : Path Circle := fun h => LiveKernelSpec.unitPhase (x h)

private theorem measurable_embedCircle : Measurable embedCircle :=
  Measurable.of_eval fun h => continuous_subtype_val.measurable.comp (measurable_pi_apply h)

private theorem measurable_readCircle : Measurable readCircle :=
  Measurable.of_eval fun h => measurable_unitPhase.comp (measurable_pi_apply h)

private theorem readCircle_embedCircle : readCircle ∘ embedCircle = id := by
  funext x h
  change LiveKernelSpec.unitPhase (x h : ℂ) = x h
  apply Subtype.ext
  have hn : (x h : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have he : (LiveKernelSpec.unitPhase (x h : ℂ) : ℂ) = (x h : ℂ) / (‖(x h : ℂ)‖ : ℂ) := by
    unfold LiveKernelSpec.unitPhase
    exact congrArg (fun u : Circle => (u : ℂ)) (dite_eq_right hn)
  rw [he, Circle.norm_coe]
  simp

private theorem emptyModel (p : PhaseModelData) :
    complexModelLaw (.nonzero ∅ (fun _ => 0) 0 p) = (phaseModelLaw p).map embedCircle :=
  phaseModelEmptyMask p

private theorem readComplexModel (p : PhaseModelData) :
    (complexModelLaw (.nonzero ∅ (fun _ => 0) 0 p) : Measure (Path ℂ)).map readCircle =
      (phaseModelLaw p : Measure (Path Circle)) := by
  rw [emptyModel, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_readCircle measurable_embedCircle,
    readCircle_embedCircle, Measure.map_id]

theorem movingNoiseRotation : movingNoiseRotationStatement := by
  intro r χ w d β ν v hν
  let ρ : MaskNoise := ⟨ν, hν⟩
  let σ : MaskNoise := ⟨NoiseSpec.rotateLaw v ν, (stabilizer_rotate v ν).trans hν⟩
  obtain ⟨M, hM⟩ := complexMask ∅ (fun _ => 0) 0 (localFactor χ w)
    emptyRadial (measurable_localFactor χ w)
  have law (ρ : MaskNoise) :
      (complexModelLaw (.nonzero ∅ (fun _ => 0) 0 (.moving r χ w d β ρ.val)) :
        Measure (Path ℂ)) = (maskLaw M r ρ (TopLawSpec.PhaseModel.moving d β).degree
          (complexTopLaw (.moving d β)) : Measure (Path ℂ)) := by
    rw [← (complexMaskObservation ∅ (fun _ => 0) 0 χ w r).2 d β ρ.val,
      (radialLiftMaskIntegration M ∅ (fun _ => 0) 0 χ w r ρ hM).1]
    exact observe_law (.rooted r ρ _ _) M
  have hh := congrArg ProbabilityMeasure.toMeasure (move_noise M r ρ σ d β v rfl)
  rw [← law σ, ← law ρ] at hh
  exact ProbabilityMeasure.toMeasure_injective ((readComplexModel _).symm.trans
    ((congrArg (fun μ => μ.map readCircle) hh).trans (readComplexModel _)))

private theorem phaseAgreement_parameters (a b : PhaseModelData)
    (h : QuotientSpec.PhaseAgreement ∅ a b) : SamePhaseParameters a b := by
  have top (χ ψ : ModelCharacter) (w v : Phase) (s t : TopLawSpec.PhaseModel)
      (hd : s.degree = t.degree)
      (hl : ∀ p ∉ (∅ : Set Nat.Primes), localPhasePair χ w p = localPhasePair ψ v p)
      (ht : QuotientSpec.TopPowerAgreement ∅ χ ψ w v s t) :
      χ = ψ ∧ w = v ∧ QuotientSpec.TopParametersAgree {1} s t := by
    have hl' p := hl p (by simp)
    have htop := (Quotient.topParameters ∅ χ ψ w v s t hd hl).mp ht
    rw [(emptyComparison s.degree χ ψ w v hl').2.2] at htop
    obtain ⟨hχ, hw⟩ := localData χ ψ w v hl'
    exact ⟨hχ, hw, htop⟩
  cases a <;> cases b
  all_goals try exact True.intro
  all_goals obtain ⟨hr, hnoise, hd, hl, ht⟩ := h
  all_goals
    obtain ⟨hχ, hw, htop⟩ := top _ _ _ _ _ _ hd hl ht
    first
    | exact False.elim htop
    | exact ⟨Subtype.ext hr, hχ, hw, htop.1,
        (div_eq_one.mp (Set.mem_singleton_iff.mp htop.2)).symm⟩
    | exact ⟨Subtype.ext hr, hχ, hw, htop.1, htop.2.1, hnoise⟩

theorem phaseParameters : phaseParametersStatement := by
  intro a b ha hb
  constructor
  · intro h
    have he := congrArg (fun μ : ProcessLaw Circle => μ.map embedCircle) h
    rw [← emptyModel, ← emptyModel] at he
    have hq := (Quotient.equalityOfLaws _ _ (circleAdmissible a ha) (circleAdmissible b hb)).mp he
    exact phaseAgreement_parameters _ _ hq.2
  · intro h
    cases a <;> cases b
    all_goals try exact False.elim h
    · rfl
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, v, hv⟩ := h
      rw [hv]
      exact (movingNoiseRotation _ _ _ _ _ _ v ha.2.2).symm

open LiveKernelSpec (Branch)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open StationaryCoupling.Specs (relativeProduct)
open private selfCouplingPreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
open private relativeProduct_spec from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
open private measurable_observe branch_stationary from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private ae_rooted_polynomial rooted_signal_live from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity

private theorem allLive (z : ProfiniteInt) : z ∈ radialLiveSet ∅ := by
  change ∀ p : (∅ : Set Nat.Primes), _
  simp

private theorem recoverComplexSample (χ : ModelCharacter) (w : Phase) (r : Positive)
    (ρ : MaskNoise) (s : TopLawSpec.PhaseModel) (hw : AdmissiblePhase w) :
    let μ := radialLiftJoint ∅ (fun _ => 0) 0 χ w r ρ.val s
    ∃ f : Path ℂ → ((p : {p // PhaseActive ∅ χ w p}) → PrimeIntegers p.val),
      Measurable f ∧ ∃ g : Path ℂ → Path Circle, Measurable g ∧
        ∀ᵐ x ∂μ, (∀ p : {p // PhaseActive ∅ χ w p}, f x.2.2 p = x.2.1.1 p.val) ∧
          g x.2.2 = x.2.1.2 := by
  dsimp only
  obtain ⟨M, hM⟩ := complexMask ∅ (fun _ => 0) 0 (localFactor χ w)
    emptyRadial (measurable_localFactor χ w)
  rw [(radialLiftMaskIntegration M ∅ (fun _ => 0) 0 χ w r ρ hM).1]
  let k := s.degree
  let τ := complexTopLaw s
  let C := Branch.rooted r ρ k τ
  let μ : Measure C.Sample := C.joint M
  let x := C.observe
  let R := C.step
  let S : Path ℂ → Path ℂ := ShiftSpec.shift
  let S' : Path ℂ → Path ℂ := fun y h => y (h - 1)
  have hx : Measurable x := measurable_observe C
  have hR : MeasurePreserving R μ μ := branch_stationary C M
  have hS : MeasurePreserving S (μ.map x) (μ.map x) := by
    rw [observe_law C M]
    exact (ShiftLimits.stationary_iff_measurePreserving _).mp (maskStationary M r ρ k τ).2
  have hS' : Measurable S' := Measurable.of_eval fun i => measurable_pi_apply (i - 1)
  have hinv : S' ∘ S =ᵐ[μ.map x] id := ae_of_all _ fun y => by
    funext h
    change y (h - 1 + 1) = y h
    rw [sub_add_cancel]
  have he : x ∘ R =ᵐ[μ] S ∘ x := EventuallyEq.rfl
  -- Draw two conditionally independent descriptions over the observed word.
  let κ := condDistrib id x μ
  have hκ : Disintegrates μ x id κ := compProd_map_condDistrib hx.aemeasurable aemeasurable_id
  let π := relativeProduct (μ.map x) κ κ
  obtain ⟨hπ, hfst, hsnd, hobs, _⟩ :=
    relativeProduct_spec μ μ x x κ κ hx.aemeasurable hx.aemeasurable rfl hκ hκ
  let : IsProbabilityMeasure π := hπ
  have hstat := selfCouplingPreserving μ x R S S' κ hx hR hS hS' hinv he hκ
  let Z₁ : C.Sample × C.Sample → ProfiniteInt := fun p => p.1.2.1.1
  let Z₂ : C.Sample × C.Sample → ProfiniteInt := fun p => p.2.2.1.1
  let P₁ : C.Sample × C.Sample → Path Circle := fun p => p.1.2.1.2
  let P₂ : C.Sample × C.Sample → Path Circle := fun p => p.2.2.1.2
  have haP : ∀ᵐ q ∂μ, IsPhasePolynomial k q.2.1.2 :=
    (ae_rooted_polynomial M r ρ k τ).mono fun _ h => h.1
  have hP : ∀ᵐ p ∂π, IsPhasePolynomial k (P₁ p) ∧ IsPhasePolynomial k (P₂ p) :=
    (ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ haP)).and
      (ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ haP))
  -- The observation determines the live signal for the chosen noise law.
  obtain ⟨decode, _, hdecode⟩ := (LiveKernel.recovery C M).2
  change ∀ᵐ q ∂μ, _ at hdecode
  have hsignal : ∀ᵐ p ∂π, ∀ h : ℤ, translate h (Z₁ p) ∈ radialLiveSet ∅ →
      localFactorPath χ w (Z₁ p) h * P₁ p h = localFactorPath χ w (Z₂ p) h * P₂ p h := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hdecode),
      ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hdecode), hobs] with p h₁ h₂ hp
    change C.observe p.1 = C.observe p.2 at hp
    intro h _
    apply Sum.inr.inj (α := Unit)
    rw [← rooted_signal_live hM r ρ k τ p.1 h (allLive _),
      ← rooted_signal_live hM r ρ k τ p.2 h (allLive _),
      ← h₁ h, ← h₂ h, hp]
  have hcompare := localComparison π (Prod.map R R) Z₁ Z₂ ∅ χ χ w w k P₁ P₂ hstat
    (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).aemeasurable
    (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).aemeasurable
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl) emptyRadial.1 hw hw hP
    (ae_of_all _ fun _ _ => by simp [RadialSpec.radialMask, allLive]) hsignal
  let A := {p : Nat.Primes // PhaseActive ∅ χ w p}
  let y : C.Sample → (p : A) → PrimeIntegers p.val := fun q p => q.2.1.1 p.val
  let P : C.Sample → Path Circle := fun q => q.2.1.2
  have hy : Measurable y := Measurable.of_eval fun p =>
    (measurable_pi_apply p.val).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hmeasP : Measurable P := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hagree : ∀ᵐ p ∂π, y p.1 = y p.2 ∧ P p.1 = P p.2 := by
    filter_upwards [hcompare] with p hp
    refine ⟨funext fun j => ?_, (hp.2.2.2.2.2 rfl rfl rfl).2⟩
    exact (sub_eq_zero.mp (hp.2.2.1 j.val j.property)).symm
  obtain ⟨f, hf, hfy⟩ := StationaryCoupling.observableFactorization μ x y κ
    hx.aemeasurable hy.aemeasurable hκ (hagree.mono fun _ h => h.1)
  obtain ⟨g, hg, hgP⟩ := StationaryCoupling.observableFactorization μ x P κ
    hx.aemeasurable hmeasP.aemeasurable hκ (hagree.mono fun _ h => h.2)
  refine ⟨f, hf, g, hg, ?_⟩
  filter_upwards [hfy, hgP] with q h₁ h₂
  exact ⟨fun p => (congrFun h₁ p).symm, h₂.symm⟩

private theorem recoverCircleSample (a : PhaseModelData) (χ : ModelCharacter) (w : Phase)
    (r : Positive) (ρ : MaskNoise) (s : TopLawSpec.PhaseModel) (hw : AdmissiblePhase w)
    (hlaw : (radialLiftJoint ∅ (fun _ => 0) 0 χ w r ρ.val s).map (fun q => q.2.2) =
      (complexModelLaw (.nonzero ∅ (fun _ => 0) 0 a) : Measure (Path ℂ))) :
    let μ := radialLiftJoint ∅ (fun _ => 0) 0 χ w r ρ.val s
    μ.map (readCircle ∘ fun q => q.2.2) = (phaseModelLaw a : Measure (Path Circle)) ∧
      ∃ f : Path Circle → ((p : {p // PhaseActive ∅ χ w p}) → PrimeIntegers p.val),
        Measurable f ∧ ∃ g : Path Circle → Path Circle, Measurable g ∧
          ∀ᵐ q ∂μ, (∀ p : {p // PhaseActive ∅ χ w p},
            f (readCircle q.2.2) p = q.2.1.1 p.val) ∧ g (readCircle q.2.2) = q.2.1.2 := by
  dsimp only
  let μ := radialLiftJoint ∅ (fun _ => 0) 0 χ w r ρ.val s
  have hx : Measurable (fun q : Circle × (MaskBackground × Path ℂ) => q.2.2) :=
    measurable_snd.comp measurable_snd
  refine ⟨?_, ?_⟩
  · rw [← Measure.map_map measurable_readCircle hx, hlaw, readComplexModel]
  · obtain ⟨f, hf, g, hg, hfg⟩ := recoverComplexSample χ w r ρ s hw
    have hmem : ∀ᵐ z ∂(complexModelLaw (.nonzero ∅ (fun _ => 0) 0 a) : Measure (Path ℂ)),
        embedCircle (readCircle z) = z := by
      have hm : MeasurableSet {z : Path ℂ | embedCircle (readCircle z) = z} :=
        measurableSet_eq_fun (measurable_embedCircle.comp measurable_readCircle) measurable_id
      rw [emptyModel, ProbabilityMeasure.toMeasure_map,
        ae_map_iff measurable_embedCircle.aemeasurable hm]
      exact ae_of_all _ fun z => congrArg embedCircle (congrFun readCircle_embedCircle z)
    have hre := ae_of_ae_map hx.aemeasurable (hlaw.symm ▸ hmem)
    refine ⟨f ∘ embedCircle, hf.comp measurable_embedCircle, g ∘ embedCircle,
      hg.comp measurable_embedCircle, ?_⟩
    filter_upwards [hfg, hre] with q hq hread
    simpa only [Function.comp_apply, hread] using hq

set_option maxHeartbeats 800000 in
theorem phaseRecovery : phaseRecoveryStatement := by
  intro a ha r χ w s ν hd hr
  cases a with
  | haar => cases hd
  | fixed r' χ' w' t η =>
    simp only [sourceData, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hχ, hw, hs, hn⟩ := hd
    subst χ'
    subst w'
    subst s
    subst ν
    obtain rfl : r = r' := Subtype.ext hr
    exact recoverCircleSample _ χ w r ⟨ComplexAsMaskSpec.fixedNoise, ComplexShiftLimits.fixedNoise⟩ _
      ha.1 ((complexMaskObservation ∅ (fun _ => 0) 0 χ w r).1 t η)
  | moving r' χ' w' d β ρ =>
    simp only [sourceData, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hχ, hw, hs, hn⟩ := hd
    subst χ'
    subst w'
    subst s
    subst ν
    obtain rfl : r = r' := Subtype.ext hr
    exact recoverCircleSample _ χ w r ⟨ρ, ha.2.2⟩ _
      ha.1 ((complexMaskObservation ∅ (fun _ => 0) 0 χ w r).2 d β ρ)

theorem phaseOneSiteHaar : phaseOneSiteHaarStatement := phaseModelOneSiteHaar

theorem phaseSimultaneousRotation : phaseSimultaneousRotationStatement :=
  ⟨haarPhaseRotation, movingPhaseRotation⟩

end
end ComplexShiftLimits.PhaseUnique
