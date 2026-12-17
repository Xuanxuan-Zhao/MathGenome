import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoncompleteRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingRealization
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.NoncompleteRealization

open NoncompleteRealizationSpec GeneralModulusSpec CorrectionLimitSpec
open PhaseModelSpec (MarkedPhaseSample)
open ShiftLimits.ProcessSpec (shiftedRow finiteProjection)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private correctionValue correctionPath_measurable adjoin_correction arithmeticRadius
  arithmeticRadius_mul arithmeticRadius_data admissible_unmasked unmasked_eq primeRadius
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus
open private radialPhasePower_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerCorrection

private theorem phaseFactorization (g : Phase) (n : ℕ) :
    (g n : ℂ) = n.factorization.prod (fun p ν => (g p : ℂ)^ν) := by
  have hg : ofPrimeValues g = g :=
    ShiftLimits.Phase.ext_on_primes (ShiftLimits.Phase.ofPrimeValues_apply_prime g)
  conv_lhs => rw [← hg]
  change Circle.coeHom (∏ p ∈ n.factorization.support, g p ^ n.factorization p) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun p _ => Circle.coe_pow _ _

private theorem constructedValue (J : PrimePowerTable) (a : Nat.Primes → ℝ) (g : Phase)
    (m : Positive) :
    fromCorrection J a g m = extendPrimePowers J m * (arithmeticRadius a m : ℂ) * g m.val := by
  rw [phaseFactorization]
  simp only [fromCorrection, PowerCorrectionSpec.extendPrimePowers, arithmeticRadius,
    Finsupp.prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors (show p ∈ m.val.primeFactors from hp)
  simp [primeRadius, hprime, PowerCorrectionSpec.radialPhasePower, mul_assoc]

private theorem phaseAlong (d : PhaseModelData) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hc : match d with
      | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)
      | .haar | .moving .. => True) (hd : IsAdmissiblePhaseModel d) :
    ∃ (g : Phase) (s : ℕ → ℕ), StrictMono s ∧
      IsMarkedShiftLimitAlong (fun _ => g.circleExtend) (N ∘ s) (phaseModelMarkedLaw d) := by
  cases d with
  | haar =>
    obtain ⟨v, hv⟩ := (almostSureHaar).exists
    have hN' : Tendsto N atTop atTop := by
      exact tendsto_atTop.2 fun b => tendsto_atTop.1 hN b.val
    exact ⟨ofPrimeValues v, id, strictMono_id, hN, hv.comp hN'⟩
  | fixed r χ w t η =>
    obtain ⟨g, _, hg⟩ := fixedRealization r χ w t η N hd.1 hN hc
    exact ⟨g, id, strictMono_id, hg⟩
  | moving r χ w k β ρ =>
    obtain ⟨s, hs, hcut⟩ := strictMono_subseq_of_tendsto_atTop hN
    let M := N ∘ s
    have hM : StrictMono M := fun i j hij => hcut hij
    have hS (B : Positive) : ∃ L ∈ range M, B < L := by
      obtain ⟨j, hj⟩ := ((hN.comp hs.tendsto_atTop).eventually_gt_atTop (B : ℕ)).exists
      exact ⟨M j, ⟨j, rfl⟩, hj⟩
    obtain ⟨g, L, _, hL, hLS, hg⟩ :=
      MovingRealization.realization r χ w k β ρ hd (range M) hS ∅ (fun p => False.elim (Finset.notMem_empty _ p.property))
    choose t ht using hLS
    have he : M ∘ t = L := funext ht
    have ht' : StrictMono t := by
      intro i j hij
      apply hM.lt_iff_lt.mp
      rw [ht, ht]
      exact hL hij
    refine ⟨g, s ∘ t, hs.comp ht', ?_⟩
    change IsMarkedShiftLimitAlong (fun _ => g.circleExtend) (M ∘ t) _
    rw [he]
    exact hg

private theorem attachCentre {P : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] (ν : ℕ → ProbabilityMeasure ℕ)
    (μ : ProbabilityMeasure P) (X : ℕ → ℕ → P) (c : ℕ → ℝ) (ℓ : ℝ)
    (hx : Tendsto (fun j => (ν j).map (X j)) atTop (𝓝 μ))
    (hc : Tendsto c atTop (𝓝 ℓ)) :
    Tendsto (fun j => (ν j).map (fun n => (X j n, c j))) atTop
      (𝓝 (μ.map fun x => (x, ℓ))) := by
  have hprod (η : ProbabilityMeasure P) (b : ℝ) :
      η.prod (diracProba b) = η.map (fun x => (x, b)) := by
    apply Subtype.ext
    exact Measure.prod_dirac b
  have ht : Tendsto (fun j => ((ν j).map (X j)).prod (diracProba (c j))) atTop
      (𝓝 (μ.prod (diracProba ℓ))) :=
    (ProbabilityMeasure.continuous_prod.tendsto
      (μ, diracProba ℓ)).comp (hx.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hc))
  have hm (b : ℝ) : Measurable (fun x : P => (x, b)) := measurable_id.prodMk measurable_const
  simpa only [hprod, probability_map_comp _ (measurable_of_countable _) (hm _),
    Function.comp_def] using ht

private abbrev PhaseObservation := ℝ × Path Circle
private abbrev CorrectionObservation := Path (ℂ × ℝ)
private abbrev JoinedObservation :=
  ((PhaseObservation × CorrectionObservation) × ProfiniteInt) × Path (ℝ × ℝ)

private theorem constructedLimit (d : PowerCorrectionModelData) (g : Phase)
    (N : ℕ → Positive) (hJ : IsPowerCorrection d.bad d.correction)
    (ha₀ : ∀ p ∈ d.bad, d.logWeight p = 0)
    (ha : RadialSpec.AdmissibleRadial d.bad (fun p => d.logWeight p.val))
    (hc : Tendsto (fun j => correctionCentre d.logWeight (N j)) atTop (𝓝 d.drift))
    (hg : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (phaseModelMarkedLaw d.phase)) :
    IsMarkedShiftLimitAlong (fun _ => extend (fromCorrection d.correction d.logWeight g))
      N (powerCorrectionMarkedLaw d) := by
  refine ⟨hg.1, ?_⟩
  let μ := phaseModelMarkedLaw d.phase
  let ν (j : ℕ) := uniformPrefix (N j)
  let x (j n : ℕ) : PhaseObservation := ((n : ℝ) / ((N j : ℕ) : ℝ), shiftedRow g.circleExtend n)
  let S (y : MarkedPhaseSample) : PhaseObservation × ProfiniteInt := (y.2, y.1)
  have hS : Continuous S := continuous_snd.prodMk continuous_fst
  have hx := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hg.2 hS
  simp_rw [ShiftSpec.markedEmpiricalLaw,
    probability_map_comp _ (measurable_of_countable _) hS.measurable] at hx
  change Tendsto (fun j => (ν j).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
    atTop (𝓝 (μ.map S)) at hx
  let c (n : ℕ) : CorrectionObservation := fun h => correctionValue (shiftedCorrection d.correction h n)
  let c₀ (z : ProfiniteInt) : CorrectionObservation := fun h =>
    correctionValue (residueCorrection d.correction (translate h z))
  let G (y : MarkedPhaseSample) : (PhaseObservation × CorrectionObservation) × ProfiniteInt := ((y.2, c₀ y.1), y.1)
  let R (y : (PhaseObservation × ProfiniteInt) × CorrectionObservation) : (PhaseObservation × CorrectionObservation) × ProfiniteInt :=
    ((y.1.1, y.2), y.1.2)
  have hR : Continuous R := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hmC : Measurable (fun y : PhaseObservation × ProfiniteInt => (y, c₀ y.2)) :=
    measurable_id.prodMk ((correctionPath_measurable d.correction).comp measurable_snd)
  have hG : Measurable G :=
    (measurable_snd.prodMk ((correctionPath_measurable d.correction).comp measurable_fst)).prodMk
      measurable_fst
  have hca := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (adjoin_correction N x (μ.map S) d.bad d.correction hJ ha.1 hg.1 hx) hR
  simp_rw [probability_map_comp _ (measurable_of_countable _) hR.measurable] at hca
  rw [probability_map_comp _ hmC hR.measurable,
    probability_map_comp _ hS.measurable (hR.measurable.comp hmC)] at hca
  have hca' : Tendsto (fun j => (ν j).map
      (fun n : ℕ => ((x j n, c n), (n : ProfiniteInt)))) atTop (𝓝 (μ.map G)) := hca
  let a := allPrimeLogWeights d.logWeight
  let ar := arithmeticRadius d.logWeight
  let U (y : (PhaseObservation × CorrectionObservation) × ProfiniteInt) : JoinedObservation :=
    (y, RadialLimitSpec.radialObservation ∅ a y.2)
  have hU : Measurable U := by
    have hm : Measurable (RadialLimitSpec.radialObservation ∅ a) :=
      Measurable.of_eval fun h =>
        ((measurableRadialMask ∅).prodMk (measurableRadialRadius ∅ a)).comp
          (continuous_id.add continuous_const : Continuous (translate h)).measurable
    exact measurable_id.prodMk (hm.comp measurable_snd)
  let X (j n : ℕ) : JoinedObservation :=
    (((x j n, c n), (n : ProfiniteInt)), fun h =>
      RadialLimitSpec.normalizedObservation ar ∅ a (N j) ((n : ℤ) + h))
  have hr := RadialLimit.adjoinRadial N (fun j n => (x j n, c n)) (μ.map G)
    ar ∅ a (arithmeticRadius_mul _) (arithmeticRadius_data _) (admissible_unmasked ha₀ ha)
    hg.1 hca'
  change Tendsto (fun j => (ν j).map (X j)) atTop (𝓝 ((μ.map G).map U)) at hr
  rw [probability_map_comp _ hG hU] at hr
  let Z (y : MarkedPhaseSample) : JoinedObservation × ℝ := (U (G y), d.drift)
  have hZ : Measurable Z := (hU.comp hG).prodMk measurable_const
  have ht := attachCentre ν (μ.map (U ∘ G)) X _ d.drift hr hc
  have hconst : Measurable (fun y : JoinedObservation => (y, d.drift)) :=
    measurable_id.prodMk measurable_const
  rw [probability_map_comp _ (hU.comp hG) hconst] at ht
  change Tendsto (fun j => (ν j).map (fun n => (X j n, correctionCentre d.logWeight (N j))))
    atTop (𝓝 (μ.map Z)) at ht
  let f := fromCorrection d.correction d.logWeight g
  change Tendsto (fun j => markedEmpiricalLaw (extend f) (N j)) atTop
    (𝓝 (μ.map fun y => (y.1, y.2.1, powerCorrectionWord d y.1 y.2.2)))
  -- Prove convergence on each finite window. The endpoint error is a bounded
  -- initial segment, independently of the magnitudes of the values of f.
  let toPair {V : Type} (y : ProfiniteInt × ℝ × V) : (ProfiniteInt × ℝ) × V :=
    ((y.1, y.2.1), y.2.2)
  let fromPair {V : Type} (y : (ProfiniteInt × ℝ) × V) : ProfiniteInt × ℝ × V :=
    (y.1.1, y.1.2, y.2)
  have hp : Continuous (toPair (V := Path ℂ)) :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hq : Continuous (fromPair (V := Path ℂ)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  suffices hh : Tendsto (fun j => (markedEmpiricalLaw (extend f) (N j)).map toPair)
      atTop (𝓝 ((powerCorrectionMarkedLaw d).map toPair)) by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hq
    have hmap (η : MarkedLaw ℂ) : (η.map toPair).map fromPair = η := by
      rw [probability_map_comp _ hp.measurable hq.measurable, show
        (fromPair (V := Path ℂ)) ∘ toPair = id from rfl]
      exact Subtype.ext Measure.map_id
    simp_rw [hmap] at hm
    exact hm
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let project (y : (ProfiniteInt × ℝ) × Path ℂ) := (y.1, finiteProjection H y.2)
  have hproject : Continuous project :=
    continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  let F (y : JoinedObservation × ℝ) : (ProfiniteInt × ℝ) × (H → ℂ) :=
    ((y.1.1.2, y.1.1.1.1.1), fun h =>
      (y.1.1.1.2 h).1 * (Real.exp y.2 : ℂ) * ((y.1.2 h).2 : ℂ) *
        (y.1.1.1.1.2 h : ℂ))
  have hF : Continuous F := by
    refine (continuous_fst.fst.snd.prodMk continuous_fst.fst.fst.fst.fst).prodMk
      (continuous_pi fun h => ?_)
    exact ((((continuous_apply h.val).comp continuous_fst.fst.fst.snd).fst.mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp (((continuous_apply h.val).comp continuous_fst.snd).snd))).mul
      (continuous_subtype_val.comp ((continuous_apply h.val).comp continuous_fst.fst.fst.fst.snd))
  let Y (j n : ℕ) := project (toPair ((n : ProfiniteInt), (x j n).1, shiftedRow (extend f) n))
  let B := H.sup Int.natAbs
  have hrow (j n : ℕ) (hn : B < n) :
      Y j n = F (X j n, correctionCentre d.logWeight (N j)) := by
    refine Prod.ext rfl (funext fun h => ?_)
    have hi : 0 < (n : ℤ) + h.val := by
      have hb : h.val.natAbs ≤ B := Finset.le_sup h.property
      omega
    let m : Positive := ⟨((n : ℤ) + h.val).toNat, by omega⟩
    change extend f ((n : ℤ) + h.val) =
      shiftedCorrection d.correction h.val n *
        (Real.exp (correctionCentre d.logWeight (N j)) : ℂ) *
        ((RadialLimitSpec.normalizedObservation ar ∅ a (N j) ((n : ℤ) + h.val)).2 : ℂ) *
        (g.circleExtend ((n : ℤ) + h.val) : ℂ)
    simp only [shiftedCorrection, RadialLimitSpec.normalizedObservation, ShiftSpec.extend, hi,
      dite_true]
    have hscale : Real.exp (correctionCentre d.logWeight (N j)) *
        (Real.exp (-correctionCentre d.logWeight (N j)) * ar m) = ar m := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    change f m = extendPrimePowers d.correction m *
      (Real.exp (correctionCentre d.logWeight (N j)) : ℂ) *
      ((Real.exp (-correctionCentre d.logWeight (N j)) * ar m : ℝ) : ℂ) * (g m.val : ℂ)
    rw [mul_assoc (extendPrimePowers _ _), ← Complex.ofReal_mul, hscale]
    exact constructedValue d.correction d.logWeight g m
  have hfin := weak_map_with_boundary ν (μ.map Z)
    (fun j n => (X j n, correctionCentre d.logWeight (N j))) Y F hF.measurable
    (G := univ) (fun _ _ => hF.continuousAt) (ae_of_all _ fun _ => mem_univ _) ht B
    (prefix_initial_tendsto N hg.1 B) hrow
  rw [probability_map_comp _ hZ hF.measurable] at hfin
  have hlimit (y : MarkedPhaseSample) : F (Z y) =
      project (toPair (y.1, y.2.1, powerCorrectionWord d y.1 y.2.2)) := by
    refine Prod.ext rfl (funext fun h => ?_)
    let z := translate h.val y.1
    change residueCorrection d.correction z * (Real.exp d.drift : ℂ) *
      (RadialSpec.radialRadius ∅ (allPrimeLogWeights d.logWeight) z : ℂ) * (y.2.2 h : ℂ) =
      residueCorrection d.correction z * (Real.exp d.drift : ℂ) *
      (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight) z : ℂ) * (y.2.2 h : ℂ)
    exact congrArg (fun r : ℝ => residueCorrection d.correction z * (Real.exp d.drift : ℂ) *
      (r : ℂ) * (y.2.2 h : ℂ)) (unmasked_eq d.logWeight z)
  let sample (j n : ℕ) : ProfiniteInt × ℝ × Path ℂ :=
    ((n : ProfiniteInt), (x j n).1, shiftedRow (extend f) n)
  change Tendsto (fun j => (((ν j).map (sample j)).map toPair).map project)
    atTop (𝓝 (((powerCorrectionMarkedLaw d).map toPair).map project))
  have hsamp (j : ℕ) : Measurable (sample j) := measurable_of_countable _
  simp_rw [probability_map_comp _ (hsamp _) hp.measurable,
    probability_map_comp _ (hp.measurable.comp (hsamp _)) hproject.measurable]
  rw [show powerCorrectionMarkedLaw d = μ.map
    (fun y => (y.1, y.2.1, powerCorrectionWord d y.1 y.2.2)) from rfl,
    probability_map_comp _ (measurablePowerCorrectionSample d) hp.measurable,
    probability_map_comp _ (hp.measurable.comp (measurablePowerCorrectionSample d))
      hproject.measurable]
  simpa only [Function.comp_def, hlimit, Y, x, markedEmpiricalLaw] using hfin

theorem realization : realizationStatement := by
  classical
  intro d N hd hN hc hfixed
  obtain ⟨hbad, ha, ha₀, hJ, hphase, _⟩ := hd
  obtain ⟨g, s, hs, hg⟩ := phaseAlong d.phase N hN hfixed hphase
  let f := fromCorrection d.correction d.logWeight g
  have hpow (p : Nat.Primes) (ν : ℕ) :
      f (⟨p.val, p.property.pos⟩ ^ ν) =
        d.correction p ν * radialPhasePower d.logWeight g p ν :=
    extendPrimePowersAt _ p ν (by simp [hJ.1 p, PowerCorrectionSpec.radialPhasePower])
  refine ⟨g, s, hs, hg, extendPrimePowersOne _, extendPrimePowersMultiplicative _, ?_, hpow,
    constructedLimit d g (N ∘ s) hJ ha₀ ⟨hbad, ha⟩ (hc.comp hs.tendsto_atTop) hg⟩
  ext p
  change (f ⟨p.val, p.property.pos⟩ = 0) ↔ p ∈ d.bad
  rw [← pow_one (⟨p.val, p.property.pos⟩ : Positive), hpow, hJ.2 p, mul_eq_zero]
  by_cases hp : p ∈ d.bad <;>
    simp [hp, radialPhasePower_ne_zero]

theorem normalizeBadPrimes : normalizeBadPrimesStatement := by
  classical
  intro B J a g hJ hB
  let v (n : ℕ) : Circle := if hp : n.Prime then
    if (⟨n, hp⟩ : Nat.Primes) ∈ B then 1 else g n else 1
  let g₀ := ofPrimeValues v
  have hg₀ (p : Nat.Primes) : g₀ p.val = if p ∈ B then 1 else g p.val := by
    rw [show g₀ p.val = v p.val from
      ShiftLimits.Phase.ofPrimeValues_apply_prime v p.val p.property]
    rw [show v p.val = (if (⟨p.val, p.property⟩ : Nat.Primes) ∈ B then 1 else g p.val)
      from dite_eq_left p.property]
    congr
  refine ⟨g₀, hg₀, ?_⟩
  let T : PrimePowerTable := fun p ν => if p ∈ B then (g p.val : ℂ)^ν else 1
  let J₀ : PrimePowerTable := fun p ν => J p ν * T p ν
  have hJ₀ : IsPowerCorrection B J₀ := by
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp [J₀, T, hJ.1 p]
    · by_cases hp : p ∈ B <;> simp [J₀, T, hJ.2 p, hp]
  change IsPowerCorrection B J₀ ∧ fromCorrection J₀ a g₀ = fromCorrection J a g ∧ _
  refine ⟨hJ₀, ?_, ?_⟩
  · unfold fromCorrection
    congr 1
    funext p ν
    by_cases hp : p ∈ B <;>
      simp [J₀, T, hg₀ p, hp, PowerCorrectionSpec.radialPhasePower, mul_left_comm, mul_comm]
  let K : PrimePowerTable := fun p ν => if p ∈ B ∧ ν ≠ 0 then 0 else 1
  have hK : IsPowerCorrection B K := by
    refine ⟨by simp [K], fun p => ?_⟩
    by_cases hp : p ∈ B <;> simp [K, hp]
  filter_upwards [CorrectionLimit.finiteProduct B J hJ hB,
    CorrectionLimit.finiteProduct B K hK hB] with z hz hk
  intro h
  obtain ⟨s, hs, _⟩ := hz h
  obtain ⟨t, ht, _⟩ := hk h
  let e (p : Nat.Primes) := valuation p (translate h z)
  let u := s ∪ t
  have hj (p : Nat.Primes) (hp : p ∉ u) : J p (e p) = 1 := by
    exact hs p (fun hps => hp (Finset.mem_union_left _ hps))
  have hT (p : Nat.Primes) (hp : p ∉ u) : T p (e p) = 1 := by
    have he : K p (e p) = 1 := ht p (fun hpt => hp (Finset.mem_union_right _ hpt))
    by_cases hb : p ∈ B
    · have hzero : e p = 0 := by simpa [K, hb] using he
      simp [T, hb, hzero]
    · simp [T, hb]
  have hj₀ (p : Nat.Primes) (hp : p ∉ u) : J₀ p (e p) = 1 := by
    simp [J₀, hj p hp, hT p hp]
  have hprodJ : residueCorrection J (translate h z) = ∏ p ∈ u, J p (e p) :=
    tprod_eq_prod hj
  have hprodT : residueCorrection T (translate h z) = ∏ p ∈ u, T p (e p) :=
    tprod_eq_prod hT
  have hprodJ₀ : residueCorrection J₀ (translate h z) = ∏ p ∈ u, J₀ p (e p) :=
    tprod_eq_prod hj₀
  change residueCorrection J₀ (translate h z) =
    residueCorrection J (translate h z) * residueCorrection T (translate h z) ∧
    ‖residueCorrection T (translate h z)‖ = 1
  rw [hprodJ, hprodT, hprodJ₀, ← Finset.prod_mul_distrib, norm_prod]
  refine ⟨rfl, Finset.prod_eq_one fun p _ => ?_⟩
  by_cases hp : p ∈ B <;> simp [T, hp, norm_pow]

end
end ComplexShiftLimits.NoncompleteRealization
