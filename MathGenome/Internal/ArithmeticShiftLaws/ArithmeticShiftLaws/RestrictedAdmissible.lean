import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedAdmissible
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ComponentFrequencies
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedPhases
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeCenter
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidualIID
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open ShiftLimits.ProcessSpec
open scoped BigOperators Topology

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace ArithmeticShiftLaws

open CharacterDataSpec (CharacterComparison HasCharacterCentreLimit IsCharacterComparisonAlong
  comparisonPhase comparisonQuotient residualPhase)
open CharacterPhaseSpec (primeDistance)
open RestrictedAdmissibleSpec
noncomputable section

private theorem restricted_zpow {N : ℕ → ℕ} {v : ℕ → CoreSpec.Phase}
    (hv : IsRestrictedPhaseRow N v) (k : ℤ) :
    IsRestrictedPhaseRow N (fun j n => v j n ^ k) := by
  have hp (m : ℕ) : IsRestrictedPhaseRow N (fun j n => v j n ^ m) := by
    induction m with
    | zero =>
      simpa only [pow_zero, Finset.prod_empty] using
        (IsRestrictedPhaseRow.prod (N := N) (∅ : Finset Unit) (fun _ => v) (by simp))
    | succ m ih =>
      simpa only [pow_succ] using ih.mul hv
  cases k with
  | ofNat m =>
    change IsRestrictedPhaseRow N (fun j n => v j n ^ (m : ℤ))
    simpa only [zpow_natCast] using hp m
  | negSucc m => simpa only [zpow_negSucc] using (hp (m + 1)).conj

private theorem restricted_monomial {I : Type} (N : ℕ → ℕ)
    (l : ℕ → I → CoreSpec.CompletePhase)
    (hl : ∀ i, IsRestrictedPhaseRow N (fun j n => l j i n))
    (a : CharacterDataSpec.CharacterExponent I) :
    IsRestrictedPhaseRow N (fun j n => CharacterDataSpec.characterMonomial (l j) a n) := by
  classical
  have H := IsRestrictedPhaseRow.prod a.support (fun i j n => l j i n ^ a i)
    (fun i _ => restricted_zpow (hl i) (a i))
  convert H using 1
  funext j n
  rw [characterMonomial_eval]
  rfl

open private sqrt_primeDistance_mul twist_add_apply from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedPhases

private theorem mixed_bounded_comparison {s : ℕ} {I : Type}
    (N : ℕ → ℕ+) (w : ℕ → Fin s → CoreSpec.CompletePhase)
    (l : ℕ → I → CoreSpec.CompletePhase) (a : MixedExponent s I)
    (hw : ComponentFrequencySpec.FixedCharacterDistance N
      (fun j => CharacterDataSpec.characterMonomial (w j) a.1) (fun _ => 0))
    (hl : ∀ i, IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j n => l j i n)) :
    ∃ (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ)) (B : ℝ) (r : ℕ → ℝ),
      (∀ j, |r j| ≤ B) ∧ ∀ᶠ j in atTop,
        primeDistance (N j) (fun n => mixedValue (w j) (l j) a n)
          (fun n => (CharacterPhaseSpec.characterStar χ * CharacterPhaseSpec.twist (r j)) n) ≤ B := by
  obtain ⟨q, χ, C, hC⟩ := hw
  obtain ⟨_, D, r, hr⟩ := restricted_monomial (fun j => (N j : ℕ)) l hl a.2
  refine ⟨q, χ, 2 * (max C 0 + D), r, ?_, ?_⟩
  · intro j
    have := (hr j).1
    linarith [abs_nonneg (r j), le_max_right C 0]
  · filter_upwards [hC] with j hj
    have hD : 0 ≤ D := (abs_nonneg _).trans (hr j).1
    have he := sqrt_primeDistance_mul (N j)
      (fun n => CharacterDataSpec.characterMonomial (w j) a.1 n)
      (fun n => CharacterDataSpec.characterMonomial (l j) a.2 n)
      (fun n => CharacterPhaseSpec.characterStar χ n)
      (fun n => CharacterPhaseSpec.twist (r j) n)
    have hzero (n : ℕ) : CharacterPhaseSpec.twist 0 n = 1 := by
      change Circle.exp (0 * Real.log (n : ℝ)) = 1
      simp
    have hj' : primeDistance (N j)
        (fun n => CharacterDataSpec.characterMonomial (w j) a.1 n)
        (fun n => CharacterPhaseSpec.characterStar χ n) ≤ max C 0 := by
      apply le_trans _ (le_max_left C 0)
      simpa only [ShiftLimits.Phase.mul_eval, hzero, mul_one] using hj
    have hb := he.trans (add_le_add (Real.sqrt_le_sqrt hj') (Real.sqrt_le_sqrt (hr j).2))
    change √(primeDistance (N j) (fun n => mixedValue (w j) (l j) a n) _) ≤ _ at hb
    exact ((Real.sqrt_le_left (by positivity)).mp hb).trans (by
      nlinarith [Real.sq_sqrt (le_max_right C 0), Real.sq_sqrt hD,
        sq_nonneg (√(max C 0) - √D)])

private theorem residual_coordinate_bounds {J : Type} (N : ℕ → ℕ+)
    (f : ℕ → J → CoreSpec.CompletePhase) (d : J → CharacterComparison)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hd : ∀ a, IsCharacterComparisonAlong N (fun j => f j a) (d a)) :
    (∀ a, ShiftLimits.Phase.PrimeConvergence
      (fun j => residualPhase (d a) (fun k => f k a) j)) ∧
    (∀ a, ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ))
      (fun j => residualPhase (d a) (fun k => f k a) j)) := by
  classical
  have hb (a : J) := (comparisonResidualBounds N f d hN hd).2 (Finsupp.single a 1)
  have he (a : J) (j : ℕ) :
      CharacterDataSpec.characterMonomial (fun i => residualPhase (d i) (fun k => f k i) j)
        (Finsupp.single a 1) = residualPhase (d a) (fun k => f k a) j := by
    simp [CharacterDataSpec.characterMonomial, Finsupp.prod_single_index]
  have hb' (a : J) : StabilizeSpec.HasResidualBounds N
      (fun j => residualPhase (d a) (fun k => f k a) j) := by
    simpa only [he] using hb a
  refine ⟨fun a p hp => (hb' a).1 ⟨p, hp⟩, fun a => ?_⟩
  obtain ⟨B, hB⟩ := (hb' a).2
  exact ⟨B, fun j => by
    rw [← primeDistance_eq_delta]
    exact hB j⟩

open private probability_map_comp
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private markedExpansionAlong continuous_expandMarks from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private stationary_map
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

local instance : PolishSpace ResidueSpecs.profiniteIntValue :=
  inferInstanceAs (PolishSpace (∀ p : Nat.Primes, OrdinaryV89.PrimeIntegers p))

private theorem signed_phase (f : CoreSpec.CompletePhase) (z : ℤ) :
    CoreSpec.signedExtension 1 f z = f.circleExtend z := by
  by_cases hz : 0 < z
  · simp [CoreSpec.signedExtension, ShiftLimits.Phase.circleExtend, hz]
  · have hz' : z.toNat = 0 := Int.toNat_of_nonpos (le_of_not_gt hz)
    simp [CoreSpec.signedExtension, ShiftLimits.Phase.circleExtend, hz, hz', f.property.1]

private theorem signed_twist (t : ℝ) (z : ℤ) :
    CoreSpec.signedExtension 1 (CharacterPhaseSpec.twist t) z =
      BackgroundSpec.frequencyPhase t z := by
  by_cases hz : 0 < z
  · have hc : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz.le
    simp only [CoreSpec.signedExtension, BackgroundSpec.frequencyPhase, ite_eq_left hz]
    change Circle.exp (t * Real.log (z.toNat : ℝ)) = Circle.exp (t * Real.log (z : ℝ))
    rw [hc]
  · simp [CoreSpec.signedExtension, BackgroundSpec.frequencyPhase, hz]

private theorem residual_joining {s : ℕ} {I E : Type} [Countable I]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Γ : Set (CharacterDataSpec.CharacterExponent (Fin s))}
    (N : ℕ → ℕ+) (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E)
    (d : AdmissibleMixed Γ I → CharacterComparison)
    (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hm : Tendsto (fun j => sampleLaw (N j) (w j) (l j) (t j) d j (obs j)) atTop (𝓝 μ)) :
    let J := AdmissibleMixed Γ I
    let g (j : ℕ) (a : J) := residualPhase (d a) (fun k => mixedValue (w k) (l k) a.val) j
    let join (x : SamplePoint s I J E) :=
      pairPaths x.2 (BackgroundSpec.expandBackground x.1.1)
    ShiftLawSpec.IsJointShiftLimit (fun _ => 1) (fun j a n => g j a n) N (μ.map Prod.snd) ∧
      IsStationaryJoining₂ (μ.map join) (μ.map Prod.snd)
        (BackgroundSpec.expandedBackgroundLaw (μ.map (fun x => x.1.1))) := by
  dsimp only
  let J := AdmissibleMixed Γ I
  let g (j : ℕ) (a : J) := residualPhase (d a) (fun k => mixedValue (w k) (l k) a.val) j
  let row (j n : ℕ) : (Fin s → Circle) × (J → Circle) :=
    (fun i => CharacterPhaseSpec.twist (t j i) n, fun a => g j a n)
  let deflt : (Fin s → Circle) × (J → Circle) := (fun _ => 1, fun _ => 1)
  let mark (x : SamplePoint s I J E) : ExtractSpec.Marked ((Fin s → Circle) × (J → Circle)) :=
    (x.1.1.1, x.1.1.2.1, fun h => (x.1.1.2.2 h, x.2 h))
  have hmark : Continuous mark := continuous_fst.fst.fst.prodMk
    (continuous_fst.fst.snd.fst.prodMk (continuous_pi fun h =>
      ((continuous_apply h).comp continuous_fst.fst.snd.snd).prodMk
        ((continuous_apply h).comp continuous_snd)))
  have hpair : Tendsto (fun j => ShiftLawSpec.markedEmpiricalLaw deflt (row j) (N j))
      atTop (𝓝 (μ.map mark)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm hmark).congr ?_
    intro j
    simp only [sampleLaw, probability_map_comp _ (measurable_of_countable _) hmark.measurable]
    unfold ShiftLawSpec.markedEmpiricalLaw ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
    congr 1
    funext n
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext h
    apply Prod.ext
    · funext i
      change BackgroundSpec.frequencyPhase (t j i) ((n : ℤ) + h) = _
      rw [← signed_twist]
      by_cases hh : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, shiftedRow, deflt, row, hh]
    · funext a
      change (g j a).circleExtend ((n : ℤ) + h) = _
      rw [← signed_phase]
      by_cases hh : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, shiftedRow, deflt, row, hh]
  let reorder (p : ExtractSpec.Expanded ((Fin s → Circle) × (J → Circle))) :
      Path ((J → Circle) × BackgroundSpec.Site (Fin s)) :=
    fun h => ((p h).2.2.2, (p h).1, (p h).2.1, (p h).2.2.1)
  have hreorder : Continuous reorder := continuous_pi fun h =>
    (continuous_apply h).snd.snd.snd.prodMk
      ((continuous_apply h).fst.prodMk
        ((continuous_apply h).snd.fst.prodMk (continuous_apply h).snd.snd.fst))
  have he := markedExpansionAlong deflt row N (μ.map mark) hN hpair
  have hstat : Stationary ((μ.map mark).map ExtractSpec.expandMarks) :=
    ComplexShiftLimits.ShiftLaws.stationary
      (fun j z => (ResidueSpecs.diagonalValue z, (z : ℝ) / (N j : ℕ),
        CoreSpec.signedExtension deflt (row j) z)) N _ ⟨hN, he⟩
  have hexpand : Continuous (ExtractSpec.expandMarks (E := (Fin s → Circle) × (J → Circle))) :=
    continuous_expandMarks
  have hjoint := stationary_map _ hstat reorder hreorder.measurable (fun _ => rfl)
  simp only [probability_map_comp _ hmark.measurable hexpand.measurable,
    probability_map_comp _ (hexpand.comp hmark).measurable hreorder.measurable] at hjoint
  have hbg : Continuous (fun x : SamplePoint s I J E => x.1.1) := continuous_fst.fst
  have hj : Continuous (fun x : SamplePoint s I J E =>
      pairPaths x.2 (BackgroundSpec.expandBackground x.1.1)) :=
    continuous_pi fun h => ((continuous_apply h).comp continuous_snd).prodMk
      ((continuous_apply h).comp (ArithmeticShiftLaws.continuousExpandBackground.comp hbg))
  refine ⟨⟨id, strictMono_id, hN, ?_⟩, hjoint, ?_, ?_⟩
  · refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm continuous_snd).congr ?_
    intro j
    simp only [sampleLaw, probability_map_comp _ (measurable_of_countable _) measurable_snd]
    unfold ShiftLawSpec.jointEmpiricalLaw ShiftLawSpec.ordinaryEmpiricalLaw empiricalLaw
    congr 1
    funext n h a
    change (g j a).circleExtend ((n : ℤ) + h) = _
    rw [← signed_phase]
    by_cases hh : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, shiftedRow, g, hh]
  · unfold firstProcessMarginal
    rw [probability_map_comp _ hj.measurable (Measurable.of_eval fun h =>
      (measurable_pi_apply h).fst)]
    rfl
  · unfold secondProcessMarginal BackgroundSpec.expandedBackgroundLaw
    rw [probability_map_comp _ hj.measurable (Measurable.of_eval fun h =>
      (measurable_pi_apply h).snd),
      probability_map_comp _ hbg.measurable ArithmeticShiftLaws.measurableExpandBackground]
    rfl

open private measurable_residueFactor from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeCenter

private theorem measurable_multiplier (d : CharacterComparison) (c η : Circle) (r : ℝ)
    (h : ℤ) {s : ℕ} :
    Measurable (fun x : BackgroundSpec.Point (Fin s) =>
      siteMultiplier d c η r (ResidueSpecs.translateValue h x.1) x.2.1) := by
  have ht : Continuous (fun z : ResidueSpecs.profiniteIntValue => ResidueSpecs.translateValue h z) :=
    continuous_id.add continuous_const
  exact (measurable_const.mul (Circle.exp.continuous.measurable.comp
    (measurable_const.mul (Real.measurable_log.comp measurable_snd.fst)))).mul
    (((measurable_pi_apply 0).comp (measurable_residueFactor d.character d.limitPhase)).comp
      (ht.measurable.comp measurable_fst))

private theorem iid_coordinate_integral {J : Type} [Countable J]
    (ν : ProbabilityMeasure (J → Circle)) (H : Finset ℤ) (a : ℤ → J) :
    (∫ z, ∏ h ∈ H, (z h (a h) : ℂ) ∂(iid ν).toMeasure) =
      ∏ h ∈ H, ∫ u, (u (a h) : ℂ) ∂ν.toMeasure := by
  let f (h : H) (u : J → Circle) : ℂ := u (a h)
  have hf : Continuous (fun x : H → (J → Circle) => ∏ h : H, f h (x h)) :=
    continuous_finsetProd _ fun h _ => continuous_subtype_val.comp
      ((continuous_apply (a h)).comp (continuous_apply h))
  simp_rw [← Finset.prod_coe_sort H]
  change (∫ z, (∏ h : H, f h ((H.restrict z) h))
    ∂Measure.infinitePi (fun _ : ℤ => ν.toMeasure)) =
      ∏ h : H, ∫ u, f h u ∂ν.toMeasure
  rw [integral_restrict_infinitePi (fun _ : ℤ => ν.toMeasure) hf.aestronglyMeasurable]
  exact integral_fintype_prod_eq_prod (fun h : H => f h)

theorem restrictedAdmissibleMoments : restrictedAdmissibleMomentsStatement := by
  classical
  intro L s I E _ _ _ _ _ N Γ w l t obs d r c η μ hd hb hm hgraph
  let J := AdmissibleMixed Γ I
  let P := SamplePoint s I J E
  let b (x : P) := x.1.1
  let g (j : ℕ) (a : J) := residualPhase (d a) (fun k => mixedValue (w k) (l k) a.val) j
  let R := μ.map Prod.snd
  let ν := marginal 0 R
  let B := μ.map b
  have hN := hb.2.1
  obtain ⟨hp, hdist⟩ := residual_coordinate_bounds N
    (fun (j : ℕ) (a : J) => mixedValue (w j) (l j) a.val) d hN hd
  obtain ⟨hr, hj⟩ := residual_joining N w l t obs d μ hN hm
  have hi : R = iid ν :=
    residualShiftLimitIID L N g (fun _ => 1) R hp hdist hr
  let join (x : P) := pairPaths x.2 (BackgroundSpec.expandBackground (b x))
  have hjoin : Measurable join := Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_snd).prodMk
      ((measurable_pi_apply h).comp (measurableExpandBackground.comp measurable_fst.fst))
  have hprod := residualZeroEntropyIndependence L N g (fun _ => 1) R
    (BackgroundSpec.expandedBackgroundLaw B) (μ.map join) hp hdist hr hj
    (BackgroundEntropy.entropyZero B ⟨N, t, hb⟩)
  let p (x : P) := (x.2, b x)
  have hp' : Measurable p := measurable_snd.prodMk measurable_fst.fst
  let recover (z : Path (BackgroundSpec.Site (Fin s))) : BackgroundSpec.Point (Fin s) :=
    ((z 0).1, (z 0).2.1, fun h => (z h).2.2)
  have hrecover : Measurable recover := (measurable_pi_apply 0).fst.prodMk
    ((measurable_pi_apply 0).snd.fst.prodMk (Measurable.of_eval fun h => (measurable_pi_apply h).snd.snd))
  have hrec (x : BackgroundSpec.Point (Fin s)) :
      recover (BackgroundSpec.expandBackground x) = x := by
    simp [recover, BackgroundSpec.expandBackground, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
  have hpair : μ.toMeasure.map p = R.toMeasure.prod B.toMeasure := by
    have hh := congrArg (fun M : Measure (Path (J → Circle) × Path (BackgroundSpec.Site (Fin s))) =>
      M.map (Prod.map id recover)) hprod
    have hsplit : Measurable (fun x : Path ((J → Circle) × BackgroundSpec.Site (Fin s)) =>
        ((fun h => (x h).1), (fun h => (x h).2))) :=
      (Measurable.of_eval fun h => (measurable_pi_apply h).fst).prodMk
        (Measurable.of_eval fun h => (measurable_pi_apply h).snd)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hsplit hjoin,
      Measure.map_map (measurable_id.prodMap hrecover) (hsplit.comp hjoin)] at hh
    rw [← Measure.map_prod_map _ _ measurable_id hrecover, Measure.map_id,
      BackgroundSpec.expandedBackgroundLaw] at hh
    simp only [ProbabilityMeasure.toMeasure_map] at hh
    rw [Measure.map_map hrecover measurableExpandBackground] at hh
    have he : recover ∘ BackgroundSpec.expandBackground = (id : _ → _) := funext hrec
    rw [he, Measure.map_id] at hh
    change μ.toMeasure.map (fun x => (x.2, recover (BackgroundSpec.expandBackground (b x)))) =
      R.toMeasure.prod B.toMeasure at hh
    simpa only [hrec, p] using hh
  intro H a A hA
  let M (x : BackgroundSpec.Point (Fin s)) (h : ℤ) : ℂ :=
    siteMultiplier (d (a h)) (c (a h)) (η (a h)) (r (a h))
      (ResidueSpecs.translateValue h x.1) x.2.1
  let F (z : Path (J → Circle)) : ℂ := ∏ h ∈ H, (z h (a h) : ℂ)
  let G : BackgroundSpec.Point (Fin s) → ℂ := A.indicator (fun x => ∏ h ∈ H, M x h)
  have hF : Measurable F := Finset.measurable_prod _ fun h _ =>
    (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable.comp ((measurable_pi_apply (a h)).comp (measurable_pi_apply h))
  have hM (h : ℤ) : Measurable (fun x => M x h) :=
    (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable.comp (measurable_multiplier _ _ _ _ _)
  have hG : Measurable G := (Finset.measurable_prod _ fun h _ => hM h).indicator hA
  have hmean (h : ℤ) : (∫ y, (y.2 0 (a h) : ℂ) ∂μ.toMeasure) =
      ∫ u, (u (a h) : ℂ) ∂ν.toMeasure := by
    simp only [ν, marginal, R, ProbabilityMeasure.toMeasure_map]
    rw [integral_map (measurable_pi_apply 0).aemeasurable,
      integral_map measurable_snd.aemeasurable]
    all_goals
      first | exact ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable.comp
        (measurable_pi_apply (a h))).aestronglyMeasurable |
        exact ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable.comp
          ((measurable_pi_apply (a h)).comp (measurable_pi_apply 0))).aestronglyMeasurable
  have hB : Measurable b := measurable_fst.fst
  rw [← integral_indicator (hA.preimage hB), ← integral_indicator (hA.preimage hB)]
  calc
    _ = ∫ x, F x.2 * G (b x) ∂μ.toMeasure := by
      apply integral_congr_ae
      filter_upwards [hgraph] with x hx
      by_cases ha : b x ∈ A
      · rw [indicator_of_mem (show x ∈ (fun x : P => x.1.1) ⁻¹' A from ha), 
          show G (b x) = ∏ h ∈ H, M (b x) h from indicator_of_mem ha _]
        change (∏ h ∈ H, ((mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 (a h).val : Circle) : ℂ)) =
          (∏ h ∈ H, (x.2 h (a h) : ℂ)) * (∏ h ∈ H, M (b x) h)
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro h _
        exact (congrArg (fun z : Circle => (z : ℂ)) (hx h (a h))).trans
          ((Circle.coe_mul _ _).trans (mul_comm _ _))
      · rw [indicator_of_notMem (show x ∉ (fun x : P => x.1.1) ⁻¹' A from ha),
          show G (b x) = 0 from indicator_of_notMem ha _, mul_zero]
    _ = (∫ z, F z ∂R.toMeasure) * (∫ x, G x ∂B.toMeasure) := by
      let K (y : Path (J → Circle) × BackgroundSpec.Point (Fin s)) := F y.1 * G y.2
      have hK : Measurable K := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
      change (∫ x, K (p x) ∂μ.toMeasure) = _
      rw [← integral_map hp'.aemeasurable hK.aestronglyMeasurable, hpair]
      exact integral_prod_mul F G
    _ = _ := by
      rw [hi, iid_coordinate_integral, ProbabilityMeasure.toMeasure_map,
        integral_map hB.aemeasurable hG.aestronglyMeasurable, mul_comm, ← integral_mul_const]
      simp_rw [hmean]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        by_cases hx : b x ∈ A
        · simp only [G, indicator_of_mem hx, indicator_of_mem (show x ∈ b ⁻¹' A from hx),
            ← Finset.prod_mul_distrib]
          rfl
        · simp [G, b, hx]


private theorem concentrate_at_every_site {s : ℕ} {I E : Type} [Countable I]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Γ : Set (CharacterDataSpec.CharacterExponent (Fin s))}
    (N : ℕ → ℕ+) (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E)
    (d : AdmissibleMixed Γ I → CharacterComparison)
    (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hm : Tendsto (fun j => sampleLaw (N j) (w j) (l j) (t j) d j (obs j)) atTop (𝓝 μ))
    (a : AdmissibleMixed Γ I) (b : Circle)
    (hc : ConcentratesAt N
      (fun j => residualPhase (d a) (fun k => mixedValue (w k) (l k) a.val) j) b) :
    ∀ h : ℤ, ∀ᵐ x ∂μ.toMeasure, x.2 h a = b := by
  let P := SamplePoint s I (AdmissibleMixed Γ I) E
  let R := μ.map Prod.snd
  obtain ⟨hr, _⟩ := residual_joining N w l t obs d μ hN hm
  have hs : Stationary R := Extract.stationaryLimit _ _ N R hr
  have hstep (h : ℤ) : marginal (h + 1) R = marginal h R := by
    have he := congrArg (marginal h) hs
    change (R.map shift).map (fun x => x h) = _ at he
    rwa [probability_map_comp _ ShiftLimits.measurable_shift (measurable_pi_apply h)] at he
  have hsite (h : ℤ) : marginal h R = marginal 0 R := by
    induction h using Int.induction_on with
    | zero => rfl
    | succ h ih => exact (hstep _).trans ih
    | pred h ih =>
      have hh := (hstep ((-(h : ℤ)) - 1)).symm
      rw [sub_add_cancel] at hh
      simpa only [Int.natCast_succ, neg_add_rev, sub_eq_add_neg, add_comm] using hh.trans ih
  have hread (h : ℤ) : Measurable (fun x : P => x.2 h a) :=
    (measurable_pi_apply a).comp ((measurable_pi_apply h).comp measurable_snd)
  have hreadLaw (h : ℤ) :
      μ.map (fun x : P => x.2 h a) = (marginal h R).map (fun x => x a) := by
    unfold marginal R
    rw [probability_map_comp _ measurable_snd (measurable_pi_apply h),
      probability_map_comp _ ((measurable_pi_apply h).comp measurable_snd) (measurable_pi_apply a)]
    rfl
  have heval : Continuous (fun x : P => x.2 0 a) :=
    (continuous_apply a).comp ((continuous_apply 0).comp continuous_snd)
  have h0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm heval
  let ν := μ.map (fun x : P => x.2 0 a)
  have hnull (ε : ℝ) (hε : 0 < ε) : ν.toMeasure {z | ε < dist z b} = 0 := by
    have hopen : IsOpen {z : Circle | ε < dist z b} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h0 hopen
    have hconv := hc ε hε
    have hev (j : ℕ) :
        ((sampleLaw (N j) (w j) (l j) (t j) d j (obs j)).map
          (fun x : P => x.2 0 a)).toMeasure {z | ε < dist z b} =
        (ShiftLimits.ProcessSpec.uniformPrefix (N j)).toMeasure
          {n | ε < dist (residualPhase (d a) (fun k => mixedValue (w k) (l k) a.val) j n) b} := by
      rw [sampleLaw, probability_map_comp _ (measurable_of_countable _) (hread 0),
        ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _)
          hopen.measurableSet]
      congr 1
    simp only [hev, hconv.liminf_eq] at hle
    exact le_antisymm hle bot_le
  have hsmall (k : ℕ) : ∀ᵐ z ∂ν.toMeasure, dist z b ≤ 1 / ((k : ℝ) + 1) := by
    rw [ae_iff]
    simpa only [not_le] using hnull (1 / ((k : ℝ) + 1)) (by positivity)
  have hpoint : ∀ᵐ z ∂ν.toMeasure, z ∈ ({b} : Set Circle) := by
    filter_upwards [ae_all_iff.mpr hsmall] with z hz
    apply Set.mem_singleton_iff.mpr
    apply dist_eq_zero.mp
    exact le_antisymm
      (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hz)) dist_nonneg
  intro h
  have he : μ.map (fun x : P => x.2 h a) = ν := by
    change μ.map (fun x : P => x.2 h a) = μ.map (fun x : P => x.2 0 a)
    rw [hreadLaw h, hreadLaw 0, hsite h]
  rw [← he, ProbabilityMeasure.toMeasure_map] at hpoint
  exact (ae_map_iff (hread h).aemeasurable (measurableSet_singleton b)).mp hpoint

theorem restrictedDeterministicMoments : restrictedDeterministicMomentsStatement := by
  classical
  intro s I E _ _ _ _ _ N w l t obs d r c η μ hN hm hc hg
  choose b hb using hc
  have hconst : ∀ᵐ x ∂μ.toMeasure, ∀ h a, x.2 h a = b a :=
    ae_all_iff.mpr fun h => ae_all_iff.mpr fun a =>
      concentrate_at_every_site N w l t obs d μ hN hm a (b a) (hb a) h
  have he (a) : (∫ y, (y.2 0 a : ℂ) ∂μ.toMeasure) = (b a : ℂ) := by
    calc
      _ = ∫ _x, (b a : ℂ) ∂μ.toMeasure :=
        integral_congr_ae (hconst.mono fun x hx => congrArg (fun z : Circle => (z : ℂ)) (hx 0 a))
      _ = _ := by simp
  intro H a A hA
  simp_rw [he]
  apply integral_congr_ae
  refine ((hg.and hconst).filter_mono (ae_mono Measure.restrict_le_self)).mono ?_
  intro x hx
  apply Finset.prod_congr rfl
  intro h _
  exact (congrArg (fun z : Circle => (z : ℂ)) (hx.1 h (a h))).trans
    ((Circle.coe_mul _ _).trans (by rw [hx.2 h (a h)]))


private theorem select_bounded_comparisons {J : Type} [Countable J]
    (N : ℕ → ℕ+) (f : ℕ → J → CoreSpec.CompletePhase)
    (h : ∀ a : J, ∃ (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ)) (B : ℝ) (r : ℕ → ℝ),
      (∀ j, |r j| ≤ B) ∧ ∀ᶠ j in atTop,
        primeDistance (N j) (fun n => f j a n)
          (fun n => (CharacterPhaseSpec.characterStar χ * CharacterPhaseSpec.twist (r j)) n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (d : J → CharacterComparison) (r : J → ℝ) (η : J → Circle),
      StrictMono φ ∧ ∀ a,
      IsCharacterComparisonAlong (N ∘ φ) (fun j => f (φ j) a) (d a) ∧
      Tendsto (d a).frequency atTop (𝓝 (r a)) ∧
      Tendsto (fun j => CharacterPhaseSpec.twist ((d a).frequency j) (N (φ j))) atTop (𝓝 (η a)) := by
  classical
  choose q χ B t ht hdist using h
  let R (a : J) := Set.Icc (-(B a)) (B a)
  let (a : J) : CompactSpace (R a) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Y (j : ℕ) (a : J) : R a × (Nat.Primes → Circle) × Circle :=
    (⟨t a j, abs_le.mp (ht a j)⟩,
      fun p => f j a p.val / (CharacterPhaseSpec.characterStar (χ a) *
        CharacterPhaseSpec.twist (t a j)) p.val,
      CharacterPhaseSpec.twist (t a j) (N j))
  obtain ⟨y, φ, hφ, hy⟩ := SeqCompactSpace.tendsto_subseq Y
  let w (a : J) := ShiftLimits.Phase.ofPrimeValues
    (fun p => if hp : p.Prime then (y a).2.1 ⟨p, hp⟩ else 1)
  let d (a : J) : CharacterComparison := ⟨q a, χ a, t a ∘ φ, w a⟩
  refine ⟨φ, d, fun a => (y a).1.val, fun a => (y a).2.2, hφ, fun a => ?_⟩
  have hya : Tendsto (fun j => Y (φ j) a) atTop (𝓝 (y a)) := tendsto_pi_nhds.mp hy a
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_nat_ge (max 1 (max (q a : ℝ) (B a)))
    have hCq : (q a : ℕ) ≤ C := by
      exact_mod_cast ((le_max_left (q a : ℝ) (B a)).trans ((le_max_right _ _).trans hC))
    have hCB : B a ≤ (C : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
    refine ⟨C, (q a).pos.trans_le hCq, hCq, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (hdist a)] with j hj
    have hp : (1 : ℝ) ≤ ((N (φ j) : ℕ) : ℝ) := by exact_mod_cast (N (φ j)).pos
    refine ⟨(ht a (φ j)).trans (hCB.trans ?_), hj.trans hCB⟩
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hp)
  · intro p
    have hcoord : Continuous (fun x : R a × (Nat.Primes → Circle) × Circle => x.2.1 p) := by
      exact (continuous_apply p).comp continuous_snd.fst
    have hpp := hcoord.continuousAt.tendsto.comp hya
    have he : w a p.val = (y a).2.1 p := by
      simp [w, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.2, p.2]
      rfl
    change Tendsto _ atTop (𝓝 (w a p.val))
    rw [he]
    exact hpp
  · exact ((continuous_subtype_val : Continuous (fun x : R a => (x : ℝ))).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hya))
  · exact continuous_snd.snd.continuousAt.tendsto.comp hya

open private tightPair from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private tightBackground from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize

private theorem extract_sample {s : ℕ} {I E : Type} [Countable I]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Γ : Set (CharacterDataSpec.CharacterExponent (Fin s))}
    (N : ℕ → ℕ+) (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E) (ρ : ProbabilityMeasure E)
    (d : AdmissibleMixed Γ I → CharacterComparison)
    (hobs : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (obs j)) atTop (𝓝 ρ)) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E)),
      StrictMono φ ∧
      Tendsto (fun j => sampleLaw (N (φ j)) (w (φ j)) (l (φ j)) (t (φ j)) d (φ j) (obs (φ j)))
        atTop (𝓝 μ) ∧
      μ.map (fun x => x.1.2.2) = ρ ∧
      Tendsto (fun j => BackgroundSpec.backgroundEmpiricalLaw (N (φ j)) (t (φ j)))
        atTop (𝓝 (μ.map (fun x => x.1.1))) := by
  let L j := sampleLaw (N j) (w j) (l j) (t j) d j (obs j)
  have hf (j : ℕ) : (L j).map (fun x => x.1.1) =
      BackgroundSpec.backgroundEmpiricalLaw (N j) (t j) := by
    rw [show L j = sampleLaw (N j) (w j) (l j) (t j) d j (obs j) from rfl, sampleLaw, probability_map_comp _ (measurable_of_countable _) measurable_fst.fst]
    rfl
  have he (j : ℕ) : (L j).map (fun x => x.1.2.2) = (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (obs j) := by
    rw [show L j = sampleLaw (N j) (w j) (l j) (t j) d j (obs j) from rfl, sampleLaw, probability_map_comp _ (measurable_of_countable _) measurable_fst.snd.snd]
    rfl
  have ht : ExtractSpec.TightLaws (fun j => ((L j).map Prod.fst).map Prod.fst) := by
    simp_rw [probability_map_comp _ measurable_fst measurable_fst, Function.comp_def, hf]
    exact tightBackground N t
  have hobsT : ExtractSpec.TightLaws (fun j => (((L j).map Prod.fst).map Prod.snd).map Prod.snd) := by
    have he' (j : ℕ) : (((L j).map Prod.fst).map Prod.snd).map Prod.snd =
        (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (obs j) := by
      rw [probability_map_comp _ measurable_fst measurable_snd,
        probability_map_comp _ (measurable_snd.comp measurable_fst) measurable_snd]
      exact he j
    simp only [he']
    exact Extract.weakLimitTight _ _ hobs
  have hL := tightPair L (tightPair _ ht (tightPair _ IsTightMeasureSet.of_compactSpace hobsT))
    IsTightMeasureSet.of_compactSpace
  obtain ⟨φ, μ, hφ, hμ⟩ := Extract.probabilitySubsequence L hL
  refine ⟨φ, μ, hφ, hμ, ?_, ?_⟩
  · exact Extract.preserveMarginal L μ ρ (fun x => x.1.2.2) φ continuous_fst.snd.snd hφ
      (by simpa only [he] using hobs) hμ
  · have hb := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fst.fst
    simpa only [Function.comp_apply, hf] using hb


open private measurable_centred_path from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private prefix_initial_tendsto weak_map_with_boundary
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open ComplexShiftLimits.ResidueSpec (centreRotation principalAngle SquareSummablePrimeWeights)

private def draw {s : ℕ} {I E : Type} {Γ : Set (CharacterExponent (Fin s))}
    (N : ℕ+) (w : Fin s → CoreSpec.CompletePhase) (l : I → CoreSpec.CompletePhase)
    (t : Fin s → ℝ) (d : AdmissibleMixed Γ I → CharacterComparison)
    (j : ℕ) (obs : ℕ → E) (n : ℕ) : SamplePoint s I (AdmissibleMixed Γ I) E :=
  ((((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ),
    fun h i => BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h)),
    ((fun h => (fun i => (w i).circleExtend ((n : ℤ) + h),
      fun i => (l i).circleExtend ((n : ℤ) + h))), obs n)),
    fun h a => (residualPhase (d a) (fun _ => mixedValue w l a.val) j).circleExtend
      ((n : ℤ) + h))

private theorem sample_position_positive {s : ℕ} {I E : Type} [Countable I]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Γ : Set (CharacterExponent (Fin s))}
    (N : ℕ → ℕ+) (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E) (d : AdmissibleMixed Γ I → CharacterComparison)
    (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hm : Tendsto (fun j => sampleLaw (N j) (w j) (l j) (t j) d j (obs j)) atTop (𝓝 μ)) :
    ∀ᵐ x ∂μ.toMeasure, 0 < x.1.1.2.1 := by
  let p (x : SamplePoint s I (AdmissibleMixed Γ I) E) := (x.1.1.1, x.1.1.2.1)
  have hp : Continuous p := continuous_fst.fst.fst.prodMk continuous_fst.fst.snd.fst
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm hp
  simp only [sampleLaw, probability_map_comp _ (measurable_of_countable _) hp.measurable] at h
  have he : μ.map p = ResidueSpecs.residuePositionLawValue :=
    tendsto_nhds_unique h (ComplexShiftLimits.ResidueSampling.residuePosition N hN)
  have hh : μ.toMeasure.map (fun x => (p x).2) = ResidueSpecs.positionMeasureValue := by
    have he' := congrArg (fun l => l.map Prod.snd) he
    rw [probability_map_comp _ hp.measurable measurable_snd] at he'
    have hm' := congrArg ProbabilityMeasure.toMeasure he'
    simp only [ProbabilityMeasure.toMeasure_map, Function.comp_def] at hm'
    rw [hm']
    change (ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue).map Prod.snd =
      ResidueSpecs.positionMeasureValue
    let : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
      ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hpos : ∀ᵐ u ∂ResidueSpecs.positionMeasureValue, 0 < u := by
    rw [ResidueSpecs.positionMeasureValue, ae_iff]
    have heq : {a : ℝ | ¬ 0 < a} ∩ Icc 0 1 = {0} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
      constructor
      · intro h
        exact le_antisymm (le_of_not_gt h.1) h.2.1
      · rintro rfl
        norm_num
    have H : MeasurableSet {x : ℝ | ¬ 0 < x} :=
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_id).compl
    rw [Measure.restrict_apply H, heq]
    exact measure_singleton 0
  rw [← hh] at hpos
  exact (ae_map_iff hp.snd.measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_id)).mp hpos

private theorem add_parameter {P D : Type} [MeasurableSpace P] [TopologicalSpace P]
    [BorelSpace P] [PolishSpace P] [MeasurableSpace D] [TopologicalSpace D]
    [BorelSpace D] [PolishSpace D]
    (N : ℕ → ℕ+) (X : ℕ → ℕ → P) (μ : ProbabilityMeasure P)
    (a : ℕ → D) (b : D)
    (hX : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (X j)) atTop (𝓝 μ))
    (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (fun n => (X j n, a j)))
      atTop (𝓝 (μ.map (fun x => (x, b)))) := by
  have eq (m : ProbabilityMeasure P) (d : D) :
      m.prod (diracProba d) = m.map (fun x => (x, d)) := by
    apply Subtype.ext
    change m.toMeasure.prod (Measure.dirac d) = (m.map (fun x => (x, d))).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, Measure.prod_dirac]
  have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hX.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp ha))
  change Tendsto (fun j => ((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
    (X j)).prod (diracProba (a j))) atTop (𝓝 (μ.prod (diracProba b))) at h
  rw [eq] at h
  refine h.congr fun j => ?_
  rw [eq]
  exact probability_map_comp _ (measurable_of_countable (X j))
    (show Measurable (fun x : P => (x, a j)) from measurable_id.prodMk measurable_const)

private theorem position_phase_at_integer (N : ℕ+) (t : ℝ) (n : ℕ) (h : ℤ)
    (hk : 0 < (n : ℤ) + h) :
    CharacterPhaseSpec.twist t N *
        positionPhase t ((n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹)) =
      CharacterPhaseSpec.twist t ((n : ℤ) + h).toNat := by
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hp : (0 : ℝ) < (n : ℝ) + (h : ℝ) := by exact_mod_cast hk
  have hc : (((n : ℤ) + h).toNat : ℝ) = (n : ℝ) + (h : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk.le
  change Circle.exp (t * Real.log (N : ℕ)) *
    Circle.exp (t * Real.log ((n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹))) =
      Circle.exp (t * Real.log (((n : ℤ) + h).toNat : ℝ))
  rw [hc, show (n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹) =
    ((n : ℝ) + (h : ℝ)) / (N : ℕ) by ring,
    Real.log_div hp.ne' hN.ne', ← Circle.exp_add]
  congr 1
  ring


open private monomial_continuous reindexComparison from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize

private theorem limit_character_identity {s : ℕ} {I E : Type} [Countable I]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Γ : Set (CharacterExponent (Fin s))}
    (N : ℕ → ℕ+) (w : ℕ → Fin s → CoreSpec.CompletePhase) (l : ℕ → I → CoreSpec.CompletePhase)
    (t : ℕ → Fin s → ℝ) (obs : ℕ → ℕ → E) (d : AdmissibleMixed Γ I → CharacterComparison)
    (μ : ProbabilityMeasure (SamplePoint s I (AdmissibleMixed Γ I) E))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hm : Tendsto (fun j => sampleLaw (N j) (w j) (l j) (t j) d j (obs j)) atTop (𝓝 μ))
    (a : AdmissibleMixed Γ I) (h : ℤ) (r : ℝ) (c η : Circle)
    (hs : SquareSummablePrimeWeights (principalAngle (d a).limitPhase))
    (hr : Tendsto (d a).frequency atTop (𝓝 r))
    (hc : HasCharacterCentreLimit N (d a) c)
    (hη : Tendsto (fun j => CharacterPhaseSpec.twist ((d a).frequency j) (N j)) atTop (𝓝 η)) :
    ∀ᵐ x ∂μ.toMeasure, mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 a.val =
      siteMultiplier (d a) c η r (ResidueSpecs.translateValue h x.1.1.1) x.1.1.2.1 * x.2 h a := by
  let P := SamplePoint s I (AdmissibleMixed Γ I) E
  let X (j : ℕ) := draw (N j) (w j) (l j) (t j) d j (obs j)
  let z (x : P) := x.1.1.1
  have hz : Continuous z := continuous_fst.fst.fst
  have hZ : Continuous (fun x : P => (x, z x)) := continuous_id.prodMk hz
  have hX := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm hZ
  have hX' : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun n : ℕ => (X j n, (n : ResidueSpecs.profiniteIntValue)))) atTop
      (𝓝 (μ.map fun x => (x, z x))) := by
    change Tendsto (fun j => ((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (X j)).map
      (fun x => (x, z x))) atTop _ at hX
    refine hX.congr fun j => ?_
    exact probability_map_comp _ (measurable_of_countable (X j)) hZ.measurable
  let W := (d a).limitPhase
  let χ := (d a).character
  let R (x : P) := PrimeCenterSpec.residueFactor χ W (z x) h
  have hR : Measurable R := ((measurable_pi_apply h).comp
    (measurable_residueFactor χ W)).comp hz.measurable
  have ha := PrimeCenter.adjoinFactor N X (μ.map fun x => (x, z x)) χ W hs hN hX'
  let pr (y : (P × ResidueSpecs.profiniteIntValue) × Path (ℝ × Circle)) :=
    (y.1.1, (y.2 h).2)
  have hpr : Continuous pr :=
    continuous_fst.fst.prodMk ((continuous_apply h).comp continuous_snd).snd
  let Y (j n : ℕ) := (X j n, PrimeCenterSpec.integerFactor χ W (N j) ((n : ℤ) + h))
  have hY : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (Y j))
      atTop (𝓝 (μ.map fun x => (x, R x))) := by
    have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ha hpr
    let K (y : P × ResidueSpecs.profiniteIntValue) :=
      (y, fun i => (PrimeCenterSpec.centredResidue (principalAngle W) y.2 i,
        PrimeCenterSpec.residueFactor χ W y.2 i))
    have hK : Measurable K := measurable_id.prodMk (Measurable.of_eval fun i =>
      (((measurable_pi_apply i).comp (measurable_centred_path (principalAngle W))).comp
        measurable_snd).prodMk
        (((measurable_pi_apply i).comp (measurable_residueFactor χ W)).comp measurable_snd))
    change Tendsto _ atTop (𝓝 (((μ.map fun x => (x, z x)).map K).map pr)) at he
    rw [probability_map_comp _ hK hpr.measurable,
      probability_map_comp _ hZ.measurable (hpr.measurable.comp hK)] at he
    refine he.congr fun j => ?_
    exact probability_map_comp _ (measurable_of_countable _) hpr.measurable
  let D := ℝ × ℝ × Circle × Circle
  let param (j : ℕ) : D := ((((N j : ℕ) : ℝ))⁻¹, (d a).frequency j,
    CharacterPhaseSpec.twist ((d a).frequency j) (N j), centreRotation W (N j))
  let limit : D := (0, r, η, c)
  have hparam : Tendsto param atTop (𝓝 limit) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).prodMk_nhds
      (hr.prodMk_nhds (hη.prodMk_nhds hc))
  let P' := (P × Circle) × D
  let aug (x : P) : P' := ((x, R x), limit)
  have haug : Measurable aug := (measurable_id.prodMk hR).prodMk measurable_const
  have haugLim : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun n => (Y j n, param j))) atTop (𝓝 (μ.map aug)) := by
    have heq : ((μ.map (fun x => (x, R x))).map (fun x => (x, limit))) = μ.map aug :=
      probability_map_comp μ (measurable_id.prodMk hR) (measurable_id.prodMk measurable_const)
    rw [← heq]
    exact add_parameter N Y _ param limit hY hparam
  let u (y : P') := y.1.1.1.1.2.1 + (h : ℝ) * y.2.1
  let v (y : P') := mixedValue (y.1.1.1.2.1 h).1 (y.1.1.1.2.1 h).2 a.val
  let F (y : P') : ℝ := dist (v y)
    (y.2.2.2.2 * y.2.2.2.1 * positionPhase y.2.2.1 (u y) * y.1.2 * y.1.1.2 h a)
  have hu : Continuous u := continuous_fst.fst.fst.fst.snd.fst.add
    (continuous_const.mul continuous_snd.fst)
  have hv : Continuous v := (monomial_continuous a.val.1).comp
      (((continuous_apply h).comp continuous_fst.fst.fst.snd.fst).fst) |>.mul
    ((monomial_continuous a.val.2).comp
      (((continuous_apply h).comp continuous_fst.fst.fst.snd.fst).snd))
  have hsnd : Continuous (fun y : P' => y.2.2.2.2 * y.2.2.2.1) :=
    continuous_snd.snd.snd.snd.mul continuous_snd.snd.snd.fst
  have hresid : Continuous (fun y : P' => y.1.1.2 h a) :=
    (continuous_apply a).comp ((continuous_apply h).comp continuous_fst.fst.snd)
  have hF : Measurable F := hv.measurable.dist
    (((hsnd.measurable.mul (Circle.exp.continuous.measurable.comp
      (measurable_snd.snd.fst.mul (Real.measurable_log.comp hu.measurable)))).mul
        measurable_fst.snd).mul hresid.measurable)
  have hcont (y : P') (hy : y ∈ {x | 0 < u x}) : ContinuousAt F y := by
    have hlog : ContinuousAt (fun x => Real.log (u x)) y :=
      (Real.continuousAt_log (ne_of_gt hy)).comp hu.continuousAt
    exact hv.continuousAt.dist (((hsnd.continuousAt.mul
      (Circle.exp.continuous.continuousAt.comp (continuous_snd.snd.fst.continuousAt.mul hlog))).mul
        continuous_fst.snd.continuousAt).mul hresid.continuousAt)
  have hfull : ∀ᵐ y ∂(μ.map aug).toMeasure, y ∈ {x | 0 < u x} := by
    rw [ProbabilityMeasure.toMeasure_map]
    have hG : MeasurableSet {x : P' | 0 < u x} := (isOpen_lt continuous_const hu).measurableSet
    apply (ae_map_iff haug.aemeasurable hG).mpr
    filter_upwards [sample_position_positive N w l t obs d μ hN hm] with x hx
    change 0 < x.1.1.2.1 at hx
    simpa only [u, aug, limit, mul_zero, add_zero] using hx
  have hexact (j n : ℕ) (hn : h.natAbs < n) : (0 : ℝ) = F (Y j n, param j) := by
    have hbound : -h ≤ (h.natAbs : ℤ) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -h))
    have hk : 0 < (n : ℤ) + h := by omega
    let k := ((n : ℤ) + h).toNat
    have htw := position_phase_at_integer (N j) ((d a).frequency j) n h hk
    have hfactor := congrArg (fun f : CoreSpec.CompletePhase => f k)
      (characterComparison_factorization (d a) (fun i => mixedValue (w i) (l i) a.val) j)
    change 0 = dist (mixedValue (fun i => w j i k) (fun i => l j i k) a.val)
      (centreRotation W (N j) * (CharacterPhaseSpec.twist ((d a).frequency j) (N j)) *
        positionPhase ((d a).frequency j) ((n : ℝ) / (N j : ℕ) + (h : ℝ) * (((N j : ℕ) : ℝ)⁻¹)) *
        PrimeCenterSpec.integerFactor χ W (N j) ((n : ℤ) + h) *
        residualPhase (d a) (fun _ => mixedValue (w j) (l j) a.val) j k)
    symm
    apply dist_eq_zero.mpr
    rw [mul_assoc (centreRotation W (N j)), htw]
    simp only [PrimeCenterSpec.integerFactor, CoreSpec.signedExtension, ite_eq_left hk]
    calc
      _ = mixedValue (w j) (l j) a.val k := by
        change _ = CharacterDataSpec.characterMonomial (w j) a.val.1 k *
          CharacterDataSpec.characterMonomial (l j) a.val.2 k
        rw [show CharacterDataSpec.characterMonomial (w j) a.val.1 k =
          CharacterDataSpec.characterMonomial (fun i => w j i k) a.val.1 from
            characterMonomial_eval (w j) a.val.1 k,
          show CharacterDataSpec.characterMonomial (l j) a.val.2 k =
          CharacterDataSpec.characterMonomial (fun i => l j i k) a.val.2 from
            characterMonomial_eval (l j) a.val.2 k]
        rfl
      _ = _ := hfactor
      _ = _ := by
        let C := CharacterPhaseSpec.characterStar χ k
        let T := CharacterPhaseSpec.twist ((d a).frequency j) k
        let V := W k
        let G := residualPhase (d a) (fun i => mixedValue (w i) (l i) a.val) j k
        let b := centreRotation W (N j)
        change C * T * V * G = b * T * (C * V / b) * G
        congr 1
        calc
          C * T * V = T * (C * V) := by ac_rfl
          _ = T * ((C * V / b) * b) := by rw [div_mul_cancel]
          _ = b * T * (C * V / b) := by ac_rfl
  have hl := weak_map_with_boundary (fun j => ShiftLimits.ProcessSpec.uniformPrefix (N j))
    (μ.map aug) (fun j n => (Y j n, param j)) (fun _ _ => (0 : ℝ)) F hF hcont
    hfull haugLim h.natAbs (prefix_initial_tendsto N hN h.natAbs) hexact
  have hconst (j : ℕ) : (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun _ => (0 : ℝ)) = diracProba 0 := by
    apply Subtype.ext
    change ((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (fun _ => (0 : ℝ))).toMeasure =
      Measure.dirac 0
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]
  have hmap : (μ.map aug).map F = diracProba (0 : ℝ) :=
    tendsto_nhds_unique hl (by simp only [hconst]; exact tendsto_const_nhds)
  have hzero : ∀ᵐ y ∂(μ.map aug).toMeasure, F y ∈ ({0} : Set ℝ) := by
    apply (ae_map_iff hF.aemeasurable (measurableSet_singleton 0)).mp
    rw [← ProbabilityMeasure.toMeasure_map, hmap]
    change ∀ᵐ y ∂Measure.dirac (0 : ℝ), y ∈ ({0} : Set ℝ)
    exact (ae_dirac_iff (measurableSet_singleton _)).mpr (Set.mem_singleton _)
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff haug.aemeasurable
    (hF (measurableSet_singleton 0))] at hzero
  filter_upwards [hzero] with x hx
  have he := dist_eq_zero.mp (Set.mem_singleton_iff.mp hx)
  simpa [F, aug, u, v, limit, R, z, siteMultiplier, PrimeCenterSpec.residueFactor,
    PrimeCenterSpec.centredResidue, ComplexShiftLimits.CentredLocalSpec.centredSeriesPath,
    ResidueSpecs.translateValue, ResidueSpecs.diagonalValue, ComplexShiftLimits.ResidueSpec.translate,
    ComplexShiftLimits.ResidueSpec.diagonal, W, χ] using he


theorem extractRestrictedAdmissible : extractRestrictedAdmissibleStatement := by
  classical
  intro s I E _ _ _ _ _ N Γ w l t obs ρ hN ht hw hl ho
  let J := AdmissibleMixed Γ I
  let f (j : ℕ) (a : J) := mixedValue (w j) (l j) a.val
  obtain ⟨α, d₀, r, η, hα, hsel⟩ := select_bounded_comparisons N f
    (fun a => mixed_bounded_comparison N w l a.val (hw a.val.1 a.property) hl)
  obtain ⟨c, β, hβ, hc⟩ := SeqCompactSpace.tendsto_subseq
    (fun j (a : J) => centreRotation (d₀ a).limitPhase (N (α j)))
  let ψ := α ∘ β
  let d₁ (a : J) := reindexComparison (d₀ a) β
  obtain ⟨γ, μ, hγ, hm, hμ, hb⟩ :=
    extract_sample (N ∘ ψ) (w ∘ ψ) (l ∘ ψ) (t ∘ ψ) (obs ∘ ψ) ρ d₁
      (ho.comp (hα.comp hβ).tendsto_atTop)
  let φ := ψ ∘ γ
  let d (a : J) := reindexComparison (d₀ a) (β ∘ γ)
  have hφ : StrictMono φ := (hα.comp hβ).comp hγ
  have hh : Tendsto (fun j => (N (φ j) : ℕ)) atTop atTop := hN.comp hφ.tendsto_atTop
  have hd (a : J) : IsCharacterComparisonAlong (N ∘ φ) (fun j => f (φ j) a) (d a) := by
    obtain ⟨⟨C, hC, hq, hB⟩, hp⟩ := (hsel a).1
    have hβγ := (hβ.comp hγ).tendsto_atTop
    exact ⟨⟨C, hC, hq, hβγ.eventually hB⟩, fun p => (hp p).comp hβγ⟩
  have hr (a : J) : Tendsto (d a).frequency atTop (𝓝 (r a)) :=
    (hsel a).2.1.comp (hβ.comp hγ).tendsto_atTop
  have hη (a : J) : Tendsto (fun j => CharacterPhaseSpec.twist ((d a).frequency j) (N (φ j)))
      atTop (𝓝 (η a)) :=
    (hsel a).2.2.comp (hβ.comp hγ).tendsto_atTop
  have hc' (a : J) : HasCharacterCentreLimit (N ∘ φ) (d a) (c a) :=
    (tendsto_pi_nhds.mp hc a).comp hγ.tendsto_atTop
  have he (j : ℕ) :
      sampleLaw (N (φ j)) (w (φ j)) (l (φ j)) (t (φ j)) d j (obs (φ j)) =
      sampleLaw (N (ψ (γ j))) (w (ψ (γ j))) (l (ψ (γ j))) (t (ψ (γ j))) d₁ (γ j)
        (obs (ψ (γ j))) := rfl
  have hm' : Tendsto (fun j =>
      sampleLaw (N (φ j)) (w (φ j)) (l (φ j)) (t (φ j)) d j (obs (φ j))) atTop (𝓝 μ) :=
    hm.congr fun j => (he j).symm
  have hb' : BackgroundSpec.IsBackgroundLimitAlong (N ∘ φ) (t ∘ φ) (μ.map (fun x => x.1.1)) := by
    refine ⟨fun i => ?_, hh, hb⟩
    obtain ⟨C, hC, hbound⟩ := ht i
    exact ⟨C, hC, fun j => hbound (φ j)⟩
  refine ⟨φ, d, r, c, η, μ, hφ, fun a => ⟨hd a, hr a, hc' a, hη a⟩, hm', hμ, hb', ?_⟩
  have hw' := (comparisonResidualBounds (N ∘ φ) (f ∘ φ) d hh hd).1
  exact ae_all_iff.mpr fun h => ae_all_iff.mpr fun a =>
    limit_character_identity (N ∘ φ) (w ∘ φ) (l ∘ φ) (t ∘ φ) (obs ∘ φ) d μ hh hm'
      a h (r a) (c a) (η a) (hw' a) (hr a) (hc' a) (hη a)

end
end ArithmeticShiftLaws
