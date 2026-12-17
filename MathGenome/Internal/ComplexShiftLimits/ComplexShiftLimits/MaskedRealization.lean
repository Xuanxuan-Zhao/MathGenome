import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointRealization
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ComplexShiftLimits

noncomputable section

open MaskedRealizationSpec
open private probability_map_comp weak_map_with_boundary prefix_initial_tendsto
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private adjoin_correction correctionValue correctionPath_measurable
  arithmeticRadius arithmeticRadius_mul arithmeticRadius_data arithmeticRadius_pos
  primeRadius admissible_unmasked unmasked_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus

private theorem mapPrefix {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (N : Positive) (f : ℕ → A) {g : A → B} (hg : Measurable g) :
    ((uniformPrefix N).map f).map g = (uniformPrefix N).map (fun n => g (f n)) :=
  probability_map_comp _ (measurable_of_countable _) hg

/-- A bounded initial segment can be omitted separately in each finite window. -/
private theorem markedBoundary {A E : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → Positive) (μ : ProbabilityMeasure A)
    (X : ℕ → ℕ → A) (Y : ℕ → ℕ → ProfiniteInt × ℝ × Path E)
    (F : A → ProfiniteInt × ℝ × Path E) (hF : Continuous F)
    (hN : Tendsto (fun k => (N k : ℕ)) atTop atTop)
    (hX : Tendsto (fun k => (uniformPrefix (N k)).map (X k)) atTop (𝓝 μ))
    (hY : ∀ H : Finset ℤ, ∃ B : ℕ, ∀ k n, B < n →
      ((Y k n).1, (Y k n).2.1, fun h : H => (Y k n).2.2 h) =
      ((F (X k n)).1, (F (X k n)).2.1, fun h : H => (F (X k n)).2.2 h)) :
    Tendsto (fun k => (uniformPrefix (N k)).map (Y k)) atTop (𝓝 (μ.map F)) := by
  let pack (x : ProfiniteInt × ℝ × Path E) : (ProfiniteInt × ℝ) × Path E :=
    ((x.1, x.2.1), x.2.2)
  let unpack (x : (ProfiniteInt × ℝ) × Path E) : ProfiniteInt × ℝ × Path E :=
    (x.1.1, x.1.2, x.2)
  have hp : Continuous pack := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hu : Continuous unpack := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have ht : Tendsto (fun k => (uniformPrefix (N k)).map (pack ∘ Y k))
      atTop (𝓝 (μ.map (pack ∘ F))) := by
    apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
    intro H
    let P (x : (ProfiniteInt × ℝ) × Path E) := (x.1, H.restrict x.2)
    have hP : Continuous P := continuous_fst.prodMk
      ((Finset.continuous_restrict H).comp continuous_snd)
    change Tendsto (fun k => ((uniformPrefix (N k)).map (pack ∘ Y k)).map P)
      atTop (𝓝 ((μ.map (pack ∘ F)).map P))
    simp_rw [mapPrefix _ _ hP.measurable]
    rw [probability_map_comp _ (hp.comp hF).measurable hP.measurable]
    obtain ⟨B, hB⟩ := hY H
    refine weak_map_with_boundary _ μ X (fun k n => P (pack (Y k n))) (P ∘ pack ∘ F)
      ((hP.comp hp).comp hF).measurable (G := univ) (fun _ _ =>
        ((hP.comp hp).comp hF).continuousAt) (Eventually.of_forall fun _ => mem_univ _)
      hX B (prefix_initial_tendsto N hN B) ?_
    intro k n hn
    have he := hB k n hn
    exact congrArg (fun x : ProfiniteInt × ℝ × (H → E) => ((x.1, x.2.1), x.2.2)) he
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hu
  simp_rw [mapPrefix _ _ hu.measurable] at h
  rw [probability_map_comp _ (hp.comp hF).measurable hu.measurable] at h
  exact h

private def discardedValue (n : Positive) : ℂ := if n = 1 then 1 else 0

private theorem discardedComplete : IsCompletelyMultiplicative discardedValue := by
  intro m n
  have h : m * n = 1 ↔ m = 1 ∧ n = 1 := by
    constructor
    · intro hmn
      have hnat : (m : ℕ) * (n : ℕ) = 1 := congrArg PNat.val hmn
      exact ⟨Subtype.ext (Nat.eq_one_of_mul_eq_one_right hnat),
        Subtype.ext (Nat.eq_one_of_mul_eq_one_left hnat)⟩
    · rintro ⟨rfl, rfl⟩
      simp
  by_cases hm : m = 1 <;> by_cases hn : n = 1 <;> simp [discardedValue, h, hm, hn]

private theorem discardedAt {v : ℤ} (hv : 1 < v) : extend discardedValue v = 0 := by
  have hp : 0 < v := by omega
  have hne : (⟨v.toNat, by omega⟩ : Positive) ≠ 1 := by
    intro he
    have h := congrArg PNat.val he
    change v.toNat = 1 at h
    omega
  change (if hh : 0 < v then discardedValue ⟨v.toNat, by omega⟩ else 1) = 0
  rw [dite_eq_left hp]
  exact ite_eq_right hne

theorem restoreDiscarded : restoreDiscardedStatement := by
  intro s t index f N μ h
  refine ⟨⟨h.1, ?_⟩, discardedComplete⟩
  let M (x : ProfiniteInt × ℝ × Path (Fin s → ℂ)) : ProfiniteInt × ℝ × Path (Fin t → ℂ) :=
    (x.1, x.2.1, fun h j => match index j with | some i => x.2.2 h i | none => 0)
  have hM : Continuous M := by
    refine continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_pi fun h => continuous_pi fun j => ?_))
    cases hi : index j with
    | none => exact continuous_const
    | some i => exact (continuous_apply i).comp ((continuous_apply h).comp continuous_snd.snd)
  apply markedBoundary N μ _ _ M hM h.1 h.2
  intro H
  refine ⟨H.sup (fun h => (1 - h).toNat), fun k n hn => ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (funext fun h => funext fun j => ?_))
  have hh := Finset.le_sup (f := fun h : ℤ => (1 - h).toNat) h.property
  have hv : 1 < (n : ℤ) + h.val := by omega
  change extend (fun m => match index j with | some i => f i m | none => discardedValue m)
    ((n : ℤ) + h.val) = (match index j with
      | some i => extend (f i) ((n : ℤ) + h.val)
      | none => 0)
  cases hi : index j with
  | none => simpa only [hi] using discardedAt hv
  | some i => rfl

theorem realizeZeroTuple : realizeZeroTupleStatement := by
  intro t N hN
  refine ⟨hN, ?_⟩
  let M (x : ProfiniteInt × ℝ) : ProfiniteInt × ℝ × Path (Fin t → ℂ) :=
    (x.1, x.2, 0)
  apply markedBoundary N _ _ _ M
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)) hN
    (ResidueSampling.residuePosition N hN)
  intro H
  refine ⟨H.sup (fun h => (1 - h).toNat), fun k n hn => ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (funext fun h => funext fun j => ?_))
  have hh := Finset.le_sup (f := fun h : ℤ => (1 - h).toNat) h.property
  exact discardedAt (by omega : 1 < (n : ℤ) + h.val)

private theorem fromCorrection_complete (J : PrimePowerTable) (a : Nat.Primes → ℝ)
    (g : Phase) (hJ : IsCompletePowerCorrection J) :
    IsCompletelyMultiplicative (GeneralModulusSpec.fromCorrection J a g) := by
  intro m n
  simp only [GeneralModulusSpec.fromCorrection, PowerCorrectionSpec.extendPrimePowers,
    PNat.mul_coe, Nat.factorization_mul m.ne_zero n.ne_zero]
  change ∀ p ν, J p ν = (J p 1)^ν at hJ
  apply Finsupp.prod_add_index'
  · intro p
    by_cases hp : p.Prime
    · simp only [dite_eq_left hp]
      rw [hJ ⟨p, hp⟩ 0]
      simp [PowerCorrectionSpec.radialPhasePower]
    · simp [hp]
  · intro p k l
    by_cases hp : p.Prime
    · simp only [dite_eq_left hp]
      rw [hJ ⟨p, hp⟩ (k + l), hJ ⟨p, hp⟩ k, hJ ⟨p, hp⟩ l]
      simp only [PowerCorrectionSpec.radialPhasePower, Nat.cast_add, add_mul,
        Real.exp_add, Complex.ofReal_mul, pow_add]
      ring
    · simp [hp]

private theorem fromCorrection_eq (J : PrimePowerTable) (a : Nat.Primes → ℝ)
    (g : Phase) (n : Positive) :
    GeneralModulusSpec.fromCorrection J a g n =
      extendPrimePowers J n * (arithmeticRadius a n : ℂ) * (g n.val : ℂ) := by
  have hm (m k : ℕ) (h : m.Coprime k) : g (m * k) = g m * g k := by
    obtain rfl | hp := m.eq_zero_or_pos
    · have hk : k = 1 := by simpa using h
      simp [hk]
    obtain rfl | hq := k.eq_zero_or_pos
    · have hm : m = 1 := by simpa using h
      simp [hm]
    exact g.map_mul hp hq
  have hg (p k : ℕ) (hp : 0 < p) : g (p ^ k) = g p ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, g.map_mul (pow_pos hp k) hp, ih, pow_succ]
  have he := Nat.multiplicative_factorization (fun m => g m) hm
    (ShiftLimits.Phase.one_apply g) n.ne_zero
  change g n.val = n.val.factorization.prod (fun p k => g (p ^ k)) at he
  rw [he]
  have coeR (f : ℕ → ℝ) (I : Finset ℕ) :
      ((∏ i ∈ I, f i : ℝ) : ℂ) = ∏ i ∈ I, (f i : ℂ) :=
    map_prod Complex.ofRealHom f I
  have coeC (f : ℕ → Circle) (I : Finset ℕ) :
      ((∏ i ∈ I, f i : Circle) : ℂ) = ∏ i ∈ I, (f i : ℂ) :=
    map_prod Circle.coeHom f I
  simp only [GeneralModulusSpec.fromCorrection, PowerCorrectionSpec.extendPrimePowers,
    arithmeticRadius, Finsupp.prod, coeC, coeR, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  simp [hprime, primeRadius, PowerCorrectionSpec.radialPhasePower, hg p _ hprime.pos, mul_assoc]

private def normalizedMultiplier (d : JointMaskCoordinate) (N : Positive) (n : ℕ) : Path ℂ :=
  fun h =>
    CorrectionLimitSpec.shiftedCorrection d.correction h n *
      ((RadialLimitSpec.normalizedObservation (arithmeticRadius d.logWeight) ∅
        (allPrimeLogWeights d.logWeight) N ((n : ℤ) + h)).2 : ℂ)

private def residueMultiplier (d : JointMaskCoordinate) (z : ProfiniteInt) : Path ℂ :=
  fun h => residueCorrection d.correction (ResidueSpec.translate h z) *
    (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight) (ResidueSpec.translate h z) : ℂ)

private theorem measurableResidueMultiplier (d : JointMaskCoordinate) :
    Measurable (residueMultiplier d) := by
  refine Measurable.of_eval fun h => ?_
  have hc := ((measurable_pi_apply h).comp (correctionPath_measurable d.correction)).fst
  have hr := (measurable_pi_apply h).comp
    (measurableUnmaskedRadiusPath ∅ (allPrimeLogWeights d.logWeight))
  exact hc.mul (Complex.continuous_ofReal.measurable.comp hr)

private theorem adjoinMultiplier {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] (N : ℕ → Positive)
    (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt)) (d : JointMaskCoordinate)
    (hd : IsAdmissibleJointMaskCoordinate d)
    (hN : Tendsto (fun k => (N k : ℕ)) atTop atTop)
    (hx : Tendsto (fun k => (uniformPrefix (N k)).map
      (fun n : ℕ => (x k n, (n : ProfiniteInt)))) atTop (𝓝 μ)) :
    Tendsto (fun k => (uniformPrefix (N k)).map (fun n : ℕ =>
      ((x k n, normalizedMultiplier d (N k) n), (n : ProfiniteInt)))) atTop
      (𝓝 (μ.map fun y => ((y.1, residueMultiplier d y.2), y.2))) := by
  let C := Path (ℂ × ℝ)
  let P := A × ProfiniteInt
  let c (n : ℕ) : C := fun h => correctionValue (CorrectionLimitSpec.shiftedCorrection d.correction h n)
  let c₀ (z : ProfiniteInt) : C := fun h =>
    correctionValue (residueCorrection d.correction (ResidueSpec.translate h z))
  let S (y : P × C) : (A × C) × ProfiniteInt := ((y.1.1, y.2), y.1.2)
  let G (y : P) : (A × C) × ProfiniteInt := ((y.1, c₀ y.2), y.2)
  have hS : Continuous S := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hm : Measurable (fun y : P => (y, c₀ y.2)) :=
    measurable_id.prodMk ((correctionPath_measurable d.correction).comp measurable_snd)
  have hG : Measurable G := hS.measurable.comp hm
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (adjoin_correction N x μ d.bad d.correction hd.2.2.2 hd.1 hN hx) hS
  simp_rw [mapPrefix _ _ hS.measurable] at hc
  rw [probability_map_comp _ hm hS.measurable] at hc
  have hc' : Tendsto (fun k => (uniformPrefix (N k)).map
    (fun n : ℕ => ((x k n, c n), (n : ProfiniteInt)))) atTop (𝓝 (μ.map G)) := hc
  have hr := RadialLimit.adjoinRadial N (fun k n => (x k n, c n)) (μ.map G)
    (arithmeticRadius d.logWeight) ∅ (allPrimeLogWeights d.logWeight)
    (arithmeticRadius_mul d.logWeight) (arithmeticRadius_data d.logWeight)
    (admissible_unmasked hd.2.2.1 ⟨hd.1, hd.2.1⟩) hN hc'
  let F (y : ((A × C) × ProfiniteInt) × Path (ℝ × ℝ)) : (A × Path ℂ) × ProfiniteInt :=
    ((y.1.1.1, fun h => (y.1.1.2 h).1 * ((y.2 h).2 : ℂ)), y.1.2)
  have hF : Continuous F := by
    refine (continuous_fst.fst.fst.prodMk (continuous_pi fun h => ?_)).prodMk continuous_fst.snd
    exact ((continuous_apply h).comp continuous_fst.fst.snd).fst.mul
      (Complex.continuous_ofReal.comp ((continuous_apply h).comp continuous_snd).snd)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr hF
  let R := RadialLimitSpec.radialObservation ∅ (allPrimeLogWeights d.logWeight)
  have hR : Measurable R := Measurable.of_eval fun h =>
    ((measurableRadialMask ∅).prodMk (measurableRadialRadius ∅ (allPrimeLogWeights d.logWeight))).comp
      (continuous_id.add continuous_const : Continuous (ResidueSpec.translate h)).measurable
  have hmR : Measurable (fun y : (A × C) × ProfiniteInt => (y, R y.2)) :=
    measurable_id.prodMk (hR.comp measurable_snd)
  simp_rw [mapPrefix _ _ hF.measurable] at ht
  rw [probability_map_comp _ hmR hF.measurable,
    probability_map_comp _ hG (hF.measurable.comp hmR)] at ht
  have he (y : P) : F (G y, R (G y).2) = ((y.1, residueMultiplier d y.2), y.2) := by
    refine Prod.ext (Prod.ext rfl (funext fun h => ?_)) rfl
    change residueCorrection _ _ *
      (RadialSpec.radialRadius ∅ (allPrimeLogWeights d.logWeight) (ResidueSpec.translate h y.2) : ℂ) = _
    exact congrArg (fun v : ℝ => residueCorrection d.correction (ResidueSpec.translate h y.2) *
      (v : ℂ)) (unmasked_eq d.logWeight (ResidueSpec.translate h y.2))
  have he' : (F ∘ (fun y => (y, R y.2))) ∘ G =
    fun y : P => ((y.1, residueMultiplier d y.2), y.2) := funext he
  rw [he'] at ht
  exact ht

private theorem adjoinMultipliers {s : ℕ} {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] (N : ℕ → Positive)
    (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (d : Fin s → JointMaskCoordinate) (hd : ∀ i, IsAdmissibleJointMaskCoordinate (d i))
    (hN : Tendsto (fun k => (N k : ℕ)) atTop atTop)
    (hx : Tendsto (fun k => (uniformPrefix (N k)).map
      (fun n : ℕ => (x k n, (n : ProfiniteInt)))) atTop (𝓝 μ)) :
    Tendsto (fun k => (uniformPrefix (N k)).map (fun n : ℕ =>
      ((x k n, fun i => normalizedMultiplier (d i) (N k) n), (n : ProfiniteInt)))) atTop
      (𝓝 (μ.map fun y => ((y.1, fun i => residueMultiplier (d i) y.2), y.2))) := by
  classical
  let V := Fin s → Path ℂ
  let F (S : Finset (Fin s)) (y : A × ProfiniteInt) : (A × V) × ProfiniteInt :=
    ((y.1, fun i => if i ∈ S then residueMultiplier (d i) y.2 else 0), y.2)
  let r (S : Finset (Fin s)) (k n : ℕ) : V :=
    fun i => if i ∈ S then normalizedMultiplier (d i) (N k) n else 0
  have hF (S : Finset (Fin s)) : Measurable (F S) := by
    refine (measurable_fst.prodMk (Measurable.of_eval fun i => ?_)).prodMk measurable_snd
    by_cases hi : i ∈ S
    · simpa [hi, Function.comp_def] using (measurableResidueMultiplier (d i)).comp
        (measurable_snd : Measurable (Prod.snd : A × ProfiniteInt → ProfiniteInt))
    · simp [hi]
  have ht (S : Finset (Fin s)) : Tendsto (fun k => (uniformPrefix (N k)).map
      (fun n : ℕ => ((x k n, r S k n), (n : ProfiniteInt)))) atTop (𝓝 (μ.map (F S))) := by
    induction S using Finset.induction_on with
    | empty =>
      have hc : Continuous (F ∅) := by
        refine (continuous_fst.prodMk (continuous_pi fun i => ?_)).prodMk continuous_snd
        simpa [F] using (continuous_const :
          Continuous (fun _ : A × ProfiniteInt => (0 : Path ℂ)))
      have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hc
      simp_rw [mapPrefix _ _ hc.measurable] at h
      simpa [F, r] using h
    | insert i S hi ih =>
      let U (y : ((A × V) × Path ℂ) × ProfiniteInt) : (A × V) × ProfiniteInt :=
        ((y.1.1.1, Function.update y.1.1.2 i y.1.2), y.2)
      have hU : Continuous U := by
        refine (continuous_fst.fst.fst.prodMk (continuous_pi fun j => ?_)).prodMk continuous_snd
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using
            (continuous_fst.snd : Continuous (fun y : ((A × V) × Path ℂ) × ProfiniteInt => y.1.2))
        · simp only [Function.update_of_ne hji]
          exact (continuous_apply j).comp (continuous_fst.fst.snd :
            Continuous (fun y : ((A × V) × Path ℂ) × ProfiniteInt => y.1.1.2))
      have q := adjoinMultiplier N (fun k n => (x k n, r S k n)) (μ.map (F S)) (d i) (hd i) hN ih
      let G (y : (A × V) × ProfiniteInt) := ((y.1, residueMultiplier (d i) y.2), y.2)
      have hG : Measurable G :=
        (measurable_fst.prodMk ((measurableResidueMultiplier (d i)).comp measurable_snd)).prodMk
          measurable_snd
      have hq := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ q hU
      simp_rw [mapPrefix _ _ hU.measurable] at hq
      rw [probability_map_comp _ hG hU.measurable,
        probability_map_comp _ (hF S) (hU.measurable.comp hG)] at hq
      have eqUpdate (v : Fin s → Path ℂ) :
          Function.update (fun j => if j ∈ S then v j else 0) i (v i) =
            fun j => if j ∈ insert i S then v j else 0 := by
        funext j
        by_cases hj : j = i <;> simp [hj]
      have er (k n : ℕ) : Function.update (r S k n) i (normalizedMultiplier (d i) (N k) n) =
          r (insert i S) k n := eqUpdate _
      have ef (y : A × ProfiniteInt) : U (G (F S y)) = F (insert i S) y := by
        exact Prod.ext (Prod.ext rfl (eqUpdate _)) rfl
      have ef' : (U ∘ G) ∘ F S = F (insert i S) := funext ef
      rw [ef'] at hq
      simpa only [U, er] using hq
  simpa [r, F] using ht Finset.univ

private theorem attachCentre {C A : Type} [TopologicalSpace C] [PolishSpace C]
    [MeasurableSpace C] [BorelSpace C] [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure A)
    (c : ℕ → C) (c₀ : C) (hc : Tendsto c atTop (𝓝 c₀))
    (hx : Tendsto (fun k => (uniformPrefix (N k)).map (x k)) atTop (𝓝 μ)) :
    Tendsto (fun k => (uniformPrefix (N k)).map (fun n => (x k n, c k))) atTop
      (𝓝 (μ.map fun y => (y, c₀))) := by
  have eqProd (ν : ProbabilityMeasure A) (v : C) :
      ν.prod (diracProba v) = ν.map (fun y => (y, v)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (ν : Measure A).prod (Measure.dirac v) = _
    rw [Measure.prod_dirac, ProbabilityMeasure.toMeasure_map]
  have hd := continuous_diracProba.continuousAt.tendsto.comp hc
  have ht : Tendsto (fun k => ((uniformPrefix (N k)).map (x k)).prod (diracProba (c k)))
      atTop (𝓝 (μ.prod (diracProba c₀))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hx.prodMk_nhds hd)
  have he (k : ℕ) :
      ((uniformPrefix (N k)).map (x k)).prod (diracProba (c k)) =
        (uniformPrefix (N k)).map (fun n => (x k n, c k)) := by
    rw [eqProd]
    exact mapPrefix (N k) (x k) (g := fun y => (y, c k))
      (measurable_id.prodMk measurable_const)
  simpa only [he, eqProd] using ht

private theorem maskedConvergence {s b l : ℕ} (d : JointMaskedModelData s b l)
    (N : ℕ → Positive) (g : Fin s → Phase)
    (hd : ∀ j, IsAdmissibleJointMaskCoordinate (d.coordinate j))
    (hg : IsMarkedShiftLimitAlong (fun _ => jointRow (fun j n => g j (n : ℕ)))
      N (jointModelMarkedLaw d.phase))
    (hc : Tendsto (fun k j => correctionCentre (d.coordinate j).logWeight (N k)) atTop
      (𝓝 (fun j => (d.coordinate j).drift))) :
    IsMarkedShiftLimitAlong (fun _ => jointRow (fun j =>
      GeneralModulusSpec.fromCorrection (d.coordinate j).correction (d.coordinate j).logWeight (g j)))
      N (jointMaskedMarkedLaw d) := by
  refine ⟨hg.1, ?_⟩
  let : PolishSpace Circle := (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  let Word := Path (NoiseSpec.Torus s)
  let V := Fin s → Path ℂ
  let A := ℝ × Word
  let P := (A × V) × ProfiniteInt
  let : PolishSpace Word := by dsimp [Word]; infer_instance
  let : PolishSpace A := by dsimp only [A]; infer_instance
  let : PolishSpace V := by dsimp [V]; infer_instance
  let : PolishSpace (A × V) := inferInstance
  let : ∀ p : Nat.Primes, PolishSpace (OrdinaryV89.PrimeIntegers p) :=
    fun p => by infer_instance
  let : PolishSpace ProfiniteInt := inferInstanceAs (PolishSpace (∀ p : Nat.Primes,
    OrdinaryV89.PrimeIntegers p))
  let : PolishSpace P := by dsimp only [P]; infer_instance
  let : OpensMeasurableSpace P := by
    dsimp only [P, A, Word, V]; infer_instance
  let x (k n : ℕ) : A := ((n : ℝ) / (N k : ℕ),
    ShiftLimits.ProcessSpec.shiftedRow (jointRow (fun j m => g j (m : ℕ))) n)
  let μ := jointModelMarkedLaw d.phase
  let S (y : ProfiniteInt × A) := y.swap
  have hS : Continuous S := continuous_snd.prodMk continuous_fst
  have hx := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hg.2 hS
  simp_rw [ShiftSpec.markedEmpiricalLaw, mapPrefix _ _ hS.measurable] at hx
  have hx' : Tendsto (fun k => (uniformPrefix (N k)).map
    (fun n : ℕ => (x k n, (n : ProfiniteInt)))) atTop (𝓝 (μ.map S)) := hx
  let T (y : A × ProfiniteInt) : P := ((y.1, fun j => residueMultiplier (d.coordinate j) y.2), y.2)
  have hT : Measurable T :=
    (measurable_fst.prodMk (Measurable.of_eval fun j =>
      (measurableResidueMultiplier (d.coordinate j)).comp measurable_snd)).prodMk measurable_snd
  let r (k n : ℕ) : P :=
    ((x k n, fun j => normalizedMultiplier (d.coordinate j) (N k) n), (n : ProfiniteInt))
  have hr : Tendsto (fun k => (uniformPrefix (N k)).map (r k)) atTop (𝓝 ((μ.map S).map T)) :=
    adjoinMultipliers N x (μ.map S) d.coordinate hd hg.1 hx'
  let c (k : ℕ) (j : Fin s) := correctionCentre (d.coordinate j).logWeight (N k)
  let c₀ (j : Fin s) := (d.coordinate j).drift
  let L (y : P) := (y, c₀)
  have hL : Measurable L := measurable_id.prodMk measurable_const
  have ht := attachCentre N r _ c c₀ hc hr
  let F (y : P × (Fin s → ℝ)) : ProfiniteInt × ℝ × Path (Fin s → ℂ) :=
    (y.1.2, y.1.1.1.1, fun h j =>
      y.1.1.2 j h * (Real.exp (y.2 j) : ℂ) * (y.1.1.1.2 h j : ℂ))
  have hF : Continuous F := by
    refine continuous_fst.snd.prodMk (continuous_fst.fst.fst.fst.prodMk
      (continuous_pi fun h => continuous_pi fun j => ?_))
    have h₁ := (continuous_apply h).comp ((continuous_apply j).comp
      (continuous_fst.fst.snd : Continuous (fun y : P × (Fin s → ℝ) => y.1.1.2)))
    have h₂ := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_apply j).comp (continuous_snd :
        Continuous (Prod.snd : P × (Fin s → ℝ) → (Fin s → ℝ)))))
    have h₃ := continuous_subtype_val.comp ((continuous_apply j).comp
      ((continuous_apply h).comp (continuous_fst.fst.fst.snd :
        Continuous (fun y : P × (Fin s → ℝ) => y.1.1.1.2))))
    exact (h₁.mul h₂).mul h₃
  have hlim : (((μ.map S).map T).map L).map F = jointMaskedMarkedLaw d := by
    rw [probability_map_comp _ hL hF.measurable,
      probability_map_comp _ hT (hF.measurable.comp hL),
      probability_map_comp _ hS.measurable ((hF.measurable.comp hL).comp hT)]
    change _ = μ.map (JointMaskedSpec.jointMaskedSample d)
    congr 1
    funext y
    refine Prod.ext rfl (Prod.ext rfl (funext fun h => funext fun j => ?_))
    change _ = correctionMultiplier _ _ _ _ * _
    simp only [Function.comp_apply, F, L, T, S, Prod.swap, residueMultiplier, c₀,
      residueCorrection, allPrimeLogWeights,
      PowerCorrectionSpec.correctionMultiplier]
    ring
  rw [← hlim]
  change Tendsto (fun k => (uniformPrefix (N k)).map _) atTop _
  let : SecondCountableTopology (P × (Fin s → ℝ)) := inferInstance
  let : PolishSpace (P × (Fin s → ℝ)) := by constructor
  apply markedBoundary N _ _ _ F hF hg.1 ht
  intro H
  refine ⟨H.sup (fun h => (-h).toNat), fun k n hn => ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (funext fun h => funext fun j => ?_))
  have hh := Finset.le_sup (f := fun h : ℤ => (-h).toNat) h.property
  have hp : 0 < (n : ℤ) + h.val := by omega
  let m : Positive := ⟨((n : ℤ) + h.val).toNat, by omega⟩
  let D := d.coordinate j
  change extend (GeneralModulusSpec.fromCorrection D.correction D.logWeight (g j))
      ((n : ℤ) + h.val) =
    normalizedMultiplier D (N k) n h.val * (Real.exp (c k j) : ℂ) *
      (extend (E := Circle) (fun p : Positive => g j p.val) ((n : ℤ) + h.val) : ℂ)
  simp only [ShiftSpec.extend, hp, dite_true, normalizedMultiplier,
    CorrectionLimitSpec.shiftedCorrection, RadialLimitSpec.normalizedObservation]
  change GeneralModulusSpec.fromCorrection D.correction D.logWeight (g j) m =
    extendPrimePowers D.correction m *
      ((Real.exp (-c k j) * arithmeticRadius D.logWeight m : ℝ) : ℂ) *
      (Real.exp (c k j) : ℂ) * (g j m.val : ℂ)
  have he : ((Real.exp (-c k j) * arithmeticRadius D.logWeight m : ℝ) : ℂ) *
      (Real.exp (c k j) : ℂ) = (arithmeticRadius D.logWeight m : ℂ) := by
    rw [← Complex.ofReal_mul, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [fromCorrection_eq, mul_assoc (extendPrimePowers _ _) _ (Real.exp (c k j) : ℂ), he]
set_option maxHeartbeats 700000 in
theorem realizeJointMaskedAlong : realizeJointMaskedAlongStatement := by
  intro s b l d N hd hmodel hN hcentre
  obtain ⟨v, φ, hv, hφ, hlim⟩ := realizeJointModelAlong d.phase N hmodel hN
    (continuous_snd.continuousAt.tendsto.comp hcentre)
  have hv₁ : v 1 = 1 := by
    have he : v 1 = v 1 * v 1 := by simpa only [one_mul] using hv 1 1
    exact mul_left_cancel (show v 1 * v 1 = v 1 * 1 by simpa only [mul_one] using he.symm)
  let g (j : Fin s) : Phase := ShiftLimits.Phase.ofFun
    (fun n => if hn : 0 < n then v ⟨n, hn⟩ j else 1) (by simp)
    (by simpa using congrFun hv₁ j) (by
      intro m n hm hn
      have he : (⟨m, hm⟩ : Positive) * ⟨n, hn⟩ = ⟨m * n, Nat.mul_pos hm hn⟩ :=
        Subtype.ext rfl
      simp only [dite_eq_left hm, dite_eq_left hn, dite_eq_left (Nat.mul_pos hm hn)]
      calc
        v ⟨m * n, Nat.mul_pos hm hn⟩ j = v (⟨m, hm⟩ * ⟨n, hn⟩) j :=
          congrArg (fun u => v u j) he.symm
        _ = v ⟨m, hm⟩ j * v ⟨n, hn⟩ j :=
          congrFun (hv (⟨m, hm⟩ : Positive) ⟨n, hn⟩) j)
  have hg (n : Positive) (j : Fin s) : g j n.val = v n j := dite_eq_left n.pos
  have he : jointRow (fun j n => g j (n : ℕ)) = extend v := by
    exact (jointExtension (fun j n => g j (n : ℕ))).trans
      (congrArg (ShiftSpec.extend (E := NoiseSpec.Torus s))
        (funext fun n => funext fun j => hg n j))
  have hphase : IsMarkedShiftLimitAlong (fun _ => jointRow (fun j n => g j (n : ℕ)))
    (N ∘ φ) (jointModelMarkedLaw d.phase) := by simpa only [he] using hlim
  let f (j : Fin s) := GeneralModulusSpec.fromCorrection (d.coordinate j).correction
    (d.coordinate j).logWeight (g j)
  have hc : Tendsto (fun k j => correctionCentre (d.coordinate j).logWeight ((N ∘ φ) k))
    atTop (𝓝 (fun j => (d.coordinate j).drift)) :=
    (continuous_fst.continuousAt.tendsto.comp hcentre).comp hφ.tendsto_atTop
  refine ⟨g, f, φ, hφ, hphase, ?_, maskedConvergence d (N ∘ φ) g hd hphase hc⟩
  intro j
  refine ⟨extendPrimePowersOne _, extendPrimePowersMultiplicative _, ?_, ?_⟩
  · intro p ν
    apply extendPrimePowersAt
    simp [(hd j).2.2.2.1 p, PowerCorrectionSpec.radialPhasePower]
  · exact fromCorrection_complete _ _ _

theorem realizeJointMasked : realizeJointMaskedStatement := by
  intro s b l d hd
  obtain ⟨N, hN, hc⟩ := hd.2.2
  obtain ⟨g, f, φ, _, _, hf, hl⟩ := realizeJointMaskedAlong d N hd.1 hd.2.1 hN hc
  exact ⟨f, N ∘ φ, fun j => ⟨(hf j).1, (hf j).2.1, (hf j).2.2.2⟩, hl⟩

end
end ComplexShiftLimits
