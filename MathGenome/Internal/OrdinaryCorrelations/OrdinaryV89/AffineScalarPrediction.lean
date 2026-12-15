import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineScalarPrediction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommon
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeighted
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineInitial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingToL1
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBackground
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCommon
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeighted
open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace OrdinaryV89.AffineScalarPrediction

open AffineRecords AffineModelSpec AffinePredictionSpec AffineScalarPredictionSpec
open CodingModelSpec CodingScaleSpec CodingTestsSpec CodingTableSpec

noncomputable section

theorem truncateRow_conditional : truncateRowStatement := by
  intro L L' s h z F hF
  classical
  rw [CodingRowsSpec.rowAverage, CodingRowsSpec.rowAverage]
  have he : (L.val : ℝ) / L'.val * ((s.val : ℝ) / L.val) =
      (s.val : ℝ) / L'.val := by
    field_simp
  rw [← mul_assoc, he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn ?_ ?_ ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa [CodingRowsSpec.rowIndices] using hj
  · exact fun _ _ => le_rfl
  · exact fun i _ _ => hF i

private theorem absoluteCodeInRescaledModel
    {k : ℕ} {v : Factors k} {A : Model v}
    (O : AffineRecordCodeSpec.Observable A) (B : Cutoff)
    (weighted : CodingWeightedSpec.WeightedStatement.{0}) :
    ∃ (Q : PrefixModel (PositiveRecord k)) (W : CodingObservableSpec.Observable Q)
      (N : ℕ → ℕ+) (L : ∀ n, CodingCodeSpec.Block Q (N n)) (κ : ℝ),
      Rescales A.prefixModel Q B.val B.property ∧ W.V = O.V ∧
      CodingCodeSpec.absoluteCode W L κ := by
  obtain ⟨_, Q, W, hr, hv, _, hs⟩ := AffineInitial.initialWeightedCode O B
  obtain ⟨κ, _, hw⟩ := weighted
  obtain ⟨N, L, hL⟩ := hw W hs
  exact ⟨Q, W, N, L, min κ (1 / 2), hr, hv,
    CodingToL1.absoluteCode_of_squaredCode W L κ hL⟩

private theorem residue_readable {Ω : Type*} [MeasurableSpace Ω]
    (Q : PrefixData Ω) (d : ℕ+) (R : ℝ) (hd : (d.val : ℝ) ≤ R) :
    letI : NeZero d.val := ⟨d.property.ne'⟩
    Measurable[Q.lowPrimeInformation R] (fun x => ProfiniteInt.residue d.val (Q.z x)) := by
  letI : NeZero d.val := ⟨d.property.ne'⟩
  change Measurable[Q.lowPrimeInformation R]
    (fun x => (ProfiniteInt.crt d.val).symm (ProfiniteInt.localResidues d.val (Q.z x)))
  let (p : d.val.primeFactors) : NeZero (ProfiniteInt.primePower d.val p) :=
    ⟨ProfiniteInt.primePower_ne_zero d.val p⟩
  apply (measurable_of_countable (ProfiniteInt.crt d.val).symm).comp
  refine @Measurable.of_eval Ω d.val.primeFactors (fun p => ZMod (ProfiniteInt.primePower d.val p))
    (Q.lowPrimeInformation R) _ _ fun p => ?_
  let q := ProfiniteInt.primeIndex p
  have hq : (q.val : ℝ) ≤ R := by
    apply le_trans _ hd
    exact_mod_cast Nat.le_of_dvd d.property (Nat.dvd_of_mem_primeFactors p.property)
  have hm : Measurable[Q.lowPrimeInformation R] (fun x => Q.z x q) :=
    Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup (fun p : {p : Nat.Primes // (p.val : ℝ) ≤ R} =>
        MeasurableSpace.comap (fun x => Q.z x p.val) inferInstance) ⟨q, hq⟩))
  exact (LocalUniformity.Compatible.Results.residue_continuous q.val
    (d.val.factorization p.val)).measurable.comp hm

private theorem phases_invariant {k : ℕ} {v : Factors k} (A : Model v) :
    Measurable[A.prefixModel.toPrefixData.invariant]
      (fun y : PositiveRecord k => y.val.2.2.1) := by
  intro s hs
  have hm : Measurable (fun y : PositiveRecord k => y.val.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  refine ⟨(hm hs).nullMeasurableSet, Filter.Eventually.of_forall fun y => ?_⟩
  change ((A.prefixModel.S y).val.2.2.1 ∈ s) = (y.val.2.2.1 ∈ s)
  rw [A.shift_eq]
  rfl

private theorem testFamilies {B : ℕ} (hB : 0 < B) (P₀ P : ℕ+)
    (hP : P.val = B * P₀.val) :
    testPrimes B P₀.val .q = largePrimes P ∧ testPrimes B P₀.val .r = smallPrimes B P := by
  have hmem (t : ℕ) (p : Nat.Primes) : p ∈ intervalPrimes t ↔ t < p.val ∧ p.val ≤ 2 * t :=
    (@Finset.mem_subtype ℕ Nat.Prime _ (Finset.Ioc t (2 * t)) p).trans Finset.mem_Ioc
  constructor
  · ext p
    exact (hmem _ p).trans (hP ▸ (AffinePrediction.memLargePrimes P p).symm)
  · ext p
    rw [show testPrimes B P₀.val .r = intervalPrimes P₀.val from rfl, hmem,
      AffinePrediction.memSmallPrimes _ _ _ hB, hP, Nat.mul_lt_mul_left hB,
      show 2 * (B * P₀.val) = B * (2 * P₀.val) by ac_rfl, Nat.mul_le_mul_left_iff hB]

/-- Replace the sets in a strongly measurable approximation by their versions in the given field. -/
private theorem measurableVersion {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : MeasurableSpace X} {f : X → ℝ}
    (hf : EventuallyMeasurable m (ae μ) f) :
    ∃ g : X → ℝ, Measurable[m] g ∧ f =ᵐ[μ] g := by
  have hs : StronglyMeasurable[eventuallyMeasurableSpace m (ae μ)] f :=
    hf.stronglyMeasurable
  clear hf
  induction f, hs using StronglyMeasurable.induction' with
  | const r => exact ⟨fun _ => r, measurable_const, Filter.EventuallyEq.rfl⟩
  | @pcw f g s hf hg hs ihf ihg =>
    obtain ⟨f', hmf, hef⟩ := ihf
    obtain ⟨g', hmg, heg⟩ := ihg
    obtain ⟨t, ht, het⟩ := hs
    classical
    refine ⟨t.piecewise f' g', hmf.piecewise ht hmg, ?_⟩
    filter_upwards [hef, heg, het] with x hx hy hz
    have hmem : x ∈ s ↔ x ∈ t := hz.to_iff
    by_cases h : x ∈ s
    · simp [h, hmem.mp h, hx]
    · have ht' : x ∉ t := fun ht => h (hmem.mpr ht)
      simp [h, ht', hy]
  | @lim f g hf hg ih hlim =>
    choose F hF hEq using ih
    refine ⟨fun x => limUnder atTop (fun n => F n x),
      (StronglyMeasurable.limUnder fun n => (hF n).stronglyMeasurable).measurable, ?_⟩
    filter_upwards [ae_all_iff.mpr hEq] with x hx
    exact ((hlim x).congr (fun n => hx n)).limUnder_eq.symm

/-- Factor a readable letter through the background and message and clip its measurable version. -/
private theorem decodeVersion {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    {m : MeasurableSpace X} {T : Type*} [MeasurableSpace T] {msg : X → T}
    {f : X → ℝ} (hf : EventuallyMeasurable (m ⊔ MeasurableSpace.comap msg inferInstance)
      (ae μ) f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ g : T → X → ℝ, (∀ t, Measurable[m] (g t)) ∧ (∀ t x, |g t x| ≤ 1) ∧
      f =ᵐ[μ] fun x => g (msg x) x := by
  obtain ⟨f', hm, he⟩ := @measurableVersion X mX μ _ f hf
  let pair := fun x => (x, msg x)
  let _ : MeasurableSpace X := m
  have hf' : Measurable[(m.prod (inferInstance : MeasurableSpace T)).comap pair] f' := by
    change Measurable[((m.comap Prod.fst) ⊔ (MeasurableSpace.comap Prod.snd inferInstance)).comap pair] f'
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    change Measurable[(m.comap id) ⊔ MeasurableSpace.comap msg inferInstance] f'
    rw [MeasurableSpace.comap_id]
    exact hm
  obtain ⟨g, hg, hge⟩ := hf'.exists_eq_measurable_comp
  refine ⟨fun t x => max (-1) (min 1 (g (x, t))), fun t =>
    measurable_const.max (measurable_const.min (hg.comp (measurable_id.prodMk measurable_const))),
    fun t x => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [he] with x hx
  have hv : g (x, msg x) = f x := (congrFun hge x).symm.trans hx.symm
  rw [hv, min_eq_right (abs_le.mp (hb x)).2, max_eq_right (abs_le.mp (hb x)).1]

private theorem row_nonneg (L s : ℕ) [NeZero L] [NeZero s] (z : ProfiniteInt)
    (F : Fin L → ℝ) (hF : ∀ i, 0 ≤ F i) :
    0 ≤ CodingRowsSpec.rowAverage ℝ L s z F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hF i)

private theorem row_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (L s : ℕ) [NeZero L] [NeZero s]
    {z : X → ProfiniteInt} (hz : Measurable z) {F : X → Fin L → ℝ}
    (hm : ∀ i, AEMeasurable (fun x => F x i) μ) {C : ℝ} (hb : ∀ x i, ‖F x i‖ ≤ C) :
    Integrable (fun x => CodingRowsSpec.rowAverage ℝ L s (z x) (F x)) μ := by
  classical
  unfold CodingRowsSpec.rowAverage CodingRowsSpec.rowIndices
  simp only [Finset.sum_filter]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i hi
  have hd : MeasurableSet {x | ProfiniteInt.Divides s (z x + (i.val : ProfiniteInt))} :=
    (ProfiniteInt.isClopen_residue_fiber s 0).1.measurableSet.preimage (hz.add measurable_const)
  have hI : Integrable (fun x => F x i) μ :=
    (integrable_const C).mono' (hm i).aestronglyMeasurable
      (Eventually.of_forall fun x => hb x i)
  convert hI.indicator hd using 1
  funext x
  by_cases hx : ProfiniteInt.Divides s (z x + (i.val : ProfiniteInt)) <;> simp [hx, Set.indicator]

/-- Cylinder tests marginalize the product law to the retained primes. -/
private theorem phaseLawSubset {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    {m : MeasurableSpace X} {F H : Finset Nat.Primes} (hFH : F ⊆ H)
    (z : X → ProfiniteInt) (hz : Measurable[mX] z)
    (hLaw : @CodingInvariantSpec.ConstantConditionalLaw X mX (PhaseVector H) inferInstance μ m (jointPhase H ∘ z)
      (Measure.pi fun p : ↥H => ProbabilityTheory.uniformOn (univ : Set (Fin p.val.val)))) :
    ∀ s : Set X, MeasurableSet[m] s → ∀ α : PhaseVector F,
      μ (s ∩ {x | jointPhase F (z x) = α}) = μ s * phaseMass F := by
  classical
  intro s hs α
  let rect (p : ↥H) : Set (Fin p.val.val) :=
    if hp : p.val ∈ F then {α ⟨p.val, hp⟩} else univ
  have hpre : (jointPhase H ∘ z) ⁻¹' univ.pi rect =
      {x | jointPhase F (z x) = α} := by
    ext x
    change (∀ p : ↥H, p ∈ (univ : Set ↥H) → jointPhase H (z x) p ∈ rect p) ↔ _
    simp only [mem_univ, forall_true_left, mem_ofPred_eq]
    constructor
    · intro h
      funext p
      simpa [rect, p.property, jointPhase] using h ⟨p.val, hFH p.property⟩
    · intro h p
      by_cases hp : p.val ∈ F
      · simpa [rect, hp, jointPhase] using congrFun h ⟨p.val, hp⟩
      · simp [rect, hp]
  have hm : Measurable[mX] (jointPhase H ∘ z) := @Measurable.of_eval X ↥H _ mX _ _ fun p => by
    letI : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
    exact (measurable_of_countable (fun a : ZMod p.val.val =>
      (⟨(-a).val, ZMod.val_lt _⟩ : Fin p.val.val))).comp
        ((ProfiniteInt.continuous_residue p.val.val).measurable.comp hz)
  have hr : MeasurableSet (univ.pi rect) :=
    MeasurableSet.univ_pi fun p => (rect p).toFinite.measurableSet
  have he := congrArg (fun ν : Measure (PhaseVector H) => ν (univ.pi rect)) (hLaw s hs)
  rw [Measure.map_apply hm hr, hpre,
    Measure.restrict_apply (hpre ▸ hm hr), Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    inter_comm] at he
  rw [he]
  congr 1
  have hf (p : ↥H) :
      ProbabilityTheory.uniformOn (univ : Set (Fin p.val.val)) (rect p) =
        if p.val ∈ F then (p.val.val : ℝ≥0∞)⁻¹ else 1 := by
    by_cases hp : p.val ∈ F
    · simp [rect, hp, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply,
        Measure.count_apply_finite]
    · simp [rect, hp]
  simp_rw [hf]
  unfold phaseMass
  change (∏ p : ↥H, if p.val ∈ F then ((p.val.val : ℝ≥0∞)⁻¹) else 1) =
    ∏ p : ↥F, (p.val.val : ℝ≥0∞)⁻¹
  rw [← Finset.prod_filter (fun p : ↥H => p.val ∈ F) (fun p => (p.val.val : ℝ≥0∞)⁻¹)]
  symm
  apply Finset.prod_bij (fun p hp => (⟨p.val, hFH p.property⟩ : ↥H))
  · intro p hp
    simp [p.property]
  · intro p _ q _ hp
    exact Subtype.ext (congrArg (fun t : ↥H => t.val) hp)
  · intro p hp
    exact ⟨⟨p.val, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

set_option maxHeartbeats 450000 in
private theorem transportedPrediction
    {k : ℕ} {v : Factors k} {A : Model v} (O : AffineRecordCodeSpec.Observable A)
    {Q : PrefixModel (PositiveRecord k)} (W : CodingObservableSpec.Observable Q)
    (hV : W.V = O.V)
    {B : ℕ} (hB : 0 < B) (hr : Rescales A.prefixModel Q B (Nat.cast_pos.mpr hB))
    (d₀ : ℕ+) {N : ℕ+} (hd : d₀.val ≤ N.val)
    {κ : ℝ} {a : Table κ N.val} {hκ : 0 < κ} {L : CodingCodeSpec.Block Q N}
    (g : CodingCommonSpec.Prediction L W B a hκ) (P J : ℕ+)
    (hP : P.val = B * scale a) (hJ : J.val = N.val.sqrt / B) :
    ∃ D : ScalarPrediction A d₀ B P J,
      (A.prefixModel.toPrefixData.lowPrimeInformation N.val).comap
        (Prod.fst : Sample k D.Aux → PositiveRecord k) ≤ D.context.background ∧
      D.context.messageCount.val = (CodingMessageSpec.alphabet W a hκ).card ∧
      0 ≤ AffineScalarPredictionSpec.combinedError O D ∧
      AffineScalarPredictionSpec.combinedError O D ≤
        ((scale a * N.val.sqrt : ℝ) / ((P * J).val : ℝ)) *
          (CodingCommonSpec.familyError L W a B .q 1 g.G +
            CodingCommonSpec.familyError L W a B .r 1 g.G) := by
  classical
  let Aux := CodingLiftSpec.Auxiliary a L.law
  let ν := CodingLiftSpec.auxiliaryLaw a L.law
  let μ := CodingCommonSpec.shortLaw L a
  -- Common prediction puts the auxiliary coordinate first.
  let sw : Sample k Aux ≃ᵐ Aux × PositiveRecord k := MeasurableEquiv.prodComm
  -- Keep the background fields explicit when elaborating ambient product measures.
  let bg (_ : Unit) := CodingCommonSpec.background L a
  let bg' (_ : Unit) := (bg ()).comap sw
  haveI : IsProbabilityMeasure ν := g.auxiliary_probability
  haveI : IsProbabilityMeasure (Q.M (CodingLiftSpec.shortCutoff a)) :=
    Q.probability _
  haveI : IsProbabilityMeasure (A.prefixModel.M (cutoff P)) :=
    A.prefixModel.probability _
  have hcut : Q.M (CodingLiftSpec.shortCutoff a) = A.prefixModel.M (cutoff P) := by
    rw [hr.prefix_law]
    congr 1
    apply Subtype.ext
    dsimp [CodingScaleSpec.scaledCutoff, CodingLiftSpec.shortCutoff, cutoff]
    rw [hP, Nat.cast_mul, mul_div_assoc]
  have hsw : MeasurePreserving sw (law A P ν) μ := by
    refine ⟨sw.measurable, ?_⟩
    change Measure.map Prod.swap ((A.prefixModel.M (cutoff P)).prod ν) = μ
    rw [Measure.prod_swap]
    exact congrArg (ν.prod) hcut.symm
  have hprior : (A.prefixModel.toPrefixData.lowPrimeInformation N.val).comap
      (Prod.fst : Sample k Aux → PositiveRecord k) ≤ bg' () := by
    rw [← hr.low_prime]
    have hm := (@measurable_snd Aux _ ⊥ (Q.toPrefixData.lowPrimeInformation N.val)).le
      g.contains_prior
    have hswap : Measurable[bg' (), bg ()] (sw : Sample k Aux → Aux × PositiveRecord k) :=
      Measurable.of_comap_le le_rfl
    exact (hm.comp hswap).comap_le
  have hbg : bg () ≤ inferInstanceAs
      (MeasurableSpace (NullMeasurableSpace (Aux × PositiveRecord k) μ)) := by
    have hs : CodingLiftSpec.sourceInformation Q.toPrefixData a ≤
        Q.toPrefixData.completedSpace :=
      CodingBackground.initialInformationLeCompleted Q.toPrefixData a
    apply sup_le
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact (measurable_fst ht).nullMeasurableSet
    · intro t ht
      obtain ⟨s, hs', rfl⟩ := ht
      have hn : NullMeasurableSet s Q.toPrefixData.reference := hs s hs'
      exact (hn.mono_ac
        (CodingModel.prefix_absolutelyContinuous Q.toPrefixData _)).preimage
          measurePreserving_snd.quasiMeasurePreserving
  have hbg' : bg' () ≤ completedSpace A P ν := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hn : NullMeasurableSet t μ := hbg t ht
    exact hn.preimage hsw.quasiMeasurePreserving
  let raw := CodingCommonSpec.shortMessage L W a hκ
  let alphabet := CodingMessageSpec.alphabet W a hκ
  let msg : Aux × PositiveRecord k → ↥alphabet := fun x => ⟨raw x, g.message_mem x⟩
  have hmsg : NullMeasurable msg μ := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact g.message_measurable ht
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (ν.prod (Q.M (CodingLiftSpec.shortCutoff a)))
    infer_instance
  have hcard : 0 < alphabet.card := by
    have hne : Nonempty (Aux × PositiveRecord k) := nonempty_of_isProbabilityMeasure μ
    exact Finset.card_pos.mpr ⟨raw hne.some, g.message_mem hne.some⟩
  let e : ↥alphabet ≃ Fin alphabet.card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  have hF : testPrimes B (scale a) .q = largePrimes P ∧
      testPrimes B (scale a) .r = smallPrimes B P :=
    testFamilies hB ⟨scale a, by unfold scale; positivity⟩ P hP
  have hphase :=
    phaseLawSubset (μ := μ) (m := bg ()) (F := largePrimes P ∪ smallPrimes B P)
      (H := CodingMessageSpec.testPrimesAt B a)
      (by rw [← hF.1, ← hF.2]; exact Finset.subset_union_left)
      (Q.z ∘ Prod.snd) (Q.measurable_z.comp measurable_snd) g.phase_law
  let context : PredictionContext A d₀ B P ν :=
    { auxiliary_probability := g.auxiliary_probability
      background := bg' ()
      background_le := hbg'
      time_readable := ((CodingInvariant.invariantTime A.prefixModel.toPrefixData).mono
        le_sup_left le_rfl).comp (Measurable.of_comap_le hprior)
      phases_readable := ((phases_invariant A).mono le_sup_left le_rfl).comp
        (Measurable.of_comap_le hprior)
      residue_readable := (residue_readable A.prefixModel.toPrefixData d₀ N.val
        (by exact_mod_cast hd)).comp (Measurable.of_comap_le hprior)
      phase_law := by
        intro s hs α
        obtain ⟨t, ht, rfl⟩ := hs
        have hswap := sw.map_apply (μ := law A P ν)
        rw [hsw.map_eq] at hswap
        let tα : Set (Aux × PositiveRecord k) :=
          {y | jointPhase (largePrimes P ∪ smallPrimes B P) (Q.z y.2) = α}
        have htα : {x : Sample k Aux |
            jointPhase (largePrimes P ∪ smallPrimes B P) (A.prefixModel.z x.1) = α} =
            sw ⁻¹' tα := by
          ext x
          change (jointPhase _ (A.prefixModel.z x.1) = α) ↔ (jointPhase _ (Q.z x.1) = α)
          rw [hr.residue]
        rw [htα, ← preimage_inter, ← hswap t, ← hswap (t ∩ tα)]
        exact hphase t ht α
      messageCount := ⟨alphabet.card, hcard⟩
      message := e ∘ msg ∘ sw
      message_measurable := (measurable_of_countable e).comp
        (hmsg.comp_quasiMeasurePreserving hsw.quasiMeasurePreserving) }
  -- Only the complete blocks are sent to the new decoder.
  let len : ℕ+ := ⟨starredLength (scale a) N.val, by
    unfold starredLength scale
    exact Nat.mul_pos (pow_pos (by decide) _) (Nat.sqrt_pos.mpr N.property)⟩
  have hlen : (P * J).val ≤ len.val := by
    change P.val * J.val ≤ scale a * N.val.sqrt
    rw [hP, hJ, mul_comm B, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  let inc : Fin (P * J).val → Fin len.val := Fin.castLE hlen
  have hm_comap : MeasurableSpace.comap msg inferInstance =
      MeasurableSpace.comap raw inferInstance := by
    have he : raw = Subtype.val ∘ msg := rfl
    rw [he, ← MeasurableSpace.comap_comp]
    rfl
  have hread (i : Fin (P * J).val) :
      EventuallyMeasurable (bg () ⊔ MeasurableSpace.comap msg inferInstance)
        (ae ((ν.prod Q.toPrefixData.reference))) (fun x => g.G x (inc i)) := by
    rw [hm_comap]
    exact (measurable_pi_apply (inc i)).comp_eventuallyMeasurable g.readable
  choose dec hdec hbd heq using fun i => decodeVersion (hread i) (fun x => g.bounded x (inc i))
  let D : ScalarPrediction A d₀ B P J :=
    { Aux := Aux
      auxiliaryLaw := ν
      context := context
      decode := fun m x i => dec i (e.symm m) (sw x)
      decode_measurable := fun m i => (hdec i (e.symm m)).comp
        (Measurable.of_comap_le (m₂ := bg ()) le_rfl)
      decode_bounded := fun m x i => hbd i (e.symm m) (sw x) }
  haveI : IsProbabilityMeasure Q.toPrefixData.reference :=
    CodingModel.reference_probability Q.toPrefixData
  have hac : μ ≪ ν.prod Q.toPrefixData.reference :=
    Measure.AbsolutelyContinuous.rfl.prod (CodingModel.prefix_absolutelyContinuous _ _)
  have hg' : ∀ᵐ x ∂μ, ∀ i, g.G x (inc i) = dec i (msg x) x :=
    hac.ae_le (ae_all_iff.mpr heq)
  let diff : Aux × PositiveRecord k → Fin len.val → ℝ := fun x i =>
    |CodingObservableSpec.word W len.val x.2 i - g.G x i|
  have hdiff (x) (i) : 0 ≤ diff x i := abs_nonneg _
  have hbdd (x) (i) : ‖diff x i‖ ≤ 2 := by
    dsimp [diff, CodingObservableSpec.word, CodingObservableSpec.letter]
    rw [abs_abs]
    calc
      _ ≤ |W.V (CodingObservableSpec.shift Q (i.val : ℤ) x.2)| + |g.G x i| := abs_sub _ _
      _ ≤ 2 := by
        have hw := W.abs_le_one (CodingObservableSpec.shift Q (i.val : ℤ) x.2)
        have hg := g.bounded x i
        linarith
  have hreadAll : AEMeasurable g.G μ := by
    apply NullMeasurable.aemeasurable
    intro s hs
    obtain ⟨t, ht, ht'⟩ := g.readable hs
    have hn : NullMeasurableSet t μ :=
      sup_le hbg (measurable_iff_comap_le.mp g.message_measurable) t ht
    exact hn.congr (Filter.EventuallyEq.symm (hac.ae_le ht'))
  have hdiffMeas (i : Fin len.val) : AEMeasurable (fun x => diff x i) μ := by
    have hm := (CodingObservable.word_properties W len.val).1
    exact continuous_abs.measurable.comp_aemeasurable (((measurable_pi_apply i).comp_aemeasurable
      ((hm.aemeasurable.mono_ac (CodingModel.prefix_absolutelyContinuous _ _)).comp_quasiMeasurePreserving
        measurePreserving_snd.quasiMeasurePreserving)).sub
      ((measurable_pi_apply i).comp_aemeasurable hreadAll))
  let shortDiff := fun x : Aux × PositiveRecord k => fun i => diff x (inc i)
  have hletter (x : Sample k Aux) (i : Fin (P * J).val) :
      CodingObservableSpec.word W len.val (sw x).2 (inc i) =
        O.V (CodingObservableSpec.shift A.prefixModel (i.val : ℤ) x.1) := by
    simp [CodingObservableSpec.word, CodingObservableSpec.letter, CodingObservableSpec.shift,
      hV, hr.shift, sw, inc]
    rfl
  have herr (F : Finset Nat.Primes) :
      let δ := fun x : Sample k Aux => fun i : Fin (P * J).val =>
        |O.V (CodingObservableSpec.shift A.prefixModel (i.val : ℤ) x.1) -
          D.decode (D.context.message x) x i|
      (∫ x, primeMean ℝ F (fun p => rowMean ℝ P J p (A.prefixModel.z x.1) (δ x))
        ∂law A P ν) ≤ ((len.val : ℝ) / (P * J).val) *
        ∑ p : ↥F, (F.card : ℝ)⁻¹ * (∫ x,
          (letI : NeZero len.val := ⟨len.property.ne'⟩
           letI : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
           CodingRowsSpec.rowAverage ℝ len.val p.val.val (Q.z x.2) (diff x)) ∂μ) := by
    intro δ
    let oldRow (p : Nat.Primes) (x : Aux × PositiveRecord k) :=
      letI : NeZero len.val := ⟨len.property.ne'⟩
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      CodingRowsSpec.rowAverage ℝ len.val p.val (Q.z x.2) (diff x)
    have hi (p : Nat.Primes) : Integrable (oldRow p) μ := by
      letI : NeZero len.val := ⟨len.property.ne'⟩
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      exact row_integrable len.val p.val (Q.measurable_z.comp measurable_snd) hdiffMeas hbdd
    let f := fun x : Aux × PositiveRecord k =>
      primeMean ℝ F (fun p => rowMean ℝ P J p (Q.z x.2) (shortDiff x))
    have hswapint : (∫ x, f (sw x) ∂law A P ν) = ∫ x, f x ∂μ :=
      hsw.integral_comp sw.measurableEmbedding _
    have hswapAE := hsw.quasiMeasurePreserving.ae hg'
    calc
      _ = ∫ x, f (sw x) ∂law A P ν := by
        apply integral_congr_ae
        filter_upwards [hswapAE] with x hx
        have hδ : δ x = shortDiff (sw x) := by
          funext i
          change |_ - dec i (e.symm (e (msg (sw x)))) (sw x)| = _
          rw [Equiv.symm_apply_apply, ← hx i, ← hletter x i]
        change (primeMean ℝ F fun p => rowMean ℝ P J p (A.prefixModel.z x.1) (δ x)) =
          primeMean ℝ F (fun p => rowMean ℝ P J p (Q.z x.1) (shortDiff (sw x)))
        rw [hr.residue, hδ]
      _ = ∫ x, f x ∂μ := hswapint
      _ ≤ ((len.val : ℝ) / (P * J).val) *
          ∫ x, primeMean ℝ F (fun p => oldRow p x) ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) ?_
          (Eventually.of_forall fun x => ?_)
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => by
            apply row_nonneg
            exact fun i => hdiff x (inc i))
        · exact ((integrable_finsetSum _ fun p _ => hi p).const_mul _).const_mul _
        · unfold f primeMean
          dsimp only
          rw [mul_left_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro p _
          exact truncateRow_conditional len (P * J) ⟨p.val, p.property.pos⟩ hlen
            (Q.z x.2) (diff x) (hdiff x)
      _ = _ := by
        congr 1
        unfold primeMean
        rw [integral_const_mul, integral_finsetSum F (fun p _ => hi p)]
        rw [← Finset.sum_coe_sort F (fun p => ∫ x, oldRow p x ∂μ), Finset.mul_sum, one_div]
  refine ⟨D, hprior, rfl, ?_, ?_⟩
  · unfold AffineScalarPredictionSpec.combinedError
    exact add_nonneg (integral_nonneg fun x => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p _ => row_nonneg _ _ _ _ fun i => abs_nonneg _))
      (integral_nonneg fun x => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun p _ => row_nonneg _ _ _ _ fun i => abs_nonneg _))
  · unfold AffineScalarPredictionSpec.combinedError
    rw [mul_add]
    apply add_le_add
    · rw [← hF.1]
      have h := herr (testPrimes B (scale a) .q)
      rw [show (len.val : ℝ) = (scale a : ℝ) * N.val.sqrt from Nat.cast_mul _ _] at h
      rw [CodingCommonSpec.familyError]
      simp only [PNat.val_ofNat, one_mul, starredRowAverage]
      exact h
    · rw [← hF.2]
      have h := herr (testPrimes B (scale a) .r)
      rw [show (len.val : ℝ) = (scale a : ℝ) * N.val.sqrt from Nat.cast_mul _ _] at h
      rw [CodingCommonSpec.familyError]
      simp only [PNat.val_ofNat, one_mul, starredRowAverage]
      exact h

private theorem tendsto_sqrt_atTop :
    Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b * b)] with n hn
  exact Nat.le_sqrt.mpr hn

private theorem blockRatioLimit (B : ℕ) (hB : 0 < B) (N P₀ P J : ℕ → ℕ+)
    (hP : ∀ n, (P n).val = B * (P₀ n).val)
    (hJ : ∀ n, (J n).val = (N n).val.sqrt / B)
    (hJlim : Tendsto (fun n => (J n).val) atTop atTop) :
    Tendsto (fun n => ((P₀ n).val * (N n).val.sqrt : ℝ) / ((P n * J n).val : ℝ))
      atTop (𝓝 1) := by
  have hJs : Tendsto (fun n => (B : ℝ) * (J n).val) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hJlim).const_mul_atTop (by positivity)
  have hsmall : Tendsto (fun n => (B : ℝ) / ((B : ℝ) * (J n).val)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hJs
  have hu : Tendsto (fun n => 1 + (B : ℝ) / ((B : ℝ) * (J n).val)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    apply (le_div_iff₀ (by positivity)).2
    simp only [one_mul, PNat.mul_coe, hP, Nat.cast_mul]
    have hd : B * (J n).val ≤ (N n).val.sqrt := by
      rw [hJ]
      exact Nat.mul_div_le _ _
    have hcast : (B : ℝ) * (J n).val ≤ (N n).val.sqrt := by exact_mod_cast hd
    nlinarith [mul_le_mul_of_nonneg_left hcast (show (0 : ℝ) ≤ (P₀ n).val by positivity)]
  · intro n
    have hu' : (N n).val.sqrt ≤ B * (J n).val + B := by
      rw [hJ]
      have hm := Nat.mod_add_div (N n).val.sqrt B
      have hl := Nat.mod_lt (N n).val.sqrt hB
      omega
    have huR : ((N n).val.sqrt : ℝ) ≤ (B : ℝ) * (J n).val + B := by exact_mod_cast hu'
    have hp : (0 : ℝ) < (P₀ n).val := by positivity
    have hb : (0 : ℝ) < (B : ℝ) * (J n).val := by positivity
    simp only [PNat.mul_coe, hP, Nat.cast_mul]
    rw [show (B : ℝ) * (P₀ n).val * (J n).val = (P₀ n).val * ((B : ℝ) * (J n).val) by ring,
      mul_div_mul_left _ _ hp.ne']
    apply (div_le_iff₀ hb).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hb.ne']
    exact huR

private theorem alphabetRateLimit {B : ℕ} (hB : 64 ≤ B)
    (N P₀ P : ℕ → ℕ+) (M : ℕ → ℕ+) {C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hP : ∀ n, (P n).val = B * (P₀ n).val)
    (hlog : ∀ n, Real.log (P₀ n).val ≤ C * Real.log (N n).val ^ 5)
    (hM : ∀ n, Real.log (M n).val ≤ K * (P n).val * ((N n).val : ℝ) ^ (-12 : ℝ))
    (hN : Tendsto (fun n => (N n).val) atTop atTop) :
    Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val))
      atTop (𝓝 0) := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hb' : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hlim : Tendsto (fun n => K * (Real.log B + C) * ((N n).val : ℝ) ^ (-7 : ℝ))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (7 : ℝ))).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
    simpa only [Function.comp_apply, mul_zero] using h.const_mul (K * (Real.log B + C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    have hp : (1 : ℝ) ≤ (P n).val := by exact_mod_cast (P n).property
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (M n).property))
      (div_nonneg (by positivity) (Real.log_nonneg hp))
  · intro n
    have hp₀ : (1 : ℝ) ≤ (P₀ n).val := by exact_mod_cast (P₀ n).property
    have hp : (1 : ℝ) < (P n).val := by
      rw [hP, Nat.cast_mul]
      nlinarith
    have hn : (1 : ℝ) ≤ (N n).val := by exact_mod_cast (N n).property
    have hn' : (0 : ℝ) < (N n).val := by positivity
    have hlog' : Real.log (P n).val ≤ (Real.log B + C) * ((N n).val : ℝ) ^ 5 := by
      rw [hP, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hpow : Real.log (N n).val ^ 5 ≤ ((N n).val : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.log_nonneg hn) (Real.log_le_self (by positivity)) _
      have hone : (1 : ℝ) ≤ ((N n).val : ℝ) ^ 5 := one_le_pow₀ hn
      nlinarith [hlog n, mul_le_mul_of_nonneg_left hpow hC.le,
        mul_le_mul_of_nonneg_left hone (Real.log_nonneg hb)]
    have hl := Real.log_pos hp
    calc
      _ = Real.log (M n).val * (Real.log (P n).val / (P n).val) := by
        dsimp only
        rw [div_div_eq_mul_div, mul_div_assoc]
      _ ≤ (K * (P n).val * ((N n).val : ℝ) ^ (-12 : ℝ)) *
          (Real.log (P n).val / (P n).val) :=
        mul_le_mul_of_nonneg_right (hM n) (by positivity)
      _ = K * ((N n).val : ℝ) ^ (-12 : ℝ) * Real.log (P n).val := by
        field_simp
      _ ≤ K * ((N n).val : ℝ) ^ (-12 : ℝ) *
          ((Real.log B + C) * ((N n).val : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast (x := ((N n).val : ℝ)) 5, Nat.cast_ofNat]
        rw [show K * ((N n).val : ℝ) ^ (-12 : ℝ) *
          ((Real.log B + C) * ((N n).val : ℝ) ^ (5 : ℝ)) =
          K * (Real.log B + C) * (((N n).val : ℝ) ^ (-12 : ℝ) *
            ((N n).val : ℝ) ^ (5 : ℝ)) by ring, ← Real.rpow_add hn']
        norm_num

theorem scalarPrediction_conditional
    (common : CodingCommonSpec.commonStatement.{0})
    (weighted : CodingWeightedSpec.WeightedStatement.{0}) :
    scalarPredictionStatement := by
  intro k v A O d₀ B hB
  have hb : 0 < B := by have := hB.1; omega
  obtain ⟨Q, W, N, L, κ, hr, hV, hcode⟩ :=
    absoluteCodeInRescaledModel O ⟨B, Nat.cast_pos.mpr hb⟩ weighted
  let E : Finset ℕ := {1}
  have hE : validDilates E := by simp [E, validDilates]
  obtain ⟨n₀, a, g, c, C, K, hc, hC, hK, hscale, herr⟩ :=
    common κ hcode.1 hcode.2.1 B ⟨hB.2, hB.1⟩ E hE W L hcode
  have hN := hcode.2.2.1.1
  have hJtop : Tendsto (fun n => (N n).val.sqrt / B) atTop atTop :=
    (show Tendsto (fun n : ℕ => n / B) atTop atTop from map_div_atTop_eq_nat B hb |>.le)
      |>.comp (tendsto_sqrt_atTop.comp hN)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hN.eventually_ge_atTop d₀.val)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hJtop.eventually_ge_atTop 1)
  -- Discard the initial indices before all three size conditions hold.
  let cut := max n₀ (max n₁ n₂)
  let idx := fun n : ℕ => n + cut
  have hi₀ (n) : n₀ ≤ idx n := by dsimp [idx, cut]; omega
  have hi₁ (n) : n₁ ≤ idx n := by dsimp [idx, cut]; omega
  have hi₂ (n) : n₂ ≤ idx n := by dsimp [idx, cut]; omega
  let N' := N ∘ idx
  let P₀ (n) : ℕ+ := ⟨scale (a (idx n) (hi₀ n)), by unfold scale; positivity⟩
  let P (n) : ℕ+ := ⟨B * (P₀ n).val, Nat.mul_pos hb (P₀ n).property⟩
  let J (n) : ℕ+ := ⟨(N' n).val.sqrt / B, hn₂ _ (hi₂ n)⟩
  have hP (n) : (P n).val = B * (P₀ n).val := rfl
  have hJ (n) : (J n).val = (N' n).val.sqrt / B := rfl
  choose D hprior hcard hnonneg hbound using fun n =>
    transportedPrediction O W hV hb hr d₀ (hn₁ (idx n) (hi₁ n))
      (g (idx n) (hi₀ n)) (P n) (J n) (hP n) (hJ n)
  have hN' : Tendsto (fun n => (N' n).val) atTop atTop := hN.comp (tendsto_add_atTop_nat cut)
  have hJ' : Tendsto (fun n => (J n).val) atTop atTop := hJtop.comp (tendsto_add_atTop_nat cut)
  have hratio := blockRatioLimit B hb N' P₀ P J hP hJ hJ'
  have hlower (n) : c * Real.log (N' n).val ^ 5 ≤ Real.log (P₀ n).val :=
    (hscale _ (hi₀ n)).2.1
  have hupper (n) : Real.log (P₀ n).val ≤ C * Real.log (N' n).val ^ 5 :=
    (hscale _ (hi₀ n)).2.2.1
  have hcost (n) : Real.log (D n).context.messageCount.val ≤
      K * (P n).val * ((N' n).val : ℝ) ^ (-12 : ℝ) := by
    rw [hcard]
    apply ((hscale _ (hi₀ n)).2.2.2).trans
    change K * (P₀ n).val * ((N' n).val : ℝ) ^ (-24 : ℝ) ≤ _
    have hp : ((P₀ n).val : ℝ) ≤ (P n).val := by
      rw [hP, Nat.cast_mul]
      have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp hK.le)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (N' n).property) (by norm_num))
      (by positivity) (by positivity)
  have hP' : Tendsto (fun n => (P n).val) atTop atTop := by
    have hnlog := Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN')
    have hlo : Tendsto (fun n => c * Real.log (N' n).val ^ 5) atTop atTop :=
      ((tendsto_pow_atTop (α := ℝ) (by decide : 5 ≠ 0)).comp hnlog).const_mul_atTop hc
    have hplog : Tendsto (fun n => Real.log (P₀ n).val) atTop atTop :=
      tendsto_atTop_mono hlower hlo
    have hpn : Tendsto (fun n => ((P₀ n).val : ℝ)) atTop atTop := by
      apply tendsto_atTop_mono _ hplog
      intro n
      exact Real.log_le_self (by positivity)
    have hpn' := (tendsto_natCast_atTop_iff (R := ℝ)).mp hpn
    apply tendsto_atTop_mono _ hpn'
    intro n
    rw [hP]
    exact Nat.le_mul_of_pos_left _ hb
  have herrors : Tendsto (fun n =>
      CodingCommonSpec.familyError (L (idx n)) W (a (idx n) (hi₀ n)) B .q 1
        (g (idx n) (hi₀ n)).G +
      CodingCommonSpec.familyError (L (idx n)) W (a (idx n) (hi₀ n)) B .r 1
        (g (idx n) (hi₀ n)).G) atTop (𝓝 0) := by
    convert herr.comp (tendsto_add_atTop_nat cut) using 1
    ext n
    simp only [Function.comp_apply, show n + cut = idx n from rfl, dite_eq_left (hi₀ n)]
    haveI : Unique ↥E := by
      dsimp [E]
      infer_instance
    rw [Fintype.sum_unique]
    have hdef : (default : ↥E).val = 1 := Finset.mem_singleton.mp (default : ↥E).property
    have hdil : (⟨(default : ↥E).val, hE.2 _ (default : ↥E).property⟩ : ℕ+) = 1 :=
      Subtype.ext hdef
    rw [hdil]
    rfl
  refine ⟨N', P₀, P, J, D, c, C, K, hc, hC, hK, fun n => ?_,
    hN', hP', hJ', hratio, alphabetRateLimit hB.1 N' P₀ P _ hC hK hP hupper hcost hN', ?_⟩
  · exact ⟨(hscale _ (hi₀ n)).1, hlower n, hupper n, hP n, hJ n, hprior n, hcost n⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [P₀, N', Function.comp_def] using hratio.mul herrors) hnonneg hbound

end
end OrdinaryV89.AffineScalarPrediction

theorem _root_.«OrdinaryV89».«AffineScalarPrediction».«scalarPrediction» : _root_.«OrdinaryV89».«AffineScalarPredictionSpec».«scalarPredictionStatement» :=
  @_root_.«OrdinaryV89».«AffineScalarPrediction».«scalarPrediction_conditional» (@_root_.«OrdinaryV89».«CodingCommon».«common».{0}) (@_root_.«OrdinaryV89».«CodingWeighted».«weighted».{0})
theorem _root_.«OrdinaryV89».«AffineScalarPrediction».«truncateRow» : _root_.«OrdinaryV89».«AffineScalarPredictionSpec».«truncateRowStatement» :=
  @_root_.«OrdinaryV89».«AffineScalarPrediction».«truncateRow_conditional»
