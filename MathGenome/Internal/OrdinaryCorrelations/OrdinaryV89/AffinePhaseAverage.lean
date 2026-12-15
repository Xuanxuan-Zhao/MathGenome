import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePhaseAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingHoeffding
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators

namespace OrdinaryV89.AffinePhaseAverage

open AffinePhaseAverageSpec AffinePredictionSpec AffineModelSpec AffineRecords
open CodingRowsSpec

noncomputable section

private def uniformFin (s : ℕ) : Measure (Fin s) := uniformOn univ

private instance (s : ℕ) [NeZero s] : IsProbabilityMeasure (uniformFin s) := by
  let : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩⟩
  unfold uniformFin
  infer_instance

private theorem uniformFin_singleton {s : ℕ} (a : Fin s) :
    uniformFin s {a} = (s : ℝ≥0∞)⁻¹ := by
  simp [uniformFin, uniformOn_univ, div_eq_mul_inv]

private theorem integral_uniformFin {s : ℕ} (f : Fin s → ℝ) :
    (∫ a, f a ∂uniformFin s) = (s : ℝ)⁻¹ * ∑ a, f a := by
  have hm : uniformFin s = (s : ℝ≥0∞)⁻¹ • Measure.count := by
    ext t ht
    rw [uniformFin, uniformOn_univ]
    simp [div_eq_mul_inv, mul_comm]
  rw [hm, integral_smul_measure, integral_count]
  simp

private def phaseLaw (W : Finset Nat.Primes) : Measure (PhaseVector W) :=
  Measure.pi fun p : W => uniformFin p.val.val

private instance (W : Finset Nat.Primes) : IsProbabilityMeasure (phaseLaw W) := by
  let (p : W) : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
  unfold phaseLaw
  infer_instance

private theorem phaseLaw_singleton {W : Finset Nat.Primes} (α : PhaseVector W) :
    phaseLaw W {α} = phaseMass W := by
  rw [phaseLaw, Measure.pi_singleton]
  simp only [uniformFin_singleton, phaseMass]

private theorem integral_phaseAverage {L s : ℕ} [NeZero L] [NeZero s]
    (f : Fin L → ℝ) :
    (∫ a, phaseAverage ℝ L (a : Fin s) f ∂uniformFin s) = intervalAverage ℝ L f := by
  classical
  rw [integral_uniformFin]
  simp only [phaseAverage, phaseIndices, Finset.sum_filter, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hsum (i : Fin L) :
      (∑ a : Fin s, if i.val % s = a.val then f i else 0) = f i := by
    let a : Fin s := ⟨i.val % s, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne s))⟩
    simp only [show ∀ b : Fin s, (i.val % s = b.val) = (a = b) from
      fun b => propext (show a.val = b.val ↔ a = b from Fin.ext_iff.symm), Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hsum]
  unfold intervalAverage
  field_simp

private theorem phaseAverage_bound {L s : ℕ} [NeZero L] [NeZero s]
    (α : Fin s) (f : Fin L → ℝ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i, |f i| ≤ R) :
    |phaseAverage ℝ L α f - intervalAverage ℝ L f| ≤ (2 + (s : ℝ) / L) * R := by
  let z : ProfiniteInt := -(α.val : ProfiniteInt)
  have hz : phase s z = α := by
    apply Fin.ext
    change (-ProfiniteInt.residue s (-(α.val : ProfiniteInt))).val = α.val
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt α.isLt]
  have hrow : (s : ℝ) / L * ((phaseIndices L α).card : ℝ) ≤ 1 + (s : ℝ) / L := by
    have h := CodingRowLaws.rowBound L s z
    change CodingRows.rowAverage ℝ L s z (fun _ => 1) ≤ _ at h
    rw [CodingRows.rowAverageAtPhase] at h
    change phaseAverage ℝ L (phase s z) (fun _ => 1) ≤ _ at h
    rw [hz] at h
    simpa [phaseAverage] using h
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hphase : |phaseAverage ℝ L α f| ≤ (1 + (s : ℝ) / L) * R := by
    rw [phaseAverage, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ) / L)]
    calc
      _ ≤ (s : ℝ) / L * ∑ i ∈ phaseIndices L α, |f i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((s : ℝ) / L * ((phaseIndices L α).card : ℝ)) * R := by
        rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hf i) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hrow hR
  have hint : |intervalAverage ℝ L f| ≤ R := by
    rw [intervalAverage, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (L : ℝ))]
    calc
      _ ≤ 1 / (L : ℝ) * ∑ i, |f i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ 1 / (L : ℝ) * ∑ _ : Fin L, R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hf i) (by positivity)
      _ = R := by simp [hL]
  calc
    _ ≤ |phaseAverage ℝ L α f| + |intervalAverage ℝ L f| := abs_sub _ _
    _ ≤ _ := by linarith [add_le_add hphase hint]

/-- A copy of the sample space with only its background σ-algebra. -/
private def Background (Ω : Type) (_ : MeasurableSpace Ω) := Ω

private instance {Ω : Type} (m : MeasurableSpace Ω) : MeasurableSpace (Background Ω m) := m

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

private abbrev primes (B : ℕ) (P : ℕ+) := largePrimes P ∪ smallPrimes B P

private def observedPhase (A : Model v) (B : ℕ) (P : ℕ+) (x : Sample k Aux) :
    PhaseVector (primes B P) :=
  jointPhase (primes B P) (A.prefixModel.z x.1)

private theorem observedPhase_measurable :
    Measurable (observedPhase (Aux := Aux) A B P) := by
  refine measurable_pi_iff.mpr fun p => ?_
  let : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
  change Measurable (fun x : Sample k Aux => phase p.val.val (A.prefixModel.z x.1))
  exact ((measurable_of_countable
    (fun r : ZMod p.val.val => (⟨(-r).val, ZMod.val_lt _⟩ : Fin p.val.val))).comp
      (ProfiniteInt.continuous_residue p.val.val).measurable).comp
    (A.prefixModel.measurable_z.comp measurable_fst)

private def backgroundValue (C : PredictionContext A d₀ B P ν)
    (x : Sample k Aux) : Background (Sample k Aux) C.background := x

private theorem backgroundValue_measurable (C : PredictionContext A d₀ B P ν) :
    Measurable[completedSpace A P ν] (backgroundValue C) :=
  fun _ hs => C.background_le _ hs

private theorem original_le_completed :
    (inferInstance : MeasurableSpace (Sample k Aux)) ≤ completedSpace A P ν :=
  fun _ hs => hs.nullMeasurableSet

private theorem map_pair_of_singletons {Ω D S : Type} [MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : Measure S) [IsProbabilityMeasure σ]
    {b : Ω → D} {a : Ω → S} (hb : Measurable b) (ha : Measurable a)
    (h : ∀ (s : Set D), MeasurableSet s → ∀ j : S,
      μ (b ⁻¹' s ∩ a ⁻¹' {j}) = μ.map b s * σ {j}) :
    μ.map (fun x => (b x, a x)) = (μ.map b).prod σ := by
  classical
  have hp := hb.prodMk ha
  let : IsProbabilityMeasure (μ.map (fun x => (b x, a x))) :=
    ⟨by rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_prod
  intro s t hs ht
  have ht' : s ×ˢ t = ⋃ j : t, s ×ˢ {j.val} := by
    ext x
    aesop
  have hdis : Pairwise (fun i j : t => Disjoint (s ×ˢ ({i.val} : Set S)) (s ×ˢ {j.val})) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij (Subtype.ext (Set.mem_singleton_iff.mp hi.2 |>.symm.trans
      (Set.mem_singleton_iff.mp hj.2)))
  rw [ht', measure_iUnion hdis (fun j => hs.prod (measurableSet_singleton j.val)),
    measure_iUnion hdis (fun j => hs.prod (measurableSet_singleton j.val))]
  congr 1
  funext j
  rw [Measure.map_apply hp (hs.prod (measurableSet_singleton j.val)), Measure.prod_prod]
  exact h s hs j.val

private theorem completed_probability (C : PredictionContext A d₀ B P ν) :
    IsProbabilityMeasure (law A P ν).completion := by
  let _ := C.auxiliary_probability
  let _ := A.prefixModel.probability (cutoff P)
  constructor
  exact (Measure.completion_apply (law A P ν) univ).trans
    (measure_univ (μ := (A.prefixModel.M (cutoff P)).prod ν))

private abbrev Completed (A : Model v) (P : ℕ+) (ν : Measure Aux) :=
  NullMeasurableSpace (Sample k Aux) (law A P ν)

private def sampleMap {T : Type} [MeasurableSpace T] (f : Completed A P ν → T) :
    Measure T :=
  Measure.map f (law A P ν).completion

/-- The joint law on the background and all prime phases factors by the
conditional singleton formula in the prediction context. -/
private theorem joint_map (C : PredictionContext A d₀ B P ν) :
    sampleMap (A := A) (P := P) (ν := ν)
        (fun x => (backgroundValue C x, observedPhase A B P x)) =
      (sampleMap (A := A) (P := P) (ν := ν) (backgroundValue C)).prod
        (phaseLaw (primes B P)) := by
  let _ := completed_probability C
  let b : Completed A P ν → Background (Sample k Aux) C.background := fun x => backgroundValue C x
  let a : Completed A P ν → PhaseVector (primes B P) := fun x => observedPhase A B P x
  have hb : Measurable b := backgroundValue_measurable C
  have ha : Measurable a := (observedPhase_measurable (A := A) (B := B) (P := P) (Aux := Aux)).nullMeasurable
  change (law A P ν).completion.map (fun x => (b x, a x)) =
    ((law A P ν).completion.map b).prod _
  refine map_pair_of_singletons (law A P ν).completion _ hb ha ?_
  intro s hs j
  rw [Measure.map_apply hb hs, phaseLaw_singleton]
  exact C.phase_law s hs j

private theorem integral_on_completion {g : Sample k Aux → ℝ}
    (hg : Measurable[completedSpace A P ν] g) :
    (∫ x : Completed A P ν, g x ∂(law A P ν).completion) =
      ∫ x, g x ∂law A P ν := by
  let f : Completed A P ν → Sample k Aux := fun x => x
  have hm : Measurable f := original_le_completed
  have he : (law A P ν).completion.map f = law A P ν := by
    ext t ht
    exact (Measure.map_apply hm ht).trans (Measure.completion_apply _ _)
  have hg' : NullMeasurable g (law A P ν) := hg
  have hf : AEStronglyMeasurable g ((law A P ν).completion.map f) :=
    he.symm ▸ hg'.aemeasurable.aestronglyMeasurable
  exact (integral_map hm.aemeasurable hf).symm.trans
    (congrArg (fun μ => ∫ x, g x ∂μ) he)

open CodingHoeffding.Specs (tailBound FamilyHypotheses)

private abbrev scalarAverage := @CodingHoeffding.Specs.average

private def maxAverage {D S : Type} {K M : ℕ} (hK : 0 < K)
    (X : D → Fin K → Fin M → S → ℝ) (p : D × S) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun j => |scalarAverage (X p.1 j) p.2|)

private theorem maxAverage_ge {D S : Type} {K M : ℕ} (hK : 0 < K)
    (X : D → Fin K → Fin M → S → ℝ) (p : D × S) (j : Fin K) :
    |scalarAverage (X p.1 j) p.2| ≤ maxAverage hK X p :=
  Finset.le_sup' (fun m => |scalarAverage (X p.1 m) p.2|) (Finset.mem_univ j)

/-- At each fixed background a maximizing hypothetical message is a measurable
selector on the finite phase space. The resulting bound holds after integrating
over the background. -/
private theorem maxAverage_integral {D S : Type} [MeasurableSpace D] [MeasurableSpace S]
    [Finite S] [MeasurableSingletonClass S]
    (μ : Measure D) [IsProbabilityMeasure μ] (σ : Measure S) [IsProbabilityMeasure σ]
    {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (X : D → Fin K → Fin M → S → ℝ)
    (hm : ∀ j i, Measurable (fun p : D × S => X p.1 j i p.2))
    (hh : ∀ b, FamilyHypotheses σ (X b) R)
    (hb : ∀ b j i a, |X b j i a| ≤ R) :
    Measurable (maxAverage hK X) ∧ Integrable (maxAverage hK X) (μ.prod σ) ∧
      (∫ p, maxAverage hK X p ∂μ.prod σ) ≤ δ + R * tailBound M K R δ := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hme : Measurable (maxAverage hK X) := by
    have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin K)))
      Finset.univ_nonempty (f := fun j (p : D × S) => |scalarAverage (X p.1 j) p.2|)
      (fun j _ => continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ => hm j i).div_const _))
    convert h using 1
    funext p
    exact (Finset.sup'_apply (C := fun _ : D × S => ℝ) Finset.univ_nonempty
      (fun j q => |scalarAverage (X q.1 j) q.2|) p).symm
  have hbound (p : D × S) : ‖maxAverage hK X p‖ ≤ R := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      (H := Finset.univ_nonempty) (fun j => |scalarAverage (X p.1 j) p.2|)
    change maxAverage hK X p = _ at hj
    rw [hj, Real.norm_eq_abs, abs_abs, scalarAverage, CodingHoeffding.Specs.average, abs_div, abs_of_nonneg (show 0 ≤ (M : ℝ) from Nat.cast_nonneg M)]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).2
    calc
      _ ≤ ∑ i : Fin M, |X p.1 j i p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin M, R := Finset.sum_le_sum fun i _ => hb p.1 j i p.2
      _ = R * M := by simp [mul_comm]
  have hi : Integrable (maxAverage hK X) (μ.prod σ) :=
    Integrable.of_bound hme.aestronglyMeasurable _ (ae_of_all _ hbound)
  refine ⟨hme, hi, ?_⟩
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ _ : D, δ + R * tailBound M K R δ ∂μ := ?_
    _ = _ := by simp
  apply integral_mono hi.integral_prod_left (integrable_const _)
  intro b
  have hchoice (a : S) : ∃ j, maxAverage hK X (b, a) = |scalarAverage (X b j) a| := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      (H := Finset.univ_nonempty) (fun j => |scalarAverage (X b j) a|)
    exact ⟨j, hj⟩
  choose f hf using hchoice
  simp only [hf]
  exact (CodingHoeffding.messageBounds σ hM hK (X b) R δ hR hδ (hh b)).2 f
    (measurable_of_countable f).aemeasurable

private def familyEmbedding (B : ℕ) (P : ℕ+) (large : Bool) :
    ↥(primeFamily B P large) ↪ ↥(primes B P) :=
  ⟨fun p => ⟨p.val, by
    cases large <;> [exact Finset.mem_union_right _ p.property;
      exact Finset.mem_union_left _ p.property]⟩,
    fun p q h => Subtype.ext (congrArg (fun t : ↥(primes B P) => t.val) h)⟩

private theorem phase_coordinate_indep {W : Finset Nat.Primes} {M : ℕ}
    (e : Fin M ↪ ↥W) :
    iIndepFun (fun i (α : PhaseVector W) => α (e i)) (phaseLaw W) := by
  let (p : W) : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
  have h : iIndepFun (fun (p : W) (α : PhaseVector W) => α p) (phaseLaw W) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  exact h.precomp e.injective

private theorem integral_centered {L s : ℕ} [NeZero L] [NeZero s] (f : Fin L → ℝ) :
    (∫ a, phaseAverage ℝ L (a : Fin s) f - intervalAverage ℝ L f ∂uniformFin s) = 0 := by
  have hf : Integrable (fun a : Fin s => phaseAverage ℝ L a f) (uniformFin s) :=
    Integrable.of_finite
  rw [integral_sub hf (integrable_const _), integral_phaseAverage]
  simp

private theorem phasePrimeBound (hB : 0 < B) (large : Bool)
    (p : ↥(primeFamily B P large)) : (p.val.val : ℝ) / (P * J).val ≤ 2 := by
  have h : p.val.val ≤ 2 * P.val := by
    cases large
    · have hp := ((AffinePrediction.memSmallPrimes B P p.val hB).mp p.property).2
      exact (Nat.le_mul_of_pos_left _ hB).trans hp
    · exact ((AffinePrediction.memLargePrimes P p.val).mp p.property).2
  apply (div_le_iff₀ (Nat.cast_pos.mpr (P * J).property)).2
  have hJ : P.val ≤ (P * J).val := Nat.le_mul_of_pos_right _ J.property
  exact_mod_cast h.trans (Nat.mul_le_mul_left 2 hJ)

private theorem selected_bound {Ω D S : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]
    (μ : Measure Ω) (β : Measure D) [IsProbabilityMeasure β]
    (σ : Measure S) [IsProbabilityMeasure σ]
    {T : Ω → D × S} (hT : Measurable T) (hmap : μ.map T = β.prod σ)
    {K M : ℕ} (hK : 0 < K) (hM : 0 < M) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (X : D → Fin K → Fin M → S → ℝ)
    (hm : ∀ j i, Measurable (fun p : D × S => X p.1 j i p.2))
    (hh : ∀ b, FamilyHypotheses σ (X b) R)
    (hb : ∀ b j i a, |X b j i a| ≤ R)
    {f : Ω → Fin K} (hf : Measurable f) :
    Integrable (fun x => |scalarAverage (X (T x).1 (f x)) (T x).2|) μ ∧
      (∫ x, |scalarAverage (X (T x).1 (f x)) (T x).2| ∂μ) ≤
        δ + R * tailBound M K R δ := by
  have ⟨hmaxm, hmaxi, hmax⟩ := maxAverage_integral β σ hK hM hR hδ X hm hh hb
  have hmaxi' : Integrable (maxAverage hK X) (μ.map T) := hmap.symm ▸ hmaxi
  have hmax_comp := (integrable_map_measure hmaxm.aestronglyMeasurable hT.aemeasurable).1 hmaxi'
  have hg : Measurable (fun x => |scalarAverage (X (T x).1 (f x)) (T x).2|) := by
    have hfun : Measurable (fun p : (D × S) × Fin K =>
        |scalarAverage (X p.1.1 p.2) p.1.2|) :=
      measurable_from_prod_countable_left fun j =>
        continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ => hm j i).div_const _)
    exact hfun.comp (hT.prodMk hf)
  have hge (x : Ω) := maxAverage_ge hK X (T x) (f x)
  have hgi : Integrable _ μ :=
    hmax_comp.mono' hg.aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_abs] using (show |scalarAverage (X (T x).1 (f x)) (T x).2| ≤ (maxAverage hK X ∘ T) x from hge x))
  refine ⟨hgi, (integral_mono hgi hmax_comp hge).trans ?_⟩
  change (∫ x, maxAverage hK X (T x) ∂μ) ≤ _
  rw [← integral_map hT.aemeasurable hmaxi'.aestronglyMeasurable, hmap]
  exact hmax

private def deviation (C : PredictionContext A d₀ B P ν) (F : Arrays C J)
    (large : Bool) (x : Sample k Aux) : ℂ :=
  primeMean ℂ (primeFamily B P large) (fun p =>
    rowMean ℂ P J p (A.prefixModel.z x.1) (F.value (C.message x) x p) -
      intervalMean ℂ P J (F.value (C.message x) x p))

set_option maxHeartbeats 800000 in
private theorem deviation_measurable (C : PredictionContext A d₀ B P ν) (F : Arrays C J)
    (large : Bool) : Measurable[completedSpace A P ν] (deviation C F large) := by
  let T := Completed A P ν
  let y : T → ProfiniteInt := fun x => A.prefixModel.z x.1
  have hy : Measurable y := (A.prefixModel.measurable_z.comp measurable_fst).nullMeasurable
  let m : T → Fin C.messageCount.val := fun x => C.message x
  have hm : Measurable m := C.message_measurable
  let f (p : Nat.Primes) (i : Fin (P * J).val) : T → ℂ := fun x => F.value (m x) x p i
  have hf (p i) : Measurable (f p i) := by
    have hg : Measurable (fun z : T × Fin C.messageCount.val => F.value z.2 z.1 p i) :=
      measurable_from_prod_countable_left fun j => (F.measurable_value j p i).mono C.background_le le_rfl
    exact hg.comp (measurable_id.prodMk hm)
  have hrow (p : Nat.Primes) : Measurable (fun x : T =>
      rowMean ℂ P J p (y x) (fun i => f p i x)) := by
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    let : NeZero (P * J).val := ⟨(P * J).property.ne'⟩
    have ha : Measurable (fun x => phase p.val (y x)) := by
      exact ((measurable_of_countable (fun r : ZMod p.val => (⟨(-r).val, ZMod.val_lt _⟩ : Fin p.val))).comp
        (ProfiniteInt.continuous_residue p.val).measurable).comp hy
    have hg : Measurable (fun z : T × Fin p.val =>
        phaseAverage ℂ (P * J).val z.2 (fun i => f p i z.1)) := by
      apply measurable_from_prod_countable_left
      intro a
      unfold phaseAverage
      exact (Finset.measurable_sum (phaseIndices (P * J).val a) fun i _ => hf p i).const_mul _
    convert hg.comp (measurable_id.prodMk ha) using 1
    ext x
    exact CodingRows.rowAverageAtPhase ℂ _ _ _ _
  change Measurable (fun x : T => deviation C F large x)
  unfold deviation primeMean
  refine (Finset.measurable_sum _ fun p _ => (hrow p).sub ?_).const_mul _
  unfold intervalMean intervalAverage
  exact (Finset.measurable_sum Finset.univ fun i _ => hf p i).const_mul _

set_option maxHeartbeats 1200000 in
private theorem component_bound (C : PredictionContext A d₀ B P ν) (F : Arrays C J)
    (hB : 0 < B) (large : Bool) (hM : 0 < (primeFamily B P large).card)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hF : ∀ m x p i, ‖F.value m x p i‖ ≤ R)
    (l : ℂ →L[ℝ] ℝ) (hl : ∀ z, |l z| ≤ ‖z‖) :
    Integrable (fun x : Completed A P ν => |l (deviation C F large x)|) (law A P ν).completion ∧
      (∫ x : Completed A P ν, |l (deviation C F large x)| ∂(law A P ν).completion) ≤
        δ + 4 * R * tailBound (primeFamily B P large).card C.messageCount.val (4 * R) δ := by
  classical
  let V := primeFamily B P large
  let e : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let w := e.toEmbedding.trans (familyEmbedding B P large)
  let L := (P * J).val
  let : NeZero L := ⟨(P * J).property.ne'⟩
  let D := Background (Sample k Aux) C.background
  let T := Completed A P ν
  let b : T → D := fun x => backgroundValue C x
  let a : T → PhaseVector (primes B P) := fun x => observedPhase A B P x
  let m : T → Fin C.messageCount.val := fun x => C.message x
  let f (y : D) (j : Fin C.messageCount.val) (i : Fin V.card) : Fin L → ℝ :=
    fun t => l (F.value j y (e i).val t)
  let Y (y : D) (j : Fin C.messageCount.val) (i : Fin V.card) :
      Fin (w i).val.val → ℝ :=
    fun α => phaseAverage ℝ L α (f y j i) - intervalAverage ℝ L (f y j i)
  let X (y : D) (j : Fin C.messageCount.val) (i : Fin V.card)
      (α : PhaseVector (primes B P)) := Y y j i (α (w i))
  have hb : Measurable b := backgroundValue_measurable C
  have ha : Measurable a := (observedPhase_measurable (A := A) (B := B) (P := P) (Aux := Aux)).nullMeasurable
  let μ := (law A P ν).completion
  let β := μ.map b
  let _ := completed_probability C
  let : IsProbabilityMeasure β :=
    ⟨by change (μ.map b) univ = 1; rw [Measure.map_apply hb MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hmap : μ.map (fun x => (b x, a x)) = β.prod (phaseLaw (primes B P)) := joint_map C
  have hXm (j i) : Measurable (fun p : D × PhaseVector (primes B P) => X p.1 j i p.2) := by
    apply measurable_from_prod_countable_left
    intro α
    have hf (t : Fin L) : Measurable (fun y : D => f y j i t) :=
      l.continuous.measurable.comp (F.measurable_value j (e i).val t)
    unfold X Y phaseAverage intervalAverage
    exact ((Finset.measurable_sum (phaseIndices L (α (w i))) fun t _ => hf t).const_mul _).sub
      ((Finset.measurable_sum Finset.univ fun t _ => hf t).const_mul _)
  have hXb (y j i α) : |X y j i α| ≤ 4 * R := by
    let : NeZero (w i).val.val := ⟨(w i).val.property.ne_zero⟩
    have h := phaseAverage_bound (α (w i)) (f y j i) hR.le
      (fun t => (hl _).trans (hF j y (e i).val t))
    have hp : ((w i).val.val : ℝ) / L ≤ 2 := phasePrimeBound (J := J) hB large (e i)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  have hX (y : D) : FamilyHypotheses (phaseLaw (primes B P)) (X y) (4 * R) := by
    intro j
    refine ⟨(phase_coordinate_indep w).comp (Y y j) (fun _ => measurable_of_countable _),
      fun _ => (measurable_of_countable _).aemeasurable, ?_, fun i => ae_of_all _ (hXb y j i)⟩
    intro i
    let (p : ↥(primes B P)) : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
    have hp := measurePreserving_eval (fun p : ↥(primes B P) => uniformFin p.val.val) (w i)
    have hg : AEStronglyMeasurable (Y y j i) (uniformFin (w i).val.val) :=
      (measurable_of_countable _).aestronglyMeasurable
    change (∫ α, Y y j i (α (w i)) ∂phaseLaw (primes B P)) = 0
    calc
      _ = ∫ α, Y y j i α ∂uniformFin (w i).val.val :=
        (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)).symm.trans
          (congrArg (fun μ => ∫ α, Y y j i α ∂μ) hp.map_eq)
      _ = 0 := integral_centered _
  have hsel := selected_bound μ β (phaseLaw (primes B P)) (hb.prodMk ha) hmap
    C.messageCount.property hM (by positivity : 0 < 4 * R) hδ X hXm hX hXb
    (show Measurable m from C.message_measurable)
  have he (x : T) : scalarAverage (X (b x) (m x)) (a x) = l (deviation C F large x) := by
    have hr (i : Fin V.card) :
        X (b x) (m x) i (a x) =
          l (rowMean ℂ P J (e i).val (A.prefixModel.z x.1) (F.value (C.message x) x (e i).val) -
            intervalMean ℂ P J (F.value (C.message x) x (e i).val)) := by
      change _ = l (CodingRows.rowAverage ℂ _ _ _ _ - _)
      rw [CodingRows.rowAverageAtPhase]
      change _ = l (phaseAverage ℂ L (phase (e i).val.val (A.prefixModel.z x.1)) _ -
        intervalAverage ℂ L _)
      simp only [X, Y, f, a, b, m, backgroundValue, observedPhase, jointPhase, w,
        Function.Embedding.trans_apply, Equiv.toEmbedding_apply, familyEmbedding,
        phaseAverage, intervalAverage, map_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_div, ← Complex.real_smul, map_smul, map_sum, smul_eq_mul]
      rfl
    unfold scalarAverage CodingHoeffding.Specs.average deviation primeMean
    simp_rw [hr]
    simp only [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.real_smul, map_smul, map_sum, smul_eq_mul]
    rw [div_eq_inv_mul, one_div]
    let g (p : Nat.Primes) := l
      (rowMean ℂ P J p (A.prefixModel.z x.1) (F.value (C.message x) x p) -
        intervalMean ℂ P J (F.value (C.message x) x p))
    have hs : (∑ i, g (e i).val) = ∑ p ∈ V, g p := by
      calc
        _ = ∑ p : V, g p.val := Equiv.sum_comp e (fun p => g p.val)
        _ = _ := Finset.sum_attach V g
    exact congrArg (fun s : ℝ => (V.card : ℝ)⁻¹ * s) hs
  obtain ⟨hi, hle⟩ := hsel
  have hfun : (fun x : T => |scalarAverage (X (b x) (m x)) (a x)|) =
      (fun x : T => |l (deviation C F large x)|) := funext fun x => congrArg abs (he x)
  exact ⟨hfun ▸ hi, hfun ▸ hle⟩

private theorem error_bound (C : PredictionContext A d₀ B P ν) (F : Arrays C J)
    (hB : 0 < B) (large : Bool) (hM : 0 < (primeFamily B P large).card)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hF : ∀ m x p i, ‖F.value m x p i‖ ≤ R) :
    error C F large ≤ 2 * (δ + 4 * R *
      tailBound (primeFamily B P large).card C.messageCount.val (4 * R) δ) := by
  let T := Completed A P ν
  let μ := (law A P ν).completion
  let g : T → ℂ := fun x => deviation C F large x
  have hg : Measurable g := deviation_measurable C F large
  obtain ⟨hre, hreb⟩ := component_bound C F hB large hM hR hδ hF
    Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨him, himb⟩ := component_bound C F hB large hM hR hδ hF
    Complex.imCLM Complex.abs_im_le_norm
  change (∫ x, ‖deviation C F large x‖ ∂law A P ν) ≤ _
  rw [← integral_on_completion (A := A) (P := P) (ν := ν) hg.norm]
  calc
    (∫ x, ‖g x‖ ∂μ) ≤ ∫ x, |(g x).re| + |(g x).im| ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg (g x)) (hre.add him)
        (ae_of_all _ fun x => Complex.norm_le_abs_re_add_abs_im (g x))
    _ = (∫ x, |(g x).re| ∂μ) + ∫ x, |(g x).im| ∂μ := integral_add hre him
    _ ≤ _ := by simpa only [two_mul, Complex.reCLM_apply, Complex.imCLM_apply, g, μ] using
      add_le_add hreb himb

open LocalUniformity.GramSpec (primeBand)

private theorem primeBand_eq (x : ℝ) (hx : 0 ≤ x) :
    primeBand x false true = (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime := by
  classical
  ext p
  have hmem : p ∈ LocalUniformity.primesUpTo (2 * x) ↔ p.Prime ∧ (p : ℝ) ≤ 2 * x :=
    LocalUniformity.mem_primesUpTo (2 * x) p
  simp only [primeBand, Finset.mem_filter, hmem,
    Bool.false_eq_true, ↓reduceIte, Finset.mem_Ioc, Nat.floor_lt hx,
    Nat.le_floor_iff (show 0 ≤ 2 * x by positivity)]
  tauto

private theorem floor_twice :
    ⌊(2 : ℝ) * (P.val : ℝ)⌋₊ = 2 * P.val := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.floor_natCast (R := ℝ) (2 * P.val))

private theorem large_card :
    (largePrimes P).card = (primeBand (P.val : ℝ) false true).card := by
  classical
  rw [primeBand_eq _ (by positivity), Nat.floor_natCast, floor_twice]
  exact Finset.card_subtype Nat.Prime (Finset.Ioc P.val (2 * P.val))

private theorem small_card :
    (smallPrimes B P).card = (primeBand ((P.val : ℝ) / B) false true).card := by
  classical
  rw [primeBand_eq _ (by positivity), ← mul_div_assoc, Nat.floor_div_natCast, Nat.floor_div_natCast,
    Nat.floor_natCast, floor_twice]
  exact Finset.card_subtype Nat.Prime (Finset.Ioc (P.val / B) (2 * P.val / B))

private theorem prime_card_lower (hB : 1 ≤ B) (large : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop, ∀ P : ℕ+, P.val = p →
      c * ((P.val : ℝ) / Real.log (P.val : ℝ)) ≤ (primeFamily B P large).card := by
  obtain ⟨c, _, hc, _, hcount⟩ := PrimeCounts.dyadicPrimesHalfOpen
  have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  refine ⟨c / B, div_pos hc hBr, ?_⟩
  filter_upwards [eventually_ge_atTop (3 * B)] with p hp P hP
  have hp' : (3 : ℝ) * B ≤ P.val := by exact_mod_cast hP ▸ hp
  have hpB : (3 : ℝ) ≤ (P.val : ℝ) / B := (le_div_iff₀ hBr).2 hp'
  have hdiv : (P.val : ℝ) / B ≤ P.val :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hB)
  have h3 : (3 : ℝ) ≤ P.val := hpB.trans hdiv
  have hlog : 0 < Real.log ((P.val : ℝ) / B) := Real.log_pos (by linarith)
  have hlog' : 0 < Real.log (P.val : ℝ) := Real.log_pos (by linarith)
  cases large
  · change _ ≤ ((smallPrimes B P).card : ℝ)
    rw [small_card]
    calc
      _ = c * (((P.val : ℝ) / B) / Real.log (P.val : ℝ)) := by ring
      _ ≤ c * (((P.val : ℝ) / B) / Real.log ((P.val : ℝ) / B)) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hlog (Real.log_le_log (by positivity) hdiv)) hc.le
      _ ≤ _ := (hcount _ hpB).1
  · change _ ≤ ((largePrimes P).card : ℝ)
    rw [large_card]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le (by exact_mod_cast hB))
      (div_nonneg (by positivity) hlog'.le)).trans (hcount _ h3).1

private theorem scale_tendsto (P : ℕ → ℕ+) (hP : Tendsto (fun n => (P n).val) atTop atTop) :
    Tendsto (fun n => ((P n).val : ℝ) / Real.log (P n).val) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hP
  have hz := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have hh : Tendsto (fun n => Real.log (P n).val / ((P n).val : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨hz, tendsto_principal.mpr ?_⟩
    filter_upwards [tendsto_atTop.mp h (2 : ℝ)] with n hn
    change (2 : ℝ) ≤ (P n).val at hn
    exact div_pos (Real.log_pos (by linarith)) (by linarith)
  convert hh.inv_tendsto_nhdsGT_zero using 1
  funext n
  simp [Pi.inv_apply, inv_div]

private theorem tail_tendsto {s : ℕ → ℝ} {M K : ℕ → ℕ} {R δ c : ℝ}
    (hs : Tendsto s atTop atTop) (hR : 0 < R) (hδ : 0 < δ) (hc : 0 < c)
    (hK : ∀ n, 0 < K n)
    (hM : ∀ᶠ n in atTop, c * s n ≤ (M n : ℝ))
    (hlog : Tendsto (fun n => Real.log (K n : ℝ) / s n) atTop (𝓝 0)) :
    Tendsto (fun n => tailBound (M n) (K n) R δ) atTop (𝓝 0) := by
  let a := δ ^ 2 / (2 * R ^ 2)
  have ha : 0 < a := by positivity
  have hrate := (tendsto_order.mp hlog).2 (a * c / 2) (by positivity)
  have htop : Tendsto (fun n => -(a * c / 2) * s n) atTop atBot := by
    have hpos : Tendsto (fun n => (a * c / 2) * s n) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by positivity)).mpr hs
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpos
  have hzero : Tendsto (fun n => 2 * Real.exp (-(a * c / 2) * s n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp htop).const_mul (2 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall fun n => by unfold tailBound; positivity
  · filter_upwards [hM, hrate, tendsto_atTop.mp hs 1] with n hm hr hn
    have hs' : 0 < s n := by linarith
    have hlog' := (div_lt_iff₀ hs').mp hr
    have hmain : Real.log (K n : ℝ) + (-(M n : ℝ) * δ ^ 2 / (2 * R ^ 2)) ≤
        -(a * c / 2) * s n := by
      rw [mul_div_assoc, ← show a = δ ^ 2 / (2 * R ^ 2) from rfl]
      nlinarith [mul_le_mul_of_nonneg_left hm ha.le]
    simp only [tailBound]
    rw [mul_assoc, ← Real.exp_log (Nat.cast_pos.mpr (hK n)), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmain) (by norm_num)

/-- Fill out hypothetical decodes with a bounded array while preserving every
letter of the array selected by the actual message. -/
private def boundedArrays {C : PredictionContext A d₀ B P ν} (F : Arrays C J)
    (R : ℝ) : Arrays C J where
  value m x p i := if ‖F.value m x p i‖ ≤ R then F.value m x p i else 0
  measurable_value m p i := by
    let _ := C.background
    have hm := F.measurable_value m p i
    exact Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const

private theorem boundedArrays_bound {C : PredictionContext A d₀ B P ν} (F : Arrays C J)
    {R : ℝ} (hR : 0 ≤ R) (m x p i) :
    ‖(boundedArrays F R).value m x p i‖ ≤ R := by
  change ‖(if ‖F.value m x p i‖ ≤ R then F.value m x p i else 0)‖ ≤ R
  split
  · assumption
  · simpa

/-- Phase averages along the two prime scales of the simultaneous prediction. -/
theorem phaseAverage : phaseAverageStatement := by
  intro k v A d₀ B hB Aux _ P J ν C F M hP _ hSupport hRate hBound large
  obtain ⟨R₀, hR₀⟩ := hBound
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c, hc, hp⟩ := prime_card_lower (B := B) (by have := hB.1; omega) large
  have hM := hP.eventually hp
  have hcard : ∀ᶠ n in atTop,
      c * (((P n).val : ℝ) / Real.log (P n).val) ≤ ((primeFamily B (P n) large).card : ℝ) :=
    hM.mono fun n hn => hn (P n) rfl
  have hs := scale_tendsto P hP
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun n => hε.trans_le (integral_nonneg fun _ => norm_nonneg _)
  · intro ε hε
    let δ := ε / 4
    have hδ : 0 < δ := by positivity
    have ht := tail_tendsto hs (show 0 < 4 * R by positivity) hδ hc
      (fun n => (M n).property) hcard hRate
    have hsmall := (tendsto_order.mp ht).2 (ε / (16 * R)) (by positivity)
    filter_upwards [hcard, hsmall, tendsto_atTop.mp hs 1] with n hn ht' hs'
    have hpos : 0 < (primeFamily B (P n) large).card := by
      exact_mod_cast (mul_pos hc (show 0 < ((P n).val : ℝ) / Real.log (P n).val by linarith)).trans_le hn
    obtain ⟨C', back, hbg, hcount, hback, hsame⟩ :=
      AffinePrediction.relabelMessages (C n) (M n) (hSupport n)
    let D : Arrays C' (J n) :=
      { value := fun m x p i => (F n).value (back m x) x p i
        measurable_value := fun m p i => by
          rw [hbg]
          let _ : MeasurableSpace (Sample k (Aux n)) := (C n).background
          have hdecode : Measurable (fun q : Sample k (Aux n) × Fin (C n).messageCount.val =>
              (F n).value q.2 q.1 p i) :=
            measurable_from_prod_countable_left fun j => (F n).measurable_value j p i
          exact hdecode.comp (measurable_id.prodMk (hback m)) }
    have herr : error C' (boundedArrays D R) large = error (C n) (F n) large := by
      apply integral_congr_ae
      filter_upwards [hsame, hR₀ n] with x hx hb
      have he (p) :
          (boundedArrays D R).value (C'.message x) x p = (F n).value ((C n).message x) x p := by
        funext i
        change (if ‖(F n).value (back (C'.message x) x) x p i‖ ≤ R then
          (F n).value (back (C'.message x) x) x p i else 0) = _
        rw [hx, ite_eq_left ((hb p i).trans (le_max_right _ _))]
      simp only [he]
    rw [← herr]
    have hbound := error_bound C' (boundedArrays D R) (by have := hB.1; omega) large
      hpos hR hδ (boundedArrays_bound D hR.le)
    rw [hcount] at hbound
    refine hbound.trans_lt ?_
    let t := tailBound (primeFamily B (P n) large).card (M n).val (4 * R) δ
    have hh : t * (16 * R) < ε := (lt_div_iff₀ (show 0 < 16 * R by positivity)).mp ht'
    have hd : 2 * δ = ε / 2 := by dsimp [δ]; ring
    change 2 * (δ + 4 * R * t) < ε
    calc
      _ = ε / 2 + t * (16 * R) / 2 := by rw [← hd]; ring
      _ < ε := by linarith only [hh]

end

end OrdinaryV89.AffinePhaseAverage
