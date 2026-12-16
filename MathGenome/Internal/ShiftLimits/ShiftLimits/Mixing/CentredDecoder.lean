import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredDecoder
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePublic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Mixing.CentredDecoder

open OrdinaryV89.AffinePredictionSpec
open OrdinaryV89.AffineFieldsSpec (shiftAt shiftedProjectedReading)
open OrdinaryV89.AffineRecords (shiftBy)
open ShiftLimits.CentredDecoderSpec
open ShiftLimits.VaryingRecordsSpec (Model)

open private shiftAt_val from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private integrable_row row_nonneg from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePublic

theorem simultaneousVectorPrediction : simultaneousVectorPredictionStatement :=
  OrdinaryV89.AffinePublic.simultaneousVectorPrediction

theorem centredDecoder : centredDecoderStatement := by
  intro k hk A d₀ B P J Aux mAux ν μ hμ D
  exact ⟨rfl, (CentredSpec.centrePrediction μ hμ D).decode_measurable⟩

variable {k : ℕ} {hk : 2 ≤ k} {A : Model k hk}
  {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}

private theorem component_error (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (D : VectorPrediction A d₀ B P J ν) (x : Sample k Aux)
    (j : Fin k) (i : Fin (P * J).val) :
    ‖word (CentredSpec.centrePrediction μ hμ D) x j i -
        CentredSpec.projectedReading A μ j (shiftAt A i.val x.1)‖ =
      (if j.val = 0 then (1 / 2 : ℝ) else 1) *
        ‖word D x j i - shiftedProjectedReading A j i.val x.1‖ := by
  let y := shiftAt A i.val x.1
  let ζ : ℂ := x.1.val.2.2.1 j
  let w := word D x j i
  let Z := shiftedProjectedReading A j i.val x.1
  change ‖CentredSpec.centreValue μ j ζ w -
    CentredSpec.centreValue μ j (y.val.2.2.1 j : ℂ) Z‖ = _
  have hζ : (y.val.2.2.1 j : ℂ) = ζ := by
    dsimp only [y]
    rw [shiftAt_val]
    rfl
  rw [hζ]
  by_cases hj : j.val = 0
  · simp only [CentredSpec.centreValue, hj, ite_true]
    have hsub : (w - μ * ζ) / 2 - (Z - μ * ζ) / 2 = (w - Z) / 2 := by ring
    rw [hsub, norm_div]
    change ‖w - Z‖ / ‖(2 : ℂ)‖ = (1 / 2 : ℝ) * ‖w - Z‖
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  · simp [CentredSpec.centreValue, hj, w, Z]

theorem discrepancyLe : discrepancyLeStatement := by
  intro k hk A d₀ B P J Aux mAux ν μ hμ D x i
  unfold CentredSpec.discrepancy discrepancy
  apply Finset.sum_le_sum
  intro j _
  rw [component_error]
  split_ifs
  · exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  · rw [one_mul]

private theorem integrable_component (D : VectorPrediction A d₀ B P J ν)
    (j : Fin k) (i : Fin (P * J).val) :
    Integrable (fun x => ‖word D x j i - shiftedProjectedReading A j i.val x.1‖)
      (law A P ν) := by
  let ρ := law A P ν
  let T (x : Sample k Aux) := shiftAt A i.val x.1
  let Z := OrdinaryV89.AffineFieldsSpec.projectedReading A j
  let : IsProbabilityMeasure ν := D.context.auxiliary_probability
  let : IsProbabilityMeasure (A.prefixModel.M (cutoff P)) := A.prefixModel.probability _
  let : IsProbabilityMeasure ρ := by unfold ρ law; infer_instance
  have hac : A.prefixModel.M (cutoff P) ≪ OrdinaryV89.AffineFieldsSpec.reference A := by
    rw [(OrdinaryV89.AffineReference.prefix_density A (cutoff P)).2.2.1]
    exact withDensity_absolutelyContinuous _ _
  have hfst := OrdinaryV89.AffinePrediction.law_fst D.context
  have hT : QuasiMeasurePreserving T ρ (OrdinaryV89.AffineFieldsSpec.reference A) :=
    (OrdinaryV89.AffineReference.shift_nonsingular A (i.val : ℤ)).quasiMeasurePreserving.comp
      ⟨hfst.measurable, hfst.map_eq.symm ▸ hac⟩
  have hZ := OrdinaryV89.AffineReference.projectedReading_properties A j
  have hZmeas : NullMeasurable Z (OrdinaryV89.AffineFieldsSpec.reference A) :=
    hZ.1.mono (OrdinaryV89.AffineFields.testField_le_completedSpace A) le_rfl
  have hZi : Integrable (Z ∘ T) ρ :=
    Integrable.of_bound (hZmeas.comp_quasiMeasurePreserving hT).aemeasurable.aestronglyMeasurable
      1 (hT.ae hZ.2.1)
  have hw : Integrable (fun x => word D x j i) ρ :=
    Integrable.of_bound
      (NullMeasurable.aemeasurable
        (OrdinaryV89.AffinePrediction.word_measurable D j i)).aestronglyMeasurable
      1 (ae_of_all _ fun x => D.decode_bounded (D.context.message x) x j i)
  exact (hw.sub hZi).norm

private theorem row_error_bounds (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (D : VectorPrediction A d₀ B P J ν) (V : Finset Nat.Primes) :
    0 ≤ CentredSpec.rowError μ hμ D V ∧
      CentredSpec.rowError μ hμ D V ≤
        ∫ x, primeMean ℝ V (fun p =>
          rowMean ℝ P J p (A.prefixModel.z x.1) (discrepancy D x)) ∂law A P ν := by
  let z (x : Sample k Aux) := A.prefixModel.z x.1
  have hz : Measurable z := A.prefixModel.measurable_z.comp measurable_fst
  have hmean (F : Sample k Aux → Fin (P * J).val → ℝ)
      (hF : ∀ i, Integrable (fun x => F x i) (law A P ν)) :
      Integrable (fun x => primeMean ℝ V (fun p => rowMean ℝ P J p (z x) (F x)))
        (law A P ν) :=
    (integrable_finsetSum V (fun p _ => integrable_row hz P J p hF)).const_mul _
  have hC (i : Fin (P * J).val) :
      Integrable (fun x => CentredSpec.discrepancy μ hμ D x i) (law A P ν) := by
    simp only [CentredSpec.discrepancy, component_error]
    exact integrable_finsetSum _ fun j _ => (integrable_component D j i).const_mul _
  have hD (i : Fin (P * J).val) : Integrable (fun x => discrepancy D x i) (law A P ν) :=
    integrable_finsetSum _ fun j _ => integrable_component D j i
  unfold CentredSpec.rowError
  constructor
  · exact integral_nonneg fun x => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p _ =>
        row_nonneg p (z x) (fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · apply integral_mono (hmean _ hC) (hmean _ hD)
    intro x
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => discrepancyLe μ hμ D x i) (by positivity))
      (by positivity)

theorem combinedErrorBounds : combinedErrorBoundsStatement := by
  intro k hk A d₀ B P J Aux mAux ν μ hμ D
  have hQ := row_error_bounds μ hμ D (largePrimes P)
  have hR := row_error_bounds μ hμ D (smallPrimes B P)
  exact ⟨add_nonneg hQ.1 hR.1, add_le_add hQ.2 hR.2⟩

theorem simultaneousCentredPrediction : simultaneousCentredPredictionStatement := by
  intro k hk A μ hμ B hB
  obtain ⟨P, J, D, hP, hJ, hrate, herr⟩ := simultaneousVectorPrediction A 1 B hB
  refine ⟨P, J, D, ⟨hB, hP, hJ, herr, ⟨fun n => (D n).vector.context.messageCount, ?_, hrate⟩⟩, ?_⟩
  · intro n
    exact ae_of_all _ fun x => by simpa using
      (conditionalMessageSupport (D n).vector.context x).card_le_univ
  · exact squeeze_zero (fun n => (combinedErrorBounds μ hμ (D n).vector).1)
      (fun n => (combinedErrorBounds μ hμ (D n).vector).2) herr

end ShiftLimits.Mixing.CentredDecoder
