import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Orbit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineOrbit
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Function

namespace ShiftLimits.Coding.Orbit

open OrdinaryV89 OrdinaryV89.AffineRecords OrdinaryV89.AffineModelSpec
  OrdinaryV89.AffineFieldsSpec OrdinaryV89.AffineStrataSpec OrdinaryV89.CodingRawSpec

theorem referenceLaw : OrbitSpec.referenceLawStatement := by
  intro k v A
  exact ⟨CodingRaw.rawMarginal A.prefixModel.toPrefixData, rfl,
    AffineReference.reference_probability A, AffineReference.reference_equivalence A⟩

theorem prefixDensity : OrbitSpec.prefixDensityStatement :=
  AffineReference.prefix_density

theorem rawDilation : OrbitSpec.rawDilationStatement := by
  intro k v A a
  exact (CodingRaw.dilationLaw A.prefixModel.toPrefixData a).2 (A.prefixModel.dilation_law a)

theorem projectCentral : OrbitSpec.projectCentralStatement := by
  intro k v A j
  let μ := completedReference A
  let X : PositiveRecord k → ℂ := fun y => centralReading j y.val
  have : IsProbabilityMeasure (reference A) := AffineReference.reference_probability A
  have : IsProbabilityMeasure μ := ⟨measure_univ (μ := reference A)⟩
  have hle : dilationInvariant A ≤ completedSpace A := fun _ hs => hs.1
  obtain ⟨hm, hb⟩ := AffineReference.centralReading_invariant A j
  have hbound : ∀ᵐ y ∂μ, ‖X y‖ ≤ 1 := hb.mono fun _ h => h.le
  have hi : Integrable X μ :=
    Integrable.of_bound (hm.mono hle le_rfl).aestronglyMeasurable 1 hbound
  exact (condExp_of_stronglyMeasurable hle hm.stronglyMeasurable hi).eventuallyEq

theorem partition : OrbitSpec.partitionStatement := by
  intro k v A J
  have oneSmooth : (1 : ℕ+) ∈ smoothScales J := by
    intro p hp
    exact (p.property.ne_one (Nat.dvd_one.mp hp)).elim
  have unit_eq : unitLocus A J = stratum A J 1 := by
    have h := (AffineStrata.stratumChange A J ⟨1, oneSmooth⟩).2.1
    simpa only [A.prefixModel.dilate_one, preimage_id] using h.symm
  obtain ⟨hmeas, hdisj, hcover⟩ := AffineStrata.partition A J
  obtain ⟨hraw, href⟩ := AffineStrata.finiteAE A J
  refine ⟨unit_eq, fun a => hmeas a.val, fun _ _ h => hdisj (Subtype.val_injective.ne h),
    hcover, hraw, href, ?_⟩
  intro a
  have hpre := (AffineStrata.stratumChange A J a).2.1
  have hbase := (AffineStrata.orbitBaseProperties A J).2.2
  filter_upwards [hbase] with y hy
  change (y ∈ A.prefixModel.D a.val '' unitLocus A J) = (y ∈ stratum A J a.val)
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hpre] at hx
    exact hx
  · intro hs
    have hd : smoothPart A J y = a.val := hs.2
    exact ⟨orbitBase A J y, hy.1, hd ▸ hy.2.1⟩

theorem orbitBase : OrbitSpec.orbitBaseStatement :=
  AffineStrata.orbitBaseProperties

theorem integral : OrbitSpec.integralStatement :=
  AffineStrata.integral

theorem weightSum : OrbitSpec.weightSumStatement :=
  AffineStrata.weightSum

set_option maxHeartbeats 600000 in
open private base_nonsingular from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineOrbit in
theorem numeratorSummable : OrbitSpec.numeratorSummableStatement := by
  intro k v A J 𝕜 _ F ⟨C, hC⟩
  have hbase : (raw A.prefixModel.toPrefixData).restrict (unitLocus A J) ≪ reference A :=
    Measure.absolutelyContinuous_restrict.trans (AffineReference.reference_equivalence A).1.2
  have hbound (a : smoothScales J) :
      ∀ᵐ x ∂(raw A.prefixModel.toPrefixData).restrict (unitLocus A J),
        ‖F (A.prefixModel.D a.val x)‖ ≤ C :=
    hbase.ae_le ((AffineReference.dilation_nonsingular A a.val).ae hC)
  have hall : ∀ᵐ y ∂reference A, ∀ a : smoothScales J,
      ‖F (A.prefixModel.D a.val (AffineStrataSpec.orbitBase A J y))‖ ≤ C :=
    (base_nonsingular A J).ae (ae_all_iff.mpr hbound)
  filter_upwards [hall] with y hy
  let x := AffineStrataSpec.orbitBase A J y
  have hw : Summable fun a : smoothScales J => (weight A a.val x).toReal :=
    ENNReal.summable_toReal (AffineStrata.weightSum A J x).2.ne
  refine (hw.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hy a) ENNReal.toReal_nonneg

theorem orbitFormula : OrbitSpec.orbitFormulaStatement :=
  AffineOrbit.orbitFormula

theorem orbitConvergence : OrbitSpec.orbitConvergenceStatement :=
  AffineOrbit.orbitConvergence

end ShiftLimits.Coding.Orbit
