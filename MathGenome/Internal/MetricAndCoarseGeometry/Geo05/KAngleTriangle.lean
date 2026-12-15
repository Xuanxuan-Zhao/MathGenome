import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChordTriangle
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KRescaling
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KAngleTriangle

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Geo05.KAngleTriangle

universe u

variable {X : Type u} [MetricSpace X] {p : X}

theorem angle_mem {k θ : ℝ} {g h : GeodesicGerm p}
    (hθ : HasGermAngle k g h θ) : θ ∈ Icc 0 Real.pi := by
  let a := Quotient.out (s := GermSpec.germSetoid p) g
  let b := Quotient.out (s := GermSpec.germSetoid p) h
  change Tendsto (hingeComparisonAngle k a b) positiveArclengthPairs (𝓝 θ) at hθ
  let : NeBot positiveArclengthPairs := by
    unfold positiveArclengthPairs GermSpec.positiveArclengthPairs
    infer_instance
  apply isClosed_Icc.mem_of_tendsto hθ
  filter_upwards [eventually_admissible_hingeComparisonAngle k a b] with st hst
  exact KAngles.comparisonAngleMem hst.2.2

theorem hasGermAngle_self (k : ℝ) (g : GeodesicGerm p) : HasGermAngle k g g 0 := by
  let a := Quotient.out (s := GermSpec.germSetoid p) g
  change Tendsto (hingeComparisonAngle k a a) positiveArclengthPairs (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_admissible_hingeComparisonAngle k a a] with st hst
  obtain ⟨hs, ht, hd⟩ := hst
  have hs' : st.1 ∈ Icc 0 a.length := ⟨hs.1.le, hs.2⟩
  have ht' : st.2 ∈ Icc 0 a.length := ⟨ht.1.le, ht.2⟩
  have hdist : dist (a.point st.1) (a.point st.2) = |st.1 - st.2| := by
    change dist (if h : st.1 ∈ Icc 0 a.length then a.segment.val ⟨st.1, h⟩ else p)
      (if h : st.2 ∈ Icc 0 a.length then a.segment.val ⟨st.2, h⟩ else p) = _
    rw [dite_eq_left hs', dite_eq_left ht', a.segment.property.1.dist_eq]
    exact Real.dist_eq _ _
  obtain ⟨hsD, htD, _⟩ := KAngles.sidesLtD hd.1
  have hzero := (KAngles.oppositeLengthEndpoints hs.1 ht.1 hsD htD).1
  have heq := hzero.trans hdist.symm
  have hd0 : KModels.AngleDefined k st.1 st.2 (KModels.oppositeLength k st.1 st.2 0) := by
    rwa [heq]
  change 0 = KModels.comparisonAngle k st.1 st.2 (dist (a.point st.1) (a.point st.2))
  rw [← heq]
  exact (KAngles.comparisonAngleOppositeLength ⟨le_rfl, Real.pi_pos.le⟩ hd0).symm

private theorem HasHingeAngle.symm {k θ : ℝ} {a b : GermRepresentative p}
    (hθ : HasHingeAngle k a b θ) : HasHingeAngle k b a θ := by
  have hswap : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      positiveArclengthPairs positiveArclengthPairs :=
    tendsto_prod_swap
  apply (hθ.comp hswap).congr'
  refine Eventually.of_forall fun st => ?_
  change KModels.comparisonAngle k st.2 st.1 (dist (a.point st.2) (b.point st.1)) =
    KModels.comparisonAngle k st.1 st.2 (dist (b.point st.1) (a.point st.2))
  rw [dist_comm (a.point st.2)]
  simp only [KModels.comparisonAngle, Specs.Geo05.KModels.comparisonAngleValue,
    Specs.Geo05.KModels.angleCosineValue]
  split
  · rw [add_comm (st.2 ^ 2), mul_right_comm (2 : ℝ)]
  split <;> simp only [mul_comm]

theorem hasGermAngle_comm {k θ : ℝ} {g h : GeodesicGerm p} :
    HasGermAngle k g h θ ↔ HasGermAngle k h g θ :=
  ⟨HasHingeAngle.symm, HasHingeAngle.symm⟩

theorem angle_triangle {k A B T : ℝ} {g h j : GeodesicGerm p}
    (hA : HasGermAngle k g h A) (hB : HasGermAngle k h j B)
    (hT : HasGermAngle k g j T) : T ≤ A + B := by
  apply KChordTriangle.angle_triangle A B T (angle_mem hA) (angle_mem hB) (angle_mem hT)
  intro r hr
  exact KRescaling.chordTriangle _ _ _ hA hB hT zero_le_one hr zero_le_one

theorem angle_pseudoMetric (k : ℝ)
    (hex : ∀ g h : GeodesicGerm p, ∃ θ, HasGermAngle k g h θ) :
    ∃ m : PseudoMetricSpace (GeodesicGerm p),
      ∀ g h, @dist _ m.toDist g h = germAngle k g h ∧
        @dist _ m.toDist g h ∈ Icc 0 Real.pi := by
  have hangle (g h : GeodesicGerm p) : HasGermAngle k g h (germAngle k g h) := by
    obtain ⟨θ, hθ⟩ := hex g h
    rwa [germAngle_eq hθ]
  let m : PseudoMetricSpace (GeodesicGerm p) :=
    { dist := germAngle k
      dist_self := fun g => germAngle_eq (hasGermAngle_self k g)
      dist_comm := fun g h => (germAngle_eq (hasGermAngle_comm.mp (hangle g h))).symm
      dist_triangle := fun g h j => angle_triangle (hangle g h) (hangle h j) (hangle g j) }
  exact ⟨m, fun g h => ⟨rfl, angle_mem (hangle g h)⟩⟩

end Geo05.KAngleTriangle
