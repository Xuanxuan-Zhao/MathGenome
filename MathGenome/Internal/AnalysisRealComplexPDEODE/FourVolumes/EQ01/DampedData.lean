import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PositiveSpectrum
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TimeDerivative

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus
open scoped NNReal
namespace FourVolumes.EQ01.DampedData

abbrev Realizes := @Expected.RealizesValue
abbrev threeHalves := @Expected.threeHalvesValue
abbrev V := @Expected.VValue
abbrev inclusion := @Expected.inclusionValue
abbrev gradient := @Expected.gradientValue
abbrev pivot := @Expected.pivotValue
abbrev form := @Expected.formValue
abbrev acceleration := @Expected.accelerationValue
abbrev EnergySolution := @Expected.EnergySolutionValue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_realization (A : Operator ℝ H H) (h : PositiveOperators.NonnegativeSelfAdjoint A) :
    ∃ C, Realizes A C := by
  obtain ⟨C, hC⟩ := PositiveSpectrum.realSpectrum A h
  exact ⟨C, h, hC⟩

variable (C : Calculus (H := H))

theorem graph_complete : CompleteSpace (V C) := by
  have hc : IsClosed ((squareRoot C).graph : Set (H × H)) :=
    C.closed root measurable_subtype_coe.sqrt
  exact (hc.preimage (WithLp.prod_continuous_ofLp 1 H H)).completeSpace_coe

def ofDomain (x : (squareRoot C).domain) : V C :=
  ⟨WithLp.toLp 1 ((x : H), squareRoot C x), (squareRoot C).mem_graph x⟩

theorem graph_coordinates (u : V C) :
    ∃ x : (squareRoot C).domain, (x : H) = inclusion C u ∧ squareRoot C x = gradient C u :=
  (squareRoot C).mem_graph_iff.mp (show (inclusion C u, gradient C u) ∈
    (squareRoot C).graph from u.property)

theorem graph_norm (u : V C) : ‖u‖ = ‖inclusion C u‖ + ‖gradient C u‖ :=
  WithLp.prod_norm_eq_of_L1 u.val

theorem pivot_apply (x : H) (u : V C) : pivot C x u = inner ℝ x (inclusion C u) := rfl

theorem form_apply (u w : V C) :
    form C u w = inner ℝ (gradient C u) (gradient C w) := rfl

theorem pivot_injective : Function.Injective (pivot C) := by
  intro x y he
  have hd := C.dense root (show Measurable root from measurable_subtype_coe.sqrt)
  have eq : Set.EqOn (innerSL ℝ x) (innerSL ℝ y) ((squareRoot C).domain : Set H) := by
    intro z hz
    exact DFunLike.congr_fun he (ofDomain C ⟨z, hz⟩)
  apply ext_inner_right ℝ
  intro z
  exact eq.closure (innerSL ℝ x).continuous (innerSL ℝ y).continuous (hd z)

theorem continuous_acceleration {ε : ℝ} {x : V C} {y : H} {u : ℝ → V C} {v : ℝ → H}
    (h : EnergySolution C ε x y u v) :
    ContinuousOn (fun t => acceleration C ε (u t) (v t)) (Set.Ici 0) :=
  (((pivot C).continuous.comp_continuousOn h.2.2.1).add
    ((form C).continuous.comp_continuousOn h.2.1)).const_smul (-ε⁻¹)

end FourVolumes.EQ01.DampedData
