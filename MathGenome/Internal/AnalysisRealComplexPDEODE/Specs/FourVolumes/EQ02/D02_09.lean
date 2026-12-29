import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ParameterTube
import Mathlib.Topology.ContinuousMap.Compact
open Set MeasureTheory
noncomputable section
namespace FourVolumes.EQ02.D02_09
open ParameterTube

/-- The joint differential evaluated on (Z h, h) gives the two terms
of the variational equation, simultaneously for all directions. -/
def statement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set ((ℝ × E) × P)} {F : ℝ → E → P → E} {I : Set ℝ} {x : ℝ → E}
    {p : P} {a b s : ℝ}, Conditions U F →
    ACSolution (DomainSlice U p) (FieldSlice F p) I x → Icc a b ⊆ I → s ∈ Icc a b →
    ∃ (W : Set P) (X : P → ℝ → E) (Y : P → C(↥(Icc a b), E)),
      IsOpen W ∧ p ∈ W ∧ EqOn (X p) x (Icc a b) ∧ ContDiffOn ℝ 1 Y W ∧
      ∀ q ∈ W, (∃ K, Icc a b ⊆ K ∧ ACIVP (DomainSlice U q) (FieldSlice F q) K (X q) s (x s)) ∧
        (∀ t : Icc a b, Y q t = X q t) ∧
        ∃ (Z : ℝ → P →L[ℝ] E) (D : P →L[ℝ] C(↥(Icc a b), E)),
          HasFDerivAt Y D q ∧ (∀ h t, D h t = Z t h) ∧ Z s = 0 ∧
          AbsolutelyContinuousOnInterval Z a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z
            ((coeff F X q t).comp ((Z t).prod (ContinuousLinearMap.id ℝ P))) t
end FourVolumes.EQ02.D02_09
