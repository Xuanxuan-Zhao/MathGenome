import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SideReduction

noncomputable section
open P102.U4 P102.Trace.Ordinary MeasureTheory Set
namespace FourVolumes.EQ01.D01_07.Spec
open Spatial.Spec hiding Space MultiIndex multiPartial
open Symbols.Spec SideReduction.Spec

/-- Holmgren uniqueness in local representatives. U is a working patch
inside the neighborhood of the equation and trace data. The smooth
surface is φ = 0, with L a Lipschitz piece agreeing with its positive
side on U. Only the trace on the patch O is prescribed. -/
def statement : Prop :=
  ∀ {n N m : ℕ}, 0 < m → ∀ {U L O : Domain (n+1)} (p : Space (n+1)), p ∈ U →
    ∀ (φ : Level U) (Y : SideReduction.Spec.Field U), transverse φ Y →
    P201.IsBoundedLipschitzOpen L → CompactlyContained U O →
    (∀ x ∈ U, x ∈ L ↔ 0 < φ.val x) →
    ∀ (T : W ℂ L 1 2 →L[ℂ] BoundaryLp ℂ L 2), IsTrace T →
    ∀ (A : System (n+1) N m), analyticSystem A U →
    NoncharacteristicLevel A φ.val p →
    ∀ u : SectionW U N m, solves A u →
    (∀ i, ∀ j < m, TraceOn L O T ((along Y)^[j] (base (u i)))) →
    ∃ V : Set (Space (n+1)), IsOpen V ∧ p ∈ V ∧ V ⊆ (U : Set (Space (n+1))) ∧
      ∀ᵐ x ∂volume.restrict V, ∀ i, sobolevUnderlying (u i) x = 0

end FourVolumes.EQ01.D01_07.Spec
