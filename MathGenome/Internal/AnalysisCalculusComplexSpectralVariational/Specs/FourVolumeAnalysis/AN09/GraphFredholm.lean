import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_02

noncomputable section
open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.GraphFredholm.Spec
open GraphSpec

def shiftType :=
  ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Operator ℂ H H), ℂ → graphL2 A →L[ℂ] H

def shiftValue : shiftType :=
  fun {H} _ _ A z =>
    (WithLp.sndL 2 ℂ H H - z • WithLp.fstL 2 ℂ H H).comp (graphL2 A).subtypeL

def essentialSpectrumType :=
  ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H],
    Operator ℂ H H → Set ℂ

/-- The formula extends to arbitrary graphs. For closed operators on Banach
spaces the graph is complete and the Banach Fredholm definition applies. -/
def essentialSpectrumValue : essentialSpectrumType :=
  fun {_} _ _ A => {z | ¬ ExpandedFA.Fredholm.DefinitionsSpec.IsFredholmValue (shiftValue A z)}

def closedGraphLaw : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), A.IsClosed →
    ∃ _hc : CompleteSpace (graphL2 A), ∀ z : ℂ,
      (∀ x : A.domain, shiftValue A z (graphPoint A x) = A x - z • (x : H)) ∧
      (z ∈ essentialSpectrumValue A ↔ ¬ C02_02.Spec.IsFredholmValue (shiftValue A z))

def transportLaw : Prop :=
  ∀ {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (T : Y →L[ℂ] Z) (e : X ≃L[ℂ] Y),
    let S := T.comp e.toContinuousLinearMap
    S.range = T.range ∧ Nonempty (S.ker ≃L[ℂ] T.ker) ∧
      (C02_02.Spec.IsFredholmValue S ↔ C02_02.Spec.IsFredholmValue T)

def boundedLaw : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
    let A := T.toLinearMap.toPMap ⊤
    A.IsClosed ∧ (∃ e : graphL2 A ≃L[ℂ] H, (∀ p, e p = p.val.fst) ∧
      ∀ z : ℂ, shiftValue A z = (T - z • ContinuousLinearMap.id ℂ H).comp e.toContinuousLinearMap) ∧
    essentialSpectrumValue A =
      {z : ℂ | ¬ C02_02.Spec.IsFredholmValue (T - z • ContinuousLinearMap.id ℂ H)}

end FourVolumeAnalysis.AN09.GraphFredholm.Spec
