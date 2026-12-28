import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GraphFredholm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_02
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

noncomputable section
open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.GraphFredholm

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The two bounded coordinate projections on the graph give the shifted operator. -/
def shift (A : Operator ℂ H H) (z : ℂ) : graphL2 A →L[ℂ] H :=
  Spec.shiftValue A z

def essentialSpectrum (A : Operator ℂ H H) : Set ℂ :=
  Spec.essentialSpectrumValue A

@[simp] theorem shift_graphPoint (A : Operator ℂ H H) (z : ℂ) (x : A.domain) :
    shift A z (graphPoint A x) = A x - z • (x : H) := rfl

theorem graphComplete [CompleteSpace H] (A : Operator ℂ H H) (h : A.IsClosed) :
    CompleteSpace (graphL2 A) :=
  (graphTests A).2.2.2.2.2.1.mp h

theorem mem_essentialSpectrum [CompleteSpace H] (A : Operator ℂ H H)
    [CompleteSpace (graphL2 A)] (z : ℂ) :
    z ∈ essentialSpectrum A ↔ ¬ C02_02.IsFredholm (shift A z) := Iff.rfl

theorem closedGraphLaw : Spec.closedGraphLaw := by
  intro H _ _ _ A h
  let := graphComplete A h
  exact ⟨this, fun z => ⟨shift_graphPoint A z, mem_essentialSpectrum A z⟩⟩

theorem transportLaw : Spec.transportLaw := by
  intro X Y Z _ _ _ _ _ _ _ _ _ T e S
  have hr : S.range = T.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, congrArg T (e.apply_symm_apply x)⟩
  let k : S.ker ≃L[ℂ] T.ker := e.ofSubmodule' T.ker
  refine ⟨hr, ⟨k⟩, ?_⟩
  change C02_02.IsFredholm S ↔ C02_02.IsFredholm T
  unfold C02_02.IsFredholm
  rw [hr]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun _ => k.toLinearEquiv.finiteDimensional, fun _ => k.symm.toLinearEquiv.finiteDimensional⟩

theorem boundedLaw : Spec.boundedLaw := by
  intro H _ _ _ T A
  have hc : A.IsClosed := by
    have he : (A.graph : Set (H × H)) = Function.graph T := by
      ext p
      constructor
      · intro hp
        obtain ⟨x, rfl⟩ := A.mem_graph_iff'.mp hp
        rfl
      · rintro (hp : T p.1 = p.2)
        exact A.mem_graph_iff.mpr ⟨⟨p.1, Submodule.mem_top⟩, rfl, hp⟩
    change IsClosed (A.graph : Set (H × H))
    rw [he]
    exact T.continuous.isClosed_graph
  let := graphComplete A hc
  let f := (WithLp.fstL 2 ℂ H H).comp (graphL2 A).subtypeL
  let g : H →L[ℂ] graphL2 A :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℂ H).prod T)).codRestrict (graphL2 A)
        (fun x => A.mem_graph ⟨x, Submodule.mem_top⟩)
  have hf : Function.LeftInverse g f := by
    intro p
    obtain ⟨x, rfl⟩ := (graphTests A).1.2 p
    rfl
  let e := ContinuousLinearEquiv.equivOfInverse f g hf (fun _ => rfl)
  have he (z : ℂ) : shift A z = (T - z • ContinuousLinearMap.id ℂ H).comp
      e.toContinuousLinearMap := by
    ext p
    obtain ⟨x, rfl⟩ := (graphTests A).1.2 p
    rfl
  refine ⟨hc, ⟨e, fun _ => rfl, he⟩, ?_⟩
  ext z
  change z ∈ essentialSpectrum A ↔ ¬ C02_02.IsFredholm (T - z • ContinuousLinearMap.id ℂ H)
  rw [mem_essentialSpectrum, he]
  exact not_congr (transportLaw _ e).2.2

end FourVolumeAnalysis.AN09.GraphFredholm
