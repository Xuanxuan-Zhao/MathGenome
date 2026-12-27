import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05

noncomputable section
namespace JointAnalysis.AN08.D03_04Spec
open _root_.Specs.JointAnalysis.AN07 _root_.Specs.JointAnalysis.AN08
universe k x y

def traceType :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    Specs.HasApproximationProperty 𝕜 X → (T : X →L[𝕜] X) → IsNuclearMap T → 𝕜

def traceValue : traceType.{k,x} :=
  fun _ _ h => ∑' j, h.choose j (h.choose_spec.choose j)

def formula : Prop :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (a : Specs.HasApproximationProperty 𝕜 X) (T : X →L[𝕜] X) (h : IsNuclearMap T),
    ‖traceValue a T h‖ ≤ nuclearNorm ⟨T,h⟩ ∧
    ∀ φ z, IsNuclearRepresentation T φ z →
      Summable (fun j => ‖φ j (z j)‖) ∧ HasSum (fun j => φ j (z j)) (traceValue a T h)

def cyclic : Prop :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (a : Specs.HasApproximationProperty 𝕜 X) (b : Specs.HasApproximationProperty 𝕜 Y)
    (T : X →L[𝕜] Y), IsNuclearMap T → ∀ S : Y →L[𝕜] X,
    ∃ h : IsNuclearMap (S.comp T), ∃ g : IsNuclearMap (T.comp S),
      traceValue a (S.comp T) h = traceValue b (T.comp S) g

def failure : Prop :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    ¬ Specs.HasApproximationProperty 𝕜 X →
    ∀ c ∈ ({0, 1} : Set 𝕜), ∃ φ z, IsNuclearRepresentation (0 : X →L[𝕜] X) φ z ∧
      HasSum (fun j => φ j (z j)) c

end JointAnalysis.AN08.D03_04Spec
