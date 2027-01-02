import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CircleGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.InvertiblePicture
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Toeplitz.MatrixLoopHomotopy

noncomputable section
namespace IndexGeometry.AN10.WindingCoordinate.Spec
open StableData.Spec InvertiblePicture.Spec CircleGroups.Spec D01.Groups.Spec
open ExpandedFA.Toeplitz.MatrixLoops
set_option maxHeartbeats 1200000

abbrev Loop := C(Circle, ℂˣ)
abbrev eval {n : ℕ} (x : Mat B n) (w : Circle) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => x i j w
def Det {n : ℕ} (x : Mat B n) (f : Loop) : Prop :=
  ∀ w, (f w : ℂ) = (eval x w).det

def argument : Prop :=
  ∀ f : Loop, (∃ a : C(unitInterval, ℝ), ∀ t, Circle.exp (a t) = phase (f (circleParam t))) ∧
    ∀ a : C(unitInterval, ℝ), (∀ t, Circle.exp (a t) = phase (f (circleParam t))) →
      (winding f : ℝ) = (a 1 - a 0) / (2 * Real.pi)

def symbols : Prop :=
  ∀ (n : ℕ) (F : C(Circle, Matrix.GeneralLinearGroup (Fin n) ℂ)),
    ∃ x : Mat B n, IsUnit x ∧ ∀ w, eval x w = (F w).val

def stable : Prop :=
  ∀ {m n} {x : Mat B m} {y : Mat B n} {f g : Loop}, Det x f → Det y g →
    Stable (fun z => IsUnit z) x y → winding f = winding g

def additive : Prop :=
  ∀ {m n} {x : Mat B m} {y : Mat B n} {f g h : Loop},
    Det x f → Det y g → Det (blockSum x y) h → winding h = winding f + winding g

def coordinate : Prop :=
  ∃ g : StableOperations.Spec.unitaryGroup.{0},
  letI := k1GroupWith g B
  ∃ (G : Picture B B (Classical.choice (g B)) (fun x => IsUnit x)) (e : ℤ ≃+ K1 B),
    (∀ {n} {x : AugMat B n} (u : RelativeUnitary B x),
      let y := amplify (fun a : Star.Spec.ForcedUnitization B => a.snd + a.fst • (1 : B)) x
      ∃ b : IsUnit y, G.cls y b = Quot.mk (StableUnitaryPath B) ⟨n,x,u⟩) ∧
    (∃ (z : Mat B 1) (b : IsUnit z), (∀ w : Circle, z 0 0 w = (w : ℂ)) ∧
      G.cls z b = e 1 ∧ Det z unitEmbedding ∧ winding unitEmbedding = 1) ∧
    ∀ {n} (x : Mat B n) (b : IsUnit x),
      (∃ f, Det x f) ∧ ∀ f, Det x f → G.cls x b = e (winding f)

end IndexGeometry.AN10.WindingCoordinate.Spec
