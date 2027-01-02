import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocPresentation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRouteSelection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomPathTriangles

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection.TrianglesOfPaths
open BottSpaceSpec ThomFunctorSpec Filtration ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : BU} {F : BottSystem B} {M : Realization B} {w : M.Invariance} {P : Base B}
local notation "X₀" => towerModel F M w P P P

def Loops (s : StageData F M w P P P) (i : ℕ) :=
  letI := (construction F M w).day.mc
  {l : (X₀).diagram.obj ⟨i⟩ ⟶ s.J.P //
    l ≫ s.J.p₀ = (X₀).cone.ι.app ⟨i⟩ ≫ s.g ∧
    l ≫ s.J.p₁ = (X₀).cone.ι.app ⟨i⟩ ≫ s.g}

def restrictLoop {s : StageData F M w P P P} {i j : ℕ} (h : i ≤ j)
    (l : Loops s j) : Loops s i := by
  letI := (construction F M w).day.mc
  let u : (⟨i⟩ : Index) ⟶ ⟨j⟩ := homOfLE h
  refine ⟨(X₀).diagram.map u ≫ l.val, ?_, ?_⟩
  · rw [Category.assoc,l.property.1,← Category.assoc,(X₀).cone.w]
  · rw [Category.assoc,l.property.2,← Category.assoc,(X₀).cone.w]

structure LoopOperator (s : StageData F M w P P P) where
  act : ∀ i, Loops s i → Loops s i
  congr : letI := (construction F M w).day.mc
          ∀ i (x y : Loops s i), Vertical s.J.p x.val y.val →
            Vertical s.J.p (act i x).val (act i y).val
  natural : letI := (construction F M w).day.mc
            ∀ {i j : ℕ} (h : i ≤ j) (l : Loops s j),
              Vertical s.J.p (act i (restrictLoop h l)).val (restrictLoop h (act j l)).val

def Repeats {s : StageData F M w P P P} (l : ∀ i, Loops s i) : Prop :=
  letI := (construction F M w).day.mc
  ∀ (i : ℕ) (n : ℕ → ℕ), StrictMono n → ∀ hi : ∀ m, i ≤ n m,
    ∃ a b : ℕ, a < b ∧ ∃ e : LoopOperator s,
      Vertical s.J.p (restrictLoop (hi a) (l (n a))).val
        (e.act i (restrictLoop (hi b) (l (n b)))).val

def transition_loopsSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) (P : Base B),
    letI := (construction F M w).day.mc
    let X := towerModel F M w P P P
    ∃ (s : StageData F M w P P P) (T : Triangle s.J)
      (x : ∀ i : ℕ, X.diagram.obj ⟨i⟩ ⟶ s.J.P) (l : ∀ i, Loops s i),
      (∀ i, x i ≫ s.J.p₀ = X.cone.ι.app ⟨i⟩ ≫ s.f ∧
        x i ≫ s.J.p₁ = X.cone.ι.app ⟨i⟩ ≫ s.g) ∧
      (∀ i, T.Fills (X.diagram.map (homOfLE (show (⟨i⟩ : Index) ≤ ⟨i+1⟩ from Nat.le_succ i)) ≫
        x (i+1)) (l i).val (x i)) ∧ Repeats l

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection.TrianglesOfPaths
