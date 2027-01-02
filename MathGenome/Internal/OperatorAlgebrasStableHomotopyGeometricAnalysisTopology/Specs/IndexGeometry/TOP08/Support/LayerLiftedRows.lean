import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerRemoval

noncomputable section
namespace IndexGeometry.TOP08.LayerRows
open JointTopology SideMorse TestSphere Set CategoryTheory DiskCopies
open JointTopology.Surgery.SDeckAction.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation

variable {d q r : ℕ} {R : Region.{0} d} {J : Height R}
variable {E : Type} [TopologicalSpace E]

def Cut (W : Window J q (r+1)) : Set R.W.X := MorseData.level J.h W.b

def Outside (W : Window J q (r+1)) : Set R.W.X :=
  Cut W \ ⋃ G ∈ W.faces, range (axis G)

abbrev LevelPair (p : E → R.W.X) (W : Window J q (r+1)) :=
  liftedPair p (Cut W) (Outside W)

abbrev Classes (p : E → R.W.X) (W : Window J q (r+1)) := H (LevelPair p W) q

def SpherePair (q : ℕ) : Pair.{0} := ⟨TopCat.of (HandleData.Sphere (q+1)), ∅⟩

/-- The pair morphism includes the boundary condition on the entire disk rim. -/
def Meridian (p : E → R.W.X) (W : Window J q (r+1)) (F : Sheet R (r+2) q)
    (x : Classes p W) : Prop :=
  ∃ (u : HandleData.Sphere (r+2)) (f : diskPair q ⟶ LevelPair p W)
    (z : H (diskPair q) q), IsGenerator ℤ z ∧
    (∀ v, p (f.map v).val = F (u, OneLayer.coord q v)) ∧ pushH q f z = x

def AxisClass (p : E → R.W.X) (W : Window J q (r+1)) (T : Sheet R (q+1) (r+1))
    (x : Classes p W) : Prop :=
  ∃ (f : SpherePair q ⟶ LevelPair p W) (z : H (SpherePair q) q),
    IsGenerator ℤ z ∧ (∀ v, p (f.map v).val = axis T v) ∧ pushH q f z = x

/-- Each summand chooses its lift and either sign of the sphere generator. -/
def Row (p : E → R.W.X) (W : Window J q (r+1)) (F : Sheet R (r+2) q) : Prop :=
  ∃ l : List (Classes p W), (∀ x ∈ l, ∃ T ∈ W.nextFeet, AxisClass p W T x) ∧
    Meridian p W F l.sum

def cutType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J K : Height R}
    (W : Window J q (r+1)) (V : Window K q (r+1)),
    MorseData.level J.h W.b = MorseData.level K.h V.b → Cut W = Cut V

def outsideType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J K : Height R}
    (W : Window J q (r+1)) (V : Window K q (r+1)),
    Cut W = Cut V → W.faces = V.faces → Outside W = Outside V

def rowType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} (W : Window J q (r+1)),
    6 ≤ d+1 → 2 ≤ q → q+4 ≤ d+1 → q+(r+2) = d+1 →
    ConnectedEnds R → IncomingIso R → LayerRemoval.Vanishes R q →
    ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → R.W.X),
      regularCover p → ∀ F ∈ W.faces, Row p W F

end IndexGeometry.TOP08.LayerRows
