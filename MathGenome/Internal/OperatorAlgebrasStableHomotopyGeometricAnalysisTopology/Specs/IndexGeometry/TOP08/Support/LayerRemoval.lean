import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleHomology

noncomputable section
namespace IndexGeometry.TOP08.LayerRemoval
open JointTopology SideMorse TestSphere Set
open JointTopology.Surgery.SDeckAction.Spec P202Specs.RelativeSingularChains

variable {d : ℕ}

def Vanishes (R : Region.{0} d) (q : ℕ) : Prop :=
  ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → R.W.X),
    regularCover p → ∀ i : ℕ, i ≤ q →
      Subsingleton (relativeHomology ℤ ℤ (liftedPair p univ (range R.lo)) i)

def EquivalentEnd (R : Region.{0} d) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv R.A.X R.W.X, ∀ x, e.toFun x = R.lo x

def boundaryType : Prop :=
  ∀ {B E : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [TopologicalSpace E] [ConnectedSpace E] (P : HandleHomology.Presentation B)
    (p : E → B), regularCover p → ∀ q : ℕ, 2 ≤ q →
    (∀ i, i < q → P.count i = 0) → Subsingleton (HandleHomology.Total P p q) →
    ∃ e : HandleHomology.Evidence P p, HandleHomology.Calculation P p e ∧
      Function.Surjective (HandleHomology.boundary P p e q)

/-- Move the upper footprints by a common ambient isotopy on the cut.
The first layer, side germ and remaining index schedule are retained. -/
def Positioned {q r : ℕ} {R : Region.{0} d} {J : Height R}
    (W V : Window J q r) : Prop :=
  V.b = W.b ∧ V.c = W.c ∧ V.n = W.n ∧ V.m = W.m ∧ V.tail = W.tail ∧
  V.lower = W.lower ∧ V.faces = W.faces ∧ V.feet = W.feet ∧
  ∃ I : Isotopy J W.b, ∃ e : W.nextFeet ≃ V.nextFeet, ∀ f p,
    ∃ x : JointTopology.MorseData.level J.h W.b, x.val = f.val p ∧ (I.move (x,1)).val = (e f).val p

def Prepared {q r : ℕ} {R : Region.{0} d} {J K : Height R}
    (W : Window J q r) (U : Window K q r) : Prop :=
  ∃ V : Window J q r, Positioned W V ∧ Thinned V U

def higherType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} (W : Window J q (r+1)),
    6 ≤ d+1 → 2 ≤ q → q ≤ d+1-4 → ConnectedEnds R → IncomingIso R →
    Vanishes R q → ∀ F ∈ W.faces, ∃ K : Height R, ∃ U : Window K q (r+1),
      Prepared W U ∧ Nonempty (Test U F)

def BelowFree (xs : List SideMorse.Group) (q : ℕ) :=
  ∀ i, i < q → count xs i = 0

def localType : Prop :=
  ∀ {d q : ℕ} {R : Region.{0} d} {J : Height R} {xs},
    6 ≤ d+1 → 1 ≤ q → q ≤ d+1-4 → ConnectedEnds R → IncomingIso R →
    (2 ≤ q → Vanishes R q) → Ordered J xs → BelowFree xs q →
    ∃ K : Height R, ∃ ys, Ordered K ys ∧ BelowFree ys (q+1) ∧
      ∀ i, q < i → count ys i = count xs i + (if i = q+2 then count xs q else 0)

def reduceType : Prop :=
  ∀ {d q : ℕ} {R : Region.{0} d} {J : Height R} {xs},
    6 ≤ d+1 → q ≤ d+1-4 → ConnectedEnds R → (1 ≤ q → IncomingIso R) →
    (2 ≤ q → Vanishes R q) → Ordered J xs →
    ∃ K : Height R, ∃ ys, Ordered K ys ∧ BelowFree ys (q+1) ∧
      ∀ i, q+2 < i → count ys i = count xs i

def twoType : Prop :=
  ∀ {d : ℕ} (R : Region.{0} d), 6 ≤ d+1 → ConnectedSpace R.A.X →
    EquivalentEnd R → EquivalentEnd R.reverse →
    ∃ J : Height R, ∃ xs, Ordered J xs ∧ ∀ x ∈ xs, x.1 = 2 ∨ x.1 = 3

end IndexGeometry.TOP08.LayerRemoval
