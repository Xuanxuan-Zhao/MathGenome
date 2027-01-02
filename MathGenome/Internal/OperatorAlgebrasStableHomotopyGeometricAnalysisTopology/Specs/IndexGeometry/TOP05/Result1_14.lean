import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IteratedPower

noncomputable section
namespace IndexGeometry.TOP05.AdemSpec
open UniversalSquaresSpec SteenrodSpec PowerLiftSpec
open JointGeometry.Cartan.Specs (regrade)
set_option backward.isDefEq.respectTransparency false

/-- Composition indexed by total degree and degree of the right factor. -/
def component (S : Squares) (X : TopCat.{0}) (n d : ℕ) (x : Abs X n)
    (r : ℕ) (h : r ≤ d) : Abs X (n+d) :=
  regrade (fun i => JointGeometry.Homology.Specs.HC k X i)
    (show n+((d-r)+r) = n+d by omega) (S.compose X n (d-r) r x)

def relations : Prop :=
  ∀ (S : Squares) (X : TopCat.{0}) (n : ℕ) (x : Abs X n)
    (a b : ℕ), 0 < a → a < 2*b →
    S.compose X n a b x =
      ∑ r : Fin (a/2+1), ((b-r.val-1).choose (a-2*r.val) : k) •
        component S X n (a+b) x r.val (by omega)

def low : Prop :=
  ∀ (S : Squares) (X : TopCat.{0}) (n : ℕ) (x : Abs X n),
    S.compose X n 1 1 x = 0 ∧
    S.compose X n 1 2 x = S.Sq X n 3 x ∧
    S.compose X n 2 2 x = S.compose X n 3 1 x

open JointGeometry.Homology.Specs (reducedHC)

def reducedCompose (S : Squares) (Y : TopCat.{0}) (n a b : ℕ) (x : reducedHC k Y n) :
    reducedHC k Y (n+(a+b)) :=
  regrade (fun i => reducedHC k Y i) (show (n+b)+a = n+(a+b) by omega)
    (S.reduced Y (n+b) a (S.reduced Y n b x))

def reducedComponent (S : Squares) (Y : TopCat.{0}) (n d : ℕ) (x : reducedHC k Y n)
    (r : ℕ) (h : r ≤ d) : reducedHC k Y (n+d) :=
  regrade (fun i => reducedHC k Y i) (show n+((d-r)+r) = n+d by omega)
    (reducedCompose S Y n (d-r) r x)

def reducedRelations : Prop :=
  ∀ (S : Squares) (Y : TopCat.{0}) (n : ℕ) (x : reducedHC k Y n)
    (a b : ℕ), 0 < a → a < 2*b →
    reducedCompose S Y n a b x =
      ∑ r : Fin (a/2+1), ((b-r.val-1).choose (a-2*r.val) : k) •
        reducedComponent S Y n (a+b) x r.val (by omega)

def reducedLow : Prop :=
  ∀ (S : Squares) (Y : TopCat.{0}) (n : ℕ) (x : reducedHC k Y n),
    reducedCompose S Y n 1 1 x = 0 ∧
    reducedCompose S Y n 1 2 x = S.reduced Y n 3 x ∧
    reducedCompose S Y n 2 2 x = reducedCompose S Y n 3 1 x

end IndexGeometry.TOP05.AdemSpec
