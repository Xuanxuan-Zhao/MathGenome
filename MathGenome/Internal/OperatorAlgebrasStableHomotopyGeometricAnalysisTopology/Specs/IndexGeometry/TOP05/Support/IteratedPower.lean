import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_12
import Mathlib.Algebra.Polynomial.Basic

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.Cartan.Specs (regrade)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.CupProduct (hPullback)
namespace IndexGeometry.TOP05.IteratedPowerSpec
open UniversalSquaresSpec PowerLiftSpec SmashSpec SteenrodSpec
open RealProjectiveSpec (E RP)
open SpaceBridge (smashPoint)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The two independent inner flips and the exchange of blocks. -/
structure Wreath (n : ℕ) (D : Double (K n)) where
  A : Data.{0}
  h : sq (sq (K n)) ≃ₜ A.W
  fourAction : FourAction A n h
  param : (E × E × E) ≃ₜ A.E
  size : Nat.card A.G = 8
  left : A.G
  right : A.G
  outer : A.G
  el : ∀ a b c, left • param (a,b,c) = param (D.ea.smul τ a,b,c)
  er : ∀ a b c, right • param (a,b,c) = param (a,D.ea.smul τ b,c)
  eo : ∀ a b c, outer • param (a,b,c) = param (b,a,D.ea.smul τ c)
  wl : ∀ x, left • h (four (K n) x) = h (four (K n) (x ∘ Equiv.swap 0 1))
  wr : ∀ x, right • h (four (K n) x) = h (four (K n) (x ∘ Equiv.swap 2 3))
  wo : ∀ x, outer • h (four (K n) x) =
    h (four (K n) (x ∘ Equiv.swap 0 2 ∘ Equiv.swap 1 3))

/-- In relative cohomology, compare the pullbacks along the quotient
from the k-generated Borel pair. -/
def identification : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (D : Double (K n)) (e : E) (T : Double (D₂ D e)),
  ∃ (W : Wreath n D)
    (F : orbitSpace W.A (W.param (e,e,e)) ≃ₜ D₂ T e)
    (q : KB W.A ⟶ pt (D₂ T e)),
    (∀ p, q.map p = F ((P202Specs.GoodPairQuotient.quotientPairMap (KB W.A)).map p)) ∧
    (∀ a b c x y, F (tag W.A (W.param (a,b,c)) (W.h (smashPoint _ _ x y))) =
      tag T.data c (smashPoint _ _ (tag D.data a x) (tag D.data b y))) ∧
    ∀ (x : Class (K n) n) z, BasedLift D e n x z →
      ∃! v, BasedLift T e (n+n) z v ∧
        ∀ b, FourLift W.A n W.h x b →
          pull q _ v = pull (forgetB W.A) _ b

abbrev twice (X : TopCat.{0}) := productSpace (productSpace X RP) RP
def interchange (X : TopCat.{0}) : twice X ⟶ twice X :=
  TopCat.ofHom ⟨fun p => ((p.1.1,p.2),p.1.2), by fun_prop⟩

def symmetry : Prop :=
  ∀ (S : Squares) (X : TopCat.{0}) (n : ℕ) (x : Abs X n),
    let y := polynomial S.μ S.u S.Sq X n x
    let w := polynomial S.μ S.u S.Sq (productSpace X RP) (n+n) y
    hPullback k (interchange X) ((n+n)+(n+n)) w = w

/-- Test the homogeneous vector coefficient against any linear functional. -/
def entry (S : Squares) (X : TopCat.{0}) (n d : ℕ) (x : Abs X n)
    (l : Abs X (n+d) →ₗ[k] k) (j : Fin (d+1)) : k :=
  l (regrade (fun i => JointGeometry.Homology.Specs.HC k X i)
    (show n+((d-j.val)+j.val) = n+d by omega) (S.compose X n (d-j.val) j.val x))

abbrev R := Polynomial k
def expansion (n d : ℕ) (a : Fin (d+1) → k) (s t : R) : R :=
  ∑ j : Fin (d+1), Polynomial.C (a j) * s^(n+j.val-(d-j.val)) * (t*s+t^2)^(n-j.val)

def formalSymmetry : Prop :=
  ∀ (S : Squares) (X : TopCat.{0}) (n d : ℕ) (x : Abs X n)
    (l : Abs X (n+d) →ₗ[k] k) (s t : R),
    expansion n d (entry S X n d x l) s t = expansion n d (entry S X n d x l) t s

def total (d : ℕ) (a : Fin (d+1) → k) (s t : R) : R :=
  ∑ j : Fin (d+1), Polynomial.C (a j) * s^(d-j.val) * t^j.val

def identity : Prop :=
  ∀ (S : Squares) (X : TopCat.{0}) (n d : ℕ) (x : Abs X n)
    (l : Abs X (n+d) →ₗ[k] k) (z : R),
    total d (entry S X n d x l) (1+z) (z^2) = total d (entry S X n d x l) (z+z^2) 1

end IndexGeometry.TOP05.IteratedPowerSpec
