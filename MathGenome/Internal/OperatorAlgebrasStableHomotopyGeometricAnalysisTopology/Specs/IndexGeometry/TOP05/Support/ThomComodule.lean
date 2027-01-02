import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorConvolution
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Milnor
import Mathlib.Data.Finsupp.Multiset
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomology
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open PowerSeries
variable {R : Type} [CommRing R]

/-- Index n is b_(n+1), dual to the power x^(n+2) before desuspension. -/
def unitSeries (a : ℕ → R) : R⟦X⟧ := mk fun
  | 0 => 1
  | n+1 => a n

def strict (a : ℕ → R) : R⟦X⟧ := unitSeries a * X

/-- The left coaction evaluated at the additive series d and the Thom series b
has series b(d(T)). At 2 the additive coefficients are the squares of the ξ's. -/
def compose (b d : ℕ → R) (n : ℕ) : R :=
  coeff (n+2) ((strict b).subst (strict d))

def special (p n : ℕ) : Prop := ∃ j : ℕ, n+2 = p^(j+1)

open Classical in
def part (s : ℕ → Prop) (a : ℕ → R) (n : ℕ) : R := if s n then a n else 0

def splitMap (p : ℕ) (a : ℕ → R) :=
  compose (part (fun n => ¬special p n) a) (part (special p) a)

abbrev Poly (p : ℕ) := MvPolynomial ℕ (ZMod p)

/-- Coordinates in the target use the same indices, interleaving the
complementary variables with the polynomial part of the Milnor algebra. -/
def splitHom (p : ℕ) : Poly p →ₐ[ZMod p] Poly p :=
  MvPolynomial.aeval (splitMap p MvPolynomial.X)

def splitting : Prop :=
  ∀ p : ℕ, p.Prime → Function.Bijective (splitHom p) ∧
    ∀ (R : Type) [CommRing R], Function.Bijective (splitMap (R := R) p)


def additive (p : ℕ) (a : ℕ → R) : Prop :=
  ∀ i, ¬ special p i → a i = 0

def coord (p : ℕ) (a : ℕ → R) (k : ℕ) := coeff (p^k) (strict a)

def action (p : ℕ) (a d : ℕ → R) :=
  part (fun n => ¬special p n) a + compose (part (special p) a) d

/-- On points over all characteristic-p algebras the coaction is the
Milnor coproduct on the special variables and trivial on the others. -/
def equivariance : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] [CharP R p] (a d : ℕ → R),
    additive p d →
    compose (splitMap p a) d = splitMap p (action p a d) ∧
    (∀ i, ¬special p i → action p a d i = a i) ∧
    ∀ k, coord p (action p a d) k =
      ∑ j ∈ Finset.range (k+1), coord p d (k-j) ^ (p^j) * coord p a j


def scale (r : R) (a : ℕ → R) (n : ℕ) := r^(n+1) * a n

def graded : Prop :=
  ∀ (p : ℕ) (R : Type) [CommRing R] (r : R) (a : ℕ → R),
    splitMap p (scale r a) = scale r (splitMap p a)

def augmentation (p : ℕ) : Ideal (Poly p) :=
  RingHom.ker (MvPolynomial.constantCoeff : Poly p →+* ZMod p)

def residues : Prop :=
  ∀ p : ℕ, ∃ e : Poly p ≃ₐ[ZMod p] Poly p, e.toAlgHom = splitHom p ∧
    ∀ i, e (MvPolynomial.X i) - MvPolynomial.X i ∈ augmentation p ^ 2 ∧
      e.symm (MvPolynomial.X i) - MvPolynomial.X i ∈ augmentation p ^ 2


/-- Matrix appearing both in Δξ (squared at 2) and in the second
summand of Δτ (use τ_j = ξ_(j+1) at 2). -/
def milnorMul (p : ℕ) (x y : ℕ → R) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), x (n-j) ^ (p^j) * y j

def first (t : R) (n : ℕ) := if n = 0 then t else 0

/-- Polynomial formula for a one-cochain. The inputs are the even and
odd coordinates of the first factor and the regular polynomial coordinates
of the coefficient comodule. Only linear dependence on odd variables is used. -/
def solve (p : ℕ) (x t : ℕ → R) (n : ℕ) : R :=
  t n - ∑ j ∈ Finset.range n, x (n-j) ^ (p^j) *
    (if _h : j < n then solve p x t j else 0)
termination_by n

def cycle (p : ℕ) (x t z : ℕ → R) := solve p (milnorMul p x z) t

def comparison : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] [CharP R p],
    let m := milnorMul (R := R) p
    let c := cycle (R := R) p
    let e := first (1 : R)
    (∀ x y z t u, x 0 = 1 → y 0 = 1 → z 0 = 1 →
      c (m x y) (t + m x u) z = c x t (m y z) + c y u z) ∧
    (∀ t, c e t e = t) ∧
    (∀ z : ℕ → R, z 0 = 1 → ∀ r, c e (first r) z = fun i => solve p z e i * r) ∧
    (∀ z : ℕ → R, z 0 = 1 → ∀ I : Ideal R, (∀ i, 0 < i → z i ∈ I) →
      ∀ n, 0 < n → solve p z e n + z n ∈ I ^ 2)


/-- At 2 the odd coordinates are shifted ξ's and the regular coordinates
are squares. Both formulas hold simultaneously for the same coproduct. -/
def atTwo : Prop :=
  ∀ (R : Type) [CommRing R] [CharP R 2] (x y : ℕ → R), y 0 = 1 →
    let sqr := fun (a : ℕ → R) i => a i ^ 2
    let tail := fun (a : ℕ → R) i => a (i+1)
    let m := milnorMul (R := R) 2
    sqr (m x y) = m (sqr x) (sqr y) ∧
    tail (m x y) = tail x + m (sqr x) (tail y)

def invariant (p : ℕ) (f : Poly p) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra (ZMod p) R] (b d : ℕ → R), additive p d →
    MvPolynomial.aeval (compose b d) f = MvPolynomial.aeval b f

/-- The complement is exactly the ring of invariants in split coordinates. -/
def coinvariants : Prop :=
  ∀ p : ℕ, p.Prime → ∀ f : Poly p,
    invariant p f ↔
    MvPolynomial.aeval (part (fun i => ¬special p i) MvPolynomial.X) (splitHom p f) =
      splitHom p f

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open CategoryTheory HomologicalComplex ThomHomologySpec ThomLevels
open P202Specs.SingularChains P202Specs.UniversalCoefficientsHomology
set_option backward.isDefEq.respectTransparency false

def modMap (p : ℕ) : ℤ →ₗ[ℤ] ZMod p := (Int.castAddHom (ZMod p)).toIntLinearMap

abbrev HP (p : ℕ) (X : TopCat.{0}) (n : ℕ) :=
  (P202Specs.SingularChains.homologyFunctor ℤ (ZMod p) (n : ℤ)).obj X

def reduce (p : ℕ) (X : TopCat.{0}) (n : ℕ) : HZ X n →ₗ[ℤ] HP p X n :=
  (homologyMap (ordinaryCoefficientMap ℤ ℤ (modMap p) X) (n : ℤ)).hom

def reduction : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (X : TopCat.{0}) (n : ℕ),
    (∀ x, reduce p X (n+1) x = 0 ↔ ∃ y, (p : ℤ) • y = x) ∧
    ((∀ y : HZ X n, (p : ℤ) • y = 0 → y = 0) →
      Function.Surjective (reduce p X (n+1)))

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open ThomHomologySpec ThomLevels
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) (A : Utower) (R : ThomRingSpec.Ring A)

abbrev BP (r k : ℕ) := HP p (T A r) (deg r k)
abbrev red (r k : ℕ) : B A r k →ₗ[ℤ] BP p A r k := reduce p (T A r) (deg r k)

/-- Simultaneous reduction of the normalized tables. The stable maps are
specified by descent on every integral lift. -/
def reducedTables (c : RankOneSpec.Coordinate A R) (b : Tables A) : Prop :=
  (∀ r k hr, ∃ e : BP p A r k ≃ₗ[ℤ] (Mono r k →₀ ZMod p),
    (∀ x, e (red p A r k x) = Finsupp.mapRange (modMap p) (map_zero _) ((b r k hr).repr x)) ∧
    (∀ a, e (red p A r k (b r k hr a)) = Finsupp.single a 1) ∧
    Function.Surjective (red p A r k) ∧ Subsingleton (HP p (T A r) (deg r k+1))) ∧
  ∀ (d : StructureMaps A), RankOneSpec.Stage A R d →
    ∃ e g, fiberClass A R c b e g ∧
      ∃ ι : ∀ r k, 0 < r → BP p A r k →ₗ[ℤ] (Word k →₀ ZMod p),
        (∀ r k hr (a : Mono r k),
          ι r k hr (red p A r k (b r k hr a)) = Finsupp.single ⟨a.val,a.property.1⟩ 1) ∧
        (∀ r k hr, k ≤ r → Function.Bijective (ι r k hr)) ∧
        (∀ r k hr, ∃ (f : B A r k →ₗ[ℤ] B A (r+1) k)
            (fp : BP p A r k →ₗ[ℤ] BP p A (r+1) k),
          transition A d e g r k f ∧
          (∀ x, fp (red p A r k x) = red p A (r+1) k (f x)) ∧
          ∀ y, ι (r+1) k (Nat.succ_pos r) (fp y) = ι r k hr y) ∧
        ∀ r s k l hr hs (a : Mono r k) (v : Mono s l),
          ∃ (w : Word (k+l)) (z : B A (r+s) (k+l)), w.val = a.val + v.val ∧
            Product A R r s k l (b r k hr a) (b s l hs v) z ∧
            ι (r+s) (k+l) (Nat.add_pos_left hr s) (red p A (r+s) (k+l) z) =
              Finsupp.single w 1

def modThom : Prop :=
  ∃ x, Positive x ∧ ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ c : RankOneSpec.Coordinate A R, ∃ b : Tables A,
      generators A R c x b ∧ blocks A R b ∧
      ∀ p : ℕ, p.Prime → reducedTables p A R c b

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open MilnorSpec

def degreeSum (d : ℕ → ℕ) (m : ℕ →₀ ℕ) := (m.toMultiset.map d).sum

/-- Polynomial indices are positive. The exterior index at two is the
original ξ index, so index one there corresponds to τ₀ at odd primes. -/
abbrev SplitIndex (p d : ℕ) := {a : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) //
  a.1 0 = 0 ∧ (∀ i, a.2 i ≤ 1) ∧ (p = 2 → a.2 0 = 0) ∧
  degreeSum (fun i => 2*(p^i-1)) a.1 +
    degreeSum (if p = 2 then xiDeg 2 else tauDeg p) a.2 = d}

def powersOf (l : List ℕ) := (l : Multiset ℕ).toFinsupp

def encodePowers (p : ℕ) (a : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :=
  if p = 2 then (a.1 + a.1 + a.2, (0 : ℕ →₀ ℕ)) else a

def milnorIndices : Prop :=
  ∀ p d : ℕ, ∃ e : SplitIndex p d ≃ Index p d, ∀ a,
    (powersOf (e a).val.1, powersOf (e a).val.2) = encodePowers p a.val

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
variable {R : Type} [CommRing R]

abbrev V (R : Type) [Zero R] := ℕ →₀ R

def oddBasis (R : Type) [CommRing R] (i : ℕ) : V R := Finsupp.single i 1

/-- The matrix in the right exterior coaction on the Milnor generators.
At two use the square-free module basis over the subring of squares. -/
def oddMatrix (p : ℕ) (x : ℕ → R) : V R →ₗ[R] V R :=
  Finsupp.linearCombination R fun n =>
    ∑ j ∈ Finset.range (n+1), x (n-j) ^ (p^j) • oddBasis R j

/-- The exterior algebra on the direct sum models the graded tensor
of the two exterior algebras. -/
def exteriorCoaction (f : V R →ₗ[R] V R) :=
  ExteriorAlgebra.map (LinearMap.id.prod f)

/-- Identify the right coaction with the regular one by an invertible
change of the first set of generators, and compute its equalizer with
the trivial coaction. -/
def exterior : Prop :=
  ∀ (p : ℕ) (R : Type) [CommRing R] (x : ℕ → R), x 0 = 1 →
    let f := oddMatrix p x
    Function.Bijective f ∧ Function.Bijective (ExteriorAlgebra.map f) ∧
    (exteriorCoaction LinearMap.id).comp (ExteriorAlgebra.map f) =
      (ExteriorAlgebra.map (f.prodMap LinearMap.id)).comp (exteriorCoaction f) ∧
    ∀ a : ExteriorAlgebra R (V R),
      exteriorCoaction f a = ExteriorAlgebra.map (LinearMap.inl R (V R) (V R)) a ↔
        ∃ r : R, a = algebraMap R _ r

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open ThomHomologySpec ThomLevels
abbrev homogeneous (p k : ℕ) : Submodule (ZMod p) (Poly p) :=
  MvPolynomial.restrictSupport (ZMod p) {m | weight m = k}

def polynomialThom : Prop :=
  ∀ (p : ℕ) (A : Utower) (R : ThomRingSpec.Ring A)
    (c : RankOneSpec.Coordinate A R) (b : Tables A), reducedTables p A R c b →
    ∀ (d : StructureMaps A), RankOneSpec.Stage A R d →
    ∃ e g, fiberClass A R c b e g ∧
      ∃ ι : ∀ r k, 0 < r → BP p A r k →ₗ[ℤ] homogeneous p k,
        (∀ r k hr (a : Mono r k),
          (ι r k hr (red p A r k (b r k hr a))).val = MvPolynomial.monomial a.val 1) ∧
        (∀ r k hr, k ≤ r → Function.Bijective (ι r k hr)) ∧
        (∀ r k hr, ∃ (f : B A r k →ₗ[ℤ] B A (r+1) k)
            (fp : BP p A r k →ₗ[ℤ] BP p A (r+1) k),
          transition A d e g r k f ∧
          (∀ x, fp (red p A r k x) = red p A (r+1) k (f x)) ∧
          ∀ y, ι (r+1) k (Nat.succ_pos r) (fp y) = ι r k hr y) ∧
        ∀ r s k l hr hs (a : Mono r k) (v : Mono s l),
          ∃ z : B A (r+s) (k+l), Product A R r s k l (b r k hr a) (b s l hs v) z ∧
            (ι (r+s) (k+l) (Nat.add_pos_left hr s) (red p A (r+s) (k+l) z)).val =
              (ι r k hr (red p A r k (b r k hr a))).val *
              (ι s l hs (red p A s l (b s l hs v))).val

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open OddPowerSpec UniversalHomologySpec ThomHomologySpec ThomLevels
open P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev Letters (p : ℕ) (X : Pair.{0}) :=
  ∀ i n : ℕ, Coh p X n → Coh p X (n + shift p i)

def squareLetters (S : SteenrodSpec.Squares) (X : Pair.{0}) : Letters 2 X :=
  fun i n x => ((S.M.rel X).coh ((n+i : ℕ) : ℤ)).symm
    (S.relative X n i ((S.M.rel X).coh n x))

def powerLetters {p : ℕ} (h : p ≠ 2) (P : Powers.{0} p) (B : Beta.{0} p)
    (X : Pair.{0}) : Letters p X :=
  fun i n x => if hi : i = 0 then ProductSpec.regrade (by simp [shift,h,hi]) (B X n x)
    else ProductSpec.regrade (by simp [shift,h,hi,OddPowerSpec.deg]) (P X i n x)

def onLine {p : ℕ} {X : Pair.{0}} (a : Letters p X) (x : Coh p X 2) :
    (w : List ℕ) → Coh p X (degree p 2 w)
  | [] => x
  | i :: w => ProductSpec.regrade (by unfold degree; rw [UniversalHomologySpec.weight]; omega)
      (a i _ (onLine a x w))

def lineWord (p k : ℕ) :=
  if p = 2 then (MilnorSpec.tower p k).map (2 * ·) else MilnorSpec.tower p k

def supportedOnLine {p : ℕ} {X : Pair.{0}} (a : Letters p X) : Prop :=
  ∀ (x : Coh p X 2) (w : List ℕ), admissible p w → onLine a x w ≠ 0 →
    ∃ k, w = lineWord p k ∧ degree p 2 w = 2*p^k

/-- On the actual rank-one Thom space the only admissible words that
can act nontrivially on the degree-two class are the top-power towers. -/
def lineSupport : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ _c : RankOneSpec.Coordinate A R,
      let X := absPair (T A 1)
      (∀ p i : ℕ, Subsingleton (Coh p X (2*(i+1)+1))) ∧
      (∀ S : SteenrodSpec.Squares, supportedOnLine (squareLetters S X)) ∧
      ∀ p : ℕ, p.Prime → ∀ (h : p ≠ 2) (P : Powers.{0} p) (B : Beta.{0} p), Laws P →
        supportedOnLine (powerLetters h P B X)

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open OddPowerSpec UniversalHomologySpec ThomHomologySpec ThomLevels SmashSpec
open P202Specs.RelativeSingularChains

def towerAction {p : ℕ} {X : Pair.{0}} (a : Letters p X) : Prop :=
  supportedOnLine a ∧
  ∃ c : Cups p X, IsCup c ∧
    ∀ k, admissible p (lineWord p k) ∧
      ∃ h : degree p 2 (lineWord p k) = 2*p^k,
        ∀ x : Coh p X 2,
          HEq (onLine a x (lineWord p (k+1)))
            (iterateCup c (ProductSpec.regrade h (onLine a x (lineWord p k))) (p-1))

def rankOneOperations : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ _c : RankOneSpec.Coordinate A R,
      let X := pt (A.level 1)
      (∀ S : SteenrodSpec.Squares, towerAction (squareLetters S X)) ∧
      ∀ p : ℕ, p.Prime → ∀ (h : p ≠ 2) (P : Powers.{0} p) (B : Beta.{0} p), Laws P →
        towerAction (powerLetters h P B X)

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open OddPowerSpec UniversalHomologySpec ThomHomologySpec ThomLevels SmashSpec OrdinarySpec
open P202Specs.RelativeSingularChains JointGeometry.Spectra.Specs P202Specs.CupProduct
open P202Specs.UniversalCoefficientsCohomology
set_option backward.isDefEq.respectTransparency false

def lineEval {p n : ℕ} {Y : BasedSpace.{0}} (u : Coh p (pt Y) n) (z : HZ Y.space n) : ZMod p :=
  evaluation ℤ (ZMod p) (sing.obj Y.space) n
    (BocksteinSpec.back (projection sing (pt Y)) (ZMod p) n u) z

/-- Pair the action on the mod-p line class with each integral basis
element. The unit coefficient is fixed by the choice of Thom coordinate. -/
def linePairing : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (A : Utower) (R : ThomRingSpec.Ring A)
    (c : RankOneSpec.Coordinate A R) (x : H ℤ ComplexProjectiveSpec.limitSpace 2)
    (b : Tables A), generators A R c x b →
    ∃ u : Coh p (pt (A.level 1)) 2,
      ∀ (i : ℕ) (t : ThomHomologySpec.Mono 1 i),
        (∀ (d : Cups p (pt (A.level 1))), IsCup d →
          lineEval (ProductSpec.regrade (show (i+1)*2 = ThomHomologySpec.deg 1 i by
            unfold ThomHomologySpec.deg; omega) (iterateCup d u i)) (b 1 i (by decide) t) = 1) ∧
        ∀ (l : Letters p (pt (A.level 1))), towerAction l →
          ∀ w, admissible p w → ∀ e : degree p 2 w = ThomHomologySpec.deg 1 i,
            let q := lineEval (ProductSpec.regrade e (onLine l u w)) (b 1 i (by decide) t)
            (∀ k, w = lineWord p k → q = 1) ∧ ((∀ k, w ≠ lineWord p k) → q = 0)

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open OddPowerSpec UniversalHomologySpec ThomHomologySpec ThomLevels SmashSpec
open MilnorConvolutionSpec
set_option backward.isDefEq.respectTransparency false

/-- The coefficient of x in the coaction on the reduced line table,
as a functional on the admissible basis. -/
def lineMilnor : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (A : Utower) (R : ThomRingSpec.Ring A)
    (c : RankOneSpec.Coordinate A R) x (b : Tables A),
    generators A R c x b → reducedTables p A R c b →
    ∃ (u : Coh p (pt (A.level 1)) 2)
      (ev : ∀ i, Coh p (pt (A.level 1)) (ThomHomologySpec.deg 1 i) →ₗ[ℤ]
        BP p A 1 i →ₗ[ℤ] ZMod p),
      (∀ i v z, ev i v (red p A 1 i z) = lineEval v z) ∧
      ∀ (l : Letters p (pt (A.level 1))), towerAction l →
        ∀ i (t : ThomHomologySpec.Mono 1 i) w, admissible p w →
          ∀ e : degree p 2 w = ThomHomologySpec.deg 1 i,
            let q := ev i (ProductSpec.regrade e (onLine l u w))
              (red p A 1 i (b 1 i (by decide) t))
            (∀ k, i+1 = p^k →
              q = power p (delta p (MilnorSpec.tower p k)) (if p = 2 then 2 else 1) w) ∧
            ((∀ k, i+1 ≠ p^k) → q = 0)

end IndexGeometry.TOP05.ThomComoduleSpec

noncomputable section
namespace IndexGeometry.TOP05.ThomComoduleSpec
open ThomLevels SmashSpec OddPowerSpec ProductSpec

/-- The Steenrod action on every positive power of the degree-two line
class. The index k denotes the exponent k+1. -/
def powerAction : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ _c : RankOneSpec.Coordinate A R,
      let X := pt (A.level 1)
      (∀ (S : SteenrodSpec.Squares) (d : Cups 2 X), IsCup d →
        ∀ (u : Coh 2 X 2) (k i : ℕ),
          squareLetters S X (2*i) _ (iterateCup d u k) =
            (k+1).choose i • regrade (by simp [UniversalHomologySpec.shift]; omega)
              (iterateCup d u (k+i)) ∧
          squareLetters S X (2*i+1) _ (iterateCup d u k) = 0) ∧
      ∀ (p : ℕ), p.Prime → ∀ (P : Powers.{0} p), Laws P →
        ∀ (d : Cups p X), IsCup d → ∀ (u : Coh p X 2) (k i : ℕ),
          P X i _ (iterateCup d u k) =
            (k+1).choose i • regrade (by unfold deg; ring)
              (iterateCup d u (k+i*(p-1))) ∧
          ∀ B : Beta.{0} p, B X _ (iterateCup d u k) = 0

end IndexGeometry.TOP05.ThomComoduleSpec
