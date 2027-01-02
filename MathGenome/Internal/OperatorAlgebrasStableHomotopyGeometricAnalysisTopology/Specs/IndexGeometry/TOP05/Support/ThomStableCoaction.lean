import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomWordAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorGradedModel

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ThomStableCoactionSpec
open ThomLevels ThomComoduleSpec MilnorGradedModelSpec ThomWordActionSpec
open UniversalHomologySpec EMRepresentSpec ModOperationsSpec TheoriesSpec MilnorSpec
open OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential OddPowerSpec
open Cohomology ProductSpec SmashSpec MilnorDetectionSpec MilnorExpansionSpec MilnorProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {p : ℕ}

def variableExp (i : ℕ) : Exp := Finsupp.single i 1
def pExp (p j : ℕ) : Exp := if j = 0 then 0 else variableExp (p^j-2)
def includeP (p : ℕ) (x : B p) : Exp :=
  x.val.1.sum fun j n => n • pExp p j

def tensorMul (N : Model p) (x y : Tensor p (B p) Exp) :=
  MilnorGradedModelSpec.ext (fun i => MilnorGradedModelSpec.ext
    (fun j => ten (N.mul i.1 j.1) (b p (i.2 + j.2))) y) x

/-- Interleave the P and C variables. The map on P monomials is given
by includeP, and killing positive P weights projects onto C. -/
def regular (N : Model p) (L : Comodule N.toCoalgebra Exp) : Prop :=
  (∀ i, L.deg i = 2 * ThomHomologySpec.weight i) ∧
  L.coact 0 = b p (one p,0) ∧
  (∀ i j, L.coact (i+j) = tensorMul N (L.coact i) (L.coact j)) ∧
  (∀ i, ¬special p i → L.coact (variableExp i) = b p (one p,variableExp i)) ∧
  (∀ x, P x → L.coact (includeP p x) =
    MilnorGradedModelSpec.ext (fun z => b p (z.1,includeP p z.2)) (N.comul x)) ∧
  (∀ j, includeP p (polyGen p j) = pExp p j) ∧
  ∀ i z, z ∈ (L.coact i).support → P z.1

def mono (p : ℕ) (i : Exp) : Poly p := MvPolynomial.monomial i 1

def rho {N : Model p} (L : Comodule N.toCoalgebra Exp) (f : Poly p) :=
  MilnorGradedModelSpec.ext L.coact (splitHom p f).coeff

def thom {N : Model p} (L : Comodule N.toCoalgebra Exp) (f : Poly p) :=
  MilnorGradedModelSpec.ext (fun z => if z.2 = 0 then b p z.1 else 0) (rho L f)

def formula {N : Model p} (L : Comodule N.toCoalgebra Exp) : Prop :=
  (∀ (K : Type) [CommRing K] [Algebra (ZMod p) K] (a d : ℕ → K), additive p d →
    ∀ f : Poly p, (rho L f).sum (fun z s => algebraMap (ZMod p) K s *
      MvPolynomial.aeval d (mono p (includeP p z.1)) * MvPolynomial.aeval a (mono p z.2)) =
        MvPolynomial.aeval (compose (splitMap p a) d) f) ∧
  (∀ j, thom L (mono p (pExp p j)) = b p (polyGen p j)) ∧
  (∀ i, ¬special p i → thom L (MvPolynomial.X i) = 0) ∧
  ∀ f : Poly p, thom L f = thom L (MvPolynomial.aeval (part (special p) MvPolynomial.X) f)

def coordinates : Prop :=
  ∀ p : ℕ, p.Prime → ∃ e : Poly p ≃ₐ[ZMod p] Poly p, e.toAlgHom = splitHom p ∧
    (∀ i, e (MvPolynomial.X i) - MvPolynomial.X i ∈ augmentation p ^ 2 ∧
      e.symm (MvPolynomial.X i) - MvPolynomial.X i ∈ augmentation p ^ 2) ∧
    (∀ f, invariant p f ↔
      MvPolynomial.aeval (part (fun i => ¬special p i) MvPolynomial.X) (e f) = e f) ∧
    ∀ k f, f ∈ ThomComoduleSpec.homogeneous p k ↔ e f ∈ ThomComoduleSpec.homogeneous p k

/-- Pull the first tensor factor back along the realized Steenrod word.
The second is expressed in split coordinates. -/
def evaluate {N : Model p} (L : Comodule N.toCoalgebra Exp)
    (test : B p → MilnorConvolutionSpec.Fn p) (w : List ℕ) (f : Poly p) : Poly p :=
  (rho L f).sum fun z s => MvPolynomial.monomial z.2 (s * test z.1 w)

abbrev Chart (p : ℕ) (A : Utower) :=
  ∀ r k, 0 < r → BP p A r k →ₗ[ℤ] ThomComoduleSpec.homogeneous p k

def stable {A : Utower} {R : ThomRingSpec.Ring A} (c : RankOneSpec.Coordinate A R)
    (t : ThomHomologySpec.Tables A) (d : ThomHomologySpec.StructureMaps A)
    (ι : Chart p A) : Prop :=
    ∃ e g, ThomHomologySpec.fiberClass A R c t e g ∧
        (∀ r k hr (a : ThomHomologySpec.Mono r k),
          (ι r k hr (red p A r k (t r k hr a))).val = MvPolynomial.monomial a.val 1) ∧
        (∀ r k hr, k ≤ r → Function.Bijective (ι r k hr)) ∧
        (∀ r k hr, ∃ (f : ThomHomologySpec.B A r k →ₗ[ℤ] ThomHomologySpec.B A (r+1) k)
            (fp : BP p A r k →ₗ[ℤ] BP p A (r+1) k),
          ThomHomologySpec.transition A d e g r k f ∧
          (∀ x, fp (red p A r k x) = red p A (r+1) k (f x)) ∧
          ∀ y, ι (r+1) k (Nat.succ_pos r) (fp y) = ι r k hr y) ∧
        ∀ r s k l hr hs (a : ThomHomologySpec.Mono r k) (v : ThomHomologySpec.Mono s l),
          ∃ z : ThomHomologySpec.B A (r+s) (k+l), ThomHomologySpec.Product A R r s k l (t r k hr a) (t s l hs v) z ∧
            (ι (r+s) (k+l) (Nat.add_pos_left hr s) (red p A (r+s) (k+l) z)).val =
              (ι r k hr (red p A r k (t r k hr a))).val *
              (ι s l hs (red p A s l (t s l hs v))).val

open P202Specs.RelativeSingularChains

def detects {N : Model p} (L : Comodule N.toCoalgebra Exp)
    (test : B p → MilnorConvolutionSpec.Fn p)
    (a : ∀ X : Pair.{0}, Letters p X) {A : Utower} (ι : Chart p A) : Prop :=
  ∀ r k l hr (w : List ℕ), (p = 2 → 0 ∉ w) →
    ∀ h : degree p (ThomHomologySpec.deg r l) w = ThomHomologySpec.deg r k,
    ∀ (x : ThomHomologySpec.B A r k),
      ∃ y : ThomHomologySpec.B A r l,
        evaluate L test w (ι r k hr (red p A r k x)).val =
          splitHom p (ι r l hr (red p A r l y)).val ∧
        ∀ u : Coh p (pt (A.level r)) (ThomHomologySpec.deg r l),
          lineEval (regrade h (run (a (pt (A.level r))) u w)) x = lineEval u y

def comparison (N : Model p) (test : B p → MilnorConvolutionSpec.Fn p)
    (a : ∀ X : Pair.{0}, Letters p X) : Prop :=
  ∃ L : Comodule N.toCoalgebra Exp, regular N L ∧ formula L ∧
  ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ (c : RankOneSpec.Coordinate A R) x (t : ThomHomologySpec.Tables A),
    ThomHomologySpec.generators A R c x t → ThomHomologySpec.blocks A R t →
    reducedTables p A R c t →
    ∀ (u : Coh p (pt (A.level 1)) 2) (ev : Pairing p A),
    (∀ i v z, ev i v (red p A 1 i z) = lineEval v z) →
    (∃ d : Cups p (pt (A.level 1)), IsCup d) →
    (∀ d : Cups p (pt (A.level 1)), IsCup d → ∀ i,
      let v := regrade (show (i+1)*2 = dim i by unfold dim ThomHomologySpec.deg; omega)
        (iterateCup d u i)
      (∀ t' , ev i v (red p A 1 i (t 1 i (by decide) t')) = 1) ∧
      Function.Injective (ev i v)) →
    computes t u ev (a (pt (A.level 1))) →
    ∀ d, RankOneSpec.Stage A R d → ∃ ι : Chart p A, stable c t d ι ∧ detects L test a ι

/-- Use the actual representatives and the operation equivalence of realized. -/
def matched (letters : ∀ X : Pair.{0}, Letters p X) (ι : Family.{0}) (A : ∀ n, Action p n) : Prop :=
  ∃ (P : Presentation.{0}) (_ : Preadditive Ho.{0})
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))),
    letI := P.derived
    letI := P.braiding
    let R := OrthogonalSpec.restrict (EMSpec.HSp h)
    let E := underlying P R
    let D := fun X : CW.{0} => underlying P (suspensionSpectrumOf (ExactSpec.space X))
    ∃ (M : MonObj E) (_ : IsCommMonObj E) (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p)
      (s : ∀ n : ℕ, underlying P (levelShift n R) ≅ S n ⊗ E)
      (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
      (t : Join S),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) ∧
      derivedProduct P p h M ∧ Duality E S (field.{0} p) ∧
      (∀ n (X : CW.{0}) (f : BasedMap X.val (EMRepresentSpec.K (field.{0} p) n)),
        e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (s n).hom) ∧
      (∀ n, ∃ hx : IsObject (EMRepresentSpec.K (ZMod p) n),
        let X : CW.{0} := ⟨EMRepresentSpec.K (ZMod p) n,hx⟩
        ∃ x : H X.val (field.{0} p) n, liftClass (ι (ZMod p) n) x ∧
          ∀ j (v : StableWord p j), ∃ y : H X.val (field.{0} p) (n+j),
            liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
            e (n+j) X y = composeOp E (a j v) (e n X x) ≫ (t n j).inv ▷ E) ∧
      presentation E S u m p a ∧
      ∃ (ex : Expansion ι A) (c : CoordinatesOnWords a)
        (ξ : ∀ k, HH E S (xiDeg p k)) (τ : ∀ k, HH E S (tauDeg p k)),
        Normal u m ξ τ ex c ∧ ∃ N : Model p, GeneratorLaws N ∧ Transport u m ξ τ N ∧
          ∀ e : ∀ d, SplitIndex p d ≃ Index p d,
            (∀ d x, (powersOf (e d x).val.1, powersOf (e d x).val.2) = encodePowers p x.val) →
            comparison N (fun i => wordPair ex c
              (mon u m ξ τ (MilnorGradedModelSpec.deg i) (e _ (idx i)))) letters

def decomposition : Prop :=
  modThom → polynomialThom → splitting → equivariance → graded → residues → coinvariants →
  ProductTheorems.reducedKunneth.{0,0} ∧ coordinates ∧ modThom ∧
  ThomWordActionSpec.matrix ∧ MilnorGradedModelSpec.realization ∧
  ∀ (ι : Family.{0}), Normalized ι → Represents ι → SuspensionLaw ι → Products ι →
    (∀ S : SteenrodSpec.Squares, realized ι 2 (squares S) →
      matched (squareLetters S) ι (squares S)) ∧
    ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        realized ι p (fun n => powers P B n hp) →
          matched (powerLetters hp P B) ι (fun n => powers P B n hp)
end IndexGeometry.TOP05.ThomStableCoactionSpec
