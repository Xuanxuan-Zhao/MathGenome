import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrdinaryLaw
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_3
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace IndexGeometry.TOP05.LawSpec
open MvPowerSeries
variable {A : Type*} [CommRing A]
abbrev TwoVar (A : Type*) [CommRing A] := MvPowerSeries (Fin 2) A

def mult (b : A) : TwoVar A := X 0 + X 1 + C b * (X 0 * X 1)
abbrev B := LaurentPolynomial ℤ
abbrev beta : B := LaurentPolynomial.T 1
abbrev inverse : B := LaurentPolynomial.T (-1)
def reduce (p : ℕ) : B →+* LaurentPolynomial (ZMod p) :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))

open OrientationSpec (pSeries HasHeight)
def computations : Prop :=
  ∃ F : FormalGroup B, F.IsComm ∧ F.toPowerSeries = mult beta ∧
  beta * inverse = 1 ∧
  (∀ n, pSeries (FormalGroup.𝔾ₐ (R := ℤ)) n = (n : PowerSeries ℤ) * PowerSeries.X ∧
    pSeries F n = PowerSeries.C inverse * ((1 + PowerSeries.C beta * PowerSeries.X)^n - 1)) ∧
  ∀ p : ℕ, Nat.Prime p →
    let a := (FormalGroup.𝔾ₐ (R := ℤ)).map (Int.castRingHom (ZMod p))
    let b := reduce p beta
    let k := F.map (reduce p)
    ∃ hp : Fact p.Prime,
    ∃ ch : CharP (LaurentPolynomial (ZMod p)) p,
    pSeries a p = 0 ∧ @HasHeight _ _ a p hp (by letI := hp; infer_instance) ⊤ ∧
    b = LaurentPolynomial.T 1 ∧ IsUnit b ∧ k.toPowerSeries = mult b ∧
    pSeries k p = PowerSeries.C (b^(p-1)) * (PowerSeries.X (R := LaurentPolynomial (ZMod p))) ^ p ∧ @HasHeight _ _ k p hp ch 1

open CategoryTheory JointGeometry.Spectra.Specs JointTopology JointTopology.Bundles
open BundleKSpec Products ProjectiveK TensorSpec CoordinateSpec ComplexProjectiveSpec
open RelativeSequence PeriodicTheory PeriodicSpec TriangleSpec
open PeriodicTheory.GradedComparison (IsoFamily fm Stages Links Normalized)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {Y : Type} [TopologicalSpace Y]
def plus {Z : Type} [TopologicalSpace Z] (f : C(Y,Z)) : BasedMap (pointed Y) (pointed Z) :=
  extend ⟨fun y => Sum.inl (f y),continuous_inl.comp f.continuous⟩

def orientation [CompactSpace Y] [T2Space Y] (T : UniversalLine) (d : T.dual.rank = 1) (f : C(Y,P)) : K0 Y :=
  ofBundle ((plane T.dual d).pullback f) - line Y

/-- A homogeneous element of degree -2i is written a β^i.
The chart with suspension index zero represents it by a. -/
def degree (i : ℤ) := -2*i

def EvenProduct (t : Binary.{0}) (c : PeriodicTheory.Chart) (h : PairNice) (m : Internal) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
  let Q := absolute X
  ∃ (a : D Q 0 ≃+ K0 X) (r : BundleKSpec.Group ℂ (Products.space Q) →+ K0 X),
    (∀ E, r (ofBundle E) = ofBundle (E.pullback (GluingSpec.collapse Q.sub Q.closed))) ∧
    (∀ x, a x = r x.val) ∧
    ∀ (i j : ℤ) (x y : K0 X),
      m Q (degree i) (degree j)
        (c _ (h Q) (degree i) 0 (by unfold Valid degree; omega) (a.symm x))
        (c _ (h Q) (degree j) 0 (by unfold Valid degree; omega) (a.symm y)) =
        c _ (h Q) (degree i + degree j) 0 (by unfold Valid degree; omega) (a.symm (t X x y))

/-- Multiplication of degree two classes followed by β has degree two again.
Both sides are expressed in the suspension-index-zero chart. -/
def TensorFormula (t : Binary.{0}) (T : UniversalLine) (d : T.dual.rank = 1) : Prop :=
  ∀ (V : ProductSpace 2) [P202.Cellular.CWStructure V.X],
  (∃ m, Tensor T.dual V m) ∧ ∀ m, Tensor T.dual V m →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (k : C(X,V.X)),
      let x := fun i => orientation T d ((projection V i).comp k)
      orientation T d (m.comp k) = x 0 + x 1 + t X (x 0) (x 1)


/-- The integral polynomial is interpreted in K⁰(X)[β,β⁻¹], with the
monomial aβ^i represented in degree -2i as in EvenProduct. -/
def kuPolynomial : MvPolynomial (Fin 2) B :=
  MvPolynomial.X 0 + MvPolynomial.X 1 +
    MvPolynomial.C beta * (MvPolynomial.X 0 * MvPolynomial.X 1)

def Evaluation (t : Binary.{0}) (T : UniversalLine) (d : T.dual.rank = 1) : Prop :=
  (kuPolynomial : TwoVar B) = mult beta ∧
  ∀ (V : ProductSpace 2) (m : C(V.X,P)), Tensor T.dual V m →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (k : C(X,V.X)),
    ∃ R : CommRing (K0 X), letI := R
      (∀ a b : K0 X, a*b = t X a b) ∧ (1 : K0 X) = line X ∧
      (∀ a b : K0 X, a+b = @Add.add _ BundleKSpec.groupStructure.toAdd a b) ∧
      let φ : B →+* LaurentPolynomial (K0 X) :=
        AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (K0 X))
      let x := fun f : C(V.X,P) => LaurentPolynomial.T (-1) *
        LaurentPolynomial.C (orientation T d (f.comp k))
      φ beta = LaurentPolynomial.T 1 ∧ φ inverse = LaurentPolynomial.T (-1) ∧
      x m = MvPolynomial.eval₂Hom φ (fun i => x (projection V i)) kuPolynomial

open LineSpaces LineClass in
def Positive (T : UniversalLine) (d : T.dual.rank = 1) : Prop :=
  (∃ (a : LineClass.H ℤ 2 P) (c : Classifier ℂ ℤ 2), Classifies a c ∧ AdditiveLaws c ∧
    ∃ g, fundamental g ∧ ∃ cw : P202.Cellular.CWStructure CP, letI := cw
      eval (c (T.dual.pullback (stage 1)) d) g = 1) ∧
  ∃ h₁ : CompactSpace (CPn 1), ∃ h₂ : T2Space (CPn 1),
  ∃ h₃ : CompactSpace (CPn 0), ∃ h₄ : T2Space (CPn 0),
    letI := h₁
    letI := h₂
    letI := h₃
    letI := h₄
    ∃ (i : C(CPn 0, CPn 1)), ∃ r, (∀ z, i z = Projective.inclusion (Nat.le_succ 0) z) ∧
      BundleGroup.Pulls i r ∧
      (∀ a, r a = 0 ↔ ∃! n : ℤ, n • u T d 1 = a) ∧
      ∃ f : C(BottSpec.S2,CPn 1), ∃ p, BundleGroup.Pulls f p ∧ p (u T d 1) = BottSpec.beta

abbrev Forget := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
  RelativeSequence.R (pointed X) ≃+ K0 X

def Infinite {Z : OrthogonalSpec.Seq.{0}} [Preadditive CentralSpec.Periodic.Cat]
    (E : IsoFamily Z) (c : PeriodicTheory.Chart) (T : UniversalLine) (d : T.dual.rank = 1) : Prop :=
  ∃ (a : Forget) (l : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    Nice (pointed X)), (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      restricts X (a X)) ∧
  ∃ g : IsCGWH (pointed P),
    (∀ n, FiniteBased (pointed (CPn n))) ∧
    ∃! x : PeriodicSpec.Maps Z (pointed P) g 2,
      ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (hx : FiniteBased (pointed X)) (h : IsCGWH (pointed X)) (f : C(X,P)),
        L.map (fm h g (plus f)) ≫ x =
          E 2 _ hx h (c _ (l X) 2 0 (by unfold Valid; decide) ((a X).symm (orientation T d f)))

/-- In degree two, multiplying two classes and then multiplying by β
corresponds to ordinary multiplication in the index-zero K chart.
The test formula uniquely determines this represented mixed term. -/
def ProductComparison {Z : OrthogonalSpec.Seq.{0}} [Preadditive CentralSpec.Periodic.Cat]
    (E : IsoFamily Z) (c : PeriodicTheory.Chart) (t : Binary.{0})
    (T : UniversalLine) (d : T.dual.rank = 1) : Prop :=
  ∃ (a : Forget) (l : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    Nice (pointed X)), (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      restricts X (a X)) ∧
  ∃ (g : IsCGWH (pointed P)) (x : PeriodicSpec.Maps Z (pointed P) g 2),
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (hx : FiniteBased (pointed X)) (h : IsCGWH (pointed X)) (f : C(X,P)),
        L.map (fm h g (plus f)) ≫ x =
          E 2 _ hx h (c _ (l X) 2 0 (by unfold Valid; decide) ((a X).symm (orientation T d f)))) ∧
    ∀ (V : ProductSpace 2) [P202.Cellular.CWStructure V.X],
      let pull := fun f : C(V.X,P) => L.map (fm V.cw.1 g (plus f)) ≫ x
      let test := fun z : PeriodicSpec.Maps Z (pointed V.X) V.cw.1 2 =>
        ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
          (hx : FiniteBased (pointed X)) (h : IsCGWH (pointed X)) (k : C(X,V.X)),
          let u := fun i => orientation T d ((projection V i).comp k)
          L.map (fm h V.cw.1 (plus k)) ≫ z =
            E 2 _ hx h (c _ (l X) 2 0 (by unfold Valid; decide)
              ((a X).symm (t X (u 0) (u 1))))
      ∃ z, test z ∧ (∀ w, test w → w = z) ∧
        ∀ m, Tensor T.dual V m →
          pull m = pull (projection V 0) + pull (projection V 1) + z

open scoped unitInterval in
def SquareUnit (c : PeriodicTheory.Chart) (p : Pulls) (s : Shift)
    (T : UniversalLine) (d : T.dual.rank = 1) : Prop :=
  ∃ (l : Nice S0) (j : Nice (suspension S0)) (k : Nice (suspended 2 S0))
    (o : Nice (pointed BottSpec.S2))
    (a : G 0 S0 ≃+ K0 Unit) (e : G 0 (pointed BottSpec.S2) ≃+ K0 BottSpec.S2),
    restricts Unit a ∧ restricts BottSpec.S2 e ∧
    ∃ b : C(BottSpec.S2,suspended 2 S0),
      (∀ r t : I, b (ConnectiveSpec.square r t) = suspMk _ r (suspMk S0 t (Sum.inl ()))) ∧
      ∀ [CompactSpace (CPn 1)] [T2Space (CPn 1)] (f : C(BottSpec.S2,CPn 1)) r, BundleGroup.Pulls f r → r (u T d 1) = BottSpec.beta →
      p 2 o k (extend b)
        (s 1 _ j (s 0 _ l (c _ l 0 0 (by unfold Valid; decide) (a.symm (line Unit))))) =
        c _ o 2 0 (by unfold Valid; decide) (e.symm (orientation T d ((stage 1).comp f)))

/- The reduced represented class, with its unreduced restrictions and its
bottom-cell value. The positive affine coordinate is [z:1]. The suspension
parameters use the Bott square of the periodic comparison. -/
open scoped unitInterval OnePoint in
def ReducedOrientation {Z : OrthogonalSpec.Seq.{0}} [Preadditive CentralSpec.Periodic.Cat]
    (E : IsoFamily Z) (c : PeriodicTheory.Chart) (s : PeriodicTheory.Shift)
    (T : UniversalLine) (d : T.dual.rank = 1) : Prop :=
  ∃ e : BottSpec.S2 ≃ₜ CPn 1,
    (∀ z : ℂ, (e ↑z).space = Submodule.span ℂ {Projective.pad (n := 1) ![z,1]}) ∧
    (e ∞).space = Submodule.span ℂ {Projective.pad (n := 1) ![1,0]} ∧
    orientation T d ((stage 1).comp ⟨e,e.continuous⟩) = BottSpec.beta ∧
    ∃ w : BottSpec.S2 ≃ₜ suspended 2 S0,
    (∀ r t : I, w (ConnectiveSpec.square r t) = suspMk _ r (suspMk S0 t (Sum.inl ()))) ∧
    let Y := based P (stage 1 (e ∞))
    ∃ (g : IsCGWH (pointed P)) (h : IsCGWH Y) (k : IsCGWH (suspended 2 S0))
      (hs : FiniteBased (suspended 2 S0)) (x : PeriodicSpec.Maps Z Y h 2)
      (j : BasedMap (suspended 2 S0) Y) (a : Forget)
      (l : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X], Nice (pointed X))
      (l' : Nice (suspension S0)),
      (∀ z, j (w z) = stage 1 (e z)) ∧
      (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X], restricts X (a X)) ∧
      (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (hx : FiniteBased (pointed X)) (u : IsCGWH (pointed X)) (f : C(X,P)),
        L.map (fm u g (plus f)) ≫ L.map (fm g h (extend (ContinuousMap.id P))) ≫ x =
          E 2 _ hx u (c _ (l X) 2 0 (by unfold Valid; decide) ((a X).symm (orientation T d f)))) ∧
      L.map (fm k h j) ≫ x =
        E 2 _ hs k (s 1 _ l' (s 0 _ (l Unit)
          (c _ (l Unit) 0 0 (by unfold Valid; decide) ((a Unit).symm (line Unit)))))

def ku : Prop :=
  ∃ (t : Binary.{0}), ∃ b c p s, TensorRing t ∧ Extension t b c p s ∧
    Periodic c p s ∧ GradedComparison.Compared t c p s ∧
    ∃ (h : PairNice) (m : Internal), Coefficients c h m ∧ EvenProduct t c h m ∧
    ∃ T : UniversalLine, LineClass.Taut T ∧ T.rank = 1 ∧
    ∃ d : T.dual.rank = 1, u T d 0 = 0 ∧
      Positive T d ∧ SquareUnit c p s T d ∧ TensorFormula t T d ∧ Evaluation t T d ∧
      ∃ add : Preadditive CentralSpec.Periodic.Cat, letI := add
      ∃ (K : CentralSpec.Periodic.Connective) (U : CentralSpec.Periodic.Inversion K)
        (cl : CentralSpec.Periodic.Classes) (W : Bridge U)
        (D : CentralSpec.Periodic.Period)
        (v : L.obj U.Z ≅ D.R.functor.obj (L.obj U.Z))
        (E : IsoFamily U.Z) (R : Stages U.Z),
        U.f = K.b ∧ CentralSpec.Periodic.Laurent U cl 1 ∧ Normalized W D v R ∧
        Links c E R ∧ Infinite E c T d ∧ ProductComparison E c t T d ∧ ReducedOrientation E c s T d ∧
        ∃ e r w a, Graded e r w t ∧ GradedComparison.Operations R E p s a m e r w

def result : Prop :=
  TensorSpec.tensorLaw ∧ OrdinaryLawSpec.specialization ∧ ku ∧ computations
end IndexGeometry.TOP05.LawSpec
