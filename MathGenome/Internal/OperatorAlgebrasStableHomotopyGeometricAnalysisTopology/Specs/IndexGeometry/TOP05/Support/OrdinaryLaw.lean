import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Coordinate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_4

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointTopology JointTopology.Bundles
namespace IndexGeometry.TOP05.OrdinaryLawSpec
open Cohomology OrientationSpec CoordinateSpec TensorSpec P202.Cellular
open IndexGeometry.TOP05.Multiplicative (RingData Test)
open LineSpaces LineClass Sequential ExactSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def Integral (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB ℤ)) (E : Theory.{0}) : Prop :=
  ∃ p : Preadditive StableHomotopyCategory.{0}, letI := p
    ∃ e : ∀ j X, E.H j X ≃+ (localizeSpectrum.obj (suspensionSpectrumOf (space X)) ⟶
      localizeSpectrum.obj (levelShift j (OrthogonalSpec.restrict (EMSpec.HSp h)))),
    ∀ j {X Y : CW.{0}} (f : BasedMap X.val Y.val) a,
      e j X (E.pull j f a) = induced f ≫ e j Y a

structure Comparison (E : Theory.{0}) where
  iso : ∀ X : CW.{0}, E.H 2 X ≃+ H ℤ 2 X.val
  natural : ∀ {X Y : CW.{0}} (f : BasedMap X.val Y.val) a,
    iso X (E.pull 2 f a) = pull f.hom (iso Y a)

variable (M : ProjectiveModel) (E : Theory.{0})
def Additive (x : E.H 2 (infiniteCW M)) (L : JointTopology.VBundle ℂ P) : Prop :=
  ∀ (V : ProductSpace 2) [CWStructure V.X] (m : C(V.X,P)), Tensor L V m →
    let u := fun f => E.pull 2 (X := whole V) (Y := infiniteCW M) (basedClass M V f) x
    u m = u (projection V 0) + u (projection V 1)

def SeriesLaw (R : RingData E M.zeroCW) (x : ComplexOrientation M E R.one)
    (L : JointTopology.VBundle ℂ P) : Prop :=
  ∀ (V : ProductSpace 2) [CWStructure V.X],
    Nonempty (Chart R x V) ∧
    ∀ (b : Test (pointCW M) (pointCW M) (pointCW M))
      (A : Type) [CommRing A] (C : Coefs R A b) (D : Chart R x V)
      (m : C(V.X,P)), Tensor L V m →
      expansion C D m x = (FormalGroup.𝔾ₐ (R := A)).toPowerSeries


open P202Specs.CupProduct (NaturalCohomologyRing HStar hPullback)
abbrev ptSpace := TopCat.of (PUnit : Type)
abbrev sphere := TopCat.of CP
abbrev toPoint (X : TopCat.{0}) : X ⟶ ptSpace :=
  TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
abbrev inc (X : TopCat.{0}) (n : ℕ) := DirectSum.of (P202Specs.CupProduct.H ℤ X) n

/-- In ordinary integral cohomology the coefficient ring is concentrated in
degree zero. Thus a homogeneous degree-two expansion has only two terms. -/
def linearSeries (r s : ℤ) : MvPowerSeries (Fin 2) ℤ :=
  MvPowerSeries.C r * MvPowerSeries.X 0 + MvPowerSeries.C s * MvPowerSeries.X 1

/-- Direct ordinary model. CP¹ is the oriented two-sphere. Double suspension
on point coefficients is external product with its positive generator,
written as a cup product on point × CP¹ = CP¹. -/
def OrdinaryCalculation (v : H ℤ 2 P) (L : JointTopology.VBundle ℂ P)
    (g : P202Specs.SingularChains.homology ℤ ℤ sphere 2) : Prop :=
  Nonempty (NaturalCohomologyRing.{0,0} ℤ) ∧
  (∀ k : ℕ, k ≠ 1 → Subsingleton (H ℤ (2 - 2*(k : ℤ)) ptSpace)) ∧
  ∀ μ : NaturalCohomologyRing.{0,0} ℤ,
  letI := (μ.ring ptSpace).gradedRing
  letI := (μ.ring sphere).gradedRing
  ∃ (u : ℤ ≃+ H ℤ 0 ptSpace) (σ : H ℤ 0 ptSpace ≃+ H ℤ 2 CP),
    (∀ n, inc ptSpace 0 (u n) = (n : HStar ℤ ptSpace)) ∧
    (∀ n, eval (σ (u n)) g = n) ∧
    (∀ z : H ℤ 2 CP, eval z g = 1 → ∀ b,
      inc sphere 2 (σ b) = inc sphere 0 (hPullback ℤ (toPoint sphere) 0 b) * inc sphere 2 z) ∧
    res ℂ ℤ 2 v = σ (u 1) ∧
    ∀ (V : ProductSpace 2) [CWStructure V.X] (m : C(V.X,P)), Tensor L V m →
      letI := (μ.ring V.X).gradedRing
      let term := fun (n : ℤ) (i : Fin 2) =>
        inc V.X 0 (hPullback ℤ (toPoint V.X) 0 (u n)) *
          inc V.X 2 (pull (projection V i) v)
      ∀ F : MvPowerSeries (Fin 2) ℤ,
        (∃ r s, F = linearSeries r s ∧ inc V.X 2 (pull m v) = term r 0 + term s 1) ↔
          F = (FormalGroup.𝔾ₐ (R := ℤ)).toPowerSeries

def specialization : Prop :=
  ∃ h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB ℤ),
  (∃ p, EMSpec.represents h h (fun a b : ℤ => a*b) p) ∧
  (∃ E, Integral h E) ∧
  ∃ (a : H ℤ 2 P) (c : Classifier ℂ ℤ 2), Classifies a c ∧ AdditiveLaws c ∧
  ∃ g, fundamental g ∧ eval (res ℂ ℤ 2 (-a)) g = 1 ∧
  ∃ T : JointTopology.VBundle ℂ P, Taut T ∧ T.rank = 1 ∧ LineSpec.Universal T.dual ∧
  ∃ d : T.dual.rank = 1, (∀ [CWStructure P], c T.dual d = -a) ∧
  (∀ (V : ProductSpace 2) [CWStructure V.X], (∃ m, Tensor T.dual V m) ∧
    ∀ m, Tensor T.dual V m → pull m (-a) =
      pull (projection V 0) (-a) + pull (projection V 1) (-a)) ∧
  OrdinaryCalculation (-a) T.dual g ∧
  ∀ (M : ProjectiveModel) (E : Theory.{0}), Integral h E →
    (∃ (e : Comparison E) (u : ℤ ≃+ E.H 0 (pointCW M))
       (x : ComplexOrientation M E (u 1)), e.iso _ x.val = -a ∧ Additive M E x.val T.dual) ∧
    ∀ (R : RingData E M.zeroCW), FinitePowersSpec.CommutativeProducts (M := M) R →
      ∃ (e : Comparison E) (x : ComplexOrientation M E R.one),
        e.iso _ x.val = -a ∧ Additive M E x.val T.dual ∧ SeriesLaw M E R x T.dual

def result : Prop :=
  ∃ h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB ℤ),
  (∃ p, EMSpec.represents h h (fun a b : ℤ => a*b) p) ∧
  (∃ E, Integral h E) ∧
  ∃ (a : H ℤ 2 P) (c : Classifier ℂ ℤ 2), Classifies a c ∧ AdditiveLaws c ∧
  ∃ g, fundamental g ∧ eval (res ℂ ℤ 2 (-a)) g = 1 ∧
  ∃ T : JointTopology.VBundle ℂ P, Taut T ∧ T.rank = 1 ∧ LineSpec.Universal T.dual ∧
  ∃ d : T.dual.rank = 1, (∀ [CWStructure P], c T.dual d = -a) ∧
  (∀ (V : ProductSpace 2) [CWStructure V.X], (∃ m, Tensor T.dual V m) ∧
    ∀ m, Tensor T.dual V m → pull m (-a) =
      pull (projection V 0) (-a) + pull (projection V 1) (-a)) ∧
  ∀ (M : ProjectiveModel) (E : Theory.{0}), Integral h E →
    (∃ (e : Comparison E) (u : ℤ ≃+ E.H 0 (pointCW M))
       (x : ComplexOrientation M E (u 1)), e.iso _ x.val = -a ∧ Additive M E x.val T.dual) ∧
    ∀ (R : RingData E M.zeroCW), FinitePowersSpec.CommutativeProducts (M := M) R →
      ∃ (e : Comparison E) (x : ComplexOrientation M E R.one),
        e.iso _ x.val = -a ∧ Additive M E x.val T.dual ∧ SeriesLaw M E R x T.dual

end IndexGeometry.TOP05.OrdinaryLawSpec
