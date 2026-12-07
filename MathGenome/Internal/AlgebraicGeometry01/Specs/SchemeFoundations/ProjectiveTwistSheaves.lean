import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ProjectiveTwistSheaves

open RelativeProjectiveSpace
open ProjTwistingLine (TwistingData twisting standardOpen standardOpen_le chartRatio
  restrictRing restrictModule)
open _root_.SchemeFoundations.LineBundleSpecs
open _root_.LinearAlgebraicGroups.Cohomology

noncomputable section

abbrev Pieces (A : CommRingCat.{u}) (n : ℕ) :=
  Nonempty (PolynomialPieces (Spec A) n)

abbrev polynomialAlgebra {A : CommRingCat.{u}} {n : ℕ} (p : Pieces A n) :=
  (Classical.choice p).algebra

abbrev Model {A : CommRingCat.{u}} {n : ℕ} (p : Pieces A n) :=
  RelativeProj.relativeProj (Spec A) (polynomialAlgebra p)

abbrev P {A : CommRingCat.{u}} {n : ℕ} (p : Pieces A n) := (Model p).left

theorem model_eq (A : CommRingCat.{u}) (n : ℕ) (p : Pieces A n) :
    projectiveSpace (Spec A) n = Model p := dite_eq_left p

/-- The signed powers of the P07 sheaf on the polynomial relative Proj. -/
def modelTwist {A : CommRingCat.{u}} {n : ℕ} (p : Pieces A n) (d : ℤ) : (P p).Modules :=
  intPower (twisting (Spec A) (polynomialAlgebra p)) d

def TwistType := ∀ (A : CommRingCat.{u}) (n : ℕ), ℤ →
  (projectiveSpace (Spec A) n).left.Modules

/-- The signed power, transported to the fixed P06 projective space. -/
def twist : TwistType.{u} := by
  classical
  exact fun A n d => if p : Pieces A n then
    cast (congrArg (fun T : Over (Spec A) => T.left.Modules) (model_eq A n p).symm)
      (modelTwist p d)
  else unit _

def EmbeddedTwistType := ∀ {A : CommRingCat.{u}} {n : ℕ} {X : Scheme.{u}}
  (i : X ⟶ (projectiveSpace (Spec A) n).left) [IsClosedImmersion i], X.Modules → ℤ → X.Modules

def embeddedTwist : EmbeddedTwistType.{u} := fun {A n _X} i _ F d =>
  tensor F ((Scheme.Modules.pullback i).obj (twist A n d))

abbrev topAffine (A : CommRingCat.{u}) : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top _⟩

abbrev Gluing {A : CommRingCat.{u}} {n : ℕ} (p : Pieces A n) :=
  RelativeProj.Gluing (polynomialAlgebra p) (Model p)

abbrev coord {A : CommRingCat.{u}} {n : ℕ} (p : Pieces A n) (i : Fin (n + 1)) :
    (polynomialAlgebra p).grading (topAffine A).1 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _⟩

def chart {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n} (G : Gluing p)
    (s : Finset (Fin (n + 1))) : (P p).Opens :=
  letI := (polynomialAlgebra p).graded (topAffine A).1
  G.ι.app (topAffine A) ''ᵁ Proj.basicOpen ((polynomialAlgebra p).grading (topAffine A).1)
    (ArithmeticProjectiveFiniteness.chartProduct Γ(Spec A, ⊤) s)

theorem singleton_chart {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n} (G : Gluing p)
    (i : Fin (n + 1)) : chart G {i} = standardOpen G (topAffine A) (coord p i) := by
  let := (polynomialAlgebra p).graded (topAffine A).1
  simp only [chart, standardOpen, ArithmeticProjectiveFiniteness.chartProduct, Finset.prod_singleton]

def frameOne {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n} {G : Gluing p}
    (D : TwistingData G (twisting (Spec A) (polynomialAlgebra p))) (i : Fin (n + 1)) :
    Γ(twisting (Spec A) (polynomialAlgebra p), chart G {i}) :=
  restrictModule ((singleton_chart G i).le.trans (standardOpen_le G _ (coord p i)))
    (D.sections (topAffine A) (coord p i))

def tensorFrame {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} (s : Γ(M, U)) :
    (k : ℕ) → Γ(tensorPower M k, U)
  | 0 => (1 : Γ(X, U))
  | k + 1 => tensorSection _ _ U (tensorFrame s k) s

def signedFrame {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (s : Γ(M, U)) (sdual : Γ(dual M, U)) : (d : ℤ) → Γ(intPower M d, U)
  | .ofNat k => tensorFrame s k
  | .negSucc k => tensorFrame sdual (k + 1)

abbrev RingOn (A : CommRingCat.{u}) {n : ℕ} (s : Finset (Fin (n + 1))) :=
  ArithmeticProjectiveFiniteness.laurentChartRing A s

abbrev ModuleOn (A : CommRingCat.{u}) {n : ℕ} (s : Finset (Fin (n + 1))) (d : ℤ) :=
  ArithmeticProjectiveFiniteness.laurentChartModule A s d

/-- The chart rings are the degree-zero homogeneous localizations, written in Laurent coordinates. -/
structure ChartCoordinates {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n} (G : Gluing p) where
  compare : (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).left ≅ P p
  over_base : compare.hom ≫ (Model p).hom =
    (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).hom
  preimage (s : Finset (Fin (n + 1))) :
    compare.hom ⁻¹ᵁ chart G s = ArithmeticProjectiveFiniteness.standardOpen A n s
  antitone : Antitone (chart G)
  cover : (⨆ i : Fin (n + 1), chart G {i}) = ⊤
  ringEquiv {s : Finset (Fin (n + 1))} (hs : s.Nonempty) :
    Γ(P p, chart G s) ≃+* RingOn A s
  ringEquiv_apply {s : Finset (Fin (n + 1))} (hs : s.Nonempty) (r : Γ(P p, chart G s)) :
    ringEquiv hs r = ArithmeticProjectiveFiniteness.projectiveChartRingEquiv A n hs
      (compare.hom.appLE _ _ (preimage s).ge r)
  ratio (i j : Fin (n + 1)) :
    ringEquiv (Finset.singleton_nonempty i)
      (restrictRing (singleton_chart G i).le (chartRatio G (topAffine A) (coord p i) (coord p j))) =
      ArithmeticProjectiveFiniteness.coordinateRatio j i (Finset.mem_singleton_self i)
  restrict {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) (hs : s.Nonempty)
      (r : Γ(P p, chart G s)) :
    ringEquiv (hs.mono hst) (restrictRing (antitone hst) r) =
      ArithmeticProjectiveFiniteness.laurentChartRestrict hst (ringEquiv hs r)

/-- A linear equivalence relative to a specified change of scalar rings. -/
structure ChartLinearEquiv {R T : Type u} [CommRing R] [CommRing T] (r : R ≃+* T)
    (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module T N] where
  toLinearMap : M →ₛₗ[r.toRingHom] N
  bijective : Function.Bijective toLinearMap

/-- The actual signed powers, trivialized on all nonempty standard intersections. -/
structure TwistCoordinates {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n}
    {G : Gluing p} (C : ChartCoordinates G)
    (D : TwistingData G (twisting (Spec A) (polynomialAlgebra p))) where
  dualMap (i : Fin (n + 1)) :
    HomOn (twisting (Spec A) (polynomialAlgebra p)) (unit (P p)) (chart G {i})
  dualMap_value (i : Fin (n + 1)) :
    (dualMap i).val.apply (Over.mk (𝟙 (chart G {i}))) (frameOne D i) = (1 : Γ(P p, chart G {i}))
  sections (d : ℤ) {s : Finset (Fin (n + 1))} (hs : s.Nonempty) :
    ChartLinearEquiv (C.ringEquiv hs) (Γ(modelTwist p d, chart G s)) (ModuleOn A s d)
  isFrame (i : Fin (n + 1)) (d : ℤ) :
    IsIso (sectionMap
      (signedFrame (frameOne D i) ((homToSheaf _ _).app (op (chart G {i})) (dualMap i)) d))
  frame (d : ℤ) {s : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∈ s) :
    (sections d ⟨i, hi⟩).toLinearMap (restrictModule (C.antitone (Finset.singleton_subset_iff.mpr hi))
      (signedFrame (frameOne D i) ((homToSheaf _ _).app (op (chart G {i})) (dualMap i)) d)) =
        ArithmeticProjectiveFiniteness.twistGenerator hi d
  restrict (d : ℤ) {s t : Finset (Fin (n + 1))} (hst : s ⊆ t) (hs : s.Nonempty)
      (m : Γ(modelTwist p d, chart G s)) :
    (sections d (hs.mono hst)).toLinearMap (restrictModule (C.antitone hst) m) =
      (ArithmeticProjectiveFiniteness.ChartModules.twist (A := A) d).res hst ((sections d hs).toLinearMap m)
  mulIso (d e : ℤ) :
    tensor (modelTwist p d) (modelTwist p e) ≅ modelTwist p (d + e)
  mul (d e : ℤ) {s : Finset (Fin (n + 1))} (hs : s.Nonempty)
      (x : Γ(modelTwist p d, chart G s)) (y : Γ(modelTwist p e, chart G s)) :
    (((sections (d + e) hs).toLinearMap ((mulIso d e).hom.app (chart G s)
      (tensorSection _ _ _ x y))) : ArithmeticProjectiveFiniteness.LaurentPolynomial A (Fin (n + 1))) =
      ((sections d hs).toLinearMap x).val * ((sections e hs).toLinearMap y).val

def TwistStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ) (p : Pieces A n),
    (∀ d : ℤ, IsLineBundle (modelTwist p d)) ∧
    ∃ (G : Gluing p) (_ : ProjTwistingLine.gluingModel (polynomialAlgebra p) = some G)
      (D : TwistingData G (twisting (Spec A) (polynomialAlgebra p))) (C : ChartCoordinates G),
      Nonempty (TwistCoordinates C D)

def LocalizationStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ) (d : ℤ),
    (ArithmeticProjectiveFiniteness.ChartModules.twist (A := A) (I := Fin (n + 1)) d).IsLocalizing

def DimensionZeroStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (p : Pieces A 0) (G : Gluing p),
    chart G ({0} : Finset (Fin 1)) = ⊤ ∧
    ∃ e : RingOn A ({0} : Finset (Fin 1)) ≃+* A,
      (∀ a : A, e (algebraMap A _ a) = a) ∧
      ∀ (C : ChartCoordinates G)
        (D : TwistingData G (twisting (Spec A) (polynomialAlgebra p)))
        (T : TwistCoordinates C D) (d : ℤ),
        ∃ f : ChartLinearEquiv ((C.ringEquiv (Finset.singleton_nonempty 0)).trans e)
            (Γ(modelTwist p d, chart G {0})) A,
          f.toLinearMap (signedFrame (frameOne D 0)
            ((homToSheaf _ _).app (op (chart G {0})) (T.dualMap 0)) d) = 1

end

end Specs.SchemeFoundations.ProjectiveTwistSheaves
