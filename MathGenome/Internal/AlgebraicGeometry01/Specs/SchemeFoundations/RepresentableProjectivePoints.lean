import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.RepresentableProjectivePoints

open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.ProjTwistingLine

noncomputable section

/-- An invertible sheaf with an ordered family of generating global sections. -/
structure Tuple (X : Scheme.{u}) (n : ℕ) where
  line : LineBundle X
  sectionAt : Fin (n + 1) → Γ(line.val, ⊤)
  generates : Generates line.val (fun i : ULift.{u} (Fin (n + 1)) => sectionAt i.down)

/-- The isomorphism must preserve each named section. -/
def Tuple.Isomorphic {X : Scheme.{u}} {n : ℕ} (a b : Tuple X n) : Prop :=
  ∃ e : a.line.val ≅ b.line.val, ∀ i, e.hom.app ⊤ (a.sectionAt i) = b.sectionAt i

def tupleSetoid (X : Scheme.{u}) (n : ℕ) : Setoid (Tuple X n) where
  r := Tuple.Isomorphic
  iseqv := {
    refl := fun a => ⟨Iso.refl _, fun _ => rfl⟩
    symm := by
      rintro a b ⟨e, he⟩
      refine ⟨e.symm, fun i => ?_⟩
      rw [← he]
      exact congrArg (fun h : a.line.val ⟶ a.line.val => h.app ⊤ (a.sectionAt i)) e.hom_inv_id
    trans := by
      rintro a b c ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e ≪≫ f, fun i => (congrArg (f.hom.app ⊤) (he i)).trans (hf i)⟩ }

abbrev TupleClass (X : Scheme.{u}) (n : ℕ) := Quotient (tupleSetoid X n)

def Tuple.toClass {X : Scheme.{u}} {n : ℕ} (a : Tuple X n) : TupleClass X n :=
  Quotient.mk _ a

def pullSection {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} {V : Y.Opens}
    (s : Γ(M, V)) : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ V) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app V s

/-- Pullback uses the inverse image of the line bundle and of all its sections. -/
def IsPulledBack {X Y : Scheme.{u}} {n : ℕ} (f : X ⟶ Y) (a : Tuple Y n) (b : Tuple X n) : Prop :=
  ∃ e : (Scheme.Modules.pullback f).obj a.line.val ≅ b.line.val,
    ∀ i, e.hom.app ⊤ (pullSection f (a.sectionAt i)) = b.sectionAt i

abbrev P {S : Scheme.{u}} (n : ℕ) := projectiveSpace S n

abbrev polynomialAlgebra {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n) :=
  (Classical.choice C.pieces).algebra

def variableOn {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    (U : S.affineOpens) (i : Fin (n + 1)) : LocalDegreeOne (polynomialAlgebra C) U :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ i⟩

/-- The universal tuple is the twisting module with its actual degree-one
variable sections. The gluing comparison fixes the affine Proj charts. -/
def IsUniversal {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    (q : Tuple (P (S := S) n).left n) : Prop :=
  let B := polynomialAlgebra C
  ∃ (G : RelativeProj.Gluing B (RelativeProj.relativeProj S B))
    (_hG : gluingModel B = some G) (d : TwistingData G (twisting S B))
    (e : RelativeProj.relativeProj S B ≅ P (S := S) n),
    (∀ U : S.affineOpens, G.ι.app U ≫ e.hom.left = C.gluing.ι.app U) ∧
    ∃ a : (Scheme.Modules.pullback e.hom.left).obj q.line.val ≅ twisting S B,
      ∀ (U : S.affineOpens) (i : Fin (n + 1)),
        a.hom.app (pullbackOpen B U)
          (restrictModule le_top (pullSection e.hom.left (q.sectionAt i))) =
          d.sections U (variableOn C U i)

/-- On the ith chart, the kth coordinate is the coefficient of section k
in the frame given by section i. -/
def HasChartCoordinates {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    {T : Over S} (q : Tuple T.left n) (f : T ⟶ P (S := S) n) : Prop :=
  ∀ i, ∃ h : nonvanishing (q.sectionAt i) = f.left ⁻¹ᵁ C.opens i,
    ∀ k, let U := nonvanishing (q.sectionAt i)
      restrictModule (M := q.line.val) (show U ≤ ⊤ from le_top) (q.sectionAt k) =
        f.left.appLE (C.opens i) U h.le (C.coord i k) •
          restrictModule (show U ≤ ⊤ from le_top) (q.sectionAt i)

def UniversalTupleStatement : Prop :=
  ∀ (S : Scheme.{u}) (n : ℕ) (C : StandardCharts S n),
    ∃ q : Tuple (P (S := S) n).left n,
      IsUniversal C q ∧ HasChartCoordinates C q (𝟙 (P (S := S) n))

def PullbackStatement : Prop :=
  ∀ {X Y : Scheme.{u}} {n : ℕ} (f : X ⟶ Y) (q : Tuple Y n),
    ∃ p : Tuple X n, IsPulledBack f q p

def ChartMapStatement : Prop :=
  ∀ {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n) (T : Over S) (q : Tuple T.left n),
    ∃! f : T ⟶ P (S := S) n, HasChartCoordinates C q f

/-- The correspondence is natural on all test schemes over the base.
Naturality is expressed on representatives of the quotient. -/
def RepresentabilityStatement : Prop :=
  ∀ (S : Scheme.{u}) (n : ℕ) (C : StandardCharts S n),
    ∃ (q : Tuple (P (S := S) n).left n)
      (e : ∀ T : Over S, (T ⟶ P (S := S) n) ≃ TupleClass T.left n),
      IsUniversal C q ∧
      (∀ (T : Over S) (f : T ⟶ P (S := S) n) (p : Tuple T.left n),
        IsPulledBack f.left q p → e T f = p.toClass) ∧
      (∀ (T : Over S) (p : Tuple T.left n),
        HasChartCoordinates C p ((e T).symm p.toClass)) ∧
      (∀ {T T' : Over S} (g : T' ⟶ T) (f : T ⟶ P (S := S) n)
        (p : Tuple T.left n) (p' : Tuple T'.left n),
        e T f = p.toClass → IsPulledBack g.left p p' → e T' (g ≫ f) = p'.toClass)

end

end Specs.SchemeFoundations.RepresentableProjectivePoints
