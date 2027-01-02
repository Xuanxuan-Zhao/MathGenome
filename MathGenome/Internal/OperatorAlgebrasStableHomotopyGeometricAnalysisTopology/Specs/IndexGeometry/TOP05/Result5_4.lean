import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Symbol

noncomputable section
open IndexGeometry.GEO12
open scoped OnePoint
namespace IndexGeometry.TOP05.TopIndexSpec
open IndexNormalSpec DirectImageSpec SymbolSpec ThomIsoSpec
set_option maxHeartbeats 1600000

abbrev Coordinates := ∀ n, Kc (Ambient n) ≃+ ℤ

/-- Start at rank and take one positive complex Bott factor at each step. -/
def Positive (b : Coordinates) : Prop :=
  (∀ x, b 0 x = BundleKSpec.rankAt ℂ (↑(0 : Ambient 0) : OnePoint (Ambient 0)) x.val) ∧
  ∀ n, ∃ a, (∀ B, BottProduct B n 1 a) ∧ ∀ x, b (n+1) (a x) = b n x

def mirror {A : Type} [AddCommGroup A] (x : A × A) := (x.1,-x.2)

def Pulls {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (f : X → X) (a : Kc X ≃+ Kc X) : Prop :=
  ∃ d : X ≃ₜ X, ∃ p, (∀ x, d x = f x) ∧
    BundleGroup.Pulls ⟨d.onePointCongr,d.onePointCongr.continuous⟩ p ∧
    ∀ x, (a x).val = p x.val

variable {M : Manifold} [T2Space (CoT M)] [LocallyCompactSpace (CoT M)]

def Symbols (k : KC M ≃+ KC M) (I : KC M →+ ℤ) : Prop :=
  ∀ {E F : SmoothBundle M ℂ} {m : ℕ} (P : DifferentialOperator E F m), P.Elliptic →
    ∃ z : KC M, k z = z ∧ I (k z) = I z ∧
      ∀ {V W : PlaneBundle ℂ M} (h : Forget.Underlying E V) (l : Forget.Underlying F W),
        ∀ D w, Realizes P h l D w ↔ w = z

/-- Use the very same disk in reflected coordinates. Its complex frame
then parametrizes the conjugate normal, and its tube is reflected as well. -/
def Computation (b : Coordinates) (k : KC M ≃+ KC M) (I : KC M →+ ℤ)
    {n : ℕ} (i : M → V n) (C : TM M → EndV n) (T : Tube i C)
    (h : RiemannianMetric M) (B : Theory) : Prop :=
  ∃ (d : TM M ≃ₜ CoT M) (u : KC M ≃+ KU T.P 0)
    (a c : KU (relative T.A) 0 →+ Kc (Ambient n)) (r : Kc (Ambient n) ≃+ Kc (Ambient n)),
    (∀ z, (d z).proj = z.1 ∧ d z = ⟨z.1,(h.g z.1 z.2).toContinuousLinearMap⟩) ∧
    Reads T.P (T.j ∘ d.symm) u ∧
    Reads T.P (T.j ∘ d.symm ∘ flip) (k.trans u) ∧
    (∀ z, di i (d.symm (flip (d z))) = mirror (di i z)) ∧
    (∀ z v, mirror (shear i C z (T.L z (Complex.I • v))) =
      -rot (mirror (shear i C z (T.L z v)))) ∧
    ExtendsByZero (relative T.A) T.k a ∧
    ExtendsByZero (relative T.A) (mirror ∘ T.k) c ∧
    Pulls mirror r ∧ (∀ y, c y = r (a y)) ∧
    ∀ x, I x = b n (a (thom T.A B.e B.r B.m 0 (u x))) ∧
      (r.symm.trans (b n)) (c (thom T.A B.e B.r B.m 0 (u (k x)))) = I (k x)

def result : Prop :=
  SymbolSpec.construction ∧ SymbolSpec.assembly ∧ properEmbedding ∧ splittingExists ∧
  identification ∧ bundleIdentification ∧ independent ∧ metrics ∧
  Nonempty Theory ∧ Tubes ∧ ∃ b : Coordinates, Positive b ∧
    ∀ M : Manifold, Closed M →
      Nonempty (RiemannianMetric M) ∧ (∃ n, ∃ i : M → V n, Embedded i) ∧
      ∃ (_ : T2Space (CoT M)) (_ : LocallyCompactSpace (CoT M))
        (k : KC M ≃+ KC M) (I : KC M →+ ℤ),
        Pulls flip k ∧ Symbols k I ∧
        ∀ {n : ℕ} (i : M → V n), Embedded i → ∀ C, Splitting i C →
          ∀ T h B, Computation b k I i C T h B

end IndexGeometry.TOP05.TopIndexSpec
