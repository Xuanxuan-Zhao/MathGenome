import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SectionDenominators
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.LocalizedModule.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open scoped AlgebraicGeometry DirectSum
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

noncomputable section

universe u

namespace Specs.SchemeFoundations.FiniteTwistPresentations

variable {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n}

abbrev Polynomial (A : CommRingCat.{u}) (n : ℕ) := MvPolynomial (Index n) A

def integerExponent (n : ℕ) : ((Index n) →₀ ℕ) →+ ((Index n) → ℤ) where
  toFun a i := a i
  map_zero' := rfl
  map_add' a b := by ext i; simp

def polynomialLaurent (A : CommRingCat.{u}) (n : ℕ) :
    Polynomial A n →ₐ[A] LaurentPolynomial A (Index n) :=
  AddMonoidAlgebra.mapDomainAlgHom A A (integerExponent n)

def Homogeneous (d : ℤ) (f : Polynomial A n) : Prop :=
  ∀ e, f.coeff e ≠ 0 → ∑ i, integerExponent n e i = d

abbrev TwistSum {m : ℕ} (p : Pieces A n) (a : Fin m → ℤ) :=
  ⨁ fun i => modelTwist p (a i)

/-- The base case uses ordinary free sheaves, since the projective zero-space is affine. -/
def SurjectionStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (n : ℕ),
    ∃ M : ProjectiveComparison A n,
      ∀ F : (P M.p).Modules, CoherentModules.IsCoherent F →
        ∃ (m : ℕ) (a : Fin m → ℤ) (q : TwistSum M.p a ⟶ F),
          Epi q ∧ CoherentModules.IsCoherent (kernel q) ∧ (n = 0 → ∀ i, a i = 0)

/-- A polynomial matrix from the free generators of degrees `-b j` to those of degrees `-a i`. -/
structure PolynomialMatrix (A : CommRingCat.{u}) (n : ℕ) {m r : ℕ}
    (a : Fin m → ℤ) (b : Fin r → ℤ) where
  entry : Fin m → Fin r → Polynomial A n
  homogeneous (i j) : Homogeneous (a i - b j) (entry i j)

variable {m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ}

def PolynomialMatrix.linear (B : PolynomialMatrix A n a b) :
    (Fin r → Polynomial A n) →ₗ[Polynomial A n] (Fin m → Polynomial A n) where
  toFun x i := ∑ j, B.entry i j * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

abbrev PolynomialMatrix.Cokernel (B : PolynomialMatrix A n a b) :=
  (Fin m → Polynomial A n) ⧸ LinearMap.range B.linear

def freeDegree (a : Fin m → ℤ) (d : ℤ) : AddSubgroup (Fin m → Polynomial A n) where
  carrier := {x | ∀ i, Homogeneous (d + a i) (x i)}
  zero_mem' := by intro i e h; exact (h (by simp)).elim
  add_mem' := by
    intro x y hx hy i e h
    by_contra hn
    have hx' : (x i).coeff e = 0 := by by_contra hc; exact hn (hx i e hc)
    have hy' : (y i).coeff e = 0 := by by_contra hc; exact hn (hy i e hc)
    exact h (by simp [hx', hy'])
  neg_mem' := by
    intro x hx i e h
    exact hx i e (by intro hc; exact h (by simp [hc]))

def PolynomialMatrix.degree (B : PolynomialMatrix A n a b) (d : ℤ) :
    AddSubgroup B.Cokernel :=
  (freeDegree a d).map (LinearMap.range B.linear).mkQ.toAddMonoidHom

def PolynomialMatrix.IsGraded (B : PolynomialMatrix A n a b) : Prop :=
  (∀ d x, x ∈ freeDegree b d → B.linear x ∈ freeDegree a d) ∧
  DirectSum.IsInternal (fun d => B.degree d) ∧
  ∀ (v : Polynomial A n) (e d : ℤ) (x : B.Cokernel),
    Homogeneous e v → x ∈ B.degree d → v • x ∈ B.degree (e + d)

abbrev ChartFree {n : ℕ} (A : CommRingCat.{u}) (s : Finset (Index n)) (a : Fin m → ℤ) :=
  ∀ i, ModuleOn A s (a i)

abbrev ChartLocalization (B : PolynomialMatrix A n a b) (s : Finset (Index n)) :=
  LocalizedModule (Submonoid.powers (chartProduct A s)) B.Cokernel

abbrev denominator (A : CommRingCat.{u}) (s : Finset (Index n)) (k : ℕ) :
    Submonoid.powers (chartProduct A s) := ⟨chartProduct A s ^ k, ⟨k, rfl⟩⟩

abbrev moduleQuotient {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]
    (N : Submodule R E) := E ⧸ N

/-- The chart cokernels and their identification with fractions in the graded cokernel.
The local free summands use the Laurent realization of the degree-zero localized shifts. -/
structure LocalizedPresentation (B : PolynomialMatrix A n a b) where
  matrix (s : Finset (Index n)) : ChartFree A s b →ₗ[RingOn A s] ChartFree A s a
  matrix_apply (s : Finset (Index n)) (x : ChartFree A s b) (i : Fin m) :
    ((matrix s x i).val : LaurentPolynomial A (Index n)) =
      ∑ j, polynomialLaurent A n (B.entry i j) * (x j).val
  fractionMap (s : Finset (Index n)) :
    (moduleQuotient (R := RingOn A s) (E := ChartFree A s a) (LinearMap.range (matrix s))) →+ ChartLocalization B s
  fractionMap_injective (s : Finset (Index n)) : Function.Injective (fractionMap s)
  fractionMap_range (s : Finset (Index n)) (z : ChartLocalization B s) :
    z ∈ (fractionMap s).range ↔
      ∃ k : ℕ, ∃ x ∈ B.degree ((k : ℤ) * s.card),
        z = LocalizedModule.mk x (denominator A s k)
  fractionMap_apply (s : Finset (Index n)) (x : ChartFree A s a) (k : ℕ)
      (y : Fin m → Polynomial A n)
      (h : ∀ i, polynomialLaurent A n (y i) =
        polynomialLaurent A n (chartProduct A s ^ k) * (x i).val) :
    fractionMap s (Submodule.Quotient.mk x) =
      LocalizedModule.mk (Submodule.Quotient.mk y : B.Cokernel) (denominator A s k)

/-- The actual section with polynomial coefficients in the degree-zero cohomology basis. -/
def RepresentsPolynomial (M : ProjectiveComparison A n) (d : ℤ)
    (f : Polynomial A n) (v : GlobalSections M.p d) : Prop :=
  (∀ e : Lower n d, (M.lower d (sectionUnit M.p d v)) e =
    f.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e.val.val i).toNat))) ∧
  ∀ (s : Finset (Index n)) (hs : s.Nonempty),
    ((M.T.sections d hs).toLinearMap (restrictModule le_top v)).val = polynomialLaurent A n f

set_option maxHeartbeats 800000 in
/-- The chart modules describe the sheaf with the actual quotient maps and restrictions. -/
structure Presentation (M : ProjectiveComparison A n) (F : (P M.p).Modules) where
  generators : ℕ
  relations : ℕ
  a : Fin generators → ℤ
  b : Fin relations → ℤ
  zero_degrees : n = 0 → (∀ i, a i = 0) ∧ (∀ j, b j = 0)
  q : TwistSum M.p a ⟶ F
  relationMap : TwistSum M.p b ⟶ TwistSum M.p a
  zero : relationMap ≫ q = 0
  cokernel : IsColimit (CokernelCofork.ofπ q zero)
  B : PolynomialMatrix A n a b
  graded : B.IsGraded
  finite : Module.Finite (Polynomial A n) B.Cokernel
  entrySection (i : Fin generators) (j : Fin relations) : GlobalSections M.p (a i - b j)
  entry_polynomial (i j) : RepresentsPolynomial M (a i - b j) (B.entry i j) (entrySection i j)
  entry_map (i j) :
    biproduct.ι (fun j => modelTwist M.p (b j)) j ≫ relationMap ≫
        biproduct.π (fun i => modelTwist M.p (a i)) i =
      multiplyBySection M.T (entrySection i j) ≫
        eqToHom (congrArg (modelTwist M.p) (sub_add_cancel (a i) (b j)))
  localized : LocalizedPresentation B
  sections {s : Finset (Index n)} (hs : s.Nonempty) :
    ChartLinearEquiv (M.C.ringEquiv hs) (Γ(F, chart M.G s))
      (moduleQuotient (R := RingOn A s) (E := ChartFree A s a) (LinearMap.range (localized.matrix s)))
  quotient_on_chart {s : Finset (Index n)} (hs : s.Nonempty)
      (x : Γ(TwistSum M.p a, chart M.G s)) :
    (sections hs).toLinearMap (q.app (chart M.G s) x) =
      Submodule.Quotient.mk (fun i => (M.T.sections (a i) hs).toLinearMap
        ((biproduct.π (fun i => modelTwist M.p (a i)) i).app (chart M.G s) x))
  restrict_on_chart {s t : Finset (Index n)} (h : s ⊆ t) (hs : s.Nonempty)
      (x : Γ(F, chart M.G s)) (y : ChartFree A s a)
      (hy : (sections hs).toLinearMap x = Submodule.Quotient.mk y) :
    (sections (hs.mono h)).toLinearMap (restrictModule (M.C.antitone h) x) =
      Submodule.Quotient.mk (fun i => ⟨(y i).val, laurentChartAllowed_mono h (y i).property⟩)

def PresentationStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (n : ℕ),
    ∃ M : ProjectiveComparison A n,
      ∀ F : (P M.p).Modules, CoherentModules.IsCoherent F → Nonempty (Presentation M F)

end Specs.SchemeFoundations.FiniteTwistPresentations
