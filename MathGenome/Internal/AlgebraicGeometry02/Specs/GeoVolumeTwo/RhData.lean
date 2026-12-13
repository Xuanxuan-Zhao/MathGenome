import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopGood
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace GeoVolumeTwo.RH
open Differential AnalyticD

abbrev LineD := Weyl 1
def z : LineD := coord 0
def partialZ : LineD := deriv 0
def E : LineD := z * partialZ

abbrev ModD := ModuleCat.{0} LineD
abbrev scalars (M : ModD) : Module ℂ M :=
  Module.compHom M (algebraMap ℂ LineD)
attribute [local instance] scalars

/-- The homogeneous annihilator of the order graded module. In one variable
every homogeneous symbol of degree n is p(z) ξ^n. -/
def symbolIdeal (M : ModD) (F : ℤ → Submodule ℂ M) :
    Ideal (Polynomial (Polynomial ℂ)) :=
  Ideal.span {q | ∃ (p : Polynomial ℂ) (n : ℕ),
    q = Polynomial.C p * Polynomial.X ^ n ∧
    ∀ k : ℤ, ∀ m ∈ F k,
      (p.eval₂ (algebraMap ℂ LineD) z * partialZ ^ n) • m ∈ F (k + n - 1)}

def Holonomic (M : ModD) : Prop :=
  letI : IsScalarTower ℂ LineD M := IsScalarTower.of_compHom ℂ LineD M
  Module.Finite LineD M ∧ (Subsingleton M ∨
    ∃ F : ℤ → Submodule ℂ M, WeylGood 1 .order M F ∧
      ringKrullDim (Polynomial (Polynomial ℂ) ⧸ symbolIdeal M F) = 1)

abbrev K := RatFunc ℂ
def Z : K := RatFunc.X
abbrev RationalSpace := ModuleCat.{0} K

/-- The Leibniz rule on the field generators determines the rule on C(z)
by addition, multiplication and inversion. -/
structure GenericConnection where
  V : RationalSpace
  finite : FiniteDimensional K V
  nabla : V →+ V
  constant : ∀ (a : ℂ) (v : V),
    nabla (algebraMap ℂ K a • v) = algebraMap ℂ K a • nabla v
  coordinate : ∀ v : V, nabla (Z • v) = v + Z • nabla v

/-- A full finite lattice in the generic fiber, written with generators. -/
def Lattice (C : GenericConnection) (R : Set K) (L : Set C.V) : Prop :=
  ∃ (n : ℕ) (b : Fin n → C.V), Submodule.span K (Set.range b) = ⊤ ∧
    ∀ v, v ∈ L ↔ ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ v = ∑ i, a i • b i

def LaurentRing : Set K := ↑(Algebra.adjoin ℂ ({Z, Z⁻¹} : Set K))

structure TorusConnection extends GenericConnection where
  sections : Set V
  bundle : Lattice toGenericConnection LaurentRing sections
  stable : ∀ v ∈ sections, nabla v ∈ sections

inductive EndPoint
  | zero
  | infinity

def parameter : EndPoint → K
  | .zero => Z
  | .infinity => Z⁻¹

/-- C[x] localized at (x), inside C(z). -/
def localDVR (e : EndPoint) : Set K :=
  {f | ∃ p q : Polynomial ℂ, q.eval 0 ≠ 0 ∧
    f = Polynomial.aeval (parameter e) p / Polynomial.aeval (parameter e) q}

def localEuler (C : GenericConnection) (e : EndPoint) (v : C.V) : C.V :=
  match e with
  | .zero => Z • C.nabla v
  | .infinity => -(Z • C.nabla v)

def LogLattice (C : GenericConnection) (e : EndPoint) (L : Set C.V) : Prop :=
  Lattice C (localDVR e) L ∧ ∀ v ∈ L, localEuler C e v ∈ L

def RegularSingular (C : GenericConnection) : Prop :=
  ∀ e : EndPoint, ∃ L, LogLattice C e L

/-- Localization in representatives. The kernel is precisely power torsion
and every section becomes an image after multiplying by a power of z. -/
def Restriction (M : ModD) (C : TorusConnection) : Prop :=
  ∃ f : M →+ C.V,
    (∀ (a : ℂ) m, f (algebraMap ℂ LineD a • m) = algebraMap ℂ K a • f m) ∧
    (∀ m, f (z • m) = Z • f m) ∧
    (∀ m, f (partialZ • m) = C.nabla (f m)) ∧
    (∀ m, f m ∈ C.sections) ∧
    (∀ m, f m = 0 ↔ ∃ n : ℕ, z ^ n • m = 0) ∧
    ∀ v ∈ C.sections, ∃ n : ℕ, Z ^ n • v ∈ Set.range f

def PointSupported (M : ModD) : Prop := ∀ m : M, ∃ n : ℕ, z ^ n • m = 0

def MinimalExtension (M : ModD) (C : TorusConnection) : Prop :=
  Restriction M C ∧
  (∀ N : Submodule LineD M, (∀ m ∈ N, ∃ n : ℕ, z ^ n • m = 0) → N = ⊥) ∧
  (∀ N : Submodule LineD M, (∀ m : M, ∃ n : ℕ, z ^ n • m ∈ N) → N = ⊤)

def SimpleFactor (M S : ModD) : Prop :=
  IsSimpleModule LineD S ∧
  ∃ N : Submodule LineD M, ∃ f : N →ₗ[LineD] S, Function.Surjective f

def RegularFactors (M : ModD) : Prop :=
  ∀ S : ModD, SimpleFactor M S → PointSupported S ∨
    ∃ C : TorusConnection, MinimalExtension S C ∧ RegularSingular C.toGenericConnection

def RegularHolonomic (M : ModD) : Prop :=
  Holonomic M ∧ (∃ C : TorusConnection, Restriction M C) ∧ RegularFactors M

abbrev RegularModules := ObjectProperty.FullSubcategory (C := ModD) RegularHolonomic

abbrev Line := TopCat.of ℂ
abbrev OpenLine := TopCat.of {x : ℂ // x ≠ 0}
abbrev Origin := TopCat.of {x : ℂ // x = 0}
def j : OpenLine ⟶ Line := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
def i : Origin ⟶ Line := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
def origin : Line := (0 : ℂ)
def base : OpenLine := ⟨1, one_ne_zero⟩

def positiveLoop : Path base base where
  toFun t := ⟨Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ)), Complex.exp_ne_zero _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  source' := by apply Subtype.ext; change Complex.exp (_ * ((0 : ℝ) : ℂ)) = 1; simp
  target' := by apply Subtype.ext; change Complex.exp (_ * ((1 : ℝ) : ℂ)) = 1; simp

abbrev Fiber (L : Sh OpenLine) (x : OpenLine) := ↥((stalk x).obj L)

/-- Continuation of germs along the counterclockwise loop, locally
represented by a single section on a neighborhood in the punctured line. -/
def Continued (L : Sh OpenLine) (u v : Fiber L base) : Prop :=
  ∃ s : ∀ t : unitInterval, Fiber L (positiveLoop t),
    (positiveLoop.source ▸ s 0 : Fiber L base) = u ∧
    (positiveLoop.target ▸ s 1 : Fiber L base) = v ∧
    ∀ t : unitInterval, ∃ U : Opens OpenLine, ∃ a : Sec L U,
      ∀ᶠ r in nhds t, ∃ h : positiveLoop r ∈ U,
        TopCat.Presheaf.germ (X := OpenLine) L.obj U (positiveLoop r) h a = s r

def PositiveMonodromy (L : Sh OpenLine) (T : Fiber L base ≃ₗ[ℂ] Fiber L base) : Prop :=
  LocalSystem L ∧ FiniteDimensional ℂ (Fiber L base) ∧
    ∀ u v, Continued L u v ↔ T u = v

abbrev LocalSystems := ObjectProperty.FullSubcategory (C := Sh OpenLine) LocalSystem
abbrev FiniteSpaces := ObjectProperty.FullSubcategory (C := Vec)
  (fun V => FiniteDimensional ℂ V)

abbrev H (P : D Line) (n : ℤ) := (DerivedCategory.homologyFunctor (Sh Line) n).obj P
abbrev HV (A : DV) (n : ℤ) := (DerivedCategory.homologyFunctor Vec n).obj A
abbrev openPull := TopCat.Sheaf.pullback Vec j

def Constructible (P : D Line) : Prop :=
  (∃ a b : ℤ, ∀ n : ℤ, n < a ∨ b < n → IsZero (H P n)) ∧
  ∀ n : ℤ, LocalSystem (openPull.obj (H P n)) ∧
    ∀ x : Line, FiniteDimensional ℂ ((stalk x).obj (H P n))

abbrev ConstructibleCategory :=
  ObjectProperty.FullSubcategory (C := D Line) Constructible

def OpenShift (P : D Line) (L : Sh OpenLine) : Prop :=
  LocalSystem L ∧ ∃ B : CochainComplex (Sh Line) ℤ,
    Nonempty (DerivedCategory.Q.obj B ≅ P) ∧
    Nonempty (DerivedCategory.Q.obj
      ((openPull.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≅
        (DerivedCategory.singleFunctor (Sh OpenLine) (-1)).obj L)

def Perverse (P : D Line) : Prop :=
  Constructible P ∧ (∃ L, OpenShift P L) ∧
  (∃ A : DV, HasStalk origin P A ∧
    (∀ n, FiniteDimensional ℂ (HV A n)) ∧ ∀ n, 0 < n → IsZero (HV A n)) ∧
  (∃ B : DV, HasCostalk origin P B ∧
    (∀ n, FiniteDimensional ℂ (HV B n)) ∧ ∀ n, n < 0 → IsZero (HV B n))

abbrev PerverseCategory := ObjectProperty.FullSubcategory (C := D Line) Perverse
end GeoVolumeTwo.RH

namespace Specs.GeoVolumeTwo.RhData
open _root_.GeoVolumeTwo.RH _root_.GeoVolumeTwo.AnalyticD
attribute [local instance] scalars

def LineDType := Type
def zType := LineD
def partialZType := LineD
def EType := LineD
def ModDType := Type 1
def symbolIdealType := (M : ModD) → (ℤ → Submodule ℂ M) → Ideal (Polynomial (Polynomial ℂ))
def HolonomicType := ModD → Prop
def KType := Type
def ZType := K
def GenericConnectionType := Type 1
def GenericConnectionValue := @GeoVolumeTwo.RH.GenericConnection
def LatticeType := (C : GenericConnection) → Set K → Set C.V → Prop
def LaurentRingType := Set K
def TorusConnectionType := Type 1
def TorusConnectionValue := @GeoVolumeTwo.RH.TorusConnection
def EndPointType := Type
def EndPointValue := @GeoVolumeTwo.RH.EndPoint
def parameterType := EndPoint → K
def localDVRType := EndPoint → Set K
def localEulerType := (C : GenericConnection) → EndPoint → C.V → C.V
def LogLatticeType := (C : GenericConnection) → EndPoint → Set C.V → Prop
def RegularSingularType := GenericConnection → Prop
def RestrictionType := ModD → TorusConnection → Prop
def PointSupportedType := ModD → Prop
def MinimalExtensionType := ModD → TorusConnection → Prop
def SimpleFactorType := ModD → ModD → Prop
def RegularFactorsType := ModD → Prop
def RegularHolonomicType := ModD → Prop
def RegularModulesType := Type 1
def LineType := TopCat.{0}
def OpenLineType := TopCat.{0}
def OriginType := TopCat.{0}
def jType := OpenLine ⟶ Line
def iType := Origin ⟶ Line
def originType := ↥Line
def baseType := ↥OpenLine
def positiveLoopType := Path base base
def FiberType := Sh OpenLine → OpenLine → Type
def ContinuedType := (L : Sh OpenLine) → Fiber L base → Fiber L base → Prop
def PositiveMonodromyType := (L : Sh OpenLine) → (Fiber L base ≃ₗ[ℂ] Fiber L base) → Prop
def LocalSystemsType := Type 1
def FiniteSpacesType := Type 1
def ConstructibleType := D Line → Prop
def ConstructibleCategoryType := Type 1
def OpenShiftType := D Line → Sh OpenLine → Prop
def PerverseType := D Line → Prop
def PerverseCategoryType := Type 1
end Specs.GeoVolumeTwo.RhData
