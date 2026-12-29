import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Sites.Abelian
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Compactness.LocallyFinite

noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter
open scoped ContDiff Topology
universe u
namespace JointExpansions.AN19.FormsSpec
open SheafSpec

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (V : Type u) [AddCommGroup V] [Module ℂ V]

abbrev Space := TopCat.of E
abbrev VS := VectorSheaf (Space E)
abbrev Ix := Module.Free.ChooseBasisIndex ℂ V
abbrev Alt (k : ℕ) := E [⋀^Fin k]→L[ℝ] ℂ
abbrev Raw (k : ℕ) := Ix V → E → Alt E k

variable {E V}

def admissible {k : ℕ} (U : Opens E) (a : Raw E V k) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (a i) U) ∧
  ∀ x ∈ U, ∃ s : Set (Ix V), s.Finite ∧
    ∀ᶠ y in 𝓝 x, ∀ i ∉ s, a i y = 0

abbrev Sec (F : VS E) (U : Opens E) := ↥(F.obj.obj (op U))

local instance vecFiltered : Limits.PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (Limits.PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))

def vanishes (F : VS E) (U : Opens E) : Prop :=
  ∀ (I : InjectiveResolution F) (k : ℕ) (a : Sec (I.cocomplex.X (k+1)) U),
    ((I.cocomplex.d (k+1) (k+2)).hom.app (op U)) a = 0 →
    ∃ b : Sec (I.cocomplex.X k) U, ((I.cocomplex.d k (k+1)).hom.app (op U)) b = a

def contracts (U : Opens E) : Prop :=
  ∃ p ∈ U, ∃ H : ℝ × E → E, ContDiffOn ℝ ∞ H (Set.Icc 0 1 ×ˢ (U : Set E)) ∧
    Set.MapsTo H (Set.Icc 0 1 ×ˢ (U : Set E)) U ∧
    ∀ x ∈ U, H (0,x) = p ∧ H (1,x) = x

variable (E V)

/-- Coordinate descriptions on all opens specify both sheaves up to isomorphism.
The representatives of sections are only constrained inside the given open. -/
structure Model where
  C : VS E
  Ω : ℕ → VS E
  d : ∀ k, Ω k ⟶ Ω (k+1)
  inc : C ⟶ Ω 0
  val : ∀ U : Opens E, Sec C U →ₗ[ℂ] (U → V)
  inj : ∀ U, Function.Injective (val U)
  image : ∀ U f, f ∈ Set.range (val U) ↔ IsLocallyConstant f
  res : ∀ {U W : Opens E} (h : W ≤ U) (a : Sec C U) (x : W),
    val W (C.obj.map (homOfLE h).op a) x = val U a ⟨x,h x.property⟩
  coeff : ∀ k (U : Opens E), Sec (Ω k) U →ₗ[ℂ] (Ix V → U → Alt E k)
  faithful : ∀ k U, Function.Injective (coeff k U)
  forms : ∀ k U f, f ∈ Set.range (coeff k U) ↔
    ∃ a : Raw E V k, admissible U a ∧ ∀ i (x : U), a i x = f i x
  restrict : ∀ k {U W : Opens E} (h : W ≤ U) (a : Sec (Ω k) U) i (x : W),
    coeff k W ((Ω k).obj.map (homOfLE h).op a) i x = coeff k U a i ⟨x,h x.property⟩
  deriv : ∀ k U (a : Sec (Ω k) U) (b : Raw E V k),
    (∀ i (x : U), b i x = coeff k U a i x) → ∀ i (x : U),
      coeff (k+1) U ((d k).hom.app (op U) a) i x = extDeriv (b i) x
  augment : ∀ U (a : Sec C U) i (x : U) (v : Fin 0 → E),
    coeff 0 U (inc.hom.app (op U) a) i x v =
      (Module.Free.chooseBasis ℂ V).repr (val U a x) i

variable {E V}

abbrev cohom {A B D : Type u} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup D] [Module ℂ D]
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] D) :=
  ↥(LinearMap.ker g) ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

def comparison (M : Model E V) (U : Opens E) : Prop :=
  ∀ (I : InjectiveResolution M.C) (k : ℕ),
    Nonempty (cohom ((M.d k).hom.app (op U)).hom ((M.d (k+1)).hom.app (op U)).hom ≃ₗ[ℂ]
      cohom ((I.cocomplex.d k (k+1)).hom.app (op U)).hom
        ((I.cocomplex.d (k+1) (k+2)).hom.app (op U)).hom)

def resolution (M : Model E V) : Prop :=
  Mono M.inc ∧ M.inc ≫ M.d 0 = 0 ∧ (∀ k, M.d k ≫ M.d (k+1) = 0) ∧
  (∀ (U : Opens E) (a : Sec (M.Ω 0) U),
    (M.d 0).hom.app (op U) a = 0 ↔ ∃ b, M.inc.hom.app (op U) b = a) ∧
  ∀ k (U : Opens E) (a : Sec (M.Ω (k+1)) U),
    (M.d (k+1)).hom.app (op U) a = 0 → ∀ x ∈ U,
      ∃ (W : Opens E) (h : W ≤ U), x ∈ W ∧ ∃ b,
        (M.d k).hom.app (op W) b = (M.Ω (k+1)).obj.map (homOfLE h).op a

def contractibleCalculation (M : Model E V) (U : Opens E) : Prop :=
  vanishes M.C U ∧ (∀ v : V, ∃! a : Sec M.C U, ∀ x, M.val U a x = v) ∧
  (∀ a : Sec M.C U, ∃ v, ∀ x, M.val U a x = v) ∧
  ∀ k (a : Sec (M.Ω (k+1)) U), (M.d (k+1)).hom.app (op U) a = 0 →
    ∃ b, (M.d k).hom.app (op U) b = a

def deRham : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Type u) [AddCommGroup V] [Module ℂ V],
    ∃ M : Model E V, resolution M ∧ ∀ U : Opens E,
      (∀ k, vanishes (M.Ω k) U) ∧ comparison M U ∧
      (contracts U → contractibleCalculation M U)

end JointExpansions.AN19.FormsSpec
