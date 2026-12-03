import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DualNumbers
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ModuleGZero
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.CategoryTheory.Simple
import Mathlib.RingTheory.FiniteLength

open CategoryTheory CategoryTheory.Limits MulOpposite

universe u v

namespace KTheoryFoundations.Specs.A08

noncomputable section

abbrev Dual := _root_.Specs.KTheoryFoundations.DualNumbers.ringValue

abbrev FiniteModules (k : Type u) [Field k] :=
  C02Modules.finiteModuleCategoryValue.{u, v} (Dual k)

variable (k : Type u) [Field k]

/-- The right action on the coefficient field is through the constant term. -/
def reduction : (Dual k)ᵐᵒᵖ →+* k :=
  (_root_.Specs.KTheoryFoundations.DualNumbers.constantTermValue k).toRingHom.comp
    (RingEquiv.toOpposite (Dual k)).symm.toRingHom

abbrev residueAction : Module (Dual k)ᵐᵒᵖ k :=
  Module.compHom k (reduction k)

abbrev regularAction : Module (Dual k)ᵐᵒᵖ (Dual k) := Semiring.toOppositeModule

attribute [local instance] residueAction regularAction

theorem reduction_surjective : Function.Surjective (reduction k) :=
  fun a => ⟨op (TrivSqZeroExt.inl a), rfl⟩

/-- The residue field as a finite right module over the dual numbers. -/
def residueModule : FiniteModules.{u, u} k :=
  ⟨ModuleCat.of (Dual k)ᵐᵒᵖ k,
    Module.Finite.of_surjective (LinearMap.toSpanSingleton (Dual k)ᵐᵒᵖ k 1) (by
      intro a
      refine ⟨op (TrivSqZeroExt.inl a), ?_⟩
      change a * 1 = a
      exact mul_one a)⟩

/-- The regular right module as an object of the finite-module category. -/
abbrev regularModule : FiniteModules.{u, u} k :=
  (A07.fromProjectivesValue (Dual k)).obj (KZero.regularModule (Dual k))

/-- The map sending a scalar to its multiple of `ε`. -/
def epsilonInclusion : k →ₗ[(Dual k)ᵐᵒᵖ] Dual k where
  toFun := TrivSqZeroExt.inr
  map_add' := (TrivSqZeroExt.inrHom k k).map_add
  map_smul' r a := by
    change TrivSqZeroExt.inr (reduction k r * a) = TrivSqZeroExt.inr a * r.unop
    ext <;> simp [mul_comm, reduction, _root_.Specs.KTheoryFoundations.DualNumbers.constantTermValue]

/-- The constant-term quotient of the regular right module. -/
def residueProjection : Dual k →ₗ[(Dual k)ᵐᵒᵖ] k where
  toFun := TrivSqZeroExt.fst
  map_add' := TrivSqZeroExt.fst_add
  map_smul' r x := by
    change (x * r.unop).fst = reduction k r * x.fst
    exact (TrivSqZeroExt.fst_mul _ _).trans (mul_comm _ _)

/-- The ideal `(ε)` is represented by `k` via `a ↦ aε`. -/
def epsilonSequence : ShortComplex (FiniteModules.{u, u} k) :=
  ShortComplex.mk
    (X₁ := residueModule k) (X₂ := regularModule k) (X₃ := residueModule k)
    (ObjectProperty.homMk (ModuleCat.ofHom (epsilonInclusion k)))
    (ObjectProperty.homMk (ModuleCat.ofHom (residueProjection k))) (by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

theorem dualNoetherian : IsNoetherianRing (Dual k)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv _ (RingEquiv.toOpposite (Dual k))

attribute [local instance] dualNoetherian

/-- Every finite right module is finite dimensional over the coefficient field and has
finite length as a right module over the dual numbers. -/
def FiniteDimensionAndLength : Prop :=
  ∀ (k : Type u) [Field k] (M : FiniteModules.{u, v} k),
    Module.Finite k (RestrictScalars k (Dual k)ᵐᵒᵖ M.obj) ∧
      IsFiniteLength (Dual k)ᵐᵒᵖ M.obj

/-- The residue module is simple, represents every simple object, and is killed by `ε`. -/
def UniqueSimple : Prop :=
  ∀ (k : Type u) [Field k], Simple (residueModule k) ∧
    (∀ M : FiniteModules.{u, u} k, Simple M → Nonempty (M ≅ residueModule k)) ∧
    ∀ a : k, op (_root_.Specs.KTheoryFoundations.DualNumbers.epsValue k) • a = 0

/-- The sequence with middle term `R`, submodule `(ε) ≃ k`, and quotient `k`. -/
def EpsilonSequence : Prop :=
  ∀ (k : Type u) [Field k], (epsilonSequence k).ShortExact ∧
    (∀ x : Dual k, x ∈ (epsilonInclusion k).range ↔
      x ∈ (Ideal.span {_root_.Specs.KTheoryFoundations.DualNumbers.epsValue k} : Ideal (Dual k))) ∧
    ∃ e : k ≃ₗ[(Dual k)ᵐᵒᵖ] (epsilonInclusion k).range,
      ∀ a : k, (e a : Dual k) = TrivSqZeroExt.inr a

/-- The two generator-normalized integer identifications and the natural comparison. -/
def Calculation : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ eK : KZero (Dual k) ≃+ ℤ, ∃ eG : A07.gZeroValue.{u, u} (Dual k) ≃+ ℤ,
      eK (KZero.of (KZero.regularModule (Dual k))) = 1 ∧
      eG (A07.ofValue (residueModule k)) = 1 ∧
      ∀ x : KZero (Dual k), eG (A07.comparisonValue.{u, u} (Dual k) x) = 2 * eK x

end

end KTheoryFoundations.Specs.A08
