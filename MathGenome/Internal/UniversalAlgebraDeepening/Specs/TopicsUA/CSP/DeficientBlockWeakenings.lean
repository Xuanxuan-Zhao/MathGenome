import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BlockClosureTrees
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialWeakening

namespace TopicsUA.CSP.DeficientBlockWeakeningsSpec

open UniversalAlgebra
open BlockClosureTreesSpec (Block blockClosure)
open CrucialWeakeningSpec (descendant weakens)

universe s u v

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}

/-- An instance modulo list order, with only the strongest labeled tables retained. -/
structure NormalizedInstance (A : ∀ x, Algebra S (D x)) where
  tables : Finset (Table D)
  compatible : ∀ T ∈ tables, T.CompatibleSpec A
  noDummy : ∀ T ∈ tables, ∀ i : T.scope, ¬ T.DummySpec i
  undominated : ∀ ⦃T Q⦄, T ∈ tables → Q ∈ tables → weakens T Q → T = Q

noncomputable def NormalizedInstance.toInstance {A : ∀ x, Algebra S (D x)}
    (K : NormalizedInstance A) : TableInstance D :=
  ⟨K.tables.toList⟩

/-- Directed from the stronger instance to the weaker instance. -/
def Weaker {A : ∀ x, Algebra S (D x)} (K L : NormalizedInstance A) : Prop :=
  descendant K.toInstance L.toInstance

def StrictlyWeaker {A : ∀ x, Algebra S (D x)} (K L : NormalizedInstance A) : Prop :=
  Weaker K L ∧ ¬ Weaker L K

/-- The blocks whose greatest arc closures are nonempty at every variable. -/
abbrev LiveBlock {n : ℕ} {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
    {z : V} (I : TableInstance D) (U : ∀ x, Set (D x)) (σ : Congruence (A z)) :=
  {b : Block U σ // ∀ x, (blockClosure I U σ b x).Nonempty}

def admittedBlocks {n : ℕ} {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
    {z : V} (I : TableInstance D) (U : ∀ x, Set (D x)) (σ : Congruence (A z))
    (K : TableInstance D) : Set (LiveBlock I U σ) :=
  {b | (K.capSpec (blockClosure I U σ b.val)).SolvableSpec}

/-- Blocks admitted by the other family members and by every strict weakening of K. -/
def witnessBlocks {n : ℕ} {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
    {z : V} (I : TableInstance D) (U : ∀ x, Set (D x)) (σ : Congruence (A z))
    (F : Set (NormalizedInstance A)) (K : NormalizedInstance A) : Set (LiveBlock I U σ) :=
  {b | (∀ L ∈ F, L ≠ K → b ∈ admittedBlocks I U σ L.toInstance) ∧
    ∀ L, StrictlyWeaker K L → b ∈ admittedBlocks I U σ L.toInstance}

structure IsDeficientFamily {n : ℕ} [∀ x, Finite (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
    {z : V} (I : TableInstance D) (U : ∀ x, Set (D x)) (σ : Congruence (A z))
    (K₀ : NormalizedInstance A) (F : Set (NormalizedInstance A)) : Prop where
  finite : F.Finite
  nonempty : F.Nonempty
  weakenings : ∀ K ∈ F, descendant I K.toInstance
  deficient : ¬ ∃ b : LiveBlock I U σ, ∀ K ∈ F, b ∈ admittedBlocks I U σ K.toInstance
  witnesses : ∀ K ∈ F, (witnessBlocks I U σ F K).Nonempty
  crucial : ∀ K ∈ F, ∀ b ∈ witnessBlocks I U σ F K,
    CrucialInstanceSpec.crucial K.toInstance A (blockClosure I U σ b.val)
  solvableAtOriginalCaps : F ≠ {K₀} →
    ∀ K ∈ F, (K.toInstance.capSpec U).SolvableSpec

def normalizedWeakeningOrder : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [Finite V] [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)),
    Finite (NormalizedInstance A) ∧
    (∀ K : NormalizedInstance A, Weaker K K) ∧
    (∀ K L M : NormalizedInstance A, Weaker K L → Weaker L M → Weaker K M) ∧
    (∀ K L : NormalizedInstance A, Weaker K L → Weaker L K → K = L)

/-- Removing dummy coordinates, duplicates and dominated tables preserves solutions. -/
def existsNormalizedWeakening : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [Finite V] [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) (I : TableInstance D),
    I.CompatibleSpec A →
    ∃ K : NormalizedInstance A,
      descendant I K.toInstance ∧
      descendant (CrucialWeakeningSpec.normalizeInstance I) K.toInstance ∧
      descendant K.toInstance (CrucialWeakeningSpec.normalizeInstance I) ∧
      K.toInstance.solutionsSpec = I.solutionsSpec

def deficientBlockWeakeningFamily : Prop :=
  ∀ {V : Type v} {D : V → Type u} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : V) (σ : Congruence (A z))
    (t : Strong.StepsSpec.DividingType) (C : Set (D z)),
    I.CompatibleSpec A → CrucialInstanceSpec.crucial I A U →
    Strong.StepsSpec.dividingStep () t σ C (U z) → Nonempty (LiveBlock I U σ) →
    ∃ K₀ : NormalizedInstance A, K₀.toInstance.constraints.Perm I.constraints ∧
      ∃ F : Set (NormalizedInstance A), IsDeficientFamily I U σ K₀ F

end TopicsUA.CSP.DeficientBlockWeakeningsSpec
