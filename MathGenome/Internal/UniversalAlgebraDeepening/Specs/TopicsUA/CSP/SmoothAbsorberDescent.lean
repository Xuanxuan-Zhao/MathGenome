import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SmoothWalks
import Mathlib.Data.Set.Lattice.Indexed

namespace TopicsUA.CSP.SmoothAbsorberDescent.Spec

open UniversalAlgebra SmoothWalks.Spec

universe s u

def inducedType.{v} := ∀ {A : Type v}, (A → A → Prop) → (U : Set A) → U → U → Prop

/-- The graph on the subtype of vertices in a set. -/
def induced {A : Type u} (E : A → A → Prop) (U : Set A) : U → U → Prop :=
  fun a b => E a.val b.val

def withinType.{v} := ∀ {A : Type v}, (A → A → Prop) → Set A → A → A → Prop

/-- Induced edges written on the original carrier, to track walks through pruning. -/
def within {A : Type u} (E : A → A → Prop) (U : Set A) (a b : A) : Prop :=
  E a b ∧ a ∈ U ∧ b ∈ U

def pruneStepType.{v} := ∀ {A : Type v}, (A → A → Prop) → Set A → Set A

/-- One simultaneous removal of vertices missing an internal predecessor or successor. -/
def pruneStep {A : Type u} (E : A → A → Prop) (U : Set A) : Set A :=
  {a ∈ U | (∃ b ∈ U, E b a) ∧ (∃ b ∈ U, E a b)}

def pruneStageType.{v} := ∀ {A : Type v}, (A → A → Prop) → Set A → ℕ → Set A

def pruneStage {A : Type u} (E : A → A → Prop) (U : Set A) : ℕ → Set A
  | 0 => U
  | n + 1 => pruneStep E (pruneStage E U n)

def smoothCoreType.{v} := ∀ {A : Type v}, (A → A → Prop) → Set A → Set A

/-- The vertices surviving all pruning stages. -/
def smoothCore {A : Type u} (E : A → A → Prop) (U : Set A) : Set A :=
  ⋂ n, pruneStage E U n

def CoreStabilizes.{v} : Prop :=
  ∀ {A : Type v} [Finite A] (E : A → A → Prop) (U : Set A),
    ∃ n, smoothCore E U = pruneStage E U n ∧
      pruneStage E U (n + 1) = pruneStage E U n

def CoreSmooth.{v} : Prop :=
  ∀ {A : Type v} [Finite A] (E : A → A → Prop) (U : Set A),
    smoothCore E U ⊆ U ∧ smooth (induced E (smoothCore E U))

def CoreSubuniverse.{r, v} : Prop :=
  ∀ {S : Signature.{r}} {A : Type v} {M : Algebra S A} {E : A → A → Prop} {U : Set A},
    AbsorptionSpec.compatible M M {p | E p.1 p.2} →
      IsSubuniverse M U → IsSubuniverse M (smoothCore E U)

def CoreAbsorbs.{r, v} : Prop :=
  ∀ {S : Signature.{r}} {A : Type v} [Finite A] {M : Algebra S A} {E : A → A → Prop}
    {U : Set A}, AbsorptionSpec.compatible M M {p | E p.1 p.2} → smooth E →
      AbsorptionSpec.absorbs M U → (smoothCore E U).Nonempty →
        AbsorptionSpec.absorbs M (smoothCore E U)

def CoreRetainsWalk.{v} : Prop :=
  ∀ {A : Type v} [Finite A] {E : A → A → Prop} {U : Set A} {n : ℕ} {a b : A},
    a ∈ smoothCore E U → b ∈ smoothCore E U →
      wordWalk (within E U) (List.replicate n .forward) a b →
        wordWalk (within E (smoothCore E U)) (List.replicate n .forward) a b

def CoreRetainsCycle.{v} : Prop :=
  ∀ {A : Type v} [Finite A] {E : A → A → Prop} {U : Set A} {n : ℕ} {a : A},
    0 < n → wordWalk (within E U) (List.replicate n .forward) a a →
      a ∈ smoothCore E U ∧
        wordWalk (within E (smoothCore E U)) (List.replicate n .forward) a a

def ComponentSubuniverse.{r, v} : Prop :=
  ∀ {S : Signature.{r}} {A : Type v} [Finite A] {M : Algebra S A} {E : A → A → Prop},
    AbsorptionSpec.idempotentAlgebra M →
      AbsorptionSpec.compatible M M {p | E p.1 p.2} → smooth E →
        ∀ {a : A} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
          IsSubuniverse M (weakComponent E a)

def ProperAbsorberDescent.{r, v} : Prop :=
  ∀ {S : Signature.{r}} {A : Type v} [Finite A] {M : Algebra S A} {E : A → A → Prop},
    AbsorptionSpec.idempotentAlgebra M →
      AbsorptionSpec.compatible M M {p | E p.1 p.2} → smooth E →
        ∀ {a : A} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
          ∀ {I : Set A}, AbsorptionSpec.absorbs M I → I ⊂ Set.univ →
            I ⊆ weakComponent E a →
              ∃ B : Set A, AbsorptionSpec.absorbs M B ∧ B ⊂ Set.univ ∧
                B ⊆ weakComponent E a ∧ smooth (induced E B) ∧
                (∀ b c : B, c ∈ weakComponent (induced E B) b) ∧
                ∃ (b : B) (w : Word), algebraicLength w = 1 ∧
                  wordWalk (induced E B) w b b

end TopicsUA.CSP.SmoothAbsorberDescent.Spec
