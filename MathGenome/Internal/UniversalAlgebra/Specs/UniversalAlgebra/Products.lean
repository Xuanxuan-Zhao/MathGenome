import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import Mathlib.CategoryTheory.Limits.Shapes.Products

universe s w u v

namespace UniversalAlgebra.ProductSpec

open CategoryTheory CategoryTheory.Limits

set_option linter.checkUnivs false

def AlgebraType :=
  {S : Signature.{s}} → {I : Type w} → {A : I → Type u} →
    (∀ i, Algebra S (A i)) → Algebra S (∀ i, A i)

def algebraValue : AlgebraType.{s, w, u} :=
  fun M => ⟨fun σ a i => (M i).op σ (fun j => a j i)⟩

def ProjectionType :=
  {S : Signature.{s}} → {I : Type w} → {A : I → Type u} →
    (M : ∀ i, Algebra S (A i)) → (i : I) → Hom (algebraValue M) (M i)

def projectionValue : ProjectionType.{s, w, u} :=
  fun _ i => ⟨fun a => a i, fun _ _ => rfl⟩

def LiftType :=
  {S : Signature.{s}} → {I : Type w} → {A : I → Type u} →
    {B : Type v} → {N : Algebra S B} → {M : ∀ i, Algebra S (A i)} →
    (∀ i, Hom N (M i)) → Hom N (algebraValue M)

def liftValue : LiftType.{s, w, u, v} :=
  fun f => ⟨fun b i => f i b, fun σ a => funext fun i => (f i).map_op' σ a⟩

def LiftFactors : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u} {B : Type v} {N : Algebra S B}
    {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)) (i : I),
    HomomorphismSpec.compValue (projectionValue M i) (liftValue f) = f i

def LiftUnique : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u} {B : Type v} {N : Algebra S B}
    {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)) (g : Hom N (algebraValue M)),
    (∀ i, HomomorphismSpec.compValue (projectionValue M i) g = f i) → g = liftValue f

private theorem lift_factors : LiftFactors.{s, w, u, v} := by
  intro S I A B N M f i
  exact DFunLike.ext _ _ (fun _ => rfl)

private theorem lift_unique : LiftUnique.{s, w, u, v} := by
  intro S I A B N M f g hg
  exact DFunLike.ext g _ fun b => funext fun i =>
    congrArg (fun h : Hom N (M i) => h b) (hg i)

def InjectiveIffSeparates : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u} {B : Type v} {N : Algebra S B}
    {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)),
    Function.Injective (liftValue f) ↔ ∀ ⦃a b : B⦄, a ≠ b → ∃ i, f i a ≠ f i b

def EmptyProductUnique : Prop :=
  ∀ {I : Type w} [IsEmpty I] (A : I → Type u), Nonempty (∀ i, A i) ∧ Subsingleton (∀ i, A i)

def EmptyIndexInjective : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type u} {B : Type v} {N : Algebra S B}
    [IsEmpty I] {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)),
    Function.Injective (liftValue f) ↔ Subsingleton B

def BundledProductType := {S : Signature.{s}} → {I : Type w} →
  (I → Alg.{s, u} S) → Alg.{s, max w u} S

def bundledProductValue : BundledProductType.{s, w, u} :=
  fun M => ⟨∀ i, (M i).Carrier, algebraValue (fun i => (M i).algebra)⟩

def NonemptyProductType := {S : Signature.{s}} → {I : Type w} →
  (I → NonemptyAlg.{s, u} S) → NonemptyAlg.{s, max w u} S

def nonemptyProductValue : NonemptyProductType.{s, w, u} :=
  fun M => ⟨bundledProductValue (fun i => (M i).val),
    ⟨fun i => Classical.choice (M i).property⟩⟩

local instance (S : Signature.{s}) : Category.{u} (Alg.{s, u} S) :=
  HomomorphismSpec.categoryValue S

local instance (S : Signature.{s}) : Category.{u} (NonemptyAlg.{s, u} S) :=
  HomomorphismSpec.nonemptyCategoryValue S

def FanType := {S : Signature.{s}} → {I : Type u} → (M : I → Alg.{s, u} S) → Fan M

def fanValue : FanType.{s, u} :=
  fun M => Fan.mk (bundledProductValue M) (projectionValue (fun i => (M i).algebra))

def IsLimitType := {S : Signature.{s}} → {I : Type u} →
  (M : I → Alg.{s, u} S) → IsLimit (fanValue M)

def isLimitValue : IsLimitType.{s, u} := fun M =>
  Fan.IsLimit.mk (fanValue M)
    (fun c => liftValue c.proj)
    (fun c i => lift_factors c.proj i)
    (fun c g hg => lift_unique c.proj g hg)

def NonemptyFanType := {S : Signature.{s}} → {I : Type u} →
  (M : I → NonemptyAlg.{s, u} S) → Fan M

def nonemptyFanValue : NonemptyFanType.{s, u} := fun M =>
  Fan.mk (nonemptyProductValue M) (projectionValue (fun i => (M i).val.algebra))

def NonemptyIsLimitType := {S : Signature.{s}} → {I : Type u} →
  (M : I → NonemptyAlg.{s, u} S) → IsLimit (nonemptyFanValue M)

def nonemptyIsLimitValue : NonemptyIsLimitType.{s, u} := fun M =>
  Fan.IsLimit.mk (nonemptyFanValue M)
    (fun c => liftValue c.proj)
    (fun c i => lift_factors c.proj i)
    (fun c g hg => lift_unique c.proj g hg)

end UniversalAlgebra.ProductSpec
