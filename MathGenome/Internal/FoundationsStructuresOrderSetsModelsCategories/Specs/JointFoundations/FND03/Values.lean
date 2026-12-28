import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Valuation

namespace JointFoundations.FND03.Valued
universe u v w
namespace Laws

def value_unit : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : Kˣ, value A x = ↑(finiteValue A x)

def value_eq_top_iff : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : K, value A x = ⊤ ↔ x = 0

def zero_divides_iff : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : K, Divides A 0 x ↔ x = 0

def value_le_iff : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : K, value A x ≤ value A y ↔ A.valuation y ≤ A.valuation x

def finiteValue_le_iff : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : Kˣ, finiteValue A x ≤ finiteValue A y ↔ Divides A x y

def value_mul : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : K, value A (x*y) = value A x + value A y

def value_inv : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : K, value A x⁻¹ = -value A x

def value_div : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : K, value A (x/y) = value A x - value A y

def value_neg : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : K, value A (-x) = value A x

def value_add_ge : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : K, min (value A x) (value A y) ≤ value A (x+y)

def value_add_eq_min : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : K, value A x ≠ value A y → value A (x+y) = min (value A x) (value A y)

def value_sub_eq_min : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : K, value A x ≠ value A y → value A (x-y) = min (value A x) (value A y)

def divides_fractions : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ a b c d : K, b ≠ 0 → d ≠ 0 → (Divides A (a/b) (c/d) ↔ Divides A (a*d) (c*b))

def isUnit_iff_value_zero : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : A, IsUnit x ↔ value A x = 0

def finiteValue_eq_iff : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : Kˣ, finiteValue A x = finiteValue A y ↔ ∃ u : Aˣ, (u : K) = (x : K) / (y : K)

def residue_integral : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : A, residue A x = IsLocalRing.residue A x

def residue_nonintegral : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : K, x ∉ A → residue A x = 0

def residue_surj : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    Function.Surjective (residue A)

def residue_arithmetic : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    residue A 0 = 0 ∧ residue A 1 = 1 ∧ ∀ x y : A,
      residue A ((x : K) + y) = residue A x + residue A y ∧
      residue A ((x : K) * y) = residue A x * residue A y ∧
      residue A (-(x : K)) = -residue A x

def residue_eq_iff : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x y : A, residue A x = residue A y ↔ 0 < value A ((x : K) - y)

def residue_ne_zero_iff : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    ∀ x : K, residue A x ≠ 0 ↔ value A x = 0

def embedding_iff_subrings : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L},
    IsValuedEmbedding A B f ↔ A.valuation.valuationSubring = (B.valuation.comap f).valuationSubring

def embedding_id : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    IsValuedEmbedding A A (RingHom.id K)

def side_id : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    valueMap (A := A) (B := A) (f := RingHom.id K) (fun _ _ => Iff.rfl) = id ∧
    residueMap (A := A) (B := A) (f := RingHom.id K) (fun _ _ => Iff.rfl) = RingHom.id _

def side_embeddings : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L} (h : IsValuedEmbedding A B f),
    Function.Injective (valueMap h) ∧ Function.Injective (residueMap h) ∧
    valueMap h 0 = 0 ∧ (∀ x, valueMap h (-x) = -valueMap h x) ∧
    (∀ x y, valueMap h (x+y) = valueMap h x + valueMap h y) ∧
    (∀ x y, valueMap h x ≤ valueMap h y ↔ x ≤ y) ∧
    (∀ x, WithTop.map (valueMap h) (value A x) = value B (f x)) ∧
    (∀ x, residueMap h (residue A x) = residue B (f x))

def embedding_comp : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L} (h : IsValuedEmbedding A B f) {M : Type w} [Field M] {C : ValuationSubring M} {g : L →+* M} (k : IsValuedEmbedding B C g),
    IsValuedEmbedding A C (g.comp f)

def side_comp : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L} (h : IsValuedEmbedding A B f) {M : Type w} [Field M] {C : ValuationSubring M} {g : L →+* M} (k : IsValuedEmbedding B C g),
    ∀ l : IsValuedEmbedding A C (g.comp f),
      valueMap l = valueMap k ∘ valueMap h ∧ residueMap l = (residueMap k).comp (residueMap h)

end Laws
end JointFoundations.FND03.Valued
