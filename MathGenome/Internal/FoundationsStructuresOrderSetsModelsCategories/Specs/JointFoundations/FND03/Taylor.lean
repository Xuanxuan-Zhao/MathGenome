import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henselization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tame
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

def CloseTo (B : ValuationSubring L) (x : L) (P : K → Prop) : Prop :=
  ∃ a : K, ∀ c : K, value B (x - algebraMap K L a) <
    value B (x - algebraMap K L c) → P c

def taylorValue (B : ValuationSubring L) (x : L) (f : K[X]) (i : ℕ) (c : K) :=
  value B (aeval x (hasseDeriv i f)) + i • value B (x - algebraMap K L c)

namespace Laws
def close_polynomial : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), AlgebraicallyMaximal A → Immediate h →
    ∀ x : L, Transcendental K x → ∀ f : K[X], f ≠ 0 →
      CloseTo B x fun c : K =>
        value B (algebraMap K L (f.eval c)) = value B (aeval x f) ∧
        value B (aeval x f) < value B (aeval x f - algebraMap K L (f.eval c))

def taylor_slope : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), AlgebraicallyMaximal A → Immediate h →
    ∀ x : L, Transcendental K x → ∀ f : K[X], 0 < f.natDegree →
    ∃ i : ℕ, 0 < i ∧ hasseDeriv i f ≠ 0 ∧
      (CloseTo B x fun c : K =>
        value B (aeval x f - algebraMap K L (f.eval c)) = taylorValue B x f i c ∧
        ∀ j : ℕ, 0 < j → j ≠ i → taylorValue B x f i c < taylorValue B x f j c) ∧
      (∀ b : K, CloseTo B x fun c : K => value B (aeval x f - algebraMap K L b) <
        value B (aeval x f - algebraMap K L (f.eval c))) ∧
      (∃ d : K, value B (aeval x (hasseDeriv i f)) <
        value B (aeval x (hasseDeriv i f) - algebraMap K L d)) ∧
      ∀ d : K, value B (aeval x (hasseDeriv i f)) <
        value B (aeval x (hasseDeriv i f) - algebraMap K L d) →
        CloseTo B x fun c : K =>
          value B (aeval x (hasseDeriv i f)) <
            value B (algebraMap K L ((hasseDeriv i f).eval c) - algebraMap K L d) ∧
          taylorValue B x f i c < value B
            (aeval x f - algebraMap K L (f.eval c) - algebraMap K L d * (x - algebraMap K L c)^i)

def taylor_linear_lt : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L] [CharZero K]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), AlgebraicallyMaximal A → Immediate h →
    ∀ x : L, Transcendental K x → ∀ (f : K[X]) (j : ℕ), 1 < j →
    (j : Residue A) ≠ 0 → hasseDeriv j f ≠ 0 →
    CloseTo B x fun c : K => taylorValue B x f 1 c < taylorValue B x f j c

def taylor_recovery : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}, Henselian B →
    ∀ z : L, ImmediateIntermediate A B K⟮z⟯ → value B z = 0 →
    ∀ (g : K[X]) (i : ℕ), 0 < i → (i : Residue A) ≠ 0 → g.coeff i ≠ 0 →
    (∀ j : ℕ, 0 < j → j ≠ i → value A (g.coeff i) < value A (g.coeff j)) →
    ∀ (H : IntermediateField K⟮z⟯ L) (G : IntermediateField K⟮aeval z g⟯ L),
      IsHenselization.{v,v,w} (B.comap (algebraMap K⟮z⟯ L)) (B.comap (algebraMap H L)) →
      IsHenselization.{v,v,w} (B.comap (algebraMap K⟮aeval z g⟯ L)) (B.comap (algebraMap G L)) →
      H.restrictScalars K = G.restrictScalars K
end Laws
end JointFoundations.FND03.Valued
