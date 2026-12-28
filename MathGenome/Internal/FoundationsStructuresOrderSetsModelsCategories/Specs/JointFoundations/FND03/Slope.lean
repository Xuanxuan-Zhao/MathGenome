import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Taylor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RankOne

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField RankOne
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (B : ValuationSubring L) (r : Gamma B →+o ℝ)

def GeneratedHensel (K : Type u) [Field K] [Algebra K L] (x : L) : Prop :=
  IsHenselization.{u,u,u} (B.comap (algebraMap K⟮x⟯ L)) B

def OutsideCompletion (K : Type u) [Field K] [Algebra K L] (x : L) : Prop :=
  ∃ t : L, t ≠ 0 ∧ ∀ c : K, value B (x - algebraMap K L c) ≤ value B t

/-- Real coordinate used only at nonzero arguments. -/
def coord (z : L) : ℝ := r ((value B z).untopD 0)

def Above (z : L) (D : ℝ) : Prop := z = 0 ∨ coord B r z > D

def distances (K : Type u) [Field K] [Algebra K L] (x : L) : Set ℝ :=
  Set.range fun c : K => coord B r (x - algebraMap K L c)

def cutValue (K : Type u) [Field K] [Algebra K L] (x : L) :=
  sSup (distances B r K x)

def SlopeData (x : L) (f : K[X]) (i : ℕ) (d : K) : Prop :=
  0 < i ∧ value B (aeval x (hasseDeriv i f)) <
    value B (aeval x (hasseDeriv i f) - algebraMap K L d) ∧
  CloseTo B x fun c : K =>
    value B (aeval x f - algebraMap K L (f.eval c)) = taylorValue B x f i c ∧
    taylorValue B x f i c < value B (aeval x f - algebraMap K L (f.eval c) -
      algebraMap K L d * (x - algebraMap K L c)^i)

namespace Laws
def polynomial_density : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), Immediate h → IsRankOne (Gamma A) →
    ∀ x : L, GeneratedHensel B K x → ∀ y t : L, t ≠ 0 →
      ∃ f : K[X], value B t < value B (y - aeval x f)

def approximation_slope : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), AlgebraicallyMaximal A →
    Immediate h → IsRankOne (Gamma A) → ∀ (r : Gamma B →+o ℝ), StrictMono r →
    ∀ x : L, GeneratedHensel B K x → OutsideCompletion B K x →
    ∀ y : L, OutsideCompletion B K y →
    IsLUB (distances B r K x) (cutValue B r K x) ∧
    IsLUB (distances B r K y) (cutValue B r K y) ∧
    ∃ i : ℕ, ∃ d : K, 0 < i ∧ d ≠ 0 ∧
      cutValue B r K y = coord B r (algebraMap K L d) + i * cutValue B r K x ∧
      (GeneratedHensel B K y → i = 1) ∧
      (∃ f : K[X], Above B r (y - aeval x f) (cutValue B r K y)) ∧
      ∀ f : K[X], Above B r (y - aeval x f) (cutValue B r K y) →
        0 < f.natDegree ∧ SlopeData B x f i d ∧
        (CloseTo B x fun c : K =>
          value B (y - algebraMap K L (f.eval c)) =
            value B (aeval x f - algebraMap K L (f.eval c)) ∧
          coord B r (y - algebraMap K L (f.eval c)) =
            coord B r (algebraMap K L d) + i * coord B r (x - algebraMap K L c)) ∧
        (∀ b : K, CloseTo B x fun c : K =>
          value B (y - algebraMap K L b) < value B (y - algebraMap K L (f.eval c))) ∧
        ∀ j e, SlopeData B x f j e → j = i ∧
          value B (algebraMap K L e) = value B (algebraMap K L d) ∧
          value B (algebraMap K L d) < value B (algebraMap K L d - algebraMap K L e)
end Laws
end JointFoundations.FND03.Valued
