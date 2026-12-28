import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

namespace JointFoundations.FND01.CauchyClasses.Specs

-- The Field and LinearOrder arguments of NaturalsUnbounded are the
-- canonical structures on the wrapped rational Cauchy quotient.

def cauchy_iff : Prop :=
  ∀ f : ℕ → ℚ, FieldCauchy f ↔ IsCauSeq abs f

def quotient_map : Prop :=
  ∀ a : CauSeq ℚ abs, Real.equivCauchy (Real.mk a) = CauSeq.Completion.mk a

def mk_surjective : Prop :=
  Function.Surjective Real.mk

def mk_eq_iff : Prop :=
  ∀ a b : CauSeq ℚ abs, Real.mk a = Real.mk b ↔
    FieldConverges (fun n => a n - b n) 0

def mk_add : Prop :=
  ∀ a b : CauSeq ℚ abs, Real.mk (a + b) = Real.mk a + Real.mk b

def mk_mul : Prop :=
  ∀ a b : CauSeq ℚ abs, Real.mk (a * b) = Real.mk a * Real.mk b

def mk_neg : Prop :=
  ∀ a : CauSeq ℚ abs, Real.mk (-a) = -Real.mk a

def mk_pos_iff : Prop :=
  ∀ a : CauSeq ℚ abs, 0 < Real.mk a ↔
    ∃ δ : ℚ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, δ ≤ a n

def archimedean_field : Prop :=
  IsStrictOrderedRing ℝ ∧ NaturalsUnbounded ℝ

def constant_embedding : Prop :=
  (∀ q : ℚ, Real.mk (CauSeq.const abs q) = Rat.castHom ℝ q) ∧
    StrictMono (Rat.castHom ℝ) ∧ Function.Injective (Rat.castHom ℝ)

end JointFoundations.FND01.CauchyClasses.Specs
