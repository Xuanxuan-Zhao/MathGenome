import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CauchyClasses
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_03

namespace JointFoundations.FND01.D02_02.Specs

open C05_03

def fraction_embedding : Prop :=
  ∃ e : Q ≃ ℚ,
    letI : Field Q := e.field
    letI : LinearOrder Q := LinearOrder.lift' e e.injective
    IsStrictOrderedRing Q ∧
    (∀ a b, e (frac a b) = (a : ℚ) / b.val) ∧
    ∃ f : Q →+* ℝ, StrictMono f ∧
      ∀ q, f q = Real.mk (CauSeq.const abs (e q))

open CauchyClasses.Specs in
def ordered_field_of_classes : Prop :=
  cauchy_iff ∧ quotient_map ∧ mk_surjective ∧ mk_eq_iff ∧
  mk_add ∧ mk_mul ∧ mk_neg ∧ mk_pos_iff ∧ archimedean_field ∧ constant_embedding

def rational_density : Prop :=
  ∀ {x y : ℝ}, x < y → ∃ q : ℚ, x < Rat.castHom ℝ q ∧ Rat.castHom ℝ q < y

def representative_converges : Prop :=
  ∀ a : CauSeq ℚ abs, FieldConverges (fun n => Rat.castHom ℝ (a n)) (Real.mk a)

end JointFoundations.FND01.D02_02.Specs
