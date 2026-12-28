import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RingTranslation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Elimination
import Mathlib.FieldTheory.IsRealClosed.Basic

open FirstOrder FirstOrder.Language FirstOrder.Ring
universe u v
namespace JointFoundations.FND03.RealRing

/-- Common sentences of all pure ring reducts in carrier universe u. -/
def common : Language.ring.Theory :=
  {p | ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K], letI := compatibleRingOfRing K;
                       K ⊨ p}

end JointFoundations.FND03.RealRing

open JointFoundations.FND03.RealRing
namespace Specs.JointFoundations.FND03.RealRing

def expansion_type : Prop :=
  ∀ (K : Type v) [s : Language.ring.Structure K] [Nonempty K] [common.{u}.Model K],
    ∃ _ : Field K, (∃ c : CompatibleRing K, c.toStructure = s) ∧ IsRealClosed K ∧
      ∃! o : LinearOrder K, @IsStrictOrderedRing K _ o.toPartialOrder

def orderFormula_type : Prop :=
  ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (x y : K), x < y ↔ ∃ z : K, z ≠ 0 ∧ y - x = z ^ 2

def embeddingOrder_type : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [CompatibleRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [IsRealClosed L] [CompatibleRing L] (f : K ↪[Language.ring] L) (x y : K),
      f x < f y ↔ x < y

def unary_type : Prop :=
  ∀ (K : Type u) [Field K] [CompatibleRing K] (p : Language.ring.Formula (Fin 1)),
    p.IsQF → {x : K | p.Realize (fun _ => x)}.Finite ∨
      {x : K | ¬ p.Realize (fun _ => x)}.Finite

def nonElimination_type : Prop :=
  ¬ EliminatesQuantifiers_value common.{u}

end Specs.JointFoundations.FND03.RealRing
