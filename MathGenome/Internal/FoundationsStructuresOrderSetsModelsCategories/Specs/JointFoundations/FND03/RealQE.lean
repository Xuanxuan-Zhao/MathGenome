import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RingTranslation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Elimination
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.FieldTheory.IsRealClosed.Basic

open FirstOrder FirstOrder.Language JointFoundations.FND03
open JointFoundations.FND03.RingTranslation
universe u

namespace Specs.JointFoundations.FND03.RealQE

def forward_type : Prop :=
  ∀ {n : ℕ} (p : TupleFormula expanded n),
    ∃ q : JointGeometry.OrderedRing.Formula ℤ n,
      ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : Fin n → K),
        letI := model (K := K) orderRel
        q.realize (Int.castRingHom K) x ↔ p.Realize x

def backward_type : Prop :=
  ∀ {n : ℕ} (q : JointGeometry.OrderedRing.Formula ℤ n), q.IsQF →
    ∃ p : TupleFormula expanded n, p.IsQF ∧
      ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : Fin n → K),
        letI := model (K := K) orderRel
        p.Realize x ↔ q.realize (Int.castRingHom K) x

def characterizes (T : expanded.Theory) : Prop :=
  ∀ (K : Type u) [Nonempty K] [s : expanded.Structure K], K ⊨ T ↔
    ∃ (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (_ : IsRealClosed K),
      s = model (K := K) orderRel

def realQE_type : Prop :=
  ∃ T : expanded.Theory, characterizes.{0} T ∧ characterizes.{u} T ∧
    EliminatesQuantifiers_value T

end Specs.JointFoundations.FND03.RealQE
