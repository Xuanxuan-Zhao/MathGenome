import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KnotData
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

noncomputable section
namespace JointExpansions.AN13.KnotData

variable (d : KnotData)

abbrev PowerIndex := Fin (d.p + 1) ⊕ (Σ j : Fin d.k, Fin (d.mult j))

def exponent (j : Fin d.k) (r : Fin (d.mult j)) : ℕ :=
  d.p + 1 - d.mult j + r.val

def powerFamily : d.PowerIndex → Set.Icc d.a d.b → ℝ
  | .inl q, x => x.val ^ q.val
  | .inr ⟨j,r⟩, x => if d.ξ j ≤ x.val then (x.val - d.ξ j) ^ d.exponent j r else 0

def splineDimensionSpec : Prop :=
  ∀ D : KnotData, LinearIndependent ℝ D.powerFamily ∧
    Submodule.span ℝ (Set.range D.powerFamily) = D.space ∧
    Module.finrank ℝ D.space = D.n

end JointExpansions.AN13.KnotData
