import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_01_Divide
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Specs.JointGeometry.GEO02.StandardTerms

open ModuleDefs ModuleDivision
noncomputable section

universe u

variable {k : Type*} [Field k] {n r s : ℕ}

abbrev StandardTerm (H : Fin s → Term n r) :=
  {t : Term n r // ∀ i, ¬ divides (H i) t}

abbrev generated (G : Fin s → FreeModule k n r) :=
  Submodule.span (Polynomial k n) (Set.range G)

def divisionType : Prop :=
  divisionTerminatesType.{u} ∧ divisionCorrectType.{u}

def memHeadSpanType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (H : Fin s → Term n r) (t : Term n r),
    (termVector (k := k) t : FreeModule k n r) ∈ generated (fun i => termVector (H i)) ↔
      ∃ i, divides (H i) t

def quotientBasisType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1),
    generated (fun i => termVector (heads o G hG i)) = initialSubmodule o (generated G) →
    ∃ b : Module.Basis (StandardTerm (heads o G hG)) k (FreeModule k n r ⧸ generated G),
      ∀ t, b t = (generated G).mkQ (termVector t.val)

def remainderIndependentType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ}
    (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (_hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1),
    generated (fun i => termVector (heads o G hG i)) = initialSubmodule o (generated G) →
    ∀ (f : FreeModule k n r) (es₁ es₂ : List (Entry k n r s)),
      Runs o G hG f es₁ → Runs o G hG f es₂ → remainder es₁ = remainder es₂

end

end Specs.JointGeometry.GEO02.StandardTerms
