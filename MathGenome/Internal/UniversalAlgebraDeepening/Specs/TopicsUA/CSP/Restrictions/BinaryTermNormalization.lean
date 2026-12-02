import Mathlib.Data.Fin.VecNotation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! The binary term construction used in SA10 and SA11. -/

namespace TopicsUA.CSP.BinaryTermNormalizationSpec

open UniversalAlgebra

universe s u

def normalizedBinaryTermType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Term S (Fin 2) → Prop

def normalizedBinaryTerm {S : Signature.{s}} {A : Type u}
    (M : Algebra S A) (t : Term S (Fin 2)) : Prop :=
  ∀ x y : A, let z := t.eval M ![x, y]
    t.eval M ![x, z] = z ∧ t.eval M ![z, x] = z

def normalizeBinaryTerm : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A}, (∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a) →
    ∀ t : Term S (Fin 2), ∃ p : Term S (Fin 2),
      normalizedBinaryTerm M p ∧
      (∀ K : Set A, AbsorptionSpec.absorbsWith M K t → AbsorptionSpec.absorbsWith M K p) ∧
      ∀ (H : Set A) (hH : IsSubuniverse M H) (K : Set H),
        AbsorptionSpec.absorbsWith hH.algebra K t → AbsorptionSpec.absorbsWith hH.algebra K p

end TopicsUA.CSP.BinaryTermNormalizationSpec
