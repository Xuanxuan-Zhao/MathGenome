import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.PrimeTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TaylorIdentity
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.LocalFiniteness

/-!
The type set of a variety uses the common trace quotient type of each prime interval
of each finite member. Variety and local finiteness hypotheses are expressed by
`SetAlgClass.IsVariety` and `SetAlgClass.IsLocallyFinite`.
-/

universe s w

namespace TopicsUA.Tame

open UniversalAlgebra

variable {S : Signature.{s}}

/-- The types realized by prime congruence intervals of finite members of the class. -/
def varietyTypeSet (V : SetAlgClass.{s, w} S) : Set (Fin 5) :=
  {i | ∃ (B : SetAlg.{s, w} S) (_ : V B) (hfin : Finite B.Carrier)
      (α β : Congruence B.algebra) (h : IsPrimeInterval α β),
    letI : Finite B.Carrier := hfin
    letI : Nonempty B.Carrier := B.nonempty
    primeIntervalType h = i}

/-- Type 1 is represented by index 0 in the fivefold classification. -/
def OmitsTypeOne (V : SetAlgClass.{s, w} S) : Prop :=
  (0 : Fin 5) ∉ varietyTypeSet V

/-- A single positive-arity term witnesses the Taylor identities throughout the class. -/
def HasTaylorTerm (V : SetAlgClass.{s, w} S) : Prop :=
  ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTermIn V t

theorem mem_varietyTypeSet_iff (V : SetAlgClass.{s, w} S) (i : Fin 5) :
    i ∈ varietyTypeSet V ↔
      ∃ B : SetAlg.{s, w} S, V B ∧ Finite B.Carrier ∧
        ∃ α β : Congruence B.algebra, IsPrimeInterval α β ∧ HasPrimeType α β i := by
  constructor
  · rintro ⟨B, hB, hfin, α, β, h, hi⟩
    let _ : Finite B.Carrier := hfin
    let _ : Nonempty B.Carrier := B.nonempty
    exact ⟨B, hB, hfin, α, β, h, (primeIntervalType_eq_iff h i).mp hi⟩
  · rintro ⟨B, hB, hfin, α, β, h, hi⟩
    let _ : Finite B.Carrier := hfin
    let _ : Nonempty B.Carrier := B.nonempty
    exact ⟨B, hB, hfin, α, β, h, (primeIntervalType_eq_iff h i).mpr hi⟩

end TopicsUA.Tame
