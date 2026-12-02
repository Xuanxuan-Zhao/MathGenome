import Mathlib.Data.Nat.Prime.Infinite
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicImplications
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FinitePrimeCyclicTerms
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PinStructure

/-! Prime-arity cyclic polymorphisms and equivalent existence conditions (CS15). -/

namespace TopicsUA.CSP.Template

universe u v

variable {L : Signature.{u}} (C : Template.{u, v} L)

/-- On the singleton expansion, a Taylor polymorphism gives a cyclic
polymorphism at each prime arity larger than the domain. -/
theorem exists_cyclicPolymorphism_of_prime_arity {p : Nat}
    (hp : p.Prime) (hcard : Nat.card C.Carrier < p)
    (ht : ∃ (n : Nat) (t : (Fin n → C.Carrier) → C.Carrier),
      C.pinExpansion.IsPolymorphism t ∧ IsTaylor t) :
    ∃ c : (Fin p → C.Carrier) → C.Carrier,
      C.pinExpansion.IsPolymorphism c ∧ IsCyclic c := by
  obtain ⟨n, t, htPoly, htTaylor⟩ := ht
  let D := C.pinExpansion
  obtain ⟨term, rfl⟩ := (D.isPolymorphism_iff_exists_term htPoly.1 t).mp htPoly
  have hIdem : IsIdempotentAlgebra D.polymorphismAlgebra :=
    C.pinExpansion_basicOperation_idempotent
  have hTaylor := (Tame.isTaylorTerm_iff_eval D.polymorphismAlgebra term).mpr htTaylor.2
  obtain ⟨c, hc⟩ := exists_cyclicTerm_of_prime_arity D.polymorphismAlgebra
    hIdem ⟨n, term, hTaylor⟩ hp hcard
  exact ⟨fun a => c.eval D.polymorphismAlgebra a, D.term_isPolymorphism hp.pos c, hc⟩

/-- Taylor, cyclic, WNU, and four-ary Siggers polymorphisms are equivalent
existence conditions on the singleton expansion of a finite template. -/
theorem polymorphism_existence_equivalences :
    let D := C.pinExpansion
    let T := ∃ (n : Nat) (t : (Fin n → C.Carrier) → C.Carrier),
      D.IsPolymorphism t ∧ IsTaylor t
    let Cy := ∃ (n : Nat) (c : (Fin n → C.Carrier) → C.Carrier),
      D.IsPolymorphism c ∧ IsCyclic c
    let W := ∃ (n : Nat) (w : (Fin n → C.Carrier) → C.Carrier),
      D.IsPolymorphism w ∧ IsWNU w
    let S := ∃ s : (Fin 4 → C.Carrier) → C.Carrier,
      D.IsPolymorphism s ∧ IsSiggers s
    (T ↔ Cy) ∧ (T ↔ W) ∧ (T ↔ S) := by
  intro D T Cy W S
  have taylorToCyclic : T → Cy := by
    intro ht
    obtain ⟨p, hcard, hp⟩ := Nat.exists_infinite_primes (Nat.card C.Carrier + 1)
    obtain ⟨c, hc⟩ := C.exists_cyclicPolymorphism_of_prime_arity hp (Nat.lt_of_succ_le hcard) ht
    exact ⟨p, c, hc⟩
  have cyclicToWNU : Cy → W := by
    rintro ⟨n, c, hcPoly, hc⟩
    exact ⟨n, c, hcPoly, hc.isWNU⟩
  have wnuToTaylor : W → T := by
    rintro ⟨n, w, hwPoly, hw⟩
    exact ⟨n, w, hwPoly, hw.isTaylor⟩
  have cyclicToSiggers : Cy → S := by
    rintro ⟨n, c, hcPoly, hc⟩
    obtain ⟨slots, hs⟩ := hc.exists_siggers_minor
    exact ⟨_, D.isPolymorphism_comp hcPoly (fun i => D.isPolymorphism_projection (slots i)), hs⟩
  have siggersToTaylor : S → T := by
    rintro ⟨s, hsPoly, hs⟩
    exact ⟨4, s, hsPoly, hs.isTaylor⟩
  exact ⟨⟨taylorToCyclic, wnuToTaylor ∘ cyclicToWNU⟩,
    ⟨cyclicToWNU ∘ taylorToCyclic, wnuToTaylor⟩,
    ⟨cyclicToSiggers ∘ taylorToCyclic, siggersToTaylor⟩⟩

end TopicsUA.CSP.Template
