import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdeals
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

namespace OrdinaryV89.SexticSieveDefs

open LocalUniformity.Eisenstein
open scoped BigOperators

noncomputable section

def sixthPowerFree : Spec.sixthPowerFreeType := Spec.sixthPowerFreeValue

def columns : Spec.columnsType := Spec.columnsValue

def component : Spec.componentType := Spec.componentValue

def radical : Spec.radicalType := Spec.radicalValue

def matrix : Spec.matrixType := Spec.matrixValue

def sieveNorm : Spec.sieveNormType := Spec.sieveNormValue

def hypothesis : Spec.hypothesisType := Spec.hypothesisValue

def dualBound : Spec.dualBoundType := Spec.dualBoundValue

def commonRadical : Spec.commonRadicalType := Spec.commonRadicalValue

def matchingRadical : Spec.matchingRadicalType := Spec.matchingRadicalValue

def differingRadical : Spec.differingRadicalType := Spec.differingRadicalValue

def radicalOutside : Spec.radicalOutsideType := Spec.radicalOutsideValue

def conductor : Spec.conductorType := Spec.conductorValue

def conductorNorm : Spec.conductorNormType := Spec.conductorNormValue

def sharedPart : Spec.sharedPartType := Spec.sharedPartValue

def linearPart : Spec.linearPartType := Spec.linearPartValue

def higherPart : Spec.higherPartType := Spec.higherPartValue

def inBlock : Spec.inBlockType := Spec.inBlockValue

def blockScale : Spec.blockScaleType := Spec.blockScaleValue

def reducedScale : Spec.reducedScaleType := Spec.reducedScaleValue

def dualScale : Spec.dualScaleType := Spec.dualScaleValue

def coefficientMass : Spec.coefficientMassType := Spec.coefficientMassValue

theorem columns_finite : Spec.columnsFinite := by
  intro S B
  exact (ZCount.ideals_up_to_finite B).subset fun _ hb => hb.2.2

theorem sieve_norm_empty : Spec.sieveNormEmpty := by
  classical
  intro S A B hempty
  have hm : Spec.matrixValue S A B = 0 := by
    ext m b
    rcases hempty with hm | hb
    · exact (hm.false m).elim
    · exact (hb.false b).elim
  unfold Spec.sieveNormValue
  split
  · rename_i h
    let _ : Finite (Spec.columnsValue S A) := h.1
    let _ : Finite (Spec.columnsValue S B) := h.2
    let _ := Fintype.ofFinite (Spec.columnsValue S A)
    let _ := Fintype.ofFinite (Spec.columnsValue S B)
    simp [hm, LinearEquiv.map_zero]
  · rfl

theorem radical_eq_components : Spec.radicalComponents := by
  classical
  intro b hb
  let s := (SexticIdeals.prime_ideal_factorization b).1.toFinset
  have hs (P : Ideal Integer) : P ∈ s ↔ idealValuation P b ≠ 0 := by
    simp [s, Function.mem_support]
  have hrad : Spec.radicalValue b = ∏ P ∈ s, P ^ min 1 (idealValuation P b) := by
    unfold Spec.radicalValue idealRadical
    apply finprod_eq_prod_of_mulSupport_subset
    intro P hP
    apply (hs P).2
    intro hv
    exact hP (by simp [hv])
  have hcomponent (j : Fin 5) : Spec.componentValue b j =
      ∏ P ∈ s, if idealValuation P b = j.val + 1 then P else 1 := by
    unfold Spec.componentValue
    simp only [Set.mem_ofPred_eq, finprod_eq_if]
    apply finprod_eq_prod_of_mulSupport_subset
    intro P hP
    apply (hs P).2
    intro hv
    exact hP (by simp [hv])
  rw [hrad]
  simp_rw [hcomponent]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun P hP => ?_
  have hv : 0 < idealValuation P b := Nat.pos_of_ne_zero ((hs P).1 hP)
  let j : Fin 5 := ⟨idealValuation P b - 1, by have := hb P; omega⟩
  have hj : idealValuation P b = j.val + 1 := by
    change idealValuation P b = idealValuation P b - 1 + 1
    omega
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [ite_eq_left hj, min_eq_left hv, pow_one]
  · intro i _ hij
    apply ite_eq_right
    intro hi
    apply hij
    apply Fin.ext
    omega

end

end OrdinaryV89.SexticSieveDefs
