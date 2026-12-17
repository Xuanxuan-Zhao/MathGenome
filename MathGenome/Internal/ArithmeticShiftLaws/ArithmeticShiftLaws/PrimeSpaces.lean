import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeSpaces
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EvaluationBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace ArithmeticShiftLaws

open Module Set Submodule

noncomputable section

abbrev PrimeSliceIndex := PrimeSpacesSpec.PrimeSliceIndex
abbrev primeSlice := PrimeSpacesSpec.primeSlice
abbrev ForcedPrime := PrimeSpacesSpec.ForcedPrime
abbrev primeSliceSpan := PrimeSpacesSpec.primeSliceSpan
abbrev primeUnitLine := PrimeSpacesSpec.primeUnitLine
abbrev PrimeSpace := PrimeSpacesSpec.PrimeSpace
abbrev primeSpaceLabel := PrimeSpacesSpec.primeSpaceLabel
abbrev primeSpaceUnit := PrimeSpacesSpec.primeSpaceUnit
abbrev primeSpaceToSlice := PrimeSpacesSpec.primeSpaceToSlice

theorem forcedPrimes_finite (F : ℕ → ℂ) (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0) :
    {p | ForcedPrime F p}.Finite := by
  obtain ⟨n, hn, hFn⟩ := hF
  apply (finite_Iic n).subset
  intro p hp
  change ForcedPrime F p at hp
  apply Nat.le_of_dvd hn
  by_contra h
  let x : PrimeSliceIndex p := ⟨⟨n, hn⟩, h⟩
  apply hFn
  simpa [primeSlice, PrimeSpacesSpec.primeSlice, x] using congrFun hp.2 x

theorem primeSliceSpan_rank_le (F : ℕ → ℂ) (p r : ℕ) (hp : p.Prime)
    (hr : coprimeRank F ≤ (r : ℕ∞)) :
    Module.rank ℂ (primeSliceSpan F p) ≤ (r : Cardinal) := by
  apply rank_span_le_of_finite_evaluations (primeSlice F p) r
  intro m n a x
  let rows : Fin m → ℕ+ := fun i => ⟨p ^ a i, pow_pos hp.pos _⟩
  let cols : Fin n → ℕ+ := fun j => (x j).val
  have hadm : Admissible rows cols :=
    fun i j => (hp.coprime_pow_of_not_dvd (m := a i) (x j).property).symm
  have havoid : ∀ j, Avoids (cols j : ℕ) ∅ := by
    intro j q hq
    simp at hq
  have hb : ((rectangleMatrix F rows cols).rank : ℕ∞) ≤ coprimeRank F := by
    unfold coprimeRank CoreSpec.coprimeRank CoreSpec.restrictedCoprimeRank
    exact le_iSup_of_le m (le_iSup_of_le n (le_iSup_of_le rows (le_iSup_of_le cols
      (le_iSup_of_le ⟨hadm, havoid⟩ le_rfl))))
  exact ENat.natCast_le_natCast.mp (hb.trans hr)

theorem primeSliceSpan_finite (F : ℕ → ℂ) (p r : ℕ) (hp : p.Prime)
    (hr : coprimeRank F ≤ (r : ℕ∞)) :
    FiniteDimensional ℂ (primeSliceSpan F p) :=
  Module.rank_lt_aleph0_iff.mp <| (primeSliceSpan_rank_le F p r hp hr).trans_lt
    Cardinal.natCast_lt_aleph0

theorem primeSpace_finite (F : ℕ → ℂ) (p r : ℕ) (hp : p.Prime)
    (hr : coprimeRank F ≤ (r : ℕ∞)) : FiniteDimensional ℂ (PrimeSpace F p) := by
  let := primeSliceSpan_finite F p r hp hr
  infer_instance

theorem primeSpace_finrank_le (F : ℕ → ℂ) (p r : ℕ) (hp : p.Prime)
    (hr : coprimeRank F ≤ (r : ℕ∞)) : Module.finrank ℂ (PrimeSpace F p) ≤ r + 1 := by
  let := primeSliceSpan_finite F p r hp hr
  change Module.finrank ℂ (primeSliceSpan F p × primeUnitLine F p) ≤ r + 1
  rw [Module.finrank_prod]
  apply Nat.add_le_add
  · exact (FiniteDimensional.finrank_le_iff_rank_le).mpr (primeSliceSpan_rank_le F p r hp hr)
  · simpa using LinearMap.finrank_le_finrank_of_injective (primeUnitLine F p).subtype_injective

@[simp] theorem primeSpaceToSlice_label (F : ℕ → ℂ) (p ν : ℕ) :
    primeSpaceToSlice F p (primeSpaceLabel F p ν) = primeSlice F p ν :=
  rfl

theorem primeSpaceUnit_ne_zero (F : ℕ → ℂ) (p : ℕ) : primeSpaceUnit F p ≠ 0 := by
  classical
  intro h
  by_cases hslice : primeSlice F p 0 = 0
  · have hcoord := congrArg (fun x : PrimeSpace F p => (x.2 : ℂ)) h
    change (if 0 = 0 ∧ primeSlice F p 0 = 0 then (1 : ℂ) else 0) = 0 at hcoord
    simp [hslice] at hcoord
  · apply hslice
    simpa [primeSpaceUnit, PrimeSpacesSpec.primeSpaceUnit] using
      congrArg (primeSpaceToSlice F p) h

theorem primeSpaceLabel_span (F : ℕ → ℂ) (p : ℕ) :
    span ℂ (range (primeSpaceLabel F p)) = ⊤ := by
  classical
  let S := span ℂ (range (primeSpaceLabel F p))
  have mem_label (ν : ℕ) : primeSpaceLabel F p ν ∈ S := subset_span (mem_range_self ν)
  have mem_left (x : primeSliceSpan F p) : ((x, 0) : PrimeSpace F p) ∈ S := by
    obtain ⟨x, hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ν, rfl⟩ := hy
      by_cases h : ν = 0 ∧ primeSlice F p 0 = 0
      · obtain ⟨rfl, h0⟩ := h
        have hz : (⟨primeSlice F p 0, subset_span (mem_range_self 0)⟩ : primeSliceSpan F p) = 0 := Subtype.ext h0
        rw [hz]
        exact S.zero_mem
      · convert mem_label ν using 1
        exact Prod.ext rfl (Subtype.ext (by simp [PrimeSpacesSpec.primeSpaceLabel, h]))
    | zero => exact S.zero_mem
    | add y z hy hz iy iz =>
      convert S.add_mem iy iz using 1
      exact Prod.ext (Subtype.ext rfl) (zero_add 0).symm
    | smul c y hy iy =>
      convert S.smul_mem c iy using 1
      exact Prod.ext (Subtype.ext rfl) (smul_zero c).symm
  have mem_right (z : primeUnitLine F p) : ((0, z) : PrimeSpace F p) ∈ S := by
    by_cases h : primeSlice F p 0 = 0
    · have heq : (z : ℂ) • primeSpaceLabel F p 0 = ((0, z) : PrimeSpace F p) := by
        apply Prod.ext
        · apply Subtype.ext
          change (z : ℂ) • primeSlice F p 0 = 0
          simp [h]
        · apply Subtype.ext
          change (z : ℂ) • (if 0 = 0 ∧ primeSlice F p 0 = 0 then (1 : ℂ) else 0) = z
          simp [h]
      rw [← heq]
      exact S.smul_mem _ (mem_label 0)
    · have hz : z = 0 := by
        apply Subtype.ext
        have hmem := z.property
        simpa [primeUnitLine, PrimeSpacesSpec.primeUnitLine, h] using hmem
      rw [hz]
      exact S.zero_mem
  refine top_unique ?_
  rintro ⟨x, z⟩ _
  simpa using S.add_mem (mem_left x) (mem_right z)

theorem exists_primeSpace_basis (F : ℕ → ℂ) (p : ℕ) :
    ∃ (s : Set ℕ) (b : Basis s ℂ (PrimeSpace F p)),
      0 ∈ s ∧ ∀ i : s, b i = primeSpaceLabel F p i := by
  let u := primeSpaceLabel F p
  have hi : LinearIndepOn ℂ u ({0} : Set ℕ) :=
    (linearIndepOn_singleton_iff ℂ).mpr (primeSpaceUnit_ne_zero F p)
  have hsub : ({0} : Set ℕ) ⊆ univ := subset_univ _
  have hspan : span ℂ (range (fun i : hi.extend hsub => u i)) = ⊤ := by
    rw [← Set.image_eq_range, hi.span_image_extend_eq_span_image hsub, Set.image_univ]
    exact primeSpaceLabel_span F p
  refine ⟨hi.extend hsub, Basis.mk (hi.linearIndepOn_extend hsub) hspan.ge,
    hi.subset_extend hsub (mem_singleton _), ?_⟩
  intro i
  exact Basis.mk_apply _ _ i

theorem primeSlice_relation (F : ℕ → ℂ) (p : ℕ) (c : ℕ →₀ ℂ)
    (h : Finsupp.linearCombination ℂ (primeSpaceLabel F p) c = 0) :
    Finsupp.linearCombination ℂ (primeSlice F p) c = 0 := by
  have hcomp : (primeSpaceToSlice F p) ∘ primeSpaceLabel F p = primeSlice F p :=
    funext (primeSpaceToSlice_label F p)
  simpa only [LinearMap.map_finsupp_linearCombination, hcomp, map_zero] using
    congrArg (primeSpaceToSlice F p) h

end

end ArithmeticShiftLaws
