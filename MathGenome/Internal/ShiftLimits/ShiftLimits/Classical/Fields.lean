import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Fields
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFields
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFrobenius
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPolynomialEuler

open Polynomial
open scoped Polynomial BigOperators

namespace ShiftLimits.Classical.Fields

open Specs.ShiftLimits.Classical.Fields

universe u v

theorem polynomialDivision : PolynomialDivision.{u} :=
  OrdinaryV89.ApFields.polynomialDivision

theorem polynomialBezout : PolynomialBezout.{u} :=
  OrdinaryV89.ApFields.polynomialBezout

theorem monicFactorization : MonicFactorization.{u} :=
  OrdinaryV89.ApFields.monicFactorization

theorem polynomialCRT : PolynomialCRT.{u, v} :=
  OrdinaryV89.ApFields.polynomialCRT

theorem irreducibleQuotient : IrreducibleQuotient.{u} :=
  OrdinaryV89.ApFields.irreducibleQuotient

theorem finiteSplittingField : FiniteSplittingField.{u} :=
  OrdinaryV89.ApFields.finiteSplittingField

theorem commonFiniteSplittingField : CommonFiniteSplittingField.{u, v} :=
  OrdinaryV89.ApFields.commonFiniteSplittingField

theorem addPowCharacteristic : AddPowCharacteristic.{u} :=
  OrdinaryV89.ApFields.addPowCharacteristic

theorem finiteFieldRoots : FiniteFieldRoots :=
  OrdinaryV89.ApFields.finiteFieldRoots

theorem finiteFieldFrobenius : FiniteFieldFrobenius :=
  OrdinaryV89.ApFields.finiteFieldFrobenius

theorem frobeniusFactorization : FrobeniusFactorization.{u} :=
  OrdinaryV89.ApFrobenius.frobeniusFactorization

theorem frobeniusPeriod : FrobeniusPeriod.{u} :=
  OrdinaryV89.ApFrobenius.frobeniusPeriod

theorem finiteFieldNorm : FiniteFieldNorm :=
  OrdinaryV89.ApFrobenius.finiteFieldNorm

theorem localFactorExpansion : LocalFactorExpansion.{u, v} :=
  OrdinaryV89.ApPolynomialEuler.localFactorExpansion

theorem eulerExpansion : EulerExpansion.{u, v} :=
  OrdinaryV89.ApPolynomialEuler.eulerExpansion

theorem termwiseDifferentiation : TermwiseDifferentiation.{u, v} :=
  OrdinaryV89.ApPolynomialEuler.termwiseDifferentiation

theorem eulerProductRule : EulerProductRule.{u, v} :=
  OrdinaryV89.ApPolynomialEuler.eulerProductRule

theorem geometricFactor : GeometricFactor.{u, v} :=
  OrdinaryV89.ApPolynomialEuler.geometricFactor

theorem commonSplittingExtension : CommonSplittingExtension.{u, v} := by
  classical
  intro K _ ι _ f
  let s := Finset.univ.filter (fun i => f i ≠ 0)
  let g := ∏ i ∈ s, f i
  change Module.Finite K g.SplittingField ∧
    ∀ i, ((f i).map (algebraMap K g.SplittingField)).Splits
  refine ⟨inferInstance, fun i => ?_⟩
  by_cases hi : f i = 0
  · simp [hi, Splits.zero]
  · have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => (Finset.mem_filter.mp hj).2
    have hdiv : f i ∣ g := Finset.dvd_prod_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact (SplittingField.splits g).of_dvd (Polynomial.map_ne_zero hg)
      (map_dvd (Polynomial.mapRingHom _) hdiv)

theorem finiteFieldInSplittingExtension : FiniteFieldInSplittingExtension.{u} := by
  intro p n hp hn L _ _
  let f : (ZMod p)[X] := X ^ (p ^ n) - X
  change (f.map (algebraMap (ZMod p) L)).Splits → _
  intro hs
  let e : GaloisField p n →ₐ[ZMod p] L := SplittingField.lift f hs
  have hsplit : (f.map (algebraMap (ZMod p) (GaloisField p n))).Splits :=
    SplittingField.splits f
  have hroots : f.rootSet (GaloisField p n) = Set.univ := (finiteFieldRoots p n hn).2.2.1
  have he : Set.range e = f.rootSet L := by
    simpa only [hroots, Set.image_univ] using hsplit.image_rootSet e
  refine ⟨e, he, fun P α hP hα => ?_⟩
  have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn hp.out.one_lt
  rw [he, mem_rootSet_of_ne hf]
  simpa only [f, map_sub, aeval_X_pow, aeval_X, sub_eq_zero] using
    frobeniusPeriod p P α hP hα n

theorem irreducibleSplitsInFiniteField : IrreducibleSplitsInFiniteField := by
  intro p n hp hn P hP
  let F := GaloisField p n
  let f : (ZMod p)[X] := X ^ (p ^ n) - X
  change ((P.map (algebraMap (ZMod p) F)).Splits ↔ P.natDegree ∣ n) ∧
    ((∃ α : F, aeval α P = 0) ↔ P.natDegree ∣ n)
  have hdvd : P.natDegree ∣ n ↔ P ∣ f := by
    simpa only [f, Nat.card_zmod] using hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
  have hsplit : P.natDegree ∣ n → (P.map (algebraMap (ZMod p) F)).Splits := by
    intro h
    have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn hp.out.one_lt
    exact (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf)
      (map_dvd (Polynomial.mapRingHom (algebraMap (ZMod p) f.SplittingField)) (hdvd.mp h))
  have hroot : (P.map (algebraMap (ZMod p) F)).Splits → ∃ α : F, aeval α P = 0 := by
    intro h
    have hdeg : (P.map (algebraMap (ZMod p) F)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (degree_pos_of_irreducible hP).ne'
    simpa only [eval_map_algebraMap] using h.exists_eval_eq_zero hdeg
  have hperiod : (∃ α : F, aeval α P = 0) → P.natDegree ∣ n := by
    rintro ⟨α, hα⟩
    have hroots : f.rootSet F = Set.univ := (finiteFieldRoots p n hn).2.2.1
    have hmem : α ∈ f.rootSet F := hroots ▸ trivial
    have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn hp.out.one_lt
    rw [mem_rootSet_of_ne hf] at hmem
    apply (frobeniusPeriod p P α hP hα n).mp
    simpa only [f, map_sub, aeval_X_pow, aeval_X, sub_eq_zero] using hmem
  exact ⟨⟨fun h => hperiod (hroot h), hsplit⟩, ⟨hperiod, fun h => hroot (hsplit h)⟩⟩

end ShiftLimits.Classical.Fields
