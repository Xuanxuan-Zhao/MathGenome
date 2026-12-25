import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_06_Formula
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_Gram
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones

namespace JointGeometry.GEO13_D03_06_Formula

open MvPolynomial BoundedGram
open Specs.JointGeometry.GEO13_D03_06_Formula (RationalPolynomial TestPolynomial)

noncomputable section

abbrev Variable := Specs.JointGeometry.GEO13_D03_06_Formula.Variable
abbrev SquareIdentity := @Specs.JointGeometry.GEO13_D03_06_Formula.SquareIdentity
abbrev HasBoundedIdentity := @Specs.JointGeometry.GEO13_D03_06_Formula.HasBoundedIdentity
abbrev residual := @Specs.JointGeometry.GEO13_D03_06_Formula.residual
abbrev equations := @Specs.JointGeometry.GEO13_D03_06_Formula.equations
abbrev nonnegativeTest := @Specs.JointGeometry.GEO13_D03_06_Formula.nonnegativeTest
abbrev positiveTest := @Specs.JointGeometry.GEO13_D03_06_Formula.positiveTest
abbrev Realizes := @Specs.JointGeometry.GEO13_D03_06_Formula.Realizes
abbrev decodedSquare := @Specs.JointGeometry.GEO13_D03_06_Formula.decodedSquare

theorem squareDegrees_bounded :
    Specs.JointGeometry.GEO13_D03_06_Formula.squareDegrees_bounded := by
  intro R _ n k m q
  refine ⟨Finset.univ.sup (fun b => Finset.univ.sup fun j => (q b j).totalDegree), ?_⟩
  intro b j
  exact (Finset.le_sup (f := fun j => (q b j).totalDegree) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun b => Finset.univ.sup fun j => (q b j).totalDegree)
      (Finset.mem_univ b))

theorem boundedIdentity_iff_exists :
    Specs.JointGeometry.GEO13_D03_06_Formula.boundedIdentity_iff_exists := by
  classical
  intro R _ n k p g
  constructor
  · rintro ⟨s₀, ⟨m₀, q₀, h₀⟩, s, hs, hp⟩
    choose m q heq using hs
    let sizes (b : Option (Fin k)) : ℕ := b.elim m₀ m
    let squares (b : Option (Fin k)) : Fin (sizes b) → MvPolynomial (Fin n) R :=
      Option.rec q₀ q b
    obtain ⟨B, hB⟩ := squareDegrees_bounded squares
    refine ⟨B, sizes, squares, hB, ?_⟩
    change p = (∑ j, q₀ j ^ 2) + ∑ i, (∑ j, q i j ^ 2) * g i
    simpa only [h₀, heq] using hp
  · rintro ⟨B, m, q, _, h⟩
    exact ⟨∑ j, q none j ^ 2, ⟨m none, q none, rfl⟩, fun i => ∑ j, q (some i) j ^ 2,
      fun i => ⟨m (some i), q (some i), rfl⟩, h⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {n k B : ℕ}

private theorem map_ofCoefficients {A S : Type*} [CommSemiring A] [CommSemiring S]
    (v : A →+* S) (c : Index n B → A) :
    MvPolynomial.map v (ofCoefficients c) = ofCoefficients (v ∘ c) := by
  simp [ofCoefficients, map_sum]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem equations_iff_map_residual_eq_zero (f : RationalPolynomial n)
    (g : Fin k → RationalPolynomial n) (l : ℚ) (v : TestPolynomial n k B →+* R) :
    (∀ e ∈ equations B f g l, v e = 0) ↔
      MvPolynomial.map v (residual B f g l) = 0 := by
  let r := residual B f g l
  change (∀ e ∈ r.support.val.map r.coeff, v e = 0) ↔ MvPolynomial.map v r = 0
  constructor
  · intro h
    ext d
    rw [coeff_map]
    change v (r.coeff d) = 0
    by_cases hd : d ∈ r.support
    · exact h _ (Multiset.mem_map_of_mem r.coeff hd)
    · rw [notMem_support_iff.mp hd, map_zero]
  · intro h e he
    obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp he
    simpa only [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using congrArg (fun p => p.coeff d) h

private theorem map_residual (f : RationalPolynomial n)
    (g : Fin k → RationalPolynomial n) (l : ℚ) (z : Variable n k B → R) :
    let v := eval₂Hom (Rat.castHom R) z
    MvPolynomial.map v (residual B f g l) =
      (MvPolynomial.map (Rat.castHom R) f - C (l : R)) -
        ((∑ j, decodedSquare z none j ^ 2) +
          ∑ i, (∑ j, decodedSquare z (some i) j ^ 2) * MvPolynomial.map (Rat.castHom R) (g i)) := by
  intro v
  have hC : v.comp C = Rat.castHom R := by
    ext r
    exact eval₂_C _ _ _
  have hq (b : Option (Fin k)) (j : Fin (Nat.choose (n + B) n)) :
      MvPolynomial.map v (ofCoefficients (fun e : Index n B => X (Sum.inl ((b, j), e)))) =
        decodedSquare z b j := by
    rw [map_ofCoefficients]
    congr 1
    funext e
    exact eval₂_X _ _ _
  have hl : v (C l) = (l : R) := eval₂Hom_C _ _ _
  simp only [residual, Specs.JointGeometry.GEO13_D03_06_Formula.residual, map_sub, map_add,
    map_sum, map_mul, map_pow, hq, map_map, hC, map_C, hl]

theorem realizes_iff_decoded :
    Specs.JointGeometry.GEO13_D03_06_Formula.realizes_iff_decoded := by
  intro R _ _ _ n k B f g l ε z
  have hdegree (b : Option (Fin k)) (j : Fin (Nat.choose (n + B) n)) :
      (decodedSquare z b j).totalDegree ≤ B :=
    coefficientDegree _
  simp only [hdegree, implies_true, true_and]
  change (let v := eval₂Hom (Rat.castHom R) z
          (∀ e ∈ equations B f g l, v e = 0) ∧
          (∀ i, 0 ≤ v (nonnegativeTest B g i)) ∧ 0 < v (positiveTest k B f l ε)) ↔ _
  simp only [equations_iff_map_residual_eq_zero, map_residual, sub_eq_zero]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ (∀ i, 0 ≤ MvPolynomial.eval (z ∘ Sum.inr)
    (MvPolynomial.map (Rat.castHom R) (g i))) ∧ _)
  simp only [Specs.JointGeometry.GEO13_D03_06_Formula.SquareIdentity,
    nonnegativeTest, Specs.JointGeometry.GEO13_D03_06_Formula.nonnegativeTest,
    positiveTest, Specs.JointGeometry.GEO13_D03_06_Formula.positiveTest,
    map_sub, coe_eval₂Hom, eval₂_rename, eval₂_C, Rat.coe_castHom, Rat.cast_add, eval_map, sub_pos]

theorem exists_realizes_iff :
    Specs.JointGeometry.GEO13_D03_06_Formula.exists_realizes_iff := by
  intro R _ _ _ _ n k B f g l ε
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hB, hId, ha, hgap⟩ := (realizes_iff_decoded f g l ε z).mp hz
    exact ⟨⟨fun _ => Nat.choose (n + B) n, decodedSquare z, hB, hId⟩,
      z ∘ Sum.inr, ha, hgap⟩
  · rintro ⟨⟨m, q, hB, hId⟩, a, ha, hgap⟩
    have existsCompressed (b : Option (Fin k)) :=
      compressSquares (q b) (hB b)
    choose w hwB hwSum using existsCompressed
    let z : Variable n k B → R :=
      Sum.elim (fun slot => (w slot.1.1 slot.1.2).coeff (exponent slot.2)) a
    have hz (b j) : decodedSquare z b j = w b j :=
      coefficientExpansion (w b j) (hwB b j)
    refine ⟨z, (realizes_iff_decoded f g l ε z).mpr ⟨?_, ?_, ha, hgap⟩⟩
    · intro b j
      change (decodedSquare z b j).totalDegree ≤ B
      rw [hz]
      exact hwB b j
    · change _ = (∑ j, decodedSquare z none j ^ 2) +
        ∑ i, (∑ j, decodedSquare z (some i) j ^ 2) * MvPolynomial.map (Rat.castHom R) (g i)
      simp_rw [hz, ← hwSum]
      exact hId

theorem realized_lower_bound :
    Specs.JointGeometry.GEO13_D03_06_Formula.realized_lower_bound := by
  intro R _ _ _ n k B f g l ε z hz a ha
  obtain ⟨_, hId, _, _⟩ := (realizes_iff_decoded f g l ε z).mp hz
  have hs (b : Option (Fin k)) : 0 ≤ ∑ j, (MvPolynomial.eval a (decodedSquare z b j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply sub_nonneg.mp
  change _ = _ at hId
  have h := congrArg (MvPolynomial.eval a) hId
  simp only [map_sub, map_add, map_sum, map_mul, map_pow, eval_C] at h
  rw [h]
  exact add_nonneg (hs none) (Finset.sum_nonneg fun i _ => mul_nonneg (hs (some i)) (ha i))

end

end JointGeometry.GEO13_D03_06_Formula
