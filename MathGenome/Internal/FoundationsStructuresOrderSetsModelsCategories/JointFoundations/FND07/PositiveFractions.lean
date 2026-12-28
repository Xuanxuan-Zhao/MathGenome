import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PositiveFractions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C02_02

namespace JointFoundations.FND07.PositiveFractions

universe u v

private theorem denom_ne (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : Pair R) :
    algebraMap R K p.2.val ≠ 0 := by
  exact fun h => p.2.property.ne' (IsFractionRing.to_map_eq_zero_iff.mp h)

theorem unit_pos (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b) :
    0 < (1 : R) := by
  rcases lt_or_gt_of_ne (one_ne_zero : (1 : R) ≠ 0) with h | h
  · have hn := neg_pos.mpr h
    simpa using prod _ _ hn hn
  · exact h

theorem positive_rep (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    Function.Surjective (evalPair (R := R) K) := by
  intro z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
  rcases lt_or_gt_of_ne (nonZeroDivisors.ne_zero hb) with h | h
  · refine ⟨(-a, ⟨-b, neg_pos.mpr h⟩), ?_⟩
    simp [evalPair]
  · exact ⟨(a, ⟨b, h⟩), rfl⟩

theorem eval_eq_iff (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p q : Pair R) :
    evalPair K p = evalPair K q ↔ p.1 * q.2.val = q.1 * p.2.val := by
  unfold evalPair
  rw [div_eq_div_iff (denom_ne R K p) (denom_ne R K q), ← map_mul, ← map_mul]
  exact (IsFractionRing.injective R K).eq_iff

theorem quotient_equiv (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ e : Quotient (balance R) ≃ K, ∀ p : Pair R, e (Quotient.mk (balance R) p) = evalPair K p := by
  let f : Quotient (balance R) → K := Quotient.lift (evalPair K)
    (fun p q h => (eval_eq_iff R K p q).2 h)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      obtain ⟨p, rfl⟩ := FND01.C02_02.projection_surjective (balance R) x
      obtain ⟨q, rfl⟩ := FND01.C02_02.projection_surjective (balance R) y
      intro h
      exact Quotient.sound ((eval_eq_iff R K p q).1 h)
    · intro z
      obtain ⟨p, hp⟩ := positive_rep R K z
      exact ⟨Quotient.mk (balance R) p, hp⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

theorem eval_add (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b) (p q : Pair R) :
    evalPair K p + evalPair K q =
      evalPair K ((p.1 * q.2.val + q.1 * p.2.val, ⟨p.2.val * q.2.val, prod _ _ p.2.property q.2.property⟩) : Pair R) := by
  simp only [evalPair, map_add, map_mul]
  rw [div_add_div _ _ (denom_ne R K p) (denom_ne R K q),
    mul_comm (algebraMap R K p.2.val) (algebraMap R K q.1)]

theorem eval_mul (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b) (p q : Pair R) :
    evalPair K p * evalPair K q =
      evalPair K ((p.1 * q.1, ⟨p.2.val * q.2.val, prod _ _ p.2.property q.2.property⟩) : Pair R) := by
  simp only [evalPair, map_mul, div_mul_div_comm]

theorem eval_neg (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : Pair R) :
    -evalPair K p = evalPair K (-p.1, p.2) := by
  simp [evalPair, neg_div]

theorem eval_inv_pos (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : Pair R) (ha : 0 < p.1) :
    (evalPair K p)⁻¹ = evalPair K ((p.2.val, ⟨p.1, ha⟩) : Pair R) := by
  simp [evalPair]

theorem eval_inv_neg (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p : Pair R) (ha : p.1 < 0) :
    (evalPair K p)⁻¹ = evalPair K ((-p.2.val, ⟨-p.1, neg_pos.mpr ha⟩) : Pair R) := by
  simp [evalPair]

theorem eval_base (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (h : 0 < (1 : R)) (a : R) :
    evalPair K ((a, ⟨1, h⟩) : Pair R) = algebraMap R K a := by
  simp [evalPair]

end JointFoundations.FND07.PositiveFractions
