import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ProductCycle
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.EToWords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrbitWords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs

open Filter
open scoped BigOperators ENat Topology

namespace OrdinaryV89

universe u

private theorem j_of_n {b : ArithmeticSequence} (hN : N b) : J.{u} b := by
  intro k F
  exact piecewise_of_wordCancellation _ (fun n _ => affineProduct_oneBounded F (n : ℤ))
    (hN k F)

theorem e_to_j : ProductCycleSpec.eToJStatement.{u} := by
  intro b hE
  exact j_of_n (e_to_words b hE)

theorem j_to_m : ProductCycleSpec.jToMStatement.{u} := by
  intro b hb hm hJ Y _ _ _ T hT hzero f a ha P hP
  let F : MixedAffineFamily b 1 :=
    { arity_pos := Nat.one_pos
      forms := fun _ => ⟨1, 0, Nat.one_pos⟩
      factors := fun _ => b
      first_factor := rfl
      oneBounded := fun _ => hb
      multiplicative := fun _ => hm
      distinct_ratios := fun _ _ _ => Subsingleton.elim _ _ }
  have hprod (n : ℕ) (hn : 0 < n) :
      affineProduct F.forms F.factors (n : ℤ) = b n := by
    simp only [affineProduct, Fin.prod_univ_one, F, AffineForm.eval,
      Nat.cast_one, one_mul, add_zero]
    simpa using zeroExtend_positive b (n : ℤ) (Int.natCast_pos.mpr hn)
  refine (hJ 1 F Y T hT hzero f a ha P hP).congr fun n => ?_
  unfold piecewiseAverage
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  congr 1
  funext y
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hmem : i ∈ LocalUniformity.initialSegment n := by
    rw [← (P n).cover]
    exact Finset.mem_biUnion.mpr ⟨I, hI, hi⟩
  dsimp only
  rw [hprod i (Finset.mem_Icc.mp hmem).1]

private theorem punit_zeroEntropy :
    LocalUniformity.HasZeroOrbitBallEntropy (id : PUnit.{u + 1} → PUnit.{u + 1}) := by
  intro δ hδ ε hε
  apply Eventually.of_forall
  intro m
  let S : Finset PUnit.{u + 1} := {PUnit.unit}
  have hcover : (Set.univ : Set PUnit.{u + 1}) ⊆
      ⋃ x ∈ S, LocalUniformity.orbitBall id m δ x := by
    intro y _
    refine Set.mem_iUnion₂.mpr ⟨PUnit.unit, by simp [S], ?_⟩
    apply (LocalUniformity.mem_orbitBall id m hδ _ _).mpr
    intro j _
    rw [Subsingleton.elim y PUnit.unit, dist_self]
    exact hδ
  have hcard : LocalUniformity.orbitBallCoverNumber
      (id : PUnit.{u + 1} → PUnit.{u + 1}) δ m ≤ 1 := by
    unfold LocalUniformity.orbitBallCoverNumber
    exact (iInf_le_of_le S (iInf_le _ hcover)).trans (by simp [S])
  exact (ENat.toENNReal_mono hcard).trans (by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hε.le (Nat.cast_nonneg m))))

theorem j_to_e : ProductCycleSpec.jToEStatement.{u} := by
  intro b hJ k _ F
  let B : ArithmeticSequence := fun n => affineProduct F.forms F.factors (n : ℤ)
  have hM : M.{u} B := hJ k F
  have h := uniformOrbit_of_piecewise B hM (id : PUnit.{u + 1} → PUnit.{u + 1})
    continuous_id punit_zeroEntropy (ContinuousMap.const _ (1 : ℂ))
  apply (prefixAverage_tendsto_iff_nat B).mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [ciSup_unique, orbitAverage, ContinuousMap.const_apply, mul_one,
    prefixAverage, prefixIndices, Nat.floor_natCast, Complex.ofReal_natCast] using h

theorem n_to_e : ProductCycleSpec.nToEStatement := by
  intro b hN
  -- For the constant observable on the singleton system, the orbit words
  -- are the all-ones words. The word-to-piecewise estimate absorbs the endpoints.
  exact j_to_e.{0} b (j_of_n hN)

theorem e_iff_j : ProductCycleSpec.eIffJStatement.{u} := by
  intro b
  exact ⟨e_to_j b, j_to_e b⟩

end OrdinaryV89
