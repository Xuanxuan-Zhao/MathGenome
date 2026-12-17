import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DenseCube
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.NormalizeData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BasisProbability
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SwitchCube

open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace ArithmeticShiftLaws.DenseCube

open MeasureTheory ProbabilityTheory
open CoreSpec MaxDetScaleSpec BalancedColour.Specs BandDetectionSpec
  BinExperimentSpec SwitchLawSpec SwitchCubeSpec SwitchDominationSpec NormalizeDataSpec
  BasisProbability

noncomputable section
open Classical

private abbrev BinPair := ℕ × ℤ × ℕ

private def pairsEquiv (k : ℕ) : (Fin k → BinPair) ≃ PairSample k where
  toFun z := (fun i => (z i).2.1, fun i => (z i).1, fun i => (z i).2.2)
  invFun y i := (y.2.1 i, y.1 i, y.2.2 i)
  left_inv z := by
    funext i
    simp
  right_inv y := by cases y; rfl

private def pairFailure {k d : ℕ} (edge : BinPair → Row d) (η : ℝ)
    (direction : Row d) : Set (PairSample k) :=
  {y | (pairsEquiv k).symm y ∈
    BasisFailure (fun i (z : Fin k → BinPair) => edge (z i)) (η / (2 * d)) ∪
    ProjectionFailure (fun i (z : Fin k → BinPair) => edge (z i)) η direction}

private theorem productFailure {k d D : ℕ} (hk : k = d * (D + 1))
    (hd : 0 < d) (hD : 0 < D) {η : ℝ} (hη : 0 < η) (δ : ℝ≥0)
    (ν : Fin k → PMF BinPair) (edge : BinPair → Row d) (direction : Row d)
    (hspread : ∀ i v, ‖v‖ = 1 →
      (∑' q : BinPair, if |⟪v, edge q⟫_ℝ| ≤ η then ν i q else 0) < (δ : ℝ≥0∞)) :
    (∑' y : PairSample k, if y ∈ pairFailure edge η direction then
      ∏ i, ν i ((pairsEquiv k).symm y i) else 0) ≤
      (↑(d * k.choose d + k : ℕ) : ℝ≥0∞) * δ := by
  subst k
  let k := d * (D + 1)
  let μi (i : Fin k) := (ν i).toMeasure
  let μ := Measure.pi μi
  let X (i : Fin k) (z : Fin k → BinPair) := edge (z i)
  have hmeas : Measurable edge := measurable_of_countable _
  have hX : ∀ i, Measurable (X i) := fun i => hmeas.comp (measurable_pi_apply i)
  have hI : iIndepFun X μ := iIndepFun_pi (fun _ => hmeas.aemeasurable)
  have hcount : ∀ i, ∃ S : Set (Row d), S.Countable ∧ ∀ᵐ z ∂μ, X i z ∈ S :=
    fun i => ⟨Set.range edge, Set.countable_range edge, Filter.Eventually.of_forall
      fun z => ⟨z i, rfl⟩⟩
  have hs : Spread μ X η δ := by
    intro i v hv
    let A : Set BinPair := {q | |⟪v, edge q⟫_ℝ| ≤ η}
    have hA : MeasurableSet A := A.to_countable.measurableSet
    have he : μ {z | |⟪v, X i z⟫_ℝ| ≤ η} = μi i A :=
      (MeasureTheory.measurePreserving_eval μi i).measure_preimage hA.nullMeasurableSet
    rw [he, show μi i A = (ν i).toMeasure A from rfl, PMF.toMeasure_apply _ hA]
    exact hspread i v hv
  let U := BasisFailure X (η / (2 * d)) ∪ ProjectionFailure X η direction
  have hU : MeasurableSet U := U.to_countable.measurableSet
  have hb := basisFailureBound μ hd hD X η δ hη hX hI hcount hs
  have hp : μ (ProjectionFailure X η direction) ≤ (k : ℝ≥0∞) * δ := by
    by_cases hz : direction = 0
    · simp [hz, ProjectionFailure]
    · exact projectionFailureBound μ hd hD X η δ hη hs direction hz
  have hsum : (∑' y : PairSample k, if y ∈ pairFailure edge η direction then
      ∏ i, ν i ((pairsEquiv k).symm y i) else 0) = μ U := by
    rw [← (pairsEquiv k).tsum_eq, ← Measure.tsum_indicator_apply_singleton μ U hU]
    refine tsum_congr fun z => ?_
    have hz : μ {z} = ∏ i, ν i (z i) := by
      rw [Measure.pi_singleton]
      exact Finset.prod_congr rfl fun i _ => (ν i).toMeasure_apply_singleton _ (measurableSet_singleton _)
    simp only [pairFailure, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    change (if z ∈ U then ∏ i, ν i (z i) else 0) = _
    rw [Set.indicator_apply, hz]
  rw [hsum]
  refine (measure_union_le _ _).trans ((add_le_add hb hp).trans_eq ?_)
  simp only [k, Nat.cast_add, Nat.cast_mul, add_mul]

private def sampleEquiv (k : ℕ) : (SwitchSample k × (Fin k → ℕ)) ≃ (ℕ × PairSample k) where
  toFun z := (z.1.1, z.1.2.1, z.1.2.2, z.2)
  invFun z := ((z.1, z.2.1, z.2.2.1), z.2.2.2)
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl

private theorem existsGoodSample {k : ℕ} {N : ℕ} {β ε C : ℝ} {P : Finset ℕ}
    {Q : Fin k → Finset ℕ} {w : ℝ → ℝ} {E : Finset ℕ}
    (doubled : PMF (SwitchSample k × (Fin k → ℕ)))
    (hmass : ∀ x m', doubled (x, m') =
      switchDoubleMass N β P Q w x m' / ∑' t, switchMass N β P Q w t)
    (hcube : (ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2)) ^ (2 ^ k) ≤
      ∑' z : SwitchSample k × (Fin k → ℕ),
        if ∀ e, cubeVertex z.1 z.2 e ∈ E then doubled z else 0)
    (hdom : PairDomination N β P Q w C) (bad : Set (PairSample k))
    (hsmall : ENNReal.ofReal C * (∑' y : PairSample k, if y ∈ bad then
      ∏ i, binJoint (Q i) w (y.2.1 i) (y.1 i) (y.2.2 i) else 0) <
      (ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2)) ^ (2 ^ k)) :
    ∃ x m', doubled (x, m') ≠ 0 ∧ (∀ e, cubeVertex x m' e ∈ E) ∧
      (x.2.1, x.2.2, m') ∉ bad := by
  by_contra! h
  apply (not_lt_of_ge hcube)
  refine lt_of_le_of_lt ?_ hsmall
  refine le_trans ?_ (hdom bad)
  rw [← (sampleEquiv k).symm.tsum_eq]
  let swap : ℕ × PairSample k ≃ PairSample k × ℕ := Equiv.prodComm _ _
  rw [← swap.symm.tsum_eq, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ bad
  · simp only [hy, ite_true]
    refine ENNReal.tsum_le_tsum fun r => ?_
    change (if ∀ e, cubeVertex (r, y.1, y.2.1) y.2.2 e ∈ E then
      doubled ((r, y.1, y.2.1), y.2.2) else 0) ≤
      switchDoubleMass N β P Q w (r, y.1, y.2.1) y.2.2 / ∑' t, switchMass N β P Q w t
    split_ifs
    · rw [hmass]
    · exact bot_le
  · simp only [hy, ite_false]
    apply le_of_eq
    apply ENNReal.tsum_eq_zero.mpr
    intro r
    change (if ∀ e, cubeVertex (r, y.1, y.2.1) y.2.2 e ∈ E then
      doubled ((r, y.1, y.2.1), y.2.2) else 0) = 0
    split_ifs with he
    · by_contra hnz
      exact hy (h _ _ hnz he)
    · rfl

private theorem conditional_support {Q : Finset ℕ} {w : ℝ → ℝ} {b : ℤ} {m : ℕ}
    (hm : binConditional Q w b m ≠ 0) : 0 < m ∧ SupportedOnPrimes m Q := by
  by_cases hb : binMass Q w b = 0
  · have h : m = 1 := by by_contra hn; exact hm (by simp [BinExperimentSpec.binConditional, hb, hn])
    subst m
    refine ⟨by omega, fun p hp hdiv => ?_⟩
    exact (hp.ne_one (Nat.dvd_one.mp hdiv)).elim
  · have h : 0 < m ∧ SupportedOnPrimes m Q := by
      by_contra hn
      exact hm (by simp [BinExperimentSpec.binConditional, hb, BinExperimentSpec.colourMass, hn])
    exact h

private theorem primeContribution_mul {d : ℕ} (P : Finset ℕ) (a : ℕ → Row d)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    primeContribution P a (u * v) = primeContribution P a u + primeContribution P a v := by
  simp only [BinExperimentSpec.primeContribution, CoreSpec.primeExponent, Nat.factorization_mul hu.ne' hv.ne',
    Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

private theorem primeContribution_prod {ι : Type*} {d : ℕ} (P : Finset ℕ) (a : ℕ → Row d)
    (S : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ S, 0 < m i) :
    primeContribution P a (∏ i ∈ S, m i) = ∑ i ∈ S, primeContribution P a (m i) := by
  simp only [BinExperimentSpec.primeContribution, CoreSpec.primeExponent,
    Nat.factorization_prod_apply (fun i hi => (hm i hi).ne'), Finset.sum_smul]
  exact Finset.sum_comm

private def mulLinear {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Row d →ₗ[ℝ] Row d where
  toFun := matrixMul B
  map_add' x y := by
    ext i
    exact congrFun (Matrix.mulVec_add B x.ofLp y.ofLp) i
  map_smul' c x := by
    ext i
    exact congrFun (Matrix.mulVec_smul B c x.ofLp) i

private theorem vertex_data {k d N : ℕ} {P Q : Finset ℕ}
    (hQ : Q ⊆ N.primesLE) (hP : P = N.primesLE \ Q)
    (a : ℕ → Row d) (B : Matrix (Fin d) (Fin d) ℝ)
    (x : SwitchSample k) (m' : Fin k → ℕ)
    (hr : 0 < x.1) (ha : Avoids x.1 P)
    (hm : ∀ i, 0 < x.2.2 i ∧ SupportedOnPrimes (x.2.2 i) P)
    (hm' : ∀ i, 0 < m' i ∧ SupportedOnPrimes (m' i) P)
    (e : Fin k → Bool) (hn : cubeVertex x m' e ∈ Finset.Icc 1 N) :
    primePart Q (cubeVertex x m' e) = x.1 ∧
      matrixMul B (primeContribution P a (cubeVertex x m' e)) =
        matrixMul B (primeContribution P a (cubeVertex x m' (fun _ => false))) +
          ∑ i, if e i then
            matrixMul B (primeContribution P a (m' i) - primeContribution P a (x.2.2 i))
          else 0 := by
  let m (e : Fin k → Bool) (i : Fin k) := if e i then m' i else x.2.2 i
  have hpos (e : Fin k → Bool) (i : Fin k) : 0 < m e i := by
    unfold m
    split <;> first | exact (hm i).1 | exact (hm' i).1
  have hsup : SupportedOnPrimes x.1 Q := by
    intro p hp hdiv
    have hd : p ∣ cubeVertex x m' e := hdiv.trans (dvd_mul_right _ _)
    have hpN := (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hn).1; omega) hd).trans
      (Finset.mem_Icc.mp hn).2
    have hmem := Nat.mem_primesLE.mpr ⟨hpN, hp⟩
    by_contra h
    exact ha p (hP.symm ▸ Finset.mem_sdiff.mpr ⟨hmem, h⟩) hdiv
  have hav : Avoids (∏ i, m e i) Q := by
    intro p hp hdiv
    have hp' := (Nat.mem_primesLE.mp (hQ hp)).2
    obtain ⟨i, _, hi⟩ := (hp'.prime.dvd_finsetProd_iff (m e)).mp hdiv
    have hi' : p ∈ P := by
      unfold m at hi
      split at hi
      · exact (hm' i).2 p hp' hi
      · exact (hm i).2 p hp' hi
    exact (Finset.mem_sdiff.mp (hP ▸ hi')).2 hp
  constructor
  · exact (primeParts_unique Q (cubeVertex x m' e) x.1 (∏ i, m e i)
      (fun p hp => (Nat.mem_primesLE.mp (hQ hp)).2)
      (by have := (Finset.mem_Icc.mp hn).1; omega) rfl hsup hav).1.symm
  · let F := primeContribution P a
    let L := mulLinear B
    have hv (b : Fin k → Bool) : matrixMul B (F (cubeVertex x m' b)) =
        L (F x.1) + ∑ i, L (F (m b i)) := by
      change L (F (x.1 * ∏ i, m b i)) = _
      dsimp only [F]
      rw [primeContribution_mul P a hr (Finset.prod_pos fun i _ => hpos b i),
        primeContribution_prod P a _ _ (fun i _ => hpos b i), map_add, map_sum]
    rw [hv e, hv (fun _ => false), add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change L (F (m e i)) = L (F (x.2.2 i)) +
      (if e i then L (F (m' i) - F (x.2.2 i)) else 0)
    cases he : e i <;> simp [m, he, map_sub]

theorem denseCube : DenseCubeSpec.denseCubeStatement := by
  intro N D m ε α β ηmin M V w initial a data hN hD hε hαβ hβ hηmin hw
    hsmooth hd P scale E hE hcard direction
  let k := scale.k
  let Q := colourPrimes scale.colour
  let F := primeContribution P data.coordinates.labels
  let edge (q : BinPair) := matrixMul data.B (F q.2.2 - F q.1)
  let bad := pairFailure (k := k) edge scale.η direction
  let δ : ℝ≥0 := ⟨scale.δ, scale.δ_pos.le⟩
  have hη := lt_of_lt_of_le hηmin scale.η_ge
  have hQ (i : Fin k) : IsPrimeSet (Q i) :=
    fun p hp => scale.split.1 p ((scale.split.2.1 p).2 ⟨i, hp⟩)
  choose ν hν using fun i : Fin k => (binLaw (Q i) w (hQ i) hw).2.2.2
  have hspread (i : Fin k) (v : Row data.d) (hv : ‖v‖ = 1) :
      (∑' q : BinPair, if |⟪v, edge q⟫_ℝ| ≤ scale.η then ν i q else 0) < (δ : ℝ≥0∞) := by
    have hν' (q : BinPair) : ν i q = binJoint (Q i) w q.1 q.2.1 q.2.2 :=
      hν i q.1 q.2.1 q.2.2
    simp_rw [hν']
    have hδ : ENNReal.ofReal scale.δ = (δ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := δ)
    rw [← hδ]
    exact scale.spread i v hv
  have hf := productFailure scale.k_eq hd hD hη δ ν edge direction hspread
  have hprod : (∑' y : PairSample k, if y ∈ bad then
      ∏ i, binJoint (Q i) w (y.2.1 i) (y.1 i) (y.2.2 i) else 0) ≤
      (↑(data.d * k.choose data.d + k : ℕ) : ℝ≥0∞) * δ := by
    convert hf using 1
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ bad
    · simp only [hy, ite_true]
      have hy' : y ∈ pairFailure edge scale.η direction := hy
      rw [ite_eq_left hy']
      exact Finset.prod_congr rfl fun i _ => (hν i (y.2.1 i) (y.1 i) (y.2.2 i)).symm
    · have hy' : y ∉ pairFailure edge scale.η direction := hy
      simp only [hy, hy', ite_false]
  have hcut (p : ℕ) (hp : p ∈ P) : (p : ℝ) ≤ (N : ℝ) ^ α :=
    (BalancedColour.mem_primePool.mp hp).2.1
  obtain ⟨_, doubled, _, hmass, _, hcube⟩ :=
    SwitchCube.switchCube N α β ε P Q w hN hε hαβ hcut scale.split hw hsmooth E hE hcard
  have hsmall : ENNReal.ofReal scale.C₀ *
      ((↑(data.d * k.choose data.d + k : ℕ) : ℝ≥0∞) * δ) <
      (ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2)) ^ (2 ^ k) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul scale.C₀_pos.le, ← mul_assoc]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 scale.small
  obtain ⟨x, m', hx, he, hg⟩ := existsGoodSample doubled hmass hcube scale.domination bad
    (lt_of_le_of_lt (by gcongr) hsmall)
  have hmass_ne : switchMass N β P Q w x ≠ 0 := by
    intro hz
    exact hx (by rw [hmass]; simp [SwitchLawSpec.switchDoubleMass, hz])
  have hcond (i : Fin k) : binConditional (Q i) w (x.2.1 i) (m' i) ≠ 0 := by
    intro hz
    have hp : (∏ j, binConditional (Q j) w (x.2.1 j) (m' j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact hx (by rw [hmass]; simp [SwitchLawSpec.switchDoubleMass, hp])
  have hxdata : 0 < x.1 ∧ Avoids x.1 P ∧
      ∀ i, 0 < x.2.2 i ∧ SupportedOnPrimes (x.2.2 i) (Q i) := by
    rcases x with ⟨r, b, first⟩
    simp only [SwitchLawSpec.switchMass] at hmass_ne
    split at hmass_ne
    · rename_i h
      exact ⟨h.1, h.2.1, h.2.2.2.2⟩
    · exact False.elim (hmass_ne rfl)
  have hpool : P = N.primesLE \ data.exceptions :=
    NormalizeData.primePool_eq_primesLE_sdiff hN (by linarith) data.large_subset
  have liftSupport {t : ℕ} {i : Fin k} (ht : SupportedOnPrimes t (Q i)) :
      SupportedOnPrimes t P := fun p hp hdiv => (scale.split.2.1 p).2 ⟨i, ht p hp hdiv⟩
  refine ⟨x, m', fun e => ⟨he e, ?_⟩, ?_, ?_⟩
  · exact vertex_data data.exceptions_subset hpool _ _ x m' hxdata.1 hxdata.2.1
      (fun i => ⟨(hxdata.2.2 i).1, liftSupport (hxdata.2.2 i).2⟩)
      (fun i => ⟨(conditional_support (hcond i)).1, liftSupport (conditional_support (hcond i)).2⟩)
      e (hE (he e))
  · intro S hS
    by_contra hb
    exact hg (Or.inl ⟨S, hS, hb⟩)
  · intro i
    by_contra! hp
    exact hg (Or.inr ⟨i, hp⟩)

end
end ArithmeticShiftLaws.DenseCube
