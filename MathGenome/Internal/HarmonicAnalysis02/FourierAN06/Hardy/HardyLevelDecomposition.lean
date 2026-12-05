import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.HardyLevelDecomposition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.LocalizedTests
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.WhitneyPartition
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Analytic.IteratedFDeriv
import MathGenome.Internal.MultivariableAnalysis.D04.C03.FactorialBridge
import Mathlib.Analysis.Normed.Operator.Extend
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyFixedMaximal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.ScalarLpDuality
import Mathlib.Order.Interval.Set.Infinite

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff Topology BigOperators

namespace FourierAN06.Hardy.HardyLevelDecomposition

open RealHardyDefinitions Whitney
open ExpandedFA.PartIV.HardyWhitney (DyadicCube)

variable {d N m : ℕ}

theorem height_pos (k : ℤ) : 0 < height k := by
  unfold height
  positivity

theorem level_isOpen (N : ℕ) (f : Tempered d) (k : ℤ) :
    IsOpen (level N f k) := by
  unfold level
  rw [grandMaximal_superlevel]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => Metric.isOpen_ball

theorem level_antitone (N : ℕ) (f : Tempered d) : Antitone (level N f) := by
  intro k l hkl x hx
  change ENNReal.ofReal (height k) < grandMaximal N f x
  apply lt_of_le_of_lt _ hx
  exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) hkl)

private theorem integral_power_lt_top {p : ℝ} (hp : 0 < p) (f : Tempered d)
    (hf : IsHardy p N f) : (∫⁻ x, grandMaximal N f x ^ p ∂volume) < ⊤ :=
  (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp)).mp hf

theorem volume_level_le {p : ℝ} (hp : 0 < p) (f : Tempered d) (k : ℤ) :
    volume (level N f k) ≤
      (∫⁻ x, grandMaximal N f x ^ p ∂volume) / (ENNReal.ofReal (height k)) ^ p := by
  have hs : 0 < ENNReal.ofReal (height k) := ENNReal.ofReal_pos.mpr (height_pos k)
  refine (measure_mono (t := {x | (ENNReal.ofReal (height k)) ^ p ≤
    grandMaximal N f x ^ p}) ?_).trans
      (meas_ge_le_lintegral_div ((grandMaximal_measurable N f).pow_const p).aemeasurable
        (ENNReal.rpow_pos_of_nonneg hs hp.le).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
  intro x hx
  exact ENNReal.rpow_le_rpow hx.le hp.le

theorem volume_level_lt_top {p : ℝ} (hp : 0 < p) (f : Tempered d)
    (hf : IsHardy p N f) (k : ℤ) : volume (level N f k) < ⊤ := by
  exact (volume_level_le (N := N) hp f k).trans_lt <|
    ENNReal.div_lt_top (integral_power_lt_top hp f hf).ne
      (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (height_pos k)) hp.le).ne'

private def emptyPartition (d : ℕ) : Partition d :=
  { cubes := ∅
    weight := fun Q => False.elim Q.property }

private theorem emptyPartition_estimates (U : Opens (Euclidean d))
    (hU : (U : Set (Euclidean d)) = ∅) (c C b : ℝ) (A : ℕ → ℝ) (J : ℕ) :
    PartitionEstimates U (emptyPartition d) c C b A J := by
  have : IsEmpty (emptyPartition d).cubes := ⟨fun Q => Q.property⟩
  have hUempty (x : Euclidean d) (hx : x ∈ U) : False := by
    change x ∈ (U : Set (Euclidean d)) at hx
    rw [hU] at hx
    exact hx
  have : IsEmpty U := ⟨fun x => hUempty x x.property⟩
  refine
    { countable := Set.countable_empty
      cover := by rw [hU]; simp
      disjoint := by simp [emptyPartition, Set.Pairwise]
      measurable := isEmptyElim
      volume_cube := isEmptyElim
      compact_inside := isEmptyElim
      locally_finite := fun x => isEmptyElim x
      overlap := fun x => ⟨Set.toFinite _, ?_⟩
      distance := isEmptyElim
      smooth := isEmptyElim
      support := isEmptyElim
      nonnegative := isEmptyElim
      unity := fun x hx => (hUempty x hx).elim
      positive_on_cube := isEmptyElim
      derivatives := isEmptyElim }
  have hset : {Q : (emptyPartition d).cubes | x ∈ star Q.val} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun Q => isEmptyElim Q
  rw [hset, Set.ncard_empty]
  exact Nat.zero_le J

private theorem emptyFine_nested (W : Partition d) (C : ℝ) (J : ℕ) :
    NestedEstimates W (emptyPartition d) C J := by
  have : IsEmpty (emptyPartition d).cubes := ⟨fun Q => Q.property⟩
  exact ⟨isEmptyElim, isEmptyElim⟩

/-- The same Whitney construction can be used at every integer level. -/
theorem exists_levelGeometry (d : ℕ) (hd : 0 < d) :
    ∃ (c C b : ℝ) (A : ℕ → ℝ) (J : ℕ),
      0 < c ∧ 0 < C ∧ 0 < b ∧ (∀ k, 0 < A k) ∧ 0 < J ∧
        ∀ (p : ℝ) (N : ℕ), 0 < p → ∀ f : Tempered d, IsHardy p N f →
          Nonempty (LevelGeometry N f c C b A J) := by
  classical
  obtain ⟨c, C, b, A, J, hc, hC, hb, hA, hJ, choosePartition, hpart, hnested⟩ :=
    exists_partition d hd
  refine ⟨c, C, b, A, J, hc, hC, hb, hA, hJ, ?_⟩
  intro p N hp f hf
  let U (k : ℤ) : Opens (Euclidean d) := ⟨level N f k, level_isOpen N f k⟩
  let eligible (k : ℤ) (hk : (level N f k).Nonempty) : EligibleOpen d :=
    ⟨U k, (level_isOpen N f k).measure_pos volume hk, volume_level_lt_top hp f hf k⟩
  let W (k : ℤ) : Partition d :=
    if hk : (level N f k).Nonempty then choosePartition (eligible k hk)
    else emptyPartition d
  refine ⟨{
    region := U
    region_eq := fun _ => rfl
    finite_measure := volume_level_lt_top hp f hf
    partition := W
    empty_cubes := ?_
    estimates := ?_
    nested := ?_ }⟩
  · intro k hk
    have hn : ¬ (level N f k).Nonempty := by simp [hk]
    rw [show W k = emptyPartition d by exact dite_eq_right hn]
    rfl
  · intro k
    by_cases hk : (level N f k).Nonempty
    · rw [show W k = choosePartition (eligible k hk) by exact dite_eq_left hk]
      exact hpart (eligible k hk)
    · rw [show W k = emptyPartition d by exact dite_eq_right hk]
      exact emptyPartition_estimates (U k) (Set.not_nonempty_iff_eq_empty.mp hk) c C b A J
  · intro k l hkl
    by_cases hl : (level N f l).Nonempty
    · have hk := hl.mono (level_antitone N f hkl)
      rw [show W k = choosePartition (eligible k hk) by exact dite_eq_left hk,
        show W l = choosePartition (eligible l hl) by exact dite_eq_left hl]
      exact hnested (eligible k hk) (eligible l hl) (level_antitone N f hkl)
    · rw [show W l = emptyPartition d by exact dite_eq_right hl]
      exact emptyFine_nested (W k) C J

theorem side_pos (Q : DyadicCube d) : 0 < Q.side := by
  unfold DyadicCube.side
  positivity

private theorem tsum_volume_cubes {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
    {f : Tempered d} (W : LevelGeometry N f c C b A J) (k : ℤ) :
    (∑' Q : (W.partition k).cubes, volume (halfOpenCube Q.val)) =
      volume (W.region k : Set (Euclidean d)) := by
  have := Set.Countable.to_subtype (W.estimates k).countable
  rw [← (W.estimates k).cover]
  exact (measure_iUnion (fun Q R h => (W.estimates k).disjoint Q.property R.property
    (fun he => h (Subtype.ext he))) (W.estimates k).measurable).symm

theorem sum_cube_sizes {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
    {f : Tempered d} (W : LevelGeometry N f c C b A J) (k : ℤ) :
    HasSum (fun Q : (W.partition k).cubes => Q.val.side ^ d)
      (volume (level N f k)).toReal := by
  have hv (Q : (W.partition k).cubes) :
      (volume (halfOpenCube Q.val)).toReal = Q.val.side ^ d := by
    rw [(W.estimates k).volume_cube, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (side_pos Q.val).le]
  have hsum := tsum_volume_cubes W k
  have hfin := ENNReal.summable_toReal (hsum ▸ (W.finite_measure k).ne)
  rw [← W.region_eq k, ← hsum, ENNReal.tsum_toReal_eq (fun Q => by
    rw [(W.estimates k).volume_cube]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  simpa only [hv] using hfin.hasSum

theorem cube_size_le_level {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
    {f : Tempered d} (W : LevelGeometry N f c C b A J) (k : ℤ)
    (Q : (W.partition k).cubes) :
    Q.val.side ^ d ≤ (volume (level N f k)).toReal := by
  exact (sum_cube_sizes W k).tsum_eq ▸
    (sum_cube_sizes W k).summable.le_tsum Q (fun R _ => pow_nonneg (side_pos R.val).le d)

theorem height_tendsto_atTop : Tendsto height atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (n : ℤ)] with k hk
  exact hn.le.trans <| by
    simpa only [height, zpow_natCast] using
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk

theorem height_tendsto_atBot : Tendsto height atBot (𝓝 0) := by
  have h := height_tendsto_atTop.comp (tendsto_neg_atBot_atTop : Tendsto
    (fun k : ℤ => -k) atBot atTop)
  have hi : Tendsto (fun k : ℤ => (height (-k))⁻¹) atBot (𝓝 0) := h.inv_tendsto_atTop
  unfold height
  simpa only [height, zpow_neg, inv_inv] using hi

theorem volume_level_toReal_le {p : ℝ} (hp : 0 < p) (f : Tempered d)
    (hf : IsHardy p N f) (k : ℤ) :
    (volume (level N f k)).toReal ≤
      (∫⁻ x, grandMaximal N f x ^ p ∂volume).toReal * height k ^ (-p) := by
  have hfin := ENNReal.div_lt_top (integral_power_lt_top hp f hf).ne
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (height_pos k)) hp.le).ne'
  have h := ENNReal.toReal_mono hfin.ne (volume_level_le (N := N) hp f k)
  rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow] at h
  simpa only [
    ENNReal.toReal_ofReal (height_pos k).le,
    Real.rpow_neg (height_pos k).le, div_eq_mul_inv] using h

theorem volume_level_tendsto_zero {p : ℝ} (hp : 0 < p) (f : Tempered d)
    (hf : IsHardy p N f) :
    Tendsto (fun k => (volume (level N f k)).toReal) atTop (𝓝 0) := by
  let M := (∫⁻ x, grandMaximal N f x ^ p ∂volume).toReal
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) (volume_level_toReal_le hp f hf)
  simpa only [mul_zero, Function.comp_def] using
    ((tendsto_rpow_neg_atTop hp).comp height_tendsto_atTop).const_mul M

private theorem tail_exponent_lt {p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    0 < p * (1 + ((cancellationOrder d p + 1 : ℕ) : ℝ) / (d : ℝ)) - 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := Nat.lt_floor_add_one ((d : ℝ) * (1 / p - 1))
  change (d : ℝ) * (1 / p - 1) < (cancellationOrder d p : ℝ) + 1 at h
  have h' : 1 / p - 1 < ((cancellationOrder d p : ℝ) + 1) / (d : ℝ) :=
    (lt_div_iff₀ hd').mpr (by rw [mul_comm]; exact h)
  have hp' : (1 / p) * p = 1 := div_mul_cancel₀ _ hp.ne'
  push_cast
  nlinarith [mul_lt_mul_of_pos_right h' hp]

theorem dyadic_level_tail {p : ℝ} (hd : 0 < d) (hp : 0 < p) (f : Tempered d)
    (hf : IsHardy p N f) :
    Tendsto (fun k => height k * (volume (level N f k)).toReal ^
      (1 + ((cancellationOrder d p + 1 : ℕ) : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
  let s : ℝ := 1 + ((cancellationOrder d p + 1 : ℕ) : ℝ) / (d : ℝ)
  let M := (∫⁻ x, grandMaximal N f x ^ p ∂volume).toReal
  have hs : 0 ≤ s := by dsimp [s]; positivity
  refine squeeze_zero (g := fun k => M ^ s * height k ^ (-(p * s - 1)))
    (fun k => mul_nonneg (height_pos k).le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (fun k => ?_) ?_
  · have ht := (height_pos k).le
    calc
      height k * (volume (level N f k)).toReal ^ s
        ≤ height k * (M * height k ^ (-p)) ^ s := by
          gcongr
          exact volume_level_toReal_le hp f hf k
      _ = M ^ s * height k ^ (-(p * s - 1)) := by
        rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg ht _),
          ← Real.rpow_mul ht, ← mul_assoc, mul_comm (height k) (M ^ s), mul_assoc]
        congr 1
        calc
          height k * height k ^ (-p * s) = height k ^ (1 : ℝ) * height k ^ (-p * s) := by
            rw [Real.rpow_one]
          _ = height k ^ (-(p * s - 1)) := by
            rw [← Real.rpow_add (height_pos k)]
            congr 1
            ring
  · simpa only [mul_zero, Function.comp_def, s] using ((tendsto_rpow_neg_atTop (tail_exponent_lt hd hp)).comp
      height_tendsto_atTop).const_mul (M ^ s)

theorem bounded_parts_tendsto_zero (g : ℤ → BoundedFunction d) (K : ℝ)
    (h : ∀ k, ‖g k‖ ≤ K * height k) :
    Tendsto (fun k => ofBounded (g k)) atBot (𝓝 0) := by
  let : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  have hg : Tendsto g atBot (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _) h (by simpa using height_tendsto_atBot.const_mul K)
  let L : BoundedFunction d →L[ℂ] Tempered d :=
    Lp.toTemperedDistributionCLM ℂ volume ⊤
  simpa only [Function.comp_def, L, Lp.toTemperedDistributionCLM_apply, map_zero, ofBounded]
    using (L.continuous.tendsto 0).comp hg

section Gram

open scoped ComplexConjugate InnerProductSpace

private def referenceCube (d : ℕ) : Set (Euclidean d) :=
  {x | ∀ i, x i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)}

private theorem referenceCube_open : IsOpen (referenceCube d) := by
  have h := isOpen_set_pi (ι := Fin d) finite_univ (s := fun _ => Ioo (-(1 / 2) : ℝ) (1 / 2))
    (fun _ _ => isOpen_Ioo)
  simpa [referenceCube, Set.pi, Set.preimage] using h.preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous

private def referencePolynomial (a : Coefficients d m) (x : Euclidean d) : ℂ :=
  ∑ α, a α * monomial (fun i => (α.val i : ℕ)) x

private theorem referencePolynomial_continuous (a : Coefficients d m) :
    Continuous (referencePolynomial a) := by
  unfold referencePolynomial monomial Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial
  apply continuous_finsetSum _ fun α _ => continuous_const.mul (continuous_finsetProd _ ?_)
  intro i _
  exact (Complex.continuous_ofReal.comp
    ((continuous_apply i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous)).pow _

private def exponent (α : MultiIndex d m) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α.val i : ℕ)

private theorem exponent_injective : Function.Injective (exponent (d := d) (m := m)) := by
  intro α β h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrArg (fun e : Fin d →₀ ℕ => e i) h

private theorem referencePolynomial_eq_zero {a : Coefficients d m}
    (ha : EqOn (referencePolynomial a) 0 (referenceCube d)) : a = 0 := by
  classical
  let P : MvPolynomial (Fin d) ℂ := ∑ α, MvPolynomial.monomial (exponent α) (a α)
  let I : Set ℂ := Complex.ofReal '' Ioo (-(1 / 2) : ℝ) (1 / 2)
  have hI : I.Infinite :=
    (Set.Ioo_infinite (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)).image Complex.ofReal_injective.injOn
  have hP : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => I) (fun _ => hI)
    intro z hz
    have hz' : ∀ i, ∃ x : ℝ, x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ (x : ℂ) = z i :=
      fun i => hz i (mem_univ i)
    choose x hx hzx using hz'
    have heval := ha (x := WithLp.toLp 2 x) hx
    have hp (α : MultiIndex d m) :
        (exponent α).prod (fun i e => z i ^ e) = ∏ i, z i ^ (α.val i : ℕ) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    simp only [P, map_sum, MvPolynomial.eval_monomial, hp, map_zero]
    simpa only [hzx, referencePolynomial,
      Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial, Pi.zero_apply] using heval
  funext α
  have h := congrArg (fun p : MvPolynomial (Fin d) ℂ => p.coeff (exponent α)) hP
  change _ = (0 : ℂ) at h
  simpa [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, exponent_injective.eq_iff,
    eq_comm] using h

private theorem referencePolynomial_memLp (a : Coefficients d m) :
    MemLp (referencePolynomial a) 2 (volume.restrict (referenceCube d)) := by
  let K : Set (Euclidean d) :=
    (WithLp.ofLp) ⁻¹' (Set.pi univ (fun _ : Fin d => Icc (-(1 / 2) : ℝ) (1 / 2)))
  have hK : IsCompact K :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : referenceCube d ⊆ K := fun x hx i _ => Ioo_subset_Icc_self (hx i)
  have h := referencePolynomial_continuous a
  have hKi : IntegrableOn (fun x => ‖referencePolynomial a x‖ ^ 2) K volume :=
    (h.norm.pow 2).continuousOn.integrableOn_compact hK
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr (hKi.mono_set hsub)

private def referenceMap (d m : ℕ) :
    Coefficients d m →ₗ[ℂ] Lp ℂ 2 (volume.restrict (referenceCube d)) where
  toFun a := (referencePolynomial_memLp a).toLp (referencePolynomial a)
  map_add' a b := by
    have h : referencePolynomial (a + b) = referencePolynomial a + referencePolynomial b := by
      ext x
      simp [referencePolynomial, add_mul, Finset.sum_add_distrib]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (referencePolynomial_memLp (a + b)),
      MemLp.coeFn_toLp (referencePolynomial_memLp a),
      MemLp.coeFn_toLp (referencePolynomial_memLp b),
      Lp.coeFn_add ((referencePolynomial_memLp a).toLp (referencePolynomial a))
        ((referencePolynomial_memLp b).toLp (referencePolynomial b))] with x hx ha hb hab
    rw [hx, hab, Pi.add_apply, ha, hb]
    exact congrFun h x
  map_smul' c a := by
    have h : referencePolynomial (c • a) = c • referencePolynomial a := by
      ext x
      simp [referencePolynomial, Finset.mul_sum, mul_assoc]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (referencePolynomial_memLp (c • a)),
      MemLp.coeFn_toLp (referencePolynomial_memLp a),
      Lp.coeFn_smul c ((referencePolynomial_memLp a).toLp (referencePolynomial a))] with x hx ha hca
    rw [RingHom.id_apply, hx, hca, Pi.smul_apply, ha]
    exact congrFun h x

private theorem referenceMap_injective : Function.Injective (referenceMap d m) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro a ha
  have hrepr : ⇑(referenceMap d m a) =ᵐ[volume.restrict (referenceCube d)]
      referencePolynomial a := MemLp.coeFn_toLp (referencePolynomial_memLp a)
  rw [ha] at hrepr
  have h := hrepr.symm.trans (Lp.coeFn_zero ℂ 2 (volume.restrict (referenceCube d)))
  exact referencePolynomial_eq_zero <| Measure.eqOn_open_of_ae_eq h referenceCube_open
    (referencePolynomial_continuous a).continuousOn continuousOn_const

private theorem referenceMap_norm_sq (a : Coefficients d m) :
    ‖referenceMap d m a‖ ^ 2 = ∫ x in referenceCube d, ‖referencePolynomial a x‖ ^ 2 ∂volume := by
  let u := referenceMap d m a
  have hu := L2.integrable_inner (𝕜 := ℂ) u u
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change Complex.reCLM (∫ x in referenceCube d, inner ℂ (u x) (u x)) = _
  rw [← Complex.reCLM.integral_comp_comm hu]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (referencePolynomial_memLp a)] with x hx
  change Complex.re (inner ℂ (u x) (u x)) = _
  rw [inner_self_eq_norm_sq_to_K]
  have hh : ((‖u x‖ : ℂ) ^ (2 : ℕ)).re = ‖u x‖ ^ (2 : ℕ) := by
    exact_mod_cast (Complex.ofReal_re (‖u x‖ ^ (2 : ℕ)))
  exact hh.trans (congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) hx)

private theorem reference_energy (d m : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ a : Coefficients d m,
      ‖a‖ ^ 2 ≤ L * ∫ x in referenceCube d, ‖referencePolynomial a x‖ ^ 2 ∂volume := by
  obtain ⟨K, hK, hanti⟩ := (referenceMap d m).injective_iff_antilipschitz.mp
    referenceMap_injective
  refine ⟨(K : ℝ) ^ 2, by positivity, fun a => ?_⟩
  have h := hanti.le_mul_dist a 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h
  calc
    ‖a‖ ^ 2 ≤ ((K : ℝ) * ‖referenceMap d m a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, referenceMap_norm_sq]

private theorem scaledMonomial_continuous (Q : DyadicCube d) (α : MultiIndex d m) :
    Continuous (scaledMonomial Q α) := by
  unfold scaledMonomial
  refine continuous_finsetProd _ fun i _ => (Complex.continuous_ofReal.comp ?_).pow _
  exact (((continuous_apply i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous).sub
    continuous_const).mul continuous_const

theorem star_isCompact (Q : DyadicCube d) : IsCompact (star Q) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

private theorem compact_weight {Q : DyadicCube d} {ζ : Euclidean d → ℝ}
    (hζ : tsupport ζ ⊆ star Q) : HasCompactSupport ζ :=
  (star_isCompact Q).of_isClosed_subset (isClosed_tsupport ζ) hζ

private theorem weighted_integrable {ζ : Euclidean d → ℝ}
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ)
    {F : Euclidean d → ℂ} (hF : Continuous F) :
    Integrable (fun x => (ζ x : ℂ) * F x) volume :=
  (Complex.continuous_ofReal.comp hζ).mul hF |>.integrable_of_hasCompactSupport
    ((hc.comp_left (g := Complex.ofReal) (by simp)).mul_right)

private theorem gramEntry_integrable (Q : DyadicCube d) {ζ : Euclidean d → ℝ}
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ)
    (a : Coefficients d m) (α : MultiIndex d m) :
    Integrable (fun x => (ζ x : ℂ) * polynomial Q a x * conj (scaledMonomial Q α x)) volume := by
  simp only [mul_assoc]
  apply weighted_integrable hζ hc
  exact (polynomial_smooth Q a).continuous.mul
    (Complex.continuous_conj.comp (scaledMonomial_continuous Q α))

private def gramMap (Q : DyadicCube d) {ζ : Euclidean d → ℝ} (hζ : Continuous ζ)
    (hc : HasCompactSupport ζ) (m : ℕ) : Coefficients d m →ₗ[ℂ] Coefficients d m where
  toFun := normalizedGram Q ζ
  map_add' a b := by
    ext α
    have hab (x : Euclidean d) :
        polynomial Q (a + b) x = polynomial Q a x + polynomial Q b x := by
      simp [polynomial, add_mul, Finset.sum_add_distrib]
    simp only [normalizedGram, Pi.add_apply, hab, mul_add, add_mul]
    rw [integral_add (gramEntry_integrable Q hζ hc a α) (gramEntry_integrable Q hζ hc b α),
      mul_add]
  map_smul' t a := by
    ext α
    have hta (x : Euclidean d) : polynomial Q (t • a) x = t * polynomial Q a x := by
      simp [polynomial, Finset.mul_sum, mul_assoc]
    simp only [normalizedGram, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hta]
    have h (x : Euclidean d) :
        (ζ x : ℂ) * (t * polynomial Q a x) * conj (scaledMonomial Q α x) =
          t * ((ζ x : ℂ) * polynomial Q a x * conj (scaledMonomial Q α x)) := by ring
    simp_rw [h, integral_const_mul]
    ring

private def fromReference (Q : DyadicCube d) (z : Euclidean d) : Euclidean d :=
  Q.side • z + cubeCenter Q

private theorem polynomial_fromReference (Q : DyadicCube d) (a : Coefficients d m)
    (z : Euclidean d) : polynomial Q a (fromReference Q z) = referencePolynomial a z := by
  have h (i : Fin d) : ((fromReference Q z) i - Q.center i) * Q.side⁻¹ = z i := by
    change (Q.side * z i + Q.center i - Q.center i) * Q.side⁻¹ = z i
    rw [add_sub_cancel_right, mul_comm Q.side (z i), mul_assoc, mul_inv_cancel₀ (side_pos Q).ne', mul_one]
  simp only [polynomial, scaledMonomial, referencePolynomial, h, monomial,
    Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial]

private theorem fromReference_mem_halfOpenCube (Q : DyadicCube d) {z : Euclidean d}
    (hz : z ∈ referenceCube d) : fromReference Q z ∈ halfOpenCube Q := by
  rw [mem_halfOpenCube]
  intro i
  have h := hz i
  change -(1 / 2) < z i ∧ z i < 1 / 2 at h
  change Q.side * (Q.corner i : ℝ) ≤ Q.side * z i + Q.center i ∧
    Q.side * z i + Q.center i < Q.side * ((Q.corner i : ℝ) + 1)
  unfold DyadicCube.center
  constructor <;> nlinarith [mul_lt_mul_of_pos_left h.1 (side_pos Q),
    mul_lt_mul_of_pos_left h.2 (side_pos Q)]

private theorem integral_fromReference {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : DyadicCube d) (h : Euclidean d → F) :
    (∫ z, h (fromReference Q z) ∂volume) = (Q.side ^ d)⁻¹ • ∫ x, h x ∂volume := by
  let v : Euclidean d → F := fun x => h (x + cubeCenter Q)
  calc
    (∫ z, h (fromReference Q z) ∂volume) = ∫ z, v (Q.side • z) ∂volume := rfl
    _ = (Q.side ^ d)⁻¹ • ∫ x, v x ∂volume := by
      simpa only [finrank_euclideanSpace_fin] using
        Measure.integral_comp_smul_of_nonneg volume v Q.side (hR := (side_pos Q).le)
    _ = _ := congrArg ((Q.side ^ d)⁻¹ • ·) (integral_add_right_eq_self h (cubeCenter Q))

private theorem gram_energy_lower (Q : DyadicCube d) {ζ : Euclidean d → ℝ}
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (hnonneg : ∀ x, 0 ≤ ζ x)
    {b : ℝ} (hb : ∀ x ∈ halfOpenCube Q, b ≤ ζ x) (a : Coefficients d m) :
    b * (∫ x in referenceCube d, ‖referencePolynomial a x‖ ^ 2 ∂volume) ≤
      (Q.side ^ d)⁻¹ * ∫ x, ζ x * ‖polynomial Q a x‖ ^ 2 ∂volume := by
  let F : Euclidean d → ℝ := fun x => ζ x * ‖polynomial Q a x‖ ^ 2
  have hF : Integrable F volume :=
    (hζ.mul ((polynomial_smooth Q a).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      hc.mul_right
  have hFI : Integrable (fun z => F (fromReference Q z)) volume :=
    (hF.comp_add_right (cubeCenter Q)).comp_smul (side_pos Q).ne'
  change _ ≤ (Q.side ^ d)⁻¹ • (∫ x, F x ∂volume)
  rw [← integral_fromReference Q F, ← integral_const_mul,
    ← integral_indicator referenceCube_open.measurableSet]
  have href : IntegrableOn (fun x => b * ‖referencePolynomial a x‖ ^ 2)
      (referenceCube d) volume :=
    (referencePolynomial_memLp a).integrable_norm_pow (by decide) |>.const_mul b
  apply integral_mono (integrable_indicator_iff referenceCube_open.measurableSet |>.mpr href) hFI
  intro x
  by_cases hx : x ∈ referenceCube d
  · rw [Set.indicator_of_mem hx]
    change _ ≤ ζ (fromReference Q x) * ‖polynomial Q a (fromReference Q x)‖ ^ 2
    rw [polynomial_fromReference]
    exact mul_le_mul_of_nonneg_right (hb _ (fromReference_mem_halfOpenCube Q hx)) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (hnonneg _) (sq_nonneg _)

private theorem gram_energy_eq (Q : DyadicCube d) {ζ : Euclidean d → ℝ}
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (a : Coefficients d m) :
    (Q.side ^ d)⁻¹ * (∫ x, ζ x * ‖polynomial Q a x‖ ^ 2 ∂volume) =
      (∑ α, normalizedGram Q ζ a α * conj (a α)).re := by
  have he (α : MultiIndex d m) : normalizedGram Q ζ a α * conj (a α) =
      ((Q.side ^ d : ℝ)⁻¹ : ℂ) *
        ∫ x, (ζ x : ℂ) * polynomial Q a x * conj (scaledMonomial Q α x) * conj (a α) ∂volume := by
    rw [normalizedGram, mul_assoc, integral_mul_const]
  simp_rw [he, ← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun α _ => (gramEntry_integrable Q hζ hc a α).mul_const _)]
  have h (x : Euclidean d) :
      (∑ α, (ζ x : ℂ) * polynomial Q a x * conj (scaledMonomial Q α x) * conj (a α)) =
        ((ζ x * ‖polynomial Q a x‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = (ζ x : ℂ) * (polynomial Q a x * conj (polynomial Q a x)) := by
        have hp : conj (polynomial Q a x) =
            ∑ α, conj (a α) * conj (scaledMonomial Q α x) := by
          simp [polynomial]
        rw [hp, Finset.mul_sum]
        simp only [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro α _
        ring
      _ = _ := by rw [Complex.mul_conj']; push_cast; rfl
  simp_rw [h]
  rw [integral_complex_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem gram_coeff_bound (Q : DyadicCube d) (ζ : Euclidean d → ℝ)
    (a : Coefficients d m) :
    (∑ α, normalizedGram Q ζ a α * conj (a α)).re ≤
      (Fintype.card (MultiIndex d m) : ℝ) * (‖normalizedGram Q ζ a‖ * ‖a‖) := by
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _α : MultiIndex d m, ‖normalizedGram Q ζ a‖ * ‖a‖ := by
      exact Finset.sum_le_sum fun α _ => by
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A lower bound on the cutoff on the original cube controls the inverse of
the normalized Gram matrix uniformly over centers and side lengths. -/
theorem uniform_gram_inverse :
    Specs.FourierAN06.Hardy.HardyLevelDecomposition.UniformGramInverse := by
  intro d m b hb
  obtain ⟨L, hL, hRef⟩ := reference_energy d m
  let K := L * (Fintype.card (MultiIndex d m) + 1) / b
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun Q ζ hζ hs hn hbζ => ?_⟩
  have hc := compact_weight hs
  have hbound (a : Coefficients d m) : ‖a‖ ≤ K * ‖normalizedGram Q ζ a‖ := by
    by_cases ha : ‖a‖ = 0
    · rw [ha]
      exact mul_nonneg hK.le (norm_nonneg _)
    · have hpos := (norm_nonneg a).lt_of_ne (Ne.symm ha)
      have h1 := mul_le_mul_of_nonneg_left (hRef a) hb.le
      have h2 := mul_le_mul_of_nonneg_left (gram_energy_lower Q hζ hc hn hbζ a) hL.le
      have h3 : b * ‖a‖ ^ 2 ≤
          L * ((Fintype.card (MultiIndex d m) : ℝ) * (‖normalizedGram Q ζ a‖ * ‖a‖)) := by
        refine h1.trans ((mul_left_comm b L _).le.trans (h2.trans ?_))
        rw [gram_energy_eq Q hζ hc]
        exact mul_le_mul_of_nonneg_left (gram_coeff_bound Q ζ a) hL.le
      have h4 : (b * ‖a‖) * ‖a‖ ≤
          (L * (Fintype.card (MultiIndex d m) : ℝ) * ‖normalizedGram Q ζ a‖) * ‖a‖ := by
        simpa only [pow_two, mul_assoc] using h3
      have h5 := le_of_mul_le_mul_right h4 hpos
      have h6 : b * ‖a‖ ≤ L * ((Fintype.card (MultiIndex d m) : ℝ) + 1) *
          ‖normalizedGram Q ζ a‖ := by
        refine h5.trans ?_
        gcongr
        linarith
      apply le_of_mul_le_mul_left _ hb
      convert h6 using 1
      dsimp [K]
      field_simp [hb.ne']
  let T := gramMap Q hζ hc m
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    apply norm_eq_zero.mp
    have h := hbound a
    change normalizedGram Q ζ a = 0 at ha
    rw [ha, norm_zero, mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  exact ⟨⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, hbound⟩

end Gram

section Moments

open scoped ComplexConjugate

theorem weightedPolynomial_apply (Q : DyadicCube d) (a : Coefficients d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (x : Euclidean d) :
    weightedPolynomial Q a ζ hζ hc x = (ζ x : ℂ) * polynomial Q a x := rfl

private theorem scaledMonomial_conj (Q : DyadicCube d) (α : MultiIndex d m)
    (x : Euclidean d) :
    conj (scaledMonomial Q α x) = scaledMonomial Q α x := by
  simp [scaledMonomial]

private theorem polynomial_conj (Q : DyadicCube d) (a : Coefficients d m)
    (x : Euclidean d) : conj (polynomial Q a x) = polynomial Q (fun α => conj (a α)) x := by
  simp [polynomial, scaledMonomial_conj]

private def unitMonomial (α : MultiIndex d m) : Coefficients d m :=
  fun β => if β = α then 1 else 0

private theorem polynomial_unitMonomial (Q : DyadicCube d)
    (α : MultiIndex d m) (x : Euclidean d) :
    polynomial Q (unitMonomial α) x = scaledMonomial Q α x := by
  simp [polynomial, unitMonomial, ite_mul]

private def weightedMonomial (Q : DyadicCube d) (α : MultiIndex d m) (ζ : Euclidean d → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) : Schwartz d :=
  weightedPolynomial Q (unitMonomial α) ζ hζ hc

private theorem weightedMonomial_apply (Q : DyadicCube d) (α : MultiIndex d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (x : Euclidean d) :
    weightedMonomial Q α ζ hζ hc x = (ζ x : ℂ) * scaledMonomial Q α x := by
  rw [weightedMonomial, weightedPolynomial_apply, polynomial_unitMonomial]

def momentVector (f : Tempered d) (Q : DyadicCube d) (ζ : Euclidean d → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) : Coefficients d m :=
  fun α => ((Q.side ^ d : ℝ)⁻¹ : ℂ) * f (weightedMonomial Q α ζ hζ hc)

/-- The weighted polynomial projection, expressed by its scaled coefficients. -/
theorem exists_moment_projection (d m : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (f : Tempered d) (Q : DyadicCube d) (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ)
      (hc : HasCompactSupport ζ), tsupport ζ ⊆ star Q → (∀ x, 0 ≤ ζ x) →
      (∀ x ∈ halfOpenCube Q, b ≤ ζ x) →
      ∃ a : Coefficients d m, ‖a‖ ≤ K * ‖momentVector (m := m) f Q ζ hζ hc‖ ∧
        ∀ q : Coefficients d m,
          (∫ x, (ζ x : ℂ) * polynomial Q a x * conj (polynomial Q q x) ∂volume) =
            pairing f (weightedPolynomial Q q ζ hζ hc) := by
  obtain ⟨K, hK, hGram⟩ := uniform_gram_inverse d m b hb
  refine ⟨K, hK, fun f Q ζ hζ hc hs hn hl => ?_⟩
  obtain ⟨hi, hbound⟩ := hGram Q ζ hζ.continuous hs hn hl
  obtain ⟨a, ha⟩ := hi.surjective (momentVector (m := m) f Q ζ hζ hc)
  refine ⟨a, ha ▸ hbound a, ?_⟩
  have ha' (α : MultiIndex d m) :
      (∫ x, (ζ x : ℂ) * polynomial Q a x * conj (scaledMonomial Q α x) ∂volume) =
        f (weightedMonomial Q α ζ hζ hc) := by
    apply mul_left_cancel₀ (a := ((Q.side ^ d : ℝ)⁻¹ : ℂ))
      (by exact_mod_cast inv_ne_zero (pow_ne_zero _ (side_pos Q).ne'))
    exact congrFun ha α
  intro q
  have htest :
      (weightedPolynomial Q q ζ hζ hc).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) =
        ∑ α, conj (q α) • weightedMonomial Q α ζ hζ hc := by
    ext x
    simp only [SchwartzMap.postcompCLM_apply, weightedPolynomial_apply,
      sum_apply, smul_apply, weightedMonomial_apply, smul_eq_mul]
    change conj ((ζ x : ℂ) * polynomial Q q x) = _
    rw [map_mul, Complex.conj_ofReal, polynomial_conj]
    simp only [polynomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change _ = f ((weightedPolynomial Q q ζ hζ hc).postcompCLM
    (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  rw [htest, map_sum]
  simp_rw [map_smul, smul_eq_mul, ← ha', ← integral_const_mul,
    ← integral_finsetSum _ (fun α _ =>
      (gramEntry_integrable Q hζ.continuous hc a α).const_mul _)]
  congr 1
  funext x
  rw [polynomial_conj]
  change (ζ x : ℂ) * polynomial Q a x *
    (∑ α, conj (q α) * scaledMonomial Q α x) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [scaledMonomial_conj]; ring

private theorem weight_complex_growth {ζ : Euclidean d → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    (fun x => (ζ x : ℂ)).HasTemperateGrowth :=
  (hc.comp_left (g := Complex.ofReal) (by simp)).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp hζ)

/-- Multiplication of the distribution by the weight, with the bounded
polynomial times that same weight subtracted. -/
private def badPiece (f : Tempered d) (Q : DyadicCube d) (a : Coefficients d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) : Tempered d :=
  TemperedDistribution.smulLeftCLM ℂ (fun x => (ζ x : ℂ)) f -
    ofIntegrable (fun x => (ζ x : ℂ) * polynomial Q a x)
      (weighted_integrable hζ.continuous hc (polynomial_smooth Q a).continuous)

private theorem badPiece_apply (f : Tempered d) (Q : DyadicCube d) (a : Coefficients d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (v : Schwartz d) :
    badPiece f Q a ζ hζ hc v = f (SchwartzMap.smulLeftCLM ℂ (fun x => (ζ x : ℂ)) v) -
      ∫ x, v x * ((ζ x : ℂ) * polynomial Q a x) ∂volume := by
  change TemperedDistribution.smulLeftCLM ℂ _ f v - ofIntegrable _ _ v = _
  rw [TemperedDistribution.smulLeftCLM_apply_apply, ofIntegrable_apply]

private theorem badPiece_eq_of_eqOn (f : Tempered d) (Q : DyadicCube d) (a : Coefficients d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) {v w : Schwartz d}
    (heq : EqOn v w (tsupport ζ)) :
    badPiece f Q a ζ hζ hc v = badPiece f Q a ζ hζ hc w := by
  have hh (x : Euclidean d) : (ζ x : ℂ) * v x = (ζ x : ℂ) * w x := by
    by_cases hx : x ∈ tsupport ζ
    · rw [heq hx]
    · have hz : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hz]
  have htests : SchwartzMap.smulLeftCLM ℂ (fun x => (ζ x : ℂ)) v =
      SchwartzMap.smulLeftCLM ℂ (fun x => (ζ x : ℂ)) w := by
    ext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply (weight_complex_growth hζ hc), smul_eq_mul]
    exact hh x
  rw [badPiece_apply, badPiece_apply, htests]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, mul_comm (v x), hh x, mul_comm (ζ x : ℂ), ← mul_assoc]

private theorem badPiece_cancel (f : Tempered d) (Q : DyadicCube d) (a : Coefficients d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hmom : ∀ q : Coefficients d m,
      (∫ x, (ζ x : ℂ) * polynomial Q a x * conj (polynomial Q q x) ∂volume) =
        pairing f (weightedPolynomial Q q ζ hζ hc))
    (q : Coefficients d m) (v : Schwartz d) (hv : EqOn v (polynomial Q q) (tsupport ζ)) :
    badPiece f Q a ζ hζ hc v = 0 := by
  rw [badPiece_apply, sub_eq_zero]
  have htest : SchwartzMap.smulLeftCLM ℂ (fun x => (ζ x : ℂ)) v =
      (weightedPolynomial Q (fun α => conj (q α)) ζ hζ hc).postcompCLM
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    ext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply (weight_complex_growth hζ hc), smul_eq_mul,
      SchwartzMap.postcompCLM_apply, weightedPolynomial_apply]
    change (ζ x : ℂ) * v x = conj ((ζ x : ℂ) * polynomial Q (fun α => conj (q α)) x)
    rw [map_mul, Complex.conj_ofReal, polynomial_conj]
    by_cases hx : x ∈ tsupport ζ
    · rw [hv hx]
      simp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [htest, ← show pairing f (weightedPolynomial Q (fun α => conj (q α)) ζ hζ hc) =
    f ((weightedPolynomial Q (fun α => conj (q α)) ζ hζ hc).postcompCLM
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)) from rfl, ← hmom]
  apply integral_congr_ae
  filter_upwards with x
  rw [polynomial_conj]
  simp only [starRingEnd_self_apply]
  by_cases hx : x ∈ tsupport ζ
  · rw [hv hx, mul_comm (polynomial Q q x)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Assemble the moment projections at all levels and identify the resulting
compactly supported distributions and their moments. -/
theorem exists_levelPieces (d m : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {N : ℕ} {f : Tempered d} {c C : ℝ} {A : ℕ → ℝ} {J : ℕ}
      (W : LevelGeometry N f c C b A J), ∃ B : LevelPieces m W,
      ∀ k (Q : (W.partition k).cubes),
        ‖B.coeff k Q‖ ≤ K * ‖momentVector (m := m) f Q.val ((W.partition k).weight Q)
          ((W.estimates k).smooth Q) ((W.estimates k).support Q).1‖ := by
  classical
  obtain ⟨K, hK, hproject⟩ := exists_moment_projection d m b hb
  refine ⟨K, hK, ?_⟩
  intro N f c C A J W
  have h (k : ℤ) (Q : (W.partition k).cubes) :=
    hproject f Q.val ((W.partition k).weight Q) ((W.estimates k).smooth Q)
      ((W.estimates k).support Q).1 ((W.estimates k).support Q).2
      ((W.estimates k).nonnegative Q) ((W.estimates k).positive_on_cube Q)
  choose a hnorm hmoment using h
  let B (k : ℤ) (Q : (W.partition k).cubes) :=
    badPiece f Q.val (a k Q) ((W.partition k).weight Q) ((W.estimates k).smooth Q)
      ((W.estimates k).support Q).1
  refine ⟨{
    coeff := a
    bad := B
    moments := hmoment
    bad_eq := fun k Q v => badPiece_apply f Q.val (a k Q) ((W.partition k).weight Q)
      ((W.estimates k).smooth Q) ((W.estimates k).support Q).1 v
    supported := ?_
    cancellation := fun k Q => badPiece_cancel f Q.val (a k Q) ((W.partition k).weight Q)
      ((W.estimates k).smooth Q) ((W.estimates k).support Q).1 (hmoment k Q)
  }, hnorm⟩
  intro k Q v hv
  have h0 : EqOn v (0 : Schwartz d) (tsupport ((W.partition k).weight Q)) := hv
  exact (badPiece_eq_of_eqOn f Q.val (a k Q) _ _ _ h0).trans (map_zero _)

end Moments

section Limits

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  {W : LevelGeometry N f c C b A J} {B : LevelPieces m W}

private theorem side_pow_le_level_rpow (hd : 0 < d) (k : ℤ)
    (Q : (W.partition k).cubes) (j : ℕ) :
    Q.val.side ^ j ≤ (volume (level N f k)).toReal ^ ((j : ℝ) / (d : ℝ)) := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  have hej : (d : ℝ) * ((j : ℝ) / (d : ℝ)) = j := by field_simp
  calc
    Q.val.side ^ j = (Q.val.side ^ d) ^ ((j : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (side_pos Q.val).le, hej, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (side_pos Q.val).le _) (cube_size_le_level W k Q)
      (by positivity)

private theorem parts_tail_estimate (hd : 0 < d) (G : GoodParts B)
    (v : Schwartz d) (D : ℝ) (hD : 0 ≤ D) (k : ℤ)
    (hb : ∀ Q : (W.partition k).cubes,
      ‖B.bad k Q v‖ ≤ D * height k * Q.val.side ^ d * Q.val.side ^ (m + 1)) :
    ‖(f - ofBounded (G.good k)) v‖ ≤ D * height k *
      (volume (level N f k)).toReal ^ (1 + ((m + 1 : ℕ) : ℝ) / (d : ℝ)) := by
  let V := (volume (level N f k)).toReal
  let s := ((m + 1 : ℕ) : ℝ) / (d : ℝ)
  let M := D * height k * V ^ s
  have hsum : HasSum (fun Q : (W.partition k).cubes => B.bad k Q v)
      ((f - ofBounded (G.good k)) v) :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ v).hasSum (G.decomposition k)
  have hmajor (Q : (W.partition k).cubes) : ‖B.bad k Q v‖ ≤ M * Q.val.side ^ d := by
    apply (hb Q).trans
    calc
      _ ≤ D * height k * Q.val.side ^ d * V ^ s :=
        mul_le_mul_of_nonneg_left (side_pow_le_level_rpow hd k Q (m + 1))
          (mul_nonneg (mul_nonneg hD (height_pos k).le) (pow_nonneg (side_pos Q.val).le _))
      _ = _ := by dsimp [M]; ring
  have hM : HasSum (fun Q : (W.partition k).cubes => M * Q.val.side ^ d) (M * V) :=
    (sum_cube_sizes W k).mul_left M
  have hS : Summable fun Q : (W.partition k).cubes => ‖B.bad k Q v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor hM.summable
  rw [← hsum.tsum_eq]
  calc
    ‖∑' Q : (W.partition k).cubes, B.bad k Q v‖ ≤ ∑' Q, ‖B.bad k Q v‖ :=
      norm_tsum_le_tsum_norm hS
    _ ≤ M * V := hM.tsum_eq ▸ hS.tsum_le_tsum hmajor hM.summable
    _ = D * height k * V ^ (1 + s) := by
      dsimp only [M]
      rw [mul_assoc (D * height k), mul_comm (V ^ s)]
      congr 1
      rw [Real.rpow_add' ENNReal.toReal_nonneg (by positivity : (1 : ℝ) + s ≠ 0),
        Real.rpow_one]

/-- The small-cube pairing estimate implies the full quantitative remainder
estimate at high levels and convergence to the original distribution. -/
theorem good_parts_tendsto {p : ℝ} (hd : 0 < d) (hp : 0 < p) (hf : IsHardy p N f)
    {B : LevelPieces (cancellationOrder d p) W} (G : GoodParts B)
    (hb : ∀ v : Schwartz d, ∃ D : ℝ, 0 < D ∧ ∀ k (Q : (W.partition k).cubes),
      Q.val.side ≤ 1 → ‖B.bad k Q v‖ ≤ D * height k * Q.val.side ^ d *
        Q.val.side ^ (cancellationOrder d p + 1)) :
    (∀ v : Schwartz d, ∃ D : ℝ, 0 < D ∧
      ∀ᶠ k in atTop, ‖(f - ofBounded (G.good k)) v‖ ≤
        D * height k * (volume (level N f k)).toReal ^
          (1 + ((cancellationOrder d p + 1 : ℕ) : ℝ) / (d : ℝ))) ∧
    Tendsto (fun k => ofBounded (G.good k)) atTop (𝓝 f) := by
  have hsmall : ∀ᶠ k in atTop, ∀ Q : (W.partition k).cubes, Q.val.side ≤ 1 := by
    filter_upwards [(tendsto_order.mp (volume_level_tendsto_zero hp f hf)).2 1 zero_lt_one]
      with k hk Q
    apply le_of_pow_le_pow_left₀ hd.ne' zero_le_one
    rw [one_pow]
    exact (cube_size_le_level W k Q).trans hk.le
  have htail (v : Schwartz d) : ∃ D : ℝ, 0 < D ∧
      ∀ᶠ k in atTop, ‖(f - ofBounded (G.good k)) v‖ ≤
        D * height k * (volume (level N f k)).toReal ^
          (1 + ((cancellationOrder d p + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    obtain ⟨D, hD, h⟩ := hb v
    refine ⟨D, hD, hsmall.mono fun k hk => parts_tail_estimate hd G v D hD.le k
      (fun Q => h k Q (hk Q))⟩
  refine ⟨htail, ?_⟩
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro v
  obtain ⟨D, hD, h⟩ := htail v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun k => D * (height k * (volume (level N f k)).toReal ^
    (1 + ((cancellationOrder d p + 1 : ℕ) : ℝ) / (d : ℝ))))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [h] with k hk
    change ‖f v - ofBounded (G.good k) v‖ ≤ _ at hk
    simpa only [norm_sub_rev, mul_assoc] using hk
  · simpa only [mul_zero] using (dyadic_level_tail hd hp f hf).const_mul D

end Limits

section Localized

open scoped ComplexConjugate
open ExpandedFA.Distributions (coordinateVector)
open ExpandedFA.PartIV.HardyMaximalSpec (coordinatePartial)

private abbrev euclideanCoordinates (d : ℕ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

private def cubeRadius (d : ℕ) : ℝ :=
  ‖(euclideanCoordinates d).symm.toContinuousLinearMap‖ + 1

theorem star_subset_ball (Q : DyadicCube d) :
    star Q ⊆ Metric.closedBall (cubeCenter Q) (cubeRadius d * Q.side) := by
  intro x hx
  let e := euclideanCoordinates d
  have hh : dist (e x) Q.center ≤ (9 / 8 : ℝ) * Q.side / 2 := hx
  have he : x - cubeCenter Q = e.symm (e x - Q.center) := by
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [Metric.mem_closedBall, dist_eq_norm, he]
  refine (e.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  change ‖e.symm.toContinuousLinearMap‖ * ‖e x - Q.center‖ ≤ cubeRadius d * Q.side
  rw [← dist_eq_norm]
  have ht := hh.trans (by linarith [side_pos Q] : (9 / 8 : ℝ) * Q.side / 2 ≤ Q.side)
  exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans <|
    mul_le_mul_of_nonneg_right (by dsimp [cubeRadius, e]; linarith) (side_pos Q).le

private theorem center_mem_star (Q : DyadicCube d) : cubeCenter Q ∈ star Q := by
  change Q.center ∈ Metric.closedBall Q.center ((9 / 8 : ℝ) * Q.side / 2)
  apply Metric.mem_closedBall_self
  have := side_pos Q
  positivity

theorem exists_level_exterior_point {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
    (hd : 0 < d) (_hC : 0 < C) (W : LevelGeometry N f c C b A J) (k : ℤ)
    (Q : (W.partition k).cubes) : ∃ y ∉ level N f k,
      dist y (cubeCenter Q.val) ≤ (C + 1) * Q.val.side := by
  have : Nontrivial (Euclidean d) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hd
  have hne : ((W.region k : Set (Euclidean d))ᶜ).Nonempty := by
    by_contra! h
    have hu : (W.region k : Set (Euclidean d)) = univ := by
      rw [← compl_compl (W.region k : Set (Euclidean d)), h, compl_empty]
    have hv := W.finite_measure k
    rw [hu, measure_univ_of_isAddLeftInvariant] at hv
    exact (lt_irrefl ⊤) hv
  have hd' := ((W.estimates k).distance Q _ (center_mem_star Q.val)).2
  have hlt := hd'.trans_lt (by nlinarith [side_pos Q.val] :
    C * Q.val.side < (C + 1) * Q.val.side)
  obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff hne).mp hlt
  exact ⟨y, W.region_eq k ▸ hy, by rw [dist_comm]; exact hdist.le⟩

private theorem coordinateVector_norm (i : Fin d) :
    ‖(WithLp.toLp 2 (coordinateVector i) : Euclidean d)‖ = 1 := by
  change ‖PiLp.single (β := fun _ : Fin d => ℝ) 2 i (1 : ℝ)‖ = _
  simp [PiLp.norm_single]

private theorem coordinatePartial_le_iteratedFDeriv (u : Euclidean d → ℂ) (j : ℕ)
    (β : Fin j → Fin d) (x : Euclidean d) :
    ‖coordinatePartial β u x‖ ≤ ‖iteratedFDeriv ℝ j u x‖ := by
  change ‖iteratedFDeriv ℝ j u x (fun i => WithLp.toLp 2 (coordinateVector (β i)))‖ ≤ _
  simpa only [coordinateVector_norm, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ j u x).le_opNorm (fun i => WithLp.toLp 2 (coordinateVector (β i)))

/-- Localized test control for the complex-linear action on a Schwartz test,
using operator norms of the iterated derivatives. -/
theorem localized_action (d N : ℕ) (hd : 0 < d) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : Tempered d) (v : Schwartz d) (ℓ B : ℝ)
      (z x : Euclidean d), 0 < ℓ → 0 ≤ B → dist x z ≤ R * ℓ →
      tsupport v ⊆ Metric.closedBall z (R * ℓ) →
      (∀ j ≤ N, ∀ u, ‖iteratedFDeriv ℝ j v u‖ ≤ B * (ℓ ^ j)⁻¹) →
      ‖f v‖ₑ ≤ ENNReal.ofReal (K * B * ℓ ^ d) * grandMaximal N f x := by
  obtain ⟨K, hK, hlocal⟩ := LocalizedTests.localized_test_bound d N hd R hR
  refine ⟨K, hK, fun f v ℓ B z x hℓ hB hx hs hder => ?_⟩
  let u := (Complex.conjLIE : ℂ → ℂ) ∘ v
  have hu : ContDiff ℝ ∞ u := (v.smooth ⊤).continuousLinearMap_comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hus : tsupport u ⊆ Metric.closedBall z (R * ℓ) :=
    (tsupport_comp_subset (g := Complex.conjLIE) (by simp) v).trans hs
  have hud (j : ℕ) (hj : j ≤ N) (β : Fin j → Fin d) (a : Euclidean d) :
      ‖coordinatePartial β u a‖ ≤ B * (ℓ ^ j)⁻¹ := by
    apply (coordinatePartial_le_iteratedFDeriv u j β a).trans
    change ‖iteratedFDeriv ℝ j (Complex.conjLIE ∘ v) a‖ ≤ _
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact hder j hj a
  have h := hlocal f ℓ hℓ z B hB u hu hus hud x hx
  let hc : HasCompactSupport u :=
    (isCompact_closedBall z (R * ℓ)).of_isClosed_subset (isClosed_tsupport u) hus
  change ‖pairing f (hc.toSchwartzMap hu)‖ₑ ≤ _ at h
  have heq : pairing f (hc.toSchwartzMap hu) = f v := by
    change f ((hc.toSchwartzMap hu).postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) = f v
    apply congrArg (f : Schwartz d → ℂ)
    apply SchwartzMap.ext
    intro a
    change conj (conj (v a)) = v a
    simp
  rwa [heq] at h

/-- Tests with support on one Whitney dilate can be evaluated using a nearby
exterior point at the same scale as the cube. -/
theorem locally_supported_action (d N : ℕ) (hd : 0 < d) (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : Tempered d} {c b : ℝ} {A : ℕ → ℝ} {J : ℕ}
      (W : LevelGeometry N f c C b A J) (k : ℤ) (Q : (W.partition k).cubes)
      (v : Schwartz d) (B : ℝ), 0 ≤ B → tsupport v ⊆ star Q.val →
      (∀ j ≤ N, ∀ x ∈ star Q.val, ‖iteratedFDeriv ℝ j v x‖ ≤ B * (Q.val.side ^ j)⁻¹) →
      ‖f v‖ ≤ K * B * Q.val.side ^ d * height k := by
  let R := max (C + 1) (cubeRadius d)
  have hR : 0 < R := lt_of_lt_of_le (by linarith : 0 < C + 1) (le_max_left ..)
  obtain ⟨K, hK, hlocal⟩ := localized_action d N hd R hR
  refine ⟨K, hK, ?_⟩
  intro f c b A J W k Q v B hB hs hb
  obtain ⟨y, hy, hyd⟩ := exists_level_exterior_point hd hC W k Q
  have hy' : grandMaximal N _ y ≤ ENNReal.ofReal (height k) := le_of_not_gt hy
  have hh : ‖f v‖ₑ ≤ ENNReal.ofReal (K * B * Q.val.side ^ d) * grandMaximal N f y :=
    hlocal f v Q.val.side B (cubeCenter Q.val) y (side_pos Q.val) hB
      (hyd.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (side_pos Q.val).le))
      (hs.trans ((star_subset_ball Q.val).trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (le_max_right ..) (side_pos Q.val).le)))) <| by
        intro j hj x
        by_cases hx : x ∈ star Q.val
        · exact hb j hj x hx
        · rw [image_eq_zero_of_notMem_tsupport
            (fun h => hx (hs (tsupport_iteratedFDeriv_subset j h)))]
          have := side_pos Q.val
          rw [norm_zero]
          exact mul_nonneg hB (inv_nonneg.mpr (pow_nonneg (side_pos Q.val).le _))
  have h0 : 0 ≤ K * B * Q.val.side ^ d :=
    mul_nonneg (mul_nonneg hK.le hB) (pow_nonneg (side_pos Q.val).le _)
  have he := hh.trans (mul_le_mul_of_nonneg_left hy' bot_le)
  simpa only [← ENNReal.ofReal_mul h0, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 (height_pos k).le)] using he

end Localized

section DerivativeBounds

open ExpandedFA.Distributions (coordinateVector)

private theorem euclidean_coordinate_expansion (x : Euclidean d) :
    (∑ i : Fin d, x i • (WithLp.toLp 2 (coordinateVector i) : Euclidean d)) = x := by
  apply WithLp.ofLp_injective
  ext i
  change (euclideanCoordinates d) (∑ i : Fin d,
    x i • (WithLp.toLp 2 (coordinateVector i) : Euclidean d)) i = x i
  simp [coordinateVector, Pi.single_apply, mul_ite]

/-- Convert bounds on derivatives in coordinate directions to operator bounds. -/
theorem norm_multilinear_le_coordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Euclidean d) F) (M : ℝ)
    (hM : 0 ≤ M)
    (h : ∀ β : Fin j → Fin d,
      ‖T (fun i => WithLp.toLp 2 (coordinateVector (β i)))‖ ≤ M) :
    ‖T‖ ≤ (d : ℝ) ^ j * M := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  classical
  have hExpand : T v = ∑ β : Fin j → Fin d,
      (∏ i, v i (β i)) • T (fun i => WithLp.toLp 2 (coordinateVector (β i))) := by
    have hv : (fun i => ∑ k : Fin d, v i k •
        (WithLp.toLp 2 (coordinateVector k) : Euclidean d)) = v :=
      funext fun i => euclidean_coordinate_expansion (v i)
    conv_lhs => rw [← hv]
    change T.toMultilinearMap _ = _
    rw [T.toMultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ]
    rfl
  rw [hExpand]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _β : Fin j → Fin d, M * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro β _
      rw [norm_smul, norm_prod, mul_comm]
      have hp : (∏ i, ‖v i (β i)‖) ≤ ∏ i, ‖v i‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => PiLp.norm_apply_le (v i) (β i))
      exact mul_le_mul (h β) hp (by positivity) hM
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The scaled operator norms of the derivatives of Whitney weights,
viewed as complex-valued functions. -/
theorem weight_derivative_bound {U : Opens (Euclidean d)} {W : Partition d}
    {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
    (he : PartitionEstimates U W c C b A J) (hA : ∀ j, 0 ≤ A j) (Q : W.cubes)
    (j : ℕ) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ j (fun x => (W.weight Q x : ℂ)) x‖ ≤
      ((d : ℝ) ^ j * A j) * (Q.val.side ^ j)⁻¹ := by
  change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ W.weight Q) x‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (he.smooth Q).contDiffAt (by simp)]
  have h (β : Fin j → Fin d) := he.derivatives Q j β x
  simp only [zpow_neg, zpow_natCast] at h
  rw [mul_assoc]
  exact norm_multilinear_le_coordinates _ _ (mul_nonneg (hA j)
    (inv_nonneg.mpr (pow_nonneg (side_pos Q.val).le _))) h

/-- Product bound at a point in which both sets of derivatives are measured
at the same length scale. -/
theorem scaled_product_derivative_bound {u v : Euclidean d → ℂ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) {ℓ M B : ℝ} (hℓ : 0 < ℓ) (hM : 0 ≤ M) (_hB : 0 ≤ B)
    (x : Euclidean d) (n : ℕ)
    (hU : ∀ i ≤ n, ‖iteratedFDeriv ℝ i u x‖ ≤ M * (ℓ ^ i)⁻¹)
    (hV : ∀ i ≤ n, ‖iteratedFDeriv ℝ i v x‖ ≤ B * (ℓ ^ i)⁻¹) :
    ‖iteratedFDeriv ℝ n (fun x => u x * v x) x‖ ≤ (2 : ℝ) ^ n * M * B * (ℓ ^ n)⁻¹ := by
  refine (norm_iteratedFDeriv_mul_le hu hv x (by simp)).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ * ‖iteratedFDeriv ℝ (n - i) v x‖ ≤
        (n.choose i : ℝ) * (M * B * (ℓ ^ n)⁻¹) := by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      _ ≤ (n.choose i : ℝ) * (M * (ℓ ^ i)⁻¹) * (B * (ℓ ^ (n - i))⁻¹) := by
        gcongr
        · exact hU i hin
        · exact hV _ (Nat.sub_le _ _)
      _ = _ := by
        have hp : (ℓ ^ i)⁻¹ * (ℓ ^ (n - i))⁻¹ = (ℓ ^ n)⁻¹ := by
          rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hin]
        calc
          _ = (n.choose i : ℝ) * (M * B * ((ℓ ^ i)⁻¹ * (ℓ ^ (n - i))⁻¹)) := by ring
          _ = _ := by rw [hp]
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_two]
  ring

private def toReference (Q : DyadicCube d) (x : Euclidean d) : Euclidean d :=
  Q.side⁻¹ • (x - cubeCenter Q)

private theorem toReference_mem_ball (Q : DyadicCube d) {x : Euclidean d}
    (hx : x ∈ star Q) : toReference Q x ∈ Metric.closedBall 0 (cubeRadius d) := by
  have hs := Metric.mem_closedBall.mp (star_subset_ball Q hx)
  rw [dist_eq_norm] at hs
  rw [Metric.mem_closedBall, dist_zero_right, toReference, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (side_pos Q))]
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (side_pos Q).le)).trans_eq
    (by field_simp [(side_pos Q).ne'])

private theorem normalizedMonomial_derivative_norm (Q : DyadicCube d) (i : MultiIndex d m)
    (j : ℕ) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ j (scaledMonomial Q i) x‖ =
      ‖iteratedFDeriv ℝ j (fun z => monomial (fun k => (i.val k : ℕ)) z) (toReference Q x)‖ *
        (Q.side ^ j)⁻¹ := by
  let u : Euclidean d → ℂ := fun z => monomial (fun k => (i.val k : ℕ)) z
  have hu : ContDiff ℝ j u := by
    unfold u monomial Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial
    apply contDiff_prod
    intro k _
    exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_piLp_apply (E := fun _ : Fin d => ℝ) (i := k) 2)).pow _
  have heq : scaledMonomial Q i = fun x => (fun y => u (Q.side⁻¹ • y)) (x - cubeCenter Q) := by
    funext z
    simp only [scaledMonomial, u, monomial, Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial]
    congr 1
    funext k
    change _ = (((Q.side⁻¹ * (z k - Q.center k) : ℝ) : ℂ)) ^ (i.val k : ℕ)
    rw [mul_comm]
  have ht := iteratedFDeriv_comp_sub (𝕜 := ℝ)
    (f := fun y : Euclidean d => u (Q.side⁻¹ • y)) j (cubeCenter Q) x
  rw [heq, ht, congrFun (iteratedFDeriv_comp_const_smul Q.side⁻¹ hu),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (side_pos Q).le) _),
    inv_pow]
  exact mul_comm _ _

private theorem monomial_bound (d m N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Q : DyadicCube d) (α : MultiIndex d m) (j : ℕ),
      j ≤ N → ∀ x ∈ star Q,
        ‖iteratedFDeriv ℝ j (scaledMonomial Q α) x‖ ≤ M * (Q.side ^ j)⁻¹ := by
  have hBound (α : MultiIndex d m) (k : Fin (N + 1)) :
      ∃ D : ℝ, ∀ x ∈ Metric.closedBall (0 : Euclidean d) (cubeRadius d),
        ‖iteratedFDeriv ℝ (k : ℕ) (fun z => monomial (fun j => (α.val j : ℕ)) z) x‖ ≤ D := by
    have h : ContDiff ℝ ∞ (fun z : Euclidean d => monomial (fun j => (α.val j : ℕ)) z) := by
      unfold monomial Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial
      apply contDiff_prod
      intro i _
      exact (Complex.ofRealCLM.contDiff.comp
        (contDiff_piLp_apply (E := fun _ : Fin d => ℝ) (i := i) 2)).pow _
    apply (isCompact_closedBall _ _).exists_bound_of_continuousOn
    exact (h.continuous_iteratedFDeriv (by simp)).continuousOn
  choose D hD using hBound
  let M := 1 + ∑ i : MultiIndex d m × Fin (N + 1), |D i.1 i.2|
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun Q α j hj x hx => ?_⟩
  rw [normalizedMonomial_derivative_norm]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg (side_pos Q).le _))
  have hF : (α, ⟨j, Nat.lt_succ_of_le hj⟩) ∈
      (Finset.univ : Finset (MultiIndex d m × Fin (N + 1))) := Finset.mem_univ _
  have hs := Finset.single_le_sum (f := fun i : MultiIndex d m × Fin (N + 1) => |D i.1 i.2|)
    (fun i _ => abs_nonneg _) hF
  exact (hD α ⟨j, Nat.lt_succ_of_le hj⟩ _ (toReference_mem_ball Q hx)).trans <|
    (le_abs_self _).trans (hs.trans (by dsimp [M]; linarith))

end DerivativeBounds

section PolynomialBounds

private def weightConstant (d N : ℕ) (A : ℕ → ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.range (N + 1), (d : ℝ) ^ i * A i

private theorem weightConstant_pos (hA : ∀ j, 0 ≤ A j) : 0 < weightConstant d N A := by
  apply add_pos_of_pos_of_nonneg one_pos
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hA i)

private theorem weightDerivative_le_constant {U : Opens (Euclidean d)} {W : Partition d}
    {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ} (he : PartitionEstimates U W c C b A J)
    (hA : ∀ j, 0 ≤ A j) (Q : W.cubes) {j : ℕ} (hj : j ≤ N) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ j (fun x => (W.weight Q x : ℂ)) x‖ ≤
      weightConstant d N A * (Q.val.side ^ j)⁻¹ := by
  refine (weight_derivative_bound he hA Q j x).trans <|
    mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg (side_pos Q.val).le _))
  refine (Finset.single_le_sum (f := fun i => (d : ℝ) ^ i * A i)
    (fun i (_ : i ∈ Finset.range (N + 1)) =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hA i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans ?_
  unfold weightConstant
  linarith

private theorem weightedMonomial_support (Q : DyadicCube d) (α : MultiIndex d m)
    (ζ : Euclidean d → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    tsupport (weightedMonomial Q α ζ hζ hc : Euclidean d → ℂ) ⊆ tsupport ζ := by
  simp_rw [show (weightedMonomial Q α ζ hζ hc : Euclidean d → ℂ) =
    (fun x => (ζ x : ℂ)) * scaledMonomial Q α from funext (weightedMonomial_apply Q α ζ hζ hc)]
  exact tsupport_mul_subset_left.trans (tsupport_comp_subset (g := Complex.ofReal) (by simp) ζ)

private theorem momentVector_bound (d m N : ℕ) (hd : 0 < d) (C : ℝ) (hC : 0 < C)
    (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : Tempered d} {c b : ℝ} {J : ℕ}
      (W : LevelGeometry N f c C b A J) (k : ℤ) (Q : (W.partition k).cubes),
      ‖momentVector (m := m) f Q.val ((W.partition k).weight Q)
          ((W.estimates k).smooth Q) ((W.estimates k).support Q).1‖ ≤ K * height k := by
  obtain ⟨T, hT, hlocal⟩ := locally_supported_action d N hd C hC
  obtain ⟨M, hM, hmono⟩ := monomial_bound d m N
  let B := (2 : ℝ) ^ N * weightConstant d N A * M
  have hB : 0 < B := mul_pos (mul_pos (by positivity) (weightConstant_pos hA)) hM
  refine ⟨T * B, mul_pos hT hB, ?_⟩
  intro f c b J W k Q
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hT.le hB.le) (height_pos k).le)).mpr
  intro α
  let ζ := (W.partition k).weight Q
  let hζ := (W.estimates k).smooth Q
  let hc := ((W.estimates k).support Q).1
  let v := weightedMonomial Q.val α ζ hζ hc
  have hv : tsupport v ⊆ star Q.val :=
    (weightedMonomial_support Q.val α ζ hζ hc).trans ((W.estimates k).support Q).2
  have hprod : ∀ j ≤ N, ∀ x ∈ star Q.val,
      ‖iteratedFDeriv ℝ j v x‖ ≤ B * (Q.val.side ^ j)⁻¹ := by
    intro j hj x hx
    have he : (v : Euclidean d → ℂ) =
        fun x => (ζ x : ℂ) * scaledMonomial Q.val α x := funext (weightedMonomial_apply Q.val α ζ hζ hc)
    rw [he]
    have h₁ : ContDiff ℝ ∞ (fun x => (ζ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hζ
    have h₂ : ContDiff ℝ ∞ (scaledMonomial Q.val α) := by
      simpa only [show scaledMonomial Q.val α = polynomial Q.val (unitMonomial α)
        from funext fun x => (polynomial_unitMonomial Q.val α x).symm] using
        polynomial_smooth Q.val (unitMonomial α)
    refine (scaled_product_derivative_bound h₁ h₂ (side_pos Q.val)
      (weightConstant_pos hA).le hM.le x j
        (fun i hi => weightDerivative_le_constant (N := N) (W.estimates k) hA Q (hi.trans hj) x)
        (fun i hi => hmono Q.val α i (hi.trans hj) x hx)).trans ?_
    have hc' : 0 ≤ weightConstant d N A := (weightConstant_pos hA).le
    have hℓ := side_pos Q.val
    dsimp [B]
    gcongr
    norm_num
  have h := hlocal W k Q v B hB.le hv hprod
  change ‖((Q.val.side ^ d : ℝ)⁻¹ : ℂ) * f v‖ ≤ (T * B) * height k
  rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
    (pow_nonneg (side_pos Q.val).le _))]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr
    (pow_nonneg (side_pos Q.val).le _))).trans_eq ?_
  field_simp [(side_pos Q.val).ne']

private def polynomialConstant (d m : ℕ) (r : ℝ) : ℝ :=
  ((Fintype.card (MultiIndex d m) : ℝ) + 1) * (max 1 (r / 2) ^ m) ^ d

private theorem polynomialConstant_pos (r : ℝ) : 0 < polynomialConstant d m r := by
  have h : 0 < max 1 (r / 2) := zero_lt_one.trans_le (le_max_left ..)
  unfold polynomialConstant
  positivity

theorem polynomial_bound (Q : DyadicCube d) (a : Coefficients d m) {r : ℝ}
    {x : Euclidean d} (hx : x ∈ closedDilate Q r) :
    ‖polynomial Q a x‖ ≤ polynomialConstant d m r * ‖a‖ := by
  have hR : 1 ≤ max 1 (r / 2) := le_max_left .. 
  have h (α : MultiIndex d m) : ‖scaledMonomial Q α x‖ ≤ (max 1 (r / 2) ^ m) ^ d := by
    unfold scaledMonomial
    rw [norm_prod]
    have hdist : dist (WithLp.ofLp x) Q.center ≤ r * Q.side / 2 := hx
    have hn (i : Fin d) : |x i - Q.center i| ≤ r * Q.side / 2 :=
      (norm_le_pi_norm (WithLp.ofLp x - Q.center) i).trans hdist
    have hbase (i : Fin d) : |(x i - Q.center i) * Q.side⁻¹| ≤ max 1 (r / 2) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (side_pos Q))]
      refine (mul_le_mul_of_nonneg_right (hn i) (inv_nonneg.mpr (side_pos Q).le)).trans ?_
      convert le_max_right 1 (r / 2) using 1
      field_simp [(side_pos Q).ne']
    calc
      _ ≤ ∏ _ : Fin d, max 1 (r / 2) ^ m := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hbase i) _).trans
          (pow_le_pow_right₀ hR ?_)
        exact Nat.le_of_lt_succ (α.val i).isLt
      _ = _ := by simp
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : MultiIndex d m, ‖a‖ * (max 1 (r / 2) ^ m) ^ d := by
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm a i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, polynomialConstant, add_mul, one_mul]
      have hn : 0 ≤ (max 1 (r / 2) ^ m) ^ d * ‖a‖ :=
        mul_nonneg (pow_nonneg (pow_nonneg (zero_le_one.trans hR) _) _) (norm_nonneg _)
      nlinarith

/-- Uniform projection bounds at all levels, for any positive dilation factor. -/
theorem exists_bounded_levelPieces (d m N : ℕ) (hd : 0 < d)
    (C b : ℝ) (hC : 0 < C) (hb : 0 < b) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    ∃ P : ℝ → ℝ, (∀ r > 0, 0 < P r) ∧ ∀ {f : Tempered d} {c : ℝ} {J : ℕ}
      (W : LevelGeometry N f c C b A J), ∃ B : LevelPieces m W,
      ∀ k (Q : (W.partition k).cubes) r, 0 < r → ∀ x ∈ closedDilate Q.val r,
        ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P r * height k := by
  obtain ⟨D, hD, hPiece⟩ := exists_levelPieces d m b hb
  obtain ⟨E, hE, hMoment⟩ := momentVector_bound d m N hd C hC A hA
  refine ⟨fun r => polynomialConstant d m r * (D * E),
    fun r _ => mul_pos (polynomialConstant_pos r) (mul_pos hD hE), ?_⟩
  intro f c J W
  obtain ⟨B, hB⟩ := hPiece W
  refine ⟨B, fun k Q r _ x hx => ?_⟩
  have hn := (hB k Q).trans (mul_le_mul_of_nonneg_left (hMoment W k Q) hD.le)
  exact (polynomial_bound _ _ hx).trans ((mul_le_mul_of_nonneg_left hn
    (polynomialConstant_pos r).le).trans_eq (by ring))

end PolynomialBounds

section BadPartBounds

private def ballVolumeConstant (d : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : Euclidean d) 1)).toReal

private theorem ball_volume (hd : 0 < d) (x : Euclidean d) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall x r)).toReal = ballVolumeConstant d * r ^ d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [ballVolumeConstant, EuclideanSpace.volume_closedBall (Fin d),
    EuclideanSpace.volume_closedBall (Fin d)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, mul_comm]

private theorem dilate_measure_le (hd : 0 < d) (Q : DyadicCube d) :
    (volume (star Q)).toReal ≤ ballVolumeConstant d * cubeRadius d ^ d * Q.side ^ d := by
  have hR : 0 ≤ cubeRadius d := by unfold cubeRadius; positivity
  have hℓ := side_pos Q
  have hvol := ENNReal.toReal_mono (measure_closedBall_lt_top.ne)
    (measure_mono (μ := volume) (star_subset_ball Q))
  rw [ball_volume hd _ (mul_nonneg hR hℓ.le), mul_pow, ← mul_assoc] at hvol
  exact hvol

private theorem abs_weight_le {U : Opens (Euclidean d)} {W : Partition d} {c C b : ℝ}
    {A : ℕ → ℝ} {J : ℕ} (he : PartitionEstimates U W c C b A J) (hA : ∀ j, 0 ≤ A j)
    (Q : W.cubes) (x : Euclidean d) :
    ‖(W.weight Q x : ℂ)‖ ≤ weightConstant d N A := by
  simpa only [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one] using
    weightDerivative_le_constant (N := N) he hA Q (Nat.zero_le N) x

/-- A bound for the action of each bad piece on a smooth test whose derivatives
on the Whitney dilate are controlled at that cube's scale. The smooth function
can be used through any Schwartz representative agreeing there on the weight's
support. -/
theorem bad_piece_action_bound (d m N : ℕ) (hd : 0 < d) {C : ℝ} (hC : 0 < C)
    (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (P : ℝ) (hP : 0 ≤ P) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : Tempered d} {c b : ℝ} {J : ℕ}
      (W : LevelGeometry N f c C b A J) (B : LevelPieces m W),
      (∀ k (Q : (W.partition k).cubes), ∀ x ∈ star Q.val,
        ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P * height k) →
      ∀ k (Q : (W.partition k).cubes) (u : Euclidean d → ℂ) (v : Schwartz d) (M : ℝ),
        ContDiff ℝ ∞ u → EqOn u v (tsupport ((W.partition k).weight Q)) → 0 ≤ M →
        (∀ j ≤ N, ∀ x ∈ star Q.val, ‖iteratedFDeriv ℝ j u x‖ ≤ M * (Q.val.side ^ j)⁻¹) →
        ‖B.bad k Q v‖ ≤ K * M * height k * Q.val.side ^ d := by
  obtain ⟨T, hT, hlocal⟩ := locally_supported_action d N hd C hC
  let E := weightConstant d N A
  let V := ballVolumeConstant d * cubeRadius d ^ d
  have hE : 0 < E := weightConstant_pos hA
  have hV : 0 ≤ V := by
    dsimp only [V, ballVolumeConstant, cubeRadius]
    positivity
  let K := T * ((2 : ℝ) ^ N * E) + V * E * P
  have hK : 0 < K := add_pos_of_pos_of_nonneg (mul_pos hT (mul_pos (by positivity) hE))
    (mul_nonneg (mul_nonneg hV hE.le) hP)
  refine ⟨K, hK, ?_⟩
  intro f c b J W B hPoly k Q u v M hu huv hM hdU
  let ζ := (W.partition k).weight Q
  let hζ := (W.estimates k).smooth Q
  let hc := ((W.estimates k).support Q).1
  let ρ : Euclidean d → ℂ := fun x => (ζ x : ℂ) * u x
  have hζc : ContDiff ℝ ∞ (fun x => (ζ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hζ
  have hρ : ContDiff ℝ ∞ ρ := hζc.mul hu
  have hcρ : HasCompactSupport ρ := (hc.comp_left (g := Complex.ofReal) (by simp)).mul_right
  let w := hcρ.toSchwartzMap hρ
  have hw : (w : Euclidean d → ℂ) = ρ := rfl
  have hs : tsupport w ⊆ star Q.val := by
    rw [hw]
    apply (tsupport_mul_subset_left (f := fun z => (ζ z : ℂ)) (g := u)).trans
    exact (tsupport_comp_subset (g := Complex.ofReal) (by simp) ζ).trans
      ((W.estimates k).support Q).2
  have hv : SchwartzMap.smulLeftCLM ℂ (fun x => (ζ x : ℂ)) v = w := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (weight_complex_growth hζ hc)]
    change (ζ x : ℂ) * v x = (ζ x : ℂ) * u x
    by_cases hx : x ∈ tsupport ζ
    · rw [huv hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hMd : ∀ j ≤ N, ∀ x ∈ star Q.val,
      ‖iteratedFDeriv ℝ j w x‖ ≤ ((2 : ℝ) ^ N * E * M) * (Q.val.side ^ j)⁻¹ := by
    intro j hj x hx
    rw [hw]
    refine (scaled_product_derivative_bound hζc hu (side_pos Q.val) hE.le hM x j
      (fun i hi => weightDerivative_le_constant (N := N) (W.estimates k) hA Q (hi.trans hj) x)
      (fun i hi => hdU i (hi.trans hj) x hx)).trans ?_
    have hℓ := side_pos Q.val
    gcongr
    norm_num
  have hf := hlocal W k Q w ((2 : ℝ) ^ N * E * M) (by positivity) hs hMd
  let F : Euclidean d → ℂ := fun x => u x * ((ζ x : ℂ) * polynomial Q.val (B.coeff k Q) x)
  have hI : (∫ x, v x * ((ζ x : ℂ) * polynomial Q.val (B.coeff k Q) x) ∂volume) = ∫ x, F x := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = u x * ((ζ x : ℂ) * polynomial Q.val (B.coeff k Q) x)
    by_cases hx : x ∈ tsupport ζ
    · rw [huv hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hS (x : Euclidean d) (hx : x ∉ star Q.val) : F x = 0 := by
    have hx' : x ∉ tsupport ζ := fun hx' => hx (((W.estimates k).support Q).2 hx')
    simp [F, image_eq_zero_of_notMem_tsupport hx']
  have hF : ‖∫ x, F x‖ ≤ (M * E * (P * height k)) * (V * Q.val.side ^ d) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hS]
    refine (norm_setIntegral_le_of_norm_le_const (star_isCompact Q.val).measure_lt_top
      (C := M * E * (P * height k)) ?_).trans ?_
    · intro x hx
      simp only [F, norm_mul, mul_assoc]
      have hm : ‖u x‖ ≤ M := by
        simpa only [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one] using
          hdU 0 (Nat.zero_le N) x hx
      exact mul_le_mul hm (mul_le_mul (abs_weight_le (N := N) (W.estimates k) hA Q x)
        (hPoly k Q x hx) (norm_nonneg _) hE.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
    · exact mul_le_mul_of_nonneg_left (dilate_measure_le hd Q.val)
        (mul_nonneg (mul_nonneg hM hE.le) (mul_nonneg hP (height_pos k).le))
  rw [B.bad_eq, hv, hI]
  exact (norm_sub_le _ _).trans <| (add_le_add hf hF).trans_eq (by dsimp [K]; ring)

end BadPartBounds

section BadSum

private def derivativeSeminormIndices (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1)).image (fun j => (0, j))

private def derivativeSeminorm (d N : ℕ) : Seminorm ℂ (Schwartz d) :=
  (derivativeSeminormIndices N).sup (schwartzSeminormFamily ℂ (Euclidean d) ℂ)

set_option maxHeartbeats 1000000 in
private theorem derivativeSeminorm_bound (v : Schwartz d) (x : Euclidean d)
    {j : ℕ} (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j v x‖ ≤ derivativeSeminorm d N v := by
  have hm : (0, j) ∈ derivativeSeminormIndices N :=
    Finset.mem_image_of_mem (fun a => (0, a)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hs : SchwartzMap.seminorm ℂ (E := Euclidean d) (F := ℂ) 0 j ≤
      derivativeSeminorm d N :=
    Finset.le_sup (f := schwartzSeminormFamily ℂ (Euclidean d) ℂ) hm
  exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ v j x).trans (hs v)

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  {W : LevelGeometry N f c C b A J}

/-- The size estimate at a fixed level yields absolute summability on every
Schwartz test and convergence to a tempered distribution. -/
theorem bad_parts_hasSum (hd : 0 < d) (B : LevelPieces m W) (k : ℤ)
    (K : ℝ) (hK : 0 ≤ K)
    (hlocal : ∀ (Q : (W.partition k).cubes) (v : Schwartz d) (M : ℝ), 0 ≤ M →
      (∀ j ≤ N, ∀ x ∈ star Q.val, ‖iteratedFDeriv ℝ j v x‖ ≤ M * (Q.val.side ^ j)⁻¹) →
      ‖B.bad k Q v‖ ≤ K * M * height k * Q.val.side ^ d) :
    ∃ u : Tempered d, HasSum (B.bad k) u ∧
      ∀ v : Schwartz d, Summable fun Q : (W.partition k).cubes => ‖B.bad k Q v‖ := by
  let V := (volume (level N f k)).toReal
  let L := max 1 V
  have hL : 1 ≤ L := le_max_left _ _
  have hℓ (Q : (W.partition k).cubes) : Q.val.side ≤ L := by
    rcases le_or_gt Q.val.side 1 with h | h
    · exact h.trans hL
    · refine (le_self_pow₀ h.le hd.ne').trans ?_
      exact (cube_size_le_level W k Q).trans (le_max_right _ _)
  let S := derivativeSeminorm d N
  let D := K * L ^ N * height k
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hK (pow_nonneg (zero_le_one.trans hL) _)) (height_pos k).le
  have hBound (v : Schwartz d) (Q : (W.partition k).cubes) :
      ‖B.bad k Q v‖ ≤ (D * S v) * Q.val.side ^ d := by
    have hM : 0 ≤ L ^ N * S v := mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (apply_nonneg _ _)
    refine (hlocal Q v (L ^ N * S v) hM ?_).trans_eq (by dsimp [D]; ring)
    intro j hj x _
    apply (derivativeSeminorm_bound v x hj).trans
    apply (le_mul_inv_iff₀ (pow_pos (side_pos Q.val) _)).2
    rw [mul_comm (S v)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (side_pos Q.val).le (hℓ Q) j).trans (pow_le_pow_right₀ hL hj))
      (apply_nonneg _ _)
  have hs (v : Schwartz d) : Summable fun Q : (W.partition k).cubes => ‖B.bad k Q v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hBound v)
      ((sum_cube_sizes W k).summable.mul_left (D * S v))
  let sumOnTest (v : Schwartz d) := ∑' Q : (W.partition k).cubes, B.bad k Q v
  have hAdd (v w : Schwartz d) : sumOnTest (v + w) = sumOnTest v + sumOnTest w := by
    simp only [sumOnTest, map_add]
    exact (hs v).of_norm.tsum_add (hs w).of_norm
  have hSmul (t : ℂ) (v : Schwartz d) : sumOnTest (t • v) = t • sumOnTest v := by
    simp only [sumOnTest, map_smul]
    exact (hs v).of_norm.tsum_const_smul t
  have hSem (v : Schwartz d) : ‖sumOnTest v‖ ≤ D * V * S v := by
    refine (norm_tsum_le_tsum_norm (hs v)).trans ?_
    have h := (sum_cube_sizes W k).mul_left (D * S v)
    exact ((hs v).tsum_le_tsum (hBound v) h.summable).trans_eq
      (h.tsum_eq.trans (by ring))
  let T : Schwartz d →L[ℂ] ℂ := SchwartzMap.mkCLMtoNormedSpace sumOnTest hAdd
    (by simpa only [RingHom.id_apply] using hSmul) <|
      ⟨derivativeSeminormIndices N, D * V, mul_nonneg hD ENNReal.toReal_nonneg, hSem⟩
  let u : Tempered d := ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ T
  refine ⟨u, ?_, hs⟩
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro v
  have h := ((hs v).of_norm.hasSum : HasSum (fun Q => B.bad k Q v) (sumOnTest v))
  change Tendsto _ _ (𝓝 (sumOnTest v))
  unfold HasSum at h
  simpa only [sum_apply] using h

end BadSum

section BoundedRepresentation

private def smoothingBump (d : ℕ) : ContDiffBump (0 : Euclidean d) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def mollifier (d : ℕ) : Schwartz d :=
  let ρ := smoothingBump d
  let hc : HasCompactSupport (fun z => (ρ.normed volume z : ℂ)) :=
    ρ.hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp)
  hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp ρ.contDiff_normed)

private theorem mollifier_integral : ∫ x, mollifier d x ∂volume = 1 := by
  change ∫ x, ((smoothingBump d).normed volume x : ℂ) ∂volume = _
  rw [integral_complex_ofReal, (smoothingBump d).integral_normed, Complex.ofReal_one]

private theorem mollifier_nonnegative (x : Euclidean d) :
    ‖mollifier d x‖ = (smoothingBump d).normed volume x := by
  change ‖((smoothingBump d).normed volume x : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg ((smoothingBump d).nonneg_normed _)]

private theorem mollifier_support :
    tsupport (mollifier d : Euclidean d → ℂ) ⊆ Metric.closedBall 0 1 :=
  (tsupport_comp_subset (g := Complex.ofReal) (by simp) _).trans
    (smoothingBump d).tsupport_normed_eq.subset

private theorem norm_schwartz_one (v : Schwartz d) :
    ‖v.toLp 1 volume‖ = ∫ x, ‖v x‖ ∂volume := by
  rw [L1.norm_def, ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
  apply integral_congr_ae
  filter_upwards [v.coeFn_toLp 1 volume] with x hx
  simp only [hx]

private theorem bounded_of_l1_test_bound (u : Tempered d) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ v : Schwartz d, ‖u v‖ ≤ K * ∫ x, ‖v x‖ ∂volume) :
    ∃ g : BoundedFunction d, ‖g‖ ≤ K ∧ ofBounded g = u := by
  let T : Schwartz d →ₗ[ℂ] ℂ := (show Schwartz d →L[ℂ] ℂ from u).toLinearMap
  let A : Schwartz d →L[ℂ] Lp ℂ 1 (volume : Measure (Euclidean d)) :=
    SchwartzMap.toLpCLM ℂ ℂ 1 volume
  let L := T.extendOfNorm A.toLinearMap
  have hA : DenseRange A.toLinearMap :=
    SchwartzMap.denseRange_toLpCLM (p := 1) ENNReal.one_ne_top
  have hBound (v : Schwartz d) : ‖T v‖ ≤ K * ‖A v‖ := by
    change ‖u v‖ ≤ K * ‖v.toLp 1 volume‖
    rw [norm_schwartz_one]
    exact h v
  have hL : ‖L‖ ≤ K := T.opNorm_extendOfNorm_le hA hK hBound
  obtain ⟨g, ⟨hg, hNg⟩, _⟩ :=
    ExpandedFA.FunctionSpaces.lp_one_infinity_duality_sigmaFinite volume L
  refine ⟨g, hNg.trans_le hL, ?_⟩
  ext v
  have hEq : L (A v) = u v := T.extendOfNorm_eq hA ⟨K, hBound⟩ v
  rw [← hEq, (hg (A v)).2]
  let : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  rw [ofBounded, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [v.coeFn_toLp 1 volume] with x h
  change v x * g x = (v.toLp 1 volume) x * g x
  rw [h]

/-- A uniform bound on the normalized compact mollifications gives the same
essential supremum bound on the represented distribution. -/
theorem bounded_of_regularization_bound (hd : 0 < d) (u : Tempered d) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ (t : Scale) (x : Euclidean d), ‖convolve (mollifier d) u t x‖ ≤ K) :
    ∃ g : BoundedFunction d, ‖g‖ ≤ K ∧ ofBounded g = u := by
  apply bounded_of_l1_test_bound u K hK
  intro v
  have h := (ExpandedFA.PartIV.HardyFixedMaximal.tempered_regularization hd (mollifier d)
    (show Schwartz d →L[ℂ] ℂ from u)).2 v
  change Tendsto (fun n : ℕ => ∫ x, v x * convolve (mollifier d) u
    ⟨((n : ℝ) + 1)⁻¹, by positivity⟩ x) atTop (𝓝 ((∫ x, mollifier d x) * u v)) at h
  rw [mollifier_integral, one_mul] at h
  apply le_of_tendsto h.norm
  filter_upwards with n
  let t : Scale := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (v.integrable.norm.const_mul K)
  filter_upwards with x
  rw [norm_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hb t x) (norm_nonneg _)

end BoundedRepresentation

section GoodInside

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  {W : LevelGeometry N f c C b A J} (B : LevelPieces m W)

private theorem weight_zero_off_star (k : ℤ) (Q : (W.partition k).cubes)
    {x : Euclidean d} (hx : x ∉ star Q.val) : (W.partition k).weight Q x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (((W.estimates k).support Q).2 h))

theorem good_inside_bound (k : ℤ) {u : Tempered d} (hu : HasSum (B.bad k) u)
    (v : Schwartz d) (hc : HasCompactSupport (v : Euclidean d → ℂ))
    (hv : tsupport v ⊆ W.region k) (P : ℝ) (_hP : 0 ≤ P)
    (hPoly : ∀ Q : (W.partition k).cubes, ∀ x ∈ star Q.val,
      ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P * height k) :
    ‖(f - u) v‖ ≤ P * height k * ∫ x, ‖v x‖ ∂volume := by
  classical
  let S : Set (W.partition k).cubes := {Q | (star Q.val ∩ tsupport v).Nonempty}
  have hS : S.Finite := by
    have hc' : IsCompact (Subtype.val ⁻¹' tsupport v : Set (W.region k)) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_val,
        inter_eq_left.mpr hv]
      exact hc
    have h := ((W.estimates k).locally_finite).finite_nonempty_inter_compact hc'
    apply h.subset
    intro Q hQ
    obtain ⟨x, hx, hx'⟩ := hQ
    exact ⟨⟨x, hv hx'⟩, hx, hx'⟩
  let s := hS.toFinset
  have hzero (Q : (W.partition k).cubes) (hQ : Q ∉ s) : B.bad k Q v = 0 := by
    apply B.supported
    intro x hx
    have hsx : x ∈ star Q.val := (W.estimates k).support Q |>.2 hx
    exact image_eq_zero_of_notMem_tsupport (fun hvx => hQ (hS.mem_toFinset.mpr ⟨x, hsx, hvx⟩))
  have hu' : u v = ∑ Q ∈ s, B.bad k Q v :=
    ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ v).hasSum hu).unique
      (hasSum_sum_of_ne_finset_zero hzero)
  let ζ := (W.partition k).weight
  let T (Q : (W.partition k).cubes) :=
    SchwartzMap.smulLeftCLM ℂ (fun x => (ζ Q x : ℂ)) v
  let F (Q : (W.partition k).cubes) (x : Euclidean d) :=
    v x * ((ζ Q x : ℂ) * polynomial Q.val (B.coeff k Q) x)
  have hT : ∑ Q ∈ s, T Q = v := by
    ext x
    have ht (Q : (W.partition k).cubes) : T Q x = (ζ Q x : ℂ) * v x :=
      SchwartzMap.smulLeftCLM_apply_apply (weight_complex_growth ((W.estimates k).smooth Q)
        ((W.estimates k).support Q).1) v x
    simp only [sum_apply, ht, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hx : x ∈ tsupport v
    · have ht : HasSum (fun Q => ζ Q x) 1 := (W.estimates k).unity x (hv hx)
      have he : (∑ Q ∈ s, ζ Q x) = 1 := (hasSum_sum_of_ne_finset_zero (s := s) (fun Q hQ =>
        weight_zero_off_star k Q (fun hx' => hQ (hS.mem_toFinset.mpr ⟨x, hx', hx⟩)))).unique ht
      rw [he, Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hFint (Q : (W.partition k).cubes) : Integrable (F Q) volume := by
    have he (x : Euclidean d) : F Q x =
        (ζ Q x : ℂ) * (v x * polynomial Q.val (B.coeff k Q) x) := by dsimp [F]; ring
    change Integrable (fun x => F Q x) volume
    simp_rw [he]
    exact weighted_integrable ((W.estimates k).smooth Q).continuous ((W.estimates k).support Q).1
      (v.continuous.mul (polynomial_smooth Q.val _).continuous)
  have hu'' : u v = f v - ∫ x, ∑ Q ∈ s, F Q x ∂volume := by
    simp only [hu', B.bad_eq, Finset.sum_sub_distrib]
    change (∑ Q ∈ s, f (T Q) - ∑ Q ∈ s, ∫ x, F Q x ∂volume) = _
    rw [← map_sum, hT, integral_finsetSum _ (fun Q _ => hFint Q)]
  change ‖f v - u v‖ ≤ _
  rw [hu'', sub_sub_cancel]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (v.integrable.norm.const_mul _)
  filter_upwards with x
  by_cases hx : x ∈ tsupport v
  · have ht : HasSum (fun Q => ζ Q x) 1 := (W.estimates k).unity x (hv hx)
    have he : (∑ Q ∈ s, ζ Q x) = 1 := (hasSum_sum_of_ne_finset_zero (s := s) (fun Q hQ =>
      weight_zero_off_star k Q (fun hx' => hQ (hS.mem_toFinset.mpr ⟨x, hx', hx⟩)))).unique ht
    calc
      _ ≤ ∑ Q ∈ s, ‖F Q x‖ := norm_sum_le _ _
      _ ≤ ∑ Q ∈ s, (P * height k * ‖v x‖) * ζ Q x := by
        apply Finset.sum_le_sum
        intro Q _
        by_cases hstar : x ∈ star Q.val
        · have hn : 0 ≤ ζ Q x := (W.estimates k).nonnegative Q x
          simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
          calc
            ‖v x‖ * (ζ Q x * ‖polynomial Q.val (B.coeff k Q) x‖) ≤
              ‖v x‖ * (ζ Q x * (P * height k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPoly Q x hstar) hn)
                (norm_nonneg _)
            _ = _ := by ring
        · simp [F, ζ, weight_zero_off_star k Q hstar]
      _ = _ := by rw [← Finset.mul_sum, he, mul_one]
  · simp [F, image_eq_zero_of_notMem_tsupport hx]

end GoodInside

section MollifierBounds

open ExpandedFA.PartIV.HardyFixedMaximalSpec (kernelTest)

private abbrev smoothingTest (t : Scale) (x : Euclidean d) :=
  kernelTest (mollifier d) t x

private theorem smoothingTest_support (t : Scale) (x : Euclidean d) :
    tsupport (smoothingTest t x : Euclidean d → ℂ) ⊆ Metric.closedBall x t.val := by
  have he : (smoothingTest t x : Euclidean d → ℂ) = fun y =>
      (t.val ^ d)⁻¹ • mollifier d (t.val⁻¹ • (x - y)) := funext (kernelTest_apply _ _ _)
  rw [he]
  intro y hy
  have hs := tsupport_smul_subset_right (fun _ => (t.val ^ d)⁻¹)
    (fun y => mollifier d (t.val⁻¹ • (x - y))) hy
  have h := Metric.mem_closedBall.mp (mollifier_support
    (tsupport_comp_subset_preimage (f := fun y => t.val⁻¹ • (x - y)) (mollifier d)
      (by fun_prop) hs))
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr t.property)] at h
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  simpa only [mul_one] using (inv_mul_le_iff₀ t.property).mp h

private theorem smoothingTest_l1 (t : Scale) (x : Euclidean d) :
    ∫ y, ‖smoothingTest t x y‖ ∂volume = 1 := by
  have hn (y : Euclidean d) :
      ‖smoothingTest t x y‖ = (t.val ^ d)⁻¹ * ‖mollifier d (t.val⁻¹ • (x - y))‖ := by
    rw [kernelTest_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
      (pow_nonneg t.property.le _))]
  simp_rw [hn]
  rw [integral_const_mul]
  let g : Euclidean d → ℝ := fun z => ‖mollifier d z‖
  have h₁ := integral_sub_left_eq_self (fun z : Euclidean d => g (t.val⁻¹ • z)) volume x
  have h₂ := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure (Euclidean d)) g t.property.le
  change (t.val ^ d)⁻¹ * (∫ y, g (t.val⁻¹ • (x - y))) = _
  rw [h₁, h₂, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ t.property.ne'), one_mul]
  simp_rw [g, mollifier_nonnegative]
  exact (smoothingBump d).integral_normed

private theorem smoothingTest_derivative (N d : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ t : Scale, ∀ x y : Euclidean d, ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j (smoothingTest t x) y‖ ≤ H * (t.val ^ d)⁻¹ * (t.val ^ j)⁻¹ := by
  let H := 1 + derivativeSeminorm d N (mollifier d)
  have hH : 0 < H := lt_add_of_pos_of_le one_pos (apply_nonneg _ _)
  refine ⟨H, hH, fun t x y j hj => ?_⟩
  let u : Euclidean d → ℂ := fun z => mollifier d (t.val⁻¹ • x + z)
  have hu : ContDiff ℝ j u := ((mollifier d).smooth j).comp (by fun_prop)
  have he : (smoothingTest t x : Euclidean d → ℂ) =
      fun y => (t.val ^ d)⁻¹ • u ((-t.val⁻¹) • y) := by
    funext y
    rw [kernelTest_apply]
    simp [u, sub_eq_add_neg]
  have ht : ContDiff ℝ j (fun z : Euclidean d => u ((-t.val⁻¹) • z)) := hu.comp (by fun_prop)
  rw [he, iteratedFDeriv_const_smul_apply' ht.contDiffAt,
    congrFun (iteratedFDeriv_comp_const_smul (-t.val⁻¹) hu) y, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg t.property.le _)),
    Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (inv_pos.mpr t.property), inv_pow]
  have hD : ‖iteratedFDeriv ℝ j u ((-t.val⁻¹) • y)‖ ≤ H := by
    unfold u
    rw [iteratedFDeriv_comp_add_left]
    exact (derivativeSeminorm_bound (mollifier d) _ hj).trans (by dsimp [H]; linarith)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD
    (inv_nonneg.mpr (pow_nonneg t.property.le _)))
    (inv_nonneg.mpr (pow_nonneg t.property.le _))).trans_eq (by ring)

private theorem support_ball_inter_of_nonzero {f : Tempered d} {c C b : ℝ}
    {A : ℕ → ℝ} {J : ℕ} {W : LevelGeometry N f c C b A J} (B : LevelPieces m W)
    (k : ℤ) (Q : (W.partition k).cubes) (x : Euclidean d) (t : Scale)
    (h : B.bad k Q (smoothingTest t x) ≠ 0) :
    (star Q.val ∩ Metric.closedBall x t.val).Nonempty := by
  by_contra hh
  apply h
  apply B.supported
  intro y hy
  exact image_eq_zero_of_notMem_tsupport fun hv =>
    hh ⟨y, (W.estimates k).support Q |>.2 hy, smoothingTest_support t x hv⟩

private theorem nearby_cube_geometry {f : Tempered d} {c C b : ℝ}
    {A : ℕ → ℝ} {J : ℕ} (W : LevelGeometry N f c C b A J)
    (hc : 0 < c) (k : ℤ) (Q : (W.partition k).cubes) (x y : Euclidean d) (t : Scale)
    (hy : y ∉ W.region k) (hxy : dist x y ≤ 2 * t.val)
    (hMeet : (star Q.val ∩ Metric.closedBall x t.val).Nonempty) :
    Q.val.side ≤ (3 / c) * t.val ∧
      halfOpenCube Q.val ⊆ Metric.closedBall x ((1 + 2 * cubeRadius d * (3 / c)) * t.val) := by
  obtain ⟨z, hz, hzt⟩ := hMeet
  have hzy : dist z y ≤ 3 * t.val := (dist_triangle z x y).trans (by
    have := Metric.mem_closedBall.mp hzt
    linarith)
  have hside := ((W.estimates k).distance Q z hz).1.trans
    ((Metric.infDist_le_dist_of_mem hy).trans hzy)
  have hℓ : Q.val.side ≤ (3 / c) * t.val := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hside)
  refine ⟨hℓ, fun w hw => ?_⟩
  have hwz := dist_triangle w (cubeCenter Q.val) z
  have hw' := Metric.mem_closedBall.mp (star_subset_ball Q.val (halfOpenCube_subset_star _ hw))
  have hz' := Metric.mem_closedBall.mp (star_subset_ball Q.val hz)
  have hR : 0 ≤ cubeRadius d := by unfold cubeRadius; positivity
  apply Metric.mem_closedBall.mpr
  rw [dist_comm (cubeCenter Q.val) z] at hwz
  calc
    dist w x ≤ dist w z + dist z x := dist_triangle _ _ _
    _ ≤ (2 * cubeRadius d) * Q.val.side + t.val := by
      linarith [Metric.mem_closedBall.mp hzt]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hℓ (mul_nonneg zero_le_two hR)]

end MollifierBounds

section GoodPartsConstruction

variable {f : Tempered d} {c C b : ℝ} {A : ℕ → ℝ} {J : ℕ}
  {W : LevelGeometry N f c C b A J}

private theorem selected_cube_sizes (k : ℤ) (S : Set (W.partition k).cubes)
    (x : Euclidean d) (r : ℝ)
    (hS : ∀ Q ∈ S, halfOpenCube Q.val ⊆ Metric.closedBall x r) :
    ∃ V : ℝ, V ≤ (volume (Metric.closedBall x r)).toReal ∧
      HasSum (fun Q : (W.partition k).cubes =>
        S.indicator (fun Q => Q.val.side ^ d) Q) V := by
  classical
  let F (Q : (W.partition k).cubes) :=
    if Q ∈ S then halfOpenCube Q.val else ∅
  have hFle (Q : (W.partition k).cubes) : F Q ⊆ halfOpenCube Q.val := by
    by_cases h : Q ∈ S <;> simp [F, h]
  have hm (Q : (W.partition k).cubes) : MeasurableSet (F Q) := by
    by_cases h : Q ∈ S
    · simpa [F, h] using (W.estimates k).measurable Q
    · simp [F, h]
  have hdisj : Pairwise (fun Q R => Disjoint (F Q) (F R)) := by
    intro Q R h
    exact ((W.estimates k).disjoint Q.property R.property (fun he => h (Subtype.ext he))).mono
      (hFle Q) (hFle R)
  have hsub : (⋃ Q, F Q) ⊆ Metric.closedBall x r :=
    iUnion_subset fun Q => by by_cases h : Q ∈ S <;> simp [F, h, hS]
  have := Set.Countable.to_subtype (W.estimates k).countable
  have hsum := measure_iUnion (μ := volume) hdisj hm
  have hv : volume (⋃ Q, F Q) < ⊤ := (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hp (Q : (W.partition k).cubes) :
      (volume (F Q)).toReal = S.indicator (fun Q => Q.val.side ^ d) Q := by
    by_cases h : Q ∈ S
    · rw [Set.indicator_of_mem h, show F Q = halfOpenCube Q.val from ite_eq_left h,
        (W.estimates k).volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (side_pos Q.val).le]
    · simp [F, h]
  have htop : (∑' Q, volume (F Q)) ≠ ⊤ := hsum ▸ hv.ne
  refine ⟨(volume (⋃ Q, F Q)).toReal, ENNReal.toReal_mono measure_closedBall_lt_top.ne
    (measure_mono hsub), ?_⟩
  rw [hsum, ENNReal.tsum_toReal_eq (fun Q => ENNReal.ne_top_of_tsum_ne_top htop Q)]
  simpa only [hp] using (ENNReal.summable_toReal htop).hasSum

/-- Construct the good function at each level using the mollifier estimate.
The near-boundary estimate only needs the volume power of the local sizes. -/
theorem exists_goodParts (d m N : ℕ) (hd : 0 < d) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (P : ℝ) (hP : 0 ≤ P) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : Tempered d} {b : ℝ} {J : ℕ}
      (W : LevelGeometry N f c C b A J) (B : LevelPieces m W),
      (∀ k (Q : (W.partition k).cubes), ∀ x ∈ star Q.val,
        ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P * height k) →
      ∃ G : GoodParts B, ∀ k, ‖G.good k‖ ≤ K * height k := by
  obtain ⟨H, hH, hkern⟩ := smoothingTest_derivative N d
  obtain ⟨T, hT, hloc⟩ := localized_action d N hd 2 zero_lt_two
  obtain ⟨D, hD, hAct⟩ := bad_piece_action_bound d m N hd hC A hA P hP
  let L := max 1 (3 / c)
  let R := 1 + 2 * cubeRadius d * (3 / c)
  let M := H * L ^ N
  let Z := D * M * (ballVolumeConstant d * R ^ d)
  let K := P + T * H + Z
  have hL : 1 ≤ L := le_max_left .. 
  have hM : 0 < M := mul_pos hH (pow_pos (zero_lt_one.trans_le hL) _)
  have hR : 0 < R := by
    unfold R cubeRadius
    positivity
  have hZ : 0 ≤ Z := by
    dsimp only [Z, ballVolumeConstant]
    positivity
  have hK : 0 < K := by dsimp [K]; linarith [mul_pos hT hH]
  refine ⟨K, hK, ?_⟩
  intro f b J W B hB
  have hs (k : ℤ) := bad_parts_hasSum hd B k D hD.le
    (fun Q v a ha hv => hAct W B hB k Q v v a (v.smooth ⊤) (fun _ _ => rfl) ha hv)
  choose u hu hsum using hs
  have hMoll (k : ℤ) (t : Scale) (x : Euclidean d) :
      ‖(f - u k) (smoothingTest t x)‖ ≤ K * height k := by
    let v := smoothingTest t x
    by_cases hx : Metric.closedBall x t.val ⊆ W.region k
    · refine (good_inside_bound B k (hu k) v
        ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport v)
          (smoothingTest_support t x))
        ((smoothingTest_support t x).trans hx) P hP (hB k)).trans ?_
      rw [smoothingTest_l1, mul_one]
      apply mul_le_mul_of_nonneg_right _ (height_pos k).le
      dsimp [K]
      linarith [mul_pos hT hH]
    · obtain ⟨y, hy, hyU⟩ := Set.not_subset.mp hx
      have hxy : dist x y ≤ 2 * t.val := by
        rw [dist_comm]
        linarith [Metric.mem_closedBall.mp hy, t.property]
      have hyG : grandMaximal N f y ≤ ENNReal.ofReal (height k) :=
        le_of_not_gt (show y ∉ level N f k by rw [← W.region_eq k]; exact hyU)
      have hD₂ : dist y x ≤ 2 * t.val := by rwa [dist_comm]
      have hf := hloc f v t.val (H * (t.val ^ d)⁻¹) x y t.property
        (mul_nonneg hH.le (inv_nonneg.mpr (pow_nonneg t.property.le _))) hD₂
        ((smoothingTest_support t x).trans (Metric.closedBall_subset_closedBall (by linarith [t.property])))
        (fun j hj z => hkern t x z j hj)
      have hf' : ‖f v‖ ≤ T * H * height k := by
        have hmul (w : ℝ≥0∞) : ENNReal.ofReal (T * (H * (t.val ^ d)⁻¹) * t.val ^ d) * w =
            ENNReal.ofReal (T * H) * w := by
          congr 2
          field_simp [t.property.ne']
        rw [hmul] at hf
        have he := hf.trans (mul_le_mul_of_nonneg_left hyG bot_le)
        rwa [← ENNReal.ofReal_mul (mul_nonneg hT.le hH.le), ← ofReal_norm,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hT.le hH.le) (height_pos k).le)] at he
      let S : Set (W.partition k).cubes := {Q | (star Q.val ∩ Metric.closedBall x t.val).Nonempty}
      obtain ⟨V, hV, hVS⟩ := selected_cube_sizes (W := W) k S x (R * t.val)
        (fun Q hQ => (nearby_cube_geometry W hc k Q x y t hyU hxy hQ).2)
      let U := D * (M * (t.val ^ d)⁻¹) * height k
      have hU : 0 ≤ U := by
        dsimp only [U]
        have := t.property
        have := height_pos k
        positivity
      have hUV (Q : (W.partition k).cubes) :
          ‖B.bad k Q v‖ ≤ U * S.indicator (fun Q => Q.val.side ^ d) Q := by
        by_cases hQ : Q ∈ S
        · rw [Set.indicator_of_mem hQ]
          have hℓ := (nearby_cube_geometry W hc k Q x y t hyU hxy hQ).1
          have hℓ' : Q.val.side ≤ L * t.val :=
            hℓ.trans (mul_le_mul_of_nonneg_right (le_max_right ..) t.property.le)
          apply hAct W B hB k Q v v (M * (t.val ^ d)⁻¹) (v.smooth ⊤)
            (fun _ _ => rfl) (mul_nonneg hM.le (inv_nonneg.mpr (pow_nonneg t.property.le _)))
          intro j hj z _
          apply (hkern t x z j hj).trans
          apply (le_mul_inv_iff₀ (pow_pos (side_pos Q.val) _)).2
          calc
            H * (t.val ^ d)⁻¹ * (t.val ^ j)⁻¹ * Q.val.side ^ j
              ≤ H * (t.val ^ d)⁻¹ * (t.val ^ j)⁻¹ * (L * t.val) ^ j := by
                have := t.property
                have := side_pos Q.val
                gcongr
            _ = H * (t.val ^ d)⁻¹ * L ^ j := by rw [mul_pow]; field_simp [t.property.ne']
            _ ≤ M * (t.val ^ d)⁻¹ := by
              dsimp only [M]
              rw [mul_comm (H * L ^ N), ← mul_assoc, mul_comm ((t.val ^ d)⁻¹) H]
              have := t.property
              gcongr
        · rw [Set.indicator_of_notMem hQ, mul_zero]
          have hz : B.bad k Q v = 0 := by
            by_contra hn
            exact hQ (support_ball_inter_of_nonzero B k Q x t hn)
          rw [hz, norm_zero]
      have hsum' : HasSum (fun Q => B.bad k Q v) (u k v) :=
        (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ v).hasSum (hu k)
      have hu' := hsum'.norm_le_of_bounded (hVS.mul_left U) hUV
      have hu'' : ‖u k v‖ ≤ Z * height k := by
        refine hu'.trans ((mul_le_mul_of_nonneg_left hV hU).trans_eq ?_)
        rw [ball_volume hd x (mul_nonneg hR.le t.property.le), mul_pow]
        dsimp only [U, Z]
        field_simp [t.property.ne']
      exact (norm_sub_le _ _).trans <| (add_le_add hf' hu'').trans (by
        dsimp [K]
        nlinarith [mul_nonneg hP (height_pos k).le])
  have hgood (k : ℤ) := bounded_of_regularization_bound hd (f - u k) (K * height k)
    (mul_nonneg hK.le (height_pos k).le) (hMoll k)
  choose g hg heq using hgood
  refine ⟨⟨g, fun k => ?_⟩, hg⟩
  rw [heq, sub_sub_cancel]
  exact hu k

end GoodPartsConstruction

section Taylor

private def finiteTaylorSeries (v : Schwartz d) (a : Euclidean d) (m : ℕ) :
    FormalMultilinearSeries ℝ (Euclidean d) ℂ :=
  fun j => if j ≤ m then (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j v a else 0

private def taylorTest (v : Schwartz d) (a : Euclidean d) (m : ℕ) (x : Euclidean d) :=
  ∑ j ∈ Finset.range (m + 1),
    (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j v a (fun _ => x - a)

private theorem finiteTaylor_powerSeries (v : Schwartz d) (a : Euclidean d) (m : ℕ) :
    HasFiniteFPowerSeriesOnBall (taylorTest v a m) (finiteTaylorSeries v a m) a (m + 1) ⊤ := by
  apply HasFiniteFPowerSeriesOnBall.mk'
  · intro j hj
    simp [finiteTaylorSeries, show ¬ j ≤ m by omega]
  · exact ENNReal.zero_lt_top
  · intro y _
    unfold taylorTest
    rw [add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro j hj
    simp [finiteTaylorSeries, Nat.le_of_lt_succ (Finset.mem_range.mp hj)]

private theorem smooth_times_differentiable (v : Schwartz d) (j : ℕ) (a : Euclidean d) :
    D04.TimesDifferentiableAt j (univ : Set (Euclidean d)) v a :=
  D04.crOn_timesDifferentiableAt j univ v isOpen_univ
    ((D04.crOn_iff_contDiffOn j univ v isOpen_univ).mpr (v.smooth j).contDiffOn) a (mem_univ a)

private theorem taylorTest_deriv_center (v : Schwartz d) (a : Euclidean d) {j m : ℕ}
    (hj : j ≤ m) :
    iteratedFDeriv ℝ j (taylorTest v a m) a = iteratedFDeriv ℝ j v a := by
  ext w
  rw [(finiteTaylor_powerSeries v a m).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [finiteTaylorSeries, ite_eq_left hj, smul_apply]
  have h (σ : Equiv.Perm (Fin j)) :
      iteratedFDeriv ℝ j v a (fun i => w (σ i)) = iteratedFDeriv ℝ j v a w :=
    D04.higherDifferential_symmetric j univ v a (smooth_times_differentiable v j a) σ w
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [mul_inv_cancel₀ (by exact_mod_cast j.factorial_ne_zero), one_smul]

private theorem taylorTest_deriv_high (v : Schwartz d) (a x : Euclidean d) {j m : ℕ}
    (hj : m < j) :
    iteratedFDeriv ℝ j (taylorTest v a m) x = 0 := by
  have hx : (‖x - a‖₊ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
  have H := (finiteTaylor_powerSeries v a m).changeOrigin hx
  rw [add_sub_cancel] at H
  ext w
  rw [H.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace, H.finite j hj]
  simp

private theorem taylorTest_smooth (v : Schwartz d) (a : Euclidean d) (m : ℕ) :
    ContDiff ℝ ∞ (taylorTest v a m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ((finiteTaylor_powerSeries v a m).cpolynomialAt_of_mem (by simp)).contDiffAt

private def asD04Index (α : MultiIndex d m) : D04.DerivativeMultiIndex d :=
  fun i => α.val i

private def taylorCoefficients (v : Schwartz d) (Q : DyadicCube d) (m : ℕ) :
    Coefficients d m :=
  fun α => ((Q.side ^ D04.multiIndexDegree (asD04Index α)) /
      (D04.multiIndexFactorial (asD04Index α) : ℝ)) •
    D04.multiIndexPartial (asD04Index α) v (cubeCenter Q)

private theorem taylorTest_eq_polynomial (v : Schwartz d) (Q : DyadicCube d) (m : ℕ) :
    taylorTest v (cubeCenter Q) m = polynomial Q (taylorCoefficients v Q m) := by
  classical
  funext x
  change D04.taylorPolynomial m v (cubeCenter Q) (x - cubeCenter Q) = _
  rw [D04.taylorPolynomial_eq_multiIndex m univ v _ (smooth_times_differentiable v m _)]
  symm
  unfold polynomial D04.multiIndexTaylorPolynomial
    Specs.D04.C03.FactorialBridge.Model.multiIndexTaylorPolynomial
  let g (α : D04.DerivativeMultiIndex d) : ℂ :=
    (D04.multiIndexMonomial α (x - cubeCenter Q) / (D04.multiIndexFactorial α : ℝ)) •
      D04.multiIndexPartial α v (cubeCenter Q)
  change _ = ∑ j ∈ Finset.range (m+1), ∑ α ∈ D04.multiIndices d j, g α
  rw [Finset.sum_sigma' (Finset.range (m+1)) (D04.multiIndices d) (fun _ α => g α)]
  refine Finset.sum_bij
    (fun α _ => ⟨D04.multiIndexDegree (asD04Index α), asD04Index α⟩) ?_ ?_ ?_ ?_
  · intro α _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le α.property),
      (D04.mem_multiIndices_iff (asD04Index α)).mpr rfl⟩
  · intro α _ β _ heq
    have h := congrArg Sigma.snd heq
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun h i)
  · rintro ⟨j, α⟩ ha
    obtain ⟨hj, hα⟩ := Finset.mem_sigma.mp ha
    have hdeg := ((D04.mem_multiIndices_iff α).mp hα).trans_le
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hi (i : Fin d) : α i < m + 1 :=
      Nat.lt_succ_of_le ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans hdeg)
    let β : MultiIndex d m := ⟨fun i => ⟨α i, hi i⟩, hdeg⟩
    refine ⟨β, Finset.mem_univ _, ?_⟩
    have he : asD04Index β = α := rfl
    change (⟨D04.multiIndexDegree (asD04Index β), asD04Index β⟩ :
      Σ _ : ℕ, D04.DerivativeMultiIndex d) = ⟨j, α⟩
    rw [he, (D04.mem_multiIndices_iff α).mp hα]
  · intro α _
    have hs : (Q.side ^ D04.multiIndexDegree (asD04Index α) : ℂ) *
        scaledMonomial Q α x = (D04.multiIndexMonomial (asD04Index α) (x - cubeCenter Q) : ℂ) := by
      unfold D04.multiIndexDegree D04.multiIndexMonomial
        Specs.D04.C03.HigherInterfaces.Model.multiIndexDegree
        Specs.D04.C03.HigherInterfaces.Model.multiIndexMonomial scaledMonomial
      push_cast
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      change (Q.side : ℂ) ^ (α.val i : ℕ) *
        (((x i : ℂ) - (Q.center i : ℂ)) * (Q.side : ℂ)⁻¹) ^ (α.val i : ℕ) =
          ((x i - Q.center i : ℝ) : ℂ) ^ (α.val i : ℕ)
      rw [← mul_pow]
      push_cast
      congr 1
      have := side_pos Q
      field_simp [this.ne']
    change taylorCoefficients v Q m α * scaledMonomial Q α x =
      (D04.multiIndexMonomial (asD04Index α) (x - cubeCenter Q) /
        (D04.multiIndexFactorial (asD04Index α) : ℝ)) • _
    unfold taylorCoefficients
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    rw [← hs]
    ring

private theorem taylor_remainder_derivative_ball (v : Schwartz d) (a : Euclidean d) (m : ℕ)
    (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (hj : j ≤ m + 1) (x : Euclidean d)
    (hx : x ∈ Metric.closedBall a r) :
    ‖iteratedFDeriv ℝ j (fun x => v x - taylorTest v a m x) x‖ ≤
      SchwartzMap.seminorm ℂ 0 (m + 1) v * r ^ (m + 1 - j) := by
  let u : Euclidean d → ℂ := fun x => v x - taylorTest v a m x
  let S := SchwartzMap.seminorm ℂ 0 (m + 1) v
  have hu : ContDiff ℝ ∞ u := (v.smooth ⊤).sub (taylorTest_smooth v a m)
  have hDer (i : ℕ) (y : Euclidean d) : iteratedFDeriv ℝ i u y =
      iteratedFDeriv ℝ i v y - iteratedFDeriv ℝ i (taylorTest v a m) y :=
    iteratedFDeriv_sub_apply (v.smooth i).contDiffAt
      ((taylorTest_smooth v a m).of_le (by simp : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
  have h (q : ℕ) : ∀ j, j + q = m + 1 → ∀ x ∈ Metric.closedBall a r,
      ‖iteratedFDeriv ℝ j u x‖ ≤ S * r ^ q := by
    induction q with
    | zero =>
      intro j hj x hx
      have hJ : j = m + 1 := by omega
      subst j
      rw [hDer, taylorTest_deriv_high v a x (Nat.lt_succ_self m), sub_zero, pow_zero, mul_one]
      exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ v _ x
    | succ q ih =>
      intro j hj x hx
      have hj' : j ≤ m := by omega
      have hdiff (x : Euclidean d) : DifferentiableAt ℝ (iteratedFDeriv ℝ j u) x := by
        have h' : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞ω) u := hu.of_le (by simp)
        exact h'.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
      have hD (x : Euclidean d) (hx : x ∈ Metric.closedBall a r) :
          ‖fderiv ℝ (iteratedFDeriv ℝ j u) x‖ ≤ S * r ^ q := by
        rw [norm_fderiv_iteratedFDeriv]
        exact ih (j + 1) (by omega) x hx
      have hh := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hdiff x) hD (Metric.mem_closedBall_self hr) hx
      rw [hDer j a, taylorTest_deriv_center v a hj', sub_self, sub_zero] at hh
      have hS : 0 ≤ S * r ^ q := mul_nonneg (apply_nonneg _ _) (pow_nonneg hr _)
      exact (hh.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) hS)).trans_eq
        (by rw [pow_succ, mul_assoc])
  exact h (m + 1 - j) j (by omega) x hx

private theorem scaled_taylor_derivative (v : Schwartz d) (hm : m + 1 ≤ N)
    (L : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (Q : DyadicCube d), Q.side ≤ L → ∀ j ≤ N, ∀ x ∈ star Q,
      ‖iteratedFDeriv ℝ j (fun z => v z - taylorTest v (cubeCenter Q) m z) x‖ ≤
        D * Q.side ^ (m + 1) * (Q.side ^ j)⁻¹ := by
  let S := derivativeSeminorm d N v
  let R := max 1 (cubeRadius d)
  let L' := max 1 L
  let D := 1 + S * (R ^ (m+1) + L' ^ N)
  have hR : 1 ≤ R := le_max_left .. 
  have hL : 1 ≤ L' := le_max_left ..
  have h0 : 0 ≤ S := apply_nonneg _ _
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg h0 (add_nonneg (pow_nonneg (zero_le_one.trans hR) _) (pow_nonneg (zero_le_one.trans hL) _)))
  refine ⟨D, hD, fun Q hQ j hj x hx => ?_⟩
  have hℓ := side_pos Q
  have hR0 : 0 ≤ cubeRadius d := by unfold cubeRadius; positivity
  apply (le_mul_inv_iff₀ (pow_pos hℓ _)).2
  by_cases hj' : j ≤ m + 1
  · have ht := taylor_remainder_derivative_ball v (cubeCenter Q) m (cubeRadius d * Q.side)
      (mul_nonneg hR0 hℓ.le) j hj' x (star_subset_ball Q hx)
    have hS : SchwartzMap.seminorm ℂ 0 (m + 1) v ≤ S := by
      have hmem : (0, m+1) ∈ derivativeSeminormIndices N :=
        Finset.mem_image_of_mem (fun a => (0, a)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      exact (Finset.le_sup (f := schwartzSeminormFamily ℂ (Euclidean d) ℂ) hmem) v
    have hpow : cubeRadius d ^ (m + 1 - j) ≤ R ^ (m + 1) :=
      (pow_le_pow_left₀ hR0 (le_max_right ..) _).trans (pow_le_pow_right₀ hR (Nat.sub_le _ _))
    calc
      _ ≤ (S * (R ^ (m+1) * Q.side ^ (m+1-j))) * Q.side ^ j := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hℓ.le _)
        refine ht.trans ?_
        rw [mul_pow]
        gcongr
      _ ≤ D * Q.side ^ (m+1) := by
        rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hj', ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hℓ.le _)
        dsimp only [D]
        linarith [mul_nonneg h0 (pow_nonneg (zero_le_one.trans hL) N)]
  · have hjm : m < j := by omega
    have hjd := iteratedFDeriv_sub_apply (x := x) (v.smooth j).contDiffAt
      ((taylorTest_smooth v (cubeCenter Q) m).of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
    change ‖iteratedFDeriv ℝ j ((v : Euclidean d → ℂ) - taylorTest v (cubeCenter Q) m) x‖ * _ ≤ _
    rw [hjd, taylorTest_deriv_high v (cubeCenter Q) x hjm, sub_zero]
    calc
      _ ≤ S * (L' ^ (j - (m+1)) * Q.side ^ (m+1)) := by
        have hjl : Q.side ^ j ≤ L' ^ (j - (m+1)) * Q.side ^ (m+1) := by
          nth_rw 1 [show j = j - (m+1) + (m+1) by omega, pow_add]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓ.le
            (hQ.trans (le_max_right ..)) _) (pow_nonneg hℓ.le _)
        exact mul_le_mul (derivativeSeminorm_bound v x hj) hjl (pow_nonneg hℓ.le _) h0
      _ ≤ D * Q.side ^ (m+1) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hℓ.le _)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL ((Nat.sub_le _ _).trans hj)) h0).trans
          (by dsimp only [D]; linarith [mul_nonneg h0 (pow_nonneg (zero_le_one.trans hR) (m+1))])

private theorem polynomialSchwartz_extension (Q : DyadicCube d) (a : Coefficients d m) :
    ∃ w : Schwartz d, EqOn w (polynomial Q a) (star Q) := by
  let r := cubeRadius d * Q.side
  have hr : 0 < r := by
    apply mul_pos _ (side_pos Q)
    unfold cubeRadius
    positivity
  let bump : ContDiffBump (cubeCenter Q) :=
    ⟨r, r + 1, hr, lt_add_one r⟩
  refine ⟨weightedPolynomial Q a bump bump.contDiff bump.hasCompactSupport, ?_⟩
  intro x hx
  rw [weightedPolynomial_apply, bump.one_of_mem_closedBall (star_subset_ball Q hx),
    Complex.ofReal_one, one_mul]

theorem bad_pieces_taylor_bound (d m N : ℕ) (hd : 0 < d) (hm : m + 1 ≤ N)
    {C : ℝ} (hC : 0 < C) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (P : ℝ) (hP : 0 ≤ P) {f : Tempered d} {c b : ℝ} {J : ℕ}
    (W : LevelGeometry N f c C b A J) (B : LevelPieces m W)
    (hPoly : ∀ k (Q : (W.partition k).cubes), ∀ x ∈ star Q.val,
      ‖polynomial Q.val (B.coeff k Q) x‖ ≤ P * height k) :
    ∀ (v : Schwartz d) L, 0 < L → ∃ D : ℝ, 0 < D ∧
      ∀ k (Q : (W.partition k).cubes), Q.val.side ≤ L →
        ‖B.bad k Q v‖ ≤ D * height k * Q.val.side ^ d * Q.val.side ^ (m + 1) := by
  obtain ⟨T, hT, hAct⟩ := bad_piece_action_bound d m N hd hC A hA P hP
  intro v L _
  obtain ⟨D, hD, hder⟩ := scaled_taylor_derivative v hm L
  refine ⟨T * D, mul_pos hT hD, fun k Q hQ => ?_⟩
  let a := taylorCoefficients v Q.val m
  obtain ⟨w, hw⟩ := polynomialSchwartz_extension Q.val a
  have hzero := B.cancellation k Q a w (hw.mono ((W.estimates k).support Q).2)
  have hEq : B.bad k Q (v - w) = B.bad k Q v := by rw [map_sub, hzero, sub_zero]
  let u : Euclidean d → ℂ := fun x => v x - taylorTest v (cubeCenter Q.val) m x
  have hu : ContDiff ℝ ∞ u := (v.smooth ⊤).sub (taylorTest_smooth _ _ _)
  have huv : EqOn u (⇑(v - w)) (tsupport ((W.partition k).weight Q)) := by
    intro x hx
    change v x - taylorTest v (cubeCenter Q.val) m x = v x - w x
    rw [taylorTest_eq_polynomial, hw ((W.estimates k).support Q |>.2 hx)]
  rw [← hEq]
  exact (hAct W B hPoly k Q u (v - w) (D * Q.val.side ^ (m+1)) hu huv
    (mul_nonneg hD.le (pow_nonneg (side_pos Q.val).le _)) (hder Q.val hQ)).trans_eq (by ring)

end Taylor

/-- The simultaneous good and bad decompositions at the integer Hardy levels. -/
theorem exists_decomposition :
    Specs.FourierAN06.Hardy.HardyLevelDecomposition.Decomposition := by
  intro d p N hAdm
  obtain ⟨hd, hp, _, hm⟩ := hAdm
  let m := cancellationOrder d p
  obtain ⟨c, C, b, A, J, hc, hC, hb, hA, hJ, hW⟩ := exists_levelGeometry d hd
  obtain ⟨P, hP, hB⟩ := exists_bounded_levelPieces d m N hd C b hC hb A (fun j => (hA j).le)
  have hP' := hP (9/8) (by norm_num)
  obtain ⟨K, hK, hG⟩ := exists_goodParts d m N hd c C hc hC A
    (fun j => (hA j).le) (P (9/8)) hP'.le
  refine ⟨c, C, b, K, A, J, P, hc, hC, hb, hK, hA, hJ, hP, ?_⟩
  intro f hf
  obtain ⟨W⟩ := hW p N hp f hf
  obtain ⟨B, hPoly⟩ := hB W
  have hPoly' k Q := hPoly k Q (9/8) (by norm_num)
  obtain ⟨G, hgood⟩ := hG W B hPoly'
  have hT := bad_pieces_taylor_bound d m N hd hm hC A (fun j => (hA j).le)
    (P (9/8)) hP'.le W B hPoly'
  obtain ⟨hTail, hTop⟩ := good_parts_tendsto hd hp hf G (fun v => hT v 1 one_pos)
  exact ⟨W, B, G, hPoly, hgood, hT, hTail, bounded_parts_tendsto_zero G.good K hgood, hTop⟩

end FourierAN06.Hardy.HardyLevelDecomposition
