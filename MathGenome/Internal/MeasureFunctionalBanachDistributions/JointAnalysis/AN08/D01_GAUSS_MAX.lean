import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GaussianInterpolation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SmoothMaximum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_GAUSS_MAX
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Finset
noncomputable section
namespace JointAnalysis.AN08
open SmoothMaximum
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {m : ℕ} [NeZero m] {β : ℝ} {μ ν : Measure (E m)}
open private expand_vec from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GaussianInterpolation
private abbrev e (i : Fin m) : E m := EuclideanSpace.single i 1

omit [NeZero m] in
private lemma op_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E m →L[ℝ] G) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖L (e i)‖ ≤ B) :
    ‖L‖ ≤ m * B := by
  refine L.opNorm_le_bound (by positivity) fun x => ?_
  conv => lhs; rw [← expand_vec x, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin m, ‖x‖ * B := by
      apply sum_le_sum
      intro i _
      rw [map_smul, norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private def smooth (β : ℝ) (x : E m) := phi β (fun i => x i)

private lemma regular (_hb : 0 < β) : ContDiff ℝ 2 (smooth (m := m) β) := by
  unfold smooth phi
  apply ContDiff.div_const
  apply ContDiff.log
  · unfold partition
    fun_prop
  · exact fun x => (partition_pos β _).ne'

omit [NeZero m] in
private lemma transfer {f : (Fin m → ℝ) → ℝ} {a : Fin m → ℝ} {x : E m}
    (h : HasFDerivAt f (row a) x.ofLp) (i : Fin m) :
    coordD i (fun y : E m => f y.ofLp) x = a i := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap
  change fderiv ℝ (f ∘ WithLp.ofLp) x (e i) = _
  rw [(h.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  change row a (e i).ofLp = _
  simp [row, e, Pi.single_apply]

private lemma firstD (hb : 0 < β) (i : Fin m) :
    coordD i (smooth β) = fun x => weight β x.ofLp i :=
  funext fun x => transfer (x := x) (derivatives hb x.ofLp).1 i

private lemma secondD (hb : 0 < β) (i j : Fin m) (x : E m) :
    coordD j (coordD i (smooth β)) x = entry β x.ofLp i j := by
  rw [firstD hb]
  exact transfer (x := x) ((derivatives hb x.ofLp).2.2 i).2.1 j

private lemma bounds (hb : 0 < β) (x : E m) :
    ‖fderiv ℝ (smooth β) x‖ ≤ m * (1 : ℝ) ∧
    ‖fderiv ℝ (fderiv ℝ (smooth β)) x‖ ≤ m * (m * β) := by
  constructor
  · apply op_bound _ zero_le_one
    intro i
    change ‖coordD i (smooth β) x‖ ≤ _
    have hi := ((derivatives hb x.ofLp).2.2 i).1
    rw [firstD hb, Real.norm_eq_abs, abs_of_pos hi.1]
    exact hi.2
  · apply op_bound _ (by positivity)
    intro j
    apply op_bound _ hb.le
    intro i
    have hd : ContDiff ℝ 1 (fderiv ℝ (smooth β : E m → ℝ)) :=
      (regular hb).fderiv_right (by norm_num)
    have he := ((hd.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (e i) x)).fderiv
    have hh := secondD hb i j x
    unfold coordD at hh
    rw [he] at hh
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at hh
    rw [show fderiv ℝ (fderiv ℝ (smooth β)) x (e j) (e i) = _ from hh, Real.norm_eq_abs]
    exact ((derivatives hb x.ofLp).2.2 i).2.2 j

omit [NeZero m] in
private lemma increment (hμ : IsCenteredGaussianLaw μ) (i j : Fin m) :
    (∫ x, (x i - x j)^2 ∂μ) =
    centeredCov μ i i + centeredCov μ j j - 2 * centeredCov μ i j := by
  have hi (a b : Fin m) : Integrable (fun x => x a * x b) μ := by
    refine (centeredGaussian_moments hμ).2.2.1.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le x a) (PiLp.norm_apply_le x b)
      (norm_nonneg _) (norm_nonneg _)
  have ha : Integrable (fun x => x i * x i + x j * x j) μ := (hi i i).add (hi j j)
  unfold centeredCov
  rw [← integral_add (hi i i) (hi j j), ← integral_const_mul,
    ← integral_sub ha ((hi i j).const_mul 2)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

private lemma positive_sum (hb : 0 < β) (D : Fin m → Fin m → ℝ)
    (hd : ∀ i j, 2 * D i j ≤ D i i + D j j) (x : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, D i j * entry β x i j := by
  let p := weight β x
  have hp : ∑ i, p i = 1 := (derivatives hb x).2.1
  let T := fun i j => β * p i * p j * (D i i - D i j)
  have rowEq (i) : ∑ j, D i j * entry β x i j = ∑ j, T i j := by
    calc
      _ = ∑ j, ((if i = j then β * p i * D i i else 0) - β * p i * p j * D i j) := by
        apply sum_congr rfl
        intro j _
        unfold entry
        by_cases hij : i = j
        · subst j; simp [p]; ring
        · simp [hij, p]; ring
      _ = _ := by
        unfold T
        simp only [mul_sub, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
        congr 1
        rw [← sum_mul, ← mul_sum, hp, mul_one]
  simp_rw [rowEq]
  have h : 0 ≤ ∑ i, ∑ j, (T i j + T j i) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    have pos (k) : 0 < p k := ((derivatives hb x).2.2 k).1.1
    unfold T
    linarith only [mul_le_mul_of_nonneg_left (hd i j)
      (mul_nonneg (mul_nonneg hb.le (pos i).le) (pos j).le),
      mul_le_mul_of_nonneg_left (hd j i)
      (mul_nonneg (mul_nonneg hb.le (pos i).le) (pos j).le)]
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => T j i)] at h
  linarith

private lemma compareSmooth (hμ : IsCenteredGaussianLaw μ) (hν : IsCenteredGaussianLaw ν)
    (hd : ∀ i j : Fin m, (∫ x, (x i - x j)^2 ∂ν) ≤ ∫ x, (x i - x j)^2 ∂μ)
    (hb : 0 < β) : (∫ x, smooth β x ∂ν) ≤ ∫ x, smooth β x ∂μ := by
  have := (centeredGaussian_moments hμ).1
  have := (centeredGaussian_moments hν).1
  let D := fun i j => centeredCov μ i j - centeredCov ν i j
  have hd' (i j) : 2 * D i j ≤ D i i + D j j := by
    specialize hd i j
    rw [increment hμ, increment hν] at hd
    unfold D
    linarith
  obtain ⟨hc, hf⟩ := gaussianInterpolation hμ hν (smooth β) (regular hb)
    (m * (1 : ℝ) + m * (m * β)) (by positivity)
    (fun x => (bounds hb x).1.trans (le_add_of_nonneg_right (by positivity)))
    (fun x => (bounds hb x).2.trans (le_add_of_nonneg_left (by positivity)))
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hc
    (fun t ht => (hf t (by simpa using ht)).hasDerivWithinAt) (by
      intro t _
      apply mul_nonneg (by norm_num)
      let H := fun (i j : Fin m) (z : E m × E m) =>
        coordD j (coordD i (smooth β)) (gaussianMix t z)
      have ih (i j) : Integrable (H i j) (μ.prod ν) := by
        have ci : ContDiff ℝ 1 (coordD i (smooth β)) :=
          ((regular hb).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
        have cj : Continuous (coordD j (coordD i (smooth β))) :=
          ((ci.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
        refine (integrable_const β).mono' (cj.comp (show Continuous
          (gaussianMix (m := m) t) by unfold gaussianMix; fun_prop)).aestronglyMeasurable ?_
        refine ae_of_all _ fun z => ?_
        change ‖H i j z‖ ≤ β
        unfold H
        rw [secondD hb, Real.norm_eq_abs]
        exact ((derivatives hb _).2.2 i).2.2 j
      have ip : 0 ≤ ∫ z, ∑ i, ∑ j, D i j * H i j z ∂μ.prod ν := by
        apply integral_nonneg
        intro z
        unfold H
        simp_rw [secondD hb]
        exact positive_sum hb D hd' _
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        (ih i j).const_mul (D i j))] at ip
      simp_rw [integral_finsetSum _ (fun j _ => (ih _ j).const_mul (D _ j)),
        integral_const_mul] at ip
      exact ip)
  have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [gaussianMix, Real.sqrt_zero, zero_smul, sub_zero, Real.sqrt_one, one_smul,
    zero_add, sub_self, add_zero, integral_fun_snd, integral_fun_fst, probReal_univ] at h
  exact h

private def maximumCoord (x : E m) := univ.sup' univ_nonempty x.ofLp

private lemma max_integral (hμ : IsCenteredGaussianLaw μ) (hb : 0 < β) :
    (∫ x, maximumCoord x ∂μ) ≤ (∫ x, smooth β x ∂μ) ∧
    (∫ x, smooth β x ∂μ) ≤ (∫ x, maximumCoord x ∂μ) + Real.log m / β := by
  obtain ⟨pm, im, -⟩ := centeredGaussian_moments hμ
  have cm : Continuous (maximumCoord (m := m)) := by
    have c := Continuous.finset_sup' (f := fun i : Fin m => fun x : E m => x i)
      univ_nonempty (by intros; fun_prop)
    convert c using 1
    ext x
    simp [maximumCoord, Finset.sup'_apply]
  have ix : Integrable maximumCoord μ := by
    refine im.norm.mono' cm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty x.ofLp
    unfold maximumCoord
    rw [hi]
    exact PiLp.norm_apply_le x i
  have iy : Integrable (smooth β) μ := by
    have hg := boundedDeriv_growth (smooth β : E m → ℝ) (m * (1 : ℝ))
      ((regular hb).of_le (by norm_num)) (by positivity) (fun x => (bounds hb x).1)
    refine ((integrable_const (μ := μ) |smooth β (0 : E m)|).add
      (im.norm.const_mul (m * (1 : ℝ)))).mono' (regular hb).continuous.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hg.1 x
  refine ⟨integral_mono ix iy (fun x => (approximation hb x.ofLp).1), ?_⟩
  have h := integral_mono iy (ix.add (integrable_const (Real.log m / β)))
    (fun x => (approximation hb x.ofLp).2)
  simpa [integral_add ix (integrable_const (Real.log m / β)), Pi.add_def] using h

theorem gaussianMaxComparison : Specs.gaussianMaxComparison := by
  intro m hm μ ν hμ hν hd
  have ht := (tendsto_const_nhds (x := (∫ x, maximumCoord x ∂μ))).add
    ((tendsto_const_nhds (x := Real.log m)).div_atTop (tendsto_id : Tendsto (fun b : ℝ => b) atTop atTop))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  exact (max_integral hν hb).1.trans ((compareSmooth hμ hν hd hb).trans (max_integral hμ hb).2)

end JointAnalysis.AN08
