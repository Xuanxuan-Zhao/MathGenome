import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Cone
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C06_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector

open Set MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ02

variable {ι : Type*} [Fintype ι]

private theorem rowBound {A : Matrix ι ι ℝ} {x : ι → ℝ} {i : ι}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hi : x i < 0)
    {u : ℝ} (hb : ∀ j, -x j ≤ u) :
    -(A.mulVec x i) ≤ (∑ j, |A i j|) * u := by
  change -(∑ j, A i j * x j) ≤ _
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_neg]
  by_cases h : i = j
  · subst j
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (neg_nonneg.mpr hi.le)).trans
      (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))
  · rw [abs_of_nonneg (hoff i j h)]
    exact mul_le_mul_of_nonneg_left (hb j) (hoff i j h)

private theorem sumAC {s t : ℝ} {x : ℝ → ι → ℝ}
    (hx : AbsolutelyContinuousOnInterval x s t)
    {y : ι → ℝ → ℝ} (hy : ∀ i, AbsolutelyContinuousOnInterval (y i) s t)
    (S : Finset ι) : AbsolutelyContinuousOnInterval (fun r => ∑ i ∈ S, y i r) s t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LipschitzWith.const (0 : ℝ)).comp_absolutelyContinuousOnInterval hx
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hy a).add ih

theorem cone : Specs.FourVolumes.EQ02.coneType := by
  intro ι _ I A x s hI hs hA hoff hx h0 hres t ht hst
  have sub : Icc s t ⊆ I := hI.out hs ht
  have ac := hx s t (by rwa [uIcc_of_le hst])
  have ai (i j : ι) : IntegrableOn (fun r => A r i j) (Icc s t) :=
    (hA i j).integrableOn_compact_subset sub isCompact_Icc
  have ax (i : ι) : AbsolutelyContinuousOnInterval (fun r => x r i) s t :=
    (ACVector.ac_coordinates (LinearEquiv.refl ℝ (ι → ℝ))).mp ac i
  have dx : ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt x (deriv x r) r := by
    obtain ⟨v, hv, _⟩ := ACVector.ac_recovery ac
    rw [uIcc_of_le hst] at hv
    filter_upwards [hv] with r hr
    rwa [hr.deriv]
  have ho := ae_restrict_of_ae_restrict_of_subset sub hoff
  have hr := ae_restrict_of_ae_restrict_of_subset sub hres
  -- Sum the negative parts so each derivative can be estimated separately.
  let y := fun (i : ι) (r : ℝ) => max (-x r i) 0
  let u := fun r => ∑ i, y i r
  let b := fun r => ∑ i, ∑ j, |A r i j|
  have bi : IntegrableOn b (Icc s t) := by
    apply integrable_finsetSum
    intro i _
    exact integrable_finsetSum _ fun j _ => (ai i j).abs
  have ay (i : ι) : AbsolutelyContinuousOnInterval (y i) s t :=
    (LipschitzWith.id.max_const (0 : ℝ)).comp_absolutelyContinuousOnInterval (ax i).neg
  have dy : ∀ᵐ r ∂volume.restrict (Icc s t), ∀ i, HasDerivAt (y i) (deriv (y i) r) r := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨v, hv, _⟩ := ACVector.ac_recovery (ay i)
    rw [uIcc_of_le hst] at hv
    filter_upwards [hv] with r hd
    rwa [hd.deriv]
  have yu (r : ℝ) (i : ι) : y i r ≤ u r :=
    Finset.single_le_sum (f := fun j => y j r) (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have un (r : ℝ) : 0 ≤ u r := Finset.sum_nonneg fun i _ => le_max_right _ _
  have us : u s = 0 := Finset.sum_eq_zero fun i _ => max_eq_right (neg_nonpos.mpr (h0 i))
  have du : ∀ᵐ r ∂volume.restrict (Icc s t), deriv u r ≤ b r * u r + 0 := by
    filter_upwards [dx, dy, ho, hr] with r dr dyr hor hrr
    have D : HasDerivAt u (∑ i, deriv (y i) r) r :=
      HasDerivAt.fun_sum (A := y) (fun i _ => dyr i)
    rw [D.deriv, add_zero]
    unfold b
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : x r i < 0
    · have di := hasDerivAt_pi.mp dr i
      have dyi : HasDerivAt (y i) (-(deriv x r i)) r := by
        apply di.neg.congr_of_eventuallyEq
        filter_upwards [di.continuousAt.eventually (gt_mem_nhds hi)] with q hq
        exact max_eq_left (neg_nonneg.mpr (le_of_lt hq))
      rw [dyi.deriv]
      exact (neg_le_neg (hrr i)).trans (rowBound hor hi
        (fun j => (le_max_left _ _).trans (yu r j)))
    · have hz : y i r = 0 := max_eq_right (neg_nonpos.mpr (le_of_not_gt hi))
      rw [ACRules.zeroAtMin (x := y i) (t := r) (Eventually.of_forall fun q => le_max_right _ _) hz (dyr i)]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (un r)
  have bound := Factor.forward (v := u) (sumAC ac ay Finset.univ) bi
    (c := fun _ => 0) (by simp) du
  have nonneg (r : ℝ) (h : r ∈ Icc s t) : 0 ≤ x r := by
    have uz : u r ≤ 0 := by simpa [us] using bound r h
    intro i
    exact neg_nonpos.mp ((le_max_left _ _).trans ((yu r i).trans uz))
  have ht' : t ∈ Icc s t := ⟨hst, le_rfl⟩
  refine ⟨nonneg t ht', ?_⟩
  intro i hi
  -- With all coordinates nonnegative, only the diagonal can decrease xᵢ.
  have ineq : ∀ᵐ r ∂volume.restrict (Icc s t),
      deriv (-(fun q => x q i)) r ≤ A r i i * (-x r i) + 0 := by
    filter_upwards [dx, ho, hr, ae_restrict_mem measurableSet_Icc] with r dr hor hrr mem
    rw [deriv.neg, (hasDerivAt_pi.mp dr i).deriv, add_zero, mul_neg, neg_le_neg_iff]
    apply le_trans _ (hrr i)
    change A r i i * x r i ≤ ∑ j, A r i j * x r j
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
      mul_nonneg (hor i j (Finset.mem_erase.mp hj).1.symm) (nonneg r mem j))
  have last := Factor.forward (ax i).neg (ai i i) (c := fun _ => 0) (by simp) ineq t ht'
  simp only [Pi.neg_apply, mul_zero, intervalIntegral.integral_zero, add_zero, mul_neg,
    neg_le_neg_iff] at last
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hi) last

end FourVolumes.EQ02
