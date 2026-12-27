import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GaussianInterpolation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GaussianByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {m n : ℕ} {μ ν : Measure (E m)}
private abbrev unitVec (i : Fin m) : E m := EuclideanSpace.single i 1

private lemma expand_vec (x : E m) : (∑ i, x i • unitVec i) = x := by
  ext j
  simp [unitVec, Pi.single_apply]

private lemma expand_map (L : E m →L[ℝ] ℝ) (x : E m) :
    L x = ∑ i, x i * L (unitVec i) := by
  conv => lhs; rw [← expand_vec x]
  simp

private lemma image_parts (A : E n →L[ℝ] E m) (i : Fin m)
    (h : E m → ℝ) (hh : ContDiff ℝ 1 h) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, ‖fderiv ℝ h x‖ ≤ C) :
    (∫ x, x i * h x ∂(stdGaussian (E n)).map A) =
    ∫ x, fderiv ℝ h x (∑ k, (A (unitVec k)) i • A (unitVec k)) ∂(stdGaussian (E n)).map A := by
  let g := h ∘ A
  let a := fun k => (A (unitVec k)) i
  have hg : ContDiff ℝ 1 g := hh.comp A.contDiff
  have hd (x : E n) : fderiv ℝ g x = (fderiv ℝ h (A x)).comp A :=
    (((hh.differentiable one_ne_zero _).hasFDerivAt).comp x A.hasFDerivAt).fderiv
  have hcond := expGrowth_normalConditions g hg
    (boundedDeriv_growth g (C * ‖A‖) hg (by positivity) (fun x => by
      rw [hd]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))).2
  have dc := (hh.fderiv_right (m := 0) (by simp)).continuous
  have ch := hh.continuous
  rw [integral_map A.continuous.aemeasurable (by fun_prop),
    integral_map A.continuous.aemeasurable (by fun_prop)]
  have left (x : E n) : A x i * h (A x) = ∑ k, a k * (x k * g x) := by
    have hx : A x i = ∑ k, x k * a k :=
      expand_map ((EuclideanSpace.proj i).comp A) x
    rw [hx, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [g]
    ring
  have right (x : E n) : fderiv ℝ h (A x) (∑ k, (A (unitVec k)) i • A (unitVec k)) =
      ∑ k, a k * coordD k g x := by
    simp [coordD, a, hd, unitVec]
  simp_rw [left, right]
  rw [integral_finsetSum _ (fun k _ => (hcond k).1.const_mul (a k)),
      integral_finsetSum _ (fun k _ => (hcond k).2.1.const_mul (a k))]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_const_mul, integral_const_mul, gaussianByParts k g hg (hcond k)]

private lemma stein (hμ : IsCenteredGaussianLaw μ) (i : Fin m)
    (h : E m → ℝ) (hh : ContDiff ℝ 1 h) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, ‖fderiv ℝ h x‖ ≤ C) :
    (∫ x, x i * h x ∂μ) = ∫ x, ∑ j, centeredCov μ i j * coordD j h x ∂μ := by
  obtain ⟨n,A,rfl⟩ := hμ
  let v := ∑ k, (A (unitVec k)) i • A (unitVec k)
  have cv (j : Fin m) : centeredCov ((stdGaussian (E n)).map A) i j = v j := by
    let L : E m →L[ℝ] ℝ := EuclideanSpace.proj j
    change (∫ x, x i * L x ∂(stdGaussian (E n)).map A) = L v
    rw [image_parts A i L L.contDiff (norm_nonneg L) (by simp)]
    simp [v]
  rw [image_parts A i h hh hc hb]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp_rw [cv]; exact expand_map _ v

private lemma partial_bound {h : E m → ℝ} {C : ℝ}
    (hb : ∀ x, ‖fderiv ℝ h x‖ ≤ C) (i : Fin m) (x : E m) :
    ‖coordD i h x‖ ≤ C :=
  ((fderiv ℝ h x).le_opNorm (unitVec i)).trans (by simpa [unitVec] using hb x)

private lemma partial_cont {h : E m → ℝ} (hh : ContDiff ℝ 1 h) (i : Fin m) :
    Continuous (coordD i h) :=
  ((hh.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

private lemma affine_parts (hμ : IsCenteredGaussianLaw μ) (i : Fin m)
    (h : E m → ℝ) (hh : ContDiff ℝ 1 h) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, ‖fderiv ℝ h x‖ ≤ C) (a : ℝ) (y : E m) :
    (∫ x, x i * h (a • x + y) ∂μ) =
    ∫ x, ∑ j, centeredCov μ i j * (a * coordD j h (a • x + y)) ∂μ := by
  let g := fun x : E m => a • x + y
  let L := a • ContinuousLinearMap.id ℝ (E m)
  have hd (x : E m) : HasFDerivAt g L x :=
    ((hasFDerivAt_id x).const_smul a).add_const y
  have hd' (x : E m) : fderiv ℝ (h ∘ g) x = (fderiv ℝ h (g x)).comp L :=
    (((hh.differentiable one_ne_zero _).hasFDerivAt).comp x (hd x)).fderiv
  refine (stein hμ i (h ∘ g) (hh.comp (by unfold g; fun_prop))
    (show 0 ≤ C * ‖L‖ by positivity) (fun x => by
      rw [hd']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [coordD, hd', L, g]


private def rate (t : ℝ) := 1 / (2 * √t)
private def velocity (t : ℝ) (z : E m × E m) :=
  rate t • z.1 - rate (1-t) • z.2

set_option maxHeartbeats 600000 in
private lemma component (hμ : IsCenteredGaussianLaw μ) (hν : IsCenteredGaussianLaw ν)
    (i : Fin m) (h : E m → ℝ) (hh : ContDiff ℝ 1 h) {C : ℝ} (hc : 0 ≤ C)
    (hv : ∀ x, ‖h x‖ ≤ C) (hb : ∀ x, ‖fderiv ℝ h x‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun z => velocity t z i * h (gaussianMix t z)) (μ.prod ν) ∧
    (∫ z, velocity t z i * h (gaussianMix t z) ∂μ.prod ν) =
    (1/2) * ∑ j, (centeredCov μ i j - centeredCov ν i j) *
      ∫ z, coordD j h (gaussianMix t z) ∂μ.prod ν := by
  obtain ⟨pm,im,-⟩ := centeredGaussian_moments hμ
  obtain ⟨pn,jn,-⟩ := centeredGaussian_moments hν
  let W : E m × E m → E m := gaussianMix t
  have cw : Continuous W := by unfold W gaussianMix; fun_prop
  have mh := (hh.continuous.comp cw).aestronglyMeasurable (μ := μ.prod ν)
  have bh : ∀ᵐ z ∂μ.prod ν, ‖(h ∘ W) z‖ ≤ C := ae_of_all _ fun z => hv _
  have ix : Integrable (fun z : E m × E m => z.1 i * h (W z)) (μ.prod ν) :=
    (((EuclideanSpace.proj i : E m →L[ℝ] ℝ).integrable_comp im).comp_fst ν).mul_bdd mh bh
  have iy : Integrable (fun z : E m × E m => z.2 i * h (W z)) (μ.prod ν) :=
    (((EuclideanSpace.proj i : E m →L[ℝ] ℝ).integrable_comp jn).comp_snd μ).mul_bdd mh bh
  let H := fun j z => coordD j h (W z)
  have ih (j) : Integrable (H j) (μ.prod ν) :=
    Integrable.of_bound ((partial_cont hh j).comp cw).aestronglyMeasurable C
      (ae_of_all _ fun _ => partial_bound hb j _)
  let S := fun (ρ : Measure (E m)) (a : ℝ) (z : E m × E m) =>
    ∑ j, centeredCov ρ i j * (a * H j z)
  have isum (ρ a) : Integrable (S ρ a) (μ.prod ν) :=
    integrable_finsetSum _ fun j _ => ((ih j).const_mul a).const_mul _
  have esum (ρ a) : (∫ z, S ρ a z ∂μ.prod ν) =
      ∑ j, centeredCov ρ i j * (a * ∫ z, H j z ∂μ.prod ν) := by
    unfold S
    rw [integral_finsetSum _ (fun j _ => ((ih j).const_mul a).const_mul (centeredCov ρ i j))]
    simp_rw [integral_const_mul]
  have ex : (∫ z, z.1 i * h (W z) ∂μ.prod ν) = ∫ z, S μ (√t) z ∂μ.prod ν := by
    rw [integral_prod_symm _ ix, integral_prod_symm _ (isum _ _)]
    exact integral_congr_ae (ae_of_all _ fun y => affine_parts hμ i h hh hc hb (√t) (√(1-t) • y))
  have ey : (∫ z, z.2 i * h (W z) ∂μ.prod ν) = ∫ z, S ν (√(1-t)) z ∂μ.prod ν := by
    rw [integral_prod _ iy, integral_prod _ (isum _ _)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simpa only [S,H,W,gaussianMix, add_comm (√(1-t) • _ : E m) (√t • x)] using
      affine_parts hν i h hh hc hb (√(1-t)) (√t • x)
  have eq (z : E m × E m) : velocity t z i * h (gaussianMix t z) =
      rate t * (z.1 i * h (W z)) - rate (1-t) * (z.2 i * h (W z)) := by
    simp [velocity,W,sub_mul,mul_assoc]
  simp_rw [eq]
  refine ⟨(ix.const_mul _).sub (iy.const_mul _), ?_⟩
  rw [integral_sub (ix.const_mul _) (iy.const_mul _), integral_const_mul, integral_const_mul,
    ex, ey, esum, esum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ha := Real.sqrt_pos_of_pos ht.1
  have hb' := Real.sqrt_pos_of_pos (sub_pos.mpr ht.2)
  change rate t * (centeredCov μ i j * (√t * ∫ z, H j z ∂μ.prod ν)) -
    rate (1-t) * (centeredCov ν i j * (√(1-t) * ∫ z, H j z ∂μ.prod ν)) =
    1 / 2 * ((centeredCov μ i j - centeredCov ν i j) * ∫ z, H j z ∂μ.prod ν)
  unfold rate
  field_simp

private lemma contraction (hμ : IsCenteredGaussianLaw μ) (hν : IsCenteredGaussianLaw ν)
    (Φ : E m → ℝ) (hp : ContDiff ℝ 2 Φ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ x, ‖fderiv ℝ Φ x‖ ≤ C) (hh : ∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ z, fderiv ℝ Φ (gaussianMix t z) (velocity t z) ∂μ.prod ν) =
    (1/2) * ∑ i, ∑ j, (centeredCov μ i j - centeredCov ν i j) *
        ∫ z, coordD j (coordD i Φ) (gaussianMix t z) ∂μ.prod ν := by
  have hd := hp.fderiv_right (m := 1) (by norm_num)
  have hcd (i : Fin m) : ContDiff ℝ 1 (coordD i Φ) := hd.clm_apply contDiff_const
  have b (i : Fin m) (x : E m) : ‖fderiv ℝ (coordD i Φ) x‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro v
    have eq : fderiv ℝ (coordD i Φ) x v =
        fderiv ℝ (fderiv ℝ Φ) x v (unitVec i) := by
      unfold coordD
      rw [((hd.differentiable one_ne_zero x).hasFDerivAt.clm_apply
        (hasFDerivAt_const (unitVec i) x)).fderiv]
      simp
    rw [eq]
    refine ((fderiv ℝ (fderiv ℝ Φ) x v).le_opNorm _).trans ?_
    rw [show ‖unitVec i‖ = 1 by simp [unitVec], mul_one]
    exact ((fderiv ℝ (fderiv ℝ Φ) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hh x) (norm_nonneg v))
  have cp (i) := component hμ hν i _ (hcd i) hc (partial_bound hg i) (b i) ht
  simp_rw [show ∀ z : E m × E m, fderiv ℝ Φ (gaussianMix t z) (velocity t z) =
    ∑ i, velocity t z i * coordD i Φ (gaussianMix t z) from fun z => expand_map _ _]
  rw [integral_finsetSum _ (fun i _ => (cp i).1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (cp i).2

private lemma mix_deriv (z : E m × E m) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => gaussianMix s z) (velocity t z) t := by
  have d := ((Real.hasDerivAt_sqrt ht.1.ne').smul_const z.1).add
    ((((hasDerivAt_id' t).const_sub 1).sqrt (sub_pos.mpr ht.2).ne').smul_const z.2)
  simp only [neg_div, neg_smul, ← sub_eq_add_neg] at d
  exact d

private lemma mix_norm (z : E m × E m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖gaussianMix t z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  apply (norm_add_le _ _).trans
  have aux (x : E m) {a : ℝ} (ha : a ≤ 1) : ‖√a • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Real.sqrt_le_sqrt ha)
  exact add_le_add (aux _ ht.2) (aux _ (sub_le_self _ ht.1))

private lemma rate_local {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖rate s‖ ≤ ‖rate t‖ + 1 ∧
      ‖rate (1-s)‖ ≤ ‖rate (1-t)‖ + 1} ∈ 𝓝 t := by
  have cr {x : ℝ} (hx : 0 < x) : ContinuousAt rate x := by
    unfold rate
    exact continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
      (by exact mul_ne_zero two_ne_zero (Real.sqrt_pos_of_pos hx).ne')
  have cs : ContinuousAt (fun s => rate (1-s)) t :=
    (cr (sub_pos.mpr ht.2)).comp (continuousAt_const.sub continuousAt_id)
  filter_upwards [isOpen_Ioo.mem_nhds ht,
    (cr ht.1).norm.eventually (gt_mem_nhds (lt_add_one _)),
    cs.norm.eventually (gt_mem_nhds (lt_add_one _))] with s hs ha hb
  exact ⟨hs, le_of_lt ha, le_of_lt hb⟩

set_option maxHeartbeats 600000 in
theorem gaussianInterpolation : Specs.interpolation := by
  intro m μ ν hμ hν Φ hp C hc hg hh
  obtain ⟨pm,im,-⟩ := centeredGaussian_moments hμ
  obtain ⟨pn,jn,-⟩ := centeredGaussian_moments hν
  have ix : Integrable (fun z : E m × E m => ‖z.1‖) (μ.prod ν) := im.norm.comp_fst ν
  have iy : Integrable (fun z : E m × E m => ‖z.2‖) (μ.prod ν) := jn.norm.comp_snd μ
  let G := fun (s : ℝ) (z : E m × E m) => Φ (gaussianMix s z)
  have cp := hp.continuous
  have mg (s) : AEStronglyMeasurable (G s) (μ.prod ν) := by
    unfold G gaussianMix
    fun_prop
  have hp' : ContDiff ℝ 1 Φ := hp.of_le (by norm_num)
  have ig := (integrable_const (μ := μ.prod ν) |Φ 0|).add ((ix.add iy).const_mul C)
  have bg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᵐ z ∂μ.prod ν, ‖G s z‖ ≤ |Φ 0| + C * (‖z.1‖ + ‖z.2‖) := by
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    exact ((boundedDeriv_growth Φ C hp' hc hg).1 _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mix_norm z hs) hc))
  constructor
  · refine continuousOn_of_dominated (F := G) (fun s _ => mg s) bg ig ?_
    refine ae_of_all _ fun z => Continuous.continuousOn ?_
    unfold G gaussianMix
    fun_prop
  intro t ht
  let D := fun (s : ℝ) (z : E m × E m) =>
    fderiv ℝ Φ (gaussianMix s z) (velocity s z)
  have md : AEStronglyMeasurable (D t) (μ.prod ν) := by
    have cd := (hp.fderiv_right (m := 1) (by norm_num)).continuous
    unfold D velocity gaussianMix
    fun_prop
  have it := ((ix.const_mul (‖rate t‖ + 1)).add
    (iy.const_mul (‖rate (1-t)‖ + 1))).const_mul C
  rw [← contraction hμ hν Φ hp hc hg hh ht]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := D) (rate_local ht) (Eventually.of_forall mg)
    (ig.mono' (mg t) (bg t (Set.Ioo_subset_Icc_self ht))) md ?_ it ?_).2
  · refine ae_of_all _ fun z s hs => ?_
    refine ((fderiv ℝ Φ (gaussianMix s z)).le_opNorm (velocity s z)).trans
      (mul_le_mul (hg _) ?_ (norm_nonneg _) hc)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right hs.2.1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hs.2.2 (norm_nonneg _))
  · refine ae_of_all _ fun z s hs => ?_
    exact (hp'.differentiable one_ne_zero (gaussianMix s z)).hasFDerivAt.comp_hasDerivAt s
      (mix_deriv z hs.1)

end JointAnalysis.AN08
