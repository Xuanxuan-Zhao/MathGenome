import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightedIncidence

noncomputable section
open JointExpansions.AN19
open scoped ContDiff RealInnerProductSpace Topology
namespace JointExpansions.AN16.WeightedIncidence

attribute [local fun_prop] ContDiff.inner
variable {n : ℕ}

private theorem unitNorm (v : Direction n) : ‖v.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using v.property

theorem compact : Expected.compact := by
  intro n w
  obtain ⟨K,hK,h⟩ := w.property.2.2
  have hc := (isCompact_univ (X := Direction n)).prod hK
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro z hz
  exact ⟨Set.mem_univ _, by_contra fun hn => hz (h z.1 z.2.1 z.2.2 hn)⟩

private theorem phaseDerivative (z : E n × ℝ × E n) (a : E n) (b : ℝ) (h : E n) :
    fderiv ℝ phase z (a,b,h) = b - (⟪z.2.2,a⟫ + ⟪h,z.1⟫) := by
  have H := hasFDerivAt_id (𝕜 := ℝ) z
  have D := H.snd.fst.sub (H.snd.snd.inner ℝ H.fst)
  unfold phase
  exact (DFunLike.congr_fun D.fderiv (a,b,h)).trans (by simp)

theorem differentials : Expected.differentials := by
  intro n
  refine ⟨?_, ?_⟩
  · unfold phase
    fun_prop
  intro v p x
  have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unitNorm]; norm_num)
  dsimp only
  refine ⟨by simp [phaseDerivative], by simp [phaseDerivative], ?_⟩
  intro t ht _
  dsimp only [project]
  refine ⟨?_, smul_ne_zero ht hn, ?_, ?_⟩
  · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    simp [real_inner_smul_left, inner_sub_left]
  · intro a b
    have ha : ⟪v.val,a.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.property
    simp [phaseDerivative, real_inner_smul_left, inner_sub_left, ha]
    ring
  · intro h
    simp [phaseDerivative, real_inner_smul_left, real_inner_comm h v.val]

private theorem leftInverse (z : E n × E n × ℝ) (hz : z.2.2 ≠ 0) :
    recover (project z) = z := by
  simp [recover, project, neg_smul, inv_smul_smul₀ hz]

theorem projection : Expected.projection := by
  intro n
  have hp : ContDiff ℝ ∞ (@project n) := by
    unfold project
    fun_prop
  have hr : ContDiffOn ℝ ∞ (@recover n) {d | d.2.2.2 ≠ 0} := by
    unfold recover
    fun_prop (disch := intro d hd; exact hd)
  refine ⟨hp, hr, ?_, ?_⟩
  · intro z hz y hy h
    exact (leftInverse z hz).symm.trans ((congrArg recover h).trans (leftInverse y hy))
  intro z hz
  refine ⟨leftInverse z hz, ?_⟩
  have ho : IsOpen {d : E n × ℝ × E n × ℝ | d.2.2.2 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hd := (hr.contDiffAt (ho.mem_nhds (show project z ∈ _ from hz))).differentiableAt
    (by simp)
  have he : recover ∘ project =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_ne_fun (show Continuous (fun y : E n × E n × ℝ => y.2.2) by
      fun_prop) (continuous_const (y := (0 : ℝ)))).mem_nhds hz] with y hy
    exact leftInverse y hy
  have H := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hd (hp.differentiable (by simp) z), fderiv_id] at H
  intro a b hab
  have ha := DFunLike.congr_fun H a
  have hb := DFunLike.congr_fun H b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hab] at ha hb
  exact ha.symm.trans hb

theorem branches : Expected.branches := by
  intro n x ξ hξ
  have hn := norm_ne_zero_iff.mpr hξ
  let u : Direction n := ⟨‖ξ‖⁻¹ • ξ, by
    simp [norm_smul, hn]⟩
  let v : Direction n := ⟨-u.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg, unitNorm]⟩
  have hu : ‖ξ‖ • u.val = ξ := smul_inv_smul₀ hn ξ
  have hv : (-‖ξ‖) • v.val = ξ := by
    change (-‖ξ‖) • (-u.val) = ξ
    rw [neg_smul, smul_neg, neg_neg, hu]
  refine ⟨u,v,rfl,rfl,?_,?_⟩
  · intro he
    have h : u.val = -u.val := congrArg Subtype.val he
    have hi := congrArg (fun y => ⟪u.val, y⟫) h
    norm_num [inner_neg_right] at hi
  intro θ p t
  simp only [phase, sub_eq_zero]
  constructor
  · rintro ⟨rfl,ht,he⟩
    have ht' : |t| = ‖ξ‖ := by
      rw [← he, norm_smul, unitNorm, mul_one, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne ht with h | h
    · rw [abs_of_neg h] at ht'
      have e := neg_eq_iff_eq_neg.mp ht'
      subst t
      have eq : θ = v := Subtype.ext (smul_right_injective (E n) ht (he.trans hv.symm))
      exact Or.inr ⟨eq, by rw [eq], rfl⟩
    · rw [abs_of_pos h] at ht'
      subst t
      have eq : θ = u := Subtype.ext (smul_right_injective (E n) ht (he.trans hu.symm))
      exact Or.inl ⟨eq, by rw [eq], rfl⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact ⟨rfl, hn, hu⟩
    · exact ⟨rfl, neg_ne_zero.mpr hn, hv⟩

end JointExpansions.AN16.WeightedIncidence
