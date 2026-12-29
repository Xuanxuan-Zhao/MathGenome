import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ChordMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.KleinChords
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01
noncomputable section
open JointExpansions.AN19 MeasureTheory Real Filter Topology
open scoped ContDiff Classical
namespace JointExpansions.AN16.ChordMeasure


private lemma pos {x : E 2} (hx : x ∈ kleinDisk) : 0 < 1 - ‖x‖^2 := by
  change ‖x‖ < 1 at hx
  nlinarith [norm_nonneg x]

private lemma diff (x v : E 2) (hx : x ∈ kleinDisk) :
    fderiv ℝ kappaAmbient x v =
      (√(1-‖x‖^2))⁻¹ • ((0 : ℝ), v) +
      (dot x v / (√(1-‖x‖^2))^3) • ((1 : ℝ), x) := by
  have hs := sqrt_pos.mpr (pos hx)
  have h := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt (pos hx).ne'
  have hi := (hasDerivAt_inv hs.ne').comp_hasFDerivAt x h
  have hd := hi.smul ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).prodMk (hasFDerivAt_id x))
  refine (congrArg (fun L : E 2 →L[ℝ] Minkowski => L v) hd.fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
    id_eq, Pi.sub_apply, ContinuousLinearMap.sub_apply, innerSL_apply_apply, smul_eq_mul, dot]
  congr 2
  all_goals try field_simp
  all_goals try ring

theorem metric : Expected.metric := by
  intro x hx v
  unfold kleinSquare
  rw [diff x v hx]
  have hs := sqrt_pos.mpr (pos hx)
  have he := sq_sqrt (pos hx).le
  generalize √(1 - ‖x‖^2) = s at hs he ⊢
  simp only [lorentz, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    dot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm x v]
  rw [← he]
  field_simp
  linear_combination (inner ℝ x v)^2 * he

private lemma lineNorm (w v : Direction 2) (hv : v.val ∈ perp w) (p t : ℝ) :
    ‖p • w.val + t • v.val‖^2 = p^2 + t^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm w.val v.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere]
  ring

theorem speed : Expected.speed := by
  intro w v hv p t h
  have hn := lineNorm w v hv p t
  have hx : p • w.val + t • v.val ∈ kleinDisk := by
    change ‖_‖ < 1
    nlinarith
  have hd : dot (p • w.val + t • v.val) v.val = t := by
    rw [dot, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    ring
  have hp : 0 < 1-p^2 := by nlinarith [sq_nonneg t]
  have ha : 0 < 1-p^2-t^2 := by linarith
  rw [metric _ hx, hn, hd, norm_eq_of_mem_sphere, ← sub_sub]
  have eq : 1^2 / (1-p^2-t^2) + t^2 / (1-p^2-t^2)^2 =
      (1-p^2) / (1-p^2-t^2)^2 := by field_simp; ring
  rw [eq, sqrt_div hp.le, sqrt_sq ha.le]

private lemma graph (X : Hyperboloid) : upperGraph X.val.2 = X := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change √(1 + ‖X.val.2‖^2) = X.val.1
  rw [show 1 + ‖X.val.2‖^2 = X.val.1^2 by linarith [X.property.1], sqrt_sq X.property.2.le]

theorem extension : Expected.extension := by
  intro f hf
  let K := kleinProjection '' tsupport f
  have hc : IsCompact K := by
    apply hf.2.isCompact.image
    exact ((continuous_fst.comp continuous_subtype_val).inv₀
      (fun X : Hyperboloid => X.property.2.ne')).smul
      (continuous_snd.comp continuous_subtype_val)
  have hz : ∀ x ∉ K, kleinObject f x = 0 := by
    intro x hx
    unfold kleinObject
    split
    next h =>
      have hn : kappa ⟨x,h⟩ ∉ tsupport f :=
        fun hm => hx ⟨_, hm, KleinChords.disk.2.1 ⟨x,h⟩⟩
      rw [image_eq_zero_of_notMem_tsupport hn, smul_zero]
    next => rfl
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, HasCompactSupport.intro hc hz⟩
  intro x
  by_cases hx : x ∈ kleinDisk
  · have ho : IsOpen kleinDisk := isOpen_lt continuous_norm continuous_const
    have hk := KleinChords.disk.2.2.2.contDiffAt (ho.mem_nhds hx)
    have hw : ContDiffAt ℝ ∞ (fun y : E 2 => (1 - ‖y‖^2)⁻¹) x :=
      (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).inv (pos hx).ne'
    apply (hw.smul (hf.1.contDiffAt.comp x hk.snd)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [kleinObject, dite_eq_left hy]
    rw [← graph (kappa ⟨y,hy⟩)]
    rfl
  · have hn : x ∉ K := by
      rintro ⟨X, _, rfl⟩
      exact hx (KleinChords.disk.1 X).1
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy
    exact hz y hy

private lemma lineIntegral_eq (u : E 2 → ℂ) (w v : Direction 2)
    (hv : v.val ∈ perp w) (p : ℝ) :
    R u w p = ∫ t : ℝ, u (p • w.val + t • v.val) := by
  have hw : w.val ∈ perp v := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
  have he := ((C05_01.planar 0 v).2 w hw).1
  unfold R
  rw [← he]
  exact ((FiberVolume.unitLine v).integral_comp
    (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) v.val
      (norm_eq_of_mem_sphere v)).toHomeomorph.measurableEmbedding
      (fun z => u (p • w.val + z.val))).symm

private lemma weighted (f : Hyperboloid → ℂ) (w v : Direction 2)
    (hv : v.val ∈ perp w) (p t : ℝ) :
    chordIntegrand f v.val (p • w.val + t • v.val) =
    √(1-p^2) • kleinObject f (p • w.val + t • v.val) := by
  unfold chordIntegrand kleinObject
  by_cases hx : p • w.val + t • v.val ∈ kleinDisk
  · have h := pos hx
    rw [lineNorm w v hv] at h
    rw [dite_eq_left hx, dite_eq_left hx, speed w v hv p t (by linarith), lineNorm w v hv,
      ← sub_sub, smul_smul, div_eq_mul_inv]
  · rw [dite_eq_right hx, dite_eq_right hx, smul_zero]

theorem reduction : Expected.reduction := by
  intro f _
  funext w p
  have h := (C05_01.planar 0 w).1
  rw [lineIntegral_eq _ w h.choose h.choose_spec p]
  unfold kleinData IH
  rw [dite_eq_left h]
  split
  next hp =>
    have hs : 0 < 1-p^2 := by nlinarith [abs_nonneg p, sq_abs p]
    simp_rw [weighted f w h.choose h.choose_spec p]
    rw [integral_smul, inv_smul_smul₀ (sqrt_pos.mpr hs).ne']
  next hp =>
    have hz : ∀ t : ℝ, kleinObject f (p • w.val + t • h.choose.val) = 0 := by
      intro t
      apply dite_eq_right
      intro hx
      have ha := pos hx
      rw [lineNorm w h.choose h.choose_spec] at ha
      nlinarith [sq_abs p, sq_nonneg t]
    simp_rw [hz, integral_zero]

abbrev kleinSquare : Expected.squareType := AN16.kleinSquare
abbrev kleinObject : Expected.objectType := AN16.kleinObject
abbrev chordIntegrand : Expected.integrandType := AN16.chordIntegrand
abbrev IH : Expected.dataType := AN16.IH
abbrev kleinData : Expected.dataType := AN16.kleinData
end JointExpansions.AN16.ChordMeasure
