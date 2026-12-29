import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SphereCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PolarVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open MeasureTheory Set JointExpansions.AN19 Module
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN16.SphereCalculus

theorem area : Expected.SphereCalculus.area := by
  have h : surfaceMeasure 3 univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [surfaceMeasure, euclideanVolume, Measure.toSphere_apply_univ,
      EuclideanSpace.volume_ball_fin_three]
    simp only [E, finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one,
      one_pow, one_mul]
    norm_num
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
    ring_nf
    simp [ENNReal.ofReal_mul Real.pi_pos.le]
  refine ⟨h, ⟨?_⟩⟩
  rw [sphereAreaProb, Measure.smul_apply, smul_eq_mul, h,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma dimPerp (x : Direction 3) : finrank ℝ (perp x) = 2 := by
  have : Fact (finrank ℝ (E 3) = 2 + 1) := ⟨by simp [E]⟩
  exact Submodule.finrank_orthogonal_span_singleton (n := 2) (ne_zero_of_mem_unit_sphere x)

theorem circleLength : Expected.SphereCalculus.circleLength := by
  intro x
  have : Nontrivial (perp x) := finrank_pos_iff.mp (by rw [dimPerp]; decide : 0 < finrank ℝ (perp x))
  rw [subspaceVolume, Measure.toSphere_apply_univ,
    InnerProductSpace.volume_ball_of_dim_even (k := 1) (dimPerp x), dimPerp]
  simp [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]

theorem invariant : Expected.SphereCalculus.invariant := by
  intro A
  have h := PolarVolume.invariant 3 A
  refine ⟨h.measurable, ?_⟩
  rw [sphereAreaProb, Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

open MvPolynomial
variable (A : E 3 ≃ₗᵢ[ℝ] E 3)
private def row (i : Fin 3) := A.symm (EuclideanSpace.single i 1)
private def coeffA (i j : Fin 3) : ℂ := row A i j
private def substA : Poly3 →ₐ[ℂ] Poly3 :=
  aeval fun i => ∑ j, C (coeffA A i j) * MvPolynomial.X j

private lemma orthRows (i k : Fin 3) :
    ∑ j, coeffA A i j * coeffA A k j = if i = k then 1 else 0 := by
  have h : inner ℝ (row A k) (row A i) = if i = k then 1 else 0 := by
    simp [row, LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, PiLp.single_apply, eq_comm]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    star_trivial] at h
  simpa [coeffA, apply_ite] using congrArg Complex.ofReal h

private lemma chain (j : Fin 3) (p : Poly3) :
    pderiv j (substA A p) = ∑ i, C (coeffA A i j) * substA A (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [substA]
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hk : pderiv j (substA A (MvPolynomial.X k)) = C (coeffA A k j) := by
      simp [substA, map_sum, pderiv_X, Pi.single_apply]
    rw [map_mul, pderiv_mul, hp, hk, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
    simp [pderiv_X, Pi.single_apply, mul_comm]

lemma lap_apply (p : Poly3) :
    polyLaplacian p = ∑ i : Fin 3, pderiv i (pderiv i p) := by
  simp [polyLaplacian, LinearMap.sum_apply]

private lemma lap_subst (p : Poly3) :
    polyLaplacian (substA A p) = substA A (polyLaplacian p) := by
  rw [lap_apply, lap_apply, map_sum]
  simp only [chain, map_sum, pderiv_C_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_mul, ← map_sum, orthRows]
  simp

private lemma hom_subst (l : ℕ) :
    (homogeneousSubmodule (Fin 3) ℂ l).map (substA A).toLinearMap ≤
      homogeneousSubmodule (Fin 3) ℂ l := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow]
  apply pow_le_pow_left'
  conv_lhs => rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simp only [AlgHom.toLinearMap_apply, substA, aeval_X]
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _

theorem rotate : Expected.SphereCalculus.rotate := by
  rintro l _ ⟨p, ⟨hp, hΔ⟩, rfl⟩ A
  change polyLaplacian p = 0 at hΔ
  refine ⟨substA A p, ⟨hom_subst A l ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
  · exact LinearMap.mem_ker.mpr (by rw [lap_subst, hΔ, map_zero])
  funext x
  let ev (v : E 3) : Poly3 →ₐ[ℂ] ℂ := aeval fun i => (v i : ℂ)
  change ((ev x.val).comp (substA A)) p = ev (A x.val) p
  suffices (ev x.val).comp (substA A) = ev (A x.val) by rw [this]
  ext i
  have h : inner ℝ (row A i) x.val = A x.val i := by
    rw [row, LinearIsometryEquiv.inner_map_eq_flip, EuclideanSpace.inner_single_left]
    simp
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    star_trivial] at h
  simpa [ev, substA, coeffA, mul_comm] using congrArg Complex.ofReal h

open Filter Topology
private def axis (j : Fin 3) (v : E 3) : E 3 := EuclideanSpace.single j (v j)
private def spin (j : Fin 3) (v : E 3) : E 3 :=
  WithLp.toLp 2 (crossProduct (Pi.single j (1 : ℝ)) v)
private def path (j : Fin 3) (t : ℝ) (v : E 3) : E 3 :=
  axis j v + Real.cos t • (v - axis j v) + Real.sin t • spin j v
private def speed (j : Fin 3) (t : ℝ) (v : E 3) : E 3 :=
  -Real.sin t • (v - axis j v) + Real.cos t • spin j v

private lemma path_norm (j : Fin 3) (t : ℝ) (v : E 3) : ‖path j t v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial]
  fin_cases j <;> simp [path, axis, spin, EuclideanSpace.single, cross_apply]
  · linear_combination (Real.sin_sq_add_cos_sq t) * (v 1 ^ 2 + v 2 ^ 2)
  · linear_combination (Real.sin_sq_add_cos_sq t) * (v 0 ^ 2 + v 2 ^ 2)
  · linear_combination (Real.sin_sq_add_cos_sq t) * (v 0 ^ 2 + v 1 ^ 2)

private def turn (j : Fin 3) (t : ℝ) : E 3 ≃ₗᵢ[ℝ] E 3 :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := path j t
      map_add' := by
        intro x y
        have ha : axis j (x+y) = axis j x + axis j y := by
          ext i; by_cases h : i = j <;> simp [axis, EuclideanSpace.single, h]
        have hb : spin j (x+y) = spin j x + spin j y := by
          simp [spin]
        simp only [path, ha, hb, smul_add, smul_sub]
        abel
      map_smul' := by
        intro c x
        have ha : axis j (c • x) = c • axis j x := by
          ext i; by_cases h : i = j <;> simp [axis, EuclideanSpace.single, h]
        have hb : spin j (c • x) = c • spin j x := by
          simp [spin]
        simp only [path, ha, hb, RingHom.id_apply, smul_add, smul_sub, smul_comm c]
      norm_map' := path_norm j t } rfl

private lemma path_deriv (j : Fin 3) (t : ℝ) (v : E 3) :
    HasDerivAt (fun u => path j u v) (speed j t v) t := by
  exact (((Real.hasDerivAt_cos t).smul_const (v - axis j v)).const_add
    (axis j v)).add ((Real.hasDerivAt_sin t).smul_const (spin j v))

@[simp] private lemma path_zero (j : Fin 3) (v : E 3) : path j 0 v = v := by
  simp [path]
@[simp] private lemma speed_zero (j : Fin 3) (v : E 3) : speed j 0 v = spin j v := by
  simp [speed]

lemma radial_val (f : Direction 3 → ℂ) (x : Direction 3) : radialExtension f x.val = f x := by
  rw [radialExtension, dite_eq_left (ne_zero_of_mem_unit_sphere x)]
  exact congrArg f (Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp x.property)))

private def orbit (j : Fin 3) (t : ℝ) (x : Direction 3) : Direction 3 :=
  ⟨turn j t x.val, by simp⟩

@[simp] private lemma orbit_zero (j : Fin 3) (x : Direction 3) : orbit j 0 x = x :=
  Subtype.ext (path_zero j x.val)

private lemma orbit_deriv (j : Fin 3) (f : Direction 3 → ℂ)
    (hf : ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ) (x : Direction 3) :
    HasDerivAt (fun t => f (orbit j t x)) (rotationDeriv j f x) 0 := by
  have hd := (hf.contDiffAt (isOpen_compl_singleton.mem_nhds
    (show x.val ∈ ({0}ᶜ : Set (E 3)) from ne_zero_of_mem_unit_sphere x))).differentiableAt
      (by simp)
  have h := path_deriv j 0 x.val
  rw [speed_zero] at h
  have he : (fun t => f (orbit j t x)) = radialExtension f ∘ (fun t => path j t x.val) :=
    funext fun t => (radial_val f (orbit j t x)).symm
  rw [he]
  have hd' : DifferentiableAt ℝ (radialExtension f) (path j 0 x.val) := by simpa
  have ht := hd'.hasFDerivAt.comp_hasDerivAt 0 h
  rw [path_zero] at ht
  exact ht

def ambient (p : Poly3) (v : E 3) : ℂ := aeval (fun i => (v i : ℂ)) p

lemma ambient_smooth (p : Poly3) : ContDiff ℝ ∞ (ambient p) := by
  unfold ambient
  induction p using MvPolynomial.induction_on with
  | C a => simp; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (Complex.ofRealCLM.contDiff.comp (@EuclideanSpace.proj (Fin 3) ℝ _ i).contDiff)

lemma harmonic_smooth (l : ℕ) (f : Direction 3 → ℂ) (hf : f ∈ sphericalHarmonics l) :
    ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ := by
  obtain ⟨p, _, rfl⟩ := hf
  intro v hv
  have hn : v ≠ 0 := hv
  have hd : ContDiffAt ℝ ∞ (fun y : E 3 => ‖y‖⁻¹ • y) v :=
    ((contDiffAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  apply ((ambient_smooth p).contDiffAt.comp v hd).contDiffWithinAt.congr
  · intro y hy
    rw [radialExtension, dite_eq_left (show y ≠ 0 from hy)]
    rfl
  · rw [radialExtension, dite_eq_left hn]
    rfl

lemma harmonic_finite (l : ℕ) : FiniteDimensional ℂ (sphericalHarmonics l) := by
  have : Module.Finite ℂ (homogeneousSubmodule (Fin 3) ℂ l) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  have : Module.Finite ℂ (harmonicPolys l) :=
    Module.Finite.of_injective (Submodule.inclusion (show harmonicPolys l ≤
      homogeneousSubmodule (Fin 3) ℂ l from inf_le_left)) (Submodule.inclusion_injective _)
  exact Module.Finite.map _ _

theorem differentiate : Expected.SphereCalculus.differentiate := by
  intro l f hf j
  have := harmonic_finite l
  let q (t : ℝ) (x : Direction 3) := slope (fun u => f (orbit j u x)) 0 t
  have h : Tendsto q (𝓝[≠] 0) (𝓝 (rotationDeriv j f)) :=
    tendsto_pi_nhds.mpr fun x => hasDerivAt_iff_tendsto_slope.mp
      (orbit_deriv j f (harmonic_smooth l f hf) x)
  apply (sphericalHarmonics l).closed_of_finiteDimensional.mem_of_tendsto h
  filter_upwards with t
  have hr : (fun x => f (orbit j t x)) ∈ sphericalHarmonics l := rotate l f hf (turn j t)
  simp only [q, slope_def_module, orbit_zero]
  exact (sphericalHarmonics l).smul_of_tower_mem (t - 0)⁻¹
    ((sphericalHarmonics l).sub_mem hr hf)

private lemma speed_spin (j : Fin 3) (t : ℝ) (v : E 3) :
    speed j t v = spin j (path j t v) := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [speed, path, axis, spin, EuclideanSpace.single, cross_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma spin_cont (j : Fin 3) : Continuous (spin j) := by
  let L : E 3 →ₗ[ℝ] E 3 :=
    { toFun := spin j
      map_add' := by intros; simp [spin]
      map_smul' := by intros; simp [spin] }
  exact L.continuous_of_finiteDimensional

lemma continuous_sphere (f : Direction 3 → ℂ)
    (hf : ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ) : Continuous f := by
  have h := hf.continuousOn.comp_continuous (continuous_subtype_val (p :=
    fun v : E 3 => v ∈ Metric.sphere (0 : E 3) 1)) (fun x => ne_zero_of_mem_unit_sphere x)
  exact h.congr (fun x => radial_val f x)

lemma continuous_rotation (j : Fin 3) (f : Direction 3 → ℂ)
    (hf : ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ) : Continuous (rotationDeriv j f) := by
  have h := (hf.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
    (by simp)).comp_continuous (continuous_subtype_val (p :=
    fun v : E 3 => v ∈ Metric.sphere (0 : E 3) 1)) (fun x => ne_zero_of_mem_unit_sphere x)
  exact h.clm_apply ((spin_cont j).comp continuous_subtype_val)

private lemma orbit_deriv_all (j : Fin 3) (f : Direction 3 → ℂ)
    (hf : ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ) (x : Direction 3) (t : ℝ) :
    HasDerivAt (fun u => f (orbit j u x)) (rotationDeriv j f (orbit j t x)) t := by
  have hd := (hf.contDiffAt (isOpen_compl_singleton.mem_nhds
    (show path j t x.val ∈ ({0}ᶜ : Set (E 3)) from
      ne_zero_of_mem_unit_sphere (orbit j t x)))).differentiableAt (by simp)
  have h := path_deriv j t x.val
  rw [speed_spin] at h
  rw [show (fun u => f (orbit j u x)) = radialExtension f ∘ (fun u => path j u x.val) from
    funext fun u => (radial_val f (orbit j u x)).symm]
  exact hd.hasFDerivAt.comp_hasDerivAt t h

private lemma orbit_integral (j : Fin 3) (F D : Direction 3 → ℂ)
    (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x t, HasDerivAt (fun u => F (orbit j u x)) (D (orbit j t x)) t) :
    (∫ x, D x ∂sphereAreaProb) = 0 := by
  have := area.2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have hc (t : ℝ) : Continuous (orbit j t) :=
    ((turn j t).continuous.comp continuous_subtype_val).subtype_mk _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereAreaProb) (F := fun u x => F (orbit j u x)) (F' := fun t x => D (orbit j t x))
    (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hF.comp (hc t)).aestronglyMeasurable)
    ((hF.comp (hc 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD.comp (hc 0)).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => hC (orbit j t x) (mem_univ _))
    (integrable_const C) (Eventually.of_forall fun x t _ => hd x t)
  have he (t : ℝ) : (∫ x, F (orbit j t x) ∂sphereAreaProb) = ∫ x, F x ∂sphereAreaProb := by
    have hm : MeasurePreserving (orbit j t) sphereAreaProb sphereAreaProb := invariant (turn j t)
    exact (integral_map hm.measurable.aemeasurable (hF.aestronglyMeasurable (μ := sphereAreaProb.map (orbit j t)))).symm.trans (by rw [hm.map_eq])
  have hh := h.2
  simp only [he, orbit_zero] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem skew : Expected.SphereCalculus.skew := by
  intro j f g hf hg
  have := area.2
  have cf := continuous_sphere f hf
  have cg := continuous_sphere g hg
  have ca : Continuous (fun x => rotationDeriv j f x * conj (g x)) := (continuous_rotation j f hf).mul (Complex.continuous_conj.comp cg)
  have cb : Continuous (fun x => f x * conj (rotationDeriv j g x)) := cf.mul (Complex.continuous_conj.comp (continuous_rotation j g hg))
  have h := orbit_integral j (fun x => f x * conj (g x))
    (fun x => rotationDeriv j f x * conj (g x) + f x * conj (rotationDeriv j g x))
    (cf.mul (Complex.continuous_conj.comp cg)) (ca.add cb)
    (fun x t => (orbit_deriv_all j f hf x t).mul
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (orbit_deriv_all j g hg x t)))
  rw [integral_add (ca.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h
  exact eq_neg_of_add_eq_zero_left h

private abbrev e (i : Fin 3) : E 3 := EuclideanSpace.single i 1

private lemma expand_vec (v : E 3) : ∑ i, v i • e i = v := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three, e, EuclideanSpace.single]

private lemma frame_trace {ι : Type} [Fintype ι] (v : ι → E 3) (x : E 3)
    (h : ∀ i, ∑ a, v a i • v a = e i - x i • x)
    (B : E 3 →L[ℝ] E 3 →L[ℝ] ℂ) :
    ∑ a, B (v a) (v a) = (∑ i, B (e i) (e i)) - B x x := by
  have aux (y : E 3) : B y y = ∑ i, y i • B (e i) y := by
    conv_lhs => arg 1; rw [← expand_vec y]
    simp [map_sum]
  calc
    _ = ∑ a, ∑ i, v a i • B (e i) (v a) := Finset.sum_congr rfl fun a _ => aux _
    _ = ∑ i, B (e i) (e i - x i • x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h i, map_sum]
      simp
    _ = _ := by simp only [map_sub, map_smul, Finset.sum_sub_distrib, ← aux]

private lemma tangent_frame (x : Direction 3) (i : Fin 3) :
    let b := stdOrthonormalBasis ℝ (perp x)
    ∑ a, (b a).val i • (b a).val = e i - x.val i • x.val := by
  let b := stdOrthonormalBasis ℝ (perp x)
  let y : perp x := ⟨e i - x.val i • x.val, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [inner_sub_right, real_inner_smul_right, e, EuclideanSpace.inner_single_right]⟩
  have hc (a) : inner ℝ (b a) y = (b a).val i := by
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b a).property
    rw [real_inner_comm]
    change inner ℝ (e i - x.val i • x.val) (b a).val = _
    simp [inner_sub_left, real_inner_smul_left, hz, e, EuclideanSpace.inner_single_left]
  have ht := congrArg (perp x).subtype (b.sum_repr' y)
  simp only [hc, map_sum, map_smul] at ht
  exact ht

private lemma spin_frame (x : Direction 3) (i : Fin 3) :
    ∑ j, spin j x.val i • spin j x.val = e i - x.val i • x.val := by
  have hx : inner ℝ x.val x.val = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    Pi.star_apply, star_trivial] at hx
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_three, spin, e, EuclideanSpace.single, cross_apply] <;>
    first | ring1 | linear_combination hx

private abbrev Hess (F : E 3 → ℂ) := fderiv ℝ (fderiv ℝ F)

private lemma curve_second (F : E 3 → ℂ) (hF : ContDiffOn ℝ ∞ F {0}ᶜ)
    (c d : ℝ → E 3) (a : E 3) (hc : ∀ t, HasDerivAt c (d t) t)
    (hn : ∀ t, c t ≠ 0) (hd : HasDerivAt d a 0) :
    iteratedDeriv 2 (F ∘ c) 0 = Hess F (c 0) (d 0) (d 0) + fderiv ℝ F (c 0) a := by
  have hs (t) := hF.contDiffAt (isOpen_compl_singleton.mem_nhds
    (show c t ∈ ({0}ᶜ : Set (E 3)) from hn t))
  have he : deriv (F ∘ c) = fun t => fderiv ℝ F (c t) (d t) := funext fun t =>
    (((hs t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hc t)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he]
  exact (((((hs 0).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    0 (hc 0)).clm_apply hd).deriv

private lemma great_second (F : E 3 → ℂ) (hF : ContDiffOn ℝ ∞ F {0}ᶜ)
    (x : Direction 3) (v : perp x) (hv : ‖v‖ = 1) :
    iteratedDeriv 2 (fun t => F (unitGreatCircle x v hv t).val) 0 =
      Hess F x.val v.val v.val - fderiv ℝ F x.val x.val := by
  let c (t : ℝ) := (unitGreatCircle x v hv t).val
  let d (t : ℝ) := -Real.sin t • x.val + Real.cos t • v.val
  have hc (t) : HasDerivAt c (d t) t :=
    ((Real.hasDerivAt_cos t).smul_const x.val).add ((Real.hasDerivAt_sin t).smul_const v.val)
  have hd : HasDerivAt d (-x.val) 0 := by
    have h := (((Real.hasDerivAt_sin 0).neg).smul_const x.val).add
      ((Real.hasDerivAt_cos 0).smul_const v.val)
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, neg_smul, one_smul, add_zero] at h
    exact h
  have h := curve_second F hF c d _ hc (fun t => ne_zero_of_mem_unit_sphere
    (unitGreatCircle x v hv t)) hd
  rw [show c 0 = x.val by simp [c, unitGreatCircle], show d 0 = v.val by simp [d],
    map_neg, ← sub_eq_add_neg] at h
  exact h

private lemma sphere_trace (F : E 3 → ℂ) (hF : ContDiffOn ℝ ∞ F {0}ᶜ) (x : Direction 3) :
    sphereLaplacian (fun y => F y.val) x =
      (∑ i, Hess F x.val (e i) (e i)) - Hess F x.val x.val x.val -
        2 • fderiv ℝ F x.val x.val := by
  unfold sphereLaplacian
  dsimp only
  simp_rw [great_second F hF, Finset.sum_sub_distrib]
  rw [frame_trace (fun a => ((stdOrthonormalBasis ℝ (perp x)) a).val) x.val
    (tangent_frame x)]
  simp [dimPerp]

lemma rotation_smooth (j : Fin 3) (f : Direction 3 → ℂ)
    (hf : ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ) :
    ContDiffOn ℝ ∞ (radialExtension (rotationDeriv j f)) {0}ᶜ := by
  let L : E 3 →ₗ[ℝ] E 3 :=
    { toFun := spin j
      map_add' := by intros; simp [spin]
      map_smul' := by intros; simp [spin] }
  let G (v : E 3) := fderiv ℝ (radialExtension f) v (L v)
  have hg : ContDiffOn ℝ ∞ G {0}ᶜ :=
    (hf.fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
      L.toContinuousLinearMap.contDiff.contDiffOn
  have hn : ContDiffOn ℝ ∞ (NormedSpace.normalize : E 3 → E 3) {0}ᶜ := by
    intro v hv
    exact (((contDiffAt_id.norm ℝ (show v ≠ 0 from hv)).inv
      (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id).contDiffWithinAt
  have hm : MapsTo (NormedSpace.normalize : E 3 → E 3) {0}ᶜ {0}ᶜ := by
    intro v hv
    exact norm_ne_zero_iff.mp (by rw [NormedSpace.norm_normalize (show v ≠ 0 from hv)]; norm_num)
  apply (hg.comp hn hm).congr
  intro v hv
  rw [radialExtension, dite_eq_left (show v ≠ 0 from hv)]
  rfl

private lemma rotation_second (j : Fin 3) (f : Direction 3 → ℂ)
    (hf : ContDiffOn ℝ ∞ (radialExtension f) {0}ᶜ) (x : Direction 3) :
    rotationDeriv j (rotationDeriv j f) x =
      Hess (radialExtension f) x.val (spin j x.val) (spin j x.val) +
        fderiv ℝ (radialExtension f) x.val (axis j x.val - x.val) := by
  have hd : HasDerivAt (fun t => speed j t x.val) (axis j x.val - x.val) 0 := by
    have h := (((Real.hasDerivAt_sin 0).neg).smul_const (x.val - axis j x.val)).add
      ((Real.hasDerivAt_cos 0).smul_const (spin j x.val))
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, neg_smul, one_smul,
      add_zero, neg_sub] at h
    exact h
  have h := curve_second (radialExtension f) hf (fun t => path j t x.val) _ _
    (fun t => path_deriv j t x.val) (fun t => ne_zero_of_mem_unit_sphere (orbit j t x)) hd
  have he : radialExtension f ∘ (fun t => path j t x.val) = fun t => f (orbit j t x) :=
    funext fun t => radial_val f (orbit j t x)
  rw [path_zero, speed_zero, he, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t => f (orbit j t x)) = fun t => rotationDeriv j f (orbit j t x) from
      funext fun t => (orbit_deriv_all j f hf x t).deriv,
    (orbit_deriv j _ (rotation_smooth j f hf) x).deriv] at h
  exact h

theorem sumSquares : Expected.SphereCalculus.sumSquares := by
  intro f hf x
  have ht := sphere_trace (radialExtension f) hf x
  simp only [radial_val] at ht
  rw [ht]
  simp_rw [fun j => rotation_second j f hf x, Finset.sum_add_distrib]
  rw [frame_trace (fun j => spin j x.val) x.val (spin_frame x), ← map_sum,
    Finset.sum_sub_distrib]
  have he : ∑ j, axis j x.val = x.val := by
    ext i
    fin_cases i <;> simp [axis, Fin.sum_univ_three, EuclideanSpace.single]
  rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sub, map_nsmul]
  abel

private lemma partial_ambient (p : Poly3) (v : E 3) (i : Fin 3) :
    fderiv ℝ (ambient p) v (e i) = ambient (pderiv i p) v := by
  have h : HasDerivAt (fun t : ℝ => ambient p (v + t • e i)) (ambient (pderiv i p) v) 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [ambient]; exact hasDerivAt_const _ _
    | add p q hp hq =>
      simp only [ambient, map_add] at *
      exact hp.add hq
    | mul_X p k hp =>
      have hk : HasDerivAt (fun t : ℝ => ((v + t • e i) k : ℂ)) ((e i k : ℝ) : ℂ) 0 := by
        have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_id' (0 : ℝ)).mul_const (e i k)).const_add (v k))
        simp only [one_mul] at h
        exact h
      have h := hp.mul hk
      simp only [zero_smul, add_zero] at h
      simp only [pderiv_mul, ambient, map_add, map_mul, aeval_X] at *
      by_cases he : k = i <;> simpa [pderiv_X, Pi.single_apply, e, EuclideanSpace.single, he] using! h
  have hv := (((hasDerivAt_id' (0 : ℝ)).smul_const (e i)).const_add v)
  have hd := ((ambient_smooth p).differentiable (by simp) (v + (0 : ℝ) • e i)).hasFDerivAt.comp_hasDerivAt 0 hv
  simpa using hd.unique h

private lemma trace_ambient (p : Poly3) (v : E 3) :
    ∑ i, Hess (ambient p) v (e i) (e i) = ambient (polyLaplacian p) v := by
  rw [lap_apply]
  unfold ambient
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := ((ambient_smooth p).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero v
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (e i) v)
  simp only [partial_ambient] at h
  have he := DFunLike.congr_fun h.fderiv (e i)
  exact (show Hess (ambient p) v (e i) (e i) = fderiv ℝ (ambient (pderiv i p)) v (e i) by
    simpa [Hess] using! he.symm).trans (partial_ambient _ _ _)

private lemma euler (l : ℕ) (p : Poly3) (hp : p.IsHomogeneous l) (v : E 3) :
    fderiv ℝ (ambient p) v v = (l : ℂ) * ambient p v := by
  have h := congrArg (aeval (fun i => (v i : ℂ))) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, map_natCast, nsmul_eq_mul] at h
  calc
    _ = fderiv ℝ (ambient p) v (∑ i, v i • e i) := by rw [expand_vec]
    _ = _ := by
      simp only [map_sum, map_smul, partial_ambient, Complex.real_smul]
      exact h

private lemma euler_second (l : ℕ) (p : Poly3) (hp : p.IsHomogeneous l) (v : E 3) :
    fderiv ℝ (ambient p) v v + Hess (ambient p) v v v =
      (l : ℂ) * fderiv ℝ (ambient p) v v := by
  have hd := ((ambient_smooth p).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero v
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_id v)
  simp only [id_eq, euler l p hp] at h
  have h' := ((ambient_smooth p).differentiable (by simp) v).hasFDerivAt.const_mul (l : ℂ)
  have he := DFunLike.congr_fun (h.unique h') v
  simpa [Hess] using he

theorem eigenvalue : Expected.SphereCalculus.eigenvalue := by
  rintro l _ ⟨p, ⟨hp, hz⟩, rfl⟩ x
  change p.IsHomogeneous l at hp
  change polyLaplacian p = 0 at hz
  change sphereLaplacian (fun y => ambient p y.val) x =
    -((l : ℂ) * (l + 1)) * ambient p x.val
  rw [sphere_trace (ambient p) (ambient_smooth p).contDiffOn, trace_ambient, hz,
    show ambient 0 x.val = 0 from map_zero (aeval _), two_smul]
  have he := euler_second l p hp x.val
  rw [euler l p hp] at he ⊢
  linear_combination -he

end JointExpansions.AN16.SphereCalculus
