import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HarmonicBasis
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.EquatorAverage
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SphereCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ZonalAverage
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LegendreEquation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open MeasureTheory Polynomial Specs.JointExpansions.AN13 JointExpansions.AN19
namespace JointExpansions.AN16.Funk
set_option maxHeartbeats 600000

private lemma second (p : ℂ[X]) (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => p.eval ↑(Real.cos t * a + Real.sin t * b)) 0 =
      p.derivative.derivative.eval ↑a * (b : ℂ)^2 - p.derivative.eval ↑a * a := by
  let c (t : ℝ) := Real.cos t * a + Real.sin t * b
  let d (t : ℝ) := -Real.sin t * a + Real.cos t * b
  have hc (t) : HasDerivAt c (d t) t :=
    ((Real.hasDerivAt_cos t).mul_const a).add ((Real.hasDerivAt_sin t).mul_const b)
  have hp (q : ℂ[X]) (t) : HasDerivAt (fun s => q.eval ↑(c s))
      (q.derivative.eval ↑(c t) * d t) t :=
    (q.hasDerivAt ↑(c t)).comp (h₂ := fun x : ℂ => q.eval x) t (hc t).ofReal_comp
  have hd : HasDerivAt d (-a) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.mul_const a).add
      ((Real.hasDerivAt_cos 0).mul_const b))
  change iteratedDeriv 2 (fun t => p.eval ↑(c t)) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t => p.eval ↑(c t)) =
    _ from funext fun t => (hp p t).deriv]
  refine Eq.trans ((hp p.derivative 0).mul hd.ofReal_comp).deriv ?_
  simp [c,d]
  ring

private lemma unit (x : S) : inner ℝ x.val x.val = 1 := by
  simp

private lemma traceSq (z x : S) :
    let b := stdOrthonormalBasis ℝ (perp x)
    ∑ i, (inner ℝ z.val (b i).val)^2 = 1 - (inner ℝ z.val x.val)^2 := by
  let b := stdOrthonormalBasis ℝ (perp x)
  let y : perp x := ⟨z.val - inner ℝ z.val x.val • x.val, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right, real_inner_smul_right, unit, real_inner_comm]
    ring⟩
  have he (i) : inner ℝ y (b i) = inner ℝ z.val (b i).val := by
    change inner ℝ (z.val - _ • x.val) (b i).val = _
    rw [inner_sub_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property]
    ring
  have hs := b.sum_inner_mul_inner y y
  simp_rw [fun i => real_inner_comm y (b i), he, ← sq] at hs
  refine hs.trans ?_
  change inner ℝ y.val y.val = _
  simp only [y, inner_sub_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, unit, real_inner_comm x.val z.val]
  ring

theorem zonalLaplacian : Expected.zonalLaplacian := by
  intro z p x
  unfold sphereLaplacian zonal
  dsimp only
  simp_rw [unitGreatCircle, inner_add_right, real_inner_smul_right, second,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [traceSq z x]
  simp [SphereCalculus.dimPerp]
  ring

private lemma lat_dot (z : S) (t r : ℝ) (h : t^2+r^2=1) (w : Circle z) :
    inner ℝ z.val (latitude z t r h w).val = t := by
  simp [latitude, inner_add_right, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.val.property]


/-- Along a meridian reduce powers of the transverse coordinate using r² = 1 − t². -/
private lemma splitPoly (z : S) (w : Circle z) (p : Poly3) :
    ∃ a b : ℂ[X], ∀ (t r : ℝ) (h : t^2+r^2=1),
      sphereRestriction p (latitude z t r h w) = a.eval ↑t + r * b.eval ↑t := by
  change ∃ a b : ℂ[X], ∀ (t r : ℝ) (h : t^2+r^2=1),
    SphereCalculus.ambient p (latitude z t r h w).val = _
  unfold SphereCalculus.ambient
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d, fun t r h => ?_⟩
    rw [map_add, ha t r h, hc t r h, eval_add, eval_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a,b,ha⟩ := hp
    refine ⟨a * Polynomial.X * C (↑(z.val i) : ℂ) + (1-Polynomial.X^2)*b*C (↑(w.val.val i) : ℂ),
      b * Polynomial.X * C (↑(z.val i) : ℂ) + a*C (↑(w.val.val i) : ℂ), fun t r h => ?_⟩
    rw [map_mul, ha t r h, MvPolynomial.aeval_X]
    have hr : (r : ℂ)^2 = 1 - (t : ℂ)^2 := by exact_mod_cast (show r^2 = 1-t^2 by linarith)
    simp [latitude, ← hr]
    ring_nf

open private transport turn from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.EquatorAverage
open private norm_integral from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HarmonicBasis
open HarmonicBasis SphereCalculus

private lemma lat_invariant (z : S) (A : E 3 ≃ₗᵢ[ℝ] E 3) (ha : A z.val = z.val)
    (f : S → ℂ) (t r : ℝ) (h : t^2+r^2=1) :
    (∫ w, f (turn A (latitude z t r h w)) ∂arc z) =
      ∫ w, f (latitude z t r h w) ∂arc z := by
  have aux (y : S) (hy : turn A z = y) :
      (∫ w, f (turn A (latitude z t r h w)) ∂arc z) =
        ∫ w, f (latitude y t r h w) ∂arc y := by
    subst y
    obtain ⟨B,hb,he,hh⟩ := transport A z
    rw [← hb.integral_comp he]
    apply integral_congr_ae
    filter_upwards with w
    apply congrArg f
    apply Subtype.ext
    have hw : (B w).val.val = A w.val.val := congrArg Subtype.val (hh w)
    simp [turn, latitude, hw]
  exact aux z (Subtype.ext ha)

private lemma lat_cont (z : S) (t r : ℝ) (h : t^2+r^2=1) :
    Continuous (latitude z t r h) :=
  (continuous_const.add ((continuous_subtype_val.comp continuous_subtype_val).const_smul r)).subtype_mk _


attribute [local instance] arcProb HarmonicBasis.finite

private def mean (l : ℕ) (z : S) (t r : ℝ) (h : t^2+r^2=1) :
    harmonicL2 l →ₗ[ℂ] ℂ where
  toFun u := ∫ w, ((equiv l).symm u).val (latitude z t r h w) ∂arc z
  map_add' u v := by
    rw [map_add]
    exact integral_add
      (((cont ((equiv l).symm u).property).comp (lat_cont z t r h)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((cont ((equiv l).symm v).property).comp (lat_cont z t r h)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c u := by
    rw [map_smul]
    exact integral_const_mul c _

private lemma mean_eq {l} (z : S) (t r : ℝ) (h : t^2+r^2=1) (u : sphericalHarmonics l) :
    mean l z t r h (equiv l u) = ∫ w, u.val (latitude z t r h w) ∂arc z := by
  change (∫ w, ((equiv l).symm (equiv l u)).val (latitude z t r h w) ∂arc z) = _
  rw [LinearEquiv.symm_apply_apply]

private lemma rot_norm {l} (u : sphericalHarmonics l) (A : E 3 ≃ₗᵢ[ℝ] E 3) :
    ‖equiv l ⟨u.val ∘ turn A, rotate l _ u.property A⟩‖ = ‖equiv l u‖ := by
  have he : MeasurableEmbedding (turn A) :=
    (show Continuous (turn A) from
      (A.continuous.comp continuous_subtype_val).subtype_mk _).measurableEmbedding
        (fun a b h => Subtype.ext (A.injective (congrArg Subtype.val h)))
  let v : sphericalHarmonics l := ⟨u.val ∘ turn A, rotate l _ u.property A⟩
  change ‖includeL2 l v‖ = ‖includeL2 l u‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← norm_integral (include_ae v), ← norm_integral (include_ae u)]
  exact (invariant A).integral_comp he (fun x => ‖u.val x‖ ^ 2)

/-- Remove the common kernel of the latitude means. Orthogonality and preservation
    of the norm force the remaining harmonic to be fixed by every pole-preserving
    reflection, hence constant on each latitude. -/
private lemma projection {l} (f : sphericalHarmonics l) (z : S) :
    ∃ g : sphericalHarmonics l,
      (∀ x y : S, inner ℝ z.val x.val = inner ℝ z.val y.val → g.val x = g.val y) ∧
      ∀ (t r : ℝ) (h : t^2+r^2=1) (x : S), inner ℝ z.val x.val = t →
        (∫ w, f.val (latitude z t r h w) ∂arc z) = g.val x := by
  let K := ⨅ (t : ℝ) (r : ℝ) (h : t^2+r^2=1), LinearMap.ker (mean l z t r h)
  have mem (u) : u ∈ K ↔ ∀ t r h, mean l z t r h u = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  obtain ⟨a,ha,b,hb,hab⟩ := K.exists_add_mem_mem_orthogonal (equiv l f)
  let g := (equiv l).symm b
  have gb : equiv l g = b := LinearEquiv.apply_symm_apply _ _
  have same (x y : S) (hxy : inner ℝ z.val x.val = inner ℝ z.val y.val) :
      g.val x = g.val y := by
    let A := (Submodule.span ℝ {x.val - y.val}).orthogonal.reflection
    have hz : A z.val = z.val := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm,
        inner_sub_right, hxy, sub_self]
    let v : sphericalHarmonics l := ⟨g.val ∘ turn A, rotate l _ g.property A⟩
    have hd : equiv l v - b ∈ K := by
      apply (mem _).mpr
      intro t r h
      rw [← gb, map_sub, mean_eq, mean_eq, sub_eq_zero]
      exact lat_invariant z A hz g.val t r h
    have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      ((K.mem_orthogonal b).mp hb _ hd)
    have hv : ‖equiv l v‖ = ‖b‖ := (rot_norm g A).trans (congrArg norm gb)
    rw [sub_add_cancel, hv] at hn
    have hvb : equiv l v = b := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖equiv l v - b‖]))
    have e : turn A x = y := Subtype.ext (Submodule.reflection_sub (by simp))
    calc
      g.val x = v.val x := by rw [(equiv l).injective (gb.trans hvb.symm)]
      _ = g.val y := congrArg g.val e
  refine ⟨g, same, fun t r h x hx => ?_⟩
  rw [← mean_eq, hab, map_add, (mem a).mp ha t r h, zero_add, ← gb, mean_eq]
  simp_rw [fun w => same _ x ((lat_dot z t r h w).trans hx.symm)]
  simp

private lemma radius {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ r : ℝ, t^2+r^2=1 := by
  have h : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  exact ⟨_, by rw [Real.sq_sqrt h]; ring⟩

private lemma profile {l} (z : S) (g : sphericalHarmonics l)
    (same : ∀ x y : S, inner ℝ z.val x.val = inner ℝ z.val y.val → g.val x = g.val y) :
    ∃ p : ℂ[X], g.val = zonal z p := by
  obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure (arc z)
  obtain ⟨q,_,hq⟩ := g.property
  obtain ⟨a,b,hs⟩ := splitPoly z w q
  refine ⟨a, funext fun x => ?_⟩
  let t := inner ℝ z.val x.val
  obtain ⟨r,h⟩ := radius (t := t) (abs_le.mp (by simpa [t] using abs_real_inner_le_norm z.val x.val))
  have e (s : ℝ) (hs' : t^2+s^2=1) : g.val x = a.eval ↑t + s * b.eval ↑t := by
    rw [same x _ (lat_dot z t s hs' w).symm, ← hq]
    exact hs t s hs'
  have en := e (-r) (by simpa)
  rw [Complex.ofReal_neg] at en
  change g.val x = a.eval ↑t
  linear_combination (e r h + en) / 2

private lemma identify {l} (z : S) (p : ℂ[X]) (hp : zonal z p ∈ sphericalHarmonics l) :
    p = C (zonal z p z) * (legendre l).map (algebraMap ℝ ℂ) := by
  rw [show zonal z p z = p.eval 1 by simp [zonal]]
  apply legendreUnique
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply ((Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).image
    Complex.ofReal_injective.injOn).mono
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure (arc z)
  obtain ⟨r,h⟩ := radius ht
  have he := eigenvalue l _ hp (latitude z t r h w)
  rw [zonalLaplacian] at he
  simp only [zonal, lat_dot] at he
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_add, eval_mul, eval_C, he]
  ring

theorem zonalAverage : Expected.zonalAverage := by
  intro l f hf z
  obtain ⟨g,hs,hm⟩ := projection (l := l) ⟨f,hf⟩ z
  have hz : g.val z = f z := by
    have h := hm 1 0 (by norm_num) z (unit z)
    simpa [latitude] using h.symm
  refine ⟨g.val, g.property, hz, ?_, hm⟩
  obtain ⟨p,hp⟩ := profile z g hs
  have he := identify (l := l) z p (hp ▸ g.property)
  rw [← hz, hp]
  exact congrArg (zonal z) he

end JointExpansions.AN16.Funk
