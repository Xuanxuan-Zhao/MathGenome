import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

noncomputable section
namespace JointTopology.Bundles.LineIntegral
open Projective Complex MeasureTheory Filter Topology
open scoped ComplexConjugate Real ContDiff
set_option maxHeartbeats 800000

lemma den_pos (z : ℂ) : 0 < den z := by unfold den; positivity
lemma dne (z : ℂ) : (den z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (den_pos z).ne'
lemma den_norm (z : ℂ) : den z = 1 + ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold den
  ring
lemma dc (z : ℂ) : (den z : ℂ) = 1 + z * conj z := by
  rw [den_norm, ← Complex.normSq_eq_norm_sq, mul_conj, ofReal_add, ofReal_one]
lemma usq (z : ℂ) : u z ^ 2 = (den z : ℂ)⁻¹ := by
  simp [u, inv_pow, ← ofReal_pow, Real.sq_sqrt (den_pos z).le]
lemma uc (z : ℂ) : conj (u z) = u z := by simp [u]
lemma smoothU : ContDiff ℝ ∞ u := by
  have hd : ContDiff ℝ ∞ den := by
    exact (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)
  have hs := hd.sqrt (fun z => (den_pos z).ne')
  have hi := hs.inv (fun z => (Real.sqrt_pos.mpr (den_pos z)).ne')
  exact Complex.ofRealCLM.contDiff.comp hi

def path (z v : ℂ) (t : ℝ) := z + t*v
@[simp] lemma path0 (z v : ℂ) : path z v 0 = z := by simp [path]
lemma dp (z v : ℂ) : HasDerivAt (path z v) v 0 := by
  simpa only [ofReal_one, one_mul] using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const v).const_add z)
lemma dpc (z v : ℂ) : HasDerivAt (fun t => conj (path z v t)) (conj v) 0 := by
  simpa only [path, map_add, map_mul, conj_ofReal] using! dp (conj z) (conj v)
lemma dd (z v : ℂ) : HasDerivAt (fun t => (den (path z v t) : ℂ))
    (v * conj z + z * conj v) 0 := by
  simpa only [dc, path0, Pi.mul_apply] using! (((dp z v).mul (dpc z v)).const_add 1)
lemma norm_frame (z : ℂ) : conj (u z) * u z + conj (w z) * w z = 1 := by
  unfold w
  rw [map_mul, uc]
  calc
    _ = (1 + z * conj z) * u z ^ 2 := by ring
    _ = 1 := by rw [← dc, usq, mul_inv_cancel₀ (dne z)]
lemma coeff (z v : ℂ) : A z v = (conj z * v - z * conj v) / (2 * (den z : ℂ)) := by
  have hu : HasDerivAt (fun t => u (path z v t)) (partialD u z v) 0 :=
    ((smoothU.differentiable (by simp)).differentiableAt.comp 0 (dp z v).differentiableAt).hasDerivAt
  have hw : partialD w z v = v * u z + z * partialD u z v := by
    simpa only [path0] using! ((dp z v).mul hu).deriv
  have hn := (dd z v).mul (hu.pow 2)
  have he : (fun t => (den (path z v t) : ℂ)) * (fun t => u (path z v t)) ^ 2 =
      fun _ : ℝ => (1 : ℂ) := by
    funext t
    simp only [Pi.mul_apply, Pi.pow_apply, usq, mul_inv_cancel₀ (dne _)]
  rw [he] at hn
  have h := hn.unique (hasDerivAt_const (0:ℝ) (1:ℂ))
  simp only [path0, Pi.pow_apply, usq, Nat.cast_ofNat, pow_one, Nat.reduceSub] at h
  unfold A
  rw [hw, w, map_mul, uc]
  have hh := dc z
  have hz := dne z
  field_simp at h ⊢
  rw [hh] at h ⊢
  have hs : u z ^ 2 * (1 + z * conj z) = 1 := by rw [← dc, usq, inv_mul_cancel₀ hz]
  linear_combination h + 2 * conj z * v * hs

lemma da (z v b : ℂ) : partialD (fun x => A x b) z v =
    ((conj v * b - v * conj b) * (2 * (den z : ℂ)) -
    (conj z * b - z * conj b) * (2 * (v * conj z + z * conj v))) /
    (2 * (den z : ℂ)) ^ 2 := by
  have hn := ((dpc z v).mul_const b).sub ((dp z v).mul_const (conj b))
  have hd := (dd z v).const_mul 2
  have h := (hn.div hd (by simpa only [path0] using mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) (dne z))).deriv
  simp only [partialD, coeff]
  simpa only [Pi.div_apply, Pi.sub_apply, path0] using! h

lemma curv (z : ℂ) : curvature A z = 2 * I / (den z : ℂ)^2 := by
  rw [curvature, da, da, map_one, conj_I]
  have hz := dne z
  field_simp
  rw [dc]
  ring

lemma dual_curv (z : ℂ) : curvature dual z = -curvature A z := by
  simp only [curvature, dual, partialD, deriv.fun_neg]
  ring

lemma polarA (z : ℂ) (a b : ℝ) : A z (a * z + b * I * z) =
    I * (‖z‖ : ℂ)^2 / (1 + (‖z‖ : ℂ)^2) * b := by
  rw [coeff, den_norm, ofReal_add, ofReal_one, ofReal_pow]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  have hs : (‖z‖ : ℂ)^2 = z * conj z := by rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
  rw [hs]
  rw [← dc]
  have hz := dne z
  field_simp
  ring

lemma point_eq (G : Atlas) (i : Fin 2) (z : ℂ) :
    point G i z = line (Projective.insert (n := 1) i (fun _ => z)) := by
  let v := Projective.insert (n := 1) i (fun _ => z)
  have hv : pad v.val ∈ (line v).space := by
    rw [line_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hi : v.val i = 1 := insert_i _ _
  have hm : line v ∈ (G.chart i).source := by
    rw [G.source, line_domain, hi]
    exact one_ne_zero
  have hc : G.chart i (line v) = ⟨G.coords (fun _ => z), Set.mem_univ _⟩ := by
    apply Subtype.ext
    rw [G.formula i _ _ hv (by rw [pad_apply, hi]; exact one_ne_zero)]
    simp [pad_apply, v]
  unfold point
  rw [← hc]
  exact (G.chart i).left_inv hm

lemma spans (G : Atlas) (i : Fin 2) (z : ℂ) :
    (point G i z).space = Submodule.span ℂ {pad (n := 1) (frame i z)} := by
  have hu : u z ≠ 0 := by
    intro h
    have hs := usq z
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    exact inv_ne_zero (dne z) hs.symm
  have hf : frame i z = u z • (Projective.insert (n := 1) i (fun _ => z)).val := by
    funext j
    cases Fin.eq_self_or_eq_succAbove i j with
    | inl h => subst j; simp [frame]
    | inr h => obtain ⟨k, rfl⟩ := h; simp [frame, w, mul_comm]
  rw [point_eq, line_span, hf, pad_smul, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hu)]

lemma rest (G : Atlas) : remainder G = {0} := by
  ext z
  change point G 1 z ∉ (G.chart 0).source ↔ z = 0
  rw [G.source, point_eq, line_domain, not_not]
  exact Iff.of_eq (congrArg (fun x : ℂ => x = 0) (insert_other (1 : Fin 2) (fun _ : Fin 1 => z) 0))

lemma rho (z : ℂ) : density A z = -1 / (π * (1 + ‖z‖^2)^2) := by
  unfold density
  rw [curv, ← mul_div_assoc, mul_left_comm I, I_mul_I, ← ofReal_pow, div_ofReal_re]
  simp only [mul_neg_one, neg_re, re_ofNat, den_norm]
  have hp := Real.pi_pos
  field_simp

lemma overlap (z : ℂ) (hz : z ≠ 0) :
    density A z⁻¹ * (‖z‖ ^ 2)⁻¹ ^ 2 = density A z := by
  rw [rho, rho, norm_inv, inv_pow]
  have hn := norm_pos_iff.mpr hz
  have hp := Real.pi_pos
  field_simp
  ring

lemma radial : (∫ r in Set.Ioi (0 : ℝ), 2*r / (1+r^2)^2) = 1 := by
  have ht : Tendsto (fun x : ℝ => 1 + x^2) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun x : ℝ => -(1+x^2)⁻¹)
    (l := 0)]
  · norm_num
  · intro x _
    have h := ((((hasDerivAt_id' x).pow 2).const_add 1).inv (by change 1 + x^2 ≠ 0; positivity)).neg
    simpa [neg_div] using! h
  · intro x hx
    have : 0 < x := hx
    positivity
  · simpa using ht.inv_tendsto_atTop.neg

lemma plane_integral : (∫ z : ℂ, density A z) = -1 := by
  calc
    _ = (∫ r in Set.Ioi (0:ℝ), 2*r / (1+r^2)^2) *
        ∫ _ in Set.Ioo (-π) π, (-1 : ℝ) / (2 * π) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target,
        ← setIntegral_prod_mul, Measure.volume_eq_prod]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun x _ => ?_
      rw [smul_eq_mul, rho, Complex.norm_polarCoord_symm, sq_abs]
      have hp := Real.pi_pos
      field_simp
    _ = -1 := by
      rw [radial, one_mul, setIntegral_const, Real.volume_real_Ioo_of_le
        (by linarith [Real.pi_pos] : -π ≤ π), smul_eq_mul, sub_neg_eq_add, ← two_mul]
      have hp := Real.pi_pos
      field_simp

lemma dual_density : density dual = fun z => -density A z := by
  funext z
  simp only [density, dual_curv, mul_neg, neg_re, neg_div]

theorem computeIntegral : computation := by
  refine ⟨smoothU, contDiff_id.mul smoothU, norm_frame, coeff, polarA,
    fun z => ⟨curv z, dual_curv z⟩, overlap, radial, fun G => ⟨spans G, rest G, ?_, ?_⟩⟩
  · simp [integralCP, rest, plane_integral]
  · simp [integralCP, rest, dual_density, integral_neg, plane_integral]


/-- The pieces used for integration exhaust the projective line. -/
lemma chart_range (G : Atlas) (i : Fin 2) :
    Set.range (point G i) = (G.chart i).source := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact (G.chart i).map_target (by rw [G.target]; exact Set.mem_univ _)
  · intro hp
    let v := G.coords.symm (G.chart i p).val
    refine ⟨v 0, ?_⟩
    have he : (fun _ : Fin 1 => v 0) = v := by
      funext j
      rw [Subsingleton.elim j 0]
    unfold point
    rw [he]
    exact (congrArg (G.chart i).symm (show ⟨G.coords v, Set.mem_univ _⟩ = G.chart i p from
      Subtype.ext (G.coords.apply_symm_apply _))).trans ((G.chart i).left_inv hp)

lemma complement (G : Atlas) : (Set.range (point G 0))ᶜ = {point G 1 0} := by
  rw [chart_range]
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := G.covers p
    fin_cases i
    · exact False.elim (hp hi)
    · change p ∈ (G.chart 1).source at hi
      rw [← chart_range] at hi
      obtain ⟨z, rfl⟩ := hi
      have hz : z ∈ remainder G := hp
      rw [rest, Set.mem_singleton_iff] at hz
      rw [hz]
      exact Set.mem_singleton _
  · rintro (rfl : p = point G 1 0)
    show (0 : ℂ) ∈ remainder G
    rw [rest]
    exact Set.mem_singleton _

lemma inversion (G : Atlas) (z : ℂ) (hz : z ≠ 0) :
    point G 0 z = point G 1 z⁻¹ := by
  rw [point_eq, point_eq, line_eq]
  refine ⟨Units.mk0 z hz, ?_⟩
  funext j
  fin_cases j
  · change z * z⁻¹ = 1
    exact mul_inv_cancel₀ hz
  · change z * 1 = z
    exact mul_one _
end JointTopology.Bundles.LineIntegral
