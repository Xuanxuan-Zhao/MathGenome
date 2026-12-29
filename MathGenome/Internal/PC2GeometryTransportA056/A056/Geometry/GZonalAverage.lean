import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GZonalAverage
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GHarmonicBasis
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSphereSlices
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRotationDerivatives
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open MeasureTheory Polynomial
open scoped InnerProductSpace
namespace A056.Geometry.GZonalAverage
open GZonalAverageSpec
local notation "T" => Polynomial.X (R := ℝ)

/-- Differentiation sends the ODE parameters (a,b) to (a+2,b-a). At t = 1 the
second derivative drops out, so a zero there propagates to the derivative. -/
private lemma ode_aux (P : ℝ[X]) (a b : ℝ) (ha : 0 < a)
    (h : (1 - T^2) * derivative (derivative P) - C a * T * derivative P + C b * P = 0) :
    (P.eval 1 = 0 → P = 0) ∧
    (P ≠ 0 → b = (P.natDegree : ℝ) * (P.natDegree + a - 1)) := by
  by_cases hd : derivative P = 0
  · have e := eq_C_of_derivative_eq_zero hd
    simp only [hd, map_zero, mul_zero, sub_zero, zero_add] at h
    constructor
    · intro hp
      rw [e, eval_C] at hp
      exact e.trans (by rw [hp, map_zero])
    · intro hp
      have hb := (mul_eq_zero.mp h).resolve_right hp
      rw [derivative_eq_zero.mp hd]
      simpa using hb
  have h' : (1 - T^2) * derivative (derivative P.derivative) -
      C (a+2) * T * derivative P.derivative + C (b-a) * P.derivative = 0 := by
    have e := congrArg (derivative (R := ℝ)) h
    simp only [pow_two, map_add, map_sub, derivative_mul, derivative_X, derivative_C,
      derivative_one, map_zero] at e
    rw [map_add, map_ofNat, map_sub]
    linear_combination e
  have ih := ode_aux P.derivative (a+2) (b-a) (by positivity) h'
  constructor
  · intro hp
    have e := congrArg (eval 1) h
    simp [hp] at e
    exact (hd (ih.1 (by grind))).elim
  · intro _
    have e := ih.2 hd
    have hpos := Nat.pos_of_ne_zero (derivative_ne_zero.mp hd)
    rw [natDegree_derivative, Nat.cast_sub hpos, Nat.cast_one] at e
    linarith
termination_by P.natDegree
decreasing_by exact natDegree_derivative_lt (derivative_ne_zero.mp hd)

variable {n l : ℕ}

theorem unique (hn : 2 ≤ n) {Z P : ℝ[X]} (hz : Solves n l Z) (he : Z.eval 1 = 1)
    (hp : Solves n l P) : P = C (P.eval 1) * Z := by
  apply sub_eq_zero.mp
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  apply (ode_aux _ ((n : ℝ)-1) ((l : ℝ)*(l+n-2)) (by linarith) ?_).1
  · simp [he]
  · unfold Solves at hp hz
    simp only [map_sub, derivative_mul, derivative_C, zero_mul, zero_add] at hp hz ⊢
    linear_combination hp - C (P.eval 1) * hz

theorem degree (hn : 2 ≤ n) {P : ℝ[X]} (hp : Solves n l P) (hne : P ≠ 0) :
    P.natDegree = l := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h := (ode_aux P ((n : ℝ)-1) ((l : ℝ)*(l+n-2)) (by linarith) hp).2 hne
  rcases lt_trichotomy (P.natDegree : ℝ) l with hlt|he|hgt
  · nlinarith [Nat.cast_nonneg (α := ℝ) P.natDegree]
  · exact_mod_cast he
  · nlinarith [Nat.cast_nonneg (α := ℝ) l]

open Module
abbrev U (u : UnitSphere n) := (ℝ ∙ u.val)ᗮ

lemma transverse_dim (hn : 2 ≤ n) (u : UnitSphere n) :
    finrank ℝ ↥(U u) = n - 1 := by
  let : Fact (finrank ℝ (E n) = n - 1 + 1) :=
    ⟨by simp [E, Nat.sub_add_cancel (show 1 ≤ n by omega)]⟩
  exact Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))

theorem equator (hn : 2 ≤ n) (k : ℕ) (u : UnitSphere n)
    (w : ↥(U u)) (hw : ‖w‖ = 1) :
    (∫ ξ, (Complex.I * (⟪(ξ.val : E n), (w : E n)⟫_ℝ : ℂ))^(2*k)
        ∂(volume : Measure ↥(U u)).toSphere) /
          ((volume : Measure ↥(U u)).toSphere.real Set.univ : ℂ) =
      Complex.ofReal ((-1 : ℝ)^k * ∏ j ∈ Finset.range k,
        (2*(j : ℝ)+1) / (n + 2*(j : ℝ) - 1)) := by
  have h := GSphereSlices.moment (n-1) (transverse_dim hn u) (by omega) w hw k
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h
  simp_rw [show ∀ j : ℕ, (n : ℝ)-1+2*j = n+2*j-1 by intro; ring] at h
  rw [← h, Complex.ofReal_mul, Complex.ofReal_div, ← mul_div_assoc]
  congr 1
  rw [← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [mul_pow, pow_mul, Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, real_inner_comm]
  rfl

def avg (u : UnitSphere n) (Y : UnitSphere n → ℝ) (v : UnitSphere n) :=
  ∫ g, Y (rotateSphere v g) ∂stabilizerLaw (ℝ ∙ u.val)

lemma harmonic_cont {Y : UnitSphere n → ℝ} (hy : Y ∈ sphericalHarmonics n l) :
    Continuous Y := by
  obtain ⟨P,h1,h2,h⟩ := (mem_sphericalHarmonics_iff Y).mp hy
  rw [← funext h]
  clear h h1 h2
  induction P using MvPolynomial.induction_on with
  | C a => simp; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp continuous_subtype_val)

/-- Integrate in finite-dimensional coordinates on the harmonic space. Each
point evaluation is linear in these coordinates and commutes with integration. -/
lemma avg_mem (hn : 2 ≤ n) (u : UnitSphere n) {Y : UnitSphere n → ℝ}
    (hy : Y ∈ sphericalHarmonics n l) : avg u Y ∈ sphericalHarmonics n l := by
  let H := sphericalHarmonics n l
  let : FiniteDimensional ℝ H := (GHarmonicBasis.dimension hn l).1
  let e := (Module.finBasis ℝ H).equivFun
  let f : O n → H := fun g => ⟨_, GHarmonicBasis.orthogonal hn hy g⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_pi fun v => (harmonic_cont hy).comp (continuous_rotateSphere v)
  let μ := stabilizerLaw (ℝ ∙ u.val)
  have hc := e.toLinearMap.continuous_of_finiteDimensional.comp hf
  have hi : Integrable (e ∘ f) μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let z := ∫ g, e (f g) ∂μ
  suffices avg u Y = (e.symm z).val from this.symm ▸ (e.symm z).property
  funext v
  let D := (LinearMap.proj v : (UnitSphere n → ℝ) →ₗ[ℝ] ℝ).comp (H.subtype.comp e.symm.toLinearMap)
  let L := D.toContinuousLinearMap
  change _ = L (∫ g, (e ∘ f) g ∂μ)
  rw [← L.integral_comp_comm hi]
  unfold avg
  apply integral_congr_ae
  filter_upwards with g
  change _ = (e.symm (e (f g))).val v
  rw [e.symm_apply_apply]

lemma avg_fix (u : UnitSphere n) {Y : UnitSphere n → ℝ}
    (hy : Continuous Y) : avg u Y u = Y u := by
  let W := ℝ ∙ u.val
  unfold avg stabilizerLaw
  rw [integral_map (f := fun g => Y (rotateSphere u g)) (continuous_extendRotation W).aemeasurable
    (hy.comp (continuous_rotateSphere u)).aestronglyMeasurable]
  have h (g : Orthogonal ↥Wᗮ) : rotateSphere u (extendRotation W g) = u :=
    Subtype.ext ((stabilizer_geometry W).1 g |>.1 ⟨u.val, Submodule.mem_span_singleton_self _⟩)
  simp_rw [h]
  simp

lemma avg_inv (u : UnitSphere n) {Y : UnitSphere n → ℝ}
    (hy : Continuous Y) (v : UnitSphere n) (g : O n)
    (hg : ∀ x : ℝ ∙ u.val, g x = x) :
    avg u Y (rotateSphere v g) = avg u Y v := by
  unfold avg
  have h := ((stabilizer_geometry (ℝ ∙ u.val)).2 g hg).2.2
  conv_rhs => rw [← h, integral_map (f := fun g => Y (rotateSphere v g)) (measurable_mul_const g).aemeasurable
    (hy.comp (continuous_rotateSphere v)).aestronglyMeasurable]
  rfl

/-- Reduce the restriction to a meridian modulo s² = 1 - t². The reflection
s ↦ -s will cancel the term s B(t) in an invariant function. -/
lemma line_poly (P : MvPolynomial (Fin n) ℝ) (u w : E n) :
    ∃ A B : ℝ[X], ∀ t s : ℝ, s^2 = 1-t^2 →
      MvPolynomial.aeval (fun i => t*u i + s*w i) P = A.eval t + s*B.eval t := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,d,g⟩ := hq
    refine ⟨a+c,b+d, fun t s e => ?_⟩
    rw [map_add, h t s e, g t s e, eval_add, eval_add]; ring
  | mul_X p i hp =>
    obtain ⟨a,b,h⟩ := hp
    refine ⟨a*T*C (u i) + (1-T^2)*b*C (w i), b*T*C (u i) + a*C (w i), fun t s e => ?_⟩
    rw [map_mul, h t s e, MvPolynomial.aeval_X]
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C]
    linear_combination b.eval t * w i * e

lemma transverse_unit (hn : 2 ≤ n) (u : UnitSphere n) :
    ∃ w : ↥(U u), ‖w‖ = 1 := by
  have h := transverse_dim hn u
  have : Nontrivial ↥(U u) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ ↥(U u))
  obtain ⟨x,hx⟩ := exists_ne (0 : ↥(U u))
  exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩

lemma latitude (u : UnitSphere n) (w : ↥(U u)) (hw : ‖w‖ = 1)
    {t s : ℝ} (hs : s^2 = 1-t^2) :
    ∃ v : UnitSphere n, v.val = t • u.val + s • (w : E n) ∧ ⟪u.val,v.val⟫_ℝ = t := by
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hw' : ‖(w : E n)‖ = 1 := hw
  refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr ?_⟩, rfl, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hi]
    simp [norm_smul,hw',hs]
  · simp [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,hi]

lemma avg_poly (hn : 2 ≤ n) (u : UnitSphere n) {Y : UnitSphere n → ℝ}
    (hy : Y ∈ sphericalHarmonics n l) :
    ∃ A : ℝ[X], ∀ v : UnitSphere n, avg u Y v = A.eval ⟪u.val,v.val⟫_ℝ := by
  obtain ⟨w,hw⟩ := transverse_unit hn u
  obtain ⟨P,_,_,hP⟩ := (mem_sphericalHarmonics_iff _).mp (avg_mem hn u hy)
  obtain ⟨A,B,h⟩ := line_poly P u.val w
  refine ⟨A, fun v => ?_⟩
  let t := ⟪u.val,v.val⟫_ℝ
  have ht : |t| ≤ 1 := by simpa [t] using abs_real_inner_le_norm u.val v.val
  have H (s : ℝ) (hs : s^2 = 1-t^2) : avg u Y v = A.eval t + s * B.eval t := by
    obtain ⟨z,hz,he⟩ := latitude u w hw hs
    let g := (ℝ ∙ (v.val - z.val))ᗮ.reflection
    have hg : ∀ x : ℝ ∙ u.val, g x = x := by
      intro x
      apply Submodule.reflection_mem_subspace_eq_self
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp x.property
      rw [← ha, real_inner_smul_right, real_inner_comm, inner_sub_right, he, sub_self, mul_zero]
    have e : rotateSphere v g = z := Subtype.ext (Submodule.reflection_sub (by simp))
    rw [← avg_inv u (harmonic_cont hy) v g hg, e, ← hP z, hz]
    exact h t s hs
  have hs := Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2])
  change _ = A.eval t
  linarith [H _ hs, H (-Real.sqrt (1-t^2)) ((neg_sq _).trans hs)]

private def D (u : E n) (i j : Fin n) : E n →L[ℝ] ℝ :=
  u j • EuclideanSpace.proj i - u i • EuclideanSpace.proj j

private lemma first (u : E n) (P : ℝ[X]) (i j : Fin n) :
    rotationDerivative i j (fun v : UnitSphere n => P.eval ⟪u,v.val⟫_ℝ) =
    fun v => P.derivative.eval ⟪u,v.val⟫_ℝ * D u i j v.val := by
  funext v
  have h := (P.hasDerivAt _).comp_hasFDerivAt v.val (innerSL ℝ u).hasFDerivAt
  erw [(show GRotationDerivativesSpec.intrinsic from @GRotationDerivatives.intrinsic) _ _ _ _ _ h.differentiableAt
    (Filter.Eventually.of_forall fun _ => rfl), h.fderiv]
  simp [D, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
  first | ring1 | (left; ring)

private lemma second (u : E n) (P : ℝ[X]) (i j : Fin n) (hij : i < j) (v : UnitSphere n) :
    rotationDerivative i j (rotationDerivative i j
      (fun v : UnitSphere n => P.eval ⟪u,v.val⟫_ℝ)) v =
      P.derivative.derivative.eval ⟪u,v.val⟫_ℝ * (v.val i * u j - v.val j * u i)^2 -
        P.derivative.eval ⟪u,v.val⟫_ℝ * (v.val i * u i + v.val j * u j) := by
  rw [first]
  have h := ((P.derivative.hasDerivAt _).comp_hasFDerivAt v.val
    (innerSL ℝ u).hasFDerivAt).mul (D u i j).hasFDerivAt
  erw [(show GRotationDerivativesSpec.intrinsic from @GRotationDerivatives.intrinsic) _ _ _ _ _ h.differentiableAt
    (Filter.Eventually.of_forall fun _ => rfl), h.fderiv]
  simp [D, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
    Pi.single_apply,hij.ne,hij.ne']
  ring

private lemma triangular (f : Fin n → Fin n → ℝ) (h : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)) = ∑ i, ∑ j, f i j := by
  have ht (i : Fin n) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  simp_rw [Finset.sum_add_distrib, ht, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with e|e|e
  · simp [e, not_lt.mpr e.le]
  · subst j; simp [h]
  · simp [e, not_lt.mpr e.le]

/-- Sum the second rotation derivatives of a polynomial in the height. -/
lemma chain (u v : UnitSphere n) (P : ℝ[X]) :
    sphereLaplacian (fun z : UnitSphere n => P.eval ⟪u.val,z.val⟫_ℝ) v =
      (1-⟪u.val,v.val⟫_ℝ^2) * P.derivative.derivative.eval ⟪u.val,v.val⟫_ℝ -
      ((n:ℝ)-1)*⟪u.val,v.val⟫_ℝ * P.derivative.eval ⟪u.val,v.val⟫_ℝ := by
  let a := P.derivative.derivative.eval ⟪u.val,v.val⟫_ℝ
  let b := P.derivative.eval ⟪u.val,v.val⟫_ℝ
  let c := fun i => v.val i * u.val i
  let f := fun i j => a * (v.val i ^ 2 * u.val j ^ 2 - c i * c j) -
    b * (c i - if i = j then c i else 0)
  have hd (i) : f i i = 0 := by simp [f,c]; right; ring
  have hc : ∑ i, c i = ⟪u.val,v.val⟫_ℝ := by simp [c,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  have hs (x : UnitSphere n) : ∑ i, x.val i ^ 2 = 1 := by
    have e : ⟪x.val,x.val⟫_ℝ = 1 := by simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at e
    simpa [dotProduct,sq] using e
  trans ∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have e := Finset.mem_Ioi.mp hj
    rw [second _ _ _ _ e]
    simp [f,a,b,c,e.ne,e.ne']
    ring
  rw [triangular f hd]
  simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hs,hc]
  unfold a b
  ring

theorem avg_solution (hn : 2 ≤ n) (u : UnitSphere n) {Y : UnitSphere n → ℝ}
    (hy : Y ∈ sphericalHarmonics n l) :
    ∃ P : ℝ[X], Solves n l P ∧ P.eval 1 = Y u ∧
      ∀ v : UnitSphere n, avg u Y v = P.eval ⟪u.val,v.val⟫_ℝ := by
  obtain ⟨P,h⟩ := avg_poly hn u hy
  refine ⟨P, ?_, ?_, h⟩
  · have hm := avg_mem hn u hy
    rw [funext h] at hm
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (show (-1:ℝ) < 1 by norm_num)).mono
    intro t ht
    obtain ⟨w,hw⟩ := transverse_unit hn u
    obtain ⟨v,_,hv⟩ := latitude u w hw
      (Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [ht.1,ht.2]))
    have he := GRotationDerivatives.eigen hm v
    rw [chain, hv] at he
    simp only [Set.mem_setOf_eq, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      eval_one, eval_zero]
    linarith
  · simpa [avg_fix u (harmonic_cont hy)] using (h u).symm

section Powers
open MvPolynomial
private abbrev M (n : ℕ) := MvPolynomial (Fin n) ℝ
private def lin (x : E n) : M n := ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i

private lemma lin_hom (x : E n) : (lin x).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  rw [← MvPolynomial.smul_eq_C_mul]
  exact (homogeneousSubmodule (Fin n) ℝ 1).smul_mem (x i) (isHomogeneous_X ℝ i)

private lemma lin_d (x : E n) (i : Fin n) : pderiv i (lin x) = MvPolynomial.C (x i) := by
  simp [lin, map_sum, Pi.single_apply, mul_ite]

private lemma lin_ev (x y : E n) :
    MvPolynomial.aeval (fun i => y i) (lin x) = ⟪x,y⟫_ℝ := by
  rw [real_inner_comm]
  simp [lin,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

private lemma lin_lap (x : E n) (P : M n)
    (h : ∑ i, pderiv i (pderiv i P) = 0) :
    ∑ i, pderiv i (pderiv i (P * lin x)) =
      2 * ∑ i, pderiv i P * MvPolynomial.C (x i) := by
  simp only [pderiv_mul, map_add, lin_d, pderiv_C, mul_zero, zero_add, add_zero,
    Finset.sum_add_distrib, ← Finset.sum_mul, h,zero_mul]
  ring

private lemma dotC (x y : E n) :
    ∑ i, MvPolynomial.C (x i) * MvPolynomial.C (y i) =
      (MvPolynomial.C ⟪y,x⟫_ℝ : M n) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

/-- P and Q are the real and imaginary parts of the complex power. The two
derivative identities with R and S let the cross terms in the Laplacian cancel
by orthogonality and equality of the two lengths. -/
private lemma powers (u w : E n) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u,w⟫_ℝ = 0) (l : ℕ) :
    ∃ P Q R S : M n, P.IsHomogeneous l ∧ Q.IsHomogeneous l ∧
      (∑ i, pderiv i (pderiv i P)) = 0 ∧ (∑ i, pderiv i (pderiv i Q)) = 0 ∧
      (∀ i, pderiv i P = R * MvPolynomial.C (u i) - S * MvPolynomial.C (w i)) ∧
      (∀ i, pderiv i Q = S * MvPolynomial.C (u i) + R * MvPolynomial.C (w i)) ∧
      ∀ v : E n, Complex.ofReal (MvPolynomial.aeval (fun i => v i) P) +
        Complex.ofReal (MvPolynomial.aeval (fun i => v i) Q) * Complex.I =
        ((⟪u,v⟫_ℝ : ℂ) + Complex.I * (⟪w,v⟫_ℝ : ℂ))^l := by
  induction l with
  | zero =>
    refine ⟨1,0,0,0,?_,?_,by simp,by simp,by simp,by simp,by simp⟩
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ l ih =>
    obtain ⟨P,Q,R,S,hp,hq,lp,lq,dp,dq,e⟩ := ih
    refine ⟨P * lin u - Q * lin w, Q * lin u + P * lin w,
      P + R * lin u - S * lin w, Q + S * lin u + R * lin w,
      (hp.mul (lin_hom u)).sub (hq.mul (lin_hom w)),
      (hq.mul (lin_hom u)).add (hp.mul (lin_hom w)), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [map_sub, Finset.sum_sub_distrib, lin_lap u P lp, lin_lap w Q lq]
      simp only [dp,dq,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum,dotC,real_inner_self_eq_norm_sq,hu,hw,
        show ⟪w,u⟫_ℝ = 0 from (real_inner_comm _ _).trans huw,huw,map_zero]
      ring
    · simp only [map_add, Finset.sum_add_distrib, lin_lap u Q lq, lin_lap w P lp]
      simp only [dp,dq,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum,dotC,real_inner_self_eq_norm_sq,hu,hw,
        show ⟪w,u⟫_ℝ = 0 from (real_inner_comm _ _).trans huw,huw,map_zero]
      ring
    · intro i; rw [map_sub,pderiv_mul,pderiv_mul,lin_d,lin_d,dp,dq]; ring
    · intro i; rw [map_add,pderiv_mul,pderiv_mul,lin_d,lin_d,dp,dq]; ring
    · intro v
      rw [pow_succ, ← e]
      simp only [map_sub,map_add,map_mul,lin_ev,Complex.ofReal_add,Complex.ofReal_sub,
        Complex.ofReal_mul]
      linear_combination -Complex.ofReal (MvPolynomial.aeval (fun i => v i) Q) *
        Complex.ofReal ⟪w,v⟫_ℝ * Complex.I_sq
end Powers

section Orbit
open Set
open scoped Pointwise ENNReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

private abbrev Sph (H : Type) [NormedAddCommGroup H] := Metric.sphere (0 : H) 1
private def act (g : Orthogonal H) (x : Sph H) : Sph H := ⟨g x.val, by simp [Sph]⟩

/-- Moving a rotation from the argument to the transverse vector in the inner
product introduces its inverse. Right Haar invariance gives the uniform law. -/
private lemma inv_law (x : Sph H) :
    (orthogonalHaar H).map (fun g => act g⁻¹ x) =
      ((volume : Measure H).toSphere univ)⁻¹ • (volume : Measure H).toSphere := by
  let μ := (volume : Measure H).toSphere
  have ca (g : Orthogonal H) : Measurable (act g) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  have cb : Measurable (fun g : Orthogonal H => act g⁻¹ x) :=
    (((continuous_orthogonal_operator H).comp continuous_inv).clm_apply
      (continuous_const (y := x.val))).subtype_mk _ |>.measurable
  have uniq : ∀ ν : Measure (Sph H), IsProbabilityMeasure ν → (∀ g, ν.map (act g) = ν) →
      ν = (orthogonalHaar H).map (fun g => act g x) := (unit_orbit H x).2.2.2.2
  trans (orthogonalHaar H).map (fun g => act g x)
  · apply uniq
    · exact (Measure.isProbabilityMeasure_map_iff cb.aemeasurable).mpr inferInstance
    intro g
    rw [Measure.map_map (ca g) cb]
    have e : act g ∘ (fun k : Orthogonal H => act k⁻¹ x) =
        (fun k : Orthogonal H => act k⁻¹ x) ∘ (· * g⁻¹) := by
      funext k
      simp only [Function.comp_apply,mul_inv_rev,inv_inv]
      rfl
    rw [e, ← Measure.map_map cb (measurable_mul_const _), ((haar_geometry H).2.2 g⁻¹).2]
  symm
  apply uniq
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (fun h => (volume : Measure H).toSphere_ne_zero
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top μ _)
  intro g
  rw [Measure.map_smul _ (ca g).aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply (ca g) hs, Measure.toSphere_apply' _ (ca g hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  rw [← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext y
  constructor
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨act g z, hz, rfl⟩, (map_smul g r z.val).symm⟩
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, he⟩
    refine ⟨r, hr, _, ⟨act g.symm z, ?_, rfl⟩, ?_⟩
    · change act g (act g.symm z) ∈ s
      simpa [act] using hz
    · apply g.injective
      simpa [act] using he
end Orbit

private def wave (l : ℕ) (u : UnitSphere n) (w : ↥(U u)) (v : UnitSphere n) : ℂ :=
  ((⟪u.val,v.val⟫_ℝ : ℂ) + Complex.I * (⟪(w : E n),v.val⟫_ℝ : ℂ))^l

private lemma wave_mem (l : ℕ) (u : UnitSphere n) (w : ↥(U u)) (hw : ‖w‖ = 1) :
    (fun v => (wave l u w v).re) ∈ sphericalHarmonics n l ∧
    (fun v => (wave l u w v).im) ∈ sphericalHarmonics n l ∧ wave l u w u = 1 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  obtain ⟨P,Q,_,_,hp,hq,lp,lq,_,_,e⟩ := powers u.val w (by simp) hw h l
  refine ⟨(mem_sphericalHarmonics_iff _).mpr ⟨P,hp,lp,fun v => ?_⟩,
    (mem_sphericalHarmonics_iff _).mpr ⟨Q,hq,lq,fun v => ?_⟩,?_⟩
  · simp [wave, ← e]
  · simp [wave, ← e]
  · simp [wave, show ⟪(w : E n),u.val⟫_ℝ = 0 from (real_inner_comm _ _).trans h]

private lemma orbit_integral (hn : 2 ≤ n) (l : ℕ) (u v : UnitSphere n) (x : Sph ↥(U u)) :
    (∫ ξ : Sph ↥(U u), wave l u ξ.val v ∂(volume : Measure ↥(U u)).toSphere) /
      ((volume : Measure ↥(U u)).toSphere.real Set.univ : ℂ) =
      ∫ g, wave l u x.val (rotateSphere v g) ∂stabilizerLaw (ℝ ∙ u.val) := by
  have hd := transverse_dim hn u
  have : Nontrivial ↥(U u) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ ↥(U u))
  let W := ℝ ∙ u.val
  let F := fun ξ : Sph ↥(U u) => wave l u ξ.val v
  have hc : Continuous F := by unfold F wave; fun_prop
  have hG : Continuous (fun z => wave l u x.val z) := by unfold wave; fun_prop
  have cb : Measurable (fun g : Orthogonal ↥(U u) => act g⁻¹ x) :=
    (((continuous_orthogonal_operator ↥(U u)).comp continuous_inv).clm_apply
      (continuous_const (y := x.val))).subtype_mk _ |>.measurable
  trans ∫ ξ, F ξ ∂(orthogonalHaar ↥(U u)).map (fun g => act g⁻¹ x)
  · rw [inv_law, integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul,
      Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    rfl
  unfold stabilizerLaw
  rw [integral_map cb.aemeasurable hc.aestronglyMeasurable,
    integral_map (f := fun g => wave l u x.val (rotateSphere v g))
      (continuous_extendRotation W).aemeasurable
      (hG.comp (continuous_rotateSphere v)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with g
  have a : extendRotation W g u.val = u.val :=
    (stabilizer_geometry W).1 g |>.1 ⟨_,Submodule.mem_span_singleton_self _⟩
  have b : extendRotation W g ((g⁻¹ x.val : ↥(U u)) : E n) = x.val := by
    rw [((stabilizer_geometry W).1 g).2]
    exact congrArg Subtype.val (g.apply_symm_apply x.val)
  change ((⟪u.val,v.val⟫_ℝ : ℂ) + Complex.I *
    (⟪((g⁻¹ x.val : ↥(U u)) : E n),v.val⟫_ℝ : ℂ))^l = _
  rw [← (extendRotation W g).inner_map_map u.val v.val,
    ← (extendRotation W g).inner_map_map ((g⁻¹ x.val : ↥(U u)) : E n) v.val, a,b]
  rfl

lemma average_formula (hn : 2 ≤ n) {Z : ℝ[X]} (hz : Solves n l Z) (he : Z.eval 1 = 1)
    (u : UnitSphere n) {Y : UnitSphere n → ℝ} (hy : Y ∈ sphericalHarmonics n l)
    (v : UnitSphere n) : avg u Y v = Y u * Z.eval ⟪u.val,v.val⟫_ℝ := by
  obtain ⟨P,hp,h1,h⟩ := avg_solution hn u hy
  rw [h, unique hn hz he hp, eval_mul, eval_C, h1]

lemma mean_formula (hn : 2 ≤ n) {Z : ℝ[X]} (hz : Solves n l Z) (he : Z.eval 1 = 1)
    (u v : UnitSphere n) :
    (∫ ξ : Sph ↥(U u), wave l u ξ.val v ∂(volume : Measure ↥(U u)).toSphere) /
      ((volume : Measure ↥(U u)).toSphere.real Set.univ : ℂ) =
        Complex.ofReal (Z.eval ⟪u.val,v.val⟫_ℝ) := by
  obtain ⟨w,hw⟩ := transverse_unit hn u
  obtain ⟨hr,hi,hu⟩ := wave_mem l u w hw
  rw [orbit_integral hn l u v ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩]
  have hG : Continuous (fun z => wave l u w z) := by unfold wave; fun_prop
  have hint : Integrable (fun g => wave l u w (rotateSphere v g))
      (stabilizerLaw (ℝ ∙ u.val)) :=
    (hG.comp (continuous_rotateSphere v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_re_add_im hint).symm.trans ?_
  change Complex.ofReal (avg u (fun z => (wave l u w z).re) v) +
    Complex.ofReal (avg u (fun z => (wave l u w z).im) v) * Complex.I = _
  rw [average_formula hn hz he u hr v, average_formula hn hz he u hi v, hu]
  simp

/-- The normalized polynomial is independent of both the pole and the harmonic.
The last identity uses zero-based indexing in the product of coordinate moments. -/
theorem zonal : GZonalAverageSpec.zonal := by
  intro n hn l
  letI : NeZero n := ⟨by omega⟩
  let u : UnitSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨w,hw⟩ := transverse_unit hn u
  obtain ⟨hr,_,hu⟩ := wave_mem l u w hw
  obtain ⟨Z,hz,he,_⟩ := avg_solution hn u hr
  rw [hu,Complex.one_re] at he
  have hne : Z ≠ 0 := by intro h; simp [h] at he
  refine ⟨Z,(degree hn hz hne).le,he,hz, fun _ hp => unique hn hz he hp,
    fun a _ hy => average_formula hn hz he a hy, mean_formula hn hz he, ?_⟩
  intro k hk
  subst l
  let v : UnitSphere n := ⟨w.val, mem_sphere_zero_iff_norm.mpr hw⟩
  have h := mean_formula hn hz he u v
  have h0 : ⟪u.val,v.val⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  simp only [wave,h0,Complex.ofReal_zero,zero_add] at h
  exact Complex.ofReal_injective (h.symm.trans (equator hn k u w hw))

end A056.Geometry.GZonalAverage
