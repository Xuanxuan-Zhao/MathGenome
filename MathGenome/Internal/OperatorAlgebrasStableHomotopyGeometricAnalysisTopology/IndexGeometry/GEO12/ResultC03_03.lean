import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Leading
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Recursion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Gaussian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
namespace IndexGeometry.GEO12.Heat.Radial
open Geometry Sobolev
open C0303 (normal_mem normal_tube jac_pos frameMap normalMap normalMap_source
  normalJac normalD chart_normal_deriv jac_real rho_smooth radius_frame_sq
  chart_orthonormal_frame radialOp)
open C0303.Bounds (radius_continuous radius_smul covD_zero_on size_zero size_scale size_nonneg
  fiberCore frameVec frameVec_smooth frame_sum pair_expansion section_scale section_sum
  tube_open radius_sq_smooth cut local_scale)
open C0303.Gaussian (secondTerm covD_add)

theorem cutoff_exists {r : ℝ} (hr : 0 < r) : ∃ χ, cutoff r χ := by
  let f : ContDiffBump (0 : ℝ) := ⟨r/4, r/2, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, f.eventuallyEq_one, ?_⟩
  rw [f.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  exact lt_of_le_of_lt ((le_abs_self x).trans hx) (show r/2 < r by linarith)

/-- A uniform constant valid on the whole annulus, for arbitrary
orders of the singular prefactor and of the desired remainder. -/
theorem annulus_decay {a : ℝ} (ha : 0 < a) (m p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t r : ℝ, 0 < t → a ≤ r →
      Real.exp (-(r^2) / (4*t)) / t^p ≤ C * t^m := by
  let k := m + p + 1
  let b : ℝ := 4 * k / a^2
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b^(m+p), by positivity, fun t r ht hr => ?_⟩
  let z := r^2 / (4*t)
  have hz : 0 ≤ z := by unfold z; positivity
  have h : (b*t)⁻¹ ≤ Real.exp (z/k) := by
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    unfold b z
    field_simp
    nlinarith
  have hpow := pow_le_pow_left₀ (by positivity) h (m+p)
  rw [inv_pow, ← Real.exp_nat_mul] at hpow
  have hh : ((b*t)^(m+p))⁻¹ ≤ Real.exp z := by
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    rw [← mul_div_assoc, div_le_iff₀ hk]
    unfold k
    push_cast
    nlinarith
  rw [neg_div, Real.exp_neg, div_le_iff₀ (by positivity : 0 < t^p)]
  rw [mul_assoc, ← pow_add, ← mul_pow]
  simpa only [inv_inv] using (inv_le_inv₀ (Real.exp_pos z) (by positivity : 0 < ((b*t)^(m+p))⁻¹)).mpr hh

theorem transport_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (t : ℂ) (ht : t ≠ 0) (B D : ℕ → V) (h₀ : B 0 = 0)
    (m : ℕ) (h : ∀ j < m, B (j+1) = -D j) :
    (∑ j ∈ Finset.range (m+1), t^j • (t⁻¹ • B j + D j)) = t^m • D m := by
  induction m with
  | zero => simp [h₀]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => h j (by omega)), h m (by omega), smul_add, smul_neg, smul_neg,
      smul_smul, pow_succ, mul_inv_cancel_right₀ ht, ← add_assoc, add_neg_cancel, zero_add]

def gaussian (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(n:ℝ)/2) * Real.exp (-(∑ i, w i ^ 2)/4)

theorem gaussian_mass (n : ℕ) : ∫ w, gaussian n w = 1 := by
  have eq (w : Fin n → ℝ) : Real.exp (-(∑ i, w i ^ 2)/4) =
      ∏ i, Real.exp (-(1/4) * w i ^ 2) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  simp only [gaussian, eq]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_pow
    (fun x : ℝ => Real.exp (-(1/4) * x ^ 2)), integral_gaussian, Fintype.card_fin,
    show Real.pi / (1/4) = 4 * Real.pi by ring, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity),
    show -(n:ℝ)/2 + 1/2 * n = 0 by ring, Real.rpow_zero]

theorem gaussian_integrable (n : ℕ) : Integrable (gaussian n) := by
  by_contra h
  exact one_ne_zero ((gaussian_mass n).symm.trans (integral_undef h))

section Time

def weight (n j : ℕ) (c r t : ℝ) :=
  c * (4 * Real.pi * t) ^ (-(n:ℝ)/2) * Real.exp (-(r^2)/(4*t)) * t^j

def weightSlope (n j : ℕ) (c r t : ℝ) :=
  weight n j c r t * (((j:ℝ) - n/2)/t + r^2/(4*t^2))

theorem weight_deriv (n j : ℕ) (c r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weight n j c r) (weightSlope n j c r t) t := by
  have hp : 0 < 4 * Real.pi * t := by positivity
  have h₁ := ((hasDerivAt_id' t).const_mul (4 * Real.pi)).rpow_const
    (p := -(n:ℝ)/2) (Or.inl hp.ne')
  have h₂ := ((hasDerivAt_const t (-(r^2))).div
    ((hasDerivAt_id' t).const_mul 4) (by change 4*t ≠ 0; positivity)).exp
  have h₃ : HasDerivAt (fun s : ℝ => s^j) (t^j * j/t) t := by
    convert hasDerivAt_pow j t using 1
    cases j with
    | zero => simp
    | succ j => rw [pow_succ, Nat.succ_sub_one]; field_simp
  convert (((h₁.const_mul c).mul h₂).mul h₃) using 1
  · rfl
  simp only [Pi.div_apply, Pi.mul_apply, mul_one]
  unfold weightSlope weight
  rw [Real.rpow_sub_one hp.ne']
  field_simp
  ring

variable {M : Manifold} {E : SmoothBundle M ℂ}
  (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀)
  (χ : ℝ → ℝ) (m : ℕ) (u : ℕ → Coeff E)

open scoped Classical in
def timeDerivative : Kernel E := fun t x y =>
  if tube A N x y then
    let r := radius A.g y ((N.e y).symm x)
    ∑ j ∈ Finset.range (m+1), (weightSlope M.dim j (χ r) r t : ℂ) • u j x y
  else 0

theorem kernel_sum {x y : M} (h : tube A N x y) (t : ℝ) :
    kernel A N χ m u t x y =
      let r := radius A.g y ((N.e y).symm x)
      ∑ j ∈ Finset.range (m+1), (weight M.dim j (χ r) r t : ℂ) • u j x y := by
  simp only [kernel, ite_eq_left h, Finset.smul_sum, smul_smul, weight,
    Complex.ofReal_mul, Complex.ofReal_pow]

theorem kernel_deriv {t : ℝ} (ht : 0 < t) (x y : M) (w : E.fiber y) (i : Fin E.rank) :
    HasDerivAt (fun s => E.coord x x (kernel A N χ m u s x y w) i)
      (E.coord x x (timeDerivative A N χ m u t x y w) i) t := by
  by_cases h : tube A N x y
  · simp only [kernel_sum A N χ m u h, timeDerivative, ite_eq_left h, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply HasDerivAt.fun_sum
    intro j _
    exact (weight_deriv M.dim j _ _ ht).ofReal_comp.mul_const _
  · simp only [kernel, timeDerivative, ite_eq_right h, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    exact hasDerivAt_const _ _
end Time

section Support
variable {M : Manifold} {E : SmoothBundle M ℂ}
  (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀)

theorem radius_proper (g : RiemannianMetric M) (y : M) {r : ℝ} (hr : 0 < r) :
    IsCompact {v : X M | radius g y v ≤ r} := by
  have hlo : ∃ c : ℝ, 0 < c ∧ ∀ v : X M, ‖v‖ = 1 → c ≤ radius g y v := by
    by_cases h : (Metric.sphere (0 : X M) 1).Nonempty
    · obtain ⟨v,hv,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn h
        (radius_continuous g y).continuousOn
      refine ⟨_, Real.sqrt_pos.mpr (g.positive y v ?_), fun w hw => hmin (by simpa using hw)⟩
      intro he
      change v = 0 at he
      simp [he] at hv
    · exact ⟨1,one_pos,fun v hv => (h ⟨v,by simpa using hv⟩).elim⟩
  obtain ⟨c,hc,h⟩ := hlo
  refine (isCompact_closedBall (0 : X M) (r/c)).of_isClosed_subset
    (isClosed_le (radius_continuous g y) continuous_const) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases he : v = 0
  · rw [he,norm_zero]; positivity
  have hn := norm_pos_iff.mpr he
  have hb := h (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  rw [radius_smul, abs_of_pos (by positivity), inv_mul_eq_div, le_div_iff₀ hn] at hb
  rw [le_div_iff₀ hc,mul_comm]
  exact hb.trans hv

theorem L_zero_on {U : Set M} (ho : IsOpen U) {s : Field E}
    (hs : ∀ z ∈ U, s z = 0) {x : M} (hx : x ∈ U) : L A s x = 0 := by
  have h (X : TangentField M) (v : Tangent M x) :
      covD A.D (bundleNabla A.D X s) x v = 0 :=
    covD_zero_on A ho (fun _ hz => covD_zero_on A ho hs hz _) hx _
  simp [L,roughLaplacian,h,covD_zero_on A ho hs hx,hs x hx]


variable {χ : ℝ → ℝ} (m : ℕ) (u : ℕ → Coeff E)

theorem support_compact (hχ : cutoff r₀ χ) (y : M) :
    IsCompact ((N.e y) '' (radius A.g y ⁻¹' tsupport χ)) := by
  have hc : IsCompact (radius A.g y ⁻¹' tsupport χ) :=
    (radius_proper A.g y N.pos).of_isClosed_subset
      ((isClosed_tsupport χ).preimage (radius_continuous A.g y))
      fun v h => show radius A.g y v ≤ r₀ from le_of_lt (hχ.2.2 h)
  exact hc.image_of_continuousOn ((N.e y).continuousOn.mono
    fun _ h => normal_mem N (hχ.2.2 h))

theorem kernel_zero_off_support (t : ℝ) (x y : M)
    (hx : x ∉ (N.e y) '' (radius A.g y ⁻¹' tsupport χ)) :
    kernel A N χ m u t x y = 0 := by
  by_cases h : tube A N x y
  · have hz : χ (radius A.g y ((N.e y).symm x)) = 0 := by
      by_contra hn
      exact hx ⟨_,subset_tsupport χ hn, (N.e y).right_inv h.1⟩
    simp [kernel,h,hz]
  · simp [kernel,h]

theorem L_zero_off_support (hχ : cutoff r₀ χ) (t : ℝ) (x y : M)
    (hx : x ∉ (N.e y) '' (radius A.g y ⁻¹' tsupport χ)) (w : E.fiber y) :
    L A (fun z => kernel A N χ m u t z y w) x = 0 := by
  apply L_zero_on A (support_compact A N hχ y).isClosed.isOpen_compl _ hx
  intro z hz
  rw [kernel_zero_off_support A N m u t z y hz,LinearMap.zero_apply]

theorem L_zero_off_tube (hχ : cutoff r₀ χ) (t : ℝ) (x y : M)
    (hx : ¬tube A N x y) (w : E.fiber y) :
    L A (fun z => kernel A N χ m u t z y w) x = 0 := by
  apply L_zero_off_support A N m u hχ
  rintro ⟨v,hv,rfl⟩
  exact hx (normal_tube N (hχ.2.2 hv))

theorem residual_of_tube (hχ : cutoff r₀ χ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x y, tube A N x y → ∀ w : E.fiber y,
      size A x (timeDerivative A N χ m u t x y w +
        L A (fun z => kernel A N χ m u t z y w) x) ≤
        C * t ^ ((m:ℝ) - (M.dim:ℝ)/2) * size A y w) :
    residual A m (kernel A N χ m u) := by
  refine ⟨C,hC,fun t ht x y w => ⟨_,kernel_deriv A N χ m u ht.1 x y w,?_⟩⟩
  by_cases h : tube A N x y
  · exact hb t ht x y h w
  rw [L_zero_off_tube A N m u hχ t x y h w,add_zero]
  simp only [timeDerivative, ite_eq_right h, LinearMap.zero_apply,size_zero]
  have ht' := ht.1
  unfold size
  positivity

end Support

section Estimate
variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)

theorem size_add_le (x : M) (v w : E.fiber x) :
    size A x (v+w) ≤ size A x v + size A x w :=
  by
    let : Norm (E.fiber x) := ⟨size A x⟩
    exact (InnerProductSpace.Core.toSeminormedSpaceCore (fiberCore A x)).norm_triangle v w

theorem weight_bound (m n : ℕ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    weight n m 1 r t ≤ (4 * Real.pi) ^ (-(n:ℝ)/2) * t ^ ((m:ℝ) - n/2) := by
  have he : Real.exp (-(r^2)/(4*t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  unfold weight
  rw [one_mul, Real.mul_rpow (by positivity) ht.le, sub_eq_add_neg, ← neg_div,
    Real.rpow_add ht, Real.rpow_natCast]
  calc
    _ ≤ (4 * Real.pi) ^ (-(n:ℝ)/2) * t ^ (-(n:ℝ)/2) * 1 * t^m := by gcongr
    _ = _ := by ring

theorem cutoff_weight_bound {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t r : ℝ, 0 < t → a ≤ r →
      weight n 0 1 r t / t ≤ C * t ^ ((m:ℝ) - n/2) := by
  obtain ⟨D,hD,h⟩ := annulus_decay ha m 1
  refine ⟨(4 * Real.pi) ^ (-(n:ℝ)/2) * D, by positivity, fun t r ht hr => ?_⟩
  have hh := h t r ht hr
  rw [pow_one] at hh
  unfold weight
  rw [one_mul, pow_zero, mul_one, Real.mul_rpow (by positivity) ht.le,
    mul_div_assoc, sub_eq_add_neg, ← neg_div, Real.rpow_add ht, Real.rpow_natCast]
  calc
    _ ≤ (4 * Real.pi) ^ (-(n:ℝ)/2) * t ^ (-(n:ℝ)/2) * (D * t^m) := by gcongr
    _ = _ := by ring

/-- The first term is the last spatial derivative after telescoping.
The second collects the cutoff commutator, with one inverse power of time. -/
theorem residual_of_expansion {r₀ : ℝ} (N : Normal A.g r₀) {χ : ℝ → ℝ}
    (hχ : cutoff r₀ χ) (m : ℕ) (u : ℕ → Coeff E)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hexp : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x y, tube A N x y → ∀ w : E.fiber y,
      let r := radius A.g y ((N.e y).symm x)
      ∃ b q : E.fiber x, size A x b ≤ B * size A y w ∧
        size A x q ≤ B * size A y w ∧ (r < a → q = 0) ∧
        timeDerivative A N χ m u t x y w + L A (fun z => kernel A N χ m u t z y w) x =
          (weight M.dim m 1 r t : ℂ) • b + ((weight M.dim 0 1 r t / t : ℝ) : ℂ) • q) :
    residual A m (kernel A N χ m u) := by
  obtain ⟨C,hC,hc⟩ := cutoff_weight_bound ha m M.dim
  let K := (4 * Real.pi) ^ (-(M.dim:ℝ)/2)
  have hK : 0 < K := by unfold K; positivity
  apply residual_of_tube A N m u hχ (C := (K+C)*B) (by positivity)
  intro t ht x y hxy w
  have ht' := ht.1
  let r := radius A.g y ((N.e y).symm x)
  let T := t ^ ((m:ℝ) - M.dim/2)
  have hT : 0 < T := by unfold T; positivity
  have hw := size_nonneg A y w
  obtain ⟨b,q,hb,hq,hz,he⟩ := hexp t ht x y hxy w
  rw [he]
  apply (size_add_le A x _ _).trans
  rw [size_scale A x b (by unfold weight; positivity),
      size_scale A x q (by unfold weight; positivity)]
  have heq : (K+C)*B*T*size A y w =
      K*T*(B*size A y w) + C*T*(B*size A y w) := by ring
  rw [heq]
  apply add_le_add
  · exact mul_le_mul (weight_bound m M.dim ht' r) hb (size_nonneg A x b) (mul_pos hK hT).le
  · rcases lt_or_ge r a with hr | hr
    · rw [hz hr,size_zero,mul_zero]; positivity
    exact mul_le_mul (hc t r ht' hr) hq (size_nonneg A x q) (mul_pos hC hT).le

end Estimate

section Initial
variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
local instance measurableBase (M : Manifold) : MeasurableSpace M := borel M

def integrateField (μ : Volume A.g) (H : Kernel E) (f : Field E) (t : ℝ) : Field E :=
  fun x => (E.coord x x).symm (∫ y, E.coord x x (H t x y (f y)) ∂μ.ν.μ)

theorem integrateField_acts (μ : Volume A.g) (H : Kernel E) (f : Field E) (t : ℝ)
    (hi : ∀ x, Integrable (fun y => E.coord x x (H t x y (f y))) μ.ν.μ) :
    Acts A μ H t f (integrateField A μ H f t) := by
  intro x l
  let L := (l.comp (E.coord x x).symm.toLinearMap).toContinuousLinearMap
  have he (v : E.fiber x) : L (E.coord x x v) = l v := by
    change l ((E.coord x x).symm (E.coord x x v)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hint := L.integrable_comp (hi x)
  have heq := L.integral_comp_comm (hi x)
  simp only [he] at hint heq
  exact ⟨hint,heq.symm⟩

theorem coord_action (μ : Volume A.g) (H : Kernel E) (f g : Field E) (t : ℝ)
    (ha : Acts A μ H t f g) (a x : M) :
    E.coord a x (g x) = ∫ y, E.coord a x (H t x y (f y)) ∂μ.ν.μ := by
  have h (i : Fin E.rank) := ha x ((LinearMap.proj i).comp (E.coord a x).toLinearMap)
  ext i
  rw [eval_integral (f := fun y => E.coord a x (H t x y (f y))) (fun j => (h j).1)]
  exact (h i).2

theorem size_tendsto {ι : Type*} {l : Filter ι} {p : ι → M} {a : M}
    (hp : Tendsto p l (𝓝 a)) (v : ∀ i, E.fiber (p i))
    (hv : Tendsto (fun i => E.coord a (p i) (v i)) l (𝓝 0)) :
    Tendsto (fun i => size A (p i) (v i)) l (𝓝 0) := by
  have hc (i j : Fin E.rank) : ContinuousAt
      (fun x => A.h.h x (frameVec E a i x) (frameVec E a j x)) a :=
    (A.h.smooth _ (E.opened a) _ _ (frameVec_smooth a i) (frameVec_smooth a j)
      ).continuousOn.continuousAt ((E.opened a).mem_nhds (E.covers a))
  have he : Tendsto (fun k => A.h.h (p k) (v k) (v k)) l (𝓝 0) := by
    simp_rw [pair_expansion A a]
    have h (i : Fin E.rank) := tendsto_pi_nhds.mp hv i
    simpa only [Function.comp_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ =>
        (h i).mul (tendsto_finsetSum Finset.univ fun j _ =>
          (h j).mul ((hc j i).tendsto.comp hp)).star)
  simpa [size] using (Complex.continuous_re.continuousAt.tendsto.comp he).sqrt


/-- Local normal-coordinate formulas suffice. Only the germ at (0,a)
matters, and the dominating constant may depend on a and the section. -/
theorem initial_of_rescaling (μ : Volume A.g) (H : Kernel E)
    (h : ∀ f : Field E, (∀ a, ContinuousOn (fun x => E.coord a x (f x)) (E.patch a)) →
      (∀ t, 0 < t → ∀ x, Integrable (fun y => E.coord x x (H t x y (f y))) μ.ν.μ) ∧
      ∀ a : M, ∃ (B : ℝ × M → X M → Fin E.rank → ℂ) (C : ℝ),
        (∀ w, ContinuousAt (fun p => B p w) (0,a)) ∧
        (∀ w, B (0,a) w = E.coord a a (f a)) ∧
        (∀ᶠ p in 𝓝 ((0:ℝ),a), AEStronglyMeasurable (B p) volume ∧ (∀ w, ‖B p w‖ ≤ C) ∧
          (0 < p.1 → (∫ y, E.coord a p.2 (H p.1 p.2 y (f y)) ∂μ.ν.μ) =
            ∫ w, gaussian M.dim w • B p w))) :
    initial A μ H := by
  intro f hf
  obtain ⟨hi,hlocal⟩ := h f hf
  let F := integrateField A μ H f
  have acts : ∀ t, 0 < t → Acts A μ H t f (F t) :=
    fun t ht => integrateField_acts A μ H f t (hi t ht)
  refine ⟨F,acts,fun ε hε => ?_⟩
  let P := fun t x => 0 < t → size A x (F t x - f x) < ε
  have step (a : M) : ∀ᶠ p : ℝ × M in 𝓝 (0,a), P p.1 p.2 := by
    obtain ⟨B,C,hB,hzero,hg⟩ := hlocal a
    let G := fun p => ∫ w, gaussian M.dim w • B p w
    have hc : ContinuousAt G (0,a) := by
      refine continuousAt_of_dominated (F := fun p w => gaussian M.dim w • B p w)
        (hg.mono fun p hp => (gaussian_integrable _).aestronglyMeasurable.smul hp.1)
        (hg.mono fun p hp => ae_of_all _ fun w => ?_)
        ((gaussian_integrable M.dim).norm.mul_const C)
        (ae_of_all _ fun w => (continuousAt_const (y := gaussian M.dim w)).smul (hB w))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hp.2.1 w) (norm_nonneg _)
    have he : G (0,a) = E.coord a a (f a) := by
      simp only [G,hzero,integral_smul_const,gaussian_mass,one_smul]
    have hcf := (hf a).continuousAt ((E.opened a).mem_nhds (E.covers a))
    have hd := hc.tendsto.sub (hcf.tendsto.comp (continuousAt_snd (p := ((0:ℝ),a))).tendsto)
    rw [he,sub_self] at hd
    let v := fun p : ℝ × M => (E.coord a p.2).symm (G p) - f p.2
    have hs := size_tendsto A (continuousAt_snd (p := ((0:ℝ),a))).tendsto v
      (by simpa [v,Function.comp_def] using hd)
    filter_upwards [hg, hs.eventually (gt_mem_nhds hε)] with p hp hv
    intro ht
    have eq : E.coord a p.2 (F p.1 p.2) = G p :=
      (coord_action A μ H f _ _ (acts _ ht) a p.2).trans (hp.2.2 ht)
    change size A p.2 (v p) < ε at hv
    simpa only [v,← eq,LinearEquiv.symm_apply_apply] using hv
  let : CompactSpace M := A.closed.1
  have hu := isCompact_univ.eventually_forall_of_forall_eventually
    (P := P) (x₀ := (0:ℝ)) (fun a _ => step a)
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hp x
  exact ht x trivial hp


def heatFactor (n : ℕ) (t : ℝ) (v : Fin n → ℝ) :=
  (4 * Real.pi * t) ^ (-(n:ℝ)/2) * Real.exp (-(∑ i, v i ^ 2)/(4*t))

theorem heatFactor_scale (n : ℕ) {t : ℝ} (ht : 0 < t) (w : Fin n → ℝ) :
    (Real.sqrt t)^n * heatFactor n t (Real.sqrt t • w) = gaussian n w := by
  have h : (∑ i, (Real.sqrt t • w) i ^ 2) = t * ∑ i, w i ^ 2 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt ht.le,Finset.mul_sum]
  have h' : (Real.sqrt t)^n * t ^ (-(n:ℝ)/2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht,
      show (1:ℝ)/2 * n + -(n:ℝ)/2 = 0 by ring, Real.rpow_zero]
  unfold heatFactor gaussian
  rw [h, show -(t * ∑ i, w i ^ 2) / (4*t) = -(∑ i, w i ^ 2)/4 by field_simp,
    Real.mul_rpow (by positivity) ht.le]
  linear_combination (4 * Real.pi) ^ (-(n:ℝ)/2) * Real.exp (-(∑ i, w i ^ 2)/4) * h'

theorem integral_heatFactor {n : ℕ} {t : ℝ} (ht : 0 < t)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : (Fin n → ℝ) → V) :
    (∫ v, heatFactor n t v • B v) =
      ∫ w, gaussian n w • B (Real.sqrt t • w) := by
  let F := fun v => heatFactor n t v • B v
  have h := Measure.integral_comp_smul_of_nonneg volume F (Real.sqrt t)
    (hR := Real.sqrt_nonneg t)
  rw [Module.finrank_pi, Fintype.card_fin] at h
  have hh := congrArg (fun z => (Real.sqrt t)^n • z) h
  rw [smul_inv_smul₀ (by positivity : (Real.sqrt t)^n ≠ 0), ← integral_smul] at hh
  simp only [F,smul_smul,heatFactor_scale n ht] at hh
  exact hh.symm


theorem initial_of_normal_integral (μ : Volume A.g) (H : Kernel E)
    (h : ∀ f : Field E, (∀ a, ContinuousOn (fun x => E.coord a x (f x)) (E.patch a)) →
      (∀ t, 0 < t → ∀ x, Integrable (fun y => E.coord x x (H t x y (f y))) μ.ν.μ) ∧
      ∀ a : M, ∃ (B : (ℝ × M) × X M → Fin E.rank → ℂ)
        (U : Set (ℝ × M)) (K : Set (X M)), IsOpen U ∧ ((0:ℝ),a) ∈ U ∧ IsCompact K ∧
        ContinuousOn B (U ×ˢ univ) ∧ B ((0,a),0) = E.coord a a (f a) ∧
        (∀ p ∈ U, ∀ v ∉ K, B (p,v) = 0) ∧
        ∀ p ∈ U, 0 < p.1 → (∫ y, E.coord a p.2 (H p.1 p.2 y (f y)) ∂μ.ν.μ) =
          ∫ v, heatFactor M.dim p.1 v • B (p,v)) :
    initial A μ H := by
  apply initial_of_rescaling A μ H
  intro f hf
  obtain ⟨hi,hb⟩ := h f hf
  refine ⟨hi,fun a => ?_⟩
  obtain ⟨B,U,K,ho,ha,hK,hc,hzero,hs,he⟩ := hb a
  let : CompactSpace M := A.closed.1
  obtain ⟨L,hL,haL,hLU⟩ := exists_compact_subset ho ha
  obtain ⟨C,hC⟩ := (hL.prod hK).exists_bound_of_continuousOn
    (hc.mono (prod_mono hLU (subset_univ _)))
  refine ⟨fun p w => B (p,Real.sqrt p.1 • w),max C 0,fun w => ?_,fun w => ?_,?_⟩
  · apply ContinuousAt.comp (f := fun p : ℝ × M => (p,Real.sqrt p.1 • w))
    · exact hc.continuousAt ((ho.prod isOpen_univ).mem_nhds ⟨ha,trivial⟩)
    · fun_prop
  · simpa using hzero
  · filter_upwards [mem_interior_iff_mem_nhds.mp haL] with p hp
    have hp' := hLU hp
    refine ⟨?_, fun w => ?_, fun ht => (he p hp' ht).trans (integral_heatFactor ht _)⟩
    · have hcont : Continuous (fun w : X M => B (p,Real.sqrt p.1 • w)) :=
        hc.comp_continuous (f := fun w : X M => (p,Real.sqrt p.1 • w)) (by fun_prop)
          (fun w => ⟨hp',trivial⟩)
      exact hcont.aestronglyMeasurable
    · by_cases hw : Real.sqrt p.1 • w ∈ K
      · exact le_max_of_le_left (hC _ ⟨hp,hw⟩)
      · rw [hs p hp' _ hw,norm_zero]
        exact le_max_right _ _

end Initial

section Smooth
variable {M : Manifold} {E : SmoothBundle M ℂ}
  (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀)

theorem chartRadius_lt (a b : M) (p : SpaceTime M) :
    C0303.extendedRadius A N a b p < r₀ ↔
      tube A N ((chart a).symm p.2.1) ((chart b).symm p.2.2) := by
  unfold C0303.extendedRadius
  dsimp only
  split
  · rename_i h; exact iff_of_true h.2 h
  · simp_all

theorem smooth_cut_weight {χ : ℝ → ℝ} (hχ : cutoff r₀ χ)
    (a b : M) (p : SpaceTime M) (hp : p ∈ C0303.patchTime E a b)
    (hc : ContinuousWithinAt (C0303.extendedRadius A N a b) (C0303.patchTime E a b) p)
    (hs : ContDiffWithinAt ℝ ∞ (fun q => C0303.extendedRadius A N a b q ^ 2)
      (C0303.patchTime E a b) p) (k : ℕ) :
    ContDiffWithinAt ℝ ∞ (fun q : SpaceTime M =>
      weight M.dim k (χ (C0303.extendedRadius A N a b q)) (C0303.extendedRadius A N a b q) q.1)
      (C0303.patchTime E a b) p := by
  have ht : 0 < p.1 := hp.1
  have hcut : ContDiffWithinAt ℝ ∞ (χ ∘ C0303.extendedRadius A N a b)
      (C0303.patchTime E a b) p := by
    by_cases hz : C0303.extendedRadius A N a b p = 0
    · apply (contDiffWithinAt_const (c := (1:ℝ))).congr_of_eventuallyEq_of_mem _ hp
      exact (show Tendsto _ _ _ from hc).eventually (hz.symm ▸ hχ.2.1)
    have he : (fun q => Real.sqrt (C0303.extendedRadius A N a b q ^ 2)) = C0303.extendedRadius A N a b := by
      funext q
      rw [Real.sqrt_sq]
      unfold C0303.extendedRadius
      dsimp only
      split
      · exact Real.sqrt_nonneg _
      · exact N.pos.le
    have hr := hs.sqrt (pow_ne_zero 2 hz)
    rw [he] at hr
    exact hχ.1.comp_contDiffWithinAt hr
  have hf : ContDiffWithinAt ℝ ∞ (fun q : SpaceTime M => q.1)
      (C0303.patchTime E a b) p := contDiffWithinAt_fst
  exact ((hcut.mul ((contDiffWithinAt_const.mul hf).rpow_const_of_ne
    (by change 4 * Real.pi * p.1 ≠ 0; positivity))).mul
      (hs.neg.div (contDiffWithinAt_const.mul hf)
        (by change 4 * p.1 ≠ 0; positivity)).exp).mul (hf.pow k)


theorem smooth_kernel_of_radius {χ : ℝ → ℝ} (hχ : cutoff r₀ χ)
    (m : ℕ) (u : ℕ → Coeff E) (hu : ∀ k ≤ m, smoothCoeff A N (u k))
    (hc : ∀ a b, ContinuousOn (C0303.extendedRadius A N a b) (C0303.patchTime E a b))
    (hs : ∀ a b p, p ∈ C0303.patchTime E a b → C0303.extendedRadius A N a b p < r₀ →
      ContDiffWithinAt ℝ ∞ (fun q => C0303.extendedRadius A N a b q ^ 2)
        (C0303.patchTime E a b) p) :
    SmoothKernel (kernel A N χ m u) := by
  intro a b i j p hp
  let R := C0303.extendedRadius A N a b
  let S := C0303.patchTime E a b
  have hR : Tendsto R (𝓝[S] p) (𝓝 (R p)) := hc a b p hp
  by_cases hr : R p < r₀
  · have hev : ∀ᶠ q in 𝓝[S] p, R q < r₀ := hR.eventually (gt_mem_nhds hr)
    let W := fun k (q : SpaceTime M) => weight M.dim k (χ (R q)) (R q) q.1
    have hw (k : ℕ) : ContDiffWithinAt ℝ ∞ (W k) S p :=
      smooth_cut_weight A N hχ a b p hp hR (hs a b p hp hr) k
    let F := fun k (q : SpaceTime M) => entry (fun _ => u k) a b i j (1,q.2)
    have hf (k : ℕ) (hk : k ≤ m) : ContDiffWithinAt ℝ ∞ (F k) S p := by
      apply ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (f := Prod.snd)
        (g := fun z => entry (fun _ => u k) a b i j (1,z)) p
        (hu k hk a b i j p.2 ⟨hp.2.1,hp.2.2,(chartRadius_lt A N a b p).mp hr⟩)
        contDiffWithinAt_snd
      filter_upwards [self_mem_nhdsWithin,hev] with q hq ht
      exact ⟨hq.2.1,hq.2.2,(chartRadius_lt A N a b q).mp ht⟩
    have hsum : ContDiffWithinAt ℝ ∞
        (fun q => ∑ k ∈ Finset.range (m+1), (W k q : ℂ) * F k q) S p :=
      ContDiffWithinAt.sum fun k hk =>
        (Complex.ofRealCLM.contDiff.comp_contDiffWithinAt (hw k)).mul
          (hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    apply hsum.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [hev] with q hq
    have ht := (chartRadius_lt A N a b q).mp hq
    simp only [entry,kernel_sum A N χ m u ht,LinearMap.sum_apply,LinearMap.smul_apply,
      map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,W,R,C0303.extendedRadius,
      ite_eq_left ht,F]
  · have hout : R p ∉ tsupport χ := fun h => hr (hχ.2.2 h)
    apply (contDiffWithinAt_const (c := (0:ℂ))).congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [hR.eventually ((isClosed_tsupport χ).isOpen_compl.eventually_mem hout)]
      with q hq
    have hz : χ (R q) = 0 := by
      by_contra hn
      exact hq (subset_tsupport χ hn)
    by_cases ht : tube A N ((chart a).symm q.2.1) ((chart b).symm q.2.2)
    · simp only [R,C0303.extendedRadius,ite_eq_left ht] at hz
      simp only [entry,kernel,ite_eq_left ht,hz,zero_mul,Complex.ofReal_zero,zero_smul,LinearMap.zero_apply,map_zero,Pi.zero_apply]
    · simp only [entry,kernel,ite_eq_right ht,LinearMap.zero_apply,map_zero,Pi.zero_apply]

end Smooth

section Spatial
variable {M : Manifold} {E : SmoothBundle M ℂ} {U : Set M}
  (A : Data E) {f : M → ℂ} {u : Field E}

theorem secondTerm_add (ho : IsOpen U) {v : Field E} (hu : E.SectionOn U u)
    (hv : E.SectionOn U v) {x : M} (hx : x ∈ U) (i j : Fin M.dim) :
    secondTerm A (fun z => u z + v z) x i j =
      secondTerm A u x i j + secondTerm A v x i j := by
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source _)
  have hp : x ∈ W := ⟨hx,mem_extChartAt_source _⟩
  have hX : VectorFieldOn M W (coordField x j) :=
    (Transport.Native.extend_smooth x (basis x j)).mono inter_subset_right
  let D := bundleNabla A.D (coordField x j)
  have hd {s : Field E} (h : E.SectionOn U s) : E.SectionOn W (D s) :=
    A.D.smooth W hw _ _ (fun a k => (h a k).mono
      (inter_subset_inter_left _ inter_subset_left)) hX
  have heq := A.D.locality W hw _ _ (hd (section_sum hu hv)) (section_sum (hd hu) (hd hv))
    (fun z hz => covD_add A ho hu hv hz.1 (coordField x j z)) x hp
  have he : covD A.D (D (fun z => u z + v z)) x (basis x i) =
      covD A.D (D u) x (basis x i) + covD A.D (D v) x (basis x i) := by
    rw [← covD_add A hw (hd hu) (hd hv) hp]
    unfold covD
    rw [heq]
  unfold secondTerm
  rw [he,covD_add A ho hu hv hx]
  unfold D
  abel

theorem L_add (ho : IsOpen U) {v : Field E} (hu : E.SectionOn U u)
    (hv : E.SectionOn U v) {x : M} (hx : x ∈ U) :
    L A (fun z => u z + v z) x = L A u x + L A v x := by
  let G := fun i j => ((gram A.g x (basis x))⁻¹ i j : ℂ)
  have h (s : Field E) : L A s x =
      -(∑ i, ∑ j, G i j • secondTerm A s x i j) + A.V x (s x) := rfl
  simp only [h,secondTerm_add A ho hu hv hx,smul_add,Finset.sum_add_distrib,map_add]
  abel

theorem L_sum_range (ho : IsOpen U) {x : M} (hx : x ∈ U)
    (s : ℕ → Field E) (m : ℕ) (hs : ∀ j < m, E.SectionOn U (s j)) :
    E.SectionOn U (fun z => ∑ j ∈ Finset.range m, s j z) ∧
    L A (fun z => ∑ j ∈ Finset.range m, s j z) x =
      ∑ j ∈ Finset.range m, L A (s j) x := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    refine ⟨?_, L_zero_on A ho (fun _ _ => rfl) hx⟩
    intro a i
    simp only [map_zero,Pi.zero_apply]
    exact contMDiffOn_const
  | succ m ih =>
    obtain ⟨hsm,he⟩ := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    have hm := hs m (Nat.lt_succ_self _)
    simp only [Finset.sum_range_succ]
    exact ⟨section_sum hsm hm,(L_add A ho hsm hm hx).trans (congrArg (· + _) he)⟩

end Spatial

section Expansion
variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
    {r₀ : ℝ} (N : Normal A.g r₀) (χ : ℝ → ℝ) (m : ℕ) (u : ℕ → Coeff E)

open scoped Classical in
def spatialFactor (t : ℝ) (y : M) (j : ℕ) (x : M) : ℂ :=
  if tube A N x y then
    let r := radius A.g y ((N.e y).symm x)
    (weight M.dim j (χ r) r t : ℂ)
  else 0

theorem kernel_apply_sum (t : ℝ) (x y : M) (w : E.fiber y) :
    kernel A N χ m u t x y w =
      ∑ j ∈ Finset.range (m+1), spatialFactor A N χ t y j x • u j x y w := by
  by_cases ht : tube A N x y
  · simp only [kernel_sum A N χ m u ht,spatialFactor,ite_eq_left ht,
      LinearMap.sum_apply,LinearMap.smul_apply]
  · simp only [kernel,spatialFactor,ite_eq_right ht,LinearMap.zero_apply,zero_smul,
      Finset.sum_const_zero]

end Expansion

section ChangeOfVariables
open scoped ENNReal
variable {M : Manifold} {E : SmoothBundle M ℂ}
    {A : Data E} {r₀ : ℝ} (N : Normal A.g r₀)
local instance borelBase (M : Manifold) : MeasurableSpace M := borel M
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

theorem normal_measure_local (μ : Volume A.g) {y : M} (b : Frame M y)
    (a : M) {S : Set (X M)} (hS : MeasurableSet S) (h₁ : S ⊆ (normalMap N b).source)
    (h₂ : MapsTo (normalMap N b) S (chart a).source) :
    μ.ν.μ (normalMap N b '' S) = ∫⁻ v in S, ENNReal.ofReal (normalJac N b v) := by
  let e := normalMap N b
  let F := chart a ∘ e
  let D := fun v => (tangentCoordChange M.model (e v) a (e v)).comp (normalD N b v)
  have hd (v) (hv : v ∈ S) : HasFDerivWithinAt F (D v) S v :=
    (chart_normal_deriv N a (h₁ hv) (h₂ hv)).hasFDerivWithinAt
  have hin : InjOn F S := (chart a).injOn.comp (e.injOn.mono h₁) h₂
  have hm := measurable_image_of_fderivWithin hS hd hin
  have hsub : F '' S ⊆ (chart a).target := by
    rintro _ ⟨v,hv,rfl⟩
    exact (chart a).map_source (h₂ hv)
  have he : chart a ⁻¹' (F '' S) ∩ (chart a).source = e '' S := by
    ext x
    constructor
    · rintro ⟨⟨v,hv,hvx⟩,hx⟩
      exact ⟨v,hv,(chart a).injOn (h₂ hv) hx hvx⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,h₂ hv⟩
  have hc : ContinuousOn (chart a) (chart a).source := continuousOn_extChartAt a
  have hs : MeasurableSet (chart a).source := (isOpen_extChartAt_source a).measurableSet
  have h := congrArg (fun ν : Measure (X M) => ν (F '' S)) (μ.ν.formula a)
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hs) hm,Measure.restrict_apply' hs,
    he,withDensity_apply _ hm,Measure.restrict_restrict hm,inter_eq_self_of_subset_left hsub,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hd hin] at h
  refine h.trans (setLIntegral_congr_fun hS ?_)
  intro v hv
  dsimp only [F,Function.comp_apply]
  rw [(chart a).left_inv (h₂ hv)]
  have hJ := jac_real N μ a (h₁ hv) (h₂ hv)
  rw [(chart_normal_deriv N a (h₁ hv) (h₂ hv)).fderiv] at hJ
  rw [← ENNReal.ofReal_mul (abs_nonneg _),hJ]


theorem normal_volume (μ : Volume A.g) {y : M} (b : Frame M y) :
    Measure.map (normalMap N b)
      ((volume.withDensity (fun v => ENNReal.ofReal (normalJac N b v))).restrict
        (normalMap N b).source) =
      μ.ν.μ.restrict (normalMap N b).target := by
  let e := normalMap N b
  let : CompactSpace M := A.closed.1
  obtain ⟨J,hJ⟩ := CompactSpace.elim_nhds_subcover (fun a : M => (chart a).source)
    (fun a => (isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  apply Measure.ext_of_biUnion_eq_univ (s := fun a : M => (chart a).source)
    J.countable_toSet (by simpa using hJ)
  intro a _
  ext T hT
  have ha : MeasurableSet (chart a).source := (isOpen_extChartAt_source a).measurableSet
  have hs := e.open_source.measurableSet
  let P := T ∩ (chart a).source
  have hp : MeasurableSet P := hT.inter ha
  let S := e ⁻¹' P ∩ e.source
  have hm : MeasurableSet S := by
    have h := (MeasurableEmbedding.subtype_coe hs).measurableSet_image'
      ((e.continuousOn.domRestrict.measurable) hp)
    change MeasurableSet (Subtype.val '' (Subtype.val ⁻¹' (e ⁻¹' P) : Set e.source)) at h
    simpa only [Subtype.image_preimage_coe,inter_comm,S] using h
  have he : e '' S = P ∩ e.target := by
    ext x
    constructor
    · rintro ⟨v,⟨hv,h⟩,rfl⟩
      exact ⟨hv,e.map_source h⟩
    · rintro ⟨h,hx⟩
      exact ⟨e.symm x,⟨show e (e.symm x) ∈ P from (e.right_inv hx).symm ▸ h,
        e.map_target hx⟩,e.right_inv hx⟩
  rw [Measure.restrict_apply hT, Measure.restrict_apply hT,
    Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable hs) hp,
    Measure.restrict_apply' hs,withDensity_apply _ hm,Measure.restrict_apply hp, ← he]
  exact (normal_measure_local N μ b a hm inter_subset_right (fun _ hv => hv.1.2)).symm


theorem normalMap_smooth {y : M} (b : Frame M y) :
    ContMDiffOn 𝓘(ℝ, X M) M.model ∞ (normalMap N b) (normalMap N b).source :=
  (N.smooth y).comp (frameMap b).contDiff.contMDiff.contMDiffOn
    (fun _ h => (normalMap_source N).mp h)

theorem normalJac_continuous (μ : Volume A.g) {y : M} (b : Frame M y) :
    ContinuousOn (normalJac N b) (normalMap N b).source := by
  let e := normalMap N b
  intro v hv
  let a := e v
  have hv' := e.open_source.mem_nhds hv
  have he := (normalMap_smooth N b).contMDiffAt hv'
  have ha : e v ∈ (chart a).source := mem_extChartAt_source _
  have hF : ContDiffAt ℝ ∞ (chart a ∘ e) v :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt (I := M.model)
      (n := ∞) (x := a)).comp v he)
  have hD := ContinuousLinearMap.continuous_det.continuousAt.comp
    (hF.fderiv_right (m := 0) (by simp)).continuousAt
  have hr := ((rho_smooth μ.d a).continuousOn.continuousAt
    ((isOpen_extChartAt_source a).mem_nhds ha)).comp he.continuousAt
  apply ContinuousAt.continuousWithinAt
  apply (hD.abs.mul hr).congr
  filter_upwards [hv', he.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source a).mem_nhds ha)] with w hw hz
  symm
  change normalJac N b w = |(fderiv ℝ (chart a ∘ e) w).det| * rho μ.d a (e w)
  exact (jac_real N μ a hw hz).symm

theorem normal_integral (μ : Volume A.g) {y : M} (b : Frame M y)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : M → V) (hc : ContinuousOn F (normalMap N b).target) :
    (IntegrableOn F (normalMap N b).target μ.ν.μ ↔
      IntegrableOn (fun v => normalJac N b v • F (normalMap N b v)) (normalMap N b).source) ∧
    (∫ z in (normalMap N b).target, F z ∂μ.ν.μ) =
      ∫ v in (normalMap N b).source, normalJac N b v • F (normalMap N b v) := by
  let e := normalMap N b
  have hs := e.open_source.measurableSet
  have hf := hc.aestronglyMeasurable (μ := μ.ν.μ) e.open_target.measurableSet
  rw [← normal_volume N μ b] at hf
  have hd := ((normalJac_continuous N μ b).aemeasurable (μ := volume) hs).ennreal_ofReal
  have ht : ∀ᵐ v ∂volume.restrict e.source, ENNReal.ofReal (normalJac N b v) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have h := e.continuousOn.aemeasurable
    (μ := volume.withDensity (fun v => ENNReal.ofReal (normalJac N b v))) hs
  have eq (v : X M) : (ENNReal.ofReal (normalJac N b v)).toReal = normalJac N b v :=
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  unfold IntegrableOn
  rw [← normal_volume N μ b,integrable_map_measure hf h,integral_map h hf,restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul₀' hd ht,
    integral_withDensity_eq_integral_toReal_smul₀ hd ht]
  simp only [e,eq,Function.comp_apply,and_self,iff_self]


theorem normalMap_target {y : M} (b : Frame M y) :
    (normalMap N b).target = (N.e y).target := by
  ext z
  exact and_iff_left trivial

theorem euclideanRadius_frame {y : M} {b : Frame M y} (hb : orthonormal A.g y b)
    (v : X M) : C0303.sizeVector v = radius A.g y (frameMap b v) := by
  unfold C0303.sizeVector
  rw [← radius_frame_sq A.g y hb v]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

theorem euclideanRadius_continuous (M : Manifold) : Continuous (C0303.sizeVector (M := M)) := by
  unfold C0303.sizeVector
  fun_prop

theorem normalMap_mem {y : M} {b : Frame M y} (hb : orthonormal A.g y b) (v : X M) :
    v ∈ (normalMap N b).source ↔ C0303.sizeVector v < N.R := by
  rw [normalMap_source,N.source,euclideanRadius_frame hb]
  rfl

theorem normal_integral_support (μ : Volume A.g) {y : M} {b : Frame M y}
    (hb : orthonormal A.g y b)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : M → V} (hc : ContinuousOn F (N.e y).target)
    (hz : ∀ z, z ∉ (N.e y).target → F z = 0)
    {G : X M → V} (hg : Continuous G) (hgz : ∀ v, r₀ ≤ C0303.sizeVector v → G v = 0)
    (he : ∀ v ∈ (normalMap N b).source, normalJac N b v • F (normalMap N b v) = G v) :
    Integrable F μ.ν.μ ∧ (∫ z, F z ∂μ.ν.μ) = ∫ v, G v := by
  have h := normal_integral N μ b F (by rwa [normalMap_target])
  rw [normalMap_target] at h
  have hi : Integrable G :=
    (hg.continuousOn.integrableOn_compact (C0303.disk_isCompact (M := M) r₀)).integrable_of_forall_notMem_eq_zero
      fun v hv => hgz v (le_of_not_ge hv)
  constructor
  · apply IntegrableOn.integrable_of_forall_notMem_eq_zero _ hz
    apply h.1.mpr
    exact hi.integrableOn.congr_fun (fun v hv => (he v hv).symm)
      (normalMap N b).open_source.measurableSet
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,h.2,
      setIntegral_congr_fun (normalMap N b).open_source.measurableSet he]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv =>
      hgz v (N.lt.le.trans (le_of_not_gt fun h => hv ((normalMap_mem N hb v).mpr h)))


theorem normal_integral_pullback (μ : Volume A.g) {y : M} {b : Frame M y}
    (hb : orthonormal A.g y b)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : M → V} (hz : ∀ z, z ∉ (N.e y).target → F z = 0)
    {G : X M → V} (hg : Continuous G) (hgz : ∀ v, r₀ ≤ C0303.sizeVector v → G v = 0)
    (he : ∀ v ∈ (normalMap N b).source, normalJac N b v • F (normalMap N b v) = G v) :
    Integrable F μ.ν.μ ∧ (∫ z, F z ∂μ.ν.μ) = ∫ v, G v := by
  apply normal_integral_support N μ hb _ hz hg hgz he
  let e := normalMap N b
  rw [← normalMap_target N b]
  have h := (normalJac_continuous N μ b).inv₀
    (fun v hv => (jac_pos N μ ((normalMap_source N).mp hv) b).ne')
  apply (((h.smul hg.continuousOn).comp e.continuousOn_symm e.mapsTo_symm)).congr
  intro z hz'
  have hv := e.map_target hz'
  change F z = (normalJac N b (e.symm z))⁻¹ • G (e.symm z)
  rw [← he _ hv]
  rw [inv_smul_smul₀ (show normalJac N b (e.symm z) ≠ 0 from
    (jac_pos N μ ((normalMap_source N).mp hv) b).ne'),e.right_inv hz']

end ChangeOfVariables

section Amplitudes
variable {M : Manifold} {E : SmoothBundle M ℂ}
    {A : Data E} {r₀ : ℝ} {N : Normal A.g r₀}

theorem coefficient_action_continuous {u : Coeff E} (hu : smoothCoeff A N u)
    {f : Field E} (hf : ∀ a, ContinuousOn (fun x => E.coord a x (f x)) (E.patch a))
    (a : M) : ContinuousOn (fun p : M × M => E.coord a p.1 (u p.1 p.2 (f p.2)))
      {p | p.1 ∈ E.patch a ∧ tube A N p.1 p.2} := by
  intro p hp
  let x := p.1
  let y := p.2
  let S := {p : M × M | p.1 ∈ E.patch a ∧ tube A N p.1 p.2}
  let T := {q : M × M | q ∈ S ∧ q.1 ∈ patch E x ∧ q.2 ∈ patch E y}
  have hpatch (z : M) : patch E z ∈ 𝓝 z :=
    inter_mem ((isOpen_extChartAt_source z).mem_nhds (mem_extChartAt_source z))
      ((E.opened z).mem_nhds (E.covers z))
  have ht : T ∈ 𝓝[S] p := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (inter_mem
      (continuousAt_fst.preimage_mem_nhds (hpatch x))
      (continuousAt_snd.preimage_mem_nhds (hpatch y))))
  have he (i j : Fin E.rank) : ContinuousOn (fun q : M × M =>
      E.coord x q.1 (u q.1 q.2 (frameVec E y j q.2)) i) T := by
    let φ := fun q : M × M => (chart x q.1, chart y q.2)
    have hφ : ContinuousOn φ T := ((continuousOn_extChartAt x).comp
      continuous_fst.continuousOn (fun _ h => h.2.1.1)).prodMk
        ((continuousOn_extChartAt y).comp continuous_snd.continuousOn (fun _ h => h.2.2.1))
    have hc := (hu x y i j).continuousOn.comp hφ (by
      intro q hq
      refine ⟨⟨q.1,⟨hq.2.1,trivial⟩,rfl⟩,⟨q.2,⟨hq.2.2,trivial⟩,rfl⟩,?_⟩
      dsimp only [φ]
      rw [(chart x).left_inv hq.2.1.1,(chart y).left_inv hq.2.2.1]
      exact hq.1.2)
    apply hc.congr
    intro q hq
    dsimp only [Function.comp_apply,φ,entry,frameVec]
    rw [(chart x).left_inv hq.2.1.1,(chart y).left_inv hq.2.2.1]
  have hc : ContinuousOn (fun q : M × M => E.coord x q.1 (u q.1 q.2 (f q.2))) T := by
    apply continuousOn_pi.mpr
    intro i
    have hf' := (hf y).comp (continuous_snd.continuousOn (s := T)) (fun q hq => hq.2.2.2)
    apply (continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuousOn_pi.mp hf' j).mul (he i j))).congr
    intro q _
    conv_lhs => dsimp only; rw [← frame_sum y q.2 (f q.2)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    rfl
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ ht
  suffices ContinuousOn (fun q : M × M => E.coord a q.1 (u q.1 q.2 (f q.2))) T from
    this p ⟨hp,mem_of_mem_nhds (hpatch x),mem_of_mem_nhds (hpatch y)⟩
  apply continuousOn_pi.mpr
  intro i
  have htr (j : Fin E.rank) := (E.transition a x (Pi.single j 1) i).continuousOn.comp
    (continuous_fst.continuousOn (s := T)) (fun q hq => ⟨hq.1.1,hq.2.1.2⟩)
  apply (continuousOn_finsetSum Finset.univ fun j _ =>
    (continuousOn_pi.mp hc j).mul (htr j)).congr
  intro q _
  conv_lhs => dsimp only; rw [← frame_sum x q.1 (u q.1 q.2 (f q.2))]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,frameVec]
  rfl


def symmetricTube (A : Data E) {r : ℝ} (P : Normal A.g r) : Prop :=
  ∀ x y, tube A P x y → tube A P y x ∧
    radius A.g y ((P.e y).symm x) = radius A.g x ((P.e x).symm y)

def localNormal (A : Data E) {r : ℝ} (P : Normal A.g r) (a : M)
    (W : Set M) (b : ∀ x, Frame M x) : Prop :=
  IsOpen W ∧ a ∈ W ∧ W ⊆ E.patch a ∧
    (∀ x ∈ W, orthonormal A.g x (b x)) ∧
    (∀ x ∈ W, normalMap P (b x) 0 = x ∧ normalJac P (b x) 0 = 1) ∧
    ContinuousOn (fun q : M × X M => normalMap P (b q.1) q.2)
      (W ×ˢ {v | C0303.sizeVector v < r}) ∧
    ContinuousOn (fun q : M × X M => normalJac P (b q.1) q.2)
      (W ×ˢ {v | C0303.sizeVector v < r})

def amplitude (A : Data E) {r : ℝ} (P : Normal A.g r)
    (χ : ℝ → ℝ) (m : ℕ) (u : ℕ → Coeff E) (f : Field E)
    (a : M) (b : ∀ x, Frame M x) (q : (ℝ × M) × X M) : Fin E.rank → ℂ :=
  let x := q.1.2
  let y := normalMap P (b x) q.2
  (normalJac P (b x) q.2 * χ (C0303.sizeVector q.2)) •
    ∑ j ∈ Finset.range (m+1), (q.1.1 : ℂ)^j • E.coord a x (u j x y (f y))

variable {χ : ℝ → ℝ} {m : ℕ} {u : ℕ → Coeff E} {f : Field E}
    {a : M} {W : Set M} {b : ∀ x, Frame M x}

theorem amplitude_vanish (hχ : cutoff r₀ χ) (q : (ℝ × M) × X M)
    (hq : r₀ ≤ C0303.sizeVector q.2) : amplitude A N χ m u f a b q = 0 := by
  have hz : χ (C0303.sizeVector q.2) = 0 := by
    by_contra hn
    exact (not_lt.mpr hq) (hχ.2.2 (subset_tsupport χ hn))
  simp only [amplitude,hz,mul_zero,zero_smul]

theorem amplitude_at_zero (hχ : cutoff r₀ χ) (hb : localNormal A N a W b)
    (hu : leading A N (u 0)) :
    amplitude A N χ m u f a b ((0,a),0) = E.coord a a (f a) := by
  obtain ⟨he,hj⟩ := hb.2.2.2.2.1 a hb.2.1
  have hz : χ 0 = 1 := hχ.2.1.self_of_nhds
  unfold amplitude
  dsimp only
  rw [he,hj,Finset.sum_eq_single 0]
  · simp [C0303.sizeVector,hz,hu.1]
  · intro j _ hj'
    simp [zero_pow hj']
  · simp


theorem normalMap_tube (hb : localNormal A N a W b)
    {x : M} (hx : x ∈ W) {v : X M} (hv : C0303.sizeVector v < r₀) :
    tube A N (normalMap N (b x) v) x :=
  normal_tube N (v := frameMap (b x) v)
    (by rwa [← euclideanRadius_frame (hb.2.2.2.1 x hx)])

theorem amplitude_continuous (hχ : cutoff r₀ χ) (hb : localNormal A N a W b)
    (hs : symmetricTube A N) (hu : ∀ j ≤ m, smoothCoeff A N (u j))
    (hf : ∀ a, ContinuousOn (fun x => E.coord a x (f x)) (E.patch a)) :
    ContinuousOn (amplitude A N χ m u f a b) ((univ ×ˢ W) ×ˢ univ) := by
  let T := ((univ : Set ℝ) ×ˢ W) ×ˢ (univ : Set (X M))
  let S := ((univ : Set ℝ) ×ˢ W) ×ˢ {v : X M | C0303.sizeVector v < r₀}
  let φ := fun q : (ℝ × M) × X M => (q.1.2,q.2)
  have hφ : ContinuousOn φ S := by unfold φ; fun_prop
  have hmap : MapsTo φ S (W ×ˢ {v | C0303.sizeVector v < r₀}) := fun _ h => ⟨h.1.2,h.2⟩
  have he := hb.2.2.2.2.2.1.comp hφ hmap
  have hj := hb.2.2.2.2.2.2.comp hφ hmap
  have hr : Continuous (fun q : (ℝ × M) × X M => C0303.sizeVector q.2) :=
    (euclideanRadius_continuous M).comp continuous_snd
  have h : ContinuousOn (amplitude A N χ m u f a b) S := by
    have ht : ContinuousOn (fun q : (ℝ × M) × X M => (q.1.1 : ℂ)) S := by fun_prop
    have hp : ContinuousOn (fun q : (ℝ × M) × X M => q.1.2) S := by fun_prop
    apply (hj.mul (hχ.1.continuous.comp hr).continuousOn).smul
    apply continuousOn_finsetSum
    intro j hj'
    have ha := coefficient_action_continuous (hu j (Nat.le_of_lt_succ
      (Finset.mem_range.mp hj'))) hf a
    exact (ht.pow j).smul (ha.comp (hp.prodMk he) fun q hq =>
      ⟨hb.2.2.1 hq.1.2,(hs _ _ (normalMap_tube hb hq.1.2 hq.2)).1⟩)
  intro q hq
  by_cases hv : C0303.sizeVector q.2 < r₀
  · apply (h q ⟨hq.1,hv⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hr.continuousAt (gt_mem_nhds hv))] with p hp hp'
    exact ⟨hp.1,hp'⟩
  · have hout : C0303.sizeVector q.2 ∉ tsupport χ := fun h => hv (hχ.2.2 h)
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : Fin E.rank → ℂ))).congr_of_eventuallyEq
    filter_upwards [hr.continuousAt ((isClosed_tsupport χ).isOpen_compl.mem_nhds hout)]
      with p hp
    have hz : χ (C0303.sizeVector p.2) = 0 := by
      by_contra hn
      exact hp (subset_tsupport χ hn)
    simp only [amplitude,hz,mul_zero,zero_smul]


theorem amplitude_kernel (hχ : cutoff r₀ χ) (hb : localNormal A N a W b)
    (hs : symmetricTube A N) {x : M} (hx : x ∈ W) (t : ℝ) (v : X M)
    (hv : v ∈ (normalMap N (b x)).source) :
    normalJac N (b x) v • E.coord a x
      (kernel A N χ m u t x (normalMap N (b x) v) (f (normalMap N (b x) v))) =
      heatFactor M.dim t v • amplitude A N χ m u f a b ((t,x),v) := by
  let z := normalMap N (b x) v
  have he : radius A.g x ((N.e x).symm z) = C0303.sizeVector v := by
    rw [euclideanRadius_frame (hb.2.2.2.1 x hx)]
    exact congrArg (radius A.g x) ((N.e x).left_inv ((normalMap_source N).mp hv))
  by_cases hr : C0303.sizeVector v < r₀
  · obtain ⟨ht,h⟩ := hs _ _ (normalMap_tube hb hx hr)
    have h' := h.symm.trans he
    have hsq : C0303.sizeVector v ^ 2 = ∑ i, v i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    simp only [kernel,ite_eq_left ht,h',hsq,LinearMap.smul_apply,LinearMap.sum_apply,
      map_smul,map_sum,amplitude,heatFactor]
    rw [Complex.coe_smul,smul_smul,smul_smul]
    congr 1
    ring
  · have ht : ¬tube A N x z := fun h => hr (he ▸ (hs _ _ h).1.2)
    unfold z at ht
    rw [amplitude_vanish hχ _ (le_of_not_gt hr)]
    simp only [kernel,ite_eq_right ht,LinearMap.zero_apply,map_zero,smul_zero]

local instance ampMeas (M : Manifold) : MeasurableSpace M := borel M

theorem kernel_normal_formula (μ : Volume A.g) (hχ : cutoff r₀ χ)
    (hb : localNormal A N a W b) (hs : symmetricTube A N)
    (hu : ∀ j ≤ m, smoothCoeff A N (u j))
    (hf : ∀ a, ContinuousOn (fun x => E.coord a x (f x)) (E.patch a))
    {x : M} (hx : x ∈ W) (t : ℝ) :
    Integrable (fun y => E.coord a x (kernel A N χ m u t x y (f y))) μ.ν.μ ∧
    (∫ y, E.coord a x (kernel A N χ m u t x y (f y)) ∂μ.ν.μ) =
      ∫ v, heatFactor M.dim t v • amplitude A N χ m u f a b ((t,x),v) := by
  apply normal_integral_pullback N μ (hb.2.2.2.1 x hx) _ _ _ (amplitude_kernel hχ hb hs hx t)
  · intro z hz
    have ht : ¬tube A N x z := fun h => hz (hs x z h).1.1
    simp only [kernel,ite_eq_right ht,LinearMap.zero_apply,map_zero]
  · have hc : Continuous (fun v : X M => amplitude A N χ m u f a b ((t,x),v)) :=
      (amplitude_continuous hχ hb hs hu hf).comp_continuous
        (f := fun v : X M => ((t,x),v)) (by fun_prop) (fun _ => ⟨⟨trivial,hx⟩,trivial⟩)
    exact (show Continuous (heatFactor M.dim t) by unfold heatFactor; fun_prop).smul hc
  · intro v hv
    rw [amplitude_vanish hχ _ hv,smul_zero]

theorem initial_of_local_geometry (μ : Volume A.g) (hχ : cutoff r₀ χ)
    (hs : symmetricTube A N)
    (hn : ∀ a, ∃ W b, localNormal A N a W b)
    (hu : ∀ j ≤ m, smoothCoeff A N (u j)) (h₀ : leading A N (u 0)) :
    initial A μ (kernel A N χ m u) := by
  apply initial_of_normal_integral
  intro f hf
  constructor
  · intro t _ a
    obtain ⟨W,b,hb⟩ := hn a
    exact (kernel_normal_formula μ hχ hb hs hu hf hb.2.1 t).1
  intro a
  obtain ⟨W,b,hb⟩ := hn a
  refine ⟨amplitude A N χ m u f a b, univ ×ˢ W, {v | C0303.sizeVector v ≤ r₀},
    isOpen_univ.prod hb.1,⟨trivial,hb.2.1⟩,C0303.disk_isCompact (M := M) r₀,
    amplitude_continuous hχ hb hs hu hf, amplitude_at_zero hχ hb h₀,?_,?_⟩
  · exact fun p _ v hv => amplitude_vanish hχ (p,v) (le_of_not_ge hv)
  · exact fun p hp _ => (kernel_normal_formula μ hχ hb hs hu hf hp.2 p.1).2

end Amplitudes

section MovingCenters
variable {M : Manifold} {E : SmoothBundle M ℂ}
    {A : Data E} {r₀ : ℝ} {N : Normal A.g r₀}

def expInCharts (P : Normal A.g r₀) (b : ∀ x, Frame M x) (a d : M)
    (p : X M × X M) := chart d (C0303.centeredExp A P b ((chart a).symm p.1,p.2))

theorem movingJac_continuous (μ : Volume A.g) (h : C0303.Properties A N)
    (a : M) {b : ∀ x, Frame M x} (hb : FrameOn M (chart a).source b)
    (ho : ∀ x, orthonormal A.g x (b x)) (p : M × X M)
    (ha : p.1 ∈ (chart a).source) (hv : C0303.sizeVector p.2 < N.R) :
    ContinuousAt (fun q : M × X M => normalJac N (b q.1) q.2) p := by
  let d := C0303.centeredExp A N b p
  have hd : C0303.centeredExp A N b p ∈ (chart d).source := mem_extChartAt_source _
  obtain ⟨he,hF⟩ := h.joint a b hb ho p ha hv
  let F := expInCharts N b a d
  let D := fun q : X M × X M => fderiv ℝ (fun v => F (q.1,v)) q.2
  let c := fun q : M × X M => (chart a q.1,q.2)
  have hc : ContinuousAt c p :=
    (((continuousOn_extChartAt a).continuousAt ((isOpen_extChartAt_source a).mem_nhds ha)).comp
      continuousAt_fst).prodMk_nhds continuousAt_snd
  have hD : ContDiffAt ℝ ∞ D (c p) := by
    apply ContDiffAt.fderiv (n := ∞) (f := fun q : X M × X M => fun x => F (q.1,x))
      (g := Prod.snd) _ contDiffAt_snd (by simp)
    exact (hF d hd).comp (c p,p.2) (f := fun q : (X M × X M) × X M => (q.1.1,q.2))
      (by fun_prop)
  have hr := ((rho_smooth μ.d d).continuousOn.continuousAt
    ((isOpen_extChartAt_source d).mem_nhds hd)).comp he
  apply ((ContinuousLinearMap.continuous_det.continuousAt.comp
    (hD.continuousAt.comp hc)).abs.mul hr).congr
  filter_upwards [continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_source a).mem_nhds ha),
    ((euclideanRadius_continuous M).continuousAt.comp continuousAt_snd).eventually
      (gt_mem_nhds hv), he.preimage_mem_nhds ((isOpen_extChartAt_source d).mem_nhds hd)]
    with q hq hR hz
  have hw := (normalMap_mem N (ho q.1) q.2).mpr hR
  symm
  change normalJac N (b q.1) q.2 = |(D (c q)).det| * rho μ.d d (C0303.centeredExp A N b q)
  have eq : D (c q) = fderiv ℝ (chart d ∘ normalMap N (b q.1)) q.2 := by
    dsimp only [D,c,F,expInCharts,C0303.centeredExp]
    rw [(chart a).left_inv hq]
    rfl
  rw [eq]
  exact (jac_real N μ d hw hz).symm

theorem localNormal_exists (μ : Volume A.g) (H : C0303.Properties A N) (a : M) :
    ∃ W b, localNormal A N a W b := by
  obtain ⟨b,hb,ho⟩ := chart_orthonormal_frame A.g a
  refine ⟨(chart a).source ∩ E.patch a,b,
    (isOpen_extChartAt_source a).inter (E.opened a),
    ⟨mem_extChartAt_source a,E.covers a⟩,inter_subset_right,fun x _ => ho x,?_,?_,?_⟩
  · intro x _
    change N.e x (frameMap (b x) 0) = x ∧ jac A N x (frameMap (b x) 0) (b x) = 1
    rw [map_zero]
    exact ⟨H.center x,H.normalized x _ (ho x)⟩
  · intro p hp
    exact (H.joint a b hb ho p hp.1.1 (lt_trans hp.2 N.lt)).1.continuousWithinAt
  · intro p hp
    exact (movingJac_continuous μ H a hb ho p hp.1.1 (lt_trans hp.2 N.lt)).continuousWithinAt

end MovingCenters

section Cancellation

/-- The time derivative cancels the scalar part of the spatial Gaussian
derivative. Separate the two commutators with multiplication by the cutoff. -/
private theorem term_identity {V : Type*} [AddCommGroup V] [Module ℂ V]
    (n j : ℕ) (c r t : ℝ) (ht : 0 < t) (s l d l' d' : V) :
    let h := weight n 0 1 r t
    (weightSlope n j c r t : ℂ) • s +
      (t : ℂ)^j • ((h : ℂ) • (l' + ((1/t : ℝ) : ℂ) • d' +
        (((n : ℝ)/(2*t) - r^2/(4*t^2) : ℝ) : ℂ) • ((c : ℂ) • s))) =
      (h : ℂ) • ((t : ℂ)^j • ((t : ℂ)⁻¹ • ((c : ℂ) • (d + (j : ℂ) • s)) +
        (c : ℂ) • l)) +
      ((h/t : ℝ) : ℂ) • (((t^(j+1) : ℝ) : ℂ) • (l' - (c : ℂ) • l) +
        ((t^j : ℝ) : ℂ) • (d' - (c : ℂ) • d)) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hw : weight n j c r t = c * weight n 0 1 r t * t^j := by
    unfold weight
    ring
  simp only [weightSlope,hw]
  push_cast
  match_scalars <;> field_simp <;> ring

variable {M : Manifold} {E : SmoothBundle M ℂ}
    (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀) (χ : ℝ → ℝ)

def cutSection (y : M) (s : Field E) : Field E := fun z => cut A N χ y z • s z

def cutoffError (y : M) (s : Field E) (x : M) (j : ℕ) (t : ℝ) : E.fiber x :=
  let fs := cutSection A N χ y s
  let c := cut A N χ y x
  ((t^(j+1) : ℝ) : ℂ) • (L A fs x - c • L A s x) +
    ((t^j : ℝ) : ℂ) • (radialOp A N y fs x - c • radialOp A N y s x)

def bare (y : M) (t : ℝ) (z : M) :=
  weight M.dim 0 1 (radius A.g y ((N.e y).symm z)) t

theorem bare_smooth (y : M) (t : ℝ) :
    ScalarOn M {z | tube A N z y} (fun z => (bare A N y t z : ℂ)) := by
  have hm : ContDiff ℝ ∞ (fun v => (weight M.dim 0 1 (radius A.g y v) t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
      ((radius_sq_smooth A.g y).neg.div_const (4*t)).exp).mul contDiff_const)
  intro x hx
  exact (hm.contMDiff.contMDiffAt.comp x ((N.inverse y).contMDiffAt
    ((N.e y).open_target.mem_nhds hx.1))).contMDiffWithinAt

theorem bare_product (μ : Volume A.g) (y : M) (s : Field E)
    (hs : E.SectionOn {z | tube A N z y} s) (x : M) (hx : tube A N x y)
    {t : ℝ} (ht : 0 < t) :
    let r := radius A.g y ((N.e y).symm x)
    L A (fun z => (bare A N y t z : ℂ) • s z) x =
      (bare A N y t x : ℂ) • (L A s x + ((1/t : ℝ) : ℂ) • radialOp A N y s x +
        (((M.dim : ℝ)/(2*t) - r^2/(4*t^2) : ℝ) : ℂ) • s x) := by
  simpa only [bare,weight,one_mul,pow_zero,mul_one] using
    C0303.gaussianProduct A μ N y s hs x hx t ht

theorem single_term (μ : Volume A.g) (y : M) (s : Field E)
    (hs : E.SectionOn {z | tube A N z y} (cutSection A N χ y s))
    (x : M) (hx : tube A N x y) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    let r := radius A.g y ((N.e y).symm x)
    let c := cut A N χ y x
    let h := bare A N y t x
    let b := fun z => spatialFactor A N χ t y j z • s z
    E.SectionOn {z | tube A N z y} b ∧
    (weightSlope M.dim j (χ r) r t : ℂ) • s x + L A b x =
      (h : ℂ) • ((t : ℂ)^j • ((t : ℂ)⁻¹ • (c • (radialOp A N y s x + (j : ℂ) • s x)) +
        c • L A s x)) + ((h/t : ℝ) : ℂ) • cutoffError A N χ y s x j t := by
  let b : Field E := fun z => spatialFactor A N χ t y j z • s z
  let fs := cutSection A N χ y s
  let g : Field E := fun z => (bare A N y t z : ℂ) • fs z
  let U := {z | tube A N z y}
  have hg : E.SectionOn U g := section_scale (bare_smooth A N y t) hs
  have he (z : M) (hz : z ∈ U) : b z = (t : ℂ)^j • g z := by
    simp only [b,spatialFactor,ite_eq_left (show tube A N z y from hz),g,fs,cutSection,
      cut,bare,weight,pow_zero,mul_one,one_mul,Complex.ofReal_mul,Complex.ofReal_pow,smul_smul]
    congr 1
    ring
  have hb : E.SectionOn U b := by
    have hs' : E.SectionOn U (fun z => (t : ℂ)^j • g z) :=
      section_scale contMDiffOn_const hg
    intro a i
    exact (hs' a i).congr (fun z hz => by rw [he z hz.1])
  refine ⟨hb,?_⟩
  have hl := (local_scale A N (tube_open A N y) hg hb _ he hx hx).1
  rw [hl,bare_product A N μ y fs hs x hx ht]
  exact term_identity M.dim j _ _ t ht (s x) (L A s x) (radialOp A N y s x)
    (L A fs x) (radialOp A N y fs x)

def finalTerm (y : M) (s : Field E) (x : M) : E.fiber x :=
  cut A N χ y x • L A s x

theorem expansion (μ : Volume A.g) (hχ : cutoff r₀ χ)
    (m : ℕ) (u : ℕ → Coeff E) (hu : ∀ j ≤ m, smoothCoeff A N (u j))
    (x y : M) (hx : tube A N x y) (w : E.fiber y) {t : ℝ} (ht : 0 < t)
    (h₀ : radialOp A N y (fun z => u 0 z y w) x = 0)
    (hrec : ∀ j < m, radialOp A N y (fun z => u (j+1) z y w) x +
        ((j+1 : ℕ) : ℂ) • u (j+1) x y w = -L A (fun z => u j z y w) x) :
    let r := radius A.g y ((N.e y).symm x)
    let s : ℕ → Field E := fun j z => u j z y w
    timeDerivative A N χ m u t x y w + L A (fun z => kernel A N χ m u t z y w) x =
      (weight M.dim m 1 r t : ℂ) • finalTerm A N χ y (s m) x +
      ((weight M.dim 0 1 r t / t : ℝ) : ℂ) •
        ∑ j ∈ Finset.range (m+1), cutoffError A N χ y (s j) x j t := by
  let r := radius A.g y ((N.e y).symm x)
  let s : ℕ → Field E := fun j z => u j z y w
  let c := cut A N χ y x
  let D := fun j => finalTerm A N χ y (s j) x
  let B := fun j => c • (radialOp A N y (s j) x + (j : ℂ) • s j x)
  let b : ℕ → Field E := fun j z => spatialFactor A N χ t y j z • s j z
  let h := bare A N y t x
  have hzero : B 0 = 0 := by
    simp only [B,s,h₀,Nat.cast_zero,zero_smul,add_zero,smul_zero]
  have hstep (j : ℕ) (hj : j < m) : B (j+1) = -D j := by
    unfold B D finalTerm
    dsimp only [s,c]
    rw [hrec j hj,smul_neg]
  have hcancel := transport_sum (t : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne') B D hzero m hstep
  have hs (j : ℕ) (hj : j < m+1) :
      E.SectionOn {z | tube A N z y} (cutSection A N χ y (s j)) := by
    obtain ⟨_,_,_,_,h⟩ := C0303.cutoffBounds A μ N hχ (hu j (Nat.le_of_lt_succ hj))
    exact (h y w).2.1
  have he (j : ℕ) (hj : j < m+1) := single_term A N χ μ y (s j) (hs j hj) x hx j ht
  have hL := (L_sum_range A (tube_open A N y) hx b (m+1) (fun j hj => (he j hj).1)).2
  have hk : (fun z => kernel A N χ m u t z y w) =
      fun z => ∑ j ∈ Finset.range (m+1), b j z :=
    funext fun z => kernel_apply_sum A N χ m u t z y w
  have hsum :
      ∑ j ∈ Finset.range (m+1),
        ((weightSlope M.dim j (χ r) r t : ℂ) • s j x + L A (b j) x) =
      ∑ j ∈ Finset.range (m+1),
        ((h : ℂ) • ((t : ℂ)^j • ((t : ℂ)⁻¹ • B j + D j)) +
          ((h/t : ℝ) : ℂ) • cutoffError A N χ y (s j) x j t) :=
    Finset.sum_congr rfl fun j hj => (he j (Finset.mem_range.mp hj)).2
  have hw : (h : ℂ) * (t : ℂ)^m = (weight M.dim m 1 r t : ℂ) := by
    simp only [h,bare,r,weight,pow_zero,mul_one,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,
    hcancel,smul_smul,hw] at hsum
  rw [hk,hL]
  simp only [timeDerivative,ite_eq_left hx,LinearMap.sum_apply,LinearMap.smul_apply]
  exact hsum

theorem error_bound (μ : Volume A.g) (hχ : cutoff r₀ χ) (j : ℕ)
    {u : Coeff E} (hu : smoothCoeff A N u) :
    ∃ a B : ℝ, 0 < a ∧ 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x y, tube A N x y → ∀ w : E.fiber y,
      let s : Field E := fun z => u z y w
      let e := cutoffError A N χ y s x j t
      size A x (finalTerm A N χ y s x) ≤ B * size A y w ∧
      size A x e ≤ B * size A y w ∧ (radius A.g y ((N.e y).symm x) < a → e = 0) := by
  obtain ⟨a,B,ha,hB,h⟩ := C0303.cutoffBounds A μ N hχ hu
  refine ⟨a,B+B,ha,add_nonneg hB hB,?_⟩
  intro t ht x y hx w
  obtain ⟨hb,hv,hd,hz⟩ := (h y w).2.2 x hx
  have scale (k : ℕ) (v : E.fiber x) (h : size A x v ≤ B * size A y w) :
      size A x (((t^k : ℝ) : ℂ) • v) ≤ B * size A y w := by
    rw [size_scale A _ _ (pow_nonneg ht.1.le k)]
    exact (mul_le_of_le_one_left (size_nonneg A x v) (pow_le_one₀ ht.1.le ht.2)).trans h
  refine ⟨hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
    (size_nonneg A y w)),?_,?_⟩
  · rw [add_mul]
    exact (size_add_le A x _ _).trans (add_le_add (scale (j+1) _ hv) (scale j _ hd))
  · intro hr
    obtain ⟨h₁,h₂⟩ := hz hr
    have hv' := congrArg (fun v : E.fiber x => ((t^(j+1) : ℝ) : ℂ) • v) h₁
    have hd' := congrArg (fun v : E.fiber x => ((t^j : ℝ) : ℂ) • v) h₂
    exact (congrArg₂ (· + ·) hv' hd').trans (by simp)

/-- One positive inner radius and one bound suffice for the finite series. -/
theorem series_bound (μ : Volume A.g) (hχ : cutoff r₀ χ)
    (m : ℕ) (u : ℕ → Coeff E) (hu : ∀ j ≤ m, smoothCoeff A N (u j)) :
    ∃ a B : ℝ, 0 < a ∧ 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x y, tube A N x y → ∀ w : E.fiber y,
      let s : ℕ → Field E := fun j z => u j z y w
      let q := ∑ j ∈ Finset.range (m+1), cutoffError A N χ y (s j) x j t
      size A x (finalTerm A N χ y (s m) x) ≤ B * size A y w ∧
      size A x q ≤ B * size A y w ∧ (radius A.g y ((N.e y).symm x) < a → q = 0) := by
  induction m with
  | zero =>
    simpa only [zero_add,Finset.range_one,Finset.sum_singleton] using
      error_bound A N χ μ hχ 0 (hu 0 le_rfl)
  | succ m ih =>
    obtain ⟨a,B,ha,hB,H⟩ := ih (fun j hj => hu j (Nat.le_succ_of_le hj))
    obtain ⟨d,C,hd,hC,G⟩ := error_bound A N χ μ hχ (m+1) (hu (m+1) le_rfl)
    refine ⟨min a d,B+C,lt_min ha hd,add_nonneg hB hC,?_⟩
    intro t ht x y hx w
    obtain ⟨_,hq,hqz⟩ := H t ht x y hx w
    obtain ⟨hb,he,hez⟩ := G t ht x y hx w
    dsimp only
    rw [Finset.sum_range_succ]
    refine ⟨hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB)
      (size_nonneg A y w)),?_,?_⟩
    · rw [add_mul]
      exact (size_add_le A x _ _).trans (add_le_add hq he)
    · intro hr
      exact (congrArg₂ (· + ·) (hqz (lt_min_iff.mp hr).1)
        (hez (lt_min_iff.mp hr).2)).trans (zero_add _)

theorem series_residual (μ : Volume A.g) (hχ : cutoff r₀ χ)
    (m : ℕ) (u : ℕ → Coeff E) (hu : ∀ j ≤ m, smoothCoeff A N (u j))
    (htr : ∀ x y, tube A N x y → ∀ w : E.fiber y,
      radialOp A N y (fun z => u 0 z y w) x = 0 ∧
      ∀ j < m, radialOp A N y (fun z => u (j+1) z y w) x +
        ((j+1 : ℕ) : ℂ) • u (j+1) x y w = -L A (fun z => u j z y w) x) :
    residual A m (kernel A N χ m u) := by
  obtain ⟨a,B,ha,hB,H⟩ := series_bound A N χ μ hχ m u hu
  apply residual_of_expansion A N hχ m u ha hB
  intro t ht x y hx w
  obtain ⟨h₀,hrec⟩ := htr x y hx w
  obtain ⟨hb,hq,hz⟩ := H t ht x y hx w
  exact ⟨_,_,hb,hq,hz,expansion A N χ μ hχ m u hu x y hx w ht.1 h₀ hrec⟩

end Cancellation

/-- GEO-12, C03.03. The truncated heat parametrix tends uniformly to the
identity on continuous sections and has residual of order t^(m−n/2). -/
theorem parametrix : statement := by
  intro M E A μ r₀ N m
  obtain ⟨χ,hχ⟩ := cutoff_exists N.pos
  obtain ⟨u,hu,h₀,htr⟩ := C0303.coefficientsExist A μ N m
  have H := C0303.normalGeometry A μ N
  exact ⟨χ,u,hχ,hu,h₀,
    smooth_kernel_of_radius A N hχ m u hu H.continuous H.square,
    initial_of_local_geometry μ hχ H.symmetry (localNormal_exists μ H) hu h₀,
    series_residual A N χ μ hχ m u hu htr⟩

end IndexGeometry.GEO12.Heat.Radial
