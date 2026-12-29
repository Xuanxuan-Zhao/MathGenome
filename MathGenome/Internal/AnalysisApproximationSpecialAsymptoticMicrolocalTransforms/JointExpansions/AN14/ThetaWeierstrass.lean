import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaWeierstrass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_THETA_PRODUCT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_WEIERSTRASS
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.EntireEllipticConstant
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.CompMul

noncomputable section
open Complex Filter D12Complex.Ch22
open scoped Real Topology
open Specs.D12Complex.Ch22.WeierstrassSeries (lattice weierstrassP)
namespace JointExpansions.AN14
namespace TW
variable {f : ℂ → ℂ}

lemma entire {τ : ℂ} (ht : 0 < τ.im) : Differentiable ℂ (theta1 τ) := by
  have hj : Differentiable ℂ (fun x => jacobiTheta₂ x τ) :=
    fun x => differentiableAt_jacobiTheta₂_fst x ht
  rw [show theta1 τ = _ from funext (theta1_shifted τ)]
  simp only [theta4, theta3_jacobi]
  apply Differentiable.const_mul
  apply Differentiable.mul
  · fun_prop
  · exact hj.comp (f := fun z : ℂ => (z + π * τ / 2 + π / 2) / π) (by fun_prop)

lemma logAnalytic (hf : Differentiable ℂ f) {x : ℂ} (hx : f x ≠ 0) :
    AnalyticAt ℂ (logDeriv f) x :=
  (hf.deriv.analyticAt x).div (hf.analyticAt x) hx

lemma regular (hf : Differentiable ℂ f) (ho : ∀ x, f (-x) = -f x)
    (hz : f 0 = 0) (hn : deriv f 0 ≠ 0) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      R 0 = deriv (deriv (deriv f)) 0 / (3 * deriv f 0) ∧
      ∀ x, f x ≠ 0 → deriv (logDeriv f) x = -(x^2)⁻¹ + R x := by
  let g := dslope f 0
  have hg : Differentiable ℂ g := differentiableOn_univ.mp
    ((differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))).mpr hf.differentiableOn)
  have h0 : g 0 = deriv f 0 := dslope_same f 0
  have gn : g 0 ≠ 0 := h0 ▸ hn
  have fac (x : ℂ) : f x = x * g x := by
    simpa [hz, smul_eq_mul, g] using (sub_smul_dslope f 0 x).symm
  have even : (fun x => g (-x)) = g := by
    funext x
    by_cases h : x = 0
    · simp [h]
    apply mul_left_cancel₀ h
    have e := ho x
    rw [fac, fac, neg_mul, neg_inj] at e
    exact e
  have dg : deriv g 0 = 0 := by
    have e := congrArg (fun k : ℂ → ℂ => deriv k 0) even
    change deriv (fun x => g (-x)) 0 = deriv g 0 at e
    rw [deriv_comp_neg, neg_zero] at e
    linear_combination -e / 2
  have di (x : ℂ) : DifferentiableAt ℂ (fun t => t) x := differentiableAt_id
  refine ⟨deriv (logDeriv g), (logAnalytic hg gn).deriv, ?_, ?_⟩
  · have d1 : deriv f = fun x => g x + x * deriv g x := by
      rw [funext fac]
      funext x
      rw [deriv_fun_mul (di _) (hg x), deriv_id'', one_mul]
    have d2 : deriv (deriv f) = fun x => deriv g x + (deriv g x + x * deriv (deriv g) x) := by
      rw [d1]
      funext x
      rw [deriv_fun_add (hg x) (show DifferentiableAt ℂ (fun t => t * deriv g t) x from (di x).mul (hg.deriv x)),
        deriv_fun_mul (di _) (hg.deriv x), deriv_id'', one_mul]
    have d3 : deriv (deriv (deriv f)) 0 = 3 * deriv (deriv g) 0 := by
      have dm : DifferentiableAt ℂ (fun t => t * deriv (deriv g) t) 0 :=
        (di 0).mul (hg.deriv.deriv 0)
      have da : DifferentiableAt ℂ (fun t => deriv g t + t * deriv (deriv g) t) 0 :=
        (hg.deriv 0).add dm
      rw [d2, deriv_fun_add (hg.deriv 0) da, deriv_fun_add (hg.deriv 0) dm,
        deriv_fun_mul (di 0) (hg.deriv.deriv 0), deriv_id'']
      ring
    change deriv (deriv g / g) 0 = _
    rw [deriv_div (hg.deriv 0) (hg 0) gn, dg, d3, ← h0]
    field_simp
    ring
  · intro x hx
    rw [fac] at hx
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hx
    have e : logDeriv f =ᶠ[𝓝 x] fun y => y⁻¹ + logDeriv g y := by
      filter_upwards [eventually_ne_nhds h1, (hg x).continuousAt.eventually_ne h2] with y hy hy'
      rw [show f = id * g from funext fac, logDeriv_mul (f := id) y hy hy' differentiableAt_id (hg y),
        logDeriv_id, one_div]
    rw [e.deriv_eq, deriv_fun_add (differentiableAt_inv h1)
      (logAnalytic hg h2).differentiableAt, deriv_inv]

lemma shift (hf : Differentiable ℂ f) (a c b : ℂ) (hc : c ≠ 0)
    (he : ∀ x, f (x+a) = c * exp (b*x) * f x) {x : ℂ} (hx : f x ≠ 0) :
    deriv (logDeriv f) (x+a) = deriv (logDeriv f) x := by
  let m := fun y => c * exp (b*y)
  have hm : Differentiable ℂ m := by unfold m; fun_prop
  have hm' (y : ℂ) : m y ≠ 0 := mul_ne_zero hc (exp_ne_zero _)
  have e : (fun y => logDeriv f (y+a)) =ᶠ[𝓝 x] fun y => b + logDeriv f y := by
    filter_upwards [(hf x).continuousAt.eventually_ne hx] with y hy
    have ee : (fun t => f (t+a)) = m * f := funext he
    rw [show logDeriv f (y+a) = logDeriv (m*f) y by
          rw [← ee, logDeriv_apply, logDeriv_apply, deriv_comp_add_const],
        logDeriv_mul y (hm' y) hy (hm y) (hf y)]
    congr 1
    rw [logDeriv_apply]
    unfold m
    rw [deriv_const_mul_field, deriv_cexp (show DifferentiableAt ℂ (fun t => b*t) y by fun_prop),
      deriv_const_mul_id]
    field_simp [exp_ne_zero]
  rw [← deriv_comp_add_const, e.deriv_eq, deriv_const_add]

lemma comparison {u v : ℂ} (hu : u ≠ 0) (hv : 0 < (v/u).im)
    (hf : Differentiable ℂ f) (ho : ∀ x, f (-x) = -f x)
    (hz : ∀ x, f x = 0 ↔ x ∈ lattice u v) (hn : deriv f 0 ≠ 0)
    (hp : ∀ a ∈ ({u,v} : Set ℂ), ∃ c b : ℂ, c ≠ 0 ∧
      ∀ x, f (x+a) = c * exp (b*x) * f x)
    (z : ℂ) (hZ : z ∉ lattice u v) :
    weierstrassP u v z + deriv (logDeriv f) z =
      deriv (deriv (deriv f)) 0 / (3 * deriv f 0) := by
  classical
  obtain ⟨R,hR,hR0,hRx⟩ := regular hf ho ((hz 0).mpr (Submodule.zero_mem _)) hn
  let F := fun x => if x ∈ lattice u v then R 0 else
    weierstrassP u v x + deriv (logDeriv f) x
  have onL (x) (h : x ∈ lattice u v) : F x = R 0 := ite_eq_left h
  have offL (x) (h : x ∉ lattice u v) :
      F x = weierstrassP u v x + deriv (logDeriv f) x := ite_eq_right h
  have per (a) (ha : a ∈ ({u,v} : Set ℂ)) : Function.Periodic F a := by
    have ha' : a ∈ lattice u v := Submodule.subset_span ha
    obtain ⟨c,b,hc,he⟩ := hp a ha
    intro x
    by_cases hx : x ∈ lattice u v
    · rw [onL _ ((lattice u v).add_mem hx ha'), onL _ hx]
    have hxa : x+a ∉ lattice u v := fun h => hx (by
      simpa using (lattice u v).sub_mem h ha')
    have wp : weierstrassP u v (x+a) = weierstrassP u v x :=
      (WeierstrassSeries.periodPair hu hv).weierstrassP_add_coe x ⟨a,ha'⟩
    rw [offL _ hxa, offL _ hx, wp, shift hf a c b hc he (mt (hz x).mp hx)]
  have periods (x a : ℂ) (ha : a ∈ lattice u v) : F (x+a) = F x := by
    obtain ⟨m,n,rfl⟩ := (LatticeGeometry.mem_lattice u v a).mp ha
    simpa only [zsmul_eq_mul] using
      (((per u (by simp)).zsmul m).add_period ((per v (by simp)).zsmul n)) x
  have zero : DifferentiableAt ℂ F 0 := by
    obtain ⟨g,hg,hg0,he⟩ := normalizedOrigin u v hu hv
    have eq : F =ᶠ[𝓝 0] fun x => g x + R x := by
      filter_upwards [eventually_nhdsWithin_iff.mp he,
        eventually_nhdsWithin_iff.mp (WeierstrassEquations.eventually_notMem_lattice
          (WeierstrassSeries.periodPair hu hv) 0)] with x h1 h2
      by_cases h : x = 0
      · subst x
        rw [onL _ (Submodule.zero_mem _), hg0, zero_add]
      have hx : x ∉ lattice u v := h2 h
      rw [offL _ hx, h1 h, hRx x (mt (hz x).mp hx), one_div]
      ring
    exact (hg.differentiableAt.add hR.differentiableAt).congr_of_eventuallyEq eq
  have diff : Differentiable ℂ F := by
    intro x
    by_cases hx : x ∈ lattice u v
    · have e : F = fun y => F (y + -x) := funext fun y =>
        (periods y (-x) ((lattice u v).neg_mem hx)).symm
      have d : DifferentiableAt ℂ F (x + -x) := by simpa using zero
      rw [e]
      exact d.comp x (differentiableAt_id.add_const _)
    have hw := WeierstrassSeries.holomorphic u v hu hv
    have e : F =ᶠ[𝓝 x] weierstrassP u v + deriv (logDeriv f) :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∉ lattice u v from hw.1.mem_nhds hx) offL
    exact ((hw.2 x hx).add (logAnalytic hf (mt (hz x).mp hx)).deriv.differentiableAt
      ).congr_of_eventuallyEq e
  obtain ⟨k,hk⟩ := EntireEllipticConstant.entire_elliptic_constant u v hu hv F
    ⟨isOpen_univ, fun x _ => diff x⟩ periods
  rw [← offL _ hZ, ← hR0, ← onL 0 (Submodule.zero_mem _), hk, hk]

lemma scale (f : ℂ → ℂ) (h : ℂ) :
    deriv (fun x => f (h*x)) = fun x => h * deriv f (h*x) := by
  funext x
  exact deriv_comp_mul_left h f x

end TW

theorem thetaWeierstrass : Specs.thetaWeierstrass := by
  intro u v hu hv h f z hz
  let F := fun x => f (h*x)
  have hn : h ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hu
  have hu' : h*u = π := div_mul_cancel₀ _ hu
  have hv' : h*v = π*(v/u) := by dsimp [h]; ring
  have cls : Specs.simpleClass (v/u) 0 f := ThetaZeros.firstClass hv
  have zeros (x : ℂ) : F x = 0 ↔ x ∈ lattice u v := by
    change f (h*x) = 0 ↔ _
    rw [(cls _).1, LatticeGeometry.mem_lattice]
    constructor
    · rintro ⟨m,n,e⟩
      refine ⟨m,n,mul_left_cancel₀ hn ?_⟩
      rw [e, zero_add, ← hv', ← hu']
      ring
    · rintro ⟨m,n,rfl⟩
      refine ⟨m,n,?_⟩
      rw [zero_add, ← hv', ← hu']
      ring
  have dn : deriv f 0 ≠ 0 := (cls 0).2 (by
    simpa [F] using (zeros 0).mpr (Submodule.zero_mem _))
  have dF : deriv F 0 ≠ 0 := by
    unfold F
    simp only [TW.scale, mul_zero]
    exact mul_ne_zero hn dn
  have per : ∀ a ∈ ({u,v} : Set ℂ), ∃ c b : ℂ, c ≠ 0 ∧
      ∀ x, F (x+a) = c * exp (b*x) * F x := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨-1,0,by norm_num,fun x => ?_⟩
      unfold F
      rw [mul_add, hu']
      simpa [f] using (theta_realPeriod _ hv (h*x)).1
    · have ha' := Set.mem_singleton_iff.mp ha
      subst a
      refine ⟨-(nome (v/u))⁻¹, -2*I*h, neg_ne_zero.mpr (inv_ne_zero (exp_ne_zero _)), fun x => ?_⟩
      unfold F
      rw [mul_add, hv', mul_assoc (-2*I), neg_mul ((nome (v/u))⁻¹)]
      exact (theta_tauPeriod _ hv (h*x)).1
  have diff : Differentiable ℂ F :=
    (TW.entire hv).comp (f := fun x => h*x) (by fun_prop)
  have oddF (x : ℂ) : F (-x) = -F x := by
    unfold F
    rw [mul_neg]
    exact (theta_parity _ hv _).1
  have e := TW.comparison hu hv diff oddF zeros dF per z hz
  have c : deriv (deriv (deriv F)) 0 / (3 * deriv F 0) =
      h^2 * deriv (deriv (deriv f)) 0 / (3 * deriv f 0) := by
    unfold F
    rw [TW.scale, deriv_const_mul_field', TW.scale, deriv_const_mul_field',
      deriv_const_mul_field', TW.scale]
    simp only [mul_zero]
    field_simp
  have l : (fun w => -h * deriv f (h*w) / f (h*w)) = -logDeriv F := by
    funext w
    simp only [Pi.neg_apply, logDeriv_apply, F, TW.scale, neg_mul, neg_div]
  rw [l, deriv.neg, ← c, ← e]
  ring

end JointExpansions.AN14
