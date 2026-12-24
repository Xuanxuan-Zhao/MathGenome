import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VelocityField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VelocityDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VelocityExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Weyl
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MotionQuotients
open Specs.YeChenExp.VelocityField
open private affine_of_subquadratic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorInvariance
open private holomorphic_weak_dbar weak_dbar_add_univ weak_dbar_ae_rhs from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse

private theorem velocity_equation {a c : ℂ} {r : ℝ} {h : ℂ → ℂ → ℂ} {V : ℂ → ℂ}
    (hc : c ∈ ball a r) (hm : IsPeriodicMotion (ball a r) c h)
    (horbit : ∀ s ∈ ball a r, ∀ z ∈ periodicLocus c, h s (f c z) = f s (h s z))
    (hdense : Dense (periodicLocus c)) (hV : Continuous V)
    (hext : EqOn V (motionVelocity h c) (periodicLocus c)) :
    ∀ z, V (f c z) = deriv (f c) z * V z + Complex.exp z := by
  have hf : Continuous (f c) := continuous_iff_continuousAt.mpr
    fun z => (hasDerivAt_f c z).continuousAt
  have hder : ∀ z, deriv (f c) z = f c z := fun z => (hasDerivAt_f c z).deriv
  have hclosed : IsClosed {z | V (f c z) = f c z * V z + Complex.exp z} :=
    isClosed_eq (hV.comp hf) ((hf.mul hV).add Complex.continuous_exp)
  have hsub : periodicLocus c ⊆ {z | V (f c z) = f c z * V z + Complex.exp z} := by
    intro z hz
    have hfz : f c z ∈ periodicLocus c := by
      obtain ⟨n, hn, he⟩ := hz
      change (f c)^[n] z = z at he
      exact ⟨n, hn, (iterate_succ_apply (f c) n z).symm.trans
        ((iterate_succ_apply' (f c) n z).trans (congrArg (f c) he))⟩
    have hz₀ := (hm.1 z hz).1
    have hdiff := (hm.1 z hz).2.2 c hc
    have hrhs := (hasDerivAt_id c).mul hdiff.hasDerivAt.cexp
    have hlocal : ∀ᶠ s in 𝓝 c, s ∈ ball a r := isOpen_ball.mem_nhds hc
    have hlt : HasDerivAt (fun s => h s (f c z)) _ c :=
      hrhs.congr_of_eventuallyEq (hlocal.mono fun s hs => horbit s hs z hz)
    change V (f c z) = f c z * V z + Complex.exp z
    rw [hext hfz, hext hz]
    change deriv (fun s => h s (f c z)) c = _
    rw [hlt.deriv, hz₀]
    change 1 * Complex.exp z + c * (Complex.exp z * deriv (fun s => h s z) c) =
      (c * Complex.exp z) * deriv (fun s => h s z) c + Complex.exp z
    ring
  intro z
  rw [hder]
  exact closure_minimal hsub hclosed (hdense z)

private theorem weak_dbar_add_const {V ν : ℂ → ℂ}
    (hw : HasWeakDbarOn univ V ν) (k : ℂ) :
    HasWeakDbarOn univ (fun z => V z + k) ν := by
  have hk : D12Complex.HolomorphicOn univ (fun _ : ℂ => k) :=
    ⟨isOpen_univ, fun _ _ => differentiableAt_const k⟩
  change HasWeakDbarOn univ (V + fun _ : ℂ => k) ν
  simpa only [add_zero] using weak_dbar_add_univ hw (holomorphic_weak_dbar hk)

private theorem weak_dbar_unique {V μ ν : ℂ → ℂ}
    (hμ : HasWeakDbarOn univ V μ) (hν : HasWeakDbarOn univ V ν) :
    μ =ᵐ[planeArea] ν := by
  apply ae_eq_of_integral_contDiff_smul_eq (locallyIntegrableOn_univ.mp hμ.2.2.1)
    (locallyIntegrableOn_univ.mp hν.2.2.1)
  intro g hg hgc
  let φ : ℂ → ℂ := fun z => (g z : ℂ)
  have hφ : IsWeakTest univ φ := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hg, ?_, subset_univ _⟩
    exact hgc.of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal (fun z hz => by
        by_contra hn
        exact hz (by simp [φ, notMem_support.mp (fun hs => hn (subset_tsupport _ hs))]))
        (isClosed_tsupport _)
  have he := (hμ.2.2.2 φ hφ).trans (hν.2.2.2 φ hφ).symm
  simpa [φ, Complex.real_smul, mul_comm] using he

private theorem affine_of_log_growth {V : ℂ → ℂ} (hV : Differentiable ℂ V)
    (hgrowth : ∃ A R : ℝ, 0 < A ∧ 1 < R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → ‖V z‖ ≤ A * ‖z‖ * Real.log ‖z‖) :
    ∃ b : ℂ, ∀ z : ℂ, V z = V 0 + b * z := by
  obtain ⟨A, R, hA, hR, hbound⟩ := hgrowth
  have hlimit : Tendsto (fun z : ℂ => V z / z ^ 2) (cobounded ℂ) (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlim := (hlog.comp (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul A
    apply squeeze_zero_norm' _ (by simpa using hlim)
    filter_upwards [tendsto_norm_cobounded_atTop (E := ℂ) (eventually_ge_atTop R)] with z hz
    change R ≤ ‖z‖ at hz
    have hpos : 0 < ‖z‖ := by linarith
    rw [norm_div, norm_pow]
    calc
      ‖V z‖ / ‖z‖ ^ 2 ≤ (A * ‖z‖ * Real.log ‖z‖) / ‖z‖ ^ 2 :=
        div_le_div_of_nonneg_right (hbound z hz) (sq_nonneg _)
      _ = A * (Real.log ‖z‖ / ‖z‖) := by field_simp [hpos.ne']
  exact ⟨dslope V 0 0, affine_of_subquadratic hV hlimit⟩

private theorem velocity_not_affine {c : ℂ} (hc : c ≠ 0) {V : ℂ → ℂ}
    (heq : ∀ z, V (f c z) = deriv (f c) z * V z + Complex.exp z) :
    ¬ ∃ b : ℂ, ∀ z : ℂ, V z = V 0 + b * z := by
  rintro ⟨b, hb⟩
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hτ : τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero
  have hfτ : f c τ = c := by simp [f, τ, Complex.exp_two_pi_mul_I]
  have hτeq := heq τ
  have h₀eq := heq 0
  rw [(hasDerivAt_f c τ).deriv, hfτ, hb τ] at hτeq
  simp only [τ, Complex.exp_two_pi_mul_I] at hτeq
  rw [(hasDerivAt_f c 0).deriv] at h₀eq
  simp only [f, Complex.exp_zero, mul_one] at h₀eq
  have hb₀ : b = 0 := by
    have h : c * (b * τ) = 0 := by linear_combination h₀eq - hτeq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)).resolve_right hτ
  have hconst (z : ℂ) : V z = V 0 := by simpa [hb₀] using hb z
  rw [hconst c] at h₀eq
  have hπ := heq ((Real.pi : ℂ) * Complex.I)
  rw [(hasDerivAt_f c _).deriv, hconst (f c _), hconst (_ * Complex.I)] at hπ
  simp only [f, Complex.exp_pi_mul_I] at hπ
  have hV₀ : V 0 = 0 := by
    linear_combination (1 / 2 : ℂ) * h₀eq + (1 / 2 : ℂ) * hπ
  simp [hV₀] at h₀eq

theorem motionVelocity_lineField : motionVelocity_lineField_type := by
  intro a r c h hc hc₀ hrep hm horbit
  have hJ : J c = univ := julia_eq_univ_of_all_periodic_repelling c hc₀ hrep
  have hP : Dense (periodicLocus c) := by
    have hd := repelling_periodic_dense hc₀
    change closure {z | ∃ n, Repelling c n z} = J c at hd
    rw [hJ] at hd
    intro z
    apply closure_mono (s := {z | ∃ n, Repelling c n z}) _ (hd.symm ▸ mem_univ z)
    rintro w ⟨n, hn⟩
    exact ⟨n, hn.1⟩
  obtain ⟨_, V, hV, hext, _, hgrowth, C, hC, hchord⟩ :=
    motionVelocity_extension a r c h hc hc₀ hrep hm
  have heq := velocity_equation hc hm horbit hP hV hext
  obtain ⟨ν, hν, _, hw⟩ := velocity_hasWeakDbar V C hV hC.le hchord
  have hhol : D12Complex.HolomorphicOn univ (f c) :=
    ⟨isOpen_univ, fun z _ => (hasDerivAt_f c z).differentiableAt⟩
  have hreg (z : ℂ) : deriv (f c) z ≠ 0 := by
    rw [(hasDerivAt_f c z).deriv]
    exact f_ne_zero hc₀ z
  have hshift : (fun z => V (f c z) / deriv (f c) z) = fun z => V z + c⁻¹ := by
    funext z
    rw [heq, (hasDerivAt_f c z).deriv]
    change ((c * Complex.exp z) * V z + Complex.exp z) / (c * Complex.exp z) = _
    field_simp [hc₀, Complex.exp_ne_zero]
  have hpull := WeakCoordinates.weak_vector_transition hhol
    (mapsTo_univ (f c) univ) (fun z _ => hreg z) hV.continuousOn hw
  rw [hshift] at hpull
  have hinv : Specs.YeChenExp.Field.InvariantCoefficient (f c) ν :=
    weak_dbar_unique hpull (weak_dbar_add_const hw c⁻¹)
  have hnonzero : ¬ ν =ᵐ[planeArea] 0 := by
    intro hzero
    have hentire := Weyl.holomorphic_of_continuous hV.continuousOn
      (weak_dbar_ae_rhs hw hzero)
    exact velocity_not_affine hc₀ heq
      (affine_of_log_growth (fun z => hentire.2 z (mem_univ z)) hgrowth)
  have hnonconst (z : ℂ) : ∃ w, f c w ≠ f c z := by
    by_contra! hn
    have he : f c = fun _ => f c z := funext hn
    exact hreg z (by rw [he, deriv_const])
  have hline := normalize_invariant (J c) (f c) ν hhol hnonconst hν.aemeasurable hnonzero
    (Eventually.of_forall fun z _ => hJ.symm ▸ mem_univ z) hinv
  exact ⟨V, ν, hV, hext, heq, hν, hw, hinv, hnonzero, hline⟩

end YeChenExp
