import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Flow
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FlowExist
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.C1Dependence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Complex

noncomputable section
open Set Filter D13Unified
open scoped Topology Interval

namespace YeChenII.Flow

open Specs.YeChenII.FlowExist Specs.YeChenII.Flow

theorem variationalEquation : VariationalEquation := by
  intro X hX
  exact ⟨Ch06.C1Dependence.isOpen_flowDomain X hX,
    Ch06.StateDerivative.maximal_domain_derivative X hX⟩

private theorem holomorphic_c1 {X : Field} (hX : DifferentiableOn ℂ (velocity X) X.domain) :
    C1 X :=
  (hX.contDiffOn X.isOpen_domain).restrict_scalars ℝ

private def complexMul (c : ℂ) : ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.toSpanSingleton ℂ c

private abbrev realMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.lsmul ℝ ℂ

@[simp] private theorem complexMul_apply (c w : ℂ) : complexMul c w = c * w := by
  change w * c = _
  exact mul_comm _ _

@[simp] private theorem realMul_apply (c w : ℂ) : realMul c w = c * w := rfl

private theorem restrict_complexMul (c : ℂ) : (complexMul c).restrictScalars ℝ = realMul c := by
  ext w
  simp

private theorem complex_deriv_as_real {f : ℂ → ℂ} {z c : ℂ} (h : HasDerivAt f c z) :
    HasFDerivAt f (realMul c) z := by
  rw [← restrict_complexMul]
  exact h.hasFDerivAt.restrictScalars ℝ

private theorem flow_complex_derivative {X : Field}
    (hX : DifferentiableOn ℂ (velocity X) X.domain) {t : ℝ} {x : ℂ}
    (hq : (t, x) ∈ flowDomain X) : ∃ c : ℂ, HasDerivAt (flow X t) c x := by
  change x ∈ X.domain ∧ t ∈ (timeInterval X x).carrier at hq
  let J := (timeInterval X x).carrier
  have hC1 := holomorphic_c1 hX
  have hvar := variationalEquation X hC1
  obtain ⟨hu, h0, _⟩ := Ch06.StateDerivative.flow_ivp X hC1 hq.1
  let b : ℝ → ℂ := fun r => deriv (velocity X) (flow X r x)
  have hb : ContinuousOn b J :=
    (hX.contDiffOn (n := 1) X.isOpen_domain).continuousOn_deriv_of_isOpen
      X.isOpen_domain le_rfl |>.comp hu.1.continuousOn hu.2.1
  -- A holomorphic field has a scalar complex variational equation.
  let c : ℝ → ℂ := fun r => Complex.exp (∫ u in (0 : ℝ)..r, b u)
  have hd (r : ℝ) (hr : r ∈ J) : HasDerivAt c (b r * c r) r := by
    have him : uIcc 0 r ⊆ J := (timeInterval X x).ordConnected.uIcc_subset h0 hr
    have hi := intervalIntegral.integral_hasDerivAt_right
      ((hb.mono him).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter (timeInterval X x).isOpen hb r hr)
      (hb.continuousAt ((timeInterval X x).isOpen.mem_nhds hr))
    have he := (complex_deriv_as_real (Complex.hasDerivAt_exp _)).comp_hasDerivAt r hi
    rw [realMul_apply, mul_comm] at he
    exact he
  let A : ℝ → ℂ →L[ℝ] ℂ := fun r => realMul (c r)
  have hAc : ContinuousOn A J := realMul.continuous.comp_continuousOn
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
  have hAi : A 0 = ContinuousLinearMap.id ℝ ℂ := by
    ext w
    simp [A, c]
  have hAd (r : ℝ) (hr : r ∈ J) :
      HasDerivAt A ((fderiv ℝ (velocity X) (flow X r x)).comp (A r)) r := by
    have hfield : DifferentiableAt ℂ (velocity X) (flow X r x) :=
      hX.differentiableAt (X.isOpen_domain.mem_nhds (hu.2.1 r hr))
    rw [(complex_deriv_as_real hfield.hasDerivAt).fderiv]
    have heq : (realMul (deriv (velocity X) (flow X r x))).comp (A r) =
        realMul (b r * c r) := by
      apply ContinuousLinearMap.ext
      intro w
      simp [A, b, mul_assoc]
    rw [heq]
    exact realMul.hasFDerivAt.comp_hasDerivAt r (hd r hr)
  have hAt := (hvar.2.2.2 x hq.1).2.2 A hAc hAi hAd hq.2
  have hreal : HasFDerivAt (flow X t) ((complexMul (c t)).restrictScalars ℝ) x := by
    rw [restrict_complexMul]
    change realMul (c t) = stateDerivative X t x at hAt
    rw [hAt]
    exact hvar.2.1 (t, x) hq
  refine ⟨c t, ?_⟩
  simpa only [complexMul_apply, mul_one] using (hasFDerivAt_of_restrictScalars ℝ hreal rfl).hasDerivAt

theorem holomorphicTimeMaps : HolomorphicTimeMaps := by
  intro X hX t x hx
  obtain ⟨c, hc⟩ := flow_complex_derivative hX hx
  exact hc.differentiableAt.differentiableWithinAt

theorem chartCompatibility : ChartCompatibility := by
  intro X Y hX hY U g hU _ hmap hg hfield x hx J hzero hJ hu
  obtain ⟨htraj, _, hinit, _⟩ := YeChenII.FlowExist.maximalTrajectory X hX x hx
  have hcomp : Trajectory Y J (fun t => g (flow X t x)) := by
    refine ⟨?_, fun t ht => hmap (hu ht), ?_⟩
    · exact ((hg.contDiffOn (n := 1) hU).restrict_scalars ℝ).comp (htraj.1.mono hJ) hu
    · intro t ht
      change HasDerivAt _ (velocity Y (g (flow X t x))) t
      rw [← hfield _ (hu ht)]
      have hg' := (hg.differentiableAt (hU.mem_nhds (hu ht))).hasDerivAt
      have hd : HasDerivAt (fun r => flow X r x) (velocity X (flow X t x)) t :=
        htraj.2.2 t (hJ ht)
      have h := (complex_deriv_as_real hg').comp_hasDerivAt t hd
      rw [realMul_apply] at h
      exact h
  have hgx : g x ∈ Y.domain := hmap (hinit ▸ hu hzero)
  have hstart : g (flow X 0 x) = g x := congrArg g hinit
  obtain ⟨hsub, heq⟩ := (YeChenII.FlowExist.maximalTrajectory Y hY _ hgx).2.2.2 J _ hcomp hzero hstart
  exact ⟨hsub, heq.symm⟩

private theorem flow_pushes_velocity
    {X : Field} (hX : C1 X) {x : ℂ} {t : ℝ} (hx : x ∈ X.domain)
    (ht : t ∈ (timeInterval X x).carrier) {c : ℂ} (hc : HasDerivAt (flow X t) c x) :
    c * velocity X x = velocity X (flow X t x) := by
  obtain ⟨hu, h0, hinit, _⟩ := YeChenII.FlowExist.maximalTrajectory X hX x hx
  have hin : HasDerivAt (fun s => flow X s x) (velocity X x) 0 := by
    simpa only [hinit] using hu.2.2 0 h0
  have hstart : HasDerivAt (fun s => flow X t (flow X s x)) (c * velocity X x) 0 := by
    have hi := (complex_deriv_as_real hc).comp_hasDerivAt_of_eq 0 hin hinit.symm
    rw [realMul_apply] at hi
    exact hi
  have htime : HasDerivAt (fun s => s + t) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const t
  have hfinal : HasDerivAt (fun s => flow X (s + t) x) (velocity X (flow X t x)) 0 := by
    simpa only [one_smul, Function.comp_def] using
      (hu.2.2 t ht).scomp_of_eq 0 htime (zero_add t).symm
  -- Differentiate the flow law with respect to the short initial time.
  have heq : (fun s => flow X t (flow X s x)) =ᶠ[𝓝 0] (fun s => flow X (s + t) x) := by
    have ht' : ∀ᶠ s : ℝ in 𝓝 0, s + t ∈ (timeInterval X x).carrier :=
      htime.continuousAt.eventually (by simpa using (timeInterval X x).isOpen.mem_nhds ht)
    filter_upwards [(timeInterval X x).isOpen.mem_nhds h0, ht'] with s hs hst
    have h := (YeChenII.FlowExist.flowLaw X hX x hx s hs).2 t
    exact h.2 (h.1.mpr hst)
  exact (hstart.congr_of_eventuallyEq heq.symm).unique hfinal

private theorem realMul_determinant (c : ℂ) : (realMul c).det = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply]
  rfl

theorem timeCoordinate : TimeCoordinate := by
  intro X hX V σ hV hσdomain hσ
  let Q : ℂ → ℝ × ℂ := fun z => (z.re, σ z.im)
  have hQ : ContinuousOn Q (Complex.im ⁻¹' V) :=
    Complex.continuous_re.continuousOn.prodMk
      ((show ContinuousOn σ V from fun v hv => (hσ v hv).continuousAt.continuousWithinAt).comp
        Complex.continuous_im.continuousOn (fun _ h => h))
  have hC1 := holomorphic_c1 hX
  have ho := (variationalEquation X hC1).1
  have hbox : IsOpen (boxDomain X V σ) := by
    exact hQ.isOpen_inter_preimage (hV.preimage Complex.continuous_im) ho
  refine ⟨hbox, ?_⟩
  intro z hz
  change z.im ∈ V ∧ (z.re, σ z.im) ∈ flowDomain X at hz
  let u := velocity X (flowBox X σ z)
  have hx := hσdomain hz.1
  have ht : z.re ∈ (timeInterval X (σ z.im)).carrier := hz.2.2
  have htder : HasDerivAt (fun t => flow X t (σ z.im)) u z.re :=
    (YeChenII.FlowExist.maximalTrajectory X hC1 _ hx).1.2.2 _ ht
  obtain ⟨c, hc⟩ := flow_complex_derivative hX hz.2
  have hpush := flow_pushes_velocity hC1 hx ht hc
  have hvder : HasDerivAt (fun v => flow X z.re (σ v)) (Complex.I * u) z.im := by
    have hd := (complex_deriv_as_real hc).comp_hasDerivAt z.im (hσ z.im hz.1)
    have he : realMul c (Complex.I * velocity X (σ z.im)) = Complex.I * u := by
      rw [realMul_apply, mul_left_comm, hpush]
    rw [he] at hd
    exact hd
  have hQd : DifferentiableAt ℝ Q z :=
    Complex.reCLM.differentiableAt.prodMk
      ((hσ z.im hz.1).differentiableAt.comp z Complex.imCLM.differentiableAt)
  have hd : DifferentiableAt ℝ (flowBox X σ) z := by
    have hf : DifferentiableAt ℝ (fun q : ℝ × ℂ => flow X q.1 q.2) (Q z) :=
      ((Ch06.C1Dependence.autonomous_joint_c1 X hC1).contDiffAt
        (ho.mem_nhds hz.2)).differentiableAt_one
    exact hf.comp z hQd
  let D := fderiv ℝ (flowBox X σ) z
  -- The two real directions determine the Fréchet derivative on ℂ.
  have hreal : D = realMul u := by
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
      have h := Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ)) |>.hasDerivAt
      change HasDerivAt (fun s : ℝ => (s : ℂ)) ((1 : ℝ) : ℂ) 0 at h
      rwa [Complex.ofReal_one] at h
    let p : ℝ → ℂ := fun s => z + (s : ℂ)
    let q : ℝ → ℂ := fun s => z + Complex.I * (s : ℂ)
    have hp : HasDerivAt p 1 0 := hof.const_add z
    have hq : HasDerivAt q Complex.I 0 := by
      have hd := (realMul Complex.I).hasFDerivAt.comp_hasDerivAt 0 hof
      simpa only [p, q, Function.comp_def, realMul_apply, mul_one] using hd.const_add z
    have hD1 : D 1 = u := by
      have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp [p] : z = p 0)
      have hcomp : (flowBox X σ) ∘ p = fun s => flow X (s + z.re) (σ z.im) := by
        funext s
        simp [flowBox, p, add_comm]
      rw [hcomp] at h
      exact h.unique (by
        simpa only [Function.comp_def, one_smul, id_eq] using htder.scomp_of_eq 0
          ((hasDerivAt_id (0 : ℝ)).add_const z.re) (zero_add z.re).symm)
    have hDI : D Complex.I = Complex.I * u := by
      have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by simp [q] : z = q 0)
      have hcomp : (flowBox X σ) ∘ q = fun s => flow X z.re (σ (s + z.im)) := by
        funext s
        simp [flowBox, q, Complex.mul_re, Complex.mul_im, add_comm]
      rw [hcomp] at h
      exact h.unique (by
        simpa only [Function.comp_def, one_smul, id_eq] using hvder.scomp_of_eq 0
          ((hasDerivAt_id (0 : ℝ)).add_const z.im) (zero_add z.im).symm)
    apply ContinuousLinearMap.ext
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simpa [Complex.real_smul, mul_comm] using (Complex.re_add_im w).symm
    calc
      D w = w.re • u + w.im • (Complex.I * u) := by
        conv_lhs => rw [hw]
        rw [map_add, map_smul, map_smul, hD1, hDI]
      _ = realMul u w := by
        conv_rhs => rw [hw]
        rw [map_add, map_smul, map_smul, realMul_apply, realMul_apply, mul_one, mul_comm u Complex.I]
  have hder : HasDerivAt (flowBox X σ) u z := by
    have hr : HasFDerivAt (flowBox X σ) ((complexMul u).restrictScalars ℝ) z := by
      rw [restrict_complexMul, ← hreal]
      exact hd.hasFDerivAt
    simpa only [complexMul_apply, mul_one] using
      (hasFDerivAt_of_restrictScalars ℝ hr rfl).hasDerivAt
  refine ⟨htder, hvder, hder, ?_, ?_⟩
  · change D.det = ‖u‖ ^ 2
    rw [hreal, realMul_determinant]
  · intro hu w
    change D w / u = w
    rw [hreal, realMul_apply, mul_comm, mul_div_cancel_right₀ _ hu]

end YeChenII.Flow
