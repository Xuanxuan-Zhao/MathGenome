import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApGroupFlow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApVariation

open Function Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace OrdinaryV89.ApGroupFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, ℝ)
local notation "𝔤" => GroupLieAlgebra I G

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem fieldC1 (X : 𝔤) :
    ContMDiff I (I).tangent 1
      (fun g : G ↦ (⟨g, mulInvariantVectorField X g⟩ : TangentBundle I G)) := by
  let : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  exact (contMDiff_mulInvariantVectorField X).of_le (by norm_num)

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem leftVelocity (X : 𝔤) (g y : G) :
    mfderiv I I (fun z : G ↦ g * z) y (mulInvariantVectorField X y) =
      mulInvariantVectorField X (g * y) := by
  have h₁ : MDifferentiableAt I I (fun z : G ↦ g * z) (y * 1) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h₂ : MDifferentiableAt I I (fun z : G ↦ y * z) 1 :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h := mfderiv_comp (I' := I) (1 : G) h₁ h₂
  have hc : (fun z : G ↦ g * z) ∘ (fun z : G ↦ y * z) = (fun z : G ↦ g * y * z) :=
    funext (fun _ ↦ (mul_assoc _ _ _).symm)
  rw [hc] at h
  change _ = (mfderiv I I (fun z : G ↦ g * z) (y * 1)).comp
    (mfderiv I I (fun z : G ↦ y * z) 1) at h
  rw [mul_one] at h
  exact (congrArg (fun L ↦ L X) h).symm

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem leftDeriv (X : 𝔤) (g : G) {γ : ℝ → G} {t : ℝ}
    (h : HasMFDerivAt J I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t)))) :
    HasMFDerivAt J I (fun s ↦ g * γ s) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (g * γ t))) := by
  have hl : MDifferentiableAt I I (fun z : G ↦ g * z) (γ t) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  refine (hl.hasMFDerivAt.comp t h).congr_mfderiv ?_
  ext1
  change (_ : E) = _
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, map_smul, leftVelocity]

private theorem globalCurveExists (X : 𝔤) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ IsMIntegralCurve γ (mulInvariantVectorField X) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
    (x₀ := (1 : G)) (fieldC1 X).contMDiffAt
  obtain ⟨ε, hε, hloc⟩ := isMIntegralCurveAt_iff'.mp hγ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hloc
  refine exists_isMIntegralCurve_of_isMIntegralCurveOn (fieldC1 X) hε (fun g ↦ ?_) 1
  refine ⟨fun t ↦ g * γ t, by simp [hγ0], fun t ht ↦ ?_⟩
  exact (leftDeriv X g ((hloc t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht))).hasMFDerivWithinAt

private noncomputable def curve (X : 𝔤) : ℝ → G := Classical.choose (globalCurveExists X)

private theorem curveZero (X : 𝔤) : curve X 0 = 1 :=
  (Classical.choose_spec (globalCurveExists X)).1

private theorem curveIntegral (X : 𝔤) : IsMIntegralCurve (curve X) (mulInvariantVectorField X) :=
  (Classical.choose_spec (globalCurveExists X)).2

private theorem curveUnique (X : 𝔤) {γ : ℝ → G}
    (h0 : γ 0 = 1) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) : γ = curve X :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (fieldC1 X) hγ (curveIntegral X) (h0.trans (curveZero X).symm)

private theorem curveAdd (X : 𝔤) (t s : ℝ) : curve X (t + s) = curve X t * curve X s := by
  have h₁ := (curveIntegral X).comp_add t
  have h₂ : IsMIntegralCurve (fun u ↦ curve X t * curve X u) (mulInvariantVectorField X) :=
    fun u ↦ leftDeriv X _ (curveIntegral X u)
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (fieldC1 X) h₁ h₂ (by simp [curveZero])
  simpa only [Function.comp_apply, add_comm s t] using congrFun heq s

private theorem curveScale (X : 𝔤) (a t : ℝ) : curve (a • X) t = curve X (t * a) := by
  have h : IsMIntegralCurve (curve X ∘ (· * a)) (mulInvariantVectorField (a • X)) := by
    rw [mulInvariantVectorField_smul]
    exact (curveIntegral X).comp_mul a
  exact (congrFun (curveUnique (a • X) (by simp [curveZero]) h) t).symm

/-- Apply the coordinate ODE theorem in standard finite-dimensional real coordinates. -/
private theorem smoothCoordinateSolution (f : E × E → E) {V K : Set E}
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f (V ×ˢ K)) (hK : IsOpen K)
    {y₀ X₀ : E} (hy₀ : y₀ ∈ V) (hX₀ : X₀ ∈ K) :
    ∃ (U : Set E) (T : ℝ) (x : E → ℝ → E), IsOpen U ∧ X₀ ∈ U ∧ 0 < T ∧
      ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ x p.1 p.2) (U ×ˢ Ioo (-T) T) ∧
      ∀ X ∈ U, x X 0 = y₀ ∧ ∀ t ∈ Ioo (-T) T,
        x X t ∈ V ∧ HasDerivAt (x X) (f (x X t, X)) t := by
  let e := (Module.finBasis ℝ E).equivFunL
  let V' := e.symm ⁻¹' V
  let K' := e.symm ⁻¹' K
  let F := fun p : (Fin (Module.finrank ℝ E) → ℝ) × (Fin (Module.finrank ℝ E) → ℝ) ↦ e (f (e.symm p.1, e.symm p.2))
  have hV' : IsOpen V' := hV.preimage e.symm.continuous
  have hK' : IsOpen K' := hK.preimage e.symm.continuous
  have hF : ContDiffOn ℝ ∞ F (V' ×ˢ K') :=
    e.contDiff.comp_contDiffOn (hf.comp
      ((e.symm.contDiff.comp contDiff_fst).prodMk (e.symm.contDiff.comp contDiff_snd)).contDiffOn
      (fun _ hp ↦ hp))
  have hy' : e y₀ ∈ V' := by simpa [V'] using hy₀
  have hX' : e X₀ ∈ K' := by simpa [K'] using hX₀
  obtain ⟨r, ρ, T, hr, hρ, hT, hB, z, hzs, hz, -⟩ :=
    ApVariation.smoothLocalSolution F (fun _ ↦ e y₀) (e X₀) V'
      ⟨V' ×ˢ K', hV'.prod hK', ⟨hy', hX'⟩, hF⟩
      ⟨univ, isOpen_univ, mem_univ _, contDiffOn_const⟩ (by simpa [hV'.interior_eq])
  let U := e ⁻¹' (Metric.ball (e X₀) ρ ∩ K')
  have hU : IsOpen U := (Metric.isOpen_ball.inter hK').preimage e.continuous
  have hmem : X₀ ∈ U := ⟨Metric.mem_ball_self hρ, hX'⟩
  have hTI : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
  have hsub : Ioo (-T) T ⊆ Icc (-T) T := Ioo_subset_Icc_self
  refine ⟨U, T, fun X t ↦ e.symm (z (e X) t), hU, hmem, hT, ?_, ?_⟩
  · exact e.symm.contDiff.comp_contDiffOn (hzs.comp
      ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨hp.1.1, hsub hp.2⟩))
  intro X hX
  obtain ⟨hzmap, hzeq⟩ := hz (e X) hX.1
  refine ⟨by simpa using congrArg e.symm (hzeq 0 (hsub hTI)), fun t ht ↦ ?_⟩
  refine ⟨hB (hzmap (hsub ht)), ?_⟩
  let q := fun s ↦ F (z (e X) s, e X)
  have hzcont : ContinuousOn (z (e X)) (Icc (-T) T) :=
    hzs.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨hX.1, hs⟩)
  have hq : ContinuousOn q (Icc (-T) T) :=
    hF.continuousOn.comp (hzcont.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hB (hzmap hs), hX.2⟩)
  have htn := isOpen_Ioo.mem_nhds ht
  have hqm : ContinuousAt q t := (hq.mono hsub).continuousAt htn
  have hqmeas : StronglyMeasurableAtFilter q (𝓝 t) :=
    ⟨Ioo (-T) T, htn, ((hq.mono hsub).aestronglyMeasurable measurableSet_Ioo)⟩
  have hqi : IntervalIntegrable q MeasureTheory.volume 0 t :=
    (hq.mono (uIcc_subset_Icc (hsub hTI) (hsub ht))).intervalIntegrable
  have hd := (intervalIntegral.integral_hasDerivAt_right hqi hqmeas hqm).const_add (e y₀)
  have hdz : HasDerivAt (z (e X)) (q t) t :=
    hd.congr_of_eventuallyEq (Filter.eventually_of_mem htn (fun s hs ↦ hzeq s (hsub hs)))
  simpa [q, F, Function.comp_def] using e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdz

set_option backward.isDefEq.respectTransparency false in
omit [T2Space G] in
private theorem smoothLocalCurve (X₀ : E) :
    ∃ (U : Set E) (T : ℝ) (γ : E → ℝ → G), IsOpen U ∧ X₀ ∈ U ∧ 0 < T ∧
      ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (fun p : E × ℝ ↦ γ p.1 p.2) (U ×ˢ Ioo (-T) T) ∧
      ∀ X ∈ U, γ X 0 = 1 ∧
        IsMIntegralCurveOn (γ X) (mulInvariantVectorField («I» := I) (G := G) (X : 𝔤)) (Ioo (-T) T) := by
  let c := extChartAt I (1 : G)
  let y₀ := c 1
  let m (p : E × E) := c (c.symm p.1 * c.symm p.2)
  let D : Set (E × E) := c.target ×ˢ c.target ∩
    (fun p : E × E ↦ c.symm p.1 * c.symm p.2) ⁻¹' c.source
  have hy : y₀ ∈ c.target := mem_extChartAt_target _
  have hcy : c.symm y₀ = 1 := c.left_inv (mem_extChartAt_source _)
  have hc : ContMDiffOn I I ∞ c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt («I» := I) (n := ∞) (x := (1 : G)))
  have hci : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_extChartAt_symm _
  have hmul : ContMDiffOn 𝓘(ℝ, E × E) I ∞
      (fun p : E × E ↦ c.symm p.1 * c.symm p.2) (c.target ×ˢ c.target) := by
    have hfst : MapsTo Prod.fst (c.target ×ˢ c.target) c.target := fun _ hp ↦ hp.1
    have hsnd : MapsTo Prod.snd (c.target ×ˢ c.target) c.target := fun _ hp ↦ hp.2
    exact (hci.comp contDiff_fst.contMDiff.contMDiffOn hfst).mul
      (hci.comp contDiff_snd.contMDiff.contMDiffOn hsnd)
  have hD : IsOpen D := hmul.continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target _).prod (isOpen_extChartAt_target _)) (isOpen_extChartAt_source _)
  have hm : ContDiffOn ℝ ∞ m D :=
    (hc.comp (hmul.mono inter_subset_left) (fun p hp ↦ hp.2)).contDiffOn
  let V : Set E := (fun y : E ↦ (y, y₀)) ⁻¹' D
  have hV : IsOpen V := hD.preimage (continuous_id.prodMk continuous_const)
  have hyV : y₀ ∈ V := by
    refine ⟨⟨hy, hy⟩, ?_⟩
    change c.symm y₀ * c.symm y₀ ∈ c.source
    rw [hcy, mul_one]
    exact mem_extChartAt_source _
  -- Differentiate chart multiplication in the second argument at the identity.
  let f (p : E × E) := fderiv ℝ m (p.1, y₀) (0, p.2)
  have hf : ContDiffOn ℝ ∞ f (V ×ˢ univ) :=
    ((hm.fderiv_of_isOpen hD (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).comp
      (contDiff_fst.prodMk contDiff_const).contDiffOn (fun p hp ↦ hp.1)).clm_apply
      ((contDiff_const.prodMk contDiff_snd).contDiffOn)
  obtain ⟨U, T, x, hU, hX, hT, hx, hode⟩ :=
    smoothCoordinateSolution f hV hf isOpen_univ hyV (mem_univ X₀)
  have hxTarget : MapsTo (fun p : E × ℝ ↦ x p.1 p.2) (U ×ˢ Ioo (-T) T) c.target :=
    fun p hp ↦ ((hode p.1 hp.1).2 p.2 hp.2).1.1.1
  refine ⟨U, T, fun X t ↦ c.symm (x X t), hU, hX, hT, hci.comp hx.contMDiffOn hxTarget, ?_⟩
  intro X hX
  refine ⟨by simpa only [(hode X hX).1] using hcy, fun t ht ↦ ?_⟩
  let y := x X t
  let g := c.symm y
  have hyD : (y, y₀) ∈ D := ((hode X hX).2 t ht).1
  have hyt : y ∈ c.target := hyD.1.1
  have hcig : MDifferentiableAt I I c.symm y :=
    (hci.contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hyt)).mdifferentiableAt (by simp)
  have hci1 : HasMFDerivAt I I c.symm y₀ (ContinuousLinearMap.id ℝ E) := by
    have hh := (hci.contMDiffAt ((isOpen_extChartAt_target _).mem_nhds hy)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hs := mfderivWithin_range_extChartAt_symm («I» := I) (x := (1 : G))
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hs
    exact hh.hasMFDerivAt.congr_mfderiv hs
  have hL : MDifferentiableAt I I (fun z : G ↦ g * z) (c.symm y₀) := by
    exact contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hc1 : MDifferentiableAt I I c (g * c.symm y₀) :=
    (hc.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds hyD.2)).mdifferentiableAt (by simp)
  have heq : f (y, X) = mfderiv I I c g (mulInvariantVectorField («I» := I) (G := G) (X : 𝔤) g) := by
    have h₁ := ((hm.contDiffAt (hD.mem_nhds hyD)).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt.comp y₀
      ((hasFDerivAt_const y₀ (c := y)).prodMk (hasFDerivAt_id y₀))
    have h₂ := (hc1.hasMFDerivAt.comp y₀ (hL.hasMFDerivAt.comp y₀ hci1)).hasFDerivAt
    have he := h₁.unique h₂
    have ha := congrArg (fun L : E →L[ℝ] E ↦ L X) he
    change f (y, X) = mfderiv I I c (g * c.symm y₀)
      (mfderiv I I (fun z : G ↦ g * z) (c.symm y₀) X) at ha
    rw [hcy, mul_one] at ha
    exact ha
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
    («I» := I) (x := (1 : G)) hyt
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  have hv := congrArg (fun L : E →L[ℝ] E ↦ L (mulInvariantVectorField («I» := I) (G := G) (X : 𝔤) g)) hinv
  have hd := hcig.hasMFDerivAt.comp t ((hode X hX).2 t ht).2.hasFDerivAt.hasMFDerivAt
  apply (hd.congr_mfderiv ?_).hasMFDerivWithinAt
  ext1
  simp only [ContinuousLinearMap.comp_apply, one_smul,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  have hspan : (ContinuousLinearMap.toSpanSingleton ℝ (f (y, X))) (1 : ℝ) = f (y, X) :=
    ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hh := congrArg (mfderiv I I c.symm y) hspan
  exact hh.trans (heq ▸ hv)

private theorem curveNatMul (X : 𝔤) (t : ℝ) (n : ℕ) :
    curve X ((n : ℝ) * t) = curve X t ^ n := by
  induction n with
  | zero => simp [curveZero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, curveAdd, ih, pow_succ]

private theorem expSmooth : ContMDiff I I ∞ (fun X : E ↦ curve (E := E) (G := G) (X : 𝔤) 1) := by
  intro X₀
  obtain ⟨U, T, γ, hU, hX, hT, hγ, hlocal⟩ := smoothLocalCurve (G := G) X₀
  -- The same number of short time steps works for every velocity in U.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hT
  let τ : ℝ := 1 / ((n : ℝ) + 1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ht : τ ∈ Ioo (-T) T := ⟨by linarith, hn⟩
  have hstep (X : E) (hXU : X ∈ U) : curve (E := E) (G := G) (X : 𝔤) τ = γ X τ := by
    obtain ⟨hzero, hode⟩ := hlocal X hXU
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith, hT⟩ (fieldC1 (X : 𝔤)) ((curveIntegral (X : 𝔤)).isMIntegralCurveOn _)
      hode ((curveZero (X : 𝔤)).trans hzero.symm) ht
  have hslice : ContMDiffOn I I ∞ (fun X : E ↦ γ X τ) U := by
    have hm : MapsTo (fun X : E ↦ (X, τ)) U (U ×ˢ Ioo (-T) T) :=
      fun _ hXU ↦ ⟨hXU, ht⟩
    refine hγ.comp ?_ hm
    exact (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
  have hscale : ((n + 1 : ℕ) : ℝ) * τ = 1 := by
    rw [Nat.cast_succ]
    exact mul_one_div_cancel (by positivity)
  have hp : ContMDiff I I ∞ (fun g : G ↦ g ^ (n + 1)) := contMDiff_pow _
  apply (hp.contMDiffAt.comp X₀ (hslice.contMDiffAt (hU.mem_nhds hX))).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hX] with X hx
  change curve (E := E) (G := G) (X : 𝔤) 1 = γ X τ ^ (n + 1)
  have hpow := curveNatMul (E := E) (G := G) (X : 𝔤) τ (n + 1)
  rw [hscale] at hpow
  exact hpow.trans (congrArg (fun g : G ↦ g ^ (n + 1)) (hstep X hx))

private theorem radialCurve (X : 𝔤) :
    (fun t : ℝ ↦ curve (t • X) 1) = curve X := by
  funext t
  rw [curveScale, one_mul]

theorem globalFlow : ApGroupFlowSpec.globalFlowExpected := by
  intro E _ _ _ G _ _ _ _ _ _
  let e (X : GroupLieAlgebra 𝓘(ℝ, E) G) := curve X 1
  have he0 : e 0 = 1 := by
    have hzero : IsMIntegralCurve (fun _ ↦ (1 : G))
        (mulInvariantVectorField (0 : GroupLieAlgebra 𝓘(ℝ, E) G)) :=
      isMIntegralCurve_const (by rw [mulInvariantVectorField, map_zero]; rfl)
    exact (congrFun (curveUnique 0 rfl hzero) 1).symm
  have hr (X : GroupLieAlgebra 𝓘(ℝ, E) G) : (fun t : ℝ ↦ e (t • X)) = curve X :=
    radialCurve X
  refine ⟨e, ⟨he0, expSmooth, ?_⟩, ?_⟩
  · intro X
    simp only [show ∀ t : ℝ, e (t • X) = curve X t from congrFun (hr X)]
    refine ⟨curveAdd X, fun g ↦ ?_⟩
    have h : IsMIntegralCurve (fun t ↦ g * curve X t) (mulInvariantVectorField X) :=
      fun t ↦ leftDeriv X g (curveIntegral X t)
    exact ⟨h, fun γ h0 hγ ↦ isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      (t₀ := 0) (fieldC1 X) hγ h (by simpa [curveZero] using h0)⟩
  · intro e' he'
    funext X
    have h := (he'.2.2 X).2 1
    have hrad : IsMIntegralCurve (fun t : ℝ ↦ e' (t • X)) (mulInvariantVectorField X) := by
      simpa only [one_mul] using h.1
    have heq := curveUnique X (by simpa using he'.1) hrad
    simpa only [one_smul] using congrFun heq 1

omit [FiniteDimensional ℝ E] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The exponential flow depends smoothly on time and its velocity together. -/
theorem smoothTimeVelocity {e : 𝔤 → G} (he : ApGroupFlowSpec.IsExponentialFlow e) :
    ContMDiff 𝓘(ℝ, ℝ × E) I ∞ (fun p : ℝ × E ↦ e (p.1 • p.2)) :=
  he.2.1.comp (contDiff_fst.smul contDiff_snd).contMDiff

open LocalUniformity

private theorem luExponential (N : NilpotentLieGroup) {e : N.Algebra → N.G}
    (he : ApGroupFlowSpec.IsExponentialFlow e) : N.IsExponential e := by
  refine ⟨he.1, fun X ↦ ⟨?_, ?_⟩⟩
  · apply (he.2.1.comp (contDiff_id.smul contDiff_const).contMDiff).of_le
    simp
  · intro t
    have h : IsMIntegralCurve (fun s : ℝ ↦ e (s • X)) (mulInvariantVectorField X) := by
      simpa only [one_mul] using ((he.2.2 X).2 1).1
    rw [(h t).mfderiv]
    exact one_smul ℝ _

private theorem luExponentialUnique (N : NilpotentLieGroup) {e e' : N.Algebra → N.G}
    (he : ApGroupFlowSpec.IsExponentialFlow e) (he' : N.IsExponential e') : e' = e := by
  funext X
  have hi : IsMIntegralCurve (fun s : ℝ ↦ e' (s • X)) (mulInvariantVectorField X) := by
    intro t
    have hd := ((he'.2 X).1.mdifferentiableAt (by norm_num)).hasMFDerivAt (x := t)
    refine hd.congr_mfderiv ?_
    ext1
    exact ((he'.2 X).2 t).trans (one_smul ℝ _).symm
  have heq := ((he.2.2 X).2 1).2 _ (by simpa using he'.1) hi
  simpa only [one_smul, one_mul] using congrFun heq 1

theorem nilpotentFlow : ApGroupFlowSpec.nilpotentFlowExpected := by
  have h (N : NilpotentLieGroup) : ApGroupFlowSpec.IsExponentialFlow N.exp := by
    obtain ⟨e, he, -⟩ := globalFlow (E := N.Model) (G := N.G)
    have hp : N.IsExponential N.exp := Classical.epsilon_spec ⟨e, luExponential N he⟩
    rwa [luExponentialUnique N he hp]
  refine ⟨h, ?_, ?_, fun N ↦ (h N).2.1⟩
  · intro N
    exact ⟨luExponential N (h N), fun e he ↦ luExponentialUnique N (h N) he⟩
  · intro N X
    let x : N.Model := X
    have hs : ContMDiff J 𝓘(ℝ, ℝ × N.Model) ∞ (fun t : ℝ ↦ (t, x)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    exact ⟨(smoothTimeVelocity (E := N.Model) (G := N.G) (h N)).comp hs, ((h N).2.2 X).1⟩

end OrdinaryV89.ApGroupFlow
