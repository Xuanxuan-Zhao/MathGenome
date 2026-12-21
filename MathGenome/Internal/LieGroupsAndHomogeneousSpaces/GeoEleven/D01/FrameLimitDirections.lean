import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameLimitDirections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameSecantField
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.KillingVelocities
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology
open Filter Set ContinuousLinearMap Bundle SmoothManifolds.MaximalFlowData
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.FrameInterpolation
open Specs.GeoEleven.FrameSecantField Specs.GeoEleven.KillingVelocities
open Specs.GeoEleven.FrameLimitDirections Specs.GeoEleven.IsometryFrames

namespace GeoEleven.FrameLimitDirections

noncomputable section

private theorem scaled_difference {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : ℕ → A} {a : ℕ → ℝ} {b w : A} {G : A → D} {L : A →L[ℝ] D}
    (ha : ∀ i, 0 < a i) (hs : Tendsto s atTop (𝓝 b))
    (hw : Tendsto (fun i => (a i)⁻¹ • (s i - b)) atTop (𝓝 w))
    (hG : HasFDerivAt G L b) :
    Tendsto (fun i => (a i)⁻¹ • (G (s i) - G b)) atTop (𝓝 (L w)) := by
  let err := fun i => G (s i) - G b - L (s i - b)
  have he : Tendsto (fun i => ‖s i - b‖⁻¹ • err i) atTop (𝓝 0) :=
    (hG.isLittleO.comp_tendsto hs).norm_right.tendsto_inv_smul_nhds_zero
  have hn : Tendsto (fun i => (a i)⁻¹ * ‖s i - b‖) atTop (𝓝 ‖w‖) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha _))] using hw.norm
  have hscaled : Tendsto (fun i => (a i)⁻¹ • err i) atTop (𝓝 0) := by
    simpa only [smul_zero] using (hn.smul he).congr (fun i => by
      by_cases h : s i = b
      · simp [err, h]
      · have hnz : ‖s i - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnz, mul_one])
  have hlin := (L.continuous.tendsto w).comp hw
  simpa only [Function.comp_apply, map_smul, ← smul_add, err, sub_add_cancel, zero_add]
    using hscaled.add hlin

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "L" => E →L[ℝ] E
local notation "A" => E × L
local notation "B" => frameModel E
local notation "C" => 𝓘(ℝ, A)

open private smooth_chart_inverse from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameSecantField
open private spatialJacobian_hasDerivAt frameChart_apply from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.KillingVelocities
open private flow_smooth_at slice_smooth_at from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.KillingFlow

/-- The point and differential at the chart center, expressed in that chart. -/
private def coordinateJet (p : M) (Q : M → M) : A :=
  let k := extChartAt I p
  (k (Q p), fderiv ℝ (fun y => k (Q (k.symm y))) (k p))

omit [FiniteDimensional ℝ E] in
private theorem coordinateJet_derivative (p : M) {Q : M → M}
    (hQ : MDifferentiableAt I I Q p) (hq : Q p ∈ (extChartAt I p).source) :
    (coordinateJet p Q).2 =
      (show L from mfderiv I I (extChartAt I p) (Q p)).comp (show L from mfderiv I I Q p) := by
  let k := extChartAt I p
  let z := k p
  have hp : p ∈ k.source := mem_extChartAt_source p
  have hkp : k.symm z = p := k.left_inv hp
  have hki := (smooth_chart_inverse I p (k.map_source hp)).mdifferentiableAt (by simp)
  have hk := mdifferentiableAt_extChartAt («I» := I) (show Q p ∈ (chartAt E p).source by
    rwa [← extChartAt_source I])
  have hInv : (show L from mfderiv I I k.symm z) = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm («I» := I) (x := p)
    rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hm : MDifferentiableAt I I (k ∘ Q) (k.symm z) := by rw [hkp]; exact hk.comp p hQ
  have hh := mfderiv_comp z hm hki
  rw [mfderiv_eq_fderiv, hkp, mfderiv_comp p hk hQ] at hh
  let D : L := mfderiv I I k (Q p)
  let T : L := mfderiv I I Q p
  change (coordinateJet p Q).2 = D.comp T
  calc
    _ = (D.comp T).comp (show L from mfderiv I I k.symm z) := hh
    _ = _ := by rw [hInv, comp_id]

/-- Evaluate the pullback of the metric on fixed vectors using a coordinate jet. -/
private def metricOnJet (g : RiemannianMetricData (M := M) I)
    (p : M) (b c : E) (j : A) : ℝ :=
  g.inner.inFrame p ((extChartAt I p).symm j.1) (j.2 b) (j.2 c)

omit [FiniteDimensional ℝ E] in
private theorem metricOnJet_eq (g : RiemannianMetricData (M := M) I)
    (p : M) (b c : E) {Q : M → M}
    (hQ : MDifferentiableAt I I Q p) (hq : Q p ∈ (extChartAt I p).source) :
    metricOnJet g p b c (coordinateJet p Q) =
      Specs.GeoEleven.RiemannianDefs.pullbackTangentFormValue («I» := I) (J := I) Q g.inner p b c := by
  let k := extChartAt I p
  let e := trivializationAt E (TangentSpace I) p
  have hsrc : Q p ∈ (chartAt E p).source := by rwa [← extChartAt_source I]
  have he : Q p ∈ e.baseSet := hsrc
  have hD := TangentBundle.continuousLinearMapAt_trivializationAt («I» := I) hsrc
  have hB (v : E) : (coordinateJet p Q).2 v =
      e.continuousLinearMapAt ℝ (Q p) (mfderiv I I Q p v) := by
    rw [coordinateJet_derivative p hQ hq]
    change mfderiv I I k (Q p) (mfderiv I I Q p v) = _
    rw [← hD]
    rfl
  unfold metricOnJet
  rw [hB, hB]
  change g.inner.inFrame p (k.symm (k (Q p))) _ _ = _
  rw [k.left_inv hq]
  simp only [TangentBilinearForm.inFrame, pullbackBilinear, flip_apply, comp_apply]
  change g.inner (Q p)
    (e.symmL ℝ (Q p) (e.continuousLinearMapAt ℝ (Q p) (mfderiv I I Q p b)))
    (e.symmL ℝ (Q p) (e.continuousLinearMapAt ℝ (Q p) (mfderiv I I Q p c))) = _
  rw [e.symmL_continuousLinearMapAt he, e.symmL_continuousLinearMapAt he]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem metricOnJet_differentiable (g : RiemannianMetricData (M := M) I)
    (p : M) (b c : E) :
    DifferentiableAt ℝ (metricOnJet g p b c)
      (extChartAt I p p, ContinuousLinearMap.id ℝ E) := by
  let k := extChartAt I p
  let j : A := (k p, ContinuousLinearMap.id ℝ E)
  have hi := (smooth_chart_inverse I p (mem_extChartAt_target p)).comp j
    contDiff_fst.contMDiff.contMDiffAt
  have hb : ContMDiffAt C 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun o : A => g.inner.inFrame p (k.symm o.1)) j := by
    refine (g.smooth p).comp_of_eq hi ?_
    exact k.left_inv (mem_extChartAt_source p)
  have hj (v : E) : ContDiffAt ℝ ∞ (fun o : A => o.2 v) j :=
    (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp j contDiff_snd.contDiffAt
  exact (hb.contDiffAt.clm_apply (hj b) |>.clm_apply (hj c)).differentiableAt (by simp)

variable [T2Space M] [SecondCountableTopology M]

set_option maxHeartbeats 700000 in
/-- The local flow of a smooth field has the same linearized coordinate jet
as the secants whose limit is that field. -/
private theorem flow_coordinateJet {V : ∀ q : M, TangentSpace I q}
    (hV : SmoothField I V) {F : CurveFamily M}
    (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F) (p : M) :
    HasDerivAt (fun t => coordinateJet p (fun q => F.curve q t))
      (fieldInChart p V (extChartAt I p p), fderiv ℝ (fieldInChart p V) (extChartAt I p p)) 0 := by
  let k := extChartAt I p
  let z := k p
  let G : ℝ × E → E := fun r => k (F.curve (k.symm r.2) r.1)
  have hp := mem_extChartAt_source («I» := I) p
  have hz : z ∈ k.target := k.map_source hp
  have hkp : k.symm z = p := k.left_inv hp
  have hsm {y : E} (hy : y ∈ k.target) : ContDiffAt ℝ ∞ G (0, y) := by
    let q := k.symm y
    have hin : ContMDiffAt 𝓘(ℝ, ℝ × E) ((R).prod I) ∞
        (fun r : ℝ × E => (r.1, k.symm r.2)) (0, y) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((smooth_chart_inverse I p hy).comp (0, y) contDiff_snd.contMDiff.contMDiffAt)
    have hflow := flow_smooth_at hV hF q 0 (hF q).1
    have hk : ContMDiffAt I I ∞ k (F.curve q 0) := by
      rw [(hF q).2.1]
      exact contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact k.map_target hy)
    exact (hk.comp (0, y) (hflow.comp (0, y) hin)).contDiffAt
  have htime {y : E} (hy : y ∈ k.target) :
      HasDerivAt (fun t => G (t, y)) (fieldInChart p V y) 0 := by
    let q := k.symm y
    have h0 := (hF q).1
    have ht := ((hF q).2.2.1 0 h0).hasMFDerivAt ((F.interval q).isOpen.mem_nhds h0)
    have hk : MDifferentiableAt I I k (F.curve q 0) := by
      rw [(hF q).2.1]
      exact mdifferentiableAt_extChartAt («I» := I) (by
        rw [← extChartAt_source I]; exact k.map_target hy)
    have hd' : HasFDerivAt (fun t => G (t, y))
        ((mfderiv I I k (F.curve q 0)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.curve q 0)))) 0 :=
      (hk.hasMFDerivAt.comp 0 ht).hasFDerivAt
    have hd := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := E) hd'
    change HasDerivAt (fun t => G (t, y))
      ((mfderiv I I k (F.curve q 0))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.curve q 0))) 1)) 0 at hd
    have hone : ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.curve q 0))) 1 = V (F.curve q 0) := by
      rw [smulRight_apply, one_apply_eq_self, one_smul]
    rw [hone, (hF q).2.1] at hd
    exact hd
  have hX : (fun y => fderiv ℝ G (0, y) (1, 0)) =ᶠ[𝓝 z] fieldInChart p V := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with y hy
    have h := ((hsm hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 y)) rfl
    exact h.unique (htime hy)
  have hJ := spatialJacobian_hasDerivAt ((hsm hz).of_le (by simp)) hX
  apply ((htime hz).prodMk hJ).congr_of_eventuallyEq
  have hd' : ∀ᶠ r in 𝓝 (0, z), DifferentiableAt ℝ G r :=
    (((hsm hz).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ hq => hq.differentiableAt (by simp))
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (t, z) :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hd'
  filter_upwards [hd] with t ht
  have hf := ht.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  refine Prod.ext ?_ hf.fderiv
  change k (F.curve p t) = k (F.curve (k.symm z) t)
  rw [hkp]

open Specs.GeoEleven.KillingFlow (isKillingValue)

set_option maxHeartbeats 700000 in
private theorem killing_of_secants (g : RiemannianMetricData (M := M) I)
    (f : ℕ → isometryGroupValue g) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (ha0 : Tendsto a atTop (𝓝 0))
    {V : ∀ q : M, TangentSpace I q} (hV : SmoothField I V)
    (hpoint : ∀ p : M, Tendsto (fun i => (f i).val p) atTop (𝓝 p))
    (hsec : ∀ p : M, Tendsto
      (fun i => (a i)⁻¹ • (coordinateJet p (f i).val -
        (extChartAt I p p, ContinuousLinearMap.id ℝ E))) atTop
      (𝓝 (fieldInChart p V (extChartAt I p p), fderiv ℝ (fieldInChart p V) (extChartAt I p p)))) :
    isKillingValue g V := by
  refine ⟨hV, ?_⟩
  intro X Y hX hY p
  obtain ⟨F, hF⟩ := SmoothFlows.maximalFamily_exists V hV
  let k := extChartAt I p
  let j : A := (k p, ContinuousLinearMap.id ℝ E)
  let D : A := (fieldInChart p V (k p), fderiv ℝ (fieldInChart p V) (k p))
  let s : ℕ → A := fun i => coordinateJet p ((f i).val : M → M)
  let b : E := X p
  let c : E := Y p
  let G := metricOnJet g p b c
  have hsec' : Tendsto (fun i => (a i)⁻¹ • (s i - j)) atTop (𝓝 D) := hsec p
  have hs : Tendsto s atTop (𝓝 j) := by
    have he := (ha0.smul hsec').add (tendsto_const_nhds (x := j))
    simpa only [zero_smul, zero_add, smul_smul, mul_inv_cancel₀ (ha _).ne',
      one_smul, sub_add_cancel] using he
  have hG : HasFDerivAt G (fderiv ℝ G j) j := (metricOnJet_differentiable g p b c).hasFDerivAt
  -- The derivative of the scalar pullback evaluation kills the limit jet,
  -- since the evaluation is constant on the isometry sequence.
  have hmetricLimit := scaled_difference ha hs hsec' hG
  have hp : p ∈ k.source := mem_extChartAt_source p
  have hId : coordinateJet p (id : M → M) = j := by
    refine Prod.ext rfl ?_
    change fderiv ℝ (fun y => k (k.symm y)) (k p) = ContinuousLinearMap.id ℝ E
    have he : (fun y => k (k.symm y)) =ᶠ[𝓝 (k p)] id := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds (k.map_source hp)] with y hy
      exact k.right_inv hy
    rw [he.fderiv_eq, fderiv_id]
  have hG0 : G j = g.inner p (X p) (Y p) := by
    calc
      G j = G (coordinateJet p id) := congrArg G hId.symm
      _ = _ := (metricOnJet_eq g p b c mdifferentiableAt_id hp).trans (by
        change g.inner p (mfderiv I I id p (X p)) (mfderiv I I id p (Y p)) = _
        rw [mfderiv_id]
        rfl)
  have hc : ∀ᶠ i in atTop, G (s i) = G j := by
    filter_upwards [(hpoint p).eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with i hi
    have hQ := ((f i).val.contMDiff p).mdifferentiableAt (by simp)
    rw [show G (s i) = _ from metricOnJet_eq g p b c hQ hi, hG0]
    exact congrArg (fun form : TangentBilinearForm (M := M) I => form p (X p) (Y p)) (f i).property
  have hZero : fderiv ℝ G j D = 0 := by
    apply tendsto_nhds_unique hmetricLimit
    exact tendsto_const_nhds.congr' (hc.mono fun i hi => by simp [hi])
  have hinit : (fun q => F.curve q 0) = id := funext fun q => (hF q).2.1
  let α : ℝ → A := fun t => coordinateJet p (fun q => F.curve q t)
  have hα : HasDerivAt α D 0 := flow_coordinateJet hV hF p
  have hG' : HasFDerivAt G (fderiv ℝ G j) (α 0) := by
    rw [show α 0 = j from congrArg (coordinateJet p) hinit |>.trans hId]
    exact hG
  have ht := hG'.comp_hasDerivAt 0 hα
  rw [hZero] at ht
  have hcurve := ((hF p).2.2.1 0 (hF p).1).hasMFDerivAt
    ((F.interval p).isOpen.mem_nhds (hF p).1)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), F.curve p t ∈ k.source :=
    hcurve.continuousAt.tendsto.eventually (by rw [(hF p).2.1]; exact (isOpen_extChartAt_source p).mem_nhds hp)
  apply (KillingFlow.pullback_derivative_zero g V X Y hV hX hY F hF p).unique
  apply ht.congr_of_eventuallyEq
  filter_upwards [hnear, (F.interval p).isOpen.mem_nhds (hF p).1] with t hkt htime
  exact (metricOnJet_eq g p b c
    ((slice_smooth_at hV hF p t htime).mdifferentiableAt (by simp)) hkt).symm

set_option maxHeartbeats 900000 in
theorem limitDirection_mem : limitDirection_memType := by
  intro E M _ _ _ _ _ _ _ _ _ g _ h u S J f v w hj hv
  dsimp only
  intro ha hw
  let κ := extChartAt (frameModel E) u
  let a := fun i => ‖κ (v i) - κ u‖
  obtain ⟨V, hV, hsec, _, hjet⟩ := FrameSecantField.secantField g h u f v w hj hv ha hw
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have ht : Tendsto (fun i => κ (v i)) atTop (𝓝 (κ u)) :=
      (continuousAt_extChartAt («I» := frameModel E) u).tendsto.comp hv
    simpa only [a, Function.comp_apply, sub_self, norm_zero] using
      (ht.sub (tendsto_const_nhds (x := κ u))).norm
  have hf (p : M) : Tendsto (fun i => (f i).val p) atTop (𝓝 p) := by
    obtain ⟨U, W, Φ, hU, hu, hW, hp, hΦ, _⟩ := FrameInterpolation.localInterpolation g h u p
    have hsm := (hΦ.1 (u, p) ⟨hu, hp⟩).contMDiffAt ((hU.prod hW).mem_nhds ⟨hu, hp⟩)
    have hcont : ContinuousAt (fun b => Φ (b, p)) u :=
      (hsm.comp u (contMDiffAt_id.prodMk contMDiffAt_const)).continuousAt
    have ht : Tendsto (fun i => Φ (v i, p)) atTop (𝓝 (Φ (u, p))) := hcont.tendsto.comp hv
    rw [hΦ.2.1 p hp] at ht
    apply ht.congr'
    filter_upwards [hv.eventually (hU.mem_nhds hu)] with i hi
    exact hΦ.2.2 (f i) (v i) (hj i) hi p hp
  have hKill : isKillingValue g V := by
    apply killing_of_secants g f a ha ha0 hV hf
    intro p
    have hp := mem_extChartAt_source («I» := 𝓘(ℝ, E)) p
    have hs := hsec p p hp
    have hk := (extChartAt 𝓘(ℝ, E) p).left_inv hp
    dsimp only at hs
    simpa only [coordinateJet, Prod.mk_sub_mk, Prod.smul_mk, hk] using hs.1.prodMk_nhds hs.2
  let Vs : SmoothFields E M := ⟨V, hV⟩
  refine ⟨Vs, (S.property Vs).mpr hKill, ?_⟩
  rw [J.property]
  let p := u.val.1
  let k := extChartAt 𝓘(ℝ, E) p
  have hκ := smooth_chart_inverse (frameModel E) u (mem_extChartAt_target u)
  have hnear : ∀ᶠ b in 𝓝 (κ u), (κ.symm b).val.1 ∈ k.source := by
    have ht := (((FrameCharts.frameProjection_smooth h).1.continuous.continuousAt).comp
      hκ.continuousAt).tendsto
    exact ht.eventually (by
      change k.source ∈ 𝓝 (κ.symm (κ u)).val.1
      rw [κ.left_inv (mem_extChartAt_source u)]
      exact extChartAt_source_mem_nhds («I» := 𝓘(ℝ, E)) p)
  -- The full-frame chart is the base-chart expression of the first jet.
  have hchart : (fun b => frameInChart p (κ.symm b).val) =ᶠ[𝓝 (κ u)] id := by
    filter_upwards [hnear, (isOpen_extChartAt_target u).mem_nhds (mem_extChartAt_target u)]
      with b hb hb'
    exact (frameChart_apply u (κ.symm b) hb).symm.trans (κ.right_inv hb')
  have hw' : w = velocityCoordinates u Vs := by
    change fderiv ℝ (fun b => frameInChart p (κ.symm b).val) (κ u) w = _ at hjet
    rwa [hchart.fderiv_eq, fderiv_id, id_apply] at hjet
  exact congrArg (mfderiv (𝓘(ℝ, E × (E →L[ℝ] E))) (frameModel E) κ.symm (κ u)) hw'.symm

end
end GeoEleven.FrameLimitDirections
