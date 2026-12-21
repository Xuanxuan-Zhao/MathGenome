import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.KillingFlow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FlowBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Bundle ContinuousLinearMap
open scoped ContDiff Manifold Topology
open SmoothManifolds.MaximalFlowData
open Specs.GeoEleven.KillingFlow

set_option linter.unusedSectionVars false

namespace GeoEleven.KillingFlow

noncomputable abbrev lieMetric : lieMetricType := @lieMetricValue
abbrev isKilling : isKillingType := @isKillingValue
abbrev preservesMetric : preservesMetricType := @preservesMetricValue

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "MI" => 𝓘(ℝ, E)
local notation "RI" => 𝓘(ℝ, ℝ)

variable {V X Y : ∀ p : M, TangentSpace 𝓘(ℝ, E) p} {F : CurveFamily M}

private theorem smooth_extension (p : M) (v : TangentSpace MI p) :
    ∃ X : ∀ q : M, TangentSpace MI q, SmoothField MI X ∧ X p = v := by
  let b : SmoothBumpFunction MI p := Classical.choice inferInstance
  let X := FiberBundle.extend E v
  let e := trivializationAt E (TangentSpace MI) p
  let w := (e ⟨p, v⟩).2
  have hX : ContMDiffOn MI (MI).tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle MI M))
      (chartAt E p).source := by
    intro q hq
    have he : q ∈ e.baseSet := hq
    rw [e.contMDiffWithinAt_section _ he]
    have hEq (z : M) (hz : z ∈ (chartAt E p).source) :
        (e ⟨z, X z⟩).2 = w := by
      change (e ⟨z, e.symm z w⟩).2 = w
      rw [e.apply_mk_symm (show z ∈ e.baseSet from hz)]
    exact (contMDiffWithinAt_const (c := w)).congr hEq (hEq q hq)
  refine ⟨fun q => b q • X q, ?_, ?_⟩
  · exact b.contMDiff.contMDiffOn.smul_section_of_tsupport
      (chartAt E p).open_source b.tsupport_subset_chartAt_source hX
  · simp [X, FiberBundle.extend_apply_self]

private theorem metric_pair_smooth (g : RiemannianMetricData (M := M) MI)
    (hX : SmoothField MI X) (hY : SmoothField MI Y) :
    ContMDiff MI RI ∞ (fun q => g.inner q (X q) (Y q)) := by
  intro p
  let e := trivializationAt E (TangentSpace MI) p
  have hXp := (contMDiffAt_section p).mp (hX p)
  have hYp := (contMDiffAt_section p).mp (hY p)
  refine (((g.smooth p).clm_apply hXp).clm_apply hYp).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace MI) p)]
    with q hq
  change g.inner q (X q) (Y q) = g.inner.inFrame p q (e ⟨q, X q⟩).2 (e ⟨q, Y q⟩).2
  simp only [TangentBilinearForm.inFrame, pullbackBilinear, flip_apply, comp_apply]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hq (X q),
    ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hq (Y q),
    e.symmL_continuousLinearMapAt hq, e.symmL_continuousLinearMapAt hq]

private theorem integral_pair_derivative (g : RiemannianMetricData (M := M) MI)
    (hX : SmoothField MI X) (hY : SmoothField MI Y)
    {γ : ℝ → M} {t : ℝ} (hγ : HasMFDerivAt RI MI γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)))) :
    HasDerivAt (fun s => g.inner (γ s) (X (γ s)) (Y (γ s)))
      (show ℝ from mfderiv MI RI (fun q => g.inner q (X q) (Y q)) (γ t) (V (γ t))) t := by
  have h := ((metric_pair_smooth g hX hY (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  let d : TangentSpace MI (γ t) →L[ℝ] TangentSpace RI (g.inner (γ t) (X (γ t)) (Y (γ t))) :=
    mfderiv MI RI (fun q => g.inner q (X q) (Y q)) (γ t)
  let D : ℝ →L[ℝ] ℝ := d.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)))
  have hd : HasFDerivAt (fun r => g.inner (γ r) (X (γ r)) (Y (γ r))) D t :=
    (h.comp t hγ).hasFDerivAt
  have hOne : ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) 1 = V (γ t) := by
    rw [smulRight_apply, one_apply_eq_self, one_smul]
  have hh := HasFDerivAt.hasDerivAt (F := ℝ) hd
  change HasDerivAt (fun r => g.inner (γ r) (X (γ r)) (Y (γ r)))
    (show ℝ from d (((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t))) 1)) t at hh
  rwa [hOne] at hh

theorem speed_constant : speed_constantType := by
  intro E M _ _ _ _ _ _ _ _ g V hV U γ hγ s hs t ht
  let f : ℝ → ℝ := fun r => g.inner (γ r) (V (γ r)) (V (γ r))
  have hz (r : ℝ) (hr : r ∈ U.carrier) : HasDerivAt f 0 r := by
    have h := integral_pair_derivative g hV.1 hV.1
      ((hγ r hr).hasMFDerivAt (U.isOpen.mem_nhds hr))
    have hzero := hV.2 V V hV.1 hV.1 (γ r)
    unfold lieMetricValue at hzero
    simp only [Specs.GeoEleven.Fields.fieldBracketValue, VectorField.mlieBracket_self,
      Pi.zero_apply, map_zero, zero_apply, sub_zero] at hzero
    have hz0 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun q => g.inner q (V q) (V q)) (γ r) (V (γ r))) = 0 := by
      change (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun q => g.inner q (V q) (V q)) (γ r) (V (γ r))) - (0 : ℝ) = 0 at hzero
      rwa [sub_zero] at hzero
    rwa [hz0] at h
  apply congrArg Real.sqrt
  exact U.isOpen.is_const_of_deriv_eq_zero U.ordConnected.convex.isPreconnected
    (fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hz r hr).deriv) hs ht

private theorem flow_smooth_at (hV : SmoothField MI V) (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F)
    (p : M) (t : ℝ) (ht : t ∈ (F.interval p).carrier) :
    ContMDiffAt ((RI).prod MI) MI ∞ (flow F) (t, p) := by
  obtain ⟨hopen, hsmooth⟩ := SmoothFlows.domain_open_smooth V hV F hF
  exact (hsmooth _ ht).contMDiffAt (hopen.mem_nhds ht)

private theorem slice_smooth_at (hV : SmoothField MI V) (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F)
    (p : M) (t : ℝ) (ht : t ∈ (F.interval p).carrier) :
    ContMDiffAt MI MI ∞ (fun q => F.curve q t) p :=
  (flow_smooth_at hV hF p t ht).comp p (contMDiffAt_const.prodMk contMDiffAt_id)

private theorem pullback_eval (g : RiemannianMetricData (M := M) MI)
    {f : M → M} {p : M} (u v : TangentSpace MI p) :
    pullbackTangentForm f g.inner p u v =
      g.inner (f p) (mfderiv MI MI f p u) (mfderiv MI MI f p v) := rfl

private theorem pullback_flow_zero (g : RiemannianMetricData (M := M) MI)
    (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F) (p : M) :
    pullbackTangentForm (fun q => F.curve q 0) g.inner p = g.inner p := by
  have heq : (fun q => F.curve q 0) = id := funext fun q => (hF q).2.1
  rw [heq]
  ext v w
  rw [pullback_eval, mfderiv_id]
  rfl

private theorem pullback_flow_add (g : RiemannianMetricData (M := M) MI)
    (hV : SmoothField MI V) (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F)
    (p : M) (s t : ℝ) (hs : s ∈ (F.interval p).carrier)
    (hst : s + t ∈ (F.interval p).carrier) (u v : TangentSpace MI p) :
    pullbackTangentForm (fun q => F.curve q (s + t)) g.inner p u v =
      pullbackTangentForm (fun q => F.curve q t) g.inner (F.curve p s)
        (mfderiv MI MI (fun q => F.curve q s) p u)
        (mfderiv MI MI (fun q => F.curve q s) p v) := by
  obtain ⟨hopen, _⟩ := SmoothFlows.domain_open_smooth V hV F hF
  have hmem (r : ℝ) (hr : r ∈ (F.interval p).carrier) :
      ∀ᶠ q in 𝓝 p, r ∈ (F.interval q).carrier :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hr)
  have hlaw : (fun q => F.curve q (s + t)) =ᶠ[𝓝 p]
      (fun q => F.curve (F.curve q s) t) := by
    filter_upwards [hmem s hs, hmem (s + t) hst] with q hqs hqst
    exact ((SmoothFlows.lifespan_flow_law V hV F hF q s hqs).2 t hqst).symm
  have ht : t ∈ (F.interval (F.curve p s)).carrier := by
    rw [(SmoothFlows.lifespan_flow_law V hV F hF p s hs).1]
    exact hst
  simp only [pullback_eval]
  rw [hlaw.mfderiv_eq, (show (fun q => F.curve (F.curve q s) t) =
      (fun q => F.curve q t) ∘ (fun q => F.curve q s) from rfl),
    mfderiv_comp p ((slice_smooth_at hV hF _ _ ht).mdifferentiableAt (by simp))
      ((slice_smooth_at hV hF _ _ hs).mdifferentiableAt (by simp))]
  rw [hlaw.eq_of_nhds]
  rfl

private theorem forward_inverse_tangent (hV : SmoothField MI V) (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F)
    (p : M) (t : ℝ) (ht : t ∈ (F.interval p).carrier) (w : TangentSpace MI (F.curve p t)) :
    mfderiv MI MI (fun q => F.curve q t) p
      (tangentSpaceCast MI (F.curve (F.curve p t) (-t)) p
        (mfderiv MI MI (fun q => F.curve q (-t)) (F.curve p t) w)) = w := by
  let z := F.curve p t
  obtain ⟨hi, hl⟩ := SmoothFlows.lifespan_flow_law V hV F hF p t ht
  have hneg : -t ∈ (F.interval z).carrier := by
    rw [hi]
    simpa using (hF p).1
  have hback : F.curve z (-t) = p := by
    simpa [(hF p).2.1] using hl (-t) (by simpa using (hF p).1)
  obtain ⟨hopen, _⟩ := SmoothFlows.domain_open_smooth V hV F hF
  have hnhds : ∀ᶠ q in 𝓝 z, -t ∈ (F.interval q).carrier :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hneg)
  have heq : ((fun q => F.curve q t) ∘ (fun q => F.curve q (-t))) =ᶠ[𝓝 z] id := by
    filter_upwards [hnhds] with q hq
    simpa [(hF q).2.1] using
      (SmoothFlows.lifespan_flow_law V hV F hF q (-t) hq).2 t (by simpa using (hF q).1)
  have h := mfderiv_comp_of_eq
    ((slice_smooth_at hV hF p t ht).mdifferentiableAt (by simp))
    ((slice_smooth_at hV hF z (-t) hneg).mdifferentiableAt (by simp)) hback
  rw [heq.mfderiv_eq, mfderiv_id] at h
  let a : E := mfderiv MI MI (fun q => F.curve q (-t)) z w
  let forward (q : M) : E := mfderiv MI MI (fun q => F.curve q t) q a
  have hh : forward (F.curve z (-t)) = (w : E) :=
    (congrArg (fun A => A w) h).symm
  exact (congrArg forward hback).symm.trans hh

private theorem flow_pullback_differentiable (g : RiemannianMetricData (M := M) MI)
    (hV : SmoothField MI V) (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F) (p : M) :
    DifferentiableAt ℝ (fun t : ℝ =>
      (pullbackTangentForm (I := MI) (fun q => F.curve q t) g.inner).inFrame p p) 0 := by
  let e := trivializationAt E (TangentSpace MI) p
  have hinitp : F.curve p 0 = p := (hF p).2.1
  have h0 := (hF p).1
  have hcurve := ((hF p).2.2.1 0 h0).hasMFDerivAt ((F.interval p).isOpen.mem_nhds h0)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), F.curve p t ∈ e.baseSet :=
    hcurve.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds (by rw [hinitp]; exact mem_baseSet_trivializationAt E (TangentSpace MI) p))
  let A := inTangentCoordinates MI MI (fun _ : ℝ => p) (F.curve p)
    (fun t => mfderiv MI MI (fun q => F.curve q t) p) 0
  have hA : ContMDiffAt RI 𝓘(ℝ, E →L[ℝ] E) ∞ A 0 :=
    (flow_smooth_at hV hF p 0 h0).mfderiv (fun t q => F.curve q t)
      (fun _ : ℝ => p) contMDiffAt_const (by simp)
  have hparam : ContMDiffAt RI ((RI).prod MI) ∞ (fun t : ℝ => (t, p)) 0 :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have hcurvesmooth : ContMDiffAt RI MI ∞ (F.curve p) 0 := by
    change ContMDiffAt RI MI ∞ (flow F ∘ fun t : ℝ => (t, p)) 0
    exact (flow_smooth_at hV hF p 0 h0).comp 0 hparam
  have hB : ContMDiffAt RI 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun t => g.inner.inFrame p (F.curve p t)) 0 :=
    (show ContMDiffAt MI 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (g.inner.inFrame p)
        (F.curve p 0) by rw [hinitp]; exact g.smooth p).comp 0 hcurvesmooth
  let B := fun t => g.inner.inFrame p (F.curve p t)
  have hflip : ContDiff ℝ ∞ (fun C : E →L[ℝ] E →L[ℝ] ℝ => C.flip) :=
    by
      change ContDiff ℝ ∞ ⇑(flipₗᵢ ℝ E E ℝ).toLinearIsometry
      exact LinearIsometry.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
        (F := E →L[ℝ] E →L[ℝ] ℝ) (flipₗᵢ ℝ E E ℝ).toLinearIsometry
  have hBA : ContMDiffAt RI 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun t => ((B t).comp (A t)).flip) 0 :=
    hflip.comp_contMDiffAt (hB.clm_comp hA)
  have hAB : ContMDiffAt RI 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun t => pullbackBilinear (A t) (B t)) 0 :=
    hflip.comp_contMDiffAt (hBA.clm_comp hA)
  apply (hAB.congr_of_eventuallyEq ?_).contDiffAt.differentiableAt (by simp)
  filter_upwards [hnear] with t ht
  ext u v
  simp only [A, B, inTangentCoordinates, inCoordinates, hinitp, pullback_eval,
    TangentBilinearForm.inFrame, pullbackBilinear, flip_apply, comp_apply]
  rw [e.symmL_continuousLinearMapAt ht, e.symmL_continuousLinearMapAt ht]

/-- Differentiate a bilinear form on moving vectors and subtract their contributions. -/
private theorem hasDerivAt_fixed_arguments
    {P : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {x y : ℝ → E} {dx dy : E} {f : ℝ → ℝ} {df : ℝ}
    (hP : DifferentiableAt ℝ P 0) (hx : HasDerivAt x dx 0) (hy : HasDerivAt y dy 0)
    (hf : HasDerivAt f df 0) (he : (fun t => P t (x t) (y t)) =ᶠ[𝓝 (0 : ℝ)] f) :
    HasDerivAt (fun t => P t (x 0) (y 0)) (df - P 0 dx (y 0) - P 0 (x 0) dy) 0 := by
  have hdP : HasDerivAt P (deriv P 0) 0 :=
    DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) hP
  have hFirst := HasDerivAt.clm_apply (𝕜 := ℝ) (F := E) (G := E →L[ℝ] ℝ) hdP hx
  have hMoving := HasDerivAt.clm_apply (𝕜 := ℝ) (F := E) (G := ℝ) hFirst hy
  have hSum := (hMoving.congr_of_eventuallyEq he.symm).unique hf
  simp only [add_apply] at hSum
  have hDeriv : deriv P 0 (x 0) (y 0) = df - P 0 dx (y 0) - P 0 (x 0) dy := by
    rw [sub_right_comm]
    exact eq_sub_of_add_eq (eq_sub_of_add_eq hSum)
  have hFirstFixed := HasDerivAt.clm_apply (𝕜 := ℝ) (F := E) (G := E →L[ℝ] ℝ)
    hdP (hasDerivAt_const 0 (x 0))
  have hFixed := HasDerivAt.clm_apply (𝕜 := ℝ) (F := E) (G := ℝ)
    hFirstFixed (hasDerivAt_const 0 (y 0))
  simpa only [map_zero, add_zero, hDeriv] using hFixed

private theorem pullback_derivative_zero_aux (g : RiemannianMetricData (M := M) MI)
    (hV : SmoothField MI V) (hX : SmoothField MI X) (hY : SmoothField MI Y)
    (hF : Specs.GeoEleven.SmoothFlows.MaximalFamily V F) (p : M) :
    HasDerivAt (fun t : ℝ => pullbackTangentForm (fun q => F.curve q t) g.inner p (X p) (Y p))
      (lieMetric g V X Y p) 0 := by
  let e := trivializationAt E (TangentSpace MI) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace MI) p
  have hinit : (fun q => F.curve q 0) = id := funext fun q => (hF q).2.1
  have hinitp : F.curve p 0 = p := (hF p).2.1
  have h0 := (hF p).1
  have hcurve := ((hF p).2.2.1 0 h0).hasMFDerivAt ((F.interval p).isOpen.mem_nhds h0)
  let P : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t =>
    (pullbackTangentForm (I := MI) (fun q => F.curve q t) g.inner).inFrame p p
  have hP : DifferentiableAt ℝ P 0 := flow_pullback_differentiable g hV hF p
  let backVector (Z : ∀ q : M, TangentSpace MI q) (t : ℝ) : TangentSpace MI p :=
    tangentSpaceCast MI (F.curve (F.curve p t) (-t)) p
      (mfderiv MI MI (fun q => F.curve q (-t)) (F.curve p t) (Z (F.curve p t)))
  let back (Z : ∀ q : M, TangentSpace MI q) (t : ℝ) : E :=
    e.continuousLinearMapAt ℝ p (backVector Z t)
  have hback (Z : ∀ q : M, TangentSpace MI q) (hZ : SmoothField MI Z) :
      HasDerivAt (back Z) (e.continuousLinearMapAt ℝ p (fieldBracket MI V Z p)) 0 := by
    have h := FlowBracket.derivative_zero V Z hV hZ F hF p
    let c := extChartAt MI p
    have h' : HasDerivAt (fun t : ℝ => (show E from mfderiv MI MI c p
        (mfderiv MI MI (fun q => F.curve q (-t)) (F.curve p t) (Z (F.curve p t)))))
        (show E from mfderiv MI MI c p (fieldBracket MI V Z p)) 0 := h
    have hC : e.continuousLinearMapAt ℝ p = mfderiv MI MI c p :=
      TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source E p)
    change HasDerivAt (fun t => e.continuousLinearMapAt ℝ p (backVector Z t))
      (e.continuousLinearMapAt ℝ p (fieldBracket MI V Z p)) 0
    rw [hC]
    exact h'
  have hback0 (Z : ∀ q : M, TangentSpace MI q) :
      back Z 0 = e.continuousLinearMapAt ℝ p (Z p) := by
    have hVec : backVector Z 0 = Z p := by
      let eval (f : M → M) (q : M) : TangentSpace MI p :=
        tangentSpaceCast MI (f q) p (mfderiv MI MI f q (Z q))
      change eval (fun q => F.curve q (-(0 : ℝ))) (F.curve p 0) = Z p
      rw [neg_zero, hinit, hinitp]
      change tangentSpaceCast MI (id p) p (mfderiv MI MI id p (Z p)) = Z p
      rw [mfderiv_id]
      rfl
    exact congrArg (e.continuousLinearMapAt ℝ p) hVec
  have happly (t : ℝ) (u v : TangentSpace MI p) :
      P t (e.continuousLinearMapAt ℝ p u) (e.continuousLinearMapAt ℝ p v) =
        pullbackTangentForm (fun q => F.curve q t) g.inner p u v := by
    simp only [P, e, TangentBilinearForm.inFrame, pullbackBilinear, flip_apply, comp_apply]
    rw [e.symmL_continuousLinearMapAt hp, e.symmL_continuousLinearMapAt hp]
  have hpair : (fun t => P t (back X t) (back Y t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => g.inner (F.curve p t) (X (F.curve p t)) (Y (F.curve p t))) := by
    filter_upwards [(F.interval p).isOpen.mem_nhds h0] with t ht
    rw [show P t (back X t) (back Y t) = _ from happly t (backVector X t) (backVector Y t)]
    rw [pullback_eval g, forward_inverse_tangent hV hF p t ht, forward_inverse_tangent hV hF p t ht]
  have hscalar := integral_pair_derivative g hX hY hcurve
  have hfix := hasDerivAt_fixed_arguments hP (hback X hX) (hback Y hY) hscalar hpair
  have hterms (u v : TangentSpace MI p) :
      P 0 (e.continuousLinearMapAt ℝ p u) (e.continuousLinearMapAt ℝ p v) = g.inner p u v :=
    (happly 0 u v).trans (congrArg (fun b : TangentSpace MI p →L[ℝ] TangentSpace MI p →L[ℝ] ℝ =>
      b u v) (pullback_flow_zero g hF p))
  rw [hback0 X, hback0 Y, hterms (fieldBracket MI V X p) (Y p),
    hterms (X p) (fieldBracket MI V Y p)] at hfix
  have hD := congrArg (fun q : M => (show ℝ from
    mfderiv MI RI (fun z => g.inner z (X z) (Y z)) q (V q))) hinitp
  rw [hD] at hfix
  exact hfix.congr_of_eventuallyEq (Eventually.of_forall fun t => (happly t (X p) (Y p)).symm)


theorem pullback_derivative_zero : pullback_derivative_zeroType := by
  intro E M _ _ _ _ _ _ _ _ g V X Y hV hX hY F hF p
  exact pullback_derivative_zero_aux g hV hX hY hF p

theorem isKilling_iff_preservesMetric : isKilling_iff_preservesMetricType := by
  intro E M _ _ _ _ _ _ _ _ g V hV F hF
  constructor
  · intro hk p t ht
    ext u v
    let f : ℝ → ℝ := fun r => pullbackTangentForm (fun q => F.curve q r) g.inner p u v
    have hz (s : ℝ) (hs : s ∈ (F.interval p).carrier) : HasDerivAt f 0 s := by
      let z := F.curve p s
      let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q => F.curve q s) p
      obtain ⟨X, hX, hXu⟩ := smooth_extension z (D u)
      obtain ⟨Y, hY, hYv⟩ := smooth_extension z (D v)
      let k : ℝ → ℝ := fun r => pullbackTangentForm (fun q => F.curve q r) g.inner z (D u) (D v)
      have hk0 : HasDerivAt k 0 0 := by
        have hd := pullback_derivative_zero_aux g hV hX hY hF z
        have hkill : lieMetric g V X Y z = 0 := hk.2 X Y hX hY z
        rw [hkill, hXu, hYv] at hd
        exact hd
      have hshift : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
      have hkShift := hk0.comp_of_eq s hshift (sub_self s).symm
      simp only [zero_mul] at hkShift
      apply hkShift.congr_of_eventuallyEq
      filter_upwards [(F.interval p).isOpen.mem_nhds hs] with r hr
      have he : s + (r - s) = r := by ring
      have h := pullback_flow_add g hV hF p s (r - s) hs (by rwa [he]) u v
      simpa only [he, f, k, Function.comp_apply] using h
    have hconst := (F.interval p).isOpen.is_const_of_deriv_eq_zero
      (F.interval p).ordConnected.convex.isPreconnected
      (fun r hr => (hz r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hz r hr).deriv) ht (hF p).1
    exact hconst.trans (congrArg (fun b : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ =>
      b u v) (pullback_flow_zero g hF p))
  · intro h
    refine ⟨hV, fun X Y hX hY p => ?_⟩
    apply (pullback_derivative_zero_aux g hV hX hY hF p).unique
    refine (hasDerivAt_const 0 (g.inner p (X p) (Y p))).congr_of_eventuallyEq ?_
    filter_upwards [(F.interval p).isOpen.mem_nhds (hF p).1] with t ht
    exact congrArg (fun b : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ =>
      b (X p) (Y p)) (h p t ht)

end
end GeoEleven.KillingFlow
