import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.FlowBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FieldBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.SmoothFlows
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter ContinuousLinearMap
open scoped ContDiff Manifold Topology
open SmoothManifolds.MaximalFlowData

namespace GeoEleven.FlowBracket

section Coordinate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pure state term vanishes because the time-zero map is locally the
identity. Symmetry of the second derivative gives the remaining mixed term. -/
private theorem inverseJacobian_derivative
    {G : ℝ × E → E} {z : E} {X : E → E}
    (hG : ContDiffAt ℝ 2 G (0, z))
    (hId : (fun w => G (0, w)) =ᶠ[𝓝 z] id)
    (hVelocity : (fun w => fderiv ℝ G (0, w) (1, 0)) =ᶠ[𝓝 z] X) :
    HasDerivAt
      (fun t : ℝ => (fderiv ℝ G (-t, G (t, z))).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (-fderiv ℝ X z) 0 := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let D := fderiv ℝ (fderiv ℝ G) (0,z)
  let R := (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip L
  have hD : HasFDerivAt (fderiv ℝ G) D (0,z) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hTime : HasDerivAt (fun t : ℝ => G (t,z)) (X z) 0 := by
    rw [← hVelocity.eq_of_nhds]
    exact hG.differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z))
  have hPath : HasDerivAt (fun t : ℝ => (-t, G (t,z))) (-1, X z) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.prodMk hTime
  have hInit : G (0,z) = z := hId.eq_of_nhds
  have hD' : HasFDerivAt (fderiv ℝ G) D ((fun t : ℝ => (-t,G (t,z))) 0) := by
    simpa only [neg_zero, hInit] using hD
  have hJ : HasDerivAt (fun t : ℝ => (fderiv ℝ G (-t,G (t,z))).comp L)
      (R (D (-1, X z))) 0 :=
    R.hasFDerivAt.comp_hasDerivAt 0 (hD'.comp_hasDerivAt 0 hPath)
  have hSpace : HasFDerivAt (fun w : E => fderiv ℝ G (0,w)) (D.comp L) z :=
    hD.comp z ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
  have hV := (hSpace.clm_apply (hasFDerivAt_const (1, (0 : E)) z))
    |>.congr_of_eventuallyEq hVelocity.symm
  have hJac : (fun w : E => (fderiv ℝ G (0, w)).comp L) =ᶠ[𝓝 z]
      (fun _ => ContinuousLinearMap.id ℝ E) := by
    have hPair : Tendsto (fun w : E => ((0 : ℝ), w)) (𝓝 z) (𝓝 (0, z)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    filter_upwards [hId.eventuallyEq_nhds,
      hPair.eventually (hG.eventually (by norm_num))] with w hw hGw
    have hs := (hGw.differentiableAt (by norm_num)).hasFDerivAt.comp w
      ((hasFDerivAt_const (0 : ℝ) w).prodMk (hasFDerivAt_id w))
    exact (hs.congr_of_eventuallyEq hw.symm).unique (hasFDerivAt_id w)
  have hSpaceJac : HasFDerivAt (fun w : E => (fderiv ℝ G (0,w)).comp L)
      (R.comp (D.comp L)) z := R.hasFDerivAt.comp z hSpace
  have hZero := (hSpaceJac.congr_of_eventuallyEq hJac.symm).unique
    (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) z)
  have heq : R (D (-1, X z)) = -fderiv ℝ X z := by
    ext v
    have hz := congrArg (fun A : E →L[ℝ] E →L[ℝ] E => A (X z) v) hZero
    change D (0, X z) (0, v) = 0 at hz
    have hs := (hG.isSymmSndFDerivAt (by norm_num)).eq (0, v) (1, 0)
    change D (0,v) (1,0) = D (1,0) (0,v) at hs
    have hv := congrArg (fun A : E →L[ℝ] E => A v) hV.fderiv
    have hv' : fderiv ℝ X z v = D (0,v) (1,0) := by
      simpa only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, zero_apply, add_zero, map_zero, zero_add,
        ContinuousLinearMap.inr_apply, L] using hv
    change D (-1, X z) (0,v) = -(fderiv ℝ X z v)
    rw [hv', hs]
    have he : ((-1 : ℝ), X z) = -(1, (0 : E)) + (0, X z) := by simp
    rw [he, map_add, map_neg]
    simp only [add_apply, neg_apply, hz, add_zero]
  rwa [heq] at hJ

end Coordinate

section Manifold

open private contMDiffAt_inverseChart chartField_apply differentiableAt_chartField from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FieldBracket

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem derivative_zero : Specs.GeoEleven.FlowBracket.derivative_zeroType := by
  intro E M _ _ _ _ _ _ _ _ X Y hX hY F hF p
  let c := extChartAt 𝓘(ℝ, E) p
  let z := c p
  let G : ℝ × E → E := fun q => c (F.curve (c.symm q.2) q.1)
  let Xc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm X
  let Yc : E → E := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm Y
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hz : z ∈ c.target := c.map_source hp
  have hcz : c.symm z = p := c.left_inv hp
  have hInit (q : M) : F.curve q 0 = q := (hF q).2.1
  obtain ⟨hOpen, hSmooth⟩ := SmoothFlows.domain_open_smooth X hX F hF
  have hG {t : ℝ} {w : E} (hw : w ∈ c.target)
      (ht : t ∈ (F.interval (c.symm w)).carrier) (hsrc : F.curve (c.symm w) t ∈ c.source) :
      ContDiffAt ℝ ∞ G (t,w) := by
    have hInput : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ) |>.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × E => (q.1, c.symm q.2)) (t,w) :=
      (contDiff_fst.contMDiff.contMDiffAt).prodMk
        ((contMDiffAt_inverseChart hw).comp (t,w) contDiff_snd.contMDiff.contMDiffAt)
    have hf := (hSmooth (t,c.symm w) ht).contMDiffAt (hOpen.mem_nhds ht)
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (F.curve (c.symm w) t) :=
      contMDiffAt_extChartAt' (by simpa only [← extChartAt_source (I := 𝓘(ℝ, E)) p] using hsrc)
    exact (hc.comp (t,w) (hf.comp (t,w) hInput)).contDiffAt
  have hG0 : ContDiffAt ℝ ∞ G (0,z) :=
    hG hz (hF (c.symm z)).1 (by simpa only [hInit, hcz] using hp)
  have hId : (fun w => G (0,w)) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with w hw
    exact (congrArg c (hInit (c.symm w))).trans (c.right_inv hw)
  have hTime {t : ℝ} {w : E} (hw : w ∈ c.target)
      (ht : t ∈ (F.interval (c.symm w)).carrier) (hsrc : F.curve (c.symm w) t ∈ c.source) :
      HasDerivAt (fun r : ℝ => G (r,w))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (F.curve (c.symm w) t) (X (F.curve (c.symm w) t))) t := by
    have h := (hF (c.symm w)).2.2.1 t ht
    have hInt := h.hasMFDerivAt ((F.interval (c.symm w)).isOpen.mem_nhds ht)
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (F.curve (c.symm w) t) :=
      contMDiffAt_extChartAt' (by simpa only [← extChartAt_source (I := 𝓘(ℝ, E)) p] using hsrc)
    have hh := (hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hInt
    have hh' : HasFDerivAt (fun r : ℝ => G (r,w))
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (F.curve (c.symm w) t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (F.curve (c.symm w) t)))) t :=
      hh.hasFDerivAt
    have hOne :
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (F.curve (c.symm w) t))) 1 =
          X (F.curve (c.symm w) t) := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    have hRes := hh'.hasDerivAt
    change HasDerivAt (fun r : ℝ => G (r,w))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (F.curve (c.symm w) t)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (X (F.curve (c.symm w) t))) 1)) t at hRes
    rw [hOne] at hRes
    exact hRes
  have hVel : (fun w => fderiv ℝ G (0,w) (1,0)) =ᶠ[𝓝 z] Xc := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with w hw
    have ht := (hF (c.symm w)).1
    have hsrc : F.curve (c.symm w) 0 ∈ c.source := by rw [hInit]; exact c.map_target hw
    have hDeriv := (hG hw ht hsrc).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 w))
    have heq := hDeriv.unique (hTime hw ht hsrc)
    rw [heq, hInit]
    exact (chartField_apply hw X).symm
  have hState {t : ℝ} {w : E} (hw : w ∈ c.target)
      (ht : t ∈ (F.interval (c.symm w)).carrier) (hsrc : F.curve (c.symm w) t ∈ c.source) :
      (fderiv ℝ G (t,w)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (F.curve (c.symm w) t)).comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q => F.curve q t) (c.symm w)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm w)) := by
    have hSpatial := (hG hw ht hsrc).differentiableAt (by simp) |>.hasFDerivAt.comp w
      ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
    have hInput : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ) |>.prod 𝓘(ℝ, E)) ∞ (fun q : M => (t,q)) (c.symm w) :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have hSlice : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun q => F.curve q t) (c.symm w) :=
      ((hSmooth (t,c.symm w) ht).contMDiffAt (hOpen.mem_nhds ht)).comp _ hInput
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (F.curve (c.symm w) t) := contMDiffAt_extChartAt' (by simpa only [← extChartAt_source (I := 𝓘(ℝ, E)) p] using hsrc)
    have hci := (contMDiffAt_inverseChart hw).mdifferentiableAt (by simp)
    have hh := (hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      ((hSlice.mdifferentiableAt (by simp)).hasMFDerivAt.comp w hci.hasMFDerivAt)
    exact hSpatial.unique hh.hasFDerivAt
  let J : ℝ → E →L[ℝ] E := fun t =>
    (fderiv ℝ G (-t, G (t,z))).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hInitCoord : G (0,z) = z := hId.eq_of_nhds
  have hJ0 : J 0 = ContinuousLinearMap.id ℝ E := by
    change (fderiv ℝ G (-0, G (0,z))).comp _ = _
    rw [neg_zero, hInitCoord]
    have hSpatial := hG0.differentiableAt (by simp) |>.hasFDerivAt.comp z
      ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
    exact (hSpatial.congr_of_eventuallyEq hId.symm).unique (hasFDerivAt_id z)
  have ht0 : (0 : ℝ) ∈ (F.interval p).carrier := (hF p).1
  have hCurve := ((hF p).2.2.1 0 ht0).hasMFDerivAt ((F.interval p).isOpen.mem_nhds ht0)
  have hForward : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ (F.interval p).carrier ∧ F.curve p t ∈ c.source := by
    refine Filter.Eventually.and ((F.interval p).isOpen.mem_nhds ht0) ?_
    apply hCurve.continuousAt.tendsto.eventually
    rw [hInit]
    exact (isOpen_extChartAt_source p).mem_nhds hp
  -- The flow law puts inverse time inside the lifespan and returns it to p.
  -- In this chart the two intermediate chart differentials cancel.
  have hAgree : (fun t => J t (Yc (G (t,z)))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q => F.curve q (-t)) (F.curve p t) (Y (F.curve p t)))) := by
    filter_upwards [hForward] with t ht
    let q := F.curve p t
    obtain ⟨hI, hLaw⟩ := SmoothFlows.lifespan_flow_law X hX F hF p t ht.1
    have ht' : t + -t ∈ (F.interval p).carrier := by simpa using ht0
    have hr : -t ∈ (F.interval q).carrier := by rw [hI]; exact ht'
    have hReturn : F.curve q (-t) = p := by simpa only [add_neg_cancel, hInit] using hLaw (-t) ht'
    have hw : c q ∈ c.target := c.map_source ht.2
    have hq : c.symm (c q) = q := c.left_inv ht.2
    have hCoord : G (t,z) = c q := by simp only [G, hcz, q]
    have hBack := hState (t := -t) hw
      (by simpa only [hq] using hr) (by simpa only [hq, hReturn] using hp)
    have hInv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c q)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q) =
        ContinuousLinearMap.id ℝ _ := by
      have hh := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hw
      change mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (range 𝓘(ℝ, E)) (c q) ∘SL
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (c q)) = ContinuousLinearMap.id ℝ _ at hh
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, hq] at hh
      exact hh
    change ((fderiv ℝ G (-t,G (t,z))).comp _) (Yc (G (t,z))) = _
    have hYcoord : Yc (c q) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q (Y q) := by
      have hh := chartField_apply hw Y
      change Yc (c q) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm (c q))
        (Y (c.symm (c q))) at hh
      rwa [hq] at hh
    rw [hCoord, hBack, hYcoord]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (F.curve (c.symm (c q)) (-t))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => F.curve y (-t)) (c.symm (c q))
        (((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c q)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q)) (Y q))) = _
    have hInvY := congrArg (fun A : TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q =>
      A (Y q)) hInv
    rw [hq, hReturn, hInvY]
    rfl
  have hT : HasDerivAt (fun t : ℝ => G (t,z)) (Xc z) 0 := by
    have h := hTime hz (hF (c.symm z)).1 (by simpa only [hcz, hInit] using hp)
    have hXcoord : Xc z = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm z) (X (c.symm z)) :=
      chartField_apply hz X
    rw [hXcoord, hcz]
    rwa [hcz, hInit] at h
  have hYd : DifferentiableAt ℝ Yc z := differentiableAt_chartField (x := p)
    ((show ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E) |>.tangent) ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle 𝓘(ℝ, E) M)) from hY) p)
  have hV : HasDerivAt (fun t : ℝ => Yc (G (t,z))) (fderiv ℝ Yc z (Xc z)) 0 := by
    have hYd' := hYd.hasFDerivAt
    rw [← hInitCoord] at hYd'
    have h := hYd'.comp_hasDerivAt 0 hT
    simpa only [hInitCoord, Function.comp_def] using h
  have hJ : HasDerivAt J (-fderiv ℝ Xc z) 0 :=
    inverseJacobian_derivative (hG0.of_le (by simp)) hId hVel
  have hResult := (hJ.clm_apply hV).congr_of_eventuallyEq hAgree.symm
  have hBracket := fieldBracketWithin_in_chart (E := E) (M := M) isOpen_univ
    (ContMDiff.contMDiffOn hX) (ContMDiff.contMDiffOn hY) (p := p) (x := p) (mem_univ p) hp
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p (VectorField.mlieBracketWithin 𝓘(ℝ, E) X Y univ p) =
    fderiv ℝ Yc z (Xc z) - fderiv ℝ Xc z (Yc z) at hBracket
  rw [VectorField.mlieBracketWithin_univ] at hBracket
  change HasDerivAt _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p (VectorField.mlieBracket 𝓘(ℝ, E) X Y p)) 0
  rw [hBracket]
  simpa only [hJ0, hInitCoord, ContinuousLinearMap.id_apply, neg_apply,
    sub_eq_neg_add] using hResult

end Manifold

end GeoEleven.FlowBracket
