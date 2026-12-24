import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClImplicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Set Metric
open scoped Topology

namespace YeChenII

open ClImplicitSpec

theorem holomorphicFDerivContinuous : holomorphicFDerivContinuous_type := by
  intro E F _ _ _ _ _ _ U f hU hf x hx
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := R / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hK : closedBall x (2 * r) ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRU
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have huc := (isCompact_closedBall x (2 * r)).uniformContinuousOn_of_continuous
    (hf.continuousOn.mono hK)
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2 * r) (by positivity)
  refine ⟨min r δ, lt_min hr hδ, fun {y} hy => ?_⟩
  have hyr : dist y x < r := hy.trans_le (min_le_left _ _)
  have hyδ : dist y x < δ := hy.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm
    (C := ε / 2) (by positivity) ?_) (by linarith)
  intro v hv
  let line (p : E) (z : ℂ) := p + z • v
  have hline (p : E) (z : ℂ) : HasDerivAt (line p) v z := by
    simpa [line] using ((hasDerivAt_id z).smul_const v).const_add p
  have hm (p : E) (hp : dist p x ≤ r) :
      MapsTo (line p) (closedBall (0 : ℂ) r) (closedBall x (2 * r)) := by
    intro z hz
    have hz' : ‖z‖ ≤ r := by simpa [mem_closedBall] using hz
    have hd : dist (line p z) p = ‖z‖ := by simp [line, dist_eq_norm, norm_smul, hv]
    exact mem_closedBall.mpr (by linarith [dist_triangle (line p z) p x])
  have hdline (p : E) (hp : dist p x ≤ r) :
      DifferentiableOn ℂ (f ∘ line p) (closedBall (0 : ℂ) r) :=
    (hf.mono hK).comp (fun z _ => (hline p z).differentiableAt.differentiableWithinAt) (hm p hp)
  have hder (p : E) (hp : dist p x ≤ r) :
      HasDerivAt (f ∘ line p) (fderiv ℂ f p v) 0 := by
    have hpU : p ∈ U := hK (mem_closedBall.mpr (by linarith))
    have hdf : HasFDerivAt f (fderiv ℂ f p) (line p 0) := by
      simpa [line] using (hf.differentiableAt (hU.mem_nhds hpU)).hasFDerivAt
    exact hdf.comp_hasDerivAt 0 (hline p 0)
  have hxr : dist x x ≤ r := by simpa using hr.le
  have hd := (hdline y hyr.le).sub (hdline x hxr)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (C := ε / 2 * r) hr
    ⟨hd.mono ball_subset_closedBall, hd.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun z hz => by
      have hz' := sphere_subset_closedBall hz
      have hdist : dist (line y z) (line x z) = dist y x := by
        simp [line, dist_eq_norm]
      simpa [dist_eq_norm] using
        (hδf _ (hm y hyr.le hz') _ (hm x hxr hz') (hdist ▸ hyδ)).le)
  rw [((hder y hyr.le).sub (hder x hxr)).deriv, mul_div_cancel_right₀ _ hr.ne'] at hc
  exact hc

theorem holomorphicLocalInverse : holomorphicLocalInverse_type := by
  intro E F _ _ _ _ _ _ U f a L hU ha hf hL
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hfc := holomorphicFDerivContinuous hU hf
  have hC : ContDiffOn ℂ 1 f U := by
    have h : ContDiffOn ℂ (0 + 1) f U :=
      (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hf, by simp, contDiffOn_zero.mpr hfc⟩
    simpa using h
  have hstrict := (hC.contDiffAt (hU.mem_nhds ha)).hasStrictFDerivAt' hL one_ne_zero
  let e := hstrict.toOpenPartialHomeomorph f
  let V := U ∩ (fderiv ℂ f) ⁻¹' range ((↑) : (E ≃L[ℂ] F) → E →L[ℂ] F)
  have hV : IsOpen V := hfc.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have haV : a ∈ V := ⟨ha, L, hL.fderiv.symm⟩
  let e' := e.restrOpen V hV
  have he' : (e' : E → F) = f := rfl
  refine ⟨e', he', ⟨hstrict.mem_toOpenPartialHomeomorph_source, haV⟩,
    fun x hx => hx.2.1, ?_, hstrict.to_localInverse.hasFDerivAt⟩
  intro y hy
  have hyV := (e'.map_target hy).2
  obtain ⟨L', hL'⟩ := hyV.2
  have hd :
      HasFDerivAt (e' : E → F) (L' : E →L[ℂ] F) (e'.symm y) := by
    rw [he', hL']
    exact (hf.differentiableAt (hU.mem_nhds hyV.1)).hasFDerivAt
  exact (e'.hasFDerivAt_symm hy hd).differentiableAt.differentiableWithinAt

theorem holomorphicSimpleZero : holomorphicSimpleZero_type := by
  intro E _ _ _ U P b₀ z₀ hU hbase hP hzero hsimple
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let D := fderiv ℂ P (b₀, z₀)
  have hD : HasFDerivAt P D (b₀, z₀) :=
    (hP.differentiableAt (hU.mem_nhds hbase)).hasFDerivAt
  let d := D (0, 1)
  have hd : d ≠ 0 := by
    have hin := (hasFDerivAt_prodMk_right (𝕜 := ℂ) b₀ z₀).hasDerivAt
    have hslice : HasDerivAt (fun z => P (b₀, z)) d z₀ :=
      hD.comp_hasDerivAt z₀ hin
    exact hslice.deriv ▸ hsimple
  have hD_apply (b : E) (z : ℂ) : D (b, z) = D (b, 0) + z * d := by
    have hsplit : (b, z) = (b, (0 : ℂ)) + z • ((0 : E), (1 : ℂ)) := by simp
    conv_lhs => rw [hsplit, map_add, map_smul]
    rfl
  let A := (ContinuousLinearMap.fst ℂ E ℂ).prod D
  have hinj : Function.Injective A := by
    rintro ⟨b, z⟩ ⟨c, w⟩ h
    have hbc : b = c := congrArg Prod.fst h
    subst c
    have hzw : D (b, z) = D (b, w) := congrArg Prod.snd h
    rw [hD_apply b z, hD_apply b w, add_right_inj] at hzw
    exact Prod.ext rfl (mul_right_cancel₀ hd hzw)
  have hsurj : Function.Surjective A := by
    rintro ⟨b, w⟩
    refine ⟨(b, (w - D (b, 0)) / d), Prod.ext rfl ?_⟩
    change D (b, (w - D (b, 0)) / d) = w
    rw [hD_apply, div_mul_cancel₀ _ hd, add_sub_cancel]
  let L := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  let Q : E × ℂ → E × ℂ := fun p => (p.1, P p)
  have hQ : DifferentiableOn ℂ Q U := differentiableOn_fst.prodMk hP
  have hL : HasFDerivAt Q (L : (E × ℂ) →L[ℂ] (E × ℂ)) (b₀, z₀) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hasFDerivAt_fst.prodMk hD
  obtain ⟨e, he, hsource, hsub, hsymm, _⟩ :=
    holomorphicLocalInverse hU hbase hQ hL
  have himage : e (b₀, z₀) = (b₀, 0) := by rw [he]; simp [Q, hzero]
  have htarget : (b₀, 0) ∈ e.target := himage ▸ e.map_source hsource
  have hsymm_base : e.symm (b₀, 0) = (b₀, z₀) := by
    rw [← himage, e.left_inv hsource]
  obtain ⟨V₀, W, hV₀, hb₀, hW, hz₀, hVW⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds hsource)
  let slice : E → E × ℂ := fun b => (b, 0)
  have hslice : Differentiable ℂ slice := fun b =>
    (hasFDerivAt_prodMk_left b (0 : ℂ)).differentiableAt
  let T : Set E := slice ⁻¹' e.target
  have hT : IsOpen T := hslice.continuous.isOpen_preimage _ e.open_target
  let g : E → ℂ := fun b => (e.symm (slice b)).2
  have hg : DifferentiableOn ℂ g T :=
    differentiable_snd.comp_differentiableOn
      (hsymm.comp hslice.differentiableOn (fun _ h => h))
  have hgb : g b₀ = z₀ := congrArg Prod.snd hsymm_base
  let V := V₀ ∩ (T ∩ g ⁻¹' W)
  have hV : IsOpen V := hV₀.inter (hg.continuousOn.isOpen_inter_preimage hT hW)
  have hbV : b₀ ∈ V := ⟨hb₀, htarget, by simpa only [mem_preimage, hgb] using hz₀⟩
  refine ⟨V, W, g, hV, hW, hbV, hz₀, ?_, hgb,
    hg.mono (fun _ hb => hb.2.1), (fun _ hb => hb.2.2), ?_⟩
  · exact fun _ hp => hsub (hVW ⟨hp.1.1, hp.2⟩)
  · intro b hb z hz
    have hright := e.right_inv (show slice b ∈ e.target from hb.2.1)
    have hfst : (e.symm (slice b)).1 = b := by
      rw [he] at hright
      exact congrArg Prod.fst hright
    have hgraph : e.symm (slice b) = (b, g b) := Prod.ext hfst rfl
    constructor
    · intro hzP
      have hzsrc : (b, z) ∈ e.source := hVW ⟨hb.1, hz⟩
      have hzimage : e (b, z) = slice b := by rw [he]; simp [Q, slice, hzP]
      have hl := e.left_inv hzsrc
      rw [hzimage, hgraph] at hl
      exact (congrArg Prod.snd hl).symm
    · rintro rfl
      rw [hgraph, he] at hright
      exact congrArg Prod.snd hright

end YeChenII
