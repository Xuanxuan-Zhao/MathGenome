import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrameIntegrals
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OrthogonalCoordinates

noncomputable section
open JointExpansions.AN19 MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace
namespace JointExpansions.AN16.C05_01

abbrev R : JointExpansions.AN16.Expected.RType := @JointExpansions.AN16.R
abbrev X : JointExpansions.AN16.Expected.XType := @JointExpansions.AN16.X

variable {n : ℕ}

private theorem perpNeg (v : Direction n) : perp (-v) = perp v := by
  ext x
  change x ∈ (ℝ ∙ (-v.val))ᗮ ↔ x ∈ (ℝ ∙ v.val)ᗮ
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem hyperplaneSymmetry : Expected.hyperplaneSymmetry := by
  intro n _ f v s
  change (∫ y : perp (-v), f ((-s) • (-v.val) + y.val)) =
    ∫ y : perp v, f (s • v.val + y.val)
  rw [perpNeg]
  simp

theorem lineSymmetry : Expected.lineSymmetry := by
  intro n _ f v y
  refine ⟨⟨y.val, by rw [perpNeg]; exact y.property⟩, rfl, ?_⟩
  change (∫ t : ℝ, f (y.val + t • (-v.val))) = ∫ t : ℝ, f (y.val + t • v.val)
  simpa only [neg_smul, smul_neg] using
    integral_neg_eq_self (fun t : ℝ => f (y.val + t • v.val)) volume

private theorem lineDim (v : Direction n) : Module.finrank ℝ (ℝ ∙ v.val) = 1 :=
  finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere]; norm_num))

private theorem planeDim (v : Direction n) : Module.finrank ℝ (perp v) = n - 1 := by
  have h := (ℝ ∙ v.val).finrank_add_finrank_orthogonal
  rw [lineDim, finrank_euclideanSpace_fin] at h
  unfold perp
  omega

theorem dimensions : Expected.dimensions := fun _ v w => ⟨planeDim w, lineDim v⟩

private theorem spanPlane (v w : Direction 2) (h : v.val ∈ perp w) :
    ℝ ∙ v.val = perp w :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))
    (by rw [lineDim, planeDim])

theorem planar : Expected.planar := by
  intro f v
  constructor
  · let : Nontrivial (perp v) := Module.finrank_pos_iff.mp
      (show 0 < Module.finrank ℝ (perp v) by rw [planeDim]; decide)
    obtain ⟨x,hx⟩ := exists_norm_eq (perp v) (show (0 : ℝ) ≤ 1 by norm_num)
    exact ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩, x.property⟩
  intro w hw
  have h := spanPlane v w (by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)
  refine ⟨h, fun y => ?_, fun y s hy => ?_⟩
  · have hy : y.val ∈ ℝ ∙ w.val := (spanPlane w v hw).ge y.property
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨s,hs.symm⟩
  · change (∫ t : ℝ, f (y.val + t • v.val)) = ∫ z : perp w, f (s • w.val + z.val)
    rw [hy, ← h]
    exact (FiberVolume.unitLine v).integral_comp
      (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) v.val
        (norm_eq_of_mem_sphere v)).toHomeomorph.measurableEmbedding
      (fun z => f (s • w.val + z.val))

private theorem angularCover (P : (c : Direction n) → Set (perp c) → Prop)
    (h : ∀ c K, IsCompact K → P c K) : onAngularCover P := by
  classical
  obtain ⟨t,ht,_⟩ := OrthogonalCoordinates.cover n
  refine ⟨t.image Neg.neg, fun c => ball (-c) 1, ?_, ?_⟩
  · intro v
    obtain ⟨c,hc,hv⟩ := ht v
    exact ⟨-c, Finset.mem_image_of_mem _ hc, by simpa using hv⟩
  intro c _
  let S := closure (ball (-c) 1)
  have hc : c ∉ S := by
    intro hm
    have hd : dist c (-c) ≤ 1 := closure_ball_subset_closedBall hm
    change dist c.val (-c.val) ≤ 1 at hd
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_eq_of_mem_sphere] at hd
    norm_num at hd
  have hs : IsCompact S := isClosed_closure.isCompact
  refine ⟨isOpen_ball,hs,hc,h c _ ?_⟩
  let e := stereographic (norm_eq_of_mem_sphere c)
  have hS : S ⊆ e.source := fun x hx (he : x = c) => hc (he ▸ hx)
  have he : angularParam c ⁻¹' S = e '' S := by
    ext x
    constructor
    · exact fun hx => ⟨e.symm x,hx,e.right_inv (Set.mem_univ x)⟩
    · rintro ⟨y,hy,rfl⟩
      change e.symm (e y) ∈ S
      rwa [e.left_inv (hS hy)]
  rw [he]
  exact hs.image_of_continuousOn (e.continuousOn.mono hS)

private def rot (c : Direction n) (x : perp c) : E n ≃ₗᵢ[ℝ] E n :=
  (ℝ ∙ (c.val - (angularParam c x).val))ᗮ.reflection

private theorem rotSmooth (c : Direction n) {B : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (L : B →L[ℝ] E n) :
    ContDiff ℝ ∞ (fun p : perp c × B => rot c p.1 (L p.2)) := by
  have hu : ContDiff ℝ ∞ (fun p : perp c × B => c.val - (angularParam c p.1).val) :=
    contDiff_const.sub (contDiff_stereoInvFunAux.comp
      ((perp c).subtypeL.contDiff.comp contDiff_fst))
  have hn (p : perp c × B) : c.val - (angularParam c p.1).val ≠ 0 :=
    sub_ne_zero.mpr fun he => stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere c)
      p.1 (Subtype.ext he.symm)
  have hv := L.contDiff (𝕜 := ℝ) (n := ∞) |>.comp
    (contDiff_snd (E := perp c))
  have ht := ((hu.inner ℝ hv).div (hu.norm_sq ℝ)
    (fun p => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn p)))).smul hu
  simp only [rot, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    RCLike.ofReal_real_eq_id, id_eq, two_smul]
  exact ((ht.add ht).sub hv).neg

private theorem frameSchwartz (c : Direction n) (K : Set (perp c)) (hk : IsCompact K)
    (f : SchwartzMap (E n) ℂ)
    {B Z : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (L : B × Z →L[ℝ] E n) (hl : ∀ w, ‖w‖ ≤ ‖L w‖) :
    offsetSchwartzOn K (fun p : perp c × B => ∫ z : Z, f (rot c p.1 (L (p.2,z)))) := by
  let Q := fun x => (rot c x).toContinuousLinearEquiv.toContinuousLinearMap.comp L
  refine (FrameIntegrals.integrate K Q f hk ?_).1
  intro x _
  apply Filter.Eventually.of_forall
  intro a w
  refine ⟨?_, (rotSmooth c L).contDiffAt⟩
  change ‖w‖ ≤ ‖rot c a (L w)‖
  rw [LinearIsometryEquiv.norm_map]
  exact hl w

private theorem splitNorm (c : Direction n) (s : ℝ) (y : perp c) :
    max ‖s‖ ‖y‖ ≤ ‖s • c.val + y.val‖ := by
  have hz : ⟪s • c.val, y.val⟫ = 0 := by
    rw [inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
      mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one] at h
  change max ‖s‖ ‖y.val‖ ≤ _
  apply max_le <;> nlinarith [norm_nonneg (s • c.val + y.val), sq_nonneg ‖s‖, sq_nonneg ‖y.val‖]

private theorem rotSplit (c : Direction n) (x : perp c) (s : ℝ) (y : perp c) :
    rot c x (s • c.val + y.val) =
    s • (angularParam c x).val + (offsetFrame c (angularParam c x) y).val := by
  have he : rot c x c.val = (angularParam c x).val :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere c).trans
      (norm_eq_of_mem_sphere (angularParam c x)).symm)
  rw [map_add, map_smul, he]
  rfl

theorem uniformData : Expected.uniformData := by
  intro n _ f
  constructor
  · apply angularCover
    intro c K hk
    let L : ℝ × perp c →L[ℝ] E n :=
      (ContinuousLinearMap.fst ℝ ℝ (perp c)).smulRight c.val +
      (perp c).subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ (perp c))
    have h := frameSchwartz c K hk f L (fun w => splitNorm c w.1 w.2)
    have he : hyperplaneChart (JointExpansions.AN16.R f) c =
        fun p : perp c × ℝ => ∫ z : perp c, f (rot c p.1 (L (p.2,z))) := by
      funext p
      let v := angularParam c p.1
      change (∫ u : perp v, f (p.2 • v.val + u.val) ∂subspaceVolume (perp v)) =
        ∫ z : perp c, f (rot c p.1 (p.2 • c.val + z.val))
      simp only [rotSplit]
      exact ((OrthogonalCoordinates.integrals v (offsetFrame c v)).1
        (fun u => f (p.2 • v.val + u.val))).symm
    rw [he]
    exact h
  · apply angularCover
    intro c K hk
    let L : perp c × ℝ →L[ℝ] E n :=
      (ContinuousLinearMap.snd ℝ (perp c) ℝ).smulRight c.val +
      (perp c).subtypeL.comp (ContinuousLinearMap.fst ℝ (perp c) ℝ)
    have h := frameSchwartz c K hk f L (fun w => by
      rw [Prod.norm_def, max_comm]
      exact splitNorm c w.2 w.1)
    have he : lineChart (JointExpansions.AN16.X f) c =
        fun p : perp c × perp c => ∫ t : ℝ, f (rot c p.1 (L (p.2,t))) := by
      funext p
      apply integral_congr_ae
      filter_upwards with t
      change f (_ + _) = f (rot c p.1 (t • c.val + p.2.val))
      rw [rotSplit, add_comm]
    rw [he]
    exact h

end JointExpansions.AN16.C05_01
