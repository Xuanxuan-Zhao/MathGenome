import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialHomogeneity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PlanarCone
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_DE_GIORGI
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal RealInnerProductSpace
namespace A056.PlanarCone
open private PerimeterStationarity.scale from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity

variable {s : Set (E 2)}

lemma dilate_open (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    {a : ℝ} (ha : 0 < a) {W : Set (E 2)} (hw : IsOpen W) :
    perimeter s ((fun x => a • x) '' W) = ENNReal.ofReal a * perimeter s W := by
  let e := Homeomorph.smulOfNeZero (α := E 2) a ha.ne'
  have h := (PerimeterStationarity.scale PerimeterTransport.existence
    PerimeterTransport.transport PerimeterTransport.similarity (m := 1)
    isOpen_univ hs.2.1 hs.2.2.1 e 0 (LinearIsometryEquiv.refl ℝ _) ha
    (fun z => by rw [zero_add]; rfl)).2.2 W hw (subset_univ _)
  rw [pow_one] at h
  change perimeter s (e '' W) = _
  refine Eq.trans ?_ h
  have eq : characteristic s =ᵐ[volume] characteristic (e '' s) := by
    filter_upwards [hc.2 _ (inv_pos.mpr ha)] with y hy
    rw [← hy, e.image_eq_preimage_symm]
    change characteristic s (e.symm y) = _
    by_cases hh : e.symm y ∈ s <;> simp [characteristic,mem_preimage,hh]
  unfold perimeter bvVariation
  congr 1
  funext X
  have hX := integral_congr_ae (μ := (euclideanVolume 2).restrict (e '' W))
    (ae_restrict_of_ae (eq.mul (EventuallyEq.rfl (f := divergence X))))
  rw [show (∫ y in e '' W, characteristic s y * divergence X y ∂euclideanVolume 2) =
    ∫ y in e '' W, characteristic (e '' s) y * divergence X y ∂euclideanVolume 2 from hX]

lemma dilate_ball (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    {a : ℝ} (ha : 0 < a) (x : E 2) (r : ℝ) :
    perimeter s (ball (a • x) (a*r)) = ENNReal.ofReal a * perimeter s (ball x r) := by
  let e := Homeomorph.smulOfNeZero (α := E 2) a ha.ne'
  have he (z : E 2) : e z = a • z := rfl
  have hb : e '' ball x r = ball (a • x) (a*r) := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image,mem_ball,mem_ball,he,dist_eq_norm,dist_eq_norm,
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_lt_mul_iff_right₀ ha]
  rw [← hb]
  exact dilate_open hs hc ha isOpen_ball

lemma ratio (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    {r : ℝ} (hr : 0 < r) :
    perimeter s (ball 0 r) / ENNReal.ofReal r ^ 1 = perimeter s (ball 0 1) := by
  have h := dilate_ball hs hc hr 0 1
  rw [smul_zero,mul_one] at h
  rw [h,pow_one,mul_comm,ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]

variable {M : Measure (E 2)}

lemma density_smul (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hm : ∀ x r, M (ball x r) = perimeter s (ball x r))
    {x : E 2} (hx : hasDensity 1 M x 1) {a : ℝ} (ha : 0 < a) :
    hasDensity 1 M (a • x) 1 := by
  have ht := hx.comp (PerimeterLimit.dilate (inv_pos.mpr ha))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t _
  change densityRatio 1 M x (a⁻¹*t) = densityRatio 1 M (a • x) t
  have he := dilate_ball hs hc ha x (a⁻¹*t)
  rw [mul_inv_cancel_left₀ ha.ne'] at he
  have hden : ω 1 * ENNReal.ofReal t =
      ENNReal.ofReal a * (ω 1 * ENNReal.ofReal (a⁻¹*t)) := by
    rw [mul_left_comm,← ENNReal.ofReal_mul ha.le,mul_inv_cancel_left₀ ha.ne']
  unfold densityRatio
  rw [hm,hm,he,pow_one,pow_one,hden,div_eq_mul_inv,div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr ha).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_mul_mul_comm,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

/-- The directions where the perimeter has unit density are finite. -/
lemma finite_directions (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hm : ∀ x r, M (ball x r) = perimeter s (ball x r)) :
    {x : E 2 | ‖x‖ = 1 ∧ hasDensity 1 M x 1}.Finite := by
  let D := {x : E 2 | ‖x‖ = 1 ∧ hasDensity 1 M x 1}
  by_contra hinf
  let v := Set.Infinite.natEmbedding D hinf
  let f (i : ℕ) (t : ℝ) := t • (v i).val
  let S (i : ℕ) := f i '' Icc 1 2
  have norm_f (i : ℕ) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) : ‖f i t‖ = t := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1]),
      (v i).property.1,mul_one]
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,h⟩
    have htu := congrArg norm h
    rw [norm_f j hu,norm_f i ht] at htu
    subst u
    exact hij (v.injective (Subtype.ext (smul_right_injective (E 2)
      (show t ≠ 0 by linarith [ht.1]) h.symm)))
  have hmeas (i) : MeasurableSet (S i) :=
    (isCompact_Icc.image (show Continuous (f i) from continuous_id.smul continuous_const)).measurableSet
  have len (i) : H 1 (S i) = c 1 := by
    have hi : Isometry (f i) := by
      apply Isometry.of_dist_eq
      intro a b
      simp [f,dist_eq_norm,← sub_smul,norm_smul,(v i).property.1]
    unfold H S
    rw [Measure.smul_apply,smul_eq_mul,hi.hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real,Real.volume_Icc]
    norm_num
  have hfin : H (↑(1 : ℕ) : ℝ) (⋃ i, S i) < ∞ := by
    refine Surface.lower (M := M) (U := ball 0 3) ?_ ?_ isOpen_ball ?_
    · intro x hx
      obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hx
      exact density_smul hs hc hm (v i).property.2 (by linarith [ht.1] : 0 < t)
    · intro x hx
      obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hx
      rw [mem_ball,dist_zero_right,norm_f i ht]
      linarith [ht.2]
    · rw [hm]
      exact hs.2.2.1.2 _ isOpen_ball
        ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall) (subset_univ _)
  rw [Nat.cast_one,measure_iUnion hd hmeas,show (fun i => H 1 (S i)) = fun _ => c 1 from funext len,
    ENNReal.tsum_const_eq_top_of_ne_zero (c_pos _).ne'] at hfin
  exact lt_irrefl _ hfin

abbrev Whole := (univ : Set (E 2))

variable {μ : Measure (↥Whole)} {ν : Whole → E 2}

lemma perimeter_ball (hp : IsOutwardPolar s μ ν) (x : E 2) (r : ℝ) :
    μ.map Subtype.val (ball x r) = perimeter s (ball x r) := by
  rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
  obtain ⟨_,_,D,hD,rfl,_⟩ := hp
  exact ((bvVariation_theorem isOpen_univ hD.1).2.1 D hD |>.2.2 _ isOpen_ball
    (subset_univ _)).symm

/-- Outside the vertex, the perimeter is carried by finitely many rays. -/
lemma finite_rays (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hp : IsOutwardPolar s μ ν) :
    ∃ D : Set (E 2), D.Finite ∧
      (∀ x ∈ D, ‖x‖ = 1 ∧ hasDensity 1 (μ.map Subtype.val) x 1) ∧
      ∀ᵐ y ∂μ, y.val ≠ 0 → ‖y.val‖⁻¹ • y.val ∈ D := by
  have hl : HasLocallyFinitePerimeter univ s := ⟨subset_univ _,hs.2.1,hs.2.2.1⟩
  refine ⟨_,finite_directions hs hc (perimeter_ball hp),?_,?_⟩
  · exact fun _ hx => hx
  filter_upwards [(perimeterSurface (by decide : 2 ≤ 2) isOpen_univ hl hp).1] with y hy hne
  have ht : hasDensity 1 (μ.map Subtype.val) y.val 1 :=
    (perimeterBlowup isOpen_univ hl hp _ hy.1).2.2.2.1
  have h := norm_pos_iff.mpr hne
  refine ⟨?_,density_smul hs hc (perimeter_ball hp) ht (inv_pos.mpr h)⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

open Smoothing in
lemma constant_off_boundary (hs : GloballyMinimizesPerimeter s)
    (hp : IsOutwardPolar s μ ν) {U : Set (E 2)} (ho : IsOpen U)
    (hconn : IsPreconnected U) (hoff : ∀ᵐ y ∂μ, y.val ∉ U) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, x ∈ U → characteristic s x = c := by
  have hi : LocallyIntegrableOn (characteristic s) U := by
    rw [locallyIntegrableOn_iff ho.isLocallyClosed]
    exact fun K _ hk => hs.2.2.1.1 K hk (subset_univ _)
  suffices hz : ∀ v, weak U [v] (byFunction U (characteristic s)) 0 by
    obtain ⟨c,hc⟩ := constantFunction U _ ho hconn hi hz
    exact ⟨c,(ae_restrict_iff' ho.measurableSet).mp hc⟩
  intro v φ hφ hk ht
  obtain ⟨hX,hd⟩ := PerimeterLimit.testField v hφ hk
  have hsub : tsupport (fun x => φ x • v) ⊆ U := by
    refine (closure_mono ?_).trans ht
    intro x hx
    exact fun h => hx (by simp [show φ x = 0 from h])
  have h := (PerimeterScaling.outward_iff isOpen_univ hs.2.1
    (PerimeterLimit.radon isOpen_univ hp) hp.1 hp.2.1).mp hp _ hX
  rw [← BV.action_eq _ hsub] at h
  have he : (∫ y, ⟪φ y.val • v, ν y⟫ ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hoff] with y hy
    have hz := image_eq_zero_of_notMem_tsupport (show y.val ∉ tsupport φ from fun h => hy (ht h))
    simp [hz]
  rw [he] at h
  simp_rw [hd] at h
  simp only [byFunction,Pi.zero_apply,List.length_singleton,pow_one,diff,smul_eq_mul,
    one_mul,neg_mul,integral_neg]
  simp_rw [mul_comm (fderiv ℝ φ _ v)]
  rw [h,neg_zero]

lemma not_constant (hpos : 0 < perimeter s (ball 0 1)) (c : ℝ)
    (hc : ∀ᵐ x ∂volume, characteristic s x = c) : False := by
  apply hpos.not_ge
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun _ => ?_
  rw [BV.action_eq _ hX.2.2,BV.action,
    integral_congr_ae (show (fun x => characteristic s x * divergence X x) =ᵐ[volume]
      (fun x => c * divergence X x) from hc.mono fun x hx => by simp [hx]),
    integral_const_mul,Reduced.divInt hX,mul_zero,ENNReal.ofReal_zero]

open private Rigidity.off_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HalfSpaceRigidity

lemma line_classification (hs : GloballyMinimizesPerimeter s)
    (hpos : 0 < perimeter s (ball 0 1)) (hp : IsOutwardPolar s μ ν)
    {e : E 2} (he : ‖e‖ = 1) (hline : ∀ᵐ y ∂μ, ⟪y.val,e⟫ = 0) :
    ∃ u : E 2, ‖u‖ = 1 ∧ s =ᵐ[volume] {x | ⟪x,u⟫ < 0} := by
  have lin : IsLinearMap ℝ (fun x : E 2 => ⟪x,e⟫) :=
    ⟨fun x y => inner_add_left x y e,fun a x => real_inner_smul_left x e a⟩
  obtain ⟨a,ha⟩ := constant_off_boundary hs hp
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    (convex_halfSpace_lt lin 0).isPreconnected
    (hline.mono fun y hy => not_lt_of_ge hy.ge)
  obtain ⟨b,hb⟩ := constant_off_boundary hs hp
    (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    (convex_halfSpace_gt lin 0).isPreconnected
    (hline.mono fun y hy => not_lt_of_ge hy.le)
  have hne : a ≠ b := by
    rintro rfl
    apply not_constant hpos a
    filter_upwards [ha,hb,Rigidity.off_plane he 0] with x hx hy hz
    exact hz.lt_or_gt.elim hx hy
  by_cases h : a = 1
  · refine ⟨e,he,?_⟩
    filter_upwards [ha,hb,Rigidity.off_plane he 0] with x hx hy hz
    apply propext
    constructor
    · intro hxs
      exact hz.lt_or_gt.resolve_right fun hgt => hne
        (h.trans (by simpa [characteristic,hxs] using hy hgt))
    · intro hlt
      by_contra hn
      simpa [characteristic,hn,h] using hx hlt
  · refine ⟨-e,by rw [norm_neg,he],?_⟩
    filter_upwards [ha,hb,Rigidity.off_plane he 0] with x hx hy hz
    apply propext
    rw [inner_neg_right,neg_lt_zero]
    constructor
    · intro hxs
      exact hz.lt_or_gt.resolve_left fun hlt => h
        (by simpa [characteristic,hxs] using (hx hlt).symm)
    · intro hgt
      by_contra hn
      have hb0 : b = 0 := by simpa [characteristic,hn] using (hy hgt).symm
      apply not_constant hpos 0
      filter_upwards [ha,hb,Rigidity.off_plane he 0] with z hl hr hz'
      rcases hz'.lt_or_gt with hl'|hr'
      · by_cases hzs : z ∈ s
        · exact (h (by simpa [characteristic,hzs] using (hl hl').symm)).elim
        · simp [characteristic,hzs]
      · exact (hr hr').trans hb0

open BallFlux
open private BallFlux.outward BallFlux.divInt from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFluxRadialTest
open private BallFlux.unit_bound BallFlux.sphere_unit from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BallFluxSimultaneous

lemma perimeter_open (hp : IsOutwardPolar s μ ν) {W : Set (E 2)} (hw : IsOpen W) :
    perimeter s W = μ (Subtype.val ⁻¹' W) := by
  obtain ⟨_,_,D,hD,rfl,_⟩ := hp
  exact (bvVariation_theorem isOpen_univ hD.1).2.1 D hD |>.2.2 W hw (subset_univ _)

lemma complement_minimizes (hs : GloballyMinimizesPerimeter s) :
    GloballyMinimizesPerimeter sᶜ := by
  have comp {t : Set (E 2)} (hn : NullMeasurableSet t (euclideanVolume 2))
      (hb : IsBVLoc univ (characteristic t)) :
      IsBVLoc univ (characteristic tᶜ) ∧
        ∀ W : Set (E 2), IsOpen W → perimeter tᶜ W = perimeter t W := by
    obtain ⟨m,v,h⟩ := PerimeterTransport.polarExists isOpen_univ hb
    have H := Reduced.complement isOpen_univ ⟨subset_univ _,hn,hb⟩ h
    rw [← compl_eq_univ_sdiff] at H
    exact ⟨H.1.2.2,fun W hw => (perimeter_open H.2 hw).trans (perimeter_open h hw).symm⟩
  obtain ⟨hb,he⟩ := comp hs.2.1 hs.2.2.1
  refine ⟨isOpen_univ,hs.2.1.compl,hb,?_⟩
  rintro W hw hk hu t hn ht ⟨K,hK,hsub,ha⟩
  obtain ⟨hb',he'⟩ := comp hn ht
  rw [he W hw,← he' W hw]
  refine hs.2.2.2 W hw hk hu tᶜ hn.compl hb' ⟨K,hK,hsub,?_⟩
  filter_upwards [ha] with x hx h
  exact (not_not.symm.trans (not_congr (hx h)))

/-- Cutting out a disk cancels exactly the old flux inside the disk. -/
lemma exterior_bound (hs : GloballyMinimizesPerimeter s) (hp : IsOutwardPolar s μ ν)
    {r : ℝ} (hr : 0 < r) (ha : area s 0 r < ∞)
    (hf : ∀ X, IsBVTest univ X → flux s μ ν 0 r X)
    {W : Set (E 2)} (hw : IsOpen W) (hk : IsCompact (closure W)) :
    perimeter (s \ ball 0 r) W ≤
      μ ((Subtype.val ⁻¹' W) \ (Subtype.val ⁻¹' ball 0 r)) + area s 0 r := by
  let A : Set (↥Whole) := Subtype.val ⁻¹' W
  let B : Set (↥Whole) := Subtype.val ⁻¹' ball 0 r
  have hA : μ A < ∞ := by
    unfold A
    rw [← perimeter_open hp hw]
    exact hs.2.2.1.2 _ hw hk (subset_univ _)
  have hB : MeasurableSet B := measurable_subtype_coe measurableSet_ball
  have hD : μ (A \ B) < ∞ := (measure_mono sdiff_subset).trans_lt hA
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun h1 => ?_
  have hXu : IsBVTest univ X := ⟨hX.1,hX.2.1,subset_univ _⟩
  let F := fun y : ↥Whole => ⟪X y.val,ν y⟫
  have hF : ∀ᵐ y ∂μ, ‖F y‖ ≤ 1 :=
    hp.2.1.mono fun y hy => (BallFlux.unit_bound _ _ hy).trans (h1 _)
  have hI : IntegrableOn F A μ := by
    have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hA.ne
    exact (integrable_const (1 : ℝ)).mono'
      (((hX.1.continuous.measurable.comp measurable_subtype_coe).aemeasurable.inner
        hp.1.restrict).aestronglyMeasurable) (ae_restrict_of_ae hF)
  have hzero (y : ↥Whole) (hy : y ∉ A) : F y = 0 := by
    have hz := image_eq_zero_of_notMem_tsupport
      (show y.val ∉ tsupport X from fun h => hy (hX.2.2 h))
    simp [F,hz]
  have eqB : ∫ y in A ∩ B, F y ∂μ = ∫ y in B, F y ∂μ := by
    rw [← Measure.restrict_restrict (measurable_subtype_coe hw.measurableSet)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  have eqD : (∫ y in A \ B, F y ∂μ) =
      (∫ y in s, divergence X y ∂euclideanVolume 2) - ∫ y in B, F y ∂μ := by
    rw [show A \ B = A \ (A ∩ B) by ext; simp,
      setIntegral_sdiff ((measurable_subtype_coe hw.measurableSet).inter hB)
        hI inter_subset_left,eqB,setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    unfold F
    rw [BallFlux.outward isOpen_univ ⟨subset_univ _,hs.2.1,hs.2.2.1⟩ hp hXu]
  let g := fun y => ⟪X y,r⁻¹ • (y - 0)⟫
  have eq : BV.action (characteristic (s \ ball 0 r)) X =
      (∫ y in A \ B, F y ∂μ) - ∫ y in s ∩ sphere 0 r, g y ∂H (↑(2-1 : ℕ) : ℝ) := by
    rw [eqD]
    have H := hf X hXu
    unfold flux at H
    unfold BV.action characteristic
    simp only [← indicator_mul_left,one_mul]
    rw [integral_indicator₀ (hs.2.1.diff measurableSet_ball.nullMeasurableSet),
      show s \ ball 0 r = s \ (s ∩ ball 0 r) by ext; simp,
      setIntegral_sdiff₀ (hs.2.1.inter measurableSet_ball.nullMeasurableSet)
        (BallFlux.divInt hXu).integrableOn inter_subset_left]
    unfold F B g
    rw [H]
    ring
  have hd := norm_setIntegral_le_of_norm_le_const_ae (f := F)
    hD (ae_restrict_of_ae hF)
  have hg := norm_setIntegral_le_of_norm_le_const (f := g)
    (μ := H (↑(2-1 : ℕ) : ℝ)) (s := s ∩ sphere 0 r) ha
    (fun y hy => (BallFlux.unit_bound _ _ (BallFlux.sphere_unit hr hy.2)).trans (h1 _))
  rw [BV.action_eq _ hX.2.2,eq,ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.mpr ⟨hD.ne,ha.ne⟩),ENNReal.toReal_add hD.ne ha.ne]
  rw [one_mul] at hd hg
  exact (le_abs_self _).trans ((norm_sub_le _ _).trans (add_le_add hd hg))

lemma perimeter_le_slice (hs : GloballyMinimizesPerimeter s) (hp : IsOutwardPolar s μ ν)
    {r : ℝ} (hr : 0 < r) (ha : area s 0 r < ∞)
    (hf : ∀ X, IsBVTest univ X → flux s μ ν 0 r X) :
    perimeter s (ball 0 r) ≤ area s 0 r := by
  let W : Set (E 2) := ball 0 (r+1)
  have hw : IsOpen W := isOpen_ball
  have hk : IsCompact (closure W) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hn := hs.2.1.diff (measurableSet_ball (x := 0) (ε := r)).nullMeasurableSet
  have hb : IsBVLoc univ (characteristic (s \ ball 0 r)) := by
    refine ⟨PerimeterScaling.charLoc hn,?_⟩
    intro U hu hku _
    refine (exterior_bound hs hp hr ha hf hu hku).trans_lt (ENNReal.add_lt_top.mpr ⟨?_,ha⟩)
    refine (measure_mono sdiff_subset).trans_lt ?_
    rw [← perimeter_open hp hu]
    exact hs.2.2.1.2 U hu hku (subset_univ _)
  have hc : CompactChange W s (s \ ball 0 r) := by
    refine ⟨closedBall 0 r,isCompact_closedBall _ _,
      closedBall_subset_ball (by linarith : r < r+1),Eventually.of_forall ?_⟩
    intro x hx
    exact ⟨fun h => ⟨h,fun h' => hx (ball_subset_closedBall h')⟩,And.left⟩
  have h := (hs.2.2.2 W hw hk (subset_univ _) _ hn hb hc).trans
    (exterior_bound hs hp hr ha hf hw hk)
  let A : Set (↥Whole) := Subtype.val ⁻¹' W
  let B : Set (↥Whole) := Subtype.val ⁻¹' ball 0 r
  have hBA : B ⊆ A := preimage_mono (ball_subset_ball (by linarith : r ≤ r+1))
  have hd : μ (A \ B) < ∞ := by
    refine (measure_mono sdiff_subset).trans_lt ?_
    unfold A
    rw [← perimeter_open hp hw]
    exact hs.2.2.1.2 W hw hk (subset_univ _)
  have he := measure_sdiff_add_inter (μ := μ) A
    (show MeasurableSet B from measurable_subtype_coe measurableSet_ball)
  rw [inter_eq_right.mpr hBA] at he
  rw [perimeter_open hp isOpen_ball]
  apply (ENNReal.add_le_add_iff_left hd.ne).mp
  rw [he]
  rw [perimeter_open hp hw] at h
  exact h

lemma disk_mass (hn : NullMeasurableSet s (euclideanVolume 2)) {t : ℝ} (ht : 0 < t) :
    mass s 0 t + mass sᶜ 0 t = t^2 * Real.pi := by
  unfold mass
  rw [inter_comm s,show sᶜ ∩ ball 0 t = ball 0 t \ s by ext; simp; tauto,
    measureReal_inter_add_sdiff₀ hn measure_ball_lt_top.ne,measureReal_def]
  change (volume (ball (0 : E 2) t)).toReal = _
  rw [EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Testing with both fillings bounds the sum of radial lengths by π. -/
lemma unit_bound_pi (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s) :
    perimeter s (ball 0 1) ≤ ENNReal.ofReal Real.pi := by
  obtain ⟨m,v,hp⟩ := PerimeterTransport.polarExists isOpen_univ hs.2.2.1
  have hl : HasLocallyFinitePerimeter univ s := ⟨subset_univ _,hs.2.1,hs.2.2.1⟩
  have hcp := Reduced.complement isOpen_univ hl hp
  rw [← compl_eq_univ_sdiff] at hcp
  have H := (ballFlux (by decide : 1 ≤ 2) isOpen_univ hl hp 0 (mem_univ _)).2
  have H' := (ballFlux (by decide : 1 ≤ 2) isOpen_univ hcp.1 hcp.2 0 (mem_univ _)).2
  have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨by
    rw [Ne,Measure.restrict_eq_zero]
    exact (isOpen_Ioi.measure_pos volume nonempty_Ioi).ne'⟩
  obtain ⟨r,hr,h,h'⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).and
    (ae_restrict_of_ae (H.and H'))).exists
  change 0 < r at hr
  obtain ⟨ha,hd,_,_,hf⟩ := h ⟨hr,subset_univ _⟩
  obtain ⟨ha',hd',_,_,hf'⟩ := h' ⟨hr,subset_univ _⟩
  have hsum : (area s 0 r).toReal + (area sᶜ 0 r).toReal = 2*r*Real.pi := by
    have ht : HasDerivAt (fun t : ℝ => t^2 * Real.pi) (2*r*Real.pi) r := by
      simpa using (((hasDerivAt_id' r).pow 2).mul_const Real.pi)
    apply (hd.add hd').unique
    apply ht.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht using disk_mass hs.2.1 ht
  have h₁ := perimeter_le_slice hs hp hr ha hf
  have h₂ := perimeter_le_slice (complement_minimizes hs) hcp.2 hr ha' hf'
  rw [perimeter_open hcp.2 isOpen_ball,← perimeter_open hp isOpen_ball] at h₂
  have hle : perimeter s (ball 0 r) ≤ ENNReal.ofReal (r * Real.pi) := by
    rcases le_total (area s 0 r).toReal (area sᶜ 0 r).toReal with he|he
    · refine h₁.trans ?_
      exact (ENNReal.ofReal_toReal ha.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · refine h₂.trans ?_
      exact (ENNReal.ofReal_toReal ha'.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  rw [← ratio hs hc hr,pow_one,ENNReal.div_le_iff (by positivity) (by finiteness),
    mul_comm,← ENNReal.ofReal_mul hr.le]
  exact hle

lemma window_scaling (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hp : IsOutwardPolar s μ ν) {U : Set (E 2)} (ho : IsOpen U)
    (hU : ∀ (a : ℝ), 0 < a → ∀ y, a • y ∈ U ↔ y ∈ U) {a : ℝ} (ha : 0 < a) :
    μ.map Subtype.val (ball 0 a ∩ U) =
      ENNReal.ofReal a * μ.map Subtype.val (ball 0 1 ∩ U) := by
  have eq : (fun x : E 2 => a • x) '' (ball 0 1 ∩ U) = ball 0 a ∩ U := by
    ext y
    obtain ⟨x,rfl⟩ := (Homeomorph.smulOfNeZero (α := E 2) a ha.ne').surjective y
    change a • x ∈ _ ↔ a • x ∈ _
    rw [(smul_right_injective (E 2) ha.ne').mem_set_image]
    simp only [mem_inter_iff,hU _ ha,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos ha,mul_lt_iff_lt_one_right ha]
  rw [Measure.map_apply measurable_subtype_coe (isOpen_ball.inter ho).measurableSet,
    Measure.map_apply measurable_subtype_coe (isOpen_ball.inter ho).measurableSet,
    ← perimeter_open hp (isOpen_ball.inter ho),← perimeter_open hp (isOpen_ball.inter ho),
    ← eq,dilate_open hs hc ha (isOpen_ball.inter ho)]

lemma sector_lower (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hp : IsOutwardPolar s μ ν) {U : Set (E 2)} (ho : IsOpen U)
    (hU : ∀ (a : ℝ), 0 < a → ∀ y, a • y ∈ U ↔ y ∈ U)
    {x : E 2} (hx : x ∈ U) (hn : ‖x‖ = 1) (hd : hasDensity 1 (μ.map Subtype.val) x 1) :
    1 ≤ μ.map Subtype.val (ball 0 1 ∩ U) := by
  let M := μ.map Subtype.val
  let b := M (ball 0 1 ∩ U)
  have hb : b ≠ ∞ := by
    apply ne_of_lt
    refine (measure_mono inter_subset_left).trans_lt ?_
    change μ.map Subtype.val (ball 0 1) < ∞
    rw [perimeter_ball hp]
    exact (unit_bound_pi hs hc).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr hrδ hr1
  change 0 < r at hr
  change r < 1 at hr1
  have hsm : 0 < 1-r := sub_pos.mpr hr1
  have hbig : 0 < 1+r := by linarith
  have he : M (ball x r) + M (ball 0 (1-r) ∩ U) ≤ M (ball 0 (1+r) ∩ U) := by
    have hdis : Disjoint (ball x r) (ball 0 (1-r) ∩ U) := by
      apply disjoint_left.mpr
      intro y hy h
      have H := dist_triangle x y 0
      rw [dist_zero_right,hn,dist_comm x y] at H
      linarith [mem_ball.mp hy,mem_ball.mp h.1]
    rw [← measure_union hdis (isOpen_ball.inter ho).measurableSet]
    apply measure_mono
    apply union_subset
    · intro y hy
      refine ⟨?_,hsub (ball_subset_ball (le_of_lt hrδ) hy)⟩
      rw [mem_ball]
      have H := dist_triangle y x 0
      rw [dist_zero_right x,hn] at H
      linarith [mem_ball.mp hy]
    · exact inter_subset_inter (ball_subset_ball (by linarith)) (Subset.refl _)
  have hw (a : ℝ) (ha : 0 < a) : M (ball 0 a ∩ U) = ENNReal.ofReal a * b :=
    window_scaling hs hc hp ho hU ha
  rw [hw _ hsm,hw _ hbig,show 1+r = 2*r + (1-r) by ring,
    ENNReal.ofReal_add (by positivity) hsm.le,add_mul] at he
  have hle := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb)).mp he
  have hw1 : ω 1 = 2 := by
    change volume (ball (0 : E 1) 1) = _
    rw [Jumps.ballVol]
    norm_num
  unfold densityRatio
  rw [hw1,pow_one,ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm b]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hle
  exact hle

lemma at_most_three (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hp : IsOutwardPolar s μ ν) (D : Finset (E 2))
    (hd : ∀ x ∈ D, ‖x‖ = 1 ∧ hasDensity 1 (μ.map Subtype.val) x 1) :
    D.card ≤ 3 := by
  classical
  let U := fun x : E 2 => ⋂ y ∈ D.erase x, {z : E 2 | ⟪z,y⟫ < ⟪z,x⟫}
  let W := fun x => ball 0 1 ∩ U x
  let M := μ.map Subtype.val
  have ho (x) : IsOpen (U x) := isOpen_biInter_finset fun y _ =>
    isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have low (x) (hx : x ∈ D) : 1 ≤ M (W x) := by
    have hn := (hd x hx).1
    refine sector_lower hs hc hp (ho x) ?_ (x := x) ?_ hn (hd x hx).2
    · intro a ha z
      simp only [U,mem_iInter,mem_ofPred_eq,real_inner_smul_left,mul_lt_mul_iff_right₀ ha]
    · simp only [U,mem_iInter,mem_ofPred_eq,real_inner_self_eq_norm_sq,hn,one_pow]
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      exact (inner_lt_one_iff_real_of_norm_eq_one hn (hd y hy).1).mpr hne.symm
  have dis : Set.PairwiseDisjoint (↑D) W := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hz hz'
    have h : ⟪z,y⟫ < ⟪z,x⟫ :=
      mem_iInter₂.mp hz.2 y (Finset.mem_erase.mpr ⟨hne.symm,hy⟩)
    exact h.not_ge (show ⟪z,x⟫ < ⟪z,y⟫ from
      mem_iInter₂.mp hz'.2 x (Finset.mem_erase.mpr ⟨hne,hx⟩)).le
  have bound : (D.card : ℝ≥0∞) < 4 := calc
    _ = ∑ _x ∈ D, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ x ∈ D, M (W x) := Finset.sum_le_sum low
    _ = M (⋃ x ∈ D, W x) := (measure_biUnion_finset dis
      (fun x _ => (isOpen_ball.inter (ho x)).measurableSet)).symm
    _ ≤ M (ball 0 1) := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
    _ = perimeter s (ball 0 1) := perimeter_ball hp _ _
    _ ≤ ENNReal.ofReal Real.pi := unit_bound_pi hs hc
    _ < 4 := by simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 4) |>.mpr Real.pi_lt_four
  have : D.card < 4 := by exact_mod_cast bound
  omega

open private Varifold.fixed from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialHomogeneity

lemma density_support {x : E 2} (h : hasDensity 1 M x 1) : x ∈ M.support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro W hw
  obtain ⟨δ,hδ,hW⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨r,hr,hpos⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and
    (h.eventually (lt_mem_nhds zero_lt_one))).exists
  refine lt_of_lt_of_le ?_ (measure_mono ((ball_subset_ball hr.2.le).trans hW))
  by_contra! he
  simp [densityRatio,nonpos_iff_eq_zero.mp he] at hpos

private def cut (x : E 2) := -expNegInvGlue (2-‖x‖^2)
private lemma cut_smooth : ContDiff ℝ 1 cut :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).neg
private lemma cut_compact : HasCompactSupport cut := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (by simp [cut,expNegInvGlue.zero_of_nonpos (show 2-‖x‖^2 ≤ 0 by nlinarith)])

private lemma cut_deriv (x v : E 2) :
    fderiv ℝ cut x v =
      (2-‖x‖^2)⁻¹^2 * expNegInvGlue (2-‖x‖^2) * (2 * ⟪x,v⟫) := by
  have he (t : ℝ) : HasDerivAt expNegInvGlue (t⁻¹^2 * expNegInvGlue t) t := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  have hd := ((he _).comp_hasFDerivAt x
    (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_sub (2:ℝ))).neg
  rw [show fderiv ℝ cut x = _ from hd.fderiv]
  simp

lemma balanced (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    {V : Varifold Whole 1} (hv : V.IsUnitBoundary s)
    (v : E 2) (hn : ∀ᵐ x ∂V.weight, 0 ≤ ⟪x.val,v⟫)
    {d : E 2} (hd : hasDensity 1 V.ambientWeight d 1) (hunit : ‖d‖ = 1) :
    ⟪d,v⟫ = 0 := by
  obtain ⟨ν,_,hp,_⟩ := hv.2
  have st := PerimeterStationarity.stationary hs hv
  have hratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : V.massRatio 0 a = V.massRatio 0 b := by
    unfold Varifold.massRatio Varifold.ballMass Varifold.ambientWeight
    rw [perimeter_ball hp,perimeter_ball hp,ratio hs hc ha,ratio hs hc hb]
  let X : VariationTest Whole := ⟨fun x => cut x • v,
    cut_smooth.smul contDiff_const,cut_compact.smul_right,subset_univ _⟩
  let g := fun x => fderiv ℝ cut x v
  have hg : Continuous g := (cut_smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : IsLocallyFiniteMeasure V.ambientWeight := by
    refine ⟨fun x => ⟨ball x 1,ball_mem_nhds x one_pos,?_⟩⟩
    exact lt_top_iff_ne_top.mpr (Varifold.ballMass_finite V x ⟨le_rfl,mem_univ _,one_pos,subset_univ _⟩)
  have hint : Integrable g V.ambientWeight := by
    apply hg.integrable_of_hasCompactSupport
    exact HasCompactSupport.of_support_subset_isCompact (cut_compact.fderiv ℝ).isCompact
      (fun x hx => subset_tsupport _ (show fderiv ℝ cut x ≠ 0 from fun h => hx (by simp [g,h])))
  have hz : ∫ x, g x ∂V.ambientWeight = 0 := by
    rw [Varifold.ambientWeight,Varifold.weight,Measure.map_map measurable_subtype_coe measurable_fst,
      integral_map (by fun_prop) hg.aestronglyMeasurable]
    refine Eq.trans ?_ (st X)
    apply integral_congr_ae
    filter_upwards [V.val.support_mem_ae] with z hz
    have he := Varifold.fixed V 0 le_rfl st hratio z hz
    rw [sub_zero] at he
    have hf := (cut_smooth.differentiable one_ne_zero z.1.val).hasFDerivAt.smul_const v
    have ht : (z.2.val.comp (fderiv ℝ X.val z.1.val)).toLinearMap =
        (fderiv ℝ cut z.1.val).toLinearMap.smulRight (z.2.val v) := by
      rw [show fderiv ℝ X.val z.1.val = _ from hf.fderiv]
      ext1 u
      simp
    change fderiv ℝ cut z.1.val v = _
    rw [tangentialDiv,ht,LinearMap.trace_smulRight]
    change _ = fderiv ℝ cut z.1.val (z.2.val v)
    have he' : ContinuousLinearMap.adjoint z.2.val = z.2.val := z.2.property.1.2
    rw [cut_deriv,cut_deriv,← he',ContinuousLinearMap.adjoint_inner_right,he]
  have hnn : 0 ≤ᵐ[V.ambientWeight] g := by
    change ∀ᵐ x ∂V.ambientWeight, 0 ≤ g x
    rw [Varifold.ambientWeight,(MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet).ae_map_iff]
    filter_upwards [hn] with y hy
    change 0 ≤ fderiv ℝ cut y.val v
    rw [cut_deriv]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
      (mul_nonneg (by norm_num) hy)
  have ha := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hz
  have hzero : g d = 0 := Measure.support_subset_of_isClosed
    (isClosed_eq hg continuous_const) ha (density_support hd)
  change fderiv ℝ cut d v = 0 at hzero
  rw [cut_deriv,hunit] at hzero
  have hpos := expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ) < 2-1^2)
  exact (mul_eq_zero.mp (mul_eq_zero.mp hzero |>.resolve_left (by positivity))).resolve_left
    (by norm_num)

private def J (x : E 2) : E 2 := WithLp.toLp 2 ![-x 1,x 0]

private lemma skew (x y : E 2) : ⟪x,J y⟫ = -⟪y,J x⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,J]
  ring

private lemma perp (x : E 2) : ⟪x,J x⟫ = 0 := by linarith [skew x x]

private lemma J_ne {x : E 2} (h : ‖x‖ = 1) : J x ≠ 0 := by
  intro he
  have hx : x = 0 := by
    ext i
    fin_cases i
    · simpa [J] using congrArg (fun z : E 2 => z 1) he
    · simpa [J] using congrArg (fun z : E 2 => z 0) he
  simp [hx] at h

private lemma off {v : E 2} (hv : v ≠ 0) : ∀ᵐ p ∂volume, ⟪p,v⟫ ≠ 0 := by
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]
  filter_upwards [Rigidity.off_plane hu 0] with p hp h
  exact hp (by rw [real_inner_smul_right,h,mul_zero])

private def wedge (u v : E 2) := {p : E 2 | 0 < ⟪p,u⟫ ∧ 0 < ⟪p,v⟫}

private lemma wedge_open (u v : E 2) : IsOpen (wedge u v) := by
  change IsOpen ({p : E 2 | 0 < ⟪p,u⟫} ∩ {p | 0 < ⟪p,v⟫})
  exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
    (isOpen_lt continuous_const (continuous_id.inner continuous_const))

private lemma phase (hs : GloballyMinimizesPerimeter s) (hp : IsOutwardPolar s μ ν)
    (u v : E 2) (h : ∀ᵐ y ∂μ, y.val ∉ wedge u v) :
    ∃ P : Prop, ∀ᵐ p ∂volume, p ∈ wedge u v → (p ∈ s ↔ P) := by
  have lin (w : E 2) : IsLinearMap ℝ (fun x : E 2 => ⟪x,w⟫) :=
    ⟨fun x y => inner_add_left x y w,fun a x => real_inner_smul_left x w a⟩
  obtain ⟨c,hc⟩ := constant_off_boundary hs hp (wedge_open u v)
    ((convex_halfSpace_gt (lin u) 0).inter (convex_halfSpace_gt (lin v) 0)).isPreconnected h
  refine ⟨c = 1,?_⟩
  filter_upwards [hc] with p hp hm
  rw [← hp hm]
  by_cases hx : p ∈ s <;> simp [characteristic,hx]

private lemma jump (hp : IsOutwardPolar s μ ν) {x : E 2}
    (hx : hasDensity 1 (μ.map Subtype.val) x 1)
    {U W : Set (E 2)} {P Q : Prop}
    (hU : ∀ᵐ p ∂volume, p ∈ U → (p ∈ s ↔ P))
    (hW : ∀ᵐ p ∂volume, p ∈ W → (p ∈ s ↔ Q))
    {O : Set (E 2)} (ho : IsOpen O) (hxo : x ∈ O)
    (hc : ∀ᵐ p ∂volume, p ∈ O → p ∈ U ∨ p ∈ W) : ¬ (P ↔ Q) := by
  classical
  intro he
  have hpos := (Measure.mem_support_iff_forall x).mp (density_support hx) O (ho.mem_nhds hxo)
  rw [Measure.map_apply measurable_subtype_coe ho.measurableSet,← perimeter_open hp ho] at hpos
  let c : ℝ := if P then 1 else 0
  have ha : ∀ᵐ p ∂volume, p ∈ O → characteristic s p = c := by
    filter_upwards [hc,hU,hW] with p h h₁ h₂ hm
    have H := (h hm).elim h₁ (fun h' => (h₂ h').trans he.symm)
    by_cases hP : P
    · simp [characteristic,c,hP,H.mpr hP]
    · simp [characteristic,c,hP,mt H.mp hP]
  apply hpos.not_ge
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun _ => ?_
  have e : (fun p => characteristic s p * divergence X p) =ᵐ[volume]
      fun p => c * divergence X p := by
    filter_upwards [ha] with p hh
    by_cases h : p ∈ O
    · rw [hh h]
    · rw [BV.divZero (show p ∉ tsupport X from fun m => h (hX.2.2 m)),mul_zero,mul_zero]
  rw [BV.action_eq _ hX.2.2,BV.action,integral_congr_ae e,integral_const_mul,
    Reduced.divInt hX,mul_zero,ENNReal.ofReal_zero]

private lemma triple (hs : GloballyMinimizesPerimeter s) (hp : IsOutwardPolar s μ ν)
    (x y z u v : E 2) (hx : hasDensity 1 (μ.map Subtype.val) x 1)
    (hy : hasDensity 1 (μ.map Subtype.val) y 1) (hz : hasDensity 1 (μ.map Subtype.val) z 1)
    (hcar : ∀ᵐ p ∂μ, p.val ≠ 0 → ‖p.val‖⁻¹ • p.val ∈ ({x,y,z} : Set (E 2)))
    (hxu : 0 < ⟪x,u⟫) (hxv : ⟪x,v⟫ = 0) (hyu : ⟪y,u⟫ = 0) (hyv : 0 < ⟪y,v⟫)
    (hzu : ⟪z,u⟫ = -1) (hzv : ⟪z,v⟫ = -1) : False := by
  have empty (a b : E 2) (h : x ∉ wedge a b ∧ y ∉ wedge a b ∧ z ∉ wedge a b) :
      ∀ᵐ p ∂μ, p.val ∉ wedge a b := by
    filter_upwards [hcar] with p hmem hm
    have hn : p.val ≠ 0 := by
      intro he
      simpa [he] using hm.1
    have ht : ‖p.val‖⁻¹ • p.val ∈ wedge a b := by
      unfold wedge
      simp only [mem_ofPred_eq,real_inner_smul_left]
      exact ⟨mul_pos (by positivity) hm.1,mul_pos (by positivity) hm.2⟩
    have he := hmem hn
    simp only [mem_insert_iff,mem_singleton_iff] at he
    rcases he with e|e|e
    · exact h.1 (e ▸ ht)
    · exact h.2.1 (e ▸ ht)
    · exact h.2.2 (e ▸ ht)
  obtain ⟨P,hP⟩ := phase hs hp u v (empty _ _ (by simp [wedge,hxv,hyu,hzu]))
  obtain ⟨Q,hQ⟩ := phase hs hp (-v) (u-v) (empty _ _ (by
    simp [wedge,inner_neg_right,inner_sub_right,hxv,hyu,hzu,hzv,hyv.not_gt]))
  obtain ⟨R,hR⟩ := phase hs hp (-u) (v-u) (empty _ _ (by
    simp [wedge,inner_neg_right,inner_sub_right,hxv,hyu,hzu,hzv,hxu.not_gt]))
  have hPQ : ¬ (P ↔ Q) := by
    refine jump hp hx hP hQ (wedge_open u (u-v))
      ⟨hxu,by rw [inner_sub_right,hxv,sub_zero]; exact hxu⟩ ?_
    filter_upwards [off (show v ≠ 0 from fun h => by simp [h] at hyv)] with p hd hm
    rcases hd.lt_or_gt with h|h
    · exact Or.inr ⟨by rw [inner_neg_right,neg_pos]; exact h,hm.2⟩
    · exact Or.inl ⟨hm.1,h⟩
  have hPR : ¬ (P ↔ R) := by
    refine jump hp hy hP hR (wedge_open v (v-u))
      ⟨hyv,by rw [inner_sub_right,hyu,sub_zero]; exact hyv⟩ ?_
    filter_upwards [off (show u ≠ 0 from fun h => by simp [h] at hxu)] with p hd hm
    rcases hd.lt_or_gt with h|h
    · exact Or.inr ⟨by rw [inner_neg_right,neg_pos]; exact h,hm.2⟩
    · exact Or.inl ⟨h,hm.1⟩
  have hQR : ¬ (Q ↔ R) := by
    refine jump hp hz hQ hR (wedge_open (-v) (-u))
      (by simp [wedge,inner_neg_right,hzu,hzv]) ?_
    have huv : u-v ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,hxv] at hxu
      exact lt_irrefl _ hxu
    filter_upwards [off huv] with p hd hm
    rcases hd.lt_or_gt with h|h
    · exact Or.inr ⟨hm.2,by rw [← neg_sub u v,inner_neg_right,neg_pos]; exact h⟩
    · exact Or.inl ⟨hm.1,h⟩
  tauto

/-- If all the directions lie in a closed semicircle, the stationary
first variation forces concentration on its diameter. -/
lemma semicircle (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hpos : 0 < perimeter s (ball 0 1)) {V : Varifold Whole 1} (hv : V.IsUnitBoundary s)
    {D : Set (E 2)} (hd : ∀ x ∈ D, ‖x‖ = 1 ∧ hasDensity 1 V.ambientWeight x 1)
    (hcar : ∀ᵐ p ∂V.weight, p.val ≠ 0 → ‖p.val‖⁻¹ • p.val ∈ D)
    (v : E 2) (hne : v ≠ 0) (h : ∀ x ∈ D, 0 ≤ ⟪x,v⟫) :
    ∃ e : E 2, ‖e‖ = 1 ∧ s =ᵐ[euclideanVolume 2] {x | ⟪x,e⟫ < 0} := by
  obtain ⟨ν,_,hp,_⟩ := hv.2
  have hn : ∀ᵐ p ∂V.weight, 0 ≤ ⟪p.val,v⟫ := by
    filter_upwards [hcar] with p hmem
    by_cases hz : p.val = 0
    · simp [hz]
    have he := h _ (hmem hz)
    rw [real_inner_smul_left] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)
  apply line_classification hs hpos hp (e := ‖v‖⁻¹ • v)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]
  filter_upwards [hcar] with p hmem
  by_cases hz : p.val = 0
  · simp [hz]
  obtain ⟨hu,hd'⟩ := hd _ (hmem hz)
  have he := balanced hs hc hv v hn hd' hu
  rw [real_inner_smul_left] at he
  rw [real_inner_smul_right, (mul_eq_zero.mp he).resolve_left (by positivity), mul_zero]

end A056.PlanarCone

namespace A056
open PlanarCone

/-- The sector proof uses the supplied stationarity and radial support
results directly. No conditional upstream theorem is needed. -/
theorem planarCone_conditional : PlanarConeSpec.conclusion := by
  classical
  intro s hs hc hpos
  obtain ⟨V,hv⟩ := PerimeterTransport.existence (m := 1) isOpen_univ hs.2.1 hs.2.2.1
  obtain ⟨ν,_,hp,_⟩ := hv.2
  obtain ⟨D,hfin,hd,hcar⟩ := finite_rays hs hc hp
  have hcard := at_most_three hs hc hp hfin.toFinset
    (fun x hx => hd x (hfin.mem_toFinset.mp hx))
  by_contra hbad
  have negative (v : E 2) (hne : v ≠ 0) : ∃ x ∈ D, ⟪x,v⟫ < 0 := by
    by_contra! hn
    exact hbad (semicircle hs hc hpos hv hd hcar v hne hn)
  obtain ⟨x,hx,_⟩ := negative (WithLp.toLp 2 ![1,0])
    (by intro h; simpa using congrArg (fun p : E 2 => p 0) h)
  have hj := J_ne (hd x hx).1
  obtain ⟨y,hy,hy'⟩ := negative (-J x) (neg_ne_zero.mpr hj)
  rw [inner_neg_right,neg_lt_zero] at hy'
  obtain ⟨z,hz,hz'⟩ := negative (J x) hj
  have hxy : x ≠ y := by rintro rfl; rw [perp] at hy'; exact lt_irrefl _ hy'
  have hxz : x ≠ z := by rintro rfl; rw [perp] at hz'; exact lt_irrefl _ hz'
  have hyz : y ≠ z := by rintro rfl; exact (lt_asymm hy' hz')
  have he : ({x,y,z} : Finset (E 2)) = hfin.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      apply hfin.mem_toFinset.mpr
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    · simpa [hxy,hxz,hyz] using hcard
  have hD (p : E 2) (hm : p ∈ D) : p ∈ ({x,y,z} : Set (E 2)) := by
    have ht := hfin.mem_toFinset.mpr hm
    rw [← he] at ht
    simpa using ht
  have hx' : 0 < ⟪x,-J y⟫ := by rw [inner_neg_right,skew,neg_neg]; exact hy'
  have hz'' : ⟪z,-J y⟫ < 0 := by
    obtain ⟨t,ht,ht'⟩ := negative (-J y) (neg_ne_zero.mpr (J_ne (hd y hy).1))
    have hm := hD t ht
    simp only [mem_insert_iff,mem_singleton_iff] at hm
    rcases hm with rfl|rfl|rfl
    · exact (lt_asymm hx' ht').elim
    · rw [inner_neg_right,perp,neg_zero] at ht'
      exact (lt_irrefl _ ht').elim
    · exact ht'
  let u := (-⟪z,-J y⟫)⁻¹ • (-J y)
  let v := (-⟪z,J x⟫)⁻¹ • J x
  refine triple hs hp x y z u v (hd x hx).2 (hd y hy).2 (hd z hz).2
    (hcar.mono fun p hm hn => hD _ (hm hn)) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold u
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (neg_pos.mpr hz'')) hx'
  · simp [v,real_inner_smul_right,perp]
  · simp [u,real_inner_smul_right,inner_neg_right,perp]
  · unfold v
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (neg_pos.mpr hz')) hy'
  · unfold u
    rw [real_inner_smul_right,inv_neg,neg_mul,inv_mul_cancel₀ hz''.ne]
  · unfold v
    rw [real_inner_smul_right,inv_neg,neg_mul,inv_mul_cancel₀ hz'.ne]

end A056

theorem _root_.«A056».«planarCone» : _root_.«A056».«PlanarConeSpec».«conclusion» :=
  @_root_.«A056».«planarCone_conditional»
