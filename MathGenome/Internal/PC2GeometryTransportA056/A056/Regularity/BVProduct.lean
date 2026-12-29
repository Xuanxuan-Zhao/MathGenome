import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.BVProduct
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterScaling
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
namespace A056.BVProduct
open Smoothing PerimeterScaling BV
variable {n k : ℕ} (L : Submodule ℝ (E n)) (J : E k ≃ₗᵢ[ℝ] ↥Lᗮ)

@[simp] lemma proj_add (u : L) (v : E k) : projection L J (assemble L J (u,v)) = v := by
  have h : u.val ∈ Lᗮᗮ := by simp
  simp [projection, assemble, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

def coords : L × E k ≃ₜ E n where
  toFun := assemble L J
  invFun x := (L.orthogonalProjectionOnto x, projection L J x)
  left_inv := by
    rintro ⟨u,v⟩
    apply Prod.ext
    · simp [assemble, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (J v).property,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    · exact proj_add L J u v
  right_inv x := by
    simp only [assemble, projection, LinearIsometryEquiv.apply_symm_apply]
    exact Submodule.starProjection_add_starProjection_orthogonal (K := L) x
  continuous_toFun := by unfold assemble; fun_prop
  continuous_invFun := by unfold projection; fun_prop

lemma mp : MeasurePreserving (assemble L J) (volume.prod volume) volume :=
  (OrthogonalVolumeSplit.add_preserving L Lᗮ rfl).comp
    ((MeasurePreserving.id volume).prod J.measurePreserving)

lemma fiber {u : E n → ℝ} (hu : L1Loc univ u)
    (hw : ∀ v ∈ L, weak univ [v] (byFunction univ u) 0)
    {t : ℝ} (ht : 0 < t) (a b : L) (y : E k) :
    smooth (byFunction univ u) t (assemble L J (a,y)) =
      smooth (byFunction univ u) t (assemble L J (b,y)) := by
  have hr := (functionSmooth univ u isOpen_univ (locallyIntegrableOn_univ.mpr
    (locallyIntegrable_iff.mpr fun K h => hu K h (subset_univ _)))).1
  let f := smooth (byFunction univ u) t
  have hd : Differentiable ℝ f := by
    have h := (hr t ht).1
    rw [show inside (univ : Set (E n)) t = univ from Set.eq_univ_of_forall
      (fun _ => subset_univ _), contDiffOn_univ] at h
    exact h.differentiable (by simp)
  let g := fun z : L => z.val + (J y).val
  have dg (z : L) : HasFDerivAt g L.subtypeL z :=
    L.subtypeL.hasFDerivAt.add_const _
  apply is_const_of_fderiv_eq_zero (hd.comp (show Differentiable ℝ g from
    fun z => (dg z).differentiableAt)) _ a b
  intro z
  rw [((hd (g z)).hasFDerivAt.comp z (dg z)).fderiv]
  exact ContinuousLinearMap.ext fun v =>
    commute univ _ 0 [v.val] isOpen_univ hr (hw _ v.property) t ht
      (show g z ∈ inside univ t from subset_univ _)

lemma section_exists {s : Set (E n)} (hs : HasLocallyFinitePerimeter univ s)
    (hw : ∀ v ∈ L, weak univ [v] (byFunction univ (characteristic s)) 0) :
    ∃ t : Set (E k), MeasurableSet t ∧
      characteristic s =ᵐ[volume] characteristic t ∘ projection L J := by
  let u := characteristic s
  let B (i : ℕ) := closedBall (0 : E n) (i : ℝ)
  have hex (i : ℕ) : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧
      ∀ᵐ x ∂(volume : Measure (E n)), x ∈ B i →
        Tendsto (fun j => smooth (byFunction univ u) (r j) x) atTop (𝓝 (u x)) := by
    have h := localLp univ u 1 isOpen_univ le_rfl ENNReal.one_lt_top
      (fun K hk hK => memLp_one_iff_integrable.mpr (hs.2.2.1 K hk hK))
      (B i) (isCompact_closedBall _ _) (subset_univ _)
    obtain ⟨r,hr,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h).exists_seq_tendsto_ae'
    exact ⟨r,hr,(ae_restrict_iff' measurableSet_closedBall).mp ha⟩
  choose r hr ha using hex
  let S := toMeasurable volume s
  have hu : ∀ᵐ x ∂(volume : Measure (E n)), (∀ i, x ∈ B i →
        Tendsto (fun j => smooth (byFunction univ u) (r i j) x) atTop (𝓝 (u x))) ∧
        u x = characteristic S x := by
    refine (ae_all_iff.mpr ha).and ?_
    filter_upwards [hs.2.1.toMeasurable_ae_eq] with x hx
    exact congrArg (fun b : Prop => @ite ℝ b (Classical.propDecidable b) 1 0)
      (propext (show x ∈ S ↔ x ∈ s from Iff.of_eq hx)).symm
  have hp := (mp L J).quasiMeasurePreserving.ae hu
  obtain ⟨a,ha'⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  let t := (fun y => assemble L J (a,y)) ⁻¹' S
  refine ⟨t, (measurableSet_toMeasurable _ _).preimage
    ((mp L J).measurable.comp (measurable_const.prodMk measurable_id)), ?_⟩
  have emb : MeasurableEmbedding (assemble L J) := (coords L J).measurableEmbedding
  rw [← (mp L J).map_eq]
  apply emb.ae_map_iff.mpr
  filter_upwards [hp, Measure.quasiMeasurePreserving_snd.ae ha'] with p h h'
  rcases p with ⟨b,y⟩
  simp only [Function.comp_apply,proj_add]
  obtain ⟨i,hi⟩ := exists_nat_gt (max (dist (assemble L J (a,y)) 0)
    (dist (assemble L J (b,y)) 0))
  have h1 := h.1 i (mem_closedBall.mpr (le_max_right _ _ |>.trans hi.le))
  have h2 := h'.1 i (mem_closedBall.mpr (le_max_left _ _ |>.trans hi.le))
  have he := h1.congr' (show ∀ᶠ j in atTop, smooth (byFunction univ u) (r i j)
      (assemble L J (b,y)) = smooth (byFunction univ u) (r i j) (assemble L J (a,y)) from
    ((hr i).eventually self_mem_nhdsWithin).mono fun j hj =>
      fiber L J hs.2.2.1 hw hj b a y)
  exact (tendsto_nhds_unique he h2).trans h'.2

lemma cone {s : Set (E n)} {t : Set (E k)} (ht : MeasurableSet t)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hc : IsSetCone s) : IsSetCone t := by
  refine ⟨ht.nullMeasurableSet, fun a ha => ?_⟩
  have h := ((Measure.quasiMeasurePreserving_smul volume ha.ne').ae he).and
    ((hc.2 a ha).and he)
  obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod ((mp L J).quasiMeasurePreserving.ae h)).exists
  filter_upwards [hu] with y hy
  have eq := hy.1.symm.trans (hy.2.1.trans hy.2.2)
  have e : projection L J (a • assemble L J (u,y)) = a • y := by
    rw [show a • assemble L J (u,y) = assemble L J (a • u,a • y) by
      simp [assemble,smul_add],proj_add]
  simpa only [Function.comp_apply, e, proj_add] using eq

def inc : E k →L[ℝ] E n := Lᗮ.subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap
def pr : E n →L[ℝ] E k :=
  J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Lᗮ.orthogonalProjectionOnto

lemma normalDiv {F : E n → E k} (hF : ContDiff ℝ 1 F) (u : L) (v : E k) :
    divergence (inc L J ∘ F) (assemble L J (u,v)) =
    divergence (fun y => F (assemble L J (u,y))) v := by
  let x := assemble L J (u,v)
  have d := (hF.differentiable one_ne_zero x).hasFDerivAt
  have g : HasFDerivAt (fun y => assemble L J (u,y)) (inc L J) v :=
    (inc L J).hasFDerivAt.const_add u.val
  unfold divergence
  rw [((inc L J).hasFDerivAt.comp x d).fderiv,
    (show fderiv ℝ (fun y => F (assemble L J (u,y))) v = _ from (d.comp v g).fderiv)]
  exact LinearMap.trace_comp_comm' (fderiv ℝ F x).toLinearMap (inc L J).toLinearMap

variable {s : Set (E n)} {t : Set (E k)}
lemma normalAction (hs : HasLocallyFinitePerimeter univ s)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    {F : E n → E k} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    action (characteristic s) (inc L J ∘ F) =
      ∫ u : L, action (characteristic t) (fun y => F (assemble L J (u,y))) := by
  have hX : IsBVTest univ (inc L J ∘ F) :=
    ⟨(inc L J).contDiff.comp hF,hc.comp_left (map_zero _),subset_univ _⟩
  have emb : MeasurableEmbedding (assemble L J) := (coords L J).measurableEmbedding
  have hi := (mp L J).integrable_comp_emb emb |>.mpr (intTest hs.2.2.1 hX)
  unfold action
  rw [← (mp L J).integral_comp emb]
  refine (integral_prod _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ((mp L J).quasiMeasurePreserving.ae he)] with u hu
  apply integral_congr_ae
  filter_upwards [hu] with v hv
  simp only [Function.comp_apply,proj_add] at hv
  simp only [Function.comp_apply, hv, normalDiv L J hF]

lemma action_smul (c : ℝ) {X : E k → E k} (h : ContDiff ℝ 1 X) :
    action (characteristic t) (fun y => c • X y) = c * action (characteristic t) X := by
  unfold action divergence
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change characteristic t x * LinearMap.trace ℝ (E k) (fderiv ℝ (c • X) x).toLinearMap = c * (characteristic t x * _)
  rw [((h.differentiable one_ne_zero x).hasFDerivAt.const_smul c).fderiv,
    ContinuousLinearMap.toLinearMap_smul, map_smul,smul_eq_mul,mul_left_comm]

lemma section_perimeter (hs : HasLocallyFinitePerimeter univ s)
    (ht : MeasurableSet t) (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J) :
    HasLocallyFinitePerimeter univ t := by
  refine ⟨subset_univ _,ht.nullMeasurableSet,charLoc ht.nullMeasurableSet,?_⟩
  intro U _ hU _
  let b : ContDiffBump (0 : L) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ 1 (fun x => b x) := b.contDiff (n := 1)
  have hc := (b.hasCompactSupport.isCompact.prod hU).image (coords L J).continuous
  obtain ⟨W,hW,hw,hcW⟩ := exists_isOpen_superset_and_isCompact_closure hc
  have hf := hs.2.2.2 W hW hcW (subset_univ _)
  have hp : 0 < ∫ x, b x := b.integral_pos
  refine lt_of_le_of_lt (b := ENNReal.ofReal
    ((bvVariation (characteristic s) W).toReal / ∫ x, b x)) ?_ ENNReal.ofReal_lt_top
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun h1 => ?_
  let F := fun x => b (L.orthogonalProjectionOnto x) • X (pr L J x)
  have hd : ContDiff ℝ 1 F := (hb.comp L.orthogonalProjectionOnto.contDiff).smul
    (hX.1.comp (pr L J).contDiff)
  have hsub : tsupport F ⊆ coords L J '' (tsupport (⇑b) ×ˢ closure U) := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    refine ⟨(coords L J).symm x,⟨subset_tsupport _ ?_,
      subset_closure (hX.2.2 (subset_tsupport _ ?_))⟩,(coords L J).apply_symm_apply _⟩
    · change b (L.orthogonalProjectionOnto x) ≠ 0
      exact fun h => hx (by simp [F,h])
    · change X (pr L J x) ≠ 0
      exact fun h => hx (by simp [F,h])
  have hF : HasCompactSupport F := hc.of_isClosed_subset isClosed_closure hsub
  have hY : IsBVTest W (inc L J ∘ F) := by
    refine ⟨(inc L J).contDiff.comp hd,hF.comp_left (map_zero _), ?_⟩
    refine Subset.trans (b := tsupport F) (closure_mono ?_) (hsub.trans hw)
    intro x hx hz
    exact hx (by simp [show F x = 0 from hz])
  have hbound (x) : ‖(inc L J ∘ F) x‖ ≤ 1 := by
    change ‖J (F x)‖ ≤ 1
    rw [J.norm_map]
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (h1 _)
  have hle : ENNReal.ofReal (action (characteristic s) (inc L J ∘ F)) ≤
      bvVariation (characteristic s) W := by
    rw [← action_eq _ hY.2.2]
    exact le_iSup_of_le _ (le_iSup_of_le hY (le_iSup_of_le hbound le_rfl))
  have eq (u : L) : (fun y => F (assemble L J (u,y))) = fun y => b u • X y := by
    funext y
    have h := congrArg Prod.fst ((coords L J).symm_apply_apply (u,y))
    change L.orthogonalProjectionOnto (assemble L J (u,y)) = u at h
    change b _ • X (projection L J (assemble L J (u,y))) = _
    rw [h,proj_add]
  rw [normalAction L J hs he hd hF] at hle
  simp_rw [eq,action_smul _ hX.1] at hle
  rw [integral_mul_const] at hle
  rw [action_eq _ hX.2.2]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hp).mpr
    ((ENNReal.ofReal_le_iff_le_toReal hf.ne).mp hle))

variable {X : E n → E n}
def tang (t : Set (E k)) (v : L) (X : E n → E n) (x : E n) :=
  characteristic t (pr L J x) * ⟪v.val, fderiv ℝ X x v.val⟫

lemma tang_zero (ht : MeasurableSet t) (h : IsBVTest univ X) (v : L) :
    Integrable (tang L J t v X) ∧ (∫ x, tang L J t v X x) = 0 := by
  let A := pr L J ⁻¹' t
  have hA : MeasurableSet A := ht.preimage (pr L J).continuous.measurable
  let f := A.indicator (fun _ => v.val)
  have eq (Y : E n → E n) (z : E n) :
      innerSL ℝ (f z) (Y z) = characteristic t (pr L J z) * ⟪v.val,Y z⟫ := by
    by_cases hz : pr L J z ∈ t <;> simp [f,A,characteristic,hz]
  have hi (Y : E n → E n) (hy : Continuous Y) (hc : HasCompactSupport Y) :
      Integrable (fun z => innerSL ℝ (f z) (Y z)) := by
    have e : (fun z => innerSL ℝ (f z) (Y z)) = A.indicator (fun z => ⟪v.val,Y z⟫) := by
      funext z
      by_cases hz : z ∈ A <;> simp [f,hz]
    rw [e]
    exact ((continuous_const.inner hy).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun w => ⟪v.val,w⟫) (inner_zero_right _))).indicator hA
  have hi' := hi _ ((h.1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v.val)))
    (h.2.1.fderiv_apply ℝ v.val)
  have hf (z : E n) : HasLineDerivAt ℝ f 0 z v.val := by
    have hv : pr L J v.val = 0 := by
      have h' : v.val ∈ Lᗮᗮ := by simp
      simp [pr,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h']
    unfold HasLineDerivAt
    rw [show (fun a : ℝ => f (z + a • v.val)) = fun _ => f z by
      funext a; by_cases hz : pr L J z ∈ t <;> simp [f,A,mem_preimage,hv,hz]]
    exact hasDerivAt_const _ _
  have H := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := innerSL ℝ) (f := f) (f' := fun _ => 0)
    (g := X) (g' := fun z => fderiv ℝ X z v.val) (v := v.val)
    (by simp) hi' (hi X h.1.continuous h.2.1) (fun z _ => hf z)
    (fun z _ => (h.1.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt v.val)
  simp_rw [eq (fun z => fderiv ℝ X z v.val)] at hi' H
  exact ⟨hi',by simpa [tang] using H⟩

lemma normal_only (ht : MeasurableSet t)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (h : IsBVTest univ X) (hs : HasLocallyFinitePerimeter univ s) :
    action (characteristic s) X = action (characteristic s) (inc L J ∘ (pr L J ∘ X)) := by
  let b := stdOrthonormalBasis ℝ L
  have eq (x : E n) : divergence X x - divergence (inc L J ∘ (pr L J ∘ X)) x =
      ∑ i, ⟪(b i).val,fderiv ℝ X x (b i).val⟫ := by
    have d := (h.1.differentiable one_ne_zero x).hasFDerivAt
    unfold divergence
    rw [((inc L J).hasFDerivAt.comp x ((pr L J).hasFDerivAt.comp x d)).fderiv,
      ← map_sub]
    let D := L.orthogonalProjectionOnto.comp (fderiv ℝ X x)
    have e : (fderiv ℝ X x).toLinearMap -
        ((inc L J).comp ((pr L J).comp (fderiv ℝ X x))).toLinearMap =
        L.subtypeL.toLinearMap.comp D.toLinearMap := by
      ext v : 1
      change fderiv ℝ X x v - (J (J.symm _)).val = L.starProjection (fderiv ℝ X x v)
      rw [J.apply_symm_apply,sub_eq_iff_eq_add]
      exact (Submodule.starProjection_add_starProjection_orthogonal _).symm
    rw [e,LinearMap.trace_comp_comm',LinearMap.trace_eq_sum_inner _ b]
    simp [D]
  have hY : IsBVTest univ (inc L J ∘ (pr L J ∘ X)) :=
    ⟨(inc L J).contDiff.comp ((pr L J).contDiff.comp h.1),
      (h.2.1.comp_left (map_zero (pr L J))).comp_left (map_zero _),subset_univ _⟩
  unfold action
  rw [← sub_eq_zero,← integral_sub (intTest hs.2.2.1 h) (intTest hs.2.2.1 hY)]
  calc
    _ = ∫ x, ∑ i, tang L J t (b i) X x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [← mul_sub,eq,hx,Finset.mul_sum,tang]
      rfl
    _ = 0 := by
      rw [integral_finsetSum _ (fun i _ => (tang_zero L J ht h (b i)).1)]
      exact Finset.sum_eq_zero fun i _ => (tang_zero L J ht h (b i)).2

def liftHomeo : L × Whole k ≃ₜ Whole n :=
  ((Homeomorph.prodCongr (Homeomorph.refl L) (Homeomorph.Set.univ (E k))).trans
    (coords L J)).trans (Homeomorph.Set.univ (E n)).symm

def lifted (ν : Whole k → E k) (x : Whole n) : E n :=
  (J (ν ⟨projection L J x.val, mem_univ _⟩)).val

@[simp] lemma lifted_apply (ν : Whole k → E k) (p : L × Whole k) :
    lifted L J ν (liftPoint L J p) = (J (ν p.2)).val := by
  simp [lifted,liftPoint]

variable {μ : Measure (Whole k)} {ν : Whole k → E k}

lemma productRadon (hm : IsRadon μ) :
    IsRadon (((volume : Measure L).prod μ).map (liftPoint L J)) := by
  have := hm.2.1
  have := (isOpen_univ (X := E k)).locallyCompactSpace
  have := (isOpen_univ (X := E n)).locallyCompactSpace
  let e := liftHomeo L J
  have : IsLocallyFiniteMeasure (((volume : Measure L).prod μ).map e) := by
    constructor
    intro y
    obtain ⟨t,ht,hy,hc⟩ := exists_isOpen_mem_isCompact_closure y
    refine ⟨t,ht.mem_nhds hy,?_⟩
    rw [e.measurableEmbedding.map_apply,← e.image_symm]
    exact (measure_mono (image_mono subset_closure)).trans_lt
      (hc.image e.symm.continuous).measure_lt_top
  change IsRadon (((volume : Measure L).prod μ).map e)
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

lemma sliceTest (hX : IsBVTest univ X) (u : L) :
    IsBVTest univ (fun y => (pr L J ∘ X) (assemble L J (u,y))) := by
  have hi : Isometry (fun y => assemble L J (u,y)) := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [assemble,dist_add_left]
    exact J.isometry.dist_eq _ _
  have hd : ContDiff ℝ 1 (fun y => assemble L J (u,y)) :=
    (contDiff_const (c := u.val)).add (inc L J).contDiff
  exact ⟨((pr L J).contDiff.comp hX.1).comp hd,
    (hX.2.1.comp_left (map_zero (pr L J))).comp_isClosedEmbedding hi.isClosedEmbedding,
    subset_univ _⟩

lemma pr_inner (x : E n) (v : E k) : ⟪pr L J x,v⟫ = ⟪x,(J v).val⟫ := by
  rw [← J.inner_map_map]
  change ⟪J (J.symm _),J v⟫ = _
  rw [J.apply_symm_apply]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (J v) x

lemma productPolar (hs : HasLocallyFinitePerimeter univ s)
    (ht : MeasurableSet t) (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hm : IsRadon μ) (hp : IsOutwardPolar t μ ν) :
    IsOutwardPolar s (((volume : Measure L).prod μ).map (liftPoint L J)) (lifted L J ν) := by
  have := hm.2.1
  have := (isOpen_univ (X := E k)).locallyCompactSpace
  have := (isOpen_univ (X := E n)).locallyCompactSpace
  let ρ := (volume : Measure L).prod μ
  let m := ρ.map (liftPoint L J)
  have hr : IsRadon m := productRadon L J hm
  have := hr.2.1
  have emb : MeasurableEmbedding (liftPoint L J) := (liftHomeo L J).measurableEmbedding
  have ha : AEMeasurable (lifted L J ν) m := by
    apply emb.aemeasurable_map_iff.mpr
    rw [show lifted L J ν ∘ liftPoint L J = inc L J ∘ (ν ∘ Prod.snd) from
      funext (lifted_apply L J ν)]
    exact (inc L J).continuous.measurable.comp_aemeasurable
      (hp.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hu : ∀ᵐ x ∂m, ‖lifted L J ν x‖ = 1 := by
    apply emb.ae_map_iff.mpr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp.2.1] with p h
    rw [lifted_apply]; exact (J.norm_map _).trans h
  apply (outward_iff isOpen_univ hs.2.1 hr ha hu).mpr
  intro X hX
  have hi : Integrable (fun y : Whole n => ⟪X y.val, lifted L J ν y⟫) m := by
    let h := (testOf isOpen_univ hX).val
    have hi : Integrable (fun y : Whole n => X y.val) m :=
      h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
    refine hi.norm.mono' (((continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp_aemeasurable (hi.aestronglyMeasurable.aemeasurable.prodMk ha)).aestronglyMeasurable) ?_
    filter_upwards [hu] with y hy
    simpa [hy] using norm_inner_le_norm (𝕜 := ℝ) (X y.val) (lifted L J ν y)
  rw [normal_only L J ht he hX hs,normalAction L J hs he ((pr L J).contDiff.comp hX.1)
    (hX.2.1.comp_left (map_zero _)),emb.integral_map]
  refine Eq.trans ?_ (integral_prod _ (emb.integrable_map_iff.mp hi)).symm
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [(outward_iff isOpen_univ ht.nullMeasurableSet hm hp.1 hp.2.1).mp hp _
    (sliceTest L J hX u)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [Function.comp_apply,lifted_apply,pr_inner]
  rfl

lemma grassSigma (d m : ℕ) : SigmaCompactSpace (G d m) := by
  let tr : (E d →L[ℝ] E d) →ₗ[ℝ] ℝ := {
    toFun := fun P => LinearMap.trace ℝ (E d) P.toLinearMap
    map_add' := fun P Q => map_add (LinearMap.trace ℝ (E d)) P.toLinearMap Q.toLinearMap
    map_smul' := fun c P => map_smul (LinearMap.trace ℝ (E d)) c P.toLinearMap }
  apply IsClosed.sigmaCompactSpace
  have hc := (isClosed_eq (continuous_id.mul continuous_id) continuous_id :
    IsClosed {P : E d →L[ℝ] E d | P * P = P})
  have h := (hc.inter (isClosed_eq (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E d) (F := E d)).continuous continuous_id)).inter
    (isClosed_eq tr.continuous_of_finiteDimensional (continuous_const (y := (m : ℝ))))
  convert h using 1
  apply iff_of_eq
  congr 1
  ext P
  change (IsStarProjection P ∧ Module.finrank ℝ P.range = m) ↔
    (P * P = P ∧ star P = P) ∧ tr P = m
  rw [isStarProjection_iff]
  refine and_congr_right fun hp => ?_
  have hi : IsIdempotentElem P.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hp.1
  change _ ↔ LinearMap.trace ℝ (E d) P.toLinearMap = _
  rw [((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace,Nat.cast_inj]

open scoped InnerProductSpace

lemma planeField (hk : 0 < k) (hp : IsOutwardPolar t μ ν) :
    ∃ T : Whole k → G k (k-1), Measurable T ∧
      ∀ᵐ x ∂μ, ∀ v, (T x).val v = v - ⟪ν x,v⟫ • ν x := by
  let a := hp.1.mk ν
  let e : E k := EuclideanSpace.single ⟨0,hk⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let b := fun x => if ‖a x‖ = 1 then a x else e
  have hb (x) : ‖b x‖ = 1 := by unfold b; split <;> assumption
  have ma : Measurable a := hp.1.measurable_mk
  have mb : Measurable b :=
    ma.ite (measurableSet_eq_fun ma.norm measurable_const) measurable_const
  have : Fact (Module.finrank ℝ (E k) = k-1+1) := ⟨by simp [E,Nat.sub_add_cancel hk]⟩
  let P := fun x => (1 : E k →L[ℝ] E k) - InnerProductSpace.rankOne ℝ (b x) (b x)
  have eq (x) : P x = (ℝ ∙ b x)ᗮ.starProjection := by
    ext v : 1
    simp [P,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,hb]
  have hP (x) : IsStarProjection (P x) ∧ Module.finrank ℝ (P x).range = k-1 := by
    rw [eq,Submodule.range_starProjection]
    exact ⟨isStarProjection_starProjection,Submodule.finrank_orthogonal_span_singleton
      (norm_ne_zero_iff.mp (by rw [hb]; norm_num))⟩
  refine ⟨fun x => ⟨P x,hP x⟩, ?_,?_⟩
  · have hc : Continuous (fun v : E k => (1 : E k →L[ℝ] E k) -
        InnerProductSpace.rankOne ℝ v v) := by
      exact continuous_const.sub ((InnerProductSpace.rankOne ℝ).continuous.clm_apply continuous_id)
    exact (hc.measurable.comp mb).subtype_mk
  filter_upwards [hp.1.ae_eq_mk,hp.2.1] with x hx hn v
  have h : b x = ν x := by simp [b,a,← hx,hn]
  simp [P,h]

lemma boundaryVarifold (hk : 0 < k) (hr : IsRadon μ) (hp : IsOutwardPolar t μ ν) :
    ∃ (V : Varifold (univ : Set (E k)) (k-1)) (T : Whole k → G k (k-1)),
      V.IsUnitBoundary t ∧ V.weight = μ ∧ Measurable T ∧
      V.val = μ.map (fun x => (x,T x)) ∧
      ∀ᵐ x ∂μ, ∀ v, (T x).val v = v - ⟪ν x,v⟫ • ν x := by
  obtain ⟨T,hT,he⟩ := planeField hk hp
  let f := fun x => (x,T x)
  have hf : Measurable f := measurable_id.prodMk hT
  have hw : (μ.map f).map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  have := hr.2.1
  have := (isOpen_univ (X := E k)).locallyCompactSpace
  have := grassSigma k (k-1)
  have : IsLocallyFiniteMeasure (μ.map f) := by
    constructor
    intro y
    obtain ⟨U,hU,hy,hc⟩ := exists_isOpen_mem_isCompact_closure y.1
    refine ⟨Prod.fst ⁻¹' U,(hU.preimage continuous_fst).mem_nhds hy,?_⟩
    rw [← Measure.map_apply measurable_fst hU.measurableSet,hw]
    exact (measure_mono subset_closure).trans_lt hc.measure_lt_top
  have hm : IsRadon (μ.map f) := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  let V : Varifold (univ : Set (E k)) (k-1) :=
    ⟨μ.map f,isOpen_univ,Nat.sub_le _ _,hm⟩
  refine ⟨V,T,?_,hw,hT,rfl,he⟩
  unfold Varifold.IsUnitBoundary
  rw [show V.weight = μ from hw]
  exact ⟨(Nat.sub_add_cancel hk).symm,ν,T,hp,hT.aemeasurable,he,rfl⟩

lemma polarExists (ht : HasLocallyFinitePerimeter univ t) :
    ∃ μ : Measure (Whole k), IsRadon μ ∧ ∃ ν, IsOutwardPolar t μ ν := by
  obtain ⟨D,hD⟩ := existsGradient isOpen_univ ht.2.2
  obtain ⟨hr,⟨a,ma,ha,hp⟩,_⟩ := (bvVariation_theorem isOpen_univ hD.1).2.1 D hD
  refine ⟨D.variation,hr,-a,ma.neg.aemeasurable,?_,D,hD,rfl,?_⟩
  · filter_upwards [ha] with x hx using by simp [hx]
  intro W A hA
  have : IsFiniteMeasure (D.variation.restrict W.val) := by
    rw [D.variation_restrict]
    exact D.property.1 W
  rw [hp,withDensityᵥ_apply (unitInt ma (ae_restrict_of_ae ha)) hA,
    Measure.restrict_restrict hA]
  simp [integral_neg]

lemma zeroCase {t : Set (E 0)} {μ : Measure (Whole 0)} {ν : Whole 0 → E 0}
    (hp : IsOutwardPolar t μ ν) :
    (t = ∅ ∨ t = univ) ∧ μ = 0 ∧ reducedBoundary μ ν = ∅ := by
  have h : μ = 0 := by
    by_contra hn
    have : NeZero μ := ⟨hn⟩
    obtain ⟨x,hx⟩ := hp.2.1.exists
    rw [Subsingleton.elim (ν x) 0,norm_zero] at hx
    exact zero_ne_one hx
  refine ⟨?_,h,by simp [h,reducedBoundary]⟩
  rcases t.eq_empty_or_nonempty with he|⟨x,hx⟩
  · exact .inl he
  exact .inr (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)

lemma joined (u : L) (v w : E k) :
    assemble L J (u,v) - ⟪(J w).val,assemble L J (u,v)⟫ • (J w).val =
      assemble L J (u,v - ⟪w,v⟫ • w) := by
  have h := (L.mem_orthogonal' _).mp (J w).property u.val u.property
  have e : ⟪(J w).val,(J v).val⟫ = ⟪w,v⟫ := J.inner_map_map w v
  simp [assemble,inner_add_right,h,e,add_sub_assoc]

lemma boundary (hs : HasLocallyFinitePerimeter univ s)
    (ht : MeasurableSet t) (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (ht' : HasLocallyFinitePerimeter univ t) : ProductBoundary L J s t := by
  obtain ⟨μ,hm,ν,hp⟩ := polarExists ht'
  have hq := productPolar L J hs ht he hm hp
  refine ⟨μ,ν,hp,hq,?_,?_⟩
  · intro hk
    subst k
    obtain ⟨a,b,c⟩ := zeroCase hp
    exact ⟨a,b,by simp [b],c⟩
  intro hk
  have hn : 0 < n := by
    have h := J.toLinearEquiv.finrank_eq.trans_le Lᗮ.finrank_le
    simp only [E,finrank_euclideanSpace_fin] at h
    exact hk.trans_le h
  obtain ⟨V,T,hV,wV,mT,eV,aT⟩ := boundaryVarifold hk hm hp
  obtain ⟨W,P,hW,wW,mP,eW,aP⟩ := boundaryVarifold hn (productRadon L J hm) hq
  refine ⟨V,W,T,P,hV,hW,wV,wW,mT.aemeasurable,mP.aemeasurable,eV,?_,aT,?_⟩
  · rw [eW]
    exact Measure.map_map (measurable_id.prodMk mP) (liftHomeo L J).measurable
  · have := hm.2.1
    have := (isOpen_univ (X := E k)).locallyCompactSpace
    have emb : MeasurableEmbedding (liftPoint L J) := (liftHomeo L J).measurableEmbedding
    filter_upwards [emb.ae_map_iff.mp aP,Measure.quasiMeasurePreserving_snd.ae aT]
      with p hP hT u v
    rw [hP,hT,lifted_apply,joined]

theorem split : spec := by
  intro n k L J s hs hw
  obtain ⟨t,ht,he⟩ := section_exists L J hs hw
  have h := section_perimeter L J hs ht he
  exact ⟨t,h,he,cone L J ht he,boundary L J hs ht he h⟩

end A056.BVProduct
