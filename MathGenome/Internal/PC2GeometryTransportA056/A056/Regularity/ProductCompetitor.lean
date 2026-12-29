import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ProductCompetitor
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BVProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
namespace A056.ProductCompetitor
open BVProduct BV PerimeterScaling
variable {n k d : ℕ} {L : Submodule ℝ (E n)} (J : E k ≃ₗᵢ[ℝ] ↥Lᗮ)

/-- Uniform bound for the integral of the tangential divergence. -/
def flux (Q : Set L) (c : ℝ) : Prop :=
  ∀ f : L → L, ContDiff ℝ 1 f → (∀ x, ‖f x‖ ≤ 1) →
    ‖∫ x in Q, LinearMap.trace ℝ L (fderiv ℝ f x).toLinearMap‖ ≤ c

abbrev P (d : ℕ) := Fin d → ℝ
def box (d : ℕ) (r : ℝ) : Set (P d) := Icc (fun _ => 0) (fun _ => r)

lemma boxVol {r : ℝ} (hr : 0 < r) :
    volume.real (box d r) = r ^ d := by
  unfold box
  rw [measureReal_def,Real.volume_Icc_pi_toReal (fun _ => hr.le)]
  simp

lemma boxFlux {r : ℝ} (hr : 0 < r) (f : P d → P d) (hf : ContDiff ℝ 1 f)
    (hb : ∀ x i, ‖f x i‖ ≤ 1) :
    ‖∫ x in box d r, LinearMap.trace ℝ (P d) (fderiv ℝ f x).toLinearMap‖ ≤
      2 * d * r ^ (d-1) := by
  have e (x : P d) : LinearMap.trace ℝ (P d) (fderiv ℝ f x).toLinearMap =
      ∑ i, fderiv ℝ f x (Pi.single i 1) i := by
    rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℝ (Fin d))]
    simp [Matrix.trace]
  simp_rw [e]
  cases d with
  | zero => simp
  | succ m =>
    have hint : IntegrableOn (fun x => ∑ i : Fin (m+1),
        fderiv ℝ f x (Pi.single i 1) i) (box (m+1) r) := by
      refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    rw [box,integral_divergence_of_hasFDerivAt_off_countable _ _ (fun _ => hr.le)
      f (fderiv ℝ f) ∅ countable_empty hf.continuous.continuousOn
        (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt) hint]
    have bound (i : Fin (m+1)) (a : ℝ) :
        ‖∫ x in box m r, f (i.insertNth a x) i‖ ≤ r^m := by
      have h := norm_setIntegral_le_of_norm_le_const
        (μ := volume) (s := box m r) (f := fun x => f (i.insertNth a x) i)
        (isCompact_Icc.measure_lt_top) (fun x _ => hb _ _)
      simpa [← measureReal_def,boxVol hr] using h
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => (norm_sub_le _ _).trans
      (add_le_add (bound i r) (bound i 0)))).trans ?_
    simp
    <;> linarith

/-- Use side length r (twice the half-width in the paper). -/
lemma cubes (b : OrthonormalBasis (Fin d) ℝ L) {r : ℝ} (hr : 0 < r) :
    ∃ Q : Set L, IsCompact Q ∧ volume.real Q = r^d ∧ flux Q (2*d*r^(d-1)) := by
  let e : P d ≃L[ℝ] L := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin d => ℝ)).symm.trans b.repr.symm.toContinuousLinearEquiv
  have h : MeasurePreserving e volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _)
  have emb := e.toHomeomorph.measurableEmbedding
  refine ⟨e '' box d r,isCompact_Icc.image e.continuous,?_,?_⟩
  · have H := h.setIntegral_image_emb emb (fun _ => (1 : ℝ)) (box d r)
    simpa [boxVol hr] using H
  intro f hf hb
  rw [h.setIntegral_image_emb emb]
  let g := e.symm ∘ f ∘ e
  have hg : ContDiff ℝ 1 g := e.symm.contDiff.comp (hf.comp e.contDiff)
  have he (x) : LinearMap.trace ℝ (P d) (fderiv ℝ g x).toLinearMap =
      LinearMap.trace ℝ L (fderiv ℝ f (e x)).toLinearMap := by
    have hd := e.symm.hasFDerivAt.comp x (((hf.differentiable one_ne_zero (e x)).hasFDerivAt).comp
      x e.hasFDerivAt)
    rw [show fderiv ℝ g x = _ from hd.fderiv,ContinuousLinearMap.toLinearMap_comp,
      LinearMap.trace_comp_comm']
    congr 1
    ext v : 1
    exact congrArg (fderiv ℝ f (e x)) (e.apply_symm_apply v)
  simp_rw [← he]
  apply boxFlux hr g hg
  intro x i
  exact (PiLp.norm_apply_le (b.repr (f (e x))) i).trans
    ((b.repr.norm_map _).le.trans (hb _))


variable {s : Set (E n)} {t f W K : Set (E k)} {U Q : Set L}
    {X : E n → E n} {c : ℝ}

def patch (Q : Set L) (t f : Set (E k)) : Set (E n) :=
  coords L J '' ((Q ×ˢ f) ∪ (Qᶜ ×ˢ t))

lemma patchMs (hq : IsCompact Q) (ht : MeasurableSet t) (hf : MeasurableSet f) :
    MeasurableSet (patch J Q t f) :=
  (coords L J).measurableEmbedding.measurableSet_image'
    ((hq.measurableSet.prod hf).union (hq.measurableSet.compl.prod ht))

lemma patchMem (u : L) (v : E k) :
    assemble L J (u,v) ∈ patch J Q t f ↔ (u ∈ Q ∧ v ∈ f) ∨ (u ∉ Q ∧ v ∈ t) :=
  (coords L J).injective.mem_set_image

lemma patchChar (u : L) (v : E k) [Decidable (u ∈ Q)] :
    characteristic (patch J Q t f) (assemble L J (u,v)) =
      if u ∈ Q then characteristic f v else characteristic t v := by
  by_cases h : u ∈ Q <;> by_cases h₁ : v ∈ f <;> by_cases h₂ : v ∈ t <;>
    simp [characteristic,Set.indicator,patchMem J u v,h,h₁,h₂]

def vert (X : E n → E n) := inc L J ∘ (pr L J ∘ X)

lemma vertTest (hx : IsBVTest univ X) : IsBVTest univ (vert J X) :=
  ⟨(inc L J).contDiff.comp ((pr L J).contDiff.comp hx.1),
    (hx.2.1.comp_left (map_zero (pr L J))).comp_left (map_zero _),subset_univ _⟩

def hor (X : E n → E n) (v : E k) (u : L) :=
  L.orthogonalProjectionOnto (X (assemble L J (u,v)))

lemma horDiv (hx : IsBVTest univ X) (u : L) (v : E k) :
    divergence X (assemble L J (u,v)) - divergence (vert J X) (assemble L J (u,v)) =
    LinearMap.trace ℝ L (fderiv ℝ (hor J X v) u).toLinearMap := by
  let x := assemble L J (u,v)
  have dx := (hx.1.differentiable one_ne_zero x).hasFDerivAt
  have da : HasFDerivAt (fun a : L => assemble L J (a,v)) L.subtypeL u :=
    L.subtypeL.hasFDerivAt.add_const (J v).val
  let D := L.orthogonalProjectionOnto.comp (fderiv ℝ X x)
  have dh : HasFDerivAt (hor J X v) (D.comp L.subtypeL) u :=
    by
      have H := (L.orthogonalProjectionOnto.hasFDerivAt.comp x dx).comp u da
      exact H
  unfold divergence vert
  rw [dh.fderiv,((inc L J).hasFDerivAt.comp x ((pr L J).hasFDerivAt.comp x dx)).fderiv,
    ← map_sub,ContinuousLinearMap.toLinearMap_comp D,LinearMap.trace_comp_comm']
  congr 1
  ext w : 1
  change fderiv ℝ X x w - (J (J.symm _)).val = L.starProjection (fderiv ℝ X x w)
  rw [J.apply_symm_apply,sub_eq_iff_eq_add]
  exact (Submodule.starProjection_add_starProjection_orthogonal _).symm

lemma lateral (hs : HasLocallyFinitePerimeter univ s) (ht : MeasurableSet t)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hf : MeasurableSet f) (hq : IsCompact Q) (hc : flux Q c)
    (hk : MeasurableSet K) (hfin : volume K ≠ ⊤) (ha : ∀ᵐ v ∂volume, v ∉ K → (v ∈ t ↔ v ∈ f))
    (hx : IsBVTest univ X) (hb : ∀ x, ‖X x‖ ≤ 1) :
    action (characteristic (patch J Q t f)) X - action (characteristic (patch J Q t f)) (vert J X)
      ≤ volume.real K * c := by
  classical
  let p := patch J Q t f
  have hp := charLoc (Ω := univ) (patchMs J hq ht hf).nullMeasurableSet
  have hy := vertTest J hx
  let G := fun x => (characteristic p x * divergence X x -
    characteristic p x * divergence (vert J X) x) -
    (characteristic s x * divergence X x - characteristic s x * divergence (vert J X) x)
  have hi : Integrable G := ((intTest hp hx).sub (intTest hp hy)).sub
    ((intTest hs.2.2.1 hx).sub (intTest hs.2.2.1 hy))
  have emb : MeasurableEmbedding (assemble L J) := (coords L J).measurableEmbedding
  have hi' := ((mp L J).integrable_comp_emb emb).mpr hi
  have eq : action (characteristic p) X - action (characteristic p) (vert J X) =
      ∫ x, G x := by
    unfold G
    erw [integral_sub ((intTest hp hx).sub (intTest hp hy))
      ((intTest hs.2.2.1 hx).sub (intTest hs.2.2.1 hy)),
      integral_sub (intTest hp hx) (intTest hp hy),
      integral_sub (intTest hs.2.2.1 hx) (intTest hs.2.2.1 hy)]
    change _ = _ - (action (characteristic s) X - action (characteristic s) (vert J X))
    rw [normal_only L J ht he hx hs]
    simp [vert,action,p]
  erw [eq,← (mp L J).integral_comp emb,integral_prod_symm _ hi']
  have ik : Integrable (K.indicator (fun _ => c)) :=
    (integrable_indicator_iff hk).mpr (integrableOn_const (C := c) hfin)
  rw [show volume.real K * c = ∫ v, K.indicator (fun _ => c) v by
    rw [integral_indicator hk,setIntegral_const,smul_eq_mul]]
  apply integral_mono_ae hi'.integral_prod_right ik
  filter_upwards [ha,Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    ((mp L J).quasiMeasurePreserving.ae he))] with v hv hv'
  let a := characteristic f v - characteristic t v
  let D := fun u => LinearMap.trace ℝ L (fderiv ℝ (hor J X v) u).toLinearMap
  have eg : (fun u => G (assemble L J (u,v))) =ᵐ[volume]
      Q.indicator (fun u => a * D u) := by
    filter_upwards [hv'] with u hu
    simp only [Prod.swap_prod_mk,Function.comp_apply,proj_add] at hu
    unfold G
    rw [hu,← mul_sub,← mul_sub,horDiv J hx,← sub_mul]
    by_cases h : u ∈ Q <;> simp [p,patchChar J u v,h,a,D]
  change (∫ u, G (assemble L J (u,v))) ≤ _
  rw [integral_congr_ae eg,integral_indicator hq.measurableSet,integral_const_mul]
  by_cases h : v ∈ K
  · rw [indicator_of_mem h]
    have hd : ContDiff ℝ 1 (hor J X v) := L.orthogonalProjectionOnto.contDiff.comp
      (hx.1.comp (L.subtypeL.contDiff.add (contDiff_const (c := (J v).val))))
    have hd' : ‖∫ u in Q, D u‖ ≤ c := hc _ hd fun u =>
      (L.norm_orthogonalProjectionOnto_apply_le _).trans (hb _)
    have ha' : ‖a‖ ≤ 1 := by
      by_cases h1 : v ∈ f <;> by_cases h2 : v ∈ t <;> simp [a,characteristic,h1,h2]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans hd')
  · have h1 : characteristic f v = characteristic t v := by
      by_cases hf1 : v ∈ f
      · simp [characteristic,hf1,(hv h).mpr hf1]
      · simp [characteristic,hf1,mt (hv h).mp hf1]
    simp [a,h1,h]


def cyl (U : Set L) (W : Set (E k)) := coords L J '' (U ×ˢ W)

lemma testBound (hf : perimeter f W < ⊤) {Y : E k → E k}
    (hy : IsBVTest W Y) (hb : ∀ x, ‖Y x‖ ≤ 1) :
    action (characteristic f) Y ≤ (perimeter f W).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  rw [← action_eq _ hy.2.2]
  exact le_iSup_of_le _ (le_iSup_of_le hy (le_iSup_of_le hb le_rfl))

lemma vertical (ht : MeasurableSet t) (hf : MeasurableSet f)
    (htw : perimeter t W < ⊤) (hfw : perimeter f W < ⊤)
    (hq : IsCompact Q) (hu : IsOpen U) (hu' : IsCompact (closure U))
    (hx : IsBVTest (cyl J U W) X) (hb : ∀ x, ‖X x‖ ≤ 1) :
    action (characteristic (patch J Q t f)) (vert J X) ≤
      volume.real Q * (perimeter f W).toReal +
      volume.real (U \ Q) * (perimeter t W).toReal := by
  classical
  have hx' : IsBVTest univ X := ⟨hx.1,hx.2.1,subset_univ _⟩
  have hp := charLoc (Ω := univ) (patchMs J hq ht hf).nullMeasurableSet
  let G := fun p : L × E k => characteristic (patch J Q t f) (assemble L J p) *
    divergence (vert J X) (assemble L J p)
  have hi : Integrable G (volume.prod volume) :=
    ((mp L J).integrable_comp_emb (coords L J).measurableEmbedding).mpr
      (intTest hp (vertTest J hx'))
  have hD := hu.measurableSet.diff hq.measurableSet
  have hfin : volume (U \ Q) ≠ ⊤ :=
    (measure_mono (sdiff_subset.trans subset_closure) |>.trans_lt hu'.measure_lt_top).ne
  have iq : Integrable (Q.indicator (fun _ => (perimeter f W).toReal)) :=
    (integrable_indicator_iff hq.measurableSet).mpr (integrableOn_const (C := (perimeter f W).toReal) hq.measure_lt_top.ne)
  have id' : Integrable ((U \ Q).indicator (fun _ => (perimeter t W).toReal)) :=
    (integrable_indicator_iff hD).mpr (integrableOn_const (C := (perimeter t W).toReal) hfin)
  unfold action
  rw [← (mp L J).integral_comp (coords L J).measurableEmbedding]
  change (∫ p, G p ∂volume.prod volume) ≤ _
  rw [integral_prod G hi]
  refine (integral_mono hi.integral_prod_left (iq.add id') ?_).trans ?_
  · intro u
    let Y := fun v => (pr L J ∘ X) (assemble L J (u,v))
    have hs : ∀ v ∈ tsupport Y, u ∈ U ∧ v ∈ W := by
      intro v hv
      have h : Continuous (fun v => assemble L J (u,v)) :=
        (continuous_const (y := u.val)).add (inc L J).continuous
      have hz : assemble L J (u,v) ∈ tsupport X := by
        apply h.closure_preimage_subset (Function.support X)
        refine closure_mono ?_ hv
        intro y hy hy'
        exact hy (by simp [Y,show X (assemble L J (u,y)) = 0 from hy'])
      exact (coords L J).injective.mem_set_image.mp (hx.2.2 hz)
    have hy : IsBVTest W Y := ⟨(sliceTest L J hx' u).1,(sliceTest L J hx' u).2.1,
      fun v hv => (hs v hv).2⟩
    have by' (v) : ‖Y v‖ ≤ 1 := by
      change ‖J.symm (Lᗮ.orthogonalProjectionOnto _)‖ ≤ _
      rw [J.symm.norm_map]
      exact (Lᗮ.norm_orthogonalProjectionOnto_apply_le _).trans (hb _)
    have eq (v) : G (u,v) = characteristic (patch J Q t f) (assemble L J (u,v)) *
        divergence Y v := by
      unfold G vert
      rw [normalDiv L J ((pr L J).contDiff.comp hx.1)]
    simp_rw [eq]
    by_cases h : u ∈ Q
    · simpa [Pi.add_apply,h,patchChar J u,action,euclideanVolume] using
        (testBound hfw hy by')
    by_cases h' : u ∈ U
    · simpa [Pi.add_apply,h,h',patchChar J u,action,euclideanVolume] using
        testBound htw hy by'
    · have hz (v) : divergence Y v = 0 := divZero (fun hv => h' (hs v hv).1)
      simp [hz,h,h']
  · erw [integral_add iq id', integral_indicator hq.measurableSet,integral_indicator hD]
    simp

lemma lower (hs : HasLocallyFinitePerimeter univ s)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hq : IsCompact Q) (hu : IsOpen U) (hu' : IsCompact (closure U)) (hqu : Q ⊆ U)
    {Y : E k → E k} (hy : IsBVTest W Y) (hb : ∀ x, ‖Y x‖ ≤ 1)
    (ha : 0 ≤ action (characteristic t) Y) :
    ENNReal.ofReal (volume.real Q * action (characteristic t) Y) ≤
      perimeter s (cyl J U W) := by
  obtain ⟨V,hv,hqv,hvu⟩ := hq.exists_isOpen_closure_subset (hu.mem_nhdsSet.mpr hqu)
  obtain ⟨b,hb',hr,hsup,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) hv hq.isClosed hqv
  have hbc : ContDiff ℝ 1 b := hb'
  have hbs : tsupport b ⊆ U := by simpa [tsupport,hsup] using hvu
  have hbk : HasCompactSupport b := hu'.of_isClosed_subset isClosed_closure
    (hbs.trans subset_closure)
  have hbi : Integrable b := hbc.continuous.integrable_of_hasCompactSupport hbk
  have hvol : volume.real Q ≤ ∫ u, b u := by
    have hh : Integrable (Q.indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff hq.measurableSet).mpr (integrableOn_const (C := (1 : ℝ)) hq.measure_lt_top.ne)
    have H := integral_mono hh hbi (by
      intro u
      by_cases h : u ∈ Q
      · simp [h,(hone u).mp h]
      · simpa [h] using (hr (mem_range_self u)).1)
    simpa [integral_indicator hq.measurableSet] using H
  let F := fun x => b (L.orthogonalProjectionOnto x) • Y (pr L J x)
  have hd : ContDiff ℝ 1 F := (hbc.comp L.orthogonalProjectionOnto.contDiff).smul
    (hy.1.comp (pr L J).contDiff)
  have hc := (hbk.isCompact.prod hy.2.1.isCompact).image (coords L J).continuous
  have hsub : tsupport F ⊆ coords L J '' (tsupport b ×ˢ tsupport Y) := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    refine ⟨(coords L J).symm x,⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,
      (coords L J).apply_symm_apply _⟩
    · change b (L.orthogonalProjectionOnto x) ≠ 0
      exact fun h => hx (by simp [F,h])
    · change Y (pr L J x) ≠ 0
      exact fun h => hx (by simp [F,h])
  have hF : HasCompactSupport F := hc.of_isClosed_subset isClosed_closure hsub
  have hX : IsBVTest (cyl J U W) (inc L J ∘ F) := by
    refine ⟨(inc L J).contDiff.comp hd,hF.comp_left (map_zero _), ?_⟩
    refine Subset.trans (b := tsupport F) (closure_mono ?_)
      (hsub.trans (image_mono (prod_mono hbs hy.2.2)))
    intro x hx hz
    exact hx (by simp [show F x = 0 from hz])
  have bound (x) : ‖(inc L J ∘ F) x‖ ≤ 1 := by
    change ‖J (F x)‖ ≤ 1
    rw [J.norm_map]
    have H := hr (mem_range_self (L.orthogonalProjectionOnto x))
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg H.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) H.2).trans (hb _)
  have H : ENNReal.ofReal (action (characteristic s) (inc L J ∘ F)) ≤
      perimeter s (cyl J U W) := by
    rw [← action_eq _ hX.2.2]
    exact le_iSup_of_le _ (le_iSup_of_le hX (le_iSup_of_le bound le_rfl))
  have eq (u : L) : (fun y => F (assemble L J (u,y))) = fun y => b u • Y y := by
    funext y
    have h := congrArg Prod.fst ((coords L J).symm_apply_apply (u,y))
    change L.orthogonalProjectionOnto (assemble L J (u,y)) = u at h
    change b _ • Y (projection L J (assemble L J (u,y))) = _
    rw [h,proj_add]
  rw [normalAction L J hs he hd hF] at H
  simp_rw [eq,action_smul _ hy.1] at H
  rw [integral_mul_const] at H
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hvol ha)).trans H

lemma upper (hs : HasLocallyFinitePerimeter univ s) (ht : MeasurableSet t)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hf : MeasurableSet f) (hq : IsCompact Q) (hc : flux Q c)
    (hk : IsCompact K) (ha : ∀ᵐ v ∂volume, v ∉ K → (v ∈ t ↔ v ∈ f))
    (htw : perimeter t W < ⊤) (hfw : perimeter f W < ⊤)
    (hu : IsOpen U) (hu' : IsCompact (closure U))
    {B : Set (E n)} (hB : B ⊆ cyl J U W) :
    perimeter (patch J Q t f) B ≤ ENNReal.ofReal
      (volume.real Q * (perimeter f W).toReal +
      volume.real (U \ Q) * (perimeter t W).toReal + volume.real ((t \ f) ∪ (f \ t)) * c) := by
  refine iSup_le fun X => iSup_le fun hx => iSup_le fun hb => ?_
  rw [action_eq _ hx.2.2]
  apply ENNReal.ofReal_le_ofReal
  have hfin : volume ((t \ f) ∪ (f \ t)) ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono_ae ?_) hk.measure_lt_top).ne
    filter_upwards [ha] with v hv
    change v ∈ (t \ f) ∪ (f \ t) → v ∈ K
    rintro (⟨h,h'⟩|⟨h,h'⟩) <;> by_contra hn
    · exact h' ((hv hn).mp h)
    · exact h' ((hv hn).mpr h)
  have agree : ∀ᵐ v ∂volume, v ∉ (t \ f) ∪ (f \ t) → (v ∈ t ↔ v ∈ f) :=
    Eventually.of_forall fun _ h => ⟨fun a => Classical.byContradiction fun b => h (Or.inl ⟨a,b⟩),
      fun a => Classical.byContradiction fun b => h (Or.inr ⟨a,b⟩)⟩
  have H := lateral J hs ht he hf hq hc ((ht.diff hf).union (hf.diff ht)) hfin agree (X := X)
    ⟨hx.1,hx.2.1,subset_univ _⟩ hb
  have H' := vertical J ht hf htw hfw hq hu hu' (X := X)
    ⟨hx.1,hx.2.1,hx.2.2.trans hB⟩ hb
  exact (sub_le_iff_le_add'.mp H).trans (add_le_add_left H' _)

lemma admissible (hs : HasLocallyFinitePerimeter univ s) (ht : MeasurableSet t)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hf : MeasurableSet f) (hfb : IsBVLoc univ (characteristic f))
    (hq : IsCompact Q) (hc : flux Q c)
    (hk : IsCompact K) (ha : ∀ᵐ v ∂volume, v ∉ K → (v ∈ t ↔ v ∈ f)) :
    IsBVLoc univ (characteristic (patch J Q t f)) := by
  refine ⟨charLoc (patchMs J hq ht hf).nullMeasurableSet,?_⟩
  intro B _ hB _
  have H := hB.image (coords L J).symm.continuous
  obtain ⟨U,hu,hsu,hku⟩ := exists_isOpen_superset_and_isCompact_closure
    (H.image continuous_fst)
  obtain ⟨W,hw,hsw,hkw⟩ := exists_isOpen_superset_and_isCompact_closure
    (H.image continuous_snd)
  have ht' := section_perimeter L J hs ht he
  refine lt_of_le_of_lt (upper J hs ht he hf hq hc hk ha
    (ht'.2.2.2 W hw hkw (subset_univ _)) (hfb.2 W hw hkw (subset_univ _))
    hu hku ?_) ENNReal.ofReal_lt_top
  intro x hx
  have h := mem_image_of_mem (coords L J).symm (subset_closure hx)
  exact ⟨_,⟨hsu (mem_image_of_mem _ h), hsw (mem_image_of_mem _ h)⟩,
    (coords L J).apply_symm_apply _⟩

lemma mem_iff_char {x : E k} : x ∈ t ↔ characteristic t x = 1 := by
  by_cases h : x ∈ t <;> simp [characteristic,h]

lemma compare (hs : GloballyMinimizesPerimeter s) (ht : MeasurableSet t)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hf : MeasurableSet f) (hfb : IsBVLoc univ (characteristic f))
    (hq : IsCompact Q) (hc : flux Q c) (hc' : 0 ≤ c)
    (hk : IsCompact K) (hkw : K ⊆ W)
    (ha : ∀ᵐ v ∂volume, v ∉ K → (v ∈ t ↔ v ∈ f))
    (hw : IsOpen W) (hw' : IsCompact (closure W))
    (hu : IsOpen U) (hu' : IsCompact (closure U)) (hqu : Q ⊆ U)
    {Y : E k → E k} (hy : IsBVTest W Y) (hb : ∀ x, ‖Y x‖ ≤ 1)
    (ha' : 0 ≤ action (characteristic t) Y) :
    volume.real Q * action (characteristic t) Y ≤
      volume.real Q * (perimeter f W).toReal +
      volume.real (U \ Q) * (perimeter t W).toReal + volume.real ((t \ f) ∪ (f \ t)) * c := by
  have hs' : HasLocallyFinitePerimeter univ s := ⟨subset_univ _,hs.2.1,hs.2.2.1⟩
  have hch : CompactChange (cyl J U W) s (patch J Q t f) := by
    refine ⟨cyl J Q K,(hq.prod hk).image (coords L J).continuous,
      image_mono (prod_mono hqu hkw),?_⟩
    have emb : MeasurableEmbedding (assemble L J) := (coords L J).measurableEmbedding
    have H := (mp L J).quasiMeasurePreserving.ae he
    unfold euclideanVolume
    rw [← (mp L J).map_eq]
    apply emb.ae_map_iff.mpr
    filter_upwards [H,Measure.quasiMeasurePreserving_snd.ae ha] with z hz hz'
    rcases z with ⟨u,v⟩
    simp only [Function.comp_apply,proj_add] at hz
    intro h
    rw [patchMem J,mem_iff_char,hz,← mem_iff_char]
    by_cases hq' : u ∈ Q
    · have hv : v ∉ K := fun hv => h ⟨(u,v),⟨hq',hv⟩,rfl⟩
      simpa [hq'] using (show v ∈ t ↔ v ∈ f from hz' hv)
    · simp [hq']
  have ho : IsOpen (cyl J U W) := (coords L J).isOpenMap _ (hu.prod hw)
  have hcl : IsCompact (closure (cyl J U W)) := by
    have H := (hu'.prod hw').image (coords L J).continuous
    exact H.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono (prod_mono subset_closure subset_closure)) H.isClosed)
  have hm := hs.2.2.2 _ ho hcl (subset_univ _) _ (patchMs J hq ht hf).nullMeasurableSet
    (admissible J hs' ht he hf hfb hq hc hk ha) hch
  have ht' := section_perimeter L J hs' ht he
  have H := (lower J hs' he hq hu hu' hqu hy hb ha').trans (hm.trans
    (upper J hs' ht he hf hq hc hk ha (ht'.2.2.2 W hw hw' (subset_univ _))
      (hfb.2 W hw hw' (subset_univ _)) hu hu' Subset.rfl))
  have HH := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp H
  rwa [ENNReal.toReal_ofReal (by positivity)] at HH

/-- Outer regularity lets the open comparison cylinder shrink to the closed cube. -/
lemma removeCollar (hq : IsCompact Q) {a b p : ℝ} (hp : 0 ≤ p)
    (h : ∀ U : Set L, IsOpen U → IsCompact (closure U) → Q ⊆ U →
      a ≤ b + volume.real (U \ Q) * p) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < p+1 := by linarith
  obtain ⟨V,hv,hvo,_,hsmall⟩ := hq.measurableSet.exists_isOpen_sdiff_lt
    (μ := volume) hq.measure_lt_top.ne (ENNReal.ofReal_pos.mpr (div_pos hε hd)).ne'
  obtain ⟨W,hw,hs,hc⟩ := exists_isOpen_superset_and_isCompact_closure hq
  have hcl := hc.of_isClosed_subset isClosed_closure (closure_mono (inter_subset_right (s := V)))
  apply (h (V ∩ W) (hvo.inter hw) hcl (subset_inter hv hs)).trans
  have hlt : volume.real ((V ∩ W) \ Q) < ε / (p+1) := by
    have H : volume ((V ∩ W) \ Q) < ENNReal.ofReal (ε / (p+1)) :=
      lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_left inter_subset_left)) hsmall
    simpa [measureReal_def,ENNReal.toReal_ofReal (div_pos hε hd).le] using
      (ENNReal.toReal_lt_toReal H.ne_top ENNReal.ofReal_ne_top).mpr H
  have hpos := measureReal_nonneg (μ := volume) (s := (V ∩ W) \ Q)
  linarith [(lt_div_iff₀ hd).mp hlt]

/-- Choose a finite side length large enough to contradict any strict improvement. -/
lemma largeCube {a b M : ℝ} (hm : 0 ≤ M)
    (h : ∀ (Q : Set L) (c : ℝ), IsCompact Q → flux Q c → 0 ≤ c →
      volume.real Q * a ≤ volume.real Q * b + M * c) : a ≤ b := by
  by_contra! hba
  let d := Module.finrank ℝ L
  obtain ⟨r,hr⟩ := exists_gt (max 0 (M * (2*d) / (a-b)))
  have hr' := lt_of_le_of_lt (le_max_left _ _) hr
  have H := (div_lt_iff₀ (sub_pos.mpr hba)).mp (lt_of_le_of_lt (le_max_right _ _) hr)
  obtain ⟨Q,hq,hvol,hflux⟩ := cubes (stdOrthonormalBasis ℝ L) hr'
  have hh := h Q _ hq hflux (by positivity)
  rw [hvol] at hh
  change r^d * a ≤ r^d * b + M * (2*d*r^(d-1)) at hh
  clear_value d
  cases d with
  | zero => simp at hh; exact hba.not_ge hh
  | succ m =>
    simp only [Nat.add_sub_cancel,pow_succ] at hh
    nlinarith only [hh,mul_lt_mul_of_pos_left H (pow_pos hr' m)]


lemma measurableCompare (hs : GloballyMinimizesPerimeter s) (ht : MeasurableSet t)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J)
    (hf : MeasurableSet f) (hfb : IsBVLoc univ (characteristic f))
    (hw : IsOpen W) (hw' : IsCompact (closure W)) (hch : CompactChange W t f) :
    perimeter t W ≤ perimeter f W := by
  obtain ⟨K,hk,hkw,ha⟩ := hch
  refine iSup_le fun Y => iSup_le fun hy => iSup_le fun hb => ?_
  rw [action_eq _ hy.2.2]
  apply (ENNReal.ofReal_le_iff_le_toReal (hfb.2 W hw hw' (subset_univ _)).ne).mpr
  by_cases h : 0 ≤ action (characteristic t) Y
  · apply largeCube (L := L) (M := volume.real ((t \ f) ∪ (f \ t))) measureReal_nonneg
    intro Q c hq hc hc'
    apply removeCollar hq (p := (perimeter t W).toReal) ENNReal.toReal_nonneg
    intro U hu hu' hqu
    have H := compare J hs ht he hf hfb hq hc hc' hk hkw ha hw hw' hu hu' hqu hy hb h
    rw [add_right_comm] at H
    exact H
  exact (le_of_not_ge h).trans ENNReal.toReal_nonneg

lemma charCongr (h : t =ᵐ[volume] f) : characteristic t =ᵐ[volume] characteristic f := by
  filter_upwards [h] with x hx
  have e : x ∈ t ↔ x ∈ f := Iff.of_eq hx
  by_cases ht : x ∈ t
  · simp [characteristic,ht,e.mp ht]
  · simp [characteristic,ht,mt e.mpr ht]

lemma perCongr (h : t =ᵐ[volume] f) (W : Set (E k)) : perimeter t W = perimeter f W := by
  unfold perimeter bvVariation
  refine iSup_congr fun X => iSup_congr fun _ => iSup_congr fun _ => ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (charCongr h)] with x hx
  rw [hx]

lemma bvCongr (h : t =ᵐ[volume] f) (ht : IsBVLoc univ (characteristic t)) :
    IsBVLoc univ (characteristic f) := by
  constructor
  · intro K hk hK
    exact (ht.1 K hk hK).congr (ae_restrict_of_ae (charCongr h))
  · intro W hw hc hs
    change perimeter f W < ⊤
    rw [← perCongr h]
    exact ht.2 W hw hc hs

lemma representative (hs : NullMeasurableSet s volume)
    (he : characteristic s =ᵐ[volume] characteristic t ∘ projection L J) :
    ∃ T : Set (E k), MeasurableSet T ∧ T =ᵐ[volume] t ∧
      characteristic s =ᵐ[volume] characteristic T ∘ projection L J := by
  let S := toMeasurable volume s
  have emb : MeasurableEmbedding (assemble L J) := (coords L J).measurableEmbedding
  have H := (mp L J).quasiMeasurePreserving.ae ((charCongr hs.toMeasurable_ae_eq).trans he)
  obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod H).exists
  let T := (fun v => assemble L J (u,v)) ⁻¹' S
  have hT : T =ᵐ[volume] t := by
    filter_upwards [hu] with v hv
    simp only [Function.comp_apply,proj_add] at hv
    change (assemble L J (u,v) ∈ S) = (v ∈ t)
    exact propext (by rw [mem_iff_char,mem_iff_char,hv])
  refine ⟨T,(measurableSet_toMeasurable _ _).preimage
    ((mp L J).measurable.comp (measurable_const.prodMk measurable_id)),hT,he.trans ?_⟩
  rw [← (mp L J).map_eq]
  apply emb.ae_map_iff.mpr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (charCongr hT)] with p hp
  rcases p with ⟨a,v⟩
  simp only [Function.comp_apply,proj_add]
  exact hp.symm

theorem minimizes : spec := by
  intro n k L J s t hs he
  obtain ⟨T,ht,hT,e⟩ := representative J hs.2.1 he
  have hs' : HasLocallyFinitePerimeter univ s := ⟨subset_univ _,hs.2.1,hs.2.2.1⟩
  exact ⟨isOpen_univ,ht.nullMeasurableSet.congr hT,
    bvCongr hT (section_perimeter L J hs' ht e).2.2,by
      intro W hw hc _ f hf hfb hch
      let F := toMeasurable volume f
      have hF : F =ᵐ[volume] f := hf.toMeasurable_ae_eq
      rw [← perCongr hT,← perCongr hF]
      apply measurableCompare J hs ht e (measurableSet_toMeasurable _ _)
        (bvCongr hF.symm hfb) hw hc
      obtain ⟨K,hk,hkw,ha⟩ := hch
      refine ⟨K,hk,hkw,?_⟩
      filter_upwards [ha,hT,hF] with v hv ht' hf'
      exact fun h => (Iff.of_eq ht').trans ((hv h).trans (Iff.of_eq hf').symm)⟩

end A056.ProductCompetitor

