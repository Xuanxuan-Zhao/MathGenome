import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PerimeterTransport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDerivative
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TestApproximation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterScaling
import Mathlib.Analysis.Calculus.LocalExtr.Basic

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterTransport
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff
namespace A056.PerimeterStationarity
variable {n m : ℕ} {U s t W : Set (E n)}

private lemma mass_eq {V : Varifold U m} (hv : V.IsUnitBoundary s)
    (hw : IsOpen W) (hs : W ⊆ U) :
    perimeter s W = V.weight (Subtype.val ⁻¹' W) := by
  obtain ⟨_,ν,_,⟨_,_,D,hd,he,_⟩,_⟩ := hv
  rw [he]
  exact (bvVariation_theorem V.property.1 hd.1).2.1 D hd |>.2.2 W hw hs

private lemma per_eq (hw : IsOpen W) (h : ∀ x ∈ W, x ∈ s ↔ x ∈ t) :
    perimeter s W = perimeter t W := by
  unfold perimeter bvVariation
  congr 1
  funext X
  have e : (∫ x in W, characteristic s x * divergence X x ∂euclideanVolume n) =
      ∫ x in W, characteristic t x * divergence X x ∂euclideanVolume n := by
    apply setIntegral_congr_fun hw.measurableSet
    intro x hx
    by_cases hx' : x ∈ s
    · simp [characteristic, hx', (h x hx).mp hx']
    · simp [characteristic, hx', mt (h x hx).mpr hx']
  rw [e]

private lemma smooth (transport : PerimeterTransportSpec.transport)
    (hs : MinimizesPerimeter U s) {V : Varifold U m} (hv : V.IsUnitBoundary s)
    (X : VariationTest U) (hx : ContDiff ℝ ∞ X.val) : V.firstVariation X = 0 := by
  let K := tsupport X.val
  have hk : IsCompact K := X.property.2.1
  obtain ⟨A,ha,hac,hka,hau⟩ := exists_compact_closed_between hk hs.1 X.property.2.2
  let W := interior A
  have hw : IsOpen W := isOpen_interior
  have hcl : closure W ⊆ A := closure_minimal interior_subset hac
  have hc := ha.of_isClosed_subset isClosed_closure hcl
  have hu := hcl.trans hau
  have hwu := subset_closure.trans hu
  let B : Set U := Subtype.val ⁻¹' W
  have hb : IsCompact (closure B) := by
    have h : IsCompact ((Subtype.val : U → E n) ⁻¹' closure W) := IsInducing.subtypeVal.isCompact_preimage' hc (by rwa [Subtype.range_val])
    exact h.of_isClosed_subset isClosed_closure (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage continuous_subtype_val))
  obtain ⟨F,hF⟩ := VariationDerivative.perturbation hs.1 X hx
  have h0 : EqOn (F 0).val.1 id U := by
    rw [hF.self_of_nhds.1]
    simp [EqOn]
  have hd := VariationDerivative.mass_derivative V X K hk X.property.2.2 Subset.rfl B
    (measurable_subtype_coe hw.measurableSet) hb (preimage_mono hka) F h0
    (hF.mono fun _ h _ hy => h.2.2.2.2 hy.2) (by
      intro ε he
      filter_upwards [hF.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0 x _
      have hn : t ≠ 0 := ht0
      rw [ht.2.2.2.1, add_sub_cancel_left, inv_smul_smul₀ hn, sub_self, norm_zero]
      exact he)
  rw [← hd.deriv]
  apply IsLocalMin.deriv_eq_zero
  filter_upwards [hF] with t ht
  obtain ⟨ν,hn⟩ := hv.2
  obtain ⟨T,hν,_⟩ := hn
  obtain ⟨hp,R,w,hR,he,_⟩ := transport (F t) ht.2.1.contDiffOn ht.2.2.1.contDiffOn hs.2.1 hv hν
  let a := (F t).val.1 '' (s ∩ U)
  let b := a ∪ (s \ U)
  have eq (x) (h : x ∈ U) : x ∈ b ↔ x ∈ a := by simp [b,h]
  have hnul : NullMeasurableSet b (euclideanVolume n) :=
    hp.2.1.union (hs.2.1.diff hs.1.measurableSet.nullMeasurableSet)
  have hBV : IsBVLoc U (characteristic b) := by
    refine ⟨PerimeterScaling.charLoc hnul, fun D ho hc hu => ?_⟩
    change perimeter b D < ⊤
    rw [per_eq (t := a) ho (fun x h => eq x (hu (subset_closure h)))]
    exact hp.2.2.2 D ho hc hu
  have change : CompactChange W s b := by
    refine ⟨K,hk,hka,ae_of_all _ fun x h => ?_⟩
    by_cases hx : x ∈ U
    · rw [eq x hx]
      have fix : (F t).val.1 x = x := ht.2.2.2.2 h
      refine ⟨fun h => ⟨x,⟨h,hx⟩,fix⟩, ?_⟩
      rintro ⟨y,⟨hy,hyu⟩,e⟩
      exact ((F t).property.2.2.2.2.1.1.injOn hyu hx (e.trans fix.symm)) ▸ hy
    · have hxa : x ∉ a := fun h => hx (hp.1 h)
      simp [b,hxa,hx]
  have h := hs.2.2.2 W hw hc hu b hnul hBV change
  rw [per_eq (t := a) hw (fun x h => eq x (hwu h)), mass_eq hv hw hwu, mass_eq hR hw hwu] at h
  change ((V.push (F 0)).map Prod.fst).real B ≤ ((V.push (F t)).map Prod.fst).real B
  rw [GrassmannPush.push_id V _ h0, ← he]
  exact ENNReal.toReal_mono (by
    change R.weight (Subtype.val ⁻¹' W) ≠ ⊤
    rw [← mass_eq hR hw hwu]
    exact (hp.2.2.2 W hw hc hu).ne) h


private abbrev Op (n : ℕ) := E n →L[ℝ] E n

private def tr (A : Op n) := LinearMap.trace ℝ (E n) A.toLinearMap

private lemma tr_cont : Continuous (tr (n := n)) :=
  ((LinearMap.trace ℝ (E n)).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional

theorem stationary_conditional (transport : PerimeterTransportSpec.transport) :
    PerimeterStationaritySpec.stationary := by
  intro n m U s hs V hv X
  have := plane_compact n m
  have := V.property.2.2.2.1
  obtain ⟨A,ha,_,hka,hau⟩ :=
    exists_compact_closed_between X.property.2.1.isCompact hs.1 X.property.2.2
  let B := ((Subtype.val : U → E n) ⁻¹' A) ×ˢ (univ : Set (G n m))
  have hb : IsCompact B :=
    (IsInducing.subtypeVal.isCompact_preimage' ha (by rwa [Subtype.range_val])).prod isCompact_univ
  let μ := V.val.restrict B
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let D := fun (Y : VariationTest U) (z : GrassmannBundle U m) => tangentialDiv z.2 Y.val z.1.val
  have hi (Y : VariationTest U) : Integrable (D Y) μ := by
    have hd : Continuous (D Y) := tr_cont.comp ((continuous_subtype_val.comp continuous_snd).mul
      ((Y.property.1.continuous_fderiv one_ne_zero).comp
        (continuous_subtype_val.comp continuous_fst)))
    exact hd.continuousOn.integrableOn_compact hb
  have hvary (Y : VariationTest U) (hy : tsupport Y.val ⊆ interior A) :
      V.firstVariation Y = ∫ z, D Y z ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (μ := V.val) (f := D Y)
    intro z hz
    have hn : z.1.val ∉ tsupport Y.val := fun h => hz ⟨(show z.1.val ∈ A from interior_subset (hy h)),trivial⟩
    unfold D tangentialDiv
    rw [fderiv_of_notMem_tsupport ℝ hn]
    simp
  by_contra hne
  let ε := ‖V.firstVariation X‖ / (μ.real univ + 1)
  have he : 0 < ε := div_pos (norm_pos_iff.mpr hne) (by positivity)
  let g : Op n × G n m → ℝ := fun z => tr (z.2.val * z.1)
  have hg : Continuous g := tr_cont.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
  have hu : ∀ᶠ u : Op n in 𝓝 0, ∀ P ∈ (univ : Set (G n m)), ‖g (u,P)‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro P _
    exact hg.norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖g (0,P)‖ < ε
      simpa [g,tr] using he))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨Y,hy,hc,haY,_,hd⟩ := TestApproximation.c1Approx isOpen_interior X.val
    X.property.1 X.property.2.1 hka δ hδ
  let Z : VariationTest U := ⟨Y,hy.of_le (by simp),hc,haY.trans (interior_subset.trans hau)⟩
  have bound (z : GrassmannBundle U m) : ‖D X z - D Z z‖ ≤ ε := by
    let L := fderiv ℝ X.val z.1.val - fderiv ℝ Y z.1.val
    have hl : L ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [L,dist_eq_norm] using (show dist (fderiv ℝ X.val z.1.val) (fderiv ℝ Y z.1.val) < δ by
        rw [dist_comm]; exact (hd _).2)
    have e : g (L,z.2) = D X z - D Z z := by
      change tr (z.2.val * L) = tr (z.2.val * fderiv ℝ X.val z.1.val) -
        tr (z.2.val * fderiv ℝ Y z.1.val)
      unfold L tr
      rw [mul_sub, ← map_sub]
      rfl
    rw [← e]
    exact (hball hl z.2 trivial).le
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ bound)
  rw [integral_sub (hi X) (hi Z), ← hvary X hka, ← hvary Z haY, smooth transport hs hv Z hy,
    sub_zero] at h
  have heq : ε * (μ.real univ + 1) = ‖V.firstVariation X‖ := div_mul_cancel₀ _ (by positivity)
  linarith

private lemma quasi (e : E n ≃ₜ E n) (hd : Differentiable ℝ e) :
    QuasiMeasurePreserving e.symm (euclideanVolume n) (euclideanVolume n) := by
  refine ⟨e.symm.measurable, fun A h => ?_⟩
  rw [e.symm.measurableEmbedding.map_apply, e.preimage_symm]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hd.differentiableOn h

private lemma scale (existence : PerimeterTransportSpec.existence)
    (transport : PerimeterTransportSpec.transport) (similarity : PerimeterTransportSpec.similarity)
    {U s : Set (E (m+1))} (hu : IsOpen U) (hs : NullMeasurableSet s (euclideanVolume (m+1)))
    (hb : IsBVLoc U (characteristic s)) (e : E (m+1) ≃ₜ E (m+1))
    (b : E (m+1)) (Q : E (m+1) ≃ₗᵢ[ℝ] E (m+1)) {r : ℝ} (hr : 0 < r)
    (he : ∀ x, e x = b + r • Q x) :
    NullMeasurableSet (e '' s) (euclideanVolume (m+1)) ∧
    IsBVLoc (e '' U) (characteristic (e '' s)) ∧
    ∀ W, IsOpen W → W ⊆ U →
      perimeter (e '' s) (e '' W) = ENNReal.ofReal (r^m) * perimeter s W := by
  have hd : Differentiable ℝ e := by rw [funext he]; fun_prop
  have hn : NullMeasurableSet (e '' s) (euclideanVolume (m+1)) := by
    rw [e.image_eq_preimage_symm]
    exact hs.preimage (quasi e hd)
  obtain ⟨V,hv⟩ := existence hu hs hb
  obtain ⟨ν,T,hν,_⟩ := hv.2
  have H := similarity hu b Q hr
  dsimp only at H
  rw [← funext he] at H
  obtain ⟨F,hf,hf₁,hf₂,hq⟩ := H
  obtain ⟨hp,R,w,hR,_,_,hm,_⟩ := transport F hf₁ hf₂ hs hv hν
  have eq (x) (hx : x ∈ e '' U) : x ∈ e '' s ↔ x ∈ F.val.1 '' (s ∩ U) := by
    rw [hf, image_inter e.injective]
    simp [hx]
  refine ⟨hn, ⟨PerimeterScaling.charLoc hn, fun W ho hc hw => ?_⟩, ?_⟩
  · change perimeter (e '' s) W < ⊤
    rw [per_eq ho (fun x h => eq x (hw (subset_closure h)))]
    exact hp.2.2.2 W ho hc hw
  intro W ho hw
  have hW := e.isOpenMap _ ho
  have sub : e '' W ⊆ e '' U := image_mono hw
  rw [per_eq hW (fun x h => eq x (sub h)), mass_eq hR hW sub, mass_eq hv ho hw, hm]
  let f : U → ↥(e '' U) := fun x => ⟨F.val.1 x, F.property.2.2.1 x.property⟩
  have hfm : Measurable f :=
    ((show Continuous F.val.1 by rw [hf]; exact e.continuous).measurable.comp
      measurable_subtype_coe).subtype_mk
  have hpre : f ⁻¹' (Subtype.val ⁻¹' (e '' W)) = Subtype.val ⁻¹' W := by
    ext x
    change F.val.1 x ∈ e '' W ↔ x.val ∈ W
    rw [hf]
    exact e.injective.mem_set_image
  have hwgt : (fun x : U => ENNReal.ofReal ‖PerimeterTransportSpec.normalMap F x (ν x)‖)
      =ᵐ[V.weight] fun _ => ENNReal.ofReal (r^m) := by
    filter_upwards [hν.2.1] with x hx
    rw [hq _ x.property, norm_smul, Q.norm_map, hx, mul_one, Real.norm_eq_abs,
      abs_of_pos (pow_pos hr _), Nat.add_sub_cancel]
  rw [Measure.map_apply hfm (measurable_subtype_coe hW.measurableSet), hpre,
    withDensity_congr_ae hwgt, withDensity_const, Measure.smul_apply, smul_eq_mul]

theorem similarity_conditional (existence : PerimeterTransportSpec.existence)
    (transport : PerimeterTransportSpec.transport) (similarity : PerimeterTransportSpec.similarity) :
    PerimeterStationaritySpec.similarity := by
  intro n U s hs b Q r hr
  cases n with
  | zero =>
    have h : (fun x => b + r • Q x) = id := funext fun _ => Subsingleton.elim _ _
    change MinimizesPerimeter ((fun x => b + r • Q x) '' U) ((fun x => b + r • Q x) '' s)
    rw [h, image_id, image_id]
    exact hs
  | succ m =>
    let e := Q.toHomeomorph.trans ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft b))
    have he (x) : e x = b + r • Q x := rfl
    have hi (y) : e.symm y = -(r⁻¹ • Q.symm b) + r⁻¹ • Q.symm y := by
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [e.symm_apply_apply, he, map_add, map_smul, Q.symm_apply_apply, smul_add,
        inv_smul_smul₀ hr.ne', neg_add_cancel_left]
    have hd : Differentiable ℝ e.symm := by rw [funext hi]; fun_prop
    obtain ⟨hn,hb,hscl⟩ := scale existence transport similarity hs.1 hs.2.1 hs.2.2.1 e b Q hr he
    have ho := e.isOpenMap _ hs.1
    change MinimizesPerimeter (e '' U) (e '' s)
    refine ⟨ho,hn,hb,?_⟩
    intro W hw hc hu t ht hbt hch
    obtain ⟨hn',hb',_⟩ := scale existence transport similarity ho ht hbt e.symm _
      Q.symm (inv_pos.mpr hr) hi
    rw [show e.symm '' (e '' U) = U by rw [e.image_symm, e.preimage_image]] at hb'
    let D := e ⁻¹' W
    have hD : IsOpen D := hw.preimage e.continuous
    have hcD : IsCompact (closure D) := by
      rw [show D = e ⁻¹' W from rfl, ← e.preimage_closure, ← e.image_symm]
      exact hc.image e.symm.continuous
    have huD : closure D ⊆ U := by
      rw [show D = e ⁻¹' W from rfl, ← e.preimage_closure]
      exact (preimage_mono hu).trans (e.preimage_image U).subset
    have hchange : CompactChange D s (e.symm '' t) := by
      obtain ⟨K,hk,hkw,ha⟩ := hch
      refine ⟨e.symm '' K,hk.image e.symm.continuous,by rw [e.image_symm]; exact preimage_mono hkw,?_⟩
      filter_upwards [(quasi e.symm hd).ae ha] with x hx h
      rw [e.image_symm] at h ⊢
      exact e.injective.mem_set_image.symm.trans (hx h)
    have hmin := hs.2.2.2 D hD hcD huD _ hn' hb' hchange
    have hsub := subset_closure.trans huD
    have h := (hscl D hD hsub).le.trans ((mul_le_mul_right hmin _).trans
      (scale existence transport similarity hs.1 hn' hb' e b Q hr he |>.2.2 D hD hsub).ge)
    rw [show e '' D = W from e.image_preimage W, e.image_symm, e.image_preimage] at h
    exact h

end A056.PerimeterStationarity

theorem _root_.«A056».«PerimeterStationarity».«similarity» : _root_.«A056».«PerimeterStationaritySpec».«similarity» :=
  @_root_.«A056».«PerimeterStationarity».«similarity_conditional» (@_root_.«A056».«PerimeterTransport».«existence») (@_root_.«A056».«PerimeterTransport».«transport») (@_root_.«A056».«PerimeterTransport».«similarity»)
theorem _root_.«A056».«PerimeterStationarity».«stationary» : _root_.«A056».«PerimeterStationaritySpec».«stationary» :=
  @_root_.«A056».«PerimeterStationarity».«stationary_conditional» (@_root_.«A056».«PerimeterTransport».«transport»)
