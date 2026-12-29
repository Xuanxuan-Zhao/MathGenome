import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneFrames
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberHilbert
noncomputable section
open MeasureTheory JointExpansions.AN19
open JointExpansions.AN19.SobolevCore
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius
namespace JointExpansions.AN16.FiberHilbert
set_option maxHeartbeats 230000
variable {m n d : ℕ}
open private synth member recover coord formula norm_eq pos W W_apply transform cancel weight from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

lemma square {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℂ} (h : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) h

lemma finiteSq {A : Type} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℂ} (_h : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ eLpNorm f 2 μ ^ 2 < ⊤ := by
  simp [MemLp, ENNReal.pow_lt_top_iff]

lemma sectionProof (inv : Expected.inversion) : Expected.sections := by
  intro A B _ _ m μ _ ν r T hT hr q dataMeasure
  have mr : Measurable r := T.measurable_comp_iff.mp (by
    rw [show r ∘ T = fun p => ‖p.2‖ from funext hr]
    fun_prop)
  have md : Measurable (fun b => offsetDensity m q (r b)) := by
    unfold offsetDensity
    fun_prop
  refine ⟨inferInstance, ?_⟩
  intro F hF f
  have mf (a : A) : Measurable (f a) :=
    hF.comp (T.measurable.comp (measurable_const.prodMk measurable_id))
  have mi : Measurable (fun p : A × E m =>
      offsetDensity m q ‖p.2‖ * ‖F (T p)‖ₑ ^ 2) := by
    unfold offsetDensity
    fun_prop
  have me : Measurable (fun a => energy q (f a)) :=
    Measurable.lintegral_prod_right (f := fun a x =>
      offsetDensity m q ‖x‖ * ‖F (T (a,x))‖ₑ ^ 2) mi
  have eq : eLpNorm F 2 dataMeasure ^ 2 = ∫⁻ a, energy q (f a) ∂μ := by
    have mg : Measurable (fun b => ‖F b‖ₑ ^ 2) := by fun_prop
    rw [square hF.aestronglyMeasurable, lintegral_withDensity_eq_lintegral_mul ν md mg,
      ← hT.lintegral_comp (md.mul mg)]
    simp only [Pi.mul_apply, hr]
    exact lintegral_prod _ mi.aemeasurable
  have iff1 := (finiteSq (μ := dataMeasure) hF.aestronglyMeasurable).trans (eq ▸ Iff.rfl :
    eLpNorm F 2 dataMeasure ^ 2 < ⊤ ↔ (∫⁻ a, energy q (f a) ∂μ) < ⊤)
  refine ⟨iff1, fun h => (congrArg (· ^ 2) (Lp.enorm_toLp h)).trans eq, ?_, ?_⟩
  · rw [iff1]
    have eqn (u : A → SobolevSpace m q)
        (hu : ∀ᵐ a ∂μ, isSobolevRepresentative q (u a).val (f a)) :
        (∫⁻ a, energy q (f a) ∂μ) = ∫⁻ a, ‖sobolevNorm (u a)‖ₑ ^ 2 ∂μ :=
      lintegral_congr_ae (hu.mono fun a ha => ((inv q _ (mf a)).2 _ ha).1)
    constructor
    · intro h
      obtain ⟨e,_⟩ := core m
      classical
      let u := fun a => if ha : energy q (f a) < ⊤ then
        ((inv q _ (mf a)).1.mp ha).choose else e q 0
      have hu : ∀ᵐ a ∂μ, isSobolevRepresentative q (u a).val (f a) := by
        filter_upwards [ae_lt_top me h.ne] with a ha
        simp only [u, dite_eq_left ha]
        exact ((inv q _ (mf a)).1.mp ha).choose_spec
      exact ⟨u,hu, (eqn u hu) ▸ h⟩
    · rintro ⟨u,hu,h⟩
      rwa [eqn u hu]
  · intro G hG
    have hp (b : B) : offsetDensity m q (r b) ≠ 0 := by
      unfold offsetDensity
      positivity
    change (∀ᵐ b ∂dataMeasure, F b = G b) ↔ _
    rw [ae_withDensity_iff md]
    refine Iff.trans (show _ ↔ ∀ᵐ b ∂ν, F b = G b from ⟨fun h => h.mono fun b hb => hb (hp b), fun h => h.mono fun b hb _ => hb⟩) ?_
    rw [← hT.map_eq, ae_map_iff T.measurable.aemeasurable (measurableSet_eq_fun hF hG)]
    exact Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hF.comp T.measurable) (hG.comp T.measurable))

lemma realize {q : ℝ} {f : E m → ℂ} (h : MemLp (sobolevWeight q f) 2 volume) :
    ∃ u : SobolevSpace m q, isSobolevRepresentative q u.val f := by
  let g : Hilbert m := h.toLp _
  refine ⟨⟨synth q g, member _ _⟩, h, ?_⟩
  intro φ
  have he : (fun x => f x * φ x) =ᵐ[volume] ⇑(W (-q) φ) * ⇑g := by
    filter_upwards [show ⇑g =ᵐ[volume] sobolevWeight q f from h.coeFn_toLp] with x hx
    rw [Pi.mul_apply, hx, W_apply, weight, mul_mul_mul_comm, cancel, one_mul, mul_comm]
  constructor
  · exact (((W (-q) φ).memLp 2 volume).integrable_mul (Lp.memLp g)).congr he.symm
  · change fourierDual (synth q g) φ = _
    rw [transform]
    change Lp.toTemperedDistributionCLM ℂ (volume : Measure (E m)) 2 g (W (-q) φ) = _
    rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
    unfold testPairing euclideanVolume
    rw [integral_congr_ae he]
    rfl

lemma density (q : ℝ) (x : E m) :
    offsetDensity m q ‖x‖ = ‖factor m‖ₑ ^ 2 * ‖rho x ^ q‖ₑ ^ 2 := by
  have hr : 0 < rho x := by unfold rho; positivity
  have h1 : factor m ^ 2 = ((2 * Real.pi) ^ m)⁻¹ := by
    unfold factor
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h2 : (rho x ^ q) ^ 2 = rho x ^ (2*q) := by
    rw [← Real.rpow_mul_natCast hr.le, Nat.cast_ofNat, mul_comm]
  rw [Real.enorm_eq_ofReal (pos m).le, Real.enorm_eq_ofReal (Real.rpow_pos_of_pos hr q).le,
    ← ENNReal.ofReal_pow (pos m).le, ← ENNReal.ofReal_pow (Real.rpow_pos_of_pos hr q).le,
    ← ENNReal.ofReal_mul (sq_nonneg _), h1, h2]
  rfl

theorem inversion : Expected.inversion := by
  intro m q f hf
  let g := fun x => factor m • sobolevWeight q f x
  have mg : Measurable g := by unfold g sobolevWeight rho; fun_prop
  have eq : energy q f = eLpNorm g 2 volume ^ 2 := by
    rw [square mg.aestronglyMeasurable]
    unfold energy
    congr 1
    funext x
    rw [density]
    simp only [g, sobolevWeight, enorm_smul, mul_pow, mul_assoc]
  have norm (u : SobolevSpace m q) (hu : isSobolevRepresentative q u.val f) :
      energy q f = ‖sobolevNorm u‖ₑ ^ 2 := by
    rw [eq, norm_eq, enorm_norm, Lp.enorm_def, eLpNorm_congr_ae (formula u f hu)]
  constructor
  · constructor
    · intro h
      rw [eq, ← finiteSq mg.aestronglyMeasurable] at h
      have hh := h.const_smul (factor m)⁻¹
      apply realize
      change MemLp ((factor m)⁻¹ • factor m • sobolevWeight q f) 2 volume at hh
      rwa [inv_smul_smul₀ (pos m).ne'] at hh
    · rintro ⟨u,hu⟩
      rw [norm u hu]
      exact ENNReal.pow_lt_top (enorm_lt_top)
  · intro u hu
    refine ⟨norm u hu, fun v hv => Subtype.ext ?_⟩
    exact (recover hv).symm.trans (recover hu)

theorem sections : Expected.sections := sectionProof inversion

lemma evalInv {q : ℝ} {u : SobolevSpace m q} {f : E m → ℂ}
    (h : isSobolevRepresentative q u.val f) (φ : SchwartzTests m) :
    u.val φ = ∫ x, f x * inverseFourier φ x := by
  have e := (h.2 (inverseFourierSchwartz m φ)).2
  rw [← ((TemperedTransform.dual m).2.2 u.val).1]
  change fourierDual u.val (inverseFourierSchwartz m φ) = _
  rw [e, testPairing, TemperedTransform.inverse_apply]
  rfl

theorem reflection : Expected.reflection := by
  refine ⟨fun _ _ _ g => radonReflection_ae g, ?_⟩
  intro m q u f h
  have hm := h.1.comp_measurePreserving (volume : Measure (E m)).measurePreserving_neg
  have he : sobolevWeight q f ∘ Neg.neg = sobolevWeight q (fun x => f (-x)) := by
    ext x
    simp [sobolevWeight, rho]
  rw [he] at hm
  obtain ⟨v,hv⟩ := realize hm
  refine ⟨v,hv,?_⟩
  intro φ ψ hp
  rw [evalInv hv, evalInv h, ← integral_neg_eq_self (fun x => f x * inverseFourier ψ x)]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  unfold inverseFourier euclideanVolume
  congr 1
  rw [← integral_neg_eq_self (fun y => Complex.exp (Complex.I * ↑(dot (-x) y)) * ψ y)]
  simp [dot,hp]

theorem filters : Expected.filters := by
  intro m q a g ha f hf
  have mg := (FourierScale.l1 g g.integrable).1.measurable
  have mf : Measurable f := by
    unfold f OffsetFilter.Expected.weighted
    exact ((measurable_id.norm.pow measurable_const).complex_ofReal).mul mg
  obtain ⟨u,hu⟩ := (inversion q f mf).1.mp hf
  obtain ⟨hw, hF, _⟩ := TemperedTransform.l1 g g.integrable
  refine ⟨u,hu,((inversion q f mf).2 _ hu).1, _,hw, fourierDual u.val,
    Or.inl (Or.inl ⟨ha, fourier g, hF, hu.2⟩), ?_⟩
  exact ((TemperedTransform.dual m).2.2 u.val).1.symm

open RotationMeasure PlaneFrames Set
lemma selectors (hd : 1 ≤ d) (hn : d < n) (W : Plane d n) :
    ∃ Q : Plane d n → O n, Measurable Q ∧ ∀ V, rotatePlane (Q V) W = V := by
  classical
  let := (geometry hd hn).1
  choose e s h0 he _ hs hr using PlaneFrames.sections hd hn W
  let U := fun V => (e V).target
  have ho (V) : IsOpen (U V) := (e V).open_target
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho (by
    intro V _
    exact mem_iUnion.mpr ⟨V, by have hh := (e V).map_source (h0 V); rw [he V] at hh; exact hh⟩)
  have sel (l : Finset (Plane d n)) :
      ∃ Q : Plane d n → O n, Measurable Q ∧
        ∀ V ∈ ⋃ i ∈ l, U i, rotatePlane (Q V) W = V := by
    induction l using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, measurable_const, by simp⟩
    | @insert i l _ ih =>
      obtain ⟨Q,hQ,h⟩ := ih
      let S := s i ∘ (e i).symm
      have hc : ContinuousOn (s i) (e i).source :=
        Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hs i).continuousOn
      have hc' : ContinuousOn S (U i) :=
        hc.comp (e i).continuousOn_symm (e i).mapsTo_symm
      let P := (U i).piecewise S (fun _ => 1)
      have hm : Measurable P :=
        hc'.measurable_piecewise continuousOn_const (ho i).measurableSet
      refine ⟨(U i).piecewise P Q, hm.piecewise (ho i).measurableSet hQ, ?_⟩
      intro V hV
      by_cases hv : V ∈ U i
      · simp only [piecewise_eq_of_mem _ _ _ hv, P, S, Function.comp_apply]
        exact (hr i _ ((e i).map_target hv)).trans ((e i).right_inv hv)
      · rw [piecewise_eq_of_notMem _ _ _ hv]
        exact h V (by simpa [hv] using hV)
  obtain ⟨Q,mQ,hQ⟩ := sel t
  exact ⟨Q,mQ,fun V => hQ V (ht (mem_univ V))⟩

abbrev Bundle {A : Type} (L : A → Plane d n) :=
  {p : A × E n // p.2 ∈ planeOffset (L p.1)}

def insertFiber {A : Type} (L : A → Plane d n) (a : A) (y : planeOffset (L a)) :
    Bundle L := ⟨(a,y.val),y.property⟩

lemma bundleFrame {A : Type} [MeasurableSpace A] (μ : Measure A)
    (L : A → Plane d n) (hL : Measurable L)
    (hd : 1 ≤ d) (hn : d < n) (W : Plane d n) :
    ∃ (e : ∀ a, E (n-d) ≃ₗᵢ[ℝ] planeOffset (L a))
      (T : (A × E (n-d)) ≃ᵐ Bundle L),
      (∀ a x, T (a,x) = insertFiber L a (e a x)) ∧
      MeasurePreserving T (μ.prod volume) (μ.bind fun a =>
        (subspaceVolume (planeOffset (L a))).map (insertFiber L a)) := by
  obtain ⟨S,hS,hrot⟩ := selectors hd hn W
  let Q := S ∘ L
  have hQ : Measurable Q := hS.comp hL
  let b : E (n-d) ≃ₗᵢ[ℝ] planeOffset W :=
    ((stdOrthonormalBasis ℝ (planeOffset W)).reindex
      (finCongr (orth W).rank)).repr.symm
  have he (a : A) : (planeOffset W).map (rotation (Q a)).toLinearEquiv.toLinearMap =
      planeOffset (L a) := by
    rw [Submodule.map_orthogonal_equiv, ← rotate_space]
    exact congrArg planeOffset (hrot (L a))
  let e := fun a => b.trans (((rotation (Q a)).submoduleMap (planeOffset W)).trans
    (LinearIsometryEquiv.ofEq _ _ (he a)))
  let f := fun p : A × E (n-d) => insertFiber L p.1 (e p.1 p.2)
  let g := fun p : Bundle L =>
    (p.val.1, b.symm ((planeOffset W).orthogonalProjectionOnto
      (op (Q p.val.1)⁻¹ p.val.2)))
  have left : Function.LeftInverse g f := by
    rintro ⟨a,x⟩
    change (a, b.symm ((planeOffset W).orthogonalProjectionOnto
      (op (Q a)⁻¹ (rotation (Q a) (b x).val)))) = (a,x)
    rw [op_inv, LinearIsometryEquiv.symm_apply_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      LinearIsometryEquiv.symm_apply_apply]
  have surj : Function.Surjective f := by
    rintro ⟨⟨a,y⟩,hy⟩
    obtain ⟨x,hx⟩ := (e a).surjective ⟨y,hy⟩
    exact ⟨(a,x), congrArg (insertFiber L a) hx⟩
  have mf : Measurable f := by
    have mc : Continuous (fun p : O n × E (n-d) => op p.1 (b p.2).val) :=
      (op_cont.comp continuous_fst).clm_apply (continuous_subtype_val.comp
        (b.continuous.comp continuous_snd))
    have mp : Measurable (fun p : A × E (n-d) => (Q p.1,p.2)) :=
      (hQ.comp measurable_fst).prodMk measurable_snd
    apply Measurable.subtype_mk
    exact measurable_fst.prodMk (mc.measurable.comp mp)
  have mg : Measurable g := by
    have mc : Continuous (fun p : O n × E n => b.symm
        ((planeOffset W).orthogonalProjectionOnto (op p.1⁻¹ p.2))) :=
      b.symm.continuous.comp ((planeOffset W).orthogonalProjectionOnto.continuous.comp
        ((op_cont.comp continuous_fst.inv).clm_apply continuous_snd))
    have mv : Measurable (fun p : Bundle L => p.val) := measurable_subtype_coe
    have mp : Measurable (fun p : Bundle L => (Q p.val.1,p.val.2)) :=
      (hQ.comp mv.fst).prodMk mv.snd
    have mx := mc.measurable.comp mp
    have my := mv.fst.prodMk mx
    exact my
  let T : (A × E (n-d)) ≃ᵐ Bundle L :=
    ⟨⟨f,g,left, left.rightInverse_of_surjective surj⟩, mf, mg⟩
  refine ⟨e,T,fun _ _ => rfl, mf, ?_⟩
  let K := fun a => (subspaceVolume (planeOffset (L a))).map (insertFiber L a)
  have eq (s : Set (Bundle L)) (hs : MeasurableSet s) (a : A) :
      K a s = (volume : Measure (E (n-d))) (Prod.mk a ⁻¹' (f ⁻¹' s)) := by
    have mi : Measurable (insertFiber L a) :=
      (measurable_const.prodMk measurable_subtype_coe).subtype_mk
    unfold K subspaceVolume
    rw [Measure.map_apply mi hs, ← (e a).measurePreserving.map_eq,
      Measure.map_apply (e a).measurePreserving.measurable (mi hs)]
    rfl
  have mk : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [eq s hs]
    exact measurable_measure_prodMk_left (mf hs)
  ext s hs
  change ((μ.prod volume).map f) s = (μ.bind K) s
  rw [Measure.map_apply mf hs, Measure.prod_apply (mf hs), Measure.bind_apply hs mk.aemeasurable]
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun a => (eq s hs a).symm)

theorem frames : Expected.frames := by
  refine ⟨?_,?_,?_⟩
  · intro d n hd hn W
    exact bundleFrame (planeProbability W) id measurable_id hd hn W
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    have hp := (RotationMeasure.sphere n).1
    obtain ⟨v⟩ := nonempty_of_isProbabilityMeasure (normalized (surfaceMeasure n))
    exact bundleFrame (surfaceMeasure n) line line_cont.measurable (by decide) (by omega) (line v)
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    let : IsFiniteMeasure (surfaceMeasure n) := by unfold surfaceMeasure euclideanVolume; infer_instance
    let e : E 1 ≃ₗᵢ[ℝ] ℝ :=
      ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))).repr.symm
    exact ⟨e, (MeasurableEquiv.refl _).prodCongr e.toHomeomorph.toMeasurableEquiv,
      fun _ _ => rfl, (MeasurePreserving.id _).prod e.measurePreserving⟩


lemma sameFiber {q : ℝ} {u v : SobolevSpace m q} {f g : E m → ℂ}
    (hu : isSobolevRepresentative q u.val f)
    (hv : isSobolevRepresentative q v.val g) :
    u = v ↔ f =ᵐ[volume] g := by
  have hf := formula u f hu
  have hg := formula v g hv
  constructor
  · rintro rfl
    filter_upwards [hf,hg] with x hx hy
    have hr : 0 < rho x := by unfold rho; positivity
    exact smul_right_injective ℂ (Real.rpow_pos_of_pos hr q).ne'
      (smul_right_injective ℂ (pos m).ne' (hx.symm.trans hy))
  · intro h
    apply (coord q).symm.injective
    apply Lp.ext
    filter_upwards [hf,hg,h] with x hx hy he
    rw [hx,hy,sobolevWeight,sobolevWeight,he]

theorem identification : Expected.identification := by
  intro m A B _ _ μ _ ν r T hT hr q D
  have hs := (sections μ ν r T hT hr q).2
  have hn (g : Lp ℂ 2 D) (u : A → SobolevSpace m q) (h : represents (μ := μ) T g u) :
      ‖g‖ₑ ^ 2 = ∫⁻ a, ‖sobolevNorm (u a)‖ₑ ^ 2 ∂μ := by
    obtain ⟨F,hF,he,hu⟩ := h
    have hm := MemLp.ae_eq he (Lp.memLp g)
    have eg : g = hm.toLp F := Lp.ext (he.trans hm.coeFn_toLp.symm)
    rw [eg, (hs F hF).2.1 hm]
    apply lintegral_congr_ae
    filter_upwards [hu] with a ha
    exact ((inversion q _ (hF.comp (T.measurable.comp
      (measurable_const.prodMk measurable_id)))).2 _ ha).1
  refine ⟨?_,?_,fun g u h => ⟨hn g u h, ?_⟩⟩
  · intro g
    have mg := (Lp.memLp g).aestronglyMeasurable.aemeasurable
    obtain ⟨u,hu,_⟩ := (hs _ mg.measurable_mk).2.2.1.mp (MemLp.ae_eq mg.ae_eq_mk (Lp.memLp g))
    exact ⟨u,_,mg.measurable_mk,mg.ae_eq_mk,hu⟩
  · intro u
    constructor
    · rintro ⟨g,h⟩
      have eq := hn g u h
      obtain ⟨F,hF,_,hu⟩ := h
      exact ⟨⟨F,hF,hu⟩,eq ▸ ENNReal.pow_lt_top (enorm_lt_top (x := g))⟩
    · rintro ⟨⟨F,hF,hu⟩,hl⟩
      have hm := (hs F hF).2.2.1.mpr ⟨u,hu,hl⟩
      exact ⟨hm.toLp F,F,hF,hm.coeFn_toLp,hu⟩
  · intro k v hk
    obtain ⟨F,hF,eg,hu⟩ := h
    obtain ⟨G,hG,ek,hv⟩ := hk
    have eq : g = k ↔ F =ᵐ[D] G :=
      ⟨fun e => eg.symm.trans (e.symm ▸ ek : ⇑g =ᵐ[D] G),
        fun e => Lp.ext (eg.trans (e.trans ek.symm))⟩
    rw [eq, (hs F hF).2.2.2 G hG]
    constructor
    · intro e
      filter_upwards [hu,hv,e] with a ha hb he
      exact (sameFiber ha hb).mpr he
    · intro e
      filter_upwards [hu,hv,e] with a ha hb he
      exact (sameFiber ha hb).mp he

theorem schwartzNorm : Expected.schwartzNorm := by
  intro A B _ _ m μ _ ν r T hT hr q a g hg f D h
  have mi : Measurable (fun p : (A × E m) × E m =>
      Complex.exp (-Complex.I * ↑(dot p.2 p.1.2)) * g p.1.1 p.2) := by
    apply Measurable.mul
    · unfold dot
      fun_prop
    · exact hg.comp (measurable_fst.fst.prodMk measurable_snd)
  let : SFinite (euclideanVolume m) := by unfold euclideanVolume; infer_instance
  have mf : Measurable (fun p : A × E m => fourier (g p.1) p.2) :=
    mi.stronglyMeasurable.integral_prod_right'.measurable
  let F := fun b => f (T.symm b).1 (T.symm b).2
  have hF : Measurable F :=
    (((measurable_snd.norm.pow measurable_const).complex_ofReal).mul mf).comp T.symm.measurable
  have hs := (sections μ ν r T hT hr q).2 F hF
  have hm : MemLp F 2 D := hs.1.mpr (by simpa only [F, MeasurableEquiv.symm_apply_apply] using h)
  refine ⟨hm.toLp F,hm.coeFn_toLp,?_⟩
  simpa only [F, MeasurableEquiv.symm_apply_apply] using hs.2.1 hm

/-- Concrete applications of the identification, with the full weight
already included in the data measure. -/
def sectionModel {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (D : Measure B) (m : ℕ) (q : ℝ) : Prop :=
  CompleteSpace (Lp ℂ 2 D) ∧ ∃ T : (A × E m) ≃ᵐ B,
    (∀ g : Lp ℂ 2 D, ∃ u : A → SobolevSpace m q, represents (μ := μ) T g u) ∧
    (∀ u : A → SobolevSpace m q,
      (∃ g : Lp ℂ 2 D, represents (μ := μ) T g u) ↔
        (∃ F : B → ℂ, Measurable F ∧ ∀ᵐ a ∂μ,
          isSobolevRepresentative q (u a).val (fun x => F (T (a,x)))) ∧
        (∫⁻ a, ‖sobolevNorm (u a)‖ₑ ^ 2 ∂μ) < ⊤) ∧
    ∀ (g : Lp ℂ 2 D) (u : A → SobolevSpace m q), represents (μ := μ) T g u →
      ‖g‖ₑ ^ 2 = (∫⁻ a, ‖sobolevNorm (u a)‖ₑ ^ 2 ∂μ) ∧
      ∀ (h : Lp ℂ 2 D) (v : A → SobolevSpace m q), represents (μ := μ) T h v →
        (g = h ↔ u =ᵐ[μ] v)

lemma modelOfFrame {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (ν : Measure B) (r : B → ℝ)
    (T : (A × E m) ≃ᵐ B) (hT : MeasurePreserving T (μ.prod volume) ν)
    (hr : ∀ p, r (T p) = ‖p.2‖) (q : ℝ) :
    sectionModel μ (ν.withDensity fun b => offsetDensity m q (r b)) m q :=
  ⟨inferInstance,T,identification μ ν r T hT hr q⟩

theorem planeSections (hd : 1 ≤ d) (hn : d < n) (W : Plane d n) (q : ℝ) :
    sectionModel (planeProbability W) (planeSobolevMeasure W q) (n-d) q := by
  let := (probability hd hn W).1
  obtain ⟨e,T,he,hT⟩ := frames.1 hd hn W
  refine modelOfFrame (planeProbability W) (planeBundleMeasure W) (fun p : planeBundle d n => ‖p.val.2‖) T hT ?_ q
  rintro ⟨V,x⟩
  rw [he]
  exact (e V).norm_map x

theorem lineSections (hn : 2 ≤ n) (q : ℝ) :
    sectionModel (surfaceMeasure n) (lineSobolevMeasure n q) (n-1) q := by
  have : NeZero n := ⟨by omega⟩
  let : IsFiniteMeasure (surfaceMeasure n) := by unfold surfaceMeasure euclideanVolume; infer_instance
  obtain ⟨e,T,he,hT⟩ := frames.2.1 n hn
  refine modelOfFrame (surfaceMeasure n) (lineBundleMeasure n) (fun p : lineBundle n => ‖p.val.2‖) T hT ?_ q
  rintro ⟨v,x⟩
  rw [he]
  exact (e v).norm_map x

theorem radonSections (hn : 2 ≤ n) (q : ℝ) :
    sectionModel (surfaceMeasure n) (radonSobolevMeasure n q) 1 q := by
  have : NeZero n := ⟨by omega⟩
  let : IsFiniteMeasure (surfaceMeasure n) := by unfold surfaceMeasure euclideanVolume; infer_instance
  obtain ⟨e,T,he,hT⟩ := frames.2.2 n hn
  refine modelOfFrame (surfaceMeasure n) ((surfaceMeasure n).prod offsetVolume) (fun p : Direction n × ℝ => ‖p.2‖) T hT ?_ q
  rintro ⟨v,x⟩
  rw [he]
  exact e.norm_map x

end JointExpansions.AN16.FiberHilbert
