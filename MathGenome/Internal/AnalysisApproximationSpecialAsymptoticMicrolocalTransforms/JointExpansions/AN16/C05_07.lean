import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D04_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Metric Set
open P102.Specs.U3.TemperedFourier (Induces)
open scoped ComplexConjugate RealInnerProductSpace
namespace JointExpansions.AN16.C05_07
open FiberPolar HomogeneousMultiplier
open private rot rotSmooth lineDim from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01
open private viaChart from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
open private area_pos area_fin from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberPolar
variable {n : ℕ}
set_option maxHeartbeats 800000

lemma foot_val (v : Direction n) (x : E n) :
    (foot v x).val = x - dot x v.val • v.val := by
  change (ℝ ∙ v.val)ᗮ.starProjection x = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ
    (norm_eq_of_mem_sphere v), real_inner_comm]
  rfl

private lemma regular {g : (v : Direction n) → perp v → ℂ} (hg : uniformSchwartzLine g) :
    Continuous (fun p : Direction n × E n => g p.1 (foot p.1 p.2)) ∧
    ∃ C : ℝ, ∀ v y, ‖g v y‖ ≤ C := by
  obtain ⟨t,U,cov,h⟩ := hg
  have chart (v : Direction n) : ∃ c ∈ t, v ≠ c ∧ v ∈ closure (U c) := by
    obtain ⟨c,hc,hv⟩ := cov v
    exact ⟨c,hc,by intro eq; subst v; exact (h c hc).2.2.1 (subset_closure hv),subset_closure hv⟩
  constructor
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨v,x⟩
    obtain ⟨c,hc,hn,hv⟩ := chart v
    let e := stereographic (norm_eq_of_mem_sphere c)
    apply viaChart e (fun w z => g w (foot w z)) v x hn
    let T (p : perp c × E n) :=
      (offsetFrame c (angularParam c p.1)).symm (foot (angularParam c p.1) p.2)
    have ht : Continuous T := by
      apply continuous_induced_rng.mpr
      have he : (fun p => (T p).val) = fun p =>
          rot c p.1 (foot (angularParam c p.1) p.2).val := by
        funext p
        let A := offsetFrame c (angularParam c p.1)
        have ha : rot c p.1 (T p).val = (foot (angularParam c p.1) p.2).val :=
          congrArg Subtype.val (A.apply_symm_apply _)
        rw [← ha]
        exact (Submodule.reflection_reflection _ _).symm
      change Continuous (fun p => (T p).val)
      rw [he]
      have hv' : Continuous (fun p : perp c × E n => (angularParam c p.1).val) :=
        continuous_subtype_val.comp ((continuousOn_univ.mp (e.symm.continuousOn.mono
          (show univ ⊆ e.symm.source from fun _ _ => trivial))).comp
            continuous_fst)
      have hf : Continuous (fun p : perp c × E n => (foot (angularParam c p.1) p.2).val) := by
        simp only [foot_val,dot]
        exact continuous_snd.sub ((continuous_snd.inner (𝕜 := ℝ) hv').smul hv')
      have hr : Continuous (fun p : perp c × E n => rot c p.1 p.2) :=
        (rotSmooth c (ContinuousLinearMap.id ℝ (E n))).continuous
      have hcomp := hr.comp (continuous_fst.prodMk hf)
      exact hcomp
    have hm : e v ∈ angularParam c ⁻¹' closure (U c) := by
      change e.symm (e v) ∈ closure (U c)
      rwa [e.left_inv (show v ∈ e.source from hn)]
    have hs := ((h c hc).2.2.2.1 _ hm (T (e v,x))).continuousAt
    apply (hs.comp (f := fun p => (p.1,T p)) (continuous_fst.prodMk ht).continuousAt).congr
    exact Filter.Eventually.of_forall fun p => by
      simp only [Function.comp_apply,lineChart,T,LinearIsometryEquiv.apply_symm_apply]
      rfl
  · choose C hC using fun i : ↥t => (h i i.property).2.2.2.2 0 0
    obtain ⟨M,hM⟩ := (finite_range C).bddAbove
    refine ⟨M,fun v y => ?_⟩
    obtain ⟨c,hc,hn,hv⟩ := chart v
    let e := stereographic (norm_eq_of_mem_sphere c)
    have he : angularParam c (e v) = v := e.left_inv hn
    have hm : e v ∈ angularParam c ⁻¹' closure (U c) := by
      change angularParam c (e v) ∈ closure (U c)
      rwa [he]
    apply le_trans _ (hM (mem_range_self (⟨c,hc⟩ : ↥t)))
    have hb (z : perp c) := hC ⟨c,hc⟩ (e v) hm z
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,lineChart] at hb
    have hall (w : Direction n) (b : ∀ z, ‖g w (offsetFrame c w z)‖ ≤ C ⟨c,hc⟩) :
        ∀ u, ‖g w u‖ ≤ C ⟨c,hc⟩ := by
      intro u
      obtain ⟨z,rfl⟩ := (offsetFrame c w).surjective u
      exact b z
    have ha := hall (angularParam c (e v)) hb
    rw [he] at ha
    exact ha y

theorem adjoint : Expected.adjoint := by
  intro n hn
  refine ⟨foot_val, ?_⟩
  intro f g hg
  have : NeZero n := ⟨by omega⟩
  have := (PolarVolume.sphere n).1
  obtain ⟨hc,C,hC⟩ := regular hg
  let H (v : Direction n) (x : E n) := f x * conj (g v (foot v x))
  have hm := continuous_star.comp hc
  have hb (v : Direction n) (x : E n) : ‖conj (g v (foot v x))‖ ≤ C := by
    simpa using hC v (foot v x)
  have hi : Integrable (Function.uncurry H) ((surfaceMeasure n).prod volume) :=
    (f.integrable.comp_snd (surfaceMeasure n)).mul_bdd hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hb p.1 p.2)
  have pair (v : Direction n) :
      Integrable (fun y => X f v y * conj (g v y)) volume ∧
      (∫ y, X f v y * conj (g v y)) = ∫ x, H v x := by
    have hv : Integrable (H v) volume :=
      f.integrable.mul_bdd (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall (hb v))
    have ha := (FiberVolume.directionSplit v).2
    unfold subspaceVolume euclideanVolume offsetVolume at ha
    have hj := ha.integrable_comp_of_integrable hv
    unfold Function.comp at hj
    have he : (fun y => X f v y * conj (g v y)) =
        fun y : perp v => ∫ t : ℝ, H v (y.val + t • v.val) := by
      funext y
      unfold X offsetVolume
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with t
      have hy : foot v (y.val + t • v.val) = y := by
        unfold foot
        rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
          (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v.val)),
          add_zero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      simp only [H,hy]
    rw [he]
    refine ⟨hj.integral_prod_left, ?_⟩
    have hme := hv.aestronglyMeasurable
    rw [← ha.map_eq] at hme ⊢
    rw [integral_map ha.measurable.aemeasurable hme, integral_prod _ hj]
  have h1 := funext fun v => (pair v).2
  have h2 : (fun x => f x * conj (adj g x)) =
      fun x => ∫ v, H v x ∂surfaceMeasure n := by
    funext x
    unfold H adj
    rw [← integral_conj, integral_const_mul]
  unfold lineIntegral subspaceVolume euclideanVolume
  refine ⟨fun x => ?_, fun v => (pair v).1, ?_, ?_, ?_⟩
  · exact (integrable_const C).mono'
      (hc.comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => hC v _)
  · rw [h1]
    exact hi.integral_prod_left
  · rw [h2]
    exact hi.integral_prod_right
  · rw [h1,h2]
    exact integral_integral_swap hi

private lemma restore (hn : 2 ≤ n) (f : SchwartzMap (E n) ℂ) (W : Plane 1 n) :
    adj (X f) = (area n).toReal • PlaneSlices.backproject W (Td f) := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (area n).toReal ≠ 0 :=
    (ENNReal.toReal_pos (area_pos n) (area_fin n)).ne'
  funext x
  have hp := PlaneSlices.normal le_rfl hn W f x
  have hl := ((lines hn).2 (fun z => f (x-z))
    (f.continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable hp.2.1).2
  have he (v : Direction n) : X f v (foot v x) =
      ∫ t, f (x - t • v.val) ∂offsetVolume := by
    unfold X offsetVolume
    rw [← integral_sub_left_eq_self (fun t : ℝ => f ((foot v x).val + t • v.val))
      volume (dot x v.val)]
    simp only [foot_val,sub_smul,← add_sub_assoc,sub_add_cancel]
  unfold adj
  simp_rw [he]
  rw [hl, Pi.smul_apply, hp.2.2, smul_smul, ENNReal.toReal_div,
    show area 1 = 2 from PolarVolume.zeroSphere.2, mul_div_cancel₀ _ hn']

private lemma scale_induces {U : Tempered n} {f : E n → ℂ} (a : ℂ)
    (h : Induces U f) : Induces (a • U) (a • f) := by
  intro φ
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  refine ⟨(h φ).1.const_mul _, ?_⟩
  change a * U φ = _
  rw [integral_const_mul,(h φ).2]

theorem normal : Expected.normal := by
  intro n hn f
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v,_⟩ := D04_01.exists_direction hn (0 : E n)
  let W : Plane 1 n := ⟨ℝ ∙ v.val,lineDim v⟩
  obtain ⟨hc,hi,_,_,U,F,hu,hs,hf,hd⟩ :=
    C05_06.result.2.2.2.2.2.2 le_rfl hn W f
  let a : ℂ := (area n).toReal
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (area_pos n) (area_fin n)).ne'
  have he : coeff n = a * C05_06.constant 1 n := by
    rw [coeff,C05_06.constant, pow_one, ENNReal.toReal_div, Complex.ofReal_div]
    change _ = a * (_ * (_ / a))
    field_simp
  have hne : coeff n ≠ 0 := he.symm ▸ mul_ne_zero ha hc
  have hspec : (@symbol n) * fourier f = a • C05_06.spectrum 1 f := by
    funext ξ
    simp only [Pi.mul_apply,symbol,he,Pi.smul_apply,smul_eq_mul,C05_06.spectrum,
      pow_one,Complex.ofReal_inv,mul_assoc]
  refine ⟨hne,hspec.symm ▸ hi.smul a,restore hn f,?_,a • U,F,?_,?_,hf,?_⟩
  · filter_upwards [Measure.ae_ne volume (0 : E n)] with ξ hξ
    have hz := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    rw [Pi.mul_apply,symbol]
    field_simp
  · rw [restore hn f W, ← Complex.coe_smul]
    exact scale_induces a hu
  · rw [hspec]
    exact scale_induces a hs
  · rw [he,smul_smul,mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha,mul_one]
    simpa only [Nat.cast_one] using hd

private lemma mult_eq : @symbol n = mult (-1) (fun _ : E n => coeff n) := by
  funext ξ
  rw [symbol,mult,Real.rpow_neg_one,Complex.real_smul,Complex.ofReal_inv,mul_comm]
  rfl

theorem planar : Expected.planar := by
  have h : area 1 = 2 := PolarVolume.zeroSphere.2
  have hc : coeff 2 = 4 * (Real.pi : ℂ) := by
    norm_num [coeff,h]
    <;> ring
  refine ⟨h,hc,?_⟩
  rw [mult_eq,hc]
  norm_num
  <;> ring_nf

theorem comparison : Expected.comparison := by
  intro k hk
  have : NeZero k := ⟨by omega⟩
  constructor
  · intro χ hχ
    rw [mult_eq]
    exact HomogeneousMultiplier.high (by unfold SmoothAngular angular; exact contDiffOn_const) hχ
  intro w
  obtain ⟨χ,K,p,hχ,hop,_,_,_,_,hp,he⟩ := WeightedNormal.visibility.2.2 hk w
  refine ⟨χ,p,hχ,hop,hp,?_⟩
  intro x hx ξ hξ
  have hpos := norm_pos_iff.mpr hξ
  let v : Direction (k+1) := ⟨‖ξ‖⁻¹ • ξ,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'])⟩
  obtain ⟨_,_,hf⟩ := LineEquator.frames v
  obtain ⟨e,_⟩ := hf v (Metric.mem_ball_self (by norm_num))
  have h := (he x v ‖ξ‖ hpos).1 e
  have hv : ‖ξ‖ • v.val = ξ := smul_inv_smul₀ hpos.ne' _
  have hw (η : Direction k) : w.W (x,(e η.val).val) = 1 :=
    hx ⟨(e η.val).val,mem_sphere_zero_iff_norm.mpr
      ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp η.property))⟩
  rw [hv] at h
  simp only [hw,norm_one,one_pow,Complex.ofReal_one,integral_const,Complex.real_smul,
    mul_one,Measure.real] at h
  rw [h,symbol,coeff,Nat.add_sub_cancel,area]
  ring

theorem result : Expected.result := ⟨adjoint,D04_01.slice,normal,planar,comparison⟩
end JointExpansions.AN16.C05_07
