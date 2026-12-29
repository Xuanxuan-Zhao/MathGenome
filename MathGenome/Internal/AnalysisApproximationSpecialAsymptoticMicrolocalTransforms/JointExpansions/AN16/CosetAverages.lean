import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CosetAverages
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.CosetGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.CompactHaar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory AN06.Groups.Haar GeoEleven Specs.JointExpansions.AN16 Set
open scoped ContDiff Manifold

namespace JointExpansions.AN16

private theorem l2sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem pullIntegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {f : Y → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂ν) = ∫ y, f (p y) ∂μ := by
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable

private theorem averageOperator {X Y G K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace K]
    {μ : Measure X} {ν : Measure Y} {m : Measure G} {d : Measure K}
    [IsProbabilityMeasure m] [IsProbabilityMeasure d]
    {p : G × K → X} {q : G → Y} (hp : MeasurePreserving p (m.prod d) μ)
    (hq : MeasurePreserving q m ν)
    (A : (X → ℂ) → Y → ℂ) (ha : ∀ f, Measurable f → Measurable (A f))
    (he : ∀ f g, A f (q g) = ∫ k, f (p (g,k)) ∂d) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν, ‖T‖ ≤ 1 ∧
      ∀ f, Measurable f → ∀ hf : MemLp f 2 μ,
        (∀ᵐ g ∂m, Integrable (fun k => f (p (g,k))) d) ∧
        T (hf.toLp f) =ᵐ[ν] A f := by
  have fib {f : X → ℂ} (h : MemLp f 2 μ) :
      ∀ᵐ g ∂m, Integrable (fun k => f (p (g,k))) d :=
    ((h.comp_measurePreserving hp).integrable (by norm_num)).prod_right_ae
  have bound (f : Lp ℂ 2 μ) :
      MemLp (A f) 2 ν ∧ (∫ y, ‖A f y‖ ^ 2 ∂ν) ≤ ‖f‖ ^ 2 := by
    have hf := Lp.memLp f
    have hm := ha f (Lp.stronglyMeasurable f).measurable
    have hy : Measurable (fun y => ‖A f y‖ ^ 2) := hm.norm.pow_const _
    have hx : Measurable (fun x => ‖f x‖ ^ 2) :=
      (Lp.stronglyMeasurable f).measurable.norm.pow_const _
    have hi := hp.integrable_comp_of_integrable
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    have hj : ∀ᵐ g ∂m, ‖A f (q g)‖ ^ 2 ≤ ∫ k, ‖f (p (g,k))‖ ^ 2 ∂d := by
      filter_upwards [fib hf, hi.prod_right_ae] with g hg hg'
      rw [he]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _ ) 2).trans ?_
      exact (convexOn_pow 2).map_integral_le (by fun_prop) isClosed_Ici
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hg.norm hg'
    have hi' : Integrable ((fun y => ‖A f y‖ ^ 2) ∘ q) m :=
      hi.integral_prod_left.mono' (hy.comp hq.measurable).aestronglyMeasurable
        (by simpa only [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_norm] using hj)
    refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
      ((hq.integrable_comp hy.aestronglyMeasurable).mp hi'), ?_⟩
    rw [pullIntegral hq hy, l2sq, pullIntegral hp hx, integral_prod (fun z => ‖f (p z)‖ ^ 2) hi]
    exact integral_mono_ae hi' hi.integral_prod_left hj
  let B (f : Lp ℂ 2 μ) := (bound f).1.toLp (A f)
  have rep (f : Lp ℂ 2 μ) : B f =ᵐ[ν] A f := (bound f).1.coeFn_toLp
  have descend {u v : Y → ℂ} (hu : Measurable u) (hv : Measurable v)
      (h : ∀ᵐ g ∂m, u (q g) = v (q g)) : u =ᵐ[ν] v := by
    rw [← hq.map_eq]
    exact (ae_map_iff hq.measurable.aemeasurable (measurableSet_eq_fun hu hv)).mpr h
  have meas (f : Lp ℂ 2 μ) := ha f (Lp.stronglyMeasurable f).measurable
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := B
      map_add' := by
        intro f b
        apply Lp.ext
        refine (rep _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        refine Filter.EventuallyEq.trans (descend (meas (f+b)) ((meas f).add (meas b)) ?_)
          ((rep f).add (rep b)).symm
        filter_upwards [Measure.ae_ae_of_ae_prod
          (hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f b)),
          fib (Lp.memLp f), fib (Lp.memLp b)] with g hg hf hb
        simp only [Pi.add_apply, he]
        rw [← integral_add hf hb]
        exact integral_congr_ae hg
      map_smul' := by
        intro c f
        apply Lp.ext
        refine (rep _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c (B f)).symm)
        refine Filter.EventuallyEq.trans (descend (meas (c • f)) ((meas f).const_smul c) ?_)
          ((rep f).const_smul c).symm
        filter_upwards [Measure.ae_ae_of_ae_prod
          (hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f))] with g hg
        simp only [Pi.smul_apply, he]
        rw [← integral_smul]
        exact integral_congr_ae hg }
  have hL (f : Lp ℂ 2 μ) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [l2sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (bound f).2
    exact (rep f).fun_comp (fun z => ‖z‖ ^ 2)
  refine ⟨L.mkContinuous 1 hL, LinearMap.mkContinuous_norm_le _ zero_le_one hL, ?_⟩
  intro f hm hf
  refine ⟨fib hf, (rep _).trans (descend (meas (hf.toLp f)) (ha f hm) ?_)⟩
  filter_upwards [Measure.ae_ae_of_ae_prod
    (hp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)] with g hg
  rw [he, he]
  exact integral_congr_ae hg

private theorem measurableDescend {G Y : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {q : G → Y} (hs : ∀ y, ∃ (V : Set Y) (s : Y → G),
      IsOpen V ∧ y ∈ V ∧ ContinuousOn s V ∧ ∀ z ∈ V, q (s z) = z)
    {a : Y → ℂ} (ha : Measurable (a ∘ q)) : Measurable a := by
  choose V s ho hm hc he using hs
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun y _ => mem_iUnion.mpr ⟨y, hm y⟩)
  intro U hU
  have e : a ⁻¹' U = ⋃ y ∈ t, V y ∩ a ⁻¹' U := by
    ext z
    simp only [mem_iUnion, mem_inter_iff]
    obtain ⟨y, hy⟩ := mem_iUnion.mp (ht (mem_univ z))
    obtain ⟨hyt, hz⟩ := mem_iUnion.mp hy
    exact ⟨fun hu => ⟨y,hyt,hz,hu⟩, fun ⟨_,_,_,hu⟩ => hu⟩
  rw [e]
  apply t.measurableSet_biUnion
  intro y _
  have h := ha.comp (continuousOn_iff_continuous_domRestrict.mp (hc y)).measurable
  convert MeasurableSet.subtype_image (ho y).measurableSet (h hU) using 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_image, Function.comp_apply, domRestrict_apply]
  constructor
  · rintro ⟨hz, hu⟩
    exact ⟨⟨z,hz⟩, by simpa only [he y z hz] using hu, rfl⟩
  · rintro ⟨⟨z,hz⟩, hu, rfl⟩
    exact ⟨hz, by simpa only [he y z hz] using hu⟩

theorem cosetAverages : Specs.JointExpansions.AN16.cosetAverages := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ _ H K hK _ _ _ _ X Y
  letI := X.charts
  letI := Y.charts
  letI := X.manifold
  letI := Y.manifold
  letI := Y.hausdorff
  letI := Y.countable
  letI : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let m := compactHaar G
  let d := compactHaar K
  let r : G → G ⧸ H := QuotientGroup.mk
  let q : G → G ⧸ K := QuotientGroup.mk
  have hr : Measurable r := QuotientGroup.continuous_mk.measurable
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  let p (z : G × K) := r (z.1 * (z.2 : G))
  have hp : MeasurePreserving p (m.prod d) (m.map r) := by
    have hs : MeasurePreserving (fun z : K × G => (z.1, z.2 * (z.1 : G)))
        (d.prod m) (d.prod m) :=
      (MeasurePreserving.id d).skew_product (g := fun k g => g * (k : G))
        (measurable_snd.mul (measurable_subtype_coe.comp measurable_fst))
        (Filter.Eventually.of_forall fun k => ((groupProbability G).2.2.2.2.2.1 (k : G)).map_eq)
    have ht : MeasurePreserving Prod.snd (d.prod m) m := measurePreserving_snd
    exact (show MeasurePreserving r m (m.map r) from ⟨hr,rfl⟩).comp
      (ht.comp (hs.comp Measure.measurePreserving_swap))
  let A (f : G ⧸ H → ℂ) (y : G ⧸ K) := ∫ k : K, f (p (y.out,k)) ∂d
  have he (f : G ⧸ H → ℂ) (g : G) : A f (q g) = ∫ k : K, f (p (g,k)) ∂d := by
    have ho : q (q g).out = q g := Quotient.out_eq _
    let l : K := ⟨g⁻¹ * (q g).out, QuotientGroup.eq.mp ho.symm⟩
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := d) (fun k : K => f (p (g,k))) l)
    simp only [A, p, l, Subgroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  have ha (f : G ⧸ H → ℂ) (hf : Measurable f) : Measurable (A f) := by
    apply measurableDescend (q := q)
    · intro y
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨V,s,hV,hg,hc,_,hs⟩ := cosetLocalSection K Y.projection g
      exact ⟨V,s,hV,hg,hc.continuousOn,hs⟩
    · rw [show A f ∘ q = _ from funext (he f)]
      exact (hf.comp hp.measurable).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨T, hn, ht⟩ := averageOperator hp
    (show MeasurePreserving q m (m.map q) from ⟨hq,rfl⟩) A ha he
  refine ⟨A,T,hn,he,ha,ht,?_⟩
  intro f hf
  let F (z : G × G) := f (r (z.2 * z.1))
  have hF : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℂ) ∞ F :=
    (hf.comp X.projection.1).comp (contMDiff_snd.mul contMDiff_fst)
  let i : K → G := Subtype.val
  have hi : Measurable i := measurable_subtype_coe
  have hsm := (integral_ambientSmooth_and_chartDerivatives 𝓘(ℝ,E) 𝓘(ℝ,E)
    (d.map i) (f := F) (a := fun _ => 1)
    (ambientSmooth_of_contMDiff_boundaryless _ hF) continuous_const).2.1
  have hl : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (A f ∘ q) := by
    have eq : A f ∘ q = fun g => ∫ k, (1 : ℝ) • F (k,g) ∂d.map i := by
      funext g
      simp only [Function.comp_apply, he, one_smul]
      exact (integral_map hi.aemeasurable
        (hF.continuous.comp (continuous_id.prodMk (continuous_const (y := g)))).aestronglyMeasurable).symm
    exact eq.symm ▸ hsm
  obtain ⟨b,⟨hb,hb'⟩,_⟩ := cosetDescend K Y.projection (A f ∘ q) hl
    (fun _ _ eq => congrArg (A f) eq)
  have eb : b = A f := by
    funext y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    exact congrFun hb' g
  exact eb ▸ hb

end JointExpansions.AN16
