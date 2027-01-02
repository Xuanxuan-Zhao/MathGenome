import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TakaiKernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Kernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RegularPair
import MathGenome.Internal.RealAnalysis.D11.Ch21.UnimodularCases
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
namespace IndexGeometry.AN10.TakaiKernels
open MeasureTheory Haar Covariance Filter Set Topology
open scoped ZeroAtInfty InnerProductSpace CStarAlgebra ENNReal
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

variable {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] {μ : Measure G} (hμ : LeftHaar μ)
  {A : Type v} [NonUnitalCStarAlgebra A] (α : System A G)
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : Star.Spec.Representation A H)
local notation "V" => Lp H 2 μ
local notation "Ker" => CompactlySupportedContinuousMap (G × G) A

private def mult (μ : Measure G) (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h : C₀(G, ℂ)) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (ContinuousLinearMap.lsmul ℂ ℂ).holderL μ ∞ 2 2
    ((memLp_top_of_bound (map_continuous h).aestronglyMeasurable ‖h.toBCF‖
      (Eventually.of_forall fun x => h.toBCF.norm_coe_le_norm x)).toLp _)

private theorem mult_ae (h : C₀(G, ℂ)) (ξ : V) :
    ⇑(mult μ H h ξ) =ᵐ[μ] fun s => h s • ξ s := by
  have hm := memLp_top_of_bound (μ := μ) (map_continuous h).aestronglyMeasurable ‖h.toBCF‖
    (Eventually.of_forall fun x => h.toBCF.norm_coe_le_norm x)
  refine (ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.lsmul ℂ ℂ)
    (hm.toLp _) ξ).trans ?_
  filter_upwards [hm.coeFn_toLp] with s hs
  rw [hs]
  rfl

include hμ in
private theorem intShift (U : Haar.Representation G V) (f : Cc G) (ξ : V) :
    Integrable (fun t => f t • (U.val t ξ : V)) μ := by
  apply (HaarIntegration.vectorIntegral.{u,max u w,w} μ hμ (fun t => f t • U.val t ξ) 
    (f.continuous.smul (U.property ξ)) ?_).1
  apply HasCompactSupport.intro f.hasCompactSupport
  intro t ht
  simp [image_eq_zero_of_notMem_tsupport ht]

private def conv (hμ : LeftHaar μ) (U : Haar.Representation G V) (f : Cc G) : V →L[ℂ] V :=
  LinearMap.mkContinuous ({
    toFun := fun ξ => ∫ t, f t • U.val t ξ ∂μ
    map_add' := by
      intro x y
      simp only [map_add,smul_add,integral_add (intShift hμ U f x) (intShift hμ U f y)]
    map_smul' := by
      intro c x
      simp only [map_smul,smul_comm (f _) c,integral_smul,RingHom.id_apply]
    } : V →ₗ[ℂ] V) (∫ t, ‖f t‖ ∂μ) (by
      intro ξ
      refine (norm_integral_le_integral_norm (fun t => f t • U.val t ξ)).trans ?_
      simp only [norm_smul,LinearIsometryEquiv.norm_map,integral_mul_const,le_refl])

include hμ in
private theorem sections (K : G × G → H) (hc : Continuous K) (hk : HasCompactSupport K)
    (T : G → V) (hi : Integrable T μ) (ha : ∀ t, ⇑(T t) =ᵐ[μ] fun s => K (s,t))
    (z : V) (hz : ⇑z =ᵐ[μ] fun s => ∫ t, K (s,t) ∂μ) :
    (∫ t, T t ∂μ) = z := by
  suffices ∀ x : V, ⟪x, ∫ t, T t ∂μ⟫_ℂ = ⟪x,z⟫_ℂ from ext_inner_left ℂ this
  intro x
  refine closure_minimal (t := {b : V | ⟪b, ∫ t, T t ∂μ⟫_ℂ = ⟪b,z⟫_ℂ}) ?_ (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) (HaarIntegration.tensorDense μ hμ H x)
  intro y hy
  change ⟪y, ∫ t, T t ∂μ⟫_ℂ = ⟪y,z⟫_ℂ
  change y ∈ Submodule.span ℂ {b : V | ∃ (g : Cc G) (v : H), b =ᵐ[μ] fun s => g s • v} at hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left,inner_add_left,hx,hy]
  | smul c x _ hx => rw [inner_smul_left,inner_smul_left,hx]
  | mem y hy =>
    obtain ⟨g,v,hg⟩ := hy
    let F := fun p : G × G => ⟪g p.1 • v,K p⟫_ℂ
    have hf : Continuous F := ((g.continuous.comp continuous_fst).smul continuous_const).inner hc
    have hs : HasCompactSupport F := by
      apply HasCompactSupport.intro hk
      intro p hp
      simp [F,image_eq_zero_of_notMem_tsupport hp]
    rw [← integral_inner hi]
    calc
      _ = ∫ t, ∫ s, F (s,t) ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hg,ha t] with s h i
        rw [h,i]
      _ = ∫ s, ∫ t, F (s,t) ∂μ ∂μ := (HaarIntegration.fubini μ hμ μ hμ F hf hs).2.2.2.2.symm
      _ = _ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hg,hz] with s h i
        rw [h,i]
        exact integral_inner (𝕜 := ℂ) ((HaarIntegration.fubini μ hμ μ hμ K hc hk).1 s) (g s • v)

include hμ in
private theorem substitute (x : G) (F : G → H) :
    (∫ t, F (t⁻¹ * x) ∂μ) = ∫ y, F y ∂μ := by
  have hd : ∀ t, delta μ t = 1 := D11.Ch21.UnimodularCases.abelian_unimodular G μ hμ
  simp_rw [mul_comm _ x]
  refine (HaarIntegration.changes μ hμ (fun t => F (x*t))).2.2.trans ?_
  simpa only [Haar.Spec.delta,delta,inv_one,one_smul] using
    (show (∫ t, (delta μ t)⁻¹ • F (x*t) ∂μ) = ∫ y, F y ∂μ by
      simp_rw [hd,inv_one,one_smul]
      exact (HaarIntegration.changes μ hμ F).1 x)

private def basic (a : A) (f h : Cc G) : Ker where
  toFun z := (f (z.1*z.2⁻¹) * h z.2) • α.val z.1⁻¹ a
  continuous_toFun := ((f.continuous.comp (continuous_fst.mul continuous_snd.inv)).mul
    (h.continuous.comp continuous_snd)).smul ((α.property a).comp continuous_fst.inv)
  hasCompactSupport' := by
    apply HasCompactSupport.intro ((f.hasCompactSupport.prod h.hasCompactSupport).image
      ((continuous_fst.mul continuous_snd).prodMk continuous_snd))
    rintro ⟨x,y⟩ hn
    by_cases hy : h y = 0
    · simp [hy]
    have hf : f (x*y⁻¹) = 0 := by
      by_contra ht
      exact hn ⟨(x*y⁻¹,y),⟨subset_tsupport _ ht,subset_tsupport _ hy⟩,by simp⟩
    simp [hf]

private def liftCc (h : Cc G) : C₀(G, ℂ) :=
  ⟨h.toContinuousMap, tendsto_const_nhds.congr' (by
    filter_upwards [h.hasCompactSupport.compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm)⟩

variable (p : CovariantPair α (Lp H 2 μ))
  (hp : ∀ a ξ, ⇑(p.val.1 a ξ) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (ξ s))
  (hu : ∀ t ξ, ⇑(p.val.2.val t ξ) =ᵐ[μ] fun s => ξ (t⁻¹ * s))
  (T : (CompactlySupportedContinuousMap (G × G) A) →ₗ[ℂ] ((Lp H 2 μ) →L[ℂ] (Lp H 2 μ)))
  (ht : ∀ K ξ, ⇑(T K ξ) =ᵐ[μ] fun x => ∫ y, π (K (x,y)) (ξ y) ∂μ)

include hp hu ht in
private theorem product_eq (a : A) (f h : Cc G) :
    p.val.1 a * conv hμ p.val.2 f * mult μ H (liftCc h) = T (basic α a f h) := by
  apply ContinuousLinearMap.ext_on (HaarIntegration.tensorDense μ hμ H)
  rintro ξ ⟨g,v,hg⟩
  let η := mult μ H (liftCc h) ξ
  have he : ⇑η =ᵐ[μ] fun y => h y • g y • v := by
    refine (mult_ae (liftCc h) ξ).trans ?_
    filter_upwards [hg] with y hy
    rw [hy]
    rfl
  let B := p.val.1 a
  let R := fun t => f t • p.val.2.val t η
  have hi : Integrable R μ := intShift hμ p.val.2 f η
  change B (∫ t, R t ∂μ) = _
  rw [← B.integral_comp_comm hi]
  let F := fun z : G × G => (f z.2 * h (z.2⁻¹*z.1)) •
    π (α.val z.1⁻¹ a) (g (z.2⁻¹*z.1) • v)
  have hc : Continuous F := by
    have c : Continuous (fun z : G × G => z.2⁻¹*z.1) := continuous_snd.inv.mul continuous_fst
    exact ((f.continuous.comp continuous_snd).mul (h.continuous.comp c)).smul
      (((map_continuous π).comp ((α.property a).comp continuous_fst.inv)).clm_apply
        ((g.continuous.comp c).smul continuous_const))
  have hk : HasCompactSupport F := by
    apply HasCompactSupport.intro ((f.hasCompactSupport.prod h.hasCompactSupport).image
      ((continuous_fst.mul continuous_snd).prodMk continuous_fst))
    rintro ⟨x,t⟩ hn
    by_cases hf : f t = 0
    · simp [F,hf]
    have hh : h (t⁻¹*x) = 0 := by
      by_contra hy
      exact hn ⟨(t,t⁻¹*x),⟨subset_tsupport _ hf,subset_tsupport _ hy⟩,by simp⟩
    simp [F,hh]
  refine sections hμ F hc hk _ (B.integrable_comp hi) ?_ _ ?_
  · intro t
    have mp : MeasurePreserving (fun x => t⁻¹*x) μ μ :=
      ⟨(continuous_const_mul _).measurable,
       D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
    refine (hp a (R t)).trans ?_
    filter_upwards [Lp.coeFn_smul (f t) (p.val.2.val t η),
      (hu t η).trans (mp.quasiMeasurePreserving.ae_eq_comp he)] with x hx hy
    simp only [Function.comp_apply] at hy
    simp only [F,R,hx,Pi.smul_apply,hy,map_smul,mul_smul]
  · refine (ht _ ξ).trans ?_
    filter_upwards with x
    let D := fun y => π (basic α a f h (x,y)) (g y • v)
    calc
      _ = ∫ y, D y ∂μ := by
        apply integral_congr_ae
        filter_upwards [hg] with y hy
        rw [hy]
      _ = _ := by
        rw [← substitute hμ x D]
        apply integral_congr_ae
        filter_upwards with t
        change π ((f (x*(t⁻¹*x)⁻¹) * h (t⁻¹*x)) • α.val x⁻¹ a) (g (t⁻¹*x) • v) = _
        simp [F,← mul_assoc]
        exact smul_comm _ _ _

private theorem approx (S : Submodule ℂ (V →L[ℂ] V))
    (hb : ∀ (K : Ker) (C D : Set G), IsCompact C → IsCompact D → tsupport K ⊆ C ×ˢ D →
      ∀ M : ℝ, 0 ≤ M → (∀ z, ‖K z‖ ≤ M) →
        ‖T K‖ ≤ Real.sqrt (μ.real C * μ.real D) * M)
    (hs : ∀ a f h, T (basic α a f h) ∈ S)
    (K : Ker) : T K ∈ closure (S : Set (V →L[ℂ] V)) := by
  let F := fun z : G × G => α.val (z.1*z.2) (K (z.1*z.2,z.2))
  have hc : Continuous F := (Twist.joint α).comp ((continuous_fst.mul continuous_snd).prodMk
    (K.continuous.comp ((continuous_fst.mul continuous_snd).prodMk continuous_snd)))
  have hk : HasCompactSupport F := by
    apply HasCompactSupport.intro (K.hasCompactSupport.image
      ((continuous_fst.mul continuous_snd.inv).prodMk continuous_snd))
    rintro ⟨t,y⟩ hn
    have hz : K (t*y,y) = 0 := by
      by_contra h
      exact hn ⟨_,subset_tsupport K h,by simp⟩
    simp [F,hz]
  obtain ⟨C,hcC,hsub,ha⟩ := CcApprox.rectangle F hc hk
  let D := (fun z : G × G => z.1*z.2) '' (C ×ˢ C)
  have hd : IsCompact D := (hcC.prod hcC).image (continuous_fst.mul continuous_snd)
  have back (x y : G) : α.val x⁻¹ (F (x*y⁻¹,y)) = K (x,y) := by
    simp only [F,inv_mul_cancel_right]
    rw [← StarAlgEquiv.mul_apply, ← map_mul,inv_mul_cancel,map_one]
    rfl
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let R := Real.sqrt (μ.real D * μ.real C)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  let δ := ε / (R + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨s,t,f,h,hf,hh,he⟩ := ha δ hδ
  let L := ∑ i ∈ s, ∑ j ∈ t, basic α (F (i,j)) (f i) (h j)
  let P := fun x y => ∑ i ∈ s, ∑ j ∈ t, (f i x * h j y) • F (i,j)
  have hl (x y : G) : L (x,y) = α.val x⁻¹ (P (x*y⁻¹) y) := by
    simp only [L,P,CompactlySupportedContinuousMap.sum_apply,map_sum,map_smul]
    rfl
  have diff (x y : G) : (K-L) (x,y) = α.val x⁻¹ (F (x*y⁻¹,y) - P (x*y⁻¹) y) := by
    change K (x,y) - L (x,y) = _
    rw [map_sub,back,hl]
  have hsup : tsupport (K-L) ⊆ D ×ˢ C := by
    apply closure_minimal _ (hd.isClosed.prod hcC.isClosed)
    rintro ⟨x,y⟩ hn
    by_contra hxy
    have hout : (x*y⁻¹,y) ∉ C ×ˢ C := fun h => hxy
      ⟨⟨_,h,by simp⟩,h.2⟩
    have hz : F (x*y⁻¹,y) = 0 := image_eq_zero_of_notMem_tsupport (fun m => hout (hsub m))
    have hp0 : P (x*y⁻¹) y = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      by_cases hy : y ∈ C
      · have hm : x*y⁻¹ ∉ tsupport (f i) := fun m => hout ⟨hf i hi m,hy⟩
        simp [image_eq_zero_of_notMem_tsupport hm]
      · have hm : y ∉ tsupport (h j) := fun m => hy (hh j hj m)
        simp [image_eq_zero_of_notMem_tsupport hm]
    apply hn
    rw [diff,hz,hp0,sub_zero,map_zero]
  refine ⟨T L,?_,?_⟩
  · simp only [L,map_sum]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => hs _ _ _
  · rw [dist_eq_norm,← map_sub]
    refine lt_of_le_of_lt (hb _ D C hd hcC hsup δ hδ.le ?_) ?_
    swap
    · change R * δ < ε
      have hx : δ * (R + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    · rintro ⟨x,y⟩
      rw [diff,(StarAlgEquiv.isometry (α.val x⁻¹)).norm_map_of_map_zero (map_zero _)]
      exact (he _ _).le

private theorem mult_closure (h : C₀(G, ℂ)) :
    mult μ H h ∈ closure (range (fun g : Cc G => mult μ H (liftCc g))) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨K,hK,ho⟩ := mem_cocompact.mp (h.zero_at_infty' (Metric.ball_mem_nhds 0 he))
  obtain ⟨b,hb,_,hc,hr⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let g : Cc G := ⟨⟨fun x => (b x : ℂ) * h x,
    (Complex.continuous_ofReal.comp b.continuous).mul (map_continuous h)⟩, by
      apply HasCompactSupport.intro hc
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx]⟩
  have hh (x : G) : ‖h x - g x‖ ≤ ε/2 := by
    change ‖h x - (b x : ℂ) * h x‖ ≤ _
    by_cases hx : x ∈ K
    · have hx' : b x = 1 := hb hx
      simpa [hx'] using he.le
    have hx' : dist (h x) 0 < ε/2 := ho hx
    rw [dist_zero_right] at hx'
    rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hr x).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hr x).1)).trans hx'.le
  refine ⟨_,⟨g,rfl⟩,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ he.le ?_) (half_lt_self hε)
  intro ξ
  rw [ContinuousLinearMap.sub_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mult μ H h ξ) (mult μ H (liftCc g) ξ),
    mult_ae h ξ,mult_ae (liftCc g) ξ] with x hs hi hj
  rw [hs,Pi.sub_apply,hi,hj,← sub_smul,norm_smul]
  exact mul_le_mul_of_nonneg_right (hh x) (norm_nonneg _)

theorem takaiKernels : Spec.takaiKernels.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ A _ α H _ _ _ π _ hπ
  obtain ⟨p,hp,hu,_⟩ := RegularPair.regular α μ hμ π hπ
  obtain ⟨T,ht,hb,hs⟩ := D02.Kernels.compactKernels μ hμ π
  have eq := product_eq hμ α π p hp hu T ht
  refine ⟨p,conv hμ p.val.2,mult μ H,hp,hu,fun _ _ => rfl,mult_ae,?_,?_⟩
  · intro a f h hh ξ
    let g : Cc G := ⟨h.toContinuousMap,hh⟩
    have he : liftCc g = h := rfl
    rw [← he,eq]
    exact ht _ _
  · let S := Submodule.span ℂ {B | ∃ a f h,
        B = p.val.1 a * conv hμ p.val.2 f * mult μ H h}
    rw [← hs]
    apply Set.Subset.antisymm
    · change S.topologicalClosure ≤ (LinearMap.range T).topologicalClosure
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_topologicalClosure _)
      rintro _ ⟨a,f,h,rfl⟩
      let B := p.val.1 a * conv hμ p.val.2 f
      change B * mult μ H h ∈ closure (range T)
      refine closure_minimal ?_ (isClosed_closure.preimage (continuous_const.mul continuous_id :
        Continuous (fun X => B * X))) (mult_closure h)
      rintro _ ⟨g,rfl⟩
      exact subset_closure ⟨basic α a f g,(eq a f g).symm⟩
    · apply closure_minimal _ isClosed_closure
      rintro _ ⟨K,rfl⟩
      apply approx α T S hb _ K
      intro a f g
      exact Submodule.subset_span ⟨a,f,liftCc g,(eq a f g).symm⟩

end IndexGeometry.AN10.TakaiKernels
