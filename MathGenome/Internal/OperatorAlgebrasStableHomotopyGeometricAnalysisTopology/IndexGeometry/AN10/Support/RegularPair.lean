import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Twist
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Translations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.ApproximateIdentity

noncomputable section
namespace IndexGeometry.AN10.RegularPair
open MeasureTheory Covariance Haar Filter Topology
open scoped CStarAlgebra InnerProductSpace
universe u v w
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : LeftHaar μ) (π : Star.Spec.Representation A H)

-- Dense tensors give measurability even when the Haar measure is not σ-finite.
include hμ in
private theorem measurableField (B : G → H →L[ℂ] H) (hc : Continuous B)
    (x : Lp H 2 μ) : AEStronglyMeasurable (fun s => B s (x s)) μ := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let S : Submodule ℂ (Lp H 2 μ) := {
    carrier := {z | AEStronglyMeasurable (fun s => B s (z s)) μ}
    zero_mem' := (show AEStronglyMeasurable (fun _ : G => (0 : H)) μ from aestronglyMeasurable_const).congr (by
      filter_upwards [Lp.coeFn_zero H 2 μ] with s h
      simp only [h,Pi.zero_apply,map_zero])
    add_mem' := by
      intro x y hx hy
      exact (AEStronglyMeasurable.add hx hy).congr (by
        filter_upwards [Lp.coeFn_add x y] with s h
        simp only [h,Pi.add_apply,map_add])
    smul_mem' := by
      intro c x hx
      exact (AEStronglyMeasurable.const_smul hx c).congr (by
        filter_upwards [Lp.coeFn_smul c x] with s h
        simp [h]) }
  have hd : Dense (S : Set (Lp H 2 μ)) := by
    apply (HaarIntegration.tensorDense μ hμ H).mono
    apply Submodule.span_le.mpr
    rintro z ⟨g,y,h⟩
    have ht : Continuous (fun s => B s (g s • y)) :=
      hc.clm_apply (g.continuous.smul continuous_const)
    have hk : HasCompactSupport (fun s => B s (g s • y)) := by
      apply HasCompactSupport.intro g.hasCompactSupport
      intro s hs
      simp [image_eq_zero_of_notMem_tsupport hs]
    exact (ht.integrable_of_hasCompactSupport hk (μ := μ)).aestronglyMeasurable.congr (by
      filter_upwards [h] with s hs
      simp [hs])
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp (hd x)
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun i s => B s (z (n i) s)) (fun i => hz (n i))
  filter_upwards [hn] with s hs
  exact ((B s).continuous.tendsto _).comp hs

private theorem bound (a : A) (s : G) (x : H) :
    ‖π (α.val s⁻¹ a) x‖ ≤ ‖a‖ * ‖x‖ := by
  refine ((π _).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((NonUnitalStarAlgHom.norm_apply_le π _).trans ?_) (norm_nonneg _))
  exact (StarAlgEquiv.isometry (α.val s⁻¹)).norm_map_of_map_zero (map_zero _) a |>.le

private def act (a : A) (x : Lp H 2 μ) : Lp H 2 μ :=
  ((Lp.memLp x).of_le_mul (measurableField μ hμ _
    ((map_continuous π).comp ((α.property a).comp continuous_inv)) x)
      (Eventually.of_forall fun s => bound α π a s (x s))).toLp _

private theorem act_ae (a : A) (x : Lp H 2 μ) :
    ⇑(act α μ hμ π a x) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (x s) :=
  MemLp.coeFn_toLp _

private def op (a : A) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous ({
    toFun := act α μ hμ π a
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [act_ae α μ hμ π a (x+y), Lp.coeFn_add x y,
        Lp.coeFn_add (act α μ hμ π a x) (act α μ hμ π a y),
        act_ae α μ hμ π a x, act_ae α μ hμ π a y] with s h i j k l
      simp only [h,i,j,k,l,Pi.add_apply,map_add]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [act_ae α μ hμ π a (c • x), Lp.coeFn_smul c x,
        Lp.coeFn_smul c (act α μ hμ π a x), act_ae α μ hμ π a x] with s h i j k
      simp [h,i,j,k] } : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ) ‖a‖ (by
        intro x
        change ‖act α μ hμ π a x‖ ≤ _
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [act_ae α μ hμ π a x] with s h
        rw [h]
        exact bound α π a s _)

private theorem op_ae (a : A) (x : Lp H 2 μ) :
    ⇑(op α μ hμ π a x) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (x s) :=
  act_ae α μ hμ π a x

def coefficient : Star.Spec.Representation A (Lp H 2 μ) where
  toFun := op α μ hμ π
  map_zero' := by
    ext x
    filter_upwards [op_ae α μ hμ π 0 x, Lp.coeFn_zero H 2 μ] with s h i
    change _ = (0 : Lp H 2 μ) s
    rw [i,h]
    simp
  map_add' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [op_ae α μ hμ π (a+b) x, op_ae α μ hμ π a x, op_ae α μ hμ π b x,
      Lp.coeFn_add (op α μ hμ π a x) (op α μ hμ π b x)] with s h i j k
    simp only [h,i,j,k,Pi.add_apply,map_add,add_apply]
  map_mul' := by
    intro a b
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [op_ae α μ hμ π (a*b) x, op_ae α μ hμ π a (op α μ hμ π b x),
      op_ae α μ hμ π b x] with s h i j
    simp [h,i,j]
  map_smul' := by
    intro c a
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [op_ae α μ hμ π (c • a) x, op_ae α μ hμ π a x,
      Lp.coeFn_smul c (op α μ hμ π a x)] with s h i j
    simp [h,i,j]
  map_star' := by
    intro a
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [op_ae α μ hμ π (star a) x, op_ae α μ hμ π a y] with s h i
    simp only [h,i,map_star,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

theorem coefficient_ae (a : A) (x : Lp H 2 μ) :
    ⇑(coefficient α μ hμ π a x) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (x s) :=
  op_ae α μ hμ π a x

include hμ in
private theorem mp (t : G) : MeasurePreserving (fun x => t⁻¹ * x) μ μ :=
  ⟨(continuous_const_mul _).measurable,
    D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩

private def shift (t : G) : Lp H 2 μ →ₗᵢ[ℂ] Lp H 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (mp μ hμ t)

omit [CompleteSpace H] in
private theorem shift_ae (t : G) (x : Lp H 2 μ) :
    ⇑(shift μ hμ t x) =ᵐ[μ] fun s => x (t⁻¹ * s) :=
  Lp.coeFn_compMeasurePreserving x _

omit [CompleteSpace H] in
private theorem sh_one (x : Lp H 2 μ) : shift μ hμ 1 x = x := by
  apply Lp.ext
  simpa using shift_ae μ hμ 1 x

omit [CompleteSpace H] in
private theorem sh_mul (s t : G) (x : Lp H 2 μ) :
    shift μ hμ (s*t) x = shift μ hμ s (shift μ hμ t x) := by
  apply Lp.ext
  refine (shift_ae μ hμ _ x).trans (EventuallyEq.trans ?_ (shift_ae μ hμ s _).symm)
  simpa [Function.comp_def,mul_assoc] using
    ((mp μ hμ s).quasiMeasurePreserving.ae_eq_comp (shift_ae μ hμ t x)).symm

def translation (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    UnitaryRep G (Lp H 2 μ) where
  toFun s := LinearIsometryEquiv.ofSurjective (shift μ hμ s)
    (fun x => ⟨shift μ hμ s⁻¹ x, by rw [← sh_mul,mul_inv_cancel,sh_one]⟩)
  map_one' := LinearIsometryEquiv.ext (sh_one μ hμ)
  map_mul' s t := LinearIsometryEquiv.ext (sh_mul μ hμ s t)

theorem translation_ae (t : G) (x : Lp H 2 μ) :
    ⇑(translation μ hμ H t x) =ᵐ[μ] fun s => x (t⁻¹ * s) :=
  shift_ae μ hμ _ _

set_option maxHeartbeats 300000 in
include hμ in
private theorem strong (U : UnitaryRep G (Lp H 2 μ)) (hu : ∀ (t : G) (x : Lp H 2 μ), ⇑(U t x) =ᵐ[μ] fun s => x (t⁻¹ * s)) : StronglyContinuous U := by
  unfold StronglyContinuous Haar.Spec.StronglyContinuous
  suffices Continuous (fun z : Lp H 2 μ × G => U z.2 z.1) from
    fun x => this.comp (continuous_const.prodMk continuous_id)
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (HaarIntegration.tensorDense μ hμ H) ?_ (fun t => (U t).isometry.lipschitzWith)
  intro x hx
  change Continuous (fun t => U t x)
  change x ∈ Submodule.span ℂ {z : Lp H 2 μ | ∃ (g : Cc G) (ξ : H), z =ᵐ[μ] fun s => g s • ξ} at hx
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
  | mem x hx =>
    obtain ⟨g,y,hg⟩ := hx
    let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
    have hm : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    let L := ContinuousLinearMap.toSpanSingleton ℂ y
    have he (t : G) : U t x = L.compLpL 2 μ (leftTranslation μ hμ 2 t (hm.toLp g)) := by
      apply Lp.ext
      refine (hu t x).trans (EventuallyEq.trans ?_ (L.coeFn_compLpL _).symm)
      have h := (mp μ hμ t).quasiMeasurePreserving
      filter_upwards [h.ae_eq_comp hg,(leftTranslation_ae μ hμ 2 t (hm.toLp g)).trans
        (h.ae_eq_comp hm.coeFn_toLp)] with s hs ht
      simp only [Function.comp_apply] at hs ht
      rw [hs,ht]
      rfl
    simp_rw [he]
    exact (L.compLpL 2 μ).continuous.comp ((Translations.leftOrbits μ hμ 2 (by simp)).2 _)

private theorem cov (t : G) (a : A) (x : Lp H 2 μ) :
    translation μ hμ H t (coefficient α μ hμ π a x) =
      coefficient α μ hμ π (α.val t a) (translation μ hμ H t x) := by
  apply Lp.ext
  filter_upwards [translation_ae μ hμ t (coefficient α μ hμ π a x),
    (mp μ hμ t).quasiMeasurePreserving.ae_eq_comp (coefficient_ae α μ hμ π a x),
    coefficient_ae α μ hμ π (α.val t a) (translation μ hμ H t x),
    translation_ae μ hμ t x] with s h i j k
  simp only [Function.comp_apply] at i
  rw [h,i,j,k,mul_inv_rev,inv_inv,map_mul]
  rfl

def tensor (g : Lp ℂ 2 μ) : H →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous ({
    toFun := fun x => (ContinuousLinearMap.toSpanSingleton ℂ x).compLpL 2 μ g
    map_add' := by
      intro x y
      let T := fun z : H => ContinuousLinearMap.toSpanSingleton ℂ z
      apply Lp.ext
      filter_upwards [(T (x+y)).coeFn_compLpL g, (T x).coeFn_compLpL g,
        (T y).coeFn_compLpL g,Lp.coeFn_add ((T x).compLpL 2 μ g)
          ((T y).compLpL 2 μ g)] with s h i j k
      change (T (x+y)).compLpL 2 μ g s = _
      rw [h,k,Pi.add_apply,i,j]
      simp [T]
    map_smul' := by
      intro c x
      let T := fun z : H => ContinuousLinearMap.toSpanSingleton ℂ z
      apply Lp.ext
      filter_upwards [(T (c • x)).coeFn_compLpL g, (T x).coeFn_compLpL g,
        Lp.coeFn_smul c ((T x).compLpL 2 μ g)] with s h i j
      simp only [RingHom.id_apply]
      rw [h,j,Pi.smul_apply,i]
      simp [T,smul_comm c] } : H →ₗ[ℂ] Lp H 2 μ) ‖g‖ (by
        intro x
        rw [mul_comm]
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ x).coeFn_compLpL g] with s hs
        change ‖(ContinuousLinearMap.toSpanSingleton ℂ x).compLpL 2 μ g s‖ ≤ _
        rw [hs]
        simp [norm_smul,mul_comm])

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [CompleteSpace H] in
theorem tensor_ae (g : Lp ℂ 2 μ) (x : H) :
    ⇑(tensor μ g x) =ᵐ[μ] fun s => g s • x :=
  (ContinuousLinearMap.toSpanSingleton ℂ x).coeFn_compLpL g

-- A finite net on the compact orbit controls every contractive approximant.
private theorem uniform {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {e : ι → A} (he : Star.Spec.ApproximateUnit A ι e)
    (b : A) {K : Set G} (hk : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ s ∈ K, ‖α.val s⁻¹ (e i) * b - b‖ ≤ δ := by
  obtain ⟨S,_,hf,hs⟩ := (hk.image (α.property b)).finite_cover_balls
    (show 0 < δ / 3 by positivity)
  have h : ∀ᶠ i in atTop, ∀ a ∈ S, dist (e i * a) a < δ/3 :=
    (eventually_all_finite hf).mpr fun a _ =>
      (Metric.tendsto_nhds.mp (he.2 a trivial).1 _ (by positivity))
  filter_upwards [h] with i hi
  intro s hsk
  obtain ⟨a,ha,hsa⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_image_of_mem _ hsk))
  change dist (α.val s b) a < δ/3 at hsa
  rw [← StarAlgEquiv.norm_map (α.val s),map_sub,map_mul,← StarAlgEquiv.mul_apply,
    ← map_mul,mul_inv_cancel,map_one]
  change ‖e i * α.val s b - α.val s b‖ ≤ δ
  have hh := norm_mul_le (e i) (α.val s b - a)
  have h1 := hh.trans (mul_le_of_le_one_left (norm_nonneg _) (he.1 i).2.2)
  rw [mul_sub] at h1
  have h2 := dist_triangle (e i * α.val s b) (e i * a) (α.val s b)
  have h3 := dist_triangle (e i * a) a (α.val s b)
  rw [dist_comm a] at h3
  specialize hi a ha
  simp only [dist_eq_norm] at hi hsa h2 h3
  linarith

private theorem nondeg (hp : Star.Spec.Nondegenerate A H π) :
    Star.Spec.Nondegenerate A (Lp H 2 μ) (coefficient α μ hμ π) := by
  let I : Star.Spec.ClosedTwoSidedIdeal A :=
    ⟨⊤,isClosed_univ,⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩⟩
  obtain ⟨ι,o,n,d,e,he⟩ := (C02.ideals_and_approximate_identities A I).2
  change Star.Spec.ApproximateUnit A ι e at he
  let R := coefficient α μ hμ π
  let S := Submodule.span ℂ {z : Lp H 2 μ | ∃ (a : A) (x : Lp H 2 μ), R a x = z}
  change Dense (S : Set (Lp H 2 μ))
  intro z
  refine (show closure _ ⊆ (S.topologicalClosure : Set (Lp H 2 μ)) from
    closure_minimal ?_ S.isClosed_topologicalClosure) (HaarIntegration.tensorDense μ hμ H z)
  apply Submodule.span_le.mpr
  rintro x ⟨g,y,hx⟩
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  have hm : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  let f := hm.toLp g
  have ht (u : H) : ⇑(tensor μ f u) =ᵐ[μ] fun s => g s • u := by
    refine (tensor_ae μ f u).trans ?_
    filter_upwards [hm.coeFn_toLp] with s hs
    rw [show f s = g s from hs]
  rw [show x = tensor μ f y from Lp.ext (hx.trans (ht y).symm)]
  have hle : Submodule.span ℂ {z : H | ∃ (a : A) (x : H), π a x = z} ≤
      S.topologicalClosure.comap (tensor μ f).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,u,rfl⟩
    change tensor μ f (π b u) ∈ closure (S : Set (Lp H 2 μ))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ,hδ,hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖u‖ * ‖f‖ < ε := by
      refine ⟨ε / (‖u‖ * ‖f‖ + 1), by positivity, ?_⟩
      rw [mul_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith
    obtain ⟨i,hi⟩ := (uniform α he b g.hasCompactSupport hδ).exists
    let w := tensor μ f (π b u)
    refine ⟨R (e i) w, Submodule.subset_span ⟨_,_,rfl⟩, ?_⟩
    rw [dist_comm,dist_eq_norm]
    refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul ?_) hsmall
    filter_upwards [Lp.coeFn_sub (R (e i) w) w, coefficient_ae α μ hμ π (e i) w,
      ht (π b u),hm.coeFn_toLp] with s hs ha hw hf
    change ‖(R (e i) w - w) s‖ ≤ δ * ‖u‖ * ‖f s‖
    rw [hs,Pi.sub_apply,show R (e i) w s = _ from ha,show w s = _ from hw,
      show f s = _ from hf,map_smul,← smul_sub,norm_smul,mul_comm]
    by_cases h : s ∈ tsupport g
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← mul_apply_eq_comp,← map_mul,← sub_apply,← map_sub]
      exact ((π _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le π _).trans (hi s h)) (norm_nonneg _))
    · simp [image_eq_zero_of_notMem_tsupport h]
  exact closure_minimal (show _ ⊆ (S.topologicalClosure.comap (tensor μ f).toLinearMap : Set H)
    from hle) (S.isClosed_topologicalClosure.preimage (tensor μ f).continuous) (hp y)

def pair (hp : Star.Spec.Nondegenerate A H π) : CovariantPair α (Lp H 2 μ) :=
  ⟨⟨coefficient α μ hμ π,translation μ hμ H,strong μ hμ _ (translation_ae μ hμ)⟩,
    nondeg α μ hμ π hp, fun t a x => by
      change translation μ hμ H t (coefficient α μ hμ π a ((translation μ hμ H t).symm x)) = _
      rw [cov,LinearIsometryEquiv.apply_symm_apply]⟩

include hμ in
private theorem pos : μ.IsOpenPosMeasure :=
  ⟨fun U ho hn => (D11.Ch21.HaarPositiveOpen.positive_open μ (.inl hμ) U ho hn).ne'⟩

omit [CompleteSpace H] in
include hμ in
private theorem testZero (k : G → H) (hc : Continuous k) (hk : HasCompactSupport k)
    (hz : (∫ s, ⟪k s,k s⟫_ℂ ∂μ) = 0) : k = 0 := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let := pos μ hμ
  have hm : MemLp k 2 μ := hc.memLp_of_hasCompactSupport hk
  have he : hm.toLp k = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [L2.inner_def,← hz]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with s hs
    rw [hs]
  apply (hc.ae_eq_iff_eq μ continuous_zero).mp
  have hh := hm.coeFn_toLp
  rw [he] at hh
  exact hh.symm.trans (Lp.coeFn_zero H 2 μ)

-- Pair against the continuous output itself before interchanging integrals.
include hμ in
private theorem outputZero (K : G × G → H) (hc : Continuous K) (hk : HasCompactSupport K)
    (T : G → Lp H 2 μ) (hi : Integrable T μ) (ha : ∀ t, ⇑(T t) =ᵐ[μ] fun s => K (s,t))
    (hz : (∫ t, T t ∂μ) = 0) : (∫ t, K (1,t) ∂μ) = 0 := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let k := fun s => ∫ t, K (s,t) ∂μ
  have hkc : Continuous k := continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (μ := μ) (f := fun s t => K (s,t))
      (hk.image continuous_snd) hc.continuousOn (by
        intro s t _ ht
        by_contra hn
        exact ht ⟨(s,t),subset_tsupport _ hn,rfl⟩))
  have hks : HasCompactSupport k := by
    apply HasCompactSupport.intro (hk.image continuous_fst)
    intro s hs
    have h (t : G) : K (s,t) = 0 := by
      by_contra hn
      exact hs ⟨(s,t),subset_tsupport _ hn,rfl⟩
    simp [k,h]
  have hm : MemLp k 2 μ := hkc.memLp_of_hasCompactSupport hks
  let L := fun z : G × G => ⟪k z.1,K z⟫_ℂ
  have hl : Continuous L := (hkc.comp continuous_fst).inner hc
  have hs : HasCompactSupport L := by
    apply HasCompactSupport.intro hk
    intro z h
    simp [L,image_eq_zero_of_notMem_tsupport h]
  suffices k = 0 from congrFun this 1
  apply testZero μ hμ k hkc hks
  calc
    _ = ∫ s, ∫ t, L (s,t) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with s
      exact (integral_inner (𝕜 := ℂ) ((HaarIntegration.fubini μ hμ μ hμ K hc hk).1 s) (k s)).symm
    _ = ∫ t, ∫ s, L (s,t) ∂μ ∂μ := (HaarIntegration.fubini μ hμ μ hμ L hl hs).2.2.2.2
    _ = ∫ t, ⟪hm.toLp k,T t⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp,ha t] with s h i
      rw [h,i]
    _ = 0 := by rw [integral_inner hi,hz,inner_zero_right]

private theorem atOne (hp : Star.Spec.Nondegenerate A H π)
    (f : CompactlySupportedContinuousMap G A)
    (hz : ∀ y, integrated μ hμ (pair α μ hμ π hp) f y = 0)
    (x : H) (g : G → ℂ) (hg : Continuous g) (hs : HasCompactSupport g) :
    (∫ t, g t⁻¹ • π (f t) x ∂μ) = 0 := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let p := pair α μ hμ π hp
  have hm : MemLp g 2 μ := hg.memLp_of_hasCompactSupport hs
  let y := tensor μ (hm.toLp g) x
  have hy : ⇑y =ᵐ[μ] fun s => g s • x := by
    refine (tensor_ae μ _ x).trans ?_
    filter_upwards [hm.coeFn_toLp] with s he
    rw [he]
  let K := fun z : G × G => g (z.2⁻¹ * z.1) • π (α.val z.1⁻¹ (f z.2)) x
  have hc : Continuous K := (hg.comp (continuous_snd.inv.mul continuous_fst)).smul
    (((map_continuous π).comp ((Twist.joint α).comp
      (continuous_fst.inv.prodMk (f.continuous.comp continuous_snd)))).clm_apply continuous_const)
  have hk : HasCompactSupport K := by
    apply HasCompactSupport.intro ((f.hasCompactSupport.prod hs).image
      (show Continuous (fun z : G × G => (z.1 * z.2,z.1)) from
        (continuous_fst.mul continuous_snd).prodMk continuous_fst))
    rintro ⟨s,t⟩ h
    by_cases ht : f t = 0
    · simp [K,ht]
    have h0 : g (t⁻¹ * s) = 0 := by
      by_contra hn
      exact h ⟨(t,t⁻¹ * s),⟨subset_tsupport f ht,subset_tsupport g hn⟩,by simp⟩
    simp [K,h0]
  let T := fun t => p.val.1 (f t) (p.val.2.val t y)
  have ha (t : G) : ⇑(T t) =ᵐ[μ] fun s => K (s,t) := by
    refine (coefficient_ae α μ hμ π (f t) (translation μ hμ H t y)).trans ?_
    filter_upwards [(translation_ae μ hμ t y).trans
      ((mp μ hμ t).quasiMeasurePreserving.ae_eq_comp hy)] with s h
    simp only [Function.comp_apply] at h
    rw [h,map_smul]
  simpa [K] using outputZero μ hμ K hc hk T (Covariance.integrable μ hμ p f y) ha (hz y)

private theorem sep (hp : Star.Spec.Nondegenerate A H π) (hf : Function.Injective π)
    (f : CompactlySupportedContinuousMap G A)
    (hz : ∀ y, integrated μ hμ (pair α μ hμ π hp) f y = 0) : f = 0 := by
  ext s
  apply hf
  change π (f s) = π 0
  rw [map_zero]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let k := fun t => ⟪y,π (f t) x⟫_ℂ
  have hc : Continuous k := continuous_const.inner
    (((map_continuous π).comp f.continuous).clm_apply continuous_const)
  have hk : HasCompactSupport k := by
    apply HasCompactSupport.intro f.hasCompactSupport
    intro t ht
    simp [k,image_eq_zero_of_notMem_tsupport ht]
  let g := fun t : G => star (k t⁻¹)
  have hg : Continuous g := (hc.comp continuous_inv).star
  have hs : HasCompactSupport g := by
    apply HasCompactSupport.intro (hk.image continuous_inv)
    intro t ht
    have h : k t⁻¹ = 0 := by
      by_contra hn
      exact ht ⟨_,subset_tsupport k hn,inv_inv t⟩
    simp [g,h]
  have hi : Integrable (fun t => g t⁻¹ • π (f t) x) μ := by
    apply ((hg.comp continuous_inv).smul
      (((map_continuous π).comp f.continuous).clm_apply
        (continuous_const (y := x)))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro f.hasCompactSupport
    intro t ht
    simp [image_eq_zero_of_notMem_tsupport ht]
  have h := integral_inner (𝕜 := ℂ) hi y
  rw [atOne α μ hμ π hp f hz x g hg hs,inner_zero_right] at h
  have he : k = 0 := by
    apply testZero μ hμ k hc hk
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with t
    rw [inner_smul_right,RCLike.inner_apply]
    simp only [g,inv_inv]
    exact mul_comm _ _
  simpa [k] using congrFun he s

private theorem faithful (hf : Function.Injective π) :
    Function.Injective (coefficient α μ hμ π) := by
  intro a b hab
  apply hf
  apply ContinuousLinearMap.ext
  intro x
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let := pos μ hμ
  obtain ⟨g,hg,hk,_,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := (1 : G))) isOpen_univ (Set.subset_univ _)
  let k := fun s => (g s : ℂ) • x
  have hc : Continuous k := (Complex.continuous_ofReal.comp g.continuous).smul continuous_const
  have hs : HasCompactSupport k := by
    apply HasCompactSupport.intro hk
    intro t ht
    simp [k,image_eq_zero_of_notMem_tsupport ht]
  have hm : MemLp k 2 μ := hc.memLp_of_hasCompactSupport hs
  let F := fun c s => π (α.val s⁻¹ c) (k s)
  have hF (c : A) : Continuous (F c) :=
    ((map_continuous π).comp ((α.property c).comp continuous_inv)).clm_apply hc
  have he (c : A) : ⇑(coefficient α μ hμ π c (hm.toLp k)) =ᵐ[μ] F c := by
    refine (coefficient_ae α μ hμ π c _).trans ?_
    filter_upwards [hm.coeFn_toLp] with s h
    rw [h]
  have ha := he a
  rw [hab] at ha
  have h := ((hF a).ae_eq_iff_eq μ (hF b)).mp (ha.symm.trans (he b))
  simpa [F,k,hg (Set.mem_singleton (1 : G))] using congrFun h 1

theorem regular : Spec.regular.{u,v,w} := by
  intro A _ G _ _ _ _ _ α H _ _ _ μ hμ π hp
  let p := pair α μ hμ π hp
  refine ⟨p,coefficient_ae α μ hμ π,translation_ae μ hμ,fun hf =>
    ⟨faithful α μ hμ π hf,?_⟩⟩
  intro f g h
  obtain ⟨T,hT,_⟩ := Twist.integratedRep μ hμ p
  have he : T f = T g := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hT,hT,h]
  apply sub_eq_zero.mp
  apply sep α μ hμ π hp hf
  intro x
  change Covariance.Spec.integrated μ hμ p (f-g) x = 0
  rw [← hT,map_sub,he,sub_self]
  rfl

end IndexGeometry.AN10.RegularPair
