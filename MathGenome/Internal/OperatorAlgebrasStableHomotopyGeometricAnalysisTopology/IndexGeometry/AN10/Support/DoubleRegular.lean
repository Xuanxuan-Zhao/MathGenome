import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DoubleRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.DualAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FourierLCA
import MathGenome.Internal.RealAnalysis.D11.Ch18.RadonProduct
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.DoubleRegular
open MeasureTheory Covariance.Spec FullNorm.Spec Haar.Spec Specs.FourierAN06.LCA
open Filter Topology RegularPair
open scoped ComplexConjugate InnerProductSpace Pointwise
universe u v w z
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

theorem faithful : Spec.faithful.{u,v} := by
  intro A _ G _ _ _ _ _ α μ hμ
  obtain ⟨E,n,i,c,_,_,ρ,_,_,hi,hp⟩ := C03.Faithful.faithfulSum A
  obtain ⟨p,ha,ht,h⟩ := RegularPair.regular α μ hμ ρ hp
  exact ⟨_,_,_,_,ρ,p,hp,hi.injective,(h hi.injective).1,ha,ht⟩

theorem realize : Spec.realize.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ α μ hμ B _ j hj
  obtain ⟨β,hb,h⟩ := D02.DualAction.dualAction.{u,v,w,z} α μ hμ j hj
  refine ⟨β,hb,?_⟩
  intro H _ _ _ π hn hf
  obtain ⟨R,hR,hi,hr,hm⟩ := h π hn hf
  choose M he hc using hm
  obtain ⟨p,ha,ht,_⟩ := RegularPair.regular α μ hμ π hn
  refine ⟨R,p,M,hR,hi,?_,ha,ht,he,?_⟩
  · intro f x
    obtain ⟨q,hq,hu,hd⟩ := hr f
    rw [hd]
    apply integral_congr_ae
    filter_upwards with s
    rw [show q.val.2.val s x = p.val.2.val s x from
      Lp.ext ((hu s x).trans (ht s x).symm)]
    exact Lp.ext ((hq _ _).trans (ha _ _).symm)
  · intro χ b x
    rw [← hc, ← StarAlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

theorem normalized : Spec.normalized.{v} := by
  intro G _ _ _ _ _ μ hμ
  obtain ⟨i,j,m,hm,_⟩ := FourierLCA.coordinates.2.2.2 μ hμ
  let := hm.1
  refine ⟨i,j,m,⟨?_,(D11.Ch18.isRadon_iff_regular m).mpr hm.2.1,?_⟩,hm⟩
  · exact NeZero.ne _
  · intro a s _
    change m (a • s) = m s
    exact measure_smul m a s

section Gram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma onto {ι : Type*} (a : ι → E)
    (ha : Dense (Submodule.span ℂ (Set.range a) : Set E))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (p : Z →ₗᵢ[ℂ] E) (h : ∀ i, ∃ z, p z = a i) : Function.Surjective p := by
  have hs : Submodule.span ℂ (Set.range a) ≤ LinearMap.range p.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  intro x
  exact p.isometry.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr hs (ha x)

private lemma gram {ι : Type*} (a : ι → E) (b : ι → F)
    (ha : Dense (Submodule.span ℂ (Set.range a) : Set E))
    (hb : Dense (Submodule.span ℂ (Set.range b) : Set F))
    (h : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) :
    ∃ T : E ≃ₗᵢ[ℂ] F, ∀ i, T (a i) = b i := by
  let S := Submodule.span ℂ (Set.range (fun i => (a i,b i)))
  have eq (x y : E × F) (hx : x ∈ S) (hy : y ∈ S) :
      ⟪x.1,y.1⟫_ℂ = ⟪x.2,y.2⟫_ℂ := by
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x z _ _ ih iz => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,ih,iz]
    | smul c x _ ih => simp [ih]
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => simp
      | add x z _ _ ih iz => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,ih,iz]
      | smul c x _ ih => simp [ih]
      | mem y hy => obtain ⟨j,rfl⟩ := hy; exact h i j
  let Z := S.topologicalClosure
  let : CompleteSpace Z := S.isClosed_topologicalClosure.completeSpace_coe
  have hn (x : Z) : ‖x.val.1‖ = ‖x.val.2‖ := by
    refine closure_minimal (s := (S : Set (E × F)))
      (t := {y | ‖y.1‖ = ‖y.2‖}) ?_
      (isClosed_eq continuous_fst.norm continuous_snd.norm) x.property
    intro y hy
    exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) y.1).trans
      ((congrArg (fun c : ℂ => Real.sqrt c.re) (eq y y hy hy)).trans
      (norm_eq_sqrt_re_inner (𝕜 := ℂ) y.2).symm)
  let p : Z →ₗᵢ[ℂ] E := {
    toLinearMap := (LinearMap.fst ℂ E F).comp Z.subtype
    norm_map' := fun x => by
      change ‖x.val.1‖ = max ‖x.val.1‖ ‖x.val.2‖
      rw [hn,max_self] }
  let q : Z →ₗᵢ[ℂ] F := {
    toLinearMap := (LinearMap.snd ℂ E F).comp Z.subtype
    norm_map' := fun x => by
      change ‖x.val.2‖ = max ‖x.val.1‖ ‖x.val.2‖
      rw [hn,max_self] }
  let z : ι → Z := fun i => ⟨(a i,b i), S.le_topologicalClosure
    (Submodule.subset_span ⟨i,rfl⟩)⟩
  let P := LinearIsometryEquiv.ofSurjective p (onto a ha p (fun i => ⟨z i,rfl⟩))
  let Q := LinearIsometryEquiv.ofSurjective q (onto b hb q (fun i => ⟨z i,rfl⟩))
  refine ⟨P.symm.trans Q,fun i => ?_⟩
  change Q (P.symm (P (z i))) = Q (z i)
  rw [P.symm_apply_apply]
end Gram

variable {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]
  {Y : Type v} [TopologicalSpace Y] [CommGroup Y] [IsTopologicalGroup Y]
  [T2Space Y] [LocallyCompactSpace Y]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure G) (hμ : LeftHaar μ)
local notation "X" => PontryaginDual G

private lemma scalar [μ.IsHaarMeasure] [μ.Regular] (m : Measure X) (hm : LeftHaar m)
    (hc : isCompatibleDualHaarValue μ m) :
    ∃ T : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ g : Lp ℂ 2 m, Integrable (⇑g) m →
      ⇑(T g) =ᵐ[μ] fun r => ∫ χ, g χ * conj (χ r : ℂ) ∂m := by
  let := hc.1
  let := hc.2.1
  obtain ⟨_,_,d,hd,T,_,_,ht,_⟩ := FourierLCA.coordinates.2.2.2 m hm
  obtain ⟨e,he⟩ := FourierLCA.coordinates.1 (G := G)
  let j := e.toHomeomorph.toMeasurableEquiv
  have hj : MeasurePreserving j μ d := by
    refine ⟨j.measurable,?_⟩
    rw [FourierLCA.coordinates.2.1 μ m hc d hd]
    exact congrArg (fun f => Measure.map f μ) (funext he)
  let U : Lp ℂ 2 d →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ j hj
  have hu : Function.Surjective U := by
    intro x
    refine ⟨Lp.compMeasurePreserving j.symm (MeasurePreserving.symm j hj) x,Lp.ext ?_⟩
    refine (Lp.coeFn_compMeasurePreserving _ hj).trans ?_
    exact (hj.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving x (MeasurePreserving.symm j hj))).trans
        (by filter_upwards with r; simp)
  refine ⟨T.trans (LinearIsometryEquiv.ofSurjective U hu),?_⟩
  intro g hg
  have h := ht g hg (Lp.memLp g)
  rw [Lp.toLp_coeFn] at h
  refine (Lp.coeFn_compMeasurePreserving (T g) hj).trans
    ((hj.quasiMeasurePreserving.ae_eq_comp h).trans ?_)
  filter_upwards with r
  change fourierIntegralValue m g (e r) = _
  rw [he]
  rfl

open private tensorInner from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RegularComparison

include hμ in
private lemma tensors (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    Dense (Submodule.span ℂ (Set.range (fun z : Lp ℂ 2 μ × H =>
      tensor μ z.1 z.2)) : Set (Lp H 2 μ)) := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  apply (HaarIntegration.tensorDense μ hμ H).mono
  apply Submodule.span_le.mpr
  rintro x ⟨g,a,hg⟩
  have h : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  refine Submodule.subset_span ⟨(h.toLp g,a),Lp.ext ?_⟩
  refine (tensor_ae μ _ a).trans (EventuallyEq.trans ?_ hg.symm)
  filter_upwards [h.coeFn_toLp] with s hs
  rw [hs]

include hμ in
private lemma liftFourier (m : Measure Y) (hm : LeftHaar m)
    (T : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ F : Lp H 2 m ≃ₗᵢ[ℂ] Lp H 2 μ,
      ∀ g a, F (tensor m g a) = tensor μ (T g) a := by
  let b := fun z : Lp ℂ 2 m × H => tensor μ (T z.1) z.2
  have hd : Dense (Submodule.span ℂ (Set.range b) : Set (Lp H 2 μ)) := by
    apply (tensors μ hμ H).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨g,a⟩,rfl⟩
    exact ⟨(T.symm g,a),by simp [b]⟩
  obtain ⟨F,hF⟩ := gram _ b (tensors m hm H) hd
    (by intro i j; simp [b,tensorInner])
  exact ⟨F,fun g a => hF (g,a)⟩

private lemma ampTensor (S : H →L[ℂ] H) (g : Lp ℂ 2 μ) (a : H) :
    S.compLpL 2 μ (tensor μ g a) = tensor μ g (S a) := by
  apply Lp.ext
  filter_upwards [S.coeFn_compLpL (tensor μ g a),tensor_ae μ g a,tensor_ae μ g (S a)]
    with s h i j
  rw [h,i,j,map_smul]

include hμ in
private lemma ampNorm (S : H →L[ℂ] H) : ‖S.compLpL 2 μ‖ = ‖S‖ := by
  obtain ⟨f,hf,_⟩ := AbelianVectors.reiterTwo μ hμ ∅ isCompact_empty 1 one_pos
  let g := Amenability.Spec.ccToLp μ hμ 2 f
  change ‖g‖ = 1 at hf
  have he (a : H) : ‖tensor μ g a‖ = ‖a‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),tensorInner,inner_self_eq_norm_sq_to_K,hf]
    simpa using (norm_eq_sqrt_re_inner (𝕜 := ℂ) a).symm
  refine le_antisymm (S.norm_compLpL_le) (S.opNorm_le_bound (norm_nonneg _) ?_)
  intro a
  simpa only [ampTensor,he] using (S.compLpL 2 μ).le_opNorm (tensor μ g a)

local notation "U(" E ")" => E ≃ₗᵢ[ℂ] E
include hμ in
private lemma fieldMem (B : G → U(H)) (hb : ∀ a, Continuous fun s => B s a)
    (x : Lp H 2 μ) : MemLp (fun s => B s (x s)) 2 μ := by
  apply (Lp.memLp x).of_le
  · let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
    obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp (HaarIntegration.tensorDense μ hμ H x)
    obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun i s => B s (z (n i) s))
    · intro i
      generalize hx : z (n i) = y
      have hy := hz (n i)
      rw [hx] at hy
      clear hx
      change y ∈ Submodule.span ℂ {y : Lp H 2 μ | ∃ (g : Cc G) (a : H),
        ⇑y =ᵐ[μ] fun s => g s • a} at hy
      induction hy using Submodule.span_induction with
      | zero =>
        exact (aestronglyMeasurable_const (b := (0 : H))).congr (by
          filter_upwards [Lp.coeFn_zero H 2 μ] with s h; simp only [h,Pi.zero_apply,map_zero])
      | add x y _ _ i j =>
        exact (i.add j).congr (by filter_upwards [Lp.coeFn_add x y] with s h; simp only [h,Pi.add_apply,map_add])
      | smul c x _ i =>
        exact (i.const_smul c).congr (by filter_upwards [Lp.coeFn_smul c x] with s h; simp only [h,Pi.smul_apply,map_smul])
      | mem y hy =>
        obtain ⟨g,a,hg⟩ := hy
        have hk : HasCompactSupport (fun s => g s • B s a) := by
          apply HasCompactSupport.intro g.hasCompactSupport
          intro s hs
          simp [image_eq_zero_of_notMem_tsupport hs]
        exact ((g.continuous.smul (hb a)).integrable_of_hasCompactSupport
          (μ := μ) hk).aestronglyMeasurable.congr (by filter_upwards [hg] with s h; simp [h])
    · filter_upwards [hn] with s hs
      exact ((B s).continuous.tendsto _).comp hs
  · filter_upwards with s
    exact ((B s).norm_map _).le

include hμ in
private lemma fieldUnitary (B : G → U(H)) (hb : ∀ a, Continuous fun s => B s a) :
    ∃ Q : U(Lp H 2 μ), ∀ x, ⇑(Q x) =ᵐ[μ] fun s => B s (x s) := by
  let J := fun x => (fieldMem μ hμ B hb x).toLp _
  have he (x) : ⇑(J x) =ᵐ[μ] fun s => B s (x s) := (fieldMem μ hμ B hb x).coeFn_toLp
  let L : Lp H 2 μ →ₗᵢ[ℂ] Lp H 2 μ := {
    toFun := J
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [he (x+y),Lp.coeFn_add (J x) (J y),he x,he y,Lp.coeFn_add x y]
        with s a b c d e
      simp only [a,b,Pi.add_apply,c,d,e,map_add]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [he (c • x),Lp.coeFn_smul c (J x),he x,Lp.coeFn_smul c x]
        with s a b d e
      simp only [RingHom.id_apply,a,b,Pi.smul_apply,d,e,map_smul]
    norm_map' := by
      intro x
      have h : ∀ᵐ s ∂μ, ‖J x s‖ = ‖x s‖ :=
        (he x).mono fun s hs => by rw [hs,(B s).norm_map]
      exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
        (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge)) }
  have hi (a : H) : Continuous fun s => (B s).symm a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    simp_rw [← fun s => (B s).isometry.dist_eq ((B s).symm a) ((B t).symm a),
      LinearIsometryEquiv.apply_symm_apply]
    simpa using (continuous_const.dist (hb ((B t).symm a)) :
      Continuous (fun s => dist a (B s ((B t).symm a)))).tendsto t
  have hs : Function.Surjective L := by
    intro x
    have h := fieldMem μ hμ (fun s => (B s).symm) hi x
    refine ⟨h.toLp _,Lp.ext ((he _).trans ?_)⟩
    filter_upwards [h.coeFn_toLp] with s e
    simp [e]
  exact ⟨LinearIsometryEquiv.ofSurjective L hs,he⟩

private lemma sections [IsFiniteMeasureOnCompacts μ] {Z : Type*} [TopologicalSpace Z]
    (f : Z → G → H) (x : Z → Lp H 2 μ)
    (hx : ∀ z, ⇑(x z) =ᵐ[μ] f z) (hc : Continuous (Function.uncurry f))
    {K : Set G} (hk : IsCompact K) (hz : ∀ z s, s ∉ K → f z s = 0) :
    Continuous x := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let d := fun z s => f z s - f t s
  have hd : Continuous (Function.uncurry d) :=
    hc.sub (hc.comp (continuous_const.prodMk continuous_snd))
  have hi : Continuous (fun z => ∫ s, ⟪d z s,d z s⟫_ℂ ∂μ) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support
      (f := fun z s => ⟪d z s,d z s⟫_ℂ) hk (hd.inner hd).continuousOn
    intro z s _ hs
    simp [d,hz _ _ hs]
  have he (z) : dist (x z) (x t) = Real.sqrt (∫ s, ⟪d z s,d z s⟫_ℂ ∂μ).re := by
    rw [dist_eq_norm_sub,norm_eq_sqrt_re_inner (𝕜 := ℂ),L2.inner_def]
    have eq : (∫ s, ⟪(x z - x t) s,(x z - x t) s⟫_ℂ ∂μ) =
        ∫ s, ⟪d z s,d z s⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (x z) (x t),hx z,hx t] with s a b c
      simp only [a,Pi.sub_apply,b,c,d]
    rw [eq]
    rfl
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simp_rw [he]
  simpa [d, Function.comp_def] using ((Real.continuous_sqrt.comp (Complex.continuous_re.comp hi)).tendsto t)

include hμ in
private lemma modulation (M : X → U(Lp H 2 μ))
    (hm : ∀ χ x, ⇑(M χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s) :
    ∀ x, Continuous fun χ => M χ x := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  suffices Continuous (fun z : Lp H 2 μ × X => M z.2 z.1) from
    fun x => this.comp (continuous_const.prodMk continuous_id)
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (HaarIntegration.tensorDense μ hμ H) ?_ (fun t => (M t).isometry.lipschitzWith)
  intro x hx
  change Continuous (fun t => M t x)
  change x ∈ Submodule.span ℂ {z : Lp H 2 μ | ∃ (g : Cc G) (ξ : H),
    z =ᵐ[μ] fun s => g s • ξ} at hx
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
  | mem x hx =>
    obtain ⟨g,a,hg⟩ := hx
    have hc : Continuous (fun p : X × G => p.1 p.2) := by
      change Continuous (fun p : (G →ₜ* Circle) × G => p.1 p.2)
      exact continuous_eval
    refine sections μ (fun χ s => (χ s : ℂ) • g s • a) _ ?_
      (hc.subtype_val.smul ((g.continuous.comp continuous_snd).smul continuous_const))
      g.hasCompactSupport ?_
    · intro χ
      filter_upwards [hm χ x,hg] with s i j
      rw [i,j]
    · intro χ s hs
      simp [image_eq_zero_of_notMem_tsupport hs]

include hμ in
private lemma liftStrong (W : G → U(H)) (hw : ∀ a, Continuous fun r => W r a) :
    ∃ B : G → U(Lp H 2 μ), (∀ r x, ⇑(B r x) =ᵐ[μ] fun s => W r (x s)) ∧
      ∀ x, Continuous fun r => B r x := by
  choose B hb using fun r => fieldUnitary μ hμ (fun _ => W r) (fun _ => continuous_const)
  refine ⟨B,hb,?_⟩
  suffices Continuous (fun z : Lp H 2 μ × G => B z.2 z.1) from
    fun x => this.comp (continuous_const.prodMk continuous_id)
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (tensors μ hμ H) ?_ (fun t => (B t).isometry.lipschitzWith)
  intro x hx
  change Continuous (fun t => B t x)
  change x ∈ Submodule.span ℂ (Set.range (fun z : Lp ℂ 2 μ × H =>
      tensor μ z.1 z.2)) at hx
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
  | mem x hx =>
    obtain ⟨⟨g,a⟩,rfl⟩ := hx
    have he (r) : B r (tensor μ g a) = tensor μ g (W r a) := by
      apply Lp.ext
      filter_upwards [hb r (tensor μ g a),tensor_ae μ g a,tensor_ae μ g (W r a)]
        with s i j k
      rw [i,j,k,map_smul]
    exact ((tensor μ g).continuous.comp (hw a)).congr (fun r => (he r).symm)

private lemma shiftMP (t : G) : ∀ _ : LeftHaar μ,
    MeasurePreserving (fun s => t⁻¹*s) μ μ := fun h =>
  ⟨(continuous_const_mul _).measurable,
    D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ h _⟩

private lemma fourierShift (m : Measure X) (hm : LeftHaar m)
    (T : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (ht : ∀ g : Lp ℂ 2 m, Integrable (⇑g) m →
      ⇑(T g) =ᵐ[μ] fun r => ∫ χ, g χ * conj (χ r : ℂ) ∂m)
    (η : X) (g : Lp ℂ 2 m) (hg : Integrable (⇑g) m) :
    ⇑(T (translation m hm ℂ η g)) =ᵐ[μ] fun r => conj (η r : ℂ) * T g r := by
  have he := translation_ae m hm η g
  have hi : Integrable (⇑(translation m hm ℂ η g)) m :=
    ((shiftMP m η hm).integrable_comp_of_integrable hg).congr he.symm
  filter_upwards [ht _ hi,ht g hg] with r i j
  rw [i,j]
  calc
    _ = ∫ χ, g (η⁻¹*χ) * conj (χ r : ℂ) ∂m := by
      apply integral_congr_ae
      filter_upwards [he] with χ h
      rw [h]
    _ = _ := by
      rw [← (HaarIntegration.changes m hm
        (fun χ : X => g (η⁻¹*χ) * conj (χ r : ℂ))).1 η,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with χ
      rw [inv_mul_cancel_left]
      change g χ * conj ((η r * χ r : Circle) : ℂ) = _
      rw [Circle.coe_mul,map_mul,mul_left_comm]

private lemma modShift (m : Measure X) (hm : LeftHaar m)
    (M : X → U(Lp H 2 μ))
    (he : ∀ χ x, ⇑(M χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s)
    (Q : U(Lp (Lp H 2 μ) 2 m)) (hq : ∀ x, ⇑(Q x) =ᵐ[m] fun χ => M χ (x χ))
    (η : X) (x y : Lp (Lp H 2 μ) 2 m) (hy : ⇑y =ᵐ[m] fun χ => x (η⁻¹*χ)) :
    Q y = (M η).toLinearIsometry.toContinuousLinearMap.compLpL 2 m
      (translation m hm _ η (Q x)) := by
  apply Lp.ext
  refine (hq y).trans (EventuallyEq.trans ?_
    ((M η).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL _).symm)
  filter_upwards [hy,translation_ae m hm η (Q x),
    (shiftMP m η hm).quasiMeasurePreserving.ae_eq_comp (hq x)] with χ a b c
  simp only [Function.comp_apply] at c
  change M χ (y χ) = M η _
  rw [a,b,c]
  apply Lp.ext
  filter_upwards [he χ (x (η⁻¹*χ)),he η (M (η⁻¹*χ) (x (η⁻¹*χ))),
    he (η⁻¹*χ) (x (η⁻¹*χ))] with s i j k
  rw [i,j,k,← mul_smul,← Circle.coe_mul]
  change _ = ((η * (η⁻¹*χ)) s : ℂ) • _
  rw [mul_inv_cancel_left]

include hμ in
private lemma testExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : Lp H 2 μ →L[ℂ] E)
    (h : ∀ (g : Lp ℂ 2 μ), Integrable (⇑g) μ → ∀ a, A (tensor μ g a) = B (tensor μ g a)) :
    ∀ x, A x = B x := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  have hs : Submodule.span ℂ {z : Lp H 2 μ | ∃ (g : Cc G) (ξ : H),
      z =ᵐ[μ] fun s => g s • ξ} ≤ LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨g,a,hg⟩
    have hm : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    have he : x = tensor μ (hm.toLp g) a := by
      apply Lp.ext
      filter_upwards [hg,tensor_ae μ (hm.toLp g) a,hm.coeFn_toLp] with s i j k
      rw [i,j,k]
    change A x - B x = 0
    rw [he,h _ (g.integrable.congr hm.coeFn_toLp.symm),sub_self]
  intro x
  apply closure_minimal (s := (Submodule.span ℂ {z : Lp H 2 μ | ∃ (g : Cc G) (ξ : H),
    z =ᵐ[μ] fun s => g s • ξ} : Set (Lp H 2 μ))) _ (isClosed_eq A.continuous B.continuous)
    (HaarIntegration.tensorDense μ hμ H x)
  exact fun _ hi => sub_eq_zero.mp (hs hi)

private lemma shiftTensor (t : G) (g : Lp ℂ 2 μ) (a : H) :
    translation μ hμ H t (tensor μ g a) = tensor μ (translation μ hμ ℂ t g) a := by
  apply Lp.ext
  filter_upwards [translation_ae μ hμ t (tensor μ g a),
    (shiftMP μ t hμ).quasiMeasurePreserving.ae_eq_comp (tensor_ae μ g a),
    translation_ae μ hμ t g,tensor_ae μ (translation μ hμ ℂ t g) a] with s i j k l
  simp only [Function.comp_apply] at j
  rw [i,j,l,k]

local notation "K" => Lp H 2 μ
local notation "cl(" T ")" => LinearIsometry.toContinuousLinearMap
  (LinearIsometryEquiv.toLinearIsometry T)

private lemma commute (m : Measure Y) (hm : LeftHaar m)
    (T : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (D : G → U(H))
    (V : Lp H 2 m ≃ₗᵢ[ℂ] Lp H 2 μ)
    (hv : ∀ g a, ⇑(V (tensor m g a)) =ᵐ[μ] fun r => T g r • D r a)
    (S : H →L[ℂ] H) (hs : ∀ r a, D r (S a) = S (D r a)) :
    ∀ x, V (S.compLpL 2 m x) = S.compLpL 2 μ (V x) := by
  apply testExt m hm (cl(V).comp (S.compLpL 2 m)) ((S.compLpL 2 μ).comp cl(V))
  intro g _ a
  change V (S.compLpL 2 m (tensor m g a)) = S.compLpL 2 μ (V (tensor m g a))
  rw [ampTensor]
  apply Lp.ext
  filter_upwards [hv g (S a),S.coeFn_compLpL (V (tensor m g a)),hv g a] with r i j k
  rw [i,j,k,hs,map_smul]

private lemma phase (m : Measure X) (hm : LeftHaar m)
    (T : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (ht : ∀ g : Lp ℂ 2 m, Integrable (⇑g) m →
      ⇑(T g) =ᵐ[μ] fun r => ∫ χ, g χ * conj (χ r : ℂ) ∂m)
    (D : G → U(H)) (V : Lp H 2 m ≃ₗᵢ[ℂ] Lp H 2 μ)
    (hv : ∀ g a, ⇑(V (tensor m g a)) =ᵐ[μ] fun r => T g r • D r a)
    (η : X) (S : H →L[ℂ] H)
    (hs : ∀ r a, conj (η r : ℂ) • D r (S a) = S (D r a)) :
    ∀ x, V (S.compLpL 2 m (translation m hm H η x)) = S.compLpL 2 μ (V x) := by
  apply testExt m hm (cl(V).comp ((S.compLpL 2 m).comp cl(translation m hm H η)))
    ((S.compLpL 2 μ).comp cl(V))
  intro g hg a
  change V (S.compLpL 2 m (translation m hm H η (tensor m g a))) =
    S.compLpL 2 μ (V (tensor m g a))
  rw [shiftTensor,ampTensor]
  apply Lp.ext
  filter_upwards [hv (translation m hm ℂ η g) (S a),S.coeFn_compLpL (V (tensor m g a)),
    hv g a,fourierShift μ m hm T ht η g hg] with r i j k l
  rw [i,j,k,l,mul_comm,mul_smul,hs,map_smul]

open private strong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RegularPair
theorem changes : Spec.changes.{u,v,w} := by
  intro A _ G _ _ _ _ _ α μ hμ _ _ m hm hc H _ _ _ p q M ha hu he
  obtain ⟨Q,hq⟩ := fieldUnitary m hm M (modulation μ hμ M he)
  obtain ⟨T,ht⟩ := scalar μ m hm hc
  obtain ⟨F,hf⟩ := liftFourier μ hμ m hm T (Lp H 2 μ)
  have hs := strong μ hμ (translation μ hμ H) (translation_ae μ hμ)
  let R := fun r : G => translation μ hμ H r⁻¹
  have hr (r : G) (a : Lp H 2 μ) : ⇑(R r a) =ᵐ[μ] fun s => a (s*r) := by
    simpa only [inv_inv,mul_comm r] using translation_ae μ hμ r⁻¹ a
  obtain ⟨C,hc'⟩ := fieldUnitary μ hμ R (fun a => (hs a).comp continuous_inv)
  obtain ⟨B,hb,hcont⟩ := liftStrong μ hμ p.val.2.val p.val.2.property
  obtain ⟨W,hw⟩ := fieldUnitary μ hμ B hcont
  let D := fun r => (R r).trans (B r)
  have hd (r : G) (x : Lp H 2 μ) :
      ⇑(D r x) =ᵐ[μ] fun s => p.val.2.val r (x (s*r)) := by
    refine (hb r (R r x)).trans ?_
    filter_upwards [hr r x] with s h
    rw [h]
  let V := (F.trans C).trans W
  have hv (g : Lp ℂ 2 m) (a : Lp H 2 μ) :
      ⇑(V (tensor m g a)) =ᵐ[μ] fun r => T g r • D r a := by
    change ⇑(W (C (F (tensor m g a)))) =ᵐ[μ] _
    rw [hf]
    filter_upwards [hw (C (tensor μ (T g) a)),hc' (tensor μ (T g) a),tensor_ae μ (T g) a]
      with r i j k
    rw [i,j,k,map_smul,map_smul]
    rfl
  refine ⟨Q,T,F,C,W,hq,ht,?_,?_,?_,ampNorm μ hμ,?_,?_,?_⟩
  · intro g a x hx
    rw [show x = tensor m g a from Lp.ext (hx.trans (tensor_ae m g a).symm),hf]
    exact tensor_ae μ _ _
  · intro x
    filter_upwards [hc' x] with r h
    rw [h]
    exact hr r _
  · intro x
    filter_upwards [hw x] with r h
    rw [h]
    exact hb r _
  · intro a
    apply commute μ m hm T D V hv
    intro r x
    have mp : MeasurePreserving (fun s => s*r) μ μ := measurePreserving_mul_right μ r
    apply Lp.ext
    filter_upwards [hd r (q.val.1 a x),mp.quasiMeasurePreserving.ae_eq_comp (ha a x),
      ha a (D r x),hd r x] with s i j k l
    simp only [Function.comp_apply] at j
    rw [i,j,k,l]
    have hp := p.property.2 r (α.val (s*r)⁻¹ a) (p.val.2.val r (x (s*r)))
    rw [LinearIsometryEquiv.symm_apply_apply,← StarAlgEquiv.mul_apply,← map_mul,
      mul_inv_rev,mul_inv_cancel_left] at hp
    simpa only [mul_inv_rev] using hp
  · intro t
    apply commute μ m hm T D V hv
    intro r x
    have mp : MeasurePreserving (fun s => s*r) μ μ := measurePreserving_mul_right μ r
    change D r (q.val.2.val t x) = q.val.2.val t (D r x)
    apply Lp.ext
    filter_upwards [hd r (q.val.2.val t x),mp.quasiMeasurePreserving.ae_eq_comp (hu t x),
      hu t (D r x),(shiftMP μ t hμ).quasiMeasurePreserving.ae_eq_comp (hd r x)]
      with s i j k l
    simp only [Function.comp_apply] at j l
    rw [i,j,k,l,mul_assoc]
  · intro η x y hy
    rw [modShift μ m hm M he Q hq η x y hy]
    refine phase μ m hm T ht D V hv η cl(M η) ?_ (Q x)
    intro r a
    have mp : MeasurePreserving (fun s => s*r) μ μ := measurePreserving_mul_right μ r
    change conj (η r : ℂ) • D r (M η a) = M η (D r a)
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (conj (η r : ℂ)) (D r (M η a)),hd r (M η a),
      mp.quasiMeasurePreserving.ae_eq_comp (he η a),he η (D r a),hd r a] with s i j k l n
    simp only [Function.comp_apply] at k
    rw [i,Pi.smul_apply,j,k,l,n,map_smul,← mul_smul,← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul,map_mul,mul_comm (η s),inv_mul_cancel_left]

section Product
local instance {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] : MeasurableSpace (P × Q) := borel (P × Q)
open D11.Ch18 RadonProduct
variable (m : Measure Y) (hm : LeftHaar m)

include hm hμ in
private lemma productInvariant (a : Y × G) :
    Measure.map (Homeomorph.mulLeft a) (radonProduct m μ) = radonProduct m μ := by
  let : MeasurableSpace (Y × G) := borel (Y × G)
  let : BorelSpace (Y × G) := ⟨rfl⟩
  let d := radonProduct m μ
  let := (isRadon_iff_regular d).mp (radonProduct_law m μ hm.2.1 hμ.2.1).1
  let e := Homeomorph.mulLeft a
  have hd : Measure.Regular (Measure.map e d) := Measure.Regular.map e
  apply RadonProduct.unique Y G m μ hm.2.1 hμ.2.1 _
    ((isRadon_iff_regular _).mpr hd)
  intro f
  let g : CompactlySupportedContinuousMap (Y × G) ℝ := f.comp e.toCocompactMap
  calc
    _ = ∫ z, g z ∂d := integral_map_equiv e.toMeasurableEquiv f
    _ = ∫ y, ∫ s, g (y,s) ∂μ ∂m := ((radonProduct_law m μ hm.2.1 hμ.2.1).2 g).2
    _ = ∫ y, ∫ s, f (a.1*y,s) ∂μ ∂m := by
      apply integral_congr_ae
      filter_upwards with y
      exact (HaarIntegration.changes μ hμ (fun s => f (a.1*y,s))).1 a.2
    _ = _ := (HaarIntegration.changes m hm (fun y => ∫ s, f (y,s) ∂μ)).1 a.1

include hm hμ in
private lemma productDense (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    let d := radonProduct m μ
    Dense (Submodule.span ℂ {x : Lp H 2 d | ∃ f : CompactlySupportedContinuousMap (Y × G) H,
      ⇑x =ᵐ[d] ⇑f} : Set (Lp H 2 d)) := by
  let : MeasurableSpace (Y × G) := borel (Y × G)
  let : BorelSpace (Y × G) := ⟨rfl⟩
  let d := radonProduct m μ
  dsimp only
  by_cases hz : d = 0
  · intro x
    apply subset_closure
    apply Submodule.subset_span
    refine ⟨0,?_⟩
    exact ae_iff.mpr (by change d _ = 0; rw [hz]; rfl)
  have hd : LeftHaar d := by
    refine ⟨hz,(radonProduct_law m μ hm.2.1 hμ.2.1).1,?_⟩
    intro a s hs
    let e := Homeomorph.mulLeft a
    have h := congrArg (fun ν : Measure (Y × G) => ν (e '' s))
      (productInvariant μ hμ m hm a)
    change d.map e (e '' s) = d (e '' s) at h
    rw [Measure.map_apply e.continuous.measurable (e.measurableEmbedding.measurableSet_image.mpr hs),
      Set.preimage_image_eq _ e.injective] at h
    exact h.symm
  apply (HaarIntegration.tensorDense d hd H).mono
  apply Submodule.span_mono
  rintro x ⟨g,a,h⟩
  exact ⟨⟨⟨fun z => g z • a,g.continuous.smul continuous_const⟩,
    g.hasCompactSupport.smul_right (f' := fun _ => a)⟩,h⟩

private def rectangle (g : Cc Y) (f : Cc G) (a : H) :
    CompactlySupportedContinuousMap (Y × G) H :=
  ⟨⟨fun z => g z.1 • f z.2 • a,(g.continuous.comp continuous_fst).smul
    ((f.continuous.comp continuous_snd).smul continuous_const)⟩,by
      apply HasCompactSupport.intro (g.hasCompactSupport.prod f.hasCompactSupport)
      rintro ⟨y,s⟩ h
      change g y • f s • a = 0
      by_cases hy : y ∈ tsupport g
      · have hs : s ∉ tsupport f := fun hs => h ⟨hy,hs⟩
        rw [image_eq_zero_of_notMem_tsupport hs,zero_smul,smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]⟩

include hm hμ in
private lemma doubleDense (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    Dense (Submodule.span ℂ {x : Lp (Lp H 2 μ) 2 m | ∃ (g : Cc Y) (f : Cc G) (a : H),
      ∀ᵐ y ∂m, ⇑(x y) =ᵐ[μ] fun s => g y • f s • a} : Set (Lp (Lp H 2 μ) 2 m)) := by
  let := (isRadon_iff_regular m).mp hm.2.1
  let S := Submodule.span ℂ {x : Lp (Lp H 2 μ) 2 m | ∃ (g : Cc Y) (f : Cc G) (a : H),
      ∀ᵐ y ∂m, ⇑(x y) =ᵐ[μ] fun s => g y • f s • a}
  have hs : Submodule.span ℂ {x : Lp (Lp H 2 μ) 2 m | ∃ (g : Cc Y) (a : Lp H 2 μ),
      ⇑x =ᵐ[m] fun y => g y • a} ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro x ⟨g,a,hg⟩
    have h : MemLp g 2 m := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    let T : Lp H 2 μ →L[ℂ] Lp (Lp H 2 μ) 2 m := tensor m (h.toLp g)
    have e (b) : ⇑(T b) =ᵐ[m] fun y => g y • b := by
      filter_upwards [tensor_ae m (h.toLp g) b,h.coeFn_toLp] with y i j
      change tensor m (h.toLp g) b y = _
      rw [i,j]
    rw [show x = T a from Lp.ext (hg.trans (e a).symm)]
    apply map_mem_closure T.continuous (HaarIntegration.tensorDense μ hμ H a)
    change Submodule.span ℂ _ ≤ S.comap T.toLinearMap
    apply Submodule.span_le.mpr
    rintro b ⟨f,c,hf⟩
    refine Submodule.subset_span (s := {x : Lp (Lp H 2 μ) 2 m | ∃ (g : Cc Y) (f : Cc G) (a : H),
      ∀ᵐ y ∂m, ⇑(x y) =ᵐ[μ] fun s => g y • f s • a}) (a := T b) ⟨g,f,c,?_⟩
    filter_upwards [e b] with y hy
    rw [hy]
    filter_upwards [Lp.coeFn_smul (g y) b,hf] with s i j
    rw [i,Pi.smul_apply,j]
  intro x
  exact S.isClosed_topologicalClosure.closure_subset_iff.mpr hs
    (HaarIntegration.tensorDense m hm (Lp H 2 μ) x)

include hm hμ in
private lemma sectionVector (f : CompactlySupportedContinuousMap (Y × G) H) :
    ∃ x : Lp (Lp H 2 μ) 2 m, ∀ᵐ y ∂m, ⇑(x y) =ᵐ[μ] fun s => f (y,s) := by
  let := (isRadon_iff_regular m).mp hm.2.1
  let := (isRadon_iff_regular μ).mp hμ.2.1
  have hz (y : Y) (s : G) (hs : s ∉ Prod.snd '' tsupport f) : f (y,s) = 0 := by
    by_contra h
    exact hs ⟨(y,s),subset_tsupport f h,rfl⟩
  have hv (y : Y) : MemLp (fun s => f (y,s)) 2 μ :=
    (f.continuous.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (f.hasCompactSupport.image continuous_snd) (hz y))
  let v := fun y => (hv y).toLp _
  have he (y) : ⇑(v y) =ᵐ[μ] fun s => f (y,s) := (hv y).coeFn_toLp
  have hc : Continuous v := sections μ _ v he f.continuous
    (f.hasCompactSupport.image continuous_snd) hz
  have hk : HasCompactSupport v := by
    apply HasCompactSupport.intro (f.hasCompactSupport.image continuous_fst)
    intro y hy
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    refine (he y).trans ?_
    filter_upwards with s
    by_contra h
    exact hy ⟨(y,s),subset_tsupport f h,rfl⟩
  have h : MemLp v 2 m := hc.memLp_of_hasCompactSupport hk
  refine ⟨h.toLp _,?_⟩
  filter_upwards [h.coeFn_toLp] with y i
  rw [i]
  exact he y

include hm hμ in
private lemma productInner (f g : CompactlySupportedContinuousMap (Y × G) H)
    (x y : Lp (Lp H 2 μ) 2 m)
    (hx : ∀ᵐ t ∂m, ⇑(x t) =ᵐ[μ] fun s => f (t,s))
    (hy : ∀ᵐ t ∂m, ⇑(y t) =ᵐ[μ] fun s => g (t,s))
    (u v : Lp H 2 (radonProduct m μ))
    (hu : ⇑u =ᵐ[radonProduct m μ] ⇑f) (hv : ⇑v =ᵐ[radonProduct m μ] ⇑g) :
    ⟪x,y⟫_ℂ = ⟪u,v⟫_ℂ := by
  let : MeasurableSpace (Y × G) := borel (Y × G)
  let : BorelSpace (Y × G) := ⟨rfl⟩
  let k : Cc (Y × G) := ⟨⟨fun z => ⟪f z,g z⟫_ℂ, f.continuous.inner g.continuous⟩,by
    apply HasCompactSupport.intro f.hasCompactSupport
    intro z hz
    change ⟪f z,g z⟫_ℂ = 0
    rw [image_eq_zero_of_notMem_tsupport hz,inner_zero_left]⟩
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ t, ∫ s, k (t,s) ∂μ ∂m := by
      apply integral_congr_ae
      filter_upwards [hx,hy] with t i j
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [i,j] with s a b
      rw [a,b]
      rfl
    _ = ∫ z, k z ∂(radonProduct m μ) :=
      (RadonProduct.integral_identity Y G ℂ m μ hm.2.1 hμ.2.1 k).2.2.2.2.2.2.1.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hu,hv] with z a b
      rw [a,b]
      rfl
end Product
open D11.Ch18 RadonProduct

theorem radon : Spec.radon.{v,w} := by
  intro G _ _ _ _ _ μ hμ Y _ _ _ _ _ m hm H _ _ _
  let : MeasurableSpace (Y × G) := borel (Y × G)
  let : BorelSpace (Y × G) := ⟨rfl⟩
  let d := radonProduct m μ
  let := (isRadon_iff_regular d).mp (radonProduct_law m μ hm.2.1 hμ.2.1).1
  let I := CompactlySupportedContinuousMap (Y × G) H
  choose a ha using fun f : I => sectionVector μ hμ m hm f
  have hb (f : I) : MemLp f 2 d := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  let b := fun f => (hb f).toLp _
  have he (f : I) (x : Lp (Lp H 2 μ) 2 m)
      (hx : ∀ᵐ t ∂m, ⇑(x t) =ᵐ[μ] fun s => f (t,s)) : a f = x := by
    apply Lp.ext
    filter_upwards [ha f,hx] with t i j
    exact Lp.ext (i.trans j.symm)
  have hd := doubleDense μ hμ m hm H
  have h1 : Dense (Submodule.span ℂ (Set.range a) : Set (Lp (Lp H 2 μ) 2 m)) := by
    apply hd.mono
    apply Submodule.span_mono
    rintro x ⟨g,f,c,h⟩
    exact ⟨rectangle g f c,he _ _ h⟩
  have h2 : Dense (Submodule.span ℂ (Set.range b) : Set (Lp H 2 d)) := by
    apply (productDense μ hμ m hm H).mono
    apply Submodule.span_mono
    rintro x ⟨f,h⟩
    exact ⟨f,Lp.ext ((hb f).coeFn_toLp.trans h.symm)⟩
  obtain ⟨J,hJ⟩ := gram a b h1 h2 (fun f g => productInner μ hμ m hm f g _ _
    (ha f) (ha g) _ _ (hb f).coeFn_toLp (hb g).coeFn_toLp)
  refine ⟨hd,J,?_⟩
  intro x g f c h
  have e : J x = b (rectangle g f c) :=
    (congrArg J (he (rectangle g f c) x h).symm).trans (hJ _)
  exact (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp H 2 d => (⇑z : Y × G → H)) e)).trans
    (hb (rectangle g f c)).coeFn_toLp

theorem untwist : Spec.untwist.{v,w,z} := by
  intro G _ _ _ _ _ m B _ β E _ _ _ R q M Q ha he hq
  constructor
  · intro b x
    apply Lp.ext
    filter_upwards [hq (q.val.1 b x),ha b x,(R b).coeFn_compLpL (Q x),hq x]
      with χ i j k l
    rw [i,j,k,l,he]
  · intro S x
    let y := S.compLpL 2 m (Q x)
    have h := hq (Q.symm y)
    rw [Q.apply_symm_apply] at h
    filter_upwards [h,S.coeFn_compLpL (Q x),hq x] with χ i j k
    change y χ = M χ (Q.symm y χ) at i
    change y χ = _ at j
    change Q.symm y χ = _
    rw [← k,← j,i,LinearIsometryEquiv.symm_apply_apply]

end IndexGeometry.AN10.DoubleRegular
