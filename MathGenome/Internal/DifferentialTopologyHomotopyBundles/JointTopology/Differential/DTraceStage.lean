import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Add

noncomputable section
namespace JointTopology.TraceMorse
open SmoothManifolds HandleData MorseData Filter Topology Set
open scoped ContDiff
universe u v

/- Keep the canonical definitions available to downstream Specs and expose
   their implementation bindings in the same way as HandleData. -/
namespace StageData
abbrev Good : StageContracts.GoodType.{u} := @TraceMorse.Good.{u}
abbrev Stage : StageContracts.StageType.{u} := @TraceMorse.Stage.{u}
abbrev rescale : StageContracts.rescaleType.{u} := @TraceMorse.rescale.{u}
end StageData

variable {d n : ℕ} {s : Set (ModelData.Euclidean n)} {t : s}
theorem collar_plot {A : Closed.{u} d} {W : Body.{u} (d+1)} {i : A.X → W.X}
    (c : Collar A.smooth W i) (p : s → A.X) :
    charts A.smooth s p t ↔ charts W.smooth s (i ∘ p) t := by
  let z : Ico (0:ℝ) c.width := ⟨0,le_rfl,c.pos⟩
  let f := fun u => (p u,z)
  rw [show i ∘ p = c.j ∘ f from funext fun u => (c.base (p u)).symm]
  refine Iff.trans ?_ (c.product.2 _ n s f t rfl)
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,.rfl⟩,fun h => h.1⟩
section Affine
open SmoothManifolds
variable {X : Type u} [TopologicalSpace X] {K : ModelKind} {S : Manifold n K X}
  {f : X → ℝ} {k : ℕ} {a b : ℝ} {p : X}


private theorem d_rescale (a b : ℝ) (g : ModelData.Euclidean n → ℝ) :
    fderiv ℝ (rescale a b g) = a • fderiv ℝ g := by
  rw [← fderiv_const_smul_field]
  funext x
  exact fderiv_add_const (f := a • g) b

theorem critical_rescale (a b : ℝ) (hp : IsCritical S f p) : IsCritical S (rescale a b f) p := by
  obtain ⟨c,g,⟨hc,hp,U,o,hu,hg,e⟩,hz⟩ := hp
  refine ⟨c,rescale a b g,⟨hc,hp,U,o,hu,(contDiffOn_const.mul hg).add contDiffOn_const,
    e.mono fun y h => congrArg (fun x => a*x+b) h⟩,?_⟩
  rw [d_rescale, Pi.smul_apply,hz,smul_zero]

theorem critical_rescale_iff (ha : a ≠ 0) (b : ℝ) :
    IsCritical S (rescale a b f) p ↔ IsCritical S f p := by
  refine ⟨fun h => ?_,critical_rescale a b⟩
  have e : rescale a⁻¹ (-(a⁻¹*b)) (rescale a b f) = f := by
    funext x
    simp [rescale,mul_add,ha]
  rw [← e]
  exact critical_rescale _ _ h

private theorem hessian_rescale {c g H} (a b : ℝ) (h : HasHessianIn S f p c g H) :
    HasHessianIn S (rescale a b f) p c (rescale a b g) (a • H) := by
  obtain ⟨⟨⟨hc,hp,U,o,hu,hg,e⟩,hz⟩,rfl⟩ := h
  refine ⟨⟨⟨hc,hp,U,o,hu,(contDiffOn_const.mul hg).add contDiffOn_const,
    e.mono fun y h => congrArg (fun x => a*x+b) h⟩,?_⟩,?_⟩
  · rw [d_rescale, Pi.smul_apply,hz,smul_zero]
  · rw [chartHessian,chartHessian,d_rescale]
    exact (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ g) a) _).symm

theorem index_rescale (ha : 0 < a) (b : ℝ) (h : HasIndex S f p k) :
    HasIndex S (rescale a b f) p k := by
  obtain ⟨c,g,H,h,rfl⟩ := h
  refine ⟨_,_,_,hessian_rescale a b h,?_⟩
  unfold negativeIndex
  have neg (x : ℝ) : a * x < 0 ↔ x < 0 := by simpa using (mul_lt_mul_iff_right₀ ha (b := x) (c := 0))
  simp only [smul_apply,smul_eq_mul,neg]

theorem morse_rescale (ha : 0 < a) (b : ℝ) (h : IsMorse S f) :
    IsMorse S (rescale a b f) := by
  constructor
  · intro p
    have hf : ContinuousAt f p := (continuousAt_pi.mp (h.1 p).1 0)
    refine ⟨continuousAt_pi.mpr (fun _ => (continuousAt_const.mul hf).add continuousAt_const),?_⟩
    intro c hc hp
    obtain ⟨U,o,hu,g,hg,e⟩ := (h.1 p).2 c hc hp
    refine ⟨U,o,hu,fun y i => a * g y i + b,contDiffOn_pi.mpr
      (fun i => (contDiffOn_const.mul (contDiffOn_pi.mp hg i)).add contDiffOn_const),?_⟩
    filter_upwards [e] with y hy
    exact funext fun i => congrArg (fun z => a*z+b) (congrFun hy i)
  · intro p hp
    obtain ⟨c,g,H,hH,hn⟩ := h.2 p ((critical_rescale_iff ha.ne' b).mp hp)
    refine ⟨_,_,_,hessian_rescale a b hH,fun v hv => hn v fun w => ?_⟩
    exact (mul_eq_zero.mp (show a * H v w = 0 from hv w)).resolve_left ha.ne'

theorem regular_of_no_critical (hf : IsSmoothReal S f) (l : ℝ)
    (h : ∀ x, f x = l → ¬ IsCritical S f x) : IsRegularLevel S f l := by
  intro x hx
  obtain ⟨c,hc,he⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,o,hu,g,hg,e⟩ := (hf x).2 c hc he
  have ext : IsChartExtension S f x c (fun z => g z 0) :=
    ⟨hc,he,U,o,hu,contDiffOn_pi.mp hg 0,e.mono fun _ hy => congrFun hy 0⟩
  exact ⟨_,_,ext,fun hz => h x hx ⟨_,_,ext,hz⟩⟩

end Affine

open FiniteRegularity
open private germ_unique smoothAt nearby invariants from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
section
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y}
  {e : X → Y} {x : X} {c : ModelChart n a X} {r : ModelChart n b Y}

private lemma invPlot (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) :
    charts S (modelSet n a) c.symm (c x) :=
  (DGlue.testChart S hc _ _ _ (c.map_target (c.map_source hx))).mpr
    ⟨c.symm.continuousAt (c.map_source hx), univ,isOpen_univ,mem_univ _,id,
      contDiff_id.contDiffOn,(c.open_target.eventually_mem (c.map_source hx)).mono
        fun _ hw => congrArg Subtype.val (c.right_inv hw).symm⟩

private lemma fromPlot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hx : x ∈ c.source)
    (h : ambient f (modelSet n a) c.symm (c x)) :
    ∃ U, IsOpen U ∧ (c x).val ∈ U ∧ ∃ H : ModelData.Euclidean n → E,
      ContDiffOn ℝ ∞ H U ∧ (fun y => H (c y).val) =ᶠ[𝓝 x] f := by
  obtain ⟨U,o,hx',H,hH,eq⟩ := h
  refine ⟨U,o,hx',H,hH,?_⟩
  filter_upwards [(c.continuousAt hx).eventually eq,c.open_source.eventually_mem hx] with y hy hy'
  exact hy.trans (congrArg f (c.left_inv hy'))

private lemma forward (he : openProduct (charts S) (charts T) e) : IsSmooth S T e := by
  intro z
  refine ⟨he.1.continuous.continuousAt,?_⟩
  intro C hc D hd hz hy
  have h := (he.2 _ _ _ _ _ rfl).mp (invPlot hc hz)
  exact fromPlot (f := fun y => (D (e y)).val) hz (h.2 D hd (by
    simp only [Function.comp_apply,C.left_inv hz]; exact hy))

private lemma bij (he : openProduct (charts S) (charts T) e)
    (hc : c ∈ S.smoothStructure.val) (hr : r ∈ T.smoothStructure.val)
    (hx : x ∈ c.source) (hy : e x ∈ r.source) :
    Function.Bijective (chartDerivative c r e x) := by
  let : Nonempty X := ⟨x⟩
  let j := Function.invFun e
  have hj : Function.LeftInverse j e := Function.leftInverse_invFun he.1.injective
  have eq : e ∘ j ∘ r.symm =ᶠ[𝓝 (r (e x))] r.symm := by
    have hm : r.symm (r (e x)) ∈ range e := by rw [r.left_inv hy]; exact mem_range_self _
    exact ((r.symm.continuousAt (r.map_source hy)).eventually
      (he.1.isOpen_range.eventually_mem hm)).mono fun _ h => Function.invFun_eq h
  have h := (he.2 _ _ _ (j ∘ r.symm) _ rfl).mpr ((DGlue.chartsCongr T eq).mpr (invPlot hr hy))
  obtain ⟨V,o,hv,G,hG,eg⟩ := fromPlot (f := fun y => (c (j y)).val) hy
    (h.2 c hc (by simp only [Function.comp_apply,r.left_inv hy,hj x]; exact hx))
  obtain ⟨F,hF,ef⟩ := chartDerivative_exists (⊤ : ℕ∞) (by simp) c r e x
    (((forward he) x).2 c hc r hr hx hy)
  have dg : DifferentiableAt ℝ G (F (c x).val) := by
    rw [ef.eq_of_nhds]
    exact (hG.contDiffAt (o.mem_nhds hv)).differentiableAt (by simp)
  have E := germ_unique hx (dg.hasFDerivAt.comp _ hF) (hasFDerivAt_id _) (by
    filter_upwards [ef,he.1.continuous.continuousAt.eventually eg] with y h1 h2
    exact (congrArg G h1).trans (h2.trans (congrArg (fun p => (c p).val) (hj y))))
  have hi : Function.Injective (chartDerivative c r e x) := by
    intro u w ew
    have z := congrArg (fderiv ℝ G (F (c x).val)) ew
    simpa only [← ContinuousLinearMap.comp_apply,E,ContinuousLinearMap.id_apply] using z
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := (chartDerivative c r e x).toLinearMap)).mp hi⟩

theorem derivatives : StageContracts.derivativesType.{u,v} := by
  intro n X Y _ _ a b S T e g x c r F G he hf hg
  refine ⟨bij he hf.1 hg.1 hf.2.1 hg.2.1,?_⟩
  obtain ⟨U,o,hu,H,hH,eq⟩ := (forward he x).2 c hf.1 r hg.1 hf.2.1 hg.2.1
  have base : H (c x).val = (r (e x)).val := eq.eq_of_nhds
  have sh := hH.contDiffAt (o.mem_nhds hu)
  have sg : ContDiffAt ℝ ∞ G (H (c x).val) := base.symm ▸ smoothAt hg
  have dh := (sh.differentiableAt (by simp)).hasFDerivAt
  have jac : FiniteRegularityData.chartDerivative c r e x = fderiv ℝ H (c x).val :=
    coordinateDerivative_eq c _ x hf.2.1 _ ⟨H,dh,eq⟩
  have grad : (fun q => fderiv ℝ F (c q).val) =ᶠ[𝓝 x]
      fun q => (fderiv ℝ G (H (c q).val)).comp (fderiv ℝ H (c q).val) := by
    have ht := continuous_subtype_val.continuousAt.comp (c.continuousAt hf.2.1)
    filter_upwards [nearby hf, he.1.continuous.continuousAt.eventually (nearby hg),
      ht.preimage_mem_nhds (o.mem_nhds hu), eventually_eventually_nhds.mpr eq] with q hq hq' hv eq'
    change (fun y => H (c y).val) =ᶠ[𝓝 q] (fun y => (r (e y)).val) at eq'
    have sq : ContDiffAt ℝ ∞ G (H (c q).val) := by rw [eq'.eq_of_nhds]; exact smoothAt hq'
    have dq := (hH.contDiffAt (o.mem_nhds hv)).differentiableAt (by simp)
    exact germ_unique hq.2.1 ((smoothAt hq).differentiableAt (by simp)).hasFDerivAt
      (((sq.differentiableAt (by simp)).hasFDerivAt).comp _ dq.hasFDerivAt)
      (hq.2.2.choose_spec.2.2.2.trans ((eq'.fun_comp G).trans
        (hq'.2.2.choose_spec.2.2.2.comp_tendsto he.1.continuous.continuousAt)).symm)
  constructor
  · rw [grad.eq_of_nhds,base,jac]
  · intro hz v w
    have D := (((sg.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
        _ dh).clm_comp ((sh.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have E := germ_unique hf.2.1
      (((smoothAt hf).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt D grad
    unfold chartHessian
    rw [E,jac]
    simp [base,hz]

private lemma extAt {g : X → ℝ} (h : PartitionData.ScalarContDiffAt ⊤ S.smoothStructure.val g x) :
    ∃ c F, IsChartExtension S g x c F := by
  obtain ⟨C,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,o,hu,G,hG,eq⟩ := h.2 C hc hx
  exact ⟨C,fun z => G z 0,hc,hx,U,o,hu,contDiffOn_pi.mp hG 0,eq.mono fun _ h => congrFun h 0⟩

private lemma classify {g : X → ℝ} {F} (hf : IsChartExtension S g x c F) :
    (IsCritical S g x ↔ fderiv ℝ F (c x).val = 0) ∧
    (IsNondegenerateCritical S g x ↔ IsCritical S g x ∧ IsNonsingular (chartHessian F (c x).val)) ∧
    ∀ k, HasIndex S g x k ↔ IsCritical S g x ∧ negativeIndex (chartHessian F (c x).val) = k := by
  have h : IsCritical S g x ↔ fderiv ℝ F (c x).val = 0 := by
    refine ⟨?_,fun hz => ⟨_,_,hf,hz⟩⟩
    rintro ⟨d,G,hg⟩
    exact (Hessian.change S g x c d F G hg hf).1.2
  refine ⟨h,⟨?_,fun ⟨hc,hn⟩ => ⟨_,_,_,⟨⟨hf,h.mp hc⟩,rfl⟩,hn⟩⟩,fun k =>
    ⟨?_,fun ⟨hc,hn⟩ => ⟨_,_,_,⟨⟨hf,h.mp hc⟩,rfl⟩,hn⟩⟩⟩
  · rintro ⟨d,G,_,⟨hg,rfl⟩,hn⟩
    exact ⟨⟨_,_,hg⟩,(Hessian.change S g x c d F G hg hf).2.2.2.mpr hn⟩
  · rintro ⟨d,G,_,⟨hg,rfl⟩,hn⟩
    exact ⟨⟨_,_,hg⟩,(Hessian.change S g x c d F G hg hf).2.2.1.trans hn⟩

theorem transfer : StageContracts.transferType.{u,v} := by
  intro n X Y _ _ a b S T e g x he hg
  have hs := forward he x
  have hf : PartitionData.ScalarContDiffAt ⊤ S.smoothStructure.val (g ∘ e) x := by
    refine ⟨hg.1.comp hs.1,?_⟩
    intro c hc hx
    obtain ⟨r,hr,hy⟩ := T.smoothStructure.property.1.1 (e x)
    obtain ⟨V,o,hv,H,hH,eh⟩ := hs.2 c hc r hr hx hy
    obtain ⟨U,p,hu,G,hG,eg⟩ := hg.2 r hr hy
    refine ⟨V ∩ H ⁻¹' U,hH.continuousOn.isOpen_inter_preimage o p,⟨hv,?_⟩,G ∘ H,
      hG.comp (hH.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
    · change H (c x).val ∈ U
      rwa [eh.eq_of_nhds]
    · exact (eh.fun_comp G).trans (eg.comp_tendsto hs.1)
  obtain ⟨c,F,hF⟩ := extAt hf
  obtain ⟨r,G,hG⟩ := extAt hg
  obtain ⟨hb,hd,hess⟩ := derivatives he hF hG
  let J := FiniteRegularityData.chartDerivative c r e x
  have crit : IsCritical S (g ∘ e) x ↔ IsCritical T g (e x) := by
    rw [(classify hF).1,(classify hG).1,hd]
    refine ⟨fun h => ?_,fun h => by rw [h]; rfl⟩
    ext v
    obtain ⟨w,rfl⟩ := hb.2 v
    exact DFunLike.congr_fun h w
  refine ⟨hf,crit,?_,?_⟩
  all_goals
    try intro k
    first | rw [(classify hF).2.1,(classify hG).2.1,crit]
          | rw [(classify hF).2.2,(classify hG).2.2,crit]
    apply and_congr_right
    intro hc
    let E := LinearEquiv.ofBijective J.toLinearMap hb
    have eq := hess ((classify hG).1.mp hc)
    have l := invariants E (H := chartHessian F (c x).val) (K := chartHessian G (r (e x)).val) eq
    have m := invariants E.symm (H := chartHessian G (r (e x)).val) (K := chartHessian F (c x).val)
      (fun v w => by
        have z : ∀ v w, chartHessian F (c x).val v w = chartHessian G (r (e x)).val (E v) (E w) := eq
        rw [z,E.apply_symm_apply,E.apply_symm_apply])
    first | exact ⟨m.2,l.2⟩ | rw [le_antisymm l.1 m.1]
end

private lemma push {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {S : Manifold d a X} {T : Manifold d b Y} {e : X → Y}
    (he : IsSmooth S T e) {f : s → X} (hf : charts S s f t) :
    charts T s (e ∘ f) t := by
  refine ⟨(he _).1.comp hf.1,fun r hr hy => ?_⟩
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (f t)
  obtain ⟨U,o,hu,G,hG,eg⟩ := (he _).2 c hc r hr hx hy
  obtain ⟨V,p,hv,H,hH,eh⟩ := hf.2 c hc hx
  refine ⟨V ∩ H ⁻¹' U,hH.continuousOn.isOpen_inter_preimage p o,⟨hv,?_⟩,G ∘ H,
    hG.comp (hH.mono inter_subset_left) (fun _ ht => ht.2), (eh.fun_comp G).trans
      (eg.comp_tendsto hf.1)⟩
  change H t.val ∈ U
  rwa [eh.eq_of_nhds]

theorem rename : StageContracts.renameType.{u,v} := by
  rintro d W Y B ks e ⟨hw,hs,hb,h,hm,hr,h0,h1,hn,c,ho,hi,hc⟩ ⟨he,j,hj,hl,hk⟩
  let D : MapData.Diffeomorph W.smooth.smoothStructure.val Y.smooth.smoothStructure.val :=
    ⟨⟨e,j,hl,hk⟩,he,hj⟩
  have bd (x) : e x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth :=
    diffeomorph_boundary_iff W.smooth Y.smooth D x
  have bj (y) : j y ∈ boundary W.smooth ↔ y ∈ boundary Y.smooth := by rw [← bd,hk y]
  have im (y) : y ∈ e '' B ↔ j y ∈ B := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [hl x]
    · exact fun hy => ⟨_,hy,hk y⟩
  have op : openProduct (charts Y.smooth) (charts W.smooth) j := by
    refine ⟨D.toHomeomorph.symm.isOpenEmbedding,fun y n s f t _ => ⟨push hj,fun hf => ?_⟩⟩
    have eq : e ∘ j ∘ f = f := funext fun z => hk (f z)
    exact eq ▸ push he hf
  have tr (y) := transfer (x := y) op (hm.1 (j y))
  refine ⟨Function.Surjective.compactSpace D.toHomeomorph.continuous hk.surjective,?_,?_,
    h ∘ j,⟨fun y => (tr y).1,fun y hy => (tr y).2.2.1.mpr
      (hm.2 _ ((tr y).2.1.mp hy))⟩,fun y => hr _,?_,?_,?_,e ∘ c,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (bd x).mpr (hs hx)
  · let J : boundary Y.smooth → boundary W.smooth := fun y => ⟨j y,(bj _).mpr y.property⟩
    have H : Continuous J :=
      (op.1.continuous.comp continuous_subtype_val).subtype_mk _
    exact (show J ⁻¹' (Subtype.val ⁻¹' B) = Subtype.val ⁻¹' (e '' B) from
      Set.ext fun y => (im y).symm) ▸ hb.preimage H
  · ext y
    rw [im,← h0]
    rfl
  · ext y
    change j y ∈ level h 1 ↔ y ∈ boundary Y.smooth ∧ y ∉ e '' B
    rw [h1,Set.mem_sdiff,bj,im]
  · exact fun y hy hp => hn _ ((bj y).mpr hy) ((tr y).2.1.mp hp)
  · simpa only [Function.comp_def,hl _] using
      (show StrictMono (h ∘ c) from ho)
  · intro i
    apply (tr _).2.2.2 _ |>.mpr
    rw [Function.comp_apply,hl _]
    exact hi i
  · intro y
    rw [(tr y).2.1,hc]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(congrArg e hi).trans (hk y)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(hl _).symm⟩

open InteriorInverse
open private model_right_inverse_preserves_interior from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary

private abbrev E := ModelData.Euclidean

-- A chart on the product has a smooth ambient inverse on the image of the
-- strip. Its left inverse identity suffices even at either endpoint.
private lemma stripDerivative {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {c : ModelChart n a X} {x : X} (hx : x ∈ c.source)
    {F G : E n → E n} (hf : ContDiffAt ℝ ∞ F (c x).val)
    (hg : ContDiffAt ℝ ∞ G (F (c x).val))
    (eq : (fun y => G (F (c y).val)) =ᶠ[𝓝 x] fun y => (c y).val) :
    Function.Surjective (fderiv ℝ F (c x).val) := by
  have h := germ_unique hx (((hg.differentiableAt (by simp)).hasFDerivAt).comp _
    (hf.differentiableAt (by simp)).hasFDerivAt) (hasFDerivAt_id _) eq
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ F (c x).val).toLinearMap)).mp
  intro u w e
  have t := congrArg (fderiv ℝ G (F (c x).val))
    (show fderiv ℝ F (c x).val u = fderiv ℝ F (c x).val w from e)
  simpa only [← ContinuousLinearMap.comp_apply,h,ContinuousLinearMap.id_apply] using t

private lemma endBoundary {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : Manifold n a X} {f : X → ℝ} {x : X}
    (hs : PartitionData.ScalarContDiffAt ⊤ S.smoothStructure.val f x)
    (hn : ¬ IsCritical S f x) (hr : ∀ y, f y ∈ Icc (0:ℝ) 1)
    (h : f x = 0 ∨ f x = 1) : x ∈ boundary S := by
  obtain ⟨c,F,hf⟩ := extAt hs
  by_contra hb
  have hx : x ∈ (ambientChart c).source :=
    ⟨hf.2.1,not_not.mp (mt (mem_modelFace_iff_not_mem_interior (c x)).mpr
      fun H => hb ⟨c,hf.1,hf.2.1,H⟩)⟩
  let C := ambientChart c
  have eq := hf.2.2.choose_spec.2.2.2
  have he : ∀ᶠ z in 𝓝 (C x), F z ∈ Icc (0:ℝ) 1 := by
    have t : Tendsto C.symm (𝓝 (C x)) (𝓝 x) := by
      simpa only [C.left_inv hx] using (C.symm.continuousAt (C.map_source hx)).tendsto
    filter_upwards [t.eventually eq,C.open_target.eventually_mem (C.map_source hx)] with z hz hm
    change F (C (C.symm z)) = f (C.symm z) at hz
    rw [C.right_inv hm] at hz
    rw [hz]
    exact hr _
  apply hn
  refine ⟨c,F,hf,IsLocalExtr.fderiv_eq_zero ?_⟩
  rcases h with h|h
  · exact Or.inl (he.mono fun z hz => (eq.eq_of_nhds.trans h).le.trans hz.1)
  · exact Or.inr (he.mono fun z hz => hz.2.trans (eq.eq_of_nhds.trans h).ge)

section Product
variable {L : Closed.{u} d} {W : Body.{u} (d+1)}
  {i : L.X × unitInterval → W.X} {j : W.X → L.X × unitInterval}

private lemma productPlot (hi : initialProduct L W i) (hj : Function.RightInverse j i)
    {x : W.X} {c : ModelChart (d+1) W.kind W.X}
    (hc : c ∈ W.smooth.smoothStructure.val) (hx : x ∈ c.source) :
    pair (charts L.smooth) (ambient Subtype.val) _ (j ∘ c.symm) (c x) := by
  apply (hi.1.2 _ _ _ _ _ rfl).mpr
  rw [show i ∘ j ∘ c.symm = c.symm from funext fun _ => hj _]
  exact invPlot hc hx

private lemma productSmooth (hi : initialProduct L W i) (hj : Function.RightInverse j i)
    (cj : Continuous j) : IsSmoothReal W.smooth (fun x => (j x).2.val) := by
  intro x
  refine ⟨continuousAt_pi.mpr fun _ =>
    (continuous_subtype_val.comp (continuous_snd.comp cj)).continuousAt,?_⟩
  intro c hc hx
  obtain ⟨U,o,hu,F,hF,e⟩ := fromPlot (f := fun x => (j x).2.val) hx (productPlot hi hj hc hx).2
  exact ⟨U,o,hu,fun y _ => F y,contDiffOn_pi.mpr (fun _ => hF),
    e.mono fun _ he => funext fun _ => he⟩

private lemma stripInverse (hi : initialProduct L W i) (hj : Function.RightInverse j i)
    (cj : Continuous j) {x : W.X} {c : ModelChart (d+1) W.kind W.X}
    (hc : c ∈ W.smooth.smoothStructure.val) (hx : x ∈ c.source)
    {r : ModelChart d L.kind L.X} (hr : r ∈ L.smooth.smoothStructure.val)
    (hy : (j x).1 ∈ (ambientChart r).source)
    (H : (E d × ℝ) ≃L[ℝ] E (d+1))
    {F : E (d+1) → E (d+1)}
    (eq : (fun y => F (c y).val) =ᶠ[𝓝 x] fun y => H ((r (j y).1).val,(j y).2.val)) :
    ∃ G : E (d+1) → E (d+1), ContDiffAt ℝ ∞ G (F (c x).val) ∧
      ((fun y => G (F (c y).val)) =ᶠ[𝓝 x] fun y => (c y).val) ∧
      ((j x).2.val ∈ Ioo (0:ℝ) 1 → ∀ᶠ z in 𝓝 (F (c x).val), G z ∈ modelSet (d+1) W.kind) := by
  let R := ambientChart r
  let s := {z : E (d+1) | (H.symm z).2 ∈ unitInterval}
  let p : W.X → s := fun y => ⟨H (R (j y).1,(j y).2.val),by
    simp only [s,mem_ofPred_eq,H.symm_apply_apply]; exact (j y).2.property⟩
  let f : s → L.X × unitInterval := fun z =>
    (R.symm (H.symm z.val).1,⟨(H.symm z.val).2,z.property⟩)
  have fp (y) (h : (j y).1 ∈ R.source) : f (p y) = j y := by
    apply Prod.ext
    · change R.symm (H.symm (H (R (j y).1,(j y).2.val))).1 = _
      rw [H.symm_apply_apply,R.left_inv h]
    · apply Subtype.ext
      exact congrArg Prod.snd (H.symm_apply_apply _)
  have ex : i (f (p x)) = x := by rw [fp x hy,hj x]
  have ht : (H.symm (p x).val).1 ∈ R.target := by
    simp only [p,H.symm_apply_apply]; exact R.map_source hy
  have ct : ContinuousAt (fun z : s => (H.symm z.val).1) (p x) :=
    (continuous_fst.comp (H.symm.continuous.comp continuous_subtype_val)).continuousAt
  have plot : charts W.smooth s (i ∘ f) (p x) := by
    apply (hi.1.2 _ _ _ _ _ rfl).mp
    refine ⟨(DGlue.testChart L.smooth hr s (Prod.fst ∘ f) (p x) (show (f (p x)).1 ∈ r.source by
      rw [fp x hy]; exact hy.1)).mpr ⟨(R.symm.continuousAt ht).comp (f := fun z : s => (H.symm z.val).1) ct,
      univ,isOpen_univ,mem_univ _,fun z => (H.symm z).1,H.symm.contDiff.contDiffOn.fst,?_⟩,
      univ,isOpen_univ,mem_univ _,fun z => (H.symm z).2,H.symm.contDiff.contDiffOn.snd,.rfl⟩
    exact (ct.eventually (R.open_target.eventually_mem ht)).mono fun _ hz => (R.right_inv hz).symm
  obtain ⟨U,o,hu,G,hG,e⟩ := plot.2 c hc (by rw [Function.comp_apply,ex]; exact hx)
  have cu := (continuous_fst.comp cj).continuousAt (x := x)
  have cp : ContinuousAt p x := IsInducing.subtypeVal.continuousAt_iff.mpr
    (H.continuous.continuousAt.comp ((R.continuousAt hy).comp (f := Prod.fst ∘ j) cu |>.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp cj)).continuousAt))
  have ep : F (c x).val = (p x).val := eq.eq_of_nhds
  refine ⟨G,ep.symm ▸ hG.contDiffAt (o.mem_nhds hu),?_,?_⟩
  · filter_upwards [eq,cp.eventually e,cu.eventually (R.open_source.eventually_mem hy)] with y ey ez h
    change G (p y).val = (c (i (f (p y)))).val at ez
    rw [fp y h,hj y] at ez
    exact (congrArg G ey).trans ez
  · intro h
    rw [ep]
    have hm : s ∈ 𝓝 (p x).val := by
      have hi' : (H.symm (p x).val).2 ∈ Ioo (0:ℝ) 1 := by simpa only [p,H.symm_apply_apply]
      exact (continuous_snd.comp H.symm.continuous).continuousAt.preimage_mem_nhds
        (mem_of_superset (isOpen_Ioo.mem_nhds hi') Ioo_subset_Icc_self)
    rw [← nhdsWithin_eq_nhds.mpr hm,← map_nhds_subtype_val (p x)]
    exact eventually_map.mpr (e.mono fun z hz => by rw [show G z.val = (c (i (f z))).val from hz]; exact (c (i (f z))).property)

private lemma productRegular (hi : initialProduct L W i) (hj : Function.RightInverse j i)
    (cj : Continuous j) (x : W.X) :
    (¬ IsCritical W.smooth (fun y => (j y).2.val) x) ∧
    ((j x).2.val ∈ Ioo (0:ℝ) 1 → x ∉ boundary W.smooth) := by
  obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 x
  obtain ⟨r,hr,hy⟩ := L.smooth.smoothStructure.property.1.1 (j x).1
  have ha : (j x).1 ∈ (ambientChart r).source :=
    ⟨hy,not_not.mp (mt (mem_modelFace_iff_not_mem_interior (r (j x).1)).mpr
      fun h => L.closed.2.subset (show (j x).1 ∈ boundary L.smooth from ⟨r,hr,hy,h⟩))⟩
  have hp := productPlot hi hj hc hx
  obtain ⟨U,o,hu,A,hA,ea⟩ := fromPlot (f := fun y => (r (j y).1).val) hx
    (hp.1.2 r hr (by simp only [Function.comp_apply,c.left_inv hx]; exact hy))
  obtain ⟨V,p,hv,B,hB,eb⟩ := fromPlot (f := fun y => (j y).2.val) hx hp.2
  let H : (E d × ℝ) ≃L[ℝ] E (d+1) :=
    ((LinearEquiv.prodComm ℝ (E d) ℝ).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin (d+1) => ℝ))).toContinuousLinearEquiv
  let F := fun z => H (A z,B z)
  have sf : ContDiffAt ℝ ∞ F (c x).val :=
    H.contDiff.contDiffAt.comp _ ((hA.contDiffAt (o.mem_nhds hu)).prodMk
      (hB.contDiffAt (p.mem_nhds hv)))
  have eq : (fun y => F (c y).val) =ᶠ[𝓝 x] fun y => H ((r (j y).1).val,(j y).2.val) := by
    filter_upwards [ea,eb] with y e f
    exact congrArg H (Prod.ext e f)
  obtain ⟨G,sg,inv,op⟩ := stripInverse hi hj cj hc hx hr ha H eq
  constructor
  · intro h
    let P := (ContinuousLinearMap.snd ℝ (E d) ℝ).comp H.symm.toContinuousLinearMap
    have ext : IsChartExtension W.smooth (fun y => (j y).2.val) x c (P ∘ F) := by
      have hd : ContDiffOn ℝ ∞ F (U ∩ V) :=
        H.contDiff.comp_contDiffOn ((hA.mono inter_subset_left).prodMk (hB.mono inter_subset_right))
      refine ⟨hc,hx,U ∩ V,o.inter p,⟨hu,hv⟩,P.contDiff.comp_contDiffOn hd,?_⟩
      exact eq.mono fun y h => (congrArg P h).trans (congrArg Prod.snd (H.symm_apply_apply ((r (j y).1).val,(j y).2.val)))
    have hz := (classify ext).1.mp h
    rw [(P.hasFDerivAt.comp _ (sf.differentiableAt (by simp)).hasFDerivAt).fderiv] at hz
    obtain ⟨z,hz'⟩ := stripDerivative hx sf sg inv (H (0,1))
    have bad : P (fderiv ℝ F (c x).val z) = 0 := DFunLike.congr_fun hz z
    rw [hz'] at bad
    exact one_ne_zero ((congrArg Prod.snd (H.symm_apply_apply (0,1))).symm.trans bad)
  · intro h hb
    let z : ModelSpace (d+1) .euclidean := ⟨F (c x).val,mem_univ _⟩
    apply (mem_modelFace_iff_not_mem_interior (c x)).mp
      ((intrinsicBoundary_iff_chart W.smooth c hc x hx).mp hb)
    refine model_right_inverse_preserves_interior z (c x) (F := G) (G := F)
      (sg.differentiableAt (by simp)) (sf.differentiableAt (by simp)) inv.eq_of_nhds rfl ?_
      ((continuous_subtype_val.continuousAt (x := z)).eventually (p := fun v => G v ∈ modelSet (d+1) W.kind) (op h)) ?_
    · have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        simpa only [c.left_inv hx] using (c.symm.continuousAt (c.map_source hx)).tendsto
      filter_upwards [ht.eventually inv,c.open_target.eventually_mem (c.map_source hx)] with y hy h'
      change G (F (c (c.symm y)).val) = (c (c.symm y)).val at hy
      rwa [c.right_inv h'] at hy
    · change _ ∈ interior (univ : Set (E (d+1)))
      rw [interior_univ]; exact mem_univ _
end Product

theorem start : StageContracts.startType.{u} := by
  intro d L W i hi
  let e := Equiv.ofBijective i ⟨hi.1.1.injective,hi.2⟩
  let j := e.symm
  have hj : Function.RightInverse j i := e.apply_symm_apply
  have cj : Continuous j := hi.1.1.isEmbedding.continuous_iff.mpr
    (continuous_id.congr fun y => (hj y).symm)
  let h := fun x => (j x).2.val
  have sm : IsSmoothReal W.smooth h := productSmooth hi hj cj
  have reg := productRegular hi hj cj
  have hr (x) : h x ∈ Icc (0:ℝ) 1 := (j x).2.property
  have bd (x) : x ∈ boundary W.smooth ↔ h x = 0 ∨ h x = 1 := by
    refine ⟨fun hx => ?_,endBoundary (sm x) (reg x).1 hr⟩
    by_contra! hn
    exact (reg x).2 ⟨(hr x).1.lt_of_ne hn.1.symm,(hr x).2.lt_of_ne hn.2⟩ hx
  have zero : level h 0 = i '' {p | p.2 = 0} := by
    ext x
    constructor
    · exact fun hx => ⟨j x,Subtype.ext hx,hj x⟩
    · rintro ⟨p,hp,rfl⟩
      change (e.symm (e p)).2.val = 0
      rw [e.symm_apply_apply,show p.2 = 0 from hp]
      rfl
  rw [← zero]
  let : CompactSpace L.X := L.closed.1
  refine ⟨Function.Surjective.compactSpace hi.1.1.continuous hi.2,
    fun x hx => (bd x).mpr (.inl hx),?_,h,⟨sm,fun x hx => ((reg x).1 hx).elim⟩,
    hr,rfl,?_,fun x _ => (reg x).1,Fin.elim0,?_,?_,?_⟩
  · have ch : Continuous (fun x : boundary W.smooth => h x) :=
      (continuous_subtype_val.comp (continuous_snd.comp cj)).comp continuous_subtype_val
    refine ⟨isClosed_eq ch continuous_const,?_⟩
    have eq : (Subtype.val : boundary W.smooth → W.X) ⁻¹' level h 0 =
        {x : boundary W.smooth | h x.val ≠ 1} := by
      ext x
      change h x.val = 0 ↔ h x.val ≠ 1
      exact ⟨fun hx => by rw [hx]; exact zero_ne_one,fun hx => ((bd x).mp x.property).resolve_right hx⟩
    rw [eq]
    exact isOpen_ne_fun ch continuous_const
  · ext x
    change h x = 1 ↔ x ∈ boundary W.smooth ∧ h x ≠ 0
    rw [bd]
    exact ⟨fun hx => ⟨.inr hx,by rw [hx]; exact one_ne_zero⟩,fun hx => hx.1.resolve_left hx.2⟩
  · exact fun i => Fin.elim0 i
  · exact fun i => Fin.elim0 i
  · exact fun x => ⟨fun hx => ((reg x).1 hx).elim,fun ⟨i,_⟩ => Fin.elim0 i⟩

end JointTopology.TraceMorse
