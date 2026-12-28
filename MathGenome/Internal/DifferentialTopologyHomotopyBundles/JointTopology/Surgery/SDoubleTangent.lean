import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDoubleTangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Tangent

noncomputable section
namespace JointTopology.DoubleTangent
open HandleData GlueData SmoothManifolds ModelData DifferentialData Set Filter Topology
  C3_1 C3_1.Time DGlue
universe u
variable {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {a b : ModelKind}
set_option maxHeartbeats 600000

lemma restrictEmbedding (S : Manifold n a X) (T : Manifold n b Y) (f : X → Y)
    (hf : IsSmoothEmbedding S T f) : Restricts S T f := by
  choose L hL using embeddingEquiv S T f hf
  refine ⟨hf.1,L,hL,?_⟩
  intro c hc d hd x hx hy
  obtain ⟨U,hU,hu,H,hH,e⟩ := (hf.1 x).2 c hc d hd hx hy
  let A := fderiv ℝ H
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) A (c x).val :=
    (hH.contDiffAt (hU.mem_nhds hu)).fderiv_right (by simp)
  have key (y : X) (h : y ∈ c.source) (k : f y ∈ d.source) (t : (c y).val ∈ U)
      (q : (fun z => H (c z).val) =ᶠ[𝓝 y] fun z => (d (f z)).val)
      (E F) (hE : IsChartCoordinates S y c E) (hF : IsChartCoordinates T (f y) d F) :
      A (c y).val = (E.symm.trans ((L y).trans F)).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext v : 1
    have w := differential_jacobian S T f hf.1 y _ (hL y) c d hc hd h k E F hE hF
      U H hU t hH q (E.symm v)
    rw [LinearEquiv.apply_symm_apply] at w
    exact w.symm
  have inv : (A (c x).val).IsInvertible :=
    ⟨_,(key x hx hy hu e _ _ (coordinateDerivationEquiv_isChartCoordinates S x c hc hx)
      (coordinateDerivationEquiv_isChartCoordinates T (f x) d hd hy)).symm⟩
  refine ⟨A,ContinuousLinearMap.inverse ∘ A,ha,inv.contDiffAt_map_inverse.comp _ ha,?_⟩
  have cc := continuousAt_subtype_val.comp (c.continuousAt hx)
  filter_upwards [c.open_source.eventually_mem hx,(hf.1 x).1.eventually
    (d.open_source.eventually_mem hy),cc.eventually (hU.eventually_mem hu),
    eventually_eventually_nhds.mpr e] with y h k t q
  intro E F hE hF
  rw [Function.comp_apply,key y h k t q E F hE hF,ContinuousLinearMap.inverse_equiv]
  constructor
  · intro v
    change F (L y v) = F (L y (E.symm (E v)))
    rw [LinearEquiv.symm_apply_apply]
  · intro w
    change E ((L y).symm w) = E ((L y).symm (F.symm (F w)))
    rw [LinearEquiv.symm_apply_apply]

theorem copies : copiesType.{u} := by
  intro n D Q
  obtain ⟨k,S,hi,hj,l,r,p,b,_⟩ := DGlue.glue D Q
  exact ⟨k,S,hi,hj,l,r,p,b,restrictEmbedding _ _ _ hi,restrictEmbedding _ _ _ hj⟩

lemma ofMatches {S : Manifold n a X} {T : Manifold n b Y} {f : X → Y}
    (h : IsEmbedding f) (e : ∀ x, matchesAt (charts S) (charts T) f x) :
    Restricts S T f :=
  restrictEmbedding _ _ _ (embeddingOfMatches h (smoothOfMatches h.continuous e) e)

theorem zero : DoubleTangent.zeroType.{u} := by
  intro W hw
  obtain ⟨_,S,b,l,r,_⟩ := DGlue.zero W W hw hw
  exact ⟨S,b,ofMatches l.1.isEmbedding l.2,ofMatches r.1.isEmbedding r.2⟩

variable {B : Base n X} {S : Bulk n X}

lemma fstSmooth (h : Covers B S) : IsSmooth S B Prod.fst := by
  intro p
  obtain ⟨c,hc,b,hp⟩ := patches B p
  apply (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
    B.smoothStructure.property.1 Prod.fst p).mpr
  refine ⟨continuous_fst.continuousAt,_,h c hc b,c,hc,hp,((patch_source _ _ _).mp hp).1,
    univ,isOpen_univ,mem_univ _,fun z i => z i.castSucc,?_,?_⟩
  · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mp contDiffOn_id i.castSucc
  · exact Eventually.of_forall fun q => funext (Time.first c b q)

lemma productLinear (h : Covers B S) (x : X) :
    ∃ P : (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace S (slice 0 x),
      IsDifferential B S (slice 0) x (P.toLinearMap.comp (LinearMap.inl ℝ _ _)) ∧
      ∀ c ∈ B.smoothStructure.val, x ∈ c.source →
        ∀ E F, IsChartCoordinates B x c E → IsChartCoordinates S (slice 0 x) (patch c false) F →
          ∀ v t, (∀ j : Fin n, F (P (v,t)) j.castSucc = E v j) ∧
            F (P (v,t)) (Fin.last n) = t := by
  let p := (x,(0 : unitInterval))
  obtain ⟨g,hg⟩ := clock_exists h p
  obtain ⟨D,hD,_⟩ := differential_exists S B Prod.fst (fstSmooth h) p
  let dt : TangentSpace S p →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.val g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A := D.prod dt
  have coord (c : Ch n X) (E F) (hE : IsChartCoordinates B x c E)
      (hF : IsChartCoordinates S p (patch c false) F) (w : TangentSpace S p) :
      (∀ i : Fin n, F w i.castSucc = E (A w).1 i) ∧ F w (Fin.last n) = (A w).2 := by
    refine ⟨?_,(rate hg F hF w).symm⟩
    obtain ⟨z,hz,ez⟩ := hF
    obtain ⟨y,hy,ey⟩ := hE
    intro i
    rw [ez]
    refine Eq.trans ?_ (ey (D w) i).symm
    symm
    apply hD w _ _ (fun t => (c t).val i) (hy i).symm
    rw [hz]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun q => (Time.first c false q i).symm)
  obtain ⟨c,hc,hx⟩ := B.smoothStructure.property.1.1 x
  have hp : p ∈ (patch c false).source :=
    (patch_source _ _ _).mpr ⟨hx,(zero_lt_one : (0 : ℝ) < 1)⟩
  let E := coordinateDerivationEquiv B x c hc hx
  let F := coordinateDerivationEquiv S p _ (h c hc false) hp
  have hE := coordinateDerivationEquiv_isChartCoordinates B x c hc hx
  have hF := coordinateDerivationEquiv_isChartCoordinates S p _ (h c hc false) hp
  have co := coord c E F hE hF
  have inj : Function.Injective A := by
    intro v w eq
    apply F.injective
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [(co v).2,(co w).2,eq]
    · rw [(co v).1,(co w).1,eq]
  have sur : Function.Surjective A := by
    rintro ⟨v,t⟩
    let z : ModelData.Euclidean (n+1) := Fin.snoc (α := fun _ => ℝ) (E v) t
    refine ⟨F.symm z,Prod.ext (E.injective ?_) ?_⟩
    · ext j
      rw [← (co _).1,show F (F.symm z) = z from F.apply_symm_apply _]
      exact Fin.snoc_castSucc ..
    · rw [← (co _).2,show F (F.symm z) = z from F.apply_symm_apply _]
      exact Fin.snoc_last ..
  let P := (LinearEquiv.ofBijective A ⟨inj,sur⟩).symm
  have ap (v) : A (P v) = v := P.symm_apply_apply v
  refine ⟨P,?_,?_⟩
  · obtain ⟨L,hL,_⟩ := differential_exists B S (slice 0) (slice_smooth h 0) x
    suffices P.toLinearMap.comp (LinearMap.inl ℝ _ _) = L by erw [this]; exact hL
    apply LinearMap.ext
    intro v
    change P (v,0) = L v
    apply F.injective
    erw [slice_coords (p := p) E F hE hF L hL v]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [(co _).2,ap,hor_last]
    · rw [(co _).1,ap,hor_first]
  · intro d _ _ U V hu hv v t
    have eq := coord d U V hu hv (P (v,t))
    rw [ap] at eq
    exact eq

lemma rescaledPlots (h : Covers B S) {r w : ℝ} (hr : 0 < r)
    (g : unitInterval → Ico (0 : ℝ) w) (hg : ∀ t, (g t).val = r * t.val)
    {k : ℕ} (s : Set (ModelData.Euclidean k)) (f : s → X × unitInterval) (x : s) :
    charts S s f x ↔ pair (charts B) (ambient Subtype.val) s
      ((Prod.map id g) ∘ f) x := by
  obtain ⟨c,hc,b,hp⟩ := patches B (f x)
  have hx := ((patch_source _ _ _).mp hp).1
  constructor
  · intro hf
    obtain ⟨U,hU,hu,F,hF,eF⟩ := hf.2 _ (h c hc b) hp
    refine ⟨smoothPlots (fstSmooth h) hf,U,hU,hu,
      fun y => r * (if b then 1 - F y (Fin.last n) else F y (Fin.last n)),?_,?_⟩
    · have hl := contDiffOn_pi.mp hF (Fin.last n)
      cases b
      · exact contDiffOn_const.mul hl
      · exact contDiffOn_const.mul (contDiffOn_const.sub hl)
    · filter_upwards [eF] with y hy
      change F y.val = (patch c b (f y)).val at hy
      change _ = (g (f y).2).val
      rw [hy,Time.last,hg]
      cases b <;> simp
  · rintro ⟨(hf : charts B s (Prod.fst ∘ f) x),U,hU,hu,F,hF,eF⟩
    have eq : (fun y : s => F y.val / r) =ᶠ[𝓝 x] fun y => (f y).2.val := by
      filter_upwards [eF] with y hy
      change F y.val = (g (f y).2).val at hy
      rw [hy,hg,mul_div_cancel_left₀ _ hr.ne']
    have ct : ContinuousAt (Prod.snd ∘ f) x :=
      IsInducing.subtypeVal.continuousAt_iff.mpr
        ((((hF.div_const r).contDiffAt (hU.mem_nhds hu)).continuousAt.comp
          continuous_subtype_val.continuousAt).congr eq)
    obtain ⟨V,hV,hv,G,hG,eG⟩ := hf.2 c hc hx
    apply (testChart S (h c hc b) s f x hp).mpr
    let T := fun y => if b then 1 - F y / r else F y / r
    have ht : ContDiffOn ℝ (⊤ : ℕ∞) T U := by
      unfold T
      cases b
      · exact hF.div_const r
      · exact contDiffOn_const.sub (hF.div_const r)
    refine ⟨hf.1.prodMk_nhds ct,V ∩ U,hV.inter hU,⟨hv,hu⟩,
      fun y => Fin.snoc (α := fun _ => ℝ) (G y) (T y),contDiffOn_pi.mpr ?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using ht.mono (inter_subset_right (s := V))
      · simpa only [Fin.snoc_castSucc] using
          (contDiffOn_pi.mp hG j).mono (inter_subset_left (t := U))
    · filter_upwards [eG,eq] with y hy et
      change G y.val = (c (f y).1).val at hy
      change _ = (patch c b (f y)).val
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last,Time.last]
        unfold T
        rw [et]
      · rw [Fin.snoc_castSucc,Time.first,hy]

private lemma transport {W : Body.{u} (n+1)} {i j : X → W.X} (e : i = j)
    (D : ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace W.smooth (i x))
    (h : ∀ x, IsDifferential B W.smooth i x ((D x).toLinearMap.comp (LinearMap.inl ℝ _ _))) :
    let R : ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace W.smooth (j x) := e ▸ D
    ∀ x, IsDifferential B W.smooth j x ((R x).toLinearMap.comp (LinearMap.inl ℝ _ _)) := by
  subst j
  exact h

theorem split : splitType.{u} := by
  intro n X _ B W i J
  obtain ⟨r,hr,hw⟩ := exists_between J.pos
  let g : unitInterval → Ico (0 : ℝ) J.width := fun t =>
    ⟨r * t.val,mul_nonneg hr.le t.property.1,
      (mul_le_of_le_one_right hr.le t.property.2).trans_lt hw⟩
  have hg : IsEmbedding g := by
    have ht : IsEmbedding (Subtype.val ∘ g) :=
      (Homeomorph.mulLeft₀ r hr.ne').isEmbedding.comp
        (IsEmbedding.subtypeVal (p := fun t => t ∈ unitInterval))
    exact IsEmbedding.of_comp (IsInducing.subtypeVal.continuous_iff.mpr ht.continuous)
      continuous_subtype_val ht
  obtain ⟨S,h⟩ := covers_exists B
  choose P hp hc using productLinear h
  let f : X × unitInterval → W.X := J.j ∘ Prod.map id g
  have base : f ∘ slice 0 = i := by
    funext x
    have e : g 0 = ⟨0,le_rfl,J.pos⟩ := Subtype.ext (mul_zero r)
    exact (congrArg (fun t => J.j (x,t)) e).trans (J.base x)
  have res : Restricts S W.smooth f := by
    apply ofMatches (J.product.1.isEmbedding.comp (IsEmbedding.id.prodMap hg))
    intro z k s q x _
    exact (rescaledPlots h hr g (fun _ => rfl) s q x).trans
      (J.product.2 _ k s (Prod.map id g ∘ q) x rfl)
  obtain ⟨hf,L,hL⟩ := res
  refine ⟨r,g,S,hr,fun _ => rfl,slice_smooth h 0,hf,L,hL,P,hp,⟨base,_,rfl,?_⟩,?_⟩
  · apply transport (W := W) (B := B) base (fun x => (P x).trans (L (slice 0 x)))
    intro x
    exact differential_comp B S W.smooth (slice 0) f (slice_smooth h 0) hf x _ _
      (hp x) (hL.1 _)
  · intro c hmem
    refine ⟨patch c false,h c hmem false,fun p a b => (patch_source _ _ _).mpr ⟨a,b⟩,
      fun p _ => ⟨Time.first c false p,Time.last c false p⟩,?_⟩
    exact fun x hx => hc x c hmem hx

theorem double : doubleType.{u} := by
  intro n W hw B hb J
  let : CompactSpace W.X := hw
  have cb : CompactSpace (boundary W.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  let A : HandleData.Closed n := ⟨⟨_,.euclidean,B⟩,cb,intrinsicBoundary_euclidean B⟩
  have emb : IsSmoothEmbedding B B id :=
    embeddingOfMatches IsEmbedding.id (identitySmooth B) (fun _ _ _ _ _ _ => Iff.rfl)
  let F : Face W A := ⟨id,B,hb,emb,by rw [range_id]; exact isClopen_univ⟩
  let D : Input n := ⟨W,W,hw,hw,A,A,F,F,J,J,id,
    identitySmooth B,id,identitySmooth B,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨Q⟩ := DGlue.topology D
  obtain ⟨k,S,hl,hr,_,_,hs,bd,tl,tr⟩ := copies D Q
  refine ⟨⟨Q.Y,k,S⟩,Q.i,Q.j,Q.seam,⟨Q.compact,?_⟩,Q.quotient,?_,hl,hr,hs,
    Q.minus,Q.plus,tl,tr⟩
  · have he : boundary W.smooth \ range F.map = ∅ :=
      sdiff_eq_empty.mpr (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    change boundary S = ∅
    rw [bd]
    change Q.i '' (boundary W.smooth \ range F.map) ∪ Q.j '' (boundary W.smooth \ range F.map) = ∅
    rw [he,image_empty,image_empty,union_empty]
  · intro x y
    refine (Q.meet x y).trans ?_
    change (∃ a : boundary W.smooth, a.val = x ∧ a.val = y) ↔ _
    constructor
    · rintro ⟨a,rfl,rfl⟩
      exact ⟨rfl,a.property⟩
    · rintro ⟨rfl,hx⟩
      exact ⟨⟨_,hx⟩,rfl,rfl⟩

end JointTopology.DoubleTangent
