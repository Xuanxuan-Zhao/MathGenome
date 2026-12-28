import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.VBundle

noncomputable section
open Bundle Filter Topology
open scoped Bundle
namespace JointTopology.Bundles.Operations
open Frames
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem general : generalStatement.{u} :=
  ⟨API.uniqueAction, Associated.division, Associated.charts, Associated.coordinates,
    Associated.changeBase, Associated.sections, Pull.charts, Pull.products, Pull.projections,
    Pull.universal, Pull.induced, Pull.successive, Pull.productIso, Pull.principal,
    Pull.principalSuccessive⟩

variable {K : Type} [RCLike K] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] (V W : JointTopology.VBundle K X) (f : C(Y,X))

def lift : (V.pullback f).Total → V.Total := fun p => ⟨f p.1,p.2⟩

lemma lift_cont : Continuous (lift V f) :=
  Pullback.continuous_lift V.F V.E f

lemma base_cont : Continuous (V.pullback f).proj :=
  Pullback.continuous_proj V.F V.E f

lemma into {t : Z → (V.pullback f).Total} (h : Continuous fun z => (t z).1)
    (k : Continuous fun z => lift V f (t z)) : Continuous t :=
  (inducing_pullbackTotalSpaceEmbedding V.F V.E f).continuous_iff.mpr (h.prodMk k)

def comparison : (V.pullback f).Total ≃ₜ BundlePullbackTotal V.proj f where
  toFun p := ⟨(p.1,lift V f p),rfl⟩
  invFun p := ⟨p.val.1, cast (congrArg V.E p.property.symm) p.val.2.2⟩
  left_inv := by rintro ⟨y,v⟩; rfl
  right_inv := by rintro ⟨⟨y,⟨x,v⟩⟩,h⟩; change f y = x at h; subst x; rfl
  continuous_toFun := ((base_cont V f).prodMk (lift_cont V f)).subtype_mk _
  continuous_invFun := by
    apply into V f (continuous_subtype_val.fst)
    apply continuous_subtype_val.snd.congr
    rintro ⟨⟨y,⟨x,v⟩⟩,h⟩
    change f y = x at h
    subst x
    rfl

abbrev tr (x : X) := trivializationAt V.F V.E x

lemma viaCharts (t : V.Total → W.Total) (h : ∀ p, (t p).1 = p.1)
    (L : V.F → W.F) (hc : Continuous L)
    (he : ∀ x p, p.1 ∈ (tr V x).baseSet → p.1 ∈ (tr W x).baseSet →
      (tr W x (t p)).2 = L (tr V x p).2) : Continuous t := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [FiberBundle.continuousAt_totalSpace, h]
  have hp := (FiberBundle.continuous_proj V.F V.E).continuousAt (x := p)
  constructor
  · simp_rw [h]
    exact hp
  have hv := ((FiberBundle.continuousAt_totalSpace V.F (id : V.Total → V.Total) (x₀ := p)).mp
    continuousAt_id).2
  apply (hc.continuousAt.comp hv).congr
  filter_upwards [hp ((tr V p.1).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)),
    hp ((tr W p.1).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))]
    with q hq hq' using (he _ _ hq hq').symm

lemma homEval (x y : X) (h : y ∈ (tr (V.hom W) x).baseSet)
    (l : V.E y →L[K] W.E y) (v : V.E y) :
    (show V.F →L[K] W.F from (tr (V.hom W) x ⟨y,l⟩).2) (tr V x ⟨y,v⟩).2 =
      (tr W x ⟨y,l v⟩).2 := by
  change y ∈ (tr V x).baseSet ∩ (tr W x).baseSet at h
  change ContinuousLinearMap.inCoordinates V.F V.E W.F W.E x y x y l
    ((tr V x).continuousLinearEquivAt K y h.1 v) = _
  rw [ContinuousLinearMap.inCoordinates_eq h.1 h.2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma dualCoord (x y : Y) (h : y ∈ (tr (V.pullback f).dual x).baseSet)
    (l : V.dual.E (f y)) :
    (tr (V.pullback f).dual x ⟨y,l⟩).2 = (tr V.dual (f x) ⟨f y,l⟩).2 := by
  change y ∈ (tr (V.pullback f) x).baseSet ∩ Set.univ at h
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := ((tr V (f x)).continuousLinearEquivAt K (f y) h.1).surjective w
  exact (homEval (V.pullback f) (.scalar K Y) x y h l v).trans
    (homEval V (.scalar K X) (f x) (f y) ⟨h.1,Set.mem_univ _⟩ l v).symm

lemma tensorCoord (x y : Y)
    (h : y ∈ (tr ((V.pullback f).tensor (W.pullback f)) x).baseSet)
    (l : (V.tensor W).E (f y)) :
    (tr ((V.pullback f).tensor (W.pullback f)) x ⟨y,l⟩).2 =
      (tr (V.tensor W) (f x) ⟨f y,l⟩).2 := by
  change y ∈ (tr (V.pullback f).dual x).baseSet ∩ (tr (W.pullback f) x).baseSet at h
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := ((tr V.dual (f x)).continuousLinearEquivAt K (f y) h.1).surjective w
  have a := homEval (V.pullback f).dual (W.pullback f) x y h l v
  rw [dualCoord V f x y h.1 v] at a
  exact a.trans (homEval V.dual W (f x) (f y) ⟨h.1,h.2⟩ l v).symm

lemma transport {x y : X} (h : x = y) :
    ∃ e : V.E x →ₗ[K] V.E y, ∀ v, (⟨y,e v⟩ : V.Total) = ⟨x,v⟩ := by
  subst y
  exact ⟨LinearMap.id,fun _ => rfl⟩

theorem vector : vectorStatement.{u} := by
  intro K _ X Y _ _ V W f
  refine ⟨⟨comparison V f,fun _ _ => rfl⟩,?_,?_,?_,?_,?_⟩
  · intro D Z _ _ U g a k b h
    choose e he using fun y => transport U (h y).symm
    refine ⟨⟨fun y => (e y).comp (b.linear (f y)),?_⟩,fun y v => he y _⟩
    apply into U g (a.continuous.comp (base_cont V f))
    exact (b.continuous.comp (lift_cont V f)).congr fun p => (he p.1 _).symm
  · intro Z _ g
    refine ⟨⟨fun z => LinearEquiv.refl K _,?_,?_⟩, fun _ _ => rfl⟩
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id (by intros; rfl)
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id (by intros; rfl)
  · refine ⟨⟨fun y => LinearEquiv.refl K _,?_,?_⟩, fun _ _ => rfl⟩
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id (by intros; rfl)
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id (by intros; rfl)
  · refine ⟨⟨fun y => LinearEquiv.refl K _,?_,?_⟩, fun _ _ => rfl⟩
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id
        (fun x p _ h => dualCoord V f x p.1 h p.2)
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id
        (fun x p h _ => (dualCoord V f x p.1 h p.2).symm)
  · refine ⟨⟨fun y => LinearEquiv.refl K _,?_,?_⟩, fun _ _ => rfl⟩
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id
        (fun x p _ h => tensorCoord V W f x p.1 h p.2)
    · exact viaCharts _ _ _ (fun _ => rfl) id continuous_id
        (fun x p h _ => (tensorCoord V W f x p.1 h p.2).symm)

variable {D A : Type u} {M : Type} [TopologicalSpace M]

lemma chartBase (p : D → X)
    (c : ∀ e : Chart V, [MemTrivializationAtlas e] → ∀ a : D, p a ∈ e.baseSet → M) :
    Continuous[chartTopology V p c, _] p := by
  let := chartTopology V p c
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  let e := tr V (p a)
  refine ⟨{b | ∃ h : p b ∈ e.baseSet, (p b,c e b h) ∈ U ×ˢ Set.univ},
    fun b ⟨_,hb⟩ => hb.1,?_,FiberBundle.mem_baseSet_trivializationAt _ _ _,ha,Set.mem_univ _⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨e,inferInstance,_,hU.prod isOpen_univ,rfl⟩

lemma chartComparison (p : D → X) (q : A → Y)
    (c : ∀ e : Chart V, [MemTrivializationAtlas e] → ∀ a : D, p a ∈ e.baseSet → M)
    (d : ∀ e : Chart (V.pullback f), [MemTrivializationAtlas e] → ∀ a : A,
      q a ∈ e.baseSet → M)
    (j : A → BundlePullbackTotal p f) (hj : Function.Bijective j)
    (hb : ∀ a, (j a).val.1 = q a)
    (he : ∀ (e : Chart V) [MemTrivializationAtlas e]
      [MemTrivializationAtlas (e.pullback f)] (a : A)
      (h : q a ∈ (e.pullback f).baseSet) (k : p (j a).val.2 ∈ e.baseSet),
      d (e.pullback f) a h = c e (j a).val.2 k) :
    letI := chartTopology V p c
    letI := chartTopology (V.pullback f) q d
    ∃ H : A ≃ₜ BundlePullbackTotal p f, ∀ a, H a = j a := by
  let := chartTopology V p c
  let := chartTopology (V.pullback f) q d
  let E := Equiv.ofBijective j hj
  have H (a : A) : f (q a) = p (j a).val.2 := by rw [← hb]; exact (j a).property
  have hq := chartBase (V.pullback f) q d
  have hi (z : BundlePullbackTotal p f) : j (E.symm z) = z := E.apply_symm_apply _
  have hqi (z : BundlePullbackTotal p f) : q (E.symm z) = z.val.1 := by rw [← hb,hi]
  refine ⟨⟨E,?_,?_⟩,fun _ => rfl⟩
  · apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · exact hq.congr fun a => (hb a).symm
    apply chart_in V p c (fun a => (j a).val.2) ((f.continuous.comp hq).congr H)
    intro e inst
    let : MemTrivializationAtlas (e.pullback f) := ⟨e,inst,rfl⟩
    let r : {a // p (j a).val.2 ∈ e.baseSet} → {a // q a ∈ (e.pullback f).baseSet} :=
      fun a => ⟨a.val,show f (q a.val) ∈ e.baseSet by rw [H]; exact a.property⟩
    have hr : Continuous r := continuous_subtype_val.subtype_mk _
    exact ((chart_out _ q d (e.pullback f)).snd.comp hr).congr fun a => he e _ _ _
  · apply chart_in _ q d E.symm (continuous_subtype_val.fst.congr fun z => (hqi z).symm)
    intro b ib
    obtain ⟨e,inst,rfl⟩ := ib.out
    let r : {z : BundlePullbackTotal p f // q (E.symm z) ∈ (e.pullback f).baseSet} →
        {a // p a ∈ e.baseSet} :=
      fun z => ⟨z.val.val.2,by rw [← z.val.property,← hqi]; exact z.property⟩
    have hr : Continuous r := (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _
    apply ((chart_out V p c e).snd.comp hr).congr
    intro z
    have k : p (j (E.symm z.val)).val.2 ∈ e.baseSet := by rw [hi]; exact (r z).property
    refine Eq.trans ?_ (he e _ z.property k).symm
    change c e z.val.val.2 (r z).property = _
    simp only [hi]

def pullMetric (m : V.Metric) : (V.pullback f).Metric where
  inner y := m.inner (f y)
  symm y := m.symm (f y)
  add y := m.add (f y)
  smul y := m.smul (f y)
  pos y := m.pos (f y)
  continuous := by
    have h : Continuous (fun a : ((V.pullback f).sum (V.pullback f)).Total =>
        (⟨a.1,a.2⟩ : ((V.sum V).pullback f).Total)) :=
      viaCharts _ _ _ (fun _ => rfl) id continuous_id (by intros; rfl)
    exact m.continuous.comp ((lift_cont (V.sum V) f).comp h)

def regionHomeo (m : V.Metric) (P : ℝ → Prop) :
    {a : (V.pullback f).Total // P (normSq _ (pullMetric V f m) a)} ≃ₜ
      BundlePullbackTotal (fun a : {a : V.Total // P (normSq V m a)} => a.val.1) f where
  toFun a := ⟨(a.val.1,⟨lift V f a.val,a.property⟩),rfl⟩
  invFun z := ⟨(comparison V f).symm ⟨(z.val.1,z.val.2.val),z.property⟩,by
    rcases z with ⟨⟨y,⟨⟨x,v⟩,h⟩⟩,hx⟩
    change f y = x at hx
    subst x
    exact h⟩
  left_inv := by rintro ⟨⟨y,v⟩,h⟩; rfl
  right_inv := by
    rintro ⟨⟨y,⟨⟨x,v⟩,h⟩⟩,hx⟩
    change f y = x at hx
    subst x
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk ((base_cont V f).comp continuous_subtype_val)
    apply Continuous.subtype_mk
    exact (lift_cont V f).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (comparison V f).symm.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst.prodMk (continuous_subtype_val.comp continuous_subtype_val.snd)

theorem geometric : geometricStatement.{u} := by
  refine ⟨@linearCharts,@metricCharts,actions,?_⟩
  intro K _ X Y _ _ V f
  refine ⟨?_,?_,fun m => ⟨pullMetric V f m,fun _ _ _ => rfl,
    fun P => ⟨regionHomeo V f m P,fun _ => ⟨rfl,rfl⟩⟩⟩⟩
  · let j : Projective (V.pullback f) → BundlePullbackTotal (@Projective.base _ _ _ _ V) f :=
      fun a => ⟨(a.base,⟨f a.base,a.line⟩),rfl⟩
    have bij : Function.Bijective j := by
      constructor
      · rintro ⟨x,l⟩ ⟨y,k⟩ h
        have hxy : x = y := congrArg (fun a => a.val.1) h
        subst y
        have hl : (⟨f x,l⟩ : Projective V) = ⟨f x,k⟩ := congrArg (fun a => a.val.2) h
        cases hl
        rfl
      · rintro ⟨⟨y,⟨x,l⟩⟩,h⟩
        change f y = x at h
        subst x
        exact ⟨⟨y,l⟩,rfl⟩
    obtain ⟨H,h⟩ := chartComparison V f Projective.base Projective.base
      (lineCoordinates V) (lineCoordinates (V.pullback f)) j bij (fun _ => rfl) (by intros; rfl)
    exact ⟨H,fun y l => congrArg Subtype.val (h ⟨y,l⟩)⟩
  · let j : Flag (V.pullback f) → BundlePullbackTotal (@Flag.base _ _ _ _ V) f :=
      fun a => ⟨(a.base,⟨f a.base,a.flag⟩),rfl⟩
    have bij : Function.Bijective j := by
      constructor
      · rintro ⟨x,l⟩ ⟨y,k⟩ h
        have hxy : x = y := congrArg (fun a => a.val.1) h
        subst y
        have hl : (⟨f x,l⟩ : Flag V) = ⟨f x,k⟩ := congrArg (fun a => a.val.2) h
        cases hl
        rfl
      · rintro ⟨⟨y,⟨x,l⟩⟩,h⟩
        change f y = x at h
        subst x
        exact ⟨⟨y,l⟩,rfl⟩
    obtain ⟨H,h⟩ := chartComparison V f Flag.base Flag.base
      (flagCoordinates V) (flagCoordinates (V.pullback f)) j bij (fun _ => rfl) (by intros; rfl)
    exact ⟨H,fun y l => congrArg Subtype.val (h ⟨y,l⟩)⟩


lemma assemble {I : Type} {r : X → I} {f : C(Y,X)} {T A : I → Type u}
    [∀ i, TopologicalSpace (T i)] [∀ i, TopologicalSpace (A i)]
    {p : ∀ i, T i → Part r i} {q : ∀ i, A i → Part (r ∘ f) i}
    {L : ∀ i, A i → T i}
    (h : ∀ i, ∃ e : A i ≃ₜ BundlePullbackTotal (p i) (partMap r f i),
      ∀ a, (e a).val = (q i a,L i a)) : Assembled r f p q L := by
  choose e he using h
  let j : (Σ i, A i) → BundlePullbackTotal (unionProj r p) f :=
    fun a => ⟨(((e a.1 a.2).val.1).val,⟨a.1,(e a.1 a.2).val.2⟩),
      congrArg Subtype.val (e a.1 a.2).property⟩
  have bij : Function.Bijective j := by
    constructor
    · rintro ⟨i,a⟩ ⟨k,b⟩ h
      have hik : i = k := congrArg (fun z => z.val.2.1) h
      subst k
      have h₁ : (e i a).val.1.val = (e i b).val.1.val := congrArg (fun z => z.val.1) h
      have h₂ : (⟨i,(e i a).val.2⟩ : Sigma T) = ⟨i,(e i b).val.2⟩ :=
        congrArg (fun z => z.val.2) h
      exact congrArg (Sigma.mk i) ((e i).injective (Subtype.ext
        (Prod.ext (Subtype.ext h₁) (sigma_mk_injective h₂))))
    · rintro ⟨⟨y,⟨i,t⟩⟩,h⟩
      change f y = (p i t).val at h
      let z : Part (r ∘ f) i := ⟨y,(congrArg r h).trans (p i t).property⟩
      obtain ⟨a,ha⟩ := (e i).surjective ⟨(z,t),Subtype.ext h⟩
      refine ⟨⟨i,a⟩,Subtype.ext ?_⟩
      change ((e i a).val.1.val,(⟨i,(e i a).val.2⟩ : Sigma T)) = _
      rw [ha]
  have hj : IsInducing j := by
    apply inducing_sigma.mpr
    constructor
    · intro i
      apply IsInducing.subtypeVal.of_comp_iff.mp
      have hi : IsInducing (Prod.map (Subtype.val : Part (r ∘ f) i → Y)
          (Sigma.mk i : T i → Sigma T)) :=
        IsInducing.subtypeVal.prodMap IsEmbedding.sigmaMk.isInducing
      exact hi.comp (IsInducing.subtypeVal.comp (e i).isInducing)
    · intro i
      exact ⟨_,(isOpen_sigma_fst_preimage (σ := T) {i}).preimage
        (continuous_subtype_val.snd),fun _ => Iff.rfl⟩
  refine ⟨(Equiv.ofBijective j bij).toHomeomorphOfIsInducing hj,?_⟩
  intro i a
  change ((e i a).val.1.val,(⟨i,(e i a).val.2⟩ : Sigma T)) = _
  rw [he]

theorem rankGeometry : rankGeometryStatement.{u} := by
  intro K _ X Y _ _ V f
  have h := fun i => geometric.2.2.2 (V.piece i) (partMap V.rank f i)
  refine ⟨assemble ?_,assemble ?_,?_⟩
  · intro i
    obtain ⟨e,he⟩ := (h i).1
    exact ⟨e,fun a => he a.base a.line⟩
  · intro i
    obtain ⟨e,he⟩ := (h i).2.1
    exact ⟨e,fun a => he a.base a.flag⟩
  · intro m
    refine ⟨fun i => pullMetric _ (partMap V.rank f i) (m i),fun _ _ _ _ => rfl,?_⟩
    intro P
    exact assemble fun i => ⟨regionHomeo _ _ (m i) P,fun _ => rfl⟩

set_option maxHeartbeats 500000
lemma pairDual (R S : RankPieces K X) (f : C(Y,X)) (i : ℕ × ℕ)
    (x y : Part (pairRank R S ∘ f) i)
    (h : y ∈ (tr (leftPart (change R f) (change S f) i).dual x).baseSet)
    (l : (leftPart (change R f) (change S f) i).dual.E y) :
    (tr (leftPart (change R f) (change S f) i).dual x ⟨y,l⟩).2 =
    (tr (leftPart R S i).dual (partMap (pairRank R S) f i x)
      ⟨partMap (pairRank R S) f i y,l⟩).2 := by
  let g := partMap (pairRank R S) f i
  let L := leftPart (change R f) (change S f) i
  let M := leftPart R S i
  change y ∈ (tr L x).baseSet ∩ Set.univ at h
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := ((tr L x).continuousLinearEquivAt K y h.1).surjective w
  exact (homEval L (.scalar K _) x y h l v).trans
    (homEval M (.scalar K _) (g x) (g y) ⟨h.1,Set.mem_univ _⟩ l v).symm

lemma pairTensor (R S : RankPieces K X) (f : C(Y,X)) (i : ℕ × ℕ)
    (x y : Part (pairRank R S ∘ f) i)
    (h : y ∈ (tr ((leftPart (change R f) (change S f) i).tensor
      (rightPart (change R f) (change S f) i)) x).baseSet)
    (l : ((leftPart (change R f) (change S f) i).tensor
      (rightPart (change R f) (change S f) i)).E y) :
    (tr ((leftPart (change R f) (change S f) i).tensor
      (rightPart (change R f) (change S f) i)) x ⟨y,l⟩).2 =
    (tr ((leftPart R S i).tensor (rightPart R S i)) (partMap (pairRank R S) f i x)
      ⟨partMap (pairRank R S) f i y,l⟩).2 := by
  let g := partMap (pairRank R S) f i
  let L := leftPart (change R f) (change S f) i
  let N := rightPart (change R f) (change S f) i
  change y ∈ (tr L.dual x).baseSet ∩ (tr N x).baseSet at h
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := ((tr (leftPart R S i).dual (g x)).continuousLinearEquivAt K (g y) h.1).surjective w
  have a := homEval L.dual N x y h l v
  rw [pairDual R S f i x y h.1 v] at a
  exact a.trans (homEval (leftPart R S i).dual (rightPart R S i) (g x) (g y) ⟨h.1,h.2⟩ l v).symm

theorem rankAlgebra : rankAlgebraStatement.{u} := by
  intro K _ X Y _ _ V W f
  let A := change V f
  let B := change W f
  refine ⟨?_,assemble ?_,assemble ?_,assemble ?_⟩
  · intro i
    have h : {x | pairRank V W x = i} =
        {x | V.rank x = i.1} ∩ {x | W.rank x = i.2} := by
      ext x
      exact Prod.ext_iff
    rw [h]
    exact (V.clopen _).inter (W.clopen _)
  · intro i
    let g := partMap V.rank f i
    let U := V.piece i
    let H : (U.pullback g).dual.Total ≃ₜ (U.dual.pullback g).Total :=
      { toFun := fun a => ⟨a.1,a.2⟩
        invFun := fun a => ⟨a.1,a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := viaCharts (U.pullback g).dual (U.dual.pullback g) _ (fun _ => rfl) id continuous_id
          (fun x p h _ => (dualCoord U g x p.1 h p.2).symm)
        continuous_invFun := viaCharts (U.dual.pullback g) (U.pullback g).dual _ (fun _ => rfl) id continuous_id
          (fun x p _ h => dualCoord U g x p.1 h p.2) }
    exact ⟨H.trans (comparison U.dual g),fun _ => rfl⟩
  · intro i
    let g := partMap (pairRank V W) f i
    let U := (leftPart V W i).sum (rightPart V W i)
    let T := (leftPart A B i).sum (rightPart A B i)
    let H : T.Total ≃ₜ (U.pullback g).Total :=
      { toFun := fun a => ⟨a.1,a.2⟩
        invFun := fun a => ⟨a.1,a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := viaCharts T (U.pullback g) _ (fun _ => rfl) id continuous_id
          (by intros; rfl)
        continuous_invFun := viaCharts (U.pullback g) T _ (fun _ => rfl) id continuous_id
          (by intros; rfl) }
    exact ⟨H.trans (comparison U g),fun _ => rfl⟩
  · intro i
    let g := partMap (pairRank V W) f i
    let U := (leftPart V W i).tensor (rightPart V W i)
    let T := (leftPart A B i).tensor (rightPart A B i)
    let H : T.Total ≃ₜ (U.pullback g).Total :=
      { toFun := fun a => ⟨a.1,a.2⟩
        invFun := fun a => ⟨a.1,a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := viaCharts T (U.pullback g) _ (fun _ => rfl) id continuous_id
          (fun x p h _ => (pairTensor V W f i x p.1 h p.2).symm)
        continuous_invFun := viaCharts (U.pullback g) T _ (fun _ => rfl) id continuous_id
          (fun x p _ h => pairTensor V W f i x p.1 h p.2) }
    exact ⟨H.trans (comparison U g),fun _ => rfl⟩

abbrev rankProj (R : RankPieces K X) : UnionTotal R → X :=
  unionProj R.rank (fun i => (R.piece i).proj)

lemma rankComparison (R : RankPieces K X) (f : C(Y,X)) :
    ∃ H : UnionTotal (change R f) ≃ₜ BundlePullbackTotal (rankProj R) f,
      ∀ t, (H t).val = (rankProj (change R f) t,forgetBase R f t) := by
  have h : Assembled R.rank f (fun i => (R.piece i).proj)
      (fun i => ((change R f).piece i).proj)
      (fun i a => ⟨partMap R.rank f i a.1,a.2⟩) :=
    assemble fun i => ⟨comparison (R.piece i) (partMap R.rank f i),fun _ => rfl⟩
  obtain ⟨H,hH⟩ := h
  exact ⟨H,fun t => hH t.1 t.2⟩

lemma transportRank (R : RankPieces K X) {x y : X} (h : x = y) :
    ∃ e : fiberAtRank R x →ₗ[K] fiberAtRank R y,
      ∀ v, insertVec R y (e v) = insertVec R x v := by
  subst y
  exact ⟨LinearMap.id,fun _ => rfl⟩

theorem rankMaps : rankMapsStatement.{u} := by
  intro K _ X Y _ _ V f
  obtain ⟨H,hH⟩ := rankComparison V f
  refine ⟨⟨H,fun i a => hH ⟨i,a⟩⟩,?_⟩
  intro D Z _ _ U g a k b hb h
  have over : ∀ t, rankProj U (b t) = k (rankProj V t) := by
    rintro ⟨i,⟨⟨x,hx⟩,v⟩⟩
    change V.rank x = i at hx
    subst i
    obtain ⟨l,hl⟩ := hb x
    exact congrArg (rankProj U) (hl v)
  obtain ⟨J,hJ⟩ := rankComparison U g
  obtain ⟨m,hm⟩ := Pull.induced (rankProj V) (rankProj U) f g a b k h over
  let L : C(UnionTotal (change V f),UnionTotal (change U g)) :=
    ⟨fun t => J.symm (m (H t)),J.symm.continuous.comp (m.continuous.comp H.continuous)⟩
  have eq (t) : (J (L t)).val =
      (a (rankProj (change V f) t),b (forgetBase V f t)) := by
    unfold L
    dsimp only [ContinuousMap.coe_mk]
    rw [J.apply_symm_apply,hm,hH]
  refine ⟨L,?_,fun t => congrArg Prod.snd ((hJ (L t)).symm.trans (eq t))⟩
  intro y
  obtain ⟨l,hl⟩ := hb (f y)
  obtain ⟨e,he⟩ := transportRank U (h y).symm
  refine ⟨e.comp l,fun v => J.injective (Subtype.ext ?_)⟩
  rw [eq,hJ]
  exact Prod.ext rfl ((hl v).trans (he _).symm)

end JointTopology.Bundles.Operations
