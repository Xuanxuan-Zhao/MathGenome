import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryPrismOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation

noncomputable section
namespace IndexGeometry.TOP08.Surgery.PrismOrientation
open IndexGeometry.TOP05.BordismSpec Topology CategoryTheory
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.RelativeFundamentalClass P202Specs.RelativeFundamentalClass.Disk
open P202Specs.RelativeFundamentalClass.BoundaryOrientation
open P202Specs.RelativeFundamentalClass.CollarChart P202Specs.ChainLES
open P202.RelativeFundamentalClass
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {n : ℕ}

abbrev H (k : ℕ) := relativeHomologyFunctor ℤ ℤ (k : ℤ)
abbrev Prism (n : ℕ) := unitInterval × UnitDisk (V n)
abbrev PC (n : ℕ) := relativeHomology ℤ ℤ (NormPrism.prismPair (V n)) (n+1 : ℕ)

lemma model (z : LocalGroup ℤ (V n) 0 n) (hz : IsGenerator ℤ z) :
    ∃ α : PC n, IsGenerator ℤ α ∧ ∀ s : ℤ,
    ∃ (a : Chains ℤ (TopCat.of (UnitDisk (V n))) n)
      (ha : IsDiskCycle ℤ (V n) n a) (hp : IsPrismCycle ℤ (V n) n a),
      (H n).map (toLocal (V n)) (diskClass ℤ (V n) n a ha) = s • z ∧
      inwardClass ℤ (V n) n a hp = s • α := by
  let S := (unitPair (V n)).subspace
  let L := (H n).map (toLocal (V n))
  have : IsIso L := Disk.toLocal_isIso (V n) ℤ n
  obtain ⟨g,hg⟩ := (asIso L).toLinearEquiv.surjective z
  change L g = z at hg
  have gen := (P202.LocalOrientation.generator_map_iff ℤ (asIso L).toLinearEquiv g).mp
    (show IsGenerator ℤ (L g) from hg.symm ▸ hz)
  obtain ⟨c,hc,he⟩ := PrismLift.exists_chain_representative (unitPair (V n)) n g
  obtain ⟨hp,hgen⟩ := PrismLiftGeneric.prismChain_isGenerator S n c hc (he.symm ▸ gen)
  refine ⟨inwardClass ℤ (V n) n c hp,hgen,?_⟩
  intro s
  obtain ⟨a,ha,ea⟩ := PrismLift.exists_chain_representative (unitPair (V n)) n (s • g)
  obtain ⟨pa,da⟩ := PrismLiftGeneric.prismChain_connecting S n a ha
  obtain ⟨_,dc⟩ := PrismLiftGeneric.prismChain_connecting S n c hc
  refine ⟨a,ha,pa,?_,?_⟩
  · change L _ = _
    change diskClass ℤ (V n) n a ha = s • g at ea
    rw [ea,map_zsmul,hg]
  let hAB := Box.upperLateral_subset_fullBoundary S
  let δ := connecting (Triple.ordinary_triple_degreewiseShortExact ℤ hAB)
    (n+1 : ℕ) (n : ℤ) (by simp)
  have : IsIso δ := Triple.triple_connecting_isIso (ordinaryFunctor ℤ ℤ)
    hAB (n+1 : ℕ) (n : ℤ) (by simp)
    (Box.upperLateral_relative_isZero ℤ S (n+1 : ℕ))
    (Box.upperLateral_relative_isZero ℤ S (n : ℤ))
  let b := (H n).map (BoxBottom.bottomInclusion S)
  change δ (inwardClass ℤ (V n) n a pa) = -b (diskClass ℤ (V n) n a ha) at da
  change δ (inwardClass ℤ (V n) n c hp) = -b (diskClass ℤ (V n) n c hc) at dc
  change diskClass ℤ (V n) n a ha = s • g at ea
  change diskClass ℤ (V n) n c hc = g at he
  apply (ModuleCat.mono_iff_injective δ).mp inferInstance
  rw [map_zsmul,da,dc,he,ea,map_zsmul]
  rw [zsmul_neg]

def consL (n : ℕ) : (ℝ × V n) ≃L[ℝ] V (n+1) :=
  Fin.consEquivL ℝ (fun _ : Fin (n+1) => ℝ)

def consIso (n : ℕ) : localPair (ℝ × V n) 0 ≅ localPair (V (n+1)) 0 where
  hom := ⟨TopCat.ofHom ⟨consL n,(consL n).continuous⟩,
    fun _ hx h => hx ((consL n).injective (h.trans (map_zero _).symm))⟩
  inv := ⟨TopCat.ofHom ⟨(consL n).symm,(consL n).symm.continuous⟩,
    fun _ hx h => hx ((consL n).symm.injective (h.trans (map_zero _).symm))⟩
  hom_inv_id := PairMap.ext _ _ (by ext z; exact (consL n).symm_apply_apply z)
  inv_hom_id := PairMap.ext _ _ (by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact (consL n).apply_symm_apply)

def pack (x : Prism n) : V (n+1) :=
  consL n (NormPrism.ballHomeomorph (V n) x).val

lemma pack_zero : pack (NormPrism.center (V n)) = 0 := by
  rw [pack,NormPrism.ballHomeomorph_center]
  exact map_zero _

abbrev push (n : ℕ) := NormPrism.toAmbientLocal (V n) ≫ (consIso n).hom

lemma pack_gen (α : PC n) (h : IsGenerator ℤ α) :
    IsGenerator ℤ ((H (n+1)).map (push n) α) := by
  have : IsIso ((H (n+1)).map (push n)) := by
    rw [push,Functor.map_comp]
    have := NormPrism.toAmbientLocal_isIso (V n) ℤ ((n+1 : ℕ) : ℤ)
    infer_instance
  exact (P202.LocalOrientation.generator_map_iff ℤ
    (asIso ((H (n+1)).map (push n))).toLinearEquiv α).mpr h

lemma restrict_open {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {U : Set X} (hu : IsOpen U)
    (hi : ∀ x ∈ U, f x ∈ interior (Set.range f)) :
    IsOpenEmbedding (fun x : U => f x) := by
  refine ⟨hf.comp IsEmbedding.subtypeVal,?_⟩
  obtain ⟨T,hT,he⟩ := hf.isInducing.isOpen_iff.mp hu
  suffices Set.range (fun x : U => f x) = T ∩ interior (Set.range f) by
    rw [this]
    exact hT.inter isOpen_interior
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨show x.val ∈ f ⁻¹' T from he.symm ▸ x.property, hi x x.property⟩
  · rintro ⟨ht,hy⟩
    obtain ⟨x,rfl⟩ := interior_subset hy
    exact ⟨⟨x,by rw [← he]; exact ht⟩,rfl⟩

lemma pack_embedding : IsEmbedding (pack (n := n)) :=
  (consL n).toHomeomorph.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp (NormPrism.ballHomeomorph (V n)).isEmbedding)

lemma pack_interior : pack (NormPrism.center (V n)) ∈ interior (Set.range (pack (n := n))) := by
  rw [pack_zero]
  refine interior_maximal ?_ ((consL n).toHomeomorph.isOpenMap (Metric.ball 0 1) Metric.isOpen_ball) ⟨0,by simp,map_zero (consL n)⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,hx⟩ := (NormPrism.ballHomeomorph (V n)).surjective
      ⟨w,Metric.ball_subset_closedBall hw⟩
    exact ⟨x,by rw [pack,hx]; rfl⟩

variable {Y : Type} [TopologicalSpace Y] {B : Set Y}
    (c : Collar B) (f : C(V n,B))

lemma patch (hB : IsClosed B) (hf : IsOpenEmbedding f) :
    ∃ (U : Set (Prism n)), IsOpen U ∧ NormPrism.center (V n) ∈ U ∧
    IsOpenEmbedding (fun x : U => pack x.val) ∧
    ∃ h : ∀ x : U, boxMap c f x.val ∉ B, IsOpenEmbedding (fun x : U => (⟨boxMap c f x.val,h x⟩ : Interior B)) := by
  let F := boxMap c f
  have ho := CollarChart.cylinderMap_isOpenEmbedding c f hf
  have he : IsEmbedding F := ho.isEmbedding.comp (CollarClampLocal.prismInclusion_isEmbedding (V n))
  let U := (pack ⁻¹' interior (Set.range (pack (n := n)))) ∩
    (F ⁻¹' interior (Set.range F)) ∩ (F ⁻¹' Bᶜ)
  have hu : IsOpen U :=
    ((isOpen_interior.preimage pack_embedding.continuous).inter
      (isOpen_interior.preimage F.continuous)).inter (hB.isOpen_compl.preimage F.continuous)
  have h0 : NormPrism.center (V n) ∈ U := by
    refine ⟨⟨pack_interior,?_⟩,BoundaryGenerator.midpoint_not_boundary c f⟩
    apply CollarChart.openParameters_image_subset_interior_boxImage c f hf
    refine ⟨boxInclusion (NormPrism.center (V n)),?_,rfl⟩
    change (1/2 : ℝ) < 1 ∧ ‖(0 : V n)‖ < 1
    norm_num
  let e : U → Interior B := fun x => ⟨F x.val,x.property.2⟩
  refine ⟨U,hu,h0,restrict_open pack_embedding hu (fun _ h => h.1.1),fun x => x.property.2,?_⟩
  exact IsOpenEmbedding.of_comp e hB.isOpen_compl.isOpenEmbedding_subtypeVal
    (restrict_open he hu (fun _ h => h.1.2))

lemma chart {U : Set (Prism n)} (h0 : NormPrism.center (V n) ∈ U)
    (hk : IsOpenEmbedding (fun x : U => pack x.val))
    (e : U → Interior B) (he : IsOpenEmbedding e) :
    ∃ d : Chart (n+1) (Interior B), (∀ x, e x ∈ d.source ∧ (d (e x)).val = pack x.val) ∧
      ∀ᶠ v : V (n+1) in 𝓝 0, ∃ x : U, pack x.val = v ∧ d.symm ⟨v,Set.mem_univ _⟩ = e x := by
  let : Nonempty U := ⟨⟨_,h0⟩⟩
  let k : U → Coordinate (n+1) := fun x => ⟨pack x.val,Set.mem_univ _⟩
  have ko : IsOpenEmbedding k := (Homeomorph.Set.univ (V (n+1))).symm.isOpenEmbedding.comp hk
  let d := (he.toOpenPartialHomeomorph e).symm.trans (ko.toOpenPartialHomeomorph k)
  refine ⟨d,?_,?_⟩
  · intro x
    constructor
    · exact ⟨(he.toOpenPartialHomeomorph e).map_source (Set.mem_univ x),Set.mem_univ _⟩
    · change (k ((he.toOpenPartialHomeomorph e).symm (e x))).val = _
      rw [he.toOpenPartialHomeomorph_left_inv]
  · filter_upwards [hk.isOpen_range.mem_nhds (show (0 : V (n+1)) ∈
        Set.range (fun x : U => pack x.val) from ⟨⟨_,h0⟩,pack_zero⟩)] with v hv
    obtain ⟨x,rfl⟩ := hv
    refine ⟨x,rfl,?_⟩
    change e ((ko.toOpenPartialHomeomorph k).symm (k x)) = _
    rw [ko.toOpenPartialHomeomorph_left_inv]

def packLocal (n : ℕ) : localPair (Prism n) (NormPrism.center (V n)) ⟶
    localPair (V (n+1)) 0 :=
  ⟨TopCat.ofHom ⟨pack,pack_embedding.continuous⟩,
   fun _ hx he => hx (pack_embedding.injective (he.trans pack_zero.symm))⟩

def inside {U : Set (Prism n)} (h : ∀ x : U, boxMap c f x.val ∉ B) (x : U) :
    Interior B := ⟨boxMap c f x.val,h x⟩

lemma compare_local (hb : Function.Injective (boxMap c f))
    {U : Set (Prism n)} (hu : IsOpen U) (h0 : NormPrism.center (V n) ∈ U)
    (h : ∀ x : U, boxMap c f x.val ∉ B) (he : IsOpenEmbedding (inside c f h))
    (d : Chart (n+1) (Interior B))
    (hd : ∀ x, inside c f h x ∈ d.source ∧ (d (inside c f h x)).val = pack x.val)
    (α : PC n) :
    let p : d.source := ⟨inside c f h ⟨_,h0⟩,(hd _).1⟩
    ∀ a : relativeHomology ℤ ℤ (chartLocalPair d p) (n+1 : ℕ),
    (H (n+1)).map (JointTopology.OrientationSpec.centered d p) a =
      (H (n+1)).map (push n) α →
    (H (n+1)).map (boxLocalMap (V n) B c f hb) α =
      (H (n+1)).map (interiorLocalInclusion B p.val) ((H (n+1)).map (chartInclusion d p) a) := by
  intro p a ha
  let x : U := ⟨_,h0⟩
  let i := SubspaceLocal.localInclusion U x
  let j : localPair U x ⟶ chartLocalPair d p :=
    ⟨TopCat.ofHom ⟨fun y => ⟨inside c f h y,(hd y).1⟩,he.continuous.subtype_mk _⟩,
      fun _ hy eq => hy (he.injective eq)⟩
  let k := JointTopology.OrientationSpec.centered d p
  have e1 : j ≫ k = i ≫ packLocal n := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    change (d (inside c f h y)).val - (d (inside c f h x)).val = pack y.val
    rw [(hd y).2,(hd x).2,show pack x.val = 0 from pack_zero,sub_zero]
  have e2 : j ≫ chartInclusion d p ≫ interiorLocalInclusion B p.val =
      i ≫ EmbeddingLocal.localMap (boxMap c f) hb (NormPrism.center (V n)) :=
    PairMap.ext _ _ rfl
  let F := H (n+1)
  have : IsIso (F.map i) := SubspaceLocal.localInclusion_isIso ℤ U x
    (hu.interior_eq.symm ▸ x.property) (n+1 : ℕ)
  obtain ⟨b,eb⟩ := (asIso (F.map i)).toLinearEquiv.surjective
    (F.map (NormPrism.toOwnLocal (V n)) α)
  change F.map i b = _ at eb
  have ea : F.map j b = a := by
    have : IsIso (F.map k) := JointTopology.Orientation.centered_iso d p ℤ
    apply (ModuleCat.mono_iff_injective (F.map k)).mp inferInstance
    change F.map k a = F.map (push n) α at ha
    have ep : push n = NormPrism.toOwnLocal (V n) ≫ packLocal n := PairMap.ext _ _ rfl
    rw [ha,← ModuleCat.comp_apply,← Functor.map_comp,e1,Functor.map_comp,
      ModuleCat.comp_apply,eb,ep,Functor.map_comp,ModuleCat.comp_apply]
  change F.map _ α = F.map _ (F.map _ a)
  rw [← ea,← ModuleCat.comp_apply,← Functor.map_comp,← ModuleCat.comp_apply,
    ← Functor.map_comp,e2,Functor.map_comp,ModuleCat.comp_apply,eb,
    boxLocalMap,Functor.map_comp,ModuleCat.comp_apply]

lemma unpack (x : Prism n) :
    ∃ (ht : (1 + pack x 0)/2 ∈ unitInterval)
      (hx : Fin.tail (pack x) ∈ Metric.closedBall (0 : V n) 1),
      x = (⟨_,ht⟩,⟨_,hx⟩) := by
  have ht : (1 + pack x 0)/2 = x.1.val := by
    change (1 + (2*x.1.val-1))/2 = _
    ring
  have hx : Fin.tail (pack x) = x.2.val := by
    funext i
    change Fin.cons (α := fun _ : Fin (n+1) => ℝ) (2*x.1.val-1) x.2.val i.succ = _
    rw [Fin.cons_succ]
  exact ⟨ht.symm ▸ x.1.property,hx.symm ▸ x.2.property,
    Prod.ext (Subtype.ext ht.symm) (Subtype.ext hx.symm)⟩

theorem product_box : productBoxType := by
  intro n _ z hz
  obtain ⟨α,hα,rep⟩ := model z hz
  refine ⟨(H (n+1)).map (push n) α,pack_gen α hα,?_⟩
  intro Y _ _ B hB c f hf
  obtain ⟨U,hu,h0,hk,h,he⟩ := patch c f hB hf
  obtain ⟨d,hd,inv⟩ := chart h0 hk (inside c f h) he
  let x : U := ⟨_,h0⟩
  refine ⟨inside c f h x,d,(hd x).1,rfl,Subtype.ext ((hd x).2.trans pack_zero),?_,?_⟩
  · filter_upwards [inv] with v hv
    obtain ⟨y,rfl,hy⟩ := hv
    obtain ⟨ht,hx,ey⟩ := unpack y.val
    exact ⟨ht,hx,(congrArg Subtype.val hy).trans (congrArg (boxMap c f) ey)⟩
  intro s _ o b hb hv
  obtain ⟨a,ha,pa,ea,ep⟩ := rep s
  obtain ⟨g,hg,eg⟩ := hv
  have hi := CollarChart.boxMap_injective c f hf
  refine ⟨hi,h x,a,ha,pa,?_,?_⟩
  · rw [bottomLocalValue,Functor.map_comp,ModuleCat.comp_apply,hb]
    exact congrArg ((H n).map (EmbeddingLocal.localMap f hf.injective 0)) ea
  · have eq : (H (n+1)).map (push n) (-inwardClass ℤ (V n) n a pa) =
        (-s) • (H (n+1)).map (push n) α := by
      rw [ep,map_neg,map_zsmul,neg_zsmul]
    have hc := compare_local c f hi hu h0 h he d hd (-inwardClass ℤ (V n) n a pa)
      g (eg.trans eq.symm)
    change (H (n+1)).map (chartInclusion d ⟨inside c f h x,(hd x).1⟩) g = _ at hg
    rw [hg] at hc
    exact hc

end IndexGeometry.TOP08.Surgery.PrismOrientation
