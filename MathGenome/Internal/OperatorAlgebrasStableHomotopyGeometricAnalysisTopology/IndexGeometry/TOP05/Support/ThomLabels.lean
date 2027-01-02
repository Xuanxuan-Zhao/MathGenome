import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomLabels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular P202.Topology Topology Set
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.ThomLabels
open SpaceBridge IndexGeometry.TOP05.Sequential ThomLevels IndexGeometry.TOP05.Convolution
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private collapseRel_eq_iff from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private cell_unique closed_of_cellwise_finite finite_cells_contained cellUnion from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
open private smashFacts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

variable {W Z : BasedSpace.{0}} {X : TopCat.{0}}

lemma pairEq (a b : W) (x y : Z) :
    smashPoint W Z a x = smashPoint W Z b y ↔ (a,x) = (b,y) ∨
      (a = W.point ∨ x = Z.point) ∧ (b = W.point ∨ y = Z.point) :=
  collapseRel_eq_iff (S := fun p : W × Z => p.1 = W.point ∨ p.2 = Z.point) _ _

lemma forgetK (W Z : BasedSpace.{0}) :
    Continuous (X := Spaces.product W Z) (Y := W × Z) (fun p => (p.1,p.2)) :=
  @continuous_from_kification_id.{0} (W × Z) instTopologicalSpaceProd

/-- A graph over a cellwise sparse set of labels stays closed after collapse
provided all selected first coordinates avoid the basepoint. -/
lemma sparse [T1Space W] [CWStructure X] {D : Type} (a : D → W) (x : D → X)
    (ha : ∀ i, a i ≠ W.point) (hx : Function.Injective x)
    (hs : ∀ s ⊆ range x, IsClosed s) (S : Set D) :
    IsClosed ((fun i => smashPoint W (Spaces.plus X) (a i) (.inl (x i))) '' S) := by
  let z := fun i => smashPoint W (Spaces.plus X) (a i) (.inl (x i))
  apply (smashQ W (Spaces.plus X)).isClosed_preimage.mp
  have eq : (fun p : Spaces.product W (Spaces.plus X) => smashPoint W (Spaces.plus X) p.1 p.2) ⁻¹'
      (z '' S) = (fun p => (p.1,p.2)) ⁻¹'
        ((fun i => (a i, (Sum.inl (x i) : X ⊕ PUnit))) '' S) := by
    ext p
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨i,hi,((pairEq _ _ _ _).mp e).resolve_right fun h =>
        h.1.elim (ha i) (by intro h; cases h)⟩
    · rintro ⟨i,hi,e⟩
      exact ⟨i,hi,congrArg (fun q : W × (X ⊕ PUnit) => smashPoint W (Spaces.plus X) q.1 q.2) e⟩
  change IsClosed ((fun p : Spaces.product W (Spaces.plus X) => smashPoint W (Spaces.plus X) p.1 p.2) ⁻¹' (z '' S))
  rw [eq]
  apply IsClosed.preimage (forgetK W (Spaces.plus X))
  have cl (T : Set D) : IsClosed ((Sum.inl : X → X ⊕ PUnit) '' (x '' T)) :=
    isClosedMap_inl _ (hs _ (image_subset_range _ _))
  apply isClosed_of_closure_subset
  intro p hp
  have h : p.2 ∈ (Sum.inl : X → X ⊕ PUnit) '' (x '' S) :=
    closure_minimal (by rintro _ ⟨i,hi,rfl⟩; exact ⟨_,⟨i,hi,rfl⟩,rfl⟩)
      ((cl S).preimage (continuous_snd (X := W))) hp
  obtain ⟨_,⟨i,hi,rfl⟩,e⟩ := h
  have k : p ∈ ({(a i,Sum.inl (x i))} : Set (W × (X ⊕ PUnit))) ∪
      Prod.snd ⁻¹' ((Sum.inl : X → X ⊕ PUnit) '' (x '' (S \ {i}))) := by
    refine closure_minimal ?_ (isClosed_singleton.union ((cl _).preimage continuous_snd)) hp
    rintro _ ⟨j,hj,rfl⟩
    by_cases q : j = i
    · subst j; exact .inl rfl
    · exact .inr ⟨_,⟨j,⟨hj,q⟩,rfl⟩,rfl⟩
  rcases k with k|⟨_,⟨j,hj,rfl⟩,u⟩
  · exact ⟨i,hi,(mem_singleton_iff.mp k).symm⟩
  · exact (hj.2 (hx (Sum.inl.inj (u.trans e.symm)))).elim

/-- Select one nonbasepoint per occupied cell. Every subset of the selection
is closed, so compactness forces the selection to be finite. -/
lemma finiteLabels [T1Space W] [CWStructure X]
    (L : Set (smash W (Spaces.plus X))) (hL : IsCompact L) :
    ∃ B : Subcomplex X, B.IsFinite ∧ ∀ a : W, a ≠ W.point → ∀ x : X,
      smashPoint W (Spaces.plus X) a (.inl x) ∈ L → x ∈ B.carrier := by
  classical
  let F := {d : Σ n, Cell X n | ∃ x ∈ openCell X d.1 d.2, ∃ a : W,
    a ≠ W.point ∧ smashPoint W (Spaces.plus X) a (.inl x) ∈ L}
  choose x hc a ha hl using (fun d : F => d.property :
    ∀ d : F, ∃ x ∈ openCell X d.val.1 d.val.2, ∃ a : W,
    a ≠ W.point ∧ smashPoint W (Spaces.plus X) a (.inl x) ∈ L)
  have hx : Function.Injective x := by
    intro i j e
    exact Subtype.ext (cell_unique (hc i) (e.symm ▸ hc j))
  have hs (s : Set X) (h : s ⊆ range x) : IsClosed s := by
    apply closed_of_cellwise_finite
    intro n c
    apply Set.Subsingleton.finite
    rintro u ⟨hu,cu⟩ v ⟨hv,cv⟩
    obtain ⟨i,rfl⟩ := h hu
    obtain ⟨j,rfl⟩ := h hv
    have e : i.val = ⟨n,c⟩ := cell_unique (hc i) cu
    have g : j.val = ⟨n,c⟩ := cell_unique (hc j) cv
    exact congrArg x (Subtype.ext (e.trans g.symm))
  let z (i : F) := smashPoint W (Spaces.plus X) (a i) (.inl (x i))
  have hz : Function.Injective z := by
    intro i j e
    have q := ((pairEq _ _ _ _).mp e).resolve_right fun k =>
      k.1.elim (ha i) (by intro h; cases h)
    exact hx (Sum.inl.inj (congrArg Prod.snd q))
  have closed (s : Set (smash W (Spaces.plus X))) (h : s ⊆ range z) : IsClosed s := by
    rw [← image_preimage_eq_of_subset h]
    exact sparse a x ha hx hs _
  have c := hL.of_isClosed_subset (closed _ Subset.rfl) (range_subset_iff.mpr hl)
  have disc : IsDiscrete (range z) :=
    isDiscrete_iff_forall_mem_exists_isClosed.mpr fun s h => ⟨s,closed s h,inter_eq_left.mpr h⟩
  have fin := Set.finite_coe_iff.mp ((Set.finite_range_iff hz).mp (c.finite disc))
  obtain ⟨B,hB,b⟩ := finite_cells_contained closureOpenCell F fin
  refine ⟨B,hB,?_⟩
  intro w hw y hy
  have hy' : y ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,d,hd⟩ := mem_iUnion₂.mp hy'
  exact b (mem_iUnion₂.mpr ⟨⟨n,d⟩,⟨y,hd,w,hw,hy⟩,hd⟩)

lemma plusCG (X : TopCat.{0}) [CWStructure X] : IsCGWH (Spaces.plus X) := by
  let := JointTopology.Homotopy.C1_6.cwGenerated X
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (X ⊕ PUnit.{1})),
    weakHausdorff_of_t2 (A := X ⊕ PUnit.{1})⟩

lemma compactCarrier [CWStructure X] (B : Subcomplex X) (h : B.IsFinite) :
    CompactSpace B.carrier := by
  let F := {d : Σ n, Cell X n | d.2 ∈ B.cells d.1}
  have e : B.carrier = ⋃ d ∈ F, closedCell X d.1 d.2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨⟨n,c.val⟩,c.property,
        (closureOpenCell n c.val) ▸ subset_closure hc⟩
    · intro hx
      obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp hx
      exact B.contains_closures _ _ hd ((closureOpenCell d.1 d.2).symm ▸ hx)
  apply isCompact_iff_compactSpace.mp
  rw [e]
  exact (show F.Finite from h).isCompact_biUnion fun d _ =>
    isCompact_range (characteristic X d.1 d.2).continuous

lemma embedCompact [CompactSpace W] [T2Space W] (hz : IsCGWH Z)
    (f : BasedMap W Z) (hf : Function.Injective f.hom) : IsEmbedding f.hom := by
  let := hz.1
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap f.hom.continuous hf ?_).isEmbedding
  intro S hs
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  rw [Set.image_eq_range]
  exact isClosed_range_of_weakHausdorff hz.2 (CompHaus.of S)
    ⟨_,f.hom.continuous.comp continuous_subtype_val⟩

def smashMap {V U : BasedSpace.{0}} (f : BasedMap V W) (g : BasedMap U Z) :
    BasedMap (smash V U) (smash W Z) :=
  smashDesc (fun a b => smashPoint W Z (f a) (g b))
    ((smashQ W Z).continuous.comp (kpMap f g))
    (fun _ => smashBase (.inl f.point_eq)) (fun _ => smashBase (.inr g.point_eq))

lemma smashInj {V U : BasedSpace.{0}} (f : BasedMap V W) (g : BasedMap U Z)
    (hf : Function.Injective f.hom) (hg : Function.Injective g.hom) :
    Function.Injective (smashMap f g).hom := by
  intro x y e
  obtain ⟨⟨a,b⟩,rfl⟩ := (smashQ V U).surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := (smashQ V U).surjective y
  apply (pairEq a c b d).mpr
  rcases (pairEq (f a) (f c) (g b) (g d)).mp e with eq|⟨h,k⟩
  · exact .inl (Prod.ext (hf (congrArg Prod.fst eq)) (hg (congrArg Prod.snd eq)))
  · exact .inr ⟨h.imp (fun p => hf (p.trans f.point_eq.symm)) (fun p => hg (p.trans g.point_eq.symm)),
      k.imp (fun p => hf (p.trans f.point_eq.symm)) (fun p => hg (p.trans g.point_eq.symm))⟩

def drop (W : BasedSpace.{0}) (X : TopCat.{0}) : BasedMap (smash W (Spaces.plus X)) W :=
  smashDesc (fun a b => Sum.elim (fun _ => a) (fun _ => W.point) b) (by
    have h : Continuous (fun p : W × (X ⊕ PUnit.{1}) =>
        Sum.elim (fun _ => p.1) (fun _ => W.point) p.2) := by
      apply Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.mpr
      exact ((continuous_fst (X := W) (Y := X)).sumElim (continuous_const (X := W × PUnit.{1}) (y := W.point))).congr (by rintro (_|_) <;> rfl)
    exact h.comp (forgetK W (Spaces.plus X))) (by rintro (_|_) <;> rfl) (fun _ => rfl)

set_option maxHeartbeats 800000 in
theorem reduction : ThomLabelSpec.reduction := by
  intro K _ T _ ev A red r X _ Y _ _ f
  let := (A.U r).cw
  let : T2Space (A.level r) := CWStructure.hausdorff (X := (A.U r).space)
  obtain ⟨B,hB,hL⟩ := finiteLabels _ (isCompact_range f.continuous)
  obtain ⟨N,g,hg⟩ := red r Y ((drop (A.level r) X).hom.comp f)
  let V := compactify (T r N)
  let U := Spaces.plus (TopCat.of B.carrier)
  let a : BasedMap V (A.level r) := ⟨⟨_,((A.U r).emb N).continuous⟩,A.basedInc r N⟩
  let b : BasedMap U (Spaces.plus X) := TheoriesSpec.plusMap
    (A := TopCat.of B.carrier) (X := X) ⟨Subtype.val,continuous_subtype_val⟩
  have hb : Function.Injective b.hom := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj e))
    · cases e
    · cases e
    · rfl
  let i := smashMap a b
  have hi : IsEmbedding i.hom := by
    let : CompactSpace V := A.compact r N
    let : T2Space V := A.haus r N
    let := compactCarrier B hB
    let : CompactSpace U := inferInstanceAs (CompactSpace (B.carrier ⊕ PUnit.{1}))
    let : T2Space U := inferInstanceAs (T2Space (B.carrier ⊕ PUnit.{1}))
    let := (smashFacts V U).2
    let : CompactSpace (smash V U) := by
      have hs : Function.Surjective (fun p : V × U => pairClass (X := V) (Y := U) p.1 p.2) := (smashQ V U).surjective
      exact hs.compactSpace (smashFacts V U).1
    exact embedCompact (smash_isCGWH _ _ (A.cg r) (plusCG X)) i
      (smashInj a b ((A.U r).emb N).injective hb)
  refine ⟨N,B,hB,i,hi,fun _ _ => rfl,?_⟩
  have lift (y : Y) : ∃ q, i q = f y := by
    by_cases e : f y = (smash (A.level r) (Spaces.plus X)).point
    · exact ⟨_,i.point_eq.trans e.symm⟩
    obtain ⟨⟨w,x⟩,h⟩ := (smashQ (A.level r) (Spaces.plus X)).surjective (f y)
    have hw : w ≠ (A.level r).point := fun u => e (h.symm.trans (smashBase (.inl u)))
    cases x with
    | inr z => exact (e (h.symm.trans (smashBase (.inr rfl)))).elim
    | inl x =>
      have hx := hL w hw x ⟨y,h.symm⟩
      have he : a (g y) = w := (hg y).trans (congrArg (drop (A.level r) X).hom h.symm)
      refine ⟨smashPoint V U (g y) (.inl ⟨x,hx⟩),?_⟩
      exact (congrArg (fun u => smashPoint (A.level r) (Spaces.plus X) u (.inl x)) he).trans h
  choose q hq using lift
  exact ⟨⟨q,hi.continuous_iff.mpr (f.continuous.congr fun y => (hq y).symm)⟩,hq⟩

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_interval_prod compactlyGenerated_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def timeMap (f : BasedMap (suspension W) Z) (t : I) : BasedMap W Z :=
  ⟨⟨fun x => f (suspMk W t x), f.hom.continuous.comp
    ((continuous_suspMk W).comp (continuous_const.prodMk continuous_id))⟩,
    (congrArg f.hom (suspMk_eq_point (.inr (.inr rfl)))).trans f.point_eq⟩

def tensorStep (f : BasedMap (suspension W) Z) (B : BasedSpace.{0}) :
    BasedMap (suspension (smash W B)) (smash Z B) := by
  let m (t : I) := smashMap (timeMap f t) (BasedMap.id B)
  refine suspDesc ⟨fun p => m p.1 p.2,?_⟩ ?_
  · apply (smashQ W B).continuous_lift_prod_right
    let : UCompactlyGeneratedSpace.{0} (Spaces.product W B) :=
      @compactlyGenerated_kification.{0} (W × B) instTopologicalSpaceProd
    let : UCompactlyGeneratedSpace.{0} (I × Spaces.product W B) :=
      compactlyGenerated_interval_prod
    refine (smashQ Z B).continuous.comp (f := fun p : I × Spaces.product W B =>
      (show Spaces.product Z B from (f (suspMk W p.1 p.2.1),p.2.2))) ?_
    apply @intoK.{0} _ (Z × B) _ instTopologicalSpaceProd _ _
    have h := (forgetK W B).comp (continuous_snd (X := I))
    exact (f.hom.continuous.comp ((continuous_suspMk W).comp
      (continuous_fst.prodMk (continuous_fst.comp h)))).prodMk (continuous_snd.comp h)
  · rintro ⟨t,q⟩ h
    change t = 0 ∨ t = 1 ∨ q = _ at h
    by_cases e : q = (smash W B).point
    · subst q; exact (m t).point_eq
    obtain ⟨⟨w,b⟩,rfl⟩ := (smashQ W B).surjective q
    exact smashBase (X := Z) (A := B) (x := f (suspMk W t w)) (a := b)
      (.inl ((congrArg f.hom (suspMk_eq_point
        (h.imp_right fun g => g.imp_right fun u => (e u).elim))).trans f.point_eq))

def tensorSeq (E : SequentialSpectrum.{0}) (B : Spaces.Objects.{0}) :
    SequentialSpectrum.{0} :=
  ⟨⟨fun n => smash (E.obj.stage n) B.val,fun n => tensorStep (E.obj.structureMap n) B.val⟩,
    fun n => smash_isCGWH _ _ (E.property n) B.property⟩

theorem labeled (E : SequentialSpectrum.{0}) (B : Spaces.Objects.{0}) :
    ThomLabelSpec.labeled E B.val (tensorSeq E B).obj.structureMap :=
  fun _ _ _ _ => rfl

open OrthogonalSpec OrthogonalComparison Enriched CategoryTheory.Limits
open HomotopicalAlgebra MonoidalCategory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

lemma vertex (X : TopCat.{0}) [CWStructure X] : ThomSpectra.HasVertex (Spaces.plus X) := by
  obtain ⟨cw,h⟩ := JointTopology.Bundles.LineClass.plusCW X
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp h
  have : n = 0 := by omega
  subst n
  obtain ⟨c,hc⟩ := mem_iUnion.mp h
  refine ⟨cw,c,Set.eq_singleton_iff_unique_mem.mpr ⟨hc,?_⟩⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,e⟩ := hc
  exact (congrArg (interiorMap _ 0 c) (Subsingleton.elim x y)).trans e

lemma proCof (p : TheoriesSpec.Presentation.{0}) (E : SequentialSpectrum.{0})
    (h : QuillenSpec.cofibrant E) : letI := p.model; IsCofibrant (prolongFunctor.obj E) := by
  let := p.model
  obtain ⟨Z,⟨hz⟩,j,hj⟩ := models.1 E h
  rw [isCofibrant_iff,cofibration_iff,p.cof_eq]
  have iso := initialIsInitial.uniqueUpToIso hz
  rw [show initial.to (prolongFunctor.obj E) = iso.hom ≫ j from initialIsInitial.hom_ext _ _]
  rw [← p.cof_eq] at hj ⊢
  exact (cofibrations OrthogonalSpectrum).comp_mem _ _ ((cofibrations _).of_isIso _) hj

lemma dayIso (p : TheoriesSpec.Presentation.{0}) (M : OrthogonalSpectrum.{0})
    (B : Spaces.Objects.{0}) : letI := p.strict
    Nonempty (tensorSeq (restrict M) B ≅ restrict (M ⊗ F B 0)) := by
  let := p.strict
  let t := p.d M (F B 0)
  obtain ⟨_,w⟩ := Convolution.tensor M B
  obtain ⟨e,he⟩ := w _ t
  let f : tensorSeq (restrict M) B ⟶ restrict (M ⊗ F B 0) := ⟨{
    level n := (tensMap t).level n
    commute := by
      intro n s z
      obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (M.val.level n) B.val).surjective z
      exact (tensMap t).natural (OrthogonalSpec.circle n s)
        (smashPoint _ _ x y) }⟩
  have : IsIso f := Exactness.levelIso f e (by
    intro n z
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (M.val.level n) B.val).surjective z
    exact (he n x y).symm)
  exact ⟨asIso f⟩

def seqMap {E G : SequentialSpectrum.{0}} (f : E ⟶ G) (B : Spaces.Objects.{0}) :
    tensorSeq E B ⟶ tensorSeq G B := ⟨{
  level n := smashMap (f.hom.level n) (BasedMap.id B.val)
  commute := by
    intro n t z
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (E.obj.stage n) B.val).surjective z
    exact congrArg (fun v => smashPoint _ B.val v y) (f.hom.commute n t x) }⟩


/-- Evaluation on a cofibrant prolongation. The derived smash is computed
on two cofibrant inputs, then the free-at-zero formula applies. -/
def onReplacement (p : TheoriesSpec.Presentation.{0}) (E : SequentialSpectrum.{0})
    (B : Spaces.Objects.{0}) (hv : ThomSpectra.HasVertex B.val) (j : ℤ) :
    TheoriesSpec.reducedHomology p E j B ≅
      stablePi (tensorSeq (restrict (derived.obj E)) B).obj j := by
  let := p.model
  let := p.strict
  let := p.closedCof
  let := p.derived
  let := p.descent
  let M := derived.obj E
  let N := prolongFunctor.obj (S B)
  let T := p.comparison.functor
  let L := localizeSpectrum.{0}
  let Q := orthQ.{0}
  let D := CofibrantObject.ι ⋙ Q
  let m : CofibrantObject OrthogonalSpectrum := ⟨M,proCof p _ (replaced E).1⟩
  let n : CofibrantObject OrthogonalSpectrum := ⟨N,proCof p _ (ThomSpectra.freeCofibrant (seqZero B) hv)⟩
  let a : T.obj (L.obj E) ≅ Q.obj M := T.mapIso
    ((roundTrip.app E).symm ≪≫ (p.restricts.some.app M).symm) ≪≫ p.comparison.counitIso.app _
  let k : N ≅ F B 0 := (proFree (seqZero B)).some
  let b : T.obj (L.obj (S B)) ≅ Q.obj N := T.mapIso
    (L.mapIso (suspensionIso B).some ≪≫ (p.restricts.some.app (F B 0)).symm) ≪≫
    p.comparison.counitIso.app _ ≪≫ Q.mapIso k.symm
  let i : T.obj (L.obj E) ⊗ T.obj (L.obj (S B)) ≅ Q.obj (M ⊗ F B 0) :=
    (a ⊗ᵢ b) ≪≫ Functor.Monoidal.μIso D m n ≪≫ Q.mapIso (Iso.refl M ⊗ᵢ k)
  exact (TheoriesSpec.homotopy j).mapIso i ≪≫
    (Theories.homotopyOnRepresentative j).app _ ≪≫
    (stableGroupFunctor j).mapIso (dayIso p M B).some.symm

/-- It suffices to prove invariance for the two arrows of the standard
replacement span, before any localization. -/
theorem comparisonOfInvariance
    (h : ∀ (X : TopCat.{0}) [CWStructure X] (E : SequentialSpectrum.{0}),
      let B : Spaces.Objects := ⟨Spaces.plus X,plusCG X⟩
      stableEquivalences (seqMap (projection.app E) B) ∧
      stableEquivalences (seqMap (kanAdjunction.unit.app (replacement.obj E)) B)) :
    ThomLabelSpec.comparison := by
  intro X _
  let B : Spaces.Objects := ⟨Spaces.plus X,plusCG X⟩
  refine ⟨plusCG X, fun E => ⟨_, labeled E B, fun p j => ?_⟩⟩
  let f := seqMap (projection.app E) B
  let g := seqMap (kanAdjunction.unit.app (replacement.obj E)) B
  have : IsIso ((stableGroupFunctor j).map f) := (h X E).1 j
  have : IsIso ((stableGroupFunctor j).map g) := (h X E).2 j
  exact ⟨onReplacement p E B (vertex X) j ≪≫
    (asIso ((stableGroupFunctor j).map g)).symm ≪≫ asIso ((stableGroupFunctor j).map f)⟩

open private isClosed_point continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
section Filtered
variable {B C : Spaces.Objects.{0}} {E G : SequentialSpectrum.{0}}

def right (E : SequentialSpectrum.{0}) (b : BasedMap B.val C.val) :
    tensorSeq E B ⟶ tensorSeq E C := ⟨{
  level n := smashMap (BasedMap.id _) b
  commute := by
    intro n t z
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (E.obj.stage n) B.val).surjective z
    rfl }⟩

lemma kclosed {B C : BasedSpace.{0}} (b : BasedMap B C) (h : IsClosedEmbedding b.hom) :
    IsClosedMap (X := Spaces.product W B) (Y := Spaces.product W C)
      (fun p => (p.1,b p.2)) := by
  intro S hs
  let : UCompactlyGeneratedSpace.{0} (Spaces.product W C) :=
    @compactlyGenerated_kification.{0} (W × C) instTopologicalSpaceProd
  apply UCompactlyGeneratedSpace.isClosed
  intro K f
  let j := Prod.map (id : W → W) b.hom
  have hj : IsClosedEmbedding j := IsClosedEmbedding.id.prodMap h
  let g : K → W × C := fun k => ((f k).1,(f k).2)
  have cg : Continuous g := (forgetK W C).comp f.continuous
  let U := g ⁻¹' range j
  have hu : IsClosed U := hj.isClosed_range.preimage cg
  let : CompactSpace U := isCompact_iff_compactSpace.mp hu.isCompact
  choose l hl using (fun u : U => u.property : ∀ u : U, ∃ p, j p = g u)
  have cl : Continuous (Y := Spaces.product W B) l := by
    refine @continuous_to_kification.{0} (W × B) instTopologicalSpaceProd (CompHaus.of U) ⟨l,?_⟩
    exact hj.isEmbedding.continuous_iff.mpr ((cg.comp continuous_subtype_val).congr fun u => (hl u).symm)
  have eq : g ⁻¹' (j '' S) = (Subtype.val : U → K) '' (l ⁻¹' S) := by
    ext k
    constructor
    · rintro ⟨p,hp,e⟩
      let u : U := ⟨k,p,e⟩
      exact ⟨u,show l u ∈ S from (hj.injective ((hl u).trans e.symm)).symm ▸ hp,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨l u,hu,hl u⟩
  change IsClosed (g ⁻¹' (j '' S))
  rw [eq]
  exact hu.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage cl)

lemma smashEmb {B C : BasedSpace.{0}} [T1Space W] [T1Space C]
    (b : BasedMap B C) (h : IsClosedEmbedding b.hom) :
    IsEmbedding (smashMap (BasedMap.id W) b).hom := by
  let i := smashMap (BasedMap.id W) b
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap i.hom.continuous
    (smashInj _ _ Function.injective_id h.injective) ?_).isEmbedding
  intro S hs
  apply (smashQ W C).isClosed_preimage.mp
  let q (Z : BasedSpace.{0}) (p : Spaces.product W Z) := smashPoint W Z p.1 p.2
  let j : Spaces.product W B → Spaces.product W C := fun p => (p.1,b p.2)
  have eq : q C ⁻¹' (i.hom '' S) = j '' (q B ⁻¹' S) ∪
      q C ⁻¹' ({(smash W C).point} ∩ i.hom '' S) := by
    ext p
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ W B).surjective z
      rcases (pairEq x p.1 (b y) p.2).mp e with k|k
      · exact .inl ⟨(x,y),hz,k⟩
      · exact .inr ⟨smashBase k.2,_,hz,e⟩
    · rintro (⟨p,hp,rfl⟩|k)
      · exact ⟨q B p,hp,rfl⟩
      · exact k.2
  change IsClosed (q C ⁻¹' (i.hom '' S))
  rw [eq]
  refine (kclosed b h _ (hs.preimage (smashQ W B).continuous)).union ?_
  by_cases u : (smash W C).point ∈ i.hom '' S
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr u)]
    have e : q C ⁻¹' {(smash W C).point} =
        (fun p : Spaces.product W C => (p.1,p.2)) ⁻¹'
          (Prod.fst ⁻¹' {W.point} ∪ Prod.snd ⁻¹' {C.point}) := by
      ext p
      exact ⟨fun e => ((pairEq p.1 W.point p.2 C.point).mp e).elim
        (fun g => .inl (congrArg Prod.fst g)) And.left,smashBase⟩
    rw [e]
    exact ((isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_snd)).preimage (forgetK W C)
  · simp [u]


variable (X : TopCat.{0}) [CWStructure X]

def Pieces := {B : Subcomplex X // B.IsFinite}

instance : Preorder (Pieces X) := Preorder.lift (fun B : Pieces X => B.val.carrier)

lemma bound (S : Set X) (hs : IsCompact S) : ∃ B : Pieces X, S ⊆ B.val.carrier := by
  obtain ⟨b,h,k⟩ := compactContainedInFiniteSubcomplex S hs
  exact ⟨⟨b,h⟩,k⟩

instance : Nonempty (Pieces X) := (bound X ∅ isCompact_empty).nonempty

lemma pieceCompact (B : Pieces X) : IsCompact B.val.carrier :=
  isCompact_iff_compactSpace.mpr (compactCarrier B.val B.property)

instance : IsDirectedOrder (Pieces X) where
  directed A B := by
    obtain ⟨D,h⟩ := bound X _ ((pieceCompact X A).union (pieceCompact X B))
    exact ⟨D,subset_union_left.trans h,subset_union_right.trans h⟩

def full : Spaces.Objects := ⟨Spaces.plus X,plusCG X⟩
def piece (B : Pieces X) : Spaces.Objects := by
  let := compactCarrier B.val B.property
  exact ⟨Spaces.plus (TopCat.of B.val.carrier),
    inferInstanceAs (UCompactlyGeneratedSpace.{0} (B.val.carrier ⊕ PUnit.{1})),
    weakHausdorff_of_t2 (A := B.val.carrier ⊕ PUnit.{1})⟩

def incl (B : Pieces X) : BasedMap (piece X B).val (full X).val :=
  TheoriesSpec.plusMap (A := TopCat.of B.val.carrier) (X := X) ⟨Subtype.val,continuous_subtype_val⟩

lemma inclClosed (B : Pieces X) : IsClosedEmbedding (incl X B).hom := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (incl X B).hom.continuous
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj e))
    · cases e
    · cases e
    · rfl
  · have c := (subcomplexClosed B.val).isClosedEmbedding_subtypeVal.isClosedMap.sumMap
      (show IsClosedMap (id : PUnit.{1} → PUnit.{1}) from IsClosedEmbedding.id.isClosedMap)
    have eq : ⇑(incl X B).hom = Sum.map (Subtype.val : B.val.carrier → X) (id : PUnit.{1} → PUnit.{1}) := by funext z; cases z <;> rfl
    change IsClosedMap ⇑(incl X B).hom
    rw [eq]; exact c

def pieces (E : SequentialSpectrum.{0}) : Pieces X ⥤ SequentialSpectrum.{0} where
  obj B := tensorSeq E (piece X B)
  map {A B} u := right E (B := piece X A) (C := piece X B)
    (TheoriesSpec.plusMap (A := TopCat.of A.val.carrier) (X := TopCat.of B.val.carrier)
      ⟨Set.inclusion (show A.val.carrier ⊆ B.val.carrier from leOfHom u),continuous_inclusion _⟩)
  map_id A := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ (E.obj.stage n) (piece X A).val).surjective z
    cases x <;> rfl
  map_comp {A B D} f g := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ (E.obj.stage n) (piece X A).val).surjective z
    cases x <;> rfl

def assembly (E : SequentialSpectrum.{0}) : Cocone (pieces X E) where
  pt := tensorSeq E (full X)
  ι := {
    app B := right (B := piece X B) (C := full X) E (incl X B)
    naturality := by
      intro A B f
      apply ObjectProperty.hom_ext
      apply SpectrumMap.ext
      intro n z
      obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ (E.obj.stage n) (piece X A).val).surjective z
      cases x <;> rfl }

abbrev Tag := Σ n, Cell X n

def tag (x : X) : Tag X := Classical.choose (show ∃ d : Tag X, x ∈ openCell X d.1 d.2 from by
  have hx : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨n,c⟩,hc⟩)

lemma memTag (x : X) : x ∈ openCell X (tag X x).1 (tag X x).2 := by
  unfold tag
  apply Classical.choose_spec (p := fun d : Tag X => x ∈ openCell X d.1 d.2)

def label (W : BasedSpace.{0}) : smash W (full X).val → Option (Tag X) := by
  classical
  let v (p : W × (X ⊕ PUnit.{1})) : Option (Tag X) :=
    if p.1 = W.point then none else Sum.elim (fun x => some (tag X x)) (fun _ => none) p.2
  have b (p : W × (full X).val) (h : p.1 = W.point ∨ p.2 = (full X).val.point) : v p = none := by
    rcases h with h|h
    · exact ite_eq_left h
    · unfold v
      rw [h]
      split <;> rfl
  exact Quot.lift v (fun p q h => (b p h.1).trans (b q h.2).symm)

/-- Use the open cell of the label as the index of each piece. The extra
index denotes the smash point. Compact probes see only finitely many indices. -/
lemma cellCover (E : SequentialSpectrum.{0}) (n : ℕ) :
    Nonempty (StableConesSpec.CellUnion (assembly X E) n) := by
  classical
  let W := E.obj.stage n
  have cg : UCompactlyGeneratedSpace.{0} W := (E.property n).1
  have : T1Space W := ⟨isClosed_point (E.property n).2⟩
  have : T1Space (full X).val := inferInstanceAs (T1Space (X ⊕ PUnit.{1}))
  refine ⟨⟨fun B => smashEmb (W := W) (incl X B) (inclClosed X B),Option (Tag X),
    label X W,?_,?_⟩⟩
  · intro d
    let S : Set (Tag X) := some ⁻¹' {d}
    obtain ⟨D,hD,h⟩ := finite_cells_contained closureOpenCell S
      ((finite_singleton d).preimage (fun _ _ _ _ e => Option.some.inj e))
    let B : Pieces X := ⟨D,hD⟩
    refine ⟨B,?_⟩
    intro z hz
    change label X W z = d at hz
    obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ W (full X).val).surjective z
    by_cases hw : w = W.point
    · exact ⟨_,((assembly X E).ι.app B).hom.level n |>.point_eq.trans (smashBase (.inl hw)).symm⟩
    cases x with
    | inr t => exact ⟨smashPoint W (piece X B).val w (.inr t),rfl⟩
    | inl x =>
      have t : tag X x ∈ S := by
        change (if w = W.point then none else some (tag X x)) = d at hz
        exact (ite_eq_right hw).symm.trans hz
      have hx := h (mem_iUnion₂.mpr ⟨tag X x,t,memTag X x⟩)
      exact ⟨smashPoint W (piece X B).val w (.inl ⟨x,hx⟩),rfl⟩
  · intro s hs
    have : UCompactlyGeneratedSpace.{0} ((assembly X E).pt.obj.stage n) :=
      ((assembly X E).pt.property n).1
    apply UCompactlyGeneratedSpace.isClosed
    intro K f
    obtain ⟨D,hD,h⟩ := finiteLabels (X := X) (W := W) _ (isCompact_range f.continuous)
    let S : Set (Tag X) := {d | d.2 ∈ D.cells d.1}
    let A : Set (Option (Tag X)) := insert none (some '' S)
    have ha (k : K) : label X W (f k) ∈ A := by
      obtain ⟨⟨w,x⟩,e⟩ := (smashQ W (full X).val).surjective (f k)
      rw [← e]
      by_cases hw : w = W.point
      · exact Or.inl (ite_eq_left hw)
      cases x with
      | inr t => exact Or.inl (ite_eq_right hw)
      | inl x =>
        have hx := h w hw x ⟨k,e.symm⟩
        exact Or.inr ⟨tag X x,cell_selected hx (memTag X x),(ite_eq_right hw).symm⟩
    exact (hs A (((show S.Finite from hD).image some).insert _)).preimage
      (f.continuous.subtype_mk ha)


lemma square (b : BasedMap B.val C.val) (f : E ⟶ G) :
    right (B := B) (C := C) E b ≫ seqMap f C =
      seqMap f B ≫ right (B := B) (C := C) G b := by
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro n z
  obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ (E.obj.stage n) B.val).surjective z
  rfl

theorem ofFinite (f : E ⟶ G) (h : ∀ B, stableEquivalences (seqMap f (piece X B))) :
    stableEquivalences (seqMap f (full X)) := by
  intro j
  let P := stableGroupFunctor.{0} j
  let t : pieces X E ⟶ pieces X G := {
    app B := seqMap f (piece X B)
    naturality := fun A B u => square (B := piece X A) (C := piece X B)
      (TheoriesSpec.plusMap (A := TopCat.of A.val.carrier) (X := TopCat.of B.val.carrier)
        ⟨Set.inclusion (show A.val.carrier ⊆ B.val.carrier from leOfHom u),continuous_inclusion _⟩) f }
  let T := Functor.whiskerRight t P
  have ht (B : Pieces X) : IsIso (T.app B) := h B j
  have : IsIso T := NatIso.isIso_of_isIso_app _
  let a := colimit.desc _ (P.mapCocone (assembly X E))
  let b := colimit.desc _ (P.mapCocone (assembly X G))
  have ha : IsIso a := StableCones.unionComparison _ _ (cellCover X E) j
  have hb : IsIso b := StableCones.unionComparison _ _ (cellCover X G) j
  have e : a ≫ P.map (seqMap f (full X)) = colimMap T ≫ b := by
    apply colimit.hom_ext
    intro B
    dsimp only [a,b]
    rw [colimit.ι_desc_assoc,ι_colimMap_assoc,colimit.ι_desc]
    change P.map ((assembly X E).ι.app B) ≫ _ =
      P.map (seqMap f (piece X B)) ≫ P.map ((assembly X G).ι.app B)
    rw [← P.map_comp,← P.map_comp]
    exact congrArg P.map (square (B := piece X B) (C := full X) (incl X B) f)
  change IsIso (P.map (seqMap f (full X)))
  rw [← isIso_comp_left_iff a,e]
  infer_instance

end Filtered
open private adj uncurryTime from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open JointGeometry.StableModels.SuspensionGeometry.Specs ThomSpectra.Spheres

section Suspension
variable (W B : BasedSpace.{0}) [UCompactlyGeneratedSpace.{0} W] [UCompactlyGeneratedSpace.{0} B]

def put (W : BasedSpace.{0}) (s : I) : BasedMap W (suspension W) :=
  timeMap (BasedMap.id _) s

def slide : BasedMap (smash W (suspension B)) (suspension (smash W B)) := by
  letI := compactlyGenerated_interval_prod.{0} (A := B)
  have : UCompactlyGeneratedSpace.{0} (suspension B) :=
    uCompactlyGeneratedSpace_of_coinduced (continuous_suspMk B)
      (show IsQuotientMap (fun p : I × B => suspMk B p.1 p.2) from isQuotientMap_quot_mk).eq_coinduced
  let m := put (smash W B)
  refine adj.symm ?_
  refine suspDesc ⟨_,(uncurryTime m).mp (continuous_suspMk _)⟩ ?_
  rintro ⟨s,b⟩ h
  apply BasedMap.ext
  intro w
  exact suspMk_eq_point (X := smash W B) (x := smashPoint W B w b)
    (h.imp_right fun p => p.imp_right fun e => smashBase (.inr e))

def unslide : BasedMap (suspension (smash W B)) (smash W (suspension B)) := by
  let m (s : I) := smashMap (BasedMap.id W) (put B s)
  refine suspDesc ⟨fun p => m p.1 p.2,?_⟩ ?_
  · apply (uncurryTime m).mpr
    let g := BasedMap.id (smash W (suspension B))
    let := compactlyGenerated_interval_prod.{0} (A := B)
    have : UCompactlyGeneratedSpace.{0} (suspension B) :=
      uCompactlyGeneratedSpace_of_coinduced (continuous_suspMk B)
        (show IsQuotientMap (fun p : I × B => suspMk B p.1 p.2) from isQuotientMap_quot_mk).eq_coinduced
    exact (adj g).hom.continuous.comp (continuous_suspMk B)
  · rintro ⟨s,z⟩ h
    change s = 0 ∨ s = 1 ∨ z = _ at h
    by_cases hz : z = (smash W B).point
    · subst z; exact (m s).point_eq
    obtain ⟨⟨w,b⟩,rfl⟩ := (smashQ W B).surjective z
    exact smashBase (X := W) (A := suspension B) (x := w) (a := suspMk B s b)
      (.inr (suspMk_eq_point (h.imp_right fun e => e.imp_right fun q => (hz q).elim)))

def slideHomeo : smash W (suspension B) ≃ₜ suspension (smash W B) where
  toFun := (slide W B).hom
  invFun := (unslide W B).hom
  continuous_toFun := (slide W B).hom.continuous
  continuous_invFun := (unslide W B).hom.continuous
  left_inv z := by
    obtain ⟨⟨w,b⟩,rfl⟩ := (smashQ W (suspension B)).surjective z
    induction b using Quot.ind with | mk p => rfl
  right_inv z := by
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨s,b⟩ := p
      obtain ⟨⟨w,y⟩,rfl⟩ := (smashQ W B).surjective b
      rfl

end Suspension

variable {E G : SequentialSpectrum.{0}}
def sphereSlide (E : SequentialSpectrum.{0}) (d : ℕ) :
    tensorSeq E (K (d+1)) ⟶ suspensionFunctor.obj (tensorSeq E (K d)) := ⟨{
  level n := @slide (E.obj.stage n) (K d).val (E.property n).1 (K d).property.1
  commute := by
    intro n t z
    obtain ⟨⟨w,b⟩,rfl⟩ := (smashQ (E.obj.stage n) (suspension (K d).val)).surjective z
    induction b using Quot.ind with | mk p => rfl }⟩

instance (E : SequentialSpectrum.{0}) (d : ℕ) : IsIso (sphereSlide E d) :=
  Exactness.levelIso _ (fun n =>
    @slideHomeo (E.obj.stage n) (K d).val (E.property n).1 (K d).property.1) (fun _ _ => rfl)

def zeroIncl (E : SequentialSpectrum.{0}) : E ⟶ tensorSeq E (K 0) := ⟨{
  level n := by
    let W := E.obj.stage n
    let := (E.property n).1
    refine ⟨⟨fun x => smashPoint W two.val x true, (smashQ W two.val).continuous.comp (f := fun x : W => (show Spaces.product W two.val from (x,true))) ?_⟩,
      smashBase (.inl rfl)⟩
    exact @intoK.{0} W (W × two.val) _ instTopologicalSpaceProd _ _
      (continuous_id.prodMk (continuous_const (y := (show two.val from true))))
  commute _ _ _ := rfl }⟩

instance (E : SequentialSpectrum.{0}) : IsIso (zeroIncl E) := by
  have h (n : ℕ) : ∃ g : BasedMap (smash (E.obj.stage n) two.val) (E.obj.stage n),
      (∀ x, g (smashPoint _ two.val x true) = x) := by
    let W := E.obj.stage n
    let m (w : W) (b : Bool) := if b then w else W.point
    refine ⟨smashDesc (X := W) (Y := two.val) m ?_ (by intro b; cases b <;> rfl)
      (fun x => rfl), fun x => rfl⟩
    have hc : Continuous (fun p : W × Bool => m p.1 p.2) :=
      continuous_prod_of_discrete_right.mpr (by intro b; cases b; exact continuous_const; exact continuous_id)
    exact hc.comp (forgetK W two.val)
  choose g hg using h
  refine Exactness.levelIso _ (fun n => {
    toFun := ((zeroIncl E).hom.level n).hom
    invFun := (g n).hom
    continuous_toFun := ((zeroIncl E).hom.level n).hom.continuous
    continuous_invFun := (g n).hom.continuous
    left_inv := hg n
    right_inv := ?_ }) (fun _ _ => rfl)
  intro z
  obtain ⟨⟨w,b⟩,rfl⟩ := (smashQ (E.obj.stage n) two.val).surjective z
  change Bool at b
  cases b
  · have e := smashBase (X := E.obj.stage n) (A := two.val) (x := w) (a := false) (.inr rfl)
    exact (congrArg ((zeroIncl E).hom.level n).hom
      ((congrArg (g n).hom e).trans (g n).point_eq)).trans
        (((zeroIncl E).hom.level n).point_eq.trans e.symm)
  · exact congrArg ((zeroIncl E).hom.level n).hom (hg n w)

local instance : stableEquivalences.{0}.HasTwoOutOfThreeProperty :=
  StableModel.stableTwo (𝟭 ConvenientSpectrum.{0})

lemma weakIso (f : E ⟶ G) [IsIso f] : stableEquivalences f :=
  fun j => show IsIso ((stableGroupFunctor j).map f) by infer_instance

theorem sphereStable (f : E ⟶ G) (hf : stableEquivalences f) (d : ℕ) :
    stableEquivalences (seqMap f (K d)) := by
  induction d with
  | zero =>
    apply stableEquivalences.of_precomp (zeroIncl E) _ (weakIso _)
    have e : zeroIncl E ≫ seqMap f (K 0) = f ≫ zeroIncl G := by
      apply ObjectProperty.hom_ext; exact SpectrumMap.ext fun _ _ => rfl
    rw [e]
    exact stableEquivalences.comp_mem _ _ hf (weakIso _)
  | succ d ih =>
    apply stableEquivalences.of_postcomp _ (sphereSlide G d) (weakIso _)
    have e : seqMap f (K (d+1)) ≫ sphereSlide G d =
        sphereSlide E d ≫ suspensionFunctor.map (seqMap f (K d)) := by
      apply ObjectProperty.hom_ext
      apply SpectrumMap.ext
      intro n z
      obtain ⟨⟨w,b⟩,rfl⟩ := (smashQ (E.obj.stage n) (suspension (K d).val)).surjective z
      induction b using Quot.ind with | mk p => rfl
    rw [e]
    exact stableEquivalences.comp_mem _ _ (weakIso _) ((Quillen.stableSusp _).mpr ih)

section Attach
open StableConesSpec StableCones
open JointGeometry.StableExcision.Specs
open private continuous_kprod_lift_right from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {B C D : Spaces.Objects.{0}}

def extendsTime (b : BasedMap B.val C.val) : Prop :=
  ∀ (Z : BasedSpace.{0}) (g : BasedMap C.val Z) (h : C(I × B.val,Z)),
    (∀ x, h (0,x) = g (b x)) → (∀ t, h (t,B.val.point) = Z.point) →
    ∃ H : C(I × C.val,Z), (∀ y, H (0,y) = g y) ∧ ∀ t x, H (t,b x) = h (t,x)

lemma tensorHEP (b : BasedMap B.val C.val) (h : extendsTime (B := B) (C := C) b)
    (W : BasedSpace.{0}) (hw : IsCGWH W) :
    hep (smashMap (BasedMap.id W) b) := by
  let := hw.1
  let := B.property.1
  let := C.property.1
  intro Z _ g l l₀ lp
  let L (t : I) : BasedMap (smash W B.val) Z :=
    ⟨⟨fun x => l (t,x),l.continuous.comp (continuous_const.prodMk continuous_id)⟩,lp t⟩
  obtain ⟨u,hu,he⟩ := h (Spaces.mappingSpace W Z) (adj g)
    ⟨_,(uncurryTime L).mp l.continuous⟩
    (fun x => BasedMap.ext fun w => l₀ (smashPoint W B.val w x))
    (fun t => (adj (L t)).point_eq)
  let U (t : I) : BasedMap C.val (Spaces.mappingSpace W Z) :=
    ⟨⟨fun x => u (t,x),u.continuous.comp (continuous_const.prodMk continuous_id)⟩,by
      exact (congrArg (fun x => u (t,x)) b.point_eq.symm).trans
        ((he t B.val.point).trans (adj (L t)).point_eq)⟩
  let m (t : I) : BasedMap (smash W C.val) Z := adj.symm (U t)
  refine ⟨⟨_,(uncurryTime m).mpr ?_⟩,?_,?_⟩
  · exact u.continuous
  · intro z
    obtain ⟨⟨w,y⟩,rfl⟩ := (smashQ W C.val).surjective z
    exact congrArg (fun a : BasedMap W Z => a w) (hu y)
  · intro t z
    obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ W B.val).surjective z
    exact congrArg (fun a : BasedMap W Z => a w) (he t x)

structure CollapseData (b : BasedMap B.val C.val) (D : Spaces.Objects.{0}) where
  q : BasedMap C.val D.val
  quotient : IsQuotientMap q.hom
  base : ∀ x, q x = D.val.point ↔ x ∈ range b.hom
  inj : ∀ x y, q x = q y → q x ≠ D.val.point → x = y

variable {b : BasedMap B.val C.val} (c : CollapseData (B := B) (C := C) b D)
include c in
lemma collapseHomeo (W : BasedSpace.{0}) :
    ∃ e : quotientSpace (smashMap (BasedMap.id W) b) ≃ₜ smash W D.val,
      ∀ w y, e (Quot.mk _ (smashPoint W C.val w y)) = smashPoint W D.val w (c.q y) := by
  let i := smashMap (BasedMap.id W) b
  let q := smashMap (BasedMap.id W) c.q
  let p : BasedMap (smash W C.val) (quotientSpace i) :=
    ⟨⟨Quot.mk _,continuous_quot_mk⟩,rfl⟩
  have pb (w : W) (y : C.val) (h : c.q y = D.val.point) :
      p (smashPoint W C.val w y) = (quotientSpace i).point := by
    obtain ⟨x,rfl⟩ := (c.base y).mp h
    exact Quot.sound ⟨⟨smashPoint W B.val w x,rfl⟩,_,i.point_eq⟩
  have hi (z) (h : z ∈ range i.hom) : q z = (smash W D.val).point := by
    obtain ⟨a,rfl⟩ := h
    obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ W B.val).surjective a
    exact smashBase (X := W) (A := D.val) (x := w) (a := c.q (b x))
      (.inr ((c.base _).mpr ⟨x,rfl⟩))
  let u : C(quotientSpace i,smash W D.val) :=
    ⟨Quot.lift q.hom (fun z t h => (hi z h.1).trans (hi t h.2).symm),
      continuous_quot_lift _ q.hom.continuous⟩
  choose s hs using c.quotient.surjective
  have hs' (w : W) (y : C.val) :
      p (smashPoint W C.val w (s (c.q y))) = p (smashPoint W C.val w y) := by
    by_cases h : c.q y = D.val.point
    · exact (pb w _ ((hs _).trans h)).trans (pb w y h).symm
    exact congrArg (fun z => p (smashPoint W C.val w z)) (c.inj _ _ (hs _).symm h).symm
  let v : BasedMap (smash W D.val) (quotientSpace i) := by
    refine smashDesc (fun w y => p (smashPoint W C.val w (s y))) ?_
      (fun _ => (congrArg p.hom (smashBase (.inl rfl))).trans p.point_eq)
      (fun w => pb w _ (hs _))
    let := C.property.1
    apply continuous_kprod_lift_right c.quotient
    exact (p.hom.continuous.comp (smashQ W C.val).continuous).congr fun z => (hs' z.1 z.2).symm
  refine ⟨⟨⟨u,v.hom,?_,?_⟩,u.continuous,v.hom.continuous⟩,fun _ _ => rfl⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro a
    obtain ⟨⟨w,y⟩,rfl⟩ := (smashQ W C.val).surjective a
    exact hs' w y
  · intro z
    obtain ⟨⟨w,y⟩,rfl⟩ := (smashQ W D.val).surjective z
    exact congrArg (smashPoint W D.val w) (hs y)

def strictIso (E : SequentialSpectrum.{0}) (a : CollapseData (B := B) (C := C) b D) :
    strictCofiber (right (B := B) (C := C) E b).hom ≅ (tensorSeq E D).obj := by
  let A := strictCofiber (right (B := B) (C := C) E b).hom
  let Y := (tensorSeq E D).obj
  choose e he using fun n => collapseHomeo a (E.obj.stage n)
  have hp (n) : e n (A.stage n).point = (Y.stage n).point :=
    (he n _ _).trans (smashBase (.inl rfl))
  let f : A ⟶ Y := {
    level n := ⟨⟨e n,(e n).continuous⟩,hp n⟩
    commute := by
      intro n t z
      refine Quot.inductionOn z ?_
      intro y
      obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ (E.obj.stage n) C.val).surjective y
      exact (he _ (E.obj.structureMap n (suspMk _ t w)) x).trans
        (congrArg (fun v => Y.structureMap n (suspMk _ t v)) (he n w x).symm) }
  let g : Y ⟶ A := {
    level n := ⟨⟨(e n).symm,(e n).symm.continuous⟩,(e n).symm_apply_eq.mpr (hp n).symm⟩
    commute := by
      intro n t z
      apply (e (n+1)).injective
      exact ((e _).apply_symm_apply _).trans ((f.commute n t ((e n).symm z)).trans
        (congrArg (fun v => Y.structureMap n (suspMk _ t v)) ((e n).apply_symm_apply z))).symm }
  exact ⟨f,g,SpectrumMap.ext fun n z => (e n).symm_apply_apply z,
    SpectrumMap.ext fun n z => (e n).apply_symm_apply z⟩

def coneProjection (E : SequentialSpectrum.{0}) (a : CollapseData (B := B) (C := C) b D) :=
  coneToStrict (right (B := B) (C := C) E b).hom ≫ (strictIso E a).hom

lemma coneEval (E : SequentialSpectrum.{0}) (a : CollapseData (B := B) (C := C) b D)
    (n : ℕ) (w : E.obj.stage n) (y : C.val) :
    (coneProjection E a).level n (coneInclusion ((right (B := B) (C := C) E b).hom.level n)
      (smashPoint _ C.val w y)) = smashPoint _ D.val w (a.q y) :=
  (collapseHomeo a (E.obj.stage n)).choose_spec w y

lemma coneStable (E : SequentialSpectrum.{0}) (a : CollapseData (B := B) (C := C) b D)
    (hb : extendsTime (B := B) (C := C) b) : stableEquivalence (coneProjection E a) := by
  intro j
  let i := right (B := B) (C := C) E b
  have : IsIso ((stablePiFunctor j).map (coneToStrict i.hom)) :=
    coneToStrict_equivalence i (fun n => tensorHEP b hb _ (E.property n)) j
  change IsIso ((stablePiFunctor j).map (coneToStrict i.hom ≫ (strictIso E a).hom))
  rw [Functor.map_comp]
  infer_instance

/-- Compare the two mapping cones with the levelwise strict quotients.
The map on the quotients tensors f with the quotient label space. -/
lemma attach (f : E ⟶ G) (a : CollapseData (B := B) (C := C) b D)
    (hb : extendsTime (B := B) (C := C) b)
    (hB : stableEquivalences (seqMap f B)) (hD : stableEquivalences (seqMap f D)) :
    stableEquivalences (seqMap f C) := by
  let i := right (B := B) (C := C) E b
  let k := right (B := B) (C := C) G b
  have e : i.hom ≫ (seqMap f C).hom = (seqMap f B).hom ≫ k.hom :=
    congrArg (fun u : tensorSeq E B ⟶ tensorSeq G C => u.hom) (square (B := B) (C := C) b f)
  apply StableModel.middleStable (seqMap f B).hom (seqMap f C).hom e hB
  let m := cofiberMap (seqMap f B).hom (seqMap f C).hom e
  have eq : m ≫ coneProjection G a = coneProjection E a ≫ (seqMap f D).hom := by
    apply SpectrumMap.ext
    intro n z
    refine Quot.inductionOn z ?_
    rintro (y|⟨s,x⟩)
    · obtain ⟨⟨w,u⟩,rfl⟩ := (smashQ (E.obj.stage n) C.val).surjective y
      exact (coneEval G a n (f.hom.level n w) u).trans
        (congrArg ((seqMap f D).hom.level n).hom (coneEval E a n w u).symm)
    · exact ((strictIso G a).hom.level n).point_eq.trans
        ((congrArg ((seqMap f D).hom.level n).hom ((strictIso E a).hom.level n).point_eq).trans
          ((seqMap f D).hom.level n).point_eq).symm
  intro j
  let P := stablePiFunctor j
  have : IsIso (P.map (coneProjection E a)) := coneStable E a hb j
  have : IsIso (P.map (coneProjection G a)) := coneStable G a hb j
  have : IsIso (P.map (seqMap f D).hom) := hD j
  change IsIso (P.map m)
  rw [← isIso_comp_right_iff _ (P.map (coneProjection G a)),← P.map_comp,eq,P.map_comp]
  infer_instance

end Attach

section Cell
open P202.Topology.HomotopyExtension
open private chartBase chartEq bd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_6
variable {B C : Spaces.Objects.{0}} {n : ℕ}

structure CellStep (B C : Spaces.Objects.{0}) (n : ℕ) where
  i : BasedMap B.val C.val
  inj : Function.Injective i.hom
  disk : C(P202.Cellular.Disk n,C.val)
  edge : C(P202.Cellular.Sphere n,B.val)
  onEdge : ∀ z, disk (boundaryInclusion n z) = i (edge z)
  interior : ∀ z, disk (interiorInclusion n z) ∉ range i.hom
  unique : Function.Injective (fun z => disk (interiorInclusion n z))
  cover : ∀ x, x ∈ range i.hom ∨ ∃ z, disk (interiorInclusion n z) = x

variable [CompactSpace B.val] [T2Space B.val] [CompactSpace C.val] [T2Space C.val]
variable (s : CellStep B C n)

include s in
omit [T2Space B.val] [CompactSpace C.val] in
lemma glue {Y : Type} [TopologicalSpace Y] (f : C(B.val,Y)) (g : C(P202.Cellular.Disk n,Y))
    (e : ∀ z, g (boundaryInclusion n z) = f (s.edge z)) :
    ∃ u : C(C.val,Y), (∀ y, u (s.i y) = f y) ∧ ∀ z, u (s.disk z) = g z := by
  let p := Sum.elim s.i.hom s.disk
  let a := Sum.elim f g
  have sur : Function.Surjective p := by
    intro x
    rcases s.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact ⟨.inl y,rfl⟩
    · exact ⟨.inr (interiorInclusion n z),rfl⟩
  have cp : Continuous p := s.i.hom.continuous.sumElim s.disk.continuous
  have hp := cp.isClosedMap.isQuotientMap cp sur
  have hi (v y) (h : p v = s.i y) : a v = f y := by
    rcases v with x|z
    · exact congrArg f (s.inj h)
    · rcases disk_point_alternative z with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact (e u).trans (congrArg f (s.inj ((s.onEdge u).symm.trans h)))
      · exact (s.interior u ⟨y,h.symm⟩).elim
  have hd (v z) (h : p v = s.disk z) : a v = g z := by
    rcases disk_point_alternative z with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact (hi v _ (h.trans (s.onEdge u))).trans (e u).symm
    rcases v with x|w
    · exact (s.interior u ⟨x,h⟩).elim
    rcases disk_point_alternative w with ⟨r,rfl⟩|⟨r,rfl⟩
    · exact (s.interior u ⟨_,(s.onEdge r).symm.trans h⟩).elim
    exact congrArg (fun t => g (interiorInclusion n t)) (s.unique h)
  choose r hr using sur
  refine ⟨⟨a ∘ r,hp.continuous_iff.mpr ((f.continuous.sumElim g.continuous).congr ?_)⟩,
    fun y => hi _ y (hr _),fun z => hd _ z (hr _)⟩
  rintro (y|z)
  · exact (hi _ y (hr (s.i y))).symm
  · exact (hd _ z (hr (s.disk z))).symm

lemma cellHEP : extendsTime (B := B) (C := C) s.i := by
  intro Z g h h₀ hp
  let b : C(P202.Cellular.Sphere n × I,Z) :=
    ⟨fun p => h (p.2,s.edge p.1),h.continuous.comp
      (continuous_snd.prodMk (s.edge.continuous.comp continuous_fst))⟩
  obtain ⟨m,m₀,me⟩ := diskHomotopyExtension n (g.hom.comp s.disk) b
    (fun z => (h₀ _).trans (congrArg g.hom (s.onEdge z).symm))
  let f : C(B.val,C(I,Z)) := (h.comp ⟨Prod.swap,continuous_swap⟩).curry
  obtain ⟨u,ui,ud⟩ := glue s f m.curry (fun z => ContinuousMap.ext fun t => me z t)
  refine ⟨u.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,fun t x => DFunLike.congr_fun (ui x) t⟩
  intro x
  rcases s.cover x with ⟨y,rfl⟩|⟨z,rfl⟩
  · exact (DFunLike.congr_fun (ui y) 0).trans (h₀ y)
  · exact (DFunLike.congr_fun (ud _) 0).trans (m₀ _)

lemma ballSphere (n : ℕ) :
    ∃ p : C(P202.Cellular.Disk n,(K n).val),
      (∀ z, p (boundaryInclusion n z) = (K n).val.point) ∧
      (∀ z, p (interiorInclusion n z) ≠ (K n).val.point) ∧
      Function.Injective (fun z => p (interiorInclusion n z)) ∧
      ∀ x : (K n).val, x = (K n).val.point ∨ x ∈ range p := by
  obtain ⟨d,hd⟩ := JointTopology.Homotopy.HCubeSphere.disk n
  let p := (q n).comp ⟨d.symm,d.symm.continuous⟩
  have ne (z : OpenDisk n) : ¬ bd (d.symm (interiorInclusion n z)) := by
    intro e
    have hz := (hd _).mpr e
    rw [d.apply_symm_apply] at hz
    have h : ‖z.val‖ = 1 := by
      change z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 at hz
      simpa only [Metric.mem_sphere,dist_zero_right] using hz
    exact (ne_of_lt (show ‖z.val‖ < 1 by simpa only [Metric.mem_ball,dist_zero_right] using z.property)) h
  refine ⟨p,?_,?_,?_,?_⟩
  · intro z
    apply q_boundary
    apply (hd _).mp
    erw [d.apply_symm_apply]
    exact z.property
  · intro z e
    exact ((chartBase two n _ true).mp e).elim (ne z) (by intro h; cases h)
  · intro x y h
    rcases chartEq two n (d.symm (interiorInclusion n x)) (d.symm (interiorInclusion n y))
        true true h with k|k
    · exact Subtype.ext (congrArg (fun u : P202.Cellular.Disk n => u.val) (d.symm.injective k.1))
    · exact (k.1.elim (ne x) (by intro h; cases h)).elim
  · intro x
    rcases q_cases (d := n) x with e|⟨t,rfl⟩
    · exact .inl e
    · exact .inr ⟨d t,congrArg (q n) (d.symm_apply_apply t)⟩

lemma cellCollapse : Nonempty (CollapseData (B := B) (C := C) s.i (K n)) := by
  obtain ⟨p,pe,pn,pi,ps⟩ := ballSphere n
  obtain ⟨u,ui,ud⟩ := glue s (ContinuousMap.const _ (K n).val.point) p pe
  have ub : u C.val.point = (K n).val.point :=
    (congrArg u s.i.point_eq.symm).trans (ui _)
  have sur : Function.Surjective u := by
    intro x
    rcases ps x with h|⟨t,rfl⟩
    · exact ⟨_,ub.trans h.symm⟩
    · exact ⟨_,ud t⟩
  have cl : IsClosedMap u := by
    let := (K n).property.1
    intro S hs
    let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
    rw [Set.image_eq_range]
    exact isClosed_range_of_weakHausdorff (K n).property.2 (CompHaus.of S)
      ⟨_,u.continuous.comp continuous_subtype_val⟩
  refine ⟨⟨⟨u,ub⟩,cl.isQuotientMap u.continuous sur,?_,?_⟩⟩
  · intro x
    constructor
    · intro h
      rcases s.cover x with k|⟨z,rfl⟩
      · exact k
      · exact (pn z ((ud _).symm.trans h)).elim
    · rintro ⟨y,rfl⟩
      exact ui y
  · intro x y e h
    rcases s.cover x with ⟨v,rfl⟩|⟨z,rfl⟩
    · exact (h (ui v)).elim
    rcases s.cover y with ⟨v,rfl⟩|⟨w,rfl⟩
    · exact (h (e.trans (ui v))).elim
    exact congrArg (fun t => s.disk (interiorInclusion n t))
      (pi ((ud _).symm.trans (e.trans (ud _))))

theorem cellStable (f : E ⟶ G) (hf : stableEquivalences f) (h : stableEquivalences (seqMap f B))
    (a : CellStep B C n) : stableEquivalences (seqMap f C) :=
  attach f (cellCollapse a).some (cellHEP a) h (sphereStable f hf n)
end Cell

section Finite
open private closedCell_subset_cell_union_skeleton from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
open P202.Topology.HomotopyExtension
variable (X : TopCat.{0}) [CWStructure X]

def support (A : Pieces X) : Set (Tag X) := {d | d.2 ∈ A.val.cells d.1}

/-- Deleting a cell of maximal dimension leaves a subcomplex, since every
other attaching boundary is contained in strictly lower dimensions. -/
lemma removeCell (A : Pieces X) (ha : (support X A).Nonempty) :
    ∃ (B : Pieces X) (n : ℕ), support X B ⊂ support X A ∧ Nonempty (CellStep (piece X B) (piece X A) n) := by
  classical
  have fin : (support X A).Finite := A.property
  obtain ⟨⟨n,c⟩,hc,hm⟩ := fin.toFinset.exists_max_image Sigma.fst
    (by obtain ⟨x,hx⟩ := ha; exact ⟨x,fin.mem_toFinset.mpr hx⟩)
  simp only [Set.Finite.mem_toFinset] at hc hm
  let S (m : ℕ) := {d : Cell X m | d ∈ A.val.cells m ∧ (⟨m,d⟩ : Tag X) ≠ ⟨n,c⟩}
  let U := ⋃ m, ⋃ d : S m, openCell X m d.val
  have low {k : ℕ} (hk : k ≤ n) {x : X} (hx : x ∈ A.val.carrier)
      (hl : x ∈ skeletonLT X k) : x ∈ U := by
    obtain ⟨m,lt,h⟩ := mem_iUnion₂.mp hl
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    have ne : (⟨m,d⟩ : Tag X) ≠ ⟨n,c⟩ := fun e =>
      (ne_of_lt (lt_of_lt_of_le lt hk)) (congrArg Sigma.fst e)
    exact mem_iUnion₂.mpr ⟨m,⟨d,cell_selected hx hd,ne⟩,hd⟩
  let D : Subcomplex X := {
    cells := S
    contains_closures := by
      intro m d hd x hx
      have h := A.val.contains_closures m d hd.1 hx
      rw [closureOpenCell] at hx
      rcases closedCell_subset_cell_union_skeleton m d hx with k|k
      · exact mem_iUnion₂.mpr ⟨m,⟨d,hd⟩,k⟩
      · exact low (hm ⟨m,d⟩ hd.1) h k }
  have sub : {d : Tag X | d.2 ∈ D.cells d.1} ⊆ support X A := fun _ h => h.1
  let B : Pieces X := ⟨D,fin.subset sub⟩
  have inc : D.carrier ⊆ A.val.carrier := by
    intro x hx
    obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨m,⟨d.val,d.property.1⟩,hd⟩
  let i : BasedMap (piece X B).val (piece X A).val :=
    TheoriesSpec.plusMap (A := TopCat.of D.carrier) (X := TopCat.of A.val.carrier)
      ⟨Set.inclusion inc,continuous_inclusion _⟩
  have diskIn (z : P202.Cellular.Disk n) := selected_disk_mem closureOpenCell A.val c hc z
  have edgeIn (z : P202.Cellular.Sphere n) : boundaryMap X n c z ∈ D.carrier :=
    low le_rfl (diskIn (boundaryInclusion n z)) (CWStructure.boundary_lands n c (mem_univ z))
  let disk : C(P202.Cellular.Disk n,(piece X A).val) :=
    ⟨fun z => Sum.inl ⟨_,diskIn z⟩,continuous_inl.comp ((characteristic X n c).continuous.subtype_mk _)⟩
  let edge : C(P202.Cellular.Sphere n,(piece X B).val) :=
    ⟨fun z => Sum.inl ⟨_,edgeIn z⟩,continuous_inl.comp
      (((characteristic X n c).continuous.comp (continuous_subtype_val.subtype_mk
        (fun z : P202.Cellular.Sphere n => Metric.sphere_subset_closedBall z.property))).subtype_mk _)⟩
  refine ⟨B,n,⟨sub,fun h => (h hc).2 rfl⟩,⟨⟨i,?_,disk,edge,fun _ => rfl,?_,?_,?_⟩⟩⟩
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Set.inclusion_injective inc (Sum.inl.inj e))
    · cases e
    · cases e
    · rfl
  · rintro z ⟨x|x,e⟩
    · have eq : x.val = interiorMap X n c z := congrArg Subtype.val (Sum.inl.inj e)
      have t : c ∈ D.cells n := cell_selected x.property ⟨z,eq.symm⟩
      exact t.2 rfl
    · cases e
  · intro x y e
    exact (CWStructure.interior_embedding n c).injective (congrArg Subtype.val (Sum.inl.inj e))
  · rintro (x|x)
    · obtain ⟨m,d,hd⟩ := mem_iUnion₂.mp x.property
      by_cases e : (⟨m,d.val⟩ : Tag X) = ⟨n,c⟩
      · have h : x.val ∈ openCell X n c :=
          (show x.val ∈ openCell X (⟨n,c⟩ : Tag X).1 (⟨n,c⟩ : Tag X).2 by rw [← e]; exact hd)
        obtain ⟨z,hz⟩ := h
        exact .inr ⟨z,congrArg Sum.inl (Subtype.ext hz)⟩
      · have h : x.val ∈ D.carrier := mem_iUnion₂.mpr ⟨m,⟨d.val,d.property,e⟩,hd⟩
        exact .inl ⟨Sum.inl ⟨_,h⟩,rfl⟩
    · exact .inl ⟨Sum.inr x,rfl⟩

instance pieceT2 (A : Pieces X) : T2Space (piece X A).val :=
  inferInstanceAs (T2Space (A.val.carrier ⊕ PUnit.{1}))

instance pieceCompactSpace (A : Pieces X) : CompactSpace (piece X A).val := by
  let := compactCarrier A.val A.property
  exact inferInstanceAs (CompactSpace (A.val.carrier ⊕ PUnit.{1}))

lemma emptyStable (A : Pieces X) (ha : ¬ (support X A).Nonempty) (f : E ⟶ G) :
    stableEquivalences (seqMap f (piece X A)) := by
  have h (M : SequentialSpectrum.{0}) (n : ℕ) (z : (tensorSeq M (piece X A)).obj.stage n) :
      z = ((tensorSeq M (piece X A)).obj.stage n).point := by
    obtain ⟨⟨w,x⟩,rfl⟩ := (smashQ (M.obj.stage n) (piece X A).val).surjective z
    cases x with
    | inr x => exact smashBase (.inr rfl)
    | inl x =>
      obtain ⟨m,c,_⟩ := mem_iUnion₂.mp x.property
      exact (ha ⟨⟨m,c.val⟩,c.property⟩).elim
  let g : tensorSeq G (piece X A) ⟶ tensorSeq E (piece X A) := ⟨{
    level _ := BasedMap.const _ _
    commute := fun n _ _ => (h E (n+1) _).symm }⟩
  have : IsIso (seqMap f (piece X A)) := by
    refine ⟨⟨g,?_,?_⟩⟩
    · apply ObjectProperty.hom_ext
      exact SpectrumMap.ext fun n x => (h E n x).symm
    · apply ObjectProperty.hom_ext
      exact SpectrumMap.ext fun n x => (h G n _).trans (h G n x).symm
  exact weakIso _

theorem finiteStable (f : E ⟶ G) (hf : stableEquivalences f) (A : Pieces X) :
    stableEquivalences (seqMap f (piece X A)) := by
  induction A using WellFounded.induction (measure (fun A => (support X A).ncard)).wf with
  | h A ih =>
    by_cases ha : (support X A).Nonempty
    · obtain ⟨B,n,lt,⟨a⟩⟩ := removeCell X A ha
      exact cellStable f hf (ih B (Set.ncard_lt_ncard lt A.property)) a
    · exact emptyStable X A ha f

theorem labelStable (f : E ⟶ G) (hf : stableEquivalences f) :
    stableEquivalences (seqMap f (full X)) :=
  ofFinite X f (finiteStable X f hf)
end Finite

theorem comparison : ThomLabelSpec.comparison := by
  apply comparisonOfInvariance
  intro X _ E
  exact ⟨labelStable X _ (replaced E).2,
    labelStable X _ (Quillen.unitStable _ (replaced E).1)⟩

end IndexGeometry.TOP05.ThomLabels
