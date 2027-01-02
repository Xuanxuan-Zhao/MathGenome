import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrthogonalMonoidAxiom
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PushoutProduct

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open HomotopicalAlgebra MonoidalCategory Topology
namespace IndexGeometry.TOP05.OrthogonalMonoidAxiom
open OrthogonalMonoidAxiomSpec OrthogonalComparison ConvolutionSpec OrthogonalSpec
open LevelSpec StableModelSpec LevelModel StableModel
universe u
section Saturation

def towerOrder : ℕ ≃o TowerIndex.{u} :=
  ULift.orderIso.{u}.symm.trans
    (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))

def embedded : MorphismProperty Sp.{u} := fun _ _ i =>
  ∀ n, IsEmbedding (orth.map i n).hom

theorem towerEmbeddings {K : MorphismProperty Sp.{u}} [K.RespectsIso]
    (h : K ≤ embedded) {D : TowerIndex.{u} ⥤ Sp.{u}} {c : Cocone D}
    (hc : IsColimit c) (legs : ∀ j, K (c.ι.app j)) :
    embeddings (orthFinal D) := by
  intro j
  let e := hc.coconePointUniqueUpToIso (orthFinal D).hc
  have eq : c.ι.app j ≫ e.hom = (orthFinal D).s.ι.app j :=
    hc.comp_coconePointUniqueUpToIso_hom (orthFinal D).hc j
  rw [← eq]
  exact h _ ((K.cancel_right_of_respectsIso _ _).mpr (legs j))

theorem freeCompact {D : TowerIndex.{u} ⥤ Sp.{u}}
    (h : embeddings (orthFinal D)) {m : ℕ} {K : TopCat.{0}} [CompactSpace K]
    (A : FreeAt orth m K) :
    PreservesColimit D (coyoneda.obj (Opposite.op A.obj)) := by
  let P := orthFinal D
  apply preservesColimit_of_preserves_colimit_cocone P.hc
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change A.obj ⟶ P.s.pt at x
    change ∃ j, ∃ a : A.obj ⟶ D.obj j, x = a ≫ P.s.ι.app j
    obtain ⟨j,hj⟩ := boundedImage orthConcrete towerOrder P m (evalGen A x)
    choose g hg using hj
    have cg : Continuous g := (h j m).continuous_iff.mpr
      ((evalGen A x).continuous.congr fun z => (hg z).symm)
    obtain ⟨a,ha⟩ := (A.universal (D.obj j)).2 ⟨g,cg⟩
    refine ⟨j,a,(A.universal _).1 ?_⟩
    change evalGen A x = evalGen A (a ≫ P.s.ι.app j)
    rw [evalPost,show evalGen A a = ⟨g,cg⟩ from ha]
    exact ContinuousMap.ext fun z => (hg z).symm
  · intro j x y e
    change A.obj ⟶ D.obj j at x y
    exact ⟨j,𝟙 j,congrArg (fun a : A.obj ⟶ D.obj j => a ≫ D.map (𝟙 j))
      (cancelStage orthConcrete h (f := x) (g := y) e)⟩

open P202Specs.Topology
theorem compactBoundary (P : System orth.{u} bd) (K : MorphismProperty Sp.{u})
    [K.RespectsIso] (h : K ≤ embedded) : compactAlong (gens P) K := by
  refine ⟨isSmall_ofHoms _,?_⟩
  rintro _ _ _ ⟨⟨m,n⟩⟩ D c hc legs
  let : CompactSpace (bd n).src := isCompact_iff_compactSpace.mp (closedBoundary n).isCompact
  exact freeCompact (towerEmbeddings h hc legs) (P m n).left

theorem compactStable (G : Generators orth.{u} restriction) (K : MorphismProperty Sp.{u})
    [K.RespectsIso] (h : K ≤ embedded) : compactAlong (arrows G) K := by
  refine ⟨by unfold arrows gens; exact @smallUnion Sp _ _ _ (isSmall_ofHoms _) (isSmall_ofHoms _),?_⟩
  intro X Y i hi D c hc legs
  have e := towerEmbeddings h hc legs
  rcases hi with ⟨⟨m,n⟩⟩|⟨⟨m,n⟩⟩
  · let : CompactSpace (cyl n).src := inferInstanceAs (CompactSpace (Disk n))
    exact freeCompact e (G.levelJ m n).left
  · exact preserveBounded orthConcrete e
      (boundedDomain (U := restriction) orthConcrete towerOrder e G m n)

open IndexGeometry.TOP05.Convolution PushoutProduct TopologicalSpace
open scoped unitInterval
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

abbrev cone (X : Sp.{u}) := orthTensor intervalObj X

def shrink (X : Sp.{u}) (t : I) : Map (cone X) (cone X) where
  level n := ⟨⟨fun x => contract (X.val.level n) (t,x),
    (contract (X.val.level n)).continuous.comp (continuous_const.prodMk continuous_id)⟩,by
      exact smashBase (X := intervalObj.val) (A := X.val.level n)
        (x := scale t intervalObj.val.point) (a := (X.val.level n).point) (.inr rfl)⟩
  natural := by
    intro m n j x
    obtain ⟨⟨k,y⟩,rfl⟩ := (smashQ intervalObj.val (X.val.level m)).surjective x
    rfl

def shrinkSection {A X : Sp.{u}} {v : ℕ} (t : I) (s : SectionMap v A (cone X)) :
    SectionMap v A (cone X) where
  app n := ((shrink X t).level _).comp (s.app n)
  comm := by
    intro m n j x
    exact (congrArg ((shrink X t).level _) (s.comm j x)).trans
      ((shrink X t).natural _ _)

theorem evalProbe {K B C : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] [TopologicalSpace B] [TopologicalSpace C]
    (x : C(K,B)) (g : K → C(B,C)) (h : Continuous g) :
    Continuous (fun k => g k (x k)) :=
  by
    have e : Continuous (fun p : C(K,C) × K => p.1 p.2) := continuous_eval (X := K) (Y := C)
    exact e.comp (((ContinuousMap.continuous_precomp (Z := C) x).comp h).prodMk continuous_id)

def contractFn (A X : Sp.{u}) (v : ℕ) :
    (ContinuousMap.const (endLevel A (cone X) v) (endLevel A (cone X) v).point).Homotopy
      (ContinuousMap.id _) := by
  let T := endLevel A (cone X) v
  letI := (endCG A (cone X) v).1
  haveI : UCompactlyGeneratedSpace.{u} (T × ULift.{u} I) :=
    compactlyGenerated_prod_compact (ULift.{u} I)
  let e : T × ULift.{u} I ≃ₜ I × T := (Homeomorph.prodCongr (Homeomorph.refl T)
    Homeomorph.ulift).trans (Homeomorph.prodComm T _)
  haveI : UCompactlyGeneratedSpace.{u} (I × T) :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  refine { toFun := fun z => shrinkSection z.1 z.2
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · apply (intoEnd (fun z : I × T => shrinkSection (A := A) (X := X) (v := v) z.1 z.2)).mpr
    intro n
    apply continuous_from_compactlyGenerated
    intro K g
    let x : C(K,A.val.level n) := ⟨_,g.continuous.snd⟩
    have h := evalProbe (K := K) (B := A.val.level n) (C := (cone X).val.level (v+n)) x _
      ((evalC A (cone X) v n).comp g.continuous.fst.snd)
    exact (contract (X.val.level (v+n))).continuous.comp (g.continuous.fst.fst.prodMk h)
  · intro s
    apply sectionExt
    intro n x
    exact (contract (X.val.level (v+n))).map_zero_left
      ((show SectionMap v A (cone X) from s).app n x)
  · intro s
    apply sectionExt
    intro n x
    exact (contract (X.val.level (v+n))).map_one_left
      ((show SectionMap v A (cone X) from s).app n x)

open JointTopology.Homotopy
variable {A X Y Z : Sp.{u}}

theorem extendFn (i : X ⟶ Y) (hi : cof orth i) (f : X ⟶ Fn A (cone Z)) :
    ∃ g : Y ⟶ Fn A (cone Z), i ≫ g = f := by
  let T := orthPowers Z Empty
  obtain ⟨p,_⟩ := orthConcrete.zero (Fn A (cone Z)) T.obj
  obtain ⟨b,_⟩ := orthConcrete.zero Y T.obj
  have wp : weak orth p := by
    intro m
    apply HWeakLaws.ofHomotopyInverse
    let g := (BasedMap.const (orth.obj T.obj m) (orth.obj (Fn A (cone Z)) m)).hom
    refine ⟨g,⟨contractFn A Z m⟩,?_⟩
    have h : (orth.map p m).hom.comp g = ContinuousMap.id (orth.obj T.obj m) :=
      ContinuousMap.ext fun _ => (T.coord m).injective (ContinuousMap.ext fun k => nomatch k)
    rw [h]
  have := hi p ⟨terminalFib T p,wp⟩
  have sq : CommSq f i p b := ⟨power_ext orthConcrete T (fun _ _ k => nomatch k)⟩
  exact ⟨sq.lift,sq.fac_left⟩

variable [MonoidalCategory Sp.{u}] {d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)}

theorem tensorExtend (hd : naturalDay d) (i : X ⟶ Y) (hi : cof orth i)
    (f : A ⊗ X ⟶ cone Z) : ∃ g : A ⊗ Y ⟶ cone Z, (A ◁ i) ≫ g = f := by
  let q := postPair (pairing (d A X)) (show Map _ _ from f)
  obtain ⟨g,hg⟩ := extendFn (A := A) (Z := Z) i hi (curry (internal A (cone Z)) (flipPair q))
  let r := uncurry (internal A (cone Z)) (show Map _ _ from g)
  have eq (a b) (x : X.val.level a) (y : A.val.level b) :
      r.pair a b (orth.map i a x) y = (flipPair q).pair a b x y :=
    congrArg (fun m : X ⟶ Fn A (cone Z) =>
      (show SectionMap a A (cone Z) from orth.map m a x).app b y) hg
  refine ⟨liftPair (d A Y) (flipPair r),?_⟩
  rw [← id_tensorHom]
  apply extP (d A X)
  intro a b x y
  refine (congrArg ((liftPair (d A Y) (flipPair r)).level _)
    (hd A X A Y (one A) i a b x y)).trans ?_
  refine (liftP (d A Y) (flipPair r) a b x (orth.map i b y)).trans ?_
  change (cone Z).val.act (sw b a) (r.pair b a (orth.map i b y) x) = q.pair a b x y
  rw [eq]
  exact ((cone Z).property.composition _ _ _).symm.trans
    (by rw [swSw,(cone Z).property.identity])

theorem extendCone (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (ht : T ≤ cof orth) {V W : Sp.{u}} {i : V ⟶ W} (hi : saturation A T i) :
    ∃ r : W ⟶ cone V, i ≫ r = orthTag intervalObj V tip := by
  let a := orthTag intervalObj V tip
  let O := orthPowers V Empty
  obtain ⟨p,_⟩ := orthConcrete.zero (cone V) O.obj
  obtain ⟨b,_⟩ := orthConcrete.zero W O.obj
  have hp : (ofHoms (fun t : T.toSet => (tensorLeft A).map (T.homFamily t))).rlp p := by
    rintro _ _ _ ⟨t⟩
    refine ⟨fun {f g} _ => ?_⟩
    change A ⊗ t.val.left ⟶ cone V at f
    obtain ⟨l,hl⟩ := tensorExtend (A := A) (Z := V) hd (T.homFamily t) (ht _ t.property) f
    exact ⟨⟨l,hl,power_ext orthConcrete O (fun _ _ k => nomatch k)⟩⟩
  have := hi p hp
  have sq : CommSq a i p b := ⟨power_ext orthConcrete O (fun _ _ k => nomatch k)⟩
  exact ⟨sq.lift,sq.fac_left⟩

theorem saturatedEmbedding (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (ht : T ≤ cof orth) : saturation A T ≤ embedded := by
  intro V W i hi
  obtain ⟨r,hr⟩ := extendCone hd A T ht hi
  intro n
  apply IsEmbedding.of_comp (orth.map i n).hom.continuous (orth.map r n).hom.continuous
  change IsEmbedding ((orth.map r n).comp (orth.map i n)).hom
  rw [← orth.comp,hr]
  exact coneEmbed _ (V.property.convenient n)

omit [MonoidalCategory Sp.{u}] in
lemma flipTwice (q : Pairing A X Y) : flipPair (flipPair q) = q := by
  apply pairExt
  intro a b x y
  exact (Y.property.composition _ _ _).symm.trans (by rw [swSw,Y.property.identity])

def tensorHomEquiv (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)) (A X Y : Sp.{u}) :
    ((tensorLeft A).obj X ⟶ Y) ≃ (X ⟶ Fn A Y) :=
  (dayEquiv (d A X)).trans ((Equiv.mk flipPair flipPair flipTwice flipTwice).trans
    (endEquiv (internal A Y)).symm)

theorem tensorNat (hd : naturalDay d) (A : Sp.{u}) (X Y Z : Sp.{u}) (i : X ⟶ Y) (f : (tensorLeft A).obj Y ⟶ Z) :
      tensorHomEquiv d A X Z ((tensorLeft A).map i ≫ f) = i ≫ tensorHomEquiv d A Y Z f := by
    apply fnExt
    intro a b x y
    change Z.val.act (sw b a) (orth.map f _ (orth.map (A ◁ i) _ ((d A X).p b a y x))) = _
    rw [← id_tensorHom]
    exact congrArg (Z.val.act (sw b a)) (congrArg (orth.map f _)
      (hd A X A Y (one A) i b a y x))

theorem tensorAdjoint (hd : naturalDay d) (A : Sp.{u}) :
    ∃ R : Sp.{u} ⥤ Sp.{u}, Nonempty (tensorLeft A ⊣ R) := by
  exact ⟨_,⟨Adjunction.adjunctionOfEquivRight (F := tensorLeft A)
    (G_obj := Fn A) (tensorHomEquiv d A) (tensorNat hd A)⟩⟩

def tensorTests (A : Sp.{u}) (T : MorphismProperty Sp.{u}) :=
  ofHoms (fun t : T.toSet => (tensorLeft A).map (T.homFamily t))


section Large
omit [MonoidalCategory Sp.{u}]

def points (X : Sp.{u}) := Σ n, ↥(X.val.level n)

theorem boundStages {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {S : Type u} (hs : HasCardinalLT S κ) (f : S → κ.ord.ToType) :
    ∃ j, ∀ s, f s ≤ j := by
  rw [hasCardinalLT_iff_cardinal_mk_lt] at hs
  by_contra! h
  apply hs.not_ge
  rw [← hκ.cof_ord, ← Ordinal.cof_toType]
  refine (Order.cof_le fun j => ?_).trans
    (Cardinal.mk_le_of_surjective (Set.rangeFactorization_surjective (f := f)))
  obtain ⟨k,hk⟩ := h j
  exact ⟨_,Set.mem_range_self k,hk.le⟩

theorem preserveLarge {κ : Cardinal.{u}} (hκ : κ.IsRegular) [OrderBot κ.ord.ToType]
    {D : κ.ord.ToType ⥤ Sp.{u}} (h : embeddings (orthFinal D))
    (X : Sp.{u}) (hx : HasCardinalLT (points X) κ) :
    PreservesColimit D (coyoneda.obj (Opposite.op X)) := by
  let P := orthFinal D
  apply preservesColimit_of_preserves_colimit_cocone P.hc
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro f
    change X ⟶ P.s.pt at f
    change ∃ j, ∃ a : X ⟶ D.obj j, f = a ≫ P.s.ι.app j
    have hit (s : points X) :
        ∃ j, orth.map f s.1 s.2 ∈ Set.range (orth.map (P.s.ι.app j) s.1).hom := by
      rcases P.cover s.1 (orth.map f s.1 s.2) with e|⟨j,x,e⟩
      · exact ⟨⊥,_,(orth.map (P.s.ι.app ⊥) s.1).point_eq.trans e.symm⟩
      · exact ⟨j,x,e⟩
    choose b hb using hit
    obtain ⟨j,hj⟩ := boundStages hκ hx b
    have lift (n) (x : X.val.level n) : ∃ y, orth.map (P.s.ι.app j) n y = orth.map f n x :=
      stageMono (E := orth) P.s n (hj ⟨n,x⟩) (hb ⟨n,x⟩)
    choose g hg using lift
    let a : Map X (D.obj j) := {
      level n := ⟨⟨g n,(h j n).continuous_iff.mpr
        ((orth.map f n).hom.continuous.congr fun x => (hg n x).symm)⟩,by
          apply (h j n).injective
          exact (hg n _).trans ((orth.map f n).point_eq.trans
            (orth.map (P.s.ι.app j) n).point_eq.symm)⟩
      natural := by
        intro m n k x
        apply (h j n).injective
        exact (hg n _).trans (((show Map _ _ from f).natural k x).trans
          ((congrArg (P.s.pt.val.act k) (hg m x).symm).trans
            ((show Map _ _ from P.s.ι.app j).natural k _).symm)) }
    exact ⟨j,a,orthConcrete.ext fun n x => (hg n x).symm⟩
  · intro j x y e
    change X ⟶ D.obj j at x y
    exact ⟨j,𝟙 j,congrArg (fun a : X ⟶ D.obj j => a ≫ D.map (𝟙 j))
      (cancelStage orthConcrete h (f := x) (g := y) e)⟩

theorem smallEmbedded (J : MorphismProperty Sp.{u}) [IsSmall.{u} J]
    (h : J.rlp.llp ≤ embedded) : HasSmallObjectArgument.{u} J := by
  have := orthColimits.{u}
  obtain ⟨κ,hκ,hsize⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u}
    (fun t : J.toSet => points t.val.left)
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ.ne_zero
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  refine ⟨⟨κ,inferInstance,inferInstance,{ preservesColimit := ?_ }⟩⟩
  intro X Y U V i hi f hf
  refine preserveLarge hκ ?_ X (hsize ⟨Arrow.mk i,hi⟩)
  have le : (coproducts.{u} (ofHoms J.homFamily)).pushouts ≤ J.rlp.llp := by
    rw [ofHoms_homFamily]
    refine le_trans (pushouts_le_llp_rlp _) ?_
    rw [rlp_coproducts]
  intro j
  let e := hf.isColimit.coconePointUniqueUpToIso (orthFinal hf.F).hc
  have eq : hf.incl.app j ≫ e.hom = (orthFinal hf.F).s.ι.app j :=
    hf.isColimit.comp_coconePointUniqueUpToIso_hom (orthFinal hf.F).hc j
  rw [← eq]
  exact h _ ((J.rlp.llp.cancel_right_of_respectsIso _ _).mpr
    (((hf.transfiniteCompositionOfShape J.homFamily).ofLE le).mem_incl_app j))
end Large

theorem saturationCells (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (small : IsSmall.{u} T) (ht : T ≤ cof orth) :
    saturation A T = (cells (tensorTests A T)).retracts := by
  have : IsSmall.{u} (tensorTests A T) := by unfold tensorTests; infer_instance
  have := smallEmbedded (tensorTests A T) (saturatedEmbedding hd A T ht)
  exact llp_rlp_of_hasSmallObjectArgument (tensorTests A T)

section Homotopies
omit [MonoidalCategory Sp.{u}]
open P202.Topology

def readSection {v : ℕ} (s : SectionMap v A (orthPower X I)) (t : I) :
    SectionMap v A X :=
  ⟨fun n => (evalBased (A := X.val.level (v+n)) t).comp (s.app n),
    fun j x => congrArg (fun p => value (K := I) (A := X.val.level _) p t) (s.comm j x)⟩

theorem readContinuous {v : ℕ} {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (a : C(K,endLevel A (orthPower X I) v)) :
    Continuous (Y := endLevel A X v)
      (fun z : K × I => readSection (v := v) (A := A) (X := X) (a z.1) z.2) := by
  have h := (sections (v := v) (A := A) (X := orthPower X I) (K := K) a).mp a.continuous
  apply (sections _).mpr
  intro n
  have e : Continuous (fun z : A.val.level n × K =>
      value (K := I) (A := X.val.level (v+n))
        ((show SectionMap v A (orthPower X I) from a z.2).app n z.1)) :=
    valueContinuous.comp (h n)
  exact (e.comp (continuous_fst.prodMk continuous_snd.fst)).eval continuous_snd.snd

def packSection {v : ℕ} (b : C(I,endLevel A X v)) : SectionMap v A (orthPower X I) where
  app n := liftBased (A.property.convenient n)
    (fun t => (show SectionMap v A X from b t).app n)
    ((sections (A := A) (X := X) (v := v) (K := I) b).mp b.continuous n)
  comm := by
    intro m n j x
    exact ContinuousMap.ext fun t => (show SectionMap v A X from b t).comm j x

theorem packContinuous {v : ℕ} {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (b : C(K × I,endLevel A X v)) :
    Continuous (Y := endLevel A (orthPower X I) v)
      (fun z : K => packSection (v := v) (A := A) (X := X) (b.curry z)) := by
  apply (sections _).mpr
  intro n
  let := (A.property.convenient n).1
  let := compactLeft K (A.val.level n)
  have hcg : UCompactlyGeneratedSpace.{u} (A.val.level n × K) :=
    uCompactlyGeneratedSpace_of_coinduced (Homeomorph.prodComm K (A.val.level n)).continuous
      (Homeomorph.prodComm K (A.val.level n)).isQuotientMap.eq_coinduced
  have h := (sections (A := A) (X := X) (v := v) (K := K × I) b).mp b.continuous n
  exact (@curryK I _ (A.val.level n × K) _ hcg (X.val.level (v+n))
    (fun (z : A.val.level n × K) t => (show SectionMap v A X from b (z.2,t)).app n z.1)
    (h.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))).continuous

theorem endpointTests (A X : Sp.{u}) (v n : ℕ) :
    lifts (bd n) (orth.map (postFn A ((orthPowers X I).ev 0)) v).hom := by
  let : CompactSpace ↥(CubeBoundary n) := isCompact_iff_compactSpace.mp (closedBoundary n).isCompact
  intro a b e
  let a' : C(↥(CubeBoundary n),endLevel A (orthPower X I) v) := a
  let b' : C(Disk n,endLevel A X v) := b
  obtain ⟨L,L0,La⟩ := cubeHEP b' ⟨_,readContinuous a'⟩ (fun x => DFunLike.congr_fun e x)
  refine ⟨⟨_,packContinuous L⟩,ContinuousMap.ext fun z => ?_,ContinuousMap.ext fun z => ?_⟩
  · apply sectionExt
    intro m y
    exact ContinuousMap.ext fun t => congrArg (fun s : SectionMap v A X => s.app m y) (La z t)
  · exact L0 z
end Homotopies

theorem tensorPost (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (A X : Sp.{u}) {Y Z : Sp.{u}} (f : A ⊗ X ⟶ Y) (p : Y ⟶ Z) :
    tensorHomEquiv d A X Z (f ≫ p) = tensorHomEquiv d A X Y f ≫ postFn A p := by
  apply fnExt
  intro a b x y
  exact ((show Map _ _ from p).natural (sw b a) (orth.map f _ ((d A X).p b a y x))).symm

theorem tensorLift (hd : naturalDay d) (A : Sp.{u}) {B C : Sp.{u}} (i : B ⟶ C)
    (p : X ⟶ Y) (h : HasLiftingProperty i (postFn A p)) :
    HasLiftingProperty (A ◁ i) p := by
  refine ⟨fun {f g} sq => ?_⟩
  have s : CommSq (tensorHomEquiv d A B X f) i (postFn A p) (tensorHomEquiv d A C Y g) :=
    ⟨(tensorPost d A B f p).symm.trans ((congrArg (tensorHomEquiv d A B Y) sq.w).trans
      (tensorNat hd A B C Y i g))⟩
  let l := (tensorHomEquiv d A C X).symm s.lift
  have e : tensorHomEquiv d A C X l = s.lift := Equiv.apply_symm_apply _ _
  refine ⟨⟨l,(tensorHomEquiv d A B X).injective ?_,(tensorHomEquiv d A C Y).injective ?_⟩⟩
  · exact (tensorNat hd A B C X i l).trans
      ((congrArg (fun t => i ≫ t) e).trans s.fac_left)
  · rw [tensorPost,e,s.fac_right]

theorem saturatedHEP (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (ht : T ≤ cof orth) {i : X ⟶ Y} (hi : saturation A T i)
    (f : Y ⟶ Z) (b : I → (X ⟶ Z)) (hb : family orth b) (e : b 0 = i ≫ f) :
    ∃ a : I → (Y ⟶ Z), family orth a ∧ a 0 = f ∧ ∀ t, i ≫ a t = b t := by
  let P := orthPowers Z I
  have hp : (tensorTests A T).rlp (P.ev 0) := by
    rintro _ _ _ ⟨t⟩
    apply tensorLift hd
    exact (ht _ t.property) _ ⟨fun v => serreOfBoundary (endpointTests A Z v),
      fun v => weakOfBoundary (endpointTests A Z v)⟩
  obtain ⟨g,hg⟩ := (family_iff orthConcrete P b).mp hb
  have := hi _ hp
  have sq : CommSq g i (P.ev 0) f := ⟨(hg 0).trans e⟩
  exact ⟨_,evalFamily orthConcrete P sq.lift,sq.fac_right,
    fun t => by rw [← Category.assoc,sq.fac_left,hg]⟩

theorem pushAlongTensor (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (ht : T ≤ cof orth) {B C : Sp.{u}} {i : X ⟶ Y} {f : X ⟶ B} {g : Y ⟶ C} {j : B ⟶ C}
    (sq : IsPushout i f g j) (hi : saturation A T i) (hf : orthWeak f) : orthWeak g := by
  let D := orthSquare sq.w
  obtain ⟨a,ha,h₀,hh⟩ := saturatedHEP hd A T ht hi D.s.inc D.s.path D.s.cont D.s.start
  have w : (restriction.map i).hom ≫ (restriction.map g).hom =
      (restriction.map f).hom ≫ (restriction.map j).hom :=
    congrArg (fun r => r.hom) (show restriction.map i ≫ restriction.map g =
        restriction.map f ≫ restriction.map j by rw [← Functor.map_comp,← Functor.map_comp,sq.w])
  exact middleStable _ _ w hf
    (JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _
      (coneWeak orthConcrete orthPowers sq D a ha h₀ hh))

theorem pushTensor (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (ht : T ≤ cof orth) {B C : Sp.{u}} {i : X ⟶ Y} {f : X ⟶ B} {g : Y ⟶ C} {j : B ⟶ C}
    (sq : IsPushout i f g j) (hi : saturation A T i) (wi : orthWeak i) : orthWeak j := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,hc,_⟩ := StableModel.both.{u}.2
  let F := factorizationData (cofibrations Sp) (trivialFibrations Sp) f
  have ci : cof orth F.i := by rw [← hc]; exact F.hi
  have wp : orthWeak F.p := by change stable restriction F.p; rw [← hw]; exact F.hp.2
  have top := IsPushout.of_hasPushout i F.i
  have bottom := IsPushout.of_top' (show IsPushout i (F.i ≫ F.p) g j by rw [F.fac]; exact sq) top
  have w := orthProper top.flip ci wi
  have h : saturation A T (pushout.inr i F.i) :=
    of_isPushout (P := (tensorTests A T).rlp.llp) top.flip hi
  have u := pushAlongTensor hd A T ht bottom h wp
  have : orthWeak.{u}.HasTwoOutOfThreeProperty := stableTwo restriction
  apply orthWeak.of_precomp F.p j wp
  rw [← bottom.w]
  exact orthWeak.comp_mem _ _ w u

open SpaceBridge
open private eq_collapse from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

omit [MonoidalCategory Sp.{u}] in
theorem closedViaCone {B C : BasedSpace.{u}} (hc : IsCGWH C) (i : BasedMap B C)
    (r : BasedMap C (smash intervalObj.val B))
    (hr : ∀ x, r (i x) = smashPoint intervalObj.val B tip x) :
    IsClosed (Set.range i.hom) := by
  let K := intervalObj.{u}.val
  let m : BasedMap (smash K B) (smash K C) :=
    smashDesc (fun k x => smashPoint K C k (i x))
      ((smashQ _ _).continuous.comp (kpMap (BasedMap.id K) i))
      (fun _ => smashBase (.inl rfl)) (fun _ => smashBase (.inr i.point_eq))
  have eq : Set.range i.hom = {y | smashPoint K C tip y = m (r y)} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      change smashPoint K C tip (i x) = m (r (i x))
      rw [hr]; rfl
    · intro h
      change smashPoint K C tip y = m (r y) at h
      obtain ⟨⟨k,x⟩,hk⟩ := (smashQ K B).surjective (r y)
      rw [← hk] at h
      rcases (eq_collapse (fun p : K × C => p.1 = K.point ∨ p.2 = C.point)
        (tip,y) (k,i x)).mp h with e|⟨e,_⟩
      · exact ⟨x,(congrArg Prod.snd e).symm⟩
      · exact ⟨B.point,i.point_eq.trans (e.resolve_left tip_ne).symm⟩
  rw [eq]
  have := hc.1
  apply UCompactlyGeneratedSpace.isClosed.{u}
  intro S f
  exact (smash_isCGWH K C intervalObj.property hc).2 S
    ⟨_,(tag intervalObj tip C hc).hom.continuous.comp f.continuous⟩
    ⟨_,m.hom.continuous.comp (r.hom.continuous.comp f.continuous)⟩

theorem closedTensor (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (ht : T ≤ cof orth) {i : X ⟶ Y} (hi : saturation A T i) (n : ℕ) :
    IsClosedEmbedding (orth.map i n).hom := by
  obtain ⟨r,hr⟩ := extendCone hd A T ht hi
  exact ⟨saturatedEmbedding hd A T ht i hi n,
    closedViaCone (Y.property.convenient n) (orth.map i n) (orth.map r n)
      (fun x => congrArg (fun m => orth.map m n x) hr)⟩

section ContinuousUnions
omit [MonoidalCategory Sp.{u}]
open StableConesSpec

theorem finalTopology {J : Type u} [Category.{u} J] {D : J ⥤ Sp.{u}}
    {c : Cocone D} (hc : IsColimit c) (n : ℕ) (S : Set (c.pt.val.level n))
    (h : ∀ j, IsClosed ((orth.map (c.ι.app j) n).hom ⁻¹' S)) : IsClosed S := by
  let P := orthFinal D
  let e := P.hc.coconePointUniqueUpToIso hc
  have aux : IsClosed ((orth.map e.hom n).hom ⁻¹' S) := by
    apply P.closed
    intro j
    have eq := P.hc.comp_coconePointUniqueUpToIso_hom hc j
    change IsClosed ((orth.map (P.s.ι.app j ≫ e.hom) n).hom ⁻¹' S)
    rw [show P.s.ι.app j ≫ e.hom = c.ι.app j from eq]
    exact h j
  have w := aux.preimage (orth.map e.inv n).hom.continuous
  change IsClosed ((orth.map (e.inv ≫ e.hom) n).hom ⁻¹' S) at w
  rw [e.inv_hom_id] at w
  exact w

theorem closureOfLabel {V L : Type u} [TopologicalSpace V] (cell : V → L)
    {S : Set V} (h : ∀ a : Set L, a.Finite → IsClosed ((↑) ⁻¹' S : Set (cell ⁻¹' a)))
    (j : L) : closure (S ∩ cell ⁻¹' {j}) ⊆ S := by
  intro x hx
  let a : Set L := {j,cell x}
  have xc : x ∈ cell ⁻¹' a := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have cl := h a (by simp [a])
  have m : (⟨x,xc⟩ : cell ⁻¹' a) ∈ closure ((↑) ⁻¹' S : Set (cell ⁻¹' a)) := by
    apply closure_subtype.mpr
    refine closure_mono ?_ hx
    intro y hy
    exact ⟨⟨y,Or.inl hy.2⟩,hy.1,rfl⟩
  rw [cl.closure_eq] at m
  exact m

variable {J : Type u} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    {D : J ⥤ Sp.{u}} [D.IsWellOrderContinuous] {c : Cocone D}

theorem unionData (hc : IsColimit c)
    (he : ∀ j n, IsClosedEmbedding (orth.map (c.ι.app j) n).hom) (n : ℕ) :
    Nonempty (CellUnion (restriction.mapCocone c) n) := by
  let U (j : J) := Set.range (orth.map (c.ι.app j) n).hom
  let labels (x : c.pt.val.level n) := {j | x ∈ U j}
  have cover (x) : (labels x).Nonempty := by
    let P := orthFinal D
    let e := P.hc.coconePointUniqueUpToIso hc
    obtain ⟨y,hy⟩ : ∃ y, orth.map e.hom n y = x := by
      refine ⟨orth.map e.inv n x,?_⟩
      change orth.map (e.inv ≫ e.hom) n x = x
      rw [e.inv_hom_id]; rfl
    obtain ⟨j,z,hz⟩ : ∃ j z, orth.map (P.s.ι.app j) n z = y := by
      rcases P.cover n y with w|w
      · exact ⟨⊥,_,(orth.map (P.s.ι.app ⊥) n).point_eq.trans w.symm⟩
      · exact w
    refine ⟨j,z,?_⟩
    rw [← P.hc.comp_coconePointUniqueUpToIso_hom hc j]
    exact (congrArg (orth.map e.hom n) hz).trans hy
  let cell x := wellFounded_lt.min (labels x) (cover x)
  have mem (x) : x ∈ U (cell x) := wellFounded_lt.min_mem (labels x) (cover x)
  have low {x : c.pt.val.level n} {j : J} (h : x ∈ U j) : cell x ≤ j :=
    not_lt.mp (wellFounded_lt.not_lt_min (labels x) h)
  refine ⟨⟨fun j => (he j n).isEmbedding,J,cell,?_,?_⟩⟩
  · intro j
    refine ⟨j,?_⟩
    intro x hx
    change cell x = j at hx
    subst j
    exact mem x
  intro S h
  change Set (c.pt.val.level n) at S
  apply finalTopology hc n
  intro j
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    have eq : (orth.map (c.ι.app j) n).hom ⁻¹' S =
        (orth.map (c.ι.app j) n).hom ⁻¹' closure (S ∩ cell ⁻¹' {j}) := by
      refine Set.Subset.antisymm (fun x hx => subset_closure ⟨hx,?_⟩)
        (Set.preimage_mono (closureOfLabel cell h j))
      exact hj.eq_of_ge (low (Set.mem_range_self x)) |>.symm
    rw [eq]
    exact isClosed_closure.preimage (orth.map _ n).hom.continuous
  | succ j hj ih =>
    let R := (orth.map (c.ι.app j) n).hom '' ((orth.map (c.ι.app j) n).hom ⁻¹' S)
    have cl : IsClosed R := (he j n).isClosedMap _ ih
    let k := Order.succ j
    have eq : (orth.map (c.ι.app k) n).hom ⁻¹' S =
        (orth.map (c.ι.app k) n).hom ⁻¹' (R ∪ closure (S ∩ cell ⁻¹' {k})) := by
      apply Set.Subset.antisymm
      · intro x hx
        let y := orth.map (c.ι.app k) n x
        have hy : cell y ≤ k := low ⟨x,rfl⟩
        rcases hy.eq_or_lt with e|e
        · exact Or.inr (subset_closure ⟨hx,e⟩)
        · obtain ⟨z,hz⟩ := stageMono (E := orth) c n (Order.le_of_lt_succ e) (mem y)
          exact Or.inl ⟨z,show (orth.map (c.ι.app j) n).hom z ∈ S from hz.symm ▸ (show y ∈ S from hx),hz⟩
      · exact Set.preimage_mono (Set.union_subset (Set.image_preimage_subset _ _)
          (closureOfLabel cell h k))
    rw [eq]
    exact (cl.union isClosed_closure).preimage (orth.map _ n).hom.continuous
  | isSuccLimit j hj ih =>
    apply finalTopology (D.isColimitOfIsWellOrderContinuous j hj) n
    intro k
    change IsClosed ((orth.map (D.map (homOfLE k.property.le) ≫ c.ι.app j) n).hom ⁻¹' S)
    rw [c.w]
    exact ih _ k.property
end ContinuousUnions

section StableUnions
omit [MonoidalCategory Sp.{u}]
variable {J : Type u} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    {D : J ⥤ Sp.{u}} [D.IsWellOrderContinuous] {c : Cocone D}

theorem stableUnion (hc : IsColimit c)
    (he : ∀ j n, IsClosedEmbedding (orth.map (c.ι.app j) n).hom)
    (hs : ∀ j, orthWeak (D.map (homOfLE (bot_le : ⊥ ≤ j)))) :
    orthWeak (c.ι.app ⊥) := by
  intro m
  let F := restriction ⋙ Sequential.stableGroupFunctor m
  obtain ⟨sur,kill⟩ := StableCones.unions _ _ (unionData hc he) m
  have iso (j) : IsIso (F.map (D.map (homOfLE (bot_le : ⊥ ≤ j)))) := hs j m
  change IsIso (F.map (c.ι.app ⊥))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨k,hk,e⟩ := kill ⊥ x hx
    apply (ConcreteCategory.isIso_iff_bijective _).mp (iso k) |>.1
    rw [map_zero]
    exact e
  · intro x
    obtain ⟨j,y,hy⟩ := sur x
    obtain ⟨z,hz⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (iso j)).2 y
    refine ⟨z,?_⟩
    rw [← c.w (homOfLE (bot_le : ⊥ ≤ j)),F.map_comp,ConcreteCategory.comp_apply,hz]
    exact hy
end StableUnions

end Saturation

section Rotation
open scoped unitInterval OnePoint
open StableTests.Tower JointGeometry.CWReplacement

def sh (X : Sp.{u}) : Sp.{u} :=
  ⟨⟨fun n => X.val.level (n+1), fun j => X.val.act (shift j)⟩,
    fun n => X.property.convenient _, fun m n => (X.property.continuous _ _).comp
      ((shift_continuous.comp continuous_fst).prodMk continuous_snd),
    fun _ _ x => X.property.infinity _ _ x, fun j => X.property.based (shift j),
    fun n x => by
      change X.val.act (shift (unit n)) x = x
      rw [shift_unit,X.property.identity],
    fun j i x => by
      change X.val.act (shift (compose j i)) x = _
      rw [shift_comp,X.property.composition]⟩

variable {X Y : Sp.{u}}
def shMap (i : X ⟶ Y) : sh X ⟶ sh Y :=
  (show Map _ _ from ⟨fun n => i.level (n+1), fun j => i.natural (shift j)⟩)

def sigmaMap (X : Sp.{u}) (t : I) : X ⟶ sh X :=
  (show Map _ _ from ⟨fun n => act X 0 (circle n t), by
    intro m n j x
    change X.val.act (circle n t) (X.val.act j x) =
      X.val.act (shift j) (X.val.act (circle m t) x)
    rw [← X.property.composition, ← X.property.composition, shift_circle]⟩)

def nilMap (X Y : Sp.{u}) : X ⟶ Y :=
  (show Map _ _ from ⟨fun n => ⟨⟨fun _ => (Y.val.level n).point,continuous_const⟩,rfl⟩,
    fun j _ => (Y.property.based j).symm⟩)

/-- A right inverse after one structure suspension, with a left inverse up to
continuous deformation relative to both endpoints of the suspension coordinate. -/
structure RotationInverse (i : X ⟶ Y) where
  lift : I → (Y ⟶ sh X)
  deform : I × I → (X ⟶ sh X)
  liftC : family orth lift
  deformC : family orth deform
  liftEdge : ∀ t, edge t → lift t = nilMap _ _
  deformEdge : ∀ u t, edge t → deform (u,t) = nilMap _ _
  right : ∀ t, lift t ≫ shMap i = sigmaMap Y t
  start : ∀ t, deform (0,t) = i ≫ lift t
  finish : ∀ t, deform (1,t) = sigmaMap X t

/-- On the universal loop the two composites differ by exchanging the new
coordinate and the loop coordinate. The Thom rotation supplies the deformation. -/
theorem stabilizerRotation {n : ℕ} (L : Stabilizer (restriction.{u}) n) :
    Nonempty (RotationInverse L.map) := by
  let x : stages L.A n 1 := L.loop L.A (𝟙 _)
  let b : C(I,(restriction.obj (sh L.A)).obj.stage n) := (asPath x).toContinuousMap
  obtain ⟨s,sc,se⟩ := pointFamily (U := restriction) orthConcrete orthPowers L (sh L.A) I b
  let g : C((I × I) × I, stages L.A (n+2) 0) :=
    ⟨fun z => cross L.A n 0 (z.1.1,z.1.2,z.2) x,
      (crossC L.A n 0).comp (f := fun z : (I × I) × I => ((z.1.1,z.1.2,z.2),x))
        (by fun_prop)⟩
  let p (z : I × I) : Path (stages L.A (n+2) 0).point (stages L.A (n+2) 0).point :=
    ⟨g.curry z, cross_edge L.A (a := n) 0 z.1 z.2 _ x (.inr (.inl rfl)),
      cross_edge L.A (a := n) 0 z.1 z.2 _ x (.inr (.inr rfl))⟩
  let d : C(I × I,loops ((restriction.obj (sh L.A)).obj.stage (n+1))) :=
    ⟨p,continuous_induced_rng.mpr g.curry.continuous⟩
  obtain ⟨h,hc,he⟩ := loopFamily (U := restriction) orthConcrete orthPowers L (sh L.A) (I × I) d
  have ep {Z : Sp.{u}} (f : L.B ⟶ Z) :
      L.point Z f = f.level n (L.point L.B (𝟙 _)) := by
    simpa only [Category.id_comp] using! L.naturalPoint (𝟙 _) f
  have el {Z : Sp.{u}} (f : L.A ⟶ Z) (q : I) :
      asPath (L.loop Z f) q = f.level (n+1) (asPath x q) := by
    simpa only [Category.id_comp] using! L.naturalLoop (𝟙 _) f q
  refine ⟨⟨s,h,sc,hc,?_,?_,?_,?_,?_⟩⟩
  · intro t ht
    apply (L.point _).injective
    rw [se,ep]
    rcases ht with rfl|rfl
    · exact (asPath x).source
    · exact (asPath x).target
  · intro u t ht
    apply (L.loop _).injective
    apply loop_ext
    intro q
    rw [he,el]
    exact cross_edge L.A 0 u t q x (.inl ht)
  · intro t
    apply (L.point _).injective
    rw [L.naturalPoint,se,ep]
    have e := el L.map t
    rw [← Category.comp_id L.map,L.adj] at e
    exact e.symm
  · intro t
    apply (L.loop _).injective
    rw [he,L.adj,se]
    exact loop_ext fun q => cross_zero L.A 0 t q x
  · intro t
    apply (L.loop _).injective
    apply loop_ext
    intro q
    rw [he,el]
    exact cross_one L.A 0 t q x

open Cubes
def raiseCube (s : I → (Y ⟶ sh X)) (sc : family orth s)
    (se : ∀ t, edge t → s t = nilMap _ _) (n : ℕ) {d : ℕ}
    (a : CubicalLoop d (Y.val.level n)) : CubicalLoop (d+1) (X.val.level (n+1)) :=
  mapLoop (suspDesc (X := Y.val.level n)
    ⟨fun z => (s z.1).level n z.2,(sc n).comp (continuous_snd.prodMk continuous_fst)⟩ (by
      rintro ⟨t,y⟩ (h|h|h)
      · change (s t).level n y = _
        rw [se t (.inl h)]; rfl
      · change (s t).level n y = _
        rw [se t (.inr h)]; rfl
      · change y = _ at h
        subst y
        exact ((s t).level n).point_eq)) (suspendLoop a)

theorem rotationStable {i : X ⟶ Y} (R : RotationInverse i) : orthWeak i := by
  apply stableOfLater (restriction.map i).hom
  · intro n d a _
    refine .step (.now ⟨raiseCube R.lift R.liftC R.liftEdge n a, ?_⟩)
    apply pathIff.mpr
    have eq := fun (v : Fin (d+1) → I) =>
      congrArg (fun f : Y ⟶ sh Y => f.level n (a (Fin.init v))) (R.right (v (Fin.last d)))
    exact ⟨(Path.refl _).cast rfl (GenLoop.ext _ _ (fun v => (eq v).symm))⟩
  · intro n d a _ ha
    refine .step (.now (pathIff.mpr ?_))
    obtain ⟨p⟩ := pathIff.mp ha
    let F (u : I) := raiseCube (fun t => R.deform (u,t))
      (fun m => (R.deformC m).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))) (R.deformEdge u) n a
    have cf : Continuous F := by
      apply cubesCont
      exact (R.deformC n).comp ((a.1.continuous.comp ((continuous_init d).comp continuous_snd)).prodMk
        (continuous_fst.prodMk ((continuous_apply (Fin.last d)).comp continuous_snd)))
    let G (u : I) := raiseCube R.lift R.liftC R.liftEdge n (p u)
    have cg : Continuous G := by
      apply cubesCont
      exact (R.liftC n).comp ((evalCont (p.continuous.comp continuous_fst)
        ((continuous_init d).comp continuous_snd)).prodMk
          ((continuous_apply (Fin.last d)).comp continuous_snd))
    have e : F 0 = G 0 := by
      unfold G
      rw [p.source]
      exact GenLoop.ext _ _ fun v =>
        congrArg (fun f : X ⟶ sh X => f.level n (a (Fin.init v))) (R.start (v (Fin.last d)))
    have z : G 1 = GenLoop.const := by
      unfold G
      rw [p.target]
      exact GenLoop.ext _ _ fun v => ((R.lift (v (Fin.last d))).level n).point_eq
    have w : F 1 = advance (restrict X).obj n a :=
      GenLoop.ext _ _ fun v =>
        congrArg (fun f : X ⟶ sh X => f.level n (a (Fin.init v))) (R.finish (v (Fin.last d)))
    exact ⟨(Path.symm (⟨⟨F,cf⟩, e,w⟩ : Path (G 0) _)).trans ⟨⟨G,cg⟩,rfl,z⟩⟩
open IndexGeometry.TOP05.Convolution PushoutProduct
theorem shiftS {a b} {j : J a b} {x y} (h : sends j x y) (r : ℝ) :
    sends (shift j) (consV r x) (consV r y) := by
  obtain ⟨p,rfl,rfl⟩ := h
  refine ⟨liftTotal p,rfl,?_⟩
  ext i
  cases i using Fin.cases <;> simp [liftTotal,consV,drop]

theorem unrotNat {a b c e} (i : J a c) (j : J b e) :
    compose (unrotate c e) (directSum i (shift j)) =
      compose (shift (directSum i j)) (unrotate a b) := by
  cases i with
  | none => rfl
  | some i =>
    cases j with
    | none => rfl
    | some j =>
      apply jext
      intro z
      obtain ⟨x,w,rfl⟩ := decomp z
      obtain ⟨r,y,rfl⟩ := consDecomp w
      exact ⟨_,((sSome i x).ds (shiftS (sSome j y) r)).comp (unrotS _ _ _),
        (unrotS r x y).comp (shiftS ((sSome i x).ds (sSome j y)) r)⟩

variable [MonoidalCategory Sp.{u}] (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
  (A : Sp.{u}) {X Y Z : Sp.{u}}

/-- Move the new coordinate past the left tensor factor before applying the action. -/
def shiftedPair (f : X ⟶ sh Y) : Pairing A X (sh (A ⊗ Y)) where
  pair a b x y := (A ⊗ Y).val.act (unrotate a b) ((d A Y).p a (b+1) x (f.level b y))
  cont a b := (actMap (A ⊗ Y) (unrotate a b)).hom.continuous.comp
    (((pairing (d A Y)).cont a (b+1)).comp (kpMap (BasedMap.id _) (f.level b)))
  left a b y := (congrArg ((A ⊗ Y).val.act (unrotate a b))
    ((pairing (d A Y)).left a (b+1) (f.level b y))).trans ((A ⊗ Y).property.based _)
  right a b x := by
    rw [(f.level b).point_eq]
    exact (congrArg ((A ⊗ Y).val.act (unrotate a b))
      ((pairing (d A Y)).right a (b+1) x)).trans ((A ⊗ Y).property.based _)
  nat := by
    intro a b c e i j x y
    rw [f.natural]
    refine (congrArg ((A ⊗ Y).val.act (unrotate c e))
      ((pairing (d A Y)).nat i (shift j) x (f.level b y))).trans ?_
    rw [← (A ⊗ Y).property.composition,unrotNat,(A ⊗ Y).property.composition]
    rfl

def shiftTensor (f : X ⟶ sh Y) : A ⊗ X ⟶ sh (A ⊗ Y) :=
  liftPair (d A X) (shiftedPair d A f)

theorem shiftTensorC {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f : K → (X ⟶ sh Y)} (h : family orth f) :
    family orth (fun k => shiftTensor d A (f k)) := by
  let Z := sh (A ⊗ Y)
  let q := fun k => shiftedPair d A (f k)
  have hc (a b : ℕ) : Continuous (fun z : Spaces.product (A.val.level a) (X.val.level b) × K =>
      (q z.2).pair a b z.1.1 z.1.2) := by
    let P := Spaces.product (A.val.level a) (X.val.level b)
    let : UCompactlyGeneratedSpace.{u} P := LevelModel.prodCG _ _
    let := compactLeft K P
    apply (Homeomorph.prodComm K P).isQuotientMap.continuous_iff.mpr
    have e := (rawPair (A.val.level a) (X.val.level b)).comp (continuous_snd (X := K))
    exact (actMap (A ⊗ Y) (unrotate a b)).hom.continuous.comp
      (((pairing (d A Y)).cont a (b+1)).comp
        (mkPair e.fst ((h b).comp (e.snd.prodMk continuous_fst))))
  let r : Pairing A X (orthPower Z K) := {
    pair := fun a b x y => ⟨fun k => (q k).pair a b x y,
      (hc a b).comp (continuous_const (y := (show Spaces.product (A.val.level a)
        (X.val.level b) from (x,y))) |>.prodMk continuous_id)⟩
    cont := fun a b => by
      let := LevelModel.prodCG (A.val.level a) (X.val.level b)
      exact (curryK (T := Spaces.product (A.val.level a) (X.val.level b)) (A := Z.val.level (a+b)) (fun z k => (q k).pair a b z.1 z.2) (hc a b)).continuous
    left := fun a b y => ContinuousMap.ext fun k => (q k).left a b y
    right := fun a b x => ContinuousMap.ext fun k => (q k).right a b x
    nat := fun i j x y => ContinuousMap.ext fun k => (q k).nat i j x y }
  apply (family_iff orthConcrete (orthPowers Z K) _).mpr
  refine ⟨liftPair (d A X) r,fun k => ?_⟩
  apply extP (d A X)
  intro a b x y
  exact (congrArg (((orthPowers Z K).ev k).level _) (liftP (d A X) r a b x y)).trans
    (liftP (d A X) (q k) a b x y).symm

theorem shiftP (f : X ⟶ sh Y) (a b) x y :
    (shiftTensor d A f).level _ ((d A X).p a b x y) =
      (A ⊗ Y).val.act (unrotate a b) ((d A Y).p a (b+1) x (f.level b y)) :=
  liftP _ (shiftedPair d A f) _ _ _ _

theorem shiftNil : shiftTensor d A (nilMap X (sh Y)) = nilMap _ _ := by
  apply extP (d A X)
  intro a b x y
  exact (shiftP d A _ a b x y).trans ((congrArg ((A ⊗ Y).val.act (unrotate a b))
    ((pairing (d A Y)).right a (b+1) x)).trans ((A ⊗ Y).property.based _))

theorem shiftSigma (t : I) : shiftTensor d A (sigmaMap X t) = sigmaMap (A ⊗ X) t := by
  apply extP (d A X)
  intro a b x y
  have e := (pairing (d A X)).nat (unit a) (circle b t) x y
  rw [A.property.identity,← rotateCircle,(A ⊗ X).property.composition] at e
  have inv : compose (unrotate a b) (rotate a b) = unit (a+b+1) := by
    apply jext; intro z
    obtain ⟨r,w,rfl⟩ := consDecomp z
    obtain ⟨v,w,rfl⟩ := decomp w
    exact ⟨_,(rotS r v w).comp (unrotS r v w),sUnit _⟩
  refine (shiftP d A _ a b x y).trans ((congrArg ((A ⊗ X).val.act (unrotate a b)) e).trans ?_)
  rw [← (A ⊗ X).property.composition,inv,(A ⊗ X).property.identity]
  rfl

variable {d}
theorem tensorP (hd : naturalDay d) (i : X ⟶ Y) (a b) x y :
    (A ◁ i).level _ ((d A X).p a b x y) = (d A Y).p a b x (i.level b y) := by
  rw [← id_tensorHom]
  exact hd A X A Y (one A) i a b x y

theorem shiftPre (hd : naturalDay d) (i : X ⟶ Y) (f : Y ⟶ sh Z) :
    shiftTensor d A (i ≫ f) = A ◁ i ≫ shiftTensor d A f := by
  apply extP (d A X)
  intro a b x y
  exact (shiftP d A _ a b x y).trans
    ((congrArg ((shiftTensor d A f).level _) (tensorP A hd i a b x y)).trans
      (shiftP d A f a b x _)).symm

theorem shiftPost (hd : naturalDay d) (i : X ⟶ Y) (f : Z ⟶ sh X) :
    shiftTensor d A (f ≫ shMap i) = shiftTensor d A f ≫ shMap (A ◁ i) := by
  apply extP (d A Z)
  intro a b x y
  exact (shiftP d A _ a b x y).trans
    ((congrArg ((A ◁ i).level _) (shiftP d A f a b x y)).trans
      (((A ◁ i).natural (unrotate a b) _).trans
        (congrArg ((A ⊗ Y).val.act _) (tensorP A hd i a (b+1) x (f.level b y))))).symm

end Rotation

open scoped unitInterval
section Families
variable {X Y Z : Sp.{u}}

theorem sigmaNat (i : X ⟶ Y) (t : I) :
    i ≫ sigmaMap Y t = sigmaMap X t ≫ shMap i :=
  orthConcrete.ext fun n x => (i.natural (circle n t) x).symm

theorem shComp (i : X ⟶ Y) (j : Y ⟶ Z) :
    shMap (i ≫ j) = shMap i ≫ shMap j := rfl

theorem nilPost (j : Y ⟶ Z) : nilMap X Y ≫ j = nilMap X Z :=
  orthConcrete.ext fun n _ => (j.level n).point_eq

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]

omit [CompactSpace K] [T2Space K] in
theorem taggedShift {L : Type} [TopologicalSpace L] (P : Parameter orth X K)
    {f : L → (Y ⟶ sh X)} (hf : family orth f) :
    family orth (fun z : K × L => f z.2 ≫ shMap (P.tag z.1)) :=
  fun n => (P.cont (n+1)).comp (((hf n).comp (continuous_fst.prodMk
    continuous_snd.snd)).prodMk continuous_snd.fst)

theorem parameterRotation {i : X ⟶ Y} (R : RotationInverse i)
    (P : Parameter orth X K) (Q : Parameter orth Y K) (j : P.obj ⟶ Q.obj)
    (hj : ∀ k, P.tag k ≫ j = i ≫ Q.tag k) : Nonempty (RotationInverse j) := by
  obtain ⟨s,sc,se⟩ := collectFamily orthConcrete orthPowers Q (taggedShift P R.liftC)
  obtain ⟨h,hc,he⟩ := collectFamily orthConcrete orthPowers P (taggedShift P R.deformC)
  refine ⟨⟨s,h,sc,hc,?_,?_,?_,?_,?_⟩⟩
  · intro t ht
    apply tagExt Q
    intro k
    rw [se,R.liftEdge t ht,nilPost]
    rfl
  · intro u t ht
    apply tagExt P
    intro k
    rw [he,R.deformEdge u t ht,nilPost]
    rfl
  · intro t
    apply tagExt Q
    intro k
    rw [← Category.assoc,se,Category.assoc,← shComp,hj,shComp,← Category.assoc,R.right,sigmaNat]
  · intro t
    apply tagExt P
    intro k
    rw [he,R.start,← Category.assoc (P.tag k),hj,Category.assoc,Category.assoc,se]
  · intro t
    apply tagExt P
    intro k
    rw [he,R.finish,sigmaNat]

section Sums
variable {J : Type u} {B C : J → Sp.{u}} [HasCoproduct B] [HasCoproduct C]

theorem sumFamily (f : ∀ j, K → (B j ⟶ X)) (h : ∀ j, family orth (f j)) :
    ∃ g : K → (∐ B ⟶ X), family orth g ∧
      ∀ j k, Limits.Sigma.ι B j ≫ g k = f j k := by
  let P := orthPowers X K
  choose a ha using fun j => (family_iff orthConcrete P _).mp (h j)
  refine ⟨_,evalFamily orthConcrete P (Limits.Sigma.desc a),fun j k => ?_⟩
  rw [← Category.assoc,Limits.Sigma.ι_comp_desc,ha]

theorem shFamily {L : Type} [TopologicalSpace L] {f : L → (Y ⟶ sh X)}
    (h : family orth f) (i : X ⟶ Z) : family orth (fun l => f l ≫ shMap i) :=
  fun n => (i.level (n+1)).hom.continuous.comp (h n)

theorem sumRotation (i : ∀ j, B j ⟶ C j) (R : ∀ j, RotationInverse (i j)) :
    Nonempty (RotationInverse (Limits.Sigma.map i)) := by
  obtain ⟨s,sc,se⟩ := sumFamily _ (fun j => shFamily (R j).liftC (Limits.Sigma.ι B j))
  obtain ⟨h,hc,he⟩ := sumFamily _ (fun j => shFamily (R j).deformC (Limits.Sigma.ι B j))
  refine ⟨⟨s,h,sc,hc,?_,?_,?_,?_,?_⟩⟩
  · intro t ht
    apply Limits.Sigma.hom_ext
    intro j
    rw [se,(R j).liftEdge t ht,nilPost]
    rfl
  · intro u t ht
    apply Limits.Sigma.hom_ext
    intro j
    rw [he,(R j).deformEdge u t ht,nilPost]
    rfl
  · intro t
    apply Limits.Sigma.hom_ext
    intro j
    rw [← Category.assoc,se,Category.assoc,← shComp,Limits.Sigma.ι_map,shComp,← Category.assoc,
      (R j).right,sigmaNat]
  · intro t
    apply Limits.Sigma.hom_ext
    intro j
    rw [he,(R j).start,← Category.assoc (Limits.Sigma.ι B j),Limits.Sigma.ι_map,Category.assoc,Category.assoc,se]
  · intro t
    apply Limits.Sigma.hom_ext
    intro j
    rw [he,(R j).finish,sigmaNat]
end Sums

theorem projectionRotation (i : X ⟶ Y) (r : Y ⟶ X) (e : i ≫ r = 𝟙 X)
    (h : I → (Y ⟶ Y)) (hc : family orth h) (h₀ : h 0 = r ≫ i) (h₁ : h 1 = 𝟙 _) :
    Nonempty (RotationInverse r) := by
  refine ⟨⟨fun t => i ≫ sigmaMap Y t, fun z => h z.1 ≫ sigmaMap Y z.2,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro n
    exact (Y.property.continuous n (n+1)).comp (((continuous_circle n).comp
      continuous_snd).prodMk ((i.level n).hom.continuous.comp continuous_fst))
  · intro n
    exact (Y.property.continuous n (n+1)).comp (((continuous_circle n).comp
      continuous_snd.snd).prodMk ((hc n).comp (continuous_fst.prodMk continuous_snd.fst)))
  · intro t ht
    apply orthConcrete.ext
    intro n x
    change Y.val.act (circle n t) (i.level n x) = _
    rw [StableTests.Tower.circle_edge n ht]
    exact Y.property.infinity _ _ _
  · intro u t ht
    apply orthConcrete.ext
    intro n x
    change Y.val.act (circle n t) ((h u).level n x) = _
    rw [StableTests.Tower.circle_edge n ht]
    exact Y.property.infinity _ _ _
  · intro t
    rw [Category.assoc,← sigmaNat,← Category.assoc,e,Category.id_comp]
  · intro t
    rw [h₀,Category.assoc]
  · intro t
    rw [h₁,Category.id_comp]

theorem cylinderProjection {i : X ⟶ Y} (C : StableModelSpec.Cylinder orth i) :
    ∃ r : C.obj ⟶ Y, C.inc ≫ r = i ∧ Nonempty (RotationInverse r) := by
  obtain ⟨a,ha,_⟩ := C.interval.universal Y (fun _ => i)
    (fun n => (orth.map i n).hom.continuous.comp continuous_fst)
  have w : i ≫ 𝟙 Y = C.interval.tag 0 ≫ a := by rw [ha,Category.comp_id]
  let r := C.square.desc _ _ w
  have e : C.leg ≫ r = 𝟙 _ := C.square.inl_desc _ _ _
  have er : C.track ≫ r = a := C.square.inr_desc _ _ _
  refine ⟨r,by rw [StableModelSpec.Cylinder.inc,Category.assoc,er,ha],?_⟩
  let P := orthPowers C.obj I
  obtain ⟨l,hl⟩ := (family_iff orthConcrete P (fun _ => C.leg)).mp
    (fun n => (orth.map C.leg n).hom.continuous.comp continuous_fst)
  have c : family orth (fun z : I × I => C.interval.tag (z.1 * z.2) ≫ C.track) :=
    fun n => (tagged C.interval C.track n).comp
      (continuous_fst.prodMk (continuous_snd.fst.mul continuous_snd.snd))
  obtain ⟨b,bc,hb⟩ := collectFamily orthConcrete orthPowers C.interval c
  obtain ⟨k,hk⟩ := (family_iff orthConcrete P b).mp bc
  have v : i ≫ l = C.interval.tag 0 ≫ k := by
    apply power_ext orthConcrete P
    intro n x t
    have eq : (i ≫ l) ≫ P.ev t = (C.interval.tag 0 ≫ k) ≫ P.ev t := by
      rw [Category.assoc,Category.assoc,hl,hk,hb,zero_mul,C.square.w]
    exact (P.eval _ _ _).symm.trans ((congrArg (fun f : X ⟶ C.obj => orth.map f n x)
      eq).trans (P.eval _ _ _))
  let g := C.square.desc _ _ v
  have gl : C.leg ≫ g = l := C.square.inl_desc _ _ _
  have gk : C.track ≫ g = k := C.square.inr_desc _ _ _
  apply projectionRotation C.leg r e _ (evalFamily orthConcrete P g)
  · apply C.square.hom_ext
    · rw [← Category.assoc,gl,hl,← Category.assoc,e,Category.id_comp]
    · rw [← Category.assoc,gk,hk,← Category.assoc,er]
      apply tagExt C.interval
      intro t
      rw [hb,mul_zero,← Category.assoc,ha,C.square.w]
  · apply C.square.hom_ext
    · rw [← Category.assoc,gl,hl,Category.comp_id]
    · rw [← Category.assoc,gk,hk,Category.comp_id]
      apply tagExt C.interval
      intro t
      rw [hb,mul_one]

end Families

variable {X Y Z : Sp.{u}}

/-- A map detected by two rotation inverses, via cancellation of the projection. -/
structure Rotatable (i : X ⟶ Y) where
  target : Sp.{u}
  proj : Y ⟶ target
  rot : RotationInverse proj
  comp : RotationInverse (i ≫ proj)

theorem idRotation (X : Sp.{u}) : Nonempty (RotationInverse (𝟙 X)) :=
  projectionRotation (𝟙 _) _ (Category.id_comp _) (fun _ => 𝟙 _)
    (fun _ => continuous_fst) (Category.id_comp _).symm rfl

theorem levelRotatable (i : X ⟶ Y) (hi : (fib orth).llp i) :
    Nonempty (Rotatable i) := by
  obtain ⟨r,hr⟩ := hasRetraction orthConcrete orthPowers i hi
  have rot : Nonempty (RotationInverse (i ≫ r)) := hr.symm ▸ idRotation X
  suffices h : Nonempty (RotationInverse r) from ⟨⟨X,r,h.some,rot.some⟩⟩
  let P := orthPowers Y I
  let B := orthPowers Y Bool
  obtain ⟨p,hp,ep⟩ := endpointArrow P B
  let d : Bool → (Y ⟶ Y) := fun k => if k then 𝟙 _ else r ≫ i
  obtain ⟨f,hf⟩ := (family_iff orthConcrete P (fun _ => i)).mp
    (fun n => (i.level n).hom.continuous.comp continuous_fst)
  obtain ⟨g,hg⟩ := (family_iff orthConcrete B d).mp (fun n =>
    continuous_prod_of_discrete_right.mpr (fun k => ((d k).level n).hom.continuous))
  have e (k : Bool) : p ≫ B.ev k = P.ev (endpoint k) :=
    orthConcrete.ext fun n x => (ep n x k)
  have sq : CommSq f i p g := by
    constructor
    apply power_ext orthConcrete B
    intro n x k
    have w : (f ≫ p) ≫ B.ev k = (i ≫ g) ≫ B.ev k := by
      rw [Category.assoc,e,hf,Category.assoc,hg]
      cases k <;> simp [d,← Category.assoc,hr]
    exact congrArg (fun a : X ⟶ Y => a.level n x) w
  have := hi p hp
  have ends (k : Bool) : sq.lift ≫ P.ev (endpoint k) = d k := by
    rw [← e,← Category.assoc,sq.fac_right,hg]
  exact projectionRotation i r hr _ (evalFamily orthConcrete P sq.lift) (ends false) (ends true)

theorem incRotatable {n} (L : Stabilizer restriction.{u} n)
    (C : StableModelSpec.Cylinder orth L.map) : Nonempty (Rotatable C.inc) := by
  obtain ⟨r,e,h⟩ := cylinderProjection C
  have v : Nonempty (RotationInverse (C.inc ≫ r)) := by rw [e]; exact stabilizerRotation L
  exact ⟨⟨_,r,h.some,v.some⟩⟩

theorem paramRotatable {K : TopCat.{0}} [CompactSpace K] [T2Space K] [FirstCountableTopology K]
    {i : X ⟶ Y} (R : Rotatable i) (P : Parameter orth X K) (Q : Parameter orth Y K)
    (j : P.obj ⟶ Q.obj) (h : ∀ k, P.tag k ≫ j = i ≫ Q.tag k) : Nonempty (Rotatable j) := by
  obtain ⟨T⟩ := parameter LevelModel.both.2 R.target K
  obtain ⟨r,e⟩ := parameterMap Q T R.proj
  exact ⟨⟨_,r,(parameterRotation R.rot Q T r e).some,
    (parameterRotation R.comp P T (j ≫ r) (fun k => by
      rw [← Category.assoc,h,Category.assoc,e,Category.assoc])).some⟩⟩

/-- The pushout side is a cofibration. Stability of the two horizontal maps
then detects stability of the map from the pushout by two-out-of-three. -/
structure BoxWitness (i : X ⟶ Y) where
  a : Sp.{u}
  b : Sp.{u}
  c : Sp.{u}
  ab : a ⟶ b
  ac : a ⟶ c
  l : b ⟶ X
  r : c ⟶ X
  push : IsPushout ab ac l r
  cofAc : cof orth ac
  top : Rotatable ab
  bottom : Rotatable (r ≫ i)

theorem boxCof {n m} (L : Stabilizer restriction.{u} n)
    (C : StableModelSpec.Cylinder orth L.map) (Q : Box orth C.inc (bd m)) :
    cof orth Q.ac := by
  have := orthLimits.{u}
  have := orthColimits.{u}
  intro U V p hp
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨k,hk,e,_,w⟩ := liftParam orthConcrete orthPowers orthFree
    (loopCof L orthConcrete) hp m (fun z => Q.a.tag z ≫ f) (fun _ => initial.to U)
    (fun z => Q.c.tag z ≫ g) (tagged Q.a f)
    (fun n => (orth.map (initial.to U) n).hom.continuous.comp continuous_fst)
    (tagged Q.c g) (fun z => initial.hom_ext _ _) (fun z => initial.hom_ext _ _)
    (fun z => by rw [Category.assoc,sq.w,← Category.assoc,Q.hac])
  obtain ⟨j,ej,_⟩ := Q.c.universal U k hk
  exact ⟨⟨⟨j,tagExt Q.a (fun z => by rw [← Category.assoc,Q.hac,ej,e]),
    tagExt Q.c (fun z => by rw [← Category.assoc,ej,w])⟩⟩⟩

attribute [local instance] bdCompact bdHaus bdFirst diskCompact diskHaus diskFirst

theorem generatorWitness (G : Generators orth restriction.{u}) (i : X ⟶ Y)
    (hi : arrows G i) : Nonempty (BoxWitness i) := by
  rcases hi with h|⟨⟨n,m⟩⟩
  · have hl : (fib orth).llp i := by
      rw [← cylinderRight G.levelJ]
      exact le_llp_rlp _ _ h
    have hi' : Nonempty (Rotatable (𝟙 X ≫ i)) := by rw [Category.id_comp]; exact levelRotatable i hl
    exact ⟨⟨X,X,X,𝟙 _,𝟙 _,𝟙 _,𝟙 _,IsPushout.of_vert_isIso ⟨rfl⟩,
      (by unfold cof; exact MorphismProperty.id_mem _ _),(levelRotatable (𝟙 X) ((fib orth).llp.id_mem X)).some,hi'.some⟩⟩
  · let Q := G.box n m
    obtain ⟨R⟩ := incRotatable (G.lambda n) (G.cylinder n)
    have e : Nonempty (Rotatable (Q.r ≫ Q.arrow)) := by
      rw [Q.right]
      exact paramRotatable R Q.c Q.d _ Q.hcd
    exact ⟨⟨_,_,_,_,_,_,_,Q.square,boxCof _ _ Q,
      (paramRotatable R Q.a Q.b _ Q.hab).some,e.some⟩⟩

section Sums
variable {J : Type u} {B C D E : J → Sp.{u}}
open Limits

theorem sumRotatable [HasCoproduct B] [HasCoproduct C] (i : ∀ j, B j ⟶ C j)
    (R : ∀ j, Rotatable (i j)) : Nonempty (Rotatable (Limits.Sigma.map i)) := by
  have := orthColimits.{u}
  let r := fun j => (R j).proj
  have e : Limits.Sigma.map i ≫ Limits.Sigma.map r = Limits.Sigma.map (fun j => i j ≫ r j) := by
    apply Limits.Sigma.hom_ext
    intro j
    simp
  refine ⟨⟨_,_,(sumRotation r (fun j => (R j).rot)).some,?_⟩⟩
  rw [e]
  exact (sumRotation _ (fun j => (R j).comp)).some

theorem sumPush [HasCoproduct B] [HasCoproduct C] [HasCoproduct D] [HasCoproduct E]
    {f : ∀ j, B j ⟶ C j} {g : ∀ j, B j ⟶ D j}
    {l : ∀ j, C j ⟶ E j} {r : ∀ j, D j ⟶ E j}
    (s : ∀ j, IsPushout (f j) (g j) (l j) (r j)) :
    IsPushout (Limits.Sigma.map f) (Limits.Sigma.map g) (Limits.Sigma.map l)
      (Limits.Sigma.map r) := by
  apply IsPushout.mk'
  · apply Limits.Sigma.hom_ext
    intro j
    simp only [Limits.Sigma.ι_map_assoc,Limits.Sigma.ι_map]
    rw [← Category.assoc,(s j).w,Category.assoc]
  · intro T a b e h
    apply Limits.Sigma.hom_ext
    intro j
    apply (s j).hom_ext
    · simpa using congrArg (fun k => Limits.Sigma.ι C j ≫ k) e
    · simpa using congrArg (fun k => Limits.Sigma.ι D j ≫ k) h
  · intro T a b e
    have w (j) : f j ≫ Limits.Sigma.ι C j ≫ a = g j ≫ Limits.Sigma.ι D j ≫ b := by
      simpa using congrArg (fun k => Limits.Sigma.ι B j ≫ k) e
    refine ⟨Limits.Sigma.desc (fun j => (s j).desc _ _ (w j)),?_,?_⟩
    · apply Limits.Sigma.hom_ext
      intro j
      simp [(s j).inl_desc]
    · apply Limits.Sigma.hom_ext
      intro j
      simp [(s j).inr_desc]

theorem witnessSum [HasCoproduct B] [HasCoproduct C] (i : ∀ j, B j ⟶ C j)
    (R : ∀ j, BoxWitness (i j)) : Nonempty (BoxWitness (Limits.Sigma.map i)) := by
  have := orthColimits.{u}
  let r := fun j => (R j).r
  have e : Limits.Sigma.map r ≫ Limits.Sigma.map i = Limits.Sigma.map (fun j => r j ≫ i j) := by
    apply Limits.Sigma.hom_ext
    intro j
    simp
  refine ⟨⟨_,_,_,_,_,_,_,sumPush (fun j => (R j).push),?_,
    (sumRotatable _ (fun j => (R j).top)).some,?_⟩⟩
  · unfold cof
    exact MorphismProperty.colimMap _ (fun ⟨j⟩ => (R j).cofAc)
  · rw [e]
    exact (sumRotatable _ (fun j => (R j).bottom)).some
end Sums

variable [MonoidalCategory Sp.{u}] {d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)} (A : Sp.{u})
theorem tensorRotation (hd : naturalDay d) {i : X ⟶ Y} (R : RotationInverse i) : orthWeak (A ◁ i) := by
  apply rotationStable
  exact ⟨fun t => shiftTensor d A (R.lift t),fun z => shiftTensor d A (R.deform z),
    shiftTensorC d A R.liftC,shiftTensorC d A R.deformC,
    fun t h => by rw [R.liftEdge t h,shiftNil],
    fun u t h => by rw [R.deformEdge u t h,shiftNil],
    fun t => by rw [← shiftPost A hd,R.right,shiftSigma],
    fun t => by rw [R.start,shiftPre A hd],
    fun t => by rw [R.finish,shiftSigma]⟩

theorem tensorRotatable (hd : naturalDay d) {i : X ⟶ Y} (R : Rotatable i) :
    orthWeak (A ◁ i) := by
  have : orthWeak.{u}.HasTwoOutOfThreeProperty := stableTwo restriction
  apply orthWeak.of_postcomp _ (A ◁ R.proj) (tensorRotation A hd R.rot)
  rw [← whiskerLeft_comp]
  exact tensorRotation A hd R.comp

theorem tensorBox (hd : naturalDay d) {i : X ⟶ Y} (R : BoxWitness i) :
    orthWeak (A ◁ i) := by
  have : (tensorLeft A).IsLeftAdjoint := ⟨tensorAdjoint hd A⟩
  have inc : tensorTests A (cof orth) (A ◁ R.ac) :=
    @ofHoms.mk _ _ (cof orth).toSet _ _ (fun t => (tensorLeft A).map ((cof orth).homFamily t))
      ⟨Arrow.mk R.ac,R.cofAc⟩
  have wr : orthWeak (A ◁ R.r) := pushAlongTensor hd A (cof orth) le_rfl
    ((tensorLeft A).map_isPushout R.push.flip) (le_llp_rlp _ _ inc) (tensorRotatable A hd R.top)
  have : orthWeak.{u}.HasTwoOutOfThreeProperty := stableTwo restriction
  apply orthWeak.of_precomp _ _ wr
  rw [← whiskerLeft_comp]
  exact tensorRotatable A hd R.bottom

omit [MonoidalCategory Sp.{u}] in
theorem coproductBound {P Q : MorphismProperty Sp.{u}} [Q.RespectsIso]
    (h : ∀ {J : Type u} (B C : J → Sp.{u}) [HasCoproduct B] [HasCoproduct C]
      (f : ∀ j, B j ⟶ C j), (∀ j, P (f j)) → Q (Limits.Sigma.map f)) :
    coproducts.{u} P ≤ Q := by
  have := orthColimits.{u}
  intro X Y i hi
  obtain ⟨J,⟨B,C,b,c,hb,hc,f,hf⟩⟩ := (coproducts_iff _ _).mp hi
  let g := fun j => f.app (Discrete.mk j)
  have w := h _ _ g (fun j => hf (Discrete.mk j))
  refine (Q.arrow_mk_iso_iff ?_).1 w
  refine Arrow.isoMk
    ((Limits.Sigma.isoColimit _) ≪≫ IsColimit.coconePointUniqueUpToIso (colimit.isColimit B) hb)
    ((Limits.Sigma.isoColimit _) ≪≫ IsColimit.coconePointUniqueUpToIso (colimit.isColimit C) hc) ?_
  apply colimit.hom_ext
  rintro ⟨j⟩
  simp [g]

theorem tensorGenerators (hd : naturalDay d) (G : Generators orth restriction.{u})
    (ht : arrows G ≤ cof orth ⊓ orthWeak) :
    (coproducts.{u} (tensorTests A (arrows G))).pushouts ≤ orthWeak := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,_,_⟩ := StableModel.both.{u}.2
  have : orthWeak.{u}.RespectsIso := by change (stable restriction).RespectsIso; rw [← hw]; infer_instance
  let F := tensorLeft A
  have : F.IsLeftAdjoint := ⟨tensorAdjoint hd A⟩
  have inc : coproducts.{u} (tensorTests A (arrows G)) ≤ (tensorTests A (arrows G)).rlp.llp := by
    rw [coproducts_le_iff]
    exact le_llp_rlp _
  rintro _ _ _ ⟨_,_,i,_,_,hi,sq⟩
  refine pushTensor hd A _ (ht.trans inf_le_left) sq.flip (inc i hi) ?_
  revert hi
  suffices h : coproducts.{u} (tensorTests A (arrows G)) ≤ orthWeak from h i
  apply coproductBound
  intro J B C _ _ f hf
  have hm : ∀ j, ((arrows G).map F) (f j) := by
    intro j
    have h : tensorTests A (arrows G) ≤ (arrows G).map F := by
      rintro _ _ _ ⟨t⟩
      apply map_mem_map
      exact t.property
    exact h _ (hf j)
  choose X Y g hg e using hm
  let u := fun j => (e j).some
  let a : ∀ j, F.obj (X j) ≅ B j := fun j => Arrow.leftFunc.mapIso (u j)
  let b : ∀ j, F.obj (Y j) ≅ C j := fun j => Arrow.rightFunc.mapIso (u j)
  have w (j) : (a j).hom ≫ f j = F.map (g j) ≫ (b j).hom := (u j).hom.w
  have := orthColimits.{u}
  have w' : orthWeak (F.map (Limits.Sigma.map g)) :=
    tensorBox A hd (witnessSum g (fun j => (generatorWitness G _ (hg j)).some)).some
  refine (orthWeak.arrow_mk_iso_iff ?_).1 w'
  refine Arrow.isoMk
    ((asIso (sigmaComparison F X)).symm ≪≫ Limits.Sigma.mapIso a)
    ((asIso (sigmaComparison F Y)).symm ≪≫ Limits.Sigma.mapIso b) ?_
  apply (cancel_epi (sigmaComparison F X)).mp
  apply Limits.Sigma.hom_ext
  intro j
  simp [← Category.assoc]
  rw [← F.map_comp,Limits.Sigma.ι_map,F.map_comp]
  simp only [Category.assoc,map_ι_comp_inv_sigmaComparison_assoc,Limits.Sigma.ι_mapIso_hom]
  rw [Limits.Sigma.ι_map,← Category.assoc,w,Category.assoc]

set_option maxHeartbeats 500000 in
theorem cellStableOfSuccessors (hd : naturalDay d) (A : Sp.{u}) (T : MorphismProperty Sp.{u})
    (ht : T ≤ cof orth ⊓ orthWeak)
    (flat : (coproducts.{u} (tensorTests A T)).pushouts ≤ orthWeak) :
    cells (tensorTests A T) ≤ orthWeak := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,_,_⟩ := StableModel.both.{u}.2
  have : orthWeak.{u}.IsMultiplicative := by
    change (stable restriction).IsMultiplicative
    rw [← hw]; infer_instance
  have : orthWeak.{u}.RespectsIso := by
    change (stable restriction).RespectsIso
    rw [← hw]; infer_instance
  intro U V f hf
  obtain ⟨J,_,_,_,_,⟨h⟩⟩ := (transfiniteCompositions_iff _ _).mp hf
  let W := tensorTests A T
  have le : (coproducts.{u} W).pushouts ≤ W.rlp.llp := by
    refine le_trans (pushouts_le_llp_rlp _) ?_
    rw [rlp_coproducts]
  let t := h.ofLE le
  apply (orthWeak.arrow_mk_iso_iff (f := f) (g := h.incl.app ⊥) (Arrow.isoMk h.isoBot.symm (Iso.refl _) (by simp [h.fac]))).2
  apply stableUnion h.isColimit (fun j => closedTensor hd A T (ht.trans inf_le_left) (t.mem_incl_app j))
  intro j
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    simpa using orthWeak.id_mem (h.F.obj ⊥)
  | succ j hj ih =>
    rw [← homOfLE_comp bot_le (Order.le_succ j), h.F.map_comp]
    exact orthWeak.comp_mem _ _ ih (flat _ (h.map_mem j hj))
  | isSuccLimit j hj ih =>
    let : OrderBot (Set.Iio j) :=
      { bot := ⟨⊥,Order.IsSuccLimit.bot_lt hj⟩
        bot_le _ := bot_le }
    let c := (Set.principalSegIio j).cocone h.F
    have hD : ((Set.principalSegIio j).monotone.functor ⋙ h.F).IsWellOrderContinuous :=
      inferInstanceAs ((((Set.principalSegIio j) : Set.Iio j ≤i J).monotone.functor ⋙ h.F).IsWellOrderContinuous)
    have he (k : Set.Iio j) : ∀ n, IsClosedEmbedding (orth.map (c.ι.app k) n).hom :=
      closedTensor hd A T (ht.trans inf_le_left) (i := h.F.map (homOfLE k.property.le))
        (t.mem_map (homOfLE k.property.le))
    have hs (k : Set.Iio j) : orthWeak (h.F.map (homOfLE (bot_le : ⊥ ≤ k.val))) := ih _ k.property
    have res := stableUnion (c := c) (h.F.isColimitOfIsWellOrderContinuous j hj) he hs
    exact res

omit [MonoidalCategory Sp.{u}] in
/-- Compact generators and the monoid axiom for the stable orthogonal model. -/
theorem transferInputs : OrthogonalMonoidAxiomSpec.transferInputs.{u} := by
  intro M N hw hc d hd A
  obtain ⟨B,_,hb,_⟩ := LevelModel.both.{u}.2.2.2.2.1
  obtain ⟨G,_,_,_,hg,_⟩ := StableModel.both.{u}.2
  have ep : (gens B).rlp.llp = cof orth := by rw [hb.1]; rfl
  have eq : (arrows G).rlp.llp = cof orth ⊓ orthWeak := hg
  have hp := (le_llp_rlp (gens B)).trans ep.le
  have hq := (le_llp_rlp (arrows G)).trans eq.le
  have : (saturation A (gens B)).RespectsIso := by unfold saturation; infer_instance
  have : (saturation A (arrows G)).RespectsIso := by unfold saturation; infer_instance
  refine ⟨gens B,arrows G,?_,?_,compactBoundary B _ (saturatedEmbedding hd A _ hp),
    compactStable G _ (saturatedEmbedding hd A _ (hq.trans inf_le_left)),?_⟩
  · rw [← cofibrations_rlp,hc,← ep,rlp_llp_rlp]
  · rw [← trivialCofibrations_rlp,trivialCofibrations,hc,hw,← eq,rlp_llp_rlp]
  · have : orthWeak.{u}.IsStableUnderRetracts := stableRetracts restriction
    have h := compactStable G _ (saturatedEmbedding hd A _ (hq.trans inf_le_left))
    rw [saturationCells hd A _ h.1 (hq.trans inf_le_left),retracts_le_iff]
    exact cellStableOfSuccessors hd A _ hq (tensorGenerators A hd G hq)

end IndexGeometry.TOP05.OrthogonalMonoidAxiom
