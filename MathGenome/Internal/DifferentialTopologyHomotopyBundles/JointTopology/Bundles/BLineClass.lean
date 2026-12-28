import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineSpaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_11
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_6
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6
noncomputable section
namespace JointTopology.Bundles.LineClass
open Grass LineSpaces Frames FrameEquivalence P202.Cellular P202Specs.CohomologyPairs
open Specs.Geo0702.Core.Principal Bundle CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {K R X Y Z : Type} [RCLike K] [CommRing R]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {V W D : VBundle K X} {q : ℤ}

private theorem metric [CWStructure X] (V : VBundle K X) : Nonempty V.Metric := by
  have := CWParacompact.base X
  let e := trivializationAt V.F V.E
  apply exists_bundleMetric V
  exact ⟨X, fun x => (e x).baseSet, paracompactNumerable _
    (fun x => (e x).open_baseSet) (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
    fun x => ⟨e x, inferInstance, rfl⟩⟩

private def rev (i : V.Iso W) : W.Iso V :=
  ⟨fun x => (i.equiv x).symm, i.continuous_inv, i.continuous⟩

private def joinIso (i : V.Iso W) (j : W.Iso D) : V.Iso D :=
  ⟨fun x => (i.equiv x).trans (j.equiv x), j.continuous.comp i.continuous,
    i.continuous_inv.comp j.continuous_inv⟩

private def change (i : V.Iso W) (f : C(Y,X)) : (V.pullback f).Iso (W.pullback f) where
  equiv y := i.equiv (f y)
  continuous := (inducing_pullbackTotalSpaceEmbedding W.F W.E f).continuous_iff.mpr
    ((Pullback.continuous_proj V.F V.E f).prodMk
      (i.continuous.comp (Pullback.continuous_lift V.F V.E f)))
  continuous_inv := (inducing_pullbackTotalSpaceEmbedding V.F V.E f).continuous_iff.mpr
    ((Pullback.continuous_proj W.F W.E f).prodMk
      (i.continuous_inv.comp (Pullback.continuous_lift W.F W.E f)))

private def twice (V : VBundle K X) (f : C(Y,X)) (g : C(Z,Y)) :
    ((V.pullback f).pullback g).Iso (V.pullback (f.comp g)) where
  equiv z := LinearEquiv.refl K (V.E (f (g z)))
  continuous := (inducing_pullbackTotalSpaceEmbedding V.F V.E (f.comp g)).continuous_iff.mpr
    ((Pullback.continuous_proj (V.pullback f).F (V.pullback f).E g).prodMk
      ((Pullback.continuous_lift V.F V.E f).comp
        (Pullback.continuous_lift (V.pullback f).F (V.pullback f).E g)))
  continuous_inv := (inducing_pullbackTotalSpaceEmbedding (V.pullback f).F (V.pullback f).E g).continuous_iff.mpr
    ((Pullback.continuous_proj V.F V.E (f.comp g)).prodMk
      ((inducing_pullbackTotalSpaceEmbedding V.F V.E f).continuous_iff.mpr
        ((g.continuous.comp (Pullback.continuous_proj V.F V.E (f.comp g))).prodMk
          (Pullback.continuous_lift V.F V.E (f.comp g)))))


private lemma framesOf (V : VBundle K X) (m : V.Metric) (n : ℕ) (h : V.rank = n) :
    ∃ (E : Type) (_ : TopologicalSpace E) (P : PrincipalBundle (isometryGroup K n) X E),
      Nonempty (Link (isometryGroup K n).subtype P V (some m)) := by
  subst n
  obtain ⟨P,_,_,L,_⟩ := (frameEquivalence K).2 V |>.2 m
  exact ⟨_,inferInstance,P,⟨L⟩⟩

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
  {P : PrincipalBundle (isometryGroup K 1) X E}
  {Q : PrincipalBundle (isometryGroup K 1) X F}

private lemma linkIso {m : Option V.Metric} {l : Option W.Metric}
    (hm : m.isSome = true) (hl : l.isSome = true)
    (L : Link (isometryGroup K 1).subtype P V m)
    (J : Link (isometryGroup K 1).subtype Q W l) :
    Nonempty (V.Iso W) ↔ Nonempty (PrincipalIso P Q) := by
  cases m with
  | none => contradiction
  | some m =>
    cases l with
    | none => contradiction
    | some l =>
      obtain ⟨e,_⟩ := ((((frameEquivalence K).1 1).2).2 hm L).2.1 hl J
      constructor
      · rintro ⟨i⟩
        obtain ⟨_,g,_,_,hg⟩ := rescale_lineIso V W L.rank m l i
        exact ⟨e.symm ⟨g,hg⟩⟩
      · rintro ⟨i⟩
        exact ⟨(e i).toIso⟩

private lemma tautIso {T U : VBundle K (Infinite K)} (ht : Taut T) (hu : Taut U) :
    Nonempty (T.Iso U) := by
  obtain ⟨B,p,a,m,⟨L⟩⟩ := ht
  obtain ⟨C,q,b,n,⟨J⟩⟩ := hu
  apply (linkIso rfl rfl L J).mpr
  exact ⟨⟨Homeomorph.refl _, fun z => congrFun (q.trans p.symm) z,
    fun z g => congrFun (congrFun (a.trans b.symm) z) g⟩⟩


/-- Pullbacks of this line exhaust the isomorphism classes and detect free homotopy. -/
def UniversalLine (T : VBundle K (Infinite K)) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X],
    (∀ V : VBundle K X, V.rank = 1 → ∃ f : C(X,Infinite K), Nonempty (V.Iso (T.pullback f))) ∧
    ∀ f g : C(X,Infinite K), Nonempty ((T.pullback f).Iso (T.pullback g)) ↔ f.Homotopic g

theorem universalLine (K : Type) [RCLike K] :
    ∃ T : VBundle K (Infinite K), Taut T ∧ T.rank = 1 ∧ UniversalLine T := by
  obtain ⟨P,p,a,_,u⟩ := Models.models.{0}.2.2.2.2.2.2.1 K 1 le_rfl
  have corr := ((frameEquivalence K).1 1).2
  obtain ⟨T,m,hm,⟨L⟩⟩ := corr.1 P
  cases m with
  | none => contradiction
  | some m =>
    refine ⟨T,⟨P,p,a,m,⟨L⟩⟩,L.rank,?_⟩
    intro X _ _
    have pullLink := (corr.2 hm L).2.2 (Y := X)
    constructor
    · intro V h
      obtain ⟨n⟩ := metric V
      obtain ⟨E,t,Q,⟨J⟩⟩ := framesOf V n 1 h
      obtain ⟨f,i⟩ := (u.1 X).2 Q
      obtain ⟨l,hl,_,A,_⟩ := pullLink f
      exact ⟨f,(linkIso rfl hl J A).mpr i⟩
    · intro f g
      obtain ⟨l,hl,_,A,_⟩ := pullLink f
      obtain ⟨k,hk,_,B,_⟩ := pullLink g
      exact (linkIso hl hk A B).trans ((u.1 X).1 f g).symm

def Represents {B : Type} [TopologicalSpace B] (a : H R q B) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CWStructure X],
    Function.Surjective (fun f : C(X,B) => pull f a) ∧
    ∀ f g : C(X,B), pull f a = pull g a ↔ f.Homotopic g

lemma pull_comp (a : H R q Z) (f : C(Y,Z)) (g : C(X,Y)) :
    pull (f.comp g) a = pull g (pull f a) := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((ordinaryCohomologyFunctor R R q).map_comp
      (TopCat.ofHom f).op (TopCat.ofHom g).op)) a

theorem classify {a : H R q (Infinite K)} (ha : Represents a) :
    ∃ c : Classifier K R q, Classifies a c := by
  obtain ⟨T,ht,hr,u⟩ := universalLine K
  let f {X : Type} [TopologicalSpace X] [CWStructure X] (V : VBundle K X) (h : V.rank = 1) :=
    ((u (X := X)).1 V h).choose
  have iso {X : Type} [TopologicalSpace X] [CWStructure X] (V : VBundle K X) (h : V.rank = 1) :
      Nonempty (V.Iso (T.pullback (f V h))) := ((u (X := X)).1 V h).choose_spec
  let c : Classifier K R q := fun V h => pull (f V h) a
  have value {X : Type} [TopologicalSpace X] [CWStructure X] (V : VBundle K X) (h : V.rank = 1)
      (g : C(X,Infinite K)) (i : V.Iso (T.pullback g)) : c V h = pull g a := by
    obtain ⟨j⟩ := iso V h
    exact ((ha X).2 _ _).mpr (((u (X := X)).2 _ _).mp ⟨joinIso (rev j) i⟩)
  refine ⟨@c,⟨T,ht,hr⟩,?_⟩
  intro X _ _
  constructor
  · intro b
    obtain ⟨g,rfl⟩ := (ha X).1 b
    exact ⟨T.pullback g,hr,value (T.pullback g) hr g ⟨fun x => LinearEquiv.refl K _, continuous_id, continuous_id⟩⟩
  intro V h
  obtain ⟨i⟩ := iso V h
  refine ⟨?_,?_,?_⟩
  · intro W k
    obtain ⟨j⟩ := iso W k
    change pull (f V h) a = pull (f W k) a ↔ _
    rw [(ha X).2, ← (u (X := X)).2]
    exact ⟨fun ⟨e⟩ => ⟨joinIso (joinIso i e) (rev j)⟩,
      fun ⟨e⟩ => ⟨joinIso (joinIso (rev i) e) j⟩⟩
  · intro Y _ _ g
    exact (value (V.pullback g) h ((f V h).comp g) (joinIso (change i g) (twice T (f V h) g))).trans (pull_comp a _ g)
  · rintro U hu g ⟨j⟩
    obtain ⟨k⟩ := tautIso hu ht
    exact value V h g (joinIso j (change k g))

lemma Represents.neg {B : Type} [TopologicalSpace B] {a : H R q B} (h : Represents a) :
    Represents (-a) := by
  intro X _ _
  constructor
  · intro b
    obtain ⟨f,hf⟩ := (h X).1 (-b)
    change pull f a = -b at hf
    refine ⟨f,?_⟩
    change pull f (-a) = b
    unfold pull at hf ⊢
    rw [map_neg,hf,neg_neg]
  · intro f g
    unfold pull
    rw [map_neg,map_neg,neg_inj]
    exact (h X).2 f g

theorem realOfRepresenting (a : H (ZMod 2) 1 (Infinite ℝ)) (ha : Represents a) :
    realType := by
  let := ((Schubert.ordinary ℝ).choose 1).cw
  obtain ⟨c,hc⟩ := classify ha
  refine ⟨a,@c,?_,hc⟩
  obtain ⟨bij,w,hw,_⟩ := realRestriction
  intro h
  have e : a = 0 := bij.1 (h.trans (map_zero _).symm)
  obtain ⟨f,hf⟩ := (ha (Infinite ℝ)).1 w
  change pull f a = w at hf
  rw [e] at hf
  unfold pull at hf
  rw [map_zero] at hf
  exact hw (hf ▸ map_zero (res ℝ (ZMod 2) 1))

theorem complexOfRepresenting (a : H ℤ 2 (Infinite ℂ)) (ha : Represents a) :
    complexType := by
  let := ((Schubert.ordinary ℂ).choose 1).cw
  have resC := complexRestriction
  obtain ⟨bij,g,hg,ev,_⟩ := resC
  let e : H ℤ 2 (Infinite ℂ) →ₗ[ℤ] ℤ :=
    (LinearMap.applyₗ (R := ℤ) g).comp (eval.comp (res ℂ ℤ 2))
  have he : Function.Bijective e := ev.comp bij
  obtain ⟨b,hb⟩ := he.2 1
  have h : a = e a • b := he.1 (by rw [map_zsmul,hb,zsmul_eq_mul,Int.cast_id,mul_one])
  obtain ⟨f,hf⟩ := (ha (Infinite ℂ)).1 b
  let l := ((ordinaryCohomologyFunctor ℤ ℤ 2).map (TopCat.ofHom f).op).hom
  change l a = b at hf
  have unit : IsUnit (e a) := by
    apply isUnit_of_dvd_one
    exact ⟨e (l b), by
      calc
        1 = e (l a) := by rw [hf,hb]
        _ = e (l (e a • b)) := congrArg (fun x => e (l x)) h
        _ = _ := by rw [map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_id]⟩
  rcases Int.isUnit_iff.mp unit with h1|h1
  · obtain ⟨c,hc⟩ := classify ha.neg
    exact ⟨-a,@c,⟨g,hg,show e (-a) = -1 by rw [map_neg,h1]⟩,hc⟩
  · obtain ⟨c,hc⟩ := classify ha
    exact ⟨a,@c,⟨g,hg,h1⟩,hc⟩
open Set Topology P202.Topology P202Specs.Topology
abbrev Plus (X : Type) := X ⊕ Unit
def base (X : Type) : Plus X := Sum.inr ()
def inc (X : Type) [TopologicalSpace X] : C(X,Plus X) := ⟨Sum.inl,continuous_inl⟩

@[instance_reducible] private def moreCells (X : Type) [TopologicalSpace X] [CWStructure X] :
    CellStructure (Plus X) where
  Cell n := Cell X n ⊕ PLift (n = 0)
  characteristic n := Sum.elim (fun c => (inc X).comp (characteristic X n c))
    (fun _ => ContinuousMap.const _ (base X))

/-- Adjoin an isolated vertex without choosing a point in any component of X. -/
theorem plusCW (X : Type) [TopologicalSpace X] [CWStructure X] :
    ∃ _ : CWStructure (Plus X), base X ∈ skeleton (Plus X) 0 := by
  classical
  let := moreCells X
  let v : Cell (Plus X) 0 := Sum.inr ⟨rfl⟩
  have hv : base X ∈ openCell (Plus X) 0 v := ⟨⟨0,by simp⟩,rfl⟩
  let j : (Σ n, Cell X n) → Σ n, Cell (Plus X) n := fun p => ⟨p.1,Sum.inl p.2⟩
  have send (p : Σ n, Cell X n) (x : X) (h : x ∈ openCell X p.1 p.2) :
      Sum.inl x ∈ openCell (Plus X) (j p).1 (j p).2 := by
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,rfl⟩
  have emb (n) (c : Cell (Plus X) n) : IsEmbedding (interiorMap (Plus X) n c) := by
    rcases c with c|⟨⟨rfl⟩⟩
    · exact IsEmbedding.inl.comp (CWStructure.interior_embedding n c)
    exact IsEmbedding.of_subsingleton _
  have dis : (univ : Set (Σ n, Cell (Plus X) n)).PairwiseDisjoint
      (fun p => openCell (Plus X) p.1 p.2) := by
    rintro ⟨n,c⟩ _ ⟨m,d⟩ _ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,e⟩
    apply ne
    rcases c with c|⟨⟨rfl⟩⟩ <;> rcases d with d|⟨⟨rfl⟩⟩
    · have he : interiorMap X m d w = interiorMap X n c z := Sum.inl.inj e
      exact congrArg j (show (⟨n,c⟩ : Σ k, Cell X k) = ⟨m,d⟩ from
        CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ ⟨z,rfl⟩ ⟨w,he⟩)
    · cases e
    · cases e
    · rfl
  have cov : ⋃ n, ⋃ c, openCell (Plus X) n c = univ := by
    apply eq_univ_of_forall
    rintro (x|⟨⟩)
    · obtain ⟨n,c,h⟩ := mem_iUnion₂.mp (show x ∈ ⋃ n, ⋃ c, openCell X n c by rw [CWStructure.cover]; trivial)
      exact mem_iUnion₂.mpr ⟨_,_,send ⟨n,c⟩ x h⟩
    exact mem_iUnion₂.mpr ⟨0,v,hv⟩
  have bd (n) (c : Cell (Plus X) n) :
      MapsTo (boundaryMap (Plus X) n c) univ (skeletonLT (Plus X) n) := by
    intro z _
    rcases c with c|⟨⟨rfl⟩⟩
    · have hx := CWStructure.boundary_lands n c (mem_univ z)
      simp only [skeletonLT,mem_iUnion] at hx ⊢
      obtain ⟨m,hm,d,hd⟩ := hx
      exact ⟨m,hm,_,send ⟨m,d⟩ _ hd⟩
    have hz := z.property
    rw [Metric.mem_sphere,Subsingleton.elim z.val 0,dist_self] at hz
    exact (zero_ne_one hz).elim
  have fin (n) (c : Cell (Plus X) n) : ∃ F : Finset (Σ m, Cell (Plus X) m),
      closedCell (Plus X) n c ⊆ ⋃ d ∈ F, openCell (Plus X) d.1 d.2 := by
    rcases c with c|⟨⟨rfl⟩⟩
    · obtain ⟨F,hF⟩ := CWStructure.closure_finite n c
      refine ⟨F.image j,?_⟩
      rintro _ ⟨z,rfl⟩
      obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hF ⟨z,rfl⟩)
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem j hp,send p _ hx⟩
    refine ⟨{⟨0,v⟩},?_⟩
    rintro _ ⟨z,rfl⟩
    exact mem_iUnion₂.mpr ⟨⟨0,v⟩,by simp,hv⟩
  have weak (B : Set (Plus X)) : IsClosed B ↔ ∀ n c, IsClosed (characteristic (Plus X) n c ⁻¹' B) := by
    refine ⟨fun hb n c => hb.preimage (characteristic _ n c).continuous,fun hb => ?_⟩
    exact isClosed_sum_iff.mpr ⟨(CWStructure.weak_topology _).mpr
      (fun n c => hb n (Sum.inl c)),isClosed_discrete _⟩
  exact ⟨cwStructureOfWeak emb dis cov bd fin weak,
    mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by simp,mem_iUnion.mpr ⟨v,hv⟩⟩⟩⟩

open scoped unitInterval
def extendAt (y : Y) (f : C(X,Y)) : PointedMap (Plus X) Y (base X) y :=
  ⟨⟨Sum.elim f (fun _ => y),continuous_sum_dom.mpr ⟨f.continuous,continuous_const⟩⟩,rfl⟩

lemma extendAt_homotopic (y : Y) (f g : C(X,Y)) :
    (extendAt y f).map.HomotopicRel (extendAt y g).map {base X} ↔ f.Homotopic g := by
  constructor
  · intro h
    exact h.homotopic.comp (ContinuousMap.Homotopic.refl (inc X))
  rintro ⟨h⟩
  let k : X × I ⊕ Unit × I → Y := Sum.elim (fun p => h p.swap) (fun _ => y)
  have hk : Continuous k := continuous_sum_dom.mpr ⟨h.continuous.comp continuous_swap,continuous_const⟩
  refine ⟨{ toFun := fun p => k (Homeomorph.sumProdDistrib p.swap)
            continuous_toFun := hk.comp (Homeomorph.sumProdDistrib.continuous.comp continuous_swap)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · rintro (x|u)
    · exact h.apply_zero x
    rfl
  · rintro (x|u)
    · exact h.apply_one x
    rfl
  · rintro t x (rfl : x = base X)
    rfl

open HomologicalComplex CategoryTheory.Limits P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass P202Specs.GoodPairQuotient P202Specs.SingularChains

def excise (X : Type) [TopologicalSpace X] : P202Specs.Excision.Data where
  pair := boundaryPair (Plus X) {base X}
  removed := {base X}
  subset := Set.Subset.rfl
  closure_subset := by
    change closure ({base X} : Set (Plus X)) ⊆ interior {base X}
    have ho : IsOpen ({base X} : Set (Plus X)) := by
      rw [show ({base X} : Set (Plus X)) = range Sum.inr by
        ext x; exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨⟨⟩,h⟩ => h.symm⟩]
      exact isOpen_range_inr
    rw [ho.interior_eq]
    exact closure_minimal Subset.rfl (by
      rw [show ({base X} : Set (Plus X)) = range Sum.inr by
        ext x; exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨⟨⟩,h⟩ => h.symm⟩]
      exact IsClosedEmbedding.inr.isClosed_range)

def outsideIso (X : Type) [TopologicalSpace X] :
    emptyPair (TopCat.of X) ≅ (excise X).excised := by
  let f : X → (excise X).excised.space := fun x => ⟨Sum.inl x,by
    change Sum.inl x ≠ (Sum.inr () : Plus X)
    simp⟩
  have he : IsEmbedding f := IsEmbedding.of_comp (continuous_inl.subtype_mk _)
    continuous_subtype_val IsEmbedding.inl
  have hs : Function.Surjective f := by
    rintro ⟨x|⟨⟩,hx⟩
    · exact ⟨x,rfl⟩
    · exact (hx rfl).elim
  let e := he.toHomeomorphOfSurjective hs
  refine ⟨⟨TopCat.ofHom ⟨e,e.continuous⟩,fun x h => False.elim h⟩,
    ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,fun x h => False.elim (x.property h)⟩,?_,?_⟩
  · apply PairMap.ext
    ext x
    exact e.symm_apply_apply x
  · apply PairMap.ext
    ext x
    exact e.apply_symm_apply x

abbrev absH (A : Type) [AddCommGroup A] (q : ℤ) (X : Type) [TopologicalSpace X] :=
  (ordinaryCohomologyFunctor ℤ A q).obj (Opposite.op (TopCat.of X))

variable {A : Type} [AddCommGroup A]
abbrev absPull (f : C(X,Y)) (a : absH A q Y) : absH A q X :=
  ((ordinaryCohomologyFunctor ℤ A q).map (TopCat.ofHom f).op).hom a

abbrev forgetPoint (A : Type) [AddCommGroup A] (q : ℤ) (x : X) :=
  homologyMap (relativeToAbsolute ℤ A (boundaryPair X {x})) q

lemma forget_natural {P Q : Pair.{0}} (f : P ⟶ Q) (A : Type) [AddCommGroup A] (q : ℤ) :
    (relativeCohomologyFunctor ℤ A q).map f.op ≫ homologyMap (relativeToAbsolute ℤ A P) q =
      homologyMap (relativeToAbsolute ℤ A Q) q ≫
        (ordinaryCohomologyFunctor ℤ A q).map f.map.op := by
  exact (homologyMap_comp _ _ q).symm.trans
    ((congrArg (fun z => homologyMap z q) (cochainSequenceMap ℤ A f).comm₁₂).trans
      (homologyMap_comp _ _ q))

/-- Excision of the isolated vertex identifies reduced classes with all ordinary classes. -/
theorem plus_bijective (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (q : ℤ) :
    Function.Bijective (fun a => absPull (inc X) ((forgetPoint A q (base X)).hom a)) := by
  let i := (outsideIso X).hom ≫ (excise X).inclusion
  let F := relativeCohomologyFunctor ℤ A q
  let P := emptyPair (TopCat.of X)
  have hi : IsIso (F.map i.op) := by
    dsimp only [i,op_comp]
    rw [Functor.map_comp]
    have : IsIso (F.map (excise X).inclusion.op) :=
      P202.CohomologyExcisionMV.excision ℤ A (excise X) q
    infer_instance
  have hp : IsIso (projection (ordinaryFunctor ℤ ℤ) P) :=
    cokernel.π_of_zero (P202.GoodPairQuotient.empty_inclusion_eq_zero ℤ (TopCat.of X))
  have ht : IsIso (relativeToAbsolute ℤ A P) := by unfold relativeToAbsolute; infer_instance
  let z := F.map i.op ≫ homologyMap (relativeToAbsolute ℤ A P) q
  have hz : IsIso z := by unfold z; infer_instance
  have hb := (asIso z).toLinearEquiv.bijective
  change Function.Bijective z.hom at hb
  unfold z F at hb
  rw [forget_natural] at hb
  exact hb

def AbsRep (a : absH A q Y) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CWStructure X],
    Function.Surjective (fun f : C(X,Y) => absPull f a) ∧
    ∀ f g : C(X,Y), absPull f a = absPull g a ↔ f.Homotopic g

open JointTopology.Homotopy
lemma unpoint {r : ℕ} {y : Y} {a : HUniversal.Spec.cohom A r y}
    (ha : C3_6.Spec.represents a) :
    AbsRep ((forgetPoint A ((r+1 : ℕ) : ℤ) y).hom a) := by
  intro X _ _
  obtain ⟨cw,hv⟩ := plusCW X
  have h := (ha.1 (Plus X) (base X) hv).1
  let n : ℤ := ((r+1 : ℕ) : ℤ)
  let b := (forgetPoint A n y).hom a
  let e := fun z => absPull (inc X) ((forgetPoint A n (base X)).hom z)
  have he : Function.Bijective e := plus_bijective A X n
  have eq (k : PointedMap (Plus X) Y (base X) y) :
      e (C3_6.Spec.pull k a) = absPull (k.map.comp (inc X)) b := by
    let u : boundaryPair (Plus X) {base X} ⟶ boundaryPair Y {y} :=
      ⟨TopCat.ofHom k.map,by intro z hz; obtain rfl : z = base X := hz; exact k.point⟩
    have hn : (forgetPoint A n (base X)).hom (C3_6.Spec.pull k a) = absPull k.map b :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (forget_natural u A n)) a
    unfold e
    rw [hn]
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((ordinaryCohomologyFunctor ℤ A n).map_comp (TopCat.ofHom k.map).op
        (TopCat.ofHom (inc X)).op)) b).symm
  constructor
  · intro z
    obtain ⟨w,rfl⟩ := he.2 z
    obtain ⟨k,rfl⟩ := h.1 w
    exact ⟨k.map.comp (inc X),(eq k).symm⟩
  · intro f g
    exact ((congrArg₂ Eq (eq (extendAt y f)).symm (eq (extendAt y g)).symm).to_iff).trans
      (he.1.eq_iff.trans ((h.2 _ _).trans (extendAt_homotopic y f g)))

theorem freeRepresentability (rep : C3_6.Spec.representability.{0}) (A : Type) [AddCommGroup A]
    (r : ℕ) (K : Type) [RCLike K] (h : labelled K A r) :
    ∃ a : absH A ((r+1 : ℕ) : ℤ) (Infinite K), AbsRep a := by
  obtain ⟨S,⟨M⟩⟩ := h
  let := S.cw
  obtain ⟨_,_,hrep⟩ := rep
  obtain ⟨a,_,_,ha⟩ := (hrep A r (Infinite K) M).2.1
  exact ⟨_,unpoint ha⟩
open HomologicalComplex P202Specs.SingularChains CategoryTheory.Limits

/- Compare coefficient rings through the values on singular simplices. -/
namespace Change
variable (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module S M]
  (B : TopCat.{0})

abbrev Cx := ordinaryCochains S M B
abbrev Z1 := (Cx S M B).cycles 1
abbrev read (n : ℕ) : (Cx S M B).X (n : ℤ) ≃ₗ[S] (Simplex B n → M) :=
  (ordinaryCochainsEquiv S M B n).trans (Finsupp.llift M S S _).symm

lemma read_d (n : ℕ) (a : (Cx S M B).X (n : ℤ)) (s : Simplex B (n+1)) :
    read S M B (n+1) ((Cx S M B).d n (↑(n+1 : ℕ)) a) s =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • read S M B n a (face i s) := by
  let l : (ordinaryComplex S S B).X (n : ℤ) →ₗ[S] M := a
  change l ((ordinaryComplex S S B).d _ _ ((ordinaryNonnegativeIso S S B (n+1)).inv
    (Finsupp.single s 1))) = _
  rw [P202.CapProducts.ordinary_boundary_inv, P202.SingularChains.boundary_single,
    map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul]
  rfl

abbrev val (z : Z1 S M B) := read S M B 1 ((Cx S M B).iCycles 1 z)

lemma closed (z : Z1 S M B) (s : Simplex B 2) :
    (∑ i : Fin 3, (-1 : ℤ)^i.val • val S M B z (face i s)) = 0 := by
  rw [← read_d S M B 1 ((Cx S M B).iCycles 1 z) s]
  have h : (Cx S M B).d 1 (((ComplexShape.down ℤ).symm).next 1) ((Cx S M B).iCycles 1 z) = 0 :=
    congrArg (fun f => f z) ((Cx S M B).sc 1).iCycles_g
  rw [((ComplexShape.down ℤ).symm).next_eq' (show ((ComplexShape.down ℤ).symm).Rel 1 2 by simp)] at h
  change read S M B 2 ((Cx S M B).d 1 2 _) s = _
  rw [h,map_zero]
  rfl

lemma realize (a : Simplex B 1 → M)
    (h : ∀ s : Simplex B 2, (∑ i : Fin 3, (-1 : ℤ)^i.val • a (face i s)) = 0) :
    ∃ z : Z1 S M B, val S M B z = a := by
  let x := (read S M B 1).symm a
  have hx : (Cx S M B).d 1 2 x = 0 := by
    apply (read S M B 2).injective
    rw [map_zero]
    funext s
    exact (read_d S M B 1 x s).trans (by unfold x; rw [LinearEquiv.apply_symm_apply]; exact h s)
  let L := (Cx S M B).sc 1
  let u : L.moduleCatLeftHomologyData.K := ⟨x,by
    change (Cx S M B).d 1 (((ComplexShape.down ℤ).symm).next 1) x = 0
    rw [((ComplexShape.down ℤ).symm).next_eq' (show ((ComplexShape.down ℤ).symm).Rel 1 2 by simp)]
    exact hx⟩
  refine ⟨L.moduleCatCyclesIso.inv u,?_⟩
  have e : (Cx S M B).iCycles 1 (L.moduleCatCyclesIso.inv u) = x :=
    congrArg (fun f => f u) L.moduleCatCyclesIso_inv_iCycles
  unfold val
  rw [e]
  exact LinearEquiv.apply_symm_apply _ _

abbrev cl (z : Z1 S M B) := (Cx S M B).homologyπ 1 z

lemma same (z w : Z1 S M B) : cl S M B z = cl S M B w ↔
    ∃ b : Simplex B 0 → M, ∀ s : Simplex B 1,
      (∑ i : Fin 2, (-1 : ℤ)^i.val • b (face i s)) = val S M B z s - val S M B w s := by
  unfold cl
  rw [← sub_eq_zero, ← map_sub]
  change ((Cx S M B).sc 1).homologyπ (z-w) = 0 ↔ _
  rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff]
  change (∃ x : (Cx S M B).X (((ComplexShape.down ℤ).symm).prev 1),
    (Cx S M B).d _ 1 x = (Cx S M B).iCycles 1 (z-w)) ↔ _
  rw [((ComplexShape.down ℤ).symm).prev_eq' (show ((ComplexShape.down ℤ).symm).Rel 0 1 by simp)]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨read S M B 0 x,fun s => ?_⟩
    refine (read_d S M B 0 x s).symm.trans ?_
    change read S M B 1 ((Cx S M B).d 0 1 x) s = _
    rw [h,map_sub,map_sub]
    rfl
  · rintro ⟨b,h⟩
    refine ⟨(read S M B 0).symm b,(read S M B 1).injective ?_⟩
    funext s
    rw [map_sub,map_sub]
    exact (read_d S M B 0 _ s).trans (by rw [LinearEquiv.apply_symm_apply]; exact h s)

variable {B} {D : TopCat.{0}}
abbrev pre (f : B ⟶ D) (z : Z1 S M D) : Z1 S M B :=
  cyclesMap ((ordinaryCochainFunctor S M).map f.op) 1 z

lemma cl_pre (f : B ⟶ D) (z : Z1 S M D) :
    ((ordinaryCohomologyFunctor S M 1).map f.op).hom (cl S M D z) = cl S M B (pre S M f z) :=
  congrArg (fun g => g z) (homologyπ_naturality ((ordinaryCochainFunctor S M).map f.op) 1)

open scoped Simplicial
lemma val_pre (f : B ⟶ D) (z : Z1 S M D) (s : Simplex B 1) :
    val S M B (pre S M f z) s = val S M D z ((TopCat.toSSet.map f).app (.op ⦋1⦌) s) := by
  have h : (Cx S M B).iCycles 1 (pre S M f z) =
      ((ordinaryCochainFunctor S M).map f.op).f 1 ((Cx S M D).iCycles 1 z) :=
    congrArg (fun g => g z) (cyclesMap_i ((ordinaryCochainFunctor S M).map f.op) 1)
  unfold val
  rw [h]
  let l : (ordinaryComplex S S D).X 1 →ₗ[S] M := (Cx S M D).iCycles 1 z
  change l (((ordinaryFunctor S S).map f).f 1
    ((ordinaryNonnegativeIso S S B 1).inv (Finsupp.single s 1))) = _
  exact congrArg l ((P202.CapProducts.ordinary_chainMap_inv S f 1 (Finsupp.single s 1)).trans
    (congrArg (fun c => (ordinaryNonnegativeIso S S D 1).inv c)
      (P202.SingularChains.chainMap_single S S f 1 s 1)))

lemma onto (B : TopCat.{0}) : Function.Surjective (cl S M B) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

variable {S M}
lemma compare {z w : Z1 ℤ R B} {z' w' : Z1 R R B}
    (hz : val ℤ R B z = val R R B z') (hw : val ℤ R B w = val R R B w') :
    cl ℤ R B z = cl ℤ R B w ↔ cl R R B z' = cl R R B w' := by
  rw [same,same,hz,hw]

lemma matching {z : Z1 ℤ R D} {w : Z1 R R D} (h : val ℤ R D z = val R R D w)
    (f : B ⟶ D) : val ℤ R B (pre ℤ R f z) = val R R B (pre R R f w) := by
  funext s
  rw [val_pre,val_pre,h]
end Change

open LineClass.Change in
theorem changeRing {a : absH R 1 Y} (ha : AbsRep a) : ∃ b : H R 1 Y, Represents b := by
  obtain ⟨z,rfl⟩ := onto ℤ R (TopCat.of Y) a
  obtain ⟨w,hw⟩ := realize R R (TopCat.of Y) _ (closed ℤ R _ z)
  refine ⟨cl R R _ w,?_⟩
  intro X _ _
  have eq (f : C(X,Y)) := matching hw.symm (TopCat.ofHom f)
  constructor
  · intro b
    obtain ⟨v,rfl⟩ := onto R R (TopCat.of X) b
    obtain ⟨u,hu⟩ := realize ℤ R (TopCat.of X) _ (closed R R _ v)
    obtain ⟨f,hf⟩ := (ha X).1 (cl ℤ R _ u)
    refine ⟨f,(cl_pre R R (TopCat.ofHom f) w).trans ?_⟩
    exact (Change.compare (eq f) hu).mp ((cl_pre ℤ R (TopCat.ofHom f) z).symm.trans hf)
  · intro f g
    refine Iff.trans ?_ ((ha X).2 f g)
    unfold absPull pull
    rw [cl_pre,cl_pre,cl_pre,cl_pre]
    exact (Change.compare (eq f) (eq g)).symm

theorem real_conditional (rep : Homotopy.C3_6.Spec.representability.{0}) : realType := by
  obtain ⟨a,ha⟩ := freeRepresentability rep (ZMod 2) 0 ℝ realEM
  obtain ⟨w,hw⟩ := changeRing (R := ZMod 2) (Y := Infinite ℝ) (a := a) ha
  exact realOfRepresenting w hw

theorem complex_conditional (rep : Homotopy.C3_6.Spec.representability.{0}) : complexType := by
  obtain ⟨a,ha⟩ := freeRepresentability rep ℤ 1 ℂ complexEM
  exact complexOfRepresenting a ha

end JointTopology.Bundles.LineClass

theorem _root_.«JointTopology».«Bundles».«LineClass».«complex» : _root_.«JointTopology».«Bundles».«LineClass».«complexType» :=
  @_root_.«JointTopology».«Bundles».«LineClass».«complex_conditional» (@_root_.«JointTopology».«Homotopy».«C3_6».«representability».{0})
theorem _root_.«JointTopology».«Bundles».«LineClass».«real» : _root_.«JointTopology».«Bundles».«LineClass».«realType» :=
  @_root_.«JointTopology».«Bundles».«LineClass».«real_conditional» (@_root_.«JointTopology».«Homotopy».«C3_6».«representability».{0})
