import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HGraph
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GraphFundamentalGroup
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCells
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadSubcomplexRetraction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_2
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.FundamentalGroupoid

universe u v
namespace JointTopology.Homotopy.C3_2
open P202.Cellular P202Specs.Topology P202.Topology
open scoped unitInterval
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y}

theorem moveVertex [CWStructure X] (hx : x ∈ skeleton X 0)
    (f : C(X,Y)) (p : Path (f x) y) :
    ∃ g : PointedMap X Y x y, ∃ H : f.Homotopy g.map, ∀ t, H (t,x) = p t := by
  obtain ⟨A,hA⟩ := CellularApproximation.exists_vertexSubcomplex x hx
  have eq (a : A) : a.val = x := Set.mem_singleton_iff.mp (hA ▸ a.property : a.val ∈ ({x} : Set X))
  let h : (f.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A)).Homotopy
      (ContinuousMap.const A y) := {
    toFun z := p z.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left a := p.source.trans (congrArg f (eq a).symm)
    map_one_left _ := p.target }
  obtain ⟨g,H,hH⟩ := cwHomotopyExtension X Y A f _ h
  have e (t : I) : H (t,x) = p t := hH t ⟨x,by rw [hA]; simp⟩
  exact ⟨⟨g,(H.map_one_left x).symm.trans ((e 1).trans p.target)⟩, H, e⟩

private theorem castSquare {a b : Y} (ha : y = a) (hb : y = b)
    (p : PathClass a a) (q : PathClass b b) (r : PathClass a b)
    (h : p.trans r = r.trans q) :
    (p.cast ha ha).trans (r.cast ha hb) = (r.cast ha hb).trans (q.cast hb hb) := by
  subst a b
  simpa using h

theorem traceConjugates (f g : PointedMap X Y x y) (H : f.map.Homotopy g.map)
    (a : Pi1 X x) :
    let c := loopClass ((H.evalAt x).cast f.point.symm g.point.symm)
    f.induced a * c = c * g.induced a := by
  obtain ⟨p,rfl⟩ := loopClass_surjective a
  apply pathClass_injective
  simp only [pathClass_mul, induced_pathClass, pathClass_loopClass,
    Path.Homotopic.Quotient.mk_cast]
  apply castSquare
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map] using
    (Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p))

theorem freeCriterion [CWStructure X] (hx : x ∈ skeleton X 0)
    (unique : ∀ f g : PointedMap X Y x y, f.induced = g.induced → Nonempty (f.BasedHomotopy g))
    (f g : PointedMap X Y x y) :
    f.map.Homotopic g.map ↔ ∃ c : Pi1 Y y, ∀ a, f.induced a * c = c * g.induced a := by
  constructor
  · rintro ⟨H⟩
    exact ⟨_,traceConjugates f g H⟩
  rintro ⟨c,hc⟩
  obtain ⟨p,rfl⟩ := loopClass_surjective c
  obtain ⟨k,H,e⟩ := moveVertex hx f.map (p.cast f.point rfl)
  have hp : (H.evalAt x).cast f.point.symm k.point.symm = p := by
    ext t
    exact e t
  have he : k.induced = g.induced := by
    ext a
    have h := traceConjugates f k H a
    dsimp only at h
    rw [hp] at h
    exact mul_left_cancel (h.symm.trans (hc a))
  obtain ⟨K⟩ := unique k g he
  exact ⟨H.trans K.toHomotopy⟩

theorem basedRepresentative [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (hx : x ∈ skeleton X 0) (h : C(X,Y)) :
    ∃ f : PointedMap X Y x y, h.Homotopic f.map := by
  let := cw_pathConnectedSpace (X := Y)
  obtain ⟨g,H,_⟩ := moveVertex hx h (PathConnectedSpace.somePath _ y)
  exact ⟨g,⟨H⟩⟩

open DiskBoundaryFilling

theorem fillHigher [CWStructure Y] [ConnectedSpace Y]
    (van : ∀ n : ℕ, Subsingleton (HigherPi (n + 2) Y y))
    (n : ℕ) (b : C(Sphere (n+3),Y)) :
    ∃ g : C(Disk (n+3),Y), ∀ z, g (boundaryInclusion _ z) = b z := by
  let := cw_pathConnectedSpace (X := Y)
  let q := cubeSpherePresentation (n+1)
  let z := b q.pole
  obtain ⟨E,_⟩ := higherBasepointTransport (n+1) Y z y (PathConnectedSpace.somePath z y)
  let a : CubeMap (n+2) z := ⟨b.comp q.map, fun t ht => congrArg b (q.boundary t ht)⟩
  have he : cubeClass a = cubeClass (GenLoop.const : CubeMap (n+2) z) :=
    E.injective ((van n).elim _ _)
  obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp he
  have hb := sphere_null_of_cube_null q b a (fun _ => rfl) H
  obtain ⟨g,hg⟩ := sphere_filling_of_nullhomotopic q.pole b hb
  exact ⟨g.comp ⟨cellularDiskHomeomorph _,(cellularDiskHomeomorph _).continuous⟩,hg⟩

open P202.Topology.HomotopyExtension

theorem extendRelative [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (van : ∀ n : ℕ, Subsingleton (HigherPi (n + 2) Y y))
    (A : Subcomplex X) (low : skeletonLT X 3 ⊆ A.carrier) (f : C(A,Y)) :
    ∃ F : C(X,Y), ∀ a : A, F a.val = f a := by
  classical
  let Stage (n : ℕ) := {g : C(skeletonLT X (n+3),Y) //
    ∀ a (ha : a.val ∈ A.carrier), g a = f ⟨a.val,ha⟩}
  let start : Stage 0 := ⟨f.comp ⟨fun a => ⟨a.val,low a.property⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ _ => rfl⟩
  have step (n : ℕ) (g : Stage n) :
      ∃ h : Stage (n+1), ∀ a, h.val (oldSkeletonInclusion X _ a) = g.val a := by
    have cell (c : Cell X (n+3)) : ∃ G : C(Disk (n+3),Y),
        (∀ z, G (boundaryInclusion _ z) = g.val (attachingMap _ c z)) ∧
        ∀ z (hz : characteristic X _ c z ∈ A.carrier),
          G z = f ⟨characteristic X _ c z,hz⟩ := by
      by_cases hc : c ∈ A.cells _
      · let d : C(Disk (n+3),A) := ⟨fun z => ⟨_,selected_disk_mem closureOpenCell A c hc z⟩,
          (characteristic X _ c).continuous.subtype_mk _⟩
        exact ⟨f.comp d,fun z => (g.property (attachingMap _ c z)
          (d (boundaryInclusion _ z)).property).symm, fun _ _ => rfl⟩
      obtain ⟨G,hG⟩ := fillHigher van n (g.val.comp (attachingMap _ c))
      refine ⟨G,hG,?_⟩
      intro z hz
      rcases disk_point_alternative z with ⟨w,rfl⟩ | ⟨w,rfl⟩
      · exact (hG w).trans (g.property _ hz)
      · exact (hc (selected_of_openCell_mem A c ⟨w,rfl⟩ hz)).elim
    choose G hG ha using cell
    obtain ⟨h,hh,hd⟩ := exists_attachment_pasting (n+3) g.val G hG
    refine ⟨⟨h,?_⟩,hh⟩
    intro a
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient (n+3)).surjective a
    rcases p with a | ⟨c,z⟩
    · exact fun h => (hh a).trans (g.property a h)
    · exact fun h => (hd c z).trans (ha c z h)
  let S : (n : ℕ) → Stage n := Nat.rec start (fun n g => (step n g).choose)
  have compat (m n : ℕ) (h : m ≤ n) (a : skeletonLT X (m+3)) :
      (S n).val ⟨a.val,P202.Topology.HomotopyExtension.skeletonLT_mono (Nat.add_le_add_right h 3) a.property⟩ =
        (S m).val a := by
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      exact ((step n (S n)).choose_spec
        ⟨a.val,P202.Topology.HomotopyExtension.skeletonLT_mono (Nat.add_le_add_right h 3) a.property⟩).trans ih
  choose l hl using (P202.Topology.HomotopyExtension.mem_some_skeleton (X := X))
  let F (a : X) := (S (l a)).val ⟨a,P202.Topology.HomotopyExtension.skeletonLT_mono
    (Nat.le_add_right _ 3) (hl a)⟩
  have agree (n : ℕ) (a : skeletonLT X (n+3)) : F a.val = (S n).val a :=
    (compat (l a.val) _ (le_max_left _ n) ⟨a.val,
      P202.Topology.HomotopyExtension.skeletonLT_mono (Nat.le_add_right _ 3) (hl a.val)⟩).symm.trans
      (compat n _ (le_max_right _ _) a)
  refine ⟨⟨F,?_⟩,fun a => (S (l a.val)).property _ a.property⟩
  apply (continuityTest F).mpr
  intro n c
  let d (z : Disk n) : skeletonLT X (n+3) := ⟨characteristic X n c z,
    P202.Topology.HomotopyExtension.skeletonLT_mono (by omega : n+1 ≤ n+3)
      (characteristic_mem_skeletonLT n c z)⟩
  have hd : Continuous d := (characteristic X n c).continuous.subtype_mk _
  exact ((S n).val.continuous.comp hd).congr (fun z => (agree n (d z)).symm)

theorem skeletonSubcomplex [CWStructure X] (n : ℕ) :
    ∃ A : Subcomplex X, A.carrier = skeletonLT X n := by
  let B : Subcomplex X := { cells := fun _ => ∅, contains_closures := by simp }
  refine ⟨skeletalUnion closureOpenCell B n,?_⟩
  rw [skeletalUnion_carrier]
  simp [B,Subcomplex.carrier]

theorem assemble [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (van : ∀ n : ℕ, Subsingleton (HigherPi (n + 2) Y y))
    (f : C(skeletonLT X 3,Y)) :
    ∃ F : C(X,Y), ∀ a : skeletonLT X 3, F a.val = f a := by
  obtain ⟨A,hA⟩ := skeletonSubcomplex (X := X) 3
  have h : skeletonLT X 3 ⊆ A.carrier := hA.ge
  obtain ⟨F,hF⟩ := extendRelative van A h
    (f.comp ⟨fun a => ⟨a.val,hA.le a.property⟩,continuous_subtype_val.subtype_mk _⟩)
  exact ⟨F,fun a => hF ⟨a.val,h a.property⟩⟩

theorem extendGraphHomotopy [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (van : ∀ n : ℕ, Subsingleton (HigherPi (n + 2) Y y))
    (f g : PointedMap X Y x y) (hx : x ∈ skeletonLT X 2)
    (H : C(I × skeletonLT X 2,Y))
    (h0 : ∀ a, H (0,a) = f.map a.val) (h1 : ∀ a, H (1,a) = g.map a.val)
    (hf : ∀ t, H (t,⟨x,hx⟩) = f.map x) : Nonempty (f.BasedHomotopy g) := by
  obtain ⟨A,hA⟩ := skeletonSubcomplex (X := X) 2
  obtain ⟨cw,sk,sub⟩ := HCells.prism X
  obtain ⟨B,hB⟩ := sub A {0,1} (Set.Subset.rfl)
  have low : skeletonLT (I × X) 3 ⊆ B.carrier := by
    rw [← skeletonIndexing 2, sk, hB]
    have e : (↑(2 : ℕ) : ℤ) - 1 = ↑(1 : ℕ) := rfl
    rw [e,skeletonIndexing 1,← hA]
    rintro z (hz|hz)
    · exact Or.inl hz.1
    · exact Or.inr hz.2
  let L : Set (I × X) := {p | p.1 = 0}
  let R : Set (I × X) := {p | p.1 = 1}
  let T : Set (I × X) := {p | p.2 ∈ A.carrier}
  have l : IsClosed L := isClosed_eq continuous_fst continuous_const
  have r : IsClosed R := isClosed_eq continuous_fst continuous_const
  have t : IsClosed T := (subcomplex_isClosed closureOpenCell A).preimage continuous_snd
  let sndMap (S : Set (I × X)) : C(S,X) :=
    ⟨fun p => p.val.2,continuous_snd.comp continuous_subtype_val⟩
  obtain ⟨k,kl,kr⟩ := exists_closed_pasting L R l r (f.map.comp (sndMap L))
    (g.map.comp (sndMap R)) (fun p a b => False.elim (zero_ne_one ((Eq.symm a).trans b)))
  let d : C(T,I × skeletonLT X 2) :=
    ⟨fun p => (p.val.1,⟨p.val.2,hA.le p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk ((sndMap T).continuous.subtype_mk _)⟩
  have hag : ∀ p (a : p ∈ L ∪ R) (b : p ∈ T), k ⟨p,a⟩ = H.comp d ⟨p,b⟩ := by
    rintro ⟨s,z⟩ (hs|hs) hz
    · change s = 0 at hs
      subst s
      exact (kl _ rfl).trans (h0 ⟨z,hA.le hz⟩).symm
    · change s = 1 at hs
      subst s
      exact (kr _ rfl).trans (h1 ⟨z,hA.le hz⟩).symm
  obtain ⟨b,be,bt⟩ := exists_closed_pasting _ _ (l.union r) t k (H.comp d) hag
  have eq : B.carrier = (L ∪ R) ∪ T := hB
  obtain ⟨F,hF⟩ := extendRelative van B low
    (b.comp ⟨fun a => ⟨a.val,eq.le a.property⟩,continuous_subtype_val.subtype_mk _⟩)
  have hb (z) (hz : z ∈ (L ∪ R) ∪ T) : F z = b ⟨z,hz⟩ := hF ⟨z,eq.ge hz⟩
  refine ⟨⟨⟨F,?_,?_⟩,?_⟩⟩
  · intro z
    exact (hb (0,z) (.inl (.inl rfl))).trans
      ((be _ (.inl rfl)).trans (kl _ rfl))
  · intro z
    exact (hb (1,z) (.inl (.inr rfl))).trans
      ((be _ (.inr rfl)).trans (kr _ rfl))
  · intro s z hz
    change z = x at hz
    subst z
    exact (hb (s,x) (.inr (hA.ge hx))).trans ((bt _ (hA.ge hx)).trans (hf s))

variable {E : Type u}

theorem bouquetMap (p : E → Path y y) :
    ∃ f : PointedMap (WeakBouquet E) Y (bouquetVertex E) y,
      ∀ e t, f.map (bouquetLoop e t) = p e t := by
  let k : BouquetPresentation E → Y := Sum.elim (fun _ => y) (fun z => p z.1 z.2)
  have hk : Continuous k := continuous_sumElim.mpr
    ⟨continuous_const,continuous_sigma fun e => (p e).continuous⟩
  have hv (a : BouquetPresentation E) (ha : bouquetVertexLocus a) : k a = y := by
    rcases a with a|⟨e,t⟩
    · rfl
    change t = 0 ∨ t = 1 at ha
    rcases ha with rfl|rfl
    · exact (p e).source
    · exact (p e).target
  have hr : ∀ a b, (bouquetSetoid E).r a b → k a = k b := by
    rintro a b (rfl|⟨ha,hb⟩)
    · rfl
    · exact (hv a ha).trans (hv b hb).symm
  exact ⟨⟨⟨Quotient.lift k hr,hk.quotient_lift hr⟩,rfl⟩,fun _ _ => rfl⟩

theorem bouquetRealize (φ : Pi1 (WeakBouquet E) (bouquetVertex E) →* Pi1 Y y) :
    ∃ f : PointedMap (WeakBouquet E) Y (bouquetVertex E) y, f.induced = φ := by
  obtain ⟨B,hB⟩ := bouquetFreeGroup E
  choose p hp using fun e : E => loopClass_surjective (φ (loopClass (bouquetLoop e)))
  obtain ⟨f,hf⟩ := bouquetMap p
  have he : f.induced.comp B.toMonoidHom = φ.comp B.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro e
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,hB,← hp]
    rw [inducedFormula]
    apply congrArg loopClass
    ext t
    exact hf e t
  refine ⟨f,?_⟩
  apply MonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := B.surjective a
  exact DFunLike.congr_fun he b

theorem bouquetUnique (f g : PointedMap (WeakBouquet E) Y (bouquetVertex E) y)
    (he : f.induced = g.induced) : Nonempty (f.BasedHomotopy g) := by
  let p (h : PointedMap (WeakBouquet E) Y (bouquetVertex E) y) (e : E) :=
    ((bouquetLoop e).map h.map.continuous).cast h.point.symm h.point.symm
  have hh (e : E) : (p f e).Homotopic (p g e) := by
    have h := DFunLike.congr_fun he (loopClass (bouquetLoop e))
    rw [inducedFormula,inducedFormula] at h
    exact Path.Homotopic.Quotient.eq.mp (congrArg pathClass h)
  let K (e : E) := (hh e).some
  let c : C(I,Y) := ContinuousMap.const I y
  let P (e : E) : Path c c := {
    toFun := ((K e).toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩).curry
    continuous_toFun := ((K e).toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩).curry.continuous
    source' := by ext t; exact (K e).source t
    target' := by ext t; exact (K e).target t }
  obtain ⟨F,hF⟩ := bouquetMap P
  refine ⟨⟨⟨F.map.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,?_⟩,?_⟩⟩
  · rintro ⟨a|⟨e,t⟩⟩
    · exact (congrArg (fun h : C(I,Y) => h 0) F.point).trans f.point.symm
    · exact (congrArg (fun h : C(I,Y) => h 0) (hF e t)).trans ((K e).apply_zero t)
  · rintro ⟨a|⟨e,t⟩⟩
    · exact (congrArg (fun h : C(I,Y) => h 1) F.point).trans g.point.symm
    · exact (congrArg (fun h : C(I,Y) => h 1) (hF e t)).trans ((K e).apply_one t)
  · intro t z hz
    change z = bouquetVertex E at hz
    subst z
    exact (congrArg (fun h : C(I,Y) => h t) F.point).trans f.point.symm

section Graph
variable [CWStructure X] (h : IsGraph X) (T : Set (Cell X 1))
    (ht : (graphEndpoints X).IsSpanningTree T) (r : GraphVertex X)

include ht in
theorem rootedContraction :
    ∃ K : C(graphSubcomplex T × I,X),
      (∀ a, K (a,0) = a.val) ∧ (∀ a, K (a,1) = r.val) ∧
      ∀ hr t, K (⟨r.val,hr⟩,t) = r.val := by
  let v (w : GraphVertex X) := (treeVertexRootPath ht r w).toContinuousMap
  let e (c : T) := treeEdgeSquare ht r c.val
  have l : ∀ (c : T) s, e c (s,0) = v ((graphEndpoints X).source c.val) s :=
    fun c s => treeEdgeSquare_left ht r c.val c.property s
  have u : ∀ (c : T) s, e c (s,1) = v ((graphEndpoints X).target c.val) s :=
    fun c s => treeEdgeSquare_right ht r c.val c.property s
  let K := graphSubcomplexHomotopy T v e l u
  have hv (w : GraphVertex X) (hw : w.val ∈ (graphSubcomplex T).carrier) (s : I) :
      K (⟨w.val,hw⟩,s) = treeVertexRootPath ht r w s :=
    graphSubcomplexHomotopy_vertex T v e l u w hw s
  have he (c : Cell X 1) (hc : c ∈ T) (t : I)
      (ha : graphEdgePath c t ∈ (graphSubcomplex T).carrier) (s : I) :
      K (⟨graphEdgePath c t,ha⟩,s) = treeEdgeSquare ht r c (s,t) :=
    graphSubcomplexHomotopy_edge T v e l u ⟨c,hc⟩ t ha s
  refine ⟨K,?_,?_,fun hr t => by rw [hv,treeVertexRootPath_root]; rfl⟩
  · rintro ⟨a,ha⟩
    have h' : a ∈ graphTreeCarrier T := graphSubcomplex_carrier T ▸ ha
    rcases graphTreeCarrier_point_cases h' with ⟨w,rfl⟩ | ⟨c,hc,t,rfl⟩
    · exact (hv w ha 0).trans (treeVertexRootPath ht r w).source
    · rw [he c hc,treeEdgeSquare_zero]
  · rintro ⟨a,ha⟩
    have h' : a ∈ graphTreeCarrier T := graphSubcomplex_carrier T ▸ ha
    rcases graphTreeCarrier_point_cases h' with ⟨w,rfl⟩ | ⟨c,hc,t,rfl⟩
    · exact (hv w ha 1).trans (treeVertexRootPath ht r w).target
    · rw [he c hc,treeEdgeSquare_one]

include ht in
theorem normalizeGraph (f : PointedMap X Y r.val y) :
    ∃ k : PointedMap (WeakBouquet {c : Cell X 1 // c ∉ T}) Y (bouquetVertex _) y,
      Nonempty (f.BasedHomotopy (k.comp (graphBouquetPointedMap h T r))) := by
  obtain ⟨K,k0,k1,kr⟩ := rootedContraction T ht r
  let A := graphSubcomplex T
  have hr : r.val ∈ A.carrier := by
    rw [show A = graphSubcomplex T from rfl, graphSubcomplex_carrier]
    exact Or.inl r.property
  let b : (f.map.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A)).Homotopy
      (ContinuousMap.const A y) := {
    toFun z := f.map (K (z.2,z.1))
    continuous_toFun := f.map.continuous.comp (K.continuous.comp continuous_swap)
    map_zero_left a := congrArg f.map (k0 a)
    map_one_left a := (congrArg f.map (k1 a)).trans f.point }
  obtain ⟨g,H,hH⟩ := cwHomotopyExtension X Y A f.map _ b
  have hg (a : A) : g a.val = y := (H.apply_one _).symm.trans ((hH 1 a).trans (b.apply_one a))
  have rel : ∀ a b, (collapseSetoid A).r a b → g a = g b := by
    rintro a b (rfl|⟨ha,hb⟩)
    · rfl
    · exact (hg ⟨a,ha⟩).trans (hg ⟨b,hb⟩).symm
  let d : C(Collapse A,Y) := ⟨Quotient.lift g rel,g.continuous.quotient_lift rel⟩
  let B := graphCollapseBouquetHomeomorph h T r
  let k := d.comp (⟨B.symm,B.symm.continuous⟩ : C(_,Collapse A))
  let q := graphBouquetPointedMap h T r
  have eq : k.comp q.map = g := by
    ext z
    exact congrArg d (B.symm_apply_apply (collapseProjection A z))
  have kp : k (bouquetVertex _) = y := by
    rw [← q.point]
    exact (DFunLike.congr_fun eq r.val).trans (hg ⟨r.val,hr⟩)
  refine ⟨⟨k,kp⟩,?_⟩
  change Nonempty (ContinuousMap.HomotopyRel f.map (k.comp q.map) {r.val})
  rw [eq]
  refine ⟨⟨H,?_⟩⟩
  intro t z hz
  change z = r.val at hz
  subst z
  exact (hH t ⟨r.val,hr⟩).trans (congrArg f.map (kr hr t))

end Graph
theorem graphCases [CWStructure X] [ConnectedSpace X] (h : IsGraph X) (r : GraphVertex X) (y : Y) :
    Function.Surjective (PointedMap.induced : PointedMap X Y r.val y → (Pi1 X r.val →* Pi1 Y y)) ∧
    ∀ f g : PointedMap X Y r.val y, f.induced = g.induced → Nonempty (f.BasedHomotopy g) := by
  obtain ⟨T,ht,_⟩ := graph_spanningTree_exists h
  let q := graphBouquetPointedMap h T r
  have bij : Function.Bijective q.induced :=
    graphBouquetPointedMap_induced_bijective h T r (graph_tree_contractible ht)
  constructor
  · intro φ
    let B := MulEquiv.ofBijective q.induced bij
    obtain ⟨k,hk⟩ := bouquetRealize (φ.comp B.symm.toMonoidHom)
    refine ⟨k.comp q,?_⟩
    rw [induced_comp,hk]
    exact MonoidHom.ext fun a => congrArg φ (B.symm_apply_apply a)
  intro f g he
  obtain ⟨k,hk⟩ := normalizeGraph h T ht r f
  obtain ⟨l,hl⟩ := normalizeGraph h T ht r g
  have eq := ((basedHomotopy X Y _ _ f _ hk).symm.trans he).trans (basedHomotopy X Y _ _ g _ hl)
  rw [induced_comp,induced_comp] at eq
  have kl : k.induced = l.induced := by
    apply MonoidHom.ext
    intro a
    obtain ⟨b,rfl⟩ := bij.2 a
    exact DFunLike.congr_fun eq b
  obtain ⟨H⟩ := bouquetUnique k l kl
  have M : (k.comp q).BasedHomotopy (l.comp q) := {
    toHomotopy := H.toHomotopy.compContinuousMap q.map
    prop' := by
      intro t z hz
      change z = r.val at hz
      subst z
      exact H.eq_fst t (show q.map r.val ∈ ({bouquetVertex _} : Set _) from q.point) }
  exact ⟨hk.some.trans (M.trans hl.some.symm)⟩

open P202.Topology.OneSkeletonGraph

theorem basedUnique [CWStructure X] [ConnectedSpace X] [CWStructure Y] [ConnectedSpace Y]
    (hx : x ∈ skeleton X 0) (van : ∀ n : ℕ, Subsingleton (HigherPi (n + 2) Y y))
    (f g : PointedMap X Y x y) (he : f.induced = g.induced) :
    Nonempty (f.BasedHomotopy g) := by
  let := oneSkeletonConnected (X := X)
  let := OneSkeletonGraph.cw (X := X)
  let r := vertexEquiv.symm (⟨x,(skeletonIndexing 0).le hx⟩ : GraphVertex X)
  let i : PointedMap (OneSkeleton X) X r.val x := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  obtain ⟨H⟩ := (graphCases oneSkeleton_isGraph r y).2 (f.comp i) (g.comp i)
    (by rw [induced_comp,induced_comp,he])
  exact extendGraphHomotopy van f g r.val.property H.toContinuousMap
    H.apply_zero H.apply_one (fun t => H.eq_fst t (Set.mem_singleton r.val))

private theorem kernelTransport (f : PointedMap X Y x y) {z : X}
    (p : Path x z) (a : Pi1 X z) :
    f.induced (changeBasepoint p a) = 1 ↔
      (⟨f.map,rfl⟩ : PointedMap X Y z (f.map z)).induced a = 1 := by
  rcases f with ⟨f,rfl⟩
  rw [inducedChangeBasepoint f p]
  exact map_eq_one_iff _ (changeBasepoint (p.map f.continuous)).injective

theorem fillTwo [CWStructure X] [PathConnectedSpace (OneSkeleton X)]
    (r : OneSkeleton X) (f : PointedMap (OneSkeleton X) Y r y)
    (φ : Pi1 X r.val →* Pi1 Y y)
    (he : f.induced = φ.comp
      (⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩ : PointedMap (OneSkeleton X) X r r.val).induced)
    (c : Cell X 2) :
    ∃ g : C(Disk 2,Y), ∀ z, g (boundaryInclusion 2 z) = f.map (attachingMap 2 c z) := by
  let q := cubeSpherePresentation 0
  let j := attachingMap 2 c
  let z := j q.pole
  let p := PathConnectedSpace.somePath r z
  let d : PointedMap (Sphere 2) (OneSkeleton X) q.pole z := ⟨j,rfl⟩
  let i : PointedMap (OneSkeleton X) X z z.val := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  let i₀ : PointedMap (OneSkeleton X) X r r.val := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  let k : PointedMap (OneSkeleton X) Y z (f.map z) := ⟨f.map,rfl⟩
  have kill (a : Pi1 (Sphere 2) q.pole) : (k.comp d).induced a = 1 := by
    let bd : PointedMap (Sphere 2) (Disk 2) q.pole (boundaryInclusion 2 q.pole) :=
      ⟨⟨boundaryInclusion 2,continuous_subtype_val.subtype_mk _⟩,rfl⟩
    let χ : PointedMap (Disk 2) X (boundaryInclusion 2 q.pole) z.val :=
      ⟨characteristic X 2 c,rfl⟩
    have hc : ContractibleSpace (Disk 2) :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
        (Metric.nonempty_closedBall.mpr zero_le_one)
    have hi : i.induced (d.induced a) = 1 := by
      change (i.induced.comp d.induced) a = 1
      rw [← induced_comp]
      change (χ.comp bd).induced a = 1
      rw [induced_comp,MonoidHom.comp_apply,show bd.induced a = 1 from Subsingleton.elim _ _,map_one]
    rw [induced_comp,MonoidHom.comp_apply]
    apply (kernelTransport f p _).mp
    rw [he,MonoidHom.comp_apply,(kernelTransport i₀ p _).mpr hi,map_one]
  let A : CubeMap 1 q.pole := ⟨q.map,q.boundary⟩
  let b := f.map.comp j
  let a := cubeMap (k.comp d) A
  have ha : cubeClass a = cubeClass (GenLoop.const : CubeMap 1 (b q.pole)) := by
    change cubeClass (cubeMap (k.comp d) A) = 1
    rw [← higherInducedFormula 0 _ _ _ _ (k.comp d) A]
    apply (higherPiOneEquiv _).injective
    rw [higherPiOneNaturality,map_one,kill]
  obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp ha
  have hb := sphere_null_of_cube_null q b a (fun _ => rfl) H
  obtain ⟨g,hg⟩ := sphere_filling_of_nullhomotopic q.pole b hb
  exact ⟨g.comp ⟨cellularDiskHomeomorph _,(cellularDiskHomeomorph _).continuous⟩,hg⟩

open private edgeDiskPoint_boundary from MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GraphFundamentalGroup

theorem graphSurjects [CWStructure X] (r : OneSkeleton X) :
    Function.Surjective
      (⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩ : PointedMap (OneSkeleton X) X r r.val).induced := by
  intro a
  obtain ⟨p,rfl⟩ := loopClass_surjective a
  let f : C(Disk 1,X) := ⟨p ∘ edgeDiskParameter,p.continuous.comp edgeDiskParameter_continuous⟩
  have hf (s : I) : f (edgeDiskPoint s) = p s := congrArg p (edgeDiskParameter_point s)
  have h0 := (hf 0).trans p.source
  have h1 := (hf 1).trans p.target
  obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton 1 1 le_rfl f (by
    intro z
    rw [skeletonIndexing 1]
    rcases diskOne_boundary_cases z with h|h
    · rw [h,h0]; exact r.property
    · rw [h,h1]; exact r.property)
  rw [skeletonIndexing 1] at hg
  have e0 : edgeDiskPoint 0 ∈ Set.range (boundaryInclusion 1) :=
    ⟨⟨_,edgeDiskPoint_boundary false⟩,rfl⟩
  have e1 : edgeDiskPoint 1 ∈ Set.range (boundaryInclusion 1) :=
    ⟨⟨_,edgeDiskPoint_boundary true⟩,rfl⟩
  have hc : Continuous edgeDiskPoint := by
    have hq : Topology.IsQuotientMap edgeDiskParameter :=
      .of_surjective_continuous (Function.RightInverse.surjective edgeDiskParameter_point)
        edgeDiskParameter_continuous
    exact hq.continuous_iff.mpr (continuous_id.congr fun z => (edgeDiskPoint_parameter z).symm)
  let q : Path r r := {
    toFun t := ⟨g (edgeDiskPoint t),hg ⟨_,rfl⟩⟩
    continuous_toFun := (g.continuous.comp hc).subtype_mk _
    source' := Subtype.ext ((H.fst_eq_snd e0).symm.trans h0)
    target' := Subtype.ext ((H.fst_eq_snd e1).symm.trans h1) }
  refine ⟨loopClass q,?_⟩
  rw [inducedFormula]
  symm
  apply congrArg ofClass
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun z := H (z.1,edgeDiskPoint z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))
    map_zero_left t := (H.apply_zero _).trans (hf t)
    map_one_left t := H.apply_one _
    prop' := ?_ }⟩
  intro t s hs
  rcases hs with hs|hs
  · subst s
    exact (H.eq_fst t e0).trans (hf 0)
  · have hs : s = 1 := hs
    subst s
    exact (H.eq_fst t e1).trans (hf 1)

theorem realize [CWStructure X] [ConnectedSpace X] [CWStructure Y] [ConnectedSpace Y]
    (hx : x ∈ skeleton X 0) (van : ∀ n : ℕ, Subsingleton (HigherPi (n + 2) Y y)) :
    Function.Surjective (PointedMap.induced : PointedMap X Y x y → (Pi1 X x →* Pi1 Y y)) := by
  intro φ
  let := oneSkeletonConnected (X := X)
  let := OneSkeletonGraph.cw (X := X)
  let := cw_pathConnectedSpace (X := OneSkeleton X)
  let r := vertexEquiv.symm (⟨x,(skeletonIndexing 0).le hx⟩ : GraphVertex X)
  let i : PointedMap (OneSkeleton X) X r.val x := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  obtain ⟨f,he⟩ := (graphCases oneSkeleton_isGraph r y).1 (φ.comp i.induced)
  choose G hG using fillTwo r.val f φ he
  obtain ⟨k,hk,_⟩ := exists_attachment_pasting 2 f.map G hG
  obtain ⟨F,hF⟩ := assemble van k
  have eq (z : OneSkeleton X) : F z.val = f.map z :=
    (hF (oldSkeletonInclusion X 2 z)).trans (hk z)
  let m : PointedMap X Y x y := ⟨F,(eq r.val).trans f.point⟩
  have hm : m.comp i = f := pointedMap_ext (ContinuousMap.ext eq)
  refine ⟨m,?_⟩
  apply MonoidHom.ext
  intro a
  have surj : Function.Surjective i.induced := graphSurjects r.val
  obtain ⟨b,rfl⟩ := surj a
  change (m.induced.comp i.induced) b = (φ.comp i.induced) b
  rw [← induced_comp,hm,he]

theorem classification : Spec.classification.{u,v} := by
  intro X Y _ _ _ _ _ _ x y hx _ van
  have hu := basedUnique hx van
  exact ⟨realize hx van,fun f g => ⟨basedHomotopy X Y x y f g,hu f g⟩,
    basedRepresentative hx,freeCriterion hx hu⟩

end JointTopology.Homotopy.C3_2
