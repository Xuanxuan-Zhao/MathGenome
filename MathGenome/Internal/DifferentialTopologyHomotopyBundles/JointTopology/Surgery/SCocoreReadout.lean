import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCocoreReadout
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_5
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.TorusHomology
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
namespace JointTopology.Cocore
open CategoryTheory Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.Excision

lemma neighborhoodIso {P Q : Pair.{0}} (u : P ⟶ Q) (hu : IsEmbedding u.map)
    (he : ∀ x, u.map x ∈ Q.subspace ↔ x ∈ P.subspace)
    (hp : IsOpen P.subspace) (hq : IsOpen Q.subspace)
    (U : Set P.space) (ho : IsOpen U) (hi : IsOpen (u.map '' U))
    (hs : (u.map '' U)ᶜ ⊆ Q.subspace) (n : ℤ) : IsIso (pushH n u) := by
  have ht : Uᶜ ⊆ P.subspace := fun x hx => (he x).mp (hs (by
    rintro ⟨y,hy,e⟩
    exact hx (hu.injective e ▸ hy)))
  let D : Data := ⟨P,Uᶜ,ht,by rw [ho.isClosed_compl.closure_eq,hp.interior_eq]; exact ht⟩
  let R : Data := ⟨Q,(u.map '' U)ᶜ,hs,by rw [hi.isClosed_compl.closure_eq,hq.interior_eq]; exact hs⟩
  let m : Map D R := ⟨u,fun x hx h => hx (fun a => h ⟨x,a,rfl⟩)⟩
  have emb : IsEmbedding m.excised.map :=
    IsEmbedding.of_comp m.excised.map.hom.continuous
      (continuous_subtype_val : Continuous (Subtype.val : R.excised.space → Q.space))
      (hu.comp IsEmbedding.subtypeVal)
  have sur : Function.Surjective m.excised.map := by
    intro y
    obtain ⟨x,hx,e⟩ := not_not.mp (show ¬ y.val ∉ u.map '' U from y.property)
    exact ⟨⟨x,fun h => h hx⟩,Subtype.ext e⟩
  let e := (Equiv.ofBijective m.excised.map ⟨emb.injective,sur⟩).toHomeomorphOfIsInducing emb.isInducing
  let iso := P202.GoodPairQuotient.pairIsoOfHomeomorph D.excised R.excised e
    (fun x => (he x.val).symm)
  have eq : iso.hom = m.excised := PairMap.ext _ _ rfl
  let F := relativeHomologyFunctor ℤ ℤ n
  have : IsIso (F.map m.excised) := by rw [← eq]; infer_instance
  have : IsIso (F.map D.inclusion) := excisionIso D n
  have : IsIso (F.map R.inclusion) := excisionIso R n
  have : IsIso (F.map D.inclusion ≫ F.map m.pairMap) := by
    rw [← F.map_comp,m.square,F.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map D.inclusion) (F.map m.pairMap)

def center (k q : ℕ) : diskPair k ⟶ product k q where
  map := TopCat.ofHom ⟨fun x => axis k q (OneLayer.coord k x),
    (continuous_subtype_val.subtype_mk _).prodMk continuous_const⟩
  mapsTo := fun _ h => (intoLocal k).mapsTo h

lemma evaluate {Q T : Pair.{0}} {k q : ℕ} (r : Q ⟶ T) (u : product k q ⟶ T)
    [IsIso (pushH k u)] (c : diskPair k ⟶ Q) (z : H (diskPair k) k)
    (h : c ≫ r = center k q ≫ u) :
    (pushH k r ≫ inv (pushH k u) ≫ pushH k (normal k q)) (pushH k c z) =
      pushH k (intoLocal k) z := by
  let F := relativeHomologyFunctor ℤ ℤ (k : ℤ)
  change (F.map c ≫ F.map r ≫ inv (F.map u) ≫ F.map (normal k q)) z = _
  rw [← Category.assoc,← F.map_comp,h,F.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,
    ← F.map_comp]
  rfl

theorem readout : readoutType := by
  intro B E _ _ _ _ p hp d k q _ L M W Y F G f ms batch j hj I Q l hl i b Z T
  classical
  obtain ⟨hm,cover,_⟩ := LayerRetract.batchMotion batch
  let v (a : I × deckGroup p) := a.2.val ∘ l a.1
  have pv (a : I × deckGroup p) x : p (v a x) = j (a.1.val.2 x) :=
    (a.2.property _).trans (congrFun (hl a.1).2 x)
  have hs (m : I) := (LayerLift.copies hp
    (hj.comp (hm.2.1 m.val m.property).1.isEmbedding)).2 (l m) (hl m).1 (hl m).2
  have hb : IsClosedEmbedding b := (hs i.1).2.1 i.2
  have uniq (a : I × deckGroup p) x y (h : v a x = b y) : a = i := by
    have eq := hj.injective (((pv a x).symm.trans (congrArg p h)).trans (pv i y))
    have ea : a.1 = i.1 := by
      by_contra ne
      let : Std.Symm (fun a b : Mark L Y k q => Disjoint (range a.2) (range b.2)) :=
        ⟨fun _ _ hd => hd.symm⟩
      have hd := hm.2.2.forall a.1.property i.1.property (fun e => ne (Subtype.ext e))
      exact Set.disjoint_left.mp hd ⟨_,eq⟩ ⟨_,rfl⟩
    refine Prod.ext ea ?_
    have h' : a.2.val (l i.1 x) = b y := by rw [← ea]; exact h
    exact ((hs i.1).2.2.1 (b y) ⟨y,(pv i y).symm⟩).unique ⟨x,h'⟩ ⟨y,rfl⟩
  have wallTest (x : Handle k q) : p (b x) ∈ j '' range f ↔ ‖x.1.val‖ = 1 := by
    rw [show p (b x) = _ from pv i x, hj.injective.mem_set_image]
    constructor
    · rintro ⟨w,h⟩
      obtain ⟨z,_,rfl⟩ := (hm.2.1 i.1.val i.1.property).2 w x |>.mp h
      exact z.1.property
    · intro hx
      exact ⟨_,((hm.2.1 i.1.val i.1.property).2 _ x).mpr
        ⟨(⟨x.1.val,hx⟩,x.2),rfl,rfl⟩⟩
  let U := {x : Handle k q | ‖x.1.val‖ < 1}
  have ho : IsOpen U := isOpen_lt continuous_fst.subtype_val.norm continuous_const
  have op : IsOpen {y : Q.space | y.val ∈ b '' U} := by
    obtain ⟨S,hS,eS⟩ := hj.isInducing.isClosed_iff.mp hm.1.isClosed_range
    let R (m : I) (g : deckGroup p) := if (m,g) = i then ∅ else range (v (m,g))
    have cl (m : I) : IsClosed (⋃ g, R m g) := by
      have lf : LocallyFinite (R m) := (hs m).2.2.2.1.subset (by
        intro g
        unfold R
        split
        · exact empty_subset _
        · exact subset_rfl)
      apply lf.isClosed_iUnion
      intro g
      unfold R
      split
      · exact isClosed_empty
      · exact ((hs m).2.1 g).isClosed_range
    let : Finite I := ms.finite_toSet
    have cp := (P202.Topology.covering_to_library hp.1).continuous
    have hh := ((hS.preimage cp).union (isClosed_iUnion_of_finite cl)).isOpen_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : Q.space → E))
    suffices heq : {y : Q.space | y.val ∈ b '' U} = (Subtype.val : Q.space → E) ⁻¹' (p ⁻¹' S ∪ ⋃ m, ⋃ g, R m g)ᶜ by rw [heq]; exact hh
    ext y
    constructor
    · rintro ⟨x,hx,e⟩ (hy|hy)
      · apply (ne_of_lt (show ‖x.1.val‖ < 1 from hx))
        apply (wallTest x).mp
        refine ⟨i.1.val.2 x,?_,(pv i x).symm⟩
        rw [← eS]
        change j _ ∈ S
        rw [← pv i x,show v i x = y.val from e]
        exact hy
      · obtain ⟨m,hm'⟩ := mem_iUnion.mp hy
        obtain ⟨g,hg⟩ := mem_iUnion.mp hm'
        unfold R at hg
        split at hg
        · exact hg
        · rename_i ne
          obtain ⟨z,hz⟩ := hg
          exact ne (uniq (m,g) z x (hz.trans e.symm))
    · intro hy
      obtain ⟨w,hw⟩ := y.property
      have no : w ∉ range f := by
        intro h
        rw [← eS] at h
        apply hy
        exact Or.inl (show p y.val ∈ S from hw ▸ (show j w ∈ S from h))
      obtain ⟨m,hm',x,rfl⟩ := (cover w).resolve_left no
      let a : I := ⟨m,hm'⟩
      obtain ⟨g,hg,_⟩ := (hs a).2.2.1 y.val ⟨x,hw⟩
      have eg : (a,g) = i := by
        by_contra ne
        apply hy
        apply Or.inr
        exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨g,by unfold R; rw [ite_eq_right ne]; exact hg⟩⟩
      change y.val ∈ range (v (a,g)) at hg
      rw [eg] at hg
      obtain ⟨z,hz⟩ := hg
      refine ⟨z,lt_of_le_of_ne z.1.property (fun h => ?_),hz⟩
      obtain ⟨t,ht,et⟩ := (wallTest z).mpr h
      exact no (hj.injective ((et.trans (congrArg p hz)).trans hw.symm) ▸ ht)
  let r : Q ⟶ T := ⟨𝟙 _,by
    intro y hy
    change y.val ∉ Z
    rintro ⟨x,hx,e⟩
    have h := (wallTest x).mp (by rw [e]; exact hy)
    change x.1.val = 0 at hx
    simp [hx] at h⟩
  let u : product k q ⟶ T := ⟨TopCat.ofHom
    ⟨fun x => ⟨b x,⟨_,(pv i x).symm⟩⟩,hb.continuous.subtype_mk _⟩,by
      intro x hx
      change b x ∉ Z
      rintro ⟨y,hy,h⟩
      exact hx (hb.injective h ▸ hy)⟩
  have eu : IsEmbedding u.map := IsEmbedding.of_comp u.map.hom.continuous
    (continuous_subtype_val : Continuous (Subtype.val : T.space → E)) hb.isEmbedding
  have iso : IsIso (pushH k u) := by
    apply neighborhoodIso u eu _ _ _ U ho
    · have eq : u.map '' U = {y : Q.space | y.val ∈ b '' U} := by
        ext y
        exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,congrArg Subtype.val e⟩,
          fun ⟨x,hx,e⟩ => ⟨x,hx,Subtype.ext e⟩⟩
      rw [eq]
      exact op
    · intro y hy
      change y.val ∉ Z
      rintro ⟨x,hx,e⟩
      change x.1.val = 0 at hx
      exact hy ⟨x,by change ‖x.1.val‖ < 1; rw [hx,norm_zero]; exact zero_lt_one,Subtype.ext e⟩
    · exact fun x => ⟨fun h e => h ⟨x,e,rfl⟩,fun h => u.mapsTo h⟩
    · exact isOpen_ne_fun continuous_fst.subtype_val continuous_const
    · exact (hb.isClosedMap _ (isClosed_eq continuous_fst.subtype_val continuous_const)).isOpen_compl.preimage
        continuous_subtype_val
  refine ⟨op,r,u,rfl,fun _ => rfl,iso,?_⟩
  intro read a c hc z
  constructor
  · intro ha; subst a
    apply evaluate
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact fun x => Subtype.ext (hc x)
  · intro ne
    have hz : pushH k (c ≫ r) = 0 := by
      apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
      intro x
      change (c.map x).val ∉ Z
      rintro ⟨y,_,e⟩
      exact ne (uniq a _ y ((hc x).symm.trans e.symm))
    change (pushH k c ≫ pushH k r ≫ inv (pushH k u) ≫ pushH k (normal k q)) z = 0
    unfold pushH at hz ⊢
    rw [← Category.assoc,← Functor.map_comp,hz,Limits.zero_comp]
    rfl

open private JointTopology.LayerRetract.collar JointTopology.LayerRetract.paste from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

private lemma collapse {d : ℕ} {M : Closed.{0} d} {X Y : Body (d+1)}
    {F : Face X M} {G : Face Y M} {s} (ex : Extension F G s)
    (hc : IsClosedEmbedding s) :
    ∃ H, CoreData.Strong (range s) H ∧ (∀ m, H (1,G.map m) = s (F.map m)) ∧
      ∀ m h u, H (u,level ex m h) = level ex m (h * unitInterval.symm u) := by
  cases ex with
  | skip =>
    exact ⟨Prod.snd,⟨continuous_snd,fun _ => rfl,fun x => ⟨x,rfl⟩,fun _ _ _ => rfl⟩,fun _ => rfl,fun _ _ _ => rfl⟩
  | strip G t foot top =>
    let := Y.smooth.topologicalManifold.hausdorff
    let := M.closed.1
    have cover (y : Y.X) : y ∈ range t.strip ∪ range t.old := by rw [t.cover]; trivial
    have hq : IsQuotientMap (Sum.elim t.old t.strip) := by
      refine (hc.isClosedMap.sumElim t.stripEmb.continuous.isClosedMap).isQuotientMap
        (hc.continuous.sumElim t.stripEmb.continuous) ?_
      intro y
      rcases cover y with ⟨z,rfl⟩ | ⟨x,rfl⟩
      · exact ⟨.inr z,rfl⟩
      · exact ⟨.inl x,rfl⟩
    let slide := fun z : unitInterval × (M.X × unitInterval) =>
      t.strip (z.2.1,z.2.2 * unitInterval.symm z.1)
    have cs : Continuous slide := t.stripEmb.continuous.comp
      (continuous_snd.fst.prodMk (continuous_snd.snd.mul
        (unitInterval.symmHomeomorph.continuous.comp continuous_fst)))
    obtain ⟨H,h,fix,move⟩ := JointTopology.LayerRetract.paste hc.injective t.stripEmb.injective hq
      (hc.continuous.comp (continuous_snd : Continuous (Prod.snd : unitInterval × X.X → X.X)))
      cs (by
        rintro u x ⟨a,r⟩ e
        have er : r = 0 := (t.meet _).mp ⟨x,e⟩
        subst r
        simpa [slide] using e)
    have endpt (a r) : H (1,t.strip (a,r)) = t.old (F.map a) := by
      rw [move]
      simp [slide,t.bottom,foot]
    refine ⟨H,⟨h,?_,?_,?_⟩,fun m => by rw [← top]; exact endpt m 1,
      fun m r u => move u (m,r)⟩
    · intro y
      rcases cover y with ⟨z,rfl⟩ | ⟨x,rfl⟩
      · rw [move]; simp [slide]
      · exact fix 0 x
    · intro y
      rcases cover y with ⟨⟨a,r⟩,rfl⟩ | ⟨x,rfl⟩
      · exact ⟨_,(endpt a r).symm⟩
      · exact ⟨_,(fix 1 x).symm⟩
    · rintro u _ ⟨x,rfl⟩
      exact fix u x

theorem verticalCollar : verticalCollarType := by
  intro B E _ _ p hp d M X Y F G s ex hc j hj D
  have hs := (JointTopology.LayerRetract.collar ex hc).1
  obtain ⟨H,hH,top,vertical⟩ := collapse ex hs
  obtain ⟨r,K,_,hr,hK,eq,_⟩ := LayerLift.motion hp hj hH
  refine ⟨hj.comp hs.isEmbedding,K,hK,?_,?_⟩
  · intro m x hx
    rw [← hr,eq,hj.injective ((hr x).trans hx),top]
  · intro m h x hx u
    rw [← hr,eq,hj.injective ((hr x).trans hx),vertical]

theorem collar : collarType := by
  intro B E _ _ p hp d M X Y F G s ex hc j hj D
  obtain ⟨emb,K,hK,top,_⟩ := verticalCollar hp ex hc hj
  exact ⟨emb,K,hK,top⟩

end JointTopology.Cocore
