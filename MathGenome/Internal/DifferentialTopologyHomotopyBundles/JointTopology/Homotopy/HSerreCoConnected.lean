import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFilteredNatural

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCoBasis
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCoBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCoPush
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems hiding transport
open Top03Specs.LocalSystem (transport fiber)
open JointTopology.LocalHomology JointTopology.Compare JointTopology.CellQuotients
open JointTopology.CellChains (total)
namespace JointTopology.Homotopy.HSerreCoConnected
open HSerreCoBasis HAttachBoundary HCover.Spec HCellularCover HFilteredNatural
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def nilSub (X : TopCat.{u}) [CWStructure X] : Subcomplex X where
  cells _ := ∅
  contains_closures _ _ h := False.elim h

private theorem nil_eq (X : TopCat.{u}) [CWStructure X] : (nilSub X).carrier = ∅ := by
  ext x
  simp [Subcomplex.carrier, nilSub]

variable {r : pairsType.{0,v,u}} {η : Generators}
  {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y]
  {L : integral.{v,u} X} {K : integral.{v,u} Y}

private structure Data (r : pairsType.{0,v,u}) (η : Generators)
    (X : TopCat.{u}) [CWStructure X] (L : integral.{v,u} X) where
  x : X
  cw : CWStructure (Total x)
  D : @Lifted X _ _ (nilSub X) x cw
  B : @LiftBasis X _ _ (nilSub X) x cw η D
  W : @C3_7.Model X _ _ (nilSub X) x cw D L
  I : @Chart X _ _ (nilSub X) x cw D L r W
  ev : ∀ p, W.dual.X p ≃+ Values L p
  read : ∀ p z (i : Index (nilSub X) p) g, ev p z i.val =
    transport L (centerPath D p i g) ((W.h p z).val (B.b p (D.label p (i,g))))

attribute [local instance] Data.cw

private theorem existsData (hb : HSerreCoBasis.Expected.basis.{u})
    (he : HSerreCoBasis.Expected.coordinates.{u,v})
    (r : pairsType.{0,v,u}) (η : Generators) (hη : ∀ n, HLayer.Fundamental n (η n))
    (X : TopCat.{u}) [CWStructure X] [ConnectedSpace X] (L : integral.{v,u} X) :
    Nonempty (Data r η X L) := by
  let x : X := Classical.arbitrary X
  obtain ⟨⟨cw,⟨D⟩⟩,hm⟩ := C3_7.prove_comparison (nilSub X) x L
  obtain ⟨W,_⟩ := hm D
  obtain ⟨I⟩ := chart r W
  obtain ⟨B⟩ := hb η D hη
  choose e h using fun p => (he B (nil_eq X) L p).2
  exact ⟨x,cw,D,B,W,I,fun p => (W.h p).toAddEquiv.trans (e p),
    fun p z i g => (h p).1 (W.h p z) i g⟩

omit [CWStructure X] in
private def changePair (r : pairsType.{0,v,u}) (L : integral.{v,u} X)
    {S : Set X} (h : S = ∅) (n : ℕ) :
    (cochains r (⟨X,S⟩ : Pair) L).homology n ≅ (cochains r (absolute X) L).homology n :=
  h ▸ Iso.refl _

private def comparison (A : Data r η X L) (n : ℕ) :=
  (backward r A.W A.I n).symm ≪≫ changePair (X := X) r L (nil_eq X) n

private theorem cancelRoute {Z : Type u} [TopologicalSpace Z] (M : integral.{v,u} Z)
    {x y z : Z} (p : PathClass x y) (q : Path y z) (a : fiber M x) :
    reversePath M q (transport M (p.trans (.mk q)) a) = transport M p a := by
  have ht : transport M (p.trans (.mk q)) = (transport M p).trans (transport M (.mk q)) := Top03.LocalSystem.transport_trans M p _
  rw [ht]
  exact (transport M (.mk q)).symm_apply_apply (transport M p a)

private def cellular [ConnectedSpace X] (hd : HSerreCoBoundary.Expected.formula.{u})
    (A : Data r η X L) : Cellular r η X L where
  C := A.W.dual
  ev := A.ev
  iso n := (comparison A n).toLinearEquiv.toAddEquiv
  incidence := by
    intro p n c N w sg lt z
    let a : Index (nilSub X) (p+1) := ⟨c,fun h => h⟩
    obtain ⟨h,k,e,t⟩ := hd A.B (nil_eq X) p a 1 N w sg lt
    change A.ev (p+1) _ a.val = _
    rw [A.read _ _ a 1,A.W.dh,t,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul,map_zsmul]
    congr 1
    rw [A.read p z ⟨N.c i,h i⟩ (k i),e i]
    exact (cancelRoute L (centerPath A.D (p+1) a 1) (route N i) _).symm

omit [CWStructure X] [CWStructure Y] in
private theorem change_natural (r : pairsType.{0,v,u}) {S : Set X} {T : Set Y}
    (h : S = ∅) (k : T = ∅) (f : X ⟶ Y) (hf : Set.MapsTo f S T)
    (β : pullback f K ⟶ L) (n : ℕ) :
    homologyMap (contra r (⟨f,hf⟩ : (⟨X,S⟩ : Pair) ⟶ (⟨Y,T⟩ : Pair)) β) n ≫
        (changePair (X := X) r L h n).hom =
      (changePair (X := Y) r K k n).hom ≫ homologyMap (contra r (arrow f) β) n := by
  subst S T
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id,Category.id_comp]
  rfl

omit [CWStructure X] [CWStructure Y] in
private theorem pushTerm (b : C(X,Y)) (θ : pullback (TopCat.ofHom b) K ⟶ L)
    {x z : X} {y t : Y} (p : PathClass y (b x)) (a : PathClass x z)
    (q : Path (b z) t) (m : fiber K y) :
    transport L a (θ.app ⟨x⟩ (transport K p m)) =
      θ.app ⟨z⟩ (reversePath K q
        (transport K ((p.trans (a.map b)).trans (.mk q)) m)) := by
  rw [cancelRoute K (p.trans (a.map b)) q]
  have ht : transport K (p.trans (a.map b)) = (transport K p).trans (transport K (a.map b)) :=
    Top03.LocalSystem.transport_trans K p _
  rw [ht]
  exact (Top03.LocalSystem.hom_naturality θ a (transport K p m)).symm

private theorem compare_map (A : Data r η X L) (B : Data r η Y K)
    (f : X ⟶ Y) (hf : Set.MapsTo f (nilSub X).carrier (nilSub Y).carrier)
    (β : pullback f K ⟶ L) (F : B.W.dual ⟶ A.W.dual) (n : ℕ)
    (h : homologyMap F n = pullH r n (backward r A.W A.I n) (backward r B.W B.I n)
      (⟨f,hf⟩ : total (nilSub X) ⟶ total (nilSub Y)) β) :
    homologyMap F n ≫ (comparison A n).hom =
      (comparison B n).hom ≫ homologyMap (contra r (arrow f) β) n := by
  rw [h]
  simp only [pullH,comparison,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  exact congrArg (fun m => (backward r B.W B.I n).inv ≫ m)
    (change_natural (nil_eq X) (nil_eq Y) f hf β n (r := r))

private theorem maps [ConnectedSpace X] [ConnectedSpace Y]
    (hd : HSerreCoBoundary.Expected.formula.{u}) (hp : HSerreCoPush.Expected.formula.{u})
    (A : Data r η X L) (B : Data r η Y K) :
    (cellular hd A).maps (cellular hd B) := by
  intro f b J β
  have hf : Set.MapsTo f (nilSub X).carrier (nilSub Y).carrier := by
    rw [nil_eq]; exact Set.mapsTo_empty _ _
  have hb : Set.MapsTo b.map (nilSub X).carrier (nilSub Y).carrier := by
    rw [nil_eq]; exact Set.mapsTo_empty _ _
  have hj : ∀ t (z : (nilSub X).carrier), J (t,z.val) ∈ (nilSub Y).carrier := by
    intro t z
    exact False.elim (show z.val ∈ (∅ : Set X) from nil_eq X ▸ z.property)
  obtain ⟨l,hl,p,over,base,_,pull⟩ := agreement r A.W B.W A.I B.I
    (⟨f,hf⟩ : total (nilSub X) ⟶ total (nilSub Y)) b hb J hj
  obtain ⟨F,eval,hom⟩ := pull β
  refine ⟨F,?_,?_⟩
  · intro n z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (compare_map A B f hf β F n (hom n))) z
  intro n c d z
  let a : Index (nilSub X) n := ⟨c,fun h => h⟩
  obtain ⟨q,h,k,eq,_,paths,formula⟩ := hp A.B B.B (nil_eq X) (nil_eq Y)
    b l over hl n a 1 d
  have eqp : q = p := HCover.class_injective (eq.trans base)
  subst q
  let θ : pullback (TopCat.ofHom b.map) K ⟶ L :=
    (homotopyIso (f := f) (g := TopCat.ofHom b.map) J K).inv ≫ β
  change A.ev n (F.f n z) a.val = θ.app ⟨center n c⟩
    (∑ i, d.sign i • reversePath K (HLayerMap.route d i) (B.ev n z (d.c i)))
  rw [A.read _ _ a 1,eval,formula,map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_zsmul]
  congr 1
  rw [B.read n z ⟨d.c i,h i⟩ (k i),paths i]
  exact pushTerm b.map θ p (centerPath A.D n a 1) (HLayerMap.route d i) _

theorem connected_conditional
    (hb : HSerreCoBasis.Expected.basis.{u})
    (he : HSerreCoBasis.Expected.coordinates.{u,v})
    (hd : HSerreCoBoundary.Expected.formula.{u})
    (hp : HSerreCoPush.Expected.formula.{u}) :
    Expected.connected.{u,v} := by
  intro r η hη
  let D := fun (X : TopCat.{u}) [CWStructure X] [ConnectedSpace X] (L : integral.{v,u} X) =>
    Classical.choice (existsData hb he r η hη X L)
  exact ⟨fun X _ _ L => cellular hd (D X L),
    fun X Y _ _ _ _ L K => maps hd hp (D X L) (D Y K)⟩

end JointTopology.Homotopy.HSerreCoConnected

universe v8_closure_c4f5168bcef43eeb_u0 v8_closure_c4f5168bcef43eeb_u1
theorem _root_.«JointTopology».«Homotopy».«HSerreCoConnected».«connected» : _root_.«JointTopology».«Homotopy».«HSerreCoConnected».«Expected».«connected».{v8_closure_c4f5168bcef43eeb_u0, v8_closure_c4f5168bcef43eeb_u1} :=
  @_root_.«JointTopology».«Homotopy».«HSerreCoConnected».«connected_conditional».{v8_closure_c4f5168bcef43eeb_u0, v8_closure_c4f5168bcef43eeb_u1} (@_root_.«JointTopology».«Homotopy».«HSerreCoBasis».«basis».{v8_closure_c4f5168bcef43eeb_u0}) (@_root_.«JointTopology».«Homotopy».«HSerreCoBasis».«coordinates».{v8_closure_c4f5168bcef43eeb_u0, v8_closure_c4f5168bcef43eeb_u1}) (@_root_.«JointTopology».«Homotopy».«HSerreCoBoundary».«formula».{v8_closure_c4f5168bcef43eeb_u0}) (@_root_.«JointTopology».«Homotopy».«HSerreCoPush».«formula».{v8_closure_c4f5168bcef43eeb_u0})
