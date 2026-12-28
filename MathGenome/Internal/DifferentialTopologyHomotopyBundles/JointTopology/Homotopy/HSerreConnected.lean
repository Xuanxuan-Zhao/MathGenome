import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreConnected
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFilteredNatural

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreLifts
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open JointTopology.LocalSystems hiding transport
open Top03Specs.LocalSystem (transport fiber)
open P202Specs.Topology
open P202Specs.Topology.SubgroupCover (mkClass basepoint prefixClasses)
open P202.Topology.SubgroupCoverConstruction
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open scoped TensorProduct
universe u v
namespace JointTopology.Homotopy.HSerreConnected
open HSerreH HAttachBoundary HSerreLifts HCover.Spec HCellularCover C3_7 C3_7.Natural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {B Y : TopCat.{u}} [CWStructure B] [CWStructure Y] [ConnectedSpace B] [ConnectedSpace Y]
  {x : B} {y : Y}

def vacant (B : TopCat.{u}) [CWStructure B] : Subcomplex B :=
  ⟨fun _ => ∅, fun _ _ h => h.elim⟩

lemma vacant_carrier (B : TopCat.{u}) [CWStructure B] : (vacant B).carrier = ∅ := by
  ext z
  simp [Subcomplex.carrier,vacant]

/-- Prepend the prefix lift and use uniqueness of lifts to read the endpoint class. -/
lemma endpoint_track {z w : B} (p : PathClass x z) (q : Path z w)
    {a b : Total x} (γ : Path a b) (ha : a = mkClass ⊥ p)
    (h : ∀ t, π x (γ t) = q t) :
    b = mkClass ⊥ (p.trans (.mk q)) := by
  obtain ⟨hl,_,hs⟩ := HCellCover.localConditions B
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
    let l : Path (basepoint (b := x) ⊥) a :=
      ⟨⟨prefixClasses ⊥ p,prefixClasses_continuous ⊥ hs p⟩,
        prefixClasses_zero ⊥ p,(prefixClasses_one ⊥ p).trans ha.symm⟩
    have hp := P202.Topology.covering_to_library (HCellCover.deckOrbit x).1
    have e := hp.eq_of_comp_eq (l.trans γ).continuous
      (prefixClasses_continuous ⊥ hs (p.trans q)) (by
        funext t
        change π x ((l.trans γ) t) = (p.trans q) t
        rw [Path.trans_apply,Path.trans_apply]
        split
        · rfl
        · exact h _) 0 ((l.trans γ).source.trans (prefixClasses_zero ⊥ (p.trans q)).symm)
    exact (l.trans γ).target.symm.trans ((congrFun e 1).trans (prefixClasses_one ⊥ _))

variable [CWStructure (Total x)] [CWStructure (Total y)]
lemma map_class (c : CellularMap B Y) (l : CellularMap (Total x) (Total y))
    (p : PathClass y (c.map x)) (hl : ∀ t, π y (l.map t) = c.map (π x t))
    (hp : l.map (mkClass ⊥ (.refl x)) = mkClass ⊥ p)
    {z : B} (a : PathClass x z) :
    l.map (mkClass ⊥ a) = mkClass ⊥ (p.trans (a.map c.map)) := by
  obtain ⟨hloc,hc,hs⟩ := HCellCover.localConditions B
  obtain ⟨_,sc,_⟩ := HCover.universalCover.{u,u} B hs x
  have hy := P202.Topology.covering_to_library (HCellCover.deckOrbit y).1
  have e := hy.eq_of_comp_eq l.map.continuous (continuous_pathMap c p)
    (funext hl) (mkClass ⊥ (.refl x)) (hp.trans (pathMap_base c p).symm)
  exact (congrFun e _).trans (pathMap_mk c p a)

variable
  (D : Lifted (vacant B) x) {η : ChainsByDim} {n : ℕ}

abbrev idx (a : Cell B n) : Index (vacant B) n := ⟨a, fun h => h.elim⟩
abbrev refCell (a : Cell B n) := D.label n (idx a,1)

omit [ConnectedSpace B] in
lemma ref_exists (a : Cell B n) :
    ∃ p : PathClass x (point a), center D (refCell D a) = mkClass ⊥ p := by
  obtain ⟨⟨z,p⟩,e⟩ := (HCover.identification x).2 (center D (refCell D a))
  have h : z = point a := (congrArg (π x) e).trans (D.projects n (idx a) 1 _)
  subst z
  exact ⟨p,e.symm⟩

def refPath (a : Cell B n) := (ref_exists D a).choose

lemma translate_center (a : Cell B n) (g : Pi1 B x) :
    center D (D.label n (idx a,g)) = mkClass ⊥ ((pathClass g).trans (refPath D a)) := by
  have h := D.act.transport n g (refCell D a) (HLayer.origin n)
  rw [D.deck,show D.act.perm n g (refCell D a) = D.label n (idx a,g) by
    unfold refCell
    rw [D.translate,mul_one]] at h
  change prepend g (center D (refCell D a)) = center D (D.label n (idx a,g)) at h
  rw [(ref_exists D a).choose_spec,HCover.prependClass] at h
  exact h.symm

structure Frame (D : Lifted (vacant B) x) (η : ChainsByDim) where
  basis : ∀ n, Module.Basis (Index D.sub n) ℤ (C D n)
  value : ∀ n i, basis n i = gen D η i
  deck : ∀ n i g h, leftC D.act g n (basis n (D.label n (i,h))) =
    basis n (D.label n (i,g*h))

omit [ConnectedSpace B] in
lemma frame_exists (hb : HSerreLifts.Spec.liftedBasis.{u}) (hη : ∀ p, HLayer.Fundamental p (η p)) :
    Nonempty (Frame D η) := by
  choose o ho using fun n => ((hb η hη).1 n).2
  obtain ⟨b,hb,hd,_⟩ := (HCellularCover.comparison D).2.2.2 o
  refine ⟨b,fun n i => ?_,hd⟩
  rw [hb,ho]
  rfl

variable {D} {L : integral.{max u v,u} B} (W : Model D L) (F : Frame D η)

/-- Express a center coefficient at the basepoint using the reference lift. -/
def insertCell (η : ChainsByDim) (n : ℕ) (a : Cell B n) : L.obj ⟨point a⟩ ⟶ W.cell.X n :=
  ModuleCat.ofHom ((W.t n).symm.toLinearMap.comp
    (((pairing L ((cellularRep D).X n)).flip (gen D η (refCell D a))).comp
      (transport L (refPath D a)).symm.toLinearMap))

lemma cin_label (n : ℕ) (a : Cell B n) (g : Pi1 B x) (m : fiber L x) :
    cin W n m (F.basis n (D.label n (idx a,g))) =
      insertCell W η n a (transport L (refPath D a) (transport L (pathClass g) m)) := by
  change (W.t n).symm (pureCell D L n m _) =
    (W.t n).symm (pureCell D L n ((transport L (refPath D a)).symm
      (transport L (refPath D a) (transport L (pathClass g) m))) (gen D η (refCell D a)))
  have hd := F.deck n (idx a) g 1
  rw [mul_one] at hd
  rw [LinearEquiv.symm_apply_apply,← hd,balance_eq,F.value]

include F in
lemma cin_above {a : Cell B n} {i : Index D.sub n} (hi : Above D i a)
    (p : PathClass x (point a)) (e : center D i = mkClass ⊥ p) (m : fiber L x) :
    cin W n m (gen D η i) = insertCell W η n a (transport L p m) := by
  obtain ⟨⟨j,g⟩,rfl⟩ := (D.label n).surjective i
  have ej : j = idx a := perm_ext n j (idx a) fun z =>
    (D.projects n j g z).symm.trans (hi z)
  subst j
  have ep := HCover.class_injective (e.symm.trans (translate_center D a g))
  rw [ep,transT,LinearEquiv.trans_apply,← F.value]
  exact cin_label W F n a g m

section
variable (n : ℕ) {Z : ModuleCat.{max u v} ℤ} (f : ∀ a : Cell B n, L.obj ⟨point a⟩ ⟶ Z)

/-- On the lift labelled by g, transport around g before following the reference path. -/
def coord (i : Index D.sub n) : fiber L x →ₗ[ℤ] Z :=
  let j := (D.label n).symm i
  (f j.1.val).hom.comp ((transport L (pathClass j.2)).trans
    (transport L (refPath D j.1.val))).toLinearMap

def decode (m : fiber L x) : C D n →ₗ[ℤ] Z :=
  (Finsupp.linearCombination ℤ (fun i => coord (D := D) n f i m)).comp (F.basis n).repr.toLinearMap

def liftInt {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℤ A] [Module ℤ B] [Module ℤ C] (f : A →+ B →ₗ[ℤ] C) :
    A ⊗[ℤ] B →ₗ[ℤ] C :=
  BT.linear (TensorProduct.liftAddHom (R := ℤ) (LinearMap.toAddMonoidHom'.comp f) (by
    intro k m n
    let d := LinearMap.toAddMonoidHom'.comp f
    exact (congrArg (fun a => d a n) (int_smul_eq_zsmul (inferInstance : Module ℤ A) k m)).trans
      ((congrArg (fun e : B →+ C => e n) (map_zsmul d k m)).trans
        ((map_zsmul (d m) k n).symm.trans (congrArg (d m)
          (int_smul_eq_zsmul (inferInstance : Module ℤ B) k n).symm)))))

def bilinear : fiber L x ⊗[ℤ] C D n →ₗ[ℤ] Z :=
  liftInt (AddMonoidHom.mk' (decode F n f) (by
    intro m k
    apply (F.basis n).ext
    intro i
    simp only [decode, LinearMap.add_apply, LinearMap.comp_apply,LinearEquiv.coe_coe,Module.Basis.repr_self,Finsupp.linearCombination_single,one_smul, map_add]))

lemma decode_label (i : Index (vacant B) n) (g : Pi1 B x) (m : fiber L x) :
    decode F n f m (F.basis n (D.label n (i,g))) =
    f i.val (transport L (refPath D i.val) (transport L (pathClass g) m)) := by
  unfold decode
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Module.Basis.repr_self,Finsupp.linearCombination_single,one_smul]
  unfold coord
  rw [Equiv.symm_apply_apply]
  rfl

lemma decode_balance (g : Pi1 B x) (m : fiber L x) (c : C D n) :
    decode F n f m (leftC D.act g n c) =
    decode F n f (transport L (pathClass g) m) c := by
  suffices h : (decode F n f m).comp (leftC D.act g n).hom =
      decode F n f (transport L (pathClass g) m) from by exact DFunLike.congr_fun h c
  apply (F.basis n).ext
  intro k
  obtain ⟨⟨i,h⟩,rfl⟩ := (D.label n).surjective k
  simp only [LinearMap.comp_apply]
  change decode F n f m (leftC D.act g n _) = _
  rw [F.deck,decode_label,decode_label,show pathClass (g*h) =
    (pathClass g).trans (pathClass h) from rfl,transT]
  rfl

/-- The deck relation is killed by the coordinate map, so it descends to balanced tensors. -/
def descendQ : T D L n →ₗ[ℤ] Z := by
  let t := (bilinear F n f)
  have h : balance D L n ≤ LinearMap.ker t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,m,c,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    exact decode_balance F n f g m c
  exact (balance D L n).liftQ t h

def descendCell : W.cell.X n ⟶ Z :=
  ModuleCat.ofHom ((descendQ F n f).comp (W.t n).toLinearMap)

lemma descend_label (a : Cell B n) (g : Pi1 B x) (m : fiber L x) :
    descendCell W F n f (cin W n m (F.basis n (D.label n (idx a,g)))) =
    f a (transport L (refPath D a) (transport L (pathClass g) m)) := by
  have h : W.t n (cin W n m (F.basis n (D.label n (idx a,g)))) =
      pureCell D L n m (F.basis n (D.label n (idx a,g))) := (W.t n).apply_symm_apply _
  change descendQ F n f (W.t n (cin W n m (F.basis n (D.label n (idx a,g))))) = _
  rw [h]
  exact decode_label F n f (idx a) g m

lemma descend_insert (a : Cell B n) :
    insertCell W η n a ≫ descendCell W F n f = f a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨m,rfl⟩ := (transport L (refPath D a)).surjective z
  obtain ⟨v,rfl⟩ := (transport L (pathClass (1 : Pi1 B x))).surjective m
  have h := descend_label W F n f a 1 v
  rw [cin_label] at h
  exact h
end

include F in
lemma sum_iso (n : ℕ) : IsIso (Sigma.desc (insertCell W η n)) := by
  let V := fun a : Cell B n => L.obj ⟨point a⟩
  let f := Sigma.ι V
  refine ⟨descendCell W F n f,?_,?_⟩
  · apply Sigma.hom_ext
    intro a
    rw [← Category.assoc,Sigma.ι_comp_desc,Category.comp_id]
    exact descend_insert W F n f a
  · apply cin_ext W
    intro m c
    suffices h : ((descendCell W F n f ≫ Sigma.desc (insertCell W η n)).hom.comp
        (cin W n m)) = cin W n m from by exact DFunLike.congr_fun h c
    apply (F.basis n).ext
    intro k
    obtain ⟨⟨i,g⟩,rfl⟩ := (D.label n).surjective k
    change Sigma.desc (insertCell W η n)
      (descendCell W F n f (cin W n m (F.basis n (D.label n (idx i.val,g))))) = _
    rw [descend_label,cin_label]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (Sigma.ι_comp_desc (insertCell W η n) i.val)) _

include F in
lemma signed_d (hb : HSerreLifts.Spec.liftedBoundary.{u}) (hη : ∀ p, HLayer.Fundamental p (η p))
    {p k : ℕ} {a : Cell B (p+1)} (N : Normalization a k) (w : Fin k → ℤ)
    (hw : Signs N (η _) (fun _ => η p) w) (hl : Lifts N) (m : fiber L (point a)) :
    W.cell.d (p+1) p (insertCell W η _ a m) =
      ∑ i, w i • insertCell W η p (N.c i) (along L (route N i) m) := by
  obtain ⟨d,hd,e⟩ := hb η hη D (vacant_carrier B) N w hw hl (refCell D a)
    (D.projects _ (idx a) 1)
  let z := (transport L (refPath D a)).symm m
  have E : W.cell.d (p+1) p (insertCell W η _ a m) =
      cin W p z (CellChains.boundary D.sub ℤ ℤ p (gen D η (refCell D a))) :=
    (W.t p).injective ((W.dt p z _).trans ((W.t p).apply_symm_apply _).symm)
  rw [E,e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hi,γ,hγ⟩ := hd i
  have t := endpoint_track (refPath D a) (route N i) γ (ref_exists D a).choose_spec hγ
  rw [map_zsmul,cin_above W F hi _ t,transT,
    LinearEquiv.trans_apply]
  unfold z
  rw [LinearEquiv.apply_symm_apply]
  rfl

open JointTopology.LocalHomology HFilteredNatural
open P202Specs.RelativeSingularChains (Pair)
variable {K : integral.{max u v,u} Y} (r : Rules.{u,v})

def adjust {A : Set B} (h : A = ∅) (n : ℕ) {Z : ModuleCat.{max u v} ℤ}
    (i : Z ≅ (chains r (⟨B,A⟩ : Pair) L).homology n) :
    Z ≅ (chains r (emptyPair B) L).homology n := by
  subst A
  exact i

omit [CWStructure B] [CWStructure Y] [ConnectedSpace B] [ConnectedSpace Y] in
lemma adjust_push {A : Set B} {E : Set Y} (h : A = ∅) (k : E = ∅)
    (n : ℕ) {Z Z' : ModuleCat.{max u v} ℤ}
    (i : Z ≅ (chains r (⟨B,A⟩ : Pair) L).homology n)
    (j : Z' ≅ (chains r (⟨Y,E⟩ : Pair) K).homology n)
    (b : C(B,Y)) (hb : Set.MapsTo b A E) (α : L ⟶ pullback (TopCat.ofHom b) K) :
    pushH r n i j ⟨TopCat.ofHom b,hb⟩ α =
    pushH r n (adjust r h n i) (adjust r k n j) (baseMap (B := B) (Y := Y) b) α := by
  subst A E
  rfl

def signed (I : Chart r W) (hb : HSerreLifts.Spec.liftedBoundary.{u})
    (hη : ∀ p, HLayer.Fundamental p (η p)) : SignedModel r η B L where
  W := W.cell
  ι := insertCell W η
  coproduct := sum_iso W F
  iso n := adjust r (vacant_carrier B) n (HFilteredNatural.forward r W I n)
  boundary := signed_d W F hb hη

variable {E : Lifted (vacant Y) y} (U : Model E K) (G : Frame E η)

omit [ConnectedSpace B] [ConnectedSpace Y] [CWStructure (Total x)] [CWStructure (Total y)] in
lemma coeff_track (c : CellularMap B Y) (β : L ⟶ pullback (TopCat.ofHom c.map) K)
    (p : PathClass y (c.map x)) {z : B} (a : PathClass x z) (m : fiber L z)
    {w : Y} (q : Path (c.map z) w) :
    transport K ((p.trans (a.map c.map)).trans (.mk q))
      ((transport K p).symm (β.app ⟨x⟩ ((transport L a).symm m))) =
    along K q (β.app ⟨z⟩ m) := by
  have e := Top03.LocalSystem.hom_naturality β a ((transport L a).symm m)
  change β.app ⟨z⟩ (transport L a ((transport L a).symm m)) =
    transport K (a.map c.map) (β.app ⟨x⟩ ((transport L a).symm m)) at e
  rw [LinearEquiv.apply_symm_apply] at e
  rw [transT,transT,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,← e]
  rfl

include G in
lemma signed_push (hu : HSerreLifts.Spec.liftedPush.{u}) (hη : ∀ p, HLayer.Fundamental p (η p))
    (c : CellularMap B Y) (β : L ⟶ pullback (TopCat.ofHom c.map) K)
    (l : CellularMap (Total x) (Total y)) (hl : Set.MapsTo l.map D.sub.carrier E.sub.carrier)
    (p : PathClass y (c.map x)) (hπ : ∀ t, π y (l.map t) = c.map (π x t))
    (hp : l.map (mkClass ⊥ (.refl x)) = mkClass ⊥ p)
    (g : W.cell ⟶ U.cell)
    (hg : ∀ n m z, U.t n (g.f n ((W.t n).symm (pureCell D L n m z))) =
      pureCell E K n ((transport K p).symm (β.app ⟨x⟩ m)) (layerPush D.sub E.sub l hl n z))
    {a : Cell B n} (A : HLayerMap.Disks c.map n a) (m : fiber L (point a)) :
    g.f n (insertCell W η n a m) =
      ∑ i, A.sign i • insertCell U η n (A.c i) (along K (HLayerMap.route A i) (β.app ⟨point a⟩ m)) := by
  obtain ⟨d,hd,e⟩ := hu η hη D E (vacant_carrier B) (vacant_carrier Y)
    c l hl hπ A (refCell D a) (D.projects _ (idx a) 1)
  let z := (transport L (refPath D a)).symm m
  let k := (transport K p).symm (β.app ⟨x⟩ z)
  have H : g.f n (insertCell W η n a m) =
      cin U n k (layerPush D.sub E.sub l hl n (gen D η (refCell D a))) :=
    (U.t n).injective ((hg n z _).trans ((U.t n).apply_symm_apply _).symm)
  rw [H,e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hi,γ,hγ⟩ := hd i
  have start := (congrArg l.map (ref_exists D a).choose_spec).trans
    (map_class c l p hπ hp (refPath D a))
  have t := endpoint_track _ (HLayerMap.route A i) γ start hγ
  rw [map_zsmul,cin_above U G hi _ t]
  unfold k z
  rw [coeff_track]

lemma compatible (I : Chart r W) (O : Chart r U)
    (hb : HSerreLifts.Spec.liftedBoundary.{u}) (hu : HSerreLifts.Spec.liftedPush.{u})
    (hη : ∀ p, HLayer.Fundamental p (η p))
    (b : C(B,Y)) (c : CellularMap B Y) (J : b.Homotopy c.map)
    (α : L ⟶ pullback (TopCat.ofHom b) K) :
    SignedMap (signed W F r I hb hη) (signed U G r O hb hη) b c J α := by
  have void : ∀ z, z ∈ (vacant B).carrier → False := by simp [vacant_carrier]
  let f : total (vacant B) ⟶ total (vacant Y) :=
    ⟨TopCat.ofHom b,fun z h => (void z h).elim⟩
  have hc : Set.MapsTo c.map (vacant B).carrier (vacant Y).carrier :=
    fun z h => (void z h).elim
  obtain ⟨l,hl,p,hπ,hp,hg,_⟩ := HFilteredNatural.agreement r W U I O f c hc J
    (fun _ z => (void _ z.property).elim)
  obtain ⟨g,hg,hh⟩ := hg α
  refine ⟨g,?_,fun n => (hh n).trans (adjust_push r (vacant_carrier B) (vacant_carrier Y)
    n _ _ b (fun z h => (void z h).elim) α)⟩
  let β := α ≫ (homotopyIso (f := TopCat.ofHom b) (g := TopCat.ofHom c.map) J K).hom
  intro n a A m
  exact signed_push W U G hu hη c β l hl p hπ hp g hg A m

/-- Keep the cover and comparison fixed while varying the maps between systems. -/
structure Choice (r : Rules.{u,v}) (η : ChainsByDim) (B : TopCat.{u}) [CWStructure B]
    (L : integral.{max u v,u} B) where
  x : B
  [cw : CWStructure (Total x)]
  D : Lifted (vacant B) x
  W : Model D L
  F : Frame D η
  I : Chart r W

lemma choices (ha : HSerreLifts.Spec.liftedBasis.{u})
    (hη : ∀ p, HLayer.Fundamental p (η p)) (B : TopCat.{u}) [CWStructure B]
    [ConnectedSpace B] (L : integral.{max u v,u} B) : Nonempty (Choice r η B L) := by
  let x : B := Classical.arbitrary B
  obtain ⟨⟨cw,⟨D⟩⟩,hw⟩ := C3_7.prove_comparison (vacant B) x L
  obtain ⟨W,_⟩ := hw D
  obtain ⟨I⟩ := HFilteredNatural.chart r W
  obtain ⟨F⟩ := frame_exists D ha hη
  exact ⟨⟨x,D,W,F,I⟩⟩

attribute [local instance] Choice.cw
theorem connectedModels_conditional (ha : HSerreLifts.Spec.liftedBasis.{u})
    (hb : HSerreLifts.Spec.liftedBoundary.{u}) (hu : HSerreLifts.Spec.liftedPush.{u}) :
    Spec.connectedModels.{u,v} := by
  intro r η hη
  let s (B : TopCat.{u}) [CWStructure B] [ConnectedSpace B] (L : integral.{max u v,u} B) :=
    Classical.choice (choices r ha hη B L)
  refine ⟨fun B _ _ L => signed (s B L).W (s B L).F r (s B L).I hb hη,?_⟩
  intro B Y _ _ _ _ L K b c J α
  exact compatible (s B L).W (s B L).F r (s Y K).W (s Y K).F
    (s B L).I (s Y K).I hb hu hη b c J α
end JointTopology.Homotopy.HSerreConnected

universe v8_closure_c0ee360cd6fac50f_u0 v8_closure_c0ee360cd6fac50f_u1
theorem _root_.«JointTopology».«Homotopy».«HSerreConnected».«connectedModels» : _root_.«JointTopology».«Homotopy».«HSerreConnected».«Spec».«connectedModels».{v8_closure_c0ee360cd6fac50f_u0, v8_closure_c0ee360cd6fac50f_u1} :=
  @_root_.«JointTopology».«Homotopy».«HSerreConnected».«connectedModels_conditional».{v8_closure_c0ee360cd6fac50f_u0, v8_closure_c0ee360cd6fac50f_u1} (@_root_.«JointTopology».«Homotopy».«HSerreLifts».«liftedBasis».{v8_closure_c0ee360cd6fac50f_u0}) (@_root_.«JointTopology».«Homotopy».«HSerreLifts».«liftedBoundary».{v8_closure_c0ee360cd6fac50f_u0}) (@_root_.«JointTopology».«Homotopy».«HSerreLifts».«liftedPush».{v8_closure_c0ee360cd6fac50f_u0})
