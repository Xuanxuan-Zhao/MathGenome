import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Complement
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

noncomputable section
namespace IndexGeometry.TOP05.BundleGroup
open PlaneBundle Transport JointTopology Bundle BundleKSpec
open scoped Bundle Topology
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]
local notation "B" => PlaneBundle ℂ
set_option maxHeartbeats 1000000
open Assembly

lemma discreteLocal {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    (r : C(Z,ι)) {A : Type*} [TopologicalSpace A] (f : Z → A)
    (h : ∀ i, Continuous (fun z : Level r i => f z.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (continuousOn_iff_continuous_domRestrict.mpr
    (h (r z))).continuousAt (((isOpen_discrete ({r z} : Set ι)).preimage r.continuous).mem_nhds
      (show r z ∈ ({r z} : Set ι) from rfl))

lemma assemblyCont {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] (f : C(X,ι))
    (D : ∀ i, VBundle ℂ (Level f i)) (i : ι) (x : Z → Level f i) (hx : Continuous x)
    (v : ∀ z, (D i).E (x z)) :
    Continuous (fun z => (⟨x z,v z⟩ : (D i).Total)) ↔
    Continuous (fun z => (⟨(⟨(x z).val, by exact congrArg (fun j => (D j).rank) (x z).property⟩ :
      Base f D (D i).rank),
      coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt ℂ (D i).F
        (D i).E (x z) (v z))⟩ : ((assemble f D).part (D i).rank).Total)) := by
  let n := (D i).rank
  let y : Z → Base f D n := fun z => ⟨(x z).val,congrArg (fun j => (D j).rank) (x z).property⟩
  have hy : Continuous y := (continuous_subtype_val.comp hx).subtype_mk _
  let e := coordinates (D i) n rfl
  let l := fun z => VectorBundle.continuousLinearEquivAt ℂ (D i).F (D i).E (x z)
  let c := core f D n
  let a := fun z => (⟨y z,e (l z (v z))⟩ : TotalSpace (Fin n → ℂ) c.Fiber)
  change _ ↔ Continuous a
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro z
  rw [FiberBundle.continuousAt_totalSpace, FiberBundle.continuousAt_totalSpace,
    and_iff_right (hx.continuousAt), and_iff_right (hy.continuousAt)]
  let t := chart (D i) (x z)
  let g := fun w => (t ⟨x w,v w⟩).2
  have eq (w : Z) : c.indexAt (y w) = ⟨i,⟨x w,rfl⟩⟩ := by
    have aux (b : Level f i) :
        c.indexAt ⟨b.val,congrArg (fun j => (D j).rank) b.property⟩ = ⟨i,⟨b,rfl⟩⟩ := by
      obtain ⟨b,h⟩ := b
      subst i
      rfl
    exact aux _
  have he : (fun w => (trivializationAt (Fin n → ℂ) c.Fiber (y z) (a w)).2)
      =ᶠ[𝓝 z] fun w => e (g w) := by
    filter_upwards [hx.continuousAt (t.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt (D i).F (D i).E (x z)))] with w hw
    change x w ∈ t.baseSet at hw
    change c.coordChange (c.indexAt (y w)) (c.indexAt (y z)) (y w) (e (l w (v w))) = _
    rw [eq,eq]
    change transition f D n _ _ _ _ = _
    rw [same f D n _ _ _ (x w).property]
    change e (((chart (D i) (x w)).coordChangeL ℂ t (x w)) (e.symm (e (l w (v w))))) = _
    rw [e.symm_apply_apply, ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
      ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,hw⟩]
    change e (t.continuousLinearEquivAt ℂ _ hw ((l w).symm (l w (v w)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [continuousAt_congr he]
  exact ⟨fun h => e.continuous.continuousAt.comp h, fun h => by
    simpa only [Function.comp_def, e.symm_apply_apply] using
      (e.symm.continuous.continuousAt.comp (f := fun w => e (g w)) h)⟩

def join (E F : B X) (x : X) : (E.Fiber x × F.Fiber x) ≃ₗ[ℂ] (E.sum F).Fiber x :=
  (fiberEquiv (E.rank.prodMk F.rank) (fun j => (jointLeft E F j).sum (jointRight E F j)) x).toLinearEquiv

lemma joinCont (E F : B X) (x : Z → X) (hx : Continuous x)
    (a : ∀ z, E.Fiber (x z)) (b : ∀ z, F.Fiber (x z)) :
    Continuous (fun z => (E.sum F).point (x z) (join E F (x z) (a z,b z))) ↔
    Continuous (fun z => E.point (x z) (a z)) ∧ Continuous (fun z => F.point (x z) (b z)) := by
  let f := E.rank.prodMk F.rank
  let D := fun j => (jointLeft E F j).sum (jointRight E F j)
  let r := f.comp ⟨x,hx⟩
  have aux (i : ℕ × ℕ) :
      Continuous (fun z : Level r i => (E.sum F).point (x z.val)
        (join E F (x z.val) (a z.val,b z.val))) ↔
      Continuous (fun z : Level r i => E.point (x z.val) (a z.val)) ∧
      Continuous (fun z : Level r i => F.point (x z.val) (b z.val)) := by
    let y : Level r i → Level f i := fun z => ⟨x z.val,z.property⟩
    have cy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
    let l : Level f i → Level E.rank i.1 := fun p => ⟨p.val,congrArg Prod.fst p.property⟩
    let k : Level f i → Level F.rank i.2 := fun p => ⟨p.val,congrArg Prod.snd p.property⟩
    let v := fun (p : Level f i) (s : E.Fiber p.val) (t : F.Fiber p.val) =>
      (⟨p,(atLevel E _ (l p) s,atLevel F _ (k p) t)⟩ : (D i).Total)
    have eq (p : Level f i) (s : E.Fiber p.val) (t : F.Fiber p.val) :
        (E.sum F).point p.val (join E F p.val (s,t)) =
        ⟨(D i).rank,⟨⟨p.val,congrArg (fun j => (D j).rank) p.property⟩,
          coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt ℂ (D i).F
            (D i).E p (v p s t).2)⟩⟩ := by
      obtain ⟨p,h⟩ := p
      subst i
      rfl
    change Continuous (fun z : Level r i => (E.sum F).point (y z).val (join E F (y z).val (a z.val,b z.val))) ↔ _
    simp_rw [show ∀ z : Level r i, _ from fun z => eq (y z) (a z.val) (b z.val)]
    erw [← (Topology.IsEmbedding.sigmaMk («σ» := fun j => ((E.sum F).part j).Total)
      (i := (D i).rank)).isInducing.continuous_iff (f := fun z : Level r i =>
        (⟨⟨(y z).val,congrArg (fun j => (D j).rank) (y z).property⟩,
          coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt ℂ (D i).F
            (D i).E (y z) (v (y z) (a z.val) (b z.val)).2)⟩ : ((E.sum F).part (D i).rank).Total))]
    refine (assemblyCont f D i y cy (fun z => (v (y z) (a z.val) (b z.val)).2)).symm.trans ?_
    refine Iff.trans (FiberBundle.Prod.isInducing_diag (jointLeft E F i).F (jointLeft E F i).E
      (jointRight E F i).F (jointRight E F i).E).continuous_iff ?_
    rw [continuous_prodMk]
    apply and_congr
    · refine Iff.trans ?_ (level_cont E _ (l ∘ y) (fun z => a z.val)).symm
      exact ⟨fun h => (Pullback.continuous_lift (E.part i.1).F (E.part i.1).E l).comp h,
        fun h => (inducing_pullbackTotalSpaceEmbedding (E.part i.1).F (E.part i.1).E l
          ).continuous_iff.mpr (cy.prodMk h)⟩
    · refine Iff.trans ?_ (level_cont F _ (k ∘ y) (fun z => b z.val)).symm
      exact ⟨fun h => (Pullback.continuous_lift (F.part i.2).F (F.part i.2).E k).comp h,
        fun h => (inducing_pullbackTotalSpaceEmbedding (F.part i.2).F (F.part i.2).E k
          ).continuous_iff.mpr (cy.prodMk h)⟩
  constructor
  · intro h
    exact ⟨discreteLocal r _ fun i => ((aux i).mp (h.comp continuous_subtype_val)).1,
      discreteLocal r _ fun i => ((aux i).mp (h.comp continuous_subtype_val)).2⟩
  · rintro ⟨ha,hb⟩
    exact discreteLocal r _ fun i =>
      (aux i).mpr ⟨ha.comp continuous_subtype_val,hb.comp continuous_subtype_val⟩

def Good (E : B X) (x : Z → X) (a : ∀ z, E.Fiber (x z)) :=
  Continuous (fun z => E.point (x z) (a z))

lemma parts (E F : B X) (x : Z → X) (hx : Continuous x)
    (v : ∀ z, (E.sum F).Fiber (x z)) :
    Good (E.sum F) x v ↔
      Good E x (fun z => ((join E F (x z)).symm (v z)).1) ∧
      Good F x (fun z => ((join E F (x z)).symm (v z)).2) := by
  unfold Good
  rw [← joinCont E F x hx]
  simp

lemma trivialGood (n : ℕ) (x : Z → X) (hx : Continuous x) (v : Z → Fin n → ℂ) :
    Good (.trivial ℂ X n) x v ↔ Continuous v := by
  let y : Z → Level (trivial ℂ X n).rank n := fun z => ⟨x z,rfl⟩
  let e := Trivial.homeomorphProd (Level (trivial ℂ X n).rank n) (Fin n → ℂ)
  refine (level_cont (trivial ℂ X n) n y v).trans ?_
  exact ⟨fun h => (e.continuous.comp h).snd,
    fun h => e.symm.continuous.comp ((show Continuous y from hx.subtype_mk _).prodMk h)⟩

def isoOf {E F : B X} (e : ∀ x, E.Fiber x ≃ₗ[ℂ] F.Fiber x)
    (h : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
      ∀ a, Good E x a ↔ Good F x (fun z => e (x z) (a z))) : E.Iso F where
  hom := ⟨fun x => (e x).toLinearMap,
    (h E.proj (proj_cont E) E.vector).mp (taut E)⟩
  inv := ⟨fun x => (e x).symm.toLinearMap, by
    apply (h F.proj (proj_cont F) (fun p => (e (F.proj p)).symm (F.vector p))).mpr
    simp only [LinearEquiv.apply_symm_apply]
    exact taut F⟩
  left x := (e x).left_inv
  right x := (e x).right_inv

lemma isoGood {E F : B X} (e : E.Iso F) (x : Z → X) (a : ∀ z, E.Fiber (x z)) :
    Good E x a ↔ Good F x (fun z => fiberIso e (x z) (a z)) := by
  refine ⟨hom_cont e.hom x a, fun h => ?_⟩
  have hh := hom_cont e.inv x (fun z => e.hom.linear (x z) (a z)) h
  simp_rw [e.left] at hh
  exact hh

def isoTrans {E F G : B X} (e : E.Iso F) (d : F.Iso G) : E.Iso G :=
  isoOf (fun x => (fiberIso e x).trans (fiberIso d x))
    (fun x _ a => (isoGood e x a).trans (isoGood d x _))

def isoSymm {E F : B X} (e : E.Iso F) : F.Iso E :=
  ⟨e.inv,e.hom,e.right,e.left⟩

def isoRefl (E : B X) : E.Iso E := isoOf (fun _ => LinearEquiv.refl _ _) (fun _ _ _ => Iff.rfl)

def sumIso {E F G H : B X} (e : E.Iso G) (d : F.Iso H) : (E.sum F).Iso (G.sum H) :=
  isoOf (fun x => (join E F x).symm.trans
    (((fiberIso e x).prodCongr (fiberIso d x)).trans (join G H x))) (by
      intro T _ x hx a
      refine (parts E F x hx a).trans ?_
      exact ((isoGood e x _).and (isoGood d x _)).trans (joinCont G H x hx _ _).symm)

def commIso (E F : B X) : (E.sum F).Iso (F.sum E) :=
  isoOf (fun x => (join E F x).symm.trans
    ((LinearEquiv.prodComm ℂ _ _).trans (join F E x))) (by
      intro T _ x hx a
      exact (parts E F x hx a).trans (and_comm.trans (joinCont F E x hx _ _).symm))

def assocIso (E F G : B X) : ((E.sum F).sum G).Iso (E.sum (F.sum G)) :=
  isoOf (fun x => (join (E.sum F) G x).symm.trans
    ((((join E F x).symm.prodCongr (LinearEquiv.refl ℂ _))).trans
      ((LinearEquiv.prodAssoc ℂ _ _ _).trans
        (((LinearEquiv.refl ℂ _).prodCongr (join F G x)).trans (join E (F.sum G) x))))) (by
      intro T _ x hx a
      rw [parts _ _ x hx, parts E F x hx, and_assoc]
      simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply, LinearEquiv.prodAssoc_apply]
      unfold Good
      rw [joinCont _ _ x hx, joinCont _ _ x hx]
      rfl)

def unitIso (E : B X) : ((trivial ℂ X 0).sum E).Iso E :=
  isoOf (fun x => (join (.trivial ℂ X 0) E x).symm.trans
    { toFun := Prod.snd
      invFun := fun v => (0,v)
      left_inv := fun v => Prod.ext (funext fun i => Fin.elim0 i) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }) (by
        intro T _ x hx a
        erw [parts _ _ x hx,trivialGood _ x hx, and_iff_right]
        rfl
        exact continuous_pi (A := fun _ : Fin 0 => ℂ) fun i => Fin.elim0 i)

theorem completion : completionType.{u,v} := by
  intro X _ _ _
  refine ⟨BundleK.ofBundle_sum, fun e => BundleK.ofBundle_iso e, rfl, ?_⟩
  intro G _ f hi hs
  apply BundleK.universal f hi hs
  exact add_right_cancel ((hs _ (.trivial ℂ X 0)).symm.trans
    ((hi (unitIso (.trivial ℂ X 0))).trans (zero_add _).symm))

lemma pulled (E : B Y) (f : C(X,Y)) (x : Z → X) (hx : Continuous x)
    (a : ∀ z, E.Fiber (f (x z))) :
    Good (E.pullback f) x a ↔ Good E (fun z => f (x z)) a := by
  let H := E.pullback f
  let r := H.rank.comp ⟨x,hx⟩
  have aux (n : ℕ) : Good H (fun z : Level r n => x z.val) (fun z => a z.val) ↔
      Good E (fun z : Level r n => f (x z.val)) (fun z => a z.val) := by
    let y : Level r n → Level H.rank n := fun z => ⟨x z.val,z.property⟩
    have cy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
    let l : Level H.rank n → Level E.rank n := fun p => ⟨f p.val,p.property⟩
    refine (level_cont H n y _).trans (Iff.trans ?_ (level_cont E n (l ∘ y) _).symm)
    have eq (p : Level H.rank n) (v : E.Fiber (f p.val)) :
        atLevel H n p v = atLevel E n (l p) v := by
      rcases p with ⟨p,h⟩
      subst n
      rfl
    simp_rw [eq]
    exact ⟨fun h => (Pullback.continuous_lift (E.part n).F (E.part n).E l).comp h,
      fun h => (inducing_pullbackTotalSpaceEmbedding (E.part n).F (E.part n).E l
        ).continuous_iff.mpr (cy.prodMk h)⟩
  unfold Good
  exact ⟨fun h => local_rank r _ fun n => (aux n).mp (h.comp continuous_subtype_val),
    fun h => local_rank r _ fun n => (aux n).mpr (h.comp continuous_subtype_val)⟩

def pullSum (E F : B Y) (f : C(X,Y)) :
    ((E.sum F).pullback f).Iso ((E.pullback f).sum (F.pullback f)) :=
  isoOf (fun x => (join E F (f x)).symm.trans (join (E.pullback f) (F.pullback f) x)) (by
    intro T _ x hx a
    erw [pulled _ _ x hx, parts _ _ _ (f.continuous.comp hx)]
    exact ((pulled E f x hx _).symm.and (pulled F f x hx _).symm).trans
      (joinCont _ _ x hx _ _).symm)

theorem pull : pullType.{u,v} := by
  intro X _ _ _ Y _ _ _ f
  apply (@completion Y _ _ _).2.2.2 (fun E : B Y => ofBundle (E.pullback f))
  · intro E F e
    exact BundleK.ofBundle_iso (isoOf (fun x => fiberIso e (f x)) (by
      intro T _ x hx a
      erw [pulled E f x hx,pulled F f x hx]
      exact isoGood e _ _))
  · intro E F
    exact (BundleK.ofBundle_iso (pullSum E F f)).trans (BundleK.ofBundle_sum _ _)

theorem identity : identityType.{u} := by
  intro X _ _ _ E
  exact BundleK.ofBundle_iso (isoOf (E := E) (fun x => LinearEquiv.refl _ _)
    (fun x hx a => (pulled E (ContinuousMap.id X) x hx a).symm))

theorem composition : compositionType.{u,v,w} := by
  intro X _ _ _ Y _ _ _ Z _ _ _ f g p q hp hq E
  rw [AddMonoidHom.comp_apply,hq,hp]
  apply BundleK.ofBundle_iso
  exact isoOf (fun _ => LinearEquiv.refl _ _) (by
    intro T _ x hx a
    erw [pulled _ f x hx,pulled _ g _ (f.continuous.comp hx),pulled _ (g.comp f) x hx]
    rfl)


open unitInterval
lemma ends [CompactSpace X] [T2Space X] (E : B Y) (H : C(X × I,Y)) :
    ofBundle (E.pullback ⟨fun x => H (x,0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩)
    = ofBundle (E.pullback ⟨fun x => H (x,1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩) := by
  let V := E.pullback H
  let T := fun n => Classical.choice (moves V n)
  apply BundleK.ofBundle_iso
  apply isoOf (fun x => travel V T x 0 1)
  intro A _ x hx a
  erw [pulled _ _ x hx, pulled _ _ x hx]
  have c (s : I) : Continuous (fun z => (x z,s)) := hx.prodMk continuous_const
  refine (pulled E H _ (c 0) a).symm.trans (Iff.trans ?_ (pulled E H _ (c 1) _))
  refine ⟨travel_cont V T x _ _ a hx continuous_const continuous_const,fun h => ?_⟩
  have k := travel_cont V T x (fun _ => 1) (fun _ => 0)
    (fun z => travel V T (x z) 0 1 (a z)) hx continuous_const continuous_const h
  apply k.congr
  intro z
  erw [← travel_symm V T (x z) 0 1, LinearEquiv.symm_apply_apply]
theorem homotopy : homotopyType.{u,v} := by
  intro X _ _ _ Y _ _ _ f g p q h hp hq
  obtain ⟨H⟩ := h
  apply (pull f).unique hp
  intro E
  rw [hq]
  let L : C(X × I,Y) := ⟨fun z => H (z.2,z.1), H.continuous.comp continuous_swap⟩
  have e := ends E L
  rw [show (⟨fun x => L (x,0),_⟩ : C(X,Y)) = f from ContinuousMap.ext H.apply_zero,
      show (⟨fun x => L (x,1),_⟩ : C(X,Y)) = g from ContinuousMap.ext H.apply_one] at e
  exact e.symm

def isoSetoid (X : Type u) [TopologicalSpace X] : Setoid (B X) where
  r E F := Nonempty (E.Iso F)
  iseqv := ⟨fun E => ⟨isoRefl E⟩, fun h => h.map isoSymm,
    fun h k => h.elim fun e => k.map (isoTrans e)⟩

def Classes (X : Type u) [TopologicalSpace X] := Quotient (isoSetoid X)
def cl (E : B X) : Classes X := Quotient.mk _ E

instance : Add (Classes X) := ⟨Quotient.map₂ PlaneBundle.sum (by
  rintro _ _ ⟨e⟩ _ _ ⟨d⟩
  exact ⟨sumIso e d⟩)⟩
instance : Zero (Classes X) := ⟨cl (.trivial ℂ X 0)⟩

lemma clIso {E F : B X} (e : E.Iso F) : cl E = cl F := Quotient.sound ⟨e⟩

instance : AddCommMonoid (Classes X) where
  add_assoc := by
    rintro ⟨E⟩ ⟨F⟩ ⟨G⟩
    exact clIso (assocIso E F G)
  add_comm := by
    rintro ⟨E⟩ ⟨F⟩
    exact clIso (commIso E F)
  zero_add := by
    rintro ⟨E⟩
    exact clIso (unitIso E)
  add_zero := by
    rintro ⟨E⟩
    exact clIso (isoTrans (commIso E _) (unitIso E))
  nsmul := nsmulRec

lemma stabilize [T2Space X] [CompactSpace X] (E F : B X)
    (h : ofBundle E = ofBundle F) : ∃ D : B X, Nonempty ((E.sum D).Iso (F.sum D)) := by
  let j : Classes X →+ Algebra.GrothendieckAddGroup (Classes X) := Algebra.GrothendieckAddGroup.of
  obtain ⟨g,hg,_⟩ := (@completion X _ _ _).2.2.2 (fun A => j (cl A))
    (fun e => congrArg j (clIso e)) (fun A C => map_add j (cl A) (cl C))
  have eq := (hg E).symm.trans ((congrArg g h).trans (hg F))
  obtain ⟨⟨⟨D⟩,_⟩,hd⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Classes X))).eq_iff_exists.mp eq
  change cl D + cl E = cl D + cl F at hd
  rw [add_comm,add_comm (cl D)] at hd
  exact ⟨D,Quotient.exact (show cl (E.sum D) = cl (F.sum D) from hd)⟩

lemma equalityOfComplement (hc : complementType.{u}) : equalityType.{u} := by
  intro X _ _ _ E F A C
  constructor
  · intro h
    rw [sub_eq_sub_iff_add_eq_add] at h
    obtain ⟨D,⟨e⟩⟩ := stabilize (E.sum C) (A.sum F)
      ((BundleK.ofBundle_sum _ _).trans (h.trans (BundleK.ofBundle_sum _ _).symm))
    obtain ⟨L,r,⟨l⟩⟩ := hc D
    let t := fun V : B X => isoTrans (assocIso V D L) (sumIso (isoRefl V) l)
    exact ⟨r,⟨isoTrans (isoSymm (t _)) (isoTrans (sumIso e (isoRefl L)) (t _))⟩⟩
  · rintro ⟨r,hr⟩
    rw [← BundleK.mk_eq_sub, ← BundleK.mk_eq_sub]
    exact BundleK.stable_eq ⟨.trivial ℂ X r,hr⟩

lemma normalOfComplement (hc : complementType.{u}) : normalType.{u} := by
  intro X _ _ _ x
  obtain ⟨E,F,rfl⟩ := BundleK.exists_difference x
  obtain ⟨D,r,⟨e⟩⟩ := hc F
  refine ⟨E.sum D,r,?_⟩
  change BundleK.ofBundle E - BundleK.ofBundle F = BundleK.ofBundle (E.sum D) - BundleK.ofBundle (.trivial ℂ X r)
  erw [← BundleK.ofBundle_iso e,BundleK.ofBundle_sum,BundleK.ofBundle_sum,add_sub_add_right_eq_sub]
open Matrix Module
open scoped Matrix
open JointTopology.Bundles
abbrev Vec (n : ℕ) := Fin n → ℂ
variable {N n : ℕ}

structure Frame (S : X → Submodule ℂ (Vec N)) (x : X) (n : ℕ) where
  U : Set X
  op : IsOpen U
  mem : x ∈ U
  j : X → Vec n →L[ℂ] Vec N
  k : X → Vec N →L[ℂ] Vec n
  cj : ContinuousOn j U
  ck : ContinuousOn k U
  left : ∀ y ∈ U, ∀ v, k y (j y v) = v
  ran : ∀ y ∈ U, LinearMap.range (j y).toLinearMap = S y

lemma Frame.dim {S : X → Submodule ℂ (Vec N)} {x : X} (a : Frame S x n)
    {y : X} (h : y ∈ a.U) : finrank ℂ (S y) = n := by
  rw [← a.ran y h, LinearMap.finrank_range_of_inj
    (show Function.Injective (a.j y).toLinearMap from Function.LeftInverse.injective (a.left y h))]
  simp [Vec]

lemma Frame.right {S : X → Submodule ℂ (Vec N)} {x : X} (a : Frame S x n)
    {y : X} (h : y ∈ a.U) {v : Vec N} (hv : v ∈ S y) : a.j y (a.k y v) = v := by
  rw [← a.ran y h] at hv
  obtain ⟨w,rfl⟩ := hv
  exact congrArg (a.j y) (a.left y h w)

open scoped ComplexOrder
lemma frames (S : X → Submodule ℂ (Vec N))
    (hs : Projection.Subbundle (VBundle.trivial ℂ X N) S) (x : X) :
    Nonempty (Frame S x (finrank ℂ (S x))) := by
  obtain ⟨U,n,s,ho,hx,c,h⟩ := hs x
  let A := fun y => (Matrix.of fun i j => s j y i : Matrix (Fin N) (Fin n) ℂ)
  have ca : Continuous (fun y : U => A y.val) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp ((Trivial.homeomorphProd X (Vec N)).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (c j))).snd
  have inj (y : X) (hy : y ∈ U) : Function.Injective (A y).mulVec :=
    Matrix.mulVec_injective_iff.mpr (h y hy).1
  have gram (y : X) (hy : y ∈ U) : IsUnit ((A y)ᴴ * A y).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective ((A y)ᴴ * A y).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_conjTranspose_mul_self]
    exact LinearMap.ker_eq_bot.mpr (inj y hy)
  let L := fun y => ((A y)ᴴ * A y)⁻¹ * (A y)ᴴ
  have ci : Continuous (fun y : U => ((A y.val)ᴴ * A y.val)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    refine (continuousAt_matrix_inv ((A y.val)ᴴ * A y.val) ?_).comp
      (f := fun z : U => (A z.val)ᴴ * A z.val)
      (ca.matrix_conjTranspose.matrix_mul ca).continuousAt
    simp only [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram y.val y.property).ne_zero
  have a : Nonempty (Frame S x n) := by
    refine ⟨⟨U,ho,hx,fun y => (A y).mulVecLin.toContinuousLinearMap,
      fun y => (L y).mulVecLin.toContinuousLinearMap,?_,?_,?_,?_⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
      intro v
      exact ca.matrix_mulVec continuous_const
    · rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
      intro v
      exact (ci.matrix_mul ca.matrix_conjTranspose).matrix_mulVec continuous_const
    · intro y hy v
      change L y *ᵥ (A y *ᵥ v) = v
      rw [mulVec_mulVec,show L y * A y = 1 by
        unfold L; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gram y hy)],one_mulVec]
    · intro y hy
      change LinearMap.range (A y).mulVecLin = _
      rw [Matrix.range_mulVecLin]
      exact (h y hy).2
  obtain ⟨a⟩ := a
  rw [a.dim a.mem]
  exact ⟨a⟩

namespace KernelBundle
variable (S : X → Submodule ℂ (Vec N)) (r : C(X,ℕ))
  (a : ∀ n (x : Level r n), Frame S x.val n)

lemma Frame_mem {x : X} (t : Frame S x n) {y : X} (h : y ∈ t.U) (v : Vec n) :
    t.j y v ∈ S y := by
  rw [← t.ran y h]
  exact ⟨v,rfl⟩

def atlas (n : ℕ) : VectorBundleCore ℂ (Level r n) (Vec n) (Level r n) where
  baseSet x := Subtype.val ⁻¹' (a n x).U
  isOpen_baseSet x := (a n x).op.preimage continuous_subtype_val
  indexAt := id
  mem_baseSet_at x := (a n x).mem
  coordChange x y z := ((a n y).k z.val).comp ((a n x).j z.val)
  coordChange_self x z hz v := (a n x).left _ hz v
  coordChange_comp x y w z hz v := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [(a n y).right hz.1.2 (Frame_mem S (a n x) hz.1.1 v)]
  continuousOn_coordChange x y := by
    rw [continuousOn_iff_continuous_domRestrict,continuous_clm_apply]
    intro v
    exact ((a n y).ck.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun z => z.property.2)).clm_apply
      (((a n x).cj.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun z => z.property.1)).clm_apply continuous_const)

def bundle : B X where
  rank := r
  part n := {
    F := Vec n
    E := (atlas S r a n).Fiber
    addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Vec n))
    smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (Vec n)) }
  dimension n := by change finrank ℂ (Vec n) = n; simp [Vec]

def inc (x : X) : (bundle S r a).Fiber x →ₗ[ℂ] Vec N :=
  ((a (r x) ⟨x,rfl⟩).j x).toLinearMap

def ret (x : X) : Vec N →ₗ[ℂ] (bundle S r a).Fiber x :=
  ((a (r x) ⟨x,rfl⟩).k x).toLinearMap

lemma sectionCont (n : ℕ) (x : Z → Level r n) (hx : Continuous x)
    (v : Z → Vec n) :
    Continuous (fun z => (⟨x z,v z⟩ : ((bundle S r a).part n).Total)) ↔
    Continuous (fun z => (a n (x z)).j (x z).val (v z)) := by
  let g := fun z => (a n (x z)).j (x z).val (v z)
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro z
  erw [FiberBundle.continuousAt_totalSpace,and_iff_right hx.continuousAt]
  let b := a n (x z)
  change ContinuousAt (fun w => b.k (x w).val (g w)) z ↔ ContinuousAt g z
  have h := continuous_subtype_val.comp hx
  have hm := b.op.mem_nhds b.mem
  constructor
  · intro hc
    refine (((b.cj.continuousAt hm).comp (f := Subtype.val ∘ x) (x := z) h.continuousAt).clm_apply hc).congr ?_
    filter_upwards [h.continuousAt hm] with w hw
    exact b.right hw (Frame_mem S (a n (x w)) (a n (x w)).mem (v w))
  · exact fun hg => ((b.ck.continuousAt hm).comp (f := Subtype.val ∘ x) (x := z) h.continuousAt).clm_apply hg

lemma incGood (x : Z → X) (hx : Continuous x) (v : ∀ z, (bundle S r a).Fiber (x z)) :
    Good (bundle S r a) x v ↔ Continuous (fun z => inc S r a (x z) (v z)) := by
  let t := r.comp ⟨x,hx⟩
  have aux (n : ℕ) : Good (bundle S r a) (fun z : Level t n => x z.val) (fun z => v z.val) ↔
      Continuous (fun z : Level t n => inc S r a (x z.val) (v z.val)) := by
    let y : Level t n → Level r n := fun z => ⟨x z.val,z.property⟩
    have cy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
    refine (level_cont (bundle S r a) n y _).trans ((sectionCont S r a n y cy _).trans ?_)
    have eq (p : Level r n) (w : (bundle S r a).Fiber p.val) :
        (a n p).j p.val (atLevel (bundle S r a) n p w) = inc S r a p.val w := by
      obtain ⟨p,h⟩ := p
      subst n
      rfl
    simp_rw [eq]
    rfl
  unfold Good
  exact ⟨fun h => local_rank t _ fun n => (aux n).mp (h.comp continuous_subtype_val),
    fun h => local_rank t _ fun n => (aux n).mpr (h.comp continuous_subtype_val)⟩
end KernelBundle

structure Realization (E : B X) (N : ℕ) where
  i : ∀ x, E.Fiber x →ₗ[ℂ] Vec N
  p : ∀ x, Vec N →ₗ[ℂ] E.Fiber x
  left : ∀ x v, p x (i x v) = v
  ci : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
    ∀ v, Good E x v → Continuous (fun z => i (x z) (v z))
  cp : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
    ∀ v : T → Vec N, Continuous v → Good E x (fun z => p (x z) (v z))
  sub : Projection.Subbundle (VBundle.trivial ℂ X N) (fun x => LinearMap.ker (p x))

lemma realization [T2Space X] [CompactSpace X] (E : B X) :
    ∃ N, Nonempty (Realization E N) := by
  obtain ⟨_,g,N,P,hs,hr⟩ := Complement.compact E
  unfold Complement.Realizes at hr
  choose i p hi hp hl _ he _ using hr
  let j := fun x => i (E.rank x) ⟨x,rfl⟩
  let q := fun x => p (E.rank x) ⟨x,rfl⟩
  refine ⟨N,⟨⟨j,q,fun x => hl _ _,?_,?_,?_⟩⟩⟩
  · intro T _ x hx v hv
    let t := E.rank.comp ⟨x,hx⟩
    apply local_rank t
    intro n
    let y : Level t n → Level E.rank n := fun z => ⟨x z.val,z.property⟩
    have c := (level_cont E n y (fun z => v z.val)).mp
      ((show Continuous _ from hv).comp continuous_subtype_val)
    apply ((hi n).comp c).congr
    have eq (b : Level E.rank n) (w : E.Fiber b.val) :
        i n b (atLevel E n b w) = j b.val w := by
      obtain ⟨b,h⟩ := b
      subst n
      rfl
    exact fun z => eq (y z) (v z.val)
  · intro T _ x hx v hv
    let t := E.rank.comp ⟨x,hx⟩
    unfold Good
    apply local_rank t
    intro n
    let y : Level t n → Level E.rank n := fun z => ⟨x z.val,z.property⟩
    have cy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
    apply (level_cont E n y (fun z => q (x z.val) (v z.val))).mpr
    apply ((hp n).comp (cy.prodMk (hv.comp continuous_subtype_val))).congr
    have eq (b : Level E.rank n) (w : Vec N) :
        p n b w = atLevel E n b (q b.val w) := by
      obtain ⟨b,h⟩ := b
      subst n
      rfl
    exact fun z => congrArg (fun w => (⟨y z,w⟩ : (E.part n).Total)) (eq (y z) (v z.val))
  · have eq : (fun x => LinearMap.ker (q x)) = fun x => LinearMap.ker (P x).mulVecLin := by
      funext x
      ext w
      simp only [LinearMap.mem_ker]
      have e : (P x).mulVecLin w = j x (q x w) := he (E.rank x) ⟨x,rfl⟩ w
      rw [e]
      exact ((show Function.LeftInverse (q x) (j x) from hl _ _).injective.eq_iff'
        (map_zero (j x))).symm
    exact (congrArg (fun d : X → Submodule ℂ (Vec N) => Projection.Subbundle (VBundle.trivial ℂ X N) d) eq).mpr hs.2.1

open KernelBundle
lemma kernel (S : X → Submodule ℂ (Vec N))
    (hs : Projection.Subbundle (VBundle.trivial ℂ X N) S) :
    ∃ (F : B X) (j : ∀ x, F.Fiber x →ₗ[ℂ] Vec N) (k : ∀ x, Vec N →ₗ[ℂ] F.Fiber x),
      (∀ x v, k x (j x v) = v) ∧ (∀ x v, j x v ∈ S x) ∧
      (∀ x v, v ∈ S x → j x (k x v) = v) ∧
      ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
        ∀ v, Good F x v ↔ Continuous (fun z => j (x z) (v z)) := by
  let b := fun x => Classical.choice (frames S hs x)
  have c : Continuous (fun x => finrank ℂ (S x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := finrank ℂ (S x))).congr
    filter_upwards [(b x).op.mem_nhds (b x).mem] with y hy
    exact ((b x).dim hy).symm
  let r : C(X,ℕ) := ⟨_,c⟩
  let a : ∀ n (x : Level r n), Frame S x.val n := fun _ x => Eq.mp (congrArg (Frame S x.val) x.property)
    (show Frame S x.val (r x.val) from b x.val)
  refine ⟨bundle S r a, inc S r a, ret S r a,?_,?_,?_,fun x hx v => incGood S r a x hx v⟩
  · exact fun x => (a _ ⟨x,rfl⟩).left _ (a _ ⟨x,rfl⟩).mem
  · exact fun x => Frame_mem S (a _ ⟨x,rfl⟩) (a _ ⟨x,rfl⟩).mem
  · exact fun x _ h => (a _ ⟨x,rfl⟩).right (a _ ⟨x,rfl⟩).mem h

theorem complement : complementType.{u} := by
  intro X _ _ _ E
  obtain ⟨N,⟨d⟩⟩ := realization E
  obtain ⟨F,j,k,left,mem,right,good⟩ := kernel (fun x => LinearMap.ker (d.p x)) d.sub
  have kill (x : X) (v : F.Fiber x) : d.p x (j x v) = 0 := mem x v
  have fst (x : X) (v : E.Fiber x) (w : F.Fiber x) :
      d.p x (d.i x v + j x w) = v := by rw [map_add,d.left,kill,add_zero]
  let e (x : X) : (E.Fiber x × F.Fiber x) ≃ₗ[ℂ] Vec N :=
    { (d.i x).coprod (j x) with
      invFun := fun v => (d.p x v,k x (v - d.i x (d.p x v)))
      left_inv := by
        rintro ⟨v,w⟩
        change (d.p x (d.i x v + j x w), k x (d.i x v + j x w - d.i x (d.p x (d.i x v + j x w)))) = (v,w)
        rw [fst,add_sub_cancel_left,left]
      right_inv := by
        intro v
        change d.i x (d.p x v) + j x (k x (v - d.i x (d.p x v))) = v
        rw [right,add_comm,sub_add_cancel]
        rw [LinearMap.mem_ker,map_sub,d.left,sub_self] }
  refine ⟨F,N,⟨isoOf (fun x => (join E F x).symm.trans (e x)) ?_⟩⟩
  intro T _ x hx a
  let v := fun z => ((join E F (x z)).symm (a z)).1
  let w := fun z => ((join E F (x z)).symm (a z)).2
  refine (parts E F x hx a).trans (Iff.trans ?_ (trivialGood N x hx _).symm)
  change Good E x v ∧ Good F x w ↔ Continuous (fun z => d.i (x z) (v z) + j (x z) (w z))
  constructor
  · rintro ⟨hv,hw⟩
    exact (d.ci x hx v hv).add ((good x hx w).mp hw)
  · intro h
    have hv := d.cp x hx _ h
    simp_rw [fst] at hv
    refine ⟨hv,(good x hx w).mpr ?_⟩
    exact (h.sub (d.ci x hx v hv)).congr fun z => add_sub_cancel_left _ _

theorem normal : normalType.{u} := normalOfComplement complement

theorem equality : equalityType.{u} := equalityOfComplement complement

end IndexGeometry.TOP05.BundleGroup
