import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocPresentation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomAssocGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomAssocStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocEdges
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Block Filtration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace TripleDescent
open Filtration.Reedy OrthogonalComparison OrthogonalSpec ConvolutionSpec
open CategoryTheory.Limits Localization.Construction

namespace Cones

theorem constant_map {X Y : Sp.{0}} (f : X ⟶ Y) :
    constant.map (orthQ.map f) = W.Q.map ((Functor.const Index).map f) := by
  simp only [constant,lift_map]
  rfl

def trivial (X : Sp.{0}) : Cocone ((Functor.const Index).obj X) :=
  ⟨X,𝟙 _⟩

def counit : orthQ ⋙ constant ⋙ realize ⟶ orthQ ⋙ 𝟭 SH where
  app X := orthQ.map (augment (trivial X))
  naturality := by
    intro X Y f
    change realize.map (constant.map (orthQ.map f)) ≫ _ = _ ≫ orthQ.map f
    rw [constant_map,realize_map,← Functor.map_comp,← Functor.map_comp,
      augment_natural (trivial X) (trivial Y) ((Functor.const Index).map f) f
        (fun i => (Category.id_comp f).trans (Category.comp_id f).symm)]

def collapse (X : Sp.{0}) := orthQ.map (augment (trivial X))

lemma collapse_natural {X Y : Sp.{0}} (f : orthQ.obj X ⟶ orthQ.obj Y) :
    realize.map (constant.map f) ≫ collapse Y = collapse X ≫ f := by
  have h := (natTransExtension counit).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

lemma collapse_cone {X : Reedy.Diagram} (c : Cocone X) :
    realize.map (W.Q.map c.ι) ≫ collapse c.pt = orthQ.map (augment c) := by
  rw [realize_map,collapse,← Functor.map_comp,
    ← augment_natural c (trivial c.pt) c.ι (𝟙 _) (fun _ => rfl),Category.comp_id]

/-- The full localized cocone detects maps out of an augmented realization. -/
lemma injective (A : Augmented) {Y : Sp.{0}} {f g : orthQ.obj A.cone.pt ⟶ orthQ.obj Y}
    (h : W.Q.map A.cone.ι ≫ constant.map f = W.Q.map A.cone.ι ≫ constant.map g) :
    f = g := by
  have e := congrArg (fun k => realize.map k ≫ collapse Y) h
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
    collapse_natural,collapse_natural,← Category.assoc,← Category.assoc,
    collapse_cone] at e
  have := A.iso
  exact (cancel_epi _).mp e

local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

def coconeMap (X : Reedy.Diagram) : W.Q.obj X ⟶ constant.obj (realize.obj (W.Q.obj X)) := by
  have := W.Q_inverts _ (project_weak X)
  exact inv (W.Q.map (project X)) ≫ W.Q.map (colimit.cocone (replace.obj X)).ι

lemma coconeMap_natural {X Y : Reedy.Diagram} (f : X ⟶ Y) :
    W.Q.map f ≫ coconeMap Y = coconeMap X ≫ constant.map (realize.map (W.Q.map f)) := by
  have := W.Q_inverts _ (project_weak X)
  have := W.Q_inverts _ (project_weak Y)
  apply (cancel_epi (W.Q.map (project X))).mp
  unfold coconeMap
  rw [realize_map,constant_map,← Category.assoc,← Functor.map_comp,← project_natural,
    Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,Category.assoc,
    IsIso.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  exact (include_natural f i).symm

def unit : W.Q ⋙ 𝟭 W.Localization ⟶ W.Q ⋙ realize ⋙ constant where
  app X := coconeMap X
  naturality _ _ f := coconeMap_natural f

lemma coherent {X Y : Reedy.Diagram} (f : W.Q.obj X ⟶ W.Q.obj Y) :
    f ≫ coconeMap Y = coconeMap X ≫ constant.map (realize.map f) := by
  have h := (natTransExtension unit).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

lemma cone_eq {X : Reedy.Diagram} (c : Cocone X) :
    W.Q.map c.ι = coconeMap X ≫ constant.map (orthQ.map (augment c)) := by
  have := W.Q_inverts _ (project_weak X)
  apply (cancel_epi (W.Q.map (project X))).mp
  rw [coconeMap,constant_map,Category.assoc,IsIso.hom_inv_id_assoc,
    ← Functor.map_comp,← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  exact (include_augment c i).symm

lemma descend_cone (A B : Augmented) (f : W.Q.obj A.diagram ⟶ W.Q.obj B.diagram) :
    f ≫ W.Q.map B.cone.ι =
      W.Q.map A.cone.ι ≫ constant.map (Augmented.descend (A := A) (B := B) f) := by
  have := A.iso
  rw [cone_eq B.cone,← Category.assoc,coherent,Category.assoc,← Functor.map_comp,
    cone_eq A.cone,Category.assoc,← Functor.map_comp,Augmented.descend,IsIso.hom_inv_id_assoc]

lemma detect (A : Augmented) {Y : SH} {f g : orthQ.obj A.cone.pt ⟶ Y}
    (h : W.Q.map A.cone.ι ≫ constant.map f = W.Q.map A.cone.ι ≫ constant.map g) :
    f = g := by
  obtain ⟨X,rfl⟩ := (objEquiv orthWeak).surjective Y
  exact injective A (Y := X) h

end Cones

namespace Outer
variable {B : BU} {F : BottSystem B} {M : Realization B}
  (C : Construction F M) (w : M.Invariance) (P Q U : Base B)

local notation "T" => Tobj M C.day

def leftInput :
    letI := C.day.derivedTensor
    (T P ⊗ T Q) ⊗ T U ≅ orthQ.obj (inputs C (box F P Q) U).cone.pt :=
  letI := C.day.derivedTensor
  (whiskerRightIso ((C.toBinaryModel w).ext P Q) (T U)) ≪≫ tensorComparison M C.day (box F P Q) U

def rightInput :
    letI := C.day.derivedTensor
    (T P ⊗ T Q) ⊗ T U ≅ orthQ.obj (inputs C P (box F Q U)).cone.pt :=
  letI := C.day.derivedTensor
  (α_ _ _ _) ≪≫ whiskerLeftIso (T P) ((C.toBinaryModel w).ext Q U) ≪≫ tensorComparison M C.day P (box F Q U)

def innerChange :
    orthQ.obj (inputs C (box F P Q) U).cone.pt ≅ orthQ.obj (inputs C P (box F Q U)).cone.pt :=
  (leftInput C w P Q U).symm ≪≫ rightInput C w P Q U

def finishLeft :
    orthQ.obj (outputs C (box F P Q) U).cone.pt ⟶ T (pathBase (assocPath F P Q U)) :=
  (resolved M C.day (box F (box F P Q) U)).iso.hom ≫
    C.day.e.functor.map (M.arrow (assocLeft F P Q U))

def finishRight :
    orthQ.obj (outputs C P (box F Q U)).cone.pt ⟶ T (pathBase (assocPath F P Q U)) :=
  (resolved M C.day (box F P (box F Q U))).iso.hom ≫
    C.day.e.functor.map (M.arrow (assocRight F P Q U))

theorem change_iff :
    letI := C.day.derivedTensor
    (C.product (box F P Q) U).hom ≫ finishLeft C P Q U =
      (innerChange C w P Q U).hom ≫ (C.product P (box F Q U)).hom ≫ finishRight C P Q U ↔
    (((C.toBinaryModel w).ext P Q).hom ▷ T U) ≫ ((C.toBinaryModel w).ext _ _).hom ≫ C.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (T P ◁ ((C.toBinaryModel w).ext Q U).hom) ≫ ((C.toBinaryModel w).ext _ _).hom ≫
        C.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  let _ := C.day.derivedTensor
  rw [← cancel_epi (leftInput C w P Q U).hom,innerChange,Iso.trans_hom,Iso.symm_hom,
    Category.assoc (leftInput C w P Q U).inv,Iso.hom_inv_id_assoc]
  simp only [leftInput,rightInput,Construction.toBinaryModel,descendPair,Iso.trans_hom,
    whiskerRightIso_hom,whiskerLeftIso_hom,finishLeft,finishRight,Category.assoc]

theorem product_cone (P Q : Base B) :
    C.diagrams P Q ≫ W.Q.map (outputs C P Q).cone.ι =
      W.Q.map (inputs C P Q).cone.ι ≫ Cones.constant.map (C.product P Q).hom :=
  Cones.descend_cone (inputs C P Q) (outputs C P Q) (C.diagrams P Q)

end Outer

namespace Cones

lemma detect_along (A : Augmented) {X : W.Localization} {Y : SH}
    (u : X ⟶ W.Q.obj A.diagram) [Epi (realize.map u)]
    {f g : orthQ.obj A.cone.pt ⟶ Y}
    (h : u ≫ W.Q.map A.cone.ι ≫ constant.map f = u ≫ W.Q.map A.cone.ι ≫ constant.map g) :
    f = g := by
  obtain ⟨Z,rfl⟩ := (objEquiv orthWeak).surjective Y
  have e := congrArg realize.map h
  rw [Functor.map_comp,realize.map_comp u, cancel_epi] at e
  have k := congrArg (fun r => r ≫ collapse Z) e
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
    collapse_natural,collapse_natural,← Category.assoc,← Category.assoc,
    collapse_cone] at k
  have := A.iso
  exact (cancel_epi _).mp k

end Cones

namespace Refinement
open Set
variable {B : BU} (F : BottSystem B) (E : Exhaustion B)

structure Slow where
  small : Exhaustion B
  sub : ∀ i, small.sets i ⊆ E.sets i
  sums : ∀ i x y, x ∈ small.sets i → y ∈ small.sets i → F.sum (x,y) ∈ E.sets i

/-- Slow down the common input exhaustion so both partial sums fit in
the original outer tower at precisely the same index. -/
theorem slow_exists : Nonempty (Slow F E) := by
  let good (i j : Index) := F.sum '' (E.sets j ×ˢ E.sets j) ⊆ E.sets i
  let S (i : Index) := {x | ∃ j, j ≤ i ∧ good i j ∧ x ∈ E.sets j}
  have mono : Monotone S := by
    rintro i k h x ⟨j,hj,g,hx⟩
    exact ⟨j,hj.trans h,g.trans (E.mono h),hx⟩
  have compact (i) : IsCompact (S i) := by
    classical
    have eq : S i = ⋃ n ∈ Finset.range (i.down+1),
        if good i ⟨n⟩ then E.sets ⟨n⟩ else ∅ := by
      ext x
      simp only [mem_iUnion,Finset.mem_range,Nat.lt_succ_iff]
      constructor
      · rintro ⟨j,hj,g,hx⟩
        exact ⟨j.down,hj,by rw [ite_eq_left g]; exact hx⟩
      · rintro ⟨n,hn,hx⟩
        split at hx
        · exact ⟨⟨n⟩,hn,by assumption,hx⟩
        · contradiction
    rw [eq]
    apply Finset.isCompact_biUnion
    intro n _
    split
    · exact E.compact _
    · exact isCompact_empty
  have capture (K : Set B.Space) (h : IsCompact K) : ∃ i, K ⊆ S i := by
    obtain ⟨j,hj⟩ := E.captures _ h
    obtain ⟨k,hk⟩ := E.captures _ (((E.compact j).prod (E.compact j)).image F.sum.continuous)
    exact ⟨max j k,fun x hx => ⟨j,le_max_left _ _,hk.trans (E.mono (le_max_right _ _)),hj hx⟩⟩
  refine ⟨⟨⟨S,mono,compact,capture⟩,?_,?_⟩⟩
  · rintro i x ⟨j,h,_,hx⟩
    exact E.mono h hx
  · rintro i x y ⟨j,_,gj,hx⟩ ⟨k,_,gk,hy⟩
    rcases le_total j k with h|h
    · exact gk ⟨(x,y),⟨E.mono h hx,hy⟩,rfl⟩
    · exact gj ⟨(x,y),⟨hx,E.mono h hy⟩,rfl⟩

variable {F E} (s : Slow F E) (M : Realization B) (P Q U : Base B)

def Slow.incl (i : Index) : Over (part s.small P i) (part E P i) :=
  ⟨⟨fun x => ⟨x.val,s.sub i x.property⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

def Slow.pair (i : Index) :
    Over (box F (part s.small P i) (part s.small Q i)) (part E (box F P Q) i) :=
  ⟨⟨fun z => ⟨(z.1.val,z.2.val),s.sums i _ _ z.1.property z.2.property⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,fun _ => rfl⟩

abbrev leftTower := Tower.product F (Tower.product F (tower s.small P) (tower s.small Q))
  (tower s.small U)
abbrev rightTower := stages F s.small P Q U

def leftMap : (Reedy.model M (leftTower s P Q U)).diagram ⟶ (dst F M E (box F P Q) U).diagram where
  app i := derived.map (M.map (boxMap F (s.pair P Q i) (s.incl U i)))
  naturality i j f := mapSquare M ((leftTower s P Q U).step (leOfHom f))
    (boxMap F (s.pair P Q j) (s.incl U j)) (boxMap F (s.pair P Q i) (s.incl U i))
    (boxMap F (grow E (box F P Q) (leOfHom f)) (grow E U (leOfHom f))) (fun _ => rfl)

def rightMap : (Reedy.model M (rightTower s P Q U)).diagram ⟶ (dst F M E P (box F Q U)).diagram where
  app i := derived.map (M.map (boxMap F (s.incl P i) (s.pair Q U i)))
  naturality i j f := mapSquare M ((rightTower s P Q U).step (leOfHom f))
    (boxMap F (s.incl P j) (s.pair Q U j)) (boxMap F (s.incl P i) (s.pair Q U i))
    (boxMap F (grow E P (leOfHom f)) (grow E (box F Q U) (leOfHom f))) (fun _ => rfl)

def pathTower : Tower (pathBase (assocPath F P Q U)) where
  stage i := pathBase (assocPath F (part s.small P i) (part s.small Q i) (part s.small U i))
  incl i := cylinderMap F (inc s.small P i) (inc s.small Q i) (inc s.small U i)
  step h := cylinderMap F (grow s.small P h) (grow s.small Q h) (grow s.small U h)
  triangle _ _ := rfl
  embedding i := Topology.IsClosedEmbedding.id.prodMap ((rightTower s P Q U).embedding i)
  cofinal K hk := by
    obtain ⟨i,hi⟩ := (rightTower s P Q U).cofinal _ (hk.image continuous_snd)
    refine ⟨i,?_⟩
    rintro ⟨t,x⟩ hx
    obtain ⟨y,hy⟩ := hi ⟨(t,x),hx,rfl⟩
    exact ⟨(t,y),Prod.ext rfl hy⟩

abbrev L₃ := Reedy.model M (leftTower s P Q U)
abbrev R₃ := Reedy.model M (rightTower s P Q U)
abbrev H₃ := Reedy.model M (pathTower s P Q U)

def faceL : (L₃ s M P Q U).diagram ⟶ (H₃ s M P Q U).diagram where
  app i := derived.map (M.map (assocLeft F (part s.small P i) (part s.small Q i) (part s.small U i)))
  naturality i j f := mapSquare M ((leftTower s P Q U).step (leOfHom f))
    (assocLeft F (part s.small P j) (part s.small Q j) (part s.small U j))
    (assocLeft F (part s.small P i) (part s.small Q i) (part s.small U i))
    ((pathTower s P Q U).step (leOfHom f)) (fun _ => rfl)

def faceR : (R₃ s M P Q U).diagram ⟶ (H₃ s M P Q U).diagram where
  app i := derived.map (M.map (assocRight F (part s.small P i) (part s.small Q i) (part s.small U i)))
  naturality i j f := mapSquare M ((rightTower s P Q U).step (leOfHom f))
    (assocRight F (part s.small P j) (part s.small Q j) (part s.small U j))
    (assocRight F (part s.small P i) (part s.small Q i) (part s.small U i))
    ((pathTower s P Q U).step (leOfHom f)) (fun _ => rfl)

theorem faceR_iso (w : M.Invariance) : IsIso (W.Q.map (faceR s M P Q U)) := by
  apply W.Q_inverts
  intro i
  let u := assocRight F (part s.small P i) (part s.small Q i) (part s.small U i)
  have : IsIso (M.arrow u) := w _ (sectionWeak _ 1)
  obtain ⟨D⟩ := dayModel
  change orthWeak (derived.map (M.map u))
  have h : IsIso (orthQ.map (derived.map (M.map u)) ≫ (resolved M D _).iso.hom) := by
    rw [resolvedNatural]
    infer_instance
  have : IsIso (orthQ.map (derived.map (M.map u))) := IsIso.of_isIso_comp_right _ (resolved M D _).iso.hom
  exact reflectsOrthWeak _

theorem left_cone :
    leftMap s M P Q U ≫ (dst F M E (box F P Q) U).cone.ι = (L₃ s M P Q U).cone.ι := by
  apply NatTrans.ext
  funext i
  change derived.map (M.map (boxMap F (s.pair P Q i) (s.incl U i))) ≫
    derived.map (M.map (boxMap F (inc E (box F P Q) i) (inc E U i))) =
    derived.map (M.map ((leftTower s P Q U).incl i))
  rw [← Functor.map_comp,← M.compose]
  rfl

theorem right_cone :
    rightMap s M P Q U ≫ (dst F M E P (box F Q U)).cone.ι = (R₃ s M P Q U).cone.ι := by
  apply NatTrans.ext
  funext i
  change derived.map (M.map (boxMap F (s.incl P i) (s.pair Q U i))) ≫
    derived.map (M.map (boxMap F (inc E P i) (inc E (box F Q U) i))) =
    derived.map (M.map ((rightTower s P Q U).incl i))
  rw [← Functor.map_comp,← M.compose]
  rfl

open Cones (constant)

def transport (w : M.Invariance) :
    W.Q.obj (L₃ s M P Q U).diagram ⟶ W.Q.obj (R₃ s M P Q U).diagram :=
  letI := faceR_iso s M P Q U w
  W.Q.map (faceL s M P Q U) ≫ inv (W.Q.map (faceR s M P Q U))

lemma face_cone {V Y : Base B} (a : Tower V) (b : Tower Y)
    (d : (Reedy.model M a).diagram ⟶ (Reedy.model M b).diagram)
    (u : Over V Y)
    (hd : ∀ i, d.app i ≫ derived.map (M.map (b.incl i)) =
      derived.map (M.map (a.incl i)) ≫ derived.map (M.map u))
    (D : DayModel) :
    W.Q.map d ≫ W.Q.map (Reedy.model M b).cone.ι ≫ constant.map (resolved M D Y).iso.hom =
    W.Q.map (Reedy.model M a).cone.ι ≫
      constant.map ((resolved M D V).iso.hom ≫ D.e.functor.map (M.arrow u)) := by
  have he : d ≫ (Reedy.model M b).cone.ι =
      (Reedy.model M a).cone.ι ≫ (Functor.const Index).map (derived.map (M.map u)) :=
    NatTrans.ext (funext hd)
  rw [← Category.assoc,← W.Q.map_comp,he,W.Q.map_comp,Category.assoc,
    ← Cones.constant_map,← constant.map_comp,resolvedNatural]

variable (C : Construction F M)
lemma transport_cone (r : Slow F C.exhaustion) (w : M.Invariance) :
    transport r M P Q U w ≫ W.Q.map (R₃ r M P Q U).cone.ι ≫
      constant.map (Outer.finishRight C P Q U) =
    W.Q.map (L₃ r M P Q U).cone.ι ≫ constant.map (Outer.finishLeft C P Q U) := by
  have hL := face_cone M (leftTower r P Q U) (pathTower r P Q U)
    (faceL r M P Q U) (assocLeft F P Q U) (fun i =>
      mapSquare M (assocLeft F (part r.small P i) (part r.small Q i) (part r.small U i))
        ((pathTower r P Q U).incl i) ((leftTower r P Q U).incl i) _ (fun _ => rfl)) C.day
  have hR := face_cone M (rightTower r P Q U) (pathTower r P Q U)
    (faceR r M P Q U) (assocRight F P Q U) (fun i =>
      mapSquare M (assocRight F (part r.small P i) (part r.small Q i) (part r.small U i))
        ((pathTower r P Q U).incl i) ((rightTower r P Q U).incl i) _ (fun _ => rfl)) C.day
  have := faceR_iso r M P Q U w
  rw [transport,Outer.finishLeft,Outer.finishRight,← hR,← hL,Category.assoc,
    IsIso.inv_hom_id_assoc]


end Refinement

namespace Cones

/-- A comparison of inverse pairings on the common source suffices. Only
the composite to the constant input is required to agree. -/
lemma inverse_criterion (A : Augmented) {B C D Y' : SH}
    (a : orthQ.obj A.cone.pt ⟶ D) (b : B ⟶ D) [IsIso b]
    (l : C ≅ orthQ.obj A.cone.pt) (r : Y' ≅ B) (e : C ≅ Y')
    (u : W.Q.obj A.diagram ⟶ constant.obj B)
    (h : u ≫ constant.map b = W.Q.map A.cone.ι ≫ constant.map a) :
    W.Q.map A.cone.ι ≫ constant.map l.inv ≫ constant.map e.hom =
        u ≫ constant.map r.inv ↔
      l.hom ≫ a = e.hom ≫ r.hom ≫ b := by
  have : IsIso (constant.map (r.hom ≫ b)) := by infer_instance
  rw [← cancel_mono (constant.map (r.hom ≫ b)),Category.assoc,Category.assoc,
    Category.assoc u,← constant.map_comp r.inv,Iso.inv_hom_id_assoc,h,
    ← constant.map_comp,← constant.map_comp]
  constructor
  · intro k
    have t := detect A k
    rw [← t,Iso.hom_inv_id_assoc]
  · intro k
    rw [← k,Iso.inv_hom_id_assoc]

end Cones

namespace Outer
open Refinement
open Cones (constant)
variable {B : BU} {F : BottSystem B} {M : Realization B}
  (C : Construction F M) (w : M.Invariance) (P Q U : Base B) (s : Slow F C.exhaustion)

theorem diagrams_iso : IsIso (C.diagrams P Q) := by
  unfold Construction.diagrams Descent.pairing
  infer_instance

def backward :
    W.Q.obj (outputs C P Q).diagram ⟶ constant.obj (orthQ.obj (inputs C P Q).cone.pt) :=
  letI := diagrams_iso C P Q
  inv (C.diagrams P Q) ≫ W.Q.map (inputs C P Q).cone.ι

theorem backward_cone :
    backward C P Q = W.Q.map (outputs C P Q).cone.ι ≫ constant.map (C.product P Q).inv := by
  have := diagrams_iso C P Q
  apply (cancel_epi (C.diagrams P Q)).mp
  rw [backward,IsIso.hom_inv_id_assoc,← Category.assoc,product_cone,Category.assoc,
    ← constant.map_comp,Iso.hom_inv_id,constant.map_id]
  exact (Category.comp_id _).symm

def aligned : Prop :=
    W.Q.map (leftMap s M P Q U) ≫ backward C (box F P Q) U ≫
        constant.map (innerChange C w P Q U).hom =
      Refinement.transport s M P Q U w ≫ W.Q.map (rightMap s M P Q U) ≫
        backward C P (box F Q U)

/-- Use the slow tower to compare both inverse outer products, with
the associator transported along the full cylinder diagram. -/
theorem aligned_iff :
    let A := C.toBinaryModel w
    letI := A.day.derivedTensor
    aligned C w P Q U s ↔
    ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  let _ := C.day.derivedTensor
  have : IsIso (M.arrow (assocRight F P Q U)) := w _ (sectionWeak _ 1)
  have : IsIso (finishRight C P Q U) := by unfold finishRight; infer_instance
  refine Iff.trans ?_ (change_iff C w P Q U)
  have h := Cones.inverse_criterion (L₃ s M P Q U)
    (finishLeft C P Q U) (finishRight C P Q U)
    (C.product (box F P Q) U) (C.product P (box F Q U)) (innerChange C w P Q U)
    (Refinement.transport s M P Q U w ≫ W.Q.map (R₃ s M P Q U).cone.ι)
    (by rw [Category.assoc]; exact transport_cone M P Q U C s w)
  unfold aligned
  rw [backward_cone,backward_cone,Category.assoc (W.Q.map (outputs C (box F P Q) U).cone.ι),
    ← Category.assoc (W.Q.map (leftMap s M P Q U)),
    ← Category.assoc (W.Q.map (rightMap s M P Q U)),
    ← W.Q.map_comp,← W.Q.map_comp,left_cone,right_cone,
    ← Category.assoc (Refinement.transport s M P Q U w)]
  exact h


/-- Restricting to triples whose classifying maps admit bounded deformations
gives equality of full cocones, including the transition data. -/
theorem aligned_deformable (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (s : Slow F (construction F M w).exhaustion)
    (hp : Deformable P) (hq : Deformable Q) (hu : Deformable U) :
    aligned (construction F M w) w P Q U s :=
  (aligned_iff _ w P Q U s).mpr (assoc_of_deformable F M w hp hq hu)

/-- The refinement may be fixed once for all triples. -/
theorem all_aligned_iff :
    (∀ P Q U, aligned C w P Q U s) ↔ AssocFace F M (C.toBinaryModel w) :=
  ⟨fun h P Q U => (aligned_iff C w P Q U s).mp (h P Q U),
   fun h P Q U => (aligned_iff C w P Q U s).mpr (h P Q U)⟩

end Outer
end TripleDescent
end IndexGeometry.TOP05.ThomFunctor.Exterior

end

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec CategoryTheory.Limits Localization.Construction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace DiagramTensor
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

namespace Action
variable {D : DayModel} (K : Action D)
lemma act_map {Y : Reedy.Diagram} (y : Good D Y) {X Z : Reedy.Diagram} (f : X ⟶ Z) :
    (K.act y).map (W.Q.map f) = W.Q.map ((K.raw Y).map f) := by
  simp only [act,lift_map]
  rfl

def pass {Y V : Reedy.Diagram} (g : Y ⟶ V) : K.raw Y ⟶ K.raw V where
  app X := Functor.whiskerRight (NatTrans.prod' (𝟙 (X ⋙ replacement)) g) K.pair
  naturality {X Z} f := by
    apply NatTrans.ext
    funext i
    change K.pair.map (CategoryTheory.Prod.mkHom (replacement.map (f.app i)) (𝟙 _)) ≫
      K.pair.map (CategoryTheory.Prod.mkHom (𝟙 _) (g.app i)) =
      K.pair.map (CategoryTheory.Prod.mkHom (𝟙 _) (g.app i)) ≫
      K.pair.map (CategoryTheory.Prod.mkHom (replacement.map (f.app i)) (𝟙 _))
    rw [← K.pair.map_comp,← K.pair.map_comp]
    congr 1

def changeParam {Y V : Reedy.Diagram} (y : Good D Y) (v : Good D V) (g : Y ⟶ V) :
    W.Q ⋙ K.act y ⟶ W.Q ⋙ K.act v where
  app X := W.Q.map ((K.pass g).app X)
  naturality _ _ f := by
    simp only [Functor.comp_map,act_map,← W.Q.map_comp,(K.pass g).naturality]

lemma interchange {X Z Y V : Reedy.Diagram} (y : Good D Y) (v : Good D V) (g : Y ⟶ V)
    (f : W.Q.obj X ⟶ W.Q.obj Z) :
    (K.act y).map f ≫ W.Q.map ((K.pass g).app Z) =
      W.Q.map ((K.pass g).app X) ≫ (K.act v).map f := by
  have h := (natTransExtension (K.changeParam y v g)).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

abbrev constGood {Y : Sp.{0}} (y : Cof D Y) : Good D ((Functor.const Index).obj Y) :=
  fun _ => y

abbrev flat (Y : Sp.{0}) : Reedy.Diagram := (Functor.const Index).obj Y

def flatIso (X Y : Sp.{0}) :
    (K.raw (flat Y)).obj (flat X) ≅ flat ((K.fixed Y).obj X) :=
  Functor.constComp Index X (K.fixed Y)

lemma flat_natural {X Z : Sp.{0}} (f : X ⟶ Z) (Y : Sp.{0}) :
    (K.raw (flat Y)).map ((Functor.const Index).map f) ≫ (K.flatIso Z Y).hom =
    (K.flatIso X Y).hom ≫ (Functor.const Index).map ((K.fixed Y).map f) := by
  apply NatTrans.ext
  funext i
  exact (Category.comp_id ((K.fixed Y).map f)).trans (Category.id_comp _).symm

def flatComparison {Y : Sp.{0}} (y : Cof D Y) (X : Sp.{0}) :
    (K.act (constGood y)).obj (Cones.constant.obj (orthQ.obj X)) ≅
      Cones.constant.obj ((K.derivedFixed Y).obj (orthQ.obj X)) :=
  W.Q.mapIso (K.flatIso X Y) ≪≫ Cones.constant.mapIso (K.compare y X).symm

def constComparison {Y : Sp.{0}} (y : Cof D Y) :
    orthQ ⋙ Cones.constant ⋙ K.act (constGood y) ⟶ orthQ ⋙ K.derivedFixed Y ⋙ Cones.constant where
  app X := (K.flatComparison y X).hom
  naturality X Z f := by
    change (K.act (constGood y)).map (Cones.constant.map (orthQ.map f)) ≫
      (K.flatComparison y Z).hom =
      (K.flatComparison y X).hom ≫ Cones.constant.map ((K.derivedFixed Y).map (orthQ.map f))
    have e : orthQ.map ((K.fixed Y).map f) ≫ (K.compare y Z).inv =
        (K.compare y X).inv ≫ (K.derivedFixed Y).map (orthQ.map f) := by
      rw [Iso.comp_inv_eq,Category.assoc,K.natural,Iso.inv_hom_id_assoc]
    simp only [flatComparison,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
    rw [Cones.constant_map,K.act_map,← Category.assoc,← W.Q.map_comp,K.flat_natural,
      W.Q.map_comp,Category.assoc,← Cones.constant_map,← Cones.constant.map_comp,e,
      Cones.constant.map_comp,Category.assoc]

lemma const_natural {Y : Sp.{0}} (y : Cof D Y) {X Z : Sp.{0}} (f : orthQ.obj X ⟶ orthQ.obj Z) :
    (K.act (constGood y)).map (Cones.constant.map f) ≫ (K.flatComparison y Z).hom =
      (K.flatComparison y X).hom ≫ Cones.constant.map ((K.derivedFixed Y).map f) := by
  have h := (natTransExtension (K.constComparison y)).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h


def pairedCone {X Y : Reedy.Diagram} (c : Cocone X) (d : Cocone Y) : Cocone (K.strict X Y) :=
  K.pair.mapCocone (show Cocone (X.prod' Y) from ⟨(c.pt,d.pt),c.ι.prod' d.ι⟩)

lemma project_cone {X Y : Reedy.Diagram} (c : Cocone X) (d : Cocone Y) :
    K.projectPair X Y ≫ (K.pairedCone c d).ι =
    (K.pass d.ι).app X ≫ (K.raw (flat d.pt)).map c.ι ≫ (K.flatIso c.pt d.pt).hom ≫
      (Functor.const Index).map (K.drop c.pt d.pt) := by
  apply NatTrans.ext
  funext i
  change K.pair.map (CategoryTheory.Prod.mkHom (projection.app (X.obj i)) (𝟙 (Y.obj i))) ≫
    K.pair.map (CategoryTheory.Prod.mkHom (c.ι.app i) (d.ι.app i)) =
    K.pair.map (CategoryTheory.Prod.mkHom (𝟙 (replacement.obj (X.obj i))) (d.ι.app i)) ≫
    K.pair.map (CategoryTheory.Prod.mkHom (replacement.map (c.ι.app i)) (𝟙 d.pt)) ≫
      𝟙 _ ≫ K.drop c.pt d.pt
  rw [Category.id_comp,drop,← K.pair.map_comp,← K.pair.map_comp,← K.pair.map_comp]
  apply congrArg K.pair.map
  apply CategoryTheory.Prod.hom_ext
  · exact (projection.naturality (c.ι.app i)).symm.trans (Category.id_comp _).symm
  · simp

open Cones (constant)

lemma remove_cone {X Y : Reedy.Diagram} (x : Good D X) (y : Good D Y)
    (c : Cocone X) (d : Cocone Y) (a : Cof D c.pt) (b : Cof D d.pt) :
    (K.remove x y).hom ≫ W.Q.map (K.pairedCone c d).ι ≫ constant.map (K.mu a b).inv =
    W.Q.map ((K.pass d.ι).app X) ≫ (K.act (constGood b)).map (W.Q.map c.ι) ≫
      (K.flatComparison b c.pt).hom := by
  change W.Q.map (K.projectPair X Y) ≫ _ = _
  have he : orthQ.map (K.drop c.pt d.pt) ≫ (K.mu a b).inv = (K.compare b c.pt).inv := by
    rw [← cancel_epi (K.compare b c.pt).hom,← Category.assoc,K.drop_eq a b,
      Iso.hom_inv_id,Iso.hom_inv_id]
  rw [← Category.assoc,← W.Q.map_comp,project_cone,W.Q.map_comp,W.Q.map_comp,W.Q.map_comp,
    Category.assoc,Category.assoc,Category.assoc,← Cones.constant_map,← constant.map_comp,
    he,act_map]
  rfl


/-- Tensor a coherent pairing with a varying third input. The equation at
the cone point uses the derived tensor of the original global map. -/
lemma whisker_cone {X Z Y : Reedy.Diagram} (x : Good D X) (z : Good D Z) (y : Good D Y)
    (c : Cocone X) (e : Cocone Z) (d : Cocone Y)
    (a : Cof D c.pt) (t : Cof D e.pt) (b : Cof D d.pt)
    (f : W.Q.obj X ⟶ W.Q.obj Z) (g : orthQ.obj c.pt ⟶ orthQ.obj e.pt)
    (h : f ≫ W.Q.map e.ι = W.Q.map c.ι ≫ constant.map g) :
    K.whisker x z y f ≫ W.Q.map (K.pairedCone e d).ι ≫ constant.map (K.mu t b).inv =
    W.Q.map (K.pairedCone c d).ι ≫ constant.map (K.mu a b).inv ≫
      constant.map ((K.derivedFixed d.pt).map g) := by
  apply (cancel_epi (K.remove x y).hom).mp
  rw [whisker,Category.assoc (K.remove x y).inv,
    Category.assoc ((K.act y).map f),Iso.hom_inv_id_assoc,
    K.remove_cone z y e d t b,← Category.assoc,K.interchange y (constGood b) d.ι f,
    Category.assoc,← Category.assoc ((K.act (constGood b)).map f),← Functor.map_comp,h,
    Functor.map_comp,Category.assoc ((K.act (constGood b)).map (W.Q.map c.ι)),
    K.const_natural b g]
  simpa only [Category.assoc] using
    (congrArg (· ≫ constant.map ((K.derivedFixed d.pt).map g)) (K.remove_cone x y c d a b)).symm

end Action

open DiagramTensor.Action Outer
variable {B : BU} {F : BottSystem B} {M : Realization B}
  (C : Construction F M) (P Q U : Base B)

lemma inputCof : Cof C.day (inputs C P Q).cone.pt :=
  C.day.cm.prop_tensor _ _ (resolved M C.day P).cof (resolved M C.day Q).cof

abbrev tripleL := (right C.day).pairedCone (inputs C P Q).cone (single C U).cone
abbrev tripleR := (left C.day).pairedCone (inputs C Q U).cone (single C P).cone

lemma innerL_iso : IsIso (innerL C P Q U) := by
  have := diagrams_iso C P Q
  unfold innerL Action.whisker
  infer_instance

lemma innerR_iso : IsIso (innerR C P Q U) := by
  have := diagrams_iso C Q U
  unfold innerR Action.whisker
  infer_instance

open Cones (constant)
lemma innerL_cone :
    letI := C.day.derivedTensor
    innerL C P Q U ≫ W.Q.map (mixedL C P Q U).cone.ι ≫
      constant.map (C.day.cofibrantTensor (resolved M C.day (box F P Q)).cof
        (resolved M C.day U).cof).inv =
    W.Q.map (tripleL C P Q U).ι ≫
      constant.map (C.day.cofibrantTensor (inputCof C P Q) (resolved M C.day U).cof).inv ≫
      constant.map ((C.product P Q).hom ▷ orthQ.obj (resolved M C.day U).C) := by
  let _ := C.day.derivedTensor
  rw [← tensorHom_id]
  exact (right C.day).whisker_cone (inputGood C P Q) (outputGood C P Q) (singleGood C U)
    (inputs C P Q).cone (outputs C P Q).cone (single C U).cone
    (inputCof C P Q) (resolved M C.day (box F P Q)).cof (resolved M C.day U).cof
    (C.diagrams P Q) (C.product P Q).hom (product_cone C P Q)

lemma innerR_cone :
    letI := C.day.derivedTensor
    innerR C P Q U ≫ W.Q.map (mixedR C P Q U).cone.ι ≫
      constant.map (C.day.cofibrantTensor (resolved M C.day P).cof
        (resolved M C.day (box F Q U)).cof).inv =
    W.Q.map (tripleR C P Q U).ι ≫
      constant.map (C.day.cofibrantTensor (resolved M C.day P).cof (inputCof C Q U)).inv ≫
      constant.map (orthQ.obj (resolved M C.day P).C ◁ (C.product Q U).hom) := by
  let _ := C.day.derivedTensor
  rw [← id_tensorHom]
  exact (left C.day).whisker_cone (inputGood C Q U) (outputGood C Q U) (singleGood C P)
    (inputs C Q U).cone (outputs C Q U).cone (single C P).cone
    (inputCof C Q U) (resolved M C.day (box F Q U)).cof (resolved M C.day P).cof
    (C.diagrams Q U) (C.product Q U).hom (product_cone C Q U)

end DiagramTensor
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent

end

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec CategoryTheory.Limits Localization.Construction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace DiagramTensor
open Outer
open Cones (constant)
variable {B : BU} (F : BottSystem B) (E : Exhaustion B)

theorem fast_exists : Nonempty (Fast F E) := by
  classical
  let ok (i : Index) (n : ℕ) := i.down ≤ n ∧ F.sum '' (E.sets i ×ˢ E.sets i) ⊆ E.sets ⟨n⟩
  have ex (i) : ∃ n, ok i n := by
    obtain ⟨j,h⟩ := E.captures _ (((E.compact i).prod (E.compact i)).image F.sum.continuous)
    exact ⟨(max i j).down,le_max_left i j,h.trans (E.mono (le_max_right i j))⟩
  have mono : Monotone (fun i => (⟨Nat.find (ex i)⟩ : Index)) := by
    intro i j hij
    have hj := Nat.find_spec (ex j)
    exact Nat.find_min' (ex i) ⟨le_trans hij hj.1,
      (Set.image_mono (Set.prod_mono (E.mono hij) (E.mono hij))).trans hj.2⟩
  exact ⟨⟨mono.functor,fun i => (Nat.find_spec (ex i)).1,fun i x y hx hy =>
    (Nat.find_spec (ex i)).2 ⟨(x,y),⟨hx,hy⟩,rfl⟩⟩⟩

variable {F E} (k : Fast F E) (P Q U : Base B)

lemma stretch_map (j : Index ⥤ Index) {X Y : Reedy.Diagram} (f : X ⟶ Y) :
    (stretch j).map (W.Q.map f) = W.Q.map (Functor.whiskerLeft j f) := by
  simp only [stretch,lift_map]
  rfl

def stretchComparison (j : Index ⥤ Index) :
    orthQ ⋙ constant ⋙ stretch j ⟶ orthQ ⋙ constant where
  app _ := 𝟙 _
  naturality X Y f := by
    change (stretch j).map (constant.map (orthQ.map f)) ≫ 𝟙 _ = 𝟙 _ ≫ constant.map (orthQ.map f)
    rw [Category.comp_id,Category.id_comp,Cones.constant_map,stretch_map]
    rfl

lemma stretch_constant (j : Index ⥤ Index) {X Y : Sp.{0}} (f : orthQ.obj X ⟶ orthQ.obj Y) :
    (stretch j).map (constant.map f) = constant.map f := by
  have h := (natTransExtension (stretchComparison j)).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

variable {M : Realization B} (C : Construction F M)


variable (k : Fast F C.exhaustion)

lemma insertL_cone :
    insertL P Q U C k ≫ Functor.whiskerLeft k.index (inputs C (box F P Q) U).cone.ι =
      (mixedL C P Q U).cone.ι := by
  let _ := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  change (derived.map (M.map (k.merge P Q i)) ⊗ₘ derived.map (M.map (grow E U (k.grows i)))) ≫
    (derived.map (M.map (inc E (box F P Q) (k.index.obj i))) ⊗ₘ
      derived.map (M.map (inc E U (k.index.obj i)))) = _
  rw [tensorHom_comp_tensorHom,← derived.map_comp,← derived.map_comp,← M.compose,← M.compose]
  rfl

lemma insertR_cone :
    insertR P Q U C k ≫ Functor.whiskerLeft k.index (inputs C P (box F Q U)).cone.ι =
      (mixedR C P Q U).cone.ι := by
  let _ := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  change (derived.map (M.map (grow E P (k.grows i))) ⊗ₘ derived.map (M.map (k.merge Q U i))) ≫
    (derived.map (M.map (inc E P (k.index.obj i))) ⊗ₘ
      derived.map (M.map (inc E (box F Q U) (k.index.obj i)))) = _
  rw [tensorHom_comp_tensorHom,← derived.map_comp,← derived.map_comp,← M.compose,← M.compose]
  rfl

lemma stretch_product (P Q : Base B) :
    (stretch k.index).map (C.diagrams P Q) ≫
        W.Q.map (Functor.whiskerLeft k.index (outputs C P Q).cone.ι) =
    W.Q.map (Functor.whiskerLeft k.index (inputs C P Q).cone.ι) ≫
        constant.map (C.product P Q).hom := by
  have h := congrArg (stretch k.index).map (product_cone C P Q)
  rw [Functor.map_comp,Functor.map_comp,stretch_map,stretch_map,stretch_constant] at h
  exact h

lemma rebracket_cone :
    letI := C.day.tensor
    rebracket P Q U C ≫ (tripleR C P Q U).ι = (tripleL C P Q U).ι ≫
      (Functor.const Index).map
        (α_ (resolved M C.day P).C (resolved M C.day Q).C (resolved M C.day U).C).hom := by
  let _ := C.day.tensor
  apply NatTrans.ext
  funext i
  exact (associator_naturality ((single C P).cone.ι.app i) ((single C Q).cone.ι.app i)
    ((single C U).cone.ι.app i)).symm

end DiagramTensor
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent

end

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec CategoryTheory.Limits Outer
open Cones (constant)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B : BU} {F : BottSystem B} {M : Realization B}
  (C : Construction F M) (w : M.Invariance) (P Q U : Base B)
local notation "R" => resolved M C.day
local notation "T" => Tobj M C.day

def startL :
    letI := C.day.derivedTensor
    (T P ⊗ T Q) ⊗ T U ≅ orthQ.obj (tripleL C P Q U).pt :=
  letI := C.day.derivedTensor
  ((tensorComparison M C.day P Q) ⊗ᵢ (R U).iso.symm) ≪≫
    C.day.cofibrantTensor (inputCof C P Q) (R U).cof

def startR :
    letI := C.day.derivedTensor
    (T P ⊗ T Q) ⊗ T U ≅ orthQ.obj (tripleR C P Q U).pt :=
  letI := C.day.derivedTensor
  (α_ _ _ _) ≪≫ ((R P).iso.symm ⊗ᵢ tensorComparison M C.day Q U) ≪≫
    C.day.cofibrantTensor (R P).cof (inputCof C Q U)

def actL : orthQ.obj (tripleL C P Q U).pt ≅ orthQ.obj (mixedL C P Q U).cone.pt :=
  letI := C.day.derivedTensor
  (C.day.cofibrantTensor (inputCof C P Q) (R U).cof).symm ≪≫
    whiskerRightIso (C.product P Q) (orthQ.obj (R U).C) ≪≫
      C.day.cofibrantTensor (R (box F P Q)).cof (R U).cof

def actR : orthQ.obj (tripleR C P Q U).pt ≅ orthQ.obj (mixedR C P Q U).cone.pt :=
  letI := C.day.derivedTensor
  (C.day.cofibrantTensor (R P).cof (inputCof C Q U)).symm ≪≫
    whiskerLeftIso (orthQ.obj (R P).C) (C.product Q U) ≪≫
      C.day.cofibrantTensor (R P).cof (R (box F Q U)).cof

include w in
lemma startL_act :
    (startL C P Q U).hom ≫ (actL C P Q U).hom = (leftInput C w P Q U).hom := by
  let _ := C.day.derivedTensor
  simp only [startL,actL,leftInput,Construction.toBinaryModel,descendPair,Iso.trans_hom,
    Iso.symm_hom,whiskerRightIso_hom,tensorIso_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rw [tensorHom_comp_whiskerRight_assoc]
  change _ = _ ≫ ((R (box F P Q)).iso.inv ⊗ₘ (R U).iso.inv) ≫
    (C.day.cofibrantTensor (R (box F P Q)).cof (R U).cof).hom
  rw [whiskerRight_comp_tensorHom_assoc,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]

include w in
lemma startR_act :
    (startR C P Q U).hom ≫ (actR C P Q U).hom = (rightInput C w P Q U).hom := by
  let _ := C.day.derivedTensor
  simp only [startR,actR,rightInput,Construction.toBinaryModel,descendPair,Iso.trans_hom,
    Iso.symm_hom,whiskerLeftIso_hom,tensorIso_hom,Category.assoc,Iso.hom_inv_id_assoc]
  rw [tensorHom_comp_whiskerLeft_assoc]
  change _ = _ ≫ _ ≫ ((R P).iso.inv ⊗ₘ (R (box F Q U)).iso.inv) ≫
    (C.day.cofibrantTensor (R P).cof (R (box F Q U)).cof).hom
  rw [whiskerLeft_comp_tensorHom_assoc,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]

lemma start_assoc :
    letI := C.day.tensor
    (startL C P Q U).hom ≫ orthQ.map (α_ (R P).C (R Q).C (R U).C).hom =
      (startR C P Q U).hom := by
  let _ := C.day.mc
  let _ := C.day.tensor
  let _ := C.day.sym
  let _ := C.day.cm
  let _ := C.day.derivedTensor
  let _ := C.day.derivedSym
  let _ := C.day.braided
  simp only [startL,startR,tensorComparison,Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Category.assoc]
  rw [← tensorHom_comp_whiskerRight_assoc,← tensorHom_comp_whiskerLeft_assoc,
    ← associator_naturality_assoc]
  apply congrArg (_ ≫ ·)
  exact Functor.LaxMonoidal.associativity (CofibrantObject.ι ⋙ orthQ.{0})
    ⟨_,(R P).cof⟩ ⟨_,(R Q).cof⟩ ⟨_,(R U).cof⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor

end

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec CategoryTheory.Limits Outer
open Cones (constant)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B : BU} {F : BottSystem B} {M : Realization B}
  (C : Construction F M) (w : M.Invariance) (P Q U : Base B)
local notation "R" => resolved M C.day
local notation "T" => Tobj M C.day

lemma act_change :
    letI := C.day.tensor
    (actL C P Q U).hom ≫ (innerChange C w P Q U).hom =
      orthQ.map (α_ (R P).C (R Q).C (R U).C).hom ≫ (actR C P Q U).hom := by
  let _ := C.day.tensor
  apply (cancel_epi (startL C P Q U).hom).mp
  rw [← Category.assoc,startL_act C w,innerChange,Iso.trans_hom,Iso.symm_hom,
    Iso.hom_inv_id_assoc,← Category.assoc,start_assoc,startR_act C w]

lemma innerL_pair :
    innerL C P Q U ≫ W.Q.map (mixedL C P Q U).cone.ι =
      W.Q.map (tripleL C P Q U).ι ≫ constant.map (actL C P Q U).hom := by
  let _ := C.day.derivedTensor
  have h := innerL_cone C P Q U
  let t := C.day.cofibrantTensor (R (box F P Q)).cof (R U).cof
  apply (cancel_mono (constant.map t.inv)).mp
  rw [Category.assoc,h,Category.assoc,← constant.map_comp (actL C P Q U).hom,actL,Iso.trans_hom,
    Iso.trans_hom,Category.assoc,Category.assoc,t.hom_inv_id,Category.comp_id,
    constant.map_comp]
  rfl

lemma innerR_pair :
    innerR C P Q U ≫ W.Q.map (mixedR C P Q U).cone.ι =
      W.Q.map (tripleR C P Q U).ι ≫ constant.map (actR C P Q U).hom := by
  let _ := C.day.derivedTensor
  have h := innerR_cone C P Q U
  let t := C.day.cofibrantTensor (R P).cof (R (box F Q U)).cof
  apply (cancel_mono (constant.map t.inv)).mp
  rw [Category.assoc,h,Category.assoc,← constant.map_comp (actR C P Q U).hom,actR,Iso.trans_hom,
    Iso.trans_hom,Category.assoc,Category.assoc,t.hom_inv_id,Category.comp_id,
    constant.map_comp]
  rfl

/-- Both inner products now act on the full tower. The strict Day
associator intertwines their maps to the two outer cone points. -/
lemma inner_change :
    innerL C P Q U ≫ W.Q.map (mixedL C P Q U).cone.ι ≫ constant.map (innerChange C w P Q U).hom =
    W.Q.map (rebracket P Q U C) ≫ innerR C P Q U ≫ W.Q.map (mixedR C P Q U).cone.ι := by
  let _ := C.day.tensor
  rw [← Category.assoc,innerL_pair,Category.assoc,← constant.map_comp,act_change,
    constant.map_comp,Cones.constant_map,innerR_pair,← Category.assoc (W.Q.map (rebracket P Q U C)),
    ← W.Q.map_comp,rebracket_cone,W.Q.map_comp,Category.assoc]

variable (k : Fast F C.exhaustion)

def secondL : W.Q.obj (mixedL C P Q U).diagram ⟶
    constant.obj (T (pathBase (assocPath F P Q U))) :=
  W.Q.map (insertL P Q U C k) ≫ (stretch k.index).map (C.diagrams (box F P Q) U) ≫
    W.Q.map (Functor.whiskerLeft k.index (outputs C (box F P Q) U).cone.ι) ≫
    constant.map (finishLeft C P Q U)

def secondR : W.Q.obj (mixedR C P Q U).diagram ⟶
    constant.obj (T (pathBase (assocPath F P Q U))) :=
  W.Q.map (insertR P Q U C k) ≫ (stretch k.index).map (C.diagrams P (box F Q U)) ≫
    W.Q.map (Functor.whiskerLeft k.index (outputs C P (box F Q U)).cone.ι) ≫
    constant.map (finishRight C P Q U)

lemma secondL_cone :
    secondL C P Q U k = W.Q.map (mixedL C P Q U).cone.ι ≫
      constant.map ((C.product (box F P Q) U).hom ≫ finishLeft C P Q U) := by
  rw [secondL,← Category.assoc ((stretch k.index).map _),stretch_product,Category.assoc,
    ← Category.assoc,← W.Q.map_comp,insertL_cone,constant.map_comp]

lemma secondR_cone :
    secondR C P Q U k = W.Q.map (mixedR C P Q U).cone.ι ≫
      constant.map ((C.product P (box F Q U)).hom ≫ finishRight C P Q U) := by
  rw [secondR,← Category.assoc ((stretch k.index).map _),stretch_product,Category.assoc,
    ← Category.assoc,← W.Q.map_comp,insertR_cone,constant.map_comp]

def nested : Prop :=
  innerL C P Q U ≫ secondL C P Q U k =
    W.Q.map (rebracket P Q U C) ≫ innerR C P Q U ≫ secondR C P Q U k

theorem nested_iff :
    let A := C.toBinaryModel w
    letI := A.day.derivedTensor
    nested C P Q U k ↔
    ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  have := innerL_iso C P Q U
  refine Iff.trans ?_ (change_iff C w P Q U)
  unfold nested
  rw [secondL_cone,secondR_cone,← Category.assoc (innerR C P Q U),
    ← Category.assoc (W.Q.map (rebracket P Q U C)),← inner_change C w,
    Category.assoc (innerL C P Q U),Category.assoc (W.Q.map (mixedL C P Q U).cone.ι),
    ← constant.map_comp,cancel_epi]
  exact ⟨fun h => Cones.detect (mixedL C P Q U) h,fun h => by rw [h]⟩
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor

end

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Spans
open OrthogonalComparison OrthogonalSpec Chain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local instance : orthWeak.{0}.HasTwoOutOfThreeProperty := StableModel.stableTwo restriction

/-- Normalize a span and include it in the strict sequence of pushouts.
This comparison is an equivalence at edges as well as at nodes. -/
lemma into_weak (X : Chains) : pointwise O X.prepare.into :=
  ⟨X.prepare.incl_weak X.prepared,fun n => orthWeak.comp_mem _ _ (X.prepare.weak n)
    (X.prepare.incl_weak X.prepared n)⟩

lemma into_natural {X Y : Chains} (f : X ⟶ Y) :
    normalization.map f ≫ Y.prepare.into =
      X.prepare.into ≫ (ofDiagram oid).map (transition f) := by
  apply Hom.ext
  · exact funext fun n => (incl_map (prepareMap f) n).symm
  · funext n
    change (prepareMap f).edge n ≫ Y.prepare.back n ≫ Y.prepare.incl n =
      (X.prepare.back n ≫ X.prepare.incl n) ≫ (Chain.map (prepareMap f)).app ⟨n⟩
    rw [← Category.assoc,← (prepareMap f).back,Category.assoc,Category.assoc,incl_map]

def straightIso (X : Chains) :
    (pointwise O).Q.obj X ≅ (strict oid).obj (rect.obj ((pointwise O).Q.obj X)) := by
  have := (pointwise O).Q_inverts _ (project_weak X)
  have := (pointwise O).Q_inverts _ (into_weak X)
  exact (asIso ((pointwise O).Q.map (project.app X))).symm ≪≫
    asIso ((pointwise O).Q.map X.prepare.into)

def straightComparison : 𝟭 (LC O) ≅ rect ⋙ strict oid :=
  extendIso (pointwise O) _ _ straightIso (by
    intro X Y f
    have := (pointwise O).Q_inverts _ (project_weak X)
    have := (pointwise O).Q_inverts _ (project_weak Y)
    apply (cancel_epi ((pointwise O).Q.map (project.app X))).mp
    simp only [Functor.id_map,Functor.comp_map,rect,lift_map,strict_map,straightIso,
      Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom]
    rw [← Category.assoc,← Functor.map_comp,← show normalization.map f ≫ project.app Y = project.app X ≫ f from project.naturality f,
      Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,Category.assoc,
      IsIso.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp]
    exact congrArg (pointwise O).Q.map (into_natural f))

def strictEquivalence : (WD O).Localization ≌ LC O :=
  CategoryTheory.Equivalence.mk (strict oid) rect strictComparison.symm straightComparison.symm

/-- The rectification chosen in Construction cannot change the localized
span map. This uses full faithfulness, not just the node comparisons. -/
theorem strict_onDiagrams (R : Rectification) {A B : (WD O).Localization}
    (e : (strict oid).obj A ≅ (strict oid).obj B) :
    (strict oid).map (R.onDiagrams e).hom = e.hom := by
  have : (strict oid).Full := strictEquivalence.full_functor
  obtain ⟨f,h⟩ := (strict oid).map_surjective e.hom
  have n := R.compare.hom.naturality f
  change R.rect.map ((strict oid).map f) ≫ R.compare.hom.app B = R.compare.hom.app A ≫ f at n
  rw [h] at n
  change (strict oid).map (R.compare.inv.app A ≫ R.rect.map e.hom ≫ R.compare.hom.app B) = _
  rw [n,← Category.assoc,R.compare.inv_hom_id_app,Category.id_comp,h]

theorem rectification_unique (R S : Rectification) {A B : (WD O).Localization}
    (e : (strict oid).obj A ≅ (strict oid).obj B) : R.onDiagrams e = S.onDiagrams e := by
  have : (strict oid).Faithful := strictEquivalence.faithful_functor
  apply Iso.ext
  apply (strict oid).map_injective
  rw [strict_onDiagrams,strict_onDiagrams]

end IndexGeometry.TOP05.ThomFunctor.Exterior.Spans

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
variable {B : BU} {F : BottSystem B} {M : Realization B}
    (C : Construction F M) (P Q : Base B)

lemma strict_diagrams :
    (Spans.strict Spans.oid).map (C.diagrams P Q) =
      (Descent.spans C.interchange C.geometry C.closed P Q).hom :=
  Spans.strict_onDiagrams C.rectification _

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor

noncomputable section
open CategoryTheory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent
open BottSpaceSpec ThomFunctorSpec Filtration OrthogonalComparison OrthogonalSpec ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : BU} {F : BottSystem B} {M : Realization B} {w : M.Invariance}
  {P Q U : Base B}

theorem StageData.coherent_iff (s : StageData F M w P Q U) :
    s.Coherent ↔ orthQ.map s.f = orthQ.map s.g := by
  let D := (construction F M w).day
  let := D.mc
  let X := towerModel F M w P Q U
  refine ⟨Glue.glue D X.diagram X.cone X.iso s.J s.f s.g, fun e => ?_⟩
  let : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by
    rw [D.hw]
    infer_instance
  let : IsCofibrant X.cone.pt := (resolved M D (box F P (box F Q U))).cof
  let : IsFibrant s.Y := s.fib
  let : s.J.IsGood := s.good
  have r := (RightHomotopyRel.iff_map_eq orthQ X.cone.pt s.Y).mpr e
  let H := r.rightHomotopy s.J
  let b := Reedy.project X.diagram ≫ X.cone.ι
  refine ⟨fun i => H.precomp (b.app i), ?_⟩
  intro i
  change Glue.Related s.J (b.app i ≫ H.h)
    ((Reedy.replace.obj X.diagram).map (TelescopeSpec.step i) ≫
      b.app (TelescopeSpec.next i) ≫ H.h)
  have eq := (b.naturality (TelescopeSpec.step i)).trans (Category.comp_id (b.app i))
  rw [← Category.assoc,eq]
  exact .refl

theorem StageData.coherent_deformable (s : StageData F M w P Q U)
    (hp : Deformable P) (hq : Deformable Q) (hu : Deformable U) : s.Coherent :=
  s.coherent_iff.mpr (s.face_iff.mpr (assoc_of_deformable F M w hp hq hu))


open Filter
namespace Glue
variable [ModelCategory Sp.{0}] {Y Z : Sp.{0}} (J : PathObject Y)
    (R : SeqDiagram) (b : ∀ i, R.obj i ⟶ Z) (f g : Z ⟶ Y)

/-- Only one terminal path is selected at each height. The set of all
paths with the prescribed endpoints need not have finitely many classes. -/
theorem compatible_of_finite_restrictions
    (t : ∀ i, J.RightHomotopy (b i ≫ f) (b i ≫ g))
    (cover : ∀ i, ∃ S : Set (J.RightHomotopy (b i ≫ f) (b i ≫ g)), S.Finite ∧
      ∀ᶠ n : ℕ in atTop, ∃ a ∈ S, ∃ u : i ⟶ (⟨n⟩ : Index),
        Related J a.h (R.map u ≫ (t ⟨n⟩).h)) :
    ∃ h : ∀ i, J.RightHomotopy (b i ≫ f) (b i ≫ g), Compatible (R := R) J b f g h := by
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have pick (i : Index) : ∃ a : J.RightHomotopy (b i ≫ f) (b i ≫ g),
      ∀ᶠ n : ℕ in V, ∃ u : i ⟶ (⟨n⟩ : Index), Related J a.h (R.map u ≫ (t ⟨n⟩).h) := by
    obtain ⟨S,hS,c⟩ := cover i
    obtain ⟨a,_,ha⟩ := (Ultrafilter.eventually_exists_mem_iff (f := V) hS).mp
      (c.filter_mono (Ultrafilter.of_le _))
    exact ⟨a,ha⟩
  choose h hh using pick
  refine ⟨h,fun i => ?_⟩
  obtain ⟨n,⟨u,hu⟩,v,hv⟩ := ((hh i).and (hh (TelescopeSpec.next i))).exists
  have r := restrict J (R.map (TelescopeSpec.step i)) hv
  rw [← Category.assoc,← R.map_comp,
    Subsingleton.elim (TelescopeSpec.step i ≫ v) u] at r
  exact Relation.ReflTransGen.trans hu (reverse J r)
end Glue

def StageData.FiniteRestrictions (s : StageData F M w P Q U) : Prop :=
  letI := (construction F M w).day.mc
  let X := towerModel F M w P Q U
  ∃ t : ∀ i, s.paths i, ∀ i, ∃ S : Set (s.paths i), S.Finite ∧
    ∀ᶠ n : ℕ in atTop, ∃ a ∈ S, ∃ u : i ⟶ (⟨n⟩ : Index),
      Glue.Related s.J a.h ((Reedy.replace.obj X.diagram).map u ≫ (t ⟨n⟩).h)

theorem StageData.coherent_of_finite (s : StageData F M w P Q U)
    (e : s.FiniteRestrictions) : s.Coherent := by
  let := (construction F M w).day.mc
  let X := towerModel F M w P Q U
  obtain ⟨t,h⟩ := e
  exact Glue.compatible_of_finite_restrictions s.J (Reedy.replace.obj X.diagram)
    (fun i => (Reedy.project X.diagram).app i ≫ X.cone.ι.app i) s.f s.g t h

theorem compatiblePaths_iff :
    compatiblePathsSpec ↔ ∀ {B : BU} (F : BottSystem B) (M : Realization B)
      (w : M.Invariance) (P Q U : Base B) (s : StageData F M w P Q U), s.Coherent := by
  constructor
  · intro a B F M w P Q U s
    obtain ⟨z,h⟩ := a F M w P Q U
    exact s.coherent_iff.mpr (s.face_iff.mpr (z.face_iff.mp (z.coherent_iff.mp h)))
  · intro a B F M w P Q U
    obtain ⟨s,_⟩ := stageData_exists F M w P Q U
    exact ⟨s,a F M w P Q U s⟩

theorem StageData.coherent_iff_nested (s : StageData F M w P Q U)
    (k : DiagramTensor.Fast F (construction F M w).exhaustion) :
    s.Coherent ↔ DiagramTensor.nested (construction F M w) P Q U k :=
  s.coherent_iff.trans (s.face_iff.trans (DiagramTensor.nested_iff _ w P Q U k).symm)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec CategoryTheory.Limits Localization.Construction Outer
open Cones (constant)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Bounded
variable {B : BU} {F : BottSystem B} {M : Realization B}
    (C : Construction F M) (P Q U : Base B)
    (k : Fast F C.exhaustion)

lemma exit_cone {V W' Y : Base B} (a : Over (box F V W') Y) :
    W.Q.map (exitMap C k a) ≫ finish C k Y =
      W.Q.map (Functor.whiskerLeft k.index (outputs C V W').cone.ι) ≫
        constant.map ((resolved M C.day (box F V W')).iso.hom ≫
          C.day.e.functor.map (M.arrow a)) := by
  have e : exitMap C k a ≫ Functor.whiskerLeft (twice C k) (single C Y).cone.ι =
      Functor.whiskerLeft k.index (outputs C V W').cone.ι ≫
        (Functor.const Index).map (derived.map (M.map a)) := by
    apply NatTrans.ext
    funext i
    exact mapSquare M
      ((k.merge V W' (k.index.obj i)).thenMap (Filtration.push C.exhaustion a ((twice C k).obj i)))
      (inc C.exhaustion Y ((twice C k).obj i))
      (boxMap F (inc C.exhaustion V (k.index.obj i)) (inc C.exhaustion W' (k.index.obj i)))
      a (fun _ => rfl)
  rw [finish,← Category.assoc,← W.Q.map_comp,e,W.Q.map_comp,Category.assoc,
    ← Cones.constant_map,← constant.map_comp,resolvedNatural]

lemma nested_iff_finish :
    nested C P Q U k ↔
      left C P Q U k ≫ finish C k (cylinderBase (F := F) P Q U) =
      right C P Q U k ≫ finish C k (cylinderBase (F := F) P Q U) := by
  simp only [left,right,Category.assoc,exit_cone]
  rfl

variable {j l : Index ⥤ Index}

/-- Change the rate of a tower as a morphism of whole diagrams. -/
def shift (e : ∀ i, j.obj i ≤ l.obj i) (X : Reedy.Diagram) :
    j ⋙ X ⟶ l ⋙ X where
  app i := X.map (homOfLE (e i))
  naturality i i' f := by
    simp only [Functor.comp_map,← X.map_comp]
    congr 1

def shiftComparison (e : ∀ i, j.obj i ≤ l.obj i) :
    W.Q ⋙ stretch j ⟶ W.Q ⋙ stretch l where
  app X := W.Q.map (shift e X)
  naturality X Y f := by
    simp only [Functor.comp_map,stretch_map,← W.Q.map_comp]
    apply congrArg W.Q.map
    apply NatTrans.ext
    funext i
    exact (f.naturality (homOfLE (e i))).symm

lemma shift_natural (e : ∀ i, j.obj i ≤ l.obj i) {X Y : Reedy.Diagram}
    (f : W.Q.obj X ⟶ W.Q.obj Y) :
    (stretch j).map f ≫ W.Q.map (shift e Y) =
      W.Q.map (shift e X) ≫ (stretch l).map f := by
  have h := (natTransExtension (shiftComparison e)).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

lemma shift_cone (e : ∀ i, j.obj i ≤ l.obj i) {X : Reedy.Diagram} (c : Cocone X) :
    shift e X ≫ Functor.whiskerLeft l c.ι = Functor.whiskerLeft j c.ι := by
  apply NatTrans.ext
  funext i
  exact c.w (homOfLE (e i))

variable (m : Fast F C.exhaustion)
    (h : ∀ i, k.index.obj i ≤ m.index.obj i)

theorem twice_le (h : ∀ i, k.index.obj i ≤ m.index.obj i) (i : Index) :
    (twice C k).obj i ≤ (twice C m).obj i :=
  le_trans (h (k.index.obj i)) (leOfHom (m.index.map (homOfLE (h i))))

include h
lemma insertL_shift :
    insertL P Q U C k ≫ shift h (inputs C (box F P Q) U).diagram =
      insertL P Q U C m := by
  let _ := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  change (derived.map (M.map (k.merge P Q i)) ⊗ₘ derived.map (M.map (grow E U (k.grows i)))) ≫
    (derived.map (M.map (grow E (box F P Q) (h i))) ⊗ₘ derived.map (M.map (grow E U (h i)))) = _
  rw [tensorHom_comp_tensorHom,← derived.map_comp,← derived.map_comp,← M.compose,← M.compose]
  rfl

lemma insertR_shift :
    insertR P Q U C k ≫ shift h (inputs C P (box F Q U)).diagram =
      insertR P Q U C m := by
  let _ := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  change (derived.map (M.map (grow E P (k.grows i))) ⊗ₘ derived.map (M.map (k.merge Q U i))) ≫
    (derived.map (M.map (grow E P (h i))) ⊗ₘ derived.map (M.map (grow E (box F Q U) (h i)))) = _
  rw [tensorHom_comp_tensorHom,← derived.map_comp,← derived.map_comp,← M.compose,← M.compose]
  rfl

lemma exit_shift {V W' Y : Base B} (a : Over (box F V W') Y) :
    exitMap C k a ≫ shift (j := twice C k) (l := twice C m) (twice_le C k m h) (single C Y).diagram =
      shift h (outputs C V W').diagram ≫ exitMap C m a := by
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  exact mapSquare M
    ((k.merge V W' (k.index.obj i)).thenMap (Filtration.push E a ((twice C k).obj i)))
    (grow E Y (twice_le C k m h i))
    (boxMap F (grow E V (h i)) (grow E W' (h i)))
    ((m.merge V W' (m.index.obj i)).thenMap (Filtration.push E a ((twice C m).obj i))) (fun _ => rfl)

lemma left_shift :
    left C P Q U k ≫ W.Q.map (shift (j := twice C k) (l := twice C m) (twice_le C k m h)
      (single C (cylinderBase (F := F) P Q U)).diagram) = left C P Q U m := by
  rw [left,left,Category.assoc,Category.assoc,Category.assoc,← W.Q.map_comp,
    exit_shift C k m h,W.Q.map_comp,← Category.assoc ((stretch k.index).map _),
    shift_natural,Category.assoc,← Category.assoc (W.Q.map (insertL P Q U C k)),
    ← W.Q.map_comp,insertL_shift C P Q U k m h]

lemma right_shift :
    right C P Q U k ≫ W.Q.map (shift (j := twice C k) (l := twice C m) (twice_le C k m h)
      (single C (cylinderBase (F := F) P Q U)).diagram) = right C P Q U m := by
  rw [right,right,Category.assoc,Category.assoc,Category.assoc,Category.assoc,← W.Q.map_comp,
    exit_shift C k m h,W.Q.map_comp,← Category.assoc ((stretch k.index).map _),
    shift_natural,Category.assoc,← Category.assoc (W.Q.map (insertR P Q U C k)),
    ← W.Q.map_comp,insertR_shift C P Q U k m h]

omit h
lemma finish_shift {j : Index ⥤ Index} (e : ∀ i, (twice C k).obj i ≤ j.obj i)
    (Y : Base B) :
    W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram) ≫
      W.Q.map (Functor.whiskerLeft j (single C Y).cone.ι) ≫
        constant.map (resolved M C.day Y).iso.hom = finish C k Y := by
  rw [← Category.assoc,← W.Q.map_comp,shift_cone]
  rfl

theorem nested_of_delay {j : Index ⥤ Index} (e : ∀ i, (twice C k).obj i ≤ j.obj i)
    (eq : let Y := cylinderBase (F := F) P Q U
          let d := W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram)
          left C P Q U k ≫ d = right C P Q U k ≫ d) :
    nested C P Q U k := by
  apply (nested_iff_finish C P Q U k).mpr
  dsimp only at eq
  rw [← finish_shift C k e,← Category.assoc,eq,Category.assoc]

variable {C P Q U k}

lemma delayed_of_covered {j : Index ⥤ Index} (e : ∀ i, (twice C k).obj i ≤ j.obj i)
    (cover : ∀ i, Covered C.exhaustion (cylinderBase (F := F) P Q U) (j.obj i))
    (h : nested C P Q U k) :
    let Y := cylinderBase (F := F) P Q U
    let d := W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram)
    left C P Q U k ≫ d = right C P Q U k ≫ d := by
  let Y := cylinderBase (F := F) P Q U
  let a := Functor.whiskerLeft j (single C Y).cone.ι
  have ha (i) : IsIso (a.app i) := covered_iso M C.exhaustion (cover i)
  have : IsIso a := NatIso.isIso_of_isIso_app a
  apply (cancel_mono (W.Q.map a ≫ constant.map (resolved M C.day Y).iso.hom)).mp
  rw [Category.assoc,Category.assoc (right _ _ _ _ _)]
  unfold a
  rw [finish_shift]
  exact (nested_iff_finish _ _ _ _ _).mp h

open scoped unitInterval
lemma cylinder_covered (F : BottSystem B) (E : Exhaustion B)
    {P Q U : Base B} {i : Index}
    (p : Covered E P i) (q : Covered E Q i) (u : Covered E U i) :
    ∃ n, ∀ m, n ≤ m → Covered E (cylinderBase (F := F) P Q U) m := by
  have compact := (E.compact i).prod ((E.compact i).prod (E.compact i))
  obtain ⟨n,hn⟩ := E.captures _ (((isCompact_univ (X := I)).prod compact).image
    F.associator.continuous)
  refine ⟨n,fun m h x => E.mono h (hn ?_)⟩
  exact ⟨(x.1,P.f x.2.1,Q.f x.2.2.1,U.f x.2.2.2),
    ⟨Set.mem_univ _,p _,q _,u _⟩,rfl⟩

theorem delayed_on_parts (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (P Q U : Base B) (i : Index) (k : Fast F (construction F M w).exhaustion) :
    let C := construction F M w
    let E := C.exhaustion
    let A := part E P i
    let D := part E Q i
    let G := part E U i
    let Y := cylinderBase (F := F) A D G
    ∃ (j : Index ⥤ Index) (e : ∀ r, (twice C k).obj r ≤ j.obj r),
      left C A D G k ≫ W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram) =
      right C A D G k ≫ W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram) := by
  let C := construction F M w
  let E := C.exhaustion
  obtain ⟨n,hn⟩ := cylinder_covered F E (P := part E P i) (Q := part E Q i)
    (U := part E U i) (i := i) (fun x => x.property) (fun x => x.property) (fun x => x.property)
  have mono : Monotone (fun r => max ((twice C k).obj r) n) :=
    fun _ _ h => max_le_max (leOfHom ((twice C k).map (homOfLE h))) le_rfl
  refine ⟨mono.functor,fun _ => le_max_left _ _,?_⟩
  apply delayed_of_covered _ (fun _ => hn _ (le_max_right _ _))
  exact (nested_iff C w _ _ _ k).mpr ((presentedCoherence F M w).2.2 _ _ _
    (boundedPart F E P i) (boundedPart F E Q i) (boundedPart F E U i))

end Bounded

namespace Action
variable {D : DayModel} (K : Action D)
    {X X' Y Y' Z Z' : Reedy.Diagram}

def pairMaps (a : X ⟶ X') (b : Y ⟶ Y') : K.strict X Y ⟶ K.strict X' Y' :=
  Functor.whiskerRight (NatTrans.prod' a b) K.pair

lemma project_naturality (a : X ⟶ X') (b : Y ⟶ Y') :
    K.projectPair X Y ≫ K.pairMaps a b =
      (K.raw Y).map a ≫ (K.pass b).app X' ≫ K.projectPair X' Y' := by
  apply NatTrans.ext
  funext i
  change K.pair.map (CategoryTheory.Prod.mkHom (projection.app _) (𝟙 _)) ≫
      K.pair.map (CategoryTheory.Prod.mkHom (a.app i) (b.app i)) =
    K.pair.map (CategoryTheory.Prod.mkHom (replacement.map (a.app i)) (𝟙 _)) ≫
      K.pair.map (CategoryTheory.Prod.mkHom (𝟙 _) (b.app i)) ≫
        K.pair.map (CategoryTheory.Prod.mkHom (projection.app _) (𝟙 _))
  rw [← K.pair.map_comp,← K.pair.map_comp,← K.pair.map_comp]
  congr 1
  ext
  · exact ((projection.naturality (a.app i)).symm.trans
      (by simp))
  · simp

lemma remove_naturality (x : Good D X) (x' : Good D X') (y : Good D Y) (y' : Good D Y')
    (a : X ⟶ X') (b : Y ⟶ Y') :
    (K.remove x y).hom ≫ W.Q.map (K.pairMaps a b) =
      (K.act y).map (W.Q.map a) ≫ W.Q.map ((K.pass b).app X') ≫ (K.remove x' y').hom := by
  rw [act_map]
  change W.Q.map (K.projectPair X Y) ≫ _ = _ ≫ _ ≫ W.Q.map (K.projectPair X' Y')
  rw [← W.Q.map_comp,← W.Q.map_comp,← W.Q.map_comp,project_naturality]

lemma whisker_naturality (x : Good D X) (x' : Good D X') (z : Good D Z) (z' : Good D Z')
    (y : Good D Y) (y' : Good D Y') (a : X ⟶ X') (c : Z ⟶ Z') (b : Y ⟶ Y')
    (f : W.Q.obj X ⟶ W.Q.obj Z) (g : W.Q.obj X' ⟶ W.Q.obj Z')
    (h : W.Q.map a ≫ g = f ≫ W.Q.map c) :
    W.Q.map (K.pairMaps a b) ≫ K.whisker x' z' y' g =
      K.whisker x z y f ≫ W.Q.map (K.pairMaps c b) := by
  apply (cancel_epi (K.remove x y).hom).mp
  rw [whisker,whisker,reassoc_of% (K.remove_naturality x x' y y' a b),
    Iso.hom_inv_id_assoc,Category.assoc (K.remove x y).inv, Iso.hom_inv_id_assoc,Category.assoc ((K.act y).map f),remove_naturality K z z' y y',
    ← reassoc_of% (K.interchange y y' b g),← Category.assoc,← Functor.map_comp,h,Functor.map_comp,Category.assoc]

end Action

namespace Bounded
variable {B : BU} {F : BottSystem B} {M : Realization B}
    (C : Construction F M) {P P' Q Q' U U' : Base B}
    (a : Over P P') (b : Over Q Q') (c : Over U U')
    (k : Fast F C.exhaustion)

def singleMap : (single C P).diagram ⟶ (single C P').diagram where
  app i := derived.map (M.map (Filtration.push C.exhaustion a i))
  naturality i j f := mapSquare M (grow C.exhaustion P (leOfHom f))
    (Filtration.push C.exhaustion a j) (Filtration.push C.exhaustion a i)
    (grow C.exhaustion P' (leOfHom f)) (fun _ => rfl)

abbrev srcMap := sourceMap C.day M C.exhaustion C.closed a b
abbrev dstMap := targetMap F M C.exhaustion a b
abbrev triMap := (DiagramTensor.right C.day).pairMaps (srcMap C a b) (singleMap C c)
abbrev triMapR := (DiagramTensor.left C.day).pairMaps (srcMap C b c) (singleMap C a)
abbrev mixMap := (DiagramTensor.right C.day).pairMaps (dstMap C a b) (singleMap C c)
abbrev mixMapR := (DiagramTensor.left C.day).pairMaps (dstMap C b c) (singleMap C a)

lemma diag_nat :
    W.Q.map (srcMap C a b) ≫ C.diagrams P' Q' = C.diagrams P Q ≫ W.Q.map (dstMap C a b) :=
  Descent.natural C.interchange C.geometry C.closed C.rectification a b

lemma inner_nat :
    W.Q.map (triMap C a b c) ≫ innerL C P' Q' U' =
      innerL C P Q U ≫ W.Q.map (mixMap C a b c) :=
  (DiagramTensor.right C.day).whisker_naturality _ _ _ _ _ _ _ _ _ _ _ (diag_nat C a b)

lemma inner_natR :
    W.Q.map (triMapR C a b c) ≫ innerR C P' Q' U' =
      innerR C P Q U ≫ W.Q.map (mixMapR C a b c) :=
  (DiagramTensor.left C.day).whisker_naturality _ _ _ _ _ _ _ _ _ _ _ (diag_nat C b c)

lemma rebracket_nat :
    triMap C a b c ≫ rebracket P' Q' U' C = rebracket P Q U C ≫ triMapR C a b c := by
  let _ := C.day.tensor
  apply NatTrans.ext
  funext i
  exact associator_naturality ((singleMap C a).app i) ((singleMap C b).app i)
    ((singleMap C c).app i)

lemma insert_nat :
    mixMap C a b c ≫ insertL P' Q' U' C k =
      insertL P Q U C k ≫ Functor.whiskerLeft k.index (srcMap C (boxMap F a b) c) := by
  let _ := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  let j := k.index.obj i
  change (derived.map (M.map (boxMap F (Filtration.push E a i) (Filtration.push E b i))) ⊗ₘ
    derived.map (M.map (Filtration.push E c i))) ≫
    (derived.map (M.map (k.merge P' Q' i)) ⊗ₘ derived.map (M.map (grow E U' (k.grows i)))) =
    (derived.map (M.map (k.merge P Q i)) ⊗ₘ derived.map (M.map (grow E U (k.grows i)))) ≫
    (derived.map (M.map (Filtration.push E (boxMap F a b) j)) ⊗ₘ
      derived.map (M.map (Filtration.push E c j)))
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp only [← derived.map_comp,← M.compose]
  rfl

lemma insert_natR :
    mixMapR C a b c ≫ insertR P' Q' U' C k =
      insertR P Q U C k ≫ Functor.whiskerLeft k.index (srcMap C a (boxMap F b c)) := by
  let _ := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  let j := k.index.obj i
  change (derived.map (M.map (Filtration.push E a i)) ⊗ₘ
    derived.map (M.map (boxMap F (Filtration.push E b i) (Filtration.push E c i)))) ≫
    (derived.map (M.map (grow E P' (k.grows i))) ⊗ₘ derived.map (M.map (k.merge Q' U' i))) =
    (derived.map (M.map (grow E P (k.grows i))) ⊗ₘ derived.map (M.map (k.merge Q U i))) ≫
    (derived.map (M.map (Filtration.push E a j)) ⊗ₘ
      derived.map (M.map (Filtration.push E (boxMap F b c) j)))
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp only [← derived.map_comp,← M.compose]
  rfl

abbrev cylinderTowerMap := singleMap C (cylinderMap F a b c)
abbrev windowMap := Functor.whiskerLeft (twice C k) (cylinderTowerMap C a b c)

lemma exit_nat :
    Functor.whiskerLeft k.index (dstMap C (boxMap F a b) c) ≫
      exitMap C k (assocLeft F P' Q' U') =
    exitMap C k (assocLeft F P Q U) ≫ windowMap C a b c k := by
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  let j := k.index.obj i
  let l := (twice C k).obj i
  exact mapSquare M (boxMap F (Filtration.push E (boxMap F a b) j) (Filtration.push E c j))
    ((k.merge (box F P' Q') U' j).thenMap (Filtration.push E (assocLeft F P' Q' U') l))
    ((k.merge (box F P Q) U j).thenMap (Filtration.push E (assocLeft F P Q U) l))
    (Filtration.push E (cylinderMap F a b c) l) (fun _ => rfl)

lemma exit_natR :
    Functor.whiskerLeft k.index (dstMap C a (boxMap F b c)) ≫
      exitMap C k (assocRight F P' Q' U') =
    exitMap C k (assocRight F P Q U) ≫ windowMap C a b c k := by
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  let j := k.index.obj i
  let l := (twice C k).obj i
  exact mapSquare M (boxMap F (Filtration.push E a j) (Filtration.push E (boxMap F b c) j))
    ((k.merge P' (box F Q' U') j).thenMap (Filtration.push E (assocRight F P' Q' U') l))
    ((k.merge P (box F Q U) j).thenMap (Filtration.push E (assocRight F P Q U) l))
    (Filtration.push E (cylinderMap F a b c) l) (fun _ => rfl)

lemma outer_nat :
    W.Q.map (Functor.whiskerLeft k.index (srcMap C a b)) ≫
      (stretch k.index).map (C.diagrams P' Q') =
    (stretch k.index).map (C.diagrams P Q) ≫ W.Q.map (Functor.whiskerLeft k.index (dstMap C a b)) := by
  rw [← stretch_map,← stretch_map,← Functor.map_comp,diag_nat,Functor.map_comp]

lemma left_nat :
    W.Q.map (triMap C a b c) ≫ left C P' Q' U' k =
      left C P Q U k ≫ W.Q.map (windowMap C a b c k) := by
  simp only [left,Category.assoc]
  rw [reassoc_of% (inner_nat C a b c),← Category.assoc (W.Q.map (mixMap C a b c)),
    ← W.Q.map_comp,insert_nat,W.Q.map_comp,Category.assoc,
    reassoc_of% (outer_nat C (boxMap F a b) c k),← W.Q.map_comp,exit_nat,W.Q.map_comp]

lemma right_nat :
    W.Q.map (triMap C a b c) ≫ right C P' Q' U' k =
      right C P Q U k ≫ W.Q.map (windowMap C a b c k) := by
  simp only [right,Category.assoc]
  rw [← Category.assoc,← W.Q.map_comp,rebracket_nat,W.Q.map_comp,Category.assoc,
    reassoc_of% (inner_natR C a b c),← Category.assoc (W.Q.map (mixMapR C a b c)),
    ← W.Q.map_comp,insert_natR,W.Q.map_comp,Category.assoc,
    reassoc_of% (outer_nat C a (boxMap F b c) k),← W.Q.map_comp,exit_natR,W.Q.map_comp]

lemma delayed_natural {j : Index ⥤ Index} (e : ∀ i, (twice C k).obj i ≤ j.obj i)
    (eq : let Y := cylinderBase (F := F) P Q U
          let d := W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram)
          left C P Q U k ≫ d = right C P Q U k ≫ d) :
    let Y := cylinderBase (F := F) P' Q' U'
    let d := W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram)
    W.Q.map (triMap C a b c) ≫ left C P' Q' U' k ≫ d =
      W.Q.map (triMap C a b c) ≫ right C P' Q' U' k ≫ d := by
  dsimp only at eq ⊢
  have s := shift_natural (j := twice C k) (l := j) e (W.Q.map (cylinderTowerMap C a b c))
  rw [stretch_map,stretch_map] at s
  rw [reassoc_of% (left_nat C a b c k),reassoc_of% (right_nat C a b c k),windowMap,
    s,← Category.assoc,eq,Category.assoc]

lemma capped_inc_iso (M : Realization B) (E : Exhaustion B) (P : Base B)
    {i r : Index} (h : r ≤ i) :
    IsIso (derived.map (M.map (Filtration.push E (inc E P i) r))) := by
  let back : Over (part E P r) (part E (part E P i) r) :=
    ⟨⟨fun x => ⟨⟨x.val,E.mono h x.property⟩,x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,fun _ => rfl⟩
  exact ⟨derived.map (M.map back),retraction M _ _ (fun _ => rfl),
    retraction M _ _ (fun _ => rfl)⟩

lemma triMap_iso (P Q U : Base B) (i : Index) (p : Index ⥤ Index)
    (hp : ∀ r, p.obj r ≤ i) :
    IsIso ((stretch p).map (W.Q.map
      (triMap C (inc C.exhaustion P i) (inc C.exhaustion Q i) (inc C.exhaustion U i)))) := by
  let _ := C.day.tensor
  rw [stretch_map]
  suffices hh : IsIso (Functor.whiskerLeft p (triMap C (inc C.exhaustion P i) (inc C.exhaustion Q i) (inc C.exhaustion U i))) by infer_instance
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro r
  let E := C.exhaustion
  let f := fun V => derived.map (M.map (Filtration.push E (inc E V i) (p.obj r)))
  have hf (V) : IsIso (f V) := capped_inc_iso M E V (hp r)
  change IsIso ((f P ⊗ₘ f Q) ⊗ₘ f U)
  infer_instance

theorem delayed_prefix (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (P Q U : Base B) (i : Index) (k : Fast F (construction F M w).exhaustion) :
    let C := construction F M w
    let Y := cylinderBase (F := F) P Q U
    ∃ (j : Index ⥤ Index) (e : ∀ r, (twice C k).obj r ≤ j.obj r),
      ∀ p : Index ⥤ Index, (∀ r, p.obj r ≤ i) →
        let d := W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram)
        (stretch p).map (left C P Q U k ≫ d) =
        (stretch p).map (right C P Q U k ≫ d) := by
  let C := construction F M w
  let E := C.exhaustion
  obtain ⟨j,e,h⟩ := delayed_on_parts F M w P Q U i k
  refine ⟨j,e,fun p hp => ?_⟩
  have hn := delayed_natural C (inc E P i) (inc E Q i) (inc E U i) k e h
  have := triMap_iso C P Q U i p hp
  apply (cancel_epi ((stretch p).map (W.Q.map
    (triMap C (inc E P i) (inc E Q i) (inc E U i))))).mp
  rw [← Functor.map_comp,← Functor.map_comp,hn]

lemma dominate (j : Index → Index ⥤ Index) (length : Index → Index) :
    ∃ l : Index ⥤ Index, ∀ i r, i ≤ length r → (j i).obj r ≤ l.obj r := by
  let b (r : Index) := (Finset.range ((length r).down + 1)).sup
    (fun n => ((j ⟨n⟩).obj r).down)
  let d (r : Index) : Index :=
    ⟨(Finset.range (r.down + 1)).sup (fun n => b ⟨n⟩)⟩
  have mono : Monotone d := by
    intro r s h
    exact Finset.sup_mono (f := fun n => b ⟨n⟩) (Finset.range_mono (Nat.succ_le_succ (show r.down ≤ s.down from h)))
  refine ⟨mono.functor,fun i r hi => ?_⟩
  change ((j i).obj r).down ≤ (d r).down
  exact le_trans (b := b r)
    (Finset.le_sup (f := fun n => ((j ⟨n⟩).obj r).down)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (show i.down ≤ (length r).down from hi))))
    (Finset.le_sup (f := fun n => b ⟨n⟩) (Finset.mem_range.mpr (Nat.lt_succ_self r.down)))

lemma shift_factor {s j l : Index ⥤ Index} (e : ∀ i, s.obj i ≤ j.obj i)
    (f : ∀ i, s.obj i ≤ l.obj i) (p : Index ⥤ Index)
    (g : ∀ r, j.obj (p.obj r) ≤ l.obj (p.obj r)) (X : Reedy.Diagram) :
    (stretch p).map (W.Q.map (shift (j := s) (l := j) e X)) ≫
      W.Q.map (shift (j := p ⋙ j) (l := p ⋙ l) g X) =
    (stretch p).map (W.Q.map (shift (j := s) (l := l) f X)) := by
  rw [stretch_map,stretch_map,← W.Q.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  change X.map (homOfLE (e (p.obj i))) ≫ X.map (homOfLE (g i)) =
    X.map (homOfLE (f (p.obj i)))
  rw [← X.map_comp]
  congr 1

/-- A single delay works on all intervals with a prescribed finite
upper bound depending on their starting index. In particular we can
cover every transition, with arbitrarily large overlaps. -/
theorem delayed_intervals (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (P Q U : Base B) (k : Fast F (construction F M w).exhaustion) (bound : Index → Index) :
    let C := construction F M w
    let Y := cylinderBase (F := F) P Q U
    ∃ (j : Index ⥤ Index) (e : ∀ r, (twice C k).obj r ≤ j.obj r),
      ∀ (i : Index) (p : Index ⥤ Index), (∀ r, p.obj r ≤ i) → (∀ r, i ≤ bound (p.obj r)) →
        let d := W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram)
        (stretch p).map (left C P Q U k ≫ d) =
        (stretch p).map (right C P Q U k ≫ d) := by
  let C := construction F M w
  let Y := cylinderBase (F := F) P Q U
  choose j e h using fun i => delayed_prefix F M w P Q U i k
  obtain ⟨l,hl⟩ := dominate j bound
  let f := fun r => (e (bound r) r).trans (hl (bound r) r le_rfl)
  refine ⟨l,f,fun i p hp hi => ?_⟩
  have eq := h i p hp
  dsimp only at eq ⊢
  rw [Functor.map_comp,Functor.map_comp] at eq ⊢
  have fac := shift_factor (s := twice C k) (j := j i) (l := l) (e i) f p
    (fun r => hl i (p.obj r) (hi r)) (single C Y).diagram
  rw [← fac,← Category.assoc,eq,Category.assoc]


lemma stretch_id {X Y : Reedy.Diagram} (f : W.Q.obj X ⟶ W.Q.obj Y) :
    (stretch (𝟭 Index)).map f = f := by
  let a : W.Q ⋙ stretch (𝟭 Index) ⟶ W.Q ⋙ 𝟭 _ := {
    app := fun _ => 𝟙 _
    naturality := by
      intro A B u
      simp only [Functor.comp_map,stretch_map,Category.comp_id,Category.id_comp]
      rfl }
  have h := (natTransExtension a).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

lemma detect_stretched {p : Index ⥤ Index} (hp : ∀ i, i ≤ p.obj i)
    {X : Reedy.Diagram} {Y : Sp.{0}} (f g : W.Q.obj X ⟶ constant.obj (orthQ.obj Y))
    (eq : (stretch p).map f = (stretch p).map g) : f = g := by
  have a := shift_natural (j := 𝟭 Index) (l := p) hp (Y := (Functor.const Index).obj Y) f
  have b := shift_natural (j := 𝟭 Index) (l := p) hp (Y := (Functor.const Index).obj Y) g
  have hs : IsIso (W.Q.map (shift (j := 𝟭 Index) (l := p) hp ((Functor.const Index).obj Y))) := by
    have : IsIso (shift (j := 𝟭 Index) (l := p) hp ((Functor.const Index).obj Y)) := by
      exact (show IsIso (𝟙 ((Functor.const Index).obj Y)) by infer_instance)
    infer_instance
  rw [stretch_id,eq] at a
  rw [stretch_id] at b
  exact (cancel_mono (W.Q.map (shift (j := 𝟭 Index) (l := p) hp ((Functor.const Index).obj Y)))).mp
    (a.trans b.symm)

lemma detect_constant {p : Index ⥤ Index} (hp : ∀ i, i ≤ p.obj i)
    {X : Reedy.Diagram} {Y : SH} (f g : W.Q.obj X ⟶ constant.obj Y)
    (eq : (stretch p).map f = (stretch p).map g) : f = g := by
  obtain ⟨Z,rfl⟩ := (objEquiv orthWeak).surjective Y
  exact detect_stretched hp (Y := Z) f g eq

theorem coherent_of_stretched {F : BottSystem B} {M : Realization B}
    {w : M.Invariance} {P Q U : Base B} (s : StageData F M w P Q U)
    (k : Fast F (construction F M w).exhaustion)
    {p j : Index ⥤ Index} (hp : ∀ i, i ≤ p.obj i)
    (e : ∀ r, (twice (construction F M w) k).obj r ≤ j.obj r)
    (eq : let C := construction F M w
          let Y := cylinderBase (F := F) P Q U
          let d := W.Q.map (shift (j := twice C k) (l := j) e (single C Y).diagram)
          (stretch p).map (left C P Q U k ≫ d) =
          (stretch p).map (right C P Q U k ≫ d)) : s.Coherent := by
  let C := construction F M w
  let Y := cylinderBase (F := F) P Q U
  apply (s.coherent_iff_nested k).mpr
  apply (nested_iff_finish C P Q U k).mpr
  apply detect_constant hp
  dsimp only at eq
  rw [← finish_shift C k e,← Category.assoc,← Category.assoc (right C P Q U k),
    Functor.map_comp,Functor.map_comp (stretch p) (right C P Q U k ≫ _),eq]

end Bounded
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.SequentialModel
open Filtration Filtration.Reedy OrthogonalComparison ConvolutionSpec OrthogonalSpec
open CategoryTheory.MorphismProperty
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {A : Type*} [Category* A] [HasPushouts A]
  (R : MorphismProperty A) [HasFactorization R.llp R]
  {X Y : Index ⥤ A} (f : X ⟶ Y)

abbrev Stage (n : ℕ) := MapFactorizationData R.llp R (f.app ⟨n⟩)

def advance {n : ℕ} (s : Stage R f n) :=
  factorizationData R.llp R
    (pushout.desc (s.p ≫ Y.map (TelescopeSpec.step ⟨n⟩)) (f.app (next ⟨n⟩))
      (show s.i ≫ _ = X.map (TelescopeSpec.step ⟨n⟩) ≫ _ by rw [← Category.assoc,s.fac,f.naturality]))

def stages : ∀ n, Stage R f n
  | 0 => factorizationData R.llp R (f.app ⟨0⟩)
  | n+1 =>
    let s := stages n
    let a := advance R f s
    { Z := a.Z
      i := pushout.inr s.i (X.map (TelescopeSpec.step ⟨n⟩)) ≫ a.i
      p := a.p
      fac := by rw [Category.assoc,a.fac,pushout.inr_desc]; rfl
      hi := R.llp.comp_mem _ _ (R.llp.pushout_inr _ _ s.hi) a.hi
      hp := a.hp }

def link (n : ℕ) : (stages R f n).Z ⟶ (stages R f (n+1)).Z :=
  pushout.inl _ _ ≫ (advance R f (stages R f n)).i

def middle : Index ⥤ A :=
  (show Monotone (ULift.down : Index → ℕ) from fun _ _ h => h).functor ⋙
    CategoryTheory.Functor.ofSequence (link R f)

lemma middle_step (i : Index) : (middle R f).map (TelescopeSpec.step i) = link R f i.down :=
  CategoryTheory.Functor.ofSequence_map_homOfLE_succ (link R f) i.down

def first : X ⟶ middle R f where
  app i := (stages R f i.down).i
  naturality := by
    obtain ⟨a,_⟩ := Triangles.additive.{0}
    apply Telescope.natural (F := X) (G := middle R f) (fun i => (stages R f i.down).i)
    rintro ⟨n⟩
    rw [middle_step]
    exact (pushout.condition_assoc
      (advance R f (stages R f n)).i).symm

def last : middle R f ⟶ Y where
  app i := (stages R f i.down).p
  naturality := by
    obtain ⟨a,_⟩ := Triangles.additive.{0}
    apply Telescope.natural
    rintro ⟨n⟩
    rw [middle_step]
    let s := stages R f n
    let t := advance R f s
    change (pushout.inl _ _ ≫ t.i) ≫ t.p = s.p ≫ Y.map (TelescopeSpec.step ⟨n⟩)
    rw [Category.assoc,t.fac,pushout.inl_desc]

lemma first_llp : (R.functorCategory Index).llp (first R f) := by
  intro U V p hp
  constructor
  intro a b sq
  let T (n : ℕ) := {l : (stages R f n).Z ⟶ U.obj ⟨n⟩ //
      (stages R f n).i ≫ l = a.app ⟨n⟩ ∧ l ≫ p.app ⟨n⟩ = b.app ⟨n⟩}
  have start : Nonempty (T 0) := by
    have q : CommSq (a.app ⟨0⟩) (stages R f 0).i (p.app ⟨0⟩) (b.app ⟨0⟩) :=
      ⟨NatTrans.congr_app sq.w ⟨0⟩⟩
    have := (stages R f 0).hi _ (hp ⟨0⟩)
    exact ⟨⟨q.lift,q.fac_left,q.fac_right⟩⟩
  have go (n : ℕ) (l : T n) :
      ∃ y : T (n+1), link R f n ≫ y.val = l.val ≫ U.map (TelescopeSpec.step ⟨n⟩) := by
    let u := TelescopeSpec.step (⟨n⟩ : Index)
    let s := stages R f n
    let t := advance R f s
    let d := pushout.desc (l.val ≫ U.map u) (a.app (next ⟨n⟩))
      (show s.i ≫ _ = X.map u ≫ _ by rw [← Category.assoc,l.property.1,a.naturality])
    have q : CommSq d t.i (p.app (next ⟨n⟩)) (b.app (next ⟨n⟩)) := by
      constructor
      dsimp only [d,u]
      apply pushout.hom_ext
      · rw [← Category.assoc,pushout.inl_desc,Category.assoc,p.naturality,
          ← Category.assoc,l.property.2,← b.naturality,middle_step]
        exact Category.assoc (pushout.inl s.i (X.map u)) t.i (b.app (next ⟨n⟩))
      · rw [← Category.assoc,pushout.inr_desc,← Category.assoc]
        exact NatTrans.congr_app sq.w (next ⟨n⟩)
    have := t.hi _ (hp (next ⟨n⟩))
    exact ⟨⟨q.lift,(Category.assoc _ _ _).trans
      ((congrArg (pushout.inr s.i (X.map u) ≫ ·) q.fac_left).trans (pushout.inr_desc _ _ _)),
      q.fac_right⟩,(Category.assoc _ _ _).trans
      ((congrArg (pushout.inl s.i (X.map u) ≫ ·) q.fac_left).trans (pushout.inl_desc _ _ _))⟩
  let l : ∀ n, T n := Nat.rec (motive := T) start.some (fun n x => (go n x).choose)
  let g : middle R f ⟶ U := {
    app := fun i => (l i.down).val
    naturality := by
      obtain ⟨add,_⟩ := Triangles.additive.{0}
      apply Telescope.natural (F := middle R f) (G := U) (fun i => (l i.down).val)
      intro i
      rw [middle_step]
      exact (go i.down (l i.down)).choose_spec }
  exact ⟨⟨⟨g,NatTrans.ext (funext fun i => (l i.down).property.1),
    NatTrans.ext (funext fun i => (l i.down).property.2)⟩⟩⟩

theorem factor :
    ∃ (Z : Index ⥤ A) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      (R.functorCategory Index).llp i ∧ (R.llp.functorCategory Index) i ∧
      (R.functorCategory Index) p :=
  ⟨_,first R f,last R f,NatTrans.ext (funext fun i => (stages R f i.down).fac),
    first_llp R f,fun i => (stages R f i.down).hi,fun i => (stages R f i.down).hp⟩
end

section
variable (A : Type*) [Category* A] [ModelCategory A]

local instance seqFib : CategoryWithFibrations (Index ⥤ A) :=
  ⟨(fibrations A).functorCategory Index⟩
local instance seqCof : CategoryWithCofibrations (Index ⥤ A) :=
  ⟨((trivialFibrations A).functorCategory Index).llp⟩
local instance seqWeak : CategoryWithWeakEquivalences (Index ⥤ A) :=
  ⟨(weakEquivalences A).functorCategory Index⟩

lemma seqTwo : (weakEquivalences (Index ⥤ A)).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg i := (weakEquivalences A).comp_mem _ _ (hf i) (hg i)
  of_precomp _ _ hf h i := (weakEquivalences A).of_precomp _ _ (hf i) (h i)
  of_postcomp _ _ hg h i := (weakEquivalences A).of_postcomp _ _ (hg i) (h i)

lemma seqFactor {X Y : Index ⥤ A} (f : X ⟶ Y) :
    ∃ (Z : Index ⥤ A) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      (fibrations (Index ⥤ A)).llp i ∧ trivialCofibrations (Index ⥤ A) i ∧
      fibrations (Index ⥤ A) p := by
  have eq := llp_eq_of_wfs (trivialCofibrations A) (fibrations A)
  have : HasFactorization (fibrations A).llp (fibrations A) := by rw [eq]; infer_instance
  obtain ⟨Z,i,p,h,hi,hj,hp⟩ := factor (fibrations A) f
  rw [eq] at hj
  exact ⟨Z,i,p,h,hi,⟨fun _ _ q hq => hi q (fun r => (hq r).1),fun r => (hj r).2⟩,hp⟩

lemma seqFactorCof : HasFactorization (cofibrations (Index ⥤ A)) (trivialFibrations (Index ⥤ A)) where
  nonempty_mapFactorizationData f := by
    have eq := llp_eq_of_wfs (cofibrations A) (trivialFibrations A)
    have : HasFactorization (trivialFibrations A).llp (trivialFibrations A) := by
      rw [eq]; infer_instance
    obtain ⟨Z,i,p,h,hi,_,hp⟩ := factor (trivialFibrations A) f
    exact ⟨⟨Z,i,p,h,hi,fun r => (hp r).1,fun r => (hp r).2⟩⟩

lemma seqFactorFib : HasFactorization (trivialCofibrations (Index ⥤ A)) (fibrations (Index ⥤ A)) where
  nonempty_mapFactorizationData f := by
    obtain ⟨Z,i,p,h,_,hi,hp⟩ := seqFactor A f
    exact ⟨⟨Z,i,p,h,hi,hp⟩⟩

/-- The direct Reedy structure, with pointwise weak equivalences and fibrations. -/
@[instance_reducible] def modelStructure : ModelCategory (Index ⥤ A) := by
  let := seqTwo A
  let := seqFactorCof A
  let := seqFactorFib A
  let : (cofibrations (Index ⥤ A)).IsStableUnderRetracts :=
    llp_isStableUnderRetracts _
  let : (weakEquivalences (Index ⥤ A)).IsStableUnderRetracts := by
    change ((weakEquivalences A).functorCategory Index).IsStableUnderRetracts
    infer_instance
  let : (fibrations (Index ⥤ A)).IsStableUnderRetracts := by
    change ((fibrations A).functorCategory Index).IsStableUnderRetracts
    infer_instance
  have wf : IsWeakFactorizationSystem (cofibrations (Index ⥤ A)) (trivialFibrations (Index ⥤ A)) := by
    apply IsWeakFactorizationSystem.mk'
    intro X Y U V i p hi hp
    exact hi p (fun r => ⟨hp.1 r,hp.2 r⟩)
  have wf' : IsWeakFactorizationSystem (trivialCofibrations (Index ⥤ A)) (fibrations (Index ⥤ A)) := by
    apply IsWeakFactorizationSystem.mk'
    intro X Y U V i p hi hp
    obtain ⟨Z,u,v,h,hu,hu',hv⟩ := seqFactor A i
    have hv' := (weakEquivalences (Index ⥤ A)).of_precomp u v hu'.2 (h.symm ▸ hi.2)
    have : HasLiftingProperty i v := hi.1 v (fun r => ⟨hv r,hv' r⟩)
    exact (of_retract (RetractArrow.ofLeftLiftingProperty h) hu) p hp
  exact ModelCategory.mk' _
end

section
variable {A : Type*} [Category* A] [ModelCategory A]
local instance : ModelCategory (Index ⥤ A) := modelStructure A

lemma FreeSource.cof {X : Index ⥤ A} (h : FreeSource X) : IsCofibrant X := by
  rw [isCofibrant_iff,cofibration_iff]
  change ((trivialFibrations A).functorCategory Index).llp _
  intro U V p hp
  constructor
  intro a b sq
  let T (i : Index) := {l : X.obj i ⟶ U.obj i // l ≫ p.app i = b.app i}
  have start : Nonempty (T ⟨0⟩) := by
    have := h.obj ⟨0⟩
    obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (hp ⟨0⟩)
    have q : CommSq (initial.to _) (initial.to _) (p.app ⟨0⟩) (b.app ⟨0⟩) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨⟨q.lift,q.fac_right⟩⟩
  have go (i : Index) (l : T i) : ∃ y : T (next i),
      X.map (TelescopeSpec.step i) ≫ y.val = l.val ≫ U.map (TelescopeSpec.step i) := by
    have := h.step i
    obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp (hp (next i))
    have q : CommSq (l.val ≫ U.map (TelescopeSpec.step i)) (X.map (TelescopeSpec.step i))
        (p.app (next i)) (b.app (next i)) := by
      constructor
      rw [Category.assoc,p.naturality,← Category.assoc,l.property,b.naturality]
    exact ⟨⟨q.lift,q.fac_right⟩,q.fac_left⟩
  let l : ∀ n : ℕ, T ⟨n⟩ := Nat.rec (motive := fun n => T ⟨n⟩) start.some
    (fun n x => (go ⟨n⟩ x).choose)
  let g : X ⟶ U := {
    app := fun i => (l i.down).val
    naturality := by
      obtain ⟨add,_⟩ := Triangles.additive.{0}
      apply Telescope.natural (F := X) (G := U) (fun i => (l i.down).val)
      intro i
      exact (go i (l i.down)).choose_spec }
  exact ⟨⟨⟨g,initialIsInitial.hom_ext _ _,NatTrans.ext (funext fun i => (l i.down).property)⟩⟩⟩

lemma FreeSource.map {X : Index ⥤ A} (h : FreeSource X) {i j : Index} (u : i ⟶ j) :
    Cofibration (X.map u) := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  have e : i ≤ j := leOfHom u
  induction j, e using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim u (𝟙 _),X.map_id]
    infer_instance
  | succ j h' ih =>
    let t : (⟨i⟩ : Index) ⟶ ⟨j⟩ := homOfLE h'
    have := ih t
    have := h.step ⟨j⟩
    erw [Subsingleton.elim u (t ≫ TelescopeSpec.step ⟨j⟩),X.map_comp]
    infer_instance

lemma FreeSource.reindex {X : Index ⥤ A} (h : FreeSource X) (p : Index ⥤ Index) :
    FreeSource (p ⋙ X) :=
  ⟨fun i => h.obj (p.obj i),fun i => h.map (p.map (TelescopeSpec.step i))⟩

theorem free_source (X : Index ⥤ A) :
    ∃ (Z : Index ⥤ A) (q : Z ⟶ X), FreeSource Z ∧ WeakEquivalence q := by
  let R := trivialFibrations A
  have eq : R.llp = cofibrations A := llp_eq_of_wfs (cofibrations A) R
  have : HasFactorization R.llp R := by rw [eq]; exact ModelCategory.cm5b
  let f := (Functor.isInitialConst Index (initialIsInitial (C := A))).to X
  refine ⟨middle R f,last R f,⟨?_,?_⟩,?_⟩
  · intro i
    erw [isCofibrant_iff_of_isInitial (stages R f i.down).i initialIsInitial,cofibration_iff,← eq]
    exact (stages R f i.down).hi
  · intro i
    rw [middle_step]
    let s := stages R f i.down
    let t := advance R f s
    have hi : Cofibration t.i := by rw [cofibration_iff,← eq]; exact t.hi
    change Cofibration (pushout.inl s.i (𝟙 _) ≫ t.i)
    infer_instance
  · rw [weakEquivalence_iff]
    exact fun i => (stages R f i.down).hp.2

abbrev pre (p : Index ⥤ Index) := (Functor.whiskeringLeft Index Index A).obj p

lemma fib_pre (p : Index ⥤ Index) {X Y : Index ⥤ A} (f : X ⟶ Y) [Fibration f] :
    Fibration ((pre p).map f) := by
  rw [fibration_iff]
  exact fun i => (mem_fibrations f) (p.obj i)

lemma fibrant_pre (p : Index ⥤ Index) (Y : Index ⥤ A) [IsFibrant Y] : IsFibrant (p ⋙ Y) := by
  let t := Functor.isTerminalConst Index (terminalIsTerminal (C := A))
  have := (isFibrant_iff_of_isTerminal (t.from Y) t).mp (by infer_instance)
  exact (isFibrant_iff_of_isTerminal ((pre p).map (t.from Y)) t).mpr (fib_pre p _)

def pathPre (p : Index ⥤ Index) {Y : Index ⥤ A} (J : PathObject Y) : PathObject (p ⋙ Y) where
  toPrepathObject := J.toPrepathObject.map (pre p)
  weakEquivalence_ι := by
    rw [weakEquivalence_iff]
    exact fun i => (mem_weakEquivalences J.ι) (p.obj i)

lemma good_pre (p : Index ⥤ Index) {Y : Index ⥤ A} (J : PathObject Y) [J.IsGood] :
    (pathPre p J).IsGood := by
  let F := pre (A := A) p
  have e : (pathPre p J).p = F.map J.p ≫ prodComparison F Y Y := by
    apply prod.hom_ext
    · erw [Category.assoc,prodComparison_fst,← F.map_comp,J.p_fst,PrepathObject.p_fst]
      rfl
    · erw [Category.assoc,prodComparison_snd,← F.map_comp,J.p_snd,PrepathObject.p_snd]
      rfl
  constructor
  rw [e]
  have := fib_pre p J.p
  have : IsIso (prodComparison F Y Y) := by unfold F pre; infer_instance
  infer_instance

/-- A path object relative to the pair of endpoints, in the diagram category. -/
structure Tracks {Y : Index ⥤ A} (J : PathObject Y) where
  E : Index ⥤ A
  fst : E ⟶ J.P
  snd : E ⟶ J.P
  fib : Fibration fst
  weak : WeakEquivalence fst
  fib' : Fibration snd
  weak' : WeakEquivalence snd
  e₀ : fst ≫ J.p₀ = snd ≫ J.p₀
  e₁ : fst ≫ J.p₁ = snd ≫ J.p₁
  pair : Fibration (pullback.lift fst snd
    (show fst ≫ J.p = snd ≫ J.p by
      apply prod.hom_ext <;> simp only [Category.assoc,PrepathObject.p_fst,
        PrepathObject.p_snd,e₀,e₁]))

theorem tracks_exist {Y : Index ⥤ A} (J : PathObject Y) [J.IsGood] :
    Nonempty (Tracks J) := by
  let d := pullback.lift (𝟙 J.P) (𝟙 J.P) (show 𝟙 _ ≫ J.p = 𝟙 _ ≫ J.p from rfl)
  let a := factorizationData (trivialCofibrations _) (fibrations _) d
  let s := a.p ≫ pullback.fst J.p J.p
  let t := a.p ≫ pullback.snd J.p J.p
  have es : a.i ≫ s = 𝟙 _ := by rw [← Category.assoc,a.fac]; exact pullback.lift_fst _ _ _
  have et : a.i ≫ t = 𝟙 _ := by rw [← Category.assoc,a.fac]; exact pullback.lift_snd _ _ _
  have eq : s ≫ J.p = t ≫ J.p := by simp only [s,t,Category.assoc,pullback.condition]
  refine ⟨⟨a.Z,s,t,by unfold s; infer_instance,weakEquivalence_of_precomp_of_fac es,
    by unfold t; infer_instance,weakEquivalence_of_precomp_of_fac et,?_,?_,?_⟩⟩
  · simpa only [Category.assoc,PrepathObject.p_fst] using congrArg (· ≫ prod.fst) eq
  · simpa only [Category.assoc,PrepathObject.p_snd] using congrArg (· ≫ prod.snd) eq
  · rw [show pullback.lift s t eq = a.p by apply pullback.hom_ext <;> simp [s,t]]
    infer_instance

namespace Tracks
variable {Y : Index ⥤ A} {J : PathObject Y} (K : Tracks J)
    {B C : A} {i j : Index}

def Across (a b : B ⟶ J.P.obj i) : Prop :=
  ∃ w : B ⟶ K.E.obj i, w ≫ K.fst.app i = a ∧ w ≫ K.snd.app i = b

def Close : (B ⟶ J.P.obj i) → (B ⟶ J.P.obj i) → Prop :=
  Relation.ReflTransGen K.Across

lemma forward (u : i ⟶ j) {a b : B ⟶ J.P.obj i} (h : K.Close a b) :
    K.Close (a ≫ J.P.map u) (b ≫ J.P.map u) := by
  induction h with
  | refl => exact .refl
  | tail _ m ih =>
    obtain ⟨w,rfl,rfl⟩ := m
    exact .tail ih ⟨w ≫ K.E.map u,by rw [Category.assoc,K.fst.naturality,Category.assoc],
      by rw [Category.assoc,K.snd.naturality,Category.assoc]⟩

lemma endpoints {a b : B ⟶ J.P.obj i} (h : K.Close a b) :
    a ≫ J.p₀.app i = b ≫ J.p₀.app i ∧ a ≫ J.p₁.app i = b ≫ J.p₁.app i := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | tail _ m ih =>
    obtain ⟨w,rfl,rfl⟩ := m
    exact ⟨ih.1.trans (by rw [Category.assoc,Category.assoc]; exact congrArg (w ≫ ·) (NatTrans.congr_app K.e₀ i)),
      ih.2.trans (by rw [Category.assoc,Category.assoc]; exact congrArg (w ≫ ·) (NatTrans.congr_app K.e₁ i))⟩

lemma adjust (u : B ⟶ C) [Cofibration u] (a : C ⟶ J.P.obj i) {b : B ⟶ J.P.obj i}
    (h : K.Close (u ≫ a) b) : ∃ c, K.Close a c ∧ u ≫ c = b := by
  have hf : Fibration (K.fst.app i) := (fibration_iff _).mpr (((fibration_iff _).mp K.fib) i)
  have hw : WeakEquivalence (K.fst.app i) :=
    (weakEquivalence_iff _).mpr (((weakEquivalence_iff _).mp K.weak) i)
  induction h with
  | refl => exact ⟨a,.refl,rfl⟩
  | tail _ m ih =>
    obtain ⟨x,hx,hux⟩ := ih
    obtain ⟨w,p,q⟩ := m
    have sq : CommSq w u (K.fst.app i) x := ⟨p.trans hux.symm⟩
    exact ⟨sq.lift ≫ K.snd.app i,.tail hx ⟨sq.lift,sq.fac_right,rfl⟩,
      by rw [← Category.assoc,sq.fac_left,q]⟩

end Tracks

variable {Z Y : Index ⥤ A} {J : PathObject Y} (K : Tracks J)
    (f g : Z ⟶ Y)

structure Node (i : Index) where
  h : Z.obj i ⟶ J.P.obj i
  h₀ : h ≫ J.p₀.app i = f.app i
  h₁ : h ≫ J.p₁.app i = g.app i

structure Edge (i : Index) where
  lo : Node (J := J) f g i
  hi : Node (J := J) f g (next i)
  comm : Z.map (TelescopeSpec.step i) ≫ hi.h = lo.h ≫ J.P.map (TelescopeSpec.step i)

def Fits (t : ∀ i, Edge (J := J) f g i) : Prop :=
  ∀ i, K.Close (t (next i)).lo.h (t i).hi.h

theorem join_edges (co : FreeSource Z) (t : ∀ i, Edge (J := J) f g i)
    (h : Fits K f g t) : Nonempty (J.RightHomotopy f g) := by
  let T (i : Index) := {a : Z.obj i ⟶ J.P.obj i // K.Close (t i).lo.h a}
  have go (i : Index) (a : T i) : ∃ b : T (next i),
      Z.map (TelescopeSpec.step i) ≫ b.val = a.val ≫ J.P.map (TelescopeSpec.step i) := by
    have := co.step i
    have rel := K.forward (TelescopeSpec.step i) a.property
    rw [← (t i).comm] at rel
    obtain ⟨b,hb,e⟩ := K.adjust _ _ rel
    exact ⟨⟨b,Relation.ReflTransGen.trans (h i) hb⟩,e⟩
  let l : ∀ n : ℕ, T ⟨n⟩ := Nat.rec (motive := fun n => T ⟨n⟩) ⟨(t ⟨0⟩).lo.h,.refl⟩
    (fun n x => (go ⟨n⟩ x).choose)
  let a : Z ⟶ J.P := {
    app := fun i => (l i.down).val
    naturality := by
      obtain ⟨add,_⟩ := Triangles.additive.{0}
      apply Telescope.natural (F := Z) (G := J.P) (fun i => (l i.down).val)
      intro i
      exact (go i (l i.down)).choose_spec }
  exact ⟨⟨a,NatTrans.ext (funext fun i =>
    (K.endpoints (l i.down).property).1.symm.trans (t i).lo.h₀),
    NatTrans.ext (funext fun i => (K.endpoints (l i.down).property).2.symm.trans (t i).lo.h₁)⟩⟩

def edgeIndex (i : Index) : Index ⥤ Index :=
  (show Monotone (fun n : Index => if n.down = 0 then i else next i) by
    intro a b h
    have hab : a.down ≤ b.down := h
    dsimp only
    split_ifs with x y
    · exact le_rfl
    · exact Nat.le_succ _
    · omega
    · exact le_rfl).functor

theorem edge_of_eq {D : Type*} [Category* D] (L : (Index ⥤ A) ⥤ D)
    [L.IsLocalization (weakEquivalences (Index ⥤ A))] (co : FreeSource Z) [IsFibrant Y] [J.IsGood] (i : Index)
    (eq : L.map ((pre (edgeIndex i)).map f) =
      L.map ((pre (edgeIndex i)).map g)) :
    Nonempty (Edge (J := J) f g i) := by
  let p := edgeIndex i
  have := (co.reindex p).cof
  have := fibrant_pre p Y
  have := good_pre p J
  have r := (RightHomotopyRel.iff_map_eq L (p ⋙ Z) (p ⋙ Y)).mpr eq
  let H := r.rightHomotopy (pathPre p J)
  exact ⟨⟨⟨H.h.app ⟨0⟩,NatTrans.congr_app H.h₀ ⟨0⟩,NatTrans.congr_app H.h₁ ⟨0⟩⟩,
    ⟨H.h.app ⟨1⟩,NatTrans.congr_app H.h₀ ⟨1⟩,NatTrans.congr_app H.h₁ ⟨1⟩⟩,
    H.h.naturality (TelescopeSpec.step ⟨0⟩)⟩⟩
end

open DiagramTensor DiagramTensor.Bounded

section
variable [mc : ModelCategory Sp.{0}] (hw : weakEquivalences Sp.{0} = orthWeak)
local instance : ModelCategory (Index ⥤ Sp.{0}) := modelStructure Sp.{0}

include hw in
lemma weak_eq : weakEquivalences Reedy.Diagram = W := by
  change (weakEquivalences Sp.{0}).functorCategory Index = W
  rw [hw]

structure StrictPair {X T : Reedy.Diagram} (a b : W.Q.obj X ⟶ W.Q.obj T) where
  Z : Reedy.Diagram
  free : FreeSource Z
  q : Z ⟶ X
  source : W q
  Y : Reedy.Diagram
  fib : IsFibrant Y
  j : T ⟶ Y
  target : W j
  J : PathObject Y
  good : J.IsGood
  K : Tracks J
  f : Z ⟶ Y
  g : Z ⟶ Y
  hf : W.Q.map f = W.Q.map q ≫ a ≫ W.Q.map j
  hg : W.Q.map g = W.Q.map q ≫ b ≫ W.Q.map j

variable {X T : Reedy.Diagram} (a b : W.Q.obj X ⟶ W.Q.obj T)

include hw in
theorem strictPair_exists : Nonempty (StrictPair a b) := by
  let : W.Q.IsLocalization (weakEquivalences Reedy.Diagram) := by
    rw [weak_eq hw]
    infer_instance
  obtain ⟨Z,q,free,wq⟩ := free_source X
  have := free.cof
  let Y := FibrantObject.HoCat.resolutionObj T
  let j := FibrantObject.HoCat.iResolutionObj T
  have hq : W q := by rw [← weak_eq hw,← weakEquivalence_iff]; exact wq
  have hj : W j := by rw [← weak_eq hw,← weakEquivalence_iff]; infer_instance
  obtain ⟨J,hJ⟩ := PathObject.exists_very_good Y
  obtain ⟨K⟩ := tracks_exist J
  obtain ⟨f,hf⟩ := map_surjective_of_isLocalization W.Q Z Y (W.Q.map q ≫ a ≫ W.Q.map j)
  obtain ⟨g,hg⟩ := map_surjective_of_isLocalization W.Q Z Y (W.Q.map q ≫ b ≫ W.Q.map j)
  exact ⟨⟨Z,free,q,hq,Y,inferInstance,j,hj,J,inferInstance,K,f,g,hf,hg⟩⟩

namespace StrictPair
variable {a b} (s : StrictPair a b)

abbrev Piece (i : Index) := Edge (J := s.J) s.f s.g i

include hw in
theorem pieces (e : ∀ i, (stretch (edgeIndex i)).map a = (stretch (edgeIndex i)).map b) :
    Nonempty (∀ i, s.Piece i) := by
  let : W.Q.IsLocalization (weakEquivalences Reedy.Diagram) := by
    rw [weak_eq hw]
    infer_instance
  have := s.fib
  have := s.good
  refine ⟨fun i => (edge_of_eq s.f s.g W.Q s.free (J := s.J) i ?_).some⟩
  change W.Q.map (Functor.whiskerLeft (edgeIndex i) s.f) =
    W.Q.map (Functor.whiskerLeft (edgeIndex i) s.g)
  rw [← stretch_map,← stretch_map,s.hf,s.hg,Functor.map_comp,Functor.map_comp,
    Functor.map_comp,Functor.map_comp,e]

include hw in
lemma fits_iff :
    (∃ t : ∀ i, s.Piece i, Fits s.K s.f s.g t) ↔ a = b := by
  let : W.Q.IsLocalization (weakEquivalences Reedy.Diagram) := by
    rw [weak_eq hw]
    infer_instance
  have := s.free.cof
  have := s.fib
  have := s.good
  have := W.Q_inverts s.j s.target
  have := W.Q_inverts s.q s.source
  rw [← cancel_epi (W.Q.map s.q),← cancel_mono (W.Q.map s.j),
    Category.assoc,Category.assoc,← s.hf,← s.hg,
    ← RightHomotopyRel.iff_map_eq W.Q s.Z s.Y]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨H⟩ := join_edges s.K s.f s.g s.free t h
    exact ⟨s.J,⟨H⟩⟩
  · intro e
    let H := e.rightHomotopy s.J
    let z (i : Index) : Node (J := s.J) s.f s.g i :=
      ⟨H.h.app i,NatTrans.congr_app H.h₀ i,NatTrans.congr_app H.h₁ i⟩
    exact ⟨fun i => ⟨z i,z (next i),H.h.naturality (TelescopeSpec.step i)⟩,fun _ => .refl⟩

end StrictPair

variable {a b}
namespace StrictPair
variable (s : StrictPair a b)

/-- The overlap is tested in any subsequent bounded target stage,
which may depend on the overlap. -/
def EventuallyFits (t : ∀ i, s.Piece i) : Prop :=
  ∀ i, ∃ j : Index, ∃ u : next i ⟶ j,
    s.K.Close ((t (next i)).lo.h ≫ s.J.P.map u) ((t i).hi.h ≫ s.J.P.map u)

lemma schedule (t : ∀ i, s.Piece i) (h : s.EventuallyFits t) :
    ∃ (p : Index ⥤ Index) (e : ∀ i, i ≤ p.obj i),
      ∀ i, s.K.Close ((t (next i)).lo.h ≫ s.J.P.map (homOfLE (e (next i))))
        ((t i).hi.h ≫ s.J.P.map (homOfLE (e (next i)))) := by
  choose j u r using h
  obtain ⟨p,hp⟩ := dominate (fun i => (Functor.const Index).obj (j i)) id
  have e (i) : i ≤ p.obj i :=
    le_trans (show i ≤ next i from Nat.le_succ _) (le_trans (leOfHom (u i)) (hp i i le_rfl))
  refine ⟨p,e,fun i => ?_⟩
  let v : j i ⟶ p.obj (next i) := homOfLE (hp i (next i) (Nat.le_succ i.down))
  have q := s.K.forward v (r i)
  rw [Category.assoc,Category.assoc,← s.J.P.map_comp,
    Subsingleton.elim (u i ≫ v) (homOfLE (e (next i)))] at q
  exact q

lemma assemble (t : ∀ i, s.Piece i) (h : s.EventuallyFits t) :
    ∃ (p : Index ⥤ Index) (e : ∀ i, i ≤ p.obj i),
      let L := shift (j := 𝟭 Index) (l := p) e s.Y
      Nonempty ((pathPre p s.J).RightHomotopy (s.f ≫ L) (s.g ≫ L)) := by
  obtain ⟨p,e,r⟩ := s.schedule t h
  let v (i : Index) := homOfLE (e i)
  let T (i : Index) := {a : s.Z.obj i ⟶ s.J.P.obj (p.obj i) //
    s.K.Close ((t i).lo.h ≫ s.J.P.map (v i)) a}
  have go (i : Index) (a : T i) : ∃ b : T (next i),
      s.Z.map (TelescopeSpec.step i) ≫ b.val = a.val ≫ s.J.P.map (p.map (TelescopeSpec.step i)) := by
    have := s.free.step i
    have rel := s.K.forward (p.map (TelescopeSpec.step i)) a.property
    rw [Category.assoc,← s.J.P.map_comp,Subsingleton.elim
      (v i ≫ p.map (TelescopeSpec.step i)) (TelescopeSpec.step i ≫ v (next i)),
      s.J.P.map_comp,← Category.assoc,← (t i).comm,Category.assoc] at rel
    obtain ⟨b,hb,eb⟩ := s.K.adjust _ _ rel
    exact ⟨⟨b,Relation.ReflTransGen.trans (r i) hb⟩,eb⟩
  let l : ∀ n : ℕ, T ⟨n⟩ := Nat.rec (motive := fun n => T ⟨n⟩)
    ⟨(t ⟨0⟩).lo.h ≫ s.J.P.map (v ⟨0⟩),.refl⟩ (fun n x => (go ⟨n⟩ x).choose)
  let z : s.Z ⟶ p ⋙ s.J.P := {
    app := fun i => (l i.down).val
    naturality := by
      obtain ⟨add,_⟩ := Triangles.additive.{0}
      apply Telescope.natural (F := s.Z) (G := p ⋙ s.J.P) (fun i => (l i.down).val)
      intro i
      exact (go i (l i.down)).choose_spec }
  refine ⟨p,e,⟨⟨z,?_,?_⟩⟩⟩
  · apply NatTrans.ext
    funext i
    refine (s.K.endpoints (l i.down).property).1.symm.trans ?_
    change ((t i).lo.h ≫ s.J.P.map (v i)) ≫ s.J.p₀.app (p.obj i) = s.f.app i ≫ s.Y.map (v i)
    rw [Category.assoc,s.J.p₀.naturality,← Category.assoc,(t i).lo.h₀]
  · apply NatTrans.ext
    funext i
    refine (s.K.endpoints (l i.down).property).2.symm.trans ?_
    change ((t i).lo.h ≫ s.J.P.map (v i)) ≫ s.J.p₁.app (p.obj i) = s.g.app i ≫ s.Y.map (v i)
    rw [Category.assoc,s.J.p₁.naturality,← Category.assoc,(t i).lo.h₁]

include hw in
theorem equal_after_shift (t : ∀ i, s.Piece i) (h : s.EventuallyFits t) :
    ∃ (p : Index ⥤ Index) (e : ∀ i, i ≤ p.obj i),
      let d := W.Q.map (shift (j := 𝟭 Index) (l := p) e T)
      a ≫ d = b ≫ d := by
  obtain ⟨p,e,⟨H⟩⟩ := s.assemble t h
  let L := shift (j := 𝟭 Index) (l := p) e s.Y
  let : W.Q.IsLocalization (weakEquivalences Reedy.Diagram) := by
    rw [weak_eq hw]
    infer_instance
  have := s.free.cof
  have := s.fib
  have := fibrant_pre p s.Y
  have E : W.Q.map (s.f ≫ L) = W.Q.map (s.g ≫ L) :=
    (RightHomotopyRel.iff_map_eq W.Q s.Z (p ⋙ s.Y)).mp ⟨pathPre p s.J,⟨H⟩⟩
  have n := shift_natural (j := 𝟭 Index) (l := p) e (W.Q.map s.j)
  rw [stretch_id] at n
  have := W.Q_inverts s.q s.source
  have := W.Q_inverts s.j s.target
  unfold L at E
  rw [Functor.map_comp,Functor.map_comp,s.hf,s.hg,Category.assoc,Category.assoc,
    Category.assoc,Category.assoc,n,cancel_epi,← Category.assoc,← Category.assoc,
    cancel_mono] at E
  exact ⟨p,e,E⟩

end StrictPair
end

open BottSpaceSpec ThomFunctorSpec

variable {B : BU} {F : BottSystem B} {M : Realization B} {w : M.Invariance}
  (P Q U : Base B) (k : Fast F (construction F M w).exhaustion)
local notation "C₀" => construction F M w
local notation "Y₀" => cylinderBase (F := F) P Q U

structure LocalComparison where
  j : Index ⥤ Index
  le : ∀ r, (twice C₀ k).obj r ≤ j.obj r
  pair : letI := (C₀).day.mc
         let d := W.Q.map (shift (j := twice C₀ k) (l := j) le (single C₀ Y₀).diagram)
         StrictPair (Bounded.left C₀ P Q U k ≫ d) (Bounded.right C₀ P Q U k ≫ d)
  pieces : letI := (C₀).day.mc
           Nonempty (∀ i, pair.Piece i)

theorem localComparison_exists : Nonempty (LocalComparison P Q U k) := by
  let := (C₀).day.mc
  obtain ⟨j,e,h⟩ := delayed_intervals F M w P Q U k next
  let d := W.Q.map (shift (j := twice C₀ k) (l := j) e (single C₀ Y₀).diagram)
  obtain ⟨s⟩ := strictPair_exists (C₀).day.hw
    (Bounded.left C₀ P Q U k ≫ d) (Bounded.right C₀ P Q U k ≫ d)
  refine ⟨⟨j,e,s,s.pieces (C₀).day.hw ?_⟩⟩
  intro i
  apply h (next i) (edgeIndex i)
  · intro r
    change (if r.down = 0 then i else next i) ≤ next i
    split
    · exact Nat.le_succ _
    · exact le_rfl
  · intro r
    change next i ≤ next (if r.down = 0 then i else next i)
    split
    · exact le_rfl
    · exact Nat.le_succ _

theorem LocalComparison.coherent (L : LocalComparison P Q U k)
    (s : StageData F M w P Q U)
    (matchEdges : letI := (C₀).day.mc
                  ∃ t : ∀ i, L.pair.Piece i, L.pair.EventuallyFits t) :
    s.Coherent := by
  let := (C₀).day.mc
  obtain ⟨t,h⟩ := matchEdges
  obtain ⟨p,e,eq⟩ := L.pair.equal_after_shift (C₀).day.hw t h
  let b (r : Index) := (L.le r).trans (L.j.monotone (e r))
  apply (s.coherent_iff_nested k).mpr
  apply nested_of_delay C₀ P Q U k (j := p ⋙ L.j) b
  have m : shift (j := twice C₀ k) (l := L.j) L.le (single C₀ Y₀).diagram ≫
      shift (j := 𝟭 Index) (l := p) e (L.j ⋙ (single C₀ Y₀).diagram) =
      shift (j := twice C₀ k) (l := p ⋙ L.j) b (single C₀ Y₀).diagram := by
    apply NatTrans.ext
    funext i
    let X := (single C₀ Y₀).diagram
    change X.map (homOfLE (L.le i)) ≫ X.map (L.j.map (homOfLE (e i))) = X.map (homOfLE (b i))
    rw [← X.map_comp]
    congr 1
  dsimp only at eq
  rw [Category.assoc,Category.assoc,← W.Q.map_comp,m] at eq
  exact eq


section
variable [ModelCategory Sp.{0}]
local instance : ModelCategory (Index ⥤ Sp.{0}) := modelStructure Sp.{0}

lemma fibrant_constant (V : Sp.{0}) [IsFibrant V] :
    IsFibrant ((Functor.const Index).obj V) := by
  let t := Functor.isTerminalConst Index (terminalIsTerminal (C := Sp.{0}))
  apply (isFibrant_iff_of_isTerminal (t.from ((Functor.const Index).obj V)) t).mpr
  rw [fibration_iff]
  intro i
  exact mem_fibrations (terminal.from V)

lemma glued_equal (hw : weakEquivalences Sp.{0} = orthWeak)
    {Z : Reedy.Diagram} (free : FreeSource Z) {V : Sp.{0}} (K : PathObject V)
    (f g : Z ⟶ (Functor.const Index).obj V)
    (t : ∀ i, K.RightHomotopy (f.app i) (g.app i))
    (ht : ∀ i, Glue.Related K (t i).h (Z.map (TelescopeSpec.step i) ≫ (t (next i)).h)) :
    W.Q.map f = W.Q.map g := by
  obtain ⟨l,r,hl⟩ := Glue.strictify K Z free.step (fun i => (t i).h) ht
  let z : Z ⟶ (Functor.const Index).obj K.P := {
    app := l
    naturality := by
      obtain ⟨add,_⟩ := Triangles.additive.{0}
      apply Telescope.natural (F := Z) (G := (Functor.const Index).obj K.P) l
      intro i
      exact (hl i).trans (Category.comp_id _).symm }
  have e₀ : z ≫ (Functor.const Index).map K.p₀ = f := by
    apply NatTrans.ext
    funext i
    exact (Glue.endpoints K (r i)).1.symm.trans (t i).h₀
  have e₁ : z ≫ (Functor.const Index).map K.p₁ = g := by
    apply NatTrans.ext
    funext i
    exact (Glue.endpoints K (r i)).2.symm.trans (t i).h₁
  have hι : orthWeak K.ι := by rw [← hw,← weakEquivalence_iff]; infer_instance
  have := orthWeak.Q_inverts K.ι hι
  have ep : orthQ.map K.p₀ = orthQ.map K.p₁ := by
    rw [← cancel_epi (orthQ.map K.ι),← Functor.map_comp,← Functor.map_comp,K.ι_p₀,K.ι_p₁]
  rw [← e₀,← e₁,Functor.map_comp,Functor.map_comp,← Cones.constant_map,
    ← Cones.constant_map,ep]
end

lemma finish_restrict (i : Index) :
    let p := (Functor.const Index).obj i
    (stretch p).map (Bounded.left C₀ P Q U k ≫ finish C₀ k Y₀) =
    (stretch p).map (Bounded.right C₀ P Q U k ≫ finish C₀ k Y₀) := by
  obtain ⟨j,e,h⟩ := delayed_intervals F M w P Q U k id
  let p := (Functor.const Index).obj i
  have eq := h i p (fun _ => le_rfl) (fun _ => le_rfl)
  dsimp only at eq ⊢
  rw [← finish_shift C₀ k e,← Category.assoc,← Category.assoc (Bounded.right C₀ P Q U k),
    Functor.map_comp,Functor.map_comp (stretch p) (Bounded.right C₀ P Q U k ≫ _),eq]

theorem finishedPair_exists (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (P Q U : Base B) (k : Fast F (construction F M w).exhaustion) :
    Nonempty (FinishedPair F M w P Q U k) := by
  let C := construction F M w
  let Y := cylinderBase (F := F) P Q U
  let X := triLeft P Q U C
  let a := Bounded.left C P Q U k ≫ finish C k Y
  let b := Bounded.right C P Q U k ≫ finish C k Y
  let := C.day.mc
  let : ModelCategory (Index ⥤ Sp.{0}) := modelStructure Sp.{0}
  let : W.Q.IsLocalization (weakEquivalences Reedy.Diagram) := by
    rw [weak_eq C.day.hw]
    infer_instance
  let : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by
    rw [C.day.hw]
    infer_instance
  obtain ⟨Z,q,free,wq⟩ := free_source X
  have := free.cof
  have hq : W q := by rw [← weak_eq C.day.hw,← weakEquivalence_iff]; exact wq
  let R := resolved M C.day Y
  let V := FibrantObject.HoCat.resolutionObj R.C
  let j := FibrantObject.HoCat.iResolutionObj R.C
  have hj : orthWeak j := by rw [← C.day.hw,← weakEquivalence_iff]; infer_instance
  have := orthWeak.Q_inverts _ hj
  let v : Tobj M C.day Y ≅ orthQ.obj V := R.iso.symm ≪≫ asIso (orthQ.map j)
  obtain ⟨K,hK⟩ := PathObject.exists_very_good V
  have := fibrant_constant V
  let T := (Functor.const Index).obj V
  obtain ⟨f,hf⟩ := map_surjective_of_isLocalization W.Q Z T
    (W.Q.map q ≫ a ≫ Cones.constant.map v.hom)
  obtain ⟨g,hg⟩ := map_surjective_of_isLocalization W.Q Z T
    (W.Q.map q ≫ b ≫ Cones.constant.map v.hom)
  refine ⟨⟨Z,free,q,hq,V,inferInstance,v,K,hK,f,g,hf,hg,?_⟩⟩
  intro i
  have := free.obj i
  let p := (Functor.const Index).obj i
  have eq : (stretch p).map a = (stretch p).map b := finish_restrict P Q U k i
  have e : W.Q.map (Functor.whiskerLeft p f) = W.Q.map (Functor.whiskerLeft p g) := by
    rw [← stretch_map,← stretch_map,hf,hg,Functor.map_comp (stretch p) (W.Q.map q),Functor.map_comp (stretch p) a,
      Functor.map_comp (stretch p) (W.Q.map q),Functor.map_comp (stretch p) b,eq]
  have d := congrArg (evaluate i).map e
  rw [evaluate_map,evaluate_map] at d
  exact ((RightHomotopyRel.iff_map_eq orthQ (Z.obj i) V).mpr
    (show orthQ.map (f.app i) = orthQ.map (g.app i) from d)).rightHomotopy K

variable {P Q U k}
theorem FinishedPair.coherent (L : FinishedPair F M w P Q U k)
    (s : StageData F M w P Q U)
    (paths : letI := (C₀).day.mc
             ∃ t : ∀ i, L.K.RightHomotopy (L.f.app i) (L.g.app i),
               ∀ i, Glue.Related L.K (t i).h (L.Z.map (TelescopeSpec.step i) ≫ (t (next i)).h)) :
    s.Coherent := by
  let := (C₀).day.mc
  obtain ⟨t,ht⟩ := paths
  have e := glued_equal (C₀).day.hw L.free L.K L.f L.g t ht
  have := W.Q_inverts L.q L.source
  rw [L.hf,L.hg,cancel_epi,cancel_mono] at e
  exact (s.coherent_iff_nested k).mpr ((nested_iff_finish C₀ P Q U k).mpr e)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.SequentialModel
