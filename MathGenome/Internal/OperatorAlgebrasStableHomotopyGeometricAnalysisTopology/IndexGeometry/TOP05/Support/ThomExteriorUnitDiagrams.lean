import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorUnitDiagrams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorRanks

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Filtration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace UnitDescent
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
abbrev model := Construction.toBinaryModel (construction F M w) w
local notation "A" => model F M w

/-- The two maps out of the single Thom spectrum being compared. -/
def leftMap (P : Base B) (actual : Bool) : M.T P ⟶ M.T (box F (point B) P) :=
  letI := (A).day.derivedTensor
  (A).day.e.functor.preimage ((λ_ _).inv ≫ ((A).u.hom ▷ (A).day.e.functor.obj (M.T P)) ≫
    (if actual then (A).ext (point B) P else leftExterior M F (A).day.e w (A).u P).hom)

def rightMap (P : Base B) (actual : Bool) : M.T P ⟶ M.T (box F P (point B)) :=
  letI := (A).day.derivedTensor
  (A).day.e.functor.preimage ((ρ_ _).inv ≫ ((A).day.e.functor.obj (M.T P) ◁ (A).u.hom) ≫
    (if actual then (A).ext P (point B) else rightExterior M F (A).day.e w (A).u P).hom)

theorem left_iff (P : Base B) :
    letI := (A).day.derivedTensor
    leftMap F M w P true = leftMap F M w P false ↔
      (A).ext (point B) P = leftExterior M F (A).day.e w (A).u P := by
  let := (A).day.derivedTensor
  simp only [leftMap,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · intro h
    have k := congrArg (A).day.e.functor.map h
    rw [Functor.map_preimage,Functor.map_preimage,cancel_epi,cancel_epi] at k
    exact Iso.ext k
  · intro h
    rw [h]

theorem right_iff (P : Base B) :
    letI := (A).day.derivedTensor
    rightMap F M w P true = rightMap F M w P false ↔
      (A).ext P (point B) = rightExterior M F (A).day.e w (A).u P := by
  let := (A).day.derivedTensor
  simp only [rightMap,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · intro h
    have k := congrArg (A).day.e.functor.map h
    rw [Functor.map_preimage,Functor.map_preimage,cancel_epi,cancel_epi] at k
    exact Iso.ext k
  · intro h
    rw [h]

variable {P Q : Base B}

theorem left_natural (u : ThomFunctorSpec.Over P Q) (b : Bool) :
    M.arrow u ≫ leftMap F M w Q b =
    leftMap F M w P b ≫ M.arrow (boxMap F (.id (point B)) u) := by
  let := (A).day.derivedTensor
  apply (A).day.e.functor.map_injective
  rw [Functor.map_comp,Functor.map_comp,leftMap,leftMap,Functor.map_preimage,
    Functor.map_preimage,leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,
    Category.assoc,Category.assoc]
  cases b
  · exact congrArg (fun f => (λ_ _).inv ≫ ((A).u.hom ▷ _) ≫ f)
      (leftExterior_natural M F (A).day.e (A).u w u)
  · have h := (A).natural (.id (point B)) u
    have i : M.arrow (.id (point B)) = 𝟙 _ := by
      unfold Realization.arrow
      rw [M.identity,L.map_id]
      rfl
    rw [i,(A).day.e.functor.map_id,id_tensorHom] at h
    exact congrArg (fun f => (λ_ _).inv ≫ ((A).u.hom ▷ _) ≫ f) h

theorem right_natural (u : ThomFunctorSpec.Over P Q) (b : Bool) :
    M.arrow u ≫ rightMap F M w Q b =
    rightMap F M w P b ≫ M.arrow (boxMap F u (.id (point B))) := by
  let := (A).day.derivedTensor
  apply (A).day.e.functor.map_injective
  rw [Functor.map_comp,Functor.map_comp,rightMap,rightMap,Functor.map_preimage,
    Functor.map_preimage,rightUnitor_inv_naturality_assoc,← whisker_exchange_assoc,
    Category.assoc,Category.assoc]
  cases b
  · exact congrArg (fun f => (ρ_ _).inv ≫ (_ ◁ (A).u.hom) ≫ f)
      (rightExterior_natural M F (A).day.e (A).u w u)
  · have h := (A).natural u (.id (point B))
    have i : M.arrow (.id (point B)) = 𝟙 _ := by
      unfold Realization.arrow
      rw [M.identity,L.map_id]
      rfl
    rw [i,(A).day.e.functor.map_id,tensorHom_id] at h
    exact congrArg (fun f => (ρ_ _).inv ≫ (_ ◁ (A).u.hom) ≫ f) h

theorem on_parts (P : Base B) (i : Index) :
    let j := inc (construction F M w).exhaustion P i
    (M.arrow j ≫ leftMap F M w P true = M.arrow j ≫ leftMap F M w P false) ∧
    (M.arrow j ≫ rightMap F M w P true = M.arrow j ≫ rightMap F M w P false) := by
  let := (A).day.derivedTensor
  have hp := boundedPart F (construction F M w).exhaustion P i
  obtain ⟨l,r,_⟩ := presentedCoherence F M w
  dsimp only
  rw [left_natural,left_natural,right_natural,right_natural,
    (left_iff F M w _).mpr (l _ hp),(right_iff F M w _).mpr (r _ hp)]
  exact ⟨rfl,rfl⟩


section
open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableExact.Specs
variable [Preadditive H]

/-- A specific Milnor obstruction for two maps with matching restrictions.
The representative must be a difference of a family and its shift along
the actual structure maps. -/
theorem tower_obstruction {P : Base B} (X : Tower P) {Y : H}
    (f g : M.T P ⟶ Y)
    (parts : ∀ i, M.arrow (X.incl i) ≫ f = M.arrow (X.incl i) ≫ g)
    (S : H ≌ H) (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor)) :
    let D := X.diagram M ⋙ L
    let Z := S.inverse.obj Y
    ∃ (l : ((∀ i, D.obj i ⟶ Z) ⧸ (TelescopeSpec.delta D Z).range) →+
        (M.T P ⟶ S.functor.obj Z)) (y : ∀ i, D.obj i ⟶ Z),
      Function.Injective l ∧
      l (QuotientAddGroup.mk y) = (f - g) ≫ (S.counitIso.app Y).inv ∧
      (f = g ↔ ∃ x, TelescopeSpec.delta D Z x = y) := by
  let D := X.diagram M ⋙ L
  let Z := S.inverse.obj Y
  let c := L.mapCocone (X.cone M)
  obtain ⟨l,inj,ex,_⟩ := Telescope.milnor S hs D c (X.telescope M) Z
  have zero : TelescopeSpec.restrict D c (S.functor.obj Z)
      ((f - g) ≫ (S.counitIso.app Y).inv) = 0 := by
    apply Subtype.ext
    funext i
    change M.arrow (X.incl i) ≫ (f - g) ≫ _ = 0
    rw [← Category.assoc,Preadditive.comp_sub,parts i,sub_self,Limits.zero_comp]
  obtain ⟨q,eq⟩ := (ex _).mp zero
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨l,y,inj,eq,?_⟩
  rw [← sub_eq_zero,← cancel_mono (S.counitIso.app Y).inv,Limits.zero_comp,← eq,
    ← map_zero l,inj.eq_iff,QuotientAddGroup.eq_zero_iff]
  rfl

theorem obstruction (E : Exhaustion B) (P : Base B) {Y : H}
    (f g : M.T P ⟶ Y)
    (parts : ∀ i, M.arrow (inc E P i) ≫ f = M.arrow (inc E P i) ≫ g)
    (S : H ≌ H) (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor)) :
    let D := (tower E P).diagram M ⋙ L
    let Z := S.inverse.obj Y
    ∃ (l : ((∀ i, D.obj i ⟶ Z) ⧸ (TelescopeSpec.delta D Z).range) →+
        (M.T P ⟶ S.functor.obj Z)) (y : ∀ i, D.obj i ⟶ Z),
      Function.Injective l ∧
      l (QuotientAddGroup.mk y) = (f - g) ≫ (S.counitIso.app Y).inv ∧
      (f = g ↔ ∃ x, TelescopeSpec.delta D Z x = y) :=
  tower_obstruction M (tower E P) f g parts S hs

/-- When the transition difference is onto, no ambiguity remains. -/
theorem detect (E : Exhaustion B) (P : Base B) {Y : H}
    (f g : M.T P ⟶ Y)
    (parts : ∀ i, M.arrow (inc E P i) ≫ f = M.arrow (inc E P i) ≫ g)
    (S : H ≌ H) (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor))
    (sur : Function.Surjective (TelescopeSpec.delta ((tower E P).diagram M ⋙ L)
      (S.inverse.obj Y))) : f = g := by
  obtain ⟨_,y,_,_,iff⟩ := obstruction M E P f g parts S hs
  exact iff.mpr (sur y)

theorem units_of_surjective (P : Base B)
    (S : H ≌ H) (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor))
    (sur : let D := (tower (construction F M w).exhaustion P).diagram M ⋙ L
           Function.Surjective (TelescopeSpec.delta D (S.inverse.obj (M.T (box F (point B) P)))) ∧
           Function.Surjective (TelescopeSpec.delta D (S.inverse.obj (M.T (box F P (point B)))))) :
    letI := (A).day.derivedTensor
    (A).ext (point B) P = leftExterior M F (A).day.e w (A).u P ∧
    (A).ext P (point B) = rightExterior M F (A).day.e w (A).u P := by
  let := (A).day.derivedTensor
  exact ⟨(left_iff F M w P).mp (detect M _ P _ _ (fun i => (on_parts F M w P i).1) S hs sur.1),
    (right_iff F M w P).mp (detect M _ P _ _ (fun i => (on_parts F M w P i).2) S hs sur.2)⟩
end

/-- The unit equations hold globally for a tower with stable retractions,
even if there is no uniform bound on the presenting ranks. -/
theorem units_of_split (P : Base B)
    (split : let D := (tower (construction F M w).exhaustion P).diagram M ⋙ L
             ∀ i, IsSplitMono (D.map (TelescopeSpec.step i))) :
    letI := (A).day.derivedTensor
    (A).ext (point B) P = leftExterior M F (A).day.e w (A).u P ∧
    (A).ext P (point B) = rightExterior M F (A).day.e w (A).u P := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  obtain ⟨S,hs,_⟩ := Triangles.suspensionEquivalence.{0}
  let D := (tower (construction F M w).exhaustion P).diagram M ⋙ L
  have sur (Z : H) : Function.Surjective (TelescopeSpec.delta D Z) := by
    apply Telescope.deltaSurj
    intro i x
    have : IsSplitMono (D.map (TelescopeSpec.step i)) := split i
    exact ⟨retraction (D.map (TelescopeSpec.step i)) ≫ x,by simp⟩
  exact units_of_surjective F M w P S hs ⟨sur _,sur _⟩

/-- Arbitrary compact tests factor through a single member of this
particular tower. -/
theorem on_compact (P : Base B) {X : H} (hx : CompactSpec.Compact X) (v : X ⟶ M.T P) :
    (v ≫ leftMap F M w P true = v ≫ leftMap F M w P false) ∧
    (v ≫ rightMap F M w P true = v ≫ rightMap F M w P false) := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  let E := (construction F M w).exhaustion
  obtain ⟨i,y,hy⟩ := (Telescope.compactMaps _ _ ((tower E P).telescope M) X hx).1 v
  change y ≫ M.arrow (inc E P i) = v at hy
  rw [← hy,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    (on_parts F M w P i).1,(on_parts F M w P i).2]
  exact ⟨rfl,rfl⟩

end UnitDescent

namespace UnitCocone
open OrthogonalComparison OrthogonalSpec ConvolutionSpec Filtration.Reedy
open CategoryTheory.Limits
variable {X Y : Augmented} {Z : Sp.{0}}

/-- Postcompose all legs with one strict map into a common target. -/
def legsTo (X : Augmented) (a : X.cone.pt ⟶ Z) :
    X.diagram ⟶ (Functor.const Index).obj Z :=
  X.cone.ι ≫ (Functor.const Index).map a

def constant (Z : Sp.{0}) : Cocone ((Functor.const Index).obj Z) := ⟨Z,𝟙 _⟩

theorem realize_legs (X : Augmented) (a : X.cone.pt ⟶ Z) :
    realize.map (W.Q.map (legsTo X a)) ≫ orthQ.map (augment (constant Z)) =
      orthQ.map (augment X.cone) ≫ orthQ.map a := by
  rw [realize_map,← Functor.map_comp,← Functor.map_comp,
    augment_natural X.cone (constant Z) (legsTo X a) a (fun i => (Category.comp_id _).symm)]

/-- This comparison takes place before realization and remembers the transitions. -/
theorem descend_roof (f : W.Q.obj X.diagram ⟶ W.Q.obj Y.diagram)
    (a : X.cone.pt ⟶ Z) (b : Y.cone.pt ⟶ Z)
    (h : f ≫ W.Q.map (legsTo Y b) = W.Q.map (legsTo X a)) :
    Augmented.descend (A := X) (B := Y) f ≫ orthQ.map b = orthQ.map a := by
  have := X.iso
  have k := congrArg realize.map h
  rw [Functor.map_comp] at k
  rw [Augmented.descend,Category.assoc,Category.assoc,← realize_legs,← Category.assoc
    (realize.map f),k,realize_legs,IsIso.inv_hom_id_assoc]

variable {B : BU} {F : BottSystem B} {M : Realization B}
    (C : Construction F M) (P Q : Base B)

abbrev inputs := src C.day M C.exhaustion C.closed P Q
abbrev output := dst F M C.exhaustion P Q

/-- The requested map written in the coordinates of the two telescope points. -/
def coordinates (e : letI := C.day.derivedTensor
    Tobj M C.day P ⊗ Tobj M C.day Q ≅ Tobj M C.day (box F P Q)) :
    orthQ.obj (inputs C P Q).cone.pt ≅ orthQ.obj (output C P Q).cone.pt :=
  letI := C.day.derivedTensor
  letI := C.day.tensor
  (tensorComparison M C.day P Q).symm ≪≫ e ≪≫ (resolved M C.day (box F P Q)).iso.symm

def Compatible (e : letI := C.day.derivedTensor
    Tobj M C.day P ⊗ Tobj M C.day Q ≅ Tobj M C.day (box F P Q)) : Prop :=
  ∃ (Z : Sp.{0}) (a : (inputs C P Q).cone.pt ⟶ Z) (b : (output C P Q).cone.pt ⟶ Z),
    orthWeak a ∧ orthWeak b ∧ (coordinates C P Q e).hom ≫ orthQ.map b = orthQ.map a ∧
    C.diagrams P Q ≫ W.Q.map (legsTo (output C P Q) b) = W.Q.map (legsTo (inputs C P Q) a)

theorem of_compatible (w : M.Invariance)
    (e : letI := C.day.derivedTensor
      Tobj M C.day P ⊗ Tobj M C.day Q ≅ Tobj M C.day (box F P Q))
    (h : Compatible C P Q e) : (C.toBinaryModel w).ext P Q = e := by
  let := C.day.derivedTensor
  let := C.day.tensor
  obtain ⟨Z,a,b,_,hb,eq,comm⟩ := h
  have := orthWeak.Q_inverts b hb
  have k : (C.product P Q).hom = (coordinates C P Q e).hom :=
    (cancel_mono (orthQ.map b)).mp ((descend_roof (X := inputs C P Q) (Y := output C P Q) (C.diagrams P Q) a b comm).trans eq.symm)
  change tensorComparison M C.day P Q ≪≫ C.product P Q ≪≫ (resolved M C.day _).iso = e
  apply Iso.ext
  simp only [Iso.trans_hom,k,coordinates,Iso.symm_hom,Iso.hom_inv_id_assoc,
    Category.assoc,Iso.inv_hom_id,Category.comp_id]

open Localization.Construction
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

def diagonalFunctor : SH ⥤ W.Localization :=
  lift (Functor.const Index ⋙ W.Q) (W := orthWeak.{0})
    (fun _ _ _ h => W.Q_inverts _ (fun _ => h))

theorem diagonal_map {U V : Sp.{0}} (a : U ⟶ V) :
    diagonalFunctor.map (orthQ.map a) = W.Q.map ((Functor.const Index).map a) :=
  Spans.lift_map _ _ a

def insert (D : Reedy.Diagram) : W.Q.obj D ⟶ diagonalFunctor.obj (realize.obj (W.Q.obj D)) := by
  have := W.Q_inverts _ (project_weak D)
  exact inv (W.Q.map (project D)) ≫ W.Q.map (colimit.cocone (Reedy.replace.obj D)).ι

theorem insert_natural {D E : Reedy.Diagram} (f : D ⟶ E) :
    W.Q.map f ≫ insert E = insert D ≫ diagonalFunctor.map (realize.map (W.Q.map f)) := by
  have := W.Q_inverts _ (project_weak D)
  have := W.Q_inverts _ (project_weak E)
  rw [realize_map,diagonal_map,insert,insert,← cancel_epi (W.Q.map (project D)),
    ← Category.assoc,← Functor.map_comp,← project_natural,Functor.map_comp,Category.assoc,
    IsIso.hom_inv_id_assoc,Category.assoc,IsIso.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  exact (include_natural f i).symm

def insertAll : W.Q ⋙ 𝟭 _ ⟶ W.Q ⋙ realize ⋙ diagonalFunctor where
  app D := insert D
  naturality _ _ f := insert_natural f

theorem insert_local {D E : Reedy.Diagram} (f : W.Q.obj D ⟶ W.Q.obj E) :
    f ≫ insert E = insert D ≫ diagonalFunctor.map (realize.map f) := by
  have h := (natTransExtension insertAll).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

theorem insert_legs (X : Augmented) (a : X.cone.pt ⟶ Z) :
    insert X.diagram ≫ diagonalFunctor.map (orthQ.map (augment X.cone) ≫ orthQ.map a) =
      W.Q.map (legsTo X a) := by
  have := W.Q_inverts _ (project_weak X.diagram)
  rw [← Functor.map_comp,diagonal_map,insert,← cancel_epi (W.Q.map (project X.diagram)),
    Category.assoc,IsIso.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  change includeAt X.diagram i ≫ augment X.cone ≫ a =
    (project X.diagram).app i ≫ X.cone.ι.app i ≫ a
  rw [← Category.assoc,include_augment,Category.assoc]

theorem roof_of_descend (f : W.Q.obj X.diagram ⟶ W.Q.obj Y.diagram)
    (a : X.cone.pt ⟶ Z) (b : Y.cone.pt ⟶ Z)
    (h : Augmented.descend (A := X) (B := Y) f ≫ orthQ.map b = orthQ.map a) :
    f ≫ W.Q.map (legsTo Y b) = W.Q.map (legsTo X a) := by
  have := X.iso
  rw [← insert_legs,← insert_legs,← Category.assoc,insert_local,Category.assoc,
    ← Functor.map_comp,← h,Augmented.descend,Category.assoc,IsIso.hom_inv_id_assoc,
    Category.assoc]

theorem compatible_iff (w : M.Invariance)
    (e : letI := C.day.derivedTensor
      Tobj M C.day P ⊗ Tobj M C.day Q ≅ Tobj M C.day (box F P Q)) :
    Compatible C P Q e ↔ (C.toBinaryModel w).ext P Q = e := by
  refine ⟨of_compatible C P Q w e,?_⟩
  rintro rfl
  let := C.day.tensor
  obtain ⟨Z,a,b,ha,hb,eq⟩ := (C.toBinaryModel w).roof P Q
  change (onModels F M C.day (resolved M C.day) (C.toBinaryModel w).ext P Q).hom ≫ orthQ.map b = orthQ.map a at eq
  rw [C.onModels_eq w] at eq
  refine ⟨Z,a,b,ha,hb,?_,roof_of_descend (X := inputs C P Q) (Y := output C P Q)
    (C.diagrams P Q) a b eq⟩
  have e : coordinates C P Q ((C.toBinaryModel w).ext P Q) = C.product P Q := by
    let := C.day.derivedTensor
    change (tensorComparison M C.day P Q).symm ≪≫
      (tensorComparison M C.day P Q ≪≫ C.product P Q ≪≫ (resolved M C.day _).iso) ≪≫
      (resolved M C.day _).iso.symm = _
    simp
  rw [e]
  exact eq

variable {P' Q' : Base B}

def pull (u : ThomFunctorSpec.Over P' P) (v : ThomFunctorSpec.Over Q' Q) :=
  sourceMap C.day M C.exhaustion C.closed u v

def pullPoint (u : ThomFunctorSpec.Over P' P) (v : ThomFunctorSpec.Over Q' Q) :
    (inputs C P' Q').cone.pt ⟶ (inputs C P Q).cone.pt :=
  letI := C.day.tensor
  derived.map (M.map u) ⊗ₘ derived.map (M.map v)

theorem pull_comm (u : ThomFunctorSpec.Over P' P) (v : ThomFunctorSpec.Over Q' Q) (i : Index) :
    (inputs C P' Q').cone.ι.app i ≫ pullPoint C P Q u v =
      (pull C P Q u v).app i ≫ (inputs C P Q).cone.ι.app i := by
  let := C.day.tensor
  let E := C.exhaustion
  change (derived.map (M.map (inc E P' i)) ⊗ₘ derived.map (M.map (inc E Q' i))) ≫
      (derived.map (M.map u) ⊗ₘ derived.map (M.map v)) =
    (derived.map (M.map (Filtration.push E u i)) ⊗ₘ derived.map (M.map (Filtration.push E v i))) ≫
      (derived.map (M.map (inc E P i)) ⊗ₘ derived.map (M.map (inc E Q i)))
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    mapSquare M (inc E P' i) u (Filtration.push E u i) (inc E P i) (fun _ => rfl),
    mapSquare M (inc E Q' i) v (Filtration.push E v i) (inc E Q i) (fun _ => rfl)]

/-- Restriction along a pair of parameter maps compares the entire localized
cocones, even when the two induced filtrations have infinitely many terms. -/
theorem after_pull (w : M.Invariance)
    (e : letI := C.day.derivedTensor
      Tobj M C.day P ⊗ Tobj M C.day Q ≅ Tobj M C.day (box F P Q))
    (a : (inputs C P Q).cone.pt ⟶ Z) (b : (output C P Q).cone.pt ⟶ Z)
    (roof : (coordinates C P Q e).hom ≫ orthQ.map b = orthQ.map a)
    (u : ThomFunctorSpec.Over P' P) (v : ThomFunctorSpec.Over Q' Q)
    (agree : letI := C.day.derivedTensor
      let s := C.day.e.functor.map (M.arrow u) ⊗ₘ C.day.e.functor.map (M.arrow v)
      s ≫ ((C.toBinaryModel w).ext P Q).hom = s ≫ e.hom) :
    W.Q.map (pull C P Q u v) ≫ C.diagrams P Q ≫ W.Q.map (legsTo (output C P Q) b) =
      W.Q.map (pull C P Q u v) ≫ W.Q.map (legsTo (inputs C P Q) a) := by
  let := C.day.tensor
  let := C.day.derivedTensor
  have eq : orthQ.map (pullPoint C P Q u v) ≫ (C.product P Q).hom =
      orthQ.map (pullPoint C P Q u v) ≫ (coordinates C P Q e).hom := by
    apply (cancel_epi (tensorComparison M C.day P' Q').hom).mp
    unfold pullPoint
    rw [← Category.assoc,← tensorNatural,← Category.assoc _ (orthQ.map _),← tensorNatural]
    apply (cancel_mono (resolved M C.day (box F P Q)).iso.hom).mp
    simp only [coordinates,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc,
      Iso.inv_hom_id,Category.comp_id]
    exact agree
  have comm : pull C P Q u v ≫ legsTo (inputs C P Q) a =
      legsTo (inputs C P' Q') (pullPoint C P Q u v ≫ a) := by
    apply NatTrans.ext
    funext i
    change (pull C P Q u v).app i ≫ (inputs C P Q).cone.ι.app i ≫ a =
      (inputs C P' Q').cone.ι.app i ≫ pullPoint C P Q u v ≫ a
    rw [← Category.assoc,← Category.assoc, pull_comm]
  rw [← Category.assoc,← Functor.map_comp,comm]
  apply roof_of_descend (X := inputs C P' Q') (Y := output C P Q)
  have := (inputs C P' Q').iso
  have := (inputs C P Q).iso
  rw [Augmented.descend,Functor.map_comp,realize_map,Functor.map_comp,← roof,
    ← Category.assoc _ (coordinates _ _ _ _).hom,← eq]
  change _ = (orthQ.map (pullPoint C P Q u v) ≫
    Augmented.descend (A := inputs C P Q) (B := output C P Q) (C.diagrams P Q)) ≫ _
  rw [Augmented.descend,← cancel_epi (orthQ.map (augment (inputs C P' Q').cone)),
    Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc _ (orthQ.map (pullPoint _ _ _ _ _) ≫ _),
    ← Category.assoc,← Functor.map_comp,augment_natural _ _ _ _ (pull_comm C P Q u v),
    Functor.map_comp]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]

theorem left_of_restriction (w : M.Invariance)
    (a : (inputs C (point B) P).cone.pt ⟶ Z) (b : (output C (point B) P).cone.pt ⟶ Z)
    (roof : letI := C.day.derivedTensor
            (coordinates C (point B) P (leftExterior M F C.day.e w (C.toBinaryModel w).u P)).hom ≫
              orthQ.map b = orthQ.map a)
    (u : ThomFunctorSpec.Over P' P) (hp : letI := C.day.derivedTensor
      (C.toBinaryModel w).ext (point B) P' =
        leftExterior M F C.day.e w (C.toBinaryModel w).u P') :
    W.Q.map (pull C (point B) P (.id (point B)) u) ≫ C.diagrams (point B) P ≫
      W.Q.map (legsTo (output C (point B) P) b) =
    W.Q.map (pull C (point B) P (.id (point B)) u) ≫ W.Q.map (legsTo (inputs C (point B) P) a) := by
  let := C.day.derivedTensor
  apply after_pull C (point B) P w _ a b roof (.id (point B)) u
  dsimp only
  have i : M.arrow (.id (point B)) = 𝟙 _ := by
    unfold Realization.arrow
    rw [M.identity,L.map_id]
    rfl
  refine ((C.toBinaryModel w).natural (.id (point B)) u).trans ?_
  rw [hp,
    i,C.day.e.functor.map_id,id_tensorHom]
  exact (leftExterior_natural M F C.day.e (C.toBinaryModel w).u w u).symm


theorem right_of_restriction (w : M.Invariance)
    (a : (inputs C P (point B)).cone.pt ⟶ Z) (b : (output C P (point B)).cone.pt ⟶ Z)
    (roof : letI := C.day.derivedTensor
            (coordinates C P (point B) (rightExterior M F C.day.e w (C.toBinaryModel w).u P)).hom ≫
              orthQ.map b = orthQ.map a)
    (u : ThomFunctorSpec.Over P' P) (hp : letI := C.day.derivedTensor
      (C.toBinaryModel w).ext P' (point B) =
        rightExterior M F C.day.e w (C.toBinaryModel w).u P') :
    W.Q.map (pull C P (point B) u (.id (point B))) ≫ C.diagrams P (point B) ≫
      W.Q.map (legsTo (output C P (point B)) b) =
    W.Q.map (pull C P (point B) u (.id (point B))) ≫ W.Q.map (legsTo (inputs C P (point B)) a) := by
  let := C.day.derivedTensor
  apply after_pull C P (point B) w _ a b roof u (.id (point B))
  dsimp only
  have i : M.arrow (.id (point B)) = 𝟙 _ := by
    unfold Realization.arrow
    rw [M.identity,L.map_id]
    rfl
  refine ((C.toBinaryModel w).natural u (.id (point B))).trans ?_
  rw [hp,
    i,C.day.e.functor.map_id,tensorHom_id]
  exact (rightExterior_natural M F C.day.e (C.toBinaryModel w).u w u).symm


theorem left_pull (w : M.Invariance)
    (a : (inputs C (point B) P).cone.pt ⟶ Z) (b : (output C (point B) P).cone.pt ⟶ Z)
    (roof : letI := C.day.derivedTensor
            (coordinates C (point B) P (leftExterior M F C.day.e w (C.toBinaryModel w).u P)).hom ≫
              orthQ.map b = orthQ.map a)
    (u : ThomFunctorSpec.Over P' P) {r : ℕ} (hp : Block.Presented P' r) :
    W.Q.map (pull C (point B) P (.id (point B)) u) ≫ C.diagrams (point B) P ≫
      W.Q.map (legsTo (output C (point B) P) b) =
    W.Q.map (pull C (point B) P (.id (point B)) u) ≫ W.Q.map (legsTo (inputs C (point B) P) a) := by
  exact left_of_restriction C P w a b roof u (C.presentedLeft w hp)

theorem right_pull (w : M.Invariance)
    (a : (inputs C P (point B)).cone.pt ⟶ Z) (b : (output C P (point B)).cone.pt ⟶ Z)
    (roof : letI := C.day.derivedTensor
            (coordinates C P (point B) (rightExterior M F C.day.e w (C.toBinaryModel w).u P)).hom ≫
              orthQ.map b = orthQ.map a)
    (u : ThomFunctorSpec.Over P' P) {r : ℕ} (hp : Block.Presented P' r) :
    W.Q.map (pull C P (point B) u (.id (point B))) ≫ C.diagrams P (point B) ≫
      W.Q.map (legsTo (output C P (point B)) b) =
    W.Q.map (pull C P (point B) u (.id (point B))) ≫ W.Q.map (legsTo (inputs C P (point B)) a) := by
  exact right_of_restriction C P w a b roof u (C.presentedRight w hp)

theorem coordinates_roof
    (e : letI := C.day.derivedTensor
      Tobj M C.day P ⊗ Tobj M C.day Q ≅ Tobj M C.day (box F P Q)) :
    ∃ (Z : Sp.{0}) (a : (inputs C P Q).cone.pt ⟶ Z) (b : (output C P Q).cone.pt ⟶ Z),
      orthWeak a ∧ orthWeak b ∧ (coordinates C P Q e).hom ≫ orthQ.map b = orthQ.map a := by
  let := C.day.tensor
  let := C.day.mc
  exact comparisonRoof C.day (C.day.cm.prop_tensor _ _ (resolved M C.day P).cof
    (resolved M C.day Q).cof) (coordinates C P Q e)
end UnitCocone

variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)

def UnitCocones : Prop :=
  let C := construction F M w
  let A := C.toBinaryModel w
  letI := A.day.derivedTensor
  (∀ P, UnitCocone.Compatible C (point B) P (leftExterior M F A.day.e w A.u P)) ∧
  (∀ P, UnitCocone.Compatible C P (point B) (rightExterior M F A.day.e w A.u P))

theorem globalUnits_iff :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    UnitCocones F M w ↔
      (∀ P, A.ext (point B) P = leftExterior M F A.day.e w A.u P) ∧
      (∀ P, A.ext P (point B) = rightExterior M F A.day.e w A.u P) := by
  exact and_congr (forall_congr' fun _ => UnitCocone.compatible_iff _ _ _ w _)
    (forall_congr' fun _ => UnitCocone.compatible_iff _ _ _ w _)

theorem unitsModel_of_cocones (h : UnitCocones F M w) :
    ∃ A : BinaryModel F M,
      letI := A.day.derivedTensor
      (∀ P, ∀ (a : M.T (pathBase (leftPath F P)) ⟶ M.T P),
        M.arrow (face (leftPath F P) 1) ≫ a = M.arrow (leftEnd F P) →
        (A.u.hom ▷ Tobj M A.day P) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (leftStart F P) ≫ a) =
          (λ_ _).hom) ∧
      (∀ P, ∀ (a : M.T (pathBase (rightPath F P)) ⟶ M.T P),
        M.arrow (face (rightPath F P) 1) ≫ a = M.arrow (rightEnd F P) →
        (Tobj M A.day P ◁ A.u.hom) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (rightStart F P) ≫ a) =
          (ρ_ _).hom) := by
  let A := (construction F M w).toBinaryModel w
  let := A.day.derivedTensor
  obtain ⟨l,r⟩ := (globalUnits_iff F M w).mp h
  refine ⟨A,?_,?_⟩
  · intro P a ha
    rw [l P]
    exact leftExterior_unit M F A.day.e A.u w P a ha
  · intro P a ha
    rw [r P]
    exact rightExterior_unit M F A.day.e A.u w P a ha

end IndexGeometry.TOP05.ThomFunctor.Exterior

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent
open BottSpaceSpec ThomFunctorSpec Block JointGeometry.Spectra.Specs
open Topology Filtration
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B : BU} {P Q : Base B} (M : Realization B)

/-- An inclusion with a continuous partial inverse on a clopen summand. -/
structure Summand (i : ThomFunctorSpec.Over P Q) where
  s : Set Q.X
  clopen : IsClopen s
  back : C(↥s,P.X)
  inside : ∀ x, i.g x ∈ s
  left : ∀ x, back ⟨i.g x,inside x⟩ = x
  right : ∀ x, i.g (back x) = x.val

namespace Summand
variable {i : ThomFunctorSpec.Over P Q} (U : Summand i)

private theorem extend_clopen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Set X) (hs : IsClopen s) (g : ↥s → Y) (hg : Continuous g) (y : Y)
    [DecidablePred (· ∈ s)] : Continuous (fun x => if h : x ∈ s then g ⟨x,h⟩ else y) := by
  rw [← continuousOn_univ,← Set.union_compl_self s,
    continuousOn_union_iff_of_isClosed hs.1 hs.2.isClosed_compl]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr (fun x => by simp [Set.domRestrict,x.property])
  · exact continuousOn_const.congr (fun x hx => dite_eq_right hx)

def cut (r : ℕ) : Raw Q M.A r → Raw P M.A r := by
  classical
  refine Sum.elim (fun z => if h : z.val.1 ∈ U.s then
    .inl ⟨(U.back ⟨z.val.1,h⟩,z.val.2),?_⟩ else .inr ()) Sum.inr
  apply (supports_iff i _ _).mp
  rw [U.right]
  exact z.property

theorem cut_cont (r : ℕ) : Continuous (U.cut M r) := by
  classical
  let s : Set (Supported Q M.A r) := (fun z => z.val.1) ⁻¹' U.s
  have hs : IsClopen s := U.clopen.preimage continuous_subtype_val.fst
  let g : ↥s → Raw P M.A r := fun z =>
    .inl ⟨(U.back ⟨z.val.val.1,z.property⟩,z.val.val.2), by
      apply (supports_iff i _ _).mp
      rw [U.right]
      exact z.val.property⟩
  have hg : Continuous g :=
    continuous_inl.comp (((U.back.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).fst.subtype_mk _)).prodMk
      (continuous_subtype_val.comp continuous_subtype_val).snd).subtype_mk _)
  exact continuous_sum_dom.mpr ⟨extend_clopen s hs g hg (.inr ()),continuous_inr⟩

theorem cut_pt (r : ℕ) (z : Raw Q M.A r) (h : infinity Q M.A r z) :
    q P M.A r (U.cut M r z) = (level P M.A r).point := by
  apply q_pt
  cases z with
  | inr => trivial
  | inl z =>
    simp only [cut,Sum.elim_inl]
    split
    · exact h
    · trivial

def collapse (r : ℕ) : BasedMap (level Q M.A r) (level P M.A r) := by
  refine ⟨⟨Quot.lift (fun z => q P M.A r (U.cut M r z))
      (fun a b h => (U.cut_pt M r a h.1).trans (U.cut_pt M r b h.2).symm),?_⟩,rfl⟩
  have hq : IsQuotientMap (q Q M.A r) := isQuotientMap_quot_mk
  have cq : Continuous (q P M.A r) := continuous_quot_mk
  exact hq.continuous_iff.mpr (cq.comp (intoK ((U.cut_cont M r).comp ThomFunctor.forget)))

theorem collapse_on (r : ℕ) (x : P.X) y h (h' : Supports P M.A r x y) :
    U.collapse M r (ThomFunctorSpec.mk Q M.A r (i.g x) y h) =
      ThomFunctorSpec.mk P M.A r x y h' := by
  change q P M.A r (U.cut M r (.inl ⟨(i.g x,y),h⟩)) = _
  simp only [cut,Sum.elim_inl,dite_eq_left (U.inside x)]
  congr 2
  exact Subtype.ext (Prod.ext (U.left x) rfl)

theorem collapse_off (r : ℕ) (x : Q.X) (hx : x ∉ U.s) y h :
    U.collapse M r (ThomFunctorSpec.mk Q M.A r x y h) = (level P M.A r).point := by
  change q P M.A r (U.cut M r (.inl ⟨(x,y),h⟩)) = _
  simp only [cut,Sum.elim_inl,dite_eq_right hx]
  rfl

theorem retract_level (r : ℕ) (x : level P M.A r) :
    U.collapse M r (component M i r x) = x := by
  rcases levelCases x with rfl|⟨p,y,h,rfl⟩
  · rw [BasedMap.point_eq,BasedMap.point_eq]
  obtain ⟨h',e⟩ := componentActs M i r p y h
  rw [e,U.collapse_on M r p y h' h]


theorem collapse_step (r : ℕ) (t v : I) (x : level Q M.A r) :
    U.collapse M (r+1) ((M.obj Q).d r (Block.insert _ t v x)) =
      (M.obj P).d r (Block.insert _ t v (U.collapse M r x)) := by
  have zero (S : Base B) : (M.obj S).d r
      (Block.insert _ t v (level S M.A r).point) = (level S M.A (r+1)).point := by
    unfold Block.insert
    rw [suspMk_eq_point (.inr (.inr rfl)),suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
  rcases levelCases x with rfl|⟨x,y,h,rfl⟩
  · rw [zero,BasedMap.point_eq,BasedMap.point_eq,zero]
  by_cases hx : x ∈ U.s
  · let p := U.back ⟨x,hx⟩
    have ep : i.g p = x := U.right ⟨x,hx⟩
    have hp : Supports P M.A r p y := (supports_iff i p y).mp (by rw [ep]; exact h)
    have e : component M i r (ThomFunctorSpec.mk P M.A r p y hp) =
        ThomFunctorSpec.mk Q M.A r x y h := by
      obtain ⟨_,e⟩ := componentActs M i r p y hp
      rw [e]
      unfold ThomFunctorSpec.mk
      congr 1
      exact congrArg Sum.inl (Subtype.ext (Prod.ext ep rfl))
    rw [← e,← componentStep,U.retract_level,U.retract_level]
  · obtain ⟨h',e⟩ := OrderedSmash.Transition.raise_mk M r (fun _ => (t,v)) x y h 1
    change (M.obj Q).d r (Block.insert _ t v (ThomFunctorSpec.mk Q M.A r x y h)) =
      ThomFunctorSpec.mk Q M.A _ x _ h' at e
    rw [e,U.collapse_off M _ x hx,U.collapse_off M _ x hx,zero]

include U in
theorem split : IsSplitMono (M.arrow i) := by
  obtain ⟨a,ha⟩ := mapInterleaved (M.obj Q).stages (M.obj P).stages (U.collapse M)
    (by
      intro r t x
      induction x using Quot.inductionOn with
      | _ b => exact U.collapse_step M r t b.1 b.2)
  have e : M.map i ≫ a = 𝟙 _ := by
    apply CategoryTheory.ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
    have h : (U.collapse M r).comp (component M i r) = BasedMap.id _ :=
      BasedMap.ext (U.retract_level M r)
    have m := (M.formula i r).choose_spec
    have p := (M.obj P).stages r
    have q := (M.obj Q).stages r
    rcases hr with rfl|rfl
    · have k := heComp p.1 q.1 p.1 m.1 (ha r).1
      change HEq _ ((U.collapse M r).comp (component M i r)) at k
      rw [h] at k
      exact DFunLike.congr_fun (congrArg BasedMap.hom (same k (heId p.1))) x
    · have k := heComp p.2.1 q.2.1 p.2.1 m.2.1 (ha r).2
      change HEq _ ((suspMap (U.collapse M r)).comp (suspMap (component M i r))) at k
      rw [← susp_comp,h,susp_id] at k
      exact DFunLike.congr_fun (congrArg BasedMap.hom (same k (heId p.2.1))) x
  refine ⟨⟨⟨L.map a,?_⟩⟩⟩
  unfold Realization.arrow
  rw [← L.map_comp,e,L.map_id]
  rfl

end Summand

variable (F : BottSystem B) (w : M.Invariance)

/-- Both equations for the fixed construction, with no alteration to its maps. -/
def Holds (P : Base B) : Prop :=
  let A := model F M w
  letI := A.day.derivedTensor
  A.ext (point B) P = leftExterior M F A.day.e w A.u P ∧
  A.ext P (point B) = rightExterior M F A.day.e w A.u P

theorem holds_iff (P : Base B) :
    Holds M F w P ↔ leftMap F M w P true = leftMap F M w P false ∧
      rightMap F M w P true = rightMap F M w P false :=
  and_congr (left_iff F M w P).symm (right_iff F M w P).symm

theorem presented {r : ℕ} (hp : Presented P r) : Holds M F w P := by
  obtain ⟨l,r,_⟩ := presentedCoherence F M w
  exact ⟨l _ ⟨_,hp⟩,r _ ⟨_,hp⟩⟩

theorem on_tower (X : Tower P)
    (good : ∀ j, Holds M F w (X.stage j))
    (split : ∀ j, IsSplitMono (M.arrow (X.step (leOfHom (TelescopeSpec.step j))))) :
    Holds M F w P := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  obtain ⟨S,hs,_⟩ := Triangles.suspensionEquivalence.{0}
  let D := X.diagram M ⋙ L
  let c := L.mapCocone (X.cone M)
  have test {Y : H} (f g : M.T P ⟶ Y)
      (k : ∀ i, M.arrow (X.incl i) ≫ f = M.arrow (X.incl i) ≫ g) : f = g := by
    let Z := S.inverse.obj Y
    obtain ⟨l,_,ex,_,sur⟩ := Telescope.milnor S hs D c (X.telescope M) Z
    have zero : TelescopeSpec.restrict D c (S.functor.obj Z)
        ((f - g) ≫ (S.counitIso.app Y).inv) = 0 := by
      apply Subtype.ext
      funext i
      change M.arrow (X.incl i) ≫ (f - g) ≫ _ = 0
      rw [← Category.assoc,Preadditive.comp_sub,k,sub_self,Limits.zero_comp]
    obtain ⟨q,eq⟩ := (ex _).mp zero
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective q
    have hy : Function.Surjective (TelescopeSpec.delta D Z) := by
      apply sur
      intro i x
      have : IsSplitMono (D.map (TelescopeSpec.step i)) := split i
      exact ⟨retraction (D.map (TelescopeSpec.step i)) ≫ x,by simp⟩
    rw [← sub_eq_zero,← cancel_mono (S.counitIso.app Y).inv,Limits.zero_comp,← eq,
      (QuotientAddGroup.eq_zero_iff y).mpr (hy y),map_zero]
  apply (holds_iff M F w _).mpr
  constructor
  · apply test
    intro j
    rw [left_natural,left_natural,((holds_iff M F w _).mp (good j)).1]
  · apply test
    intro j
    rw [right_natural,right_natural,((holds_iff M F w _).mp (good j)).2]

namespace Cutoff
variable (P : Base B) (d : C(P.X,ℕ))

def stage (j : Index) : Base B :=
  ⟨{x : P.X // d x ≤ j.down}, ⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩⟩

def step {i j : Index} (h : i ≤ j) : ThomFunctorSpec.Over (stage P d i) (stage P d j) :=
  ⟨⟨fun x => ⟨x.val,le_trans x.property h⟩,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩

def piece {i j : Index} (h : i ≤ j) : Summand (step P d h) where
  s := {x | d x.val ≤ i.down}
  clopen := (isClopen_discrete (Set.Iic i.down)).preimage (d.continuous.comp continuous_subtype_val)
  back := ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  inside x := x.property
  left _ := rfl
  right _ := rfl

def filtration : Tower P where
  stage := stage P d
  incl _ := ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩
  step := step P d
  triangle _ _ := rfl
  embedding j := (isClosed_Iic.preimage d.continuous).isClosedEmbedding_subtypeVal
  cofinal K hk := by
    obtain ⟨n,hn⟩ := (hk.image d.continuous).finite_of_discrete.bddAbove
    exact ⟨⟨n⟩,fun x hx => ⟨⟨x,hn (Set.mem_image_of_mem _ hx)⟩,rfl⟩⟩

theorem units (good : ∀ i, Holds M F w (stage P d i)) : Holds M F w P :=
  on_tower M F w (filtration P d) good
    (fun i => (piece P d (leOfHom (TelescopeSpec.step i))).split M)

end Cutoff

/-- A continuous, pointwise stage bound suffices. Its range may be unbounded. -/
theorem of_bound (E : Exhaustion B) (d : C(P.X,ℕ))
    (bound : ∀ x, P.f x ∈ E.sets ⟨d x⟩) : Holds M F w P := by
  apply Cutoff.units M F w P d
  intro i
  let j : ThomFunctorSpec.Over (Cutoff.stage P d i) (part E P i) :=
    ⟨⟨fun x => ⟨x.val,E.mono (show (⟨d x.val⟩ : Index) ≤ i from x.property) (bound x.val)⟩,
      continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
  obtain ⟨_,h⟩ := boundedPart F E P i
  exact presented M F w (h.pull j)

/-- Moving the base by a stable equivalence over BU preserves and reflects
the equations, using naturality of the prescribed cylinder transports. -/
theorem along (u : ThomFunctorSpec.Over P Q) (hu : IsIso (M.arrow u)) :
    Holds M F w P ↔ Holds M F w Q := by
  rw [holds_iff,holds_iff]
  have l := leftTransport_natural M F w u
  have r := rightTransport_natural M F w u
  constructor
  · rintro ⟨hl,hr⟩
    constructor <;> apply (cancel_epi (M.arrow u)).mp
    · rw [left_natural,left_natural,hl]
    · rw [right_natural,right_natural,hr]
  · rintro ⟨hl,hr⟩
    constructor
    · apply (cancel_mono (leftTransport M F w P).hom).mp
      apply (cancel_mono (M.arrow u)).mp
      rw [Category.assoc,Category.assoc,← l,← Category.assoc,← Category.assoc,
        ← left_natural,← left_natural,hl]
    · apply (cancel_mono (rightTransport M F w P).hom).mp
      apply (cancel_mono (M.arrow u)).mp
      rw [Category.assoc,Category.assoc,← r,← Category.assoc,← Category.assoc,
        ← right_natural,← right_natural,hr]

theorem along_homotopy (g : C(P.X,Q.X))
    (hg : JointTopology.Homotopy.HPi.Spec.weakEquivalence g)
    (h : P.f.Homotopic (Q.f.comp g)) : Holds M F w P ↔ Holds M F w Q := by
  obtain ⟨H⟩ := h
  let R : Base B := ⟨I × P.X,H.toContinuousMap⟩
  let D : Base B := ⟨P.X,Q.f.comp g⟩
  let a : ThomFunctorSpec.Over P R := ⟨sectionAt _ 0,H.map_zero_left⟩
  let b : ThomFunctorSpec.Over D R := ⟨sectionAt _ 1,H.map_one_left⟩
  let c : ThomFunctorSpec.Over D Q := ⟨g,fun _ => rfl⟩
  exact (along M F w a (w a (sectionWeak _ 0))).trans
    ((along M F w b (w b (sectionWeak _ 1))).symm.trans (along M F w c (w c hg)))

namespace Components
variable (P : Base B)
abbrev fiber (i : ZerothHomotopy P.X) := {x : P.X // ZerothHomotopy.mk x = i}

def cover : Base B :=
  ⟨Σ i, fiber P i,⟨fun x => P.f x.2.val,
    continuous_sigma (fun _ => P.f.continuous.comp continuous_subtype_val)⟩⟩

def projection : ThomFunctorSpec.Over (cover P) P :=
  ⟨⟨fun x => x.2.val,continuous_sigma (fun _ => continuous_subtype_val)⟩,fun _ => rfl⟩

theorem injective : Function.Injective (projection P).g := by
  rintro ⟨i,⟨x,h⟩⟩ ⟨j,⟨y,k⟩⟩ e
  change x = y at e
  subst y i j
  rfl

/-- Splitting the topology into path components is harmless for the
realization. Each disk, including the zero-dimensional test, lifts in
one summand. -/
theorem weak : JointTopology.Homotopy.HPi.Spec.weakEquivalence (projection P).g := by
  apply LevelModel.weakOfBoundary
  intro n a b eq
  let f : C(LevelSpec.Disk n,P.X) := b
  let j := ZerothHomotopy.mk (f 0)
  have h (x : LevelSpec.Disk n) : ZerothHomotopy.mk (f x) = j := by
    let p : Path x (0 : LevelSpec.Disk n) :=
      ⟨⟨fun t k => unitInterval.symm t * x k,by fun_prop⟩,
       by ext k; simp,by ext k; simp⟩
    exact ZerothHomotopy.sound (p.map f.continuous)
  let l : C(LevelSpec.Disk n,(cover P).X) :=
    ⟨fun x => ⟨j,⟨f x,h x⟩⟩,continuous_sigmaMk.comp (f.continuous.subtype_mk h)⟩
  refine ⟨l,ContinuousMap.ext fun x => injective P ?_,rfl⟩
  exact (DFunLike.congr_fun eq x).symm

def replace (g : ∀ i, C(fiber P i,B.Space)) : Base B :=
  ⟨(cover P).X,⟨fun x => g x.1 x.2,continuous_sigma (fun i => (g i).continuous)⟩⟩

theorem deform (g : ∀ i, C(fiber P i,B.Space))
    (h : ∀ i, (g i).Homotopic ⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩) :
    (replace P g).f.Homotopic (P.f.comp (projection P).g) := by
  let H := fun i => (h i).some
  let a : C((cover P).X,C(I,B.Space)) :=
    ⟨fun x => ((H x.1).toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩).curry x.2,
      continuous_sigma (fun i => ((H i).toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩).curry.continuous)⟩
  exact ⟨⟨a.uncurry.comp ⟨Prod.swap,continuous_swap⟩,fun x => (H x.1).map_zero_left x.2,
    fun x => (H x.1).map_one_left x.2⟩⟩
end Components

/-- The classifying map may have a different finite presentation up to
homotopy on each path component. Neither openness of the components nor
a common rank or ambient dimension is required. -/
theorem componentwise (P : Base B) (E : Exhaustion B)
    (h : ∀ i, ∃ (n : ℕ) (g : C(Components.fiber P i,B.Space)),
      (∀ x, g x ∈ E.sets ⟨n⟩) ∧
      g.Homotopic ⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩) :
    Holds M F w P := by
  choose n g hn hg using h
  let d : C((Components.replace P g).X,ℕ) :=
    ⟨fun x => n x.1,continuous_sigma (fun i => continuous_const (y := n i))⟩
  exact (along_homotopy M F w (P := Components.replace P g) (Q := P)
    (Components.projection P).g (Components.weak P) (Components.deform P g hg)).mp
      (of_bound M F w E d (fun x => hn x.1 x.2))


theorem componentwise_compact (P : Base B)
    (h : ∀ i, ∃ (K : Set B.Space) (g : C(Components.fiber P i,B.Space)),
      IsCompact K ∧ (∀ x, g x ∈ K) ∧
      g.Homotopic ⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩) :
    Holds M F w P := by
  let E := (construction F M w).exhaustion
  apply componentwise M F w P E
  intro i
  obtain ⟨K,g,hK,hg,e⟩ := h i
  obtain ⟨j,hj⟩ := E.captures K hK
  exact ⟨j.down,g,fun x => hj (hg x),e⟩

/-- The union of all members of the actual exhaustion, kept disjoint.
It has no imposed uniform rank bound. -/
def family (E : Exhaustion B) (P : Base B) : Base B :=
  ⟨Σ i : Index, (part E P i).X,
    ⟨fun x => (part E P x.1).f x.2,continuous_sigma (fun i => (part E P i).f.continuous)⟩⟩

def fold (E : Exhaustion B) (P : Base B) : ThomFunctorSpec.Over (family E P) P :=
  ⟨⟨fun x => x.2.val,continuous_sigma (fun _ => continuous_subtype_val)⟩,fun _ => rfl⟩

theorem family_units (E : Exhaustion B) (P : Base B) : Holds M F w (family E P) := by
  let d : C((family E P).X,ℕ) :=
    ⟨fun x => x.1.down,continuous_sigma (fun i => continuous_const (y := i.down))⟩
  exact of_bound M F w E d (fun x => x.2.property)

theorem fold_units (E : Exhaustion B) (P : Base B) :
    let j := M.arrow (fold E P)
    (j ≫ leftMap F M w P true = j ≫ leftMap F M w P false) ∧
    (j ≫ rightMap F M w P true = j ≫ rightMap F M w P false) := by
  obtain ⟨hl,hr⟩ := (holds_iff M F w _).mp (family_units M F w E P)
  dsimp only
  rw [left_natural,left_natural,right_natural,right_natural,hl,hr]
  exact ⟨rfl,rfl⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent.Height
open BottSpaceSpec ThomFunctorSpec Filtration Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} (E : Exhaustion B) (P : Base B) (M : Realization B)

/-- A real height records how far one has travelled in the exhaustion.
No local boundedness assumption is made about the original classifying map. -/
def total : Base B :=
  ⟨{z : P.X × ℝ // ∃ i : Index, (i.down : ℝ) ≤ z.2 ∧ P.f z.1 ∈ E.sets i},
    ⟨fun z => P.f z.val.1,P.f.continuous.comp continuous_subtype_val.fst⟩⟩

def project : ThomFunctorSpec.Over (total E P) P :=
  ⟨⟨fun z => z.val.1,continuous_subtype_val.fst⟩,fun _ => rfl⟩

def time : C((total E P).X,ℝ) := ⟨fun z => z.val.2,continuous_subtype_val.snd⟩

theorem nonneg (x : (total E P).X) : 0 ≤ time E P x := by
  obtain ⟨i,hi,_⟩ := x.property
  exact le_trans (Nat.cast_nonneg _) hi

theorem bounded (x : (total E P).X) (i : Index) (h : time E P x ≤ (i.down : ℝ)) :
    (total E P).f x ∈ E.sets i := by
  obtain ⟨j,hj,hx⟩ := x.property
  have e : (j.down : ℝ) ≤ (i.down : ℝ) := hj.trans h
  exact E.mono (show j ≤ i from Nat.cast_le.mp e) hx

def piece (i : Index) : Base B :=
  ⟨{z : (total E P).X // time E P z ≤ (i.down : ℝ)},
    ⟨fun x => (total E P).f x.val,(total E P).f.continuous.comp continuous_subtype_val⟩⟩

def stairs : Tower (total E P) where
  stage := piece E P
  incl _ := ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩
  step h := ⟨⟨fun x => ⟨x.val,x.property.trans (Nat.cast_le.mpr h)⟩,
    continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
  triangle _ _ := rfl
  embedding _ := (isClosed_le (time E P).continuous continuous_const).isClosedEmbedding_subtypeVal
  cofinal K hk := by
    obtain ⟨a,ha⟩ := (hk.image (time E P).continuous).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_ge a
    exact ⟨⟨n⟩,fun x hx => ⟨⟨x,(ha (Set.mem_image_of_mem _ hx)).trans hn⟩,rfl⟩⟩

def down (i : Index) : ThomFunctorSpec.Over (piece E P i) (part E P i) :=
  ⟨⟨fun z => ⟨z.val.val.1,bounded E P z.val i z.property⟩,
    (continuous_subtype_val.fst.comp continuous_subtype_val).subtype_mk _⟩,fun _ => rfl⟩

def top (i : Index) : ThomFunctorSpec.Over (part E P i) (piece E P i) :=
  ⟨⟨fun z => ⟨⟨(z.val,i.down),i,le_rfl,z.property⟩,le_rfl⟩,
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _⟩,fun _ => rfl⟩

theorem down_iso (i : Index) : IsIso (M.arrow (down E P i)) := by
  let v (z : I × (piece E P i).X) :=
    (1 - z.1.val) * (i.down : ℝ) + z.1.val * time E P z.2.val
  have a (z) : time E P z.2.val ≤ v z := by
    unfold v
    nlinarith [z.2.property,z.1.property.2]
  have b (z) : v z ≤ (i.down : ℝ) := by
    unfold v
    nlinarith [z.2.property,z.1.property.1]
  let l : C(I × (piece E P i).X,(piece E P i).X) :=
    ⟨fun z => ⟨⟨(z.2.val.val.1,v z),by
      obtain ⟨j,hj,hx⟩ := z.2.val.property
      exact ⟨j,hj.trans (a z),hx⟩⟩,b z⟩,by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).fst).prodMk
          (show Continuous v by unfold v; fun_prop)⟩
  let h : ((down E P i).thenMap (top E P i)).g.Homotopy (.id _) := by
    refine ⟨l,fun z => Subtype.ext (Subtype.ext (Prod.ext rfl ?_)),
      fun z => Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
    · change v (0,z) = (i.down : ℝ)
      simp [v]
    · change v (1,z) = time E P z.val
      simp [v]
  exact overEquivalence M _ (top E P i) h (ContinuousMap.Homotopy.refl _)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The projections to the original stages commute strictly with growth.
Only invertibility of this specified map uses telescope detection. -/
theorem project_iso : IsIso (M.arrow (project E P)) := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  let X := stairs E P
  let Y := tower E P
  let e : (X.diagram M ⋙ L) ≅ (Y.diagram M ⋙ L) := by
    have (i : Index) : IsIso (M.arrow (down E P i)) := down_iso E P M i
    exact NatIso.ofComponents (fun i => asIso (M.arrow (down E P i)))
      (fun {i j} f => arrowSquare M (X.step (leOfHom f)) (down E P j)
        (down E P i) (Y.step (leOfHom f)) (fun _ => rfl))
  exact invertComparison (X.telescope M) (Y.telescope M) e (M.arrow (project E P))
    (fun i => arrowSquare M (X.incl i) _ (down E P i) (Y.incl i) (fun _ => rfl))

theorem holds (F : BottSystem B) (w : M.Invariance) :
    Holds M F w (total E P) ↔ Holds M F w P :=
  along M F w _ (project_iso E P M)


/-- The two unions of alternate open intervals. Within either union the
interval number gives a continuous bound on the exhaustion. -/
def band (k n : ℕ) := Set.Ioo ((2:ℝ)*n+k-1) ((2:ℝ)*n+k+1)
def strips (k : ℕ) : Set (total E P).X :=
  ⋃ n : ℕ, (time E P) ⁻¹' band k n

theorem strips_open (k : ℕ) : IsOpen (strips E P k) :=
  isOpen_iUnion fun _ => isOpen_Ioo.preimage (time E P).continuous

theorem covering : strips E P 0 ∪ strips E P 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let n := ⌊time E P x⌋₊
  have lo : (n : ℝ) ≤ time E P x := Nat.floor_le (nonneg E P x)
  have hi : time E P x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases h with h|h
  · apply Or.inl
    refine Set.mem_iUnion.mpr ⟨n/2,?_⟩
    change time E P x ∈ Set.Ioo _ _
    have e : (n : ℝ) = 2*((n/2 : ℕ) : ℝ) := by exact_mod_cast h
    constructor <;> norm_num <;> linarith
  · apply Or.inr
    refine Set.mem_iUnion.mpr ⟨n/2,?_⟩
    change time E P x ∈ Set.Ioo _ _
    have e : (n : ℝ) = 2*((n/2 : ℕ) : ℝ)+1 := by exact_mod_cast h
    constructor <;> norm_num <;> linarith

theorem band_unique {k m n : ℕ} {x : ℝ} (h : x ∈ band k m) (j : x ∈ band k n) : m = n := by
  rcases lt_trichotomy m n with l|e|l
  · have a : (m : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast l
    linarith [h.2,j.1]
  · exact e
  · have a : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast l
    linarith [j.2,h.1]

variable (F : BottSystem B) (w : M.Invariance)

/-- This applies also to the intersection and to arbitrary parameters
mapping into one member of the cover. -/
theorem on_strips {Q : Base B} (u : ThomFunctorSpec.Over Q (total E P)) (k : ℕ)
    (hu : ∀ x, u.g x ∈ strips E P k) : Holds M F w Q := by
  let t := (time E P).comp u.g
  have h (x : Q.X) : ∃ n, t x ∈ band k n := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hu x)
    exact ⟨i,hi⟩
  choose n hn using h
  have c : Continuous n := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.congr (continuousAt_const (y := n x))
    filter_upwards [t.continuous.continuousAt (isOpen_Ioo.mem_nhds (hn x))] with y hy
    exact band_unique hy (hn y)
  let d : C(Q.X,ℕ) := ⟨fun x => 2*n x+k+1,by fun_prop⟩
  apply of_bound M F w (P := Q) E d
  intro x
  rw [← u.over x]
  apply bounded
  change t x ≤ ((2*n x+k+1 : ℕ) : ℝ)
  push_cast
  exact (hn x).2.le

def restrictBase (R : Base B) (s : Set R.X) : Base B :=
  ⟨↥s,⟨fun x => R.f x.val,R.f.continuous.comp continuous_subtype_val⟩⟩

theorem strip_units (k : ℕ) :
    Holds M F w (restrictBase (total E P) (strips E P k)) :=
  on_strips E P M F w ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩ k
    (fun x => x.property)

theorem overlap_units :
    Holds M F w (restrictBase (total E P) (strips E P 0 ∩ strips E P 1)) :=
  on_strips E P M F w ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩ 0
    (fun x => x.property.1)


end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent.Height

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent
open BottSpaceSpec ThomFunctorSpec Filtration
open _root_.IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent.Height
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)

/-- Binary gluing for this particular pair of comparisons. The implication
is only asserted here as the remaining condition, not as a general
principle about maps in the stable category. -/
def OpenGluing : Prop :=
  ∀ (R : Base B) (U V : Set R.X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    Holds M F w (restrictBase R U) → Holds M F w (restrictBase R V) →
    Holds M F w (restrictBase R (U ∩ V)) → Holds M F w R

theorem of_openGluing (h : OpenGluing F M w) (P : Base B) : Holds M F w P := by
  let E := (construction F M w).exhaustion
  apply (Height.holds E P M F w).mp
  exact h _ _ _ (strips_open E P 0) (strips_open E P 1) (covering E P)
    (strip_units E P M F w 0) (strip_units E P M F w 1) (overlap_units E P M F w)

theorem cocones_iff_gluing : UnitCocones F M w ↔ OpenGluing F M w := by
  constructor
  · intro h R _ _ _ _ _ _ _ _
    obtain ⟨l,r⟩ := (globalUnits_iff F M w).mp h
    exact ⟨l R,r R⟩
  · intro h
    apply (globalUnits_iff F M w).mpr
    exact ⟨fun P => (of_openGluing F M w h P).1,fun P => (of_openGluing F M w h P).2⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open UnitCocone OrthogonalSpec OrthogonalComparison ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    {P Q : Base B}
local notation "C₀" => construction F M w

/-- A single roof for each side compares the whole pairing after
precomposition by every parameter on which the unit equations hold. -/
theorem common_left_roof (P : Base B) :
    let C := C₀
    let A := C.toBinaryModel w
    letI := C.day.derivedTensor
    ∃ (Z : Sp.{0}) (a : (inputs C (point B) P).cone.pt ⟶ Z)
      (b : (output C (point B) P).cone.pt ⟶ Z),
      orthWeak a ∧ orthWeak b ∧
      (coordinates C (point B) P (leftExterior M F C.day.e w A.u P)).hom ≫ orthQ.map b =
        orthQ.map a ∧
      ∀ {Q} (u : ThomFunctorSpec.Over Q P), Holds M F w Q →
        W.Q.map (pull C (point B) P (.id (point B)) u) ≫ C.diagrams (point B) P ≫
          W.Q.map (legsTo (output C (point B) P) b) =
        W.Q.map (pull C (point B) P (.id (point B)) u) ≫ W.Q.map (legsTo (inputs C (point B) P) a) := by
  let C := C₀
  let := C.day.derivedTensor
  obtain ⟨Z,a,b,ha,hb,e⟩ := coordinates_roof C (point B) P
    (leftExterior M F C.day.e w (C.toBinaryModel w).u P)
  exact ⟨Z,a,b,ha,hb,e,fun u h => left_of_restriction C P w a b e u h.1⟩

theorem common_right_roof (P : Base B) :
    let C := C₀
    let A := C.toBinaryModel w
    letI := C.day.derivedTensor
    ∃ (Z : Sp.{0}) (a : (inputs C P (point B)).cone.pt ⟶ Z)
      (b : (output C P (point B)).cone.pt ⟶ Z),
      orthWeak a ∧ orthWeak b ∧
      (coordinates C P (point B) (rightExterior M F C.day.e w A.u P)).hom ≫ orthQ.map b =
        orthQ.map a ∧
      ∀ {Q} (u : ThomFunctorSpec.Over Q P), Holds M F w Q →
        W.Q.map (pull C P (point B) u (.id (point B))) ≫ C.diagrams P (point B) ≫
          W.Q.map (legsTo (output C P (point B)) b) =
        W.Q.map (pull C P (point B) u (.id (point B))) ≫ W.Q.map (legsTo (inputs C P (point B)) a) := by
  let C := C₀
  let := C.day.derivedTensor
  obtain ⟨Z,a,b,ha,hb,e⟩ := coordinates_roof C P (point B)
    (rightExterior M F C.day.e w (C.toBinaryModel w).u P)
  exact ⟨Z,a,b,ha,hb,e,fun u h => right_of_restriction C P w a b e u h.2⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent
open BottSpaceSpec ThomFunctorSpec Filtration JointGeometry.StableExact.Specs
open JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (E : Exhaustion B) (P : Base B) [p : Preadditive H]

/-- The restriction along the fold is zero, so a difference lifts to
the relative Thom object. The choice of lift is immaterial modulo
precomposition by the cone boundary. -/
theorem relative_test {Y : H} (f g : M.T P ⟶ Y)
    (h : M.arrow (fold E P) ≫ f = M.arrow (fold E P) ≫ g) :
    let a := M.map (fold E P)
    let i := L.map (convenientCofiberInclusion a)
    let d := L.map (convenientBoundary a)
    ∃ l : M.relative (fold E P) ⟶ Y,
      i ≫ l = f - g ∧
      (f = g ↔ ∃ b, d ≫ b = l) ∧
      ∀ k : M.relative (fold E P) ⟶ Y, i ≫ k = f - g → ∃ b, d ≫ b = k - l := by
  let a := M.map (fold E P)
  let i := L.map (convenientCofiberInclusion a)
  obtain ⟨e₁,e₂,_⟩ := Triangles.exactness p a
  have z : M.arrow (fold E P) ≫ (f - g) = 0 := by
    rw [Preadditive.comp_sub,h,sub_self]
  obtain ⟨l,hl⟩ := ((e₁ Y).1 _).mp z
  change i ≫ l = f - g at hl
  refine ⟨l,hl,?_,?_⟩
  · rw [← sub_eq_zero,← hl]
    exact (e₂ Y).1 l
  · intro k hk
    apply ((e₂ Y).1 _).mp
    change i ≫ (k - (show M.relative (fold E P) ⟶ Y from l)) = 0
    rw [Preadditive.comp_sub,hl,hk,sub_self]

/-- A pair of classes on one mapping cone measures the two unit defects.
The criterion asks for boundary factorizations. It allows
nonzero relative lifts. -/
theorem fold_obstructions :
    let a := M.map (fold E P)
    let i := L.map (convenientCofiberInclusion a)
    let d := L.map (convenientBoundary a)
    ∃ (l : M.relative (fold E P) ⟶ M.T (box F (point B) P))
      (r : M.relative (fold E P) ⟶ M.T (box F P (point B))),
      i ≫ l = leftMap F M w P true - leftMap F M w P false ∧
      i ≫ r = rightMap F M w P true - rightMap F M w P false ∧
      (Holds M F w P ↔ (∃ x, d ≫ x = l) ∧ (∃ y, d ≫ y = r)) := by
  obtain ⟨hl,hr⟩ := fold_units M F w E P
  obtain ⟨l,el,il,_⟩ := relative_test M E P _ _ hl
  obtain ⟨r,er,ir,_⟩ := relative_test M E P _ _ hr
  exact ⟨l,r,el,er,(holds_iff M F w P).trans (and_congr il ir)⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent
open BottSpaceSpec ThomFunctorSpec Filtration
set_option backward.isDefEq.respectTransparency false

namespace Restrictions
variable (D : Index ⥤ H) (Z : H)
abbrev atStage (i : ℕ) := D.obj ⟨i⟩ ⟶ Z
def transition {i j : ℕ} (h : i ≤ j) : D.obj ⟨i⟩ ⟶ D.obj ⟨j⟩ :=
  D.map (homOfLE h)

theorem trans {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) :
    transition D (h.trans e) = transition D h ≫ transition D e :=
  D.map_comp _ _

/-- Eventual stabilization of images, with no prescribed rate. -/
def Stabilizes : Prop :=
  ∀ i : ℕ, ∃ j, ∃ h : i ≤ j, ∀ k (e : j ≤ k) (x : atStage D Z j),
    ∃ z : atStage D Z k, transition D (h.trans e) ≫ z = transition D h ≫ x

variable [Preadditive H] (y : ∀ i, atStage D Z i)

/-- Back substitution in the inhomogeneous Milnor equations. -/
def back {i j : ℕ} (h : i ≤ j) (x : atStage D Z j) : atStage D Z i :=
  Nat.decreasingInduction (motive := fun m _ => atStage D Z m)
    (fun m _ a => y m + transition D (Nat.le_succ m) ≫ a) x h

theorem chain {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) (x : atStage D Z k) :
    back D Z y (h.trans e) x = back D Z y h (back D Z y e x) :=
  Nat.decreasingInduction_trans (motive := fun m _ => atStage D Z m) h e
    (fun m _ a => y m + transition D (Nat.le_succ m) ≫ a) x

theorem linear_part {i j : ℕ} (h : i ≤ j) (x z : atStage D Z j) :
    back D Z y h x - back D Z y h z = transition D h ≫ (x - z) := by
  induction h using Nat.decreasingInduction with
  | self =>
    simp [back,Nat.decreasingInduction_self,transition]
  | of_succ m hm ih =>
    rw [show back D Z y _ x = y m + transition D (Nat.le_succ m) ≫ back D Z y hm x from
          Nat.decreasingInduction_succ_left (motive := fun n _ => atStage D Z n)
            (fun n _ a => y n + transition D (Nat.le_succ n) ≫ a) x hm _,
        show back D Z y _ z = y m + transition D (Nat.le_succ m) ≫ back D Z y hm z from
          Nat.decreasingInduction_succ_left (motive := fun n _ => atStage D Z n)
            (fun n _ a => y n + transition D (Nat.le_succ n) ≫ a) z hm _,
        add_sub_add_left_eq_sub,← Preadditive.comp_sub,ih,trans D (Nat.le_succ m) hm,
        Category.assoc]

def extendible (i : ℕ) (x : atStage D Z i) : Prop :=
  ∀ j (h : i ≤ j), ∃ z, back D Z y h z = x

theorem stable_back (s : Stabilizes D Z) (i : ℕ) :
    ∃ j, ∃ h : i ≤ j, ∀ x, extendible D Z y i (back D Z y h x) := by
  obtain ⟨j,h,e⟩ := s i
  refine ⟨j,h,?_⟩
  intro x k a
  rcases le_total k j with b|b
  · exact ⟨_,(chain D Z y a b x).symm⟩
  obtain ⟨z,hz⟩ := e k b (x - back D Z y b 0)
  refine ⟨z,?_⟩
  suffices back D Z y a z - back D Z y a 0 = back D Z y h x - back D Z y a 0 from sub_left_inj.mp this
  rw [linear_part,sub_zero,hz,← linear_part,← chain D Z y h b]

theorem delta_surjective (s : Stabilizes D Z) :
    Function.Surjective (TelescopeSpec.delta D Z) := by
  intro t
  let b : ∀ i, atStage D Z i := fun i => t ⟨i⟩
  let V (i : ℕ) := {x // extendible D Z b i x}
  obtain ⟨j,h,hj⟩ := stable_back D Z b s 0
  let v : V 0 := ⟨_,hj 0⟩
  have lift (i : ℕ) (x : V i) :
      ∃ z : V (i+1), x.val = b i + transition D (Nat.le_succ i) ≫ z.val := by
    obtain ⟨k,e,he⟩ := stable_back D Z b s (i+1)
    obtain ⟨z,hz⟩ := x.property k (Nat.le_of_succ_le e)
    refine ⟨⟨_,he z⟩,?_⟩
    rw [← hz]
    exact Nat.decreasingInduction_succ_left (motive := fun n _ => atStage D Z n)
      (fun n _ a => b n + transition D (Nat.le_succ n) ≫ a) z e _
  choose r hr using lift
  let u : ∀ i, V i := Nat.rec v r
  refine ⟨fun i => (u i.down).val,?_⟩
  funext i
  change (u i.down).val - transition D (Nat.le_succ i.down) ≫ (r _ (u i.down)).val = b i.down
  exact sub_eq_iff_eq_add.mpr (hr _ _)

end Restrictions
end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent
open BottSpaceSpec ThomFunctorSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableExact.Specs
set_option backward.isDefEq.respectTransparency false

namespace Restrictions
variable (D : Index ⥤ H) (Z : H)
def image {i j : ℕ} (h : i ≤ j) : Set (atStage D Z i) :=
  Set.range (fun x : atStage D Z j => transition D h ≫ x)

theorem decreasing {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) :
    image D Z (h.trans e) ⊆ image D Z h := by
  rintro _ ⟨x,rfl⟩
  exact ⟨transition D e ≫ x,by dsimp only; rw [trans D h e,Category.assoc]⟩

theorem of_finite_image
    (fin : ∀ i, ∃ j, ∃ h : i ≤ j, (image D Z h).Finite) : Stabilizes D Z := by
  classical
  intro i
  obtain ⟨m,a,ha⟩ := fin i
  have nonempty : ∃ n : ℕ, ∃ j, ∃ e : m ≤ j, (image D Z (a.trans e)).ncard = n :=
    ⟨_,m,le_rfl,rfl⟩
  obtain ⟨j,e,hj⟩ := Nat.find_spec nonempty
  refine ⟨j,a.trans e,?_⟩
  intro k f x
  have eq : image D Z (a.trans (e.trans f)) = image D Z (a.trans e) := by
    apply Set.eq_of_subset_of_ncard_le (decreasing D Z (a.trans e) f) _ (ha.subset (decreasing D Z a e))
    rw [hj]
    exact Nat.find_min' nonempty ⟨k,e.trans f,rfl⟩
  exact eq.symm.subset (show transition D (a.trans e) ≫ x ∈ image D Z (a.trans e) from ⟨x,rfl⟩)

/-- A retraction need only be defined on the image of an earlier stage,
in the sense of the displayed composite. -/
theorem of_factor
    (lift : ∀ i, ∃ j, ∃ h : i ≤ j, ∀ k (e : j ≤ k),
      ∃ r : D.obj ⟨k⟩ ⟶ D.obj ⟨j⟩, transition D (h.trans e) ≫ r = transition D h) :
    Stabilizes D Z := by
  intro i
  obtain ⟨j,h,l⟩ := lift i
  refine ⟨j,h,?_⟩
  intro k e x
  obtain ⟨r,hr⟩ := l k e
  exact ⟨r ≫ x,by rw [← Category.assoc,hr]⟩

end Restrictions

variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
  {P : Base B} (X : Tower P) (S : H ≌ H)
  (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor))

include hs in
theorem tower_detect {Y : H} (f g : M.T P ⟶ Y)
    (parts : ∀ i, M.arrow (X.incl i) ≫ f = M.arrow (X.incl i) ≫ g)
    (s : Restrictions.Stabilizes (X.diagram M ⋙ L) (S.inverse.obj Y)) : f = g := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  obtain ⟨_,y,_,_,iff⟩ := tower_obstruction M X f g parts S hs
  exact iff.mpr (Restrictions.delta_surjective _ _ s y)

include hs in
theorem units_on_stabilizing_tower (good : ∀ i, Holds M F w (X.stage i))
    (s : Restrictions.Stabilizes (X.diagram M ⋙ L) (S.inverse.obj (M.T P))) :
    Holds M F w P := by
  apply (holds_iff M F w P).mpr
  constructor
  · apply (cancel_mono (leftTransport M F w P).hom).mp
    apply tower_detect M X S hs _ _ _ s
    intro i
    rw [← Category.assoc,← Category.assoc (M.arrow _),left_natural,left_natural,
      ((holds_iff M F w _).mp (good i)).1]
  · apply (cancel_mono (rightTransport M F w P).hom).mp
    apply tower_detect M X S hs _ _ _ s
    intro i
    rw [← Category.assoc,← Category.assoc (M.arrow _),right_natural,right_natural,
      ((holds_iff M F w _).mp (good i)).2]

theorem units_of_factor (good : ∀ i, Holds M F w (X.stage i))
    (lift : ∀ i : ℕ, ∃ j, ∃ h : i ≤ j, ∀ k (e : j ≤ k),
      ∃ r : M.T (X.stage ⟨k⟩) ⟶ M.T (X.stage ⟨j⟩),
        M.arrow (X.step (i := ⟨i⟩) (j := ⟨k⟩) (h.trans e)) ≫ r =
          M.arrow (X.step (i := ⟨i⟩) (j := ⟨j⟩) h)) :
    Holds M F w P := by
  obtain ⟨S,hs,_⟩ := Triangles.suspensionEquivalence.{0}
  exact units_on_stabilizing_tower M F w X S hs good (Restrictions.of_factor _ _ lift)

end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent
open BottSpaceSpec ThomFunctorSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableExact.Specs
set_option backward.isDefEq.respectTransparency false
namespace Restrictions
variable (D : Index ⥤ H) (Z : H)

/-- A failure to stabilize gives a strictly decreasing sequence of
extension subgroups inside one fixed morphism group. -/
theorem strict_chain (bad : ¬ Stabilizes D Z) :
    ∃ i : ℕ, ∃ n : ℕ → ℕ, ∃ h : ∀ a, i ≤ n a, StrictMono n ∧
      StrictAnti (fun a => image D Z (h a)) := by
  classical
  unfold Stabilizes at bad
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  have drop (j : Set.Ici i) : ∃ k : Set.Ici i,
      j.val < k.val ∧ image D Z k.property ⊂ image D Z j.property := by
    obtain ⟨k,e,x,hx⟩ := hi j.val j.property
    have out : transition D j.property ≫ x ∉ image D Z (j.property.trans e) := by
      rintro ⟨z,hz⟩
      exact hx z hz
    have ne : j.val ≠ k := by
      rintro rfl
      exact out ⟨x,rfl⟩
    exact ⟨⟨k,j.property.trans e⟩,lt_of_le_of_ne e ne,
      decreasing D Z j.property e,fun a => out (a ⟨x,rfl⟩)⟩
  choose f hf using drop
  let u : ℕ → Set.Ici i := Nat.rec ⟨i,Set.mem_Ici.mpr le_rfl⟩ (fun _ x => f x)
  exact ⟨i,fun a => (u a).val,fun a => (u a).property,
    strictMono_nat_of_lt_succ (fun a => (hf (u a)).1),
    strictAnti_nat_of_succ_lt (fun a => (hf (u a)).2)⟩

end Restrictions

variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
  (E : Exhaustion B) (P : Base B) (S : H ≌ H)
  (hs : Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor))

include hs in
theorem after_test {Y : H}
    (s : Restrictions.Stabilizes ((tower E P).diagram M ⋙ L) (S.inverse.obj Y))
    (a : M.T (box F (point B) P) ⟶ Y) (b : M.T (box F P (point B)) ⟶ Y) :
    leftMap F M w P true ≫ a = leftMap F M w P false ≫ a ∧
    rightMap F M w P true ≫ b = rightMap F M w P false ≫ b := by
  have good (i : Index) := (holds_iff M F w ((tower E P).stage i)).mp
    (presented M F w (boundedPart F E P i).choose_spec)
  constructor
  · apply tower_detect M (tower E P) S hs _ _ _ s
    intro i
    rw [← Category.assoc,← Category.assoc (M.arrow _),left_natural,left_natural,(good i).1]
  · apply tower_detect M (tower E P) S hs _ _ _ s
    intro i
    rw [← Category.assoc,← Category.assoc (M.arrow _),right_natural,right_natural,(good i).2]

include hs in
theorem failure_chain (failure : ¬ Holds M F w P) :
    let D := (tower E P).diagram M ⋙ L
    ∃ i : ℕ, ∃ n : ℕ → ℕ, ∃ h : ∀ a, i ≤ n a, StrictMono n ∧
      StrictAnti (fun a => Restrictions.image D (S.inverse.obj (M.T P)) (h a)) := by
  apply Restrictions.strict_chain
  intro s
  exact failure (units_on_stabilizing_tower M F w (tower E P) S hs
    (fun i => presented M F w (boundedPart F E P i).choose_spec) s)

end IndexGeometry.TOP05.ThomFunctor.Exterior.UnitDescent

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec P202.Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B : BU} {P Q R : Base B} (M : Realization B) (D : DayModel)

/-- A map of filtrations over BU with a specified map on the ambient bases.
Commutation with every transition follows from the embeddings. -/
structure Lift (X : Tower P) (Y : Tower Q) (u : Over P Q) where
  app : ∀ i, Over (X.stage i) (Y.stage i)
  comm : ∀ i x, u.g ((X.incl i).g x) = (Y.incl i).g ((app i).g x)

namespace Lift
variable {X : Tower P} {Y : Tower Q} {u : Over P Q} (a : Lift X Y u)

def map : (model M X).diagram ⟶ (model M Y).diagram where
  app i := derived.map (M.map (a.app i))
  naturality i j f := by
    apply mapSquare M (X.step (leOfHom f)) (a.app j) (a.app i) (Y.step (leOfHom f))
    intro x
    apply (Y.embedding j).injective
    rw [← a.comm,X.triangle,Y.triangle,a.comm]

theorem desc :
    Augmented.descend (A := model M X) (B := model M Y) (W.Q.map (a.map M)) =
      orthQ.map (derived.map (M.map u)) := by
  have := (model M X).iso
  have h := augment_natural (model M X).cone (model M Y).cone (a.map M)
    (derived.map (M.map u)) (fun i => mapSquare M _ _ (a.app i) (Y.incl i) (a.comm i))
  rw [Augmented.descend,realize_map,← Functor.map_comp,← h,Functor.map_comp,
    IsIso.inv_hom_id_assoc]

include D in
theorem weak (e : ∀ i, IsIso (M.arrow (a.app i))) : W (a.map M) := by
  intro i
  change orthWeak (derived.map (M.map (a.app i)))
  refine @reflectsOrthWeak _ _ _ ?_
  have := e i
  have h : IsIso (orthQ.map (derived.map (M.map (a.app i))) ≫
      (resolved M D (Y.stage i)).iso.hom) := by
    rw [resolvedNatural]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (resolved M D (Y.stage i)).iso.hom

end Lift

theorem descend_comp {X Y Z : Augmented}
    (a : W.Q.obj X.diagram ⟶ W.Q.obj Y.diagram) (b : W.Q.obj Y.diagram ⟶ W.Q.obj Z.diagram) :
    Augmented.descend (A := X) (B := Z) (a ≫ b) =
      Augmented.descend (A := X) (B := Y) a ≫ Augmented.descend (A := Y) (B := Z) b := by
  have := Y.iso
  simp only [Augmented.descend,Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc]

variable {X : Tower P} {Y : Tower Q} {Z : Tower R} {u : Over P R} {v : Over Q R}

include D in
theorem comparison (a : Lift X Z u) (b : Lift Y Z v)
    (hb : ∀ i, IsIso (M.arrow (b.app i))) (hv : IsIso (M.arrow v))
    (t : M.T P ≅ M.T Q) (ht : t.hom ≫ M.arrow v = M.arrow u) :
    ∃ f : W.Q.obj (model M X).diagram ⟶ W.Q.obj (model M Y).diagram,
      f ≫ W.Q.map (b.map M) = W.Q.map (a.map M) ∧
      Augmented.descend (A := model M X) (B := model M Y) f ≫ (resolved M D Q).iso.hom =
        (resolved M D P).iso.hom ≫ D.e.functor.map t.hom := by
  have := W.Q_inverts _ (b.weak M D hb)
  let f := W.Q.map (a.map M) ≫ inv (W.Q.map (b.map M))
  have h : f ≫ W.Q.map (b.map M) = W.Q.map (a.map M) := by simp [f]
  refine ⟨f,h,?_⟩
  apply (cancel_mono (D.e.functor.map (M.arrow v))).mp
  rw [Category.assoc,Category.assoc,← resolvedNatural,← Functor.map_comp,ht,← resolvedNatural,
    ← b.desc M,← Category.assoc,← descend_comp (Y := model M Y),h,a.desc M]

end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec P202.Topology Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
    (E : Exhaustion B) (P : Base B) (D : DayModel)

namespace left

def liftPath {U V : Base B} (u : Over U V) :
    Over (pathBase (leftPath F U)) (pathBase (leftPath F V)) :=
  ⟨⟨fun z => (z.1,z.2.1,u.g z.2.2),by fun_prop⟩,
    fun z => congrArg (fun x => F.left (z.1,x)) (u.over z.2.2)⟩

def paths : Tower (pathBase (leftPath F P)) where
  stage i := pathBase (leftPath F (part E P i))
  incl i := liftPath F (inc E P i)
  step h := liftPath F (grow E P h)
  triangle _ _ := rfl
  embedding i := (Homeomorph.refl I).isClosedEmbedding.prodMap ((Homeomorph.refl Unit).isClosedEmbedding.prodMap ((tower E P).embedding i))
  cofinal K hk := by
    obtain ⟨i,hi⟩ := (tower E P).cofinal _ (hk.image (continuous_snd.snd))
    refine ⟨i,?_⟩
    intro z hz
    obtain ⟨x,hx⟩ := hi (Set.mem_image_of_mem _ hz)
    exact ⟨(z.1,z.2.1,x),Prod.ext rfl (Prod.ext rfl hx)⟩

def last : Over P (pathBase (leftPath F P)) :=
  ⟨⟨fun x => (1,(),x),by fun_prop⟩,fun x => (F.units.1 _).2.2.1⟩

theorem last_face :
    M.arrow (leftEnd F P) ≫ M.arrow (last F P) = M.arrow (face (leftPath F P) 1) := by
  rw [← arrowThen]
  exact congrArg (fun u => M.arrow u) (overExt (fun _ => rfl))

include w in
theorem last_iso : IsIso (M.arrow (last F P)) := by
  have : IsIso (M.arrow (leftEnd F P)) :=
    w _ (homeomorph_weakHomotopyEquivalence (Homeomorph.uniqueProd Unit P.X))
  have : IsIso (M.arrow (leftEnd F P) ≫ M.arrow (last F P)) := by
    rw [last_face]
    exact w _ (sectionWeak _ 1)
  exact IsIso.of_isIso_comp_left (M.arrow (leftEnd F P)) _

theorem transport_last :
    (leftTransport M F w P).hom ≫ M.arrow (last F P) = M.arrow (leftStart F P) := by
  have : IsIso (M.arrow (face (leftPath F P) 1)) := w _ (sectionWeak _ 1)
  change (M.arrow (leftStart F P) ≫ inv (M.arrow (face (leftPath F P) 1)) ≫
    M.arrow (leftEnd F P)) ≫ _ = _
  rw [Category.assoc,Category.assoc,last_face,IsIso.inv_hom_id,Category.comp_id]

def incoming : Lift ((tower E (point B)).product F (tower E P)) (paths F E P) (leftStart F P) where
  app i := (boxMap F (inc E (point B) i) (.id _)).thenMap (leftStart F (part E P i))
  comm _ _ := rfl

def outgoing : Lift (tower E P) (paths F E P) (last F P) where
  app i := last F (part E P i)
  comm _ _ := rfl

/-- The cylinder transport is realized by a zigzag respecting every transition,
including any initial stages missing the distinguished point. -/
theorem filtered :
    ∃ f : W.Q.obj (dst F M E (point B) P).diagram ⟶ W.Q.obj (model M (tower E P)).diagram,
      f ≫ W.Q.map ((outgoing F E P).map M) = W.Q.map ((incoming F E P).map M) ∧
      Augmented.descend (A := dst F M E (point B) P) (B := model M (tower E P)) f ≫
        (resolved M D P).iso.hom =
        (resolved M D (box F (point B) P)).iso.hom ≫ D.e.functor.map (leftTransport M F w P).hom :=
  comparison M D (incoming F E P) (outgoing F E P)
    (fun i => last_iso M F w (part E P i)) (last_iso M F w P) _ (transport_last M F w P)

end left


namespace right

def liftPath {U V : Base B} (u : Over U V) :
    Over (pathBase (rightPath F U)) (pathBase (rightPath F V)) :=
  ⟨⟨fun z => (z.1,u.g z.2.1,z.2.2),by fun_prop⟩,
    fun z => congrArg (fun x => F.right (z.1,x)) (u.over z.2.1)⟩

def paths : Tower (pathBase (rightPath F P)) where
  stage i := pathBase (rightPath F (part E P i))
  incl i := liftPath F (inc E P i)
  step h := liftPath F (grow E P h)
  triangle _ _ := rfl
  embedding i := (Homeomorph.refl I).isClosedEmbedding.prodMap (((tower E P).embedding i).prodMap (Homeomorph.refl Unit).isClosedEmbedding)
  cofinal K hk := by
    obtain ⟨i,hi⟩ := (tower E P).cofinal _ (hk.image (continuous_snd.fst))
    refine ⟨i,?_⟩
    intro z hz
    obtain ⟨x,hx⟩ := hi (Set.mem_image_of_mem _ hz)
    exact ⟨(z.1,x,z.2.2),Prod.ext rfl (Prod.ext hx rfl)⟩

def last : Over P (pathBase (rightPath F P)) :=
  ⟨⟨fun x => (1,x,()),by fun_prop⟩,fun x => (F.units.1 _).2.2.2⟩

theorem last_face :
    M.arrow (rightEnd F P) ≫ M.arrow (last F P) = M.arrow (face (rightPath F P) 1) := by
  rw [← arrowThen]
  exact congrArg (fun u => M.arrow u) (overExt (fun _ => rfl))

include w in
theorem last_iso : IsIso (M.arrow (last F P)) := by
  have : IsIso (M.arrow (rightEnd F P)) :=
    w _ (homeomorph_weakHomotopyEquivalence (Homeomorph.prodUnique P.X Unit))
  have : IsIso (M.arrow (rightEnd F P) ≫ M.arrow (last F P)) := by
    rw [last_face]
    exact w _ (sectionWeak _ 1)
  exact IsIso.of_isIso_comp_left (M.arrow (rightEnd F P)) _

theorem transport_last :
    (rightTransport M F w P).hom ≫ M.arrow (last F P) = M.arrow (rightStart F P) := by
  have : IsIso (M.arrow (face (rightPath F P) 1)) := w _ (sectionWeak _ 1)
  change (M.arrow (rightStart F P) ≫ inv (M.arrow (face (rightPath F P) 1)) ≫
    M.arrow (rightEnd F P)) ≫ _ = _
  rw [Category.assoc,Category.assoc,last_face,IsIso.inv_hom_id,Category.comp_id]

def incoming : Lift ((tower E P).product F (tower E (point B))) (paths F E P) (rightStart F P) where
  app i := (boxMap F (.id _) (inc E (point B) i)).thenMap (rightStart F (part E P i))
  comm _ _ := rfl

def outgoing : Lift (tower E P) (paths F E P) (last F P) where
  app i := last F (part E P i)
  comm _ _ := rfl

/-- The cylinder transport is realized by a zigzag respecting every transition,
including any initial stages missing the distinguished point. -/
theorem filtered :
    ∃ f : W.Q.obj (dst F M E P (point B)).diagram ⟶ W.Q.obj (model M (tower E P)).diagram,
      f ≫ W.Q.map ((outgoing F E P).map M) = W.Q.map ((incoming F E P).map M) ∧
      Augmented.descend (A := dst F M E P (point B)) (B := model M (tower E P)) f ≫
        (resolved M D P).iso.hom =
        (resolved M D (box F P (point B))).iso.hom ≫ D.e.functor.map (rightTransport M F w P).hom :=
  comparison M D (incoming F E P) (outgoing F E P)
    (fun i => last_iso M F w (part E P i)) (last_iso M F w P) _ (transport_last M F w P)

end right


end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec P202.Topology Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
    (E : Exhaustion B) (P : Base B) (D : DayModel)

variable {F M} (C : Construction F M)

abbrev unary := model M (tower C.exhaustion P)

def unaryMap {U V : Base B} (u : Over U V) :
    (unary U C).diagram ⟶ (unary V C).diagram :=
  (Lift.mk (X := tower C.exhaustion U) (Y := tower C.exhaustion V) (u := u)
    (Filtration.push C.exhaustion u) (fun _ _ => rfl)).map M

namespace left

def trace : W.Q.obj (dst F M C.exhaustion (point B) P).diagram ⟶
    W.Q.obj (unary P C).diagram := (filtered M F w C.exhaustion P C.day).choose

theorem trace_eq :
    trace w P C ≫ W.Q.map ((outgoing F C.exhaustion P).map M) =
      W.Q.map ((incoming F C.exhaustion P).map M) :=
  (filtered M F w C.exhaustion P C.day).choose_spec.1

def composite : W.Q.obj (UnitCocone.inputs C (point B) P).diagram ⟶
    W.Q.obj (unary P C).diagram := C.diagrams (point B) P ≫ trace w P C

theorem realizes :
    letI := C.day.derivedTensor
    letI := C.day.tensor
    (tensorComparison M C.day (point B) P).hom ≫
      Augmented.descend (A := UnitCocone.inputs C (point B) P) (B := unary P C)
        (composite w P C) ≫ (resolved M C.day P).iso.hom =
    ((C.toBinaryModel w).ext (point B) P).hom ≫ C.day.e.functor.map (leftTransport M F w P).hom := by
  let := C.day.derivedTensor
  let := C.day.tensor
  have h := (filtered M F w C.exhaustion P C.day).choose_spec.2
  rw [composite,descend_comp (Y := dst F M C.exhaustion (point B) P),Category.assoc,trace,h]
  change _ = ((tensorComparison M C.day (point B) P).hom ≫
    (C.product (point B) P).hom ≫ (resolved M C.day (box F (point B) P)).iso.hom) ≫ _
  rw [Category.assoc,Category.assoc]
  rfl

theorem unit_iff :
    letI := C.day.derivedTensor
    letI := C.day.tensor
    (C.toBinaryModel w).ext (point B) P =
      leftExterior M F C.day.e w (C.toBinaryModel w).u P ↔
      (tensorComparison M C.day (point B) P).hom ≫
        Augmented.descend (A := UnitCocone.inputs C (point B) P) (B := unary P C)
          (composite w P C) ≫ (resolved M C.day P).iso.hom =
        ((C.toBinaryModel w).u.inv ▷ Tobj M C.day P) ≫ (λ_ _).hom := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [realizes]
  constructor
  · intro eq
    rw [eq]
    simp [leftExterior]
  · intro eq
    apply Iso.ext
    apply (cancel_mono (C.day.e.functor.map (leftTransport M F w P).hom)).mp
    rw [eq]
    simp [leftExterior]

end left


namespace right

def trace : W.Q.obj (dst F M C.exhaustion P (point B)).diagram ⟶
    W.Q.obj (unary P C).diagram := (filtered M F w C.exhaustion P C.day).choose

theorem trace_eq :
    trace w P C ≫ W.Q.map ((outgoing F C.exhaustion P).map M) =
      W.Q.map ((incoming F C.exhaustion P).map M) :=
  (filtered M F w C.exhaustion P C.day).choose_spec.1

def composite : W.Q.obj (UnitCocone.inputs C P (point B)).diagram ⟶
    W.Q.obj (unary P C).diagram := C.diagrams P (point B) ≫ trace w P C

theorem realizes :
    letI := C.day.derivedTensor
    letI := C.day.tensor
    (tensorComparison M C.day P (point B)).hom ≫
      Augmented.descend (A := UnitCocone.inputs C P (point B)) (B := unary P C)
        (composite w P C) ≫ (resolved M C.day P).iso.hom =
    ((C.toBinaryModel w).ext P (point B)).hom ≫ C.day.e.functor.map (rightTransport M F w P).hom := by
  let := C.day.derivedTensor
  let := C.day.tensor
  have h := (filtered M F w C.exhaustion P C.day).choose_spec.2
  rw [composite,descend_comp (Y := dst F M C.exhaustion P (point B)),Category.assoc,trace,h]
  change _ = ((tensorComparison M C.day P (point B)).hom ≫
    (C.product P (point B)).hom ≫ (resolved M C.day (box F P (point B))).iso.hom) ≫ _
  rw [Category.assoc,Category.assoc]
  rfl

theorem unit_iff :
    letI := C.day.derivedTensor
    letI := C.day.tensor
    (C.toBinaryModel w).ext P (point B) =
      rightExterior M F C.day.e w (C.toBinaryModel w).u P ↔
      (tensorComparison M C.day P (point B)).hom ≫
        Augmented.descend (A := UnitCocone.inputs C P (point B)) (B := unary P C)
          (composite w P C) ≫ (resolved M C.day P).iso.hom =
        (Tobj M C.day P ◁ (C.toBinaryModel w).u.inv) ≫ (ρ_ _).hom := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [realizes]
  constructor
  · intro eq
    rw [eq]
    simp [rightExterior]
  · intro eq
    apply Iso.ext
    apply (cancel_mono (C.day.e.functor.map (rightTransport M F w P).hom)).mp
    rw [eq]
    simp [rightExterior]

end right


end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec P202.Topology Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
    (E : Exhaustion B) (P : Base B) (D : DayModel)

variable {F M} (C : Construction F M) {U V : Base B} (u : Over U V)
namespace left

def pathLift : Lift (paths F C.exhaustion U) (paths F C.exhaustion V) (liftPath F u) where
  app i := liftPath F (Filtration.push C.exhaustion u i)
  comm _ _ := rfl

theorem outgoing_natural :
    unaryMap C u ≫ (outgoing F C.exhaustion V).map M =
      (outgoing F C.exhaustion U).map M ≫ (pathLift C u).map M := by
  apply NatTrans.ext
  funext i
  exact mapSquare M (Filtration.push C.exhaustion u i) (last F _)
    (last F _) (liftPath F (Filtration.push C.exhaustion u i)) (fun _ => rfl)

theorem incoming_natural :
    targetMap F M C.exhaustion (.id (point B)) u ≫ (incoming F C.exhaustion V).map M =
      (incoming F C.exhaustion U).map M ≫ (pathLift C u).map M := by
  apply NatTrans.ext
  funext i
  exact mapSquare M (boxMap F (Filtration.push C.exhaustion (.id (point B)) i) (Filtration.push C.exhaustion u i))
    ((incoming F C.exhaustion V).app i) ((incoming F C.exhaustion U).app i)
    (liftPath F (Filtration.push C.exhaustion u i)) (fun _ => rfl)

theorem trace_natural :
    W.Q.map (targetMap F M C.exhaustion (.id (point B)) u) ≫ trace w V C =
      trace w U C ≫ W.Q.map (unaryMap C u) := by
  have := W.Q_inverts _ ((outgoing F C.exhaustion V).weak M C.day
    (fun i => last_iso M F w (part C.exhaustion V i)))
  apply (cancel_mono (W.Q.map ((outgoing F C.exhaustion V).map M))).mp
  rw [Category.assoc,trace_eq,Category.assoc,← W.Q.map_comp (unaryMap C u),outgoing_natural,
    Functor.map_comp,← Category.assoc (trace _ _ _),trace_eq,← Functor.map_comp,
    ← Functor.map_comp,incoming_natural]

theorem composite_natural :
    W.Q.map (sourceMap C.day M C.exhaustion C.closed (.id (point B)) u) ≫ composite w V C =
      composite w U C ≫ W.Q.map (unaryMap C u) := by
  have h : NaturalPairing C.day F M C.exhaustion C.closed C.diagrams :=
    Descent.natural C.interchange C.geometry C.closed C.rectification
  rw [composite,composite,← Category.assoc,h,Category.assoc,trace_natural,Category.assoc]

end left


namespace right

def pathLift : Lift (paths F C.exhaustion U) (paths F C.exhaustion V) (liftPath F u) where
  app i := liftPath F (Filtration.push C.exhaustion u i)
  comm _ _ := rfl

theorem outgoing_natural :
    unaryMap C u ≫ (outgoing F C.exhaustion V).map M =
      (outgoing F C.exhaustion U).map M ≫ (pathLift C u).map M := by
  apply NatTrans.ext
  funext i
  exact mapSquare M (Filtration.push C.exhaustion u i) (last F _)
    (last F _) (liftPath F (Filtration.push C.exhaustion u i)) (fun _ => rfl)

theorem incoming_natural :
    targetMap F M C.exhaustion u (.id (point B)) ≫ (incoming F C.exhaustion V).map M =
      (incoming F C.exhaustion U).map M ≫ (pathLift C u).map M := by
  apply NatTrans.ext
  funext i
  exact mapSquare M (boxMap F (Filtration.push C.exhaustion u i) (Filtration.push C.exhaustion (.id (point B)) i))
    ((incoming F C.exhaustion V).app i) ((incoming F C.exhaustion U).app i)
    (liftPath F (Filtration.push C.exhaustion u i)) (fun _ => rfl)

theorem trace_natural :
    W.Q.map (targetMap F M C.exhaustion u (.id (point B))) ≫ trace w V C =
      trace w U C ≫ W.Q.map (unaryMap C u) := by
  have := W.Q_inverts _ ((outgoing F C.exhaustion V).weak M C.day
    (fun i => last_iso M F w (part C.exhaustion V i)))
  apply (cancel_mono (W.Q.map ((outgoing F C.exhaustion V).map M))).mp
  rw [Category.assoc,trace_eq,Category.assoc,← W.Q.map_comp (unaryMap C u),outgoing_natural,
    Functor.map_comp,← Category.assoc (trace _ _ _),trace_eq,← Functor.map_comp,
    ← Functor.map_comp,incoming_natural]

theorem composite_natural :
    W.Q.map (sourceMap C.day M C.exhaustion C.closed u (.id (point B))) ≫ composite w V C =
      composite w U C ≫ W.Q.map (unaryMap C u) := by
  have h : NaturalPairing C.day F M C.exhaustion C.closed C.diagrams :=
    Descent.natural C.interchange C.geometry C.closed C.rectification
  rw [composite,composite,← Category.assoc,h,Category.assoc,trace_natural,Category.assoc]

end right


end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec P202.Topology Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
    (E : Exhaustion B) (P : Base B) (D : DayModel)

variable {F M} (C : Construction F M) (i : Index)
theorem double_inc :
    Filtration.push E (inc E P i) i = inc E (part E P i) i :=
  overExt (fun _ => Subtype.ext rfl)

theorem double_iso :
    IsIso (derived.map (M.map (inc E (part E P i) i))) :=
  covered_iso M E (fun x => x.property)

theorem point_push :
    derived.map (M.map (Filtration.push E (.id (point B)) i)) = 𝟙 _ := by
  rw [show Filtration.push E (.id (point B)) i = .id _ from overExt (fun _ => rfl),
    M.identity,derived.map_id]


namespace left

/-- The evaluated composite is the entire descended comparison at the
bounded parameter, with the point inclusion in the other slot. -/
theorem evaluation :
    letI := C.day.tensor
    let T := part C.exhaustion P i
    (evaluate i).map (composite w P C) =
      orthQ.map (derived.map (M.map (inc C.exhaustion (point B) i)) ⊗ₘ 𝟙 (derived.obj (M.obj T).E)) ≫
        Augmented.descend (A := UnitCocone.inputs C (point B) T) (B := unary T C)
          (composite w T C) := by
  let := C.day.tensor
  let E := C.exhaustion
  let T := part E P i
  let p := derived.map (M.map (inc E (point B) i))
  let q := derived.map (M.map (inc E T i))
  have iq : IsIso q := double_iso (M := M) E P i
  have h := congrArg (evaluate i).map (composite_natural w C (inc E P i))
  rw [Functor.map_comp,Functor.map_comp,evaluate_map,evaluate_map] at h
  change orthQ.map (derived.map (M.map (Filtration.push E (.id (point B)) i)) ⊗ₘ derived.map (M.map (Filtration.push E (inc E P i) i))) ≫ (evaluate i).map (composite w P C) =
    (evaluate i).map (composite w T C) ≫ orthQ.map (derived.map (M.map
      (Filtration.push E (inc E P i) i))) at h
  rw [point_push,double_inc] at h
  have a := Augmented.descend_restrict (A := UnitCocone.inputs C (point B) T)
    (B := unary T C) (composite w T C) i
  change orthQ.map (p ⊗ₘ q) ≫ _ = (evaluate i).map (composite w T C) ≫ orthQ.map q at a
  apply (cancel_epi (orthQ.map (𝟙 (derived.obj (M.obj (part E (point B) i)).E) ⊗ₘ q))).mp
  refine h.trans (a.symm.trans ?_)
  rw [← Category.assoc,← Functor.map_comp,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]

end left



namespace right

/-- The evaluated composite is the entire descended comparison at the
bounded parameter, with the point inclusion in the other slot. -/
theorem evaluation :
    letI := C.day.tensor
    let T := part C.exhaustion P i
    (evaluate i).map (composite w P C) =
      orthQ.map (𝟙 (derived.obj (M.obj T).E) ⊗ₘ derived.map (M.map (inc C.exhaustion (point B) i))) ≫
        Augmented.descend (A := UnitCocone.inputs C T (point B)) (B := unary T C)
          (composite w T C) := by
  let := C.day.tensor
  let E := C.exhaustion
  let T := part E P i
  let p := derived.map (M.map (inc E (point B) i))
  let q := derived.map (M.map (inc E T i))
  have iq : IsIso q := double_iso (M := M) E P i
  have h := congrArg (evaluate i).map (composite_natural w C (inc E P i))
  rw [Functor.map_comp,Functor.map_comp,evaluate_map,evaluate_map] at h
  change orthQ.map (derived.map (M.map (Filtration.push E (inc E P i) i)) ⊗ₘ derived.map (M.map (Filtration.push E (.id (point B)) i))) ≫ (evaluate i).map (composite w P C) =
    (evaluate i).map (composite w T C) ≫ orthQ.map (derived.map (M.map
      (Filtration.push E (inc E P i) i))) at h
  rw [point_push,double_inc] at h
  have a := Augmented.descend_restrict (A := UnitCocone.inputs C T (point B))
    (B := unary T C) (composite w T C) i
  change orthQ.map (q ⊗ₘ p) ≫ _ = (evaluate i).map (composite w T C) ≫ orthQ.map q at a
  apply (cancel_epi (orthQ.map (q ⊗ₘ 𝟙 (derived.obj (M.obj (part E (point B) i)).E)))).mp
  refine h.trans (a.symm.trans ?_)
  rw [← Category.assoc,← Functor.map_comp,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]

end right


end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec P202.Topology Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
    (E : Exhaustion B) (P : Base B) (D : DayModel)

variable {F M} (C : Construction F M) (i : Index)
namespace left

def unitor :
    orthQ.obj (UnitCocone.inputs C (point B) P).cone.pt ⟶ orthQ.obj (unary P C).cone.pt :=
  letI := C.day.tensor
  letI := C.day.derivedTensor
  (tensorComparison M C.day (point B) P).inv ≫ ((C.toBinaryModel w).u.inv ▷ Tobj M C.day P) ≫ (λ_ _).hom ≫ (resolved M C.day P).iso.inv

theorem descend_iff :
    letI := C.day.derivedTensor
    Augmented.descend (A := UnitCocone.inputs C (point B) P) (B := unary P C) (composite w P C) =
      unitor w P C ↔
    (C.toBinaryModel w).ext (point B) P = leftExterior M F C.day.e w (C.toBinaryModel w).u P := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [unit_iff,← cancel_epi (tensorComparison M C.day (point B) P).hom,
    ← cancel_mono (resolved M C.day P).iso.hom]
  simp only [unitor,Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]

theorem node_unitor :
    letI := C.day.tensor
    let T := part C.exhaustion P i
    (evaluate i).map (composite w P C) =
      orthQ.map (derived.map (M.map (inc C.exhaustion (point B) i)) ⊗ₘ 𝟙 (derived.obj (M.obj T).E)) ≫ unitor w T C := by
  let := C.day.tensor
  let := C.day.derivedTensor
  obtain ⟨r,hp⟩ := boundedPart F C.exhaustion P i
  rw [evaluation,(descend_iff w _ C).mpr (C.presentedLeft w hp)]

end left


namespace right

def unitor :
    orthQ.obj (UnitCocone.inputs C P (point B)).cone.pt ⟶ orthQ.obj (unary P C).cone.pt :=
  letI := C.day.tensor
  letI := C.day.derivedTensor
  (tensorComparison M C.day P (point B)).inv ≫ (Tobj M C.day P ◁ (C.toBinaryModel w).u.inv) ≫ (ρ_ _).hom ≫ (resolved M C.day P).iso.inv

theorem descend_iff :
    letI := C.day.derivedTensor
    Augmented.descend (A := UnitCocone.inputs C P (point B)) (B := unary P C) (composite w P C) =
      unitor w P C ↔
    (C.toBinaryModel w).ext P (point B) = rightExterior M F C.day.e w (C.toBinaryModel w).u P := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [unit_iff,← cancel_epi (tensorComparison M C.day P (point B)).hom,
    ← cancel_mono (resolved M C.day P).iso.hom]
  simp only [unitor,Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]

theorem node_unitor :
    letI := C.day.tensor
    let T := part C.exhaustion P i
    (evaluate i).map (composite w P C) =
      orthQ.map (𝟙 (derived.obj (M.obj T).E) ⊗ₘ derived.map (M.map (inc C.exhaustion (point B) i))) ≫ unitor w T C := by
  let := C.day.tensor
  let := C.day.derivedTensor
  obtain ⟨r,hp⟩ := boundedPart F C.exhaustion P i
  rw [evaluation,(descend_iff w _ C).mpr (C.presentedRight w hp)]

end right


end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec HomotopicalAlgebra OrderedBlocks Generator
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} {M : Realization B} {F : BottSystem B} (C : Construction F M)
    (w : M.Invariance) (P : Base B)

/-- A single strict sphere map, chosen independently of the variable base. -/
def sphere :
    letI := C.day.tensor
    𝟙_ Sp.{0} ⟶ (resolved M C.day (point B)).C :=
  letI := C.day.tensor
  let x := (DayUnit.project_surjective (rankSpace M (point B) 0) (unitEntry B C.ring)).choose
  DayUnit.insertUnit M C.day x ≫ input M (point B) 0

theorem sphere_formula :
    letI := C.day.mc
    letI := C.day.tensor
    letI := C.day.sym
    letI := C.day.cm
    letI := C.day.derivedTensor
    letI := C.day.derivedSym
    letI := C.day.braided
    (C.toBinaryModel w).u.hom =
      Functor.LaxMonoidal.ε (CofibrantObject.ι ⋙ orthQ.{0}) ≫
        orthQ.map (sphere C) ≫ (resolved M C.day (point B)).iso.hom := by
  let := C.day.mc
  let := C.day.tensor
  let := C.day.sym
  let := C.day.cm
  let := C.day.derivedTensor
  let := C.day.derivedSym
  let := C.day.braided
  have hx := (DayUnit.project_surjective (rankSpace M (point B) 0) (unitEntry B C.ring)).choose_spec
  rw [sphere,orthQ.map_comp,Category.assoc,DayUnit.insertUnit_comparison M C.day _ hx]
  rfl

namespace left

def enter :
    letI := C.day.tensor
    (resolved M C.day P).C ⟶ (UnitCocone.inputs C (point B) P).cone.pt :=
  letI := C.day.tensor
  (λ_ (resolved M C.day P).C).inv ≫ (sphere C ⊗ₘ 𝟙 (resolved M C.day P).C)

theorem enter_formula :
    letI := C.day.derivedTensor
    letI := C.day.tensor
    orthQ.map (enter C P) = (resolved M C.day P).iso.hom ≫
      (λ_ (Tobj M C.day P)).inv ≫ ((C.toBinaryModel w).u.hom ▷ Tobj M C.day P) ≫ (tensorComparison M C.day (point B) P).hom := by
  let D := C.day
  let := D.mc
  let := D.tensor
  let := D.sym
  let := D.cm
  let := D.derivedTensor
  let := D.derivedSym
  let := D.braided
  let G := CofibrantObject.ι ⋙ orthQ.{0}
  let N : CofibrantObject Sp.{0} := ⟨_,(resolved M D P).cof⟩
  let A : CofibrantObject Sp.{0} := ⟨_,(resolved M D (point B)).cof⟩
  let a : 𝟙_ (CofibrantObject Sp.{0}) ⟶ A := ObjectProperty.homMk (sphere C)
  have h : (λ_ (orthQ.obj (resolved M D P).C)).inv ≫
      (Functor.LaxMonoidal.ε G ▷ orthQ.obj (resolved M D P).C) ≫ (D.cofibrantTensor (𝟙_ (CofibrantObject Sp.{0})).property (resolved M D P).cof).hom =
      orthQ.map (λ_ (resolved M D P).C).inv :=
    Functor.LaxMonoidal.left_unitality_inv G N
  have m := Functor.LaxMonoidal.μ_natural G a (𝟙 N)
  change (orthQ.map (sphere C) ⊗ₘ orthQ.map (𝟙 (resolved M D P).C)) ≫ (D.cofibrantTensor (resolved M D (point B)).cof (resolved M D P).cof).hom =
    (D.cofibrantTensor (𝟙_ (CofibrantObject Sp.{0})).property (resolved M D P).cof).hom ≫ orthQ.map (sphere C ⊗ₘ 𝟙 (resolved M C.day P).C) at m
  rw [enter,orthQ.map_comp,← h,Category.assoc,Category.assoc,← m,
    leftUnitor_inv_naturality_assoc,sphere_formula]
  simp only [tensorComparison,DayModel.cofibrantTensor,Iso.trans_hom,tensorIso_hom,
    Iso.symm_hom,← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
    orthQ.map_id,Category.id_comp,Category.comp_id,Category.assoc,Iso.hom_inv_id]
  rfl

theorem enter_cancel :
    orthQ.map (enter C P) ≫ unitor w P C = 𝟙 _ := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [enter_formula C w,unitor]
  simp

end left


namespace right

def enter :
    letI := C.day.tensor
    (resolved M C.day P).C ⟶ (UnitCocone.inputs C P (point B)).cone.pt :=
  letI := C.day.tensor
  (ρ_ (resolved M C.day P).C).inv ≫ (𝟙 (resolved M C.day P).C ⊗ₘ sphere C)

theorem enter_formula :
    letI := C.day.derivedTensor
    letI := C.day.tensor
    orthQ.map (enter C P) = (resolved M C.day P).iso.hom ≫
      (ρ_ (Tobj M C.day P)).inv ≫ (Tobj M C.day P ◁ (C.toBinaryModel w).u.hom) ≫ (tensorComparison M C.day P (point B)).hom := by
  let D := C.day
  let := D.mc
  let := D.tensor
  let := D.sym
  let := D.cm
  let := D.derivedTensor
  let := D.derivedSym
  let := D.braided
  let G := CofibrantObject.ι ⋙ orthQ.{0}
  let N : CofibrantObject Sp.{0} := ⟨_,(resolved M D P).cof⟩
  let A : CofibrantObject Sp.{0} := ⟨_,(resolved M D (point B)).cof⟩
  let a : 𝟙_ (CofibrantObject Sp.{0}) ⟶ A := ObjectProperty.homMk (sphere C)
  have h : (ρ_ (orthQ.obj (resolved M D P).C)).inv ≫
      (orthQ.obj (resolved M D P).C ◁ Functor.LaxMonoidal.ε G) ≫ (D.cofibrantTensor (resolved M D P).cof (𝟙_ (CofibrantObject Sp.{0})).property).hom =
      orthQ.map (ρ_ (resolved M D P).C).inv :=
    Functor.LaxMonoidal.right_unitality_inv G N
  have m := Functor.LaxMonoidal.μ_natural G (𝟙 N) a
  change (orthQ.map (𝟙 (resolved M D P).C) ⊗ₘ orthQ.map (sphere C)) ≫ (D.cofibrantTensor (resolved M D P).cof (resolved M D (point B)).cof).hom =
    (D.cofibrantTensor (resolved M D P).cof (𝟙_ (CofibrantObject Sp.{0})).property).hom ≫ orthQ.map (𝟙 (resolved M C.day P).C ⊗ₘ sphere C) at m
  rw [enter,orthQ.map_comp,← h,Category.assoc,Category.assoc,← m,
    rightUnitor_inv_naturality_assoc,sphere_formula]
  simp only [tensorComparison,DayModel.cofibrantTensor,Iso.trans_hom,tensorIso_hom,
    Iso.symm_hom,← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
    orthQ.map_id,Category.id_comp,Category.comp_id,Category.assoc,Iso.hom_inv_id]
  rfl

theorem enter_cancel :
    orthQ.map (enter C P) ≫ unitor w P C = 𝟙 _ := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [enter_formula C w,unitor]
  simp

end right

end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec HomotopicalAlgebra OrderedBlocks Generator
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} {M : Realization B} {F : BottSystem B} (C : Construction F M)
    (w : M.Invariance) (P : Base B)

/-- Descent can be computed against an auxiliary cocone with a weak
comparison from the output diagram. -/
theorem descend_common {X Y : Augmented} {Z : Reedy.Diagram} (c : Cocone Z)
    (a : X.diagram ⟶ Z) (b : Y.diagram ⟶ Z)
    (p : X.cone.pt ⟶ c.pt) (q : Y.cone.pt ⟶ c.pt)
    (ha : ∀ i, X.cone.ι.app i ≫ p = a.app i ≫ c.ι.app i)
    (hb : ∀ i, Y.cone.ι.app i ≫ q = b.app i ≫ c.ι.app i)
    (g : W.Q.obj X.diagram ⟶ W.Q.obj Y.diagram)
    (eq : g ≫ W.Q.map b = W.Q.map a) :
    Augmented.descend (A := X) (B := Y) g ≫ orthQ.map q = orthQ.map p := by
  have := X.iso
  have h := congrArg realize.map eq
  rw [Functor.map_comp,realize_map,realize_map] at h
  rw [Augmented.descend,Category.assoc,Category.assoc,← orthQ.map_comp,
    augment_natural _ _ b q hb,orthQ.map_comp,← Category.assoc (realize.map g),
    h,← orthQ.map_comp,← augment_natural _ _ a p ha,orthQ.map_comp,IsIso.inv_hom_id_assoc]

namespace left

include w in
theorem enter_iso : IsIso (orthQ.map (enter C P)) := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [enter_formula C w]
  infer_instance

theorem enter_natural {U V : Base B} (u : Over U V) :
    letI := C.day.tensor
    derived.map (M.map u) ≫ enter C V =
      enter C U ≫ ((resolved M C.day (point B)).C ◁ derived.map (M.map u)) := by
  let := C.day.tensor
  let f : (resolved M C.day U).C ⟶ (resolved M C.day V).C := derived.map (M.map u)
  change f ≫ enter C V = enter C U ≫ (resolved M C.day (point B)).C ◁ f
  rw [enter,enter,leftUnitor_inv_naturality_assoc,Category.assoc]
  simp only [← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]
  erw [Category.comp_id]

def full : Reedy.Diagram :=
  letI := C.day.tensor
  (unary P C).diagram ⋙ tensorLeft (resolved M C.day (point B)).C

def fullCone : Cocone (full C P) :=
  letI := C.day.tensor
  (tensorLeft (resolved M C.day (point B)).C).mapCocone (unary P C).cone

def insertDiagram : (unary P C).diagram ⟶ full C P where
  app i := enter C (part C.exhaustion P i)
  naturality _ _ f := enter_natural C (grow C.exhaustion P (leOfHom f))

include w in
theorem insert_weak : W (insertDiagram C P) := by
  intro i
  exact @reflectsOrthWeak _ _ _ (enter_iso C w (part C.exhaustion P i))

def includePoint : (UnitCocone.inputs C (point B) P).diagram ⟶ full C P := by
  let := C.day.tensor
  let E := C.exhaustion
  refine {app := fun i => derived.map (M.map (inc E (point B) i)) ⊗ₘ 𝟙 (derived.obj (M.obj (part E P i)).E)
          naturality := ?_}
  intro i j f
  change (derived.map (M.map (grow E (point B) (leOfHom f))) ⊗ₘ derived.map (M.map (grow E P (leOfHom f)))) ≫ (derived.map (M.map (inc E (point B) j)) ⊗ₘ 𝟙 (derived.obj (M.obj (part E P j)).E)) = (derived.map (M.map (inc E (point B) i)) ⊗ₘ 𝟙 (derived.obj (M.obj (part E P i)).E)) ≫ ((derived.obj (M.obj (point B)).E) ◁ derived.map (M.map (grow E P (leOfHom f))))
  rw [← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp only [Category.id_comp,Category.comp_id,← derived.map_comp,← M.compose,
    show (grow E (point B) (leOfHom f)).thenMap (inc E (point B) j) = inc E (point B) i
      from overExt (fun _ => rfl)]

theorem include_comm (i : Index) :
    (UnitCocone.inputs C (point B) P).cone.ι.app i =
      (includePoint C P).app i ≫ (fullCone C P).ι.app i := by
  let := C.day.tensor
  let E := C.exhaustion
  change (derived.map (M.map (inc E (point B) i)) ⊗ₘ derived.map (M.map (inc E P i))) = (derived.map (M.map (inc E (point B) i)) ⊗ₘ 𝟙 (derived.obj (M.obj (part E P i)).E)) ≫ ((derived.obj (M.obj (point B)).E) ◁ derived.map (M.map (inc E P i)))
  rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]

def canonical (w : M.Invariance) (P : Base B) : W.Q.obj (UnitCocone.inputs C (point B) P).diagram ⟶ W.Q.obj (unary P C).diagram := by
  have := W.Q_inverts _ (insert_weak C w P)
  exact W.Q.map (includePoint C P) ≫ inv (W.Q.map (insertDiagram C P))

theorem canonical_eq : canonical C w P ≫ W.Q.map (insertDiagram C P) = W.Q.map (includePoint C P) := by
  have := W.Q_inverts _ (insert_weak C w P)
  simp [canonical]

theorem canonical_descend :
    Augmented.descend (A := UnitCocone.inputs C (point B) P) (B := unary P C) (canonical C w P) =
      unitor w P C := by
  have h := descend_common (X := UnitCocone.inputs C (point B) P) (Y := unary P C) (fullCone C P)
    (includePoint C P) (insertDiagram C P) (𝟙 _) (enter C P)
    (fun i => (Category.comp_id _).trans (include_comm C P i))
    (fun i => enter_natural C (inc C.exhaustion P i)) _ (canonical_eq C w P)
  rw [orthQ.map_id] at h
  erw [← Category.comp_id (Augmented.descend _),← enter_cancel C w P,← Category.assoc,h,Category.id_comp]

end left

namespace right

include w in
theorem enter_iso : IsIso (orthQ.map (enter C P)) := by
  let := C.day.derivedTensor
  let := C.day.tensor
  rw [enter_formula C w]
  infer_instance

theorem enter_natural {U V : Base B} (u : Over U V) :
    letI := C.day.tensor
    derived.map (M.map u) ≫ enter C V =
      enter C U ≫ (derived.map (M.map u) ▷ (resolved M C.day (point B)).C) := by
  let := C.day.tensor
  let f : (resolved M C.day U).C ⟶ (resolved M C.day V).C := derived.map (M.map u)
  change f ≫ enter C V = enter C U ≫ f ▷ (resolved M C.day (point B)).C
  rw [enter,enter,rightUnitor_inv_naturality_assoc,Category.assoc]
  simp only [← tensorHom_id,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]
  erw [Category.comp_id]

def full : Reedy.Diagram :=
  letI := C.day.tensor
  (unary P C).diagram ⋙ tensorRight (resolved M C.day (point B)).C

def fullCone : Cocone (full C P) :=
  letI := C.day.tensor
  (tensorRight (resolved M C.day (point B)).C).mapCocone (unary P C).cone

def insertDiagram : (unary P C).diagram ⟶ full C P where
  app i := enter C (part C.exhaustion P i)
  naturality _ _ f := enter_natural C (grow C.exhaustion P (leOfHom f))

include w in
theorem insert_weak : W (insertDiagram C P) := by
  intro i
  exact @reflectsOrthWeak _ _ _ (enter_iso C w (part C.exhaustion P i))

def includePoint : (UnitCocone.inputs C P (point B)).diagram ⟶ full C P := by
  let := C.day.tensor
  let E := C.exhaustion
  refine {app := fun i => 𝟙 (derived.obj (M.obj (part E P i)).E) ⊗ₘ derived.map (M.map (inc E (point B) i))
          naturality := ?_}
  intro i j f
  change (derived.map (M.map (grow E P (leOfHom f))) ⊗ₘ derived.map (M.map (grow E (point B) (leOfHom f)))) ≫ (𝟙 (derived.obj (M.obj (part E P j)).E) ⊗ₘ derived.map (M.map (inc E (point B) j))) = (𝟙 (derived.obj (M.obj (part E P i)).E) ⊗ₘ derived.map (M.map (inc E (point B) i))) ≫ (derived.map (M.map (grow E P (leOfHom f))) ▷ (derived.obj (M.obj (point B)).E))
  rw [← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp only [Category.id_comp,Category.comp_id,← derived.map_comp,← M.compose,
    show (grow E (point B) (leOfHom f)).thenMap (inc E (point B) j) = inc E (point B) i
      from overExt (fun _ => rfl)]

theorem include_comm (i : Index) :
    (UnitCocone.inputs C P (point B)).cone.ι.app i =
      (includePoint C P).app i ≫ (fullCone C P).ι.app i := by
  let := C.day.tensor
  let E := C.exhaustion
  change (derived.map (M.map (inc E P i)) ⊗ₘ derived.map (M.map (inc E (point B) i))) = (𝟙 (derived.obj (M.obj (part E P i)).E) ⊗ₘ derived.map (M.map (inc E (point B) i))) ≫ (derived.map (M.map (inc E P i)) ▷ (derived.obj (M.obj (point B)).E))
  rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]

def canonical (w : M.Invariance) (P : Base B) : W.Q.obj (UnitCocone.inputs C P (point B)).diagram ⟶ W.Q.obj (unary P C).diagram := by
  have := W.Q_inverts _ (insert_weak C w P)
  exact W.Q.map (includePoint C P) ≫ inv (W.Q.map (insertDiagram C P))

theorem canonical_eq : canonical C w P ≫ W.Q.map (insertDiagram C P) = W.Q.map (includePoint C P) := by
  have := W.Q_inverts _ (insert_weak C w P)
  simp [canonical]

theorem canonical_descend :
    Augmented.descend (A := UnitCocone.inputs C P (point B)) (B := unary P C) (canonical C w P) =
      unitor w P C := by
  have h := descend_common (X := UnitCocone.inputs C P (point B)) (Y := unary P C) (fullCone C P)
    (includePoint C P) (insertDiagram C P) (𝟙 _) (enter C P)
    (fun i => (Category.comp_id _).trans (include_comm C P i))
    (fun i => enter_natural C (inc C.exhaustion P i)) _ (canonical_eq C w P)
  rw [orthQ.map_id] at h
  erw [← Category.comp_id (Augmented.descend _),← enter_cancel C w P,← Category.assoc,h,Category.id_comp]

end right

end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open OrthogonalSpec ConvolutionSpec HomotopicalAlgebra OrderedBlocks Generator
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} {M : Realization B} {F : BottSystem B} (C : Construction F M)
    (w : M.Invariance) (P : Base B)

theorem realize_eq_iff {X Y : Augmented} (a b : W.Q.obj X.diagram ⟶ W.Q.obj Y.diagram) :
    realize.map a = realize.map b ↔
    Augmented.descend (A := X) (B := Y) a = Augmented.descend (A := X) (B := Y) b := by
  have := X.iso
  have := Y.iso
  rw [Augmented.descend,Augmented.descend,cancel_epi,cancel_mono]

namespace left

theorem unitor_cancel :
    unitor w P C ≫ orthQ.map (enter C P) = 𝟙 _ := by
  have := enter_iso C w P
  apply (cancel_epi (orthQ.map (enter C P))).mp
  rw [← Category.assoc,enter_cancel,Category.id_comp,Category.comp_id]

/-- Both comparisons now have a common codomain with the full point
in every degree. The second comparison is a strict transformation. -/
def test : W.Q.obj (UnitCocone.inputs C (point B) P).diagram ⟶ W.Q.obj (full C P) :=
  composite w P C ≫ W.Q.map (insertDiagram C P)

theorem test_node (i : Index) :
    (evaluate i).map (test C w P) = orthQ.map ((includePoint C P).app i) := by
  let := C.day.tensor
  rw [test,Functor.map_comp,evaluate_map,node_unitor,Category.assoc]
  change _ ≫ unitor w (part C.exhaustion P i) C ≫ orthQ.map (enter C (part C.exhaustion P i)) = _
  rw [unitor_cancel,Category.comp_id]
  rfl

theorem canonical_node (i : Index) :
    (evaluate i).map (composite w P C) = (evaluate i).map (canonical C w P) := by
  have := W.Q_inverts _ (insert_weak C w P)
  apply (cancel_mono ((evaluate i).map (W.Q.map (insertDiagram C P)))).mp
  rw [← Functor.map_comp,← Functor.map_comp,canonical_eq,evaluate_map]
  exact test_node C w P i

theorem test_iff :
    letI := C.day.derivedTensor
    realize.map (test C w P) = orthQ.map (total.map (includePoint C P)) ↔
      (C.toBinaryModel w).ext (point B) P =
        leftExterior M F C.day.e w (C.toBinaryModel w).u P := by
  let := C.day.derivedTensor
  have := W.Q_inverts _ (insert_weak C w P)
  rw [test,← realize_map,← canonical_eq C w P,Functor.map_comp,Functor.map_comp,cancel_mono,
    realize_eq_iff (X := UnitCocone.inputs C (point B) P) (Y := unary P C),canonical_descend,
    descend_iff]

variable {U V : Base B} (u : Over U V)
def fullMap : full C U ⟶ full C V :=
  letI := C.day.tensor
  Functor.whiskerRight (unaryMap C u) (tensorLeft (resolved M C.day (point B)).C)

theorem insert_square :
    unaryMap C u ≫ insertDiagram C V = insertDiagram C U ≫ fullMap C u := by
  apply NatTrans.ext
  funext i
  exact enter_natural C (Filtration.push C.exhaustion u i)

theorem include_square :
    sourceMap C.day M C.exhaustion C.closed (.id (point B)) u ≫ includePoint C V =
      includePoint C U ≫ fullMap C u := by
  let := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  change (derived.map (M.map (Filtration.push E (.id (point B)) i)) ⊗ₘ derived.map (M.map (Filtration.push E u i))) ≫ (derived.map (M.map (inc E (point B) i)) ⊗ₘ 𝟙 (derived.obj (M.obj (part E V i)).E)) = (derived.map (M.map (inc E (point B) i)) ⊗ₘ 𝟙 (derived.obj (M.obj (part E U i)).E)) ≫ ((derived.obj (M.obj (point B)).E) ◁ derived.map (M.map (Filtration.push E u i)))
  rw [point_push,← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp

theorem test_natural :
    W.Q.map (sourceMap C.day M C.exhaustion C.closed (.id (point B)) u) ≫ test C w V =
      test C w U ≫ W.Q.map (fullMap C u) := by
  rw [test,test,← Category.assoc,composite_natural,Category.assoc,← W.Q.map_comp,
    insert_square,W.Q.map_comp,Category.assoc]

theorem canonical_natural :
    W.Q.map (sourceMap C.day M C.exhaustion C.closed (.id (point B)) u) ≫ canonical C w V =
      canonical C w U ≫ W.Q.map (unaryMap C u) := by
  have := W.Q_inverts _ (insert_weak C w V)
  apply (cancel_mono (W.Q.map (insertDiagram C V))).mp
  rw [Category.assoc,canonical_eq,Category.assoc,← W.Q.map_comp (unaryMap C u),insert_square,
    W.Q.map_comp,← Category.assoc (canonical _ _ _),canonical_eq,← W.Q.map_comp,
    ← W.Q.map_comp,include_square]

end left

namespace right

theorem unitor_cancel :
    unitor w P C ≫ orthQ.map (enter C P) = 𝟙 _ := by
  have := enter_iso C w P
  apply (cancel_epi (orthQ.map (enter C P))).mp
  rw [← Category.assoc,enter_cancel,Category.id_comp,Category.comp_id]

/-- Both comparisons now have a common codomain with the full point
in every degree. The second comparison is a strict transformation. -/
def test : W.Q.obj (UnitCocone.inputs C P (point B)).diagram ⟶ W.Q.obj (full C P) :=
  composite w P C ≫ W.Q.map (insertDiagram C P)

theorem test_node (i : Index) :
    (evaluate i).map (test C w P) = orthQ.map ((includePoint C P).app i) := by
  let := C.day.tensor
  rw [test,Functor.map_comp,evaluate_map,node_unitor,Category.assoc]
  change _ ≫ unitor w (part C.exhaustion P i) C ≫ orthQ.map (enter C (part C.exhaustion P i)) = _
  rw [unitor_cancel,Category.comp_id]
  rfl

theorem canonical_node (i : Index) :
    (evaluate i).map (composite w P C) = (evaluate i).map (canonical C w P) := by
  have := W.Q_inverts _ (insert_weak C w P)
  apply (cancel_mono ((evaluate i).map (W.Q.map (insertDiagram C P)))).mp
  rw [← Functor.map_comp,← Functor.map_comp,canonical_eq,evaluate_map]
  exact test_node C w P i

theorem test_iff :
    letI := C.day.derivedTensor
    realize.map (test C w P) = orthQ.map (total.map (includePoint C P)) ↔
      (C.toBinaryModel w).ext P (point B) =
        rightExterior M F C.day.e w (C.toBinaryModel w).u P := by
  let := C.day.derivedTensor
  have := W.Q_inverts _ (insert_weak C w P)
  rw [test,← realize_map,← canonical_eq C w P,Functor.map_comp,Functor.map_comp,cancel_mono,
    realize_eq_iff (X := UnitCocone.inputs C P (point B)) (Y := unary P C),canonical_descend,
    descend_iff]

variable {U V : Base B} (u : Over U V)
def fullMap : full C U ⟶ full C V :=
  letI := C.day.tensor
  Functor.whiskerRight (unaryMap C u) (tensorRight (resolved M C.day (point B)).C)

theorem insert_square :
    unaryMap C u ≫ insertDiagram C V = insertDiagram C U ≫ fullMap C u := by
  apply NatTrans.ext
  funext i
  exact enter_natural C (Filtration.push C.exhaustion u i)

theorem include_square :
    sourceMap C.day M C.exhaustion C.closed u (.id (point B)) ≫ includePoint C V =
      includePoint C U ≫ fullMap C u := by
  let := C.day.tensor
  let E := C.exhaustion
  apply NatTrans.ext
  funext i
  change (derived.map (M.map (Filtration.push E u i)) ⊗ₘ derived.map (M.map (Filtration.push E (.id (point B)) i))) ≫ (𝟙 (derived.obj (M.obj (part E V i)).E) ⊗ₘ derived.map (M.map (inc E (point B) i))) = (𝟙 (derived.obj (M.obj (part E U i)).E) ⊗ₘ derived.map (M.map (inc E (point B) i))) ≫ (derived.map (M.map (Filtration.push E u i)) ▷ (derived.obj (M.obj (point B)).E))
  rw [point_push,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp

theorem test_natural :
    W.Q.map (sourceMap C.day M C.exhaustion C.closed u (.id (point B))) ≫ test C w V =
      test C w U ≫ W.Q.map (fullMap C u) := by
  rw [test,test,← Category.assoc,composite_natural,Category.assoc,← W.Q.map_comp,
    insert_square,W.Q.map_comp,Category.assoc]

theorem canonical_natural :
    W.Q.map (sourceMap C.day M C.exhaustion C.closed u (.id (point B))) ≫ canonical C w V =
      canonical C w U ≫ W.Q.map (unaryMap C u) := by
  have := W.Q_inverts _ (insert_weak C w V)
  apply (cancel_mono (W.Q.map (insertDiagram C V))).mp
  rw [Category.assoc,canonical_eq,Category.assoc,← W.Q.map_comp (unaryMap C u),insert_square,
    W.Q.map_comp,← Category.assoc (canonical _ _ _),canonical_eq,← W.Q.map_comp,
    ← W.Q.map_comp,include_square]

end right

end IndexGeometry.TOP05.ThomFunctor.Exterior.FilteredTrace

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem componentUnitsModel {B : BU} (F : BottSystem B) (M : Realization B)
    (w : M.Invariance) :
    ∃ A : BinaryModel F M,
      letI := A.day.derivedTensor
      (∀ P : Base B, componentCompact P → ∀ (a : M.T (pathBase (leftPath F P)) ⟶ M.T P),
        M.arrow (face (leftPath F P) 1) ≫ a = M.arrow (leftEnd F P) →
        (A.u.hom ▷ Tobj M A.day P) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (leftStart F P) ≫ a) =
          (λ_ _).hom) ∧
      (∀ P : Base B, componentCompact P → ∀ (a : M.T (pathBase (rightPath F P)) ⟶ M.T P),
        M.arrow (face (rightPath F P) 1) ≫ a = M.arrow (rightEnd F P) →
        (Tobj M A.day P ◁ A.u.hom) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (rightStart F P) ≫ a) =
          (ρ_ _).hom) := by
  let A := (construction F M w).toBinaryModel w
  let := A.day.derivedTensor
  refine ⟨A, ?_, ?_⟩
  · intro P h a ha
    have l : A.ext (point B) P = leftExterior M F A.day.e w A.u P :=
      (UnitDescent.componentwise_compact M F w P h).1
    rw [l]
    exact leftExterior_unit M F A.day.e A.u w P a ha
  · intro P h a ha
    have r : A.ext P (point B) = rightExterior M F A.day.e w A.u P :=
      (UnitDescent.componentwise_compact M F w P h).2
    rw [r]
    exact rightExterior_unit M F A.day.e A.u w P a ha

end IndexGeometry.TOP05.ThomFunctor.Exterior
