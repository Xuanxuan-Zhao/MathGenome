import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocEdges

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

/-- Constant diagrams after inverting pointwise stable equivalences. -/
def constant : SH ⥤ W.Localization :=
  lift ((Functor.const Index : Sp.{0} ⥤ Reedy.Diagram) ⋙ W.Q) (W := orthWeak)
    (fun _ _ _ h => W.Q_inverts _ (fun _ => h))

end Cones
namespace Outer
variable {B : BU} {F : BottSystem B} {M : Realization B}
  (C : Construction F M) (w : M.Invariance) (P Q U : Base B)

abbrev inputs (P Q : Base B) := src C.day M C.exhaustion C.closed P Q
abbrev outputs (P Q : Base B) := dst F M C.exhaustion P Q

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

private def start : (Functor.const Sp.{0}).obj (⊥_ Sp.{0}) ⟶ 𝟭 Sp.{0} where
  app _ := initial.to _
  naturality _ _ _ := initialIsInitial.hom_ext _ _

private def fac := (Generator.factorData.functorCategory Sp.{0}).factorizationData start

def replacement : Sp.{0} ⥤ Sp.{0} := fac.Z
def projection : replacement ⟶ 𝟭 Sp.{0} := fac.p

lemma weak (X : Sp.{0}) : orthWeak (projection.app X) :=
  JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
    (restriction.map (projection.app X)).hom (fac.hp X).2

variable (D : DayModel)
abbrev Cof (D : DayModel) (X : Sp.{0}) := letI := D.mc; IsCofibrant X

lemma cof (X : Sp.{0}) : Cof D (replacement.obj X) := by
  let _ := D.mc
  apply (isCofibrant_iff_of_isInitial (fac.i.app X) initialIsInitial).mpr
  rw [cofibration_iff,D.hc]
  exact fac.hi X

def projectIso (X : Sp.{0}) : orthQ.obj (replacement.obj X) ≅ orthQ.obj X :=
  letI := orthWeak.Q_inverts _ (weak X)
  asIso (orthQ.map (projection.app X))

/-- Both orders of the Day product with a fixed second parameter. -/
structure Action (D : DayModel) where
  pair : Sp.{0} × Sp.{0} ⥤ Sp.{0}
  stable : SH × SH ⥤ SH
  mu : ∀ {X Y : Sp.{0}}, Cof D X → Cof D Y →
    (stable.obj (orthQ.obj X,orthQ.obj Y) ≅ orthQ.obj (pair.obj (X,Y)))
  nat : ∀ {X Y Z V : Sp.{0}} (x : Cof D X) (y : Cof D Y) (z : Cof D Z) (v : Cof D V)
    (f : X ⟶ Z) (g : Y ⟶ V),
    stable.map (orthQ.map f, orthQ.map g) ≫ (mu z v).hom =
      (mu x y).hom ≫ orthQ.map (pair.map (f,g))

def right : Action D := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  refine ⟨tensor _,tensor _,fun x y => D.cofibrantTensor x y,?_⟩
  intro X Y Z V x y z v f g
  let a : (⟨X,x⟩ : CofibrantObject Sp.{0}) ⟶ ⟨Z,z⟩ := ObjectProperty.homMk f
  let b : (⟨Y,y⟩ : CofibrantObject Sp.{0}) ⟶ ⟨V,v⟩ := ObjectProperty.homMk g
  exact Functor.LaxMonoidal.μ_natural (CofibrantObject.ι ⋙ orthQ.{0}) a b

def left : Action D where
  pair := CategoryTheory.Prod.swap _ _ ⋙ (right D).pair
  stable := CategoryTheory.Prod.swap _ _ ⋙ (right D).stable
  mu x y := (right D).mu y x
  nat x y z v f g := (right D).nat y x v z g f

namespace Action
variable {D} (K : Action D)
abbrev fixed (Y : Sp.{0}) := replacement.prod' ((Functor.const Sp.{0}).obj Y) ⋙ K.pair
abbrev derivedFixed (Y : Sp.{0}) := (𝟭 SH).prod' ((Functor.const SH).obj (orthQ.obj Y)) ⋙ K.stable

def compare {Y : Sp.{0}} (y : Cof D Y) (X : Sp.{0}) :
    (K.derivedFixed Y).obj (orthQ.obj X) ≅ orthQ.obj ((K.fixed Y).obj X) :=
  (K.derivedFixed Y).mapIso (projectIso X).symm ≪≫ K.mu (cof D X) y

lemma natural {Y : Sp.{0}} (y : Cof D Y) {X Z : Sp.{0}} (f : X ⟶ Z) :
    (K.derivedFixed Y).map (orthQ.map f) ≫ (K.compare y Z).hom =
      (K.compare y X).hom ≫ orthQ.map ((K.fixed Y).map f) := by
  have e : orthQ.map f ≫ (projectIso Z).inv =
      (projectIso X).inv ≫ orthQ.map (replacement.map f) := by
    rw [Iso.comp_inv_eq,Category.assoc]
    change _ = _ ≫ _ ≫ orthQ.map (projection.app Z)
    rw [← orthQ.map_comp,projection.naturality,orthQ.map_comp]
    exact (Iso.inv_hom_id_assoc (projectIso X) (orthQ.map f)).symm
  rw [compare,compare,Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom,
    ← Category.assoc,← Functor.map_comp,Iso.symm_hom,e,Functor.map_comp,Category.assoc,Category.assoc]
  apply congrArg (_ ≫ ·)
  have h := K.nat (cof D X) y (cof D Z) y (replacement.map f) (𝟙 Y)
  erw [orthQ.map_id] at h
  exact h


lemma fixed_weak {Y : Sp.{0}} (y : Cof D Y) {X Z : Sp.{0}} (f : X ⟶ Z) (h : orthWeak f) :
    orthWeak ((K.fixed Y).map f) := by
  have := orthWeak.Q_inverts _ h
  have : IsIso ((K.compare y X).hom ≫ orthQ.map ((K.fixed Y).map f)) := by
    rw [← K.natural y f]
    infer_instance
  have : IsIso (orthQ.map ((K.fixed Y).map f)) :=
    IsIso.of_isIso_comp_left (K.compare y X).hom _
  exact reflectsOrthWeak _

abbrev strict (X Y : Reedy.Diagram) := X.prod' Y ⋙ K.pair

def raw (Y : Reedy.Diagram) : Reedy.Diagram ⥤ Reedy.Diagram where
  obj X := K.strict (X ⋙ replacement) Y
  map f := Functor.whiskerRight ((Functor.whiskerRight f replacement).prod' (𝟙 Y)) K.pair
  map_id X := by
    apply NatTrans.ext
    funext i
    exact (K.fixed (Y.obj i)).map_id (X.obj i)
  map_comp f g := by
    apply NatTrans.ext
    funext i
    exact (K.fixed (Y.obj i)).map_comp (f.app i) (g.app i)

abbrev Good (D : DayModel) (Y : Reedy.Diagram) := ∀ i, Cof D (Y.obj i)

def act {Y : Reedy.Diagram} (y : Good D Y) : W.Localization ⥤ W.Localization :=
  lift (K.raw Y ⋙ W.Q) (W := W) (fun _ _ f h =>
    W.Q_inverts _ (fun i => K.fixed_weak (y i) (f.app i) (h i)))

def projectPair (X Y : Reedy.Diagram) : (K.raw Y).obj X ⟶ K.strict X Y :=
  Functor.whiskerRight (NatTrans.prod' (Functor.whiskerLeft X projection) (𝟙 Y)) K.pair

def drop (X Y : Sp.{0}) : (K.fixed Y).obj X ⟶ K.pair.obj (X,Y) :=
  K.pair.map (CategoryTheory.Prod.mkHom (projection.app X) (𝟙 Y))

lemma drop_eq {X Y : Sp.{0}} (x : Cof D X) (y : Cof D Y) :
    (K.compare y X).hom ≫ orthQ.map (K.drop X Y) = (K.mu x y).hom := by
  have h := K.nat (cof D X) y x y (projection.app X) (𝟙 Y)
  erw [orthQ.map_id] at h
  rw [compare,Iso.trans_hom,Category.assoc,drop,← h]
  change ((K.derivedFixed Y).mapIso (projectIso X).symm).hom ≫
    ((K.derivedFixed Y).mapIso (projectIso X).symm).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]

lemma drop_weak {X Y : Sp.{0}} (x : Cof D X) (y : Cof D Y) : orthWeak (K.drop X Y) := by
  have : IsIso ((K.compare y X).hom ≫ orthQ.map (K.drop X Y)) := by
    rw [K.drop_eq x y]
    infer_instance
  have : IsIso (orthQ.map (K.drop X Y)) := IsIso.of_isIso_comp_left (K.compare y X).hom _
  exact reflectsOrthWeak _

def remove {X Y : Reedy.Diagram} (x : Good D X) (y : Good D Y) :
    (K.act y).obj (W.Q.obj X) ≅ W.Q.obj (K.strict X Y) := by
  have h : W (K.projectPair X Y) := fun i => K.drop_weak (x i) (y i)
  have := W.Q_inverts _ h
  exact asIso (W.Q.map (K.projectPair X Y))

def whisker {X Z Y : Reedy.Diagram} (x : Good D X) (z : Good D Z) (y : Good D Y)
    (f : W.Q.obj X ⟶ W.Q.obj Z) :
    W.Q.obj (K.strict X Y) ⟶ W.Q.obj (K.strict Z Y) :=
  (K.remove x y).inv ≫ (K.act y).map f ≫ (K.remove z y).hom

end Action
open DiagramTensor.Action Outer
variable {B : BU} {F : BottSystem B} {M : Realization B}
  (C : Construction F M) (P Q U : Base B)

abbrev single (P : Base B) := Reedy.model M (tower C.exhaustion P)
abbrev mixedL := source C.day M C.closed
  (Tower.product F (tower C.exhaustion P) (tower C.exhaustion Q)) (tower C.exhaustion U)
abbrev mixedR := source C.day M C.closed (tower C.exhaustion P)
  (Tower.product F (tower C.exhaustion Q) (tower C.exhaustion U))

lemma singleGood : Good C.day (single C P).diagram :=
  fun i => (resolved M C.day (part C.exhaustion P i)).cof

lemma outputGood : Good C.day (outputs C P Q).diagram :=
  fun i => (resolved M C.day (box F (part C.exhaustion P i) (part C.exhaustion Q i))).cof

lemma inputGood : Good C.day (inputs C P Q).diagram :=
  fun i => C.day.cm.prop_tensor _ _ (singleGood C P i) (singleGood C Q i)

def innerL :
    W.Q.obj ((right C.day).strict (inputs C P Q).diagram (single C U).diagram) ⟶
      W.Q.obj (mixedL C P Q U).diagram :=
  (right C.day).whisker (inputGood C P Q) (outputGood C P Q) (singleGood C U) (C.diagrams P Q)

def innerR :
    W.Q.obj ((left C.day).strict (inputs C Q U).diagram (single C P).diagram) ⟶
      W.Q.obj (mixedR C P Q U).diagram :=
  (left C.day).whisker (inputGood C Q U) (outputGood C Q U) (singleGood C P) (C.diagrams Q U)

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

structure Fast where
  index : Index ⥤ Index
  grows : ∀ i, i ≤ index.obj i
  sums : ∀ i x y, x ∈ E.sets i → y ∈ E.sets i → F.sum (x,y) ∈ E.sets (index.obj i)

variable {F E} (k : Fast F E) (P Q U : Base B)

def Fast.merge (i : Index) :
    Over (box F (part E P i) (part E Q i)) (part E (box F P Q) (k.index.obj i)) :=
  ⟨⟨fun z => ⟨(z.1.val,z.2.val),k.sums i _ _ z.1.property z.2.property⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,fun _ => rfl⟩

abbrev pull (j : Index ⥤ Index) := (Functor.whiskeringLeft Index Index Sp.{0}).obj j
def stretch (j : Index ⥤ Index) : W.Localization ⥤ W.Localization :=
  lift (pull j ⋙ W.Q) (W := W) (fun _ _ _ h => W.Q_inverts _ (fun i => h (j.obj i)))

variable {M : Realization B} (C : Construction F M)

def insertL (k : Fast F C.exhaustion) : (mixedL C P Q U).diagram ⟶
    k.index ⋙ (inputs C (box F P Q) U).diagram := by
  let _ := C.day.tensor
  let E := C.exhaustion
  refine { app := fun i => derived.map (M.map (k.merge P Q i)) ⊗ₘ
             derived.map (M.map (grow E U (k.grows i)))
           naturality := ?_ }
  intro i j f
  let h := leOfHom f
  let g := leOfHom (k.index.map f)
  change (derived.map (M.map (boxMap F (grow E P h) (grow E Q h))) ⊗ₘ
    derived.map (M.map (grow E U h))) ≫ _ = _ ≫
      (derived.map (M.map (grow E (box F P Q) g)) ⊗ₘ derived.map (M.map (grow E U g)))
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    mapSquare M (boxMap F (grow E P h) (grow E Q h)) (k.merge P Q j)
      (k.merge P Q i) (grow E (box F P Q) g) (fun _ => rfl),
    mapSquare M (grow E U h) (grow E U (k.grows j)) (grow E U (k.grows i))
      (grow E U g) (fun _ => rfl)]

def insertR (k : Fast F C.exhaustion) : (mixedR C P Q U).diagram ⟶
    k.index ⋙ (inputs C P (box F Q U)).diagram := by
  let _ := C.day.tensor
  let E := C.exhaustion
  refine { app := fun i => derived.map (M.map (grow E P (k.grows i))) ⊗ₘ
             derived.map (M.map (k.merge Q U i))
           naturality := ?_ }
  intro i j f
  let h := leOfHom f
  let g := leOfHom (k.index.map f)
  change (derived.map (M.map (grow E P h)) ⊗ₘ
    derived.map (M.map (boxMap F (grow E Q h) (grow E U h)))) ≫ _ = _ ≫
      (derived.map (M.map (grow E P g)) ⊗ₘ derived.map (M.map (grow E (box F Q U) g)))
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    mapSquare M (boxMap F (grow E Q h) (grow E U h)) (k.merge Q U j)
      (k.merge Q U i) (grow E (box F Q U) g) (fun _ => rfl),
    mapSquare M (grow E P h) (grow E P (k.grows j)) (grow E P (k.grows i))
      (grow E P g) (fun _ => rfl)]

abbrev triLeft := (right C.day).strict (inputs C P Q).diagram (single C U).diagram
abbrev triRight := (left C.day).strict (inputs C Q U).diagram (single C P).diagram

def rebracket : triLeft P Q U C ⟶ triRight P Q U C := by
  let _ := C.day.tensor
  refine { app := fun i => (α_ ((single C P).diagram.obj i)
           ((single C Q).diagram.obj i) ((single C U).diagram.obj i)).hom
           naturality := ?_ }
  intro i j f
  exact associator_naturality ((single C P).diagram.map f) ((single C Q).diagram.map f)
    ((single C U).diagram.map f)

end DiagramTensor
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent

end
noncomputable section
open CategoryTheory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent
open BottSpaceSpec ThomFunctorSpec Filtration OrthogonalComparison OrthogonalSpec ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : BU} {F : BottSystem B} {M : Realization B} {w : M.Invariance}
  {P Q U : Base B}

def StageData.Coherent (s : StageData F M w P Q U) : Prop :=
  letI := (construction F M w).day.mc
  let X := towerModel F M w P Q U
  let b := fun i => (Reedy.project X.diagram).app i ≫ X.cone.ι.app i
  ∃ h : ∀ i, s.paths i, Glue.Compatible (R := Reedy.replace.obj X.diagram) s.J b s.f s.g h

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

/-- Use the compact-image bound twice, first for the inner product,
then for the outer product. No bound on the individual coordinates
of points in a partial sum is needed. -/
abbrev twice := k.index ⋙ k.index
abbrev window (Y : Base B) := twice C k ⋙ (single C Y).diagram

def exitMap {V W' Y : Base B} (a : Over (box F V W') Y) :
    k.index ⋙ (outputs C V W').diagram ⟶ window C k Y where
  app i := derived.map (M.map ((k.merge V W' (k.index.obj i)).thenMap
    (Filtration.push C.exhaustion a ((twice C k).obj i))))
  naturality i j f := mapSquare M
    (boxMap F (grow C.exhaustion V (leOfHom (k.index.map f)))
      (grow C.exhaustion W' (leOfHom (k.index.map f))))
    ((k.merge V W' (k.index.obj j)).thenMap (Filtration.push C.exhaustion a ((twice C k).obj j)))
    ((k.merge V W' (k.index.obj i)).thenMap (Filtration.push C.exhaustion a ((twice C k).obj i)))
    (grow C.exhaustion Y (leOfHom ((twice C k).map f))) (fun _ => rfl)

def finish (Y : Base B) :
    W.Q.obj (window C k Y) ⟶ constant.obj (Tobj M C.day Y) :=
  W.Q.map (Functor.whiskerLeft (twice C k) (single C Y).cone.ι) ≫
    constant.map (resolved M C.day Y).iso.hom

abbrev cylinderBase := pathBase (assocPath F P Q U)

def left :
    W.Q.obj (triLeft P Q U C) ⟶ W.Q.obj (window C k (cylinderBase (F := F) P Q U)) :=
  innerL C P Q U ≫ W.Q.map (insertL P Q U C k) ≫
    (stretch k.index).map (C.diagrams (box F P Q) U) ≫
    W.Q.map (exitMap C k (assocLeft F P Q U))

def right :
    W.Q.obj (triLeft P Q U C) ⟶ W.Q.obj (window C k (cylinderBase (F := F) P Q U)) :=
  W.Q.map (rebracket P Q U C) ≫ innerR C P Q U ≫ W.Q.map (insertR P Q U C k) ≫
    (stretch k.index).map (C.diagrams P (box F Q U)) ≫
    W.Q.map (exitMap C k (assocRight F P Q U))

end Bounded
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.DiagramTensor

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.SequentialModel
open Filtration Filtration.Reedy OrthogonalComparison ConvolutionSpec OrthogonalSpec
open CategoryTheory.MorphismProperty
open TelescopeSpec (next)
variable {A : Type*} [Category* A] [ModelCategory A]
structure FreeSource (X : Index ⥤ A) : Prop where
  obj : ∀ i, IsCofibrant (X.obj i)
  step : ∀ i, Cofibration (X.map (TelescopeSpec.step i))

open BottSpaceSpec ThomFunctorSpec DiagramTensor DiagramTensor.Bounded
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
  (P Q U : Base B) (k : Fast F (construction F M w).exhaustion)
local notation "C₀" => construction F M w
local notation "Y₀" => cylinderBase (F := F) P Q U

structure FinishedPair where
  Z : Reedy.Diagram
  free : letI := (C₀).day.mc; FreeSource Z
  q : Z ⟶ triLeft P Q U C₀
  source : W q
  V : Sp.{0}
  fib : letI := (C₀).day.mc; IsFibrant V
  v : Tobj M (C₀).day Y₀ ≅ orthQ.obj V
  K : letI := (C₀).day.mc; PathObject V
  good : letI := (C₀).day.mc; K.IsVeryGood
  f : Z ⟶ (Functor.const Index).obj V
  g : Z ⟶ (Functor.const Index).obj V
  hf : W.Q.map f = W.Q.map q ≫ (Bounded.left C₀ P Q U k ≫ finish C₀ k Y₀) ≫
    Cones.constant.map v.hom
  hg : W.Q.map g = W.Q.map q ≫ (Bounded.right C₀ P Q U k ≫ finish C₀ k Y₀) ≫
    Cones.constant.map v.hom
  h : letI := (C₀).day.mc; ∀ i, K.RightHomotopy (f.app i) (g.app i)

def existenceSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)
    (P Q U : Base B) (k : Fast F (construction F M w).exhaustion),
    Nonempty (FinishedPair F M w P Q U k)

def coherenceSpec : Prop :=
  ∀ {B : BU} {F : BottSystem B} {M : Realization B} {w : M.Invariance}
    {P Q U : Base B} {k : Fast F (construction F M w).exhaustion}
    (L : FinishedPair F M w P Q U k) (s : StageData F M w P Q U),
    (letI := (construction F M w).day.mc
     ∃ t : ∀ i, L.K.RightHomotopy (L.f.app i) (L.g.app i),
       ∀ i, Glue.Related L.K (t i).h (L.Z.map (TelescopeSpec.step i) ≫ (t (next i)).h)) →
    s.Coherent

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.SequentialModel
