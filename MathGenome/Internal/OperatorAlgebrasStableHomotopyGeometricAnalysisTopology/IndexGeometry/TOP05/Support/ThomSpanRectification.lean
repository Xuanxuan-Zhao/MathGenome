import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpanRectification
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Spans
open OrthogonalComparison OrthogonalSpec ConvolutionSpec LevelSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits
local instance : orthWeak.{0}.HasTwoOutOfThreeProperty := StableModel.stableTwo restriction
abbrev Diagram := J ⥤ Sp.{0}
abbrev Chains := Chain Sp.{0} O

namespace Chain
variable (X Y : Chains)
private def factorData :
    MorphismProperty.FunctorialFactorizationData (cof orth.{0}) (fib orth ⊓ LevelSpec.weak orth) := by
  apply Nonempty.some
  obtain ⟨_,_,h,_⟩ := LevelModel.both.{0}.2.2.2.2.1
  exact ⟨h.2.1.nonempty_functorialFactorizationData.some.ofLE (LevelModel.cellsLift h) le_rfl⟩
private def init (A : Sp.{0}) := initial.to A
private def res (A : Sp.{0}) := factorData.factorizationData (init A)
private def resMap {A B : Sp.{0}} (u : A ⟶ B) : (res A).Z ⟶ (res B).Z :=
  factorData.mapZ (Arrow.homMk (𝟙 _) u (initialIsInitial.hom_ext _ _))

private theorem res_nat {A B : Sp.{0}} (u : A ⟶ B) :
    resMap u ≫ (res B).p = (res A).p ≫ u :=
  factorData.mapZ_p (show Arrow.mk (init A) ⟶ Arrow.mk (init B) from Arrow.homMk (𝟙 _) u (initialIsInitial.hom_ext _ _))

private theorem levelStable {A B : Sp.{0}} {p : A ⟶ B} (h : LevelSpec.weak orth p) : orthWeak p :=
  JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
    (restriction.map p).hom h

/-- At zero repeat the outgoing edge so that every boundary has two summands. -/
private def incoming : ∀ _ : ℕ, Sp.{0}
  | 0 => (res (X.edge 0)).Z
  | n+1 => (res (X.edge n)).Z

private def arrival : ∀ n : ℕ, X.incoming n ⟶ X.node n
  | 0 => (res (X.edge 0)).p ≫ X.back 0
  | n+1 => (res (X.edge n)).p ≫ X.forth n

private def boundary (n : ℕ) : X.incoming n ⨿ (res (X.edge n)).Z ⟶ X.node n :=
  coprod.desc (X.arrival n) ((res (X.edge n)).p ≫ X.back n)

private def fill (n : ℕ) := factorData.factorizationData (X.boundary n)

/-- Resolve edges first, then factor the two incident maps jointly at each node. -/
def prepare : Chains where
  node n := (X.fill n).Z
  edge n := (res (X.edge n)).Z
  back n := coprod.inr ≫ (X.fill n).i
  forth n := coprod.inl ≫ (X.fill (n+1)).i
  weak n := by
    apply orthWeak.of_postcomp _ (X.fill n).p (levelStable (X.fill n).hp.2)
    rw [Category.assoc,(X.fill n).fac,boundary,coprod.inr_desc]
    exact orthWeak.comp_mem _ _ (levelStable (res (X.edge n)).hp.2) (X.weak n)

theorem prepared (n : ℕ) : cof orth (X.prepare.forth n) := by
  obtain ⟨_,_,_,_,_,_,_,_,M,_,_,hc,_⟩ := StableModel.both.{0}.2
  have c : IsCofibrant (res (X.edge (n+1))).Z := by
    rw [isCofibrant_iff_of_isInitial (res (X.edge (n+1))).i initialIsInitial,cofibration_iff,hc]
    exact (res _).hi
  have h : Cofibration (X.fill (n+1)).i := by
    rw [cofibration_iff,hc]
    exact (X.fill _).hi
  rw [← hc,← cofibration_iff]
  change Cofibration ((coprod.inl : X.incoming (n+1) ⟶ _ ⨿ (res (X.edge (n+1))).Z) ≫
    (X.fill (n+1)).i)
  infer_instance

def projection : Hom X.prepare X where
  node n := (X.fill n).p
  edge n := (res (X.edge n)).p
  back n := by
    change (coprod.inr ≫ (X.fill n).i) ≫ _ = _
    rw [Category.assoc,(X.fill n).fac,boundary,coprod.inr_desc]
  forth n := by
    change (coprod.inl ≫ (X.fill (n+1)).i) ≫ _ = _
    rw [Category.assoc,(X.fill (n+1)).fac,boundary,coprod.inl_desc]
    rfl

theorem projection_weak (n : ℕ) : orthWeak (X.projection.node n) :=
  levelStable (X.fill n).hp.2

variable {X Y}
private def arrivalMap (f : Hom X Y) : ∀ n, X.incoming n ⟶ Y.incoming n
  | 0 => resMap (f.edge 0)
  | n+1 => resMap (f.edge n)

private theorem arrival_nat (f : Hom X Y) (n : ℕ) :
    arrivalMap f n ≫ Y.arrival n = X.arrival n ≫ f.node n := by
  cases n with
  | zero => rw [arrivalMap,arrival,arrival,← Category.assoc,res_nat,Category.assoc,
      ← f.back,Category.assoc]
  | succ n => rw [arrivalMap,arrival,arrival,← Category.assoc,res_nat,Category.assoc,
      ← f.forth,Category.assoc]

private def bdMap (f : Hom X Y) (n : ℕ) : Arrow.mk (X.boundary n) ⟶ Arrow.mk (Y.boundary n) :=
  Arrow.homMk (coprod.map (arrivalMap f n) (resMap (f.edge n))) (f.node n) (by
    apply coprod.hom_ext
    · simp only [Arrow.mk_hom,boundary,coprod.inl_map_assoc,coprod.inl_desc,coprod.inl_desc_assoc,arrival_nat]
    · simp only [Arrow.mk_hom,boundary,coprod.inr_map_assoc,coprod.inr_desc,coprod.inr_desc_assoc]
      rw [← Category.assoc,res_nat,Category.assoc,Category.assoc,f.back])

def prepareMap (f : Hom X Y) : Hom X.prepare Y.prepare where
  node n := factorData.mapZ (bdMap f n)
  edge n := resMap (f.edge n)
  back n := by
    change (coprod.inr ≫ (factorData.factorizationData (X.boundary n)).i) ≫ _ = _
    rw [Category.assoc,factorData.i_mapZ,← Category.assoc]
    exact congrArg (· ≫ (Y.fill n).i) (coprod.inr_map _ _)
  forth n := by
    change (coprod.inl ≫ (factorData.factorizationData (X.boundary (n+1))).i) ≫ _ = _
    rw [Category.assoc,factorData.i_mapZ,← Category.assoc]
    exact congrArg (· ≫ (Y.fill (n+1)).i) (coprod.inl_map _ _)

theorem projection_nat (f : Hom X Y) (n : ℕ) :
    (prepareMap f).node n ≫ Y.projection.node n = X.projection.node n ≫ f.node n :=
  factorData.mapZ_p (bdMap f n)

private theorem res_id (A : Sp.{0}) : resMap (𝟙 A) = 𝟙 _ :=
  factorData.mapZ_id (init A)

private theorem res_comp {A B C : Sp.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    resMap (f ≫ g) = resMap f ≫ resMap g := by
  unfold resMap
  rw [← factorData.mapZ_comp]
  congr 1

private theorem prep_id (X : Chains) (n : ℕ) :
    (prepareMap (𝟙 X)).node n = 𝟙 _ := by
  have a : arrivalMap (𝟙 X) n = 𝟙 _ := by cases n <;> exact res_id _
  have b : bdMap (𝟙 X) n = 𝟙 _ := by
    apply Arrow.hom_ext
    · change coprod.map (arrivalMap (𝟙 X) n) (resMap (𝟙 _)) = 𝟙 _
      rw [a,res_id,coprod.map_id_id]
    · rfl
  exact (congrArg factorData.mapZ b).trans (factorData.mapZ_id _)

private theorem prep_comp {Z : Chains} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (prepareMap (f ≫ g)).node n = (prepareMap f).node n ≫ (prepareMap g).node n := by
  have a : arrivalMap (f ≫ g) n = arrivalMap f n ≫ arrivalMap g n := by
    cases n <;> exact res_comp _ _
  have b : bdMap (f ≫ g) n = bdMap f n ≫ bdMap g n := by
    apply Arrow.hom_ext
    · change coprod.map (arrivalMap (f ≫ g) n) (resMap (f.edge n ≫ g.edge n)) =
        coprod.map (arrivalMap f n) (resMap (f.edge n)) ≫
          coprod.map (arrivalMap g n) (resMap (g.edge n))
      rw [a,res_comp]
      apply coprod.hom_ext <;> simp
    · rfl
  exact (congrArg factorData.mapZ b).trans (factorData.mapZ_comp _ _)

def normalization : Chains ⥤ Chains where
  obj X := X.prepare
  map f := prepareMap f
  map_id X := Hom.ext (funext (prep_id X)) (funext fun n => res_id (X.edge n))
  map_comp f g := Hom.ext (funext (prep_comp f g))
    (funext fun n => res_comp (f.edge n) (g.edge n))

def project : normalization ⟶ 𝟭 _ where
  app X := X.projection
  naturality _ _ f := Hom.ext (funext (projection_nat f)) (funext fun n => res_nat (f.edge n))

theorem project_weak (X : Chains) : pointwise O (project.app X) :=
  ⟨X.projection_weak, fun n => levelStable (res (X.edge n)).hp.2⟩

variable (X)
/-- Attach the next node to the sequence along the common edge. -/
private def stage : ∀ n, Σ A : Sp.{0}, X.node n ⟶ A
  | 0 => ⟨_,𝟙 _⟩
  | n+1 => ⟨pushout (X.forth n) (X.back n ≫ (stage n).2), pushout.inl _ _⟩

private def link (n : ℕ) : (X.stage n).1 ⟶ (X.stage (n+1)).1 :=
  pushout.inr (X.forth n) (X.back n ≫ (X.stage n).2)

def straight : Diagram :=
  (show Monotone (ULift.down : J → ℕ) from fun _ _ h => h).functor ⋙
    CategoryTheory.Functor.ofSequence X.link

def incl (n : ℕ) : X.node n ⟶ X.straight.obj ⟨n⟩ := (X.stage n).2

theorem square (n : ℕ) :
    IsPushout (X.forth n) (X.back n ≫ X.incl n) (X.incl (n+1))
      (X.straight.map (TelescopeSpec.step ⟨n⟩)) := by
  have e : X.straight.map (TelescopeSpec.step ⟨n⟩) = X.link n :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ X.link n
  rw [e]
  exact IsPushout.of_hasPushout _ _

theorem incl_weak (c : ∀ n, cof orth (X.forth n)) (n : ℕ) : O (X.incl n) := by
  induction n with
  | zero => exact oid _
  | succ n ih =>
    exact StableModel.orthProper (X.square n) (c n)
      (orthWeak.comp_mem _ _ (X.weak n) ih)

def into : X ⟶ (ofDiagram oid).obj X.straight where
  node := X.incl
  edge n := X.back n ≫ X.incl n
  back _ := (Category.comp_id _).symm
  forth n := (X.square n).w

variable {X} {U V : Diagram}
private structure Leg (X : Chains) {U : Diagram} (f : X ⟶ (ofDiagram oid).obj U) (n : ℕ) where
  val : X.straight.obj ⟨n⟩ ⟶ U.obj ⟨n⟩
  eq : X.incl n ≫ val = f.node n

private def legs (f : X ⟶ (ofDiagram oid).obj U) : ∀ n, Leg X f n
  | 0 => ⟨f.node 0, Category.id_comp _⟩
  | n+1 => by
    have b : X.back n ≫ f.node n = f.edge n := (f.back n).trans (Category.comp_id _)
    have e : X.forth n ≫ f.node (n+1) =
        (X.back n ≫ X.incl n) ≫ (legs f n).val ≫ U.map (TelescopeSpec.step ⟨n⟩) := by
      rw [Category.assoc,← Category.assoc (X.incl n),(legs f n).eq,← Category.assoc,b]
      exact f.forth n
    exact ⟨(X.square n).desc _ _ e,(X.square n).inl_desc _ _ e⟩

private def up : ℕ ⥤ J :=
  (show Monotone (ULift.up : ℕ → J) from fun _ _ h => h).functor

def lift (f : X ⟶ (ofDiagram oid).obj U) : X.straight ⟶ U where
  app i := (legs f i.down).val
  naturality := by
    rintro ⟨i⟩ ⟨j⟩ a
    let t : up ⋙ X.straight ⟶ up ⋙ U := NatTrans.ofSequence (fun n => (legs f n).val)
      (fun n => by
        change X.straight.map (TelescopeSpec.step ⟨n⟩) ≫ (legs f (n+1)).val = _
        rw [legs]
        exact (X.square n).inr_desc _ _ _)
    exact t.naturality (homOfLE (show i ≤ j from leOfHom a))

theorem incl_lift (f : X ⟶ (ofDiagram oid).obj U) (n : ℕ) :
    X.incl n ≫ (lift f).app ⟨n⟩ = f.node n := (legs f n).eq

theorem unique {a b : X.straight ⟶ U}
    (h : ∀ n, X.incl n ≫ a.app ⟨n⟩ = X.incl n ≫ b.app ⟨n⟩) : a = b := by
  apply NatTrans.ext
  funext ⟨n⟩
  induction n with
  | zero => exact (Category.id_comp _).symm.trans ((h 0).trans (Category.id_comp _))
  | succ n ih =>
    apply (X.square n).hom_ext (h _)
    erw [a.naturality (TelescopeSpec.step ⟨n⟩),b.naturality (TelescopeSpec.step ⟨n⟩),ih]

def map (f : X ⟶ Y) : X.straight ⟶ Y.straight := lift (f ≫ Y.into)

theorem incl_map (f : X ⟶ Y) (n : ℕ) :
    X.incl n ≫ (map f).app ⟨n⟩ = f.node n ≫ Y.incl n := incl_lift _ _

theorem lift_natural (f : Hom X Y) (g : Hom X ((ofDiagram oid).obj U)) (k : Hom Y ((ofDiagram oid).obj V))
    (t : U ⟶ V) (h : ∀ n, f.node n ≫ k.node n = g.node n ≫ t.app ⟨n⟩) :
    map f ≫ lift k = lift g ≫ t := by
  apply unique
  intro n
  rw [NatTrans.comp_app,NatTrans.comp_app,← Category.assoc,incl_map,
    Category.assoc,incl_lift,← Category.assoc,incl_lift,h]

abbrev diagram (X : Chains) := X.prepare.straight

def transition (f : Hom X Y) : X.diagram ⟶ Y.diagram := map (prepareMap f)

def toDiagram (f : Hom X ((ofDiagram oid).obj U)) : X.diagram ⟶ U :=
  lift (X.projection ≫ f)

theorem toDiagram_nat (f : Hom X Y) (g : Hom X ((ofDiagram oid).obj U)) (k : Hom Y ((ofDiagram oid).obj V))
    (t : U ⟶ V) (h : ∀ n, f.node n ≫ k.node n = g.node n ≫ t.app ⟨n⟩) :
    transition f ≫ toDiagram k = toDiagram g ≫ t := by
  apply lift_natural
  intro n
  change (prepareMap f).node n ≫ Y.projection.node n ≫ k.node n =
    (X.projection.node n ≫ g.node n) ≫ _
  rw [← Category.assoc,projection_nat,Category.assoc,h,Category.assoc]

theorem toDiagram_weak (f : Hom X ((ofDiagram oid).obj U)) (h : ∀ n, orthWeak (f.node n)) :
    WD O (toDiagram f) := by
  rintro ⟨n⟩
  apply orthWeak.of_precomp (X.prepare.incl n) _ (X.prepare.incl_weak X.prepared n)
  rw [toDiagram,incl_lift]
  exact orthWeak.comp_mem _ _ (X.projection_weak n) (h n)

theorem transition_weak (f : Hom X Y) (h : ∀ n, orthWeak (f.node n)) : WD O (transition f) := by
  rintro ⟨n⟩
  apply orthWeak.of_precomp (X.prepare.incl n) _ (X.prepare.incl_weak X.prepared n)
  rw [transition,incl_map]
  refine orthWeak.comp_mem _ _ ?_ (Y.prepare.incl_weak Y.prepared n)
  apply orthWeak.of_postcomp _ (Y.projection.node n) (Y.projection_weak n)
  rw [projection_nat]
  exact orthWeak.comp_mem _ _ (X.projection_weak n) (h n)

/-- Invert the projection and follow it by the node inclusion into the pushout. -/
def atNode (X : Chains) (n : ℕ) :
    orthQ.obj (X.node n) ≅ orthQ.obj (X.diagram.obj ⟨n⟩) := by
  have := orthWeak.Q_inverts _ (X.projection_weak n)
  have := orthWeak.Q_inverts _ (X.prepare.incl_weak X.prepared n)
  exact (asIso (orthQ.map (X.projection.node n))).symm ≪≫ asIso (orthQ.map (X.prepare.incl n))

theorem atNode_toDiagram (f : Hom X ((ofDiagram oid).obj U)) (n : ℕ) :
    (X.atNode n).hom ≫ orthQ.map ((toDiagram f).app ⟨n⟩) = orthQ.map (f.node n) := by
  have := orthWeak.Q_inverts _ (X.projection_weak n)
  change (inv (orthQ.map (X.projection.node n)) ≫ orthQ.map (X.prepare.incl n)) ≫ _ = _
  rw [Category.assoc,← Functor.map_comp,toDiagram,incl_lift]
  change inv _ ≫ orthQ.map (X.projection.node n ≫ f.node n) = _
  rw [Functor.map_comp,IsIso.inv_hom_id_assoc]

theorem atNode_transition (f : Hom X Y) (n : ℕ) :
    (X.atNode n).hom ≫ orthQ.map ((transition f).app ⟨n⟩) =
      orthQ.map (f.node n) ≫ (Y.atNode n).hom := by
  have := orthWeak.Q_inverts _ (X.projection_weak n)
  have := orthWeak.Q_inverts _ (Y.projection_weak n)
  change (inv (orthQ.map (X.projection.node n)) ≫ orthQ.map (X.prepare.incl n)) ≫ _ =
    _ ≫ inv (orthQ.map (Y.projection.node n)) ≫ orthQ.map (Y.prepare.incl n)
  rw [Category.assoc,← Functor.map_comp,transition,incl_map,Functor.map_comp,← Category.assoc,
    ← Category.assoc]
  congr 1
  apply (cancel_epi (orthQ.map (X.projection.node n))).mp
  rw [IsIso.hom_inv_id_assoc,← Category.assoc,← Functor.map_comp,← projection_nat,
    Functor.map_comp,Category.assoc,IsIso.hom_inv_id,Category.comp_id]


def rectify : Chains ⥤ Diagram where
  obj X := X.diagram
  map f := transition f
  map_id X := by
    apply unique
    intro n
    rw [transition,incl_map,prep_id,NatTrans.id_app,Category.comp_id,Category.id_comp]
  map_comp f g := by
    apply unique
    intro n
    rw [transition,transition,transition,incl_map,prep_comp,NatTrans.comp_app,
      ← Category.assoc,incl_map,Category.assoc,Category.assoc,incl_map]

def counit (U : Diagram) : rectify.obj ((ofDiagram oid).obj U) ⟶ U :=
  toDiagram (𝟙 ((ofDiagram oid).obj U))

theorem counit_nat (f : U ⟶ V) :
    rectify.map ((ofDiagram oid).map f) ≫ counit V = counit U ≫ f := by
  apply toDiagram_nat
  intro n
  change f.app ⟨n⟩ ≫ 𝟙 _ = 𝟙 _ ≫ f.app ⟨n⟩
  rw [Category.id_comp,Category.comp_id]

theorem counit_weak (U : Diagram) : WD O (counit U) :=
  toDiagram_weak _ (fun _ => oid _)

end Chain
open Chain Localization.Construction

def rect : LC O ⥤ (WD O).Localization :=
  lift (rectify ⋙ (WD O).Q) (W := pointwise O)
    (fun _ _ f h => (WD O).Q_inverts _ (transition_weak f h.1))

def comparison (U : Diagram) :
    rect.obj ((strict oid).obj ((WD O).Q.obj U)) ≅ (WD O).Q.obj U := by
  have := (WD O).Q_inverts _ (counit_weak U)
  exact asIso ((WD O).Q.map (counit U))

def strictComparison : strict oid ⋙ rect ≅ 𝟭 _ :=
  extendIso (WD O) _ _ comparison (by
    intro U V f
    simp only [Functor.comp_map,strict,rect,lift_map,Functor.id_map]
    change (WD O).Q.map (rectify.map ((ofDiagram oid).map f)) ≫
      (WD O).Q.map (counit V) = (WD O).Q.map (counit U) ≫ (WD O).Q.map f
    rw [← Functor.map_comp,← Functor.map_comp,counit_nat])

def nodeComparison (n : ℕ) : ev O n ≅ rect ⋙ evalD O n :=
  extendIso (pointwise O) _ _ (fun X => X.atNode n) (by
    intro X Y f
    simp only [Functor.comp_map,ev,rect,evalD,lift_map]
    exact (atNode_transition f n).symm)

theorem agreement (X : (WD O).Localization) (n : ℕ) :
    (nodeComparison n).hom.app ((strict oid).obj X) ≫
      (evalD O n).map (strictComparison.hom.app X) = (strictEv oid n).hom.app X := by
  obtain ⟨U,rfl⟩ := (objEquiv (WD O)).surjective X
  change (((ofDiagram oid).obj U).atNode n).hom ≫
    (evalD O n).map ((WD O).Q.map (counit U)) = 𝟙 _
  simp only [evalD,lift_map]
  exact (atNode_toDiagram (𝟙 ((ofDiagram oid).obj U)) n).trans (orthQ.map_id _)

theorem rectification : rectificationSpec :=
  ⟨⟨rect,strictComparison,nodeComparison,agreement⟩⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.Spans
