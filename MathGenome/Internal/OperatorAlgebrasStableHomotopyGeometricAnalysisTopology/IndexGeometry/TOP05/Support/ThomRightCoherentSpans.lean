import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRightCoherentSpans

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open FilteredTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace RightCorrection
variable {B : BU} {F : BottSystem B} {M : Realization B} (C : Construction F M)
abbrev input (P Q : Base B) := W.Q.obj (UnitCocone.inputs C P Q).diagram
abbrev act {P Q S U : Base B} (u : Over P S) (v : Over Q U) :=
  W.Q.map (sourceMap C.day M C.exhaustion C.closed u v)

structure Correction where
  iso : ∀ P Q, input C P Q ≅ input C P Q
  natural : ∀ {P Q S U} (u : Over P S) (v : Over Q U),
    act C u v ≫ (iso S U).hom = (iso P Q).hom ≫ act C u v
  node : ∀ P Q i, (evaluate i).map (iso P Q).hom = 𝟙 _

variable (a : Correction C)
theorem strict_node (P Q : Base B) (n : ℕ) :
    (Spans.ev Spans.O n).map ((Spans.strict Spans.oid).map (a.iso P Q).hom) = 𝟙 _ := by
  have h := (Spans.strictEv Spans.oid n).hom.naturality (a.iso P Q).hom
  change (Spans.ev Spans.O n).map ((Spans.strict Spans.oid).map (a.iso P Q).hom) ≫ 𝟙 _ =
    𝟙 _ ≫ (evaluate ⟨n⟩).map (a.iso P Q).hom at h
  rwa [Category.comp_id,Category.id_comp,a.node] at h

def adjusted : Interchange.Concrete M C.day C.exhaustion C.ordered where
  iso P Q := (Spans.strict Spans.oid).mapIso (a.iso P Q) ≪≫ C.interchange.iso P Q
  natural {P Q S U} u v := by
    have h := congrArg (Spans.strict Spans.oid).map (a.natural u v)
    unfold act at h
    rw [Functor.map_comp,Functor.map_comp,Descent.strictSource] at h
    dsimp only [Iso.trans_hom,Functor.mapIso_hom]
    rw [← Category.assoc,h,Category.assoc,C.interchange.natural,Category.assoc]
  formula P Q n := by
    let := C.day.tensor
    dsimp only [Iso.trans_hom,Functor.mapIso_hom]
    erw [Functor.map_comp,strict_node,Category.id_comp]
    exact C.interchange.formula P Q n

abbrev update : Construction F M := { C with interchange := adjusted C a }

theorem diagrams (P Q : Base B) :
    (update C a).diagrams P Q = (a.iso P Q).hom ≫ C.diagrams P Q := by
  have h := C.rectification.natural
    (Descent.spans (adjusted C a) C.geometry C.closed P Q)
    (Descent.spans C.interchange C.geometry C.closed P Q)
    (a.iso P Q).hom (𝟙 _) (by
      rw [CategoryTheory.Functor.map_id,Category.comp_id]
      dsimp only [Descent.spans,adjusted,Iso.trans_hom,Functor.mapIso_hom]
      rw [Category.assoc])
  rw [Category.comp_id] at h
  exact h.symm

theorem test (w : M.Invariance) (P : Base B) :
    right.test (update C a) w P = (a.iso P (point B)).hom ≫ right.test C w P := by
  unfold right.test right.composite
  rw [diagrams,Category.assoc,Category.assoc,Category.assoc]
  rfl

open right
open OrthogonalSpec ConvolutionSpec HomotopicalAlgebra OrderedBlocks Generator
open CategoryTheory.Limits Localization.Construction
variable (w : M.Invariance) (P : Base B)
namespace Tail
variable (n : Index)

def index : Index ⥤ Index where
  obj i := max n i
  map f := homOfLE (max_le_max le_rfl (leOfHom f))

def restrict : Reedy.Diagram ⥤ Reedy.Diagram :=
  (Functor.whiskeringLeft _ _ _).obj (index n)

def tailFunctor : W.Localization ⥤ W.Localization :=
  lift (restrict n ⋙ W.Q) (W := W) (fun _ _ _ h => W.Q_inverts _ (fun i => h (max n i)))

theorem restrict_map {X Y : Reedy.Diagram} (f : X ⟶ Y) :
    (tailFunctor n).map (W.Q.map f) = W.Q.map ((restrict n).map f) :=
  Spans.lift_map _ _ f

def advance (X : Reedy.Diagram) : X ⟶ (restrict n).obj X where
  app i := X.map (homOfLE (le_max_right n i))
  naturality i j f := by
    change X.map f ≫ X.map _ = X.map _ ≫ X.map ((index n).map f)
    rw [← Functor.map_comp,← Functor.map_comp,Subsingleton.elim (f ≫ _) _]

def advanceAll : W.Q ⋙ 𝟭 _ ⟶ W.Q ⋙ tailFunctor n where
  app X := W.Q.map (advance n X)
  naturality X Y f := by
    change W.Q.map f ≫ W.Q.map _ = W.Q.map _ ≫ (tailFunctor n).map (W.Q.map f)
    rw [restrict_map,← Functor.map_comp,← Functor.map_comp]
    apply congrArg W.Q.map
    apply NatTrans.ext
    funext i
    exact (f.naturality (homOfLE (le_max_right n i))).symm

theorem advance_natural {X Y : Reedy.Diagram} (f : W.Q.obj X ⟶ W.Q.obj Y) :
    f ≫ W.Q.map (advance n Y) = W.Q.map (advance n X) ≫ (tailFunctor n).map f := by
  have h := (natTransExtension (advanceAll n)).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

theorem eval {X Y : Reedy.Diagram} (f : W.Q.obj X ⟶ W.Q.obj Y) (i : Index) :
    (evaluate i).map ((tailFunctor n).map f) = (evaluate (max n i)).map f := by
  let a : W.Q ⋙ tailFunctor n ⋙ evaluate i ⟶ W.Q ⋙ evaluate (max n i) :=
    { app := fun _ => 𝟙 _
      naturality := by
        intro U V g
        change (evaluate i).map ((tailFunctor n).map (W.Q.map g)) ≫ 𝟙 _ =
          𝟙 _ ≫ (evaluate (max n i)).map (W.Q.map g)
        rw [Category.comp_id,Category.id_comp,restrict_map,evaluate_map,evaluate_map]
        rfl }
  have e := (natTransExtension a).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at e
  change (evaluate i).map ((tailFunctor n).map f) ≫ 𝟙 _ = 𝟙 _ ≫ (evaluate (max n i)).map f at e
  rwa [Category.comp_id,Category.id_comp] at e

def exhaustion (E : Exhaustion B) : Exhaustion B where
  sets i := E.sets (max n i)
  mono _ _ e := E.mono (max_le_max le_rfl e)
  compact i := E.compact _
  captures K h := by
    obtain ⟨i,hi⟩ := E.captures K h
    exact ⟨i,hi.trans (E.mono (le_max_right _ _))⟩

theorem advance_iso (X Y : Augmented) (e : X.diagram ⟶ Y.diagram)
    (p : X.cone.pt ≅ Y.cone.pt)
    (h : ∀ i, X.cone.ι.app i ≫ p.hom = e.app i ≫ Y.cone.ι.app i) :
    IsIso (realize.map (W.Q.map e)) := by
  have := X.iso
  have := Y.iso
  rw [realize_map]
  have : IsIso (orthQ.map (total.map e) ≫ orthQ.map (augment Y.cone)) := by
    rw [← orthQ.map_comp,← augment_natural _ _ e p.hom h,orthQ.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (orthQ.map (augment Y.cone))

theorem unary_iso : IsIso (realize.map (W.Q.map (advance n (unary P C).diagram))) := by
  let Y := model M (tower (exhaustion n C.exhaustion) P)
  apply advance_iso (unary P C) Y (advance n (unary P C).diagram) (Iso.refl _)
  intro i
  erw [Iso.refl_hom,Category.comp_id]
  exact ((unary P C).cone.w (homOfLE (le_max_right n i))).symm

theorem input_iso (Q : Base B) :
    IsIso (realize.map (W.Q.map (advance n (UnitCocone.inputs C P Q).diagram))) := by
  let X := UnitCocone.inputs C P Q
  let Y := src C.day M (exhaustion n C.exhaustion) C.closed P Q
  apply advance_iso X Y (advance n X.diagram) (Iso.refl _)
  intro i
  erw [Iso.refl_hom,Category.comp_id]
  exact (X.cone.w (homOfLE (le_max_right n i))).symm

theorem detect (U V : Base B) (a b : W.Q.obj (UnitCocone.inputs C U V).diagram ⟶
    W.Q.obj (unary P C).diagram) :
    realize.map ((tailFunctor n).map a) = realize.map ((tailFunctor n).map b) ↔
    realize.map a = realize.map b := by
  have := input_iso C U n V
  have := unary_iso C P n
  rw [← cancel_epi (realize.map (W.Q.map (advance n (UnitCocone.inputs C U V).diagram))),
    ← realize.map_comp,← realize.map_comp,← advance_natural,← advance_natural,
    realize.map_comp,realize.map_comp,cancel_mono]

def start := (C.exhaustion.captures {B.pt} isCompact_singleton).choose

theorem covers (i : Index) : Covered C.exhaustion (point B) (max (start C) i) :=
  fun _ => C.exhaustion.mono (le_max_left _ _)
    ((C.exhaustion.captures {B.pt} isCompact_singleton).choose_spec (Set.mem_singleton B.pt))

abbrev T := tailFunctor (start C)
abbrev obj := (T C).obj (W.Q.obj (unary P C).diagram)

def arrow {U V : Base B} (u : Over U V) : obj C U ⟶ obj C V :=
  (T C).map (W.Q.map (unaryMap C u))

end Tail

theorem canonical_iso : IsIso ((Tail.T C).map (canonical C w P)) := by
  have := W.Q_inverts _ (insert_weak C w P)
  have k : IsIso ((Tail.T C).map (canonical C w P) ≫
      (Tail.T C).map (W.Q.map (insertDiagram C P))) := by
    rw [← Functor.map_comp,canonical_eq,Tail.T,Tail.restrict_map]
    apply W.Q_inverts
    intro i
    let := C.day.tensor
    let j := max (Tail.start C) i
    have := covered_iso M C.exhaustion (Tail.covers C i)
    change orthWeak (𝟙 (derived.obj (M.obj (part C.exhaustion P j)).E) ⊗ₘ derived.map (M.map (inc C.exhaustion (point B) j)))
    exact @reflectsOrthWeak _ _ _ (by infer_instance)
  exact IsIso.of_isIso_comp_right _ ((Tail.T C).map (W.Q.map (insertDiagram C P)))

theorem composite_iso : IsIso ((Tail.T C).map (composite w P C)) := by
  have h := canonical_iso C w P
  have d : IsIso (C.diagrams P (point B)) := by
    unfold Construction.diagrams Descent.pairing
    infer_instance
  have o := W.Q_inverts _ ((outgoing F C.exhaustion P).weak M C.day
    (fun i => last_iso M F w (part C.exhaustion P i)))
  have incIso : IsIso ((Tail.T C).map (W.Q.map ((incoming F C.exhaustion P).map M))) := by
    rw [Tail.T,Tail.restrict_map]
    apply W.Q_inverts
    intro i
    let j := max (Tail.start C) i
    have hc : IsIso ((evaluate j).map (composite w P C)) := by
      rw [canonical_node]
      change IsIso ((evaluate (max (Tail.start C) i)).map _)
      rw [← Tail.eval]
      exact (evaluate i).map_isIso ((Tail.T C).map (canonical C w P))
    rw [composite,Functor.map_comp] at hc
    have ht := IsIso.of_isIso_comp_left ((evaluate j).map (C.diagrams P (point B)))
      ((evaluate j).map (trace w P C))
    have k : IsIso ((evaluate j).map (W.Q.map ((incoming F C.exhaustion P).map M))) := by
      rw [← trace_eq w P C,Functor.map_comp]
      infer_instance
    rw [evaluate_map] at k
    exact @reflectsOrthWeak _ _ _ k
  have ht : IsIso ((Tail.T C).map (trace w P C)) := by
    rw [← trace_eq w P C,Functor.map_comp] at incIso
    exact IsIso.of_isIso_comp_right _ ((Tail.T C).map (W.Q.map ((outgoing F C.exhaustion P).map M)))
  rw [composite,Functor.map_comp]
  infer_instance

/-- On the cofinal tail, precompose the given product by this automorphism
to obtain the canonical comparison before realizing. -/
def repair : (Tail.T C).obj (input C P (point B)) ≅ (Tail.T C).obj (input C P (point B)) :=
  have := canonical_iso C w P
  have := composite_iso C w P
  asIso ((Tail.T C).map (canonical C w P)) ≪≫ (asIso ((Tail.T C).map (composite w P C))).symm

theorem repair_eq :
    (repair C w P).hom ≫ (Tail.T C).map (composite w P C) =
      (Tail.T C).map (canonical C w P) := by
  have := composite_iso C w P
  rw [repair,Iso.trans_hom,Iso.symm_hom,asIso_hom,asIso_inv,Category.assoc,
    IsIso.inv_hom_id,Category.comp_id]

theorem repair_node (i : Index) :
    (evaluate i).map (repair C w P).hom = 𝟙 _ := by
  have := composite_iso C w P
  apply (cancel_mono ((evaluate i).map ((Tail.T C).map (composite w P C)))).mp
  rw [Category.id_comp,← Functor.map_comp,repair_eq,Tail.eval,Tail.eval,canonical_node]

theorem repair_natural {U V : Base B} (u : Over U V) :
    (Tail.T C).map (act C u (.id (point B))) ≫ (repair C w V).hom =
      (repair C w U).hom ≫ (Tail.T C).map (act C u (.id (point B))) := by
  have := composite_iso C w V
  apply (cancel_mono ((Tail.T C).map (composite w V C))).mp
  unfold act
  rw [Category.assoc,repair_eq,Category.assoc,← Functor.map_comp,canonical_natural,
    ← (Tail.T C).map_comp _ (composite w V C),composite_natural,
    Functor.map_comp,Functor.map_comp,← Category.assoc,repair_eq]

theorem realize_of_repair
    (h : realize.map ((Tail.T C).map (a.iso P (point B)).hom) =
      realize.map (repair C w P).hom) :
    realize.map (right.test (update C a) w P) =
      orthQ.map (total.map (includePoint C P)) := by
  have e : realize.map ((a.iso P (point B)).hom ≫ composite w P C) =
      realize.map (canonical C w P) := by
    apply (Tail.detect C P (Tail.start C) P (point B) _ _).mp
    rw [Functor.map_comp,Functor.map_comp,h,← Functor.map_comp,repair_eq]
  rw [RightCorrection.test,right.test,← Category.assoc,Functor.map_comp,e,
    ← Functor.map_comp,canonical_eq,realize_map]

theorem sufficient (w : M.Invariance)
    (h : ∀ P, realize.map ((Tail.T C).map (a.iso P (point B)).hom) =
      realize.map (repair C w P).hom) :
    ∃ (d : Interchange.Concrete M C.day C.exhaustion C.ordered)
      (g : OrderedSmash.Geometry F M C.exhaustion C.charts C.ordered),
      ∀ P : Base B,
        realize.map (right.test { C with interchange := d, geometry := g } w P) =
          orthQ.map (total.map (includePoint C P)) :=
  ⟨adjusted C a, C.geometry, fun P => realize_of_repair C a w P (h P)⟩

end RightCorrection
end IndexGeometry.TOP05.ThomFunctor.Exterior

end

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightCorrection
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open FilteredTrace OrthogonalSpec ConvolutionSpec Generator
open CategoryTheory.Limits Localization.Construction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/- Tensoring in the localized category of sequences. Replace the varying
first argument functorially before tensoring. On stagewise cofibrant inputs
the projection back to the original pair is a weak equivalence. -/
namespace Action
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits
private def initMap : (Functor.const Sp.{0}).obj (⊥_ Sp.{0}) ⟶ 𝟭 Sp.{0} where
  app _ := initial.to _
  naturality _ _ _ := initialIsInitial.hom_ext _ _

private def fac := (factorData.functorCategory Sp.{0}).factorizationData initMap
def cof : Sp.{0} ⥤ Sp.{0} := fac.Z
def proj : cof ⟶ 𝟭 _ := fac.p

theorem weak (X : Sp.{0}) : orthWeak (proj.app X) :=
  JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
    (restriction.map (proj.app X)).hom ((fac.hp X).2)

theorem preserves {X Y : Sp.{0}} (f : X ⟶ Y) (h : orthWeak f) : orthWeak (cof.map f) := by
  have := orthWeak.Q_inverts f h
  have := orthWeak.Q_inverts _ (weak X)
  have := orthWeak.Q_inverts _ (weak Y)
  refine @reflectsOrthWeak _ _ _ ?_
  have e : IsIso (orthQ.map (cof.map f) ≫ orthQ.map (proj.app Y)) := by
    rw [← Functor.map_comp,proj.naturality,Functor.map_comp,Functor.id_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (orthQ.map (proj.app Y))

variable (D : DayModel)
theorem good (X : Sp.{0}) : letI := D.mc; IsCofibrant (cof.obj X) := by
  let := D.mc
  apply (isCofibrant_iff_of_isInitial (fac.i.app X) initialIsInitial).mpr
  rw [cofibration_iff,D.hc]
  exact fac.hi X

abbrev Good (X : Reedy.Diagram) := ∀ i, letI := D.mc; IsCofibrant (X.obj i)

def pair (X Y : Reedy.Diagram) : Reedy.Diagram :=
  letI := D.tensor
  X.prod' Y ⋙ tensor Sp.{0}

variable {X X' X'' Y Y' Y'' : Reedy.Diagram}
def both (f : X ⟶ X') (g : Y ⟶ Y') : pair D X Y ⟶ pair D X' Y' := by
  letI := D.tensor
  refine {app := fun i => f.app i ⊗ₘ g.app i, naturality := ?_}
  intro i j u
  change (X.map u ⊗ₘ Y.map u) ≫ _ = _ ≫ (X'.map u ⊗ₘ Y'.map u)
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,f.naturality,g.naturality]

theorem comp (f : X ⟶ X') (g : Y ⟶ Y') (k : X' ⟶ X'') (l : Y' ⟶ Y'') :
    both D f g ≫ both D k l = both D (f ≫ k) (g ≫ l) := by
  let := D.tensor
  apply NatTrans.ext
  funext i
  exact tensorHom_comp_tensorHom _ _ _ _

theorem both_weak (f : X ⟶ X') (g : Y ⟶ Y') (hf : W f) (hg : W g)
    (x : Good D X) (x' : Good D X') (y : Good D Y) (y' : Good D Y') :
    W (both D f g) :=
  fun i => @reflectsOrthWeak _ _ _ (invertedTensor D _ _ (hf i) (hg i) ⟨x i,x' i,y i,y' i⟩)

def replaceF (Y : Reedy.Diagram) : Reedy.Diagram ⥤ Reedy.Diagram where
  obj X := pair D (X ⋙ cof) Y
  map f := both D (Functor.whiskerRight f cof) (𝟙 Y)
  map_id X := by
    let := D.tensor
    apply NatTrans.ext
    funext i
    change cof.map (𝟙 (X.obj i)) ⊗ₘ 𝟙 (Y.obj i) = 𝟙 _
    rw [cof.map_id,id_tensorHom_id]
  map_comp f g := by rw [comp,Category.id_comp,Functor.whiskerRight_comp]

def action (y : Good D Y) : W.Localization ⥤ W.Localization :=
  lift (replaceF D Y ⋙ W.Q) (W := W) (fun _ _ f h => W.Q_inverts _
    (both_weak D (Functor.whiskerRight f cof) (𝟙 Y) (fun i => preserves _ (h i))
      (fun _ => Spans.oid _) (fun _ => good D _) (fun _ => good D _) y y))

theorem action_map (y : Good D Y) (f : X ⟶ X') :
    (action D y).map (W.Q.map f) =
      W.Q.map (both D (Functor.whiskerRight f cof) (𝟙 Y)) :=
  Spans.lift_map _ _ f

theorem localized_square {V : Type*} [Category V] (L R : W.Localization ⥤ V)
    (e : ∀ Z : Reedy.Diagram, L.obj (W.Q.obj Z) ⟶ R.obj (W.Q.obj Z))
    (h : ∀ {U V : Reedy.Diagram} (k : U ⟶ V),
      L.map (W.Q.map k) ≫ e V = e U ≫ R.map (W.Q.map k))
    (a : W.Q.obj X ⟶ W.Q.obj X') : L.map a ≫ e X' = e X ≫ R.map a := by
  let t : W.Q ⋙ L ⟶ W.Q ⋙ R := ⟨e, fun _ _ k => h k⟩
  have q := (natTransExtension t).naturality a
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at q
  exact q

def p (X : Reedy.Diagram) : X ⋙ cof ⟶ X := Functor.whiskerLeft X proj

theorem p_nat (f : X ⟶ X') : Functor.whiskerRight f cof ≫ p X' = p X ≫ f := by
  apply NatTrans.ext
  funext i
  exact proj.naturality (f.app i)

def compare (x : Good D X) (y : Good D Y) :
    (action D y).obj (W.Q.obj X) ≅ W.Q.obj (pair D X Y) :=
  have := W.Q_inverts _ (both_weak D (p X) (𝟙 Y) (fun _ => weak _)
    (fun _ => Spans.oid _) (fun _ => good D _) x y y)
  asIso (W.Q.map (both D (p X) (𝟙 Y)))

def onPair (x : Good D X) (y : Good D Y) (a : W.Q.obj X ≅ W.Q.obj X) :
    W.Q.obj (pair D X Y) ≅ W.Q.obj (pair D X Y) :=
  (compare D x y).symm ≪≫ (action D y).mapIso a ≪≫ compare D x y

theorem compare_sq (x : Good D X) (x' : Good D X') (y : Good D Y) (y' : Good D Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (compare D x y).hom ≫ W.Q.map (both D f g) =
    (action D y).map (W.Q.map f) ≫ W.Q.map (both D (𝟙 (X' ⋙ cof)) g) ≫
      (compare D x' y').hom := by
  rw [action_map]
  dsimp only [compare,asIso_hom]
  erw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,comp,comp,comp,
    Category.id_comp,Category.id_comp,p_nat]

theorem exchange (y : Good D Y) (y' : Good D Y') (g : Y ⟶ Y')
    (a : W.Q.obj X ⟶ W.Q.obj X') :
    (action D y).map a ≫ W.Q.map (both D (𝟙 (X' ⋙ cof)) g) =
      W.Q.map (both D (𝟙 (X ⋙ cof)) g) ≫ (action D y').map a := by
  apply localized_square (action D y) (action D y')
    (fun Z => W.Q.map (both D (𝟙 (Z ⋙ cof)) g)) _ a
  intro U V k
  erw [action_map,action_map,← Functor.map_comp,← Functor.map_comp,comp,comp,
    Category.comp_id,Category.id_comp]

theorem onPair_nat (x : Good D X) (x' : Good D X') (y : Good D Y) (y' : Good D Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (a : W.Q.obj X ≅ W.Q.obj X)
    (b : W.Q.obj X' ≅ W.Q.obj X') (h : W.Q.map f ≫ b.hom = a.hom ≫ W.Q.map f) :
    W.Q.map (both D f g) ≫ (onPair D x' y' b).hom =
      (onPair D x y a).hom ≫ W.Q.map (both D f g) := by
  apply (cancel_epi (compare D x y).hom).mp
  dsimp only [onPair,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  rw [← Category.assoc,compare_sq D x x' y y',Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc _ ((action D y').map b.hom),← exchange D y y',Category.assoc _ (W.Q.map _),
    ← Category.assoc,← Functor.map_comp,h,Functor.map_comp,Category.assoc,
    Category.assoc (compare D x y).inv, Iso.hom_inv_id_assoc,Category.assoc,compare_sq D x x' y y']


def atStage (y : Good D Y) (i : Index) : SH ⥤ SH := by
  letI := D.tensor
  refine lift (cof ⋙ tensorRight (Y.obj i) ⋙ orthQ) (W := orthWeak) ?_
  intro U V f hf
  change IsIso (orthQ.map (cof.map f ▷ Y.obj i))
  rw [← tensorHom_id]
  exact invertedTensor D _ _ (preserves f hf) (Spans.oid _) ⟨good D _,good D _,y i,y i⟩

theorem eval_action (y : Good D Y) (i : Index) (a : W.Q.obj X ⟶ W.Q.obj X') :
    (evaluate i).map ((action D y).map a) = (atStage D y i).map ((evaluate i).map a) := by
  let := D.tensor
  have h := localized_square (action D y ⋙ evaluate i) (evaluate i ⋙ atStage D y i)
    (fun _ => 𝟙 _) (by
      intro U V k
      simp only [Functor.comp_map,Category.comp_id,Category.id_comp,action_map,evaluate_map]
      unfold atStage
      erw [Spans.lift_map]
      change orthQ.map (cof.map (k.app i) ⊗ₘ 𝟙 (Y.obj i)) =
        orthQ.map (cof.map (k.app i) ▷ Y.obj i)
      rw [tensorHom_id]) a
  rw [Category.id_comp,Category.comp_id] at h
  exact h

theorem onPair_node (x : Good D X) (y : Good D Y) (a : W.Q.obj X ≅ W.Q.obj X)
    (i : Index) (h : (evaluate i).map a.hom = 𝟙 _) :
    (evaluate i).map (onPair D x y a).hom = 𝟙 _ := by
  dsimp only [onPair,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  erw [Functor.map_comp,Functor.map_comp,eval_action,h,CategoryTheory.Functor.map_id,
    Category.id_comp,← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id]


variable {Z : Sp.{0}} (s : letI := D.tensor; 𝟙_ Sp.{0} ⟶ Z)

def attach (X : Reedy.Diagram) : X ⟶ pair D X ((Functor.const Index).obj Z) := by
  letI := D.tensor
  refine {app := fun i => (ρ_ (X.obj i)).inv ≫ (𝟙 _ ⊗ₘ s), naturality := ?_}
  intro i j k
  change X.map k ≫ _ = _ ≫ (X.map k ⊗ₘ 𝟙 Z)
  rw [rightUnitor_inv_naturality_assoc,Category.assoc,← tensorHom_id,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp

theorem attach_nat (k : X ⟶ X') :
    k ≫ attach D s X' = attach D s X ≫ both D k (𝟙 _) := by
  let := D.tensor
  apply NatTrans.ext
  funext i
  change k.app i ≫ (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ s) =
    ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ s)) ≫ (k.app i ⊗ₘ 𝟙 Z)
  rw [rightUnitor_inv_naturality_assoc,Category.assoc,← tensorHom_id,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  simp

def liftAttach (X : Reedy.Diagram) (z : Good D ((Functor.const Index).obj Z)) :
    W.Q.obj X ⟶ (action D z).obj (W.Q.obj X) :=
  have := W.Q_inverts (p X) (fun _ => weak _)
  inv (W.Q.map (p X)) ≫ W.Q.map (attach D s (X ⋙ cof))

theorem liftAttach_nat (z : Good D ((Functor.const Index).obj Z))
    (a : W.Q.obj X ⟶ W.Q.obj X') :
    a ≫ liftAttach D s X' z = liftAttach D s X z ≫ (action D z).map a := by
  apply localized_square (𝟭 _) (action D z) (fun U => liftAttach D s U z) _ a
  intro U V k
  have := W.Q_inverts (p U) (fun _ => weak _)
  have := W.Q_inverts (p V) (fun _ => weak _)
  apply (cancel_epi (W.Q.map (p U))).mp
  rw [Functor.id_map,liftAttach,liftAttach,action_map,← Category.assoc,← Functor.map_comp,
    ← p_nat,Functor.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc,
    IsIso.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp,attach_nat]


theorem liftAttach_compare (x : Good D X) (z : Good D ((Functor.const Index).obj Z)) :
    liftAttach D s X z ≫ (compare D x z).hom = W.Q.map (attach D s X) := by
  have := W.Q_inverts (p X) (fun _ => weak _)
  dsimp only [liftAttach,compare,asIso_hom]
  rw [Category.assoc,← Functor.map_comp,← attach_nat,Functor.map_comp,IsIso.inv_hom_id_assoc]

theorem onPair_attach (x : Good D X) (z : Good D ((Functor.const Index).obj Z))
    (a : W.Q.obj X ≅ W.Q.obj X) :
    a.hom ≫ W.Q.map (attach D s X) =
      W.Q.map (attach D s X) ≫ (onPair D x z a).hom := by
  rw [← liftAttach_compare D s x z,← Category.assoc,liftAttach_nat]
  dsimp only [onPair,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]

end Action

open IndexGeometry.TOP05.ThomFunctor.Exterior.RightCorrection.Action
variable {B : BU} {F : BottSystem B} {M : Realization B} (C : Construction F M)
abbrev single (P : Base B) := (unary P C).diagram
theorem singleGood (P : Base B) : Good C.day (single C P) :=
  fun i => (resolved M C.day (part C.exhaustion P i)).cof

structure UnaryCorrection where
  iso : ∀ P, W.Q.obj (single C P) ≅ W.Q.obj (single C P)
  natural : ∀ {P U} (u : Over P U), W.Q.map (unaryMap C u) ≫ (iso U).hom =
    (iso P).hom ≫ W.Q.map (unaryMap C u)
  node : ∀ P i, (evaluate i).map (iso P).hom = 𝟙 _

variable (a : UnaryCorrection C)

/-- Tensor the unary automorphism with the unchanged second factor. -/
def extend : Correction C where
  iso P Q := onPair C.day (singleGood C P) (singleGood C Q) (a.iso P)
  natural {P Q S U} u v :=
    onPair_nat C.day (singleGood C P) (singleGood C S) (singleGood C Q) (singleGood C U)
      (unaryMap C u) (unaryMap C v) (a.iso P) (a.iso S) (a.natural u)
  node P Q i := onPair_node C.day (singleGood C P) (singleGood C Q) (a.iso P) i (a.node P i)

abbrev ptDiagram := (Functor.const Index).obj (resolved M C.day (point B)).C
theorem ptGood : Good C.day (ptDiagram C) := fun _ => (resolved M C.day (point B)).cof
def ptMap : single C (point B) ⟶ ptDiagram C := (unary (point B) C).cone.ι

variable (P : Base B)
def changeFull : Action.pair C.day (single C P) (ptDiagram C) ≅ right.full C P := by
  let := C.day.tensor
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro i j k
  change ((single C P).map k ⊗ₘ 𝟙 (resolved M C.day (point B)).C) ≫ 𝟙 _ =
    𝟙 _ ≫ ((single C P).map k ▷ (resolved M C.day (point B)).C)
  rw [tensorHom_id,Category.comp_id,Category.id_comp]

theorem attach_eq :
    attach C.day (FilteredTrace.sphere C) (single C P) ≫ (changeFull C P).hom = right.insertDiagram C P := by
  apply NatTrans.ext
  funext i
  exact Category.comp_id _

theorem point_eq :
    both C.day (𝟙 (single C P)) (ptMap C) ≫ (changeFull C P).hom = right.includePoint C P := by
  apply NatTrans.ext
  funext i
  exact Category.comp_id _


theorem canonical_extend (w : M.Invariance) :
    (extend C a |>.iso P (point B)).hom ≫ right.canonical C w P =
      right.canonical C w P ≫ (a.iso P).hom := by
  have := W.Q_inverts _ (right.insert_weak C w P)
  have h : W.Q.map (𝟙 (single C P)) ≫ (a.iso P).hom =
      (a.iso P).hom ≫ W.Q.map (𝟙 (single C P)) := by
    rw [W.Q.map_id,Category.id_comp,Category.comp_id]
  have sq := onPair_nat C.day (singleGood C P) (singleGood C P)
    (singleGood C (point B)) (ptGood C) (𝟙 _) (ptMap C) (a.iso P) (a.iso P) h
  have ins := onPair_attach C.day (FilteredTrace.sphere C) (singleGood C P) (ptGood C) (a.iso P)
  have rel : right.canonical C w P ≫ W.Q.map (attach C.day (FilteredTrace.sphere C) (single C P)) =
      W.Q.map (both C.day (𝟙 (single C P)) (ptMap C)) := by
    apply (cancel_mono (W.Q.map (changeFull C P).hom)).mp
    rw [Category.assoc,← Functor.map_comp,attach_eq,right.canonical_eq,← Functor.map_comp,point_eq]
  apply (cancel_mono (W.Q.map (right.insertDiagram C P))).mp
  rw [← attach_eq,Functor.map_comp,← Category.assoc,← Category.assoc,cancel_mono]
  rw [Category.assoc,rel,Category.assoc,ins,← Category.assoc _ (W.Q.map _),rel]
  exact sq.symm

def unaryRepair (w : M.Invariance) : Tail.obj C P ≅ Tail.obj C P :=
  have := canonical_iso C w P
  have := composite_iso C w P
  (asIso ((Tail.T C).map (right.composite w P C))).symm ≪≫
    asIso ((Tail.T C).map (right.canonical C w P))

theorem unaryRepair_eq (w : M.Invariance) :
    (Tail.T C).map (right.canonical C w P) ≫ (unaryRepair C P w).hom =
      (repair C w P).hom ≫ (Tail.T C).map (right.canonical C w P) := by
  dsimp only [unaryRepair,repair,Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom]
  rw [Category.assoc]

theorem restrict_extend (w : M.Invariance)
    (h : realize.map ((Tail.T C).map (a.iso P).hom) = realize.map (unaryRepair C P w).hom) :
    realize.map ((Tail.T C).map ((extend C a).iso P (point B)).hom) =
      realize.map (repair C w P).hom := by
  have := canonical_iso C w P
  apply (cancel_mono (realize.map ((Tail.T C).map (right.canonical C w P)))).mp
  rw [← realize.map_comp,← Functor.map_comp,canonical_extend,Functor.map_comp,
    realize.map_comp,h,← realize.map_comp,unaryRepair_eq,realize.map_comp]

theorem of_unary (w : M.Invariance)
    (h : ∀ P, realize.map ((Tail.T C).map (a.iso P).hom) = realize.map (unaryRepair C P w).hom) :
    ∃ (d : Interchange.Concrete M C.day C.exhaustion C.ordered)
      (g : OrderedSmash.Geometry F M C.exhaustion C.charts C.ordered),
      ∀ P : Base B,
        realize.map (right.test { C with interchange := d, geometry := g } w P) =
          orthQ.map (total.map (right.includePoint C P)) :=
  sufficient C (extend C a) w (fun P => restrict_extend C a P w (h P))


namespace Bridge
open scoped unitInterval
open JointTopology.Bundles.Grass

/-- A point present as soon as any part of the exhaustion is nonempty. -/
theorem early : ∃ z : B.Space, ∀ i, (C.exhaustion.sets i).Nonempty → z ∈ C.exhaustion.sets i := by
  classical
  have e : ∃ n : ℕ, (C.exhaustion.sets ⟨n⟩).Nonempty := by
    obtain ⟨i,hi⟩ := C.exhaustion.captures {B.pt} isCompact_singleton
    exact ⟨i.down,B.pt,hi (Set.mem_singleton _)⟩
  obtain ⟨z,hz⟩ := Nat.find_spec e
  exact ⟨z,fun i h => C.exhaustion.mono (show (⟨Nat.find e⟩ : Index) ≤ i from
    Nat.find_min' e (m := i.down) h) hz⟩

def z := (early C).choose
abbrev Z : Base B := ⟨Unit,.const _ (z C)⟩
def path : Path (z C) B.pt := by
  let : SimplyConnectedSpace B.Space := Grassmann.connected.2.2 _ B.stages
  exact PathConnectedSpace.somePath _ _
abbrev A : Base B := ⟨I × Unit,⟨fun x => path C x.1,(path C).continuous.comp continuous_fst⟩⟩
def start : Over (Z C) (A C) := ⟨sectionAt _ 0,fun _ => (path C).source⟩
def finish : Over (point B) (A C) := ⟨sectionAt _ 1,fun _ => (path C).target⟩

variable {U V Q R : Base B}
abbrev S (P Q : Base B) := (source C.day M C.closed (tower C.exhaustion P) (constant Q)).diagram
abbrev T (P Q : Base B) := (targetTower F M (tower C.exhaustion P) (constant Q)).diagram

def tensMap (u : Over U V) (v : Over Q R) :
    letI := C.day.tensor
    (resolved M C.day U).C ⊗ (resolved M C.day Q).C ⟶
      (resolved M C.day V).C ⊗ (resolved M C.day R).C :=
  letI := C.day.tensor
  derived.map (M.map u) ⊗ₘ derived.map (M.map v)

theorem tensSquare {U₁ U₂ U₃ U₄ V₁ V₂ V₃ V₄ : Base B}
    (a : Over U₁ U₂) (b : Over V₁ V₂) (c : Over U₂ U₄) (d : Over V₂ V₄)
    (e : Over U₁ U₃) (f : Over V₁ V₃) (g : Over U₃ U₄) (h : Over V₃ V₄)
    (h₁ : ∀ x, c.g (a.g x) = g.g (e.g x)) (h₂ : ∀ x, d.g (b.g x) = h.g (f.g x)) :
    tensMap C a b ≫ tensMap C c d = tensMap C e f ≫ tensMap C g h := by
  let := C.day.tensor
  unfold tensMap
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,mapSquare M a c e g h₁,
    mapSquare M b d f h h₂]

def si (v : Over Q R) : (UnitCocone.inputs C P Q).diagram ⟶ S C P R where
  app i := tensMap C (.id _) ((inc C.exhaustion Q i).thenMap v)
  naturality i j k := tensSquare C (grow C.exhaustion P (leOfHom k))
    (grow C.exhaustion Q (leOfHom k)) (.id _) ((inc C.exhaustion Q j).thenMap v)
    (.id _) ((inc C.exhaustion Q i).thenMap v) (grow C.exhaustion P (leOfHom k))
    (.id _) (fun _ => rfl) (fun _ => rfl)

def ti (v : Over Q R) : (dst F M C.exhaustion P Q).diagram ⟶ T C P R :=
  (Lift.mk (X := (tower C.exhaustion P).product F (tower C.exhaustion Q))
    (Y := (tower C.exhaustion P).product F (constant R)) (u := boxMap F (.id _) v)
    (fun i => boxMap F (.id _) ((inc C.exhaustion Q i).thenMap v)) (fun _ _ => rfl)).map M

def sm (u : Over U V) (v : Over Q R) : S C U Q ⟶ S C V R where
  app i := tensMap C (Filtration.push C.exhaustion u i) v
  naturality i j k := tensSquare C (grow C.exhaustion U (leOfHom k)) (.id Q)
    (Filtration.push C.exhaustion u j) v (Filtration.push C.exhaustion u i) v
    (grow C.exhaustion V (leOfHom k)) (.id R) (fun _ => rfl) (fun _ => rfl)

def tm (u : Over U V) (v : Over Q R) : T C U Q ⟶ T C V R :=
  (Lift.mk (X := (tower C.exhaustion U).product F (constant Q))
    (Y := (tower C.exhaustion V).product F (constant R)) (u := boxMap F u v)
    (fun i => boxMap F (Filtration.push C.exhaustion u i) v) (fun _ _ => rfl)).map M


theorem weak_pair (u : Over U V) (v : Over Q R) :
    orthWeak (tensMap C u v) ↔ orthWeak (derived.map (M.map (boxMap F u v))) := by
  let := C.day.tensor
  have h : orthQ.map (tensMap C u v) ≫ (C.product V R).hom =
    (C.product U Q).hom ≫ orthQ.map (derived.map (M.map (boxMap F u v))) :=
      C.product_natural u v
  constructor
  · intro e
    have := orthWeak.Q_inverts _ e
    refine @reflectsOrthWeak _ _ _ ?_
    refine @IsIso.of_isIso_comp_left _ _ _ _ _ (C.product U Q).hom _ _ ?_
    rw [← h]
    infer_instance
  · intro e
    have := orthWeak.Q_inverts _ e
    refine @reflectsOrthWeak _ _ _ ?_
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (C.product V R).hom _ ?_
    rw [h]
    infer_instance

theorem tensor_eq (U : Base B) (v : Over Q R) (h : IsIso (M.arrow v)) :
    orthWeak (tensMap C (.id U) v) := by
  let := C.day.tensor
  have e : IsIso (orthQ.map (derived.map (M.map v)) ≫ (resolved M C.day R).iso.hom) := by
    rw [resolvedNatural]; infer_instance
  have := IsIso.of_isIso_comp_right (orthQ.map (derived.map (M.map v))) (resolved M C.day R).iso.hom
  unfold tensMap
  rw [M.identity,derived.map_id]
  exact @reflectsOrthWeak _ _ _ (invertedTensor C.day _ _ (Spans.oid _)
    (reflectsOrthWeak _) ⟨(resolved M C.day U).cof,(resolved M C.day U).cof,
      (resolved M C.day Q).cof,(resolved M C.day R).cof⟩)

theorem early_weak (w : M.Invariance) (i : Index) :
    orthWeak (tensMap C (.id (part C.exhaustion P i))
      ((inc C.exhaustion (Z C) i).thenMap (start C))) := by
  by_cases h : (C.exhaustion.sets i).Nonempty
  · apply tensor_eq
    have : IsIso (M.arrow (inc C.exhaustion (Z C) i)) := by
      let u := sectionAtStage C.exhaustion (P := Z C) (i := i) (fun _ => (early C).choose_spec i h)
      exact ⟨M.arrow u,by
        rw [← arrowThen,show (inc C.exhaustion (Z C) i).thenMap u = .id _ from
          overExt (fun _ => Subtype.ext rfl),Realization.arrow,M.identity,L.map_id];rfl,by
        rw [← arrowThen,show u.thenMap (inc C.exhaustion (Z C) i) = .id _ from
          overExt (fun _ => rfl),Realization.arrow,M.identity,L.map_id];rfl⟩
    have : IsIso (M.arrow (start C)) := w _ (sectionWeak Unit 0)
    rw [arrowThen]; infer_instance
  · rw [weak_pair]
    let U := part C.exhaustion P i
    let V := part C.exhaustion (Z C) i
    let k := boxMap F (.id U) ((inc C.exhaustion (Z C) i).thenMap (start C))
    let e : IsEmpty U.X := ⟨fun x => h ⟨_,x.property⟩⟩
    let l : Over (box F U (A C)) (box F U V) :=
      ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,fun x => isEmptyElim x.1⟩
    have : IsIso (derived.map (M.map k)) :=
      ⟨derived.map (M.map l),retraction M _ _ (fun x => isEmptyElim x.1),
        retraction M _ _ (fun x => isEmptyElim x.1)⟩
    exact @reflectsOrthWeak _ _ _ (orthQ.map_isIso (derived.map (M.map k)))

theorem si_weak (w : M.Invariance) : W (si C P (start C)) := fun i => early_weak C P w i
theorem ti_weak (w : M.Invariance) : W (ti C P (start C)) :=
  fun i => (weak_pair C _ _).mp (early_weak C P w i)

theorem sm_weak (w : M.Invariance) : W (sm C (.id P) (finish C)) := by
  intro i
  change orthWeak (tensMap C (Filtration.push C.exhaustion (.id P) i) (finish C))
  rw [show Filtration.push C.exhaustion (.id P) i = .id _ from overExt (fun _ => rfl)]
  exact tensor_eq C _ _ (w _ (sectionWeak Unit 1))
theorem tm_weak (w : M.Invariance) : W (tm C (.id P) (finish C)) :=
  fun i => (weak_pair C (Filtration.push C.exhaustion (.id P) i) (finish C)).mp (sm_weak C P w i)


abbrev d (P Q : Base B) := C.diagrams P Q
abbrev dstAct (u : Over U V) (v : Over Q R) := W.Q.map (targetMap F M C.exhaustion u v)
theorem d_nat (u : Over U V) (v : Over Q R) :
    act C u v ≫ d C V R = d C U Q ≫ dstAct C u v :=
  Descent.natural C.interchange C.geometry C.closed C.rectification u v

theorem si_comp (v : Over Q R) :
    act C (.id P) v ≫ W.Q.map (si C P (.id R)) = W.Q.map (si C P v) := by
  unfold act
  rw [← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  have e := tensSquare C (Filtration.push E (.id P) i) (Filtration.push E v i)
    (.id _) ((inc E R i).thenMap (.id R)) (.id _) ((inc E Q i).thenMap v)
    (.id _) (.id _) (fun _ => rfl) (fun _ => rfl)
  have t : tensMap C (.id (part E P i)) (.id R) = 𝟙 _ := by
    let := C.day.tensor
    unfold tensMap
    rw [M.identity,M.identity,derived.map_id,derived.map_id]
    exact id_tensorHom_id _ _
  rw [t,Category.comp_id] at e
  exact e

theorem ti_comp (v : Over Q R) :
    dstAct C (.id P) v ≫ W.Q.map (ti C P (.id R)) = W.Q.map (ti C P v) := by
  unfold dstAct
  rw [← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  change derived.map (M.map (boxMap F (Filtration.push E (.id P) i) (Filtration.push E v i))) ≫
    derived.map (M.map (boxMap F (.id _) ((inc E R i).thenMap (.id R)))) =
    derived.map (M.map (boxMap F (.id _) ((inc E Q i).thenMap v)))
  rw [← Functor.map_comp,← M.compose]
  exact congrArg (fun f => derived.map (M.map f)) (overExt (fun _ => rfl))

theorem si_real (Q : Base B) :
    IsIso (realize.map (W.Q.map (si C P (.id Q)))) := by
  let X := UnitCocone.inputs C P Q
  let Y := source C.day M C.closed (tower C.exhaustion P) (constant Q)
  apply Tail.advance_iso X Y _ (Iso.refl _)
  intro i
  erw [Iso.refl_hom,Category.comp_id]
  let E := C.exhaustion
  let := C.day.tensor
  change (derived.map (M.map (inc E P i)) ⊗ₘ derived.map (M.map (inc E Q i))) =
    tensMap C (.id _) ((inc E Q i).thenMap (.id Q)) ≫ tensMap C (inc E P i) (.id Q)
  unfold tensMap
  rw [tensorHom_comp_tensorHom,← Functor.map_comp,← Functor.map_comp,← M.compose,← M.compose]
  rfl


theorem si_nat (u : Over U V) (v : Over Q R) :
    act C u (.id Q) ≫ W.Q.map (si C V v) =
    W.Q.map (si C U v) ≫ W.Q.map (sm C u (.id R)) := by
  unfold act
  rw [← Functor.map_comp,← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  exact tensSquare C (Filtration.push E u i) (Filtration.push E (.id Q) i)
    (.id _) ((inc E Q i).thenMap v) (.id _) ((inc E Q i).thenMap v)
    (Filtration.push E u i) (.id _) (fun _ => rfl) (fun _ => rfl)

theorem ti_nat (u : Over U V) (v : Over Q R) :
    dstAct C u (.id Q) ≫ W.Q.map (ti C V v) =
    W.Q.map (ti C U v) ≫ W.Q.map (tm C u (.id R)) := by
  unfold dstAct
  rw [← Functor.map_comp,← Functor.map_comp]
  apply congrArg W.Q.map
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  exact mapSquare M (boxMap F (Filtration.push E u i) (Filtration.push E (.id Q) i))
    (boxMap F (.id _) ((inc E Q i).thenMap v)) (boxMap F (.id _) ((inc E Q i).thenMap v))
    (boxMap F (Filtration.push E u i) (.id _)) (fun _ => rfl)

theorem d_iso (Q : Base B) : IsIso (d C P Q) := by
  unfold d Construction.diagrams Descent.pairing
  infer_instance

variable (w : M.Invariance)
/-- Both endpoint comparisons use the same full path in the second slot.
At its starting point both inclusions are equivalences at every stage,
even when the first base is empty. -/
def through : W.Q.obj (S C P (A C)) ≅ W.Q.obj (T C P (A C)) :=
  have := W.Q_inverts _ (si_weak C P w)
  have := W.Q_inverts _ (ti_weak C P w)
  have := d_iso C P (Z C)
  (asIso (W.Q.map (si C P (start C)))).symm ≪≫ asIso (d C P (Z C)) ≪≫
    asIso (W.Q.map (ti C P (start C)))

theorem through_eq : W.Q.map (si C P (start C)) ≫ (through C P w).hom =
    d C P (Z C) ≫ W.Q.map (ti C P (start C)) := by
  have := W.Q_inverts _ (si_weak C P w)
  dsimp only [through,Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom]
  rw [IsIso.hom_inv_id_assoc]

theorem through_nat (u : Over U V) :
    W.Q.map (sm C u (.id (A C))) ≫ (through C V w).hom =
      (through C U w).hom ≫ W.Q.map (tm C u (.id (A C))) := by
  have := W.Q_inverts _ (si_weak C U w)
  apply (cancel_epi (W.Q.map (si C U (start C)))).mp
  rw [← Category.assoc,← si_nat,Category.assoc,through_eq,← Category.assoc,d_nat,
    Category.assoc,ti_nat,← Category.assoc _ (through C U w).hom,through_eq,Category.assoc]

/-- After realization the comparison agrees with the original pairing for
every map into the path. Cancellation uses the augmented source tower,
without any faithfulness assumption on evaluation. -/
theorem through_real {Q : Base B} (v : Over Q (A C)) :
    realize.map (W.Q.map (si C P v) ≫ (through C P w).hom) =
      realize.map (d C P Q ≫ W.Q.map (ti C P v)) := by
  have := si_real C P (A C)
  have := W.Q_inverts _ (si_weak C P w)
  have e : IsIso (realize.map (act C (.id P) (start C))) := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (realize.map (W.Q.map (si C P (.id (A C))))) _ ?_
    rw [← Functor.map_comp,si_comp]; infer_instance
  have k : realize.map (W.Q.map (si C P (.id (A C))) ≫ (through C P w).hom) =
      realize.map (d C P (A C) ≫ W.Q.map (ti C P (.id (A C)))) := by
    apply (cancel_epi (realize.map (act C (.id P) (start C)))).mp
    rw [← Functor.map_comp,← Functor.map_comp,← Category.assoc,si_comp,through_eq,
      ← Category.assoc,d_nat,Category.assoc,ti_comp]
  rw [← si_comp,Category.assoc,realize.map_comp,k,← realize.map_comp,← Category.assoc,
    d_nat,Category.assoc,ti_comp]

end Bridge
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightCorrection
end

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightCorrection.Bridge
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open FilteredTrace OrthogonalSpec ConvolutionSpec Generator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} {F : BottSystem B} {M : Realization B} (C : Construction F M)
  (P : Base B) (w : M.Invariance) {U V Q R : Base B}

def sFront : right.full C P ≅ S C P (point B) := by
  let := C.day.tensor
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro i j k
  change ((single C P).map k ▷ (resolved M C.day (point B)).C) ≫ 𝟙 _ =
    𝟙 _ ≫ ((single C P).map k ⊗ₘ derived.map (M.map (.id (point B))))
  erw [M.identity,derived.map_id,tensorHom_id,Category.id_comp,Category.comp_id]
  rfl

theorem sFront_nat (u : Over U V) :
    right.fullMap C u ≫ (sFront C V).hom = (sFront C U).hom ≫ sm C u (.id (point B)) := by
  let := C.day.tensor
  apply NatTrans.ext
  funext i
  change (derived.map (M.map (Filtration.push C.exhaustion u i)) ▷ (resolved M C.day (point B)).C) ≫
    𝟙 _ = 𝟙 _ ≫ tensMap C (Filtration.push C.exhaustion u i) (.id (point B))
  unfold tensMap
  erw [M.identity,derived.map_id,tensorHom_id,Category.id_comp,Category.comp_id]

theorem sFront_eq :
    right.includePoint C P ≫ (sFront C P).hom ≫ sm C (.id P) (finish C) =
      si C P (finish C) := by
  let := C.day.tensor
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  change (𝟙 (derived.obj (M.obj (part E P i)).E) ⊗ₘ derived.map (M.map (inc E (point B) i))) ≫
    𝟙 _ ≫ tensMap C (Filtration.push E (.id P) i) (finish C) =
      tensMap C (.id _) ((inc E (point B) i).thenMap (finish C))
  rw [show Filtration.push E (.id P) i = .id _ from overExt (fun _ => rfl)]
  unfold tensMap
  erw [Category.id_comp,tensorHom_comp_tensorHom,Category.id_comp,← Functor.map_comp,← M.compose]

def tFront : Lift ((tower C.exhaustion P).product F (constant (point B)))
    (right.paths F C.exhaustion P) (rightStart F P) where
  app i := rightStart F (part C.exhaustion P i)
  comm _ _ := rfl

theorem tFront_nat (u : Over U V) :
    tm C u (.id (point B)) ≫ (tFront C V).map M =
      (tFront C U).map M ≫ (right.pathLift C u).map M := by
  apply NatTrans.ext
  funext i
  exact mapSquare M (boxMap F (Filtration.push C.exhaustion u i) (.id (point B)))
    (rightStart F _) (rightStart F _) (right.liftPath F (Filtration.push C.exhaustion u i))
    (fun _ => rfl)

theorem tFront_eq :
    ti C P (.id (point B)) ≫ (tFront C P).map M = (right.incoming F C.exhaustion P).map M := by
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  change derived.map (M.map (boxMap F (.id _) ((inc E (point B) i).thenMap (.id _)))) ≫
    derived.map (M.map (rightStart F (part E P i))) = _
  rw [← Functor.map_comp,← M.compose]
  rfl

theorem ti_finish :
    ti C P (.id (point B)) ≫ tm C (.id P) (finish C) = ti C P (finish C) := by
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  change derived.map (M.map (boxMap F (.id _) ((inc E (point B) i).thenMap (.id _)))) ≫
    derived.map (M.map (boxMap F (Filtration.push E (.id P) i) (finish C))) =
      derived.map (M.map (boxMap F (.id _) ((inc E (point B) i).thenMap (finish C))))
  rw [← Functor.map_comp,← M.compose]
  exact congrArg (fun f => derived.map (M.map f)) (overExt (fun _ => rfl))

theorem sm_nat (u : Over U V) :
    sm C u (.id (point B)) ≫ sm C (.id V) (finish C) =
      sm C (.id U) (finish C) ≫ sm C u (.id (A C)) := by
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  exact tensSquare C (Filtration.push E u i) (.id _) (Filtration.push E (.id V) i) (finish C)
    (Filtration.push E (.id U) i) (finish C) (Filtration.push E u i) (.id _)
    (fun _ => rfl) (fun _ => rfl)

theorem tm_nat (u : Over U V) :
    tm C u (.id (point B)) ≫ tm C (.id V) (finish C) =
      tm C (.id U) (finish C) ≫ tm C u (.id (A C)) := by
  apply NatTrans.ext
  funext i
  let E := C.exhaustion
  exact mapSquare M (boxMap F (Filtration.push E u i) (.id _))
    (boxMap F (Filtration.push E (.id V) i) (finish C))
    (boxMap F (Filtration.push E (.id U) i) (finish C))
    (boxMap F (Filtration.push E u i) (.id _)) (fun _ => rfl)


def sLink : W.Q.obj (single C P) ≅ W.Q.obj (S C P (A C)) :=
  have := W.Q_inverts _ (right.insert_weak C w P)
  have := W.Q_inverts _ (sm_weak C P w)
  asIso (W.Q.map (right.insertDiagram C P)) ≪≫ W.Q.mapIso (sFront C P) ≪≫
    asIso (W.Q.map (sm C (.id P) (finish C)))

@[reassoc] theorem sLink_nat (u : Over U V) :
    W.Q.map (unaryMap C u) ≫ (sLink C V w).hom =
      (sLink C U w).hom ≫ W.Q.map (sm C u (.id (A C))) := by
  dsimp only [sLink,Iso.trans_hom,asIso_hom,Functor.mapIso_hom]
  simp only [← W.Q.map_comp]
  rw [← Category.assoc,right.insert_square,Category.assoc,← Category.assoc _ (sFront C V).hom,
    sFront_nat,Category.assoc,sm_nat,Category.assoc,Category.assoc]

theorem sLink_eq :
    right.canonical C w P ≫ (sLink C P w).hom = W.Q.map (si C P (finish C)) := by
  dsimp only [sLink,Iso.trans_hom,asIso_hom,Functor.mapIso_hom]
  rw [← Category.assoc,right.canonical_eq,← W.Q.map_comp,← W.Q.map_comp,sFront_eq]

include w in
theorem tFront_iso : IsIso (W.Q.map ((tFront C P).map M)) :=
  W.Q_inverts _ ((tFront C P).weak M C.day (fun _i => w _ (sectionWeak _ 0)))

def tLink : W.Q.obj (single C P) ≅ W.Q.obj (T C P (A C)) :=
  have := W.Q_inverts _ ((right.outgoing F C.exhaustion P).weak M C.day
    (fun i => right.last_iso M F w (part C.exhaustion P i)))
  have := tFront_iso C P w
  have := W.Q_inverts _ (tm_weak C P w)
  asIso (W.Q.map ((right.outgoing F C.exhaustion P).map M)) ≪≫
    (asIso (W.Q.map ((tFront C P).map M))).symm ≪≫
      asIso (W.Q.map (tm C (.id P) (finish C)))

theorem tLink_eq :
    right.trace w P C ≫ (tLink C P w).hom = W.Q.map (ti C P (finish C)) := by
  have := tFront_iso C P w
  dsimp only [tLink,Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom]
  rw [← Category.assoc,right.trace_eq,← tFront_eq,W.Q.map_comp,Category.assoc,
    IsIso.hom_inv_id_assoc,← W.Q.map_comp,ti_finish]

theorem tLink_nat (u : Over U V) :
    W.Q.map (unaryMap C u) ≫ (tLink C V w).hom =
      (tLink C U w).hom ≫ W.Q.map (tm C u (.id (A C))) := by
  have := tFront_iso C U w
  have := tFront_iso C V w
  have e : W.Q.map ((right.pathLift C u).map M) ≫ inv (W.Q.map ((tFront C V).map M)) =
      inv (W.Q.map ((tFront C U).map M)) ≫ W.Q.map (tm C u (.id (point B))) := by
    apply (cancel_epi (W.Q.map ((tFront C U).map M))).mp
    rw [IsIso.hom_inv_id_assoc,← Category.assoc,← W.Q.map_comp,← tFront_nat,W.Q.map_comp,
      Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  dsimp only [tLink,Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom]
  rw [← Category.assoc,← W.Q.map_comp,right.outgoing_natural,W.Q.map_comp,Category.assoc,
    ← Category.assoc _ (inv _),e,Category.assoc,← W.Q.map_comp,tm_nat,W.Q.map_comp,
    Category.assoc,Category.assoc]


/-- Transport the inverse discrepancy to the entire unary filtration. -/
def autoIso : W.Q.obj (single C P) ≅ W.Q.obj (single C P) :=
  tLink C P w ≪≫ (through C P w).symm ≪≫ (sLink C P w).symm

theorem auto_nat (u : Over U V) :
    W.Q.map (unaryMap C u) ≫ (autoIso C V w).hom =
      (autoIso C U w).hom ≫ W.Q.map (unaryMap C u) := by
  apply (cancel_mono (sLink C V w).hom).mp
  have eq (X : Base B) :
      (autoIso C X w).hom ≫ (sLink C X w).hom ≫ (through C X w).hom =
        (tLink C X w).hom := by
    simp [autoIso]
  apply (cancel_mono (through C V w).hom).mp
  simp only [Category.assoc]
  rw [eq,tLink_nat,sLink_nat_assoc,through_nat]
  rw [← Category.assoc _ (through C U w).hom,← Category.assoc,eq]

theorem auto_real :
    realize.map (right.composite w P C ≫ (autoIso C P w).hom) =
      realize.map (right.canonical C w P) := by
  have e := through_real C P w (finish C)
  rw [← sLink_eq C P w,← tLink_eq C P w,Category.assoc,← Category.assoc] at e
  apply (cancel_mono (realize.map ((sLink C P w).hom ≫ (through C P w).hom))).mp
  rw [← Functor.map_comp,← Functor.map_comp,Category.assoc]
  simp only [autoIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id,right.composite]
  simpa only [Category.assoc,d] using e.symm

theorem auto_tail :
    realize.map ((Tail.T C).map (autoIso C P w).hom) = realize.map (unaryRepair C P w).hom := by
  have := composite_iso C w P
  have e := (Tail.detect C P (Tail.start C) P (point B) _ _).mpr (auto_real C P w)
  rw [Functor.map_comp,Functor.map_comp] at e
  apply (cancel_epi (realize.map ((Tail.T C).map (right.composite w P C)))).mp
  rw [e,← Functor.map_comp]
  dsimp only [unaryRepair,Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom]
  rw [IsIso.hom_inv_id_assoc]

theorem bounded_real {r : ℕ} (h : Block.Presented P r) :
    realize.map (autoIso C P w).hom = 𝟙 _ := by
  have e : realize.map (right.composite w P C) = realize.map (right.canonical C w P) := by
    let := C.day.derivedTensor
    rw [realize_eq_iff (X := UnitCocone.inputs C P (point B)) (Y := unary P C),
      right.canonical_descend]
    exact (right.descend_iff w P C).mpr (C.presentedRight w h)
  have t := (Tail.detect C P (Tail.start C) P (point B) _ _).mpr e
  have x := composite_iso C w P
  have y := Tail.unary_iso C P (Tail.start C)
  have k : realize.map ((Tail.T C).map (autoIso C P w).hom) = 𝟙 _ := by
    rw [auto_tail]
    apply (cancel_epi (realize.map ((Tail.T C).map (right.composite w P C)))).mp
    rw [Category.comp_id,← Functor.map_comp,t]
    dsimp only [unaryRepair,Iso.trans_hom,Iso.symm_hom,asIso_inv,asIso_hom]
    rw [IsIso.hom_inv_id_assoc]
  apply (cancel_mono (realize.map (W.Q.map (Tail.advance (Tail.start C) (single C P))))).mp
  rw [Category.id_comp,← Functor.map_comp,Tail.advance_natural,Functor.map_comp,k]
  exact Category.comp_id _


/-- Natural restriction to the bounded part identifies its value at this
stage. The augmentation leg there is invertible by double restriction. -/
theorem auto_node (i : Index) : (evaluate i).map (autoIso C P w).hom = 𝟙 _ := by
  let E := C.exhaustion
  let X := part E P i
  let q := derived.map (M.map (inc E X i))
  have iq : IsIso q := double_iso (M := M) E P i
  have b : (evaluate i).map (autoIso C X w).hom ≫ orthQ.map q = orthQ.map q := by
    change _ ≫ orthQ.map ((unary X C).cone.ι.app i) =
      orthQ.map ((unary X C).cone.ι.app i)
    obtain ⟨r,h⟩ := boundedPart F E P i
    rw [← leg_augment,← Category.assoc,leg_localized,bounded_real C X w h]
    erw [Category.comp_id]
  have e := congrArg (evaluate i).map (auto_nat C w (inc E P i))
  rw [Functor.map_comp,Functor.map_comp,evaluate_map] at e
  change orthQ.map (derived.map (M.map (Filtration.push E (inc E P i) i))) ≫
    (evaluate i).map (autoIso C P w).hom =
    (evaluate i).map (autoIso C X w).hom ≫
      orthQ.map (derived.map (M.map (Filtration.push E (inc E P i) i))) at e
  rw [double_inc] at e
  apply (cancel_epi (orthQ.map q)).mp
  erw [Category.comp_id]
  exact e.trans b

def correction : UnaryCorrection C where
  iso X := autoIso C X w
  natural u := auto_nat C w u
  node X i := auto_node C X w i

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightCorrection.Bridge

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy OrthogonalComparison
open RightCorrection

/-- Use the same span comparisons for every pair of parameters. The
auxiliary path brings the right unit into the first nonempty stage. -/
theorem rightCoherentSpans {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance) :
    let C := construction F M w
    ∃ (d : Interchange.Concrete M C.day C.exhaustion C.ordered)
      (g : OrderedSmash.Geometry F M C.exhaustion C.charts C.ordered),
      ∀ P : Base B,
        realize.map (FilteredTrace.right.test { C with interchange := d, geometry := g } w P) =
          orthQ.map (total.map (FilteredTrace.right.includePoint C P)) :=
  let C := construction F M w
  of_unary C (Bridge.correction C w) w (fun P => Bridge.auto_tail C P w)

end IndexGeometry.TOP05.ThomFunctor.Exterior
