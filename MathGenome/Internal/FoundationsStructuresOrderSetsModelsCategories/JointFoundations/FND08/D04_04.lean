import Mathlib.CategoryTheory.Functor.Currying
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.OneSided
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.OrdinaryAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentAlgebras
import Batteries.Tactic.OpenPrivate
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.SOp
open Specs.JointFoundations.FND08.Operadic Specs.JointFoundations.FND08.Operators
open Specs.JointFoundations.FND08.Ordinary
noncomputable section
namespace JointFoundations.FND08.D04_04
universe u w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
attribute [local instance] uliftCategory Operators.category
open private ident ident_eval leftUnit rightUnit associative from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_02
open Specs.JointFoundations.FND08.D04_04
open OperatorSegal
universe v
section Chart
variable (P : ColoredOperad.{v,u,w})

abbrev SP := Specs.JointFoundations.FND08.D04_04.S.{u,v,w} P
abbrev Space := E (SP.{u,w,v} P)
abbrev π := proj (SP.{u,w,v} P)

def present : Presentation.{u,v,w} P where
  C := SOp.category _
  realizes := SOp.realizes _
  p := π P
  labels := proj_labels _
  operad := infinity _ (fun x z => D04_03.discreteKan ((up.{u,v,w} P).Op x z))

abbrev raised (X : Objects P) : Obj (SP.{u,w,v} P) := ⟨X.1, ULift.up ∘ X.2⟩

attribute [local instance 10] HC.vertices
def raiseF : Objects P ⥤ Obj (SP.{u,w,v} P) where
  obj := raised P
  map a := a
  map_id _ := rfl
  map_comp _ _ := rfl

def lowerF : Obj (SP.{u,w,v} P) ⥤ Objects P where
  obj X := ⟨X.1, ULift.down ∘ X.2⟩
  map a := a
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On discrete homs, extend an ordinary simplex by constant maps on the path cubes. -/
def chart : nerve (Objects P) ≅ Space.{u,w,v} P :=
  Iso.trans (Y := HC.ordinary (Obj (SP P)))
    { hom := { app := fun _ => ↾fun X => X ⋙ raiseF P
               naturality := by intros; rfl }
      inv := { app := fun _ => ↾fun X => X ⋙ lowerF P
               naturality := by intros; rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
    (HCDiscrete.comparison _ (fun _ _ _ x => ⟨x,rfl⟩))

def baseMap : nerve (Objects P) ⟶ Base.{max u v} where
  app _ := ↾fun X => {
    obj := fun i => ULift.up (X.obj i).1
    map := fun {_ _} f => (X.map f).1
    map_id := fun i => congrArg Sigma.fst (X.map_id i)
    map_comp := fun f g => congrArg Sigma.fst (X.map_comp f g) }
  naturality := by intros; rfl

lemma chart_base : (chart.{u,w,v} P).hom ≫ π P = baseMap P := rfl

variable {P} {X Y Z : Objects P}
abbrev vertex (X : Objects P) := (chart.{u,w,v} P).hom.app (op ⦋0⦌) (nerveEquiv.symm X)
abbrev edge (a : X ⟶ Y) : Edge (vertex.{u,w,v} X) (vertex.{u,w,v} Y) :=
  (nerve.edgeMk a).map (chart.{u,w,v} P).hom

lemma ontoV (x : (Space.{u,w,v} P) _⦋0⦌) : ∃ X : Objects P, vertex X = x :=
  ⟨⟨(x.obj 0).1, ULift.down ∘ (x.obj 0).2⟩, Box.zero_ext _ _ rfl⟩

lemma ontoE (e : Edge (vertex.{u,w,v} X) (vertex.{u,w,v} Y)) :
    ∃ a : X ⟶ Y, edge a = e := by
  have h : Function.Surjective ((chart.{u,w,v} P).hom.app (op ⦋1⦌)) :=
    (asIso ((chart P).hom.app _)).toEquiv.surjective
  obtain ⟨s,hs⟩ := h e.edge
  have inj := (asIso ((chart.{u,w,v} P).hom.app (op ⦋0⦌))).toEquiv.injective
  let d : Edge (nerveEquiv.symm X) (nerveEquiv.symm Y) :=
    Edge.mk s (inj (by change (chart P).hom.app _ _ = _; rw [δ_naturality_apply,hs]; exact e.src_eq))
      (inj (by change (chart P).hom.app _ _ = _; rw [δ_naturality_apply,hs]; exact e.tgt_eq))
  obtain ⟨a,ha⟩ := nerve.edgeMk_surjective d
  exact ⟨a,by unfold edge; rw [ha]; exact Edge.ext hs⟩

lemma arr (a : X ⟶ Y) : arrow (π P) (edge.{u,w,v} a) = a.1 := by
  exact arrowOf (SP P) (raised P X) (raised P Y) _ a HEq.rfl

lemma over (a : X ⟶ Y) : Choices.Over (π P) a.1 (edge.{u,w,v} a) := by
  have h := Choices.canonical (π P) (edge.{u,w,v} a)
  rwa [arr] at h

lemma tri (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z) :
    Nonempty (Edge.CompStruct (edge.{u,w,v} a) (edge b) (edge c)) ↔ a ≫ b = c := by
  rw [← nerve.nonempty_compStruct_iff]
  constructor
  · rintro ⟨h⟩
    let t := h.map (chart P).inv
    have e {U V : Objects P} (f : U ⟶ V) :
        (edge.{u,w,v} f).map (chart P).inv = nerve.edgeMk f := by
      apply Edge.ext
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (chart P).hom_inv_id _) _
    rw [e,e,e] at t
    exact ⟨t⟩
  · rintro ⟨h⟩
    exact ⟨h.map (chart P).hom⟩

/-- The relative mapping tests are ordinary bijections. Division and cancellation give the converse via triangles in the ordinary nerve. -/
lemma cart (a : X ⟶ Y) : CoCartesian (π P) (edge.{u,w,v} a) ↔ Cart (P := P)
    (X := X.2) (Y := Y.2) (f := a.1) a.2 := by
  let : Quasicategory (Space.{u,w,v} P) := (present P).operad.1
  constructor
  · intro he k b W
    let Z : Objects P := ⟨k,W⟩
    constructor
    · intro c d h
      let C : Y ⟶ Z := ⟨b,c⟩
      let D : Y ⟶ Z := ⟨b,d⟩
      have eq : a ≫ C = a ≫ D := Sigma.ext rfl (heq_of_eq h)
      have t := (EdgeProof.triangle _ _ _).mp ((tri.{u,w,v} a C _).mpr eq)
      have s := (EdgeProof.triangle _ _ _).mp ((tri.{u,w,v} a D _).mpr rfl)
      have l := Choices.cancelPre he (over C) (over D) (t.trans s.symm)
      have q := (EdgeProof.triangle _ _ _).mp ((tri.{u,w,v} (𝟙 Y) C C).mpr (Category.id_comp _))
      rw [l] at q
      have r := (tri.{u,w,v} (𝟙 Y) C D).mp ((EdgeProof.triangle _ _ _).mpr (by rw [l]; exact q))
      have r' : C = D := (Category.id_comp C).symm.trans r
      exact eq_of_heq (Sigma.mk.inj r').2
    · intro c
      let C : X ⟶ Z := ⟨a.1 ≫ b,c⟩
      obtain ⟨d,hd,ht⟩ := Choices.divide (z := vertex Z) he b (edge C) (by rw [arr]; exact over C)
      obtain ⟨D,rfl⟩ := ontoE d
      have hb : D.1 = b := by
        have e := (over D).symm.trans hd
        unfold line at e
        have l : nerve.edgeMk (x := ULift.up Y.1) (y := ULift.up Z.1) (C := ULift.{max u v} FinStar) D.1 =
            nerve.edgeMk (x := ULift.up Y.1) (y := ULift.up Z.1) (C := ULift.{max u v} FinStar) b := Edge.ext (yonedaEquiv.symm.injective e)
        simpa using congrArg nerve.homEquiv l
      have eq := (tri a D C).mp ht
      obtain ⟨f,d⟩ := D
      change f = b at hb
      subst f
      exact ⟨d, eq_of_heq (Sigma.mk.inj eq).2⟩
  · intro h
    let R := SP.{u,w,v} P
    let U := raised P X
    let V := raised P Y
    let t : 𝟙_ SSet ⟶ part R a.1 U.2 V.2 :=
      { app := fun _ => ↾fun _ => a.2
        naturality := by intros; rfl }
    have hc := coCart R U V a.1 t (by
      intro Z b
      let W : Tuple P Z.1 := ULift.down ∘ Z.2
      refine ⟨NatIso.ofComponents (fun _ => (Equiv.ofBijective _ (h b W)).toIso) ?_,fun _ _ => rfl⟩
      intros; rfl)
    obtain ⟨d,hd⟩ := ontoE (X := X) (Y := Y) (opEdge R U V a.1 t)
    have hp : WideComposition.point (PQ.vertex U) (PQ.vertex V) (edge.{u,w,v} d) =
        (LargeTriangle.theta U V).app (op ⦋0⦌) ⟨a⟩ := by
      rw [hd]
      exact Equiv.apply_symm_apply _ _
    have hh := LargeTriangle.matchesTheta U V ⦋0⦌ a
      (k := ⦋1⦌) (OrderHom.const _ 0) OrderHom.id (i := 0) (j := 1) rfl rfl corner
    rw [← hp] at hh
    have l : Wide.dataOf (a := U) (b := V) (k := ⦋1⦌) (n := ⦋0⦌) (WideComposition.point _ _ (edge.{u,w,v} d))
        (OrderHom.const _ 0) OrderHom.id = (edge d).edge := by
      unfold Wide.dataOf
      rw [show (WideComposition.point (PQ.vertex U) (PQ.vertex V) (edge.{u,w,v} d)).val = _ from WideComposition.pt_val (edge.{u,w,v} d)]
      change (Space P).map (𝟙 _) _ = _
      rw [CategoryTheory.Functor.map_id]; rfl
    rw [l] at hh
    have eq : d = a := eq_of_heq hh
    subst d
    rw [hd]
    exact hc

end Chart
section MixedNerve
variable {A : Type (max u v)} [Category.{max u v} A] {B : Type u} [Category.{v} B]

/-- Postcomposition on simplices when the categories have different sizes. -/
def postNerve (F : A ⥤ B) : nerve A ⟶ nerve B where
  app _ := ↾fun X => X ⋙ F
  naturality := by intros; rfl

lemma postBij : Function.Bijective (postNerve (A := A) (B := B)) := by
  constructor
  · intro F G e
    have h (d : SimplexCategoryᵒᵖ) (X : (nerve A).obj d) : X ⋙ F = X ⋙ G :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e d) X
    refine Functor.hext (fun x => Functor.congr_obj (h (op ⦋0⦌) (ComposableArrows.mk₀ x)) 0) ?_
    intro x y f
    exact Functor.hcongr_hom (h (op ⦋1⦌) (ComposableArrows.mk₁ f)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  · intro g
    let F : A ⥤ B := {
      obj := fun x => nerveEquiv (g.app (op ⦋0⦌) (nerveEquiv.symm x))
      map := fun f => nerve.homEquiv ((nerve.edgeMk f).map g)
      map_id := by intro x; rw [nerve.edgeMk_id, Edge.map_id, nerve.homEquiv_id]
      map_comp := by
        intro x y z f t
        obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f t (f ≫ t)).mpr rfl
        exact (nerve.homEquiv_comp (c.map g)).symm }
    refine ⟨F, Ordinary.extEdges ?_⟩
    intro s
    obtain ⟨x,y,f,rfl⟩ := ComposableArrows.mk₁_surjective s
    refine Eq.trans ?_ ((nerve.mk₁_homEquiv_apply ((nerve.edgeMk f).map g)).trans
      (ComposableArrows.mk₁_hom _))
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    rfl
end MixedNerve

section Grid
variable {P : orderedType.{max u v}} {Q : ColoredOperad.{u,v,max u v}} {n : SimplexCategory}
abbrev Grid (P : orderedType.{u}) (n : SimplexCategory) := ULift.{u} (Objects P × HC.V n)

def split (P : orderedType.{u}) (n : SimplexCategory) :
    nerve (Grid P n) ≅ nerve (Objects P) ⊗ Std n where
  hom := {
    app := fun d => ↾fun F =>
      ( { obj := fun i => (F.obj i).down.1
          map := fun {_ _} f => (F.map f).1
          map_id := fun i => congrArg Prod.fst (F.map_id i)
          map_comp := fun f g => congrArg Prod.fst (F.map_comp f g) },
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i => (F.obj i).down.2, fun _ _ h => leOfHom (F.map (homOfLE h)).2⟩) )
    naturality := by intros; rfl }
  inv := {
    app := fun d => ↾fun x =>
      { obj := fun i => ⟨x.1.obj i,(stdSimplex.objEquiv x.2).toOrderHom i⟩
        map := fun {_ _} f => (x.1.map f,homOfLE ((stdSimplex.objEquiv x.2).toOrderHom.monotone (leOfHom f)))
        map_id := fun i => Prod.ext (x.1.map_id i) rfl
        map_comp := fun f g => Prod.ext (x.1.map_comp f g) rfl }
    naturality := by intros; rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    refine Prod.ext rfl ?_
    apply stdSimplex.objEquiv.injective
    ext i; rfl

section
variable {P : orderedType.{u}}
abbrev U (x : Grid P n) := x.down.1
abbrev pos (x : Grid P n) := x.down.2
abbrev baseF (P : orderedType.{u}) (n : SimplexCategory) : Grid P n ⥤ ULift.{u} FinStar where
  obj x := ⟨(U x).1⟩
  map f := f.1.1
  map_id _ := rfl
  map_comp _ _ := rfl

end
def forgetF (Q : ColoredOperad.{u,v,max u v}) : Objects Q ⥤ ULift.{max u v} FinStar where
  obj x := ⟨x.1⟩
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An ordinary functor on the grid over the specified base, with all base equalities built into its types. -/
structure FamilyMap (P : orderedType.{max u v}) (Q : ColoredOperad.{u,v,max u v}) (n : SimplexCategory) where
  obj : ∀ x : Grid P n, Tuple Q (U x).1
  map : ∀ {x y : Grid P n} (f : x ⟶ y), Over Q f.1.1 (obj x) (obj y)
  ids : ∀ x, map (𝟙 x) = ident (obj x)
  comp : ∀ {x y z : Grid P n} (f : x ⟶ y) (g : y ⟶ z), map (f ≫ g) = compose (map f) (map g)

def FamilyMap.toF (A : FamilyMap P Q n) : Grid P n ⥤ Objects Q where
  obj x := ⟨_, A.obj x⟩
  map f := ⟨_, A.map f⟩
  map_id x := Sigma.ext rfl (heq_of_eq (A.ids x))
  map_comp f g := Sigma.ext rfl (heq_of_eq (A.comp f g))

/-- Transport the values of a functor over the base into their required tuple fibers. -/
lemma rectify (F : Grid P n ⥤ Objects Q) (h : F ⋙ forgetF Q = baseF P n) :
    ∃ A : FamilyMap P Q n, A.toF = F := by
  have ex (x : Grid P n) : ∃ Y : Tuple Q (U x).1, (⟨_, Y⟩ : Objects Q) = F.obj x := by
    have e : (F.obj x).1 = (U x).1 := congrArg ULift.down (Functor.congr_obj h x)
    exact ⟨e ▸ (F.obj x).2,Sigma.ext e.symm (by simp)⟩
  choose Y ey using ex
  let G : Grid P n ⥤ Objects Q := {
    obj := fun x => ⟨_,Y x⟩
    map := fun {x y} f => eqToHom (ey x) ≫ F.map f ≫ eqToHom (ey y).symm
    map_id := by intro x; simp
    map_comp := by intros; simp }
  have eg : G = F := CategoryTheory.Functor.ext ey (fun _ _ _ => rfl)
  rw [← eg] at h ⊢
  have a {x y : Grid P n} (f : x ⟶ y) : (G.map f).1 = f.1.1 :=
    eq_of_heq (Functor.hcongr_hom h f)
  have b {x y : Grid P n} (f : x ⟶ y) :
      ∃ t : Over Q f.1.1 (Y x) (Y y), (⟨_,t⟩ : G.obj x ⟶ G.obj y) = G.map f := by
    have l := a f
    generalize G.map f = r at *
    obtain ⟨g,t⟩ := r
    change g = _ at l
    subst g
    exact ⟨t,rfl⟩
  choose t ht using @b
  refine ⟨⟨Y,fun f => t f,?_,?_⟩,Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (ht f))⟩
  · intro x
    exact eq_of_heq (Sigma.mk.inj ((ht (𝟙 x)).trans (G.map_id x))).2
  · intro x y z f g
    have e := (ht (f ≫ g)).trans (G.map_comp f g)
    rw [← ht f,← ht g] at e
    exact eq_of_heq (Sigma.mk.inj e).2

lemma family_inj : Function.Injective (FamilyMap.toF (P := P) (Q := Q) (n := n)) := by
  rintro ⟨X,f,h,k⟩ ⟨Y,g,l,m⟩ e
  have a : X = Y := funext fun x => eq_of_heq (Sigma.mk.inj (Functor.congr_obj e x)).2
  subst Y
  have b : @f = @g := by
    funext x y t
    have p := eq_of_heq (Functor.hcongr_hom e t)
    exact eq_of_heq (Sigma.mk.inj p).2
  subst g
  rfl

section
variable {P : orderedType.{u}}
abbrev atG (i : HC.V n) (X : Objects P) : Grid P n := ⟨X,i⟩
abbrev along {i j : HC.V n} (h : i ⟶ j) {X Y : Objects P} (a : X ⟶ Y) :
    atG i X ⟶ atG j Y := (a,h)
abbrev horizontal {X Y : Objects P} (i : HC.V n) (a : X ⟶ Y) := along (𝟙 i) a
abbrev vertical {i j : HC.V n} (h : i ⟶ j) (X : Objects P) := along h (𝟙 X)

end
def Good (A : FamilyMap P Q n) : Prop :=
  ∀ (i : HC.V n) {X Y : Objects P} (a : X ⟶ Y),
    IsInert a.1 → Cart (P := P) (X := X.2) (Y := Y.2) (f := a.1) a.2 →
      Cart (A.map (horizontal i a))

lemma id_unique {m : FinStar} {X : Tuple Q m} (a : Over Q (𝟙 m) X X) (ha : Ids a) :
    a = ident X := (Operators.evalBij X X).1 (ha.trans (ident_eval X).symm)

def row (A : FamilyMap P Q n) (h : Good A) (i : HC.V n) : Lift P Q where
  obj {m} X := A.obj (atG i ⟨m,X⟩)
  map {m n f X Y} a := A.map (horizontal (X := ⟨m,X⟩) (Y := ⟨n,Y⟩) i ⟨f,a⟩)
  ids := by
    intro m X a ha
    have e := (Operators.evalBij X X).1 (ha.trans (ident_eval X).symm)
    subst a
    exact (congrArg evaluate (A.ids (atG i ⟨m,X⟩))).trans (ident_eval _)
  comp := by
    intro m n p f g X Y Z a b
    exact A.comp (horizontal (X := ⟨m,X⟩) (Y := ⟨n,Y⟩) i ⟨f,a⟩)
      (horizontal (X := ⟨n,Y⟩) (Y := ⟨p,Z⟩) i ⟨g,b⟩)
  inert := by
    intro m n f X Y a
    exact h i (X := ⟨m,X⟩) (Y := ⟨n,Y⟩) ⟨f,a⟩

lemma mapped (A : FamilyMap P Q n) {x y : Grid P n} {f g : x ⟶ y} (h : f = g) :
    HEq (A.map f) (A.map g) := by cases h; rfl

def column (A : FamilyMap P Q n) (h : Good A) {i j : HC.V n} (t : i ⟶ j) :
    NT (row A h i) (row A h j) := by
  refine ⟨fun {m} X => A.map (vertical t ⟨m,X⟩),?_⟩
  intro m n f X Y a
  let b : (⟨m,X⟩ : Objects P) ⟶ ⟨n,Y⟩ := ⟨f,a⟩
  have l := A.comp (horizontal i b) (vertical t _)
  have r := A.comp (vertical t _) (horizontal j b)
  have e : horizontal (P := P) (n := _) i b ≫ vertical (P := P) t (⟨n,Y⟩ : Objects P) = vertical (P := P) t (⟨m,X⟩ : Objects P) ≫ horizontal (P := P) (n := _) j b := by
    exact Prod.ext ((Category.comp_id b).trans (Category.id_comp b).symm) rfl
  exact eq_of_heq <| (heq_of_eq l.symm).trans <| (mapped A e).trans (heq_of_eq r)

structure Laws (d : Ordinary.Cat (Lift P Q) NT) : Prop where
  ids : ∀ F {m} (X : Tuple P m), Ids ((d.id F).val X)
  comp : ∀ {F G H} (a : NT F G) (b : NT G H) {m} (X : Tuple P m),
      (d.comp a b).val X = compose (a.val X) (b.val X)

class Context (P : orderedType.{max u v}) (Q : ColoredOperad.{u,v,max u v}) where
  cat : Ordinary.Cat (Lift P Q) NT
  laws : Laws cat

variable [ctx : Context P Q]
local instance instLift : Category.{v} (Lift P Q) := ctx.cat.toCat
abbrev Diagram (n : SimplexCategory) := HC.V n ⥤ Lift P Q

def unpack (A : FamilyMap P Q n) (h : Good A) : Diagram (P := P) (Q := Q) n := by
  refine { obj := row A h, map := column A h, map_id := ?_, map_comp := ?_ }
  · intro i
    apply Subtype.ext
    funext m X
    exact (A.ids (atG i ⟨m,X⟩)).trans (id_unique _ (ctx.laws.ids (row A h i) X)).symm
  · intro i j k f g
    apply Subtype.ext
    funext m X
    have e := A.comp (vertical f ⟨m,X⟩) (vertical g ⟨m,X⟩)
    have l : vertical f (⟨m,X⟩ : Objects P) ≫ vertical g _ = vertical (f ≫ g) _ :=
      Prod.ext (Category.id_comp _) rfl
    exact eq_of_heq <| (mapped A l.symm).trans <| heq_of_eq <| e.trans (ctx.laws.comp (column A h f) (column A h g) X).symm

abbrev transAt (F : Diagram (P := P) (Q := Q) n) {i j : HC.V n} (f : i ⟶ j) : NT (F.obj i) (F.obj j) :=
  F.map f


lemma idT (F : Diagram (P := P) (Q := Q) n) (i : HC.V n) {m} (X : Tuple P m) :
    (transAt F (𝟙 i)).val X = ident _ := by
  have e : transAt F (𝟙 i) = ctx.cat.id (F.obj i) := F.map_id i
  rw [e]
  exact id_unique _ (ctx.laws.ids (F.obj i) X)

lemma compT (F : Diagram (P := P) (Q := Q) n) {i j k : HC.V n} (f : i ⟶ j) (g : j ⟶ k)
    {m} (X : Tuple P m) :
    (transAt F (f ≫ g)).val X = compose ((transAt F f).val X) ((transAt F g).val X) := by
  have e : transAt F (f ≫ g) = ctx.cat.comp (transAt F f) (transAt F g) := F.map_comp f g
  exact (congrArg (fun t => t.val X) e).trans (ctx.laws.comp _ _ _)

omit ctx in
lemma idL (F : Lift P Q) {m} (X : Tuple P m) :
    F.map (ident X) = ident _ := id_unique _ (F.ids _ (ident_eval _))

/-- Evaluate a chain of transformations by moving in the operator direction first, then in the ordinal direction. -/
def pack (F : Diagram (P := P) (Q := Q) n) : FamilyMap P Q n where
  obj x := (F.obj (pos x)).obj (U x).2
  map {x y} f := compose ((F.obj (pos x)).map (X := (U x).2) (Y := (U y).2)
    (f := f.1.1) f.1.2) ((transAt F f.2).val (U y).2)
  ids := by
    intro x
    change compose ((F.obj (pos x)).map (ident (U x).2))
      ((transAt F (𝟙 (pos x))).val (U x).2) = _
    rw [idL,idT,leftUnit]
  comp := by
    intro x y z f g
    let a : Over P f.1.1 (U x).2 (U y).2 := f.1.2
    let b : Over P g.1.1 (U y).2 (U z).2 := g.1.2
    change compose ((F.obj (pos x)).map (compose a b))
      ((transAt F (f.2 ≫ g.2)).val (U z).2) = _
    erw [Lift.comp,compT,associative,← associative ((F.obj (pos x)).map b),
      (transAt F f.2).property b,associative,associative]

lemma packRow (F : Diagram (P := P) (Q := Q) n) (i : HC.V n) {X Y : Objects P} (a : X ⟶ Y) :
    (pack F).map (horizontal i a) =
      (F.obj i).map (X := X.2) (Y := Y.2) (f := a.1) a.2 := by
  change compose _ ((transAt F (𝟙 i)).val Y.2) = _
  erw [idT,rightUnit]

lemma goodPack (F : Diagram (P := P) (Q := Q) n) : Good (pack F) := by
  intro i X Y a h k
  rw [packRow]
  exact (F.obj i).inert _ h k

lemma pack_unpack (A : FamilyMap P Q n) (h : Good A) :
    pack (unpack A h) = A := by
  apply family_inj
  refine Functor.hext (fun _ => rfl) ?_
  intro x y f
  have e : horizontal (P := P) (X := U x) (Y := U y) (pos x) f.1 ≫ vertical (P := P) (i := pos x) (j := pos y) f.2 (U y) = f :=
    Prod.ext (Category.comp_id f.1) rfl
  refine heq_of_eq (Sigma.ext rfl ?_)
  exact (heq_of_eq (A.comp (horizontal (P := P) (X := U x) (Y := U y) (pos x) f.1) (vertical (P := P) (i := pos x) (j := pos y) f.2 (U y))).symm).trans (mapped A e)

omit ctx in
lemma lift_ext {A B : Lift P Q} (h : @A.obj = @B.obj) (k : HEq (@A.map) (@B.map)) : A = B := by
  cases A; cases B; cases h; cases k; rfl

omit ctx in
lemma nt_ext {A B C D : Lift P Q} (a : NT A B) (b : NT C D)
    (h : A = C) (k : B = D) (l : HEq (@a.val) (@b.val)) : HEq a b := by
  subst C D
  exact heq_of_eq (Subtype.ext (eq_of_heq l))

lemma unpack_pack (F : Diagram (P := P) (Q := Q) n) :
    unpack (pack F) (goodPack F) = F := by
  have e (i : HC.V n) : row (pack F) (goodPack F) i = F.obj i := by
    refine lift_ext rfl (heq_of_eq ?_)
    funext m n f X Y a
    exact packRow F i (X := ⟨m,X⟩) (Y := ⟨n,Y⟩) ⟨f,a⟩
  refine Functor.hext e ?_
  intro i j t
  refine nt_ext (column (pack F) (goodPack F) t) (transAt F t) (e i) (e j) (heq_of_eq ?_)
  funext m X
  change compose ((F.obj i).map (ident X)) ((transAt F t).val X) = _
  rw [idL,leftUnit]

def domain (P : orderedType.{u}) (n : SimplexCategory) :
    nerve (Grid P n) ≅ Space.{u,u,0} P ⊗ Std n :=
  split P n ≪≫ (tensorRight (Std n)).mapIso (chart P)

def encode (A : FamilyMap P Q n) : Space.{max u v,max u v,0} P ⊗ Std n ⟶ Space.{v,max u v,u} Q :=
  (domain P n).inv ≫ postNerve A.toF ≫ (chart Q).hom

omit ctx in
lemma enc_base (A : FamilyMap P Q n) :
    encode A ≫ π Q = fst _ _ ≫ π P := by
  rw [← cancel_epi (domain P n).hom]
  unfold encode
  rw [← Category.assoc, Iso.hom_inv_id_assoc]
  rfl

omit ctx in
lemma enc_inj : Function.Injective (encode (P := P) (Q := Q) (n := n)) := by
  intro A B h
  apply family_inj
  apply postBij.1
  unfold encode at h
  exact (cancel_mono (chart Q).hom).mp ((cancel_epi (domain P n).inv).mp h)

omit ctx in
/-- Use nerve full faithfulness on the product, then recover the base condition from vertices and edges. -/
lemma enc_surj (g : Space.{max u v,max u v,0} P ⊗ Std n ⟶ Space.{v,max u v,u} Q)
    (hg : g ≫ π Q = fst _ _ ≫ π P) : ∃ A : FamilyMap P Q n, encode A = g := by
  obtain ⟨F,hF⟩ := postBij (A := Grid P n) (B := Objects Q) |>.2
    ((domain P n).hom ≫ g ≫ (chart Q).inv)
  have e : (domain P n).hom ≫ g = postNerve F ≫ (chart Q).hom := by
    rw [hF]; simp
  have b : F ⋙ forgetF Q = baseF P n := by
    have eq : (postNerve F ≫ (chart Q).hom) ≫ π Q = (domain P n).hom ≫ fst _ _ ≫ π P := by
      rw [← e,Category.assoc,hg]
    refine Functor.hext (fun x => ?_) ?_
    · exact Functor.congr_obj (ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) (nerveEquiv.symm x)) 0
    · intro x y a
      exact Functor.hcongr_hom (ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋1⦌)) (ComposableArrows.mk₁ a)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  obtain ⟨A,rfl⟩ := rectify F b
  exact ⟨A,by unfold encode; rw [← e,Iso.inv_hom_id_assoc]⟩

omit ctx in
lemma enc_edge (A : FamilyMap P Q n) (t : (Std n) _⦋0⦌) {X Y : Objects P} (a : X ⟶ Y) :
    ((edge.{max u v,max u v,0} a).map (lift (𝟙 _) (SSet.const t) ≫ encode A)).edge =
      (edge.{v,max u v,u} (A.toF.map (horizontal (P := P) ((stdSimplex.objEquiv t).toOrderHom 0) a))).edge := by
  let b := horizontal (P := P) (n := n) ((stdSimplex.objEquiv t).toOrderHom 0) a
  apply congrArg ((chart Q).hom.app (op ⦋1⦌))
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  rfl

lemma inert_eq {T : SSet.{u}} (p : T ⟶ Base) {x y x' y' : T _⦋0⦌} (a : Edge x y)
    (b : Edge x' y') (e : a.edge = b.edge) : InertEdge p a ↔ InertEdge p b := by
  have hx := a.src_eq.symm.trans ((congrArg (T.δ 1) e).trans b.src_eq)
  have hy := a.tgt_eq.symm.trans ((congrArg (T.δ 0) e).trans b.tgt_eq)
  subst x' y'
  rw [Edge.ext e]

omit ctx in
lemma preserves (A : FamilyMap P Q n) :
    (∀ t : (Std n) _⦋0⦌, PreservesInert (π P) (π Q) (lift (𝟙 _) (SSet.const t) ≫ encode A)) ↔
      Good A := by
  constructor
  · intro h i X Y a ha ca
    let t : (Std n) _⦋0⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ i)
    have l := h t (edge a) (by unfold InertEdge; rw [arr,cart]; exact ⟨ha,ca⟩)
    rw [inert_eq _ _ _ (enc_edge A t a), InertEdge, cart] at l
    exact @l.2
  · intro h t x y e he
    obtain ⟨X,rfl⟩ := ontoV x
    obtain ⟨Y,rfl⟩ := ontoV y
    obtain ⟨a,rfl⟩ := ontoE e
    rw [InertEdge,arr,cart] at he
    rw [inert_eq _ _ _ (enc_edge A t a),InertEdge,arr,cart]
    exact ⟨he.1,h _ a he.1 he.2⟩

def send (F : Diagram (P := P) (Q := Q) n) :
    (CoherentAlgebras (π.{max u v,max u v,0} P) (π.{v,max u v,u} Q)).obj (op n) :=
  ⟨encode (pack F),enc_base _,(preserves _).2 (goodPack F)⟩

lemma bijective_send : Function.Bijective (send (P := P) (Q := Q) (n := n)) := by
  constructor
  · intro F G h
    have e : pack F = pack G := enc_inj (congrArg Subtype.val h)
    rw [← unpack_pack F,← unpack_pack G]
    congr 1
  · rintro ⟨g,hg,h⟩
    obtain ⟨A,rfl⟩ := enc_surj g hg
    have k := (preserves A).1 h
    refine ⟨unpack A k,Subtype.ext ?_⟩
    change encode (pack (unpack A k)) = _
    rw [pack_unpack]

def nerveIso : nerve (Lift P Q) ≅ CoherentAlgebras (π.{max u v,max u v,0} P) (π.{v,max u v,u} Q) :=
  NatIso.ofComponents (fun d => (Equiv.ofBijective _ (bijective_send (n := d.unop))).toIso)
    (by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      rfl)
end Grid

section FullFiber
open CategoryTheory.Functor CategoryTheory.Functor.Fiber
variable {P : orderedType.{max u v}} {Q : ColoredOperad.{u,v,max u v}} {n : SimplexCategory}

def pr (P : orderedType.{u}) : Objects P ⥤ ULift.{u} FinStar where
  obj x := ⟨x.1⟩
  map a := a.1
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev post (P : orderedType.{max u v}) (Q : ColoredOperad.{u,v,max u v}) :=
  (whiskeringRight (Objects P) _ _).obj (forgetF Q)
abbrev Raw (P : orderedType.{max u v}) (Q : ColoredOperad.{u,v,max u v}) := Fiber (post P Q) (pr P)

section
variable {P : orderedType.{u}}
def gridUp : Objects P × HC.V n ⥤ Grid P n where
  obj x := ⟨x⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def gridDown : Grid P n ⥤ Objects P × HC.V n where
  obj x := x.down
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

end
/-- Uncurry a chain of functors over the base and vertical natural transformations. -/
def gather (F : HC.V n ⥤ Raw P Q) : Grid P n ⥤ Objects Q :=
  gridDown ⋙ uncurry.obj (F ⋙ fiberInclusion).flip

lemma gather_inj : Function.Injective (gather (P := P) (Q := Q) (n := n)) := by
  intro F G e
  have h : F ⋙ fiberInclusion = G ⋙ fiberInclusion := by
    apply flip_injective
    apply uncurry_obj_injective
    exact congrArg (fun K : Grid P n ⥤ Objects Q => gridUp (P := P) (n := n) ⋙ K) e
  refine Functor.hext (fun i => fiberInclusion_obj_inj (Functor.congr_obj h i)) ?_
  intro i j a
  have q := Functor.hcongr_hom h a
  suffices ∀ {x y z w : Raw P Q} (f : x ⟶ y) (g : z ⟶ w), x = z → y = w →
      HEq (fiberInclusion.map f) (fiberInclusion.map g) → HEq f g from
    this _ _ (fiberInclusion_obj_inj (Functor.congr_obj h i))
      (fiberInclusion_obj_inj (Functor.congr_obj h j)) q
  intro x y z w f g hx hy hfg
  subst z w
  exact heq_of_eq (Fiber.hom_ext (eq_of_heq hfg))

lemma gather_base (F : HC.V n ⥤ Raw P Q) :
    gather F ⋙ forgetF Q = baseF P n := by
  have h : (F ⋙ fiberInclusion) ⋙ post P Q = (Functor.const _).obj (pr P) := by
    rw [Functor.assoc, fiberInclusion_comp_eq_const]
    rfl
  have k := congrArg (fun L => uncurry.obj L.flip) h
  change gridDown ⋙ (uncurry.obj (F ⋙ fiberInclusion).flip ⋙ forgetF Q) = _
  have l : uncurry.obj (F ⋙ fiberInclusion).flip ⋙ forgetF Q =
      uncurry.obj ((F ⋙ fiberInclusion) ⋙ post P Q).flip := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact (forgetF Q).map_comp _ _
  rw [l,k]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact Category.comp_id f.1.1

lemma gather_surj (A : FamilyMap P Q n) :
    ∃ F : HC.V n ⥤ Raw P Q, gather F = A.toF := by
  let L := (curry.obj (gridUp ⋙ A.toF)).flip
  have h : L ⋙ post P Q = (Functor.const _).obj (pr P) := rfl
  refine ⟨inducedFunctor h,?_⟩
  change gridDown ⋙ uncurry.obj (curry.obj (gridUp ⋙ A.toF)) = _
  rw [uncurry_obj_curry_obj]
  rfl

def rawSend (F : HC.V n ⥤ Raw P Q) : (FunOver (π.{max u v,max u v,0} P) (π.{v,max u v,u} Q)).obj (op n) := by
  refine ⟨(domain P n).inv ≫ postNerve (gather F) ≫ (chart Q).hom,?_,fun _ => trivial⟩
  obtain ⟨A,h⟩ := rectify _ (gather_base F)
  rw [← h]
  exact enc_base A

lemma rawBij : Function.Bijective (rawSend (P := P) (Q := Q) (n := n)) := by
  constructor
  · intro F G h
    apply gather_inj
    apply postBij.1
    exact (cancel_mono (chart Q).hom).mp ((cancel_epi (domain P n).inv).mp (congrArg Subtype.val h))
  · rintro ⟨g,hg,_⟩
    obtain ⟨A,rfl⟩ := enc_surj g hg
    obtain ⟨F,h⟩ := gather_surj A
    refine ⟨F,Subtype.ext ?_⟩
    change (domain P n).inv ≫ postNerve (gather F) ≫ (chart Q).hom = encode A
    rw [h]; rfl

def rawIso : nerve (Raw P Q) ≅ FunOver (π.{max u v,max u v,0} P) (π.{v,max u v,u} Q) :=
  NatIso.ofComponents (fun d => (Equiv.ofBijective _ (rawBij (n := d.unop))).toIso)
    (by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      rfl)

theorem all (P : orderedType.{max u v}) (Q : ColoredOperad.{u,v,max u v}) :
    allFunctorsMixed (present.{max u v,max u v,0} P) (present.{v,max u v,u} Q) := by
  refine ⟨Operators.category P,Operators.category Q,pr P,forgetF Q,
    ⟨⟨ident,rfl,fun X => ident_eval X⟩,fun _ => rfl,?_⟩,
    ⟨⟨ident,rfl,fun X => ident_eval X⟩,fun _ => rfl,?_⟩,⟨rawIso⟩⟩
  all_goals
    intro X Y a f b h
    cases eq_of_heq h
    rfl
end FullFiber

theorem reduce (P : orderedType.{max u v}) (Q : ColoredOperad.{u,v,max u v}) :
    reductionMixed (present.{max u v,max u v,0} P) (present.{v,max u v,u} Q) := by
  obtain ⟨c,d,i,j,k,l,e⟩ := Ordinary.comparison P Q
  let : Context P Q := ⟨d,⟨k,l⟩⟩
  exact ⟨c,d,i,j,k,l,⟨nerveIso⟩,e⟩

theorem ordinary : Specs.JointFoundations.FND08.D04_04.ordinary.{u,w,v} :=
  ⟨AssAlg.specialization, OneSided.specialization, AssAlg.classification, OneSided.classification, Ordinary.tensorComparison⟩

section Tensor
open Specs.JointFoundations.FND08.D04
variable (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
abbrev T := AssAlg.Model.tensors.{max u v} D
abbrev EndP := endo (T D) id (D04.endomorphism D _ AssAlg.Model.coh D id)

omit [MonoidalCategory D] [SymmetricCategory D] in
lemma transportBij {A B C Z : D} (e : A ≅ B) (l : B ≅ C) :
    Function.Bijective (fun b : C ⟶ Z => e.hom ≫ l.hom ≫ 𝟙 C ≫ b) := by
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun c => l.inv ≫ e.inv ≫ c, by intro b; simp, by intro c; simp⟩

lemma universality : TensorOperators.Universal (T D) (D04.endomorphism D _ AssAlg.Model.coh D id) := by
  intro m n f X Y a r g Z
  refine Function.Bijective.piMap (f := fun k b => (EndP D).reindex (splitBlock f g k)
    (x := fun p => X (idx p.2)) (z := Z k) ((EndP D).subst
      (I := fun j : Block.{max u v} g k => Block.{max u v} f (idx j))
      (x := fun _ i => X (idx i)) (y := fun j => Y (idx j)) (z := Z k) b (fun j => a (idx j)))) ?_
  intro k
  let B := fun (j : Block.{max u v} g k) (i : Block.{max u v} f (idx j)) => (show D from X (idx i))
  let A := fun x : Σ j : Block.{max u v} g k, Block.{max u v} f (idx j) => B x.1 x.2
  let R := fun j => (T D).obj (B j)
  have hi : (T D).map (X := R) (Y := R) (fun j => 𝟙 (R j)) = 𝟙 _ :=
    (FiniteTensor.functorial _ D (AssAlg.Model.shape _) R R R (fun _ => 𝟙 _) (fun _ => 𝟙 _)).1
  let e := (T D).perm (splitBlock f g k) A
  let l := (T D).split B
  change Function.Bijective (fun b : (T D).obj R ⟶ (show D from Z k) =>
    e.hom ≫ l.hom ≫ (T D).map (X := R) (Y := R) (fun j => 𝟙 (R j)) ≫ b)
  rw [hi]
  exact transportBij D (Z := Z k) e l

theorem resultMixed : Specs.JointFoundations.FND08.D04_04.resultMixed.{u,v} := by
  refine ⟨present, fun P _ q h => Operadic.coherentAlgebrasQuasicategory _ _ h, ?_⟩
  intro C _ _ _
  refine ⟨T C, AssAlg.Model.coh, AssAlg.Model.cuts, fun b => ⟨OneSided.Comparison.mixed C b⟩,
    D04.endomorphism C _ AssAlg.Model.coh C id, present (EndP C), ?_, fun P => ⟨D04.algebra _ _ _,all P _,reduce P _⟩⟩
  refine ⟨(present (EndP C)).operad, D04_03.discreteLiftsMixed (up.{v,u,max u v} (EndP C)) ?_⟩
  intro m n a X
  let U : Tuple (EndP C) m := ULift.down ∘ X
  let V : Tuple (EndP C) n := fun j => (T C).obj (fun i : Block.{max u v} a j => U (idx i))
  refine ⟨ULift.up ∘ V,fun j => 𝟙 (show C from V j),?_⟩
  intro k b W
  exact universality C a U b (ULift.down ∘ W)
end Tensor

theorem threeMixed : Specs.JointFoundations.FND08.D04_04.threeMixed.{u,v} := by
  obtain ⟨A,h,k⟩ := resultMixed.{u,v}
  refine ⟨@moduleProfile, @algebraProfile, assNullary, A Ass, A LM, A RM,
    fun {_} q hq => ⟨h Ass q hq,h LM q hq,h RM q hq⟩,?_⟩
  intro D _ _ _
  obtain ⟨T,c,H,S,l,B,m,r⟩ := k D
  exact ⟨T,c,H,S,l,B,m,(r Ass).2.2,(r LM).2.2,(r RM).2.2⟩

theorem result : Specs.JointFoundations.FND08.D04_04.result.{u} :=
  resultMixed.{u,u}

theorem three : Specs.JointFoundations.FND08.D04_04.three.{u} :=
  threeMixed.{u,u}

end JointFoundations.FND08.D04_04
