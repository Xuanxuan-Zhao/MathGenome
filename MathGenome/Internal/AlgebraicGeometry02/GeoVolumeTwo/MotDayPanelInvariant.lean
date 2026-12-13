import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPanelInvariant
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMovingOutputs
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFlagPaths
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayPrismOrder
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayProjectionHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOutputDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayPanelCorrection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDaySlotRealization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveHorn
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations

/-!
# Coherent choices for the monoidal extension

We extend the time horn over the whole nerve of finite pointed sets.
The graded construction below uses the order on nondegenerate simplices of
the prism. In a layer we choose the value on a shared face once, together
with all its incident extensions. For a family of inert projections this is
the simultaneous lifting problem solved by `Graded.projectionHorns`.
The resulting diagram allows the space of choices to project by the identity.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Live
open Mot

/-- A pointed arity with a choice of the inputs feeding a later output. -/
structure Marked : Type (v+1) where
  base : PointedArity.{v+1}
  mask : base ⟶ (⟨1⟩ : PointedArity.{v+1})

instance : Category.{0} Marked.{v} where
  Hom a b := {f : a.base ⟶ b.base // f ≫ b.mask = a.mask}
  id a := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.val ≫ g.val, by rw [Category.assoc,g.property,f.property]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def forget : Marked.{v} ⥤ PointedArity.{v+1} where
  obj a := a.base
  map f := f.val

variable {a b c : Marked.{v}}
abbrev inputs (a : Marked.{v}) := Core.block (r := a.base.size) (k := 1) a.mask 0
abbrev number (a : Marked.{v}) := Fintype.card (inputs a)
def index (a : Marked.{v}) := Fintype.equivFin (inputs a)

def project (a : Marked.{v}) : a.base ⟶ (⟨number a⟩ : PointedArity.{v+1}) :=
  fun i => if h : a.mask i = some 0 then some (index a ⟨i,h⟩) else none

def includeInputs (a : Marked.{v}) : (⟨number a⟩ : PointedArity.{v+1}) ⟶ a.base :=
  fun i => some ((index a).symm i).val

lemma projected (a : Marked.{v}) (i : inputs a) :
    project a i.val = some (index a i) := by
  simp [project,i.property]

lemma section_project (a : Marked.{v}) : includeInputs a ≫ project a = 𝟙 _ := by
  funext i
  change project a ((index a).symm i).val = some i
  rw [projected,Equiv.apply_symm_apply]

instance (a : Marked.{v}) : Epi (project a) where
  left_cancellation f g w := by
    simpa only [← Category.assoc,section_project,Category.id_comp] using
      congrArg (includeInputs a ≫ ·) w

def step (f : a ⟶ b) := includeInputs a ≫ f.val ≫ project b

lemma natural (f : a ⟶ b) : f.val ≫ project b = project a ≫ step f := by
  funext i
  change (f.val i).bind (project b) = (project a i).bind (step f)
  by_cases h : a.mask i = some 0
  · rw [projected a (⟨i,h⟩ : inputs a)]
    change _ = (f.val ((index a).symm (index a ⟨i,h⟩)).val).bind (project b)
    rw [Equiv.symm_apply_apply]
  · have w := congrFun f.property i
    change (f.val i).bind b.mask = a.mask i at w
    simp only [project,dite_eq_right h,Option.bind_none]
    cases e : f.val i with
    | none => rfl
    | some j =>
      rw [e] at w
      change b.mask j = _ at w
      simp [project,w,h]

def selected : Marked.{v} ⥤ PointedArity.{v+1} where
  obj a := ⟨number a⟩
  map f := step f
  map_id a := by
    apply (cancel_epi (project a)).mp
    rw [← natural]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp f g := by
    apply (cancel_epi (project _)).mp
    rw [← natural,← Category.assoc,← natural,Category.assoc,← natural]
    exact Category.assoc _ _ _

def projection : forget.{v} ⟶ selected where
  app a := project a
  naturality _ _ f := natural f

lemma active (f : a ⟶ b) (i : Fin (number a)) : ∃ j, step f i = some j := by
  let x := (index a).symm i
  have w := (congrFun f.property x.val).trans x.property
  change (f.val x.val).bind b.mask = some 0 at w
  change ∃ j, (f.val x.val).bind (project b) = some j
  cases e : f.val x.val with
  | none => rw [e] at w; contradiction
  | some y =>
    rw [e] at w
    exact ⟨_,projected b ⟨y,w⟩⟩


def level (a : Marked.{v}) : Fin 2 → PointedArity.{v+1}
  | 0 => a.base
  | 1 => selected.obj a

def cross (f : a ⟶ b) : ∀ (i j : Fin 2), i ≤ j → (level a i ⟶ level b j)
  | 0, 0, _ => f.val
  | 0, 1, _ => f.val ≫ project b
  | 1, 0, h => False.elim (by omega)
  | 1, 1, _ => selected.map f

lemma cross_id (a : Marked.{v}) (i : Fin 2) : cross (𝟙 a) i i le_rfl = 𝟙 _ := by
  fin_cases i
  · rfl
  · exact selected.map_id a

lemma cross_comp (f : a ⟶ b) (g : b ⟶ c) (i j k : Fin 2) (p : i ≤ j) (q : j ≤ k) :
    cross (f ≫ g) i k (p.trans q) = cross f i j p ≫ cross g j k q := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk] at p q <;> try contradiction
  · rfl
  · exact Category.assoc f.val g.val (project c)
  · change (f.val ≫ g.val) ≫ project c = (f.val ≫ project b) ≫ step g
    rw [Category.assoc,natural g,Category.assoc]
  · exact selected.map_comp f g

def interpolate {m : SimplexCategoryᵒᵖ} (x : (nerve Marked.{v}).obj m) (t : Δ[1].obj m) :
    Transitions.base.{v}.obj m where
  obj i := level (x.obj i) (SSet.stdSimplex.asOrderHom t i)
  map {i j} e := cross (x.map e) _ _ ((SSet.stdSimplex.asOrderHom t).monotone (leOfHom e))
  map_id i := by erw [x.map_id i]; exact cross_id _ _
  map_comp e d := by erw [x.map_comp e d]; exact cross_comp _ _ _ _ _ _ _

def cylinder : nerve Marked.{v} ⊗ Δ[1] ⟶ Transitions.base.{v} where
  app _ := ↾fun x => interpolate x.1 x.2
  naturality _ _ _ := rfl

open SSet in
lemma cylinder_zero : ι₀ ≫ cylinder.{v} = nerveMap forget := rfl
open SSet in
lemma cylinder_one : ι₁ ≫ cylinder.{v} = nerveMap selected := rfl

open SSet
variable {m n : SimplexCategory}
abbrev Chain (m : SimplexCategory) := Fin (m.len+1) ⥤ PointedArity.{v+1}
abbrev last (m : SimplexCategory) := Fin.last m.len
abbrev Mask (x : Chain.{v} m) := x.obj (last m) ⟶ (⟨1⟩ : PointedArity.{v+1})

def atVertex (x : Chain.{v} m) (d : Mask x) (i : Fin (m.len+1)) :=
  x.map (homOfLE (Fin.le_last i)) ≫ d

lemma pull (x : Chain.{v} m) (d : Mask x) {i j : Fin (m.len+1)} (e : i ⟶ j) :
    x.map e ≫ atVertex x d j = atVertex x d i := by
  rw [atVertex,← Category.assoc,← x.map_comp]
  rfl

def mark (x : Chain.{v} m) (d : Mask x) : Fin (m.len+1) ⥤ Marked.{v} where
  obj i := ⟨x.obj i, atVertex x d i⟩
  map e := ⟨x.map e,pull x d e⟩
  map_id i := Subtype.ext (x.map_id i)
  map_comp f g := Subtype.ext (x.map_comp f g)

lemma mark_forget (x : Chain.{v} m) (d : Mask x) :
    mark x d ⋙ forget = x := rfl

lemma mark_last (x : Chain.{v} m) (d : Mask x) : (mark x d).obj (last m) = ⟨_,d⟩ := by
  change Marked.mk _ (x.map (𝟙 _) ≫ d) = _
  rw [x.map_id,Category.id_comp]

def cut (x : Chain.{v} m) (α : n ⟶ m) : Chain.{v} n :=
  α.toOrderHom.monotone.functor ⋙ x

/-- When dropping the last vertex, the new mask can have any cardinality. -/
lemma mark_cut (x : Chain.{v} m) (d : Mask x) (α : n ⟶ m) :
    (nerve Marked).map α.op (mark x d) =
      mark (cut x α) (atVertex x d (α.toOrderHom (last n))) := by
  let y := cut x α
  let e : Mask y := atVertex x d (α.toOrderHom (last n))
  have h : (fun i => atVertex y e i) = (fun i => atVertex x d (α.toOrderHom i)) := by
    funext i
    exact pull x d (homOfLE (α.toOrderHom.monotone (Fin.le_last i)))
  let build (p : ∀ i, y.obj i ⟶ (⟨1⟩ : PointedArity.{v+1}))
      (hp : ∀ {i j} (f : i ⟶ j), y.map f ≫ p j = p i) : Fin (n.len+1) ⥤ Marked.{v} :=
    { obj i := ⟨y.obj i,p i⟩
      map f := ⟨y.map f,hp f⟩
      map_id i := Subtype.ext (y.map_id i)
      map_comp f g := Subtype.ext (y.map_comp f g) }
  have H (p q : ∀ i, y.obj i ⟶ (⟨1⟩ : PointedArity.{v+1})) (w : p = q)
      (hp : ∀ {i j} (f : i ⟶ j), y.map f ≫ p j = p i)
      (hq : ∀ {i j} (f : i ⟶ j), y.map f ≫ q j = q i) : build p hp = build q hq := by
    subst q; rfl
  exact H _ _ h.symm (fun f => pull x d (α.toOrderHom.monotone.functor.map f)) (pull y e)

variable {P Q : SSet.{v+1}}

def compare (D : Transitions.base ⊗ P ⟶ Categories.{v}) :
    (nerve Marked ⊗ Δ[1]) ⊗ P ⟶ Categories.{v} := (cylinder ▷ P) ≫ D

lemma compare_zero (D : Transitions.base ⊗ P ⟶ Categories.{v}) :
    (ι₀ ▷ P) ≫ compare D = (nerveMap forget ▷ P) ≫ D := rfl

lemma compare_one (D : Transitions.base ⊗ P ⟶ Categories.{v}) :
    (ι₁ ▷ P) ≫ compare D = (nerveMap selected ▷ P) ≫ D := rfl

lemma compare_pre (D : Transitions.base ⊗ P ⟶ Categories.{v}) (i : Q ⟶ P) :
    compare ((Transitions.base ◁ i) ≫ D) = ((nerve Marked ⊗ Δ[1]) ◁ i) ≫ compare D := rfl

def panel (D : Transitions.base ⊗ P ⟶ Categories.{v}) (x : Chain.{v} m) (d : Mask x)
    (t : Δ[1].obj (Opposite.op m)) (p : P.obj (Opposite.op m)) :=
  (compare D).app _ ((mark x d,t),p)

lemma panel_cut (D : Transitions.base ⊗ P ⟶ Categories.{v}) (x : Chain.{v} m) (d : Mask x)
    (t : Δ[1].obj (Opposite.op m)) (p : P.obj (Opposite.op m)) (α : n ⟶ m) :
    Categories.map α.op (panel D x d t p) =
      panel D (cut x α) (atVertex x d (α.toOrderHom (last n)))
        (Δ[1].map α.op t) (P.map α.op p) := by
  unfold panel
  erw [← NatTrans.naturality_apply (compare D) α.op]
  exact congrArg (fun z => (compare D).app _ ((z,Δ[1].map α.op t),P.map α.op p))
    (mark_cut x d α)

end GeoVolumeTwo.MotDay.Restriction.Live

namespace GeoVolumeTwo.MotDay.Restriction.Slot
open Mot Operations Invariance SSet
variable {A P D U T : SSet.{v}}

def Lift (y : A ⟶ P) (D : SSet.{v}) (r : ℕ) (i : U ⟶ T) : Prop :=
  ∀ (a : U ⟶ source.{u,v} P D r) (b : T ⟶ target A D r)
    (H : U ⟶ Mapping Δ[1] (target A D r)),
    H ≫ evalAt _ 1 0 = a ≫ Core.induced (restriction.{u,v} y D r) →
    H ≫ evalAt _ 1 1 = i ≫ b →
    ∃ (d : T ⟶ source.{u,v} P D r) (K : T ⟶ Mapping Δ[1] (target A D r)),
      i ≫ d = a ∧ i ≫ K = H ∧ K ≫ evalAt _ 1 0 = d ≫ Core.induced (restriction.{u,v} y D r) ∧
      K ≫ evalAt _ 1 1 = b

lemma arity_collapse (r : ℕ) : Core.arity (Transitions.collapse r) 0 = r := by
  let e : Core.block (Transitions.collapse r) 0 ≃ Fin r :=
    { toFun := Subtype.val
      invFun := fun j => ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin r)

/-- Use a single live output. The marked chain need not have any live input. -/
lemma lift [D.Quasicategory]
    (y : A ⟶ P) (hy : ∀ r, CategoricalEquivalence (restriction.{u,v} y D r))
    (r : ℕ) (i : U ⟶ T) [Mono i] : Lift.{u,v} y D r i := by
  rw [← arity_collapse r]
  intro a b H s t
  obtain ⟨d,K,w,z,l,h⟩ := Invariance.compareOutputs y hy i (Transitions.collapse r)
    (fun j => Fin.cases a (fun k => Fin.elim0 k) j)
    (fun j => Fin.cases b (fun k => Fin.elim0 k) j)
    (fun j => Fin.cases H (fun k => Fin.elim0 k) j)
    (by intro j; fin_cases j; exact s) (by intro j; fin_cases j; exact t)
  exact ⟨d 0,K 0,w 0,z 0,l 0,h 0⟩

open FlagAction
variable {n : SimplexCategory} {r : ℕ} {i j : Index n}

/-- Read an action in coordinates only after restricting the *whole*
chain to the selected inputs. This keeps all flag simplices. -/
def read (X : Simplex.{v} n) (i j : Index n)
    (s : power A r ⟶ (X.ob i).val) (t : (X.ob j).val ⟶ D) :
    Core.flags i j ⟶ target A D r :=
  actions X i j ≫ Core.induced ((MonoidalClosed.pre s).app _ ≫ (ihom _).map t)

lemma read_restrict (X : Simplex.{v} n) {l : SimplexCategory} (α : l ⟶ n)
    (a b : Index l) (s : power A r ⟶ (X.ob (α.toOrderHom a)).val)
    (t : (X.ob (α.toOrderHom b)).val ⟶ D) :
    read (X.restrict α) a b s t = reindex α a b ≫ read X _ _ s t := rfl

open Live
variable {Q R : SSet.{v+1}}
def selectedPanel (B : Transitions.base ⊗ R ⟶ Categories.{v}) (x : Chain.{v} n) (d : Mask x)
    (z : R.obj (Opposite.op n)) : Simplex.{v} n :=
  panel B x d (stdSimplex.const 1 1 _) z

lemma panel_one (B : Transitions.base ⊗ R ⟶ Categories.{v}) (x : Chain.{v} n) (d : Mask x)
    (z : R.obj (Opposite.op n)) :
    selectedPanel B x d z = B.app _ (mark x d ⋙ selected,z) := rfl

lemma panel_zero (B : Transitions.base ⊗ R ⟶ Categories.{v}) (x : Chain.{v} n) (d : Mask x)
    (z : R.obj (Opposite.op n)) :
    panel B x d (stdSimplex.const 1 0 _) z = B.app _ (x,z) := rfl

open Day MotMappingCore Mot.MappingCore Opposite
variable {F E : SymmetricMonoidal.{v}} (b : R ⟶ strong F E)

def prism (b : R ⟶ strong F E) := uncurry (uncurry (b ≫ forgetEndpoints _ _))

def simplex (b : R ⟶ strong F E) (x : Chain.{v} n) (t : n ⟶ ⦋1⦌) (z : R.obj (op n)) :
    Simplex.{v} n := (prism b).app _ (x,stdSimplex.objEquiv.symm t,z)

lemma atObject (x : Chain.{v} n) (t : n ⟶ ⦋1⦌) (z : R.obj (op n)) (a : Index n)
    (M : SymmetricMonoidal.{v}) (e : Fin 2)
    (h : (Transitions.base ◁ atEnd e R) ≫ prism b = fst Transitions.base R ≫ M.val)
    (ha : t.toOrderHom a = e) :
    ((simplex b x t z).ob a).val = value M.val (x.obj a).size := by
  let α := ⦋0⦌.const n a
  let p := R.map α.op z
  have ht : Δ[1].map α.op (stdSimplex.objEquiv.symm t) = stdSimplex.const 1 e (op ⦋0⦌) := by
    apply stdSimplex.ext
    intro i
    exact ha
  have hx : Transitions.base.map α.op x = nerveEquiv.symm (x.obj a) :=
    ComposableArrows.ext₀ rfl
  have w := NatTrans.naturality_apply (prism b) α.op
    (show (Transitions.base ⊗ (Δ[1] ⊗ R)).obj (op n) from (x,stdSimplex.objEquiv.symm t,z))
  change (prism b).app _ (Transitions.base.map α.op x,Δ[1].map α.op (stdSimplex.objEquiv.symm t),p) =
    Categories.map α.op (simplex b x t z) at w
  rw [ht,hx] at w
  have g := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (show (Transitions.base ⊗ R).obj (op ⦋0⦌) from (nerveEquiv.symm (x.obj a),p))
  exact congrArg underlying (w.symm.trans g)

def coordinate (x : Chain.{v} n) (t : n ⟶ ⦋1⦌) (z : R.obj (op n)) (i j : Index n)
    (hi : t.toOrderHom i = 0) (hj : t.toOrderHom j = 1) (o : Fin (x.obj j).size) :
    Core.flags i j ⟶ target (value F.val 1) (value E.val 1) (x.obj i).size :=
  read (simplex b x t z) i j
    (Transitions.chart F _ ≫ eqToHom (atObject b x t z i F 0
      ((prismEquiv R F.val E.val b).property.1) hi).symm)
    (eqToHom (atObject b x t z j E 1 ((prismEquiv R F.val E.val b).property.2) hj) ≫
      Mot.projection E.val _ o)

lemma simplex_cut {l : SimplexCategory} (x : Chain.{v} n) (t : n ⟶ ⦋1⦌)
    (z : R.obj (op n)) (α : l ⟶ n) :
    simplex b (cut x α) (α ≫ t) (R.map α.op z) = (simplex b x t z).restrict α := by
  let y : (Transitions.base ⊗ (Δ[1] ⊗ R)).obj (op n) := (x,stdSimplex.objEquiv.symm t,z)
  have w := NatTrans.naturality_apply (prism b) α.op y
  have e : (Transitions.base ⊗ (Δ[1] ⊗ R)).map α.op y =
      (cut x α,stdSimplex.objEquiv.symm (α ≫ t),R.map α.op z) := rfl
  rw [e] at w
  exact w

private lemma read_equal {B C : SSet.{v}} (X Y : Simplex.{v} n) (e : X = Y)
    (i j : Index n) (s : power A r ⟶ B) (t : C ⟶ D)
    (a : (X.ob i).val = B) (c : (X.ob j).val = C)
    (a' : (Y.ob i).val = B) (c' : (Y.ob j).val = C) :
    read X i j (s ≫ eqToHom a.symm) (eqToHom c ≫ t) =
      read Y i j (s ≫ eqToHom a'.symm) (eqToHom c' ≫ t) := by
  subst Y
  rfl

lemma coordinate_cut {l : SimplexCategory} (x : Chain.{v} n) (t : n ⟶ ⦋1⦌)
    (z : R.obj (op n)) (α : l ⟶ n) (a c : Index l)
    (ha : t.toOrderHom (α.toOrderHom a) = 0) (hc : t.toOrderHom (α.toOrderHom c) = 1)
    (o : Fin (x.obj (α.toOrderHom c)).size) :
    coordinate b (cut x α) (α ≫ t) (R.map α.op z) a c ha hc o =
      reindex α a c ≫ coordinate b x t z _ _ ha hc o := by
  unfold coordinate
  exact read_equal _ _ (simplex_cut b x t z α) a c
    (Transitions.chart F _) (Mot.projection E.val _ o)
    (atObject b _ _ _ a F 0 (prismEquiv R F.val E.val b).property.1 ha)
    (atObject b _ _ _ c E 1 (prismEquiv R F.val E.val b).property.2 hc)
    (atObject b x t z _ F 0 (prismEquiv R F.val E.val b).property.1 ha)
    (atObject b x t z _ E 1 (prismEquiv R F.val E.val b).property.2 hc)

lemma coordinate_pre (g : Q ⟶ R) (x : Chain.{v} n) (t : n ⟶ ⦋1⦌)
    (z : Q.obj (op n)) (a c : Index n) (ha : t.toOrderHom a = 0) (hc : t.toOrderHom c = 1)
    (o : Fin (x.obj c).size) :
    coordinate (g ≫ b) x t z a c ha hc o =
      coordinate b x t (g.app _ z) a c ha hc o := by
  have e : simplex (g ≫ b) x t z = simplex b x t (g.app _ z) := by
    have w : prism (g ≫ b) = (Transitions.base ◁ (Δ[1] ◁ g)) ≫ prism b := by
      rw [prism,Category.assoc,uncurry_natural_left,uncurry_natural_left]
      rfl
    unfold simplex
    rw [w]
    rfl
  exact read_equal _ _ e a c (Transitions.chart F _) (Mot.projection E.val _ o)
    (atObject (g ≫ b) x t z a F 0 (prismEquiv Q F.val E.val (g ≫ b)).property.1 ha)
    (atObject (g ≫ b) x t z c E 1 (prismEquiv Q F.val E.val (g ≫ b)).property.2 hc)
    (atObject b x t _ a F 0 (prismEquiv R F.val E.val b).property.1 ha)
    (atObject b x t _ c E 1 (prismEquiv R F.val E.val b).property.2 hc)


/-- One inverse on the entire core in every arity. Its comparison is
simplicial, so it can be used simultaneously on all projected chains. -/
structure Choices (y : A ⟶ P) (D : SSet.{v}) where
  extend : ∀ r, target A D r ⟶ source.{u,v} P D r
  path : ∀ r, target A D r ⟶ Mapping Δ[1] (target A D r)
  start : ∀ r, path r ≫ evalAt _ 1 0 = extend r ≫ Core.induced (restriction.{u,v} y D r)
  stop : ∀ r, path r ≫ evalAt _ 1 1 = 𝟙 _

def empty (X Y : SSet.{v}) : (⊥ : X.Subcomplex).toSSet ⟶ Y where
  app _ := ↾fun s => False.elim s.property
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.property

lemma empty_ext {X Y : SSet.{v}} (a b : (⊥ : X.Subcomplex).toSSet ⟶ Y) : a = b := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  exact False.elim x.property

theorem choices [D.Quasicategory]
    (y : A ⟶ P) (hy : ∀ r, CategoricalEquivalence (restriction.{u,v} y D r)) :
    Nonempty (Choices.{u,v} y D) := by
  choose d K _ _ s t using fun r =>
    lift y hy r (⊥ : (target A D r).Subcomplex).ι (empty _ _) (𝟙 _)
      (empty _ _) (empty_ext _ _) (empty_ext _ _)
  exact ⟨⟨d,K,s,t⟩⟩

variable {G : SymmetricMonoidal.{v}} {f : value F.val 1 ⟶ value G.val 1}

def extendAt (L : Choices.{u,v} f (value E.val 1))
    (x : Chain.{v} n) (t : n ⟶ ⦋1⦌) (z : R.obj (op n)) (i j : Index n)
    (hi : t.toOrderHom i = 0) (hj : t.toOrderHom j = 1) (o : Fin (x.obj j).size) :=
  coordinate b x t z i j hi hj o ≫ L.extend _

lemma extendAt_cut (L : Choices.{u,v} f (value E.val 1)) {l : SimplexCategory}
    (x : Chain.{v} n) (t : n ⟶ ⦋1⦌) (z : R.obj (op n)) (α : l ⟶ n) (a c : Index l)
    (ha : t.toOrderHom (α.toOrderHom a) = 0) (hc : t.toOrderHom (α.toOrderHom c) = 1)
    (o : Fin (x.obj (α.toOrderHom c)).size) :
    extendAt b L (cut x α) (α ≫ t) (R.map α.op z) a c ha hc o =
      reindex α a c ≫ extendAt b L x t z _ _ ha hc o :=
  congrArg (· ≫ L.extend _) (coordinate_cut b x t z α a c ha hc o)

lemma extendAt_pre (L : Choices.{u,v} f (value E.val 1))
    (g : Q ⟶ R) (x : Chain.{v} n) (t : n ⟶ ⦋1⦌)
    (z : Q.obj (op n)) (a c : Index n) (ha : t.toOrderHom a = 0) (hc : t.toOrderHom c = 1)
    (o : Fin (x.obj c).size) :
    extendAt (g ≫ b) L x t z a c ha hc o =
      extendAt b L x t (g.app _ z) a c ha hc o :=
  congrArg (· ≫ L.extend _) (coordinate_pre b g x t z a c ha hc o)

lemma extendAt_comparison (L : Choices.{u,v} f (value E.val 1)) (x : Chain.{v} n)
    (t : n ⟶ ⦋1⦌) (z : R.obj (op n)) (i j : Index n)
    (hi : t.toOrderHom i = 0) (hj : t.toOrderHom j = 1) (o : Fin (x.obj j).size) :
    let B := coordinate b x t z i j hi hj o
    (B ≫ L.path _) ≫ evalAt _ 1 0 =
      extendAt b L x t z i j hi hj o ≫ Core.induced (restriction.{u,v} f (value E.val 1) _) ∧
    (B ≫ L.path _) ≫ evalAt _ 1 1 = B := by
  dsimp only [extendAt]
  rw [Category.assoc,L.start,Category.assoc,Category.assoc,L.stop,Category.comp_id]
  exact ⟨rfl,rfl⟩

end GeoVolumeTwo.MotDay.Restriction.Slot

namespace GeoVolumeTwo.MotDay.Restriction.Matching
open Mot MotMappingCore Operations Invariance SSet Opposite
universe w
variable {A P D T V : SSet.{v}} {r : ℕ} (y : A ⟶ P)
abbrev test (D : SSet.{v}) (r : ℕ) := Core.induced (restriction.{u,v} y D r)
abbrev compared (D : SSet.{v}) (r : ℕ) :=
  fiberProduct (test.{u,v} y D r) (evalAt _ 1 0)
abbrev dataMap (D : SSet.{v}) (r : ℕ) :=
  second (test.{u,v} y D r) (evalAt _ 1 0) ≫ evalAt _ 1 1

theorem trivial [D.Quasicategory]
    (hy : ∀ n, CategoricalEquivalence (restriction.{u,v} y D n)) (r : ℕ) :
    Mot.Kan.Trivial (dataMap.{u,v} y D r) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have w : a ≫ first _ _ ≫ test.{u,v} y D r = a ≫ second _ _ ≫ evalAt _ 1 0 := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    exact (a.app _ x).property
  obtain ⟨d,K,f,g,h,l⟩ := Slot.lift y hy r i (a ≫ first _ _) b
    (a ≫ second _ _) w.symm sq.w
  exact ⟨⟨pairOver d K h.symm,over_ext f g,l⟩⟩

variable {I : Type w} (U : I → SSet.{v}) (ι : ∀ i, U i ⟶ T)

/-- The prescribed pieces may be indexed redundantly and may include
degenerate parameterizations of faces. -/
def covered : T.Subcomplex where
  obj m := {x | ∃ i z, (ι i).app m z = x}
  map := by
    rintro m n α _ ⟨i,z,rfl⟩
    exact ⟨i,_,NatTrans.naturality_apply _ _ _⟩

def agree (a : ∀ i, U i ⟶ V) : Prop :=
  ∀ m i j (x : (U i).obj m) (z : (U j).obj m),
    (ι i).app m x = (ι j).app m z → (a i).app m x = (a j).app m z

def pack (i : I) : U i ⟶ (covered U ι).toSSet where
  app m := ↾fun z => ⟨(ι i).app m z,i,z,rfl⟩
  naturality := by
    intro m n α
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (NatTrans.naturality_apply _ _ _)

lemma descend (a : ∀ i, U i ⟶ V) (e : agree U ι a) :
    ∃ g : (covered U ι).toSSet ⟶ V, ∀ i, pack U ι i ≫ g = a i := by
  have h (m) (x : (covered U ι).toSSet.obj m) : ∃ i z, (ι i).app m z = x.val := x.property
  choose i z w using h
  let g : (covered U ι).toSSet ⟶ V := {
    app m := ↾fun x => (a (i m x)).app m (z m x)
    naturality := by
      intro m n α
      apply ConcreteCategory.hom_ext
      intro x
      let t := (covered U ι).toSSet.map α x
      change (a (i n t)).app n (z n t) = V.map α ((a (i m x)).app _ (z m x))
      rw [← NatTrans.naturality_apply]
      apply e
      rw [NatTrans.naturality_apply,w,w]
      rfl }
  refine ⟨g,fun j => ?_⟩
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  exact e m _ j _ x (w m ((pack U ι j).app m x))

theorem fill {S : SSet.{v}} (p : V ⟶ S) (hp : Mot.Kan.Trivial p) (b : T ⟶ S)
    (a : ∀ i, U i ⟶ V) (e : agree U ι a) (h : ∀ i, a i ≫ p = ι i ≫ b) :
    ∃ d : T ⟶ V, d ≫ p = b ∧ ∀ i, ι i ≫ d = a i := by
  obtain ⟨g,w⟩ := descend U ι a e
  have sq : CommSq g (covered U ι).ι p b := by
    constructor
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨x,i,z,rfl⟩
    have t := h i
    rw [← w] at t
    exact ConcreteCategory.congr_hom (NatTrans.congr_app t m) z
  have : HasLiftingProperty (covered U ι).ι p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨sq.lift,sq.fac_right,fun i => ?_⟩
  exact (congrArg (pack U ι i ≫ ·) sq.fac_left).trans (w i)

open Day Live FlagAction Slot
variable {F G E : SymmetricMonoidal.{v}} {R : SSet.{v+1}} {n : SimplexCategory}

/-- Relative comparison on the entire active chain obtained by following a
mask backwards. The input includes arbitrary overlapping prescriptions,
and the resulting operation and comparison restrict to all of them. -/
theorem fillSelected
    (f : value F.val 1 ⟶ value G.val 1)
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ r, CategoricalEquivalence (restriction.{u,v} f D r))
    (he : Presentable.{v,u} (value E.val 1))
    (b : R ⟶ strong F E) (x : Chain.{v} n) (d : Mask x) (t : n ⟶ ⦋1⦌)
    (z : R.obj (op n)) (i j : Index n) (hi : t.toOrderHom i = 0) (hj : t.toOrderHom j = 1)
    (o : Fin (number ((mark x d).obj j)))
    (inc : ∀ a, U a ⟶ Core.flags i j)
    (piece : ∀ a, U a ⟶ compared.{u,v} f (value E.val 1) (number ((mark x d).obj i)))
    (eq : agree U inc piece)
    (over : ∀ a, piece a ≫ dataMap f _ _ =
      inc a ≫ Slot.coordinate b (mark x d ⋙ selected) t z i j hi hj o) :
    ∃ L : Core.flags i j ⟶ compared.{u,v} f (value E.val 1) (number ((mark x d).obj i)),
      L ≫ dataMap f _ _ = Slot.coordinate b (mark x d ⋙ selected) t z i j hi hj o ∧
      ∀ a, inc a ≫ L = piece a := by
  obtain ⟨κ,hκ⟩ := he.1
  have : (value E.val 1).Quasicategory := hκ.1
  exact fill U inc _ (trivial f (hy _ he.2) _) _ piece eq over

end GeoVolumeTwo.MotDay.Restriction.Matching

namespace GeoVolumeTwo.MotDay.Restriction.Live
open Mot Operations
variable {n : SimplexCategory} (x : Chain.{v} n) (o : Fin (x.obj (last n)).size)

def output : Mask x := inert _ o

def tailMap (i : Index n) : Fin (x.obj i).size → Option (Fin (x.obj (last n)).size) :=
  x.map (homOfLE (Fin.le_last i))

lemma feeds (i : Index n) (a : Fin (x.obj i).size) :
    atVertex x (output x o) i a = some 0 ↔ tailMap x i a = some o := by
  change (tailMap x i a).bind (inert _ o) = some 0 ↔ _
  cases e : tailMap x i a with
  | none => simp
  | some j => by_cases h : j = o <;> simp [inert,h]

abbrev branch (i : Index n) := (mark x (output x o)).obj i

def blockEquiv (i : Index n) : inputs (branch x o i) ≃ Core.block (tailMap x i) o where
  toFun j := ⟨j.val,(feeds x o i j.val).mp j.property⟩
  invFun j := ⟨j.val,(feeds x o i j.val).mpr j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reorder (i : Index n) : Fin (number (branch x o i)) ≃ Fin (Core.arity (tailMap x i) o) :=
  ((index (branch x o i)).symm.trans (blockEquiv x o i)).trans (Fintype.equivFin _)

lemma number_eq (i : Index n) :
    number (branch x o i) = Core.arity (tailMap x i) o :=
  Fintype.card_congr (blockEquiv x o i)

def chosen (i : Index n) : Fin (number (branch x o i)) → Fin (x.obj i).size :=
  fun j => ((index (branch x o i)).symm j).val

lemma select_eq (A : SSet.{v}) (i : Index n) :
    Core.select A (tailMap x i) o ≫ Operations.reindex A (reorder x o i) =
      Operations.reindex A (chosen x o i) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  funext j
  change s ((Fintype.equivFin (Core.block (tailMap x i) o)).symm
    (Fintype.equivFin _ (blockEquiv x o i ((index _).symm j)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma chosen_feeds (i : Index n) (j : Fin (number (branch x o i))) :
    tailMap x i (chosen x o i j) = some o :=
  (feeds x o i _).mp ((index _).symm j).property

lemma last_chosen (j : Fin (number (branch x o (last n)))) :
    chosen x o (last n) j = o := by
  have h := chosen_feeds x o (last n) j
  change x.map (𝟙 _) _ = some o at h
  rw [x.map_id] at h
  exact Option.some.inj h

def finalOutput : Fin (number (branch x o (last n))) :=
  index _ ⟨o,(feeds x o (last n) o).mpr (by
    change x.map (𝟙 _) o = some o
    rw [x.map_id]
    rfl)⟩

lemma uniqueOutput (j : Fin (number (branch x o (last n)))) : j = finalOutput x o := by
  apply (index (branch x o (last n))).symm.injective
  apply Subtype.ext
  rw [finalOutput,Equiv.symm_apply_apply]
  exact last_chosen x o j

lemma active_tail (i : Index n) (j : Fin (number (branch x o i))) :
    (mark x (output x o) ⋙ selected).map (homOfLE (Fin.le_last i)) j =
      some (finalOutput x o) := by
  obtain ⟨k,h⟩ := active ((mark x (output x o)).map (homOfLE (Fin.le_last i))) j
  exact h.trans (congrArg some (uniqueOutput x o k))

end GeoVolumeTwo.MotDay.Restriction.Live

namespace GeoVolumeTwo.MotDay.Restriction.Live
open Mot Operations
variable {a b c : Marked.{v}} (f : a ⟶ b)

def original (a : Marked.{v}) (i : Fin (number a)) : Fin a.base.size :=
  ((index a).symm i).val

lemma inj (a : Marked.{v}) : Function.Injective (original a) :=
  Subtype.val_injective.comp (index a).symm.injective

/-- After restricting to live arguments, the inclusions also commute.
No naturality of the inclusions is asserted for changes of mask. -/
lemma include_natural : includeInputs a ≫ f.val = step f ≫ includeInputs b := by
  funext i
  change f.val (original a i) = (step f i).bind (includeInputs b)
  have h := (congrFun f.property (original a i)).trans ((index a).symm i).property
  change (f.val (original a i)).bind b.mask = some 0 at h
  change _ = ((f.val (original a i)).bind (project b)).bind (includeInputs b)
  cases e : f.val (original a i) with
  | none => rw [e] at h; contradiction
  | some j =>
    rw [e] at h
    change some j = (project b j).bind (includeInputs b)
    rw [projected b (⟨j,h⟩ : inputs b)]
    change _ = some ((index b).symm (index b ⟨j,h⟩)).val
    rw [Equiv.symm_apply_apply]

lemma step_iff (i : Fin (number a)) (j : Fin (number b)) :
    step f i = some j ↔ f.val (original a i) = some (original b j) := by
  have h := congrFun (include_natural f) i
  change f.val (original a i) = (step f i).bind (includeInputs b) at h
  obtain ⟨k,w⟩ := active f i
  rw [h,w]
  change some k = some j ↔ some (original b k) = some (original b j)
  simp only [Option.some.injEq,(inj b).eq_iff]

abbrev fiber (j : Fin (number b)) :=
  Core.block (r := a.base.size) (k := b.base.size) f.val (original b j)

def locate (j : Fin (number b)) (i : fiber f j) : Fin (number a) :=
  index a ⟨i.val,by
    refine (congrFun f.property i.val).symm.trans ?_
    change (f.val i.val).bind b.mask = some 0
    rw [i.property]
    exact ((index b).symm j).property⟩

lemma original_locate (j : Fin (number b)) (i : fiber f j) :
    original a (locate f j i) = i.val := by
  simp [original,locate]

lemma step_locate (j : Fin (number b)) (i : fiber f j) :
    step f (locate f j i) = some j := by
  rw [step_iff,original_locate]
  exact i.property

def partition : (Σ j, fiber f j) ≃ Fin (number a) :=
  Equiv.ofBijective (fun p => locate f p.1 p.2) (by
    constructor
    · rintro ⟨j,i⟩ ⟨k,l⟩ h
      change locate f j i = locate f k l at h
      have e := congrArg (fun z => step f z) h
      rw [step_locate,step_locate] at e
      obtain rfl := Option.some.inj e
      have e := congrArg (original a) h
      rw [original_locate,original_locate] at e
      rw [show i = l from Subtype.ext e]
    · intro i
      obtain ⟨j,h⟩ := active f i
      refine ⟨⟨j,original a i,(step_iff f i j).mp h⟩, (inj a) ?_⟩
      exact original_locate _ _ _)

abbrev width (j : Fin (number b)) := Fintype.card (fiber f j)
def position (j : Fin (number b)) (i : Fin (width f j)) :=
  locate f j ((Fintype.equivFin (fiber f j)).symm i)

lemma position_inj (j : Fin (number b)) : Function.Injective (position f j) := by
  intro i k h
  have w := congrArg (original a) h
  simp only [position,original_locate] at w
  exact (Fintype.equivFin _).symm.injective (Subtype.ext w)

lemma position_disjoint (j k : Fin (number b)) (h : j ≠ k)
    (i : Fin (width f j)) (l : Fin (width f k)) : position f j i ≠ position f k l := by
  intro e
  have w := congrArg (fun z => step f z) e
  simp only [position,step_locate,Option.some.injEq] at w
  exact h w

lemma position_cover (i : Fin (number a)) : ∃ j k, position f j k = i := by
  obtain ⟨⟨j,k⟩,rfl⟩ := (partition f).surjective i
  refine ⟨j,Fintype.equivFin _ k,?_⟩
  rw [position,Equiv.symm_apply_apply]
  rfl

lemma select_position (P : SSet.{v}) (j : Fin (number b)) :
    reindex P (original a) ≫ reindex P (position f j) =
      Core.select (r := a.base.size) (k := b.base.size) P f.val (original b j) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  funext i
  change x (original a (position f j i)) = _
  rw [position,original_locate]
  rfl

theorem composite_linear
    {P B D : SSet.{v}} {g : ∀ j, power P (width f j) ⟶ B} {h : power B (number b) ⟶ D}
    (hg : ∀ j, Linear.{u,v} (g j)) (hh : Linear.{u,v} h) :
    Linear.{u,v} (collect (fun j => reindex P (position f j) ≫ g j) ≫ h) :=
  Operations.linear_substitution (width f) (position f) (position_inj f) (position_disjoint f) (position_cover f) hg hh

def insert {P B D : SSet.{v}} (g : ∀ j, power P (width f j) ⟶ B)
    (h : power B (number b) ⟶ D) :=
  collect (fun j => reindex P (position f j) ≫ g j) ≫ h

lemma apply_insert {P B D : SSet.{v}}
    (g : ∀ j : Fin b.base.size, power P (Core.arity (r := a.base.size)
      (k := b.base.size) f.val j) ⟶ B) (h : power B (number b) ⟶ D) :
    reindex P (original a) ≫ insert f (fun j => g (original b j)) h =
      Transitions.assemble f.val g ≫ reindex B (original b) ≫ h := by
  rw [insert,← Category.assoc,← Category.assoc (Transitions.assemble _ _)]
  apply congrArg (· ≫ h)
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  funext j
  exact congrArg ((g (original b j)).app m) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (select_position f P j) m) x)

open Day Transitions

/-- At an interior cut the first leg is the tensor on G followed by the
second leg in E. Separate preservation descends to the selected block. -/
theorem mixed_insert
    (G E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1)
    (hg : Compatible.{u,v} G) (he : Compatible.{u,v} E) (hp : Relations.Preserves.{v,u} g) :
    Linear.{u,v} (insert f (fun j => operation G (width f j)) (mixed E g (number b))) ∧
    Linear.{u,v} (insert f (fun j => mixed E g (width f j)) (operation E (number b))) :=
  ⟨composite_linear f (fun j => operationLinear G hg (width f j)) (mixedLinear E g he hp _),
   composite_linear f (fun j => mixedLinear E g he hp (width f j)) (operationLinear E he _)⟩

end GeoVolumeTwo.MotDay.Restriction.Live
namespace GeoVolumeTwo.MotDay.Restriction.Selected
open Mot Mot.Day MotYonedaFree MotYonedaFree.Transport SSet Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k : ℕ}

local notation "M" => Unary.extensionModel (G := G) E p

/-- The two possible composites in a 112 or 122 triangle have the same
linearity test as the model when every input reaches the final output. -/
lemma composites
    (w : Unary.Models.{u,v} j f b p)
    (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin 1))
    (h : ∀ i, (φ i).bind ψ = some 0) :
    Active.condition.{u,v} G (value E.val 1) n (Named (move G.val φ ≫ M ψ)) ∧
    Active.condition.{u,v} G (value E.val 1) n (Named (M φ ≫ move E.val ψ)) := by
  have := valueQuasi E 1
  have base := Active.modelLinear.{u,v} w n
  unfold Active.condition at base ⊢
  rw [unnameNamed] at base
  rw [unnameNamed, unnameNamed]
  obtain ⟨a,c,_⟩ := w.2.2.2.2.2.1 φ ψ
  have e : (fun i => (φ i).bind ψ) = collapse n := funext h
  rw [e] at a c
  constructor
  · intro i t ht kt
    exact Invariance.preservesNatural (preNat (preNat a (chart G n)) t) (base i t ht kt)
  · intro i t ht kt
    exact Invariance.preservesNatural (preNat (preNat c (chart G n)) t) (base i t ht kt)

/-- Fill the prefixed simplex together with its missing face. In dimension
three the other two edges can pass through either of the two diagrams. -/
theorem fillPair (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    {m : ℕ} (hm : 3 ≤ m) (H : (Λ[m,0] : SSet) ⟶ Categories.{v})
    (i l : Fin (m+1)) (hi : i.val = 1) (hl : l.val = 2)
    (e : Active.hornEdge hm H 0 i (Fin.zero_le _) =
      diagonal (F := F) (G := G) j (some : Fin n → Option (Fin n)))
    (a : Monoidal.Realizes (Active.hornEdge hm H i (Fin.last m) (Fin.le_last _))
      (M (collapse n)))
    (tri : m = 3 → ∃ (k : ℕ) (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin 1)),
      (∀ t, (φ t).bind ψ = some 0) ∧
      ((Monoidal.Realizes (Active.hornEdge hm H i l (by omega)) (move G.val φ) ∧
        Monoidal.Realizes (Active.hornEdge hm H l (Fin.last m) (Fin.le_last _)) (M ψ)) ∨
       (Monoidal.Realizes (Active.hornEdge hm H i l (by omega)) (M φ) ∧
        Monoidal.Realizes (Active.hornEdge hm H l (Fin.last m) (Fin.le_last _)) (move E.val ψ)))) :
    ∃ σ : Δ[m] ⟶ Categories.{v}, H = (horn m 0).ι ≫ σ := by
  have := valueQuasi E 1
  obtain ⟨r,hr⟩ := diagonalExists (F := F) (G := G) j (some : Fin n → Option (Fin n))
  refine Active.pairedHorn.{u,v} hj (hy _ he.2 n) hr hm H i l hi hl (by rw [e]; exact hr)
    (Exists.choose_spec a).choose _ a (Active.modelLinear.{u,v} w n) ?_
  intro h
  obtain ⟨k,φ,ψ,d,vh⟩ := tri h
  have t := composites w φ ψ d
  rcases vh with ⟨q,s⟩ | ⟨q,s⟩
  · exact ⟨_,_,_,q,s,t.1⟩
  · exact ⟨_,_,_,q,s,t.2⟩

end GeoVolumeTwo.MotDay.Restriction.Selected

namespace GeoVolumeTwo.MotDay.Restriction.Selected
open Mot Mot.Day SSet

lemma compatibleFaces {X : SSet.{v}} (a b c : Δ[2] ⟶ X)
    (h₁ : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b)
    (h₂ : stdSimplex.δ 2 ≫ a = stdSimplex.δ 1 ≫ c)
    (h₃ : stdSimplex.δ 2 ≫ b = stdSimplex.δ 2 ≫ c) :
    ∃ H : (Λ[3,0] : SSet) ⟶ X,
      horn.ι 0 1 (by decide) ≫ H = a ∧ horn.ι 0 2 (by decide) ≫ H = b ∧
      horn.ι 0 3 (by decide) ≫ H = c := by
  let f : ∀ j : Fin 4, j ≠ 0 → (Δ[2] ⟶ X) :=
    fun j _ => if j = 1 then a else if j = 2 then b else c
  have h : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> first | contradiction | exact h₁ | exact h₂ | exact h₃
  exact ⟨h.desc,h.ι_desc 1 (by decide),h.ι_desc 2 (by decide),h.ι_desc 3 (by decide)⟩

open Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k : ℕ}

local notation "M" => Unary.extensionModel (G := G) E p

def edge (A : Δ[2] ⟶ Categories.{v}) (i : Fin 3) :=
  SSet.yonedaEquiv (stdSimplex.δ i ≫ A)

theorem tetrahedron (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin 1))
    (total : ∀ t, (φ t).bind ψ = some 0)
    (A B C : Δ[2] ⟶ Categories.{v})
    (ab : edge A 1 = edge B 1) (ac : edge A 2 = edge C 1) (bc : edge B 2 = edge C 2)
    (e : edge C 2 = Transitions.diagonal (F := F) (G := G) j (some : Fin n → Option (Fin n)))
    (a : Monoidal.Realizes (edge B 0) (M (collapse n)))
    (tri : (Monoidal.Realizes (edge C 0) (move G.val φ) ∧ Monoidal.Realizes (edge A 0) (M ψ)) ∨
           (Monoidal.Realizes (edge C 0) (M φ) ∧ Monoidal.Realizes (edge A 0) (move E.val ψ))) :
    ∃ (z : Δ[2] ⟶ Categories.{v}) (σ : Δ[3] ⟶ Categories.{v}),
      stdSimplex.δ 0 ≫ σ = z ∧ stdSimplex.δ 1 ≫ σ = A ∧ stdSimplex.δ 2 ≫ σ = B ∧
      stdSimplex.δ 3 ≫ σ = C ∧ edge z 0 = edge A 0 ∧ edge z 1 = edge B 0 ∧ edge z 2 = edge C 0 := by
  obtain ⟨H,ha,hb,hc⟩ := compatibleFaces A B C (SSet.yonedaEquiv.injective ab)
    (SSet.yonedaEquiv.injective ac) (SSet.yonedaEquiv.injective bc)
  have e01 : Active.hornEdge (by decide : 3 ≤ 3) H 0 1 (by decide) = edge C 2 := by
    rw [← hc,edge,← Category.assoc,SSet.yonedaEquiv_comp]
    apply congrArg (H.app _)
    apply Subtype.ext
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have e13 : Active.hornEdge (by decide : 3 ≤ 3) H 1 (Fin.last 3) (by decide) = edge B 0 := by
    rw [← hb,edge,← Category.assoc,SSet.yonedaEquiv_comp]
    apply congrArg (H.app _)
    apply Subtype.ext
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have e12 : Active.hornEdge (by decide : 3 ≤ 3) H 1 2 (by decide) = edge C 0 := by
    rw [← hc,edge,← Category.assoc,SSet.yonedaEquiv_comp]
    apply congrArg (H.app _)
    apply Subtype.ext
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have e23 : Active.hornEdge (by decide : 3 ≤ 3) H 2 (Fin.last 3) (by decide) = edge A 0 := by
    rw [← ha,edge,← Category.assoc,SSet.yonedaEquiv_comp]
    apply congrArg (H.app _)
    apply Subtype.ext
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  obtain ⟨σ,hσ⟩ := fillPair w hj he hy (by decide : 3 ≤ 3) H 1 2 rfl rfl
    (e01.trans e) (by rw [e13]; exact a) (fun _ => ⟨k,φ,ψ,total,by rw [e12,e23]; exact tri⟩)
  rw [hσ,horn.ι_ι_assoc] at ha hb hc
  refine ⟨_,σ,rfl,ha,hb,hc,?_,?_,?_⟩
  · rw [← ha,edge,edge,← Category.assoc,← Category.assoc]
    exact congrArg (fun t => SSet.yonedaEquiv (t ≫ σ)) (stdSimplex.δ_comp_δ (i := (0 : Fin 3)) (j := 0) (by decide)).symm
  · rw [← hb,edge,edge,← Category.assoc,← Category.assoc]
    exact congrArg (fun t => SSet.yonedaEquiv (t ≫ σ)) (stdSimplex.δ_comp_δ (i := (0 : Fin 3)) (j := 1) (by decide)).symm
  · rw [← hc,edge,edge,← Category.assoc,← Category.assoc]
    exact congrArg (fun t => SSet.yonedaEquiv (t ≫ σ)) (stdSimplex.δ_comp_δ (i := (0 : Fin 3)) (j := 2) (by decide)).symm
end GeoVolumeTwo.MotDay.Restriction.Selected

namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet CategoryTheory.Limits Mot
variable {X Y : SSet.{v}} {A : X.Subcomplex} {P : A.Pairing} [P.IsProper]
  (r : P.RankFunction ℕ)

abbrev Stage (d : ℕ) (Y : SSet.{v}) := (r.filtration d).toSSet ⟶ Y

theorem glue {d : ℕ} (q : Stage r d Y)
    (a : ∀ c : r.Cell d, Δ[c.dim+1] ⟶ Y)
    (e : ∀ c : r.Cell d, c.mapHorn ≫ q = c.horn.ι ≫ a c) :
    ∃ z : Stage r (d+1) Y,
      Subcomplex.homOfLE (r.filtration_monotone (Nat.le_succ d)) ≫ z = q ∧
      ∀ c : r.Cell d, c.mapToSucc ≫ z = a c := by
  let w := Sigma.desc a
  have sq : r.t d ≫ q = r.m d ≫ w := by
    apply Sigma.hom_ext
    intro c
    change c.ιSigmaHorn ≫ r.t d ≫ q = c.ιSigmaHorn ≫ r.m d ≫ w
    rw [c.ι_t_assoc,c.ι_m_assoc,e]
    simp [w,Subcomplex.Pairing.RankFunction.Cell.ιSigmaStdSimplex]
  let po := r.isPushout d
  refine ⟨po.desc q w sq,po.inl_desc _ _ _,fun c => ?_⟩
  rw [← c.ι_b,Category.assoc,po.inr_desc]
  simp [w,Subcomplex.Pairing.RankFunction.Cell.ιSigmaStdSimplex]

/-- Simultaneous horn attachment. The invariant may depend on the
entire earlier diagram, including comparisons chosen at lower ranks. -/
theorem assemble (g : A.toSSet ⟶ Y) (I : ∀ d, Stage r d Y → Prop)
    (init : I 0 (r.relativeCellComplex.isoBot.hom ≫ g))
    (fill : ∀ d (q : Stage r d Y), I d q →
      Subcomplex.homOfLE (r.le_filtration d) ≫ q = g →
      ∃ a : ∀ c : r.Cell d, Δ[c.dim+1] ⟶ Y,
        (∀ c : r.Cell d, c.mapHorn ≫ q = c.horn.ι ≫ a c) ∧
        ∀ z : Stage r (d+1) Y,
          Subcomplex.homOfLE (r.filtration_monotone (Nat.le_succ d)) ≫ z = q →
          (∀ c : r.Cell d, c.mapToSucc ≫ z = a c) → I (d+1) z) :
    ∃ s : X ⟶ Y, A.ι ≫ s = g ∧ ∀ d, I d ((r.filtration d).ι ≫ s) := by
  let R := r.relativeCellComplex
  let L (d : ℕ) := {q : Stage r d Y // I d q ∧ Subcomplex.homOfLE (r.le_filtration d) ≫ q = g}
  let first : L 0 := ⟨R.isoBot.hom ≫ g, init, by
    change R.isoBot.inv ≫ R.isoBot.hom ≫ g = g
    simp⟩
  have step (d : ℕ) (q : L d) : ∃ z : L (d+1),
      Subcomplex.homOfLE (r.filtration_monotone (Nat.le_succ d)) ≫ z.val = q.val := by
    obtain ⟨a,e,k⟩ := fill d q.val q.property.1 q.property.2
    obtain ⟨z,h,w⟩ := glue r q.val a e
    refine ⟨⟨z,k z h w,?_⟩,h⟩
    have eq := q.property.2
    rw [← h] at eq
    exact eq
  let q : ∀ d, L d := Nat.rec first (fun d t => (step d t).choose)
  have compat (d e : ℕ) (h : d ≤ e) :
      R.F.map (homOfLE h) ≫ (q e).val = (q d).val := by
    induction h with
    | refl => rfl
    | @step e h ih =>
      exact (congrArg (Subcomplex.homOfLE (r.filtration_monotone h) ≫ ·)
        (step e (q e)).choose_spec).trans ih
  let C : Cocone R.F :=
    { pt := Y
      ι := { app := fun d => (q d).val
             naturality := fun d e f => (compat d e (leOfHom f)).trans (Category.comp_id _).symm } }
  let s : X ⟶ Y := R.isColimit.desc C
  have fac (d : ℕ) : (r.filtration d).ι ≫ s = (q d).val := R.isColimit.fac C d
  refine ⟨s,?_,fun d => by rw [fac]; exact (q d).property.1⟩
  change Subcomplex.homOfLE (r.le_filtration 0) ≫ (r.filtration 0).ι ≫ s = g
  rw [fac]
  exact (q 0).property.2

/-- For the horn times a standard arity simplex it suffices to solve
the outer horns. Each inner step is supplied by quasicategory filling. -/
theorem reduce [Y.Quasicategory] (g : A.toSSet ⟶ Y)
    (last : ∀ d (c : r.Cell d), c.index ≠ Fin.last _)
    (outer : ∀ d (q : Stage r d Y), Subcomplex.homOfLE (r.le_filtration d) ≫ q = g →
      ∀ c : r.Cell d, c.index = 0 →
        ∃ a : Δ[c.dim+1] ⟶ Y, c.mapHorn ≫ q = c.horn.ι ≫ a) :
    ∃ s : X ⟶ Y, A.ι ≫ s = g := by
  suffices ∃ s : X ⟶ Y, A.ι ≫ s = g ∧ ∀ _ : ℕ, True by
    obtain ⟨s,h,_⟩ := this
    exact ⟨s,h⟩
  apply assemble r g (fun _ _ => True) trivial
  intro d q _ eq
  have fill (c : r.Cell d) : ∃ a : Δ[c.dim+1] ⟶ Y, c.mapHorn ≫ q = c.horn.ι ≫ a := by
    by_cases h : c.index = 0
    · exact outer d q eq c h
    exact Quasicategory.hornFilling (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h))
      (lt_of_le_of_ne (Fin.le_last _) (last d c)) _
  choose a ha using fill
  exact ⟨a,ha,fun _ _ _ => trivial⟩
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma notLast {h : A.PairingCore} [h.IsProper] (no : ∀ s, h.index s ≠ Fin.last _)
    (f : h.pairing.RankFunction ℕ) (d : ℕ) (c : f.Cell d) : c.index ≠ Fin.last _ := by
  have key (x : h.pairing.II) : ∀ {d} (e : x.val.dim = d),
      (h.pairing.isUniquelyCodimOneFace x).index e ≠ Fin.last _ := by
    obtain ⟨s,rfl⟩ := h.equivII.surjective x
    rintro _ rfl
    simpa using no s
  exact key c.s rfl


/-- The original boundary equations on every simplex of a horn. -/
def Agrees {U : SSet.{v}} (g : A.toSSet ⟶ Y) (t : U ⟶ X) (b : U ⟶ Y) :=
  ∀ m (x : U.obj m) (hx : t.app m x ∈ A.obj m), b.app m x = g.app m ⟨t.app m x,hx⟩

def Solves (g : A.toSSet ⟶ Y) (n : ℕ) (i : Fin (n+2)) (x : X _⦋n+1⦌) :=
  ∀ H : (Λ[n+1,i] : SSet) ⟶ Y, Agrees g (Λ[n+1,i].ι ≫ SSet.yonedaEquiv.symm x) H →
    ∃ a : Δ[n+1] ⟶ Y, H = Λ[n+1,i].ι ≫ a

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma byCore {h : A.PairingCore} [h.IsProper] (g : A.toSSet ⟶ Y)
    (outer : ∀ t, h.index t = 0 → Solves g (h.dim t) (h.index t) (h.simplex t))
    (s : h.pairing.II) :
    h.pairing.pairingCore.index s = 0 →
      Solves g (h.pairing.pairingCore.dim s) (h.pairing.pairingCore.index s)
        (h.pairing.pairingCore.simplex s) := by
  obtain ⟨t,rfl⟩ := h.equivII.surjective s
  have aux (z : A.N) (ez : h.type₁ t = z) (e : z.dim = h.dim t + 1) :
      (z.cast e).simplex = h.simplex t := by
    subst z
    rfl
  have ix : h.pairing.pairingCore.index (h.equivII t) = h.index t := by
    simp [Subcomplex.Pairing.pairingCore]
  have val : h.pairing.pairingCore.simplex (h.equivII t) = h.simplex t :=
    aux _ (h.type₁_pairing t) (h.pairing.isUniquelyCodimOneFace (h.equivII t)).dim_eq
  rw [ix,val]
  exact outer t

theorem fromOuter [Y.Quasicategory] (g : A.toSSet ⟶ Y)
    {h : A.PairingCore} [h.IsRegular]
    (no : ∀ s, h.index s ≠ Fin.last _)
    (outer : ∀ t, h.index t = 0 → Solves g (h.dim t) (h.index t) (h.simplex t)) :
    ∃ s : X ⟶ Y, A.ι ≫ s = g := by
  let f := h.pairing.rankFunction
  apply reduce f g (notLast no f)
  intro d q eq c e
  apply byCore g outer c.s e (c.mapHorn ≫ q)
  intro m x hx
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app eq m)
    (⟨_,hx⟩ : A.toSSet.obj m))

abbrev side (n : ℕ) := Subcomplex.unionProd.{v} Λ[2,0] ∂Δ[n]

theorem standard [Y.Quasicategory] {n : ℕ} (g : (side n).toSSet ⟶ Y)
    (outer : ∀ d (x : (Δ[2] ⊗ Δ[n] : SSet.{v}) _⦋d+1⦌), n ≤ d →
      x.1 0 = 0 → x.1 (Fin.succ 0) = 1 → x.1 (Fin.last (d+1)) = 2 →
      x.2 0 = 0 → x.2 (Fin.succ 0) = 0 → x.2 (Fin.last (d+1)) = Fin.last n →
      Solves g d 0 x) :
    ∃ s : Δ[2] ⊗ Δ[n] ⟶ Y, (side n).ι ≫ s = g := by
  apply fromOuter g (h := prodStdSimplex.pairingCore (0 : Fin 2) n)
    (fun _ => Fin.castSucc_ne_last _)
  intro t e
  change t.index.castSucc = 0 at e
  have k : t.index = 0 := Fin.castSucc_injective _ (e.trans Fin.castSucc_zero.symm)
  have h := t.isIndex
  rw [k] at h
  let x := (t.x.cast t.hd).simplex
  have p : x.2 (Fin.succ 0) = x.2 0 := h.2.2
  have r : Function.Surjective x.2 :=
    prodStdSimplex.pairingCore.mem_range_right t.x t.hd
  have s : Function.Surjective (fun i : Fin (t.d+1) => x.2 i.succ) := by
    intro j
    obtain ⟨i,rfl⟩ := r j
    cases i using Fin.cases with
    | zero => exact ⟨0,p⟩
    | succ i => exact ⟨i,rfl⟩
  have hn := Fintype.card_le_of_surjective _ s
  simp only [Fintype.card_fin] at hn
  have h₀ : x.2 0 = 0 := by
    obtain ⟨i,hi⟩ := r 0
    exact le_antisymm ((stdSimplex.monotone_apply x.2 (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
  have hl : x.2 (Fin.last _) = Fin.last n := by
    obtain ⟨i,hi⟩ := r (Fin.last n)
    exact le_antisymm (Fin.le_last _) (hi.symm.trans_le (stdSimplex.monotone_apply x.2 (Fin.le_last i)))
  have ht : x.1 (Fin.last _) = 2 := by
    obtain ⟨i,hi⟩ := prodStdSimplex.pairingCore.mem_range_left t.x t.hd 2 (by decide)
    exact le_antisymm (Fin.le_last _) (hi.symm.trans_le (stdSimplex.monotone_apply x.1 (Fin.le_last i)))
  change Solves g t.d t.index.castSucc x
  rw [e]
  exact outer _ x (Nat.le_of_succ_le_succ hn) h.1 h.2.1 ht h₀ (p.trans h₀) hl
end GeoVolumeTwo.MotDay.Restriction.Walk

namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet Mot Mot.Day Transitions Operations
variable {l : ℕ}

def OnEdge (g : (side l).toSSet ⟶ Categories.{v}) (s t : Fin 3) (i j : Fin (l+1))
    (a : Categories.{v} _⦋1⦌) :=
  ∃ z : (side l).toSSet _⦋1⦌, z.val.1 0 = s ∧ z.val.1 1 = t ∧ z.val.2 0 = i ∧
    z.val.2 1 = j ∧ g.app _ z = a

lemma onEdge {d : ℕ} (hl : 2 ≤ l) (hd : 3 ≤ d+1)
    {g : (side l).toSSet ⟶ Categories.{v}}
    {x : (Δ[2] ⊗ Δ[l] : SSet.{v+1}) _⦋d+1⦌}
    {H : (Λ[d+1,0] : SSet) ⟶ Categories.{v}}
    (h : Agrees g (Λ[d+1,0].ι ≫ SSet.yonedaEquiv.symm x) H)
    (i j : Fin (d+2)) (e : i ≤ j) :
    OnEdge g (x.1 i) (x.1 j) (x.2 i) (x.2 j) (Active.hornEdge hd H i j e) := by
  let z := horn.edge₃.{v+1} (d+1) 0 i j e hd
  let y := (Λ[d+1,0].ι ≫ SSet.yonedaEquiv.symm x).app _ z
  have hy : y ∈ (side l).obj _ := by
    apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
    left
    rw [boundary_obj_eq_univ 1 l hl]
    trivial
  exact ⟨⟨y,hy⟩,rfl,rfl,rfl,rfl,(h _ z hy).symm⟩

variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n : ℕ}
local notation "M" => Unary.extensionModel (G := G) E p

/-- With at least two arity steps every edge is on the prescribed boundary.
Only vertical, long and two-step edge tests are needed for the outer horns. -/
theorem active (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (hl : 2 ≤ l) (g : (side l).toSSet ⟶ Categories.{v})
    (vertical : ∀ a, OnEdge g 0 1 0 0 a →
      a = Transitions.diagonal (F := F) (G := G) j (some : Fin n → Option (Fin n)))
    (long : ∀ a, OnEdge g 1 2 0 (Fin.last l) a →
      Monoidal.Realizes a (M (collapse n)))
    (two : l = 2 → ∀ (i : Fin (l+1)) (t : Fin 3), 1 ≤ t → ∀ a c,
      OnEdge g 1 t 0 i a → OnEdge g t 2 i (Fin.last l) c →
      ∃ (k : ℕ) (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin 1)),
        (∀ r, (φ r).bind ψ = some 0) ∧
        ((Monoidal.Realizes a (move G.val φ) ∧ Monoidal.Realizes c (M ψ)) ∨
         (Monoidal.Realizes a (M φ) ∧ Monoidal.Realizes c (move E.val ψ)))) :
    ∃ s : Δ[2] ⊗ Δ[l] ⟶ Categories.{v}, (side l).ι ≫ s = g := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  apply standard g
  intro d x hd h₀ h₁ h₂ r₀ r₁ r₂ H h
  let i : Fin (d+2) := Fin.succ 0
  let k : Fin (d+2) := ⟨2,by omega⟩
  have hm : 3 ≤ d+1 := by omega
  have E₀ := onEdge (x := x) hl hm h 0 i (Fin.zero_le _)
  have E₁ := onEdge (x := x) hl hm h i (Fin.last _) (Fin.le_last _)
  change x.1 i = 1 at h₁
  change x.2 i = 0 at r₁
  rw [h₀,h₁,r₀,r₁] at E₀
  rw [h₁,h₂,r₁,r₂] at E₁
  refine Selected.fillPair w hj he hy hm H i k rfl rfl (vertical _ E₀)
    (long _ E₁) ?_
  intro hdim
  have ik : i ≤ k := by change 1 ≤ (2 : ℕ); decide
  have E₃ := onEdge (x := x) hl hm h i k ik
  have E₄ := onEdge (x := x) hl hm h k (Fin.last _) (Fin.le_last _)
  rw [h₁,r₁] at E₃
  rw [h₂,r₂] at E₄
  exact two (by omega) _ _ (h₁.symm.trans_le (stdSimplex.monotone_apply x.1 ik)) _ _ E₃ E₄


/-- Follow an output backwards through arbitrary pointed maps. Rows at the
intermediate cuts can have any width, including zero. -/
def prefixMap (x : Live.Chain.{v} ⦋l⦌) (o : Fin (x.obj (Fin.last l)).size) (i : Fin (l+1)) :
    Fin (Live.number (Live.branch x o 0)) → Option (Fin (Live.number (Live.branch x o i))) :=
  Live.step ((Live.mark x (Live.output x o)).map (homOfLE (Fin.zero_le i)))

lemma prefix_total (x : Live.Chain.{v} ⦋l⦌) (o : Fin (x.obj (Fin.last l)).size)
    (i : Fin (l+1)) (r : Fin (Live.number (Live.branch x o 0))) :
    (prefixMap x o i r).bind (collapse (Live.number (Live.branch x o i))) = some 0 := by
  obtain ⟨k,h⟩ := Live.active ((Live.mark x (Live.output x o)).map (homOfLE (Fin.zero_le i))) r
  unfold prefixMap
  rw [h]
  rfl

/-- Tests on individual boundary edges of the selected chain. The terminal
slot is identified with the unary arity. -/
structure BranchEdges (j : Vertex (strong F G)) (E : SymmetricMonoidal.{v})
    (p : value G.val 1 ⟶ value E.val 1) (x : Live.Chain.{v} ⦋l⦌)
    (o : Fin (x.obj (Fin.last l)).size) (g : (side l).toSSet ⟶ Categories.{v}) : Prop where
  vertical : ∀ a, OnEdge g 0 1 0 0 a →
    a = Transitions.diagonal (F := F) (G := G) j
      (some : Fin (Live.number (Live.branch x o 0)) → Option (Fin (Live.number (Live.branch x o 0))))
  before : ∀ i a, OnEdge g 1 1 0 i a → Monoidal.Realizes a (move G.val (prefixMap x o i))
  crossing : ∀ i a, OnEdge g 1 2 0 i a → Monoidal.Realizes a (Unary.extensionModel (G := G) E p (prefixMap x o i))
  after : ∀ i a, OnEdge g 2 2 i (Fin.last l) a →
    Monoidal.Realizes a (move E.val (collapse (Live.number (Live.branch x o i))))
  finalCrossing : ∀ i a, OnEdge g 1 2 i (Fin.last l) a →
    Monoidal.Realizes a (Unary.extensionModel (G := G) E p (collapse (Live.number (Live.branch x o i))))

theorem selected (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (hl : 2 ≤ l) (x : Live.Chain.{v} ⦋l⦌) (o : Fin (x.obj (Fin.last l)).size)
    (g : (side l).toSSet ⟶ Categories.{v})
    (h : BranchEdges j E p x o g) :
    ∃ s : Δ[2] ⊗ Δ[l] ⟶ Categories.{v}, (side l).ι ≫ s = g := by
  apply active w hj he hy hl g h.vertical (h.finalCrossing 0)
  intro _ i t ht a c ha hc
  refine ⟨_,prefixMap x o i,collapse _,prefix_total x o i,?_⟩
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · exact Or.inl ⟨h.before i a ha, h.finalCrossing i c hc⟩
  · exact Or.inr ⟨h.crossing i a ha, h.after i c hc⟩

end GeoVolumeTwo.MotDay.Restriction.Walk

namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet SSet.relativeCellComplexOfMono CategoryTheory.Limits Mot
variable {X Y Z : SSet.{v}} (A : X.Subcomplex)

theorem liftRelative (p : Y ⟶ Z) (g : A.toSSet ⟶ Y) (k : X ⟶ Z)
    (e : g ≫ p = A.ι ≫ k)
    (fill : ∀ d (c : Cell A.ι d) (a : (∂Δ[d] : SSet) ⟶ Y),
      a ≫ p = ∂Δ[d].ι ≫ c.map ≫ k →
      (∀ m (z : (∂Δ[d] : SSet).obj m) (h : (∂Δ[d].ι ≫ c.map).app m z ∈ A.obj m),
        a.app m z = g.app m ⟨_,h⟩) →
      ∃ u : Δ[d] ⟶ Y, ∂Δ[d].ι ≫ u = a ∧ u ≫ p = c.map ≫ k) :
    ∃ s : X ⟶ Y, A.ι ≫ s = g ∧ s ≫ p = k := by
  let R := relativeCellComplexOfMono A.ι
  let B (d : ℕ) := skeletonOfMono A.ι d
  let i (d : ℕ) : A.toSSet ⟶ (B d).toSSet := R.isoBot.inv ≫
    Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone (Nat.zero_le d))
  have ii (d : ℕ) : i d ≫ (B d).ι = A.ι := rfl
  let L (d : ℕ) := {q : (B d).toSSet ⟶ Y // i d ≫ q = g ∧ q ≫ p = (B d).ι ≫ k}
  let first : L 0 := ⟨R.isoBot.hom ≫ g,by
    change R.isoBot.inv ≫ 𝟙 _ ≫ R.isoBot.hom ≫ g = g
    simp, by
    have h : R.isoBot.inv ≫ (B 0).ι = A.ι := rfl
    calc
      _ = R.isoBot.hom ≫ g ≫ p := Category.assoc _ _ _
      _ = R.isoBot.hom ≫ A.ι ≫ k := congrArg (R.isoBot.hom ≫ ·) e
      _ = R.isoBot.hom ≫ (R.isoBot.inv ≫ (B 0).ι) ≫ k := congrArg (fun t => R.isoBot.hom ≫ t ≫ k) h.symm
      _ = _ := R.isoBot.hom_inv_id_assoc ((B 0).ι ≫ k)⟩
  have step (d : ℕ) (q : L d) : ∃ z : L (d+1), r A.ι d ≫ z.val = q.val := by
    let a (c : Cell A.ι d) := c.ιSigmaBoundary ≫ t A.ι d
    have aa (c : Cell A.ι d) : a c ≫ (B d).ι = ∂Δ[d].ι ≫ c.map := by
      unfold a
      rw [Category.assoc,c.ι_t_ι_eq_ι_l_b_ι,c.ι_b_ι]
    have localFill (c : Cell A.ι d) : ∃ u : Δ[d] ⟶ Y,
        ∂Δ[d].ι ≫ u = a c ≫ q.val ∧ u ≫ p = c.map ≫ k := by
      apply fill d c
      · rw [Category.assoc,q.property.2,← Category.assoc,aa,Category.assoc]
      intro m z hz
      have h : (a c).app m z = (i d).app m ⟨_,hz⟩ := by
        apply (injective_of_mono ((B d).ι.app m))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (aa c) m) z).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ii d) m) ⟨_,hz⟩).symm
      exact (congrArg (q.val.app m) h).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app q.property.1 m) ⟨_,hz⟩)
    choose u hu pu using localFill
    let w := Sigma.desc u
    have sq : t A.ι d ≫ q.val = l A.ι d ≫ w := by
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaBoundary ≫ t A.ι d ≫ q.val = c.ιSigmaBoundary ≫ l A.ι d ≫ w
      rw [c.ι_l_assoc,← Category.assoc,← hu c]
      simp [w,Cell.ιSigmaStdSimplex]
    let po := isPushout A.ι d
    let z := po.desc _ _ sq
    have h : r A.ι d ≫ z = q.val := po.inl_desc _ _ _
    refine ⟨⟨z,?_,?_⟩,h⟩
    · have old := q.property.1
      rw [← h] at old
      exact old
    · apply po.hom_ext
      · rw [← Category.assoc,h,q.property.2]
        rfl
      · rw [← Category.assoc,show b A.ι d ≫ z = w from po.inr_desc _ _ _]
        apply Sigma.hom_ext
        intro c
        change c.ιSigmaStdSimplex ≫ w ≫ p = c.ιSigmaStdSimplex ≫ b A.ι d ≫ (B (d+1)).ι ≫ k
        rw [← Category.assoc,← Category.assoc (b A.ι d),← Category.assoc c.ιSigmaStdSimplex (b A.ι d ≫ _),c.ι_b_ι]
        simpa [w,Cell.ιSigmaStdSimplex] using pu c
  let q : ∀ d, L d := Nat.rec first (fun d y => (step d y).choose)
  have compat (d e : ℕ) (h : d ≤ e) :
      R.F.map (homOfLE h) ≫ (q e).val = (q d).val := by
    induction h with
    | refl => rfl
    | @step e h ih =>
      exact (congrArg (Subcomplex.homOfLE ((skeletonOfMono A.ι).monotone h) ≫ ·)
        (step e (q e)).choose_spec).trans ih
  let C : Cocone R.F :=
    { pt := Y
      ι := { app := fun d => (q d).val
             naturality := fun d e f => (compat d e (leOfHom f)).trans (Category.comp_id _).symm } }
  let s : X ⟶ Y := R.isColimit.desc C
  have fac (d : ℕ) : (B d).ι ≫ s = (q d).val := R.isColimit.fac C d
  refine ⟨s,?_,?_⟩
  · rw [← ii 0,Category.assoc,fac]
    exact (q 0).property.1
  · apply R.isColimit.hom_ext
    intro d
    change (B d).ι ≫ s ≫ p = _
    rw [← Category.assoc,fac]
    exact (q d).property.2

open SSet.Subcomplex.unionProd
/-- Glue whole triangle prisms over successive arity simplices. The
prescribed part A may already contain all arity edges. -/
theorem arities (g : Δ[2] ⊗ A.toSSet ⟶ Y) (k : (Λ[2,0] : SSet) ⊗ X ⟶ Y)
    (e : (Λ[2,0].ι ▷ A.toSSet) ≫ g = ((Λ[2,0] : SSet) ◁ A.ι) ≫ k)
    (fill : ∀ d (c : Cell A.ι d) (a : (side d).toSSet ⟶ Y),
      ι₂ Λ[2,0] ∂Δ[d] ≫ a = ((Λ[2,0] : SSet) ◁ c.map) ≫ k →
      (∀ m (t : Δ[2].obj m) (z : (∂Δ[d] : SSet).obj m)
        (h : (∂Δ[d].ι ≫ c.map).app m z ∈ A.obj m),
        (ι₁ Λ[2,0] ∂Δ[d] ≫ a).app m (t,z) = g.app m (t,⟨_,h⟩)) →
      ∃ u : Δ[2] ⊗ Δ[d] ⟶ Y, (side d).ι ≫ u = a) :
    ∃ s : Δ[2] ⊗ X ⟶ Y, (Δ[2] ◁ A.ι) ≫ s = g ∧ (Λ[2,0].ι ▷ X) ≫ s = k := by
  let p := (MonoidalClosed.pre Λ[2,0].ι).app Y
  have ce : curry g ≫ p = A.ι ≫ curry k := by
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry,e]
  suffices ∃ s, A.ι ≫ s = curry g ∧ s ≫ p = curry k by
    obtain ⟨s,h,t⟩ := this
    exact ⟨uncurry s,by rw [← uncurry_natural_left,h,uncurry_curry],
      by rw [← uncurry_pre_app]; exact (congrArg uncurry t).trans (uncurry_curry k)⟩
  apply liftRelative A p (curry g) (curry k) ce
  intro d c b hb old
  let y := ((Λ[2,0] : SSet) ◁ c.map) ≫ k
  have sq : (Λ[2,0].ι ▷ (∂Δ[d] : SSet)) ≫ uncurry b =
      ((Λ[2,0] : SSet) ◁ ∂Δ[d].ι) ≫ y := by
    have r := congrArg uncurry hb
    unfold p at r
    rw [uncurry_pre_app,uncurry_natural_left,uncurry_natural_left,uncurry_curry] at r
    exact r
  let po := Subcomplex.unionProd.isPushout Λ[2,0] ∂Δ[d]
  let a := po.desc _ _ sq
  have ha : ι₁ Λ[2,0] ∂Δ[d] ≫ a = uncurry b := po.inl_desc _ _ _
  have ka : ι₂ Λ[2,0] ∂Δ[d] ≫ a = y := po.inr_desc _ _ _
  obtain ⟨u,hu⟩ := fill d c a ka (by
    intro m t z h
    rw [ha]
    have H := old m z h
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app
      (uncurry_curry g) m) (show (Δ[2] ⊗ A.toSSet).obj m from (t,⟨_,h⟩))
    exact (congrArg (fun x => ((ihom.ev Δ[2]).app Y).app m (t,x)) H).trans w)
  refine ⟨curry u,?_,?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,← ha,← hu]
    rfl
  · apply uncurry_injective
    unfold p
    rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
    change _ = y
    rw [← ka,← hu]
    rfl

end GeoVolumeTwo.MotDay.Restriction.Walk
namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet CategoryTheory.Limits Mot
variable {X Y : SSet.{v}} {A : X.Subcomplex} {P : A.Pairing} [P.IsProper]
  (r : P.RankFunction ℕ)

def Labels (L : X _⦋1⦌ → Y _⦋1⦌ → Prop) {U : SSet.{v}} (x : U ⟶ X) (y : U ⟶ Y) :=
  ∀ t : U _⦋1⦌, L (x.app _ t) (y.app _ t)

def LabelFill (L : X _⦋1⦌ → Y _⦋1⦌ → Prop) (d : ℕ) (i : Fin (d+2)) (x : X _⦋d+1⦌) :=
  ∀ H : (Λ[d+1,i] : SSet) ⟶ Y,
    Labels L (Λ[d+1,i].ι ≫ SSet.yonedaEquiv.symm x) H →
    ∃ a : Δ[d+1] ⟶ Y, H = Λ[d+1,i].ι ≫ a ∧ Labels L (SSet.yonedaEquiv.symm x) a

lemma allEdges {d : ℕ} {i : Fin (d+2)} (hd : 2 ≤ d)
    {L : X _⦋1⦌ → Y _⦋1⦌ → Prop} {x : X _⦋d+1⦌}
    {H : (Λ[d+1,i] : SSet) ⟶ Y}
    (h : Labels L (Λ[d+1,i].ι ≫ SSet.yonedaEquiv.symm x) H)
    {a : Δ[d+1] ⟶ Y} (e : H = Λ[d+1,i].ι ≫ a) :
    Labels L (SSet.yonedaEquiv.symm x) a := by
  subst H
  intro t
  exact h ⟨t,by rw [horn_obj_eq_univ i 1 (by omega)]; trivial⟩

include r in
theorem labelledRank (L : X _⦋1⦌ → Y _⦋1⦌ → Prop)
    (g : A.toSSet ⟶ Y) (hg : Labels L A.ι g)
    (fill : ∀ s, LabelFill L (P.pairingCore.dim s) (P.pairingCore.index s) (P.pairingCore.simplex s)) :
    ∃ z : X ⟶ Y, A.ι ≫ z = g ∧ Labels L (𝟙 X) z := by
  let I (d : ℕ) (q : Stage r d Y) := Labels L (r.filtration d).ι q
  have init : I 0 (r.relativeCellComplex.isoBot.hom ≫ g) := by
    intro t
    let a := r.relativeCellComplex.isoBot.hom.app _ t
    have e : A.ι.app _ a = (r.filtration 0).ι.app _ t := by
      have w := ConcreteCategory.congr_hom
        (NatTrans.congr_app r.relativeCellComplex.isoBot.hom_inv_id (Opposite.op ⦋1⦌)) t
      exact congrArg ((r.filtration 0).ι.app _) w
    rw [← e]
    exact hg a
  have advanceLabels (d : ℕ) (q : Stage r d Y) (hq : I d q) :
      ∃ a : ∀ c : r.Cell d, Δ[c.dim+1] ⟶ Y,
        (∀ c : r.Cell d, c.mapHorn ≫ q = c.horn.ι ≫ a c) ∧
        ∀ z : Stage r (d+1) Y,
          Subcomplex.homOfLE (r.filtration_monotone (Nat.le_succ d)) ≫ z = q →
          (∀ c : r.Cell d, c.mapToSucc ≫ z = a c) → I (d+1) z := by
    have pieces (c : r.Cell d) : ∃ a : Δ[c.dim+1] ⟶ Y,
        c.mapHorn ≫ q = c.horn.ι ≫ a ∧ Labels L c.map a :=
      fill c.s (c.mapHorn ≫ q) (fun t => hq (c.mapHorn.app _ t))
    choose a ha la using pieces
    refine ⟨a,ha,?_⟩
    intro z eq hz t
    have e : t ∈ Set.univ := Set.mem_univ _
    erw [← r.range_homOfLE_app_union_range_b_app d (Opposite.op ⦋1⦌)] at e
    rcases e with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · have h := hq y

      have e := ConcreteCategory.congr_hom (NatTrans.congr_app eq _) y
      rw [← e] at h
      exact h
    · obtain ⟨c,t,rfl⟩ := r.ιSigmaStdSimplex_jointly_surjective y
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (hz c) _) t
      have he := la c t
      rw [← e,← c.mapToSucc_ι,← c.ι_b] at he
      exact he
  obtain ⟨s,hs,ls⟩ := assemble r g I init (fun d q h _ => advanceLabels d q h)
  refine ⟨s,hs,?_⟩
  intro t
  have ht : t ∈ (⨆ d, r.filtration d).obj _ := by rw [r.iSup_filtration]; trivial
  simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at ht
  obtain ⟨d,hd⟩ := ht
  exact ls d ⟨t,hd⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem labelledCore {h : A.PairingCore} [h.IsRegular] (L : X _⦋1⦌ → Y _⦋1⦌ → Prop)
    (g : A.toSSet ⟶ Y) (hg : Labels L A.ι g)
    (fill : ∀ t, LabelFill L (h.dim t) (h.index t) (h.simplex t)) :
    ∃ z : X ⟶ Y, A.ι ≫ z = g ∧ Labels L (𝟙 X) z := by
  apply labelledRank h.pairing.rankFunction L g hg
  intro s
  obtain ⟨t,rfl⟩ := h.equivII.surjective s
  have aux (z : A.N) (ez : h.type₁ t = z) (e : z.dim = h.dim t + 1) :
      (z.cast e).simplex = h.simplex t := by
    subst z
    rfl
  have ix : h.pairing.pairingCore.index (h.equivII t) = h.index t := by
    simp [Subcomplex.Pairing.pairingCore]
  have val : h.pairing.pairingCore.simplex (h.equivII t) = h.simplex t :=
    aux _ (h.type₁_pairing t) (h.pairing.isUniquelyCodimOneFace (h.equivII t)).dim_eq
  rw [ix,val]
  exact fill t
end GeoVolumeTwo.MotDay.Restriction.Walk

namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet CategoryTheory.Limits Mot
variable {Y : SSet.{v}}

/-- Extension over a standard arity prism, retaining edge constraints.
Even for arity length zero or one the missing edge is labelled at its creation. -/
theorem labelledStandard [Y.Quasicategory] {n : ℕ}
    (L : (Δ[2] ⊗ Δ[n] : SSet.{v}) _⦋1⦌ → Y _⦋1⦌ → Prop)
    (g : (side n).toSSet ⟶ Y) (hg : Labels L (side n).ι g)
    (outer : ∀ d (x : (Δ[2] ⊗ Δ[n] : SSet.{v}) _⦋d+1⦌), 1 ≤ d → n ≤ d → d ≤ n+1 →
      x.1 0 = 0 → x.1 (Fin.succ 0) = 1 → x.1 (Fin.last (d+1)) = 2 →
      x.2 0 = 0 → x.2 (Fin.succ 0) = 0 → x.2 (Fin.last (d+1)) = Fin.last n →
      LabelFill L d 0 x) :
    ∃ s : Δ[2] ⊗ Δ[n] ⟶ Y, (side n).ι ≫ s = g ∧ Labels L (𝟙 _) s := by
  apply labelledCore (h := prodStdSimplex.pairingCore (0 : Fin 2) n) L g hg
  intro t
  let x := (t.x.cast t.hd).simplex
  have ht : x.1 (Fin.last _) = 2 := by
    obtain ⟨i,hi⟩ := prodStdSimplex.pairingCore.mem_range_left t.x t.hd 2 (by decide)
    exact le_antisymm (Fin.le_last _) (hi.symm.trans_le (stdSimplex.monotone_apply x.1 (Fin.le_last i)))
  have hn : t.index.succ ≠ Fin.last (t.d+1) := by
    intro e
    have w : x.1 t.index.succ = 1 := t.isIndex.2.1
    rw [e,ht] at w
    contradiction
  have lt := lt_of_le_of_ne (Fin.le_last _) hn
  change t.index.val + 1 < t.d + 1 at lt
  change LabelFill L t.d t.index.castSucc x
  by_cases k : t.index = 0
  · rw [k,Fin.castSucc_zero]
    have h := t.isIndex
    rw [k] at h
    have p : x.2 (Fin.succ 0) = x.2 0 := h.2.2
    have r : Function.Surjective x.2 :=
      prodStdSimplex.pairingCore.mem_range_right t.x t.hd
    have s : Function.Surjective (fun i : Fin (t.d+1) => x.2 i.succ) := by
      intro j
      obtain ⟨i,rfl⟩ := r j
      cases i using Fin.cases with
      | zero => exact ⟨0,p⟩
      | succ i => exact ⟨i,rfl⟩
    have hn := Fintype.card_le_of_surjective _ s
    simp only [Fintype.card_fin] at hn
    have h₀ : x.2 0 = 0 := by
      obtain ⟨i,hi⟩ := r 0
      exact le_antisymm ((stdSimplex.monotone_apply x.2 (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
    have hl : x.2 (Fin.last _) = Fin.last n := by
      obtain ⟨i,hi⟩ := r (Fin.last n)
      exact le_antisymm (Fin.le_last _) (hi.symm.trans_le (stdSimplex.monotone_apply x.2 (Fin.le_last i)))
    have dim := (Δ[2] ⊗ Δ[n] : SSet.{v}).dim_le_of_nonDegenerate (n := t.d+1) ⟨x,(t.x.cast t.hd).nonDegenerate⟩ (2+n)
    exact outer _ x (by omega) (Nat.le_of_succ_le_succ hn) (by omega) h.1 h.2.1 ht h₀ (p.trans h₀) hl
  · intro H h
    have ki : 0 < t.index.val := Nat.pos_of_ne_zero (fun e => k (Fin.ext e))
    obtain ⟨a,e⟩ := Quasicategory.hornFilling (i := t.index.castSucc) (by simpa using Fin.pos_of_ne_zero k) (Fin.castSucc_lt_last _) H
    exact ⟨a,e,allEdges (by omega) h e⟩

end GeoVolumeTwo.MotDay.Restriction.Walk

namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet Mot
variable {Y : SSet.{v}} {n : ℕ}

abbrev Rule (Y : SSet.{v}) (n : ℕ) := Fin 3 → Fin 3 → Fin (n+1) → Fin (n+1) → Y _⦋1⦌ → Prop

def checkEdge (L : Rule Y n) (x : (Δ[2] ⊗ Δ[n] : SSet.{v}) _⦋1⦌) :=
  L (x.1 0) (x.1 1) (x.2 0) (x.2 1)

lemma missing {t : Δ[2] _⦋1⦌} (h : t ∉ Λ[2,0].obj _) :
    t = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3)) := by
  have e := not_ne_iff.mp (mt (mem_horn_iff 0 t).mpr h)
  have a : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom t) ∪ {(0 : Fin 3)} := by
    rw [e]; trivial
  have b : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom t) ∪ {(0 : Fin 3)} := by
    rw [e]; trivial
  obtain ⟨i,hi⟩ := a.resolve_right (by decide)
  obtain ⟨j,hj⟩ := b.resolve_right (by decide)
  have lt : i < j := (stdSimplex.asOrderHom t).monotone.reflect_lt (by rw [hi,hj]; decide)
  have ei : i = 0 := (by decide : ∀ i j : Fin 2, i < j → i = 0) i j lt
  have ej : j = 1 := (by decide : ∀ i j : Fin 2, i < j → j = 1) i j lt
  subst i j
  apply stdSimplex.ext
  intro k
  fin_cases k
  · exact hi
  · exact hj

def Corner (L : Rule Y n) : Prop :=
  ∀ a b, L 0 1 0 0 a → L 0 2 0 (Fin.last n) b →
    ∃ z : Y _⦋2⦌, Y.δ 2 z = a ∧ Y.δ 1 z = b ∧ L 1 2 0 (Fin.last n) (Y.δ 0 z)

lemma small (L : Rule Y n) (corner : Corner L)
    (x : (Δ[2] ⊗ Δ[n] : SSet.{v}) _⦋2⦌)
    (h₀ : x.1 0 = 0) (h₁ : x.1 1 = 1) (h₂ : x.1 2 = 2)
    (r₀ : x.2 0 = 0) (r₁ : x.2 1 = 0) (r₂ : x.2 2 = Fin.last n) :
    LabelFill (checkEdge L) 1 0 x := by
  intro H h
  let a := horn.ι.{v} 0 (2 : Fin 3) (by decide)
  let b := horn.ι.{v} 0 (1 : Fin 3) (by decide)
  have ha : L (x.1 0) (x.1 1) (x.2 0) (x.2 1) (SSet.yonedaEquiv (a ≫ H)) :=
    h (SSet.yonedaEquiv a)
  have hb : L (x.1 0) (x.1 2) (x.2 0) (x.2 2) (SSet.yonedaEquiv (b ≫ H)) :=
    h (SSet.yonedaEquiv b)
  rw [h₀,h₁,r₀,r₁] at ha
  rw [h₀,h₂,r₀,r₂] at hb
  obtain ⟨z,ea,eb,ez⟩ := corner _ _ ha hb
  have k : H = Λ[2,0].ι ≫ SSet.yonedaEquiv.symm z := by
    apply horn.hom_ext'
    intro i hi
    rw [horn.ι_ι_assoc,stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    fin_cases i
    · exact (hi rfl).elim
    · exact eb.symm
    · exact ea.symm
  refine ⟨_,k,?_⟩
  intro t
  by_cases u : t ∈ Λ[2,0].obj _
  · rw [k] at h
    exact h ⟨t,u⟩
  rw [missing u]
  have w : (SSet.yonedaEquiv.symm z).app _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3))) =
      Y.δ 0 z := by
    rw [← SSet.yonedaEquiv_comp,stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply]
  rw [w]
  change L (x.1 1) (x.1 2) (x.2 1) (x.2 2) _
  rwa [h₁,h₂,r₁,r₂]

def Outer (L : Rule Y n) : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (H : (Λ[d+1,0] : SSet) ⟶ Y)
    (i k : Fin (d+2)) (hi : i.val = 1) (hk : k.val = 2),
    L 0 1 0 0 (H.app _ (horn.edge₃ _ _ 0 i (Fin.zero_le _) (by omega))) →
    L 1 2 0 (Fin.last n) (H.app _ (horn.edge₃ _ _ i (Fin.last _) (Fin.le_last _) (by omega))) →
    (d = 2 → ∃ (j : Fin (n+1)) (t : Fin 3), 1 ≤ t ∧
      L 1 t 0 j (H.app _ (horn.edge₃ _ _ i k (by omega) (by omega))) ∧
      L t 2 j (Fin.last n) (H.app _ (horn.edge₃ _ _ k (Fin.last _) (Fin.le_last _) (by omega)))) →
    ∃ a : Δ[d+1] ⟶ Y, H = Λ[d+1,0].ι ≫ a

theorem labelledPrism [Y.Quasicategory] (L : Rule Y n)
    (g : (side n).toSSet ⟶ Y) (hg : Labels (checkEdge L) (side n).ι g)
    (corner : Corner L) (outer : 0 < n → Outer L) :
    ∃ s : Δ[2] ⊗ Δ[n] ⟶ Y, (side n).ι ≫ s = g ∧ Labels (checkEdge L) (𝟙 _) s := by
  apply labelledStandard _ g hg
  intro d x hd _ upper h₀ h₁ h₂ r₀ r₁ r₂
  by_cases e : d = 1
  · subst d
    exact small L corner x h₀ h₁ h₂ r₀ r₁ r₂
  intro H h
  have m : 2 ≤ d := by omega
  let i : Fin (d+2) := Fin.succ 0
  let k : Fin (d+2) := ⟨2,by omega⟩
  have ik : i ≤ k := by change 1 ≤ (2 : ℕ); decide
  have read (a b : Fin (d+2)) (w : a ≤ b) :
      L (x.1 a) (x.1 b) (x.2 a) (x.2 b) (H.app _ (horn.edge₃ _ _ a b w (by omega))) :=
    h (horn.edge₃ _ _ a b w (by omega))
  change x.1 i = 1 at h₁
  change x.2 i = 0 at r₁
  have u := read 0 i (Fin.zero_le _)
  have v := read i (Fin.last _) (Fin.le_last _)
  have a := read i k ik
  have b := read k (Fin.last _) (Fin.le_last _)
  rw [h₀,h₁,r₀,r₁] at u
  rw [h₁,h₂,r₁,r₂] at v
  rw [h₁,r₁] at a
  rw [h₂,r₂] at b
  obtain ⟨z,hz⟩ := outer (by omega) d m H i k rfl rfl u v (fun _ =>
    ⟨_,_,h₁.symm.trans_le (stdSimplex.monotone_apply x.1 ik),a,b⟩)
  exact ⟨z,hz,allEdges m h hz⟩

end GeoVolumeTwo.MotDay.Restriction.Walk

namespace GeoVolumeTwo.MotDay.Restriction.Rows
open SSet Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k l d : ℕ}

def Label (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (p : value G.val 1 ⟶ value E.val 1) (s t : Fin 3)
    (φ : Fin n → Option (Fin k)) (a : Categories.{v} _⦋1⦌) : Prop :=
  (s = 0 → t = 1 → a = Transitions.diagonal (F := F) (G := G) j φ) ∧
  (s = 0 → t = 2 → a = Transitions.diagonal (F := F) (G := E) b φ) ∧
  (s = 1 → t = 1 → Monoidal.Realizes a (move G.val φ)) ∧
  (s = 1 → t = 2 → Monoidal.Realizes a (Unary.extensionModel (G := G) E p φ)) ∧
  (s = 2 → t = 2 → Monoidal.Realizes a (move E.val φ))

def policy (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (p : value G.val 1 ⟶ value E.val 1) (x : Live.Chain.{v} ⦋d⦌) :
    Walk.Rule Categories.{v} d :=
  fun s t i r a => ∀ h : i ≤ r, Label j b p s t (x.map (homOfLE h)) a

def IsActive (φ : Fin n → Option (Fin k)) : Prop := ∀ i, ∃ r, φ i = some r

def Single (x : Live.Chain.{v} ⦋d⦌) : Prop :=
  (x.obj (Fin.last d)).size = 1 ∧ IsActive (x.map (homOfLE (Fin.zero_le (Fin.last d))))

lemma selectedSingle (x : Live.Chain.{v} ⦋d⦌) (o : Fin (x.obj (Fin.last d)).size) :
    Single (Live.mark x (Live.output x o) ⋙ Live.selected) := by
  constructor
  · change Live.number (Live.branch x o (Fin.last d)) = 1
    let e : Fin (Live.number (Live.branch x o (Fin.last d))) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => Live.finalOutput x o
        left_inv := fun i => (Live.uniqueOutput x o i).symm
        right_inv := fun i => Subsingleton.elim _ _ }
    exact Fin.equiv_iff_eq.mp ⟨e⟩
  · exact Live.active ((Live.mark x (Live.output x o)).map (homOfLE (Fin.zero_le (Fin.last d))))

local notation "M" => Unary.extensionModel (G := G) E p

theorem activeHorn (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (θ : Fin n → Option (Fin l)) (hl : l = 1) (ha : IsActive θ)
    {m : ℕ} (hm : 3 ≤ m) (H : (Λ[m,0] : SSet) ⟶ Categories.{v})
    (i r : Fin (m+1)) (hi : i.val = 1) (hr : r.val = 2)
    (vert : Label j b p 0 1 (some : Fin n → Option (Fin n))
      (Active.hornEdge hm H 0 i (Fin.zero_le _)))
    (last : Label j b p 1 2 θ (Active.hornEdge hm H i (Fin.last m) (Fin.le_last _)))
    (tri : m = 3 → ∃ (k : ℕ) (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l))
        (t : Fin 3), 1 ≤ t ∧ θ = (fun a => (φ a).bind ψ) ∧
        Label j b p 1 t φ (Active.hornEdge hm H i r (by omega)) ∧
        Label j b p t 2 ψ (Active.hornEdge hm H r (Fin.last m) (Fin.le_last _))) :
    ∃ a : Δ[m] ⟶ Categories.{v}, H = Λ[m,0].ι ≫ a := by
  subst l
  have hθ : θ = collapse n := by
    funext a
    obtain ⟨z,h⟩ := ha a
    exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) z 0))
  subst θ
  refine Selected.fillPair w hj he hy hm H i r hi hr (vert.1 rfl rfl)
    (last.2.2.2.1 rfl rfl) ?_
  intro e
  obtain ⟨k,φ,ψ,t,hc,eq,a,c⟩ := tri e
  refine ⟨k,φ,ψ,fun z => (congrFun eq z).symm,?_⟩
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · exact .inl ⟨a.2.2.1 rfl rfl,c.2.2.2.1 rfl rfl⟩
  · exact .inr ⟨a.2.2.2.1 rfl rfl,c.2.2.2.2 rfl rfl⟩

theorem activeOuter (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (x : Live.Chain.{v} ⦋d⦌) (hx : Single x) : Walk.Outer (policy j b p x) := by
  intro m hm H i r hi hr vert last tri
  have a := vert le_rfl
  change Label j b p 0 1 (x.map (𝟙 0)) _ at a
  rw [x.map_id] at a
  refine activeHorn w hj he hy _ hx.1 hx.2 (by omega) H i r hi hr a
    (last (Fin.zero_le _)) ?_
  intro e
  obtain ⟨s,t,ht,u,v⟩ := tri (by omega)
  refine ⟨_,_,_,t,ht,?_,u (Fin.zero_le _),v (Fin.le_last _)⟩
  exact x.map_comp (homOfLE (Fin.zero_le s)) (homOfLE (Fin.le_last _))
end GeoVolumeTwo.MotDay.Restriction.Rows

namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet SSet.relativeCellComplexOfMono CategoryTheory.Limits Mot Opposite
variable {X Y Z U : SSet.{v}} (D : X _⦋1⦌ → Y _⦋1⦌ → Prop)

def graph : (X ⊗ Y).Subcomplex where
  obj m := {z | ∀ α : m ⟶ op ⦋1⦌, D (X.map α z.1) (Y.map α z.2)}
  map := by
    intro m n f z h α
    have w := h (f ≫ α)
    rw [X.map_comp,Y.map_comp] at w
    exact w

def pair (x : U ⟶ X) (y : U ⟶ Y) (h : Labels D x y) : U ⟶ (graph D).toSSet :=
  Subcomplex.lift (lift x y) (by
    rintro m _ ⟨z,rfl⟩ α
    have k := h (U.map α z)
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply] at k
    exact k)

lemma readGraph (q : U ⟶ (graph D).toSSet) :
    Labels D (q ≫ (graph D).ι ≫ fst _ _) (q ≫ (graph D).ι ≫ snd _ _) := by
  intro t
  have h := (q.app _ t).property (𝟙 _)
  rw [X.map_id,Y.map_id] at h
  exact h

lemma extGraph (q z : U ⟶ (graph D).toSSet)
    (a : q ≫ (graph D).ι ≫ fst _ _ = z ≫ (graph D).ι ≫ fst _ _)
    (b : q ≫ (graph D).ι ≫ snd _ _ = z ≫ (graph D).ι ≫ snd _ _) : q = z := by
  apply (cancel_mono (graph D).ι).mp
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro t
  refine Prod.ext ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app a m) t
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app b m) t

theorem graphLift (p : Y ⟶ Z) (k : X ⟶ Z)
    (fill : ∀ d (c : Cell (⊥ : X.Subcomplex).ι d) (a : (∂Δ[d] : SSet) ⟶ Y),
      a ≫ p = ∂Δ[d].ι ≫ c.map ≫ k → Labels D (∂Δ[d].ι ≫ c.map) a →
      ∃ u : Δ[d] ⟶ Y, ∂Δ[d].ι ≫ u = a ∧ u ≫ p = c.map ≫ k ∧ Labels D c.map u) :
    ∃ s : X ⟶ Y, s ≫ p = k ∧ Labels D (𝟙 X) s := by
  let A : X.Subcomplex := ⊥
  let g : A.toSSet ⟶ (graph D).toSSet :=
    { app _ := ↾fun t => False.elim t.property
      naturality := by intro m n f; apply ConcreteCategory.hom_ext; intro t; exact False.elim t.property }
  let a := (graph D).ι ≫ fst _ _
  let b := (graph D).ι ≫ snd _ _
  let π := lift a (b ≫ p)
  let v := lift (𝟙 X) k
  have e : g ≫ π = A.ι ≫ v := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro t
    exact False.elim t.property
  suffices ∃ s : X ⟶ (graph D).toSSet, A.ι ≫ s = g ∧ s ≫ π = v by
    obtain ⟨s,_,es⟩ := this
    have h : s ≫ a = 𝟙 X := congrArg (fun w => w ≫ fst _ _) es
    have l : Labels D (s ≫ a) (s ≫ b) := readGraph D s
    rw [h] at l
    exact ⟨s ≫ b,congrArg (fun w => w ≫ snd _ _) es,l⟩
  apply liftRelative A π g v e
  intro d c q eq _
  have h : q ≫ a = ∂Δ[d].ι ≫ c.map := congrArg (fun w => w ≫ fst _ _) eq
  have z : (q ≫ b) ≫ p = ∂Δ[d].ι ≫ c.map ≫ k := congrArg (fun w => w ≫ snd _ _) eq
  have l : Labels D (q ≫ a) (q ≫ b) := readGraph D q
  rw [h] at l
  obtain ⟨u,hu,up,lu⟩ := fill d c _ z l
  refine ⟨pair D c.map u lu,extGraph D _ _ h.symm hu,?_⟩
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro t
  refine Prod.ext rfl ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app up m) t
end GeoVolumeTwo.MotDay.Restriction.Walk

namespace GeoVolumeTwo.MotDay.Restriction.Walk
open SSet SSet.relativeCellComplexOfMono CategoryTheory.Limits Mot Opposite
open SSet.Subcomplex.unionProd
variable {X Y : SSet.{v}} (D : (Δ[2] ⊗ X : SSet.{v}) _⦋1⦌ → Y _⦋1⦌ → Prop)

def transposeRule (x : X _⦋1⦌) (y : (Mapping Δ[2] Y) _⦋1⦌) :=
  ∀ t : Δ[2] _⦋1⦌, D (t,x) (((ihom.ev Δ[2]).app Y).app _ (t,y))

lemma transposeLabels {U : SSet.{v}} (x : U ⟶ X) (y : U ⟶ Mapping Δ[2] Y) :
    Labels (transposeRule D) x y ↔ Labels D (Δ[2] ◁ x) (uncurry y) :=
  ⟨fun h z => h z.2 z.1,fun h z t => h (t,z)⟩

abbrev Cells (X : SSet.{v}) (d : ℕ) := Cell (⊥ : X.Subcomplex).ι d

/-- Assemble prisms with edge tests, taking the labels on an old
arity face directly from the preceding stage. -/
theorem glueRows (k : (Λ[2,0] : SSet) ⊗ X ⟶ Y) (hk : Labels D (Λ[2,0].ι ▷ X) k)
    (fill : ∀ d (c : Cells X d) (a : (side d).toSSet ⟶ Y),
      ι₂ Λ[2,0] ∂Δ[d] ≫ a = ((Λ[2,0] : SSet) ◁ c.map) ≫ k →
      Labels D ((side d).ι ≫ (Δ[2] ◁ c.map)) a →
      ∃ u : Δ[2] ⊗ Δ[d] ⟶ Y, (side d).ι ≫ u = a ∧ Labels D (Δ[2] ◁ c.map) u) :
    ∃ s : Δ[2] ⊗ X ⟶ Y, (Λ[2,0].ι ▷ X) ≫ s = k ∧ Labels D (𝟙 _) s := by
  let p := (MonoidalClosed.pre Λ[2,0].ι).app Y
  suffices ∃ s : X ⟶ Mapping Δ[2] Y, s ≫ p = curry k ∧ Labels (transposeRule D) (𝟙 X) s by
    obtain ⟨s,h,w⟩ := this
    exact ⟨uncurry s,by rw [← uncurry_pre_app]; exact (congrArg uncurry h).trans (uncurry_curry k),
      (transposeLabels D _ _).mp w⟩
  apply graphLift _ p (curry k)
  intro d c b hb lb
  let y := ((Λ[2,0] : SSet) ◁ c.map) ≫ k
  have sq : (Λ[2,0].ι ▷ (∂Δ[d] : SSet)) ≫ uncurry b =
      ((Λ[2,0] : SSet) ◁ ∂Δ[d].ι) ≫ y := by
    have r := congrArg uncurry hb
    unfold p at r
    rw [uncurry_pre_app,uncurry_natural_left,uncurry_natural_left,uncurry_curry] at r
    exact r
  let po := Subcomplex.unionProd.isPushout Λ[2,0] ∂Δ[d]
  let a := po.desc _ _ sq
  have ha : ι₁ Λ[2,0] ∂Δ[d] ≫ a = uncurry b := po.inl_desc _ _ _
  have ka : ι₂ Λ[2,0] ∂Δ[d] ≫ a = y := po.inr_desc _ _ _
  have la : Labels D ((side d).ι ≫ (Δ[2] ◁ c.map)) a := by
    rintro ⟨⟨t,z⟩,hz⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).mp hz with h|h
    · have v := (transposeLabels D _ _).mp lb
      rw [← ha] at v
      exact v (t,⟨z,h⟩)
    · have v : Labels D (((Λ[2,0] : SSet) ◁ c.map) ≫ (Λ[2,0].ι ▷ X)) y :=
        fun t => hk (((Λ[2,0] : SSet) ◁ c.map).app _ t)
      rw [← ka] at v
      exact v (⟨t,h⟩,z)
  obtain ⟨u,hu,lu⟩ := fill d c a ka la
  refine ⟨curry u,?_,?_,?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,← ha,← hu]
    rfl
  · apply uncurry_injective
    unfold p
    rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
    change _ = y
    rw [← ka,← hu]
    rfl
  · rw [transposeLabels,uncurry_curry]
    exact lu

end GeoVolumeTwo.MotDay.Restriction.Walk

namespace GeoVolumeTwo.MotDay.Restriction.Rows
open SSet Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k l d : ℕ}

def diagramRule (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (p : value G.val 1 ⟶ value E.val 1) (z : (Δ[2] ⊗ Transitions.base : SSet.{v+1}) _⦋1⦌) :=
  Label j b p (z.1 0) (z.1 1) z.2.hom

lemma changeRows (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (p : value G.val 1 ⟶ value E.val 1) (x : Live.Chain.{v} ⦋d⦌)
    (z : (Δ[2] ⊗ Δ[d] : SSet.{v+1}) _⦋1⦌) (a : Categories.{v} _⦋1⦌) :
    diagramRule j b p ((Δ[2] ◁ (SSet.yonedaEquiv.symm x : Δ[d] ⟶ Transitions.base.{v})).app _ z) a ↔
      Walk.checkEdge (policy j b p x) z a := by
  have h := stdSimplex.monotone_apply z.2 (by decide : (0 : Fin 2) ≤ 1)
  exact ⟨fun w _ => w,fun w => w h⟩

lemma labels_iff {U : SSet.{v+1}} (c : Δ[d] ⟶ Transitions.base.{v})
    (i : U ⟶ Δ[2] ⊗ Δ[d]) (s : U ⟶ Categories.{v}) :
    Walk.Labels (diagramRule j b p) (i ≫ (Δ[2] ◁ c)) s ↔
    Walk.Labels (Walk.checkEdge (policy j b p (SSet.yonedaEquiv c))) i s := by
  obtain ⟨x,rfl⟩ := SSet.yonedaEquiv.symm.surjective c
  rw [Equiv.apply_symm_apply]
  exact forall_congr' (fun t => changeRows j b p x (i.app _ t) _)

end GeoVolumeTwo.MotDay.Restriction.Rows

namespace GeoVolumeTwo.MotDay.Restriction.Rows
open SSet Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k l d : ℕ}

private lemma realizedArrow {A B : SSet.{v}} (a : Categories.{v} _⦋1⦌)
    (f : A ⟶ B) [A.Quasicategory] [B.Quasicategory] (h : Monoidal.Realizes a f) :
    a = MotCategories.Arrows.arrow (A := ⟨A,inferInstance⟩) (B := ⟨B,inferInstance⟩) f := by
  obtain ⟨s,t,rfl⟩ := h
  subst A B
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact MotCategories.Arrows.normal a

lemma comparison (w : Unary.Models.{u,v} j f b p) (φ : Fin n → Option (Fin k)) :
    ∃ z : Categories.{v} _⦋2⦌,
      Categories.δ 2 z = Transitions.diagonal (F := F) (G := G) j
        (some : Fin n → Option (Fin n)) ∧
      Categories.δ 1 z = Transitions.diagonal (F := F) (G := E) b φ ∧
      Monoidal.Realizes (Categories.δ 0 z) (Unary.extensionModel (G := G) E p φ) := by
  have := valueQuasi F n
  have := valueQuasi G n
  have := valueQuasi E k
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨r,hr⟩ := diagonalExists (F := F) (G := G) j (some : Fin n → Option (Fin n))
  obtain ⟨s,hs⟩ := diagonalExists (F := F) (G := E) b φ
  have ne := (w.2.2.2.2.2.1 (some : Fin n → Option (Fin n)) φ).2.2 r s hr hs
  obtain ⟨t⟩ := MotMappingCore.Pointwise.triangle _ _ _
    (MotCategories.Arrows.edge_comp (A := ⟨value F.val n,inferInstance⟩)
      (B := ⟨value G.val n,inferInstance⟩) (D := ⟨value E.val k,inferInstance⟩)
      r (Unary.extensionModel (G := G) E p φ) ne)
  refine ⟨t.simplex,t.d₂.trans (realizedArrow _ _ hr).symm,
    t.d₁.trans (realizedArrow _ _ hs).symm,?_⟩
  rw [t.d₀]
  exact ⟨rfl,rfl,rfl⟩

theorem corner (w : Unary.Models.{u,v} j f b p) (x : Live.Chain.{v} ⦋d⦌) :
    Walk.Corner (policy j b p x) := by
  intro a c ha hc
  have e := (ha le_rfl).1 rfl rfl
  change a = Transitions.diagonal (F := F) (G := G) j (x.map (𝟙 0)) at e
  rw [x.map_id] at e
  obtain ⟨z,u,v,r⟩ := comparison w (x.map (homOfLE (Fin.zero_le (Fin.last d))))
  refine ⟨z,u.trans e.symm,v.trans ((hc (Fin.zero_le _)).2.1 rfl rfl).symm,?_⟩
  intro h
  exact ⟨by simp,by simp,by simp,fun _ _ => r,by simp⟩

/-- A single coherent lift over an active chain with unary output,
including length one and with every new 12 edge realized by the unary model. -/
theorem singlePrism (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (x : Live.Chain.{v} ⦋d⦌) (hx : 0 < d → Single x)
    (g : (Walk.side d).toSSet ⟶ Categories.{v})
    (hg : Walk.Labels (Walk.checkEdge (policy j b p x)) (Walk.side d).ι g) :
    ∃ s : Δ[2] ⊗ Δ[d] ⟶ Categories.{v}, (Walk.side d).ι ≫ s = g ∧
      Walk.Labels (Walk.checkEdge (policy j b p x)) (𝟙 _) s := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  exact Walk.labelledPrism _ g hg (corner w x)
    (fun h => activeOuter w hj he hy x (hx h))

end GeoVolumeTwo.MotDay.Restriction.Rows


namespace GeoVolumeTwo.MotDay.Restriction.Rows
open SSet Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k l d : ℕ}

/-- At arity zero the Segal equivalence detects natural equivalence with
no projection tests. This works for families of maps as well. -/
lemma emptyTarget (E : SymmetricMonoidal.{v}) {A T : SSet.{v}}
    (a c : T ⟶ Mapping A (value E.val 0)) : NaturallyEquivalent a c := by
  have h : NaturallyEquivalent (uncurry a) (uncurry c) :=
    byProjection E (fun i => Fin.elim0 i)
  simpa only [curry_uncurry] using curryEquivalent h

def unitMap (A : SSet.{v}) (E : SymmetricMonoidal.{v}) : A ⟶ value E.val 0 :=
  (show A ⟶ power (value E.val 1) 0 from
    { app _ := ↾fun _ i => Fin.elim0 i
      naturality := by
        intro m l α
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        exact Fin.elim0 i }) ≫ chart E 0

/-- When either endpoint arity is empty, precomposition is an equivalence
on the full mapping categories. No multilinearity test is needed. -/
lemma emptyPre (E : SymmetricMonoidal.{v}) (a : value F.val n ⟶ value G.val n)
    (h : n = 0 ∨ l = 0) :
    CategoricalEquivalence ((MonoidalClosed.pre a).app (value E.val l)) := by
  rcases h with rfl | rfl
  · exact MotYonedaFree.catPre (f := a)
      ⟨unitMap _ F,byProjection F (fun i => Fin.elim0 i),
        byProjection G (fun i => Fin.elim0 i)⟩ _
  · exact ⟨curry (unitMap _ E),emptyTarget E _ _,emptyTarget E _ _⟩

def EmptyEnd (x : Live.Chain.{v} ⦋d⦌) : Prop :=
  (x.obj 0).size = 0 ∨ (x.obj (Fin.last d)).size = 0

lemma emptyOuter (x : Live.Chain.{v} ⦋d⦌) (hx : EmptyEnd x) :
    Walk.Outer (policy j b p x) := by
  intro m hm H i r hi hr vert last tri
  have hn : 3 ≤ m+1 := by omega
  obtain ⟨P,W⟩ := Active.panelExists (n := ⦋m+1⦌) H hn
  have e := (vert le_rfl).1 rfl rfl
  change _ = Transitions.diagonal (F := F) (G := G) j (x.map (𝟙 0)) at e
  rw [x.map_id] at e
  obtain ⟨a,ha⟩ := diagonalExists (F := F) (G := G) j
    (some : Fin (x.obj 0).size → Option (Fin (x.obj 0).size))
  have ea : Monoidal.Realizes (Active.hornEdge hn H 0 i (Fin.zero_le _)) a := by
    rw [Active.hornEdge,e]
    exact ha
  have ep := (last (Fin.zero_le _)).2.2.2.1 rfl rfl
  have := valueQuasi E (x.obj (Fin.last d)).size
  refine Active.solve (n := ⦋m+1⦌) hi hr hn W a (fun _ => True)
    (fun _ _ => trivial) ?_ ea _ ep trivial ?_
  · intro S u _ y h s t
    exact Relative.liftToComposite
      (emptyPre (F := F) (G := G) (l := (x.obj (Fin.last d)).size) E a hx)
      S u y h s t
  · intro h
    change m + 1 = 3 at h
    obtain ⟨s,t,ht,u,v⟩ := tri (by omega)
    rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
    · exact ⟨_,_,_,(u (Fin.zero_le _)).2.2.1 rfl rfl,
        (v (Fin.le_last _)).2.2.2.1 rfl rfl,trivial⟩
    · exact ⟨_,_,_,(u (Fin.zero_le _)).2.2.2.1 rfl rfl,
        (v (Fin.le_last _)).2.2.2.2 rfl rfl,trivial⟩

theorem emptyPrism (w : Unary.Models.{u,v} j f b p)
    (x : Live.Chain.{v} ⦋d⦌) (hx : EmptyEnd x)
    (g : (Walk.side d).toSSet ⟶ Categories.{v})
    (hg : Walk.Labels (Walk.checkEdge (policy j b p x)) (Walk.side d).ι g) :
    ∃ s : Δ[2] ⊗ Δ[d] ⟶ Categories.{v}, (Walk.side d).ι ≫ s = g ∧
      Walk.Labels (Walk.checkEdge (policy j b p x)) (𝟙 _) s := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  exact Walk.labelledPrism _ g hg (corner w x) (fun _ => emptyOuter x hx)

end GeoVolumeTwo.MotDay.Restriction.Rows
namespace GeoVolumeTwo.MotDay.Restriction.Rows
open SSet Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k l d : ℕ}
open SSet.Subcomplex.unionProd
theorem assemble (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    {X : SSet.{v+1}} (π : X ⟶ Transitions.base)
    (k : (Λ[2,0] : SSet) ⊗ X ⟶ Categories.{v})
    (hk : Walk.Labels (fun z => diagramRule j b p ((Δ[2] ◁ π).app _ z)) (Λ[2,0].ι ▷ X) k)
    (rest : ∀ d (c : Walk.Cells X d), 0 < d → ¬ Single (SSet.yonedaEquiv (c.map ≫ π)) →
      ¬ EmptyEnd (SSet.yonedaEquiv (c.map ≫ π)) →
      ∀ a : (Walk.side d).toSSet ⟶ Categories.{v},
      ι₂ Λ[2,0] ∂Δ[d] ≫ a = ((Λ[2,0] : SSet) ◁ c.map) ≫ k →
      Walk.Labels (diagramRule j b p) ((Walk.side d).ι ≫ (Δ[2] ◁ (c.map ≫ π))) a →
      ∃ s : Δ[2] ⊗ Δ[d] ⟶ Categories.{v}, (Walk.side d).ι ≫ s = a ∧
        Walk.Labels (diagramRule j b p) (Δ[2] ◁ (c.map ≫ π)) s) :
    ∃ s : Δ[2] ⊗ X ⟶ Categories.{v}, (Λ[2,0].ι ▷ X) ≫ s = k ∧
      Walk.Labels (diagramRule j b p) (Δ[2] ◁ π) s := by
  apply Walk.glueRows (fun z => diagramRule j b p ((Δ[2] ◁ π).app _ z)) k hk
  intro d c a ka ha
  by_cases hx : 0 < d → Single (SSet.yonedaEquiv (c.map ≫ π))
  · obtain ⟨s,hs,ls⟩ := singlePrism w hj he hy _ hx a
      ((labels_iff (j := j) (b := b) (p := p) (c.map ≫ π) (Walk.side d).ι a).mp ha)
    exact ⟨s,hs,(labels_iff (j := j) (b := b) (p := p) (c.map ≫ π) (𝟙 _) s).mpr ls⟩
  · push Not at hx
    by_cases he : EmptyEnd (SSet.yonedaEquiv (c.map ≫ π))
    · obtain ⟨s,hs,ls⟩ := emptyPrism w _ he a
        ((labels_iff (j := j) (b := b) (p := p) (c.map ≫ π) (Walk.side d).ι a).mp ha)
      exact ⟨s,hs,(labels_iff (j := j) (b := b) (p := p) (c.map ≫ π) (𝟙 _) s).mpr ls⟩
    exact rest d c hx.1 hx.2 he a ka ha

end GeoVolumeTwo.MotDay.Restriction.Rows

namespace GeoVolumeTwo.MotDay.Restriction.Rows
open SSet Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {b : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1} {n k l d : ℕ}
open SSet.Subcomplex.unionProd
open Opposite
/-- Largest subcomplex on which all positive dimensional nondegenerate
faces have an empty endpoint or an active long arrow with a single output. -/
def corollas : Transitions.base.{v}.Subcomplex where
  obj m := {x | ∀ d, 0 < d → ∀ α : m ⟶ op ⦋d⦌,
    Transitions.base.map α x ∈ Transitions.base.nonDegenerate d → Single (Transitions.base.map α x) ∨ EmptyEnd (Transitions.base.map α x)}
  map := by
    intro m n f z h d hd α
    have w := h d hd (f ≫ α)
    rw [Transitions.base.map_comp] at w
    exact w

lemma corolla_mem (x : Transitions.base.{v} _⦋n⦌) (hn : n ≤ 1) (h : 0 < n → Single x ∨ EmptyEnd x) :
    x ∈ corollas.obj _ := by
  intro d hd α hy
  have := Transitions.base.mono_of_nonDegenerate ⟨_,hy⟩ α.unop x rfl
  have le : d ≤ n := SimplexCategory.len_le_of_mono α.unop
  obtain rfl : d = n := by omega
  have e : α = 𝟙 _ := Quiver.Hom.unop_inj (SimplexCategory.eq_id_of_mono α.unop)
  rw [e,Transitions.base.map_id]
  exact h hd

lemma corolla_cell (c : Walk.Cells corollas.{v}.toSSet d) (hd : 0 < d) :
    Single (SSet.yonedaEquiv (c.map ≫ corollas.ι)) ∨
      EmptyEnd (SSet.yonedaEquiv (c.map ≫ corollas.ι)) := by
  have h := c.simplex.property d hd (𝟙 _)
  rw [Transitions.base.map_id] at h
  rw [SSet.yonedaEquiv_comp, relativeCellComplexOfMono.Cell.map, Equiv.apply_symm_apply]
  exact h ((Subcomplex.mem_nonDegenerate_iff _ _).mp c.nonDegenerate)

theorem corollaPrism (w : Unary.Models.{u,v} j f b p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (k : (Λ[2,0] : SSet) ⊗ Transitions.base ⟶ Categories.{v})
    (hk : Walk.Labels (diagramRule j b p) (Λ[2,0].ι ▷ Transitions.base) k) :
    ∃ s : Δ[2] ⊗ corollas.toSSet ⟶ Categories.{v},
      (Λ[2,0].ι ▷ corollas.toSSet) ≫ s = ((Λ[2,0] : SSet) ◁ corollas.ι) ≫ k ∧
      Walk.Labels (diagramRule j b p) (Δ[2] ◁ corollas.ι) s :=
  assemble w hj he hy corollas.ι _ (fun z => hk (z.1,z.2.val))
    (fun _ c hd h e => ((corolla_cell c hd).elim h e).elim)
end GeoVolumeTwo.MotDay.Restriction.Rows

namespace GeoVolumeTwo.MotDay.Restriction.Live
open Mot SSet Opposite
variable {m n l : SimplexCategory}

/-- Selection of a mask with an arbitrary transition time. -/
def selectAt (x : Chain.{v} m) (d : Mask x) (t : Δ[1].obj (op m)) : Chain.{v} m :=
  cylinder.app _ (mark x d,t)

lemma selectAt_cut (x : Chain.{v} m) (d : Mask x) (t : Δ[1].obj (op m)) (α : n ⟶ m) :
    cut (selectAt x d t) α =
      selectAt (cut x α) (atVertex x d (α.toOrderHom (last n))) (Δ[1].map α.op t) :=
  congrArg (fun y => cylinder.app _ (y,Δ[1].map α.op t)) (mark_cut x d α)

/-- The next mask lives on the interpolated chain. In particular its
cardinality need not agree with that of the previous mask. -/
inductive Panels (m : SimplexCategory) (origin : Chain.{v} m) : Chain.{v} m → Type (v+1)
  | start : Panels m origin origin
  | next {x : Chain.{v} m} (s : Panels m origin x) (d : Mask x) (t : Δ[1].obj (op m)) :
      Panels m origin (selectAt x d t)

def Panels.restrict {origin x : Chain.{v} m} (s : Panels m origin x) (α : n ⟶ m) :
    Panels n (cut origin α) (cut x α) := by
  induction s with
  | start => exact .start
  | @next x s d t ih =>
    rw [selectAt_cut]
    exact .next ih _ _

lemma mask_twice (x : Chain.{v} m) (d : Mask x) (α : n ⟶ m) (β : l ⟶ n) :
    atVertex (cut x α) (atVertex x d (α.toOrderHom (last n))) (β.toOrderHom (last l)) =
      atVertex x d ((β ≫ α).toOrderHom (last l)) :=
  pull x d (homOfLE (α.toOrderHom.monotone (Fin.le_last _)))

lemma panel_twice {P : SSet.{v+1}} (D : Transitions.base ⊗ P ⟶ Categories.{v})
    (x : Chain.{v} m) (d : Mask x) (t : Δ[1].obj (op m)) (p : P.obj (op m))
    (α : n ⟶ m) (β : l ⟶ n) :
    Categories.map β.op (panel D (cut x α) (atVertex x d (α.toOrderHom (last n)))
      (Δ[1].map α.op t) (P.map α.op p)) =
    panel D (cut x (β ≫ α)) (atVertex x d ((β ≫ α).toOrderHom (last l)))
      (Δ[1].map (β ≫ α).op t) (P.map (β ≫ α).op p) := by
  rw [← panel_cut, ← panel_cut D x d t p (β ≫ α),op_comp, Categories.map_comp]
  rfl
end GeoVolumeTwo.MotDay.Restriction.Live

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open SSet Mot Mot.Day Operations Transitions Rows
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}

lemma hornLabels (p : value G.val 1 ⟶ value E.val 1)
    (h₂ : (horn.ι 0 2 (by decide) ▷ base) ≫ k = (β_ _ _).hom ≫ prism (F := F) (G := G) j)
    (h₁ : (horn.ι 0 1 (by decide) ▷ base) ≫ k = (β_ _ _).hom ≫ prism (F := F) (G := E) x) :
    Walk.Labels (diagramRule j x p) (Λ[2,0].ι ▷ base) k := by
  rintro ⟨t,a⟩
  have e : a = (arrowOf.{v} a.hom).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change a.hom = 𝟙 _ ≫ a.hom ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
  have readFace (i : Fin 3) (hi : i ≠ 0) (z : (Δ[1] : SSet.{v+1}) _⦋1⦌)
      (h : t.val 0 = (SimplexCategory.δ i).toOrderHom (stdSimplex.asOrderHom z 0))
      (g : t.val 1 = (SimplexCategory.δ i).toOrderHom (stdSimplex.asOrderHom z 1)) :
      k.app _ (t,a) = ((horn.ι 0 i hi ▷ base) ≫ k).app _ (z,a) := by
    have eq : t = (horn.ι 0 i hi).app _ z := by
      apply Subtype.ext
      apply stdSimplex.ext
      intro l
      fin_cases l
      · exact h
      · exact g
    exact congrArg (fun u => k.app _ (u,a)) eq
  refine ⟨fun h g => ?_,fun h g => ?_,fun h g => ?_,fun h g => ?_,fun h g => ?_⟩
  · have r := readFace 2 (by decide) intervalEdge h g
    rw [h₂] at r
    exact r.trans (congrArg (fun y => (prism (F := F) (G := G) j).app _ (y,intervalEdge)) e)
  · have r := readFace 1 (by decide) intervalEdge h g
    rw [h₁] at r
    exact r.trans (congrArg (fun y => (prism (F := F) (G := E) x).app _ (y,intervalEdge)) e)
  · have r := readFace 2 (by decide) (stdSimplex.const 1 1 _) h g
    rw [h₂] at r
    have b : k.app _ (t,a) = G.val.app _ a := r.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (prismOne (F := F) (G := G) j) _) a)
    change Monoidal.Realizes (k.app _ (t,a)) _
    rw [b.trans (congrArg (fun y => G.val.app _ y) e)]
    exact moveRealizes G.val a.hom
  · obtain ⟨i,hi,hm⟩ := (mem_horn_iff_notMem_range t.val 0).mp t.property
    fin_cases i
    · exact (hi rfl).elim
    · exact (hm ⟨0,h⟩).elim
    · exact (hm ⟨1,g⟩).elim
  · have r := readFace 1 (by decide) (stdSimplex.const 1 1 _) h g
    rw [h₁] at r
    have b : k.app _ (t,a) = E.val.app _ a := r.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (prismOne (F := F) (G := E) x) _) a)
    change Monoidal.Realizes (k.app _ (t,a)) _
    rw [b.trans (congrArg (fun y => E.val.app _ y) e)]
    exact moveRealizes E.val a.hom

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open SSet Mot Mot.Day SlotRealization RimTransport
universe w
variable {I : Type w} {T V U : SSet.{v}} {X : I → SSet.{v}} {e : ∀ i, X i ⟶ T}

def Covers (e : ∀ i, X i ⟶ T) : Prop :=
  ∀ m (z : T.obj m), ∃ i y, (e i).app m y = z

theorem Covers.ext (he : Covers e) {a b : T ⟶ V} (h : ∀ i, e i ≫ a = e i ≫ b) :
    a = b := by
  ext m z
  obtain ⟨i,y,rfl⟩ := he m z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) y

theorem Covers.prod (he : Covers e) (Y : SSet.{v}) :
    Covers (X := fun i => X i ⊗ Y) (fun i => e i ▷ Y) := by
  rintro m ⟨z,t⟩
  obtain ⟨i,y,rfl⟩ := he m z
  exact ⟨i,(y,t),rfl⟩

theorem Covers.glue (he : Covers e) (a : ∀ i, X i ⟶ V)
    (ha : Matching.agree X e a) : ∃ b : T ⟶ V, ∀ i, e i ≫ b = a i := by
  obtain ⟨g,hg⟩ := Matching.descend X e a ha
  let j : T ⟶ (Matching.covered X e).toSSet :=
    { app m := ↾fun z => ⟨z, he m z⟩
      naturality := by
        intro m l α
        apply ConcreteCategory.hom_ext
        intro z
        exact Subtype.ext rfl }
  refine ⟨j ≫ g,fun i => ?_⟩
  rw [← Category.assoc,← hg i]
  have h : e i ≫ j = Matching.pack X e i := by
    ext m z
    rfl
  rw [h]

theorem Covers.comparisons (he : Covers e) {a : U ⟶ V}
    (C : ∀ i, Comparison a (X i))
    (hb : Matching.agree X e (fun i => (C i).b))
    (hd : Matching.agree X e (fun i => (C i).d))
    (hK : Matching.agree (fun i => X i ⊗ Δ[1]) (fun i => e i ▷ Δ[1]) (fun i => (C i).K)) :
    ∃ W : Comparison a T, ∀ i, W.restrict (e i) = C i := by
  obtain ⟨b,hb⟩ := he.glue _ hb
  obtain ⟨d,hd⟩ := he.glue _ hd
  obtain ⟨K,hK⟩ := (he.prod Δ[1]).glue _ hK
  have h₀ : ι₀ ≫ K = b := by
    apply he.ext
    intro i
    rw [← ι₀_comp_assoc,hK,hb,(C i).startEq]
  have h₁ : ι₁ ≫ K = d ≫ a := by
    apply he.ext
    intro i
    rw [← ι₁_comp_assoc,hK,← Category.assoc,hd,(C i).endEq]
  exact ⟨⟨b,d,K,h₀,h₁⟩,fun i => Comparison.ext (hb i) (hd i) (hK i)⟩

variable {F G E : SymmetricMonoidal.{v}} {n l : ℕ} {φ : Fin n → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1}

theorem Covers.slots (he : Covers e)
    (C : ∀ i, Data.{u,v} (F := F) (G := G) E φ f (X i))
    (hd : ∀ o, Matching.agree X e (fun i => (C i).d o))
    (hb : ∀ o, Matching.agree X e (fun i => (C i).b o))
    (hH : ∀ o, Matching.agree X e (fun i => (C i).H o)) :
    ∃ D : Data.{u,v} (F := F) (G := G) E φ f T, ∀ i, D.restrict (e i) = C i := by
  choose d ed using fun o => he.glue _ (hd o)
  choose b eb using fun o => he.glue _ (hb o)
  choose H eH using fun o => he.glue _ (hH o)
  refine ⟨⟨d,b,H,?_,?_⟩,fun i => Normal.ext (funext fun o => ed o i)
    (funext fun o => eb o i) (funext fun o => eH o i)⟩
  · intro o
    apply he.ext
    intro i
    rw [← Category.assoc,eH,← Category.assoc,ed,(C i).startEq]
  · intro o
    apply he.ext
    intro i
    rw [← Category.assoc,eH,eb,(C i).endEq]

theorem Covers.comparison_ext (he : Covers e) {a : U ⟶ V} {C D : Comparison a T}
    (h : ∀ i, C.restrict (e i) = D.restrict (e i)) : C = D :=
  Comparison.ext (he.ext fun i => congrArg Comparison.b (h i))
    (he.ext fun i => congrArg Comparison.d (h i))
    ((he.prod Δ[1]).ext fun i => congrArg Comparison.K (h i))

variable {a : value F.val n ⟶ value G.val n}
  {r : Rule.{u,v} (F := F) (G := G) E φ f a}

variable {R : Comparison (Active.pull (value E.val l) a) T}
  {L : T ⊗ Δ[1] ⟶ Active.space (value F.val n) (value E.val l)}

theorem Covers.tracks (he : Covers e)
    (A : ∀ i, Track r (R.restrict (e i)) ((e i ▷ Δ[1]) ≫ L))
    (hd : ∀ o, Matching.agree X e (fun i => (A i).C.d o))
    (hb : ∀ o, Matching.agree X e (fun i => (A i).C.b o))
    (hH : ∀ o, Matching.agree X e (fun i => (A i).C.H o))
    (hj : Matching.agree (fun i => X i ⊗ Δ[1]) (fun i => e i ▷ Δ[1]) (fun i => (A i).J.d))
    (hk : Matching.agree (fun i => (X i ⊗ Δ[1]) ⊗ Δ[1])
      (fun i => (e i ▷ Δ[1]) ▷ Δ[1]) (fun i => (A i).J.K)) :
    ∃ B : Track r R L, ∀ i, B.C.restrict (e i) = (A i).C ∧
      B.J.restrict (e i ▷ Δ[1]) = (A i).J := by
  obtain ⟨C,hC⟩ := he.slots (fun i => (A i).C) hd hb hH
  have agree : Matching.agree (fun i => X i ⊗ Δ[1]) (fun i => e i ▷ Δ[1])
      (fun i => (A i).J.b) := by
    intro m i j x y h
    change (A i).J.b.app m x = (A j).J.b.app m y
    rw [(A i).over,(A j).over]
    exact congrArg (L.app m) h
  obtain ⟨J,hJ⟩ := (he.prod Δ[1]).comparisons (fun i => (A i).J) agree hj hk
  refine ⟨⟨C,J,?_,?_,?_⟩,fun i => ⟨hC i,hJ i⟩⟩
  · exact (he.prod Δ[1]).ext fun i => (congrArg Comparison.b (hJ i)).trans (A i).over
  · apply he.comparison_ext
    intro i
    exact (congrArg (fun D => Comparison.restrict D ι₀) (hJ i)).trans (A i).first
  · apply he.comparison_ext
    intro i
    rw [r.natural,hC]
    exact (congrArg (fun D => Comparison.restrict D ι₁) (hJ i)).trans (A i).second

theorem extendTrack (hr : Lifts E φ f a r) (S : T.Subcomplex)
    (R₀ : Comparison (Active.pull (value E.val l) a) S.toSSet)
    (A : Track r R₀ ((S.ι ▷ Δ[1]) ≫ L))
    (b : Bases F E φ T) (hb : ∀ o, S.ι ≫ b o = A.C.b o) (hL : ι₁ ≫ L = r.base b) :
    ∃ (D : Comparison (Active.pull (value E.val l) a) T) (B : Track r D L),
      D.b = ι₀ ≫ L ∧ D.restrict S.ι = R₀ ∧ B.C.b = b ∧ B.C.restrict S.ι = A.C ∧
      B.J.restrict (S.ι ▷ Δ[1]) = A.J := by
  obtain ⟨C,J,hb',hC,hJ,endJ,sideJ,baseJ,rimJ⟩ :=
    hr S A.C b hb R₀ _ L rfl hL A.J A.over A.first A.second
  exact ⟨J.restrict ι₀,⟨C,J,hJ,rfl,endJ⟩,baseJ,rimJ,hb',hC,sideJ⟩

/-- Testing equality of data after restriction to every common simplex
suffices for descent, including both interval coordinates. -/
theorem Covers.glueTracks (he : Covers e)
    (A : ∀ i, Track r (R.restrict (e i)) ((e i ▷ Δ[1]) ≫ L))
    (common : ∀ {m : SimplexCategory} (i j : I)
      (x : stdSimplex.obj m ⟶ X i) (y : stdSimplex.obj m ⟶ X j),
      x ≫ e i = y ≫ e j →
        (A i).C.restrict x = (A j).C.restrict y ∧
        (A i).J.restrict (x ▷ Δ[1]) = (A j).J.restrict (y ▷ Δ[1])) :
    ∃ B : Track r R L, ∀ i, B.C.restrict (e i) = (A i).C ∧
      B.J.restrict (e i ▷ Δ[1]) = (A i).J := by
  have aux (m) (i j : I) (x : (X i).obj m) (y : (X j).obj m)
      (h : (e i).app m x = (e j).app m y) :=
    common (m := m.unop) i j (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
      (by rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,h])
  apply he.tracks A
  · intro o m i j x y h
    have w := congrArg (fun C => C.d o) (aux m i j x y h).1
    exact (SSet.yonedaEquiv.symm.injective (by
      erw [← SSet.yonedaEquiv_symm_comp,← SSet.yonedaEquiv_symm_comp]; exact w))
  · intro o m i j x y h
    have w := congrArg (fun C => C.b o) (aux m i j x y h).1
    exact (SSet.yonedaEquiv.symm.injective (by
      erw [← SSet.yonedaEquiv_symm_comp,← SSet.yonedaEquiv_symm_comp]; exact w))
  · intro o m i j x y h
    have w := congrArg (fun C => C.H o) (aux m i j x y h).1
    exact (SSet.yonedaEquiv.symm.injective (by
      erw [← SSet.yonedaEquiv_symm_comp,← SSet.yonedaEquiv_symm_comp]; exact w))
  · rintro m i j ⟨x,t⟩ ⟨y,s⟩ h
    obtain rfl : t = s := congrArg Prod.snd h
    have w := congrArg Comparison.d (aux m i j x y (congrArg Prod.fst h)).2
    let idm : (stdSimplex.obj m.unop : SSet.{v}).obj m := stdSimplex.objEquiv.symm (𝟙 _)
    have z := congrArg (fun g => g.app m (show (stdSimplex.obj m.unop ⊗ Δ[1] : SSet.{v}).obj m from (idm,t))) w
    change (A i).J.d.app m ((SSet.yonedaEquiv.symm x).app m idm,t) =
      (A j).J.d.app m ((SSet.yonedaEquiv.symm y).app m idm,t) at z
    simpa only [show (SSet.yonedaEquiv.symm x).app m idm = x from SSet.yonedaEquiv.apply_symm_apply x,
      show (SSet.yonedaEquiv.symm y).app m idm = y from SSet.yonedaEquiv.apply_symm_apply y] using z
  · rintro m i j ⟨⟨x,t⟩,u⟩ ⟨⟨y,s⟩,v⟩ h
    obtain rfl : u = v := congrArg Prod.snd h
    obtain rfl : t = s := congrArg Prod.snd (congrArg Prod.fst h)
    have w := congrArg Comparison.K (aux m i j x y (congrArg Prod.fst (congrArg Prod.fst h))).2
    let idm : (stdSimplex.obj m.unop : SSet.{v}).obj m := stdSimplex.objEquiv.symm (𝟙 _)
    have z := congrArg (fun g => g.app m (show ((stdSimplex.obj m.unop ⊗ Δ[1]) ⊗ Δ[1] : SSet.{v}).obj m from ((idm,t),u))) w
    change (A i).J.K.app m (((SSet.yonedaEquiv.symm x).app m idm,t),u) =
      (A j).J.K.app m (((SSet.yonedaEquiv.symm y).app m idm,t),u) at z
    simpa only [show (SSet.yonedaEquiv.symm x).app m idm = x from SSet.yonedaEquiv.apply_symm_apply x,
      show (SSet.yonedaEquiv.symm y).app m idm = y from SSet.yonedaEquiv.apply_symm_apply y] using z

/-- A comparison on the whole flag cube that still carries its extension
in slot coordinates, with the original track on the rim. -/
def TrackedLift {S : T.Subcomplex} (r : Rule.{u,v} (F := F) (G := G) E φ f a)
    (R₀ : Comparison (Active.pull (value E.val l) a) S.toSSet)
    (L : T ⊗ Δ[1] ⟶ Active.space (value F.val n) (value E.val l))
    (A : Track r R₀ ((S.ι ▷ Δ[1]) ≫ L)) (b : Bases F E φ T)
    (D : Comparison (Active.pull (value E.val l) a) T) : Prop :=
  ∃ B : Track r D L, B.C.b = b ∧ B.C.restrict S.ι = A.C ∧
    B.J.restrict (S.ι ▷ Δ[1]) = A.J

theorem transportTrack {S : T.Subcomplex} {q : U ⟶ V} (b₀ : T ⟶ V) (R₀ : Comparison q S.toSSet)
    (hr : Lifts E φ f a r) (R' : Comparison (Active.pull (value E.val l) a) S.toSSet)
    (b' : T ⟶ Active.space (value F.val n) (value E.val l))
    (eu : U = Active.space (value G.val n) (value E.val l))
    (ev : V = Active.space (value F.val n) (value E.val l))
    (eq : HEq q (Active.pull (value E.val l) a)) (eR : HEq R₀ R') (eb : HEq b₀ b')
    (A : Track r R' ((S.ι ▷ Δ[1]) ≫ L))
    (b : Bases F E φ T) (hb : ∀ o, S.ι ≫ b o = A.C.b o)
    (h₀ : ι₀ ≫ L = b') (h₁ : ι₁ ≫ L = r.base b) :
    ∃ (D : Comparison q T) (D' : Comparison (Active.pull (value E.val l) a) T),
      D.b = b₀ ∧ D.restrict S.ι = R₀ ∧ HEq D D' ∧ TrackedLift r R' L A b D' := by
  subst U V
  obtain rfl := eq_of_heq eq
  obtain rfl := eq_of_heq eR
  obtain rfl := eq_of_heq eb
  obtain ⟨D,B,h,g,d,c,k⟩ := extendTrack hr S R₀ A b hb h₁
  exact ⟨D,D,h.trans h₀,g,HEq.rfl,B,d,c,k⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories SSet Active RimTransport SlotRealization
open Boundary (last)
variable {m : SimplexCategory} {i : Index m}

/-- One of the two faces at an internal index of a flag cube. -/
structure Cut (i : Index m) where
  j : Index m
  left : i < j
  right : j < last m
  included : Bool

def face (c : Cut i) : (Active.rim.{v} i).toSSet.Subcomplex where
  obj _ := {z | ∀ t, c.j ∈ z.val.down.val t ↔ c.included = true}
  map := by
    intro p q α z hz t
    exact hz (α.unop.toOrderHom t)

theorem onRim (i : Index m) :
    Covers (X := fun c : Cut i => (face.{v} c).toSSet) (fun c => (face c).ι) := by
  intro p z
  obtain ⟨j,l,r,h|h⟩ := z.property
  · exact ⟨⟨j,l,r,false⟩,⟨z,fun t => iff_of_false (h t) (by exact Bool.false_ne_true)⟩,rfl⟩
  · exact ⟨⟨j,l,r,true⟩,⟨z,fun t => iff_of_true (h t) rfl⟩,rfl⟩

variable (P : MotCategoriesQuasi.Panel.{v} (0 : Index m)) (hi : i.val = 1) (hl : i < last m)

def actualRim :
    Comparison (Active.pull (P.ob (last m)).val (headMap P hl)) (Active.rim i).toSSet :=
  ⟨(Active.rim i).ι ≫ baseMap P hi hl, rimMap P hi, wallMap P hi hl,
    wall_zero P hi hl,wall_one P hi hl⟩

def ofComparison (D : Comparison (Active.pull (P.ob (last m)).val (headMap P hl))
      (Core.flags i (last m))) (h : D.b = baseMap P hi hl)
    (g : D.restrict (Active.rim i).ι = actualRim P hi hl) : Solution P hi hl where
  d := D.d
  K := D.K
  rimEq := congrArg Comparison.d g
  wallEq := congrArg Comparison.K g
  startEq := D.startEq.trans h
  endEq := D.endEq

variable {F G E : SymmetricMonoidal.{v}} {n l : ℕ} {φ : Fin n → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val n ⟶ value G.val n}
  {r : Rule.{u,v} (F := F) (G := G) E φ f a}

/-- Fill using the actual three maps, keeping the extended comparison
and the chosen deformation relative to the rim. -/
theorem fillTracked {H : Outer.{v} m} (reads : Reads H P)
    (hr : Lifts E φ f a r)
    (R : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
    (b₀ : Core.flags i (last m) ⟶ Active.space (value F.val n) (value E.val l))
    (eu : Active.MapAt P i (last m) = Active.space (value G.val n) (value E.val l))
    (ev : Active.MapAt P 0 (last m) = Active.space (value F.val n) (value E.val l))
    (eq : HEq (Active.pull (P.ob (last m)).val (headMap P hl)) (Active.pull (value E.val l) a))
    (eR : HEq (actualRim P hi hl) R) (eb : HEq (baseMap P hi hl) b₀)
    (L : Core.flags i (last m) ⊗ Δ[1] ⟶ Active.space (value F.val n) (value E.val l))
    (A : Track r R (((Active.rim i).ι ▷ Δ[1]) ≫ L))
    (b : Bases F E φ (Core.flags i (last m))) (hb : ∀ o, (Active.rim i).ι ≫ b o = A.C.b o)
    (h₀ : ι₀ ≫ L = b₀) (h₁ : ι₁ ≫ L = r.base b) :
    ∃ (D : Comparison (Active.pull (P.ob (last m)).val (headMap P hl)) (Core.flags i (last m)))
      (D' : Comparison (Active.pull (value E.val l) a) (Core.flags i (last m))),
      D.b = baseMap P hi hl ∧ D.restrict (Active.rim i).ι = actualRim P hi hl ∧
      HEq D D' ∧ TrackedLift r R L A b D' ∧
      ∃ σ : stdSimplex.obj m ⟶ Categories.{v}, H = (horn m.len 0).ι ≫ σ := by
  obtain ⟨D,D',h,g,e,t⟩ := transportTrack (S := Active.rim i) (baseMap P hi hl)
    (actualRim P hi hl) hr R b₀ eu ev eq eR eb A b hb h₀ h₁
  exact ⟨D,D',h,g,e,t,Active.fill hi (hl := hl) (ofComparison P hi hl D h g) reads⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day SSet Operations Invariance SlotRealization Live Opposite
variable {F G E : SymmetricMonoidal.{v}} {n : SimplexCategory} {R : SSet.{v+1}}
  {f : value F.val 1 ⟶ value G.val 1} {T U : SSet.{v}} {a b : ℕ}
  {φ : Fin a → Option (Fin b)}

/-- The input coordinates of a selected branch use the enumeration of
the original output fiber, even if the mask has a different enumeration. -/
def selectedBase (g : R ⟶ strong F E) (x : Chain.{v} n) (t : n ⟶ ⦋1⦌)
    (z : R.obj (op n)) (i : Index n) (hi : t.toOrderHom i = 0)
    (hj : t.toOrderHom (last n) = 1) :
    Bases F E (tailMap x i) (Core.flags i (last n)) :=
  fun o => Slot.coordinate g (mark x (output x o) ⋙ selected) t z i (last n)
    hi hj (finalOutput x o) ≫
    Core.induced ((MonoidalClosed.pre
      (Operations.reindex (value F.val 1) (reorder x o i))).app (value E.val 1))

def normal (c : Slot.Choices.{u,v} f (value E.val 1)) (B : Bases F E φ T) :
    Data.{u,v} (F := F) (G := G) E φ f T where
  d o := B o ≫ c.extend _
  b := B
  H o := B o ≫ c.path _
  startEq o := by rw [Category.assoc,c.start,Category.assoc]
  endEq o := by rw [Category.assoc,c.stop,Category.comp_id]

lemma normal_pre (c : Slot.Choices.{u,v} f (value E.val 1)) (B : Bases F E φ T) (u : U ⟶ T) :
    (normal (G := G) c B).restrict u = normal (G := G) c (fun o => u ≫ B o : Bases F E φ U) :=
  Normal.ext (funext fun _ => (Category.assoc _ _ _).symm) rfl
    (funext fun _ => (Category.assoc _ _ _).symm)

theorem selectedRepresentatives
    {j : Vertex (strong F G)} (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (restriction.{u,v} f D n))
    (g : R ⟶ strong F E) (x : Chain.{v} n) (t : n ⟶ ⦋1⦌)
    (z : R.obj (op n)) (i : Index n) (hi : t.toOrderHom i = 0)
    (ht : t.toOrderHom (last n) = 1)
    (c : Slot.Choices.{u,v} f (value E.val 1)) :
    let B := selectedBase g x t z i hi ht
    ∃ (q : value F.val (x.obj i).size ⟶ value G.val (x.obj i).size)
      (r : Rule.{u,v} (F := F) (G := G) E (tailMap x i) f q),
      Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
        (some : Fin (x.obj i).size → Option (Fin (x.obj i).size))) q ∧
      Lifts E (tailMap x i) f q r ∧
      ∀ {U : SSet.{v}} (u : U ⟶ Core.flags i (last n)),
        (r.run (normal (G := G) c B)).restrict u =
          r.run (normal (G := G) c (fun o => u ≫ B o : Bases F E (tailMap x i) U)) := by
  intro B
  obtain ⟨q,hq⟩ := Transitions.diagonalExists (F := F) (G := G) j
    (some : Fin (x.obj i).size → Option (Fin (x.obj i).size))
  obtain ⟨r,hr⟩ := SlotRealization.realization (F := F) (G := G) (E := E) (j := j) hj he hy (tailMap x i) hq
  refine ⟨q,r,hq,hr,?_⟩
  intro U u
  rw [r.natural,normal_pre]

open FlagAction Mot.SmallCategories
open MotMappingCore.LongHom (part part_ok)
universe w
/-- Evaluate a panel after arbitrarily many simultaneous insertions.
Each forced index gives a factorization of this same action. -/
lemma panelFactor {m : SimplexCategory} {I : Type w} {i j : Index n}
    (D : Transitions.base ⊗ R ⟶ Categories.{v}) (x : Chain.{v} n)
    (mask : Mask x) (time : Δ[1].obj (op n)) (p : R.obj (op n))
    (r : I → Set.Icc i j) (t : I → (T ⟶ Δ[1]))
    (s : (Core.flags.{v} i j).obj (op m)) (z : T.obj (op m)) (d : I)
    (hd : ∀ a, stdSimplex.asOrderHom ((t d).app _ z) a = 1) :
    let X := panel D x mask time p
    let y := ((insertMany r t).app _ (s,z)).down
    let h := y.property
    ∃ w : ∀ a, (r d).val ∈ y.val a, ∀ u,
      run (Core.family (((insertMany r t ≫ actions X i j).app _ (s,z)).val)) u =
        run (X.act _ j m (part y.val (r d).val j)
          (part_ok h.1 w (fun a => (h.2 a).2.1) (r d).property.2))
          (run (X.act i _ m (part y.val i (r d).val)
            (part_ok h.1 (fun a => (h.2 a).1) w (r d).property.1)) u) :=
  simultaneous (panel D x mask time p) r t s z d hd

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories FlagAction Live SSet Opposite
universe w
variable {m n : SimplexCategory} {i j : Index m} {I : Type w}
  {T : SSet.{v}} {R : SSet.{v+1}}

/-- Inserting any family of common cuts before or after pulling back a
panel gives the same action, even for repeated cuts and degeneracies. -/
lemma panelInsertions (D : Transitions.base ⊗ R ⟶ Categories.{v}) (x : Chain.{v} n)
    (d : Mask x) (time : Δ[1].obj (op n)) (p : R.obj (op n)) (α : m ⟶ n)
    (r : I → Set.Icc i j) (t : I → (T ⟶ Δ[1])) :
    HEq (insertMany r t ≫ actions
      (panel D (cut x α) (atVertex x d (α.toOrderHom (last m)))
        (Δ[1].map α.op time) (R.map α.op p)) i j)
      ((FlagAction.reindex α i j ▷ T) ≫ insertMany (moveCuts α r) t ≫
        actions (panel D x d time p) (α.toOrderHom i) (α.toOrderHom j)) := by
  have aux (Y : Simplex.{v} m) (e : (panel D x d time p).restrict α = Y) :
      HEq (insertMany r t ≫ actions Y i j)
        ((FlagAction.reindex α i j ▷ T) ≫ insertMany (moveCuts α r) t ≫
          actions (panel D x d time p) (α.toOrderHom i) (α.toOrderHom j)) := by
    subst Y
    apply heq_of_eq
    erw [actions_restrict,← Category.assoc,insertMany_reindex,Category.assoc]
  exact aux _ (panel_cut D x d time p α)

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot SSet Mot.SmallCategories MotCategoriesQuasi Active FlagAction Opposite
open Restriction.Boundary (last)
open MotMappingCore.LongHom (Visible Fixes)
variable {n : SimplexCategory} {i : Index n}
  {P : Panel.{v} (0 : Index n)} {hi : i.val = 1} {hl : i < last n}
  {H : Outer.{v} n}

/-- A concrete filler, so future comparisons can refer to its action maps. -/
def cell (L : Solution P hi hl) : Simplex.{v} n :=
  Core.assemble P.ob (fun a => (P.ob a).property) L.maps
    (fun _ _ _ h _ => actUnit L h) (fun _ _ _ _ _ _ _ h g d e => actComp L h g d e)

lemma cell_actions (L : Solution P hi hl) (a b : Index n) :
    actions (cell L) a b = L.maps a b := by
  ext m z
  apply Subtype.ext
  exact Core.encode_family _

lemma cell_tracks (L : Solution P hi hl) :
    actions (cell L) i (last n) = L.d ∧
    actions (cell L) 0 (last n) = Active.split hl ≫ L.K := by
  rw [cell_actions,cell_actions,maps₀,maps₁]
  exact ⟨rfl,rfl⟩

lemma cell_restrict (L : Solution P hi hl) (W : Reads H P)
    {m : SimplexCategory} (α : m ⟶ n) {p : n ⟶ n}
    (d : MotMappingCore.LongHom.Missing 0 p)
    (hp : ∀ x, p.toOrderHom (α.toOrderHom x) = α.toOrderHom x) :
    (cell L).restrict α = (chart H p d).restrict α := by
  refine diagram_ext _ _ (funext fun x => W.obj d _ (hp x)) ?_
  intro a b l s h
  have hf : Fixes p (imageFlag α s) := by
    intro t y hy
    obtain ⟨x,_,rfl⟩ := hy
    exact hp x
  have hv : Visible 0 (imageFlag α s) := by
    obtain ⟨j,hj,miss⟩ := d
    refine ⟨j,hj,fun t w => miss j ?_⟩
    exact hf t j w
  have e := actVisible L (admissible_image α h) hv
  exact HEq.trans (heq_of_eq e) (W.rows _ hv d hf)

theorem cell_horn (L : Solution P hi hl) (W : Reads H P) :
    H = (horn n.len 0).ι ≫ SSet.yonedaEquiv.symm
      (show Categories.obj (op n) from cell L) := by
  ext m z
  obtain ⟨p,d,h,e⟩ := chartAt z H
  exact e.trans (cell_restrict L W _ d h).symm

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day SSet RimTransport SlotRealization
variable {F G E : SymmetricMonoidal.{v}} {T : SSet.{v}} {n l : ℕ}
  {φ : Fin n → Option (Fin l)} {f : value F.val 1 ⟶ value G.val 1}
  {a : value F.val n ⟶ value G.val n}
  {r : Rule.{u,v} (F := F) (G := G) E φ f a}

/-- If a single normal representative has already been fixed on the
cube, the transport step can retain it exactly on all later cuts. -/
theorem prescribed
    [Quasicategory (value E.val l)] (S : T.Subcomplex)
    (R : Comparison (Active.pull (value E.val l) a) S.toSSet)
    (L : T ⊗ Δ[1] ⟶ Active.space (value F.val n) (value E.val l))
    (A : Track r R ((S.ι ▷ Δ[1]) ≫ L))
    (C : Data.{u,v} (F := F) (G := G) E φ f T)
    (hC : C.restrict S.ι = A.C) (hL : ι₁ ≫ L = r.base C.b) :
    ∃ (D : Comparison (Active.pull (value E.val l) a) T) (B : Track r D L),
      D.b = ι₀ ≫ L ∧ D.restrict S.ι = R ∧ B.C = C ∧ B.J.restrict (S.ι ▷ Δ[1]) = A.J := by
  have e : A.J.restrict ι₁ = (r.run C).restrict S.ι := by
    rw [r.natural,hC,A.second]
  obtain ⟨J,hJ,t,k,b,g⟩ := RimTransport.active (D := value E.val l) a S (r.run C) R _ L rfl
    (hL.trans (r.run_b C).symm) A.J A.over A.first e
  exact ⟨J.restrict ι₀,⟨C,J,hJ,rfl,t⟩,b,g,rfl,k⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active RimTransport
open Boundary (last)

private theorem changeObjects {A B D A' B' D' T : SSet.{v}} {a : A ⟶ B} {a' : A' ⟶ B'}
    (S : T.Subcomplex) (R : Comparison (Active.pull D a) S.toSSet)
    (b : T ⟶ Active.space A D)
    (x : A = A') (y : B = B') (z : D = D')
    (e : eqToHom x.symm ≫ a ≫ eqToHom y = a') :
    ∃ (R' : Comparison (Active.pull D' a') S.toSSet) (b' : T ⟶ Active.space A' D'),
      Active.space B D = Active.space B' D' ∧ Active.space A D = Active.space A' D' ∧
      HEq (Active.pull D a) (Active.pull D' a') ∧ HEq R R' ∧ HEq b b' := by
  subst A' B' D'
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at e
  subst a'
  exact ⟨R,b,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

/-- Identify the actual comparison with one on the three labelled arities
using just the labels on the vertical edge and the long edge. -/
theorem identify {m : SimplexCategory} {i k : Index m} (hi : i.val = 1)
    (hk : k.val = 2) (hn : 3 ≤ m.len) (hl : i < last m)
    {P : MotCategoriesQuasi.Panel.{v} (0 : Index m)} {H : Outer.{v} m} (W : Reads H P)
    {A B D : SSet.{v}} {a : A ⟶ B} {p : B ⟶ D}
    (ha : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) a)
    (hp : Monoidal.Realizes (hornEdge hn H i (last m) (Fin.le_last _)) p) :
    ∃ (R : Comparison (Active.pull D a) (Active.rim i).toSSet)
      (b : Core.flags i (last m) ⟶ Active.space A D),
      Active.MapAt P i (last m) = Active.space B D ∧
      Active.MapAt P 0 (last m) = Active.space A D ∧
      HEq (Active.pull (P.ob (last m)).val (headMap P hl)) (Active.pull D a) ∧
      HEq (actualRim P hi hl) R ∧ HEq (baseMap P hi hl) b := by
  have h : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) (headMap P hl) :=
    W.edge hn _ (visibleLeft (pairOK (Fin.zero_le i) _) hl)
  obtain ⟨x,y,e⟩ := realizesEq h ha
  obtain ⟨_,z,_⟩ := realizesEq (W.edge hn _ (pairSeen hi hk hn)) hp
  exact changeObjects (Active.rim i) (actualRim P hi hl) (baseMap P hi hl) x y z e

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.SmallCategories Mot.Day Active SSet Opposite MotMappingCopowers
open MotMappingCore MotMappingCore.Pointwise MotYonedaFree MotYonedaFree.Transport
open Boundary (last)
variable {m n : SimplexCategory} {i j : Index n} {A B T : SSet.{v}}

def least (p : i ≤ j) : Vertex (Core.flags.{v} i j) := ⟨⟨_,pairOK p _⟩⟩

def grow (_p : i ≤ j) (s : Flag n m) (t : Index m →o Fin 2) : Flag n m :=
  fun a => {i,j} ∪ {x | t a = 1 ∧ x ∈ s a}

lemma growOK (p : i ≤ j) {s : Flag n m} (h : Admissible i j s) (t : Index m →o Fin 2) :
    Admissible i j (grow p s t) := by
  constructor
  · rintro a b e x (w|⟨u,w⟩)
    · exact Or.inl w
    exact Or.inr ⟨by have := t.monotone e; omega,h.1 e w⟩
  intro a
  refine ⟨Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),?_⟩
  rintro x (w|w)
  · exact ((pairOK p m).2 a).2.2 w
  exact (h.2 a).2.2 w.2

def growFlags (p : i ≤ j) : Core.flags.{v} i j ⊗ Δ[1] ⟶ Core.flags i j where
  app _ := ↾fun z => ⟨⟨_,growOK p z.1.down.property (stdSimplex.asOrderHom z.2)⟩⟩
  naturality _ _ _ := rfl

lemma growEnds (p : i ≤ j) :
    ι₀ ≫ growFlags.{v} p = SSet.const (least p) ∧ ι₁ ≫ growFlags.{v} p = 𝟙 _ := by
  constructor
  · ext m s
    apply ULift.ext
    apply Subtype.ext
    funext a
    change {i,j} ∪ {x | (0 : Fin 2) = 1 ∧ x ∈ s.down.val a} = {i,j}
    simp
  · ext m s
    apply ULift.ext
    apply Subtype.ext
    funext a
    change {i,j} ∪ {x | (1 : Fin 2) = 1 ∧ x ∈ s.down.val a} = s.down.val a
    simp only [true_and, Set.ofPred_mem_eq]
    exact Set.union_eq_self_of_subset_left (by
      rintro z (rfl|w)
      · exact (s.down.property.2 a).1
      exact (show z = j from w).symm ▸ (s.down.property.2 a).2.1)

lemma fromLeast (p : i ≤ j) (b : Core.flags i j ⟶ B) :
    Step (SSet.const (b.app _ (least p))) b := by
  refine ⟨growFlags p ≫ b,?_,?_⟩
  · rw [← Category.assoc,(growEnds p).1,SSet.const_comp]
  · rw [← Category.assoc,(growEnds p).2,Category.id_comp]

lemma pathFromCommon [B.KanComplex] {a b c : T ⟶ B} (h : Step a b) (k : Step a c) :
    Step b c := by
  obtain ⟨K,s,t⟩ := k
  obtain ⟨L,u,w⟩ := h
  obtain ⟨R,l,r,_⟩ := MotKan.moveStart ⊥ K L (u.trans s.symm) (by
    ext m x
    exact False.elim x.1.property)
  exact ⟨R,l.trans w,r.trans t⟩

lemma constantPath [B.Quasicategory] (x y : Vertex (Active.space A B))
    (h : NaturallyEquivalent (unname x.val) (unname y.val)) :
    Step (SSet.const (X := T) x) (SSet.const y) := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  rw [NaturallyEquivalent,namedUnname,namedUnname] at h
  obtain ⟨e,he⟩ := representative h.some.hom
  have good : MotMappingCore.Pointwise.Good e.edge := by
    rw [good_iff,he]; exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩
  let a : (Active.space A B) _⦋1⦌ := ⟨e.edge,Invariance.edgeInCore good⟩
  let d : Edge x y := Edge.mk a (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  obtain ⟨H,l,r⟩ := MotKan.edgePath d
  let u : T ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨(u ▷ Δ[1]) ≫ H,by rw [ι₀_comp_assoc,l,comp_const],by rw [ι₁_comp_assoc,r,comp_const]⟩

lemma deformFlags [B.Quasicategory] (p : i ≤ j) (a b : Core.flags i j ⟶ Active.space A B)
    (h : NaturallyEquivalent (unname (a.app _ (least p)).val) (unname (b.app _ (least p)).val)) :
    Step a b := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (Active.space A B).KanComplex := MotCategoriesQuasi.coreKan (C := Mapping A B)
  exact pathFromCommon (fromLeast p a)
    (pathFromCommon (constantPath _ _ (Transitions.rev h)) (fromLeast p b))

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.SmallCategories Mot.Day Active SSet Opposite MotMappingCopowers
open MotMappingCore MotMappingCore.LongHom MotYonedaFree MotYonedaFree.Transport
open Boundary (last)
open SlotRealization Operations Transitions
variable {m n : SimplexCategory} {i : Index n} {A B T : SSet.{v}}

lemma baseLeast (P : MotCategoriesQuasi.Panel.{v} (0 : Index n))
    (hi : i.val = 1) (hl : i < last n)
    (v : Visible 0 (pairFlag (0 : Index n) (last n) ⦋0⦌)) :
    unname ((baseMap P hi hl).app _ (least (Fin.le_last i))).val =
      edgeOf P (Fin.zero_le (last n)) v := by
  ext m x
  refine (sample (m := m.unop) (baseMap P hi hl) (least (Fin.le_last i)) x).trans ?_
  rw [baseMap,ev_known]
  have e : cone i (pairFlag i (last n) m.unop) (OrderHom.const _ 0) =
      pairFlag 0 (last n) m.unop := by
    funext a
    ext z
    simp only [cone,pairFlag,Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,
      Set.mem_insert_iff]
    change (z = 0 ∨ (z = i ∨ z = last n) ∧ (z ≠ i ∨ (0 : Fin 2) = 1)) ↔ _
    have := hl.ne'
    grind
  have w : Visible 0 (pairFlag (0 : Index n) (last n) m.unop) := by
    obtain ⟨j,h,k⟩ := v
    exact ⟨j,h,fun _ => k 0⟩
  suffices ∀ (s : Flag n m.unop) (h : Admissible 0 (last n) s)
      (c : Nonempty (MotMappingCore.LongHom.Cut 0 0 (last n) s)), s = pairFlag 0 (last n) m.unop →
      readCut P h c x = (edgeOf P (Fin.zero_le (last n)) v).app m x from
    this _ (coneOK hl (pairOK (Fin.le_last i) m.unop) (OrderHom.const _ 0)) ⟨atStart (coneOK hl (pairOK (Fin.le_last i) m.unop) (OrderHom.const _ 0)) (coneZero hi _)⟩ e
  rintro _ h c rfl
  exact MotCategoriesQuasi.via_visible P h w _ x

variable {F G E : SymmetricMonoidal.{v}} {r k : ℕ} {φ : Fin r → Option (Fin k)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}

def modelBases (φ : Fin r → Option (Fin k)) (g : value F.val 1 ⟶ value E.val 1) :
    Bases F E φ T :=
  fun o => SSet.const ((MotCategories.vertexCore _).symm
    (Named (mixed E g (Core.arity φ o))))

lemma readNamed (g : A ⟶ B) : read (Core.family (Named g)) = g := by
  apply_fun Named using Function.LeftInverse.injective (@unnameNamed A B)
  rw [readEncode,Core.encode_family]

lemma readCollect (d : Fin k → Mot.Family ⦋0⦌ A B) :
    read (collect d) = collect (fun o => read (d o)) := rfl

lemma bundlePoint (φ : Fin r → Option (Fin k)) (d : ∀ o, power A (Core.arity φ o) ⟶ B)
    (t : Vertex T) :
    (Core.bundleMap φ (fun o => SSet.const ((MotCategories.vertexCore _).symm
      (Named (d o))))).app _ t = Named (assemble φ d) := by
  change Core.encode (collect (fun o => Core.family
    (((MonoidalClosed.pre (Core.select A φ o)).app B).app _
      (Named (d o))))) = _
  rw [← readEncode,readCollect]
  apply congrArg Named
  apply congrArg collect
  funext o
  rw [namedPre,readNamed]

lemma modelBundle (g : value F.val 1 ⟶ value E.val 1) (t : Vertex T) :
    (Core.bundleMap φ (modelBases (F := F) (E := E) φ g)).app _ t =
      Named (assemble φ (fun o => mixed E g (Core.arity φ o))) := by
  exact bundlePoint φ (fun o => mixed E g (Core.arity φ o)) t

lemma modelValue (R : Rule.{u,v} (F := F) (G := G) E φ f a)
    (g : value F.val 1 ⟶ value E.val 1) (t : Vertex T) :
    unname ((R.base (modelBases (F := F) (E := E) φ g)).app _ t).val =
      Unary.extensionModel (G := F) E g φ := by
  change unname (((R.base _ ≫ (core _).ι).app _ t)) = _
  rw [R.base_eq,NatTrans.comp_app,ConcreteCategory.comp_apply,modelBundle,coord,
    NatTrans.comp_app,ConcreteCategory.comp_apply,namedPre,namedPost,unnameNamed]
  exact Category.assoc _ _ _

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.SmallCategories Mot.Day Active SSet Opposite MotMappingCopowers
open MotMappingCore MotMappingCore.LongHom MotYonedaFree.Transport
open Boundary (last)
open SlotRealization Operations Transitions RimTransport
variable {n : SimplexCategory} {i k : Index n} {A B A' B' T : SSet.{v}}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}

private lemma relabelValue (b : T ⟶ Active.space A B) (b' : T ⟶ Active.space A' B')
    (h : HEq b b') (p : Vertex T) (d : A' ⟶ B') (x : A = A') (y : B = B')
    (e : eqToHom x.symm ≫ unname (b.app _ p).val ≫ eqToHom y = d) :
    unname (b'.app _ p).val = d := by
  subst A' B'
  obtain rfl := eq_of_heq h
  simpa using e

/-- The bottom of an actual comparison cube admits a deformation to the
assembled mixed model, including for inactive arrows and several outputs.
This assertion does not prescribe a deformation on the rim. -/
theorem deformBase (hi : i.val = 1) (hl : i < last n) (hn : 3 ≤ n.len)
    {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {H : Outer.{v} n} (W : Reads H P)
    (b : Core.flags i (last n) ⟶ Active.space (value F.val r) (value E.val l))
    (eb : HEq (baseMap P hi hl) b)
    {x : Vertex (strong F E)} {g : value F.val 1 ⟶ value E.val 1}
    (hg : component (F := F) (G := E) x g)
    (hx : hornEdge hn H 0 (last n) (Fin.zero_le _) =
      Transitions.diagonal (F := F) (G := E) x φ)
    (R : Rule.{u,v} (F := F) (G := G) E φ f a) :
    Step b (R.base (modelBases (F := F) (E := E) φ g)) := by
  have := valueQuasi E l
  apply deformFlags (Fin.le_last i)
  rw [modelValue]
  obtain ⟨_,_,_,all⟩ := strongComparison x g hg
  obtain ⟨d,hd,_,_,eq⟩ := all φ
  rw [← hx] at hd
  have vis : Visible 0 (pairFlag (0 : Index n) (last n) ⦋0⦌) := by
    refine ⟨i,by intro e; subst i; simp at hi,?_⟩
    rintro t (e|e)
    · subst i
      simp at hi
    exact hl.ne e
  obtain ⟨s,t,e⟩ := realizesEq (W.edge hn (Fin.zero_le (last n)) vis) hd
  rw [← baseLeast P hi hl vis] at e
  rw [relabelValue _ _ eb _ _ s t e]
  exact eq

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.SmallCategories Mot.Day Active SSet MotMappingCopowers MotKan RimTransport
open CategoryTheory.Limits
variable {U V T : SSet.{v}} {q : U ⟶ V}

private lemma square [V.KanComplex] (D A B : T ⊗ Δ[1] ⟶ V)
    (s : ι₁ ≫ A = ι₀ ≫ D) (t : ι₁ ≫ B = ι₁ ≫ D) :
    ∃ K : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ V, ι₁ ≫ K = D ∧
      (ι₀ ▷ Δ[1]) ≫ K = A ∧ (ι₁ ▷ Δ[1]) ≫ K = B := by
  let e := T ◁ (∂Δ[1] : SSet.Subcomplex Δ[1]).ι
  have : Mono e := (tensorLeft T).map_mono ∂Δ[1].ι
  let side := interchange T ≫ both A B
  have a : ι₁ ≫ side = e ≫ D := by
    apply both_ext
    · exact s
    · exact t
  obtain ⟨K,u,k⟩ := extendHomotopy e D side a
  refine ⟨K,u,?_,?_⟩
  · change (ins T 0 ▷ Δ[1]) ≫ (e ▷ Δ[1]) ≫ K = _
    rw [k]
    rfl
  · change (ins T 1 ▷ Δ[1]) ≫ (e ▷ Δ[1]) ≫ K = _
    rw [k]
    rfl

lemma byOutput {R C : Comparison q T} (d : R.d = C.d) (k : R.K = C.K) : R = C :=
  Comparison.ext (by rw [← R.startEq,k,C.startEq]) d k

/-- With the base allowed to vary, a deformation of the output determines
a deformation of the comparison, including both comparison paths. -/
lemma moveOutput [V.KanComplex] (R C : Comparison q T) (h : Step R.d C.d) :
    ∃ J : Comparison q (T ⊗ Δ[1]), J.restrict ι₀ = R ∧ J.restrict ι₁ = C := by
  obtain ⟨d,h₀,h₁⟩ := h
  obtain ⟨K,t,l,r⟩ := square (d ≫ q) R.K C.K
    (by rw [R.endEq,← Category.assoc,h₀]) (by rw [C.endEq,← Category.assoc,h₁])
  let J : Comparison q (T ⊗ Δ[1]) := ⟨ι₀ ≫ K,d,K,rfl,t⟩
  exact ⟨J,byOutput h₀ l,byOutput h₁ r⟩

/-- Extend a path with both ends fixed when the whole shape contracts
to a point of its subcomplex by a homotopy preserving that subcomplex. -/
lemma extendContracted [V.KanComplex] (S : T.Subcomplex) (x : Vertex S.toSSet)
    (G : T ⊗ Δ[1] ⟶ T) (g : S.toSSet ⊗ Δ[1] ⟶ S.toSSet)
    (h : g ≫ S.ι = (S.ι ▷ Δ[1]) ≫ G)
    (g₀ : ι₀ ≫ g = SSet.const x) (g₁ : ι₁ ≫ g = 𝟙 _)
    (G₀ : ι₀ ≫ G = SSet.const x.val) (G₁ : ι₁ ≫ G = 𝟙 _)
    (a b : T ⟶ V) (L : S.toSSet ⊗ Δ[1] ⟶ V)
    (l : ι₀ ≫ L = S.ι ≫ a) (r : ι₁ ≫ L = S.ι ≫ b) :
    ∃ K : T ⊗ Δ[1] ⟶ V, ι₀ ≫ K = a ∧ ι₁ ≫ K = b ∧ (S.ι ▷ Δ[1]) ≫ K = L := by
  let B := SSet.boundary.{v} 1
  let D := S.unionProd B
  let j := Subcomplex.unionProd.ι₁ S B
  let k := Subcomplex.unionProd.ι₂ S B
  let po := Subcomplex.unionProd.isPushout S B
  let sq := po.map (tensorRight Δ[1])
  let ends := interchange T ≫ both (G ≫ a) (G ≫ b)
  let swap : (S.toSSet ⊗ Δ[1]) ⊗ Δ[1] ⟶ (S.toSSet ⊗ Δ[1]) ⊗ Δ[1] :=
    { app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
      naturality := by intros; rfl }
  let edge := swap ≫ (g ▷ Δ[1]) ≫ L
  have w : ((S.ι ▷ (B : SSet)) ▷ Δ[1]) ≫ ends =
      ((S.toSSet ◁ B.ι) ▷ Δ[1]) ≫ edge := by
    apply sideExt
    · change (S.ι ▷ Δ[1]) ≫ G ≫ a = ι₀ ≫ (g ▷ Δ[1]) ≫ L
      rw [ι₀_comp_assoc,l,← Category.assoc,← h,Category.assoc]
    · change (S.ι ▷ Δ[1]) ≫ G ≫ b = ι₁ ≫ (g ▷ Δ[1]) ≫ L
      rw [ι₁_comp_assoc,r,← Category.assoc,← h,Category.assoc]
  let z := sq.desc _ _ w
  have zj : (j ▷ Δ[1]) ≫ z = ends := sq.inl_desc _ _ w
  have zk : (k ▷ Δ[1]) ≫ z = edge := sq.inr_desc _ _ w
  let K := (SSet.const (X := T) x ▷ Δ[1]) ≫ L
  have hz : ι₀ ≫ z = D.ι ≫ K := by
    apply po.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₀_comp_assoc,zj]
      apply both_ext
      · change ι₀ ≫ G ≫ a = ι₀ ≫ K
        unfold K
        rw [← Category.assoc,G₀,ι₀_comp_assoc,l,← Category.assoc,const_comp,const_comp,const_comp]
        rfl
      · change ι₀ ≫ G ≫ b = ι₁ ≫ K
        unfold K
        rw [← Category.assoc,G₀,ι₁_comp_assoc,r,← Category.assoc,const_comp,const_comp,const_comp]
        rfl
    · change k ≫ _ = k ≫ _
      rw [← ι₀_comp_assoc,zk]
      change ((ι₀ ≫ g) ▷ Δ[1]) ≫ L = (S.ι ▷ Δ[1]) ≫ K
      unfold K
      rw [g₀,← comp_whiskerRight_assoc,comp_const]
  obtain ⟨H,_,m,_⟩ := MotKan.prism D (terminal.from V) 0 K z (terminal.from _)
    (by simp) (by simp) hz
  refine ⟨ι₁ ≫ H,?_,?_,?_⟩
  · change (ins T 0 ≫ j ≫ D.ι) ≫ ι₁ ≫ H = _
    rw [Category.assoc,Category.assoc,← ι₁_comp_assoc,m,← ι₁_comp_assoc,zj]
    change (ι₁ ≫ G) ≫ a = _
    rw [G₁,Category.id_comp]
  · change (ins T 1 ≫ j ≫ D.ι) ≫ ι₁ ≫ H = _
    rw [Category.assoc,Category.assoc,← ι₁_comp_assoc,m,← ι₁_comp_assoc,zj]
    change (ι₁ ≫ G) ≫ b = _
    rw [G₁,Category.id_comp]
  · change (k ≫ D.ι) ≫ ι₁ ≫ H = _
    rw [Category.assoc,← ι₁_comp_assoc,m,← ι₁_comp_assoc,zk]
    change ((ι₁ ≫ g) ▷ Δ[1]) ≫ L = _
    rw [g₁,id_whiskerRight,Category.id_comp]

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet MotMappingCopowers RimTransport SlotRealization
open Boundary (last)
variable {n : SimplexCategory} {i k : Index n}

def absent (i : Index n) : (Core.flags.{v} i (last n)).Subcomplex where
  obj _ := {s | ∃ j, i < j ∧ j < last n ∧ ∀ t, j ∉ s.down.val t}
  map := by
    rintro m l a s ⟨j,p,q,w⟩
    exact ⟨j,p,q,fun _ => w _⟩

lemma absent_le (i : Index n) : absent.{v} i ≤ Active.rim i := by
  rintro m s ⟨j,p,q,w⟩
  exact ⟨j,p,q,Or.inl w⟩

def origin (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) :
    Vertex (absent.{v} i).toSSet :=
  ⟨least (Fin.le_last i),k,show i.val < k.val by omega,show k.val < n.len by omega,
    by
      intro t h
      rcases (show k = i ∨ k = last n from h) with e|e
      · have := congrArg Fin.val e; omega
      · have : k.val = n.len := congrArg Fin.val e; omega⟩

def growAbsent (i : Index n) :
    (absent.{v} i).toSSet ⊗ Δ[1] ⟶ (absent i).toSSet where
  app _ := ↾fun z => ⟨(growFlags (Fin.le_last i)).app _ (z.1.val,z.2),by
    obtain ⟨j,p,q,w⟩ := z.1.property
    refine ⟨j,p,q,fun t u => ?_⟩
    rcases u with u|u
    · rcases (show j = i ∨ j = last n from u) with e|e
      · exact p.ne' e
      · exact q.ne e
    exact w t u.2⟩
  naturality := by intros; rfl

lemma shrinkAbsent (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) :
    ι₀ ≫ growAbsent.{v} i = SSet.const (origin hi hk hn) ∧
    ι₁ ≫ growAbsent.{v} i = 𝟙 _ := by
  obtain ⟨h₀,h₁⟩ := growEnds.{v} (Fin.le_last i)
  have e : growAbsent.{v} i ≫ (absent i).ι =
      ((absent i).ι ▷ Δ[1]) ≫ growFlags (Fin.le_last i) := rfl
  constructor
  · apply (cancel_mono (absent i).ι).mp
    rw [Category.assoc,e,ι₀_comp_assoc,h₀,comp_const,const_comp]
    rfl
  · apply (cancel_mono (absent i).ι).mp
    rw [Category.assoc,e,ι₁_comp_assoc,h₁,Category.comp_id,Category.id_comp]

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet MotMappingCopowers RimTransport SlotRealization
open Boundary (last)
open MotYonedaFree.Transport
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}

/-- A single track relative to the union of all absent faces. Only the
output comparison at the least flag needs to be checked. -/
theorem liftAbsent (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len)
    (R : Rule.{u,v} (F := F) (G := G) E φ f a)
    (C : Data.{u,v} (F := F) (G := G) E φ f (Core.flags i (last n)))
    (b : Core.flags i (last n) ⟶ Active.space (value F.val r) (value E.val l))
    (Q : Comparison (Active.pull (value E.val l) a) (absent i).toSSet)
    (hb : Q.b = (absent i).ι ≫ b)
    (he : NaturallyEquivalent (unname (Q.d.app _ (origin hi hk hn)).val)
      (unname ((R.run C).d.app _ (least (Fin.le_last i))).val)) :
    ∃ (L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l))
      (D : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n)))
      (A : Track R D L), D.b = b ∧ D.restrict (absent i).ι = Q ∧ A.C = C := by
  have := Transitions.valueQuasi E l
  have kan (X : SSet.{v}) : (Active.space X (value E.val l)).KanComplex := by
    have : (Mapping X (value E.val l)).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X (value E.val l))
  have := kan (value F.val r)
  have := kan (value G.val r)
  let S := absent.{v} i
  let x := origin.{v} hi hk hn
  obtain ⟨g₀,g₁⟩ := shrinkAbsent.{v} hi hk hn
  have path (d : S.toSSet ⟶ Active.space (value G.val r) (value E.val l)) :
      Step (SSet.const (d.app _ x)) d :=
    ⟨growAbsent i ≫ d,by rw [← Category.assoc,g₀,const_comp],
      by rw [← Category.assoc,g₁,Category.id_comp]⟩
  let N := (R.run C).restrict S.ι
  have out : Step Q.d N.d := pathFromCommon (path Q.d)
    (pathFromCommon (constantPath _ _ (Transitions.rev he)) (path N.d))
  obtain ⟨J,j₀,j₁⟩ := moveOutput Q N out
  have s : ι₀ ≫ J.b = S.ι ≫ b := (congrArg Comparison.b j₀).trans hb
  have t : ι₁ ≫ J.b = S.ι ≫ R.base C.b :=
    (congrArg Comparison.b j₁).trans (congrArg (fun d => S.ι ≫ d) (R.run_b C))
  obtain ⟨G₀,G₁⟩ := growEnds.{v} (Fin.le_last i)
  obtain ⟨L,l₀,l₁,e⟩ := extendContracted S x (growFlags (Fin.le_last i))
    (growAbsent i) rfl g₀ g₁ G₀ G₁ b (R.base C.b) J.b s t
  let A : Track R Q ((S.ι ▷ Δ[1]) ≫ L) :=
    ⟨C.restrict S.ι,J,e.symm,j₀,j₁.trans (R.natural C S.ι)⟩
  obtain ⟨D,B,h,w,z,_⟩ := prescribed S Q L A C rfl l₁
  exact ⟨L,D,B,h.trans l₀,w,z⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization MotMappingCore
open Operations Transitions MotYonedaFree MotYonedaFree.Transport
variable {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}
  {p : value G.val 1 ⟶ value E.val 1} {T : SSet.{v}}

lemma modelData (R : Rule.{u,v} (F := F) (G := G) E φ f a)
    (hp : ∀ m, Linear.{u,v} (mixed E p m)) :
    ∃ C : Data.{u,v} (F := F) (G := G) E φ f T,
      ∀ t : Vertex T, unname ((R.run C).d.app _ t).val =
        Unary.extensionModel (G := G) E p φ := by
  have := valueQuasi E 1
  have q (m : ℕ) : (Mapping (power (value G.val 1) m) (value E.val 1)).Quasicategory :=
    MotMappingCore.exponentials.2 _ _
  let b : Bases G E φ T := modelBases (F := G) (E := E) φ p
  have ok (o : Fin l) (t : Vertex T) :
      admissible.{u,v} _ _ (Core.arity φ o) ((b o).app _ t).val := by
    rw [admissible_iff]
    change Linear.{u,v} (unname (Named (mixed E p _)))
    rw [unnameNamed]
    exact hp _
  choose d hd using fun o => Active.inCore _ (b o) (ok o)
  let B : Bases F E φ T := fun o => d o ≫ Mixed.onSlot.{u,v} f (value E.val 1) φ o
  let H := fun o => curry (snd Δ[1] T ≫ B o)
  have e (o : Fin l) (i : Fin 2) : H o ≫ evalAt _ 1 i = B o := by
    unfold H
    rw [← end_uncurry,uncurry_curry]
    rfl
  let C : Data.{u,v} (F := F) (G := G) E φ f T := ⟨d,B,H,fun o => e o 0,fun o => e o 1⟩
  refine ⟨C,fun t => ?_⟩
  have eq : Core.realizeMap φ C.d = Core.bundleMap φ b :=
    congrArg (Core.bundleMap φ) (funext hd)
  change unname (((R.run C).d ≫ (core _).ι).app _ t) = _
  rw [R.run_d,eq,NatTrans.comp_app,ConcreteCategory.comp_apply]
  unfold b
  rw [modelBundle,coord,NatTrans.comp_app,ConcreteCategory.comp_apply,
    namedPre,namedPost,unnameNamed]
  exact Category.assoc _ _ _

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization
open Operations Transitions MotYonedaFree.Transport
open Boundary (last)
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}
  {p : value G.val 1 ⟶ value E.val 1} {j : Vertex (strong F G)} {x : Vertex (strong F E)}

private lemma relabelRim {U V U' V' T Y : SSet.{v}} {q : U ⟶ V} {q' : U' ⟶ V'}
    (e : U = U') (h : V = V') (eq : HEq q q')
    {Q : Comparison q T} {Q' : Comparison q' T} (eQ : HEq Q Q')
    {b : Y ⟶ V} {b' : Y ⟶ V'} (eb : HEq b b') (t : T ⟶ Y) (hb : Q.b = t ≫ b) :
    HEq Q.d Q'.d ∧ Q'.b = t ≫ b' := by
  subst U' V'
  obtain rfl := eq_of_heq eq
  obtain rfl := eq_of_heq eQ
  obtain rfl := eq_of_heq eb
  exact ⟨HEq.rfl,hb⟩

/-- For any labelled outer horn, normalize its actual comparison on
all absent cuts simultaneously. The comparison path here is the wall map
of the given horn on this union, including every intersection. -/
theorem actualAbsent (w : Unary.Models.{u,v} j f x p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ m, CategoricalEquivalence (restriction.{u,v} f D m))
    (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) (hl : i < last n)
    {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {H : Outer.{v} n} (W : Reads H P)
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin r → Option (Fin r))) a)
    (hv : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) a)
    (hp : Monoidal.Realizes (hornEdge hn H i (last n) (Fin.le_last _))
      (Unary.extensionModel (G := G) E p φ)) :
    ∃ (R : Rule.{u,v} (F := F) (G := G) E φ f a)
      (Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
      (L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l))
      (D : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n)))
      (A : Track R D L),
      Lifts E φ f a R ∧ HEq (actualRim P hi hl) Q ∧ HEq (baseMap P hi hl) D.b ∧
      D.restrict (absent i).ι = Q.restrict (Subcomplex.homOfLE (absent_le i)) ∧
      HEq (rimMap P hi) Q.d ∧
      unname (Q.d.app _ (low hi hk hn)).val = Unary.extensionModel (G := G) E p φ ∧
      ∀ t : Vertex (Core.flags i (last n)), unname ((R.run A.C).d.app _ t).val =
        Unary.extensionModel (G := G) E p φ := by
  obtain ⟨R,hr⟩ := SlotRealization.realization (F := F) (G := G) (E := E) (j := j)
    hj he hy φ ha
  obtain ⟨C,hC⟩ := modelData (T := Core.flags i (last n)) R w.2.2.1
  obtain ⟨Q,b,u,v',eq,eQ,eb⟩ := identify hi hk hn hl W hv hp
  obtain ⟨d,base⟩ := relabelRim u v' eq eQ eb (Active.rim i).ι rfl
  obtain ⟨s,t,e⟩ := realizesEq (W.edge hn _ (pairSeen hi hk hn)) hp
  rw [← lowValue P hi hk hn] at e
  have hd := relabelValue (rimMap P hi) Q.d d _ _ s t e
  let z := Subcomplex.homOfLE (absent_le.{v} i)
  have bq : (Q.restrict z).b = (absent i).ι ≫ b := by
    change z ≫ Q.b = _
    rw [base]
    rfl
  obtain ⟨L,D,A,db,dq,c⟩ := liftAbsent hi hk hn R C b (Q.restrict z) bq (by
    rw [hC]
    change NaturallyEquivalent (unname (Q.d.app _ (low hi hk hn)).val) _
    rw [hd]
    exact ⟨Iso.refl _⟩)
  refine ⟨R,Q,L,D,A,hr,eQ,db.symm ▸ eb,dq,d,hd,?_⟩
  rw [c]
  exact hC

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet MotMappingCopowers RimTransport SlotRealization
open Boundary (last)
open MotYonedaFree.Transport Transitions
variable {n : SimplexCategory} {i k : Index n}

def present (i : Index n) : (Core.flags.{v} i (last n)).Subcomplex where
  obj _ := {s | ∃ j, i < j ∧ j < last n ∧ ∀ t, j ∈ s.down.val t}
  map := by
    rintro m l a s ⟨j,p,q,w⟩
    exact ⟨j,p,q,fun _ => w _⟩

lemma present_le (i : Index n) : present.{v} i ≤ Active.rim i := by
  rintro m s ⟨j,p,q,w⟩
  exact ⟨j,p,q,Or.inr w⟩

lemma halves (i : Index n) : absent.{v} i ⊔ present i = Active.rim i := by
  apply le_antisymm (sup_le (absent_le i) (present_le i))
  rintro m s ⟨j,p,q,w|w⟩
  · exact Or.inl ⟨j,p,q,w⟩
  · exact Or.inr ⟨j,p,q,w⟩

def maximumFlag (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) :
    Vertex (present.{v} i).toSSet :=
  ⟨⟨⟨fun _ => Set.Icc i (last n),monotone_const,fun _ =>
    ⟨Set.left_mem_Icc.mpr (Fin.le_last _),Set.right_mem_Icc.mpr (Fin.le_last _),le_rfl⟩⟩⟩,
    k,show i.val < k.val by omega,show k.val < n.len by omega,
    fun _ => ⟨show i.val ≤ k.val by omega,Fin.le_last _⟩⟩

def forceAll (i : Index n) :
    (present.{v} i).toSSet ⊗ Δ[1] ⟶ (present i).toSSet where
  app _ := ↾fun z => ⟨(FlagAction.insertMany (i := i) (j := last n) id
    (fun _ => 𝟙 Δ[1])).app _ (z.1.val,z.2),by
      obtain ⟨j,p,q,w⟩ := z.1.property
      exact ⟨j,p,q,fun t => Or.inl (w t)⟩⟩
  naturality := by intros; rfl

lemma forceEnds (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) :
    ι₀ ≫ forceAll.{v} i = 𝟙 _ ∧
    ι₁ ≫ forceAll.{v} i = SSet.const (maximumFlag hi hk hn) := by
  constructor
  · ext m z
    apply Subtype.ext
    apply ULift.ext
    apply Subtype.ext
    funext a
    change z.val.down.val a ∪ {x | ∃ d : Set.Icc i (last n), d.val = x ∧ (0 : Fin 2) = 1} =
      z.val.down.val a
    simp
  · ext m z
    apply Subtype.ext
    apply ULift.ext
    apply Subtype.ext
    funext a
    change z.val.down.val a ∪ {x | ∃ d : Set.Icc i (last n), d.val = x ∧ (1 : Fin 2) = 1} =
      Set.Icc i (last n)
    apply Set.Subset.antisymm
    · rintro x (h|⟨d,rfl,_⟩)
      · exact (z.val.down.property.2 a).2.2 h
      exact d.property
    exact fun x h => Or.inr ⟨⟨x,h⟩,rfl,rfl⟩

lemma reverseStep {T B : SSet.{v}} [B.KanComplex] {a b : T ⟶ B} (h : Step a b) :
    Step b a := pathFromCommon h ⟨fst _ _ ≫ a,by simp,by simp⟩

variable {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}

/-- Normalize the other half of the rim to the very same slot data.
This construction allows the base path to vary. -/
theorem liftPresent (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len)
    (R : Rule.{u,v} (F := F) (G := G) E φ f a)
    (C : Data.{u,v} (F := F) (G := G) E φ f (Core.flags i (last n)))
    (Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
    (p : value G.val r ⟶ value E.val l)
    (hc : ∀ t : Vertex (Core.flags i (last n)), unname ((R.run C).d.app _ t).val = p)
    (h₀ : NaturallyEquivalent p (unname (Q.d.app _ (low hi hk hn)).val))
    (h₁ : n.len = 3 → NaturallyEquivalent p (unname (Q.d.app _ (triple hi hk hn)).val)) :
    let z := Subcomplex.homOfLE (present_le.{v} i)
    ∃ (L : (present i).toSSet ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l))
      (A : Track R (Q.restrict z) L), A.C = C.restrict (present i).ι := by
  intro z
  have := valueQuasi E l
  have kan (X : SSet.{v}) : (Active.space X (value E.val l)).KanComplex := by
    have : (Mapping X (value E.val l)).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X (value E.val l))
  have := kan (value F.val r)
  have := kan (value G.val r)
  let x := maximumFlag.{v} hi hk hn
  let N := (R.run C).restrict (present i).ι
  let M := Q.restrict z
  have atTop : NaturallyEquivalent (unname (N.d.app _ x).val) (unname (M.d.app _ x).val) := by
    change NaturallyEquivalent (unname ((R.run C).d.app _ x.val).val)
      (unname (Q.d.app _ (z.app _ x)).val)
    rw [hc]
    exact rim_induction hi hk hn (fun y => NaturallyEquivalent p (unname (Q.d.app _ y).val))
      (fun _ _ e h => chain h (Active.step Q.d e)) h₀ h₁ _
  obtain ⟨g₀,g₁⟩ := forceEnds.{v} hi hk hn
  have path (d : (present i).toSSet ⟶ Active.space (value G.val r) (value E.val l)) :
      Step (SSet.const (d.app _ x)) d :=
    reverseStep ⟨forceAll i ≫ d,by rw [← Category.assoc,g₀,Category.id_comp],
      by rw [← Category.assoc,g₁,const_comp]⟩
  obtain ⟨J,j₀,j₁⟩ := moveOutput M N (pathFromCommon (path M.d)
    (pathFromCommon (constantPath _ _ atTop) (path N.d)))
  exact ⟨J.b,⟨_,J,rfl,j₀,j₁.trans (R.natural C (present i).ι)⟩,rfl⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization
open Operations Transitions MotYonedaFree.Transport
open Boundary (last)
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}
  {p : value G.val 1 ⟶ value E.val 1} {j : Vertex (strong F G)} {x : Vertex (strong F E)}

/-- Both halves can be normalized separately with the same representative.
The two deformations are not asserted to agree on their intersection. -/
theorem actualHalves (w : Unary.Models.{u,v} j f x p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ m, CategoricalEquivalence (restriction.{u,v} f D m))
    (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) (hl : i < last n)
    {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {H : Outer.{v} n} (W : Reads H P)
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin r → Option (Fin r))) a)
    (hv : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) a)
    (hp : Monoidal.Realizes (hornEdge hn H i (last n) (Fin.le_last _))
      (Unary.extensionModel (G := G) E p φ))
    (tri : n.len = 3 → ∃ (m : ℕ) (α : Fin r → Option (Fin m)) (β : Fin m → Option (Fin l))
        (t : Fin 3), 1 ≤ t ∧ φ = (fun z => (α z).bind β) ∧
        Rows.Label j x p 1 t α (hornEdge hn H i k (show i.val ≤ k.val by omega)) ∧
        Rows.Label j x p t 2 β (hornEdge hn H k (last n) (Fin.le_last _))) :
    ∃ (R : Rule.{u,v} (F := F) (G := G) E φ f a)
      (Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
      (L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l))
      (D : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n)))
      (A : Track R D L),
      Lifts E φ f a R ∧ HEq (actualRim P hi hl) Q ∧ HEq (baseMap P hi hl) D.b ∧
      D.restrict (absent i).ι = Q.restrict (Subcomplex.homOfLE (absent_le i)) ∧
      (∀ t : Vertex (Core.flags i (last n)), unname ((R.run A.C).d.app _ t).val =
        Unary.extensionModel (G := G) E p φ) ∧
      ∃ (M : (present i).toSSet ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l))
        (B : Track R (Q.restrict (Subcomplex.homOfLE (present_le i))) M),
        B.C = A.C.restrict (present i).ι := by
  obtain ⟨R,Q,L,D,A,hr,eQ,eb,dq,d,hd,hc⟩ :=
    actualAbsent w hj he hy hi hk hn hl W ha hv hp
  obtain ⟨s,t,_⟩ := realizesEq (W.edge hn _ (pairSeen hi hk hn)) hp
  refine ⟨R,Q,L,D,A,hr,eQ,eb,dq,hc,?_⟩
  apply liftPresent hi hk hn R A.C Q _ hc
  · rw [hd]
    exact ⟨Iso.refl _⟩
  intro dim
  obtain ⟨m,α,β,u,hu,eφ,first,second⟩ := tri dim
  have ik : i < k := show i.val < k.val by omega
  have kl : k < last n := show k.val < n.len by omega
  have aux {Y : SSet.{v}} {u : value G.val r ⟶ Y} {v : Y ⟶ value E.val l}
      (hu : Monoidal.Realizes (hornEdge hn H i k ik.le) u)
      (hv : Monoidal.Realizes (hornEdge hn H k (last n) kl.le) v) :
      unname (Q.d.app _ (triple hi hk hn)).val = u ≫ v := by
    apply relabelValue (rimMap P hi) Q.d d _ _ s t
    rw [tripleValue P hi hk hn ik kl]
    exact realizesComposite (W.edge hn _ _) (W.edge hn _ _) hu hv s t
  obtain ⟨left,right,_⟩ := w.2.2.2.2.2.1 α β
  rcases (show u = 1 ∨ u = 2 by omega) with rfl|rfl
  · rw [aux (first.2.2.1 rfl rfl) (second.2.2.2.1 rfl rfl),eφ]
    exact left
  · rw [aux (first.2.2.2.1 rfl rfl) (second.2.2.2.2 rfl rfl),eφ]
    exact right

end GeoVolumeTwo.MotDay.Restriction.PanelStages
namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization
open Boundary (last)
open scoped SSet.modelCategoryQuillen
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}

lemma absentAnodyne (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) :
    anodyneExtensions (absent.{v} i).ι := by
  obtain ⟨g₀,g₁⟩ := shrinkAbsent.{v} hi hk hn
  obtain ⟨G₀,G₁⟩ := growEnds.{v} (Fin.le_last i)
  exact contractAnodyne (absent i) _ (origin hi hk hn).property
    (growFlags (Fin.le_last i)) (growAbsent i) rfl g₀ g₁ G₀ G₁

theorem correctTrack
    (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len)
    {R : Rule.{u,v} (F := F) (G := G) E φ f a}
    {D : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n))}
    {Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet}
    {L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l)}
    (A : Track R D L)
    (e : D.restrict (absent i).ι = Q.restrict (Subcomplex.homOfLE (absent_le i))) :
    Correction (absent i) (present i) (Active.rim i) (present_le i) D Q ↔
      ∃ (C : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n)))
        (B : Track R C L), C.b = D.b ∧ C.restrict (Active.rim i).ι = Q ∧
        B.C = A.C ∧ B.J.restrict ((absent i).ι ▷ Δ[1]) =
          A.J.restrict ((absent i).ι ▷ Δ[1]) := by
  have := Transitions.valueQuasi E l
  have kan (X : SSet.{v}) : (Active.space X (value E.val l)).KanComplex := by
    have : (Mapping X (value E.val l)).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X (value E.val l))
  have := kan (value F.val r)
  have := kan (value G.val r)
  have sq : Subcomplex.BicartSq (absent.{v} i ⊓ present i) (absent i) (present i)
      (Active.rim i) := { inf_eq := rfl, sup_eq := halves i }
  have h := absentAnodyne.{v} hi hk hn
  rw [correction_iff sq h D Q e]
  constructor
  · rintro ⟨C,b,g⟩
    have c : C.restrict (absent i).ι = D.restrict (absent i).ι :=
      (congrArg (fun H => Comparison.restrict H (Subcomplex.homOfLE (absent_le i))) g).trans e.symm
    obtain ⟨B,w⟩ := replaceTrack _ h A b c
    exact ⟨C,B,b,g,w⟩
  · rintro ⟨C,_,b,g,_⟩
    exact ⟨C,b,g⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization
open Boundary (last)
open Opposite
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}

private lemma unlabelComparison {T U V U' V' : SSet.{v}} {q : U ⟶ V} {q' : U' ⟶ V'}
    (S : T.Subcomplex) {R : Comparison q S.toSSet} {R' : Comparison q' S.toSSet}
    {b : T ⟶ V} (C : Comparison q' T)
    (x : U = U') (y : V = V') (e : HEq q q') (g : HEq R R')
    (z : HEq b C.b) (h : C.restrict S.ι = R') :
    ∃ D : Comparison q T, D.b = b ∧ D.restrict S.ι = R ∧ HEq D.d C.d ∧ HEq D.K C.K := by
  subst U' V'
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq g
  exact ⟨C,(eq_of_heq z).symm,h,HEq.rfl,HEq.rfl⟩

/-- A correction only on the present faces produces a concrete horn
filler with recorded actions, the original normal representative and
base homotopy, and the exact original track on all absent faces. -/
theorem correctedCell
    (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) (hl : i < last n)
    {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {H : Outer.{v} n} (W : Reads H P)
    (hv : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) a)
    {p : value G.val r ⟶ value E.val l}
    (hp : Monoidal.Realizes (hornEdge hn H i (last n) (Fin.le_last _)) p)
    {R : Rule.{u,v} (F := F) (G := G) E φ f a}
    {D : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n))}
    {Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet}
    {L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l)}
    (A : Track R D L) (eQ : HEq (actualRim P hi hl) Q) (eb : HEq (baseMap P hi hl) D.b)
    (e : D.restrict (absent i).ι = Q.restrict (Subcomplex.homOfLE (absent_le i)))
    (fix : Correction (absent i) (present i) (Active.rim i) (present_le i) D Q) :
    ∃ (C : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n)))
      (B : Track R C L) (s : Solution P hi hl),
      C.b = D.b ∧ C.restrict (Active.rim i).ι = Q ∧ B.C = A.C ∧
      B.J.restrict ((absent i).ι ▷ Δ[1]) = A.J.restrict ((absent i).ι ▷ Δ[1]) ∧
      HEq s.d C.d ∧ HEq s.K C.K ∧
      H = (horn n.len 0).ι ≫ SSet.yonedaEquiv.symm
        (show Categories.obj (op n) from cell s) := by
  obtain ⟨C,B,b,g,c,t⟩ := (correctTrack hi hk hn A e).mp fix
  obtain ⟨_,_,x,y,z,_,_⟩ := identify hi hk hn hl W hv hp
  obtain ⟨M,mb,mr,md,mk⟩ := unlabelComparison (Active.rim i) C x y z eQ
    (eb.trans (heq_of_eq b.symm)) g
  let s := ofComparison P hi hl M mb mr
  exact ⟨C,B,s,b,g,c,t,md,mk,cell_horn s W⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

-- Relative lifting for the individual output projections.
namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.SmallCategories RimTransport SSet
variable {T U V U' V' : SSet.{v}} {q : U ⟶ V} {q' : U' ⟶ V'}

/-- A comparison of the restriction arrows. The two maps can forget
arbitrarily many inputs. The square commutes by a specified path. -/
structure Selection (q : U ⟶ V) (q' : U' ⟶ V') where
  top : U' ⟶ U
  bottom : V' ⟶ V
  path : U' ⊗ Δ[1] ⟶ V
  left : ι₀ ≫ path = top ≫ q
  right : ι₁ ≫ path = q' ≫ bottom

/-- Side data on the rim. First move the comparison into the selected
coordinates, then account for the given homotopy of the restriction arrows.
The second square also prescribes its two path edges. -/
structure PanelSide (p : Selection q q') (S : T.Subcomplex)
    (R : Comparison q S.toSSet) (b : T ⟶ V)
    (C : Comparison q' S.toSSet) (c : T ⟶ V') where
  L : T ⊗ Δ[1] ⟶ V
  first : ι₀ ≫ L = b
  last : ι₁ ≫ L = c ≫ p.bottom
  J : Comparison q (S.toSSet ⊗ Δ[1])
  over : J.b = (S.ι ▷ Δ[1]) ≫ L
  start : J.restrict ι₀ = R
  finish : ι₁ ≫ J.d = C.d ≫ p.top
  W : (S.toSSet ⊗ Δ[1]) ⊗ Δ[1] ⟶ V
  fixed : ι₀ ≫ W = fst _ _ ≫ S.ι ≫ c ≫ p.bottom
  along : ι₁ ≫ W = (C.d ▷ Δ[1]) ≫ p.path
  near : (ι₀ ▷ Δ[1]) ≫ W = (ι₁ ▷ Δ[1]) ≫ J.K
  far : (ι₁ ▷ Δ[1]) ≫ W = C.K ≫ p.bottom

open private extendSquare from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRimTransport

theorem PanelSide.extend [U.KanComplex] [V.KanComplex]
    {p : Selection q q'} {S : T.Subcomplex}
    {R : Comparison q S.toSSet} {b : T ⟶ V}
    {C : Comparison q' S.toSSet} {c : T ⟶ V'}
    (A : PanelSide p S R b C c) (D : Comparison q' T)
    (dc : D.b = c) (dr : D.restrict S.ι = C) :
    ∃ (Y : Comparison q (T ⊗ Δ[1])) (M : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ V),
      Y.b = A.L ∧ Y.restrict (S.ι ▷ Δ[1]) = A.J ∧
      (Y.restrict ι₀).b = b ∧ (Y.restrict ι₀).restrict S.ι = R ∧
      ι₁ ≫ Y.d = D.d ≫ p.top ∧
      ι₀ ≫ M = fst _ _ ≫ c ≫ p.bottom ∧ ι₁ ≫ M = (D.d ▷ Δ[1]) ≫ p.path ∧
      (ι₀ ▷ Δ[1]) ≫ M = (ι₁ ▷ Δ[1]) ≫ Y.K ∧
      (ι₁ ▷ Δ[1]) ≫ M = D.K ≫ p.bottom ∧
      ((S.ι ▷ Δ[1]) ▷ Δ[1]) ≫ M = A.W := by
  subst c C
  let L := fst T Δ[1] ≫ D.b ≫ p.bottom
  let N := (D.d ▷ Δ[1]) ≫ p.path
  obtain ⟨M,s,t,k,m⟩ := extendSquare S (D.K ≫ p.bottom) L N A.W
    (by rw [← Category.assoc ι₀ D.K,D.startEq]; rfl)
    (by unfold N; rw [ι₁_comp_assoc,p.right,← Category.assoc ι₁ D.K,D.endEq,Category.assoc])
    A.fixed A.along A.far
  let Z : Comparison q T := {
    b := D.b ≫ p.bottom
    d := D.d ≫ p.top
    K := (ι₀ ▷ Δ[1]) ≫ M
    startEq := by rw [ι₀_comp_assoc,s]; rfl
    endEq := by rw [ι₁_comp_assoc,t]; unfold N; rw [ι₀_comp_assoc,p.left,Category.assoc] }
  have e : A.J.restrict ι₁ = Z.restrict S.ι := by
    apply Comparison.ext
    · change ι₁ ≫ A.J.b = S.ι ≫ D.b ≫ p.bottom
      rw [A.over,ι₁_comp_assoc,A.last]
    · exact A.finish
    · change (ι₁ ▷ Δ[1]) ≫ A.J.K = (S.ι ▷ Δ[1]) ≫ (ι₀ ▷ Δ[1]) ≫ M
      rw [← A.near,← m]
      rfl
  obtain ⟨Y,ov,en,side,y,r⟩ := Restriction.RimTransport q S Z R b A.L
    A.first A.last A.J A.over A.start e
  exact ⟨Y,M,ov,side,y,r,congrArg Comparison.d en,s,t,
    (congrArg Comparison.K en).symm,k,m⟩

theorem PanelSide.descend [U.KanComplex] [V.KanComplex]
    {p : Selection q q'} {S : T.Subcomplex}
    {R : Comparison q S.toSSet} {b : T ⟶ V}
    {C : Comparison q' S.toSSet} {c : T ⟶ V'}
    (A : PanelSide p S R b C c) (h : Solvable S C c) : Solvable S R b := by
  obtain ⟨D,hb,hr⟩ := h
  obtain ⟨Y,_,_,_,y,r,_⟩ := A.extend D hb hr
  exact ⟨Y.restrict ι₀,y,r⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories RimTransport SSet Transitions Operations
variable {F G E : SymmetricMonoidal.{v}} {n m l : ℕ} {j : Vertex (strong F G)}
  {a : value F.val n ⟶ value G.val n} {a' : value F.val m ⟶ value G.val m}
  {f : value F.val 1 ⟶ value G.val 1} {T : SSet.{v}}

/-- The square for selection exists even for the empty mask. -/
lemma selectionExists (D : SSet.{v}) [D.Quasicategory] (φ : Fin n → Option (Fin m))
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin n → Option (Fin n))) a)
    (ha' : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin m → Option (Fin m))) a') :
    ∃ p : Selection (Active.pull D a) (Active.pull D a'),
      p.top = Active.pull D (move G.val φ) ∧ p.bottom = Active.pull D (move F.val φ) := by
  obtain ⟨d,hd⟩ := diagonalExists (F := F) (G := G) j φ
  obtain ⟨h,k⟩ := prismSquare (F := F) (G := G) j φ ha ha' hd
  have : (Mapping (value G.val m) D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (Mapping (value F.val n) D).Quasicategory := MotMappingCore.exponentials.2 _ _
  have e := MotYonedaFree.preEquiv (chain (rev k) h) D
  rw [pre_map,pre_map,NatTrans.comp_app,NatTrans.comp_app] at e
  obtain ⟨H,s,t⟩ := Invariance.coreStep e
  exact ⟨⟨Active.pull D (move G.val φ),Active.pull D (move F.val φ),H,s,t⟩,rfl,rfl⟩

/-- Data to compare a single projected rim with a selected linear problem.
No filler on the selected cube occurs in these data. -/
structure Branch (j : Vertex (strong F G)) (D : SSet.{v}) (a : value F.val n ⟶ value G.val n)
    (S : T.Subcomplex) (R : Comparison (Active.pull D a) S.toSSet)
    (b : T ⟶ Active.space (value F.val n) D) where
  width : ℕ
  vertical : value F.val width ⟶ value G.val width
  label : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
    (some : Fin width → Option (Fin width))) vertical
  selection : Selection (Active.pull D a) (Active.pull D vertical)
  rim : Comparison (Active.pull D vertical) S.toSSet
  linear : ∀ x : Vertex S.toSSet, Active.condition.{u,v} G D width (rim.d.app _ x).val
  base : T ⟶ Active.space (value F.val width) D
  over : rim.b = S.ι ≫ base
  side : PanelSide selection S R b rim base

theorem Branch.solve {D : SSet.{v}} [D.Quasicategory] {S : T.Subcomplex}
    {R : Comparison (Active.pull D a) S.toSSet} {b : T ⟶ Active.space (value F.val n) D}
    (A : Branch.{u,v} j D a S R b)
    (hj : component (F := F) (G := G) j f)
    (hy : ∀ r, CategoricalEquivalence (restriction.{u,v} f D r)) :
    Solvable S R b := by
  have kan (X : SSet.{v}) : (Active.space X D).KanComplex := by
    have : (Mapping X D).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X D)
  have := kan (value F.val n)
  have := kan (value G.val n)
  apply A.side.descend
  obtain ⟨d,K,hd,hK,s,t,_⟩ := Active.extend hj (hy _) A.label S A.rim.d A.linear
    A.base A.rim.K (A.rim.startEq.trans A.over) A.rim.endEq
  exact ⟨⟨A.base,d,K,s,t⟩,rfl,Comparison.ext A.over.symm hd hK⟩

theorem solveOutputs
    (hj : component (F := F) (G := G) j f)
    (hy : ∀ r, CategoricalEquivalence (restriction.{u,v} f (value E.val 1) r))
    {S : T.Subcomplex} (Q : Comparison (Active.pull (value E.val l) a) S.toSSet)
    (b : T ⟶ Active.space (value F.val n) (value E.val l)) (h : Q.b = S.ι ≫ b)
    (A : ∀ o : Fin l, Branch.{u,v} j (value E.val 1) a S
      (postComparison Q (projection E.val l o))
      (b ≫ postCore _ (projection E.val l o))) :
    Solvable S Q b := by
  have := valueQuasi E 1
  exact (outputDescent a E l S Q b h).mpr fun o => (A o).solve hj hy

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open RimTransport SSet
universe w
variable {T U V U' V' : SSet.{v}} {q : U ⟶ V} {q' : U' ⟶ V'}
  {p : Selection q q'} {S : T.Subcomplex} {R : Comparison q S.toSSet}
  {b : T ⟶ V} {C : Comparison q' S.toSSet} {c : T ⟶ V'}

/-- The restriction of both squares to one cut. -/
structure Piece (p : Selection q q') {S : T.Subcomplex} (R : Comparison q S.toSSet)
    (C : Comparison q' S.toSSet) (c : T ⟶ V') (L : T ⊗ Δ[1] ⟶ V)
    {X : SSet.{v}} (i : X ⟶ S.toSSet) where
  J : Comparison q (X ⊗ Δ[1])
  over : J.b = ((i ≫ S.ι) ▷ Δ[1]) ≫ L
  start : J.restrict ι₀ = R.restrict i
  finish : ι₁ ≫ J.d = i ≫ C.d ≫ p.top
  W : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ V
  fixed : ι₀ ≫ W = fst _ _ ≫ i ≫ S.ι ≫ c ≫ p.bottom
  along : ι₁ ≫ W = ((i ≫ C.d) ▷ Δ[1]) ≫ p.path
  near : (ι₀ ▷ Δ[1]) ≫ W = (ι₁ ▷ Δ[1]) ≫ J.K
  far : (ι₁ ▷ Δ[1]) ≫ W = (i ▷ Δ[1]) ≫ C.K ≫ p.bottom

variable {I : Type w} {X : I → SSet.{v}} {e : ∀ i, X i ⟶ S.toSSet}

/-- On a common simplex it suffices to compare the moving output and
the two squares. The base is already fixed over the whole cube. -/
theorem Covers.gluePieces (he : Covers e)
    (L : T ⊗ Δ[1] ⟶ V) (l : ι₀ ≫ L = b) (r : ι₁ ≫ L = c ≫ p.bottom)
    (A : ∀ i, Piece p R C c L (e i))
    (common : ∀ {m : SimplexCategory} (i j : I)
      (x : stdSimplex.obj m ⟶ X i) (y : stdSimplex.obj m ⟶ X j),
      x ≫ e i = y ≫ e j →
        (A i).J.restrict (x ▷ Δ[1]) = (A j).J.restrict (y ▷ Δ[1]) ∧
        ((x ▷ Δ[1]) ▷ Δ[1]) ≫ (A i).W = ((y ▷ Δ[1]) ▷ Δ[1]) ≫ (A j).W) :
    ∃ B : PanelSide p S R b C c, B.L = L ∧ ∀ i,
      B.J.restrict (e i ▷ Δ[1]) = (A i).J ∧
      ((e i ▷ Δ[1]) ▷ Δ[1]) ≫ B.W = (A i).W := by
  have aux (m) (i j : I) (x : (X i).obj m) (y : (X j).obj m)
      (h : (e i).app m x = (e j).app m y) :=
    common (m := m.unop) i j (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
      (by rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,h])
  have one {D : SSet.{v}} (a : ∀ i, X i ⊗ Δ[1] ⟶ D)
      (ha : ∀ m i j x y (h : (e i).app m x = (e j).app m y),
        (SSet.yonedaEquiv.symm x ▷ Δ[1]) ≫ a i = (SSet.yonedaEquiv.symm y ▷ Δ[1]) ≫ a j) :
      Matching.agree (fun i => X i ⊗ Δ[1]) (fun i => e i ▷ Δ[1]) a := by
    rintro m i j ⟨x,t⟩ ⟨y,s⟩ h
    obtain rfl : t = s := congrArg Prod.snd h
    let idm : (stdSimplex.obj m.unop : SSet.{v}).obj m := stdSimplex.objEquiv.symm (𝟙 m.unop)
    have z := congrArg (fun g => g.app m (show (stdSimplex.obj m.unop ⊗ Δ[1] : SSet.{v}).obj m from (idm,t)))
      (ha m i j x y (congrArg Prod.fst h))
    change (a i).app _ (((SSet.yonedaEquiv.symm x).app m idm),t) =
        (a j).app _ (((SSet.yonedaEquiv.symm y).app m idm),t) at z
    simpa only [show (SSet.yonedaEquiv.symm x).app m idm = x from SSet.yonedaEquiv.apply_symm_apply x,
      show (SSet.yonedaEquiv.symm y).app m idm = y from SSet.yonedaEquiv.apply_symm_apply y] using z
  have two (a : ∀ i, (X i ⊗ Δ[1]) ⊗ Δ[1] ⟶ V)
      (ha : ∀ m i j x y (h : (e i).app m x = (e j).app m y),
        ((SSet.yonedaEquiv.symm x ▷ Δ[1]) ▷ Δ[1]) ≫ a i =
        ((SSet.yonedaEquiv.symm y ▷ Δ[1]) ▷ Δ[1]) ≫ a j) :
      Matching.agree (fun i => (X i ⊗ Δ[1]) ⊗ Δ[1]) (fun i => (e i ▷ Δ[1]) ▷ Δ[1]) a := by
    rintro m i j ⟨⟨x,t⟩,u⟩ ⟨⟨y,s⟩,v'⟩ h
    obtain rfl : u = v' := congrArg Prod.snd h
    obtain rfl : t = s := congrArg Prod.snd (congrArg Prod.fst h)
    let idm : (stdSimplex.obj m.unop : SSet.{v}).obj m := stdSimplex.objEquiv.symm (𝟙 m.unop)
    have z := congrArg (fun g => g.app m (show ((stdSimplex.obj m.unop ⊗ Δ[1]) ⊗ Δ[1] : SSet.{v}).obj m from ((idm,t),u)))
      (ha m i j x y (congrArg Prod.fst (congrArg Prod.fst h)))
    change (a i).app _ ((((SSet.yonedaEquiv.symm x).app m idm),t),u) =
        (a j).app _ ((((SSet.yonedaEquiv.symm y).app m idm),t),u) at z
    simpa only [show (SSet.yonedaEquiv.symm x).app m idm = x from SSet.yonedaEquiv.apply_symm_apply x,
      show (SSet.yonedaEquiv.symm y).app m idm = y from SSet.yonedaEquiv.apply_symm_apply y] using z
  obtain ⟨J,hJ⟩ := (he.prod Δ[1]).comparisons (fun i => (A i).J)
    (one _ fun m i j x y h => congrArg Comparison.b (aux m i j x y h).1)
    (one _ fun m i j x y h => congrArg Comparison.d (aux m i j x y h).1)
    (two _ fun m i j x y h => congrArg Comparison.K (aux m i j x y h).1)
  obtain ⟨W,hW⟩ := ((he.prod Δ[1]).prod Δ[1]).glue (fun i => (A i).W)
    (two _ fun m i j x y h => (aux m i j x y h).2)
  refine ⟨⟨L,l,r,J,?_,?_,?_,W,?_,?_,?_,?_⟩,rfl,fun i => ⟨hJ i,hW i⟩⟩
  · exact (he.prod Δ[1]).ext fun i => (congrArg Comparison.b (hJ i)).trans (A i).over
  · exact he.comparison_ext fun i =>
      (congrArg (fun H => Comparison.restrict H ι₀) (hJ i)).trans (A i).start
  · exact he.ext fun i =>
      (congrArg (fun H => ι₁ ≫ Comparison.d H) (hJ i)).trans (A i).finish
  · exact (he.prod Δ[1]).ext fun i => (congrArg (ι₀ ≫ ·) (hW i)).trans (A i).fixed
  · exact (he.prod Δ[1]).ext fun i => (congrArg (ι₁ ≫ ·) (hW i)).trans (A i).along
  · exact (he.prod Δ[1]).ext fun i =>
      ((congrArg ((ι₀ ▷ Δ[1]) ≫ ·) (hW i)).trans (A i).near).trans
        (congrArg (fun H => (ι₁ ▷ Δ[1]) ≫ Comparison.K H) (hJ i)).symm
  · exact (he.prod Δ[1]).ext fun i => (congrArg ((ι₁ ▷ Δ[1]) ≫ ·) (hW i)).trans (A i).far

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories SSet Transitions MotMappingCopowers
open MotYonedaFree MotYonedaFree.Transport
variable {F E : SymmetricMonoidal.{v}} {r l : ℕ} {x : Vertex (strong F E)}
  {n : SimplexCategory} {i j : Index n}

/-- Factorization after choosing the inputs of one output, for the
diagonal of the *given* strong functor. -/
theorem selectedDiagonal (φ : Fin r → Option (Fin l)) (o : Fin l)
    {d : value F.val r ⟶ value E.val l}
    {s : value F.val (Core.arity φ o) ⟶ value E.val 1}
    (hd : Monoidal.Realizes (Transitions.diagonal (F := F) (G := E) x φ) d)
    (hs : Monoidal.Realizes (Transitions.diagonal (F := F) (G := E) x
      (collapse (Core.arity φ o))) s) :
    NaturallyEquivalent (d ≫ projection E.val l o) (move F.val (restrictBlock φ o) ≫ s) := by
  let m := Core.arity φ o
  obtain ⟨a,ha⟩ := diagonalExists (F := F) (G := E) x (some : Fin r → Option (Fin r))
  obtain ⟨b,hb⟩ := diagonalExists (F := F) (G := E) x (some : Fin m → Option (Fin m))
  obtain ⟨c,hc⟩ := diagonalExists (F := F) (G := E) x (some : Fin l → Option (Fin l))
  obtain ⟨u,hu⟩ := diagonalExists (F := F) (G := E) x (some : Fin 1 → Option (Fin 1))
  obtain ⟨y,hy⟩ := diagonalExists (F := F) (G := E) x (restrictBlock φ o)
  have h := (prismSquare (F := F) (G := E) x φ ha hc hd).2
  have k := (prismSquare (F := F) (G := E) x (collapse m) hb hu hs).2
  obtain ⟨v₁,v₂⟩ := prismSquare (F := F) (G := E) x (restrictBlock φ o) ha hb hy
  have e := postNat h (projection E.val l o)
  have f := postNat (chain (rev v₂) v₁) (move E.val (collapse m))
  simp only [Category.assoc] at e f
  exact chain e (chain (preNat (projectMove E φ o) a)
    (chain f (preNat (rev k) (move F.val (restrictBlock φ o)))))

/-- The base path required by a branch exists for any flag families
with the two specified least values, even at selected arity zero. -/
theorem selectedBasePath (φ : Fin r → Option (Fin l)) (o : Fin l) (h : i ≤ j)
    (b : Core.flags i j ⟶ Active.space (value F.val r) (value E.val l))
    (c : Core.flags i j ⟶ Active.space (value F.val (Core.arity φ o)) (value E.val 1))
    (hb : Monoidal.Realizes (Transitions.diagonal (F := F) (G := E) x φ)
      (unname (b.app _ (least h)).val))
    (hc : Monoidal.Realizes (Transitions.diagonal (F := F) (G := E) x (collapse (Core.arity φ o)))
      (unname (c.app _ (least h)).val)) :
    Step (b ≫ postCore _ (projection E.val l o))
      (c ≫ Active.pull (value E.val 1) (move F.val (restrictBlock φ o))) := by
  have := valueQuasi E 1
  apply deformFlags h
  change NaturallyEquivalent
    (unname (((ihom _).map (projection E.val l o)).app _ (b.app _ (least h)).val))
    (unname (((MonoidalClosed.pre (move F.val (restrictBlock φ o))).app _).app _
      (c.app _ (least h)).val))
  rw [← namedUnname (b.app _ (least h)).val,namedPost,unnameNamed,Active.readPre]
  exact selectedDiagonal φ o hb hc

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport Operations Transitions
open Boundary (last)
open MotYonedaFree.Transport
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r m : ℕ} {j : Vertex (strong F G)}
  {a : value F.val r ⟶ value G.val r} {a' : value F.val m ⟶ value G.val m}
  {x : Vertex (strong F E)} {f : value F.val 1 ⟶ value G.val 1}
  {p : value G.val 1 ⟶ value E.val 1}

/-- Convert cut data into the hypothesis for a projected lift. Only
the least vertex and, in dimension three, the other component of
the rim need to be compared to the unary model. -/
theorem branchOfPieces (w : Unary.Models.{u,v} j f x p)
    (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len)
    (ha' : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin m → Option (Fin m))) a')
    (sel : Selection (Active.pull (value E.val 1) a) (Active.pull (value E.val 1) a'))
    (Q : Comparison (Active.pull (value E.val 1) a) (Active.rim i).toSSet)
    (b : Core.flags i (last n) ⟶ Active.space (value F.val r) (value E.val 1))
    (C : Comparison (Active.pull (value E.val 1) a') (Active.rim i).toSSet)
    (c : Core.flags i (last n) ⟶ Active.space (value F.val m) (value E.val 1))
    (hc : C.b = (Active.rim i).ι ≫ c)
    (h₀ : unname (C.d.app _ (low hi hk hn)).val = Unary.extensionModel (G := G) E p (collapse m))
    (h₃ : n.len = 3 → NaturallyEquivalent (Unary.extensionModel (G := G) E p (collapse m))
      (unname (C.d.app _ (triple hi hk hn)).val))
    (L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val 1))
    (l : ι₀ ≫ L = b) (h : ι₁ ≫ L = c ≫ sel.bottom)
    (A : ∀ t : Cut i, Piece sel Q C c L (face t).ι)
    (common : ∀ {d : SimplexCategory} (t u : Cut i)
      (y : stdSimplex.obj d ⟶ (face t).toSSet) (z : stdSimplex.obj d ⟶ (face u).toSSet),
      y ≫ (face t).ι = z ≫ (face u).ι →
        (A t).J.restrict (y ▷ Δ[1]) = (A u).J.restrict (z ▷ Δ[1]) ∧
        ((y ▷ Δ[1]) ▷ Δ[1]) ≫ (A t).W = ((z ▷ Δ[1]) ▷ Δ[1]) ≫ (A u).W) :
    Nonempty (Branch.{u,v} j (value E.val 1) a (Active.rim i) Q b) := by
  have := valueQuasi E 1
  obtain ⟨B,_⟩ := (onRim i).gluePieces L l h A common
  refine ⟨⟨m,a',ha',sel,C,?_,c,hc,B⟩⟩
  have lin := Active.modelLinear.{u,v} w m
  rw [Active.condition,MotYonedaFree.Transport.unnameNamed] at lin
  intro z
  apply rim_induction hi hk hn (fun y => Active.condition.{u,v} G (value E.val 1) m
    (C.d.app _ y).val) _ _ _ z
  · intro y t e hy
    exact Active.linearCongr (preNat (Active.step C.d e) (chart G m)) hy
  · rw [Active.condition,h₀]
    exact lin
  · intro dim
    exact Active.linearCongr (preNat (h₃ dim) (chart G m)) lin

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization Operations
open Boundary (last)
open MotYonedaFree.Transport
open Opposite
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {j : Vertex (strong F G)} {x : Vertex (strong F E)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}
  {p : value G.val 1 ⟶ value E.val 1}

/-- Reduction of a labelled horn to selected linear comparisons, one for
each output. The normalization is made on the union of absent faces
before replacing the comparison by one realizing all the selected lifts. -/
theorem selectedCell
    (w : Unary.Models.{u,v} j f x p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ m, CategoricalEquivalence (restriction.{u,v} f D m))
    (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) (hl : i < last n)
    {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {H : Outer.{v} n} (W : Reads H P)
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin r → Option (Fin r))) a)
    (hv : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) a)
    (hp : Monoidal.Realizes (hornEdge hn H i (last n) (Fin.le_last _))
      (Unary.extensionModel (G := G) E p φ))
    (branches : ∀ (Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
      (b : Core.flags i (last n) ⟶ Active.space (value F.val r) (value E.val l)),
      HEq (actualRim P hi hl) Q → HEq (baseMap P hi hl) b →
      ∀ o : Fin l, Nonempty (Branch.{u,v} j (value E.val 1) a (Active.rim i)
        (postComparison Q (projection E.val l o)) (b ≫ postCore _ (projection E.val l o)))) :
    ∃ (R : Rule.{u,v} (F := F) (G := G) E φ f a)
      (Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
      (L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l))
      (D C : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n)))
      (A : Track R D L) (B : Track R C L) (s : Solution P hi hl),
      Lifts E φ f a R ∧ HEq (actualRim P hi hl) Q ∧ HEq (baseMap P hi hl) D.b ∧
      (∀ t : Vertex (Core.flags i (last n)), unname ((R.run B.C).d.app _ t).val =
        Unary.extensionModel (G := G) E p φ) ∧
      C.b = D.b ∧ C.restrict (Active.rim i).ι = Q ∧ B.C = A.C ∧
      B.J.restrict ((absent i).ι ▷ Δ[1]) = A.J.restrict ((absent i).ι ▷ Δ[1]) ∧
      HEq s.d C.d ∧ HEq s.K C.K ∧
      H = (horn n.len 0).ι ≫ SSet.yonedaEquiv.symm
        (show Categories.obj (op n) from cell s) := by
  obtain ⟨R,Q,L,D,A,lifts,eQ,eb,absEq,_,_,model⟩ :=
    actualAbsent w hj he hy hi hk hn hl W ha hv hp
  obtain ⟨_,_,u,v',eq,_,_⟩ := identify hi hk hn hl W hv hp
  have over := (relabelRim u v' eq eQ eb (Active.rim i).ι rfl).2
  have := Transitions.valueQuasi E 1
  have := Transitions.valueQuasi E l
  have kan (X : SSet.{v}) : (Active.space X (value E.val l)).KanComplex := by
    have : (Mapping X (value E.val l)).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X (value E.val l))
  have := kan (value F.val r)
  have := kan (value G.val r)
  have sq : Subcomplex.BicartSq (absent.{v} i ⊓ present i) (absent i) (present i)
      (Active.rim i) := { inf_eq := rfl, sup_eq := halves i }
  have sol := solveOutputs (E := E) hj (hy _ he.2) Q D.b over
    (fun o => (branches Q D.b eQ eb o).some)
  have fix := (correction_iff sq (absentAnodyne hi hk hn) D Q absEq).mpr sol
  obtain ⟨C,B,s,bc,rc,cc,h⟩ := correctedCell
    hi hk hn hl W hv hp A eQ eb absEq fix
  exact ⟨R,Q,L,D,C,A,B,s,lifts,eQ,eb,by rw [cc]; exact model,bc,rc,cc,h⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages
namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport Operations Transitions
variable {T U V U' V' : SSet.{v}} {q : U ⟶ V} {q' : U' ⟶ V'}
  {p : Selection q q'} {S : T.Subcomplex} {Q : Comparison q S.toSSet}
  {b : T ⟶ V} {C : Comparison q' S.toSSet} {c : T ⟶ V'}

/-- The two full squares associated with a selected branch. In particular,
both their restrictions, including the path coordinate, are fixed. -/
structure PanelSide.Completion (A : PanelSide p S Q b C c)
    (D : Comparison q' T) (Z : Comparison q T) where
  J : Comparison q (T ⊗ Δ[1])
  over : J.b = A.L
  start : J.restrict ι₀ = Z
  rim : J.restrict (S.ι ▷ Δ[1]) = A.J
  finish : ι₁ ≫ J.d = D.d ≫ p.top
  W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ V
  fixed : ι₀ ≫ W = fst _ _ ≫ c ≫ p.bottom
  along : ι₁ ≫ W = (D.d ▷ Δ[1]) ≫ p.path
  near : (ι₀ ▷ Δ[1]) ≫ W = (ι₁ ▷ Δ[1]) ≫ J.K
  far : (ι₁ ▷ Δ[1]) ≫ W = D.K ≫ p.bottom
  rimW : ((S.ι ▷ Δ[1]) ▷ Δ[1]) ≫ W = A.W

variable {F G E : SymmetricMonoidal.{v}} {n l : ℕ} {j : Vertex (strong F G)}
  {a : value F.val n ⟶ value G.val n} {f : value F.val 1 ⟶ value G.val 1}

/-- A choice on a selected cube, independent of how the different
outputs of the original chain are to be assembled. -/
structure Branch.Lift {D : SSet.{v}}
    {R : Comparison (pull D a) S.toSSet} {b : T ⟶ space (value F.val n) D}
    (A : Branch.{u,v} j D a S R b) where
  C : Comparison (pull D A.vertical) T
  base : C.b = A.base
  rim : C.restrict S.ι = A.rim
  linear : ∀ x : Vertex T, condition.{u,v} G D A.width (C.d.app _ x).val

theorem Branch.hasLift {D : SSet.{v}} [D.Quasicategory]
    {R : Comparison (pull D a) S.toSSet} {b : T ⟶ space (value F.val n) D}
    (A : Branch.{u,v} j D a S R b)
    (hj : component (F := F) (G := G) j f)
    (hy : ∀ r, CategoricalEquivalence (restriction.{u,v} f D r)) :
    Nonempty A.Lift := by
  obtain ⟨d,K,hd,hK,s,t,h⟩ := Active.extend hj (hy _) A.label S A.rim.d A.linear
    A.base A.rim.K (A.rim.startEq.trans A.over) A.rim.endEq
  exact ⟨⟨⟨_,_,_,s,t⟩,rfl,Comparison.ext A.over.symm hd hK,h⟩⟩

/-- Simultaneous descent relative to the *chosen* selected fillers.
Lifting only the comparisons without their homotopies would leave no
control over the restrictions of the reassembled map. -/
theorem completeOutputs
    (Q : Comparison (pull (value E.val l) a) S.toSSet)
    (b : T ⟶ space (value F.val n) (value E.val l)) (h : Q.b = S.ι ≫ b)
    (A : ∀ o : Fin l, Branch.{u,v} j (value E.val 1) a S
      (postComparison Q (projection E.val l o))
      (b ≫ postCore _ (projection E.val l o)))
    (D : ∀ o, (A o).Lift) :
    ∃ Z : Comparison (pull (value E.val l) a) T, Z.b = b ∧ Z.restrict S.ι = Q ∧
      ∀ o, Nonempty ((A o).side.Completion (D o).C
        (postComparison Z (projection E.val l o))) := by
  have := valueQuasi E 1
  have kan (X : SSet.{v}) : (space X (value E.val 1)).KanComplex := by
    have : (Mapping X (value E.val 1)).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X (value E.val 1))
  have := kan (value F.val n)
  have := kan (value G.val n)
  choose Y M ov rim _b _r fin fixed along near far rimW using
    fun o => (A o).side.extend (D o).C (D o).base (D o).rim
  have stop (o : Fin l) : (A o).side.J.restrict ι₁ =
      ((Y o).restrict ι₁).restrict S.ι :=
    congrArg (fun R => Comparison.restrict R ι₁) (rim o).symm
  obtain ⟨Z,J,zb,zr,hj⟩ := outputPaths a E l S Q b h
    (fun o => (Y o).restrict ι₁) (fun o => (A o).side.L) (fun o => (A o).side.J)
    (fun o => (A o).side.first) (fun o => congrArg (ι₁ ≫ ·) (ov o).symm)
    (fun o => (A o).side.over) (fun o => (A o).side.start) stop
  refine ⟨Z,zb,zr,fun o => ?_⟩
  obtain ⟨jb,js,je,jr⟩ := hj o
  exact ⟨⟨J o,jb,js,jr,(congrArg Comparison.d je).trans (fin o),
    M o,fixed o,along o,(near o).trans (congrArg Comparison.K je.symm),far o,rimW o⟩⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages
namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active SSet RimTransport SlotRealization Operations
open Boundary (last)
open MotYonedaFree.Transport
open Opposite
variable {n : SimplexCategory} {i k : Index n}
  {F G E : SymmetricMonoidal.{v}} {r l : ℕ} {φ : Fin r → Option (Fin l)}
  {j : Vertex (strong F G)} {x : Vertex (strong F E)}
  {f : value F.val 1 ⟶ value G.val 1} {a : value F.val r ⟶ value G.val r}
  {p : value G.val 1 ⟶ value E.val 1}


/-- Prescribe both the branch comparisons and the selected solutions.
The same filler realizes all the full squares and the original normal
representative on the absent faces. -/
theorem selectedCellWithPaths
    (w : Unary.Models.{u,v} j f x p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ m, CategoricalEquivalence (restriction.{u,v} f D m))
    (hi : i.val = 1) (hk : k.val = 2) (hn : 3 ≤ n.len) (hl : i < last n)
    {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {H : Outer.{v} n} (W : Reads H P)
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin r → Option (Fin r))) a)
    (hv : Monoidal.Realizes (hornEdge hn H 0 i (Fin.zero_le _)) a)
    (hp : Monoidal.Realizes (hornEdge hn H i (last n) (Fin.le_last _))
      (Unary.extensionModel (G := G) E p φ))
    (branches : ∀ (Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
      (b : Core.flags i (last n) ⟶ Active.space (value F.val r) (value E.val l)),
      HEq (actualRim P hi hl) Q → HEq (baseMap P hi hl) b →
      ∀ o : Fin l, Branch.{u,v} j (value E.val 1) a (Active.rim i)
        (postComparison Q (projection E.val l o)) (b ≫ postCore _ (projection E.val l o)))
    (chosen : ∀ Q b eq eb o, (branches Q b eq eb o).Lift) :
    ∃ (R : Rule.{u,v} (F := F) (G := G) E φ f a)
      (Q : Comparison (Active.pull (value E.val l) a) (Active.rim i).toSSet)
      (L : Core.flags i (last n) ⊗ Δ[1] ⟶ Active.space (value F.val r) (value E.val l))
      (D C : Comparison (Active.pull (value E.val l) a) (Core.flags i (last n)))
      (A : Track R D L) (B : Track R C L) (s : Solution P hi hl)
      (U : ∀ o : Fin l, Branch.{u,v} j (value E.val 1) a (Active.rim i)
        (postComparison Q (projection E.val l o)) (D.b ≫ postCore _ (projection E.val l o)))
      (V : ∀ o, (U o).Lift),
      Lifts E φ f a R ∧ HEq (actualRim P hi hl) Q ∧ HEq (baseMap P hi hl) D.b ∧
      (∀ t : Vertex (Core.flags i (last n)), unname ((R.run B.C).d.app _ t).val =
        Unary.extensionModel (G := G) E p φ) ∧
      C.b = D.b ∧ C.restrict (Active.rim i).ι = Q ∧ B.C = A.C ∧
      B.J.restrict ((absent i).ι ▷ Δ[1]) = A.J.restrict ((absent i).ι ▷ Δ[1]) ∧
      HEq s.d C.d ∧ HEq s.K C.K ∧
      (∃ (eq : HEq (actualRim P hi hl) Q) (eb : HEq (baseMap P hi hl) D.b),
        U = branches Q D.b eq eb ∧ HEq V (chosen Q D.b eq eb)) ∧
      (∀ o, Nonempty ((U o).side.Completion (V o).C
        (postComparison C (projection E.val l o)))) ∧
      Correction (absent i) (present i) (Active.rim i) (present_le i) D Q ∧
      H = (horn n.len 0).ι ≫ SSet.yonedaEquiv.symm
        (show Categories.obj (op n) from cell s) := by
  obtain ⟨R,Q,L,D,A,lifts,eQ,eb,absEq,_,_,model⟩ :=
    actualAbsent w hj he hy hi hk hn hl W ha hv hp
  obtain ⟨_,_,u,v',eq,_,_⟩ := identify hi hk hn hl W hv hp
  have over := (relabelRim u v' eq eQ eb (Active.rim i).ι rfl).2
  have := Transitions.valueQuasi E 1
  have := Transitions.valueQuasi E l
  have kan (X : SSet.{v}) : (Active.space X (value E.val l)).KanComplex := by
    have : (Mapping X (value E.val l)).Quasicategory := MotMappingCore.exponentials.2 _ _
    exact MotCategoriesQuasi.coreKan (C := Mapping X (value E.val l))
  have := kan (value F.val r)
  have := kan (value G.val r)
  have sq : Subcomplex.BicartSq (absent.{v} i ⊓ present i) (absent i) (present i)
      (Active.rim i) := { inf_eq := rfl, sup_eq := halves i }
  let U := branches Q D.b eQ eb
  let V := chosen Q D.b eQ eb
  obtain ⟨C,bc,rc,paths⟩ := completeOutputs (E := E) Q D.b over U V
  have an := absentAnodyne.{v} hi hk hn
  have fix := (correction_iff sq an D Q absEq).mpr ⟨C,bc,rc⟩
  have ac : C.restrict (absent i).ι = D.restrict (absent i).ι :=
    (congrArg (fun Z => Comparison.restrict Z (Subcomplex.homOfLE (absent_le i))) rc).trans absEq.symm
  obtain ⟨B,cc,bt⟩ := replaceTrack _ an A bc ac
  obtain ⟨M,mb,mr,md,mk⟩ := unlabelComparison (Active.rim i) C u v' eq eQ
    (eb.trans (heq_of_eq bc.symm)) rc
  let s := ofComparison P hi hl M mb mr
  exact ⟨R,Q,L,D,C,A,B,s,U,V,lifts,eQ,eb,by rw [cc]; exact model,bc,rc,cc,bt,md,mk,
    ⟨eQ,eb,rfl,HEq.rfl⟩,paths,fix,cell_horn s W⟩

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active FlagAction SSet RimTransport Opposite
open Boundary (last)
open MotYonedaFree.Transport
variable {n : SimplexCategory} {i : Index n}

/-- Reading the constructed simplex recovers the complete chosen path. -/
lemma readCell {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {hi : i.val = 1}
    {hl : i < last n} (s : Solution P hi hl) :
    (readComparison (cell s) (Fin.zero_le i) hl).K = s.K := by
  change prefixFlags (Fin.zero_le i) hl ≫ actions (cell s) 0 (last n) = _
  rw [(cell_tracks s).2]
  exact (Category.assoc (prefixFlags (Fin.zero_le i) hl) (Active.split hl) s.K).symm.trans
    ((congrArg (· ≫ s.K) (prefix_split hi hl)).trans (Category.id_comp _))

open Classical in
/-- Read back any extraction satisfying the frozen action and splitting laws. -/
lemma readCellOfActions {P : MotCategoriesQuasi.Panel.{v} (0 : Index n)} {hi : i.val = 1}
    {hl : i < last n} (s : Solution P hi hl)
    (H : Core.flags.{v} i (last n) ⊗ Δ[1] ⟶ Core.flags 0 (last n))
    (S : Core.flags.{v} 0 (last n) ⟶ Core.flags i (last n) ⊗ Δ[1])
    (A : Core.flags 0 (last n) ⟶ space ((cell s).ob 0).val ((cell s).ob (last n)).val)
    (hs : ∀ (m : SimplexCategory) (z : (Core.flags.{v} 0 (last n)).obj (op m)) t,
      ((S.app _ z).1.down.val t = insert i (z.down.val t ∩ Set.Ici i)) ∧
      stdSimplex.asOrderHom (S.app _ z).2 t = if i ∈ z.down.val t then 1 else 0)
    (ha : ∀ m (z : Flag n m) (w : Admissible 0 (last n) z),
      Core.action A w = (cell s).act 0 (last n) m z w)
    (e : H ≫ S = 𝟙 _) :
    H ≫ A = s.K := by
  have es : S = Active.split hl := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · apply ULift.ext
      apply Subtype.ext
      funext t
      exact (hs m.unop z t).1
    · apply stdSimplex.ext
      intro t
      exact (hs m.unop z t).2
  have ea : A = actions (cell s) 0 (last n) := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Function.LeftInverse.injective (@Core.encode_family _ _ m.unop)
    exact (ha _ _ z.down.property).trans (recover _ _ _).symm
  have act := ea.trans (cell_tracks s).2
  rw [es] at e
  exact (congrArg (H ≫ ·) act).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s.K) e).trans (Category.id_comp _)))

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active FlagAction SSet RimTransport Opposite
open Boundary (last)

/-- The same extraction recovers all chosen paths and commutes with
every restriction that keeps the start of the path isolated. -/
theorem extractPaths :
    ∃ K : ∀ (n : SimplexCategory) (X : Simplex.{v} n) (a i j : Index n), a ≤ i → i < j →
        (Core.flags i j ⊗ Δ[1] ⟶ space (X.ob a).val (X.ob j).val),
      (∀ (n : SimplexCategory) (i : Index n) (P : MotCategoriesQuasi.Panel.{v} (0 : Index n))
        (hi : i.val = 1) (hl : i < last n) (s : Solution P hi hl),
        K n (cell s) 0 i _ (Fin.zero_le i) hl = s.K) ∧
      (∀ (n l : SimplexCategory) (α : n ⟶ l) (a i j : Index n) (p : a ≤ i) (h : i < j)
        (hj : α.toOrderHom i < α.toOrderHom j),
        (∀ k, i ≤ k → k ≤ j → α.toOrderHom k = α.toOrderHom i → k = i) →
        ∀ X : Simplex.{v} l, K n (X.restrict α) a i j p h =
          (FlagAction.reindex α i j ▷ Δ[1]) ≫
            K l X (α.toOrderHom a) _ _ (α.toOrderHom.monotone p) hj) := by
  obtain ⟨H,R,S,A,F,C,_,hr,hs,ha,_,hc,nat,splitEq⟩ := flagPaths.{v}
  refine ⟨fun n X a i j p h => (C n X a i j p h).K,?_,?_⟩
  · intro n i P hi hl s
    exact (hc _ _ _ _ _ _ _).2.1.trans
      (readCellOfActions s _ (S n i hl) _ (hs n i hl) (ha n (cell s) 0 (last n)) (splitEq n i hl hi))
  · intro n l α a i j p h hj uniq X
    have er : R n l α i j = FlagAction.reindex α i j := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro z
      apply ULift.ext
      apply Subtype.ext
      exact hr n l α i j m.unop z
    rw [← er]
    exact (nat n l α a i j p h hj uniq).2 X

end GeoVolumeTwo.MotDay.Restriction.PanelStages

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open SSet Opposite
variable {X Y : SSet.{v}}

/-- Assigning the top simplices is enough even for simultaneous
attachments with several upper simplices sharing one lower simplex. -/
abbrev Values (X Y : SSet.{v}) := ∀ n, X.nonDegenerate n → Y _⦋n⦌

def Compatible (a : Values X Y) : Prop :=
  ∀ n (x : X.nonDegenerate (n+1)) (i : Fin (n+2))
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m),
    X.δ i x.val = X.map f.op z.val → Y.δ i (a _ x) = Y.map f.op (a _ z)

/-- The Eilenberg-Zilber decomposition reduces the naturality check to
codimension-one faces of the nondegenerate simplices. -/
theorem realize (a : Values X Y) (ha : Compatible a) :
    ∃ h : X ⟶ Y, ∀ n (x : X.nonDegenerate n), h.app _ x.val = a n x := by
  have lift (n : ℕ) (x : X _⦋n⦌) :
      ∃ y : Y _⦋n⦌, ∀ m (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m),
        x = X.map f.op z.val → y = Y.map f.op (a m z) := by
    obtain ⟨m,f,hf,z,e⟩ := X.exists_nonDegenerate x
    refine ⟨Y.map f.op (a m z),?_⟩
    intro l g hg u b
    obtain rfl := X.unique_nonDegenerate_dim x f z e g u b
    have ez := X.unique_nonDegenerate_simplex x f z e g u b
    have ef := X.unique_nonDegenerate_map x f z e g u b
    rw [ez,ef]
  choose b hb using lift
  have act (n : ℕ) (x : X.nonDegenerate n) (l : ℕ) (g : ⦋l⦌ ⟶ ⦋n⦌) :
      b l (X.map g.op x.val) = Y.map g.op (a n x) := by
    induction n using Nat.strong_induction_on generalizing l with
    | h n ih =>
      by_cases h : Function.Surjective g.toOrderHom
      · have : Epi g := SimplexCategory.epi_iff_surjective.mpr h
        exact hb _ _ n g x rfl
      cases n with
      | zero => exact (h (fun _ => ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩)).elim
      | succ n =>
        obtain ⟨i,k,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective g h
        obtain ⟨m,f,hf,z,e⟩ := X.exists_nonDegenerate (X.δ i x.val)
        have u := ha n x i m f z e
        have le := SimplexCategory.le_of_epi f
        rw [op_comp,X.map_comp,Y.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
        change b l (X.map k.op (X.δ i x.val)) = Y.map k.op (Y.δ i (a _ x))
        rw [e,u,← ConcreteCategory.comp_apply,← X.map_comp,← op_comp,
          ← ConcreteCategory.comp_apply,← Y.map_comp,← op_comp]
        exact ih m (by omega) z l (k ≫ f)
  have nat (n l : ℕ) (g : ⦋n⦌ ⟶ ⦋l⦌) (x : X _⦋l⦌) :
      b n (X.map g.op x) = Y.map g.op (b l x) := by
    obtain ⟨m,f,hf,z,rfl⟩ := X.exists_nonDegenerate x
    rw [act m z l f,← ConcreteCategory.comp_apply,← X.map_comp,← op_comp,
      ← ConcreteCategory.comp_apply,← Y.map_comp,← op_comp,act]
  refine ⟨{app := fun m => ↾fun x => b m.unop.len x
           naturality := ?_},?_⟩
  · intro m l f
    exact ConcreteCategory.hom_ext _ _ (nat l.unop.len m.unop.len f.unop)
  · intro n x
    simpa using hb n x.val n (𝟙 _) x (by simp)

abbrev Test (X Y : SSet.{v}) := ∀ n, X.nonDegenerate n → Y _⦋n⦌ → Prop

variable (r : Rank X) (P : Test X Y)

structure Stage (k : ℕ) where
  value : ∀ n (x : X.nonDegenerate n), r n x < k → Y _⦋n⦌
  test : ∀ n x h, P n x (value n x h)
  face : ∀ n (x : X.nonDegenerate (n+1)) (i : Fin (n+2))
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m),
    X.δ i x.val = X.map f.op z.val → ∀ hx hz,
      Y.δ i (value _ x hx) = Y.map f.op (value _ z hz)

variable {r P} {k : ℕ}
abbrev Layer (r : Rank X) (Y : SSet.{v}) (k : ℕ) :=
  ∀ n (x : X.nonDegenerate n), r n x = k → Y _⦋n⦌

def Stage.next (a : Stage r P k) (t : Layer r Y k)
    (n : ℕ) (x : X.nonDegenerate n) (h : r n x < k+1) : Y _⦋n⦌ :=
  if e : r n x < k then a.value n x e else t n x (by omega)

def Fits (a : Stage r P k) (t : Layer r Y k) : Prop :=
  (∀ n x h, P n x (t n x h)) ∧
  ∀ n (x : X.nonDegenerate (n+1)) (i : Fin (n+2))
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m),
    X.δ i x.val = X.map f.op z.val → ∀ (hx : r _ x = k) hz,
      Y.δ i (t _ x hx) = Y.map f.op (a.next t _ z hz)

lemma advance (hr : Decreasing r) (a : Stage r P k) (t : Layer r Y k)
    (ht : Fits a t) : ∃ b : Stage r P (k+1),
      ∀ n x (h : r n x < k), b.value n x (Nat.lt_succ_of_lt h) = a.value n x h := by
  refine ⟨⟨a.next t,?_,?_⟩,?_⟩
  · intro n x h
    unfold Stage.next
    split
    · exact a.test _ _ _
    · exact ht.1 _ _ _
  · intro n x i m f hf z e hx hz
    by_cases u : r _ x < k
    · have v := (hr n x i m f z e).trans_lt u
      simp only [Stage.next,dite_eq_left u,dite_eq_left v]
      exact a.face _ _ _ _ _ _ e u v
    · have eq : r _ x = k := by omega
      rw [Stage.next,dite_eq_right u]
      exact ht.2 _ _ _ _ _ _ e eq hz
  · intro n x h
    exact dite_eq_left h

theorem assemble (hr : Decreasing r)
    (fill : ∀ k (a : Stage r P k), ∃ t, Fits a t) :
    ∃ h : X ⟶ Y, ∀ n (x : X.nonDegenerate n), P n x (h.app _ x.val) := by
  have step (k : ℕ) (a : Stage r P k) := advance hr a _ (fill k a).choose_spec
  let init : Stage r P 0 :=
    ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ _ _ _ _ _ hx => (Nat.not_lt_zero _ hx).elim⟩
  let a : ∀ k, Stage r P k := Nat.rec init (fun k b => (step k b).choose)
  let v : Values X Y := fun n x => (a (r n x + 1)).value n x (Nat.lt_succ_self _)
  have stable (n : ℕ) (x : X.nonDegenerate n) (k : ℕ) (h : r n x < k) :
      (a k).value n x h = v n x := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ l e ih => exact ((step l (a l)).choose_spec n x e).trans ih
  have hv : Compatible v := by
    intro n x i m f hf z e
    have hz := Nat.lt_succ_of_le (hr n x i m f z e)
    rw [← stable m z _ hz]
    exact (a (r _ x + 1)).face _ _ _ _ _ _ e (Nat.lt_succ_self _) hz
  obtain ⟨h,hh⟩ := realize v hv
  exact ⟨h,fun n x => by rw [hh]; exact (a (r n x + 1)).test _ _ _⟩

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions Rows
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : value G.val 1 ⟶ value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}

/-- Test the prescribed horn and the edges of a possibly degenerate simplex. -/
def OnCell (j : Vertex (strong F G)) (x : Vertex (strong F E))
    (p : Mot.value G.val 1 ⟶ Mot.value E.val 1)
    (k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v})
    {n : ℕ} (c : Prism.{v} _⦋n⦌) (y : Categories.{v} _⦋n⦌) : Prop :=
  (∀ m (α : ⦋m⦌ ⟶ ⦋n⦌) (z : ((Λ[2,0] : SSet) ⊗ base.{v} : SSet) _⦋m⦌),
    (Λ[2,0].ι ▷ base).app _ z = Prism.map α.op c →
    Categories.map α.op y = k.app _ z) ∧
  (∀ α : ⦋1⦌ ⟶ ⦋n⦌, diagramRule j x p (Prism.map α.op c) (Categories.map α.op y))

/-- On each cell require the old time horn on all its restrictions
and the transition labels on every edge. -/
def panelTest (j : Vertex (strong F G)) (x : Vertex (strong F E))
    (p : value G.val 1 ⟶ value E.val 1)
    (k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}) :
    Test Prism.{v} Categories.{v} := fun _ c y => OnCell j x p k c.val y

theorem ofLayers {r : Rank Prism.{v}} (hr : Decreasing r)
    (fill : ∀ d (a : Stage r (panelTest j x p k) d), ∃ t, Fits a t) :
    ∃ h : Prism ⟶ Categories.{v}, (Λ[2,0].ι ▷ base) ≫ h = k ∧
      Walk.Labels (diagramRule j x p) (𝟙 _) h := by
  obtain ⟨h,e⟩ := assemble hr fill
  refine ⟨h,?_,?_⟩
  · apply NatTrans.ext
    funext l
    obtain ⟨⟨m⟩⟩ := l
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨n,f,hf,c,v⟩ := Prism.exists_nonDegenerate ((Λ[2,0].ι ▷ base).app _ z)
    change h.app _ ((Λ[2,0].ι ▷ base).app _ z) = k.app _ z
    rw [v,NatTrans.naturality_apply]
    exact (e n c).1 m f z v
  · intro z
    change diagramRule j x p z (h.app _ z)
    obtain ⟨n,f,hf,c,v⟩ := Prism.exists_nonDegenerate z
    rw [v,NatTrans.naturality_apply]
    exact (e n c).2 f

/-- A global labelled extension supplies a space of choices with
identity projection, hence strict boundary lifts in every dimension. -/
theorem choicesOfGlobal {h : Prism ⟶ Categories.{v}}
    (hk : (Λ[2,0].ι ▷ base) ≫ h = k) (lab : Walk.Labels (diagramRule j x p) (𝟙 _) h) :
    ∃ (Z : SSet.{v+1}) (π : Z ⟶ base.{v}) (H : Δ[2] ⊗ Z ⟶ Categories.{v}),
      (Λ[2,0].ι ▷ Z) ≫ H = ((Λ[2,0] : SSet) ◁ π) ≫ k ∧
      (∀ z : Vertex Z, π.app _ z = nerveEquiv.symm ⟨1⟩ →
        Monoidal.Realizes (SSet.yonedaEquiv
          (lift (stdSimplex.δ 0) (SSet.const (X := Δ[1]) z) ≫ H))
          (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1)))) ∧
      ∀ (n : ℕ) (c : base.{v}.nonDegenerate n) (a : (∂Δ[n] : SSet) ⟶ Z),
        a ≫ π = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm c.val →
        ∃ t : Δ[n] ⟶ Z, ∂Δ[n].ι ≫ t = a ∧ t ≫ π = SSet.yonedaEquiv.symm c.val := by
  refine ⟨base,𝟙 _,h,by simpa using hk,?_,?_⟩
  · intro z hz
    change z = pt 1 at hz
    subst z
    let edge : Δ[1] ⟶ Prism.{v} := lift (stdSimplex.δ 0) (SSet.const (pt 1))
    have test := lab (SSet.yonedaEquiv edge)
    change Monoidal.Realizes (SSet.yonedaEquiv (edge ≫ h)) _
    rw [SSet.yonedaEquiv_comp]
    change diagramRule j x p (SSet.yonedaEquiv edge) _ at test
    have eq : SSet.yonedaEquiv edge =
        (SSet.yonedaEquiv (stdSimplex.δ 0), (arrowOf (some : Fin 1 → Option (Fin 1))).edge) := by
      refine Prod.ext rfl ?_
      change base.σ 0 (pt 1) = (nerve.edgeMk (𝟙 (⟨1⟩ : PointedArity.{v+1}))).edge
      rw [nerve.edgeMk_id]
      rfl
    rw [eq] at test
    rw [eq]
    exact test.2.2.2.1 rfl rfl
  · intro n c a ha
    exact ⟨_,ha.symm.trans (Category.comp_id _),Category.comp_id _⟩

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Rows
open Mot Mot.Day SSet Transitions
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : value G.val 1 ⟶ value E.val 1}
  {f : value F.val 1 ⟶ value G.val 1} {n m l : ℕ}

/-- Both types of triangles for a transition through an intermediate
arity. In particular one may insert an ordered projection in the source
or attach all the inert projections in the target. -/
theorem transitionTriangles (w : Unary.Models.{u,v} j f x p)
    (φ : Fin n → Option (Fin m)) (ψ : Fin m → Option (Fin l))
    {a c d : Categories.{v} _⦋1⦌}
    (ha : Monoidal.Realizes a (Unary.extensionModel (G := G) E p φ))
    (hc : Monoidal.Realizes c (Unary.extensionModel (G := G) E p ψ))
    (hd : Monoidal.Realizes d (Unary.extensionModel (G := G) E p (fun i => (φ i).bind ψ))) :
    (∃ t : Categories.{v} _⦋2⦌, Categories.δ 2 t = G.val.app _ (arrowOf φ).edge ∧
      Categories.δ 1 t = d ∧ Categories.δ 0 t = c) ∧
    (∃ t : Categories.{v} _⦋2⦌, Categories.δ 2 t = a ∧ Categories.δ 1 t = d ∧
      Categories.δ 0 t = E.val.app _ (arrowOf ψ).edge) := by
  have := valueQuasi G n
  have := valueQuasi G m
  have := valueQuasi E m
  have := valueQuasi E l
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨r,s,_⟩ := w.2.2.2.2.2.1 φ ψ
  constructor
  · obtain ⟨t⟩ := MotMappingCore.Pointwise.triangle _ _ _
      (MotCategories.Arrows.edge_comp (A := ⟨value G.val n,inferInstance⟩)
        (B := ⟨value G.val m,inferInstance⟩) (D := ⟨value E.val l,inferInstance⟩)
        (move G.val φ) (Unary.extensionModel (G := G) E p ψ) r)
    exact ⟨t.simplex,t.d₂.trans (realizedArrow _ _ (moveRealizes G.val φ)).symm,
      t.d₁.trans (realizedArrow _ _ hd).symm,t.d₀.trans (realizedArrow _ _ hc).symm⟩
  · obtain ⟨t⟩ := MotMappingCore.Pointwise.triangle _ _ _
      (MotCategories.Arrows.edge_comp (A := ⟨value G.val n,inferInstance⟩)
        (B := ⟨value E.val m,inferInstance⟩) (D := ⟨value E.val l,inferInstance⟩)
        (Unary.extensionModel (G := G) E p φ) (move E.val ψ) s)
    exact ⟨t.simplex,t.d₂.trans (realizedArrow _ _ ha).symm,
      t.d₁.trans (realizedArrow _ _ hd).symm,
      t.d₀.trans (realizedArrow _ _ (moveRealizes E.val ψ)).symm⟩

end GeoVolumeTwo.MotDay.Restriction.Rows

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open SSet Opposite
variable {X Y : SSet.{v}} {r : Rank X} {P : Test X Y} {k : ℕ}

namespace Stage
variable (a : Stage r P k)

def read {n : ℕ} {x : X _⦋n⦌} (u : Old r k x) : Y _⦋n⦌ :=
  let m := u.choose
  let f := u.choose_spec.choose
  let v := u.choose_spec.choose_spec
  let w := v.choose_spec
  Y.map f.op (a.value m w.choose w.choose_spec.2)

lemma read_eq {n : ℕ} {x : X _⦋n⦌} (u : Old r k x)
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m)
    (e : x = X.map f.op z.val) (p : r m z < k) :
    a.read u = Y.map f.op (a.value m z p) := by
  suffices ∀ l (g : ⦋n⦌ ⟶ ⦋l⦌) [Epi g] (y : X.nonDegenerate l),
      x = X.map g.op y.val → ∀ h, Y.map g.op (a.value l y h) = Y.map f.op (a.value m z p) from
    @this _ _ u.choose_spec.choose_spec.choose _ u.choose_spec.choose_spec.choose_spec.choose_spec.1 _
  intro l g hg y b h
  obtain rfl := X.unique_nonDegenerate_dim x f z e g y b
  have ey := X.unique_nonDegenerate_simplex x f z e g y b
  have eg := X.unique_nonDegenerate_map x f z e g y b
  subst y g
  rfl

lemma read_map (hr : Decreasing r) (n : ℕ) (x : X.nonDegenerate n) (hx : r n x < k)
    (l : ℕ) (g : ⦋l⦌ ⟶ ⦋n⦌) :
    ∃ u : Old r k (X.map g.op x.val), a.read u = Y.map g.op (a.value n x hx) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases h : Function.Surjective g.toOrderHom
    · have : Epi g := SimplexCategory.epi_iff_surjective.mpr h
      exact ⟨⟨n,g,this,x,rfl,hx⟩,a.read_eq _ n g x rfl hx⟩
    cases n with
    | zero => exact (h (fun _ => ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩)).elim
    | succ n =>
      obtain ⟨i,v,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective g h
      obtain ⟨m,f,hf,z,e⟩ := X.exists_nonDegenerate (X.δ i x.val)
      have hz := (hr n x i m f z e).trans_lt hx
      have u := a.face n x i m f z e hx hz
      have le := SimplexCategory.le_of_epi f
      rw [op_comp,X.map_comp,Y.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
      change ∃ b : Old r k (X.map v.op (X.δ i x.val)), a.read b = Y.map v.op (Y.δ i (a.value _ x hx))
      rw [e,u,← ConcreteCategory.comp_apply,← X.map_comp,← op_comp,
        ← ConcreteCategory.comp_apply,← Y.map_comp,← op_comp]
      exact ih m (by omega) z hz l (v ≫ f)

lemma read_natural (hr : Decreasing r) {n l : ℕ} {x : X _⦋l⦌}
    (h : Old r k x) (g : ⦋n⦌ ⟶ ⦋l⦌) :
    ∃ u : Old r k (X.map g.op x), a.read u = Y.map g.op (a.read h) := by
  obtain ⟨m,f,hf,z,e,t⟩ := id h
  rw [a.read_eq h m f z e t,e,← ConcreteCategory.comp_apply,← X.map_comp,← op_comp,
    ← ConcreteCategory.comp_apply,← Y.map_comp,← op_comp]
  exact a.read_map hr m z t n (g ≫ f)

/-- Restrict the already assigned values to any prescribed portion of a
new cell. This includes the horns with one shared face omitted. -/
def restrict (hr : Decreasing r) {T : SSet.{v}} (f : T ⟶ X)
    (h : ∀ n (z : T _⦋n⦌), Old r k (f.app _ z)) : T ⟶ Y where
  app m := ↾fun z => a.read (h m.unop.len z)
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ g
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨u,e⟩ := a.read_natural hr (h m z) g.unop
    refine Eq.trans ?_ e
    exact congrArg (fun w : {x : X _⦋n⦌ // Old r k x} => a.read w.property)
      (Subtype.ext (NatTrans.naturality_apply f g z) :
        (⟨_,h n (T.map g z)⟩ : {x : X _⦋n⦌ // Old r k x}) = ⟨_,u⟩)


lemma read_congr {n : ℕ} {x y : X _⦋n⦌} {u : Old r k x} {v : Old r k y}
    (h : x = y) : a.read u = a.read v := by subst y; rfl

lemma hornMap (hr : Decreasing r) {n : ℕ} (x : X _⦋n+1⦌) (i : Fin (n+2))
    (old : ∀ j, j ≠ i → Old r k (X.δ j x)) :
    ∃ H : (Λ[n+1,i] : SSet) ⟶ Y,
      (∀ m (z : (Λ[n+1,i] : SSet) _⦋m⦌),
        ∃ h : Old r k ((Λ[n+1,i].ι ≫ SSet.yonedaEquiv.symm x).app _ z), H.app _ z = a.read h) ∧
      ∀ j (h : j ≠ i),
      SSet.yonedaEquiv (horn.ι i j h ≫ H) = a.read (old j h) := by
  let f := Λ[n+1,i].ι ≫ SSet.yonedaEquiv.symm x
  have h (m : ℕ) (z : (Λ[n+1,i] : SSet.{v}) _⦋m⦌) : Old r k (f.app _ z) := by
    obtain ⟨j,hj,hz⟩ := (mem_horn_iff_notMem_range z.val i).mp z.property
    obtain ⟨p,hp⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (stdSimplex.objEquiv z.val) j
      (fun a b => hz ⟨a,b⟩)
    have e : f.app _ z = X.map p.op (X.δ j x) := by
      change (SSet.yonedaEquiv.symm x).app _ z.val = _
      conv => lhs; arg 2; rw [← stdSimplex.objEquiv.symm_apply_apply z.val]
      rw [yonedaEquiv_symm_app_objEquiv_symm,hp,op_comp,X.map_comp]
      rfl
    rw [e]
    exact (a.read_natural hr (old j hj) p).choose
  refine ⟨a.restrict hr f h,fun m z => ⟨h m z,rfl⟩,fun j hj => ?_⟩
  rw [SSet.yonedaEquiv_comp]
  change a.read (h n (SSet.yonedaEquiv (horn.ι i j hj))) = _
  apply a.read_congr
  rw [← SSet.yonedaEquiv_comp]
  unfold f
  rw [horn.ι_ι_assoc,stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply]

end Stage
end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions Rows
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : Mot.value G.val 1 ⟶ Mot.value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}
  {r : Rank Prism.{v}} {d : ℕ}

lemma initial (hr : Decreasing r)
    (zero : ∀ n (z : Prism.nonDegenerate n), r n z = 0 → z.val.1 ∈ Λ[2,0].obj _)
    (hk : Walk.Labels (diagramRule j x p) (Λ[2,0].ι ▷ base) k)
    (a : Stage r (panelTest j x p k) 0) : ∃ t, Fits a t := by
  let s := Λ[2,0].ι ▷ base.{v}
  have inj (n : ℕ) : Function.Injective (s.app (Opposite.op ⦋n⦌)) :=
    fun _ _ h => by have t := congrArg Prod.snd h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) t
  let z := fun n (c : Prism.nonDegenerate n) (h : r n c = 0) =>
    (show ((Λ[2,0] : SSet) ⊗ base.{v} : SSet) _⦋n⦌ from (⟨c.val.1,zero n c h⟩,c.val.2))
  let t : Layer r Categories.{v} 0 := fun n c h => k.app _ (z n c h)
  refine ⟨t,?_,?_⟩
  · intro n c h
    change panelTest j x p k n c (k.app _ (z n c h))
    constructor
    · intro m α w e
      rw [← NatTrans.naturality_apply]
      apply congrArg (k.app _)
      apply inj
      rw [NatTrans.naturality_apply]
      exact e.symm
    · intro α
      have l := hk (((Λ[2,0] : SSet) ⊗ base.{v} : SSet).map α.op (z n c h))
      rw [NatTrans.naturality_apply,NatTrans.naturality_apply] at l
      exact l
  · intro n c i m f hf b e hc hb
    have h := Nat.eq_zero_of_le_zero ((hr n c i m f b e).trans hc.le)
    rw [Stage.next,dite_eq_right (Nat.not_lt_zero _)]
    change Categories.map (SimplexCategory.δ i).op (k.app _ (z _ c hc)) =
      Categories.map f.op (k.app _ (z _ b h))
    rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply]
    apply congrArg (k.app _)
    apply inj
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply]
    exact e

lemma Stage.edge (a : Stage r (panelTest j x p k) d) {z : Prism _⦋1⦌} (h : Old r d z) :
    diagramRule j x p z (a.read h) := by
  obtain ⟨m,f,hf,b,e,hb⟩ := id h
  rw [a.read_eq h m f b e hb,e]
  exact (a.test _ b hb).2 f

lemma Stage.prescribed (a : Stage r (panelTest j x p k) d) {n : ℕ} {z : Prism _⦋n⦌}
    (h : Old r d z) (w : ((Λ[2,0] : SSet) ⊗ base.{v} : SSet) _⦋n⦌)
    (e : (Λ[2,0].ι ▷ base).app _ w = z) : a.read h = k.app _ w := by
  obtain ⟨m,f,hf,b,u,hb⟩ := id h
  rw [a.read_eq h m f b u hb]
  exact (a.test _ b hb).1 n f w (e.trans u)


/-- The omitted face still contains time 1 and time 2. -/
def Survives {n : ℕ} (c : Prism.{v} _⦋n+1⦌) (i : Fin (n+2)) :=
  ∀ q : Fin 3, q ≠ 0 → ∃ b, b ≠ i ∧ c.1 b = q

lemma survives_mem {n m : ℕ} {c : Prism.{v} _⦋n+1⦌} {i : Fin (n+2)} (s : Survives c i)
    (α : ⦋m⦌ ⟶ ⦋n+1⦌) (w : ((Λ[2,0] : SSet) ⊗ base.{v} : SSet) _⦋m⦌)
    (e : (Λ[2,0].ι ▷ base).app _ w = Prism.map α.op c) :
    stdSimplex.objEquiv.symm α ∈ (horn.{v+1} (n+1) i).obj (Opposite.op ⦋m⦌) := by
  obtain ⟨q,hq,h⟩ := (mem_horn_iff_notMem_range w.1.val 0).mp w.1.property
  obtain ⟨b,hb,rfl⟩ := s q hq
  refine (mem_horn_iff_notMem_range _ i).mpr ⟨b,hb,?_⟩
  rintro ⟨z,rfl⟩
  exact h ⟨z,congrArg (fun u => u.1 z) e⟩

/-- When the missing face still crosses time, filling the horn respects
the prescribed part in every dimension, even above degenerate faces. -/
theorem Stage.attach (a : Stage r (panelTest j x p k) d)
    (hr : Decreasing r) {n : ℕ} (c : Prism.nonDegenerate (n+1)) (i : Fin (n+2))
    (s : Survives c.val i) (old : ∀ b, b ≠ i → Old r d (Prism.δ b c.val))
    (fill : Walk.LabelFill (diagramRule j x p) n i c.val) :
    ∃ y : Categories.{v} _⦋n+1⦌, panelTest j x p k _ c y ∧
      ∀ b (h : b ≠ i), Categories.δ b y = a.read (old b h) := by
  obtain ⟨H,hs,faces⟩ := a.hornMap hr c.val i old
  have labs : Walk.Labels (diagramRule j x p) (Λ[n+1,i].ι ≫ SSet.yonedaEquiv.symm c.val) H := by
    intro z
    obtain ⟨u,h⟩ := hs 1 z
    rw [h]
    exact a.edge u
  obtain ⟨y,e,l⟩ := fill H labs
  refine ⟨SSet.yonedaEquiv y,⟨?_,?_⟩,?_⟩
  · intro m α w eq
    let z : (Λ[n+1,i] : SSet.{v+1}) _⦋m⦌ := ⟨_,survives_mem s α w eq⟩
    obtain ⟨u,h⟩ := hs m z
    have v := a.prescribed u w (by
      change _ = (SSet.yonedaEquiv.symm c.val).app _ (stdSimplex.objEquiv.symm α)
      rw [yonedaEquiv_symm_app_objEquiv_symm]; exact eq)
    rw [e] at h
    have t := h.trans v
    change y.app _ (stdSimplex.objEquiv.symm α) = _ at t
    conv at t => lhs; rw [← SSet.yonedaEquiv.symm_apply_apply y,yonedaEquiv_symm_app_objEquiv_symm]
    exact t
  · intro α
    have t := l (stdSimplex.objEquiv.symm α)
    rw [yonedaEquiv_symm_app_objEquiv_symm] at t
    conv at t => rhs; rw [← SSet.yonedaEquiv.symm_apply_apply y,yonedaEquiv_symm_app_objEquiv_symm]
    exact t
  · intro b h
    have t := faces b h
    rw [e,horn.ι_ι_assoc,stdSimplex.yonedaEquiv_δ_comp] at t
    exact t


lemma inner {n : ℕ} (hn : 2 ≤ n) (i : Fin (n+2)) (hi : 0 < i) (hl : i < Fin.last _)
    (c : Prism _⦋n+1⦌) : Walk.LabelFill (diagramRule j x p) n i c := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  intro H lab
  obtain ⟨y,e⟩ := Quasicategory.hornFilling hi hl H
  exact ⟨y,e,Walk.allEdges hn lab e⟩

open Operations
variable {f : Mot.value F.val 1 ⟶ Mot.value G.val 1}

/-- Outer pairs left after splitting off discarded inputs. Their
first edge is vertical at the first input arity. -/
lemma activePair (w : Unary.Models.{u,v} j f x p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ m, CategoricalEquivalence (restriction.{u,v} f D m))
    {n : ℕ} (hn : 2 ≤ n) (c : Prism _⦋n+1⦌)
    (t₀ : c.1 0 = 0) (t₁ : c.1 (Fin.succ 0) = 1) (t₂ : c.1 (Fin.last _) = 2)
    (vertical : base.map (stdSimplex.objEquiv
        (stdSimplex.edge.{v+1} (n+1) 0 (Fin.succ 0) (Fin.zero_le _))).op c.2 =
      (arrowOf (some : Fin (c.2.obj (Fin.succ 0)).size → Option (Fin (c.2.obj (Fin.succ 0)).size))).edge)
    (hl : (c.2.obj (Fin.last _)).size = 1)
    (ha : IsActive (c.2.map (homOfLE (Fin.le_last (Fin.succ 0))))) :
    Walk.LabelFill (diagramRule j x p) n 0 c := by
  intro H lab
  let i : Fin (n+2) := Fin.succ 0
  let b : Fin (n+2) := ⟨2,by omega⟩
  have read (l r : Fin (n+2)) (e : l ≤ r) :
      Label j x p (c.1 l) (c.1 r) (c.2.map (homOfLE e))
        (H.app _ (horn.edge₃ _ _ l r e (by omega))) :=
    lab (horn.edge₃ _ _ l r e (by omega))
  have a := lab (horn.edge₃ _ _ 0 i (Fin.zero_le _) (by omega))
  change Label j x p (c.1 0) (c.1 (Fin.succ 0))
    (base.map (stdSimplex.objEquiv (stdSimplex.edge.{v+1} (n+1) 0 (Fin.succ 0)
      (Fin.zero_le _))).op c.2).hom _ at a
  rw [vertical,t₀,t₁] at a
  have z := read (Fin.succ 0) (Fin.last _) (Fin.le_last _)
  rw [t₁,t₂] at z
  have ib : Fin.succ (0 : Fin (n+1)) ≤ b := by change 1 ≤ (2 : ℕ); decide
  have q := read _ b ib
  have r' := read b _ (Fin.le_last _)
  rw [t₁] at q
  rw [t₂] at r'
  have tri := activeHorn w hj he hy _ hl ha (by omega : 3 ≤ n+1) H i b rfl rfl a z
  obtain ⟨y,ey⟩ := tri (fun _ =>
    ⟨_,_,_,c.1 b,t₁.symm.trans_le (stdSimplex.monotone_apply c.1 ib),
      c.2.map_comp (homOfLE ib) (homOfLE (Fin.le_last b)),q,r'⟩)
  exact ⟨y,ey,Walk.allEdges hn lab ey⟩

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions Rows
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : Mot.value G.val 1 ⟶ Mot.value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}
  {r : Rank Prism.{v}} {d : ℕ}

lemma panelFace {n : ℕ} {c : Prism.nonDegenerate (n+1)} {b : Prism.nonDegenerate n}
    {i : Fin (n+2)} (e : Prism.δ i c.val = b.val) {y : Categories.{v} _⦋n+1⦌}
    (hy : panelTest j x p k _ c y) : panelTest j x p k _ b (Categories.δ i y) := by
  constructor
  · intro m α z u
    have w := hy.1 m (α ≫ SimplexCategory.δ i) z
    rw [op_comp,Prism.map_comp,Categories.map_comp,
        ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at w
    rw [← e] at u
    exact w u
  · intro α
    have w := hy.2 (α ≫ SimplexCategory.δ i)
    rw [op_comp,Prism.map_comp,Categories.map_comp,
        ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at w
    rw [← e]
    exact w

lemma faceSwap {n : ℕ} (i : Fin (n+3)) (b : Fin (n+2)) :
    ∃ (l : Fin (n+3)) (t : Fin (n+2)), l ≠ i ∧
      SimplexCategory.δ b ≫ SimplexCategory.δ i =
        SimplexCategory.δ t ≫ SimplexCategory.δ l := by
  rcases lt_or_ge b.castSucc i with h|h
  · exact ⟨_,_,h.ne,SimplexCategory.δ_comp_δ' h⟩
  · exact ⟨_,_,(lt_of_le_of_lt h Fin.castSucc_lt_succ).ne',
      (SimplexCategory.δ_comp_δ'' h).symm⟩

/-- The missing face of a filled horn gives a compatible assignment
on its entire boundary. This also applies to each terminal projection
when all its missing faces are filled by the same simplex. -/
lemma Stage.missing {X Y : SSet.{v}} {r : Rank X} {P : Test X Y} {n : ℕ}
    (a : Stage r P d) (hr : Decreasing r)
    {c : X _⦋n+2⦌} {y : Y _⦋n+2⦌} (i : Fin (n+3))
    (old : ∀ l, l ≠ i → Old r d (X.δ l c))
    (eq : ∀ l (h : l ≠ i), Y.δ l y = a.read (old l h)) (b : Fin (n+2)) :
    ∃ h : Old r d (X.δ b (X.δ i c)), Y.δ b (Y.δ i y) = a.read h := by
  obtain ⟨l,t,ne,e⟩ := faceSwap i b
  have comp (Z : SSet.{v}) (z : Z _⦋n+2⦌) :
      Z.δ b (Z.δ i z) = Z.δ t (Z.δ l z) := by
    have u := congrArg (fun f : ⦋n⦌ ⟶ ⦋n+2⦌ => Z.map f.op z) e
    simp only [op_comp,Z.map_comp,ConcreteCategory.comp_apply] at u
    exact u
  rw [comp X,comp Y,eq l ne]
  obtain ⟨h,u⟩ := a.read_natural hr (old l ne) (SimplexCategory.δ t)
  exact ⟨h,u.symm⟩

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open SSet
variable {X Y : SSet.{v}} {P : Test X Y} {r : Rank X} {k : ℕ} {I : Type*}

/-- A block consists of the new cells with one common index. The index
can be the missing face itself. A cell of equal rank occurring as a
face must have the same index. -/
structure Blocks (r : Rank X) (k : ℕ) (I : Type*) where
  index : ∀ n (x : X.nonDegenerate n), r n x = k → I
  same : ∀ n (x : X.nonDegenerate (n+1)) (i : Fin (n+2))
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m),
    X.δ i x.val = X.map f.op z.val → ∀ hx hz, index _ x hx = index _ z hz

structure BlockSolution (B : Blocks r k I) (a : Stage r P k) (b : I) where
  val : ∀ n (x : X.nonDegenerate n) (h : r n x = k), B.index n x h = b → Y _⦋n⦌
  test : ∀ n x h g, P n x (val n x h g)
  old : ∀ n (x : X.nonDegenerate (n+1)) (i : Fin (n+2)) hx g (u : Old r k (X.δ i x.val)),
    Y.δ i (val _ x hx g) = a.read u
  common : ∀ n (x : X.nonDegenerate (n+1)) (i : Fin (n+2))
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m),
    X.δ i x.val = X.map f.op z.val → ∀ hx g hz u,
      Y.δ i (val _ x hx g) = Y.map f.op (val _ z hz u)

theorem joinBlocks (B : Blocks r k I) (a : Stage r P k)
    (solve : ∀ b, Nonempty (BlockSolution B a b)) : ∃ t, Fits a t := by
  let s := fun b => Classical.choice (solve b)
  let t : Layer r Y k := fun n x h => (s (B.index n x h)).val _ x h rfl
  refine ⟨t,fun n x h => (s _).test n x h rfl,?_⟩
  intro n x i m f hf z e hx hz
  unfold Stage.next
  split
  · next h =>
    let u : Old r k (X.δ i x.val) := ⟨m,f,hf,z,e,h⟩
    exact ((s _).old n x i hx rfl u).trans (a.read_eq u m f z e h)
  · next h =>
    have h' : r m z = k := by omega
    have w := B.same n x i m f z e hx h'
    have eq := (s _).common n x i m f z e hx rfl h' w.symm
    refine eq.trans (congrArg (Y.map f.op) ?_)
    exact (show ∀ b (hb : B.index m z h' = b), (s b).val _ z h' hb = t m z h' from
      fun b hb => by subst b; rfl) _ w.symm

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open SSet Opposite

variable {X Y : SSet.{v}} {P : Test X Y} {r : Rank X} {k : ℕ}

private lemma Stage.next_old (a : Stage r P k) (t : Layer r Y k)
    {n : ℕ} {x : X _⦋n⦌} (u : Old r k x)
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m)
    (e : x = X.map f.op z.val) (hz : r m z < k+1) :
    a.read u = Y.map f.op (a.next t _ z hz) := by
  obtain ⟨l,g,hg,b,q,hb⟩ := id u
  obtain rfl := X.unique_nonDegenerate_dim x f z e g b q
  have eq := X.unique_nonDegenerate_simplex x f z e g b q
  subst b
  rw [Stage.next,dite_eq_left hb]
  exact a.read_eq u m f z e hb

private lemma Stage.next_new (a : Stage r P k) (t : Layer r Y k)
    {n : ℕ} {x : X _⦋n⦌} (b : X.nonDegenerate n) (hb : r n b = k) (q : x = b.val)
    (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] (z : X.nonDegenerate m)
    (e : x = X.map f.op z.val) (hz : r m z < k+1) :
    t n b hb = Y.map f.op (a.next t _ z hz) := by
  have qb : x = X.map (𝟙 ⦋n⦌).op b.val := by simpa using q
  obtain rfl := X.unique_nonDegenerate_dim x (𝟙 _) b qb f z e
  have eq := X.unique_nonDegenerate_simplex x (𝟙 _) b qb f z e
  have ef := X.unique_nonDegenerate_map x (𝟙 _) b qb f z e
  subst z f
  rw [Stage.next,dite_eq_right (not_lt.mpr hb.ge)]
  simp

/-- Select one value for each lower simplex before choosing its upper
extensions. Thus every upper simplex attached to a given lower simplex
has the same prescribed face, even in the case of a whole fan. -/
theorem positiveLayer (o : PrismOrder.{v}) {d : ℕ} (hd : d ≠ 0)
    {Y : SSet.{v+1}} {P : Test Prism.{v} Y} (a : Stage o.rank P d)
    (solve : ∀ n (b : Prism.nonDegenerate (n+1)), o.rank _ b = d → o.lower _ b →
      ∀ (old : ∀ i, Old o.rank d (Prism.δ i b.val)),
        ∃ y : Y _⦋n+1⦌, P _ b y ∧ (∀ i, Y.δ i y = a.read (old i)) ∧
          ∀ (c : Prism.nonDegenerate (n+2)) (i : Fin (n+3)) (s : Incidence o.rank d b c i),
            ∃ z : Y _⦋n+2⦌, P _ c z ∧ Y.δ i z = y ∧
              ∀ l (h : l ≠ i), Y.δ l z = a.read (s.old l h)) :
    ∃ t, Fits a t := by
  have noVertex (b : Prism.nonDegenerate 0) (h : o.rank _ b = d) : False := by
    apply hd
    apply h.symm.trans
    apply (o.zero 0 b).mpr
    rw [horn_obj_zero 0]
    trivial
  have boundary (n : ℕ) (b : Prism.nonDegenerate (n+1)) (hb : o.rank _ b = d)
      (lb : o.lower _ b) : ∀ i, Old o.rank d (Prism.δ i b.val) := by
    rw [← hb]
    exact o.boundary _ b lb
  let solution := fun n b hb lb => solve n b hb lb (boundary n b hb lb)
  let lower : ∀ n (b : Prism.nonDegenerate n), o.rank n b = d → o.lower n b → Y _⦋n⦌
    | 0, b, h, _ => (noVertex b h).elim
    | n+1, b, h, l => (solution n b h l).choose
  have fill (n : ℕ) (c : Prism.nonDegenerate (n+1)) (hc : o.rank _ c = d) :
      ∃ z : Y _⦋n+1⦌, P _ c z ∧ (∀ lc : o.lower _ c, z = lower _ c hc lc) ∧
        ∀ i, (∃ u : Old o.rank d (Prism.δ i c.val), Y.δ i z = a.read u) ∨
          ∃ (b : Prism.nonDegenerate n) (hb : o.rank _ b = d) (lb : o.lower _ b),
            Prism.δ i c.val = b.val ∧ Y.δ i z = lower _ b hb lb := by
    by_cases lc : o.lower _ c
    · have good := (solution n c hc lc).choose_spec
      exact ⟨_,good.1, fun _ => rfl, fun i => Or.inl ⟨_,good.2.1 i⟩⟩
    · obtain ⟨b,i,hb,lb,s⟩ := o.upper n c (hc.trans_ne hd) lc
      rw [hc] at hb s
      cases n with
      | zero => exact (noVertex b hb).elim
      | succ n =>
        obtain ⟨z,hz,eq,faces⟩ := (solution n b hb lb).choose_spec.2.2 c i s
        refine ⟨z,hz,fun l => (lc l).elim,fun j => ?_⟩
        by_cases e : j = i
        · subst j
          exact Or.inr ⟨b,hb,lb,s.face,eq⟩
        · exact Or.inl ⟨s.old j e,faces j e⟩
  let t : Layer o.rank Y d
    | 0, b, h => (noVertex b h).elim
    | n+1, c, h => (fill n c h).choose
  have atLower (n : ℕ) (b : Prism.nonDegenerate n) (hb : o.rank _ b = d) (lb : o.lower _ b) :
      t n b hb = lower n b hb lb := by
    cases n with
    | zero => exact (noVertex b hb).elim
    | succ n => exact (fill n b hb).choose_spec.2.1 lb
  refine ⟨t,?_,?_⟩
  · rintro (_|n) b h
    · exact (noVertex b h).elim
    · exact (fill n b h).choose_spec.1
  · intro n c i m f hf z e hc hz
    rcases (fill n c hc).choose_spec.2.2 i with ⟨u,h⟩|⟨b,hb,lb,q,h⟩
    · exact h.trans (a.next_old t u m f z e hz)
    · exact h.trans ((atLower n b hb lb).symm.trans (a.next_new t b hb q m f z e hz))

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open SSet Opposite

/-- Read all faces of the common lower cell from the previous stage.
This construction works also when the fan has no upper cells. -/
lemma Stage.readBoundary {X Y : SSet.{v}} {r : Rank X} {P : Test X Y} {d : ℕ}
    (a : Stage r P d) (hr : Decreasing r) {n : ℕ} (x : X _⦋n+1⦌)
    (old : ∀ j, Old r d (X.δ j x)) :
    ∃ B : (∂Δ[n+1] : SSet) ⟶ Y,
      (∀ m (z : (∂Δ[n+1] : SSet) _⦋m⦌),
        ∃ h : Old r d ((∂Δ[n+1].ι ≫ SSet.yonedaEquiv.symm x).app _ z), B.app _ z = a.read h) ∧
      ∀ j, SSet.yonedaEquiv (boundary.ι j ≫ B) = a.read (old j) := by
  let f := ∂Δ[n+1].ι ≫ SSet.yonedaEquiv.symm x
  have h (m : ℕ) (z : (∂Δ[n+1] : SSet.{v}) _⦋m⦌) : Old r d (f.app _ z) := by
    obtain ⟨j,hz⟩ := (mem_boundary_iff_notMem_range z.val).mp z.property
    obtain ⟨p,hp⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (stdSimplex.objEquiv z.val) j
      (fun a b => hz ⟨a,b⟩)
    have e : f.app _ z = X.map p.op (X.δ j x) := by
      change (SSet.yonedaEquiv.symm x).app _ z.val = _
      conv => lhs; arg 2; rw [← stdSimplex.objEquiv.symm_apply_apply z.val]
      rw [yonedaEquiv_symm_app_objEquiv_symm,hp,op_comp,X.map_comp]
      rfl
    rw [e]
    exact (a.read_natural hr (old j) p).choose
  refine ⟨a.restrict hr f h,fun m z => ⟨h m z,rfl⟩,fun j => ?_⟩
  rw [SSet.yonedaEquiv_comp]
  change a.read (h n (SSet.yonedaEquiv (boundary.ι j))) = _
  apply a.read_congr
  rw [← SSet.yonedaEquiv_comp]
  unfold f
  rw [boundary.ι_ι_assoc,stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply]

open Mot Mot.Day Transitions Rows
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : Mot.value G.val 1 ⟶ Mot.value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}
  {r : Rank Prism.{v}} {d : ℕ}

/-- Attach all the final projections with the same missing face. -/
theorem terminalOfHorns (proj : ProjectionHorns.{v}) (hr : Decreasing r)
    (a : Stage r (panelTest j x p k) d) {n : ℕ} (b : Prism.{v}.nonDegenerate (n+2))
    (ht : b.val.1 (Fin.last _) = 2) (old : ∀ i, Old r d (Prism.δ i b.val))
    (fan : Fan r d b) :
    ∃ y : Categories.{v} _⦋n+2⦌, (∀ i, Categories.δ i y = a.read (old i)) ∧
      ∀ (c : Prism.nonDegenerate (n+3)) (i : Fin (n+4)) (s : Incidence r d b c i),
        ∃ z : Categories.{v} _⦋n+3⦌, Categories.δ i z = y ∧
          ∀ l (h : l ≠ i), Categories.δ l z = a.read (s.old l h) := by
  obtain ⟨B,hB,eB⟩ := a.readBoundary hr b.val old
  choose H hH eH using
    fun o => a.hornMap hr (fan.cell o).val (Fin.last _) (fan.incident o).old
  have lastB : ((B.app _ (lastPoint n)).ob 0).val =
      value E.val (b.val.2.obj (Fin.last _)).size := by
    obtain ⟨u,e⟩ := hB 1 (lastPoint n)
    rw [e]
    obtain ⟨s,_,_⟩ := (a.edge u).2.2.2.2 ht ht
    exact s
  have lastH (o) : Monoidal.Realizes
      ((H o).app _ (horn.edge₃ _ (Fin.last _) (Fin.last (n+2)).castSucc
        (Fin.last _) (Fin.le_last _) (by omega)))
      (projection E.val _ o) := by
    obtain ⟨u,e⟩ := hH o 1 (horn.edge₃ _ (Fin.last _) (Fin.last (n+2)).castSucc
      (Fin.last _) (Fin.le_last _) (by omega))
    rw [e]
    have t : (fan.cell o).val.1 (Fin.last (n+2)).castSucc = 2 := by
      have t := (congrArg (fun z => z.1 (Fin.last _)) (fan.incident o).face).trans ht
      change (fan.cell o).val.1 ((Fin.last _).succAbove (Fin.last (n+2))) = 2 at t
      rwa [Fin.succAbove_last] at t
    have h := (a.edge u).2.2.2.2 t (fan.finalTime o)
    change Monoidal.Realizes _ (move E.val (base.map (stdSimplex.objEquiv
      (stdSimplex.edge.{v+1} (n+3) (Fin.last (n+2)).castSucc (Fin.last _)
        (Fin.le_last _))).op (fan.cell o).val.2).hom) at h
    rw [fan.projection] at h
    exact h
  have agree (o) (i : Fin (n+3)) :
      Categories.δ (Fin.last _) (SSet.yonedaEquiv
        (horn.ι (Fin.last _) i.castSucc (Fin.castSucc_lt_last i).ne ≫ H o)) =
      SSet.yonedaEquiv (boundary.ι i ≫ B) := by
    rw [eH, eB]
    obtain ⟨u,e⟩ := a.read_natural hr
      ((fan.incident o).old i.castSucc (Fin.castSucc_lt_last i).ne)
      (SimplexCategory.δ (Fin.last _))
    refine e.symm.trans (a.read_congr ?_)
    have t := ConcreteCategory.congr_hom (Prism.δ_comp_δ (Fin.le_last i)) (fan.cell o).val
    exact t.symm.trans (congrArg (Prism.δ i) (fan.incident o).face)
  obtain ⟨y,hy,hz⟩ := proj n _ E B H lastB lastH agree
  refine ⟨y,fun i => (hy i).trans (eB i),?_⟩
  intro c i s
  obtain ⟨o,rfl,rfl⟩ := fan.exhaustive c i s
  obtain ⟨z,hm,h⟩ := hz o
  exact ⟨z,hm,fun l hl => (h l hl).trans (eH o l hl)⟩

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions Rows Opposite
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : Mot.value G.val 1 ⟶ Mot.value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}
  {r : Rank Prism.{v}} {d n : ℕ}

lemma Stage.onOld (a : Stage r (panelTest j x p k) d) (hr : Decreasing r)
    {c : Prism _⦋n⦌} (h : Old r d c) : OnCell j x p k c (a.read h) := by
  constructor
  · intro m α z eq
    obtain ⟨u,t⟩ := a.read_natural hr h α
    exact t.symm.trans (a.prescribed u z eq)
  · intro α
    obtain ⟨u,t⟩ := a.read_natural hr h α
    rw [← t]
    exact a.edge u

lemma hit {t : Δ[2] _⦋n⦌} (ht : t ∉ Λ[2,0].obj _) (q : Fin 3) (hq : q ≠ 0) :
    ∃ i, t i = q := by
  by_contra h
  exact ht ((mem_horn_iff_notMem_range t 0).mpr ⟨q,hq,h⟩)

lemma finalTwo {t : Δ[2] _⦋n⦌} (ht : t ∉ Λ[2,0].obj _) : t (Fin.last _) = 2 := by
  obtain ⟨i,hi⟩ := hit ht 2 (by decide)
  exact le_antisymm (Fin.le_last _) (hi.symm.trans_le (stdSimplex.monotone_apply t (Fin.le_last i)))

lemma edgeTimes {t : Δ[2] _⦋1⦌} (ht : t ∉ Λ[2,0].obj _) : t 0 = 1 ∧ t 1 = 2 := by
  have e : t 1 = 2 := finalTwo ht
  obtain ⟨i,hi⟩ := hit ht 1 (by decide)
  refine ⟨?_,e⟩
  fin_cases i
  · exact hi
  · exact ((by decide : (1 : Fin 3) ≠ 2) (hi.symm.trans e)).elim

lemma survivesOfFace {c : Prism.{v} _⦋n+1⦌} {b : Prism.{v} _⦋n⦌} {i : Fin (n+2)}
    (hb : b.1 ∉ Λ[2,0].obj _) (e : Prism.δ i c = b) : Survives c i := by
  subst b
  intro q hq
  obtain ⟨l,hl⟩ := hit hb q hq
  exact ⟨i.succAbove l,Fin.succAbove_ne _ _,hl⟩

/-- A restriction lying in the time horn must miss a vertex. Hence it
is already controlled by one face, regardless of its dimension. -/
lemma hornOfFaces {c : Prism.{v} _⦋n+1⦌} {y : Categories.{v} _⦋n+1⦌}
    (ht : c.1 ∉ Λ[2,0].obj _)
    (faces : ∀ i, OnCell j x p k (Prism.δ i c) (Categories.δ i y))
    (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n+1⦌) (z : ((Λ[2,0] : SSet) ⊗ base.{v} : SSet) _⦋m⦌)
    (e : (Λ[2,0].ι ▷ base).app _ z = Prism.map α.op c) :
    Categories.map α.op y = k.app _ z := by
  obtain ⟨q,hq,miss⟩ := (mem_horn_iff_notMem_range z.1.val 0).mp z.1.property
  obtain ⟨i,hi⟩ := hit ht q hq
  obtain ⟨g,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' α i (by
    intro a ha
    apply miss
    refine ⟨a,?_⟩
    have u := congrArg (fun w => w.1 a) e
    change z.1.val a = c.1 (α.toOrderHom a) at u
    rwa [ha,hi] at u)
  rw [op_comp,Prism.map_comp,ConcreteCategory.comp_apply] at e
  rw [op_comp,Categories.map_comp,ConcreteCategory.comp_apply]
  exact (faces i).1 m g z e

lemma panelOfFaces {c : Prism.{v}.nonDegenerate (n+2)} {y : Categories.{v} _⦋n+2⦌}
    (ht : c.val.1 ∉ Λ[2,0].obj _)
    (faces : ∀ i, OnCell j x p k (Prism.δ i c.val) (Categories.δ i y)) :
    panelTest j x p k _ c y := by
  refine ⟨hornOfFaces ht faces,fun α => ?_⟩
  have ns : ¬ Function.Surjective α.toOrderHom := by
    intro h
    have : Epi α := SimplexCategory.epi_iff_surjective.mpr h
    have le := SimplexCategory.le_of_epi α
    omega
  obtain ⟨i,g,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α ns
  rw [op_comp,Prism.map_comp,Categories.map_comp,ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  exact (faces i).2 g

lemma edgeOfFaces {c : Prism.{v}.nonDegenerate 1} {y : Categories.{v} _⦋1⦌}
    (ht : c.val.1 ∉ Λ[2,0].obj _) (lab : diagramRule j x p c.val y)
    (faces : ∀ i, OnCell j x p k (Prism.δ i c.val) (Categories.δ i y)) :
    panelTest j x p k _ c y := by
  refine ⟨hornOfFaces ht faces,fun α => ?_⟩
  by_cases h : Function.Surjective α.toOrderHom
  · have : Epi α := SimplexCategory.epi_iff_surjective.mpr h
    rw [SimplexCategory.eq_id_of_epi α]
    simp only [op_id,Prism.map_id,Categories.map_id,ConcreteCategory.id_apply]
    exact lab
  obtain ⟨i,g,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α h
  rw [op_comp,Prism.map_comp,Categories.map_comp,ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  exact (faces i).2 g

lemma Stage.upperTest (a : Stage r (panelTest j x p k) d) (hr : Decreasing r)
    {b : Prism.nonDegenerate (n+1)} {c : Prism.nonDegenerate (n+2)} {i : Fin (n+3)}
    {y : Categories.{v} _⦋n+1⦌} {z : Categories.{v} _⦋n+2⦌}
    (s : Incidence r d b c i) (ht : c.val.1 ∉ Λ[2,0].obj _)
    (hy : panelTest j x p k _ b y) (e : Categories.δ i z = y)
    (eq : ∀ l (h : l ≠ i), Categories.δ l z = a.read (s.old l h)) :
    panelTest j x p k _ c z := by
  apply panelOfFaces ht
  intro l
  by_cases h : l = i
  · subst l
    rw [s.face,e]
    exact hy
  rw [eq l h]
  exact a.onOld hr _

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions Rows
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : value G.val 1 ⟶ value E.val 1}
  {f : value F.val 1 ⟶ value G.val 1}

/-- A comparison of the composite with the long edge gives a triangle
with all three prescribed edge representatives. -/
private lemma triangleOfRealizations {A B C : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (y : Fin 3 → Categories.{v} _⦋1⦌)
    {a : A ⟶ B} {b : B ⟶ C} {d : A ⟶ C}
    (ha : Monoidal.Realizes (y 2) a) (hb : Monoidal.Realizes (y 0) b)
    (hd : Monoidal.Realizes (y 1) d) (e : NaturallyEquivalent d (a ≫ b)) :
    ∃ z : Categories.{v} _⦋2⦌, ∀ i, Categories.δ i z = y i := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨t⟩ := MotMappingCore.Pointwise.triangle _ _ _
    (MotCategories.Arrows.edge_comp (A := ⟨A,inferInstance⟩) (B := ⟨B,inferInstance⟩)
      (D := ⟨C,inferInstance⟩) a b e)
  refine ⟨t.simplex,fun i => ?_⟩
  fin_cases i
  · exact t.d₀.trans (realizedArrow _ _ hb).symm
  · exact t.d₁.trans (realizedArrow _ _ hd).symm
  · exact t.d₂.trans (realizedArrow _ _ ha).symm

private lemma timeOfTriangle (t : Δ[2] _⦋2⦌) (ht : t ∉ Λ[2,0].obj _) :
    (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 2) ∨
    (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 2) ∨ (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 2) := by
  have h₀ : t 0 ≤ t 1 := stdSimplex.monotone_apply t (by decide : (0 : Fin 3) ≤ 1)
  have h₁ : t 1 ≤ t 2 := stdSimplex.monotone_apply t (by decide : (1 : Fin 3) ≤ 2)
  have three (a : Fin 3) (ha : a ≠ 0) : t 0 = a ∨ t 1 = a ∨ t 2 = a := by
    obtain ⟨i,rfl⟩ := hit ht a ha
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have cases : ∀ a b c : Fin 3, a ≤ b → b ≤ c →
      (a = 1 ∨ b = 1 ∨ c = 1) → (a = 2 ∨ b = 2 ∨ c = 2) →
      (a = 0 ∧ b = 1 ∧ c = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 2) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact cases _ _ _ h₀ h₁ (three 1 (by decide)) (three 2 (by decide))

/-- In dimension two a cell outside the given horn has time sequence
012, 112 or 122. The three comparisons in the extension model supply
its faces, including arbitrary composites of pointed arity maps. -/
lemma triangleRule (w : Unary.Models.{u,v} j f x p) (c : Prism.{v} _⦋2⦌)
    (y : Fin 3 → Categories.{v} _⦋1⦌)
    (lab : ∀ i, diagramRule j x p (Prism.δ i c) (y i)) (ht : c.1 ∉ Λ[2,0].obj _) :
    ∃ z : Categories.{v} _⦋2⦌, ∀ i, Categories.δ i z = y i := by
  let φ := c.2.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))
  let ψ := c.2.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  have a : Label j x p (c.1 0) (c.1 1) φ (y 2) := lab 2
  have b : Label j x p (c.1 1) (c.1 2) ψ (y 0) := lab 0
  have d : Label j x p (c.1 0) (c.1 2) (fun i => (φ i).bind ψ) (y 1) := by
    have he : c.2.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = (fun i => (φ i).bind ψ) :=
      c.2.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    rw [← he]
    exact lab 1
  have := valueQuasi F (c.2.obj 0).size
  have := valueQuasi G (c.2.obj 0).size
  have := valueQuasi G (c.2.obj 1).size
  have := valueQuasi E (c.2.obj 1).size
  have := valueQuasi E (c.2.obj 2).size
  obtain ⟨hG,hE,hx⟩ := w.2.2.2.2.2.1 φ ψ
  rcases timeOfTriangle c.1 ht with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩
  · obtain ⟨r,hr⟩ := diagonalExists (F := F) (G := G) j φ
    obtain ⟨s,hs⟩ := diagonalExists (F := F) (G := E) x (fun i => (φ i).bind ψ)
    have hr' : Monoidal.Realizes (y 2) r := by rw [a.1 h₀ h₁]; exact hr
    have hs' : Monoidal.Realizes (y 1) s := by rw [d.2.1 h₀ h₂]; exact hs
    exact triangleOfRealizations y hr' (b.2.2.2.1 h₁ h₂) hs' (hx r s hr hs)
  · exact triangleOfRealizations y (a.2.2.1 h₀ h₁) (b.2.2.2.1 h₁ h₂) (d.2.2.2.1 h₀ h₂) hG
  · exact triangleOfRealizations y (a.2.2.2.1 h₀ h₁) (b.2.2.2.2 h₁ h₂) (d.2.2.2.1 h₀ h₂) hE
end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions Rows Opposite
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : Mot.value G.val 1 ⟶ Mot.value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}
  {r : Rank Prism.{v}} {d n : ℕ}

private lemma underlyingInjective : Function.Injective (@underlying.{v}) := by
  intro X Y h
  have e : X.ob 0 = Y.ob 0 := Subtype.ext h
  exact (MotCategories.Panels.vertex X).trans
    ((congrArg (fun A => MotCategories.Panels.pt true A ⦋0⦌) e).trans
      (MotCategories.Panels.vertex Y).symm)

/-- The labels of the two old constant edges determine the endpoints
of the new transition, including when one of the arities is zero. -/
lemma Stage.edgeBoundary (a : Stage r (panelTest j x p k) d) (hr : Decreasing r)
    (b : Prism.nonDegenerate 1) (ht : b.val.1 ∉ Λ[2,0].obj _)
    (old : ∀ i, Old r d (Prism.δ i b.val)) (y : Categories.{v} _⦋1⦌)
    (model : Monoidal.Realizes y (Unary.extensionModel (G := G) E p b.val.2.hom)) :
    panelTest j x p k _ b y ∧ ∀ i, Categories.δ i y = a.read (old i) := by
  obtain ⟨h₁,h₂⟩ := edgeTimes ht
  have lab : diagramRule j x p b.val y := by
    unfold diagramRule
    rw [h₁,h₂]
    exact ⟨by simp,by simp,by simp,fun _ _ => model,by simp⟩
  obtain ⟨left,right,_⟩ := model
  have face (i : Fin 2) : Categories.δ i y = a.read (old i) := by
    apply underlyingInjective
    fin_cases i
    · obtain ⟨u,e⟩ := a.read_natural hr (old 0) (SimplexCategory.σ 0)
      have t := (a.edge u).2.2.2.2 h₂ h₂
      rw [e] at t
      obtain ⟨v,_,_⟩ := t
      exact right.trans v.symm
    · obtain ⟨u,e⟩ := a.read_natural hr (old 1) (SimplexCategory.σ 0)
      have t := (a.edge u).2.2.1 h₁ h₁
      rw [e] at t
      obtain ⟨v,_,_⟩ := t
      exact left.trans v.symm
  refine ⟨edgeOfFaces ht lab (fun i => ?_),face⟩
  rw [face i]
  exact a.onOld hr _

/-- Every other face of a triangle is already read from the stage.
The same transition is used on the shared edge of all triangles. -/
lemma Stage.triangleSides (a : Stage r (panelTest j x p k) d)
    {b : Prism.nonDegenerate 1} (y : Categories.{v} _⦋1⦌)
    (hy : panelTest j x p k _ b y)
    (c : Prism.nonDegenerate 2) (i : Fin 3) (s : Incidence r d b c i) :
    ∃ t : Fin 3 → Categories.{v} _⦋1⦌, (∀ l, diagramRule j x p (Prism.δ l c.val) (t l)) ∧
      t i = y ∧ ∀ l (h : l ≠ i), t l = a.read (s.old l h) := by
  let t := fun l => if h : l = i then y else a.read (s.old l h)
  refine ⟨t,fun l => ?_,dite_eq_left rfl,fun l h => dite_eq_right h⟩
  by_cases h : l = i
  · subst l
    rw [show t i = y from dite_eq_left rfl,s.face]
    have lab := hy.2 (𝟙 _)
    simp only [op_id,Prism.map_id,Categories.map_id,ConcreteCategory.id_apply] at lab
    exact lab
  · rw [show t l = _ from dite_eq_right h]
    exact a.edge _

/-- One lower simplex with all of its incident upper simplices.
The filler of the lower simplex is chosen only once. -/
def Solved (a : Stage r (panelTest j x p k) d) (b : Prism.nonDegenerate (n+1))
    (old : ∀ i, Old r d (Prism.δ i b.val)) : Prop :=
  ∃ y : Categories.{v} _⦋n+1⦌, panelTest j x p k _ b y ∧
    (∀ i, Categories.δ i y = a.read (old i)) ∧
    ∀ (c : Prism.nonDegenerate (n+2)) (i : Fin (n+3)) (s : Incidence r d b c i),
      ∃ z : Categories.{v} _⦋n+2⦌, panelTest j x p k _ c z ∧ Categories.δ i z = y ∧
        ∀ l (h : l ≠ i), Categories.δ l z = a.read (s.old l h)

/-- For a single horn the missing face of the filler supplies the
lower value, and the simplicial identities fix its entire boundary. -/
lemma Stage.single (a : Stage r (panelTest j x p k) d) (hr : Decreasing r)
    (b : Prism.nonDegenerate (n+2)) (ht : b.val.1 ∉ Λ[2,0].obj _)
    (old : ∀ i, Old r d (Prism.δ i b.val))
    (c : Prism.nonDegenerate (n+3)) (i : Fin (n+4)) (s : Incidence r d b c i)
    (unique : ∀ c' i', Incidence r d b c' i' → c' = c ∧ i' = i)
    (fill : Walk.LabelFill (diagramRule j x p) (n+2) i c.val) :
    Solved a b old := by
  obtain ⟨z,hz,e⟩ := a.attach hr c i (survivesOfFace ht s.face) s.old fill
  refine ⟨_,panelFace s.face hz,fun l => ?_,?_⟩
  · obtain ⟨u,eq⟩ := a.missing hr i s.old e l
    exact eq.trans (a.read_congr (congrArg (Prism.δ l) s.face))
  · intro c' i' s'
    obtain ⟨rfl,rfl⟩ := unique c' i' s'
    exact ⟨z,hz,rfl,e⟩

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions Rows
variable {F G E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)}
  {x : Vertex (strong F E)} {p : Mot.value G.val 1 ⟶ Mot.value E.val 1}
  {k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{v}}
  {f : Mot.value F.val 1 ⟶ Mot.value G.val 1}
  {r : Rank Prism.{v}} {d n : ℕ}

lemma outsideOfFace {c : Prism.{v} _⦋n+1⦌} {b : Prism.{v} _⦋n⦌} {i : Fin (n+2)}
    (hb : b.1 ∉ Λ[2,0].obj _) (e : Prism.δ i c = b) : c.1 ∉ Λ[2,0].obj _ := by
  subst b
  exact fun h => hb (Λ[2,0].map (SimplexCategory.δ i).op h)

/-- In dimension one the transition model prescribes the shared edge,
while each upper triangle is filled relative to all three edges. -/
lemma Stage.transitions (a : Stage r (panelTest j x p k) d) (hr : Decreasing r)
    (w : Unary.Models.{u,v} j f x p)
    (b : Prism.nonDegenerate 1) (ht : b.val.1 ∉ Λ[2,0].obj _)
    (old : ∀ i, Old r d (Prism.δ i b.val)) :
    Solved a b old := by
  obtain ⟨q,_,_,model⟩ := Rows.comparison w b.val.2.hom
  let y := Categories.δ 0 q
  obtain ⟨hy,faces⟩ := a.edgeBoundary hr b ht old y model
  refine ⟨y,hy,faces,?_⟩
  intro c i s
  have hc := outsideOfFace ht s.face
  obtain ⟨t,lab,ti,tl⟩ := a.triangleSides y hy c i s
  obtain ⟨z,hz⟩ := triangleRule w c.val t lab hc
  have e := (hz i).trans ti
  have rest := fun l h => (hz l).trans (tl l h)
  exact ⟨z,a.upperTest hr s hc hy e rest,e,rest⟩

/-- All projection horns share a lower boundary. In particular, the
label test on the lower filler must work with no output projections. -/
lemma Stage.projections (a : Stage r (panelTest j x p k) d) (hr : Decreasing r)
    (b : Prism.nonDegenerate (n+2)) (ht : b.val.1 ∉ Λ[2,0].obj _)
    (old : ∀ i, Old r d (Prism.δ i b.val)) (fan : Fan r d b)
    (proj : ProjectionHorns.{v}) : Solved a b old := by
  obtain ⟨y,faces,upper⟩ := terminalOfHorns proj hr a b (finalTwo ht) old fan
  have hy : panelTest j x p k _ b y := by
    apply panelOfFaces ht
    intro i
    rw [faces i]
    exact a.onOld hr _
  refine ⟨y,hy,faces,?_⟩
  intro c i s
  obtain ⟨z,e,hz⟩ := upper c i s
  exact ⟨z,a.upperTest hr s (outsideOfFace ht s.face) hy e hz,e,hz⟩

/-- From a graded prism order, solve each positive layer by its lower
simplices. Only the simplices of degree one need new labels. -/
theorem reduction (o : PrismOrder.{v}) (proj : ProjectionHorns.{v})
    (hk : Walk.Labels (diagramRule j x p) (Λ[2,0].ι ▷ base) k)
    (w : Unary.Models.{u,v} j f x p)
    (hj : component (F := F) (G := G) j f)
    (he : Presentable.{v,u} (value E.val 1))
    (hy : ∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ m, CategoricalEquivalence (Operations.restriction.{u,v} f D m)) :
    ∃ h : Prism ⟶ Categories.{v}, (Λ[2,0].ι ▷ base) ≫ h = k ∧
      Walk.Labels (diagramRule j x p) (𝟙 _) h := by
  apply ofLayers o.decreasing
  intro d a
  by_cases hd : d = 0
  · subst d
    exact initial o.decreasing (fun n b => (o.zero n b).mp) hk a
  apply positiveLayer o hd a
  intro n b hb lb old
  have hp := hb.trans_ne hd
  have ht := mt (o.zero _ b).mpr hp
  cases n with
  | zero => exact a.transitions o.decreasing w b ht old
  | succ n =>
    have shape := o.shape n b hp lb
    rw [hb] at shape
    rcases shape with ⟨⟨fan⟩⟩|⟨c,i,s,unique,kind⟩
    · exact a.projections o.decreasing b ht old fan proj
    · apply a.single o.decreasing b ht old c i s unique
      rcases kind with ⟨hi,hl⟩ | ⟨rfl,t₀,t₁,t₂,vert,last,total⟩
      · exact inner (by omega) i hi hl c.val
      · exact activePair w hj he hy (by omega) c.val t₀ t₁ t₂ vert last total

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot Mot.Day SSet Transitions

/-- A single global extension supplies the required relative choices
by taking the projection to be the identity on the arity nerve. -/
theorem ofOrderAndProducts
    (order : Expected.prismOrder.{max (u+1) v})
    (products : ProjectionHorns.{max (u+1) v}) :
    Restriction.Expected.panelInvariant.{u,v} := by
  intro X _ _ F e _ y _ _ _ G q j f _ hj _ _ _ _ hy E he _ x p w k h₂ h₁
  obtain ⟨o⟩ := order
  have hk := PanelStages.hornLabels p h₂ h₁
  obtain ⟨H,eH,labels⟩ := reduction o products hk w hj he hy
  exact choicesOfGlobal eH labels

end GeoVolumeTwo.MotDay.Restriction.Graded

namespace GeoVolumeTwo.MotDay.Restriction

/-- Extend the prescribed horn with its unary model and lift every
relative boundary over a nondegenerate arity simplex. -/
theorem panelInvariant : Expected.panelInvariant.{u,v} :=
  Graded.ofOrderAndProducts.{u,v} Graded.prismOrder.{max (u+1) v}
    Graded.projectionHorns.{max (u+1) v}

end GeoVolumeTwo.MotDay.Restriction
