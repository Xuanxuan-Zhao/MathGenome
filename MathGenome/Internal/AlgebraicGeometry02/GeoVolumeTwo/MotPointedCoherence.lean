import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedCoherence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockBinary
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockRegrouping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockRetractions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedGeneration
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedSmash

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockRegrouping
/-!
# Symmetric monoidal coherence for pointed motivic spaces

The diagram on finite pointed sets reindexes systems of operations by
precomposition. Its Segal equivalences come from lifting families of
inputs, first to elementary products and then to all block operations.
The quotient comparison takes place in the category of functors on
pairs, so it identifies the fold with the specified smash functor.

The binary quotient calculation is supplied by Blocks.binary. The
conditional theorem takes stability of the calculated diagrams under
regrouping as its sole premise.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Strict

/-! ## From a strict arity action to the coherent nerve

The functor on each flag uses the composite between its endpoints. The
parameter is constant, so every edge in that parameter is invertible. -/
open SSet.HomotopyCategory
variable {X Y : SSet.{u}}

lemma coreConst (m : SimplexCategory) (f : X ⟶ Y) :
    CoreFamily (snd (SSet.stdSimplex.obj m) X ≫ f) := by
  intro a x
  change IsIso (homMk (SSet.Edge.mk' (f.app _ (X.σ 0 x))))
  change IsIso (homMk (SSet.Edge.mk' (f.app _ (X.map (SimplexCategory.σ 0).op x))))
  rw [NatTrans.naturality_apply]
  apply (GeoVolumeTwo.MotMappingCore.Pointwise.good_iff (SSet.Edge.id (f.app _ x))).mpr
  rw [homMk_id]
  infer_instance

abbrev Diagram := PointedArity.{u+1} ⥤ SSet.{u}
variable (D : Diagram.{u}) (q : ∀ a, (D.obj a).Quasicategory)
include q in
def simplex {n : SimplexCategory} (d : ComposableArrows PointedArity.{u+1} n.len) :
    CoherentSimplex SSet.Quasicategory.{u} true n where
  ob i := ⟨D.obj (d.obj i), q _⟩
  act i j m s h := snd _ _ ≫ D.map (d.map (homOfLE (leOf h)))
  inv _ _ _ _ _ _ := coreConst _ _
  natural _ _ _ _ _ _ _ _ := by ext; rfl
  unit i m s h _ x := by
    change (D.map (d.map (𝟙 i))).app _ x = x
    rw [d.map_id, D.map_id]
    rfl
  comp i j k m s t r h g b _ x := by
    have e : homOfLE (leOf b) = homOfLE (leOf h) ≫ homOfLE (leOf g) :=
      Subsingleton.elim _ _
    change (D.map (d.map (homOfLE (leOf b)))).app _ x = _
    rw [e, d.map_comp, D.map_comp]
    rfl

def diagram : MonoidalDiagram.{u} where
  app n := ↾fun d => simplex D q (n := n.unop) d
  naturality := by
    intro n m a
    ext d
    apply CoherentSimplex.ext_act rfl
    apply heq_of_eq
    funext i j l s h
    rfl

lemma proj (n : ℕ) (i : Fin n) :
    projection (diagram D q) n i = D.map (inert n i) := by
  ext x
  rfl

def fold : (⟨2⟩ : PointedArity.{u+2}) ⟶ (⟨1⟩ : PointedArity.{u+2}) := fun _ => some 0

lemma fold_eq (E : Diagram.{u+1}) (h : ∀ a, (E.obj a).Quasicategory) :
    foldMap (diagram E h) = E.map fold := by
  ext x
  rfl

def coordinate (X : SSet.{u}) (n : ℕ) (i : Fin n) : Mot.power X n ⟶ X where
  app _ := ↾fun x => x i
  naturality _ _ _ := rfl

def tuple {n : ℕ} (f : Fin n → (X ⟶ Y)) : X ⟶ Mot.power Y n where
  app m := ↾fun x i => (f i).app m x
  naturality _ _ a := by
    ext x
    funext i
    exact NatTrans.naturality_apply (f i) a x

lemma power_ext {n : ℕ} {f g : Y ⟶ Mot.power X n}
    (e : ∀ i, f ≫ coordinate X n i = g ≫ coordinate X n i) : f = g := by
  ext m x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e i) _) x

def powerMap (f : X ⟶ Y) (n : ℕ) : Mot.power X n ⟶ Mot.power Y n :=
  tuple fun i => coordinate X n i ≫ f

lemma powerTrivial (f : X ⟶ Y) (hf : Kan.Trivial f) (n : ℕ) :
    Kan.Trivial (powerMap f n) := by
  intro A B i hi
  have : HasLiftingProperty i f := hf i hi
  refine ⟨fun {a b} w => ?_⟩
  have sq (j : Fin n) : CommSq (a ≫ coordinate X n j) i f (b ≫ coordinate Y n j) :=
    ⟨congrArg (· ≫ coordinate Y n j) w.w⟩
  refine ⟨⟨tuple (fun j => (sq j).lift), power_ext fun j => ?_, power_ext fun j => ?_⟩⟩
  · exact (sq j).fac_left
  · exact (sq j).fac_right

lemma powerQuasi [X.Quasicategory] (n : ℕ) : (Mot.power X n).Quasicategory where
  hornFilling' _ _ a l r := by
    choose d hd using fun j => SSet.Quasicategory.hornFilling l r (a ≫ coordinate X n j)
    exact ⟨tuple d, power_ext fun j => hd j⟩

lemma quasiOfTrivial [Y.Quasicategory] {p : X ⟶ Y} (hp : Kan.Trivial p) :
    X.Quasicategory where
  hornFilling' n i a l r := by
    obtain ⟨b,h⟩ := SSet.Quasicategory.hornFilling l r (a ≫ p)
    have : HasLiftingProperty Λ[n+2,i].ι p :=
      hp _ (MorphismProperty.monomorphisms.infer_property _)
    let sq : CommSq a Λ[n+2,i].ι p b := ⟨h⟩
    exact ⟨sq.lift, sq.fac_left.symm⟩

def slots (e : D.obj ⟨1⟩ ⟶ X) (n : ℕ) : D.obj ⟨n⟩ ⟶ Mot.power X n :=
  tuple fun i => D.map (inert n i) ≫ e

lemma slots_eq (e : D.obj ⟨1⟩ ⟶ X) (n : ℕ) :
    segalMap (diagram D q) n ≫ powerMap e n = slots D e n := by
  apply power_ext
  intro i
  change projection (diagram D q) n i ≫ e = D.map (inert n i) ≫ e
  rw [proj]
  rfl

lemma oneTrivial (e : D.obj ⟨1⟩ ⟶ X) (h : Kan.Trivial (slots D e 1)) :
    Kan.Trivial e := by
  have id_eq (j : Fin 1) : inert.{u+1} 1 j = 𝟙 _ := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    rfl
  have eq : slots D e 1 = tuple fun _ : Fin 1 => e := by
    simp [slots, id_eq]
  rw [eq] at h
  intro A B i hi
  have := h i hi
  refine ⟨fun {a b} w => ?_⟩
  let sq : CommSq a i (tuple fun _ : Fin 1 => e) (tuple fun _ : Fin 1 => b) :=
    ⟨power_ext fun _ => w.w⟩
  exact ⟨⟨sq.lift, sq.fac_left, congrArg (· ≫ coordinate X 1 0) sq.fac_right⟩⟩

open GeoVolumeTwo.MotYonedaFree

lemma cancelTrivial {Z : SSet.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (hp : Kan.Trivial p) (h : Kan.Trivial (f ≫ p)) : CategoricalEquivalence f := by
  have : HasLiftingProperty (Limits.initial.to Z) (f ≫ p) :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to X) (Limits.initial.to Z) (f ≫ p) (𝟙 Z) :=
    ⟨by simp⟩
  refine ⟨p ≫ sq.lift, equivalentOver _ h _ _ ?_, equivalentOver _ hp _ _ ?_⟩
  · rw [Category.assoc, Category.assoc, sq.fac_right, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, sq.fac_right, Category.comp_id, Category.id_comp]

lemma segal (e : D.obj ⟨1⟩ ⟶ X) (h : ∀ n, Kan.Trivial (slots D e n)) (n : ℕ) :
    CategoricalEquivalence (segalMap (diagram D q) n) := by
  apply cancelTrivial _ (powerMap e n) (powerTrivial e (oneTrivial D e (h 1)) n)
  erw [slots_eq D q e n]
  exact h n

/-- A rectified model can carry arbitrary auxiliary choices in the fibers of
evaluation at the individual inputs. Their simultaneous lifting property
suffices for every Segal comparison, including the nullary one. -/
theorem monoidal {C : SSet.{u+1}} [C.Quasicategory] {sm : C ⊗ C ⟶ C}
    (E : Diagram.{u+1}) (e : E.obj ⟨1⟩ ⟶ C) (h : ∀ n, Kan.Trivial (slots E e n))
    (binary : NaturallyEquivalent (E.map fold ≫ e)
      (lift (E.map (inert 2 0) ≫ e) (E.map (inert 2 1) ≫ e) ≫ sm)) :
    Monoidal sm := by
  have qu : ∀ a, (E.obj a).Quasicategory := by
    rintro ⟨n⟩
    have := powerQuasi (X := C) n
    exact quasiOfTrivial (h n)
  refine ⟨⟨diagram E qu, segal E qu e h⟩, e,
    categoricalOfTrivial _ (oneTrivial E e (h 1)), ?_⟩
  change NaturallyEquivalent (foldMap (diagram E qu) ≫ e)
    (lift (projection (diagram E qu) 2 0 ≫ e) (projection (diagram E qu) 2 1 ≫ e) ≫ sm)
  rw [fold_eq, proj, proj]
  exact binary

def pair (e : D.obj ⟨1⟩ ⟶ X) : D.obj ⟨2⟩ ⟶ X ⊗ X :=
  lift (D.map (inert 2 0) ≫ e) (D.map (inert 2 1) ≫ e)

def toTwo (X : SSet.{u}) : X ⊗ X ⟶ Mot.power X 2 :=
  tuple ![fst X X, snd X X]

lemma pair_two (e : D.obj ⟨1⟩ ⟶ X) : pair D e ≫ toTwo X = slots D e 2 := by
  apply power_ext
  intro i
  fin_cases i <;> rfl

lemma pairTrivial (e : D.obj ⟨1⟩ ⟶ X) (h : Kan.Trivial (slots D e 2)) :
    Kan.Trivial (pair D e) := by
  intro A B i hi
  have := h i hi
  refine ⟨fun {a b} w => ?_⟩
  let sq : CommSq a i (slots D e 2) (b ≫ toTwo X) := by
    constructor
    rw [← pair_two, ← Category.assoc, w.w, Category.assoc]
  refine ⟨⟨sq.lift,sq.fac_left,?_⟩⟩
  have r : (sq.lift ≫ pair D e) ≫ toTwo X = b ≫ toTwo X := by
    rw [Category.assoc,pair_two]
    exact sq.fac_right
  exact CartesianMonoidalCategory.hom_ext _ _
    (congrArg (· ≫ coordinate X 2 0) r) (congrArg (· ≫ coordinate X 2 1) r)

/-- It suffices to identify the binary operation after choosing one
functorial system of witnesses over the two independent arguments. -/
lemma compareSection {A B C : SSet.{u}} (p : A ⟶ B) (h : Kan.Trivial p)
    (s : B ⟶ A) (hs : s ≫ p = 𝟙 B) (f : A ⟶ C) (g : B ⟶ C)
    (e : NaturallyEquivalent (s ≫ f) g) : NaturallyEquivalent f (p ≫ g) := by
  have a : NaturallyEquivalent (𝟙 A) (p ≫ s) :=
    equivalentOver p h _ _ (by rw [Category.id_comp,Category.assoc,hs,Category.comp_id])
  have b := whisker a (𝟙 A) f
  have c := whisker e p (𝟙 C)
  simp only [Category.id_comp,Category.comp_id,Category.assoc] at b c
  exact ⟨b.some ≪≫ c.some⟩

theorem monoidalOfSection {C : SSet.{u+1}} [C.Quasicategory] {sm : C ⊗ C ⟶ C}
    (E : Diagram.{u+1}) (e : E.obj ⟨1⟩ ⟶ C) (h : ∀ n, Kan.Trivial (slots E e n))
    (binary : ∃ s : C ⊗ C ⟶ E.obj ⟨2⟩, s ≫ pair E e = 𝟙 _ ∧
      NaturallyEquivalent (s ≫ E.map fold ≫ e) sm) : Monoidal sm := by
  obtain ⟨s,hs,b⟩ := binary
  exact monoidal E e h (compareSection _ (pairTrivial E e (h 2)) s hs _ _ b)

/-- A section on pairs exists automatically. One can therefore verify the
quotient property on a variable family with precisely the two prescribed
inputs, without building a functorial system of choices separately. -/
theorem monoidalOfSmash {C : SSet.{u+1}} [C.Quasicategory]
    {sm : C ⊗ C ⟶ C} (hs : Smash sm)
    (E : Diagram.{u+1}) (e : E.obj ⟨1⟩ ⟶ C) (h : ∀ n, Kan.Trivial (slots E e n))
    (binary : ∀ s : C ⊗ C ⟶ E.obj ⟨2⟩, s ≫ pair E e = 𝟙 _ →
      Smash (s ≫ E.map fold ≫ e)) : Monoidal sm := by
  have : HasLiftingProperty (Limits.initial.to (C ⊗ C)) (pair E e) :=
    pairTrivial E e (h 2) _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to _) (Limits.initial.to _) (pair E e) (𝟙 _) :=
    ⟨by simp⟩
  exact monoidalOfSection E e h ⟨sq.lift,sq.fac_right,
    GeoVolumeTwo.MotPointedSmash.Binary.smashUnique (binary _ sq.fac_right) hs⟩

end GeoVolumeTwo.Mot.Based.Strict

namespace GeoVolumeTwo.Mot.Based.Blocks

variable {m n : PointedArity.{u+1}}

lemma reindex_nil (a : m ⟶ n) : (reindex a).obj (nil n) = nil m := by
  apply congrArg (Listing.mk 0)
  funext i
  change (a i).bind (fun _ => none) = none
  cases a i <;> rfl

lemma reindex_zero (a : m ⟶ n) (X Y : Listing n) :
    (reindex a).map (zero X Y) = zero ((reindex a).obj X) ((reindex a).obj Y) := rfl

lemma base_change (a : m ⟶ n) (b : n ⟶ (⟨1⟩ : PointedArity.{u+1})) :
    base b ≫ shape.map a.op = base (a ≫ b) := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (base b ≫ nerveMap (reindex a)) = _
  erw [SSet.yonedaEquiv_comp,base,base,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    nerve.edgeMk_edge,nerveMap_app_mk₁,reindex_zero,reindex_nil]
  rfl

lemma distinct (n : ℕ) : Function.Injective (fun i : Fin n =>
    (nerveEquiv.symm (single (inert.{u+1} n i)) : Vertex (shape.{u}.obj (op ⟨n⟩)))) := by
  intro i j h
  have e := congrArg (fun t : Vertex (nerve (Listing (⟨n⟩ : PointedArity.{u+1}))) =>
    (nerveEquiv t).route i |>.isSome) h
  change (if i = i then some (0 : Fin 1) else none).isSome =
    (if i = j then some (0 : Fin 1) else none).isSome at e
  by_contra d
  simp [d] at e

open MonoidalClosed MappingCore GeoVolumeTwo.MotMappingCore Pointwise
open MappingUniversal GeoVolumeTwo.MotYonedaFree
variable {C : SSet.{u}} (y : Vertex C)

lemma origin_change (a : m ⟶ n) :
    (shape.map a.op).app _ (origin n) = origin m := by
  apply nerveEquiv.injective
  exact reindex_nil a

lemma base_src (a : n ⟶ (⟨1⟩ : PointedArity.{u+1})) :
    (base a).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = origin n := by
  have h : SSet.stdSimplex.δ 1 ≫ base a = SSet.const (origin n) := by
    erw [base,SSet.stdSimplex.δ_comp_yonedaEquiv_symm,(nerve.edgeMk _).src_eq,
      SSet.yonedaEquiv_symm_zero]
    rfl
  rw [SSet.stdSimplex.δ_one_eq_const,SSet.const_comp] at h
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  rwa [constVertex,constVertex] at k

/-- Unpointed diagrams with the empty list fixed to y, on every simplex.
The zero maps from the empty list give the sections of the outputs. -/
abbrev Systems (n : PointedArity.{u+1}) :=
  fiberProduct (evaluate C (origin n)) (SSet.const (X := 𝟙_ SSet) y)
abbrev underlying (n : PointedArity.{u+1}) : Systems y n ⟶ Mapping (shape.obj (op n)) C :=
  first _ _

lemma fixed (n : PointedArity.{u+1}) :
    underlying y n ≫ evaluate C (origin n) = SSet.const y := by
  ext k x
  exact x.property

lemma systems_ext {A : SSet.{u}} {f g : A ⟶ Systems y n}
    (h : f ≫ underlying y n = g ≫ underlying y n) : f = g :=
  over_ext h (SemiCartesianMonoidalCategory.toUnit_unique _ _)

def pull (a : m ⟶ n) : Systems y m ⟶ Systems y n :=
  pairOver (underlying y m ≫ (pre (shape.map a.op)).app C) (toUnit _) (by
    rw [Category.assoc,eval_pre,origin_change,fixed,SSet.comp_const])

lemma pull_underlying (a : m ⟶ n) :
    pull y a ≫ underlying y n = underlying y m ≫ (pre (shape.map a.op)).app C := rfl

def allSystems : Strict.Diagram.{u} where
  obj := Systems y
  map := pull y
  map_id n := by
    apply systems_ext
    rw [pull_underlying,op_id,shape.map_id,pre_id,NatTrans.id_app,Category.comp_id,Category.id_comp]
  map_comp a b := by
    apply systems_ext
    rw [pull_underlying,op_comp,shape.map_comp,pre_map,NatTrans.comp_app,
      Category.assoc,pull_underlying,← Category.assoc (pull y a),pull_underlying,Category.assoc]

def sectionOf (a : n ⟶ (⟨1⟩ : PointedArity.{u+1})) :
    Systems y n ⟶ Mapping Δ[1] C := underlying y n ≫ (pre (base a)).app C

section Pointed
variable {C : SSet.{u+1}} (y : Vertex C) {m n : PointedArity.{u+2}}
def read (a : n ⟶ (⟨1⟩ : PointedArity.{u+2})) : Systems y n ⟶ Under y :=
  pack (sectionOf y a ≫ evalAt C 1 1) (sectionOf y a)
    (by
      rw [SSet.comp_const]
      change (underlying y n ≫ (pre (base a)).app C) ≫
        evaluate C (SSet.stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc,eval_pre,base_src,fixed])
    (Category.comp_id _).symm

lemma pull_read (a : m ⟶ n) (b : n ⟶ (⟨1⟩ : PointedArity.{u+2})) :
    pull y a ≫ read y b = read y (a ≫ b) := by
  have h : pull y a ≫ sectionOf y b = sectionOf y (a ≫ b) := by
    rw [sectionOf,← Category.assoc,pull_underlying,Category.assoc,sectionOf,← base_change a b,
      pre_map,NatTrans.comp_app]
  apply over_ext
  · exact congrArg (· ≫ evalAt C 1 1) h
  · exact h

/-- Close tests under arbitrary regrouping, including insertion of nullary
operations. The closure is taken before restricting the strict action. -/
abbrev Test := ∀ n, Vertex (Systems y n) → Prop

variable (P : Test y)

def valid (n : PointedArity.{u+2}) (x : Vertex (Systems y n)) :=
  ∀ (m : PointedArity.{u+2}) (a : n ⟶ m), P m ((pull y a).app _ x)

lemma valid_test (x : Vertex (Systems y n)) (h : valid y P n x) : P n x := by
  have e : pull y (𝟙 n) = 𝟙 _ := (allSystems y).map_id n
  simpa only [e,SSet.id_app,ConcreteCategory.id_apply] using h n (𝟙 n)

lemma stable (a : m ⟶ n) (x : Vertex (Systems y m)) (h : valid y P m x) :
    valid y P n ((pull y a).app _ x) := by
  intro r b
  have e : pull y (a ≫ b) = pull y a ≫ pull y b := (allSystems y).map_comp a b
  have t := h r (a ≫ b)
  rw [e] at t
  exact t

abbrev accepted (n : PointedArity.{u+2}) := fullPart _ (valid y P n)

def action : Strict.Diagram.{u+1} where
  obj n := (accepted y P n : SSet)
  map {m n} a := intoPart ((accepted y P m).ι ≫ pull y a) (fun x => stable y P a _ (onPart x))
  map_id n := by
    apply (cancel_mono (accepted y P n).ι).mp
    change (accepted y P n).ι ≫ pull y (𝟙 n) = 𝟙 _ ≫ (accepted y P n).ι
    rw [show pull y (𝟙 n) = 𝟙 _ from (allSystems y).map_id n,Category.comp_id,Category.id_comp]
  map_comp {m n r} a b := by
    apply (cancel_mono (accepted y P r).ι).mp
    change (accepted y P m).ι ≫ pull y (a ≫ b) = ((accepted y P m).ι ≫ pull y a) ≫ pull y b
    rw [show pull y (a ≫ b) = pull y a ≫ pull y b from (allSystems y).map_comp a b,Category.assoc]

def output : (action y P).obj ⟨1⟩ ⟶ Under y := (accepted y P _).ι ≫ read y (𝟙 _)

lemma output_map (a : n ⟶ (⟨1⟩ : PointedArity.{u+2})) :
    (action y P).map a ≫ output y P = (accepted y P n).ι ≫ read y a := by
  change ((accepted y P n).ι ≫ pull y a) ≫ read y (𝟙 _) = _
  rw [Category.assoc,pull_read,Category.comp_id]

def inputs (n : ℕ) : Systems y ⟨n⟩ ⟶ power (Under y) n :=
  Strict.tuple fun i => read y (inert.{u+2} n i)

lemma slots (n : ℕ) :
    Strict.slots (action y P) (output y P) n = (accepted y P ⟨n⟩).ι ≫ inputs y n :=
  Strict.power_ext fun i => output_map y P (inert.{u+2} n i)

theorem coherent [(Under y).Quasicategory]
    (sm : Under y ⊗ Under y ⟶ Under y) (hs : Smash sm)
    (liftInputs : ∀ n, Kan.Trivial ((accepted y P ⟨n⟩).ι ≫ inputs y n))
    (binary : ∀ b : Under y ⊗ Under y ⟶ Systems y ⟨2⟩,
      (∀ x : Vertex (Under y ⊗ Under y), valid y P _ (b.app _ x)) →
      b ≫ read y (inert.{u+2} 2 0) = fst _ _ →
      b ≫ read y (inert.{u+2} 2 1) = snd _ _ →
      Smash (b ≫ read y Strict.fold.{u})) :
    Monoidal sm := by
  have h (n : ℕ) : Kan.Trivial (Strict.slots (action y P) (output y P) n) := by
    rw [slots]; exact liftInputs _
  apply Strict.monoidalOfSmash hs (action y P) (output y P) h
  intro s w
  have l := congrArg (· ≫ fst _ _) w
  have r := congrArg (· ≫ snd _ _) w
  unfold Strict.pair at l r
  rw [Category.assoc,lift_fst,Category.id_comp,output_map] at l
  rw [Category.assoc,lift_snd,Category.id_comp,output_map] at r
  rw [output_map]
  exact binary (s ≫ (accepted y P _).ι) (fun x => onPart (s.app _ x)) l r
end Pointed
end GeoVolumeTwo.Mot.Based.Blocks

namespace GeoVolumeTwo.Mot.Based.Blocks
open MonoidalClosed MappingCore GeoVolumeTwo.MotMappingCore Pointwise
open MappingUniversal GeoVolumeTwo.MotYonedaFree
variable {C A B : SSet.{u+1}} {n : ℕ}

/-! ## Gluing the input sections

The input edges meet at the empty listing. The extra constant edge at
this vertex keeps track of the basepoint even when the arity is zero. -/

def start (m : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u+1}).obj m :=
  SSet.stdSimplex.const 1 0 m

lemma legStart (i : Option (Fin n)) (m : SimplexCategoryᵒᵖ) :
    (legAt.{u} i).app m (start m) = (SSet.const (X := Δ[1]) (root n)).app m (start m) := by
  cases i with
  | none => rfl
  | some i =>
    have h := NatTrans.naturality_apply (input.{u} i) (m.unop.const ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 0)
    erw [base_src] at h
    exact h

lemma inputEnd (i : Fin n) : (input.{u} i).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) =
    nerveEquiv.symm (single (n := (⟨n⟩ : PointedArity.{u+2})) (inert.{u+2} n i)) := by
  have e : SSet.stdSimplex.δ 0 ≫ input.{u} i = SSet.const
      (nerveEquiv.symm (single (n := (⟨n⟩ : PointedArity.{u+2})) (inert.{u+2} n i))) := by
    unfold input base
    erw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,(nerve.edgeMk _).tgt_eq,
      SSet.yonedaEquiv_symm_zero]
    rfl
  rw [SSet.stdSimplex.δ_zero_eq_const,SSet.const_comp] at e
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  erw [constVertex] at k; exact k

lemma inputVert (i j : Fin n) (a b : (Δ[1] : SSet.{u+1}) _⦋0⦌)
    (h : (input i).app _ a = (input j).app _ b) :
    a = b ∧ (a = start _ ∨ i = j) := by
  obtain ⟨a,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨b,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
  fin_cases a <;> fin_cases b
  · exact ⟨rfl,.inl rfl⟩
  · erw [base_src,inputEnd] at h
    exact absurd (congrArg (fun x => (nerveEquiv x).count) h) (by exact Nat.zero_ne_one)
  · erw [inputEnd,base_src] at h
    exact absurd (congrArg (fun x => (nerveEquiv x).count) h.symm) (by exact Nat.zero_ne_one)
  · erw [inputEnd,inputEnd] at h
    exact ⟨rfl,.inr (distinct.{u+1} n h)⟩

lemma inputMeet (i j : Fin n) {m : SimplexCategoryᵒᵖ} (a b : (Δ[1] : SSet.{u+1}).obj m)
    (h : (input i).app _ a = (input j).app _ b) :
    a = b ∧ (a = start _ ∨ i = j) := by
  have e (t : Fin (m.unop.len+1)) := by
    let f := (SimplexCategory.const ⦋0⦌ m.unop t).op
    have k := congrArg ((K.{u} n).map f) h
    rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply] at k
    exact inputVert i j _ _ k
  constructor
  · apply SSet.stdSimplex.ext
    intro t
    exact congrArg (fun z : (Δ[1] : SSet.{u+1}) _⦋0⦌ => z 0) (e t).1
  · by_cases k : i = j
    · exact .inr k
    left
    apply SSet.stdSimplex.ext
    intro t
    exact congrArg (fun z : (Δ[1] : SSet.{u+1}) _⦋0⦌ => z 0) ((e t).2.resolve_right k)

variable {y : Vertex C}
def branchOf (b : B ⟶ power (Under y) n) : Option (Fin n) → (Δ[1] ⊗ B ⟶ C)
  | none => SSet.const y
  | some i => uncurry (b ≫ Strict.coordinate (Under y) n i ≫ sectionMap y)

lemma branchStart (b : B ⟶ power (Under y) n) (i : Option (Fin n))
    (m : SimplexCategoryᵒᵖ) (x : B.obj m) :
    (branchOf b i).app m (start m,x) = (SSet.const (X := B) y).app m x := by
  cases i with
  | none => rfl
  | some i =>
    have h := (endsOf (b ≫ Strict.coordinate (Under y) n i)).1
    rw [SSet.comp_const,Comparison.src,← end_uncurry] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

lemma branchMeet (b : B ⟶ power (Under y) n) (i j : Option (Fin n))
    {m : SimplexCategoryᵒᵖ} (a d : (Δ[1] : SSet.{u+1}).obj m) (x : B.obj m)
    (h : (legAt i).app m a = (legAt j).app m d) :
    (branchOf b i).app m (a,x) = (branchOf b j).app m (d,x) := by
  cases i <;> cases j
  · rfl
  · rename_i j
    have e := (inputMeet j j (start m) d ((legStart (some j) m).trans h)).1
    subst d
    exact (branchStart b (some j) m x).symm
  · rename_i i
    have e := (inputMeet i i (start m) a ((legStart (some i) m).trans h.symm)).1
    subst a
    exact branchStart b (some i) m x
  · rename_i i j
    obtain ⟨rfl,rfl|rfl⟩ := inputMeet i j a d h
    · rw [branchStart,branchStart]
    · rfl

def restrictLeg (i : Option (Fin n)) : Δ[1] ⟶ (star.{u} n : SSet) where
  app m := ↾fun a => ⟨(legAt i).app m a,i,a,rfl⟩
  naturality _ _ f := by ext a; apply Subtype.ext; exact NatTrans.naturality_apply _ _ _

lemma star_ext {p q : (star n : SSet) ⊗ B ⟶ C}
    (h : ∀ i, (restrictLeg i ▷ B) ≫ p = (restrictLeg i ▷ B) ≫ q) : p = q := by
  ext m x
  obtain ⟨⟨z,i,a,rfl⟩,b⟩ := x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) ((a,b) : (Δ[1] ⊗ B).obj m)

lemma assemble (b : B ⟶ power (Under y) n) :
    ∃ d : (star n : SSet) ⊗ B ⟶ C, ∀ i, (restrictLeg i ▷ B) ≫ d = branchOf b i := by
  have pieces (m : SimplexCategoryᵒᵖ) (z : (star.{u} n : SSet).obj m) :
      ∃ i a, (legAt i).app m a = z.val := z.property
  choose i a ha using pieces
  let F (m : SimplexCategoryᵒᵖ) (x : (star.{u} n : SSet).obj m × B.obj m) :=
    (branchOf b (i m x.1)).app m (a m x.1,x.2)
  refine ⟨{app m := ↾F m, naturality := ?_},?_⟩
  · intro m l f
    ext x
    change F l ((star n : SSet).map f x.1,B.map f x.2) = C.map f (F m x)
    unfold F
    refine Eq.trans ?_ (NatTrans.naturality_apply (branchOf b (i m x.1)) f ((a m x.1,x.2) : (Δ[1] ⊗ B).obj m))
    apply branchMeet
    rw [ha]
    exact (congrArg ((K n).map f) (ha m x.1)).symm.trans (NatTrans.naturality_apply _ _ _).symm
  · intro j
    ext m x
    exact branchMeet b _ j _ _ _ (ha m ((restrictLeg j).app m x.1))

lemma branchPre (b : B ⟶ power (Under y) n) (i : Option (Fin n)) (j : A ⟶ B) :
    (Δ[1] ◁ j) ≫ branchOf b i = branchOf (j ≫ b) i := by
  cases i
  · rfl
  · rw [branchOf,branchOf,← uncurry_natural_left,Category.assoc]

end GeoVolumeTwo.Mot.Based.Blocks

namespace GeoVolumeTwo.Mot.Based.Blocks
open MonoidalClosed MappingCore GeoVolumeTwo.MotMappingCore Pointwise
open MappingUniversal GeoVolumeTwo.MotYonedaFree

variable {A B C : SSet.{u+1}} {n : ℕ}

/-! ## Restriction to elementary products with fixed root -/

def pt (n : ℕ) : Vertex (Basic.{u} n : SSet) := ⟨root n,by
  intro a
  rw [Subsingleton.elim a (𝟙 _),CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  exact .inl rfl⟩

def mark (i : Fin n) : Δ[1] ⟶ (Basic.{u} n : SSet) :=
  intoPart (input i) (by
    intro x
    obtain ⟨j,rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j
    · exact .inl (base_src _)
    · exact .inr (.inl ⟨i,inputEnd _⟩))

variable (y : Vertex C)

abbrev Products (n : ℕ) :=
  fiberProduct (evaluate C (pt n)) (SSet.const (X := 𝟙_ SSet) y)

abbrev display (n : ℕ) : Products y n ⟶ Mapping (Basic n : SSet) C := first _ _

def restrict (n : ℕ) : Systems y ⟨n⟩ ⟶ Products y n :=
  pairOver (underlying y _ ≫ (pre (Basic n).ι).app C) (toUnit _) (by
    rw [Category.assoc,eval_pre,SSet.comp_const]
    exact fixed y _)

def factor (i : Fin n) : Products y n ⟶ Under y :=
  let e := display y n ≫ (pre (mark i)).app C
  pack (e ≫ evalAt C 1 1) e (by
    rw [SSet.comp_const]
    change (display y n ≫ (pre (mark i)).app C) ≫
        evaluate C (SSet.stdSimplex.obj₀Equiv.symm 0) = _
    have h : (mark.{u} i).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = pt n :=
      Subtype.ext (base_src _)
    rw [Category.assoc,eval_pre,h]
    ext k x
    exact x.property) (Category.comp_id _).symm

def factors (n : ℕ) : Products y n ⟶ power (Under y) n := Strict.tuple (factor y)

lemma restrict_factors (n : ℕ) : restrict y n ≫ factors y n = inputs y n := by
  apply Strict.power_ext
  intro i
  have e : restrict y n ≫ display y n ≫ (pre (mark i)).app C =
      underlying y _ ≫ (pre (input i)).app C := by
    change (underlying y _ ≫ (pre (Basic n).ι).app C) ≫ (pre (mark i)).app C = _
    rw [Category.assoc,← NatTrans.comp_app,← pre_map]
    rfl
  apply over_ext
  · exact congrArg (· ≫ evalAt C 1 1) e
  · exact e

end GeoVolumeTwo.Mot.Based.Blocks

namespace GeoVolumeTwo.Mot.Based.Blocks
open MonoidalClosed MappingCore GeoVolumeTwo.MotMappingCore Pointwise
open MappingUniversal GeoVolumeTwo.MotYonedaFree
open Transport
variable {A B C : SSet.{u+1}} {n : ℕ}

/-! ## Extending from the elementary products

Each comma category is small at the universe of the field. Thus the
available small colimits suffice to lift whole families, relative to
their boundaries, through the restriction from all listings. -/

lemma commaSmall (n : ℕ) (x : Vertex (K.{u} n)) :
    Small.{u} (elements (Basic n).ι x).N := by
  apply Binary.Size.small_N
  intro m
  let D := SSet.stdSimplex.{u+1}.obj m.unop
  have h : FunctorToTypes.Small.{u} (Δ[1] ⊗ D) := by
    intro l
    have hs (i : SimplexCategory) : Small.{u} ((SSet.stdSimplex.{u+1}.obj i).obj l) :=
      small_of_injective SSet.stdSimplex.objEquiv.injective
    change Small.{u} ((Δ[1] : SSet.{u+1}).obj l × D.obj l)
    exact @small_prod _ _ (hs _) (hs _)
  have hm : Small.{u} ((Mapping Δ[1] (K.{u} n)).obj m) := by
    have ht := Duality.mapsSmall h (Duality.levels_K n)
    exact small_of_injective (β := Δ[1] ⊗ D ⟶ K n)
      (fun {a b} e => SSet.yonedaEquiv.symm.injective (uncurry_injective e))
      (f := fun a => uncurry (SSet.yonedaEquiv.symm a))
  have hs := Duality.levels_K.{u} n m
  have : Small.{u} ((Basic.{u} n : SSet).obj m) :=
    small_of_injective (β := (K.{u} n).obj m) Subtype.val_injective
  exact small_of_injective (β := (Basic.{u} n : SSet).obj m × (Mapping Δ[1] (K.{u} n)).obj m)
    Subtype.val_injective

lemma basicFull (n : ℕ) : Contraction.FullOnVertices (Basic.{u} n).ι := by
  intro T p hp
  refine ⟨intoPart p ?_,rfl⟩
  intro x
  obtain ⟨a,h⟩ := hp x
  rw [← h]
  exact onPart a

lemma blockFamilies (n : ℕ) [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C) :
    KanFamilies (Basic n).ι C := by
  have : (K.{u} n).Quasicategory := inferInstanceAs
    (nerve (Listing (⟨n⟩ : PointedArity.{u+2}))).Quasicategory
  exact Coherence.ofExtension _ (basicFull n) (Coherence.Patch.extend _ (commaSmall n) hc)

variable (y : Vertex C)

def left (n : ℕ) (v : Vertex (Systems y ⟨n⟩)) : Prop :=
  PointwiseExtension (Basic n).ι (unname ((underlying y _).app _ v))

lemma restrict_display (n : ℕ) :
    restrict y n ≫ display y n = underlying y _ ≫ (pre (Basic n).ι).app C := rfl

lemma products_ext {f g : A ⟶ Products y n}
    (h : f ≫ display y n = g ≫ display y n) : f = g :=
  over_ext h (SemiCartesianMonoidalCategory.toUnit_unique _ _)

lemma reassemble {a : A ⟶ Mapping (K n) C} {b : A ⟶ Products y n}
    (h : a ≫ (pre (Basic n).ι).app C = b ≫ display y n) :
    ∃ z : A ⟶ Systems y ⟨n⟩, z ≫ underlying y _ = a ∧ z ≫ restrict y n = b := by
  have e : a ≫ evaluate C (root n) = toUnit _ ≫ SSet.const y := by
    have d : display y n ≫ evaluate C (pt n) = SSet.const y := by ext k x; exact x.property
    have k := congrArg (· ≫ evaluate C (pt n)) h
    rw [Category.assoc,eval_pre,Category.assoc,d,SSet.comp_const] at k
    exact k
  exact ⟨pairOver a (toUnit _) e,rfl,products_ext y h⟩

abbrev extended (n : ℕ) := fullPart _ (left y n)

lemma trivialPart (p : A ⟶ B) (P : Vertex A → Prop)
    (h : ∀ m (a : (∂Δ[m] : SSet) ⟶ A) (b : Δ[m] ⟶ B),
      (∀ x : Vertex (∂Δ[m] : SSet), P (a.app _ x)) → a ≫ p = ∂Δ[m].ι ≫ b →
      ∃ d : Δ[m] ⟶ A, ∂Δ[m].ι ≫ d = a ∧ d ≫ p = b ∧ ∀ x : Vertex Δ[m], P (d.app _ x)) :
    Kan.Trivial ((fullPart A P).ι ≫ p) := by
  apply (GeoVolumeTwo.MotKan.boundary _).mp
  intro m
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨d,s,t,v⟩ := h m (a ≫ (fullPart A P).ι) b (fun x => onPart (a.app _ x))
    (by rw [Category.assoc,w.w])
  refine ⟨⟨intoPart d v,?_,t⟩⟩
  apply (cancel_mono (fullPart A P).ι).mp
  exact s

theorem leftTrivial [C.Quasicategory] (hc : HasSmallColimits.{u+1,u} C) (n : ℕ) :
    Kan.Trivial ((extended y n).ι ≫ restrict y n) := by
  apply trivialPart
  intro m a b ha w
  have e : (a ≫ underlying y _) ≫ (pre (Basic n).ι).app C =
      ∂Δ[m].ι ≫ b ≫ display y n := by
    rw [Category.assoc,← restrict_display,← Category.assoc,w,Category.assoc]
  obtain ⟨d,k,l,t⟩ := blockFamilies n hc m (a ≫ underlying y _) (b ≫ display y n) ha e
  obtain ⟨z,hz,zb⟩ := reassemble y (n := n) (a := d) (b := b) l
  refine ⟨z,?_,zb,?_⟩
  · apply systems_ext
    rw [Category.assoc,hz,k]
  · intro x
    change PointwiseExtension (Basic n).ι (unname ((z ≫ underlying y _).app _ x))
    rw [hz]
    exact t x

end GeoVolumeTwo.Mot.Based.Blocks

namespace GeoVolumeTwo.Mot.Based.Blocks
open MonoidalClosed MappingCore GeoVolumeTwo.MotMappingCore Pointwise Comparison
open MappingUniversal GeoVolumeTwo.MotYonedaFree SSet
open GeoVolumeTwo.MotMappingPointwise.Border
variable {A B C : SSet.{u+1}} {n : ℕ}

/-! ## Lifting from the input sections to the elementary products

First extend to the weak subcomplex using terminality at the last vertex
of every missing simplex. The inner anodyne inclusion into the full
subcategory on the input vertices then gives trivial restriction.
The right extension theorem supplies the remaining elementary products. -/

lemma evalUncurry {J : SSet.{u+1}} (f : A ⟶ Mapping J C) (j : Vertex J) :
    f ≫ evaluate C j = lift (SSet.const j) (𝟙 A) ≫ uncurry f :=
  (GeoVolumeTwo.MotMappingPointwise.Family.atK j f).symm

lemma localTerminal {x y : Vertex C} (h : Terminal y) :
    Local (toUnit C) x y := by
  intro T U a b s t _ _ _
  have ht : Kan.Trivial (Limits.terminal.from (mappingSpace x y)) := by
    apply (GeoVolumeTwo.MotKan.boundary _).mp
    intro n
    refine ⟨fun {a _} _ => ?_⟩
    obtain ⟨d,e⟩ := h x n a
    exact ⟨⟨d,e,by subsingleton⟩⟩
  have := ht U.ι (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (restrictTo a s t) U.ι (Limits.terminal.from _) (Limits.terminal.from T) :=
    ⟨by subsingleton⟩
  exact ⟨_,(mem sq.lift).1,(mem sq.lift).2,by rw [← Category.assoc,sq.fac_left];rfl,
    uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)⟩

theorem terminalAttach [C.Quasicategory] (S : A.Subcomplex)
    (all : ∀ x : Vertex A, x ∈ S.obj _) (f : (S : SSet) ⟶ C)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (x : A.obj m), x ∉ S.obj m →
      Terminal (f.app _ ⟨lastPoint x,all _⟩)) :
    ∃ g : A ⟶ C, S.ι ≫ g = f := by
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have : (𝟙_ SSet.{u+1}).Quasicategory := by have := unitKan.{u+1}; infer_instance
  obtain ⟨g,_,e,_⟩ := relativeLift (toUnit C) (toUnit A) S f
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) (fun x => f.app _ ⟨x,all x⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ x hx => localTerminal (h _ x hx))
  exact ⟨g,e⟩

theorem terminalAttachFamily [C.Quasicategory] (S : A.Subcomplex)
    (all : ∀ x : Vertex A, x ∈ S.obj _) (U : B.Subcomplex)
    (a : A ⊗ (U : SSet) ⟶ C) (b : (S : SSet) ⊗ B ⟶ C)
    (e : (S.ι ▷ (U : SSet)) ≫ a = (S : SSet) ◁ U.ι ≫ b)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (x : A.obj m), x ∉ S.obj m → ∀ t : Vertex B,
      Terminal (b.app _ (⟨lastPoint x,all _⟩,t))) :
    ∃ g : A ⊗ B ⟶ C, A ◁ U.ι ≫ g = a ∧ (S.ι ▷ B) ≫ g = b := by
  let q := Subcomplex.unionProd.isPushout S U
  let d := q.desc _ _ e
  have l : Subcomplex.unionProd.ι₁ S U ≫ d = a := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ S U ≫ d = b := q.inr_desc _ _ _
  have all' (x : Vertex (A ⊗ B)) : x ∈ (S.unionProd U).obj _ := Or.inr ⟨all _,trivial⟩
  have hd (m : SimplexCategoryᵒᵖ) (x : (A ⊗ B).obj m) (hx : x ∉ (S.unionProd U).obj m) :
      Terminal (d.app _ ⟨lastPoint x,all' _⟩) := by
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app r _)
      ((⟨lastPoint x.1,all _⟩,lastPoint x.2) : Vertex ((S : SSet) ⊗ B))
    exact k.symm ▸ h m x.1 (fun t => hx (.inr ⟨t,trivial⟩)) (lastPoint x.2)
  obtain ⟨g,hg⟩ := terminalAttach _ all' d hd
  refine ⟨g,?_,?_⟩
  · rw [← Subcomplex.unionProd.ι₁_ι S U,Category.assoc,hg,l]
  · rw [← Subcomplex.unionProd.ι₂_ι S U,Category.assoc,hg,r]

lemma star_le_weak (n : ℕ) : star.{u} n ≤ weak n :=
  fun _ _ hx _ _ h => False.elim (h ((star n).map _ hx))

abbrev weakIn (n : ℕ) := Subcomplex.homOfLE (star_le_weak.{u} n)

lemma weakAttach [C.Quasicategory] {y : Vertex C} (hy : Terminal y)
    (U : B.Subcomplex) (a : (weak n : SSet) ⊗ (U : SSet) ⟶ C)
    (b : (star n : SSet) ⊗ B ⟶ C)
    (e : (weakIn n ▷ (U : SSet)) ≫ a = (star n : SSet) ◁ U.ι ≫ b)
    (h : (restrictLeg none ▷ B) ≫ b = SSet.const y) :
    ∃ g : (weak n : SSet) ⊗ B ⟶ C, (weak n : SSet) ◁ U.ι ≫ g = a ∧
      (weakIn n ▷ B) ≫ g = b := by
  let S := (star n).preimage (weak.{u} n).ι
  let p : (S : SSet) ⟶ (star n : SSet) :=
    { app m := ↾fun x => ⟨x.val.val,x.property⟩
      naturality _ _ _ := rfl }
  have q (m : SimplexCategoryᵒᵖ) (x : (weak n : SSet).obj m) (hx : x ∉ S.obj m)
      (t : Vertex B) : Terminal (((p ▷ B) ≫ b).app _ (⟨lastPoint x,weakVertexMem _⟩,t)) := by
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app h _)
      ((start _,t) : Vertex (Δ[1] ⊗ B))
    erw [constVertex] at k
    have eq : p.app _ ⟨lastPoint x,weakVertexMem _⟩ = (restrictLeg none).app _ (start _) :=
      Subtype.ext (lastOutsideStar x hx)
    change Terminal (b.app _ (p.app _ ⟨lastPoint x,weakVertexMem _⟩,t))
    rw [eq]
    change b.app _ ((restrictLeg none).app _ (start _),t) = y at k
    rw [k]; exact hy
  have eq : (S.ι ▷ (U : SSet)) ≫ a = (S : SSet) ◁ U.ι ≫ (p ▷ B) ≫ b := by
    exact congrArg ((p ▷ (U : SSet)) ≫ ·) e
  obtain ⟨g,l,r⟩ := terminalAttachFamily S weakVertexMem U a _ eq q
  let j : (star n : SSet) ⟶ (S : SSet) :=
    { app m := ↾fun x => ⟨(weakIn n).app _ x,x.property⟩
      naturality _ _ _ := rfl }
  exact ⟨g,l,congrArg ((j ▷ B) ≫ ·) r⟩

abbrev weakLeg (i : Option (Fin n)) := restrictLeg.{u} i ≫ weakIn n

theorem weakFamilies [C.Quasicategory] {y : Vertex C} (hy : Terminal y)
    (U : B.Subcomplex) (a : (weak n : SSet) ⊗ (U : SSet) ⟶ C)
    (b : B ⟶ power (Under y) n)
    (e : ∀ i, (weakLeg i ▷ (U : SSet)) ≫ a = branchOf (U.ι ≫ b) i) :
    ∃ g : (weak n : SSet) ⊗ B ⟶ C, (weak n : SSet) ◁ U.ι ≫ g = a ∧
      ∀ i, (weakLeg i ▷ B) ≫ g = branchOf b i := by
  obtain ⟨d,hd⟩ := assemble b
  have h : (weakIn n ▷ (U : SSet)) ≫ a = (star n : SSet) ◁ U.ι ≫ d := by
    apply star_ext
    intro i
    exact (e i).trans ((branchPre b i U.ι).symm.trans
      (congrArg ((Δ[1] ◁ U.ι) ≫ ·) (hd i).symm))
  obtain ⟨g,l,r⟩ := weakAttach hy U a d h (hd none)
  exact ⟨g,l,fun i => (congrArg ((restrictLeg i ▷ B) ≫ ·) r).trans (hd i)⟩

abbrev weakToBasic (n : ℕ) :=
  Subcomplex.homOfLE ((weak_le_small.{u} n).trans (small_le_basic n))

variable {y : Vertex C}

lemma basicBranch (a : A ⟶ Products y n) (i : Option (Fin n)) :
    (weakLeg i ▷ A) ≫ uncurry (a ≫ display y n ≫ (pre (weakToBasic n)).app C) =
      branchOf (a ≫ factors y n) i := by
  rw [← Category.assoc,uncurry_pre_app]
  cases i with
  | none =>
    have k := evalUncurry (a ≫ display y n) (pt n)
    have h : display y n ≫ evaluate C (pt n) = SSet.const y := by ext k x; exact x.property
    rw [Category.assoc,h,comp_const] at k
    exact congrArg (snd Δ[1] A ≫ ·) k.symm
  | some i =>
    change _ = uncurry (a ≫ display y n ≫ (pre (mark i)).app C)
    rw [← Category.assoc a,uncurry_pre_app]
    rfl

lemma basicPack (v : B ⟶ Mapping (Basic n : SSet) C) (b : B ⟶ power (Under y) n)
    (h : ∀ i, (weakLeg i ▷ B) ≫ uncurry (v ≫ (pre (weakToBasic n)).app C) = branchOf b i) :
    ∃ z : B ⟶ Products y n, z ≫ display y n = v ∧ z ≫ factors y n = b := by
  simp only [uncurry_pre_app] at h
  have eq : v ≫ evaluate C (pt n) = toUnit _ ≫ SSet.const y := by
    rw [evalUncurry]
    exact congrArg (atEnd 0 B ≫ ·) (h none)
  let z := pairOver v (toUnit _) eq
  refine ⟨z,rfl,Strict.power_ext fun i => ?_⟩
  let p := b ≫ Strict.coordinate _ _ i
  have he : v ≫ (pre (mark i)).app C = p ≫ sectionMap y := by
    apply uncurry_injective
    rw [uncurry_pre_app]
    exact h (some i)
  apply over_ext
  · change (v ≫ (pre (mark i)).app C) ≫ Comparison.tgt C = p ≫ forget y
    rw [he]
    exact (endsOf p).2
  · exact he

/-- Restricting a class of unpointed diagrams from Basic to the weak
retractions suffices for the relative extension over pointed inputs. -/
theorem factorsTrivial [C.Quasicategory] (hy : Terminal y)
    (P : Vertex (Mapping (Basic n : SSet) C) → Prop)
    (hp : Kan.Trivial ((fullPart _ P).ι ≫ (pre (weakToBasic n)).app C)) :
    Kan.Trivial ((fullPart _ (fun v => P ((display y n).app _ v))).ι ≫ factors y n) := by
  apply trivialPart
  intro m a b ha w
  let d := a ≫ display y n
  let p := (pre (weakToBasic n)).app C
  obtain ⟨g,l,r⟩ := weakFamilies hy ∂Δ[m] (uncurry (d ≫ p)) b (fun i => by
    rw [← w]
    exact basicBranch a i)
  have := hp ∂Δ[m].ι (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (intoPart d (P := P) ha) ∂Δ[m].ι ((fullPart _ P).ι ≫ p) (curry g) :=
    ⟨by
      change d ≫ p = _
      apply uncurry_injective
      rw [uncurry_natural_left ∂Δ[m].ι,uncurry_curry,l]⟩
  let v := sq.lift ≫ (fullPart _ P).ι
  have e : v ≫ p = curry g := by unfold v; rw [Category.assoc,sq.fac_right]
  obtain ⟨z,hz,zb⟩ := basicPack v b (fun i => by
    change (weakLeg i ▷ _) ≫ uncurry (v ≫ p) = _
    rw [e,uncurry_curry,r])
  refine ⟨z,products_ext y ?_,zb,?_⟩
  · rw [Category.assoc,hz]
    unfold v
    rw [← Category.assoc,sq.fac_left]; rfl
  · intro x
    change P ((z ≫ display y n).app _ x)
    rw [hz]
    exact onPart (sq.lift.app _ x)

theorem productRestriction [C.Quasicategory] (hy : Terminal y)
    (P : Vertex (Mapping (Basic n : SSet) C) → Prop)
    (ha : innerAnodyneExtensions (toSmall.{u} n))
    (hp : Kan.Trivial ((fullPart _ P).ι ≫ (pre (toBasic n)).app C)) :
    Kan.Trivial ((fullPart _ (fun v => P ((display y n).app _ v))).ι ≫ factors y n) := by
  apply factorsTrivial hy
  have k := (MorphismProperty.monomorphisms SSet).rlp.comp_mem _ _ hp
    (Pointwise.trivialPre (C := C) _ ha)
  rw [Category.assoc,← NatTrans.comp_app,← pre_map] at k
  exact k

def viaProducts (y : Vertex C)
    (P : ∀ n : ℕ, Vertex (Mapping (Basic n : SSet) C) → Prop) : Test y :=
  fun n x => left y n.size x ∧
    P n.size ((restrict y n.size ≫ display y n.size).app _ x)

theorem viaProductsTrivial [C.Quasicategory] (hy : Terminal y)
    (hc : HasSmallColimits.{u+1,u} C)
    (P : ∀ n : ℕ, Vertex (Mapping (Basic n : SSet) C) → Prop)
    (ha : innerAnodyneExtensions (toSmall.{u} n))
    (hp : Kan.Trivial ((fullPart _ (P n)).ι ≫ (pre (toBasic n)).app C)) :
    Kan.Trivial ((fullPart _ (viaProducts y P ⟨n⟩)).ι ≫ inputs y n) := by
  let Q := fun v => P n ((display y n).app _ v)
  have ht := productRestriction hy (P n) ha hp
  apply trivialPart
  intro m a b h e
  let s := intoPart (P := Q) (a ≫ restrict y n) (fun x => (h x).2)
  have := ht ∂Δ[m].ι (MorphismProperty.monomorphisms.infer_property _)
  let u : CommSq s ∂Δ[m].ι ((fullPart _ Q).ι ≫ factors y n) b :=
    ⟨by
      change (a ≫ restrict y n) ≫ factors y n = _
      rw [Category.assoc,restrict_factors,e]⟩
  have := leftTrivial y hc n ∂Δ[m].ι (MorphismProperty.monomorphisms.infer_property _)
  let v : CommSq (intoPart a (P := left y n) (fun x => (h x).1)) ∂Δ[m].ι
      ((extended y n).ι ≫ restrict y n) (u.lift ≫ (fullPart _ Q).ι) :=
    ⟨by rw [← Category.assoc ∂Δ[m].ι,u.fac_left]; rfl⟩
  let g := v.lift ≫ (extended y n).ι
  have eq : g ≫ restrict y n = u.lift ≫ (fullPart _ Q).ι := by
    unfold g; rw [Category.assoc,v.fac_right]
  refine ⟨g,?_,?_,fun x => ⟨onPart (v.lift.app _ x),?_⟩⟩
  · unfold g; rw [← Category.assoc,v.fac_left]; rfl
  · rw [← restrict_factors,← Category.assoc,eq,Category.assoc,u.fac_right]
  · change Q ((g ≫ restrict y n).app _ x)
    rw [eq]
    exact onPart (u.lift.app _ x)

end GeoVolumeTwo.Mot.Based.Blocks

namespace GeoVolumeTwo.Mot.Based.Blocks
open MonoidalClosed GeoVolumeTwo.MotYonedaFree Transport
variable {A B C : SSet.{u+1}} (y : Vertex C)

/-! ## Identifying the extension predicate after regrouping -/

lemma unnamePre (i : A ⟶ B) (v : Vertex (Mapping B C)) :
    unname (((pre i).app C).app _ v) = i ≫ unname v := by
  rw [← unnameNamed (i ≫ unname v), ← namedPre, namedUnname]

/-- The relative extension construction first chooses a right extension to the
elementary products and then a left extension to all block operations. -/
def extensionTest : Test y :=
  viaProducts y (fun n v => RightExtension (toBasic n) (unname v))

lemma extensionTest_iff (n : ℕ) (v : Vertex (Systems y ⟨n⟩)) :
    extensionTest y ⟨n⟩ v ↔ Calculated n (unname ((underlying y _).app _ v)) := by
  change left y n v ∧ RightExtension (toBasic n)
    (unname ((restrict y n ≫ display y n).app _ v)) ↔ _
  rw [restrict_display]
  change left y n v ∧ RightExtension (toBasic n)
    (unname (((pre (Basic n).ι).app C).app _ ((underlying y _).app _ v))) ↔ _
  rw [unnamePre]
  rfl

lemma unname_root (n : ℕ) (v : Vertex (Systems y ⟨n⟩)) :
    (unname ((underlying y _).app _ v)).app _ (root n) = y := by
  rw [← Contraction.evalNamed, namedUnname]
  change (underlying y ⟨n⟩ ≫ MappingCore.evaluate C (origin ⟨n⟩)).app _ v = _
  rw [fixed, MappingUniversal.constVertex]

/-- Regrouping preserves the two extension conditions. Hence closing the test
under the strict arity action leaves its full subcategory unchanged. -/
lemma valid_extensionTest
    (regroup : ∀ (n m : ℕ) (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) (p : K n ⟶ C),
      p.app _ (root n) = y → Calculated n p → Calculated m (shape.map a.op ≫ p))
    (n : ℕ) : valid y (extensionTest y) ⟨n⟩ = extensionTest y ⟨n⟩ := by
  funext v
  apply propext
  refine ⟨valid_test y _ v, ?_⟩
  rintro h ⟨m⟩ a
  apply (extensionTest_iff y m _).mpr
  change Calculated m (unname ((pull y a ≫ underlying y ⟨m⟩).app _ v))
  rw [pull_underlying]
  change Calculated m (unname (((pre (shape.map a.op)).app C).app _ ((underlying y _).app _ v)))
  rw [unnamePre]
  exact regroup n m a _ (unname_root y n v) ((extensionTest_iff y n v).mp h)

end GeoVolumeTwo.Mot.Based.Blocks

namespace GeoVolumeTwo.Mot.Based
open Blocks Motivic

/-- Assemble the Segal diagram on systems of block operations. The binary
comparison is made on the entire family over pairs of pointed objects. -/
theorem coherence_conditional (regrouping : Blocks.Expected.regrouping.{u}) :
    Expected.coherence.{u} := by
  intro k _ M t ht him y hy L R sections objects adj full F hF sm hs sep
  have hp := (generation M t ht him hy L R sections objects adj full F hF).1
  obtain ⟨_, hC, _⟩ := M.line.generated.1.1
  obtain ⟨_, hU, _⟩ := hp.1
  have hr := regrouping M t ht him hy L R sections objects adj full F hF sm hs sep
  have hb := Blocks.binary M t ht him hy L R sections objects adj full F hF sm hs sep
  refine coherent y (extensionTest y) sm hs ?_ ?_
  · intro n
    rw [accepted, valid_extensionTest y hr n]
    exact viaProductsTrivial hy M.line.generated.1.2
      (fun j v => RightExtension (toBasic j) (GeoVolumeTwo.MotYonedaFree.Transport.unname v))
      (retractions n) (products M n)
  · intro b hv h₀ h₁
    refine hb (b ≫ Blocks.underlying y ⟨2⟩) ?_ ?_ (b ≫ read y Strict.fold.{u}) ?_ ?_ ?_
    · rw [Category.assoc, fixed, SSet.comp_const]
    · exact fun x => (extensionTest_iff y 2 _).mp (valid_test y _ _ (hv x))
    · exact congrArg (· ≫ sectionMap y) h₀
    · exact congrArg (· ≫ sectionMap y) h₁
    · rfl

end GeoVolumeTwo.Mot.Based

universe v8_closure_a9e6d4d2516e731e_u0
theorem _root_.«GeoVolumeTwo».«Mot».«Based».«coherence» : _root_.«GeoVolumeTwo».«Mot».«Based».«Expected».«coherence».{v8_closure_a9e6d4d2516e731e_u0} :=
  @_root_.«GeoVolumeTwo».«Mot».«Based».«coherence_conditional».{v8_closure_a9e6d4d2516e731e_u0} (@_root_.«GeoVolumeTwo».«Mot».«Based».«Blocks».«regrouping».{v8_closure_a9e6d4d2516e731e_u0})
