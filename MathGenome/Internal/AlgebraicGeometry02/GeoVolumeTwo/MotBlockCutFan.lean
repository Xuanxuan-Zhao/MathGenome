import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockCutFan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotPointedProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactReflection
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Calculation
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.Mot.ReductionCompletion
open Transport MappingUniversal Pointwise Pointwise.Comparison Family Contraction Border
set_option backward.isDefEq.respectTransparency false
variable {C : SSet.{u+1}} {n m : ℕ}

abbrev topPoint (n : ℕ) : Vertex (K.{u} n) :=
  nerveEquiv.symm (atoms (⟨n⟩ : PointedArity.{u+2}))
lemma edgeEndpoint {x y : Vertex C} (e : C.Edge x y) (i : Fin 2) :
    name (SSet.yonedaEquiv.symm e.edge) ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
  let b := name (SSet.yonedaEquiv.symm e.edge) ≫ evalAt C 1 i
  have s : b = SSet.const (b.app _ PUnit.unit) := by
    rw [← SSet.const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  have h := readEnd _ _ i s
  rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply] at h
  rw [h]
  exact s


lemma projections_src (n : ℕ) :
    productArrows n ≫ src (K.{u} n) = SSet.const (topPoint n) := by
  ext l i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((edgeEndpoint (nerve.edgeMk (projectAtom.{u} (n := n) i.down)) 0).trans (congrArg SSet.const (nerve.edgeMk (projectAtom i.down)).src_eq)) l) PUnit.unit

lemma projections_tgt (n : ℕ) :
    productArrows n ≫ tgt (K.{u} n) = productObjects n := by
  ext l i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((edgeEndpoint (nerve.edgeMk (projectAtom.{u} (n := n) i.down)) 1).trans (congrArg SSet.const (nerve.edgeMk (projectAtom i.down)).tgt_eq)) l) PUnit.unit

abbrev fanLegs (p : K n ⟶ C) := productArrows n ≫ act p

def fan (p : K n ⟶ C) : Vertex (cones (productObjects n ≫ p)) :=
  ⟨(p.app _ (topPoint n), Named (turn (fanLegs p))), by
    apply Prod.ext
    · change (diagonal _ C).app _ _ = (evalAt _ 1 0).app _ (Named (turn (fanLegs p)))
      rw [turnEndpoint,fanLegs,ev,show productArrows n ≫ evalAt _ 1 0 = _ from projections_src n,
        SSet.const_comp,diagonalNamed]
    · change (fixedDiagram _).app _ _ = (evalAt _ 1 1).app _ (Named (turn (fanLegs p)))
      rw [turnEndpoint,fanLegs,ev,show productArrows n ≫ evalAt _ 1 1 = _ from projections_tgt n]
      rfl⟩

lemma fan_legs (p : K n ⟶ C) : coneLegs _ (fan p) = fanLegs p := by
  change turn (unname (Named (turn (fanLegs p)))) = _
  rw [unnameNamed,turnTwice]

theorem test_iff (p : K n ⟶ C) : ProductTest n p ↔ IsLimit _ (fan p) := by
  refine ⟨?_, fun h => ⟨fan p,rfl,fan_legs p,h⟩⟩
  rintro ⟨c,h,l,t⟩
  have e : c = fan p := by
    refine Subtype.ext (Prod.ext h ?_)
    change c.val.2 = Named (turn (fanLegs p))
    rw [show fanLegs p = _ from l.symm]
    change _ = Named (turn (turn (unname c.val.2)))
    rw [turnTwice,namedUnname]
  rwa [← e]


lemma projection_id (h : n ≤ 1) (i : Fin n) :
    SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom.{u} i)).edge =
      SSet.const (topPoint n) := by
  have : n = 1 := by have := i.isLt; omega
  subst n
  have s : single (inert.{u+2} 1 i) = atoms ⟨1⟩ := by
    apply congrArg (Listing.mk 1)
    funext j
    change (if j = i then some (0 : Fin 1) else none) = some j
    rw [Subsingleton.elim j i,ite_eq_left rfl,Subsingleton.elim i 0]
  have e : HEq (projectAtom.{u} i) (𝟙 (atoms (⟨1⟩ : PointedArity.{u+2}))) := by
    apply eqOperation (f := projectAtom i) (g := 𝟙 (atoms (⟨1⟩ : PointedArity.{u+2}))) rfl
    · funext j
      change (if j = i then some (0 : Fin 1) else none) = some j
      rw [Subsingleton.elim j i,ite_eq_left rfl,Subsingleton.elim i 0]
    · funext a
      ext j
      exact iff_of_eq (congrArg (fun k => k ∈ a) (Subsingleton.elim i j))
  have aux {D : Type (u+1)} [Category.{0} D] {x y : D} (f : x ⟶ y)
      (k : y = x) (l : HEq f (𝟙 x)) :
      (nerve.edgeMk f).edge = (nerve.edgeMk (𝟙 x)).edge := by
    subst y
    rw [eq_of_heq l]
  rw [aux _ s e,nerve.edgeMk_id]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

lemma lowLegs (h : n ≤ 1) (p : K n ⟶ C) :
    fanLegs p = SSet.const (frozen Δ[1] (p.app _ (topPoint n))) := by
  have k : productArrows.{u} n = SSet.const (frozen Δ[1] (topPoint n)) := by
    ext l i
    change (name (SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom i.down)).edge)).app l
      PUnit.unit = _
    rw [projection_id h]
    have e : name (SSet.const (X := Δ[1]) (topPoint.{u} n)) =
        SSet.const (frozen Δ[1] (topPoint n)) := by
      apply uncurry_injective
      rw [name,uncurry_curry,SSet.comp_const,frozenEq]
    rw [e]
    rfl
  rw [fanLegs,k,SSet.const_comp,frozenAct]

lemma lowDiagonal [C.Quasicategory] (h : n ≤ 1) (y : Vertex C)
    (ht : n = 0 → Terminal y) (x : Vertex C) :
    WeakEquivalence (onMaps (diagonal (productIndex n) C) x y) := by
  by_cases e : n = 0
  · subst n
    have := exponentials.2 (productIndex 0) C
    have := mappingKan x y
    have := mappingKan ((diagonal (productIndex 0) C).app _ x)
      ((diagonal (productIndex 0) C).app _ y)
    apply (MotKan.weakIso _).mpr
    apply MotKan.trivialIso
    apply (MotKan.boundary _).mp
    intro d
    constructor
    intro f g sq
    obtain ⟨b,u⟩ := ht rfl x d f
    refine ⟨⟨b,u,mapExt ?_⟩⟩
    apply uncurry_injective
    apply uncurry_injective
    ext l i
    exact Fin.elim0 i.1.down
  · have : n = 1 := by omega
    subst n
    let j : Vertex (productIndex.{u} 1) := ⟨0⟩
    have i : SSet.const (X := productIndex 1) j = 𝟙 _ := by
      ext l a
      exact Subsingleton.elim (α := ULift.{u+1} (Fin 1)) _ _
    have := exponentials.2 (productIndex 1) C
    apply faithful
    refine ⟨Diagram.evaluate C j,?_,?_⟩
    · rw [diagEval]; exact ⟨Iso.refl _⟩
    · rw [← preConst,i,pre_id]; exact ⟨Iso.refl _⟩

lemma lowTest [C.Quasicategory] (h : n ≤ 1) (p : K n ⟶ C)
    (ht : n = 0 → Terminal (p.app _ (topPoint n))) : ProductTest n p := by
  apply (test_iff p).mpr
  apply (isLimit_iff _ _).mpr
  let y := p.app _ (topPoint n)
  let D := diagonal (productIndex n) C
  have k : productObjects n ≫ p = SSet.const y := by
    have e : fanLegs p ≫ tgt C = productObjects n ≫ p := by
      rw [fanLegs,tgt,ev,show productArrows n ≫ evalAt _ 1 1 = _ from projections_tgt n]
    rw [← e,lowLegs h,SSet.const_comp]
    congr 1
    have a := ConcreteCategory.congr_hom (NatTrans.congr_app (stillEnd (𝟙 C) 1) (op ⦋0⦌)) y
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,stillVertex] at a
    exact a
  have w : (fan p).val.2 = frozen Δ[1] (D.app _ y) := by
    change Named (turn (fanLegs p)) = _
    rw [lowLegs h]
    unfold D
    rw [frozen, frozen, diagonalNamed Δ[1] ((diagonal _ _).app _ y)]
    apply congrArg Named
    apply uncurry_injective
    rw [turn,uncurry_curry,show (diagonal Δ[1] C).app _ y = frozen Δ[1] y from rfl,
      frozenEq,SSet.comp_const]
    exact (frozenEq (productIndex n) Δ[1] y).symm
  intro x
  rw [w,show (fan p).val.1 = y from rfl,k,← diagonalNamed]
  let a := onMaps D x y
  let d := a ≫ forgetEndpoints _ _
  refine ⟨a,deg 1 d,lowDiagonal h y ht x,deg1 d _ (mem a).2,?_,degId 1 d 1 (.inl rfl)⟩
  exact degId 1 d 2 (.inr rfl)

theorem regroupLow [C.Quasicategory] (h : m ≤ 1)
    (a : (⟨n⟩ : PointedArity.{u+2}) ⟶ ⟨m⟩) (p : K n ⟶ C)
    (ht : Terminal (p.app _ (root n))) : ProductTest m (shape.map a.op ≫ p) := by
  apply lowTest h
  intro e
  subst m
  have k : (reindex a).obj (atoms ⟨0⟩) = nil _ := by
    apply congrArg (Listing.mk 0)
    funext i
    change (a i).bind some = none
    cases a i with
    | none => rfl
    | some j => exact Fin.elim0 j
  change Terminal (p.app _ (nerveEquiv.symm ((reindex a).obj (atoms ⟨0⟩))))
  rw [k]
  exact ht

section Coordinates
variable {T U : SSet.{u+1}}

def tuple (X : Fin n → SSet.{u+1}) : SSet.{u+1} where
  obj l := ∀ i, (X i).obj l
  map f := ↾fun z i => (X i).map f (z i)
  map_id := by intros; ext z i; simp
  map_comp := by intros; ext z i; simp

def coord (X : Fin n → SSet.{u+1}) (i : Fin n) : tuple X ⟶ X i where
  app _ := ↾fun z => z i
  naturality _ _ _ := rfl

def pack {X : Fin n → SSet.{u+1}} (f : ∀ i, T ⟶ X i) : T ⟶ tuple X where
  app l := ↾fun z i => (f i).app l z
  naturality l m g := by
    ext z
    funext i
    exact NatTrans.naturality_apply (f i) g z

lemma tuple_ext {X : Fin n → SSet.{u+1}} {f g : T ⟶ tuple X}
    (h : ∀ i, f ≫ coord X i = g ≫ coord X i) : f = g := by
  ext l z
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) l) z

def rows (f : Fin n → (T ⟶ C)) : productIndex n ⊗ T ⟶ C where
  app l := ↾fun z => (f z.1.down).app l z.2
  naturality l m g := by
    ext z
    exact NatTrans.naturality_apply (f z.1.down) g z.2

abbrev readAt (C : SSet.{u+1}) (i : Fin n) :=
  Diagram.evaluate C (show Vertex (productIndex n) from ⟨i⟩)

lemma rows_read (f : Fin n → (T ⟶ C)) (i : Fin n) :
    curry (rows f) ≫ readAt C i = f i := by
  rw [readAt,← atK,uncurry_curry]
  rfl

lemma read_ext {f g : T ⟶ Mapping (productIndex n) C}
    (h : ∀ i, f ≫ readAt C i = g ≫ readAt C i) : f = g := by
  apply uncurry_injective
  ext l z
  have e := h z.1.down
  rw [readAt,← atK,← atK] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e l) z.2

def bundle (f : Fin n → (T ⟶ Mapping U C)) :
    T ⟶ Mapping U (Mapping (productIndex n) C) :=
  curry (curry (rows fun i => uncurry (f i)))

lemma bundle_read (f : Fin n → (T ⟶ Mapping U C)) (i : Fin n) :
    bundle f ≫ (ihom U).map (readAt C i) = f i := by
  apply uncurry_injective
  rw [uncurry_natural_right,bundle,uncurry_curry,rows_read]

lemma bundle_ext {f g : T ⟶ Mapping U (Mapping (productIndex n) C)}
    (h : ∀ i, f ≫ (ihom U).map (readAt C i) = g ≫ (ihom U).map (readAt C i)) : f = g := by
  apply uncurry_injective
  apply read_ext
  intro i
  rw [← uncurry_natural_right,← uncurry_natural_right,h]

variable (x y : Vertex (Mapping (productIndex n) C))
abbrev factors (i : Fin n) := mappingSpace ((readAt C i).app _ x) ((readAt C i).app _ y)

def split : mappingSpace x y ⟶ tuple (factors x y) :=
  pack (X := factors x y) fun i => onMaps (readAt C i) x y

def merge : tuple (factors x y) ⟶ mappingSpace x y := by
  let f := fun i => coord (factors x y) i ≫ forgetEndpoints _ _
  refine restrictTo (bundle f) (read_ext ?_) (read_ext ?_)
  · intro i
    rw [src,← ev,bundle_read,SSet.const_comp]
    exact (mem (coord (factors x y) i)).1
  · intro i
    rw [tgt,← ev,bundle_read,SSet.const_comp]
    exact (mem (coord (factors x y) i)).2

lemma merge_read (i : Fin n) :
    merge x y ≫ forgetEndpoints _ _ ≫ act (readAt C i) =
      coord (factors x y) i ≫ forgetEndpoints _ _ := by
  rw [← Category.assoc]
  exact bundle_read (U := Δ[1]) (fun j => coord (factors x y) j ≫ forgetEndpoints _ _) i

def mappingIso : mappingSpace x y ≅ tuple (factors x y) where
  hom := split x y
  inv := merge x y
  hom_inv_id := by
    apply mapExt
    apply bundle_ext
    intro i
    rw [Category.assoc,Category.assoc,Category.id_comp]
    change split x y ≫ merge x y ≫ forgetEndpoints _ _ ≫ act (readAt C i) = _
    rw [merge_read]
    rfl
  inv_hom_id := by
    apply tuple_ext
    intro i
    apply mapExt
    rw [Category.assoc,Category.assoc,Category.id_comp]
    exact merge_read x y i

end Coordinates

section Comparison
variable (p : K n ⟶ C) (x : Vertex C)

abbrev targets := factors ((diagonal (productIndex n) C).app _ x)
    (Named (productObjects n ≫ p))

lemma targets_eq (i : Fin n) :
    targets p x i = mappingSpace x
      (p.app _ (nerveEquiv.symm (single (inert.{u+2} n i)))) := by
  unfold targets factors readAt
  rw [evalNamed,diagonalNamed,evalNamed,constVertex]
  rfl

lemma fan_read (i : Fin n) :
    (act (readAt C i)).app _ (fan p).val.2 = (fanLegs p).app _ ⟨i⟩ := by
  change ((ihom Δ[1]).map (readAt C i)).app _ (Named (turn (fanLegs p))) = _
  rw [namedPost,readAt,← turnAt,turnTwice]

/-- A simultaneous comparison to all mapping spaces, with composition
witnessed separately for each actual edge of the fan. -/
def CoordinateTest : Prop :=
  ∃ e : mappingSpace x (p.app _ (topPoint n)) ⟶ tuple (targets p x),
    WeakEquivalence e ∧ ∀ i : Fin n,
      ∃ z : mappingSpace x (p.app _ (topPoint n)) ⟶ Tri C,
        z ≫ edgeRestriction _ 0 = SSet.const ((fanLegs p).app _ ⟨i⟩) ∧
        z ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
        z ≫ edgeRestriction _ 1 = e ≫ coord (targets p x) i ≫ forgetEndpoints _ _

theorem coordinates_iff [C.Quasicategory] :
    ProductTest n p ↔ ∀ x, CoordinateTest p x := by
  rw [test_iff,isLimit_iff]
  constructor
  · intro h x
    obtain ⟨e,z,we,l,r,d⟩ := h x
    refine ⟨_,weakPostIso we (mappingIso _ _),fun i =>
      ⟨z ≫ (ihom Δ[2]).map (readAt C i),?_,?_,?_⟩⟩
    · rw [postFace,l,SSet.const_comp,fan_read]
    · rw [postFace,r,actComp,readAt,diagEval,act,CategoryTheory.Functor.map_id,Category.comp_id]
      rfl
    · rw [postFace,d,Category.assoc]
      rfl
  · intro h x
    obtain ⟨e,we,hh⟩ := h x
    choose z l r d using hh
    let E := mappingIso ((diagonal (productIndex n) C).app _ x) (Named (productObjects n ≫ p))
    refine ⟨_,bundle z,weakPostIso we E.symm,?_,?_,?_⟩
    · apply bundle_ext
      intro i
      rw [← postFace,bundle_read,l,SSet.const_comp]
      exact congrArg SSet.const (fan_read p i).symm
    · apply bundle_ext
      intro i
      rw [← postFace,bundle_read,r]
      change _ = (_ ≫ act _) ≫ act _
      rw [actComp,readAt,diagEval,act,CategoryTheory.Functor.map_id,Category.comp_id]
      rfl
    · apply bundle_ext
      intro i
      rw [← postFace,bundle_read,d,Category.assoc,Category.assoc]
      exact congrArg (fun a => e ≫ a) (merge_read _ _ i).symm

end Comparison

namespace Cuts
open GeoVolumeTwo.MotMappingCopowers GeoVolumeTwo.MotCompact.Tests
variable {T A B W : SSet.{u+1}} {X : Fin n → SSet.{u+1}}

def cls (a : T ⟶ A) : Classes T A := Quotient.mk (homSetoid T A) a
def push (f : A ⟶ B) : Classes T A → Classes T B :=
  Quotient.map (fun a => a ≫ f) (fun _ _ h => MotMappingCopowers.post h f)

lemma push_comp (f : A ⟶ B) (g : B ⟶ W) (a : Classes T A) :
    push g (push f a) = push (f ≫ g) a := by
  induction a using Quotient.inductionOn with
  | _ a => exact congrArg cls (Category.assoc a f g)

lemma tupleKan (h : ∀ i, (X i).KanComplex) : (tuple X).KanComplex := by
  apply kanOfExtensions
  intro V U i hi a
  choose b hb using fun j => extendKan i hi (a ≫ coord X j)
  exact ⟨pack b,tuple_ext (fun j => hb j)⟩

lemma changeOne (a : ∀ i, T ⟶ X i) (j : Fin n) {b c : T ⟶ X j} (h : MotMappingCopowers.Rel b c) :
    MotMappingCopowers.Rel (pack (X := X) (Function.update a j b)) (pack (X := X) (Function.update a j c)) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  | rel b c e =>
    obtain ⟨H,l,r⟩ := e
    let d : ∀ i, T ⊗ Δ[1] ⟶ X i := fun i => fst _ _ ≫ a i
    refine .rel _ _ ⟨pack (X := X) (Function.update d j H),tuple_ext ?_,tuple_ext ?_⟩
    · intro i
      change SSet.ι₀ ≫ Function.update d j H i = Function.update a j b i
      by_cases hi : i = j
      · subst i; simpa using l
      · simp [Function.update_of_ne hi,d]
    · intro i
      change SSet.ι₁ ≫ Function.update d j H i = Function.update a j c i
      by_cases hi : i = j
      · subst i; simpa using r
      · simp [Function.update_of_ne hi,d]

lemma packRel (a b : ∀ i, T ⟶ X i) (h : ∀ i, MotMappingCopowers.Rel (a i) (b i)) :
    MotMappingCopowers.Rel (pack (X := X) a) (pack (X := X) b) := by
  let d (s : Finset (Fin n)) : ∀ i, T ⟶ X i := fun i => if i ∈ s then b i else a i
  have aux (s : Finset (Fin n)) : MotMappingCopowers.Rel (pack (X := X) a) (pack (X := X) (d s)) := by
    induction s using Finset.induction_on with
    | empty => simp [d]; exact .refl _
    | @insert j s hj ih =>
      refine .trans _ _ _ ih ?_
      have k := changeOne (X := X) (d s) j (h j)
      have e (f : T ⟶ X j) (g : ∀ i, T ⟶ X i) (hj' : f = g j)
          (ho : ∀ i, i ≠ j → d s i = g i) : Function.update (d s) j f = g := by
        funext i
        by_cases hi : i = j
        · subst i; simp [hj']
        · rw [Function.update_of_ne hi,ho i hi]
      rwa [e _ (d s) (by simp [d,hj]) (by intros; rfl),
        e _ (d (insert j s)) (by simp [d]) (by intro i hi; simp [d,hi])] at k
  simpa [d] using aux Finset.univ

lemma classExt {a b : Classes T (tuple X)}
    (h : ∀ i, push (coord X i) a = push (coord X i) b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      have e (c : T ⟶ tuple X) : pack (X := X) (fun i => c ≫ coord X i) = c :=
        tuple_ext fun _ => rfl
      exact e a ▸ e b ▸ packRel (X := X) (fun i => a ≫ coord X i)
        (fun i => b ≫ coord X i) (fun i => Quotient.exact (h i))

def Tests (f : ∀ i, A ⟶ X i) : Prop :=
  ∀ T : SSet.{u+1}, Function.Bijective (fun a : Classes T A => fun i => push (f i) a)

lemma pushPack (f : ∀ i, A ⟶ X i) (a : Classes T A) (i : Fin n) :
    push (coord X i) (push (pack f) a) = push (f i) a :=
  push_comp (pack f) (coord X i) a

lemma weak_iff [A.KanComplex] (h : ∀ i, (X i).KanComplex) (f : ∀ i, A ⟶ X i) :
    WeakEquivalence (pack f) ↔ Tests f := by
  have := tupleKan h
  constructor
  · intro w T
    constructor
    · intro a b e
      have eq : push (pack f) a = push (pack f) b :=
        classExt fun i => by rw [pushPack,pushPack]; exact congrFun e i
      revert eq
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b => exact fun eq => Quotient.sound (detect _ w (Quotient.exact eq))
    · intro b
      let c := pack (X := X) (fun i => (b i).out)
      obtain ⟨a,ha⟩ := onto _ w c
      refine ⟨cls a,funext fun i => ?_⟩
      change push (f i) (cls a) = b i
      have e : push (pack f) (cls a) = cls c := Quotient.sound (.symm _ _ (.rel _ _ ha) : MotMappingCopowers.Rel _ _)
      rw [← pushPack,e]
      exact Quotient.out_eq _
  · intro t
    obtain ⟨b,hb⟩ := (t (tuple X)).2 (fun i => cls (coord X i))
    let g := b.out
    have eg : cls g = b := Quotient.out_eq _
    have r : cls (g ≫ pack f) = cls (𝟙 (tuple X)) := by
      change push (pack f) (cls g) = _
      apply classExt
      intro i
      rw [pushPack,eg]
      exact congrFun hb i
    have l : cls (pack f ≫ g) = cls (𝟙 A) := by
      apply (t A).1
      funext i
      change push (f i) (push g (cls (pack f))) = push (f i) (cls (𝟙 A))
      rw [← pushPack, push_comp g]
      have e : push (g ≫ pack f) (cls (pack f)) = cls (pack f) := by
        change cls (pack f ≫ g ≫ pack f) = _
        simpa only [Category.comp_id] using
          (show cls (pack f ≫ g ≫ pack f) = cls (pack f ≫ 𝟙 _) from
            Quotient.sound (preRel _ (Quotient.exact r)))
      rw [e]
      exact congrArg cls (Category.id_comp (f i)).symm
    exact isoOfInverse _ g (Quotient.exact l) (Quotient.exact r)

abbrev L (n : ℕ) := Listing (⟨n⟩ : PointedArity.{u+2})
variable (p : K n ⟶ C) (x : Vertex C) {D E F : L.{u} n}
abbrev obj (D : L.{u} n) : Vertex C := p.app (op ⦋0⦌) (nerveEquiv.symm D)
abbrev edge (f : D ⟶ E) := Named (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ p)
abbrev space (D : L.{u} n) := mappingSpace x (obj p D)

lemma ends (f : D ⟶ E) :
    (src C).app _ (edge p f) = obj p D ∧ (tgt C).app _ (edge p f) = obj p E := by
  have aux (i : Fin 2) :
      (evalAt C 1 i).app _ (edge p f) = p.app _ ((K n).δ i.rev (nerve.edgeMk f).edge) := by
    unfold edge
    rw [← namedPost]
    have k := ev (name (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) p i
    rw [edgeEndpoint,SSet.const_comp] at k
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app k (op ⦋0⦌)) PUnit.unit).trans (constVertex _ _)
  exact ⟨(aux 0).trans (congrArg _ (nerve.edgeMk f).src_eq),
    (aux 1).trans (congrArg _ (nerve.edgeMk f).tgt_eq)⟩

open Based.Triangle
lemma edgeComp (f : D ⟶ E) (g : E ⟶ F) :
    Composite (SSet.const (X := T) (edge p f)) (SSet.const (edge p g))
      (SSet.const (edge p (f ≫ g))) := by
  refine ⟨SSet.const (Named (SSet.yonedaEquiv.symm
    (show (K n) _⦋2⦌ from ComposableArrows.mk₂ f g) ≫ p)),?_,?_,?_⟩
  all_goals rw [SSet.const_comp,edgeRestriction,namedPre,← Category.assoc]
  · erw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,nerve.δ₂_mk₂_eq]; rfl
  · erw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,nerve.δ₀_mk₂_eq]; rfl
  · erw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,nerve.δ₁_mk₂_eq]; rfl

variable [C.Quasicategory]

lemma existsMap (f : D ⟶ E) :
    ∃ a : space p x D ⟶ space p x E,
      Composite (forgetEndpoints x (obj p D)) (SSet.const (edge p f)) (a ≫ forgetEndpoints _ _) := by
  let b := forgetEndpoints x (obj p D)
  have h := mem (𝟙 (space p x D))
  rw [Category.id_comp] at h
  obtain ⟨z,l,r⟩ := Comparison.compose b (SSet.const (edge p f))
    (by rw [SSet.const_comp,(ends p f).1]; exact h.2)
  let a := restrictTo (z ≫ edgeRestriction C 1) (x := x) (y := obj p E)
    (by rw [(faceEnds z).1,l]; exact h.1)
    (by rw [(faceEnds z).2.1,r,SSet.const_comp,(ends p f).2])
  exact ⟨a,z,l,r,rfl⟩

def map (f : D ⟶ E) := (existsMap p x f).choose
lemma triangle (f : D ⟶ E) :
    Composite (forgetEndpoints x (obj p D)) (SSet.const (edge p f))
      (map p x f ≫ forgetEndpoints _ _) := (existsMap p x f).choose_spec

abbrev points (T : SSet.{u+1}) (D : L.{u} n) := Classes T (space p x D)
abbrev send (f : D ⟶ E) : points p x T D → points p x T E := push (map p x f)

lemma send_comp (f : D ⟶ E) (g : E ⟶ F) (a : points p x T D) :
    send p x g (send p x f a) = send p x (f ≫ g) a := by
  unfold send
  rw [push_comp]
  have k := (triangle p x g).pre (map p x f)
  rw [SSet.comp_const,← Category.assoc] at k
  have h := sameComp (assocR (triangle p x f) (edgeComp p f g) k) (triangle p x (f ≫ g))
  induction a using Quotient.inductionOn with
  | _ a => exact Quotient.sound (preRel a h)

lemma send_id (a : points p x T D) : send p x (𝟙 D) a = a := by
  have e : edge p (𝟙 D) = frozen Δ[1] (obj p D) := by
    rw [edge,nerve.edgeMk_id,frozen,diagonalNamed]
    have h : SSet.yonedaEquiv.symm ((K n).σ 0 (nerveEquiv.symm D)) =
        SSet.const (nerveEquiv.symm D) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; rfl
    erw [h,SSet.const_comp]
    rfl
  have k := triangle p x (𝟙 D)
  rw [e,show SSet.const (X := space p x D) (frozen Δ[1] (obj p D)) =
      still (SSet.const (obj p D)) by
    have v : (still (𝟙 C)).app _ (obj p D) = frozen Δ[1] (obj p D) := stillVertex _ _
    rw [← v,← SSet.const_comp,stillPre,Category.comp_id]] at k
  have h := sameComp k (Based.Triangle.identity x (obj p D)).2
  induction a using Quotient.inductionOn with
  | _ a =>
    have l := preRel a h
    rw [Category.comp_id] at l
    exact Quotient.sound l

lemma terminalEq (ht : Terminal (obj p (nil _))) (a b : points p x T (nil _)) : a = b := by
  have := mappingKan x (obj p (nil _))
  have := unitKan.{u+1}
  have w : WeakEquivalence (toUnit (space p x (nil _))) := by
    apply (MotKan.weakIso _).mpr
    apply MotKan.trivialIso
    apply (MotKan.boundary _).mp
    intro d
    constructor
    intro f g sq
    obtain ⟨k,hk⟩ := ht x d f
    exact ⟨⟨k,hk,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      apply detect _ w
      rw [SemiCartesianMonoidalCategory.toUnit_unique (a ≫ _) (b ≫ _)]
      exact .refl _

variable {Y : Fin m → L.{u} n}
def Simultaneous (D : L.{u} n) (a b : Fin m → Vertex C) (e : Fin m → Vertex (Arr C)) : Prop :=
  ∃ h : space p x D ⟶ tuple (fun i => mappingSpace (a i) (b i)),
    WeakEquivalence h ∧ ∀ i, Composite (forgetEndpoints x (obj p D)) (SSet.const (e i))
      (h ≫ coord _ i ≫ forgetEndpoints _ _)

lemma simultaneous_iff (f : ∀ i, D ⟶ Y i) :
    Simultaneous p x D (fun _ => x) (fun i => obj p (Y i)) (fun i => edge p (f i)) ↔
      Tests (X := fun i => space p x (Y i)) (fun i => map p x (f i)) := by
  have := mappingKan x (obj p D)
  have h := fun i => mappingKan x (obj p (Y i))
  constructor
  · rintro ⟨e,w,c⟩
    let g := fun i => e ≫ coord (fun j => space p x (Y j)) i
    have k : pack g = e := tuple_ext fun i => rfl
    have t := (weak_iff h g).mp (by rwa [k])
    intro T
    have l (a : points p x T D) (i : Fin m) :
        push (map p x (f i)) a = push (g i) a := by
      have v := c i
      rw [← Category.assoc] at v
      have r := sameComp (triangle p x (f i)) v
      induction a using Quotient.inductionOn with
      | _ a => exact Quotient.sound (preRel a r)
    convert t T using 1
    exact funext fun a => funext (l a)
  · intro t
    exact ⟨_,(weak_iff h _).mpr t,fun i => triangle p x (f i)⟩

abbrev atomObj (k : Fin n) : L.{u} n := single (inert.{u+2} n k)
abbrev whole (n : ℕ) : L.{u} n := atoms _
lemma inputTests (hp : ProductTest n p) :
    Tests (X := fun k => space p x (atomObj k)) (fun k => map p x (projectAtom k)) := by
  apply (simultaneous_iff p x (Y := atomObj) projectAtom).mp
  have ha : (fun _ : Fin n => x) =
      fun k => (readAt C k).app _ ((diagonal (productIndex n) C).app _ x) := by
    funext k; rw [readAt,diagonalNamed,evalNamed,constVertex]
  have hb : (fun k : Fin n => obj p (atomObj k)) =
      fun k => (readAt C k).app _ (Named (productObjects n ≫ p)) := by
    funext k; rw [readAt,evalNamed]; rfl
  rw [ha,hb]
  obtain ⟨e,w,h⟩ := (coordinates_iff p).mp hp x
  refine ⟨e,w,fun k => ?_⟩
  obtain ⟨z,l,r,d⟩ := h k
  refine ⟨z,r,?_,d⟩
  rw [l]
  exact congrArg SSet.const (namedPost (SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom k)).edge) p)

lemma outputFan (f : ∀ i, D ⟶ Y i)
    (ht : ∀ x, Tests (X := fun i => space p x (Y i)) (fun i => map p x (f i))) :
    FiniteFan (obj p D) (fun i => obj p (Y i)) (fun i => edge p (f i)) := by
  let G := productFamily fun i => SSet.const (obj p (Y i))
  let R := productFamily fun i => SSet.const (edge p (f i))
  have s : R ≫ src C = SSet.const (obj p D) := by
    ext l i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((SSet.const_comp (X := pt) (edge p (f i.down)) (src C)).trans
        (congrArg SSet.const (ends p (f i.down)).1)) l) PUnit.unit
  have t : R ≫ tgt C = G := by
    ext l i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((SSet.const_comp (X := pt) (edge p (f i.down)) (tgt C)).trans
        (congrArg SSet.const (ends p (f i.down)).2)) l) PUnit.unit
  let c : Vertex (cones G) := ⟨(obj p D,Named (turn R)),by
    apply Prod.ext
    · change (diagonal _ C).app _ _ = (evalAt _ 1 0).app _ (Named (turn R))
      rw [turnEndpoint,show R ≫ evalAt C 1 0 = _ from s,diagonalNamed]
    · change (fixedDiagram _).app _ _ = (evalAt _ 1 1).app _ (Named (turn R))
      rw [turnEndpoint,show R ≫ evalAt C 1 1 = _ from t]
      rfl⟩
  refine ⟨c,rfl,?_,(isLimit_iff G c).mpr ?_⟩
  · change turn (unname (Named (turn R))) = R
    rw [unnameNamed,turnTwice]
  intro x
  have h := (simultaneous_iff p x f).mpr (ht x)
  have ha : (fun _ : Fin m => x) =
      fun k => (readAt C k).app _ ((diagonal (productIndex m) C).app _ x) := by
    funext k; rw [readAt,diagonalNamed,evalNamed,constVertex]
  have hb : (fun k => obj p (Y k)) =
      fun k => (readAt C k).app _ (Named G) := by
    funext k; rw [readAt,evalNamed]; exact (constVertex (obj p (Y k)) (show Vertex pt from PUnit.unit)).symm
  rw [ha,hb] at h
  obtain ⟨e,we,hh⟩ := h
  unfold Composite at hh
  choose z r l d using hh
  let I := mappingIso ((diagonal (productIndex m) C).app _ x) (Named G)
  refine ⟨_,bundle z,weakPostIso we I.symm,?_,?_,?_⟩
  · apply bundle_ext
    intro i
    rw [← postFace,bundle_read,l,SSet.const_comp]
    change _ = SSet.const (((ihom Δ[1]).map (readAt C i)).app _ (Named (turn R)))
    rw [namedPost,readAt,← turnAt,turnTwice]
    exact congrArg SSet.const (constVertex (edge p (f i)) (show Vertex pt from PUnit.unit)).symm
  · apply bundle_ext
    intro i
    rw [← postFace,bundle_read,r]
    change _ = (_ ≫ act _) ≫ act _
    rw [actComp,readAt,diagEval,act,CategoryTheory.Functor.map_id,Category.comp_id]
  · apply bundle_ext
    intro i
    rw [← postFace,bundle_read,d,Category.assoc,Category.assoc]
    exact congrArg (fun a => e ≫ a) (merge_read _ _ i).symm

omit [C.Quasicategory] in
lemma retained (q : whole n ⟶ D) (i : D ⟶ whole n)
    {U : Set (Fin n)} (h : ∀ t, (q ≫ i).run t = U ∩ t) {k : Fin n} (hk : k ∈ U) :
    (q ≫ i) ≫ projectAtom k = projectAtom k := by
  apply Operation.ext
  funext t
  change { v : Fin 1 | k ∈ (q ≫ i).run t } = { v : Fin 1 | k ∈ t }
  rw [h]
  ext; simp [hk]

omit [C.Quasicategory] in
lemma dropped (q : whole n ⟶ D) (i : D ⟶ whole n)
    {U : Set (Fin n)} (h : ∀ t, (q ≫ i).run t = U ∩ t) {k : Fin n} (hk : k ∉ U) :
    (q ≫ i) ≫ projectAtom k = zero _ (nil _) ≫ zero _ _ := by
  apply Operation.ext
  funext t
  change { v : Fin 1 | k ∈ (q ≫ i).run t } = ∅
  rw [h]
  ext; simp [hk]

lemma supportedExt (hp : ProductTest n p) (ht : Terminal (obj p (nil _)))
    (q : whole n ⟶ D) (i : D ⟶ whole n) (e : i ≫ q = 𝟙 D)
    {U : Set (Fin n)} (h : ∀ t, (q ≫ i).run t = U ∩ t)
    (a b : points p x T D)
    (l : ∀ k ∈ U, send p x (projectAtom k) (send p x i a) =
      send p x (projectAtom k) (send p x i b)) : a = b := by
  have eq : send p x i a = send p x i b := by
    apply (inputTests p x hp T).1
    funext k
    by_cases hk : k ∈ U
    · exact l k hk
    have v (z : points p x T D) : send p x (projectAtom k) (send p x i z) =
        send p x (zero (nil _) (atomObj k)) (send p x (zero _ (nil _)) (send p x i z)) := by
      rw [send_comp p x (zero _ _) (zero _ _),← dropped q i h hk,
        ← send_comp,← send_comp p x q i,send_comp p x i q,e,send_id]
    exact (v a).trans ((congrArg _ (terminalEq p x ht _ _)).trans (v b).symm)
  have z := congrArg (send p x q) eq
  rwa [send_comp,send_comp,e,send_id,send_id] at z

lemma recover (q : whole n ⟶ D) (i : D ⟶ whole n)
    {U : Set (Fin n)} (h : ∀ t, (q ≫ i).run t = U ∩ t)
    (k : Fin n) (hk : k ∈ U) (a : points p x T (whole n)) :
    send p x (projectAtom k) (send p x i (send p x q a)) =
      send p x (projectAtom k) a := by
  rw [send_comp p x q i,send_comp,retained q i h hk]

end Cuts

open Cuts in
theorem cutFan : Expected.cutFan.{u} := by
  intro C inst n m hm p ht hp S dis U union D E q i r j iq jr qi rj
  apply outputFan p (Y := E) (fun b => i ≫ r b)
  intro x T
  constructor
  · intro a b e
    apply supportedExt p x hp ht q i iq qi a b
    intro k hk
    rw [union,Set.mem_iUnion] at hk
    obtain ⟨c,hc⟩ := hk
    have v : send p x (i ≫ r c) a = send p x (i ≫ r c) b := congrFun e c
    rw [← send_comp,← send_comp] at v
    rw [← recover p x (r c) (j c) (rj c) k hc (send p x i a),v,
      recover p x (r c) (j c) (rj c) k hc]
  · intro a
    classical
    have owner (k : Fin n) : ∃ b : Fin m, ∀ c : Fin m, k ∈ S c → b = c := by
      by_cases h : ∃ c, k ∈ S c
      · obtain ⟨b,hb⟩ := h
        refine ⟨b,fun c hc => ?_⟩
        by_contra ne
        exact Set.disjoint_left.mp (dis ne) hb hc
      · exact ⟨⟨0,by omega⟩,fun c hc => (h ⟨c,hc⟩).elim⟩
    choose b hb using owner
    obtain ⟨z,hz⟩ := (inputTests p x hp T).2
      (fun k => send p x (projectAtom k) (send p x (j (b k)) (a (b k))))
    refine ⟨send p x q z,funext fun c => ?_⟩
    change send p x (i ≫ r c) (send p x q z) = a c
    apply supportedExt p x hp ht (r c) (j c) (jr c) (rj c)
    intro k hk
    have hu : k ∈ U := by rw [union]; exact Set.mem_iUnion.mpr ⟨c,hk⟩
    rw [← send_comp p x i (r c),recover p x (r c) (j c) (rj c) k hk,
      recover p x q i qi k hu]
    have l : send p x (projectAtom k) z =
        send p x (projectAtom k) (send p x (j (b k)) (a (b k))) := congrFun hz k
    rwa [hb k c hk] at l

end GeoVolumeTwo.Mot.Based.Blocks.Calculation
