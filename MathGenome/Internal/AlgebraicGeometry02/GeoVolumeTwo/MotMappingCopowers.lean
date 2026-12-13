import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCopowers
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
/-!
# Copowers of space-valued diagrams

For the constant diagram at X, represent the colimit leg up to homotopy
by a map g from A × X to its apex Y. The triangle comparison identifies
the universal map on components with precomposition by g. Testing at
A × X and Y produces a homotopy inverse, in the desired direction.
Finally evaluate one functor-category colimit at every vertex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotMappingCopowers
open GeoVolumeTwo.Mot Mot.Kan MotMappingCore MotKan MotMappingEnriched
open MotMappingExistence Crossing SSet
variable {A B C T : SSet.{u}}

/-- An elementary simplicial homotopy. We use its equivalence closure below. -/
def Step (a b : A ⟶ B) := ∃ H : A ⊗ Δ[1] ⟶ B, ι₀ ≫ H = a ∧ ι₁ ≫ H = b
abbrev Rel {A B : SSet.{u}} (a b : A ⟶ B) := Relation.EqvGen Step a b

lemma post {a b : A ⟶ B} (h : Rel a b) (p : B ⟶ C) : Rel (a ≫ p) (b ≫ p) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  | rel _ _ e =>
    obtain ⟨H,rfl,rfl⟩ := e
    exact .rel _ _ ⟨H ≫ p,(Category.assoc ..).symm,(Category.assoc ..).symm⟩

lemma preRel (p : T ⟶ A) {a b : A ⟶ B} (h : Rel a b) : Rel (p ≫ a) (p ≫ b) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  | rel _ _ e =>
    obtain ⟨H,rfl,rfl⟩ := e
    exact .rel _ _ ⟨(p ▷ _) ≫ H,by rw [ι₀_comp_assoc],by rw [ι₁_comp_assoc]⟩

open HomotopicalAlgebra in
lemma moveIso [A.KanComplex] [B.KanComplex] {a b : A ⟶ B} (h : Rel a b) :
    SphereIso a ↔ SphereIso b := by
  induction h with
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel _ _ e =>
    obtain ⟨H,rfl,rfl⟩ := e
    let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
        (fibrations SSet.{u}) := factorization
    let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
    let q := F.factorizationData H
    have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
    have : q.Z.KanComplex := isFibrant_of_fibration q.p
    have aux (i : Fin 2) : SphereIso (endpoint A i ≫ H) ↔ Trivial q.p := by
      have w := anodyneExtensions.comp_mem _ _ (endpoint_anodyne A i) q.hi
      conv_lhs => rw [← q.fac,← Category.assoc]
      exact ⟨liftComposite _ _ w,fun k => (anodyneIso _ w).comp (trivialIso _ k)⟩
    exact (aux 0).trans (aux 1).symm

lemma isoOfInverse [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (g : B ⟶ A)
    (h : Rel (f ≫ g) (𝟙 A)) (k : Rel (g ≫ f) (𝟙 B)) : Mot.WeakEquivalence f := by
  have i := (moveIso h).mpr (anodyneIso _ (anodyneExtensions.of_isIso _))
  have j := (moveIso k).mpr (anodyneIso _ (anodyneExtensions.of_isIso _))
  apply (weakIso f).mpr
  constructor
  · have a := i.1
    have b := j.1
    rw [compZero] at a b
    exact ⟨Function.Injective.of_comp a.1,Function.Surjective.of_comp b.2⟩
  intro n x
  have a := i.2 n x
  have b := j.2 n (f.app _ x)
  rw [groupComp] at a b
  refine ⟨Function.Injective.of_comp a.1,fun y => ?_⟩
  obtain ⟨z,hz⟩ := a.2 (onGroup g (n+1) (f.app _ x) y)
  exact ⟨z,Function.Injective.of_comp b.1 hz⟩

lemma rimMono (T : SSet.{u}) : Mono (T ◁ ∂Δ[1].ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y e
  have h := congrArg Prod.fst e
  have k := congrArg Prod.snd e
  exact Prod.ext h (Subtype.ext k)

open HomotopicalAlgebra Limits in
lemma inverse [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (h : Mot.WeakEquivalence f) :
    ∃ r : B ⟶ A, Step (𝟙 B) (r ≫ f) ∧ Step (𝟙 A) (f ≫ r) := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData f
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have ht := liftComposite q.i q.p q.hi (by rw [q.fac]; exact (weakIso f).mp h)
  have : HasLiftingProperty (initial.to B) q.p :=
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  let s : CommSq (initial.to _) (initial.to B) q.p (𝟙 B) := ⟨by simp⟩
  obtain ⟨r,H,e,l,k,_⟩ := deform q.i q.hi
  refine ⟨s.lift ≫ r,⟨(s.lift ▷ _) ≫ H ≫ q.p,?_,?_⟩,?_⟩
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,l,Category.id_comp,s.fac_right]
  · rw [ι₁_comp_assoc,← Category.assoc ι₁,k,Category.assoc,Category.assoc,q.fac]
  have := rimMono A
  have : HasLiftingProperty (A ◁ ∂Δ[1].ι) q.p :=
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  let w : CommSq (both q.i (f ≫ s.lift)) (A ◁ ∂Δ[1].ι) q.p (fst _ _ ≫ f) :=
    ⟨by
      apply both_ext
      · exact q.fac
      · change (f ≫ s.lift) ≫ q.p = f
        rw [Category.assoc,s.fac_right,Category.comp_id]⟩
  exact ⟨w.lift ≫ r,by rw [← Category.assoc]; exact
    (congrArg (fun t => (ins A 0 ≫ t) ≫ r) w.fac_left).trans e,
    by rw [← Category.assoc]; exact congrArg (fun t => (ins A 1 ≫ t) ≫ r) w.fac_left⟩

lemma onto [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (h : Mot.WeakEquivalence f)
    (b : T ⟶ B) : ∃ a, Step b (a ≫ f) := by
  obtain ⟨r,⟨H,l,k⟩,_⟩ := inverse f h
  exact ⟨b ≫ r,(b ▷ _) ≫ H,by rw [ι₀_comp_assoc,l,Category.comp_id],
    by rw [ι₁_comp_assoc,k,Category.assoc]⟩

lemma detect [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (h : Mot.WeakEquivalence f)
    {a b : T ⟶ A} (w : Rel (a ≫ f) (b ≫ f)) : Rel a b := by
  obtain ⟨r,_,l⟩ := inverse f h
  have z (p : T ⟶ A) : Rel p ((p ≫ f) ≫ r) := by
    rw [Category.assoc]
    simpa only [Category.comp_id] using preRel p (.rel _ _ l)
  exact .trans _ _ _ (z a) (.trans _ _ _ (post w r) (.symm _ _ (z b)))

open Pointwise Comparison MappingUniversal

/-- Deform the first side while keeping the second fixed, and compare the diagonals. -/
lemma compareTriangles [C.Quasicategory] {x y : Vertex C}
    {a b : T ⟶ mappingSpace x y} (u v : T ⟶ Tri C)
    (d : u ≫ edgeRestriction C 1 = a ≫ forgetEndpoints _ _)
    (e : v ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _)
    (r : u ≫ edgeRestriction C 0 = v ≫ edgeRestriction C 0)
    (L : T ⊗ Δ[1] ⟶ Arr C) (l : ι₀ ≫ L = u ≫ edgeRestriction C 2)
    (k : ι₁ ≫ L = v ≫ edgeRestriction C 2)
    (s : L ≫ src C = SSet.const x)
    (t : L ≫ tgt C = fst _ _ ≫ u ≫ edgeRestriction C 0 ≫ src C) : Rel a b := by
  have := rimMono T
  obtain ⟨z,h,g,j⟩ := liftSpine (T ◁ ∂Δ[1].ι) L (fst _ _ ≫ u ≫ edgeRestriction C 0)
    (both u v) (by rw [Category.assoc,Category.assoc,t])
    (both_ext l.symm k.symm) (both_ext rfl r.symm)
  let H := restrictTo (z ≫ edgeRestriction C 1)
    (by rw [(faceEnds z).1,h,s] : _ = SSet.const x)
    (by rw [(faceEnds z).2.1,g,Category.assoc,Category.assoc,← Category.assoc u,
      r,← (faceEnds v).2.1,e,(MappingUniversal.mem b).2,comp_const] :
        _ = SSet.const y)
  have j₀ : ι₀ ≫ z = u := congrArg (ins T 0 ≫ ·) j
  have j₁ : ι₁ ≫ z = v := congrArg (ins T 1 ≫ ·) j
  refine .rel _ _ ⟨H,mapExt ?_,mapExt ?_⟩
  · rw [Category.assoc]; exact (Category.assoc _ z _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 1) j₀).trans d)
  · rw [Category.assoc]; exact (Category.assoc _ z _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 1) j₁).trans e)

lemma relMap {D E : SSet.{v}} (p : (A ⟶ B) → (D ⟶ E))
    (w : ∀ a b, Step a b → Step (p a) (p b)) {a b} (h : Rel a b) : Rel (p a) (p b) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  | rel a b e => exact .rel _ _ (w a b e)

open MotMappingColimits (transpose evaluate evaluate_transpose evaluate_inj lowerProd raiseProd)
variable {X Y Z : Space.{u}} {P K : SSet.{u+1}}

def point (X Y : Space.{u}) (q : X.val ⟶ Y.val) : Coend.pt ⟶ lifted X Y :=
  transpose (X := X) (Y := Y) (snd _ _ ≫ SSet.uliftFunctor.map q)

def param (A : SSet.{u}) (X Y : Space.{u}) (q : A ⊗ X.val ⟶ Y.val) : up A ⟶ lifted X Y :=
  transpose (X := X) (Y := Y) (raiseProd q)

lemma point_surj (f : Coend.pt ⟶ lifted X Y) : ∃ q, point X Y q = f := by
  refine ⟨Coend.lowerMap ((λ_ _).inv ≫ evaluate f),evaluate_inj ?_⟩
  rw [point,evaluate_transpose]
  rfl

lemma param_surj (f : up A ⟶ lifted X Y) : ∃ q, param A X Y q = f := by
  refine ⟨lowerProd (evaluate f),evaluate_inj ?_⟩
  rw [param,evaluate_transpose]
  rfl

def dropInterval (H : up A ⊗ Δ[1] ⟶ up B) : A ⊗ Δ[1] ⟶ B where
  app _ := ↾fun z => (H.app _ (⟨z.1⟩,⟨z.2.down⟩)).down
  naturality := by
    intro m n f
    ext z
    let x : (up A ⊗ Δ[1]).obj m := (⟨z.1⟩,⟨z.2.down⟩)
    exact congrArg ULift.down (NatTrans.naturality_apply H f x)

def addInterval (H : A ⊗ Δ[1] ⟶ B) : up A ⊗ Δ[1] ⟶ up B where
  app _ := ↾fun z => ⟨H.app _ (z.1.down,⟨z.2.down⟩)⟩
  naturality := by
    intro m n f
    ext z
    let x : (A ⊗ Δ[1]).obj m := (z.1.down,⟨z.2.down⟩)
    exact congrArg ULift.up (NatTrans.naturality_apply H f x)

def interchange (P Q : SSet.{u}) : (P ⊗ Q) ⊗ Δ[1] ⟶ (P ⊗ Δ[1]) ⊗ Q where
  app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
  naturality := by intros; rfl

lemma evalRel {a b : P ⟶ lifted X Y} (h : Rel a b) : Rel (evaluate a) (evaluate b) := by
  refine relMap (fun f : P ⟶ lifted X Y => evaluate f) ?_ h
  rintro _ _ ⟨H,rfl,rfl⟩
  exact ⟨interchange _ _ ≫ evaluate H,rfl,rfl⟩

lemma lowerRel {a b : up A ⟶ up B} (h : Rel a b) : Rel (Coend.lowerMap a) (Coend.lowerMap b) := by
  refine relMap Coend.lowerMap ?_ h
  rintro _ _ ⟨H,rfl,rfl⟩
  exact ⟨dropInterval H,rfl,rfl⟩

lemma point_detect {a b : X.val ⟶ Y.val} (h : Rel (point X Y a) (point X Y b)) : Rel a b := by
  have w := evalRel h
  rw [point,point,evaluate_transpose,evaluate_transpose] at w
  exact lowerRel (preRel (λ_ (up X.val)).inv w)

def splitProd (A B : SSet.{u}) : up (A ⊗ B) ⟶ up A ⊗ up B where
  app _ := ↾fun z => (⟨z.down.1⟩,⟨z.down.2⟩)
  naturality := by intros; rfl

lemma param_detect {a b : A ⊗ X.val ⟶ Y.val} (h : Rel (param A X Y a) (param A X Y b)) :
    Rel a b := by
  have w := evalRel h
  rw [param,param,evaluate_transpose,evaluate_transpose] at w
  exact lowerRel (preRel (splitProd A X.val) w)

def mergeProd (A B : SSet.{u}) : up A ⊗ up B ⟶ up (A ⊗ B) where
  app _ := ↾fun z => ⟨(z.1.down,z.2.down)⟩
  naturality := by intros; rfl

def switchLast (P Q : SSet.{u}) : (P ⊗ Δ[1]) ⊗ Q ⟶ (P ⊗ Q) ⊗ Δ[1] where
  app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
  naturality := by intros; rfl

lemma param_rel {a b : A ⊗ X.val ⟶ Y.val} (h : Rel a b) :
    Rel (param A X Y a) (param A X Y b) := by
  refine relMap (param A X Y) ?_ h
  rintro _ _ ⟨H,rfl,rfl⟩
  let p := switchLast (up A) (up X.val) ≫ (mergeProd _ _ ▷ _) ≫ addInterval H
  refine ⟨transpose (X := X) (Y := Y) p,evaluate_inj ?_,evaluate_inj ?_⟩
  · change (ι₀ ▷ _) ≫ evaluate (transpose (X := X) (Y := Y) p) = _
    rw [param,evaluate_transpose,evaluate_transpose]; rfl
  · change (ι₁ ▷ _) ≫ evaluate (transpose (X := X) (Y := Y) p) = _
    rw [param,evaluate_transpose,evaluate_transpose]; rfl

abbrev Legs (K : SSet.{u+1}) (X Y : Space.{u}) :=
  mappingSpace (Named (fixed K X)) (Named (fixed K Y))

def flatten (K P : SSet.{u+1}) (X Y : Space.{u}) :
    (P ⟶ Legs K X Y) ≃ (K ⊗ P ⟶ mappingSpace (vertex X) (vertex Y)) :=
  (prismEquiv P _ _).trans (constantPrism K P (vertex X) (vertex Y))

lemma flat_change {R : SSet.{u+1}} (i : R ⟶ P) (a : P ⟶ Legs K X Y) :
    flatten K R X Y (i ≫ a) = (K ◁ i) ≫ flatten K P X Y a := by
  apply mapExt
  let r := a ≫ forgetEndpoints _ _
  change curry (swap K R ≫ uncurry (uncurry (i ≫ r))) =
    (K ◁ i) ≫ curry (swap K P ≫ uncurry (uncurry r))
  rw [uncurry_natural_left,uncurry_natural_left,← curry_natural_left]
  rfl

def unroll (K : SSet.{u+1}) (X Y : Space.{u}) :
    (Coend.pt ⟶ Legs K X Y) ≃ (K ⟶ mappingSpace (vertex X) (vertex Y)) where
  toFun a := (ρ_ K).inv ≫ flatten K _ X Y a
  invFun b := (flatten K _ X Y).symm ((ρ_ K).hom ≫ b)
  left_inv a := by dsimp only; rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp,Equiv.symm_apply_apply]
  right_inv b := by dsimp only; rw [Equiv.apply_symm_apply,Iso.inv_hom_id_assoc]

lemma roll_step {a b : Coend.pt ⟶ Legs K X Y} :
    Step a b ↔ Step (unroll K X Y a) (unroll K X Y b) := by
  constructor
  · rintro ⟨H,rfl,rfl⟩
    refine ⟨((ρ_ K).inv ▷ _) ≫ (α_ K Coend.pt _).hom ≫ flatten K _ X Y H,?_,?_⟩
    · change _ = (ρ_ K).inv ≫ flatten K _ X Y (ι₀ ≫ H)
      rw [flat_change]; rfl
    · change _ = (ρ_ K).inv ≫ flatten K _ X Y (ι₁ ≫ H)
      rw [flat_change]; rfl
  · rintro ⟨H,h,k⟩
    let p : K ⊗ (Coend.pt ⊗ Δ[1]) ⟶ K ⊗ Δ[1] := (α_ _ _ _).inv ≫ ((ρ_ K).hom ▷ _)
    refine ⟨(flatten K _ X Y).symm (p ≫ H),(unroll K X Y).injective ?_,
      (unroll K X Y).injective ?_⟩
    · change (ρ_ K).inv ≫ flatten K _ X Y (ι₀ ≫ _) = _
      rw [flat_change,Equiv.apply_symm_apply]; exact h
    · change (ρ_ K).inv ≫ flatten K _ X Y (ι₁ ≫ _) = _
      rw [flat_change,Equiv.apply_symm_apply]; exact k

lemma roll_rel {a b : Coend.pt ⟶ Legs K X Y} :
    Rel a b ↔ Rel (unroll K X Y a) (unroll K X Y b) := by
  refine ⟨relMap _ (fun _ _ => roll_step.mp),fun h => ?_⟩
  have w := relMap (unroll K X Y).symm (fun a b e => roll_step.mpr (by simpa using e)) h
  simpa using w

lemma reverseWeak (X Y : Space.{u}) :
    Mot.WeakEquivalence (reverse (vertex X) (vertex Y)) := by
  have := liftedKan ((vertex X).ob 0) ((vertex Y).ob 0)
  have := kan (vertex X) (vertex Y)
  exact weak_of_boundary _ (Resolution.reverse_test _ _)

def rect (A : SSet.{u}) (X Y : Space.{u}) (g : A ⊗ X.val ⟶ Y.val) :=
  (unroll (up A) X Y).symm (param A X Y g ≫ reverse (vertex X) (vertex Y))

lemma rect_surj (p : Coend.pt ⟶ Legs (up A) X Y) : ∃ g, Step p (rect A X Y g) := by
  have := liftedKan ((vertex X).ob 0) ((vertex Y).ob 0)
  have := kan (vertex X) (vertex Y)
  obtain ⟨a,ha⟩ := onto _ (reverseWeak X Y) (unroll _ _ _ p)
  obtain ⟨g,rfl⟩ := param_surj (X := X) (Y := Y) a
  exact ⟨g,roll_step.mpr (by rw [rect,Equiv.apply_symm_apply]; exact ha)⟩

lemma rect_rel {a b : A ⊗ X.val ⟶ Y.val} :
    Rel (rect A X Y a) (rect A X Y b) ↔ Rel a b := by
  have := liftedKan ((vertex X).ob 0) ((vertex Y).ob 0)
  have := kan (vertex X) (vertex Y)
  rw [roll_rel,rect,rect,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨fun e => param_detect (detect _ (reverseWeak X Y) e),fun h => post (param_rel h) _⟩

abbrev turn {n : SimplexCategory} (z : At K P n) : At P K n := (z.2.2,z.2.1,z.1)

/-- Exchange the diagram variable and the parameter for two constant diagrams. -/
def rotate (D : Bridge (fixed P X) (fixed P Y) K) :
    Bridge (fixed K X) (fixed K Y) P where
  send z _ _ _ _ h i j := D.send (turn z) h i j
  nat z _ _ _ _ h i j _ f := D.nat (turn z) h i j f
  reindex z _ f _ _ _ _ h i j := D.reindex (turn z) f h i j
  before z _ _ _ _ _ _ _ h g d w i j k := D.before (turn z) h g d w i j k
  after z _ _ _ _ _ _ _ h g d w i j k := D.after (turn z) h g d w i j k

def grid (X Y : Space.{u}) (p : K ⊗ up X.val ⟶ up Y.val) :
    Bridge (fixed K X) (fixed K Y) Coend.pt :=
  rotate (((identBridge Coend.pt X).change (toUnit K)).post p)

lemma postChange (D : Bridge (fixed K X) (fixed K Y) Coend.pt) (f : P ⟶ lifted Y Z) :
    (postcompose D Z).change f = (D.change (toUnit P)).post (evaluate f) := by
  apply Bridge.ext
  intro n z a b m s h i j x
  have e : stamp (baseChange f z) h i = f.app _ (stamp z h i) :=
    (NatTrans.naturality_apply f (lastLower (label z) h i).op z.2.2).symm
  dsimp only [Bridge.change,postcompose,Bridge.post]
  rw [e]; rfl

lemma grid_flat (p : K ⟶ lifted X Y) :
    unroll K X Y (maps _ _ _ (grid X Y (evaluate p))) = p ≫ reverse (vertex X) (vertex Y) := by
  rw [grid,← postChange]
  apply mapExt
  apply uncurry_injective
  let D := postcompose (identBridge Coend.pt X) Y
  change uncurry ((ρ_ K).inv ≫ curry (swap K Coend.pt ≫ uncurry (uncurry
    (curry (curry (encode (rotate (D.change p))).val))))) =
      uncurry (p ≫ curry (MotMappingEnriched.prism X Y))
  rw [uncurry_natural_left,uncurry_curry,uncurry_curry,uncurry_curry,
    uncurry_natural_left,uncurry_curry]
  ext m z
  let w : At Coend.pt K m.unop := (PUnit.unit,z.1,z.2)
  change (encode (D.change p)).val.app m w = _
  rw [encode_change]
  exact post_ident Y (X := X) (baseChange p w)

def boxLeg (A : SSet.{u}) (X Y : Space.{u}) (g : A ⊗ X.val ⟶ Y.val) :=
  grid X Y (raiseProd g)

lemma boxMap (g : A ⊗ X.val ⟶ Y.val) :
    maps _ _ _ (boxLeg A X Y g) = rect A X Y g := by
  apply (unroll _ _ _).injective
  rw [rect,Equiv.apply_symm_apply,← grid_flat,param,evaluate_transpose]
  rfl

/-- The coherent postcomposition formula agrees with ordinary composition on products. -/
lemma boxPost (g : A ⊗ X.val ⟶ Y.val) (q : Y.val ⟶ Z.val) :
    point Y Z q ≫ comparison (boxLeg A X Y g) Z = rect A X Z (g ≫ q) := by
  change point Y Z q ≫ maps _ _ _ (postcompose (boxLeg A X Y g) Z) = _
  rw [← maps_change,postChange,point,evaluate_transpose,← boxMap]
  apply congrArg (maps _ _ _)
  apply Bridge.ext
  intros
  rfl

lemma triangleAction (g : A ⊗ X.val ⟶ Y.val) (p : Coend.pt ⟶ Legs (up A) X Y)
    (hp : Step p (rect A X Y g))
    (e : lifted Y Z ⟶ Legs (up A) X Z)
    (u : lifted Y Z ⟶ Tri (Mapping (up A) Spaces))
    (l : u ≫ edgeRestriction _ 2 = toUnit _ ≫ p ≫ forgetEndpoints _ _)
    (r : u ≫ edgeRestriction _ 0 =
      reverse (vertex Y) (vertex Z) ≫ forgetEndpoints _ _ ≫ act (diagonal (up A) Spaces))
    (d : u ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _)
    (q : Y.val ⟶ Z.val) : Rel (point Y Z q ≫ e) (rect A X Z (g ≫ q)) := by
  have : Spaces.{u}.Quasicategory := spaces.1
  have : (Mapping (up A) Spaces.{u}).Quasicategory := exponentials.2 _ _
  obtain ⟨H,h,k⟩ := hp
  let D := boxLeg A X Y g
  let f := point Y Z q
  rw [← boxPost (Y := Y)]
  have b : f ≫ toUnit _ = 𝟙 Coend.pt := SemiCartesianMonoidalCategory.toUnit_unique _ _
  refine compareTriangles (f ≫ u) (f ≫ triangle D Z)
    (by rw [Category.assoc,d,Category.assoc])
    (by rw [Category.assoc,triangle_diag,Category.assoc])
    (by rw [Category.assoc,r,Category.assoc f,triangle_right])
    (H ≫ forgetEndpoints _ _) ?_ ?_ (MappingUniversal.mem H).1 ?_
  · rw [← Category.assoc,h,Category.assoc,l,← Category.assoc f,b,Category.id_comp]
  · rw [← Category.assoc,k,Category.assoc,triangle_bottom,← Category.assoc f,b,Category.id_comp,
      ← boxMap]
    rfl
  · rw [(MappingUniversal.mem H).2,Category.assoc f,← Category.assoc u,
      ← (faceEnds u).2.2,l,Category.assoc,(MappingUniversal.mem p).2,comp_const,comp_const,comp_const]

lemma legOf (c : Vertex (cocones (fixed K X))) (a : c.val.1 = vertex Y) :
    ∃ p : Coend.pt ⟶ Legs K X Y, p ≫ forgetEndpoints _ _ = SSet.const c.val.2 := by
  obtain ⟨s,t⟩ := barEnds c Coend.pt
  change SSet.const c.val.2 ≫ src _ = SSet.const c.val.1 ≫ fixedDiagram (fixed K X) at s
  change SSet.const c.val.2 ≫ tgt _ = SSet.const c.val.1 ≫ diagonal K Spaces at t
  conv at s => rhs; arg 2; rw [show fixedDiagram (fixed K X) = SSet.const (Named (fixed K X)) from
    (constName _ _).symm]
  rw [comp_const] at s
  erw [a,const_comp (vertex Y),diagonalNamed] at t
  exact ⟨restrictTo _ s t,rfl⟩

lemma legsKan (K : SSet.{u+1}) (X Z : Space.{u}) : (Legs K X Z).KanComplex := by
  have : Spaces.{u}.Quasicategory := spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := exponentials.2 _ _
  exact mappingKan _ _

def Represents (A : SSet.{u}) (X Y : Space.{u}) (g : A ⊗ X.val ⟶ Y.val) :=
  ∀ Z : Space.{u}, ∃ e : lifted Y Z ⟶ Legs (up A) X Z,
    Mot.WeakEquivalence e ∧
      ∀ q : Y.val ⟶ Z.val, Rel (point Y Z q ≫ e) (rect A X Z (g ≫ q))

lemma representsOfColimit (c : Vertex (cocones (fixed (up A) X)))
    (hc : IsColimit _ c) (a : c.val.1 = vertex Y) :
    ∃ g, Represents A X Y g := by
  have : Spaces.{u}.Quasicategory := spaces.1
  obtain ⟨p,hp⟩ := legOf c a
  obtain ⟨g,hg⟩ := rect_surj p
  refine ⟨g,fun Z => ?_⟩
  have w := (universalMaps _ (vertex Z)).1 c hc
  rw [apex,a,diagonalNamed] at w
  obtain ⟨e,u,he,l,r,d⟩ := w
  let v : lifted Y Z ⟶ mappingSpace (vertex Y) (vertex Z) := reverse (vertex Y) (vertex Z)
  have := liftedKan Y Z
  have := kan (vertex Y) (vertex Z)
  have := legsKan (up A) X Z
  refine ⟨v ≫ e,?_,triangleAction (Z := Z) g p hg (v ≫ e) (v ≫ u) ?_ ?_ ?_⟩
  · have h₁ : SphereIso (show lifted Y Z ⟶ mappingSpace (vertex Y) (vertex Z) from v) :=
      (weakIso _).mp (reverseWeak Y Z)
    have h₂ : SphereIso (show mappingSpace (vertex Y) (vertex Z) ⟶ Legs (up A) X Z from e) :=
      (weakIso _).mp he
    exact (weakIso _).mpr (h₁.comp h₂)
  · erw [Category.assoc,l,hp,comp_const]
  · erw [Category.assoc,r]; rfl
  · erw [Category.assoc,d,Category.assoc]

lemma Represents.surjective {g : A ⊗ X.val ⟶ Y.val} (h : Represents A X Y g)
    (Z : Space.{u}) (p : A ⊗ X.val ⟶ Z.val) :
    ∃ q : Y.val ⟶ Z.val, Rel p (g ≫ q) := by
  obtain ⟨e,he,w⟩ := h Z
  have := liftedKan Y Z
  have := legsKan (up A) X Z
  obtain ⟨a,ha⟩ := onto e he (rect A X Z p)
  obtain ⟨q,rfl⟩ := point_surj a
  exact ⟨q,rect_rel.mp (.trans _ _ _ (.rel _ _ ha) (w q))⟩

lemma Represents.injective {g : A ⊗ X.val ⟶ Y.val} (h : Represents A X Y g)
    (Z : Space.{u}) (p q : Y.val ⟶ Z.val) (t : Rel (g ≫ p) (g ≫ q)) : Rel p q := by
  obtain ⟨e,he,w⟩ := h Z
  have := liftedKan Y Z
  have := legsKan (up A) X Z
  exact point_detect (detect e he (.trans _ _ _ (w p)
    (.trans _ _ _ (rect_rel.mpr t) (.symm _ _ (w q)))))

lemma Represents.equivalence [A.KanComplex] {g : A ⊗ X.val ⟶ Y.val}
    (h : Represents A X Y g) :
    ∃ f : Y.val ⟶ A ⊗ X.val, Mot.WeakEquivalence f := by
  have : X.val.KanComplex := X.property
  have : Y.val.KanComplex := Y.property
  have : (A ⊗ X.val).KanComplex := productKan
  obtain ⟨f,w⟩ := h.surjective ⟨A ⊗ X.val,productKan⟩ (𝟙 _)
  refine ⟨f,isoOfInverse f g (h.injective Y _ _ ?_) (.symm _ _ w)⟩
  rw [← Category.assoc,Category.comp_id]
  have z := post w g
  rw [Category.id_comp] at z
  exact .symm _ _ z

lemma constantColimit [A.KanComplex] (x : Vertex Spaces.{u}) :
    ∀ c, IsColimit (SSet.const (X := up A) x) c →
      ∃ e : (c.val.1.ob 0).val ⟶ A ⊗ (x.ob 0).val, Mot.WeakEquivalence e := by
  rw [vertex_eq x]
  intro c hc
  obtain ⟨g,hg⟩ := representsOfColimit (A := A) (X := x.ob 0) (Y := c.val.1.ob 0)
    c hc (vertex_eq _)
  exact hg.equivalence

lemma smallIndex (A : SSet.{u}) : Small.{u} (up A).N := by
  let f : (up A).N → A.S := fun x => SSet.S.mk x.simplex.down
  apply small_of_injective (f := f)
  intro x y e
  apply (SSet.N.ext_iff _ _).mpr
  exact congrArg (fun z : A.S => SSet.S.mk (X := up A) (ULift.up z.simplex)) e

theorem copowers : MappingCopowers.Expected.copowers.{u} := by
  intro K hK A F
  have : A.val.KanComplex := A.property
  obtain ⟨_,col,ev⟩ := MotMappingPointwise.pointwise K hK
  let f := SSet.const (X := up A.val) F
  obtain ⟨c,hc⟩ := col _ (smallIndex A.val) f
  refine ⟨c,hc,fun k => ?_⟩
  obtain ⟨d,h,hd⟩ := ((ev _ (smallIndex A.val) f).2 c).mp hc k
  unfold MappingCopowers.objectSpace
  rw [← h.1]
  have aux (t : up A.val ⟶ Spaces.{u})
      (e : t = SSet.const ((MappingCore.evaluate _ k).app _ F)) :
      ∀ d, IsColimit t d → ∃ p : (d.val.1.ob 0).val ⟶
        A.val ⊗ (((MappingCore.evaluate _ k).app _ F).ob 0).val, Mot.WeakEquivalence p := by
    subst t
    exact constantColimit _
  exact aux _ (SSet.const_comp _ _) d hd

end GeoVolumeTwo.MotMappingCopowers
