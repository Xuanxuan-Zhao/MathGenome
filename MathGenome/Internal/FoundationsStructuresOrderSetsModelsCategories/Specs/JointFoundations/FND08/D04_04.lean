import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Whiskering
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OneSided
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OrdinaryAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentAlgebras

open CategoryTheory SSet
open JointFoundations.FND08
noncomputable section
namespace Specs.JointFoundations.FND08.D04_04
open Operadic Operators Ordinary SOp
universe u v w
/-- Change only the universe of colors. All operations, including nullaries,
and the three structure maps are literally the original ones. -/
def up (P : ColoredOperad.{v,u,w}) : ColoredOperad.{max u v,u,w} where
  Color := ULift.{u} P.Color
  Op x z := P.Op (ULift.down ∘ x) z.down
  reindex e _ _ f := P.reindex e f
  unit z := P.unit z.down
  subst g f := P.subst g f
  reindex_refl f := P.reindex_refl f
  reindex_trans e d _ _ f := P.reindex_trans e d f
  reindex_subst e d _ _ _ g f := P.reindex_subst e d g f
  unit_subst f := P.unit_subst f
  subst_unit g := P.subst_unit g
  subst_assoc g f h := P.subst_assoc g f h

abbrev S (P : ColoredOperad.{v,u,w}) := discreteSimp (up.{u,v,w} P)

structure Presentation (P : ColoredOperad.{v,u,w}) where
  C : SimplicialCategory.{u} (Obj (S.{u,v,w} P))
  realizes : Realizes (S P) C
  p : letI := C
      CoherentNerve (Obj (S P)) ⟶ Base
  labels : letI := C
           OperatorSegal.Large.labels (S P) p
  operad : letI := C
           InfinityOperad p

abbrev Source := Presentation.{u,0,u}
abbrev Target := Presentation.{u,u,u}
abbrev MixedTarget := Presentation.{v,u,max u v}

def coherent {P : orderedType.{u}} (A : Source P) {V : SSet.{u}} (q : V ⟶ Base) :=
  letI := A.C
  CoherentAlgebras A.p q

attribute [local instance] uliftCategory

/-- An ordinary category of operators with its prescribed projection. -/
def Projects (P : ColoredOperad.{v,u,w}) [c : Category.{u} (Objects P)]
    (p : Objects P ⥤ ULift.{max u v} FinStar) : Prop :=
  (∃ one : ∀ {m} (X : Tuple P m), Over P (𝟙 m) X X,
    c.toCategoryStruct = total P one ∧ ∀ {m} (X : Tuple P m), Ids (one X)) ∧
  (∀ X, p.obj X = ULift.up X.1) ∧
  ∀ X Y (a : X ⟶ Y) (f : X.1 ⟶ Y.1) (b : Over P f X.2 Y.2),
    HEq a (Sigma.mk (β := fun t => Over P t X.2 Y.2) f b) → HEq (p.map a) f

/-- Fiber of postcomposition, including only transformations over the identity. -/
def allFunctors {P : orderedType.{u}} (A : Source P) {Q : ColoredOperad.{u,u,u}}
    (B : Target Q) : Prop :=
  letI := A.C
  letI := B.C
  ∃ (_ : Category.{u} (Objects P)) (_ : Category.{u} (Objects Q))
    (p : Objects P ⥤ ULift.{u} FinStar) (q : Objects Q ⥤ ULift.{u} FinStar),
    Projects P p ∧ Projects Q q ∧
    Nonempty (Nerve (Functor.Fiber ((Functor.whiskeringRight (Objects P) _ _).obj q) p) ≅ FunOver A.p B.p)

def reduction {P : orderedType.{u}} (A : Source P) {Q : ColoredOperad.{u,u,u}}
    (B : Target Q) : Prop :=
  letI := A.C
  letI := B.C
  ∃ (c : Ordinary.Cat (P.Hom Q) AH) (d : Ordinary.Cat (Lift P Q) NT),
    (∀ F x, (c.id F).val x = Q.unit (F.color x)) ∧
    (∀ {F G H} (a : AH F G) (b : AH G H) x,
      (c.comp a b).val x = unaryComp (a.val x) (b.val x)) ∧
    (∀ F {m} (X : Tuple P m), Ids ((d.id F).val X)) ∧
    (∀ {F G H} (a : NT F G) (b : NT G H) {m} (X : Tuple P m),
      (d.comp a b).val X = compose (a.val X) (b.val X)) ∧
    letI := c.toCat
    letI := d.toCat
    Nonempty (Nerve (Lift P Q) ≅ coherent A B.p) ∧
    ∃ E : P.Hom Q ⥤ Lift P Q, HasQuasiInverse E ∧
      (∀ F {m} (X : Tuple P m), (E.obj F).obj X = F.color ∘ X) ∧
      (∀ F {m n} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n} (a : Over P f X Y) j,
        HEq ((E.obj F).map a j) (F.map (a j))) ∧
      (∀ {F G} (a : AH F G) {m} (X : Tuple P m) j,
        HEq (evaluate ((show NT (E.obj F) (E.obj G) from E.map a).val X) j) (a.val (X j)))

def result : Prop :=
  ∃ A : ∀ P : orderedType.{u}, Source P,
    (∀ P {V : SSet.{u}} (q : V ⟶ Base), SymmetricMonoidal q → Quasicategory (coherent (A P) q)) ∧
    ∀ (D : Type u) [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D],
    ∃ T : D04.Tensors.{u,u,u} D, D04.Coherent T ∧
    ∃ (H : AssAlg.Cuts T) (_ : ∀ b, Nonempty (OneSided.Mixed T H b))
      (h : D04.Laws T (id : D → D)),
    let Q := D04.endo T id h
    ∃ B : Target Q, (letI := B.C
                     SymmetricMonoidal B.p) ∧
      ∀ P, D04.Correspondence T P ∧ allFunctors (A P) B ∧ reduction (A P) B

def ordinary : Prop :=
  AssAlg.Specialization.{w,u,v} ∧ OneSided.Specialization.{w,u,v} ∧
  AssAlg.Classification.{w,u,v} ∧ OneSided.Classification.{w,u,v} ∧
  Ordinary.TensorComparison.{0,w,w,u,v}

/-- The named coherent algebra and module categories use all simplices of
the inert-preserving functor space, including noninvertible transformations. -/
abbrev Associative (A : Source assValue.{u}) {V : SSet.{u}} (q : V ⟶ Base) := coherent A q
abbrev LeftModules (L : Source lmValue.{u}) {V : SSet.{u}} (q : V ⟶ Base) := coherent L q
abbrev RightModules (R : Source rmValue.{u}) {V : SSet.{u}} (q : V ⟶ Base) := coherent R q

def three : Prop :=
  moduleProfileType.{u} ∧ algebraProfileType.{u} ∧ emptyType.{u} ∧
  ∃ (A : Source assValue.{u}) (L : Source lmValue.{u}) (R : Source rmValue.{u}),
    (∀ {V : SSet.{u}} (q : V ⟶ Base), SymmetricMonoidal q →
      Quasicategory (Associative A q) ∧ Quasicategory (LeftModules L q) ∧
        Quasicategory (RightModules R q)) ∧
    ∀ (D : Type u) [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D],
    ∃ T : D04.Tensors.{u,u,u} D, D04.Coherent T ∧
    ∃ (H : AssAlg.Cuts T) (_ : ∀ b, Nonempty (OneSided.Mixed T H b))
      (h : D04.Laws T (id : D → D)) (B : Target (D04.endo T id h)),
      (letI := B.C
       SymmetricMonoidal B.p) ∧
      reduction A B ∧ reduction L B ∧ reduction R B

def allFunctorsMixed {P : orderedType.{max u v}} (A : Source P) {Q : ColoredOperad.{u,v,max u v}}
    (B : MixedTarget Q) : Prop :=
  letI := A.C
  letI := B.C
  ∃ (_ : Category.{max u v} (Objects P)) (_ : Category.{v} (Objects Q))
    (p : Objects P ⥤ ULift.{max u v} FinStar) (q : Objects Q ⥤ ULift.{max u v} FinStar),
    Projects P p ∧ Projects Q q ∧
    Nonempty (Nerve (Functor.Fiber ((Functor.whiskeringRight (Objects P) _ _).obj q) p) ≅ FunOver A.p B.p)

def reductionMixed {P : orderedType.{max u v}} (A : Source P) {Q : ColoredOperad.{u,v,max u v}}
    (B : MixedTarget Q) : Prop :=
  letI := A.C
  letI := B.C
  ∃ (c : Ordinary.Cat (P.Hom Q) AH) (d : Ordinary.Cat (Lift P Q) NT),
    (∀ F x, (c.id F).val x = Q.unit (F.color x)) ∧
    (∀ {F G H} (a : AH F G) (b : AH G H) x,
      (c.comp a b).val x = unaryComp (a.val x) (b.val x)) ∧
    (∀ F {m} (X : Tuple P m), Ids ((d.id F).val X)) ∧
    (∀ {F G H} (a : NT F G) (b : NT G H) {m} (X : Tuple P m),
      (d.comp a b).val X = compose (a.val X) (b.val X)) ∧
    letI := c.toCat
    letI := d.toCat
    Nonempty (Nerve (Lift P Q) ≅ coherent A B.p) ∧
    ∃ E : P.Hom Q ⥤ Lift P Q, HasQuasiInverse E ∧
      (∀ F {m} (X : Tuple P m), (E.obj F).obj X = F.color ∘ X) ∧
      (∀ F {m n} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n} (a : Over P f X Y) j,
        HEq ((E.obj F).map a j) (F.map (a j))) ∧
      (∀ {F G} (a : AH F G) {m} (X : Tuple P m) j,
        HEq (evaluate ((show NT (E.obj F) (E.obj G) from E.map a).val X) j) (a.val (X j)))

def resultMixed : Prop :=
  ∃ A : ∀ P : orderedType.{max u v}, Source P,
    (∀ P {V : SSet.{max u v}} (q : V ⟶ Base), SymmetricMonoidal q → Quasicategory (coherent (A P) q)) ∧
    ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D],
    ∃ T : D04.Tensors.{max u v,u,v} D, D04.Coherent T ∧
    ∃ (H : AssAlg.Cuts T) (_ : ∀ b, Nonempty (OneSided.Mixed T H b))
      (h : D04.Laws T (id : D → D)),
    let Q := D04.endo T id h
    ∃ B : MixedTarget Q, (letI := B.C
                     SymmetricMonoidal B.p) ∧
      ∀ P, D04.Correspondence T P ∧ allFunctorsMixed (A P) B ∧ reductionMixed (A P) B

def threeMixed : Prop :=
  moduleProfileType.{max u v} ∧ algebraProfileType.{max u v} ∧ emptyType.{max u v} ∧
  ∃ (A : Source assValue.{max u v}) (L : Source lmValue.{max u v}) (R : Source rmValue.{max u v}),
    (∀ {V : SSet.{max u v}} (q : V ⟶ Base), SymmetricMonoidal q →
      Quasicategory (Associative A q) ∧ Quasicategory (LeftModules L q) ∧
        Quasicategory (RightModules R q)) ∧
    ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D],
    ∃ T : D04.Tensors.{max u v,u,v} D, D04.Coherent T ∧
    ∃ (H : AssAlg.Cuts T) (_ : ∀ b, Nonempty (OneSided.Mixed T H b))
      (h : D04.Laws T (id : D → D)) (B : MixedTarget (D04.endo T id h)),
      (letI := B.C
       SymmetricMonoidal B.p) ∧
      reductionMixed A B ∧ reductionMixed L B ∧ reductionMixed R B

end Specs.JointFoundations.FND08.D04_04
