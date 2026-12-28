import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InertChoices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SimplicialOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentComposition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentDiscrete
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentLifts

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Limits Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.OperatorSegal
open _root_.JointFoundations.FND08 SOp Operadic
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] uliftCategory

variable (P : SimplicialOperad.{u,u,w}) [C : SimplicialCategory.{u} (Obj P)]
  (p : CoherentNerve (Obj P) ⟶ Base)

/-- Read every arrow of the projected simplex from the corresponding path label. -/
def labels : Prop :=
  ∀ d (D : (CoherentNerve (Obj P)).obj d),
    (∀ i, ((p.app d D).obj i).down = (D.obj i).1) ∧
    ∀ i j (f : i ⟶ j) e (r : (HC.hom.{u} i j).obj e)
      (a : (hom P (D.obj i) (D.obj j)).obj e),
      HEq ((D.map i j).app e r) a → HEq ((p.app d D).map f) a.1

def comparison (t : CoherentComposition.Comparison.{u}) : Prop :=
  ∀ (X Y : Obj P) (a : X.1 ⟶ Y.1),
    ∃ q : part P a X.2 Y.2 ⟶ M p (PQ.vertex X) (PQ.vertex Y) a,
      WeakHomotopyEquivalence q ∧
      ∀ d (b : (part P a X.2 Y.2).obj d) (c : (C.Hom X Y).obj d),
        HEq c (show (hom P X Y).obj d from ⟨a,b⟩) →
        (q.app d b).val = (t X Y).app d c

def coordinates : Prop :=
  ∀ n : FinStar, ∃ F : (fiber p n).toSSet ≅ powers p n,
    ∀ j : Fin n.size,
    let G := F.hom ≫ Pi.π (fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet) j ≫ (fiber p ⟨1⟩).ι
    ∃ H : (fiber p n).toSSet ⊗ Δ[1] ⟶ CoherentNerve (Obj P),
      ι₀ ≫ H = (fiber p n).ι ∧ ι₁ ≫ H = G ∧ H ≫ p = snd _ _ ≫ line (rho (n := n) j) ∧
      ∀ t : (fiber p n).toSSet _⦋0⦌,
        ∃ e : Edge ((fiber p n).ι.app _ t) (G.app _ t),
          yonedaEquiv.symm e.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H ∧ CoCartesian p e

def result : Prop :=
  ∀ P : SimplicialOperad.{u,u,w},
    (∀ {I : Type w} [Finite I] (x : I → P.Color) z, IsKanComplex (P.Op x z)) →
    ∃ C : SimplicialCategory.{u} (Obj P), Realizes P C ∧
    (letI := C
     ∃ p : CoherentNerve (Obj P) ⟶ Base,
       labels P p ∧ InfinityOperad p ∧ IsInnerFibration p ∧ coordinates P p ∧
       Choices.independence.{u} ∧
       ∃ t : CoherentComposition.Comparison.{u}, comparison P p t ∧
         (∀ {A B : Type u} [S : SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
           (F : SimplicialFunctor A B) (a b : A) n (x : (S.Hom a b).obj n),
           ((t (F.obj a) (F.obj b)).app _ ((F.map a b).app _ x)).val =
             ((t a b).app _ x).val ≫ CoherentNerveMap F) ∧
         ∃ (_ : Quasicategory (CoherentNerve (Obj P))) (W : WideComposition.Theory.{u}),
           ∀ X Y Z : Obj P, CoherentComposition.compatible t W X Y Z)

namespace Large
variable (P : SimplicialOperad.{u,v,w}) [C : SimplicialCategory.{v} (Obj P)]
  (p : CoherentNerve (Obj P) ⟶ Base)

/-- Read every arrow of the projected simplex from the corresponding path label. -/
def labels : Prop :=
  ∀ d (D : (CoherentNerve (Obj P)).obj d),
    (∀ i, ((p.app d D).obj i).down = (D.obj i).1) ∧
    ∀ i j (f : i ⟶ j) e (r : (HC.hom.{v} i j).obj e)
      (a : (hom P (D.obj i) (D.obj j)).obj e),
      HEq ((D.map i j).app e r) a → HEq ((p.app d D).map f) a.1

def comparison (t : CoherentComposition.Large.Comparison.{v,u}) : Prop :=
  ∀ (X Y : Obj P) (a : X.1 ⟶ Y.1),
    ∃ q : CoherentComposition.Large.Upl.{v,u} (part P a X.2 Y.2) ⟶ M p (PQ.vertex X) (PQ.vertex Y) a,
      (let K := part P a X.2 Y.2
       let f := Mapping.compare (Wide.pinch ≫ PQ.proj) K
       Mapping.tests f ∧ ∃ e : CoherentComposition.Large.Upl.{v,u}
           ((Models.R Wide.W).obj K) ≅ M p (PQ.vertex X) (PQ.vertex Y) a,
         q = SSet.uliftFunctor.{u,v}.map f ≫ e.hom) ∧
      ∀ d (b : (part P a X.2 Y.2).obj d) (c : (C.Hom X Y).obj d),
        HEq c (show (hom P X Y).obj d from ⟨a,b⟩) →
        (q.app d ⟨b⟩).val = (t X Y).app d ⟨c⟩

def coordinates : Prop :=
  ∀ n : FinStar, ∃ F : (fiber p n).toSSet ≅ powers p n,
    ∀ j : Fin n.size,
    let G := F.hom ≫ Pi.π (fun _ : Fin n.size => (fiber p ⟨1⟩).toSSet) j ≫ (fiber p ⟨1⟩).ι
    ∃ H : (fiber p n).toSSet ⊗ Δ[1] ⟶ CoherentNerve (Obj P),
      ι₀ ≫ H = (fiber p n).ι ∧ ι₁ ≫ H = G ∧ H ≫ p = snd _ _ ≫ line (rho (n := n) j) ∧
      ∀ t : (fiber p n).toSSet _⦋0⦌,
        ∃ e : Edge ((fiber p n).ι.app _ t) (G.app _ t),
          yonedaEquiv.symm e.edge = lift (SSet.const t) (𝟙 Δ[1]) ≫ H ∧ CoCartesian p e

def result : Prop :=
  ∀ P : SimplicialOperad.{u,v,w},
    (∀ {I : Type w} [Finite I] (x : I → P.Color) z, IsKanComplex (P.Op x z)) →
    ∃ C : SimplicialCategory.{v} (Obj P), Realizes P C ∧
    (letI := C
     ∃ p : CoherentNerve (Obj P) ⟶ Base,
       labels P p ∧ InfinityOperad p ∧ IsInnerFibration p ∧ coordinates P p ∧
       Choices.independence.{max u v} ∧
       ∃ t : CoherentComposition.Large.Comparison.{v,u}, comparison P p t ∧
         (∀ {A B : Type u} [S : SimplicialCategory.{v} A] [SimplicialCategory.{v} B]
           (F : SimplicialFunctor A B) (a b : A) n (x : (S.Hom a b).obj n),
           ((t (F.obj a) (F.obj b)).app _ ⟨(F.map a b).app _ x⟩).val =
             ((t a b).app _ ⟨x⟩).val ≫ CoherentNerveMap F) ∧
         ∃ (_ : Quasicategory (CoherentNerve (Obj P))) (W : WideComposition.Theory.{max u v}),
           ∀ X Y Z : Obj P, CoherentComposition.Large.compatible t W X Y Z)
end Large
end Specs.JointFoundations.FND08.OperatorSegal
