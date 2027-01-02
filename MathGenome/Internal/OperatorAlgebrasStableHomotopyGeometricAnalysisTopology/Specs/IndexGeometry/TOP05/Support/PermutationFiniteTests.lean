import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationUnionUnit
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.KanHomotopyPullback
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Topology
namespace IndexGeometry.TOP05.PermutationUnit.Unions
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u
def one : SimSpec.{u} where
  level _ := ⟨(Functor.const _).obj (PUnit : Type u),fun _ => PUnit.unit,by intros; rfl⟩
  act _ _ := PUnit.unit
  nat := by intros; rfl
  zero := by intros; rfl
  base := by intros; rfl
  ident := by intros; rfl
  comp := by intros; rfl

def forgetPoint (X : SimSpec.{u}) : X ⟶ one :=
  (show Hom X one from
    ⟨fun _ => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
                naturality := by intros; rfl },by intros; rfl,by intros; rfl⟩)

open scoped Simplicial OnePoint
open Convexity KTheoryFoundations.KanHomotopyPullback
open PermutationUnitSpec MonoidalCategory

lemma loop_ext {Y : Based.{u}} {p : Deg} {a b : LoopSimplex Y p}
    (h : ∀ q f s, a.eval q f s = b.eval q f s) : a = b := by
  cases a; cases b
  congr
  exact funext fun q => funext fun f => funext fun s => h q f s

def loopsAt (Y : Based.{u}) : SSet.{u} where
  obj p := LoopSimplex Y p
  map f := TypeCat.ofHom fun a =>
    { eval := fun q g s => a.eval q (f ≫ g) s
      ends := fun _ _ _ => a.ends _ _ _
      nat := by intros; rw [a.nat, Category.assoc] }
  map_id _ := by
    ext a
    apply loop_ext
    intros
    simp
  map_comp _ _ := by
    ext a
    apply loop_ext
    intros
    simp

def loopMap {X Y : SimSpec.{u}} (p : X ⟶ Y) (m : ℕ) :
    loopsAt (X.level m) ⟶ loopsAt (Y.level m) where
  app q := TypeCat.ofHom fun a =>
    { eval := fun r f s => ((evaluate m).map p).app r (a.eval r f s)
      ends := by intros; rw [a.ends]; exact (show Hom _ _ from p).pt _ _
      nat := by
        intro i j g f s
        exact (((evaluate m).map p).naturality_apply g _).symm.trans
          (congrArg (((evaluate m).map p).app j) (a.nat g f s)) }
  naturality _ _ _ := rfl

lemma step_end (n : ℕ) (q : Deg) (i : Fin 2) :
    step n (q := q) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋1⦌ i)) =
      ContinuousMap.const _ (∞ : J n (n+1)) := by
  let f : q.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  have h := SSet.stdSimplex.toSSetObjI.{0}.naturality_apply f.op
    (SSet.stdSimplex.const 1 i (Opposite.op ⦋0⦌))
  ext t
  change circle n ((TopCat.toSSetObjEquiv TopCat.I.{0} q
    (SSet.stdSimplex.toSSetObjI.app q ((Δ[1] : SSet.{0}).map f.op
      (SSet.stdSimplex.const 1 i (Opposite.op ⦋0⦌))))) t).down = ∞
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [h, SSet.stdSimplex.toSSetObj_app_const_zero]
    change circle n 0 = ∞
    simp [circle]
  · rw [h, SSet.stdSimplex.toSSetObj_app_const_one]
    change circle n 1 = ∞
    norm_num [circle]

set_option maxHeartbeats 1200000 in
def suspensionMap (X : SimSpec.{u}) (n : ℕ) :
    (X.level n).obj ⟶ loopsAt (X.level (n+1)) where
  app p := TypeCat.ofHom fun x =>
    { eval := fun q f s => X.act ⟨_, .susp s⟩ ((X.level n).obj.map f x)
      ends := by
        intro q f i
        have e : (⟨_, Generated.susp (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const q.unop ⦋1⦌ i))⟩ : PermutationSpec.Arrow q n (n+1)) =
          ⟨_, .zero⟩ := Subtype.ext (step_end n q i)
        rw [e, X.zero]
      nat := by
        intro q r g f s
        have e : pull g (⟨_, Generated.susp s⟩ : PermutationSpec.Arrow q n (n+1)) =
            ⟨_, .susp ((Δ[1] : SSet.{0}).map g s)⟩ := by
          apply Subtype.ext
          apply ContinuousMap.ext
          intro t
          have h := SSet.stdSimplex.toSSetObjI.{0}.naturality_apply g s
          exact congrArg (fun z => circle n ((TopCat.toSSetObjEquiv TopCat.I.{0} r z) t).down) h.symm
        rw [X.nat, e, Functor.map_comp]
        rfl }
  naturality p q f := by
    ext x
    apply loop_ext
    intro r g s
    change X.act ⟨_, .susp s⟩ ((X.level n).obj.map g ((X.level n).obj.map f x)) =
      X.act ⟨_, .susp s⟩ ((X.level n).obj.map (f ≫ g) x)
    rw [Functor.map_comp]
    rfl

abbrev pathsAtLevel (X : SimSpec.{u}) (n : ℕ) :=
  LiftedPathPullback (suspensionMap X n) (𝟙 _)

def endpoint (X : SimSpec.{u}) (n : ℕ) :
    pathsAtLevel X n ⟶ loopsAt (X.level (n+1)) :=
  pullback.snd _ _ ≫ pathEnd 1 _

def pathMap {X Y : SimSpec.{u}} (p : X ⟶ Y) (n : ℕ) :
    pathsAtLevel X n ⟶ pathsAtLevel Y n :=
  pullback.map _ _ _ _ ((evaluate n).map p)
    ((ihom (Δ[1] : SSet.{u})).map (loopMap p (n+1))) (loopMap p (n+1))
    (by
      ext q x
      apply loop_ext
      intro r f s
      symm
      exact congrArg (fun z => Y.act ⟨_, .susp s⟩ z)
        (((evaluate n).map p).naturality_apply f x).symm |>.trans
          ((show Hom _ _ from p).nat _ _).symm)
    (by simp)

def stableTest : MorphismProperty SimSpec.{u} := fun X Y p =>
  (∀ n k (j : Fin (k+2)), HasLiftingProperty Λ[k+1,j].ι ((evaluate n).map p)) ∧
  ∀ n k (a : (∂Δ[k] : SSet) ⟶ pathsAtLevel X n)
    (v : Δ[k] ⟶ loopsAt (X.level (n+1))) (w : Δ[k] ⟶ pathsAtLevel Y n),
    a ≫ endpoint X n = ∂Δ[k].ι ≫ v →
    a ≫ pathMap p n = ∂Δ[k].ι ≫ w →
    v ≫ loopMap p (n+1) = w ≫ endpoint Y n →
    ∃ l : Δ[k] ⟶ pathsAtLevel X n,
      ∂Δ[k].ι ≫ l = a ∧ l ≫ endpoint X n = v ∧ l ≫ pathMap p n = w

namespace Expected
def oneType := BundleSpec.signature (@one.{u})
def forgetPointType := BundleSpec.signature (@forgetPoint.{u})
def stableTestType := BundleSpec.signature (@stableTest.{u})
def finiteTests : Prop :=
  ∀ (F : ℕ → SSet.{u} ⥤ SimSpec.{u}), (∀ m, F m ⊣ evaluate m) →
  ∀ [HasColimitsOfSize.{u,u} SimSpec.{u}],
  (∀ m (K : SSet.{u}) [K.Finite], IsFinitelyPresentable.{u} ((F m).obj K)) →
  ∃ (I : Type u) (A B : I → SimSpec.{u}) (s : ∀ i, A i ⟶ B i),
    (∀ i, IsFinitelyPresentable.{u} (A i)) ∧
    (MorphismProperty.ofHoms s).rlp = stableTest ∧
    MorphismProperty.ofHoms s ≤ PermutationSpec.trivial.llp

def testOmega : Prop :=
  ∀ X : SimSpec.{u}, stableTest (forgetPoint X) → omega X
end Expected
end IndexGeometry.TOP05.PermutationUnit.Unions
