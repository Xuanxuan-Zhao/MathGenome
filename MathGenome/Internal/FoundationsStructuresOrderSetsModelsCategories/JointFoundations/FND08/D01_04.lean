import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EdgeCategory

open CategoryTheory CategoryTheory.Limits SSet Specs.JointFoundations.FND08
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe v u

theorem mapR_kan {X : SSet.{u}} [Quasicategory X] (x y : X _⦋0⦌) :
    KanComplex (MapR x y) := by
  apply Outer.rightKan (terminal.from _) _ terminalIsTerminal
  intro n i hi
  constructor
  intro a b sq
  obtain ⟨z,hz⟩ := mapR_rightHorns x y hi a
  exact CommSq.HasLift.mk' ⟨z,hz.symm,by subsingleton⟩

namespace NerveRight
open EdgeProof Blocks SimplexCategory
variable {A : Type u} [Category.{v} A]
set_option backward.isDefEq.respectTransparency false

def lastPoint (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ (Fin.last n)

lemma lastBlock (n : ℕ) : block (lastPoint n) (𝟙 ⦋0⦌) = mkOfSucc (Fin.last n) := by
  ext j : 3
  fin_cases j <;> rfl

lemma determined {x y : (nerve A) _⦋0⦌} {n : ℕ}
    (a b : (MapR x y) _⦋n⦌)
    (h : (MapR x y).map (lastPoint n).op a = (MapR x y).map (lastPoint n).op b) :
    a = b := by
  apply raw_inj
  apply yonedaEquiv.injective
  apply (IsStrictSegal.segal _).injective
  ext j
  simp only [spine_arrow, yonedaEquiv_naturality]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have e := congrArg raw h
    change stdSimplex.map (block (lastPoint n) (𝟙 ⦋0⦌)) ≫ raw a =
      stdSimplex.map (block (lastPoint n) (𝟙 ⦋0⦌)) ≫ raw b at e
    rw [lastBlock] at e
    exact congrArg yonedaEquiv e
  · rw [← mkOfSucc_δ_lt (i := i) (j := Fin.last (n+1)) (Fin.castSucc_lt_last i.succ),
        Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun f => yonedaEquiv (stdSimplex.map (mkOfSucc i) ≫ f))
      ((base a).trans (base b).symm)

lemma discrete (x y : (nerve A) _⦋0⦌) (n : ℕ) :
    Function.Bijective (fun a : (MapR x y) _⦋0⦌ =>
      (MapR x y).map (toPoint ⦋n⦌).op a) := by
  have h : Function.LeftInverse (fun a => (MapR x y).map (lastPoint n).op a)
      (fun a => (MapR x y).map (toPoint ⦋n⦌).op a) := by
    intro a
    dsimp only
    rw [← Functor.map_comp_apply, ← op_comp,
      show lastPoint n ≫ toPoint ⦋n⦌ = 𝟙 _ by ext i : 3; fin_cases i; rfl]
    simp
  exact ⟨h.injective,fun a => ⟨_, determined _ a (h ((MapR x y).map (lastPoint n).op a))⟩⟩

lemma arrows (x y : A) :
    Function.Bijective (fun f : x ⟶ y => edgeClass (nerve.edgeMk f)) := by
  constructor
  · intro f g h
    have e := (triangle (nerve.edgeMk (𝟙 x)) (nerve.edgeMk f) (nerve.edgeMk g)).2
      (by rw [nerve.edgeMk_id, edgeTheory.unit, Category.id_comp]; exact h)
    simpa using (nerve.nonempty_compStruct_iff _ _ _).1 e
  · intro f
    obtain ⟨e,rfl⟩ := surj f
    obtain ⟨g,rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨g,rfl⟩

theorem recovery : NerveMappingSpaces.{v,u} := by
  intro A inst
  refine ⟨discrete, ⟨?_,?_⟩, arrows, ?_, ?_⟩
  · intro x y h
    exact nerveEquiv.symm.injective (congrArg (fun a : EdgeCategory (nerve A) => a.pt) h)
  · rintro ⟨x⟩
    obtain ⟨y,rfl⟩ := nerveEquiv.symm.surjective x
    exact ⟨y,rfl⟩
  · intro x
    rw [nerve.edgeMk_id, edgeTheory.unit]
  · intro x y z f g
    exact ((triangle _ _ _).1 ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl)).symm

end NerveRight

theorem homotopyCategories : HomotopyCategories.{v,u} :=
  ⟨mapR_kan, edgeResult, NerveRight.recovery⟩

end JointFoundations.FND08
