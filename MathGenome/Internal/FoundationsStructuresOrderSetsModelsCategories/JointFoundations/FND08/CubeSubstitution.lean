import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CubeSubstitution
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cubes

noncomputable section
namespace JointFoundations.FND08
universe w

abbrev littleCubesOperad : ℕ → TopologicalOperad.{0,w,w} :=
  Specs.JointFoundations.FND08.littleCubesOperad

abbrev cubeUnit := Specs.JointFoundations.FND08.cubeUnit.{w}

variable {n : ℕ} {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]

abbrev cubeSubst (g : LittleCubes n J) (f : ∀ j, LittleCubes n (I j)) :=
  Specs.JointFoundations.FND08.cubeSubst g f

theorem cubeMap_subst (g : LittleCubes n J) (f : ∀ j, LittleCubes n (I j))
    (j : J) (i : I j) :
    cubeMap (cubeSubst g f) ⟨j,i⟩ = cubeMap g j ∘ cubeMap (f j) i := by
  funext t k
  apply Subtype.ext
  exact Specs.JointFoundations.FND08.affineCoord_comp (g.val j k) ((f j).val i k) (t k)

theorem cubeMap_unit (n : ℕ) (a : PUnit.{w+1}) : cubeMap (cubeUnit n) a = id := by
  funext t k
  apply Subtype.ext
  change (0 : ℝ) + (1 - 0) * (t k : ℝ) = (t k : ℝ)
  simp

end JointFoundations.FND08
