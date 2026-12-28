import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cubes

namespace Specs.JointFoundations.FND08
universe w

/-- FND08-D04-05. For the operation spaces of littleCubesOperad,
the centers have a natural continuous right inverse and a natural
strong deformation to the resulting retract, over configurations. -/
def centersEquivariantEquivalenceType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
  ∃ (s : ∀ (I : Type w) [Finite I], CubeConfigurations n I → LittleCubes n I)
    (H : ∀ (I : Type w) [Finite I], unitInterval × LittleCubes n I → LittleCubes n I),
    (∀ (I : Type w) [Finite I],
      Continuous (cubeCenters (n := n) (I := I)) ∧ Continuous (s I) ∧ Continuous (H I) ∧
      (∀ c, cubeCenters (s I c) = c) ∧
      (∀ b, H I (0,b) = b) ∧ (∀ b, H I (1,b) = s I (cubeCenters b)) ∧
      (∀ t c, H I (t,s I c) = s I c) ∧
      (∀ t b, cubeCenters (H I (t,b)) = cubeCenters b)) ∧
    (∀ (I J : Type w) [Finite I] [Finite J] (e : J ≃ I),
      (∀ b : LittleCubes n I, cubeCenters (cubeReindex e b) = configReindex e (cubeCenters b)) ∧
      (∀ c, s J (configReindex e c) = cubeReindex e (s I c)) ∧
      (∀ t b, H J (t,cubeReindex e b) = cubeReindex e (H I (t,b))))

end Specs.JointFoundations.FND08
