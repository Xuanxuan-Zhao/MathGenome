import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C01_03

universe u v

theorem JointFoundations.FND01.fiberDecomposition :
    Specs.JointFoundations.FND01.fiberDecomposition.{u,v} := by
  intro X Y f
  constructor
  · exact ⟨Equiv.sigmaFiberEquiv f, fun _ => rfl, fun _ => rfl, funext fun p => p.2.property⟩
  · let changeFiber :
        (Σ y : Set.range f, {x : X // f x = y.val}) ≃
        (Σ y : Set.range f, {x : X // Set.rangeFactorization f x = y}) :=
      { toFun := fun p => ⟨p.1, p.2.val, Subtype.ext p.2.property⟩
        invFun := fun p => ⟨p.1, p.2.val, congrArg Subtype.val p.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨changeFiber.trans (Equiv.sigmaFiberEquiv (Set.rangeFactorization f)),
      fun _ => rfl, fun _ => rfl, funext fun p => Subtype.ext p.2.property,
      funext fun p => p.2.property⟩
