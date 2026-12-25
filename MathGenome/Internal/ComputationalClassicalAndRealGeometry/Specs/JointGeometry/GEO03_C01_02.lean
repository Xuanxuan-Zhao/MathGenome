import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Specifications for GEO03-C01-02, intersections and parallelism of affine flats. -/

namespace JointGeometry.Specs.GEO03

def TranslatedFlatDisplacements : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b : P) (U W : Submodule K V) (v : V),
    (∃ x ∈ translatedFlat K a U, ∃ y ∈ translatedFlat K b W, y -ᵥ x = v) ↔
      v - (b -ᵥ a) ∈ U ⊔ W

def TranslatedFlatsMeetIff : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b : P) (U W : Submodule K V),
    ((translatedFlat K a U : Set P) ∩ translatedFlat K b W).Nonempty ↔ b -ᵥ a ∈ U ⊔ W

def TranslatedFlatInf : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b p : P) (U W : Submodule K V), p ∈ translatedFlat K a U →
    p ∈ translatedFlat K b W →
    translatedFlat K a U ⊓ translatedFlat K b W = translatedFlat K p (U ⊓ W)

def TranslatedFlatInfRank : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b p : P) (U W : Submodule K V), p ∈ translatedFlat K a U →
    p ∈ translatedFlat K b W →
    Module.rank K (U ⊔ W : Submodule K V) +
      Module.rank K (translatedFlat K a U ⊓ translatedFlat K b W).direction =
        Module.rank K U + Module.rank K W

def TranslatedFlatInfFinrank : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b p : P) (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W],
    p ∈ translatedFlat K a U → p ∈ translatedFlat K b W →
    Module.finrank K (translatedFlat K a U ⊓ translatedFlat K b W).direction =
      Module.finrank K U + Module.finrank K W - Module.finrank K (U ⊔ W : Submodule K V)

def ParallelLinesEqOrDisjoint : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b : P) (u w : V) (hu : u ≠ 0) (hw : w ≠ 0),
    Parallel (line K a u hu) (line K b w hw) →
    line K a u hu = line K b w hw ∨ Disjoint (line K a u hu : Set P) (line K b w hw : Set P)

set_option linter.checkUnivs false in
def HyperplaneType :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P],
    P → (V →ₗ[K] K) → K → AffineSubspace K P

/-- The equation `f (x -ᵥ o) = c` in coordinates with origin `o`. -/
def hyperplane : HyperplaneType :=
  by
    intro K V P _ _ _ _ o f c
    exact ({c} : AffineSubspace K K).comap
      (f.toAffineMap.comp (AffineEquiv.vaddConst K o).symm.toAffineMap)

def DirectionHyperplane : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (o : P) (f : V →ₗ[K] K) (c : K), f ≠ 0 →
    (hyperplane o f c).direction = LinearMap.ker f

def HyperplaneInfEquations : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (o x : P) (f g : V →ₗ[K] K) (c d : K), f ≠ 0 → g ≠ 0 →
    (x ∈ hyperplane o f c ⊓ hyperplane o g d ↔ f (x -ᵥ o) = c ∧ g (x -ᵥ o) = d)

def DistinctParallelHyperplanes : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (o : P) (f g : V →ₗ[K] K) (c d : K), f ≠ 0 → g ≠ 0 →
    Parallel (hyperplane o f c) (hyperplane o g d) →
    hyperplane o f c ≠ hyperplane o g d →
    ∃ k : K, k ≠ 0 ∧ g = k • f ∧ d ≠ k * c

end JointGeometry.Specs.GEO03
