import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine

/-! Shared affine and Euclidean conventions for GEO-03. -/

open scoped BigOperators

-- Each expected type ranges over independently universe-polymorphic spaces.
set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

section Affine

def TranslatedFlatType :=
  ∀ (K : Type*) {V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P],
    P → Submodule K V → AffineSubspace K P

def translatedFlat : TranslatedFlatType := by
  intro K V P _ _ _ _ a U
  exact AffineSubspace.mk' a U

def LineType :=
  ∀ (K : Type*) {V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P],
    P → ∀ u : V, u ≠ 0 → AffineSubspace K P

def line : LineType := by
  intro K V P _ _ _ _ a u _
  exact AffineSubspace.mk' a (Submodule.span K {u})

def LineThroughType :=
  ∀ (K : Type*) {V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P],
    ∀ (a b : P), a ≠ b → AffineSubspace K P

def lineThrough : LineThroughType := by
  intro K V P _ _ _ _ a b _
  exact AffineSubspace.mk' a (Submodule.span K {b -ᵥ a})

def ParallelType :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P],
    AffineSubspace K P → AffineSubspace K P → Prop

def Parallel : ParallelType := by
  intro K V P _ _ _ _ F G
  exact F.direction = G.direction

def IsAffineFrameType :=
  ∀ (K : Type*) {V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {n : ℕ}, (Fin (n + 1) → P) → Prop

def IsAffineFrame : IsAffineFrameType := by
  intro K V P _ _ _ _ n p
  exact ∃ basis : Module.Basis (Fin n) K V, ∀ i, basis i = p i.succ -ᵥ p 0

def WeightedSumAtType :=
  ∀ {K V P ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P],
    P → Finset ι → (ι → K) → (ι → P) → P

def weightedSumAt : WeightedSumAtType := by
  intro K V P ι _ _ _ _ O s w p
  exact (∑ i ∈ s, w i • (p i -ᵥ O)) +ᵥ O

def MemTranslatedFlat : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a x : P) (U : Submodule K V), x ∈ translatedFlat K a U ↔ x -ᵥ a ∈ U

def DirectionTranslatedFlat : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a : P) (U : Submodule K V), (translatedFlat K a U).direction = U

def LineThroughEqAffineSpan : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b : P) (h : a ≠ b), lineThrough K a b h = affineSpan K ({a, b} : Set P)

def IsAffineFrameIffExistsAffineBasis : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {n : ℕ} (p : Fin (n + 1) → P),
    IsAffineFrame K p ↔ ∃ b : AffineBasis (Fin (n + 1)) K P, ⇑b = p

def WeightedSumAtEqAffineCombination : Prop :=
  ∀ {K V P ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (O : P) (s : Finset ι) (w : ι → K) (p : ι → P), (∑ i ∈ s, w i) = 1 →
    weightedSumAt O s w p = s.affineCombination K p w

end Affine

section Euclidean

def AngleType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P], P → P → P → ℝ

noncomputable def angle : AngleType := by
  intro V P _ _ _ _ _ a b c
  exact EuclideanGeometry.angle a b c

def OangleType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)],
    P → P → P → Real.Angle

noncomputable def oangle : OangleType := by
  intro V P _ _ _ _ _ _ a b c
  exact EuclideanGeometry.oangle a b c

def AngleMemIcc : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P] (a b c : P),
    angle a b c ∈ Set.Icc 0 Real.pi

end Euclidean

end JointGeometry.Specs.GEO03
