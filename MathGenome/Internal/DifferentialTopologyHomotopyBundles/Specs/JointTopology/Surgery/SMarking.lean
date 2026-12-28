import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth

namespace JointTopology.Marking
open SmoothManifolds SmoothManifolds.ModelData Filter Topology
noncomputable section
universe u

/-- Each maximal atlas lives directly on the fixed topological space. -/
abbrev marking {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) : X ≃ₜ X :=
  Homeomorph.refl X

def Contracts.markingType := ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X), X ≃ₜ X
def Contracts.markingValue : Contracts.markingType := @marking

abbrev IsAtlasDiffeomorphism {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X) (h : X ≃ₜ X) : Prop :=
  IsSmooth A B h ∧ IsSmooth B A h.symm

def Contracts.IsAtlasDiffeomorphismType := ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X) (h : X ≃ₜ X), Prop
def Contracts.IsAtlasDiffeomorphismValue : Contracts.IsAtlasDiffeomorphismType := @IsAtlasDiffeomorphism

abbrev MarkedIsomorphic {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X) : Prop :=
  IsAtlasDiffeomorphism A B ((marking A).trans (marking B).symm)

def Contracts.MarkedIsomorphicType := ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X), Prop
def Contracts.MarkedIsomorphicValue : Contracts.MarkedIsomorphicType := @MarkedIsomorphic

abbrev UnmarkedDiffeomorphic {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X) : Prop :=
  ∃ h : X ≃ₜ X, IsAtlasDiffeomorphism A B h

def Contracts.UnmarkedDiffeomorphicType := ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X), Prop
def Contracts.UnmarkedDiffeomorphicValue : Contracts.UnmarkedDiffeomorphicType := @UnmarkedDiffeomorphic

abbrev IsTopologicalIsotopy {X : Type u} [TopologicalSpace X] (f g : X ≃ₜ X) (F : unitInterval → X ≃ₜ X) : Prop :=
  F 0 = f ∧ F 1 = g ∧
  Continuous (fun z : X × unitInterval => F z.2 z.1) ∧
  Continuous (fun z : X × unitInterval => (F z.2).symm z.1)

def Contracts.IsTopologicalIsotopyType := ∀ {X : Type u} [TopologicalSpace X] (f g : X ≃ₜ X) (F : unitInterval → X ≃ₜ X), Prop
def Contracts.IsTopologicalIsotopyValue : Contracts.IsTopologicalIsotopyType := @IsTopologicalIsotopy

abbrev HasIsotopicDiffeomorphism {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X) : Prop :=
  ∃ h : X ≃ₜ X, IsAtlasDiffeomorphism A B h ∧
    ∃ F, IsTopologicalIsotopy (Homeomorph.refl X) h F

def Contracts.HasIsotopicDiffeomorphismType := ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X), Prop
def Contracts.HasIsotopicDiffeomorphismValue : Contracts.HasIsotopicDiffeomorphismType := @HasIsotopicDiffeomorphism

/-- The identity in product and cylinder coordinates extends smoothly both ways on a whole end strip. Time is the ambient scalar, including at the upper end. -/
abbrev HasProductCollar {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (C : Manifold (n+1) .halfSpace (X × unitInterval)) (t : unitInterval) : Prop :=
  ∃ V ∈ 𝓝 t, ∀ z : X × unitInterval, z.2 ∈ V →
    ∀ c ∈ A.smoothStructure.val, ∀ d ∈ C.smoothStructure.val,
      z.1 ∈ c.source → z ∈ d.source →
      JointExtension (fun y : X × unitInterval => ((c y.1).val, y.2.val))
        (fun y => (d y).val) z ∧
      JointExtension (fun y => (d y).val) (fun y => (c y.1).val) z ∧
      (∃ U : Set (Euclidean (n+1)), IsOpen U ∧ (d z).val ∈ U ∧
        ∃ G : Euclidean (n+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
          (fun y => G (d y).val) =ᶠ[𝓝 z] (fun y => y.2.val))

def Contracts.HasProductCollarType := ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (C : Manifold (n+1) .halfSpace (X × unitInterval)) (t : unitInterval), Prop
def Contracts.HasProductCollarValue : Contracts.HasProductCollarType := @HasProductCollar

/-- The projection to the standard interval in its ambient real coordinate. The differential uses the full tangent space even on a boundary face. -/
abbrev IsSubmersiveHeight {n : ℕ} {X : Type u} [TopologicalSpace X] (C : Manifold (n+1) .halfSpace (X × unitInterval)) : Prop :=
  ∀ z, ∀ d ∈ C.smoothStructure.val, z ∈ d.source →
    ∃ U : Set (Euclidean (n+1)), IsOpen U ∧ (d z).val ∈ U ∧
      ∃ G : Euclidean (n+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
        (fun y => G (d y).val) =ᶠ[𝓝 z] (fun y => y.2.val) ∧
        Function.Surjective (fderiv ℝ G (d z).val)

def Contracts.IsSubmersiveHeightType := ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] (C : Manifold (n+1) .halfSpace (X × unitInterval)), Prop
def Contracts.IsSubmersiveHeightValue : Contracts.IsSubmersiveHeightType := @IsSubmersiveHeight

abbrev SmoothHeightConcordant {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X) : Prop :=
  ∃ C : Manifold (n+1) .halfSpace (X × unitInterval),
    HasProductCollar A C 0 ∧ HasProductCollar B C 1 ∧ IsSubmersiveHeight C

def Contracts.SmoothHeightConcordantType := ∀ {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] (A : Manifold n a X) (B : Manifold n a X), Prop
def Contracts.SmoothHeightConcordantValue : Contracts.SmoothHeightConcordantType := @SmoothHeightConcordant

end
end JointTopology.Marking
