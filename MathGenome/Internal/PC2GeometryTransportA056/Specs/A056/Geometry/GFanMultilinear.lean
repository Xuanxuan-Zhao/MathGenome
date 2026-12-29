import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanPerturb
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GRidgeCoordinates
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedFaces
import Mathlib.LinearAlgebra.Multilinear.Curry

noncomputable section
universe u
namespace A056.Geometry.FanVolume
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev Coord (K : ConvexBody V) := ↥(unitFacetNormals K) → ℝ
abbrev Form (K : ConvexBody V) (n : ℕ) := MultilinearMap ℝ (fun _ : Fin n => Coord K) ℝ
def Actual (K L : ConvexBody V) : Prop :=
  IsFullPolytope (L : Set V) ∧ SameNormalFan (K : Set V) (L : Set V)

def Supports (K : ConvexBody V) (x : Coord K) (f : V → ℝ) : Prop :=
  ∃ P Q : ConvexBody V, Actual K P ∧ Actual K Q ∧
    x = supportCoordinates K P - supportCoordinates K Q ∧
    ∀ w, f w = bodySupport P w - bodySupport Q w

abbrev Plane {K : ConvexBody V} (i : unitFacetNormals K) := ↥(ℝ ∙ i.val)ᗮ

variable [MeasurableSpace V] [BorelSpace V]
def Agrees (K : ConvexBody V) {n : ℕ} (B : Form K n) : Prop :=
  ∀ P : Fin n → ConvexBody V, (∀ j, Actual K (P j)) →
    B (supportCoordinates K ∘ P) = mixedVolume P

def Symm {K : ConvexBody V} {n : ℕ} (B : Form K n) : Prop :=
  ∀ x (σ : Equiv.Perm (Fin n)), B (x ∘ σ) = B x

structure Facet (K : ConvexBody V) (m : ℕ) (i : unitFacetNormals K) where
  F : ConvexBody (Plane i)
  face : (F : Set (Plane i)) = translatedFace K i.val i.property.1
  simple : IsSimplePolytope (F : Set (Plane i))
  T : Coord K →ₗ[ℝ] Coord F
  maps : ∀ L, Actual K L → ∃ G : ConvexBody (Plane i),
    (G : Set (Plane i)) = translatedFace L i.val i.property.1 ∧ Actual F G ∧
    T (supportCoordinates K L) = supportCoordinates F G
  B : Form F m
  agrees : Agrees F B
  symm : Symm B

end A056.Geometry.FanVolume
namespace A056.Geometry.GFanMultilinearSpec
open FanVolume
def differences : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), IsSimplePolytope (K : Set V) →
    ∀ x : Coord K, ∃! f, Supports K x f

def extension : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {n : ℕ}, Module.finrank ℝ V = n →
    ∀ K : ConvexBody V, IsSimplePolytope (K : Set V) →
    ∃! B : Form K n, Agrees K B ∧ Symm B

def interval : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : V ≃ₗᵢ[ℝ] ℝ)
    (K : ConvexBody V), IsSimplePolytope (K : Set V) →
    ∀ B : Form K 1, Agrees K B → ∀ x f, Supports K x f →
      B (fun _ => x) = f (e.symm 1) + f (-e.symm 1)

def faces : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m+1 → 1 ≤ m →
    ∀ K : ConvexBody V, IsSimplePolytope (K : Set V) →
    ∀ B : Form K (m+1), Agrees K B →
    ∃ D : ∀ i : unitFacetNormals K, Facet K m i,
      ∀ (x : Coord K) (y : Fin m → Coord K),
        ((m+1 : ℕ) : ℝ) * B (Fin.cons x y) =
          ∑ᶠ i : unitFacetNormals K, x i * (D i).B (fun j => (D i).T (y j))
end A056.Geometry.GFanMultilinearSpec
