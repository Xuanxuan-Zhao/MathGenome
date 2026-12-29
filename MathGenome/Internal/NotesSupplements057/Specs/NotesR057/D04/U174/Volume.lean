import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Geometry
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.RegularDomainRiemannManifoldBridge

/-! R057-D04-174 and R057-D04-176. Standard orientations and scalar volume. -/
noncomputable section
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C12.RegularDomainRiemannManifoldBridge.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open NotesR057.D04.U173

namespace NotesR057.D04.U174

def StandardPiece {d : ℕ} {O : Set (E (d+1))} : MixedPiece d (d+1) O → Prop
  | .inl a => ∀ x ∈ cube (d+1), 0 < (fderiv ℝ (cellExtension a) x).det
  | .inr m => IsAmbientOrientation m.orientation

def mixed_ambient_orientationType : Prop :=
  ∀ {d : ℕ} {O : Set (E (d+1))} {ι : Type} [Fintype ι]
    {p : ι → MixedPiece d (d+1) O} {D : GeometricDecomposition (d+1) (d+1) O}
    {e : Fin D.count ≃ ι}, MixedDisplay p D e → (∀ i, StandardPiece (p i)) →
    ∀ i, IsAmbientOrientation (D.orientation i)

def mixed_volumeType : Prop :=
  ∀ {d : ℕ} {O : Set (E (d+1))}, IsOpen O →
  ∀ {ι : Type} [Fintype ι] (p : ι → MixedPiece d (d+1) O),
    (∀ i, (p i).admissible) → (∀ i, StandardPiece (p i)) →
    (∀ i j, i ≠ j → ∃ T : Set (Set (E (d+1))), T.Countable ∧
      (∀ B ∈ T, LowerPiece d (d+1) B) ∧ (p i).carrier ∩ (p j).carrier ⊆ ⋃₀ T) →
  ∃ D : GeometricDecomposition (d+1) (d+1) O, ∃ e : Fin D.count ≃ ι,
    MixedDisplay p D e ∧ (∀ i, IsAmbientOrientation (D.orientation i)) ∧
    ∀ f : E (d+1) → ℝ, ContinuousOn f O →
      let U := ⋃ i, (p i).carrier
      let η := fun x => f x • omega (d+1)
      Jordan U ∧ RegionIntegrable (fun x : U => f x) ∧
      regionIntegral (fun x : U => f x) = geometricUnionIntegral D η ∧
      (∀ i, ∃ v, (p i).HasIntegral η v) ∧
      ∀ v : ι → ℝ, (∀ i, (p i).HasIntegral η (v i)) →
        geometricUnionIntegral D η = ∑ i, v i

end NotesR057.D04.U174
