import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Matching

noncomputable section
open Set
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.NullCovers.Model (ContentZero)
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.PullbackCalculus.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model

namespace Specs.NotesR057.D04.U173.Refine

def integrableType : Prop :=
  ∀ {d n} {O : Set (E n)} (ω : FormField n d), IsCrForm (some 0) O ω →
    ∀ p : WeightedPatch d O,
      RegionIntegrable (fun x : p.patch.region => weightedCoefficient p.patch p.weight ω x)

def invariantType : Prop :=
  ∀ {d n m} {O : Set (E n)} {P : Fin m → Piece d O}
    (ω : FormField n d), IsCrForm (some 0) O ω →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {L : ι → Occurrence P} {R : κ → Occurrence P},
      Refinement L R → patchChainIntegral ω (chain L) = patchChainIntegral ω (chain R)

def transportType : Prop :=
  ∀ {d n} {O : Set (E n)} (ω : FormField n d), IsCrForm (some 0) O ω →
    ∀ (p q : WeightedPatch d O) (δ : ℤ), Transport p q δ →
      patchIntegral p.patch p.weight ω = δ • patchIntegral q.patch q.weight ω

def pointsType : Prop :=
  ∀ {n} {O : Set (E n)} (p : WeightedPatch 0 O) (f : E n → ℝ),
    patchIntegral p.patch p.weight (fun y => scalarCovector (f y)) =
      if (0 : E 0) ∈ p.patch.region then p.weight (p.patch.map 0) * f (p.patch.map 0) else 0

def intersectionsType : Prop :=
  ∀ {d n} {O : Set (E n)} (ω : FormField n d), IsCrForm (some 0) O ω →
    ∀ (p : WeightedPatch d O) {m l : ℕ} (S : Fin m → Set (E d)) (T : Fin l → Set (E d))
      (hS : ∀ i, Jordan (S i)) (hT : ∀ j, Jordan (T j))
      (s : ∀ i, S i ⊆ p.patch.region) (t : ∀ j, T j ⊆ p.patch.region),
    p.patch.region = ⋃ i, S i → p.patch.region = ⋃ j, T j →
    (∀ i j, i ≠ j → ContentZero (S i ∩ S j)) →
    (∀ i j, i ≠ j → ContentZero (T i ∩ T j)) →
    ∃ h : ∀ i j, Jordan (S i ∩ T j),
      let I := fun i j => patchIntegral (restrictPatch p.patch (S i ∩ T j) (h i j)
        (fun _ hx => s i hx.1)) p.weight ω
      (∀ i, patchIntegral (restrictPatch p.patch (S i) (hS i) (s i)) p.weight ω = ∑ j, I i j) ∧
      (∀ j, patchIntegral (restrictPatch p.patch (T j) (hT j) (t j)) p.weight ω = ∑ i, I i j) ∧
      patchIntegral p.patch p.weight ω = ∑ i, ∑ j, I i j

def productsType : Prop :=
  ∀ {d n} {O : Set (E n)} (ω : FormField n d), IsCrForm (some 0) O ω →
    ∀ (p : WeightedPatch d O) {m l : ℕ} (u : Fin m → E n → ℝ) (v : Fin l → E n → ℝ)
      (hu : ∀ i, ContinuousOn (u i) O) (hv : ∀ j, ContinuousOn (v j) O),
    (∀ x ∈ p.patch.region, ∑ i, u i (p.patch.map x) = 1) →
    (∀ x ∈ p.patch.region, ∑ j, v j (p.patch.map x) = 1) →
    let a := fun i => multiplyWeight p (u i) (hu i)
    let b := fun j => multiplyWeight p (v j) (hv j)
    let I := fun i j => patchIntegral p.patch (fun x => p.weight x * u i x * v j x) ω
    (∀ i j, multiplyWeight (a i) (v j) (hv j) = multiplyWeight (b j) (u i) (hu i)) ∧
    (∀ i, patchIntegral p.patch (a i).weight ω = ∑ j, I i j) ∧
    (∀ j, patchIntegral p.patch (b j).weight ω = ∑ i, I i j) ∧
    patchIntegral p.patch p.weight ω = ∑ i, ∑ j, I i j

end Specs.NotesR057.D04.U173.Refine
