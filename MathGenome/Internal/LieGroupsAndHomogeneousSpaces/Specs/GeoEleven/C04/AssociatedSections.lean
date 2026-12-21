import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.AssociatedBundle

open Set Topology TopologicalSpace MulOpposite
open scoped Manifold ContDiff

namespace Specs.GeoEleven.AssociatedSections

open Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.AssociatedBundle

section

variable {EB EP EH EF : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {B P H F : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace H] [ChartedSpace EH H]
  [TopologicalSpace F] [ChartedSpace EF F]
  [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F]

/-- Quotient bundle charts, unique fiber representatives in every principal frame,
and the smooth and continuous section correspondences on the same quotient. -/
def associatedSectionsStatement : Prop :=
  ∀ [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EP]
    [FiniteDimensional ℝ EH] [FiniteDimensional ℝ EF]
    [T2Space B] [T2Space P] [T2Space H] [T2Space F]
    [SecondCountableTopology B] [SecondCountableTopology P]
    [SecondCountableTopology H] [SecondCountableTopology F]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
    [LieGroup 𝓘(ℝ, EH) ∞ H] [IsManifold 𝓘(ℝ, EF) ∞ F]
    [ContMDiffSMul 𝓘(ℝ, EH) 𝓘(ℝ, EF) ∞ H F]
    (π : P → B) (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π)
    {ι : Type*} (c : ι → PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π),
    (∀ b : B, ∃ i, b ∈ (c i).baseSet) →
    let Q := Total H P F
    let β : Q → B := base π hp.2.2.2.1
    T2Space Q ∧ SecondCountableTopology Q ∧
    ∃ C : ChartedSpace (EB × EF) Q,
      letI := C
      IsManifold 𝓘(ℝ, EB × EF) ∞ Q ∧
      ContMDiff 𝓘(ℝ, EB × EF) 𝓘(ℝ, EB) ∞ β ∧
      (Nonempty F → SmoothFiberBundleValue (EB := EB) (EP := EB × EF) (EF := EF) β F) ∧
      ContMDiff (𝓘(ℝ, EP).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EB × EF) ∞
        (fun x : P × F => mk (H := H) x.1 x.2) ∧
      (∀ q : Q, ∃ W : Opens Q, q ∈ W ∧ ∃ l : W → P × F,
        ContMDiff 𝓘(ℝ, EB × EF) (𝓘(ℝ, EP).prod 𝓘(ℝ, EF)) ∞ l ∧
        ∀ x : W, mk (H := H) (l x).1 (l x).2 = x.val) ∧
      ∃ d : ι → BundleChart (EB := EB) (EP := EB × EF) (EF := EF) β F,
        (∀ i, (d i).baseSet = (c i).baseSet) ∧
        (∀ i (p : P) (f : F), π p ∈ (c i).baseSet →
          (d i).chart (mk (H := H) p f) = (π p, ((c i).chart p).2 • f)) ∧
        (∀ i (b : B) (f : F), b ∈ (c i).baseSet →
          (d i).chart.symm (b, f) = mk (H := H) (unitSection (c i) b) f) ∧
        (∀ i j (b : B) (f : F), b ∈ (c i).baseSet → b ∈ (c j).baseSet →
          (d i).chart ((d j).chart.symm (b, f)) =
            (b, ((c i).chart (unitSection (c j) b)).2 • f)) ∧
        (∀ (p : P) (q : Q), β q = π p → ∃! f : F, mk (H := H) p f = q) ∧
        (∃ e : EquivariantMaps (EP := EP) (EF := EF) (H := H) (P := P) (F := F) ≃
            {s : B → Q // SmoothBundleSectionValue (EB := EB) (EP := EB × EF) β s},
          ∀ u p, (e u).val (π p) = mk (H := H) p (u.val p)) ∧
        ∃ e : {u : P → F // Continuous u ∧ ∀ p (h : H), u (op h • p) = h⁻¹ • u p} ≃
            {s : B → Q // Continuous s ∧ ∀ b, β (s b) = b},
          ∀ u p, (e u).val (π p) = mk (H := H) p (u.val p)

end

def associatedSectionsType.{uI} : Prop :=
  ∀ {EB EP EH EF : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    {B P H F : Type*}
    [TopologicalSpace B] [ChartedSpace EB B]
    [TopologicalSpace P] [ChartedSpace EP P]
    [TopologicalSpace H] [ChartedSpace EH H]
    [TopologicalSpace F] [ChartedSpace EF F]
    [Group H] [MulAction Hᵐᵒᵖ P] [MulAction H F],
    associatedSectionsStatement.{_, _, _, _, _, _, _, _, uI} (EB := EB) (EP := EP) (EH := EH) (EF := EF)
      (B := B) (P := P) (H := H) (F := F)

end Specs.GeoEleven.AssociatedSections
