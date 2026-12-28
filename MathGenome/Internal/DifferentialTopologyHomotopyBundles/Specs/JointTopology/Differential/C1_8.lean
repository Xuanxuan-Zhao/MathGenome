import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiagonal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Transverse

namespace JointTopology.FiberProduct
open Diagonal SmoothManifolds SmoothManifolds.ModelData LinearMap
universe u v
variable {m n k : ℕ} {a b c : ModelKind} {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev locus (f : X → Z) (g : Y → Z) : Set (X × Y) := {p | f p.1 = g p.2}

def tangentFormula (A : Manifold m a X) (B : Manifold n b Y) (T : Manifold k c Z)
    (f : X → Z) (g : Y → Z) (P : Manifold (m+n) .euclidean (X × Y))
    (S : Manifold (m+n-k) .euclidean (locus f g)) : Prop :=
  ∀ (x : X) (y : Y) (h : f x = g y),
    ∃ (U : Fiber A x) (V : Fiber B y) (F : Fiber T (f x))
      (W : Fiber P (x,y)) (H : Fiber S ⟨(x,y),h⟩),
    letI := U.group; letI := U.module; letI := V.group; letI := V.module
    letI := F.group; letI := F.module
    letI := (move T h F).group; letI := (move T h F).module
    letI := W.group; letI := W.module; letI := H.group; letI := H.module
    ∃ (E : Tangent P (x,y) ≃ₗ[ℝ] Tangent A x × Tangent B y) , ∃ L K I,
      HasDifferential P A Prod.fst (x,y) W U ((fst ℝ _ _).comp E.toLinearMap) ∧
      HasDifferential P B Prod.snd (x,y) W V ((snd ℝ _ _).comp E.toLinearMap) ∧
      HasDifferential A T f x U F L ∧ HasDifferential B T g y V (move T h F) K ∧
      HasDifferential S P Subtype.val ⟨(x,y),h⟩ H W I ∧ Function.Injective I ∧
      ∀ v w, (v,w) ∈ range (E.toLinearMap.comp I) ↔ L v = back T h F (K w)

def theoremType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Manifold m a X) (B : Manifold n b Y) (T : Manifold k c Z)
    (f : X → Z) (g : Y → Z), IsBoundaryless A → IsBoundaryless B → IsBoundaryless T →
    IsSmooth A T f → IsSmooth B T g → (∀ x y, SumAt A B T f g x y) →
    IsClosed (locus f g) ∧
    ((locus f g).Nonempty → (m+n-k)+k = m+n) ∧
    ∃ (P : Manifold (m+n) .euclidean (X × Y))
      (S : Manifold (m+n-k) .euclidean (locus f g)),
      Product A B P ∧ IsBoundaryless S ∧ IsSmoothEmbedding S P Subtype.val ∧
      tangentFormula A B T f g P S ∧
      IsSmooth S A (fun p => p.val.1) ∧ IsSmooth S B (fun p => p.val.2) ∧
      ∀ {d : ℕ} {e : ModelKind} {D : Type v} [TopologicalSpace D]
        (C : Manifold d e D) (i : D → X) (j : D → Y),
        IsSmooth C A i → IsSmooth C B j → (∀ t, f (i t) = g (j t)) →
        ∃! l : D → locus f g, IsSmooth C S l ∧
          (∀ t, (l t).val.1 = i t) ∧ (∀ t, (l t).val.2 = j t)
end JointTopology.FiberProduct
