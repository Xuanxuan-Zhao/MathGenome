import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! GEO-06 D02.05, tubular uniqueness relative to the zero section. -/

set_option autoImplicit false

namespace Specs.Geo06.TubularUniqueness

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Specs.Geo06.TubularParametrizations
open Bundle Filter Set
open scoped Topology

universe u v w

/-- Joint smoothness on the closed time interval uses genuine local extensions
in the time coordinate and in the ambient model of the source chart. -/
def IsSmoothFamilyOn {d e : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (P : SmoothManifold d a X) (Q : SmoothManifold e b Y)
    (H : ℝ × X → Y) (U : Set X) : Prop :=
  let D := Icc (0 : ℝ) 1 ×ˢ U
  ∀ z ∈ D, ContinuousWithinAt H D z ∧
    ∀ c ∈ P.smoothStructure.val, ∀ k ∈ Q.smoothStructure.val,
      z.2 ∈ c.source → H z ∈ k.source →
        ∃ V : Set (ℝ × Euclidean d), IsOpen V ∧ (z.1, (c z.2).val) ∈ V ∧
          ∃ G : ℝ × Euclidean d → Euclidean e, ContDiffOn ℝ (⊤ : ℕ∞) G V ∧
            (fun y : ℝ × X => G (y.1, (c y.2).val)) =ᶠ[𝓝[D] z]
              (fun y => (k (H y)).val)

section Normal

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {N : NormalBundle S A Subtype.val}

/-- A common open domain and a jointly smooth family of normalized tubes on
that domain, agreeing with the two given maps at the endpoints. -/
def IsotopicOnNeighborhood (τ₀ τ₁ : NormalizedTube N) : Prop :=
  letI := normalTopology N
  ∃ U : Set (NormalTotal N),
    IsOpen U ∧ (∀ p : s, (⟨p, 0⟩ : NormalTotal N) ∈ U) ∧
    U ⊆ τ₀.tube.source ∧ U ⊆ τ₁.tube.source ∧
    ∃ H : ℝ × NormalTotal N → M,
      IsSmoothFamilyOn (normalBundle N).totalManifold A H U ∧
      (∀ z ∈ U, H (0, z) = τ₀.tube.map z) ∧
      (∀ z ∈ U, H (1, z) = τ₁.tube.map z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ τ : NormalizedTube N,
        τ.tube.source = U ∧ τ.tube.map = fun z => H (t, z)

/-- Normalizing means precomposing by the inverse of the specified vertical
quotient bundle isomorphism. -/
def IsNormalization {r : ℕ} {ι : Type v} {E : s → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (θ : UnnormalizedTube B N)
    (τ : NormalizedTube N) : Prop :=
  letI := normalTopology N
  let inv := fun z : NormalTotal N =>
    (⟨z.proj, (θ.normalIso.equiv z.proj).symm z.snd⟩ : TotalSpace (Euclidean r) E)
  τ.tube.source = inv ⁻¹' θ.tube.source ∧ τ.tube.target = θ.tube.target ∧
    ∀ z ∈ τ.tube.source, τ.tube.map z = θ.tube.map (inv z)

end Normal

def normalized_tubes_isotopicType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {N : NormalBundle S A Subtype.val},
    intrinsicBoundary S = ∅ → intrinsicBoundary A = ∅ →
    IsSmoothEmbeddingValue S A Subtype.val →
    ∀ τ₀ τ₁ : NormalizedTube N, IsotopicOnNeighborhood τ₀ τ₁

def tubular_uniquenessType : Prop :=
  ∀ {m n r₀ r₁ : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {N : NormalBundle S A Subtype.val}
    {ι₀ : Type v} {ι₁ : Type w} {E₀ E₁ : s → Type u}
    [∀ p, AddCommGroup (E₀ p)] [∀ p, Module ℝ (E₀ p)]
    [TopologicalSpace (TotalSpace (Euclidean r₀) E₀)]
    [∀ p, AddCommGroup (E₁ p)] [∀ p, Module ℝ (E₁ p)]
    [TopologicalSpace (TotalSpace (Euclidean r₁) E₁)]
    {B₀ : SmoothVectorBundle S r₀ ι₀ E₀} {B₁ : SmoothVectorBundle S r₁ ι₁ E₁},
    intrinsicBoundary S = ∅ → intrinsicBoundary A = ∅ →
    IsSmoothEmbeddingValue S A Subtype.val →
    ∀ (θ₀ : UnnormalizedTube B₀ N) (θ₁ : UnnormalizedTube B₁ N),
      ∃ τ₀ τ₁ : NormalizedTube N,
        IsNormalization θ₀ τ₀ ∧ IsNormalization θ₁ τ₁ ∧ IsotopicOnNeighborhood τ₀ τ₁

end Specs.Geo06.TubularUniqueness
