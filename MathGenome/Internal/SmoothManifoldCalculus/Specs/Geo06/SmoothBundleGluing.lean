import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleGluing

/-! Independent contracts for GEO-06 C02.06(a), using the canonical bundle
data over the ordinary Euclidean and half-space manifold models. -/

namespace Specs.Geo06.SmoothBundleGluing

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleData Bundle Set

universe u v w z

/-- The base cover can have any index type. The transitions are functions on
the subtypes of actual overlaps, with values linear automorphisms of the
coordinate fiber and smoothness tested by local ambient extension. -/
def OverlapCocycleType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
    SmoothManifold n a M → ℕ → (ι : Type v) → Type (max u v)

def OverlapCocycleValue : OverlapCocycleType.{u,v} := @BundleData.OverlapCocycle

/-- The shared bundle structure includes the Hausdorff, second-countable
smooth total space, fiber-linear local trivializations and the smoothness of
the projection, zero section, fiberwise addition and scalar multiplication. -/
def SmoothVectorBundleType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
    SmoothManifold n a M → (r : ℕ) → (ι : Type v) → (E : M → Type w) →
    [∀ p, AddCommGroup (E p)] → [∀ p, Module ℝ (E p)] →
    [TopologicalSpace (TotalSpace (Euclidean r) E)] → Type (max u v w)

def SmoothVectorBundleValue : SmoothVectorBundleType.{u,v,w} := @BundleData.SmoothVectorBundle

/-- A smooth realization of the given cover and every given transition. The
totalized transition data are a witness whose restriction agrees with the
input; in particular the input supplies no values off the overlaps. -/
def exists_gluedBundle_fromOverlapType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} (C : OverlapCocycle S r ι),
    ∃ D : SmoothCocycle S r ι,
      (∀ i, D.baseSet i = C.baseSet i) ∧
      (∀ i j p (hi : p ∈ C.baseSet i) (hj : p ∈ C.baseSet j),
        D.g i j p = C.g i j ⟨p, hi, hj⟩) ∧
      Nonempty (GluedBundle D)

/-- The isomorphism is over the identity on the base, agrees with every
specified trivialization, and is smooth in both directions on total spaces. -/
def exists_unique_bundleIsomorphism_fromOverlapType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} (C : OverlapCocycle S r ι)
    {E : M → Type w} {F : M → Type z}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean r) F)]
    (B : SmoothVectorBundle S r ι E) (D : SmoothVectorBundle S r ι F),
    RealizesOverlap C B → RealizesOverlap C D →
      ∃! f : (p : M) → E p ≃ₗ[ℝ] F p,
        IsSmoothMap B.totalManifold D.totalManifold (fun q => ⟨q.proj, f q.proj q.snd⟩) ∧
        IsSmoothMap D.totalManifold B.totalManifold
          (fun q => ⟨q.proj, (f q.proj).symm q.snd⟩) ∧
        PreservesTrivializations B D f

end Specs.Geo06.SmoothBundleGluing
