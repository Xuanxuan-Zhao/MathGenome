import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ConstantRankBundleMorphisms

/-! The quotient clause of GEO-06 C02.06(c). -/

namespace Specs.Geo06.SmoothBundleQuotients

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.QuotientData Bundle
open Specs.Geo06.ConstantRankBundleMorphisms (IsSmoothSubbundleValue SmoothBundleMorphismValue)

universe u v w z t

/-- The quotient bundle has the actual fibers (E_p/K_p), has rank (r-k),
and has smooth canonical projection by the projection field of `SmoothQuotient`.
Its projection is surjective with kernel `K`, and every smooth bundle morphism
vanishing on `K` factors uniquely through it by a smooth bundle morphism. -/
def exists_smoothQuotientType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (k : ℕ) (K : (p : M) → Submodule ℝ (E p)),
    IsSmoothSubbundleValue B k K →
    ∃ Q : SmoothQuotient.{u,v,w,z,t} B K k,
      (∀ p, Function.Surjective (quotientProjection K p) ∧
        LinearMap.ker (quotientProjection K p) = K p) ∧
      (letI := Q.topology
       ∀ {s : ℕ} {κ : Type t} {F : M → Type z}
         [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
         [TopologicalSpace (TotalSpace (Euclidean s) F)]
         (D : SmoothVectorBundle S s κ F)
         (A : SmoothBundleMorphismValue B D),
         VanishesOn K A.linearMap →
         ∃! L : SmoothBundleMorphismValue Q.bundle D,
           ∀ p, (L.linearMap p).comp (quotientProjection K p) = A.linearMap p)

end Specs.Geo06.SmoothBundleQuotients
