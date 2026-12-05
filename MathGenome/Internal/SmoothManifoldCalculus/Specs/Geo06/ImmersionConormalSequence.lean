import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionNormalSequence
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CotangentBundles
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The smooth conormal sequence over the domain of an immersion (D02.01). -/

set_option autoImplicit false

namespace Specs.Geo06.ImmersionConormalSequence

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.CovectorData
open Specs.Geo06.ImmersionNormalSequence
open Specs.Geo06.ManifoldMapClasses (IsImmersionValue)
open Specs.Geo06.TangentDifferential (differentialValue)

/-- The same pulled-back dual charts realize the dual of the pulled-back bundle.
The identification on the actual dual fibers is the identity. -/
def pullback_dualType : Prop :=
  ∀ {m n r : ℕ} {a b : ModelKind} {P : Type*} {M : Type*}
    [TopologicalSpace P] [TopologicalSpace M]
    {T : SmoothManifold m a P} {S : SmoothManifold n b M}
    {ι : Type*} {E : M → Type*} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E)
    (f : P → M) (F : PullbackBundle B T f) (D : DualBundle B),
    letI := F.space.topology
    letI := D.space.topology
    ∀ G : PullbackBundle D.space.bundle T f,
      ∃ H : DualBundle F.space.bundle, H.space = G.space

universe u

/-- Both arrows are smooth morphisms on the canonical dual and pullback
bundles. Fiberwise, the left map is injective with image the annihilator
of the differential image, and the right map is surjective with that kernel. -/
def conormal_exactType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    (T : SmoothManifold m a P) (S : SmoothManifold n b M) (i : P → M),
    Boundaryless T → Boundaryless S →
    ∀ (hi : IsSmoothMap T S i),
    IsImmersionValue T.smoothStructure.val S.smoothStructure.val i →
    ∃ B : NormalBundle T S i,
      letI := B.ambientRealization.space.topology
      letI := B.sourceRealization.space.topology
      letI := B.pullback.space.topology
      letI := normalTopology B
      ∃ (C₀ : DualBundle B.ambientRealization.space.bundle)
        (D₀ : DualBundle B.sourceRealization.space.bundle)
        (Q : DualBundle B.quotient.bundle),
        let C : CotangentBundle S := ⟨B.ambientTangent, B.ambientRealization, C₀⟩
        let D : CotangentBundle T := ⟨B.sourceTangent, B.sourceRealization, D₀⟩
        letI := (cotangentSpace C).topology
        letI := (cotangentSpace D).topology
        letI := Q.space.topology
        ∃ F : Specs.Geo06.CotangentBundles.PulledCotangent S T C i,
          letI := F.space.topology
          ∃ (L : SmoothBundleMorphism Q.space.bundle F.space.bundle)
            (R : SmoothBundleMorphism F.space.bundle (cotangentSpace D).bundle),
            (∀ p, B.differential p = differentialValue T S i hi p) ∧
            (∀ p, L.linearMap p = (normalProjection B p).dualMap) ∧
            (∀ p, R.linearMap p = (differentialValue T S i hi p).dualMap) ∧
            (∀ p, Function.Injective (L.linearMap p) ∧
              LinearMap.range (L.linearMap p) = (normalImage B p).dualAnnihilator ∧
              LinearMap.ker (R.linearMap p) = (normalImage B p).dualAnnihilator ∧
              Function.Surjective (R.linearMap p)) ∧
            IsSmoothSubbundle F.space.bundle (n - m)
              (fun p => (normalImage B p).dualAnnihilator) ∧
            ∃ V : BundleSpace T (n - m) P (fun p => (normalImage B p).dualAnnihilator),
              letI := V.topology
              ∃ e : ∀ p, Module.Dual ℝ (NormalFiber B p) ≃ₗ[ℝ]
                  (normalImage B p).dualAnnihilator,
                (∀ p lam, (e p lam).val = L.linearMap p lam) ∧
                IsSmoothMap Q.space.bundle.totalManifold V.bundle.totalManifold
                  (fun q => ⟨q.proj, e q.proj q.snd⟩) ∧
                IsSmoothMap V.bundle.totalManifold Q.space.bundle.totalManifold
                  (fun q => ⟨q.proj, (e q.proj).symm q.snd⟩) ∧
                IsSmoothMap V.bundle.totalManifold F.space.bundle.totalManifold
                  (fun q => ⟨q.proj, q.snd.val⟩)

end Specs.Geo06.ImmersionConormalSequence
