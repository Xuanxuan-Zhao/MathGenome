import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetAtlas
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.LinearAlgebra.Quotient.Defs

namespace JointTopology.RankJets
open SmoothManifolds SmoothManifolds.ModelData JetAtlas Filter Topology
noncomputable section
universe u v
variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

def linearPart (p : JetCoordinates m n 1) : Euclidean m →L[ℝ] Euclidean n :=
  continuousMultilinearCurryFin1 ℝ (Euclidean m) (Euclidean n) (p.2.2 0).val

def rank (p : JetCoordinates m n 1) : ℕ :=
  Module.finrank ℝ (LinearMap.range (linearPart p).toLinearMap)

def locus (S : Manifold m a M) (T : Manifold n b N) (k : ℕ) : Set (Jet S T 1) :=
  {z | ∃ (c : Chart S) (d : Chart T) (p : JetCoordinates m n 1), HasJetCoordinates c.val d.val z p ∧ rank p = k}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def SmoothNear (g : E → F) (x : E) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g U

/-- Local regular level definition of an embedded submanifold at a point. -/
def RegularAt (s : Set E) (x : E) (g : E → F) : Prop :=
  SmoothNear g x ∧ Function.Surjective (fderiv ℝ g x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ s ↔ g y = 0

def CodimAt (s : Set E) (x : E) (l : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V),
    Module.finrank ℝ V = l ∧ ∃ g : E → V, RegularAt s x g

/-- In source and jet charts the differential projects onto the quotient
by the tangent space of the rank stratum. -/
def Transverse (f : SmoothMaps S T) (k : ℕ) : Prop :=
  ∀ x, jetExtension 1 f x ∈ locus S T k →
    ∃ (c : Chart S) (d : Chart T) (G : Euclidean m → JetCoordinates m n 1),
      SmoothNear G (c.val x).val ∧
      (∀ᶠ y in 𝓝 x, HasJetCoordinates c.val d.val (jetExtension 1 f y) (G (c.val y).val)) ∧
      ∀ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
        (g : JetCoordinates m n 1 → V),
        RegularAt {p | rank p = k} (G (c.val x).val) g →
        Function.Surjective ((LinearMap.ker (fderiv ℝ g (G (c.val x).val)).toLinearMap).mkQ.comp
          (fderiv ℝ G (c.val x).val).toLinearMap)

def ranksType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}, IsBoundaryless S → IsBoundaryless T →
    ∀ k ≤ min m n,
    (∀ (c : Chart S) (d : Chart T) (z : Jet S T 1) p, HasJetCoordinates c.val d.val z p →
      (z ∈ locus S T k ↔ rank p = k)) ∧
    (∀ p : JetCoordinates m n 1, rank p = k →
      CodimAt {q | rank q = k} p ((m-k)*(n-k))) ∧
    ∀ f : SmoothMaps S T, Transverse f k →
    ∀ x, jetExtension 1 f x ∈ locus S T k →
    ∃ c : Chart S, x ∈ c.val.source ∧
      CodimAt ((fun y => (c.val y).val) '' (c.val.source ∩ (jetExtension 1 f ⁻¹' locus S T k)))
        (c.val x).val ((m-k)*(n-k))
end
end JointTopology.RankJets
