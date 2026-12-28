import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHessian

namespace JointTopology.Exhaustion
open SmoothManifolds ModelData JetAtlas JetTest MorseData Filter Topology Set
universe u
variable {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {R : Manifold 1 .euclidean ℝ}

def stationary (z : Jet S R 1) : Prop :=
  ∀ (i : Index S R) p, HasJetCoordinates i.1.val i.2.val z p → p.2.2 0 = 0

def single (S : Manifold n a M) (R : Manifold 1 .euclidean ℝ) :
    Set (Power S R 1 1) := {z | stationary (z 0)}

def double (S : Manifold n a M) (R : Manifold 1 .euclidean ℝ) :
    Set (Power S R 1 2) :=
  {z | Function.Injective (fun j => jetSource (z j)) ∧
    (∀ j, stationary (z j)) ∧ jetTarget (z 0) = jetTarget (z 1)}

def codim [TopologicalSpace (Jet S R 1)]
    (e : Index S R → OpenPartialHomeomorph (Jet S R 1) (JetCoordinates n 1 1))
    (Z : Set (Power S R 1 q)) (k : ℕ) : Prop :=
  ∀ z ∈ Z, Function.Injective (fun j => jetSource (z j)) ∧
    ∀ i, z ∈ (productChart e i).source →
      ∃ D, Defines e Z i (k := k) D (productChart e i z)

def testsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (R : Manifold 1 .euclidean ℝ), IsBoundaryless S → Standard R →
    ∀ [TopologicalSpace (Jet S R 1)]
    (e : Index S R → OpenPartialHomeomorph (Jet S R 1) (JetCoordinates n 1 1)), Compatible e →
    codim e (single S R) n ∧ codim e (double S R) (2*n+1) ∧
    ∀ f : SmoothMaps S R,
      (∀ p, stationary (jetExtension 1 f p) ↔ IsCritical S f.val p) ∧
      (∀ p, IsCritical S f.val p →
        (Transverse e (single S R) f (fun _ => p) ↔ IsNondegenerateCritical S f.val p)) ∧
      (∀ x, jets 1 f x ∈ double S R → ¬ Transverse e (double S R) f x)

def exhaustionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), IsBoundaryless S → 1 ≤ n →
    ∃ h₀ h : M → ℝ, IsSmoothReal S h₀ ∧ (∀ p, 0 ≤ h₀ p) ∧
      (∀ t, IsCompact (sublevel h₀ t)) ∧ (∀ p, |h p - h₀ p| ≤ 1) ∧
      BddBelow (range h) ∧ (∀ t, IsCompact (sublevel h t)) ∧ IsMorse S h ∧
      (∀ p, IsCritical S h p → ∀ᶠ q in 𝓝 p, IsCritical S h q → q = p) ∧
      InjOn h {p | IsCritical S h p}

end JointTopology.Exhaustion
