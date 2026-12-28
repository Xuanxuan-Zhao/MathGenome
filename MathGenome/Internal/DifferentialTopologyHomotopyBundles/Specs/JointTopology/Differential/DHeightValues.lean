import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DExhaustion
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularLevels

namespace JointTopology.HeightValues
open SmoothManifolds ModelData RegularLevelData JetAtlas JetTest MorseData Filter Topology Set
noncomputable section
universe u
variable {n d k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {T : Manifold d .euclidean (Euclidean d)}

def equalHeight (h : M → ℝ) (x : Fin (k+1) → M) : Prop :=
  Function.Injective x ∧ ∀ j : Fin k, h (x 0) = h (x j.succ)

def locus (S : Manifold n a M) (T : Manifold d .euclidean (Euclidean d))
    (h : M → ℝ) (k : ℕ) : Set (Power S T 0 (k+1)) :=
  {z | equalHeight h (fun j => jetSource (z j)) ∧
    ∀ j : Fin k, jetTarget (z 0) = jetTarget (z j.succ)}

def coords {q : ℕ} (c : Fin q → Chart S) (x : Fin q → M) : Base n q :=
  fun j => ((c j).val (x j)).val

def Regular {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E → F) (p : E) : Prop :=
  (∃ U, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) D U) ∧
    Function.Surjective (fderiv ℝ D p)

def testsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), IsBoundaryless S → 1 ≤ n →
    ∀ h : M → ℝ, IsSmoothReal S h → InjOn h {p | IsCritical S h p} →
    ∀ k : ℕ, (k = 1 ∨ k = 2) →
    (∀ x : Fin (k+1) → M, equalHeight h x →
      ∀ c : Fin (k+1) → Chart S, (∀ j, x j ∈ (c j).val.source) →
      ∃ D : Base n (k+1) → Euclidean k, Regular D (coords c x) ∧
        ∀ᶠ y in 𝓝 x, ∀ j : Fin k, D (coords c y) j = h (y 0) - h (y j.succ)) ∧
    ∀ T : Manifold (2*n-1) .euclidean (Euclidean (2*n-1)), HasStandardEuclideanChart T →
    ∀ [TopologicalSpace (Jet S T 0)]
      (e : Index S T → OpenPartialHomeomorph (Jet S T 0) (JetCoordinates n (2*n-1) 0)),
      Compatible e → ∀ z ∈ locus S T h k, ∀ i, z ∈ (productChart e i).source →
        ∃ D, Defines e (locus S T h k) i (k := 2*n*k) D (productChart e i z)

def pair (h : M → ℝ) (g : M → Euclidean d) (y : Fin 2 → M) :=
  (h (y 0) - h (y 1), g (y 0) - g (y 1))

def generalType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), IsBoundaryless S → 1 ≤ n →
    ∀ h : M → ℝ, IsSmoothReal S h → InjOn h {p | IsCritical S h p} →
    ∀ T : Manifold (2*n-1) .euclidean (Euclidean (2*n-1)), HasStandardEuclideanChart T →
    letI := smoothTopology S T
    ∃ A : Set (SmoothMaps S T), IsResidual A ∧ Dense A ∧ ∀ g ∈ A,
      (∀ x : Fin 2 → M, Function.Injective x → pair h g.val x = 0 →
        (∃ c : Fin 2 → Chart S, (∀ j, x j ∈ (c j).val.source) ∧
          ∃ D : Base n 2 → ℝ × Euclidean (2*n-1), Regular D (coords c x) ∧
            ∀ᶠ y in 𝓝 x, D (coords c y) = pair h g.val y) ∧
        ∀ᶠ y in 𝓝 x, pair h g.val y = 0 → y = x) ∧
      ∀ x : Fin 3 → M, Function.Injective x →
        ¬ (∀ j : Fin 2, (h (x 0),g.val (x 0)) = (h (x j.succ),g.val (x j.succ)))

end
end JointTopology.HeightValues
