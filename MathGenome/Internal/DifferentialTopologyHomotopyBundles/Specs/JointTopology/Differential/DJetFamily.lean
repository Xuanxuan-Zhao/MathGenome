import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetAtlas

namespace JointTopology.JetFamily
open SmoothManifolds SmoothManifolds.ModelData JetAtlas Filter Topology Set
noncomputable section
universe u v
variable {m n q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Vertical (m n r : ℕ) := Euclidean n × Arrays m n r

/-- Joint smoothness in linear parameters and manifold coordinates. -/
def SmoothAt (S : Manifold m a M) (T : Manifold n b N) (F : E → M → N) (p : E) (x : M) :=
  ContinuousAt (fun z : E × M => F z.1 z.2) (p,x) ∧
  ∀ (c : Chart S) (d : Chart T), x ∈ c.val.source → F p x ∈ d.val.source →
    ∃ G : E × Euclidean m → Euclidean n, ∃ U, IsOpen U ∧ (p,(c.val x).val) ∈ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
      ∀ᶠ z : E × M in 𝓝 (p,x), G (z.1,(c.val z.2).val) = (d.val (F z.1 z.2)).val

def Through (f : SmoothMaps S T) (C : Set M) (F : E → SmoothMaps S T) (R : ℝ) :=
  0 < R ∧ F 0 = f ∧ (∀ p ∈ Metric.ball 0 R, ∀ x, SmoothAt S T (fun t => (F t).val) p x) ∧
    ∃ B : Set M, IsCompact B ∧ Disjoint B C ∧ ∀ p ∈ Metric.ball 0 R, ∀ x ∉ B, (F p).val x = f.val x

def Represents (r : ℕ) (F : E → SmoothMaps S T) (p : E) (x : M)
    (J : E → Vertical m n r) :=
  ∃ (c : Chart S) (d : Chart T), ∀ᶠ t in 𝓝 p,
    HasJetCoordinates c.val d.val (jetExtension r (F t) x) ((c.val x).val,J t)

/-- Varying a parameter along L leaves all other germs unchanged locally. -/
def Block (r : ℕ) (F : E → SmoothMaps S T) (p : E) (x : Fin q → M) (i : Fin q) :=
  ∃ (J : E → Vertical m n r) (L : Vertical m n r →L[ℝ] E),
    Represents r F p (x i) J ∧ DifferentiableAt ℝ J p ∧
    Function.Surjective ((fderiv ℝ J p).comp L) ∧
    ∀ j, j ≠ i → ∀ᶠ z : Vertical m n r × M in 𝓝 (0,x j),
      (F (p + L z.1)).val z.2 = (F p).val z.2

def Onto (r : ℕ) (F : E → SmoothMaps S T) (p : E) (x : Fin q → M) :=
  ∃ J : E → Fin q → Vertical m n r, (∀ i, Represents r F p (x i) (fun t => J t i)) ∧
    DifferentiableAt ℝ J p ∧ Function.Surjective (fderiv ℝ J p)

def relativeType : Prop :=
  ∀ {m n q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold m a M} {T : Manifold n b N},
    IsBoundaryless S → IsBoundaryless T → 1 ≤ q → ∀ (r : ℕ) (f : SmoothMaps S T)
    (C : Set M), IsClosed C → ∀ K : Set ((Fin q → M) × Fin q), IsCompact K →
    (∀ z ∈ K, Function.Injective z.1 ∧ z.1 z.2 ∉ C) →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (F : E → SmoothMaps S T) (R : ℝ) (U : Set ((Fin q → M) × Fin q)),
      Through f C F R ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ z ∈ U, Function.Injective z.1 ∧ z.1 z.2 ∉ C ∧ ∀ p ∈ Metric.ball 0 R, Block r F p z.1 z.2

def fullType : Prop :=
  ∀ {m n q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold m a M} {T : Manifold n b N},
    IsBoundaryless S → IsBoundaryless T → 1 ≤ q → ∀ (r : ℕ) (f : SmoothMaps S T)
    (K : Set (Fin q → M)), IsCompact K → (∀ x ∈ K, Function.Injective x) →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (F : E → SmoothMaps S T) (R : ℝ) (U : Set (Fin q → M)),
      Through f ∅ F R ∧ IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, Function.Injective x ∧ ∀ p ∈ Metric.ball 0 R, Onto r F p x
end
end JointTopology.JetFamily
