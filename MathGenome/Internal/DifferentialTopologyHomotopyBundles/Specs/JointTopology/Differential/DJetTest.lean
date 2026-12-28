import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetFamily
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Parametric

namespace JointTopology.JetTest
open SmoothManifolds SmoothManifolds.ModelData JetAtlas Filter Topology Set
noncomputable section
universe u v
variable {m n r q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

abbrev Power (S : Manifold m a M) (T : Manifold n b N) (r q : ℕ) :=
  Fin q → Jet S T r
abbrev Base (m q : ℕ) := Fin q → Euclidean m
abbrev Space (m n r q : ℕ) := Fin q → JetCoordinates m n r

def Compatible [TopologicalSpace (Jet S T r)]
    (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r)) :=
  ∀ i, (e i).source = domain i.1 i.2 r ∧ (e i).target = region i.1 i.2 r ∧
    ∀ z p, HasJetCoordinates i.1.val i.2.val z p ↔ z ∈ (e i).source ∧ e i z = p

variable [TopologicalSpace (Jet S T r)]
  (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r))

def productChart (i : Fin q → Index S T) :=
  OpenPartialHomeomorph.pi (fun j => e (i j))

def base (i : Fin q → Index S T) (x : Fin q → M) : Base m q :=
  fun j => ((i j).1.val (x j)).val

def jets (r : ℕ) (f : SmoothMaps S T) (x : Fin q → M) : Power S T r q :=
  fun j => jetExtension r f (x j)

/-- Regular local equations in product coordinates. Codimension may vary locally. -/
def Defines (Z : Set (Power S T r q)) (i : Fin q → Index S T)
    {k : ℕ} (D : Space m n r q → Euclidean k) (w : Space m n r q) :=
  (∀ᶠ y in 𝓝 w, (productChart e i).symm y ∈ Z ↔ D y = 0) ∧
  (∃ U, IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) D U) ∧
  Function.Surjective (fderiv ℝ D w)

def Embedded (Z : Set (Power S T r q)) :=
  ∀ z ∈ Z, Function.Injective (fun j => jetSource (z j)) ∧
    ∀ i, z ∈ (productChart e i).source →
      ∃ k D, Defines e Z i (k := k) D (productChart e i z)

/-- The derivative onto normal coordinates tests the tangent quotient. -/
def Transverse (Z : Set (Power S T r q)) (f : SmoothMaps S T) (x : Fin q → M) :=
  ∃ i, jets r f x ∈ (productChart e i).source ∧
    ∃ (k : ℕ) (D : Space m n r q → Euclidean k),
    Defines e Z i D (productChart e i (jets r f x)) ∧
    ∃ G : Base m q → Euclidean k,
      (∀ᶠ y in 𝓝 x, G (base i y) = D (productChart e i (jets r f y))) ∧
      DifferentiableAt ℝ G (base i x) ∧ Function.Surjective (fderiv ℝ G (base i x))

def test (Z : Set (Power S T r q)) (K : Set (Fin q → M)) (L : Set (Power S T r q)) :=
  {f : SmoothMaps S T | ∀ x ∈ K, jets r f x ∈ L → Transverse e Z f x}

def band {T : Manifold 1 .euclidean ℝ} (u₀ : SmoothMaps S T) :=
  {f : SmoothMaps S T | ∀ x, |f.val x - u₀.val x| ≤ 1}

def Standard (T : Manifold 1 .euclidean ℝ) :=
  ∃ (c : Chart T) (A : ℝ ≃L[ℝ] Euclidean 1), c.val.source = univ ∧ ∀ x, (c.val x).val = A x

def generalType : Prop :=
  ∀ {m n r q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold m a M} {T : Manifold n b N},
    IsBoundaryless S → IsBoundaryless T → 1 ≤ q →
    ∀ [TopologicalSpace (Jet S T r)]
    (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r)), Compatible e →
    ∀ (Z : Set (Power S T r q)), Embedded e Z →
    ∀ K : Set (Fin q → M), IsCompact K → (∀ x ∈ K, Function.Injective x) →
    ∀ L, IsCompact L → L ⊆ Z →
    letI := smoothTopology S T
    IsOpen (test e Z K L) ∧ Dense (test e Z K L)

def bandType : Prop :=
  ∀ {m r q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {T : Manifold 1 .euclidean ℝ},
    IsBoundaryless S → Standard T → 1 ≤ q →
    ∀ [TopologicalSpace (Jet S T r)]
    (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m 1 r)), Compatible e →
    ∀ (Z : Set (Power S T r q)), Embedded e Z →
    ∀ K : Set (Fin q → M), IsCompact K → (∀ x ∈ K, Function.Injective x) →
    ∀ L, IsCompact L → L ⊆ Z → ∀ u₀ : SmoothMaps S T,
    letI := smoothTopology S T
    IsOpen ((Subtype.val : band u₀ → SmoothMaps S T) ⁻¹' test e Z K L) ∧
      Dense ((Subtype.val : band u₀ → SmoothMaps S T) ⁻¹' test e Z K L)
end
end JointTopology.JetTest
