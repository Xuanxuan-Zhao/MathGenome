import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Partition

noncomputable section
namespace JointTopology.Bundles.SmoothClassify
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames Grass SmoothFrames SmoothGrass
open Specs.Geo0702.Core.Principal
variable {n N : ℕ} {X K : Type} [TopologicalSpace X] [RCLike K]
  {S : Manifold n .euclidean X} {V : VBundle K X}

structure LocalFrame (A : Lift S V) (m : V.Metric) where
  U : Set X
  ho : IsOpen U
  a : ∀ z : U, Std K V.rank ≃ₗ[K] V.E z.val
  orth : ∀ z v w, m.inner z.val (a z v) (a z w) = pairing v w
  smooth : ∀ v, Plot A (openManifold S U ho) (fun z => ⟨z.val,a z v⟩)

/-- Positive orthonormal frames, with the extra locally constant choice of
generator in degree zero (the oriented Stiefel quotient itself is a point). -/
structure Orientation {W : VBundle ℝ X} (A : Lift S W) (m : W.Metric) where
  positive : ∀ x, (Std ℝ W.rank ≃ₗ[ℝ] W.E x) → Prop
  change : ∀ x a b, positive x a → positive x b →
    ∃ g : rotationGroup W.rank, ∀ v, b v = a (g.val.val v)
  cover : ∀ x, ∃ c : LocalFrame A m, x ∈ c.U ∧ ∀ z, positive z.val (c.a z)
  sign : W.rank = 0 → X → Bool
  continuous : ∀ h, Continuous (sign h)

/-- Globally indexed linear maps with all assertions restricted to U.
The sequence convention makes stabilization literal. -/
structure Embedding (A : Lift S V) (m : V.Metric) (U : Set X) (N : ℕ) where
  L : ∀ x, V.E x →ₗ[K] (ℕ → K)
  zero : ∀ x ∈ U, ∀ v i, N ≤ i → L x v i = 0
  iso : ∀ x ∈ U, ∀ v w, pairing (n := N) (fun i => L x v i.val)
    (fun i => L x w i.val) = m.inner x v w
  inj : ∀ x ∈ U, Function.Injective (L x)
  smooth : ∀ {d : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold d .euclidean Y)
    (p : Y → X) (v : ∀ y, V.E (p y)), (∀ y, p y ∈ U) →
    Plot A T (fun y => ⟨p y,v y⟩) → ∀ i, SmoothOnBase T (fun y => L (p y) (v y) i) Set.univ

/-- The isomorphism to the tautological pullback is the identity in
the displayed pairs of smooth orthonormal frames, in both directions. -/
def Classified {A : Lift S V} {m : V.Metric} {U : Set X}
    (ho : IsOpen U) (E : Embedding A m U N) (D : Geometry K N V.rank)
    (f : U → Plane K V.rank ↑N) : Prop :=
  IsSmooth (openManifold S U ho) D.model f ∧
  (∀ z, LinearMap.range (E.L z.val) = (f z).space) ∧
  ∀ x ∈ U, ∃ c : LocalFrame A m, x ∈ c.U ∧
    ∃ b : (U ∩ c.U : Set X) → Stiefel K V.rank ↑N,
      IsSmooth (openManifold S _ (ho.inter c.ho)) D.charts.bundle.totalManifold b ∧
      ∀ z, spanMap (b z) = f ⟨z.val,z.property.1⟩ ∧
        ∀ v, (b z).eval v = E.L z.val (c.a ⟨z.val,z.property.2⟩ v)

def OrientedLift {W : VBundle ℝ X} {A : Lift S W} {m : W.Metric} {U : Set X}
    (ho : IsOpen U) (E : Embedding A m U N) (D : Geometry ℝ N W.rank)
    (f : U → Plane ℝ W.rank ↑N) (o : Orientation A m) : Prop :=
  ∃ (R : OrientedGeometry D) (g : U → Oriented W.rank ↑N),
    IsSmooth (openManifold S U ho) R.model g ∧ (∀ z, forget (g z) = f z) ∧
    (∀ z, ∃ (a : Std ℝ W.rank ≃ₗ[ℝ] W.E z.val) (b : Stiefel ℝ W.rank ↑N),
      o.positive z.val a ∧ orientedSpan b = g z ∧ ∀ v, b.eval v = E.L z.val (a v)) ∧
    ∀ h : W.rank = 0, ∃ s : U → Bool, Continuous s ∧ ∀ z, s z = o.sign h z.val

def classificationType (K : Type) [RCLike K]
    (extra : ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
      {V : VBundle K X} {A : Lift S V} {m : V.Metric} {U : Set X} {N : ℕ},
      IsOpen U → Embedding A m U N → Geometry K N V.rank → (U → Plane K V.rank ↑N) → Prop) : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle K X} (A : Lift S V) (m : V.Metric), Regular A (some m) →
    ∀ C : Set X, IsCompact C →
    ∃ (U : Set X) (ho : IsOpen U), C ⊆ U ∧ ∃ N, ∃ E : Embedding A m U N,
      ∀ M ≥ N, ∃ (F : Embedding A m U M) (D : Geometry K M V.rank)
        (f : U → Plane K V.rank ↑M), F.L = E.L ∧ Classified ho F D f ∧ extra ho F D f

def realType : Prop := classificationType ℝ (fun ho E D f => ∀ o, OrientedLift ho E D f o)
def complexType : Prop := classificationType ℂ (fun _ _ _ _ => True)

/-- Combine arbitrary stratumwise conclusions (in particular the fixed-rank
classification above) with a common stabilization threshold. -/
def strataType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (r : X → ℕ), Continuous r →
    ∀ C : Set X, IsCompact C →
    ∀ P : ∀ k : ℕ, Set (r ⁻¹' {k} : Set X) → ℕ → Prop,
    (∀ k ∈ r '' C, ∃ U, IsOpen U ∧ Subtype.val ⁻¹' C ⊆ U ∧ ∃ N, ∀ M ≥ N, P k U M) →
    (∀ k, IsClopen (r ⁻¹' {k})) ∧ (r '' C).Finite ∧
    ∃ (W : Set X) (N : ℕ), IsOpen W ∧ C ⊆ W ∧ r '' W = r '' C ∧
      ∀ k ∈ r '' C, ∀ M ≥ N, P k (Subtype.val ⁻¹' W) M

end JointTopology.Bundles.SmoothClassify
