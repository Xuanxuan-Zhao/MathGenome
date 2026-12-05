import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C04.ConstantRank

/-! Interior constant rank, maximal rank and implicit graphs (GEO-06 C06.01(a)). -/
namespace Specs.Geo06.InteriorConstantRank

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Specs.Geo06.IntrinsicBoundary (mixedManifoldInteriorValue)
open Specs.Geo06.ManifoldMapClasses (rankAtValue IsImmersionAtValue IsSubmersionAtValue)
open Set Filter
open scoped Topology ContDiff

universe u v

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev normalProjection := Specs.D04.C04.ConstantRank.normalProjection

/-- A Euclidean chart obtained by a C^r change of coordinates from the
interior of a chart in the given atlas. The changes are defined on open sets
and both directions agree with the manifold charts on their actual domains. -/
def CompatibleCoordinates {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (r : ℕ∞) (e : ModelChart m a M)
    (c : OpenPartialHomeomorph M (E m)) : Prop :=
  ∃ A : OpenPartialHomeomorph (Euclidean m) (E m),
    ContDiffOn ℝ r A A.source ∧ ContDiffOn ℝ r A.symm A.target ∧
    c.source ⊆ e.source ∩ (fun x => (e x).val) ⁻¹' interior (modelSet m a) ∧
    (∀ x ∈ c.source, (e x).val ∈ A.source ∧ c x = A (e x).val) ∧
    c.target ⊆ A.target ∧
    ∀ z ∈ c.target, (e (c.symm z)).val = A.symm z

/-- Both coordinates are centered. The identity applies on the entire source
coordinate image, with the target chart defined at every image point. -/
def RankCoordinates {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (r : ℕ∞)
    (e : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (p : M) (k : ℕ)
    (c : OpenPartialHomeomorph M (E m)) (t : OpenPartialHomeomorph N (E n)) : Prop :=
  CompatibleCoordinates r e c ∧ CompatibleCoordinates r d t ∧
    p ∈ c.source ∧ c p = 0 ∧ f p ∈ t.source ∧ t (f p) = 0 ∧
    MapsTo f c.source t.source ∧
    ∀ z ∈ c.target, t (f (c.symm z)) = normalProjection m n k z

/-- The level through p is the intersection of the coordinate image with
the linear slice whose first n coordinates vanish. -/
def LevelSlice {m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M]
    (n : ℕ) (f : M → N) (p : M) (c : OpenPartialHomeomorph M (E m)) : Prop :=
  ∀ z ∈ c.target, f (c.symm z) = f p ↔ ∀ j : Fin m, j.val < n → z j = 0

def mixed_interior_constant_rankType : Prop :=
  ∀ {m n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue m M)} {B : Set (MixedModelChartValue n N)},
    IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
    ∀ (f : M → N), (∀ x, mixedManifoldContDiffAtValue r A B f x) →
    ∀ (p : M) (e : MixedModelChartValue m M) (d : MixedModelChartValue n N),
    e ∈ A → d ∈ B → p ∈ e.2.source → f p ∈ d.2.source →
    (e.2 p).val ∈ interior (modelSet m e.1) →
    (d.2 (f p)).val ∈ interior (modelSet n d.1) →
    ∀ k, (∀ᶠ x in 𝓝 p, Module.finrank ℝ (LinearMap.range
        (chartDerivative e.2 d.2 f x).toLinearMap) = k) →
    k ≤ min m n ∧ ∃ c t, RankCoordinates r e.2 d.2 f p k c t

def mixed_interior_immersionType : Prop :=
  ∀ {m n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue m M)} {B : Set (MixedModelChartValue n N)},
    IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
    ∀ (f : M → N), (∀ x, mixedManifoldContDiffAtValue r A B f x) →
    ∀ (p : M) (e : MixedModelChartValue m M) (d : MixedModelChartValue n N),
    e ∈ A → d ∈ B → p ∈ e.2.source → f p ∈ d.2.source →
    (e.2 p).val ∈ interior (modelSet m e.1) →
    (d.2 (f p)).val ∈ interior (modelSet n d.1) →
    Function.Injective (chartDerivative e.2 d.2 f p) →
    m ≤ n ∧ (∃ c t, RankCoordinates r e.2 d.2 f p m c t) ∧
    ∀ᶠ x in 𝓝 p, Function.Injective (chartDerivative e.2 d.2 f x) ∧
      Module.finrank ℝ (LinearMap.range (chartDerivative e.2 d.2 f x).toLinearMap) = m

def mixed_interior_submersionType : Prop :=
  ∀ {m n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue m M)} {B : Set (MixedModelChartValue n N)},
    IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
    ∀ (f : M → N), (∀ x, mixedManifoldContDiffAtValue r A B f x) →
    ∀ (p : M) (e : MixedModelChartValue m M) (d : MixedModelChartValue n N),
    e ∈ A → d ∈ B → p ∈ e.2.source → f p ∈ d.2.source →
    (e.2 p).val ∈ interior (modelSet m e.1) →
    (d.2 (f p)).val ∈ interior (modelSet n d.1) →
    Function.Surjective (chartDerivative e.2 d.2 f p) →
    n ≤ m ∧ (∃ c t, RankCoordinates r e.2 d.2 f p n c t ∧ LevelSlice n f p c) ∧
    ∀ᶠ x in 𝓝 p, Function.Surjective (chartDerivative e.2 d.2 f x) ∧
      Module.finrank ℝ (LinearMap.range (chartDerivative e.2 d.2 f x).toLinearMap) = n

/-- The intrinsic formulation for uniform-model atlases uses rank of the
full tangent differential on the chosen C^r structures. -/
def interior_constant_rankType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)},
    IsContDiffAtlas r A → IsContDiffAtlas r B →
    ∀ (f : M → N), ManifoldContDiff r A B f →
    ∀ p, p ∈ mixedManifoldInteriorValue ((fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' A) →
    f p ∈ mixedManifoldInteriorValue ((fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B) →
    ∀ k, (∀ᶠ x in 𝓝 p, rankAtValue A B f x = k) →
    k ≤ min m n ∧ ∃ e ∈ A, ∃ d ∈ B, ∃ c t, RankCoordinates r e d f p k c t

def interior_immersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)},
    IsContDiffAtlas r A → IsContDiffAtlas r B →
    ∀ (f : M → N), ManifoldContDiff r A B f →
    ∀ p, p ∈ mixedManifoldInteriorValue ((fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' A) →
    f p ∈ mixedManifoldInteriorValue ((fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B) →
    IsImmersionAtValue A B f p →
    m ≤ n ∧ (∃ e ∈ A, ∃ d ∈ B, ∃ c t, RankCoordinates r e d f p m c t) ∧
    ∀ᶠ x in 𝓝 p, IsImmersionAtValue A B f x ∧ rankAtValue A B f x = m

def interior_submersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)},
    IsContDiffAtlas r A → IsContDiffAtlas r B →
    ∀ (f : M → N), ManifoldContDiff r A B f →
    ∀ p, p ∈ mixedManifoldInteriorValue ((fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' A) →
    f p ∈ mixedManifoldInteriorValue ((fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B) →
    IsSubmersionAtValue A B f p →
    n ≤ m ∧ (∃ e ∈ A, ∃ d ∈ B, ∃ c t, RankCoordinates r e d f p n c t ∧ LevelSlice n f p c) ∧
    ∀ᶠ x in 𝓝 p, IsSubmersionAtValue A B f x ∧ rankAtValue A B f x = n

/-- The given coordinate split has the free variables in the first factor
and the specified unknown variables in the second. The invertible minor is
the restriction of the total derivative to that second factor. The graph
describes exactly the level inside a product neighborhood. -/
def implicit_graphType : Prop :=
  ∀ {s t : ℕ} (r : ℕ∞), 1 ≤ r →
    ∀ (W : Set (E s × E t)) (G : E s × E t → E t) (a : E s) (b : E t)
      (c : E t), IsOpen W → (a, b) ∈ W → ContDiffOn ℝ r G W → G (a, b) = c →
    Function.Bijective ((fderiv ℝ G (a, b)).comp (ContinuousLinearMap.inr ℝ (E s) (E t))) →
    ∃ U : Set (E s), ∃ V : Set (E t), ∃ g : E s → E t,
      IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ×ˢ V ⊆ W ∧
      ContDiffOn ℝ r g U ∧ MapsTo g U V ∧ g a = b ∧
      ∀ x ∈ U, ∀ y ∈ V, G (x, y) = c ↔ y = g x

end Specs.Geo06.InteriorConstantRank
