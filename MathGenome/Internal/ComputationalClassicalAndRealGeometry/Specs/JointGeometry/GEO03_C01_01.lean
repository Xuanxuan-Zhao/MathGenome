import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine

/-! GEO03-C01-01. Affine frames and barycentric coordinates. -/

open scoped BigOperators

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

/-- A finite weighted sum with total weight one has the same value at any origin. -/
def WeightedSumAtOriginIndependent : Prop :=
  ∀ {K V P ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (O O' : P) (s : Finset ι) (w : ι → K) (p : ι → P),
    (∑ i ∈ s, w i) = 1 → weightedSumAt O s w p = weightedSumAt O' s w p

/-- Each point has unique weights of total weight one in the ordered frame. -/
def ExistsUniqueFrameWeights : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {n : ℕ} (p : Fin (n + 1) → P), IsAffineFrame K p →
    ∀ O x : P, ∃! w : Fin (n + 1) → K,
      (∑ i, w i) = 1 ∧ weightedSumAt O Finset.univ w p = x

/-- Arbitrary images of the frame determine a unique affine map. -/
def ExistsUniqueAffineMapOfFrame : Prop :=
  ∀ {K V P W Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    [AddCommGroup W] [Module K W] [AddTorsor W Q]
    {n : ℕ} (p : Fin (n + 1) → P) (q : Fin (n + 1) → Q), IsAffineFrame K p →
    ∃! f : P →ᵃ[K] Q, ∀ i, f (p i) = q i

/-- The affine map extending a correspondence of frames is an affine isomorphism. -/
def AffineMapOfFramesIsEquiv : Prop :=
  ∀ {K V P W Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    [AddCommGroup W] [Module K W] [AddTorsor W Q]
    {n : ℕ} (p : Fin (n + 1) → P) (q : Fin (n + 1) → Q)
    (f : P →ᵃ[K] Q), IsAffineFrame K p → IsAffineFrame K q →
    (∀ i, f (p i) = q i) → ∃ e : P ≃ᵃ[K] Q, e.toAffineMap = f

/-- The line through distinct points consists of the indicated two-point affine combinations. -/
def MemLineThroughIffExistsWeights : Prop :=
  ∀ {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]
    (a b x : P) (h : a ≠ b), x ∈ lineThrough K a b h ↔
    ∃ t : K, weightedSumAt a Finset.univ ![1 - t, t] ![a, b] = x

end JointGeometry.Specs.GEO03
