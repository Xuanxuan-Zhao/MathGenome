import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SStableNormal

namespace JointTopology.StableIsotopy
open SmoothManifolds ModelData AtlasData BundleData FiniteRegularityData
noncomputable section

variable {m a b : ℕ} {k : ModelKind} {M : Type*} [TopologicalSpace M]

abbrev Standard (n : ℕ) := Manifold n .euclidean (Euclidean n)

/-- Use the standard tangent coordinates of the Euclidean target. -/
def imageAt (c : M → ModelChart m k M) (i : M → Euclidean a) (x : M) :=
  LinearMap.range (coordinateDerivative (c x) i x).toLinearMap

abbrev Normal (c : M → ModelChart m k M) (i : M → Euclidean a) (x : M) :=
  Euclidean a ⧸ imageAt c i x

/-- Smoothness on the quotient is witnessed by global smooth linear lifts
in both directions on the ambient trivial bundles. -/
def Induces (c : M → ModelChart m k M) (i : M → Euclidean a) (j : M → Euclidean b)
    (E : (Euclidean a × Euclidean b) ≃L[ℝ] Euclidean (a+b))
    (f : Euclidean (a+b) → Euclidean (a+b)) : Prop :=
  ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
    ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) ∧ ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) ∧
    ∀ x, ∃ L : (Normal c i x × Euclidean b) ≃ₗ[ℝ] (Euclidean a × Normal c j x),
      (∀ v : Euclidean a × Euclidean b,
        let w := E.symm (fderiv ℝ f (E (i x,0)) (E v))
        L ((imageAt c i x).mkQ v.1,v.2) = (w.1,(imageAt c j x).mkQ w.2)) ∧
      (∀ w : Euclidean a × Euclidean b,
        let v := E.symm (fderiv ℝ g (E (0,j x)) (E w))
        L.symm (w.1,(imageAt c j x).mkQ w.2) = ((imageAt c i x).mkQ v.1,v.2))

/-- The subspaces used in the quotient have smooth local frames, in
every source chart, regardless of the pointwise choice of c. -/
def SmoothImage (S : Manifold m k M) (c : M → ModelChart m k M) (i : M → Euclidean a) : Prop :=
  ∀ x, ∀ d ∈ S.smoothStructure.val, x ∈ d.source →
    ∃ (U : Set (Euclidean m)) (L : Euclidean m → Euclidean m →L[ℝ] Euclidean a),
      IsOpen U ∧ (d x).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) L U ∧
      ∀ᶠ y in nhds x, (d y).val ∈ U ∧ Function.Injective (L (d y).val) ∧
        LinearMap.range (L (d y).val).toLinearMap = imageAt c i y

def stableType : Prop :=
  ∀ {m a b : ℕ} {k : ModelKind} {M : Type*} [TopologicalSpace M]
    (S : Manifold m k M) (A : Standard a) (B : Standard b)
    (i : M → Euclidean a) (j : M → Euclidean b),
    A.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart a} →
    B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart b} →
    IsClosedManifold S → IsSmoothEmbedding S A i → IsSmoothEmbedding S B j →
    ∃ (E : (Euclidean a × Euclidean b) ≃L[ℝ] Euclidean (a+b)) (T : Standard (a+b))
      (Φ : unitInterval × Euclidean (a+b) → Euclidean (a+b)),
      T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart (a+b)} ∧
      IsAmbientIsotopy T Φ ∧ (∀ x, Φ (1,E (i x,0)) = E (0,j x)) ∧
      (∃ K, IsCompact K ∧ ∀ t y, y ∉ K → Φ (t,y) = y) ∧
      ∀ c : M → ModelChart m k M, (∀ x, c x ∈ S.smoothStructure.val ∧ x ∈ (c x).source) →
        SmoothImage S c i ∧ SmoothImage S c j ∧ Induces c i j E (fun y => Φ (1,y))
end
end JointTopology.StableIsotopy
