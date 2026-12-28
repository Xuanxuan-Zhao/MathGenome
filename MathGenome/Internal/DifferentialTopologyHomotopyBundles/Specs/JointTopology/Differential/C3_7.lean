import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSlabFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

noncomputable section
namespace JointTopology.RegularSlab
open SmoothManifolds ModelData HandleData MorseData Set Filter Topology
universe u

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n k M) (f : M → ℝ) (a b : ℝ)

def restricted (K : Set M) : Plots K :=
  fun s g x => charts S s (Subtype.val ∘ g) x

/-- Smooth structures induced by the actual inclusions, tested on all
Euclidean subset germs, including at the two closed ends. -/
def ProductConclusion : Prop :=
  (level f a = ∅ → slab f a b = ∅) ∧
  ∃ E : (level f a × Icc a b) ≃ₜ slab f a b,
    (∀ w, f (E w).val = w.2.val) ∧
    (∀ w, w.2.val = a → (E w).val = w.1.val) ∧
    ∀ w, matchesAt (pair (restricted S (level f a)) (ambient Subtype.val))
      (restricted S (slab f a b)) E w

/-- Under the end condition the only possible boundary contact at a is
incoming, which has no sublevel on its inward side. At interior points
regularity supplies the inward side. Localize absorption to any neighborhood. -/
def AbsorbConclusion : Prop :=
  Disjoint (level f a) (boundary S) →
  ∀ U : Set M, IsOpen U → slab f a b ⊆ U →
    ∃ E : sublevel f a ≃ₜ sublevel f b,
      (∀ p, p.val ∉ U → (E p).val = p.val) ∧
      ∀ p, matchesAt (restricted S (sublevel f a)) (restricted S (sublevel f b)) E p

def Claim : Prop :=
  a < b → IsSmoothReal S f → IsCompact (slab f a b) →
  (∀ p ∈ slab f a b, ¬ IsCritical S f p) →
  ProductConclusion S f a b ∧ AbsorbConclusion S f a b

def interiorType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n k M) (f : M → ℝ) (a b : ℝ),
    Disjoint (slab f a b) (boundary S) → Claim S f a b

def EndCondition {A B : Closed.{u} n} (C : Cobordism A B)
    (h : C.W.X → ℝ) (l r : ℝ) : Prop :=
  ∀ p ∈ slab h l r, p ∈ boundary C.W.smooth →
    (h p = l ∧ ∃ (x : A.X) (L : Collar A.smooth C.W C.incoming.map),
      C.incoming.map x = p ∧
      ∀ᶠ z in 𝓝 (x, (⟨0, le_rfl, L.pos⟩ : Ico (0 : ℝ) L.width)), h (L.j z) = l + z.2.val) ∨
    (h p = r ∧ ∃ (x : B.X) (R : Collar B.smooth C.W C.outgoing.map),
      C.outgoing.map x = p ∧
      ∀ᶠ z in 𝓝 (x, (⟨0, le_rfl, R.pos⟩ : Ico (0 : ℝ) R.width)), h (R.j z) = r - z.2.val)

def cobordismType : Prop :=
  ∀ {n : ℕ} {A B : Closed.{u} n} (C : Cobordism A B)
    (h : C.W.X → ℝ) (l r : ℝ), EndCondition C h l r → Claim C.W.smooth h l r

/-- The standard interval with ambient height id. The last clause tests
the two possible contacts at the incoming and outgoing endpoints. -/
def counterexampleType : Prop :=
  let h : Icc (0 : ℝ) 1 → ℝ := Subtype.val
  let i : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let o : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  CompactSpace (Icc (0 : ℝ) 1) ∧ ContDiff ℝ (⊤ : ℕ∞) (id : ℝ → ℝ) ∧
  (∀ x, h x = id x.val ∧ HasDerivAt (id : ℝ → ℝ) 1 x.val ∧
    fderiv ℝ (id : ℝ → ℝ) x.val ≠ 0) ∧
  IsCompact (slab h (-1) 0) ∧ slab h (-1) 0 = {i} ∧ level h (-1) = ∅ ∧
  IsEmpty (level h (-1) × Icc (-1 : ℝ) 0) ∧
  ¬ Nonempty ((level h (-1) × Icc (-1 : ℝ) 0) ≃ slab h (-1) 0) ∧
  h i = 0 ∧ h o = 1 ∧ (∀ t : Icc (0 : ℝ) 1, h t = h i + t.val) ∧
  ¬ (∀ p ∈ slab h (-1) 0, p = i ∨ p = o →
    (p = i ∧ h p = -1) ∨ (p = o ∧ h p = 0))

end JointTopology.RegularSlab
