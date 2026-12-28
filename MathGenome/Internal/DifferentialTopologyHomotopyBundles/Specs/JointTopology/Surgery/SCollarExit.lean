import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Flow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAbsorb

noncomputable section
namespace JointTopology.CollarExit
open SmoothManifolds ModelData AtlasData TangentBundleData VectorFieldData MaximalFlowData
open Set Filter Topology
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} (B : TangentBundleStructure S)

-- D is the enlarged side in the signed ambient charts, including a
-- neighborhood inward of the old face. Only values of V on D are used.
def SmoothAlong (D : Set M) (V : Section S) : Prop :=
  ∀ x ∈ D, ∀ e, ∀ he : e ∈ S.smoothStructure.val, x ∈ e.source →
    ∃ U, IsOpen U ∧ (e x).val ∈ U ∧
      ∃ g : Euclidean n → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
        ∀ᶠ y in 𝓝[D] x, ∀ hy : y ∈ e.source,
          g (e y).val = B.fiberCoordinates.equiv e he y hy (V y)

def ScalarAt (S : SmoothManifold n .euclidean M) (f : M → ℝ) (x : M) :=
  ∀ e ∈ S.smoothStructure.val, x ∈ e.source →
    ∃ U, IsOpen U ∧ (e x).val ∈ U ∧
      ∃ g : Euclidean n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
        (fun y => g (e y).val) =ᶠ[𝓝 x] f

def Rate (V : Section S) (f : M → ℝ) (x : M) (a : ℝ) :=
  ∀ γ : ℝ → M, ∀ t, γ t = x → ContinuousAt γ t →
    (∀ e, ∀ he : e ∈ S.smoothStructure.val, ∀ hy : γ t ∈ e.source,
      HasDerivAt (fun s => (e (γ s)).val)
        (B.fiberCoordinates.equiv e he (γ t) hy (V (γ t))) t) →
    HasDerivAt (f ∘ γ) a t

def added (D : Set M) (h : M → ℝ) := {x | x ∈ D ∧ 0 ≤ h x}
def base (D : Set M) (h : M → ℝ) := {x | x ∈ D ∧ h x = 0}

structure Enlargement (D : Set M) (h : M → ℝ) (V : Section S) : Prop where
  closed : IsClosed D
  compact : IsCompact (added D h)
  height : ∀ x ∈ D, ScalarAt S h x
  collar : ∀ x ∈ base D h, ∀ᶠ y in 𝓝 x, h y ≤ 0 → y ∈ D
  field : SmoothAlong B D V
  rising : ∀ x ∈ added D h, ∃ a, 1 ≤ a ∧ Rate B V h x a
  outward : ∀ x ∈ added D h, x ∈ frontier D →
    ∃ r : M → ℝ, ScalarAt S r x ∧ r x = 0 ∧
      (∀ᶠ y in 𝓝 x, y ∈ D ↔ r y ≤ 0) ∧ ∃ a, 0 < a ∧ Rate B V r x a

def strip (A : Set M) (η : ℝ) (b : M → ℝ) :=
  {z : M × ℝ | z.1 ∈ A ∧ z.2 ∈ Icc (-η) (b z.1)}

def follow (F : CurveFamily M) (z : M × ℝ) := F.curve z.1 z.2

-- The inverse in ambient charts is (flow(-s(y),y), s(y)).
def Coordinates (S : SmoothManifold n .euclidean M) (D : Set M) (h : M → ℝ)
    (F : CurveFamily M) (η : ℝ) (b : M → ℝ) : Prop :=
  let A := base D h
  let Z := strip A η b
  let C := follow F '' Z
  InjOn (follow F) Z ∧ C ⊆ D ∧ added D h ⊆ C ∧
  (∀ x ∈ added D h, C ∈ 𝓝[D] x) ∧
  ∀ z ∈ Z, z.2 ∈ (F.interval z.1).carrier ∧ FlowSmoothAt S F (z.2,z.1) ∧
    (h (follow F z) < 0 ↔ z.2 < 0) ∧
    (follow F z ∈ frontier D ↔ z.2 = b z.1) ∧
    ∃ s : M → ℝ, ScalarAt S s (follow F z) ∧
      ∀ᶠ y in 𝓝[C] (follow F z), -s y ∈ (F.interval y).carrier ∧
        FlowSmoothAt S F (-s y,y) ∧ (F.curve y (-s y), s y) ∈ Z ∧
        follow F (F.curve y (-s y), s y) = y

def exitType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (B : TangentBundleStructure S) (D : Set M) (h : M → ℝ) (V : Section S),
    Enlargement B D h V →
    ∃ (X : SmoothField B) (F : CurveFamily M) (η : ℝ) (b : M → ℝ) (L : ℝ),
      (∀ x ∈ added D h, ∀ᶠ y in 𝓝[D] x, X.val y = V y) ∧
      IsMaximalFamily X F ∧ 0 < η ∧ Coordinates S D h F η b ∧
      (∀ p ∈ base D h, ScalarAt S b p ∧ b p ∈ Icc 0 L ∧
        (b p = 0 ↔ p ∈ frontier D) ∧
        (∀ t ∈ Icc 0 (b p), F.curve p t ∈ added D h) ∧
        (∀ t, 0 ≤ t → t ∈ (F.interval p).carrier →
          (∀ s ∈ Icc 0 t, F.curve p s ∈ D) → F.curve p t ∈ frontier D → t = b p)) ∧
      ∀ x ∈ added D h, ∃ t, 0 ≤ t ∧ -t ∈ (F.interval x).carrier ∧
        F.curve x (-t) ∈ base D h ∧ ∀ s ∈ Icc (-t) 0, F.curve x s ∈ added D h

def stretchType : Prop :=
  ∀ η : ℝ, 0 < η → ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ Monotone χ ∧
    (∀ s, s ≤ -η/2 → χ s = 0) ∧ (∀ s, -η/4 ≤ s → χ s = 1) ∧
    ∀ a : ℝ, 0 ≤ a →
      let f := fun s => s + a * χ s
      StrictMono f ∧ (∀ s, 1 ≤ deriv f s) ∧ BijOn f (Icc (-η) 0) (Icc (-η) a) ∧
      ∀ t ∈ Icc (-η) a, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (a,t) ∈ U ∧
        ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
          ∀ z ∈ U, g z + z.1 * χ (g z) = z.2

def glueType : Prop := Absorption.absorbType.{u}
end JointTopology.CollarExit
