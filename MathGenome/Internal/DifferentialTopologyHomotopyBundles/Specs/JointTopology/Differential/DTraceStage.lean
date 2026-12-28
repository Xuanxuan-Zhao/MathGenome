import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse

noncomputable section
namespace JointTopology.TraceMorse
open SmoothManifolds ModelData FiniteRegularityData HandleData MorseData Set Filter Topology
universe u v

def Good {d : ℕ} (W : Body.{u} (d+1)) (B : Set W.X) (ks : List ℕ) (h : W.X → ℝ) : Prop :=
  IsMorse W.smooth h ∧ (∀ x, h x ∈ Icc (0:ℝ) 1) ∧
  level h 0 = B ∧ level h 1 = boundary W.smooth \ B ∧
  (∀ x ∈ boundary W.smooth, ¬ IsCritical W.smooth h x) ∧
  ∃ c : Fin ks.length → W.X, StrictMono (h ∘ c) ∧
    (∀ i, HasIndex W.smooth h (c i) (ks.get i)) ∧
    ∀ x, IsCritical W.smooth h x ↔ x ∈ range c

def Stage {d : ℕ} (W : Body.{u} (d+1)) (B : Set W.X) (ks : List ℕ) : Prop :=
  CompactSpace W.X ∧ B ⊆ boundary W.smooth ∧
  IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B) ∧ ∃ h, Good W B ks h

def rescale {X : Type u} (a b : ℝ) (f : X → ℝ) := fun x => a * f x + b

namespace StageContracts

def startType : Prop :=
  ∀ {d : ℕ} {L : Closed.{u} d} {W : Body.{u} (d+1)} {i : L.X × unitInterval → W.X},
    initialProduct L W i → Stage W (i '' {p | p.2 = 0}) []

def renameType : Prop :=
  ∀ {d : ℕ} {W : Body.{u} (d+1)} {Y : Body.{v} (d+1)} {B : Set W.X}
    {ks : List ℕ} {e : W.X → Y.X}, Stage W B ks → IsDiffeomorphism W.smooth Y.smooth e →
    Stage Y (e '' B) ks

def transferType : Prop :=
  ∀ {n : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y} {e : X → Y}
    {g : Y → ℝ} {x : X}, openProduct (charts S) (charts T) e →
    PartitionData.ScalarContDiffAt ⊤ T.smoothStructure.val g (e x) →
    PartitionData.ScalarContDiffAt ⊤ S.smoothStructure.val (g ∘ e) x ∧
    (IsCritical S (g ∘ e) x ↔ IsCritical T g (e x)) ∧
    (IsNondegenerateCritical S (g ∘ e) x ↔ IsNondegenerateCritical T g (e x)) ∧
    ∀ k, HasIndex S (g ∘ e) x k ↔ HasIndex T g (e x) k

def derivativesType : Prop :=
  ∀ {n : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y} {e : X → Y}
    {g : Y → ℝ} {x : X} {c d F G}, openProduct (charts S) (charts T) e →
    IsChartExtension S (g ∘ e) x c F → IsChartExtension T g (e x) d G →
    Function.Bijective (chartDerivative c d e x) ∧
    fderiv ℝ F (c x).val = (fderiv ℝ G (d (e x)).val).comp (chartDerivative c d e x) ∧
    (fderiv ℝ G (d (e x)).val = 0 → ∀ v w, chartHessian F (c x).val v w =
      chartHessian G (d (e x)).val (chartDerivative c d e x v) (chartDerivative c d e x w))

def collar_plotType : Prop :=
  ∀ {d n : ℕ} {s : Set (Euclidean n)} {t : s} {A : Closed.{u} d}
    {W : Body.{u} (d+1)} {i : A.X → W.X} (c : Collar A.smooth W i) (p : s → A.X),
    charts A.smooth s p t ↔ charts W.smooth s (i ∘ p) t

def critical_rescaleType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] {K : ModelKind} {S : Manifold n K X}
    {f : X → ℝ} {p : X} (a b : ℝ) (hp : IsCritical S f p), IsCritical S (rescale a b f) p

def critical_rescale_iffType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] {K : ModelKind} {S : Manifold n K X}
    {f : X → ℝ} {a : ℝ} {p : X} (ha : a ≠ 0) (b : ℝ),
    IsCritical S (rescale a b f) p ↔ IsCritical S f p

def index_rescaleType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] {K : ModelKind} {S : Manifold n K X}
    {f : X → ℝ} {k : ℕ} {a : ℝ} {p : X} (ha : 0 < a) (b : ℝ) (h : HasIndex S f p k),
    HasIndex S (rescale a b f) p k

def morse_rescaleType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] {K : ModelKind} {S : Manifold n K X}
    {f : X → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ) (h : IsMorse S f),
    IsMorse S (rescale a b f)

def regular_of_no_criticalType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] {K : ModelKind} {S : Manifold n K X}
    {f : X → ℝ}  (hf : IsSmoothReal S f) (l : ℝ)
    (h : ∀ x, f x = l → ¬ IsCritical S f x), IsRegularLevel S f l

def GoodType := ∀ {d : ℕ} (W : Body.{u} (d+1)), Set W.X → List ℕ → (W.X → ℝ) → Prop
def GoodValue : GoodType := @Good
def StageType := ∀ {d : ℕ} (W : Body.{u} (d+1)), Set W.X → List ℕ → Prop
def StageValue : StageType := @Stage
def rescaleType := ∀ {X : Type u}, ℝ → ℝ → (X → ℝ) → X → ℝ
def rescaleValue : rescaleType := @rescale
end StageContracts
end JointTopology.TraceMorse
