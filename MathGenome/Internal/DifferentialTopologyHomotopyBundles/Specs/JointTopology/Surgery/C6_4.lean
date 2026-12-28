import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBirthOrbit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_7

noncomputable section
namespace JointTopology.Birth
open SmoothManifolds ModelData MorseData RegularSlab HandleData Set Filter Topology
open scoped ContDiff
universe u
variable {n k l : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

def HeightChange (χ : Space k l → ℝ) (ε : ℝ) : Prop :=
  ∃ H : Space k l ≃ₜ Space k l, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧
    ∀ z, H z = (z.1,z.2.1,family χ ε (-1) z)

/-- Coordinates on the interior, with a smooth ambient change in both directions. -/
def Box (S : Manifold n a M) (e : OpenPartialHomeomorph M (Space k l)) : Prop :=
  ∃ c ∈ S.smoothStructure.val, ∃ j : OpenPartialHomeomorph (ModelData.Euclidean n) (Space k l),
    ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
    ∀ q ∈ e.source, q ∈ c.source ∧ (c q).val ∈ interior (modelSet n a) ∧
      (c q).val ∈ j.source ∧ e q = j (c q).val

/-- In these coordinates the metric is the positive constant multiple of the
Euclidean pairing that compensates for height scaling. The exit estimate
also applies to paths continued outside the box with decreasing height. -/
def Dynamics (F : Space k l → ℝ) (R b d h : ℝ) : Prop :=
  0 < b ∧ b < R ∧
  (∀ z, ‖z‖ ≤ R → ∀ v, d * pairing (velocity b z) v =
    -fderiv ℝ (fun x => h + d * F x) z v) ∧
  Patches k l R b ∧
  (∀ γ : ℝ → Space k l, LocalLaw R b γ → Tendsto γ atBot (𝓝 (axis (-b))) →
    ∀ T, R ≤ ‖γ T‖ → ∃ t ≤ T, ‖γ t‖ = R ∧ F (γ t) < F (axis b)) ∧
  ∀ γ : ℝ → Space k l, Connects F R b γ ↔ ∃ c : ℝ, γ = fun t => axis (wave b c t)

/-- The entire inserted function is given in smooth coordinates with a
positive change of height units. Thus Model specifies the complete critical
locus and index in these coordinates. Death has parameter t ↦ -t. -/
def Insertion (S : Manifold n a M) (f : M → ℝ) (p : M) (U : Set M)
    (k l : ℕ) (A B : ℝ) (g : ℝ → M → ℝ) : Prop :=
  ∃ (χ : Space k l → ℝ) (r δ C ε R d : ℝ) (e : OpenPartialHomeomorph M (Space k l)),
  Model χ r δ C ∧ ε ∈ Ioo 0 δ ∧ 0 < R ∧ R < r ∧ 0 < d ∧ HeightChange χ ε ∧
  Box S e ∧ p ∈ e.source ∧ e p = 0 ∧ e.source ⊆ U ∧ tsupport χ ⊆ e.target ∧
  g (-1) = f ∧ (fun t : ℝ => g (-t)) 1 = f ∧
  (∀ s ∈ Icc (-1 : ℝ) 1, IsSmoothReal S (g s) ∧
    (∀ q ∈ e.source, g s q = f p + d * family χ ε s (e q)) ∧
    (∀ q ∉ e.symm '' tsupport χ, g s q = f q) ∧
    (∀ q ∈ e.symm '' tsupport χ, g s q ∈ Ioo A B) ∧
    let b := Real.sqrt (ε*s)
    let G := g s ∘ e.symm
    (∀ z ∈ e.target, fderiv ℝ G z = 0 ↔
      0 ≤ s ∧ (z = axis (-b) ∨ z = axis b)) ∧
    (0 < s → axis (-b) ∈ e.target ∧ axis b ∈ e.target ∧
      RegularHessian G (axis (-b)) (k+1) ∧ RegularHessian G (axis b) k ∧
      ∀ c t, axis (wave b c t) ∈ e.target)) ∧
  (∀ s q, g s q = f q + (1+s) * (g 0 q - f q)) ∧
  ∀ s ∈ Ioc (0 : ℝ) 1,
    let b := Real.sqrt (ε*s)
    let G := g s ∘ e.symm
    Dynamics (family χ ε s) R b d (f p) ∧
    (∀ z, ‖z‖ ≤ R → z ∈ e.target ∧
      ∀ v, d * pairing (velocity b z) v = -fderiv ℝ G z v) ∧
    ∀ γ : ℝ → Space k l, ((∀ t, γ t ∈ e.target) ∧ Connects G R b γ) ↔
      ∃ c : ℝ, γ = fun t => axis (wave b c t)

def insertionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M), IsSmoothReal S f →
    p ∉ boundary S → ¬ IsCritical S f p → ∀ U ∈ 𝓝 p, ∀ k < n,
    ∀ A B, f p ∈ Ioo A B → ∃ g, Insertion S f p U k (n-k-1) A B g

def deathType : Prop :=
  ∀ {n : ℕ} {A B : Closed.{u} n} (C : Cobordism A B) (f : C.W.X → ℝ) (a b : ℝ),
    a < b → IsSmoothReal C.W.smooth f → IsCompact (slab f a b) →
    EndCondition C f a b → (∀ p ∈ slab f a b, ¬ IsCritical C.W.smooth f p) →
    ∀ p U k l g, Insertion C.W.smooth f p U k l a b g →
      ProductConclusion C.W.smooth (g (-(1 : ℝ))) a b
end JointTopology.Birth
