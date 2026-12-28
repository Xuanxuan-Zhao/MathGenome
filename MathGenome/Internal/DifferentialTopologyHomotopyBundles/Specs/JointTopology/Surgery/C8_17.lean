import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_5
open Topology Filter SmoothManifolds.ModelData
open scoped ContDiff
noncomputable section
namespace JointTopology.Whitney.Branch
open Bundles.Projective

abbrev SphereLine := Lines ℂ 1
abbrev Atlas := Geometry ℂ 1 2
def patch (G : Atlas) (i : Fin 2) (z : ℂ) : SphereLine :=
  (G.chart i).symm ⟨G.coords (fun _ => z), Set.mem_univ _⟩

variable {q : ℕ} (U : Set (Euclidean q))
abbrev Family := U × SphereLine
abbrev MapOver := Family U → Family U
abbrev LocalModel (q : ℕ) := Euclidean q × ℂ
def localFormula (a : Euclidean q → ℂ) (n : ℕ) (x : LocalModel q) :=
  x.2 ^ n + a x.1
def reciprocal (a : Euclidean q → ℂ) (n : ℕ) (x : LocalModel q) :=
  x.2 ^ n / (1 + a x.1 * x.2 ^ n)

/-- The two chart germs, with the unchanged base coordinate suppressed. -/
def SmoothFormula (G : Atlas) (a : Euclidean q → ℂ) (n : ℕ) (F : MapOver U) : Prop :=
  Continuous F ∧ (∀ x, (F x).1 = x.1) ∧
  (∀ t : U, ∀ z : ℂ, F (t, patch G 0 z) = (t, patch G 0 (z^n + a t)) ∧
    ContDiffAt ℝ ∞ (localFormula a n) (t.val,z)) ∧
  ∀ t : U, F (t, patch G 1 0) = (t, patch G 1 0) ∧
    ContDiffAt ℝ ∞ (reciprocal a n) (t.val,0) ∧
    ∀ᶠ p : U × ℂ in 𝓝 (t,0),
      F (p.1, patch G 1 p.2) = (p.1, patch G 1 (reciprocal a n (p.1.val,p.2)))

def sectionAt (s : U → SphereLine) : Set (Family U) := {x | x.2 = s x.1}
def regular (s r : U → SphereLine) := (sectionAt U s ∪ sectionAt U r)ᶜ

/-- Closed disjoint graphs and their dense open complement. The two graph
charts are straightened by the inverse translation in the conclusion. -/
def Pieces (s r : U → SphereLine) : Prop :=
  Continuous s ∧ Continuous r ∧ IsClosed (sectionAt U s) ∧ IsClosed (sectionAt U r) ∧
  Disjoint (sectionAt U s) (sectionAt U r) ∧ IsOpen (regular U s r) ∧ Dense (regular U s r)

/-- In the adapted finite chart on the open pieces the full derivative
is tested. On both sections the coordinate map is identity. -/
def square (x : LocalModel q) : LocalModel q := (x.1,x.2^2)

def axis (t : Euclidean q) : LocalModel q := (t,0)
abbrev Frame (q : ℕ) := LocalModel q ≃L[ℝ] EuclideanSpace ℝ (Fin (q+2))

/-- Push the derivative ranges and kernels into arbitrary ambient frames.
The upper piece is open, so its inclusion is id. The lower inclusion is
the zero section. No restriction on the limiting secant or on the limit
of fiber planes is needed. -/
def FrontierTests (q : ℕ) : Prop :=
  ∀ (x : ℕ → LocalModel q) (t : Euclidean q) (L : ℕ → Frame q) (M : Frame q)
    (τ ℓ K : Plane (q+2)),
    PlaneLimit (fun i => (LinearMap.range (fderiv ℝ id (x i)).toLinearMap).map
      (L i).toLinearEquiv.toLinearMap) τ →
    (LinearMap.range (fderiv ℝ axis t).toLinearMap).map M.toLinearEquiv.toLinearMap ≤ τ ∧
    ℓ ≤ τ ∧
    ((LinearMap.ker (fderiv ℝ id t).toLinearMap).map (fderiv ℝ axis t).toLinearMap).map
      M.toLinearEquiv.toLinearMap ≤ K

def Tests (q : ℕ) : Prop :=
  (∀ x : LocalModel q, ContDiffAt ℝ ∞ square x ∧
    (Function.Bijective (fderiv ℝ square x) ↔ x.2 ≠ 0) ∧
    Function.Surjective (fderiv ℝ Prod.fst x)) ∧
  (∀ t : Euclidean q, Function.Bijective (fderiv ℝ id t) ∧
    LinearMap.ker (fderiv ℝ id t).toLinearMap = ⊥) ∧
  (∀ x : LocalModel q, x.2 ≠ 0 → LinearMap.ker (fderiv ℝ square x).toLinearMap = ⊥) ∧
  (∀ t : Euclidean q, ContDiffAt ℝ ∞ axis t ∧ Function.Injective (fderiv ℝ axis t)) ∧
  Nonempty (Frame q) ∧ FrontierTests q

/-- Source and target parametrizations. In each the lower piece is
the axis. On the punctured patch the inclusion is identity. -/
def Adapted (G : Atlas) (F : MapOver U) (H : Family U ≃ₜ Family U)
    (s b r : U → SphereLine) : Prop :=
  ∀ i : Fin 2,
    let E := fun p : U × ℂ => (p.1,patch G i p.2)
    let D := H.symm ∘ E
    IsOpenEmbedding E ∧ IsOpenEmbedding D ∧
    ∀ (t : U) (z : ℂ),
      E (t,0) = (t,if i = 0 then s t else r t) ∧
      D (t,0) = (t,if i = 0 then b t else r t) ∧
      (E (t,z) ∈ regular U s r ↔ z ≠ 0) ∧
      (D (t,z) ∈ regular U b r ↔ z ≠ 0) ∧
      (D (t,z)).1 = t ∧
      F (E (t,z)) = D (t,(square (t.val,z)).2)

/-- Work on the open coordinate image of a parameter box (even an
arbitrary nonempty open set). Values of a outside U are immaterial. -/
def movingBranch : Prop :=
  ∃ G : Atlas, (∀ i, IsOpenEmbedding (patch G i)) ∧
    (∀ p, (∃ z, p = patch G 0 z) ∨ p = patch G 1 0) ∧
    (∀ w : ℂ, w ≠ 0 → patch G 1 w = patch G 0 w⁻¹) ∧
    ∀ (q : ℕ) (U : Set (Euclidean q)), IsOpen U → U.Nonempty →
    ∀ a : Euclidean q → ℂ, ContDiffOn ℝ ∞ a U →
    let s := fun _ : U => patch G 0 0
    let r := fun _ : U => patch G 1 0
    let b := fun t : U => patch G 0 (a t)
    Pieces U s r ∧ Pieces U b r ∧ Tests q ∧
    IsProper (Prod.fst : Family U → U) ∧
    ∃ F S : MapOver U, ∃ H : Family U ≃ₜ Family U,
      SmoothFormula U G a 2 F ∧ SmoothFormula U G 0 2 S ∧
      SmoothFormula U G (-a) 1 H ∧ SmoothFormula U G a 1 H.symm ∧
      Adapted U G F H s b r ∧ IsProper F ∧ (∀ x, H (F x) = S x) ∧
      (∀ x, (F x ∈ sectionAt U b ↔ x ∈ sectionAt U s) ∧
        (F x ∈ sectionAt U r ↔ x ∈ sectionAt U r) ∧
        (F x ∈ regular U b r ↔ x ∈ regular U s r)) ∧
      (∀ x, (H x ∈ sectionAt U s ↔ x ∈ sectionAt U b) ∧
        (H x ∈ sectionAt U r ↔ x ∈ sectionAt U r) ∧
        (H x ∈ regular U s r ↔ x ∈ regular U b r))
end JointTopology.Whitney.Branch
