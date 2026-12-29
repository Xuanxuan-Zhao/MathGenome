import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.UniformData
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff Topology
namespace JointExpansions.AN16.FrameIntegrals.Expected

/-- Test on any new compact chart closure. At each point one can use
a different old chart containing its image in the shrunken open set.
The maps T and L are the angular transition and the change of fiber frame.
Interchanging the two covers gives the reverse implication. -/
def changeCover : Prop :=
  ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (K : Set A) (g : A × B → ℂ), IsCompact K →
    (∀ x ∈ K, ∃ (D F : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (S : Set D) (h : D × F → ℂ) (T : A → D) (L : A → B →L[ℝ] F),
      offsetSchwartzOn S h ∧
      (∀ᶠ a in 𝓝 x, T a ∈ S ∧ (∀ y, ‖L a y‖ = ‖y‖) ∧
        (∀ y, g (a,y) = h (T a, L a y))) ∧
      (∀ᶠ a in 𝓝 x, ∀ y, ContDiffAt ℝ ∞ (fun p : A × B => (T p.1, L p.1 p.2)) (a,y))) →
    offsetSchwartzOn K g

/-- The product uses the max norm. The lower bound is automatic for
an orthogonal splitting by Pythagoras. Any power M is available,
in particular the dimension of Z plus one or plus two. -/
def integrate : Prop :=
  ∀ {A B Z : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] {n : ℕ}
    (K : Set A) (Q : A → B × Z →L[ℝ] E n) (f : SchwartzMap (E n) ℂ),
    IsCompact K →
    (∀ x ∈ K, ∀ᶠ a in 𝓝 x, ∀ w, ‖w‖ ≤ ‖Q a w‖ ∧
      ContDiffAt ℝ ∞ (fun p : A × (B × Z) => Q p.1 p.2) (a,w)) →
    offsetSchwartzOn K (fun p : A × B => ∫ z : Z, f (Q p.1 (p.2,z))) ∧
    ∀ k N M : ℕ, ∃ C : ℝ, ∀ x ∈ K, ∀ y : B, ∀ z : Z,
      (1 + ‖y‖)^N * (1 + ‖z‖)^M *
        ‖iteratedFDeriv ℝ k (fun p : A × (B × Z) => f (Q p.1 p.2)) (x,y,z)‖ ≤ C

end JointExpansions.AN16.FrameIntegrals.Expected
