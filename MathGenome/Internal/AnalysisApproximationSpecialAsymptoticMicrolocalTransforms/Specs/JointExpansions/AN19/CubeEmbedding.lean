import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TorusEmbedding

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.Spectral.CubeEmbedding
open TorusEmbedding

def Expected.complete : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (M : ℕ) (hM : 0 < M) (k : Fin n → Fin M) (d : Bool) (v : ℝ),
    IsComplete (graph (cube hn L h hL hh M hM k d v))

def Expected.compact : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (M : ℕ) (hM : 0 < M) (k : Fin n → Fin M) (d : Bool) (v : ℝ),
    let Q := cube hn L h hL hh M hM k d v
    ∀ B : ℝ, IsCompact (closure (Prod.fst '' {z ∈ graph Q | ‖z‖ ≤ B}))

/-- R splits an L² class into its restrictions. Its inverse pastes the
zero extensions. Applying the same maps to each partial derivative gives
the individual gradient integral identities by the squared norm formula. -/
def Expected.partition : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (V : E n → ℝ) (hc : Continuous V) (hp : periodicLift L V)
    (M : ℕ) (hM : 0 < M) (d : Bool) (v : (Fin n → Fin M) → ℝ),
    let P := torus hn L h hL hh V hc hp
    let Q := fun k => cube hn L h hL hh M hM k d (v k)
    ∃ R : Space P ≃ₗ[ℂ] ((k : Fin n → Fin M) → Space (Q k)),
      (∀ u k, ∀ᵐ x ∂cellMeasure (Q k), R u k x = u x) ∧
      (∀ u, ‖u‖^2 = ∑ k, ‖R u k‖^2) ∧
      (d = false → ∀ u g, formJet P u g →
        ∀ k, formJet (Q k) (R u k) (fun j => R (g j) k)) ∧
      (d = true → ∀ (u : ∀ k, Space (Q k)) (g : ∀ k, Grad (Q k)),
        (∀ k, formJet (Q k) (u k) (g k)) →
        formJet P (R.symm u) (fun j => R.symm (fun k => g k j)))

end JointExpansions.AN19.Spectral.CubeEmbedding
