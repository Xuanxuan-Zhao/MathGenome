import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RadialFiber

noncomputable section
open scoped ContDiff
namespace JointExpansions.AN19

def hamiltonField {d : ℕ} (p : Phase d → ℝ) (z : Phase d) : Phase d :=
  (∑ i : Fin d, let e : E d := EuclideanSpace.single i (1 : ℝ)
                (fderiv ℝ p z (0, e)) • e,
   ∑ i : Fin d, let e : E d := EuclideanSpace.single i (1 : ℝ)
                (-fderiv ℝ p z (e, 0)) • e)

def extendPhaseMap {d : ℕ} (f : Phase d → Phase d) (z : CompactPhase d) : CompactPhase d :=
  Sum.elim (fun ξ => ((f (z.1, ξ)).1, finiteFiber (f (z.1, ξ)).2))
    (fun θ => (z.1, infiniteFiber θ)) z.2

def IsCompactHamiltonFlow {d : ℕ} (p : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry Φ) ∧
  (∀ z, Φ 0 z = z) ∧
  (∀ z t, HasDerivAt (fun s => Φ s z) (hamiltonField p (Φ t z)) t) ∧
  (∀ t s z, Φ (t + s) z = Φ t (Φ s z)) ∧
  (∀ t z, z ∉ tsupport p → Φ t z = z) ∧
  (∃ R : ℝ, ∀ t x ξ, R < ‖ξ‖ →
    extendPhaseMap (Φ t) (x, finiteFiber ξ) = (x, finiteFiber ξ)) ∧
  (∀ t x θ, extendPhaseMap (Φ t) (x, infiniteFiber θ) = (x, infiniteFiber θ)) ∧
  ∀ T : ℝ, ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ t : ℝ, |t| ≤ T → ∀ z,
    ‖iteratedFDeriv ℝ k (Function.uncurry Φ) (t, z)‖ ≤ C

def Expected.compactFlow : Prop :=
  ∀ {d : ℕ} (p : Phase d → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
    ∃ Φ, IsCompactHamiltonFlow p Φ

end JointExpansions.AN19
