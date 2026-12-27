import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

namespace JointAnalysis.AN08

def EquationRangeSpec : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {N m s : ℕ} (A : Matrix (Fin m) (Fin N) 𝕜)
    (f : Fin s → Fin N → (X →L[𝕜] 𝕜)),
    ∃ L : (Fin N → X) →L[𝕜] ((Fin m → X) × (Fin s → 𝕜)),
      (∀ x, L x = (fun i => ∑ j, A i j • x j, fun l => ∑ j, f l j (x j))) ∧
      IsClosed (Set.range L) ∧
      ∃ Q : L.range →L[𝕜] (Fin N → X), ∀ w, L (Q w) = w.val

end JointAnalysis.AN08
