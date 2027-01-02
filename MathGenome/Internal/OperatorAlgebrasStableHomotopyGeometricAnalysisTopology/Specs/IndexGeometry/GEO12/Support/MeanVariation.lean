import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow Filter
namespace Specs.IndexGeometry.GEO12.MeanVariation

def metricLaw : Prop :=
  ∀ {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m},
  smoothMCF I F → normalParametrization I F → ∀ t ∈ I, ∀ x : M,
  ∀ n, unitNormal (F t) x n → ∀ v w : Tangent M x,
  HasDerivWithinAt (fun s => ⟪differential (F s) x v, differential (F s) x w⟫_ℝ)
    (-2 * scalarMean (F t) x n * flowSecondForm (F t) x n v w) I t

def densityLaw : Prop :=
  ∀ {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m},
  smoothMCF I F → normalParametrization I F → ∀ t ∈ I, ∀ x : M, ∀ b : Frame M x,
  HasDerivWithinAt (fun s => Real.sqrt (inducedGram (F s) x b).det)
    (-(‖meanVector (F t) x‖ ^ 2) * Real.sqrt (inducedGram (F t) x b).det) I t

/-- In centred coordinates G represents the gradient via its tangent pairings.
The Hessian subtracts the pairing of G with the coordinate acceleration
(the normal component drops out). A is the negative derivative of the normal,
with the raised-index identity recorded explicitly. -/
def normalAndForm : Prop :=
  ∀ {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m},
  smoothMCF I F → normalParametrization I F → ∀ t ∈ I, ∀ x : M,
  let e := extChartAt M.model x
  let p := e x
  let f := F t ∘ e.symm
  ∀ N : ℝ → Model M → Ambient m,
  ContDiffWithinAt ℝ ∞ (Function.uncurry N) (I ×ˢ Set.univ) (t,p) →
  (∀ᶠ q in 𝓝[I ×ˢ Set.univ] (t,p), unitNormal (F q.1) (e.symm q.2) (N q.1 q.2)) →
  let n := N t p
  let H := fun z => scalarMean (F t) (e.symm z) (N t z)
  let A := fun v => -(fderiv ℝ (N t) p v)
  ∃ G : Ambient m, ⟪G,n⟫_ℝ = 0 ∧
    (∀ v, ⟪G, fderiv ℝ f p v⟫_ℝ = fderiv ℝ H p v) ∧
    HasDerivWithinAt (fun s => N s p) (-G) I t ∧
    ∀ v w : Tangent M x,
    let u := components x x v
    let r := components x x w
    ⟪A u,n⟫_ℝ = 0 ∧ ⟪A u, differential (F t) x w⟫_ℝ = flowSecondForm (F t) x n v w ∧
    HasDerivWithinAt (fun s => flowSecondForm (F s) x (N s p) v w)
      ((fderiv ℝ (fderiv ℝ H) p u r - ⟪G, fderiv ℝ (fderiv ℝ f) p u r⟫_ℝ) -
        H p * ⟪A u,A r⟫_ℝ) I t

def reversal : Prop :=
  ∀ {M : Manifold} {m : ℕ} {f : M → Ambient m} {x : M} {n},
  unitNormal f x n → unitNormal f x (-n) ∧ scalarMean f x (-n) = -scalarMean f x n ∧
  ∀ v w, flowSecondForm f x (-n) v w = -flowSecondForm f x n v w

end Specs.IndexGeometry.GEO12.MeanVariation
