import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LFixedCrossing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LPositiveTranslations

noncomputable section

open Filter Set
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.LSameEntry

open Base CAnnulusDef CDepthDef CReturnDef CPuzzleDef
open LComponentData L213 LInnerKernel LLiftData LReturns LLiftNormalization Limits

/-- Preservation of the first entry into the fixed parabolic annulus disk.
The source points and their first entry times may vary arbitrarily with the
index. The disk coordinates and the rotation bounds are the fixed-section
data of (6.11) and (6.14), with inward sign (1). -/
def fixed_disk_same_entry_type : Prop :=
  ∀ {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {mark : ℂ} {Γ E : Set ℂ},
    LComponentData param μ U r d mark → PuzzleBoundary param Γ → LiftLebesgueSet μ E →
    let A := returnComponent param U r d mark
    let S := depthHalfPlane
    let f := Exp.f param
    let l := freeFilter U
    ∀ (G : AddSubgroup (SignedTime U)),
      (G : Set (SignedTime U)) = signedReturnTimes param U r A →
    ∀ (P Q : ℂ → ℂ) (β : G →+ ℝ),
      D12Complex.BiholomorphicPair S A P Q →
      Function.Injective β → ¬ DiscreteTopology (range β) →
      (∀ t : G, EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r A t) ∘ P)
        (fun Z => Z + (β t : ℂ) * Complex.I) S) →
    ∀ (basis : Module.Basis (Fin 2) ℤ G) (p q : ℕ → ℕ),
      (basis 0 : SignedTime U) ∈ positiveReturnTimes param U r A →
      (basis 1 : SignedTime U) ∈ positiveReturnTimes param U r A →
      signedOfNat U p = (basis 0 : SignedTime U) →
      signedOfNat U q = (basis 1 : SignedTime U) →
      let a := β (basis 0)
      let b := -β (basis 1)
      0 < a → 0 < b → Irrational (a / b) →
    ∀ (W V : ℕ → Set ℂ) (Xminus X Xplus : ℝ), 0 < Xminus → Xminus < X →
      X < Xplus → X < Xplus - X →
      let chart := fun n Z => (r n : ℂ) * P Z
      let T := fun n => returnTime (p n) (q n)
      let H := fun n => returnHeight (p n) (q n) a b
      let Φ := fun n => annulusPhi f (chart n) (W n) (V n) (p n) (q n) a b
      let D := fun y n => annulusInnerDisk (Φ n) y
      ReturnData U.1 f (Ioi 0) chart p q a b →
      IsSectionAnnulus U Φ chart f p q a b (Ioi 0) X 1 →
    ∀ (φ ψ : ℕ → ℂ → ℂ),
      (∀ᶠ n in l, D12Complex.BiholomorphicPair (D X n) unitDisk (φ n) (ψ n) ∧ 0 < H n) →
      Tendsto H l atTop →
      (∀ b₀ > (0 : ℝ),
        DepthRotationAt l (D X) φ H f 1 p (fun _ => a) b₀ ∧
        DepthRotationAt l (D X) φ H f 1 q (fun _ => -b) b₀) →
    ∀ (N : ℝ), 1 < N →
    ∀ (x : ℕ → ℂ) (s : ℕ → ℕ) (J : ℕ → ℂ → ℂ) (κ : ℝ≥0∞),
      let z := fun n => (f^[s n]) (x n)
      let Λ := fun n => depthLogChart (φ n) (ψ n) (z n)
      ENNReal.ofReal (Xplus - X) ≤ κ →
      Tendsto (markedDepth (D X) φ H z) l (𝓝 κ) →
      Tendsto (fun n => depthDelta (φ n) (z n)) l (𝓝 0) →
      (∀ᶠ n in l, 0 < depthDelta (φ n) (z n) ∧
        x n ∈ E ∧ z n ∈ D X n ∧
        ∀ j < s n, (f^[j]) (x n) ∉ D X n ∧
          (f^[j]) (x n) ∉ closure (D Xminus n) \ D Xplus n) →
      (∀ R, StretchNeighborhood R → ∀ᶠ n in l,
        J n 1 = x n ∧ UnivalentOn R (J n) ∧
          EqOn ((f^[s n]) ∘ J n) (Λ n) R ∧
          UnivalentOn R ((f^[s n + T n]) ∘ J n)) →
      ∀ᶠ n in l, (f^[s n]) (J n (N : ℂ)) ∈ D X n ∧
        ∀ j < s n, (f^[j]) (J n (N : ℂ)) ∉ D X n

end Specs.YeChenExp.LSameEntry
