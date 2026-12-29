import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Collar
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSHClosure

noncomputable section
open Set
open scoped Classical
namespace FourVolumes.AN05.Boundary
open Collar

def sufficiency : Prop :=
  ∀ {n : ℕ} (D : Set (Cn n)) (ρ : Cn n → ℝ), IsDomain D →
    Bornology.IsBounded D → RegularDefining D ρ →
    (∀ p ∈ frontier D, ∀ v, dz ρ p v = 0 → 0 ≤ (leviForm ρ p v).re) →
    ∃ (r s C A b : ℝ) (N P : Cn n → Cn n) (δ : Cn n → ℝ),
      0 < s ∧ s < r ∧ 0 < C ∧ 0 < A ∧ NormalCoordinates D r N P δ ∧
      let G := D ∩ Tube D s
      let u := fun x => -Real.log (-δ x) + A * euclideanLength x ^ 2
      (∀ x ∈ G, ∀ v : Cn n,
        let w := (∑ j, star (N (P x) j) * v j) • N (P x)
        let y := v - w
        dz δ (P x) y = 0 ∧ ‖dz δ x v‖ = euclideanLength w / 2 ∧
        -C * ((-δ x) * euclideanLength y ^ 2 + euclideanLength y * euclideanLength w +
          euclideanLength w ^ 2) ≤ (leviForm δ x v).re) ∧
      IsPlurisubharmonicOn G (fun x => (u x : EReal)) ∧
      IsContinuousPSHExhaustion D (fun x => if x ∈ G then max b (u x) else b)

end FourVolumes.AN05.Boundary
