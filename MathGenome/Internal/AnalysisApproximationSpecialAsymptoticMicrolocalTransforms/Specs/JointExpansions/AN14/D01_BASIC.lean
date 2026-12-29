import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.QProducts

namespace JointExpansions.AN14.Specs

def basicTermType := {r s : ℕ} → (Fin r → ℂ) → (Fin s → ℂ) → ℂ → ℂ → ℕ → ℂ
def basicPhiType := {r s : ℕ} → (Fin r → ℂ) → (Fin s → ℂ) → ℂ → ℂ → ℂ

noncomputable def basicTerm {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (q z : ℂ) (n : ℕ) : ℂ :=
  (∏ i, qProd (a i) q n) / (qProd q q n * ∏ j, qProd (b j) q n) *
    (((-1 : ℂ)^n * q^(n*(n-1)/2)) ^ ((1 : ℤ) + s - r)) * z^n

noncomputable def basicPhi {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (q z : ℂ) : ℂ := ∑' n, basicTerm a b q z n

def basicConvergence : Prop :=
  ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 →
    TendstoLocallyUniformlyOn (fun n x => qProd x q n) (fun x => qProdInf x q)
      Filter.atTop Set.univ ∧
    (∀ x, qProdInf x q = 0 ↔ ∃ m : ℕ, x = (q^m)⁻¹) ∧
    ∀ {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ),
      (∀ j (m : ℕ), b j ≠ (q^m)⁻¹) →
      (∀ i (m : ℕ), a i = (q^m)⁻¹ → ∀ z,
        (∀ n > m, basicTerm a b q z n = 0) ∧
        HasSum (basicTerm a b q z)
          (∑ n ∈ Finset.range (m+1), basicTerm a b q 1 n * z^n)) ∧
      ((∀ i (m : ℕ), a i ≠ (q^m)⁻¹) →
        (r ≤ s → (∀ z, Summable (basicTerm a b q z)) ∧
          Differentiable ℂ (basicPhi a b q)) ∧
        (r = s+1 → ∀ z, (Summable (basicTerm a b q z) ↔ ‖z‖ < 1) ∧
          (1 ≤ ‖z‖ → ¬ Filter.Tendsto (basicTerm a b q z) Filter.atTop (nhds 0))) ∧
        (s+1 < r → ∀ z, z ≠ 0 → ¬ Filter.Tendsto (basicTerm a b q z) Filter.atTop (nhds 0)))

end JointExpansions.AN14.Specs
