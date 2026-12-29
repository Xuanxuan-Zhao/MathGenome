import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FioLimits

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.GraphMatchData
open Matching

abbrev Global (n N : ℕ) := FioLimits.Patch (n := n) (m := n) ⊤ ⊤ N
variable {n N M : ℕ} (P : Global n N) (Q : Global n M)

def activeMatch (z : E n × E n) (u : Block N M n) : Prop :=
  ((z.1,u.2.2),u.1) ∈ criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a ∧
  ((u.2.2,z.2),u.2.1) ∈ criticalSet Q.Ω Q.φ ∩ phaseEssentialSupport Q.a ∧
  fderiv ℝ (fun y => P.φ ((z.1,y),u.1)) u.2.2 =
    -fderiv ℝ (fun y => Q.φ ((y,z.2),u.2.1)) u.2.2

def productAmp (L : Coordinates N M n) (χ : E (N+M+n) → ℂ)
    (ψ : Point n n N M n → ℂ) (q : Point n n N M n) :=
  χ q.2 * ψ q * ((radius (L q.2) ^ n)⁻¹ : ℝ) *
    P.a (left L 0 q) * Q.a (right L 0 q)

structure Data where
  L : Coordinates N M n
  volume_preserving : MeasurePreserving L volume volume
  S : Set (Point n n N M n)
  cone : PhaseCone S
  legs : ∀ q ∈ S, left L 0 q ∈ P.Ω ∧ right L 0 q ∈ Q.Ω
  ψ : Point n n N M n → ℂ
  smooth : ContDiffOn ℝ ∞ ψ {q | q.2 ≠ 0}
  hom : ∀ q, ∀ r : ℝ, 0 < r → ψ (q.1,r • q.2) = ψ q
  localized : angularLocalization S ψ
  one : ∀ z u, activeMatch P Q z u →
    ∀ᶠ q in 𝓝 (z,L.symm (encode 0 u)), ψ q = 1
  χ : E (N+M+n) → ℂ
  cutoff : SymbolCutoff χ
  angular : angularLocalization S (productAmp P Q L χ ψ)
  properSupport : ∃ X Y : Set (E n), IsCompact X ∧ IsCompact Y ∧
    tsupport (productAmp P Q L χ ψ) ⊆ (X ×ˢ Y) ×ˢ Set.univ
  classicalAmp : classicalPhaseAmplitude Set.univ
    (phaseOrder (n+n) (N+M+n) (P.order + Q.order)) (productAmp P Q L χ ψ)
  essential : ∀ q ∈ S, q ∈ phaseEssentialSupport (productAmp P Q L χ ψ) →
    left L 0 q ∈ phaseEssentialSupport P.a ∧ right L 0 q ∈ phaseEssentialSupport Q.a

variable {P Q} (D : Data P Q)
def Data.phase := combined D.L 0 P.φ Q.φ
def Data.amp := productAmp P Q D.L D.χ D.ψ

def Data.matched (α : E N → ℂ) (β : E M → ℂ) (j : ℕ) (z : E n × E n) : ℂ :=
  ∫ u : Block N M n,
    let p := ((z.1,u.2.2),u.1)
    let q := ((u.2.2,z.2),u.2.1)
    let t := D.L.symm (encode 0 u)
    let ε := ((2 : ℝ)^j)⁻¹
    (phaseFactor (n+n) N * (Complex.exp (Complex.I * P.φ p) * (P.a p * α (ε • u.1)))) *
    (phaseFactor (n+n) M * (Complex.exp (Complex.I * Q.φ q) * (Q.a q * β (ε • u.2.1)))) *
    (D.χ t * D.ψ (z,t))

def Expected.exists_data : Prop :=
  ∀ {n N M : ℕ}, 0 < N → 0 < M → ∀ (P : Global n N) (Q : Global n M), Nonempty (Data P Q)

end JointExpansions.AN19.GraphMatchData
