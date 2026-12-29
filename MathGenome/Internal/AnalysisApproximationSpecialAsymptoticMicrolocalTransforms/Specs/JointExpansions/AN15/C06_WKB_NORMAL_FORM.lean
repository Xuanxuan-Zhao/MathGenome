import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.WkbChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.WkbCorrection

noncomputable section
namespace JointExpansions.AN15.WKB
open Set ComplexConjugate

abbrev Column (K : Type) := (ℝ → K) × (ℝ → K)

variable {K : Type} [RCLike K]

def Solution (S : ℝ) (P : ℝ → K) (X : Column K) : Prop :=
  ∀ t ∈ Icc 0 S, HasDerivWithinAt X.1 (X.2 t) (Icc 0 S) t ∧
    HasDerivWithinAt X.2 (P t * X.1 t) (Icc 0 S) t

def Fundamental (S : ℝ) (P : ℝ → K) (X Y : Column K) : Prop :=
  Solution S P X ∧ Solution S P Y ∧
  ∀ Z, Solution S P Z → ∃! c : K × K, ∀ t ∈ Icc 0 S,
    c.1 * X.1 t + c.2 * Y.1 t = Z.1 t ∧ c.1 * X.2 t + c.2 * Y.2 t = Z.2 t

def bare (h : ℝ) (z : ℂ) (s : ℝ) := Complex.exp (z * s / h)

def Leading (S h C : ℝ) (p : ℝ → ℝ) (z : ℂ) (X : Column ℂ) : Prop :=
  let a := if z = -1 then S else 0
  Solution S (fun t => (p t : ℂ)) X ∧
  X.1 a = bare h z a ∧ (h : ℂ) * X.2 a = z * bare h z a ∧
  ∀ t ∈ Icc 0 S, ‖X.1 t - bare h z t‖ + ‖(h : ℂ) * X.2 t - z * bare h z t‖ ≤
    C * h * ‖bare h z t‖

def project {L : Type} (f : ℂ → L) (X : Column ℂ) : Column L := (f ∘ X.1, f ∘ X.2)

def normalFormSpec : Prop :=
  ∀ {a b c : ℝ} {q : ℝ → ℝ}, a < b → 0 < c → ContDiffOn ℝ 2 q (Icc a b) →
    (∀ x ∈ Icc a b, c ≤ |q x|) →
    ∃ σ R, Chart a b q σ R ∧
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
    let S := phase a q b
    let p := fun t => σ / h^2 + R t
    let z := if σ = 1 then (1 : ℂ) else Complex.I
    ∃ X : ℂ → Column ℂ,
      (∀ w : ℂ, w^2 = σ → Leading S h C p w (X w)) ∧
      Fundamental S (fun t => (p t : ℂ)) (X z) (X (-z)) ∧
      (σ = -1 →
        (∀ t ∈ Icc 0 S, (X (-Complex.I)).1 t = conj ((X Complex.I).1 t) ∧
          (X (-Complex.I)).2 t = conj ((X Complex.I).2 t)) ∧
        Fundamental S p (project Complex.re (X Complex.I)) (project Complex.im (X Complex.I)))

end JointExpansions.AN15.WKB
