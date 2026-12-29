import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_05

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.Composition.Dyadic
open Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def scale (i : ℕ) := (1/2 : ℝ)^i
def zoom {d : ℕ} (α : E d → ℂ) (i : ℕ) (u : E d) := α (scale i • u)
def increment {X : Type} (g : ℕ → X → ℂ) : ℕ → X → ℂ
  | 0 => g 0
  | i+1 => g (i+1) - g i

def block {X : Type} (D : ℕ → ℕ → X → ℂ) (p : ℕ × ℕ) :=
  increment (fun i => increment (D i) p.2) p.1

variable {x y w n k : ℕ} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
  (L : Coordinates n k y) (b : E y) {l : ℕ}
  (χ : E (n+k+y) → ℂ) (ψ : Fin l → Point x w n k y → ℂ)
  (α : E n → ℂ) (β : E k → ℂ)

def complement (i j : ℕ) (z : E x × E w) :=
  (∫ t, FioLimits.cut P α (scale i) (z.1,t) * FioLimits.cut Q β (scale j) (t,z.2)) -
  ∑ a, phaseFactor (x+w) (n+k+y) * ∫ θ, ∫ η, ∫ t,
    let q := L.symm (Matching.encode b (θ,η,t))
    Complex.exp (Complex.I * ↑(P.φ ((z.1,t),θ) + Q.φ ((t,z.2),η))) *
      (χ q * ψ a (z,q) * P.a ((z.1,t),θ) * Q.a ((t,z.2),η) *
        (zoom α i θ * zoom β j η))

def bandIntegral (p : ℕ × ℕ) (z : E x × E w) :=
  phaseFactor (x+w) (n+k+y) * ∫ θ, ∫ η, ∫ t,
    let q := L.symm (Matching.encode b (θ,η,t))
    Complex.exp (Complex.I * ↑((if n = 0 then 0 else P.φ ((z.1,t),θ)) +
      (if k = 0 then 0 else Q.φ ((t,z.2),η)))) *
      P.a ((z.1,t),θ) * Q.a ((t,z.2),η) * (1 - χ q * ∑ a, ψ a (z,q)) *
      increment (zoom α) p.1 θ * increment (zoom β) p.2 η

def Expected.identity : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
    (L : Coordinates n k y) (b : E y) S e Λ,
    Data P Q L b S e Λ →
    ∀ {l : ℕ} (ψ : Fin l → Point x w n k y → ℂ),
    (∀ i, Window S (ψ i)) →
    (∀ q, Relevant P Q L b q → ∀ᶠ r in 𝓝 q, ∑ i, ψ i r = 1) →
    ∀ α β χ, FrequencyCutoff α → FrequencyCutoff β → SymbolCutoff χ →
    ∀ p, block (complement P Q L b χ ψ α β) p = bandIntegral P Q L b χ ψ α β p

end JointExpansions.AN19.Composition.Dyadic
