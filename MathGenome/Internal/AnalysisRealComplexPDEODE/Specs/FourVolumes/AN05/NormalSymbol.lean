import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Maximal
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FormCalculus

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05.NormalSymbol
open FormCalculus

variable {n q : ℕ}
abbrev Forms (n : ℕ) := CoordForm n ℂ
abbrev Output (n : ℕ) := Forms n × Forms n
abbrev Flat (n : ℕ) := FaceSpace n × ℝ
abbrev Tang (n : ℕ) := Fin (n*2-1)

def expand (v : AntiFiber n q) : Forms n := fun I J => antiCoord q I J v

def symbol (ξ : Cn n) (a : Forms n) : Output n :=
  (-dualInterior ξ a, leftWedge (barCovector ξ) a)

def inverseSymbol (ξ : Cn n) (b : Output n) : Forms n :=
  (∑ j, conj (ξ j) * ξ j)⁻¹ •
    (dualInterior ξ b.2 + leftWedge (barCovector ξ) (-b.1))

def conormal (r : Cn n → ℝ) (z : Cn n) : Cn n :=
  fun j => partialZBar j (fun x => (r x : ℂ)) z

/-- Interior pair tested against scalar functions, in the fixed coordinate basis.
The weight term has positive sign because the first component is -D. -/
def Interior (U : Set (Cn n)) (φ : Cn n → ℝ) (u : Cn n → AntiFiber n (q+1))
    (w : Cn n → Output n) : Prop :=
  ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ z in U, ψ z • w z) =
      ∫ z in U, ((∑ j, (partialZ j ψ z + ψ z * partialZ j (fun x => (φ x : ℂ)) z) •
        signedZBar j (expand (u z))),
        -(∑ j, partialZBar j ψ z • leftWedge (dzBar j) (expand (u z))))

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]

structure System (n : ℕ) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  A : Flat n → E →L[ℂ] F
  B : Tang n → Flat n → E →L[ℂ] F
  C : Flat n → E →L[ℂ] F

def System.post (L : System n E F) (D : Flat n → F →L[ℂ] H)
    (N : E →L[ℂ] H) : System n E H :=
  ⟨fun _ => N, fun i x => (D x).comp (L.B i x), fun x => (D x).comp (L.C x)⟩

/-- Distributional equality by transposition, differentiating the product of
test and coefficient. Regularity is only needed on the open half-chart. -/
def System.Weak (L : System n E F) (U : Set (Flat n)) (v : Flat n → E)
    (w : Flat n → F) : Prop :=
  ∀ ψ : Flat n → F →L[ℂ] ℂ, ContDiffOn ℝ ∞ ψ U → HasCompactSupport ψ → tsupport ψ ⊆ U →
    let g := fun x => ψ x (w x - L.C x (v x)) +
      fderiv ℝ (fun y => (ψ y).comp (L.A y)) x (0,1) (v x) +
      ∑ i, fderiv ℝ (fun y => (ψ y).comp (L.B i y)) x (Pi.single i 1,0) (v x)
    IntegrableOn g U ∧ (∫ x in U, g x) = 0

def System.L2 (L : System n E F) (U : Set (Flat n)) (v : Flat n → E) : Prop :=
  ∃ w, MemLp w 2 (volume.restrict U) ∧ L.Weak U v w

def complement (L : System n E F) (D : Flat n → F →L[ℂ] E) (x : Flat n) :=
  ContinuousLinearMap.id ℂ F - (L.A x).comp (D x)

def Split (L : System n E F) (D : Flat n → F →L[ℂ] E) (U : Set (Flat n)) : Prop :=
  ∀ v, MemLp v 2 (volume.restrict U) →
    (L.L2 U v ↔ (L.post D (ContinuousLinearMap.id ℂ E)).L2 U v ∧
      (L.post (complement L D) 0).L2 U v)

/-- Exterior power of a coframe by its minors. -/
def inFrame (e : Fin n → Cn n) (v : AntiFiber n q) : AntiFiber n q :=
  WithLp.toLp 2 fun J => ∑ K : AntiIndex n q,
    (Matrix.of fun i j => e (K.val.orderEmbOfFin K.property i)
      (J.val.orderEmbOfFin J.property j)).det * v K

def Comparable (U : Set (Flat n)) (W : Set (Cn n)) (φ : Cn n → ℝ)
    (g : Flat n → Cn n) (Y : Type) [NormedAddCommGroup Y] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ f : Cn n → Y,
    (MemLp f 2 (weightedMeasure W φ) ↔ MemLp (f ∘ g) 2 (volume.restrict U)) ∧
    eLpNorm f 2 (weightedMeasure W φ) ≤ ENNReal.ofReal c * eLpNorm (f ∘ g) 2 (volume.restrict U) ∧
    eLpNorm (f ∘ g) 2 (volume.restrict U) ≤ ENNReal.ofReal c * eLpNorm f 2 (weightedMeasure W φ)

def ChartAt (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) (p : Cn n) : Prop :=
  ∃ (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n)
    (k : Fin n) (L : System n (AntiFiber n (q+1)) (Output n))
    (D : Flat n → Output n →L[ℂ] AntiFiber n (q+1)),
    h p = 0 ∧ p ∈ h.source ∧ ContDiffOn ℝ ∞ h h.source ∧
    ContDiffOn ℝ ∞ h.symm h.target ∧
    (∀ z ∈ h.source, z ∈ Ω ↔ (h z).2 < 0) ∧
    ContDiffOn ℝ ∞ e h.target ∧ ContDiffOn ℝ ∞ L.A h.target ∧
    (∀ i, ContDiffOn ℝ ∞ (L.B i) h.target) ∧
    ContDiffOn ℝ ∞ D h.target ∧ ContDiffOn ℝ ∞ (complement L D) h.target ∧
    (∀ x ∈ h.target,
      let ξ := conormal (fun z => (h z).2) (h.symm x)
      ξ ≠ 0 ∧ e x k = (euclideanLength ξ)⁻¹ • ξ ∧
      (∀ i j, ∑ a, conj (e x i a) * e x j a = if i = j then 1 else 0) ∧
      (∀ v : AntiFiber n (q+1),
        (dualInterior ξ (expand (inFrame (e x) v)) = 0 ↔
          ∀ J : AntiIndex n (q+1), k ∈ J.val → v J = 0) ∧
        L.A x v = symbol ξ (expand (inFrame (e x) v)) ∧ D x (L.A x v) = v) ∧
      Function.Injective (L.A x)) ∧
    ∀ V : Set (Flat n), IsOpen V → IsCompact (closure V) → closure V ⊆ h.target →
      let U := V ∩ {x | x.2 < 0}
      let W := h.symm '' U
      ContinuousOn L.C (closure U) ∧ ContDiffOn ℝ 1 L.C U ∧
      Split L D U ∧
      Comparable U W φ h.symm (AntiFiber n (q+1)) ∧
      Comparable U W φ h.symm (Output n) ∧
      ∀ (v : Flat n → AntiFiber n (q+1)) (w : Cn n → Output n),
        MemLp v 2 (volume.restrict U) → MemLp w 2 (weightedMeasure W φ) →
        (Interior W φ (fun z => inFrame (e (h z)) (v (h z))) w ↔ L.Weak U v (w ∘ h.symm))

namespace Expected

def injection : Prop :=
  ∀ {n : ℕ} (ξ : Cn n), ξ ≠ 0 →
    Function.LeftInverse (inverseSymbol ξ) (symbol ξ) ∧ Function.Injective (symbol ξ)

def localization : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (φ : Cn n → ℝ), q+1 ≤ n →
    SmoothBoundedDomain (Ω : Set (Cn n)) → UpToClosure 2 Ω φ →
    ∀ (χ : Cn n → ℂ), ContDiffOn ℝ ∞ χ (closure (Ω : Set (Cn n))) →
    ∀ v : WeightedL2 Ω φ (q+1), ∃ u : WeightedL2 Ω φ (q+1),
      (∀ᵐ z ∂weightedMeasure Ω φ, u z = χ z • v z) ∧
      (v ∈ (maximalDelBar Ω φ (q+1)).domain → u ∈ (maximalDelBar Ω φ (q+1)).domain) ∧
      (v ∈ (hilbertDelBarAdjoint Ω φ q).domain → u ∈ (hilbertDelBarAdjoint Ω φ q).domain)

def charts : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (φ : Cn n → ℝ), q+1 ≤ n →
    SmoothBoundedDomain (Ω : Set (Cn n)) → UpToClosure 2 Ω φ →
    ∀ p ∈ frontier (Ω : Set (Cn n)), ChartAt Ω φ q p
end Expected
end FourVolumes.AN05.NormalSymbol
