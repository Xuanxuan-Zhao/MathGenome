import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalSymbol

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ContDiff ComplexConjugate
namespace FourVolumes.AN05.GraphTrace
open NormalSymbol

variable {n q : ℕ}

def slabMeasure (a : ℝ) : Measure ℝ := volume.restrict (Set.Ioo (-a) 0)

def testNorm (ψ : FaceSpace n → ℂ) : ℝ :=
  Real.sqrt ((eLpNorm ψ 2 volume).toReal ^ 2 +
    ∑ i : Tang n, (eLpNorm (fun x => fderiv ℝ ψ x (Pi.single i 1)) 2 volume).toReal ^ 2)

/-- The absolutely continuous representative is written backwards from its
endpoint. The integrand d is the L² derivative. -/
def Endpoint (a : ℝ) (g d : ℝ → ℂ) (b : ℂ) : Prop :=
  MemLp g 2 (slabMeasure a) ∧ MemLp d 2 (slabMeasure a) ∧
  ∀ᵐ t ∂slabMeasure a, b = g t + ∫ s in Set.Ioo t 0, d s

def bound (a : ℝ) (g d : ℝ → ℂ) : ℝ :=
  (Real.sqrt a)⁻¹ * (eLpNorm g 2 (slabMeasure a)).toReal +
    Real.sqrt a * (eLpNorm d 2 (slabMeasure a)).toReal

/-- Apply the conjugate transpose of the unitary matrix of frame minors. -/
def coeff (e : Fin n → Cn n) (u : AntiFiber n q) (J : AntiIndex n q) : ℂ :=
  ∑ K : AntiIndex n q, conj (inFrame e (antiBasis n q J) K) * u K

def pairing (h : OpenPartialHomeomorph (Cn n) (Flat n))
    (e : Flat n → Fin n → Cn n) (u : Cn n → AntiFiber n q)
    (J : AntiIndex n q) (ψ : FaceSpace n → ℂ) (t : ℝ) : ℂ :=
  ∫ x : FaceSpace n, ψ x * coeff (e (x,t)) (u (h.symm (x,t))) J

def Adapted (Ω : Opens (Cn n)) (h : OpenPartialHomeomorph (Cn n) (Flat n))
    (e : Flat n → Fin n → Cn n) (k : Fin n) : Prop :=
  ContDiffOn ℝ ∞ h h.source ∧ ContDiffOn ℝ ∞ h.symm h.target ∧
  (∀ z ∈ h.source, z ∈ Ω ↔ (h z).2 < 0) ∧ ContDiffOn ℝ ∞ e h.target ∧
  ∀ x ∈ h.target,
    let ξ := conormal (fun z => (h z).2) (h.symm x)
    ξ ≠ 0 ∧ e x k = (euclideanLength ξ)⁻¹ • ξ ∧
    ∀ i j, ∑ l, conj (e x i l) * e x j l = if i = j then 1 else 0

def Expected.trace : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (φ : Cn n → ℝ), q+1 ≤ n →
    SmoothBoundedDomain (Ω : Set (Cn n)) → UpToClosure 2 Ω φ →
    ∀ u : WeightedL2 Ω φ (q+1), u ∈ (hilbertDelBarAdjoint Ω φ q).domain →
    u ∈ (maximalDelBar Ω φ (q+1)).domain →
    ∀ (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n)
      (k : Fin n), Adapted Ω h e k →
    ∀ (a : ℝ), 0 < a → ∀ K : Set (FaceSpace n), IsCompact K →
      K ×ˢ Set.Icc (-a) 0 ⊆ h.target →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : AntiIndex n (q+1)) (ψ : FaceSpace n → ℂ),
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      let g := pairing h e u J ψ
      ∃ (d : ℝ → ℂ) (b : ℂ), Endpoint a g d b ∧
        ‖b‖ ≤ bound a g d ∧ bound a g d ≤ C * testNorm ψ ∧ (k ∈ J.val → b = 0)

end FourVolumes.AN05.GraphTrace
