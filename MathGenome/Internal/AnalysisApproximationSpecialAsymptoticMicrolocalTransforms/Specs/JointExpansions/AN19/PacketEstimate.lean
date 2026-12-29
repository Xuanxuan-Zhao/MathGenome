import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PacketResolution

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.PacketEstimate
open PacketResolution
variable {d : ℕ}

def lengthSq (v : Phase d) : ℝ := ‖v.1‖^2 + ‖v.2‖^2

def rotation (v : Phase d) : Phase d := (-v.2, v.1)

def phaseDot (u v : Phase d) : ℝ := dot u.1 v.1 + dot u.2 v.2

def gaussianIntegral (h : SemiParam) (a : Phase d → ℂ) (z w : Phase d) : ℂ :=
  ∫ v : Phase d, a ((2 : ℝ)⁻¹ • (z+w) + Real.sqrt h.val • v) *
    (Real.exp (-lengthSq v) : ℂ) *
    Complex.exp (Complex.I * ((phaseDot (rotation (z-w)) v / Real.sqrt h.val : ℝ) : ℂ))
    ∂volume.prod volume

def axis : Fin d ⊕ Fin d → Phase d
  | .inl j => (EuclideanSpace.single j 1, 0)
  | .inr j => (0, EuclideanSpace.single j 1)

/-- Sum over ordered partial derivatives (each multiindex occurs between 1 and k! times). -/
def derivativeSum (m : ℕ) (a : Phase d → ℂ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), ∑ J : Fin k → Fin d ⊕ Fin d,
    ⨆ x, ‖iteratedFDeriv ℝ k a x (axis ∘ J)‖

def weight (N : ℕ) (h : SemiParam) (z w : Phase d) : ℝ :=
  ((1 + lengthSq (z-w) / h.val)^N)⁻¹

def Expected.packets : Prop := ∀ (d : ℕ) (h : SemiParam) (w : Phase d),
  ∃ g : SchwartzMap (E d) ℂ, ⇑g = packet h w

def Expected.formula : Prop := ∀ (d : ℕ) (h : SemiParam) (z w : Phase d),
  ∃ θ : ℝ, ∀ (a : Phase d → ℂ) (u v : SchwartzMap (E d) ℂ),
    ⇑u = packet h w → ⇑v = packet h z →
    weylPairing h a u v = ((Real.pi : ℂ)^d)⁻¹ *
      Complex.exp (Complex.I * θ) * gaussianIntegral h a z w

def Expected.decay : Prop := ∀ d N : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ a : SemiParam → Phase d → ℂ, IsSemiSymbol a →
  ∀ (h : SemiParam) (z w : Phase d) (u v : SchwartzMap (E d) ℂ),
    ⇑u = packet h w → ⇑v = packet h z →
    ‖weylPairing h (a h) u v‖ ≤ C * derivativeSum (2*N) (a h) * weight N h z w

def Expected.schur : Prop := ∀ d N : ℕ, d < N → ∃ C : ℝ, 0 < C ∧
  ∀ (h : SemiParam) (z : Phase d),
    Integrable (weight N h z) (packetMeasure d h) ∧
    Integrable (fun w => weight N h w z) (packetMeasure d h) ∧
    (∫ w, weight N h z w ∂packetMeasure d h) ≤ C ∧
    (∫ w, weight N h w z ∂packetMeasure d h) ≤ C
end JointExpansions.AN19.PacketEstimate
