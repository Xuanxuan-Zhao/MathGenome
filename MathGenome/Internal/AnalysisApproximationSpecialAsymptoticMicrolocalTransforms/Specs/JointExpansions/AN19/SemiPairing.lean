import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierScale

open MeasureTheory
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.SemiPairing.Expected

def unitary : Prop := ∀ (d : ℕ) (h : SemiParam), ∃ U : L2 d ≃ₗᵢ[ℂ] L2 d,
  ∀ (f : E d → ℂ) (hf : MemLp f 2 volume), Integrable f →
    (⇑(U hf.toLp) =ᵐ[volume] semiFourier h f) ∧
    (⇑(U.symm hf.toLp) =ᵐ[volume] semiInverseFourier h f)

def pairing : Prop := ∀ {d : ℕ} {a : SemiParam → Phase d → ℂ}, IsSemiSymbol a →
  ∀ h : SemiParam,
    (∀ (u v : SchwartzMap (E d) ℂ),
      (∀ z : Phase d, Integrable (fun s : E d =>
        Complex.exp (Complex.I * ((dot s z.2 / h.val : ℝ) : ℂ)) *
        hermitian (u (z.1 - (2 : ℝ)⁻¹ • s)) (v (z.1 + (2 : ℝ)⁻¹ • s)))) ∧
      Integrable (fun z => a h z * weylTest h u v z) (volume.prod volume)) ∧
    Continuous (fun p : SchwartzMap (E d) ℂ × SchwartzMap (E d) ℂ =>
      weylPairing h (a h) p.1 p.2)

def position : Prop := ∀ {d : ℕ} (b : SemiParam → E d → ℂ),
  IsSemiSymbol (fun h (z : Phase d) => b h z.1) →
  ∀ (h : SemiParam) (u v : SchwartzMap (E d) ℂ),
    weylPairing h (fun z => b h z.1) u v = l2Pairing (fun x => b h x * u x) v

def momentum : Prop := ∀ {d : ℕ} (b : SemiParam → E d → ℂ),
  IsSemiSymbol (fun h (z : Phase d) => b h z.2) →
  ∀ (h : SemiParam) (u v : SchwartzMap (E d) ℂ),
    weylPairing h (fun z => b h z.2) u v = l2Pairing (semiMultiplier h (b h) u) v
end JointExpansions.AN19.SemiPairing.Expected
