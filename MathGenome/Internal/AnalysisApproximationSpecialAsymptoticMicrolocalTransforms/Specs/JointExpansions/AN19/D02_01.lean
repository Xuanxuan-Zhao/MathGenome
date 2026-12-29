import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiPairing

open MeasureTheory Complex
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_01

/-- The pointwise formula represents the Weyl pairing and acts on L² classes.
For a unitary equivalence the inverse is its Hilbert adjoint. -/
def Expected.waves : Prop := ∀ (d : ℕ) (h : SemiParam),
  let A := fun (l : Phase d) (f : E d → ℂ) (x : E d) =>
    exp (I * ↑(dot l.1 (x + (h.val / 2) • l.2))) * f (x + h.val • l.2)
  (∀ (l : Phase d) (f g : SchwartzMap (E d) ℂ),
    weylPairing h (fun z => exp (I * ↑(dot l.1 z.1 + dot l.2 z.2))) f g =
      l2Pairing (A l f) g) ∧
  ∃ T : Phase d → L2 d ≃ₗᵢ[ℂ] L2 d,
    (∀ l (f : E d → ℂ) (hf : MemLp f 2 volume), ⇑(T l hf.toLp) =ᵐ[volume] A l f) ∧
    (∀ l m f, T l (T m f) =
      exp (I * ↑(h.val * (dot l.2 m.1 - dot l.1 m.2) / 2)) • T (l + m) f) ∧
    ∀ l, (T l).symm = T (-l)

end JointExpansions.AN19.D02_01
