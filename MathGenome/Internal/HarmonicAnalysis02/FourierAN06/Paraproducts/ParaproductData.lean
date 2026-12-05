import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.ParaproductData
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.FormData

/-! # Continuous paraproduct data -/

open MeasureTheory

namespace FourierAN06.Paraproducts

open FourierAN06.Testing (Euclidean Test)
open FourierAN06.Testing.Reproducing (Kernel)

noncomputable section

variable {d : ℕ}

@[inherit_doc Specs.FourierAN06.Paraproducts.IsAveragingBump]
abbrev IsAveragingBump (φ : Kernel d) : Prop :=
  Specs.FourierAN06.Paraproducts.IsAveragingBump φ

@[inherit_doc Specs.FourierAN06.Paraproducts.Kernels]
abbrev Kernels (d : ℕ) := Specs.FourierAN06.Paraproducts.Kernels d

@[inherit_doc Specs.FourierAN06.Paraproducts.Symbol]
abbrev Symbol (d : ℕ) := Specs.FourierAN06.Paraproducts.Symbol d

@[inherit_doc Specs.FourierAN06.Paraproducts.P]
abbrev P (K : Kernels d) (t : ℝ) (f : Euclidean d → ℂ) : Euclidean d → ℂ :=
  Specs.FourierAN06.Paraproducts.P K t f

@[inherit_doc Specs.FourierAN06.Paraproducts.Q]
abbrev Q (K : Kernels d) (t : ℝ) (f : Euclidean d → ℂ) : Euclidean d → ℂ :=
  Specs.FourierAN06.Paraproducts.Q K t f

@[inherit_doc Specs.FourierAN06.Paraproducts.pairingIntegrand]
abbrev pairingIntegrand (K : Kernels d) (b : Symbol d) (f g : Euclidean d → ℂ)
    (x : Euclidean d) (t : ℝ) : ℂ :=
  Specs.FourierAN06.Paraproducts.pairingIntegrand K b f g x t

@[inherit_doc Specs.FourierAN06.Paraproducts.pairing]
abbrev pairing (K : Kernels d) (b : Symbol d) (f g : Test d) : ℂ :=
  Specs.FourierAN06.Paraproducts.pairing K b f g

@[inherit_doc Specs.FourierAN06.Paraproducts.paraproductMeasure]
abbrev paraproductMeasure (K : Kernels d) (b : Symbol d) : Measure (Euclidean d × ℝ) :=
  Specs.FourierAN06.Paraproducts.paraproductMeasure K b

end

end FourierAN06.Paraproducts
