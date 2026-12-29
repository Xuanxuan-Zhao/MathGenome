import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TranslationSpine
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace A056.Varifold.ConeProductSpec

variable {N m : ℕ} (L : Submodule ℝ (E N))

/-- Encode a transverse plane T by the ambient plane S = L ⊕ T.
The support condition below restricts these coordinates to admissible S. -/
abbrev Fiber (m : ℕ) := Lᗮ × G N m

def joined (S : G N m) : Prop :=
  L ⊔ (Lᗮ ⊓ planeSubspace S) = planeSubspace S ∧
  Module.finrank ℝ (Lᗮ ⊓ planeSubspace S : Submodule ℝ (E N)) =
    m - Module.finrank ℝ L

def assemble (p : L × Fiber L m) : GrassmannBundle (univ : Set (E N)) m :=
  (⟨(p.1 : E N) + (p.2.1 : E N), mem_univ _⟩, p.2.2)

/-- On joined planes the compression of S is the orthogonal projector onto T. -/
def normalDiv (X : Lᗮ → Lᗮ) (p : Fiber L m) : ℝ :=
  LinearMap.trace ℝ Lᗮ
    ((Lᗮ.orthogonalProjectionOnto.comp
      (p.2.val.comp (Lᗮ.subtypeL.comp (fderiv ℝ X p.1)))).toLinearMap)

def Factor (C : Varifold (univ : Set (E N)) m) (W : Measure (Fiber L m)) : Prop :=
  IsRadon W ∧
  (∀ p ∈ W.support, joined L p.2) ∧
  (volume.prod W).map (assemble L) = C.val ∧
  (∀ X : Lᗮ → Lᗮ, ContDiff ℝ 1 X → HasCompactSupport X →
    ∫ p, normalDiv L X p ∂W = 0) ∧
  ∀ t : ℝ, 0 < t → ENNReal.ofReal t ^ (m - Module.finrank ℝ L) •
    W.map (fun p => (t • p.1, p.2)) = W

def statement : Prop :=
  ∀ {N m : ℕ} (C : Varifold (univ : Set (E N)) m), 1 ≤ m →
  C.val ≠ 0 → C.Stationary → C.IsIntegral → C.IsCone →
  ∀ L : Submodule ℝ (E N), (L : Set (E N)) = C.spine →
  (∀ p ∈ C.val.support, joined L p.2) ∧ ∃ W, Factor L C W

end A056.Varifold.ConeProductSpec
