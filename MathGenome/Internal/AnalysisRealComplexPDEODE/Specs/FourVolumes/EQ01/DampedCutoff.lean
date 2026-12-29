import Mathlib.Analysis.Normed.Operator.NormedSpace
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedData
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedScalar
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set NormedSpace
open scoped NNReal
namespace FourVolumes.EQ01.DampedCutoff
open DampedData.Expected
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (C : Calculus (H := H)) (N : ℝ≥0)

def P := C.E (Iic N)
def B := C.bounded ((Iic N).indicator coordinate)
def R := C.bounded ((Iic N).indicator root)

def block (ε : ℝ) : H × H →L[ℝ] H × H :=
  let f := ContinuousLinearMap.fst ℝ H H
  let g := ContinuousLinearMap.snd ℝ H H
  g.prod ((-ε⁻¹) • (g + (B C N).comp f))

local instance endTop : IsTopologicalRing (H × H →L[ℝ] H × H) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (H × H →L[ℝ] H × H) (inferInstance : (SeminormedRing (H × H →L[ℝ] H × H))).toNonUnitalSeminormedRing

def orbit (ε : ℝ) (x y : H) (t : ℝ) : H × H :=
  exp (t • block C N ε) (P C N x, P C N y)

def Classical (ε : ℝ) (x y : H) (w : ℝ → H × H) : Prop :=
  w 0 = (P C N x, P C N y) ∧ ∀ t ∈ Ici (0 : ℝ),
    P C N (w t).1 = (w t).1 ∧ P C N (w t).2 = (w t).2 ∧
    HasDerivWithinAt w (block C N ε (w t)) (Ici 0) t

def energy (ε : ℝ) (w : ℝ → H × H) (t : ℝ) :=
  ε * ‖(w t).2‖^2 + ‖R C N (w t).1‖^2

namespace Expected
def graphs : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Calculus (H := H)) (N : ℝ≥0) (z : H),
    (P C N z, B C N z) ∈ (C.integral coordinate).graph ∧
    (P C N z, R C N z) ∈ (squareRoot C).graph

def solve : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Calculus (H := H)) (N : ℝ≥0) (ε : ℝ), ε ∈ Ioc (0 : ℝ) 1 →
    ∀ x y : H, Classical C N ε x y (orbit C N ε x y) ∧
    (∀ w, Classical C N ε x y w → EqOn w (orbit C N ε x y) (Ici 0)) ∧
    ∀ t ∈ Ici (0 : ℝ), (orbit C N ε x y t).1 =
      C.bounded ((Iic N).indicator (fun s => dampedF₀ (ε * s) (t/ε))) x +
      ε • C.bounded ((Iic N).indicator (fun s => dampedF₁ (ε * s) (t/ε))) y

def decay : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Calculus (H := H)) (N M : ℝ≥0) (ε : ℝ), ε ∈ Ioc (0 : ℝ) 1 →
    ∀ x y a b : H, ∀ w q, Classical C N ε x y w → Classical C M ε a b q →
    AntitoneOn (energy C N ε w) (Ici 0) ∧
    AntitoneOn (fun t => ε * ‖(w t).2 - (q t).2‖^2 +
      ‖R C N (w t).1 - R C M (q t).1‖^2) (Ici (0 : ℝ))

def project : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Calculus (H := H)) (N : ℝ≥0) (ε : ℝ) (x : VValue C) (y : H)
    (u : ℝ → VValue C) (v : ℝ → H), EnergySolutionValue C ε x y u v →
    Classical C N ε (inclusionValue C x) y
      (fun t => (P C N (inclusionValue C (u t)), P C N (v t)))

end Expected
end FourVolumes.EQ01.DampedCutoff
