import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_04
import Mathlib.Topology.Semicontinuity.Defs

namespace FourVolumeAnalysis.AN17.LimitingClarke

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

def upperType : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
    (hf : LocallyLipschitzOn U f) (d : V n),
    UpperSemicontinuous (fun x : U => clarkeDerivative U hU f hf x x.property d)

def regularType : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
    (hf : LocallyLipschitzOn U f) (x : V n) (hx : x ∈ U),
    regularSubdiff U hU (fun y => (f y : EReal)) x ⊆ clarkeSubdiff U hU f hf x hx

def limitingType : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
    (hf : LocallyLipschitzOn U f) (x : V n) (hx : x ∈ U),
    limitingSubdiff U hU (fun y => (f y : EReal)) x ⊆ clarkeSubdiff U hU f hf x hx

end FourVolumeAnalysis.AN17.LimitingClarke
