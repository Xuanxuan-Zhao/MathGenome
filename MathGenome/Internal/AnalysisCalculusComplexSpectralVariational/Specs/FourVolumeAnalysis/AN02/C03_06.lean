import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_03
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C04.RegularLevel

noncomputable section
open Set Filter Topology
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank
open Specs.D04.C04.RegularLevel.Model

namespace Specs.FourVolumeAnalysis.AN02.RankExample

def G (p : E 3) : E 2 := !₂[p 0, p 0 * p 1]
def H (p : E 3) : E 2 := !₂[p 0, p 1 ^ 2]
def plane : Set (E 3) := {p | p 0 = 0}
def axis : Set (E 3) := {p | p 0 = 0 ∧ p 1 = 0}
def zeroSet (f : E 3 → E 2) := {p | f p = 0}
def tangent (M : Set (E 3)) (p : E 3) := {v | CurveVelocity M p v}
def kernel (f : E 3 → E 2) (p : E 3) := {v | fderiv ℝ f p v = 0}
def rankAt (f : E 3 → E 2) (p : E 3) :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ f p).toLinearMap)

def obstruction (f : E 3 → E 2) (p : E 3) : Prop :=
  rankAt f p = 1 ∧ kernel f p = plane ∧
  (∀ s ∈ 𝓝 p, ∃ q ∈ s, rankAt f q = 2) ∧
  ∀ (r : ℕ∞ω), 1 ≤ r → ¬ RankNormalForm r univ f p 1

def exampleType : Prop :=
  zeroSet G = plane ∧ zeroSet H = axis ∧
  (∀ p ∈ zeroSet G, obstruction G p ∧ tangent (zeroSet G) p = kernel G p) ∧
  (∀ p ∈ zeroSet H, obstruction H p ∧ tangent (zeroSet H) p = axis ∧
    tangent (zeroSet H) p ⊂ kernel H p)

end Specs.FourVolumeAnalysis.AN02.RankExample
