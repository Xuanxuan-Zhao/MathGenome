import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U203.Classes
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U203.Endpoint

/-! R057-D11-203, including the L¹ specialization of unit 204. -/
open MeasureTheory Specs.D11.Ch03.LebesgueMeasures
open Specs.D11.Ch10.QuotientConstruction
open scoped ENNReal

namespace Specs.NotesR057.D11.U203
open Classes

def classLaws : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
    letI := lebesgueSpace_value d
    let C := classConvolution_value d 𝕜 p
    ∀ (k l : Lp 𝕜 1 (lebesgue_value d)) (f g : Lp 𝕜 p (lebesgue_value d)),
      C (k+l) f = C k f + C l f ∧
      C k (f+g) = C k f + C k g ∧
      (∀ c : 𝕜, C (c • k) f = c • C k f) ∧
      (∀ c : 𝕜, C k (c • f) = c • C k f)

def projectLaws : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
    letI := lebesgueSpace_value d
    let C := projectConvolution_value d 𝕜 p
    ∀ (k l : QuotientLp (𝕜 := 𝕜) (lebesgue_value d) 1)
      (f g : QuotientLp (𝕜 := 𝕜) (lebesgue_value d) p),
      C (k+l) f = C k f + C l f ∧
      C k (f+g) = C k f + C k g ∧
      (∀ c : 𝕜, C (c • k) f = c • C k f) ∧
      (∀ c : 𝕜, C k (c • f) = c • C k f)

def oneLaws : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
    letI := lebesgueSpace_value d
    let C := classConvolution_value d 𝕜 1
    ∀ k f g : Lp 𝕜 1 (lebesgue_value d),
      C k f = C f k ∧ C (C k f) g = C k (C f g)

def convolutionBound : Prop :=
  classLaws ∧ Classes.representatives ∧ Classes.norm_le ∧ endpoint ∧
  Classes.eq_l1 ∧ oneLaws ∧ projectLaws ∧ Classes.project_apply ∧
  Classes.project_representatives ∧ Classes.project_norm_le

end Specs.NotesR057.D11.U203
