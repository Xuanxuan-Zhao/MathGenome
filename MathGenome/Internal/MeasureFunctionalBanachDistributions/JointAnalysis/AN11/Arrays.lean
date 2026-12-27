import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Arrays
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Set
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Arrays
namespace JointAnalysis.AN11.Arrays

abbrev Components : ComponentsType := @ComponentsValue
abbrev bNorm : bNormType := @bNormValue
abbrev fNorm : fNormType := @fNormValue
abbrev bSpace : bSpaceType := @bSpaceValue
abbrev fSpace : fSpaceType := @fSpaceValue
abbrev Covers : CoversType := @CoversValue
abbrev endpointSpace : endpointSpaceType := @endpointSpaceValue
abbrev Filters : FiltersType := @FiltersValue
abbrev symbol : symbolType := @symbolValue
abbrev Admissible : AdmissibleType := @AdmissibleValue
abbrev synthesisTerm : synthesisTermType := @synthesisTermValue
abbrev HasSynthesis : HasSynthesisType := @HasSynthesisValue
abbrev synthesis : synthesisType := @synthesisValue

variable {d : ℕ}

/-- A complex cutoff subordinate to an open set with a prescribed compact bound. -/
private theorem makeCutoff {U K A : Set (Euclidean d)}
    (ho : IsOpen U) (hk : IsCompact K) (hu : U ⊆ K) (ha : IsClosed A) (h : A ⊆ U) :
    ∃ m : CompactSymbol d, tsupport m.toFun ⊆ K ∧ ∀ x ∈ A, m x = 1 := by
  obtain ⟨f, hf, _, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho ha h
  let g : Euclidean d → ℂ := fun x => f x
  have hg : tsupport g ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    apply hu
    rw [← hs]
    exact fun hz => hx (by simp [g, show f x = 0 from hz])
  refine ⟨⟨g, Complex.ofRealCLM.contDiff.comp hf,
    hk.of_isClosed_subset (isClosed_tsupport _) hg⟩, hg, ?_⟩
  intro x hx
  change (f x : ℂ) = 1
  rw [(he x).mp hx, Complex.ofReal_one]

theorem filtersExist : filtersExistType := by
  intro d r R a b hR hlow ha hi ho
  obtain ⟨l, hl, el⟩ := makeCutoff Metric.isOpen_ball (isCompact_closedBall 0 R)
    Metric.ball_subset_closedBall (isClosed_tsupport _) hlow
  let K : Set (Euclidean d) := {ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}
  let U : Set (Euclidean d) := {ξ | a < ‖ξ‖ ∧ ‖ξ‖ < b}
  have hk : IsCompact K := by
    apply (isCompact_closedBall (0 : Euclidean d) b).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro x hx
      simpa [Metric.mem_closedBall] using hx.2
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsub : tsupport r.annular.toFun ⊆ U := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := r.annular.support_subset hx
    exact ⟨hi.trans_le h₁, h₂.trans_lt ho⟩
  obtain ⟨m, hm, em⟩ := makeCutoff hu hk (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
    (isClosed_tsupport _) hsub
  let ann : AnnularSymbol d := ⟨m, a, b, ha,
    (hi.le.trans r.annular.innerRadius_le_outerRadius).trans ho.le, hm⟩
  refine ⟨(l, ann), hR, hlow, ha, hi, ho, hl, hm, ?_⟩
  rintro (_|k) ξ hx
  · exact el ξ hx
  let D : Euclidean d → Euclidean d := fun x => (2 : ℝ) ^ (-((k : ℤ) + 1)) • x
  have hD : Continuous D := continuous_id.const_smul ((2 : ℝ) ^ (-((k : ℤ) + 1)))
  have hs : tsupport (r.symbol (k+1)).toFun ⊆ D ⁻¹' tsupport r.annular.toFun :=
    closure_minimal (fun _ hy => subset_closure hy)
      ((isClosed_tsupport r.annular.toFun).preimage hD)
  exact em (D ξ) (hs hx)

end JointAnalysis.AN11.Arrays
