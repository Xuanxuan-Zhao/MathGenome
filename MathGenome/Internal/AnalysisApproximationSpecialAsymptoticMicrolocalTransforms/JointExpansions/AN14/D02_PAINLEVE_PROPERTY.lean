import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_PAINLEVE_PROPERTY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PolygonContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.MeromorphicMonodromy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_EQUATIONS
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.CoveringMap
import Batteries.Tactic.OpenPrivate

open Set Filter Topology P202Specs.Topology
namespace JointExpansions.AN14.Painleve
open private Mono.construct from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.MeromorphicMonodromy

private lemma regularPolygon {q : Equation} {p : Parameters} {a : ℂ} {f : ℂ → ℂ}
    (hf : RegularAt q p a f) : PolygonContinuation (base q) a f := by
  rintro d γ ⟨hc, hm, rfl, _⟩ ⟨S, hS⟩
  apply polygonContinuation q p γ f hf hc hm
  intro b hb
  let T := (insert 0 S : Finset ℝ).filter (· < b)
  have h0 : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hb.1⟩
  let c := T.max' ⟨0, h0⟩
  have hcb : c < b := (Finset.mem_filter.mp (T.max'_mem ⟨0, h0⟩)).2
  have hc0 : 0 ≤ c := Finset.le_max' _ _ h0
  have gap : ∀ z ∈ S, z ∉ Ioo c b := by
    intro z hz hz'
    have hzT : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hz'.2⟩
    exact hz'.1.not_ge (Finset.le_max' _ _ hzT)
  obtain ⟨A, B, h⟩ := hS c b hc0 hcb hb.2 gap
  refine ⟨c, ⟨hc0, hcb⟩, B, fun t ht => ?_⟩
  rw [h t ht, h c (left_mem_Icc.mpr hcb.le), sub_smul]
  abel

private lemma openBase (q : Equation) : IsOpen (base q) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => Polygon.baseNear hx

theorem painlevePlane : Spec.painlevePlane := by
  intro q hq p a f hf
  have he : base q = univ := by rcases hq with rfl | rfl | rfl <;> rfl
  exact Mono.construct (a := a) (z := id) (openBase q)
    (Homeomorph.refl ℂ).isLocalHomeomorph (by simp [he]) f
    hf.1.meromorphicAt (regularPolygon hf)

theorem painleveExp : Spec.painleveExp := by
  refine ⟨⟨inferInstance, Complex.isCoveringMap_exp, ?_⟩, ?_⟩
  · intro x
    exact ⟨Complex.log x, Subtype.ext (Complex.exp_log x.property)⟩
  intro q hq p b f hf
  have he : base q = {x | x ≠ 0} := by rcases hq with rfl | rfl <;> rfl
  have ho := openBase q
  have hp := regularPolygon hf
  rw [he] at ho hp
  exact meromorphicMonodromy ho _ Complex.isCoveringMap_exp b f hf.1.meromorphicAt hp

theorem painleveVI : Spec.painleveVI := by
  intro b
  have hc : IsConnected (base .VI) := by
    have h : base .VI = ({0, 1} : Set ℂ)ᶜ := by ext x; simp [base]
    rw [h]
    exact ((Set.finite_singleton (1 : ℂ)).insert 0).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨hcov, hs⟩ := planeUniversalCover (openBase .VI) hc b
  refine ⟨hcov, hs, ?_⟩
  intro a p f hf
  exact meromorphicMonodromy (openBase .VI) _ hcov.1 a f hf.1.meromorphicAt (regularPolygon hf)

end JointExpansions.AN14.Painleve
