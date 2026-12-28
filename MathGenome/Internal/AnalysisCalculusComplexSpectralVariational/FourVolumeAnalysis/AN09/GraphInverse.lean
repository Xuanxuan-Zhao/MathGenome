import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GraphInverse
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_04

open ExpandedFA.Unbounded ContinuousLinearMap
namespace FourVolumeAnalysis.AN09

theorem graphInverse : GraphSpec.graphInverse := by
  intro H _ _ _ N hd hc
  have tests := graphTests N
  let c : CompleteSpace (graphL2 N) := tests.2.2.2.2.2.1.mp hc
  let j : graphL2 N →L[ℂ] H :=
    (WithLp.fstL 2 ℂ H H).comp (graphL2 N).subtypeL
  have dense : DenseRange j := by
    apply hd.mono
    intro x hx
    exact ⟨graphPoint N ⟨x, hx⟩, rfl⟩
  have bound : ‖j‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact WithLp.norm_fst_le H v.val
  have identity (x : H) (v : N.domain) :
      inner ℂ (adjoint j x).val.fst (v : H) +
      inner ℂ (adjoint j x).val.snd (N v) = inner ℂ x (v : H) :=
    j.adjoint_inner_left (graphPoint N v) x
  let R := j.comp (adjoint j)
  let P := OperatorDomainsSpec.productValue N.adjoint N
  have right (x : H) : ∃ h : R x ∈ P.domain, R x + P ⟨R x, h⟩ = x := by
    obtain ⟨u, hu⟩ := tests.1.2 (adjoint j x)
    have hg : (N u, x - (u : H)) ∈ N.adjoint.graph := by
      apply (adjoint_graph_iff N hd _ _).mpr
      intro v
      rw [inner_sub_left]
      have eq := identity x v
      rw [← hu] at eq
      exact eq_sub_of_add_eq' eq
    obtain ⟨w, hw, he⟩ := N.adjoint.mem_graph_iff.mp hg
    change (w : H) = N u at hw
    have hm : N u ∈ N.adjoint.domain := hw ▸ w.property
    have hr : R x = (u : H) := congrArg j hu.symm
    rw [hr]
    refine ⟨⟨u.property, hm⟩, ?_⟩
    change (u : H) + N.adjoint ⟨N u, hm⟩ = x
    rw [show (⟨N u, hm⟩ : N.adjoint.domain) = w from Subtype.ext hw.symm]
    exact add_eq_of_eq_sub' he
  refine ⟨c, j, fun _ => rfl, dense, bound, identity, isPositive_self_comp_adjoint j,
    ?_, ?_, right, ?_⟩
  · intro x y h
    obtain ⟨hx, ex⟩ := right x
    obtain ⟨hy, ey⟩ := right y
    exact ex.symm.trans ((congrArg (fun z : P.domain => (z : H) + P z)
      (show (⟨R x, hx⟩ : P.domain) = ⟨R y, hy⟩ from Subtype.ext h)).trans ey)
  · apply (opNorm_comp_le j (adjoint j)).trans
    rw [LinearIsometryEquiv.norm_map]
    calc
      ‖j‖ * ‖j‖ ≤ ‖j‖ * 1 := mul_le_mul_of_nonneg_left bound (norm_nonneg j)
      _ ≤ 1 := by simpa using bound
  · intro y
    let u : N.domain := ⟨y.val, y.property.choose⟩
    let w : N.adjoint.domain := ⟨N u, y.property.choose_spec⟩
    have eq : adjoint j ((y : H) + P y) = graphPoint N u := by
      apply ext_inner_right ℂ
      intro z
      obtain ⟨v, rfl⟩ := tests.1.2 z
      rw [adjoint_inner_left, inner_add_left]
      change inner ℂ (u : H) (v : H) + inner ℂ (N.adjoint w) (v : H) =
        inner ℂ (u : H) (v : H) + inner ℂ (N u) (N v)
      exact congrArg (_ + ·) ((adjoint_graph_iff N hd _ _).mp (N.adjoint.mem_graph w) v).symm
    exact congrArg j eq

end FourVolumeAnalysis.AN09
