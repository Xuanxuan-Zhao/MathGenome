import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GraphRoot
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GraphInverse
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_05
import Mathlib.Analysis.Normed.Operator.Extend

open ExpandedFA.Unbounded ContinuousLinearMap
namespace FourVolumeAnalysis.AN09

private theorem denseAdjointOfInjective
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (j : E →L[ℂ] F) (hi : Function.Injective j) : DenseRange (adjoint j) := by
  have hk : j.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  change Dense ((adjoint j).range : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← j.orthogonal_ker, hk]
  simp

private theorem graphIsometry
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : E →L[ℂ] H) (hi : Function.Injective j)
    (Q : H →L[ℂ] H) (hs : adjoint Q = Q)
    (hq : Function.Injective Q) (sq : ∀ x, Q (Q x) = j (adjoint j x)) :
    ∃ U : H ≃ₗᵢ[ℂ] E, (∀ x, U (Q x) = adjoint j x) ∧ ∀ x, j (U x) = Q x := by
  have dq : DenseRange Q := hs ▸ denseAdjointOfInjective Q hq
  have dj := denseAdjointOfInjective j hi
  let f := LinearEquiv.refl ℂ H
  have hn (x : H) : ‖(adjoint j).toLinearMap (f x)‖ = ‖Q.toLinearMap x‖ := by
    change ‖adjoint j x‖ = ‖Q x‖
    have eq := Q.adjoint_inner_left (Q x) x
    rw [hs, sq] at eq
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, adjoint_inner_left, eq]
  let U := f.extendOfIsometry Q.toLinearMap (adjoint j).toLinearMap dq dj hn
  have hu (x : H) : U (Q x) = adjoint j x :=
    f.extendOfIsometry_eq Q.toLinearMap (adjoint j).toLinearMap dq dj hn x
  refine ⟨U, hu, ?_⟩
  have eq : j ∘ U = ⇑Q := by
    apply dq.equalizer (j.continuous.comp U.continuous) Q.continuous
    funext x
    exact (congrArg j (hu x)).trans (sq x).symm
  exact congrFun eq

theorem graphRoot : GraphSpec.graphRoot := by
  intro H _ _ _ N hd hc
  obtain ⟨c, j, hj, _, _, _, hr, hi, hb, right, left⟩ := graphInverse N hd hc
  let R := j.comp (adjoint j)
  let Q := CFC.sqrt R
  obtain ⟨hp, hs, _⟩ := positiveSquareRoot R hr
  have sq (x : H) : Q (Q x) = R x := by
    rw [pow_two] at hs
    exact DFunLike.congr_fun hs x
  have hq : Function.Injective Q := by
    intro x y h
    apply hi
    exact (sq x).symm.trans ((congrArg Q h).trans (sq y))
  have points := (graphTests N).1.2
  have ji : Function.Injective j := by
    intro u v huv
    obtain ⟨a, rfl⟩ := points u
    obtain ⟨b, rfl⟩ := points v
    rw [hj, hj] at huv
    exact congrArg (graphPoint N) (Subtype.ext huv)
  obtain ⟨U, hu, hjU⟩ := graphIsometry j ji Q hp.isSelfAdjoint.adjoint_eq hq sq
  have fst (x : H) : (U x).val.fst = Q x := (hj _).symm.trans (hjU x)
  let B : H →L[ℂ] H := (WithLp.sndL 2 ℂ H H).comp
    ((graphL2 N).subtypeL.comp U.toLinearIsometry.toContinuousLinearMap)
  have action (x : H) : ∃ h : Q x ∈ N.domain, B x = N ⟨Q x, h⟩ := by
    change ∃ h : Q x ∈ N.domain, (U x).val.snd = N ⟨Q x, h⟩
    rw [← fst x]
    obtain ⟨a, ha⟩ := points (U x)
    rw [← ha]
    exact ⟨a.property, rfl⟩
  refine ⟨c, j, hj, hr, hi, hb, right, left, hp, hs, ⟨U, hu, hjU⟩, ?_,
    B, action, ?_, ?_⟩
  · change Set.range Q = (N.domain : Set H)
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (action x).choose
    · intro hy
      obtain ⟨x, hx⟩ := U.surjective (graphPoint N ⟨y, hy⟩)
      exact ⟨x, (fst x).symm.trans (by rw [hx]; rfl)⟩
  · apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (WithLp.norm_snd_le H (U x).val).trans (U.norm_map x).le
  · ext x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ y (adjoint B (B x)) = inner ℂ y (x - R x)
    rw [adjoint_inner_right, inner_sub_right]
    have e := U.inner_map_map y x
    change inner ℂ (U y).val.fst (U x).val.fst + inner ℂ (B y) (B x) =
      inner ℂ y x at e
    have eq := Q.adjoint_inner_left (Q x) y
    rw [hp.isSelfAdjoint.adjoint_eq, sq] at eq
    rw [fst, fst, eq] at e
    exact eq_sub_of_add_eq' e

end FourVolumeAnalysis.AN09
