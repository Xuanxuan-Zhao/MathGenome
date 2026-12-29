import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DualGeneration
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.OperatorForm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Evolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.LumerPhillips
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
namespace FourVolumes.EQ01.DualGeneration
open Forms Triple OperatorForm ExpandedFA ExpandedFA.Semigroups Filter Topology
universe u v

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem realize (a : Form ℝ V V) (ha : SymmetricCoercive a) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X)
      (b : V ≃ₗ[ℝ] X), ∀ x y, inner ℝ (b x) (b y) = a x y := by
  obtain ⟨hs, α, hp, hc⟩ := ha
  let c : InnerProductSpace.Core ℝ V := {
    inner := fun x y => a x y
    conj_inner_symm := fun x y => hs y x
    re_inner_nonneg := fun x => (mul_nonneg hp.le (sq_nonneg _)).trans (hc x)
    add_left := by intros; simp
    smul_left := by intros; simp
    definite := by
      intro x hx
      by_contra h
      exact (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr h))).not_ge ((hc x).trans_eq hx) }
  exact ⟨V, @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ c,
    InnerProductSpace.ofCore c.toCore, LinearEquiv.refl ℝ V, fun _ _ => rfl⟩


section Transport
variable {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (e : Y ≃L[ℝ] X) (T : C0Semigroup ℝ X)

private def transport : C0Semigroup ℝ Y where
  operators t := e.symm.toContinuousLinearMap.comp ((T.operators t).comp e.toContinuousLinearMap)
  at_zero := by ext; simp [T.at_zero]
  add_time := by intros; ext; simp [T.add_time]
  strong_zero := by
    intro x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      (e.symm.continuous.tendsto _).comp (T.strong_zero (e x))

private theorem transport_graph (x y : Y) :
    (x,y) ∈ (Evolution.Generator (transport e T)).graph ↔
    (e x,e y) ∈ (Evolution.Generator T).graph := by
  change (_,_) ∈ (C0SemigroupSpec.generatorValue _).graph ↔
    (_,_) ∈ (C0SemigroupSpec.generatorValue _).graph
  rw [mem_generator_graph_iff, mem_generator_graph_iff]
  simp only [C0SemigroupSpec.hasGeneratorLimitValue, C0SemigroupSpec.differenceQuotientValue,
    smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    transport, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  constructor
  · intro h
    simpa [Function.comp_def] using (e.continuous.tendsto _).comp h
  · intro h
    simpa [Function.comp_def] using (e.symm.continuous.tendsto _).comp h
end Transport

private theorem hilbertCopy (a : Form ℝ V V) (ha : SymmetricCoercive a) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X)
      (_ : CompleteSpace X) (b : V ≃L[ℝ] X), ∀ x y, inner ℝ (b x) (b y) = a x y := by
  obtain ⟨X, n, h, b, hb⟩ := realize a ha
  obtain ⟨α, hp, hc⟩ := ha.2
  have hs (x : V) : ‖b x‖ ^ 2 = a x x := (real_inner_self_eq_norm_sq _).symm.trans (hb x x)
  have hu (x : V) : ‖b x‖ ≤ √‖a‖ * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hs, mul_pow, Real.sq_sqrt (norm_nonneg a), sq, ← mul_assoc]
    exact (le_abs_self _).trans (a.le_opNorm₂ x x)
  have hl (y : X) : ‖b.symm y‖ ≤ (√α)⁻¹ * ‖y‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr hp), mul_comm]
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hp.le]
    exact (hc _).trans_eq (by rw [← hs, b.apply_symm_apply])
  let B : V ≃L[ℝ] X := {
    toLinearEquiv := b
    continuous_toFun := (b.toLinearMap.mkContinuous _ hu).continuous
    continuous_invFun := (b.symm.toLinearMap.mkContinuous _ hl).continuous }
  have he : IsUniformEmbedding B.toEquiv := B.isUniformEmbedding
  exact ⟨X, n, h, (completeSpace_congr he).mp inferInstance, B, hb⟩

open LumerPhillipsSpec

omit [CompleteSpace V] in
private theorem generateRange {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X]
    (P Q : V →ₗ[ℝ] X) (hi : Function.Injective P)
    (hd : ∀ x, (∀ v, inner ℝ (P v) x = 0) → x = 0)
    (hn : ∀ v, inner ℝ (P v) (Q v) ≤ 0)
    (hs : ∀ x, ∃ v, P v - Q v = x) :
    DenseRange P ∧ ∃ T : C0Semigroup ℝ X, Contractive T ∧
      ∀ x y, (x,y) ∈ (C0SemigroupSpec.generatorValue T).graph ↔
        ∃ v, P v = x ∧ Q v = y := by
  have dense : DenseRange P := by
    change Dense (P.range : Set X)
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro x hx
    exact hd x fun v => (Submodule.mem_orthogonal _ _).mp hx (P v)
      (P.range.le_topologicalClosure ⟨v, rfl⟩)
  let G := (P.prod Q).range
  let D := G.toLinearPMap
  have hg : D.graph = G := by
    apply Submodule.toLinearPMap_graph_eq
    rintro _ ⟨v, rfl⟩ h
    change P v = 0 at h
    change Q v = 0
    rw [hi (h.trans (map_zero P).symm), map_zero]
  have graph (x y : X) : (x,y) ∈ D.graph ↔ ∃ v, P v = x ∧ Q v = y := by
    rw [hg]
    simp [G, LinearMap.mem_range]
  have hD : Dense (D.domain : Set X) := by
    apply Dense.mono _ dense
    rintro _ ⟨v,rfl⟩
    exact D.mem_domain_iff.mpr ⟨Q v, (graph _ _).mpr ⟨v,rfl,rfl⟩⟩
  have diss : Dissipative D := by
    apply (LumerPhillips.hilbert_dissipative_iff D).mpr
    intro x
    obtain ⟨v,hv,hw⟩ := (graph _ _).mp (D.mem_graph x)
    rw [← hv, ← hw]
    exact hn v
  have full : FullRange D 1 := by
    intro x
    obtain ⟨v,hv⟩ := hs x
    obtain ⟨z,hz,hq⟩ := (D.mem_graph_iff).mp ((graph _ _).mpr ⟨v,rfl,rfl⟩)
    refine ⟨z, ?_⟩
    change (z : X) = P v at hz
    change D z = Q v at hq
    rw [LumerPhillips.shiftMap_apply, map_one, one_smul, hz, hq, hv]
  obtain ⟨T, ht, ht'⟩ := (LumerPhillips.characterization D hD).mpr
    ⟨diss, 1, one_pos, full⟩
  exact ⟨dense, T, ht', fun x y => ht.symm ▸ graph x y⟩

theorem generation : Spec.generation.{u,v} := by
  intro V _ _ _ H _ _ _ i a ha
  obtain ⟨α,hp,hc⟩ := ha.2
  have lm := C07_01.lax_milgram ℝ V a α hp hc
  have inj : Function.Injective a := by
    intro v w h
    obtain ⟨x,_,_,hu⟩ := lm (a w)
    exact (hu v h).trans (hu w rfl).symm
  have sur : Function.Surjective a := fun F =>
    let ⟨x,hx,_⟩ := lm F
    ⟨x,hx⟩
  let A := ContinuousLinearEquiv.ofBijective a (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have hA (v : V) : A v = a v := rfl
  obtain ⟨X,n,h,c,b,hb⟩ := hilbertCopy a ha
  let e := A.symm.trans b
  have starEq (F K : Antidual ℝ V) : inner ℝ (e F) (e K) = F (A.symm K) := by
    change inner ℝ (b (A.symm F)) (b (A.symm K)) = F (A.symm K)
    rw [hb, ← hA, A.apply_symm_apply]
  have diag (v : V) : J i v v = ‖i.val v‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hn (v : V) : inner ℝ (e (J i v)) (e (-a v)) ≤ 0 := by
    rw [starEq, ← hA, map_neg, A.symm_apply_apply, map_neg, diag]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hs : Function.Surjective (J i + a) := by
    intro F
    obtain ⟨v,hv,_⟩ := C07_01.lax_milgram ℝ V (J i + a) α hp (fun w => by
      change α * ‖w‖ ^ 2 ≤ J i w w + a w w
      rw [diag]
      exact (hc w).trans (le_add_of_nonneg_left (sq_nonneg _))) F
    exact ⟨v,hv⟩
  let P := e.toLinearEquiv.toLinearMap.comp (J i).toLinearMap
  let Q := e.toLinearEquiv.toLinearMap.comp (-a).toLinearMap
  have hi : Function.Injective P :=
    e.injective.comp ((pivot_injective i).comp i.property.1)
  have hd (x : X) (hx : ∀ v, inner ℝ (P v) x = 0) : x = 0 := by
    obtain ⟨F,rfl⟩ := e.surjective x
    let w := A.symm F
    have hw : ‖i.val w‖ ^ 2 = 0 := (diag w).symm.trans
      ((starEq (J i w) F).symm.trans (hx w))
    have hw0 : w = 0 := i.property.1 ((norm_eq_zero.mp (sq_eq_zero_iff.mp hw)).trans
      (map_zero i.val).symm)
    have hF : F = 0 := A.symm.injective (hw0.trans (map_zero A.symm).symm)
    rw [hF, map_zero]
  have hr (x : X) : ∃ v, P v - Q v = x := by
    obtain ⟨F,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := hs F
    refine ⟨v, ?_⟩
    change e (J i v) - e (-a v) = e (J i v + a v)
    rw [map_neg, sub_neg_eq_add, map_add]
  obtain ⟨dense,T,ht,hg⟩ := generateRange P Q hi hd hn hr
  have dj : DenseRange (J i) := by
    have hd' := e.symm.surjective.denseRange.comp dense e.symm.continuous
    have he : e.symm ∘ P = J i := funext fun v => e.symm_apply_apply (J i v)
    rwa [he] at hd'
  refine ⟨A,hA,X,n,h,c,e,starEq,dj,hn,hs,transport e T,?_,?_⟩
  · intro t F
    change ‖e (e.symm (T.operators t (e F)))‖ ≤ _
    rw [e.apply_symm_apply]
    exact ((T.operators t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (ht t))
  · intro F K
    rw [transport_graph, hg]
    change (∃ v, e (J i v) = e F ∧ e (-a v) = e K) ↔ _
    simp only [e.injective.eq_iff]

end FourVolumes.EQ01.DualGeneration
