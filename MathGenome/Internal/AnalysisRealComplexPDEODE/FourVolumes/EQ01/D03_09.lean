import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpectralHeat
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus Set MeasureTheory
open scoped NNReal
namespace FourVolumes.EQ01.D03_09
open DampedData
open private mode bounds W from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (C : Calculus (H := H))

private lemma comparison (f g : ℝ≥0 → ℝ) (hf : IsBoundedMeasurable f)
    (hg : Measurable g) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ s, |f s| ≤ K * |g s|) {x z : H}
    (hx : (x,z) ∈ (C.integral g).graph) :
    ‖C.bounded f x‖ ≤ K * ‖z‖ := by
  obtain ⟨w, hw, hz⟩ := (C.integral g).mem_graph_iff.mp hx
  change (w : H) = x at hw
  change C.integral g w = z at hz
  subst x z
  have eq : ‖C.bounded f w‖ ^ 2 = ∫ s, |f s| ^ 2 ∂C.measure w := by
    have a := C.norm_sq f hf.1
    rw [C.bounded_agrees f hf] at a
    exact a ⟨w, Submodule.mem_top⟩
  have hi : Integrable (fun s => |g s| ^ 2) (C.measure w) :=
    ⟨(hg.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr
        ((C.domain g hg w).mp w.property)⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [eq, mul_pow, C.norm_sq g hg w, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _)
  exact Filter.Eventually.of_forall fun s => by
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h s) 2

private lemma difference (f g : ℝ≥0 → ℝ) (hf : IsBoundedMeasurable f)
    (hg : IsBoundedMeasurable g) (x : H) :
    C.bounded f x - C.bounded g x = C.bounded (f - g) x := by
  have hn : IsBoundedMeasurable ((-1 : ℝ) • g) := by
    obtain ⟨a,M,b⟩ := hg
    simpa using (show IsBoundedMeasurable (-g) from
      ⟨a.neg,M,fun s => by simpa using b s⟩)
  rw [sub_eq_add_neg f, ← neg_one_smul ℝ g, C.bounded_add _ _ hf hn,
    C.bounded_smul _ _ hg]
  simp [sub_eq_add_neg]

private lemma small (z : ℝ) (hz : 0 ≤ z) : min z 1 ≤ Real.sqrt z := by
  apply (sq_le_sq₀ (le_min hz zero_le_one) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hz, sq]
  exact (mul_le_of_le_one_right (le_min hz zero_le_one) (min_le_right _ _)).trans
    (min_le_left _ _)

theorem dampedToHeat : Expected.dampedToHeat := by
  intro H _ _ _ A hA
  refine ⟨exists_realization A hA, fun C hC => ⟨?_,?_⟩⟩
  · intro z
    have hz : (z : H) ∈ (OperatorDomainsSpec.productValue (squareRoot C) (squareRoot C)).domain := by
      rw [hC.2.2.1]
      exact z.property
    exact ⟨ofDomain C ⟨z,hz.choose⟩,rfl⟩
  intro ε he x y
  obtain ⟨u,v,_,sol,uniq,formula,_⟩ := DampedLimit.limit C ε he x y
  refine ⟨u,v,sol,uniq,fun t => ?_⟩
  have hp := he.1
  have ht := t.property
  let f := fun s : ℝ≥0 => dampedF₀ (ε * s) (t/ε)
  let g := fun s : ℝ≥0 => Real.exp (-(t:ℝ) * s)
  have b (s : ℝ≥0) := dampedBounds (ε * s) (t/ε) (by positivity) (by positivity)
  have hf : IsBoundedMeasurable f :=
    ⟨by simpa [f,dampedF₀,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (mode ε t 0).measurable, 1, fun s => (b s).2.2.1⟩
  have hg : IsBoundedMeasurable g := by
    refine ⟨by unfold g; fun_prop,1,fun s => ?_⟩
    unfold g
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) s.property
  have d (s : ℝ≥0) : |(f - g) s| ≤ 16 * min (ε * s) 1 := by
    have e : -(ε * (s:ℝ)) * (t/ε) = -(t:ℝ) * s := by
      field_simp
    simpa only [Pi.sub_apply,F₀,f,g,e] using (b s).1
  have hd : IsBoundedMeasurable (f - g) :=
    ⟨hf.1.sub hg.1,16,fun s => (d s).trans (mul_le_of_le_one_right
      (by norm_num) (min_le_right _ _))⟩
  have hy : ‖ε • W C ε t y‖ ≤ ε * (16 * ‖y‖) := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left ((W C ε t).le_of_opNorm_le
      (bounds C hp ht 0 y y).2.1 y) hp.le
  have estimate (k : ℝ) (hk : ‖C.bounded (f - g) (inclusion C x)‖ ≤ 16 * k) :
      ‖inclusion C (u t) - PositiveOperators.Expected.heatValue A t (inclusion C x)‖ ≤
        16 * (k + ε * ‖y‖) := by
    rw [formula t ht, (SpectralHeat.realHeat A hA C hC.2.1).2.2.1 t, add_sub_right_comm]
    change ‖C.bounded f (inclusion C x) - C.bounded g (inclusion C x) + ε • W C ε t y‖ ≤ _
    rw [difference C f g hf hg]
    exact (norm_add_le _ _).trans ((add_le_add hk hy).trans_eq (by ring))
  constructor
  · apply estimate
    rw [← mul_assoc]
    apply comparison C _ root hd measurable_subtype_coe.sqrt (by positivity) _ x.property
    intro s
    refine (d s).trans ?_
    rw [mul_assoc, root, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul hp.le]
    exact mul_le_mul_of_nonneg_left (small _ (by positivity)) (by norm_num)
  · intro z hz
    apply estimate
    rw [← mul_assoc, hz]
    have hgraph : ((z : H), A z) ∈ (C.integral coordinate).graph := by
      rw [hC.2.1]
      exact A.mem_graph z
    apply comparison C _ coordinate hd measurable_subtype_coe (by positivity) _ hgraph
    intro s
    rw [mul_assoc, coordinate, abs_of_nonneg (show 0 ≤ (s : ℝ) from s.property)]
    exact (d s).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

end FourVolumes.EQ01.D03_09
