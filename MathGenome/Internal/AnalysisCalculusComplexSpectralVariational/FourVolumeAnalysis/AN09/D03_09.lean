import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.EulerWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.EulerGraph
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.BochnerPath
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_09
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Filter Topology MeasureTheory Set
open Specs.FourVolumeAnalysis.AN09 (StrongSolution)
namespace FourVolumeAnalysis.AN09
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {B : Set (H × H)} {x : H} {b : ℝ}

omit [CompleteSpace H] in
theorem strongSolution_unique (hm : MonotoneRelation B) (hb : 0 ≤ b)
    {u v : ℝ → H} (hu : StrongSolution B x b u) (hv : StrongSolution B x b v) :
    EqOn u v (Icc 0 b) := by
  obtain ⟨u0,cu,d,_,_,du⟩ := hu
  obtain ⟨v0,cv,e,_,_,dv⟩ := hv
  let F := fun t => ‖u t - v t‖ ^ 2
  have ac : AbsolutelyContinuousOnInterval F 0 b := by
    have h := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (cu.sub cv)
    simpa only [F, pow_two, Function.comp_def, Pi.sub_apply, Pi.mul_def] using h.mul h
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 b), deriv F t ≤ 0 := by
    filter_upwards [du,dv] with t ht hs
    have h := hm (show (u t,-d t) ∈ B from ht.2.2) (show (v t,-e t) ∈ B from hs.2.2)
    rw [← neg_sub', inner_neg_left] at h
    have h' : deriv F t = 2 * inner ℝ (u t - v t) (d t - e t) :=
      (ht.1.sub hs.1).norm_sq.deriv
    rw [h', real_inner_comm]
    linarith
  intro t ht
  have sub : uIcc 0 t ⊆ uIcc 0 b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hb]
    exact Icc_subset_Icc_right ht.2
  have h : F t - F 0 ≤ 0 := by
    rw [← (ac.mono sub).integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.1]
    apply integral_nonpos_of_ae
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right ht.2)) le_rfl) hd
  have hz : F 0 = 0 := by simp [F,u0,v0]
  rw [hz, sub_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm h (sq_nonneg _))))

private theorem of_primitive (hb : 0 ≤ b) {u d : ℝ → H}
    (hd : MemLp d 2 (volume.restrict (Icc 0 b)))
    (hu : ∀ t ∈ Icc 0 b, u t = x + ∫ s in (0:ℝ)..t, d s)
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 b), (u t,-d t) ∈ B) :
    StrongSolution B x b u := by
  have hd' : MemLp d 2 (volume.restrict (uIcc 0 b)) := by
    rwa [uIcc_of_le hb]
  obtain ⟨ac,der⟩ := bochnerPath hd'
  rw [uIcc_of_le hb] at der
  refine ⟨by simpa using hu 0 ⟨le_rfl,hb⟩, ?_, d, hd.integrable (by norm_num), hu, ?_⟩
  · have c : AbsolutelyContinuousOnInterval (fun _ : ℝ => x) 0 b :=
      (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval
    apply (c.add ac).congr
    rw [uIcc_of_le hb]
    exact fun t ht => (hu t ht).symm
  · have hi : ∀ᵐ t ∂volume.restrict (Icc 0 b), t ∈ Ioo 0 b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hi,der,hg] with t ht h g
    refine ⟨(h.const_add x).congr_of_eventuallyEq ?_, ⟨-d t,g⟩, g⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hu s (Ioo_subset_Icc_self hs)

private theorem orbit_strong (hm : MaximalMonotone B) (hx : x ∈ graphDomain B)
    (hb : 0 < b) (f : ℝ → H)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ q k, EulerPartition q k b → eulerMesh q k < δ → ∀ t ∈ Icc (0:ℝ) b,
        ‖eulerStep B x q k t - f t‖ < ε) :
    StrongSolution B x b f := by
  obtain ⟨a,ha⟩ := hx
  choose p N hp using fun n : ℕ =>
    exists_fine_partition hb.le (show 0 < 1/((n:ℝ)+1) by positivity)
  have small : Tendsto (fun n => eulerMesh (p n) (N n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => eulerMesh_nonneg _ _) (fun n => (hp n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u,z,v,U,Z,V,_,hu,_,_,hg,hU,hZ,hV,hlim,φ,w,hφ,hw,hint⟩ :=
    euler_weak hm (show (x,a) ∈ B from ha) hb p N (fun n => (hp n).1) small
  have eq : EqOn f u (Icc 0 b) := by
    intro t ht
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    apply le_of_forall_pos_lt_add
    intro ε he
    obtain ⟨δ,hδ,H₁⟩ := hf (ε/2) (half_pos he)
    obtain ⟨η,hη,H₂⟩ := hu (ε/2) (half_pos he)
    obtain ⟨q,k,hq,hk⟩ := exists_fine_partition hb.le (lt_min hδ hη)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hk
    have e₁ := H₁ q k hq h₁ t ht
    have e₂ := H₂ q k hq h₂ t ht
    rw [← dist_eq_norm,dist_comm] at e₁
    rw [← dist_eq_norm] at e₂
    linarith [dist_triangle (f t) (eulerStep B x q k t) (u t)]
  let μ := volume.restrict (Ioc (0:ℝ) b)
  have ae : ∀ᵐ t ∂μ, t ∈ Ioc 0 b := ae_restrict_mem measurableSet_Ioc
  have graph : ∀ᵐ t ∂μ, (U t,w t) ∈ B := by
    refine eulerGraph hm (Z ∘ φ) (V ∘ φ) U w ?_ (hlim.comp hφ.tendsto_atTop) ?_
    · intro n
      filter_upwards [ae,hZ (φ n),hV (φ n)] with t ht hz hv
      simp only [Function.comp_apply,hz,hv]
      exact (hg _ _ (Ioc_subset_Icc_self ht)).1
    · intro y
      simpa only [Function.comp_apply,real_inner_comm y] using hw y
  apply of_primitive hb.le (d := fun t => -w t)
  · rw [← restrict_Ioc_eq_restrict_Icc]
    exact (Lp.memLp w).neg
  · intro t ht
    rw [eq ht,hint t ht, intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht.1,
      sub_eq_add_neg]
  · rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae,graph,hU] with t ht g h
    rwa [neg_neg,eq (Ioc_subset_Icc_self ht),← h]

theorem strongSolutions :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : Set (H × H)}, MaximalMonotone B →
  ∃ S : ℝ → H → H,
    (∀ x ∈ closure (graphDomain B), ∀ t ≥ 0,
      Tendsto (fun n : ℕ => (resolvent B (t/n))^[n] x) atTop (𝓝 (S t x))) ∧
    ∀ x ∈ graphDomain B, ∀ b ≥ 0,
      StrongSolution B x b (fun t => S t x) ∧
      ∀ u, StrongSolution B x b u → EqOn u (fun t => S t x) (Icc 0 b) := by
  intro H _ _ _ B hm
  obtain ⟨S,h0,_,_,_,_,_,paths,_,lim,_,_⟩ :=
    crandall_liggett (maximalMonotone_iff_mAccretive.mp hm)
  refine ⟨S,lim,?_⟩
  intro x hx b hb
  have hc := subset_closure hx
  suffices hs : StrongSolution B x b (fun t => S t x) from
    ⟨hs,fun _ hu => strongSolution_unique hm.1 hb hu hs⟩
  rcases hb.eq_or_lt with h | h
  · subst b
    refine ⟨h0 x hc,.rfl,fun _ => 0,integrableOn_zero,?_,?_⟩
    · simp [h0 x hc]
    · simp
  · apply orbit_strong hm hx h
    intro ε he
    obtain ⟨δ,hd,hp⟩ := paths x hc b hb ε he
    exact ⟨δ,hd,fun q k hq hk t ht => (hp q k hq hk t ht).1⟩

end FourVolumeAnalysis.AN09
