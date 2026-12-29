import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_05
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

open Set Filter Metric
open scoped Topology
namespace FourVolumes.EQ02.C01_05

theorem derivativeBound : C01_05Spec.derivativeBound := by
  intro E _ _ _ P _ U f ho _ D hc hd z hz
  let L := ‖D z‖ + 1
  have hL : ‖D z‖ < L := lt_add_one _
  have hn : {w | ‖D w‖ < L} ∈ 𝓝 z :=
    (hc.continuousAt (ho.mem_nhds hz)).norm (gt_mem_nhds hL)
  obtain ⟨S,hS,V,hV,hSV⟩ := mem_nhds_prod_iff.mp (inter_mem (ho.mem_nhds hz) hn)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB
  have box : (A ×ˢ ball z.1.2 r) ×ˢ V ⊆ U ∩ {w | ‖D w‖ < L} :=
    fun _ hw => hSV ⟨hAB ⟨hw.1.1, hrB hw.1.2⟩, hw.2⟩
  refine ⟨mem_univ _, A, mem_nhdsWithin_of_mem_nhds hA, _, ball_mem_nhds _ hr,
    V,hV,subset_univ _,box.trans inter_subset_left,L,(norm_nonneg _).trans hL.le,?_⟩
  intro t ht x hx y hy p hp
  have aux (a) (ha : a ∈ ball z.1.2 r) := box (a := ((t,a),p)) ⟨⟨ht,ha⟩,hp⟩
  exact (convex_ball z.1.2 r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun a => f t a p) (f' := fun a => D ((t,a),p))
    (fun a ha => (hd _ (aux a ha).1).hasFDerivWithinAt)
    (fun a ha => le_of_lt (aux a ha).2) hy hx

theorem solutionRegularity : C01_05Spec.solutionRegularity := by
  intro E _ _ _ P _ _ U f k _ hf p I x sol
  obtain ⟨⟨hc,hn⟩, hg, _, hc', hd⟩ := sol
  have cv := convex_iff_ordConnected.mpr hc
  have hu := uniqueDiffOn_convex cv (cv.nontrivial_iff_nonempty_interior.mp hn)
  have dx : DifferentiableOn ℝ x I := fun t ht => (hd t ht).differentiableWithinAt
  have eq : ∀ t ∈ I, derivWithin x I t = f t (x t) p :=
    fun t ht => (hd t ht).derivWithin (hu t ht)
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.cast_one, contDiffOn_one_iff_derivWithin hu]
    exact ⟨dx, hc'.congr eq⟩
  | succ k ih =>
    have hx := ih (hf.of_le (Nat.cast_le.mpr (Nat.le_succ k)))
    have graph : ContDiffOn ℝ (↑(k+1 : ℕ)) (fun t => ((t,x t),p)) I :=
      (contDiffOn_id.prodMk hx).prodMk contDiffOn_const
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨dx, fun h => False.elim (by simp at h), ?_⟩
    exact (hf.comp graph (fun t ht => hg t ht)).congr eq

theorem compactBound : C01_05Spec.compactBound := by
  intro E _ _ _ P _ U f ho hc hl K hKU hk
  let X := (ℝ × E) × P
  let F : X → E := fun z => f z.1.1 z.1.2 z.2
  let Q : Set (X × X) → Prop := fun S =>
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t x y p, (((t,x),p),((t,y),p)) ∈ S →
      ‖f t x p - f t y p‖ ≤ L * ‖x - y‖
  suffices h : Q (K ×ˢ K) by
    obtain ⟨L,hL,h⟩ := h
    exact ⟨L,hL,fun t x y p ha hb => h t x y p ⟨ha,hb⟩⟩
  refine (hk.prod hk).induction_on (p := Q) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,fun _ _ _ _ h => False.elim h⟩
  · rintro S T hST ⟨L,hL,h⟩
    exact ⟨L,hL,fun t x y p ha => h t x y p (hST ha)⟩
  · rintro S T ⟨L,hL,h⟩ ⟨M,_,g⟩
    refine ⟨max L M,hL.trans (le_max_left _ _),?_⟩
    rintro t x y p (ha|hb)
    · exact (h t x y p ha).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (g t x y p hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  by_cases he : a.1.2 = b.1.2
  · obtain ⟨_,A,hA,B,hB,V,hV,_,_,L,hL,h⟩ := hl a (hKU ha)
    rw [nhdsWithin_univ] at hA
    have hB' : B ∈ 𝓝 b.1.2 := he ▸ hB
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds
      (prod_mem_nhds (prod_mem_nhds hA hB) hV)
      (prod_mem_nhds (prod_mem_nhds univ_mem hB') univ_mem)),L,hL,?_⟩
    intro t x y p hw
    exact h t hw.1.1.1 x hw.1.1.2 y hw.2.1.2 p hw.1.2
  · let L := ‖F a - F b‖ / ‖a.1.2 - b.1.2‖ + 1
    have hp := norm_sub_pos_iff.mpr he
    have hlt : ‖F a - F b‖ < L * ‖a.1.2 - b.1.2‖ :=
      (div_lt_iff₀ hp).mp (lt_add_one _)
    have fa : ContinuousAt F a := hc.continuousAt (ho.mem_nhds (hKU ha))
    have fb : ContinuousAt F b := hc.continuousAt (ho.mem_nhds (hKU hb))
    have h₁ : ContinuousAt (fun w : X × X => ‖F w.1 - F w.2‖) (a,b) :=
      ((fa.comp (x := (a,b)) continuousAt_fst).sub (fb.comp (x := (a,b)) continuousAt_snd)).norm
    have h₂ : ContinuousAt (fun w : X × X => L * ‖w.1.1.2 - w.2.1.2‖) (a,b) := by
      unfold X
      fun_prop
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h₁.eventually_lt h₂ hlt), L,
      add_nonneg (div_nonneg (norm_nonneg _) hp.le) zero_le_one, ?_⟩
    exact fun _ _ _ _ hw => le_of_lt hw

end FourVolumes.EQ02.C01_05
