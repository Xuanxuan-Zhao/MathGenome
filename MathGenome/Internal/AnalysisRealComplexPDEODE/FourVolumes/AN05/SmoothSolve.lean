import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SmoothSolve
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphSolve
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BoundaryAdjoint
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Weighted
import Mathlib.Analysis.InnerProductSpace.Positive
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D01_BASIC
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D01_GRAPH
noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ContDiff ComplexOrder ComplexConjugate
namespace FourVolumes.AN05.SmoothSolve
variable {n q : ℕ} {Ω : Opens (Cn n)} {φ : Cn n → ℝ} {z : Cn n}

lemma signedSquares (v : AntiFiber n (q+1)) :
    (∑ J : AntiIndex n q, ∑ j, ‖signedCoeff j J v‖ ^ 2) =
      ((q : ℝ) + 1) * ‖v‖ ^ 2 := by
  have hj (j : Fin n) := BoundaryAdjoint.sumErase (q := q) j
    (fun I => Complex.ofReal (‖v I‖ ^ 2))
    (fun J => Complex.ofReal (‖signedCoeff j J v‖ ^ 2))
    (by
      intro I J hi he
      have hn : j ∉ J.val := by simp [he]
      have e : insert j J.val = I.val := by rw [he, Finset.insert_erase hi]
      simp [signedCoeff, hn, show (⟨insert j J.val, by
        rw [e,I.property]⟩ : AntiIndex n (q+1)) = I from Subtype.ext e])
    (by intro J h; simp [signedCoeff,h])
  apply Complex.ofReal_injective
  rw [Finset.sum_comm, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, ← hj]
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro I _
  simp [I.property]

theorem lower : Expected.lower := by
  intro n q φ z hz v
  rw [Weighted.hessianPairing, ← signedSquares v, Complex.ofReal_sum]
  exact Finset.sum_le_sum fun J _ => hz (fun j => signedCoeff j J v)


section General
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma multiplication {α : Type} [MeasurableSpace α] {μ : Measure α}
    (A : α → E →L[ℂ] E) (hA : AEStronglyMeasurable A μ)
    (C : ℝ) (hb : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    ∃ T : Lp E 2 μ →L[ℂ] Lp E 2 μ, ∀ v, ⇑(T v) =ᵐ[μ] fun x => A x (v x) := by
  have bound (v : Lp E 2 μ) : ∀ᵐ x ∂μ, ‖A x (v x)‖ ≤ C * ‖v x‖ := by
    filter_upwards [hb] with x hx
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hm (v : Lp E 2 μ) : MemLp (fun x => A x (v x)) 2 μ :=
    (Lp.memLp v).of_le_mul
      ((show Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) from
        continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hA.prodMk (Lp.aestronglyMeasurable v))) (bound v)
  let F (v : Lp E 2 μ) := (hm v).toLp _
  have he (v : Lp E 2 μ) : ⇑(F v) =ᵐ[μ] fun x => A x (v x) := (hm v).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℂ] Lp E 2 μ := {
    toFun := F
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [he (u+v), he u, he v, Lp.coeFn_add u v,
        Lp.coeFn_add (F u) (F v)] with x a b c d e
      simp only [a,e,Pi.add_apply,b,c,d,map_add]
    map_smul' := by
      intro c u
      change F (c • u) = c • F u
      apply Lp.ext
      filter_upwards [he (c • u), he u, Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)]
        with x a b d e
      simp only [a,e,Pi.smul_apply,b,d,map_smul] }
  have hL (v : Lp E 2 μ) : ‖L v‖ ≤ C * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x ∂μ, ‖F v x‖ ≤ C * ‖v x‖
    filter_upwards [he v, bound v] with x a b
    exact a.symm ▸ b
  exact ⟨L.mkContinuous C hL, he⟩

lemma invertible (A : E →L[ℂ] E)
    (h : ∀ v, Complex.ofReal (‖v‖ ^ 2) ≤ inner ℂ v (A v)) : A.IsInvertible := by
  have hu : IsUnit A := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := 1) one_pos
    intro x
    rw [NNReal.coe_one, mul_one, norm_inner_symm]
    exact (Complex.le_def.mp (h x)).1.trans (Complex.re_le_norm _)
  obtain ⟨u,rfl⟩ := hu
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := ↑u⁻¹) u.mul_inv u.inv_mul

omit [CompleteSpace E] in
lemma positive (A : E →L[ℂ] E)
    (h : ∀ v, Complex.ofReal (‖v‖ ^ 2) ≤ inner ℂ v (A v)) : A.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex A).2
  intro x
  obtain ⟨hr,hi⟩ := Complex.le_def.mp (h x)
  rw [← inner_conj_symm]
  change (↑(conj (inner ℂ x (A x))).re : ℂ) = _ ∧ 0 ≤ (conj (inner ℂ x (A x))).re
  refine ⟨Complex.ext rfl ?_, (sq_nonneg ‖x‖).trans hr⟩
  simp only [Complex.ofReal_im, Complex.conj_im, ← hi, neg_zero]

omit [CompleteSpace E] in
lemma operatorCS (A : E →L[ℂ] E) (hp : A.IsPositive) (u v : E) :
    ‖inner ℂ (A u) v‖ ^ 2 ≤ (inner ℂ (A u) u).re * (inner ℂ v (A v)).re := by
  let c : PreInnerProductSpace.Core ℂ E := {
    inner := fun x y => inner ℂ (A x) y
    conj_inner_symm := by
      intro x y
      rw [inner_conj_symm, hp.inner_left_eq_inner_right]
    re_inner_nonneg := hp.re_inner_nonneg_left
    add_left := by intro x y z; rw [map_add, inner_add_left]
    smul_left := by intro x y r; rw [map_smul, inner_smul_left] }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ E _ _ _ c u v
  change ‖inner ℂ (A u) v‖ * ‖inner ℂ (A v) u‖ ≤
    (inner ℂ (A u) u).re * (inner ℂ (A v) v).re at h
  rw [hp.inner_left_eq_inner_right v u, norm_inner_symm v (A u),
    hp.inner_left_eq_inner_right v v] at h
  rw [sq]
  exact h
end General

lemma hessianContinuous (hp : ContDiffAt ℝ 2 φ z) (j k : Fin n) :
    ContinuousAt (partialZ j (partialZBar k (fun x => (φ x : ℂ)))) z := by
  let f := Complex.ofRealCLM ∘ φ
  have hf : ContDiffAt ℝ 2 f z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hp
  have e (v : Cn n) : ContDiffAt ℝ 1 (fun y => lineDeriv ℝ f y v) z := by
    apply ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := v))).congr_of_eventuallyEq
    filter_upwards [hf.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have h : ContDiffAt ℝ 1 (partialZBar k f) z := by
    unfold partialZBar partialX partialY
    simp only [div_eq_mul_inv]
    exact ((e _).add (contDiffAt_const.mul (e _))).mul contDiffAt_const
  have d (v : Cn n) : ContinuousAt (fun y => lineDeriv ℝ (partialZBar k f) y v) z := by
    apply ((h.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const (y := v))).congr
    filter_upwards [h.eventually (by simp)] with y hy
    exact (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv.symm
  exact ((d (Pi.single j 1)).sub (continuousAt_const.mul (d (Pi.single j Complex.I)))).div_const 2

lemma continuousB (q : ℕ) (hp : ContDiffAt ℝ 2 φ z) :
    ContinuousAt (hessianOperator q φ) z := by
  unfold hessianOperator
  exact tendsto_finsetSum _ fun J _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => (hessianContinuous hp j k).smul continuousAt_const

lemma pointwise (hz : HessianLower φ z) (v : AntiFiber n (q+1)) :
    Complex.ofReal (‖v‖ ^ 2) ≤ inner ℂ v (hessianOperator q φ z v) := by
  refine le_trans ?_ (lower hz v)
  refine Complex.le_def.mpr ⟨?_, rfl⟩
  exact le_mul_of_one_le_left (sq_nonneg _) (by simp)

local notation "W" => weightedMeasure Ω φ

lemma liftB (q : ℕ) (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z) :
    ∃ T : WeightedL2 Ω φ (q+1) →L[ℂ] WeightedL2 Ω φ (q+1),
      ∀ v, ⇑(T v) =ᵐ[W] fun x => hessianOperator q φ x (v x) := by
  have hc : ContinuousOn (hessianOperator q φ) (closure (Ω : Set (Cn n))) :=
    fun x hx => (continuousB q (hp x hx)).continuousWithinAt
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc
  apply multiplication _ _ C
  · exact (ae_restrict_mem Ω.isOpen.measurableSet).mono
      (fun x hx => hC x (subset_closure hx)) |>.filter_mono
        ((withDensity_absolutelyContinuous _ _).ae_le)
  · exact ((hc.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)

lemma aeOmega (Ω : Opens (Cn n)) (φ : Cn n → ℝ) :
    ∀ᵐ x ∂weightedMeasure Ω φ, x ∈ Ω :=
  (ae_restrict_mem Ω.isOpen.measurableSet).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

lemma energy_eq {T : WeightedL2 Ω φ (q+1) →L[ℂ] WeightedL2 Ω φ (q+1)}
    (ht : ∀ v, ⇑(T v) =ᵐ[W] fun x => hessianOperator q φ x (v x))
    (v : WeightedL2 Ω φ (q+1)) : energy v = (inner ℂ v (T v)).re := by
  rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner v (T v))]
  apply integral_congr_ae
  filter_upwards [ht v] with x hx
  rw [hx]
  rfl

lemma liftLower {T : WeightedL2 Ω φ (q+1) →L[ℂ] WeightedL2 Ω φ (q+1)}
    (ht : ∀ v, ⇑(T v) =ᵐ[W] fun x => hessianOperator q φ x (v x))
    (hh : ∀ x ∈ Ω, HessianLower φ x)
    (v : WeightedL2 Ω φ (q+1)) : Complex.ofReal (‖v‖ ^ 2) ≤ inner ℂ v (T v) := by
  have he : Complex.ofReal (‖v‖ ^ 2) = inner ℂ v v := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  rw [he, L2.inner_def, L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner v v) (L2.integrable_inner v (T v))
  filter_upwards [ht v, aeOmega Ω φ] with x hx h
  rw [hx, inner_self_eq_norm_sq_to_K]
  have hl := pointwise (hh x h) (v x)
  rw [Complex.ofReal_pow] at hl
  exact hl

lemma mixedResult (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    (hh : ∀ z ∈ Ω, HessianLower φ z)
    (f : WeightedL2 Ω φ (q+1)) :
    0 ≤ inverseEnergy f ∧ ∀ v : WeightedL2 Ω φ (q+1),
      ‖inner ℂ f v‖ ^ 2 ≤ inverseEnergy f * energy v := by
  obtain ⟨T,ht⟩ := liftB q hb hp
  have hi := invertible T (liftLower ht hh)
  have hpos := positive T (liftLower ht hh)
  let u := T.inverse f
  have hu : f = T u := hi.inverse_apply_eq.mp rfl
  have he : inverseEnergy f = (inner ℂ f u).re := by
    rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner f u)]
    apply integral_congr_ae
    filter_upwards [ht u, aeOmega Ω φ] with x hx h
    have hi' := invertible (hessianOperator q φ x) (pointwise (hh x h))
    have e : (hessianOperator q φ x).inverse (f x) = u x :=
      hi'.inverse_apply_eq.mpr (by rw [hu]; exact hx)
    rw [e]
    rfl
  rw [he,hu]
  exact ⟨hpos.re_inner_nonneg_left _, fun v => by
    rw [energy_eq ht]
    exact operatorCS T hpos u v⟩

theorem mixed : Expected.mixed := by
  intro n q Ω φ hb hp hh f
  exact (mixedResult hb hp hh f).2

open ExpandedFA.Unbounded

lemma solveOn (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    (hh : ∀ z ∈ Ω, HessianLower φ z)
    (graph : ∀ (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+2)),
      (v,a) ∈ (hilbertDelBarAdjoint Ω φ q).graph →
      (v,b) ∈ (maximalDelBar Ω φ (q+1)).graph →
      energy v ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2)
    (f : WeightedL2 Ω φ (q+1)) (hf : (f,0) ∈ maximalGraph Ω φ (q+1)) :
    ∃ u : WeightedL2 Ω φ q, (u,f) ∈ maximalGraph Ω φ q ∧ ‖u‖ ^ 2 ≤ inverseEnergy f := by
  have hc : ContinuousOn φ Ω := fun x hx =>
    (hp x (subset_closure hx)).continuousAt.continuousWithinAt
  obtain ⟨ht,hd,hcl,hran⟩ := Maximal.maximalProperties Ω φ hc q
  obtain ⟨hs,hsd,hscl,_⟩ := Maximal.maximalProperties Ω φ hc (q+1)
  let T := maximalDelBar Ω φ q
  let S := maximalDelBar Ω φ (q+1)
  have hsub : range T ≤ kernel S := by
    intro y hy
    obtain ⟨x,rfl⟩ := (mem_range_iff T y).mp hy
    exact hran x
  have hker : f ∈ kernel S := by
    rw [← hs] at hf
    obtain ⟨y,hy,hz⟩ := S.mem_graph_iff.mp hf
    exact LinearPMap.mem_ker_iff.2 ⟨y,hy.symm,hz⟩
  obtain ⟨hn,hm⟩ := mixedResult hb hp hh f
  have hbound (v : (hilbertAdjoint T).domain) (hv : (v : WeightedL2 Ω φ (q+1)) ∈ kernel S) :
      ‖inner ℂ f (v : WeightedL2 Ω φ (q+1))‖ ≤ Real.sqrt (inverseEnergy f) * ‖hilbertAdjoint T v‖ := by
    obtain ⟨hy,he⟩ := (mem_kernel_iff S _).mp hv
    have hg := graph v (hilbertAdjoint T v) 0
      ((hilbertAdjoint T).mem_graph v) (he ▸ S.mem_graph ⟨v,hy⟩)
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0),add_zero] at hg
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn]
    exact (hm v).trans (mul_le_mul_of_nonneg_left hg hn)
  obtain ⟨u,hu,hu'⟩ := graphSolve T S hd hcl hsd hscl hsub f hker _
    (Real.sqrt_nonneg _) hbound
  refine ⟨u, ?_, (Real.le_sqrt (norm_nonneg _) hn).mp hu'⟩
  rw [← ht, ← hu]
  exact T.mem_graph u

theorem solve_of_graph (graph : Expected.graphEstimate) : Expected.solve := by
  intro n q Ω r φ hq hb hr hl hp hh f hf
  exact solveOn hb hp hh (graph Ω r φ hq hb hr hl hp hh) f hf

open BoundaryAdjoint
open scoped Topology

lemma weightRegular (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z) :
    UpToClosure 2 Ω φ := by
  refine ⟨fun z hz => (hp z hz).continuousAt.continuousWithinAt,
    fun z hz => (hp z (subset_closure hz)).contDiffWithinAt, ?_⟩
  intro j hj
  exact ⟨_,fun z hz => ((hp z hz).continuousAt_iteratedFDeriv hj).continuousWithinAt,
    fun _ _ => rfl⟩

lemma densityExtension (hd : D01_GRAPH.Expected.graphDensity)
    {r : Cn n → ℝ} (hq : q+1 ≤ n) (hg : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r)
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    (hsmooth : ∀ u : Cn n → AntiFiber n (q+1),
      (∀ I, UpToClosure ∞ Ω (fun z => u z I)) → adjointBoundary Ω r u →
      ∀ (hu : MemLp u 2 W) (c : WeightedL2 Ω φ q) (d : WeightedL2 Ω φ (q+2)),
      (hu.toLp u,c) ∈ (hilbertDelBarAdjoint Ω φ q).graph →
      (hu.toLp u,d) ∈ (maximalDelBar Ω φ (q+1)).graph →
      energy (hu.toLp u) ≤ ‖c‖ ^ 2 + ‖d‖ ^ 2)
    (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+2))
    (ha : (v,a) ∈ (hilbertDelBarAdjoint Ω φ q).graph)
    (hb : (v,b) ∈ (maximalDelBar Ω φ (q+1)).graph) :
    energy v ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨T,ht⟩ := liftB q hg.2.1 hp
  let D := WeightedL2 Ω φ (q+1) × WeightedL2 Ω φ q × WeightedL2 Ω φ (q+2)
  let s : Set D := {p | (inner ℂ p.1 (T p.1)).re ≤ ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2}
  have hclosed : IsClosed s := by
    apply isClosed_le
    · exact Complex.continuous_re.comp (continuous_fst.inner (T.continuous.comp continuous_fst))
    · exact (continuous_snd.fst.norm.pow 2).add (continuous_snd.snd.norm.pow 2)
  rw [energy_eq ht]
  change (v,a,b) ∈ s
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u,hs,htan,hu,c,d,hc,hd',he⟩ :=
    hd Ω r φ hq hg hr (weightRegular hp) v a b ha hb ε hε
  exact ⟨(hu.toLp u,c,d), by
    have h := hsmooth u hs htan hu c d hc hd'
    rw [energy_eq ht] at h
    exact h, (dist_comm _ _).trans_lt he⟩


open FormCalculus

lemma localIBP (hb : Bornology.IsBounded (Ω : Set (Cn n))) {a : Cn n → ℂ}
    (ha : ContDiffOn ℝ ∞ a Ω) (t : SmoothTest Ω ℂ) (j : Fin n) :
    IntegrableOn (fun z => t z * partialZBar j a z) Ω ∧
    (∫ z in Ω, t z * partialZBar j a z) = -(∫ z in Ω, testZBar j t z * a z) := by
  obtain ⟨U,hU,ht,hsub⟩ := (IsCompact.union t.hasCompactSupport (testZBar j t).hasCompactSupport).exists_isOpen_closure_subset (Ω.isOpen.mem_nhdsSet.mpr
      (Set.union_subset t.tsupport_subset (testZBar j t).tsupport_subset))
  obtain ⟨g,hg,he⟩ := extendCompact ha
    ⟨closure U, hb.isCompact_closure.of_isClosed_subset isClosed_closure
      (hsub.trans subset_closure)⟩ hsub
  have e : (fun z => t z * partialZBar j a z) = fun z => t z * partialZBar j g z := by
    funext z
    by_cases h : z ∈ tsupport t
    · have hne : a =ᶠ[𝓝 z] g := by
        filter_upwards [hU.mem_nhds (ht (.inl h))] with y hy using (he (subset_closure hy)).symm
      simp only [partialZBar, partialX, partialY, hne.lineDeriv_eq]
    simp [image_eq_zero_of_notMem_tsupport h]
  have d : ContDiff ℝ 1 g := hg.of_le (by simp)
  rw [e]
  refine ⟨(testMulInt t (barCont d j)).restrict, (ambientIBP d t j).trans ?_⟩
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ tsupport (testZBar j t)
  · rw [he (subset_closure (ht (.inr h)))]
  simp [image_eq_zero_of_notMem_tsupport h]

def dbCoord (v : Cn n → AntiFiber n q) (I : AntiIndex n (q+1)) :=
  formDelBar (fun K J z => antiCoord q K J (v z)) ∅ I.val

lemma smoothPair (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ContinuousOn φ Ω) {u : Cn n → AntiFiber n q}
    (hs : ∀ I, UpToClosure ∞ Ω (fun z => u z I)) (hu : MemLp u 2 W)
    (b : WeightedL2 Ω φ (q+1)) (hg : (hu.toLp u,b) ∈ maximalGraph Ω φ q)
    (I : AntiIndex n (q+1)) (t : SmoothTest Ω ℂ) :
    (∫ z in Ω, t z * b z I) = ∫ z in Ω, t z * dbCoord u I z := by
  have e := weakSmooth hp hg I.val t
  have ei : ∀ v : AntiFiber n (q+1), antiCoord (q+1) ∅ I.val v = v I := by
    intro v
    rw [antiCoord,dite_eq_left ⟨rfl,I.property⟩]
    rfl
  simp_rw [ei] at e
  rw [e]
  let a (j : Fin n) (z : Cn n) := antiCoord q ∅ (I.val.erase j) (u z)
  have ha (j : Fin n) : ContDiffOn ℝ ∞ (a j) Ω := by
    unfold a antiCoord
    split
    · exact (hs _).2.1
    exact contDiffOn_const
  have eq (z : Cn n) : t z * dbCoord u I z =
      ∑ j, if j ∈ I.val then rankSign j I.val * (t z * partialZBar j (a j) z) else 0 := by
    simp only [dbCoord,formDelBar,formDerivative,Finset.sum_apply,createBar,Finset.card_empty,
      pow_zero,one_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [a,mul_left_comm]
  simp_rw [eq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ I.val
    · simp only [hj, ite_true, integral_const_mul,(localIBP hb (ha j) t j).2]
      congr 2
      apply integral_congr_ae
      filter_upwards [(Maximal.aeW hp).mp hu.coeFn_toLp] with x hx
      rw [hx,testBarEval]
    simp [hj]
  intro j _
  by_cases hj : j ∈ I.val
  · simp only [hj,ite_true]
    exact (localIBP hb (ha j) t j).1.const_mul _
  simp [hj]


lemma dbCont {u : Cn n → AntiFiber n q}
    (hs : ∀ I, UpToClosure ∞ Ω (fun z => u z I)) (I : AntiIndex n (q+1)) :
    ContinuousOn (dbCoord u I) Ω := by
  change ContinuousOn (fun z => dbCoord u I z) (Ω : Set (Cn n))
  simp only [dbCoord,formDelBar,formDerivative,Finset.sum_apply,createBar,Finset.card_empty,
    pow_zero,one_mul]
  apply continuousOn_finsetSum
  intro j _
  split
  · apply continuousOn_const.smul
    let a (z : Cn n) := antiCoord q ∅ (I.val.erase j) (u z)
    have ha : ContDiffOn ℝ ∞ a Ω := by
      unfold a antiCoord
      split
      · exact (hs _).2.1
      exact contDiffOn_const
    intro x hx
    have hd := ha.contDiffAt (Ω.isOpen.mem_nhds hx)
    have d (v : Cn n) : ContinuousAt (fun y => lineDeriv ℝ a y v) x := by
      apply ((hd.continuousAt_fderiv (by simp)).clm_apply
        (continuousAt_const (y := v))).congr
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      exact ((ha.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt (by simp)).lineDeriv_eq_fderiv.symm
    exact (((d (Pi.single j 1)).add (continuousAt_const.mul
      (d (Pi.single j Complex.I)))).div_const 2).continuousWithinAt
  exact continuousOn_const

lemma smoothCoord (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ContinuousOn φ Ω) {u : Cn n → AntiFiber n q}
    (hs : ∀ I, UpToClosure ∞ Ω (fun z => u z I)) (hu : MemLp u 2 W)
    (b : WeightedL2 Ω φ (q+1)) (hg : (hu.toLp u,b) ∈ maximalGraph Ω φ q)
    (I : AntiIndex n (q+1)) :
    (fun x => b x I) =ᵐ[W] dbCoord u I := by
  have h1 : LocallyIntegrableOn (fun x => b x I) Ω volume :=
    Maximal.localV hp (coordLp b I)
  have h2 : LocallyIntegrableOn (dbCoord u I) Ω volume :=
    (dbCont hs I).locallyIntegrableOn Ω.isOpen.measurableSet
  apply (Maximal.aeW hp).mpr
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  have he := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h1.sub h2)
  simp only [Pi.sub_apply, sub_eq_zero] at he
  apply he
  intro g hd hc hsub
  let t := Maximal.realTest hd hc hsub
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _))
    (fun x hx => by rw [show g x = 0 from not_ne_iff.mp fun hn =>
      hx (hsub (subset_tsupport _ hn)), zero_smul])]
  simp only [Complex.real_smul,mul_sub]
  refine Eq.trans (integral_sub (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) h1).restrict
    (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) h2).restrict) ?_
  exact sub_eq_zero.mpr (smoothPair hb hp hs hu b hg I t)

open D01_BASIC

lemma squares (hp : ContinuousOn φ Ω) (v : WeightedL2 Ω φ q)
    (a : AntiIndex n q → Cn n → ℂ) (he : ∀ I, (fun z => v z I) =ᵐ[W] a I) :
    (∑ I, square Ω φ (a I)) = inner ℂ v v := by
  rw [L2.inner_def]
  simp_rw [fiberInner]
  have hi (I : AntiIndex n q) : Integrable (fun z => conj (v z I) * v z I) W := by
    have hc := coordLp v I
    refine (L2.integrable_inner (𝕜 := ℂ) (hc.toLp _) (hc.toLp _)).congr ?_
    filter_upwards [hc.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply,mul_comm]
  rw [integral_finsetSum _ fun I _ => hi I]
  apply Finset.sum_congr rfl
  intro I _
  unfold square lebesgueVolume
  rw [← weightedIntegral hp]
  apply integral_congr_ae
  filter_upwards [he I] with z hz
  rw [hz,mul_comm]

lemma square_nonneg (G : Set (Cn n)) (φ : Cn n → ℝ) (a : Cn n → ℂ) :
    0 ≤ (square G φ a).re := by
  unfold square
  by_cases h : Integrable (fun z => a z * conj (a z) * Real.exp (-φ z) : Cn n → ℂ)
      ((lebesgueVolume n).restrict G)
  · rw [← RCLike.re_to_complex, ← integral_re h]
    apply integral_nonneg
    intro z
    dsimp only
    rw [Complex.mul_conj, ← Complex.ofReal_mul]
    exact mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le
  rw [integral_undef h]
  simp


def term {φ : Cn n → ℝ} (ψ : Cn n → ℝ) (u : Cn n → AntiFiber n (q+1))
    (J : AntiIndex n q) (j k : Fin n) (x : Cn n) :=
  partialZ j (partialZBar k (fun y => (ψ y : ℂ))) x * signedCoeff j J (u x) *
    conj (signedCoeff k J (u x)) * Real.exp (-φ x)

lemma termContinuous {s : Set (Cn n)} {ψ : Cn n → ℝ} {u : Cn n → AntiFiber n (q+1)}
    (hd : ∀ x ∈ s, ContDiffAt ℝ 2 ψ x) (hp : ContinuousOn φ s)
    (hu : ∀ I, ContinuousOn (fun z => u z I) s)
    (J : AntiIndex n q) (j k : Fin n) :
    ContinuousOn (term (φ := φ) ψ u J j k) s := by
  have hc : ContinuousOn u s :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : AntiIndex n (q+1) => ℂ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr hu)
  have h (i : Fin n) := (signedCoeff i J).continuous.comp_continuousOn hc
  exact (((show ContinuousOn (partialZ j (partialZBar k (fun y => (ψ y : ℂ)))) s from
    fun x hx => (hessianContinuous (hd x hx) j k).continuousWithinAt).mul (h j)).mul
    (continuous_star.comp_continuousOn (h k))).mul (Complex.continuous_ofReal.comp_continuousOn hp.neg.rexp)

lemma sumIntegral {X I J : Type} [MeasurableSpace X] [Fintype I] [Fintype J]
    {μ : Measure X} (a : I → J → X → ℂ) (h : ∀ i j, Integrable (a i j) μ) :
    (∑ i, ∑ j, ∫ x, a i j x ∂μ) = ∫ x, ∑ i, ∑ j, a i j x ∂μ := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => h i j).symm

lemma volumeEnergy (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    {u : Cn n → AntiFiber n (q+1)} (hs : ∀ I, UpToClosure ∞ Ω (fun z => u z I))
    (hu : MemLp u 2 W) :
    (∑ J : AntiIndex n q, ∑ j, ∑ k, ∫ x in Ω,
      term (φ := φ) φ u J j k x ∂lebesgueVolume n).re = energy (hu.toLp u) := by
  have hc := (weightRegular hp).1
  have hi (J : AntiIndex n q) (j k : Fin n) :
      IntegrableOn (term (φ := φ) φ u J j k) Ω volume :=
    ((termContinuous hp hc (fun I => (hs I).1) J j k).integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  obtain ⟨T,ht⟩ := liftB q hb hp
  rw [energy_eq ht,L2.inner_def]
  congr 1
  unfold lebesgueVolume
  simp_rw [fun J => sumIntegral (term (φ := φ) φ u J) (hi J)]
  rw [← integral_finsetSum _ (fun J _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => hi J j k)]
  have hc' : ContinuousOn φ Ω := hc.mono subset_closure
  rw [weightedIntegral hc']
  apply integral_congr_ae
  filter_upwards [(Maximal.aeW hc').mp (ht (hu.toLp u)),
    (Maximal.aeW hc').mp hu.coeFn_toLp] with x hx h
  rw [hx,h,Weighted.hessianPairing]
  simp only [Finset.sum_mul,term]

lemma faceInt {G : Set (Cn n)} (hb : Bornology.IsBounded G)
    {F : BoundaryFace n} (hf : OutwardFace G F)
    {a : Cn n → ℂ} (ha : ContinuousOn a (frontier G)) :
    IntegrableOn (fun t => faceArea F t • a (F.param t)) F.source := by
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_bound_of_continuousOn ha
  have hmem : Set.MapsTo F.param F.source (frontier G) := fun t ht =>
    hf.2.2.2.1 (Set.mem_image_of_mem _ ht)
  have h := ha.comp hf.2.1.continuousOn hmem
  have hi := hf.2.2.2.2.1
  refine (hi.mul_const C).mono' (hi.aestronglyMeasurable.smul
    (h.aestronglyMeasurable hf.1.measurableSet)) ?_
  filter_upwards [ae_restrict_mem hf.1.measurableSet] with t ht
  change ‖faceArea F t • a (F.param t)‖ ≤ faceArea F t * C
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ faceArea F t from Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC _ (hmem ht)) (Real.sqrt_nonneg _)

lemma surfaceSum {G : Set (Cn n)} (hb : Bornology.IsBounded G)
    {A : BoundaryAtlas n} (ha : IsOutwardAtlas G A)
    (a : Fin n → Fin n → Cn n → ℂ)
    (h : ∀ j k, ContinuousOn (a j k) (frontier G))
    (hp : ∀ z ∈ frontier G, 0 ≤ (∑ j, ∑ k, a j k z).re) :
    0 ≤ (∑ j, ∑ k, surfaceIntegral A (a j k)).re := by
  unfold surfaceIntegral
  simp_rw [fun j => Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k i => ∫ t in (A.face i).source, faceArea (A.face i) t • a j k ((A.face i).param t))]
  rw [Finset.sum_comm,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  let F := A.face i
  let b (j k : Fin n) (t : FaceSpace n) := faceArea F t • a j k (F.param t)
  have hi (j k : Fin n) : IntegrableOn (b j k) F.source := faceInt hb (ha.1 i) (h j k)
  have ht := integrable_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ
    fun k _ => hi j k)
  rw [sumIntegral b hi, ← RCLike.re_to_complex, ← integral_re ht]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (ha.1 i).1.measurableSet] with t ht'
  simp only [b, ← Finset.smul_sum, RCLike.re_to_complex, Complex.smul_re, smul_eq_mul]
  exact mul_nonneg (Real.sqrt_nonneg _) (hp _ ((ha.1 i).2.2.2.1 (Set.mem_image_of_mem _ ht')))

lemma boundaryPositive {G : Set (Cn n)} {r : Cn n → ℝ} {A : BoundaryAtlas n}
    (hb : Bornology.IsBounded G) (hr : IsDefiningFunction ∞ G r)
    (ha : IsOutwardAtlas G A) (hl : BoundaryLevi G r)
    (hp : ContinuousOn φ (closure G)) {u : Cn n → AntiFiber n (q+1)}
    (hs : ∀ I, UpToClosure ∞ G (fun z => u z I)) (ht : adjointBoundary G r u) :
    0 ≤ (∑ J : AntiIndex n q, ∑ j, ∑ k, surfaceIntegral A (fun z =>
      term (φ := φ) r u J j k z / gradientLength r z)).re := by
  have hd (x) (hx : x ∈ frontier G) : ContDiffAt ℝ 2 r x :=
    (regularDefining hr x hx).1.of_le (by norm_num)
  have hc : ContinuousOn (gradientLength r) (frontier G) := by
    intro x hx
    exact (((hd x hx).continuousAt_fderiv (by norm_num)).clm_comp
      continuousAt_const).norm.continuousWithinAt
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro J _
  refine surfaceSum hb ha (fun j k z => term (φ := φ) r u J j k z / gradientLength r z)
    (fun j k => ?_) ?_
  · apply (termContinuous hd (hp.mono frontier_subset_closure)
      (fun I => (hs I).1.mono frontier_subset_closure) J j k).div
      (Complex.continuous_ofReal.comp_continuousOn hc)
    intro x hx
    exact Complex.ofReal_ne_zero.mpr (by
      rw [gradientLength_eq]
      exact norm_ne_zero_iff.mpr (Collar.grad_ne (hr.2 x hx).2.1))
  intro z hz
  have h := hl z hz (fun j => signedCoeff j J (u z)) (ht z hz J)
  simp only [term, ← Finset.sum_div, ← Finset.sum_mul]
  rw [Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact div_nonneg (mul_nonneg h (Real.exp_pos _).le) (norm_nonneg _)

theorem connectedGraphEstimate (basic : D01_BASIC.Expected.basic)
    (density : D01_GRAPH.Expected.graphDensity)
    {r : Cn n → ℝ} {A : BoundaryAtlas n}
    (hq : q+1 ≤ n) (hg : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r) (ha : IsOutwardAtlas Ω A) (hl : BoundaryLevi Ω r)
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+2))
    (haa : (v,a) ∈ (hilbertDelBarAdjoint Ω φ q).graph)
    (hbb : (v,b) ∈ (maximalDelBar Ω φ (q+1)).graph) :
    energy v ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  refine densityExtension density hq hg hr hp ?_ v a b haa hbb
  intro u hs ht hu c d hc hd
  have hφ := weightRegular hp
  have hco : ContinuousOn φ Ω := hφ.1.mono subset_closure
  obtain ⟨_,hf,_,he⟩ := smoothAdjoint Ω r φ hq hg hr hφ u hs
  obtain ⟨x,hx,hc'⟩ := (hilbertDelBarAdjoint Ω φ q).mem_graph_iff.mp hc
  have ec : c = hf.toLp _ := by
    dsimp only at hx hc'
    rw [← hc']
    have ex : x = ⟨hu.toLp u, hx ▸ x.property⟩ := Subtype.ext hx
    rw [ex]
    exact he _
  rw [Maximal.graphEq hco] at hd
  have eq1 := squares hco d (dbCoord u) (smoothCoord hg.2.1 hco hs hu d hd)
  have eq2 := squares hco c (fun J z => formalAdjoint φ u z J) (by
    intro J
    rw [ec]
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz])
  have e := basic hq hg hr ha hφ u hs ht
  unfold dbCoord at eq1
  rw [eq1,eq2] at e
  have er := congrArg Complex.re e
  simp only [Complex.add_re] at er
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at er
  have hvol := volumeEnergy hg.2.1 hp hs hu
  have hbd := boundaryPositive hg.2.1 hr ha hl hφ.1 hs ht
  have hsq : 0 ≤ (∑ I : AntiIndex n (q+1), ∑ j,
      square Ω φ (partialZBar j (fun z => u z I))).re := by
    simp only [Complex.re_sum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => square_nonneg _ _ _
  rw [add_comm (‖c‖ ^ 2), ← hvol]
  exact le_trans (le_add_of_nonneg_left hsq) (le_trans (le_add_of_nonneg_right hbd) er.ge)

theorem connectedSolve (basic : D01_BASIC.Expected.basic)
    (density : D01_GRAPH.Expected.graphDensity)
    {r : Cn n → ℝ} {A : BoundaryAtlas n}
    (hq : q+1 ≤ n) (hg : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r) (ha : IsOutwardAtlas Ω A) (hl : BoundaryLevi Ω r)
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    (hh : ∀ z ∈ Ω, HessianLower φ z)
    (f : WeightedL2 Ω φ (q+1)) (hf : (f,0) ∈ maximalGraph Ω φ (q+1)) :
    ∃ u : WeightedL2 Ω φ q, (u,f) ∈ maximalGraph Ω φ q ∧ ‖u‖ ^ 2 ≤ inverseEnergy f :=
  solveOn hg.2.1 hp hh (connectedGraphEstimate basic density hq hg hr ha hl hp) f hf

section Components
variable {U : Opens (Cn n)} (h : U ≤ Ω)
include h

lemma weightRestrict : (weightedMeasure Ω φ).restrict U = weightedMeasure U φ := by
  rw [weightedMeasure,restrict_withDensity U.isOpen.measurableSet,
    Measure.restrict_restrict U.isOpen.measurableSet,Set.inter_eq_self_of_subset_left h]
  rfl

attribute [local irreducible] weightedMeasure
lemma existsRestriction (v : WeightedL2 Ω φ q) :
    ∃ w : WeightedL2 U φ q, ⇑w =ᵐ[weightedMeasure U φ] ⇑v := by
  have hv : MemLp v 2 (weightedMeasure U φ) := by
    rw [← weightRestrict h]; exact (Lp.memLp v).restrict _
  exact ⟨hv.toLp v,hv.coeFn_toLp⟩

lemma existsExtension (v : WeightedL2 U φ q) :
    ∃ w : WeightedL2 Ω φ q, ⇑w =ᵐ[W] (U : Set (Cn n)).indicator v := by
  have hv : MemLp ((U : Set (Cn n)).indicator v) 2 W := by
    rw [memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet,weightRestrict h]
    exact Lp.memLp v
  exact ⟨hv.toLp _,hv.coeFn_toLp⟩

lemma innerRestrict (v : WeightedL2 Ω φ q) (u : WeightedL2 U φ q)
    {w : WeightedL2 U φ q} {y : WeightedL2 Ω φ q}
    (hw : ⇑w =ᵐ[weightedMeasure U φ] ⇑v)
    (hy : ⇑y =ᵐ[W] (U : Set (Cn n)).indicator u) :
    inner ℂ w u = inner ℂ v y := by
  rw [L2.inner_def,L2.inner_def]
  refine (integral_congr_ae (g := fun x => inner ℂ (v x) (u x)) ?_).trans ?_
  · filter_upwards [hw] with x hx
    rw [hx]
  refine (congrArg (fun μ => ∫ x, inner ℂ (v x) (u x) ∂μ) (weightRestrict (φ := φ) h).symm).trans ?_
  rw [← integral_indicator U.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  rw [hx]
  by_cases e : x ∈ U <;> simp [e]

def extendTest (t : SmoothTest U ℂ) : SmoothTest Ω ℂ :=
  ⟨t,t.contDiff,t.hasCompactSupport,t.tsupport_subset.trans h⟩

variable (hc : ∀ x ∈ closure (U : Set (Cn n)), x ∈ Ω → x ∈ U)
include hc

omit h in
lemma cutTest (t : SmoothTest Ω ℂ) :
    ∃ s : SmoothTest U ℂ, ∀ x ∈ U, ⇑s =ᶠ[𝓝 x] ⇑t := by
  let f := (U : Set (Cn n)).indicator t
  have ht : tsupport f ⊆ tsupport t := closure_mono (by
    intro x hx
    by_cases e : x ∈ U
    · simpa [Function.mem_support,f,e] using hx
    simp [Function.mem_support,f,e] at hx)
  have hs : tsupport f ⊆ U := by
    intro x hx
    exact hc x (closure_mono Set.support_indicator_subset hx) (t.tsupport_subset (ht hx))
  have he (x) (hx : x ∈ U) : f =ᶠ[𝓝 x] ⇑t := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using Set.indicator_of_mem hy _
  have hd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases e : x ∈ U
    · exact t.contDiff.contDiffAt.congr_of_eventuallyEq (he x e)
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) e))
  exact ⟨⟨f,hd,IsCompact.of_isClosed_subset t.hasCompactSupport (isClosed_tsupport _) ht,hs⟩,he⟩

omit h hc in
lemma barTestEq (s : SmoothTest U ℂ) (t : SmoothTest Ω ℂ) (j : Fin n)
    (x : Cn n) (he : ⇑s =ᶠ[𝓝 x] ⇑t) : testZBar j s x = testZBar j t x := by
  rw [testBarEval,testBarEval]
  simp only [BoundaryAdjoint.jet,he.self_of_nhds,he.fderiv_eq]

omit h hc in
lemma graphTests (hp : ContinuousOn φ Ω) (u : WeightedL2 Ω φ q)
    (v : WeightedL2 Ω φ (q+1)) :
    (u,v) ∈ (maximalDelBar Ω φ q).graph ↔
    ∀ I K (t : SmoothTest Ω ℂ), Maximal.embed hp v I K t =
      ∑ j : Fin n, if j ∈ K then (-1 : ℂ)^I.card * rankSign j K *
        (-(Maximal.embed hp u I (K.erase j) (testZBar j t))) else 0 := by
  rw [Maximal.graphEq hp,Maximal.graphIff hp]
  have e (I K) (t : SmoothTest Ω ℂ) :
      distDelBar (Maximal.embed hp u) I K t =
      ∑ j : Fin n, if j ∈ K then (-1 : ℂ)^I.card * rankSign j K *
        (-(Maximal.embed hp u I (K.erase j) (testZBar j t))) else 0 := by
    simp only [distDelBar,formDerivative,Finset.sum_apply,createBar,_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rw [_root_.smul_apply,smul_eq_mul,distBarTest]
    rfl
  simp_rw [← e]
  exact ⟨fun he I K t => by rw [he], fun he => by funext I K; ext t; exact he I K t⟩

omit hc in
lemma embedExtend (hp : ContinuousOn φ Ω) (v : WeightedL2 U φ q)
    (I K : Finset (Fin n)) (t : SmoothTest Ω ℂ) (s : SmoothTest U ℂ)
    (he : Set.EqOn t s U)
    {w : WeightedL2 Ω φ q} (hw : ⇑w =ᵐ[W] (U : Set (Cn n)).indicator v) :
    Maximal.embed hp w I K t = Maximal.embed (hp.mono h) v I K s := by
  rw [Maximal.evalEmbed,Maximal.evalEmbed]
  refine (integral_congr_ae (g := (U : Set (Cn n)).indicator
    (fun x => s x * antiCoord q I K (v x))) ?_).trans ?_
  · filter_upwards [(Maximal.aeW hp).mp hw] with x hx
    rw [hx]
    by_cases e : x ∈ U
    · rw [Set.indicator_of_mem e,Set.indicator_of_mem e,he e]
    simp [e]
  rw [integral_indicator U.isOpen.measurableSet,Measure.restrict_restrict
    U.isOpen.measurableSet,Set.inter_eq_self_of_subset_left h]

omit hc in
lemma embedRestrict (hp : ContinuousOn φ Ω) (v : WeightedL2 Ω φ q)
    (I K : Finset (Fin n)) (t : SmoothTest Ω ℂ) (s : SmoothTest U ℂ)
    (he : ⇑t = ⇑s) {w : WeightedL2 U φ q} (hw : ⇑w =ᵐ[weightedMeasure U φ] ⇑v) :
    Maximal.embed hp v I K t = Maximal.embed (hp.mono h) w I K s := by
  rw [Maximal.evalEmbed,Maximal.evalEmbed,he]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet h ?_).trans ?_
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport s from
      fun hy => hx.2 (s.tsupport_subset hy)),zero_mul]
  apply integral_congr_ae
  filter_upwards [(Maximal.aeW (hp.mono h)).mp hw] with x hx
  rw [hx]

lemma extendGraph (hp : ContinuousOn φ Ω) {u : WeightedL2 U φ q} {v : WeightedL2 U φ (q+1)}
    (hg : (u,v) ∈ (maximalDelBar U φ q).graph) :
    ∀ {a : WeightedL2 Ω φ q} {b : WeightedL2 Ω φ (q+1)},
      ⇑a =ᵐ[W] (U : Set (Cn n)).indicator u →
      ⇑b =ᵐ[W] (U : Set (Cn n)).indicator v → (a,b) ∈ (maximalDelBar Ω φ q).graph := by
  intro a b ha hb
  rw [graphTests (hp.mono h)] at hg
  rw [graphTests hp]
  intro I K t
  obtain ⟨s,hs⟩ := cutTest hc t
  rw [embedExtend h hp v I K t s (fun x hx => (hs x hx).self_of_nhds.symm) hb, hg]
  apply Finset.sum_congr rfl
  intro j _
  rw [embedExtend h hp u I _ _ (testZBar j s)
    (fun x hx => (barTestEq s t j x (hs x hx)).symm) ha]

omit hc in
lemma restrictGraph (hp : ContinuousOn φ Ω) {u : WeightedL2 Ω φ q} {v : WeightedL2 Ω φ (q+1)}
    (hg : (u,v) ∈ (maximalDelBar Ω φ q).graph) :
    ∀ {a : WeightedL2 U φ q} {b : WeightedL2 U φ (q+1)},
      ⇑a =ᵐ[weightedMeasure U φ] ⇑u →
      ⇑b =ᵐ[weightedMeasure U φ] ⇑v → (a,b) ∈ (maximalDelBar U φ q).graph := by
  intro a b ha hb
  rw [graphTests hp] at hg
  rw [graphTests (hp.mono h)]
  intro I K t
  rw [← embedRestrict h hp v I K (extendTest h t) t rfl hb, hg]
  apply Finset.sum_congr rfl
  intro j _
  rw [embedRestrict h hp u I _ _ (testZBar j t)
    (funext fun x => barTestEq _ _ j x EventuallyEq.rfl) ha]

lemma restrictAdjoint (hp : ContinuousOn φ Ω) {u : WeightedL2 Ω φ (q+1)} {v : WeightedL2 Ω φ q}
    (hg : (u,v) ∈ (hilbertDelBarAdjoint Ω φ q).graph) :
    ∀ {w : WeightedL2 U φ (q+1)} {y : WeightedL2 U φ q},
      ⇑w =ᵐ[weightedMeasure U φ] ⇑u →
      ⇑y =ᵐ[weightedMeasure U φ] ⇑v →
      (w,y) ∈ (hilbertDelBarAdjoint U φ q).graph := by
  intro w y hw hy
  have hu := (Maximal.maximalProperties U φ (hp.mono h) q).2.1
  have hd := (Maximal.maximalProperties Ω φ hp q).2.1
  have ht : ∃ h' : u ∈ (hilbertDelBarAdjoint Ω φ q).domain,
      hilbertDelBarAdjoint Ω φ q ⟨u,h'⟩ = v := by
    obtain ⟨x,hx,he⟩ := (hilbertDelBarAdjoint Ω φ q).mem_graph_iff.mp hg
    dsimp only at hx he
    subst u
    exact ⟨x.property,he⟩
  have he := (adjointPairing _ hd u v).mp ht
  suffices ∃ h' : w ∈ (hilbertDelBarAdjoint U φ q).domain,
      hilbertDelBarAdjoint U φ q ⟨w,h'⟩ = y by
    obtain ⟨hv,hv'⟩ := this
    exact (hilbertDelBarAdjoint U φ q).mem_graph_iff.mpr ⟨⟨_,hv⟩,rfl,hv'⟩
  apply (adjointPairing _ hu _ _).mpr
  intro a b hab
  obtain ⟨a',ha⟩ := existsExtension h a
  obtain ⟨b',hb⟩ := existsExtension h b
  rw [innerRestrict h v a hy ha,innerRestrict h u b hw hb]
  exact he _ _ (extendGraph h hc hp hab ha hb)
end Components

section Assembly
attribute [local irreducible] weightedMeasure

def gap (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q)
    (b : WeightedL2 Ω φ (q+2)) (x : Cn n) :=
  (inner ℂ (v x) (hessianOperator q φ x (v x))).re -
    ((inner ℂ (a x) (a x)).re + (inner ℂ (b x) (b x)).re)

lemma gapIntegral (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+2)) :
    Integrable (gap v a b) W ∧
    (∫ x, gap v a b x ∂W) = energy v - (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  obtain ⟨T,ht⟩ := liftB q hb hp
  have hi : Integrable (fun x => (inner ℂ (v x) (hessianOperator q φ x (v x))).re) W := by
    refine (L2.integrable_inner (𝕜 := ℂ) v (T v)).re.congr ?_
    filter_upwards [ht v] with x hx
    rw [hx]
    rfl
  have ha := (L2.integrable_inner (𝕜 := ℂ) a a).re
  have hb' := (L2.integrable_inner (𝕜 := ℂ) b b).re
  refine ⟨hi.sub (ha.add hb'),?_⟩
  unfold gap
  refine (integral_sub hi (ha.add hb')).trans ?_
  refine congrArg₂ (· - ·) rfl ((integral_add ha hb').trans ?_)
  have eq {p : ℕ} (c : WeightedL2 Ω φ p) :
      (∫ x, (inner ℂ (c x) (c x)).re ∂W) = ‖c‖ ^ 2 :=
    (integral_re (L2.integrable_inner (𝕜 := ℂ) c c)).trans (inner_self_eq_norm_sq (𝕜 := ℂ) c)
  exact congrArg₂ (· + ·) (eq a) (eq b)

lemma components (Ω : Opens (Cn n)) :
    ∃ (ι : Type) (U : ι → Opens (Cn n)), Countable ι ∧
      Pairwise (fun i j => Disjoint (U i : Set (Cn n)) (U j : Set (Cn n))) ∧
      (⋃ i, (U i : Set (Cn n))) = Ω ∧ ∀ i, U i ≤ Ω ∧ IsConnected (U i : Set (Cn n)) ∧
      ∀ x ∈ closure (U i : Set (Cn n)), x ∈ Ω → x ∈ U i := by
  let s := Set.range (fun x : Ω => connectedComponentIn (Ω : Set _) x.val)
  have ho (i : s) : IsOpen i.val := by
    obtain ⟨y,hy⟩ := i.property
    rw [← hy]
    exact Ω.isOpen.connectedComponentIn
  have hin (i : s) : IsConnected i.val := by
    obtain ⟨y,hy⟩ := i.property
    rw [← hy]
    exact isConnected_connectedComponentIn_iff.mpr y.property
  have he (i : s) {x : Cn n} (hx : x ∈ i.val) :
      i.val = connectedComponentIn (Ω : Set _) x := by
    obtain ⟨y,hy⟩ := i.property
    rw [← hy] at hx ⊢
    exact connectedComponentIn_eq hx
  have hd : Pairwise (fun i j : s => Disjoint i.val j.val) :=
    fun i j hij => Set.disjoint_left.mpr fun _ hi hj =>
      hij (Subtype.ext ((he i hi).trans (he j hj).symm))
  have hsub (i : s) : i.val ⊆ Ω := by
    obtain ⟨y,hy⟩ := i.property
    rw [← hy]
    exact connectedComponentIn_subset _ _
  refine ⟨s,fun i => ⟨i.val,ho i⟩,hd.countable_of_isOpen_disjoint ho
    (fun i => (hin i).nonempty),hd,?_,fun i => ⟨hsub i,hin i,?_⟩⟩
  · exact Set.Subset.antisymm (Set.iUnion_subset hsub) fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨_,⟨⟨x,hx⟩,rfl⟩⟩,mem_connectedComponentIn hx⟩
  intro x hx hxΩ
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx _ Ω.isOpen.connectedComponentIn
    (mem_connectedComponentIn hxΩ)
  change x ∈ i.val
  rw [he i hy', ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hxΩ


lemma assemble (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hp : ∀ z ∈ closure (Ω : Set (Cn n)), ContDiffAt ℝ 2 φ z)
    (hlocal : ∀ U : Opens (Cn n), U ≤ Ω → IsConnected (U : Set (Cn n)) →
      (∀ x ∈ closure (U : Set (Cn n)), x ∈ Ω → x ∈ U) →
      ∀ (v : WeightedL2 U φ (q+1)) (a : WeightedL2 U φ q) (b : WeightedL2 U φ (q+2)),
      (v,a) ∈ (hilbertDelBarAdjoint U φ q).graph →
      (v,b) ∈ (maximalDelBar U φ (q+1)).graph →
      energy v ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2)
    (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+2))
    (ha : (v,a) ∈ (hilbertDelBarAdjoint Ω φ q).graph)
    (hb' : (v,b) ∈ (maximalDelBar Ω φ (q+1)).graph) :
    energy v ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨ι,U,hc,hd,hu,hs⟩ := components Ω
  have hco : ContinuousOn φ Ω := (weightRegular hp).1.mono subset_closure
  obtain ⟨hi,he⟩ := gapIntegral hb hp v a b
  rw [← sub_nonpos,← he]
  have e : (∫ x in ⋃ i, (U i : Set (Cn n)), gap v a b x ∂W) = ∫ x, gap v a b x ∂W := by
    rw [hu]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [aeOmega Ω φ] with x hx using fun h => (h hx).elim
  rw [← e,integral_iUnion (s := fun i => (U i : Set (Cn n)))
    (fun i => (U i).isOpen.measurableSet) hd hi.integrableOn]
  apply tsum_nonpos
  intro i
  obtain ⟨h,hconn,hcl⟩ := hs i
  obtain ⟨w,hw⟩ := existsRestriction h v
  obtain ⟨c,hc'⟩ := existsRestriction h a
  obtain ⟨d,hd'⟩ := existsRestriction h b
  have he' := hlocal _ h hconn hcl w c d (restrictAdjoint h hcl hco ha hw hc')
    (restrictGraph h hco hb' hw hd')
  rw [weightRestrict h]
  have eg : gap v a b =ᵐ[weightedMeasure (U i) φ] gap w c d := by
    filter_upwards [hw,hc',hd'] with x hx hy hz
    simp only [gap,hx,hy,hz]
  rw [integral_congr_ae eg,(gapIntegral (hb.subset h)
    (fun z hz => hp z (closure_mono h hz)) w c d).2]
  exact sub_nonpos.mpr he'
end Assembly

section Geometry
open Set Metric
variable {U : Opens (Cn n)} {r : Cn n → ℝ}

lemma connectedInteriorNear (hr : IsDefiningFunction ∞ Ω r) (hz : z ∈ frontier (Ω : Set (Cn n))) :
    ∃ S : Set (Cn n), IsPreconnected S ∧ S ⊆ Ω ∧ ∀ᶠ y in 𝓝 z, y ∈ Ω → y ∈ S := by
  have hreg := regularDefining hr z hz
  obtain ⟨hn,_,hne⟩ := Collar.normal_props hreg.1 hreg.2.1
  obtain ⟨e,he,hz',_⟩ := Collar.normal_chart hreg.1 hn hne.ne'
  let p := (z,(0 : ℝ))
  have ef (w) : (e w).2 = r w.1 := by rw [he]; rfl
  obtain ⟨V,hV,hzV,hrel⟩ := (hr.2 z hz).2.2
  have hcont := e.continuousAt hz'
  have hc : ContinuousAt (fun x => (e.symm x).1) (e p) :=
    (e.symm.continuousAt (e.map_source hz')).fst
  have hmem : e.target ∩ (fun x => (e.symm x).1) ⁻¹' V ∈ 𝓝 (e p) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hz')) (hc.preimage_mem_nhds ?_)
    rw [e.left_inv hz']
    exact hV.mem_nhds hzV
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hmem
  let S := ball (e p) ε ∩ {x : Cn n × ℝ | x.2 < 0}
  have hconv : Convex ℝ S := (convex_ball _ _).inter
    (convex_halfSpace_lt (LinearMap.snd ℝ (Cn n) ℝ).isLinear 0)
  refine ⟨(fun x => (e.symm x).1) '' S,hconv.isPreconnected.image _
    (e.symm.continuousOn.fst.mono (fun x hx => (hs hx.1).1)),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply (hrel.2 _ (hs hx.1).2).mpr
    rw [← ef,e.right_inv (hs hx.1).1]
    exact hx.2
  have h : ContinuousAt (fun x : Cn n => (x,(0 : ℝ))) z :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [h.preimage_mem_nhds (e.open_source.mem_nhds hz'),
    h.preimage_mem_nhds (hcont.preimage_mem_nhds (ball_mem_nhds (e p) hε)),
    hV.mem_nhds hzV] with y hy hy' hyV
  intro hΩ
  refine ⟨e (y,0),⟨hy',?_⟩,congrArg Prod.fst (e.left_inv hy)⟩
  change (e (y,0)).2 < 0
  rw [ef]
  exact (hrel.2 _ hyV).mp hΩ

lemma componentBoundary (h : U ≤ Ω)
    (hc : ∀ x ∈ closure (U : Set (Cn n)), x ∈ Ω → x ∈ U)
    (hr : IsDefiningFunction ∞ Ω r) :
    frontier (U : Set (Cn n)) ⊆ frontier (Ω : Set (Cn n)) ∧ IsDefiningFunction ∞ U r := by
  have hf : frontier (U : Set (Cn n)) ⊆ frontier (Ω : Set (Cn n)) := by
    rw [frontier,frontier,U.isOpen.interior_eq,Ω.isOpen.interior_eq]
    exact fun x hx => ⟨closure_mono h hx.1,fun he => hx.2 (hc x hx.1 he)⟩
  refine ⟨hf,U.isOpen,?_⟩
  intro x hx
  obtain ⟨S,hs,hsΩ,he⟩ := connectedInteriorNear hr (hf hx)
  obtain ⟨W',hw,ho,hxw⟩ := _root_.mem_nhds_iff.mp he
  obtain ⟨y,hy,hyu⟩ := mem_closure_iff.mp hx.1 W' ho hxw
  have hu : S ⊆ U := hs.subset_of_closure_inter_subset U.isOpen
    ⟨y,hw hy (h hyu),hyu⟩ (fun t ht => hc t ht.1 (hsΩ ht.2))
  obtain ⟨hz,hn,V,hV,hxV,hd,he'⟩ := hr.2 x (hf hx)
  refine ⟨hz,hn,V ∩ W',hV.inter ho,⟨hxV,hxw⟩,hd.mono inter_subset_left,?_⟩
  intro t ht
  rw [← he' t ht.1]
  exact ⟨fun a => h a,fun a => hu (hw ht.2 a)⟩
end Geometry

theorem graph_of_atlas
    (atlas : ∀ {n : ℕ} {G : Set (Cn n)} {r : Cn n → ℝ},
      0 < n → SmoothBoundedDomain G → IsDefiningFunction ∞ G r →
      ∃ A, IsOutwardAtlas G A)
    (basic : D01_BASIC.Expected.basic) (density : D01_GRAPH.Expected.graphDensity) :
    Expected.graphEstimate := by
  intro n q Ω r φ hq hb hr hl hp _
  apply assemble hb hp
  intro U h hconn hcl
  obtain ⟨hf,hr'⟩ := componentBoundary h hcl hr
  have hg : SmoothBoundedDomain (n := n) U :=
    ⟨⟨U.isOpen,hconn⟩,hb.subset h,U.isOpen,fun x hx => ⟨r,hr'.2 x hx⟩⟩
  obtain ⟨A,ha⟩ := atlas (by omega : 0 < n) hg hr'
  exact connectedGraphEstimate basic density hq hg hr' ha
    (fun x hx => hl x (hf hx)) (fun x hx => hp x (closure_mono h hx))


theorem graphEstimate : Expected.graphEstimate :=
  graph_of_atlas BoundaryAdjoint.existsOutwardAtlas D01_BASIC.basic D01_GRAPH.graphDensity

theorem solve : Expected.solve :=
  solve_of_graph graphEstimate

end FourVolumes.AN05.SmoothSolve
