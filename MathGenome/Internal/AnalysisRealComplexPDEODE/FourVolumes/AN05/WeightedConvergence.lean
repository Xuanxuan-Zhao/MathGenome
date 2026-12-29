import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeightedConvergence
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CollarIntegral
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_PRODUCTS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClipPotentials
import Mathlib.MeasureTheory.Integral.Prod

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CollarIntegral
noncomputable section
open TopologicalSpace Filter MeasureTheory Finset
open scoped Topology ContDiff ENNReal
namespace FourVolumes.AN05.BedfordTaylor
open Recursive CoefficientMass StrongCone
variable {n p : ℕ} {Ω V : Opens (Cn n)} {T S M : Current Ω}
  {a : PotentialSequence n} {u v : Cn n → ℝ} {μ : Measure (Cn n)}

lemma bounds (h : DecreasingPSH Ω a) {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, ∀ k z, z ∈ K → |a.1 k z| ≤ C := by
  obtain ⟨L,hL⟩ := h.2.1.2 K hk hs
  rcases K.eq_empty_or_nonempty with rfl | he
  · exact ⟨0, by simp⟩
  obtain ⟨x,_,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn he hk
    ((h.1 0).2.1.1.mono hs)
  refine ⟨max L (a.1 0 x),fun k z hz => abs_le.mpr ?_⟩
  obtain ⟨hd,ht⟩ := h.2.2 z (hs hz)
  exact ⟨(neg_le_neg (le_max_left _ _)).trans
    ((abs_le.mp (hL z hz)).1.trans (hd.le_of_tendsto ht k)),
    (hd (Nat.zero_le k)).trans ((EReal.coe_le_coe_iff.mp (hm hz)).trans (le_max_right _ _))⟩

lemma term (h : DecreasingPSH Ω a) (k : ℕ) : BoundedPSH Ω (a.1 k) := by
  refine ⟨h.1 k,fun K hk hs => ?_⟩
  obtain ⟨C,hC⟩ := bounds h hk hs
  exact ⟨C,hC k⟩

lemma existsData (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    {us : List (Cn n → ℝ)} (hp : p + us.length ≤ n) (hu : ∀ b ∈ us, BoundedPSH Ω b)
    (hv : BoundedPSH Ω v) :
    ∃ S M, RecursiveProduct T us S ∧ PotentialProduct v S M ∧
      PositiveCurrent (p + us.length) S ∧ ClosedCurrent S := by
  obtain ⟨⟨S,hS,-⟩,hs⟩ := recursiveExists hn ht hc us hp hu
  obtain ⟨M,hM⟩ := potential (hs S hS).1 hv
  exact ⟨S,M,hS,hM,hs S hS⟩

/- Integrating over open superlevel sets lets us use the collar inequality
   with a smooth cutoff, even for traces charging spheres. -/
lemma layer (hμ : RadonOn Ω μ) (hu : BoundedPSH Ω u)
    {B : Set (Cn n)} (_hb : IsOpen B) (hc : IsCompact (closure B)) (hs : closure B ⊆ Ω)
    (χ : SmoothTest Ω ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) :
    IntegrableOn (fun t => ∫ z in B ∩ {z | t < χ z}, u z ∂μ) (Set.Ioo (0:ℝ) 1) ∧
    (∫ t in Set.Ioo (0:ℝ) 1, ∫ z in B ∩ {z | t < χ z}, u z ∂μ) =
      ∫ z in B, χ z * u z ∂μ := by
  let : IsFiniteMeasure (μ.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) (hμ.2 _ hc hs).1⟩
  have hi : Integrable u (μ.restrict B) :=
    (((borelLocal hμ (borel hu)).integrableOn_compact_subset hs hc).mono_set
      subset_closure).re
  let F := fun (t : ℝ) z => {z | t < χ z}.indicator u z
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioo (0:ℝ) 1)).prod (μ.restrict B)) :=
    (hi.comp_snd _).indicator (measurableSet_lt measurable_fst (χ.continuous.measurable.comp measurable_snd))
  have eq (t : ℝ) : (∫ z, F t z ∂μ.restrict B) = ∫ z in B ∩ {z | t < χ z}, u z ∂μ := by
    have hm := (isOpen_lt (continuous_const (y := t)) χ.continuous).measurableSet
    rw [show F t = {z | t < χ z}.indicator u from rfl,integral_indicator hm,
      Measure.restrict_restrict hm,Set.inter_comm]
  simp_rw [← eq]
  refine ⟨hF.integral_prod_left,?_⟩
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have e : (fun t => F t z) = (Set.Iio (χ z)).indicator (fun _ => u z) := by
    funext t
    simp [F,Set.indicator]
  change (∫ t in Set.Ioo (0:ℝ) 1, F t z) = χ z * u z
  rw [e,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm,Set.Ioo_inter_Iio,min_eq_right (hχ z).2,setIntegral_const,
    Real.volume_real_Ioo_of_le (hχ z).1,sub_zero,smul_eq_mul]

def mass (μ : Measure (Cn n)) (χ u : Cn n → ℝ) := ∫ z, χ z * u z ∂μ

lemma massInt (hμ : RadonOn Ω μ) (hu : BoundedPSH Ω u) (χ : SmoothTest Ω ℝ) :
    Integrable (fun z => χ z * u z) μ := by
  simpa [liftReal,mul_comm] using (borelInt hμ (borel hu) (liftReal χ)).re

lemma massLimit (hμ : RadonOn Ω μ) (ha : DecreasingPSH Ω a) (χ : SmoothTest Ω ℝ) :
    Tendsto (fun k => mass μ χ (a.1 k)) atTop (𝓝 (mass μ χ a.2)) := by
  obtain ⟨C,hC⟩ := bounds ha χ.hasCompactSupport χ.tsupport_subset
  refine tendsto_integral_of_dominated_convergence (fun z => ‖χ z‖ * C)
    (fun k => (massInt hμ (term ha k) χ).1)
    ((show Integrable χ μ from (testIntegrable hμ (liftReal χ)).re).norm.mul_const _) ?_ ?_
  · intro k
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · rw [norm_mul,Real.norm_eq_abs (a.1 k z)]
      exact mul_le_mul_of_nonneg_left (hC k z hz) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hz]
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ tsupport χ
  · exact tendsto_const_nhds.mul (ha.2.2 z (χ.tsupport_subset hz)).2
  simp [image_eq_zero_of_notMem_tsupport hz]

lemma layerBound {ν : Measure (Cn n)} (hμ : RadonOn Ω μ) (hν : RadonOn Ω ν)
    (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    {B K : Set (Cn n)} (hb : IsOpen B) (hc : IsCompact (closure B)) (hs : closure B ⊆ Ω)
    (hk : K ⊆ B) (χ : SmoothTest Ω ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ z ∈ K, χ z = 1) (hsup : tsupport χ ⊆ B)
    (h : ∀ A : Set (Cn n), IsOpen A → K ⊆ A → A ⊆ B →
      (∫ z in A, u z ∂μ) ≤ ∫ z in A, v z ∂ν) :
    mass μ χ u ≤ mass ν χ v := by
  obtain ⟨hi,e⟩ := layer hμ hu hb hc hs χ hχ
  obtain ⟨hj,f⟩ := layer hν hv hb hc hs χ hχ
  have hz (w : Cn n → ℝ) (z) (hz : z ∉ B) : χ z * w z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hsup z) hz),zero_mul]
  rw [mass,mass,← setIntegral_eq_integral_of_forall_compl_eq_zero (hz u),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hz v),← e,← f]
  apply integral_mono_ae hi hj
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact h _ (hb.inter (isOpen_lt continuous_const χ.continuous))
    (fun z hzk => ⟨hk hzk,show t < χ z by rw [he z hzk]; exact ht.2⟩) Set.inter_subset_left


lemma massSum (hn : 1 ≤ n) {ν : Word n (n-p) → Measure (Cn n)}
    (hν : ∀ b, RadonOn Ω (ν b)) (hu : BoundedPSH Ω u) (χ : SmoothTest Ω ℝ) :
    ∑ b, mass (ν b) χ u = scale n (n-p) * mass (sumTrace ν) χ u := by
  unfold mass sumTrace
  rw [integral_smul_measure,integral_finsetSum_measure (fun b _ => massInt (hν b) hu χ),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (scalePos hn _).le),smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (scalePos hn _).ne',one_mul]

lemma estimate (hn : 1 ≤ n) {ν : Word n (n-p) → Measure (Cn n)}
    (hν : ∀ b, RadonOn Ω (ν b)) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (χ : SmoothTest Ω ℝ) (hχ : ∀ z, 0 ≤ χ z) (hle : ∀ z ∈ tsupport χ, u z ≤ v z)
    (f : SmoothTest Ω ℂ) (he : ∀ z ∈ tsupport f, χ z = 1)
    {D : ℝ} (hd : 0 ≤ D) (hf : ∀ z, ‖f z‖ ≤ D) (b : Word n (n-p)) :
    dist (∫ z, (v z : ℂ) * f z ∂ν b) (∫ z, (u z : ℂ) * f z ∂ν b) ≤
      D * scale n (n-p) * (mass (sumTrace ν) χ v - mass (sumTrace ν) χ u) := by
  have pos (z) : 0 ≤ χ z * v z - χ z * u z := by
    by_cases h : z ∈ tsupport χ
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hle z h) (hχ _))
    simp [image_eq_zero_of_notMem_tsupport h]
  have hpos (a) : 0 ≤ mass (ν a) χ v - mass (ν a) χ u :=
    sub_nonneg.mpr (integral_mono (massInt (hν a) hu χ) (massInt (hν a) hv χ)
      fun z => sub_nonneg.mp (pos z))
  rw [mul_assoc,mul_sub,← massSum hn hν hv,← massSum hn hν hu,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun a _ => hpos a) (mem_univ b)) hd)
  rw [dist_eq_norm,← integral_sub (borelInt (hν b) (borel hv) f)
    (borelInt (hν b) (borel hu) f),mass,mass,
    ← integral_sub (massInt (hν b) hv χ) (massInt (hν b) hu χ),← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (((massInt (hν b) hv χ).sub (massInt (hν b) hu χ)).const_mul D)
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ tsupport f
  · have h : z ∈ tsupport χ := subset_tsupport χ (show χ z ≠ 0 by rw [he z hz]; exact one_ne_zero)
    simp only [Pi.sub_apply,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hle z h)),he z hz,one_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hf z) (sub_nonneg.mpr (hle z h))
  simpa [image_eq_zero_of_notMem_tsupport hz] using mul_nonneg hd (pos z)

lemma smoothTestMul (hv : ContDiffOn ℝ ∞ v Ω) (f : SmoothTest Ω ℂ) :
    ∃ g : SmoothTest Ω ℂ, ∀ z, g z = (v z : ℂ) * f z := by
  obtain ⟨g,hg,he⟩ := extension f.hasCompactSupport f.tsupport_subset hv
  refine ⟨TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    (show ContDiff ℝ ∞ (fun z => (g z : ℂ)) from Complex.ofRealCLM.contDiff.comp hg) f,fun z => ?_⟩
  change f z * (g z : ℂ) = _
  by_cases hz : z ∈ tsupport f
  · rw [(he z hz).eq_of_nhds,mul_comm]
  simp [image_eq_zero_of_notMem_tsupport hz]

lemma smoothMass {ν : ℕ → Measure (Cn n)} {R : ℕ → Current Ω}
    (hr : ∀ k, IsTraceMeasure p (R k) (ν k)) (ht : IsTraceMeasure p T μ)
    (hw : weakCurrentLimit R atTop T) (hv : ContDiffOn ℝ ∞ v Ω) (χ : SmoothTest Ω ℝ) :
    Tendsto (fun k => mass (ν k) χ v) atTop (𝓝 (mass μ χ v)) := by
  obtain ⟨g,hg⟩ := smoothTestMul hv (liftReal χ)
  have eq {τ : Measure (Cn n)} {Q : Current Ω} (hq : IsTraceMeasure p Q τ) :
      (traceAction p Q g).re = mass τ χ v := by
    rw [hq.2]
    change RCLike.re (∫ z, g z ∂τ) = _
    rw [← integral_re (testIntegrable hq.1 g)]
    simp [mass,hg,liftReal,mul_comm]
  simp_rw [← fun k => eq (hr k),← eq ht]
  exact Complex.continuous_re.continuousAt.tendsto.comp (hw _)


def SmoothAbove (Ω : Opens (Cn n)) (u : Cn n → ℝ) : Prop :=
  ∃ b : PotentialSequence n, DecreasingPSH Ω b ∧ b.2 = u ∧
    ∀ j, ContDiffOn ℝ ∞ (b.1 j) Ω

/- Fix an earlier weight and smooth it from above. The trace lower bound
   controls the error against each positive word measure. For the smooth
   weight itself we only need unweighted weak convergence. -/
lemma wordLimit (hn : 1 ≤ n) {R : ℕ → Current Ω}
    {ν : ℕ → Word n (n-p) → Measure (Cn n)} {τ : Word n (n-p) → Measure (Cn n)}
    (hν : ∀ k b, RadonOn Ω (ν k b)) (hτ : ∀ b, RadonOn Ω (τ b))
    (hr : ∀ k b, ∀ f : SmoothTest Ω ℂ, action (R k) f (prodForm b) = ∫ z, f z ∂ν k b)
    (ht : ∀ b, ∀ f : SmoothTest Ω ℂ, action T f (prodForm b) = ∫ z, f z ∂τ b)
    (hw : weakCurrentLimit R atTop T) (ha : DecreasingPSH Ω a)
    (hs : ∀ j, SmoothAbove Ω (a.1 j)) (χ : SmoothTest Ω ℝ) (hχ : ∀ z, 0 ≤ χ z)
    (hl : ∀ k, mass (sumTrace τ) χ a.2 ≤ mass (sumTrace (ν k)) χ (a.1 k))
    (f : SmoothTest Ω ℂ) (he : ∀ z ∈ tsupport f, χ z = 1) (b : Word n (n-p)) :
    Tendsto (fun k => ∫ z, (a.1 k z : ℂ) * f z ∂ν k b) atTop
      (𝓝 (∫ z, (a.2 z : ℂ) * f z ∂τ b)) := by
  have hR k := traceOfWords hn _ (hν k) (hr k)
  have hT := traceOfWords hn _ hτ ht
  obtain ⟨D,hD⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hd := (norm_nonneg _).trans (hD 0)
  let C := D * scale n (n-p)
  have hc : 0 ≤ C := mul_nonneg hd (scalePos hn _).le
  let L := mass (sumTrace τ) χ a.2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small : ∀ᶠ j in atTop, C * (mass (sumTrace τ) χ (a.1 j) - L) < ε / 3 := by
    apply ((massLimit hT.1 ha χ).sub_const L |>.const_mul C).eventually
      (gt_mem_nhds (by unfold L; rw [sub_self,mul_zero]; positivity))
  obtain ⟨j,hj⟩ := small.exists
  obtain ⟨d,hdc,ed,hsd⟩ := hs j
  have sm : ∀ᶠ i in atTop, C * (mass (sumTrace τ) χ (d.1 i) - L) < ε / 3 := by
    apply ((massLimit hT.1 hdc χ).sub_const L |>.const_mul C).eventually
      (gt_mem_nhds (by rwa [ed]))
  obtain ⟨i,hi⟩ := sm.exists
  let g := d.1 i
  have le (z) (hz : z ∈ Ω) : a.1 j z ≤ g z := by
    rw [← ed]
    exact (hdc.2.2 z hz).1.le_of_tendsto (hdc.2.2 z hz).2 i
  have aux : ∀ᶠ k in atTop, C * (mass (sumTrace (ν k)) χ g - L) < ε / 3 :=
    ((smoothMass hR hT hw (hsd i) χ).sub_const L |>.const_mul C).eventually (gt_mem_nhds hi)
  obtain ⟨ψ,hψ⟩ := smoothTestMul (hsd i) f
  have lim : Tendsto (fun k => ∫ z, (g z : ℂ) * f z ∂ν k b) atTop
      (𝓝 (∫ z, (g z : ℂ) * f z ∂τ b)) := by
    have h : Tendsto (fun k => action (R k) ψ (prodForm b)) atTop
        (𝓝 (action T ψ (prodForm b))) := hw _
    simp_rw [hr,ht,hψ] at h
    exact h
  filter_upwards [aux,Metric.tendsto_nhds.mp lim (ε/3) (by positivity),eventually_ge_atTop j]
    with k hk hk' hkj
  have e₁ := estimate hn (hν k) (term ha k) (term hdc i) χ hχ
    (fun z hz => ((ha.2.2 z (χ.tsupport_subset hz)).1 hkj).trans
      (le z (χ.tsupport_subset hz))) f he hd hD b
  have e₂ := estimate hn hτ ha.2.1 (term hdc i) χ hχ
    (fun z hz => by
      obtain ⟨h,t⟩ := ha.2.2 z (χ.tsupport_subset hz)
      exact (h.le_of_tendsto t j).trans (le z (χ.tsupport_subset hz))) f he hd hD b
  have h₁ := lt_of_le_of_lt (e₁.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (hl k) _) hc)) hk
  rw [dist_comm] at h₁
  exact lt_of_le_of_lt (dist_triangle4 _ _ _ _) (by
    have h₂ := lt_of_le_of_lt e₂ hi
    exact lt_of_lt_of_le (add_lt_add (add_lt_add h₁ hk') h₂) (by linarith))


lemma localLimit {R : ℕ → Current Ω}
    (h : ∀ x ∈ Ω, ∃ U : Opens (Cn n), x ∈ U ∧
      ∀ φ : TestForm Ω, testSupport φ ⊆ U → Tendsto (fun k => R k φ) atTop (𝓝 (T φ))) :
    weakCurrentLimit R atTop T := by
  intro φ
  let P := fun K : Set (Cn n) => ∃ U : Opens (Cn n), K ⊆ U ∧
    ∀ ψ : TestForm Ω, testSupport ψ ⊆ U → Tendsto (fun k => R k ψ) atTop (𝓝 (T ψ))
  suffices P (testSupport φ) by
    obtain ⟨U,hu,hU⟩ := this
    exact hU φ hu
  apply (compactSupport φ).induction_on (p := P)
  · refine ⟨⊥,Set.empty_subset _,fun ψ hs => ?_⟩
    have e : ψ = 0 := by
      funext I J
      ext z
      exact outside (fun hz => hs hz) I J
    simp [e]
  · rintro s t hst ⟨U,hu,hU⟩
    exact ⟨U,hst.trans hu,hU⟩
  · rintro s t ⟨U,hu,hU⟩ ⟨V,hv,hV⟩
    refine ⟨U ⊔ V,Set.union_subset_union hu hv,fun ψ hs => ?_⟩
    have sub : testSupport ψ \ (V : Set _) ⊆ U := fun z hz =>
      (show z ∈ (U : Set _) ∪ V from hs hz.1).resolve_right hz.2
    obtain ⟨L,hL,h1,h2⟩ := exists_compact_between ((compactSupport ψ).diff V.isOpen) U.isOpen sub
    obtain ⟨χ,_,he⟩ := PositiveMeasure.cutoff hL h2
    let θ := scaleTest χ χ.contDiff ψ
    have left : testSupport θ ⊆ U := by
      refine Set.iUnion_subset fun I => Set.iUnion_subset fun J => ?_
      apply closure_minimal _ (isClosed_tsupport χ) |>.trans χ.tsupport_subset
      intro z hz
      apply subset_tsupport
      intro e
      exact hz (by simp [θ,scale_apply,e])
    have right : testSupport (ψ - θ) ⊆ V := by
      refine Set.iUnion_subset fun I => Set.iUnion_subset fun J => ?_
      have sub' : testSupport ψ \ interior L ⊆ V := fun z hz => by
        by_contra e
        exact hz.2 (h1 ⟨hz.1,e⟩)
      refine (closure_minimal ?_ ((compactSupport ψ).isClosed.inter isOpen_interior.isClosed_compl)).trans sub'
      intro z hz
      change ψ I J z - θ I J z ≠ 0 at hz
      constructor
      · by_contra e
        exact hz (by simp [θ,scale_apply,outside e I J])
      intro e
      exact hz (by simp [θ,scale_apply,he z (interior_subset e)])
    simpa using (hV _ right).add (hU _ left)
  intro x hx
  obtain ⟨U,hx,hU⟩ := h x (supportSub φ hx)
  exact ⟨U,mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hx),U,Set.Subset.rfl,hU⟩


def extendForm (h : V ≤ Ω) : TestForm V →L[ℂ] TestForm Ω where
  toFun φ I J := ⟨φ I J,(φ I J).contDiff,(φ I J).hasCompactSupport,
    (φ I J).tsupport_subset.trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_pi
    intro I
    apply continuous_pi
    intro J
    convert ((TestFunction.monoCLM ℂ : SmoothTest V ℂ →L[ℂ] SmoothTest Ω ℂ).comp
      (proj I J)).continuous using 1
    funext φ
    ext z
    change φ I J z = (TestFunction.monoCLM ℂ (φ I J) : SmoothTest Ω ℂ) z
    simp [h]

open FormCalculus in
lemma restriction (h : V ≤ Ω) (ht : PositiveCurrent p T) (hc : ClosedCurrent T) :
    ∃ Q : Current V, PositiveCurrent p Q ∧ ClosedCurrent Q ∧ RestrictsCurrent T Q := by
  let Q := T.comp (extendForm h)
  have e : RestrictsCurrent T Q := by
    intro φ ψ he
    change T (extendForm h φ) = _
    congr 1
    funext I J
    ext z
    exact (congrFun (congrFun (he z) I) J).symm
  refine ⟨Q,⟨⟨ht.1.1,ht.1.2.1,?_⟩,?_⟩,?_,e⟩
  · intro φ
    rw [e φ _ (fun z => show testAt (extendForm h φ) z = _ from rfl),ht.1.2.2]
    symm
    apply e
    intro z
    funext I J
    simp only [testAt,typePart]
    split <;> rfl
  · intro φ hφ
    apply ht.2 (extendForm h φ)
    constructor
    · intro I J hn
      exact hφ.1 I J (fun eq => hn (by ext z; change φ I J z = _; rw [eq]; rfl))
    intro z hz
    by_cases hz' : z ∈ V
    · exact hφ.2 z hz'
    refine ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    funext I J
    rw [Fintype.sum_empty]
    exact outside (fun hz => hz' (supportSub φ hz)) I J
  intro φ
  rw [← splitD,e _ (testD (extendForm h φ)) _,splitD,hc]
  intro z
  have h₁ : localRep ⊤ (realize φ) φ := fun _ _ _ _ => rfl
  have h₂ : localRep ⊤ (realize φ) (extendForm h φ) := fun _ _ _ _ => rfl
  rw [splitD,splitD,delP,delP,barB',barB']
  funext I J
  exact (h₂.d I J (show z ∈ (⊤ : Opens (Cn n)) from trivial)).symm.trans
    (h₁.d I J trivial)

variable {U : Opens (Cn n)} {Q N : Current V} {C : ℝ}

lemma supportEq {φ : TestForm Ω} {ψ : TestForm V} (e : ∀ z, testAt φ z = testAt ψ z) :
    testSupport φ = testSupport ψ := by
  have h : FormCalculus.realize φ = FormCalculus.realize ψ := by
    funext I J z
    exact congrFun (congrFun (e z) I) J
  exact congrArg (fun f : FunctionForm n => ⋃ I, ⋃ J, tsupport (f I J)) h

def inside (φ : TestForm Ω) (hs : testSupport φ ⊆ U) : TestForm U :=
  fun I J => ⟨φ I J,(φ I J).contDiff,(φ I J).hasCompactSupport,
    fun _ hz => hs (Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion.mpr ⟨J,hz⟩⟩)⟩

def Agree (U : Opens (Cn n)) (T : Current Ω) (Q : Current V) : Prop :=
  ∀ (φ : TestForm Ω) (ψ : TestForm V), testSupport φ ⊆ U →
    (∀ z, testAt φ z = testAt ψ z) → T φ = Q ψ

lemma shiftWeight (h : Agree U T Q) (hu : BoundedPSH Ω u) (he : ∀ z ∈ U, v z = u z - C)
    (hm : PotentialProduct u T M) (hn : PotentialProduct v Q N)
    (φ : TestForm Ω) (ψ : TestForm V) (hs : testSupport φ ⊆ U)
    (e : ∀ z, testAt φ z = testAt ψ z) :
    N ψ = M φ - (C : ℂ) * T φ := by
  obtain ⟨g,hg,-⟩ := approx (compactSupport φ) (supportSub φ) hu
  let f := fun k z => g k z - C
  have hf : ApproxOn (testSupport ψ) v f := by
    rw [← supportEq e]
    obtain ⟨B,hB⟩ := hg.2.1
    refine ⟨fun k => (hg.1 k).sub contDiff_const,
      ⟨B + |C|,fun k z hz => (abs_sub _ _).trans (add_le_add_left (hB k z hz) _)⟩,?_⟩
    intro z hz
    rw [he z (hs hz)]
    exact (hg.2.2 z hz).sub_const C
  refine tendsto_nhds_unique (hn.2 ψ f hf) (((hm.2 φ g hg).sub_const ((C:ℂ)*T φ)).congr ?_)
  intro k
  change T _ - (C:ℂ) • T φ = _
  rw [← map_smul,← map_sub]
  apply h
  · refine Set.iUnion_subset fun I => Set.iUnion_subset fun J =>
      (closure_minimal ?_ (compactSupport φ).isClosed).trans hs
    intro z hz
    by_contra he'
    exact hz (by simp [scale_apply,outside he' I J])
  intro z
  funext I J
  change scaleTest (g k) (hg.1 k) φ I J z - (C:ℂ) * φ I J z = scaleTest (f k) (hf.1 k) ψ I J z
  rw [scale_apply,scale_apply,show f k z = g k z - C from rfl,Complex.ofReal_sub,sub_mul]
  rw [show φ I J z = ψ I J z from congrFun (congrFun (e z) I) J]

lemma shiftList (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (h : RestrictsCurrent T Q) {us vs : List (Cn n → ℝ)}
    (hp : p + us.length ≤ n) (hu : ∀ b ∈ us, BoundedPSH Ω b)
    (he : List.Forall₂ (fun u v => ∀ z ∈ U, v z = u z - C) us vs)
    (hs : RecursiveProduct T us S) (hr : RecursiveProduct Q vs N) : Agree U S N := by
  induction he generalizing S N with
  | nil =>
    rw [RecursiveProduct] at hs hr
    subst S N
    exact fun φ ψ _ e => (h ψ φ e).symm
  | @cons u v us vs eq _ ih =>
    rw [RecursiveProduct] at hs hr
    obtain ⟨R,A,hR,hA,eA⟩ := hs
    obtain ⟨P,B,hP,hB,eB⟩ := hr
    have hp' : p + us.length ≤ n := by simp only [List.length_cons] at hp; omega
    have hu' := fun b hb => hu b (List.mem_cons_of_mem u hb)
    have cl := ((recursiveExists hn ht hc us hp' hu').2 R hR).2
    intro φ ψ hφ e
    have sub : testSupport (dd φ) ⊆ U := by
      rw [supportEq (φ := dd φ) (ψ := dd (inside φ hφ)) (ddNatural (fun _ => rfl))]
      exact supportSub _
    have eq' := shiftWeight (ih hp' hu' hR hP) (hu u (by simp)) eq hA hB
      (dd φ) (dd ψ) sub (ddNatural e)
    have ez : R (dd φ) = 0 := by rw [dd,splitD,cl]
    rw [ez,mul_zero,sub_zero] at eq'
    rw [eA,eB]
    exact eq'.symm


abbrev seqList (us : List (PotentialSequence n)) (k : ℕ) := us.map (fun b => b.1 k)
abbrev limList (us : List (PotentialSequence n)) := us.map Prod.snd

structure Family (T : Current Ω) (p : ℕ) (us : List (PotentialSequence n))
    (a : PotentialSequence n) where
  R : ℕ → Current Ω
  W : ℕ → Current Ω
  S : Current Ω
  M : Current Ω
  recK : ∀ k, RecursiveProduct T (seqList us k) (R k)
  recL : RecursiveProduct T (limList us) S
  potK : ∀ k, PotentialProduct (a.1 k) (R k) (W k)
  potL : PotentialProduct a.2 S M
  posK : ∀ k, PositiveCurrent (p + us.length) (R k)
  posL : PositiveCurrent (p + us.length) S

variable {us : List (PotentialSequence n)}

lemma family (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hp : p + us.length ≤ n) (ha : DecreasingPSH Ω a)
    (hu : ∀ b ∈ us, DecreasingPSH Ω b) : Nonempty (Family T p us a) := by
  have hk (k) := existsData hn ht hc (us := seqList us k) (by simpa [seqList])
    (by
      intro u h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact term (hu b hb) k) (term ha k)
  choose R W hr hw pos cl using hk
  obtain ⟨S,M,hs,hm,hpos,_⟩ := existsData hn ht hc (us := limList us) (by simpa [limList])
    (by
      intro u h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact (hu b hb).2.1) ha.2.1
  exact ⟨R,W,S,M,hr,hs,hw,hm,by simpa [seqList] using pos,by simpa [limList] using hpos⟩

def Unweighted (n p q : ℕ) : Prop :=
  ∀ {Ω : Opens (Cn n)} {T : Current Ω}, PositiveCurrent p T → ClosedCurrent T →
    ∀ {us : List (PotentialSequence n)} {a}, us.length = q → DecreasingPSH Ω a →
    (∀ b ∈ us, DecreasingPSH Ω b) → ∀ F : Family T p us a, weakCurrentLimit F.R atTop F.S

def Prepared (Ω : Opens (Cn n)) (B K : Set (Cn n)) (h : Cn n → ℝ)
    (a : PotentialSequence n) : Prop :=
  DecreasingPSH Ω a ∧ (∀ k, SmoothAbove Ω (a.1 k)) ∧
    ∀ k, CollarPair Ω B K h a.2 (a.1 k)

lemma preparedLimit (collar : Expected.collarIntegral)
    (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hp : p + us.length ≤ n) {B K : Set (Cn n)} {h : Cn n → ℝ}
    (hb : IsOpen B) (hbc : IsCompact (closure B)) (hbo : closure B ⊆ Ω)
    (hk : IsCompact K) (hkb : K ⊆ B)
    (ha : Prepared Ω B K h a) (hu : ∀ b ∈ us, Prepared Ω B K h b)
    (F : Family T p us a) (hw : weakCurrentLimit F.R atTop F.S)
    (φ : TestForm Ω) (hφ : testSupport φ ⊆ K) :
    Tendsto (fun k => F.W k φ) atTop (𝓝 (F.M φ)) := by
  choose ν hν hr using fun k => wordMeasure (F.posK k)
  choose τ hτ hs using wordMeasure F.posL
  have hR k := traceOfWords hn _ (hν k) (hr k)
  have hS := traceOfWords hn _ hτ hs
  let V : Opens (Cn n) := ⟨B,hb⟩
  have sub : V ≤ Ω := Set.Subset.trans subset_closure hbo
  obtain ⟨χ,hχ,he⟩ := PositiveMeasure.cutoff (U := V) hk hkb
  let f := D04.extend sub χ
  have hl (k) : mass (sumTrace τ) f a.2 ≤ mass (sumTrace (ν k)) f (a.1 k) := by
    refine layerBound hS.1 (hR k).1 ha.1.2.1 (term ha.1 k) hb hbc hbo hkb f hχ he
      χ.tsupport_subset ?_
    intro A ho hka hab
    have mono {u v} (e : CollarPair Ω B K h u v) : CollarPair Ω A K h u v := by
      obtain ⟨h₁,h₂,e₁,e₂,l,g,hg,htg⟩ := e
      have sub' := Set.sdiff_subset_sdiff_left (t := K) hab
      exact ⟨h₁,h₂,e₁.mono sub',e₂.mono sub',fun z hz => l z (hab hz),g,
        fun i => ⟨(hg i).1,(hg i).2.1,(hg i).2.2.mono sub'⟩,fun z hz => htg z (hab hz)⟩
    refine collar hn ht hc A K ho (hbc.of_isClosed_subset isClosed_closure (closure_mono hab))
      ((closure_mono hab).trans hbo) hk hka h _ _ (mono (ha.2.2 k))
      (limList us) (seqList us k) ?_ (by simpa [limList]) _ _ F.recL (F.recK k)
      _ _ (by simpa [limList] using hS) (by simpa [seqList] using hR k)
    rw [limList,seqList,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun b hbu => mono ((hu b hbu).2.2 k)
  simp_rw [fun k => D04.potentialEval (F.posK k) (term ha.1 k) (F.potK k) (hν k) (hr k) φ,
    D04.potentialEval F.posL ha.1.2.1 F.potL hτ hs φ,expansion]
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
    tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul ?_
  exact wordLimit hn hν hτ hr hs hw ha.1 ha.2.1 f (fun z => (hχ z).1) hl (φ I J)
    (fun z hz => he z (hφ (Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion.mpr ⟨J,hz⟩⟩))) b


def transform (f : (Cn n → ℝ) → Cn n → ℝ) (a : PotentialSequence n) :
    PotentialSequence n := (fun k => f (a.1 k), f a.2)

lemma prepare (x : Cn n) (hx : x ∈ Ω) (hu : ∀ b ∈ us, DecreasingPSH Ω b) :
    ∃ (V U : Opens (Cn n)) (B K : Set (Cn n)) (h : Cn n → ℝ) (C : ℝ)
      (f : (Cn n → ℝ) → Cn n → ℝ),
      V ≤ Ω ∧ x ∈ U ∧ (U : Set _) ⊆ K ∧ IsOpen B ∧ IsCompact (closure B) ∧ closure B ⊆ V ∧
      IsCompact K ∧ K ⊆ B ∧ ∀ b ∈ us, Prepared V B K h (transform f b) ∧
        (∀ z ∈ U, f b.2 z = b.2 z - C) ∧ ∀ k z, z ∈ U → f (b.1 k) z = b.1 k z - C := by
  obtain ⟨R,hR,hreg⟩ := (eventually_mem_nhdsWithin.and
    (Regularization.small Ω.isOpen (isCompact_singleton (x := x)) (Set.singleton_subset_iff.mpr hx))).exists
  change 0 < R at hR
  have sub := Regularization.region_ball (hreg (Set.mem_singleton x))
  have d (i) := hu (us.get i) (List.get_mem _ _)
  obtain ⟨C,M,A,s,t,W,hm,_,hrs,hst,htr,hW,hsub,hw,rest⟩ :=
    clipPotentials x (R/2) R Ω.isOpen (half_pos hR) (half_lt_self hR) sub
      (fun i => (us.get i).1) (fun i => (us.get i).2)
      (fun i => (d i).1) (fun i => (d i).2.1.1) (fun i => (d i).2.1.2) (fun i => (d i).2.2)
  let h := fun z => A * (euclideanDist z x ^ 2 - R ^ 2)
  let f := fun (b : Cn n → ℝ) z => max (b z - C) (h z)
  let V : Opens (Cn n) := ⟨W,hW⟩
  have hd : Continuous (fun z => euclideanDist z x) :=
    Radial.len_cont.comp (continuous_id.sub continuous_const)
  let U : Opens (Cn n) := ⟨euclideanBall x s,isOpen_lt hd continuous_const⟩
  let B := euclideanBall x R
  let K := euclideanClosedBall x t
  have hk := Radial.compact x hR.le
  have hcl : closure B ⊆ euclideanClosedBall x R :=
    closure_minimal (fun z hz => show euclideanDist z x ≤ R from le_of_lt hz) hk.isClosed
  have hBV : B ⊆ V := Set.Subset.trans subset_closure (hcl.trans hsub)
  have hs : 0 < s := (half_pos hR).trans hrs
  refine ⟨V,U,B,K,h,C,f,hw,?_,fun z hz => (lt_trans hz hst).le,isOpen_lt hd continuous_const,
    hk.of_isClosed_subset isClosed_closure hcl,hcl.trans hsub,
    Radial.compact x (hs.trans hst).le,fun z hz => lt_of_le_of_lt hz htr,?_⟩
  · change euclideanLength (x-x) < s
    simpa [euclideanLength] using hs
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  obtain ⟨hh,_,lim,prop⟩ := rest
  let b := us.get i
  have lim' : DecreasingPSH V (transform f b) := by
    refine ⟨fun k => (prop i _ (.inr ⟨k,rfl⟩)).2.1,
      ⟨(prop i _ (.inl rfl)).2.1,?_⟩,lim i⟩
    intro L hl hL
    obtain ⟨D,hD⟩ := hl.exists_bound_of_continuousOn hh.continuous.continuousOn
    refine ⟨max M D,fun z hz => ?_⟩
    have bounds' := (prop i _ (.inl rfl)).1 z (hL hz)
    change |max (b.2 z - C) (h z)| ≤ _
    refine abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      (bounds'.1.trans (le_max_left _ _)),max_le ?_ ?_⟩
    · exact bounds'.2.trans ((by linarith : (-1:ℝ) ≤ M).trans (le_max_left _ _))
    exact (le_abs_self _).trans ((hD z hz).trans (le_max_right _ _))
  refine ⟨⟨lim',?_,?_⟩,(prop i _ (.inl rfl)).2.2.1,
    fun k => (prop i _ (.inr ⟨k,rfl⟩)).2.2.1⟩
  · intro k
    obtain ⟨g,hg,hl⟩ := (prop i _ (.inr ⟨k,rfl⟩)).2.2.2.2
    exact ⟨(g,f (b.1 k)),⟨fun j => (hg j).2,term lim' k,
      fun z hz => ⟨(hl z hz).1,(hl z hz).2.1⟩⟩,rfl,fun j => (hg j).1⟩
  intro k
  obtain ⟨_,_,_,ec,g,hg,hl⟩ := prop i _ (.inr ⟨k,rfl⟩)
  have far (z) (hz : z ∈ B \ K) : t < euclideanDist z x := lt_of_not_ge hz.2
  refine ⟨lim'.2.1,term lim' k,fun z hz =>
    (prop i _ (.inl rfl)).2.2.2.1 z (hBV hz.1) (far z hz),
    fun z hz => ec z (hBV hz.1) (far z hz),?_,g,?_,?_⟩
  · intro z hz
    exact (lim i z (hBV hz)).1.le_of_tendsto (lim i z (hBV hz)).2 k
  · intro j
    refine ⟨⟨(hg j).2,?_⟩,(hg j).1,fun z hz =>
      ((hl z (hBV hz.1)).2.2 j).2 (far z hz)⟩
    intro L hL hS
    exact hL.exists_bound_of_continuousOn ((hg j).1.continuousOn.mono hS)
  exact fun z hz => ⟨(hl z (hBV hz)).1,(hl z (hBV hz)).2.1⟩


/- Clip on a neighborhood of a closed ball, then transfer convergence back
   on the inner ball. Only the undifferentiated weight needs a correction. -/
lemma upgrade (collar : Expected.collarIntegral)
    (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hp : p + us.length ≤ n) (ha : DecreasingPSH Ω a) (hu : ∀ b ∈ us, DecreasingPSH Ω b)
    (ih : Unweighted n p us.length) (F : Family T p us a) : weakCurrentLimit F.W atTop F.M := by
  have hw := ih ht hc rfl ha hu F
  apply localLimit
  intro x hx
  obtain ⟨V,U,B,K,h,C,f,hv,hx',huk,hb,hbc,hbo,hk,hkb,good⟩ :=
    prepare (us := a :: us) x hx (by simpa using And.intro ha hu)
  obtain ⟨Q,hQ,hcl,hr⟩ := restriction hv ht hc
  let vs := us.map (transform f)
  have len : vs.length = us.length := List.length_map _
  have hp' : p + vs.length ≤ n := by rwa [len]
  have good' b hb := good b (List.mem_cons_of_mem a hb)
  have ga := good a (by simp)
  have gv : ∀ b ∈ vs, Prepared V B K h b := by
    intro b hmem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hmem
    exact (good' d hd).1
  have hd := fun b hb => (gv b hb).1
  obtain ⟨G⟩ := family hn hQ hcl hp' ga.1.1 hd
  have hw' := ih hQ hcl len ga.1.1 hd G
  refine ⟨U,hx',fun φ hφ => ?_⟩
  let ψ : TestForm V := inside φ (U := V)
    (hφ.trans (huk.trans (hkb.trans (Set.Subset.trans subset_closure hbo))))
  have e : ∀ z, testAt φ z = testAt ψ z := fun _ => rfl
  have sub : testSupport ψ ⊆ K := by rw [← supportEq e]; exact hφ.trans huk
  have conv := preparedLimit collar hn hQ hcl hp' hb hbc hbo hk hkb ga.1 gv G hw' ψ sub
  have E (k) : G.W k ψ = F.W k φ - (C:ℂ) * F.R k φ := by
    refine shiftWeight (shiftList (C := C) hn ht hc hr (by simpa [seqList]) ?_ ?_ (F.recK k) (G.recK k))
      (term ha k) (ga.2.2 k) (F.potK k) (G.potK k) φ ψ hφ e
    · intro u hmem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hmem
      exact term (hu b hb) k
    unfold seqList vs
    rw [List.map_map,List.forall₂_map_left_iff,
      List.forall₂_map_right_iff,List.forall₂_same]
    exact fun b hb => (good' b hb).2.2 k
  have E' : G.M ψ = F.M φ - (C:ℂ) * F.S φ := by
    refine shiftWeight (shiftList (C := C) hn ht hc hr (by simpa [limList]) ?_ ?_ F.recL G.recL)
      ha.2.1 ga.2.1 F.potL G.potL φ ψ hφ e
    · intro u hmem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hmem
      exact (hu b hb).2.1
    unfold limList vs
    rw [List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun b hb => (good' b hb).2.1
  simpa only [E,E',sub_add_cancel] using conv.add ((hw φ).const_mul (C:ℂ))


lemma recAction (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    {vs : List (Cn n → ℝ)} (hp : p + vs.length ≤ n) (hu : ∀ b ∈ vs, BoundedPSH Ω b)
    (hv : BoundedPSH Ω v) {R : Current Ω} (hr : RecursiveProduct T vs R)
    (hm : PotentialProduct v R M) (hs : RecursiveProduct T (v :: vs) S) (φ : TestForm Ω) :
    S φ = M (dd φ) := by
  rw [RecursiveProduct] at hs
  obtain ⟨P,A,hP,hA,e⟩ := hs
  have eq := (recursiveExists hn ht hc vs hp hu).1.unique hP hr
  subst P
  rw [potentialUnique hv hA hm] at e
  exact e φ

lemma unweighted (collar : Expected.collarIntegral) (hn : 1 ≤ n) (q : ℕ)
    (hp : p + q ≤ n) : Unweighted n p q := by
  induction q with
  | zero =>
    intro Ω T ht hc us a len ha hu F φ
    obtain rfl := List.eq_nil_of_length_eq_zero len
    have e (k) : F.R k = T := F.recK k
    have e' : F.S = T := F.recL
    simp [e,e']
  | succ q ih =>
    intro Ω T ht hc us a len ha hu F φ
    cases us with
    | nil => simp at len
    | cons b us =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      subst q
      have hb := hu b (by simp)
      have hd := fun c h => hu c (List.mem_cons_of_mem b h)
      have hp' : p + us.length ≤ n := by omega
      obtain ⟨G⟩ := family hn ht hc hp' hb hd
      have lim := upgrade collar hn ht hc hp' hb hd (ih hp') G
      have e (k) : F.R k φ = G.W k (dd φ) := by
        refine recAction hn ht hc (by simpa [seqList]) ?_ (term hb k)
          (G.recK k) (G.potK k) (F.recK k) φ
        intro u h
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
        exact term (hd c hc) k
      have e' : F.S φ = G.M (dd φ) := by
        refine recAction hn ht hc (by simpa [limList]) ?_ hb.2.1 G.recL G.potL F.recL φ
        intro u h
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
        exact (hd c hc).2.1
      simp_rw [e,e']
      exact lim (dd φ)

theorem weightedConvergence_conditional (collar : Expected.collarIntegral) :
    Expected.weightedConvergence := by
  intro n hn Ω p T ht hc a us hp ha hu
  obtain ⟨F⟩ := family hn ht hc hp ha hu
  have ih : Unweighted n p us.length := unweighted collar hn us.length hp
  exact ⟨F.R,F.W,F.S,F.M,F.recK,F.recL,F.potK,F.potL,ih ht hc rfl ha hu F,
    upgrade collar hn ht hc hp ha hu ih F⟩

end FourVolumes.AN05.BedfordTaylor

theorem _root_.«FourVolumes».«AN05».«BedfordTaylor».«weightedConvergence» : _root_.«FourVolumes».«AN05».«Expected».«weightedConvergence» :=
  @_root_.«FourVolumes».«AN05».«BedfordTaylor».«weightedConvergence_conditional» (@_root_.«FourVolumes».«AN05».«Collar».«integral»)
