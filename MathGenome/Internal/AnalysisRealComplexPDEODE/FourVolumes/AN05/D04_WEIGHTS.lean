import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_WEIGHTS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RecursiveProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHComposition
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_MONOTONE
noncomputable section
open TopologicalSpace Filter MeasureTheory
open scoped Topology ContDiff
namespace FourVolumes.AN05.BedfordTaylor
open Recursive CoefficientMass StrongCone
variable {n m p : ℕ} {Ω : Opens (Cn n)}
local notation "E" => Fin m → ℝ

private def Good (f : E → ℝ) := ConvexOn ℝ Set.univ f ∧ Monotone f

private lemma Good.cont {f : E → ℝ} (h : Good f) : Continuous f :=
  continuousOn_univ.mp (h.1.continuousOn isOpen_univ)

private lemma Good.plus {f g : E → ℝ} (h : Good f) (k : Good g) : Good (f + g) :=
  ⟨h.1.add k.1, h.2.add k.2⟩

private lemma Good.join {f g : E → ℝ} (h : Good f) (k : Good g) : Good (f ⊔ g) :=
  ⟨h.1.sup k.1, fun _ _ e => max_le_max (h.2 e) (k.2 e)⟩

private lemma constGood (b : ℝ) : Good (fun _ : E => b) :=
  ⟨convexOn_const _ (convex_univ), fun _ _ _ => le_rfl⟩

private lemma linearGood (i : Fin m) (c : ℝ) (hc : 0 ≤ c) :
    Good (fun x : E => c * x i) := by
  have h : ConvexOn ℝ Set.univ (fun x : E => x i) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  exact ⟨h.smul hc, fun _ _ e => mul_le_mul_of_nonneg_left (e i) hc⟩

private lemma approximate (K : Set (Fin m → ℝ)) (hk : IsCompact K)
    (F : E → ℝ) (hf : Continuous F) {δ : ℝ} (hd : 0 < δ) :
    ∃ g h : E → ℝ, Good g ∧ Good h ∧ ∀ x ∈ K, |F x - (g x - h x)| < δ := by
  let := isCompact_iff_compactSpace.mp hk
  let L : Set C(K,ℝ) := {u | ∃ g h : E → ℝ, Good g ∧ Good h ∧ ∀ x : K, u x = g x - h x}
  have constant (b : ℝ) : ContinuousMap.const K b ∈ L :=
    ⟨_,_,constGood b,constGood 0, fun x => (sub_zero b).symm⟩
  have neg : ∀ u ∈ L, -u ∈ L := by
    rintro u ⟨g,h,hg,hh,e⟩
    exact ⟨h,g,hh,hg,fun x => by simp [e]⟩
  have sup : ∀ u ∈ L, ∀ v ∈ L, u ⊔ v ∈ L := by
    rintro u ⟨g,h,hg,hh,e⟩ v ⟨a,b,ha,hb,d⟩
    refine ⟨_,_,(hg.plus hb).join (ha.plus hh),hh.plus hb,fun x => ?_⟩
    change max (u x) (v x) = max (g x + b x) (a x + h x) - (h x + b x)
    rw [e,d,← max_sub_sub_right]
    congr 1 <;> ring
  have inf : ∀ u ∈ L, ∀ v ∈ L, u ⊓ v ∈ L := by
    intro u hu v hv
    simpa only [neg_sup, neg_neg] using neg _ (sup _ (neg _ hu) _ (neg _ hv))
  have sep : L.SeparatesPointsStrongly := by
    intro v x y
    by_cases e : x = y
    · subst y
      exact ⟨_,constant (v x),rfl,rfl⟩
    obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! he
      exact e (Subtype.ext (funext he))
    let c := (v x - v y) / (x.val i - y.val i)
    let b := v x - c * x.val i
    let u : C(K,ℝ) := ⟨fun z => b + c * z.val i, continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))⟩
    refine ⟨u,⟨_,_,(constGood b).plus (linearGood i (max c 0) (le_max_right _ _)),
      linearGood i (max (-c) 0) (le_max_right _ _),?_⟩,?_,?_⟩
    · intro z
      change b + c * z.val i = b + max c 0 * z.val i - max (-c) 0 * z.val i
      rcases le_total c 0 with h|h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · exact sub_add_cancel _ _
    · have hc : c * (x.val i - y.val i) = v x - v y := div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
      change v x - c * x.val i + c * y.val i = v y
      linarith
  let f : C(K,ℝ) := ⟨_,hf.comp continuous_subtype_val⟩
  have mem : f ∈ closure L := by
    rw [ContinuousMap.sublattice_closure_eq_top L ⟨_,constant 0⟩ inf sup sep]
    trivial
  obtain ⟨u,⟨g,h,hg,hh,e⟩,hu⟩ := Metric.mem_closure_iff.mp mem δ hd
  refine ⟨g,h,hg,hh,fun x hx => ?_⟩
  have w := (ContinuousMap.dist_lt_iff hd).mp hu ⟨x,hx⟩
  rw [Real.dist_eq,e] at w
  exact w

private lemma box {a : Fin m → PotentialSequence n} (ha : ∀ i, DecreasingPSH Ω (a i))
    {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ L : Set (Fin m → ℝ), IsCompact L ∧ ∀ z ∈ K,
      (fun i => (a i).2 z) ∈ L ∧ ∀ k, (fun i => (a i).1 k z) ∈ L := by
  choose B hB using fun i => bounds (ha i) hk hs
  refine ⟨Set.Icc (-B) B, isCompact_Icc, fun z hz => ?_⟩
  have mem (k : ℕ) : (fun i => (a i).1 k z) ∈ Set.Icc (-B) B :=
    ⟨fun i => (abs_le.mp (hB i k z hz)).1, fun i => (abs_le.mp (hB i k z hz)).2⟩
  exact ⟨isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mpr fun i => ((ha i).2.2 z (hs hz)).2)
    (Eventually.of_forall mem), mem⟩

private lemma composedBorel {u : Cn n → Fin m → ℝ}
    (hu : ∀ i, BoundedPSH Ω (fun z => u z i)) {F : E → ℝ} (hf : Continuous F) :
    LocallyBoundedBorel Ω (fun z => ↑(F (u z))) := by
  constructor
  · apply Complex.continuous_ofReal.measurable.comp
    apply hf.measurable.comp
    exact Measurable.of_eval fun i =>
      (Complex.continuous_re.measurable.comp (borel (hu i)).1)
  intro K hk hs
  choose B hB using fun i => (hu i).2 K hk hs
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C,fun z hz => ?_⟩
  rw [Complex.norm_real]
  exact hC _ ⟨fun i => (abs_le.mp (hB i z hz)).1,fun i => (abs_le.mp (hB i z hz)).2⟩

private lemma composeGood {u : Cn n → Fin m → ℝ}
    (hu : ∀ i, BoundedPSH Ω (fun z => u z i)) {F : E → ℝ} (hf : Good F) :
    BoundedPSH Ω (fun z => F (u z)) := by
  constructor
  · refine PSHComposition.pshConvexComposition u F Ω.isOpen (fun i => (hu i).1) ?_ hf.1 ?_
    · intro z hz
      obtain ⟨K,hk,hzK,hs⟩ := exists_compact_between (isCompact_singleton (x := z))
        Ω.isOpen (Set.singleton_subset_iff.mpr hz)
      choose B hB using fun i => (hu i).2 K hk hs
      obtain ⟨C,hC⟩ := Finite.bddAbove_range B
      refine ⟨max C 0,?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
        (hzK (Set.mem_singleton _)))] with w hw
      exact (pi_norm_le_iff_of_nonneg (le_max_right C 0)).mpr fun i =>
        le_max_of_le_left ((hB i w hw).trans (hC (Set.mem_range_self i)))
    · intro i x y h e
      apply hf.2
      intro j
      by_cases hj : j = i
      · subst j; exact h
      exact (e j hj).le
  · intro K hk hs
    obtain ⟨C,hC⟩ := (composedBorel (u := u) hu hf.cont).2 K hk hs
    exact ⟨C,fun z hz => by simpa using hC z hz⟩

private lemma decreasing {a : Fin m → PotentialSequence n} (ha : ∀ i, DecreasingPSH Ω (a i))
    {F : E → ℝ} (hf : Good F) :
    DecreasingPSH Ω (fun k z => F (fun i => (a i).1 k z),fun z => F (fun i => (a i).2 z)) := by
  refine ⟨fun k => (composeGood (u := fun z i => (a i).1 k z)
    (fun i => term (ha i) k) hf).1, composeGood (u := fun z i => (a i).2 z)
      (fun i => (ha i).2.1) hf, fun z hz => ⟨?_,?_⟩⟩
  · exact fun _ _ e => hf.2 fun i => ((ha i).2.2 z hz).1 e
  · exact hf.cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i => ((ha i).2.2 z hz).2)

private lemma scalarEval {T M : Current Ω} {u : Cn n → ℝ} (hu : BoundedPSH Ω u)
    (hm : PotentialProduct u T M) {μ : Measure (Cn n)} (hμ : RadonOn Ω μ)
    {α : Form n} (hw : ∀ f : SmoothTest Ω ℂ, action T f α = ∫ z, f z ∂μ)
    (φ : SmoothTest Ω ℂ) :
    M (constantTest α φ) = ∫ z, (u z : ℂ) * φ z ∂μ := by
  let ψ := constantTest α φ
  obtain ⟨g,hg,-⟩ := approx ((compactSupport ψ).union φ.hasCompactSupport)
    (Set.union_subset (supportSub ψ) φ.tsupport_subset) hu
  obtain ⟨B,hB⟩ := hg.2.1
  have h := hm.2 ψ g (approxMono hg Set.subset_union_left)
  let f (k : ℕ) : SmoothTest Ω ℂ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    (show ContDiff ℝ ∞ (fun z => (g k z : ℂ)) from Complex.ofRealCLM.contDiff.comp (hg.1 k)) φ
  have eq (k : ℕ) : scaleTest (g k) (hg.1 k) ψ = constantTest α (f k) := by
    funext I J
    apply TestFunction.ext
    intro z
    change (α I J * φ z) * (g k z : ℂ) = α I J * (φ z * (g k z : ℂ))
    exact mul_assoc _ _ _
  have val (k : ℕ) (z) : f k z = (g k z : ℂ) * φ z := mul_comm _ _
  apply tendsto_nhds_unique h
  simp_rw [eq,show ∀ k, T (constantTest α (f k)) = ∫ z, f k z ∂μ from fun k => hw (f k)]
  refine tendsto_integral_of_dominated_convergence (fun z => B * ‖φ z‖)
    (fun k => (f k).continuous.aestronglyMeasurable)
    ((testIntegrable hμ φ).norm.const_mul _) ?_ ?_
  · intro k
    refine Eventually.of_forall fun z => ?_
    rw [val,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hz : z ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right (hB k z (Or.inr hz)) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hz]
  refine Eventually.of_forall fun z => ?_
  simp_rw [val]
  by_cases hz : z ∈ tsupport φ
  · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.2.2 z (Or.inr hz))).mul
      tendsto_const_nhds
  simp [image_eq_zero_of_notMem_tsupport hz]

private lemma massBound {μ : Measure (Cn n)} (hm : RadonOn Ω μ)
    (φ : SmoothTest Ω ℂ) (χ : SmoothTest Ω ℝ) (hp : ∀ z, 0 ≤ χ z)
    (he : ∀ z ∈ tsupport φ, χ z = 1) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ z, ‖φ z‖ ≤ C) :
    (∫ z, ‖φ z‖ ∂μ) ≤ C * ‖∫ z, liftReal χ z ∂μ‖ := by
  have hi := testIntegrable hm (liftReal χ)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hc)
  change _ ≤ C * RCLike.re (∫ z, liftReal χ z ∂μ)
  rw [← integral_re hi, ← integral_const_mul]
  apply integral_mono (testIntegrable hm φ).norm (hi.re.const_mul _)
  intro z
  change ‖φ z‖ ≤ C * χ z
  by_cases hz : z ∈ tsupport φ
  · rw [he z hz,mul_one]; exact hb z
  rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
  exact mul_nonneg hc (hp z)

private def evalWeight (μ : Measure (Cn n)) (φ : SmoothTest Ω ℂ)
    (u : Cn n → Fin m → ℝ) (F : E → ℝ) :=
  ∫ z, (F (u z) : ℂ) * φ z ∂μ

private lemma errorBound {μ : Measure (Cn n)} (hm : RadonOn Ω μ)
    (φ : SmoothTest Ω ℂ) (u : Cn n → Fin m → ℝ)
    (hu : ∀ i, BoundedPSH Ω (fun z => u z i))
    {F g h : E → ℝ} (hf : Continuous F) (hg : Good g) (hh : Good h)
    {δ C : ℝ} (hd : 0 < δ) (hb : (∫ z, ‖φ z‖ ∂μ) ≤ C)
    (he : ∀ z ∈ tsupport φ, |F (u z) - (g (u z) - h (u z))| < δ) :
    dist (evalWeight μ φ u F) (evalWeight μ φ u g - evalWeight μ φ u h) ≤ δ * C := by
  have hi (f : E → ℝ) (hc : Continuous f) :=
    borelInt hm (composedBorel (u := u) hu hc) φ
  unfold evalWeight
  rw [dist_eq_norm, ← integral_sub (hi g hg.cont) (hi h hh.cont),
    ← integral_sub (hi F hf) ((hi g hg.cont).sub' (hi h hh.cont))]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hd.le)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((testIntegrable hm φ).norm.const_mul δ)
  refine Eventually.of_forall fun z => ?_
  simp only [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hz : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (he z hz).le (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hz]

private def WeightedLimits (S : ℕ → Current Ω) (R : Current Ω) :=
  ∀ b : PotentialSequence n, DecreasingPSH Ω b →
    ∃ W : ℕ → Current Ω, ∃ M : Current Ω,
      (∀ k, PotentialProduct (b.1 k) (S k) (W k)) ∧ PotentialProduct b.2 R M ∧
      weakCurrentLimit W atTop M

private lemma scalarLimit {S : ℕ → Current Ω} {R : Current Ω}
    (hs : weakCurrentLimit S atTop R) (hw : WeightedLimits S R)
    {ν : ℕ → Measure (Cn n)} {μ : Measure (Cn n)} (hν : ∀ k, RadonOn Ω (ν k))
    (hμ : RadonOn Ω μ) {α : Form n}
    (hn : ∀ k, ∀ f : SmoothTest Ω ℂ, action (S k) f α = ∫ z, f z ∂ν k)
    (hm : ∀ f : SmoothTest Ω ℂ, action R f α = ∫ z, f z ∂μ)
    {a : Fin m → PotentialSequence n} (ha : ∀ i, DecreasingPSH Ω (a i))
    {F : E → ℝ} (hf : Continuous F) (φ : SmoothTest Ω ℂ) :
    Tendsto (fun k => evalWeight (ν k) φ (fun z i => (a i).1 k z) F) atTop
      (𝓝 (evalWeight μ φ (fun z i => (a i).2 z) F)) := by
  let A (k : ℕ) := evalWeight (ν k) φ (fun z i => (a i).1 k z)
  let B := evalWeight μ φ (fun z i => (a i).2 z)
  have lim (g : E → ℝ) (hg : Good g) : Tendsto (fun k => A k g) atTop (𝓝 (B g)) := by
    have hd := decreasing ha hg
    obtain ⟨W,M,hW,hM,ht⟩ := hw _ hd
    have eq (k) : W k (constantTest α φ) = A k g :=
      scalarEval (term hd k) (hW k) (hν k) (hn k) φ
    have e : M (constantTest α φ) = B g := scalarEval hd.2.1 hM hμ hm φ
    rw [← e]
    exact (ht (constantTest α φ)).congr eq
  obtain ⟨χ,hχ,he⟩ := PositiveMeasure.cutoff φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨D,hD⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let c := ‖R (constantTest α (liftReal χ))‖ + 1
  let C := (|D| + 1) * c
  have hc : 0 < C := by unfold C c; positivity
  have bound (ρ : Measure (Cn n)) (hr : RadonOn Ω ρ)
      (h : ‖∫ z, liftReal χ z ∂ρ‖ ≤ c) : (∫ z, ‖φ z‖ ∂ρ) ≤ C := by
    have hp : 0 ≤ |D| + 1 := by positivity
    exact (massBound hr φ χ (fun z => (hχ z).1) he hp
      (fun z => (hD z).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)))).trans
        (mul_le_mul_of_nonneg_left h hp)
  have hμb := bound μ hμ (by rw [← hm]; exact le_add_of_nonneg_right zero_le_one)
  have hνb : ∀ᶠ k in atTop, (∫ z, ‖φ z‖ ∂ν k) ≤ C := by
    filter_upwards [(hs (constantTest α (liftReal χ))).norm.eventually
      (gt_mem_nhds (show ‖R (constantTest α (liftReal χ))‖ < c from
        lt_add_one _))] with k hk
    apply bound _ (hν k)
    rw [← hn]
    exact hk.le
  obtain ⟨K,hK,hbox⟩ := box ha φ.hasCompactSupport φ.tsupport_subset
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 3 / C
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,h,hg,hh,e⟩ := approximate K hK F hf hd
  have eq : δ * C = ε / 3 := div_mul_cancel₀ _ hc.ne'
  have be : dist (B F) (B g - B h) ≤ δ * C := errorBound hμ φ _
    (fun i => (ha i).2.1) hf hg hh hd hμb (fun z hz => e _ (hbox z hz).1)
  filter_upwards [hνb, Metric.tendsto_nhds.mp ((lim g hg).sub (lim h hh))
    (ε/3) (by positivity)] with k hk ht
  have ae : dist (A k F) (A k g - A k h) ≤ δ * C := errorBound (hν k) φ _
    (fun i => term (ha i) k) hf hg hh hd hk (fun z hz => e _ ((hbox z hz).2 k))
  change dist (A k F) (B F) < ε
  rw [dist_comm] at be
  exact lt_of_le_of_lt (dist_triangle _ (A k g - A k h) _)
    (by linarith [dist_triangle (A k g - A k h) (B g - B h) (B F)])

private lemma borelAction {T : Current Ω} (ht : PositiveCurrent p T)
    {μ : Word n (n-p) → Measure (Cn n)} (hm : ∀ w, RadonOn Ω (μ w))
    (he : ∀ w, ∀ f : SmoothTest Ω ℂ, action T f (prodForm w) = ∫ z, f z ∂μ w)
    {u : Cn n → ℂ} (hu : LocallyBoundedBorel Ω u) :
    IsBorelProduct u T (product p μ u) := by
  refine ⟨hu,measures (p := p) μ,represents ht hm he,fun U φ hs => ?_⟩
  rw [productEval hm hu]
  exact expansionWedge hm U φ u (fun I J w => borelInt (hm w) hu _) hs

private lemma continuousLimit {S : ℕ → Current Ω} {R : Current Ω}
    (hS : ∀ k, PositiveCurrent p (S k)) (hR : PositiveCurrent p R)
    (hs : weakCurrentLimit S atTop R) (hw : WeightedLimits S R)
    {a : Fin m → PotentialSequence n} (ha : ∀ i, DecreasingPSH Ω (a i))
    {F : E → ℝ} (hf : Continuous F) :
    ∃ W : ℕ → Current Ω, ∃ M : Current Ω,
      (∀ k, IsBorelProduct (fun z => ↑(F (fun i => (a i).1 k z))) (S k) (W k)) ∧
      IsBorelProduct (fun z => ↑(F (fun i => (a i).2 z))) R M ∧
      weakCurrentLimit W atTop M := by
  choose ν hν hn using fun k => wordMeasure (hS k)
  choose μ hμ hm using wordMeasure hR
  have hb (k : ℕ) := composedBorel (u := fun z i => (a i).1 k z) (fun i => term (ha i) k) hf
  have hc := composedBorel (u := fun z i => (a i).2 z) (fun i => (ha i).2.1) hf
  refine ⟨fun k => product p (ν k) (fun z => ↑(F (fun i => (a i).1 k z))),
    product p μ (fun z => ↑(F (fun i => (a i).2 z))),
    fun k => borelAction (hS k) (hν k) (hn k) (hb k),borelAction hR hμ hm hc,?_⟩
  intro φ
  rw [productEval hμ hc]
  simp_rw [fun k => productEval (p := p) (hν k) (hb k) φ,expansion]
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
    tendsto_finsetSum _ fun w _ => tendsto_const_nhds.mul ?_
  exact scalarLimit hs hw (fun k => hν k w) (hμ w) (fun k => hn k w) (hm w) ha hf (φ I J)

/-- Lemma 10.5. Uniqueness fixes the same recursive products for all
auxiliary convex increasing weights. -/
theorem continuousWeights : Expected.continuousWeights := by
  intro n hn Ω p T ht hc us hp hu m a ha F hf
  obtain ⟨S,_,R,_,hS,hR,_,_,hs,_⟩ := decreasingContinuity hn ht hc _ us hp
    (decreasing ha (constGood 0)) hu
  have seq (k : ℕ) := recursiveExists hn ht hc (us.map (fun b => b.1 k))
    (by simpa using hp) (by
      intro u h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact term (hu b hb) k)
  have lim := recursiveExists hn ht hc (us.map Prod.snd) (by simpa using hp) (by
    intro u h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact (hu b hb).2.1)
  have hw : WeightedLimits S R := by
    intro b hb
    obtain ⟨S',W,R',M,hS',hR',hW,hM,_,hw⟩ := decreasingContinuity hn ht hc b us hp hb hu
    have e : S' = S := funext fun k => (seq k).1.unique (hS' k) (hS k)
    have d := lim.1.unique hR' hR
    subst S' R'
    exact ⟨W,M,hW,hM,hw⟩
  have ps (k) : PositiveCurrent (p + us.length) (S k) := by
    simpa using ((seq k).2 _ (hS k)).1
  have pr : PositiveCurrent (p + us.length) R := by simpa using (lim.2 _ hR).1
  obtain ⟨W,M,hW,hM,h⟩ := continuousLimit ps pr hs hw ha hf
  exact ⟨S,W,R,M,hS,hR,hW,hM,hs,h⟩

end FourVolumes.AN05.BedfordTaylor
