import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.KMSExistence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.Tomita
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.KmsDef
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D03
open Modular.Spec Star.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open Complex Filter Topology MeasureTheory ScalarStripIntegral
open scoped InnerProductSpace
open private U from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TomitaInclusion
open private adj us from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.Tomita
open private anti_inner from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {Ω : H}
  {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)

private def strip := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}
private def interiorStrip := {z : ℂ | 0 < z.im ∧ z.im < 1}
private def ker (z : ℂ) := symbol (-(I*z))
private def major (r : ℝ) := 1 + Real.exp (Real.log r)

private lemma kn (z : ℂ) (r : ℝ) : ‖ker z r‖ = Real.exp (z.im * Real.log r) := by
  simp [ker, symbol, logSymbol, Complex.norm_exp]

private lemma kb (z : ℂ) (hz : z ∈ strip) (r : ℝ) : ‖ker z r‖ ≤ major r := by
  rw [kn, major]
  rcases le_total (Real.log r) 0 with h|h
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz.1 h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h hz.2)).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma dk (δ : ℝ) (hd : 0 < δ) (z : ℂ) (ha : δ < z.im) (hb : z.im < 1-δ)
    (r : ℝ) : ‖ker z r * (-I * logSymbol r)‖ ≤ major r / δ := by
  rw [norm_mul, kn, norm_mul, norm_neg, norm_I, one_mul, logSymbol, norm_real,
    Real.norm_eq_abs, le_div_iff₀ hd, mul_assoc, mul_comm (Real.exp _)]
  let a := Real.log r
  change |a| * δ * Real.exp (z.im*a) ≤ 1 + Real.exp a
  have hl : |a| * δ ≤ Real.exp (|a| * δ) := by linarith [Real.add_one_le_exp (|a| * δ)]
  refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  rcases le_total a 0 with h|h
  · rw [abs_of_nonpos h]
    exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonneg h]
    exact (Real.exp_le_exp.mpr (show a * δ + z.im*a ≤ a by nlinarith)).trans
      (le_add_of_nonneg_left zero_le_one)

private def good (f : ℂ → ℂ) : Prop :=
  (∃ B : ℝ, ∀ z ∈ strip, ‖f z‖ ≤ B) ∧ ContinuousOn f strip ∧
    DifferentiableOn ℂ f interiorStrip

-- The derivative has an integrable majorant on every smaller closed strip.
private lemma regular (μ : Measure ℝ) (hi : Integrable major μ) :
    good (fun z => ∫ r, ker z r ∂μ) := by
  have hm (z : ℂ) : Measurable (ker z) := symbol_measurable _
  refine ⟨⟨_,fun z hz => norm_integral_le_of_norm_le hi
    (Eventually.of_forall (kb z hz))⟩, ?_, ?_⟩
  · apply continuousOn_of_dominated (fun z _ => (hm z).aestronglyMeasurable)
      (fun z hz => Eventually.of_forall (kb z hz)) hi
    exact Eventually.of_forall fun r => by unfold ker symbol; fun_prop
  intro z hz
  obtain ⟨δ,hd,ha⟩ := exists_between (lt_min hz.1 (sub_pos.mpr hz.2))
  have hs : {w : ℂ | δ < w.im ∧ w.im < 1-δ} ∈ 𝓝 z :=
    ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)).mem_nhds
        ⟨(lt_min_iff.mp ha).1, show z.im < 1-δ by linarith [(lt_min_iff.mp ha).2]⟩
  have hi' := hi.mono' (hm z).aestronglyMeasurable
    (Eventually.of_forall (kb z ⟨hz.1.le,hz.2.le⟩))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := ker)
    (F' := fun w r => ker w r * (-I * logSymbol r)) hs
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable) hi'
    ((hm z).mul (measurable_const.mul log_measurable)).aestronglyMeasurable
    (Eventually.of_forall fun r w hw => dk δ hd w hw.1 hw.2 r)
    (hi.div_const δ) ?_).2.differentiableAt.differentiableWithinAt
  filter_upwards with r
  intro w _
  simpa [ker, symbol] using (((hasDerivAt_id' w).const_mul I).neg.mul_const (logSymbol r)).cexp

private abbrev rootSym := symbol (1/2)
private lemma rsq (r : ℝ) : ‖rootSym r‖ ^ 2 = Real.exp (Real.log r) := by
  rw [rootSym, symbol, norm_exp, sq, ← Real.exp_add]
  simp [logSymbol]
  ring

private lemma topKer (t r : ℝ) :
    star (rootSym r) * (ker t r * rootSym r) = ker (t + I) r := by
  have he : star (rootSym r) = rootSym r := by
    change star rootSym r = _
    rw [rootSym, star_symbol]
    simp
  rw [he]
  unfold ker rootSym symbol
  rw [← exp_add, ← exp_add]
  congr 1
  ring_nf
  simp [I_sq]
  ring

-- Diagonal coefficients of the strip kernel are scalar spectral integrals.
-- On the upper edge truncate both square roots before taking their product.
private def diagF (x : H) (z : ℂ) := ∫ r, ker z r ∂C.measure x

private lemma diagData {x y : H} (hx : (x,y) ∈ (power C (1/2)).graph) :
    good (diagF C x) ∧ ∀ t : ℝ, diagF C x t = ⟪x,U C (-t) x⟫_ℂ ∧
      diagF C x (t+I) = ⟪y,U C (-t) y⟫_ℂ := by
  obtain ⟨v,rfl,rfl⟩ := (power C (1/2)).mem_graph_iff.mp hx
  let x := (v : H)
  let y := power C (1/2) v
  have hf := symbol_measurable (1/2)
  have hi : Integrable (fun r => ‖rootSym r‖^2) (C.measure x) :=
    unbounded_integrable_norm_sq C hf v
  have := C.finite x
  constructor
  · apply regular
    simp only [rsq] at hi
    exact (integrable_const (μ := C.measure x) (1 : ℝ)).add hi
  intro t
  have hu : U C (-t) = C.integral (ker t) := by simp [U, ker]
  rw [hu]
  refine ⟨moment C (sym_bm t) x, ?_⟩
  let a := truncation rootSym
  let b (n : ℕ) := star (a n) * (ker t * a n)
  have ha (n : ℕ) := boundedMeasurable_truncation hf n
  have hb (n : ℕ) := (ha n).star.mul ((sym_bm t).mul (ha n))
  have lim : Tendsto (fun n => ∫ r, b n r ∂C.measure x) atTop (𝓝 (diagF C x (t+I))) := by
    apply tendsto_integral_of_dominated_convergence _ (fun n => (hb n).1.aestronglyMeasurable) hi
    · intro n
      filter_upwards with r
      change ‖star (a n r) * (symbol (-(I*t)) r * a n r)‖ ≤ _
      rw [norm_mul, norm_star, norm_mul, sym_norm, one_mul, ← sq]
      unfold a truncation
      by_cases h : ‖rootSym r‖ ≤ (n : ℝ) <;> simp [h]
    · filter_upwards with r
      apply tendsto_const_nhds.congr'
      filter_upwards [truncation_eventually_eq rootSym r] with n hn
      change ker (t+I) r = star (truncation rootSym n r) * (ker t r * truncation rootSym n r)
      rw [hn, topKer]
  have ht : Tendsto (fun n => C.integral (a n) x) atTop (𝓝 y) :=
    measurableIntegral_tendsto C rootSym v
  refine tendsto_nhds_unique lim ((ht.inner (𝕜 := ℂ) (((C.integral (ker t)).continuous.tendsto y).comp ht)).congr' ?_)
  filter_upwards with n
  change ⟪C.integral (a n) x,C.integral (ker t) (C.integral (a n) x)⟫_ℂ =
    ∫ r, b n r ∂C.measure x
  unfold b a rootSym ker
  rw [moment C (hb n), C.mul _ _ (ha n).star ((sym_bm t).mul (ha n)),
    C.map_star _ (ha n), C.mul _ _ (sym_bm t) (ha n), mul_apply_eq_comp, mul_apply_eq_comp]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

private def mix (a b c d : ℂ) := (a - b - I*c + I*d) / 4

omit [CompleteSpace H] in
private lemma mix_eq (A : H →L[ℂ] H) (x y : H) :
    mix ⟪x+y,A (x+y)⟫_ℂ ⟪x-y,A (x-y)⟫_ℂ
      ⟪x+I • y,A (x+I • y)⟫_ℂ ⟪x-I • y,A (x-I • y)⟫_ℂ = ⟪x,A y⟫_ℂ := by
  simp only [mix, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp [I_sq]
  ring

private lemma mix_good {a b c d : ℂ → ℂ} (ha : good a) (hb : good b)
    (hc : good c) (hd : good d) : good (fun z => mix (a z) (b z) (c z) (d z)) := by
  obtain ⟨⟨A,hA⟩,ac,ad⟩ := ha
  obtain ⟨⟨B,hB⟩,bc,bd⟩ := hb
  obtain ⟨⟨C,hC⟩,cc,cd⟩ := hc
  obtain ⟨⟨D,hD⟩,dc,dd⟩ := hd
  unfold mix
  refine ⟨⟨(A+B+C+D)/‖(4:ℂ)‖,?_⟩,by fun_prop,by fun_prop⟩
  intro z hz
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul I, norm_I, one_mul]
  apply add_le_add _ (hD z hz)
  apply (norm_sub_le _ _).trans
  rw [norm_mul I, norm_I, one_mul]
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hA z hz) (hB z hz))) (hC z hz)

-- Polarization works on the entire graph because the square root is linear.
private lemma pairData {x y v w : H} (hx : (x,v) ∈ (power C (1/2)).graph)
    (hy : (y,w) ∈ (power C (1/2)).graph) :
    ∃ f, good f ∧ ∀ t : ℝ, f t = ⟪x,U C (-t) y⟫_ℂ ∧ f (t+I) = ⟪v,U C (-t) w⟫_ℂ := by
  have h (a b : H) (ha : (a,b) ∈ (power C (1/2)).graph) := diagData C ha
  have hi : (I • y,I • w) ∈ (power C (1/2)).graph := (power C (1/2)).graph.smul_mem I hy
  have p := h (x+y) (v+w) ((power C (1/2)).graph.add_mem hx hy)
  have q := h (x-y) (v-w) ((power C (1/2)).graph.sub_mem hx hy)
  have r := h (x+I • y) (v+I • w) ((power C (1/2)).graph.add_mem hx hi)
  have s := h (x-I • y) (v-I • w) ((power C (1/2)).graph.sub_mem hx hi)
  refine ⟨_,mix_good p.1 q.1 r.1 s.1,fun t => ⟨?_,?_⟩⟩
  · rw [(p.2 t).1,(q.2 t).1,(r.2 t).1,(s.2 t).1,mix_eq]
  · rw [(p.2 t).2,(q.2 t).2,(r.2 t).2,(s.2 t).2,mix_eq]


-- The spectral measure of Ω is supported on {1}, since (Δ - 1) Ω = 0.
private lemma fixedVector (ho : (Ω,Ω) ∈ (measurableIntegral C ofReal).graph) (t : ℝ) :
    U C t Ω = Ω := by
  let k := (-1 : ℂ) • (fun _ : ℝ => (1 : ℂ))
  have hone : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (fun _ : ℝ => (1 : ℂ)) := ⟨measurable_const, 1, fun r => (norm_one (α := ℂ)).le⟩
  have hk : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable k := hone.smul (-1)
  have hK : C.integral k = (-1 : ℂ) • 1 := by
    unfold k
    rw [C.smul _ _ hone, C.one]
  have hs : (Ω, (0:H)) ∈ (measurableIntegral C (ofReal + k)).graph := by
    apply LinearPMap.le_graph_of_le
      (ExpandedFA.Unbounded.SpectralProductAndSumDomains.sum_le C measurable_ofReal hk.1)
    rw [ExpandedFA.Unbounded.RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C k hk, hK]
    obtain ⟨hd,he⟩ := (ExpandedFA.Unbounded.mem_graph_iff _ _).mp ho
    apply (ExpandedFA.Unbounded.mem_graph_iff _ _).mpr
    refine ⟨⟨hd,trivial⟩,?_⟩
    change measurableIntegral C ofReal ⟨Ω,hd⟩ + (-1 : ℂ) • Ω = 0
    simp [he]
  obtain ⟨hd,he⟩ := (ExpandedFA.Unbounded.mem_graph_iff _ _).mp hs
  have hm : Measurable (ofReal + k) := measurable_ofReal.add hk.1
  have hn := unbounded_norm_sq C hm ⟨Ω,hd⟩
  change measurableIntegral C (ofReal + k) ⟨Ω,hd⟩ = 0 at he
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (unbounded_integrable_norm_sq C hm ⟨Ω,hd⟩)).mp hn.symm
  have hu : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (symbol (I*t)) := by
    simpa using sym_bm (-t)
  have hl := C.norm_sq _ (hu.add hk) Ω
  rw [C.add _ _ hu hk, hK] at hl
  change ‖U C t Ω + (-1 : ℂ) • Ω‖ ^ 2 = _ at hl
  rw [neg_one_smul, ← sub_eq_add_neg] at hl
  suffices ∫ r, ‖(symbol (I*t) + k) r‖ ^ 2 ∂C.measure Ω = 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hl.trans this)))
  apply integral_eq_zero_of_ae
  filter_upwards [ha] with r hr
  change ‖(ofReal + k) r‖ ^ 2 = 0 at hr
  have hr' := norm_eq_zero.mp (sq_eq_zero_iff.mp hr)
  simp [k, ← sub_eq_add_neg] at hr'
  have hr1 : r = 1 := by exact_mod_cast sub_eq_zero.mp hr'
  simp [hr1, symbol, logSymbol, k]

private lemma commJ (J : H ≃ₗᵢ⋆[ℂ] H)
    (hg : ∀ t : ℝ, ∀ x y, (x,y) ∈ (power C (I*t)).graph ↔
      (J x,J y) ∈ (power C (I*t)).graph) (t : ℝ) (v : H) :
    J (U C t v) = U C t (J v) := by
  have hu : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (symbol (I*t)) := by
    simpa using sym_bm (-t)
  have h := hg t v (U C t v)
  rw [power, ExpandedFA.Unbounded.RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C _ hu] at h
  have he := h.mp ((LinearPMap.mem_graph_iff _).mpr ⟨⟨v,trivial⟩,rfl,rfl⟩)
  exact ((ExpandedFA.Unbounded.mem_graph_iff _ _).mp he).choose_spec.symm

open scoped ComplexOrder

private lemma stateNorm (h : Setting H M Ω) (φ : M →L[ℂ] ℂ)
    (he : ∀ a, φ a = phi H M Ω a) : ‖φ‖ = 1 := by
  have ho := h.2.2.2
  apply le_antisymm
  · apply φ.opNorm_le_bound zero_le_one
    intro a
    rw [he, phi]
    apply (norm_inner_le_norm _ _).trans
    rw [ho, one_mul, one_mul]
    simpa [ho] using a.val.le_opNorm Ω
  · have hl := φ.le_opNorm (1 : M)
    rw [he, phi] at hl
    change ‖⟪Ω,Ω⟫_ℂ‖ ≤ _ at hl
    rw [inner_self_eq_norm_sq_to_K,ho] at hl
    have h1 : ‖(1 : M)‖ ≤ 1 := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    simpa using hl.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg φ))

set_option maxHeartbeats 900000 in
/-- The modular group of a cyclic separating unit vector satisfies upper-strip KMS. -/
theorem kmsExistence : Spec.kmsExistence.{u} := by
  intro H _ _ _ M Ω h φ he σ hs hi
  refine ⟨⟨?_,stateNorm h φ he⟩,⟨hs.1,hs.2.1,?_⟩,?_⟩
  · intro a
    rw [he]
    change 0 ≤ ⟪Ω,star a.val (a.val Ω)⟫_ℂ
    rw [← adj,star_star]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩
  · intro x
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro p
    exact continuous_const.inner (hs.2.2 x p.1).1
  intro x y
  obtain ⟨E,C,J,_,hd,_,_,_,hj,_,ho,_,_,_,hg,_,hu⟩ := hi
  rw [hd] at ho
  have hv (t : ℝ) (a : M) : (σ t a).val Ω = U C t (a.val Ω) := by
    rw [hu, mul_apply_eq_comp, mul_apply_eq_comp, ← Complex.ofReal_neg]
    change U C t (a.val (U C (-t) Ω)) = _
    rw [fixedVector C ho]
  have hr (a : M) : (a.val Ω,J (star a.val Ω)) ∈ (power C (1/2)).graph := by
    have ha : (a.val Ω,star a.val Ω) ∈ S H M Ω := subset_closure ⟨a,rfl⟩
    rw [hj.2.2.2.2.2.2.2.2] at ha
    obtain ⟨⟨v,w⟩,hw,eq⟩ := ha
    change (v,J w) = (a.val Ω,star a.val Ω) at eq
    rw [← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2, hj.2.2.2.1]
    exact hw
  have hx := hr (star x)
  change (star x.val Ω,J (star (star x.val) Ω)) ∈ _ at hx
  rw [star_star] at hx
  obtain ⟨f,⟨⟨B,hB⟩,hc,hf⟩,hb⟩ := pairData C hx (hr y)
  refine ⟨f,⟨B,fun z a b => hB z ⟨a,b⟩⟩,hc,hf,fun t => ⟨?_,?_⟩⟩
  · rw [(hb t).1,he]
    change _ = ⟪Ω,(σ t x).val (y.val Ω)⟫_ℂ
    rw [← adj (σ t x).val, ← adj (U C (-t)), us, neg_neg]
    have ha := hv t (star x)
    rw [map_star] at ha
    exact congrArg (fun v => ⟪v,y.val Ω⟫_ℂ) ha.symm
  · rw [(hb t).2,he]
    change _ = ⟪Ω,y.val ((σ t x).val Ω)⟫_ℂ
    rw [← adj y.val, hv, ← adj (U C (-t)), us, neg_neg, ← commJ C J hg, anti_inner]
    exact inner_conj_symm _ _
end IndexGeometry.AN10.D03
