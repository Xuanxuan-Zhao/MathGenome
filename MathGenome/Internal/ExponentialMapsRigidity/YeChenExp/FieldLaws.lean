import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Function Filter MeasureTheory
open scoped Topology

namespace YeChenExp

open private countable_critical_points from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area

private theorem ae_precomp {U V : Set ℂ} {f : ℂ → ℂ} {p : ℂ → Prop}
    (hf : D12Complex.HolomorphicOn U f)
    (hnc : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x)
    (hV : NullMeasurableSet V planeArea) (hm : MapsTo f U V)
    (hp : ∀ᵐ y ∂(planeArea.restrict V), p y) :
    ∀ᵐ z ∂(planeArea.restrict U), p (f z) := by
  have hnull : planeArea {y | ¬ (y ∈ V → p y)} = 0 :=
    ae_iff.mp ((ae_restrict_iff'₀ hV).mp hp)
  have hz := preimage_null U f hf hnc _ hnull
  apply (ae_restrict_iff' hf.1.measurableSet).mpr
  apply ae_iff.mpr
  refine measure_mono_null ?_ hz
  intro x hx
  have hxU : x ∈ U := by
    by_contra h
    exact hx fun hx' => (h hx').elim
  exact ⟨hxU, fun hp' => hx fun _ => hp' (hm hxU)⟩

theorem pullback_congr_ae : Specs.YeChenExp.FieldLaws.pullback_congr_ae_type := by
  intro U V f μ ν hf hnc hV hm heq
  filter_upwards [ae_precomp hf hnc hV hm heq] with z hz
  simp only [Specs.YeChenExp.Field.pullback, hz]

theorem aemeasurable_pullback : Specs.YeChenExp.FieldLaws.aemeasurable_pullback_type := by
  intro U V f μ hf hnc hV hm hμ
  have hfmeas : AEMeasurable f (planeArea.restrict U) :=
    ContinuousOn.aemeasurable (fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt)
      hf.1.measurableSet
  have hcomp : AEMeasurable (fun z => μ (f z)) (planeArea.restrict U) :=
    (hμ.measurable_mk.comp_aemeasurable hfmeas).congr
      (show (fun z => μ (f z)) =ᵐ[planeArea.restrict U] hμ.mk μ ∘ f from
        ae_precomp hf hnc hV hm hμ.ae_eq_mk).symm
  have hderiv := (measurable_deriv f).aemeasurable (μ := planeArea.restrict U)
  exact hcomp.mul ((Complex.continuous_conj.measurable.comp_aemeasurable hderiv).div hderiv)

theorem pullback_comp : Specs.YeChenExp.FieldLaws.pullback_comp_type := by
  intro U V f g μ hf hg hm z hz
  simp only [Specs.YeChenExp.Field.pullback, deriv_comp z (hg.2 _ (hm hz)) (hf.2 _ hz),
    comp_apply, map_mul, mul_div_mul_comm, mul_assoc]

private theorem pullback_eqOn_of_eqOn {U : Set ℂ} {f g μ : ℂ → ℂ}
    (hU : IsOpen U) (heq : EqOn f g U) :
    EqOn (pullback f μ) (pullback g μ) U := by
  intro z hz
  have hlocal : f =ᶠ[𝓝 z] g := Eventually.mono (hU.mem_nhds hz) fun _ hx => heq hx
  have hd := hlocal.deriv_eq
  simp only [Specs.YeChenExp.Field.pullback, heq hz, hd]

private theorem pullback_id (μ : ℂ → ℂ) (z : ℂ) : pullback id μ z = μ z := by
  simp [Specs.YeChenExp.Field.pullback]

private theorem chart_nonzero {U V : Set ℂ} {f g : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair U V f g) {z : ℂ} (hz : z ∈ U) :
    deriv f z ≠ 0 := by
  have hlocal : g ∘ f =ᶠ[𝓝 z] id :=
    Eventually.mono (h.1.1.mem_nhds hz) fun _ hx => h.2.2.2.2.1 hx
  have hd := deriv_comp z (h.2.1.2 _ (h.2.2.1 hz)) (h.1.2 _ hz)
  rw [hlocal.deriv_eq, deriv_id] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact one_ne_zero hd

private theorem component_nonconstant {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hn : ∀ z ∈ U, deriv f z ≠ 0) :
    ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x := by
  intro x hx
  by_contra! hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) :=
    Eventually.mono (connectedComponentIn_mem_nhds (hU.mem_nhds hx)) fun _ hy => hc _ hy
  exact hn x hx (heq.deriv_eq.trans (deriv_const x (f x)))

theorem pullback_inverse : Specs.YeChenExp.FieldLaws.pullback_inverse_type := by
  intro U V f g μ ν h
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (pullback_comp U V f g μ h.1 h.2.1 h.2.2.1 hz).symm.trans <|
      (pullback_eqOn_of_eqOn (μ := μ) h.1.1
        (show EqOn (g ∘ f) id U from h.2.2.2.2.1) hz).trans (pullback_id μ z)
  · intro z hz
    exact (pullback_comp V U g f ν h.2.1 h.1 h.2.2.2.1 hz).symm.trans <|
      (pullback_eqOn_of_eqOn (μ := ν) h.2.1.1
        (show EqOn (f ∘ g) id V from h.2.2.2.2.2) hz).trans (pullback_id ν z)

theorem pullback_conjugacy : Specs.YeChenExp.FieldLaws.pullback_conjugacy_type := by
  intro U V h k f g μ hh hf hfm hg hgm hcomm
  have hk : D12Complex.BiholomorphicPair V U k h :=
    ⟨hh.2.1, hh.1, hh.2.2.2.1, hh.2.2.1, hh.2.2.2.2.2, hh.2.2.2.2.1⟩
  have heq : pullback f (pullback h μ) =ᵐ[planeArea.restrict U]
      pullback h (pullback g μ) := (ae_restrict_iff' hf.1.measurableSet).mpr <|
    Eventually.of_forall fun z hz =>
      (pullback_comp U U f h μ hf hh.1 hfm hz).symm.trans <|
        (pullback_eqOn_of_eqOn hf.1 hcomm hz).trans <|
          pullback_comp U V h g μ hh.1 hg hh.2.2.1 hz
  constructor
  · intro hμ
    exact heq.trans (pullback_congr_ae U V h _ _ hh.1
      (component_nonconstant hh.1.1 fun _ hz => chart_nonzero hh hz)
      hg.1.measurableSet.nullMeasurableSet hh.2.2.1 hμ)
  · intro hμ
    have hback := pullback_congr_ae V U k _ _ hk.1
      (component_nonconstant hk.1.1 fun _ hz => chart_nonzero hk hz)
      hf.1.measurableSet.nullMeasurableSet hk.2.2.1 (heq.symm.trans hμ)
    apply (ae_restrict_iff' hg.1.measurableSet).mpr
    filter_upwards [(ae_restrict_iff' hg.1.measurableSet).mp hback] with z hz hzV
    have ha := (pullback_inverse U V h k μ (pullback g μ) hh).2 hzV
    have hb := (pullback_inverse U V h k μ μ hh).2 hzV
    exact ha.symm.trans ((hz hzV).trans hb)

private theorem holomorphicOn_iterate {U : Set ℂ} {f : ℂ → ℂ}
    (hf : D12Complex.HolomorphicOn U f) (hm : MapsTo f U U) (n : ℕ) :
    D12Complex.HolomorphicOn U (f^[n]) := by
  refine ⟨hf.1, ?_⟩
  induction n with
  | zero => exact fun _ _ => differentiableAt_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact fun x hx => (ih _ (hm hx)).comp x (hf.2 x hx)

theorem pullback_iterate : Specs.YeChenExp.FieldLaws.pullback_iterate_type := by
  intro U f μ hf hm n
  induction n with
  | zero => exact fun z _ => pullback_id μ z
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ f, pullback_comp U U f (f^[n]) μ hf
      (holomorphicOn_iterate hf hm n) hm hz, Function.iterate_succ_apply']
    exact congrArg (fun c => c * (starRingEnd ℂ (deriv f z) / deriv f z)) (ih (hm hz))

theorem invariant_pullback_iterate :
    Specs.YeChenExp.FieldLaws.invariant_pullback_iterate_type := by
  intro U f μ hf hnc hm hinv n
  induction n with
  | zero => exact Eventually.of_forall (pullback_id μ)
  | succ n ih =>
    rw [Function.iterate_succ f]
    have hc : pullback (f^[n] ∘ f) μ =ᵐ[planeArea.restrict U]
        pullback f (pullback (f^[n]) μ) :=
      (ae_restrict_iff' hf.1.measurableSet).mpr <|
        Eventually.of_forall fun z hz =>
          pullback_comp U U f (f^[n]) μ hf (holomorphicOn_iterate hf hm n) hm hz
    exact hc.trans ((pullback_congr_ae U U f _ _ hf hnc
      hf.1.measurableSet.nullMeasurableSet hm ih).trans hinv)

theorem norm_pullback : Specs.YeChenExp.FieldLaws.norm_pullback_type := by
  intro f μ z hz
  change ‖μ (f z) * (starRingEnd ℂ (deriv f z) / deriv f z)‖ = _
  rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz), mul_one]

theorem norm_pullback_ae : Specs.YeChenExp.FieldLaws.norm_pullback_ae_type := by
  intro U f μ hf hnc
  have hc : planeArea {z ∈ U | deriv f z = 0} = 0 :=
    (countable_critical_points hf.1
      (fun x hx => (hf.2 x hx).differentiableWithinAt) hnc).measure_zero _
  apply (ae_restrict_iff' hf.1.measurableSet).mpr
  have hreg : ∀ᵐ z ∂planeArea, ¬ z ∈ {z ∈ U | deriv f z = 0} :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hc)
  exact hreg.mono fun z hz hzU => norm_pullback f μ z fun h0 => hz ⟨hzU, h0⟩

private theorem support_iff_of_norm_eq {μ : ℂ → ℂ} {w z : ℂ}
    (h : ‖μ w‖ = ‖μ z‖) : w ∈ support μ ↔ z ∈ support μ := by
  rw [mem_support, mem_support, ← norm_ne_zero_iff (a := μ w), h, norm_ne_zero_iff]

theorem invariant_support : Specs.YeChenExp.FieldLaws.invariant_support_type := by
  intro U f μ hf hnc hinv
  filter_upwards [norm_pullback_ae U f μ hf hnc, hinv] with z hn hi
  exact support_iff_of_norm_eq (hn.symm.trans (congrArg norm hi))

theorem normalize_invariant : Specs.YeChenExp.FieldLaws.normalize_invariant_type := by
  classical
  intro S f μ hf hnc hμ hnonzero hS hinv
  let E := support μ ∩ S
  have hE : support μ =ᵐ[planeArea] E := by
    filter_upwards [hS] with z hz
    exact propext ⟨fun h => ⟨h, hz h⟩, fun h => h.1⟩
  have hms : NullMeasurableSet (support μ) planeArea :=
    hμ.nullMeasurableSet_preimage (MeasurableSet.singleton (0 : ℂ)).compl
  have hpos : 0 < planeArea (support μ) := by
    refine pos_iff_ne_zero.mpr fun hz => hnonzero ?_
    exact ae_iff.mpr (by simpa only [Pi.zero_apply, support] using hz)
  refine ⟨⟨hμ.div (Complex.continuous_ofReal.measurable.comp_aemeasurable hμ.norm),
    E, inter_subset_right, hms.congr hE, hE.measure_eq ▸ hpos, ?_⟩, ?_⟩
  · filter_upwards [hE] with z hz
    change ‖μ z / (‖μ z‖ : ℂ)‖ = E.indicator (fun _ => (1 : ℝ)) z
    by_cases hn : μ z = 0
    · have hout : z ∉ E := fun he => (show μ z ≠ 0 from hz.mpr he) hn
      simp [hn, indicator_of_notMem hout]
    · have hmem : z ∈ E := hz.mp hn
      rw [indicator_of_mem hmem, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hn)]
  · have hn := norm_pullback_ae univ f μ hf (by
      simpa only [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ,
        mem_univ, true_and, forall_const] using hnc)
    rw [Measure.restrict_univ] at hn
    filter_upwards [hinv, hn] with z hi hz
    have he : ‖μ (f z)‖ = ‖μ z‖ := hz.symm.trans (congrArg norm hi)
    change μ (f z) * (starRingEnd ℂ (deriv f z) / deriv f z) = μ z at hi
    change (μ (f z) / (‖μ (f z)‖ : ℂ)) *
      (starRingEnd ℂ (deriv f z) / deriv f z) = μ z / (‖μ z‖ : ℂ)
    rw [div_mul_eq_mul_div, hi, he]

theorem grand_orbit_null : Specs.YeChenExp.FieldLaws.grand_orbit_null_type := by
  intro f N hf hN
  have hm : MapsTo f univ univ := fun _ _ => mem_univ _
  have hc (n : ℕ) : D12Complex.ConformalOn univ (f^[n]) := by
    refine ⟨holomorphicOn_iterate hf.1 hm n, ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ f]
      intro z hz
      rw [deriv_comp z ((holomorphicOn_iterate hf.1 hm n).2 _ (mem_univ _)) (hf.1.2 z hz)]
      exact mul_ne_zero (ih _ (mem_univ _)) (hf.2 z hz)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact fun z hz => ⟨0, 0, z, hz, rfl⟩
  · have he : {z | ∃ m n : ℕ, z ∈ (f^[m]) ⁻¹' ((f^[n]) '' N)} =
        ⋃ m : ℕ, ⋃ n : ℕ, (f^[m]) ⁻¹' ((f^[n]) '' N) := by
      ext z
      simp
    rw [he]
    apply measure_iUnion_null fun m => measure_iUnion_null fun n => ?_
    have hi := image_null univ (f^[n]) (hc n).1 N (subset_univ _) hN
    simpa only [univ_inter] using preimage_null univ (f^[m]) (hc m).1
      (component_nonconstant (hc m).1.1 (hc m).2) _ hi
  · ext z
    change (∃ m n : ℕ, (f^[m]) (f z) ∈ (f^[n]) '' N) ↔
      (∃ m n : ℕ, (f^[m]) z ∈ (f^[n]) '' N)
    constructor
    · rintro ⟨m, n, h⟩
      exact ⟨m + 1, n, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨m, n, h⟩
      cases m with
      | zero =>
        obtain ⟨y, hy, he⟩ := h
        exact ⟨0, n + 1, y, hy, by rw [Function.iterate_succ_apply', he]; rfl⟩
      | succ m => exact ⟨m, n, by rwa [Function.iterate_succ_apply] at h⟩

theorem invariant_off_null : Specs.YeChenExp.FieldLaws.invariant_off_null_type := by
  intro f μ N hf hinv hN
  let D := {z | pullback f μ z ≠ μ z}
  have hD : planeArea D = 0 := ae_iff.mp hinv
  obtain ⟨hsub, hnull, hpre⟩ := grand_orbit_null f (N ∪ D) hf (measure_union_null hN hD)
  let B := {z | ∃ m n : ℕ, z ∈ (f^[m]) ⁻¹' ((f^[n]) '' (N ∪ D))}
  have heq : EqOn (pullback f μ) μ Bᶜ := by
    intro z hz
    by_contra hd
    exact hz (hsub (Or.inr hd))
  have hsupport : f ⁻¹' (support μ \ B) = support μ \ B := by
    have hb (z : ℂ) : f z ∈ B ↔ z ∈ B := Set.ext_iff.mp hpre z
    ext z
    change (f z ∈ support μ ∧ f z ∉ B) ↔ (z ∈ support μ ∧ z ∉ B)
    rw [hb]
    by_cases hz : z ∈ B
    · simp [hz]
    · have hn := norm_pullback f μ z (hf.2 z (mem_univ _))
      have hs := support_iff_of_norm_eq (hn.symm.trans (congrArg norm (heq hz)))
      simp [hz, hs]
  exact ⟨B, fun _ hz => hsub (Or.inl hz), hnull, hpre, heq,
    fun z hz => show z ∈ f ⁻¹' (support μ \ B) from hsupport.symm ▸ hz, hsupport⟩

end YeChenExp
