import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.HigherContinuous
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.HigherLp
import MathGenome.Internal.FourierSobolev.P102.U4.ACL
import MathGenome.Internal.FourierSobolev.P102.U4.ZeroDimension

noncomputable section
open P102.U4 MeasureTheory TopologicalSpace Filter Set
open scoped NNReal ENNReal Topology
namespace JointAnalysis.AN11.Higher
variable {d m k : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "W" => P102.U4.Sobolev
local notation "U" => (⊤ : Opens (Space d))

private lemma linesContinuous (i : Fin d) :
    Continuous (fun w : ACL.Transverse i × ℝ => ACL.line i w.1 w.2) := by
  apply (ACL.coordinates d).toHomeomorph.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro j
  change Continuous (fun w : ACL.Transverse i × ℝ =>
    if h : j = i then w.2 else w.1 ⟨j,h⟩)
  by_cases h : j = i
  · simp [h, continuous_snd]
  · simp only [h, ↓reduceDIte]
    exact (continuous_apply _).comp continuous_fst

set_option maxHeartbeats 800000 in
lemma classicalPartial (u : W 𝕜 U m p) (α γ : SobolevIndex d m)
    (i : Fin d) (h : γ.val = {i} + α.val) {f g : Space d → 𝕜}
    (hf : Continuous f) (hg : Continuous g)
    (ef : (sobolevDerivative u α : Space d → 𝕜) =ᵐ[volume] f)
    (eg : (sobolevDerivative u γ : Space d → 𝕜) =ᵐ[volume] g)
    (z : ACL.Transverse i) (t : ℝ) :
    HasDerivAt (fun s => f (ACL.line i z s)) (g (ACL.line i z t)) t := by
  obtain ⟨v,ev,hv⟩ := ACL.weak_to_representative i
    (domainLp_locallyIntegrable U p (sobolevDerivative u α))
    (domainLp_locallyIntegrable U p (sobolevDerivative u γ)) (by
      rw [← P102.U4.sobolev_derivative_distribution U m p u α,
        ← P102.U4.sobolev_derivative_distribution U m p u γ, h, derivative_add])
  have ea := ACL.ae_on_fibers (Ω := U) i (ev.symm.trans ef.restrict)
  have eb := ACL.ae_on_fibers (Ω := U) i eg.restrict
  have fib (w : ACL.Transverse i) : ACL.fiber U i w = univ := rfl
  simp only [fib, Measure.restrict_univ] at ea eb hv
  have hc (a : ℝ) : Continuous (fun w => f (ACL.line i w a)) :=
    hf.comp ((linesContinuous i).comp (continuous_id.prodMk continuous_const))
  have gc (w : ACL.Transverse i) : Continuous (fun s => g (ACL.line i w s)) :=
    hg.comp (ACL.line_contDiff i w).continuous
  have ident (b : ℝ) : (fun w => ∫ s in (0 : ℝ)..b, g (ACL.line i w s)) =
      fun w => f (ACL.line i w b) - f (ACL.line i w 0) := by
    apply Measure.eq_of_ae_eq (μ := volume) _
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun w s => g (ACL.line i w s)) (hg.comp (linesContinuous i)) 0 b)
      ((hc b).sub (hc 0))
    filter_upwards [ea,eb,hv] with w hw ew hw'
    have cv : Continuous (fun s => v (ACL.line i w s)) :=
      continuousOn_univ.mp (ExpandedFA.Sobolev.Lines.LocallyAbsolutelyContinuousOn.continuousOn
        hw'.1 isOpen_univ)
    have eq := Measure.eq_of_ae_eq (f := fun s => v (ACL.line i w s))
      (g := fun s => f (ACL.line i w s)) hw cv (hf.comp (ACL.line_contDiff i w).continuous)
    have ac := hw'.1 0 b (subset_univ _)
    rw [eq] at ac
    apply ExpandedFA.Sobolev.OneDimensional.integral_eq_sub_of_absolutelyContinuous_of_ae_hasDerivAt
      ac (gc w).locallyIntegrable
    filter_upwards [hw'.2,ew] with s hs es _
    rw [eq, es] at hs
    exact hs
  have eq : (fun s => f (ACL.line i z s)) =
      fun b => (∫ s in (0 : ℝ)..b, g (ACL.line i z s)) + f (ACL.line i z 0) := by
    funext b
    exact (eq_sub_iff_add_eq.mp (congrFun (ident b) z)).symm
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right ((gc z).intervalIntegrable 0 t)
    (gc z).stronglyMeasurable.stronglyMeasurableAtFilter (gc z).continuousAt).add_const _

def ScalarEstimate (𝕜 : Type) [RCLike 𝕜] (d n : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W 𝕜 (⊤ : Opens (Space d)) n p,
    ∃ f : Space d → 𝕜, Continuous f ∧
      (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f ∧
      (∀ x, ‖f x‖ ≤ C * ‖u‖) ∧
      ∀ x y, ‖f x - f y‖ ≤ C * ‖u‖ * ‖x - y‖ ^ β

lemma shift (u : W 𝕜 U m p) (α : SobolevIndex d m) (n : ℕ)
    (hn : α.val.card + n ≤ m) :
    ∃ v : W 𝕜 U n p, sobolevUnderlying v = sobolevDerivative u α ∧
      ‖v‖ ≤ Fintype.card (SobolevIndex d n) * ‖u‖ := by
  let j : SobolevIndex d n → SobolevIndex d m := fun δ =>
    ⟨δ.val + α.val, by rw [Multiset.card_add, add_comm]; exact
      (Nat.add_le_add_left δ.property _).trans hn⟩
  have hz : j (zeroSobolevIndex d n) = α := Subtype.ext (zero_add _)
  let t : SobolevTuple 𝕜 U n p := WithLp.toLp 1 fun δ => sobolevDerivative u (j δ)
  have ht : t ∈ sobolevSubmodule 𝕜 U n p := by
    apply (mem_sobolevSubmodule_iff U n p t).mpr
    intro δ
    apply (distributionPartial_eq_regularLp_iff U p δ.val _ _).mp
    change distributionPartial _ (regularDistribution U
      (sobolevDerivative u (j (zeroSobolevIndex d n)))) =
        regularDistribution U (sobolevDerivative u (j δ))
    rw [hz, ← P102.U4.sobolev_derivative_distribution U m p u α, ← derivative_add]
    exact P102.U4.sobolev_derivative_distribution U m p u (j δ)
  refine ⟨⟨t,ht⟩, congrArg (sobolevDerivative u) hz, ?_⟩
  rw [P102.U4.sobolev_norm]
  exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => ‖u‖)
    (fun δ _ => PiLp.norm_apply_le u.val (j δ))).trans (by simp)

lemma liftScalar {n : ℕ} {β : ℝ} (h : ScalarEstimate 𝕜 d n p β) (hk : k+n ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W 𝕜 U m p, Expected.BoundedHolderJet u k β (C * ‖u‖) := by
  classical
  obtain ⟨C,hC,H⟩ := h
  let A : ℝ := Fintype.card (SobolevIndex d n)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C*A, by positivity, fun u => ?_⟩
  have ex (α : SobolevIndex d m) : ∃ f : Space d → 𝕜, α.val.card ≤ k →
      Continuous f ∧ (sobolevDerivative u α : Space d → 𝕜) =ᵐ[volume] f ∧
      (∀ x, ‖f x‖ ≤ C*A * ‖u‖) ∧
      ∀ x y, ‖f x - f y‖ ≤ C*A * ‖u‖ * ‖x-y‖ ^ β := by
    by_cases ha : α.val.card ≤ k
    · obtain ⟨v,hv,hb⟩ := shift u α n (by omega)
      obtain ⟨f,hf,he,hs,hl⟩ := H v
      rw [hv] at he
      have b : C * ‖v‖ ≤ C*A * ‖u‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hC
      exact ⟨f, fun _ => ⟨hf,he,fun x => (hs x).trans b,fun x y =>
        (hl x y).trans (mul_le_mul_of_nonneg_right b (by positivity))⟩⟩
    exact ⟨0, fun e => (ha e).elim⟩
  choose f hf using ex
  refine ⟨f,hf,fun α γ i he hg => ?_⟩
  have ha : α.val.card ≤ k := by
    rw [he, Multiset.card_add] at hg
    omega
  exact classicalPartial u α γ i he (hf α ha).1 (hf γ hg).1 (hf α ha).2.1 (hf γ hg).2.1

lemma zeroScalar (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (β : ℝ) :
    ScalarEstimate 𝕜 0 n p β := by
  refine ⟨1, zero_le_one, fun u => ⟨fun _ => sobolevUnderlying u 0, continuous_const,
    Eventually.of_forall fun x => congrArg _ (Subsingleton.elim x 0), fun x => ?_, fun x y => ?_⟩⟩
  · rw [one_mul, ← ZeroDimensionProof.scalarLpEquiv_apply p, LinearIsometryEquiv.norm_map]
    exact PiLp.norm_apply_le u.val _
  · rw [sub_self, norm_zero]; positivity

lemma infinityScalar (𝕜 : Type) [RCLike 𝕜] (d : ℕ) : ScalarEstimate 𝕜 d 1 ⊤ 1 := by
  by_cases hd : d = 0
  · subst d; exact zeroScalar 𝕜 1 1
  have H := whole_morrey 𝕜 d (by omega) ⊤ (by simp)
  simpa only [ScalarEstimate, P102.Sobolev.MorreyWhole.Represents, ite_true] using H

lemma lowerExponent {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (h : ScalarEstimate 𝕜 d n p a) : ScalarEstimate 𝕜 d n p b := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C+C, by positivity, fun u => ?_⟩
  obtain ⟨f,hf,he,hs,hl⟩ := H u
  have hc : C * ‖u‖ ≤ (C+C) * ‖u‖ := by rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨f,hf,he,fun x => (hs x).trans hc,fun x y => ?_⟩
  rcases le_total ‖x-y‖ 1 with hxy|hxy
  · exact (hl x y).trans (mul_le_mul hc
      (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy hb hab) (by positivity) (by positivity))
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hs x) (hs y)).trans
  rw [add_mul]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hxy hb)


lemma viaMorrey (𝕜 : Type) [RCLike 𝕜] (hd : 1 ≤ d) (n : ℕ)
    (r q : ℝ≥0) [Fact (1 ≤ (r : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : (d : ℝ) < q) (h : Bound 𝕜 d n 1 r q) :
    ScalarEstimate 𝕜 d n r (1 - (d : ℝ) / q) := by
  have hqe : (d : ℝ≥0∞) < q := by
    have : (d : ℝ≥0) < q := by exact_mod_cast hq
    exact_mod_cast this
  obtain ⟨A,hA,H⟩ := whole_morrey 𝕜 d hd q hqe
  obtain ⟨B,hB,G⟩ := h
  refine ⟨A*B,by positivity,fun u => ?_⟩
  obtain ⟨v,ev,hv⟩ := G u
  obtain ⟨f,hf,ef,hs,hl⟩ := H v
  simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal] at hl
  have hb : A * ‖v‖ ≤ A*B * ‖u‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv hA
  exact ⟨f,hf,ev.symm.trans ef,fun x => (hs x).trans hb,
    fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right hb (by positivity))⟩

lemma fractional (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (r : ℝ≥0)
    [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 1 < r) {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hg : b ≤ (1 : ℝ) + n - d / (r : ℝ))
    (hd1 : d = 1 → b ≤ 1 - 1 / (r : ℝ)) :
    ScalarEstimate 𝕜 d (1+n) r b := by
  by_cases hd0 : d = 0
  · subst d; exact zeroScalar 𝕜 _ _
  have hd : 1 ≤ d := by omega
  have hd' : 0 < (d : ℝ) := by positivity
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hr0 := zero_lt_one.trans hr'
  by_cases h : b ≤ 1 - (d : ℝ) / r
  · have hdq : (d : ℝ) < r := (div_lt_one hr0).mp (by linarith)
    apply lowerExponent hb.le h
    apply viaMorrey 𝕜 hd _ r r hdq
    refine ⟨Fintype.card (SobolevIndex d 1),by positivity,fun u => ?_⟩
    obtain ⟨v,he,hv⟩ := shift u (zeroSobolevIndex d (1+n)) 1 (by simp [zeroSobolevIndex])
    exact ⟨v,by rw [he]; exact EventuallyEq.rfl,hv⟩
  have hd2 : 2 ≤ d := by
    by_contra! h'
    have e : d = 1 := by omega
    exact h (by simpa [e] using hd1 e)
  have hpos := sub_pos.mpr hb1
  let q : ℝ≥0 := ⟨(d : ℝ) / (1-b), by positivity⟩
  have hq : (d : ℝ) < q := by
    change (d : ℝ) < (d : ℝ) / (1-b)
    rw [lt_div_iff₀ hpos]
    nlinarith
  have hq0 := hd'.trans hq
  have he : (d : ℝ) / q = 1-b := by
    apply (div_eq_iff hq0.ne').mpr
    exact (mul_div_cancel₀ (d : ℝ) hpos.ne').symm
  have hrq : r ≤ q := by
    apply NNReal.coe_le_coe.mp
    change (r : ℝ) ≤ (d : ℝ) / (1-b)
    rw [le_div_iff₀ hpos]
    have hh := (lt_div_iff₀ hr0).mp (show 1-b < (d : ℝ) / r by linarith)
    linarith
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hr.le.trans hrq⟩
  exact lowerExponent hb.le (by rw [he]; linarith : b ≤ 1 - (d : ℝ) / q)
    (viaMorrey 𝕜 hd _ r q hq (iterate 𝕜 hd2 1 n r q hrq (by linarith)))

/- A common supremum estimate for a function and its first partials
allows a change of exponent to infinity in the weak derivative identities. -/
set_option maxHeartbeats 800000 in
lemma upgrade {n : ℕ} {b : ℝ} (h : ScalarEstimate 𝕜 d n p b) :
    ScalarEstimate 𝕜 d (1+n) p 1 := by
  obtain ⟨C,hC,H⟩ := h
  obtain ⟨A,hA,G⟩ := infinityScalar 𝕜 d
  let B : ℝ := C * Fintype.card (SobolevIndex d n)
  have hB : 0 ≤ B := by unfold B; positivity
  let D : ℝ := Fintype.card (SobolevIndex d 1) * B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨A * D,by positivity,fun u => ?_⟩
  let j : SobolevIndex d 1 → SobolevIndex d (1+n) :=
    fun α => ⟨α.val,α.property.trans (by omega)⟩
  let μ := volume.restrict (U : Set (Space d))
  let f := fun α => sobolevDerivative u (j α)
  have hb (α : SobolevIndex d 1) :
      eLpNorm (f α) ⊤ μ ≤ ENNReal.ofReal (B * ‖u‖) := by
    obtain ⟨v,hv,hn⟩ := shift u (j α) n (Nat.add_le_add_right α.property n)
    obtain ⟨g,_,eg,hs,_⟩ := H v
    rw [hv] at eg
    have he : ∀ᵐ x ∂μ, ‖f α x‖ ≤ B * ‖u‖ := by
      filter_upwards [eg.restrict] with x hx
      unfold f B
      rw [hx,mul_assoc]
      exact (hs x).trans (mul_le_mul_of_nonneg_left hn hC)
    simpa [μ] using eLpNorm_le_of_ae_bound (p := ⊤) (Lp.aestronglyMeasurable (f α)) he
  have hm (α) : MemLp (f α) ⊤ μ :=
    (hb α).trans_lt ENNReal.ofReal_lt_top
  let t : SobolevTuple 𝕜 U 1 ⊤ := WithLp.toLp 1 fun α => (hm α).toLp (f α)
  have he (α) : t α =ᵐ[μ] f α := (hm α).coeFn_toLp
  have ht : t ∈ sobolevSubmodule 𝕜 U 1 ⊤ := by
    apply (mem_sobolevSubmodule_iff U 1 ⊤ t).mpr
    intro α φ
    have hu := (mem_sobolevSubmodule_iff U (1+n) p u.val).mp u.property (j α) φ
    simp only [lpTestPairing_eq_integral] at hu ⊢
    calc
      _ = ∫ x in U, f α x * φ x := integral_congr_ae ((he α).mul EventuallyEq.rfl)
      _ = _ := hu
      _ = _ := congrArg (fun z => (-1 : 𝕜) ^ α.val.card * z)
        (integral_congr_ae ((he (zeroSobolevIndex d 1)).mul EventuallyEq.rfl)).symm
  let w : W 𝕜 U 1 ⊤ := ⟨t,ht⟩
  have hw : ‖w‖ ≤ D * ‖u‖ := by
    rw [P102.U4.sobolev_norm]
    calc
      _ ≤ ∑ _α : SobolevIndex d 1, B * ‖u‖ := by
        apply Finset.sum_le_sum
        intro α _
        have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb α)
        rw [ENNReal.toReal_ofReal (by positivity)] at hh
        change ‖(hm α).toLp (f α)‖ ≤ _
        rw [Lp.norm_toLp]
        exact hh
      _ = _ := by simp [D,mul_assoc]
  obtain ⟨g,hg,eg,hs,hl⟩ := G w
  have ew : (sobolevUnderlying w : Space d → 𝕜) =ᵐ[volume] sobolevUnderlying u := by
    have e := he (zeroSobolevIndex d 1)
    simp only [μ,Opens.coe_top,Measure.restrict_univ] at e
    exact e
  have ha : A * ‖w‖ ≤ A*D * ‖u‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hA
  exact ⟨g,hg,ew.symm.trans eg,fun x => (hs x).trans ha,
    fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right ha (by positivity))⟩

lemma finiteScalar (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (r : ℝ≥0)
    [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 1 < r) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hg : b ≤ (1 : ℝ) + n - d / (r : ℝ))
    (he : b = 1 → 1 < (1 : ℝ) + n - d / (r : ℝ)) :
    ScalarEstimate 𝕜 d (1+n) r b := by
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hr0 := zero_lt_one.trans hr'
  have hdiv : 1 / (r : ℝ) < 1 := (div_lt_one hr0).mpr hr'
  by_cases gain : 1 < (1 : ℝ) + n - d / (r : ℝ)
  · apply lowerExponent hb.le hb1
    have hn : 0 < n := by
      by_contra! e
      have ez : n = 0 := by omega
      rw [ez,Nat.cast_zero] at gain
      linarith [show 0 ≤ (d : ℝ) / r by positivity]
    obtain ⟨l,hl⟩ : ∃ l, n = 1+l := ⟨n-1,by omega⟩
    subst n
    rw [Nat.cast_add,Nat.cast_one] at gain
    let a := min ((1 : ℝ) + l - d / (r : ℝ)) (1 - 1 / (r : ℝ))
    have ha : 0 < a := lt_min (by linarith) (by linarith)
    have ha' : a ≤ 1 - 1 / (r : ℝ) := min_le_right _ _
    have ha1 : a < 1 := ha'.trans_lt (sub_lt_self _ (by positivity))
    exact upgrade (fractional 𝕜 l r hr ha ha1 (min_le_left _ _) (fun _ => ha'))
  apply fractional 𝕜 n r hr hb (hb1.lt_of_ne fun e => gain (he e)) hg
  intro hd
  subst d
  rw [Nat.cast_one] at gain hg
  have hn : n = 0 := by
    by_contra e
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  simpa [hn] using hg

end JointAnalysis.AN11.Higher

namespace JointAnalysis.AN11

theorem higherContinuous : Expected.HigherContinuous := by
  intro 𝕜 _ d m k hk p _ hp b hb hb1 hg he
  let n := m-k-1
  have hm : k + (1+n) = m := by unfold n; omega
  have hr : (k : ℝ) + (1+n) = m := by exact_mod_cast hm
  apply Higher.liftScalar (n := 1+n) _ hm.le
  exact Higher.finiteScalar 𝕜 n p hp hb hb1 (by linarith) (fun e => by linarith [he e])

theorem higherInfinity : Expected.HigherInfinity := by
  intro 𝕜 _ d m hm
  exact Higher.liftScalar (Higher.infinityScalar 𝕜 d) (by omega)

end JointAnalysis.AN11
