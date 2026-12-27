import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RealBands
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_04

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Arrays Specs.JointAnalysis.AN11.C06_03
open Specs.JointAnalysis.AN11.RealBands Specs.JointAnalysis.AN11.C06_04
namespace JointAnalysis.AN11.C06_04

open private count_extendScales from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.CutoffEquivalence
open private sm from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MixedConvolution
open private lowValue lowInj scalarNorms from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01

variable {d : ℕ} {p q u v : ℝ≥0∞} {a b θ : ℝ} {r : InhomogeneousResolution d}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {N M : Tempered.Distribution d → ℝ≥0∞}

-- Pass from finite Minkowski to the series by monotone convergence or an a.e. bound.
private theorem mink {α : Type} [MeasurableSpace α] {μ : Measure α}
    (hp : 1 ≤ p) (f : ℕ → α → ℝ≥0∞) (hf : ∀ j, AEMeasurable (f j) μ) :
    eLpNorm (fun x => ∑' j, f j x) p μ ≤ ∑' j, eLpNorm (f j) p μ := by
  let F (n : ℕ) := ∑ j ∈ Finset.range n, f j
  have hm (n) : AEStronglyMeasurable (F n) μ :=
    Finset.aestronglyMeasurable_sum _ fun j _ => (hf j).aestronglyMeasurable
  have ht (x) : Tendsto (fun n => F n x) atTop (𝓝 (∑' j, f j x)) := by
    simpa only [F, Finset.sum_apply] using
      (ENNReal.summable (f := fun j => f j x)).hasSum.tendsto_sum_nat
  have hb (n) : eLpNorm (F n) p μ ≤ ∑' j, eLpNorm (f j) p μ :=
    (eLpNorm_sum_le hp).trans (ENNReal.sum_le_tsum _)
  have hs := (AEMeasurable.tsum (L := .unconditional ℕ) hf).aestronglyMeasurable
  by_cases h : p = ∞
  · subst p
    simp only [eLpNorm_exponent_top hs, eLpNormEssSup, enorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    have hle (n) : ∀ᵐ x ∂μ, F n x ≤ ∑' j, eLpNorm (f j) ∞ μ := by
      have hn := hb n
      simp only [eLpNorm_exponent_top (hm n), eLpNormEssSup, enorm_eq_self] at hn
      exact (ae_le_essSup (f := F n) (μ := μ)).mono fun _ hx => hx.trans hn
    filter_upwards [ae_all_iff.mpr hle] with x hx
    exact le_of_tendsto (ht x) (Eventually.of_forall hx)
  have hp' := (zero_lt_one.trans_le hp).ne'
  have hz := ENNReal.toReal_pos hp' h
  simp only [eLpNorm_eq_eLpNorm' hp' h hs, eLpNorm'_eq_lintegral_enorm,
    enorm_eq_self, one_div, ENNReal.rpow_inv_le_iff hz]
  apply le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hm n).aemeasurable.pow_const p.toReal)
    (Eventually.of_forall fun x i j hij => ENNReal.rpow_le_rpow (by
      simp only [F, Finset.sum_apply]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)) hz.le)
    (Eventually.of_forall fun x => (ENNReal.continuous_rpow_const.tendsto _).comp (ht x)))
  exact Eventually.of_forall fun n => by
    simpa only [eLpNorm_eq_eLpNorm' hp' h (hm n), eLpNorm'_eq_lintegral_enorm,
      enorm_eq_self, one_div, ENNReal.rpow_inv_le_iff hz] using hb n

private theorem seq_le (hq : 1 ≤ q) (f : ℕ → ℝ≥0∞) :
    eLpNorm f q Measure.count ≤ ∑' j, f j := by
  let g (j : ℕ) := ({j} : Set ℕ).indicator fun _ => f j
  refine (eLpNorm_mono_enorm (g := fun x => ∑' j, g j x)
    AEStronglyMeasurable.of_discrete (fun x => ?_)).trans
    ((mink hq g (fun _ => (measurable_of_countable _).aemeasurable)).trans
      (ENNReal.tsum_le_tsum fun j => ?_))
  · simpa [g] using (ENNReal.le_tsum (f := fun j => g j x) x)
  · unfold g
    rw [ eLpNorm_indicator_const' (measurableSet_singleton j).nullMeasurableSet
      (by simp : Measure.count {j} ≠ 0) (zero_lt_one.trans_le hq).ne']
    simp

private def cost (s : ℝ) (g : ComponentsValue d p) :=
  ∑' j : ℕ, dyadicWeight s j * eLpNorm (g j) p volume

private theorem f_le (hp : 1 ≤ p) (hq : 1 ≤ q) (s : ℝ) (g : ComponentsValue d p) :
    fNormValue s p q g ≤ cost s g := by
  let w (j : ℕ) (x : Euclidean d) := dyadicWeight s j * ‖g j x‖ₑ
  have hm (j) : AEMeasurable (w j) volume :=
    (Lp.aestronglyMeasurable (g j)).enorm.const_mul _
  let z (j) := (hm j).mk (w j)
  have hz := sm (u := z) (zero_lt_one.trans_le hq) (fun j => (hm j).measurable_mk)
  have hw : AEStronglyMeasurable (fun x => eLpNorm (fun j => w j x) q Measure.count) volume := by
    apply hz.aestronglyMeasurable.congr
    filter_upwards [ae_all_iff.mpr (fun j => (hm j).ae_eq_mk)] with x hx
    simp only [hx]
    rfl
  refine (eLpNorm_mono_enorm (g := fun x => ∑' j, w j x) hw (fun x => by
    simpa only [enorm_eq_self] using seq_le hq (fun j => w j x))).trans
    ((mink hp w hm).trans (ENNReal.tsum_le_tsum fun j => ?_))
  unfold w
  rw [eLpNorm_const_mul_ennreal (Lp.aestronglyMeasurable (g j)).enorm.aestronglyMeasurable,
    eLpNorm_enorm _ (Lp.aestronglyMeasurable (g j))]

-- Zero extension allows translations on all integer grid points.
private theorem young (hq : 1 ≤ q) (w : ℤ → ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    eLpNorm (fun k : ℤ => ∑' j : ℕ, w (j-k) * f j) q Measure.count ≤
      (∑' n, w n) * eLpNorm f q Measure.count := by
  let z (i : ℤ) := if 0 ≤ i then f i.toNat else 0
  have hz : eLpNorm z q Measure.count = eLpNorm f q Measure.count := by
    rw [count_extendScales z (fun j h => ite_eq_right h.not_ge) (zero_lt_one.trans_le hq).ne']
    simp [z]
  let e := Equiv.intEquivNat.symm
  let F (i : ℕ) (k : ℤ) := w (e i) * z (k + e i)
  refine (eLpNorm_mono_enorm (g := fun k => ∑' i, F i k)
    AEStronglyMeasurable.of_discrete (fun k => ?_)).trans
    ((mink hq F (fun _ => (measurable_of_countable _).aemeasurable)).trans ?_)
  · simp only [enorm_eq_self]
    have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - k) := by
      intro x y h; dsimp at h; omega
    have h := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun n => w n * z (k+n))
    rw [← e.tsum_eq (fun n => w n * z (k+n))] at h
    simpa [F, z, add_sub_cancel] using h
  · rw [← e.tsum_eq w, ← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro i
    unfold F
    rw [eLpNorm_const_mul_ennreal AEStronglyMeasurable.of_discrete]
    have h := eLpNorm_comp_measurePreserving (p := q) (g := z)
      AEStronglyMeasurable.of_discrete (measurePreserving_add_right Measure.count (e i))
    rw [hz] at h
    exact le_of_eq (congrArg (w (e i) * ·) h)

private def kernel (D θ : ℝ) (A B : ℝ≥0∞) (n : ℤ) :=
  if 0 < n then A * dyadicWeight (-θ*D) n else B * dyadicWeight ((1-θ)*D) n

private theorem decay {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, dyadicWeight (-c) n < ∞ := by
  have e (n : ℕ) : dyadicWeight (-c) n = ENNReal.ofReal ((2:ℝ)^(-c)) ^ n := by
    unfold dyadicWeight
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num)]
    push_cast
    rw [mul_comm]
  simp_rw [e]
  exact tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

private theorem kernelFinite {D : ℝ} (h : 0 < D) (hθ : 0 < θ) (ht : θ < 1)
    {A B : ℝ≥0∞} (ha : A < ∞) (hb : B < ∞) :
    ∑' n, kernel D θ A B n < ∞ := by
  rw [← tsum_nat_add_neg_add_one ENNReal.summable, ENNReal.tsum_add]
  have hm := decay (mul_pos (sub_pos.mpr ht) h)
  have hn := decay (mul_pos hθ h)
  refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
  · rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [kernel, lt_self_iff_false, ite_false, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
      show ∀ j : ℕ, (0:ℤ) < j + 1 from fun j => by omega, ite_true]
    rw [ENNReal.tsum_mul_left]
    rw [tsum_eq_zero_add' ENNReal.summable] at hn
    rw [neg_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hb ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ha (ENNReal.add_lt_top.mp hn).2⟩
  · have e (n : ℕ) : kernel D θ A B (-(n+1 : ℤ)) =
        B * dyadicWeight (-((1-θ)*D)) (↑(n+1 : ℕ)) := by
      rw [kernel, ite_eq_right (by omega)]
      simp only [dyadicWeight, Int.cast_neg, Nat.cast_add, Nat.cast_one, neg_mul, mul_neg]
    simp_rw [e, ENNReal.tsum_mul_left]
    rw [tsum_eq_zero_add' ENNReal.summable] at hm
    exact ENNReal.mul_lt_top hb (ENNReal.add_lt_top.mp hm).2

private def Synth [Fact (1 ≤ p)] (ψ : FiltersValue d) (C s : ℝ)
    (i : X →ₗ[ℂ] Tempered.Distribution d) (A : ℝ≥0∞) : Prop :=
  ∀ g : ComponentsValue d p, cost s g < ∞ →
    (∀ j, PeetreMaximal.frequencySupportIn (g j) (C * (2 : ℝ)^j)) →
    ∃ x, HasSynthesisValue ψ g (i x) ∧ ‖x‖ₑ ≤ A * cost s g

private theorem synth [hp : Fact (1 ≤ p)] [hu : Fact (1 ≤ u)]
    {i : X →ₗ[ℂ] Tempered.Distribution d} {ψ : FiltersValue d} {C : ℝ}
    (h : Choice r a p u N) (hi : Full N i)
    (hb : Retracts r ψ (InhomogeneousBesov r a p u) (bSpaceValue d a p u)
      (inhomogeneousBesovNorm r a p u) (bNormValue a p u))
    (hf : ∀ [Fact (p < ∞)], Retracts r ψ (InhomogeneousTriebelLizorkin r a p u)
      (fDomain d C a p u) (inhomogeneousTriebelLizorkinNorm r a p u) (fNormValue a p u)) :
    ∃ A, 0 < A ∧ A < ∞ ∧ Synth (p := p) ψ C a i A := by
  rcases h with rfl | ⟨ht,rfl⟩
  · obtain ⟨A,ha,ha',hA⟩ := hb.2
    refine ⟨A,ha,ha',fun g hg _ => ?_⟩
    have he : bNormValue a p u g ≤ cost a g := seq_le hu.out _
    obtain ⟨hs,hm,hn⟩ := hA g (he.trans_lt hg)
    obtain ⟨x,hx⟩ := hi.2 _ hm
    refine ⟨x, hx.symm ▸ hs, ?_⟩
    rw [← hi.1, hx]
    exact hn.trans (mul_le_mul_right he _)
  · let : Fact (p < ∞) := ⟨ht⟩
    obtain ⟨A,ha,ha',hA⟩ := hf.2
    refine ⟨A,ha,ha',fun g hg hsup => ?_⟩
    have he := f_le hp.out hu.out a g
    obtain ⟨hs,hm,hn⟩ := hA g ⟨he.trans_lt hg, fun _ => hsup⟩
    obtain ⟨x,hx⟩ := hi.2 _ hm
    refine ⟨x, hx.symm ▸ hs, ?_⟩
    rw [← hi.1, hx]
    exact hn.trans (mul_le_mul_right he _)


private def tail (k : ℤ) (g : ComponentsValue d p) : ComponentsValue d p :=
  fun j => if k < j then g j else 0
private def headPart (k : ℤ) (g : ComponentsValue d p) : ComponentsValue d p :=
  fun j => if k < j then 0 else g j
private def seq (s : ℝ) (g : ComponentsValue d p) (j : ℕ) :=
  dyadicWeight s j * eLpNorm (g j) p volume

-- The weighted sum of the two endpoint costs is exactly a discrete convolution.
private theorem splitCost [Fact (1 ≤ p)] (a b θ : ℝ) (A B : ℝ≥0∞) (g : ComponentsValue d p)
    (k : ℤ) :
    let t := ENNReal.ofReal (grid (b-a) k)
    t ^ (-θ) * (A * cost a (tail k g) + t * (B * cost b (headPart k g))) =
      ∑' j : ℕ, kernel (b-a) θ A B (j-k) * seq ((1-θ)*a+θ*b) g j := by
  intro t
  unfold cost
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left (a := B),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  have ht : 0 < grid (b-a) k := by unfold grid; positivity
  have hz : eLpNorm (⇑(0 : Lp ℂ p (volume : Measure (Euclidean d)))) p volume = 0 := by
    rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ p volume)]; simp
  by_cases h : k < j
  · have e : t ^ (-θ) * dyadicWeight a j =
        dyadicWeight (-θ*(b-a)) (j-k) * dyadicWeight ((1-θ)*a+θ*b) j := by
      unfold t dyadicWeight
      rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      unfold grid
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      push_cast
      congr 2
      ring
    simp only [tail,headPart,h,ite_true,hz,mul_zero,add_zero,kernel,sub_pos.mpr h,seq]
    rw [mul_left_comm, ← mul_assoc (t ^ (-θ)), e]
    ac_rfl
  · have e : t ^ (-θ) * t * dyadicWeight b j =
        dyadicWeight ((1-θ)*(b-a)) (j-k) * dyadicWeight ((1-θ)*a+θ*b) j := by
      unfold t dyadicWeight
      rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      unfold grid
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      push_cast
      congr 2
      ring
    simp only [tail,headPart,ite_false,hz,mul_zero,zero_add,kernel,sub_pos,h,seq]
    rw [← mul_assoc, mul_left_comm, ← mul_assoc (t ^ (-θ) * t), e]
    ac_rfl

private theorem finiteFactor {x y : ℝ≥0∞} (hx : 0 < x) (h : x*y < ∞) : y < ∞ := by
  rcases ENNReal.mul_lt_top_iff.mp h with h|h|h
  · exact h.2
  · exact (hx.ne' h).elim
  · simp [h]

private theorem splitBound [Fact (1 ≤ p)] {ψ : FiltersValue d} {R : ℝ}
    (C : RealCouple ℂ (Tempered.Distribution d) X Y)
    {A B : ℝ≥0∞} (ha : 0 < A) (hb : 0 < B)
    (hl : Synth (p := p) ψ R a C.left A) (hr : Synth (p := p) ψ R b C.right B)
    (θ : ℝ) (f : Tempered.Distribution d) (g : ComponentsValue d p)
    (hs : HasSynthesisValue ψ g f)
    (hg : ∀ j, PeetreMaximal.frequencySupportIn (g j) (R * (2 : ℝ)^j)) (k : ℤ) :
    C.profile θ f (grid (b-a) k) ≤
      ∑' j : ℕ, kernel (b-a) θ A B (j-k) * seq ((1-θ)*a+θ*b) g j := by
  rw [← splitCost]
  let t := ENNReal.ofReal (grid (b-a) k)
  have ht : 0 < grid (b-a) k := by unfold grid; positivity
  have ht' : 0 < t := ENNReal.ofReal_pos.mpr ht
  have ht'' : 0 < t ^ (-θ) := by unfold t; rw [ENNReal.ofReal_rpow_of_pos ht]; positivity
  rcases eq_or_lt_of_le (le_top : t ^ (-θ) * (A * cost a (tail k g) +
      t * (B * cost b (headPart k g))) ≤ ∞) with he|he
  · exact he.symm ▸ le_top
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp (finiteFactor ht'' he)
  have hz (j : ℕ) : PeetreMaximal.frequencySupportIn
      (0 : Lp ℂ p (volume : Measure (Euclidean d))) (R * (2 : ℝ)^j) := by
    intro w _
    simp
  obtain ⟨x,hx,ex⟩ := hl _ (finiteFactor ha h₁) (fun j => by
    unfold tail; split; exact hg j; exact hz j)
  obtain ⟨y,hy,ey⟩ := hr _ (finiteFactor hb (finiteFactor ht' h₂)) (fun j => by
    unfold headPart; split; exact hz j; exact hg j)
  have hsum := C06_03.synthesisLinear hx hy 1
  have ee : tail k g + headPart k g = g := by
    ext1 j; simp [tail,headPart]; split <;> simp
  rw [one_smul,one_smul,ee] at hsum
  have e : C.left x + C.right y = f := HasSum.unique hsum hs
  rw [← e]
  exact mul_le_mul_right ((C.K_le_cost _ x y).trans (add_le_add ex (mul_le_mul_right ey _))) _

private theorem ep {i : X →ₗ[ℂ] Tempered.Distribution d}
    (h : Choice r a p u N) (hi : Full N i) : endpoint r a p u i := by
  rcases h with rfl | ⟨h,rfl⟩
  · exact .inl hi.1
  · exact .inr ⟨h,hi.1⟩

private def discrete (C : RealCouple ℂ (Tempered.Distribution d) X Y)
    (D θ : ℝ) (q : ℝ≥0∞) (f : Tempered.Distribution d) :=
  eLpNorm (fun k => C.profile θ f (grid D k)) q Measure.count

private theorem ordered [hp : Fact (1 ≤ p)] [hu : Fact (1 ≤ u)]
    [hv : Fact (1 ≤ v)] [hq : Fact (1 ≤ q)]
    (C : RealCouple ℂ (Tempered.Distribution d) X Y)
    (h : a < b) (hθ : 0 < θ) (ht : θ < 1)
    (hn : Choice r a p u N) (hm : Choice r b p v M)
    (hl : Full N C.left) (hr : Full M C.right) :
    ∃ L : ℝ≥0∞, L < ∞ ∧ ∀ f,
    let norm := inhomogeneousBesovNorm r ((1-θ)*a+θ*b) p q f
    norm ≤ discrete C (b-a) θ q f ∧ discrete C (b-a) θ q f ≤ L * norm := by
  obtain ⟨R,hR⟩ := (C06_03.common r).1
  have hlw : tsupport r.low.toFun ⊆ Metric.ball 0 (R+1) := by
    apply Set.Subset.trans _ (Metric.closedBall_subset_ball (show R < R+1 by linarith))
    simpa [InhomogeneousResolution.symbol] using hR.2 0
  have ha := r.annular.innerRadius_pos
  obtain ⟨ψ,-,hb,hf⟩ := (C06_03.common r).2 (R+1) (r.annular.innerRadius/2)
    (r.annular.outerRadius+1) (by have := hR.1; linarith) hlw
    (by linarith) (by linarith) (by linarith)
  obtain ⟨A,hA,hA',hL⟩ := synth (C := R) hn hl (hb a p u) (fun [_] => hf R hR a p u)
  obtain ⟨B,hB,hB',hU⟩ := synth (C := R) hm hr (hb b p v) (fun [_] => hf R hR b p v)
  let w := kernel (b-a) θ A B
  refine ⟨1 + ∑' n, w n, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    kernelFinite (sub_pos.mpr h) hθ ht hA' hB'⟩, ?_⟩
  intro f norm
  refine ⟨(RealBands.lower r a b θ p u v q h hθ ht hp.out hu.out hv.out hq.out C
    (ep hn hl) (ep hm hr) f).2, ?_⟩
  rcases eq_or_lt_of_le (le_top : norm ≤ ∞) with he|he
  · rw [he, ENNReal.mul_top (by positivity)]
    exact le_top
  let s := (1-θ)*a+θ*b
  obtain ⟨g,⟨hg,hg',heq,hs⟩,-⟩ := (hb s p q).1 f he
  have hs' := ((hb s p q).2.choose_spec.2.2 g hg').1
  rw [hs] at hs'
  have hpt := splitBound C hA hB hL hU θ f g hs' (C06_03.analysisSupport hR hg)
  refine (eLpNorm_mono_enorm AEStronglyMeasurable.of_discrete
    (g := fun k : ℤ => ∑' j : ℕ, w (j-k) * seq s g j) (fun k => by
      simpa only [enorm_eq_self] using hpt k)).trans ((young hq.out w (seq s g)).trans ?_)
  change (∑' n, w n) * bNormValue s p q g ≤ _
  rw [heq]
  exact mul_le_mul_left (le_add_self) _

private theorem realize [hp : Fact (1 ≤ p)] [hu : Fact (1 ≤ u)]
    (h : Choice r a p u N) :
    ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℂ Z)
      (i : Z →ₗ[ℂ] Tempered.Distribution d), Function.Injective i ∧ Full N i := by
  have ban : IsDyadicBanach N := by
    rcases h with rfl | ⟨ht,rfl⟩
    · exact (C06_01.inhomogeneousBesovBanach r a p u hp.out hu.out).1
    · exact (C06_01.inhomogeneousTriebelLizorkinBanach r a p u hp.out ht hu.out).1
  obtain ⟨S,hS,core,-⟩ := ban
  let : Norm S := ⟨fun x => (N x.1).toReal⟩
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
  let : NormedSpace ℂ S := NormedSpace.ofCore core
  have mem (f) : f ∈ S ↔ N f < ∞ := by
    change f ∈ (S : Set _) ↔ _
    rw [hS]; rfl
  refine ⟨S, inferInstance, inferInstance, S.subtype, Subtype.val_injective, ?_, ?_⟩
  · intro x
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_toReal ((mem x.val).mp x.property).ne).symm
  · exact fun f hf => ⟨⟨f,(mem f).mpr hf⟩,rfl⟩

private theorem evalContinuous [Fact (1 ≤ p)] [Fact (1 ≤ u)]
    (hd : 1 ≤ d) {i : X →ₗ[ℂ] Tempered.Distribution d}
    (h : Choice r a p u N) (hi : Full N i) (w : Schwartz d) :
    Continuous fun x => i x w := by
  let L : X →ₗ[ℂ] ℂ :=
    { toFun := fun x => i x w
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  obtain ⟨A,D,_,he⟩ := FourierAN06.Scales.inhomogeneous_test_bound (p := p) (q := u) hd a r
  suffices hL : ∀ x, ‖L x‖ ≤ (D * testSeminorm A w) * ‖x‖ from
    (L.mkContinuous _ hL).continuous
  intro x
  have hn : N (i x) < ∞ := (hi.1 x).trans_lt enorm_lt_top
  rw [mul_right_comm, ← toReal_enorm x, ← hi.1]
  rcases h with rfl | ⟨ht,rfl⟩
  · exact (he (i x) w).1 hn
  · exact (he (i x) w).2 ht hn

private theorem lowContinuous [hp : Fact (1 ≤ p)] [hu : Fact (1 ≤ u)]
    {r : InhomogeneousResolution 0} {N : Tempered.Distribution 0 → ℝ≥0∞}
    {i : X →ₗ[ℂ] Tempered.Distribution 0}
    (h : Choice r a p u N) (hi : Full N i) :
    Continuous fun x => lowValue r (i x) := by
  let L := (lowValue r).comp i
  suffices hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ from (L.mkContinuous _ hL).continuous
  intro x
  have he := scalarNorms r a hp.out hu.out (i x)
  have e : ‖L x‖ₑ = ‖x‖ₑ := by
    rw [← hi.1]
    rcases h with rfl | ⟨_,rfl⟩
    · exact he.1.symm
    · exact he.2.symm
  rw [one_mul, ← toReal_enorm (L x), e, toReal_enorm]

-- Test evaluations separate distributions. In dimension zero the low block suffices.
private theorem closed [Fact (1 ≤ p)] [Fact (1 ≤ u)] [Fact (1 ≤ v)]
    {i : X →ₗ[ℂ] Tempered.Distribution d} {j : Y →ₗ[ℂ] Tempered.Distribution d}
    (hn : Choice r a p u N) (hm : Choice r b p v M)
    (hl : Full N i) (hr : Full M j) :
    IsClosed {z : X × Y | i z.1 + j z.2 = 0} := by
  cases d with
  | zero =>
    have e : {z : X × Y | i z.1 + j z.2 = 0} =
        {z | lowValue r (i z.1) + lowValue r (j z.2) = 0} := by
      ext z
      simp only [mem_ofPred_eq, ← map_add, map_eq_zero_iff _ (lowInj r)]
    rw [e]
    exact isClosed_eq (((lowContinuous hn hl).comp continuous_fst).add
      ((lowContinuous hm hr).comp continuous_snd)) continuous_const
  | succ d =>
    have e : {z : X × Y | i z.1 + j z.2 = 0} =
        ⋂ w : Schwartz (d+1), {z | i z.1 w + j z.2 w = 0} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h w
        exact congrArg (fun T : Tempered.Distribution (d+1) => T w) h
      · intro h
        ext w
        exact h w
    rw [e]
    exact isClosed_iInter fun w => isClosed_eq
      (((evalContinuous (by omega) hn hl w).comp continuous_fst).add
        ((evalContinuous (by omega) hm hr w).comp continuous_snd)) continuous_const

private def swap (C : RealCouple ℂ (Tempered.Distribution d) X Y) :
    RealCouple ℂ (Tempered.Distribution d) Y X where
  left := C.right
  right := C.left
  left_injective := C.right_injective
  right_injective := C.left_injective
  closed_kernel := by
    convert C.closed_kernel.preimage (continuous_swap (X := Y) (Y := X)) using 1
    ext z
    simp [add_comm]

private theorem swapK (C : RealCouple ℂ (Tempered.Distribution d) X Y)
    (f : Tempered.Distribution d) {t : ℝ} (ht : 0 < t) :
    C.K t f = ENNReal.ofReal t * (swap C).K t⁻¹ f := by
  have hn := (ENNReal.ofReal_pos.mpr ht).ne'
  apply le_antisymm
  · rw [← ENNReal.inv_mul_le_iff hn ENNReal.ofReal_ne_top]
    apply le_sInf
    rintro _ ⟨y,x,rfl,rfl⟩
    change (ENNReal.ofReal t)⁻¹ * C.K t (C.right y + C.left x) ≤ _
    rw [add_comm (C.right y), ENNReal.ofReal_inv_of_pos ht]
    refine (mul_le_mul_right (C.K_le_cost t x y) _).trans ?_
    rw [mul_add, ENNReal.inv_mul_cancel_left hn ENNReal.ofReal_ne_top, add_comm]
  · apply le_sInf
    rintro _ ⟨x,y,rfl,rfl⟩
    rw [add_comm (C.left x)]
    refine (mul_le_mul_right ((swap C).K_le_cost t⁻¹ y x) _).trans ?_
    rw [mul_add, ENNReal.ofReal_inv_of_pos ht,
      ENNReal.mul_inv_cancel_left hn ENNReal.ofReal_ne_top, add_comm]

-- Inversion of the parameter acts on the geometric grid by negating its index.
private theorem swapDiscrete (C : RealCouple ℂ (Tempered.Distribution d) X Y)
    (D θ : ℝ) (q : ℝ≥0∞) (f : Tempered.Distribution d) :
    discrete C D θ q f = discrete (swap C) D (1-θ) q f := by
  let g := fun k => (swap C).profile (1-θ) f (grid D k)
  have e : (fun k => C.profile θ f (grid D k)) = g ∘ Neg.neg := by
    funext k
    have ht : 0 < grid D k := by unfold grid; positivity
    have hinv : grid D (-k) = (grid D k)⁻¹ := by
      unfold grid
      rw [← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      simp
    simp only [Function.comp_apply,g,RealCouple.profile,hinv,swapK C f ht,
      ENNReal.ofReal_inv_of_pos ht, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg]
    rw [← mul_assoc, show 1-θ = -θ+1 by ring,
      ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
      ENNReal.rpow_one]
  unfold discrete
  rw [e]
  exact eLpNorm_comp_measurePreserving (g := g) AEStronglyMeasurable.of_discrete
    (Measure.measurePreserving_neg Measure.count)

private theorem both [Fact (1 ≤ p)] [Fact (1 ≤ u)] [Fact (1 ≤ v)] [Fact (1 ≤ q)]
    (C : RealCouple ℂ (Tempered.Distribution d) X Y)
    (h : a ≠ b) (hθ : 0 < θ) (ht : θ < 1)
    (hn : Choice r a p u N) (hm : Choice r b p v M)
    (hl : Full N C.left) (hr : Full M C.right) :
    ∃ D : ℝ, 0 < D ∧ ∃ L : ℝ≥0∞, L < ∞ ∧ ∀ f,
    let norm := inhomogeneousBesovNorm r ((1-θ)*a+θ*b) p q f
    norm ≤ discrete C D θ q f ∧ discrete C D θ q f ≤ L * norm := by
  rcases lt_or_gt_of_ne h with hab|hba
  · exact ⟨b-a,sub_pos.mpr hab,ordered C hab hθ ht hn hm hl hr⟩
  obtain ⟨L,hL,he⟩ := ordered (q := q) (swap C) hba (sub_pos.mpr ht)
    (by linarith : 1-θ < 1) hm hn hr hl
  refine ⟨a-b,sub_pos.mpr hba,L,hL,fun f => ?_⟩
  rw [swapDiscrete, show (1-θ)*a+θ*b = (1-(1-θ))*b+(1-θ)*a by ring]
  exact he f

/-- The estimates hold for every isometric realization of the full endpoints. -/
theorem interpolation_of_full [Fact (1 ≤ p)] [Fact (1 ≤ u)] [Fact (1 ≤ v)] [hq : Fact (1 ≤ q)]
    (C : RealCouple ℂ (Tempered.Distribution d) X Y)
    (h : a ≠ b) (hθ : 0 < θ) (ht : θ < 1)
    (hn : Choice r a p u N) (hm : Choice r b p v M)
    (hl : Full N C.left) (hr : Full M C.right) :
    C.space θ q = InhomogeneousBesov r ((1-θ)*a+θ*b) p q ∧
    EquivalentDyadicNorms (C.size θ q) (inhomogeneousBesovNorm r ((1-θ)*a+θ*b) p q) := by
  obtain ⟨D,hD,L,hL,hd⟩ := both (q := q) C h hθ ht hn hm hl hr
  obtain ⟨A,B,hA,hA',hB,hB',hc⟩ := RealBands.comparison D θ q hD hθ ht hq.out
  let s := (1-θ)*a+θ*b
  let n := inhomogeneousBesovNorm r s p q
  have low (f) : n f ≤ A⁻¹ * C.size θ q f := by
    apply (hd f).1.trans
    rw [← ENNReal.mul_le_mul_iff_right hA.ne' hA'.ne,
      ENNReal.mul_inv_cancel_left hA.ne' hA'.ne]
    exact (hc C f).1
  have high (f) : C.size θ q f ≤ B * (1+L) * n f := by
    rw [mul_assoc]
    exact (hc C f).2.trans (mul_le_mul_right
      ((hd f).2.trans (mul_le_mul_left le_add_self _)) _)
  have ha := ENNReal.inv_lt_top.mpr hA
  have hb := ENNReal.mul_lt_top hB' (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hL⟩)
  constructor
  · ext f
    change f ∈ C.space θ q ↔ n f < ∞
    constructor
    · exact fun hf => (low f).trans_lt (ENNReal.mul_lt_top ha hf.2.2.2)
    intro hf
    refine ⟨⟨hθ,ht⟩,hq.out,(C.K_lt_top_iff 1 f).mp ?_,
      (high f).trans_lt (ENNReal.mul_lt_top hb hf)⟩
    have he : discrete C D θ q f < ∞ := (hd f).2.trans_lt (ENNReal.mul_lt_top hL hf)
    have hx := (enorm_le_eLpNorm_count (fun k => C.profile θ f (grid D k)) 0
      (zero_lt_one.trans_le hq.out).ne').trans_lt he
    simpa [RealCouple.profile,grid] using hx
  · refine ⟨(A⁻¹).toNNReal,(B*(1+L)).toNNReal,
      ENNReal.toNNReal_pos (ENNReal.inv_pos.mpr hA'.ne).ne' ha.ne,
      ENNReal.toNNReal_pos (by positivity) hb.ne, fun f => ?_⟩
    rw [ENNReal.coe_toNNReal ha.ne, ENNReal.coe_toNNReal hb.ne]
    exact ⟨low f,high f⟩

theorem interpolation : interpolationType := by
  intro d r a b θ p u v q h hθ ht hp hu hv hq N M hn hm
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ u) := ⟨hu⟩
  let : Fact (1 ≤ v) := ⟨hv⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨X,_,_,i,hi,hl⟩ := realize hn
  obtain ⟨Y,_,_,j,hj,hr⟩ := realize hm
  let C : RealCouple ℂ (Tempered.Distribution d) X Y :=
    ⟨i,j,hi,hj,closed hn hm hl hr⟩
  exact ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,C,hl,hr,
    interpolation_of_full C h hθ ht hn hm hl hr⟩

end JointAnalysis.AN11.C06_04
