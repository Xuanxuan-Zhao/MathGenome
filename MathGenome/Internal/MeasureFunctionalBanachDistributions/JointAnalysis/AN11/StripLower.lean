import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.StripLower
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.StripArrays
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

noncomputable section
open MeasureTheory Specs.AN06.Fourier Specs.FourierAN06.Scales Complex.HadamardThreeLines
open scoped ENNReal
namespace JointAnalysis.AN11.StripLower
open StripArrays
variable {d k m : ℕ}

lemma dual_gt {p : ℝ} (hp : 1 < p) : 1 < dual p :=
  (Real.holderConjugate_iff.mp (Real.HolderConjugate.conjExponent hp).symm).1

lemma pos {p : ℝ} (hp : 1 < p) : 0 < ENNReal.ofReal p :=
  zero_lt_one.trans (ENNReal.one_lt_ofReal.mpr hp)

lemma holder {α : Type} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ} (hp : 1 < p) {a b : α → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x * b x ∂μ) ≤ eLpNorm a (ENNReal.ofReal p) μ *
      eLpNorm b (ENNReal.ofReal (dual p)) μ := by
  rw [eLpNorm_eq_eLpNorm' (pos hp).ne' ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (pos (dual_gt hp)).ne' ENNReal.ofReal_ne_top hb.aestronglyMeasurable,
    ENNReal.toReal_ofReal (zero_le_one.trans hp.le),
    ENNReal.toReal_ofReal (zero_le_one.trans (dual_gt hp).le)]
  simpa only [eLpNorm', enorm_eq_self, Pi.mul_apply,Real.conjExponent,dual] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp)
      ha.aemeasurable hb.aemeasurable

def mag (s : ℝ) (u : ℕ → Euclidean d → ℂ) (l : ℕ) (x : Euclidean d) :=
  dyadicWeight s l * ‖u l x‖ₑ

lemma mag_meas {u : ℕ → Euclidean d → ℂ} (hu : ∀ l, Measurable (u l)) (s : ℝ) (l : ℕ) :
    Measurable (mag s u l) := measurable_const.mul (hu l).enorm

lemma mag_cancel (s : ℝ) (u v : ℕ → Euclidean d → ℂ) (l : ℕ) (x : Euclidean d) :
    ‖u l x * v l x‖ₑ = mag s u l x * mag (-s) v l x := by
  unfold mag dyadicWeight
  rw [enorm_mul, mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_neg, add_neg_cancel]
  simp

lemma row_meas {u : ℕ → Euclidean d → ℂ} (hu : ∀ l, Measurable (u l))
    (s : ℝ) {q : ℝ} (hq : 1 < q) :
    Measurable (fun x => eLpNorm (fun l => mag s u l x) (ENNReal.ofReal q) Measure.count) := by
  have h (x : Euclidean d) := eLpNorm_eq_eLpNorm' (μ := Measure.count) (pos hq).ne'
    ENNReal.ofReal_ne_top (Measurable.of_discrete (f := fun l => mag s u l x)).aestronglyMeasurable
  simp_rw [h, eLpNorm', enorm_eq_self, lintegral_count]
  apply Measurable.pow_const
  exact Measurable.tsum (fun l => (mag_meas hu s l).pow_const _)

lemma test_meas {i : Euclidean d → Fin m} {g : Table (k+1) m} (hi : Measurable i) (l : ℕ) :
    Measurable (test i g l) := (Measurable.of_discrete (f := g (level k l))).comp hi

lemma mag_norm {u : ℕ → Euclidean d → ℂ} (hu : ∀ l, Measurable (u l))
    (s : ℝ) (l : ℕ) (p : ℝ≥0∞) :
    eLpNorm (mag s u l) p volume = dyadicWeight s l * eLpNorm (u l) p volume := by
  unfold mag
  rw [eLpNorm_const_mul_ennreal (hu l).enorm.aestronglyMeasurable,
    eLpNorm_enorm _ (hu l).aestronglyMeasurable]

/-- Weighted Hölder. In the Triebel–Lizorkin case we first move the finite sum inside the spatial integral. -/
lemma pair_le (f : Bool) (s : ℝ) {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (u : Ambient d) {i : Euclidean d → Fin m} {g : Table (k+1) m} (hi : Measurable i) :
    ‖pairing u i g‖ₑ ≤ mixedNorm f s p q (values u) *
      mixedNorm f (-s) (dual p) (dual q) (test i g) := by
  let a := mag s (values u)
  let b := mag (-s) (test i g)
  have hu : ∀ l, Measurable (values u l) := fun l => (u l).measurable
  have hv : ∀ l, Measurable (test i g l) := test_meas hi
  have ha : ∀ l, Measurable (a l) := mag_meas hu s
  have hb : ∀ l, Measurable (b l) := mag_meas hv (-s)
  have h : ‖pairing u i g‖ₑ ≤ ∑ l ∈ Finset.range k, ∫⁻ x, a l x * b l x := by
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    exact lintegral_congr (mag_cancel s (values u) (test i g) l)
  apply h.trans
  cases f
  · let A := fun l => eLpNorm (a l) (ENNReal.ofReal p) volume
    let B := fun l => eLpNorm (b l) (ENNReal.ofReal (dual p)) volume
    have hh := holder Measure.count hq (Measurable.of_discrete (f := A))
      (Measurable.of_discrete (f := B))
    rw [lintegral_count] at hh
    refine (ENNReal.sum_le_tsum _).trans ((ENNReal.tsum_le_tsum
      (fun l => holder volume hp (ha l) (hb l))).trans (hh.trans_eq ?_))
    simp only [mixedNorm, Bool.false_eq_true, ↓reduceIte, besovExpression]
    congr 1 <;> congr 1 <;> funext l
    · exact mag_norm hu s l _
    · exact mag_norm hv (-s) l _
  · rw [← lintegral_finsetSum (f := fun l x => a l x * b l x) _ (fun l _ => (ha l).mul (hb l))]
    refine le_trans ?_ (holder volume hp (row_meas hu s hq) (row_meas hv (-s) (dual_gt hq)))
    apply lintegral_mono
    intro x
    have hh := holder Measure.count hq (Measurable.of_discrete (f := fun l => a l x))
      (Measurable.of_discrete (f := fun l => b l x))
    rw [lintegral_count] at hh
    exact (ENNReal.sum_le_tsum _).trans hh

lemma local_of_bound {f : Bool} {s p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {u : Ambient d} (h : mixedNorm f s p q (values u) < ∞) (l : ℕ) :
    LocallyIntegrable ⇑(u l) volume := by
  have hu : ∀ j, Measurable (values u j) := fun j => (u j).measurable
  have hb : dyadicWeight s l * eLpNorm (values u l) (ENNReal.ofReal p) volume < ∞ := by
    refine lt_of_le_of_lt ?_ h
    cases f
    · simpa only [enorm_eq_self, mixedNorm, Bool.false_eq_true, ↓reduceIte, besovExpression] using enorm_le_eLpNorm_count
        (fun j : ℕ => dyadicWeight s j * eLpNorm (values u j) (ENNReal.ofReal p) volume)
        l (pos hq).ne'
    · rw [← mag_norm hu]
      refine eLpNorm_mono_enorm (mag_meas hu s l).aestronglyMeasurable (fun x => ?_)
      simp only [enorm_eq_self]
      exact enorm_le_eLpNorm_count (fun j => mag s (values u) j x) l (pos hq).ne'
  have hw : dyadicWeight s l ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hf : MemLp ⇑(u l) (ENNReal.ofReal p) volume := by
    rcases ENNReal.mul_lt_top_iff.mp hb with h'|h'|h'
    · exact h'.2
    · contradiction
    · exact h'.trans_lt ENNReal.zero_lt_top
  exact hf.locallyIntegrable (ENNReal.one_lt_ofReal.mpr hp).le

lemma exponent {θ p u v : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (hu : 1 < u) (hv : 1 < v) (h : 1/p = (1-θ)/u + θ/v) :
    1 < p ∧ 1 / dual p = (1-θ) / dual u + θ / dual v := by
  have hp : 0 < p := one_div_pos.mp (h.symm ▸
    add_pos (div_pos (sub_pos.mpr ht') (zero_lt_one.trans hu))
      (div_pos ht (zero_lt_one.trans hv)) : 0 < 1/p)
  have hp' : 1 < p := by
    have hi : 1/p < 1 := by
      rw [h]
      linarith [div_lt_self (sub_pos.mpr ht') hu, div_lt_self ht hv]
    simpa using (div_lt_iff₀ hp).mp hi
  have e {r : ℝ} (hr : 1 < r) : 1 / dual r = 1 - 1/r := by
    rw [eq_sub_iff_add_eq, add_comm, one_div, one_div]
    exact (Real.holderConjugate_iff.mp (Real.HolderConjugate.conjExponent hr)).2
  refine ⟨hp', ?_⟩
  rw [e hp',h,div_eq_mul_one_div (1-θ) (dual u),div_eq_mul_one_div θ (dual v),e hu,e hv]
  ring

lemma table_b {i : Euclidean d → Fin m} (hi : Measurable i) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (s : ℝ) {g : Table (k+1) m} (hz : ∀ b, g (Fin.last k) b = 0) :
    mixed Measure.count volume (level k) i p q (fun a _ => logWeight s a) g =
      mixedNorm false s p q (test i g) := by
  have h := mixed_b i hi (pos hp) ENNReal.ofReal_lt_top (pos hq) ENNReal.ofReal_lt_top s g hz
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hp.le),
    ENNReal.toReal_ofReal (zero_le_one.trans hq.le)] at h
  exact h

lemma table_f {i : Euclidean d → Fin m} (hi : Measurable i) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (s : ℝ) {g : Table (k+1) m} (hz : ∀ b, g (Fin.last k) b = 0) :
    mixed volume Measure.count i (level k) q p (fun _ a => logWeight s a) (fun b a => g a b) =
      mixedNorm true s p q (test i g) := by
  have h := mixed_f i hi (pos hp) ENNReal.ofReal_lt_top (pos hq) ENNReal.ofReal_lt_top s g hz
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hp.le),
    ENNReal.toReal_ofReal (zero_le_one.trans hq.le)] at h
  exact h

lemma transpose_regular {n : ℕ} {F : ℂ → Table n m} (h : Regular F) :
    Regular (fun z a b => F z b a) := by
  refine ⟨differentiable_pi.mpr fun a => differentiable_pi.mpr fun b =>
    differentiable_pi.mp (differentiable_pi.mp h.1 b) a, ?_⟩
  obtain ⟨M,hM⟩ := h.2
  use M
  rintro _ ⟨z,hz,rfl⟩
  refine le_trans ?_ (hM ⟨z,hz,rfl⟩)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  exact (norm_le_pi_norm (F z b) a).trans (norm_le_pi_norm (F z) b)

lemma test_strip (f : Bool) (θ s₀ s₁ p₀ p₁ q₀ q₁ p q : ℝ)
    (ht : 0 < θ) (ht' : θ < 1) (hp₀ : 1 < p₀) (hp₁ : 1 < p₁)
    (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (ep : 1/p = (1-θ)/p₀ + θ/p₁) (eq : 1/q = (1-θ)/q₀ + θ/q₁)
    {i : Euclidean d → Fin m} {g : Table (k+1) m} (hg : SimpleTest i g) :
    let N := mixedNorm f ((1-θ)*s₀+θ*s₁) p q (test i g)
    ∃ G : ℂ → Table (k+1) m, Regular G ∧ G θ = g ∧
      (∀ z a b, g a b = 0 → G z a b = 0) ∧
      (∀ t : ℝ, mixedNorm f s₀ p₀ q₀ (test i (G (t * Complex.I))) = N) ∧
      (∀ t : ℝ, mixedNorm f s₁ p₁ q₁ (test i (G (1 + t * Complex.I))) = N) := by
  have hp := (exponent ht ht' hp₀ hp₁ ep).1
  have hq := (exponent ht ht' hq₀ hq₁ eq).1
  cases f
  · obtain ⟨G,hG,hθ,hz,h₀,h₁⟩ := powers Measure.count volume (level k) i θ p₀ p₁ q₀ q₁ p q
      (fun a _ => logWeight s₀ a) (fun a _ => logWeight s₁ a) g ht ht' hp₀ hp₁ hq₀ hq₁ ep eq
    have hlast (z) (b) := hz z _ b (hg.2.1 b)
    simp_rw [logWeight_affine, table_b hg.1 hp hq _ hg.2.1] at h₀ h₁
    exact ⟨G,hG,hθ,hz,fun t => (table_b hg.1 hp₀ hq₀ _ (hlast _)).symm.trans (h₀ t),
      fun t => (table_b hg.1 hp₁ hq₁ _ (hlast _)).symm.trans (h₁ t)⟩
  · obtain ⟨G,hG,hθ,hz,h₀,h₁⟩ := powers volume Measure.count i (level k) θ q₀ q₁ p₀ p₁ q p
      (fun _ a => logWeight s₀ a) (fun _ a => logWeight s₁ a) (fun b a => g a b)
      ht ht' hq₀ hq₁ hp₀ hp₁ eq ep
    let H := fun z a b => G z b a
    have hlast (z) (b) : H z (Fin.last k) b = 0 := hz z b _ (hg.2.1 b)
    simp_rw [logWeight_affine, table_f hg.1 hp hq _ hg.2.1] at h₀ h₁
    exact ⟨H,transpose_regular hG,by simp [H,hθ],fun z a b => hz z b a,
      fun t => (table_f hg.1 hp₀ hq₀ _ (hlast _)).symm.trans (h₀ t),
      fun t => (table_f hg.1 hp₁ hq₁ _ (hlast _)).symm.trans (h₁ t)⟩

variable {i : Euclidean d → Fin m} {g : Table (k+1) m}

lemma bounded_support (hg : SimpleTest i g) :
    ∃ K : Set (Euclidean d), IsCompact K ∧ ∀ l x, x ∉ K → test i g l x = 0 := by
  classical
  let S := ⋃ a, ⋃ b, if g a b = 0 then ∅ else i ⁻¹' {b}
  have hs : Bornology.IsBounded S := by
    refine Bornology.isBounded_iUnion.mpr fun a => Bornology.isBounded_iUnion.mpr fun b => ?_
    split
    · exact Bornology.isBounded_empty
    · exact hg.2.2 _ _ ‹_›
  refine ⟨closure S, hs.isCompact_closure, fun l x hx => ?_⟩
  by_contra hn
  apply hx
  apply subset_closure
  exact Set.mem_iUnion.mpr ⟨level k l, Set.mem_iUnion.mpr ⟨i x, by
    rw [ite_eq_right (show g (level k l) (i x) ≠ 0 from hn)]
    rfl⟩⟩

lemma finite_norm {α : Type} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hs : MeasurableSet S) (hf : μ S < ∞) {u : α → ℝ≥0∞} (hu : Measurable u)
    (hz : ∀ x, x ∉ S → u x = 0) (hr : (Set.range u).Finite) (ht : ∀ x, u x < ∞)
    (p : ℝ≥0∞) : eLpNorm u p μ < ∞ := by
  rcases isEmpty_or_nonempty α with he|hne
  · simp [Subsingleton.elim u 0]
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Set.exists_max_image (Set.range u) id hr (Set.range_nonempty u)
  refine (eLpNorm_mono_enorm hu.aestronglyMeasurable (g := S.indicator (fun _ => u x)) ?_).trans_lt
    ((eLpNorm_indicator_const_le _ _ hs.nullMeasurableSet).trans_lt ?_)
  · intro y
    by_cases hy : y ∈ S
    · simpa [hy] using hx (u y) ⟨y,rfl⟩
    · simp [hy,hz y hy]
  · rw [enorm_eq_self]
    exact ENNReal.mul_lt_top (ht x) (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf.ne)

lemma vanishes (hg : SimpleTest i g) (l : ℕ) (hl : l ∉ Finset.range k) (x) :
    test i g l x = 0 := by
  have he : level k l = Fin.last k := Fin.ext (min_eq_right (by simp at hl; omega))
  change g (level k l) _ = 0
  rw [he,hg.2.1]

lemma finite_count {u : ℕ → ℝ≥0∞} (hz : ∀ l, l ∉ Finset.range k → u l = 0)
    (ht : ∀ l, u l < ∞) (p : ℝ≥0∞) : eLpNorm u p Measure.count < ∞ := by
  refine finite_norm (Finset.measurableSet (Finset.range k)) (by simp)
    Measurable.of_discrete hz ?_ ht p
  apply (((Finset.range k).finite_toSet.image u).insert 0).subset
  rintro _ ⟨l,rfl⟩
  by_cases h : l ∈ Finset.range k
  · exact Or.inr ⟨l,h,rfl⟩
  · exact Or.inl (hz l h)

lemma test_finite (hg : SimpleTest i g) (f : Bool) (s p : ℝ) {q : ℝ} (hq : 1 < q) :
    mixedNorm f s p q (test i g) < ∞ := by
  obtain ⟨K,hK,hz⟩ := bounded_support hg
  have hw (l : ℕ) : dyadicWeight s l < ∞ := ENNReal.ofReal_lt_top
  have hm : ∀ l, Measurable (test i g l) := test_meas hg.1
  cases f
  · refine finite_count (k := k) ?_ ?_ _
    · intro l hl
      simp [show test i g l = 0 from funext (vanishes hg l hl)]
    · intro l
      rw [← mag_norm hm]
      refine finite_norm hK.measurableSet hK.measure_lt_top (mag_meas hm s l)
        (fun x hx => by simp [mag,hz l x hx]) ?_
        (fun x => ENNReal.mul_lt_top (hw l) (enorm_lt_top)) _
      exact (Set.finite_range (fun b => dyadicWeight s l * ‖g (level k l) b‖ₑ)).subset
        (by rintro _ ⟨x,rfl⟩; exact ⟨i x,rfl⟩)
  · refine finite_norm hK.measurableSet hK.measure_lt_top (row_meas hm s hq) ?_ ?_ ?_ _
    · intro x hx
      simp [mag,fun l => hz l x hx]
    · exact (Set.finite_range (fun b => eLpNorm (fun l : ℕ => dyadicWeight s l *
        ‖g (level k l) b‖ₑ) (ENNReal.ofReal q) Measure.count)).subset
        (by rintro _ ⟨x,rfl⟩; exact ⟨i x,rfl⟩)
    · intro x
      exact finite_count (k := k) (fun l hl => by simp [vanishes hg l hl x])
        (fun l => ENNReal.mul_lt_top (hw l) enorm_lt_top) _

abbrev Local (u : Ambient d) := ∀ l, LocallyIntegrable ⇑(u l) volume

lemma integ {u : Ambient d} (hu : Local u) (hg : SimpleTest i g) (l : ℕ) :
    Integrable (fun x => u l x * test i g l x) volume := by
  obtain ⟨K,hK,hz⟩ := bounded_support hg
  apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
  · exact ((hu l).integrableOn_isCompact hK).mul_bdd
      (test_meas hg.1 l).aestronglyMeasurable (c := ‖g‖)
      (Filter.Eventually.of_forall fun x =>
        (norm_le_pi_norm (g (level k l)) (i x)).trans (norm_le_pi_norm g _))
  · intro x hx
    by_contra hn
    exact hx (by simp [hz l x hn])

lemma pairing_add {u v : Ambient d} (hu : Local u) (hv : Local v) (hg : SimpleTest i g) :
    pairing (u+v) i g = pairing u i g + pairing v i g := by
  unfold pairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_add (integ hu hg l) (integ hv hg l)]
  apply integral_congr_ae
  filter_upwards [AEEqFun.coeFn_add (u l) (v l)] with x hx
  simp only [Pi.add_apply] at *
  rw [hx,add_mul]

lemma pairing_smul (u : Ambient d) (c : ℂ) :
    pairing (c • u) i g = c • pairing u i g := by
  unfold pairing
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [AEEqFun.coeFn_smul c (u l)] with x hx
  simp only [Pi.smul_apply] at *
  rw [hx,smul_mul_assoc]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {C : RealCouple ℂ (Ambient d) X Y}

def Endpoint (A : X →ₗ[ℂ] Ambient d) (f : Bool) (s p q : ℝ) :=
  1 < p ∧ 1 < q ∧ ∀ x, mixedNorm f s p q (values (A x)) ≤ ‖x‖ₑ

variable {f : Bool} {s p q s₀ s₁ p₀ p₁ q₀ q₁ : ℝ}

lemma Endpoint.localInt {A : X →ₗ[ℂ] Ambient d} (h : Endpoint A f s p q) (x) : Local (A x) :=
  local_of_bound h.1 h.2.1 ((h.2.2 x).trans_lt enorm_lt_top)

lemma sum_local (h₀ : Endpoint C.left f s₀ p₀ q₀) (h₁ : Endpoint C.right f s₁ p₁ q₁)
    (z : C.StripSum) : Local (C.sumValue z) := by
  obtain ⟨w,rfl,_⟩ := Submodule.Quotient.norm_mk_lt z zero_lt_one
  rw [C.sumValue_mk]
  exact fun l => ((h₀.localInt w.fst l).add (h₁.localInt w.snd l)).congr
    (AEEqFun.coeFn_add _ _).symm

lemma Endpoint.bound {A : X →ₗ[ℂ] Ambient d} (h : Endpoint A f s p q)
    (hg : SimpleTest i g) (x) :
    ‖pairing (A x) i g‖ ≤ (mixedNorm f (-s) (dual p) (dual q) (test i g)).toReal * ‖x‖ := by
  have ht := test_finite hg f (-s) (dual p) (dual_gt h.2.1)
  have hb := (pair_le f s h.1 h.2.1 (A x) (g := g) hg.1).trans
    (mul_le_mul_of_nonneg_right (h.2.2 x) bot_le)
  simpa [ENNReal.toReal_mul,mul_comm] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top ht).ne hb

def evaluator (h₀ : Endpoint C.left f s₀ p₀ q₀) (h₁ : Endpoint C.right f s₁ p₁ q₁)
    (hg : SimpleTest i g) : C.StripSum →L[ℂ] ℂ := by
  let L : C.StripSum →ₗ[ℂ] ℂ :=
    { toFun := fun z => pairing (C.sumValue z) i g
      map_add' := fun z w => by rw [map_add, pairing_add (sum_local h₀ h₁ z) (sum_local h₀ h₁ w) hg]
      map_smul' := fun c z => by rw [map_smul, pairing_smul]; rfl }
  let a := (mixedNorm f (-s₀) (dual p₀) (dual q₀) (test i g)).toReal
  let b := (mixedNorm f (-s₁) (dual p₁) (dual q₁) (test i g)).toReal
  refine ⟨L, (Submodule.isQuotientMap_mkQ (LinearMap.ker C.sumMap)).continuous_iff.mpr ?_⟩
  let P := L.comp (LinearMap.ker C.sumMap).mkQ
  suffices hb : ∀ w, ‖P w‖ ≤ max a b * ‖w‖ from (P.mkContinuous _ hb).continuous
  intro w
  change ‖pairing (C.sumValue (Submodule.Quotient.mk w)) i g‖ ≤ _
  rw [C.sumValue_mk, pairing_add (h₀.localInt _) (h₁.localInt _) hg,
    WithLp.prod_norm_eq_of_L1, mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((h₀.bound hg _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((h₁.bound hg _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))

def mask (g w : Table (k+1) m) : Table (k+1) m := fun a b => if g a b = 0 then 0 else w a b

lemma masked (hg : SimpleTest i g) (w) : SimpleTest i (mask g w) := by
  refine ⟨hg.1, fun b => by simp [mask,hg.2.1], fun a b h => hg.2.2 a b ?_⟩
  exact fun he => h (by simp [mask,he])

/-- Mask the unused cells so that even arbitrary table coefficients define bounded functionals on the sum. -/
def family (h₀ : Endpoint C.left f s₀ p₀ q₀) (h₁ : Endpoint C.right f s₁ p₁ q₁)
    (hg : SimpleTest i g) : Table (k+1) m →L[ℂ] C.StripSum →L[ℂ] ℂ := by
  refine LinearMap.toContinuousLinearMap ?_
  refine { toFun := fun w => evaluator h₀ h₁ (masked hg w)
           map_add' := ?_
           map_smul' := ?_ }
  · intro w v
    ext1 z
    let u := C.sumValue z
    change pairing u i (mask g (w+v)) = pairing u i (mask g w) + pairing u i (mask g v)
    unfold pairing
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_add (integ (sum_local h₀ h₁ z) (masked hg w) l)
      (integ (sum_local h₀ h₁ z) (masked hg v) l)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [test,mask,Pi.add_apply,u]
    split <;> simp [mul_add]
  · intro c w
    ext1 z
    let u := C.sumValue z
    change pairing u i (mask g (c • w)) = c • pairing u i (mask g w)
    unfold pairing
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [test,mask,Pi.smul_apply]
    split <;> simp [mul_left_comm]

lemma family_apply (h₀ : Endpoint C.left f s₀ p₀ q₀) (h₁ : Endpoint C.right f s₁ p₁ q₁)
    (hg : SimpleTest i g) {w} (hw : ∀ a b, g a b = 0 → w a b = 0) (z : C.StripSum) :
    family h₀ h₁ hg w z = pairing (C.sumValue z) i w := by
  change pairing _ _ (mask g w) = _
  have he : mask g w = w := by
    ext a b
    unfold mask
    split
    · exact (hw a b ‹_›).symm
    · rfl
  rw [he]

lemma three_lines {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (hc : ContinuousOn F (verticalClosedStrip 0 1))
    (hf : DifferentiableOn ℂ F (verticalStrip 0 1))
    (hbF : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1)) {G : ℂ → Table (k+1) m} (hG : Regular G)
    (T : Table (k+1) m →L[ℂ] E →L[ℂ] ℂ) {M θ : ℝ} (hM : 0 ≤ M)
    (ht : 0 < θ) (ht' : θ < 1)
    (h₀ : ∀ t : ℝ, ‖T (G (t * Complex.I)) (F (t * Complex.I))‖ ≤ M)
    (h₁ : ∀ t : ℝ, ‖T (G (1 + t * Complex.I)) (F (1 + t * Complex.I))‖ ≤ M) :
    ‖T (G θ) (F θ)‖ ≤ M := by
  let H := fun z => T (G z) (F z)
  have hd : DiffContOnCl ℂ H (verticalStrip 0 1) := by
    refine ⟨(T.differentiable.comp hG.1).differentiableOn.clm_apply hf,
      ((T.continuous.comp hG.1.continuous).continuousOn.clm_apply hc).mono ?_⟩
    exact closure_minimal (fun _ hz => Set.Ioo_subset_Icc_self hz)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hb : BddAbove ((norm ∘ H) '' verticalClosedStrip 0 1) := by
    obtain ⟨a,ha⟩ := hG.2
    obtain ⟨b,hb⟩ := hbF
    use ‖T‖ * a * b
    rintro _ ⟨z,hz,rfl⟩
    have ha' : ‖G z‖ ≤ a := ha ⟨z,hz,rfl⟩
    have hb' : ‖F z‖ ≤ b := hb ⟨z,hz,rfl⟩
    exact ((T (G z)).le_opNorm _).trans (mul_le_mul
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))) hb'
      (norm_nonneg _) (mul_nonneg T.opNorm_nonneg ((norm_nonneg _).trans ha')))
  have hz : (θ : ℂ) ∈ verticalClosedStrip 0 1 := ⟨ht.le,ht'.le⟩
  refine (norm_le_interp_of_mem_verticalClosedStrip₀₁' H (a := M) (b := M) hz hd hb ?_ ?_).trans ?_
  · intro z he
    have e := Complex.re_add_im z
    rw [show z.re = 0 from he, Complex.ofReal_zero, zero_add] at e
    exact e ▸ h₀ z.im
  · intro z he
    have e := Complex.re_add_im z
    rw [show z.re = 1 from he, Complex.ofReal_one] at e
    exact e ▸ h₁ z.im
  · rw [← Real.rpow_add' hM (by rw [sub_add_cancel]; norm_num), sub_add_cancel, Real.rpow_one]

theorem lower_of_norming (hn : normingType) : lowerType := by
  intro d X Y _ _ _ _ C f θ s₀ s₁ p₀ p₁ q₀ q₁ p q ht ht' hp₀ hp₁ hq₀ hq₁ ep eq hL hR F
  have L : Endpoint C.left f s₀ p₀ q₀ := ⟨hp₀,hq₀,hL⟩
  have R : Endpoint C.right f s₁ p₁ q₁ := ⟨hp₁,hq₁,hR⟩
  obtain ⟨hp,dp⟩ := exponent ht ht' hp₀ hp₁ ep
  obtain ⟨hq,dq⟩ := exponent ht ht' hq₀ hq₁ eq
  apply (hn f _ p q hp hq _ (sum_local L R _) _).mpr
  intro k m i g hg
  obtain ⟨G,hG,hθ,hz,h₀,h₁⟩ := test_strip f θ (-s₀) (-s₁) _ _ _ _ _ _ ht ht'
    (dual_gt hp₀) (dual_gt hp₁) (dual_gt hq₀) (dual_gt hq₁) dp dq hg
  rw [show -((1-θ)*s₀ + θ*s₁) = (1-θ)*(-s₀)+θ*(-s₁) by ring]
  let N := mixedNorm f ((1-θ)*(-s₀)+θ*(-s₁)) (dual p) (dual q) (test i g)
  have hg' (z) : SimpleTest i (G z) := ⟨hg.1,fun b => hz z _ b (hg.2.1 b),
    fun a b h => hg.2.2 a b (mt (hz z a b) h)⟩
  have he : ‖family L R hg (G θ) (F.map θ)‖ ≤ N.toReal * C.boundaryNorm F := by
    refine three_lines F.map F.cont F.holo F.bounded hG (family L R hg) (mul_nonneg ENNReal.toReal_nonneg (C.boundaryNorm_nonneg F)) ht ht' ?_ ?_
    · intro t
      rw [family_apply L R hg (hz _),F.eq₀]
      refine (L.bound (hg' _) _).trans ?_
      rw [h₀ t]
      exact mul_le_mul_of_nonneg_left (C.trace₀_le_boundaryNorm F t) ENNReal.toReal_nonneg
    · intro t
      rw [family_apply L R hg (hz _),F.eq₁]
      refine (R.bound (hg' _) _).trans ?_
      rw [h₁ t]
      exact mul_le_mul_of_nonneg_left (C.trace₁_le_boundaryNorm F t) ENNReal.toReal_nonneg
  rw [family_apply L R hg (hz _),hθ] at he
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_comm]
  exact mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le bot_le

open private E shift rescale from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.StripArrays

/-- For inner exponent p, outer exponent q, row norm r and entry magnitude t, the dual magnitude is r^(q-p) t^(p-1). The log convention keeps the multiplier finite even on null rows. -/
def factor (p q : ℝ) (r t : ℝ≥0∞) :=
  E ((q-p)*Real.log r.toReal) * t ^ (p-1)

section
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
def raw (μ : Measure α) (ν : Measure β) (p q : ℝ) (a : α → β → ℝ≥0∞) :=
  eLpNorm' (fun x => eLpNorm' (a x) p ν) q μ

lemma power_norm (μ : Measure α) (a : α → ℝ≥0∞) (hp : 1 < p) (c : ℝ) :
    eLpNorm' (fun x => E c * a x ^ (p-1)) (dual p) μ =
    E c * eLpNorm' a p μ ^ (p-1) := by
  rw [rescale μ a c (zero_lt_one.trans (dual_gt hp)) (sub_pos.mpr hp),
    show dual p * (p-1) = p from div_mul_cancel₀ _ (sub_pos.mpr hp).ne']

lemma power_int (μ : Measure α) (a : α → ℝ≥0∞) (hp : 1 < p) :
    eLpNorm' a p μ ^ p = ∫⁻ x, a x ^ p ∂μ := by
  simp only [eLpNorm',enorm_eq_self,← ENNReal.rpow_mul,
    one_div_mul_cancel (zero_lt_one.trans hp).ne', ENNReal.rpow_one]

/-- The pair integral is N^q and the dual norm is N^(q-1), where N is the mixed norm. -/
lemma attain (μ : Measure α) (ν : Measure β) (hp : 1 < p) (hq : 1 < q)
    (a b : α → β → ℝ≥0∞) (M : ℝ≥0∞)
    (ht : raw μ ν p q a < ∞)
    (he : ∀ x y, b x y = factor p q (eLpNorm' (a x) p ν) (a x y))
    (h : (∫⁻ x, ∫⁻ y, a x y * b x y ∂ν ∂μ) ≤ M * raw μ ν (dual p) (dual q) b) :
    raw μ ν p q a ≤ M := by
  let r := fun x => eLpNorm' (a x) p ν
  have hb (x) : eLpNorm' (b x) (dual p) ν = r x ^ (q-1) := by
    rw [funext (he x)]
    unfold factor
    rw [power_norm ν (a x) hp]
    simpa [E, r, show q-1-(p-1) = q-p by ring] using
      shift (r x) 0 (sub_pos.mpr hq) (sub_pos.mpr hp)
  have hi (x) : (∫⁻ y, a x y * b x y ∂ν) = r x ^ q := by
    have hh (y) : a x y * b x y = E ((q-p)*Real.log (r x).toReal) * a x y ^ p := by
      rw [he, factor,mul_left_comm,← ENNReal.rpow_one (a x y)]
      simp only [ENNReal.rpow_one]
      congr 1
      simpa using (ENNReal.rpow_add_of_nonneg (x := a x y) 1 (p-1) zero_le_one
        (sub_nonneg.mpr hp.le)).symm
    simp_rw [hh]
    rw [lintegral_const_mul' _ _ (show E ((q-p)*Real.log (r x).toReal) ≠ ∞ from ENNReal.ofReal_ne_top), ← power_int ν (a x) hp]
    simpa [E,r] using shift (r x) 0 (zero_lt_one.trans hq) (zero_lt_one.trans hp)
  let N := raw μ ν p q a
  have hd : raw μ ν (dual p) (dual q) b = N ^ (q-1) := by
    unfold raw
    simp_rw [hb]
    simpa [E,N,raw,r] using power_norm μ r hq 0
  simp_rw [hi,hd,← power_int μ r hq] at h
  change N ^ q ≤ M * N ^ (q-1) at h
  by_cases hz : N = 0
  · exact hz.le.trans bot_le
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hz) (sub_nonneg.mpr hq.le)).ne'
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq.le) ht.ne)).mp
  have heq : N * N ^ (q-1) = N ^ q := by
    simpa using (ENNReal.rpow_add_of_nonneg (x := N) 1 (q-1) zero_le_one
      (sub_nonneg.mpr hq.le)).symm
  exact heq.le.trans h

lemma raw_norm {μ : Measure α} {a : α → ℝ≥0∞} (hp : 1 < p) (ha : Measurable a) :
    eLpNorm a (ENNReal.ofReal p) μ = eLpNorm' a p μ := by
  rw [eLpNorm_eq_eLpNorm' (pos hp).ne' ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
    ENNReal.toReal_ofReal (zero_le_one.trans hp.le)]
end

lemma raw_b {u : ℕ → Euclidean d → ℂ} (hu : ∀ l, Measurable (u l))
    (s : ℝ) (hp : 1 < p) (hq : 1 < q) :
    mixedNorm false s p q u = raw Measure.count volume p q (mag s u) := by
  simp only [mixedNorm, Bool.false_eq_true, ↓reduceIte,besovExpression]
  rw [raw_norm hq Measurable.of_discrete]
  unfold raw
  congr 1
  funext l
  rw [← mag_norm hu, raw_norm hp (mag_meas hu s l)]

lemma raw_f {u : ℕ → Euclidean d → ℂ} (hu : ∀ l, Measurable (u l))
    (s : ℝ) (hp : 1 < p) (hq : 1 < q) :
    mixedNorm true s p q u = raw volume Measure.count q p (fun x l => mag s u l x) := by
  change eLpNorm (fun x => eLpNorm (fun l => mag s u l x) (ENNReal.ofReal q)
    Measure.count) (ENNReal.ofReal p) volume = _
  rw [raw_norm hp (row_meas hu s hq)]
  unfold raw
  congr 1
  funext x
  exact raw_norm hq Measurable.of_discrete

open scoped ComplexConjugate
def coeff (s : ℝ) (l : ℕ) (w : ℂ) (t : ℝ≥0∞) : ℂ :=
  (↑(t.toReal / ((2 : ℝ) ^ ((l : ℝ) * (-s)) * ‖w‖)) : ℂ) * conj w

lemma coeff_mag (s : ℝ) (l : ℕ) (w : ℂ) (t : ℝ≥0∞) (ht : t ≠ ∞) (hz : w = 0 → t = 0) :
    dyadicWeight (-s) l * ‖coeff s l w t‖ₑ = t := by
  by_cases h : w = 0
  · simp [coeff,h,hz h]
  rw [← ofReal_norm,coeff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_conj,dyadicWeight,← ENNReal.ofReal_mul (by positivity),Int.cast_natCast,
    ← mul_assoc,mul_right_comm, mul_div_cancel₀ _ (by positivity),ENNReal.ofReal_toReal ht]

lemma coeff_re (s : ℝ) (l : ℕ) (u w : ℂ) (t : ℝ≥0∞) (h : ‖w‖^2 ≤ (u * conj w).re) :
    ‖w * coeff s l w t‖ ≤ (u * coeff s l w t).re := by
  let c := t.toReal / ((2 : ℝ) ^ ((l : ℝ) * (-s)) * ‖w‖)
  have hc : 0 ≤ c := by unfold c; positivity
  change ‖w * (↑c * conj w)‖ ≤ (u * (↑c * conj w)).re
  rw [mul_left_comm,mul_left_comm u,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,
    norm_mul,Complex.norm_conj,Complex.re_ofReal_mul,← sq]
  exact mul_le_mul_of_nonneg_left h hc

lemma factor_coeff (s : ℝ) (l : ℕ) (w : ℂ) (r : ℝ≥0∞) (hp : 1 < p) (q : ℝ) :
    let t := factor p q r (dyadicWeight s l * ‖w‖ₑ)
    dyadicWeight (-s) l * ‖coeff s l w t‖ₑ = t := by
  intro t
  apply coeff_mag
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr hp.le) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top))
  · intro h
    simp [t,factor,h,ENNReal.zero_rpow_of_pos (sub_pos.mpr hp)]

lemma pairing_dom {u : Ambient d} (hu : Local u) {v : Table (k+1) m} (hv : SimpleTest i v)
    (h : ∀ l x, ‖test i g l x * test i v l x‖ ≤ (u l x * test i v l x).re) (s : ℝ) :
    (∫⁻ l, ∫⁻ x, mag s (test i g) l x * mag (-s) (test i v) l x ∂volume ∂Measure.count)
      ≤ ‖pairing u i v‖ₑ := by
  let a := fun l x => (u l x * test i v l x).re
  have ha (l x) : 0 ≤ a l x := (norm_nonneg _).trans (h l x)
  have hb (l) : Integrable (a l) volume := (integ hu hv l).re
  have hc (l) : (∫ x, a l x) = (∫ x, u l x * test i v l x).re :=
    integral_re (integ hu hv l)
  rw [lintegral_count,tsum_eq_sum (s := Finset.range k) (by
    intro l hl
    simp [mag,vanishes hv l hl])]
  refine le_trans ?_ (show ENNReal.ofReal (pairing u i v).re ≤ ‖pairing u i v‖ₑ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _))
  rw [pairing,Complex.re_sum]
  simp_rw [← hc]
  rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => integral_nonneg (ha l))]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hb l) (Filter.Eventually.of_forall (ha l))]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← mag_cancel, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h l x)

def dualTable (s p q : ℝ) (r : Fin (k+1) → Fin m → ℝ≥0∞) (g : Table (k+1) m) :
    Table (k+1) m := fun a b => coeff s a.val (g a b)
      (factor p q (r a b) (dyadicWeight s a.val * ‖g a b‖ₑ))

lemma dualTest (hg : SimpleTest i g) (s p q : ℝ) (r) :
    SimpleTest i (dualTable s p q r g) := by
  refine ⟨hg.1, fun b => by simp [dualTable,coeff,hg.2.1],fun a b h => hg.2.2 a b ?_⟩
  exact fun he => h (by simp [dualTable,coeff,he])

lemma dualMag (hg : SimpleTest i g) (s : ℝ) (hp : 1 < p) (q : ℝ) (r) (l x) :
    mag (-s) (test i (dualTable s p q r g)) l x =
      factor p q (r (level k l) (i x)) (mag s (test i g) l x) := by
  by_cases hl : l ∈ Finset.range k
  · have he : (level k l).val = l := min_eq_left (Finset.mem_range.mp hl).le
    change dyadicWeight (-s) l * ‖coeff s (level k l).val (g (level k l) (i x)) (factor p q (r (level k l) (i x)) (dyadicWeight s (level k l).val * ‖g (level k l) (i x)‖ₑ))‖ₑ = _
    rw [he]
    exact factor_coeff s l (g (level k l) (i x)) (r (level k l) (i x)) hp q
  · simp [mag,vanishes hg l hl,vanishes (dualTest hg s p q r) l hl,
      factor,ENNReal.zero_rpow_of_pos (sub_pos.mpr hp)]

def Tests (f : Bool) (s p q : ℝ) (u : Ambient d) (M : ℝ≥0∞) : Prop :=
  ∀ {k m : ℕ} (i : Euclidean d → Fin m) (g : Table (k+1) m), SimpleTest i g →
    ‖pairing u i g‖ₑ ≤ M * mixedNorm f (-s) (dual p) (dual q) (test i g)

/-- Test against the dual of a finite array whose projection onto each actual entry dominates its squared magnitude. -/
lemma finite_bound {u : Ambient d} (hu : Local u) (hg : SimpleTest i g)
    (h : ∀ l x, ‖test i g l x‖^2 ≤ (u l x * conj (test i g l x)).re)
    (hp : 1 < p) (hq : 1 < q) {M} (hm : Tests f s p q u M) :
    mixedNorm f s p q (test i g) ≤ M := by
  have ha : ∀ l, Measurable (test i g l) := test_meas hg.1
  have ht := test_finite hg f s p hq
  have hh (P Q : ℝ) (r) := pairing_dom (g := g) hu (dualTest hg s P Q r)
    (fun l x => coeff_re s (level k l).val _ _ _ (h l x)) s
  cases f
  · let r := fun (a : Fin (k+1)) (_ : Fin m) => eLpNorm'
      (fun x => dyadicWeight s a.val * ‖g a (i x)‖ₑ) p volume
    let v := dualTable s p q r g
    have hv : SimpleTest i v := dualTest hg s p q r
    have hb : ∀ l, Measurable (test i v l) := test_meas hv.1
    rw [raw_b ha s hp hq] at ht ⊢
    refine attain Measure.count volume hp hq _ (mag (-s) (test i v)) M ht ?_ ?_
    · intro l x
      unfold v
      rw [dualMag hg s hp]
      by_cases hl : l ∈ Finset.range k
      · have he : (level k l).val = l := min_eq_left (Finset.mem_range.mp hl).le
        unfold r
        rw [he]
        rfl
      · simp [mag,vanishes hg l hl,factor,ENNReal.zero_rpow_of_pos (sub_pos.mpr hp)]
    · rw [← raw_b hb (-s) (dual_gt hp) (dual_gt hq)]
      exact (hh p q r).trans (hm i v hv)
  · let r := fun (_ : Fin (k+1)) (b : Fin m) => eLpNorm'
      (fun l : ℕ => dyadicWeight s l * ‖g (level k l) b‖ₑ) q Measure.count
    let v := dualTable s q p r g
    have hv : SimpleTest i v := dualTest hg s q p r
    have hb : ∀ l, Measurable (test i v l) := test_meas hv.1
    rw [raw_f ha s hp hq] at ht ⊢
    refine attain volume Measure.count hq hp _ (fun x l => mag (-s) (test i v) l x) M ht
      (fun x l => dualMag hg s hq p r l x) ?_
    rw [← raw_f hb (-s) (dual_gt hp) (dual_gt hq)]
    refine le_trans ?_ ((hh q p r).trans (hm i v hv))
    simp_rw [lintegral_count]
    exact (lintegral_tsum (fun l => ((mag_meas ha s l).mul
      (mag_meas hb (-s) l)).aemeasurable)).le

open Filter Topology

/-- Approximate the absolute value monotonically and restore the sign. -/
lemma real_approx {a : Euclidean d → ℝ} (ha : Measurable a) :
    ∃ w : ℕ → SimpleFunc (Euclidean d) ℝ, (∀ n x, w n x ^ 2 ≤ a x * w n x) ∧
      (∀ x, Monotone fun n => w n x ^ 2) ∧ ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (a x)) := by
  classical
  let A := fun x => ENNReal.ofReal |a x|
  have hA : Measurable A := (continuous_abs.measurable.comp ha).ennreal_ofReal
  let b := fun n => (SimpleFunc.eapprox A n).map ENNReal.toReal
  have hn (n x) : 0 ≤ b n x := ENNReal.toReal_nonneg
  have hm (x) : Monotone (fun n => b n x) :=
    fun _ n h => ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top A n x).ne
      (SimpleFunc.monotone_eapprox A h x)
  have ht (x) : Tendsto (fun n => b n x) atTop (𝓝 |a x|) := by
    have h := (ENNReal.tendsto_toReal (show A x ≠ ∞ from ENNReal.ofReal_ne_top)).comp
      (SimpleFunc.tendsto_eapprox hA x)
    rw [show (A x).toReal = |a x| from ENNReal.toReal_ofReal (abs_nonneg _)] at h
    exact h
  let w := fun n => SimpleFunc.piecewise {x | 0 ≤ a x} (measurableSet_le measurable_const ha)
    (b n) ((b n).map Neg.neg)
  have hw (n x) : w n x = if 0 ≤ a x then b n x else -(b n x) := by
    simp [w,SimpleFunc.piecewise_apply]
  refine ⟨w,?_,?_,?_⟩
  · intro n x
    have h := mul_le_mul_of_nonneg_right ((hm x).ge_of_tendsto (ht x) n) (hn n x)
    rw [hw]
    split
    · rw [abs_of_nonneg ‹_›] at h
      simpa [sq] using h
    · rw [abs_of_neg (lt_of_not_ge ‹_›)] at h
      simpa [sq] using h
  · intro x n m h
    dsimp only
    rw [hw,hw]
    split <;> simpa only [neg_sq] using pow_le_pow_left₀ (hn n x) (hm x h) 2
  · intro x
    simp_rw [hw]
    by_cases h : 0 ≤ a x
    · simpa [h,abs_of_nonneg h] using ht x
    · simpa [h,abs_of_neg (lt_of_not_ge h)] using (ht x).neg

lemma complex_approx {a : Euclidean d → ℂ} (ha : Measurable a) :
    ∃ w : ℕ → SimpleFunc (Euclidean d) ℂ, (∀ n x, ‖w n x‖ ^ 2 ≤ (a x * conj (w n x)).re) ∧
      (∀ x, Monotone fun n => ‖w n x‖) ∧ ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (a x)) := by
  obtain ⟨r,hr,mr,tr⟩ := real_approx (Complex.continuous_re.measurable.comp ha)
  obtain ⟨j,hj,mj,tj⟩ := real_approx (Complex.continuous_im.measurable.comp ha)
  let w := fun n => ((r n).pair (j n)).map (fun z => (z.1 : ℂ) + z.2 * Complex.I)
  have wr (n x) : (w n x).re = r n x := by simp [w]
  have wj (n x) : (w n x).im = j n x := by simp [w]
  refine ⟨w,?_,?_,?_⟩
  · intro n x
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,
      Complex.conj_im,wr,wj,mul_neg,sub_neg_eq_add,← sq]
    exact add_le_add (hr n x) (hj n x)
  · intro x n m h
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply,wr,wj,← sq]
    exact add_le_add (mr x h) (mj x h)
  · intro x
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (tr x)).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tj x)).mul_const Complex.I)
    simp only [Function.comp_apply,Complex.re_add_im] at h
    exact h

lemma raw_limit {α : Type} [MeasurableSpace α] (μ : Measure α) (hp : 1 < p)
    {a : ℕ → α → ℝ≥0∞} {b : α → ℝ≥0∞} (ha : ∀ n, Measurable (a n))
    (hm : ∀ x, Monotone fun n => a n x)
    (ht : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Monotone (fun n => eLpNorm' (a n) p μ) ∧
    Tendsto (fun n => eLpNorm' (a n) p μ) atTop (𝓝 (eLpNorm' b p μ)) := by
  have h : 0 ≤ p := zero_le_one.trans hp.le
  simp only [eLpNorm',enorm_eq_self]
  constructor
  · intro n m hnm
    exact ENNReal.rpow_le_rpow (lintegral_mono fun x =>
      ENNReal.rpow_le_rpow (hm x hnm) h) (by positivity)
  · exact (ENNReal.continuous_rpow_const.tendsto _).comp
      (lintegral_tendsto_of_tendsto_of_monotone (μ := μ) (f := fun n x => a n x ^ p)
        (F := fun x => b x ^ p) (fun n => ((ha n).pow_const _).aemeasurable)
        (Eventually.of_forall fun x _ _ hnm => ENNReal.rpow_le_rpow (hm x hnm) h)
        (Eventually.of_forall fun x => (ENNReal.continuous_rpow_const.tendsto _).comp (ht x)))

lemma mixed_limit {u : ℕ → Euclidean d → ℂ} {w : ℕ → ℕ → Euclidean d → ℂ}
    (hu : ∀ l, Measurable (u l)) (hw : ∀ n l, Measurable (w n l))
    (hm : ∀ l x, Monotone fun n => ‖w n l x‖)
    (ht : ∀ l x, Tendsto (fun n => w n l x) atTop (𝓝 (u l x)))
    (f : Bool) (s : ℝ) (hp : 1 < p) (hq : 1 < q) :
    Tendsto (fun n => mixedNorm f s p q (w n)) atTop (𝓝 (mixedNorm f s p q u)) := by
  have mm (l x) : Monotone fun n => mag s (w n) l x := by
    intro n m h
    exact mul_le_mul_of_nonneg_left (by
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hm l x h)) bot_le
  have mt (l x) : Tendsto (fun n => mag s (w n) l x) atTop (𝓝 (mag s u l x)) := by
    simp only [mag,← ofReal_norm]
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (ht l x).norm)
      (Or.inr ENNReal.ofReal_ne_top)
  cases f
  · simp_rw [raw_b hu s hp hq, fun n => raw_b (hw n) s hp hq]
    have ih (l) := raw_limit volume hp (a := fun n => mag s (w n) l)
      (b := mag s u l) (fun n => mag_meas (hw n) s l) (mm l) (mt l)
    exact (raw_limit Measure.count hq (a := fun n l => eLpNorm' (mag s (w n) l) p volume)
      (b := fun l => eLpNorm' (mag s u l) p volume) (fun _ => Measurable.of_discrete)
      (fun l => (ih l).1) (fun l => (ih l).2)).2
  · simp_rw [raw_f hu s hp hq, fun n => raw_f (hw n) s hp hq]
    have ih (x) := raw_limit Measure.count hq (a := fun n l => mag s (w n) l x)
      (b := fun l => mag s u l x) (fun _ => Measurable.of_discrete)
      (fun l => mm l x) (fun l => mt l x)
    refine (raw_limit volume hp
      (a := fun n x => eLpNorm' (fun l => mag s (w n) l x) q Measure.count)
      (b := fun x => eLpNorm' (fun l => mag s u l x) q Measure.count) ?_
      (fun x => (ih x).1) (fun x => (ih x).2)).2
    intro n
    simp only [eLpNorm',enorm_eq_self,lintegral_count]
    exact (Measurable.tsum fun l => (mag_meas (hw n) s l).pow_const q).pow_const _

lemma simple_bound {u : Ambient d} (hu : Local u)
    (w : ℕ → SimpleFunc (Euclidean d) ℂ) (n : ℕ)
    (hz : ∀ l ≥ n, ∀ x, w l x = 0) (hs : ∀ l x, (n : ℝ) < ‖x‖ → w l x = 0)
    (h : ∀ l x, ‖w l x‖^2 ≤ (u l x * conj (w l x)).re)
    (hp : 1 < p) (hq : 1 < q) {M} (hm : Tests f s p q u M) :
    mixedNorm f s p q (fun l => ⇑(w l)) ≤ M := by
  obtain ⟨m,i,g,hi,hl,he⟩ := tabulate n w hz
  have hg : SimpleTest i g := by
    refine ⟨hi,hl,fun a b hab => (Metric.isBounded_closedBall (x := (0 : Euclidean d))
      (r := n)).subset ?_⟩
    intro x hx
    change i x = b at hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hnx
    have e := he a.val x
    rw [show level n a.val = a from Fin.ext (min_eq_left (by omega)), hx,hs _ _ hnx] at e
    contradiction
  have et : test i g = fun l => ⇑(w l) := funext fun l => funext (he l)
  rw [← et]
  exact finite_bound hu hg (by rw [et]; exact h) hp hq hm

/-- Finite simple tests with bounded spatial support determine the full extended mixed norm. -/
theorem norming : normingType := by
  intro d f s p q hp hq u hu M
  constructor
  · intro h k m i g hg
    exact (pair_le f s hp hq u hg.1).trans (mul_le_mul_of_nonneg_right h bot_le)
  intro hm
  choose v hv mv tv using fun l => complex_approx (u l).measurable
  let w := fun n l : ℕ => if l < n then
    (v l n).restrict (Metric.closedBall (0 : Euclidean d) n) else 0
  have hw (n l : ℕ) (x) : w n l x = if l < n ∧ ‖x‖ ≤ (n : ℝ) then v l n x else 0 := by
    by_cases h : l < n
    · simp [w,h,SimpleFunc.restrict_apply _ measurableSet_closedBall,Set.indicator,
        Metric.mem_closedBall]
    · simp [w,h]
  have hb (n) : mixedNorm f s p q (fun l => ⇑(w n l)) ≤ M := by
    refine simple_bound hu (w n) n ?_ ?_ ?_ hp hq hm
    · intro l hl x
      simp [hw,not_lt.mpr hl]
    · intro l x hx
      simp [hw,not_le.mpr hx]
    · intro l x
      rw [hw]
      split
      · exact hv l n x
      · simp
  apply le_of_tendsto (mixed_limit (u := values u) (w := fun n l => ⇑(w n l))
    (fun l => (u l).measurable) (fun n l => (w n l).measurable) ?_ ?_ f s hp hq)
    (Eventually.of_forall hb)
  · intro l x n m hnm
    dsimp only
    rw [hw,hw]
    split
    next h =>
      rw [ite_eq_left (And.intro (h.1.trans_le hnm) (h.2.trans (Nat.cast_le.mpr hnm)))]
      exact mv l x hnm
    next => simp
  · intro l x
    apply (tv l x).congr'
    filter_upwards [eventually_gt_atTop l, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ‖x‖)] with n hn hn'
    exact (show w n l x = v l n x by rw [hw,ite_eq_left ⟨hn,hn'⟩]).symm

/-- The value at the interpolation point has mixed norm at most the larger boundary supremum. -/
theorem lower : lowerType := lower_of_norming norming

end JointAnalysis.AN11.StripLower
