import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Majorants
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GermTransfer

noncomputable section
open MvPowerSeries FourVolumes.EQ01.Series.Spec
open scoped Classical
namespace FourVolumes.EQ01.Majorants
open Spec

variable {K D I : Type} [RCLike K] {α : D →₀ ℕ}

lemma mulBound {f g : Scalar D K} {F G : Scalar D ℝ}
    (h : Below α f F) (k : Below α g G) : Below α (f * g) (F * G) := by
  intro β hb
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  have h₁ := h p.1 ((le_self_add.trans he.le).trans hb)
  have h₂ := k p.2 ((le_add_self.trans he.le).trans hb)
  rw [norm_mul]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)

theorem arithmetic : Spec.arithmeticType := by
  intro K D _ α f g F G h k
  refine ⟨?_, mulBound h k⟩
  intro β hb
  rw [plus, plus, map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (h β hb) (k β hb))

theorem derivative : Spec.derivativeType := by
  intro K D _ α i f F h β hb
  rw [diff, diff, coeff_pderiv, coeff_pderiv, norm_mul,
    ← Nat.cast_succ, RCLike.norm_natCast, Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (h _ (add_le_add_left hb _)) (by positivity)

lemma oneBound : Below α (1 : Scalar D K) 1 := by
  intro β _
  rw [coeff_one, coeff_one]
  split <;> simp

lemma powerBound {f : Scalar D K} {F : Scalar D ℝ} (h : Below α f F) (n : ℕ) :
    Below α (f ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using (oneBound (K := K) (α := α))
  | succ n ih => rw [pow_succ, pow_succ]; exact mulBound ih h

variable {f : Scalar I K} {F : Scalar I ℝ} {g : Vector D I K} {G : Vector D I ℝ}

lemma contributionBound (h : Majorized f F) (k : ∀ i, Below α (g i) (G i))
    (d : I →₀ ℕ) : ‖contribution f g α d‖ ≤ contribution F G α d := by
  have hp (s : Finset I) : Below α (∏ i ∈ s, g i ^ d i) (∏ i ∈ s, G i ^ d i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact oneBound
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mulBound (powerBound (k i) _) ih
  rw [contribution, contribution, smul_eq_mul, smul_eq_mul, norm_mul]
  exact mul_le_mul (h d) (hp d.support α le_rfl) (norm_nonneg _) ((norm_nonneg _).trans (h d))

theorem convergent : Spec.convergentType := by
  intro K D I _ α f g F G h k hs
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (contributionBound h k) hs
  exact ⟨ht, (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (contributionBound h k) hs)⟩

lemma formalSum [Fintype I] (hz : ZeroConstants g) (f : Scalar I K) (α : D →₀ ℕ) :
    HasSum (contribution f g α) (coeff α (compose f g)) := by
  have ha := hasSubst_of_constantCoeff_zero hz
  have hs : (contribution f g α).HasFiniteSupport := coeff_subst_finite ha f α
  rw [compose, coeff_subst ha]
  exact (summable_of_hasFiniteSupport hs).hasSum_iff.mpr (tsum_eq_finsum hs)

theorem mixed : Spec.mixedType := by
  intro K D I _ _ α f g F G h k hz hs
  rw [← (formalSum hz f α).tsum_eq]
  exact (convergent α f g F G h k hs).2

theorem formal : Spec.formalType := by
  intro K D I _ _ α f g F G h k hz hZ β hb
  have hs := formalSum hZ F β
  rw [← hs.tsum_eq]
  exact mixed β f g F G h (fun i γ hc => k i γ (hc.trans hb)) hz hs.summable

open GermTransfer Filter Topology
variable [Fintype D] {M R : ℝ}

lemma geometricLower (hM : 0 < M) (hR : 0 < R) (α : D →₀ ℕ) :
    M / R ^ α.degree ≤ coeff α (geometric D M R) := by
  obtain ⟨w, hw⟩ := existsCounts α _ rfl
  rw [coeff_apply, geometric]
  apply le_trans _ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ w))
  · unfold counts at hw
    rw [ite_eq_left hw.symm]
  · split <;> positivity

theorem common : Spec.commonType := by
  intro K D I _ _ _ f hf
  have ha := eventually_all.mpr (fun i => analyticExpands (hf i))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp ha
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let z : D → K := fun _ => RCLike.ofReal r
  have hz : z ∈ Metric.ball (0 : D → K) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).mpr ?_) (half_lt_self hε)
    intro i
    simp [z, abs_of_pos hr]
  let b (i : I) (α : D →₀ ℕ) := ‖coeff α (taylor 0 (f i)) * ∏ j, z j ^ α j‖
  have hs (i : I) : Summable (b i) := (hb hz i).1
  have hn (i : I) : 0 ≤ ∑' α, b i α := tsum_nonneg (fun _ => norm_nonneg _)
  let M := (∑ i, ∑' α, b i α) + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hn i) zero_lt_one
  refine ⟨M, r, hm, hr, ?_⟩
  intro i α
  apply le_trans _ (geometricLower hm hr α)
  rw [le_div_iff₀ (pow_pos hr _)]
  have hd : (∑ j, α j) = α.degree :=
    (Finsupp.sum_fintype α (fun _ => id) (fun _ => rfl)).symm
  calc
    _ = b i α := by simp [b, norm_mul, z, Finset.prod_pow_eq_pow_sum, hd, abs_of_pos hr]
    _ ≤ ∑' β, b i β := (hs i).le_tsum α (fun _ _ => norm_nonneg _)
    _ ≤ M := le_trans (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))
      (le_add_of_nonneg_right zero_le_one)

lemma geometricBlock (M R : ℝ) (z : D → ℝ) (n : ℕ) :
    ∑ α ∈ block D n, coeff α (geometric D M R) * ∏ j, z j ^ α j =
      M * ((∑ j, z j) / R) ^ n := by
  have aux (α : D →₀ ℕ) (h : α ∈ block D n) :
      coeff α (geometric D M R) * ∏ j, z j ^ α j =
        ∑ w : Fin n → D, if α = counts w then M / R ^ n * ∏ i, z (w i) else 0 := by
    have he := memBlock.mp h
    subst n
    rw [coeff_apply, geometric, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : α = counts w
    · rw [ite_eq_left hw, ← prodCounts w z]
      unfold counts at hw
      rw [ite_eq_left hw]
      exact congrArg (fun a : D →₀ ℕ => M / R ^ α.degree * ∏ j, z j ^ a j) hw
    · rw [ite_eq_right hw]
      unfold counts at hw
      rw [ite_eq_right hw, zero_mul]
  rw [Finset.sum_congr rfl aux, Finset.sum_comm, div_pow, Finset.sum_pow',
    Fintype.piFinset_univ]
  simp [degreeCounts, ← Finset.mul_sum]
  ring

lemma geometricNonneg (hM : 0 < M) (hR : 0 < R) (α : D →₀ ℕ) :
    0 ≤ coeff α (geometric D M R) :=
  (div_nonneg hM.le (pow_nonneg hR.le _)).trans (geometricLower hM hR α)

theorem absolute : Spec.absoluteType := by
  intro K D _ _ M R hM hR f hf z hz
  let y : D → ℝ := fun i => ‖z i‖
  have hy : ‖(∑ j, y j) / R‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hR.le),
      div_lt_one hR]
    exact hz
  have hs : Summable (fun α => coeff α (geometric D M R) * ∏ j, y j ^ α j) := by
    apply (summableDegree (fun α => mul_nonneg (geometricNonneg hM hR α)
      (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _))).mpr
    simp_rw [geometricBlock]
    exact (hasSum_geometric_of_norm_lt_one hy).summable.mul_left M
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro α
  simp only [norm_mul, norm_prod, norm_pow]
  exact mul_le_mul_of_nonneg_right (hf α) (Finset.prod_nonneg fun _ _ =>
    pow_nonneg (norm_nonneg _) _)

theorem value : Spec.valueType := by
  intro D _ M R hM hR z hz
  have hm : Majorized (geometric D M R) (geometric D M R) := fun α => by
    rw [Real.norm_of_nonneg (geometricNonneg hM hR α)]
  have hs := absolute M R hM hR _ hm z hz
  apply (byDegree hs.of_norm).mpr
  have hy : ‖(∑ j, z j) / R‖ < 1 := by
    rw [norm_div, Real.norm_of_nonneg hR.le, div_lt_one hR]
    exact (norm_sum_le _ _).trans_lt hz
  simp_rw [geometricBlock]
  rw [div_eq_mul_inv M]
  exact (hasSum_geometric_of_norm_lt_one hy).mul_left M

/-- Convert the local comparisons into all coefficients through time order k. -/
def Through (t : D) (k : ℕ) (a : Scalar D K) (A : Scalar D ℝ) : Prop :=
  ∀ β : D →₀ ℕ, β t ≤ k → ‖coeff β a‖ ≤ coeff β A

omit [Fintype D] in
lemma through_iff (t : D) (k : ℕ) (a : Scalar D K) (A : Scalar D ℝ) :
    Through t k a A ↔ ∀ β : D →₀ ℕ, β t ≤ k → Below β a A :=
  ⟨fun h _ hb γ hc => h γ ((hc t).trans hb), fun h β hb => h β hb β le_rfl⟩

omit [Fintype D] in
lemma spatialThrough {t i : D} {k : ℕ} {a : Scalar D K} {A : Scalar D ℝ}
    (hi : t ≠ i) (h : Through t k a A) : Through t k (diff i a) (diff i A) := by
  rw [through_iff] at *
  intro β hb
  apply derivative
  apply h
  simpa [Finsupp.single_eq_of_ne hi] using hb

omit [Fintype D] in
lemma mixedThrough [Fintype I] {t : D} {k : ℕ}
    (hf : Majorized f F) (hg : ∀ i, Through t k (g i) (G i)) (hz : ZeroConstants g)
    (hs : ∀ β : D →₀ ℕ, β t ≤ k → Summable (contribution F G β)) :
    Through t k (compose f g) (fun β => ∑' d, contribution F G β d) := by
  intro β hb
  exact mixed β f g F G hf (fun i => (through_iff ..).mp (hg i) β hb) hz (hs β hb)

end FourVolumes.EQ01.Majorants
