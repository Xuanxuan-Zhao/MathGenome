import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BandMass
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BandEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter Function LocalUniformity MeasureTheory Set
open scoped BigOperators

namespace OrdinaryV89.BandMass

open TransferDataSpec hiding TerminalParameters

noncomputable section

abbrev jointMass : BandMassSpec.jointMassType := @BandMassSpec.jointMass

private theorem logBand_lower {b B : ℝ} (hb : 0 < b) (hord : b < B) :
    ∀ᶠ X : ℝ in atTop,
      Real.log (B / b) / 2 ≤ harmonicMass (SpecdefSpec.logPrimeBand X b B) := by
  obtain ⟨C, _, estimate⟩ := PrimeCounts.reciprocalPrimeInterval
  let d := Real.log (B / b)
  have hd : 0 < d := Real.log_pos ((lt_div_iff₀ hb).2 (by simpa using hord))
  have hlog := Real.tendsto_log_atTop
  filter_upwards [hlog.eventually_ge_atTop 2,
    ((tendsto_rpow_atTop hb).comp hlog).eventually_ge_atTop 3,
    (hlog.comp ((tendsto_rpow_atTop hb).comp hlog)).eventually_ge_atTop (2 * C / d)]
    with X hL hx herr
  change 2 ≤ L X at hL
  change 3 ≤ L X ^ b at hx
  change 2 * C / d ≤ Real.log (L X ^ b) at herr
  have hpos : 0 < L X := by linarith
  have hlogpos : 0 < Real.log (L X) := Real.log_pos (by linarith)
  have hlogs : Real.log (Real.log (L X ^ B) / Real.log (L X ^ b)) = d := by
    rw [Real.log_rpow hpos, Real.log_rpow hpos, mul_div_mul_right _ _ hlogpos.ne']
  have hset : SpecdefSpec.logPrimeBand X b B = primesUpTo (L X ^ B) \ primesUpTo (L X ^ b) := by
    ext p
    simp only [SpecdefSpec.logPrimeBand, completePrimeBand, Finset.mem_filter, Finset.mem_sdiff,
      (mem_primesUpTo _ _)]
    exact ⟨fun ⟨hp, hl⟩ => ⟨hp, fun h => (not_le_of_gt hl) h.2⟩,
      fun ⟨hp, hn⟩ => ⟨hp, lt_of_not_ge (fun hl => hn ⟨hp.1, hl⟩)⟩⟩
  have hbound := estimate _ _ hx (Real.rpow_le_rpow_of_exponent_le (by linarith) hord.le)
  rw [hlogs] at hbound
  have herr' : C / Real.log (L X ^ b) ≤ d / 2 := by
    have hmul := (div_le_iff₀ hd).1 herr
    apply (div_le_iff₀ (Real.log_pos (by linarith : 1 < L X ^ b))).2
    linarith
  rw [hset, harmonicMass]
  simp_rw [one_div]
  linarith [(abs_le.mp hbound).1]

private theorem first_exponent_ge_two {t : TerminalParameters} (ht : IsAdmissible t) :
    2 ≤ t.b₁ := by
  obtain ⟨hg, hC, _, hb, _⟩ := ht
  have hnonneg : 0 ≤ 100 * (G₀ t.C + t.C + 10) / OrdinaryV89.rho0 := by
    apply div_nonneg
    · change 0 ≤ 100 * (100 * (t.C + 10) + t.C + 10)
      linarith
    · norm_num [OrdinaryV89.rho0]
  linarith

theorem bandMassLower : BandMassSpec.bandMassLowerStatement := by
  intro t ht
  have hb := first_exponent_ge_two ht
  have hb₁ : 0 < t.b₁ := by linarith
  obtain ⟨_, _, _, _, _, h₁, h₂, h₃, _⟩ := ht
  have hb₂ := hb₁.trans (h₁.trans h₂)
  have hpos₁ : 0 < Real.log (t.B₁ / t.b₁) / 2 :=
    div_pos (Real.log_pos ((lt_div_iff₀ hb₁).2 (by simpa using h₁))) (by norm_num)
  have hpos₂ : 0 < Real.log (t.B / t.b₂) / 2 :=
    div_pos (Real.log_pos ((lt_div_iff₀ hb₂).2 (by simpa using h₃))) (by norm_num)
  have hm : ∀ᶠ X : ℝ in atTop,
      Real.log (t.B₁ / t.b₁) / 2 ≤ mass t X 0 ∧
      Real.log (t.B / t.b₂) / 2 ≤ mass t X 1 := by
    filter_upwards [logBand_lower hb₁ h₁, logBand_lower hb₂ h₃] with X hM₁ hM₂
    exact ⟨by simpa [TerminalDataSpec.mass, TerminalDataSpec.band] using hM₁, by simpa [TerminalDataSpec.mass, TerminalDataSpec.band] using hM₂⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hm
  refine ⟨max X₀ 3, le_max_right _ _, fun X hX => ?_⟩
  obtain ⟨hM₁, hM₂⟩ := hX₀ X ((le_max_left _ _).trans hX)
  exact ⟨hM₁, hM₂, hpos₁.trans_le hM₁, hpos₂.trans_le hM₂⟩

private theorem polynomial_continuous (t : TerminalParameters) (X U : ℝ) (i : Fin 2)
    (a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    Continuous (primePolynomial t X i U a χ) := by
  unfold primePolynomial TerminalDataSpec.primePolynomial
  simp only [LocalUniformity.characterTwist, archimedeanTwist]
  fun_prop

private theorem exceptional_measurable (t : TerminalParameters) (X Y : ℝ)
    (a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    MeasurableSet (exceptionalFrequencies t X Y a χ) := by
  have heq : exceptionalFrequencies t X Y a χ =
      {v | |v| ≤ Y ^ (t.C₁ + 3)} ∩
        ⋃ k ∈ (dyadicBlocks t X 0 : Set ℕ),
          {v | primeMin t X ^ (-ν₀) ≤ ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖} := by
    ext v
    simp [exceptionalFrequencies]
  rw [heq]
  exact (isClosed_le continuous_abs continuous_const).measurableSet.inter
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (isClosed_le continuous_const (polynomial_continuous t X _ 0 a χ).norm).measurableSet)

private theorem integral_on_mesh (f : ℝ → ℝ) (hf : Integrable f) (V : ℝ)
    (hs : ∀ x ∉ Icc (-V) V, f x = 0) :
    (∫ x, f x) = ∫ u in Ico (0 : ℝ) 1, ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋, f (u + (z : ℝ)) := by
  let cell (z : ℤ) := Ico (z : ℝ) ((z : ℝ) + 1)
  have hfloor {z : ℤ} {x : ℝ} (hx : x ∈ cell z) : ⌊x⌋ = z := Int.floor_eq_iff.mpr hx
  have hcover : ⋃ z, cell z = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdis : Pairwise (Disjoint on cell) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij ((hfloor hi).symm.trans (hfloor hj))
  have htotal : (∫ x, f x) = ∑' z : ℤ, ∫ x in cell z, f x := by
    simpa only [hcover, Measure.restrict_univ] using
      (integral_iUnion (s := cell) (fun _ => measurableSet_Ico) hdis hf.integrableOn)
  rw [htotal, tsum_eq_sum (s := Finset.Icc ⌊-V⌋ ⌊V⌋)]
  · rw [integral_finsetSum _ (f := fun (z : ℤ) (u : ℝ) => f (u + (z : ℝ)))
      (fun z _ => (hf.comp_add_right (z : ℝ)).integrableOn)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [cell, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show (z : ℝ) ≤ (z : ℝ) + 1 by linarith),
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
  · intro z hz
    calc
      _ = ∫ x in cell z, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ico
        intro x hx
        apply hs x
        intro hx'
        apply hz
        rw [← hfloor hx]
        exact Finset.mem_Icc.mpr ⟨Int.floor_mono hx'.1, Int.floor_mono hx'.2⟩
      _ = 0 := by simp

private theorem sum_block_squares {ι : Type*} [Fintype ι] (s : Finset ℕ)
    (w : ℕ → ℝ) (f : ι → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ k ∈ s, 0 < w k) (hr : (∑ k ∈ s, (w k)⁻¹) ≤ C)
    (hf : (∑ k ∈ s, w k * ∑ i, (f i k) ^ 2) ≤ C) :
    (∑ i, (∑ k ∈ s, f i k) ^ 2) ≤ C ^ 2 := by
  have hcs (i : ι) : (∑ k ∈ s, f i k) ^ 2 ≤ C * ∑ k ∈ s, w k * (f i k) ^ 2 := by
    apply (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := f i) (f := fun k => (w k)⁻¹) (g := fun k => w k * (f i k) ^ 2)
      (fun k hk => inv_nonneg.mpr (hw k hk).le)
      (fun k hk => mul_nonneg (hw k hk).le (sq_nonneg _))
      (fun k hk => by rw [← mul_assoc, inv_mul_cancel₀ (hw k hk).ne', one_mul])).trans
    exact mul_le_mul_of_nonneg_right hr
      (Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk).le (sq_nonneg _))
  calc
    _ ≤ ∑ i, C * ∑ k ∈ s, w k * (f i k) ^ 2 := Finset.sum_le_sum fun i _ => hcs i
    _ = C * ∑ k ∈ s, w k * ∑ i, (f i k) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ _ := by simpa only [pow_two] using mul_le_mul_of_nonneg_left hf hC

private theorem mesh_bound {t : TerminalParameters} {X Y : ℝ} {Q : ℕ} [NeZero Q]
    [Fintype (DirichletCharacter ℂ Q)] (a : ArithmeticSequence) (V u : ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hw : ∀ i k, k ∈ dyadicBlocks t X i → 0 < Real.log ((2 : ℝ) ^ k))
    (hr : ∀ i, (∑ k ∈ dyadicBlocks t X i, (Real.log ((2 : ℝ) ^ k))⁻¹) ≤ C)
    (he : ∀ (J : ℕ) (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ),
      (∀ j, v j ∈ exceptionalFrequencies t X Y a (χ j)) →
      (∀ j k, j ≠ k → χ j = χ k → 1 ≤ |v j - v k|) →
      ∀ i, BandEnergySpec.energy t X i a χ v ≤ C) :
    (∑ χ : DirichletCharacter ℂ Q, ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋,
      (exceptionalFrequencies t X Y a χ).indicator
        (fun v => (∑ k ∈ dyadicBlocks t X 0, ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖) *
          (∑ l ∈ dyadicBlocks t X 1, ‖primePolynomial t X 1 ((2 : ℝ) ^ l) a χ v‖))
        (u + (z : ℝ))) ≤ C ^ 2 := by
  classical
  let sample := (Finset.univ ×ˢ Finset.Icc ⌊-V⌋ ⌊V⌋).filter
    (fun p : DirichletCharacter ℂ Q × ℤ => u + (p.2 : ℝ) ∈ exceptionalFrequencies t X Y a p.1)
  let e := (Fintype.equivFin ↥sample).symm
  let χ := fun j => (e j).val.1
  let v := fun j => u + ((e j).val.2 : ℝ)
  have hv (j) : v j ∈ exceptionalFrequencies t X Y a (χ j) :=
    (Finset.mem_filter.mp (e j).property).2
  have hsep (j k) (hjk : j ≠ k) (hχ : χ j = χ k) : 1 ≤ |v j - v k| := by
    have hz : (e j).val.2 ≠ (e k).val.2 :=
      fun h => hjk (e.injective (Subtype.ext (Prod.ext hχ h)))
    have hdist : (1 : ℤ) ≤ |(e j).val.2 - (e k).val.2| :=
      Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hz))
    have hreal : (1 : ℝ) ≤ |((e j).val.2 : ℝ) - ((e k).val.2 : ℝ)| := by exact_mod_cast hdist
    simpa only [v, add_sub_add_left_eq_sub] using hreal
  let F (i : Fin 2) (p : DirichletCharacter ℂ Q × ℤ) :=
    ∑ k ∈ dyadicBlocks t X i, ‖primePolynomial t X i ((2 : ℝ) ^ k) a p.1 (u + (p.2 : ℝ))‖
  have hsq (i : Fin 2) : (∑ j, (F i (e j).val) ^ 2) ≤ C ^ 2 :=
    sum_block_squares _ _ _ hC (hw i) (hr i) (he _ χ v hv hsep i)
  have hcs := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => F 0 (e j).val) (fun j => F 1 (e j).val)).trans
      (mul_le_mul (hsq 0) (hsq 1) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg C))
  calc
    _ = ∑ p ∈ sample, F 0 p * F 1 p := by
      rw [Finset.sum_filter, Finset.sum_product]
      simp only [Set.indicator_apply, F]
    _ = ∑ j, F 0 (e j).val * F 1 (e j).val := by
      rw [← Finset.sum_attach]
      exact (e.sum_comp (fun p : ↥sample => F 0 p.val * F 1 p.val)).symm
    _ ≤ _ := le_of_sq_le_sq (by simpa only [pow_two] using hcs) (sq_nonneg C)

theorem bandMass : BandMassSpec.bandMassStatement := by
  classical
  intro t ht E hE
  obtain ⟨C, X₁, hC, hX₁, henergy⟩ := BandEnergy.band_energy t ht E hE
  obtain ⟨X₂, _, hlower⟩ := bandMassLower t ht
  let d₁ := Real.log (t.B₁ / t.b₁) / 2
  let d₂ := Real.log (t.B / t.b₂) / 2
  have hb := first_exponent_ge_two ht
  have hb₁ : 0 < t.b₁ := by linarith
  obtain ⟨_, _, _, _, _, h₁, h₂, h₃, _⟩ := ht
  have hb₂ := hb₁.trans (h₁.trans h₂)
  have hd₁ : 0 < d₁ := by
    dsimp [d₁]
    exact div_pos (Real.log_pos ((lt_div_iff₀ hb₁).2 (by simpa using h₁))) (by norm_num)
  have hd₂ : 0 < d₂ := by
    dsimp [d₂]
    exact div_pos (Real.log_pos ((lt_div_iff₀ hb₂).2 (by simpa using h₃))) (by norm_num)
  refine ⟨max (C ^ 2) (C ^ 2 / (d₁ * d₂)), max X₁ (max X₂ (Real.exp 4)),
    (sq_pos_of_pos hC).trans_le (le_max_left _ _), hX₁.trans (le_max_left _ _), ?_⟩
  intro X Y hX hY₁ hY₂ Q _ hQ a ha
  obtain ⟨_, hgeom, henergy'⟩ := henergy X Y ((le_max_left _ _).trans hX) hY₁ hY₂ Q hQ
  obtain ⟨hM₁, hM₂, hp₁, hp₂⟩ := hlower X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hL : 4 ≤ L X := by
    have hexp : Real.exp 4 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hexp)).2 hexp
  have hw (i k) (hk : k ∈ dyadicBlocks t X i) : 0 < Real.log ((2 : ℝ) ^ k) := by
    have hP : L X ≤ primeMin t X := by
      have hb : 1 ≤ t.b₁ := by linarith
      simpa only [TerminalDataSpec.primeMin, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L X) hb
    apply Real.log_pos
    linarith [(hgeom i).1 k hk]
  let := Fintype.ofFinite (DirichletCharacter ℂ Q)
  let V := Y ^ (t.C₁ + 3)
  let exc (χ : DirichletCharacter ℂ Q) := exceptionalFrequencies t X Y a χ
  let A (i : Fin 2) (χ : DirichletCharacter ℂ Q) (k : ℕ) (v : ℝ) :=
    ‖primePolynomial t X i ((2 : ℝ) ^ k) a χ v‖
  let f (χ : DirichletCharacter ℂ Q) :=
    (exc χ).indicator (fun v => (∑ k ∈ dyadicBlocks t X 0, A 0 χ k v) *
      (∑ l ∈ dyadicBlocks t X 1, A 1 χ l v))
  have hem (χ) : MeasurableSet (exc χ) := exceptional_measurable t X Y a χ
  have hsub (χ) : exc χ ⊆ Icc (-V) V := fun _ hv => abs_le.mp hv.1
  have hi (χ k l) : IntegrableOn (fun v => A 0 χ k v * A 1 χ l v) (exc χ) :=
    (((polynomial_continuous t X _ 0 a χ).norm.mul
      (polynomial_continuous t X _ 1 a χ).norm).integrableOn_Icc).mono_set (hsub χ)
  have hf (χ) : Integrable (f χ) := by
    apply (integrable_indicator_iff (hem χ)).2
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi χ k l
  have hs (χ x) (hx : x ∉ Icc (-V) V) : f χ x = 0 :=
    Set.indicator_of_notMem (fun hv => hx (hsub χ hv)) _
  have hjoint : jointMass t X Y a Q ≤ C ^ 2 := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ Q, ∫ v, f χ v := by
        change (∑ χ : DirichletCharacter ℂ Q, ∑ k ∈ dyadicBlocks t X 0,
          ∑ l ∈ dyadicBlocks t X 1, ∫ v in exc χ,
            ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v *
              primePolynomial t X 1 ((2 : ℝ) ^ l) a χ v‖) =
          ∑ χ : DirichletCharacter ℂ Q, ∫ v, f χ v
        apply Finset.sum_congr rfl
        intro χ _
        simp only [norm_mul]
        change (∑ k ∈ dyadicBlocks t X 0, ∑ l ∈ dyadicBlocks t X 1,
          ∫ v in exc χ, A 0 χ k v * A 1 χ l v) = ∫ v, f χ v
        rw [show f χ = _ from rfl, integral_indicator (hem χ)]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hi χ k l))]
        exact Finset.sum_congr rfl fun k _ =>
          (integral_finsetSum _ (fun l _ => hi χ k l)).symm
      _ = ∫ u in Ico (0 : ℝ) 1,
          ∑ χ : DirichletCharacter ℂ Q, ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋, f χ (u + (z : ℝ)) := by
        rw [integral_finsetSum _ (f := fun χ u =>
          ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋, f χ (u + (z : ℝ)))
          (fun χ _ => integrable_finsetSum _ (fun z _ =>
            ((hf χ).comp_add_right (z : ℝ)).integrableOn))]
        exact Finset.sum_congr rfl fun χ _ => integral_on_mesh (f χ) (hf χ) V (hs χ)
      _ ≤ ∫ _u in Ico (0 : ℝ) 1, C ^ 2 := by
        apply integral_mono_ae
        · exact integrable_finsetSum _ fun χ _ => integrable_finsetSum _ fun z _ =>
            ((hf χ).comp_add_right (z : ℝ)).integrableOn
        · exact integrableOn_const (by simp)
        · exact Eventually.of_forall fun u =>
            mesh_bound a V u hC.le hw (fun i => (hgeom i).2)
              (fun J χ v hv hsep i => ((henergy' a ha J χ v hv hsep).2 i).2)
      _ = _ := by simp [Real.volume_Ico, measureReal_def]
  refine ⟨hjoint.trans (le_max_left _ _), ?_⟩
  calc
    _ ≤ C ^ 2 / (mass t X 0 * mass t X 1) :=
      div_le_div_of_nonneg_right hjoint (mul_nonneg hp₁.le hp₂.le)
    _ ≤ C ^ 2 / (d₁ * d₂) := div_le_div_of_nonneg_left (sq_nonneg C)
      (mul_pos hd₁ hd₂) (mul_le_mul hM₁ hM₂ hd₂.le hp₁.le)
    _ ≤ _ := le_max_right _ _

end

end OrdinaryV89.BandMass
