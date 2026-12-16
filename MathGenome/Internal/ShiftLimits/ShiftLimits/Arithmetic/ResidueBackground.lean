import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ResidueBackground
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import Mathlib.MeasureTheory.Measure.Portmanteau

import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal ShiftLimits.ResidueBackgroundSpec

namespace ShiftLimits.ResidueBackground

open ResidueBackgroundSpec EntropySpec ShiftEntropySpec
noncomputable section

set_option synthInstance.maxSize 300

private theorem continuous_fstPath {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] :
    Continuous (fun (x : Path (E × F)) i => (x i).1) :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)

private theorem continuous_sndPath {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] :
    Continuous (fun (x : Path (E × F)) i => (x i).2) :=
  continuous_pi fun i => continuous_snd.comp (continuous_apply i)

theorem adjoin_conditional : adjoinStatement := by
  intro E _ _ _ _ _ a N χ w hN
  obtain ⟨φ, μ, hφ, hlim, hs⟩ :=
    exists_shiftLimit_subsequence (fun j => adjoinRow χ w (a j)) N hN
  refine ⟨φ, μ, hφ, hlim, hs, fun ν hν => ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2
    (continuous_fstPath (E := E) (F := Background))
  have he (j : ℕ) : firstProcessMarginal (empiricalLaw (adjoinRow χ w (a (φ j))) (N (φ j))) =
      empiricalLaw (a (φ j)) (N (φ j)) := by
    apply Subtype.ext
    exact Measure.map_map continuous_fstPath.measurable (measurable_shiftedRow _)
  change Tendsto (fun j => firstProcessMarginal
    (empiricalLaw (adjoinRow χ w (a (φ j))) (N (φ j)))) atTop (𝓝 (firstProcessMarginal μ)) at hm
  let : MetricSpace E := metrizableSpaceMetric E
  exact tendsto_nhds_unique (hm.congr (fun j => he j)) (hν.2.comp hφ.tendsto_atTop)

theorem projection_conditional : projectionStatement := by
  intro E _ _ _ _ a N χ w μ h
  refine ⟨h.1, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2
    (continuous_sndPath (E := E) (F := Background))
  exact hm.congr fun j => Subtype.ext
    (Measure.map_map continuous_sndPath.measurable (measurable_shiftedRow _))

private theorem continuous_residue (i : ℤ) (m : ℕ+) :
    Continuous (fun x : Path Background => residuePath x i m) :=
  (continuous_apply m).comp (continuous_fst.comp (continuous_apply i))

private theorem continuous_character (i : ℤ) :
    Continuous (fun x : Path Background => characterPath x i) :=
  continuous_fst.comp (continuous_snd.comp (continuous_apply i))

private theorem continuous_truncation (i B : ℤ) :
    Continuous (fun x : Path Background => truncationPath B x i) :=
  (continuous_apply B).comp (continuous_snd.comp (continuous_snd.comp (continuous_apply i)))

private theorem ae_mem_closed_of_prefix {a : Path Background} {N : ℕ → ℕ+}
    {μ : ProcessLaw Background} (h : IsShiftLimitAlong (fun _ => a) N μ)
    {C : Set (Path Background)} (hC : IsClosed C)
    (ha : ∀ n : ℕ, 0 < n → shiftedRow a n ∈ C) :
    ∀ᵐ x ∂(μ : Measure (Path Background)), x ∈ C := by
  have hmass (j : ℕ) : (empiricalLaw a (N j) : Measure (Path Background)) C = 1 := by
    change ((uniformPrefix (N j)).map (shiftedRow a) : Measure (Path Background)) C = 1
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_shiftedRow _) hC.measurableSet]
    change uniformOn (Icc 1 (N j : ℕ)) (shiftedRow a ⁻¹' C) = 1
    rw [← uniformOn_inter_self (finite_Icc _ _)]
    have hsub : Icc 1 (N j : ℕ) ⊆ shiftedRow a ⁻¹' C := fun n hn => ha n hn.1
    rw [inter_eq_left.mpr hsub]
    exact uniformOn_self (finite_Icc _ _) ⟨1, le_rfl, (N j).property⟩
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.2 hC
  simp only [hmass, limsup_const] at hb
  exact (mem_ae_iff_prob_eq_one hC.measurableSet).2 (le_antisymm prob_le_one hb)

private theorem residue_uniform {μ : ProcessLaw Background} (hs : Stationary μ)
    (ht : ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i m,
      residuePath x (i + 1) m = residuePath x i m + 1)
    (i : ℤ) (m : ℕ+) (z : ZMod (m : ℕ)) :
    (μ : Measure (Path Background)) {x | residuePath x i m = z} = ((m : ℕ) : ℝ≥0∞)⁻¹ := by
  let f (x : Path Background) := residuePath x i m
  let ν : Measure (ZMod (m : ℕ)) := (μ : Measure (Path Background)).map f
  have hf : Measurable f := (continuous_residue i m).measurable
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have he (y : ZMod (m : ℕ)) : ν {y + 1} = ν {y} := by
    have hmap : Measure.map (f ∘ shift) (μ : Measure (Path Background)) = ν := by
      rw [← Measure.map_map hf measurable_shift,
        (stationary_iff_measurePreserving μ).mp hs |>.map_eq]
    have hcongr : Measure.map (f ∘ shift) (μ : Measure (Path Background)) =
        Measure.map (fun x => f x + 1) (μ : Measure (Path Background)) :=
      Measure.map_congr (ht.mono fun x hx => hx i m)
    calc
      ν {y + 1} = (Measure.map (f ∘ shift) (μ : Measure (Path Background))) {y + 1} :=
        congrArg (fun η : Measure (ZMod (m : ℕ)) => η {y + 1}) hmap.symm
      _ = ν {y} := by
        rw [hcongr, Measure.map_apply (hf.add_const 1) (measurableSet_singleton _),
      show (fun x => f x + 1) ⁻¹' {y + 1} = f ⁻¹' {y} by ext; simp,
      ← Measure.map_apply hf (measurableSet_singleton _)]
  have hall (y : ZMod (m : ℕ)) : ν {y} = ν {0} := by
    have aux (n : ℕ) : ν {(n : ZMod (m : ℕ))} = ν {0} := by
      induction n with
      | zero => simp
      | succ n ih => simpa only [Nat.cast_succ] using (he (n : ZMod (m : ℕ))).trans ih
    simpa only [ZMod.natCast_zmod_val] using aux y.val
  have hsum : (∑ y : ZMod (m : ℕ), ν {y}) = 1 := by
    rw [sum_measure_singleton]
    simp
  simp only [hall, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have inv : ν {0} = ((m : ℕ) : ℝ≥0∞)⁻¹ := by
    have hne : ((m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast m.ne_zero
    calc
      ν {0} = ((m : ℕ) : ℝ≥0∞)⁻¹ * (((m : ℕ) : ℝ≥0∞) * ν {0}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _), one_mul]
      _ = _ := by rw [hsum, mul_one]
  change (μ : Measure (Path Background)) (f ⁻¹' {z}) = _
  rw [← Measure.map_apply hf (measurableSet_singleton z)]
  exact (hall z).trans inv

theorem residueLaws_conditional : residueLawsStatement := by
  intro χ w N μ h
  have hs := stationary_of_isShiftLimitAlong _ _ _ h
  have hc : ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i (m n : ℕ+)
      (hd : (m : ℕ) ∣ (n : ℕ)),
        ZMod.castHom hd (ZMod (m : ℕ)) (residuePath x i n) = residuePath x i m := by
    simp only [ae_all_iff]
    intro i m n hd
    exact ae_mem_closed_of_prefix h
      (isClosed_eq ((continuous_of_discreteTopology : Continuous (ZMod.castHom hd
        (ZMod (m : ℕ)))).comp (continuous_residue i n)) (continuous_residue i m))
      (fun _ _ => map_intCast ..)
  have ht : ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i m,
      residuePath x (i + 1) m = residuePath x i m + 1 := by
    simp only [ae_all_iff]
    intro i m
    exact ae_mem_closed_of_prefix h
      (isClosed_eq (continuous_residue (i + 1) m) ((continuous_residue i m).add continuous_const))
      (fun n _ => by
        change (((n : ℤ) + (i + 1) : ℤ) : ZMod (m : ℕ)) =
          (((n : ℤ) + i : ℤ) : ZMod (m : ℕ)) + 1
        simp [← add_assoc])
  refine ⟨hc, ht, residue_uniform hs ht, ?_⟩
  simp only [ae_all_iff]
  intro i p
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have hb (k : ℕ) : (μ : Measure (Path Background))
      {x | ¬∃ j, residuePath x i (primePower p j) ≠ 0} ≤
      (((p : ℕ) ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    refine (measure_mono (t := {x | residuePath x i (primePower p k) = 0}) ?_).trans_eq
      (residue_uniform hs ht i (primePower p k) 0)
    intro x hx
    exact not_ne_iff.mp (fun hk => hx ⟨k, hk⟩)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt)) hb

private theorem conductorPart_pos (χ : LocalUniformity.ModelCharacter) (n : ℕ) :
    0 < conductorPart χ n :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private theorem conductorPart_factorization (χ : LocalUniformity.ModelCharacter) {n : ℕ}
    (p : ℕ) : (conductorPart χ n).factorization p =
      if p ∈ (χ.level : ℕ).primeFactors then n.factorization p else 0 := by
  classical
  unfold conductorPart
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
  calc
    _ = ∑ r ∈ (χ.level : ℕ).primeFactors, if r = p then n.factorization p else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hr).factorization]
      by_cases h : r = p
      · simp [h]
      · simp [h, Ne.symm h]
    _ = _ := by simp

private theorem conductorPart_dvd (χ : LocalUniformity.ModelCharacter) {n : ℕ} (hn : 0 < n) :
    conductorPart χ n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (conductorPart_pos χ n).ne' hn.ne']
  intro p
  simp only [conductorPart_factorization]
  split <;> simp

private theorem phase_prod (f : Phase) {s : Finset ℕ} {g : ℕ → ℕ}
    (h : ∀ p ∈ s, 0 < g p) : f (∏ p ∈ s, g p) = ∏ p ∈ s, f (g p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 < g p := fun p hp => h p (Finset.mem_insert_of_mem hp)
    simp only [Finset.prod_insert ha]
    rw [f.map_mul (h a (Finset.mem_insert_self ..)) (Finset.prod_pos hs), ih hs]

private theorem phase_pow (f : Phase) {p : ℕ} (hp : 0 < p) (k : ℕ) : f (p ^ k) = f p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, f.map_mul (pow_pos hp k) hp, ih, pow_succ]

theorem characterStrip_conditional : characterStripStatement := by
  intro χ n hn
  have hd := conductorPart_dvd χ hn
  have hpos : 0 < n / conductorPart χ n := by
    apply Nat.div_pos (Nat.le_of_dvd hn hd) (conductorPart_pos χ n)
  have hc : (n / conductorPart χ n).Coprime (χ.level : ℕ) := by
    by_contra h
    obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpq, χ.level.ne_zero⟩
    have hf : (n / conductorPart χ n).factorization p = 0 := by
      rw [Nat.factorization_div hd, Finsupp.coe_tsub, Pi.sub_apply, conductorPart_factorization,
        ite_eq_left hmem, Nat.sub_self]
    have hp' := (hp.pow_dvd_iff_le_factorization hpos.ne' (k := 1)).mp (by simpa using hpn)
    omega
  refine ⟨hc, ?_⟩
  have hone : Phase.characterStar χ (conductorPart χ n) = 1 := by
    rw [conductorPart, phase_prod _ (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)]
    apply Finset.prod_eq_one
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [phase_pow _ hpp.pos, (Phase.characterStar_apply_prime χ p hpp).2
      (χ.primitive.symm ▸ Nat.dvd_of_mem_primeFactors hp), one_pow]
  conv_lhs => rw [← Nat.mul_div_cancel' hd, (Phase.characterStar χ).map_mul
    (conductorPart_pos χ n) hpos, hone, one_mul]
  exact Phase.characterStar_apply_coprime χ _ hpos (χ.primitive.symm ▸ hc)

theorem conductorOne_conditional : conductorOneStatement :=
  Phase.characterStar_of_conductor_one

private theorem ae_at_all_sites {μ : ProcessLaw Background} (hs : Stationary μ)
    {A : Set Background} (hA : MeasurableSet A)
    (h0 : ∀ᵐ x ∂(μ : Measure (Path Background)), x 0 ∈ A) :
    ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i : ℤ, x i ∈ A := by
  have hstep (i : ℤ) :
      (∀ᵐ x ∂(μ : Measure (Path Background)), x (i + 1) ∈ A) ↔
        ∀ᵐ x ∂(μ : Measure (Path Background)), x i ∈ A := by
    have he := MeasureTheory.ae_map_iff (μ := (μ : Measure (Path Background)))
      measurable_shift.aemeasurable (hA.preimage (measurable_pi_apply i))
    rw [(stationary_iff_measurePreserving μ).mp hs |>.map_eq] at he
    exact he.symm
  rw [ae_all_iff]
  intro i
  induction i using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact (hstep n).2 ih
  | pred n ih =>
    apply (hstep (-(n : ℤ) - 1)).1
    simpa using ih

private def positiveModulus (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

private def representative (m : ℕ+) (z : ZMod (m : ℕ)) : ℕ+ :=
  ⟨z.val + (m : ℕ), Nat.add_pos_right _ m.property⟩

private theorem representative_cast (m : ℕ+) (z : ZMod (m : ℕ)) :
    (((representative m z : ℕ+) : ℕ) : ZMod (m : ℕ)) = z := by
  change ((z.val + (m : ℕ) : ℕ) : ZMod (m : ℕ)) = z
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

private def constantOnClass (f : ℕ → Circle) (m : ℕ+) (z : ZMod (m : ℕ)) : Prop :=
  ∀ n : ℕ, 0 < n → (n : ZMod (m : ℕ)) = z → f n = f (representative m z)

private theorem exists_constantOnClass (f : ℕ → Circle) (S : Finset ℕ) (q : ℕ+)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (stable : ∀ n n' : ℕ, 0 < n → 0 < n' →
      (∀ p ∈ S, n.factorization p = n'.factorization p) →
      Nat.ModEq ((q : ℕ) * ∏ p ∈ S, p ^ n.factorization p) n n' → f n = f n')
    (r : Residues)
    (hc : ∀ (m n : ℕ+) (hd : (m : ℕ) ∣ (n : ℕ)),
      ZMod.castHom hd (ZMod (m : ℕ)) (r n) = r m)
    (hv : ∀ p, ∃ k, r (primePower p k) ≠ 0) :
    ∃ m : ℕ+, constantOnClass f m (r m) := by
  classical
  choose k hk using hv
  let K (p : ℕ) := if hp : Nat.Prime p then k ⟨p, hp⟩ else 0
  let M : ℕ := ∏ p ∈ S, p ^ K p
  let m : ℕ+ := ⟨(q : ℕ) * M, mul_pos q.property
    (Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _)⟩
  have hd (p : ℕ) (hp : p ∈ S) : p ^ K p ∣ (m : ℕ) :=
    (Finset.dvd_prod_of_mem (fun p => p ^ K p) hp).trans (dvd_mul_left M (q : ℕ))
  have hnonzero (n : ℕ) (hn : (n : ZMod (m : ℕ)) = r m) (p : ℕ) (hp : p ∈ S) :
      ¬ p ^ K p ∣ n := by
    let P : Nat.Primes := ⟨p, hS p hp⟩
    have hK : K p = k P := dite_eq_left (hS p hp)
    have he : (primePower P (k P) : ℕ) = p ^ K p := by
      change p ^ k P = p ^ K p
      rw [hK]
    have hdiv : (primePower P (k P) : ℕ) ∣ (m : ℕ) := he.symm ▸ hd p hp
    have hcast := hc (primePower P (k P)) m hdiv
    rw [← hn, map_natCast] at hcast
    intro h
    exact hk P (hcast ▸ (ZMod.natCast_eq_zero_iff _ _).2 (he.symm ▸ h))
  refine ⟨m, fun n hn hz => ?_⟩
  let n' := representative m (r m)
  have hz' : ((n' : ℕ) : ZMod (m : ℕ)) = r m := representative_cast m (r m)
  have hEq := (ZMod.natCast_eq_natCast_iff _ _ _).1 (hz.trans hz'.symm)
  have hlt (p : ℕ) (hp : p ∈ S) : n.factorization p < K p := by
    exact Nat.lt_of_not_ge (fun h => hnonzero n hz p hp
      (((hS p hp).pow_dvd_iff_le_factorization hn.ne').2 h))
  have hval (p : ℕ) (hp : p ∈ S) : n.factorization p = (n' : ℕ).factorization p := by
    have heq (a : ℕ) (ha : a ≤ K p) : p ^ a ∣ n ↔ p ^ a ∣ (n' : ℕ) := by
      have hh := hEq.of_dvd ((pow_dvd_pow p ha).trans (hd p hp))
      exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp
        (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)), fun h => Nat.modEq_zero_iff_dvd.mp
        (hh.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩
    have hlt' : (n' : ℕ).factorization p < K p :=
      Nat.lt_of_not_ge (fun h => hnonzero n' hz' p hp
        (((hS p hp).pow_dvd_iff_le_factorization n'.ne_zero).2 h))
    have heq' (a : ℕ) (ha : a ≤ K p) :
        a ≤ n.factorization p ↔ a ≤ (n' : ℕ).factorization p := by
      rw [← (hS p hp).pow_dvd_iff_le_factorization hn.ne',
        ← (hS p hp).pow_dvd_iff_le_factorization n'.ne_zero]
      exact heq a ha
    exact le_antisymm ((heq' _ (hlt p hp).le).1 le_rfl) ((heq' _ hlt'.le).2 le_rfl)
  refine stable n n' hn n'.property hval (hEq.of_dvd ?_)
  exact Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _
    (fun p hp => pow_dvd_pow _ (hlt p hp).le))

private theorem decode_of_constantOnClass
    {χ : LocalUniformity.ModelCharacter} {w : Phase} {N : ℕ → ℕ+} {μ : ProcessLaw Background}
    (h : IsShiftLimitAlong (fun _ => backgroundRow χ w) N μ)
    (f : ℕ → Circle) (g : Background → Circle) (hg : Continuous g)
    (hrow : ∀ n : ℕ, 0 < n → g (backgroundRow χ w n) = f n)
    (hcover : ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i : ℤ,
      ∃ m : ℕ+, constantOnClass f m (residuePath x i m)) :
    ∃ d : Residues → Circle, Measurable d ∧
      ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i : ℤ, g (x i) = d (residuePath x i) := by
  classical
  let G (r : Residues) (k : ℕ) := constantOnClass f (positiveModulus k) (r (positiveModulus k))
  have hG (k : ℕ) : MeasurableSet {r | G r k} := by
    let T := {z : ZMod (positiveModulus k : ℕ) | constantOnClass f (positiveModulus k) z}
    exact (T.to_countable.measurableSet).preimage (measurable_pi_apply (positiveModulus k))
  let P (k : ℕ) (r : Residues) := G r k ∨ ¬ ∃ j, G r j
  have hP (r : Residues) : ∃ k, P k r := by
    by_cases h' : ∃ j, G r j
    · obtain ⟨k, hk⟩ := h'
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr h'⟩
  have hp (k : ℕ) : MeasurableSet {r | P k r} := by
    have he : {r | P k r} = {r | G r k} ∪ (⋃ j, {r | G r j})ᶜ := by
      ext r
      simp [P]
    rw [he]
    exact (hG k).union (MeasurableSet.iUnion hG).compl
  let F (k : ℕ) (r : Residues) := f (representative (positiveModulus k) (r (positiveModulus k)))
  let d (r : Residues) := F (Nat.find (hP r)) r
  have hF (k : ℕ) : Measurable (F k) :=
    (measurable_of_countable (fun z : ZMod (positiveModulus k : ℕ) =>
      f (representative (positiveModulus k) z))).comp (measurable_pi_apply (positiveModulus k))
  refine ⟨d, Measurable.find hF hp hP, ?_⟩
  have ha : ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i (m : ℕ+) (z : ZMod (m : ℕ)),
      constantOnClass f m z → residuePath x i m = z → g (x i) = f (representative m z) := by
    simp only [ae_all_iff]
    intro i m z hz
    let A : Set Background := {b | b.1 m ≠ z} ∪ {b | g b = f (representative m z)}
    have hl : IsClosed ({z}ᶜ : Set (ZMod (m : ℕ))) := (isOpen_discrete _).isClosed_compl
    have ht : Continuous (fun b : Background => b.1 m) := (continuous_apply m).comp continuous_fst
    have hA : IsClosed A := (hl.preimage ht).union (isClosed_eq hg continuous_const)
    suffices hA' : ∀ᵐ x ∂(μ : Measure (Path Background)), x i ∈ A by
      exact hA'.mono fun x hx he => hx.resolve_left (fun hh => hh he)
    apply (ae_all_iff.mp (ae_at_all_sites (stationary_of_isShiftLimitAlong _ _ _ h)
      hA.measurableSet ?_)) i
    refine ae_mem_closed_of_prefix h (hA.preimage (continuous_apply 0)) fun n hn => ?_
    by_cases he : (n : ZMod (m : ℕ)) = z
    · right
      change g (backgroundRow χ w ((n : ℤ) + 0)) = _
      rw [add_zero, hrow n hn]
      exact hz n hn he
    · left
      change (((n : ℤ) + 0 : ℤ) : ZMod (m : ℕ)) ≠ z
      simpa using he
  filter_upwards [ha, hcover] with x hx hc i
  let r := residuePath x i
  have hExist : ∃ k, G r k := by
    obtain ⟨m, hm⟩ := hc i
    refine ⟨(m : ℕ) - 1, ?_⟩
    have he : positiveModulus ((m : ℕ) - 1) = m := Subtype.ext (by
      change (m : ℕ) - 1 + 1 = (m : ℕ)
      exact Nat.sub_add_cancel m.property)
    change constantOnClass f (positiveModulus ((m : ℕ) - 1)) (r (positiveModulus ((m : ℕ) - 1)))
    exact (congrArg (fun j : ℕ+ => constantOnClass f j (r j)) he).mpr hm
  let k := Nat.find (hP r)
  have hk : G r k := (Nat.find_spec (hP r)).resolve_right (not_not_intro hExist)
  exact hx i (positiveModulus k) (r (positiveModulus k)) hk rfl

theorem decoding_conditional : decodingStatement := by
  intro χ w N μ h
  obtain ⟨hcoh, _, _, hval⟩ := residueLaws_conditional χ w N μ h
  have hc : ∃ d : Residues → Circle, Measurable d ∧
      ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i : ℤ, characterPath x i = d (residuePath x i) := by
    refine decode_of_constantOnClass h (Phase.characterStar χ) (fun b => b.2.1) (continuous_fst.comp continuous_snd) ?_ ?_
    · intro n _
      change Phase.characterStar χ (Int.toNat (n : ℤ)) = _
      rw [Int.toNat_natCast]
    · filter_upwards [hcoh, hval] with x hx hv i
      refine exists_constantOnClass _ (χ.level : ℕ).primeFactors χ.level
        (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_ _ (hx i) (hv i)
      intro n n' hn hn' hvals hcong
      have hd : conductorPart χ n = conductorPart χ n' :=
        Finset.prod_congr rfl fun p hp => congrArg (fun a => p ^ a) (hvals p hp)
      have hz : Nat.ModEq (χ.level : ℕ) (n / conductorPart χ n) (n' / conductorPart χ n') := by
        apply Nat.ModEq.mul_left_cancel' (conductorPart_pos χ n).ne'
        have hright : conductorPart χ n * (n' / conductorPart χ n') = n' := by
          rw [hd, Nat.mul_div_cancel' (conductorPart_dvd χ hn')]
        rw [Nat.mul_div_cancel' (conductorPart_dvd χ hn), hright, mul_comm]
        exact hcong
      apply Subtype.ext
      rw [(characterStrip_conditional χ n hn).2, (characterStrip_conditional χ n' hn').2,
        (ZMod.natCast_eq_natCast_iff _ _ _).2 hz]
  have ht (B : ℤ) : ∃ d : Residues → Circle, Measurable d ∧
      ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i : ℤ, truncationPath B x i = d (residuePath x i) := by
    refine decode_of_constantOnClass h (truncated w B) (fun b => b.2.2 B)
      ((continuous_apply B).comp (continuous_snd.comp continuous_snd)) ?_ ?_
    · intro n _
      change truncated w B (Int.toNat (n : ℤ)) = _
      rw [Int.toNat_natCast]
    · filter_upwards [hcoh, hval] with x hx hv i
      refine exists_constantOnClass _ ((Finset.range (B.toNat + 1)).filter Nat.Prime) 1
        (fun p hp => (Finset.mem_filter.mp hp).2) ?_ _ (hx i) (hv i)
      intro n n' _ _ hvals _
      exact Finset.prod_congr rfl fun p hp => congrArg (fun a => w p ^ a) (hvals p hp)
  obtain ⟨c, hcm, hca⟩ := hc
  choose t htm hta using ht
  refine ⟨c, t, hcm, htm, ?_⟩
  filter_upwards [hca, ae_all_iff.mpr hta] with x hx hy i
  exact ⟨hx i, fun B => hy B i⟩

private theorem stationary_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : ProcessLaw E} (hs : Stationary μ) {f : Path E → Path F} (hf : Measurable f)
    (hc : ∀ x, f (shift x) = shift (f x)) : Stationary (μ.map f) := by
  apply (stationary_iff_measurePreserving _).mpr
  refine ⟨measurable_shift, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_shift hf,
    show shift ∘ f = f ∘ shift from funext (fun x => (hc x).symm),
    ← Measure.map_map hf measurable_shift, (stationary_iff_measurePreserving μ).mp hs |>.map_eq]

theorem entropy_conditional
    (periodic : processEntropyPeriodicStatement.{0})
    (joining : processEntropyJoiningZeroStatement.{0, 0})
    (factor : processEntropyFactorLeStatement.{0, 0}) :
    entropyStatement := by
  intro χ w N μ h
  have hs := stationary_of_isShiftLimitAlong _ _ _ h
  let ν := μ.map residuePath
  have hr : Measurable residuePath :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun m => (continuous_residue i m).measurable
  have hsν : Stationary ν := stationary_map hs hr (fun _ => rfl)
  obtain ⟨_, htranslate, _, _⟩ := residueLaws_conditional χ w N μ h
  have hzero : processEntropy ν = 0 := by
    apply joining ν hsν
    intro m
    have hm : (processMarginal m ν : ProcessLaw (ZMod (m : ℕ))) =
        μ.map (fun x i => residuePath x i m) := Subtype.ext
      (Measure.map_map (measurable_componentPath m) hr)
    change processEntropy (processMarginal m ν) = 0
    rw [hm]
    have hmeas : Measurable (fun (x : Path Background) i => residuePath x i m) :=
      measurable_pi_iff.mpr fun i => (continuous_residue i m).measurable
    apply periodic _ (stationary_map hs hmeas (fun _ => rfl)) m
    rw [ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff hmeas.aemeasurable ?_).2 ?_
    · simp only [Function.Periodic, Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun (measurable_pi_apply (i + ((m : ℕ) : ℤ)))
          (measurable_pi_apply i)
    · filter_upwards [htranslate] with x hx i
      have hk (k : ℕ) : residuePath x (i + k) m = residuePath x i m + (k : ZMod (m : ℕ)) := by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, ← add_assoc, hx, ih, Nat.cast_succ, add_assoc]
      simpa only [ZMod.natCast_self, add_zero] using hk m
  obtain ⟨c, t, hcm, htm, hdecode⟩ := decoding_conditional χ w N μ h
  have factorZero (d : Residues → Circle) (hd : Measurable d)
      (g : Path Background → Path Circle) (hg : Measurable g)
      (he : ∀ᵐ x ∂(μ : Measure (Path Background)), g x = fun i => d (residuePath x i)) :
      processEntropy (μ.map g) = 0 := by
    let f (y : Path Residues) : Path Circle := fun i => d (y i)
    have hf : Measurable f :=
      measurable_pi_iff.mpr fun i => hd.comp (measurable_pi_apply i)
    have hmap : μ.map g = ν.map f := by
      apply Subtype.ext
      change Measure.map g (μ : Measure (Path Background)) =
        Measure.map f (Measure.map residuePath (μ : Measure (Path Background)))
      rw [Measure.map_map hf hr]
      exact Measure.map_congr he
    rw [hmap]
    apply le_antisymm _ bot_le
    exact (factor ν hsν f hf (Eventually.of_forall fun _ => rfl)).trans_eq hzero
  refine ⟨hzero, factorZero c hcm characterPath ?_ ?_, fun B => factorZero (t B) (htm B)
    (truncationPath B) ?_ ?_⟩
  · exact measurable_pi_iff.mpr fun i => (continuous_character i).measurable
  · exact hdecode.mono fun x hx => funext fun i => (hx i).1
  · exact measurable_pi_iff.mpr fun i => (continuous_truncation i B).measurable
  · exact hdecode.mono fun x hx => funext fun i => (hx i).2 B

end
end ShiftLimits.ResidueBackground

theorem _root_.«ShiftLimits».«ResidueBackground».«adjoin» : _root_.«ShiftLimits».«ResidueBackgroundSpec».«adjoinStatement» :=
  @_root_.«ShiftLimits».«ResidueBackground».«adjoin_conditional»
theorem _root_.«ShiftLimits».«ResidueBackground».«characterStrip» : _root_.«ShiftLimits».«ResidueBackgroundSpec».«characterStripStatement» :=
  @_root_.«ShiftLimits».«ResidueBackground».«characterStrip_conditional»
theorem _root_.«ShiftLimits».«ResidueBackground».«conductorOne» : _root_.«ShiftLimits».«ResidueBackgroundSpec».«conductorOneStatement» :=
  @_root_.«ShiftLimits».«ResidueBackground».«conductorOne_conditional»
theorem _root_.«ShiftLimits».«ResidueBackground».«decoding» : _root_.«ShiftLimits».«ResidueBackgroundSpec».«decodingStatement» :=
  @_root_.«ShiftLimits».«ResidueBackground».«decoding_conditional»
theorem _root_.«ShiftLimits».«ResidueBackground».«entropy» : _root_.«ShiftLimits».«ResidueBackgroundSpec».«entropyStatement» :=
  @_root_.«ShiftLimits».«ResidueBackground».«entropy_conditional» (@_root_.«ShiftLimits».«processEntropyPeriodic».{0}) (@_root_.«ShiftLimits».«processEntropyJoiningZero».{0, 0}) (@_root_.«ShiftLimits».«processEntropyFactorLe».{0, 0})
theorem _root_.«ShiftLimits».«ResidueBackground».«projection» : _root_.«ShiftLimits».«ResidueBackgroundSpec».«projectionStatement» :=
  @_root_.«ShiftLimits».«ResidueBackground».«projection_conditional»
theorem _root_.«ShiftLimits».«ResidueBackground».«residueLaws» : _root_.«ShiftLimits».«ResidueBackgroundSpec».«residueLawsStatement» :=
  @_root_.«ShiftLimits».«ResidueBackground».«residueLaws_conditional»
