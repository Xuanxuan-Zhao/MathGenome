import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueCRT
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueHaar
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ComplexShiftLimits.ResidueHaar

open ResidueHaarSpec ResidueSpec
open OrdinaryV89 (PrimeIntegers)
open OrdinaryV89.ApResidueLawsSpec (RetainedIntegers retainedHaar)
open OrdinaryV89.ProfiniteInt (continuous_residue haar_residue_mass haar_translation)

theorem digitSampling : digitSamplingStatement := OrdinaryV89.ApResidueLaws.digitSampling

theorem coordinateLaws : coordinateLawsStatement := OrdinaryV89.ApResidueLaws.coordinateLaws

theorem haarCharacterization : haarCharacterizationStatement :=
  OrdinaryV89.ApResidueLaws.haarCharacterization

theorem coprimeResidues : coprimeResiduesStatement :=
  OrdinaryV89.ApResidueLaws.coprimeResidues

theorem integerDense : integerDenseStatement := OrdinaryV89.ApResidueLaws.integerDense

theorem translationInvariant : translationInvariantStatement :=
  fun t => ⟨(continuous_const.add continuous_id).measurable, haar_translation t⟩

private theorem digit_prefix (p : Nat.Primes) (k : ℕ) (d : ℕ → Fin p.val) :
    (((OrdinaryV89.ApPadicSpec.prefixResidue p.val (k + 1) (fun i => d i)).val /
      p.val ^ k : ℕ) : ZMod p.val) = (d k).val := by
  let w := List.ofFn (fun i : Fin (k + 1) => (d i).val)
  have hw : ∀ x ∈ w, x < p.val := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (d i).isLt
  have hlen : w.length = k + 1 := List.length_ofFn
  have hlt : Nat.ofDigits p.val w < p.val ^ (k + 1) := by
    rw [← hlen]
    exact Nat.ofDigits_lt_base_pow_length p.property.one_lt hw
  have hk : k < w.length := by omega
  have hdrop : w.drop k = [(d k).val] := by
    rw [List.drop_eq_getElem_cons hk, List.drop_eq_nil_of_le (by omega)]
    exact congrArg (fun x => [x]) (List.getElem_ofFn hk)
  change (((((Nat.ofDigits p.val w : ℕ) : ZMod (p.val ^ (k + 1))).val /
    p.val ^ k : ℕ) : ZMod p.val)) = _
  rw [ZMod.val_natCast_of_lt hlt, Nat.ofDigits_div_pow_eq_ofDigits_drop _ p.property.pos w hw,
    hdrop, Nat.ofDigits_singleton]

theorem digitLaws : digitLawsStatement := by
  classical
  obtain ⟨X, e, hm, hi, hu, hp, hs⟩ := digitSampling
  let g : ℝ → ProfiniteInt := fun x p => e p (fun n => X (p, n) x)
  let c (i : Nat.Primes × ℕ) (a : Fin i.1.val) : ZMod i.1.val := a.val
  have hc (i : Nat.Primes × ℕ) : Measurable (c i) := measurable_of_finite _
  have hd (i : Nat.Primes × ℕ) : Measurable (digit i.1 i.2) :=
    ComplexShiftLimits.measurableDigit i.1 i.2
  have hcomp (i : Nat.Primes × ℕ) : digit i.1 i.2 ∘ g = c i ∘ X i := by
    funext x
    change (((LocalUniformity.Compatible.residue i.1.val (i.2 + 1)
      (e i.1 (fun n => X (i.1, n) x))).val / i.1.val ^ i.2 : ℕ) : ZMod i.1.val) = _
    rw [hp]
    exact digit_prefix i.1 i.2 (fun n => X (i.1, n) x)
  have hgm : MeasurePreserving g _ residueHaar := hs
  refine ⟨?_, ?_⟩
  · rw [iIndepFun_iff]
    intro s A hA
    have hAm (i) (hi : i ∈ s) : MeasurableSet (A i) := (hd i).comap_le _ (hA i hi)
    have hAi (i) (hi : i ∈ s) :
        MeasurableSet[(inferInstance : MeasurableSpace (ZMod i.1.val)).comap
          (digit i.1 i.2 ∘ g)] (g ⁻¹' A i) := by
      obtain ⟨B, hB, hAB⟩ := MeasurableSpace.measurableSet_comap.mp (hA i hi)
      exact MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, by rw [← hAB]; rfl⟩
    have hind : iIndepFun (fun i : Nat.Primes × ℕ => digit i.1 i.2 ∘ g)
        Specs.OrdinaryV89.ApSampling.unitLaw := by
      simp_rw [hcomp]
      exact hi.comp c hc
    have he (B : Set ProfiniteInt) (hB : MeasurableSet B) :
        residueHaar B = Specs.OrdinaryV89.ApSampling.unitLaw (g ⁻¹' B) :=
      (hgm.measure_preimage hB.nullMeasurableSet).symm
    calc
      residueHaar (⋂ i ∈ s, A i) =
          Specs.OrdinaryV89.ApSampling.unitLaw (⋂ i ∈ s, g ⁻¹' A i) := by
        simpa only [preimage_iInter, Finset.mem_coe] using he _ (MeasurableSet.biInter s.countable_toSet hAm)
      _ = ∏ i ∈ s, Specs.OrdinaryV89.ApSampling.unitLaw (g ⁻¹' A i) :=
        hind.meas_biInter hAi
      _ = ∏ i ∈ s, residueHaar (A i) :=
        Finset.prod_congr rfl fun i hi => (he _ (hAm i hi)).symm
  · intro p k a
    let i : Nat.Primes × ℕ := (p, k)
    change (residueHaar.map (digit i.1 i.2)) {a} = _
    rw [← hgm.map_eq, Measure.map_map (hd i) hgm.measurable, hcomp,
      ← Measure.map_map (hc i) (hm i), Measure.map_apply (hc i) (measurableSet_singleton _)]
    have hpre : c i ⁻¹' {a} = {⟨a.val, ZMod.val_lt a⟩} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hx
        apply Fin.ext
        exact (ZMod.val_natCast_of_lt x.isLt).symm.trans (congrArg ZMod.val hx)
      · rintro rfl
        exact ZMod.natCast_zmod_val a
    rw [hpre, hu]

theorem translationOneUnique : translationOneUniqueStatement := by
  intro μ hμ h
  let := hμ
  apply (haarCharacterization.2.2 μ).2
  intro q hq r
  let R := residue q
  let F (a : ZMod q) := R ⁻¹' ({a} : Set (ZMod q))
  have hF (a : ZMod q) : MeasurableSet (F a) :=
    (measurableSet_singleton a).preimage (continuous_residue q).measurable
  have hstep (a : ZMod q) : μ (F (a + 1)) = μ (F a) := by
    have hpre : translate 1 ⁻¹' F (a + 1) = F a := by
      ext z
      change R (z + (1 : ℤ)) = a + 1 ↔ R z = a
      rw [map_add, map_intCast, Int.cast_one, add_left_inj]
    calc
      μ (F (a + 1)) = (μ.map (translate 1)) (F (a + 1)) := by rw [h.map_eq]
      _ = μ (F a) := by rw [Measure.map_apply h.measurable (hF _), hpre]
  have hn (n : ℕ) : μ (F (n : ZMod q)) = μ (F 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  have heq (a : ZMod q) : μ (F a) = μ (F 0) := by
    simpa using hn a.val
  have hsum := sum_measure_preimage_singleton (μ := μ) (f := R)
    Finset.univ (fun a _ => hF a)
  change (∑ a : ZMod q, μ (F a)) = _ at hsum
  have hm : μ (F 0) * (q : ℝ≥0∞) = 1 := by
    simpa only [heq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Finset.coe_univ, Set.preimage_univ, measure_univ, mul_comm] using hsum
  exact (heq r).trans (ENNReal.eq_inv_of_mul_eq_one_left hm)

theorem translationOneErgodic : translationOneErgodicStatement := by
  change Ergodic (fun z : ProfiniteInt => z + 1) residueHaar
  simp only [add_comm _ (1 : ProfiniteInt)]
  apply ergodic_add_left_of_denseRange_zsmul
  change DenseRange (fun n : ℤ => n • (1 : ResidueSpec.ProfiniteInt))
  have he : (fun n : ℤ => n • (1 : ResidueSpec.ProfiniteInt)) = ResidueSpec.diagonal :=
    funext fun n => zsmul_one n
  rw [he]
  exact integerDense.2

theorem primeCosetLaw : primeCosetLawStatement := by
  intro p t
  let R := residue p.val
  let C := {z | R z = R t}
  let A := fun z : ProfiniteInt => t + z
  let M := OrdinaryV89.ApDivisionSpec.multiply p.val
  have hA : MeasurePreserving A residueHaar residueHaar := translationInvariant t
  have hM : Continuous M := (OrdinaryV89.ApDivision.image p.val).1
  have hC : MeasurableSet C :=
    (measurableSet_singleton _).preimage (continuous_residue p.val).measurable
  have hpre : A ⁻¹' C = OrdinaryV89.ApDivisionSpec.zeroClass p.val := by
    ext z
    change R (t + z) = R t ↔ R z = 0
    rw [map_add, add_eq_left]
  have hr := hA.restrict_preimage hC
  rw [hpre] at hr
  change residueHaar.map (A ∘ M) = (p.val : ℝ≥0∞) • residueHaar.restrict C
  have hpush : residueHaar.map M = (p.val : ℝ≥0∞) •
      residueHaar.restrict (OrdinaryV89.ApDivisionSpec.zeroClass p.val) :=
    OrdinaryV89.ApDivision.pushforward p.val
  rw [← Measure.map_map hA.measurable hM.measurable, hpush, Measure.map_smul, hr.map_eq]
  exact hA.measurable.aemeasurable


theorem retainedProjection : retainedProjectionStatement :=
  fun S => (OrdinaryV89.ApResidueLaws.retainedInvariance S 0 1).1

theorem retainedTranslationErgodic : retainedTranslationErgodicStatement := by
  intro S L hL
  have hmul := (OrdinaryV89.ApResidueLaws.retainedInvariance S 0 1).2.2.2 L hL
  apply (hmul.comp (retainedProjection S)).ergodic_of_ergodic_semiconj
    translationOneErgodic (continuous_const.add continuous_id).measurable
  intro z
  funext p
  change (L : PrimeIntegers p.val) * (z p.val + ((1 : ℤ) : PrimeIntegers p.val)) =
    (L : PrimeIntegers p.val) + (L : PrimeIntegers p.val) * z p.val
  rw [Int.cast_one, mul_add, mul_one, add_comm]

theorem finiteTranslationErgodic : finiteTranslationErgodicStatement := by
  classical
  intro S L hL s a R ν
  let m (p : s) := p.val.val.val ^ a p
  let (p : s) : NeZero (m p) := ⟨pow_ne_zero _ p.val.val.property.ne_zero⟩
  have hcop : Pairwise (fun p q : s => (m p).Coprime (m q)) := by
    intro p q hpq
    exact (Nat.coprime_primes p.val.val.property q.val.val.property).2
      (fun h => hpq (Subtype.ext (Subtype.ext (Subtype.ext h)))) |>.pow _ _
  have hR (p : s) : Measurable (residue (m p)) := (continuous_residue (m p)).measurable
  have hmR : Measurable R := Measurable.of_eval fun p =>
    (LocalUniformity.Compatible.Results.residue_continuous p.val.val.val (a p)).measurable.comp
      (measurable_pi_apply p.val)
  have hmp : MeasurePreserving R (retainedHaar S) ν := ⟨hmR, rfl⟩
  refine ⟨?_, ?_⟩
  · have hmap : ν = residueHaar.map (fun z p => residue (m p) z) := by
      change (retainedHaar S).map R = _
      rw [← (retainedProjection S).map_eq, Measure.map_map hmR (retainedProjection S).measurable]
      congr 1
      funext z p
      exact (ComplexShiftLimits.ResidueCRT.residueAtPrimePower p.val.val (a p) z).symm
    obtain ⟨hi, hu⟩ := coprimeResidues m hcop
    intro r
    rw [hmap, hi.map_fun_eq_pi_map (fun p => (hR p).aemeasurable), Measure.pi_singleton]
    simp_rw [hu]
    change (∏ p, (m p : ℝ≥0∞)⁻¹) = _
    rw [← ENNReal.prod_inv_distrib (fun _ _ p _ _ => Or.inr (ENNReal.natCast_ne_top (m p)))]
    simp [m, Nat.cast_pow]
  · apply hmp.ergodic_of_ergodic_semiconj (retainedTranslationErgodic S L hL)
      (measurable_of_finite _)
    intro z
    ext p
    exact (map_add (LocalUniformity.Compatible.residue p.val.val.val (a p)) _ _).trans
      (congrArg (· + _) (map_intCast (LocalUniformity.Compatible.residue p.val.val.val (a p)) L))

end ComplexShiftLimits.ResidueHaar
