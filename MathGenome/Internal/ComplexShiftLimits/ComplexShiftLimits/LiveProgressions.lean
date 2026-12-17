import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveProgressions
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveModulus
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueHaar
import Mathlib.Analysis.SpecialFunctions.Log.Summable

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace ComplexShiftLimits

open LiveProgressionsSpec (existsLiveProgressionStatement liveProgressionConditionalPosStatement)

abbrev liveRun := LiveProgressionsSpec.liveRun

namespace LiveProgressions

open OrdinaryV89.ProfiniteInt (continuous_residue haar_residue_mass)
open OrdinaryV89.ApResidueLawsSpec (RetainedIntegers retainedHaar)

private abbrev remaining (B : Set Nat.Primes) (L : ℕ+) : Set Nat.Primes :=
  {p ∈ B | ¬p.val ∣ L.val}

private theorem remaining_large {B : Set Nat.Primes} {k : ℕ} {q : ℕ+}
    (p : remaining B (liveModulus B k q)) : k + 2 < p.val.val := by
  apply lt_of_not_ge
  intro hp
  exact p.prop.2 ((primeDvdLiveModulus B k q p.val).2
    ((memLiveModulusPrimes B k q p.val).2 ⟨p.prop.1, Or.inr hp⟩))

private def allowed (L : ℕ+) (j : ℕ) (p : Nat.Primes) : Set (ZMod p.val) :=
  {r | ∀ i : Fin j, r + (i.val : ZMod p.val) * (L.val : ZMod p.val) ≠ 0}

private theorem residue_translate (m : ℕ) [NeZero m] (h : ℤ) (z : ProfiniteInt) :
    residue m (translate h z) = residue m z + (h : ZMod m) := by
  change residue m (z + (h : ProfiniteInt)) = _
  rw [map_add, map_intCast]

private theorem translate_mp (h : ℤ) : MeasurePreserving (translate h) residueHaar residueHaar := by
  change MeasurePreserving (fun z => z + diagonal h) _ _
  simp only [add_comm _ (diagonal h)]
  exact ResidueHaar.translationInvariant (diagonal h)

private theorem local_residue (p : Nat.Primes) (z : ProfiniteInt) :
    residue p.val z = ((LocalUniformity.Compatible.residue p.val 1 (z p)).val : ZMod p.val) := by
  rw [← ResidueCRT.residueAtPrimePower p 1 z]
  have hd : p.val ∣ p.val ^ 1 := by simp
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using
    (OrdinaryV89.ProfiniteInt.residue_compatible p.val (p.val ^ 1) hd z).symm

private theorem on_unit_class {B : Set Nat.Primes} {k j : ℕ} {q : ℕ+}
    {z : ProfiniteInt}
    (hx : residue (liveModulus B k q : ℕ) z ∈ liveResidues B k q) :
    z ∈ liveRun B (liveModulus B k q) j ↔
      ∀ p : remaining B (liveModulus B k q), residue p.val.val z ∈
        allowed (liveModulus B k q) j p.val := by
  let L := liveModulus B k q
  constructor
  · intro hz p i
    have h := hz i (⟨p.val, p.prop.1⟩ : B)
    rwa [residue_translate, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at h
  · intro hz i p
    change residue p.val.val (translate ((i.val : ℤ) * (L.val : ℤ)) z) ≠ 0
    rw [residue_translate, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    by_cases hd : p.val.val ∣ L.val
    · have hun := (memLiveResiduesIff B k q z).1 hx p.val
          ((primeDvdLiveModulus B k q p.val).1 hd)
      rwa [(ZMod.natCast_eq_zero_iff _ _).2 hd, mul_zero, add_zero]
    · exact hz ⟨p.val, p.prop, hd⟩ i

private theorem allowed_mass (L : ℕ+) (j : ℕ) (p : Nat.Primes)
    (hd : ¬p.val ∣ L.val) (hj : j < p.val) :
    residueHaar (residue p.val ⁻¹' allowed L j p) =
      ENNReal.ofReal (1 - (j : ℝ) / p.val) := by
  classical
  let f (i : Fin j) : ZMod p.val := -((i.val : ZMod p.val) * (L.val : ZMod p.val))
  have hunit := (ZMod.isUnit_iff_coprime L.val p.val).2
    (p.prop.coprime_iff_not_dvd.2 hd).symm
  have hinj : Function.Injective f := by
    intro a b hab
    have he := hunit.mul_right_cancel (neg_injective hab)
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (a.isLt.trans hj),
      ZMod.val_natCast_of_lt (b.isLt.trans hj)] using congrArg ZMod.val he
  let s : Finset (ZMod p.val) := (Finset.univ.image f)ᶜ
  have hs : (s : Set (ZMod p.val)) = allowed L j p := by
    ext r
    simp only [s, Finset.mem_coe, Finset.mem_compl, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists]
    change (∀ i, ¬ f i = r) ↔ ∀ i : Fin j, r + (i.val : ZMod p.val) * (L.val : ZMod p.val) ≠ 0
    simp only [eq_comm (a := f _), f, eq_neg_iff_add_eq_zero]
  have hcard : s.card = p.val - j := by
    rw [show s = _ from rfl, Finset.card_compl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin, ZMod.card]
  have hm (a : ZMod p.val) : MeasurableSet (residue p.val ⁻¹' {a}) :=
    (measurableSet_singleton a).preimage (continuous_residue p.val).measurable
  rw [← hs, ← sum_measure_preimage_singleton s (fun a _ => hm a)]
  simp_rw [show ∀ a : ZMod p.val, residueHaar (residue p.val ⁻¹' {a}) =
      (p.val : ℝ≥0∞)⁻¹ from fun a => haar_residue_mass p.val a]
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [show (1 - (j : ℝ) / p.val) = ((p.val : ℝ) - j) * (p.val : ℝ)⁻¹ by
    have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    field_simp]
  rw [← Nat.cast_sub hj.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast p.prop.pos), ENNReal.ofReal_natCast]

private theorem finite_mass (B : Set Nat.Primes) (L : ℕ+) (j : ℕ)
    (x : ZMod L.val) (s : Finset (remaining B L)) (hj : ∀ p : remaining B L, j < p.val.val) :
    residueHaar ({z | residue L.val z = x} ∩
      ⋂ p ∈ s, residue p.val.val ⁻¹' allowed L j p.val) =
      (L.val : ℝ≥0∞)⁻¹ * ∏ p ∈ s, ENNReal.ofReal (1 - (j : ℝ) / p.val.val) := by
  classical
  -- The extra CRT coordinate records the starting class modulo L.
  let m : Option s → ℕ := fun i => i.elim L.val (fun p => p.val.val.val)
  let (i : Option s) : NeZero (m i) := by
    cases i with
    | none => exact ⟨L.ne_zero⟩
    | some p => exact ⟨p.val.val.prop.ne_zero⟩
  have hcop : Pairwise (fun a b => (m a).Coprime (m b)) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some p => exact (p.val.val.prop.coprime_iff_not_dvd.2 p.val.prop.2).symm
    | some p =>
      cases b with
      | none => exact p.val.val.prop.coprime_iff_not_dvd.2 p.val.prop.2
      | some r =>
        exact (Nat.coprime_primes p.val.val.prop r.val.val.prop).2
          (fun h => hab (congrArg some (Subtype.ext (Subtype.ext (Subtype.ext h)))))
  let D (i : Option s) : Set (ZMod (m i)) :=
    match i with
    | none => {x}
    | some p => allowed L j p.val.val
  let A (i : Option s) : Set ProfiniteInt := residue (m i) ⁻¹' D i
  have hA : (⋂ i, A i) = {z | residue L.val z = x} ∩
      ⋂ p ∈ s, residue p.val.val ⁻¹' allowed L j p.val := by
    ext z
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    constructor
    · intro h
      exact ⟨h none, fun p hp => h (some ⟨p, hp⟩)⟩
    · rintro ⟨h, hs⟩ (_ | p)
      · exact h
      · exact hs p.val p.prop
  rw [← hA, (ResidueHaar.coprimeResidues m hcop).1.meas_iInter
    (s := A) (fun i => MeasurableSpace.measurableSet_comap.mpr
      ⟨D i, (D i).toFinite.measurableSet, rfl⟩)]
  rw [Fintype.prod_option]
  change residueHaar {z | residue L.val z = x} *
    (∏ p : s, residueHaar (residue p.val.val.val ⁻¹' allowed L j p.val.val)) = _
  rw [haar_residue_mass]
  simp_rw [fun p : s => allowed_mass L j p.val.val p.val.prop.2 (hj p.val)]
  congr 1
  exact Finset.prod_coe_sort s (fun p => ENNReal.ofReal (1 - (j : ℝ) / p.val.val))

private theorem class_and_remaining_pos (B : Set Nat.Primes) (L : ℕ+) (j : ℕ)
    (x : ZMod L.val) (hB : Summable (fun p : B => 1 / (p.val.val : ℝ)))
    (hj : ∀ p : remaining B L, j < p.val.val) :
    0 < residueHaar ({z | residue L.val z = x} ∩
      ⋂ p : remaining B L, residue p.val.val ⁻¹' allowed L j p.val) := by
  classical
  let S := remaining B L
  let C := {z | residue L.val z = x}
  let A (p : S) := residue p.val.val ⁻¹' allowed L j p.val
  let F (s : Finset S) := C ∩ ⋂ p ∈ s, A p
  have hC : MeasurableSet C :=
    (measurableSet_singleton x).preimage (continuous_residue L.val).measurable
  have hA (p : S) : MeasurableSet (A p) :=
    (allowed L j p.val).toFinite.measurableSet.preimage (continuous_residue p.val.val).measurable
  have hF (s : Finset S) : MeasurableSet (F s) :=
    hC.inter (MeasurableSet.biInter s.countable_toSet fun p _ => hA p)
  have hmono : Antitone F := fun s t hst =>
    inter_subset_inter_right _ (biInter_subset_biInter_left hst)
  have hint : (⋂ s, F s) = C ∩ ⋂ p, A p := by
    ext z
    simp only [F, mem_iInter, mem_inter_iff]
    exact ⟨fun h => ⟨(h ∅).1, fun p => (h {p}).2 p (Finset.mem_singleton_self p)⟩,
      fun h _ => ⟨h.1, fun p _ => h.2 p⟩⟩
  -- Intersect the finite avoidance events and pass to the limit of their probabilities.
  have hlimit := tendsto_measure_iInter_atTop (μ := residueHaar)
    (fun s => (hF s).nullMeasurableSet) hmono ⟨∅, measure_ne_top _ _⟩
  rw [hint] at hlimit
  let a (p : S) : ℝ := (j : ℝ) / p.val.val
  have ha_nonneg (p : S) : 0 ≤ a p := by dsimp [a]; positivity
  have ha (p : S) : 0 < 1 - a p := by
    apply sub_pos.mpr
    exact (div_lt_one (by exact_mod_cast p.val.prop.pos)).2 (by exact_mod_cast hj p)
  let embed (p : S) : B := ⟨p.val, p.prop.1⟩
  have hembed : Function.Injective embed := fun _ _ h => Subtype.ext (congrArg (fun p : B => p.val) h)
  have hsum : Summable (fun p : S => ‖-a p‖) := by
    simp only [norm_neg, Real.norm_eq_abs, abs_of_nonneg (ha_nonneg _)]
    simpa only [a, div_eq_mul_inv, one_mul, Function.comp_apply, embed] using (hB.comp_injective hembed).mul_left (j : ℝ)
  have hprod : Multipliable (fun p : S => 1 + -a p) := multipliable_one_add_of_summable hsum
  have hp_ne := tprod_one_add_ne_zero_of_summable
    (fun p : S => (show 0 < 1 + -a p by simpa only [← sub_eq_add_neg] using ha p).ne') hsum
  have hp_pos : 0 < ∏' p : S, (1 + -a p) := lt_of_le_of_ne
    (tprod_nonneg fun p => by simpa only [← sub_eq_add_neg] using (ha p).le) hp_ne.symm
  have hreal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod.hasProd
  have hfactor : (L.val : ℝ≥0∞)⁻¹ < ∞ := by
    exact ENNReal.inv_lt_top.mpr (by exact_mod_cast L.pos)
  have hscaled := (ENNReal.continuous_const_mul hfactor.ne).continuousAt.tendsto.comp hreal
  rw [SummationFilter.unconditional_filter] at hscaled
  have hmeasure : residueHaar (C ∩ ⋂ p, A p) =
      (L.val : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∏' p : S, (1 + -a p)) := by
    apply tendsto_nhds_unique hlimit
    convert hscaled using 1
    funext s
    rw [Function.comp_apply, show residueHaar (F s) = _ from finite_mass B L j x s hj]
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_prod_of_nonneg (fun p _ =>
      show 0 ≤ 1 + -a p by simpa only [← sub_eq_add_neg] using (ha p).le)]
    simp only [← sub_eq_add_neg, a]
    rfl
  rw [hmeasure]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
    (ENNReal.ofReal_pos.mpr hp_pos).ne'

private theorem live_run_measurable (B : Set Nat.Primes) (L : ℕ+) (j : ℕ) :
    MeasurableSet (liveRun B L j) := by
  have he : liveRun B L j =
      ⋂ i : Fin j, translate ((i.val : ℤ) * (L.val : ℤ)) ⁻¹' radialLiveSet B := by
    ext z
    simp only [liveRun, LiveProgressionsSpec.liveRun, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (measurableRadialLiveSet B).preimage (translate_mp _).measurable

private theorem unit_class_mass_pos (B : Set Nat.Primes) (k : ℕ) (q : ℕ+)
    (j : ℕ) (hj : j ≤ k + 2) (x : ZMod (liveModulus B k q : ℕ))
    (hx : x ∈ liveResidues B k q) (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) :
    0 < residueHaar ({z | residue (liveModulus B k q : ℕ) z = x} ∩
      liveRun B (liveModulus B k q) j) := by
  convert class_and_remaining_pos B (liveModulus B k q) j x hB
    (fun p => hj.trans_lt (remaining_large p)) using 2
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage]
  exact and_congr_right fun hz => on_unit_class (hz.symm ▸ hx)

private def retainedAllowed (B : Set Nat.Primes) (L : ℕ+) (j : ℕ) :
    Set (RetainedIntegers (remaining B L)) :=
  {w | ∀ p : remaining B L,
    ((LocalUniformity.Compatible.residue p.val.val 1 (w p)).val : ZMod p.val.val) ∈
      allowed L j p.val}

private theorem retainedAllowed_measurable (B : Set Nat.Primes) (L : ℕ+) (j : ℕ) :
    MeasurableSet (retainedAllowed B L j) := by
  let R (p : remaining B L) (w : RetainedIntegers (remaining B L)) : ZMod p.val.val :=
    (LocalUniformity.Compatible.residue p.val.val 1 (w p)).val
  have he : retainedAllowed B L j = ⋂ p, R p ⁻¹' allowed L j p.val := by
    ext w
    simp only [retainedAllowed, mem_ofPred_eq, mem_iInter, mem_preimage, R]
  rw [he]
  refine MeasurableSet.iInter fun p => (allowed L j p.val).toFinite.measurableSet.preimage ?_
  exact (measurable_of_finite (fun r : ZMod (p.val.val ^ 1) => (r.val : ZMod p.val.val))).comp
    ((LocalUniformity.Compatible.Results.residue_continuous p.val.val 1).measurable.comp
      (measurable_pi_apply p))

private theorem retainedAllowed_ae_hit (B : Set Nat.Primes) (k : ℕ) (q : ℕ+)
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) :
    let L := liveModulus B k q
    ∀ᵐ z ∂residueHaar, ∃ n : ℕ, ∀ p : remaining B L,
      residue p.val.val (translate ((n : ℤ) * (L.val : ℤ)) z) ∈ allowed L (k + 1) p.val := by
  intro L
  let S := remaining B L
  let P (z : ProfiniteInt) : RetainedIntegers S := fun p => z p.val
  let μ := retainedHaar S
  have hP : MeasurePreserving P residueHaar μ := ResidueHaar.retainedProjection S
  let A := retainedAllowed B L (k + 1)
  have hA := retainedAllowed_measurable B L (k + 1)
  have hpre : P ⁻¹' A = ⋂ p : S, residue p.val.val ⁻¹' allowed L (k + 1) p.val := by
    ext z
    simp only [mem_iInter, mem_preimage, local_residue]
    rfl
  have hpos : 0 < μ A := by
    rw [← hP.measure_preimage hA.nullMeasurableSet, hpre]
    exact (class_and_remaining_pos B L (k + 1) (1 : ZMod L.val) hB
      (fun p => (Nat.le_succ _).trans_lt (remaining_large (B := B) (k := k) (q := q) p))).trans_le
      (measure_mono inter_subset_right)
  let T (w : RetainedIntegers S) := (L.val : RetainedIntegers S) + w
  have hT : Ergodic T μ := by
    convert ResidueHaar.retainedTranslationErgodic S (L.val : ℤ)
      (fun p h => p.prop.2 (by exact_mod_cast h)) using 2
    rw [Int.cast_natCast]
  let U := ⋃ n : ℕ, (T^[n]) ⁻¹' A
  have hU : MeasurableSet U := MeasurableSet.iUnion fun n =>
    hA.preimage (hT.measurable.iterate n)
  have hsub : T ⁻¹' U ⊆ U := by
    intro w hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨n + 1, by simpa only [mem_preimage, Function.iterate_succ_apply] using hn⟩
  let : IsProbabilityMeasure μ := by
    rw [← hP.map_eq, Measure.isProbabilityMeasure_map_iff hP.measurable.aemeasurable]
    infer_instance
  have hfull : U =ᵐ[μ] univ := by
    rcases hT.ae_empty_or_univ_of_preimage_ae_le hU.nullMeasurableSet
      (Eventually.of_forall hsub) with hzero | hfull
    · have hAU : A ⊆ U := fun w hw => mem_iUnion.mpr ⟨0, hw⟩
      exact (hpos.not_ge ((measure_mono hAU).trans (ae_eq_empty.mp hzero).le)).elim
    · exact hfull
  have hiter (n : ℕ) (z : ProfiniteInt) :
      (T^[n]) (P z) = P (translate ((n : ℤ) * (L.val : ℤ)) z) := by
    induction n with
    | zero => simp [ResidueSpec.translate, ResidueSpec.diagonal]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext p
      change (L.val : OrdinaryV89.PrimeIntegers p.val) +
        (z p.val + (((n : ℤ) * (L.val : ℤ) : ℤ) : OrdinaryV89.PrimeIntegers p.val)) =
        z p.val + ((((n + 1 : ℕ) : ℤ) * (L.val : ℤ) : ℤ) : OrdinaryV89.PrimeIntegers p.val)
      push_cast
      ring
  have hae : ∀ᵐ w ∂μ, w ∈ U := hfull.mono fun w hw => hw.mpr (mem_univ w)
  filter_upwards [hP.quasiMeasurePreserving.ae hae] with z hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  refine ⟨n, ?_⟩
  change (T^[n]) (P z) ∈ A at hn
  rw [hiter] at hn
  exact mem_iInter.mp (hpre ▸ (show _ ∈ P ⁻¹' A from hn))

end LiveProgressions

open LiveProgressions in
theorem liveProgressionConditionalPos : liveProgressionConditionalPosStatement := by
  intro B k q hB h x hx
  let L := liveModulus B k q
  let C := {z | residue L.val z = x}
  let A := liveRun B L (k + 2)
  change 0 < residueHaar (translate h ⁻¹' (C ∩ A)) / residueHaar (translate h ⁻¹' C)
  have hC : MeasurableSet C :=
    (measurableSet_singleton x).preimage (OrdinaryV89.ProfiniteInt.continuous_residue L.val).measurable
  rw [(translate_mp h).measure_preimage (hC.inter (live_run_measurable B L _)).nullMeasurableSet,
      (translate_mp h).measure_preimage hC.nullMeasurableSet]
  exact ENNReal.div_pos_iff.mpr ⟨(unit_class_mass_pos B k q _ le_rfl x hx hB).ne',
    measure_ne_top _ _⟩

open LiveProgressions in
theorem existsLiveProgression : existsLiveProgressionStatement := by
  intro B k q hB
  let L := liveModulus B k q
  have h (a : ℤ) : ∀ᵐ z ∂residueHaar, ∃ n : ℕ, ∀ p : remaining B L,
      residue p.val.val (translate ((n : ℤ) * (L.val : ℤ)) (translate a z)) ∈
        allowed L (k + 1) p.val :=
    (translate_mp a).quasiMeasurePreserving.ae (retainedAllowed_ae_hit B k q hB)
  -- Choose the initial translation after taking the full-measure intersection over all starts.
  filter_upwards [ae_all_iff.mpr h] with z hz x hx
  let a : ℤ := ((x - residue L.val z).val : ℤ)
  have ha : residue L.val (translate a z) = x := by
    rw [residue_translate]
    simp [a]
  obtain ⟨n, hn⟩ := hz a
  let b : ℤ := (n : ℤ) * (L.val : ℤ)
  have hab : translate b (translate a z) = translate (a + b) z := by
    change (z + (a : ProfiniteInt)) + (b : ProfiniteInt) = z + ((a + b : ℤ) : ProfiniteInt)
    rw [Int.cast_add, add_assoc]
  have hres : residue L.val (translate (a + b) z) = x := by
    rw [← hab, residue_translate, ha]
    simp [b]
  refine ⟨a + b, hres, (on_unit_class (hres.symm ▸ hx)).2 ?_⟩
  intro p
  change residue p.val.val (translate (a + b) z) ∈ allowed L (k + 1) p.val
  rw [← hab]
  exact hn p

end ComplexShiftLimits
