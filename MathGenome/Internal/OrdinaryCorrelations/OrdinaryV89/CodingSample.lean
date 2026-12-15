import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSample
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCoupling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTruncation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set Function MeasurableSpace
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingSample

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingDescentSpec
open CodingRowsSpec CodingInvariantSpec CodingSampleSpec
open CodingCoupling.Specs (DistinctResidues errorBound valuationLaw isHit)
open ApDisintegration.Specs (Disintegrates UniformDomain uniform)

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

private theorem background_eq (P : PrefixModel Ω) (N s : ℕ+) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    background P N s = P.toPrefixData.lowPrimeInformation (N.val : ℝ) ⊔
      MeasurableSpace.comap (stepPhase P.toPrefixData s.val) inferInstance := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  unfold background CodingTransportSpec.withObservation
  congr 1
  let e : ZMod s.val → Fin s.val := fun t => ⟨t.val, ZMod.val_lt t⟩
  have he : (fun x => phase s.val (P.z x)) = e ∘ stepPhase P.toPrefixData s.val := rfl
  have hleft (t : ZMod s.val) : ((e t).val : ZMod s.val) = t := ZMod.natCast_zmod_val t
  apply le_antisymm
  · rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable e).comap_le
  · have he' : stepPhase P.toPrefixData s.val =
        (fun j : Fin s.val => (j.val : ZMod s.val)) ∘ (fun x => phase s.val (P.z x)) :=
      funext fun x => (hleft _).symm
    rw [he', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le

private theorem eligible_above {s : ℕ+} {F : Finset Nat.Primes} (hF : Eligible N s F) :
    ∀ q ∈ F, (N.val : ℝ) < q.val ∧ q.val.Coprime s.val := by
  intro q hq
  obtain ⟨h, hcop⟩ := hF q hq
  refine ⟨?_, hcop⟩
  have hN : N.val ≤ (2 * N.val)^3 := by
    have hm : 2 * N.val ≤ (2 * N.val)^3 := by
      calc
        2 * N.val = (2 * N.val)^1 := by simp
        _ ≤ (2 * N.val)^3 := Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 2) N.property) (by decide)
    omega
  exact_mod_cast hN.trans_lt h

theorem phases : phaseStatement := by
  intro Ω mΩ P N D p s F hF
  letI : NeZero s.val := ⟨s.property.ne'⟩
  rw [background_eq]
  exact CodingInvariant.coprimePhases P.toPrefixData (scaleCutoff p D.T)
    N.val s.val F (eligible_above hF)

private theorem offsets_distinct {s : ℕ+} {F : Finset Nat.Primes} (hF : Eligible N s F)
    (x : Ω) (q : F) :
    DistinctResidues q.val (fun i : Fin N.val => (offset P s i x : ℤ)) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  have hs : (s.val : ZMod q.val.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact q.val.property.coprime_iff_not_dvd.mp (eligible_above hF _ q.property).2
  have hN : N.val ≤ q.val.val := by
    have h := (eligible_above hF _ q.property).1
    exact_mod_cast h.le
  simpa only [offset, Nat.cast_add, Nat.cast_mul] using
    (CodingCoupling.affineDistinct q.val N.val (phase s.val (P.z x)).val s.val hN
      (by simpa using hs))

private theorem offset_measurable (P : PrefixModel Ω) (s : ℕ+) (i : Fin N.val) :
    Measurable[background P N s] (offset P s i) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  change Measurable[background P N s]
    ((fun j : Fin s.val => j.val + s.val * i.val) ∘ (fun x => phase s.val (P.z x)))
  apply (measurable_of_countable _).comp
  exact Measurable.of_comap_le le_sup_right

open private extendCoords measurable_extendCoords from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds

private theorem blockWeight_congr (D : Block P N) {z z' : ProfiniteInt}
    (he : ∀ q ∈ D.primes, z q = z' q) :
    blockWeight D z = blockWeight D z' := by
  classical
  unfold blockWeight CodingWeightSpec.weight
  apply Finset.sum_congr rfl
  intro a ha
  have hlocal : ProfiniteInt.localResidues a.val z = ProfiniteInt.localResidues a.val z' := by
    funext j
    change LocalUniformity.Compatible.residue (ProfiniteInt.primeIndex j).val _
      (z (ProfiniteInt.primeIndex j)) = LocalUniformity.Compatible.residue _ _
        (z' (ProfiniteInt.primeIndex j))
    rw [he _ (D.uses_primes a ha _ (Nat.dvd_of_mem_primeFactors j.property))]
  have hdiv : ProfiniteInt.Divides a.val z ↔ ProfiniteInt.Divides a.val z' := by
    change (ProfiniteInt.crt a.val).symm (ProfiniteInt.localResidues a.val z) = 0 ↔ _
    rw [hlocal]
    rfl
  rw [if_congr hdiv rfl rfl]
  split_ifs with hz
  · congr 1
    apply D.w₀.dependsOn
    intro q hq
    have hmul (v : ProfiniteInt) (hv : ProfiniteInt.Divides a.val v) :
        (a.val : PrimeIntegers q) * CodingWeightSpec.quotient a v q = v q := by
      exact congrFun (CodingWeight.mul_quotient a v hv) q
    have hq' := (hmul z (hdiv.mpr hz)).trans ((he q hq).trans (hmul z' hz).symm)
    have hcan : CodingWeightSpec.quotient a z q = CodingWeightSpec.quotient a z' q :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr a.ne_zero) hq'
    exact congrArg (LocalUniformity.Compatible.valuation q.val) hcan
  · rfl

private theorem envelope_measurable (D : Block P N) (p s : ℕ+) (i : Fin N.val) :
    Measurable[background P N s] (envelope D p s i) := by
  let u : Ω → ProfiniteInt := fun x => P.z x + (offset P s i x : ProfiniteInt)
  let r (x : Ω) (q : D.primes) := u x q.val
  have hr : Measurable[background P N s] r := by
    refine @Measurable.of_eval Ω D.primes _ (background P N s) _ r ?_
    intro q
    let j : {q : Nat.Primes // (q.val : ℝ) ≤ N.val} :=
      ⟨q.val, by exact_mod_cast D.primes_le q.val q.property⟩
    have hcoord : Measurable[background P N s] (fun x => P.z x q.val) := by
      apply Measurable.of_comap_le
      exact (le_iSup (fun j : {q : Nat.Primes // (q.val : ℝ) ≤ N.val} =>
        MeasurableSpace.comap (fun x => P.z x j.val) inferInstance) j).trans
          (le_sup_right.trans le_sup_left)
    exact hcoord.add ((measurable_of_countable (fun n : ℕ => (n : PrimeIntegers q.val))).comp
      (offset_measurable P s i))
  have hu : Measurable[background P N s] (fun x => blockWeight D (u x)) := by
    have h := ((CodingWeight.measurable_weight D.law D.w₀).comp
      (measurable_extendCoords D.primes)).comp hr
    convert h using 1
    funext x
    exact blockWeight_congr D (fun q hq => by simp [extendCoords, hq, r])
  exact hu.ite ((offset_measurable P s i) ((measurableSet_Iio (a := N.val * p.val)))) measurable_const

private theorem envelope_bounds (D : Block P N) (p s : ℕ+) (i : Fin N.val) (x : Ω) :
    0 ≤ envelope D p s i x ∧ envelope D p s i x ≤ D.M := by
  unfold envelope
  split
  · exact ⟨CodingCode.weight_nonneg D _, D.weight_le _⟩
  · exact ⟨le_rfl, zero_le_one.trans D.M_ge_one⟩

open private background_le_completion from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent

private theorem product_disintegration {A B Z : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Z] (μ : Measure A) [IsProbabilityMeasure μ]
    (b : A → B) (z : A → Z) (hb : Measurable b) (hz : Measurable z)
    (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (h : ∀ E : Set B, MeasurableSet E → ∀ H : Set Z, MeasurableSet H →
      μ (b ⁻¹' E ∩ z ⁻¹' H) = μ (b ⁻¹' E) * ρ H) :
    Disintegrates μ b z (Kernel.const B ρ) := by
  unfold Disintegrates
  rw [Measure.compProd_const]
  apply Measure.ext_prod
  intro E H hE hH
  rw [Measure.prod_prod, Measure.map_apply hb hE, Measure.map_apply (hb.prodMk hz) (hE.prod hH)]
  exact (h E hE H hH).symm

private theorem coordinates_disintegrate {X : Type*} [mX : MeasurableSpace X]
    (D : Block P N) (p s : ℕ+) (F : Finset Nat.Primes) (hF : Eligible N s F)
    (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω)
    (hy : @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y ν (sampleMeasure D p)) :
    @Disintegrates X Ω ((q : F) → PrimeIntegers q.val) mX (background P N s) _ ν y
      (fun x q => P.z (y x) q.val)
      (@Kernel.const Ω _ (background P N s) _
        (Measure.pi fun q : F => LocalUniformity.Compatible.haar q.val.val)) := by
  let t := scaleCutoff p D.T
  let μ := P.M t
  let H := Measure.pi fun q : F => LocalUniformity.Compatible.haar q.val.val
  let g (x : Ω) (q : F) := P.z x q.val
  letI : NeZero s.val := ⟨s.property.ne'⟩
  let (q : F) : IsProbabilityMeasure (LocalUniformity.Compatible.haar q.val.val) :=
    ApPadic.haarProbability q.val.val
  have hG := background_le_completion P N s t
  rcases hy with ⟨hym, hymap⟩
  have hyG : Measurable[mX, background P N s] y := hym.mono le_rfl hG
  have hg : Measurable[mΩ] g := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp P.measurable_z
  have hgC : @Measurable Ω _ (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) _ g :=
    hg.mono (fun _ h => h.nullMeasurableSet) le_rfl
  have hcond : ConstantConditionalLaw μ (background P N s) g H := by
    rw [background_eq]
    have hh := CodingInvariant.coprimeCoordinates P.toPrefixData t N.val s.val F (eligible_above hF)
    letI : Fintype (↑F : Set Nat.Primes) := inferInstanceAs (Fintype F)
    rw [ApResidueLawsSpec.retainedHaar, Measure.infinitePi_eq_pi] at hh
    convert! hh using 1
  apply @product_disintegration X Ω _ mX (background P N s) _ ν _ y (g ∘ y) hyG (hgC.comp hym) H _
  intro E hE B hB
  have h₁ : @MeasurableSet Ω (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) E := hG E hE
  have h₂ : @MeasurableSet Ω (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ)))
      (E ∩ g ⁻¹' B) := h₁.inter (hgC hB)
  have hmeasure (A : Set Ω)
      (hA : @MeasurableSet Ω (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) A) :
      ν (y ⁻¹' A) = μ A := by
    rw [← Measure.map_apply hym hA, hymap]
    exact Measure.completion_apply μ A
  change ν (y ⁻¹' (E ∩ g ⁻¹' B)) = _
  rw [hmeasure _ h₂, hmeasure _ h₁]
  have htest := congrArg (fun ρ : Measure ((q : F) → PrimeIntegers q.val) => ρ B) (hcond E hE)
  simpa only [Measure.map_apply hg hB, Measure.restrict_apply (hg hB), Measure.smul_apply,
    smul_eq_mul, inter_comm] using htest


private theorem rowHitCoupling {X : Type*} [mX : MeasurableSpace X]
    (D : Block P N) (p s : ℕ+) (F : Finset Nat.Primes) (hF : Eligible N s F)
    (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω)
    (hy : @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y ν (sampleMeasure D p)) :
    let ν' := ν.prod (Measure.pi fun _ : F => uniform)
    ∃ I : X × (F → UniformDomain) → (F → Fin N.val → Bool),
      Measurable I ∧
      @Disintegrates _ Ω _ _ (background P N s) _ ν' (y ∘ Prod.fst) I
        (@Kernel.const Ω _ (background P N s) _
          (Measure.pi fun q : F => Measure.pi fun _ : Fin N.val => (valuationLaw q.val).map isHit)) ∧
      ν' {w | ∃ (q : F) (i : Fin N.val), I w q i ≠ hits P s F i (y w.1) q} ≤
        ∑ q : F, errorBound N.val q.val := by
  dsimp only
  let a (x : Ω) (i : Fin N.val) := (offset P s i x : ℤ)
  have ha : Measurable[background P N s] a :=
    @Measurable.of_eval Ω (Fin N.val) _ (background P N s) _ a fun i =>
      (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp (offset_measurable P s i)
  have hyG : Measurable[mX, background P N s] y := by
    obtain ⟨hm, _⟩ := hy
    exact hm.mono le_rfl (background_le_completion P N s (scaleCutoff p D.T))
  have hz : Measurable (fun x (q : F) => P.z (y x) q.val) := by
    obtain ⟨hm, _⟩ := hy
    exact Measurable.of_eval fun q =>
      (((measurable_pi_apply q.val).comp P.measurable_z).mono
        (fun _ h => h.nullMeasurableSet) le_rfl).comp hm
  obtain ⟨I, hI, _, hdis, hbad⟩ :=
    @CodingCoupling.conditionalHitSampling X Ω mX (background P N s)
      ν _ y F N.val (fun x q => P.z (y x) q.val) a hyG hz ha
      (coordinates_disintegrate D p s F hF ν y hy)
      (ae_of_all _ fun x q => offsets_distinct (P := P) hF x q)
  refine ⟨I, hI, hdis, ?_⟩
  have hb := hbad univ MeasurableSet.univ
  have hmap : (@Measure.map X Ω mX (background P N s) y ν) univ = 1 :=
    Measure.map_apply hyG MeasurableSet.univ |>.trans (by simp)
  rw [hmap, one_mul] at hb
  refine (measure_mono ?_).trans hb
  intro w hw
  obtain ⟨q, i, hi⟩ := hw
  refine ⟨mem_univ _, q, i, ?_⟩
  have hh : hits P s F i (y w.1) q =
      isHit (CodingCoupling.Specs.rowValuations q.val (a (y w.1)) (P.z (y w.1) q.val) i) := by
    letI : NeZero q.val.val := ⟨q.val.property.ne_zero⟩
    apply Bool.eq_iff_iff.mpr
    have he := CodingCoupling.hit_iff_divides q.val
      (P.z (y w.1) + (offset P s i (y w.1) : ProfiniteInt))
    simpa [hits, a, CodingCoupling.Specs.rowValuations] using
      (show (hits P s F i (y w.1) q = true) ↔
        isHit (LocalUniformity.Compatible.valuation q.val.val
          ((P.z (y w.1) + (offset P s i (y w.1) : ProfiniteInt)) q.val)) = true by
          simpa [hits] using he.symm)
  exact fun he => hi (he.trans hh.symm)

/-- An explicit tail estimate for the sum of the individual prime coupling errors. -/
private theorem couplingError_le (N s : ℕ+) (F : Finset Nat.Primes) (hF : Eligible N s F) :
    (∑ q : F, errorBound N.val q.val) ≤ (N.val : ℝ≥0∞)⁻¹ := by
  classical
  let B := (2 * N.val)^3
  let L := max B (F.sup (fun q : Nat.Primes => q.val))
  let t (n : ℕ) : ℝ := (n : ℝ)⁻¹
  let g (n : ℕ) : ℝ := (N.val : ℝ)^2 * (t n - t (n+1))
  have hB : 0 < B := by dsimp [B]; positivity
  have ht (n : ℕ) (hn : 0 < n) : 0 ≤ g n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold g t
    apply mul_nonneg (sq_nonneg _)
    apply sub_nonneg.mpr
    apply inv_anti₀ hn'
    push_cast
    linarith
  have hfinite (q : F) : errorBound N.val q.val ≠ ∞ := by
    unfold errorBound
    have hq : (q.val.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast q.val.property.ne_zero
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hq))
  apply (ENNReal.toReal_le_toReal
    (ENNReal.sum_ne_top.mpr fun q _ => hfinite q)
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast N.ne_zero))).mp
  rw [ENNReal.toReal_sum (fun q _ => hfinite q), ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcomp : (∑ q : F, (errorBound N.val q.val).toReal) ≤
      ∑ n ∈ Finset.Ico B L, g n := by
    apply Finset.sum_le_sum_of_injOn (fun q : F => q.val.val - 1)
    · intro q _ r _ hqr
      change q.val.val - 1 = r.val.val - 1 at hqr
      have hq := q.val.property.pos
      have hr := r.val.property.pos
      exact Subtype.ext (Nat.Primes.coe_nat_injective (by omega))
    · intro n hn
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hn
      have hq := (hF q.val q.property).1
      have hqL : q.val.val ≤ L := (Finset.le_sup (f := (fun q : Nat.Primes => q.val)) q.property).trans (le_max_right ..)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro q _
      have hq := q.val.property.two_le
      have hn : 0 < q.val.val - 1 := by omega
      have hp : (0 : ℝ) < q.val.val := by exact_mod_cast q.val.property.pos
      have hm : (0 : ℝ) < (q.val.val - 1 : ℕ) := by exact_mod_cast hn
      have he : q.val.val - 1 + 1 = q.val.val := by omega
      simp only [errorBound, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, g, t, he]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hcast : ((q.val.val - 1 : ℕ) : ℝ) = q.val.val - 1 :=
        by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ q.val.val by omega))
      rw [hcast] at hm ⊢
      field_simp
      nlinarith
    · intro n hn _
      exact ht n (hB.trans_le (Finset.mem_Ico.mp hn).1)
  refine hcomp.trans ?_
  have htel : (∑ n ∈ Finset.Ico B L, g n) = (N.val : ℝ)^2 * (t B - t L) := by
    simp only [g, ← Finset.mul_sum]
    rw [Finset.sum_Ico_eq_sub _ (le_max_left B (F.sup (fun q : Nat.Primes => q.val))),
      Finset.sum_range_sub', Finset.sum_range_sub']
    ring
  rw [htel]
  have hn : (0 : ℝ) < N.val := by exact_mod_cast N.property
  have hL : 0 ≤ t L := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    _ ≤ (N.val : ℝ)^2 * t B :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hL) (sq_nonneg _)
    _ ≤ _ := by
      simp only [t, B, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      nlinarith


/-- The padded row indexing in the sampling statement gives the original
sum over the progression inside the interval. -/
theorem sum_offsets {A : Type*} [AddCommMonoid A]
    (P : PrefixModel Ω) (N p s : ℕ+) (hps : p.val ≤ s.val)
    (x : Ω) (g : Fin (N.val * p.val) → A) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    (∑ i : Fin N.val, if h : offset P s i x < N.val * p.val then
      g ⟨offset P s i x, h⟩ else 0) =
      ∑ j ∈ rowIndices (N.val * p.val) s.val (P.z x), g j := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  let act := Finset.univ.filter (fun i : Fin N.val => offset P s i x < N.val * p.val)
  have hA (i : Fin N.val) : i ∈ act ↔ offset P s i x < N.val * p.val := by simp [act]
  let j (i : Fin N.val) (hi : i ∈ act) : Fin (N.val * p.val) := ⟨_, (hA i).mp hi⟩
  change (∑ i : Fin N.val, if h : offset P s i x < N.val * p.val then
    g ⟨offset P s i x, h⟩ else 0) = _
  rw [show (∑ i : Fin N.val, if h : offset P s i x < N.val * p.val then
    g ⟨offset P s i x, h⟩ else 0) = ∑ i ∈ act, if h : offset P s i x < N.val * p.val then
    g ⟨offset P s i x, h⟩ else 0 by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : offset P s i x < N.val * p.val <;> simp [hi]]
  apply Finset.sum_bij j
  · intro i hi
    change j i hi ∈ CodingRows.rowIndices _ _ _
    rw [CodingRows.rowIndicesAtPhase]
    simp only [j, phaseIndices, Finset.mem_filter, Finset.mem_univ, true_and, offset,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (phase s.val (P.z x)).isLt]
  · intro i hi i' hi' h
    have he : offset P s i x = offset P s i' x := congrArg Fin.val h
    dsimp [offset] at he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left s.property (Nat.add_left_cancel he))
  · intro k hk
    change k ∈ CodingRows.rowIndices _ _ _ at hk
    rw [CodingRows.rowIndicesAtPhase] at hk
    have he : k.val % s.val = (phase s.val (P.z x)).val := by
      simpa [phaseIndices] using hk
    have hi : k.val / s.val < N.val :=
      (Nat.div_lt_iff_lt_mul s.property).mpr
        (k.isLt.trans_le (Nat.mul_le_mul_left N.val hps))
    let i : Fin N.val := ⟨k.val / s.val, hi⟩
    have hoff : offset P s i x = k.val := by
      change (phase s.val (P.z x)).val + s.val * (k.val / s.val) = k.val
      rw [← he, Nat.mod_add_div]
    exact ⟨i, (hA i).mpr (by simpa only [hoff] using k.isLt), Fin.ext hoff⟩
  · intro i hi
    simp [j, (hA i).mp hi]

open private rowSum_aestronglyMeasurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError

private theorem envelope_energy (D : Block P N) (p s : ℕ+)
    (hps : p.val ≤ s.val) (hpr : ∀ q ∈ D.primes, ¬q.val ∣ s.val) :
    (∫ x, ∑ i : Fin N.val, (envelope D p s i x)^2 ∂P.M (scaleCutoff p D.T)) ≤
      (N.val : ℝ) * D.M := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  let μ := P.M (scaleCutoff p D.T)
  haveI : IsProbabilityMeasure μ := P.probability _
  let F (x : Ω) (j : Fin (N.val * p.val)) :=
    blockWeight D (P.z x + (j.val : ProfiniteInt)) ^ 2
  have hb (x : Ω) :
      (∑ i : Fin N.val, (envelope D p s i x)^2) ≤
      ∑ j ∈ rowIndices (N.val * p.val) s.val (P.z x), F x j := by
    apply le_of_eq
    rw [← sum_offsets P N p s hps x (F x)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : offset P s i x < N.val * p.val <;> simp [F, envelope, hi]
  have hG := background_le_completion P N s (scaleCutoff p D.T)
  have hInt (i : Fin N.val) : Integrable (fun x => (envelope D p s i x)^2) μ := by
    have hmeas : @Measurable Ω ℝ
        (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) _ (envelope D p s i) :=
      (envelope_measurable D p s i).mono hG le_rfl
    have hnull : NullMeasurable (envelope D p s i) μ := hmeas
    refine Integrable.of_bound (hnull.aemeasurable.pow_const 2).aestronglyMeasurable
      (D.M ^ 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (envelope_bounds D p s i x).1 (envelope_bounds D p s i x).2 _
  have hRow : Integrable (fun x => ∑ j ∈ rowIndices (N.val * p.val) s.val (P.z x), F x j) μ := by
    have hf (j : Fin (N.val * p.val)) : Measurable (fun x => F x j) :=
      ((CodingWeight.measurable_weight D.law D.w₀).comp (P.measurable_z.add_const _)).pow_const 2
    refine Integrable.of_bound (rowSum_aestronglyMeasurable s F (fun j => (hf j).aemeasurable))
      ((N.val * p.val : ℕ) * D.M^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ ∑ j : Fin (N.val * p.val), F x j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ _ : Fin (N.val * p.val), D.M^2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (CodingCode.weight_nonneg D _) (D.weight_le _) _
      _ = _ := by simp
  exact (integral_mono (integrable_finsetSum _ (fun i _ => hInt i)) hRow hb).trans
    (CodingRowError.secondMoment D p s hps hpr)

/-- Transport the conditional entropy through a measure-preserving projection,
including projection from a coupling to either marginal. -/
private theorem entropy_shared {X Y V : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    {ν : Measure X} [IsProbabilityMeasure ν] {μ : Measure Y} [IsProbabilityMeasure μ]
    {y z : X → Y} (hy : MeasurePreserving y ν μ) (hz : MeasurePreserving z ν μ)
    {G : MeasurableSpace Y} (hG : G ≤ mY)
    (hshare : ∀ S : Set Y, MeasurableSet[G] S → (y ⁻¹' S) =ᵐ[ν] (z ⁻¹' S))
    (C : Y → V) (hC : Measurable[mY] C) :
    ApEntropyDefsSpec.conditionalEntropyReal ν (G.comap y) (C ∘ z) =
      @ApEntropyDefsSpec.conditionalEntropyReal V Y mY μ G C := by
  letI : MeasurableSpace Y := mY
  open ApEntropyDefsSpec in
  have hLaw (v : V) : (fun x => conditionalLaw μ G C (y x) v) =ᵐ[ν]
      (fun x => conditionalLaw ν (G.comap y) (C ∘ z) x v) := by
    have hcom : G.comap y ≤ mX := (MeasurableSpace.comap_mono hG).trans hy.measurable.comap_le
    let g : Y → ℝ≥0∞ := Set.indicator (C ⁻¹' {v}) (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator (hC (measurableSet_singleton _))
    have h₁ : Measurable[G] (μ⁻[g|G]) := measurable_condLExp G μ g
    have h₂ : Measurable[G.comap y] ((μ⁻[g|G]) ∘ y) :=
      h₁.comp (Measurable.of_comap_le le_rfl)
    have he :=
      ae_eq_condLExp hcom ν (g ∘ z) h₂ (by
        rintro _ ⟨S, hS, rfl⟩
        have hmS := hG S hS
        have hν : Measure.map y (ν.restrict (y ⁻¹' S)) = μ.restrict S := by
          rw [← Measure.restrict_map hy.measurable hmS, hy.map_eq]
        have hν' : Measure.map z (ν.restrict (z ⁻¹' S)) = μ.restrict S := by
          rw [← Measure.restrict_map hz.measurable hmS, hz.map_eq]
        change (∫⁻ x in y ⁻¹' S, (μ⁻[g|G]) (y x) ∂ν) = ∫⁻ x in y ⁻¹' S, g (z x) ∂ν
        calc
          _ = ∫⁻ x in S, (μ⁻[g|G]) x ∂μ := by
            rw [← lintegral_map (h₁.mono hG le_rfl) hy.measurable, hν]
          _ = ∫⁻ x in S, g x ∂μ := setLIntegral_condLExp hG μ g hS
          _ = ∫⁻ x in z ⁻¹' S, g (z x) ∂ν := by
            rw [← lintegral_map hg hz.measurable, hν']
          _ = _ := by rw [Measure.restrict_congr_set (hshare S hS)])
    exact he.fun_comp ENNReal.toReal
  classical
  unfold ApEntropyDefsSpec.conditionalEntropyReal ApEntropyDefsSpec.conditionalEntropy
  congr 1
  let e (x : Y) := ApEntropyDefsSpec.entropy (ApEntropyDefsSpec.conditionalLaw μ G C x)
  have he : Measurable e := Measurable.tsum fun v => ENNReal.measurable_ofReal.comp
    (Real.continuous_negMulLog.measurable.comp
      ((OrdinaryV89.conditionalLaw_measurable μ G C v).mono hG le_rfl))
  calc
    _ = ∫⁻ x, e (y x) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr hLaw] with x hx
      exact congrArg ApEntropyDefsSpec.entropy (funext fun v => (hx v).symm)
    _ = ∫⁻ x, e x ∂μ := by
      rw [← lintegral_map he hy.measurable, hy.map_eq]


private theorem entropy_pullback {X Y V : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    {ν : Measure X} [IsProbabilityMeasure ν] {μ : Measure Y} [IsProbabilityMeasure μ]
    {y : X → Y} (hy : MeasurePreserving y ν μ) {G : MeasurableSpace Y} (hG : G ≤ mY)
    (C : Y → V) (hC : Measurable[mY] C) :
    ApEntropyDefsSpec.conditionalEntropyReal ν (G.comap y) (C ∘ y) =
      @ApEntropyDefsSpec.conditionalEntropyReal V Y mY μ G C := by
  letI : MeasurableSpace Y := mY
  exact entropy_shared hy hy hG (fun _ _ => Filter.EventuallyEq.rfl) C hC


private theorem hitLaw_probability (F : Finset Nat.Primes) :
    IsProbabilityMeasure (hitLaw F) := by
  let (q : F) : IsProbabilityMeasure (LocalUniformity.Compatible.haar q.val.val) :=
    ApPadic.haarProbability q.val.val
  let (q : F) : IsProbabilityMeasure (valuationLaw q.val) :=
    by unfold valuationLaw; infer_instance
  let (q : F) : IsProbabilityMeasure ((valuationLaw q.val).map isHit) :=
    by first | infer_instance | (unfold valuationLaw; infer_instance)
  unfold hitLaw
  infer_instance

/-- Every pattern at one position has positive probability. In particular,
almost-everywhere nonnegativity under the single-position law is pointwise. -/
theorem hitLaw_singleton_pos (F : Finset Nat.Primes) (b : F → Bool) :
    0 < hitLaw F {b} := by
  let (q : F) : IsProbabilityMeasure (LocalUniformity.Compatible.haar q.val.val) :=
    ApPadic.haarProbability q.val.val
  let (q : F) : IsProbabilityMeasure (valuationLaw q.val) := by unfold valuationLaw; infer_instance
  let (q : F) : IsProbabilityMeasure ((valuationLaw q.val).map isHit) := inferInstance
  unfold hitLaw
  rw [Measure.pi_singleton]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  apply ne_of_gt
  by_cases hq : b q = true
  · rw [hq, CodingCoupling.hitProbability]
    exact ENNReal.inv_pos.mpr (by simp)
  · have he : ({b q} : Set Bool) = {true}ᶜ := by
      ext a
      cases a <;> cases h : b q <;> simp_all
    rw [he, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_univ, CodingCoupling.hitProbability]
    exact tsub_pos_of_lt (ENNReal.inv_lt_one.mpr (by exact_mod_cast q.val.property.one_lt))

private theorem integral_finite {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (ρ : Measure J) [IsFiniteMeasure ρ] (g : J → ℝ) :
    Integrable g ρ := by
  classical
  refine Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable
    (∑ j : J, ‖g j‖) (ae_of_all _ fun j =>
      Finset.single_le_sum (f := fun j => ‖g j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))

private theorem transpose_hitLaw (F : Finset Nat.Primes) (n : ℕ) :
    MeasurePreserving (fun a : F → Fin n → Bool => fun i q => a q i)
      (Measure.pi fun q : F => Measure.pi fun _ : Fin n => (valuationLaw q.val).map isHit)
      (Measure.pi fun _ : Fin n => hitLaw F) := by
  classical
  let σ (q : F) := (valuationLaw q.val).map isHit
  let (q : F) : IsProbabilityMeasure (LocalUniformity.Compatible.haar q.val.val) :=
    ApPadic.haarProbability q.val.val
  let (q : F) : IsProbabilityMeasure (valuationLaw q.val) :=
    by first | infer_instance | (unfold valuationLaw; infer_instance)
  let (q : F) : IsProbabilityMeasure (σ q) :=
    by first | infer_instance | (unfold valuationLaw; infer_instance)
  let τ (a : F → Fin n → Bool) (i : Fin n) (q : F) := a q i
  have hτ : Measurable τ := measurable_of_countable _
  refine ⟨hτ, ?_⟩
  change (Measure.pi fun q : F => Measure.pi fun _ : Fin n => σ q).map τ =
    Measure.pi fun _ : Fin n => Measure.pi σ
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply hτ (measurableSet_singleton _)]
  have he : τ ⁻¹' {a} = {fun q i => a i q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, τ]
    exact ⟨fun h => funext fun q => funext fun i => congrFun (congrFun h i) q,
      fun h => funext fun i => funext fun q => congrFun (congrFun h q) i⟩
  rw [he]
  simp only [Measure.pi_singleton]
  exact Finset.prod_comm

private theorem map_joint {X B J K : Type*} [MeasurableSpace X] [MeasurableSpace B]
    [MeasurableSpace J] [MeasurableSpace K] (μ : Measure X) [IsProbabilityMeasure μ]
    (b : X → B) (j : X → J) (g : B × J → K) (hb : Measurable b) (hj : Measurable j)
    (hg : Measurable g) (ρ : Measure J) [IsProbabilityMeasure ρ]
    (hd : Disintegrates μ b j (Kernel.const B ρ)) :
    μ.map (fun x => (b x, g (b x, j x))) =
      ((μ.map b).prod ρ).map (fun t => (t.1, g t)) := by
  unfold Disintegrates at hd
  rw [Measure.compProd_const] at hd
  rw [hd, Measure.map_map (measurable_fst.prodMk hg) (hb.prodMk hj)]
  rfl

private def backgroundKernel {B J V : Type*} [MeasurableSpace B] [MeasurableSpace J]
    [MeasurableSpace V] (ρ : Measure J) (g : B × J → V) : Kernel B V :=
  (Kernel.id ×ₖ Kernel.const B ρ).map g

private theorem backgroundKernel_apply {B J V : Type*} [MeasurableSpace B] [MeasurableSpace J]
    [MeasurableSpace V] (ρ : Measure J) [IsProbabilityMeasure ρ]
    {g : B × J → V} (hg : Measurable g) (b : B) :
    backgroundKernel ρ g b = ρ.map (fun j => g (b, j)) := by
  rw [backgroundKernel, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
  rfl

private theorem backgroundKernel_markov {B J V : Type*} [MeasurableSpace B] [MeasurableSpace J]
    [MeasurableSpace V] (ρ : Measure J) [IsProbabilityMeasure ρ]
    {g : B × J → V} (hg : Measurable g) :
    IsMarkovKernel (backgroundKernel ρ g) := by
  unfold backgroundKernel
  exact Kernel.IsMarkovKernel.map _ hg

private theorem backgroundKernel_disintegrates {X B J V : Type*} [m : MeasurableSpace X]
    [MeasurableSpace B] [MeasurableSpace J] [MeasurableSpace V]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (b : X → B) (j : X → J) (g : B × J → V) (hb : Measurable b) (hj : Measurable j)
    (hg : Measurable g) (ρ : Measure J) [IsProbabilityMeasure ρ]
    (hd : Disintegrates μ b j (Kernel.const B ρ)) :
    @Disintegrates X X V m (MeasurableSpace.comap b inferInstance) _ μ id
      (fun x => g (b x, j x))
      (@Kernel.comap _ _ _ _ X (MeasurableSpace.comap b inferInstance)
        (backgroundKernel ρ g) b (Measurable.of_comap_le le_rfl)) := by
  let G : MeasurableSpace X := MeasurableSpace.comap b inferInstance
  let κ := backgroundKernel ρ g
  letI := backgroundKernel_markov ρ hg
  let hbg : Measurable[G] b := Measurable.of_comap_le le_rfl
  let κ' := @Kernel.comap B V _ _ X G κ b hbg
  have hle : G ≤ m := hb.comap_le
  have hm : Measurable[m, G] (id : X → X) := measurable_id'' hle
  let μG := @Measure.map X X m G id μ
  letI : IsProbabilityMeasure μG := by
    constructor
    change (@Measure.map X X m G id μ) univ = 1
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  change μG ⊗ₘ κ' = _
  apply @Measure.ext_prod X V G _ _ _ _
  rintro _ T ⟨S, hS, rfl⟩ hT
  rw [Measure.compProd_apply_prod (show MeasurableSet[G] (b ⁻¹' S) from hbg hS) hT,
    Measure.map_apply (show Measurable[m, G.prod inferInstance] (fun x => (id x, g (b x, j x))) from hm.prodMk (hg.comp (hb.prodMk hj))) (MeasurableSet.prod (hbg hS) hT)]
  have htest := congrArg (fun r : Measure (B × V) => r (S ×ˢ T)) (@map_joint X B J V m _ _ _ μ _ b j g hb hj hg ρ _ hd)
  rw [Measure.map_apply (show Measurable[m] (fun x => (b x, g (b x, j x))) from hb.prodMk (hg.comp (hb.prodMk hj))) (hS.prod hT),
    Measure.map_apply (measurable_fst.prodMk hg) (hS.prod hT),
    Measure.prod_apply ((hS.prod hT).preimage (measurable_fst.prodMk hg))] at htest
  change (∫⁻ x in b ⁻¹' S, κ (b x) T ∂μG) =
    μ ((fun x => (b x, g (b x, j x))) ⁻¹' (S ×ˢ T))
  rw [htest]
  have hmap : @Measure.map X B G _ b (@Measure.restrict X G μG (b ⁻¹' S)) =
      (@Measure.map X B m _ b μ).restrict S := by
    rw [← Measure.restrict_map hbg hS]
    congr 1
    exact Measure.map_map hbg hm
  rw [← lintegral_map (κ.measurable_coe hT) hbg, hmap]
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv, show κ v = ρ.map (fun j => g (v, j)) from backgroundKernel_apply ρ hg v,
      Measure.map_apply (show Measurable (fun j : J => g (v, j)) from hg.comp measurable_prodMk_left) hT]
    congr 1
    ext z
    simp [hv]
  · have hz : Prod.mk v ⁻¹' (fun a : B × J => (a.1, g a)) ⁻¹' (S ×ˢ T) = ∅ := by
      ext z
      simp [hv]
    rw [indicator_of_notMem hv, hz, measure_empty]


private theorem const_map_sections {B J V : Type*} [MeasurableSpace B] [MeasurableSpace J]
    [MeasurableSpace V] (β : Measure B) [IsFiniteMeasure β] (ρ : Measure J)
    [IsProbabilityMeasure ρ] (σ : Measure V) [IsProbabilityMeasure σ] {g : B × J → V} (hg : Measurable g)
    (h : ∀ b, ρ.map (fun j => g (b, j)) = σ) :
    ((β.prod ρ).map (fun x => (x.1, g x))) = β.prod σ := by
  apply Measure.ext_prod
  intro E T hE hT
  rw [Measure.prod_prod, Measure.map_apply (measurable_fst.prodMk hg) (hE.prod hT),
    Measure.prod_apply ((hE.prod hT).preimage (measurable_fst.prodMk hg))]
  have hsec (b : B) :
      ρ (Prod.mk b ⁻¹' (fun x : B × J => (x.1, g x)) ⁻¹' (E ×ˢ T)) =
      E.indicator (fun _ => σ T) b := by
    by_cases hb : b ∈ E
    · rw [indicator_of_mem hb, ← h b,
        Measure.map_apply (show Measurable (fun j => g (b, j)) from hg.comp measurable_prodMk_left) hT]
      congr 1
      ext j
      simp [hb]
    · have he : Prod.mk b ⁻¹' (fun x : B × J => (x.1, g x)) ⁻¹' (E ×ˢ T) = ∅ := by
        ext j
        simp [hb]
      rw [he, measure_empty, indicator_of_notMem hb]
  simp_rw [hsec]
  rw [lintegral_indicator_const hE, mul_comm]

open private measurable_valuation oneValuationLaw from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCoupling

private theorem originalHits_disintegrates {X : Type*} [mX : MeasurableSpace X]
    (D : Block P N) (p s : ℕ+) (F : Finset Nat.Primes) (hF : Eligible N s F)
    (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω)
    (hy : @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y ν (sampleMeasure D p)) (i : Fin N.val) :
    Measurable (hits P s F i ∘ y) ∧
    @Disintegrates X Ω (F → Bool) mX (background P N s) _ ν y
      (hits P s F i ∘ y) (@Kernel.const Ω _ (background P N s) _ (hitLaw F)) := by
  let H := Measure.pi fun q : F => LocalUniformity.Compatible.haar q.val.val
  let (q : F) : IsProbabilityMeasure (LocalUniformity.Compatible.haar q.val.val) :=
    ApPadic.haarProbability q.val.val
  let (q : F) : IsProbabilityMeasure (valuationLaw q.val) :=
    by first | infer_instance | (unfold valuationLaw; infer_instance)
  let (q : F) : IsProbabilityMeasure ((valuationLaw q.val).map isHit) :=
    by first | infer_instance | (unfold valuationLaw; infer_instance)
  let Z := (q : F) → PrimeIntegers q.val
  let z (x : X) (q : F) := P.z (y x) q.val
  let g (a : Ω × Z) (q : F) :=
    isHit (LocalUniformity.Compatible.valuation q.val.val
      (a.2 q + (offset P s i a.1 : PrimeIntegers q.val)))
  have hyG : Measurable[mX, background P N s] y := by
    obtain ⟨hm, _⟩ := hy
    exact hm.mono le_rfl (background_le_completion P N s (scaleCutoff p D.T))
  have hz : Measurable z := by
    obtain ⟨hm, _⟩ := hy
    exact Measurable.of_eval fun q =>
      (((measurable_pi_apply q.val).comp P.measurable_z).mono
        (fun _ h => h.nullMeasurableSet) le_rfl).comp hm
  have hg : @Measurable (Ω × Z) _ ((background P N s).prod inferInstance) _ g := by
    refine @Measurable.of_eval _ F _ ((background P N s).prod inferInstance) _ g ?_
    intro q
    exact (measurable_of_countable isHit).comp <| (measurable_valuation q.val).comp <|
      ((measurable_pi_apply q).comp measurable_snd).add
        ((measurable_of_countable (fun n : ℕ => (n : PrimeIntegers q.val))).comp
          ((offset_measurable P s i).comp measurable_fst))
  have he : (fun x => g (y x, z x)) = hits P s F i ∘ y := by
    funext x q
    letI : NeZero q.val.val := ⟨q.val.property.ne_zero⟩
    apply Bool.eq_iff_iff.mpr
    simpa [g, z, hits] using CodingCoupling.hit_iff_divides q.val
      (P.z (y x) + (offset P s i (y x) : ProfiniteInt))
  rw [← he]
  refine ⟨hg.comp (hyG.prodMk hz), ?_⟩
  have hJoint := @map_joint X Ω Z (F → Bool) mX (background P N s) _ _ ν _ y z g hyG hz hg H _
    (coordinates_disintegrate D p s F hF ν y hy)
  unfold Disintegrates
  rw [Measure.compProd_const, hJoint]
  symm
  haveI := hitLaw_probability F
  refine @const_map_sections Ω Z (F → Bool) (background P N s) _ _
    (@Measure.map X Ω mX (background P N s) y ν) _ H _ (hitLaw F) _ g hg ?_
  intro x
  let f (q : F) (v : PrimeIntegers q.val) :=
    isHit (LocalUniformity.Compatible.valuation q.val.val
      (v + (offset P s i x : PrimeIntegers q.val)))
  have hf (q : F) : Measurable (f q) :=
    (measurable_of_countable isHit).comp ((measurable_valuation q.val).comp
      (measurable_id.add_const _))
  change H.map (fun z q => f q (z q)) = _
  rw [Measure.pi_map_pi (fun q => (hf q).aemeasurable)]
  unfold hitLaw
  congr 1
  funext q
  have hh := oneValuationLaw q.val (fun k : Fin N.val => (offset P s k x : ℤ)) i
  change _ = valuationLaw q.val at hh
  have heq : f q = isHit ∘
      (fun v => CodingCoupling.Specs.rowValuations q.val
        (fun k : Fin N.val => (offset P s k x : ℤ)) v i) := by
    funext v
    simp [f, CodingCoupling.Specs.rowValuations]
  have ht : Measurable (fun v => CodingCoupling.Specs.rowValuations q.val
        (fun k : Fin N.val => (offset P s k x : ℤ)) v i) :=
    (measurable_valuation q.val).comp (measurable_id.add_const _)
  rw [heq, ← Measure.map_map (measurable_of_countable isHit) ht, hh]

private theorem projected_hitLaw (F : Finset Nat.Primes) {n : ℕ} (i : Fin n) :
    (Measure.pi fun _ : Fin n => hitLaw F).map (Function.eval i) = hitLaw F := by
  haveI := hitLaw_probability F
  exact (measurePreserving_eval (fun _ : Fin n => hitLaw F) i).map_eq

private theorem weightKernel_moments {B ι J : Type*} [MeasurableSpace B]
    [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J] [Fintype ι]
    (ρ : Measure J) [IsProbabilityMeasure ρ] (w : ι → B → J → ℝ)
    (hW : ∀ i j, Measurable (fun b => w i b j)) (b : B) (d : ℝ)
    (hm : ∀ i, (∀ j, 0 ≤ w i b j) ∧ (∫ j, w i b j ∂ρ) = 1 ∧
      (∫ j, (w i b j)^2 ∂ρ) ≤ d) :
    let g (x : B × (ι → J)) (i : ι) := w i x.1 (x.2 i)
    let κ := backgroundKernel (Measure.pi fun _ : ι => ρ) g
    iIndepFun (fun i (v : ι → ℝ) => v i) (κ b) ∧
    ∀ i, (∀ᵐ v ∂κ b, 0 ≤ v i) ∧ (∫ v, v i ∂κ b) = 1 ∧
      Integrable (fun v => (v i)^2) (κ b) ∧ (∫ v, (v i)^2 ∂κ b) ≤ d := by
  classical
  dsimp only
  let g (x : B × (ι → J)) (i : ι) := w i x.1 (x.2 i)
  have hg : Measurable g := Measurable.of_eval fun i => by
    have hw : Measurable (fun t : J × B => w i t.2 t.1) :=
      measurable_from_prod_countable_right (hW i)
    exact hw.comp (show Measurable (fun t : B × (ι → J) => (t.2 i, t.1)) from
      ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
  let σ (i : ι) := ρ.map (w i b)
  let (i : ι) : IsProbabilityMeasure (σ i) :=
    by first | infer_instance | (unfold valuationLaw; infer_instance)
  have hκ : backgroundKernel (Measure.pi fun _ : ι => ρ) g b = Measure.pi σ := by
    rw [backgroundKernel_apply _ hg]
    exact Measure.pi_map_pi fun i => (measurable_of_countable (w i b)).aemeasurable
  change _ ∧ ∀ i, (∀ᵐ v ∂backgroundKernel (Measure.pi fun _ : ι => ρ) g b, 0 ≤ v i) ∧ _
  rw [hκ]
  refine ⟨iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id, ?_⟩
  intro i
  obtain ⟨h₀, h₁, h₂⟩ := hm i
  have hmap := (measurePreserving_eval σ i).map_eq
  have hf : Measurable (w i b) := measurable_of_countable _
  have hmeas : Measurable (Function.eval i : (ι → ℝ) → ℝ) := measurable_pi_apply i
  have hp : MeasurePreserving (fun v : ι → ℝ => v i) (Measure.pi σ) (σ i) := ⟨hmeas, hmap⟩
  have hi : Integrable (fun r : ℝ => r ^ 2) (σ i) :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hf.aemeasurable).mpr
      (integral_finite ρ _)
  refine ⟨?_, ?_, (hp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  · have hσ : ∀ᵐ r ∂σ i, 0 ≤ r := by
      rw [ae_map_iff hf.aemeasurable measurableSet_Ici]
      exact ae_of_all _ h₀
    exact ae_of_ae_map hmeas.aemeasurable (hmap.symm ▸ hσ)
  · calc
      _ = ∫ r : ℝ, r ∂σ i := by
        rw [← hmap]
        exact (integral_map hmeas.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ j, w i b j ∂ρ := integral_map hf.aemeasurable measurable_id.aestronglyMeasurable
      _ = 1 := h₁
  · refine le_trans (le_of_eq ?_) h₂
    calc
      _ = ∫ r : ℝ, r^2 ∂σ i := by
        rw [← hmap]
        exact (integral_map hmeas.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
      _ = _ := integral_map hf.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable


private theorem disintegrates_map {X B J V : Type*} [MeasurableSpace X]
    [MeasurableSpace B] [MeasurableSpace J] [MeasurableSpace V]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (b : X → B) (j : X → J) (g : J → V) (hb : Measurable b) (hj : Measurable j)
    (hg : Measurable g) (ρ : Measure J) [IsProbabilityMeasure ρ]
    (hd : Disintegrates μ b j (Kernel.const B ρ)) :
    Disintegrates μ b (g ∘ j) (Kernel.const B (ρ.map g)) := by
  unfold Disintegrates at *
  rw [← Kernel.map_const ρ hg, Measure.compProd_map hg, hd,
    Measure.map_map (measurable_id.prodMap hg) (hb.prodMk hj)]
  rfl

private theorem square_moment {X B J : Type*} [MeasurableSpace X] [MeasurableSpace B]
    [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsProbabilityMeasure μ] (b : X → B) (j : X → J)
    (hb : Measurable b) (hj : Measurable j) (ρ : Measure J) [IsProbabilityMeasure ρ]
    (hd : Disintegrates μ b j (Kernel.const B ρ))
    (u : B → ℝ) (w : B → J → ℝ) (hu : Measurable u)
    (hw : ∀ j, Measurable (fun b => w b j)) (d : ℝ)
    (hU : Integrable (fun x => (u (b x))^2) μ)
    (hW : ∀ᵐ x ∂μ, (∫ t, (w (b x) t)^2 ∂ρ) ≤ d) :
    Integrable (fun x => (u (b x) * w (b x) (j x))^2) μ ∧
    (∫ x, (u (b x) * w (b x) (j x))^2 ∂μ) ≤ d * (∫ x, (u (b x))^2 ∂μ) := by
  let g (x : B × J) := (u x.1 * w x.1 x.2)^2
  have hWm : Measurable (fun x : B × J => w x.1 x.2) := by
    have h := measurable_from_prod_countable_right (f := fun x : J × B => w x.2 x.1) hw
    exact h.comp measurable_swap
  have hg : Measurable g := ((hu.comp measurable_fst).mul hWm).pow_const 2
  have hgm (x : B × J) : 0 ≤ g x := sq_nonneg _
  let β := μ.map b
  have hUm : Integrable (fun y => (u y)^2) β :=
    (integrable_map_measure (hu.pow_const 2).aestronglyMeasurable hb.aemeasurable).mpr hU
  have hW' : ∀ᵐ y ∂β, (∫ t, (w y t)^2 ∂ρ) ≤ d := by
    refine (ae_map_iff hb.aemeasurable ?_).mpr hW
    exact measurableSet_le ((hWm.pow_const 2).stronglyMeasurable.integral_prod_right.measurable)
      measurable_const
  have hGb : ∀ᵐ y ∂β, (∫ t, ‖g (y,t)‖ ∂ρ) ≤ d * (u y)^2 := by
    filter_upwards [hW'] with y hy
    have he : (fun t => ‖g (y,t)‖) = fun t => (u y)^2 * (w y t)^2 := by
      funext t
      rw [Real.norm_eq_abs, abs_of_nonneg (hgm _)]
      exact mul_pow _ _ _
    rw [he, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hGi : Integrable g (β.prod ρ) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => integral_finite ρ (fun t => g (y,t))), ?_⟩
    exact (hUm.const_mul d).mono_nonneg hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _) hGb
  have hm : Measurable (fun x => (b x, j x)) := hb.prodMk hj
  have hmap : μ.map (fun x => (b x, j x)) = β.prod ρ := by
    unfold Disintegrates at hd
    rw [Measure.compProd_const] at hd
    exact hd.symm
  have h₂ : Integrable g (μ.map (fun x => (b x, j x))) := hmap.symm ▸ hGi
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp h₂, ?_⟩
  calc
    _ = ∫ x, g x ∂β.prod ρ := by
      rw [← hmap]
      exact (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, ∫ t, g (y,t) ∂ρ ∂β := integral_prod _ hGi
    _ ≤ ∫ y, d * (u y)^2 ∂β := by
      apply integral_mono_ae hGi.integral_prod_left (hUm.const_mul d)
      filter_upwards [hGb] with y hy
      have he : (fun t => g (y,t)) = fun t => ‖g (y,t)‖ := by
        funext t
        rw [Real.norm_eq_abs, abs_of_nonneg (hgm _)]
      convert hy using 1
      exact congrArg (fun f : J → ℝ => ∫ t, f t ∂ρ) he
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_map hb.aemeasurable (hu.pow_const 2).aestronglyMeasurable

/-- A joint law with the prescribed Borel marginal also has that marginal
after both measures are completed. -/
theorem completion_projection {X : Type*} [mX : MeasurableSpace X]
    {ν : Measure X} {μ : Measure Ω} {b : X → Ω} (hb : MeasurePreserving b ν μ) :
    @MeasurePreserving (NullMeasurableSpace X ν) (NullMeasurableSpace Ω μ) _ _
      b ν.completion μ.completion := by
  have hm : @Measurable (NullMeasurableSpace X ν) (NullMeasurableSpace Ω μ) _ _ b :=
    fun _ h => (show NullMeasurableSet _ μ from h).preimage hb.quasiMeasurePreserving
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  exact (Measure.completion_apply ν (b ⁻¹' A)).trans
    ((@MeasurePreserving.measure_preimage X Ω mX mΩ ν μ b hb A hA).trans
      (Measure.completion_apply μ A).symm)

private theorem measurePreserving_uncomplete (μ : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω μ) Ω inferInstance mΩ id μ.completion μ := by
  refine ⟨fun _ h => h.nullMeasurableSet, ?_⟩
  ext A hA
  rw [Measure.map_apply (show @Measurable (NullMeasurableSpace Ω μ) Ω _ mΩ id
    from fun _ h => h.nullMeasurableSet) hA]
  exact Measure.completion_apply μ A

private theorem envelope_integral_transport {X : Type*} [mX : MeasurableSpace X]
    (D : Block P N) (p s : ℕ+) (hps : p.val ≤ s.val) (hpr : ∀ q ∈ D.primes, ¬q.val ∣ s.val)
    (ν : Measure X) [IsProbabilityMeasure ν] (b : X → Ω)
    (hb : @MeasurePreserving X Ω mX
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      b ν (sampleMeasure D p)) :
    (∫ x, ∑ i : Fin N.val, (envelope D p s i (b x))^2 ∂ν) ≤ (N.val : ℝ) * D.M := by
  let μ := P.M (scaleCutoff p D.T)
  have hproj : MeasurePreserving b ν μ := by
    exact (measurePreserving_uncomplete μ).comp hb
  have hG := background_le_completion P N s (scaleCutoff p D.T)
  let f (x : Ω) := ∑ i : Fin N.val, (envelope D p s i x)^2
  have hf : NullMeasurable f μ := by
    change @Measurable Ω ℝ (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))) _ f
    exact (Finset.measurable_sum _ fun i _ => (envelope_measurable D p s i).pow_const 2).mono
      hG le_rfl
  have hEq : (∫ x, f (b x) ∂ν) = ∫ x, f x ∂μ := by
    have hf' : AEStronglyMeasurable f (ν.map b) := hproj.map_eq.symm ▸ hf.aemeasurable.aestronglyMeasurable
    rw [← integral_map hproj.measurable.aemeasurable hf', hproj.map_eq]
  change (∫ x, f (b x) ∂ν) ≤ _
  rw [hEq]
  exact envelope_energy D p s hps hpr


open private integrable_of_integrable_sq from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTruncation

private theorem charge_disagreement {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X} (hE : MeasurableSet E)
    (Y : ι → X → ℝ) (hY : ∀ i, Measurable (Y i))
    (hYi : ∀ i, Integrable (fun x => (Y i x)^2) μ)
    (hY₀ : ∀ᵐ x ∂μ, ∀ i, 0 ≤ Y i x)
    (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hcard : (Fintype.card ι : ℝ) ≤ n)
    (hprob : (μ E).toReal ≤ n⁻¹)
    (hmom : (∫ x, ∑ i, (Y i x)^2 ∂μ) ≤ n * m) :
    (∫ x, E.indicator (fun x => ∑ i, Y i x) x ∂μ) ≤ n * Real.sqrt (m / n) := by
  classical
  let Q (x : X) := ∑ i, Y i x
  let A : X → ℝ := E.indicator (fun _ => 1)
  have hQ : Measurable Q := Finset.measurable_sum _ fun i _ => hY i
  have hA : Measurable A := measurable_const.indicator hE
  have hQsq (x : X) : Q x ^ 2 ≤ n * ∑ i, (Y i x)^2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
      (f := fun _ : ι => 1) (g := fun i => (Y i x)^2) (r := fun i => Y i x)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hdom := (integrable_finsetSum Finset.univ fun i _ => hYi i).const_mul n
  have hQi : Integrable (fun x => (Q x)^2) μ :=
    hdom.mono_nonneg (hQ.pow_const 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ hQsq)
  have hQ2 : (∫ x, (Q x)^2 ∂μ) ≤ n^2 * m := by
    refine (integral_mono hQi hdom hQsq).trans ?_
    rw [integral_const_mul, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmom hn
  have hAs (x : X) : (A x)^2 = A x := by
    by_cases hx : x ∈ E <;> simp [A, hx]
  have hAi : Integrable (fun x => (A x)^2) μ := by
    simp_rw [hAs]
    exact (integrable_const 1).indicator hE
  have hA2 : (∫ x, (A x)^2 ∂μ) ≤ n⁻¹ := by
    simp_rw [hAs]
    change (∫ x, E.indicator (1 : X → ℝ) x ∂μ) ≤ n⁻¹
    rw [integral_indicator_one hE]
    exact hprob
  have hQA : ∀ x, E.indicator (fun x => ∑ i, Y i x) x = Q x * A x := by
    intro x
    by_cases hx : x ∈ E <;> simp [Q, A, hx]
  simp_rw [hQA]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (hY₀.mono fun _ hx => Finset.sum_nonneg fun i _ => hx i)
    (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (show MemLp Q (ENNReal.ofReal 2) μ from by
      simpa using (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mpr hQi)
    (show MemLp A (ENNReal.ofReal 2) μ from by
      simpa using (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr hAi)
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hCS
  have hCS' : (∫ x, Q x * A x ∂μ) ≤
      Real.sqrt (∫ x, (Q x)^2 ∂μ) * Real.sqrt (∫ x, (A x)^2 ∂μ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact hCS
  refine hCS'.trans ?_
  calc
    _ ≤ Real.sqrt (n^2 * m) * Real.sqrt (n⁻¹) :=
      mul_le_mul (Real.sqrt_le_sqrt hQ2) (Real.sqrt_le_sqrt hA2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn, mul_assoc,
        ← Real.sqrt_mul hm, div_eq_mul_inv]

private theorem compare_coupled {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X) (hE : MeasurableSet E)
    (U Y Y' f : ι → X → ℝ)
    (hU : ∀ i, Integrable (U i) μ) (hf : ∀ i, Measurable (f i))
    (hfb : ∀ x i, |f i x| ≤ 2)
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hY₀ : ∀ᵐ x ∂μ, ∀ i, 0 ≤ Y i x) (hY'₀ : ∀ᵐ x ∂μ, ∀ i, 0 ≤ Y' i x)
    (hYi : ∀ i, Integrable (fun x => (Y i x)^2) μ)
    (hY'i : ∀ i, Integrable (fun x => (Y' i x)^2) μ)
    (hEq : ∀ x ∉ E, ∀ i, Y i x = Y' i x)
    (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hcard : (Fintype.card ι : ℝ) ≤ n)
    (hprob : (μ E).toReal ≤ n⁻¹)
    (hmom : (∫ x, ∑ i, (Y i x)^2 ∂μ) ≤ n * m)
    (hmom' : (∫ x, ∑ i, (Y' i x)^2 ∂μ) ≤ n * m) :
    (∫ x, |∑ i, (Y i x - U i x) * f i x| ∂μ) ≤
      (∫ x, |∑ i, (Y' i x - U i x) * f i x| ∂μ) + 4 * n * Real.sqrt (m / n) := by
  classical
  let S (Y : ι → X → ℝ) (x : X) := ∑ i, (Y i x - U i x) * f i x
  let Q (Y : ι → X → ℝ) (x : X) := ∑ i, Y i x
  have hInt (Y : ι → X → ℝ) (hYi : ∀ i, Integrable (Y i) μ) : Integrable (S Y) μ :=
    integrable_finsetSum _ fun i _ => by
      simpa only [mul_comm, Pi.sub_apply] using
        ((hYi i).sub (hU i)).bdd_mul (hf i).aestronglyMeasurable
          (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfb x i)
  have hi (i) := integrable_of_integrable_sq (hY i) (hYi i)
  have hi' (i) := integrable_of_integrable_sq (hY' i) (hY'i i)
  have hQ (Y : ι → X → ℝ) (hYi : ∀ i, Integrable (Y i) μ) :
      Integrable (E.indicator (Q Y)) μ :=
    (integrable_finsetSum _ fun i _ => hYi i).indicator hE
  have hDiff : ∀ᵐ x ∂μ, |S Y x| ≤ |S Y' x| +
      2 * E.indicator (Q Y) x + 2 * E.indicator (Q Y') x := by
    filter_upwards [hY₀, hY'₀] with x hx hx'
    by_cases he : x ∈ E
    · rw [indicator_of_mem he, indicator_of_mem he]
      calc
        _ ≤ |S Y' x| + |S Y x - S Y' x| := by
          have := abs_add_le (S Y' x) (S Y x - S Y' x)
          convert this using 2 <;> ring
        _ ≤ _ := by
          have hsub : S Y x - S Y' x = ∑ i, (Y i x - Y' i x) * f i x := by
            simp only [S, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hsub]
          have hh : |∑ i, (Y i x - Y' i x) * f i x| ≤ 2 * Q Y x + 2 * Q Y' x := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul, ← mul_add, mul_comm (2 : ℝ)]
            exact mul_le_mul ((abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (hx i), abs_of_nonneg (hx' i)])) (hfb x i) (abs_nonneg _)
                (add_nonneg (hx i) (hx' i))
          linarith
    · rw [indicator_of_notMem he, indicator_of_notMem he, mul_zero, add_zero, add_zero]
      have h : S Y x = S Y' x := Finset.sum_congr rfl fun i _ => by rw [hEq x he i]
      rw [h]
  have hle := integral_mono_ae (hInt Y hi).abs
    (((hInt Y' hi').abs.add ((hQ Y hi).const_mul 2)).add ((hQ Y' hi').const_mul 2)) hDiff
  have hsum : (∫ x, |S Y' x| + 2 * E.indicator (Q Y) x + 2 * E.indicator (Q Y') x ∂μ) =
      (∫ x, |S Y' x| ∂μ) + 2 * (∫ x, E.indicator (Q Y) x ∂μ) +
        2 * (∫ x, E.indicator (Q Y') x ∂μ) := by
    calc
      _ = (∫ x, |S Y' x| + 2 * E.indicator (Q Y) x ∂μ) +
           (∫ x, 2 * E.indicator (Q Y') x ∂μ) :=
        integral_add ((hInt Y' hi').abs.add ((hQ Y hi).const_mul 2)) ((hQ Y' hi').const_mul 2)
      _ = _ := by
        have hl := integral_add (hInt Y' hi').abs ((hQ Y hi).const_mul 2)
        change (∫ x, |S Y' x| + 2 * E.indicator (Q Y) x ∂μ) = _ at hl
        rw [hl, integral_const_mul, integral_const_mul]
  change (∫ x, |S Y x| ∂μ) ≤ (∫ x, |S Y' x| + 2 * E.indicator (Q Y) x + 2 * E.indicator (Q Y') x ∂μ) at hle
  rw [hsum] at hle
  change (∫ x, |S Y x| ∂μ) ≤ (∫ x, |S Y' x| ∂μ) + _
  linarith [charge_disagreement μ hE Y hY hYi hY₀ n m hn hm hcard hprob hmom,
    charge_disagreement μ hE Y' hY' hY'i hY'₀ n m hn hm hcard hprob hmom']


private theorem secondMoment_ge_one {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (ρ : Measure J) [IsProbabilityMeasure ρ]
    (w : J → ℝ) (h : (∫ j, w j ∂ρ) = 1) :
    1 ≤ ∫ j, (w j)^2 ∂ρ := by
  have h₀ : 0 ≤ ∫ j, (w j - 1)^2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  have hi := integral_finite ρ w
  have hi' := integral_finite ρ (fun j => (w j)^2)
  have he : (fun j => (w j - 1)^2) = fun j => (w j)^2 - 2 * w j + 1 := by
    funext j
    ring
  rw [he] at h₀
  have hEq : (∫ j, (w j)^2 - 2 * w j + 1 ∂ρ) = (∫ j, (w j)^2 ∂ρ) - 2 * (∫ j, w j ∂ρ) + 1 := by
    calc
      _ = (∫ j, (w j)^2 - 2 * w j ∂ρ) + ∫ _ : J, (1 : ℝ) ∂ρ :=
        integral_add (hi'.sub (hi.const_mul 2)) (integrable_const 1)
      _ = _ := by
        have hsub := integral_sub hi' (hi.const_mul 2)
        change (∫ j, (w j)^2 - 2 * w j ∂ρ) = _ at hsub
        rw [hsub, integral_const_mul]
        simp
  rw [hEq, h] at h₀
  linarith

private theorem optimized_bound {n m k c l a a' : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hlc : l ≤ c / n) (ha : 0 ≤ a)
    (hcompare : a ≤ a' + 4 * n * Real.sqrt (m / n))
    (htrunc : a' / n ≤
      8 * Real.sqrt ((k + 1) / (n * m)) * m +
        2 * (k + 1) / (n * Real.sqrt ((k + 1) / (n * m)))) :
    l * a ≤ 32 * c * Real.sqrt (m * (k + 1) / n) := by
  let α := Real.sqrt ((k + 1) / (n * m))
  let r := Real.sqrt (m * (k + 1) / n)
  have hα : 0 < α := by dsimp [α]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : (m * α) ^ 2 = r ^ 2 := by
    dsimp [r, α]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hma : m * α = r := by
    nlinarith [mul_pos hm hα, sq_nonneg (m * α - r)]
  have hαr : (k + 1) / (n * α) = r := by
    apply (div_eq_iff (by positivity : n * α ≠ 0)).mpr
    rw [← hma]
    calc
      _ = n * m * α^2 := by
        dsimp [α]
        rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity : n * m ≠ 0)]
      _ = _ := by ring
  change a' / n ≤ 8 * α * m + 2 * (k + 1) / (n * α) at htrunc
  have ht : a' / n ≤ 10 * r := by
    have h₂ : 2 * (k + 1) / (n * α) = 2 * r := by rw [mul_div_assoc, hαr]
    rw [h₂] at htrunc
    nlinarith
  have hrr : Real.sqrt (m / n) ≤ r := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff_of_pos_right hn).mpr
    nlinarith
  have haN : a / n ≤ 14 * r := by
    rw [div_le_iff₀ hn]
    have ht' := (div_le_iff₀ hn).mp ht
    nlinarith [mul_le_mul_of_nonneg_left hrr (show 0 ≤ 4 * n by positivity)]
  calc
    _ ≤ (c / n) * a := mul_le_mul_of_nonneg_right hlc ha
    _ = c * (a / n) := by ring
    _ ≤ c * (14 * r) := mul_le_mul_of_nonneg_left haN hc
    _ ≤ _ := by change c * (14 * r) ≤ 32 * c * r; nlinarith [mul_nonneg hc hr]

private theorem sampling_finite :
  ∀ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (p s : ℕ+) (c : ℝ)
    (F : Finset Nat.Primes), Eligible N s F →
    p.val ≤ s.val → (s.val : ℝ) ≤ c * p.val →
    (∀ q ∈ D.primes, ¬q.val ∣ s.val) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω),
    @MeasurePreserving X Ω mX (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      y ν (sampleMeasure D p) →
    ∀ (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ), WeightHypotheses D p s F d w →
    ∀ {Code : Type*} [MeasurableSpace Code] [MeasurableSingletonClass Code] [Fintype Code],
    ∀ (C : X → Code), Measurable C →
    ∀ (f : Fin N.val → Code → Ω → ℝ),
    (∀ i v, Measurable[background P N s] (f i v)) → (∀ i v x, |f i v x| ≤ 2) →
    ∀ (K' : ℝ),
    ApEntropyDefsSpec.conditionalEntropyReal ν ((background P N s).comap y) C ≤ K' →
    (∫ x, |((s.val : ℝ) / (N.val * p.val : ℝ)) *
      ∑ i : Fin N.val, envelope D p s i (y x) *
        (w i (y x) (hits P s F i (y x)) - 1) * f i (C x) (y x)| ∂ν) ≤
      32 * c * Real.sqrt (D.M * d * (K' + 1) / N.val) := by
  classical
  intro Ω X mΩ mX P N D p s c F hF hps hsc hpr ν hν y hy d w hw Code mCode hCode fCode C hC f hf hfb K' hK
  letI : IsProbabilityMeasure uniform := CodingCoupling.primeSampling.1
  letI := hitLaw_probability F
  let Q := Measure.pi fun _ : F => uniform
  let μ := ν.prod Q
  let b : X × (F → UniformDomain) → Ω := y ∘ Prod.fst
  let msg : X × (F → UniformDomain) → Code := C ∘ Prod.fst
  let G : MeasurableSpace Ω := background P N s
  letI : MeasurableSpace Ω := mΩ
  let bG : Measurable[_, G] b := by
    obtain ⟨hm, _⟩ := hy
    exact (hm.mono le_rfl (background_le_completion P N s (scaleCutoff p D.T))).comp measurable_fst
  let hπ : MeasurePreserving (Prod.fst : X × (F → UniformDomain) → X) μ ν := measurePreserving_fst
  have hb : @MeasurePreserving _ Ω _ (inferInstanceAs
      (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T))))) b μ (sampleMeasure D p) :=
    @MeasurePreserving.comp _ X Ω _ _ (inferInstanceAs
      (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T))))) _ _ _ _ _ hy hπ
  have hm : Measurable msg := hC.comp measurable_fst
  have hKμ : ApEntropyDefsSpec.conditionalEntropyReal μ (G.comap b) msg ≤ K' := by
    have hle : G.comap y ≤ mX := by
      obtain ⟨hyM, _⟩ := hy
      exact (hyM.mono le_rfl (background_le_completion P N s (scaleCutoff p D.T))).comap_le
    simpa only [b, msg, MeasurableSpace.comap_comp] using (entropy_pullback hπ hle C hC).trans_le hK
  have hk₀ : 0 ≤ K' := ENNReal.toReal_nonneg.trans hK
  obtain ⟨I, hI, hDis, hBad⟩ := rowHitCoupling D p s F hF ν y hy
  let τ : (F → Fin N.val → Bool) → (Fin N.val → F → Bool) := fun a i q => a q i
  let J : X × (F → UniformDomain) → (Fin N.val → F → Bool) := τ ∘ I
  let ρ := Measure.pi fun _ : Fin N.val => hitLaw F
  let ρ' := Measure.pi fun q : F => Measure.pi fun _ : Fin N.val => (valuationLaw q.val).map isHit
  let (q : F) : IsProbabilityMeasure (LocalUniformity.Compatible.haar q.val.val) :=
    ApPadic.haarProbability q.val.val
  let (q : F) : IsProbabilityMeasure (valuationLaw q.val) := by unfold valuationLaw; infer_instance
  let (q : F) : IsProbabilityMeasure ((valuationLaw q.val).map isHit) := inferInstance
  have hτ : MeasurePreserving τ ρ' ρ := transpose_hitLaw F N.val
  have hJ : Measurable J := hτ.measurable.comp hI
  have hJDis : @Disintegrates _ Ω _ _ G _ μ b J (@Kernel.const Ω _ G _ ρ) := by
    rw [← hτ.map_eq]
    exact @disintegrates_map _ Ω _ _ _ G _ _ μ _ b I τ bG hI hτ.measurable ρ' _ hDis
  let E : Set (X × (F → UniformDomain)) := {x | ∃ (q : F) (i : Fin N.val),
    I x q i ≠ hits P s F i (b x) q}
  have ho (i : Fin N.val) := originalHits_disintegrates D p s F hF μ b hb i
  have hE : MeasurableSet E := by
    rw [show E = ⋃ q : F, ⋃ i : Fin N.val, {x | I x q i ≠ hits P s F i (b x) q} by
      ext x; simp [E]]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun i =>
      (measurableSet_eq_fun ((measurable_pi_apply i).comp ((measurable_pi_apply q).comp hI))
        ((measurable_pi_apply q).comp (ho i).1)).compl
  have hprob : (μ E).toReal ≤ (N.val : ℝ)⁻¹ := by
    have hh := hBad.trans (couplingError_le N s F hF)
    have hN : (N.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.ne_zero
    have hh' : μ E ≤ (N.val : ℝ≥0∞)⁻¹ := hh
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hN) hh'
  obtain ⟨hwMeas, hwMom⟩ := hw
  have hMom : ∀ᵐ x ∂μ, ∀ i, (∀ t, 0 ≤ w i (b x) t) ∧ (∫ t, w i (b x) t ∂hitLaw F) = 1 ∧
      (∫ t, (w i (b x) t)^2 ∂hitLaw F) ≤ d := by
    obtain ⟨hbM, hbMap⟩ := hb
    exact @ae_of_ae_map _ Ω _
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
      μ b ⟨b, hbM, Filter.EventuallyEq.rfl⟩ _ (hbMap.symm ▸ hwMom)
  have hd : 1 ≤ d := by
    obtain ⟨x, hx⟩ := hMom.exists
    let i : Fin N.val := ⟨0, N.property⟩
    exact (secondMoment_ge_one (hitLaw F) _ (hx i).2.1).trans (hx i).2.2
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  let V (i : Fin N.val) (x : X × (F → UniformDomain)) := w i (b x) (hits P s F i (b x))
  let W (x : X × (F → UniformDomain)) (i : Fin N.val) := w i (b x) (J x i)
  let U (i : Fin N.val) (x : X × (F → UniformDomain)) := envelope D p s i (b x)
  let funs (i : Fin N.val) (v : Code) (x : X × (F → UniformDomain)) := f i v (b x)
  let g (a : Ω × (Fin N.val → F → Bool)) (i : Fin N.val) := w i a.1 (a.2 i)
  have hg : @Measurable _ _ (G.prod inferInstance) _ g := by
    refine @Measurable.of_eval _ (Fin N.val) _ (G.prod inferInstance) _ g ?_
    intro i
    have hw' : @Measurable ((F → Bool) × Ω) ℝ (MeasurableSpace.prod inferInstance G) _
        (fun t => w i t.2 t.1) := @measurable_from_prod_countable_right _ _ _ _ G _ _ _ _ (hwMeas i)
    exact hw'.comp (show @Measurable _ _ (G.prod inferInstance)
        (MeasurableSpace.prod inferInstance G) (fun t : Ω × (Fin N.val → F → Bool) => (t.2 i, t.1)) from
      ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
  have hmW : Measurable W := hg.comp (bG.prodMk hJ)
  have hU (i) : Measurable[G.comap b] (U i) :=
    (envelope_measurable D p s i).comp (Measurable.of_comap_le le_rfl)
  have hUG : G.comap b ≤ inferInstanceAs (MeasurableSpace (X × (F → UniformDomain))) := bG.comap_le
  have hUm (i) : Measurable (U i) := (hU i).mono hUG le_rfl
  have hUi (i) : Integrable (U i) μ :=
    Integrable.of_bound (hUm i).aestronglyMeasurable D.M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (envelope_bounds D p s i (b x)).1]
      exact (envelope_bounds D p s i (b x)).2)
  have hUi2 (i) : Integrable (fun x => (U i x)^2) μ :=
    Integrable.of_bound ((hUm i).pow_const 2).aestronglyMeasurable (D.M^2)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (envelope_bounds D p s i (b x)).1
          (envelope_bounds D p s i (b x)).2 _)
  have hEnergy : (∫ x, ∑ i, (U i x)^2 ∂μ) ≤ N.val * D.M :=
    envelope_integral_transport D p s hps hpr μ b hb
  have hfG (i v) : Measurable[G.comap b] (funs i v) :=
    (hf i v).comp (Measurable.of_comap_le le_rfl)
  have hfM (i : Fin N.val) : Measurable (fun x => funs i (msg x) x) := by
    have he : Measurable (fun t : Code × (X × (F → UniformDomain)) => funs i t.1 t.2) :=
      measurable_from_prod_countable_right (fun v => (hfG i v).mono hUG le_rfl)
    exact he.comp (hm.prodMk measurable_id)
  let κ := @backgroundKernel Ω _ _ G _ _ ρ g
  letI : IsMarkovKernel κ := @backgroundKernel_markov Ω _ _ G _ _ ρ _ g hg
  let κ' := @Kernel.comap Ω _ G _ _ (G.comap b) κ b (Measurable.of_comap_le le_rfl)
  have hκ := @backgroundKernel_disintegrates _ Ω _ _ _ G _ _ μ _ b J g bG hJ hg ρ _ hJDis
  have hκMom : ∀ᵐ x ∂μ, iIndepFun (fun i (w : Fin N.val → ℝ) => w i) (κ' x) ∧
      ∀ i, (∀ᵐ v ∂κ' x, 0 ≤ v i) ∧ (∫ v, v i ∂κ' x) = 1 ∧
      Integrable (fun v => (v i)^2) (κ' x) ∧ (∫ v, (v i)^2 ∂κ' x) ≤ d := by
    filter_upwards [hMom] with x hx
    exact @weightKernel_moments Ω (Fin N.val) (F → Bool) G _ _ _ _ (hitLaw F) _
      w hwMeas (b x) d hx
  let Y (i : Fin N.val) (x) := U i x * V i x
  let Z (i : Fin N.val) (x) := U i x * W x i
  have hmY (i) : Measurable (Y i) := by
    have hw' : @Measurable ((F → Bool) × Ω) ℝ (MeasurableSpace.prod inferInstance G) _
        (fun t => w i t.2 t.1) := @measurable_from_prod_countable_right _ _ _ _ G _ _ _ _ (hwMeas i)
    exact (hUm i).mul (hw'.comp ((ho i).1.prodMk bG))
  have hmZ (i) : Measurable (Z i) := (hUm i).mul ((measurable_pi_apply i).comp hmW)
  have hYi (i) := @square_moment _ Ω (F → Bool) _ G _ _ _ μ _ b _ bG (ho i).1
    (hitLaw F) _ (ho i).2 (envelope D p s i) (w i) (envelope_measurable D p s i)
    (hwMeas i) d (hUi2 i) (hMom.mono fun x hx => (hx i).2.2)
  have hZi (i : Fin N.val) := @square_moment _ Ω (F → Bool) _ G _ _ _ μ _ b _ bG
    ((measurable_pi_apply i).comp hJ) (hitLaw F) _
    (by
      rw [← projected_hitLaw F i]
      exact @disintegrates_map _ Ω _ _ _ G _ _ μ _ b J (Function.eval i) bG hJ
        (measurable_pi_apply i) ρ _ hJDis)
    (envelope D p s i) (w i) (envelope_measurable D p s i) (hwMeas i)
    d (hUi2 i) (hMom.mono fun x hx => (hx i).2.2)
  have hYint (i) : Integrable (fun x => (Y i x)^2) μ := (hYi i).1
  have hZint (i) : Integrable (fun x => (Z i x)^2) μ := (hZi i).1
  have hYM : (∫ x, ∑ i, (Y i x)^2 ∂μ) ≤ N.val * (D.M * d) := by
    rw [integral_finsetSum _ (fun i _ => hYint i)]
    calc
      _ ≤ ∑ i : Fin N.val, d * (∫ x, (U i x)^2 ∂μ) := Finset.sum_le_sum fun i _ => (hYi i).2
      _ = d * (∫ x, ∑ i : Fin N.val, (U i x)^2 ∂μ) := by
        rw [integral_finsetSum _ (fun i _ => hUi2 i), Finset.mul_sum]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hEnergy hd₀]
  have hZM : (∫ x, ∑ i, (Z i x)^2 ∂μ) ≤ N.val * (D.M * d) := by
    rw [integral_finsetSum _ (fun i _ => hZint i)]
    calc
      _ ≤ ∑ i : Fin N.val, d * (∫ x, (U i x)^2 ∂μ) := Finset.sum_le_sum fun i _ => (hZi i).2
      _ = d * (∫ x, ∑ i : Fin N.val, (U i x)^2 ∂μ) := by
        rw [integral_finsetSum _ (fun i _ => hUi2 i), Finset.mul_sum]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hEnergy hd₀]
  have hU₀ (x i) : 0 ≤ U i x := (envelope_bounds D p s i (b x)).1
  have hcompare := compare_coupled μ E hE U Y Z (fun i x => funs i (msg x) x)
    hUi hfM (fun x i => hfb i (msg x) (b x)) hmY hmZ
    (hMom.mono fun x hx i => mul_nonneg (hU₀ x i) ((hx i).1 _))
    (hMom.mono fun x hx i => mul_nonneg (hU₀ x i) ((hx i).1 _))
    (fun i => (hYi i).1) (fun i => (hZi i).1)
    (by
      intro x hx i
      have he : hits P s F i (b x) = J x i :=
        funext fun q => (not_ne_iff.mp (fun h => hx ⟨q, i, h⟩)).symm
      simp only [Y, Z, V, W, he])
    N.val (D.M * d) (by positivity) (by have := D.M_ge_one; positivity) (by simp)
    hprob hYM hZM
  let α := Real.sqrt ((K' + 1) / (N.val * (D.M * d)))
  have hα : 0 < α := by dsimp [α]; have := D.M_ge_one; positivity
  have hTrunc := @CodingTruncation.truncationBound _ _ _ _ _ _ _ _ μ _
    (G.comap b) hUG msg hm W hmW.aemeasurable κ' _ hκ d hd₀ hκMom U funs hU hfG
    (ae_of_all _ hU₀) (ae_of_all _ fun x i v => hfb i v (b x)) N.val N.property (by simp)
    D.M 1 K' (zero_le_one.trans D.M_ge_one) zero_le_one
    (integrable_finsetSum _ (fun i _ => hUi2 i)) (by simpa only [one_mul] using hEnergy) hKμ α hα
  have hn : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hs : (0 : ℝ) < s.val := Nat.cast_pos.mpr s.property
  let r := (s.val : ℝ) / (N.val * p.val : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrc : r ≤ c / N.val := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_right hsc hn.le]
  have htarget := optimized_bound hn (mul_pos (zero_lt_one.trans_le D.M_ge_one)
        (zero_lt_one.trans_le hd)) hk₀
    (by by_contra! h; nlinarith [mul_neg_of_neg_of_pos h hp]) hrc
    (integral_nonneg fun _ => abs_nonneg _) hcompare
    (by
      simp only [Z, mul_sub, mul_one] at *
      convert hTrunc using 1 <;> ring)
  let out (x : X) := |r * ∑ i : Fin N.val, envelope D p s i (y x) *
    (w i (y x) (hits P s F i (y x)) - 1) * f i (C x) (y x)|
  have hoM : Measurable out := by
    have hyG : Measurable[mX, G] y := by
      obtain ⟨hm, _⟩ := hy
      exact hm.mono le_rfl (background_le_completion P N s (scaleCutoff p D.T))
    have hhit i := (originalHits_disintegrates D p s F hF ν y hy i).1
    simp only [out, ← Real.norm_eq_abs]
    apply Measurable.norm
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    have hwm : @Measurable (Ω × (F → Bool)) ℝ (G.prod inferInstance) _ (fun t => w i t.1 t.2) := by
      have h := @measurable_from_prod_countable_right _ _ _ _ G _ _ _
        (fun t : (F → Bool) × Ω => w i t.2 t.1) (hwMeas i)
      exact h.comp measurable_swap
    have hfv : Measurable (fun x => f i (C x) (y x)) := by
      have h := @measurable_from_prod_countable_right _ _ _ _ G _ _ _
        (fun t : Code × Ω => f i t.1 t.2) (hf i)
      exact h.comp (hC.prodMk hyG)
    exact (((envelope_measurable D p s i).comp hyG).mul
      ((hwm.comp (hyG.prodMk (hhit i))).sub_const 1)).mul hfv
  have heq : (∫ x, out x ∂ν) =
      r * (∫ x, |∑ i, (Y i x - U i x) * funs i (msg x) x| ∂μ) := by
    rw [← hπ.map_eq, integral_map measurable_fst.aemeasurable hoM.aestronglyMeasurable,
      ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change |r * _| = r * |∑ i, (Y i x - U i x) * funs i (msg x) x|
    rw [abs_mul, abs_of_nonneg hr]
    simp only [Y, U, V, b, msg, funs, Function.comp_apply, mul_sub, mul_one]
  change (∫ x, out x ∂ν) ≤ _
  rw [heq]
  exact htarget

theorem sampling : samplingStatement := by
  intro Ω X mΩ mX P N D p s c F hF hps hsc hpr ν hν y hy d w hw k
  exact sampling_finite D p s c F hF hps hsc hpr ν y hy d w hw


private def rationalCuts (r : ℝ) (q : ℚ) : Bool := if r < (q : ℝ) then true else false

private theorem rationalCuts_injective : Injective rationalCuts := by
  intro x y he
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    have hq := congrFun he q
    simp [rationalCuts, hq₁, hq₂.not_gt] at hq
  · by_contra! h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    have hq := congrFun he q
    simp [rationalCuts, hq₁, hq₂.not_gt] at hq

private theorem rationalCuts_measurable : Measurable rationalCuts := by
  refine Measurable.of_eval fun q => ?_
  simpa only [rationalCuts] using
    (measurable_const.ite (measurableSet_Iio (a := (q : ℝ))) measurable_const :
      Measurable (fun x => if x < (q : ℝ) then true else false))

private theorem real_version {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : MeasurableSpace X) (v : X → ℝ) (hv : EventuallyMeasurable G (ae μ) v) :
    ∃ v₀ : X → ℝ, Measurable[G] v₀ ∧ v =ᵐ[μ] v₀ := by
  classical
  have he (q : ℚ) : ∃ A : Set X, MeasurableSet[G] A ∧ v ⁻¹' Iio (q : ℝ) =ᵐ[μ] A :=
    hv (measurableSet_Iio (a := (q : ℝ)))
  choose A hA hEq using he
  let encoded (x : X) (q : ℚ) := if x ∈ A q then true else false
  have hEncoded : Measurable[G] encoded := by
    refine @Measurable.of_eval X ℚ _ G _ encoded ?_
    intro q
    simpa only [encoded] using
      (measurable_const.ite (hA q) measurable_const :
        Measurable[G] (fun x => if x ∈ A q then true else false))
  have hEmb := rationalCuts_measurable.measurableEmbedding rationalCuts_injective
  obtain ⟨dec, hd, hdec⟩ := hEmb.exists_measurable_extend measurable_id (fun _ => inferInstance)
  refine ⟨dec ∘ encoded, hd.comp hEncoded, ?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with x hx
  have henc : encoded x = rationalCuts (v x) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simpa [encoded, rationalCuts] using (hx q).symm
  change v x = dec (encoded x)
  rw [henc]
  exact (congrFun hdec (v x)).symm

private theorem shared_real {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : MeasurableSpace Y) (y z : X → Y)
    (h : ∀ S : Set Y, MeasurableSet[G] S → (y ⁻¹' S) =ᵐ[μ] (z ⁻¹' S))
    (f : Y → ℝ) (hf : Measurable[G] f) :
    (f ∘ y) =ᵐ[μ] (f ∘ z) := by
  have hh (q : ℚ) := h (f ⁻¹' Iio (q : ℝ)) (hf measurableSet_Iio)
  filter_upwards [ae_all_iff.mpr hh] with x hx
  apply rationalCuts_injective
  funext q
  apply Bool.eq_iff_iff.mpr
  simpa [rationalCuts] using hx q

private theorem rowWord_bound (D : Block P N) (O : Observable P) (p s : ℕ+) (x : Ω)
    (i : Fin (N.val * p.val)) : |rowWord D O p s x i| ≤ 1 := by
  unfold rowWord
  split
  · rw [abs_mul, show |O.χ s| = 1 from by rcases O.sign s with h | h <;> simp [h], one_mul]
    exact D.bounded_B _ _
  · simp

open private descend_preserving downstairs_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent

private theorem rowMessage_nullMeasurable (D : Block P N) (p s : ℕ+) (hps : p.val ≤ s.val) :
    NullMeasurable (rowMessage D s) (P.M (scaleCutoff p D.T)) := by
  have hC : NullMeasurable D.C (P.M D.T) := fun _ h => (D.measurable_C h).mono_ac
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData _)
  exact hC.comp_quasiMeasurePreserving
    ((descend_preserving D p s).quasiMeasurePreserving.mono_right (downstairs_le D p s hps))

private theorem realEntropy_pair_le {X A B : Type*} [mX : MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [Fintype A] [Fintype B] (μ : Measure X) [IsProbabilityMeasure μ] (G : MeasurableSpace X)
    (hG : G ≤ mX) (f : X → A) (g : X → B)
    (hf : Measurable[mX] f) (hg : Measurable[mX] g) :
    @ApEntropyDefsSpec.conditionalEntropyReal _ X mX μ G (fun x => (f x, g x)) ≤
      @ApEntropyDefsSpec.conditionalEntropyReal _ X mX μ G f +
        @ApEntropyDefsSpec.conditionalEntropyReal _ X mX μ G g := by
  letI : MeasurableSpace X := mX
  have ha := OrdinaryV89.conditionalEntropy_ne_top_of_finite μ G f
  have hb := OrdinaryV89.conditionalEntropy_ne_top_of_finite μ G g
  have ht := ApEntropy.conditionalSubadditivity μ hG hf hg
  unfold ApEntropyDefsSpec.conditionalEntropyReal
  rw [← ENNReal.toReal_add ha hb]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) ht

private def clipLetter (x : ℝ) := max (-1) (min x 1)

private theorem clipLetter_bound (x : ℝ) : |clipLetter x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩

private theorem clipLetter_eq {x : ℝ} (hx : |x| ≤ 1) : clipLetter x = x := by
  rcases abs_le.mp hx with ⟨hl, hr⟩
  simp [clipLetter, min_eq_left hr, max_eq_right hl]

private theorem rowDecoder (D : Block P N) (O : Observable P) (p s : ℕ+)
    (hps : p.val ≤ s.val) :
    ∃ dec : Fin (N.val * p.val) → Fin D.alphabetSize → Ω → ℝ,
      (∀ i v, Measurable[background P N s] (dec i v)) ∧
      (∀ i v x, |dec i v x| ≤ 1) ∧
      ∀ᵐ x ∂P.M (scaleCutoff p D.T), ∀ i, dec i (rowMessage D s x) x = rowWord D O p s x i := by
  classical
  let G := background P N s
  let H := CodingTransportSpec.withObservation G (@rowMessage Ω mΩ P N D s)
  letI : MeasurableSpace Ω := mΩ
  have hv (i : Fin (N.val * p.val)) :
      EventuallyMeasurable H (ae (P.M (scaleCutoff p D.T))) (fun x => rowWord D O p s x i) :=
    (measurable_pi_apply i).comp_eventuallyMeasurable (CodingDescent.readable D p s O hps)
  choose h hm he using fun i => real_version (P.M (scaleCutoff p D.T)) H _ (hv i)
  let j (x : Ω) := (x, rowMessage D s x)
  have hH : (MeasurableSpace.prod G (inferInstanceAs (MeasurableSpace (Fin D.alphabetSize)))).comap j = H := by
    rw [MeasurableSpace.comap_prodMk]
    change G.comap id ⊔ _ = H
    rw [MeasurableSpace.comap_id]
    rfl
  have hd (i) : ∃ v : Ω × Fin D.alphabetSize → ℝ,
      @Measurable _ _ (G.prod inferInstance) _ v ∧ h i = v ∘ j := by
    exact @Measurable.exists_eq_measurable_comp Ω (Ω × Fin D.alphabetSize) ℝ
      (G.prod inferInstance) j (h i) _ _ _ (hH.symm ▸ hm i)
  choose v hv' hvEq using hd
  let dec (i : Fin (N.val * p.val)) (a : Fin D.alphabetSize) (x : Ω) := clipLetter (v i (x,a))
  refine ⟨dec, fun i a => ?_, fun i a x => clipLetter_bound _, ?_⟩
  · have hmclip : Measurable clipLetter := (measurable_const.max (measurable_id.min measurable_const))
    exact hmclip.comp ((hv' i).comp measurable_prodMk_right)
  · filter_upwards [ae_all_iff.mpr he] with x hx i
    have hi : rowWord D O p s x i = v i (x, rowMessage D s x) :=
      (hx i).trans (congrFun (hvEq i) x)
    change clipLetter (v i (x, rowMessage D s x)) = _
    rw [← hi, clipLetter_eq (rowWord_bound D O p s x i)]


theorem pairedSampling : pairStatement := by
  classical
  intro Ω X mΩ mX P N D O p s c F hF hps hsc hpr ν hν y₁ y₂ hy₁ hy₂ hShared d w hw
  let t := scaleCutoff p D.T
  let μ := P.M t
  let mc : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))
  let G := @background Ω mΩ P N s
  letI : MeasurableSpace Ω := mΩ
  let μc : @Measure Ω mc := sampleMeasure D p
  haveI : IsProbabilityMeasure μ := P.probability _
  have hμc : @IsProbabilityMeasure Ω mc μc := by
    constructor
    exact (Measure.completion_apply μ Set.univ).trans measure_univ
  have hG : G ≤ mc := background_le_completion P N s t
  have hyG₁ : Measurable[mX, G] y₁ := by
    obtain ⟨hm, _⟩ := hy₁
    exact hm.mono le_rfl hG
  let C₀ := rowMessage D s
  let C₁ := C₀ ∘ y₁
  let C₂ := C₀ ∘ y₂
  let C (x : X) := (C₁ x, C₂ x)
  have hC₀ : @Measurable Ω (Fin D.alphabetSize) mc _ C₀ := rowMessage_nullMeasurable D p s hps
  have hC₁ : Measurable C₁ := by
    obtain ⟨hm, _⟩ := hy₁
    exact hC₀.comp hm
  have hC₂ : Measurable C₂ := by
    obtain ⟨hm, _⟩ := hy₂
    exact hC₀.comp hm
  have hC : Measurable C := hC₁.prodMk hC₂
  have hEntropy : @ApEntropyDefsSpec.conditionalEntropyReal _ Ω mc μc G C₀ ≤ c * messageEntropy D :=
    CodingDescent.entropy D p s c hps hsc
  have h₁ : ApEntropyDefsSpec.conditionalEntropyReal ν (G.comap y₁) C₁ ≤ c * messageEntropy D :=
    (@entropy_pullback X Ω _ mX mc _ _ _ ν _ μc hμc y₁ hy₁ G hG C₀ hC₀).trans_le hEntropy
  have h₂ : ApEntropyDefsSpec.conditionalEntropyReal ν (G.comap y₁) C₂ ≤ c * messageEntropy D :=
    (@entropy_shared X Ω _ mX mc _ _ _ ν _ μc hμc y₁ y₂ hy₁ hy₂ G hG hShared C₀ hC₀).trans_le
      hEntropy
  have hK : ApEntropyDefsSpec.conditionalEntropyReal ν (G.comap y₁) C ≤ 2 * c * messageEntropy D :=
    (realEntropy_pair_le ν (G.comap y₁) hyG₁.comap_le C₁ C₂ hC₁ hC₂).trans (by linarith)
  obtain ⟨dec, hdec, hdecB, hdecEq⟩ := rowDecoder D O p s hps
  let f (i : Fin N.val) (v : Fin D.alphabetSize × Fin D.alphabetSize) (x : Ω) :=
    if hi : offset P s i x < N.val * p.val then
      let j : Fin (N.val * p.val) := ⟨offset P s i x, hi⟩
      |dec j v.1 x - dec j v.2 x|
    else 0
  have hf (i v) : Measurable[G] (f i v) := by
    let atOffset (j : ℕ) (x : Ω) :=
      if hi : j < N.val * p.val then |dec ⟨j, hi⟩ v.1 x - dec ⟨j, hi⟩ v.2 x| else 0
    have ha (j : ℕ) : Measurable[G] (atOffset j) := by
      by_cases hi : j < N.val * p.val
      · let j' : Fin (N.val * p.val) := ⟨j, hi⟩
        have h : Measurable[G] (fun x => ‖dec j' v.1 x - dec j' v.2 x‖) :=
          @Measurable.norm ℝ Ω _ _ _ G _ (@Measurable.sub ℝ Ω _ _ G _ _ _
            (hdec j' v.1) (hdec j' v.2))
        simpa only [atOffset, dite_eq_left hi, ← Real.norm_eq_abs] using h
      · simp [atOffset, hi, measurable_const]
    have hma : @Measurable (ℕ × Ω) ℝ (MeasurableSpace.prod inferInstance G) _
        (fun j => atOffset j.1 j.2) :=
      @measurable_from_prod_countable_right _ _ _ _ G _ _ _ _ ha
    exact hma.comp ((offset_measurable P s i).prodMk (measurable_id'' le_rfl))
  have hfb (i v x) : |f i v x| ≤ 2 := by
    dsimp only [f]
    split
    · rw [abs_abs]
      exact (abs_sub _ _).trans (by linarith [hdecB ⟨_, ‹_›⟩ v.1 x, hdecB ⟨_, ‹_›⟩ v.2 x])
    · norm_num
  have hbound := sampling_finite D p s c F hF hps hsc hpr ν y₁ hy₁ d w hw C hC f hf hfb _ hK
  have hSame : ∀ᵐ x ∂ν, ∀ j a, dec j a (y₁ x) = dec j a (y₂ x) := by
    have hh (j) (a) := shared_real ν G y₁ y₂ hShared (dec j a) (hdec j a)
    exact ae_all_iff.mpr fun j => ae_all_iff.mpr fun a => hh j a
  have hProj (y : X → Ω) (hy : @MeasurePreserving X Ω mX mc y ν μc) :
      MeasurePreserving y ν μ := by
    exact (measurePreserving_uncomplete μ).comp hy
  have hEq₁ := (hProj y₁ hy₁).quasiMeasurePreserving.ae hdecEq
  have hEq₂ := (hProj y₂ hy₂).quasiMeasurePreserving.ae hdecEq
  refine le_trans (le_of_eq ?_) hbound
  apply integral_congr_ae
  filter_upwards [hSame, hEq₁, hEq₂] with x hx hx₁ hx₂
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : offset P s i (y₁ x) < N.val * p.val
  · dsimp only [f]
    rw [dite_eq_left hi, dite_eq_left hi]
    congr 1
    change |rowWord D O p s (y₁ x) _ - rowWord D O p s (y₂ x) _| =
      |dec _ (C₁ x) (y₁ x) - dec _ (C₂ x) (y₁ x)|
    have hl₁ (j) : dec j (C₁ x) (y₁ x) = rowWord D O p s (y₁ x) j := hx₁ j
    have hl₂ (j) : dec j (C₂ x) (y₂ x) = rowWord D O p s (y₂ x) j := hx₂ j
    rw [hl₁, hx _ (C₂ x), hl₂]
  · simp [hi, f]

end
end OrdinaryV89.CodingSample
