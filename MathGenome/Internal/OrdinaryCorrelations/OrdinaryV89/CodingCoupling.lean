import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCoupling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApKernels
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingCoupling

open OrdinaryV89.CodingCoupling.Specs
open ApDisintegration.Specs (UniformDomain uniform Disintegrates)
open LocalUniformity.Compatible (haar residue valuation)
open Classical

noncomputable section

private theorem sum_residual {A : Type*} (u : PMF A) (f : A → ℝ≥0∞)
    (hf : ∀ a, f a ≤ u a) :
    (∑' a : A, (u a - f a : ℝ≥0∞)) = 1 - ∑' a : A, f a := by
  have hb : (∑' a : A, f a) ≤ 1 := by
    simpa only [PMF.tsum_coe] using ENNReal.tsum_le_tsum hf
  apply ENNReal.eq_sub_of_add_eq (hb.trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.tsum_add]
  simp only [tsub_add_cancel_of_le (hf _), PMF.tsum_coe]

private def couplingResidual {A : Type*} (u v : PMF A) : ℝ≥0∞ :=
  1 - ∑' b : A, min (u b) (v b)

private def couplingMass {A : Type*} (u v : PMF A) (a b : A) : ℝ≥0∞ :=
  let R := couplingResidual u v
  (if a = b then min (u a) (v a) else 0) +
    (if R = 0 then 0 else (u a - min (u a) (v a)) * (v b - min (u b) (v b)) / R)

private theorem sum_coupling_row {A : Type*} (u v : PMF A) (a : A) :
    (∑' b : A, couplingMass u v a b) = u a := by
  let c : A → ℝ≥0∞ := fun b => min (u b) (v b)
  let R : ℝ≥0∞ := 1 - ∑' b, c b
  change (∑' b : A, ((if a = b then c a else 0) +
      (if R = 0 then 0 else (u a - c a) * (v b - c b) / R) : ℝ≥0∞)) = u a
  have hu : (∑' b : A, (u b - c b)) = R := sum_residual u c (fun _ => min_le_left ..)
  have hv : (∑' b : A, (v b - c b)) = R := sum_residual v c (fun _ => min_le_right ..)
  have hdiag : (∑' b, if a = b then c a else 0) = c a := by
    simp [eq_comm (a := a)]
  rw [ENNReal.tsum_add, hdiag]
  by_cases hR : R = 0
  · have hle : u a - c a ≤ 0 := by
      rw [← hR, ← hu]
      exact ENNReal.le_tsum (f := fun b => u b - c b) a
    simpa [hR] using (le_antisymm (min_le_left (u a) (v a))
      (tsub_eq_zero_iff_le.mp (le_antisymm hle bot_le)) : c a = u a)
  · have htop : R ≠ ∞ := ((tsub_le_self : R ≤ 1).trans_lt ENNReal.one_lt_top).ne
    simp only [ite_eq_right hR, div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hv]
    rw [mul_assoc, ENNReal.mul_inv_cancel hR htop, mul_one, add_comm, tsub_add_cancel_of_le (min_le_left ..)]

theorem maximalCoupling : MaximalCoupling := by
  intro A _ u v
  let c : A → ℝ≥0∞ := fun a => min (u a) (v a)
  let R : ℝ≥0∞ := 1 - ∑' a, c a
  let w : A × A → ℝ≥0∞ := fun (a, b) => (if a = b then c a else 0) +
    (if R = 0 then 0 else (u a - c a) * (v b - c b) / R)
  have hrow (a : A) : ∑' b, w (a, b) = u a := sum_coupling_row u v a
  have hcol (b : A) : ∑' a, w (a, b) = v b := by
    have hswap (a : A) : w (a, b) = couplingMass v u b a := by
      have hres : R = couplingResidual v u := by
        unfold couplingResidual R c
        simp only [min_comm (α := ℝ≥0∞) (a := u _)]
      by_cases h : a = b
      · subst b
        simp [w, c, couplingMass, hres, min_comm, mul_comm]
      · simp [w, c, couplingMass, hres, h, Ne.symm h, min_comm, mul_comm]
    simpa only [hswap] using sum_coupling_row v u b
  have htotal : ∑' x, w x = 1 := by
    rw [ENNReal.tsum_prod', tsum_congr hrow, PMF.tsum_coe]
  let W : PMF (A × A) := ⟨w, ENNReal.summable.hasSum_iff.mpr htotal⟩
  have hself (a : A) : w (a, a) = c a := by
    rcases le_total (u a) (v a) with h | h
    · simp [w, c, min_eq_left h]
    · simp [w, c, min_eq_right h]
  refine ⟨W, ?_, ?_, fun _ _ => rfl, ?_⟩
  · ext a
    rw [PMF.map_apply, ENNReal.tsum_prod']
    have hterm (a' b : A) :
        (if a = (a', b).1 then W (a', b) else 0) =
        (if a = a' then w (a, b) else 0) := by
      by_cases h : a = a'
      · subst a'; simp only [ite_true]; rfl
      · simp [h]
    simp only [hterm]
    rw [ENNReal.tsum_comm]
    simp [hrow]
  · ext b
    rw [PMF.map_apply, ENNReal.tsum_prod']
    have hterm (a b' : A) :
        (if b = (a, b').2 then W (a, b') else 0) =
        (if b = b' then w (a, b) else 0) := by
      by_cases h : b = b'
      · subst b'; simp only [ite_true]; rfl
      · simp [h]
    simp only [hterm]
    simpa using hcol b
  · change (∑' x : A × A, if x.1 ≠ x.2 then w x else 0) = R
    have hd : (∑' x : A × A, if x.1 = x.2 then w x else 0) = ∑' a, c a := by
      rw [ENNReal.tsum_prod']
      congr with a
      have hterm (b : A) : (if (a, b).1 = (a, b).2 then w (a, b) else 0) =
          (if a = b then c a else 0) := by
        by_cases h : a = b <;> simp_all
      simp only [hterm]
      simp [eq_comm (a := a)]
    apply ENNReal.eq_sub_of_add_eq
    · rw [← hd]
      exact ((ENNReal.tsum_le_tsum fun x => by split <;> simp : _ ≤ ∑' x, w x).trans_lt
        (htotal ▸ ENNReal.one_lt_top)).ne
    · rw [← hd, ← ENNReal.tsum_add, ← htotal]
      congr with x
      by_cases h : x.1 = x.2 <;> simp [h]

theorem affineDistinct : AffineDistinct := by
  intro p r start step hr hs i j hij
  change (↑(start + step * (i.val : ℤ)) : ZMod p.val) =
    (↑(start + step * (j.val : ℤ)) : ZMod p.val) at hij
  let : Fact p.val.Prime := ⟨p.property⟩
  have h := (mul_left_cancel₀ hs (add_left_cancel (by push_cast at hij; exact hij)) :
    (i.val : ZMod p.val) = (j.val : ZMod p.val))
  exact Fin.ext (by simpa [ZMod.val_natCast_of_lt (i.isLt.trans_le hr),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hr)] using congrArg ZMod.val h)

private theorem measurable_valuation (p : Nat.Primes) : Measurable (valuation p.val) := by
  have htail (n : ℕ) :
      MeasurableSet {x : PrimeIntegers p | (n : Valuation) ≤ valuation p.val x} := by
    convert (measurableSet_singleton (0 : ZMod (p.val ^ n))).preimage
      (LocalUniformity.Compatible.Results.residue_continuous p.val n).measurable using 1
    ext x
    exact ApPadic.valuationResidue p.val x n
  suffices h : ∀ v, MeasurableSet (valuation p.val ⁻¹' {v}) by
    intro s _
    rw [show valuation p.val ⁻¹' s = ⋃ v : s, valuation p.val ⁻¹' {v.val} by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_singleton_iff, Subtype.exists]
      exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨v, hv, he⟩ => he.symm ▸ hv⟩]
    exact MeasurableSet.iUnion fun v => h v
  intro v
  induction v using WithTop.recTopCoe with
  | top =>
    convert MeasurableSet.iInter htail using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h n
      simp [h]
    · intro h
      cases hx : valuation p.val x using WithTop.recTopCoe with
      | top => rfl
      | coe k =>
        have hk := h (k + 1).toNat
        rw [hx] at hk
        norm_cast at hk
        omega
  | coe k =>
    have hnonneg (x : PrimeIntegers p) : (0 : Valuation) ≤ valuation p.val x := by
      exact (ApPadic.valuationResidue p.val x 0).mpr (by exact @Subsingleton.elim (ZMod 1) inferInstance _ _)
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      convert (htail n).diff (htail (n + 1)) using 1
      ext x
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
      cases hy : valuation p.val x using WithTop.recTopCoe with
      | top => simp
      | coe j => norm_cast; omega
    · convert (MeasurableSet.empty : MeasurableSet (∅ : Set (PrimeIntegers p))) using 1
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      have hx := hnonneg x
      rw [h] at hx
      exact hk (by exact_mod_cast hx)

theorem hitProbability : HitProbability := by
  intro p
  have hh : Measurable isHit := measurable_of_countable _
  rw [Measure.map_apply hh (measurableSet_singleton true), valuationLaw,
    Measure.map_apply (measurable_valuation p) (hh (measurableSet_singleton true))]
  have he : valuation p.val ⁻¹' (isHit ⁻¹' {true}) = residue p.val 1 ⁻¹' {0} := by
    ext x
    simpa [isHit] using ApPadic.valuationResidue p.val x 1
  rw [he]
  simpa using ApPadic.cylinderMass p.val 1 0

private theorem sampleCoupling {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → A) (hf : Measurable f)
    (w : Measure (A × A)) [IsProbabilityMeasure w]
    (hw : w.map Prod.fst = μ.map f) :
    ∃ T : Z × UniformDomain → A, Measurable T ∧
      (μ.prod uniform).map (fun x => (f x.1, T x)) = w := by
  let κ := condDistrib Prod.snd Prod.fst w
  obtain ⟨hu, S, hS, _, hmap⟩ := ApDisintegration.uniformSampling κ
  let T : Z × UniformDomain → A := fun x => S (f x.1, x.2)
  let g : Z × UniformDomain → A × UniformDomain := Prod.map f id
  have hg : Measurable g := hf.prodMap measurable_id
  have hgmap : (μ.prod uniform).map g = (μ.map f).prod uniform := by
    simpa [g] using (Measure.map_prod_map μ uniform hf measurable_id).symm
  have heq : (fun x : Z × UniformDomain => (f x.1, T x)) =
      (fun y : A × UniformDomain => (y.1, S y)) ∘ g := rfl
  refine ⟨T, hS.comp hg, ?_⟩
  rw [heq, ← Measure.map_map (measurable_fst.prodMk hS) hg, hgmap, hmap, ← hw]
  simpa [κ] using
    (compProd_map_condDistrib (μ := w) measurable_fst.aemeasurable measurable_snd.aemeasurable)

private theorem rowValuations_measurable {r : ℕ} (p : Nat.Primes) (a : Fin r → ℤ) :
    Measurable (rowValuations p a) := by
  exact Measurable.of_eval fun i =>
    (measurable_valuation p).comp (measurable_id.add measurable_const)

private theorem oneValuationLaw {r : ℕ} (p : Nat.Primes) (a : Fin r → ℤ) (i : Fin r) :
    (haar p.val).map (fun z => rowValuations p a z i) = valuationLaw p := by
  unfold valuationLaw
  have ht : Measurable (fun z : PrimeIntegers p => z + (a i : PrimeIntegers p)) :=
    measurable_id.add measurable_const
  change (haar p.val).map (valuation p.val ∘ _) = _
  rw [← Measure.map_map (measurable_valuation p) ht]
  congr 1
  simpa only [add_comm] using ApPadic.haarTranslation p.val (a i : PrimeIntegers p)

private theorem nonneg_valuation (p : Nat.Primes) (x : PrimeIntegers p) :
    (0 : Valuation) ≤ valuation p.val x :=
  (ApPadic.valuationResidue p.val x 0).mpr (by exact @Subsingleton.elim (ZMod 1) inferInstance _ _)

private theorem row_ne_zero_iff {r : ℕ} (p : Nat.Primes) (a : Fin r → ℤ)
    (z : PrimeIntegers p) (i : Fin r) :
    rowValuations p a z i ≠ 0 ↔ residue p.val 1 (z + (a i : PrimeIntegers p)) = 0 := by
  rw [← ApPadic.valuationResidue p.val _ 1]
  change valuation p.val _ ≠ 0 ↔ (1 : Valuation) ≤ valuation p.val _
  have hn := nonneg_valuation p (z + (a i : PrimeIntegers p))
  cases hv : valuation p.val (z + (a i : PrimeIntegers p)) using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [hv] at hn
    norm_cast at hn ⊢
    omega

private theorem row_hit_unique {r : ℕ} (p : Nat.Primes) (a : Fin r → ℤ)
    (ha : DistinctResidues p a) {z : PrimeIntegers p} {i j : Fin r}
    (hi : rowValuations p a z i ≠ 0) (hj : rowValuations p a z j ≠ 0) : i = j := by
  rw [row_ne_zero_iff, map_add, map_intCast] at hi hj
  apply ha
  let e := ZMod.ringEquivCongr (pow_one p.val)
  simpa [e, ZMod.ringEquivCongr_intCast] using congrArg e (add_left_cancel (hi.trans hj.symm))

private theorem valuationLaw_nonzero (p : Nat.Primes) :
    valuationLaw p ({0}ᶜ) = (p.val : ℝ≥0∞)⁻¹ := by
  have h := hitProbability p
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at h
  rw [← h, valuationLaw, Measure.map_apply (measurable_valuation p) (measurableSet_singleton _).compl,
    Measure.map_apply (measurable_valuation p) ((measurable_of_countable isHit) (measurableSet_singleton _))]
  congr 1
  ext z
  change (valuation p.val z ≠ 0) ↔ isHit (valuation p.val z) = true
  rw [isHit, decide_eq_true_eq]
  exact (by simpa [rowValuations] using row_ne_zero_iff p (fun _ : Fin 1 => 0) z 0 :
    valuation p.val z ≠ 0 ↔ residue p.val 1 z = 0).trans
    (by simpa using (ApPadic.valuationResidue p.val z 1).symm)


private theorem bernoulli_bound {q : ℝ≥0∞} (hq : q ≤ 1) (r : ℕ) :
    1 ≤ (1 - q)^r + (r : ℝ≥0∞) * q := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : (1 - q)^r ≤ 1 := pow_le_one₀ bot_le tsub_le_self
    have he := congrArg (fun t : ℝ≥0∞ => (1 - q)^r * t) (tsub_add_cancel_of_le hq)
    simp only [mul_add, mul_one, ← pow_succ] at he
    calc
      1 ≤ (1 - q)^r + (r : ℝ≥0∞) * q := ih
      _ ≤ (1 - q)^(r+1) + q + (r : ℝ≥0∞) * q := by
        conv_lhs => rw [← he]
        have hh : (1 - q)^r * q ≤ q := by
          calc
            _ ≤ 1 * q := by gcongr
            _ = _ := one_mul _
        gcongr
      _ = (1 - q)^(r+1) + ((r+1 : ℕ) : ℝ≥0∞) * q := by push_cast; ring

private theorem rowLaw_overlap_bound {r : ℕ} (p : Nat.Primes) (a : Fin r → ℤ)
    (ha : DistinctResidues p a) :
    let := ApPadic.haarProbability p.val
    let : IsProbabilityMeasure (valuationLaw p) := by unfold valuationLaw; infer_instance
    let : IsProbabilityMeasure ((haar p.val).map (rowValuations p a)) :=
      by infer_instance
    let u := ((haar p.val).map (rowValuations p a)).toPMF
    let v := (Measure.pi fun _ : Fin r => valuationLaw p).toPMF
    1 - ∑' w, min (u w) (v w) ≤ errorBound r p := by
  dsimp only
  let := ApPadic.haarProbability p.val
  let : IsProbabilityMeasure (valuationLaw p) := by unfold valuationLaw; infer_instance
  let γ := (haar p.val).map (rowValuations p a)
  let : IsProbabilityMeasure γ := by unfold γ; infer_instance
  let u := γ.toPMF
  let v := (Measure.pi fun _ : Fin r => valuationLaw p).toPMF
  let q : ℝ≥0∞ := (p.val : ℝ≥0∞)⁻¹
  let d : ℝ≥0∞ := 1 - q
  let zeroRow : Fin r → Valuation := fun _ => 0
  have hz : valuationLaw p {0} = d := by
    have h := measure_compl (μ := valuationLaw p) (measurableSet_singleton (0 : Valuation)).compl
      (measure_ne_top _ _)
    simpa [d, q, valuationLaw_nonzero] using h
  have hq : q ≤ 1 := by
    unfold q
    rw [← valuationLaw_nonzero p]
    exact prob_le_one
  let H := fun i : Fin r => {x : PrimeIntegers p | rowValuations p a x i ≠ 0}
  have hiMeas (i : Fin r) : MeasurableSet (H i) :=
    ((measurableSet_singleton (0 : Valuation)).compl).preimage
      ((measurable_pi_apply i).comp (rowValuations_measurable p a))
  have hiMass (i : Fin r) : haar p.val (H i) = q := by
    unfold q
    have hm : Measurable (fun x => rowValuations p a x i) :=
      (measurable_pi_apply i).comp (rowValuations_measurable p a)
    rw [← valuationLaw_nonzero p, ← oneValuationLaw p a i,
      Measure.map_apply hm (measurableSet_singleton _).compl]
    rfl
  have hUnion : γ {zeroRow}ᶜ = (r : ℝ≥0∞) * q := by
    rw [Measure.map_apply (rowValuations_measurable p a) (measurableSet_singleton _).compl]
    have he : rowValuations p a ⁻¹' {zeroRow}ᶜ = ⋃ i, H i := by
      ext x
      simp [H, zeroRow, funext_iff]
    rw [he, measure_iUnion ?_ hiMeas]
    · simp [hiMass, tsum_fintype, nsmul_eq_mul]
    · intro i j hij
      exact Set.disjoint_left.mpr fun _ hi hj => hij (row_hit_unique p a ha hi hj)
  have huZero : u zeroRow = 1 - (r : ℝ≥0∞) * q := by
    change γ {zeroRow} = _
    simpa [hUnion] using measure_compl (μ := γ)
      (measurableSet_singleton zeroRow).compl (measure_ne_top γ _)
  have hvZero : v zeroRow = d^r := by
    change Measure.pi (fun _ : Fin r => valuationLaw p) {zeroRow} = _
    simp [zeroRow, hz]
  have hZero : u zeroRow ≤ v zeroRow := by
    rw [huZero, hvZero, tsub_le_iff_right]
    exact bernoulli_bound hq r
  have hNonzero (w : Fin r → Valuation) (hw : w ≠ zeroRow) :
      u w * d^(r-1) ≤ v w := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by simpa [zeroRow, funext_iff] using hw
    by_cases hm : ∃ j, j ≠ i ∧ w j ≠ 0
    · obtain ⟨j, hj, hj'⟩ := hm
      have hEmpty : rowValuations p a ⁻¹' {w} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have he : rowValuations p a x = w := hx
        exact hj (row_hit_unique p a ha (he.symm ▸ hj') (he.symm ▸ hi))
      change γ {w} * d^(r-1) ≤ _
      rw [Measure.map_apply (rowValuations_measurable p a) (measurableSet_singleton _), hEmpty,
        measure_empty, zero_mul]
      exact bot_le
    · have hj (j : Fin r) (hne : j ≠ i) : w j = 0 := by
        by_contra hc
        exact hm ⟨j, hne, hc⟩
      have hEq : rowValuations p a ⁻¹' {w} =
          (fun x => rowValuations p a x i) ⁻¹' {w i} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff]
        refine ⟨fun h => congrFun h i, fun h => funext fun j => ?_⟩
        by_cases hj' : j = i
        · simpa [hj'] using h
        · rw [hj j hj']
          by_contra hne
          exact hj' (row_hit_unique p a ha hne (h.symm ▸ hi))
      have hu : u w = valuationLaw p {w i} := by
        change γ {w} = _
        have hm : Measurable (fun x => rowValuations p a x i) :=
          (measurable_pi_apply i).comp (rowValuations_measurable p a)
        rw [Measure.map_apply (rowValuations_measurable p a) (measurableSet_singleton _), hEq,
          ← Measure.map_apply hm (measurableSet_singleton _), oneValuationLaw]
      change u w * d^(r-1) ≤ Measure.pi (fun _ : Fin r => valuationLaw p) {w}
      rw [Measure.pi_singleton, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hu]
      have hre : (∏ j ∈ Finset.univ.erase i, valuationLaw p {w j}) = d^(r-1) := by
        calc
          _ = ∏ _j ∈ Finset.univ.erase i, d :=
            Finset.prod_congr rfl (fun j h => by rw [hj j (Finset.ne_of_mem_erase h), hz])
          _ = _ := by simp
      rw [hre]
  have hd : d ≤ 1 := tsub_le_self
  have hdp : d^(r-1) ≤ 1 := pow_le_one₀ bot_le hd
  have hdiff : 1 - d^(r-1) ≤ (r : ℝ≥0∞) * q := by
    rw [tsub_le_iff_right]
    apply (bernoulli_bound hq (r-1)).trans
    rw [add_comm ((r : ℝ≥0∞) * q)]
    gcongr
    exact_mod_cast Nat.sub_le r 1
  change 1 - ∑' w, min (u w) (v w) ≤ _
  rw [← sum_residual u _ (fun _ => min_le_left ..)]
  calc
    _ ≤ ∑' w, (if w ≠ zeroRow then u w else 0) * ((r : ℝ≥0∞) * q) := by
      apply ENNReal.tsum_le_tsum
      intro w
      by_cases hw : w = zeroRow
      · subst w
        simp [min_eq_left hZero]
      · simp only [ite_eq_left hw]
        have hm : u w * d^(r-1) ≤ min (u w) (v w) :=
          le_min (by calc
            _ ≤ u w * 1 := by gcongr
            _ = _ := mul_one _) (hNonzero w hw)
        calc
          _ ≤ u w - u w * d^(r-1) := tsub_le_tsub_left hm _
          _ = u w * (1 - d^(r-1)) := by
            rw [ENNReal.mul_sub (fun _ _ => u.apply_ne_top _), mul_one]
          _ ≤ _ := by gcongr
    _ = errorBound r p := by
      rw [ENNReal.tsum_mul_right]
      have hs : (∑' w, if w ≠ zeroRow then u w else 0) = γ {zeroRow}ᶜ := by
        rw [← Measure.toPMF_toMeasure γ, PMF.toMeasure_apply (γ.toPMF) (measurableSet_singleton _).compl]
        congr with w
        simp [Set.indicator, u]
      rw [hs, hUnion]
      unfold errorBound q
      ring


theorem primeSampling : PrimeSampling := by
  obtain ⟨hu, _⟩ := ApDisintegration.uniformSampling
    (Kernel.const Unit (Measure.dirac ()))
  refine ⟨hu, ?_⟩
  intro p r
  let : IsProbabilityMeasure (haar p.val) := ApPadic.haarProbability p.val
  let : IsProbabilityMeasure (valuationLaw p) := by unfold valuationLaw; infer_instance
  have hex (a : Fin r → ℤ) :
      ∃ T : PrimeIntegers p × UniformDomain → (Fin r → Valuation),
        Measurable T ∧ (DistinctResidues p a →
          ((haar p.val).prod uniform).map T = Measure.pi (fun _ : Fin r => valuationLaw p) ∧
          ((haar p.val).prod uniform) {z | T z ≠ rowValuations p a z.1} ≤ errorBound r p) := by
    by_cases ha : DistinctResidues p a
    · let f := rowValuations p a
      let μ := haar p.val
      let γ := μ.map f
      let ν := Measure.pi fun _ : Fin r => valuationLaw p
      let : IsProbabilityMeasure γ := by unfold γ μ; infer_instance
      let : IsProbabilityMeasure ν := by unfold ν; infer_instance
      obtain ⟨w, hw₁, hw₂, _, herror⟩ := maximalCoupling γ.toPMF ν.toPMF
      have hw (g : (Fin r → Valuation) × (Fin r → Valuation) → (Fin r → Valuation))
          (hg : Measurable g) (m : Measure (Fin r → Valuation)) [IsProbabilityMeasure m]
          (he : w.map g = m.toPMF) : w.toMeasure.map g = m := by
        rw [PMF.toMeasure_map g w hg, he, Measure.toPMF_toMeasure]
      obtain ⟨T, hT, hmap⟩ := sampleCoupling μ f (rowValuations_measurable p a)
        w.toMeasure (hw Prod.fst measurable_fst γ hw₁)
      let g : PrimeIntegers p × UniformDomain → (Fin r → Valuation) × (Fin r → Valuation) :=
        fun x => (f x.1, T x)
      have hg : Measurable g := ((rowValuations_measurable p a).comp measurable_fst).prodMk hT
      refine ⟨T, hT, fun _ => ⟨?_, ?_⟩⟩
      · change (μ.prod uniform).map (Prod.snd ∘ g) = ν
        rw [← Measure.map_map measurable_snd hg, hmap, hw Prod.snd measurable_snd ν hw₂]
      · let D : Set ((Fin r → Valuation) × (Fin r → Valuation)) := {x | x.1 ≠ x.2}
        have hD : MeasurableSet D := (measurableSet_eq_fun measurable_fst measurable_snd).compl
        have heq : w.toMeasure D = _ := PMF.toMeasure_apply w hD
        have hDpre : {z : PrimeIntegers p × UniformDomain | T z ≠ rowValuations p a z.1} =
            g ⁻¹' D := by ext z; exact ne_comm
        rw [hDpre]
        change (μ.prod uniform) (g ⁻¹' D) ≤ _
        rw [← Measure.map_apply hg hD, hmap, heq]
        refine le_trans ?_ (rowLaw_overlap_bound p a ha)
        apply le_of_eq
        refine Eq.trans ?_ herror
        congr with x
        by_cases hx : x.1 ≠ x.2 <;> simp [D, Set.indicator, hx]
    · exact ⟨fun _ _ => 0, measurable_const, fun h => (ha h).elim⟩
  choose T hT hprop using hex
  exact ⟨fun x => T x.1 x.2, measurable_from_prod_countable_right hT, hprop⟩


private theorem pairProduct {I : Type*} [Fintype I] {A C : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (C i)]
    (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (C i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving
      (fun z : (∀ i, A i) × (∀ i, C i) => fun i => (z.1 i, z.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  let e : (∀ i, A i × C i) ≃ᵐ ((∀ i, A i) × (∀ i, C i)) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun z => funext fun i => Prod.eta _
      right_inv := fun _ => rfl
      measurable_toFun := (Measurable.of_eval fun i =>
        measurable_fst.comp (measurable_pi_apply i)).prodMk
          (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
      measurable_invFun := Measurable.of_eval fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd) }
  suffices h : MeasurePreserving e (Measure.pi fun i => (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) by exact h.symm e
  refine ⟨e.measurable, ?_⟩
  symm
  refine Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (Measure.FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (Measure.FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨_, ⟨s, _, rfl⟩, _, ⟨t, _, rfl⟩, rfl⟩
    rw [e.map_apply]
    have he : e ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi fun i => s i ×ˢ t i := by
      ext z
      simp [e, Set.mem_pi, forall_and]
    rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    simp [Measure.prod_prod, Finset.prod_mul_distrib]

theorem conditionalSampling : ConditionalSampling := by
  intro Ω X mΩ mX μ iμ B F r z a hB hz ha hdis hdistinct
  obtain ⟨hU, hs⟩ := primeSampling
  let (p : F) : IsProbabilityMeasure (haar p.val.val) := ApPadic.haarProbability p.val.val
  let (p : F) : IsProbabilityMeasure (valuationLaw p.val) := by unfold valuationLaw; infer_instance
  choose S hS hSp using fun p : F => hs p.val r
  let Z := (p : F) → PrimeIntegers p.val
  let R := F → UniformDomain
  let V := F → Fin r → Valuation
  let U : Measure R := Measure.pi fun _ : F => uniform
  let H : Measure Z := Measure.pi fun p : F => haar p.val.val
  let N : Measure V := Measure.pi fun p : F => Measure.pi fun _ : Fin r => valuationLaw p.val
  let P := μ.prod U
  let β := μ.map B
  let D : X × (Z × R) → V := fun x p => S p (a x.1, x.2.1 p, x.2.2 p)
  let J : Ω × R → X × (Z × R) := fun w => (B w.1, z w.1, w.2)
  have hD : Measurable D := Measurable.of_eval fun p =>
    (hS p).comp ((ha.comp measurable_fst).prodMk
      (((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply p).comp (measurable_snd.comp measurable_snd))))
  have hJ : Measurable J := hB.comp measurable_fst |>.prodMk
    ((hz.comp measurable_fst).prodMk measurable_snd)
  have hmap : P.map J = β.prod (H.prod U) := by
    let J₀ : Ω × R → (X × Z) × R := Prod.map (fun x => (B x, z x)) id
    have hJ₀ : Measurable J₀ := (hB.prodMk hz).prodMap measurable_id
    change P.map ((MeasurableEquiv.prodAssoc : (X × Z) × R ≃ᵐ X × (Z × R)) ∘ J₀) = _
    rw [← Measure.map_map (MeasurableEquiv.prodAssoc.measurable) hJ₀]
    have hm : P.map J₀ = (μ.map (fun x => (B x, z x))).prod U := by
      simpa [P, J₀] using (Measure.map_prod_map μ U (hB.prodMk hz) measurable_id).symm
    rw [hm, ← hdis, Measure.compProd_const]
    exact (measurePreserving_prodAssoc β H U).map_eq
  let μp : ∀ p : F, Measure (PrimeIntegers p.val) := fun p => haar p.val.val
  let νp : F → Measure UniformDomain := fun _ => uniform
  let M := Measure.pi fun p => (μp p).prod (νp p)
  let L : Z × R → ((p : F) → PrimeIntegers p.val × UniformDomain) :=
    fun x p => (x.1 p, x.2 p)
  have hL : MeasurePreserving L (H.prod U) M := pairProduct μp νp
  have hDlaw (b : X) (hb : ∀ p : F, DistinctResidues p.val (a b)) :
      (H.prod U).map (fun x => D (b, x)) = N := by
    let D₀ : ((p : F) → PrimeIntegers p.val × UniformDomain) → V :=
      fun x p => S p (a b, x p)
    have hD₀ : MeasurePreserving D₀ M N :=
      measurePreserving_pi _ _ fun p =>
        ⟨(hS p).comp measurable_prodMk_left, (hSp p (a b) (hb p)).1⟩
    exact (hD₀.comp hL).map_eq
  let Y := D ∘ J
  have hY := hD.comp hJ
  have hfst : P.map Prod.fst = μ := (measurePreserving_fst (μ := μ) (ν := U)).map_eq
  refine ⟨Y, hY, hfst, ?_, ?_⟩
  · unfold Disintegrates
    rw [← Measure.map_map hB measurable_fst, hfst, Measure.compProd_const]
    have heq : (fun w : Ω × R => ((B ∘ Prod.fst) w, Y w)) =
        (fun v : X × (Z × R) => (v.1, D v)) ∘ J := rfl
    rw [heq, ← Measure.map_map (measurable_fst.prodMk hD) hJ, hmap]
    apply Measure.ext_prod
    intro E G hE hG
    rw [Measure.prod_prod, Measure.map_apply (measurable_fst.prodMk hD) (hE.prod hG),
      Measure.prod_apply ((hE.prod hG).preimage (measurable_fst.prodMk hD))]
    have he : ∀ᵐ b ∂β, (H.prod U) (Prod.mk b ⁻¹'
        ((fun v : X × (Z × R) => (v.1, D v)) ⁻¹' (E ×ˢ G))) =
          E.indicator (fun _ => N G) b := by
      filter_upwards [hdistinct] with b hb
      by_cases hbE : b ∈ E
      · simp only [indicator_of_mem hbE]
        have hm : Measurable (fun x => D (b, x)) := hD.comp measurable_prodMk_left
        rw [← hDlaw b hb, Measure.map_apply hm hG]
        congr 1
        ext x
        simp [hbE]
      · simp [show Prod.mk b ⁻¹' ((fun v : X × (Z × R) => (v.1, D v)) ⁻¹'
            (E ×ˢ G)) = ∅ by ext x; simp [hbE], hbE]
    rw [lintegral_congr_ae he, lintegral_indicator_const hE, mul_comm]
  · intro E hE
    let A : X × (Z × R) → V := fun x p => rowValuations p.val (a x.1) (x.2.1 p)
    have hA : Measurable A := by
      apply Measurable.of_eval
      intro p
      let f : (Fin r → ℤ) × PrimeIntegers p.val → Fin r → Valuation :=
        fun v => rowValuations p.val v.1 v.2
      have hf : Measurable f :=
        measurable_from_prod_countable_right (fun a => rowValuations_measurable p.val a)
      exact hf.comp ((ha.comp measurable_fst).prodMk
        ((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd)))
    let G : Set (X × (Z × R)) := {x | x.1 ∈ E ∧ ∃ p : F, D x p ≠ A x p}
    have hG : MeasurableSet G := by
      have hg : G = Prod.fst ⁻¹' E ∩ ⋃ p : F, {x | D x p = A x p}ᶜ := by
        ext x
        simp [G]
      rw [hg]
      exact (hE.preimage measurable_fst).inter
        (MeasurableSet.iUnion fun p =>
          (measurableSet_eq_fun ((measurable_pi_apply p).comp hD)
            ((measurable_pi_apply p).comp hA)).compl)
    change P (J ⁻¹' G) ≤ _
    rw [← Measure.map_apply hJ hG, hmap, Measure.prod_apply hG]
    have hbnd : ∀ᵐ b ∂β, (H.prod U) (Prod.mk b ⁻¹' G) ≤
        E.indicator (fun _ => ∑ p : F, errorBound r p.val) b := by
      filter_upwards [hdistinct] with b hb
      by_cases hbE : b ∈ E
      · rw [indicator_of_mem hbE]
        let Zp := fun p : F =>
          {x : PrimeIntegers p.val × UniformDomain |
            S p (a b, x) ≠ rowValuations p.val (a b) x.1}
        have hZp (p : F) : MeasurableSet (Zp p) :=
          (measurableSet_eq_fun ((hS p).comp measurable_prodMk_left)
            ((rowValuations_measurable p.val (a b)).comp measurable_fst)).compl
        have he : Prod.mk b ⁻¹' G = ⋃ p : F, L ⁻¹' ((Function.eval p) ⁻¹' Zp p) := by
          ext x
          simp [G, A, D, Zp, L, hbE]
        rw [he]
        apply (measure_iUnion_le _).trans
        rw [tsum_fintype]
        apply Finset.sum_le_sum
        intro p _
        have h := (measurePreserving_eval (fun p => (μp p).prod (νp p)) p).comp hL
        rw [← Set.preimage_comp, ← Measure.map_apply h.measurable (hZp p), h.map_eq]
        exact (hSp p (a b) (hb p)).2
      · have he : Prod.mk b ⁻¹' G = ∅ := by ext x; simp [G, hbE]
        simp [he, hbE]
    exact (lintegral_mono_ae hbnd).trans_eq (by rw [lintegral_indicator_const hE, mul_comm])


/-- The exact hit law is obtained from the valuation law by applying the
hit indicator coordinatewise. The one-coordinate probability is
`hitProbability`. -/
theorem hitProductLaw (F : Finset Nat.Primes) (r : ℕ) :
    (Measure.pi fun p : F => Measure.pi fun _ : Fin r => valuationLaw p.val).map
        (fun v p i => isHit (v p i)) =
      Measure.pi fun p : F => Measure.pi fun _ : Fin r => (valuationLaw p.val).map isHit := by
  let (p : F) : IsProbabilityMeasure (haar p.val.val) := ApPadic.haarProbability p.val.val
  let (p : F) : IsProbabilityMeasure (valuationLaw p.val) := by unfold valuationLaw; infer_instance
  have hi : Measurable isHit := measurable_of_countable _
  have hp (p : F) :
      (Measure.pi fun _ : Fin r => valuationLaw p.val).map
        (fun v i => isHit (v i)) =
        Measure.pi fun _ : Fin r => (valuationLaw p.val).map isHit :=
    Measure.pi_map_pi fun _ => hi.aemeasurable
  have h := Measure.pi_map_pi
    (μ := fun p : F => Measure.pi fun _ : Fin r => valuationLaw p.val)
    (f := fun _ v i => isHit (v i))
    (fun _ => (Measurable.of_eval fun i => hi.comp (measurable_pi_apply i)).aemeasurable)
  simpa only [hp] using h

/-- The same extension couples the divisibility indicators. Their joint
conditional law is the product of the Bernoulli laws from `hitProbability`. -/
theorem conditionalHitSampling {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → X)
    (F : Finset Nat.Primes) (r : ℕ)
    (z : Ω → ((p : F) → PrimeIntegers p.val)) (a : X → (Fin r → ℤ))
    (hB : Measurable B) (hz : Measurable z) (ha : Measurable a)
    (hZ : Disintegrates μ B z
      (Kernel.const X (Measure.pi fun p : F => haar p.val.val)))
    (hDistinct : ∀ᵐ x ∂μ.map B, ∀ p : F, DistinctResidues p.val (a x)) :
    let P := μ.prod (Measure.pi fun _ : F => uniform)
    ∃ I : Ω × (F → UniformDomain) → (F → Fin r → Bool),
      Measurable I ∧ P.map Prod.fst = μ ∧
      Disintegrates P (B ∘ Prod.fst) I
        (Kernel.const X (Measure.pi fun p : F =>
          Measure.pi fun _ : Fin r => (valuationLaw p.val).map isHit)) ∧
      ∀ E : Set X, MeasurableSet E →
        P {w | B w.1 ∈ E ∧ ∃ (p : F) (i : Fin r),
          I w p i ≠ isHit (rowValuations p.val (a (B w.1)) (z w.1 p) i)} ≤
          (μ.map B) E * ∑ p : F, errorBound r p.val := by
  dsimp only
  obtain ⟨Y, hY, hfst, hDis, hBound⟩ := conditionalSampling μ B F r z a hB hz ha hZ hDistinct
  let H : (F → Fin r → Valuation) → (F → Fin r → Bool) := fun v p i => isHit (v p i)
  have hH : Measurable H := Measurable.of_eval fun p =>
    Measurable.of_eval fun i => (measurable_of_countable isHit).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply p))
  refine ⟨H ∘ Y, hH.comp hY, hfst, ?_, ?_⟩
  · let N := Measure.pi fun p : F => Measure.pi fun _ : Fin r => valuationLaw p.val
    let P := μ.prod (Measure.pi fun _ : F => uniform)
    let C := B ∘ (Prod.fst : Ω × (F → UniformDomain) → Ω)
    have hU := primeSampling.1
    let (p : F) : IsProbabilityMeasure (haar p.val.val) := ApPadic.haarProbability p.val.val
    let (p : F) : IsProbabilityMeasure (valuationLaw p.val) := by unfold valuationLaw; infer_instance
    have hC : Measurable C := hB.comp measurable_fst
    have hD : Disintegrates P C Y (Kernel.const X N) := hDis
    unfold Disintegrates at hD ⊢
    change (P.map C) ⊗ₘ Kernel.const X _ = P.map (fun w => (C w, H (Y w)))
    rw [← hitProductLaw F r]
    change (P.map C) ⊗ₘ Kernel.const X (N.map H) = _
    rw [← Kernel.map_const N hH, Measure.compProd_map hH, hD,
      Measure.map_map (measurable_id.prodMap hH) (hC.prodMk hY)]
    rfl
  · intro E hE
    refine (measure_mono ?_).trans (hBound E hE)
    rintro w ⟨hw, p, i, hi⟩
    exact ⟨hw, p, fun he => hi (congrArg isHit (congrFun he i))⟩

/-- The indicator on the valuation is the prime-divisibility test on
the original profinite integer. -/
theorem hit_iff_divides (p : Nat.Primes) (z : ProfiniteInt) :
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    isHit (valuation p.val (z p)) = true ↔ ProfiniteInt.Divides p.val z := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let j : p.val.primeFactors :=
    ⟨p.val, Nat.mem_primeFactors.mpr ⟨p.property, dvd_rfl, p.property.ne_zero⟩⟩
  have hsingle (k : p.val.primeFactors) : k = j := by
    apply Subtype.ext
    exact (p.property.eq_one_or_self_of_dvd _ (Nat.dvd_of_mem_primeFactors k.property)).resolve_left
      (Nat.prime_of_mem_primeFactors k.property).ne_one
  have hindex : ProfiniteInt.primeIndex j = p := Subtype.ext rfl
  have hpow : p.val.factorization j.val = 1 := p.property.factorization_self
  have hlocal : ProfiniteInt.localResidues p.val z j = 0 ↔ residue p.val 1 (z p) = 0 := by
    change residue (ProfiniteInt.primeIndex j).val (p.val.factorization j.val)
      (z (ProfiniteInt.primeIndex j)) = 0 ↔ _
    have he (p' : Nat.Primes) (n : ℕ) (hp' : p' = p) (hn : n = 1) :
        residue p'.val n (z p') = 0 ↔ residue p.val 1 (z p) = 0 := by
      subst p'
      subst n
      rfl
    exact he _ _ hindex hpow
  have hz : ProfiniteInt.Divides p.val z ↔ ProfiniteInt.localResidues p.val z j = 0 := by
    unfold ProfiniteInt.Divides
    change (ProfiniteInt.crt p.val).symm (ProfiniteInt.localResidues p.val z) = 0 ↔ _
    rw [← map_zero (ProfiniteInt.crt p.val).symm, (ProfiniteInt.crt p.val).symm.injective.eq_iff]
    constructor
    · intro h
      exact congrFun h j
    · intro h
      funext k
      rw [hsingle k]
      exact h
  change isHit (valuation p.val (z p)) = true ↔ ProfiniteInt.Divides p.val z
  rw [hz, hlocal, isHit, decide_eq_true_eq]
  simpa using ApPadic.valuationResidue p.val (z p) 1


end

end OrdinaryV89.CodingCoupling
