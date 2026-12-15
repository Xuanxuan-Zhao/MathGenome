import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.EToWords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.MomentBound
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductDefs
import Mathlib.Analysis.MeanInequalitiesPow

open Filter
open scoped BigOperators Topology NNReal ENNReal

namespace OrdinaryV89

noncomputable section

private def restrictedCorrelation (B : ArithmeticSequence) {m : ℕ}
    (A : Finset (BlockIndex m)) (n : ℕ) (w : BlockIndex m → ℂ) : ℂ :=
  (∑ t ∈ A, B (n + t.val) * w t) / (m : ℂ)

private theorem norm_restrictedCorrelation_le {B : ArithmeticSequence} {m : ℕ}
    (hB : ∀ n, ‖B n‖ ≤ 1) (hm : 0 < m)
    (A : Finset (BlockIndex m)) (n : ℕ) (w : BlockIndex m → ℂ)
    {a : ℝ} (ha : 0 ≤ a) (hw : ∀ t, ‖w t‖ ≤ a) :
    ‖restrictedCorrelation B A n w‖ ≤ a := by
  rw [restrictedCorrelation, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr hm)]
  calc
    ‖∑ t ∈ A, B (n + t.val) * w t‖ ≤ ∑ t ∈ A, ‖B (n + t.val) * w t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _t ∈ A, a := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hB _)).trans (hw t)
    _ = (A.card : ℝ) * a := by simp
    _ ≤ a * (m : ℝ) := by
      have hcard : A.card ≤ m := by
        simpa using A.card_le_univ
      rw [mul_comm a]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ha

private theorem wordCorrelation_le_add_dist {B : ArithmeticSequence} {m : ℕ}
    (hB : ∀ n, ‖B n‖ ≤ 1) (hm : 0 < m)
    (n : ℕ) (w v : BlockIndex m → ℂ) :
    ‖wordCorrelation B n w‖ ≤ dist w v + ‖wordCorrelation B n v‖ := by
  have hdiff : wordCorrelation B n w - wordCorrelation B n v =
      restrictedCorrelation B Finset.univ n (w - v) := by
    simp only [wordCorrelation, restrictedCorrelation, ← sub_div, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib]
  have hnorm := norm_restrictedCorrelation_le hB hm Finset.univ n (w - v)
    dist_nonneg (fun t => by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact dist_le_pi_dist w v t)
  rw [← hdiff] at hnorm
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hnorm le_rfl)

private def residue {m : ℕ} {d : ℕ} (i : Fin d) : Finset (BlockIndex m) :=
  Finset.univ.filter (fun t => t.val % d = i.val)

private theorem residue_modEq {m d : ℕ} (i : Fin d) {s t : BlockIndex m}
    (hs : s ∈ residue i) (ht : t ∈ residue i) :
    (s.val : ℤ) ≡ (t.val : ℤ) [ZMOD (d : ℤ)] := by
  exact Int.natCast_modEq_iff.mpr
    ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)

private theorem wordCorrelation_eq_sum_residues {B : ArithmeticSequence} {m d : ℕ}
    (hd : 0 < d) (n : ℕ) (w : BlockIndex m → ℂ) :
    wordCorrelation B n w = ∑ i : Fin d, restrictedCorrelation B (residue i) n w := by
  rw [wordCorrelation]
  simp only [restrictedCorrelation, ← Finset.sum_div]
  congr 1
  let rem (t : BlockIndex m) : Fin d := ⟨t.val % d, Nat.mod_lt _ hd⟩
  have h := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (BlockIndex m))) (t := (Finset.univ : Finset (Fin d)))
    (g := rem) (fun _ _ => Finset.mem_univ _) (fun t => B (n + t.val) * w t)
  simpa only [residue, rem, Fin.ext_iff] using h.symm

private def positivePrefixMean (f : ℕ → ℝ) (P : ℕ) : ℝ :=
  (∑ n ∈ LocalUniformity.initialSegment P, f n) / (P : ℝ)

private theorem positivePrefixMean_pow_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (P p : ℕ) (hP : 0 < P) :
    positivePrefixMean f P ^ p ≤ positivePrefixMean (fun n => f n ^ p) P := by
  have hw : (∑ _n ∈ LocalUniformity.initialSegment P, (P : ℝ)⁻¹) = 1 := by
    simp [LocalUniformity.initialSegment, (Nat.cast_ne_zero.mpr hP.ne')]
  have h := Real.pow_arith_mean_le_arith_mean_pow (LocalUniformity.initialSegment P)
    (fun _ => (P : ℝ)⁻¹) f (fun _ _ => by positivity) hw (fun n _ => hf n) p
  simpa only [positivePrefixMean, ← Finset.mul_sum, div_eq_inv_mul] using h

private theorem positivePrefixMean_mono {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (P : ℕ) :
    positivePrefixMean f P ≤ positivePrefixMean g P :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => h n) (Nat.cast_nonneg _)

private theorem positivePrefixMean_const (P : ℕ) (hP : 0 < P) (a : ℝ) :
    positivePrefixMean (fun _ => a) P = a := by
  simp [positivePrefixMean, LocalUniformity.initialSegment, mul_div_cancel_left₀,
    Nat.cast_ne_zero.mpr hP.ne']

private theorem positivePrefixMean_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (P : ℕ) :
    positivePrefixMean (fun n => ∑ i ∈ S, f i n) P = ∑ i ∈ S, positivePrefixMean (f i) P := by
  simp only [positivePrefixMean, ← Finset.sum_div]
  rw [Finset.sum_comm]

-- At fixed word length, every center and residue class has its moment
-- estimate simultaneously for all sufficiently large prefixes.
private theorem eventually_prefixMean_sup'_le {m d r k : ℕ} {b : ArithmeticSequence}
    (hE : E b) (F : MixedAffineFamily b k) (hr : 0 < r) (hrm : r ≤ m)
    (hd : 0 < d) (hratio : ∀ i j, |(F.forms i).ratio - (F.forms j).ratio| < (d : ℚ))
    (C : Finset (BlockIndex m → ℂ)) (hC : C.Nonempty)
    (hw : ∀ w ∈ C, ∀ t, w t ∈ K) {a : ℝ} (ha : 0 < a)
    (hcard : (C.card : ℝ) * (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r < a ^ (2 * r)) :
    ∀ᶠ P : ℕ in atTop, ∀ i : Fin d,
      positivePrefixMean (fun n =>
        C.sup' hC (fun w => ‖restrictedCorrelation
          (fun j => affineProduct F.forms F.factors (j : ℤ)) (residue i) n w‖)) P ≤ a := by
  let B : ArithmeticSequence := fun j => affineProduct F.forms F.factors (j : ℤ)
  let p : ℕ := 2 * r
  let z (i : Fin d) (w : BlockIndex m → ℂ) (n : ℕ) :=
    ‖restrictedCorrelation B (residue i) n w‖
  have hm : 0 < m := hr.trans_le hrm
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hupper (i : Fin d) (w : BlockIndex m → ℂ) (hwC : w ∈ C) :
      ∀ᶠ P in atTop, positivePrefixMean (fun n => z i w n ^ p) P < a ^ p / C.card := by
    have hlim :
        limsup (positivePrefixMean (fun n => z i w n ^ p)) atTop ≤
          (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r := by
      have h := moment_bound hE F hr hrm d hd hratio (residue i)
        (fun s hs t ht => residue_modEq i hs ht) w (hw w hwC)
      change limsup (fun P : ℕ => (∑ n ∈ LocalUniformity.initialSegment P,
        z i w n ^ p) / (P : ℝ)) atTop ≤ _
      simpa only [z, B, p, restrictedCorrelation, prefixIndices,
        Nat.floor_natCast, Nat.cast_add] using h
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (positivePrefixMean (fun n => z i w n ^ p)) := by
      refine ⟨1, (eventually_gt_atTop 0).mono fun P hP => ?_⟩
      change positivePrefixMean (fun n => z i w n ^ p) P ≤ 1
      rw [← positivePrefixMean_const P hP 1]
      apply positivePrefixMean_mono
      intro n
      exact pow_le_one₀ (norm_nonneg _) (norm_restrictedCorrelation_le
        (fun j => affineProduct_oneBounded F (j : ℤ)) hm _ n w zero_le_one (hw w hwC))
    refine eventually_lt_of_limsup_lt (hlim.trans_lt ((lt_div_iff₀ hCpos).2 ?_)) hbdd
    simpa only [p, mul_comm] using hcard
  have hall := eventually_all.2 (fun i => (C.eventually_all).2 (hupper i))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hall] with P hP hPupper i
  let x (n : ℕ) : ℝ := C.sup' hC (fun w => z i w n)
  have hxnonneg (n : ℕ) : 0 ≤ x n := by
    obtain ⟨w, _, h⟩ := Finset.exists_mem_eq_sup' hC (fun w => z i w n)
    rw [show x n = z i w n from h]
    exact norm_nonneg _
  apply le_of_pow_le_pow_left₀ (show p ≠ 0 by dsimp [p]; omega) ha.le
  calc
    positivePrefixMean x P ^ p ≤ positivePrefixMean (fun n => x n ^ p) P :=
      positivePrefixMean_pow_le x hxnonneg P p hP
    _ ≤ positivePrefixMean (fun n => ∑ w ∈ C, z i w n ^ p) P := by
      apply positivePrefixMean_mono
      intro n
      obtain ⟨w, hwC, h⟩ := Finset.exists_mem_eq_sup' hC (fun w => z i w n)
      rw [show x n = z i w n from h]
      exact Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg _) _) hwC
    _ = ∑ w ∈ C, positivePrefixMean (fun n => z i w n ^ p) P :=
      positivePrefixMean_sum C _ P
    _ ≤ ∑ _w ∈ C, a ^ p / (C.card : ℝ) :=
      Finset.sum_le_sum fun w hwC => (hPupper i w hwC).le
    _ = a ^ p := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hCpos.ne']

private theorem wordPrefixAverage_limsup_le_of_cover {m d r k : ℕ} {b : ArithmeticSequence}
    (hE : E b) (F : MixedAffineFamily b k) (hr : 0 < r) (hrm : r ≤ m)
    (hd : 0 < d) (hratio : ∀ i j, |(F.forms i).ratio - (F.forms j).ratio| < (d : ℚ))
    (W : Set (BlockIndex m → ℂ)) (hW : W.Nonempty) (hw : ∀ w ∈ W, ∀ t, w t ∈ K)
    {δ : ℝ≥0} (hfin : Metric.coveringNumber δ W ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (hcard : ((Metric.coveringNumber δ W).toNat : ℝ) *
      (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r < a ^ (2 * r)) :
    limsup (wordPrefixAverage (fun j => affineProduct F.forms F.factors (j : ℤ)) W)
      atTop ≤ (δ : ℝ) + (d : ℝ) * a := by
  classical
  let B : ArithmeticSequence := fun j => affineProduct F.forms F.factors (j : ℤ)
  have hB (j : ℕ) : ‖B j‖ ≤ 1 := affineProduct_oneBounded F (j : ℤ)
  obtain ⟨centers, hsub, hf, hcover, hencard⟩ := Metric.exists_set_encard_eq_coveringNumber hfin
  let C := hf.toFinset
  have hC : C.Nonempty := by simpa [C] using hcover.nonempty hW
  have hcardC : C.card = (Metric.coveringNumber δ W).toNat := by
    rw [← hencard, hf.encard_eq_coe_toFinset_card]
    simp [C]
  rw [← hcardC] at hcard
  have hall := eventually_prefixMean_sup'_le hE F hr hrm hd hratio C hC
    (fun w hwC => hw w (hsub (hf.mem_toFinset.mp hwC))) ha hcard
  let x (i : Fin d) (n : ℕ) :=
    C.sup' hC (fun w => ‖restrictedCorrelation B (residue i) n w‖)
  have : Nonempty W := hW.to_subtype
  have hpoint (n : ℕ) : (⨆ w : W, ‖wordCorrelation B n w.val‖) ≤ (δ : ℝ) + ∑ i, x i n := by
    apply ciSup_le
    intro w
    obtain ⟨v, hv, hdist⟩ := hcover w.property
    have hdist' : dist w.val v ≤ (δ : ℝ) := by
      change edist w.val v ≤ (δ : ℝ≥0∞) at hdist
      rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff δ.coe_nonneg] at hdist
    calc
      ‖wordCorrelation B n w.val‖ ≤ dist w.val v + ‖wordCorrelation B n v‖ :=
        wordCorrelation_le_add_dist hB (hr.trans_le hrm) n w.val v
      _ ≤ (δ : ℝ) + ∑ i, x i n := by
        refine add_le_add hdist' ?_
        rw [wordCorrelation_eq_sum_residues hd]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          Finset.le_sup' (fun u => ‖restrictedCorrelation B (residue i) n u‖)
            (hf.mem_toFinset.mpr hv))
  have hnonneg (P : ℕ) : 0 ≤ wordPrefixAverage B W P :=
    (wordPrefixAverage_mem_Icc B (fun n _ => hB n) W hw P).1
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop hnonneg)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hall] with P hP hbound
  calc
    wordPrefixAverage B W P ≤ positivePrefixMean (fun n => (δ : ℝ) + ∑ i, x i n) P :=
      positivePrefixMean_mono hpoint P
    _ = (δ : ℝ) + ∑ i, positivePrefixMean (x i) P := by
      simp only [positivePrefixMean, Finset.sum_add_distrib, add_div]
      congr 1
      · exact positivePrefixMean_const P hP _
      · exact positivePrefixMean_sum Finset.univ x P
    _ ≤ (δ : ℝ) + (d : ℝ) * a := by
      refine add_le_add le_rfl ?_
      calc
        (∑ i, positivePrefixMean (x i) P) ≤ ∑ _i : Fin d, a :=
          Finset.sum_le_sum fun i _ => hbound i
        _ = (d : ℝ) * a := by simp

private theorem eventually_covering_moment_lt (W : WordFamily) (hW : ∀ m, (W m).Nonempty)
    (hgrowth : LowCoveringGrowth W) {δ : ℝ≥0} (hδ : 0 < δ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℕ, 0 < r ∧ r ≤ m ∧
      ((Metric.coveringNumber δ (W m)).toNat : ℝ) *
        (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r < a ^ (2 * r) := by
  let q : ℝ := a ^ 2 / 4
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * Real.exp 1 / q)
  have hLnat : 0 < L := by
    exact Nat.cast_pos.mp ((show 0 < 2 * Real.exp 1 / q by positivity).trans hL)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hLnat
  have hsmall : 2 * Real.exp 1 / (L : ℝ) ≤ q := by
    apply (div_le_iff₀ hLpos).2
    simpa only [mul_comm q] using ((div_lt_iff₀ hq).1 hL).le
  obtain ⟨hfin, hlog⟩ := hgrowth δ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htol : 0 < Real.log 2 / (2 * (L : ℝ)) := by positivity
  filter_upwards [eventually_ge_atTop (2 * L), (tendsto_order.mp hlog).2 _ htol] with m hm hlogm
  let r := m / L
  have hr : 0 < r := Nat.div_pos (by omega) hLnat
  have hrm : r ≤ m := Nat.div_le_self _ _
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (hr.trans_le hrm)
  refine ⟨r, hr, hrm, ?_⟩
  let Kc : ℝ := ((Metric.coveringNumber δ (W m)).toNat : ℝ)
  have hK : 0 < Kc := by
    apply Nat.cast_pos.mpr
    rw [Nat.pos_iff_ne_zero]
    intro hzero
    have hpos : 0 < Metric.coveringNumber δ (W m) :=
      Metric.coveringNumber_pos_iff.mpr (hW m)
    exact hpos.ne' (by simpa [hzero] using (ENat.natCast_toNat (hfin m)).symm)
  -- The fixed-radius covering number is eventually smaller than two to the moment order.
  have hKlt : Kc < (2 : ℝ) ^ r := by
    have hmr : m ≤ (2 * L) * r := by
      calc
        m ≤ L * (r + 1) := (Nat.lt_mul_div_succ m hLnat).le
        _ ≤ L * (2 * r) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * L) * r := by ac_rfl
    have hmr' : (m : ℝ) ≤ (2 * (L : ℝ)) * (r : ℝ) := by exact_mod_cast hmr
    have hfrac : (m : ℝ) / (2 * (L : ℝ)) ≤ r :=
      (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm (r : ℝ)] using hmr')
    have hloglt : Real.log Kc < (r : ℝ) * Real.log 2 := calc
      Real.log Kc < Real.log 2 / (2 * (L : ℝ)) * (m : ℝ) :=
        (div_lt_iff₀ hmpos).1 hlogm
      _ = (m : ℝ) / (2 * (L : ℝ)) * Real.log 2 := by ring
      _ ≤ (r : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hfrac hlog2.le
    simpa only [Real.exp_log hK, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      using Real.exp_lt_exp.mpr hloglt
  have hratio : (r : ℝ) / (m : ℝ) ≤ 1 / (L : ℝ) := by
    apply (div_le_div_iff₀ hmpos hLpos).2
    rw [one_mul]
    exact_mod_cast Nat.div_mul_le_self m L
  have hbase : 2 * Real.exp 1 * (r : ℝ) / (m : ℝ) ≤ q := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans (by
      simpa only [mul_one_div] using hsmall)
  have hprod : 2 * q < a ^ 2 := by dsimp [q]; nlinarith [sq_pos_of_pos ha]
  calc
    Kc * (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r ≤ (2 : ℝ) ^ r * q ^ r :=
      mul_le_mul hKlt.le (pow_le_pow_left₀ (by positivity) hbase _)
        (by positivity) (by positivity)
    _ = (2 * q) ^ r := (mul_pow _ _ _).symm
    _ < (a ^ 2) ^ r := pow_lt_pow_left₀ hprod (by positivity) hr.ne'
    _ = a ^ (2 * r) := (pow_mul _ _ _).symm

/-- Mixed affine correlation cancellation implies the low-covering-growth word test. -/
theorem e_to_words : EToWordsSpec.eToWordsStatement := by
  intro b hE k F W hW hw hgrowth
  let B : ArithmeticSequence := fun n => affineProduct F.forms F.factors (n : ℤ)
  have hB : OneBounded B := fun n _ => affineProduct_oneBounded F (n : ℤ)
  obtain ⟨d, hd, hratio⟩ := moment_modulus_exists F.forms
  have hbounds (m P : ℕ) : wordPrefixAverage B (W m) P ∈ Set.Icc (0 : ℝ) 1 :=
    wordPrefixAverage_mem_Icc B hB (W m) (hw m) P
  change Tendsto (fun m : ℕ => limsup (wordPrefixAverage B (W m)) (atTop : Filter ℕ))
    atTop (𝓝 (0 : ℝ))
  apply tendsto_order.2
  constructor
  · intro c hc
    apply Eventually.of_forall
    intro m
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (wordPrefixAverage B (W m)) :=
      isBoundedUnder_of ⟨1, fun P => (hbounds m P).2⟩
    refine hc.trans_le (le_limsup_of_le hbdd ?_)
    intro u hu
    obtain ⟨P, hP⟩ := hu.exists
    exact (hbounds m P).1.trans hP
  · intro ε hε
    let δ : ℝ≥0 := ⟨ε / 4, by positivity⟩
    let a : ℝ := ε / (4 * (d : ℝ))
    have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hδ : 0 < δ := by exact div_pos hε (by norm_num)
    have ha : 0 < a := by dsimp [a]; positivity
    have hbudget : (δ : ℝ) + (d : ℝ) * a < ε := by
      change ε / 4 + (d : ℝ) * (ε / (4 * (d : ℝ))) < ε
      field_simp
      nlinarith
    filter_upwards [eventually_covering_moment_lt W hW hgrowth hδ ha] with m hm
    obtain ⟨r, hr, hrm, hcard⟩ := hm
    exact (wordPrefixAverage_limsup_le_of_cover hE F hr hrm hd hratio (W m) (hW m) (hw m)
      ((hgrowth δ hδ).1 m) ha hcard).trans_lt hbudget

end
end OrdinaryV89
