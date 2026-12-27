import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Arrays
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ArraySynthesis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.TestedBlockSums
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.CutoffEquivalence
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Arrays Specs.JointAnalysis.AN11.ArraySynthesis

namespace JointAnalysis.AN11.ArraySynthesis

open private tested_series regularLp_bound low_transpose_bound continuous_testSeminorm
  testSeminorm_mono norm_le_of_weighted_bound dyadic_weight_decay_le
  weighted_block_le_besov weighted_block_le_triebelLizorkin
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.TestedBlockSums
open private highDistZero scalarNorms lowValue from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem zeroSum (ψ : FiltersValue 0) (g : ComponentsValue 0 p) :
    HasSynthesisValue ψ g (synthesisTermValue ψ g 0) := by
  apply hasSum_single
  rintro (_|k) hk
  · exact (hk rfl).elim
  exact highDistZero ψ.2 _ _

private theorem converge (ψ : FiltersValue d) (g : ComponentsValue d p) (s : ℝ)
    {M : ℝ≥0∞} (hm : M < ⊤)
    (hg : ∀ j : ℕ, dyadicWeight s j * eLpNorm (g j) p volume ≤ M) :
    HasSynthesisValue ψ g (synthesisValue ψ g) := by
  apply Summable.hasSum
  by_cases hd : d = 0
  · subst d
    exact ⟨_, zeroSum ψ g⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 1)
  let q := (1 - p⁻¹)⁻¹
  obtain ⟨A, D, hD, ha, -⟩ := FourierAN06.Scales.annular_transpose_decay
    (Nat.pos_of_ne_zero hd) ψ.2 q N
  obtain ⟨B, F, hF, hb⟩ := low_transpose_bound ψ.1 q
  obtain ⟨E, hE, he⟩ := regularLp_bound (d := d) (p := p)
  let P := testSeminorm (A ∪ B) (d := d)
  let L := fun j => (synthesisTermValue ψ g j).toLinearMap
  let K := E * (D + F) * M.toReal
  have bound (j : ℕ) (v : Schwartz d) :
      ‖L j v‖ ≤ (K * (1 / 2 : ℝ)^j) * P v := by
    have ht : ‖(transposeBlock (symbolValue ψ j) v).toLp q volume‖ ≤
        ((D + F) * ((1 / 2 : ℝ)^N)^(j : ℤ).natAbs) * P v := by
      cases j with
      | zero =>
        simp only [Int.ofNat_zero, Int.natAbs_zero, pow_zero, mul_one]
        exact (hb v).trans (mul_le_mul (le_add_of_nonneg_left hD)
          (testSeminorm_mono Finset.subset_union_right v) (apply_nonneg ..) (by positivity))
      | succ k =>
        rw [Int.natCast_succ]
        exact (ha v ((k : ℤ) + 1) (by positivity)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF) (by positivity))
            (testSeminorm_mono Finset.subset_union_left v) (apply_nonneg ..) (by positivity))
    have hu := ENNReal.toReal_mono hm.ne (hg j)
    rw [dyadicWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← Lp.norm_def] at hu
    have hw := norm_le_of_weighted_bound hu
    have hd' := dyadic_weight_decay_le s N hN (j : ℤ)
    rw [Int.natAbs_natCast] at hd' ht
    refine (he (g j) (transposeBlock (symbolValue ψ j) v)).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw hE) ht
      (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (show 0 ≤ K by unfold K; positivity)) (apply_nonneg P v))
    unfold K
    exact le_of_eq (by ring)
  obtain ⟨T,hT⟩ := tested_series P (continuous_testSeminorm _)
    _ (summable_geometric_two.mul_left K) L bound
  refine ⟨T, ?_⟩
  change Tendsto (fun S : Finset ℕ => ∑ j ∈ S, synthesisTermValue ψ g j) atTop (𝓝 T)
  apply AN06.Fourier.Tempered.tendsto_iff.mpr
  intro v
  simp only [sum_apply]
  exact (hT v).1

theorem bConvergence : bConvergenceType := by
  intro d ψ s p q hp hq g hg
  exact converge ψ g s (M := bNormValue s p q g) hg
    (weighted_block_le_besov (fun j : ℕ => (j : ℤ)) s p q (zero_lt_one.trans_le hq.out).ne' (fun j => ⇑(g j)))

theorem fConvergence : fConvergenceType := by
  intro d ψ s p q hp _ hq g hg
  exact converge ψ g s (M := fNormValue s p q g) hg fun j =>
    weighted_block_le_triebelLizorkin (fun j : ℕ => (j : ℤ)) s p q (zero_lt_one.trans_le hq.out).ne'
      (fun j => ⇑(g j)) j (Lp.memLp _).aestronglyMeasurable

open private fourier_block symbol_temperate dilate_support
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction
open private fourier_frequencyTest tested_block_eq_zero cutoffKernel_dilate symbol_dilate_add
  exists_overlap_band inhomogeneous_radial_bounds dilate_zero count_extendScales
  inhomogeneous_besov_eq_array inhomogeneous_triebelLizorkin_eq_array
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.CutoffEquivalence

private def productSymbol (a b : CompactSymbol d) : CompactSymbol d :=
  ⟨fun x => a x * b x, a.smooth.mul b.smooth, a.compactSupport.mul_right⟩

private theorem productConvolution (a b : CompactSymbol d)
    (g : Lp ℂ p (volume : Measure (Euclidean d))) (u : Euclidean d → ℂ)
    (hu : u =ᵐ[volume] ⇑g) (x : Euclidean d) :
    blockFun b (block a (Tempered.regularLp g)) x =
      Specs.AN06.Convolution.convolution (cutoffKernel (productSymbol a b)) u x := by
  have h : SchwartzMap.smulLeftCLM ℂ a.toFun (frequencyTest b x) =
      frequencyTest (productSymbol a b) x := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (symbol_temperate a),
        FourierAN06.Scales.frequencyTest_apply, FourierAN06.Scales.frequencyTest_apply]
    change a ξ * (_ * b ξ) = _ * (a ξ * b ξ)
    ring
  unfold blockFun
  rw [fourier_block]
  change Tempered.fourier d (Tempered.regularLp g)
    (SchwartzMap.smulLeftCLM ℂ a.toFun (frequencyTest b x)) = _
  rw [h, AN06.Fourier.Tempered.fourier_apply, AN06.Fourier.Tempered.regularLp_apply]
  simp_rw [fourier_frequencyTest]
  refine Eq.trans (b := ∫ y, cutoffKernel (productSymbol a b) (x - y) * u y) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [hy]
  change _ = ∫ y, cutoffKernel (productSymbol a b) y * u (x - y)
  simpa only [Function.comp_apply, sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => cutoffKernel (productSymbol a b) (x - y) * u y)
      volume x).symm

private def base (ψ : FiltersValue d) (low : Bool) :=
  if low then ψ.1 else ψ.2.toCompactSymbol

private theorem base_eq (ψ : FiltersValue d) {j : ℤ} (hj : 0 ≤ j) :
    symbolValue ψ j.toNat = (base ψ (decide (j = 0))).dyadicDilate j := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
  cases n with
  | zero => exact (dilate_zero ψ.1).symm
  | succ n =>
    rw [Int.toNat_natCast]
    simp only [Int.natCast_succ, symbolValue, base,
      decide_eq_false (show (n : ℤ) + 1 ≠ 0 by omega), Bool.false_eq_true, ↓reduceIte]

private theorem profileFamily (a b : FiltersValue d) (N : ℕ) :
    ∃ (L : ℤ → ℤ → Schwartz d) (B : ℕ → ℕ → ℝ≥0),
      MixedKernelBounds.profilesBoundedBy L B ∧
      ∀ k : ℤ, 0 ≤ k → ∀ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 0 ≤ k + r →
      PeetreMaximal.scaledKernel (k+r) (L k r) =
        (cutoffKernel (productSymbol (symbolValue a (k+r).toNat)
          (symbolValue b k.toNat)) : Euclidean d → ℂ) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let P := fun (i : Bool × Bool) (r : ℤ) =>
    cutoffKernel (productSymbol (base a i.1) ((base b i.2).dyadicDilate (-r)))
  let pick := fun (k r : ℤ) => (decide (k+r = 0), decide (k = 0))
  let L := fun k r => if r ∈ S then P (pick k r) r else 0
  let B := fun m n => ∑ i : Bool × Bool, ∑ r ∈ S,
    (SchwartzMap.seminorm ℝ m n (P i r)).toNNReal
  refine ⟨L,B,?_,?_⟩
  · intro m n k r
    by_cases hr : r ∈ S
    · have h : (SchwartzMap.seminorm ℝ m n (P (pick k r) r)).toNNReal ≤ B m n :=
        le_trans (Finset.single_le_sum (f := fun t =>
          (SchwartzMap.seminorm ℝ m n (P (pick k r) t)).toNNReal) (fun _ _ => zero_le) hr)
          (Finset.single_le_sum (f := fun i => ∑ t ∈ S,
            (SchwartzMap.seminorm ℝ m n (P i t)).toNNReal) (fun _ _ => zero_le)
            (Finset.mem_univ (pick k r)))
      rw [show L k r = P (pick k r) r from ite_eq_left hr]
      exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
    · rw [show L k r = 0 from ite_eq_right hr, map_zero]
      exact NNReal.coe_nonneg _
  · intro k hk r hr hj
    rw [show L k r = P (pick k r) r from ite_eq_left hr, base_eq a hj, base_eq b hk]
    funext x
    unfold P
    rw [← cutoffKernel_dilate]
    have e := symbol_dilate_add (base b (decide (k = 0))) (-r) (k+r)
    rw [show -r + (k+r) = k by omega] at e
    rw [← e]
    rfl

private theorem overlap (ψ : FiltersValue d) (r : InhomogeneousResolution d) :
    ∃ N : ℕ, ∀ j k : ℤ, 0 ≤ j → 0 ≤ k → j-k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
      Disjoint (tsupport (symbolValue ψ j.toNat).toFun) (tsupport (r.symbol k.toNat).toFun) := by
  obtain ⟨C, _, hu, hl⟩ := inhomogeneous_radial_bounds r
  obtain ⟨R, hR⟩ := ψ.1.compactSupport.isCompact.isBounded.subset_closedBall (0 : Euclidean d)
  let U := max C (max R ψ.2.outerRadius)
  have hi (j : ℤ) (hj : 0 < j) : symbolValue ψ j.toNat =
      ψ.2.toCompactSymbol.dyadicDilate j := by
    rw [base_eq ψ hj.le]
    simp [base,hj.ne']
  apply exists_overlap_band (Ici 0) (fun j => symbolValue ψ j.toNat)
    (fun k => r.symbol k.toNat) (C := U) (lt_min ψ.2.innerRadius_pos r.annular.innerRadius_pos)
  · intro j hj ξ hx
    rcases eq_or_lt_of_le (show 0 ≤ j from hj) with e|h
    · subst j
      rw [zpow_zero,mul_one]
      exact (show ‖ξ‖ ≤ R by simpa [Metric.mem_closedBall] using hR hx).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    rw [hi j h] at hx
    exact (dilate_support ψ.2 j hx).2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  · intro k hk ξ hx
    exact (hu k hk ξ hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro j _ k hk h ξ hx
    rw [hi j (lt_of_le_of_lt hk h)] at hx
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (dilate_support ψ.2 j hx).1
  · intro k _ j hj h ξ hx
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (hl k (lt_of_le_of_lt hj h) ξ hx)

private theorem testSum {ψ : FiltersValue d} {g : ComponentsValue d p}
    {T : Tempered.Distribution d} (ht : HasSynthesisValue ψ g T)
    (b : CompactSymbol d) (x : Euclidean d) :
    HasSum (fun j : ℤ => if 0 ≤ j then blockFun b (synthesisTermValue ψ g j.toNat) x else 0)
      (blockFun b T x) := by
  let e := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
    (schwartzFourier d (frequencyTest b x))
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := fun _ _ h => Int.ofNat_inj.mp h
  have heq : (fun j : ℤ => if 0 ≤ j then blockFun b (synthesisTermValue ψ g j.toNat) x else 0) =
      Function.extend (fun n : ℕ => (n : ℤ)) (fun n => e (synthesisTermValue ψ g n)) 0 := by
    funext j
    by_cases hj : 0 ≤ j
    · rw [ite_eq_left hj, ← Int.toNat_of_nonneg hj, hi.extend_apply, Int.toNat_natCast]
      rfl
    rw [ite_eq_right hj, Function.extend_apply']
    · rfl
    exact fun ⟨n, hn⟩ => hj (hn ▸ Int.natCast_nonneg n)
  rw [heq, hasSum_extend_zero hi]
  exact HasSum.map ht e e.continuous

theorem assembly : assemblyType := by
  classical
  intro d r ψ
  obtain ⟨N,hn⟩ := overlap ψ r
  obtain ⟨L,B,hb,hl⟩ := profileFamily ψ (r.low,r.annular) N
  refine ⟨N,L,B,hb,?_⟩
  intro p hp g T ht u hu
  funext k x
  simp only [MixedKernelBounds.bandConvolution, mem_Ici, extendScales]
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, ite_eq_left hk]
    let b := r.symbol k.toNat
    let f := fun j : ℤ => if 0 ≤ j then blockFun b (synthesisTermValue ψ g j.toNat) x else 0
    have hs : HasSum f (blockFun b T x) := testSum ht b x
    have hz (t : ℤ) (h : t ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) : f (k+t) = 0 := by
      unfold f
      split_ifs with hj
      · exact tested_block_eq_zero _ _ _ _
          (hn (k+t) k hj hk (by rwa [show k+t-k = t by omega]))
      rfl
    refine (((Equiv.addLeft k).hasSum_iff.mpr hs).unique
      (hasSum_sum_of_ne_finset_zero hz)).trans ?_
    apply Finset.sum_congr rfl
    intro t ht'
    change f (k+t) = _
    unfold f
    split_ifs with hj
    · have he : symbolValue (r.low,r.annular) k.toNat = b := by
        unfold b
        cases k.toNat <;> rfl
      rw [hl k hk t ht' hj, he]
      exact productConvolution _ _ _ _ (hu _) _
    simp [Specs.AN06.Convolution.convolution]
  simp [hk]

private theorem scalarEstimate (r : InhomogeneousResolution 0) (ψ : FiltersValue 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ g : ComponentsValue 0 p,
      ‖lowValue r (synthesisValue ψ g)‖ₑ ≤ (A : ℝ≥0∞) * eLpNorm (g 0) p volume := by
  obtain ⟨E,hE,he⟩ := regularLp_bound (d := 0) (p := p)
  let v := transposeBlock ψ.1 (schwartzFourier 0 (frequencyTest r.low 0))
  let K := E * ‖v.toLp (1 - p⁻¹)⁻¹ volume‖ + 1
  have hk : 0 < K := by unfold K; rw [Lp.norm_def]; positivity
  refine ⟨⟨K,hk.le⟩,hk,fun g => ?_⟩
  have eq : synthesisValue ψ g = synthesisTermValue ψ g 0 := (zeroSum ψ g).tsum_eq
  rw [eq, ← Lp.enorm_def]
  change ‖Tempered.regularLp (g 0) v‖ₑ ≤ _
  have h : ‖Tempered.regularLp (g 0) v‖ ≤ K * ‖g 0‖ := by
    refine (he _ _).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (norm_nonneg _)
  have h' := ENNReal.ofReal_le_ofReal h
  let A : ℝ≥0 := ⟨K,hk.le⟩
  have ec : ENNReal.ofReal K = (A : ℝ≥0∞) :=
    @ENNReal.ofReal_coe_nnreal A
  rw [ENNReal.ofReal_mul hk.le, ec, ofReal_norm, ofReal_norm] at h'
  exact h'

theorem bEstimate : bEstimateType := by
  intro d r ψ s p q hp hq
  have hq0 := (zero_lt_one.trans_le hq.out).ne'
  by_cases hd : d = 0
  · subst d
    obtain ⟨A,ha,h⟩ := scalarEstimate r ψ p
    refine ⟨A,ha,fun g _ => ?_⟩
    refine le_trans (scalarNorms r s hp.out hq.out (synthesisValue ψ g)).1.le ?_
    refine (h g).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have hj := weighted_block_le_besov (fun j : ℕ => (j : ℤ)) s p q hq0 (fun j => ⇑(g j)) 0
    simpa [dyadicWeight,bNormValue] using hj
  obtain ⟨N,L,B,hB,hL⟩ := assembly r ψ
  obtain ⟨A,hA,h⟩ := FourierAN06.Scales.MixedKernelBounds.besovEstimate d
    (Nat.pos_of_ne_zero hd) s N p q hp.out hq.out B
  refine ⟨A,hA,fun g hg => ?_⟩
  let u := fun j => ⇑(g j)
  have heq : MixedKernelBounds.besovNorm p q s (extendScales u) = bNormValue s p q g := by
    unfold MixedKernelBounds.besovNorm
    rw [count_extendScales _ (fun j hj => by simp [extendScales,hj.not_ge]) hq0]
    simp [extendScales,bNormValue,besovExpression,dyadicWeight,u]
  refine le_trans (inhomogeneous_besov_eq_array r s p q hq0 (synthesisValue ψ g)).le ?_
  rw [
    hL g _ (bConvergence ψ s p q g hg) u (fun _ => .rfl), ← heq]
  apply h _ _ _ hB
  · intro j hj
    exact ite_eq_right hj
  intro j
  unfold extendScales
  split
  · exact Lp.memLp _
  exact MemLp.zero

open private scaled_representative from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.PeetreMaximal

omit [Fact (1 ≤ p)] in
private theorem fNormExtend (s : ℝ) (q : ℝ≥0∞) (hq : q ≠ 0)
    (g : ComponentsValue d p) (u : ℕ → Euclidean d → ℂ)
    (hu : ∀ j, u j =ᵐ[volume] ⇑(g j)) :
    MixedKernelBounds.triebelLizorkinNorm p q s (extendScales u) = fNormValue s p q g := by
  unfold MixedKernelBounds.triebelLizorkinNorm fNormValue triebelLizorkinExpression
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.mpr hu] with x hx
  rw [count_extendScales _ (fun j hj => by simp [extendScales,hj.not_ge]) hq]
  simp [extendScales,dyadicWeight,hx]

theorem endpointEstimate : endpointEstimateType := by
  intro d r ψ C s hc q hq
  have hq0 := (zero_lt_one.trans_le hq.out).ne'
  by_cases hd : d = 0
  · subst d
    obtain ⟨A,ha,h⟩ := scalarEstimate r ψ 1
    refine ⟨A,ha,fun g _ => ?_⟩
    refine le_trans (scalarNorms r s (le_refl 1) hq.out (synthesisValue ψ g)).2.le ?_
    refine (h g).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have hj := weighted_block_le_triebelLizorkin (fun j : ℕ => (j : ℤ)) s 1 q hq0
      (fun j => ⇑(g j)) 0 (Lp.memLp _).aestronglyMeasurable
    simpa [dyadicWeight,fNormValue] using hj
  have hd' := Nat.pos_of_ne_zero hd
  let : Fact ((1 : ℝ≥0∞) < ⊤) := ⟨ENNReal.one_lt_top⟩
  obtain ⟨N,L,B,hB,hL⟩ := assembly r ψ
  obtain ⟨A,hA,h⟩ := FourierAN06.Scales.MixedKernelBounds.triebelLizorkinEstimate d
    hd' s C hc N 1 q ENNReal.one_lt_top hq.out B
  obtain ⟨_,hr⟩ := scaled_representative hd' hc
  refine ⟨A,hA,fun g hg => ?_⟩
  have hs (j : ℕ) : ∃ u : Euclidean d → ℂ, u =ᵐ[volume] ⇑(g j) ∧ ContDiff ℝ ∞ u := by
    obtain ⟨u,hu,hs,-⟩ := hr j 1 (g j) (by rw [zpow_natCast]; exact hg.2 j)
    exact ⟨u,hu,hs⟩
  choose u hu hsmooth using hs
  refine le_trans (inhomogeneous_triebelLizorkin_eq_array r s 1 q hq0
    (synthesisValue ψ g)).le ?_
  rw [hL g _ (fConvergence ψ s 1 q g hg.1) u hu, ← fNormExtend s q hq0 g u hu]
  have hm (j : ℤ) : MemLp (extendScales u j) 1 volume := by
    unfold extendScales
    split
    · exact (Lp.memLp _).ae_eq (hu _).symm
    exact MemLp.zero
  refine h _ _ _ hB (fun j hj => ite_eq_right hj) ?_ hm ?_
  · intro j
    unfold extendScales
    split
    · exact hsmooth _
    exact contDiff_const
  intro j
  by_cases hj : 0 ≤ j
  · have e : (hm j).toLp (extendScales u j) = g j.toNat := by
      apply Lp.ext
      refine (hm j).coeFn_toLp.trans ?_
      rw [extendScales, ite_eq_left hj]
      exact hu _
    rw [e, ← Int.toNat_of_nonneg hj, zpow_natCast, Int.toNat_natCast]
    exact hg.2 _
  have e : (hm j).toLp (extendScales u j) = 0 := by
    apply Lp.ext
    refine (hm j).coeFn_toLp.trans ?_
    rw [extendScales, ite_eq_right hj]
    exact (Lp.coeFn_zero ..).symm
  rw [e]
  intro v _
  rw [map_zero, map_zero]
  rfl

end JointAnalysis.AN11.ArraySynthesis
