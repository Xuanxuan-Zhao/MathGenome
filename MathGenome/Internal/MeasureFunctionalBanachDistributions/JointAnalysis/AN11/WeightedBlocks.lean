import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedBlocks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_03
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean Test WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.Peetre
open Specs.JointAnalysis.AN11.WeightedBlocks
open Specs.JointAnalysis.AN11.CubeVector (seqNorm)
open Specs.JointAnalysis.AN11.WeightedAverages (Hyp)
namespace JointAnalysis.AN11.WeightedBlocks
open private seqM from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_02
open private rhoNN from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreIntegral

variable {d : ℕ} {a : Axis d} {w : Euclidean d → ℝ} {p q : ℝ≥0∞} {r b s R : ℝ}

private lemma allowed [NeZero d] (ha : Valid a) (hw : Allowed a w) :
    ∃ h : ℝ, 1 < h ∧ ∀ k, h ≤ k → Hyp a k w := by
  rcases hw with ⟨e,h,hh⟩ | ⟨v,rfl,hv⟩
  · exact ⟨h,hh.1,fun k hk => ⟨ha, hh.1.trans_le hk, .inl ⟨e,Diagonal.persistent hh hk⟩⟩⟩
  choose h hh using hv
  obtain ⟨i,hi⟩ := Finite.exists_max h
  exact ⟨h i,(hh i).1,fun k hk => ⟨ha,(hh i).1.trans_le hk,
    .inr ⟨v,rfl,fun j => Diagonal.linePersistent (hh j) ((hi j).trans hk)⟩⟩⟩

private lemma seqEq (hq : 0 < q) (v : ℕ → ℝ≥0∞) :
    eLpNorm v q Measure.count = seqNorm q v := by
  have hm := (measurable_of_countable v).aestronglyMeasurable (μ := Measure.count)
  by_cases ht : q = ∞
  · simp [ht, eLpNorm_exponent_top hm,seqNorm]
  simp [eLpNorm_eq_eLpNorm' hq.ne' ht hm,seqNorm,ht,eLpNorm',lintegral_count]

variable {μ : Measure (Euclidean d)} {t : Bool}
    {v u : ℕ → Euclidean d → ℝ≥0∞} {g : ℕ → Euclidean d → ℂ}

private lemma seqMeas (hq : 0 < q) (hv : ∀ j, Measurable (v j)) :
    Measurable (fun x => eLpNorm (fun j => v j x) q Measure.count) := by
  simp_rw [seqEq hq]
  exact seqM hv

private lemma monoE {X : Type} [MeasurableSpace X] {ν : Measure X} {f h : X → ℝ≥0∞}
    (hf : Measurable f) (hle : ∀ x, f x ≤ h x) :
    eLpNorm f p ν ≤ eLpNorm h p ν :=
  eLpNorm_mono_enorm hf.aestronglyMeasurable hle

private lemma monoM (hq : 0 < q) (hv : ∀ j, Measurable (v j)) (hle : ∀ j x, v j x ≤ u j x) :
    mixed t μ p q v ≤ mixed t μ p q u := by
  unfold mixed
  split
  · exact monoE (seqMeas hq hv) fun x => monoE (measurable_of_countable _) fun j => hle j x
  exact monoE (measurable_of_countable _) fun j => monoE (hv j) (hle j)

private lemma smulM (hp : 0 < p) (hq : 0 < q) (c : ℝ≥0∞) :
    mixed t μ p q (fun j x => c * v j x) = c * mixed t μ p q v := by
  unfold mixed
  split <;> simp only [eLpNorm_const_mul_ennreal_of_pos hp,
    eLpNorm_const_mul_ennreal_of_pos hq]

theorem choose : chooseType := by
  intro d hd a ha w hw p q hp hq
  obtain ⟨h,hh,H⟩ := allowed ha hw
  have hh0 : 0 < h := zero_lt_one.trans hh
  obtain ⟨l,_,hl,hl'⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min hp (lt_min hq zero_lt_one))
  obtain ⟨hlp,hlq,hl1⟩ := (show ENNReal.ofReal l < p ∧ ENNReal.ofReal l < q ∧
    ENNReal.ofReal l < 1 by simpa only [lt_min_iff] using hl')
  have hl0 := ENNReal.ofReal_pos.mp hl
  have hrl : l/h < l := div_lt_self hl0 hh
  have hr := ENNReal.ofReal_le_ofReal hrl.le
  refine ⟨l/h,Q a / (l/h) + 1,by positivity,hrl.trans ?_,hr.trans_lt hlp,hr.trans_lt hlq,
    fun ht => H _ ?_,by linarith⟩
  · simpa using (ENNReal.ofReal_lt_iff_lt_toReal hl0.le ENNReal.one_ne_top).mp hl1
  · rw [le_div_iff₀ (by positivity),mul_div_cancel₀ _ hh0.ne']
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hl0.le ht).mp hlp).le

private lemma sizeEq (hp : 0 < p) (hg : ∀ j, Measurable (g j)) :
    size t w s p q g = mixed t (spatial w p) p q (fun j x => factor s j * ‖g j x‖ₑ) := by
  cases t
  · simp only [size,mixed,Bool.false_eq_true,↓reduceIte,bSize,
      eLpNorm_const_mul_ennreal_of_pos hp,eLpNorm_enorm _ (hg _).aestronglyMeasurable]
  rfl

private lemma powE {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞}
    (hf : Measurable f) (hr : 0 < r) :
    eLpNorm (fun x => f x ^ r) (p / ENNReal.ofReal r) ν = eLpNorm f p ν ^ r := by
  simpa only [enorm_eq_self, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top] using
    (eLpNorm_enorm_rpow (p := p / ENNReal.ofReal r) (μ := ν) f hf.aestronglyMeasurable hr)

private lemma powM (hq : 0 < q) (hv : ∀ j, Measurable (v j)) (hr : 0 < r) :
    mixed t μ (p / ENNReal.ofReal r) (q / ENNReal.ofReal r) (fun j x => v j x ^ r) =
    mixed t μ p q v ^ r := by
  unfold mixed
  split
  · simp only [powE (measurable_of_countable _) hr, powE (seqMeas hq hv) hr]
  simp only [powE (hv _) hr, powE (measurable_of_countable _) hr]

private lemma component (hq : 0 < q) (hv : ∀ j, Measurable (v j)) (j : ℕ) :
    eLpNorm (v j) p μ ≤ mixed t μ p q v := by
  unfold mixed
  split
  · exact monoE (hv j) fun x => enorm_le_eLpNorm_count (fun i => v i x) j hq.ne'
  exact enorm_le_eLpNorm_count (fun i => eLpNorm (v i) p μ) j hq.ne'

private lemma maxBound [NeZero d] {h : ℝ} (hw : Hyp a h w) (hq : 1 < q) (t : Bool) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : ℕ → Euclidean d → ℂ, (∀ j, Measurable (f j)) →
      mixed t (weighted w) (.ofReal h) q (fun j x => ‖f j x‖ₑ) < ∞ →
      mixed t (weighted w) (.ofReal h) q (fun j => maximal a (f j)) ≤
        C * mixed t (weighted w) (.ofReal h) q (fun j x => ‖f j x‖ₑ) := by
  have hq0 := zero_lt_one.trans hq
  cases t
  · obtain ⟨C,H⟩ := WeightedAverages.scalar hw
    refine ⟨C,ENNReal.coe_lt_top,fun f hf hfin => ?_⟩
    have hmem (j : ℕ) : MemLp (f j) (.ofReal h) (weighted w) := by
      unfold MemLp
      rw [← eLpNorm_enorm _ (hf j).aestronglyMeasurable]
      exact (component hq0 (fun i => (hf i).enorm) j).trans_lt hfin
    simp only [mixed,Bool.false_eq_true,↓reduceIte,eLpNorm_enorm _ (hf _).aestronglyMeasurable]
    rw [← eLpNorm_const_mul_ennreal_of_pos hq0]
    exact monoE (measurable_of_countable _) fun j => (H _ (hmem j)).2
  obtain ⟨C,H⟩ := WeightedAverages.vector hw hq
  refine ⟨C,ENNReal.coe_lt_top,fun f hf hfin => ?_⟩
  simp only [mixed,↓reduceIte,seqEq hq0] at hfin ⊢
  exact (H f (fun i => (hf i).aestronglyMeasurable)
    hfin).2

private lemma cont (hg : Balls a R g) (j : ℕ) : Continuous (g j) := by
  obtain ⟨_,_,h,_⟩ := hg j
  exact h.1.continuous

private lemma pMeas (hg : Balls a R g) (j : ℕ) :
    Measurable (fun x => factor s j * maximalRatio a j b (g j) x) := by
  apply measurable_const.mul
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro y
  exact (ENNReal.continuous_ofReal.comp (((cont hg j).comp (continuous_id.sub (continuous_const (y := y)))).norm.div_const (weight a j b y))).lowerSemicontinuous

private lemma mem (hp : 0 < p) (hq : 0 < q) (hg : Balls a R g)
    (hf : size t w s p q g < ∞) (j : ℕ) : MemLp (g j) p (spatial w p) := by
  have hm i := (cont hg i).measurable
  rw [sizeEq hp hm] at hf
  have H := (component (v := fun i x => factor s i * ‖g i x‖ₑ) hq (fun i => measurable_const.mul (hm i).enorm) j).trans_lt hf
  rw [eLpNorm_const_mul_ennreal_of_pos hp,eLpNorm_enorm _ (hm j).aestronglyMeasurable] at H
  unfold MemLp
  by_contra! h
  have hn : factor s j ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [top_unique h,ENNReal.mul_top hn] at H
  exact lt_irrefl _ H

private def input (s r : ℝ) (g : ℕ → Euclidean d → ℂ) (j : ℕ) (x : Euclidean d) : ℂ :=
  ↑(((2:ℝ) ^ ((j:ℝ)*s)) ^ r * ‖g j x‖ ^ r)

private lemma inputNorm (hr : 0 < r) (j : ℕ) (x : Euclidean d) :
    ‖input s r g j x‖ₑ = (factor s j * ‖g j x‖ₑ) ^ r := by
  rw [input,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_mul (by positivity),factor, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g j x)) hr.le,ofReal_norm]

private lemma inputMax (hr : 0 < r) (j : ℕ) (x : Euclidean d) :
    maximal a (input s r g j) x =
    factor s j ^ r * maximal a (fun z => (↑(‖g j z‖ ^ r) : ℂ)) x := by
  unfold maximal
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun l => iSup_congr fun hl => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le (show factor s j ≠ ∞ from ENNReal.ofReal_ne_top))]
  congr 1
  funext z
  rw [inputNorm hr,ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [← ofReal_norm (↑(‖g j z‖ ^ r) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,
    ofReal_norm]

private lemma bpos (ha : Valid a) (hr : 0 < r) (hb : Q a / r < b) : 0 ≤ b :=
  (div_nonneg (Finset.sum_nonneg fun i _ => zero_le_one.trans (ha i)) hr.le).trans hb.le

private lemma supBound [NeZero d] (_ha : Valid a) (hb : 0 ≤ b) (hg : Balls a R g)
    (j : ℕ) (x : Euclidean d) : maximalRatio a j b (g j) x ≤ eLpNorm (g j) ∞ volume := by
  have h (z) : ‖g j z‖ₑ ≤ eLpNormEssSup (g j) volume :=
    closure_minimal (Set.Subset.refl _) (isClosed_le (cont hg j).enorm continuous_const)
      (Measure.dense_of_ae (ae_le_eLpNormEssSup (f := g j) (μ := volume)) z)
  refine iSup_le fun y => ?_
  have hy := rhoNN a y
  have hw : 1 ≤ weight a j b y :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hb
  rw [eLpNorm_exponent_top (cont hg j).aestronglyMeasurable]
  exact (ENNReal.ofReal_le_ofReal (div_le_self (norm_nonneg _) hw)).trans
    ((ofReal_norm _).le.trans (h _))

private lemma infinity [NeZero d] (ha : Valid a) (hb : 0 ≤ b) (hg : Balls a R g) :
    mixed false (spatial w ∞) ∞ q (fun j x => factor s j * maximalRatio a j b (g j) x) ≤
      size false w s ∞ q g := by
  simp only [mixed,size,Bool.false_eq_true,↓reduceIte,bSize,spatial]
  apply monoE (measurable_of_countable _)
  intro j
  refine (monoE (pMeas (s := s) (b := b) hg j) (h := fun _ =>
    factor s j * eLpNorm (g j) ∞ volume) (fun x => mul_le_mul_right (supBound ha hb hg j x) _)).trans ?_
  rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ (NeZero.ne _), enorm_eq_self]

theorem peetre : peetreType := by
  intro d hd a ha w p q r b h t ht R s
  obtain ⟨hr,hr1,hp,hq,hw,hb⟩ := h
  have hr' := ENNReal.ofReal_pos.mpr hr
  have hp0 := hr'.trans hp
  have hq0 := hr'.trans hq
  by_cases htop : p = ∞
  · subst p
    have tf : t = false := by cases t <;> simp_all
    subst t
    exact ⟨1,by simp,fun g hg _ => by rw [one_mul]; exact infinity ha (bpos ha hr hb) hg⟩
  have hpr := (ENNReal.ofReal_lt_iff_lt_toReal hr.le htop).mp hp
  have hu : 1 < q / ENNReal.ofReal r :=
    (ENNReal.lt_div_iff_mul_lt (.inl hr'.ne') (.inl ENNReal.ofReal_ne_top)).mpr (by simpa)
  obtain ⟨D,hD,H⟩ := maxBound (hw htop) hu t
  rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_toReal htop] at H
  obtain ⟨C,hC,P⟩ := Peetre.powered ha R b r hr hr1 hb
  have hA : Ah a (p.toReal/r) w := by
    rcases (hw htop).2.2 with ⟨_,h⟩ | ⟨v,e,hv⟩
    · exact h
    rw [e]
    exact Diagonal.product a (hw htop).2.1 hv
  refine ⟨(C^r * D)^r⁻¹, (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hr.le hC.ne).lt_top hD).ne).lt_top,?_⟩
  intro g hg hf
  have hm i := (cont hg i).measurable
  have hi (j) : Measurable (input s r g j) := by
    unfold input
    have := hm j
    fun_prop
  have eq : mixed t (weighted w) (p / ENNReal.ofReal r) (q / ENNReal.ofReal r)
      (fun j x => ‖input s r g j x‖ₑ) = size t w s p q g ^ r := by
    simp_rw [inputNorm hr]
    rw [sizeEq hp0 hm,spatial,ite_eq_right htop]
    exact powM hq0 (fun j => measurable_const.mul (hm j).enorm) hr
  have bound := H _ hi (eq.trans_lt (ENNReal.rpow_ne_top_of_nonneg hr.le hf.ne).lt_top)
  rw [eq] at bound
  rw [spatial,ite_eq_right htop,← (ENNReal.strictMono_rpow_of_pos hr).le_iff_le,
    ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.rpow_inv_rpow hr.ne',
    ← powM hq0 (pMeas hg) hr,mul_assoc]
  refine le_trans ?_ (mul_le_mul_right bound _)
  rw [← smulM (zero_lt_one.trans ((ENNReal.lt_div_iff_mul_lt (.inl hr'.ne')
    (.inl ENNReal.ofReal_ne_top)).mpr (by simpa using hp))) (zero_lt_one.trans hu)]
  refine monoM (zero_lt_one.trans hu) (fun j => (pMeas hg j).pow_const r) ?_
  intro j x
  obtain ⟨u,hs,hg'⟩ := hg j
  have hj := mem hp0 hq0 hg hf j
  rw [spatial,ite_eq_right htop] at hj
  have hpoint := (P j u hs _ hg' (.inr ⟨p.toReal,w,hpr,hA,by
    rwa [ENNReal.ofReal_toReal htop]⟩) x).2
  rw [inputMax hr,ENNReal.mul_rpow_of_nonneg _ _ hr.le,mul_left_comm]
  apply mul_le_mul_right
  have hh := ENNReal.rpow_le_rpow hpoint hr.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hr.le,one_div,ENNReal.rpow_inv_rpow hr.ne'] at hh

private def back {X : Type} [Zero X] (f : ℕ → X) : ℕ → X
  | 0 => 0
  | k+1 => f k

private lemma shiftSeq (hq : 0 < q) (f : ℕ → ℝ≥0∞) :
    eLpNorm (back f) q Measure.count ≤ eLpNorm f q Measure.count ∧
    eLpNorm (fun k => f (k+1)) q Measure.count ≤ eLpNorm f q Measure.count := by
  simp only [seqEq hq,seqNorm]
  split
  · constructor
    · refine iSup_le fun k => ?_
      cases k with
      | zero => exact zero_le
      | succ k => exact le_iSup f k
    exact iSup_le fun k => le_iSup f (k+1)
  rename_i ht
  constructor
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp [back, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq.ne' ht)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun k => f k ^ q.toReal)

private lemma shiftM (hq : 0 < q) (hv : ∀ j, Measurable (v j)) :
    mixed t μ p q (back v) ≤ mixed t μ p q v ∧
    mixed t μ p q (fun k => v (k+1)) ≤ mixed t μ p q v := by
  have hm : ∀ j, Measurable (back v j) := by
    rintro (_|j)
    · exact measurable_const
    exact hv j
  unfold mixed
  split
  · constructor
    · apply monoE (seqMeas hq hm)
      intro x
      have e : (fun j => back v j x) = back (fun j => v j x) := by funext j; cases j <;> rfl
      rw [e]
      exact (shiftSeq hq _).1
    exact monoE (seqMeas hq (v := fun j => v (j+1)) (fun j => hv _))
      fun x => (shiftSeq hq (fun j => v j x)).2
  have e : (fun j => eLpNorm (back v j) p μ) = back (fun j => eLpNorm (v j) p μ) := by
    funext j
    cases j <;> simp [back]
  rw [e]
  exact shiftSeq hq _

private lemma addM (hp : 0 < p) (hq : 0 < q) (hv : ∀ j, Measurable (v j))
    (hu : ∀ j, Measurable (u j)) :
    mixed t μ p q (v + u) ≤ ENNReal.LpAddConst p * ENNReal.LpAddConst q *
      (mixed t μ p q v + mixed t μ p q u) := by
  unfold mixed
  split
  · rw [mul_comm (ENNReal.LpAddConst p),mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (eLpNorm_add_le' p) _)
    rw [← eLpNorm_const_mul_ennreal_of_pos hp]
    exact monoE (seqMeas hq (v := v + u) (fun j => (hv j).add (hu j)))
      fun x => eLpNorm_add_le' (f := fun j => v j x) (g := fun j => u j x) q
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_add_le' q) _)
  rw [← eLpNorm_const_mul_ennreal_of_pos hq]
  exact monoE (measurable_of_countable _) fun j => eLpNorm_add_le' p

/-- Iterating the two adjacent shifts gives a majorant of every entry in a window. -/
private lemma window (t : Bool) (μ : Measure (Euclidean d)) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v : ℕ → Euclidean d → ℝ≥0∞,
    (∀ j, Measurable (v j)) → ∃ u : ℕ → Euclidean d → ℝ≥0∞,
      (∀ j, Measurable (u j)) ∧ mixed t μ p q u ≤ C * mixed t μ p q v ∧
      ∀ k j : ℕ, k - j + (j - k) ≤ N → ∀ x, v j x ≤ u k x := by
  induction N with
  | zero =>
    refine ⟨1,by simp,fun v hv => ⟨v,hv,by simp,?_⟩⟩
    intro k j hj x
    rw [show j = k by omega]
  | succ N ih =>
    obtain ⟨C,hC,H⟩ := ih
    let A := ENNReal.LpAddConst p * ENNReal.LpAddConst q
    have hA : A < ∞ := ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _) (ENNReal.LpAddConst_lt_top _)
    refine ⟨A * (A * (C+C) + C),?_,?_⟩
    · exact ENNReal.mul_lt_top hA (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top hA (ENNReal.add_lt_top.mpr ⟨hC,hC⟩),hC⟩)
    intro v hv
    obtain ⟨u,hu,hub,hle⟩ := H v hv
    let z := fun j => u (j+1)
    have hz (j) : Measurable (z j) := hu _
    have hl (j) : Measurable (back u j) := by
      cases j
      · exact measurable_const
      exact hu _
    refine ⟨u + back u + z,fun i => ((hu i).add (hl i)).add (hz i),?_,?_⟩
    · obtain ⟨h₁,h₂⟩ := shiftM (t := t) (μ := μ) (p := p) hq hu
      refine (addM hp hq (v := u + back u) (fun i => (hu i).add (hl i)) hz).trans ?_
      rw [mul_assoc A,add_mul,mul_assoc A,add_mul]
      exact mul_le_mul_right (add_le_add ((addM hp hq hu hl).trans
        (mul_le_mul_right (add_le_add hub (h₁.trans hub)) _)) (h₂.trans hub)) _
    intro k j hj x
    change v j x ≤ u k x + back u k x + u (k+1) x
    rcases lt_trichotomy k j with h|h|h
    · exact (hle (k+1) j (by omega) x).trans le_add_self
    · exact (hle k j (by omega) x).trans (le_self_add.trans le_self_add)
    cases k with
    | zero => omega
    | succ k => exact (hle k j (by omega) x).trans (le_add_self.trans le_self_add)

private lemma filterMeas (a : Axis d) (L : Test d) (hg : Balls a R g) (j : ℕ) :
    Measurable (filtered a L j (g j)) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  exact ((continuous_const (y := ((2:ℝ)^j)^Q a)).smul (L.continuous.comp
    ((dilation a (2^j)).continuous_of_finiteDimensional.comp continuous_snd))).mul
      ((cont hg j).comp (continuous_fst.sub continuous_snd))

private lemma atZero [NeZero d] (a : Axis d) (j : ℕ) (b : ℝ) (f : Euclidean d → ℂ)
    (x : Euclidean d) (ha : Valid a) : ‖f x‖ₑ ≤ maximalRatio a j b f x := by
  have h : rho a 0 = 0 := by
    have h0 (i : Fin d) : 1 / a i ≠ 0 := (one_div_pos.mpr (zero_lt_one.trans_le (ha i))).ne'
    have hz (i : Fin d) : |(0 : Euclidean d) i| ^ (1 / a i) = 0 := by
      change |(0:ℝ)| ^ (1 / a i) = 0
      rw [abs_zero,Real.zero_rpow (h0 i)]
    simp only [rho,hz,ciSup_const]
  refine le_iSup_of_le 0 ?_
  simp [weight,h]

private lemma factorBound {k j N : ℕ} (h : k - j + (j - k) ≤ N) (s : ℝ) :
    factor s k ≤ ENNReal.ofReal ((2:ℝ)^((N:ℝ)*|s|)) * factor s j := by
  unfold factor
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← sub_le_iff_le_add,← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> exact_mod_cast (by omega)

theorem shifted : shiftedType := by
  intro d hd a ha w p q r b h t ht R s N F hF
  obtain ⟨C,hC,H⟩ := peetre ha h t ht R s
  obtain ⟨hr,_,hp,hq,_,hb⟩ := h
  have hp0 := (ENNReal.ofReal_pos.mpr hr).trans hp
  have hq0 := (ENNReal.ofReal_pos.mpr hr).trans hq
  obtain ⟨D,hD,HD⟩ := Peetre.convolution ha b (bpos ha hr hb) F hF
  obtain ⟨E,hE,HE⟩ := window t (spatial w p) hp0 hq0 N
  let A := ENNReal.ofReal ((2:ℝ)^((N:ℝ)*|s|))
  let K : ℝ≥0∞ := (↑(2*N+1 : ℕ)) * (A * D)
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
  refine ⟨K * (E * C),ENNReal.mul_lt_top hK (ENNReal.mul_lt_top hE hC),?_⟩
  intro g hg hf S L hL
  obtain ⟨u,_,hu,hle⟩ := HE _ (pMeas (b := b) (s := s) hg)
  let f := fun k x => ∑ j ∈ S k, filtered a (L k j) j (g j) x
  have hm (k) : Measurable (f k) := Finset.measurable_fun_sum _ fun j _ =>
    filterMeas a (L k j) hg j
  rw [sizeEq hp0 hm,mul_assoc K,mul_assoc E]
  refine le_trans ?_ (mul_le_mul_right (hu.trans (mul_le_mul_right (H g hg hf) E)) K)
  rw [← smulM hp0 hq0]
  refine monoM hq0 (v := fun k x => factor s k * ‖f k x‖ₑ)
    (fun k => measurable_const.mul (hm k).enorm) ?_
  intro k x
  have hc : (S k).card ≤ 2*N+1 := by
    have sub : S k ⊆ Finset.Icc (k-N) (k+N) := by
      intro j hj
      have := (hL k j hj).1
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  unfold f
  refine (mul_le_mul_right (enorm_sum_le _ _) _).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (A * D * u k x) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul,show K = (↑(2*N+1 : ℕ) : ℝ≥0∞) * (A * D) from rfl,mul_assoc _ (A * D) (u k x)]
    exact mul_le_mul_left (Nat.cast_le.mpr hc) _
  intro j hj
  obtain ⟨hkj,hFj⟩ := hL k j hj
  have e := (atZero a j b (filtered a (L k j) j (g j)) x ha).trans
    (HD _ hFj j (g j) x)
  refine (mul_le_mul' (factorBound hkj s) e).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_right (hle k j hkj x) _

end JointAnalysis.AN11.WeightedBlocks
