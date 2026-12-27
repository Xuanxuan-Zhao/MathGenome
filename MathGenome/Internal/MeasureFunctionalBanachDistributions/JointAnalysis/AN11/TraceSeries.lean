import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TraceSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceBlocks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BallSum
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap
open P102.Specs.U3 (Euclidean WeakTempered Test)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.ScaledKernels Specs.JointAnalysis.AN11.WeightedBlocks
open Specs.JointAnalysis.AN11.TraceSeries
open Specs.JointAnalysis.AN11.Peetre (Represents)
open AN06.Fourier.Tempered
namespace JointAnalysis.AN11.TraceSeries
open private profile from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries
open private absolute from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BallSum
open private unique from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreIntegral
set_option maxHeartbeats 800000
variable {n d : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private lemma estimate (h : Range t a γ s p q) (R : ℝ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ g, Balls a R g →
    eLpNorm (fun j => factor (s - sigma a γ p) j * eLpNorm (slice (g j)) p volume)
      (if t then p else q) Measure.count ≤ K * size t (weight γ) s p q g := by
  cases t
  · obtain ⟨K,hK,H⟩ := TraceBlocks.single (a := a) (γ := γ) (p := p)
      ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,le_rfl⟩ R
    refine ⟨K,hK,fun g hg => ?_⟩
    change _ ≤ K * bSize (weight γ) s p q g
    unfold bSize
    rw [← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le h.1.2.2.2.2)]
    apply eLpNorm_mono_enorm (measurable_of_countable _).aestronglyMeasurable
    intro j
    obtain ⟨u,hu,he⟩ := hg j
    have eq : factor (s - sigma a γ p) j * factor (sigma a γ p) j = factor s j := by
      unfold factor
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
      ring_nf
    simp only [enorm_eq_self]
    grw [H j u hu _ he]
    rw [← eq]
    exact le_of_eq (by ac_rfl)
  · exact TraceBlocks.sequence ⟨h.1,h.2.1 rfl⟩ R s

omit [Fact (1 ≤ p)] in
private lemma index_le (h : Range t a γ s p q) : 1 ≤ if t then p else q := by
  split
  · exact h.1.2.2.2.1
  · exact h.1.2.2.2.2

private lemma prepare (h : Range t a γ s p q) {R : ℝ} {g : ℕ → Euclidean (n+1) → ℂ}
    (_hg : Balls a R g) {B : ℝ≥0∞} (hB : B < ∞)
    (H : eLpNorm (fun j => factor (s - sigma a γ p) j * eLpNorm (slice (g j)) p volume)
      (if t then p else q) Measure.count ≤ B) :
    ∃ hm : ∀ j, MemLp (slice (g j)) p volume,
      Summable (fun j => ‖(hm j).toLp _‖) ∧
      (s = sigma a γ p → ‖∑' j, (hm j).toLp _‖ₑ ≤ B) := by
  have hu := index_le h
  have hm (j) : MemLp (slice (g j)) p volume := by
    unfold MemLp
    have hj := (enorm_le_eLpNorm_count
      (fun j => factor (s - sigma a γ p) j * eLpNorm (slice (g j)) p volume) j
        (zero_lt_one.trans_le hu).ne').trans_lt (H.trans_lt hB)
    by_contra! e
    rw [top_unique e, enorm_eq_self, factor, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hj
    exact lt_irrefl _ hj
  refine ⟨hm,?_⟩
  rcases h.2.2 with hs | ⟨hs,he⟩
  · refine ⟨absolute (fun j => (hm j).toLp _) (sub_pos.mpr hs) hu ?_,
      fun e => (hs.ne e.symm).elim⟩
    simpa only [Lp.enorm_toLp] using H.trans_lt hB
  · rw [he,hs,sub_self,eLpNorm_one_eq_lintegral_enorm (measurable_of_countable _).aestronglyMeasurable,lintegral_count] at H
    simp only [factor,mul_zero,Real.rpow_zero,ENNReal.ofReal_one,one_mul,enorm_eq_self] at H
    have ht : ∑' j, ‖(hm j).toLp _‖ₑ ≤ B := by simpa only [Lp.enorm_toLp] using H
    exact ⟨by simpa only [toReal_enorm] using ENNReal.summable_toReal (ht.trans_lt hB).ne,
      fun _ => enorm_tsum_le_tsum_enorm.trans ht⟩

private lemma absArray (h : Range t a γ s p q) {R : ℝ} {g : ℕ → Euclidean (n+1) → ℂ}
    (hg : Balls a R g) (hf : size t (weight γ) s p q g < ∞) : ∃ v, Absolute p g v := by
  obtain ⟨K,hK,H⟩ := estimate h R
  obtain ⟨hm,hs,_⟩ := prepare h hg (ENNReal.mul_lt_top hK hf) (H g hg)
  exact ⟨_,hm,hs,hs.of_norm.hasSum⟩

section Geometry
variable [NeZero d] {b : Axis d} {φ : ℕ → Symbol d}

private lemma bands (ha : Valid b) (hφ : Admissible b φ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j x, x ∈ tsupport (φ j).val →
      rho b x ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho b x) := by
  obtain ⟨m,hm,he⟩ := profile hφ
  have hr : Continuous (rho b) := by
    unfold rho
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    apply Continuous.finset_sup'_apply (f := fun i (x : Euclidean d) => |x i| ^ (1 / b i))
    intro i _
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).abs.rpow_const
      (fun _ => Or.inr (by have := ha i; positivity))
  obtain ⟨C,hC⟩ := (((φ 0).property.2.union m.property.2).image hr).bddAbove
  have hl : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport m.val, c ≤ rho b x := by
    rcases (tsupport m.val).eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨z,hz,hmin⟩ := m.property.2.exists_isMinOn h hr.continuousOn
    refine ⟨rho b z,?_,fun x hx => hmin hx⟩
    have hn : z ≠ 0 := by
      rintro rfl
      exact (notMem_tsupport_iff_eventuallyEq.mpr hm) hz
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! H
      exact hn (by ext i; exact H i)
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hi) (1 / b i)).trans_le
      (le_ciSup (Set.finite_range (fun k => |z k| ^ (1 / b k))).bddAbove i)
  obtain ⟨c,hc,hl⟩ := hl
  refine ⟨c,max C 1,hc,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  rintro (_|j) x hx
  · simpa using (show rho b x ≤ max C 1 from (hC ⟨x,Or.inl hx,rfl⟩).trans (le_max_left _ _))
  rw [he] at hx
  let D := dilation b ((2:ℝ)^(j+1))⁻¹
  have hd : D x ∈ tsupport m.val := by
    by_contra H
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    exact (D.continuous_of_finiteDimensional.tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.mp H)
  have hu : rho b (D x) ≤ max C 1 := (hC ⟨_,Or.inr hd,rfl⟩).trans (le_max_left _ _)
  have hh := hl _ hd
  dsimp only [D] at hu hh
  rw [Diagonal.homogeneous ha (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm] at hu
  rw [Diagonal.homogeneous ha (by positivity),le_inv_mul_iff₀ (by positivity),mul_comm] at hh
  exact ⟨hu,fun _ => hh⟩

omit [NeZero d] in
private lemma localized (u : WeakTempered d) (j : ℕ) {S : Set (Euclidean d)}
    (hs : tsupport (φ j).val ⊆ S) : Supported (block φ j u) S := by
  intro η hη
  rw [block,multiplier_apply,ContinuousLinearEquiv.apply_symm_apply,multiply_apply]
  suffices SchwartzMap.smulLeftCLM ℂ (φ j).val η = 0 by rw [this,map_zero]
  ext x : 1
  rw [schwartzMultiply_apply (show (φ j).val.HasTemperateGrowth from
    ((φ j).property.2.toSchwartzMap (φ j).property.1).hasTemperateGrowth)]
  by_cases hx : x ∈ tsupport (φ j).val
  · rw [(hη x (hs hx)).self_of_nhds,mul_zero]; rfl
  rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]; rfl

end Geometry

private lemma liftSupport {R : ℝ} {g : ℕ → Euclidean (n+1) → ℂ}
    (hn : 0 < n) (ha : Valid a) (hg : Balls a R g)
    (hm : ∀ j, MemLp (slice (g j)) p volume) (j : ℕ) :
    Supported (regularLp ((hm j).toLp _)) {ξ | rho (tangentialAxis a) ξ ≤ R * 2^j} := by
  obtain ⟨u,hu,he⟩ := hg j
  obtain ⟨v,hv,h,e⟩ := TraceBlocks.support hn ha R j u hu _ he
  have heq : regularLp ((hm j).toLp _) = v := by
    rw [← e,regularLp_eq_iff]
    intro η
    rw [regularFunction_apply]
    apply integral_congr_ae
    filter_upwards [(hm j).coeFn_toLp] with x hx
    rw [hx]
  rw [heq]
  exact hv

theorem bounds : boundsType := by
  intro n t a γ s p q hp h φ hφ ψ hψ
  have hn : NeZero n := ⟨h.1.1.ne'⟩
  obtain ⟨c,R,_,_,H⟩ := bands h.1.2.1 hφ
  obtain ⟨K,hK,hest⟩ := estimate h R
  have aux : ∃ L : ℝ≥0∞, L < ∞ ∧ ∀ f : WeakTempered (n+1),
      let M := size t (weight γ) s p q (blockFun φ f)
      M < ∞ → ∀ hm : ∀ j, MemLp (slice (blockFun φ f j)) p volume,
      sigma a γ p < s →
      bSize 1 (s - sigma a γ p) p (if t then p else q)
        (blockFun ψ (regularLp (∑' j, (hm j).toLp _))) ≤ L * M := by
    by_cases hs : sigma a γ p < s
    · obtain ⟨L,hL,hball⟩ := Diagonal.ballSum (a := tangentialAxis a)
        (fun i => h.1.2.1 i.castSucc) hψ (sub_pos.mpr hs) (p := p) (index_le h) R
      refine ⟨L*K,ENNReal.mul_lt_top hL hK,?_⟩
      intro f M hf hm _
      have hg : Balls a R (blockFun φ f) := fun j =>
        ⟨_,localized f j (fun x hx => (H j x hx).1),(ScaledKernels.action φ f j).1⟩
      have hb := hball (fun j => (hm j).toLp _) (fun j η _ hη =>
        liftSupport h.1.1 h.1.2.1 hg hm j η fun x hx =>
          notMem_tsupport_iff_eventuallyEq.mp (hη x hx))
      dsimp only at hb
      simp_rw [Lp.enorm_toLp] at hb
      have hl := hest _ hg
      rw [mul_assoc]
      exact (hb (hl.trans_lt (ENNReal.mul_lt_top hK hf))).2.2.trans (by gcongr)
    exact ⟨0,ENNReal.zero_lt_top,fun _ _ _ h' => (hs h').elim⟩
  obtain ⟨L,hL,hb⟩ := aux
  refine ⟨max L K,max_lt hL hK,?_⟩
  intro f M hf
  have hg : Balls a R (blockFun φ f) := fun j =>
    ⟨_,localized f j (fun x hx => (H j x hx).1),(ScaledKernels.action φ f j).1⟩
  obtain ⟨hm,hs,he⟩ := prepare h hg (ENNReal.mul_lt_top hK hf) (hest _ hg)
  exact ⟨_,⟨hm,hs,hs.of_norm.hasSum⟩,⟨hm,hs.of_norm.hasSum⟩,
    fun h' => (hb f hf hm h').trans (by gcongr; exact le_max_left _ _),
    fun h' => (he h').trans (by gcongr; exact le_max_right _ _)⟩

section Components
variable {b : Axis d} {φ : ℕ → Symbol d}

private lemma growth (m : Symbol d) : m.val.HasTemperateGrowth :=
  (m.property.2.toSchwartzMap m.property.1).hasTemperateGrowth

private lemma preserved {S : Set (Euclidean d)} {u : WeakTempered d}
    (hu : Supported u S) (φ : ℕ → Symbol d) (k : ℕ) : Supported (block φ k u) S := by
  intro η hη
  rw [block,multiplier_apply,ContinuousLinearEquiv.apply_symm_apply,multiply_apply]
  apply hu
  intro x hx
  filter_upwards [hη x hx] with y hy
  rw [schwartzMultiply_apply (growth _),hy,mul_zero]

private lemma reblock (m : Symbol d) (φ : ℕ → Symbol d) (u : WeakTempered d) (k : ℕ)
    (h : multiplier m.val u = u) :
    block (fun _ => product m (φ k)) 0 u = block φ k u := by
  exact (TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (growth m) (growth (φ k)) u).symm.trans (congrArg (multiplier (φ k).val) h)

private lemma row [NeZero d] (ha : Valid b) (hφ : Admissible b φ)
    {R : ℝ} {j : ℕ} {u : WeakTempered d} {g : Euclidean d → ℂ}
    (hu : Supported u {ξ | rho b ξ ≤ R * 2^j}) (hg : Represents u g) (x : Euclidean d) :
    HasSum (fun k => blockFun φ u k x) (g x) := by
  obtain ⟨m,hm⟩ := ScaledKernels.cutoff ha R
  let ψ := fun _ : ℕ => rescale b j m
  have fixed (v) (hv : Supported v {ξ | rho b ξ ≤ R * 2^j}) (f) (hf : Represents v f) :
      blockFun ψ v 0 = f := by
    apply unique _ hf
    conv => lhs; rw [← ScaledKernels.reproduce ha R j m hm v hv]
    exact (ScaledKernels.action ψ _ 0).1
  have hh (k) := fixed _ (preserved hu φ k) _ (ScaledKernels.action φ u k).1
  simp_rw [← hh, ← fixed _ hu _ hg]
  unfold blockFun
  exact WeightedSeries.resolution ha hφ u _

open private combined from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ScaledKernels

private lemma filters (hφ : Admissible b φ) (m : Symbol d) (N : ℕ) :
    ∃ F : Set (Test d), F.Finite ∧ ∀ j k : ℕ, j - k + (k - j) ≤ N →
      ∃ L ∈ F, ∀ x, kernel (product (rescale b j m) (φ k)) x =
        (((2:ℝ)^j)^Q b) • L (dilation b (2^j) x) := by
  obtain ⟨l,_,he⟩ := profile hφ
  let G := fun n : Symbol d => (fun r => kernel (combined b m n r)) '' Set.Icc (-(N:ℤ)) N
  have hf (n) : (G n).Finite := (Set.finite_Icc _ _).image _
  refine ⟨G (φ 0) ∪ G l,(hf _).union (hf _),fun j k hj => ?_⟩
  have aux : ∃ n : Symbol d, (n = φ 0 ∨ n = l) ∧ φ k = rescale b k n := by
    cases k with
    | zero =>
      refine ⟨φ 0,Or.inl rfl,Subtype.ext ?_⟩
      funext x
      change (φ 0).val x = (φ 0).val (dilation b ((2:ℝ)^0)⁻¹ x)
      apply congrArg (φ 0).val
      ext i
      simp [dilation]
    | succ i => exact ⟨l,Or.inr rfl,he i⟩
  obtain ⟨n,hn,en⟩ := aux
  have hmem : kernel (combined b m n ((j:ℤ)-k)) ∈ G n :=
    ⟨_,⟨by omega,by omega⟩,rfl⟩
  refine ⟨_,show kernel (combined b m n ((j:ℤ)-k)) ∈ G (φ 0) ∪ G l from ?_,?_⟩
  · rcases hn with rfl|rfl
    · exact Or.inl hmem
    · exact Or.inr hmem
  rw [en,ScaledKernels.composition]
  exact ScaledKernels.scaling _ _ _

omit [Fact (1 ≤ p)] in
/-- Select one filter within a bounded distance of each input scale. The offset may vary. -/
private lemma selector [NeZero d] (ha : Valid b) (hφ : Admissible b φ)
    {w : Euclidean d → ℝ} (hw : Allowed b w) (hp : 0 < p) (hq : 0 < q)
    (ht : t = true → p ≠ ∞) {R : ℝ} {u : ℕ → WeakTempered d}
    {g : ℕ → Euclidean d → ℂ} (hu : ∀ j, Supported (u j) {ξ | rho b ξ ≤ R * 2^j})
    (hg : ∀ j, Represents (u j) (g j)) (hf : size t w s p q g < ∞)
    (N : ℕ) (k : ℕ → ℕ) (hk : ∀ j, j - k j + (k j - j) ≤ N) :
    size t w s p q (fun j => blockFun φ (u j) (k j)) < ∞ := by
  obtain ⟨m,hm⟩ := ScaledKernels.cutoff ha R
  obtain ⟨F,hF,H⟩ := filters hφ m N
  choose L hL he using fun j => H j (k j) (hk j)
  obtain ⟨r,b',hr⟩ := WeightedBlocks.choose ha hw hp hq
  obtain ⟨C,hC,h⟩ := WeightedBlocks.shifted ha hr t ht R s 0 F
    (fun i l => (hF.image (SchwartzMap.seminorm ℂ i l)).bddAbove.imp
      fun B hB x hx => hB ⟨x,hx,rfl⟩)
  have hb := h g (fun j => ⟨_,hu j,hg j⟩) hf (fun j => {j}) (fun j _ => L j)
    (by intro i j hj; simp only [Finset.mem_singleton] at hj; subst j; simp [hL])
  simp only [Finset.sum_singleton] at hb
  refine lt_of_eq_of_lt (congrArg (size t w s p q) ?_) (hb.trans_lt (ENNReal.mul_lt_top hC hf))
  funext j x
  let ψ := fun _ : ℕ => product (rescale b j m) (φ (k j))
  have eq : blockFun φ (u j) (k j) = blockFun ψ (u j) 0 := by
    apply unique (ScaledKernels.action φ (u j) (k j)).1
    rw [← reblock _ _ _ _ (ScaledKernels.reproduce ha R j m hm _ (hu j))]
    exact (ScaledKernels.action ψ _ 0).1
  obtain ⟨η,hη,hx⟩ := (ScaledKernels.action ψ (u j) 0).2.2 x
  obtain ⟨hg',eg⟩ := hg j
  rw [eq,hx,← eg,regularFunction_apply,filtered,← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  rw [hη,sub_sub_cancel,he]
end Components

private lemma gap {A B : ℝ} (hA : 0 < A) :
    ∃ N : ℕ, ∀ i j : ℕ, A * 2^i ≤ B * 2^j → i ≤ j + N := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (B/A) (by norm_num : (1:ℝ) < 2)
  refine ⟨N,fun i j h => ?_⟩
  by_contra! e
  have h' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hA).mp hN)
    (show (0:ℝ) < 2^j by positivity)
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) e.le) hA.le
  rw [pow_add] at hh
  exact (h.trans_lt h').not_ge (by convert hh using 1; ring)

private lemma overlap {φ : ℕ → Symbol (n+1)} (ha : Valid a) (hφ : Admissible a φ)
    {c C : ℝ} (hc : 0 < c) {u : ℕ → WeakTempered (n+1)}
    (hu : ∀ j, Supported (u j) {ξ | rho a ξ ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a ξ)}) :
    ∃ N : ℕ, ∀ j k : ℕ, N < j - k + (k - j) → traceBlock φ (u j) k = 0 := by
  obtain ⟨r,R,hr,_,hb⟩ := bands ha hφ
  obtain ⟨M,hM⟩ := gap (B := R) hc
  obtain ⟨L,hL⟩ := gap (B := C) hr
  refine ⟨M+L,fun j k h => ?_⟩
  funext x
  unfold traceBlock slice blockFun
  apply hu j
  rintro ξ ⟨hξ,hξ'⟩
  have hn : ξ ∉ tsupport (φ k).val := by
    intro he
    obtain ⟨h₁,h₂⟩ := hb k ξ he
    have hj : j ≤ k + M := by
      by_cases hj : j = 0
      · omega
      exact hM j k ((hξ' hj).trans h₁)
    have hk : k ≤ j + L := by
      by_cases hk : k = 0
      · omega
      exact hL k j ((h₂ hk).trans hξ)
    omega
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
  exact mul_eq_zero_of_right _ hy

/-- Bound each row by its cardinality times a maximal entry, then sum the selected entries. -/
private lemma across (N : ℕ) (f : ℕ × ℕ → Euclidean n → ℂ)
    (hz : ∀ j k, N < j - k + (k - j) → f (j,k) = 0)
    (hs : ∀ k : ℕ → ℕ, (∀ j, j - k j + (k j - j) ≤ N) →
      ∃ h : ∀ j, MemLp (f (j,k j)) p volume, Summable (fun j => ‖(h j).toLp _‖)) :
    ∃ h : ∀ i, MemLp (f i) p volume, Summable (fun i => ‖(h i).toLp _‖) := by
  have h (i) : MemLp (f i) p volume := by
    rcases i with ⟨j,k⟩
    by_cases he : N < j - k + (k - j)
    · rw [hz _ _ he]; exact MemLp.zero
    obtain ⟨hm,_⟩ := hs (fun l => if l = j then k else l) (by intro l; split <;> omega)
    simpa using hm j
  let b := fun i => ‖(h i).toLp _‖
  refine ⟨h,(summable_prod_of_nonneg (f := b) (fun i => norm_nonneg _)).mpr ?_⟩
  let S := fun j => Finset.Icc (j-N) (j+N)
  have h0 (j k) (hk : k ∉ S j) : b (j,k) = 0 := by
    simp only [S,Finset.mem_Icc] at hk
    simp [b,Lp.norm_toLp,hz j k (by omega)]
  have hne (j) : (S j).Nonempty := ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  choose k hk hmax using fun j => Finset.exists_max_image (S j) (fun l => b (j,l)) (hne j)
  obtain ⟨hm,hs'⟩ := hs k (by
    intro j
    have := Finset.mem_Icc.mp (hk j)
    omega)
  refine ⟨fun j => summable_of_ne_finset_zero (h0 j),
    (hs'.mul_left ((2*N+1 : ℕ) : ℝ)).of_nonneg_of_le
      (fun j => tsum_nonneg fun l => norm_nonneg _) ?_⟩
  intro j
  rw [tsum_eq_sum (h0 j)]
  refine (Finset.sum_le_card_nsmul _ _ _ (hmax j)).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast (show (S j).card ≤ 2*N+1 by simp only [S,Nat.card_Icc]; omega)

private lemma sumLp {f : ℕ → Euclidean n → ℂ} {g : Euclidean n → ℂ}
    (hm : ∀ j, MemLp (f j) p volume) (hs : Summable (fun j => ‖(hm j).toLp _‖))
    (he : ∀ x, HasSum (fun j => f j x) (g x)) :
    ∃ h : MemLp g p volume, HasSum (fun j => (hm j).toLp _) (h.toLp _) := by
  let v := fun j => (hm j).toLp _
  have hae : ⇑(∑' j, v j) =ᵐ[volume] g := by
    filter_upwards [Lp.hasSum_coeFn_tsum (f := v) (tsum_enorm_ne_top_iff_summable_norm.mpr hs),
      ae_all_iff.mpr (fun j => (hm j).coeFn_toLp)] with x hx hx'
    exact hx.unique ((he x).congr_fun fun j => hx' j)
  have hg : MemLp g p volume := (memLp_congr_ae hae).mp (Lp.memLp _)
  refine ⟨hg,?_⟩
  have eq : hg.toLp _ = ∑' j, v j := Lp.ext (hg.coeFn_toLp.trans hae.symm)
  rw [eq]
  exact hs.of_norm.hasSum

theorem synthesis : synthesisType := by
  intro n t a γ s p q hp h φ hφ c C hc _ u g hg hu hf f he
  have ha := h.1.2.1
  have hb (j) : Supported (u j) {ξ | rho a ξ ≤ C * 2^j} :=
    fun η hη => hu j η fun x hx => hη x hx.1
  obtain ⟨N,hN⟩ := overlap ha hφ hc hu
  obtain ⟨hd,hs⟩ := across (p := p) N (fun i => traceBlock φ (u i.1) i.2) hN (by
    intro k hk
    have hm := selector ha hφ (PowerModel.allowed a h.1.2.2.1)
      (zero_lt_one.trans_le h.1.2.2.2.1) (zero_lt_one.trans_le h.1.2.2.2.2)
      (fun e => (h.2.1 e).ne) hb hg hf N k hk
    have H : Balls a C (fun j => blockFun φ (u j) (k j)) :=
      fun j => ⟨_,preserved (hb j) φ (k j),(ScaledKernels.action φ (u j) (k j)).1⟩
    obtain ⟨_,hm',hs',_⟩ := absArray h H hm
    exact ⟨hm',hs'⟩)
  refine ⟨⟨hd,hs⟩,?_⟩
  let v := fun i => (hd i).toLp _
  have H : HasSum v (∑' i, v i) := hs.of_norm.hasSum
  obtain ⟨z,hm,habs,hz⟩ := absArray h (R := C) (fun j => ⟨_,hb j,hg j⟩) hf
  have rows (j) : HasSum (fun k => v (j,k)) ((hm j).toLp _) :=
    (sumLp (g := slice (g j)) (fun k => hd (j,k)) (hs.prod_factor j)
      (fun x => row ha hφ (hb j) (hg j) (joinPoint x 0))).choose_spec
  have cols (k) : ∃ h' : MemLp (traceBlock φ f k) p volume,
      HasSum (fun j => v (j,k)) (h'.toLp _) := by
    apply sumLp (fun j => hd (j,k)) (hs.prod_symm.prod_factor k)
    intro x
    unfold traceBlock slice blockFun
    exact he _
  choose h' hh using cols
  refine ⟨z,⟨hm,habs,hz⟩,h',?_⟩
  rw [hz.unique (H.prod_fiberwise rows)]
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr H).prod_fiberwise hh

theorem independent : independentType := by
  intro n t a γ s p q hp h φ hφ f hf
  have ha := h.1.2.1
  obtain ⟨c,C,hc,hC,hb⟩ := bands ha hφ
  have aux (ψ) (hψ : Admissible a ψ) :=
    (synthesis h hψ c C hc hC (fun j => block φ j f) (blockFun φ f)
      (fun j => (ScaledKernels.action φ f j).1)
      (fun j => localized f j (hb j)) hf f (WeightedSeries.resolution ha hφ f)).2
  obtain ⟨v,⟨hm,_,hv⟩,_⟩ := aux φ hφ
  refine ⟨v,fun ψ hψ => ?_⟩
  obtain ⟨w,⟨_,_,hw⟩,ht⟩ := aux ψ hψ
  rw [hv.unique hw]
  exact ht


private lemma resolveTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {φ : ℕ → Symbol (n+1)} (ha : Valid a) (hφ : Admissible a φ)
    (B : Test (n+1) →L[ℂ] E) (η : Test (n+1)) :
    HasSum (fun j => B (transposeFilter (φ j) η)) (B η) := by
  obtain ⟨m,hm,he⟩ := profile hφ
  obtain ⟨Q,_,hQ⟩ := ScaledKernels.rapid ha m hm
    ((normSeminorm ℂ E).comp B.toLinearMap) B.continuous.norm 1
  have hs : Summable (fun j => B (transposeFilter (φ j) η)) := by
    apply Summable.of_norm
    rw [← summable_nat_add_iff 1]
    have ht := ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num)).mul_right (Q η))
    apply ((summable_nat_add_iff 1).mpr ht).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    rw [he,inv_pow]
    simpa only [pow_one] using! hQ (j+1) η
  suffices ∑' j, B (transposeFilter (φ j) η) = B η by rw [← this]; exact hs.hasSum
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  intro l
  exact (l.hasSum hs.hasSum).unique (WeightedSeries.resolution ha hφ (l.comp B) η)

private def inclusion : Euclidean n →L[ℝ] Euclidean (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => joinPoint x 0
      map_add' := by
        intros
        ext i
        cases i using Fin.lastCases <;> simp [joinPoint]
      map_smul' := by
        intros
        ext i
        cases i using Fin.lastCases <;> simp [joinPoint] }

open private proj from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceBlocks
private def restrictTest : Test (n+1) →L[ℂ] Test n :=
  SchwartzMap.compCLM ℂ inclusion.hasTemperateGrowth (by
    refine ⟨1,‖@proj n‖,fun x => ?_⟩
    have eq : proj (inclusion x) = x := by ext i; simp [proj,inclusion,joinPoint,tangential]
    have hl := (@proj n).le_opNorm (inclusion x)
    rw [eq] at hl
    rw [pow_one]
    exact hl.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))

private lemma schwartzBlock (φ : ℕ → Symbol d) (f : Test d) (j : ℕ) :
    blockFun φ (regularFunction f.hasTemperateGrowth) j =
      ⇑(SchwartzMap.fourierMultiplierCLM ℂ (φ j).val f) := by
  have reg (g : Test d) : regularFunction g.hasTemperateGrowth = (g : WeakTempered d) := by
    rw [← regularLp_toLp (p := 1),regularFunction_eq_iff]
    intro η
    rw [regularLp_apply]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 1 volume] with x hx
    rw [hx]
  rw [reg]
  apply unique (ScaledKernels.action φ _ j).1
  refine ⟨(SchwartzMap.fourierMultiplierCLM ℂ (φ j).val f).hasTemperateGrowth,?_⟩
  refine (reg (SchwartzMap.fourierMultiplierCLM ℂ (φ j).val f)).trans ?_
  exact (TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (growth (φ j)) f).symm

theorem schwartz : schwartzType := by
  intro n _ a ha φ hφ p hp f
  let F := AN06.Fourier.schwartzFourier (n+1)
  let L : Test (n+1) →L[ℂ] Lp ℂ p (volume : Measure (Euclidean n)) :=
    (SchwartzMap.toLpCLM ℂ ℂ p volume).comp restrictTest
  let I := F.symm.toContinuousLinearMap
  have hs := resolveTest ha hφ ((L.comp I).comp I) (F (F f))
  simp only [ContinuousLinearMap.comp_apply,I,ContinuousLinearEquiv.coe_coe,
    transposeFilter,F,ContinuousLinearEquiv.symm_apply_apply] at hs
  let g := fun j => SchwartzMap.fourierMultiplierCLM ℂ (φ j).val f
  have h (j) : traceBlock φ (regularFunction f.hasTemperateGrowth) j = ⇑(restrictTest (g j)) := by
    unfold traceBlock
    rw [schwartzBlock]
    rfl
  have hm (j) : MemLp (traceBlock φ (regularFunction f.hasTemperateGrowth) j) p volume :=
    by rw [h j]; exact (restrictTest (g j)).memLp p volume
  refine ⟨(restrictTest f).memLp p volume,hm,?_⟩
  change HasSum (fun j => L (g j)) (L f) at hs
  apply hs.congr_fun
  intro j
  apply Lp.ext
  exact (hm j).coeFn_toLp.trans ((EventuallyEq.of_eq (h j)).trans
    ((restrictTest (g j)).coeFn_toLp p volume).symm)

end JointAnalysis.AN11.TraceSeries
