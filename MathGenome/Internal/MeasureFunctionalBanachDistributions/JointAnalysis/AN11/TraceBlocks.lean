import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TraceBlocks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PowerModel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedBlocks
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace SchwartzMap
open P102.Specs.U3 (Euclidean WeakTempered Test)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.ScaledKernels Specs.JointAnalysis.AN11.WeightedBlocks
open Specs.JointAnalysis.AN11.TraceBlocks
open Specs.JointAnalysis.AN11.Peetre (Represents maximalRatio)
open AN06.Fourier.Tempered
namespace JointAnalysis.AN11.TraceBlocks
variable {n : ℕ}
private def proj : Euclidean (n+1) →L[ℝ] Euclidean n :=
  LinearMap.toContinuousLinearMap
    { toFun := tangential
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }

set_option maxHeartbeats 800000 in
private def liftTest (m : Test (n+1)) : Test n →L[ℂ] Test (n+1) :=
  SchwartzMap.mkCLM (fun f x => m x * (f ∘ proj) x)
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])
    (fun f => (m.smooth _).mul ((f.smooth _).comp proj.contDiff)) (by
      rintro ⟨k,l⟩
      let A := @proj n
      refine ⟨Finset.Iic (0,l), ∑ i ∈ Finset.range (l+1),
        (l.choose i : ℝ) * SchwartzMap.seminorm ℂ k i m * ‖A‖^(l-i), by positivity, ?_⟩
      intro f x
      dsimp only
      refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (m.smooth ⊤)
        ((f.smooth ⊤).comp A.contDiff) x (n := l) (by exact_mod_cast le_top)) (by positivity)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [A.iteratedFDeriv_comp_right (f.smooth ⊤) _ (WithTop.coe_le_coe.mpr (le_top : (↑(l-i) : ℕ∞) ≤ ⊤))]
      have H := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
        (m := (0,l)) (k := 0) le_rfl (Nat.sub_le l i) f (A x)
      simp only [pow_zero, one_mul] at H
      have h := (iteratedFDeriv ℝ (l-i) f (A x)).norm_compContinuousLinearMap_le (fun _ => A)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      grw [h, H]
      have h' := SchwartzMap.le_seminorm ℂ k i m x
      have hh := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (l.choose i))
      convert mul_le_mul_of_nonneg_right hh (show 0 ≤ ‖A‖^(l-i) *
        (Finset.Iic (0,l)).sup (schwartzSeminormFamily ℂ (Euclidean n) ℂ) f by positivity) using 1 <;> ac_rfl)
open private unique from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreIntegral
private lemma inner_proj (x : Euclidean n) (ξ : Euclidean (n+1)) :
    ⟪x, proj ξ⟫ = ⟪joinPoint x 0, ξ⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [joinPoint, proj, tangential]
private lemma rep {d : ℕ} {u : WeakTempered d} {S : Set (Euclidean d)}
    (hu : Supported u S) (m : Symbol d) (hm : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, m.val y = 1) :
    Represents u (blockFun (fun _ => m) u 0) := by
  obtain ⟨h,e⟩ := Diagonal.block_representation (fun _ => m) u 0
  refine ⟨h,e.trans ?_⟩
  change multiplier m.val u = u
  rw [multiplier_apply, ContinuousLinearEquiv.symm_apply_eq]
  ext φ
  rw [multiply_apply, ← sub_eq_zero, ← map_sub]
  apply hu
  intro x hx
  have ht : m.val.HasTemperateGrowth :=
    (m.property.2.toSchwartzMap m.property.1).hasTemperateGrowth
  filter_upwards [hm x hx] with y hy
  change SchwartzMap.smulLeftCLM ℂ m.val φ y - φ y = 0
  rw [schwartzMultiply_apply ht, hy, one_mul, sub_self]

theorem support : supportType := by
  intro n hn a ha R j u hu g hg
  have : NeZero n := ⟨hn.ne'⟩
  let r := R * 2^j
  have hp (x : Euclidean (n+1)) (hx : rho a x ≤ r) :
      rho (tangentialAxis a) (proj x) ≤ r := by
    refine ciSup_le fun i => le_trans ?_ hx
    exact le_ciSup (Set.finite_range (fun k => |x k| ^ (1 / a k))).bddAbove i.castSucc
  obtain ⟨m,hm⟩ := ScaledKernels.cutoff ha r
  obtain ⟨l,hl⟩ := ScaledKernels.cutoff (a := tangentialAxis a) (fun i => ha i.castSucc) r
  let M := m.property.2.toSchwartzMap m.property.1
  let T : WeakTempered n := ContinuousLinearMap.comp (AN06.Fourier.Tempered.fourier _ u) (liftTest M)
  let v := (AN06.Fourier.Tempered.fourier n).symm T
  have ev : AN06.Fourier.Tempered.fourier n v = T := (AN06.Fourier.Tempered.fourier n).apply_symm_apply T
  have hv : Supported v {ξ | rho (tangentialAxis a) ξ ≤ r} := by
    intro φ hφ
    rw [ev]
    apply hu
    intro x hx
    filter_upwards [(proj.continuous.tendsto x).eventually (hφ _ (hp x hx))] with y hy
    change m.val y * φ (proj y) = 0
    rw [hy,mul_zero]
  refine ⟨v,hv,?_⟩
  rw [unique hg (rep hu m hm)]
  suffices he : slice (blockFun (fun _ => m) u 0) = blockFun (fun _ => l) v 0 by
    rw [he]
    exact rep hv l hl
  funext x
  unfold slice blockFun
  rw [ev]
  change AN06.Fourier.Tempered.fourier _ u _ = AN06.Fourier.Tempered.fourier _ u (liftTest M _)
  rw [← sub_eq_zero, ← map_sub]
  apply hu
  intro ξ hξ
  filter_upwards [(proj.continuous.tendsto ξ).eventually (hl _ (hp ξ hξ))] with y hy
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
  change E ⟪joinPoint x 0,y⟫ * m.val y - m.val y * (E ⟪x,proj y⟫ * l.val (proj y)) = 0
  rw [hy, inner_proj, mul_one, mul_comm, sub_self]

private lemma splitMP :
    MeasurePreserving (fun z : ℝ × Euclidean n => joinPoint z.2 z.1)
      (volume.prod volume) volume := by
  have hp := (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm _).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (PiLp.volume_preserving_ofLp (Fin n))))
  convert hp using 1
  funext z
  ext i
  change Fin.snoc (α := fun _ => ℝ) (fun i => z.2 i) z.1 i = Fin.insertNth (α := fun _ => ℝ) (Fin.last n) z.1 (fun i => z.2 i) i
  simp

private def width (d : ℝ) (j : ℕ) := (2:ℝ) ^ (- (j:ℝ) * d)
private def strip (d : ℝ) (j : ℕ) := Set.Ico (width d j) (2 * width d j)

private lemma disj {d : ℝ} (hd : 1 ≤ d) :
    Pairwise (Function.onFun Disjoint (strip d)) := by
  have h {i j : ℕ} (hij : i < j) : Disjoint (strip d i) (strip d j) := by
    have hl : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hw : 2 * width d j ≤ width d i := by
      unfold width
      nth_rw 1 [← Real.rpow_one 2]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    exact Set.disjoint_left.mpr fun x hx hy => (hy.2.trans_le (hw.trans hx.1)).false
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim h fun he => (h he).symm

private lemma density {d t : ℝ} {j : ℕ} (ht : t ∈ strip d j) (γ : ℝ) :
    width d j ^ γ ≤ 2 ^ |γ| * linePower γ t := by
  have hw : 0 < width d j := by unfold width; positivity
  have h := hw.trans_le ht.1
  unfold linePower
  rw [abs_of_pos h]
  rcases le_total 0 γ with hg|hg
  · exact (Real.rpow_le_rpow hw.le ht.1 hg).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  rw [abs_of_nonpos hg, Real.rpow_neg (by norm_num), le_inv_mul_iff₀ (by positivity),
    ← Real.mul_rpow (by norm_num) hw.le]
  exact Real.rpow_le_rpow_of_nonpos h ht.2.le hg

private lemma scaling {p : ℝ≥0∞} (hp : 0 < p) (ht : p ≠ ∞)
    (a : Axis (n+1)) (γ s : ℝ) (j : ℕ) :
    factor (s - sigma a γ p) j ^ p.toReal =
    ENNReal.ofReal (width (a (Fin.last n)) j) *
      ENNReal.ofReal (width (a (Fin.last n)) j ^ γ) * factor s j ^ p.toReal := by
  have h := ENNReal.toReal_pos hp.ne' ht
  unfold factor sigma width
  rw [ite_eq_right ht, ENNReal.ofReal_rpow_of_nonneg (by positivity) h.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  simp only [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  field_simp
  ring

private lemma denom {a : Axis (n+1)} (ha : Valid a) {b : ℝ} (hb : 0 ≤ b)
    {j : ℕ} (x : Euclidean n) {t : ℝ} (ht : t ∈ strip (a (Fin.last n)) j)
    (g : Euclidean (n+1) → ℂ) :
    ‖slice g x‖ₑ ≤ ENNReal.ofReal (3 ^ b) * maximalRatio a j b g (joinPoint x t) := by
  let d := a (Fin.last n)
  let y := joinPoint x t - joinPoint x 0
  have hd : 1 ≤ d := ha _
  have hw : 0 < width d j := by unfold width; positivity
  have hr : rho a y ≤ 2 * ((2:ℝ)^j)⁻¹ := by
    apply ciSup_le
    intro i
    cases i using Fin.lastCases with
    | cast i =>
      have hi : 0 < 1 / a i.castSucc := one_div_pos.mpr (zero_lt_one.trans_le (ha _))
      have hy : y i.castSucc = 0 := by
        simp [y,joinPoint]
      rw [hy, abs_zero, Real.zero_rpow hi.ne']
      positivity
    | last =>
      have hy : y (Fin.last n) = t := by simp [y,joinPoint]
      rw [hy, abs_of_pos (hw.trans_le ht.1)]
      have hd0 : 0 < d := zero_lt_one.trans_le hd
      apply (Real.rpow_le_rpow (hw.trans_le ht.1).le ht.2.le (by positivity : 0 ≤ 1/d)).trans
      rw [Real.mul_rpow (by norm_num) hw.le, width, ← Real.rpow_mul (by norm_num),
        mul_assoc, mul_one_div_cancel hd0.ne', mul_one,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show 1/d ≤ 1 from (div_le_iff₀ hd0).mpr (by simpa))).trans (Real.rpow_one _).le
  have hn : 0 ≤ rho a y := (Real.rpow_nonneg (abs_nonneg _) _).trans
    (le_ciSup (Set.finite_range (fun i => |y i| ^ (1/a i))).bddAbove (Fin.last n))
  have hl : 1 + (2:ℝ)^j * rho a y ≤ 3 := by
    grw [hr]
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity)]
    norm_num
  unfold maximalRatio
  refine le_trans ?_ (mul_le_mul_right (le_iSup _ y) _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [show joinPoint x t - y = joinPoint x 0 from sub_sub_cancel _ _]
  unfold Specs.JointAnalysis.AN11.Peetre.weight slice
  grw [← Real.rpow_le_rpow (by positivity) hl hb]
  rw [mul_div_cancel₀ _ (by positivity)]

private lemma powNorm {X E : Type} [MeasurableSpace X] [TopologicalSpace E]
    [MeasurableSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [BorelSpace E] [ENorm E]
    {μ : Measure X} {p : ℝ≥0∞} (hp : 0 < p) (ht : p ≠ ∞) {f : X → E} (hf : Measurable f) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_eLpNorm' hp.ne' ht hf.aestronglyMeasurable,
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp.ne' ht)]

private lemma sliceCont {g : Euclidean (n+1) → ℂ} (hg : Continuous g) :
    Continuous (slice g) := by
  let L : Euclidean n →ₗ[ℝ] Euclidean (n+1) :=
    { toFun := fun x => joinPoint x 0
      map_add' := by
        intros
        ext i
        cases i using Fin.lastCases <;> simp [joinPoint]
      map_smul' := by
        intros
        ext i
        cases i using Fin.lastCases <;> simp [joinPoint] }
  exact hg.comp L.continuous_of_finiteDimensional

private lemma integrate {a : Axis (n+1)} (ha : Valid a) {γ s : ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (ht : p ≠ ∞) (g : ℕ → Euclidean (n+1) → ℂ) (hg : ∀ j, Continuous (g j))
    (V : Euclidean (n+1) → ℝ≥0∞) (hv : Measurable V) (B : ℝ≥0∞)
    (h : ∀ j x t, t ∈ strip (a (Fin.last n)) j →
      factor s j * ‖slice (g j) x‖ₑ ≤ B * V (joinPoint x t)) :
    eLpNorm (fun j => factor (s - sigma a γ p) j * eLpNorm (slice (g j)) p volume)
      p Measure.count ^ p.toReal ≤
      ENNReal.ofReal (2 ^ |γ|) * B ^ p.toReal * eLpNorm V p (spatial (weight γ) p) ^ p.toReal := by
  let d := a (Fin.last n)
  have hr := ENNReal.toReal_pos hp.ne' ht
  have hm : Measurable (fun x : Euclidean (n+1) => ENNReal.ofReal (weight γ x)) := by
    unfold weight linePower vertical
    fun_prop
  have hV : Measurable (fun x => ‖V x‖ₑ ^ p.toReal) := by simp only [enorm_eq_self]; fun_prop
  rw [powNorm hp ht (measurable_of_countable _), lintegral_count, powNorm hp ht hv,
    spatial, ite_eq_right ht, weighted, lintegral_withDensity_eq_lintegral_mul _ hm hV,
    ← splitMP.lintegral_comp (hm.mul hV)]
  erw [lintegral_prod _ ((hm.mul hV).comp splitMP.measurable).aemeasurable]
  let K := ENNReal.ofReal (2 ^ |γ|) * B ^ p.toReal
  let F := fun t : ℝ => ∫⁻ x : Euclidean n,
    ENNReal.ofReal (weight γ (joinPoint x t)) * ‖V (joinPoint x t)‖ₑ ^ p.toReal
  change _ ≤ K * ∫⁻ t, F t
  refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral (⋃ j, strip d j) F) K)
  rw [lintegral_iUnion (s := strip d) (fun _ => measurableSet_Ico) (disj (ha (Fin.last n))), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hs := (sliceCont (hg j)).measurable
  rw [enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hr.le, scaling hp ht,
    powNorm hp ht hs, mul_assoc, mul_assoc]
  have hw : 0 < width d j := by unfold width; positivity
  have he : volume (strip d j) = ENNReal.ofReal (width d j) := by
    rw [strip, Real.volume_Ico, show 2 * width d j - width d j = width d j by ring]
  have hk : Measurable F :=
    ((hm.mul hV).comp splitMP.measurable).lintegral_prod_right'
  rw [← he, mul_comm (volume _), ← setLIntegral_const, ← lintegral_const_mul K hk]
  refine setLIntegral_mono' measurableSet_Ico fun t ht' => ?_
  have hmj : Measurable (fun x : Euclidean n => joinPoint x t) :=
    splitMP.measurable.comp (measurable_const.prodMk measurable_id)
  unfold F
  rw [← mul_assoc, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul K (show Measurable (fun x : Euclidean n => ENNReal.ofReal (weight γ (joinPoint x t)) * ‖V (joinPoint x t)‖ₑ ^ p.toReal) from (hm.mul hV).comp hmj)]
  refine lintegral_mono fun x => ?_
  have hd := ENNReal.ofReal_le_ofReal (density ht' γ)
  rw [ENNReal.ofReal_mul (by positivity)] at hd
  have hx := ENNReal.rpow_le_rpow (h j x t ht') hr.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le] at hx
  have he' : weight γ (joinPoint x t) = linePower γ t := by simp [weight,vertical,joinPoint]
  rw [he', enorm_eq_self, mul_assoc]
  refine (mul_le_mul' hd hx).trans_eq ?_
  unfold K
  ac_rfl

open private seqMeas cont pMeas bpos from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedBlocks

theorem sequence : sequenceType := by
  rintro n a γ p q ⟨⟨hn,ha,hγ,hp,hq⟩,ht⟩ R s
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  have hpr := ENNReal.toReal_pos hp0.ne' ht.ne
  obtain ⟨r,b,hpar⟩ := WeightedBlocks.choose ha (PowerModel.allowed a hγ) hp0 hq0
  have hb := bpos ha hpar.1 hpar.2.2.2.2.2
  obtain ⟨C,hC,hP⟩ := WeightedBlocks.peetre ha hpar true (fun _ => ht.ne) R s
  let B := ENNReal.ofReal (3 ^ b)
  let K := ENNReal.ofReal (2 ^ |γ|) * B ^ p.toReal
  have hK : K < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hpr.le ENNReal.ofReal_ne_top)
  let D := K ^ p.toReal⁻¹ * C
  have hD : D < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK.ne) hC
  refine ⟨D+1, ENNReal.add_lt_top.mpr ⟨hD, ENNReal.one_lt_top⟩, ?_⟩
  intro g hg
  by_cases hf : fSize (weight γ) s p q g = ∞
  · rw [hf, ENNReal.mul_top (by positivity)]
    exact le_top
  have hP' := hP g hg (lt_top_iff_ne_top.mpr hf)
  let v := fun j x => factor s j * maximalRatio a j b (g j) x
  let V := fun x => eLpNorm (fun j => v j x) q Measure.count
  have hv : Measurable V := seqMeas hq0 (pMeas hg)
  have h := integrate (γ := γ) (s := s) ha hp0 ht.ne g (cont hg) V hv B (by
    intro j x t h
    refine (mul_le_mul_right (denom ha hb x h (g j)) _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (enorm_le_eLpNorm_count (fun i => v i (joinPoint x t)) j hq0.ne') _)
  refine le_trans ?_ (mul_le_mul_left (le_add_right le_rfl : D ≤ D+1) _)
  unfold D
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hP' (K ^ p.toReal⁻¹))
  apply (ENNReal.rpow_le_rpow_iff hpr).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ENNReal.rpow_inv_rpow hpr.ne']
  exact h

open private seqEq from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedBlocks

theorem single : singleType := by
  rintro n a γ p ⟨hn,ha,hγ,hp,_⟩ R
  have hp0 := zero_lt_one.trans_le hp
  by_cases ht : p = ∞
  · subst p
    refine ⟨1, ENNReal.one_lt_top, ?_⟩
    rintro j u hu g ⟨hg,_⟩
    have hc := hg.1.continuous
    simp only [sigma, ↓reduceIte, factor, mul_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, spatial, eLpNorm_exponent_top hc.aestronglyMeasurable,
      eLpNorm_exponent_top (sliceCont hc).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    filter_upwards with x
    exact closure_minimal (Set.Subset.refl _) (isClosed_le hc.enorm continuous_const)
      (Measure.dense_of_ae (ae_le_eLpNormEssSup (f := g) (μ := volume)) (joinPoint x 0))
  obtain ⟨C,hC,h⟩ := sequence (a := a) (γ := γ) (p := p) (q := ∞)
    ⟨⟨hn,ha,hγ,hp,le_top⟩, lt_top_iff_ne_top.mpr ht⟩ R (sigma a γ p)
  refine ⟨C,hC,?_⟩
  intro j u hu g hg
  let G : ℕ → Euclidean (n+1) → ℂ := fun i => if i = j then g else 0
  have hG : Balls a R G := by
    intro i
    unfold G
    split
    · subst i
      exact ⟨u,hu,hg⟩
    refine ⟨0, fun φ _ => by simp, by change Function.HasTemperateGrowth (fun _ : Euclidean (n+1) => (0:ℂ)); fun_prop, ?_⟩
    apply (regularFunction_eq_iff _ _).mpr
    intro φ
    simp
  have h1 := (enorm_le_eLpNorm_count (fun i =>
    factor (sigma a γ p - sigma a γ p) i * eLpNorm (slice (G i)) p volume) j hp0.ne').trans (h G hG)
  have h2 (x : Euclidean (n+1)) :
      eLpNorm (fun i => factor (sigma a γ p) i * ‖G i x‖ₑ) ∞ Measure.count =
      factor (sigma a γ p) j * ‖g x‖ₑ := by
    rw [seqEq (by simp)]
    simp only [Specs.JointAnalysis.AN11.CubeVector.seqNorm, ↓reduceIte]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      by_cases hi : i = j <;> simp [G,hi]
    · refine le_iSup_of_le j ?_
      simp [G]
  unfold fSize at h1
  simp_rw [h2] at h1
  rw [eLpNorm_const_mul_ennreal_of_pos hp0,
    eLpNorm_enorm _ (Classical.choose hg).1.continuous.aestronglyMeasurable,
    ← mul_assoc] at h1
  simpa [factor,G] using h1
end JointAnalysis.AN11.TraceBlocks
