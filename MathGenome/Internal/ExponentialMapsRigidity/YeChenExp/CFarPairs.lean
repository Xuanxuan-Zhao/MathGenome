import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFarPairs
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMoments
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFiber
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMomentDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVariation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Interval

namespace YeChenExp

open Specs.YeChenExp.CFarPairs
open Specs.YeChenExp.CShiftData
open Specs.YeChenExp.CShiftCompare (HasShiftCovers)
open Specs.YeChenExp.CEnergyDef (EnergyInterval)
open Specs.YeChenExp.Geometry (green IsRiemannComponent)
local notation "G₀" => Specs.YeChenExp.Green.planeGreen
local notation "G∞" => Specs.YeChenExp.Green.planeGreenExtended
open private shift_lag_data shift_piece_nested from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare
open private chain_variation_endpoints from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVariation
open private chain_pair mem_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz

private theorem finite_row_order (Y : ℕ → ℝ≥0∞) {first last : ℕ}
    (hstep : ∀ j, first ≤ j → j < last → Y (j + 1) ≤ Y j)
    {a d : ℕ} (ha : first ≤ a) (had : a ≤ d) (hd : d ≤ last) :
    Y d ≤ Y a := by
  induction d, had using Nat.le_induction with
  | base => exact le_rfl
  | succ d had ih =>
    exact (hstep d (ha.trans had) (by omega)).trans (ih (by omega))

private theorem square_drop_bound {Y Z : ℝ≥0∞} {c u v : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hY : Y < ⊤)
    (hstep : Z + ENNReal.ofReal (c * u * v) ≤ Y) :
    u * v * Y.toReal ≤ c⁻¹ * (Y.toReal ^ 2 - Z.toReal ^ 2) := by
  have hz : Z ≤ Y := le_self_add.trans hstep
  have hZ : Z ≠ ⊤ := (hz.trans_lt hY).ne
  have hd := ENNReal.toReal_mono hY.ne hstep
  have hcuv := mul_nonneg (mul_nonneg hc.le hu) hv
  rw [ENNReal.toReal_add hZ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hcuv] at hd
  have hle := ENNReal.toReal_mono hY.ne hz
  apply (le_inv_mul_iff₀ hc).mpr
  calc
    c * (u * v * Y.toReal) = (c * u * v) * Y.toReal := by ring
    _ ≤ (Y.toReal - Z.toReal) * Y.toReal :=
      mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    _ ≤ (Y.toReal - Z.toReal) * (Y.toReal + Z.toReal) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) (sub_nonneg.mpr hle)
    _ = Y.toReal ^ 2 - Z.toReal ^ 2 := by ring

private theorem sum_far_rows (Y : ℕ → ℝ≥0∞) (w : ℕ → ℝ)
    (rows : Finset ℕ) {first last : ℕ} {L C : ℝ}
    (hC : 0 ≤ C) (hrange : ∀ j ∈ rows, first ≤ j ∧ j ≤ last)
    (hstep : ∀ j, first ≤ j → j ≤ last → Y (j + 1) ≤ Y j)
    (hfar : ∀ j ∈ rows, Y j ≤ ENNReal.ofReal L)
    (hbound : ∀ j ∈ rows, w j ≤ C * ((Y j).toReal ^ 2 - (Y (j + 1)).toReal ^ 2)) :
    (∑ j ∈ rows, w j) ≤ C * (min (Y first) (ENNReal.ofReal L)).toReal ^ 2 := by
  classical
  by_cases hne : rows.Nonempty
  · let a := rows.min' hne
    have ha : a ∈ rows := rows.min'_mem hne
    have hfirst := (hrange a ha).1
    have halast := (hrange a ha).2
    have hafin : Y a < ⊤ := (hfar a ha).trans_lt ENNReal.ofReal_lt_top
    let f := fun j => (Y j).toReal ^ 2
    have hmono {j : ℕ} (haj : a ≤ j) (hj : j ≤ last + 1) : Y j ≤ Y a :=
      finite_row_order Y (fun j h₁ h₂ => hstep j h₁ (by omega)) hfirst haj hj
    have hsub : rows ⊆ Finset.Ico a (last + 1) := fun j hj =>
      Finset.mem_Ico.mpr ⟨rows.min'_le j hj, Nat.lt_succ_of_le (hrange j hj).2⟩
    have htel (b : ℕ) (hab : a ≤ b) :
        ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring
    have hf : Y a ≤ min (Y first) (ENNReal.ofReal L) :=
      le_min (finite_row_order Y (fun j h₁ h₂ => hstep j h₁ (by omega))
        le_rfl hfirst (by omega : a ≤ last + 1)) (hfar a ha)
    have hf' := ENNReal.toReal_mono (ne_of_lt ((min_le_right _ _).trans_lt
      ENNReal.ofReal_lt_top)) hf
    calc
      _ ≤ ∑ j ∈ rows, C * (f j - f (j + 1)) := Finset.sum_le_sum hbound
      _ ≤ ∑ j ∈ Finset.Ico a (last + 1), C * (f j - f (j + 1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro j hj _
        obtain ⟨haj, hj⟩ := Finset.mem_Ico.mp hj
        have hfin : Y j ≠ ⊤ := ((hmono haj hj.le).trans_lt hafin).ne
        have hdrop := ENNReal.toReal_mono hfin (hstep j (hfirst.trans haj) (by omega))
        exact mul_nonneg hC (sub_nonneg.mpr (pow_le_pow_left₀ ENNReal.toReal_nonneg hdrop 2))
      _ = C * (f a - f (last + 1)) := by rw [← Finset.mul_sum, htel _ (by omega)]
      _ ≤ C * f a := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hC
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hf' 2) hC
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg hC (sq_nonneg _)


private theorem product_integrable {μ : Measure (ℝ × T)} {f g : (ℝ × T) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ q, 0 ≤ f q) (hg₀ : ∀ q, 0 ≤ g q)
    (hf₂ : Integrable (fun q => f q ^ 2) μ) (hg₂ : Integrable (fun q => g q ^ 2) μ) :
    Integrable (fun q => f q * g q) μ := by
  refine (hf₂.add hg₂).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  change ‖f q * g q‖ ≤ f q ^ 2 + g q ^ 2
  rw [Real.norm_of_nonneg (mul_nonneg (hf₀ q) (hg₀ q))]
  nlinarith [sq_nonneg (f q - g q), mul_nonneg (hf₀ q) (hg₀ q)]

private theorem integral_overlap_bound {J a b M : ℝ} {ν : ChainDrivingKernel} [IsMarkovKernel ν]
    {f : ℝ × T → ℝ} {P : ℝ → T → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ J)
    (hf : Integrable f (chainDrivingMeasure J ν))
    (hzero : ∀ t ∉ Ico a b, ∀ ξ, f (t, ξ) = 0)
    (hdom : ∀ t ∈ Ico a b, ∀ ξ, f (t, ξ) ≤ M * P t ξ)
    (hP : ∀ t ∈ Ico a b, Integrable (P t) (ν t))
    (hrate : IntervalIntegrable (fun t => ∫ ξ, P t ξ ∂ν t) volume a b) :
    (∫ q, f q ∂chainDrivingMeasure J ν) ≤ M * (∫ t in a..b, ∫ ξ, P t ξ ∂ν t) := by
  let μ := chainTimeMeasure J
  have hm : μ = volume.restrict (Icc 0 J) := rfl
  let : IsFiniteMeasure μ := ⟨by rw [hm, Measure.restrict_apply_univ, Real.volume_Icc]; finiteness⟩
  change Integrable f (μ.compProd ν) at hf
  change (∫ q, f q ∂μ.compProd ν) ≤ _
  let rate := fun t => ∫ ξ, P t ξ ∂ν t
  let inner := fun t => ∫ ξ, f (t, ξ) ∂ν t
  have hi : Integrable ((Ico a b).indicator (fun t => M * rate t)) μ := by
    apply Integrable.mono_measure _ Measure.restrict_le_self
    rw [integrable_indicator_iff measurableSet_Ico]
    exact ((intervalIntegrable_iff_integrableOn_Ico_of_le hab).1 hrate).const_mul M
  have hbnd : inner ≤ᵐ[μ] (Ico a b).indicator (fun t => M * rate t) := by
    filter_upwards [hf.ae_of_compProd] with t ht
    by_cases ht' : t ∈ Ico a b
    · rw [indicator_of_mem ht']
      rw [← integral_const_mul]
      exact integral_mono ht ((hP t ht').const_mul M) (hdom t ht')
    · simp only [inner, hzero t ht', integral_zero, indicator_of_notMem ht', le_refl]
  have hsub : Ico a b ⊆ Icc 0 J := fun _ h => ⟨ha.trans h.1, h.2.le.trans hb⟩
  rw [Measure.integral_compProd hf]
  change (∫ t, inner t ∂μ) ≤ _
  calc
    _ ≤ ∫ t, (Ico a b).indicator (fun t => M * rate t) t ∂μ :=
      integral_mono_ae hf.integral_compProd hi hbnd
    _ = _ := by
      rw [integral_indicator measurableSet_Ico, hm, Measure.restrict_restrict measurableSet_Ico,
        inter_eq_left.mpr hsub, integral_const_mul, intervalIntegral.integral_of_le hab,
        ← restrict_Ico_eq_restrict_Ioc]


open Specs.YeChenExp.CPuzzleDef (centralPiece PuzzlePieceDefined)
open Specs.YeChenExp.CMomentDef (momentHeight momentPoisson)
open private central_subset puzzle_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression
open private riemannComponent radius_le from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainClosure
open private circle_sub_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVariation

private theorem middle_interval {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hne : (shiftMiddle c Γ s g).Nonempty) :
    shiftMiddle c Γ s g =
      Finset.Icc (shiftMiddleFirst c Γ s g) (shiftMiddleLast c Γ s g) := by
  classical
  simp only [Specs.YeChenExp.CShiftData.shiftMiddleFirst, Specs.YeChenExp.CShiftData.shiftMiddleLast,
    dite_eq_left hne]
  ext j
  constructor
  · intro hj
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩
  · intro hj
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    have hm (i j : ℕ) (hij : i ≤ j) :
        shiftPrefixEnergy c Γ s g i ≤ shiftPrefixEnergy c Γ s g j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun _ _ _ => sq_nonneg _)
    have hl := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    have hu := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h₂.trans_lt (Finset.mem_range.mp hu.1)), hl.2.1.trans (hm _ _ h₁),
      (hm _ _ h₂).trans hu.2.2⟩

private theorem poisson_nonneg {U : ℝ → Set ℂ} {t : ℝ} {x : ℂ}
    (hU : IsChainDomain (U t)) (hx : x ∈ U t) (ξ : T) :
    0 ≤ momentPoisson U t x ξ := by
  have hz := (chain_pair hU).2.2.2.1 hx
  have hn := mem_disk.mp hz
  change 0 ≤ (1 - ‖chainChart U t x‖ ^ 2) / ‖ξ.val - chainChart U t x‖ ^ 2
  exact div_nonneg (by nlinarith [norm_nonneg (chainChart U t x)]) (sq_nonneg _)

private theorem poisson_integrable_mul {U : ℝ → Set ℂ} {t : ℝ} {x y : ℂ}
    (hU : IsChainDomain (U t)) (hx : x ∈ U t) (hy : y ∈ U t) (μ : Measure T)
    [IsFiniteMeasure μ] :
    Integrable (fun ξ => momentPoisson U t x ξ * momentPoisson U t y ξ) μ := by
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  have hc (z : ℂ) (hz : z ∈ U t) : Continuous (momentPoisson U t z) := by
    change Continuous (fun ξ : T => (1 - ‖chainChart U t z‖ ^ 2) /
        ‖ξ.val - chainChart U t z‖ ^ 2)
    refine continuous_const.div (((continuous_subtype_val.sub continuous_const).norm).pow _) ?_
    intro ξ
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (circle_sub_ne_zero ξ ((chain_pair hU).2.2.2.1 hz)))
  exact ((hc x hx).mul (hc y hy)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem moment_overlap {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    {U : ℝ → Set ℂ} {J : ℝ} {ν : ChainDrivingKernel} {i j : ℕ}
    (htime : MonotoneOn (momentTime c Γ s g) (Iic g.N))
    (hwin : ∀ t ≤ g.N, momentTime c Γ s g t ∈ Icc 0 J)
    (hpiece : ∀ t ≤ g.N, U (momentTime c Γ s g t) = shiftPiece c Γ s g t)
    (hanti : AntitoneOn U (Icc 0 J)) (hdom : ∀ t ∈ Icc 0 J, IsChainDomain (U t))
    (hvar : HasChainVariation U J ν)
    (hij : i ≤ j) (hjb : j ≤ i + shiftBlock g) (hend : j + shiftBlock g ≤ g.N)
    (hx : shiftPoint c s g j ∈ U (momentTime c Γ s g (i + shiftBlock g)))
    (hy : shiftPoint c s g i ∈ U (momentTime c Γ s g (i + shiftBlock g)))
    (hne : shiftPoint c s g j ≠ shiftPoint c s g i)
    (hf : Integrable (fun q : ℝ × T => momentTerm c Γ s g U i q.1 q.2 *
      momentTerm c Γ s g U j q.1 q.2) (chainDrivingMeasure J ν)) :
    (∫ q : ℝ × T, momentTerm c Γ s g U i q.1 q.2 * momentTerm c Γ s g U j q.1 q.2
        ∂chainDrivingMeasure J ν) ≤
      (shiftGreenAtZero c Γ s g j (shiftBlock g)).toReal *
      (green (shiftPiece c Γ s g j) 0 (shiftPoint c s g i)).toReal *
      (green (shiftPiece c Γ s g j) (shiftPoint c s g j) (shiftPoint c s g i)).toReal := by
  let x := shiftPoint c s g j
  let y := shiftPoint c s g i
  let K := momentTime c Γ s g
  let a := K j
  let b := K (i + shiftBlock g)
  have hj : j ≤ g.N := by omega
  have hi : i ≤ g.N := by omega
  have hib : i + shiftBlock g ≤ g.N := by omega
  have ha := hwin j hj
  have hb := hwin _ hib
  have hab : a ≤ b := htime hj hib hjb
  have hia : K i ≤ a := htime hi hj hij
  have hbj : b ≤ K (j + shiftBlock g) := htime hib hend (by omega)
  let P := fun t ξ => momentPoisson U t x ξ * momentPoisson U t y ξ
  let M := (green (U a) 0 x).toReal * (green (U a) 0 y).toReal
  have hmem {t : ℝ} (ht : t ∈ Ico a b) : t ∈ Icc 0 J :=
    ⟨ha.1.trans ht.1, ht.2.le.trans hb.2⟩
  have hUsub {t : ℝ} (ht : t ∈ Ico a b) : U b ⊆ U t :=
    hanti (hmem ht) hb ht.2.le
  let : IsMarkovKernel ν := hvar.1
  obtain ⟨hrate, hdrop⟩ :=
    (chain_variation_endpoints hvar.2.2.1 hvar.2.2.2 a b ha.1 hab hb.2 x hx).2.2 y hy hne
  have h := integral_overlap_bound (P := P) ha.1 hab hb.2
    hf
    (by
      intro t ht ξ
      change t ∉ Ico a b at ht
      by_cases hti : t ∈ Ico (K i) b
      · have htj : t ∉ Ico a (K (j + shiftBlock g)) := fun h => ht ⟨h.1, hti.2⟩
        simp only [Specs.YeChenExp.CMomentDef.momentTerm]; rw [ite_eq_right htj, mul_zero]
      · simp only [Specs.YeChenExp.CMomentDef.momentTerm]; rw [ite_eq_right hti, zero_mul])
    (by
      intro t ht ξ
      have hti : t ∈ Ico (K i) b := ⟨hia.trans ht.1, ht.2⟩
      have htj : t ∈ Ico a (K (j + shiftBlock g)) := ⟨ht.1, ht.2.trans_le hbj⟩
      have hgi (z : ℂ) : (green (U t) 0 z).toReal ≤ (green (U a) 0 z).toReal :=
        planeGreen_mono (riemannComponent (hdom t (hmem ht))) (riemannComponent (hdom a ha))
          (hanti ha (hmem ht) ht.1)
      simp only [Specs.YeChenExp.CMomentDef.momentTerm]; rw [ite_eq_left hti, ite_eq_left htj]
      change (_ * momentPoisson U t y ξ) * (_ * momentPoisson U t x ξ) ≤ M * P t ξ
      calc
        _ = ((green (U t) 0 x).toReal * (green (U t) 0 y).toReal) * P t ξ := by
          dsimp [Specs.YeChenExp.CMomentDef.momentHeight, P, x, y]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (hgi x) (hgi y) ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (mul_nonneg (poisson_nonneg (hdom t (hmem ht)) (hUsub ht hx) ξ)
            (poisson_nonneg (hdom t (hmem ht)) (hUsub ht hy) ξ)))
    (fun t ht => poisson_integrable_mul (hdom t (hmem ht)) (hUsub ht hx) (hUsub ht hy) (ν t))
    hrate
  change (green (U a) x y).toReal - (green (U b) x y).toReal =
    (∫ t in a..b, ∫ ξ, P t ξ ∂ν t) at hdrop
  rw [← hdrop] at h
  have hm : 0 ≤ M := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hle := h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ENNReal.toReal_nonneg) hm)
  dsimp only [M, a, K] at hle
  rw [hpiece j hj] at hle
  exact hle


private theorem row_gain {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) (hcovers : HasShiftCovers c Γ s g)
    (hne : (shiftMiddle c Γ s g).Nonempty)
    (hN : shiftMiddleLast c Γ s g + 2 * shiftBlock g ≤ g.N)
    {gain : ℝ}
    (hfiber : (∀ {U V : Set ℂ} {F : ℂ → ℂ},
      IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
      IsOpen V → IsSimplyConnected V → V ≠ univ →
      Specs.YeChenExp.Geometry.PlaneHolomorphicCover V (U \ {0}) F →
      ∀ {x y : ℂ}, x ∈ V → y ∈ V →
        G₀ U 0 (F x) ≤ 1 →
        G∞ V x y +
          ENNReal.ofReal (gain * G₀ U 0 (F x) * min (G₀ U 0 (F y)) 1) ≤
          G∞ U (F x) (F y)))
    (hterminal : (∀ {U : Set ℂ}, IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
      ∀ {x y : ℂ}, x ∈ U \ {0} → y ∈ U \ {0} →
        G₀ U 0 x ≤ 1 →
        ENNReal.ofReal (gain * G₀ U 0 x * min (G₀ U 0 y) 1) ≤
          G∞ U x y))
    (hheight : ∀ j ≤ shiftMiddleLast c Γ s g,
      (shiftGreenAtZero c Γ s g j (shiftBlock g)).toReal ≤ 1)
    {j k : ℕ} (hj : j ∈ shiftMiddle c Γ s g) (hkj : k ≤ j) (hkb : k < shiftBlock g) :
    momentLagGreen c Γ s g (j + 1) k +
      ENNReal.ofReal (gain * (shiftGreenAtZero c Γ s g j (shiftBlock g)).toReal *
        (green (shiftPiece c Γ s g j) 0 (shiftPoint c s g (j - k))).toReal) ≤
      momentLagGreen c Γ s g j k := by
  let b := shiftBlock g
  let last := shiftMiddleLast c Γ s g
  let i := j - k
  let V := shiftPiece c Γ s g
  let z := shiftPoint c s g
  have hI := middle_interval hne
  have hjrange := Finset.mem_Icc.mp (hI ▸ hj)
  have hjlast : j ≤ last := hjrange.2
  have hN' : last + 2 * b ≤ g.N := hN
  have hdata (n : ℕ) (hn : n ≤ g.N) := shift_lag_data he hg hn
  have hdom (n : ℕ) (hn : n ≤ g.N) : IsChainDomain (V n) := by
    obtain ⟨ho, hs, hp, hz, _⟩ := hdata n hn
    exact ⟨ho, hs, hp, hz⟩
  have hsub (n m : ℕ) (hnm : n ≤ m) (hm : m ≤ g.N) : V m ⊆ V n :=
    shift_piece_nested he.1 hnm (hdom n (hnm.trans hm)).2.2.2 (hdom m hm).2.2.2
  have hmark (n m : ℕ) (hnm : n ≤ m + b) (hm : m + b ≤ g.N) : z m ∈ V n :=
    hsub n (m + b) hnm hm (hdata (m + b) hm).2.2.2.2.1
  have hiji : i ≤ j := Nat.sub_le _ _
  have hji : j ≤ i + b := by omega
  have hjb : j + b ≤ g.N := by omega
  have hib : i + b ≤ g.N := by omega
  have hu : G₀ (V j) 0 (z j) ≤ 1 := hheight j hjlast
  have hv : G₀ (V j) 0 (z i) ≤ 1 := by
    refine (planeGreen_mono (riemannComponent (hdom j (by omega)))
      (riemannComponent (hdom i (by omega))) (hsub i j hiji (by omega))).trans ?_
    exact hheight i (hiji.trans hjlast)
  have hcurrent : momentLagGreen c Γ s g j k = green (V j) (z j) (z i) :=
    ite_eq_left hj
  rw [hcurrent]
  by_cases hlast : j = last
  · have hzero : momentLagGreen c Γ s g (j + 1) k = 0 := by
      rw [hlast]
      exact momentLagGreen_terminal c Γ s g k
    rw [hzero, zero_add]
    obtain ⟨ho, hs, hp, h0⟩ := hdom j (by omega)
    have h := hterminal ho hs hp h0
      (show z j ∈ V j \ {0} from ⟨hmark j j (by omega) hjb, (hdata _ hjb).2.2.2.2.2.1⟩)
      (show z i ∈ V j \ {0} from ⟨hmark j i hji hib, (hdata _ hib).2.2.2.2.2.1⟩) hu
    rwa [min_eq_left hv] at h
  · have hj' : j + 1 ∈ shiftMiddle c Γ s g :=
      hI.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hij' : j + 1 - k = i + 1 := by omega
    have hnext : momentLagGreen c Γ s g (j + 1) k = green (V (j + 1)) (z (j + 1)) (z (i + 1)) := by
      rw [momentLagGreen, Specs.YeChenExp.CMomentDef.momentLagGreen, ite_eq_left hj', hij']
    rw [hnext]
    let F := (Specs.YeChenExp.Exp.f c)^[g.d]
    have hzF (m : ℕ) (hm : m + b < g.N) : F (z (m + 1)) = z m := by
      change (Specs.YeChenExp.Exp.f c)^[g.d] (shiftMark c s g (m + 1 + b)) = _
      rw [Nat.add_right_comm m 1 b]
      exact (hcovers (m + b) hm).2.2
    obtain ⟨ho, hs, hp, h0⟩ := hdom j (by omega)
    obtain ⟨ho', hs', hp', _⟩ := hdom (j + 1) (by omega)
    have h := hfiber ho hs hp h0 ho' hs' hp' (hcovers j (by omega)).2.1
      (hmark (j + 1) (j + 1) (by omega) (by omega))
      (hmark (j + 1) (i + 1) (by omega) (by omega))
    rw [show ((Specs.YeChenExp.Exp.f c)^[g.d]) (z (j + 1)) = z j from hzF j (by omega),
      show ((Specs.YeChenExp.Exp.f c)^[g.d]) (z (i + 1)) = z i from hzF i (by omega),
      min_eq_left hv] at h
    exact h hu


private theorem far_pair_times {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hd : PuzzlePieceDefined c Γ (s.m + s.hi) 0)
    (hg : IsShiftProgression c Γ s g) :
    MonotoneOn (momentTime c Γ s g) (Iic g.N) ∧
    ∀ i ≤ g.N, momentTime c Γ s g i ∈ Icc 0 (chainEndTime (momentChain c Γ s)) := by
  let V := shiftPiece c Γ s g
  have hdom (i : ℕ) (hi : i ≤ g.N) : IsChainDomain (V i) := by
    obtain ⟨ho, hs, hp, h0, _⟩ := shift_lag_data he hg hi
    exact ⟨ho, hs, hp, h0⟩
  have hpref : Specs.YeChenExp.CPuzzleDef.CentralPrefix c Γ (s.m + s.hi) :=
    centralPrefix_of_avoids he.1 hd
  have hlo : s.lo ≤ s.hi := he.2.2.2.1
  have hdlo := hpref (s.m + s.lo) (by omega)
  let R := Specs.YeChenExp.CPuzzleDef.centralRadius c Γ (s.m + s.lo)
  have hR : 0 < R := conformalRadius_pos (puzzle_riemann he.1 hdlo)
  have hpiece (i : ℕ) (hi : i ≤ g.N) :
      V i = centralPiece c Γ (s.m + shiftLag g i) :=
    connectedComponentIn_eq (hdom i hi).2.2.2
  have htime (i : ℕ) : momentTime c Γ s g i = Real.log (R / conformalRadius (V i) 0) := rfl
  have hfinal : chainEndTime (momentChain c Γ s) =
      Real.log (R / conformalRadius (centralPiece c Γ (s.m + s.hi)) 0) := by
    change Real.log (R / conformalRadius (centralPiece c Γ (s.m + (s.lo + (s.hi - s.lo)))) 0) = _
    rw [Nat.add_sub_of_le hlo]
  constructor
  · intro i hi j hj hij
    rw [htime, htime]
    have hr := radius_le (hdom j hj) (hdom i hi)
      (shift_piece_nested he.1 hij (hdom i hi).2.2.2 (hdom j hj).2.2.2)
    exact Real.log_le_log (div_pos hR (conformalRadius_pos (riemannComponent (hdom i hi))))
      (div_le_div_of_nonneg_left hR.le (conformalRadius_pos (riemannComponent (hdom j hj))) hr)
  · intro i hi
    have ht := Finset.mem_Icc.mp (shift_lag_data he hg hi).2.2.2.2.2.2
    have hr := conformalRadius_pos (riemannComponent (hdom i hi))
    rw [htime, hfinal]
    have hsub₀ : V i ⊆ centralPiece c Γ (s.m + s.lo) := by
      rw [hpiece i hi]
      exact central_subset he.1 hpref (by omega : s.m + s.lo ≤ s.m + shiftLag g i) (by omega)
    have hsub₁ : centralPiece c Γ (s.m + s.hi) ⊆ V i := by
      rw [hpiece i hi]
      exact central_subset he.1 hpref (by omega : s.m + shiftLag g i ≤ s.m + s.hi) le_rfl
    have hDlo : IsChainDomain (centralPiece c Γ (s.m + s.lo)) := by
      obtain ⟨h, hs, hp⟩ := puzzlePiece_domain he.1 hdlo
      exact ⟨h.2.1, hs, hp, mem_connectedComponentIn hdlo⟩
    have hDhi : IsChainDomain (centralPiece c Γ (s.m + s.hi)) := by
      obtain ⟨h, hs, hp⟩ := puzzlePiece_domain he.1 hd
      exact ⟨h.2.1, hs, hp, mem_connectedComponentIn hd⟩
    exact ⟨Real.log_nonneg ((one_le_div hr).2 (radius_le (hdom i hi) hDlo hsub₀)),
      Real.log_le_log (div_pos hR hr)
        (div_le_div_of_nonneg_left hR.le (conformalRadius_pos (riemannComponent hDhi))
          (radius_le hDhi (hdom i hi) hsub₁))⟩
/-- The far-pair bounds use the map and puzzle pieces at the current index. -/
theorem comparison_far_pairs_family : comparison_far_pairs_family_type := by
  intro ε κ D hε hκ hD
  obtain ⟨jₘ, hjₘ, hmoment⟩ := comparison_moments_family ε κ D hε hκ hD
  obtain ⟨jₕ, hjₕ, hshift⟩ := one_shift_family ε κ D hε hκ hD
  refine ⟨min jₘ jₕ, lt_min hjₘ hjₕ, ?_⟩
  intro E₀ hE₀
  obtain ⟨_, _, hmoment_bound⟩ := hmoment E₀ hE₀
  obtain ⟨_, _, _, _, hheight_bound⟩ := hshift E₀ hE₀
  obtain ⟨gain, hgain, hfiber, hterm⟩ := green_fiber_lower 1
  refine ⟨gain⁻¹, inv_pos.mpr hgain, ?_⟩
  intro l p cs Γs S hs hpE hj
  have hm := hmoment_bound l p cs Γs S hs hpE (hj.trans (min_le_left _ _))
  have hh := hheight_bound l p cs Γs S hs hpE (hj.trans (min_le_right _ _))
  filter_upwards [hm, hh] with n hmn hhn
  let c := cs n
  let Γ := Γs n
  let s := S n
  have ⟨he, hd, _, _, hE, _, _⟩ := hs.2.2.2.2.2.2.1 n
  intro c' Γ' s' E σ L g χ b first last P I v hret hg hc hχ hne hN hblock henergy U ν Ω J ω A Y hint hvar k hk hkb
  have hb : b = shiftBlock g := rfl
  have hI : I = Finset.Icc first last := middle_interval hne
  have hN' : last + 2 * b ≤ g.N := hN
  have hfirst : first ≤ last := by
    obtain ⟨j, hj⟩ := hne
    rw [hI] at hj
    exact (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
  have hfb : b < first := by
    by_contra! hf
    have hz : first - b = 0 := by omega
    have h := (henergy 0 (by rw [hz]) (by omega)).1
    change κ * shiftEnergy c Γ s ≤ 0 at h
    exact (mul_pos hκ hE).not_ge h
  have hheight (i : ℕ) (hi : i ≤ last) :
      (shiftGreenAtZero c Γ s g i b).toReal ≤ 1 :=
    ((hhn g χ hret hg hc hχ hne hN hblock henergy).2.1 i
      (hi.trans (Nat.le_add_right _ _))).2.2.2.2.2.2.2
  obtain ⟨hKmono, hKmem⟩ := far_pair_times he hd hg
  have hrealize := momentTime_realizes_piece c Γ s g U hg hint
  have hA := (hmn g χ hret hg hc hχ hne hN hblock henergy U ν hint hvar).1
  have hrow j (hj : j ∈ I) :
      Y (j + 1) k + ENNReal.ofReal (gain * v j *
        (green (shiftPiece c Γ s g j) 0 (shiftPoint c s g (j - k))).toReal) ≤ Y j k := by
    have hj' := Finset.mem_Icc.mp (hI ▸ hj)
    exact row_gain he hg hc hne hN hfiber hterm hheight hj (by omega) hkb
  have hstep (j : ℕ) (hj : first ≤ j) (hjl : j ≤ last) : Y (j + 1) k ≤ Y j k :=
    le_self_add.trans (hrow j (hI.symm ▸ Finset.mem_Icc.mpr ⟨hj, hjl⟩))
  have hpairs (j : ℕ) (hj : j ∈ I) (hij : j - k ∈ I) (hL : Y j k ≤ ENNReal.ofReal (shiftLog p c Γ s)) :
      let H := (green (shiftPiece c Γ s g j) 0 (shiftPoint c s g (j - k))).toReal
      (∫ q, A (j - k) q * A j q ∂ω) ≤ v j * H * (Y j k).toReal ∧
      v j * H * (Y j k).toReal ≤ gain⁻¹ * ((Y j k).toReal ^ 2 - (Y (j + 1) k).toReal ^ 2) := by
    dsimp only
    let i := j - k
    have hi : i ≤ j := Nat.sub_le _ _
    have hjlast := (Finset.mem_Icc.mp (hI ▸ hj)).2
    have hbN : j + b ≤ g.N := by omega
    have hiN : i + b ≤ g.N := by omega
    have hji : j ≤ i + b := by omega
    have hY : Y j k = green (shiftPiece c Γ s g j) (shiftPoint c s g j) (shiftPoint c s g i) :=
      ite_eq_left hj
    have hfin : Y j k < ⊤ := hL.trans_lt ENNReal.ofReal_lt_top
    have hz (m : ℕ) (hm : m ≤ g.N) := shift_lag_data he hg hm
    have hjx : shiftPoint c s g j ∈ shiftPiece c Γ s g (i + b) :=
      shift_piece_nested he.1 (by omega : i + b ≤ j + b)
        (hz _ hiN).2.2.2.1 (hz _ hbN).2.2.2.1 (hz _ hbN).2.2.2.2.1
    have hjx' : shiftPoint c s g j ∈ shiftPiece c Γ s g j :=
      shift_piece_nested he.1 (by omega : j ≤ j + b)
        (hz j (by omega)).2.2.2.1 (hz _ hbN).2.2.2.1 (hz _ hbN).2.2.2.2.1
    have hxy : shiftPoint c s g j ≠ shiftPoint c s g i := by
      intro heq
      apply hfin.ne
      rw [hY, ← heq]
      exact planeGreenExtended_pole hjx'
    obtain ⟨hmi, hpi, _, his⟩ := hA i hij
    obtain ⟨hmj, hpj, _, hjs⟩ := hA j hj
    constructor
    · rw [hY]
      apply moment_overlap hKmono hKmem hrealize (J := J) hint.1
        (fun t ht => (hint.2.1 t ht).1) hvar hi hji hbN _ _ hxy
        (product_integrable hmi hmj hpi hpj his hjs)
      · rwa [hrealize _ hiN]
      · rw [hrealize _ hiN]
        exact (hz _ hiN).2.2.2.2.1
    · exact square_drop_bound hgain ENNReal.toReal_nonneg ENNReal.toReal_nonneg hfin (hrow j hj)
  refine ⟨hpairs, ?_, ?_⟩
  · intro a d ha had hd hfin
    have h := finite_row_order (fun j => Y j k) (fun j h₁ h₂ => hstep j h₁ (by omega))
      ha had hd
    exact ⟨h.trans_lt hfin, h⟩
  · classical
    apply sum_far_rows (fun j => Y j k) _ (I.filter _) (inv_nonneg.mpr hgain.le)
      (fun j hj => Finset.mem_Icc.mp (hI ▸ (Finset.mem_filter.mp hj).1)) hstep
      (fun j hj => (Finset.mem_filter.mp hj).2.2)
    intro j hj
    obtain ⟨hj, hi, hL⟩ := Finset.mem_filter.mp hj
    exact (hpairs j hj hi hL).1.trans (hpairs j hj hi hL).2

/-- The fixed map and puzzle boundary are constant comparison families. -/
theorem comparison_far_pairs : comparison_far_pairs_type := by
  intro ε κ D E₀ hε hκ hD hE₀
  obtain ⟨j₀, hj₀, hbound⟩ := comparison_far_pairs_family ε κ D hε hκ hD
  obtain ⟨C, hC, hfamily⟩ := hbound E₀ hE₀
  refine ⟨j₀, C, hj₀, hC, ?_⟩
  intro l p c Γ S hs hpE hj
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hs hpE hj

end YeChenExp
