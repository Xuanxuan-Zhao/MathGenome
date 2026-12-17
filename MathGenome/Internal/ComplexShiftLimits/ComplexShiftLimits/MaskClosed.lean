import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskAdmissibility
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximateSelector
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskClosed
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.MaskClosed
noncomputable section

open MaskClosedSpec
open private continuous_windowError_lower measurable_windowError from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskAdmissibility

abbrev radiusComparison := MaskClosedSpec.radiusComparison

private theorem preserving_add (a : ProfiniteInt) :
    MeasurePreserving (fun z : ProfiniteInt => z + a) residueHaar residueHaar := by
  simpa only [add_comm] using ResidueHaar.translationInvariant a

private theorem integral_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ProfiniteInt → E) (a : ProfiniteInt) :
    (∫ z, f (z + a) ∂residueHaar) = ∫ z, f z ∂residueHaar :=
  (preserving_add a).integral_comp (MeasurableEquiv.addRight a).measurableEmbedding f

private theorem ae_translate {p : ProfiniteInt → Prop} (hp : ∀ᵐ z ∂residueHaar, p z)
    (a : ProfiniteInt) : ∀ᵐ z ∂residueHaar, p (z + a) :=
  (preserving_add a).quasiMeasurePreserving.ae hp

private theorem ae_radii_sites {M₁ M₂ : ResidueMask} {a : ProfiniteInt}
    (ha : ∀ᵐ z ∂residueHaar, M₁.radius z = M₂.radius (z + a)) :
    ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
      M₁.radius (translate h z) = M₂.radius (translate h (z + a)) := by
  apply ae_all_iff.mpr
  intro h
  simpa only [translate, ResidueSpec.translate, add_right_comm] using
    ae_translate ha (diagonal h)

theorem admissibleRefl : admissibleReflStatement := by
  intro k M
  constructor
  · simp
  · refine Eventually.of_forall fun z => ⟨1, ?_, ?_⟩
    · exact ⟨fun _ => 1, rfl, by ext h; simp [TopCoordinatesSpec.binomialPhase]⟩
    · simp

private theorem fiber_mul {k : ℕ} {t u : Circle} {P Q : Path Circle}
    (hP : P ∈ phasePolynomialFiber k t) (hQ : Q ∈ phasePolynomialFiber k u) :
    (fun h => P h * Q h) ∈ phasePolynomialFiber k (t * u) := by
  obtain ⟨A, hA, rfl⟩ := hP
  obtain ⟨B, hB, rfl⟩ := hQ
  refine ⟨fun j => A j * B j, ?_, ?_⟩
  · change A (Fin.last k) * B (Fin.last k) = t * u
    rw [show A (Fin.last k) = t from hA, show B (Fin.last k) = u from hB]
  · funext h
    simp only [TopCoordinatesSpec.binomialPhase, mul_zpow, Finset.prod_mul_distrib]

private theorem fiber_inv {k : ℕ} {t : Circle} {P : Path Circle}
    (hP : P ∈ phasePolynomialFiber k t) :
    (fun h => (P h)⁻¹) ∈ phasePolynomialFiber k t⁻¹ := by
  obtain ⟨A, hA, rfl⟩ := hP
  refine ⟨fun j => (A j)⁻¹, ?_, ?_⟩
  · exact congrArg Inv.inv hA
  · funext h
    simp only [TopCoordinatesSpec.binomialPhase, inv_zpow, Finset.prod_inv_distrib]

theorem admissibleComp : admissibleCompStatement := by
  intro k M₁ M₂ M₃ a b t u ha hb
  change maskAdmissible k M₁ M₃ (a + b) (t * u)
  constructor
  · filter_upwards [ha.1, ae_translate hb.1 a] with z h₁ h₂
    simpa only [add_assoc] using h₁.trans h₂
  · filter_upwards [ha.2, ae_translate hb.2 a, ae_radii_sites ha.1] with z h₁ h₂ hr
    obtain ⟨P, hP, hPmatch⟩ := h₁
    obtain ⟨Q, hQ, hQmatch⟩ := h₂
    refine ⟨fun h => P h * Q h, fiber_mul hP hQ, fun h hl => ?_⟩
    have hl₂ : 0 < M₂.radius (translate h (z + a)) := hr h ▸ hl
    rw [hPmatch h hl, hQmatch h hl₂, ← add_assoc]
    dsimp only
    ac_rfl

theorem admissibleInv : admissibleInvStatement := by
  intro k M₁ M₂ a t ha
  change maskAdmissible k M₂ M₁ (-a) t⁻¹
  constructor
  · filter_upwards [ae_translate ha.1 (-a)] with z hz
    simpa only [neg_add_cancel_right] using hz.symm
  · filter_upwards [ae_translate ha.2 (-a), ae_translate (ae_radii_sites ha.1) (-a)] with z hm hr
    obtain ⟨P, hP, hp⟩ := hm
    refine ⟨fun h => (P h)⁻¹, fiber_inv hP, fun h hl => ?_⟩
    have he := hr h
    rw [neg_add_cancel_right] at he
    have hmatch := hp h (he.symm ▸ hl)
    simpa only [neg_add_cancel_right, mul_inv_cancel_right] using
      (congrArg (fun x : Circle => x * (P h)⁻¹) hmatch).symm

theorem admissibleSubgroup : admissibleSubgroupStatement := by
  intro k M
  let J : Subgroup (Multiplicative ProfiniteInt × Circle) :=
    { carrier := {p | maskAdmissible k M M p.1.toAdd p.2}
      one_mem' := admissibleRefl k M
      mul_mem' := fun h₁ h₂ => admissibleComp h₁ h₂
      inv_mem' := fun h => admissibleInv h }
  exact ⟨J, fun _ _ => Iff.rfl⟩

theorem admissibleCoset : admissibleCosetStatement := by
  intro k M₁ M₂ a₀ t₀ h₀ a t
  have hinv := admissibleInv h₀
  constructor
  · constructor
    · intro h
      simpa only [sub_eq_add_neg, div_eq_mul_inv] using admissibleComp h hinv
    · intro h
      simpa only [sub_add_cancel, div_mul_cancel] using admissibleComp h h₀
  · constructor
    · intro h
      simpa only [sub_eq_add_neg, div_eq_mul_inv, add_comm (-a₀), mul_comm t₀⁻¹] using
        admissibleComp hinv h
    · intro h
      simpa only [add_comm a₀, mul_comm t₀, sub_add_cancel, div_mul_cancel] using
        admissibleComp h₀ h

private def window (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem window_mono : Monotone window := by
  intro m n h j hj
  have hmn : (m : ℤ) ≤ n := by exact_mod_cast h
  exact Finset.mem_Icc.mpr
    ⟨(neg_le_neg hmn).trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hmn⟩

private theorem windowError_mono (M₁ M₂ : ResidueMask) (a z : ProfiniteInt) (Q : Path Circle) :
    Monotone (fun n => maskWindowError M₁ M₂ a n z Q) := by
  classical
  intro m n h
  exact Finset.sum_le_sum_of_subset_of_nonneg (window_mono h) (fun j _ _ => by
    split_ifs <;> positivity)

private theorem windowError_zero {M₁ M₂ : ResidueMask} {a z : ProfiniteInt}
    {n : ℕ} {Q : Path Circle} :
    maskWindowError M₁ M₂ a n z Q = 0 ↔
      ∀ h ∈ window n, 0 < M₁.radius (translate h z) →
        maskPhase M₁ (translate h z) = maskPhase M₂ (translate h (z + a)) * Q h := by
  classical
  unfold maskWindowError MaskAdmissibilitySpec.maskWindowError
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun h _ => by split_ifs <;> positivity)]
  apply forall_congr' fun h => forall_congr' fun _ => ?_
  by_cases hl : 0 < M₁.radius (translate h z)
  · simp only [hl, ite_true, norm_eq_zero, sub_eq_zero, true_implies]
    exact Subtype.coe_injective.eq_iff
  · simp [hl]

theorem admissibleIffFiniteCosts : admissibleIffFiniteCostsStatement := by
  intro k M₁ M₂ a t
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  let cost := fun n z (l : Fin k → Circle) => maskWindowError M₁ M₂ a (n + 1) z (maskedPolynomial t l)
  let d := TopologicalSpace.denseSeq (Fin k → Circle)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hnonneg : ∀ n z l, 0 ≤ cost n z l := fun n z l => maskWindowError_nonneg M₁ M₂ a _ z _
  have hfinite (n : ℕ) :
      maskFiniteCost k M₁ M₂ a t (n + 1) = 0 ↔
        ∫⁻ z, ENNReal.ofReal (minimumCost (cost n) z) ∂residueHaar = 0 :=
    integral_minimumCost_eq_zero_iff residueHaar (cost n) _
      (measurable_maskWindowMinimum k M₁ M₂ a t _) (hnonneg n)
      (fun z l => maskWindowError_le M₁ M₂ a _ z _)
  have hi := integratedMinima residueHaar cost d hd hnonneg
    (fun n l => measurable_windowError M₁ M₂ a _ _)
    (fun n z => continuous_windowError_lower k M₁ M₂ a t _ z)
    (fun z l m n h => windowError_mono M₁ M₂ a z _ (Nat.succ_le_succ h))
  suffices he : (∀ᵐ z ∂residueHaar, ∃ Q ∈ phasePolynomialFiber k t,
      ∀ h : ℤ, 0 < M₁.radius (translate h z) →
        maskPhase M₁ (translate h z) = maskPhase M₂ (translate h (z + a)) * Q h) ↔
      ∀ᵐ z ∂residueHaar, ∃ l, ∀ n, cost n z l = 0 by
    rw [he, ← hi]
    constructor
    · intro h n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact (hfinite m).2 (h m)
    · exact fun h n => (hfinite n).1 (h (n + 1) (by omega))
  apply eventually_congr
  filter_upwards with z
  simp only [← range_maskedPolynomial, Set.mem_range, exists_exists_eq_and]
  apply exists_congr
  intro l
  constructor
  · exact fun hm n => windowError_zero.mpr (fun h _ => hm h)
  · intro hz h hl
    have hw : h ∈ window (h.natAbs + 1) := by
      apply Finset.mem_Icc.mpr
      have habs := Int.natCast_natAbs h
      omega
    exact windowError_zero.mp (hz h.natAbs) h hw hl

open ResidueFourierSpec in
private theorem exists_residue_approximation (f : ProfiniteInt → ℂ)
    (hf : Integrable f residueHaar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (_ : NeZero q) (g : ZMod q → ℂ),
      (∫ z, ‖f z - g (residue q z)‖ ∂residueHaar) < ε := by
  obtain ⟨e, he, he_inv, hm, hproj⟩ := ResidueFourier.profiniteModel
  let em : Residues (fun _ => none) ≃ᵐ ProfiniteInt :=
    { toEquiv := e.toEquiv, measurable_toFun := he.measurable,
      measurable_invFun := he_inv.measurable }
  have hf' := hm.integrable_comp_of_integrable hf
  obtain ⟨q, hq, _⟩ := ResidueFourier.l1Approximation _ (f ∘ e) hf' ε hε
  refine ⟨q.val, inferInstance, fiberMean q (f ∘ e), ?_⟩
  have hres (x : Residues (fun _ => none)) : finiteResidue q x = residue q.val (e x) := by
    have hx : project (fun _ => none) (e x) = x := e.injective (hproj (e x))
    exact congrArg (finiteResidue q) hx.symm
  rw [← hm.integral_comp' (f := em)]
  change (∫ x, ‖f (e x) - fiberMean q (f ∘ e) (residue q.val (e x))‖ ∂haar _) < ε
  simpa only [Function.comp_apply, hres] using hq

theorem l1Translation : l1TranslationStatement := by
  intro f hf a
  apply tendsto_order.mpr
  refine ⟨fun c hc => Eventually.of_forall (fun b => hc.trans_le (integral_nonneg fun _ => norm_nonneg _)),
    fun ε hε => ?_⟩
  obtain ⟨q, hq, g, hg⟩ := exists_residue_approximation f hf (show 0 < ε / 2 by positivity)
  let : NeZero q := hq
  let G := fun z : ProfiniteInt => g (residue q z)
  have hG : Continuous G :=
    (continuous_of_discreteTopology : Continuous g).comp (OrdinaryV89.ProfiniteInt.continuous_residue q)
  have hGi : Integrable G residueHaar := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : ∀ᶠ b in 𝓝 a, residue q b = residue q a :=
    (OrdinaryV89.ProfiniteInt.continuous_residue q).continuousAt
      (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton (residue q a)))
  filter_upwards [ht] with b hb
  have hcomp (z : ProfiniteInt) : G (z + b) = G (z + a) := by
    change g (residue q (z + b)) = g (residue q (z + a))
    rw [map_add, map_add, hb]
  let err := fun z => ‖f z - G z‖
  have hi : Integrable err residueHaar := (hf.sub hGi).norm
  calc
    (∫ z, ‖f (z + b) - f (z + a)‖ ∂residueHaar) ≤
        ∫ z, (err (z + b) + err (z + a)) ∂residueHaar := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (((preserving_add b).integrable_comp_of_integrable hi).add
          ((preserving_add a).integrable_comp_of_integrable hi))
      filter_upwards with z
      dsimp [err]
      rw [hcomp z]
      simpa only [dist_eq_norm, norm_sub_rev (G (z + a)) (f (z + a))] using
        dist_triangle (f (z + b)) (G (z + a)) (f (z + a))
    _ = (∫ z, err z ∂residueHaar) + ∫ z, err z ∂residueHaar := by
      have hib : Integrable (fun z => err (z + b)) residueHaar :=
        (preserving_add b).integrable_comp_of_integrable hi
      have hia : Integrable (fun z => err (z + a)) residueHaar :=
        (preserving_add a).integrable_comp_of_integrable hi
      rw [integral_add hib hia, integral_translate err b, integral_translate err a]
    _ < ε := by
      change (∫ z, err z ∂residueHaar) < ε / 2 at hg
      linarith

private theorem integrable_boundedRadius (M : ResidueMask) :
    Integrable (boundedRadius M) residueHaar := by
  have hm : Measurable (fun z => (M.radius z : ℝ)) := measurable_subtype_coe.comp M.measurable_radius
  apply Integrable.of_bound (hm.div (measurable_const.add hm)).aestronglyMeasurable 1
  filter_upwards with z
  have h₀ : 0 ≤ (M.radius z : ℝ) := (M.radius z).coe_nonneg
  have h₁ : 0 < 1 + (M.radius z : ℝ) := by positivity
  change ‖boundedRadius M z‖ ≤ 1
  rw [boundedRadius, Real.norm_of_nonneg (div_nonneg h₀ h₁.le)]
  apply (div_le_iff₀ h₁).mpr
  linarith

private theorem boundedRadius_eq_iff (M₁ M₂ : ResidueMask) (z w : ProfiniteInt) :
    boundedRadius M₁ z = boundedRadius M₂ w ↔ M₁.radius z = M₂.radius w := by
  let x : ℝ := M₁.radius z
  let y : ℝ := M₂.radius w
  have hx : 0 < 1 + x := by dsimp [x]; positivity
  have hy : 0 < 1 + y := by dsimp [y]; positivity
  change x / (1 + x) = y / (1 + y) ↔ _
  rw [div_eq_div_iff hx.ne' hy.ne']
  constructor
  · intro h
    have he : x = y := by nlinarith
    exact Subtype.ext he
  · intro h
    have he : x = y := congrArg NNReal.toReal h
    rw [he]

private theorem radiusIntegrable (M₁ M₂ : ResidueMask) (a : ProfiniteInt) :
    Integrable (fun z => |boundedRadius M₁ z - boundedRadius M₂ (z + a)|) residueHaar :=
  ((integrable_boundedRadius M₁).sub
    ((preserving_add a).integrable_comp_of_integrable (integrable_boundedRadius M₂))).abs

theorem radiusComparisonZero : radiusComparisonZeroStatement := by
  intro M₁ M₂ a
  unfold MaskClosedSpec.radiusComparison
  rw [integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (radiusIntegrable M₁ M₂ a)]
  exact eventually_congr (Eventually.of_forall fun z => by simp [sub_eq_zero, boundedRadius_eq_iff])

private theorem integral_diff_bound {f g D : ProfiniteInt → ℝ}
    (hf : Integrable f residueHaar) (hg : Integrable g residueHaar)
    (hD : Integrable D residueHaar) (h : ∀ z, |f z - g z| ≤ D z) :
    |(∫ z, f z ∂residueHaar) - ∫ z, g z ∂residueHaar| ≤ ∫ z, D z ∂residueHaar := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs hD h)

theorem continuousRadiusComparison : continuousRadiusComparisonStatement := by
  intro M₁ M₂
  let f := boundedRadius M₂
  have hf := integrable_boundedRadius M₂
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  have H := l1Translation (fun z => (f z : ℂ)) hf.ofReal a
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at H
  refine squeeze_zero (fun _ => abs_nonneg _) (fun b => ?_) H
  apply integral_diff_bound (radiusIntegrable M₁ M₂ b) (radiusIntegrable M₁ M₂ a)
    (((preserving_add b).integrable_comp_of_integrable hf).sub
      ((preserving_add a).integrable_comp_of_integrable hf)).abs
  intro z
  change abs (|boundedRadius M₁ z - f (z + b)| - |boundedRadius M₁ z - f (z + a)|) ≤
    |f (z + b) - f (z + a)|
  simpa only [sub_sub_sub_cancel_left, abs_sub_comm (f (z + a)) (f (z + b))] using
    abs_abs_sub_abs_le_abs_sub (boundedRadius M₁ z - f (z + b)) (boundedRadius M₁ z - f (z + a))

private theorem maskedPolynomial_factor {k : ℕ} (t : Circle) (l : Fin k → Circle) (h : ℤ) :
    maskedPolynomial t l h =
      (∏ j : Fin k, l j ^ signedBinomial h j.val) * t ^ signedBinomial h k := by
  unfold maskedPolynomial AbstractMaskSpec.maskedPolynomial TopCoordinatesSpec.binomialPhase
  rw [Fin.prod_univ_castSucc]
  simp

private theorem phaseProduct_bound (x y u v : Circle) :
    ‖(x * u : Circle).val - (y * v : Circle).val‖ ≤ ‖x.val - y.val‖ + ‖u.val - v.val‖ := by
  simp only [Circle.coe_mul]
  have h := norm_add_le ((x.val - y.val) * u.val) (y.val * (u.val - v.val))
  rw [show (x.val - y.val) * u.val + y.val * (u.val - v.val) =
    x.val * u.val - y.val * v.val by ring] at h
  simpa only [norm_mul, Circle.norm_coe, one_mul, mul_one] using h

private theorem uniformWindowEstimate (k : ℕ) (M₁ M₂ : ResidueMask) (a b : ProfiniteInt)
    (t u : Circle) (n : ℕ) (z : ProfiniteInt) (l : Fin k → Circle) :
      |maskWindowError M₁ M₂ a n z (maskedPolynomial t l) -
        maskWindowError M₁ M₂ b n z (maskedPolynomial u l)| ≤
        ∑ h ∈ window n,
          (‖(maskPhase M₂ (translate h (z + a)) : ℂ) -
              (maskPhase M₂ (translate h (z + b)) : ℂ)‖ +
            ‖((t ^ signedBinomial h k : Circle) : ℂ) -
              ((u ^ signedBinomial h k : Circle) : ℂ)‖) := by
  classical
  unfold maskWindowError MaskAdmissibilitySpec.maskWindowError
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  split_ifs
  · let x : Circle := maskPhase M₂ (translate h (z + a))
    let y : Circle := maskPhase M₂ (translate h (z + b))
    let w : Circle := maskPhase M₁ (translate h z)
    let L : Circle := ∏ j : Fin k, l j ^ signedBinomial h j.val
    let T : Circle := t ^ signedBinomial h k
    let U : Circle := u ^ signedBinomial h k
    rw [maskedPolynomial_factor, maskedPolynomial_factor]
    have hn := abs_norm_sub_norm_le ((w : ℂ) - ((x * (L * T) : Circle) : ℂ))
      ((w : ℂ) - ((y * (L * U) : Circle) : ℂ))
    rw [sub_sub_sub_cancel_left, norm_sub_rev ((y * (L * U) : Circle) : ℂ)] at hn
    have hb := phaseProduct_bound (x * L) (y * L) T U
    have hf : ‖((x * L * T : Circle) : ℂ) - ((y * L * U : Circle) : ℂ)‖ ≤
        ‖(x : ℂ) - (y : ℂ)‖ + ‖(T : ℂ) - (U : ℂ)‖ := by
      have he : ‖((x * L : Circle) : ℂ) - ((y * L : Circle) : ℂ)‖ = ‖(x : ℂ) - (y : ℂ)‖ := by
        rw [Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
      exact he ▸ hb
    rw [← mul_assoc, ← mul_assoc] at hn
    simpa only [w, x, y, L, T, U, mul_assoc] using hn.trans hf
  · simp only [sub_self, abs_zero]
    positivity

theorem uniformWindowBound : uniformWindowBoundStatement :=
  uniformWindowEstimate

theorem finiteCostBound : finiteCostBoundStatement := by
  intro k M₁ M₂ a b t u n z
  apply abs_le.mpr
  constructor
  · obtain ⟨P, hP, he⟩ := (maskWindowMinimumLeast k M₁ M₂ a t n z).1
    change P ∈ phasePolynomialFiber k t at hP
    rw [← range_maskedPolynomial] at hP
    obtain ⟨l, rfl⟩ := hP
    have hle := (maskWindowMinimumLeast k M₁ M₂ b u n z).2
      ⟨maskedPolynomial u l, by
        change maskedPolynomial u l ∈ phasePolynomialFiber k u
        rw [← range_maskedPolynomial]
        exact Set.mem_range_self l, rfl⟩
    have hbound := (abs_le.mp (uniformWindowEstimate k M₁ M₂ a b t u n z l)).1
    rw [show maskWindowError M₁ M₂ a n z (maskedPolynomial t l) =
      maskWindowMinimum k M₁ M₂ a t n z from he] at hbound
    exact hbound.trans (sub_le_sub_left hle _)
  · obtain ⟨P, hP, he⟩ := (maskWindowMinimumLeast k M₁ M₂ b u n z).1
    change P ∈ phasePolynomialFiber k u at hP
    rw [← range_maskedPolynomial] at hP
    obtain ⟨l, rfl⟩ := hP
    have hle := (maskWindowMinimumLeast k M₁ M₂ a t n z).2
      ⟨maskedPolynomial t l, by
        change maskedPolynomial t l ∈ phasePolynomialFiber k t
        rw [← range_maskedPolynomial]
        exact Set.mem_range_self l, rfl⟩
    have hbound := (abs_le.mp (uniformWindowEstimate k M₁ M₂ a b t u n z l)).2
    rw [show maskWindowError M₁ M₂ b n z (maskedPolynomial u l) =
      maskWindowMinimum k M₁ M₂ b u n z from he] at hbound
    exact (sub_le_sub_right hle _).trans hbound

theorem continuousFiniteCost : continuousFiniteCostStatement := by
  intro k M₁ M₂ n
  let f : ProfiniteInt → ℂ := fun z => (maskPhase M₂ z : ℂ)
  have hf : Integrable f residueHaar :=
    Integrable.of_bound (measurable_subtype_coe.comp (measurable_maskPhase M₂)).aestronglyMeasurable
      1 (Eventually.of_forall fun _ => le_of_eq (Circle.norm_coe _))
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, t⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  let E := fun (p : ProfiniteInt × Circle) =>
    ∑ h ∈ window n, ((∫ z, ‖f (z + p.1) - f (z + a)‖ ∂residueHaar) +
      ‖((p.2 ^ signedBinomial h k : Circle) : ℂ) - ((t ^ signedBinomial h k : Circle) : ℂ)‖)
  have hE : Tendsto E (𝓝 (a, t)) (𝓝 0) := by
    have hl := (l1Translation f hf a).comp
      (continuous_fst.continuousAt : ContinuousAt Prod.fst (a, t))
    have ht (h : ℤ) : Tendsto (fun p : ProfiniteInt × Circle =>
        ‖((p.2 ^ signedBinomial h k : Circle) : ℂ) - ((t ^ signedBinomial h k : Circle) : ℂ)‖)
        (𝓝 (a, t)) (𝓝 0) := by
      have hc : Continuous (fun p : ProfiniteInt × Circle =>
          ((p.2 ^ signedBinomial h k : Circle) : ℂ)) :=
        (continuous_subtype_val : Continuous (fun c : Circle => (c : ℂ))).comp
          ((continuous_zpow (signedBinomial h k) : Continuous (fun c : Circle => c ^ signedBinomial h k)).comp
            continuous_snd)
      have hh := (hc.sub (continuous_const (y := ((t ^ signedBinomial h k : Circle) : ℂ)))).norm.continuousAt
        (x := (a, t))
      unfold ContinuousAt at hh
      simpa only [Pi.sub_apply, sub_self, norm_zero] using hh
    simpa only [E, Function.comp_apply, add_zero, Finset.sum_const_zero] using
      tendsto_finsetSum (window n) (fun h _ => hl.add (ht h))
  refine squeeze_zero (fun _ => abs_nonneg _) (fun p => ?_) hE
  let term := fun (h : ℤ) (z : ProfiniteInt) =>
    ‖f (translate h (z + p.1)) - f (translate h (z + a))‖ +
      ‖((p.2 ^ signedBinomial h k : Circle) : ℂ) - ((t ^ signedBinomial h k : Circle) : ℂ)‖
  have hs : Integrable (fun z => ‖f (z + p.1) - f (z + a)‖) residueHaar :=
    (((preserving_add p.1).integrable_comp_of_integrable hf).sub
      ((preserving_add a).integrable_comp_of_integrable hf)).norm
  have hshift (h : ℤ) : Integrable (fun z => ‖f ((z + diagonal h) + p.1) -
      f ((z + diagonal h) + a)‖) residueHaar :=
    (preserving_add (diagonal h)).integrable_comp_of_integrable hs
  have hi (h : ℤ) : Integrable (term h) residueHaar := by
    have H := (hshift h).add (integrable_const (μ := residueHaar)
      ‖((p.2 ^ signedBinomial h k : Circle) : ℂ) - ((t ^ signedBinomial h k : Circle) : ℂ)‖)
    convert H using 1
    funext z
    simp only [term, translate, ResidueSpec.translate, add_right_comm _ _ (diagonal h), Pi.add_apply]
  have hterms : (∫ z, ∑ h ∈ window n, term h z ∂residueHaar) = E p := by
    rw [integral_finsetSum _ (fun h _ => hi h)]
    apply Finset.sum_congr rfl
    intro h _
    let c : ℝ := ‖((p.2 ^ signedBinomial h k : Circle) : ℂ) -
      ((t ^ signedBinomial h k : Circle) : ℂ)‖
    change (∫ z, term h z ∂residueHaar) = (∫ z, ‖f (z + p.1) - f (z + a)‖ ∂residueHaar) + c
    have he : term h = fun z => ‖f ((z + diagonal h) + p.1) - f ((z + diagonal h) + a)‖ + c := by
      funext z
      simp only [term, c, translate, ResidueSpec.translate, add_right_comm _ _ (diagonal h)]
    rw [he, MeasureTheory.integral_add (hshift h) (integrable_const c),
      integral_translate (fun z => ‖f (z + p.1) - f (z + a)‖)]
    simp
  rw [← hterms]
  exact integral_diff_bound (integrable_maskWindowMinimum k M₁ M₂ p.1 p.2 n)
    (integrable_maskWindowMinimum k M₁ M₂ a t n)
    (integrable_finsetSum _ fun h _ => hi h)
    (fun z => finiteCostBound k M₁ M₂ p.1 a p.2 t n z)

theorem isClosedAdmissible : isClosedAdmissibleStatement := by
  intro k M₁ M₂
  have he : {p : ProfiniteInt × Circle | maskAdmissible k M₁ M₂ p.1 p.2} =
      {p | radiusComparison M₁ M₂ p.1 = 0} ∩
        ⋂ n : {n : ℕ // 1 ≤ n}, {p | maskFiniteCost k M₁ M₂ p.1 p.2 n.1 = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    change MaskAdmissibilitySpec.maskAdmissible k M₁ M₂ p.1 p.2 ↔
      MaskClosedSpec.radiusComparison M₁ M₂ p.1 = 0 ∧ _
    rw [admissibleIffFiniteCosts, radiusComparisonZero]
    exact and_congr_right fun _ => ⟨fun h n => h n.1 n.2, fun h n hn => h ⟨n, hn⟩⟩
  rw [he]
  exact (isClosed_eq ((continuousRadiusComparison M₁ M₂).comp continuous_fst) continuous_const).inter
    (isClosed_iInter fun n => isClosed_eq (continuousFiniteCost k M₁ M₂ n) continuous_const)

end
end ComplexShiftLimits.MaskClosed
