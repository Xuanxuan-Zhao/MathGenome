import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cusp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCuspScale
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspLocalFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspCubeSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspRowFactorization
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace LocalUniformity.Eisenstein.Cusp

open CuspSpec
open ZSeriesSpec (Character PrimaryPrime criticalParameter primeIdeal primeNorm characterValue integralAction)
open ZZetaSpec (PrimeIdeal halfPlane)

noncomputable section
open Classical MeasureTheory Set
open scoped Matrix
open private ramifiedPrimeIdeal auxiliaryPrimeIdeal finite_level primitive_ramified_row
  primary_prime_away_from_three primary_not_ramified primaryIdeal_spec reduceAt_eq_of_dvd
  prime_character residue_reduce_representative reduce_rowMul reduce_dvd_iff
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspLocalFactors

private def deletedPrimes : Family → Finset PrimeIdeal
  | .base => {ramifiedPrimeIdeal}
  | .u π | .v π => {ramifiedPrimeIdeal, auxiliaryPrimeIdeal π}

private theorem mem_deletedPrimes (f : Family) (P : PrimeIdeal) :
    P ∈ deletedPrimes f ↔ removed f P := by
  have hr : P = ramifiedPrimeIdeal ↔ P.val.val = principal ramifiedInteger :=
    ⟨fun h => congrArg (fun Q : PrimeIdeal => Q.val.val) h,
      fun h => Subtype.ext (Subtype.ext h)⟩
  have hp (π : PrimaryPrime) :
      P = auxiliaryPrimeIdeal π ↔ P.val.val = principal π.val :=
    ⟨fun h => congrArg (fun Q : PrimeIdeal => Q.val.val) h,
      fun h => Subtype.ext (Subtype.ext h)⟩
  cases f <;> simp [deletedPrimes, removed, hr, hp]

private theorem deletedZeta_eq (f : Family) (s : ℂ) :
    deletedZeta f s = ZZetaSpec.idealSeries (ZZetaSpec.excludedWeight (deletedPrimes f)) s := by
  unfold deletedZeta
  congr 1
  funext I
  simp only [ZZetaSpec.excludedWeight, mem_deletedPrimes]

private theorem excludedWeight_complete (S : Finset PrimeIdeal) :
    ZZetaSpec.IsCompleteWeight (ZZetaSpec.excludedWeight S) := by
  unfold ZZetaSpec.IsCompleteWeight ZZetaSpec.excludedWeight
  refine ⟨?_, ?_, ⟨1, ?_⟩⟩
  · intro I hI
    simp only [hI, top_le_iff, fun P : PrimeIdeal => P.property.ne_top, not_false_eq_true,
      implies_true, ite_true]
  · intro I J K hK
    have he : (∀ P ∈ S, ¬ K.val ≤ P.val.val) ↔
        (∀ P ∈ S, ¬ I.val ≤ P.val.val) ∧ (∀ P ∈ S, ¬ J.val ≤ P.val.val) := by
      have hP (P : PrimeIdeal) : K.val ≤ P.val.val ↔ I.val ≤ P.val.val ∨ J.val ≤ P.val.val :=
        hK ▸ P.property.mul_le
      simp only [hP, not_or, forall_and]
    simp only [he]
    split_ifs <;> simp_all
  · intro I
    split <;> simp

private theorem deletedZeta_regular (f : Family) :
    AnalyticOnNhd ℂ (deletedZeta f) (halfPlane 1) ∧
      ∀ s ∈ halfPlane 1, deletedZeta f s ≠ 0 := by
  obtain ⟨_, G, hG, _, _, hEq⟩ := ZZeta.deletion (deletedPrimes f)
  have hsOpen : IsOpen (halfPlane 1) :=
    isOpen_lt continuous_const Complex.continuous_re
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hden : s - 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re (sub_eq_zero.mp h)
      change 1 < s.re at hs
      simp at h'
      linarith
    have hAg : AnalyticAt ℂ G s := hG s (lt_trans (by norm_num : (1 / 2 : ℝ) < 1) hs)
    have hA : AnalyticAt ℂ (fun z : ℂ => G z / (z - 1)) s :=
      hAg.div (analyticAt_id.sub analyticAt_const) hden
    apply hA.congr
    filter_upwards [hsOpen.mem_nhds hs] with z hz
    rw [deletedZeta_eq, hEq z hz, mul_comm, mul_div_cancel_right₀]
    intro h
    have h' := congrArg Complex.re (sub_eq_zero.mp h)
    change 1 < z.re at hz
    simp at h'
    linarith
  · rw [deletedZeta_eq]
    exact (ZZeta.euler_product (ZZetaSpec.excludedWeight (deletedPrimes f)) s
      (excludedWeight_complete _) hs).2

private theorem criticalParameter_re : criticalParameter.re = 4 / 3 := by
  rw [criticalParameter, show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by norm_num]
  rfl

private theorem open_continuationDomain : IsOpen continuationDomain :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem criticalParameter_mem : criticalParameter ∈ continuationDomain := by
  change (7 / 6 : ℝ) < criticalParameter.re
  rw [criticalParameter_re]
  norm_num

private theorem criticalParameter_ne_of_re {s : ℂ} (hs : 2 < s.re) :
    s ≠ criticalParameter := by
  intro h
  rw [h, criticalParameter_re] at hs
  norm_num at hs

private theorem analyticAt_const_cpow {f : ℂ → ℂ} {s a : ℂ} (ha : a ≠ 0)
    (hf : AnalyticAt ℂ f s) : AnalyticAt ℂ (fun z => a ^ f z) s := by
  simp only [Complex.cpow_def_of_ne_zero ha]
  exact (analyticAt_const.mul hf).cexp'

private theorem planeFactor_analytic (y : ℝ) (hy : 0 < y) :
    AnalyticOnNhd ℂ (planeFactor y) continuationDomain := by
  intro s hs
  change (7 / 6 : ℝ) < s.re at hs
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hs' : s - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re (sub_eq_zero.mp h)
    simp at h'
    linarith
  unfold planeFactor
  exact (analyticAt_const.mul (analyticAt_const_cpow hy' (analyticAt_const.sub analyticAt_id))).div (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne') hs')

private theorem bottomRow_primitive (A : KubSpec.Group) :
    KubSpec.Primitive (A.val 1) := by
  refine ⟨-A.val 0 1, A.val 0 0, ?_⟩
  have h := A.property
  rw [Matrix.det_fin_two] at h
  linear_combination h

private theorem exists_bottomRow (v : ZSeriesSpec.PrimitiveRow) :
    ∃ A : KubSpec.Group, A.val 1 = v.val := by
  obtain ⟨a, b, h⟩ := v.property
  refine ⟨⟨!![b, -a; v.val 0, v.val 1], ?_⟩, ?_⟩
  · simp only [Matrix.det_fin_two_of]
    linear_combination h
  · funext j
    fin_cases j <;> rfl

private theorem bottomRow_mul (A B : KubSpec.Group) :
    (A * B).val 1 = KubSpec.rowMul (A.val 1) B := by
  funext j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, KubSpec.rowMul,
    Matrix.vecMul, dotProduct]

private theorem primitive_rowMul (A : KubSpec.Group) (v : ZSeriesSpec.PrimitiveRow) :
    KubSpec.Primitive (KubSpec.rowMul v.val A) := by
  obtain ⟨B, hB⟩ := exists_bottomRow v
  rw [← hB, ← bottomRow_mul]
  exact bottomRow_primitive (B * A)

private theorem rowMul_mul (v : KubSpec.Row) (A B : KubSpec.Group) :
    KubSpec.rowMul (KubSpec.rowMul v A) B = KubSpec.rowMul v (A * B) := by
  rw [KubSpec.rowMul, KubSpec.rowMul, KubSpec.rowMul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.vecMul_vecMul]

private def primitiveRowsPerm (A : KubSpec.Group) : Equiv.Perm ZSeriesSpec.PrimitiveRow where
  toFun v := ⟨KubSpec.rowMul v.val A, primitive_rowMul A v⟩
  invFun v := ⟨KubSpec.rowMul v.val A⁻¹, primitive_rowMul A⁻¹ v⟩
  left_inv v := by
    apply Subtype.ext
    change KubSpec.rowMul (KubSpec.rowMul v.val A) A⁻¹ = v.val
    rw [rowMul_mul, mul_inv_cancel]
    simp [KubSpec.rowMul]
  right_inv v := by
    apply Subtype.ext
    change KubSpec.rowMul (KubSpec.rowMul v.val A⁻¹) A = v.val
    rw [rowMul_mul, inv_mul_cancel]
    simp [KubSpec.rowMul]

private def embeddedSL (A : KubSpec.Group) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.map embedding.toRingHom A

private theorem height_of_bottomRow (A : KubSpec.Group) (p : Hyperbolic.Coordinates)
    (hp : p ∈ Hyperbolic.upper) :
    integralAction A p 2 = Hyperbolic.rowHeight (embedding (A.val 1 0))
      (embedding (A.val 1 1)) p :=
  Hyperbolic.Implementation.heightFormula (embeddedSL A).val p (embeddedSL A).property hp

private theorem integralAction_upper (A : KubSpec.Group) (p : Hyperbolic.Coordinates)
    (hp : p ∈ Hyperbolic.upper) : integralAction A p ∈ Hyperbolic.upper :=
  (Hyperbolic.Implementation.actionFormula (embeddedSL A).val p (embeddedSL A).property hp).1

private theorem integralAction_mul (A B : KubSpec.Group) (p : Hyperbolic.Coordinates)
    (hp : p ∈ Hyperbolic.upper) :
    integralAction (A * B) p = integralAction A (integralAction B p) := by
  change Hyperbolic.action (embeddedSL (A * B)).val p = _
  rw [show (embeddedSL (A * B)).val = (embeddedSL A).val * (embeddedSL B).val by
    exact congrArg Subtype.val ((Matrix.SpecialLinearGroup.map embedding.toRingHom).map_mul A B)]
  exact Hyperbolic.Implementation.actionLaws.2 (embeddedSL A).val (embeddedSL B).val p
    (embeddedSL A).property (embeddedSL B).property hp

private theorem kernelTerm_integralAction (A : KubSpec.Group) (v : ZSeriesSpec.PrimitiveRow)
    (p : Hyperbolic.Coordinates) (hp : p ∈ Hyperbolic.upper) (s : ℂ) :
    ZSeriesSpec.kernelTerm v (integralAction A p) s =
      ZSeriesSpec.kernelTerm (primitiveRowsPerm A v) p s := by
  obtain ⟨B, hB⟩ := exists_bottomRow v
  unfold ZSeriesSpec.kernelTerm
  simp only [primitiveRowsPerm, Equiv.coe_fn_mk]
  rw [← hB, ← bottomRow_mul, ← height_of_bottomRow B _ (integralAction_upper A p hp),
    ← height_of_bottomRow (B * A) p hp, integralAction_mul B A p hp]

private theorem kernelTerm_zero_row (v : ZSeriesSpec.PrimitiveRow) (hv : v.val 0 = 0)
    (p : Hyperbolic.Coordinates) (s : ℂ) :
    ZSeriesSpec.kernelTerm v p s = (p 2 : ℂ) ^ s := by
  have hu : IsUnit (v.val 1) := by
    apply isCoprime_zero_left.mp
    rw [← hv]
    exact v.property
  obtain ⟨u, hu⟩ := hu
  have hn : normSquared (embedding (v.val 1)) = 1 := by
    have h := Eis.norm_index (v.val 1) (hu ▸ u.ne_zero)
    have ht := Ideal.span_singleton_eq_top.mpr (hu ▸ u.isUnit)
    unfold principal at h
    rw [ht] at h
    have hCard : Nat.card (Integer ⧸ (⊤ : Ideal Integer)) = 1 :=
      Nat.card_unique
    rw [hCard, Nat.cast_one] at h
    exact h.symm
  have hz : normSquared (0 : ℂ) = 0 := by simp [normSquared]
  simp [ZSeriesSpec.kernelTerm, Hyperbolic.rowHeight, hv, hn, hz]

private def familyWeight (ν : Character) : Family → ZSeriesSpec.Weight
  | .base => ZSeriesSpec.eWeight ν
  | .u π => ZSeriesSpec.uWeight ν π
  | .v π => ZSeriesSpec.vWeight ν π

private def squareCoordinates (m : Integer) (y : ℝ) (t : ℝ × ℝ) : Hyperbolic.Coordinates :=
  coordinatesAt (embedding m * ((t.1 : ℂ) + (t.2 : ℂ) * omega)) y

private theorem squareCoordinates_continuous (m : Integer) (y : ℝ) :
    Continuous (squareCoordinates m y) := by
  unfold squareCoordinates coordinatesAt
  fun_prop

private theorem mean_eq_tsum_translated (hconv : ZSeriesSpec.convergenceStatement)
    (ν : Character) (f : Family) (g : KubSpec.Group)
    (y : ℝ) (s : ℂ) (hy : 0 < y) (hs : 2 < s.re) :
    Summable (fun v : ZSeriesSpec.PrimitiveRow =>
      ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
        translatedWeight ν f g v.val * ZSeriesSpec.kernelTerm v
          (squareCoordinates (modulus f) y t) s) ∧
    CuspSpec.average ν f g y s = ∑' v, (fun v : ZSeriesSpec.PrimitiveRow =>
      ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
        translatedWeight ν f g v.val * ZSeriesSpec.kernelTerm v
          (squareCoordinates (modulus f) y t) s) v := by
  let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let Q₀ : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ico 0 1
  have hQ₀ : Q₀ ⊆ Q := Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
  let p := squareCoordinates (modulus f) y
  let P := integralAction g ∘ p
  have hp (t : ℝ × ℝ) : p t ∈ Hyperbolic.upper := hy
  have hP (t : ℝ × ℝ) : P t ∈ Hyperbolic.upper := integralAction_upper g _ (hp t)
  have hPc : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Hyperbolic.Implementation.metricInvariance (embeddedSL g).val (p t)
      (embeddedSL g).property (hp t)).1.continuousAt.comp
        (squareCoordinates_continuous (modulus f) y).continuousAt
  let K := P '' Q
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hPc
  have hKU : K ⊆ Hyperbolic.upper := by rintro _ ⟨t, _, rfl⟩; exact hP t
  have hnormal : ZSeriesSpec.NormalSpatial (familyWeight ν f) s := by
    obtain ⟨hb, haux⟩ := hconv.1 ν s hs
    cases f with
    | base => exact hb
    | u π => exact (haux π).1
    | v π => exact (haux π).2
  let F (v : ZSeriesSpec.PrimitiveRow) (t : ℝ × ℝ) :=
    ZSeriesSpec.summand (familyWeight ν f) s v (P t)
  let G (t : ℝ × ℝ) := familySeries ν f (P t) s
  have hG : ContinuousOn G Q := by
    have h := (hnormal.2.2.1.continuousOn).comp (s := Q) hPc.continuousOn (fun t _ => hP t)
    exact h.congr (fun t _ => by cases f <;> rfl)
  have hGi : IntegrableOn G Q₀ := (hG.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set hQ₀
  have hFi (v : ZSeriesSpec.PrimitiveRow) : IntegrableOn (F v) Q₀ :=
    (((hnormal.1 v).continuousOn.comp hPc.continuousOn (fun t _ => hP t)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQ₀
  obtain ⟨B, hB, hBound⟩ := hnormal.2.1 K hK hKU 0
  have hBound' (v : ZSeriesSpec.PrimitiveRow) {t : ℝ × ℝ} (ht : t ∈ Q₀) : ‖F v t‖ ≤ B v := by
    simpa only [F, norm_iteratedFDeriv_zero] using hBound v (P t) ⟨t, hQ₀ ht, rfl⟩
  have hGsum : G = fun t => ∑' v, F v t := by
    funext t
    cases f <;> rfl
  have hFirst : average ν f g y s = ∫ t in Q₀, G t := by
    unfold CuspSpec.average mean
    change (∫ t in Ico (0 : ℝ) 1, ∫ u in Ico (0 : ℝ) 1, G (t, u)) = _
    have hmu : (volume : Measure (ℝ × ℝ)).restrict Q₀ =
        ((volume : Measure ℝ).restrict (Ico 0 1)).prod
          ((volume : Measure ℝ).restrict (Ico 0 1)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    change _ = ∫ t, G t ∂(volume.restrict Q₀)
    rw [hmu, integral_prod]
    rwa [← hmu]
  have hCount : Countable Integer := by
    exact Function.Injective.countable (f := fun z : Integer => (z.re, z.im)) fun x z h =>
      QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let := hCount
  have hNormSum : Summable (fun v => ∫ t in Q₀, ‖F v t‖) := by
    have hvol : (volume : Measure (ℝ × ℝ)).restrict Q₀ Set.univ = 1 := by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod]
      dsimp [Q₀]
      rw [Measure.prod_prod, Real.volume_Ico]
      norm_num
    have hFin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict Q₀) := ⟨by simp [hvol]⟩
    apply hB.of_nonneg_of_le (fun v => integral_nonneg (fun _ => norm_nonneg _))
    intro v
    have he : (∫ _ : ℝ × ℝ, B v ∂volume.restrict Q₀) = B v := by
      simp [Measure.real, hvol]
    rw [← he]
    apply integral_mono_ae (hFi v).norm (integrable_const _)
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with t ht
    exact hBound' v ht

  have hReindex (v : ZSeriesSpec.PrimitiveRow) :
      (∫ t in Q₀, F (primitiveRowsPerm g⁻¹ v) t) =
        ∫ t in Q₀, translatedWeight ν f g v.val * ZSeriesSpec.kernelTerm v (p t) s := by
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [F, P, Function.comp_apply, ZSeriesSpec.summand]
    rw [kernelTerm_integralAction g _ (p t) (hp t)]
    have he : primitiveRowsPerm g (primitiveRowsPerm g⁻¹ v) = v := (primitiveRowsPerm g).right_inv v
    rw [he]
    dsimp only [p]
    cases f with
    | base => simp [familyWeight, ZSeriesSpec.eWeight, translatedWeight, extra, primitiveRowsPerm]
    | u π => rfl
    | v π =>
        simp only [familyWeight, ZSeriesSpec.vWeight, ZSeriesSpec.eWeight, translatedWeight, extra,
          primitiveRowsPerm, Equiv.coe_fn_mk]
        split <;> simp_all [mul_assoc]
  constructor
  · change Summable (fun v : ZSeriesSpec.PrimitiveRow => ∫ t in Q₀,
        translatedWeight ν f g v.val * ZSeriesSpec.kernelTerm v (p t) s)
    simp_rw [← hReindex]
    have h : Summable (fun v => ∫ t in Q₀, F v t) :=
      hNormSum.of_norm_bounded (fun v => norm_integral_le_integral_norm (F v))
    exact h.comp_injective (primitiveRowsPerm g⁻¹).injective
  · rw [hFirst, hGsum, ← integral_tsum_of_summable_integral_norm hFi hNormSum,
      ← (primitiveRowsPerm g⁻¹).tsum_eq]
    exact tsum_congr hReindex

/-- The residue class and its lattice translate parametrize every
second row entry exactly once. -/
private def residueTranslateEquiv (m : Integer) (hm : m ≠ 0) :
    (Integer ⧸ principal m) × Integer ≃ Integer :=
  Equiv.ofBijective (fun dl => representative m dl.1 + m * dl.2) <| by
    have hred (d : Integer ⧸ principal m) : ZSeriesSpec.reduceAt m (representative m d) = d :=
      Function.rightInverse_surjInv Ideal.Quotient.mk_surjective d
    have hz : ZSeriesSpec.reduceAt m m = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    constructor
    · rintro ⟨d, l⟩ ⟨d', l'⟩ h
      change representative m d + m * l = representative m d' + m * l' at h
      have he := congrArg (ZSeriesSpec.reduceAt m) h
      simp only [map_add, map_mul, hz, zero_mul, add_zero, hred] at he
      subst d'
      exact Prod.ext rfl (mul_left_cancel₀ hm (add_left_cancel h))
    · intro D
      let d := ZSeriesSpec.reduceAt m D
      have hd : ZSeriesSpec.reduceAt m D = ZSeriesSpec.reduceAt m (representative m d) :=
        (hred d).symm
      change Ideal.Quotient.mk (principal m) D =
        Ideal.Quotient.mk (principal m) (representative m d) at hd
      obtain ⟨l, hl⟩ := (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd) :
        m ∣ D - representative m d)
      exact ⟨(d, l), by change _ + m * l = _; rw [← hl]; abel⟩

/-- The integer translates of the unit square partition the plane, with
the boundary assigned by using half-open intervals. -/
private theorem integral_unit_squares {F : ℝ × ℝ → ℂ} (hF : Integrable F) :
    (∑' ij : ℤ × ℤ, ∫ x in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
      F (x + ((ij.1 : ℝ), (ij.2 : ℝ)))) = ∫ x, F x := by
  let Q (ij : ℤ × ℤ) := Ico (ij.1 : ℝ) (ij.1 + 1) ×ˢ Ico (ij.2 : ℝ) (ij.2 + 1)
  have hCover : ⋃ ij, Q ij = univ := by
    ext x
    rcases x with ⟨t, u⟩
    have ht : t ∈ ⋃ i : ℤ, Ico (i : ℝ) (i + 1) := by rw [iUnion_Ico_intCast]; trivial
    have hu : u ∈ ⋃ i : ℤ, Ico (i : ℝ) (i + 1) := by rw [iUnion_Ico_intCast]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    exact iff_of_true (mem_iUnion.mpr ⟨(i, j), hi, hj⟩) trivial
  have hDisj : Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
    intro i j hij
    apply Set.disjoint_prod.mpr
    by_cases he : i.1 = j.1
    · exact Or.inr (pairwise_disjoint_Ico_intCast (α := ℝ)
        (fun h => hij (Prod.ext he h)))
    · exact Or.inl (pairwise_disjoint_Ico_intCast (α := ℝ) he)
  have hS := hasSum_integral_iUnion (fun ij => measurableSet_Ico.prod measurableSet_Ico)
    hDisj hF.integrableOn
  rw [hCover, setIntegral_univ] at hS
  rw [← hS.tsum_eq]
  apply tsum_congr
  intro ij
  let z : ℝ × ℝ := ((ij.1 : ℝ), (ij.2 : ℝ))
  have he : (fun x => x + z) ⁻¹' Q ij = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext x
    change ((ij.1 : ℝ) ≤ x.1 + z.1 ∧ x.1 + z.1 < (ij.1 : ℝ) + 1) ∧
      ((ij.2 : ℝ) ≤ x.2 + z.2 ∧ x.2 + z.2 < (ij.2 : ℝ) + 1) ↔ _
    exact and_congr (by dsimp [z]; constructor <;> rintro ⟨h, h'⟩ <;>
      exact ⟨by linarith, by linarith⟩)
      (by dsimp [z]; constructor <;> rintro ⟨h, h'⟩ <;>
        exact ⟨by linarith, by linarith⟩)
  rw [← he]
  exact (measurePreserving_add_right volume z).setIntegral_preimage_emb
    (Homeomorph.addRight z).measurableEmbedding F (Q ij)

/-- Polar integration of the radial part of the row-height kernel. -/
private theorem radial_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : 1 < s.re) :
    (∫ z : ℂ, ((‖z‖ ^ 2 + a : ℝ) : ℂ) ^ (-s)) =
      (Real.pi : ℂ) * (a : ℂ) ^ (1 - s) / (s - 1) := by
  let F (r : ℝ) : ℂ := ((r ^ 2 + a : ℝ) : ℂ) ^ (-s)
  have hpolar :
      (∫ z : ℂ, ((‖z‖ ^ 2 + a : ℝ) : ℂ) ^ (-s)) =
        (2 * (Real.pi : ℂ)) * ∫ r in Ioi (0 : ℝ), (r : ℂ) * F r := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    calc
      _ = ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ((x.1 : ℂ) * F x.1) * (fun _ : ℝ => (1 : ℂ)) x.2 := by
        apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro x hx
        simp [abs_of_pos (show 0 < x.1 from hx.1), F, Complex.real_smul]
      _ = (2 * (Real.pi : ℂ)) * ∫ r in Ioi (0 : ℝ), (r : ℂ) * F r := by
        rw [Measure.volume_eq_prod, setIntegral_prod_mul
          (fun r : ℝ => (r : ℂ) * F r) (fun _ : ℝ => (1 : ℂ))]
        simp [Complex.real_smul, max_eq_left (by positivity : 0 ≤ Real.pi + Real.pi)]
        ring
  let H (r : ℝ) := r ^ 2 + a
  have hImage : H '' Ioi 0 = Ioi a := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      change a < r ^ 2 + a
      exact lt_add_of_pos_left _ (sq_pos_of_pos (show 0 < r from hr))
    · intro hx
      have hxa : 0 < x - a := sub_pos.mpr hx
      refine ⟨Real.sqrt (x - a), Real.sqrt_pos.mpr hxa, ?_⟩
      dsimp [H]
      rw [Real.sq_sqrt hxa.le, sub_add_cancel]
  have hInj : InjOn H (Ioi 0) := by
    intro r hr t ht h
    change r ^ 2 + a = t ^ 2 + a at h
    nlinarith [show 0 < r + t from add_pos hr ht,
      mul_eq_zero.mp (show (r - t) * (r + t) = 0 by nlinarith)]
  have hChange := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi (a := (0 : ℝ)))
    (f := H) (f' := fun r => 2 * r)
    (fun r _ => by
      simpa [H] using ((hasDerivAt_pow 2 r).add_const a).hasDerivWithinAt) hInj
    (fun r : ℝ => (r : ℂ) ^ (-s))
  rw [hImage] at hChange
  have hChange' : (∫ r in Ioi a, (r : ℂ) ^ (-s)) =
      2 * ∫ r in Ioi (0 : ℝ), (r : ℂ) * F r := by
    rw [hChange, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change |2 * r| • ((H r : ℝ) : ℂ) ^ (-s) = 2 * ((r : ℂ) * F r)
    rw [abs_of_pos (mul_pos two_pos (show 0 < r from hr)), Complex.real_smul, Complex.ofReal_mul]
    simp [F, H, mul_assoc]
  rw [hpolar, mul_comm (2 : ℂ) (Real.pi : ℂ), mul_assoc, ← hChange',
    integral_Ioi_cpow_of_lt (a := -s) (by simpa using neg_lt_neg hs) ha]
  have he : -s + 1 = 1 - s := by ring
  rw [he]
  have hneg : 1 - s = -(s - 1) := by ring
  nth_rw 2 [hneg]
  simp only [div_neg, neg_div, neg_neg, mul_div_assoc]

private def affinePlane (A B : ℂ) (t : ℝ × ℝ) : ℂ :=
  A * ((t.1 : ℂ) + (t.2 : ℂ) * omega) + B

private theorem affinePlane_continuous (A B : ℂ) : Continuous (affinePlane A B) := by
  unfold affinePlane
  fun_prop

private theorem map_affinePlane_volume (A B : ℂ) (hA : A ≠ 0) :
    Measure.map (affinePlane A B) volume =
      ENNReal.ofReal ((normSquared A * (Real.sqrt 3 / 2))⁻¹) •
        (volume : Measure ℂ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![A.re, (A * omega).re; A.im, (A * omega).im]
  have hdet : M.det = normSquared A * (Real.sqrt 3 / 2) := by
    have homega := Eisenstein.omega_coordinates.2
    rw [normSquared, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [M, Matrix.det_fin_two_of, Complex.mul_re, Complex.mul_im, homega]
    ring
  have hpos : 0 < M.det := by
    rw [hdet]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hA) _) (by positivity)
  let equiv := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
  let C := Complex.measurableEquivPi.symm
  let L : (Fin 2 → ℝ) → (Fin 2 → ℝ) := Matrix.toLin' M
  have hL : Measurable L := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have hEq :
      affinePlane A B = (fun z : ℂ => z + B) ∘ C ∘ L ∘ equiv := by
    funext t
    apply Complex.ext
    · change (A * ((t.1 : ℂ) + (t.2 : ℂ) * omega) + B).re =
        ((C (M *ᵥ ![t.1, t.2])) + B).re
      simp [M, C, Complex.mul_re, Complex.mul_im]
      ring
    · change (A * ((t.1 : ℂ) + (t.2 : ℂ) * omega) + B).im =
        ((C (M *ᵥ ![t.1, t.2])) + B).im
      simp [M, C, Complex.mul_re, Complex.mul_im]
      ring
  let shift (z : ℂ) := z + B
  have hShift : Measurable shift := measurable_id.add_const B
  calc
    _ = Measure.map shift (Measure.map C (Measure.map L (Measure.map equiv volume))) := by
      rw [hEq, Measure.map_map hL equiv.measurable,
        Measure.map_map C.measurable (hL.comp equiv.measurable),
        Measure.map_map hShift (C.measurable.comp (hL.comp equiv.measurable))]
    _ = _ := by
      rw [(volume_preserving_finTwoArrow ℝ).symm.map_eq]
      change Measure.map shift (Measure.map C (Measure.map (Matrix.toLin' M) volume)) = _
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hpos.ne', Measure.map_smul, Measure.map_smul,
        abs_of_pos (inv_pos.mpr hpos), hdet, Complex.volume_preserving_equiv_pi.symm.map_eq]
      · rw [show Measure.map shift volume = volume from map_add_right_eq_self volume B]
      · exact hShift.aemeasurable
      · exact C.measurable.aemeasurable

private theorem affinePlane_integral (A B : ℂ) (hA : A ≠ 0) (y : ℝ) (hy : 0 < y)
    (s : ℂ) (hs : 1 < s.re) :
    (∫ t : ℝ × ℝ, ((normSquared (affinePlane A B t) + y ^ 2 : ℝ) : ℂ) ^ (-s)) =
      (((normSquared A * (Real.sqrt 3 / 2))⁻¹ : ℝ) : ℂ) *
        ((Real.pi : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1)) := by
  let F (z : ℂ) := ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ (-s)
  have hF : Continuous F := by
    apply Continuous.cpow (by unfold normSquared; fun_prop) continuous_const
    intro z
    exact Complex.ofReal_mem_slitPlane.mpr (add_pos_of_nonneg_of_pos (by unfold normSquared; positivity)
      (sq_pos_of_pos hy))
  change (∫ t, F (affinePlane A B t)) = _
  rw [← integral_map (affinePlane_continuous A B).measurable.aemeasurable
    hF.aestronglyMeasurable, map_affinePlane_volume A B hA, integral_smul_measure]
  have hpos : 0 < normSquared A * (Real.sqrt 3 / 2) := by
    exact mul_pos (pow_pos (norm_pos_iff.mpr hA) _) (by positivity)
  rw [ENNReal.toReal_ofReal (inv_pos.mpr hpos).le, Complex.real_smul]
  rw [show (∫ z, F z) = _ from radial_integral (y ^ 2) (sq_pos_of_pos hy) s hs]

private theorem rowPlane_integral (C D m : Integer) (hC : C ≠ 0) (hm : m ≠ 0)
    (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 1 < s.re) :
    (∫ t : ℝ × ℝ,
      (Hyperbolic.rowHeight (embedding C) (embedding D) (squareCoordinates m y t) : ℂ) ^ s) =
      planeFactor y s * (elementNorm C : ℂ) ^ (-s) / (elementNorm m : ℂ) := by
  let a := embedding C
  let b := embedding m
  let d := embedding D
  let Y := ‖a‖ * y
  have ha : a ≠ 0 := fun h => hC (Eisenstein.embedding_injective (h.trans (map_zero _).symm))
  have hb : b ≠ 0 := fun h => hm (Eisenstein.embedding_injective (h.trans (map_zero _).symm))
  have hY : 0 < Y := mul_pos (norm_pos_iff.mpr ha) hy
  have hy₀ : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hqC : 0 < normSquared a := pow_pos (norm_pos_iff.mpr ha) _
  have hqM : 0 < normSquared b := pow_pos (norm_pos_iff.mpr hb) _
  have hqC₀ : (normSquared a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqC.ne'
  have hqM₀ : (normSquared b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqM.ne'
  have hysq : Y ^ 2 = normSquared a * y ^ 2 := by simp [Y, normSquared, mul_pow]
  have hden (t : ℝ × ℝ) : 0 < normSquared (affinePlane (a * b) d t) + Y ^ 2 :=
    add_pos_of_nonneg_of_pos (by unfold normSquared; positivity) (sq_pos_of_pos hY)
  have hrow (t : ℝ × ℝ) :
      (Hyperbolic.rowHeight a d (squareCoordinates m y t) : ℂ) ^ s =
        (y : ℂ) ^ s * ((normSquared (affinePlane (a * b) d t) + Y ^ 2 : ℝ) : ℂ) ^ (-s) := by
    have hzz : Hyperbolic.horizontal (squareCoordinates m y t) =
        b * ((t.1 : ℂ) + (t.2 : ℂ) * omega) := by rfl
    have hy' : squareCoordinates m y t 2 = y := rfl
    unfold Hyperbolic.rowHeight
    rw [hzz, hy', ← mul_assoc, ← hysq]
    change ((y / (normSquared (affinePlane (a * b) d t) + Y ^ 2) : ℝ) : ℂ) ^ s = _
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hy.le (hden t).le,
      Complex.cpow_neg, div_eq_mul_inv]
  change (∫ t, (Hyperbolic.rowHeight a d (squareCoordinates m y t) : ℂ) ^ s) = _
  simp_rw [hrow]
  rw [integral_const_mul, affinePlane_integral (a * b) d (mul_ne_zero ha hb) Y hY s hs]
  have hnorm : normSquared (a * b) = normSquared a * normSquared b := by
    simp [normSquared, mul_pow]
  rw [hysq, hnorm, Complex.ofReal_mul (normSquared a) (y ^ 2), Complex.mul_cpow_ofReal_nonneg hqC.le (sq_nonneg y)]
  rw [Complex.ofReal_pow, ← Complex.cpow_ofNat_mul']
  · have hCpow : (normSquared a : ℂ) ^ (1 - s) = (normSquared a : ℂ) * (normSquared a : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hqC₀, Complex.cpow_one]
    have hYpow : (y : ℂ) ^ s * (y : ℂ) ^ (2 * (1 - s)) = (y : ℂ) ^ (2 - s) := by
      rw [← Complex.cpow_add _ _ hy₀]
      congr 1
      ring
    rw [hCpow]
    unfold planeFactor elementNorm
    change _ = _ * (normSquared a : ℂ) ^ (-s) / (normSquared b : ℂ)
    have hS : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast
    rw [show (y : ℂ) ^ s * (((normSquared a : ℂ) * (normSquared b : ℂ) *
        ((Real.sqrt 3 : ℂ) / 2))⁻¹ * ((Real.pi : ℂ) *
          (((normSquared a : ℂ) * (normSquared a : ℂ) ^ (-s)) *
          (y : ℂ) ^ (2 * (1 - s))) / (s - 1))) =
        (y : ℂ) ^ s * (y : ℂ) ^ (2 * (1 - s)) *
          ((((normSquared a : ℂ) * (normSquared b : ℂ) * ((Real.sqrt 3 : ℂ) / 2))⁻¹) *
            ((Real.pi : ℂ) * (normSquared a : ℂ) * (normSquared a : ℂ) ^ (-s) /
              (s - 1))) by ring]
    rw [hYpow]
    field_simp
  · rw [Complex.arg_ofReal_of_nonneg hy.le]
    simpa using Real.pi_pos
  · simp [Complex.arg_ofReal_of_nonneg hy.le, Real.pi_nonneg]

private theorem finite_units : Finite Integerˣ := by
  let U : Set Integer := {1, -1, integralOmega, -integralOmega, integralOmega ^ 2,
    -(integralOmega ^ 2)}
  have hU : U.Finite := by simp [U]
  let := hU.to_subtype
  exact Finite.of_injective (fun u : Integerˣ => (⟨u, (Eis.units_classification u).mp
    u.isUnit⟩ : U)) (fun u v h => Units.ext (congrArg Subtype.val h))

private theorem residueMean_norm_le (m : Integer) [Finite (Integer ⧸ principal m)]
    (F : (Integer ⧸ principal m) → ℂ) {M : ℝ} (hM : ∀ d, ‖F d‖ ≤ M) :
    ‖residueMean m F‖ ≤ M := by
  let := Fintype.ofFinite (Integer ⧸ principal m)
  have hc : 0 < (Fintype.card (Integer ⧸ principal m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold residueMean
  rw [tsum_fintype, Nat.card_eq_fintype_card, norm_div, norm_natCast,
    div_le_iff₀ hc]
  calc
    _ ≤ ∑ d, ‖F d‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Integer ⧸ principal m, M := Finset.sum_le_sum (fun d _ => hM d)
    _ = _ := by simp [mul_comm]

private theorem ramifiedValue_periodic (hperiod : ZCuspScaleSpec.periodicStatement)
    (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k j : ℕ)
    (hk : 4 ≤ k) (hj : 4 ≤ j) (hkj : k % 3 = j % 3) (d : KubSpec.Residue) :
    ramifiedValue ν g u k d = ramifiedValue ν g u j d := by
  have h₁ : 0 < k := by omega
  have h₂ : 0 < j := by omega
  have he : (∃ D, KubSpec.reduce D = d ∧ KubSpec.Primitive (ZCuspScaleSpec.row u k 1 D)) ↔
      (∃ D, KubSpec.reduce D = d ∧ KubSpec.Primitive (ZCuspScaleSpec.row u j 1 D)) := by
    simp only [primitive_ramified_row _ h₁, primitive_ramified_row _ h₂]
  have hp : IsPrimary (1 : Integer) := by change (1 : Integer) - 1 ∈ principal 3; simp
  unfold ramifiedValue
  split
  · rename_i hl
    rw [dite_eq_left (he.mp hl)]
    exact hperiod g (cuspCharacter ν) u k j 1 (Classical.choose hl)
      1 (Classical.choose (he.mp hl)) hk hj hkj hp hp
      (Classical.choose_spec hl).2 (Classical.choose_spec (he.mp hl)).2 rfl
      ((Classical.choose_spec hl).1.trans (Classical.choose_spec (he.mp hl)).1.symm)
  · rename_i hn
    rw [dite_eq_right (mt he.mpr hn)]

private theorem ramifiedMean_bounded (hperiod : ZCuspScaleSpec.periodicStatement)
    (ν : Character) (g : KubSpec.Group) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Integerˣ) (k : ℕ),
      ‖residueMean KubSpec.level (ramifiedValue ν g u k)‖ ≤ M := by
  let := finite_units
  let := finite_level
  let F (t : Integerˣ × Fin 7 × KubSpec.Residue) : ℝ :=
    ‖ramifiedValue ν g t.1 t.2.1 t.2.2‖
  obtain ⟨B, hB⟩ := (Set.finite_range F).bddAbove
  refine ⟨max B 0, le_max_right .., fun u k => residueMean_norm_le _ _ (fun d => ?_)⟩
  apply le_trans _ (le_max_left ..)
  by_cases hk : k < 4
  · exact hB ⟨(u, ⟨k, by omega⟩, d), rfl⟩
  · let j := 4 + (k - 4) % 3
    have hj : j < 7 := by dsimp [j]; omega
    have he : k % 3 = j % 3 := by dsimp [j]; omega
    rw [ramifiedValue_periodic hperiod ν g u k j (by omega) (by dsimp [j]; omega) he d]
    exact hB ⟨(u, ⟨j, hj⟩, d), rfl⟩

private theorem character_norm_le (hexp : ZSeriesSpec.exponentStatement)
    (ν : Character) (c : Integer) : ‖characterValue ν c‖ ≤ 1 := by
  unfold characterValue
  split
  · rename_i hc
    have he := congrArg (fun r => ((ν r : ℂˣ) : ℂ)) (hexp.1 (ZSeriesSpec.primaryClass c hc))
    simp only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] at he
    exact (Complex.norm_eq_one_of_pow_eq_one he (by decide)).le
  · simp

private theorem prime_symbol_norm (π : PrimaryPrime) (c : Integer) :
    ‖cubicSymbol (primeIdeal π) c‖ = 0 ∨ ‖cubicSymbol (primeIdeal π) c‖ = 1 := by
  have hp := (auxiliaryPrimeIdeal π).property
  have hn := primary_prime_away_from_three π
  have h := Symbols.symbol_prime_power 3 1 (primeIdeal π) (primeIdeal π) 1 c hp (pow_one _).symm
  change cubicSymbol (primeIdeal π) c = _ at h
  rw [h, pow_one, localSymbolPower]
  split
  · exact Or.inl norm_zero
  · rename_i hc
    have hq := Ideal.Quotient.eq_zero_iff_mem.not.mpr hc
    have hh := (Symbols.residue_root 3 (primeIdeal π) (Or.inr (Or.inl rfl)) hp hn).2 _ hq
      (residueRoot 3 (primeIdeal π) (Ideal.Quotient.mk (primeIdeal π).val c))
    have he := congrArg embedding (hh.mpr rfl).1
    simp only [map_pow, map_one] at he
    rw [zpow_one, residueSymbol, Complex.norm_eq_one_of_pow_eq_one he (by decide)]
    exact Or.inr rfl

private theorem prime_symbol_norm_le (π : PrimaryPrime) (c : Integer) :
    ‖cubicSymbol (primeIdeal π) c‖ ≤ 1 := by
  rcases prime_symbol_norm π c with h | h <;> simp [h]

private theorem extra_norm_le (hexp : ZSeriesSpec.exponentStatement)
    (ν : Character) (f : Family) (w : KubSpec.Row) : ‖extra ν f w‖ ≤ 1 := by
  cases f with
  | base => simp [extra]
  | u π => exact prime_symbol_norm_le π _
  | v π =>
      change ‖if π.val ∣ w 0 then (characterValue ν π.val)⁻¹ *
        (cubicSymbol (primeIdeal π) (w 1))⁻¹ else 0‖ ≤ 1
      split
      · have hνpow := congrArg (fun r => ((ν r : ℂˣ) : ℂ))
          (hexp.1 (ZSeriesSpec.primaryClass π.val π.property.1))
        simp only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] at hνpow
        rw [characterValue, dite_eq_left π.property.1, norm_mul, norm_inv,
          Complex.norm_eq_one_of_pow_eq_one hνpow (by decide), inv_one, one_mul, norm_inv]
        rcases prime_symbol_norm π (w 1) with h | h <;> simp [h]
      · simp

private theorem primeNorm_gt_one (π : PrimaryPrime) : 1 < primeNorm π := by
  let : (primeIdeal π).val.IsPrime := (auxiliaryPrimeIdeal π).property
  let := Symbols.finite_residue (primeIdeal π)
  change (1 : ℝ) < (Nat.card (Integer ⧸ (primeIdeal π).val) : ℝ)
  exact_mod_cast (Finite.one_lt_card (α := Integer ⧸ (primeIdeal π).val))

private theorem geometric_bound {q b : ℝ} (hq : 1 < q) {s : ℂ} (hs : b < s.re)
    (n : ℕ) : ‖((q : ℂ) ^ (1 - s)) ^ n‖ ≤ (q ^ (1 - b)) ^ n := by
  rw [norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq)]
  refine pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hq.le ?_) _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private theorem summable_geometric_bound {q b : ℝ} (hq : 1 < q) (hb : 1 < b) :
    Summable (fun n : ℕ => (q ^ (1 - b)) ^ n) :=
  summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))

private theorem normalize_factor (q : ℝ) (hq : 0 < q) (s : ℂ) (n : ℕ) :
    (q : ℂ) ^ (-s * n) * (q : ℂ) ^ n = ((q : ℂ) ^ (1 - s)) ^ n := by
  rw [Complex.cpow_mul_nat, ← mul_pow]
  congr 1
  calc
    _ = (q : ℂ) ^ (-s) * (q : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
    _ = (q : ℂ) ^ (1 - s) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
      congr 1
      ring

private theorem primeSeries_analytic_bounded (hexp : ZSeriesSpec.exponentStatement)
    (ν : Character) (f : Family) (g : KubSpec.Group) {b : ℝ} (hb : 1 < b) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (u : Integerˣ) (k : ℕ), AnalyticOnNhd ℂ (primeSeries ν f g u k) (halfPlane b) ∧
        ∀ s ∈ halfPlane b, ‖primeSeries ν f g u k s‖ ≤ M := by
  have hOpen : IsOpen (halfPlane b) := isOpen_lt continuous_const Complex.continuous_re
  have haux (f : Family) (π : PrimaryPrime) (hf : f = .u π ∨ f = .v π) :
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ (u : Integerˣ) (k : ℕ), AnalyticOnNhd ℂ (primeSeries ν f g u k) (halfPlane b) ∧
          ∀ s ∈ halfPlane b, ‖primeSeries ν f g u k s‖ ≤ M := by
    let q := primeNorm π
    have hq : 1 < q := primeNorm_gt_one π
    let B (l : ℕ) := (q ^ (1 - b)) ^ l
    have hB : Summable B := summable_geometric_bound hq hb
    refine ⟨∑' l, B l, tsum_nonneg (fun _ => by dsimp [B]; positivity), fun u k => ?_⟩
    let a (l : ℕ) : ℂ := primeMultiplier ν π u k ^ l * residueMean π.val (fun d =>
      let D := representative π.val d
      let v := ZCuspScaleSpec.row u k (π.val ^ l) D
      if l = 0 then extra ν f (KubSpec.rowMul v g⁻¹) else if d = 0 then 0
      else cubicSymbol (primeIdeal π) D ^ l * extra ν f (KubSpec.rowMul v g⁻¹))
    let : Finite (Integer ⧸ principal π.val) := Symbols.finite_residue (primeIdeal π)
    have ha (l : ℕ) : ‖a l‖ ≤ 1 := by
      have hmul : ‖primeMultiplier ν π u k‖ ≤ 1 := by
        rw [primeMultiplier, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (character_norm_le hexp ν _)).trans
          (prime_symbol_norm_le π _)
      dsimp [a]
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hmul)).trans ?_
      apply residueMean_norm_le
      intro d
      split
      · exact extra_norm_le hexp ν f _
      · split
        · simp
        · rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (prime_symbol_norm_le π _))).trans (extra_norm_le hexp ν f _)
    let F (l : ℕ) (s : ℂ) : ℂ := ((q : ℂ) ^ (1 - s)) ^ l * a l
    have he (s : ℂ) : primeSeries ν f g u k s = ∑' l, F l s := by
      unfold primeSeries
      rcases hf with h | h <;> rw [h] <;> apply tsum_congr <;> intro l <;>
        simp only [F, a, primeCoefficient, h, neg_mul] <;>
        rw [← normalize_factor q (zero_lt_one.trans hq)] <;> dsimp [q] <;> ring_nf
    have hF (l : ℕ) (s : ℂ) (hs : s ∈ halfPlane b) : ‖F l s‖ ≤ B l := by
      simp only [F, norm_mul]
      exact (mul_le_mul_of_nonneg_left (ha l) (norm_nonneg _)).trans
        (by simpa only [mul_one] using geometric_bound hq hs l)
    constructor
    · rw [funext he]
      refine (Complex.differentiableOn_tsum_of_summable_norm hB (fun l => ?_) hOpen hF).analyticOnNhd hOpen
      intro s _
      refine AnalyticAt.differentiableWithinAt ?_
      exact ((analyticAt_const_cpow (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne')
        (analyticAt_const.sub analyticAt_id)).pow l).mul analyticAt_const
    · intro s hs
      rw [he]
      exact tsum_of_norm_bounded hB.hasSum (fun l => hF l s hs)
  cases f with
  | base => exact ⟨1, zero_le_one, fun u k => ⟨analyticOnNhd_const, fun _ _ => by simp [primeSeries]⟩⟩
  | u π => exact haux _ π (Or.inl rfl)
  | v π => exact haux _ π (Or.inr rfl)

private theorem localSeries_analytic (hperiod : ZCuspScaleSpec.periodicStatement)
    (hexp : ZSeriesSpec.exponentStatement) (ν : Character) (f : Family) (g : KubSpec.Group)
    {b : ℝ} (hb : 1 < b) : AnalyticOnNhd ℂ (localSeries ν f g) (halfPlane b) := by
  obtain ⟨M, hM, hPrime⟩ := primeSeries_analytic_bounded hexp ν f g hb
  obtain ⟨N, hN, hRam⟩ := ramifiedMean_bounded hperiod ν g
  let := finite_units
  have hOpen : IsOpen (halfPlane b) := isOpen_lt continuous_const Complex.continuous_re
  let B (uk : Integerˣ × ℕ) : ℝ := (3 ^ (1 - b) : ℝ) ^ uk.2 * (N * M)
  have hB : Summable B := by
    have hGeom := (summable_geometric_bound (by norm_num : (1 : ℝ) < 3) hb).mul_right (N * M)
    apply (summable_prod_of_nonneg (f := B) (fun uk => by dsimp [B]; positivity)).mpr
    exact ⟨fun _ => hGeom, Summable.of_finite⟩
  let F (uk : Integerˣ × ℕ) (s : ℂ) : ℂ :=
    ((3 : ℂ) ^ (1 - s)) ^ uk.2 *
      residueMean KubSpec.level (ramifiedValue ν g uk.1 uk.2) * primeSeries ν f g uk.1 uk.2 s
  have he (s : ℂ) : localSeries ν f g s = ∑' uk, F uk s := by
    unfold localSeries
    apply tsum_congr
    intro uk
    dsimp [F, ramifiedCoefficient]
    have h := normalize_factor 3 (by norm_num) s uk.2
    push_cast at h
    rw [← h]
    ring
  rw [funext he]
  refine (Complex.differentiableOn_tsum_of_summable_norm hB (fun uk => ?_) hOpen
    (fun uk s hs => ?_)).analyticOnNhd hOpen
  · intro s hs
    refine AnalyticAt.differentiableWithinAt ?_
    exact (((analyticAt_const_cpow (by norm_num : (3 : ℂ) ≠ 0)
      (analyticAt_const.sub analyticAt_id)).pow uk.2).mul analyticAt_const).mul
        ((hPrime uk.1 uk.2).1 s hs)
  · simp only [F, norm_mul]
    have hG := geometric_bound (by norm_num : (1 : ℝ) < 3) hs uk.2
    dsimp [B]
    rw [← mul_assoc]
    apply mul_le_mul _ ((hPrime uk.1 uk.2).2 s hs) (norm_nonneg _) (by positivity)
    exact mul_le_mul hG (hRam uk.1 uk.2) (norm_nonneg _) (by positivity)

private theorem J_ne_zero (v : ZSeriesSpec.PrimitiveRow) : KubSpec.J v.val ≠ 0 := by
  unfold KubSpec.J
  split
  · exact one_ne_zero
  · rename_i h
    have hC := (not_or.mp h).1
    obtain ⟨u, k, c, hc, hi, hEq⟩ := primaryIdeal_spec hC
    have hGood (P : NonzeroIdeal) (hp : P.val.IsPrime)
        (hIP : (KubSpec.primaryIdeal (v.val 0)).val ≤ P.val) : (3 : Integer) ∉ P.val := by
      intro h3
      have hP := Eis.ramified_prime.2.2.2.2.2 _ hp h3
      have hm : c ∈ principal c := Ideal.mem_span_singleton_self _
      rw [hi] at hm
      have hm' := hIP hm
      rw [hP] at hm'
      exact primary_not_ramified hc (Ideal.mem_span_singleton.mp hm')
    have hquot : IsUnit (Ideal.Quotient.mk (KubSpec.primaryIdeal (v.val 0)).val (v.val 1)) := by
      let R := Ideal.Quotient.mk (KubSpec.primaryIdeal (v.val 0)).val
      have hcz : R c = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [← hi]
        exact Ideal.mem_span_singleton_self _
      have hCz : R (v.val 0) = 0 := by
        rw [congrArg R hEq, map_mul, hcz, mul_zero]
      obtain ⟨a, b, h⟩ := v.property.map R
      rw [hCz, mul_zero, zero_add] at h
      exact ⟨⟨R (v.val 1), b, by simpa only [mul_comm (R (v.val 1)) b] using h, h⟩, rfl⟩
    exact fun hz => (Symbols.symbol_nonunit 3 _ 1 (v.val 1) (Or.inr (Or.inl rfl)) hGood).mp hz hquot

private theorem J_swap_ne_zero (v : ZSeriesSpec.PrimitiveRow) :
    KubSpec.J ![v.val 1, v.val 0] ≠ 0 :=
  J_ne_zero ⟨![v.val 1, v.val 0], v.property.symm⟩

private theorem W_ne_zero (v : ZSeriesSpec.PrimitiveRow) : KubSpec.W v.val ≠ 0 := by
  unfold KubSpec.W
  split
  · exact one_ne_zero
  · rename_i hv
    split
    · have h := J_swap_ne_zero v
      simpa [KubSpec.J, (not_or.mp hv).1, (not_or.mp hv).2] using h
    · exact J_ne_zero v

private theorem W_eq_J_of_primary (v : KubSpec.Row) (hv : IsPrimary (v 0)) :
    KubSpec.W v = KubSpec.J v := by
  by_cases hz : v 0 = 0 ∨ v 1 = 0
  · simp [KubSpec.W, KubSpec.J, hz]
  · simp [KubSpec.W, hz, primary_not_ramified hv]

private theorem translatedWeight_eq_cuspFactor (ν : Character) (f : Family)
    (g : KubSpec.Group) (v : ZSeriesSpec.PrimitiveRow) :
    translatedWeight ν f g v.val =
      KubSpec.J v.val * ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) v.val *
        extra ν f (KubSpec.rowMul v.val g⁻¹) := by
  unfold translatedWeight ZCuspScaleSpec.cuspFactor characterValue
  dsimp only
  split
  · rename_i hp
    have he : toSeriesResidues (ZCuspScaleSpec.primaryResidue
        (KubSpec.rowMul v.val g⁻¹ 0) hp) =
          ZSeriesSpec.primaryClass (KubSpec.rowMul v.val g⁻¹ 0) hp := rfl
    simp only [cuspCharacter, MonoidHom.comp_apply, he]
    field_simp [J_ne_zero v]
  · rename_i hp
    simp

private theorem characterValue_congr (ν : Character) {C C' : Integer}
    (h : KubSpec.reduce C = KubSpec.reduce C') :
    characterValue ν C = characterValue ν C' := by
  have hp (t : Integer) : IsPrimary t ↔ ZSeriesSpec.reduceAt 3 t = 1 := by
    rw [← map_one (ZSeriesSpec.reduceAt 3)]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := principal 3) t 1).symm
  have hh := congrArg ZSeriesSpec.reduceThree h
  change ZSeriesSpec.reduceAt 3 C = ZSeriesSpec.reduceAt 3 C' at hh
  have he : IsPrimary C ↔ IsPrimary C' := by rw [hp, hp, hh]
  by_cases hc : IsPrimary C
  · rw [characterValue, characterValue, dite_eq_left hc, dite_eq_left (he.mp hc)]
    congr 2
    exact Subtype.ext h
  · simp [characterValue, hc, mt he.mpr hc]

private theorem translatedWeight_congr (ν : Character) (f : Family)
    (a b : KubSpec.Row) (hW : KubSpec.W a = KubSpec.W b)
    (hr : ∀ i, ZSeriesSpec.reduceAt (modulus f) (a i) = ZSeriesSpec.reduceAt (modulus f) (b i)) :
    characterValue ν (a 0) * KubSpec.W a * extra ν f a =
      characterValue ν (b 0) * KubSpec.W b * extra ν f b := by
  have hDvd : KubSpec.level ∣ modulus f := by cases f <;> simp [modulus]
  have hν := characterValue_congr ν (reduceAt_eq_of_dvd hDvd (hr 0))
  rw [hν, hW]
  cases f with
  | base => rfl
  | u π =>
      have hm : π.val ∣ modulus (.u π) := dvd_mul_left _ _
      have h := Symbols.symbol_mk_eq 3 (primeIdeal π) 1 (a 0) (b 0)
        (reduceAt_eq_of_dvd hm (hr 0))
      simp only [extra, cubicSymbol]
      rw [h]
  | v π =>
      have hm : π.val ∣ modulus (.v π) := dvd_mul_left _ _
      have h := Symbols.symbol_mk_eq 3 (primeIdeal π) 1 (a 1) (b 1)
        (reduceAt_eq_of_dvd hm (hr 1))
      have hCond : π.val ∣ a 0 ↔ π.val ∣ b 0 := by
        have hr' := reduceAt_eq_of_dvd hm (hr 0)
        constructor <;> intro hd <;> apply Ideal.mem_span_singleton.mp <;>
          apply Ideal.Quotient.eq_zero_iff_mem.mp
        · exact hr'.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd))
        · exact hr'.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd))
      simp only [extra, cubicSymbol, hCond, h]

private theorem modulus_ne_zero (f : Family) : modulus f ≠ 0 := by
  have hm : KubSpec.level ≠ 0 := by decide
  cases f with
  | base => exact hm
  | u π => exact mul_ne_zero hm π.property.2.ne_zero
  | v π => exact mul_ne_zero hm π.property.2.ne_zero

private theorem primitive_shift_iff (C D t : Integer) :
    IsCoprime C (D + C * t) ↔ IsCoprime C D := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a + b * t, b, by linear_combination h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a - b * t, b, by linear_combination h⟩

private theorem rowMul_upperShear (C D t : Integer) :
    KubSpec.rowMul ![C, D] (KubSpec.upperShear t) = ![C, D + C * t] := by
  funext j
  fin_cases j <;> simp [KubSpec.rowMul, KubSpec.upperShear, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, add_comm]

private def primitiveRowsByFirst : (Σ C : Integer, {D : Integer // IsCoprime C D}) ≃
    ZSeriesSpec.PrimitiveRow where
  toFun CD := ⟨![CD.1, CD.2.val], CD.2.property⟩
  invFun v := ⟨v.val 0, ⟨v.val 1, v.property⟩⟩
  left_inv := fun _ => rfl
  right_inv v := Subtype.ext (by funext j; fin_cases j <;> rfl)

private def zeroFirstRows : Integerˣ ≃ {D : Integer // IsCoprime 0 D} :=
  Equiv.ofBijective (fun u => ⟨u, isCoprime_zero_left.mpr u.isUnit⟩) ⟨
    fun u v h => Units.ext (congrArg Subtype.val h), fun d => by
      obtain ⟨u, hu⟩ := isCoprime_zero_left.mp d.property
      exact ⟨u, Subtype.ext hu⟩⟩

private def primitiveSecondResidues (C m : Integer) :=
  {d : Integer ⧸ principal (C * m) // IsCoprime C (representative (C * m) d)}

private def primitiveSecondEquiv (C m : Integer) (hC : C ≠ 0) (hm : m ≠ 0) :
    primitiveSecondResidues C m × Integer ≃ {D : Integer // IsCoprime C D} :=
  Equiv.ofBijective (fun dl =>
    ⟨residueTranslateEquiv (C * m) (mul_ne_zero hC hm) (dl.1.val, dl.2), by
      change IsCoprime C (representative (C * m) dl.1.val + C * m * dl.2)
      rw [mul_assoc, primitive_shift_iff]
      exact dl.1.property⟩) <| by
    let E := residueTranslateEquiv (C * m) (mul_ne_zero hC hm)
    constructor
    · rintro ⟨d, l⟩ ⟨d', l'⟩ h
      have he : (d.val, l) = (d'.val, l') := E.injective (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : (Integer ⧸ principal (C * m)) × Integer => z.2) he)
    · intro D
      obtain ⟨⟨d, l⟩, he⟩ := E.surjective D.val
      change representative (C * m) d + C * m * l = D.val at he
      have hD : IsCoprime C (representative (C * m) d + C * m * l) := he.symm ▸ D.property
      rw [mul_assoc, primitive_shift_iff] at hD
      exact ⟨(⟨d, hD⟩, l), Subtype.ext he⟩

private theorem square_rowHeight_shift (C D m l : Integer) (y : ℝ) (t : ℝ × ℝ) :
    Hyperbolic.rowHeight (embedding C) (embedding (D + C * m * l))
        (squareCoordinates m y t) =
      Hyperbolic.rowHeight (embedding C) (embedding D)
        (squareCoordinates m y (t + ((l.re : ℝ), (l.im : ℝ)))) := by
  have h₁ : squareCoordinates m y t 2 = y := rfl
  have h₂ : squareCoordinates m y (t + ((l.re : ℝ), (l.im : ℝ))) 2 = y := rfl
  have hpos (p : ℝ × ℝ) : Hyperbolic.horizontal (squareCoordinates m y p) =
      embedding m * ((p.1 : ℂ) + (p.2 : ℂ) * omega) := rfl
  unfold Hyperbolic.rowHeight
  rw [h₁, h₂, hpos, hpos, map_add, map_mul, map_mul, Eisenstein.embedding_apply l]
  congr 3
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem family_monomial (hbase : ZSeriesSpec.baseGroupStatement)
    (hcommon : ZSeriesSpec.commonGroupStatement) (ν : Character) (f : Family) :
    ∃ (ρ : KubSpec.Group →* Equiv.Perm
      (ZSeriesSpec.ResidueRows (modulus f) × ZSeriesSpec.CubeRoot)) (H : Subgroup KubSpec.Group),
      ZSeriesSpec.MonomialFormula (modulus f) ρ ∧ H ≤ ρ.ker ∧
      ∀ (t : Integer), modulus f ∣ t →
        ∀ g : KubSpec.Group, g * KubSpec.upperShear t * g⁻¹ ∈ H := by
  have get (m : Integer) (S : Set ZSeriesSpec.Series)
      (h : ZSeriesSpec.invariantStatement m S) :
      ∃ (ρ : KubSpec.Group →* Equiv.Perm
          (ZSeriesSpec.ResidueRows m × ZSeriesSpec.CubeRoot)) (H : Subgroup KubSpec.Group),
        ZSeriesSpec.MonomialFormula m ρ ∧ H ≤ ρ.ker ∧
          ∀ (t : Integer), m ∣ t → ∀ g : KubSpec.Group, g * KubSpec.upperShear t * g⁻¹ ∈ H := by
    obtain ⟨ρ, H, hM, _, hH, _, _, hT, _⟩ := h
    exact ⟨ρ, H, hM, hH ▸ inf_le_left, hT⟩
  cases f with
  | base => exact get _ _ (hbase ν)
  | u π => exact get _ _ (hcommon ν π)
  | v π => exact get _ _ (hcommon ν π)

/-- Periodicity of each translated row weight under shifts of its
second entry by the first entry times a period. -/
private theorem translatedWeight_periodic
    (hbase : ZSeriesSpec.baseGroupStatement) (hcommon : ZSeriesSpec.commonGroupStatement)
    (ν : Character) (f : Family) (g : KubSpec.Group) (v : ZSeriesSpec.PrimitiveRow)
    (t : Integer) (ht : modulus f ∣ t) :
    translatedWeight ν f g (KubSpec.rowMul v.val (KubSpec.upperShear t)) =
      translatedWeight ν f g v.val := by
  obtain ⟨ρ, H, hM, hSub, hPeriods⟩ := family_monomial hbase hcommon ν f
  let A := g * KubSpec.upperShear t * g⁻¹
  let a := primitiveRowsPerm g⁻¹ v
  let b := primitiveRowsPerm A a
  have hb : b.val = KubSpec.rowMul a.val (A⁻¹)⁻¹ := by simp [b, primitiveRowsPerm]
  have hKer : ρ A⁻¹ = 1 := hSub (H.inv_mem (hPeriods t ht g))
  have h := hM A⁻¹ a b hb 1
  rw [hKer] at h
  have hRows : ∀ i, ZSeriesSpec.reduceAt (modulus f) (b.val i) =
      ZSeriesSpec.reduceAt (modulus f) (a.val i) := by
    intro i
    exact (congrFun (congrArg Subtype.val h.1) i).symm
  have hRatio : KubSpec.ratio a.val A = 1 := by
    simpa using h.2.symm
  have hW : KubSpec.W b.val = KubSpec.W a.val := by
    rw [KubSpec.ratio, ← show b.val = KubSpec.rowMul a.val A from rfl,
      div_eq_iff (W_ne_zero a), one_mul] at hRatio
    exact hRatio
  have he : b.val = KubSpec.rowMul (KubSpec.rowMul v.val (KubSpec.upperShear t)) g⁻¹ := by
    change KubSpec.rowMul (KubSpec.rowMul v.val g⁻¹) (g * KubSpec.upperShear t * g⁻¹) = _
    rw [rowMul_mul, rowMul_mul]
    congr 1
    group
  rw [translatedWeight, translatedWeight, ← he]
  exact translatedWeight_congr ν f b.val a.val hW hRows

private def integerCoordinatesEquiv : Integer ≃ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun ij := ⟨ij.1, ij.2⟩
  left_inv _ := QuadraticAlgebra.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl

private def integratedRow (ν : Character) (f : Family) (g : KubSpec.Group)
    (y : ℝ) (s : ℂ) (v : ZSeriesSpec.PrimitiveRow) : ℂ :=
  ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
    translatedWeight ν f g v.val * ZSeriesSpec.kernelTerm v
      (squareCoordinates (modulus f) y t) s

private theorem integratedRow_zero (ν : Character) (f : Family) (g : KubSpec.Group)
    (y : ℝ) (s : ℂ) (v : ZSeriesSpec.PrimitiveRow) (hv : v.val 0 = 0) :
    integratedRow ν f g y s v = translatedWeight ν f g v.val * (y : ℂ) ^ s := by
  unfold integratedRow
  simp_rw [kernelTerm_zero_row v hv]
  change (∫ _ : ℝ × ℝ in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
      translatedWeight ν f g v.val * (y : ℂ) ^ s) = _
  rw [integral_const, measureReal_restrict_apply_univ, Measure.volume_eq_prod, Measure.real,
    Measure.prod_prod, Real.volume_Ico]
  simp

private theorem elementNorm_pos {C : Integer} (hC : C ≠ 0) : 0 < elementNorm C := by
  have h : embedding C ≠ 0 := fun h => hC (Eisenstein.embedding_injective (h.trans (map_zero _).symm))
  exact pow_pos (norm_pos_iff.mpr h) _

private theorem planeFactor_ne_zero (y : ℝ) (s : ℂ) (hy : 0 < y) (hs : 1 < s.re) :
    planeFactor y s ≠ 0 := by
  have hne : s - 1 ≠ 0 := by
    intro he
    have hRe := congrArg Complex.re (sub_eq_zero.mp he)
    simp at hRe
    linarith
  unfold planeFactor
  exact div_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') hne)

private theorem sum_integratedRow_residue
    (hbase : ZSeriesSpec.baseGroupStatement) (hcommon : ZSeriesSpec.commonGroupStatement)
    (ν : Character) (f : Family) (g : KubSpec.Group) (y : ℝ) (s : ℂ)
    (hy : 0 < y) (hs : 1 < s.re) (C D : Integer) (hC : C ≠ 0) (hCD : IsCoprime C D) :
    (∑' l : Integer, integratedRow ν f g y s
      ⟨![C, D + C * modulus f * l], by
        change IsCoprime C (D + C * modulus f * l)
        rw [mul_assoc, primitive_shift_iff]
        exact hCD⟩) =
      translatedWeight ν f g ![C, D] *
        (planeFactor y s * (elementNorm C : ℂ) ^ (-s) / (elementNorm (modulus f) : ℂ)) := by
  let m := modulus f
  let F (t : ℝ × ℝ) :=
    (Hyperbolic.rowHeight (embedding C) (embedding D) (squareCoordinates m y t) : ℂ) ^ s
  have hF : Integrable F := by
    by_contra hf
    have h := rowPlane_integral C D m hC (modulus_ne_zero f) y hy s hs
    change (∫ t, F t) = _ at h
    rw [integral_undef hf] at h
    have h₁ : (elementNorm C : ℂ) ^ (-s) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (elementNorm_pos hC).ne'))
    have h₂ : (elementNorm m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (elementNorm_pos (modulus_ne_zero f)).ne'
    have h₃ := planeFactor_ne_zero y s hy hs
    exact (div_ne_zero (mul_ne_zero h₃ h₁) h₂) h.symm
  have hpart : (∑' l : Integer, ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
      F (t + ((l.re : ℝ), (l.im : ℝ)))) = ∫ t, F t := by
    rw [← integerCoordinatesEquiv.symm.tsum_eq]
    exact integral_unit_squares hF
  rw [← show (∫ t, F t) = _ from rowPlane_integral C D m hC (modulus_ne_zero f) y hy s hs,
    ← hpart, ← tsum_mul_left]
  apply tsum_congr
  intro l
  unfold integratedRow
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hWeight := translatedWeight_periodic hbase hcommon ν f g
    (⟨![C,D], hCD⟩ : ZSeriesSpec.PrimitiveRow) (m * l) (dvd_mul_right m l)
  rw [rowMul_upperShear, ← mul_assoc] at hWeight
  rw [hWeight]
  change translatedWeight ν f g ![C,D] *
    (Hyperbolic.rowHeight (embedding C) (embedding (D + C * m * l)) (squareCoordinates m y t) : ℂ) ^ s =
      translatedWeight ν f g ![C,D] * F (t + ((l.re : ℝ), (l.im : ℝ)))
  rw [square_rowHeight_shift]

private theorem unfolding_with_summability (hconv : ZSeriesSpec.convergenceStatement)
    (hbase : ZSeriesSpec.baseGroupStatement) (hcommon : ZSeriesSpec.commonGroupStatement) :
    ∀ (ν : Character) (f : Family) (g : KubSpec.Group) (y : ℝ) (s : ℂ), 0 < y → 2 < s.re →
      Summable (fun C : {C : Integer // C ≠ 0} =>
        (elementNorm C.val : ℂ) ^ (-s) * unfoldedCoefficient ν f g C.val) ∧
      average ν f g y s =
        constantCoefficient ν f g * (y : ℂ) ^ s +
        planeFactor y s * ∑' C : {C : Integer // C ≠ 0},
          (elementNorm C.val : ℂ) ^ (-s) * unfoldedCoefficient ν f g C.val := by
  intro ν f g y s hy hs
  let m := modulus f
  let T := integratedRow ν f g y s
  obtain ⟨hS, hMean⟩ := mean_eq_tsum_translated hconv ν f g y s hy hs
  change Summable T at hS
  change CuspSpec.average ν f g y s = ∑' v, T v at hMean
  let Φ (C : Integer) := ∑' D : {D : Integer // IsCoprime C D},
    T (primitiveRowsByFirst ⟨C,D⟩)
  have hSum : Summable (fun CD : Σ C : Integer, {D : Integer // IsCoprime C D} =>
      T (primitiveRowsByFirst CD)) := hS.comp_injective primitiveRowsByFirst.injective
  have hSus : Summable Φ := hSum.sigma
  have hOrdered : CuspSpec.average ν f g y s = ∑' C, Φ C := by
    rw [hMean, ← primitiveRowsByFirst.tsum_eq, hSum.tsum_sigma]
  have hSplit : (∑' C, Φ C) = Φ 0 + ∑' C : {C : Integer // C ≠ 0}, Φ C.val := by
    rw [hSus.tsum_eq_add_tsum_ite 0]
    congr 1
    change _ = ∑' C : {C : Integer | C ≠ 0}, Φ C.val
    rw [tsum_subtype]
    apply tsum_congr
    intro C
    by_cases hC : C = 0 <;> simp [Set.indicator, hC]
  have hZero : Φ 0 = constantCoefficient ν f g * (y : ℂ) ^ s := by
    unfold Φ constantCoefficient
    rw [← zeroFirstRows.tsum_eq, ← tsum_mul_right]
    exact tsum_congr (fun D => integratedRow_zero ν f g y s _ rfl)
  have hPos (C : Integer) (hC : C ≠ 0) :
      Φ C = planeFactor y s * ((elementNorm C : ℂ) ^ (-s) * unfoldedCoefficient ν f g C) := by
    let E := primitiveSecondEquiv C m hC (modulus_ne_zero f)
    have hSE : Summable (fun dl : primitiveSecondResidues C m × Integer =>
        T (primitiveRowsByFirst ⟨C, E dl⟩)) :=
      (hSum.sigma_factor C).comp_injective E.injective
    unfold Φ unfoldedCoefficient
    rw [← E.tsum_eq, hSE.tsum_prod]
    have hFixed (d : primitiveSecondResidues C m) :
        (∑' l : Integer, T (primitiveRowsByFirst ⟨C, E (d, l)⟩)) =
          translatedWeight ν f g ![C, representative (C * m) d.val] *
            (planeFactor y s * (elementNorm C : ℂ) ^ (-s) / (elementNorm m : ℂ)) :=
      sum_integratedRow_residue hbase hcommon ν f g y s hy (by linarith) C _ hC d.property
    simp_rw [hFixed]
    rw [tsum_mul_right]
    have hWeight :
        (∑' d : primitiveSecondResidues C m,
          translatedWeight ν f g ![C, representative (C * m) d.val]) =
          ∑' d : Integer ⧸ principal (C * m),
            let R : KubSpec.Row := ![C, representative (C * m) d]
            if KubSpec.Primitive R then
              KubSpec.J R * ZCuspScaleSpec.cuspFactor g (cuspCharacter ν) R *
                extra ν f (KubSpec.rowMul R g⁻¹) else 0 := by
      change (∑' d : {d : Integer ⧸ principal (C * m) |
        IsCoprime C (representative (C * m) d)}, _) = _
      rw [tsum_subtype {d | IsCoprime C (representative (C * m) d)}
        (fun d => translatedWeight ν f g ![C, representative (C * m) d])]
      apply tsum_congr
      intro d
      by_cases hd : IsCoprime C (representative (C * m) d)
      · simpa [Set.indicator, hd, KubSpec.Primitive] using
          translatedWeight_eq_cuspFactor ν f g ⟨![C, representative (C * m) d], hd⟩
      · simp [Set.indicator, hd, KubSpec.Primitive]
    rw [hWeight]
    change _ = planeFactor y s * ((elementNorm C : ℂ) ^ (-s) * (_ / (elementNorm m : ℂ)))
    ring
  constructor
  · have h := (hSus.comp_injective (i := fun C : {C : Integer // C ≠ 0} => C.val)
      Subtype.val_injective).div_const (planeFactor y s)
    apply h.congr
    intro C
    change Φ C.val / planeFactor y s = _
    rw [hPos C.val C.property, mul_div_cancel_left₀ _ (planeFactor_ne_zero y s hy (by linarith))]
  · rw [hOrdered, hSplit, hZero, ← tsum_mul_left]
    congr 1
    exact tsum_congr (fun C => hPos C.val C.property)

theorem unfolding_conditional (hconv : ZSeriesSpec.convergenceStatement)
    (hbase : ZSeriesSpec.baseGroupStatement) (hcommon : ZSeriesSpec.commonGroupStatement) :
    unfoldingStatement := by
  intro ν f g y s hy hs
  exact (unfolding_with_summability hconv hbase hcommon ν f g y s hy hs).2

private theorem primary_unit_eq_one (u : Integerˣ) (hu : IsPrimary (u : Integer)) : u = 1 := by
  obtain ⟨v, _, huniq⟩ := Eis.units_modulo_three 1 isUnit_one
  have hred : ZSeriesSpec.reduceAt 3 (u : Integer) = 1 :=
    (ZSeriesSpec.primaryClass (u : Integer) hu).property
  exact Units.ext ((huniq _ ⟨u.isUnit, hred⟩).trans
    (huniq 1 ⟨isUnit_one, map_one _⟩).symm)

private theorem primaryIdeal_one : (KubSpec.primaryIdeal 1).val = ⊤ := by
  unfold KubSpec.primaryIdeal
  have hex : ∃ I : NonzeroIdeal, ∃ (u : Integerˣ) (k : ℕ) (c : Integer),
      IsPrimary c ∧ principal c = I.val ∧ 1 = (u : Integer) * ramifiedInteger ^ k * c := by
    refine ⟨⟨⊤, top_ne_bot⟩, 1, 0, 1, ?_, ?_, by simp⟩
    · change (1 : Integer) - 1 ∈ principal 3
      simp
    · exact Ideal.span_singleton_eq_top.mpr isUnit_one
  obtain ⟨u, k, c, _, hi, he⟩ := Classical.epsilon_spec hex
  rw [← hi]
  exact Ideal.span_singleton_eq_top.mpr (isUnit_of_dvd_one ⟨u * ramifiedInteger ^ k, by
    simpa only [mul_comm c] using he⟩)

private theorem J_one (D : Integer) : KubSpec.J ![1, D] = 1 := by
  unfold KubSpec.J
  split
  · rfl
  · exact Symbols.symbol_unit_denominator 3 _ 1 D primaryIdeal_one

private theorem cuspFactor_infinity (ν : Character) (u : Integerˣ) (k : ℕ) (D : Integer) :
    ZCuspScaleSpec.cuspFactor 1 (cuspCharacter ν) (ZCuspScaleSpec.row u k 1 D) =
      if u = 1 ∧ k = 0 then 1 else 0 := by
  have hrow : KubSpec.rowMul (ZCuspScaleSpec.row u k 1 D) (1 : KubSpec.Group)⁻¹ =
      ZCuspScaleSpec.row u k 1 D := by simp [KubSpec.rowMul]
  unfold ZCuspScaleSpec.cuspFactor
  simp only [hrow]
  split
  · rename_i hp
    have hp' : IsPrimary ((u : Integer) * ramifiedInteger ^ k) := by
      simpa [ZCuspScaleSpec.row] using hp
    have hk : k = 0 := by
      by_contra hn
      apply primary_not_ramified hp'
      exact (dvd_pow_self _ hn).mul_left _
    have hu : u = 1 := primary_unit_eq_one u (by simpa [hk] using hp')
    subst u
    subst k
    have hh : ZCuspScaleSpec.primaryResidue
        (ZCuspScaleSpec.row (1 : Integerˣ) 0 1 D 0) hp = 1 := by
      apply Subtype.ext
      simp [ZCuspScaleSpec.primaryResidue, ZCuspScaleSpec.row]
    have hn : ¬ ramifiedInteger ∣ (1 : Integer) := primary_not_ramified (by
      change (1 : Integer) - 1 ∈ principal 3
      simp)
    have hr : ZCuspScaleSpec.row (1 : Integerˣ) 0 1 D = ![1, D] := by
      simp [ZCuspScaleSpec.row]
    rw [hh, map_one, hr, J_one]
    by_cases hD : D = 0 <;> simp [KubSpec.W, hD, hn, J_one]
  · rename_i hp
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    apply hp
    change IsPrimary ((1 : Integer) * ramifiedInteger ^ 0 * 1)
    simpa using (show IsPrimary (1 : Integer) by
      change (1 : Integer) - 1 ∈ principal 3
      simp)

private theorem ramifiedValue_infinity (ν : Character) (u : Integerˣ) (k : ℕ)
    (d : KubSpec.Residue) :
    ramifiedValue ν 1 u k d = if u = 1 ∧ k = 0 then 1 else 0 := by
  unfold ramifiedValue
  split
  · exact cuspFactor_infinity ν u k _
  · rename_i h
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    apply h
    obtain ⟨D, hD⟩ := Ideal.Quotient.mk_surjective d
    exact ⟨D, hD, by
      change IsCoprime ((1 : Integer) * ramifiedInteger ^ 0 * 1) D
      simpa using (isCoprime_one_left : IsCoprime (1 : Integer) D)⟩

private theorem localSeries_base_infinity (ν : Character) (s : ℂ) :
    localSeries ν .base 1 s = 1 := by
  let := finite_level
  let := Fintype.ofFinite KubSpec.Residue
  have hmean : residueMean KubSpec.level (fun _ => 1) = 1 := by
    have hc : (Fintype.card KubSpec.Residue : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [residueMean, tsum_fintype, Nat.card_eq_fintype_card, hc]
  have hc (u : Integerˣ) (k : ℕ) :
      ramifiedCoefficient ν 1 u k = if u = 1 ∧ k = 0 then 1 else 0 := by
    unfold ramifiedCoefficient
    rw [show ramifiedValue ν 1 u k = fun _ => if u = 1 ∧ k = 0 then 1 else 0 from
      funext (ramifiedValue_infinity ν u k)]
    split
    · rename_i h
      rw [hmean, h.2, pow_zero, one_mul]
    · simp [residueMean]
  unfold localSeries
  rw [tsum_eq_single (1, 0)]
  · simp [hc, primeSeries]
  · intro uk huk
    have h : ¬ (uk.1 = 1 ∧ uk.2 = 0) := fun hh => huk (Prod.ext hh.1 hh.2)
    simp [primeSeries, hc, h]

/-- Use the slope at the critical parameter to remove a zero numerator. -/
private theorem analytic_divisor_removal {N : ℂ → ℂ}
    (hN : AnalyticOnNhd ℂ N continuationDomain) (hzero : N criticalParameter = 0) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F continuationDomain ∧
      ∀ s ≠ criticalParameter, F s = N s / (s - criticalParameter) := by
  refine ⟨dslope N criticalParameter, ?_, ?_⟩
  · exact (Complex.analyticOnNhd_iff_differentiableOn open_continuationDomain).mpr
      ((Complex.differentiableOn_dslope (open_continuationDomain.mem_nhds
        criticalParameter_mem)).2 hN.differentiableOn)
  · intro s hs
    simp [dslope_of_ne _ hs, slope, hzero, div_eq_inv_mul]

private def zetaNumerator (S : Finset PrimeIdeal) : ℂ → ℂ :=
  Classical.choose (ZZeta.deletion S).2

private theorem zetaNumerator_spec (f : Family) :
    AnalyticOnNhd ℂ (zetaNumerator (deletedPrimes f)) (halfPlane (1 / 2)) ∧
      zetaNumerator (deletedPrimes f) 1 ≠ 0 ∧
      ∀ s : ℂ, 1 < s.re →
        zetaNumerator (deletedPrimes f) s = (s - 1) * deletedZeta f s := by
  obtain ⟨hG, _, ⟨r, hr, he⟩, hEq⟩ := Classical.choose_spec (ZZeta.deletion (deletedPrimes f)).2
  refine ⟨hG, ?_, fun s hs => ?_⟩
  · change zetaNumerator (deletedPrimes f) 1 = (r : ℂ) at he
    rw [he]
    exact_mod_cast hr.ne'
  · rw [deletedZeta_eq]
    exact hEq s hs

private def poleFactor (f : Family) (y : ℝ) (s : ℂ) : ℂ :=
  planeFactor y s * zetaNumerator (deletedPrimes f) (3 * s - 3) /
    (3 * deletedZeta f (3 * s - 2))

private theorem poleFactor_analytic_nonzero (f : Family) (y : ℝ) (hy : 0 < y) :
    AnalyticOnNhd ℂ (poleFactor f y) continuationDomain ∧
      poleFactor f y criticalParameter ≠ 0 := by
  obtain ⟨hZ, hZ₀, _⟩ := zetaNumerator_spec f
  obtain ⟨hReg, hNZ⟩ := deletedZeta_regular f
  have hMaps₁ (s : ℂ) (hs : s ∈ continuationDomain) : 3 * s - 3 ∈ halfPlane (1 / 2) := by
    change (7 / 6 : ℝ) < s.re at hs
    change (1 / 2 : ℝ) < (3 * s - 3).re
    simp [Complex.sub_re, Complex.mul_re]
    linarith
  have hMaps₂ (s : ℂ) (hs : s ∈ continuationDomain) : 3 * s - 2 ∈ halfPlane 1 := by
    change (7 / 6 : ℝ) < s.re at hs
    change (1 : ℝ) < (3 * s - 2).re
    simp [Complex.sub_re, Complex.mul_re]
    linarith
  constructor
  ·
    intro s hs
    have hlin (b : ℂ) : AnalyticAt ℂ (fun z : ℂ => 3 * z - b) s :=
      (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    exact ((planeFactor_analytic y hy s hs).mul
      ((hZ _ (hMaps₁ s hs)).comp_of_eq (hlin 3) rfl)).div
        (analyticAt_const.mul ((hReg _ (hMaps₂ s hs)).comp_of_eq (hlin 2) rfl))
        (mul_ne_zero (by norm_num) (hNZ _ (hMaps₂ s hs)))
  ·
    have he : (3 : ℂ) * criticalParameter - 3 = 1 := by norm_num [criticalParameter]
    have hP : planeFactor y criticalParameter ≠ 0 := by
      unfold planeFactor
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne')
          (by norm_num [criticalParameter]))
    exact div_ne_zero (mul_ne_zero hP (he ▸ hZ₀))
      (mul_ne_zero (by norm_num) (hNZ _ (hMaps₂ _ criticalParameter_mem)))
private def meanNumerator (ν : Character) (f : Family) (g : KubSpec.Group)
    (y : ℝ) (s : ℂ) : ℂ :=
  (s - criticalParameter) * constantCoefficient ν f g * (y : ℂ) ^ s +
    poleFactor f y s * localSeries ν f g s

/-- The deleted zeta theorem supplies a common analytic factor for the
two auxiliary numerators and gives its nonzero value at the pole. -/
private theorem meanNumerator_spec (hfactor : factorizationStatement)
    (hperiod : ZCuspScaleSpec.periodicStatement) (hexp : ZSeriesSpec.exponentStatement)
    (ν : Character) (f : Family) (g : KubSpec.Group) (y : ℝ) (hy : 0 < y) :
    IsMeanNumerator (average ν f g y) (meanNumerator ν f g y) := by
  have hloc : AnalyticOnNhd ℂ (localSeries ν f g) continuationDomain :=
    localSeries_analytic hperiod hexp ν f g (by norm_num : (1 : ℝ) < 7 / 6)
  have hA := (poleFactor_analytic_nonzero f y hy).1
  have hZeq := (zetaNumerator_spec f).2.2
  constructor
  · intro s hs
    exact (((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul
      (analyticAt_const_cpow (Complex.ofReal_ne_zero.mpr hy.ne') analyticAt_id)).add
        ((hA s hs).mul (hloc s hs))
  · intro s hs
    have hZarg : 1 < (3 * s - 3).re := by
      simp [Complex.sub_re, Complex.mul_re]
      linarith
    have he : 3 * s - 3 - 1 = 3 * (s - criticalParameter) := by
      unfold criticalParameter
      ring
    rw [hfactor ν f g y s hy hs]
    unfold meanNumerator poleFactor
    rw [hZeq _ hZarg, he]
    ring_nf

private theorem character_pow_mod_three {F : Type*} [Field F] (χ : MulChar F ℂ)
    (hχ : orderOf χ = 3) {t : F} (ht : t ≠ 0) (n : ℕ) :
    χ t ^ n = χ t ^ (n % 3) := by
  have hop : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have he : χ t ^ 3 = 1 := by
    rw [← χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), hop, MulChar.one_apply (isUnit_iff_ne_zero.mpr ht)]
  have hn : n = n % 3 + 3 * (n / 3) := (Nat.mod_add_div n 3).symm
  conv_lhs => rw [hn]
  rw [pow_add, pow_mul, he, one_pow, mul_one]

private theorem characterPowerSum {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 3) (n : ℕ) :
    (∑ d : F, if d = 0 then 0 else χ d ^ n) =
      if n % 3 = 0 then (Fintype.card F : ℂ) - 1 else 0 := by
  classical
  have he (d : F) : (if d = 0 then 0 else χ d ^ n) = (χ ^ n) d := by
    by_cases hd : d = 0
    · subst d
      rw [ite_eq_left rfl, MulChar.map_nonunit _ (by simp)]
    · rw [ite_eq_right hd]
      exact (χ.pow_apply_coe n (Units.mk0 d hd)).symm
  simp only [he]
  by_cases hn : n % 3 = 0
  · have hpow : χ ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (hχ ▸ Nat.dvd_of_mod_eq_zero hn)
    rw [ite_eq_left hn, hpow, MulChar.sum_one_eq_card_units, Fintype.card_units]
    have hc : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hc, Nat.cast_one]
  · have hpow : χ ^ n ≠ 1 := fun h => hn
      (Nat.mod_eq_zero_of_dvd (hχ ▸ orderOf_dvd_of_pow_eq_one h))
    rw [ite_eq_right hn, MulChar.sum_eq_zero_of_ne_one hpow]

private theorem reduce_row (π : PrimaryPrime) (u : Integerˣ) (k l : ℕ)
    (d : Integer ⧸ principal π.val) :
    ZSeriesSpec.reduceAt π.val
        (ZCuspScaleSpec.row u k (π.val ^ l) (representative π.val d) 0) =
      if l = 0 then ZSeriesSpec.reduceAt π.val ((u : Integer) * ramifiedInteger ^ k) else 0 := by
  have hzero : ZSeriesSpec.reduceAt π.val π.val = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  change ZSeriesSpec.reduceAt π.val ((u : Integer) * ramifiedInteger ^ k * π.val ^ l) = _
  cases l
  · simp
  · simp [hzero]

private theorem reduced_ramified_unit_ne_zero (π : PrimaryPrime) (u : Integerˣ) (k : ℕ)
    [IsDomain (Integer ⧸ principal π.val)] :
    ZSeriesSpec.reduceAt π.val ((u : Integer) * ramifiedInteger ^ k) ≠ 0 := by
  have hr : ZSeriesSpec.reduceAt π.val ramifiedInteger ≠ 0 := by
    intro h
    have he := congrArg (ZSeriesSpec.reduceAt π.val) Eis.ramified_prime.2.2.1
    rw [map_pow, h, zero_pow (by decide), map_neg] at he
    exact primary_prime_away_from_three π (Ideal.Quotient.eq_zero_iff_mem.mp
      (neg_eq_zero.mp he.symm))
  rw [map_mul, map_pow]
  exact mul_ne_zero (u.isUnit.map (ZSeriesSpec.reduceAt π.val)).ne_zero (pow_ne_zero _ hr)

private theorem reduced_det (π : PrimaryPrime) (g : KubSpec.Group) :
    ZSeriesSpec.reduceAt π.val (g.val 0 0) * ZSeriesSpec.reduceAt π.val (g.val 1 1) -
      ZSeriesSpec.reduceAt π.val (g.val 0 1) * ZSeriesSpec.reduceAt π.val (g.val 1 0) = 1 := by
  rw [← map_mul, ← map_mul, ← map_sub, ← Matrix.det_fin_two, g.property, map_one]

private theorem charValue_cube_one (hexp : ZSeriesSpec.exponentStatement)
    (ν : Character) {c : Integer} (hc : IsPrimary c) :
    characterValue ν c ^ 3 = 1 := by
  rw [characterValue, dite_eq_left hc]
  have he := congrArg (fun r => ((ν r : ℂˣ) : ℂ)) (hexp.1 (ZSeriesSpec.primaryClass c hc))
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using he

/-- Average of the auxiliary insertion over the residue field. The
unramified case includes the zero residue in the sum. -/
private def auxiliaryResidueAverage {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (v : Bool) (τ : ℂ) (a b r e c : F) (l : ℕ) : ℂ :=
  let C := if l = 0 then c else 0
  (∑ d : F, if l ≠ 0 ∧ d = 0 then 0 else
    (if l = 0 then 1 else χ d ^ l) *
      (if v then
        if C * a + d * r = 0 then τ⁻¹ * (χ (C * b + d * e))⁻¹ else 0
       else χ (C * a + d * r))) / (Fintype.card F : ℂ)

private theorem auxiliaryResidueAverage_u {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 3) (τ : ℂ) (a b r e c : F) (l : ℕ) :
    auxiliaryResidueAverage χ false τ a b r e c l =
      if r = 0 then
        if l = 0 then χ c * χ a else 0
      else
        if l % 3 = 2 then (1 - (Fintype.card F : ℂ)⁻¹) * χ r else 0 := by
  classical
  have hP : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  by_cases hr : r = 0
  · subst r
    cases l
    · simp [auxiliaryResidueAverage, map_mul, Finset.sum_const, nsmul_eq_mul, hP,
        mul_div_cancel_left₀]
    · have hz : χ (0 : F) = 0 := χ.map_nonunit (by simp)
      simp [auxiliaryResidueAverage, hz]
  · rw [ite_eq_right hr]
    by_cases hl : l = 0
    · subst l
      simp only [Nat.zero_mod, (by decide : (0 : ℕ) ≠ 2), auxiliaryResidueAverage,
        ne_eq, not_true_eq_false, false_and, ite_false, ite_true, one_mul, Bool.false_eq_true]
      have hperm : Function.Bijective (fun d : F => c * a + d * r) :=
        (Equiv.addLeft (c * a)).bijective.comp ((Units.mk0 r hr).mulRight_bijective)
      rw [hperm.sum_comp χ, MulChar.sum_eq_zero_of_ne_one (show χ ≠ 1 from fun he => by
        rw [he, orderOf_one] at hχ
        norm_num at hχ), zero_div]
    · unfold auxiliaryResidueAverage
      simp only [hl, ite_false, ne_eq, not_false_eq_true, true_and, zero_mul, zero_add,
        Bool.false_eq_true, map_mul]
      have hsum : (∑ d : F, if d = 0 then 0 else χ d ^ l * (χ d * χ r)) =
          (∑ d : F, if d = 0 then 0 else χ d ^ (l + 1)) * χ r := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        split_ifs <;> simp [pow_succ, mul_assoc]
      rw [hsum, characterPowerSum χ hχ]
      have he : (l + 1) % 3 = 0 ↔ l % 3 = 2 := by omega
      simp only [he]
      split_ifs
      · field_simp
      · simp

private theorem auxiliaryResidueAverage_v {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 3) (τ : ℂ) (a b r e c : F)
    (hdet : a * e - b * r = 1) (hc : c ≠ 0) (l : ℕ) :
    auxiliaryResidueAverage χ true τ a b r e c l =
      if r = 0 then
        if l % 3 = 1 then (1 - (Fintype.card F : ℂ)⁻¹) * τ⁻¹ * χ a else 0
      else if l = 0 then (Fintype.card F : ℂ)⁻¹ * (τ * χ c)⁻¹ * χ r else 0 := by
  classical
  have hP : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have χinv (z : F) : χ z⁻¹ = (χ z)⁻¹ := by rw [← MulChar.inv_apply', MulChar.inv_apply_eq_inv']
  have hm : χ (-1 : F) = 1 :=
    MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) (hχ ▸ pow_orderOf_eq_one χ)
  by_cases hr : r = 0
  · subst r
    have hae : a * e = 1 := by simpa using hdet
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hae
    have hχae : χ a * χ e = 1 := by rw [← map_mul, hae, map_one]
    have hie : (χ e)⁻¹ = χ a := by
      apply (eq_inv_of_mul_eq_one_left hχae).symm
    by_cases hl : l = 0
    · subst l
      simp [auxiliaryResidueAverage, mul_ne_zero hc ha]
    · unfold auxiliaryResidueAverage
      simp only [hl, ite_false, ne_eq, not_false_eq_true, true_and, zero_mul, zero_add, mul_zero,
        ite_true, map_mul, mul_inv_rev, hie]
      have hd (d : F) (hd : d ≠ 0) : χ d ^ l * (τ⁻¹ * (χ a * (χ d)⁻¹)) =
          χ d ^ (l + 2) * (τ⁻¹ * χ a) := by
        have h3 : χ d ^ 3 = 1 := by simpa using character_pow_mod_three χ hχ hd 3
        have hh : (χ d)⁻¹ = χ d ^ 2 := by
          apply (eq_inv_of_mul_eq_one_left ?_).symm
          rw [← pow_succ, h3]
        rw [hh, pow_add]
        ring
      have hsum : (∑ d : F, if d = 0 then 0 else χ d ^ l * (τ⁻¹ * (χ a * (χ d)⁻¹))) =
          (∑ d : F, if d = 0 then 0 else χ d ^ (l + 2)) * (τ⁻¹ * χ a) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hz : d = 0 <;> simp [hz, hd]
      rw [hsum, characterPowerSum χ hχ]
      have he : (l + 2) % 3 = 0 ↔ l % 3 = 1 := by omega
      simp only [he]
      split_ifs
      · field_simp
      · simp
  · rw [ite_eq_right hr]
    by_cases hl : l = 0
    · subst l
      let d₀ : F := -(c * a) / r
      have hd (d : F) : c * a + d * r = 0 ↔ d = d₀ := by
        rw [eq_div_iff hr, add_comm (c * a), eq_neg_iff_add_eq_zero]
      have hd₀ : c * b + d₀ * e = -c / r := by
        dsimp only [d₀]
        field_simp
        linear_combination -hdet
      simp only [auxiliaryResidueAverage, ite_true, not_true_eq_false, false_and, ite_false,
        one_mul, hd, ne_eq]
      rw [Finset.sum_eq_single d₀]
      · rw [ite_eq_left rfl, hd₀, show -c / r = (-1) * c * r⁻¹ by simp [div_eq_mul_inv],
          map_mul, map_mul, hm,
          one_mul, χinv, mul_inv_rev, inv_inv, mul_inv_rev, div_eq_mul_inv]
        ring
      · intro d _ hd'
        simp [hd']
      · simp
    · rw [ite_eq_right hl]
      have hterm (d : F) (hd : d ≠ 0) : d * r ≠ 0 := mul_ne_zero hd hr
      unfold auxiliaryResidueAverage
      simp only [hl, ite_false, ne_eq, not_false_eq_true, true_and, zero_mul, zero_add,
        ite_true]
      have hsum : (∑ d : F,
          if d = 0 then 0 else χ d ^ l * (if d * r = 0 then τ⁻¹ * (χ (d * e))⁻¹ else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro d _
        by_cases hd : d = 0 <;> simp [hd, hterm]
      rw [hsum, zero_div]

private theorem primeCoefficient_eq_residueAverage (π : PrimaryPrime)
    [(principal π.val).IsMaximal] [Fintype (Integer ⧸ principal π.val)]
    (χ : MulChar (Integer ⧸ principal π.val) ℂ)
    (hχ : ∀ t : Integer, cubicSymbol (primeIdeal π) t = χ (ZSeriesSpec.reduceAt π.val t))
    (ν : Character) (g : KubSpec.Group) (u : Integerˣ) (k l : ℕ) (v : Bool) :
    letI := Ideal.Quotient.field (principal π.val)
    let red := ZSeriesSpec.reduceAt π.val
    let A := g⁻¹
    primeCoefficient ν π (if v then .v π else .u π) g u k l =
      (primeNorm π : ℂ) ^ l * auxiliaryResidueAverage χ v (characterValue ν π.val)
        (red (A.val 0 0)) (red (A.val 0 1)) (red (A.val 1 0)) (red (A.val 1 1))
        (red ((u : Integer) * ramifiedInteger ^ k)) l := by
  dsimp only
  unfold primeCoefficient residueMean auxiliaryResidueAverage
  rw [tsum_fintype, Nat.card_eq_fintype_card]
  congr 2
  apply Finset.sum_congr rfl
  intro d _
  let D := representative π.val d
  let w := KubSpec.rowMul (ZCuspScaleSpec.row u k (π.val ^ l) D) g⁻¹
  have hm (j : Fin 2) : ZSeriesSpec.reduceAt π.val (w j) =
      (if l = 0 then ZSeriesSpec.reduceAt π.val ((u : Integer) * ramifiedInteger ^ k) else 0) *
        ZSeriesSpec.reduceAt π.val ((g⁻¹).val 0 j) +
        d * ZSeriesSpec.reduceAt π.val ((g⁻¹).val 1 j) := by
    dsimp only [w]
    rw [reduce_rowMul, reduce_row]
    change _ + ZSeriesSpec.reduceAt π.val D * _ = _
    rw [residue_reduce_representative]
  have hExtra :
      extra ν (if v then .v π else .u π) w =
        if v then
          if ZSeriesSpec.reduceAt π.val (w 0) = 0 then
            (characterValue ν π.val)⁻¹ * (χ (ZSeriesSpec.reduceAt π.val (w 1)))⁻¹ else 0
        else χ (ZSeriesSpec.reduceAt π.val (w 0)) := by
    cases v
    · exact hχ (w 0)
    · simp [extra, reduce_dvd_iff, hχ]
  change (if l = 0 then extra ν (if v then .v π else .u π) w
    else if d = 0 then 0 else cubicSymbol (primeIdeal π) D ^ l *
      extra ν (if v then .v π else .u π) w) = _
  rw [hExtra, hχ D, residue_reduce_representative, hm 0, hm 1]
  by_cases hl : l = 0 <;> by_cases hd : d = 0 <;> simp [hl, hd]

private theorem tsum_geometric_mod_three (x A : ℂ) (hx : ‖x‖ < 1)
    (j : ℕ) (hj : j < 3) :
    (∑' n : ℕ, if n % 3 = j then x ^ n * A else 0) = x ^ j * A / (1 - x ^ 3) := by
  let Q := {n : ℕ // n % 3 = j}
  let E : ℕ ≃ Q := {
    toFun n := ⟨n * 3 + j, by omega⟩
    invFun n := n.val / 3
    left_inv n := by dsimp; omega
    right_inv n := by
      apply Subtype.ext
      have h := n.property
      dsimp
      omega }
  have hNorm : ‖x ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  calc
    _ = ∑' n : Q, x ^ n.val * A := by
      change _ = ∑' n : {n : ℕ | n % 3 = j}, x ^ n.val * A
      rw [tsum_subtype {n : ℕ | n % 3 = j} (fun n => x ^ n * A)]
      apply tsum_congr
      intro n
      simp [Set.indicator]
    _ = ∑' n : ℕ, (x ^ 3) ^ n * (x ^ j * A) := by
      rw [← E.tsum_eq]
      apply tsum_congr
      intro n
      change x ^ (n * 3 + j) * A = _
      rw [pow_add, Nat.mul_comm n 3, pow_mul, mul_assoc]
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hNorm, div_eq_mul_inv, mul_comm]

private theorem pow_mod_three {B : ℂ} (hB : B ^ 3 = 1) (l : ℕ) :
    B ^ l = B ^ (l % 3) := by
  conv_lhs => rw [← Nat.mod_add_div l 3]
  rw [pow_add, pow_mul, hB, one_pow, mul_one]

private theorem critical_geometric_base (q : ℝ) (hq : 1 < q) :
    let x : ℂ := (q : ℂ) ^ (1 - criticalParameter)
    let t : ℂ := ((q ^ (1 / 3 : ℝ) : ℝ) : ℂ)
    ‖x‖ < 1 ∧ x ^ 3 = (q : ℂ)⁻¹ ∧ t * x = 1 := by
  let x : ℂ := (q : ℂ) ^ (1 - criticalParameter)
  let t : ℂ := ((q ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  have hq₀ := zero_lt_one.trans hq
  have he : 1 - criticalParameter = ((-(1 / 3) : ℝ) : ℂ) := by
    push_cast
    norm_num [criticalParameter]
  change ‖x‖ < 1 ∧ x ^ 3 = (q : ℂ)⁻¹ ∧ t * x = 1
  refine ⟨?_, ?_, ?_⟩
  · change ‖(q : ℂ) ^ (1 - criticalParameter)‖ < 1
    rw [he, Complex.norm_cpow_eq_rpow_re_of_pos hq₀, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  · change ((q : ℂ) ^ (1 - criticalParameter)) ^ (3 : ℕ) = _
    rw [← Complex.cpow_mul_ofNat, show (1 - criticalParameter) * 3 = -1 by
      norm_num [criticalParameter], Complex.cpow_neg_one]
  · change ((q ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (q : ℂ) ^ (1 - criticalParameter) = _
    rw [Complex.ofReal_cpow hq₀.le, ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr hq₀.ne'), show ((1 / 3 : ℝ) : ℂ) + (1 - criticalParameter) = 0 by
        push_cast; norm_num [criticalParameter], Complex.cpow_zero]

theorem local_residue_comparison_conditional (hexp : ZSeriesSpec.exponentStatement) :
    residueComparisonStatement := by
  intro ν π g u k
  let F := Integer ⧸ principal π.val
  have hp : (principal π.val).IsPrime := (auxiliaryPrimeIdeal π).property
  let : (principal π.val).IsMaximal := (Residue.prime_residue (primeIdeal π) hp).1
  let : Field F := Ideal.Quotient.field (principal π.val)
  let : Finite F := Symbols.finite_residue (primeIdeal π)
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨χ, hχ, hχeq⟩ := prime_character π
  let red := ZSeriesSpec.reduceAt π.val
  let M := g⁻¹
  let a : F := red (M.val 0 0)
  let b : F := red (M.val 0 1)
  let r : F := red (M.val 1 0)
  let e : F := red (M.val 1 1)
  let c : F := red ((u : Integer) * ramifiedInteger ^ k)
  let q := primeNorm π
  let τ := characterValue ν π.val
  let B := τ * χ c
  let x : ℂ := (q : ℂ) ^ (1 - criticalParameter)
  let T : ℂ := ((q ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  have hdet : a * e - b * r = 1 := reduced_det π M
  have hc : c ≠ 0 := reduced_ramified_unit_ne_zero π u k
  have hA : χ c ^ 3 = 1 := by simpa using character_pow_mod_three χ hχ hc 3
  have hB : B ^ 3 = 1 := by
    dsimp only [B]
    rw [mul_pow, charValue_cube_one hexp ν π.property.1, hA, one_mul]
  have hBI : B⁻¹ = B ^ 2 := by
    apply (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, hB]
  have hq : 1 < q := primeNorm_gt_one π
  have hqcard : (Fintype.card (Integer ⧸ principal π.val) : ℂ) = (q : ℂ) := by
    change (Fintype.card F : ℂ) = ((Nat.card F : ℝ) : ℂ)
    simp [Nat.card_eq_fintype_card]
  obtain ⟨hx, hxCube, hTx⟩ := critical_geometric_base q hq
  have hx3 : x ^ 3 = (q : ℂ)⁻¹ := hxCube
  have hTx' : T * x = 1 := hTx
  have hd : 1 - x ^ 3 ≠ 0 := by
    intro h
    have he : x ^ 3 = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖x ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
    rw [he, norm_one] at hnorm
    exact (lt_irrefl _ hnorm)
  have eqSeries (v : Bool) :
      primeSeries ν (if v then .v π else .u π) g u k criticalParameter =
        ∑' l, x ^ l * (B ^ l * auxiliaryResidueAverage χ v τ a b r e c l) := by
    have hcoeff (l : ℕ) :
        primeCoefficient ν π (if v then .v π else .u π) g u k l =
          (q : ℂ) ^ l * auxiliaryResidueAverage χ v τ a b r e c l :=
      primeCoefficient_eq_residueAverage π χ hχeq ν g u k l v
    have hBdef : primeMultiplier ν π u k = B := by simp [primeMultiplier, B, τ, c, red, hχeq]
    have hsum :
        primeSeries ν (if v then .v π else .u π) g u k criticalParameter =
          ∑' l : ℕ, (q : ℂ) ^ (-criticalParameter * l) *
            primeMultiplier ν π u k ^ l *
              primeCoefficient ν π (if v then .v π else .u π) g u k l := by
      cases v <;> rfl
    rw [hsum]
    apply tsum_congr
    intro l
    rw [hcoeff l, hBdef]
    change _ = (((q : ℂ) ^ (1 - criticalParameter)) ^ l) * _
    rw [← normalize_factor q (zero_lt_one.trans hq)]
    ring
  have hU := eqSeries false
  have hV := eqSeries true
  change primeSeries ν (.u π) g u k criticalParameter =
    T * primeSeries ν (.v π) g u k criticalParameter
  change primeSeries ν (.u π) g u k criticalParameter = _ at hU
  change primeSeries ν (.v π) g u k criticalParameter = _ at hV
  rw [hU, hV]
  simp only [auxiliaryResidueAverage_u χ hχ, auxiliaryResidueAverage_v χ hχ _ _ _ _ _ _ hdet hc,
    hqcard]
  by_cases hr : r = 0
  · simp only [hr, ite_true]
    have hfirst :
        (∑' n : ℕ, x ^ n * (B ^ n * (if n = 0 then χ c * χ a else 0))) = χ c * χ a := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [hn]
    have hsecond :
        (∑' n : ℕ, x ^ n * (B ^ n *
          (if n % 3 = 1 then (1 - (q : ℂ)⁻¹) * τ⁻¹ * χ a else 0))) =
          x ^ 1 * (B * ((1 - (q : ℂ)⁻¹) * τ⁻¹ * χ a)) / (1 - x ^ 3) := by
      rw [← tsum_geometric_mod_three x _ hx 1 (by decide)]
      apply tsum_congr
      intro n
      by_cases hn : n % 3 = 1
      · rw [pow_mod_three hB n, ite_eq_left hn, ite_eq_left hn, hn, pow_one]
      · simp [hn]
    rw [hfirst, hsecond, pow_one, ← hx3]
    have hτ : τ ≠ 0 := by
      intro hz
      have hh := charValue_cube_one hexp ν π.property.1
      change τ ^ 3 = 1 at hh
      rw [hz] at hh
      norm_num at hh
    calc
      χ c * χ a = (T * x) * (χ c * χ a) := by rw [hTx', one_mul]
      _ = _ := by dsimp only [B]; field_simp
  · simp only [hr, ite_false]
    have hfirst :
        (∑' n : ℕ, x ^ n * (B ^ n *
          (if n % 3 = 2 then (1 - (q : ℂ)⁻¹) * χ r else 0))) =
          x ^ 2 * (B ^ 2 * ((1 - (q : ℂ)⁻¹) * χ r)) / (1 - x ^ 3) := by
      rw [← tsum_geometric_mod_three x _ hx 2 (by decide)]
      apply tsum_congr
      intro n
      by_cases hn : n % 3 = 2
      · rw [pow_mod_three hB n, ite_eq_left hn, ite_eq_left hn, hn]
      · simp [hn]
    have hsecond :
        (∑' n : ℕ, x ^ n * (B ^ n *
          (if n = 0 then (q : ℂ)⁻¹ * B⁻¹ * χ r else 0))) =
          (q : ℂ)⁻¹ * B⁻¹ * χ r := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [hn]
    change _ = T * ∑' n : ℕ, x ^ n * (B ^ n *
      (if n = 0 then (q : ℂ)⁻¹ * B⁻¹ * χ r else 0))
    rw [hfirst, hsecond, ← hx3, hBI]
    calc
      _ = x ^ 2 * B ^ 2 * χ r := by field_simp
      _ = (T * x) * (x ^ 2 * B ^ 2 * χ r) := by rw [hTx', one_mul]
      _ = _ := by ring

private theorem localSeries_comparison_of_primeSeries (hprime : residueComparisonStatement)
    (ν : Character) (π : PrimaryPrime) (g : KubSpec.Group) :
    localSeries ν (.u π) g criticalParameter =
      ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        localSeries ν (.v π) g criticalParameter := by
  unfold localSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro uk
  rw [hprime ν π g uk.1 uk.2]
  ring

private theorem continuation_of_factorization (hfactor : factorizationStatement)
    (hperiod : ZCuspScaleSpec.periodicStatement) (hexp : ZSeriesSpec.exponentStatement) :
    continuationStatement := by
  intro ν f g y hy
  exact ⟨_, meanNumerator_spec hfactor hperiod hexp ν f g y hy⟩

private theorem nonzero_residue_of_factorization (hfactor : factorizationStatement)
    (hperiod : ZCuspScaleSpec.periodicStatement) (hexp : ZSeriesSpec.exponentStatement) :
    nonzeroResidueStatement := by
  intro ν y hy
  refine ⟨_, meanNumerator_spec hfactor hperiod hexp ν .base 1 y hy, ?_⟩
  simpa [meanNumerator, localSeries_base_infinity] using (poleFactor_analytic_nonzero .base y hy).2

private theorem poleFactor_u_eq_v (π : PrimaryPrime) (y : ℝ) (s : ℂ) :
    poleFactor (.u π) y s = poleFactor (.v π) y s := rfl

private theorem regular_combination_of_factorization (hfactor : factorizationStatement)
    (hperiod : ZCuspScaleSpec.periodicStatement) (hexp : ZSeriesSpec.exponentStatement)
    (hprime : residueComparisonStatement) : regularCombinationStatement := by
  intro ν π g y hy
  let t : ℂ := ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  let N (s : ℂ) := meanNumerator ν (.u π) g y s - t * meanNumerator ν (.v π) g y s
  have hU := meanNumerator_spec hfactor hperiod hexp ν (.u π) g y hy
  have hV := meanNumerator_spec hfactor hperiod hexp ν (.v π) g y hy
  have hN : AnalyticOnNhd ℂ N continuationDomain :=
    hU.1.sub (analyticOnNhd_const.mul hV.1)
  have hz : N criticalParameter = 0 := by
    simp only [N, meanNumerator, sub_self, zero_mul, zero_add, poleFactor_u_eq_v]
    rw [localSeries_comparison_of_primeSeries hprime ν π g]
    change _ * (t * _) - t * (_ * _) = 0
    ring
  obtain ⟨F, hF, heq⟩ := analytic_divisor_removal hN hz
  refine ⟨F, hF, fun s hs => ?_⟩
  have hne := criticalParameter_ne_of_re hs
  rw [heq s hne, div_eq_iff (sub_ne_zero.mpr hne)]
  dsimp [N]
  rw [hU.2 s hs, hV.2 s hs]
  ring

theorem unfolding : unfoldingStatement :=
  unfolding_conditional ZSeries.normal_convergence ZSeries.base_normal_subgroup
    ZSeries.common_normal_subgroup

theorem local_residue_comparison : residueComparisonStatement :=
  local_residue_comparison_conditional ZSeries.primary_residue_exponent

theorem local_coefficients : localCoefficientStatement :=
  CuspLocalFactors.local_coefficients

theorem cube_euler_product : eulerStatement :=
  CuspCubeSeries.cube_euler_product

theorem factorization : factorizationStatement := by
  intro ν f g y s hy hs
  obtain ⟨hsum, hmean⟩ := unfolding_with_summability ZSeries.normal_convergence
    ZSeries.base_normal_subgroup ZSeries.common_normal_subgroup ν f g y s hy hs
  rw [hmean, CuspRowFactorization.row_factorization ν f g s hs hsum,
    cube_euler_product f s (by linarith), mul_assoc]

theorem continuation : continuationStatement :=
  continuation_of_factorization factorization ZCuspScale.factor_periodic
    ZSeries.primary_residue_exponent

theorem nonzero_residue_at_infinity : nonzeroResidueStatement :=
  nonzero_residue_of_factorization factorization ZCuspScale.factor_periodic
    ZSeries.primary_residue_exponent

theorem regular_combination : regularCombinationStatement :=
  regular_combination_of_factorization factorization ZCuspScale.factor_periodic
    ZSeries.primary_residue_exponent local_residue_comparison

end
end LocalUniformity.Eisenstein.Cusp
