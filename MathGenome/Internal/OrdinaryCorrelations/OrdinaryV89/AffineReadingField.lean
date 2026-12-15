import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReadingField
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineOrbit
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

set_option linter.style.haveILetI false
set_option maxHeartbeats 700000

namespace OrdinaryV89.AffineReadingField

open AffineRecords AffineModelSpec AffineFieldsSpec AffineStrataSpec AffineOrbitSpec
open AffineReadingFieldSpec

noncomputable section

variable {k : ℕ} {v : Factors k} (A : Model v)

private theorem measurable_residue_inverse (d : ℕ+) :
    Measurable (Function.invFun (ApDivisionSpec.multiply d.val)) := by
  letI : NeZero d.val := ⟨d.property.ne'⟩
  let f := ApDivisionSpec.multiply d.val
  obtain ⟨hc, hi, _, _⟩ := ApDivision.image d.val
  have hEmb : MeasurableEmbedding f := (hc.isClosedEmbedding hi).measurableEmbedding
  suffices Function.invFun f = hEmb.invFun by rw [this]; exact hEmb.measurable_invFun
  funext z
  by_cases hz : z ∈ range f
  · obtain ⟨x, rfl⟩ := hz
    rw [Function.leftInverse_invFun hi x, hEmb.leftInverse_invFun x]
  · rw [Function.invFun_neg hz]
    simp [MeasurableEmbedding.invFun, hz]

private theorem measurable_orbitCoordinates (a d : ℕ+) :
    Measurable (orbitCoordinates (v := v) a d) := by
  refine (measurable_const.mul (measurable_const.mul measurable_fst)).prodMk ?_
  exact (measurable_const.mul ((measurable_residue_inverse d).comp
    (measurable_fst.comp measurable_snd))).prodMk
    (measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_const.mul
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

theorem orbitCoordinates_on_stratum : orbitCoordinatesStatement := by
  intro k v A J a d
  refine ⟨measurable_orbitCoordinates a d, ?_⟩
  filter_upwards [(AffineStrata.orbitBaseProperties A J).2.2] with y hy hd
  have hdy : A.prefixModel.D d (orbitBase A J y) = y := hd.2 ▸ hy.2.1
  let x := orbitBase A J y
  have ht (c : ℕ+) : A.prefixModel.u (A.prefixModel.D c x) =
      (c.val : ℝ) * A.prefixModel.u x := A.prefixModel.dilate_u c x
  have hz (c : ℕ+) : A.prefixModel.z (A.prefixModel.D c x) =
      (c.val : ProfiniteInt) * A.prefixModel.z x := A.prefixModel.dilate_z c x
  have hp (c : ℕ+) (j : Fin k) : (A.prefixModel.D c x).val.2.2.1 j =
      (phase v j c)⁻¹ * x.val.2.2.1 j := by rw [A.dilate_eq]; rfl
  letI : NeZero d.val := ⟨d.property.ne'⟩
  have hzinv := Function.leftInverse_invFun (ApDivision.image d.val).2.1 (A.prefixModel.z x)
  conv_rhs => rw [← show A.prefixModel.D d x = y from hdy]
  change testCoordinates A (A.prefixModel.D a x) =
    orbitCoordinates a d (testCoordinates A (A.prefixModel.D d x))
  apply Prod.ext
  · change A.prefixModel.u (A.prefixModel.D a x) =
      (a.val : ℝ) * ((d.val : ℝ)⁻¹ * A.prefixModel.u (A.prefixModel.D d x))
    rw [ht a, ht d, inv_mul_cancel_left₀ (by positivity : (d.val : ℝ) ≠ 0)]
  · apply Prod.ext
    · change A.prefixModel.z (A.prefixModel.D a x) =
        (a.val : ProfiniteInt) * Function.invFun (ApDivisionSpec.multiply d.val)
          (A.prefixModel.z (A.prefixModel.D d x))
      rw [hz a, hz d]
      exact congrArg ((a.val : ProfiniteInt) * ·) hzinv.symm
    · funext j
      change (A.prefixModel.D a x).val.2.2.1 j =
        (phase v j a)⁻¹ * (phase v j d * (A.prefixModel.D d x).val.2.2.1 j)
      rw [hp a, hp d, mul_inv_cancel_left]

private theorem dilation_shiftAt (d : ℕ+) (h : ℤ) (x : PositiveRecord k) :
    A.prefixModel.D d (shiftAt A h x) =
      shiftAt A ((d.val : ℤ) * h) (A.prefixModel.D d x) := by
  let S := A.prefixModel.S.toEquiv
  let D := A.prefixModel.D d
  have hs : Function.Semiconj D S (S ^ d.val : Equiv.Perm _) := by
    rw [Equiv.Perm.coe_pow]
    exact Function.semiconj_iff_comp_eq.mpr (A.prefixModel.dilate_shift d)
  have hi : Function.Semiconj D S.symm (S ^ d.val : Equiv.Perm _).symm := by
    intro y
    apply (S ^ d.val : Equiv.Perm _).injective
    rw [Equiv.apply_symm_apply, ← hs.eq, Equiv.apply_symm_apply]
  unfold shiftAt
  change D ((S ^ h : Equiv.Perm _) x) =
    (S ^ ((d.val : ℤ) * h) : Equiv.Perm _) (D x)
  rw [zpow_mul, zpow_natCast]
  cases h with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]
    exact hs.iterate_right n x
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact hi.iterate_right (n + 1) x

open private base_nonsingular base_ac_reference from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineOrbit

private theorem orbitBase_nonsingular (J : Finset Nat.Primes) :
    QuasiMeasurePreserving (orbitBase A J) (reference A) (reference A) :=
  ⟨(base_nonsingular A J).measurable,
    (base_nonsingular A J).absolutelyContinuous.trans (base_ac_reference A J)⟩

private theorem orbitRead_nonsingular (J : Finset Nat.Primes) (a : ℕ+) (h : ℤ) :
    QuasiMeasurePreserving (fun y => shiftAt A h (A.prefixModel.D a (orbitBase A J y)))
      (reference A) (reference A) :=
  (AffineReference.shift_nonsingular A h).quasiMeasurePreserving.comp
    ((AffineReference.dilation_nonsingular A a).comp (orbitBase_nonsingular A J))

theorem orbitReading_on_stratum : orbitReadingStatement := by
  intro k v A J a d h W _ hW
  have hi := ((AffineReference.measurable_dilationInvariantUnder A univ W).mp hW).2 d
    (mem_univ d)
  have hi' := (orbitRead_nonsingular A J a h).ae_eq_comp hi
  filter_upwards [hi', (AffineStrata.orbitBaseProperties A J).2.2] with y hy hd hystr
  have hdy : A.prefixModel.D d (orbitBase A J y) = y := hystr.2 ▸ hd.2.1
  have hcomm : A.prefixModel.D d ∘ A.prefixModel.D a =
      A.prefixModel.D a ∘ A.prefixModel.D d := by
    rw [A.prefixModel.dilate_mul, A.prefixModel.dilate_mul, mul_comm d a]
  change W (A.prefixModel.D d (shiftAt A h (A.prefixModel.D a (orbitBase A J y)))) =
    W (shiftAt A h (A.prefixModel.D a (orbitBase A J y))) at hy
  have hcomm' : A.prefixModel.D d (A.prefixModel.D a (orbitBase A J y)) =
      A.prefixModel.D a y := by
    simpa only [Function.comp_apply, hdy] using congrFun hcomm (orbitBase A J y)
  rw [dilation_shiftAt, hcomm'] at hy
  exact hy.symm

private theorem coordinates_measurable : Measurable (testCoordinates A) :=
  A.prefixModel.measurable_u.prodMk (A.prefixModel.measurable_z.prodMk
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))))

private theorem coordinates_readable :
    Measurable[completedReadingField A] (testCoordinates A) :=
  Measurable.of_comap_le (le_sup_left.trans le_sup_left)

private theorem finiteReading_readable {G : PositiveRecord k → ℂ} (hG : IsFiniteReading A G) :
    Measurable[completedReadingField A] G :=
  Measurable.of_comap_le ((le_iSup (fun g : {G // IsFiniteReading A G} =>
    MeasurableSpace.comap g.val inferInstance) ⟨G, hG⟩).trans
      (le_sup_right.trans le_sup_left))

private theorem null_readable {s : Set (PositiveRecord k)} (hs : reference A s = 0) :
    MeasurableSet[completedReadingField A] s :=
  (show MeasurableSpace.generateFrom {s | reference A s = 0} ≤ completedReadingField A
    from le_sup_right) _ (MeasurableSpace.measurableSet_generateFrom hs)

private theorem readable_congr {f g : PositiveRecord k → ℂ}
    (hf : Measurable[completedReadingField A] f) (he : f =ᵐ[reference A] g) :
    Measurable[completedReadingField A] g := by
  classical
  have hn : MeasurableSet[completedReadingField A] {y | f y ≠ g y} :=
    null_readable A (ae_iff.mp he)
  intro s hs
  have heq : g ⁻¹' s =
      (f ⁻¹' s \ {y | f y ≠ g y}) ∪ (g ⁻¹' s ∩ {y | f y ≠ g y}) := by
    ext y
    by_cases hy : f y = g y <;> simp [hy]
  rw [heq]
  exact ((hf hs).diff hn).union
    (null_readable A (measure_mono_null inter_subset_right (ae_iff.mp he)))

private theorem invariantReading_readable (a : ℕ+) (b : ℤ) (hb : b ≠ 0)
    (W : PositiveRecord k → ℂ) (hW : Measurable[dilationInvariant A] W) :
    Measurable[completedReadingField A] (fun y => W (shiftAt A b (A.prefixModel.D a y))) := by
  -- Simple approximants taken in the invariant field preserve invariance.
  obtain ⟨q, hq⟩ := hW.stronglyMeasurable
  have hf (n : ℕ) : IsFiniteReading A (fun y => q n (shiftAt A b (A.prefixModel.D a y))) := by
    letI : MeasurableSpace (PositiveRecord k) := dilationInvariant A
    exact ⟨a, b, q n, hb, (q n).measurable, (q n).finite_range, rfl⟩
  refine @measurable_of_tendsto_metrizable _ _ (completedReadingField A) _ _ _ _
    (fun n y => q n (shiftAt A b (A.prefixModel.D a y))) _ ?_ ?_
  · intro n
    exact finiteReading_readable A (hf n)
  · exact tendsto_pi_nhds.mpr fun y => hq _

private theorem stratum_readable (J : Finset Nat.Primes) (d : ℕ+) :
    MeasurableSet[completedReadingField A] (stratum A J d) := by
  classical
  let y₀ : PositiveRecord k :=
    ⟨(⟨1 / 2, by constructor <;> norm_num⟩, 0, 1, fun _ _ _ => ⟨0, by simp [K]⟩), by
      change (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1
      constructor <;> norm_num⟩
  let R (z : ProfiniteInt) : PositiveRecord k :=
    ⟨(y₀.val.1, z, y₀.val.2.2), y₀.property⟩
  have hR : Measurable R :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)).subtype_mk
  have hz : Measurable[completedReadingField A] A.prefixModel.z :=
    (measurable_fst.comp measurable_snd).comp (coordinates_readable A)
  convert (hR.comp hz) ((AffineStrata.partition A J).1 d) using 1
  ext y
  have he : A.prefixModel.z (R (A.prefixModel.z y)) = A.prefixModel.z y :=
    A.residue_eq _
  simp only [stratum, finitePart, smoothPart, mem_preimage, mem_inter_iff, mem_ofPred_eq, Function.comp_apply, he]

private theorem orbitAverage_readable (J : Finset Nat.Primes)
    (F : PositiveRecord k → ℂ) (hF : IsTest A F) :
    Measurable[completedReadingField A] (orbitAverage A J F) := by
  classical
  obtain ⟨r, h, W, φ, hh, hW, hφ, _, hEq⟩ := hF
  let F₀ (a d : ℕ+) (y : PositiveRecord k) :=
    φ (orbitCoordinates (v := v) a d (testCoordinates A y)) *
      ∏ i, W i (shiftAt A ((d.val : ℤ) * h i) (A.prefixModel.D a y))
  have mF₀ (a d : ℕ+) : Measurable[completedReadingField A] (F₀ a d) :=
    (hφ.comp ((measurable_orbitCoordinates a d).comp (coordinates_readable A))).mul
      (Finset.univ.measurable_prod fun i _ =>
        invariantReading_readable A a _ (mul_ne_zero (by exact_mod_cast d.property.ne') (hh i))
          (W i) (hW i).1)
  have eF₀ (a d : ℕ+) : ∀ᵐ y ∂reference A, y ∈ stratum A J d →
      F (A.prefixModel.D a (orbitBase A J y)) = F₀ a d y := by
    have hW' := ae_all_iff.mpr (fun i => orbitReading_on_stratum A J a d (h i) (W i)
      (hh i) (hW i).1)
    have he := ((AffineReference.dilation_nonsingular A a).comp
      (orbitBase_nonsingular A J)).ae_eq_comp hEq
    filter_upwards [he, (orbitCoordinates_on_stratum A J a d).2, hW'] with y hy hc hr hd
    change F (A.prefixModel.D a (orbitBase A J y)) =
      φ (testCoordinates A (A.prefixModel.D a (orbitBase A J y))) *
        ∏ i, W i (shiftAt A (h i) (A.prefixModel.D a (orbitBase A J y))) at hy
    rw [hy, hc hd]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hr i hd
  let w (a d : ℕ+) (y : PositiveRecord k) :=
    ENNReal.ofReal (Real.exp (-(orbitCoordinates (v := v) a d (testCoordinates A y)).1))
  have mw (a d : ℕ+) : Measurable[completedReadingField A] (w a d) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_fst.comp ((measurable_orbitCoordinates a d).comp (coordinates_readable A))).neg)
  have ew (a d : ℕ+) : ∀ᵐ y ∂reference A, y ∈ stratum A J d →
      weight A a (orbitBase A J y) = w a d y := by
    filter_upwards [(orbitCoordinates_on_stratum A J a d).2] with y hy hd
    have he := congrArg Prod.fst (hy hd)
    change A.prefixModel.u (A.prefixModel.D a (orbitBase A J y)) = _ at he
    rw [A.prefixModel.dilate_u] at he
    simp [w, weight, ← he, neg_mul]
  let G (d : ℕ+) (y : PositiveRecord k) : ℂ :=
    ((∑' a : smoothScales J, w a.val d y).toReal)⁻¹ •
      ∑' a : smoothScales J, (w a.val d y).toReal • F₀ a.val d y
  have mG (d : ℕ+) : Measurable[completedReadingField A] (G d) := by
    letI : MeasurableSpace (PositiveRecord k) := completedReadingField A
    have md : Measurable (fun y => ∑' a : smoothScales J, w a.val d y) :=
      Measurable.tsum (fun a : smoothScales J => mw a.val d)
    have mn : Measurable (fun y => ∑' a : smoothScales J,
        (w a.val d y).toReal • F₀ a.val d y) :=
      Measurable.tsum (fun a : smoothScales J =>
        (ENNReal.measurable_toReal.comp (mw a.val d)).smul (mF₀ a.val d))
    exact (ENNReal.measurable_toReal.comp md).inv.smul mn
  have eG (d : ℕ+) : ∀ᵐ y ∂reference A, y ∈ stratum A J d →
      orbitAverage A J F y = G d y := by
    filter_upwards [ae_all_iff.mpr (fun a : smoothScales J => eF₀ a.val d),
      ae_all_iff.mpr (fun a : smoothScales J => ew a.val d)] with y hf hw hd
    simp only [orbitAverage, G, fun a : smoothScales J => hw a hd,
      fun a : smoothScales J => hf a hd]
  -- At a point of finite valuation, exactly one stratum contributes.
  let H (y : PositiveRecord k) :=
    ∑' d : smoothScales J, (stratum A J d.val).indicator (G d.val) y
  have mH : Measurable[completedReadingField A] H := by
    letI : MeasurableSpace (PositiveRecord k) := completedReadingField A
    exact Measurable.tsum fun d => (mG d.val).indicator (stratum_readable A J d.val)
  apply readable_congr A mH
  filter_upwards [ae_all_iff.mpr (fun d : smoothScales J => eG d.val),
    (AffineStrata.finiteAE A J).2] with y hy hyfinite
  obtain ⟨d, hd⟩ := mem_iUnion.mp ((AffineStrata.partition A J).2.2 ▸ hyfinite)
  change (∑' d' : smoothScales J, (stratum A J d'.val).indicator (G d'.val) y) = _
  rw [tsum_eq_single d, indicator_of_mem hd, ← hy d hd]
  intro d' hd'
  apply indicator_of_notMem
  exact fun hy' => hd' (Subtype.ext (hy'.2.symm.trans hd.2))

private theorem test_bounded (F : PositiveRecord k → ℂ) (hF : IsTest A F) :
    AEMeasurable F (reference A) ∧ ∃ C : ℝ, ∀ᵐ y ∂reference A, ‖F y‖ ≤ C := by
  obtain ⟨r, h, W, φ, _, hW, hφ, ⟨C, hC⟩, he⟩ := hF
  choose Cw hCw using fun i => (hW i).2
  have hshift (i : Fin r) := (AffineReference.shift_nonsingular A (h i)).quasiMeasurePreserving
  refine ⟨?_, max 0 C * ∏ i, max 0 (Cw i), ?_⟩
  · apply AEMeasurable.congr _ he.symm
    refine (hφ.comp (coordinates_measurable A)).aemeasurable.mul
      (Finset.univ.aemeasurable_fun_prod fun i _ => ?_)
    have hm : NullMeasurable (W i) (reference A) :=
      (hW i).1.mono (AffineFields.dilationInvariantUnder_le_completedSpace A univ) le_rfl
    exact hm.aemeasurable.comp_quasiMeasurePreserving (hshift i)
  · have hw' (i : Fin r) : ∀ᵐ y ∂reference A, ‖W i (shiftAt A (h i) y)‖ ≤ Cw i :=
      (hshift i).ae (p := fun y => ‖W i y‖ ≤ Cw i) (hCw i)
    have hw : ∀ᵐ y ∂reference A, ∀ i, ‖W i (shiftAt A (h i) y)‖ ≤ Cw i :=
      ae_all_iff.mpr hw'
    filter_upwards [he, hw] with y hy hyW
    rw [hy, norm_mul, norm_prod]
    exact mul_le_mul ((hC _).trans (le_max_right _ _))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (hyW i).trans (le_max_right _ _)))
      (Finset.prod_nonneg fun i _ => norm_nonneg _) (le_max_left _ _)

private theorem project_readable (F : PositiveRecord k → ℂ) (hF : IsTest A F) :
    Measurable[completedReadingField A] (project A F) := by
  obtain ⟨hm, hbound⟩ := test_bounded A F hF
  let P (r : ℕ) := condExp (primeDilationInvariant A (firstPrimes r)) (completedReference A) F
  have hP (r : ℕ) : Measurable[completedReadingField A] (P r) :=
    readable_congr A (orbitAverage_readable A (firstPrimes r) F hF)
      (AffineOrbit.orbitFormula A (firstPrimes r) F hm hbound).symm
  have hconv : TendstoInMeasure (completedReference A) P atTop (project A F) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (AffineOrbit.orbitConvergence A F hm hbound)
  -- The L² limit admits an almost-everywhere converging subsequence.
  obtain ⟨ns, _, hns⟩ := hconv.exists_seq_tendsto_ae
  let L (y : PositiveRecord k) := limUnder atTop (fun n => P (ns n) y)
  have hL : Measurable[completedReadingField A] L := by
    letI : MeasurableSpace (PositiveRecord k) := completedReadingField A
    exact (StronglyMeasurable.limUnder (fun n => (hP (ns n)).stronglyMeasurable)).measurable
  apply readable_congr A hL
  filter_upwards [show ∀ᵐ y ∂reference A, Tendsto (fun n => P (ns n) y) atTop
    (𝓝 (project A F y)) from hns] with y hy
  exact hy.limUnder_eq

theorem testField_le_completedReadingField : AffineReadingFieldSpec.testFieldSubsetStatement := by
  intro k v A
  apply MeasurableSpace.generateFrom_le
  rintro s (hs | ⟨F, hF, B, hB, rfl⟩)
  · exact null_readable A hs
  · exact project_readable A F hF hB

end
end OrdinaryV89.AffineReadingField
