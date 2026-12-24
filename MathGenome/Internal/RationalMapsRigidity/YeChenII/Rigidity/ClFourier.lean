import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFourier
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHaar
import Mathlib.MeasureTheory.Group.Integral
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function MeasureTheory UnitAddTorus
open scoped ENNReal

namespace YeChenII

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle (T := 1)⟩
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle (T := 1)).IsAddHaarMeasure
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1)))

open private torusVolume_eq_haar from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHaar

private theorem mFourier_add_point (k : Fin 2 → ℤ) (x a : UnitAddTorus (Fin 2)) :
    mFourier k (x + a) = mFourier k x * mFourier k a := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mFourierCoeff_eq_zero_of_translate
    (g : UnitAddTorus (Fin 2) → ℂ) (k : Fin 2 → ℤ) (a : UnitAddTorus (Fin 2))
    (hg : ∀ x, g (x + a) = g x) (ha : mFourier (-k) a ≠ 1) :
    mFourierCoeff g k = 0 := by
  have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 2))))
    (fun x => mFourier (-k) x • g x) a
  have hmul : mFourier (-k) a • mFourierCoeff g k = mFourierCoeff g k := by
    unfold mFourierCoeff
    rw [← integral_smul]
    simpa only [mFourier_add_point, hg, mul_comm, mul_smul] using h
  rw [smul_eq_mul] at hmul
  by_contra hc
  exact ha (mul_right_cancel₀ hc (hmul.trans (one_mul _).symm))

private theorem flatAffine_iterate_add (Λ : FullLattice) (m : ℕ) (β u a : FlatTorus Λ)
    (n : ℕ) :
    (flatAffine Λ m β)^[n] (u + a) = (flatAffine Λ m β)^[n] u + (m ^ n) • a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [iterate_succ_apply', ih, ClTorsionSpec.flatAffine, nsmul_add, smul_smul,
      pow_succ']
    ac_rfl

private def coordinateTranslation (q : ℕ) (j : Fin 2) : UnitAddTorus (Fin 2) :=
  Pi.single j (((1 : ℝ) / q : ℝ) : UnitAddCircle)

private theorem coordinateTranslation_torsion (q : ℕ) (hq : q ≠ 0) (j : Fin 2) :
    q • (coordinateTranslation q j) = 0 := by
  unfold coordinateTranslation
  funext i
  by_cases hi : i = j
  · subst i
    rw [Pi.smul_apply, Pi.single_eq_same, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hq : (q : ℝ) ≠ 0), Pi.zero_apply]
    exact AddCircle.coe_period (1 : ℝ)
  · simp [Pi.single_eq_of_ne hi]

private theorem coordinateTranslation_character_ne_one
    (q : ℕ) (hq : q ≠ 0) (k : Fin 2 → ℤ) (j : Fin 2) (hk : ¬ (q : ℤ) ∣ k j) :
    mFourier k (coordinateTranslation q j) ≠ 1 := by
  intro h
  change (∏ i, fourier (k i) (coordinateTranslation q j i)) = 1 at h
  unfold coordinateTranslation at h
  rw [Finset.prod_eq_single j] at h
  · rw [Pi.single_eq_same, fourier_apply] at h
    have hz : k j • (((1 : ℝ) / q : ℝ) : UnitAddCircle) = 0 := by
      apply AddCircle.injective_toCircle one_ne_zero
      rw [AddCircle.toCircle_zero]
      apply Subtype.val_injective
      exact h
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨l, hl⟩ := hz
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul, mul_one_div] at hl
    have hl' := (eq_div_iff (Nat.cast_ne_zero.mpr hq : (q : ℝ) ≠ 0)).mp hl
    apply hk
    refine ⟨l, ?_⟩
    exact_mod_cast hl'.symm.trans (mul_comm _ _)
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, fourier_eval_zero]
  · simp

theorem flatAffine_iterate_fourier_support :
    ClFourierSpec.flatAffine_iterate_fourier_support_type := by
  intro Λ b hb m hm β h n k hfreq
  obtain ⟨j, hj⟩ := hfreq
  let E := flatBasisEquiv Λ b hb
  let q := m ^ n
  have hq : q ≠ 0 := pow_ne_zero _ (by omega)
  let a : UnitAddTorus (Fin 2) := coordinateTranslation q j
  have ha : q • E.symm a = 0 := by
    rw [← map_nsmul, coordinateTranslation_torsion q hq j, map_zero]
  apply mFourierCoeff_eq_zero_of_translate _ _ a
  · intro x
    change h ((flatAffine Λ m β)^[n] (E.symm (x + a))) =
      h ((flatAffine Λ m β)^[n] (E.symm x))
    rw [map_add, flatAffine_iterate_add, ha, add_zero]
  · apply coordinateTranslation_character_ne_one q hq (-k) j
    simpa only [Pi.neg_apply, dvd_neg] using hj

private theorem ae_eq_affine_iterate (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier)
    (m : ℕ) (hm : 2 ≤ m) (β : FlatTorus Λ) (h : FlatCoefficient Λ)
    (hi : h =ᵐ[flatArea Λ b hb] h ∘ flatAffine Λ m β) (n : ℕ) :
    h =ᵐ[flatArea Λ b hb] h ∘ (flatAffine Λ m β)^[n] := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    have hp := (flatAffine_measurePreserving Λ b hb m hm β).quasiMeasurePreserving
    exact hi.trans (hp.ae_eq_comp ih)

private theorem mFourierCoeff_congr_ae {g h : UnitAddTorus (Fin 2) → ℂ}
    (he : g =ᵐ[volume] h) (k : Fin 2 → ℤ) : mFourierCoeff g k = mFourierCoeff h k :=
  integral_congr_ae (he.mono fun x hx => congrArg (fun z => mFourier (-k) x • z) hx)

private theorem ae_constant_of_fourier_support_zero (g : UnitAddTorus (Fin 2) → ℂ)
    (hg : MemLp g 2 volume) (hz : ∀ k ≠ 0, mFourierCoeff g k = 0) :
    ∃ c : ℂ, g =ᵐ[volume] Function.const _ c := by
  let f := hg.toLp g
  let c := mFourierCoeff g 0
  have hseries := hasSum_mFourier_series_L2 f
  have hcoeff (k) : mFourierCoeff f k = mFourierCoeff g k :=
    mFourierCoeff_congr_ae hg.coeFn_toLp k
  have hsum : HasSum (fun k => mFourierCoeff f k • mFourierLp 2 k)
      (c • mFourierLp 2 0) := by
    have hzero (k : Fin 2 → ℤ) (hk : k ≠ 0) :
        mFourierCoeff f k • mFourierLp 2 k = 0 := by
      rw [hcoeff, hz k hk, zero_smul]
    simpa only [hcoeff 0] using hasSum_single 0 hzero
  have hf := hseries.unique hsum
  refine ⟨c, hg.coeFn_toLp.symm.trans ?_⟩
  change (f : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] Function.const _ c
  rw [hf]
  filter_upwards [Lp.coeFn_smul c (mFourierLp (d := Fin 2) 2 0),
    coeFn_mFourierLp (d := Fin 2) 2 0] with x hx hy
  rw [hx, Pi.smul_apply, hy, mFourier_zero]
  simp

theorem flatAffine_ae_constant : ClFourierSpec.flatAffine_ae_constant_type := by
  intro Λ b hb m hm β _ h hh hi
  let E := flatBasisEquiv Λ b hb
  let e := E.symm.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving e volume (flatArea Λ b hb) := by
    refine ⟨e.measurable, ?_⟩
    rw [torusVolume_eq_haar]
    rfl
  let g := h ∘ e
  have hg : MemLp g 2 volume := (hh.comp_measurePreserving hp).mono_exponent le_top
  obtain ⟨c, hc⟩ := ae_constant_of_fourier_support_zero g hg (by
    intro k hk
    obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! hzero
      exact hk (funext hzero)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (k j).natAbs (show 1 < m by omega)
    have hdiv : ¬ ((m ^ n : ℕ) : ℤ) ∣ k j := by
      intro hd
      have := Int.natAbs_le_of_dvd_ne_zero hd hj
      simp only [Int.natAbs_natCast] at this
      omega
    refine (mFourierCoeff_congr_ae
      (hp.quasiMeasurePreserving.ae_eq_comp (ae_eq_affine_iterate Λ b hb m hm β h hi n)) k).trans ?_
    exact flatAffine_iterate_fourier_support Λ b hb m hm β h n k ⟨j, hdiv⟩)
  refine ⟨c, ?_⟩
  change h =ᵐ[flatArea Λ b hb] Function.const _ c
  rw [← hp.map_eq]
  exact e.measurableEmbedding.ae_map_iff.mpr hc

end YeChenII
