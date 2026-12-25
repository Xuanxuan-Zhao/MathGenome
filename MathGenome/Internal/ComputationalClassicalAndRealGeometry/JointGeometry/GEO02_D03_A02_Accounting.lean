import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Accounting
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Purity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Multiplicity
import MathGenome.Internal.AlgebraCore.P103.Ch06.HilbertDegreewiseComparison
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Accounting

open Specs.JointGeometry.Residual Specs.JointGeometry.Accounting
open Residual (mem_saturation_iff hilbertMultiplicity_eq degree_eq_hilbertMultiplicity)
open Specs.JointGeometry.GEO02.GradedPieces (polynomialPiece idealQuotientPiece)
open Specs.JointGeometry.GEO02.Filtration (localLength)
open _root_.P103.Graded
open _root_.P103.HilbertSerreDimension (fieldHilbertFunction fieldComponent)
open _root_.P103.HilbertSerreLength (EventuallyPolynomial)
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
local notation "𝒮" => S K n
local notation "grading" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

private theorem hilbertFunction_algEquiv {U W : Type*} [CommRing U] [CommRing W]
    [Algebra K U] [Algebra K W] (f : 𝒮 →ₐ[K] U) (e : U ≃ₐ[K] W) :
    hilbertFunction (e.toAlgHom.comp f) = hilbertFunction f := by
  funext m
  change Module.finrank K ((degreePiece K n m).map (e.toLinearEquiv.toLinearMap.comp
    f.toLinearMap)) = _
  rw [Submodule.map_comp]
  exact (e.toLinearEquiv.submoduleMap ((degreePiece K n m).map f.toLinearMap)).finrank_eq.symm

private theorem degree_algEquiv {U W : Type*} [CommRing U] [CommRing W]
    [Algebra K U] [Algebra K W] (f : 𝒮 →ₐ[K] U) (e : U ≃ₐ[K] W) :
    degree (e.toAlgHom.comp f) = degree f := by
  unfold degree
  rw [hilbertFunction_algEquiv, ← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]

theorem initialDegree : initialDegreeType := by
  intro K _ n G
  have hI : I G 0 = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hj : J G 0 = ⊥ := by simp [J, Specs.JointGeometry.Residual.J]
    change x ∈ saturation (J G 0) at hx
    rw [hj, mem_saturation_iff] at hx
    obtain ⟨m, hm⟩ := hx
    exact Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp hm)).resolve_left
      (pow_ne_zero _ (MvPolynomial.X_ne_zero _)))
  trans degree (Ideal.Quotient.mkₐ K (⊥ : Ideal (S K n)))
  · exact congrArg (fun H : Ideal (S K n) => degree (Ideal.Quotient.mkₐ K H)) hI
  have he : (AlgEquiv.quotientBot K (S K n)).toAlgHom.comp (Ideal.Quotient.mkₐ K (⊥ : Ideal (S K n))) =
      AlgHom.id K (S K n) := by
    ext i
    rfl
  rw [← degree_algEquiv _ (AlgEquiv.quotientBot K (S K n)), he]
  have hdim : ringKrullDim (S K n) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  trans hilbertMultiplicity (hilbertFunction (AlgHom.id K (S K n))) (n + 1)
  · exact degree_eq_hilbertMultiplicity _ (Nat.succ_pos n) hdim
  apply hilbertMultiplicity_eq
  refine ⟨Nat.succ_pos n, Polynomial.preHilbertPoly ℚ n 0, ⟨0, ?_⟩, ?_, ?_, ?_⟩
  · intro j _
    change (Module.finrank K ((degreePiece K n j).map (LinearMap.id : (S K n) →ₗ[K] (S K n))) : ℚ) = _
    rw [Submodule.map_id]
    change (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K j) : ℚ) = _
    rw [_root_.P103.HilbertDegreewiseComparison.polynomial_piece_finrank_choose
      K (n + 1) j (Nat.succ_pos n), Polynomial.preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le _)]
    simp only [← Nat.add_assoc, Nat.add_sub_cancel, Nat.sub_zero]
  · simp [Polynomial.natDegree_preHilbertPoly]
  · exact Polynomial.leadingCoeff_ne_zero.mp (by simp [Polynomial.leadingCoeff_preHilbertPoly, Nat.factorial_ne_zero])
  · simp [Polynomial.leadingCoeff_preHilbertPoly, mul_inv_cancel₀, Nat.factorial_ne_zero]

private abbrev standardGrading (K : Type*) [Field K] (n : ℕ) :=
  GEO02.GradedPieces.polynomialGrading K (n + 1)

private def quotientGrading (H : Ideal 𝒮) (hH : H.IsHomogeneous grading) :
    ModuleGrading (standardGrading K n) (𝒮 ⧸ H) :=
  GEO02.GradedPieces.idealQuotientGrading _ (fun _ => rfl) H
    (fun j _ hf => MvPolynomial.homogeneousComponent_mem_of_mem hH hf j)

private theorem hilbertFunction_quotientGrading (H : Ideal 𝒮) (hH : H.IsHomogeneous grading)
    (j : ℕ) :
    fieldHilbertFunction K _ (quotientGrading H hH)
      (GEO02.GradedPieces.polynomialGrading_connected K (n + 1)) (j : ℤ) =
    (hilbertFunction (Ideal.Quotient.mkₐ K H) j : ℤ) := by
  have hpiece : fieldComponent K _ (quotientGrading H hH)
      (GEO02.GradedPieces.polynomialGrading_connected K (n + 1)) (j : ℤ) =
      (degreePiece K n j).map (Ideal.Quotient.mkₐ K H).toLinearMap := by
    ext x
    change x ∈ idealQuotientPiece H (j : ℤ) ↔ _
    simp only [idealQuotientPiece, polynomialPiece, Int.toNat_natCast]
    rfl
  unfold fieldHilbertFunction hilbertFunction
  rw [hpiece]

private theorem eventuallyNat {h : ℤ → ℤ} {a : ℕ → ℕ} {p : Polynomial ℚ}
    (hh : ∀ j : ℕ, h j = (a j : ℤ)) (hp : EventuallyPolynomial h p) :
    ∃ N : ℕ, ∀ j ≥ N, (a j : ℚ) = p.eval (j : ℚ) := by
  obtain ⟨N, hN⟩ := hp
  refine ⟨N.toNat, fun j hj => ?_⟩
  have h := hN j (by omega)
  rw [hh] at h
  simpa using h

private abbrev quotientPiece (H : Ideal 𝒮) (m : ℕ) :=
  (degreePiece K n m).map (Ideal.Quotient.mkₐ K H).toLinearMap

private theorem cut_hilbertFunction {H : Ideal 𝒮} {g : 𝒮} {d : ℕ}
    (hH : H.IsHomogeneous grading) (hg : g ∈ grading d)
    (hreg : IsSMulRegular (𝒮 ⧸ H) (Ideal.Quotient.mk H g)) (m : ℕ) :
    hilbertFunction (Ideal.Quotient.mkₐ K (H ⊔ Ideal.span {g})) (d + m) +
      hilbertFunction (Ideal.Quotient.mkₐ K H) m =
    hilbertFunction (Ideal.Quotient.mkₐ K H) (d + m) := by
  let L := H ⊔ Ideal.span {g}
  let p : 𝒮 ⧸ H →ₐ[K] 𝒮 ⧸ L := Ideal.Quotient.factorₐ K le_sup_left
  let f : quotientPiece H m →ₗ[K] quotientPiece H (d + m) :=
    (((LinearMap.mul K (𝒮 ⧸ H)) (Ideal.Quotient.mk H g)).comp
      (quotientPiece H m).subtype).codRestrict _ (by
        rintro ⟨_, x, hx, rfl⟩
        refine ⟨g * x, ?_, map_mul (Ideal.Quotient.mk H) g x⟩
        change g * x ∈ grading (d + m)
        exact SetLike.mul_mem_graded hg (show x ∈ grading m from hx))
  let q : quotientPiece H (d + m) →ₗ[K] quotientPiece L (d + m) :=
    (p.toLinearMap.comp (quotientPiece H (d + m)).subtype).codRestrict _ (by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩)
  have hf : Function.Injective f := fun x y e =>
    Subtype.ext (hreg (congrArg Subtype.val e))
  have hq : Function.Surjective q := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨Ideal.Quotient.mk H x, ⟨x, hx, rfl⟩⟩, rfl⟩
  have hex : LinearMap.range f = LinearMap.ker q := by
    ext z
    obtain ⟨z, x, hx, rfl⟩ := z
    constructor
    · rintro ⟨⟨_, y, hy, rfl⟩, he⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      have he' := congrArg Subtype.val he
      change Ideal.Quotient.mk H g * Ideal.Quotient.mk H y = Ideal.Quotient.mk H x at he'
      change p (Ideal.Quotient.mk H x) = 0
      rw [← he', map_mul, Ideal.Quotient.factorₐ_apply_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr
          ((show Ideal.span {g} ≤ L from le_sup_right) (Ideal.mem_span_singleton_self g)), zero_mul]
    · intro hz
      have hxL : x ∈ L := Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg Subtype.val (LinearMap.mem_ker.mp hz))
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxL
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      let ym : 𝒮 := (DirectSum.decompose grading y m : 𝒮)
      refine ⟨⟨Ideal.Quotient.mk H ym, ⟨ym, (DirectSum.decompose grading y m).2, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk H g * Ideal.Quotient.mk H ym = Ideal.Quotient.mk H x
      rw [← map_mul]
      rw [mul_comm y g] at hab
      have hp := congrArg (GradedRing.proj grading (d + m)) hab
      rw [map_add, GradedRing.proj_apply, GradedRing.proj_apply, GradedRing.proj_apply,
        DirectSum.coe_decompose_mul_add_of_left_mem grading hg,
        DirectSum.decompose_of_mem_same grading hx] at hp
      rw [← hp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hH _ ha), zero_add]
  letI : Module.Finite K (degreePiece K n (d + m)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  letI : Module.Finite K (quotientPiece H (d + m)) := Module.Finite.map _ _
  change Module.finrank K (quotientPiece L (d + m)) + Module.finrank K (quotientPiece H m) =
    Module.finrank K (quotientPiece H (d + m))
  have hr := q.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hq, finrank_top, ← hex,
    LinearMap.finrank_range_of_inj hf] at hr

open private saturationHomogeneous from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Purity

private theorem residualHomogeneous {d : ℕ} {V : Submodule K 𝒮} {G : List 𝒮}
    (ha : Admissible d V G) (m : ℕ) : (I G m).IsHomogeneous grading := by
  apply saturationHomogeneous
  apply Ideal.homogeneous_span
  intro a ha'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha'
  rw [List.length_take] at hj
  have hj' : j < G.length := hj.trans_le (Nat.min_le_right _ _)
  rw [List.getElem_take]
  exact ⟨d, ha.1 (ha.2 ⟨j, hj'⟩).1⟩

private theorem quotientMultiplicity {H : Ideal 𝒮} (hH : H.IsHomogeneous grading)
    {l : ℕ} (hl : 0 < l) (hdim : ringKrullDim (𝒮 ⧸ H) = (l : WithBot ℕ∞)) :
    HasHilbertMultiplicity (hilbertFunction (Ideal.Quotient.mkₐ K H)) l
      (degree (Ideal.Quotient.mkₐ K H) : ℚ) := by
  obtain ⟨p, e, T, Q, hp, hpne, hdeg, he, hmul, _⟩ :=
    GEO02.Multiplicity.hilbertMultiplicity
      (standardGrading K n) (quotientGrading H hH)
      (GEO02.GradedPieces.polynomialGrading_connected K (n + 1))
      (fun _ => rfl) l hl (by rwa [Module.supportDim_quotient_eq_ringKrullDim])
  have hev := eventuallyNat (hilbertFunction_quotientGrading H hH) hp
  have heq : HasHilbertMultiplicity (hilbertFunction (Ideal.Quotient.mkₐ K H)) l (e : ℚ) :=
    ⟨hl, p, hev, hdeg, hpne, by
      rw [Polynomial.leadingCoeff, hdeg]
      exact hmul.symm⟩
  have hd : degree (Ideal.Quotient.mkₐ K H) = e :=
    (degree_eq_hilbertMultiplicity _ hl hdim).trans (hilbertMultiplicity_eq heq)
  rw [hd]
  exact heq

private theorem coeff_comp_translate (p : Polynomial ℚ) (c : ℚ) (i : ℕ) :
    (p.comp (Polynomial.X + Polynomial.C c)).coeff i =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * c ^ (j - i) * (j.choose i : ℚ) := by
  conv_lhs => rw [show p.comp (Polynomial.X + Polynomial.C c) =
      (∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j).comp
        (Polynomial.X + Polynomial.C c) from congrArg _ p.as_sum_range_C_mul_X_pow]
  simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow, mul_assoc]

private theorem difference_top (p : Polynomial ℚ) {m : ℕ} (hm : p.natDegree = m + 1)
    (c : ℚ) :
    let q := p - p.comp (Polynomial.X + Polynomial.C (-c))
    q.natDegree ≤ m ∧ q.coeff m = c * (m + 1 : ℚ) * p.leadingCoeff := by
  dsimp
  have ht : (p.comp (Polynomial.X + Polynomial.C (-c))).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hi' | hlt
    · have hi'' : i = p.natDegree := hi'.symm.trans hm.symm
      rw [Polynomial.coeff_sub, hi'', ← Polynomial.leadingCoeff, show
        (p.comp (Polynomial.X + Polynomial.C (-c))).coeff p.natDegree =
          (p.comp (Polynomial.X + Polynomial.C (-c))).leadingCoeff by rw [Polynomial.leadingCoeff, ht], Polynomial.leadingCoeff_comp
          (by rw [Polynomial.natDegree_X_add_C]; decide),
        (Polynomial.monic_X_add_C _).leadingCoeff, one_pow, mul_one, sub_self]
    · rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (hm ▸ hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (ht.symm ▸ hm ▸ hlt), sub_self]
  · rw [Polynomial.coeff_sub, coeff_comp_translate, hm, Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : (∑ j ∈ Finset.range m, p.coeff j * (-c) ^ (j - m) * (j.choose m : ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]
    rw [hz, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
      Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
      Polynomial.leadingCoeff, hm]
    ring

open private eventualPolynomial_unique from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Residual

theorem cutDegree : cutDegreeType := by
  intro K _ n d V G hd ha j hj
  let m := n - j.val
  let H := I G j.val
  let L := cutIdeal G j
  have hm : 0 < m := Nat.sub_pos_of_lt hj
  have hdimH : ringKrullDim (S K n ⧸ H) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
    have h := Purity.residualDimension ha j.isLt.le (by omega) (ha.2 j).2.1
    have hidx : n + 1 - j.val = m + 1 := by dsimp [m]; omega
    simpa only [hidx] using h
  have hH := residualHomogeneous ha j.val
  obtain ⟨_, p, ⟨N, hN⟩, hdeg, hp, he⟩ :=
    quotientMultiplicity hH (Nat.succ_pos m) hdimH
  have hpdeg : p.natDegree = (m - 1) + 1 := by
    rw [hdeg]
    omega
  let q := p - p.comp (Polynomial.X + Polynomial.C (-(d : ℚ)))
  obtain ⟨hqle, hqcoeff⟩ := difference_top p hpdeg (d : ℚ)
  have hqn : q.coeff (m - 1) ≠ 0 := by
    change q.coeff (m - 1) = _ at hqcoeff
    rw [hqcoeff]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hd.ne') (by positivity))
      (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hqdeg : q.natDegree = m - 1 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hqle hqn
  have hqne : q ≠ 0 := by intro h; simp [h] at hqn
  have hF : ∃ N : ℕ, ∀ v ≥ N, (hilbertFunction (Ideal.Quotient.mkₐ K L) v : ℚ) =
      q.eval (v : ℚ) := by
    refine ⟨d + N, fun v hv => ?_⟩
    have hv' : d + (v - d) = v := by omega
    have h := cut_hilbertFunction hH (ha.1 (ha.2 j).1) (ha.2 j).2.2 (v - d)
    change hilbertFunction (Ideal.Quotient.mkₐ K L) (d + (v - d)) +
        hilbertFunction (Ideal.Quotient.mkₐ K H) (v - d) =
      hilbertFunction (Ideal.Quotient.mkₐ K H) (d + (v - d)) at h
    rw [hv'] at h
    have h' := congrArg (Nat.cast : ℕ → ℚ) h
    rw [Nat.cast_add, hN _ (by omega), hN _ (by omega)] at h'
    simpa [q, Polynomial.eval_comp, Nat.cast_sub (show d ≤ v by omega), sub_eq_add_neg]
      using eq_sub_of_add_eq h'
  have hL : L ≠ ⊤ := by
    intro heq
    haveI : Subsingleton (S K n ⧸ L) := Ideal.Quotient.subsingleton_iff.mpr heq
    have hzero (v : ℕ) : hilbertFunction (Ideal.Quotient.mkₐ K L) v = 0 :=
      Module.finrank_zero_of_subsingleton
    exact hqne (eventualPolynomial_unique hF ⟨0, by simp [hzero]⟩)
  have hdimL := Purity.cutDimension ha j hj.le hL
  have hmult : HasHilbertMultiplicity (hilbertFunction (Ideal.Quotient.mkₐ K L)) m
      ((d * degree (Ideal.Quotient.mkₐ K H) : ℕ) : ℚ) := by
    refine ⟨hm, q, hF, hqdeg, hqne, ?_⟩
    rw [Polynomial.leadingCoeff, hqdeg, hqcoeff, Nat.cast_mul, he]
    have hidx : (m - 1) + 1 = m := by omega
    have hfac : m.factorial = ((m - 1) + 1) * (m - 1).factorial := by
      exact congrArg Nat.factorial hidx.symm |>.trans (Nat.factorial_succ (m - 1))
    change (d : ℚ) * ((m.factorial : ℚ) * p.leadingCoeff) = _
    rw [hfac, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  exact (degree_eq_hilbertMultiplicity _ hm hdimL).trans (hilbertMultiplicity_eq hmult)

section LocalLength

variable {T : Type*} [CommRing T]

private abbrev atPrimeIdeal (p : PrimeSpectrum T) (H : Ideal T) :
    Ideal (Localization.AtPrime p.asIdeal) :=
  H.map (algebraMap T (Localization.AtPrime p.asIdeal))

private theorem localLength_quotient (p : PrimeSpectrum T) (H : Ideal T) :
    localLength (M := T ⧸ H) p =
      Module.length (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal ⧸ atPrimeIdeal p H) := by
  let U := p.asIdeal.primeCompl
  let L := Localization.AtPrime p.asIdeal
  let f := LocalizedModule.mkLinearMap U (T ⧸ H)
  letI mdl : Module (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (T ⧸ H)) := IsLocalizedModule.module U f
  letI tower : @IsScalarTower T (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (T ⧸ H)) _ mdl.toSMul _ :=
    IsLocalizedModule.isScalarTower_module (A := L) U f
  have hI := Ideal.localized'_eq_map L U H
  let g := H.toLocalizedQuotient' L U (Algebra.linearMap T L)
  let e := IsLocalizedModule.linearEquiv U f g
  have h := (e.extendScalarsOfIsLocalization U L).length_eq
  exact h.trans (congrArg (fun J : Ideal L => Module.length L (L ⧸ J)) hI)

private theorem pow_eq_zero_of_length {L : Type*} [CommRing L] (x : L)
    (hx : IsNilpotent x) (hfin : Module.length L L < ⊤) :
    x ^ (Module.length L L).toNat = 0 := by
  obtain ⟨a, ha⟩ := hx
  have hle (i : ℕ) : Ideal.span {x ^ (i + 1)} ≤ Ideal.span {x ^ i} := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨x, pow_succ x i⟩
  have hstrict (i : ℕ) (hi : x ^ i ≠ 0) : Ideal.span {x ^ (i + 1)} < Ideal.span {x ^ i} := by
    apply lt_of_le_of_ne (hle i)
    intro he
    have hall (j : ℕ) : Ideal.span {x ^ (i + j)} = Ideal.span {x ^ i} := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ, pow_succ, ← Ideal.span_singleton_mul_span_singleton, ih,
          Ideal.span_singleton_mul_span_singleton, ← pow_succ, he]
    have h := hall a
    rw [pow_add, ha, mul_zero, Ideal.span_singleton_zero] at h
    exact hi (Ideal.span_singleton_eq_bot.mp h.symm)
  have hheight (i : ℕ) :
      Order.height (Ideal.span {x ^ i}) ≤ Module.length L L := by
    rw [← Module.length_top (M := L), Module.length_submodule]
    exact Order.height_mono le_top
  have hheight' (i : ℕ) : Order.height (Ideal.span {x ^ i}) ≠ ⊤ :=
    ((hheight i).trans_lt hfin).ne
  have hnat {i j : ℕ} (h : Order.height (Ideal.span {x ^ i}) <
      Order.height (Ideal.span {x ^ j})) :
      (Order.height (Ideal.span {x ^ i})).toNat < (Order.height (Ideal.span {x ^ j})).toNat := by
    rw [← ENat.natCast_toNat (hheight' i), ← ENat.natCast_toNat (hheight' j)] at h
    exact_mod_cast h
  have hbound (i : ℕ) (hi : x ^ i ≠ 0) :
      i + (Order.height (Ideal.span {x ^ i})).toNat ≤ (Module.length L L).toNat := by
    induction i with
    | zero => simpa using ENat.toNat_le_toNat (hheight 0) hfin.ne
    | succ i ih =>
      have hp : x ^ i ≠ 0 := fun he => hi (by rw [pow_succ, he, zero_mul])
      have hh := hnat (Order.height_strictMono (hstrict i hp) ((hheight _).trans_lt hfin))
      have hb := ih hp
      omega
  by_contra hn
  let i := (Module.length L L).toNat
  have hh := hbound i hn
  have hp : 0 < Order.height (Ideal.span {x ^ i}) := by
    have hlt : (⊥ : Ideal L) < Ideal.span {x ^ i} :=
      bot_lt_iff_ne_bot.mpr (fun he => hn (Ideal.span_singleton_eq_bot.mp he))
    simpa only [Order.height_bot] using Order.height_strictMono hlt (by simp)
  rw [← ENat.natCast_toNat (hheight' i)] at hp
  have hp' : 0 < (Order.height (Ideal.span {x ^ i})).toNat := by exact_mod_cast hp
  exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hp')) hh

end LocalLength

section Components

variable {H : Ideal (S K n)}
variable {s : Finset (Ideal ((S K n) ⧸ H))}

private abbrev componentIdeal {T : Type*} [CommRing T] (H : Ideal T) (D : Ideal (T ⧸ H)) :=
  D.comap (Ideal.Quotient.mk H)

private abbrev selectedIdeal {T : Type*} [CommRing T] (H : Ideal T) (u : Finset (Ideal (T ⧸ H))) :=
  u.inf (componentIdeal H)

private theorem component_radical {T : Type*} [CommRing T] {H : Ideal T} (D : Ideal (T ⧸ H)) :
    (componentIdeal H D).radical = componentIdeal H D.radical :=
  (Ideal.comap_radical _ _).symm

private theorem le_componentIdeal {T : Type*} [CommRing T] {H : Ideal T}
    (D : Ideal (T ⧸ H)) : H ≤ componentIdeal H D :=
  Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap (Ideal.Quotient.mk H))

private theorem component_primary (hs : IsDecomposition (K := K) (n := n) H s) {D : Ideal (𝒮 ⧸ H)}
    (hD : D ∈ s) : (componentIdeal (T := 𝒮) H D).IsPrimary :=
  (hs.2.1 D hD).1.comap _

private theorem selected_homogeneous (hs : IsDecomposition (K := K) (n := n) H s)
    {u : Finset (Ideal (𝒮 ⧸ H))} (hu : u ⊆ s) :
    (selectedIdeal (T := 𝒮) H u).IsHomogeneous grading := by
  unfold selectedIdeal
  rw [ Finset.inf_eq_iInf]
  exact Ideal.IsHomogeneous.iInf₂ fun D hD => (hs.2.1 D (hu hD)).2

private theorem selected_all (hs : IsDecomposition (K := K) (n := n) H s) : selectedIdeal (T := 𝒮) H s = H := by
  unfold selectedIdeal
  rw [← Ideal.comap_finsetInf]
  change (s.inf id).comap (Ideal.Quotient.mk H) = H
  rw [hs.2.2.1, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

private theorem component_at_minimal (hs : IsDecomposition (K := K) (n := n) H s) {p : Ideal 𝒮}
    (hp : p ∈ (Ideal.minimalPrimes H)) :
    ∃ D ∈ s, (componentIdeal (T := 𝒮) H D).radical = p := by
  have h := hp.isPrime.inf_le'.mp (show selectedIdeal (T := 𝒮) H s ≤ p by rw [selected_all hs]; exact hp.le)
  obtain ⟨D, hD, hle⟩ := h
  have hrad := hp.isPrime.radical_le_iff.mpr hle
  exact ⟨D, hD, hrad.antisymm (hp.2
    ⟨Ideal.isPrime_radical (component_primary hs hD), by rw [component_radical]; exact le_componentIdeal _⟩
    hrad)⟩

private theorem component_eq_of_radical_eq (hs : IsDecomposition (K := K) (n := n) H s)
    {D E : Ideal (𝒮 ⧸ H)} (hD : D ∈ s) (hE : E ∈ s)
    (heq : (componentIdeal (T := 𝒮) H D).radical = (componentIdeal (T := 𝒮) H E).radical) : D = E := by
  by_contra hne
  apply hs.2.2.2.1 hD hE hne
  apply Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
  simpa only [component_radical] using heq

private theorem localized_selected (hs : IsDecomposition (K := K) (n := n) H s)
    {u : Finset (Ideal (𝒮 ⧸ H))} (hu : u ⊆ s)
    {p : PrimeSpectrum 𝒮} (hp : p.asIdeal ∈ (Ideal.minimalPrimes H))
    {D : Ideal (𝒮 ⧸ H)} (hD : D ∈ u)
    (hDp : (componentIdeal (T := 𝒮) H D).radical = p.asIdeal) :
    atPrimeIdeal p (selectedIdeal (T := 𝒮) H u) = atPrimeIdeal p (componentIdeal (T := 𝒮) H D) := by
  change (IsLocalization.mapFrameHom p.asIdeal.primeCompl _)
    (u.inf (componentIdeal (T := 𝒮) H)) = _
  rw [map_finset_inf]
  apply le_antisymm (Finset.inf_le (b := D) hD) (Finset.le_inf ?_)
  intro E hE
  by_cases he : E = D
  · subst E
    exact le_rfl
  have hn : ¬ componentIdeal (T := 𝒮) H E ≤ p.asIdeal := by
    intro hle
    have hrad := hp.isPrime.radical_le_iff.mpr hle
    have heq := hrad.antisymm (hp.2
      ⟨Ideal.isPrime_radical (component_primary hs (hu hE)), by
        rw [component_radical]; exact le_componentIdeal _⟩ hrad)
    exact he (component_eq_of_radical_eq hs (hu hE) (hu hD) (heq.trans hDp.symm))
  obtain ⟨x, hx, hxp⟩ := SetLike.not_le_iff_exists.mp hn
  have hm : algebraMap 𝒮 (Localization.AtPrime p.asIdeal) x ∈ atPrimeIdeal p (componentIdeal (T := 𝒮) H E) :=
    Ideal.mem_map_of_mem _ hx
  have hunit := IsLocalization.map_units (Localization.AtPrime p.asIdeal)
    (⟨x, hxp⟩ : p.asIdeal.primeCompl)
  have ht : atPrimeIdeal p (componentIdeal (T := 𝒮) H E) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ hm hunit
  change atPrimeIdeal p (componentIdeal H D) ≤ atPrimeIdeal p (componentIdeal H E)
  rw [ht]
  exact le_top

private theorem selected_le_minimal (hs : IsDecomposition (K := K) (n := n) H s)
    {u : Finset (Ideal (𝒮 ⧸ H))} (hu : u ⊆ s)
    {p : Ideal 𝒮} (hp : p ∈ (Ideal.minimalPrimes H)) :
    selectedIdeal (T := 𝒮) H u ≤ p ↔ ∃ D ∈ u, (componentIdeal (T := 𝒮) H D).radical = p := by
  constructor
  · intro hle
    obtain ⟨D, hD, hDle⟩ := hp.isPrime.inf_le'.mp hle
    have hrad := hp.isPrime.radical_le_iff.mpr hDle
    exact ⟨D, hD, hrad.antisymm (hp.2
      ⟨Ideal.isPrime_radical (component_primary hs (hu hD)),
        by rw [component_radical]; exact le_componentIdeal _⟩ hrad)⟩
  · rintro ⟨D, hD, hDp⟩
    exact (Finset.inf_le hD).trans (hDp ▸ Ideal.le_radical)

private theorem component_local_pow_mem (hs : IsDecomposition (K := K) (n := n) H s)
    {D : Ideal (𝒮 ⧸ H)} (hD : D ∈ s)
    (p : PrimeSpectrum 𝒮) (hp : (componentIdeal (T := 𝒮) H D).radical = p.asIdeal)
    (hfin : localLength (M := 𝒮 ⧸ componentIdeal (T := 𝒮) H D) p < ⊤)
    {x : 𝒮} (hx : x ∈ p.asIdeal) :
    x ^ (localLength (M := 𝒮 ⧸ componentIdeal (T := 𝒮) H D) p).toNat ∈ componentIdeal (T := 𝒮) H D := by
  let U := p.asIdeal.primeCompl
  let L := Localization.AtPrime p.asIdeal
  let F := componentIdeal (T := 𝒮) H D
  let E := atPrimeIdeal p F
  have he : Module.length L (L ⧸ E) = Module.length (L ⧸ E) (L ⧸ E) :=
    Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
  rw [localLength_quotient, he] at hfin ⊢
  let f : 𝒮 →+* L ⧸ E := (Ideal.Quotient.mk E).comp (algebraMap 𝒮 L)
  have hnil : IsNilpotent (f x) := by
    obtain ⟨a, ha⟩ := (hp.symm ▸ hx : x ∈ F.radical)
    refine ⟨a, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have hz := pow_eq_zero_of_length (f x) hnil hfin
  rw [← map_pow] at hz
  have hmem : x ^ (Module.length (L ⧸ E) (L ⧸ E)).toNat ∈ E.comap (algebraMap 𝒮 L) :=
    (Ideal.Quotient.eq_zero_iff_mem (I := E)).mp hz
  have hdis : Disjoint (U : Set 𝒮) (F : Set 𝒮) := Set.disjoint_left.mpr fun y hy hyF =>
    hy (hp ▸ Ideal.le_radical hyF)
  change _ ∈ (F.map (algebraMap 𝒮 L)).under 𝒮 at hmem
  rwa [IsLocalization.under_map_of_isPrimary_disjoint U L (component_primary hs hD) hdis] at hmem

end Components

private theorem quotientDegreeSum {H : Ideal 𝒮} (hH : H.IsHomogeneous grading)
    {l : ℕ} (hl : 0 < l) (hdim : ringKrullDim (𝒮 ⧸ H) = (l : WithBot ℕ∞)) :
    ∃ (T : Finset (PrimeSpectrum 𝒮)) (q : PrimeSpectrum 𝒮 → Polynomial ℚ),
      (∀ p, p ∈ T ↔ H ≤ p.asIdeal ∧ ringKrullDim (𝒮 ⧸ p.asIdeal) = (l : WithBot ℕ∞)) ∧
      (∀ p ∈ T, localLength (M := 𝒮 ⧸ H) p < ⊤ ∧
        EventuallyPolynomial
          (Specs.JointGeometry.GEO02.C04_05_Dimension.standardFieldHilbertFunction p.asIdeal)
          (q p) ∧
        ∃ a : ℕ, 0 < a ∧ GEO02.Multiplicity.multiplicityAt l (q p) = (a : ℚ)) ∧
      (degree (Ideal.Quotient.mkₐ K H) : ℚ) =
        ∑ p ∈ T, ((localLength (M := 𝒮 ⧸ H) p).toNat : ℚ) *
          GEO02.Multiplicity.multiplicityAt l (q p) := by
  obtain ⟨P, e, T, q, hP, hPne, hPd, _, hPe, hT, hq, hsum⟩ :=
    GEO02.Multiplicity.hilbertMultiplicity
      (standardGrading K n) (quotientGrading H hH)
      (GEO02.GradedPieces.polynomialGrading_connected K (n + 1))
      (fun _ => rfl) l hl (by rwa [Module.supportDim_quotient_eq_ringKrullDim])
  have heq : HasHilbertMultiplicity (hilbertFunction (Ideal.Quotient.mkₐ K H)) l (e : ℚ) :=
    ⟨hl, P, eventuallyNat (hilbertFunction_quotientGrading H hH) hP, hPd, hPne, by
      rw [Polynomial.leadingCoeff, hPd]
      exact hPe.symm⟩
  have hd : degree (Ideal.Quotient.mkₐ K H) = e :=
    (degree_eq_hilbertMultiplicity _ hl hdim).trans (hilbertMultiplicity_eq heq)
  refine ⟨T, q, fun p => ?_, fun p hp => (hq p hp).2, ?_⟩
  · rw [hT]
    change (p ∈ Module.support 𝒮 (𝒮 ⧸ H) ∧ _) ↔ _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, PrimeSpectrum.mem_zeroLocus]
    rfl
  · rw [hd, ← hPe, hsum]

open private dimension_of_minimal_primes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Purity
open private eventuallyPolynomial_unique from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Multiplicity

section Accounting

variable {H : Ideal (S K n)}
variable {s : Finset (Ideal ((S K n) ⧸ H))}

private theorem spec_coheight (p : PrimeSpectrum 𝒮) :
    (Order.coheight p : WithBot ℕ∞) = ringKrullDim (𝒮 ⧸ p.asIdeal) := by
  rw [Order.coheight_eq_krullDim_Ici, ringKrullDim_quotient]
  rfl

private theorem minimal_of_top_dimension {l : ℕ}
    (h : ∀ p : Ideal 𝒮, p ∈ (Ideal.minimalPrimes H) → ringKrullDim (𝒮 ⧸ p) = (l : WithBot ℕ∞))
    (p : PrimeSpectrum 𝒮) (hp : H ≤ p.asIdeal)
    (hd : ringKrullDim (𝒮 ⧸ p.asIdeal) = (l : WithBot ℕ∞)) :
    p.asIdeal ∈ (Ideal.minimalPrimes H) := by
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le hp
  by_cases he : q = p.asIdeal
  · exact he ▸ hq
  let z : PrimeSpectrum 𝒮 := ⟨q, hq.isPrime⟩
  have hz : z < p := lt_of_le_of_ne hle (fun he' => he (congrArg PrimeSpectrum.asIdeal he'))
  have hc : Order.coheight p = (l : ℕ∞) := WithBot.coe_injective ((spec_coheight p).trans hd)
  have hc' : Order.coheight z = (l : ℕ∞) :=
    WithBot.coe_injective ((spec_coheight z).trans (h q hq))
  have hlt := Order.coheight_strictAnti hz (hc.symm ▸ ENat.natCast_lt_top l)
  rw [hc, hc'] at hlt
  exact (lt_irrefl _ hlt).elim

private theorem selected_dimension (hs : IsDecomposition (K := K) (n := n) H s)
    {u : Finset (Ideal (𝒮 ⧸ H))} (hu : u ⊆ s)
    (hi : ∀ D ∈ u, IsIsolated s D)
    {l : ℕ} (hd : ∀ p : Ideal 𝒮, p ∈ (Ideal.minimalPrimes H) → ringKrullDim (𝒮 ⧸ p) = (l : WithBot ℕ∞))
    (hn : (selectedIdeal (T := 𝒮) H u) ≠ ⊤) :
    ringKrullDim (𝒮 ⧸ selectedIdeal (T := 𝒮) H u) = (l : WithBot ℕ∞) := by
  apply dimension_of_minimal_primes hn
  intro p hp
  obtain ⟨D, hD, hle⟩ := hp.isPrime.inf_le'.mp hp.le
  have hpD := Ideal.isPrime_radical (component_primary hs (hu hD))
  have hDmin : (componentIdeal (T := 𝒮) H D).radical ∈ (Ideal.minimalPrimes H) := by
    rw [component_radical]
    exact (Purity.isolated_iff_minimal hs (hu hD)).mp (hi D hD)
  have hrad := hp.isPrime.radical_le_iff.mpr hle
  have he := hrad.antisymm (hp.2 ⟨hpD, (Finset.inf_le hD).trans Ideal.le_radical⟩ hrad)
  rw [← he]
  exact hd _ hDmin

private theorem selected_degree_sum (hs : IsDecomposition (K := K) (n := n) H s)
    {u : Finset (Ideal (𝒮 ⧸ H))} (hu : u ⊆ s)
    (hi : ∀ D ∈ u, IsIsolated s D)
    {l : ℕ} (hl : 0 < l) (hd : ∀ p : Ideal 𝒮, p ∈ (Ideal.minimalPrimes H) → ringKrullDim (𝒮 ⧸ p) = (l : WithBot ℕ∞))
    (T : Finset (PrimeSpectrum 𝒮)) (q : PrimeSpectrum 𝒮 → Polynomial ℚ)
    (hT : ∀ p, p ∈ T ↔ p.asIdeal ∈ (Ideal.minimalPrimes H))
    (hq : ∀ p ∈ T, EventuallyPolynomial
      (Specs.JointGeometry.GEO02.C04_05_Dimension.standardFieldHilbertFunction p.asIdeal) (q p)) :
    haveI := Classical.propDecidable
    (degree (Ideal.Quotient.mkₐ K (selectedIdeal (T := 𝒮) H u)) : ℚ) =
      ∑ p ∈ T.filter (fun p => selectedIdeal (T := 𝒮) H u ≤ p.asIdeal),
        ((localLength (M := 𝒮 ⧸ H) p).toNat : ℚ) * GEO02.Multiplicity.multiplicityAt l (q p) := by
  classical
  let F := selectedIdeal (T := 𝒮) H u
  by_cases hzero : F = ⊤
  · haveI : Subsingleton (𝒮 ⧸ F) := Ideal.Quotient.subsingleton_iff.mpr hzero
    have hdeg : degree (Ideal.Quotient.mkₐ K F) = 0 := Residual.degree_zero_ring _
    have hfilter : T.filter (fun p => F ≤ p.asIdeal) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ h
      exact p.isPrime.ne_top (top_unique (hzero ▸ h))
    change (degree (Ideal.Quotient.mkₐ K F) : ℚ) = _
    rw [hdeg, hfilter]
    simp
  obtain ⟨Z, v, hZ, hv, hsum⟩ := quotientDegreeSum (selected_homogeneous hs hu) hl
    (selected_dimension hs hu hi hd hzero)
  have hHF : H ≤ F := by rw [← selected_all hs]; exact Finset.inf_mono hu
  have heq : Z = T.filter (fun p => F ≤ p.asIdeal) := by
    ext p
    rw [hZ, Finset.mem_filter, hT]
    exact ⟨fun h => ⟨minimal_of_top_dimension hd p (hHF.trans h.1) h.2, h.1⟩,
      fun h => ⟨h.2, hd _ h.1⟩⟩
  rw [hsum, ← heq]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp (heq ▸ hp)
  have hmin := (hT p).mp hp'.1
  obtain ⟨D, hD, hDp⟩ := (selected_le_minimal hs hu hmin).mp hp'.2
  have hmF := localized_selected hs hu hmin hD hDp
  have hmH := localized_selected hs (fun _ hx => hx) hmin (hu hD) hDp
  rw [selected_all hs] at hmH
  rw [localLength_quotient p (selectedIdeal (T := 𝒮) H u), localLength_quotient p H, hmF, hmH,
    eventuallyPolynomial_unique (hv p hp).2.1 (hq p hp'.1)]

end Accounting

private def doubleQuotientEquiv {T : Type*} [CommRing T] [Algebra K T]
    {H : Ideal T} (D : Ideal (T ⧸ H)) : ((T ⧸ H) ⧸ D) ≃ₐ[K] T ⧸ componentIdeal H D :=
  (Ideal.quotientEquivAlgOfEq K
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective D).symm).trans
      (DoubleQuot.quotQuotEquivQuotOfLEₐ K (le_componentIdeal D))

private theorem doubleQuotientEquiv_mk {T : Type*} [CommRing T] [Algebra K T]
    {H : Ideal T} (D : Ideal (T ⧸ H)) (x : T) :
    doubleQuotientEquiv (K := K) D (Ideal.Quotient.mk D (Ideal.Quotient.mk H x)) =
      Ideal.Quotient.mk (componentIdeal H D) x := rfl

section Cuts

private theorem cut_multiplicity_data {d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (j : Fin G.length) (ha : Admissible d V G) (hj : j.val < n)
    (hproper : cutIdeal G j ≠ ⊤) :
    let H := cutIdeal G j
    let l := n - j.val
    ∃ (T : Finset (PrimeSpectrum 𝒮)) (q : PrimeSpectrum 𝒮 → Polynomial ℚ),
      (∀ p, p ∈ T ↔ p.asIdeal ∈ (Ideal.minimalPrimes H)) ∧
      (∀ p ∈ T, localLength (M := 𝒮 ⧸ H) p < ⊤ ∧
        EventuallyPolynomial
          (Specs.JointGeometry.GEO02.C04_05_Dimension.standardFieldHilbertFunction p.asIdeal)
          (q p) ∧
        ∃ a : ℕ, 0 < a ∧ GEO02.Multiplicity.multiplicityAt l (q p) = (a : ℚ)) ∧
      (degree (Ideal.Quotient.mkₐ K H) : ℚ) =
        ∑ p ∈ T, ((localLength (M := 𝒮 ⧸ H) p).toNat : ℚ) *
          GEO02.Multiplicity.multiplicityAt l (q p) := by
  intro H l
  obtain ⟨T, q, hT, hq, he⟩ := quotientDegreeSum (Purity.cutHomogeneous ha j)
    (Nat.sub_pos_of_lt hj) (Purity.cutDimension ha j hj.le hproper)
  refine ⟨T, q, fun p => ?_, hq, he⟩
  rw [hT]
  exact ⟨fun h => minimal_of_top_dimension (Purity.cutPureMinimal ha j hj.le) p h.1 h.2,
    fun h => ⟨h.le, Purity.cutPureMinimal ha j hj.le _ h⟩⟩

private def infinityComponents {T : Type*} [CommRing T] (x : T) (s : Finset (Ideal T)) :
    Finset (Ideal T) := by
  classical
  exact s.filter (fun D => x ∈ D.radical ∧ IsIsolated s D)

private theorem mem_infinityComponents {T : Type*} [CommRing T] {x : T} {s : Finset (Ideal T)}
    {D : Ideal T} : D ∈ infinityComponents x s ↔ D ∈ s ∧ x ∈ D.radical ∧ IsIsolated s D := by
  classical
  unfold infinityComponents
  exact Finset.mem_filter

private theorem cut_degree_Q {G : List (S K n)} (j : Fin G.length)
    {s : Finset (Ideal (B G j))} :
    k (cutIdeal G j) s =
      degree (Ideal.Quotient.mkₐ K (selectedIdeal (T := 𝒮) (cutIdeal G j)
        (infinityComponents (Ideal.Quotient.mk (cutIdeal G j) (t K n)) s))) := by
  classical
  let H := cutIdeal G j
  let D := Q (Ideal.Quotient.mk H (t K n)) s
  let f : 𝒮 →ₐ[K] (B G j ⧸ D) := (Ideal.Quotient.mkₐ K D).comp (Ideal.Quotient.mkₐ K H)
  let e := doubleQuotientEquiv (K := K) D
  have hf : e.toAlgHom.comp f = Ideal.Quotient.mkₐ K (componentIdeal H D) :=
    AlgHom.ext (doubleQuotientEquiv_mk (K := K) D)
  change degree f = _
  rw [← degree_algEquiv f e, hf]
  apply congrArg (fun F : Ideal 𝒮 => degree (Ideal.Quotient.mkₐ K F))
  unfold selectedIdeal
  rw [← Ideal.comap_finsetInf]
  rfl

theorem powerMemQ : powerMemQType := by
  classical
  intro K _ n d V G ha j hj s hs
  let H := cutIdeal G j
  let tB := Ideal.Quotient.mk H (t K n)
  let u := infinityComponents tB s
  change tB ^ k H s ∈ u.inf id
  rw [Finset.inf_eq_iInf]
  simp only [Ideal.mem_iInf]
  intro D hD
  have hDs := (mem_infinityComponents.mp hD).1
  have hi := (mem_infinityComponents.mp hD).2.2
  let p : PrimeSpectrum (S K n) := ⟨(componentIdeal (T := S K n) H D).radical,
    Ideal.isPrime_radical (component_primary hs hDs)⟩
  have hp : p.asIdeal ∈ (Ideal.minimalPrimes H) := by
    change (componentIdeal (T := S K n) H D).radical ∈ (Ideal.minimalPrimes H)
    rw [component_radical]
    exact (Purity.isolated_iff_minimal hs hDs).mp hi
  have hproper : H ≠ ⊤ := fun he => p.isPrime.ne_top (top_unique (he ▸ hp.le))
  obtain ⟨T, q, hT, hq, _⟩ := cut_multiplicity_data j ha hj hproper
  have hpT := (hT p).mpr hp
  have hu : u ⊆ s := fun _ h => (mem_infinityComponents.mp h).1
  have hdeg := selected_degree_sum hs hu
    (fun _ h => (mem_infinityComponents.mp h).2.2) (Nat.sub_pos_of_lt hj)
    (Purity.cutPureMinimal ha j hj.le) T q hT (fun p hp => (hq p hp).2.1)
  have hk := cut_degree_Q j (s := s)
  change k H s = degree (Ideal.Quotient.mkₐ K (selectedIdeal (T := S K n) H u)) at hk
  have hpF : selectedIdeal (T := S K n) H u ≤ p.asIdeal :=
    (selected_le_minimal hs hu hp).mpr ⟨D, hD, rfl⟩
  have he := localized_selected hs (fun _ hx => hx) hp hDs rfl
  rw [selected_all hs] at he
  have hlocal : localLength (M := S K n ⧸ H) p =
      localLength (M := S K n ⧸ componentIdeal (T := S K n) H D) p := by
    rw [localLength_quotient p H, localLength_quotient p (componentIdeal (T := S K n) H D), he]
  obtain ⟨a, ha₀, hap⟩ := (hq p hpT).2.2
  have hle : (localLength (M := S K n ⧸ H) p).toNat ≤ k H s := by
    have hsum := Finset.single_le_sum
      (s := T.filter (fun p => selectedIdeal (T := S K n) H u ≤ p.asIdeal))
      (f := fun q' => ((localLength (M := S K n ⧸ H) q').toNat : ℚ) *
        GEO02.Multiplicity.multiplicityAt (n - j.val) (q q'))
      (fun q' hq' => by
        obtain ⟨a', _, he'⟩ := (hq q' (Finset.mem_filter.mp hq').1).2.2
        rw [he']
        positivity)
      (Finset.mem_filter.mpr ⟨hpT, hpF⟩)
    rw [← hdeg, ← hk, hap, ← Nat.cast_mul] at hsum
    exact (Nat.le_mul_of_pos_right _ ha₀).trans (by exact_mod_cast hsum)
  have ht : t K n ∈ p.asIdeal := by
    change t K n ∈ (componentIdeal (T := S K n) H D).radical
    rw [component_radical]
    exact (mem_infinityComponents.mp hD).2.1
  have hz := component_local_pow_mem hs hDs p rfl (hlocal ▸ (hq p hpT).1) ht
  rw [← hlocal] at hz
  change (Ideal.Quotient.mk H (t K n)) ^ k H s ∈ D
  rw [← map_pow]
  change (t K n) ^ k H s ∈ componentIdeal (T := S K n) H D
  rw [← Nat.add_sub_of_le hle, pow_add]
  exact Ideal.mul_mem_right _ _ hz

theorem residualDegree : residualDegreeType := by
  classical
  intro K _ n d V G hd ha j hj s hs
  let H := cutIdeal G j
  let tB := Ideal.Quotient.mk H (t K n)
  let u := s.filter (fun D => tB ∉ D.radical)
  let v := infinityComponents tB s
  have hP : selectedIdeal (T := S K n) H u = I G (j.val + 1) := by
    unfold selectedIdeal
    rw [← Ideal.comap_finsetInf]
    exact Purity.cutResidualQuotient G j s hs
  have hQ : k H s = degree (Ideal.Quotient.mkₐ K (selectedIdeal (T := S K n) H v)) :=
    cut_degree_Q j (s := s)
  have hcut := cutDegree hd ha j hj
  change degree (Ideal.Quotient.mkₐ K (I G (j.val + 1))) + k H s =
    d * degree (Ideal.Quotient.mkₐ K (I G j.val))
  have hPdeg := congrArg (fun F : Ideal (S K n) => degree (Ideal.Quotient.mkₐ K F)) hP
  rw [← hcut, ← hPdeg, hQ]
  change degree (Ideal.Quotient.mkₐ K (selectedIdeal H u)) +
    degree (Ideal.Quotient.mkₐ K (selectedIdeal H v)) = degree (Ideal.Quotient.mkₐ K H)
  by_cases hproper : H = ⊤
  · have hzero {w : Finset (Ideal (B G j))} (hw : w ⊆ s) :
        Subsingleton (S K n ⧸ selectedIdeal (T := S K n) H w) :=
      Ideal.Quotient.subsingleton_iff.mpr
        (top_unique (hproper ▸ ((selected_all hs).symm.trans_le (Finset.inf_mono hw))))
    haveI := hzero (Finset.filter_subset _ _ : u ⊆ s)
    haveI := hzero (show v ⊆ s from fun _ h => (mem_infinityComponents.mp h).1)
    haveI : Subsingleton (S K n ⧸ H) := Ideal.Quotient.subsingleton_iff.mpr hproper
    simp only [Residual.degree_zero_ring, Nat.zero_add]
  obtain ⟨T, q, hT, hq, he⟩ := cut_multiplicity_data j ha hj hproper
  have hu : u ⊆ s := Finset.filter_subset _ _
  have hv : v ⊆ s := fun _ h => (mem_infinityComponents.mp h).1
  have hpu := selected_degree_sum hs hu (fun D hD => by
      by_contra hn
      exact (Finset.mem_filter.mp hD).2
        (Purity.embeddedRadicalOnHyperplane ha j hs (hu hD) hn))
    (Nat.sub_pos_of_lt hj) (Purity.cutPureMinimal ha j hj.le) T q hT
    (fun p hp => (hq p hp).2.1)
  have hpv := selected_degree_sum hs hv (fun _ hD => (mem_infinityComponents.mp hD).2.2)
    (Nat.sub_pos_of_lt hj) (Purity.cutPureMinimal ha j hj.le) T q hT
    (fun p hp => (hq p hp).2.1)
  have hpart : T.filter (fun p => selectedIdeal (T := S K n) H v ≤ p.asIdeal) =
      T.filter (fun p => ¬ selectedIdeal (T := S K n) H u ≤ p.asIdeal) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hmin := (hT p).mp hp
    obtain ⟨D, hD, hDp⟩ := component_at_minimal hs hmin
    have hsel (w : Finset (Ideal (B G j))) (hw : w ⊆ s) :
        selectedIdeal (T := S K n) H w ≤ p.asIdeal ↔ D ∈ w := by
      rw [selected_le_minimal hs hw hmin]
      exact ⟨fun ⟨E, hE, he⟩ => (component_eq_of_radical_eq hs (hw hE) hD
        (he.trans hDp.symm)) ▸ hE, fun h => ⟨D, h, hDp⟩⟩
    have hIso : IsIsolated s D := by
      apply (Purity.isolated_iff_minimal hs hD).mpr
      change componentIdeal H D.radical ∈ Ideal.minimalPrimes H
      rw [← component_radical, hDp]
      exact hmin
    rw [hsel v hv, hsel u hu]
    simp [v, u, mem_infinityComponents, hD, hIso]
  apply (Nat.cast_injective (R := ℚ))
  rw [Nat.cast_add, hpu, hpv, hpart, he]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

end Cuts

end

end JointGeometry.Accounting
