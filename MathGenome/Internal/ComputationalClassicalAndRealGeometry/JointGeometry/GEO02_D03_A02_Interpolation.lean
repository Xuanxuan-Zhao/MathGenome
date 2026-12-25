import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Multiplicity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Interpolation

namespace JointGeometry.GEO02.Interpolation

open _root_.Specs.JointGeometry.Residual
open _root_.Specs.JointGeometry.GEO02.Interpolation (quotientMap ChartLocalization)
open MvPolynomial

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev chartMap := @_root_.Specs.JointGeometry.GEO02.Interpolation.chartMap
abbrev chart := @_root_.Specs.JointGeometry.GEO02.Interpolation.chart
abbrev quotientPiece := @_root_.Specs.JointGeometry.GEO02.Interpolation.quotientPiece
abbrev fraction := @_root_.Specs.JointGeometry.GEO02.Interpolation.fraction
abbrev layer := @_root_.Specs.JointGeometry.GEO02.Interpolation.layer

variable {K : Type*} [Field K] {n : ℕ} {H : Ideal (S K n)} {u : S K n}

private abbrev locMap (H : Ideal (S K n)) (u : S K n) :
    S K n ⧸ H →ₐ[K] ChartLocalization H u :=
  IsScalarTower.toAlgHom K _ _

private abbrev invParameter (H : Ideal (S K n)) (u : S K n) : ChartLocalization H u :=
  IsLocalization.Away.invSelf (quotientMap H u)

private theorem parameter_mul_inv :
    locMap H u (quotientMap H u) * invParameter H u = 1 :=
  IsLocalization.Away.mul_invSelf _

private theorem aeval_homogeneous_mul {A : Type*} [CommRing A] [Algebra K A]
    {p : S K n} {j : ℕ} (hp : p.IsHomogeneous j) (x : Fin (n + 1) → A) (z : A) :
    aeval (fun i => x i * z) p = aeval x p * z ^ j := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [aeval_monomial, mul_pow, Finsupp.prod_mul, ← mul_assoc]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hd]

theorem chartMap_homogeneous {p : S K n} {j : ℕ} (hp : p.IsHomogeneous j) :
    chartMap H u p = fraction H u j (quotientMap H p) := by
  have he : aeval (fun i => locMap H u (quotientMap H (X i))) =
      (locMap H u).comp (quotientMap H) := by
    ext i
    simp
  change aeval (fun i => locMap H u (quotientMap H (X i)) * invParameter H u) p = _
  rw [aeval_homogeneous_mul hp, he]
  rfl

theorem layer_eq_map (H : Ideal (S K n)) (u : S K n) (j : ℕ) :
    layer H u j = (degreePiece K n j).map (chartMap H u).toLinearMap := by
  ext z
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, chartMap_homogeneous hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨quotientMap H p, ⟨p, hp, rfl⟩, (chartMap_homogeneous hp).symm⟩

theorem degreeZero : _root_.Specs.JointGeometry.GEO02.Interpolation.degreeZeroType := by
  intro K _ n H u hu
  change (⨆ j : ℕ, layer H u j) = (chart H u).toSubmodule
  apply le_antisymm
  · apply iSup_le
    intro j
    rw [layer_eq_map]
    rintro z ⟨p, hp, rfl⟩
    exact ⟨p, rfl⟩
  · rintro z ⟨p, rfl⟩
    rw [← sum_homogeneousComponent (φ := p), map_sum]
    apply Submodule.sum_mem
    intro j hj
    apply (le_iSup (layer H u) j)
    rw [layer_eq_map]
    exact ⟨homogeneousComponent j p, homogeneousComponent_mem j p, rfl⟩

theorem fractionInjective :
    _root_.Specs.JointGeometry.GEO02.Interpolation.fractionInjectiveType := by
  intro K _ n H u hu j
  have hreg : IsRegular (quotientMap H u) :=
    ⟨hu, by
      change Function.Injective (fun q => q * quotientMap H u)
      simpa only [mul_comm] using hu⟩
  have hloc : Function.Injective (locMap H u) := by
    apply IsLocalization.injectiveₛ (M := Submonoid.powers (quotientMap H u))
    rintro _ ⟨d, rfl⟩
    exact hreg.pow d
  intro a b hab
  apply hloc
  have hpower :
      locMap H u (quotientMap H u) ^ j * invParameter H u ^ j = 1 := by
    rw [← mul_pow, parameter_mul_inv, one_pow]
  have e := congrArg (locMap H u (quotientMap H u) ^ j * ·) hab
  change _ * (locMap H u a * invParameter H u ^ j) =
    _ * (locMap H u b * invParameter H u ^ j) at e
  simpa only [mul_left_comm, hpower, mul_one] using e

private theorem layer_pow (j : ℕ) : layer H u j = layer H u 1 ^ j := by
  rw [layer_eq_map, layer_eq_map]
  change (homogeneousSubmodule _ _ j).map _ = ((homogeneousSubmodule _ _ 1).map _) ^ j
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow]

set_option maxHeartbeats 800000 in
theorem layer_mono (hu : u.IsHomogeneous 1) : Monotone (layer H u) := by
  apply monotone_nat_of_le_succ
  intro j
  have hmem : (1 : ChartLocalization H u) ∈ layer H u 1 := by
    rw [layer_eq_map]
    refine ⟨u, hu, ?_⟩
    rw [AlgHom.toLinearMap_apply, chartMap_homogeneous hu]
    change locMap H u (quotientMap H u) * invParameter H u ^ 1 = 1
    rw [pow_one, parameter_mul_inv]
  calc
    layer H u j = layer H u j * 1 := (mul_one _).symm
    _ ≤ layer H u j * layer H u 1 :=
      Submodule.mul_le.mpr fun a ha b hb =>
        Submodule.mul_mem_mul ha ((Submodule.one_le.mpr hmem) hb)
    _ = layer H u (j + 1) := by rw [layer_pow j, layer_pow (j + 1), pow_succ]

theorem layerStable : _root_.Specs.JointGeometry.GEO02.Interpolation.layerStableType := by
  intro K _ n H u hu j hj
  change layer H u j = layer H u (j + 1) at hj
  change layer H u j = (chart H u).toSubmodule
  have hrec (i : ℕ) : layer H u (i + 1) = layer H u i * layer H u 1 := by
    rw [layer_pow (i + 1), layer_pow i, pow_succ]
  have hstay (i : ℕ) (hi : j ≤ i) : layer H u i = layer H u j := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [hrec, ih, ← hrec, ← hj]
  rw [show (chart H u).toSubmodule = ⨆ i : ℕ, layer H u i from (degreeZero H u hu).symm]
  apply le_antisymm (le_iSup _ j)
  apply iSup_le
  intro i
  rcases le_total i j with hi | hi
  · exact layer_mono hu hi
  · exact (hstay i hi).le

private theorem chartMap_one (hu : u.IsHomogeneous 1) : chartMap H u u = 1 := by
  rw [chartMap_homogeneous hu]
  change locMap H u (quotientMap H u) * invParameter H u ^ 1 = 1
  rw [pow_one, parameter_mul_inv]

private theorem chartMap_eq_zero_of_mem
    (hH : H.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K)) {p : S K n} (hp : p ∈ H) :
    chartMap H u p = 0 := by
  rw [← sum_homogeneousComponent (φ := p), map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hj := MvPolynomial.homogeneousComponent_mem_of_mem hH hp j
  rw [chartMap_homogeneous (homogeneousComponent_mem j p)]
  have hz : quotientMap H (homogeneousComponent j p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
  rw [hz, map_zero]

private def pointEvaluation (x : Fin (n + 1) → K) (hx : eval x u = 1)
    (hH : ∀ p ∈ H, eval x p = 0) : chart H u →ₐ[K] K := by
  let e := Ideal.Quotient.liftₐ H (aeval x) hH
  have he : e (quotientMap H u) = 1 := hx
  have hunit : IsUnit (e (quotientMap H u)) := he ▸ isUnit_one
  let E : ChartLocalization H u →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom (quotientMap H u) (f := e) hunit
  exact E.comp (chart H u).val

private theorem pointEvaluation_apply (x : Fin (n + 1) → K) (hx : eval x u = 1)
    (hH : ∀ p ∈ H, eval x p = 0) (p : S K n) :
    pointEvaluation x hx hH ((chartMap H u).rangeRestrict p) = eval x p := by
  let e := Ideal.Quotient.liftₐ H (aeval x) hH
  have he : e (quotientMap H u) = 1 := hx
  have hunit : IsUnit (e (quotientMap H u)) := he ▸ isUnit_one
  let E : ChartLocalization H u →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom (quotientMap H u) (f := e) hunit
  have hE (a : S K n ⧸ H) : E (locMap H u a) = e a :=
    IsLocalization.Away.lift_eq _ hunit a
  have hInv : E (invParameter H u) = 1 := by
    have h := congrArg E (parameter_mul_inv (H := H) (u := u))
    rw [map_mul, hE, he, one_mul, map_one] at h
    exact h
  have hcomp : E.comp (chartMap H u) = aeval x := by
    ext i
    change E (chartMap H u (X i)) = aeval x (X i)
    rw [chartMap_homogeneous (isHomogeneous_X K i)]
    change E (locMap H u (quotientMap H (X i)) * invParameter H u ^ 1) = _
    rw [pow_one, map_mul, hE, hInv, mul_one]
    rfl
  exact DFunLike.congr_fun hcomp p

theorem chartPoints : _root_.Specs.JointGeometry.GEO02.Interpolation.chartPointsType := by
  intro K _ n H u hH hu
  let coord (φ : chart H u →ₐ[K] K) (i : Fin (n + 1)) :=
    φ ((chartMap H u).rangeRestrict (X i))
  have hval (φ : chart H u →ₐ[K] K) (p : S K n) :
      φ ((chartMap H u).rangeRestrict p) = eval (coord φ) p := by
    exact DFunLike.congr_fun (aeval_unique (φ.comp (chartMap H u).rangeRestrict)) p
  have hvalH (φ : chart H u →ₐ[K] K) (p : S K n) (hp : p ∈ H) :
      eval (coord φ) p = 0 := by
    rw [← hval]
    have h : (chartMap H u).rangeRestrict p = 0 :=
      Subtype.ext (chartMap_eq_zero_of_mem hH hp)
    exact (congrArg φ h).trans (map_zero φ)
  have hvalu (φ : chart H u →ₐ[K] K) : eval (coord φ) u = 1 := by
    rw [← hval]
    have h : (chartMap H u).rangeRestrict u = 1 := Subtype.ext (chartMap_one hu)
    exact (congrArg φ h).trans (map_one φ)
  refine ⟨{
    toFun φ := ⟨coord φ, hvalu φ, hvalH φ⟩
    invFun x := pointEvaluation x.val x.property.1 x.property.2
    left_inv := ?_
    right_inv := ?_ }, hval⟩
  · intro φ
    apply AlgHom.ext
    rintro ⟨z, p, rfl⟩
    exact (pointEvaluation_apply _ _ _ p).trans (hval φ p).symm
  · intro x
    apply Subtype.ext
    funext i
    exact (pointEvaluation_apply _ _ _ (X i)).trans (eval_X i)


private theorem quotientPiece_eq (j : ℕ) :
    quotientPiece H j = Specs.JointGeometry.GEO02.GradedPieces.idealQuotientPiece H j := by
  change quotientPiece H j = (Specs.JointGeometry.GEO02.GradedPieces.polynomialPiece
    K (n + 1) (j : ℤ)).map _
  rw [Specs.JointGeometry.GEO02.GradedPieces.polynomialPiece,
    ite_eq_right (by omega), Int.toNat_natCast]
  rfl

private theorem eventualMultiplicity
    (hH : H.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    (hdim : ringKrullDim (S K n ⧸ H) = (1 : WithBot ℕ∞)) :
    ∃ N : ℕ, 0 < degree (quotientMap H) ∧
      ∀ j ≥ N, Module.finrank K (quotientPiece H j) = degree (quotientMap H) := by
  let G := GradedPieces.polynomialGrading K (n + 1)
  let U := GradedPieces.idealQuotientGrading G (fun _ => rfl) H
    (fun j _ hp => MvPolynomial.homogeneousComponent_mem_of_mem hH hp j)
  have hs : Module.supportDim (S K n) (S K n ⧸ H) = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [Module.supportDim_quotient_eq_ringKrullDim]
    simpa using hdim
  obtain ⟨P, e, _, _, ⟨J, hJ⟩, hP, hdeg, he, hcoef, _⟩ :=
    Multiplicity.hilbertMultiplicity G U (GradedPieces.polynomialGrading_connected K (n + 1))
      (fun _ => rfl) 1 (by decide) hs
  have hPdeg : P.natDegree = 0 := by omega
  have hPe : P.coeff 0 = (e : ℚ) := by
    simpa [Multiplicity.multiplicityAt,
      Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt] using hcoef
  have hconst : P = Polynomial.C (e : ℚ) :=
    (Polynomial.eq_C_of_natDegree_eq_zero hPdeg).trans (congrArg Polynomial.C hPe)
  have hj (j : ℕ) (h : J.toNat ≤ j) :
      Module.finrank K (quotientPiece H j) = e := by
    have h' : J ≤ (j : ℤ) := by omega
    have hv := hJ (j : ℤ) h'
    change (((Module.finrank K
      (Specs.JointGeometry.GEO02.GradedPieces.idealQuotientPiece H (j : ℤ)) : ℤ) : ℚ)) =
        P.eval ((j : ℤ) : ℚ) at hv
    rw [← quotientPiece_eq, hconst, Polynomial.eval_C] at hv
    exact_mod_cast hv
  have hex : ∃ a : ℕ, HasHilbertMultiplicity (hilbertFunction (quotientMap H)) 1 (a : ℚ) := by
    refine ⟨e, by decide, P, ⟨J.toNat, ?_⟩, hdeg, hP, ?_⟩
    · intro j hj'
      change (Module.finrank K (quotientPiece H j) : ℚ) = _
      rw [hj j hj', hconst, Polynomial.eval_C]
    · rw [hconst, Polynomial.leadingCoeff_C]
      simp
  have hdegT : degree (quotientMap H) = e := by
    classical
    unfold degree
    let hd : ∃ l : ℕ, 0 < l ∧ ringKrullDim (S K n ⧸ H) = (l : WithBot ℕ∞) :=
      ⟨1, by decide, by simpa using hdim⟩
    rw [dite_eq_left hd]
    have hl : hd.choose = 1 := by
      have hsame := hd.choose_spec.2.symm.trans hdim
      norm_cast at hsame
    rw [hl]
    unfold hilbertMultiplicity
    rw [dite_eq_left hex]
    obtain ⟨_, Q, ⟨N, hN⟩, hQdeg, _, hQcoef⟩ := hex.choose_spec
    have hQdeg' : Q.natDegree = 0 := by omega
    have hc := hN (max N J.toNat) (le_max_left _ _)
    change (Module.finrank K (quotientPiece H (max N J.toNat)) : ℚ) = _ at hc
    rw [hj _ (le_max_right _ _), Polynomial.eq_C_of_natDegree_eq_zero hQdeg',
      Polynomial.eval_C] at hc
    have hQc : Q.leadingCoeff = Q.coeff 0 := by
      rw [← Polynomial.coeff_natDegree, hQdeg']
    rw [hQc, ← hc] at hQcoef
    exact_mod_cast (show (hex.choose : ℚ) = (e : ℚ) from by simpa using hQcoef)
  exact ⟨J.toNat, hdegT ▸ he, fun j h => (hj j h).trans hdegT.symm⟩

private theorem layerFinite (j : ℕ) : Module.Finite K (layer H u j) := by
  have hfinite : Module.Finite K (quotientPiece H j) := by
    rw [quotientPiece_eq]
    exact GradedPieces.idealQuotientPiece_finite H j
  exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp hfinite).map (fraction H u j))

theorem interpolation : _root_.Specs.JointGeometry.GEO02.Interpolation.interpolationType := by
  intro K _ n H u hH hdim hu hreg
  let m := degree (quotientMap H)
  change 0 < m ∧ Module.Finite K (chart H u) ∧ Module.finrank K (chart H u) = m ∧
    ∀ j ≥ m - 1, layer H u j = (chart H u).toSubmodule
  obtain ⟨N, hm, hN⟩ := eventualMultiplicity hH hdim
  have hrank (j : ℕ) : Module.finrank K (layer H u j) = Module.finrank K (quotientPiece H j) :=
    (Submodule.equivMapOfInjective (fraction H u j) (fractionInjective H u hreg j)
      (quotientPiece H j)).finrank_eq.symm
  have hstab : layer H u N = layer H u (N + 1) := by
    let := layerFinite (H := H) (u := u) (N + 1)
    apply Submodule.eq_of_le_of_finrank_eq (layer_mono hu (by omega))
    rw [hrank, hrank, hN N le_rfl, hN (N + 1) (by omega)]
  have hfull := layerStable H u hu N hstab
  have hfull' : layer H u N = (chart H u).toSubmodule := hfull
  have hfinite : Module.Finite K (chart H u).toSubmodule :=
    hfull' ▸ layerFinite N
  have hrankC : Module.finrank K (chart H u).toSubmodule = m := by
    rw [← hfull', hrank, hN N le_rfl]
  refine ⟨hm, hfinite, hrankC, fun j hj => ?_⟩
  have hsub (i : ℕ) : layer H u i ≤ (chart H u).toSubmodule := by
    have h := le_iSup (layer H u) i
    rw [show (⨆ i : ℕ, layer H u i) = (chart H u).toSubmodule from degreeZero H u hu] at h
    exact h
  have hbase : 0 < Module.finrank K (layer H u 0) := by
    have hpos : 0 < Module.finrank K (chart H u).toSubmodule := hrankC.symm ▸ hm
    have : Nontrivial (chart H u) := Module.nontrivial_of_finrank_pos hpos
    have : Nontrivial (ChartLocalization H u) :=
      Function.Injective.nontrivial (f := (chart H u).val) Subtype.val_injective
    have h1 : (1 : ChartLocalization H u) ∈ layer H u 0 := by
      rw [layer_eq_map]
      exact ⟨1, isHomogeneous_one _ _, map_one (chartMap H u)⟩
    have : Nontrivial (layer H u 0) :=
      ⟨⟨⟨1, h1⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    let := layerFinite (H := H) (u := u) 0
    exact Module.finrank_pos
  have hgrowth (i : ℕ) : layer H u i ≠ (chart H u).toSubmodule →
      i + 1 ≤ Module.finrank K (layer H u i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi
      have hs : layer H u i < layer H u (i + 1) :=
        lt_of_le_of_ne (layer_mono hu (by omega)) (fun he => hi (he.symm.trans (layerStable H u hu i he)))
      have hprev : layer H u i ≠ (chart H u).toSubmodule := fun he =>
        hi (le_antisymm (hsub _) (he ▸ hs.le))
      let := layerFinite (H := H) (u := u) (i + 1)
      have hf := Submodule.finrank_lt_finrank_of_lt hs
      have hp := ih hprev
      omega
  by_contra hne
  let := hfinite
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hsub j) hne)
  rw [hrankC] at hlt
  have hl := hgrowth j hne
  omega


end
end JointGeometry.GEO02.Interpolation
