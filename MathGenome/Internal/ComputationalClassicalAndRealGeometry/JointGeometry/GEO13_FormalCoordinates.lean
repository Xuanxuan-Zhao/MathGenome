import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FormalCoordinates
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings

namespace JointGeometry.FormalCoordinates

open IsLocalRing

noncomputable section

theorem originIdeal_eq_idealOfVars (d : ℕ) :
    originIdeal d = MvPolynomial.idealOfVars (Fin d) ℝ := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars (Fin d) ℝ), MvPolynomial.mem_pow_idealOfVars_iff']
  change p.coeff 0 = 0 ↔ _
  constructor
  · intro hp m hm
    have hm' : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (Nat.lt_one_iff.mp hm)
    simpa [hm'] using hp
  · intro h
    exact h 0 (by simp)

private abbrev variablesIdeal (d : ℕ) := MvPolynomial.idealOfVars (Fin d) ℝ

private def jetEquiv (d n : ℕ) :
    (PolynomialRing d ⧸ variablesIdeal d ^ n) ≃ₐ[PolynomialRing d]
      (OriginLocalRing d ⧸ maximalIdeal (OriginLocalRing d) ^ n) :=
  (Ideal.quotientEquivAlgOfEq _ (congrArg (· ^ n) (originIdeal_eq_idealOfVars d).symm)).trans
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow (originIdeal d) (OriginLocalRing d) n)

private theorem jetEquiv_mk (d n : ℕ) (p : PolynomialRing d) :
    jetEquiv d n (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (algebraMap (PolynomialRing d) (OriginLocalRing d) p) := by
  simp [jetEquiv]

private theorem jetEquiv_factor (d : ℕ) {m n : ℕ} (h : m ≤ n)
    (p : PolynomialRing d ⧸ variablesIdeal d ^ n) :
    Ideal.Quotient.factorPow _ h (jetEquiv d n p) =
      jetEquiv d m (Ideal.Quotient.factorPow _ h p) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  simp only [jetEquiv_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private theorem eval_factor {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  simpa only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
    using AdicCompletion.Ideal.mk_eq_mk I h s

private def completionJet (d n : ℕ) :
    AdicCompletion (variablesIdeal d) (PolynomialRing d) →ₐ[PolynomialRing d]
      (OriginLocalRing d ⧸ maximalIdeal (OriginLocalRing d) ^ n) :=
  (jetEquiv d n).toAlgHom.comp (AdicCompletion.evalₐ (variablesIdeal d) n)

private theorem completionJet_compatible (d : ℕ) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ (PolynomialRing d) (Ideal.pow_le_pow_right h)).comp
      (completionJet d n) = completionJet d m :=
  AlgHom.ext fun x ↦ (jetEquiv_factor d h _).trans
    (congrArg (jetEquiv d _) (eval_factor (variablesIdeal d) h x))

private def completionMap (d : ℕ) :
    AdicCompletion (variablesIdeal d) (PolynomialRing d) →ₐ[PolynomialRing d]
      CompletedOriginRing d :=
  AdicCompletion.liftAlgHom (maximalIdeal (OriginLocalRing d))
    (completionJet d) (completionJet_compatible d)

private theorem completionMap_eval (d n : ℕ)
    (x : AdicCompletion (variablesIdeal d) (PolynomialRing d)) :
    AdicCompletion.evalₐ (maximalIdeal (OriginLocalRing d)) n (completionMap d x) =
      jetEquiv d n (AdicCompletion.evalₐ (variablesIdeal d) n x) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ (completionJet_compatible d) n x

private def completionMapEquiv (d : ℕ) :
    AdicCompletion (variablesIdeal d) (PolynomialRing d) ≃ₐ[PolynomialRing d]
      CompletedOriginRing d := by
  let I := variablesIdeal d
  let M := maximalIdeal (OriginLocalRing d)
  apply AlgEquiv.ofBijective (completionMap d)
  constructor
  · intro x y hxy
    apply AdicCompletion.ext_evalₐ
    intro n
    apply (jetEquiv d n).injective
    rw [← completionMap_eval, ← completionMap_eval, hxy]
  · intro y
    let g (n : ℕ) : CompletedOriginRing d →+* PolynomialRing d ⧸ I ^ n :=
      (jetEquiv d n).symm.toRingEquiv.toRingHom.comp (AdicCompletion.evalₐ M n).toRingHom
    have hg {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (g n) = g m := by
      ext x : 1
      apply (jetEquiv d m).injective
      change jetEquiv d m (Ideal.Quotient.factorPow I h
        ((jetEquiv d n).symm (AdicCompletion.evalₐ M n x))) =
        jetEquiv d m ((jetEquiv d m).symm (AdicCompletion.evalₐ M m x))
      rw [← jetEquiv_factor, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, eval_factor]
    refine ⟨AdicCompletion.liftRingHom I g hg y, AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
    rw [completionMap_eval, AdicCompletion.evalₐ_liftRingHom]
    exact (jetEquiv d n).apply_symm_apply _

/-- The canonical series-to-completion isomorphism at the origin. -/
def seriesEquiv (d : ℕ) : SeriesRing d ≃ₐ[ℝ] CompletedOriginRing d :=
  ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) ℝ).trans
    (completionMapEquiv d)).restrictScalars ℝ

private theorem seriesEquiv_polynomial (d : ℕ) (p : PolynomialRing d) :
    seriesEquiv d (p : SeriesRing d) =
      algebraMap (OriginLocalRing d) (CompletedOriginRing d)
        (algebraMap (PolynomialRing d) (OriginLocalRing d) p) := by
  change completionMap d (MvPowerSeries.toAdicCompletion (Fin d) ℝ p) = _
  rw [MvPowerSeries.toAdicCompletion_coe]
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [completionMap_eval, AdicCompletion.evalₐ_of, jetEquiv_mk,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  rfl

private theorem seriesEquiv_variable (d : ℕ) (i : Fin d) :
    seriesEquiv d (MvPowerSeries.X i) =
      algebraMap (OriginLocalRing d) (CompletedOriginRing d)
        (algebraMap (PolynomialRing d) (OriginLocalRing d) (MvPolynomial.X i)) := by
  simpa only [MvPolynomial.coe_X] using seriesEquiv_polynomial d (MvPolynomial.X i)

theorem completionAtOrigin : Specs.completionAtOriginType := by
  intro d
  refine ⟨seriesEquiv d, fun f n ↦ ?_, seriesEquiv_variable d⟩
  · change AdicCompletion.evalₐ _ n
        (completionMap d (MvPowerSeries.toAdicCompletion (Fin d) ℝ f)) = _
    simp only [completionMap_eval, MvPowerSeries.toAdicCompletion]
    exact jetEquiv_mk d n _

private theorem seriesMaximalIdeal (d : ℕ) :
    maximalIdeal (SeriesRing d) = Ideal.span (Set.range (MvPowerSeries.X (R := ℝ) (σ := Fin d))) := by
  let e := (seriesEquiv d).toRingEquiv
  apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
  change Ideal.map e.toRingHom (maximalIdeal (SeriesRing d)) =
    Ideal.map e.toRingHom (Ideal.span (Set.range MvPowerSeries.X))
  have hm : Ideal.map e.toRingHom (maximalIdeal (SeriesRing d)) =
      maximalIdeal (CompletedOriginRing d) := IsLocalRing.map_ringEquiv_maximalIdeal e
  rw [hm, AdicCompletion.maximalIdeal_eq_map]
  let f := algebraMap (OriginLocalRing d) (CompletedOriginRing d)
  change Ideal.map f (maximalIdeal (OriginLocalRing d)) = _
  rw [show Ideal.map f (maximalIdeal (OriginLocalRing d)) = _ from
    congrArg (Ideal.map f) (Localization.AtPrime.map_eq_maximalIdeal (I := originIdeal d)).symm]
  rw [congrArg (fun J : Ideal (PolynomialRing d) =>
    Ideal.map (algebraMap (PolynomialRing d) (OriginLocalRing d)) J) (originIdeal_eq_idealOfVars d)]
  rw [Ideal.map_map, MvPolynomial.idealOfVars,
    Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
  congr 2
  funext i
  exact (seriesEquiv_variable d i).symm

private theorem seriesDimensionLower (d : ℕ) : (d : WithBot ℕ∞) ≤ ringKrullDim (SeriesRing d) := by
  induction d with
  | zero =>
      rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) ℝ).toRingEquiv]
      simp [ringKrullDim_eq_zero_of_field]
  | succ d ih =>
      rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv ℝ d).toRingEquiv]
      simpa only [Nat.cast_succ] using
        (add_le_add_left ih 1).trans (ringKrullDim_succ_le_ringKrullDim_powerseries (R := SeriesRing d))

theorem regularSeries : Specs.regularSeriesType := by
  intro d
  have hspan := seriesMaximalIdeal d
  have hcard : (Set.range (MvPowerSeries.X (R := ℝ) (σ := Fin d))).encard ≤ d := by
    simpa using Set.encard_image_le (MvPowerSeries.X (R := ℝ) (σ := Fin d)) Set.univ
  have hrank : ((maximalIdeal (SeriesRing d)).spanFinrank : WithBot ℕ∞) ≤ d := by
    have h := (Submodule.spanFinrank_span_le_encard (R := SeriesRing d) _).trans hcard
    exact_mod_cast (hspan ▸ h : ((maximalIdeal (SeriesRing d)).spanFinrank : ℕ∞) ≤ d)
  have hreg := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hrank.trans (seriesDimensionLower d))
  exact ⟨le_antisymm (hreg.spanFinrank_maximalIdeal ▸ hrank) (seriesDimensionLower d), hreg, hspan⟩

theorem integrallyClosedSeries : Specs.integrallyClosedSeriesType := by
  intro d
  let A := OriginLocalRing d
  let : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A _ (originIdeal d).primeCompl_le_nonZeroDivisors
  have hA := (GeoVolumeTwo.RegDepth.normal_iff_integrallyClosed A).mpr inferInstance
  have hG := (GeoVolumeTwo.Regrings.excellentConsequences A
    (GeoVolumeTwo.Regrings.excellentFieldAlgebra ℝ A)).2.2
  have hC := GeoVolumeTwo.Regrings.normalCompletion A hG hA
  let : IsDomain (SeriesRing d) := NoZeroDivisors.to_isDomain _
  let : IsNoetherianRing (CompletedOriginRing d) :=
    P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
  let : IsDomain (CompletedOriginRing d) := (seriesEquiv d).toRingEquiv.symm.toMulEquiv.isDomain
  let : IsIntegrallyClosed (CompletedOriginRing d) :=
    (GeoVolumeTwo.RegDepth.normal_iff_integrallyClosed _).mp hC
  exact IsIntegrallyClosed.of_equiv (seriesEquiv d).symm.toRingEquiv

end
end JointGeometry.FormalCoordinates
