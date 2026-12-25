import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompletedLift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_NashDimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Completion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Normalization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

namespace JointGeometry.CompletedLift

open IsLocalRing
open AdicCompletion (evalₐ evalₐ_of factor_eval_eq_evalₐ)
open Specs.GEO13_ChartTaylor Specs.GEO13_CompletedLift
open Specs.JointGeometry.RealAffine Specs.JointGeometry.Completion
open CommutativeAlgebraNotes

noncomputable section

/-- Extend a homomorphism through completion by mapping each ideal-power quotient. -/
private theorem extendToCompletion {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℝ R] [Algebra ℝ S] (I : Ideal R) (J : Ideal S) [IsAdicComplete J S]
    (f : R →ₐ[ℝ] S) (hf : I ≤ J.comap f) :
    ∃ F : AdicCompletion I R →ₐ[ℝ] S, ∀ x, F (algebraMap R _ x) = f x := by
  let q (n : ℕ) : (R ⧸ I ^ n) →ₐ[ℝ] S ⧸ J ^ n :=
    Ideal.Quotient.liftₐ (I ^ n) ((Ideal.Quotient.mkₐ ℝ (J ^ n)).comp f) (by
      intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hm := Ideal.mem_map_of_mem f.toRingHom hx
      rw [Ideal.map_pow] at hm
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf) n hm)
  let g (n : ℕ) : AdicCompletion I R →ₐ[ℝ] S ⧸ J ^ n :=
    (q n).comp ((evalₐ I n).restrictScalars ℝ)
  have hg {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_pow_right h)).comp (g n) = g m := by
    ext1 x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    have hmy : Ideal.Quotient.mk (I ^ m) y = evalₐ I m x := by
      have he : Ideal.Quotient.factorPow I h (evalₐ I n x) = evalₐ I m x := by
        rw [← factor_eval_eq_evalₐ I x (Ideal.mul_top (I ^ n)).le,
          ← factor_eval_eq_evalₐ I x (Ideal.mul_top (I ^ m)).le]
        change Ideal.Quotient.factorPow I h
          (Submodule.factor (Ideal.mul_top (I ^ n)).le (x.val n)) =
          Submodule.factor (Ideal.mul_top (I ^ m)).le (x.val m)
        rw [← x.property h]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
        rw [← ha]
        rfl
      rw [← hy] at he
      exact he
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right h)
      (q n (evalₐ I n x)) = q m (evalₐ I m x)
    rw [← hy, ← hmy]
    rfl
  let F := IsAdicComplete.liftAlgHom J g hg
  refine ⟨F, ?_⟩
  have he : F.comp (IsScalarTower.toAlgHom ℝ R (AdicCompletion I R)) = f := by
    apply IsAdicComplete.algHom_ext J
    intro n
    ext1 x
    change Ideal.Quotient.mk (J ^ n) (F (algebraMap R _ x)) =
      Ideal.Quotient.mk (J ^ n) (f x)
    rw [show Ideal.Quotient.mk (J ^ n) (F (algebraMap R _ x)) =
      g n (algebraMap R _ x) from IsAdicComplete.mk_liftAlgHom J g hg n _]
    change q n (evalₐ I n (algebraMap R _ x)) = _
    rw [AdicCompletion.algebraMap_apply, evalₐ_of]
    rfl
  exact DFunLike.congr_fun he

/-- The image of the integral closure in the fraction ring of a normal target
lies in the target itself. -/
private theorem extendToNormalization {A S : Type} [CommRing A] [IsDomain A]
    [Algebra ℝ A] [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra ℝ S]
    (T : A →ₐ[ℝ] S) (hT : Function.Injective T) :
    ∃ U : normalization A →ₐ[ℝ] S, U.comp (normalizationMap A) = T := by
  let F : FractionRing A →+* FractionRing S := IsFractionRing.map (j := T.toRingHom) hT
  have hF (a : A) : F (algebraMap A (FractionRing A) a) =
      algebraMap S (FractionRing S) (T a) := by
    exact IsLocalization.map_eq _ _
  have hmem (b : normalization A) :
      ∃ s : S, algebraMap S (FractionRing S) s = F b.val := by
    apply (isIntegrallyClosed_iff (FractionRing S)).mp inferInstance
    exact IsIntegral.map_of_comp_eq T.toRingHom F (RingHom.ext fun x => (hF x).symm)
      b.property
  choose u hu using hmem
  have hinj := IsFractionRing.injective S (FractionRing S)
  let U : normalization A →ₐ[ℝ] S :=
    { toFun := u
      map_zero' := hinj (by rw [hu]; simp)
      map_one' := hinj (by rw [hu]; simp)
      map_add' := fun b c => hinj (by rw [map_add, hu, hu, hu]; exact map_add F _ _)
      map_mul' := fun b c => hinj (by rw [map_mul, hu, hu, hu]; exact map_mul F _ _)
      commutes' := fun r => hinj (by
        rw [hu]
        change F (algebraMap A (FractionRing A) (algebraMap ℝ A r)) = _
        exact (hF (algebraMap ℝ A r)).trans (congrArg _ (T.commutes r))) }
  refine ⟨U, AlgHom.ext fun a => hinj ?_⟩
  exact (hu (normalizationMap A a)).trans (hF a)

private theorem constantCoeff_zero_iff {d : ℕ} (s : Series d) :
    s ∈ maximalIdeal (Series d) ↔ MvPowerSeries.constantCoeff s = 0 := by
  change ¬ IsUnit s ↔ _
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

private theorem injective_of_surjective_of_krullDim_le {R S : Type}
    [CommRing R] [IsDomain R] [CommRing S] (F : R →+* S) (hs : Function.Surjective F)
    {d : ℕ} (hR : ringKrullDim R ≤ (d : WithBot ℕ∞))
    (hS : ringKrullDim S = (d : WithBot ℕ∞)) : Function.Injective F := by
  apply (RingHom.injective_iff_ker_eq_bot F).mpr
  refine le_antisymm (fun x hx => ?_) bot_le
  by_contra hn
  have hx0 : x ≠ 0 := fun h => hn (by simp [h])
  have drop := ringKrullDim_succ_le_of_surjective F hs
    (mem_nonZeroDivisors_of_ne_zero hx0) (RingHom.mem_ker.mp hx)
  have bad := drop.trans hR
  rw [hS, ← Nat.cast_one, ← Nat.cast_add] at bad
  exact Nat.not_succ_le_self d (by exact_mod_cast bad)

set_option maxHeartbeats 500000 in
/-- Lift an affine Taylor substitution through normalization and identify the
completed local ring at the lifted point. -/
private theorem liftSubstitution {A : Type} [CommRing A] [Algebra ℝ A] [IsDomain A]
    [Algebra.FiniteType ℝ A] {d : ℕ} (hDim : ringKrullDim A = (d : WithBot ℕ∞))
    (p : realPoints A) (T : A →ₐ[ℝ] Series d) (t : Fin d → A)
    (hT : Function.Injective T) (hconst : ∀ a, MvPowerSeries.constantCoeff (T a) = p a)
    (hvars : ∀ i, T (t i) = MvPowerSeries.X i) : Nonempty (Lift p T t) := by
  classical
  let S := Series d
  obtain ⟨hSdom, hSreg, hScomplete, hSspan, hSdim, _, _, _⟩ :=
    CompleteRegularPowerSeries.overField ℝ d
  let : IsDomain S := hSdom
  let : IsRegularLocalRing S := hSreg
  let : IsAdicComplete (maximalIdeal S) S := hScomplete
  let : IsIntegrallyClosed S := (GeoVolumeTwo.RegDepth.normal_iff_integrallyClosed S).mp
    (GeoVolumeTwo.RegDepth.normal_of_regular S fun q =>
      AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime S q.asIdeal)
  obtain ⟨U, hU⟩ := extendToNormalization T hT
  let B := normalization A
  let : Module.Finite A B := JointGeometry.RealAffine.normalization_finite A
  let : Algebra.FiniteType A B := inferInstance
  let : Algebra.FiniteType ℝ B := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℝ A)
    (inferInstance : Algebra.FiniteType A B)
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℝ B
  let : IsIntegrallyClosed B := IsIntegrallyClosed.of_isIntegrallyClosedIn B (FractionRing A)
  let p' : realPoints B :=
    { MvPowerSeries.constantCoeff.comp U.toRingHom with
      commutes' := fun r => by
        change MvPowerSeries.constantCoeff (U (algebraMap ℝ B r)) = r
        rw [U.commutes, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C] }
  have hp' : normalizationProjection p' = p := by
    ext1 a
    exact (congrArg MvPowerSeries.constantCoeff (DFunLike.congr_fun hU a)).trans (hconst a)
  let : (pointIdeal p').IsPrime := pointIdeal_isPrime p'
  let L := localRingAt p'
  let C := completedLocalRingAt p'
  have units (s : (pointIdeal p').primeCompl) : IsUnit (U s) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    exact s.property
  let f : L →ₐ[ℝ] S := IsLocalization.liftAlgHom units
  have hf (b : B) : f (algebraMap B L b) = U b := IsLocalization.lift_eq units b
  have hlocal : maximalIdeal L ≤ (maximalIdeal S).comap f := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    change f (algebraMap B L b) ∈ maximalIdeal S
    rw [hf, constantCoeff_zero_iff]
    exact hb
  obtain ⟨hClocal, hCnoeth, hCdom, _, hCdim, _, hdesc⟩ :=
    JointGeometry.Completion.completionAtRealPoint p'
  let : IsLocalRing C := hClocal
  let : IsNoetherianRing C := hCnoeth
  let : IsDomain C := hCdom
  obtain ⟨F, hF⟩ := extendToCompletion (maximalIdeal L) (maximalIdeal S) f hlocal
  let z (i : Fin d) : L := algebraMap B L (normalizationMap A (t i))
  have hz (i : Fin d) : f (z i) = MvPowerSeries.X i :=
    (hf _).trans ((DFunLike.congr_fun hU (t i)).trans (hvars i))
  have hzmem (i : Fin d) : z i ∈ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply Ideal.mem_map_of_mem
    change MvPowerSeries.constantCoeff (U (normalizationMap A (t i))) = 0
    rw [← hf, ← show z i = algebraMap B L (normalizationMap A (t i)) from rfl,
      hz, MvPowerSeries.constantCoeff_X]
  have hFmax : (maximalIdeal C).map F.toRingHom = maximalIdeal S := by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map]
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change F (algebraMap L C x) ∈ maximalIdeal S
      rw [hF]
      exact hlocal hx
    · rw [hSspan]
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← hz i, ← hF]
      exact Ideal.mem_map_of_mem _ (hzmem i)
  let : IsAdicComplete (maximalIdeal C) C := AdicCompletion.isAdicComplete_of_fg
    (maximalIdeal L).fg_of_isNoetherianRing
  have hs : Function.Surjective F := by
    let : IsHausdorff ((maximalIdeal C).map F.toRingHom) S := hFmax.symm ▸ inferInstance
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal C) F.toRingHom
    rw [hFmax]
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨algebraMap ℝ C (MvPowerSeries.constantCoeff s), ?_⟩
    change Ideal.Quotient.mk (maximalIdeal S)
      (F (algebraMap ℝ C (MvPowerSeries.constantCoeff s))) = _
    rw [F.commutes, Ideal.Quotient.eq, constantCoeff_zero_iff, map_sub]
    rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C, sub_self]
  have hdimle : ringKrullDim C ≤ (d : WithBot ℕ∞) := by
    rw [hCdim, ← hDim, ← JointGeometry.RealAffine.normalization_dimension A,
      IsLocalization.AtPrime.ringKrullDim_eq_height (pointIdeal p')]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  have hi : Function.Injective F :=
    injective_of_surjective_of_krullDim_le F.toRingHom hs hdimle hSdim
  let E := AlgEquiv.ofBijective F ⟨hi, hs⟩
  let : IsRegularLocalRing C := IsRegularLocalRing.of_ringEquiv E.symm.toRingEquiv
  let : IsRegularLocalRing L := hdesc inferInstance
  have hLdim : ringKrullDim L = (d : WithBot ℕ∞) :=
    hCdim.symm.trans ((ringKrullDim_eq_of_ringEquiv E.toRingEquiv).trans hSdim)
  have hcot : Module.finrank (ResidueField L) (CotangentSpace L) = d := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := L)).mp inferInstance
    rw [hLdim] at h
    exact_mod_cast h
  have hspan : Ideal.span (Set.range z) = maximalIdeal L := by
    let : Module.FaithfullyFlat L C := AdvCommAlg.CohenMacaulay.completion_faithfullyFlat L
    apply Ideal.map_injective_of_faithfullyFlat (A := L) (B := C)
    have hm : ((Ideal.span (Set.range z)).map (algebraMap L C)).map F.toRingHom =
        ((maximalIdeal L).map (algebraMap L C)).map F.toRingHom := by
      rw [← AdicCompletion.maximalIdeal_eq_map, hFmax, Ideal.map_map, Ideal.map_span, hSspan]
      congr 1
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => (hF (z i)).trans (hz i))
    change Ideal.map (E.toRingEquiv : C →+* S) _ =
      Ideal.map (E.toRingEquiv : C →+* S) _ at hm
    simpa only [Ideal.map_of_equiv] using
      congrArg (Ideal.map (E.toRingEquiv.symm : S →+* C)) hm
  let v (i : Fin d) : maximalIdeal L := ⟨z i, hzmem i⟩
  have hv : Submodule.span (ResidueField L)
      (Set.range fun i => toCotangentSpace L (v i)) = ⊤ := by
    change Submodule.span (ResidueField L)
      (Set.range ((maximalIdeal L).toCotangent ∘ v)) = ⊤
    rw [Set.range_comp, CotangentSpace.span_image_eq_top_iff]
    apply (Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal L)))
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hspan
  let basis := basisOfTopLeSpanOfCardEqFinrank (fun i => toCotangentSpace L (v i))
    hv.ge (by simp [hcot])
  refine ⟨⟨U, hU, p', fun _ => rfl, hp', E, fun b => (hF _).trans (hf b),
    inferInstance, basis, fun i => ⟨hzmem i, ?_⟩⟩⟩
  exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..) i

theorem completedLift : CompletedLift := by
  intro n d M hM hc p c
  dsimp only
  let W := zariskiClosure (JointGeometry.Nash.coordinates n '' M)
  let A := coordRing W
  obtain ⟨hA, hDim, _, _⟩ := JointGeometry.NashDimension.nashDimension hM hc
  let : IsDomain A := hA
  let : Algebra.FiniteType ℝ A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℝ (vanishingIdeal W))
      (Ideal.Quotient.mkₐ_surjective ℝ _)
  obtain ⟨T, hi, hTaylor, hconst, hvars, _⟩ := JointGeometry.ChartTaylor.chartTaylor hM hc p c
  exact ⟨hA, T, hi, hTaylor, hvars, liftSubstitution hDim _ T _ hi hconst hvars⟩

end

end JointGeometry.CompletedLift
