import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocalRamificationOrders
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMapsOfNormalCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ArtinSchreierProjectiveCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ArtinSchreierInfinityStalk
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RamificationStalkTransport
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open SchemeFoundations.LineBundleSpecs (StalkRing ModuleStalk IsLineBundle)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.RelativeDifferentialRamification
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials)
open Specs.SchemeFoundations.LocalRamificationOrders
open scoped TensorProduct
open PowerSeries

namespace SchemeFoundations.LocalRamificationOrders

universe u

private theorem ord_pow_mul_unit {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {t v : A} (ht : Irreducible t) (hv : IsUnit v) (n : ℕ) :
    Ring.ord A (t ^ n * v) = n := by
  rw [Ring.ord_mul_of_isUnit_right hv,
    Ring.ord_pow (mem_nonZeroDivisors_iff_ne_zero.mpr ht.ne_zero),
    Ring.ord_of_irreducible ht, nsmul_one]

private theorem seriesOrder_eq_ord {k : Type*} [Field k] {f : PowerSeries k} (hf : f ≠ 0) :
    f.order = Ring.ord (PowerSeries k) f := by
  have hv : IsUnit f.divXPowOrder :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (Ne.isUnit (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hf))
  have h := ord_pow_mul_unit PowerSeries.X_irreducible hv f.order.toNat
  rw [PowerSeries.X_pow_order_mul_divXPowOrder, PowerSeries.coe_toNat_order hf] at h
  exact h.symm

private theorem order_derivative_of_tame {k : Type*} [Field k] {n : ℕ}
    {v : PowerSeries k} (hv : v.constantCoeff ≠ 0) (hn : IsUnit (n : k)) :
    (PowerSeries.derivative ((X : PowerSeries k) ^ n * v)).order =
      ((n - 1 : ℕ) : ℕ∞) := by
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simpa using hn.ne_zero)
  rw [PowerSeries.order_eq_nat]
  constructor
  · rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel hn',
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← Nat.cast_one (R := k), ← Nat.cast_add, Nat.sub_add_cancel hn']
    exact mul_ne_zero hv hn.ne_zero
  · intro i hi
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    simp

theorem artinSchreierInfinity :
    Specs.SchemeFoundations.LocalRamificationOrders.artinSchreierInfinity.{u} := by
  intro k _ _ p hp _
  let t : PowerSeries k := PowerSeries.X
  let b : PowerSeries k := 1 - t ^ (p - 1)
  let U := t ^ p * b⁻¹
  let L := HahnSeries.ofPowerSeries ℤ k
  change L U = ((L t)⁻¹ ^ p - (L t)⁻¹)⁻¹ ∧ _
  have hp' : 1 < p := hp.out.one_lt
  have hp0 : (p : k) = 0 := CharP.cast_eq_zero k p
  have hp0' : (p : PowerSeries k) = 0 := by
    rw [← map_natCast (algebraMap k (PowerSeries k)), hp0, map_zero]
  have hc : b.constantCoeff = 1 := by
    simp [b, t, Nat.ne_of_gt (show 0 < p - 1 by omega)]
  have hb : b.constantCoeff ≠ 0 := hc.trans_ne one_ne_zero
  have hbu : IsUnit b⁻¹ := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [PowerSeries.constantCoeff_inv, hc])
  have ht : L t ≠ 0 := fun h ↦ PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective
    (h.trans (map_zero L).symm))
  have hL : L b ≠ 0 := fun h ↦ hb (by
    rw [HahnSeries.ofPowerSeries_injective (h.trans (map_zero L).symm), map_zero])
  have hInv : L b⁻¹ = (L b)⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ hL).1
    rw [← map_mul, PowerSeries.inv_mul_cancel b hb, map_one]
  have hLaurent : L U = ((L t)⁻¹ ^ p - (L t)⁻¹)⁻¹ := by
    have he : ((L t)⁻¹ ^ p - (L t)⁻¹) = L b / (L t) ^ p := by
      rw [show L b = 1 - (L t) ^ (p - 1) by simp [b], sub_div, one_div, inv_pow]
      congr 1
      have hpEq : (L t) ^ p = (L t) ^ (p - 1) * L t := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_succ]
      rw [hpEq, div_mul_eq_div_div, div_self (pow_ne_zero _ ht), one_div]
    rw [he, inv_div, show L U = L t ^ p * L b⁻¹ by simp [U], hInv, div_eq_mul_inv]
  have hU : U.order = p := by
    rw [PowerSeries.order_mul, PowerSeries.order_X_pow, PowerSeries.order_zero_of_isUnit hbu,
      add_zero]
  have hcast : ((p - 1 : ℕ) : PowerSeries k) = -1 := by
    rw [Nat.cast_sub (show 1 ≤ p by omega), hp0', Nat.cast_one, zero_sub]
  have hD : PowerSeries.derivative U = -(t ^ (2 * p - 2) * (b⁻¹) ^ 2) := by
    change PowerSeries.derivative (t ^ p * b⁻¹) = _
    rw [PowerSeries.derivative.leibniz, PowerSeries.derivative_pow, hp0',
      zero_mul, zero_mul, smul_zero, add_zero, PowerSeries.derivative_inv']
    simp only [b, map_sub, PowerSeries.derivative_one, zero_sub, PowerSeries.derivative_pow,
      hcast, show PowerSeries.derivative t = 1 from PowerSeries.derivative_X,
      mul_one, neg_one_mul, neg_neg, smul_eq_mul]
    rw [show 2 * p - 2 = p + (p - 1 - 1) by omega, pow_add]
    ring
  have hDU : (PowerSeries.derivative U).order = ((2 * p - 2 : ℕ) : ℕ∞) := by
    rw [hD, PowerSeries.order_neg, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_isUnit (hbu.pow 2), add_zero]
  refine ⟨hLaurent, hU, ?_, hDU, ?_⟩
  · exact (seriesOrder_eq_ord (fun h ↦ ENat.natCast_ne_top _ (hU.symm.trans (PowerSeries.order_eq_top.mpr h)))).symm.trans hU
  · exact (seriesOrder_eq_ord (fun h ↦ ENat.natCast_ne_top _ (hDU.symm.trans (PowerSeries.order_eq_top.mpr h)))).symm.trans hDU

/-- Evaluation at the completed parameter gives the coordinate isomorphism. -/
private theorem completionCoordinates {k A : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    (a : A) (ha : Irreducible a)
    (hres : Function.Surjective ((residue A).comp (algebraMap k A))) :
    letI : Algebra k (Completion A) :=
      ((algebraMap A (Completion A)).comp (algebraMap k A)).toAlgebra
    ∃ i : Completion A ≃ₐ[k] PowerSeries k, i (algebraMap A (Completion A) a) = X := by
  let C := Completion A
  let ι : A →+* C := algebraMap A C
  letI : Algebra k C := (ι.comp (algebraMap k A)).toAlgebra
  have hm : maximalIdeal C = Ideal.span {ι a} := by
    calc
      maximalIdeal C = (maximalIdeal A).map ι := AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {a}).map ι := congrArg (Ideal.map ι) ha.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have haC : ι a ∈ maximalIdeal C := hm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hsurjC : Function.Surjective ((residue C).comp (algebraMap k C)) := by
    intro c
    obtain ⟨d, rfl⟩ := (AdicCompletion.residueField_map_bijective A).2 c
    obtain ⟨r, rfl⟩ := hres d
    exact ⟨r, (ResidueField.map_residue ι _).symm⟩
  letI : UniformSpace k := ⊥
  letI : DiscreteUniformity k := ⟨rfl⟩
  letI : WithIdeal C := ⟨maximalIdeal C⟩
  have htop := (IsAdic.isAdicComplete_iff (I := maximalIdeal C) (by rfl)).mp
    (inferInstance : IsAdicComplete (maximalIdeal C) C)
  letI : CompleteSpace C := htop.1
  letI : T2Space C := htop.2
  have hev : PowerSeries.HasEval (ι a) :=
    (PowerSeries.hasEval_def _).mpr (WithIdeal.isTopologicallyNilpotent_of_mem haC)
  letI : SMul k C := (inferInstance : Algebra k C).toSMul
  letI : ContinuousSMul k C := DiscreteTopology.instContinuousSMul k C
  let F : PowerSeries k →ₐ[k] C := PowerSeries.aeval hev
  have hFX : F X = ι a := by
    change PowerSeries.aeval hev X = _
    rw [← Polynomial.coe_X, PowerSeries.aeval_coe, Polynomial.aeval_X]
  have hmap : (Ideal.span {(X : PowerSeries k)}).map F.toRingHom = maximalIdeal C := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {F X} = _
    rw [hFX, hm]
  have hsurj : Function.Surjective F := by
    haveI : IsHausdorff ((Ideal.span {(X : PowerSeries k)}).map F.toRingHom) C := by
      rw [hmap]
      infer_instance
    apply surjective_of_mk_map_comp_surjective F.toRingHom (I := Ideal.span {X})
    have hs : Function.Surjective ((residue C).comp F.toRingHom) := by
      intro c
      obtain ⟨r, hr⟩ := hsurjC c
      refine ⟨algebraMap k (PowerSeries k) r, ?_⟩
      change residue C (F (algebraMap k (PowerSeries k) r)) = c
      rw [F.commutes]
      exact hr
    rw [hmap]
    exact hs
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra h
    have hv : IsUnit g.divXPowOrder :=
      PowerSeries.isUnit_iff_constantCoeff.mpr
        (Ne.isUnit (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr h))
    have hregular : IsSMulRegular C (a ^ g.order.toNat) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors
        (pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr ha.ne_zero) _)
    have he := hg
    rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := g), map_mul, map_pow, hFX, ← map_pow] at he
    have he' : (a ^ g.order.toNat) • F g.divXPowOrder = 0 := he
    exact (hv.map F).ne_zero (hregular (he'.trans (smul_zero _).symm))
  let E := AlgEquiv.ofBijective F ⟨hinj, hsurj⟩
  exact ⟨E.symm, E.symm_apply_eq.mpr hFX.symm⟩

private theorem ord_preserved_in_coordinates {k A : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (val : A →+* PowerSeries k) {a r : A} (ha : Irreducible a)
    (hval : val a = X) (hr : r ≠ 0) :
    Ring.ord (PowerSeries k) (val r) = Ring.ord A r := by
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr ha
  rw [mul_comm, map_mul, map_pow, hval,
    ord_pow_mul_unit ha v.isUnit, ord_pow_mul_unit PowerSeries.X_irreducible (v.isUnit.map val)]

private theorem parameter_pow_dvd_of_series {k A : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (val : A →+* PowerSeries k) {a r : A} (ha : Irreducible a)
    (hval : val a = X) (n : ℕ) (h : (X : PowerSeries k) ^ n ∣ val r) :
    a ^ n ∣ r := by
  by_cases hz : r = 0
  · simp [hz]
  obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz ha
  have hm : n ≤ m := by
    have h' := Ring.ord_le_ord_of_dvd h
    rw [map_mul, map_pow, hval, mul_comm (val (v : A)),
      ord_pow_mul_unit PowerSeries.X_irreducible (v.isUnit.map val),
      ← mul_one ((X : PowerSeries k) ^ n),
      ord_pow_mul_unit PowerSeries.X_irreducible isUnit_one] at h'
    exact_mod_cast h'
  exact dvd_mul_of_dvd_right (pow_dvd_pow a hm) _

private theorem substitution_on_stalk {k A B : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [Algebra k A] [Algebra k B]
    (valA : A →ₐ[k] PowerSeries k) (valB : B →ₐ[k] PowerSeries k) (g : A →ₐ[k] B)
    {a : A} (ha : Irreducible a) (hval : valA a = X)
    (hu : (valB (g a)).constantCoeff = 0) (r : A) :
    (valA r).subst (valB (g a)) = valB (g r) := by
  let U := valB (g a)
  let hU := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  let T : PowerSeries k →ₐ[k] PowerSeries k := PowerSeries.substAlgHom hU
  rw [← PowerSeries.coe_substAlgHom hU]
  change T (valA r) = _
  ext n
  let P := PowerSeries.trunc (n + 1) (valA r)
  let c := Polynomial.aeval a P
  have hcA : valA c = (P : PowerSeries k) := by
    change valA (Polynomial.aeval a P) = _
    rw [← Polynomial.aeval_algHom_apply valA, hval, Polynomial.aeval_def]
    exact Polynomial.eval₂_C_X_eq_coe
  have htrunc : (X : PowerSeries k) ^ (n + 1) ∣ valA (r - c) := by
    rw [map_sub, hcA, PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hi, sub_self]
  have haDvd := parameter_pow_dvd_of_series valA.toRingHom ha hval (n + 1) htrunc
  have hXT : T X = U := PowerSeries.substAlgHom_X hU
  have hXU : (X : PowerSeries k) ∣ U := PowerSeries.X_dvd_iff.mpr hu
  have h1 : (X : PowerSeries k) ^ (n + 1) ∣ T (valA (r - c)) := by
    have hd := map_dvd T htrunc
    rw [map_pow, hXT] at hd
    exact (pow_dvd_pow_of_dvd hXU _).trans hd
  have h2 : (X : PowerSeries k) ^ (n + 1) ∣ valB (g (r - c)) := by
    have hd := map_dvd (valB.comp g) haDvd
    rw [map_pow] at hd
    exact (pow_dvd_pow_of_dvd hXU _).trans hd
  have hcT : T (valA c) = valB (g c) := by
    rw [hcA, PowerSeries.substAlgHom_coe]
    change Polynomial.aeval U P = valB (g (Polynomial.aeval a P))
    rw [← Polynomial.aeval_algHom_apply g, ← Polynomial.aeval_algHom_apply valB]
  have h1' := PowerSeries.X_pow_dvd_iff.mp h1 n (Nat.lt_succ_self n)
  have h2' := PowerSeries.X_pow_dvd_iff.mp h2 n (Nat.lt_succ_self n)
  rw [map_sub, map_sub, map_sub, sub_eq_zero, hcT] at h1'
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at h2'
  exact h1'.trans h2'.symm

private theorem differentialFrame {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (val : A →ₐ[k] PowerSeries k) [IsLocalHom val.toRingHom]
    (a : A) (ha : val a = X) (e : Ω[A⁄k] ≃ₗ[A] A) :
    ∃ s : Ω[A⁄k] ≃ₗ[A] A,
      s (KaehlerDifferential.D k A a) = 1 ∧
      ∀ b : A, val (s (KaehlerDifferential.D k A b)) = PowerSeries.derivative (val b) := by
  letI : Algebra A (PowerSeries k) := val.toRingHom.toAlgebra
  letI : IsScalarTower k A (PowerSeries k) := IsScalarTower.of_algebraMap_eq' val.comp_algebraMap.symm
  let D : Derivation k A (PowerSeries k) := PowerSeries.derivative.compAlgebraMap A
  let L := D.liftKaehlerDifferential
  have hL (b : A) : L (KaehlerDifferential.D k A b) = PowerSeries.derivative (val b) :=
    congrArg (fun d : Derivation k A (PowerSeries k) ↦ d b) D.liftKaehlerDifferential_comp
  have he (m : Ω[A⁄k]) : L m = val (e m) * L (e.symm 1) := by
    have h := L.map_smul (e m) (e.symm 1)
    rw [Algebra.smul_def] at h
    change _ = val (_ : A) * _ at h
    rw [← h]
    congr 1
    apply e.injective
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  let q := e (KaehlerDifferential.D k A a)
  have hu : IsUnit (val q) := by
    have h := (he (KaehlerDifferential.D k A a)).symm
    rw [hL, ha, PowerSeries.derivative_X] at h
    exact isUnit_iff_dvd_one.mpr ⟨_, h.symm⟩
  have hq : IsUnit q := IsLocalHom.map_nonunit (f := val.toRingHom) q hu
  let s := e.trans (LinearEquiv.smulOfUnit hq.unit⁻¹)
  have hs : s (KaehlerDifferential.D k A a) = 1 := by
    change (↑hq.unit⁻¹ : A) * q = 1
    exact (congrArg ((↑hq.unit⁻¹ : A) * ·) hq.unit_spec.symm).trans hq.unit.inv_mul
  have hn : PowerSeries.derivative (val a) = 1 := by rw [ha, PowerSeries.derivative_X]
  refine ⟨s, hs, fun b ↦ ?_⟩
  have he' (m : Ω[A⁄k]) : L m = val (s m) * L (s.symm 1) := by
    have h := L.map_smul (s m) (s.symm 1)
    rw [Algebra.smul_def] at h
    change _ = val (_ : A) * _ at h
    rw [← h]
    congr 1
    apply s.injective
    rw [map_smul, s.apply_symm_apply, smul_eq_mul, mul_one]
  have h1 : L (s.symm 1) = 1 := by
    rw [← hs, s.symm_apply_apply, hL, hn]
  have h := hL b
  rw [he' (KaehlerDifferential.D k A b), h1, mul_one] at h
  exact h

open private residue_trdeg_eq_zero stalk_differentials_over_field from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open private stalkMap_injective_of_dominant from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMapsOfNormalCurves
open private frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem closedPoint_residue_surjective {k : Type u} [Field k] [IsAlgClosed k]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (x : Z) (hx : IsClosed ({x} : Set Z)) :
    letI := pointAlgebra p x
    Function.Surjective ((residue (StalkRing x)).comp (algebraMap k (StalkRing x))) := by
  letI := Specs.IntegralSchemeDimension.residueFieldAlgebra p x
  letI := trdeg_eq_zero_iff.mp (residue_trdeg_eq_zero p x hx)
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Z.residueField x)).2

private theorem stalkDifferential_isLine {k : Type u} [Field k]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k)) (hL : IsLineBundle (relativeDifferentials p)) (x : Z) :
    letI := pointAlgebra p x
    Nonempty (Ω[StalkRing x⁄k] ≃ₗ[StalkRing x] StalkRing x) := by
  letI := pointAlgebra p x
  obtain ⟨e, _⟩ := stalk_differentials_over_field p x
  obtain ⟨V, hx, ⟨j⟩⟩ := hL x
  obtain ⟨m, hm⟩ := (LineBundles.sectionsAsMaps Z (relativeDifferentials p) V).surjective j.inv
  let hf : IsIso (LineBundleSpecs.sectionMap m) := hm.symm ▸ j.isIso_inv
  exact ⟨e.trans (frameStalkEquiv m hf x hx).symm⟩

open Specs.SchemeFoundations.RelativeProjectiveSpace
  (projectiveSpace affinePolynomialSpec CoordinateIndices) in
private theorem curveOfProjective {k : Type u} [Field k] {Z : Scheme.{u}}
    {p : Z ⟶ Spec (.of k)} (hp : ClassicallyProjective p) (hd : topologicalKrullDim Z = 1) :
    Curve Z p := by
  refine ⟨hp, ?_, hd⟩
  obtain ⟨n, i, hi, _⟩ := hp
  let S := Spec (CommRingCat.of k)
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S n
  let W := (projectiveSpace S n).left
  have hcharts (j : Fin (n + 1)) : IsCompact (C.opens j : Set W) := by
    obtain ⟨e⟩ := RelativeProjectiveSpace.affineSpecialization (CommRingCat.of k) (ULift (CoordinateIndices j))
    let E := C.affineIso j ≪≫ (Over.forget S).mapIso e
    apply isCompact_iff_compactSpace.mpr
    letI : CompactSpace (((Over.forget S).obj (affinePolynomialSpec (CommRingCat.of k)
        (ULift.{u} (CoordinateIndices j)))) : Type u) := inferInstanceAs
      (CompactSpace (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (CoordinateIndices j)) k))))
    exact E.schemeIsoToHomeo.symm.compactSpace
  letI : CompactSpace W := by
    rw [← isCompact_univ_iff, ← Opens.coe_top, ← C.cover, Opens.coe_iSup]
    exact isCompact_iUnion hcharts
  letI : IsClosedImmersion i := hi
  letI : CompactSpace Z := i.isClosedEmbedding.compactSpace
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U _
  change IsCompact (p ⁻¹' (U : Set (Spec (CommRingCat.of k))))
  rcases Set.eq_empty_or_nonempty (U : Set (Spec (CommRingCat.of k))) with hu | ⟨y, hy⟩
  · rw [hu, Set.preimage_empty]
    exact isCompact_empty
  · have hu : (U : Set (Spec (CommRingCat.of k))) = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ (Subsingleton.elim y z) ▸ hy
    rw [hu, Set.preimage_univ]
    exact isCompact_univ

theorem completedOrders : Specs.SchemeFoundations.LocalRamificationOrders.completedOrders.{u} := by
  intro k _ _ X Y _ _ f q _ _ _ hpX hdimX hpY hdimY hnc hsep
  have hX := curveOfProjective hpX hdimX
  have hY := curveOfProjective hpY hdimY
  obtain ⟨df, hd, hdf, _, _, hinj, _⟩ := RelativeDifferentialRamification.ramification f q hX hY hnc hsep
  letI : IsDominant f := hd
  refine ⟨df, hdf, fun x hx ↦ ?_⟩
  have hy : IsClosed ({f x} : Set Y) := by
    simpa [Set.image_singleton] using f.isClosedMap _ hx
  let A := StalkRing (f x)
  let B := StalkRing x
  letI := pointAlgebra q (f x)
  letI := pointAlgebra (f ≫ q) x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  letI : Algebra k (Completion A) :=
    ((algebraMap A (Completion A)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k (Completion B) :=
    ((algebraMap B (Completion B)).comp (algebraMap k B)).toAlgebra
  letI : IsDiscreteValuationRing A := ((RelativeDifferentialRamification.curveStalks q hY).2 _ hy).2
  letI : IsDiscreteValuationRing B := ((RelativeDifferentialRamification.curveStalks (f ≫ q) hX).2 _ hx).2
  obtain ⟨a₀, ha₀⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨b₀, hb₀⟩ := IsDiscreteValuationRing.exists_irreducible B
  refine ⟨hy, ⟨a₀, ha₀.maximalIdeal_eq.symm⟩, ⟨b₀, hb₀.maximalIdeal_eq.symm⟩,
    fun a b ha hb ↦ ?_⟩
  have ha' := (IsDiscreteValuationRing.irreducible_iff_uniformizer a).2 ha.symm
  have hb' := (IsDiscreteValuationRing.irreducible_iff_uniformizer b).2 hb.symm
  obtain ⟨i, hi⟩ := completionCoordinates a ha' (closedPoint_residue_surjective q (f x) hy)
  obtain ⟨j, hj⟩ := completionCoordinates b hb' (closedPoint_residue_surjective (f ≫ q) x hx)
  let valA : A →ₐ[k] PowerSeries k :=
    ⟨i.toRingEquiv.toRingHom.comp (algebraMap A (Completion A)), i.commutes⟩
  let valB : B →ₐ[k] PowerSeries k :=
    ⟨j.toRingEquiv.toRingHom.comp (algebraMap B (Completion B)), j.commutes⟩
  letI : IsLocalHom valA.toRingHom :=
    ⟨fun r hr ↦ IsLocalHom.map_nonunit (f := algebraMap A (Completion A)) r
      (IsLocalHom.map_nonunit (f := i.toRingEquiv) _ hr)⟩
  letI : IsLocalHom valB.toRingHom :=
    ⟨fun r hr ↦ IsLocalHom.map_nonunit (f := algebraMap B (Completion B)) r
      (IsLocalHom.map_nonunit (f := j.toRingEquiv) _ hr)⟩
  have hvalB_injective : Function.Injective valB := j.injective.comp
    (AdicCompletion.of_injective (maximalIdeal B) B)
  have hLY := RelativeDifferentialRamification.differentialLine q hY
  have hLX := RelativeDifferentialRamification.differentialLine (f ≫ q) hX
  obtain ⟨tower, E, E', _, _, hE⟩ :=
    (RelativeDifferentialRamification.compareDifferential f q df hdf hLY).2 x
  letI := tower
  let g : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let U := valB (g a)
  have hU : U.constantCoeff = 0 := by
    have hm : a ∈ maximalIdeal A := ha ▸ Ideal.subset_span (Set.mem_singleton _)
    have hg : g a ∈ maximalIdeal B :=
      map_maximalIdeal_le (f.stalkMap x).hom (Ideal.mem_map_of_mem _ hm)
    have hv : U ∈ maximalIdeal (PowerSeries k) :=
      map_maximalIdeal_le valB.toRingHom (Ideal.mem_map_of_mem _ hg)
    exact (RingHom.mem_ker.mp ((PowerSeries.ker_coeff_eq_max_ideal (k := k)).symm ▸ hv))
  let hu := PowerSeries.HasSubst.of_constantCoeff_zero' hU
  let F : PowerSeries k →ₐ[k] PowerSeries k := PowerSeries.substAlgHom hu
  have hF : F PowerSeries.X = U := PowerSeries.substAlgHom_X hu
  have hFsubst (r : PowerSeries k) : F r = r.subst U :=
    congrFun (PowerSeries.coe_substAlgHom hu) r
  have hFval (r : A) : F (valA r) = valB (g r) :=
    (hFsubst _).trans (substitution_on_stalk valA valB g ha' hi hU r)
  have hga : g a ≠ 0 := fun h ↦ ha'.ne_zero
    (stalkMap_injective_of_dominant f x (h.trans (map_zero g).symm))
  obtain ⟨e, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hga hb'
  have hord : Ring.ord B (g a) = e := by
    rw [hv, mul_comm, ord_pow_mul_unit hb' v.isUnit]
  have hfactor : U = (PowerSeries.X : PowerSeries k) ^ e * valB v := by
    change valB (g a) = _
    rw [hv, map_mul, map_pow, show valB b = PowerSeries.X from hj, mul_comm]
  have hv0 : (valB v).constantCoeff ≠ 0 :=
    (PowerSeries.isUnit_iff_constantCoeff.mp (v.isUnit.map valB)).ne_zero
  have hePos : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro h
    have hz := (congrArg (PowerSeries.constantCoeff (R := k)) hfactor).symm.trans hU
    exact hv0 (by simpa [h] using hz)
  obtain ⟨s0⟩ := stalkDifferential_isLine q hLY (f x)
  obtain ⟨t0⟩ := stalkDifferential_isLine (f ≫ q) hLX x
  obtain ⟨s, hs, _⟩ := differentialFrame valA a hi s0
  obtain ⟨t, ht, hD⟩ := differentialFrame valB b hj t0
  let C := s.baseChange A B
  let sB : B ≃ₗ[B] B ⊗[A] Ω[A⁄k] :=
    (TensorProduct.AlgebraTensorModule.rid A B B).symm.trans C.symm
  let l := t (KaehlerDifferential.D k B (g a))
  have hsB : sB 1 = 1 ⊗ₜ[A] KaehlerDifferential.D k A a := by
    change C.symm (1 ⊗ₜ[A] (1 : A)) = _
    rw [show C.symm (1 ⊗ₜ[A] (1 : A)) = 1 ⊗ₜ[A] s.symm 1 from rfl, ← hs, s.symm_apply_apply]
  have hD' : valB l = PowerSeries.derivative (F PowerSeries.X) := by rw [hF, hD]
  have hloc := RelativeDifferentialRamification.localOrder df x (sB.trans E)
    (t.symm.trans E') (hinj x)
  have hl : l ≠ 0 ∧ coefficient df x = Ring.ord B l := by
    have hl' : (t.symm.trans E').symm (stalkLinear df x ((sB.trans E) 1)) = l := by
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, hsB, hE,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_symm]
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl
    rw [hl'] at hloc
    exact ⟨hloc.1, hloc.2.1⟩
  have hd0 : PowerSeries.derivative (F PowerSeries.X) ≠ 0 := by
    rw [← hD']
    exact fun h ↦ hl.1 (hvalB_injective (h.trans (map_zero valB).symm))
  have hlength : coefficient df x = Ring.ord (PowerSeries k)
      (PowerSeries.derivative (F PowerSeries.X)) := by
    rw [← hD', hl.2]
    exact (ord_preserved_in_coordinates valB.toRingHom hb' hj hl.1).symm
  have htame (he : IsUnit (e : k)) : coefficient df x = ((e - 1 : ℕ) : ℕ∞) :=
    (hlength.trans (seriesOrder_eq_ord hd0).symm).trans
      (by rw [hF, hfactor]; exact order_derivative_of_tame hv0 he)
  refine ⟨i, j, F, valB v, e, s, t, hi, hj, hFval, (fun r ↦ by rw [hF]; exact hFsubst r), hePos, hord,
    hF.trans hfactor, hv0, hs, ht, ⟨tower, ?_⟩, hd0, hlength,
    hlength.trans (seriesOrder_eq_ord hd0).symm, htame, ?_⟩
  · intro m
    have hm : m = s m • KaehlerDifferential.D k A a := by
      apply s.injective
      rw [map_smul, hs, smul_eq_mul, mul_one]
    have htensor : (1 : B) ⊗ₜ[A] m =
        g (s m) • ((1 : B) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
      conv_lhs => rw [hm]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      rfl
    change valB (t (KaehlerDifferential.mapBaseChange k A B (1 ⊗ₜ[A] m))) =
      F (valA (s m)) * PowerSeries.derivative (F PowerSeries.X)
    rw [htensor, map_smul, map_smul, smul_eq_mul, map_mul, hFval, ← hD']
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  · intro hc
    letI : CharZero k := hc
    exact htame (Ne.isUnit (Nat.cast_ne_zero.mpr hePos.ne'))

private theorem polynomialDifferentialFrame (k : Type*) [Field k] :
    Nonempty (Ω[Polynomial k⁄k] ≃ₗ[Polynomial k] Polynomial k) := by
  let R := Polynomial k
  let L : Ω[R⁄k] →ₗ[R] R := Polynomial.derivative'.liftKaehlerDifferential
  let s : R →ₗ[R] Ω[R⁄k] :=
    LinearMap.smulRight LinearMap.id (KaehlerDifferential.D k R Polynomial.X)
  have hL (x : R) : L (KaehlerDifferential.D k R x) = Polynomial.derivative x :=
    congrArg (fun d : Derivation k R R ↦ d x) Polynomial.derivative'.liftKaehlerDifferential_comp
  have hr : L.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro r
    change L (r • KaehlerDifferential.D k R Polynomial.X) = r
    rw [map_smul, hL, Polynomial.derivative_X, smul_eq_mul, mul_one]
  have hl : s.comp L = LinearMap.id := by
    apply (KaehlerDifferential.linearMapEquivDerivation k R).injective
    apply Derivation.ext
    intro x
    change s (L (KaehlerDifferential.D k R x)) = KaehlerDifferential.D k R x
    rw [hL]
    change Polynomial.derivative x • KaehlerDifferential.D k R Polynomial.X = _
    simpa only [Polynomial.aeval_X_left_apply] using
      ((KaehlerDifferential.D k R).comp_aeval_eq Polynomial.X x).symm
  exact ⟨LinearEquiv.ofLinearMap L s hr hl⟩

private theorem localizationDifferentialFrame (k : Type*) [Field k] (Q : Ideal (Polynomial k))
    [Q.IsPrime] :
    Nonempty (Ω[Localization.AtPrime Q⁄k] ≃ₗ[Localization.AtPrime Q] Localization.AtPrime Q) := by
  let A := Localization.AtPrime Q
  obtain ⟨s⟩ := polynomialDifferentialFrame k
  exact ⟨(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) A).symm.trans
    ((s.baseChange (Polynomial k) A).trans
      (TensorProduct.AlgebraTensorModule.rid (Polynomial k) A A))⟩

private theorem constantCoeff_polynomial_aeval {k : Type*} [Field k]
    {a : PowerSeries k} (ha : a.constantCoeff = 0) (r : Polynomial k) :
    (Polynomial.aeval a r).constantCoeff = r.coeff 0 := by
  let c : PowerSeries k →ₐ[k] k :=
    ⟨PowerSeries.constantCoeff, fun x ↦ by simp⟩
  change c (Polynomial.aeval a r) = _
  rw [← Polynomial.aeval_algHom_apply c, show c a = 0 from ha, Polynomial.coeff_zero_eq_eval_zero]
  simp [Polynomial.aeval_def, Polynomial.eval]

local notation "P" k => (Ideal.span {(Polynomial.X : Polynomial k)})
local instance (k : Type*) [Field k] : (P k).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

open Specs.SchemeFoundations.RelativeProjectiveSpace (lineIndex)
open Specs.SchemeFoundations.GluedAffineLines (chart origin)

private theorem infinityChartStalk (k : Type u) [Field k] : InfinityStalkComparison k := by
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec (CommRingCat.of k)) 1
  obtain ⟨e, he⟩ := RelativeProjectiveSpace.projectiveLine k C
  obtain ⟨a, ha, _, hcoord⟩ := he true
  let o := origin k
  letI : o.asIdeal.IsPrime := o.isPrime
  let j := chart k .inversion true ≫ e.hom
  letI : IsOpenImmersion j := by
    change IsOpenImmersion (chart k .inversion true ≫ e.hom)
    rw [← ha]
    infer_instance
  let i := asIso (j.stalkMap o) ≪≫ AlgebraicGeometry.Spec.stalkIso (CommRingCat.of (Polynomial k)) o
  exact ⟨C, e, a, ha, hcoord, i.commRingCatIsoToRingEquiv, fun _ ↦ rfl⟩

private theorem localArtinSchreier (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let A := Localization.AtPrime (P k)
    let t : A := algebraMap (Polynomial k) A Polynomial.X
    let U : PowerSeries k := (X : PowerSeries k) ^ p * (1 - X ^ (p - 1))⁻¹
    ∃ (g : A →ₐ[k] A) (val : A →ₐ[k] PowerSeries k) (s : Ω[A⁄k] ≃ₗ[A] A),
      IsLocalHom g.toRingHom ∧ val t = X ∧ val (g t) = U ∧
      g t * (1 - t ^ (p - 1)) = t ^ p ∧
      s (KaehlerDifferential.D k A t) = 1 ∧
      Ring.ord A (g t) = p ∧
      Module.length A (Ω[A⁄k] ⧸ Submodule.span A {KaehlerDifferential.D k A (g t)}) =
        ((2 * p - 2 : ℕ) : ℕ∞) ∧
      IsLocalHom val.toRingHom ∧ Ideal.span {t} = maximalIdeal A ∧
      IsUnit (1 - t ^ (p - 1)) := by
  let A := Localization.AtPrime (P k)
  let t : A := algebraMap (Polynomial k) A Polynomial.X
  let U : PowerSeries k := (X : PowerSeries k) ^ p * (1 - X ^ (p - 1))⁻¹
  have hp' : 1 < p := Fact.out (p := p.Prime) |>.one_lt
  have hp1 : p - 1 ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  let I : Ideal (Polynomial k) := P k
  let j := algebraMap (Polynomial k) A
  let pol : Polynomial k →ₐ[k] PowerSeries k := Polynomial.aeval X
  have hpol (r : I.primeCompl) : IsUnit (pol r) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [constantCoeff_polynomial_aeval PowerSeries.constantCoeff_X]
    apply Ne.isUnit
    exact fun h ↦ r.property (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h))
  let val : A →ₐ[k] PowerSeries k := IsLocalization.liftAlgHom hpol
  have hval (r : Polynomial k) : val (j r) = pol r :=
    IsLocalization.lift_eq hpol r
  have ht : val t = X := (hval _).trans (Polynomial.aeval_X X)
  have hlocal : IsLocalHom val.toRingHom := by
    constructor
    intro r hr
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj I.primeCompl r
    change r * j b = j a at hab
    have hv : IsUnit (pol a) := by
      rw [← hval, ← hab, map_mul, hval]
      exact hr.mul (hpol b)
    have ha : a ∈ I.primeCompl := by
      intro ham
      apply (PowerSeries.isUnit_iff_constantCoeff.mp hv).ne_zero
      rw [constantCoeff_polynomial_aeval PowerSeries.constantCoeff_X]
      exact Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp ham)
    exact isUnit_of_mul_isUnit_left (hab ▸ (IsLocalization.AtPrime.isUnit_to_map_iff A I a).2 ha)
  letI : IsLocalHom val.toRingHom := hlocal
  have htI : Ideal.span {t} = maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I]
    change Ideal.span {t} = (P k).map j
    rw [Ideal.map_span, Set.image_singleton]
  have ht0 : t ≠ 0 := fun h ↦ PowerSeries.X_ne_zero (ht.symm.trans
    ((congrArg val h).trans (map_zero val)))
  have hNF : ¬ IsField A := by
    exact fun h ↦ ht0 (Ideal.span_singleton_eq_bot.mp (htI.trans (IsLocalRing.isField_iff_maximalIdeal_eq.mp h)))
  have hprin : (maximalIdeal A).IsPrincipal := ⟨⟨t, htI.symm⟩⟩
  letI : IsDiscreteValuationRing A := ((IsDiscreteValuationRing.TFAE A hNF).out 5 1).mp hprin
  have ht' : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).2 htI.symm
  have hden : IsUnit (1 - t ^ (p - 1)) := by
    have hu : IsUnit (val (1 - t ^ (p - 1))) := by
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      rw [map_sub, map_one, map_pow, ht]
      simp [hp1]
    exact hlocal.map_nonunit _ hu
  let d := hden.unit
  have hd : (d : A) = 1 - t ^ (p - 1) := hden.unit_spec
  let u := t ^ p * (↑d⁻¹ : A)
  have hdenval : val (d : A) = 1 - X ^ (p - 1) := by rw [hd, map_sub, map_one, map_pow, ht]
  have hvInv : val (↑d⁻¹ : A) = (1 - X ^ (p - 1) : PowerSeries k)⁻¹ := by
    have hUnit : IsUnit (1 - X ^ (p - 1) : PowerSeries k) := by
      rw [← hdenval]
      exact d.isUnit.map val
    apply hUnit.mul_right_cancel
    rw [← hdenval, ← map_mul, Units.inv_mul, map_one, hdenval]
    symm
    exact PowerSeries.inv_mul_cancel _ (by simp [hp1])
  have hu : val u = U := by rw [map_mul, map_pow, ht, hvInv]
  let h : Polynomial k →ₐ[k] A := Polynomial.aeval u
  have hU0 : U.constantCoeff = 0 := by simp [U, hp0]
  have hval_eval (r : Polynomial k) : val (h r) = Polynomial.aeval U r := by
    rw [← Polynomial.aeval_algHom_apply val]
    exact congrArg (fun x : PowerSeries k ↦ Polynomial.aeval x r) hu
  have hhu (r : I.primeCompl) : IsUnit (h r) := by
    apply hlocal.map_nonunit (h r)
    change IsUnit (val (h r))
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hval_eval, constantCoeff_polynomial_aeval hU0]
    exact Ne.isUnit (fun hz ↦ r.property (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr hz)))
  let g : A →ₐ[k] A := IsLocalization.liftAlgHom hhu
  have hg (r : Polynomial k) : g (j r) = h r := IsLocalization.lift_eq hhu r
  have hgt : g t = u := (hg _).trans (Polynomial.aeval_X u)
  obtain ⟨s0⟩ := localizationDifferentialFrame k I
  obtain ⟨s, hs, hs'⟩ := differentialFrame val t ht s0
  have hw := artinSchreierInfinity k p
  change _ ∧ U.order = p ∧ _ ∧ (PowerSeries.derivative U).order = _ ∧ _ at hw
  have hl (r : A) (hr : val r ≠ 0) : Ring.ord A r = (val r).order := by
    rw [seriesOrder_eq_ord hr]
    exact (ord_preserved_in_coordinates val.toRingHom ht' ht
      (fun h : r = 0 ↦ hr ((congrArg val h).trans (map_zero val)))).symm
  have hgc : val (g t) = U := by rw [hgt, hu]
  have hdc : val (s (KaehlerDifferential.D k A (g t))) = PowerSeries.derivative U := by
    rw [hs', hgc]
  have hfrac : g t * (1 - t ^ (p - 1)) = t ^ p := by
    calc
      g t * (1 - t ^ (p - 1)) = u * (d : A) := congrArg₂ (· * ·) hgt hd.symm
      _ = _ := by simp [u, mul_assoc]
  refine ⟨g, val, s, ?_, ht, hgc, hfrac, hs, ?_, ?_, hlocal, htI, hden⟩
  · constructor
    intro r hr
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj I.primeCompl r
    change r * j b = j a at hab
    have he : g r * g (j b) = h a := by rw [← map_mul, hab, hg]
    have hh : IsUnit (h a) := by
      rw [← he, hg b]
      exact hr.mul (hhu b)
    have ha : a ∈ I.primeCompl := by
      intro ham
      have hc := (PowerSeries.isUnit_iff_constantCoeff.mp (hh.map val)).ne_zero
      rw [hval_eval, constantCoeff_polynomial_aeval hU0] at hc
      exact hc (Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp ham))
    exact isUnit_of_mul_isUnit_left (hab ▸ (IsLocalization.AtPrime.isUnit_to_map_iff A I a).2 ha)
  · have hz : val (g t) ≠ 0 := by
      rw [hgc]
      exact fun h ↦ ENat.natCast_ne_top _ (hw.2.1.symm.trans (PowerSeries.order_eq_top.mpr h))
    rw [hl _ hz, hgc]
    exact hw.2.1
  · have hspan : (Submodule.span A {KaehlerDifferential.D k A (g t)}).map s.toLinearMap =
        Ideal.span {s (KaehlerDifferential.D k A (g t))} := by
      rw [Submodule.map_span, Set.image_singleton]
      rfl
    rw [(Submodule.Quotient.equiv _ _ s hspan).length_eq]
    change Ring.ord A (s (KaehlerDifferential.D k A (g t))) = _
    have hz : val (s (KaehlerDifferential.D k A (g t))) ≠ 0 := by
      rw [hdc]
      exact fun h ↦ ENat.natCast_ne_top _ (hw.2.2.2.1.symm.trans (PowerSeries.order_eq_top.mpr h))
    rw [hl _ hz, hdc]
    exact hw.2.2.2.1


/-- The Artin–Schreier calculation in the localization at the reciprocal origin. -/
theorem artinSchreierStalk :
    Specs.SchemeFoundations.LocalRamificationOrders.artinSchreierStalk.{u} := by
  intro k _ _ p _ _
  obtain ⟨g, val, s, hg, ht, hu, hfrac, hs, hord, hlen, _, _, _⟩ := localArtinSchreier k p
  exact ⟨infinityChartStalk k, g, val, s, hg, ht, hu, hfrac, hs, hord, hlen⟩

/-- At infinity on the projective line, the Artin–Schreier map has
ramification index `p` and differential cokernel length `2 * p - 2`. -/
theorem artinSchreierProjectiveLine :
    Specs.SchemeFoundations.LocalRamificationOrders.artinSchreierProjectiveLine.{u} := by
  intro k _ _ p _ _
  let S := Spec (CommRingCat.of k)
  let Y := (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace S 1).left
  let q := (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace S 1).hom
  obtain ⟨C, e, a, f, hcharts, hbase, hpoly, hreciprocal, hproper, hsmooth, hdim,
    hfinite, hnonconstant, hsep⟩ := ArtinSchreierProjectiveCharts.artinSchreierCharts k p
  obtain ⟨hintegral, hseparable⟩ := hsep
  letI : IsIntegral Y := hintegral
  letI : IsProper q := hproper
  letI : Smooth q := hsmooth
  letI : IsFinite f := hfinite
  have hprojective : ClassicallyProjective q := ⟨1, 𝟙 Y, inferInstance, Category.id_comp q⟩
  let j := chart k .inversion true ≫ e.hom
  have hj : (a true).hom ≫ (C.opens (lineIndex true)).ι = j := (hcharts true).1
  letI : IsOpenImmersion j := by
    rw [← hj]
    infer_instance
  obtain ⟨hx, hfix, i, g, hi, hmap, hfrac⟩ :=
    ArtinSchreierInfinityStalk.normalizedInfinityStalk k p q j f
      (hcharts true).2.1 hbase hreciprocal
  obtain ⟨g₀, _, s, _, _, _, hfrac₀, hs, horder, hlength, _, hparameter, hunit⟩ :=
    localArtinSchreier k p
  let o := origin k
  letI : o.asIdeal.IsPrime := o.isPrime
  let A := Localization.AtPrime o.asIdeal
  let t : A := algebraMap (Polynomial k) A Polynomial.X
  have hvalue : g t = g₀ t := hunit.mul_right_cancel (hfrac.trans hfrac₀.symm)
  obtain ⟨hv, hindex, df, hdf, hcomp, hcoefficient⟩ :=
    RamificationStalkTransport.fixedPointOrders f q hbase hprojective hdim hnonconstant
      hseparable (j o) hx hfix i g hmap t hparameter s hs
  refine ⟨C, e, a, f, fun b ↦ ⟨(hcharts b).1, (hcharts b).2.2⟩,
    hbase, hpoly, hfinite, hnonconstant, ⟨hintegral, hseparable⟩, hx,
    hfix, i, g, hi, hmap, hfrac, hv, ?_, df, hdf, hcomp, hcoefficient, ?_⟩
  · exact hindex.trans (by rw [hvalue]; exact horder)
  · exact hcoefficient.trans (by rw [hvalue]; exact hlength)

end SchemeFoundations.LocalRamificationOrders
