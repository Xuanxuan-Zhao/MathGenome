import Mathlib.RingTheory.AdicCompletion.Noetherian
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteComplete
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PowerSeries
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.TotalQuotientProduct
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Localization.Finiteness

open IsLocalRing AdvCommAlg.Normality CommutativeAlgebraNotes.CoefficientRings
open scoped nonZeroDivisors
namespace GeoVolumeTwo.FiniteComplete
universe u v w

theorem finite_left {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsNoetherianRing A] (f : A →+* B) (g : B →+* C)
    (hi : Function.Injective g) (h : (g.comp f).Finite) : f.Finite := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  have : Module.Finite A C := h
  let i : B →ₐ[A] C := { g with commutes' := fun _ => rfl }
  exact Module.Finite.of_injective i.toLinearMap hi

attribute [local instance] closedFiberAlgebra in
theorem finite_local {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hr : (ResidueField.map (algebraMap A B)).Finite)
    (h : (extendedMaximalIdeal A B).radical = maximalIdeal B) : Module.Finite A B := by
  let J := extendedMaximalIdeal A B
  have hj : J ≤ maximalIdeal B := Ideal.le_radical.trans h.le
  let q : (B ⧸ J) →ₐ[ResidueField A] ResidueField B :=
    { Ideal.Quotient.factor hj with
      commutes' := by
        intro x
        obtain ⟨a,rfl⟩ := residue_surjective x
        rfl }
  have : Module.Finite (ResidueField A) (ResidueField B) := by
    rw [← RingHom.finite_algebraMap]
    have he : algebraMap (ResidueField A) (ResidueField B) = ResidueField.map (algebraMap A B) := by
      ext x
      obtain ⟨a,rfl⟩ := residue_surjective x
      rfl
    rwa [he]
  apply finiteOfFiniteClosedFiber h
  apply Module.finite_of_surjective_of_ker_le_nilradical q
    (Ideal.Quotient.factor_surjective hj) _ (IsNoetherian.noetherian _)
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hb : b ∈ maximalIdeal B := Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk (maximalIdeal B) b = 0 from hx)
  obtain ⟨n,hn⟩ := show b ∈ J.radical by rwa [h]
  exact ⟨n, (map_pow (Ideal.Quotient.mk J) b n).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩

theorem finite_frobenius (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (p : ℕ) [ExpChar A p] [ExpChar (ResidueField A) p]
    (hr : (frobenius (ResidueField A) p).Finite) : (frobenius A p).Finite := by
  let f := frobenius A p
  have : IsLocalHom f := ⟨fun _ => (isUnit_pow_iff (expChar_pos A p).ne').mp⟩
  have he : ResidueField.map f = frobenius (ResidueField A) p := by
    ext x
    obtain ⟨a,rfl⟩ := residue_surjective x
    rw [ResidueField.map_residue, frobenius_def, map_pow]
    rfl
  have hj : ((maximalIdeal A).map f).radical = maximalIdeal A := by
    refine le_antisymm ((Ideal.radical_mono (map_maximalIdeal_le f)).trans
      (Ideal.IsPrime.radical (inferInstance : (maximalIdeal A).IsPrime)).le) ?_
    exact fun a ha => ⟨p, Ideal.mem_map_of_mem f ha⟩
  rw [← he] at hr
  exact @finite_local A A _ _ _ _ _ _ _ _ f.toAlgebra ‹IsLocalHom f› hr hj

theorem finite_pure (D E L : Type*) [CommRing D] [IsNoetherianRing D]
    [Field E] [Field L] [Algebra D E] [Algebra D L] [Algebra E L] [IsScalarTower D E L]
    [IsPurelyInseparable.HasExponent E L]
    (p : ℕ) [ExpChar D p] [ExpChar E p] (hf : (frobenius D p).Finite)
    [Module.Finite D (integralClosure D E)] :
    Module.Finite D (integralClosure D L) := by
  let n := IsPurelyInseparable.exponent E L
  let g := IsPurelyInseparable.iterateFrobenius E L p (n := n) le_rfl
  have hg (x : L) : algebraMap E L (g x) = x ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius E p le_rfl x
  let i : integralClosure D L →+* integralClosure D E :=
    (g.comp (integralClosure D L).val.toRingHom).codRestrict _ fun x => by
      change IsIntegral D (g x.val)
      rw [← isIntegral_algebraMap_iff (B := L), hg]
      exact (show IsIntegral D x.val from x.property).pow _
  rw [← RingHom.finite_algebraMap]
  apply finite_left _ i (fun x y h => Subtype.ext (g.injective (congrArg Subtype.val h)))
  have he : i.comp (algebraMap D (integralClosure D L)) =
      (algebraMap D (integralClosure D E)).comp (iterateFrobenius D p n) := by
    ext a
    change g (algebraMap D L a) = algebraMap D E (a ^ p ^ n)
    apply (algebraMap E L).injective
    rw [hg, ← IsScalarTower.algebraMap_apply, map_pow]
  rw [he]
  apply (RingHom.finite_algebraMap.mpr inferInstance).comp
  clear he
  suffices ∀ m, (iterateFrobenius D p m).Finite from this n
  intro m
  induction m with
  | zero => rw [iterateFrobenius_zero]; exact RingHom.Finite.id _
  | succ m ih => rw [iterateFrobenius_add, iterateFrobenius_one]; exact ih.comp hf

theorem finite_normal (D K L : Type*) [CommRing D] [IsNoetherianRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Field K] [Field L] [Algebra D K] [IsFractionRing D K]
    [Algebra D L] [Algebra K L] [IsScalarTower D K L] [Module.Finite K L]
    (p : ℕ) [ExpChar D p] (hf : (frobenius D p).Finite) :
    Module.Finite D (integralClosure D L) := by
  let E := separableClosure K L
  let : Algebra D E := Algebra.compHom E (algebraMap D K)
  have : IsScalarTower D K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D E L := IsScalarTower.to₁₃₄ D K E L
  have : Module.Finite D (integralClosure D E) := IsIntegralClosure.finite D K E _
  have : IsPurelyInseparable E L := separableClosure.isPurelyInseparable K L
  have : ExpChar K p := expChar_of_injective_ringHom (IsFractionRing.injective D K) p
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap K E).injective p
  exact finite_pure D E L p hf

theorem finite_over_parameters (D A K L : Type*) [CommRing D] [IsNoetherianRing D]
    [IsDomain D] [IsIntegrallyClosed D] [CommRing A] [IsDomain A]
    [Algebra D A] [Module.Finite D A] [FaithfulSMul D A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (p : ℕ) [ExpChar D p] (hf : (frobenius D p).Finite) :
    Module.Finite A (integralClosure A L) := by
  let F := FractionRing D
  let : Algebra D K := Algebra.compHom K (algebraMap D A)
  let : Algebra D L := Algebra.compHom L (algebraMap D A)
  have : IsScalarTower D A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D K L := IsScalarTower.to₁₃₄ D A K L
  have hi : Function.Injective (algebraMap D K) :=
    (IsFractionRing.injective A K).comp (FaithfulSMul.algebraMap_injective D A)
  let : Algebra F K := (IsFractionRing.lift (K := F) hi).toAlgebra
  let : Algebra F L := Algebra.compHom L (algebraMap F K)
  have : IsScalarTower D F K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := F) hi x).symm
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D F L := IsScalarTower.to₁₂₄ D F K L
  have : Module.Finite F K := Module.Finite.of_isLocalization D A D⁰
  have : Module.Finite F L := Module.Finite.trans K L
  have : Module.Finite D (integralClosure D L) := finite_normal D F L p hf
  let i : integralClosure A L →+* integralClosure D L :=
    (integralClosure A L).val.toRingHom.codRestrict _ fun x =>
      isIntegral_trans (R := D) x.val (show IsIntegral A x.val from x.property)
  rw [← RingHom.finite_algebraMap]
  apply RingHom.Finite.of_comp_finite (f := algebraMap D A)
  apply finite_left _ i (fun _ _ h => Subtype.ext (congrArg (fun z : integralClosure D L => z.val) h))
  exact (RingHom.finite_algebraMap (A := D) (B := integralClosure D L)).mpr inferInstance

theorem finite_frobenius_surjective {k l : Type*} [CommRing k] [CommRing l]
    (f : k →+* l) (hs : Function.Surjective f) (p : ℕ) [ExpChar k p] [ExpChar l p]
    (h : (frobenius k p).Finite) : (frobenius l p).Finite := by
  apply RingHom.Finite.of_comp_finite (f := f)
  have he : (frobenius l p).comp f = f.comp (frobenius k p) :=
    RingHom.ext fun x => (map_pow f x p).symm
  rw [he]
  exact (RingHom.Finite.of_surjective f hs).comp h

theorem domain : Specs.GeoVolumeTwo.FiniteComplete.domain.{u,v,w} := by
  intro A _ _ _ _ _ hc hf K _ _ _ L _ _ _ _ _
  obtain ⟨d, _, hd, _⟩ := P103.Ch06.SystemsParameters.local_ring_parameters A
  let k := ResidueField A
  obtain ⟨_, F, _, _, _, _, hi, hfin, _⟩ :=
    PowerSeries.finiteNormalization A d hd hc k (RingEquiv.refl k)
  let D := MvPowerSeries (Fin d) k
  obtain ⟨_, hr, ht, _, _, _, _, e, _⟩ :=
    CommutativeAlgebraNotes.CompleteRegularPowerSeries.overField k d
  have : IsRegularLocalRing D := hr
  have : IsAdicComplete (maximalIdeal D) D := ht
  have : IsIntegrallyClosed D := (RegDepth.normal_iff_integrallyClosed D).mp
    (RegDepth.normal_of_regular D fun q =>
      AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime D q.asIdeal)
  let : Algebra D A := F.toAlgebra
  have : Module.Finite D A := hfin
  have : FaithfulSMul D A := (faithfulSMul_iff_algebraMap_injective D A).mpr hi
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have hk : (frobenius k p).Finite := by
    cases hp with
    | zero =>
      have h : frobenius k 1 = RingHom.id k := RingHom.ext fun x => pow_one x
      rw [h]
      exact RingHom.Finite.id _
    | prime h =>
      have : Fact p.Prime := ⟨h⟩
      exact hf p
  have : ExpChar D p := expChar_of_injective_ringHom
    (MvPowerSeries.C : k →+* D).injective p
  have : ExpChar (ResidueField D) p := expChar_of_injective_ringHom e.symm.toRingHom.injective p
  exact finite_over_parameters D A K L p
    (finite_frobenius D p (finite_frobenius_surjective e.symm.toRingHom e.symm.surjective p hk))

theorem finite_component (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A]
    (hc : ringChar (ResidueField A) = ringChar A)
    (hf : ∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p],
      (frobenius (ResidueField A) p).Finite)
    (P : Ideal A) [P.IsPrime] :
    Module.Finite (A ⧸ P) (integralClosure (A ⧸ P) (FractionRing (A ⧸ P))) := by
  let B := A ⧸ P
  let f := Ideal.Quotient.mk P
  have : IsLocalRing B := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  have : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal B) B := by
    have he : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B :=
      map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective
    rw [← he, IsAdicComplete.map_algebraMap_iff]
    have hs : Function.Surjective (Algebra.linearMap A B) := Ideal.Quotient.mk_surjective
    have : IsPrecomplete (maximalIdeal A) B := by
      apply AdicCompletion.of_surjective_iff.mp
      intro x
      obtain ⟨y,rfl⟩ := AdicCompletion.map_surjective (maximalIdeal A) hs x
      obtain ⟨z,rfl⟩ := AdicCompletion.of_surjective (maximalIdeal A) A y
      exact ⟨_, (AdicCompletion.map_of _ _ z).symm⟩
    exact IsAdicComplete.mk
  let g := ResidueField.map f
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨b,rfl⟩ := residue_surjective x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨residue A a, ResidueField.map_residue f a⟩
  have he : ringChar (ResidueField B) = ringChar (ResidueField A) := by
    have := charP_of_injective_ringHom g.injective (ringChar (ResidueField A))
    exact ringChar.eq _ _
  refine domain B ?_ ?_ (FractionRing B) (FractionRing B)
  · exact Nat.dvd_antisymm (CharP.dvd_of_ringHom (residue B) _ _)
      (by rw [he, hc]; exact CharP.dvd_of_ringHom f _ _)
  · intro p _ _
    have hp : ringChar (ResidueField A) = p := he.symm.trans (ringChar.eq _ p)
    have : CharP (ResidueField A) p := hp ▸ ringChar.charP _
    exact finite_frobenius_surjective g hs p (hf p)

theorem finite_product (A T : Type*) [CommRing A] [IsNoetherianRing A]
    [CommRing T] [Algebra A T] {ι : Type*} [Finite ι]
    (B K : ι → Type*) [∀ i, CommRing (B i)] [∀ i, CommRing (K i)]
    [∀ i, Algebra A (B i)] [∀ i, Module.Finite A (B i)]
    [∀ i, Algebra (B i) (K i)]
    (hf : ∀ i, Module.Finite (B i) (integralClosure (B i) (K i)))
    (e : T ≃+* (∀ i, K i))
    (he : ∀ a i, e (algebraMap A T a) i =
      algebraMap (B i) (K i) (algebraMap A (B i) a)) :
    Module.Finite A (integralClosure A T) ∧
    ∀ z, z ∈ integralClosure A T ↔ ∀ i, e z i ∈ integralClosure (B i) (K i) := by
  let C (i : ι) := integralClosure (B i) (K i)
  let : ∀ i, Algebra A (K i) := fun i => Algebra.compHom _ (algebraMap A (B i))
  let : ∀ i, Algebra A (C i) := fun i => Algebra.compHom _ (algebraMap A (B i))
  have : ∀ i, IsScalarTower A (B i) (K i) := fun i =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : ∀ i, IsScalarTower A (B i) (C i) := fun i =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : ∀ i, Module.Finite A (C i) := fun i => Module.Finite.trans (B i) (C i)
  let g : T →ₐ[A] (∀ i, K i) := { e.toRingHom with commutes' := fun a => funext (he a) }
  let j : (∀ i, C i) →ₐ[A] (∀ i, K i) :=
    AlgHom.pi fun i =>
      (show C i →ₐ[A] K i from
        { (integralClosure (B i) (K i)).val.toRingHom with commutes' := fun _ => rfl }).comp
        (Pi.evalAlgHom A (fun t => ↥(C t)) i)
  have h (z : T) (hz : z ∈ integralClosure A T) (i : ι) : e z i ∈ C i := by
    have hi : IsIntegral A (e z i) :=
      (show IsIntegral A z from hz).map ((Pi.evalAlgHom A K i).comp g)
    exact hi.tower_top (A := B i)
  constructor
  · let l : integralClosure A T →ₐ[A] (∀ i, C i) :=
      AlgHom.pi fun i =>
        { toRingHom := ((Pi.evalAlgHom A K i).comp (g.comp (integralClosure A T).val)).toRingHom.codRestrict
            (C i) fun x => h x.val x.property i
          commutes' := fun a => Subtype.ext (he a i) }
    apply Module.Finite.of_injective l.toLinearMap
    intro x y hxy
    exact Subtype.ext (e.injective (congrArg j (show l x = l y from hxy)))
  · intro z
    refine ⟨h z, fun hz => ?_⟩
    apply (isIntegral_algHom_iff g e.injective).mp
    exact (IsIntegral.of_finite A (show ∀ i, C i from fun i => ⟨e z i, hz i⟩)).map j

theorem reduced : Specs.GeoVolumeTwo.FiniteComplete.reduced.{u} := by
  intro A _ _ _ _ _ hc hf
  obtain ⟨e, he, _⟩ := existsUnique_totalQuotientEquiv A
  have : Finite (MinimalPrime A) := finite_minimalPrime_family A
  obtain ⟨h, hm⟩ := finite_product A (FractionRing A)
    (fun p : MinimalPrime A => A ⧸ p.val) (MinimalFraction A)
    (fun p => finite_component A hc hf p.val) e he
  exact ⟨h, e, he, hm⟩

end GeoVolumeTwo.FiniteComplete
