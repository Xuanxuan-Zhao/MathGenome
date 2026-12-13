import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CompletedProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PowerSeries
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SeparatingProjection
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.FiniteAlgebraCompletion
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.FlatLocalCohenMacaulay
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral
import Batteries.Tactic.OpenPrivate

open IsLocalRing Specs.CommutativeAlgebraNotes.FiniteAlgebraCompletion
open CommutativeAlgebraNotes.FiniteAlgebraCompletion
open CommutativeAlgebraNotes.CoefficientRings
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.CompletedProjection

open private injective_of_finite_of_dimension from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.FinitePowerSeriesNormalization

open CommutativeAlgebraNotes
open scoped nonZeroDivisors

theorem localData (k B : Type u) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [IsNoetherianRing B]
    (hd : ringKrullDim B = 2) (m : Ideal B) [m.IsMaximal] :
    let A := LocalCompletion (Localization.AtPrime m)
    ringKrullDim A = 2 ∧ Function.Bijective
      ((residue A).comp ((algebraMap B A).comp (algebraMap k B))) := by
  let L := Localization.AtPrime m
  let A := LocalCompletion L
  have : Algebra.FiniteType k m.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k B m.ResidueField)
      m.algebraMap_residueField_surjective
  have : Module.Finite k m.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
  constructor
  · obtain ⟨d,h,r,e,_,eh,er,es⟩ := Dimension.affineHeight k B m
    have hr : r = 0 := by
      have hz : Algebra.trdeg k m.ResidueField = 0 := trdeg_eq_zero_iff.mpr inferInstance
      exact_mod_cast er.symm.trans hz
    subst r
    simp only [add_zero] at es
    subst d
    have hc := AdvCommAlg.CohenMacaulay.completion_dimension L L
    change Module.supportDim A A = Module.supportDim L L at hc
    simp only [Module.supportDim_self_eq_ringKrullDim] at hc
    change ringKrullDim A = 2
    rw [hc, IsLocalization.AtPrime.ringKrullDim_eq_height m L, eh]
    simpa using e.symm.trans hd
  · have h : Function.Bijective (algebraMap k m.ResidueField) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    convert (AdicCompletion.residueField_map_bijective L).comp h using 1
    ext x
    change residue A (algebraMap B A (algebraMap k B x)) =
      ResidueField.map (algebraMap L A) (algebraMap k m.ResidueField x)
    rw [IsScalarTower.algebraMap_apply k B m.ResidueField]
    change _ = ResidueField.map _ (residue L (algebraMap B L (algebraMap k B x)))
    rw [ResidueField.map_residue, ← IsScalarTower.algebraMap_apply B L A]

theorem normal (k B : Type u) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    (m : Ideal B) [m.IsMaximal] :
    let A := LocalCompletion (Localization.AtPrime m)
    IsDomain A ∧ IsIntegrallyClosed A := by
  let L := Localization.AtPrime m
  let A := LocalCompletion L
  have : IsIntegrallyClosed L :=
    isIntegrallyClosed_of_isLocalization _ _ m.primeCompl_le_nonZeroDivisors
  have hn := Regrings.normalCompletion L
    (Regrings.excellentConsequences L (Regrings.excellentFieldAlgebra k L)).2.2
    (fun p => ⟨inferInstance, isIntegrallyClosed_of_isLocalization _ _
      p.asIdeal.primeCompl_le_nonZeroDivisors⟩)
  obtain ⟨hi,hc⟩ := hn ⟨maximalIdeal A, inferInstance⟩
  let e : A ≃ₐ[A] Localization.AtPrime (maximalIdeal A) :=
    IsLocalization.atUnits A (maximalIdeal A).primeCompl (fun x ↦ by simpa using! fun a ↦ a)
  exact ⟨e.injective.isDomain e.toRingHom, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

/-- Evaluate with the structural coefficient field and a minimal system of generators. -/
theorem series (k : Type u) [Field k] [IsAlgClosed k]
    (p : Ideal (MvPolynomial (Fin 2) k)) [p.IsMaximal] :
    let R := LocalCompletion (Localization.AtPrime p)
    ringKrullDim R = 2 ∧ Nonempty (MvPowerSeries (Fin 2) k ≃ₐ[k] R) := by
  classical
  let P := MvPolynomial (Fin 2) k
  let L := Localization.AtPrime p
  let R := LocalCompletion L
  have hd : ringKrullDim P = 2 := by
    simp [P, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  obtain ⟨hR,hr⟩ := localData k P hd p
  refine ⟨hR, ?_⟩
  have : IsNoetherianRing R := P103.Ch07.CompletedNoetherian.completed_noetherian L _
  have hs : (maximalIdeal R).spanFinrank = 2 := by
    have hl : IsRegularLocalRing L := inferInstance
    have hc := AdvCommAlg.CohenMacaulay.completion_dimension L L
    change Module.supportDim R R = Module.supportDim L L at hc
    simp only [Module.supportDim_self_eq_ringKrullDim] at hc
    have hh := ((isRegularLocalRing_iff L).mp hl).trans (hc.symm.trans hR)
    rw [AdicCompletion.spanFinrank_maximalIdeal_eq]
    exact_mod_cast hh
  obtain ⟨s,he,hg⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (p := maximalIdeal R) (IsNoetherian.noetherian _)
  let e := (Finset.equivFinOfCardEq (he.trans hs)).symm
  let x := fun i : Fin 2 => (e i : R)
  have hx : Ideal.span (Set.range x) = maximalIdeal R := by
    have eq : Set.range x = (s : Set R) := by
      ext a
      exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
        fun ha => ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
    rw [eq]; exact hg
  have hb : Function.Bijective (ResidueField.map (algebraMap k R)) := by
    refine ⟨RingHom.injective _, fun b => ?_⟩
    obtain ⟨a, ha⟩ := hr.2 b
    refine ⟨residue k a, ?_⟩
    rw [ResidueField.map_residue, IsScalarTower.algebraMap_apply k P R]
    exact ha
  obtain ⟨F,hF,_,hC,_,hb',_,hm⟩ := PowerSeriesEvaluation.evaluation k R
    (algebraMap k R) hb 2 x (fun i => hx ▸ Ideal.subset_span (Set.mem_range_self i))
  rw [maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, hx] at hm
  let S := MvPowerSeries (Fin 2) k
  obtain ⟨_,hreg,hcomplete,_,hS,_⟩ := CompleteRegularPowerSeries.overField k 2
  let : Algebra S R := F.toAlgebra
  have hf : Function.Surjective F :=
    surjectiveOfMaximalIdealAndResidue (A := S) (B := R) hm hb'.2
  have hi := injective_of_finite_of_dimension F (.of_surjective F hf) 2 hS hR
  exact ⟨AlgEquiv.ofBijective ({ F with commutes' := hC } : S →ₐ[k] R) ⟨hi,hf⟩⟩

section Product
variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B] [Module.Finite P B]
    [IsNoetherianRing P] [IsNoetherianRing B] (p : Ideal P) [p.IsPrime] (q : PrimesOver p B)

/-- Project the canonical completed tensor product decomposition onto one factor. -/
theorem factorFinite : (fromBaseCompletion p q).toRingHom.Finite := by
  classical
  let R := LocalCompletion (Localization.AtPrime p)
  let A := Factor p q
  let := (fromBaseCompletion p q).toRingHom.toAlgebra
  let f : (R ⊗[P] B) →ₐ[R] A :=
    { ((Pi.evalRingHom _ q).comp (decomposition p (B := B)).toRingEquiv.toRingHom) with
      commutes' := fun r => decomposition_tmul_one p r q }
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨z,hz⟩ := (decomposition p (B := B)).surjective (Pi.single q a)
    exact ⟨z, (congrFun hz q).trans (by simp)⟩
  exact Module.Finite.of_surjective f.toLinearMap hf
end Product

theorem sepMap {D E K L : Type u} [Field D] [Field E] [Field K] [Field L]
    [Algebra D E] [Algebra K L] [Algebra.IsSeparable D E] (j : E →+* L)
    (h : ∀ d : D, j (algebraMap D E d) ∈ (algebraMap K L).fieldRange)
    (x : E) : IsSeparable K (j x) := by
  let f : D →+* (algebraMap K L).fieldRange :=
    (j.comp (algebraMap D E)).codRestrict _ h
  let g := (algebraMap K L).rangeRestrictFieldEquiv.symm.toRingHom.comp f
  let := g.toAlgebra
  let := (j.comp (algebraMap D E)).toAlgebra
  have : IsScalarTower D K L := IsScalarTower.of_algebraMap_eq fun d =>
    ((algebraMap K L).rangeRestrictFieldEquiv_apply_symm_apply (f d)).symm
  let i : E →ₐ[D] L := { j with commutes' := fun _ => rfl }
  exact IsSeparable.tower_top K (IsSeparable.map i i.injective
    (Algebra.IsSeparable.isSeparable D x))

theorem sepAdjoin {k E K L : Type u} [Field k] [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra K L] (s : Set E)
    [Algebra.IsSeparable (IntermediateField.adjoin k s) E] (j : E →+* L)
    (hc : ∀ a : k, j (algebraMap k E a) ∈ (algebraMap K L).fieldRange)
    (hx : ∀ x ∈ s, j x ∈ (algebraMap K L).fieldRange)
    (x : E) : IsSeparable K (j x) := by
  apply sepMap (D := IntermediateField.adjoin k s) j _ x
  rintro ⟨y,hy⟩
  change j y ∈ (algebraMap K L).fieldRange
  induction hy using IntermediateField.adjoin_induction with
  | mem a ha => exact hx a ha
  | algebraMap a => exact hc a
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | inv _ _ ha => rw [map_inv₀]; exact inv_mem ha

section Product
variable {P B : Type u} [CommRing P] [CommRing B] [Algebra P B] [Module.Finite P B]
    [IsNoetherianRing P] [IsNoetherianRing B] (p : Ideal P) [p.IsPrime] (q : PrimesOver p B)

theorem factorCompat (y : P) :
    fromBaseCompletion p q (algebraMap P (LocalCompletion (Localization.AtPrime p)) y) =
      algebraMap B (Factor p q) (algebraMap P B y) := by
  let R := LocalCompletion (Localization.AtPrime p)
  rw [← decomposition_tmul_one, ← decomposition_one_tmul]
  have e : algebraMap P R y ⊗ₜ[P] (1 : B) = (1 : R) ⊗ₜ[P] algebraMap P B y := by
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul y (1 : R) (1 : B))
  rw [e]

theorem factorSpan (T : Factor p q → Prop)
    (ha : ∀ a b, T a → T b → T (a+b))
    (ht : ∀ r b, T (fromBaseCompletion p q r * algebraMap B (Factor p q) b))
    (a : Factor p q) : T a := by
  classical
  obtain ⟨z,hz'⟩ := (decomposition p (B := B)).surjective (Pi.single q a)
  have e : decomposition p z q = a := (congrFun hz' q).trans (by simp)
  rw [← e]
  clear hz' e
  induction z using TensorProduct.inductionOn with
  | tmul r b => exact ht r b
  | add x y hx hy => rw [map_add, Pi.add_apply]; exact ha _ _ hx hy
end Product

theorem factorInjection (B : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (m : Ideal B) [m.IsPrime] :
    Function.Injective (algebraMap B (LocalCompletion (Localization.AtPrime m))) := by
  let L := Localization.AtPrime m
  rw [IsScalarTower.algebraMap_eq B L (LocalCompletion L)]
  exact (AdicCompletion.of_injective (maximalIdeal L) L).comp
    (IsLocalization.injective L m.primeCompl_le_nonZeroDivisors)

/-- The image of the separating field lies in Frac R. Hence elements from B
are separable after scalar extension. Pure tensors generate the factor additively,
so the separable closure in Frac A contains A and therefore every fraction. -/
theorem generic (k B R A : Type u) [Field k] [CommRing B] [IsDomain B] [Algebra k B]
    [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A] [Algebra B A]
    [Module.Finite R A] [Module.IsTorsionFree R A]
    (g : MvPolynomial (Fin 2) k →ₐ[k] B)
    (hs : Algebra.IsSeparable (IntermediateField.adjoin k
      (Set.range fun i => algebraMap B (FractionRing B) (g (MvPolynomial.X i)))) (FractionRing B))
    (hb : Function.Injective (algebraMap B A))
    (hc : ∀ y, ∃ r : R, algebraMap R A r = algebraMap B A (g y))
    (ht : ∀ T : A → Prop, (∀ a b, T a → T b → T (a+b)) →
      (∀ r b, T (algebraMap R A r * algebraMap B A b)) → ∀ a, T a) :
    ∃ (_ : Algebra (FractionRing R) (FractionRing A)),
        (∀ r : R, algebraMap (FractionRing R) (FractionRing A) (algebraMap R _ r) =
          algebraMap A _ (algebraMap R A r)) ∧
        Module.Finite (FractionRing R) (FractionRing A) ∧
        Algebra.IsSeparable (FractionRing R) (FractionRing A) := by
  let K := FractionRing R
  let L := FractionRing A
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp (FaithfulSMul.algebraMap_injective R A)
  let i : K →+* L := IsFractionRing.lift hi
  let := i.toAlgebra
  have he (r : R) : algebraMap K L (algebraMap R K r) = algebraMap R L r :=
    IsFractionRing.lift_algebraMap hi r
  have : IsScalarTower R K L := .of_algebraMap_eq fun r => (he r).symm
  refine ⟨i.toAlgebra, fun r => (he r).trans (IsScalarTower.algebraMap_apply R A L r),
    Module.Finite.of_isLocalization R A R⁰, ?_⟩
  let f := (algebraMap A L).comp (algebraMap B A)
  have hf : Function.Injective f := (IsFractionRing.injective A L).comp hb
  let j : FractionRing B →+* L := IsFractionRing.lift hf
  have hj (b : B) : j (algebraMap B (FractionRing B) b) = algebraMap A L (algebraMap B A b) :=
    IsFractionRing.lift_algebraMap hf b
  have hy (y) : j (algebraMap B (FractionRing B) (g y)) ∈ (algebraMap K L).fieldRange := by
    obtain ⟨r,hr⟩ := hc y
    rw [hj, ← hr]
    exact ⟨algebraMap R K r, (he r).trans (IsScalarTower.algebraMap_apply R A L r)⟩
  have hsep (b : B) : algebraMap A L (algebraMap B A b) ∈ separableClosure K L := by
    rw [← hj, mem_separableClosure_iff]
    refine sepAdjoin (k := k) (Set.range fun i => algebraMap B (FractionRing B) (g (MvPolynomial.X i)))
      j (fun a => ?_) ?_ _
    · rw [IsScalarTower.algebraMap_apply k B (FractionRing B), ← g.commutes]
      exact hy _
    · rintro _ ⟨z,rfl⟩
      exact hy _
  have hall : ∀ a : A, algebraMap A L a ∈ separableClosure K L := by
    refine ht _ (fun a b ha hb => ?_) (fun r b => ?_)
    · rw [map_add]; exact add_mem ha hb
    · rw [map_mul, ← IsScalarTower.algebraMap_apply R A L, ← he]
      exact mul_mem ((separableClosure K L).algebraMap_mem _) (hsep b)
  constructor
  intro z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective A z
  exact mem_separableClosure_iff.mp (div_mem (hall x) (hall y))

/-- The completed projection is finite by the product formula. Equality of
dimensions forces the kernel to vanish, giving torsion freeness since A is a domain. -/
theorem completedProjection : Specs.GeoVolumeTwo.CompletedProjection.completedProjection.{u} := by
  intro k B _ _ _ _ _ _ _ hd g _ hg hs m hm
  let P := MvPolynomial (Fin 2) k
  let := g.toAlgebra
  have hf : Module.Finite P B := hg
  have hB : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let p := m.comap g
  have hp : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  let q : PrimesOver p B := ⟨⟨m, hm.isPrime⟩, rfl⟩
  let R := LocalCompletion (Localization.AtPrime p)
  let A := Factor p q
  have : q.1.asIdeal.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q.1.asIdeal
  let F := (fromBaseCompletion p q).toRingHom
  let := F.toAlgebra
  obtain ⟨hr,⟨e⟩⟩ := series k p
  have : IsDomain (MvPowerSeries (Fin 2) k) := (CompleteRegularPowerSeries.overField k 2).1
  have hR : IsDomain R := e.symm.injective.isDomain e.symm.toRingHom
  obtain ⟨ha,hres⟩ := localData k B hd m
  obtain ⟨hA,hn⟩ := normal k B m
  have hno : IsNoetherianRing A :=
    P103.Ch07.CompletedNoetherian.completed_noetherian (Localization.AtPrime m) _
  have hfin : F.Finite := factorFinite p q
  have hi := injective_of_finite_of_dimension F hfin 2 hr ha
  have htf : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Module.Finite R A := hfin
  refine ⟨⟨e⟩,ha,hno,inferInstance,hres,hfin.to_isIntegral.isLocalHom hi,hi,hfin,htf,
    hR,hA,hn,?_⟩
  exact generic k B R A g hs (factorInjection B m)
    (fun y => ⟨algebraMap P R y, factorCompat p q y⟩) (factorSpan p q)

end GeoVolumeTwo.CompletedProjection
