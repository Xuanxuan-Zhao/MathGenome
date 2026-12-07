import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SpecializationTorAlgebra
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.OneSpecialFibreTor
import Batteries.Tactic.OpenPrivate

open CategoryTheory
open scoped TensorProduct Pointwise
open P103.Specs.Ch12.TorBaseChange (coefficientTensorFunctor)
open P103.Ch12.TorBaseChange (firstTorEquiv homologyIso)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport
  (flatTorBaseChangeEquiv koszulHomologyTorEquiv torRightEquiv)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open CommutativeAlgebraNotes.Intersection.OneSpecialFibreTor.Specs
  (SpecialFibre killedModule reduceModule reducedTor)

universe u

namespace SchemeFoundations.SpecializationTorAlgebra

noncomputable section

/-- The two-term resolution for a parameter gives vanishing of positive
Tor on modules on which the parameter acts injectively. -/
lemma torParameterVanishes {R : Type u} [CommRing R] [IsLocalRing R] (t : R)
    (ht : IsSMulRegular R t) (hm : t ∈ IsLocalRing.maximalIdeal R)
    (N : ModuleCat.{u} R) (hN : IsSMulRegular N t) (j : ℕ) (hj : 0 < j) :
    Subsingleton (Tor (ModuleCat.of R (R ⧸ Ideal.span {t})) N j) := by
  have hReg : RingTheory.Sequence.IsRegular R [t] :=
    RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
      (fun r hr ↦ (List.mem_singleton.mp hr).symm ▸ hm)
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff R t).mpr ht)
  have hWeak := (RingTheory.Sequence.isWeaklyRegular_singleton_iff N t).mpr hN
  have hH := AdvCommAlg.Koszul.weaklyRegular_acyclic N [t] hWeak j hj
  rw [← Ideal.ofList_singleton t]
  exact (koszulHomologyTorEquiv N [t] hReg j).symm.injective.subsingleton

open private exists_bounded_free_resolution quotientResolution quotientComplexIso
  coefficientHomologyEquiv restrictEquiv length_restriction
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.OneSpecialFibreTor

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option linter.style.haveILetI false in
/-- Tor with a module on the fibre is computed there when the other module
is regular for the parameter. -/
theorem torLength_eq_fiber {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (t : R) (ht : IsSMulRegular R t) (M N : ModuleCat.{u} R) [Module.Finite R N]
    (hM : Module.IsTorsionBy R M t) (hN : IsSMulRegular N t) (j : ℕ) :
    Module.length R (Tor M N j) = Module.length (SpecialFibre t) (reducedTor hM N j) := by
  obtain ⟨Q, _, hQ, _⟩ := exists_bounded_free_resolution N
  let A := SpecialFibre t
  let Q' := quotientResolution t Q (fun n => (hQ n).2) ht hN
  letI : Module A M := hM.module
  letI : IsScalarTower R A M :=
    Module.IsTorsionBySet.isScalarTower ((Module.isTorsionBySet_span_singleton_iff t).mpr hM)
  have hproj : Q.IsProjective := fun n => by
    let := (hQ n).2
    infer_instance
  have hproj' : Q'.IsProjective := fun n => by
    let := (hQ n).2
    exact inferInstanceAs (Module.Projective A (QuotSMulTop t (Q.complex.X n)))
  let e := ((coefficientTensorFunctor A A M).mapHomologicalComplex (ComplexShape.down ℕ)).mapIso
    (quotientComplexIso t Q.complex)
  let eA := (torRightEquiv (killedModule hM) (reduceModule t N) Q' hproj' j).trans
    ((homologyIso e j).trans (firstTorEquiv Q M j))
  let eR := (torRightEquiv M N Q hproj j).trans
    ((coefficientHomologyEquiv (S := A) Q.complex M j).trans (restrictEquiv eA.symm))
  change Tor M N j ≃ₗ[R] RestrictScalars R (SpecialFibre t) (reducedTor hM N j) at eR
  exact eR.length_eq.trans (length_restriction t (reducedTor hM N j))

open P103.Specs.Ch11.TorBalance (commRightFunctor)
open P103.Ch11.ExtTorDefinitions (resolutionFamily torMaps tor_linear)

/-- The canonical Tor maps take a pair of module isomorphisms to a linear equivalence. -/
private def torCongr {R : Type u} [CommRing R] {M M' N N' : ModuleCat.{u} R}
    (e : M ≅ M') (f : N ≅ N') (j : ℕ) : Tor M N j ≃ₗ[R] Tor M' N' j := by
  let F := commRightFunctor R
  let P := resolutionFamily Rᵐᵒᵖ (F.obj M)
  let Q := resolutionFamily Rᵐᵒᵖ (F.obj M')
  let E := torMaps (R := R) j
  refine
    { toFun := E.map P Q (F.map e.hom) f.hom
      invFun := E.map Q P (F.map e.inv) f.inv
      map_add' := (E.map P Q (F.map e.hom) f.hom).map_add
      map_smul' := tor_linear R j E P Q (F.map e.hom) f.hom
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    have h := E.comp P Q P (F.map e.hom) (F.map e.inv) f.hom f.inv
    rw [← F.map_comp, e.hom_inv_id, F.map_id, f.hom_inv_id, E.id] at h
    exact (LinearMap.congr_fun h x).symm
  · intro x
    have h := E.comp Q P Q (F.map e.inv) (F.map e.hom) f.inv f.hom
    rw [← F.map_comp, e.inv_hom_id, F.map_id, f.inv_hom_id, E.id] at h
    exact (LinearMap.congr_fun h x).symm

/-- Extending a restricted module back along a surjective algebra map recovers it. -/
private def tensorRestrictedEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Surjective (algebraMap R S)) (M : ModuleCat.{u} S) :
    (S ⊗[R] (ModuleCat.restrictScalars (algebraMap R S)).obj M) ≃ₗ[S] M := by
  letI : Module R M := Module.restrictScalars R S M
  letI : IsScalarTower R S M := IsScalarTower.restrictScalars R S M
  let f := (LinearMap.id : M →ₗ[R] M).liftBaseChange S
  change (S ⊗[R] M) ≃ₗ[S] M
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · have hf : ((TensorProduct.mk R S M) 1).comp (f.restrictScalars R) = LinearMap.id := by
      apply TensorProduct.ext'
      intro s m
      obtain ⟨r, rfl⟩ := h s
      change (1 : S) ⊗ₜ[R] ((algebraMap R S r) • m) = algebraMap R S r ⊗ₜ[R] m
      rw [IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    exact (show Function.LeftInverse (TensorProduct.mk R S M 1) f from
      fun z => LinearMap.congr_fun hf z).injective
  · intro m
    exact ⟨(1 : S) ⊗ₜ[R] m, by simp [f]⟩

/-- Restriction along a bijective algebra map preserves each Tor length. -/
theorem torLength_of_bijective_algebraMap :
    Specs.SchemeFoundations.SpecializationTorAlgebra.torLengthOfBijectiveAlgebraMap.{u} := by
  intro R S _ _ _ h M N j
  let eRS := LinearEquiv.ofBijective (Algebra.linearMap R S) h
  let : Module.Flat R S := Module.Flat.of_linearEquiv eRS.symm
  let M' := (ModuleCat.restrictScalars (algebraMap R S)).obj M
  let N' := (ModuleCat.restrictScalars (algebraMap R S)).obj N
  let P := resolutionFamily R M'
  let T := Tor M' N' j
  let e₁ := TensorProduct.congr eRS (LinearEquiv.refl R T)
  let e₂ := flatTorBaseChangeEquiv (S := S) M' N' P.val P.property j
  let e₃ := torCongr (tensorRestrictedEquiv h.surjective M).toModuleIso
    (tensorRestrictedEquiv h.surjective N).toModuleIso j
  calc
    Module.length R T = Module.length R (S ⊗[R] T) :=
      ((TensorProduct.lid R T).symm.trans e₁).length_eq
    _ = Module.length S (S ⊗[R] T) := Module.length_eq_of_surjective h.surjective
    _ = Module.length S (Tor M N j) := (e₂.trans e₃).length_eq

private def quotientMapEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hs : Function.Surjective (algebraMap R S)) (I K : Ideal R)
    (hK : (I.map (algebraMap R S)).comap (algebraMap R S) = K) :
    (R ⧸ K) ≃ₗ[R] S ⧸ I.map (algebraMap R S) := by
  let f := Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) hK.ge
  let fR : (R ⧸ K) →ₐ[R] S ⧸ I.map (algebraMap R S) :=
    { f with commutes' := fun _ => Ideal.quotientMap_mk }
  exact LinearEquiv.ofBijective fR.toLinearMap
    ⟨Ideal.quotientMap_injective' (H := hK.ge) hK.le,
      Ideal.quotientMap_surjective (H := hK.ge) hs⟩

private def reduceQuotientEquiv {R : Type u} [CommRing R] (t : R) (J : Ideal R) :
    QuotSMulTop t (R ⧸ J) ≃ₗ[R] R ⧸ J ⊔ Ideal.span {t} := by
  have hspan : (Ideal.span {t} : Submodule R R) = t • (⊤ : Submodule R R) :=
    (Ideal.mul_top (Ideal.span {t})).symm.trans (Submodule.ideal_span_singleton_smul t ⊤)
  have hmap : Submodule.map J.mkQ (Ideal.span {t} : Submodule R R) =
      t • (⊤ : Submodule R (R ⧸ J)) := by
    rw [hspan, Submodule.map_pointwise_smul, Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective J)]
  exact (Submodule.quotEquivOfEq _ _ hmap.symm).trans
    (Submodule.quotientQuotientEquivQuotientSup J (Ideal.span {t}))

set_option backward.isDefEq.respectTransparency false in
private def fibreLinearEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {t : R} [Algebra (SpecialFibre t) S] [IsScalarTower R (SpecialFibre t) S]
    (X : Type u) [AddCommGroup X] [Module (SpecialFibre t) X] [Module R X]
    [IsScalarTower R (SpecialFibre t) X] (K : Ideal S) (e : X ≃ₗ[R] S ⧸ K) :
    X ≃ₗ[SpecialFibre t] (ModuleCat.restrictScalars (algebraMap (SpecialFibre t) S)).obj
      (ModuleCat.of S (S ⧸ K)) := by
  refine { toAddEquiv := e.toAddEquiv, map_smul' := ?_ }
  intro a x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change e ((algebraMap R (SpecialFibre t) r) • x) =
    (algebraMap (SpecialFibre t) S (algebraMap R (SpecialFibre t) r)) • e x
  rw [IsScalarTower.algebraMap_smul, map_smul, ← IsScalarTower.algebraMap_apply R (SpecialFibre t) S]
  exact (IsScalarTower.algebraMap_smul S r (e x)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
/-- The same Tor lengths are obtained over the fibre ring with the two extended ideals. -/
theorem torLength_quotient_parameter :
    Specs.SchemeFoundations.SpecializationTorAlgebra.torLengthQuotientParameter.{u} := by
  intro R S _ _ _ _ t ht hs hk I J hI hJ j
  let A := SpecialFibre t
  let e : A ≃ₐ[R] S := (Ideal.quotientEquivAlgOfEq R hk.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs)
  letI : Algebra A S := e.toRingEquiv.toRingHom.toAlgebra
  let : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
  have hbij : Function.Bijective (algebraMap A S) := e.bijective
  have hcomap (K : Ideal R) : (K.map (algebraMap R S)).comap (algebraMap R S) =
      K ⊔ Ideal.span {t} := by
    rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, hk]
  let M := ModuleCat.of R (R ⧸ I)
  let N := ModuleCat.of R (R ⧸ J)
  have hM : Module.IsTorsionBy R M t := by
    intro x
    change Ideal.Quotient.mk I t * x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hI, zero_mul]
  have : Module.Finite R N := inferInstanceAs (Module.Finite R (R ⧸ J))
  have hI' := (hcomap I).trans (sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hI))
  letI : Module A (R ⧸ I) := hM.module
  let : IsScalarTower R A (R ⧸ I) :=
    Module.IsTorsionBySet.isScalarTower ((Module.isTorsionBySet_span_singleton_iff t).mpr hM)
  let IS := ModuleCat.of S (S ⧸ I.map (algebraMap R S))
  let JS := ModuleCat.of S (S ⧸ J.map (algebraMap R S))
  let F := ModuleCat.restrictScalars (algebraMap A S)
  let eI : killedModule hM ≅ F.obj IS :=
    (fibreLinearEquiv (R ⧸ I) _ (quotientMapEquiv hs I I hI')).toModuleIso
  let eJ : reduceModule t N ≅ F.obj JS :=
    (fibreLinearEquiv (QuotSMulTop t (R ⧸ J)) _
      ((reduceQuotientEquiv t J).trans (quotientMapEquiv hs J _ (hcomap J)))).toModuleIso
  exact (torLength_eq_fiber t ht M N hM hJ j).trans
    ((torCongr eI eJ j).length_eq.trans
      (torLength_of_bijective_algebraMap hbij IS JS j))

end

end SchemeFoundations.SpecializationTorAlgebra
