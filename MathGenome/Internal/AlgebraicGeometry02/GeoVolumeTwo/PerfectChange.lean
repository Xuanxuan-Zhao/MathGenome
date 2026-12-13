import Mathlib.LinearAlgebra.TensorProduct.Lift
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.FlatCoinductionBaseChange
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PerfectChange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Coinduce
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectRelativeDual
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectHomBaseChange
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedScalarExtension
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedHomAdjunction
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedHomComparisonMaps
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Homology.SingleHomology
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.DG.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Category.ModuleCat.Projective

namespace GeoVolumeTwo
open CategoryTheory DerivedFormalization
attribute [local instance] HasDerivedCategory.standard
universe u w z v

theorem perfectEvaluation : Specs.GeoVolumeTwo.perfectEvaluationType.{u,w,v} := by
  intro A B _ _ f hp e d
  obtain ⟨MA⟩ := CochainTensorTransport.adequateModel e
  obtain ⟨MB⟩ := CochainTensorTransport.adequateModel d
  let TA := DerivedTensor.model MA
  let TB := DerivedTensor.model MB
  obtain ⟨NA⟩ := DerivedScalarExtension.ringTensor TA.toDescent
  obtain ⟨NB⟩ := DerivedScalarExtension.ringTensor TB.toDescent
  obtain ⟨_, _, L, _, _⟩ := DerivedScalarExtension.existsExtension f NA NB
  obtain ⟨G, _⟩ := coinduction.{v,u,w} f
  obtain ⟨S⟩ := ScalarExtensionTransport.modelStability d f
  exact ⟨MA, MB, TB, L, G, S, PerfectRelativeDual.relativeDuality.{u,w,v} f MA TB L G S hp⟩

theorem perfectComparison : Specs.GeoVolumeTwo.perfectComparisonType.{u,w,z,v} := by
  intro A B S _ _ _ f g P hp e d
  obtain ⟨MA⟩ := CochainTensorTransport.adequateModel e
  obtain ⟨MS⟩ := CochainTensorTransport.adequateModel d
  let TA := DerivedTensor.model MA
  let TS := DerivedTensor.model MS
  obtain ⟨NA⟩ := DerivedScalarExtension.ringTensor TA.toDescent
  obtain ⟨NS⟩ := DerivedScalarExtension.ringTensor TS.toDescent
  obtain ⟨F, _, L, m, _⟩ := DerivedScalarExtension.existsExtension g NA NS
  let HA := DerivedHomModels.models.{u,max w z v} A
  let HS := DerivedHomModels.models.{z,max u w v} S
  obtain ⟨cA⟩ := DerivedHomAdjunction.closed TA HA
  obtain ⟨cS⟩ := DerivedHomAdjunction.closed TS HS
  exact ⟨MA, MS, TA, TS, HA, HS, cA, cS, F, L, m, fun M =>
    ⟨((PerfectDuals.perfectDuality TA HA cA).2 P hp).2.1 M,
      PerfectHomBaseChange.baseChange_isIso cA cS m P M hp,
      fun _ x y => DerivedHomComparisonMaps.baseChange_natural cA cS m x y⟩⟩

open Specs.DerivedFormalization.FlatCoinductionBaseChange
open Specs.DerivedFormalization.Cochains
open DerivedFormalization.FlatCoinductionBaseChange
open private stalkChange from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.FlatCoinductionBaseChange

theorem flatRegularChange : Specs.GeoVolumeTwo.flatRegularChangeType.{u,w,z,v} := by
  intro A B S _ _ _ _ _ hflat
  let := extendPreservesFiniteLimits.{u,z,max u w z v} (algebraMap A S) (by
    have h : (Module.compHom S (algebraMap A S) : Module A S) = Algebra.toModule :=
      Module.ext' _ _ (fun a x => (Algebra.smul_def a x).symm)
    rw [h]
    exact hflat)
  let := extendPreservesFiniteLimits.{w,max w z,max u w z v} (rightMap A B S) (rightMapFlat A B S)
  let e := restrictionSquare.{u,w,z,v} A B S
  obtain ⟨G, _⟩ := coinduction.{max u w z v,u,w} (algebraMap A B)
  obtain ⟨G', _⟩ := coinduction.{max u w z v,z,max w z} (bottomMap A B S)
  refine ⟨inferInstance, inferInstance, e, G, G', restrictionSquare_formula.{u,w,z,v} A B S,
    traceCompatibility.{u,w,z,v} A B S e G G', ?_⟩
  intro T _ d L
  let α := L.adj.leftAdjointUniq (flatExtensionAdjunction.{u,z,max u w z v} (algebraMap A S))
  exact ⟨α.app _ ≪≫ (extendFactors.{u,z,max u w z v} (algebraMap A S)).app _ ≪≫
    (qValue S).mapIso (stalkChange.{u,w,z,v} A B S e)⟩

namespace PerfectChange
open TensorProduct CategoryTheory.Limits
open Specs.DerivedFormalization.PerfectComplex
open Specs.DerivedFormalization.CochainModels
open CochainComplex.HomComplex
open private homChange homChangeTerm homChangeTerm_one homChange_naturality restrictProduct homSubsingleton
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.FlatCoinductionBaseChange
open private perfect_has_projective_model boundedFiniteProjective_kProjective
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectRelativeDual

set_option backward.isDefEq.respectTransparency false
variable {A : Type u} {S : Type z} [CommRing A] [CommRing S]

private theorem projectiveHomChange (S : Type*) [CommRing S] [Algebra A S]
    (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Projective A M] :
    IsBaseChange S (LinearMap.baseChangeHom A S M N) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A M
  obtain ⟨i,hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let e := (Module.isBaseChange_map_of_finite_free (R := A) N S (Fin n)).equiv
  let f := ((i.baseChange S).lcomp S (S ⊗[A] N)) ∘ₗ e.toLinearMap ∘ₗ
    (p.lcomp A N).baseChange S
  let g := (i.lcomp A N).baseChange S ∘ₗ e.symm.toLinearMap ∘ₗ
    (p.baseChange S).lcomp S (S ⊗[A] N)
  have hf (s : S) (x : M →ₗ[A] N) : f (s ⊗ₜ[A] x) = s • x.baseChange S := by
    simp [f, e, LinearMap.lcomp_apply', ← LinearMap.baseChange_comp, LinearMap.comp_assoc, hi]
  have right (t : S ⊗[A] ((Fin n → A) →ₗ[A] N)) :
      f ((i.lcomp A N).baseChange S t) = (e t) ∘ₗ i.baseChange S := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_comp]
    | tmul s x =>
      rw [LinearMap.baseChange_tmul, hf]
      change s • (x ∘ₗ i).baseChange S = (s • x.baseChange S) ∘ₗ i.baseChange S
      rw [LinearMap.baseChange_comp, LinearMap.smul_comp]
  refine IsBaseChange.of_equiv (LinearEquiv.ofLinearMap f g ?_ ?_) (fun x => ?_)
  · apply LinearMap.ext
    intro y
    change f ((i.lcomp A N).baseChange S (e.symm (y ∘ₗ p.baseChange S))) = y
    rw [right, e.apply_symm_apply, LinearMap.comp_assoc, ← LinearMap.baseChange_comp, hi]
    simp
  · apply TensorProduct.AlgebraTensorModule.curry_injective
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro x
    change g (f (s ⊗ₜ[A] x)) = s ⊗ₜ[A] x
    rw [hf]
    change (i.lcomp A N).baseChange S (e.symm ((s • x.baseChange S) ∘ₗ p.baseChange S)) = _
    rw [LinearMap.smul_comp, ← LinearMap.baseChange_comp]
    change (i.lcomp A N).baseChange S (e.symm (e (s ⊗ₜ[A] (x ∘ₗ p)))) = _
    rw [e.symm_apply_apply, LinearMap.baseChange_tmul]
    simp [LinearMap.lcomp_apply', LinearMap.comp_assoc, hi]
  · exact (hf 1 x).trans (one_smul S _)

/-- No flatness of the ring map or boundedness of the coefficient complex
is required. Only the first variable controls the size of each diagonal. -/
private theorem finiteChange (g : A →+* S)
    (P M : compValue.{max z v} A) (hp : isBoundedFiniteProjectiveValue P) :
    letI := g.toAlgebra
    IsIso (homChange (S := S) P M) := by
  let := g.toAlgebra
  obtain ⟨h, a, b, _, hz⟩ := hp
  let E := extend.{u,z,max z v} g
  let C := extendC.{u,z,max z v} g
  let F := Finset.Icc a b
  have outside (i : ℤ) (hi : i ∉ F) : IsZero (P.X i) := by
    apply hz
    simp [F] at hi
    omega
  have component (n : ℤ) : IsIso ((homChange (S := S) P M).f n) := by
    let src := internalHomProductValue P M n ≪≫ₗ restrictProduct (K := A) F
      (fun i hi => homSubsingleton (Or.inl (outside i hi)))
    let dst := internalHomProductValue (C.obj P) (C.obj M) n ≪≫ₗ restrictProduct (K := S) F
      (fun i hi => homSubsingleton (Or.inl (E.map_isZero (outside i hi))))
    let maps := fun i : F => LinearMap.baseChangeHom A S (P.X i) (M.X (i + n))
    have bc := IsBaseChange.pi maps (fun i => by
      obtain ⟨hfin,hproj⟩ := h i
      exact projectiveHomChange S (P.X i) (M.X (i + n)))
    let iso := (E.mapIso src.toModuleIso).toLinearEquiv ≪≫ₗ bc.equiv ≪≫ₗ dst.symm
    suffices (homChange (S := S) P M).f n = iso.toModuleIso.hom by rw [this]; infer_instance
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change homChangeTerm (S := S) P M n (pure g 1 x) = iso (pure g 1 x)
    rw [homChangeTerm_one]
    apply dst.injective
    change _ = dst (dst.symm (bc.equiv ((E.map src.toModuleIso.hom) (pure g 1 x))))
    rw [dst.apply_symm_apply, ModuleCat.ExtendScalars.map_tmul]
    change _ = bc.equiv ((1 : S) ⊗ₜ[A] src x)
    rw [bc.equiv_tmul, one_smul]
    rfl
  exact HomologicalComplex.Hom.isIso_of_components _


private noncomputable def precomposeEquiv {P R : compValue.{v} A}
    (e : HomotopyEquiv P R) (M : compValue.{v} A) :
    HomotopyEquiv (internalHomValue R M) (internalHomValue P M) where
  hom := internalHomMap e.hom (𝟙 M)
  inv := internalHomMap e.inv (𝟙 M)
  homotopyHomInvId := by
    rw [internalHomMap_comp, Category.id_comp]
    exact (internalHomMapHomotopy e.homotopyInvHomId (Homotopy.refl (𝟙 M))).trans
      (Homotopy.ofEq (internalHomMap_id R M))
  homotopyInvHomId := by
    rw [internalHomMap_comp, Category.id_comp]
    exact (internalHomMapHomotopy e.homotopyHomInvId (Homotopy.refl (𝟙 M))).trans
      (Homotopy.ofEq (internalHomMap_id P M))

private theorem changeQuasi (g : A →+* S) (R M : compValue.{max z v} A)
    [R.IsKProjective] (hp : isPerfectValue ((qValue A).obj R)) :
    letI := g.toAlgebra
    QuasiIso (homChange (S := S) R M) := by
  let := g.toAlgebra
  let C := extendC.{u,z,max z v} g
  let E := extend.{u,z,max z v} g
  obtain ⟨P, p, hP, hq⟩ := perfect_has_projective_model hp
  have := boundedFiniteProjective_kProjective hP
  obtain ⟨e,rfl⟩ := (CochainComplex.IsKProjective.quasiIso_iff p).mp hq
  have h₁ : QuasiIso (C.map (internalHomMapValue e.hom (𝟙 M))) :=
    (E.mapHomotopyEquiv (precomposeEquiv e M)).quasiIso_hom
  have h₂ : QuasiIso (internalHomMapValue (C.map e.hom) (C.map (𝟙 M))) := by
    rw [C.map_id]
    exact (precomposeEquiv (E.mapHomotopyEquiv e) (C.obj M)).quasiIso_hom
  have h₃ : IsIso (homChange (S := S) P M) := finiteChange g P M hP
  have hn : C.map (internalHomMapValue e.hom (𝟙 M)) ≫ homChange P M =
      homChange R M ≫ internalHomMapValue (C.map e.hom) (C.map (𝟙 M)) :=
    homChange_naturality (S := S) e.hom (𝟙 M)
  have hc : QuasiIso (homChange (S := S) R M ≫ internalHomMapValue (C.map e.hom) (C.map (𝟙 M))) := by
    rw [← hn]
    infer_instance
  exact quasiIso_of_comp_right _ (internalHomMapValue (C.map e.hom) (C.map (𝟙 M)))


theorem _root_.GeoVolumeTwo.gradedHomChange : Specs.GeoVolumeTwo.gradedHomChangeType.{u,z,v} := by
  intro A S _ _ g R M hR hp C
  let := g.toAlgebra
  let θ : C.obj (internalHomValue R M) ⟶ internalHomValue (C.obj R) (C.obj M) := homChange (S := S) R M
  let E := extend.{u,z,max z v} g
  have formula (n : ℤ) (x : Cochain R M n) (s : S) :
      θ.f n (pure g s x) = s • x.map E := by
    have he : pure g (M := (internalHomValue R M).X n) s x =
        s • pure g 1 x := by
      exact (congrArg (fun b => pure g (M := (internalHomValue R M).X n) b x) (mul_one s).symm).trans
        (ModuleCat.ExtendScalars.smul_tmul g (M := (internalHomValue R M).X n) s 1 x).symm
    erw [he, map_smul]
    exact congrArg (s • ·) (homChangeTerm_one (S := S) R M n x)
  refine ⟨θ, PerfectChange.changeQuasi g R M hp, formula, ?_, ?_⟩
  · intro i j n h a x s t
    erw [formula, formula, Cochain.map_comp, Cochain.smul_comp, Cochain.comp_smul, mul_smul]
  · intro i j n h r x s t
    erw [formula, Cochain.smul_v, Cochain.map_v]
    change t • ((E.map (x.v i n h)) (pure g s r)) = _
    erw [ModuleCat.ExtendScalars.map_tmul]
    exact ModuleCat.ExtendScalars.smul_tmul g t s (x.v i n h r)

open private flat_of_homotopy_iso
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedScalarExtension
open private flat_model bounded_dual chainComparison_isIso raw_tensor_flat
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectDuals
open Specs.DerivedFormalization.CochainTensor (isKFlat)
open Specs.DerivedFormalization.CochainTensorTransport (AdequateModel)
open Specs.DerivedFormalization.ScalarExtensionTransport (extension extensionAdjunction)

private theorem homFlat {T : Type v} [CommRing T] {a : A ≃+* T} (D : AdequateModel a)
    (R M : compValue.{v} A) [R.IsKProjective]
    (hp : isPerfectValue ((qValue A).obj R)) (hm : isKFlat M) :
    isKFlat (internalHomValue R M) := by
  obtain ⟨P, p, hP, hq⟩ := perfect_has_projective_model hp
  have := boundedFiniteProjective_kProjective hP
  obtain ⟨e,rfl⟩ := (CochainComplex.IsKProjective.quasiIso_iff p).mp hq
  have := chainComparison_isIso D P M hP
  let i := asIso (Specs.DerivedFormalization.PerfectDuals.chainComparison D P M)
  let j := HomotopyCategory.isoOfHomotopyEquiv (precomposeEquiv e M)
  exact flat_of_homotopy_iso D
    ((HomotopyCategory.quotient _ _).mapIso i ≪≫ j.symm)
    (raw_tensor_flat D hm (flat_model _ (bounded_dual D P hP)))

end PerfectChange

theorem perfectHomModels : Specs.GeoVolumeTwo.perfectHomModelsType.{u,z,v} := by
  intro A S _ _ g R M hR hp hm d C
  let a : A ≃+* ULift.{max u z v} A := ULift.ringEquiv.symm
  obtain ⟨MA⟩ := CochainTensorTransport.adequateModel a
  obtain ⟨MS⟩ := CochainTensorTransport.adequateModel d
  obtain ⟨NA⟩ := DerivedScalarExtension.ringTensor (DerivedTensor.model MA).toDescent
  obtain ⟨NS⟩ := DerivedScalarExtension.ringTensor (DerivedTensor.model MS).toDescent
  obtain ⟨_, _, L, _, _⟩ := DerivedScalarExtension.existsExtension g NA NS
  let adj := ModuleCat.extendRestrictScalarsAdj.{max u z v,u,z} g
  let := adj.left_adjoint_additive
  let adjC := Specs.DerivedFormalization.ScalarExtensionTransport.cochainAdjunction adj
  let i := (Specs.DerivedFormalization.ScalarExtensionTransport.extensionAdjunction d g).leftAdjointUniq adjC
  refine ⟨PerfectChange.homFlat MA R M hp hm, L, ?_, fun X hX =>
    ⟨L.toLift.model X hX ≪≫ (qValue S).mapIso (i.app X)⟩⟩
  obtain ⟨H⟩ := ScalarExtensionTransport.modelStability d g
  have h := H.preserves_kProjective R hR
  exact CochainComplex.isKProjective_of_iso (i.app R)

open Specs.DerivedFormalization.DerivedRestriction
open Specs.DerivedFormalization.CochainModels
open private perfect_has_projective_model boundedFiniteProjective_kProjective
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectRelativeDual

theorem coinductionChangeModels : Specs.GeoVolumeTwo.coinductionChangeModelsType.{u,w,z,v} := by
  intro A B S _ _ _ f g K hp C d
  obtain ⟨G, _, rep, _⟩ := coinduction.{max u w z v,u,w} f
  obtain ⟨P, q, hP, hq⟩ := perfect_has_projective_model hp
  refine ⟨G, ⟨P, q, boundedFiniteProjective_kProjective hP, hq⟩, ?_⟩
  intro Y R p hr hq'
  obtain ⟨I, hI, ⟨i⟩⟩ := rep Y
  obtain ⟨M, j, hj, _, _, _, hm⟩ :=
    SemifreeReplacement.nativeReplacement.{u,max u w z v} A I
  let y := i ≪≫ (asIso ((qValue A).map j)).symm
  let r := asIso ((qValue A).map p)
  have hpR : Specs.DerivedFormalization.PerfectComplex.isPerfectValue ((qValue A).obj R) := by
    obtain ⟨T, hT, ⟨e⟩⟩ := hp
    exact ⟨T, hT, ⟨r ≪≫ e⟩⟩
  obtain ⟨hh, L, hc, model⟩ := perfectHomModels.{u,z,max w v} g R M hr hpR hm
  obtain ⟨θ,hθ,hpure⟩ := gradedHomChange.{u,z,max u w v} g R M hr hpR
  obtain ⟨m⟩ := model M hm
  obtain ⟨t⟩ := model R (L.projectiveFlat R hr)
  obtain ⟨β⟩ := model _ hh
  obtain ⟨e,_⟩ := Coinduction.stalkComparison.{max u w z v,u,w} f I
  have h₁ : QuasiIso (internalHomMapValue p (𝟙 I)) :=
    internalHomMap_quasiIso_of_isKInjective I hI p hq'
  have h₂ : QuasiIso (internalHomMapValue (𝟙 R) j) :=
    internalHomMap_quasiIso_of_isKProjective R hr j hj
  let α := (derivedRestrictScalarsValue f).mapIso (G.modelIso f I i hI) ≪≫
    (derivedRestrictScalarsFactorsValue f).app _ ≪≫ (qValue A).mapIso e.symm ≪≫
    asIso ((qValue A).map (internalHomMapValue p (𝟙 I))) ≪≫
    (asIso ((qValue A).map (internalHomMapValue (𝟙 R) j))).symm
  exact ⟨M, L, θ, hm, hc, ⟨y⟩, ⟨L.derived.mapIso y ≪≫ m⟩,
    ⟨L.derived.mapIso r.symm ≪≫ t⟩, hθ, hpure, α, β, by infer_instance⟩

namespace PerfectChange
open CategoryTheory.Limits Specs.DerivedFormalization.PerfectComplex
open Specs.DerivedFormalization.CoinductionComplex
open Specs.DerivedFormalization.DerivedCoinduction (Coinduction)
open CochainComplex.HomComplex
open private homChange homChange_naturality homChangeTerm_one coinductionModuleComparison_formula
  coinductionChainComparison squareC modelComparison modelComparison_evaluation square_on_model
  stalkChange_f_zero coinductionModuleComparison
  from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.FlatCoinductionBaseChange

set_option backward.isDefEq.respectTransparency false
section
variable {A : Type u} {S : Type z} [CommRing A] [CommRing S] [Algebra A S]
  [PreservesFiniteLimits (extend.{u,z,max u z v} (algebraMap A S))]

set_option quotPrecheck false
set_option hygiene false
local notation "F" => extendC.{u,z,max u z v} (algebraMap A S)

open private flat_model from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectDuals
private theorem flatHomQuasi (K I : compValue.{max u z v} A)
    (hp : isPerfectValue ((qValue A).obj K)) [I.IsKInjective]
    {J : compValue.{max u z v} S} [J.IsKInjective] (j : (F).obj I ⟶ J) [QuasiIso j] :
    QuasiIso (homChange (S := S) K I ≫ internalHomMapValue (𝟙 ((F).obj K)) j) := by
  obtain ⟨P, p, hP, hq⟩ := perfect_has_projective_model hp
  have hk := boundedFiniteProjective_kProjective hP
  have hperf : isPerfectValue ((qValue A).obj P) := ⟨P,hP,⟨Iso.refl _⟩⟩
  have hθ : QuasiIso (homChange (S := S) P I) := by
    let test (a : Algebra A S) : Prop :=
      letI := a
      QuasiIso (homChange (S := S) P I)
    exact (congrArg test toAlgebra_algebraMap).mp
      (changeQuasi (algebraMap A S) P I hperf)
  obtain ⟨_, _, hfp, _⟩ := perfectHomModels.{u,z,v} (algebraMap A S) P P hk hperf
    (flat_model P hP)
  have ha : QuasiIso (internalHomMapValue p (𝟙 I)) := internalHomMap_quasiIso_of_isKInjective I inferInstance p hq
  have hb : QuasiIso (internalHomMapValue ((F).map p) (𝟙 J)) :=
    internalHomMap_quasiIso_of_isKInjective J inferInstance _ inferInstance
  have hc : QuasiIso (internalHomMapValue (𝟙 ((F).obj P)) j) := internalHomMap_quasiIso_of_isKProjective _ hfp j inferInstance
  have nat : (F).map (internalHomMapValue p (𝟙 I)) ≫ homChange P I =
      homChange K I ≫ internalHomMapValue ((F).map p) (𝟙 ((F).obj I)) := by
    rw [← (F).map_id I]
    exact homChange_naturality (S := S) p (𝟙 I)
  have eq : internalHomMapValue (𝟙 ((F).obj K)) j ≫ internalHomMapValue ((F).map p) (𝟙 J) =
      internalHomMapValue ((F).map p) (𝟙 ((F).obj I)) ≫ internalHomMapValue (𝟙 ((F).obj P)) j := by
    change internalHomMap .. ≫ internalHomMap .. = internalHomMap .. ≫ internalHomMap ..
    simp only [internalHomMap_comp, Category.comp_id, Category.id_comp]
  have h : QuasiIso ((homChange (S := S) K I ≫ internalHomMapValue (𝟙 ((F).obj K)) j) ≫
      internalHomMapValue ((F).map p) (𝟙 J)) := by
    rw [Category.assoc, eq, ← Category.assoc, ← nat]
    infer_instance
  exact quasiIso_of_comp_right _ (internalHomMapValue ((F).map p) (𝟙 J))
end

section Flat
variable (A : Type u) (B : Type w) (S : Type z) [CommRing A] [CommRing B] [CommRing S]
  [Algebra A B] [Algebra A S]
set_option quotPrecheck false
set_option hygiene false
local notation "f₀" => algebraMap A B
local notation "g₀" => algebraMap A S
local notation "f₁" => bottomMap A B S
local notation "g₁" => rightMap A B S
local notation "Reg" => restrictedRegular.{max u w z v} f₀
local notation "St" => (stalkValue A).obj Reg
local notation "ExtA" => extendC.{u,z,max u w z v} g₀
local notation "ExtB" => extendC.{w,max w z,max u w z v} g₁
local notation "UA" => restrictScalarsComplexValue.{max u w z v} f₀
local notation "US" => restrictScalarsComplexValue.{max u w z v} f₁
local notation "GA" => coinduceValue.{max u w z v} f₀
local notation "GS" => coinduceValue.{max u w z v} f₁
set_option hygiene true

private theorem extRegular {J : compValue.{max u w z v} S} {n : ℤ}
    (x y : Cochain ((ExtA).obj St) J n)
    (h : ∀ b : B, x.v 0 n (zero_add n)
      (pure g₀ 1 ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 Reg).inv ⟨b⟩)) =
      y.v 0 n (zero_add n) (pure g₀ 1 ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 Reg).inv ⟨b⟩))) :
    x = y := by
  apply Cochain.ext
  intro i k hik
  by_cases hi : i = 0
  · subst i
    obtain rfl : n = k := by omega
    apply ModuleCat.ExtendScalars.hom_ext
    intro t
    obtain ⟨⟨b⟩, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 Reg).inv)).mp inferInstance t
    exact h b
  · exact ((extend.{u,z,max u w z v} g₀).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Reg i hi)).eq_of_src _ _

variable [PreservesFiniteLimits (extend.{u,z,max u w z v} (algebraMap A S))]

private theorem flatChainQuasi
    (hp : isPerfectValue ((qValue A).obj St))
    (e : RestrictionSquare.{u,w,z,v} A B S) (he : TensorFormula.{u,w,z,v} A B S e)
    (I : compValue.{max u w z v} A) [I.IsKInjective]
    {J : compValue.{max u w z v} S} [J.IsKInjective] (j : (ExtA).obj I ⟶ J) [QuasiIso j] :
    QuasiIso (modelComparison.{u,w,z,v} A B S e j) := by
  obtain ⟨a, ha⟩ := Coinduction.stalkComparison.{max u w z v,_,_} f₀ I
  obtain ⟨b, hb⟩ := Coinduction.stalkComparison.{max u w z v,_,_} f₁ J
  let u := (ExtA).mapIso a ≪≫ (squareC.{u,w,z,v} A B S e).symm.app ((GA).obj I)
  let k := (stalkChange.{u,w,z,v} A B S e).hom
  let v' := b.inv ≫ internalHomMapValue k (𝟙 J)
  let c := (US).map (modelComparison.{u,w,z,v} A B S e j)
  have hv : QuasiIso v' := by
    have : QuasiIso (internalHomMapValue k (𝟙 J)) :=
      internalHomMap_quasiIso_of_isKInjective J inferInstance _ inferInstance
    unfold v'
    infer_instance
  have comm : u.hom ≫ c ≫ v' =
      homChange (S := S) St I ≫ internalHomMapValue (𝟙 ((ExtA).obj St)) j := by
    ext n : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    apply extRegular.{u,w,z,v} A B S
    intro r
    let r₀ := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Reg).inv (⟨r⟩ : Reg)
    let y := pure g₀ 1 x
    let z := c.f n (u.hom.f n y)
    change ((internalHomMap k (𝟙 J)).f n (b.inv.f n z)).v 0 n (zero_add n) (pure g₀ 1 r₀) =
      ((internalHomMap (𝟙 ((ExtA).obj St)) j).f n
        ((homChange (S := S) St I).f n y)).v 0 n (zero_add n) (pure g₀ 1 r₀)
    have hx : (homChange (S := S) St I).f n y = x.map (extend.{u,z,max u w z v} g₀) :=
      homChangeTerm_one _ _ _ _
    rw [hx, internalHomMap_apply, internalHomMap_apply]
    change (b.inv.f n z).v 0 n (zero_add n) (k.f 0 (pure g₀ 1 r₀)) =
      j.f n (((extend.{u,z,max u w z v} g₀).map (x.v 0 n (zero_add n))) (pure g₀ 1 r₀))
    erw [stalkChange_f_zero.{u,w,z,v} A B S e he r, ← hb n _ (g₁ r)]
    have bz : b.hom.f n (b.inv.f n z) = z :=
      ConcreteCategory.congr_hom (congrArg (fun m => m.f n) b.inv_hom_id) z
    rw [bz]
    let m := ((GA).obj I).X n
    let w : m := a.hom.f n x
    have hu : u.hom.f n y = e.inv.app m
        (pure g₀ 1 (w : (restrict.{_,_,max u w z v} f₀).obj m)) :=
      congrArg (e.inv.app m) (ModuleCat.ExtendScalars.map_tmul g₀ (a.hom.f n) 1 x)
    unfold z
    rw [hu]
    exact congrArg (j.f n) ((coinductionModuleComparison_formula.{u,w,z,v} A B S e he
      (I.X n) w r).trans ((congrArg (pure g₀ (M := I.X n) 1) (ha n x r)).trans
        (ModuleCat.ExtendScalars.map_tmul g₀ (x.v 0 n (zero_add n)) 1 r₀).symm))
  have h : QuasiIso (u.hom ≫ c ≫ v') := comm.symm ▸ flatHomQuasi.{u,z,max w v} St I hp j
  have := quasiIso_of_comp_left u.hom (c ≫ v')
  have := quasiIso_of_comp_right c v'
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (restrict.{_,_,max u w z v} f₁)).mp this

variable [PreservesFiniteLimits (extend.{w,max w z,max u w z v} (rightMap A B S))]
set_option hygiene false
local notation "LA" => extendD.{u,z,max u w z v} g₀
local notation "LB" => extendD.{w,max w z,max u w z v} g₁
local notation "RA" => derivedRestrictScalarsValue.{max u w z v} f₀
local notation "RS" => derivedRestrictScalarsValue.{max u w z v} f₁
local notation "aExt" => extendFactors.{u,z,max u w z v} g₀
local notation "bExt" => extendFactors.{w,max w z,max u w z v} g₁
local notation "aRes" => (restrict.{u,w,max u w z v} f₀).mapDerivedCategoryFactors
local notation "sRes" => (restrict.{z,max w z,max u w z v} f₁).mapDerivedCategoryFactors
set_option hygiene true

/-- Evaluation of the localized chain comparison, expressed in terms of
the restriction square and the original evaluation. -/
private theorem changeTrace (e : RestrictionSquare.{u,w,z,v} A B S)
    (I : compValue.{max u w z v} A) {J : compValue.{max u w z v} S}
    (j : (ExtA).obj I ⟶ J) :
    let X := (GA).obj I
    let c := modelComparison.{u,w,z,v} A B S e j
    (RS).map ((bExt).hom.app X ≫ (qValue _).map c) ≫
        Specs.DerivedFormalization.DerivedCoinduction.evaluation.{max u w z v} f₁ J =
      (derivedSquare.{u,w,z,v} A B S e).hom.app ((qValue B).obj X) ≫
        (LA).map (Specs.DerivedFormalization.DerivedCoinduction.evaluation.{max u w z v} f₀ I) ≫
        (aExt).hom.app I ≫ (qValue S).map j := by
  intro X c
  let Y := (GS).obj J
  let r := evaluationValue.{max u w z v} f₀ I
  let t := evaluationValue.{max u w z v} f₁ J
  let σ := (squareC.{u,w,z,v} A B S e).hom.app X
  have ht : (US).map c ≫ t = σ ≫ (ExtA).map r ≫ j :=
    modelComparison_evaluation.{u,w,z,v} A B S e j
  have nat : (RS).map ((qValue _).map c) ≫ (sRes).hom.app Y =
      (sRes).hom.app ((ExtB).obj X) ≫ (qValue S).map ((US).map c) :=
    (sRes).hom.naturality c
  have nat' : (LA).map ((qValue A).map r) ≫ (aExt).hom.app I =
      (aExt).hom.app ((UA).obj X) ≫ (qValue S).map ((ExtA).map r) :=
    (aExt).hom.naturality r
  change (RS).map _ ≫ (sRes).hom.app Y ≫ (qValue S).map t =
    _ ≫ (LA).map ((aRes).hom.app X ≫ (qValue A).map r) ≫ _
  rw [Functor.map_comp, Category.assoc, reassoc_of% nat, ← Functor.map_comp, ht,
    square_on_model, Functor.map_comp (LA), Category.assoc ((LA).map _), reassoc_of% nat']
  simp only [factorsRight, factorsLeft, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp,
    Category.assoc, Functor.map_comp, σ]
  simp [← Functor.map_comp]

private theorem flatAtModel (hp : isPerfectValue ((qValue A).obj St))
    (e : RestrictionSquare.{u,w,z,v} A B S) (he : TensorFormula.{u,w,z,v} A B S e)
    (G : Coinduction.{max u w z v} f₀) (H : Coinduction.{max u w z v} f₁)
    (I : compValue.{max u w z v} A) [I.IsKInjective] :
    IsIso ((comparison.{u,w,z,v} A B S e G H).app ((qValue A).obj I)) := by
  obtain ⟨J,j,_,hj,hJ,_⟩ := kInjectiveReplacement.{z,max u w v} ((ExtA).obj I)
  let c := modelComparison.{u,w,z,v} A B S e j
  have hc : QuasiIso c := flatChainQuasi.{u,w,z,v} A B S hp e he I j
  let D := changedRing A B S
  let Z := (qValue A).obj I
  let i : (LA).obj Z ≅ (qValue S).obj J := (aExt).app I ≪≫ asIso ((qValue S).map j)
  let r := G.modelIso f₀ I (Iso.refl Z) inferInstance
  let t := H.modelIso f₁ J i hJ
  let b := (bExt).app ((GA).obj I) ≪≫ asIso ((qValue D).map c)
  let σ := derivedSquare.{u,w,z,v} A B S e
  let τ : (LB).obj (G.functor.obj Z) ⟶ H.functor.obj ((LA).obj Z) := (comparison.{u,w,z,v} A B S e G H).app Z
  suffices (LB).map r.inv ≫ τ = b.hom ≫ t.inv by
    have : IsIso ((LB).map r.inv ≫ τ) := by rw [this]; infer_instance
    exact (isIso_comp_left_iff ((LB).map r.inv) τ).mp this
  apply (H.adjunction.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
  have hτ : (H.adjunction.homEquiv _ _).symm τ =
      σ.hom.app (G.functor.obj Z) ≫ (LA).map (G.adjunction.counit.app Z) :=
    Equiv.symm_apply_apply _ _
  have ht : (H.adjunction.homEquiv _ _).symm t.inv =
      Specs.DerivedFormalization.DerivedCoinduction.evaluation.{max u w z v} f₁ J ≫ i.inv :=
    (H.adjunction.homEquiv_counit (g := t.inv)).trans (H.modelCounit f₁ J i hJ)
  have hr : (RA).map r.inv ≫ G.adjunction.counit.app Z =
      Specs.DerivedFormalization.DerivedCoinduction.evaluation.{max u w z v} f₀ I := by
    exact (G.modelCounit f₀ I (Iso.refl Z) inferInstance).trans (Category.comp_id _)
  have hn : (RS).map ((LB).map r.inv) ≫ σ.hom.app (G.functor.obj Z) =
      σ.hom.app ((qValue B).obj ((GA).obj I)) ≫ (LA).map ((RA).map r.inv) :=
    σ.hom.naturality r.inv
  erw [hτ, ht, reassoc_of% hn, ← Functor.map_comp, hr]
  apply (cancel_mono i.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (changeTrace.{u,w,z,v} A B S e I j).symm

end Flat
end PerfectChange
theorem flatPerfectMate : Specs.GeoVolumeTwo.flatPerfectMateType.{u,w,z,v} := by
  intro A B S _ _ _ _ _ _ hp
  obtain ⟨ha, hb, e, _, _, he, _⟩ := flatRegularChange.{u,w,z,v} A B S
  obtain ⟨_, _, rep, _⟩ := coinduction.{max u w z v,u,w} (algebraMap A B)
  refine ⟨ha, hb, e, he, fun G H => ⟨traceCompatibility.{u,w,z,v} A B S e G H, ?_⟩⟩
  let τ := comparison.{u,w,z,v} A B S e G H
  have app (Y : derivedValue.{max u w z v} A) : IsIso (τ.app Y) := by
    obtain ⟨I, hI, ⟨i⟩⟩ := rep Y
    exact (NatTrans.isIso_app_iff_of_iso τ i).mpr
      (PerfectChange.flatAtModel.{u,w,z,v} A B S hp e he G H I)
  exact NatIso.isIso_of_isIso_app τ

namespace AlgebraChange
open Specs.GeoVolumeTwo.AlgebraChange
open Specs.DerivedFormalization.DG.Yoneda (representable)
open Specs.DerivedFormalization.DG.Basic (toDGCategory)
open CochainComplex.HomComplex
open private differential_apply from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.CochainModels

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommRing A] (R : DGAlgebraModel.{u,v} A)
local notation "K" => R.hom () ()
local notation "reg" => representable (A := toDGCategory R) ()

/-- Right multiplication in a module, viewed as a cochain out of the regular module. -/
def orbit (X : modules R) (i : ℤ) : (X.complex ()).X i →ₗ[A] Cochain K (X.complex ()) i where
  toFun x := Cochain.mk fun p q h => ModuleCat.ofHom (X.act i p q (by omega) x)
  map_add' x y := by
    apply Cochain.ext
    intro p q h
    change ModuleCat.ofHom (X.act i p q _ (x+y)) = _
    rw [map_add]
    rfl
  map_smul' s x := by
    apply Cochain.ext
    intro p q h
    change ModuleCat.ofHom (X.act i p q _ (s • x)) = _
    rw [map_smul]
    rfl

theorem orbit_delta (X : modules R) (i : ℤ) (x : (X.complex ()).X i) :
    δ i (i+1) (orbit R X i x) = orbit R X (i+1) ((X.complex ()).d i (i+1) x) := by
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  ext y
  rw [differential_apply rfl h (show i+p = q-1 by omega) (show p+1 = p+1 by rfl)]
  obtain rfl : i+p+1 = q := by omega
  change (X.complex ()).d _ _ (X.act i p (i+p) rfl x y) +
      (i+1).negOnePow • X.act i (p+1) (i+p+1) _ x ((K).d p (p+1) y) =
    X.act (i+1) p (i+p+1) _ ((X.complex ()).d i (i+1) x) y
  rw [X.leibniz, Int.negOnePow_succ, Units.neg_smul, add_neg_cancel_right]

theorem orbit_act (X : modules R) (i j n : ℤ) (h : i+j=n)
    (x : (X.complex ()).X i) (a : (K).X j) :
    orbit R X n (X.act i j n h x a) =
      (orbit R reg j a).comp (orbit R X i x) (by omega) := by
  subst n
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_v _ _ _ p (j+p) q (by omega) (by omega)]
  obtain rfl : i+j+p=q := by omega
  apply ModuleCat.hom_ext
  ext y
  exact X.act_assoc i j p x a y

def coaction (M : compValue.{v} A) (i j n : ℤ) (h : i+j=n) :
    Cochain K M i →ₗ[A] (K).X j →ₗ[A] Cochain K M n where
  toFun x := {
    toFun := fun a => (orbit R reg j a).comp x (by omega)
    map_add' := by intros; rw [map_add, Cochain.add_comp]
    map_smul' := by intros; rw [map_smul, Cochain.smul_comp]; rfl }
  map_add' x y := LinearMap.ext fun a => Cochain.comp_add (orbit R reg j a) x y (by omega : j+i=n)
  map_smul' s x := LinearMap.ext fun a => Cochain.comp_smul (orbit R reg j a) s x (by omega : j+i=n)

def coinduced (M : compValue.{v} A) : modules R where
  complex _ := internalHomValue K M
  act := coaction R M
  act_id _ i x := by
    change (orbit R reg 0 (R.id ())).comp (show Cochain K M i from x) (zero_add i) = x
    have id : orbit R reg 0 (R.id ()) = Cochain.ofHom (𝟙 K) := by
      apply Cochain.ext₀
      intro p
      rw [Cochain.ofHom_v]
      apply ModuleCat.hom_ext
      ext y
      exact R.id_comp p y
    rw [id, Cochain.id_comp]
  act_assoc i j l x a b := by
    change (orbit R reg l b).comp ((orbit R reg j a).comp (show Cochain K M i from x)
      (by omega : j+i=i+j)) (by omega : l+(i+j)=i+j+l) =
      (orbit R reg (j+l) ((reg).act j l (j+l) rfl a b)).comp x (by omega : j+l+i=i+j+l)
    rw [orbit_act]
    exact (Cochain.comp_assoc (orbit R reg l b) (orbit R reg j a) (show Cochain K M i from x) (by omega : l+j=j+l) (by omega : j+i=i+j) (by omega : l+j+i=i+j+l)).symm
  leibniz i j n h x a := by
    change δ n (n+1) ((orbit R reg j a).comp (show Cochain K M i from x) (by omega : j+i=n)) = _
    rw [δ_comp _ _ _ (j+1) (i+1) (n+1) rfl rfl rfl, orbit_delta]
    rfl

def trace (M : compValue.{v} A) : internalHomValue K M ⟶ M where
  f n := ModuleCat.ofHom {
    toFun := fun x => x.v 0 n (zero_add n) (R.id ())
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  comm' i j hij := by
    obtain rfl : i+1=j := hij
    apply ModuleCat.hom_ext
    ext x
    symm
    change (δ i (i+1) x).v 0 (i+1) (zero_add _) (R.id ()) = _
    rw [differential_apply rfl (zero_add _) (show i = i+1-1 by omega) (show 0+1=1 by rfl),
      R.d_id, map_zero, smul_zero, add_zero]
    rfl

def transpose {X : modules R} {M : compValue.{v} A} (g : X.complex () ⟶ M) :
    X ⟶ coinduced R M where
  app _ := {
    f i := ModuleCat.ofHom {
      toFun := fun x => (orbit R X i x).comp (Cochain.ofHom g) (add_zero i)
      map_add' := by intros; rw [map_add, Cochain.add_comp]
      map_smul' := by intros; rw [map_smul, Cochain.smul_comp]; rfl }
    comm' i j hij := by
      obtain rfl : i+1=j := hij
      apply ModuleCat.hom_ext
      ext x
      symm
      change (orbit R X (i+1) ((X.complex ()).d i (i+1) x)).comp (Cochain.ofHom g) (add_zero _) =
        δ i (i+1) ((orbit R X i x).comp (Cochain.ofHom g) (add_zero i))
      rw [δ_comp_ofHom, orbit_delta] }
  comm_act i j n h x a := by
    change (orbit R X n (X.act i j n h x a)).comp (Cochain.ofHom g) (add_zero n) =
      (orbit R reg j a).comp ((orbit R X i x).comp (Cochain.ofHom g) (add_zero i)) (by omega : j+i=n)
    rw [orbit_act]
    exact Cochain.comp_assoc _ _ _ (by omega : j+i=n) (add_zero i) (by omega : j+i+0=n)

theorem transpose_apply {X : modules R} {M : compValue.{v} A} (g : X.complex () ⟶ M)
    (i : ℤ) (x : (X.complex ()).X i) (p q : ℤ) (h : p+i=q) (y : (K).X p) :
    (((transpose R (X := X) g).app ()).f i x : Cochain K M i).v p q h y =
      g.f q (X.act i p q (by omega) x y) := by
  change ((orbit R X i x).comp (Cochain.ofHom g) (add_zero i)).v p q h y = _
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rfl

theorem coact_apply (M : compValue.{v} A) (i j n : ℤ) (h : i+j=n)
    (x : Cochain K M i) (a : (K).X j) (p q : ℤ) (hp : p+n=q) (b : (K).X p) :
    ((coinduced R M).act i j n h x a : Cochain K M n).v p q hp b =
    x.v (j+p) q (by omega) (R.comp j p (j+p) rfl a b) := by
  change ((orbit R reg j a).comp x (by omega : j+i=n)).v p q hp b = _
  rw [Cochain.comp_v _ _ _ p (j+p) q (by omega) (by omega)]
  rfl

def equiv (X : modules R) (M : compValue.{v} A) :
    ((underlying R).obj X ⟶ M) ≃ (X ⟶ coinduced R M) where
  toFun := transpose R (X := X)
  invFun f := f.app () ≫ trace R M
  left_inv g := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    ext x
    change (((transpose R (X := X) g).app ()).f i x : Cochain K M i).v 0 i (zero_add i) (R.id ()) = _
    rw [transpose_apply, X.act_id]
    rfl
  right_inv f := by
    apply RightDGModuleModel.hom_ext
    rintro ⟨⟩
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    ext x : 1
    apply Cochain.ext
    intro p q h
    apply ModuleCat.hom_ext
    ext y
    erw [transpose_apply, ModuleCat.comp_apply, f.comm_act]
    change ((orbit R reg p y).comp (show Cochain K M i from (f.app ()).f i x) h).v 0 q
      (zero_add q) (R.id ()) = _
    rw [Cochain.comp_v _ _ _ 0 p q (zero_add p) h, ModuleCat.comp_apply]
    have a : (orbit R reg p y).v 0 p (zero_add p) (R.id ()) = y := R.comp_id _ _
    rw [a]

theorem natural (X' X : modules R) (M : compValue.{v} A) (f : X' ⟶ X)
    (g : (underlying R).obj X ⟶ M) :
    equiv R X' M ((underlying R).map f ≫ g) = f ≫ equiv R X M g := by
  apply (equiv R X' M).symm.injective
  rw [Equiv.symm_apply_apply]
  change f.app () ≫ g = (f.app () ≫ (equiv R X M g).app ()) ≫ trace R M
  rw [Category.assoc]
  exact congrArg (f.app () ≫ ·) ((equiv R X M).symm_apply_apply g).symm

def right : compValue.{v} A ⥤ modules R :=
  Adjunction.rightAdjointOfEquiv (F := underlying R) (G_obj := coinduced R) (equiv R) (natural R)

theorem right_map {M N : compValue.{v} A} (g : M ⟶ N) :
    ((right R).map g).app () = internalHomMapValue (𝟙 K) g := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  ext x : 1
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  ext y
  let u := (equiv R (coinduced R M) M).symm (𝟙 _)
  change (((transpose R (X := coinduced R M) (u ≫ g)).app ()).f i x :
    Cochain K N i).v p q h y = ((internalHomMap (𝟙 K) g).f i x).v p q h y
  erw [transpose_apply, HomologicalComplex.comp_f, ModuleCat.comp_apply, internalHomMap_apply]
  apply congrArg (g.f q)
  change ((orbit R reg p y).comp (show Cochain K M i from x) h).v 0 q (zero_add q) (R.id ()) = _
  rw [Cochain.comp_v _ _ _ 0 p q (zero_add p) h, ModuleCat.comp_apply]
  have a : (orbit R reg p y).v 0 p (zero_add p) (R.id ()) = y := R.comp_id _ _
  rw [a]
  try rfl

def adj : underlying R ⊣ right R :=
  Adjunction.adjunctionOfEquivRight (F := underlying R) (G_obj := coinduced R)
    (equiv R) (natural R)

theorem adjEquiv : (adj R).homEquiv = equiv R := by
  unfold adj Adjunction.adjunctionOfEquivRight
  rw [Adjunction.mkOfHomEquiv_homEquiv]

theorem realizesRight (hr : (K).IsKProjective) : realizes R (right R) (adj R) := by
  let U := underlying R
  let G := right R
  let ad := adj R
  have preserves {M N : compValue.{v} A} (g : M ⟶ N) (hg : QuasiIso g) : weak R (G.map g) := by
    change QuasiIso (((right R).map g).app ())
    rw [right_map]
    exact internalHomMap_quasiIso_of_isKProjective _ hr g hg
  refine ⟨fun M => ⟨Iso.refl _, fun n x => rfl, coact_apply R M⟩, @preserves, ?_⟩
  let W := HomologicalComplex.quasiIso (ModuleCat.{v} A) (.up ℤ)
  have hU : (weak R).IsInvertedBy (U ⋙ qValue A) := by
    intro X Y g hg
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ (U.map g)).mpr hg
  have hG : W.IsInvertedBy (G ⋙ (weak R).Q) := by
    intro X Y g hg
    exact Localization.inverts (weak R).Q (weak R) _ (preserves g hg)
  let L := Localization.lift _ hU (weak R).Q
  let H := Localization.lift _ hG (qValue A)
  let sqU : CatCommSq U (weak R).Q (qValue A) L :=
    ⟨(Localization.fac _ hU (weak R).Q).symm⟩
  let sqG : CatCommSq G (qValue A) (weak R).Q H :=
    ⟨(Localization.fac _ hG (qValue A)).symm⟩
  exact ⟨L, H, sqU, sqG, ⟨ad.localization (weak R).Q (weak R) (qValue A) W L H⟩⟩

theorem dgCoinduction : Specs.GeoVolumeTwo.AlgebraChange.dgCoinductionType.{u,v} :=
  fun R hr => ⟨right R, adj R, realizesRight R hr⟩

end
end AlgebraChange
end GeoVolumeTwo

namespace GeoVolumeTwo.AlgebraChange
open CategoryTheory DerivedFormalization
open Specs.DerivedFormalization.FlatCoinductionBaseChange
open Specs.DerivedFormalization.Cochains
open Specs.DerivedFormalization.CochainModels
open Specs.GeoVolumeTwo.AlgebraChange
open Specs.DerivedFormalization.DG.Yoneda (representable)
open Specs.DerivedFormalization.DG.Basic (toDGCategory)
open CochainComplex.HomComplex
attribute [local instance] HasDerivedCategory.standard
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} {S : Type z} [CommRing A] [CommRing S] (g : A →+* S)
set_option quotPrecheck false
set_option hygiene false
local notation "E" => extend.{u,z,max z v} g
local notation "C" => extendC.{u,z,max z v} g
set_option hygiene true
variable {X Y Z : ModuleCat.{max z v} A}

def extendBilinear (b : X →ₗ[A] Y →ₗ[A] Z) :
    (E).obj X →ₗ[S] (E).obj Y →ₗ[S] (E).obj Z := by
  let := g.toAlgebra
  exact (LinearMap.liftBaseChange S ((LinearMap.baseChangeHom A S Y Z).comp b) :
    TensorProduct A S X →ₗ[S] TensorProduct A S Y →ₗ[S] TensorProduct A S Z)

theorem bi_pure (b : X →ₗ[A] Y →ₗ[A] Z) (s t : S) (x : X) (y : Y) :
    extendBilinear g b (pure g s x) (pure g t y) = pure g (s*t) (b x y) := rfl

theorem pure_induction (X : ModuleCat.{max z v} A) {P : (E).obj X → Prop}
    (x : (E).obj X) (one : ∀ (s : S) (x : X), P (pure g s x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  let := g.toAlgebra
  exact TensorProduct.inductionOn x one add

theorem d_pure (M : compValue.{max z v} A) (i j : ℤ) (s : S) (x : M.X i) :
    ((C).obj M).d i j (pure g s x) = pure g s (M.d i j x) := rfl

theorem pure_add (s : S) (x y : X) :
    pure g s (x+y) = pure g s x + pure g s y := by
  let := g.toAlgebra
  exact TensorProduct.tmul_add _ _ _

theorem pure_sign (s : S) (k : ℤˣ) (x : X) :
    pure g s (k • x) = k • pure g s x := by
  let := g.toAlgebra
  exact map_zsmul (TensorProduct.mk A S X s) (k : ℤ) x

theorem bi_add_left (b : X →ₗ[A] Y →ₗ[A] Z) (x y : (E).obj X) (z : (E).obj Y) :
    extendBilinear g b (x+y) z = extendBilinear g b x z + extendBilinear g b y z := by
  erw [LinearMap.map_add]
  rfl

theorem bi_add_right (b : X →ₗ[A] Y →ₗ[A] Z) (x : (E).obj X) (y z : (E).obj Y) :
    extendBilinear g b x (y+z) = extendBilinear g b x y + extendBilinear g b x z :=
  (extendBilinear g b x).map_add y z

theorem d_add (M : compValue.{max z v} A) (i j : ℤ) (x y : (E).obj (M.X i)) :
    ((C).obj M).d i j (x+y) = ((C).obj M).d i j x + ((C).obj M).d i j y :=
  (((C).obj M).d i j).hom.map_add x y
variable (R : DGAlgebraModel.{u,max z v} A)
local notation "K" => R.hom () ()
local notation "reg" => representable (A := toDGCategory R) ()

theorem extend_assoc (M : modules R) (i j l : ℤ)
    (x : (E).obj ((M.complex ()).X i)) (a : (E).obj ((K).X j)) (b : (E).obj ((K).X l)) :
    extendBilinear g (M.act (i+j) l (i+j+l) rfl)
      (extendBilinear g (M.act i j (i+j) rfl) x a) b =
    extendBilinear g (M.act i (j+l) (i+j+l) (add_assoc i j l).symm) x
      (extendBilinear g (R.comp j l (j+l) rfl) a b) := by
  induction x using pure_induction g ((M.complex ()).X i) with
  | add x y hx hy => simp only [bi_add_left, hx, hy]
  | one s x =>
    induction a using pure_induction g ((K).X j) with
    | add a b ha hb => simp only [bi_add_left, bi_add_right, ha, hb]
    | one t a =>
      induction b using pure_induction g ((K).X l) with
      | add a b ha hb => simp only [bi_add_right, ha, hb]
      | one u b =>
        rw [bi_pure, bi_pure, bi_pure, bi_pure, mul_assoc, M.act_assoc]

theorem extend_leibniz (M : modules R) (i j n : ℤ) (h : i+j=n)
    (x : (E).obj ((M.complex ()).X i)) (a : (E).obj ((K).X j)) :
    ((C).obj (M.complex ())).d n (n+1) (extendBilinear g (M.act i j n h) x a) =
      extendBilinear g (M.act (i+1) j (n+1) (by omega)) (((C).obj (M.complex ())).d i (i+1) x) a +
      i.negOnePow • extendBilinear g (M.act i (j+1) (n+1) (by omega)) x (((C).obj K).d j (j+1) a) := by
  induction x using pure_induction g ((M.complex ()).X i) with
  | add x y hx hy =>
    simp only [bi_add_left, d_add g (M.complex ()), smul_add, hx, hy]
    refine (add_add_add_comm _ _ _ _).trans ?_
    exact congrArg (· + _) (bi_add_left g (M.act (i+1) j (n+1) (by omega))
      (((C).obj (M.complex ())).d i (i+1) x) (((C).obj (M.complex ())).d i (i+1) y) a).symm
  | one s x =>
    induction a using pure_induction g ((K).X j) with
    | add a b ha hb =>
      simp only [bi_add_right, d_add g (M.complex ()), d_add g K, ha, hb]
      refine (add_add_add_comm _ _ _ _).trans ?_
      rw [← smul_add]
      exact congrArg (fun t => _ + i.negOnePow • t)
        (bi_add_right g (M.act i (j+1) (n+1) (by omega)) (pure g s x)
          (((C).obj K).d j (j+1) a) (((C).obj K).d j (j+1) b)).symm
    | one t a =>
      rw [bi_pure, d_pure, d_pure, d_pure, bi_pure, bi_pure, M.leibniz, pure_add, pure_sign]

theorem extend_unit (M : modules R) (i : ℤ) (x : (E).obj ((M.complex ()).X i)) :
    extendBilinear g (M.act i 0 i (add_zero i)) x (pure g 1 (R.id ())) = x := by
  induction x using pure_induction g ((M.complex ()).X i) with
  | add x y hx hy => erw [bi_add_left, hx, hy]
  | one s x => rw [bi_pure, mul_one, M.act_id]

def changed : DGAlgebraModel.{z,max z v} S where
  hom _ _ := (C).obj K
  comp i j n h := extendBilinear g (R.comp i j n h)
  id _ := pure g 1 (R.id ())
  d_id _ := by
    rw [d_pure, R.d_id]
    let := g.toAlgebra
    exact TensorProduct.tmul_zero _ _
  id_comp i a := by
    change extendBilinear g (R.comp 0 i i (zero_add i)) (pure g 1 (R.id ())) (show (E).obj ((K).X i) from a) = a
    induction a using pure_induction g ((K).X i) with
    | one s a => rw [bi_pure, one_mul, R.id_comp]
    | add x y hx hy => rw [bi_add_right, hx, hy]
  comp_id := extend_unit g R reg
  assoc := extend_assoc g R reg
  leibniz := extend_leibniz g R reg

def push (M : modules R) : modules (changed g R) where
  complex _ := (C).obj (M.complex ())
  act i j n h := extendBilinear g (M.act i j n h)
  act_id _ := extend_unit g R M
  act_assoc := extend_assoc g R M
  leibniz := extend_leibniz g R M

variable (M : compValue.{max z v} A)
def mate : push g R (coinduced R M) ⟶ coinduced (changed g R) ((C).obj M) :=
  transpose (changed g R) (X := push g R (coinduced R M)) ((C).map (trace R M))

set_option linter.checkUnivs false in
theorem trace_act (i j n : ℤ) (h : i+j=n) (x : Cochain K M i) (a : (K).X j) :
    (trace R M).f n ((coinduced R M).act i j n h x a) = x.v j n (by omega) a := by
  change ((orbit R reg j a).comp x (by omega : j+i=n)).v 0 n (zero_add n) (R.id ()) = _
  rw [Cochain.comp_v _ _ _ 0 j n (zero_add j) (by omega), ModuleCat.comp_apply]
  have t : (orbit R reg j a).v 0 j (zero_add j) (R.id ()) = a := R.comp_id _ _
  rw [t]

theorem extendedHom_ext (θ φ : (C).obj (internalHomValue K M) ⟶
    internalHomValue ((C).obj K) ((C).obj M))
    (h : ∀ (i : ℤ) (x : Cochain K M i) (j n : ℤ) (hj : j+i=n) (a : (K).X j),
      (θ.f i (pure g 1 x)).v j n hj (pure g 1 a) =
      (φ.f i (pure g 1 x)).v j n hj (pure g 1 a)) : θ = φ := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.ExtendScalars.hom_ext (f := g) (M := (internalHomValue K M).X i)
  intro x
  apply Cochain.ext
  intro j n hj
  exact ModuleCat.ExtendScalars.hom_ext (f := g) (M := (K).X j) (h i x j n hj)

theorem underlying_mate
    (θ : (C).obj (internalHomValue K M) ⟶ internalHomValue ((C).obj K) ((C).obj M))
    (h : Specs.GeoVolumeTwo.respectsGradedEvaluation g K M θ) :
    (mate g R M).app () = θ := by
  apply extendedHom_ext g R M
  intro i x j n hj a
  have t := transpose_apply (changed g R) (X := push g R (coinduced R M))
    ((C).map (trace R M)) i (pure g (M := (internalHomValue K M).X i) 1 x) j n hj
      (pure g (M := (K).X j) 1 a)
  refine t.trans (Eq.trans ?_ (h.2.2 j i n hj a x 1 1).symm)
  exact congrArg (pure g (M := M.X n) (1*1)) (trace_act.{u,z,v} R M i j n (by omega) x a)

open private perfect_has_projective_model from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectRelativeDual
open private flat_model from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.PerfectDuals
theorem dgPerfectChange : Specs.GeoVolumeTwo.AlgebraChange.dgPerfectChangeType.{u,z,v} := by
  intro A S _ _ g R K' hr hp C'
  let T := changed g R
  obtain ⟨P, p, hP, hq⟩ := perfect_has_projective_model hp
  obtain ⟨_, _, hT, _⟩ := perfectHomModels.{u,z,v} g K' P hr hp
    (by
      exact flat_model P hP)
  refine ⟨T, Iso.refl _, hT, rfl, fun _ _ _ _ _ _ _ _ => rfl, right R, adj R,
    right T, adj T, realizesRight R hr, realizesRight T hT, ?_⟩
  intro M
  let X := push g R (coinduced R M)
  refine ⟨X, Iso.refl _, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  obtain ⟨θ, hθ, he⟩ := gradedHomChange.{u,z,max u v} g K' M hr hp
  have hw : weak T (mate g R M) := by
    change QuasiIso ((mate g R M).app ())
    rw [underlying_mate g R M θ he]
    exact hθ
  suffices h : weak T ((adj T).homEquiv X (C'.obj M) (𝟙 _ ≫ C'.map ((adj R).counit.app M))) from
    ⟨h, Localization.inverts (weak T).Q (weak T) _ h⟩
  rw [Category.id_comp, adjEquiv]
  exact hw

end
end GeoVolumeTwo.AlgebraChange


namespace GeoVolumeTwo.TensorResolution
noncomputable section
universe u w v
variable {A : Type u} [CommRing A] {B : Type w} [CommRing B]
inductive Label (A : Type u) (B : Type w) : Type (max u w v) where
  | atom (b : B)
  | poly (l : List (A × List (ℕ × Label A B)))

variable {D : Type v}
abbrev W (D : Type v) := List (ℕ × D)
abbrev T (A : Type u) [CommRing A] (D : Type v) := W D →₀ A
def deg : W D → ℤ
  | [] => 0
  | a::l => -(a.1 : ℤ) + deg l
theorem negdeg (l : W D) : deg l ≤ 0 := by
  induction l <;> simp only [deg] <;> omega
theorem deg_append (l r : W D) : deg (l ++ r) = deg l + deg r := by
  induction l <;> simp_all [deg, add_assoc]
def piece (A : Type u) [CommRing A] (D : Type v) (i : ℤ) :=
  Finsupp.supported A A {l : W D | deg l = i}
def wd (l : W D) : T A D := Finsupp.single l 1
theorem wd_mem (l : W D) : wd l ∈ piece A D (deg l) := by
  rw [piece, Finsupp.supported_eq_span_single]
  exact Submodule.subset_span ⟨l,rfl,rfl⟩

theorem byPiece {i : ℤ} {P : T A D → Prop} {x : T A D} (h : x ∈ piece A D i)
    (w : ∀ l : W D, deg l = i → P (wd l)) (z : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (sm : ∀ (a : A) x, P x → P (a • x)) : P x := by
  rw [piece, Finsupp.supported_eq_span_single] at h
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨l,hl,rfl⟩ := hy; exact w l hl
  | zero => exact z
  | add x y _ _ hx hy => exact add _ _ hx hy
  | smul a x _ hx => exact sm _ _ hx

def prod : T A D →ₗ[A] T A D →ₗ[A] T A D :=
  Finsupp.linearCombination A fun l => Finsupp.linearCombination A fun r => wd (l ++ r)

@[simp] theorem prod_wd (l r : W D) : prod (wd l : T A D) (wd r) = wd (l ++ r) := by
  simp [prod, wd]

theorem prod_mem {i j : ℤ} {x y : T A D} (hx : x ∈ piece A D i) (hy : y ∈ piece A D j) :
    prod x y ∈ piece A D (i+j) := by
  refine byPiece (P := fun x => prod x y ∈ piece A D (i+j)) hx ?_ (by simp) (by intro _ _ ha hb; simpa using Submodule.add_mem _ ha hb) (by intro a _ ha; simpa using Submodule.smul_mem _ a ha)
  intro l hl
  refine byPiece (P := fun y => prod (wd l) y ∈ piece A D (i+j)) hy ?_ (by simp) (by intro _ _ ha hb; simpa using Submodule.add_mem _ ha hb) (by intro a _ ha; simpa using Submodule.smul_mem _ a ha)
  intro r hr
  rw [prod_wd, ← hl, ← hr, ← deg_append]
  exact wd_mem _

def dw (f : ℕ × D → T A D) : W D → T A D
  | [] => 0
  | a::l => prod (f a) (wd l) + ((-(a.1 : ℤ)).negOnePow : ℤ) • prod (wd [a]) (dw f l)
def diff (f : ℕ × D → T A D) : T A D →ₗ[A] T A D := Finsupp.linearCombination A (dw f)
@[simp] theorem diff_wd (f : ℕ × D → T A D) (l : W D) : diff f (wd l) = dw f l := by
  simp [diff, wd]

theorem byWord {P : T A D → Prop} (x : T A D)
    (w : ∀ l : W D, P (wd l)) (z : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (sm : ∀ (a : A) x, P x → P (a • x)) : P x := by
  refine Finsupp.induction_linear x z add fun l a => ?_
  simpa [wd, Finsupp.smul_single] using sm a _ (w l)

@[simp] theorem prod_left (x : T A D) : prod (wd []) x = x := by
  induction x using byWord <;> simp [*]
@[simp] theorem prod_right (x : T A D) : prod x (wd []) = x := by
  induction x using byWord <;> simp [*]
theorem assoc (x y z : T A D) : prod (prod x y) z = prod x (prod y z) := by
  induction x using byWord <;> try simp [*]
  induction y using byWord <;> try simp [*]
  induction z using byWord <;> simp [*]

variable (f : ℕ × D → T A D)
theorem dw_append (l r : W D) :
    dw f (l ++ r) = prod (dw f l) (wd r) + ((deg l).negOnePow : ℤ) • prod (wd l) (dw f r) := by
  induction l with
  | nil => simp [deg,dw]
  | cons a l ih =>
    simp only [List.cons_append, dw, deg, ih, Int.negOnePow_add, Units.val_mul,
      map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, assoc,
      prod_wd, smul_add, mul_smul, add_assoc]
    rw [← assoc (wd [a]) (wd l), prod_wd]; rfl

theorem rule {i : ℤ} {x : T A D} (hx : x ∈ piece A D i) (y : T A D) :
    diff f (prod x y) = prod (diff f x) y + (i.negOnePow : ℤ) • prod x (diff f y) := by
  refine byPiece (P := fun x => diff f (prod x y) = prod (diff f x) y + (i.negOnePow : ℤ) • prod x (diff f y)) hx ?_ ?_ ?_ ?_
  · intro l hl
    subst i
    induction y using byWord with
    | w r => simp [dw_append]
    | _ => simp [*, smul_add, smul_comm (M := A) (N := ℤ)] <;> abel
  all_goals intros; simp [*, smul_add, smul_comm (M := A) (N := ℤ)] <;> abel

theorem diff_mem (hf : ∀ a, f a ∈ piece A D (-(a.1 : ℤ)+1))
    {i : ℤ} {x : T A D} (hx : x ∈ piece A D i) : diff f x ∈ piece A D (i+1) := by
  refine byPiece (P := fun x => diff f x ∈ piece A D (i+1)) hx ?_ (by simp)
    (by intro _ _ ha hb; simpa using Submodule.add_mem _ ha hb)
    (by intro a _ ha; simpa using Submodule.smul_mem _ a ha)
  intro l hl
  subst i
  clear hx
  rw [diff_wd]
  induction l with
  | nil => simp [dw]
  | cons a l ih =>
    rw [dw,deg]
    apply Submodule.add_mem
    · convert prod_mem (hf a) (wd_mem l) using 2
      omega
    · rw [← Int.cast_smul_eq_zsmul A]
      apply Submodule.smul_mem
      convert prod_mem (wd_mem [a]) ih using 2
      simp [deg,add_assoc]

theorem agree (g : ℕ × D → T A D) (n : ℕ) (h : ∀ a, a.1 ≤ n → f a = g a)
    {x : T A D} (hx : x ∈ piece A D (-n : ℤ)) : diff f x = diff g x := by
  refine byPiece (P := fun x => diff f x = diff g x) hx ?_ (by simp)
    (by intros; simp [*]) (by intros; simp [*])
  intro l hl
  rw [diff_wd, diff_wd]
  have hh : -(n : ℤ) ≤ deg l := hl.ge
  clear hl
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [deg] at hh
    have := negdeg l
    rw [dw,dw,h a (by omega),ih (by omega)]

theorem square (hf : ∀ a, f a ∈ piece A D (-(a.1 : ℤ)+1))
    (hz : ∀ a, diff f (f a) = 0) (x : T A D) : diff f (diff f x) = 0 := by
  induction x using byWord with
  | w l =>
    rw [diff_wd]
    induction l with
    | nil => simp [dw]
    | cons a l ih =>
      rw [dw,map_add,map_zsmul,rule f (hf a),rule f (wd_mem [a])]
      simp [ih,hz,deg, Int.negOnePow_succ,dw]
  | _ => simp [*]

variable [Algebra A B]
def ev (e : D → B) : W D → B
  | [] => 1
  | a::l => (if a.1 = 0 then e a.2 else 0) * ev e l
def aug (e : D → B) : T A D →ₗ[A] B := Finsupp.linearCombination A (ev e)
@[simp] theorem aug_wd (e : D → B) (l : W D) : aug (A := A) e (wd l) = ev e l := by
  simp [aug,wd]

theorem aug_prod (e : D → B) (x y : T A D) :
    aug e (prod x y) = aug e x * aug e y := by
  induction x using byWord with
  | w l =>
    induction y using byWord with
    | w r =>
      simp only [prod_wd,aug_wd]
      induction l <;> simp [ev, *,mul_assoc]
    | _ => simp [*,mul_add]
  | _ => simp [*,add_mul]

theorem aug_diff (e : D → B) (hz : ∀ a, aug e (f a) = 0) (x : T A D) :
    aug e (diff f x) = 0 := by
  induction x using byWord with
  | w l =>
    rw [diff_wd]
    induction l <;> simp [dw,aug_prod, *]
  | _ => simp [*]

def sumWords (l : List (A × W D)) : T A D := (l.map fun p => Finsupp.single p.2 p.1).sum
def decode : Label.{u,w,v} A B → T A (Label.{u,w,v} A B)
  | .atom _ => 0
  | .poly l => sumWords l

omit [CommRing B] [Algebra A B] in
theorem decode_surj : Function.Surjective (decode.{u,w,v} (A := A) (B := B)) := by
  intro x
  suffices ∃ l, sumWords l = x by
    obtain ⟨l,rfl⟩ := this
    exact ⟨.poly l,rfl⟩
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨[],rfl⟩
  | add _ _ hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨r,rfl⟩ := hy
    exact ⟨l ++ r,by simp [sumWords]⟩
  | single l a => exact ⟨[(a,l)],by simp [sumWords]⟩

variable (e : D → B) (c : D → T A D)
open scoped Classical in
def stage : ℕ → ℕ × D → T A D
  | 0 => fun _ => 0
  | n+1 => fun a => if a.1 = n+1 then
      if c a.2 ∈ piece A D (-(n : ℤ)) ∧ aug e (c a.2) = 0 ∧ diff (stage n) (c a.2) = 0
      then c a.2 else 0
    else stage n a
def gen (a : ℕ × D) := stage e c a.1 a
theorem stable (n : ℕ) (a : ℕ × D) (h : a.1 ≤ n) : gen e c a = stage e c n a := by
  induction n with
  | zero => simp [gen,show a.1 = 0 by omega]
  | succ n ih =>
    by_cases ha : a.1 = n+1
    · simp only [gen,ha]
    simp only [stage, ha, ite_false, ih (by omega)]

open scoped Classical in
theorem gen_next (n : ℕ) (a : D) : gen e c (n+1,a) =
    if c a ∈ piece A D (-(n : ℤ)) ∧ aug e (c a) = 0 ∧ diff (gen e c) (c a) = 0
    then c a else 0 := by
  unfold gen
  simp only [stage, ite_true]
  by_cases h : c a ∈ piece A D (-(n : ℤ))
  · have he := agree (gen e c) (stage e c n) n (stable e c n) h
    rw [← he]; rfl
  · simp [h]

theorem gen_ok (a : ℕ × D) :
    gen e c a ∈ piece A D (-(a.1 : ℤ)+1) ∧ aug e (gen e c a) = 0 ∧
      diff (gen e c) (gen e c a) = 0 := by
  rcases a with ⟨_ | n,a⟩
  · simp [gen,stage]
  rw [gen_next]
  split
  · rename_i h
    simpa using h
  · simp

theorem nonpos {i : ℤ} (hi : 0 < i) {x : T A D} (hx : x ∈ piece A D i) : x = 0 := by
  refine byPiece (P := fun x => x = 0) hx ?_ rfl (by intros; simp [*]) (by intros; simp [*])
  intro l hl
  have := negdeg l
  omega

theorem aug_zero {i : ℤ} (hi : i ≠ 0) {x : T A D} (hx : x ∈ piece A D i) : aug e x = 0 := by
  refine byPiece (P := fun x => aug e x = 0) hx ?_ (by simp)
    (by intros; simp [*]) (by intros; simp [*])
  intro l hl
  rw [aug_wd]
  have h : deg l ≠ 0 := hl ▸ hi
  clear hl
  induction l with
  | nil => exact (h rfl).elim
  | cons a l ih =>
    by_cases ha : a.1 = 0
    · simp [deg,ha] at h
      simp [ev,ih h]
    · simp [ev,ha]

theorem exact_gen (hc : Function.Surjective c) {i : ℤ} {x : T A D}
    (hx : x ∈ piece A D i) (he : aug e x = 0) (hd : diff (gen e c) x = 0) :
    ∃ y ∈ piece A D (i-1), diff (gen e c) y = x := by
  by_cases hi : 0 < i
  · exact ⟨0,by simp,by rw [map_zero,nonpos hi hx]⟩
  obtain ⟨a,rfl⟩ := hc x
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  refine ⟨wd [(n+1,a)],?_,?_⟩
  · convert wd_mem (A := A) [(n+1,a)] using 2
    simp [deg,sub_eq_add_neg,add_comm]
  · simp only [diff_wd,dw,gen_next, hx,he,hd,and_self,ite_true,prod_right,map_zero,smul_zero,add_zero]
end
end GeoVolumeTwo.TensorResolution

namespace GeoVolumeTwo.TensorResolution
open CategoryTheory DerivedFormalization
noncomputable section
universe u w v
variable {A : Type u} [CommRing A] {B : Type w} [CommRing B] [Algebra A B]
variable {D : Type v} (e : D → B) (c : D → T A D)
abbrev term (A : Type u) [CommRing A] (D : Type v) (i : ℤ) :=
  ModuleCat.of A (piece A D i)
def δ (i : ℤ) : term A D i ⟶ term A D (i+1) :=
  ModuleCat.ofHom (((diff (gen e c)).comp (piece A D i).subtype).codRestrict _
    fun x => diff_mem _ (fun a => (gen_ok e c a).1) x.property)
def complex : ModuleCochain A :=
  CochainComplex.of (term A D) (δ e c) (by
    intro i
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact Subtype.ext (square _ (fun a => (gen_ok e c a).1) (fun a => (gen_ok e c a).2.2) x.val))
theorem d_eq (i : ℤ) : (complex e c).d i (i+1) = δ e c i :=
  CochainComplex.of_d _ _ _

def product (i j n : ℤ) (h : i+j=n) : term A D i →ₗ[A] term A D j →ₗ[A] term A D n :=
  LinearMap.mk₂ A (fun x y => ⟨prod x.val y.val, h ▸ prod_mem x.property y.property⟩)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)

def model : DGAlgebraModel A where
  hom _ _ := complex e c
  comp i j n h := product i j n h
  id _ := (⟨wd [],wd_mem []⟩ : term A D 0)
  d_id _ := by
    rw [show (1 : ℤ) = 0 + 1 by decide,d_eq]
    apply Subtype.ext
    exact (diff_wd (gen e c) []).trans rfl
  id_comp i x := Subtype.ext (prod_left x.val)
  comp_id i x := Subtype.ext (prod_right x.val)
  assoc i j l x y z := Subtype.ext (assoc x.val y.val z.val)
  leibniz i j n h x y := by
    rw [d_eq,d_eq,d_eq]
    apply Subtype.ext
    exact rule _ x.property y.val

theorem le : (complex e c).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun x y => Subtype.ext ((nonpos hi x.property).trans (nonpos hi y.property).symm)⟩
theorem kp : (complex e c).IsKProjective := by
  have := le e c
  have hp (n : ℤ) : Projective ((complex e c).X n) := by
    change Projective (ModuleCat.of A (piece A D n))
    have hf : Module.Free A (piece A D n) :=
      Module.Free.of_equiv (Finsupp.supportedEquivFinsupp (M := A) (R := A)
        {l : W D | deg l = n}).symm
    infer_instance
  exact CochainComplex.isKProjective_of_projective _ 0
open HomologicalComplex

theorem quasi_single {X : ModuleCochain.{u,v} A} {N : ModuleCat.{v} A}
    (p : X ⟶ (single _ (.up ℤ) 0).obj N)
    (h0 : X.d 0 1 = 0) (hs : Function.Surjective (p.f 0))
    (hk : ∀ x : X.X 0, p.f 0 x = 0 → ∃ y : X.X ((ComplexShape.up ℤ).prev 0),
      X.d _ 0 y = x)
    (hn : ∀ i : ℤ, i ≠ 0 → X.ExactAt i) : QuasiIso p := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  swap
  · exact (quasiIsoAt_iff_exactAt' p i (exactAt_single_obj _ _ _ i hi)).mpr (hn i hi)
  subst i
  let Y := (single _ (.up ℤ) 0).obj N
  have hX := X.isIso_homologyι 0 1 (by simp) h0
  have hY := Y.isIso_homologyι 0 1 (by simp) (by simp [Y])
  have hP := Y.isIso_pOpcycles _ 0 rfl (by simp [Y])
  have ho : IsIso (opcyclesMap p 0) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (X.pOpcycles 0)).mp inferInstance z
      rw [← ModuleCat.comp_apply,p_opcyclesMap,ModuleCat.comp_apply] at hz
      have he := (ModuleCat.mono_iff_injective (Y.pOpcycles 0)).mp inferInstance
      obtain ⟨y,hy⟩ := hk x (he (hz.trans (map_zero _).symm))
      exact ((X.sc 0).moduleCat_pOpcycles_eq_zero_iff x).mpr ⟨y,hy⟩
    · intro z
      obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (Y.pOpcycles 0)).mp inferInstance z
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨X.pOpcycles 0 x,by rw [← ModuleCat.comp_apply,p_opcyclesMap]; rfl⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hh : IsIso (homologyMap p 0 ≫ Y.homologyι 0) := by
    unfold Y
    rw [homologyι_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Y.homologyι 0)

theorem boundary (hc : Function.Surjective c) (i j : ℤ) (h : i+1 = j)
    (x : (complex e c).X j) (he : aug e x.val = 0) (hd : (complex e c).d j (j+1) x = 0) :
    ∃ y, (complex e c).d i j y = x := by
  subst j
  rw [d_eq] at hd ⊢
  obtain ⟨y,hy,hy'⟩ := exact_gen e c hc x.property he (congrArg Subtype.val hd)
  rw [add_sub_cancel_right] at hy
  exact ⟨⟨y,hy⟩,Subtype.ext hy'⟩

theorem d0 : (complex e c).d 0 1 = 0 :=
  ((CochainComplex.isStrictlyLE_iff _ _).mp (le e c) 1 (by decide)).eq_of_tgt _ _

theorem qaug {N : ModuleCat.{max v u} A}
    (hc : Function.Surjective c) (p : (complex e c).X 0 ⟶ N) (hs : Function.Surjective p)
    (hk : ∀ x, p x = 0 ↔ aug e x.val = 0) :
    ∃ q : complex e c ⟶ (single _ (.up ℤ) 0).obj N, QuasiIso q ∧
      q.f 0 ≫ (singleObjXSelf (.up ℤ) 0 N).hom = p := by
  have hp (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i 0) : (complex e c).d i 0 ≫ p = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply (hk _).mpr
    change i+1 = 0 at hi
    have h (j : ℤ) (hj : i+1 = j) : aug e (((complex e c).d i j x).val) = 0 := by
      subst j
      rw [d_eq]
      exact aug_diff _ e (fun a => (gen_ok e c a).2.1) x.val
    exact h 0 hi
  refine ⟨mkHomToSingle p hp,quasi_single _ (d0 e c) ?_ ?_ ?_,by simp⟩
  · rw [mkHomToSingle_f]
    exact ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi
      (singleObjXSelf (.up ℤ) 0 N).inv)).comp hs
  · intro x hx
    rw [mkHomToSingle_f,ModuleCat.comp_apply] at hx
    have h := (ModuleCat.mono_iff_injective (singleObjXSelf (.up ℤ) 0 N).inv).mp inferInstance
    exact boundary e c hc _ _ (by simp) x ((hk x).mp (h (hx.trans (map_zero _).symm)))
      (by rw [show (0:ℤ)+1 = 1 by decide,d0]; rfl)
  · intro i hi
    rw [exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact boundary e c hc _ _ (by omega) x (aug_zero e hi x.property) hx
end
end GeoVolumeTwo.TensorResolution

namespace GeoVolumeTwo.TensorResolution
open CategoryTheory DerivedFormalization Specs.GeoVolumeTwo.AlgebraChange
open Specs.DerivedFormalization.CoinductionComplex
noncomputable section
universe u w v

theorem tensorResolution : tensorResolutionType.{u,w,v} := by
  intro A B _ _ f
  let := f.toAlgebra
  let D := Label.{u,w,v} A B
  let e : D → B := fun l => match l with
    | .atom b => b
    | .poly _ => 0
  let c : D → T A D := decode
  let N := restrictedRegular.{max u v} f
  let p : (complex e c).X 0 ⟶ N := ModuleCat.ofHom {
    toFun := fun x => ULift.up (aug e x.val)
    map_add' := by intros; apply ULift.ext; exact map_add (aug e) _ _
    map_smul' := by intros; apply ULift.ext; exact map_smul (aug e) _ _ }
  have hs : Function.Surjective p := by
    intro b
    let l : W D := [(0,.atom b.down)]
    have hl : deg l = 0 := by simp [l,deg]
    refine ⟨⟨wd l,hl ▸ wd_mem l⟩,?_⟩
    apply ULift.ext
    change aug (A := A) e (wd l) = b.down
    simp [l,ev,e]
  obtain ⟨q,hq,hp⟩ := qaug e c decode_surj p hs
    (fun x => ⟨fun h => congrArg ULift.down h,fun h => ULift.ext h⟩)
  refine ⟨model e c,q,le e c,kp e c,hq,?_⟩
  have hh (x : (complex e c).X 0) : residue f (model e c) q x = aug e x.val :=
    congrArg (fun t : (complex e c).X 0 ⟶ N => (t x).down) hp
  constructor
  · refine (hh _).trans ?_
    exact (aug_wd (A := A) e []).trans rfl
  · intro x y
    refine (hh _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (hh x) (hh y)).symm)
    exact aug_prod e x.val y.val
end
end GeoVolumeTwo.TensorResolution

namespace GeoVolumeTwo.AlgebraChange
open CategoryTheory DerivedFormalization Specs.GeoVolumeTwo.AlgebraChange
open Specs.DerivedFormalization
open Cochains DerivedRestriction PerfectRelativeDual
noncomputable section
universe u w v
variable {A : Type u} {B : Type w} [CommRing A] [CommRing B] (f : A →+* B)
    (R : DGAlgebraModel.{u,max u w v} A)
    (p : R.hom () () ⟶ algebraStalk.{u,w,v} f)
    (N : compValue.{max u w v} B)
local notation "K" => R.hom () ()
local notation "U" => Functor.obj (restrictScalarsComplexValue f) N

def act0 (i : ℤ) : (U).X i →ₗ[A] (K).X 0 →ₗ[A] (U).X i :=
  LinearMap.mk₂ A (fun (x : (U).X i) (a : (K).X 0) => (show (U).X i from residue f R p a • (show N.X i from x)))
    (by intro x y a; exact smul_add (residue f R p a) (show N.X i from x) y)
    (by
      intro r x a
      exact smul_comm (residue f R p a) (f r) (show N.X i from x))
    (by
      intro x a b
      have h : residue f R p (a+b) = residue f R p a + residue f R p b := by
        unfold residue
        simp only [map_add]
        rfl
      rw [h]; exact add_smul _ _ (show N.X i from x))
    (by
      intro r x a
      have h : residue f R p (r • a) = f r * residue f R p a := by
        unfold residue
        simp only [map_smul]
        rfl
      rw [h]; exact mul_smul _ _ (show N.X i from x))

def action (i j n : ℤ) (h : i+j=n) : (U).X i →ₗ[A] (K).X j →ₗ[A] (U).X n :=
  if hj : j = 0 then by
    subst j
    rw [add_zero] at h
    subst n
    exact act0 f R p N i
  else 0

@[simp] theorem action_zero (i : ℤ) :
    action f R p N i 0 i (add_zero _) = act0 f R p N i := by
  simp [action]
@[simp] theorem action_ne (i j n : ℤ) (h : i+j=n) (hj : j ≠ 0) :
    action f R p N i j n h = 0 := by simp [action,hj]

theorem act_d (i j k n : ℤ) (h : i+k=n) (x : (U).X i) (a : (K).X j) :
    action f R p N i k n h x ((K).d j k a) = 0 := by
  by_cases hk : k = 0
  swap
  · simp [hk]
  subst k
  obtain rfl : i = n := by omega
  rw [action_zero]
  have hz : p.f 0 ((K).d j 0 a) = 0 := by
    rw [← ModuleCat.comp_apply, ← p.comm]
    simp [algebraStalk,stalkValue]; rfl
  have hh : residue f R p ((K).d j 0 a) = 0 := by
    unfold residue
    rw [hz]; exact congrArg ULift.down (map_zero (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (CoinductionComplex.restrictedRegular.{max u v} f)).hom.hom)
  change residue f R p ((K).d j 0 a) • (show N.X i from x) = (0 : N.X i)
  rw [hh,zero_smul]

def pull (hp : resolves f R p) : modules R where
  complex _ := U
  act := action f R p N
  act_id _ i x := by
    rw [action_zero]
    change residue f R p (R.id ()) • (show N.X i from x) = x
    rw [hp.2.2.2.1,one_smul]
  act_assoc i j l x a b := by
    have hz (m : ℤ) (hm : 0 < m) (y : (K).X m) : y = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        ((CochainComplex.isStrictlyLE_iff _ _).mp hp.1 m hm)).elim y _
    change action f R p N _ _ _ _ (action f R p N _ _ _ _ x a) b =
      action f R p N _ _ _ _ x (R.comp j l (j+l) rfl a b)
    by_cases hj : 0 < j
    · rw [hz j hj a]; simp
    by_cases hl : 0 < l
    · rw [hz l hl b]; simp
    by_cases h : j+l = 0
    · obtain rfl : j = 0 := by omega
      obtain rfl : l = 0 := by omega
      have hh (m n k : ℤ) (hm : i+0=m) (hn : m+0=n) (hk : (0:ℤ)+0=k) (ho : i+k=n) :
          action f R p N m 0 n hn (action f R p N i 0 m hm x a) b =
          action f R p N i k n ho x (R.comp 0 0 k hk a b) := by
        obtain rfl : i=m := by omega
        obtain rfl : i=n := by omega
        obtain rfl : k=0 := by omega
        rw [action_zero]
        change residue f R p b • residue f R p a • (show N.X i from x) =
          residue f R p (R.comp 0 0 0 rfl a b) • (show N.X i from x)
        rw [hp.2.2.2.2,mul_smul, smul_comm]
      exact hh _ _ _ rfl rfl rfl _
    by_cases hj' : j = 0
    · have hl' : l ≠ 0 := by omega
      simp [h,hl']
    simp [h,hj']
  leibniz i j n h x a := by
    rw [act_d,smul_zero,add_zero]
    by_cases hj : j = 0
    · subst j
      obtain rfl : i = n := by omega
      rw [action_zero,action_zero]
      exact map_smul (N.d i (i+1)).hom (residue f R p a) (show N.X i from x)
    rw [action_ne _ _ _ _ _ _ _ _ hj,action_ne _ _ _ _ _ _ _ _ hj]
    exact map_zero ((U).d n (n+1)).hom

open CoinductionComplex CochainModels CochainComplex.HomComplex
set_option backward.isDefEq.respectTransparency false
variable (hp : resolves f R p)
    (I : compValue.{max u w v} A)

def bridge (hp : resolves f R p) :
    pull f R p ((coinduceValue f).obj I) hp ⟶ coinduced R I :=
  transpose R (X := pull f R p ((coinduceValue f).obj I) hp) (evaluationValue f I)

theorem bridge_quasi (hp : resolves f R p) (hi : isKInjectiveValue I) :
    weak R (bridge f R p I hp) := by
  obtain ⟨e,he⟩ := Coinduction.stalkComparison.{max u v,u,w} f I
  have hq : QuasiIso (internalHomMapValue p (𝟙 I)) :=
    internalHomMap_quasiIso_of_isKInjective I hi p hp.2.2.1
  let t : (restrictScalarsComplexValue f).obj ((coinduceValue f).obj I) ⟶ internalHomValue K I := (bridge f R p I hp).app ()
  let t' : internalHomValue (algebraStalk.{u,w,v} f) I ⟶ internalHomValue K I := internalHomMapValue p (𝟙 I)
  have eq : e.hom ≫ t = t' := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    ext x : 1
    apply Cochain.ext
    intro j n h
    apply ModuleCat.hom_ext
    ext a
    let X := pull f R p ((coinduceValue f).obj I) hp
    change (((transpose R (X := X) (evaluationValue f I)).app ()).f i (e.hom.f i x) :
      Cochain K I i).v j n h a =
      (((Cochain.ofHom p).comp x (zero_add i)).comp (Cochain.ofHom (𝟙 I))
        (add_zero i)).v j n h a
    rw [transpose_apply,Cochain.comp_zero_cochain_v,Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v,Cochain.ofHom_v]
    change (evaluationValue f I).f n (action f R p ((coinduceValue f).obj I) i j n _
      (e.hom.f i x) a) = x.v j n h (p.f j a)
    by_cases hj : j = 0
    · subst j
      obtain rfl : i = n := by omega
      rw [action_zero]
      let z : ((coinduceValue f).obj I).X i := e.hom.f i x
      change (ModuleCat.CoextendScalars.equiv f (I.X i) (residue f R p a • z)) (1 : B) = _
      rw [Coinduction.coinduce_smul_apply f I i z,mul_one]
      unfold z
      rw [he]
      let u := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (restrictedRegular.{max u v} f)
      change x.v 0 i _ (u.inv (u.hom (p.f 0 a))) = _
      rw [← ModuleCat.comp_apply,Iso.hom_inv_id]; rfl
    · rw [action_ne _ _ _ _ _ _ _ _ hj]
      have hz : p.f j = 0 :=
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ j hj).eq_of_tgt _ _
      rw [hz]
      exact (map_zero ((evaluationValue f I).f n).hom).trans (map_zero (x.v j n h).hom).symm
  change QuasiIso ((bridge f R p I hp).app ())
  have : QuasiIso (e.hom ≫ t) := by rw [eq]; exact hq
  exact quasiIso_of_comp_left e.hom t

attribute [local instance] HasDerivedCategory.standard
open Specs.DerivedFormalization.PerfectComplex
open Specs.DerivedFormalization.FlatCoinductionBaseChange

theorem ordinary (hp : resolves f R p) (hperf : isPerfectValue ((qValue A).obj K)) :
    ordinaryModels f R p (right R) (adj R) := by
  obtain ⟨O,_,rep,_⟩ := coinduction.{max u w v,u,w} f
  refine ⟨O,?_⟩
  intro Y
  obtain ⟨I,hI,⟨i⟩⟩ := rep Y
  obtain ⟨M,j,hj,_,_,_,hm⟩ := SemifreeReplacement.nativeReplacement.{u,max u w v} A I
  have hr := hp.2.1
  have hh := (perfectHomModels.{u,u,max w v} (RingHom.id A) K M hr hperf hm).1
  let X := pull f R p ((coinduceValue f).obj I) hp
  refine ⟨I,M,j,hI,⟨i⟩,⟨O.modelIso f I i hI⟩,hj,hm,hh,
    (realizesRight R hr).2.1 j hj,X,Iso.refl _,?_,?_,?_⟩
  · intro n x b
    change action f R p ((coinduceValue f).obj I) n 0 n (add_zero n) x b = _
    rw [action_zero]
    rfl
  · exact fun i k n h hk => action_ne f R p _ i k n h hk
  · rw [adjEquiv,Iso.refl_hom,Category.id_comp]
    exact bridge_quasi f R p I hp hI

end
end GeoVolumeTwo.AlgebraChange

namespace GeoVolumeTwo.AlgebraChange
open CategoryTheory DerivedFormalization
open Specs.GeoVolumeTwo.AlgebraChange
open Specs.DerivedFormalization.Cochains Specs.DerivedFormalization.PerfectComplex
open Specs.DerivedFormalization.FlatCoinductionBaseChange
attribute [local instance] HasDerivedCategory.standard
universe u w z v

set_option backward.isDefEq.respectTransparency false in
theorem ordinaryDerivedChange : ordinaryDerivedChangeType.{u,w,z,v} := by
  intro A B S _ _ _ f g h
  obtain ⟨R,q,hq⟩ := TensorResolution.tensorResolution.{u,w,max z v} f
  refine ⟨R,q,hq,?_⟩
  intro K' C'
  have hr := hq.2.1
  have hq' := hq.2.2.1
  have hp : isPerfectValue ((qValue A).obj K') := by
    obtain ⟨P,hP,⟨e⟩⟩ := h
    exact ⟨P,hP,⟨asIso ((qValue A).map q) ≪≫ e⟩⟩
  let T := changed g R
  obtain ⟨P,_,_,_,_,_,hP⟩ := SemifreeReplacement.nativeReplacement.{u,max u w z v} A K'
  obtain ⟨_,_,hT,_⟩ := perfectHomModels.{u,z,max w v} g K' P hr hp hP
  refine ⟨T, Iso.refl _, hT, rfl, fun _ _ _ _ _ _ _ _ => rfl, right R, adj R,
    right T, adj T, realizesRight R hr, realizesRight T hT, ordinary.{u,w,max z v} f R q hq hp, ?_⟩
  intro M
  let X := push g R (coinduced R M)
  refine ⟨X, Iso.refl _, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  obtain ⟨θ, hθ, he⟩ := gradedHomChange.{u,z,max u w v} g K' M hr hp
  have hw : weak T (mate g R M) := by
    change QuasiIso ((mate g R M).app ())
    rw [underlying_mate g R M θ he]
    exact hθ
  suffices h : weak T ((adj T).homEquiv X (C'.obj M) (𝟙 _ ≫ C'.map ((adj R).counit.app M))) from
    ⟨h, Localization.inverts (weak T).Q (weak T) _ h⟩
  rw [Category.id_comp, adjEquiv]
  exact hw
end GeoVolumeTwo.AlgebraChange
