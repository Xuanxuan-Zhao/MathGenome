import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechTensorNaturality
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory HomologicalComplex
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open scoped TensorProduct ChangeOfRings
universe u
namespace GeoVolumeTwo.EtaCechTransport
open SchemeFoundations.ProperCechTensorNaturality
open private extendComplexComp_inv_f from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechTensorNaturality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {A B D E : CommRingCat.{u}}

/-- The tensor map becomes the adjunction unit after splitting the composite extension. -/
private lemma tensorUnit (ψ : B ⟶ D) (ρ : D ⟶ E) (N : ModuleCat.{u} B) :
    letI := ψ.hom.toAlgebra
    letI := (ψ ≫ ρ).hom.toAlgebra
    let r : D →ₐ[B] E := { ρ.hom with commutes' := fun _ => rfl }
    ∀ x : D ⊗[B] N, (ModuleCat.extendScalarsComp ψ.hom ρ.hom).hom.app N
      (TensorProduct.map r.toLinearMap LinearMap.id x) =
      (1 : E) ⊗ₜ[D,ρ.hom] (x : (extension ψ).obj N) := by
  let := ψ.hom.toAlgebra
  let := (ψ ≫ ρ).hom.toAlgebra
  intro r x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul d n =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    change (ModuleCat.extendScalarsComp ψ.hom ρ.hom).hom.app N
      (ρ.hom d ⊗ₜ[B,(ψ ≫ ρ).hom] n) = _
    have H := ModuleCat.extendScalarsComp_hom_app_one_tmul ψ.hom ρ.hom N n
    have H' := congrArg (fun z : (extension ρ).obj ((extension ψ).obj N) => ρ.hom d • z) H
    dsimp only at H'
    have hm := map_smul ((ModuleCat.extendScalarsComp ψ.hom ρ.hom).hom.app N).hom (ρ.hom d) ((1 : E) ⊗ₜ[B,(ψ ≫ ρ).hom] n)
    have he := hm.trans H'
    change (ModuleCat.extendScalarsComp ψ.hom ρ.hom).hom.app N ((ρ.hom d * 1) ⊗ₜ[B,(ψ ≫ ρ).hom] n) = (ρ.hom d * 1) ⊗ₜ[D,ρ.hom] ((1 : D) ⊗ₜ[B,ψ.hom] n) at he
    rw [mul_one] at he
    refine he.trans ?_
    let := ρ.hom.toAlgebra
    have h := TensorProduct.tmul_smul (R := ↑D) d (1 : E)
      ((1 : D) ⊗ₜ[B,ψ.hom] n : (extension ψ).obj N)
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one, TensorProduct.smul_tmul', Algebra.smul_def, mul_one] at h
    exact h.symm

/-- Naturality in the fixed map and associativity of three successive extensions. -/
private lemma coherence (φ : A ⟶ B) (ψ : B ⟶ D) (ρ : D ⟶ E)
    {K : ModuleCat.{u} A} {N : ModuleCat.{u} B} (a : N ⟶ (extension φ).obj K) :
    (extension ρ).map ((extension ψ).map a ≫
      (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app K) ≫
      (ModuleCat.extendScalarsComp (φ ≫ ψ).hom ρ.hom).inv.app K =
    (ModuleCat.extendScalarsComp ψ.hom ρ.hom).inv.app N ≫
      (extension (ψ ≫ ρ)).map a ≫
      (ModuleCat.extendScalarsComp φ.hom (ψ ≫ ρ).hom).inv.app K := by
  have h := NatTrans.congr_app (ModuleCat.extendScalars_assoc φ.hom ψ.hom ρ.hom) K
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id] at h
  rw [Functor.map_comp, Category.assoc]
  have hn := (ModuleCat.extendScalarsComp ψ.hom ρ.hom).inv.naturality a
  dsimp only [Functor.comp_map] at hn
  let i := (ModuleCat.extendScalarsComp (φ ≫ ψ).hom ρ.hom).app K ≪≫
    (extension ρ).mapIso ((ModuleCat.extendScalarsComp φ.hom ψ.hom).app K)
  let j := (ModuleCat.extendScalarsComp φ.hom (ψ ≫ ρ).hom).app K ≪≫
    (ModuleCat.extendScalarsComp ψ.hom ρ.hom).app ((extension φ).obj K)
  have hij : i = j := by
    apply Iso.ext
    rw [Category.comp_id] at h
    exact h
  change (extension ρ).map ((extension ψ).map a) ≫ i.inv = _
  rw [hij, Iso.trans_inv, ← Category.assoc]
  exact congrArg (fun v => v ≫ (ModuleCat.extendScalarsComp φ.hom (ψ ≫ ρ).hom).inv.app K) hn
    |>.trans (Category.assoc _ _ _)

/-- Cancel the first comparison and indexing isomorphism inside the adjunction. -/
private lemma compare (φ : A ⟶ B) (ψ : B ⟶ D) (ρ : D ⟶ E)
    {K : ModuleCat.{u} A} {N : ModuleCat.{u} B} {P Q : ModuleCat.{u} D}
    {R : ModuleCat.{u} E} (a : N ⟶ (extension φ).obj K)
    (d : (extension (φ ≫ ψ)).obj K ≅ P) (i : P ≅ Q)
    (f : (extension ((φ ≫ ψ) ≫ ρ)).obj K ⟶ R)
    (c : Q ⟶ (restriction ρ).obj R)
    (hc : (ModuleCat.extendRestrictScalarsAdj ρ.hom).homEquiv Q R
      ((extension ρ).map i.inv ≫ (extension ρ).map d.inv ≫
        (ModuleCat.extendScalarsComp (φ ≫ ψ).hom ρ.hom).inv.app K ≫ f) = c)
    (x : (extension ψ).obj N) (y : (extension (ψ ≫ ρ)).obj N)
    (hy : (ModuleCat.extendScalarsComp ψ.hom ρ.hom).hom.app N y =
      (1 : E) ⊗ₜ[D,ρ.hom] x) :
    c (((extension ψ).map a ≫ (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app K ≫
      d.hom ≫ i.hom) x) =
    ((extension (ψ ≫ ρ)).map a ≫
      (ModuleCat.extendScalarsComp φ.hom (ψ ≫ ρ).hom).inv.app K ≫ f) y := by
  let b := (extension ψ).map a ≫ (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app K
  let l := b ≫ d.hom ≫ i.hom
  let m := (extension ρ).map i.inv ≫ (extension ρ).map d.inv ≫
        (ModuleCat.extendScalarsComp (φ ≫ ψ).hom ρ.hom).inv.app K ≫ f
  have H : (extension ρ).map l ≫ m =
      (ModuleCat.extendScalarsComp ψ.hom ρ.hom).inv.app N ≫
      (extension (ψ ≫ ρ)).map a ≫
      (ModuleCat.extendScalarsComp φ.hom (ψ ≫ ρ).hom).inv.app K ≫ f := by
    unfold l m
    rw [Functor.map_comp, Functor.map_comp _ d.hom i.hom, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc _ i.hom i.inv, Iso.hom_inv_id, (extension ρ).map_id, Category.id_comp,
      ← Functor.map_comp_assoc _ d.hom d.inv, Iso.hom_inv_id, (extension ρ).map_id, Category.id_comp,
      ← Category.assoc, coherence φ ψ ρ a, Category.assoc, Category.assoc]
  rw [← Category.assoc, ← Category.assoc, ← hc]
  change m ((1 : E) ⊗ₜ[D,ρ.hom] l x) = _
  rw [← ModuleCat.ExtendScalars.map_tmul ρ.hom l, ← hy]
  let v := (extension (ψ ≫ ρ)).map a ≫ (ModuleCat.extendScalarsComp φ.hom (ψ ≫ ρ).hom).inv.app K ≫ f
  exact (ConcreteCategory.congr_hom H _).trans (ConcreteCategory.congr_hom
    (Iso.hom_inv_id_app_assoc (ModuleCat.extendScalarsComp ψ.hom ρ.hom) N v) y)

private lemma compDegree (φ : A ⟶ B) (ψ : B ⟶ D) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    ((extendComplexComp φ ψ).inv.app K).f n =
      (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app (K.X n) :=
  extendComplexComp_inv_f φ ψ K n

/-- The two degree-zero formulas agree after pulling back the first section. -/
theorem transport : Specs.GeoVolumeTwo.EtaCechTransport.transport.{u} := by
  intro A B D E X J _ p M U _ t ht φ L a ψ ψ' ρ h T S g hg w
  subst ψ'
  obtain ⟨Z, v, q, hS⟩ := S
  change Z ⟶ T.scheme at g
  change g ≫ T.structureMap = q ≫ Spec.map ρ at w
  change g ≫ T.projection = v at hg
  subst v
  let S : BaseExtension p ((φ ≫ ψ) ≫ ρ) := ⟨Z, g ≫ T.projection, q, hS⟩
  intro r z β aug x y hy s s' hs hs'
  have H := ht ρ T S g rfl w 0
  let K := (groundCech p U M).obj
  let C := cechNat T.structureMap (T.cover U) (T.coefficient M)
  let F := cechNat q (S.cover U) (S.coefficient M)
  let i := C.extendXIso intEmbedding z
  let j := F.extendXIso intEmbedding z
  let d := (HomologicalComplex.eval (ModuleCat.{u} D) (.up ℤ) 0).mapIso (t T)
  let e := (t S).hom.f 0
  let c := (cechRestriction ρ T.structureMap q g w (T.cover U)
    (F := T.coefficient M) (G := S.coefficient M) β).f 0
  change (ModuleCat.extendRestrictScalarsAdj ρ.hom).homEquiv (C.X 0) (F.X 0)
      ((extension ρ).map i.inv ≫ (extension ρ).map d.inv ≫
        ((extendComplexComp (φ ≫ ψ) ρ).inv.app K).f 0 ≫ e ≫ 𝟙 _ ≫ j.hom) = c at H
  rw [Category.id_comp, compDegree] at H
  have Hx := compare φ ψ ρ (K := K.X 0) (N := L.X 0) (a.f 0) d i (e ≫ j.hom) c H x y
    (by rw [hy]; exact tensorUnit ψ ρ (L.X 0) x)
  have hp := ConcreteCategory.congr_hom (sectionAugmentation_pullback
    (X := Over.mk T.structureMap) (Y := Over.mk q) ρ.hom g w (T.cover U)
    (F := T.coefficient M) (G := S.coefficient M) β) s
  rw [hs']
  refine Eq.trans ?_ hp
  rw [ModuleCat.comp_apply, hs]
  simp only [HomologicalComplex.comp_f, compDegree, ModuleCat.comp_apply]
  exact Hx.symm

end GeoVolumeTwo.EtaCechTransport
