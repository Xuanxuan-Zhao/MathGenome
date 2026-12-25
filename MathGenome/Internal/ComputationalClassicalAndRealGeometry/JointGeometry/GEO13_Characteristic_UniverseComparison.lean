import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic_UniverseComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Bordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Topology.Homeomorph.Quotient
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Flags
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BundleAlgebra

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_SmallDescent
namespace JointGeometry.Characteristic.UniverseComparison

noncomputable section

open CategoryTheory
open P202Specs.SingularChains
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂)

universe u v

variable {X : TopCat.{u}} {Y : TopCat.{v}}

/-- Postcomposition with a homeomorphism on the actual continuous simplices. -/
def simplexReindex (e : X ≃ₜ Y) (n : ℕ) : Simplex X n ≃ Simplex Y n :=
  (simplexEquiv X n).trans <|
    (show C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) ≃
        C(Convexity.StdSimplex ℝ (Fin (n + 1)), Y) from
      { toFun := fun s => (⟨e, e.continuous⟩ : C(X, Y)).comp s
        invFun := fun s => (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp s
        left_inv := fun s => ContinuousMap.ext fun x => e.symm_apply_apply (s x)
        right_inv := fun s => ContinuousMap.ext fun x => e.apply_symm_apply (s x) }).trans
      (simplexEquiv Y n).symm

theorem simplexEquiv_reindex (e : X ≃ₜ Y) (n : ℕ) (s : Simplex X n) :
    simplexEquiv Y n (simplexReindex e n s) = (⟨e, e.continuous⟩ : C(X, Y)).comp (simplexEquiv X n s) := by
  simp [simplexReindex]

theorem simplexReindex_face (e : X ≃ₜ Y) (n : ℕ) (i : Fin (n + 2)) (s : Simplex X (n + 1)) :
    simplexReindex e n (face i s) = face i (simplexReindex e (n + 1) s) := by
  apply (simplexEquiv Y n).injective
  rw [simplexEquiv_reindex, P202.SingularChains.simplexEquiv_face,
    P202.SingularChains.simplexEquiv_face, simplexEquiv_reindex]
  rfl

/-- The free module on singular simplices, reindexed by postcomposition. -/
def chainReindex (e : X ≃ₜ Y) (n : ℕ) : Chains F₂ X n ≃ₗ[F₂] Chains F₂ Y n :=
  Finsupp.mapDomain.linearEquiv F₂ F₂ (simplexReindex e n)

theorem chainReindex_single (e : X ≃ₜ Y) (n : ℕ) (s : Simplex X n) (a : F₂) :
    chainReindex e n (Finsupp.single s a) = Finsupp.single (simplexReindex e n s) a := by
  simp [chainReindex, Finsupp.mapDomain.linearEquiv]

theorem chainReindex_boundary (e : X ≃ₜ Y) (n : ℕ) (c : Chains F₂ X (n + 1)) :
    chainReindex e n (boundary F₂ F₂ X n c) =
      boundary F₂ F₂ Y n (chainReindex e (n + 1) c) := by
  suffices h : (chainReindex e n).toLinearMap.comp (boundary F₂ F₂ X n) =
      (boundary F₂ F₂ Y n).comp (chainReindex e (n + 1)).toLinearMap from
    DFunLike.congr_fun h c
  apply Finsupp.lhom_ext
  intro s a
  change chainReindex e n (boundary F₂ F₂ X n (Finsupp.single s a)) =
    boundary F₂ F₂ Y n (chainReindex e (n + 1) (Finsupp.single s a))
  rw [chainReindex_single, P202.SingularChains.boundary_single,
    P202.SingularChains.boundary_single]
  simp only [map_sum, map_zsmul, chainReindex_single, simplexReindex_face]

open P202Specs.AlexanderWhitney (interval)
open P202Specs.CupProduct (Cochain cup delta)
open scoped Simplicial

theorem simplexReindex_interval (e : X ≃ₜ Y) {n : ℕ}
    (s : Simplex X n) (a k : ℕ) (h : a + k ≤ n) :
    simplexReindex e k (interval s a k h) = interval (simplexReindex e n s) a k h := by
  apply (simplexEquiv Y k).injective
  rw [simplexEquiv_reindex]
  ext z
  rfl

/-- Pull cochains back by precomposing with the reindexing of singular chains. -/
def cochainReindex (e : X ≃ₜ Y) (n : ℕ) : Cochain F₂ Y n ≃ₗ[F₂] Cochain F₂ X n :=
  LinearEquiv.arrowCongr (chainReindex e n).symm (LinearEquiv.refl F₂ F₂)

theorem cochainReindex_apply (e : X ≃ₜ Y) (n : ℕ) (a : Cochain F₂ Y n)
    (c : Chains F₂ X n) : cochainReindex e n a c = a (chainReindex e n c) := by
  rfl

theorem cochainReindex_delta (e : X ≃ₜ Y) (n : ℕ) (a : Cochain F₂ Y n) :
    cochainReindex e (n + 1) (delta F₂ Y n a) = delta F₂ X n (cochainReindex e n a) := by
  apply LinearMap.ext
  intro c
  change a (boundary F₂ F₂ Y n (chainReindex e (n + 1) c)) =
    a (chainReindex e n (boundary F₂ F₂ X n c))
  rw [chainReindex_boundary]

theorem cochainReindex_cup (e : X ≃ₜ Y) (p q : ℕ)
    (a : Cochain F₂ Y p) (b : Cochain F₂ Y q) :
    cochainReindex e (p + q) (cup F₂ Y p q a b) =
      cup F₂ X p q (cochainReindex e p a) (cochainReindex e q b) := by
  apply Finsupp.lhom_ext
  intro s r
  rw [cochainReindex_apply, chainReindex_single, P202.CupProduct.cup_single,
    P202.CupProduct.cup_single, cochainReindex_apply, cochainReindex_apply,
    chainReindex_single, chainReindex_single, simplexReindex_interval, simplexReindex_interval]

open CategoryTheory.Limits

private abbrev liftedComplex {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} F₂) c) :=
  ((ModuleCat.uliftFunctor.{v, u} F₂).mapHomologicalComplex c).obj K

private def liftedModuleIso {P : ModuleCat.{u} F₂} {Q : ModuleCat.{v} F₂}
    (e : P ≃ₗ[F₂] Q) :
    (ModuleCat.uliftFunctor.{v, u} F₂).obj P ≅ (ModuleCat.uliftFunctor.{u, v} F₂).obj Q :=
  LinearEquiv.toModuleIso (ULift.moduleEquiv.trans (e.trans ULift.moduleEquiv.symm))

private theorem ordinaryNegative (Z : TopCat.{u}) (n : ℤ) (hn : n < 0) :
    IsZero ((ordinaryComplex F₂ F₂ Z).X n) :=
  (complex F₂ F₂ Z).isZero_extend_X (degreeEmbedding 0) n (by
    intro k hk
    change (0 : ℤ) + k = n at hk
    omega)

private def ordinaryDegreeReindex (e : X ≃ₜ Y) (n : ℤ) :
    (ordinaryComplex F₂ F₂ X).X n ≃ₗ[F₂] (ordinaryComplex F₂ F₂ Y).X n :=
  match n with
  | .ofNat k => (ordinaryNonnegativeIso F₂ F₂ X k).toLinearEquiv.trans
      ((chainReindex e k).trans (ordinaryNonnegativeIso F₂ F₂ Y k).toLinearEquiv.symm)
  | .negSucc k => by
      have hX := ordinaryNegative X (.negSucc k) (by omega)
      have hY := ordinaryNegative Y (.negSucc k) (by omega)
      letI : Subsingleton ((ordinaryComplex F₂ F₂ X).X (.negSucc k)) :=
        ModuleCat.isZero_iff_subsingleton.mp hX
      letI : Subsingleton ((ordinaryComplex F₂ F₂ Y).X (.negSucc k)) :=
        ModuleCat.isZero_iff_subsingleton.mp hY
      exact
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _
          map_smul' := fun _ _ => Subsingleton.elim _ _ }

private theorem ordinary_d_nonnegative (Z : TopCat.{u}) (j : ℕ) :
    (ordinaryComplex F₂ F₂ Z).d (↑j + 1) ↑j =
      (ordinaryNonnegativeIso F₂ F₂ Z (j + 1)).hom ≫
        (complex F₂ F₂ Z).d (j + 1) j ≫
        (ordinaryNonnegativeIso F₂ F₂ Z j).inv :=
  HomologicalComplex.extend_d_eq _ _
    (by change (0 : ℤ) + ↑(j + 1) = ↑j + 1; omega)
    (by change (0 : ℤ) + ↑j = ↑j; omega)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryDegreeReindex_comm (e : X ≃ₜ Y) (i j : ℤ)
    (x : (ordinaryComplex F₂ F₂ X).X i) :
    ordinaryDegreeReindex e j ((ordinaryComplex F₂ F₂ X).d i j x) =
      (ordinaryComplex F₂ F₂ Y).d i j (ordinaryDegreeReindex e i x) := by
  by_cases hi : i < 0
  · let := ModuleCat.isZero_iff_subsingleton.mp (ordinaryNegative X i hi)
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  by_cases hj : j < 0
  · let := ModuleCat.isZero_iff_subsingleton.mp (ordinaryNegative Y j hj)
    exact Subsingleton.elim _ _
  by_cases hr : (ComplexShape.down ℤ).Rel i j
  · have hij : j + 1 = i := hr
    lift j to ℕ using (by omega : 0 ≤ j)
    subst i
    rw [ordinary_d_nonnegative, ordinary_d_nonnegative]
    change (ordinaryNonnegativeIso F₂ F₂ Y j).inv
        (chainReindex e j ((ordinaryNonnegativeIso F₂ F₂ X j).hom
          ((ordinaryNonnegativeIso F₂ F₂ X j).inv
            (boundary F₂ F₂ X j ((ordinaryNonnegativeIso F₂ F₂ X (j+1)).hom x))))) =
      (ordinaryNonnegativeIso F₂ F₂ Y j).inv
        (boundary F₂ F₂ Y j ((ordinaryNonnegativeIso F₂ F₂ Y (j+1)).hom
          ((ordinaryNonnegativeIso F₂ F₂ Y (j+1)).inv
            (chainReindex e (j+1) ((ordinaryNonnegativeIso F₂ F₂ X (j+1)).hom x)))))
    have cancel (Z : TopCat.{u}) (k : ℕ) (c : Chains F₂ Z k) :
        (ordinaryNonnegativeIso F₂ F₂ Z k).hom ((ordinaryNonnegativeIso F₂ F₂ Z k).inv c) = c :=
      (ordinaryNonnegativeIso F₂ F₂ Z k).toLinearEquiv.apply_symm_apply c
    rw [cancel]
    have hY (c : Chains F₂ Y (j + 1)) :
        (ordinaryNonnegativeIso F₂ F₂ Y (j + 1)).hom
          ((ordinaryNonnegativeIso F₂ F₂ Y (j + 1)).inv c) = c :=
      (ordinaryNonnegativeIso F₂ F₂ Y (j + 1)).toLinearEquiv.apply_symm_apply c
    rw [hY]
    exact congrArg _ (chainReindex_boundary e j _)
  · rw [HomologicalComplex.shape _ i j hr, HomologicalComplex.shape _ i j hr]
    simp

/-- The ordinary integer-graded complexes are identified in a common
module universe, with all negative groups zero. -/
def ordinaryChainIso (e : X ≃ₜ Y) :
    liftedComplex.{u,v} (ordinaryComplex F₂ F₂ X) ≅
      liftedComplex.{v,u} (ordinaryComplex F₂ F₂ Y) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => liftedModuleIso (ordinaryDegreeReindex e i)) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ULift.ext
      exact (ordinaryDegreeReindex_comm e i j x.down).symm)

open P202Specs.CohomologyPairs (ordinaryCochains)

private def ordinaryCochainDegreeReindex (e : X ≃ₜ Y) (n : ℤ) :
    (ordinaryCochains F₂ F₂ Y).X n ≃ₗ[F₂] (ordinaryCochains F₂ F₂ X).X n :=
  LinearEquiv.congrLeft F₂ F₂ (ordinaryDegreeReindex e n).symm

/-- The cochain comparison is the degreewise algebraic dual of the chain
comparison, with the genuine coefficient module in both models. -/
def ordinaryCochainIso (e : X ≃ₜ Y) :
    liftedComplex.{v,u} (ordinaryCochains F₂ F₂ Y) ≅
      liftedComplex.{u,v} (ordinaryCochains F₂ F₂ X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => liftedModuleIso (ordinaryCochainDegreeReindex e i)) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply ULift.ext
      apply LinearMap.ext
      intro x
      exact congrArg (fun z => (show (ordinaryComplex F₂ F₂ Y).X i →ₗ[F₂] F₂ from a.down) z)
        (ordinaryDegreeReindex_comm e j i x))

private def liftHomologyIso {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} F₂) c) (n : ι) :
    (liftedComplex.{u,v} K).homology n ≅ (ModuleCat.uliftFunctor.{v,u} F₂).obj (K.homology n) :=
  (K.sc n).mapHomologyIso (ModuleCat.uliftFunctor F₂)

private def liftCyclesIso {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} F₂) c) (n : ι) :
    (liftedComplex.{u,v} K).cycles n ≅ (ModuleCat.uliftFunctor.{v,u} F₂).obj (K.cycles n) :=
  (K.sc n).mapCyclesIso (ModuleCat.uliftFunctor F₂)

private theorem liftCyclesIso_i {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} F₂) c) (n : ι) :
    (liftCyclesIso.{u,v} K n).hom ≫ (ModuleCat.uliftFunctor.{v,u} F₂).map (K.iCycles n) =
      (liftedComplex.{u,v} K).iCycles n :=
  ShortComplex.mapCyclesIso_hom_iCycles _ _

set_option backward.isDefEq.respectTransparency false in
private theorem liftHomologyIso_π {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} F₂) c) (n : ι) :
    (liftedComplex.{u,v} K).homologyπ n ≫ (liftHomologyIso.{u,v} K n).hom =
      (liftCyclesIso.{u,v} K n).hom ≫
        (ModuleCat.uliftFunctor.{v,u} F₂).map (K.homologyπ n) :=
  by
    let S := K.sc n
    let F := ModuleCat.uliftFunctor.{v,u} F₂
    let h := S.homologyData.left
    change (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
    rw [h.mapCyclesIso_eq F, h.mapHomologyIso_eq F]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
    change _ ≫ F.map h.π ≫ F.map h.homologyIso.inv =
      _ ≫ F.map h.cyclesIso.inv ≫ F.map S.homologyπ
    rw [← Functor.map_comp, ← Functor.map_comp, h.π_comp_homologyIso_inv]

private def homologyIsoOfLiftIso {ι : Type} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L) (n : ι) :
    (ModuleCat.uliftFunctor.{v,u} F₂).obj (K.homology n) ≅
      (ModuleCat.uliftFunctor.{u,v} F₂).obj (L.homology n) :=
  (liftHomologyIso K n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso I ≪≫ liftHomologyIso L n

private def cyclesIsoOfLiftIso {ι : Type} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L) (n : ι) :
    (ModuleCat.uliftFunctor.{v,u} F₂).obj (K.cycles n) ≅
      (ModuleCat.uliftFunctor.{u,v} F₂).obj (L.cycles n) :=
  (liftCyclesIso K n).symm ≪≫
    (HomologicalComplex.cyclesFunctor _ _ n).mapIso I ≪≫ liftCyclesIso L n

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesIsoOfLiftIso_π {ι : Type} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L) (n : ι) :
    (ModuleCat.uliftFunctor.{v,u} F₂).map (K.homologyπ n) ≫ (homologyIsoOfLiftIso I n).hom =
      (cyclesIsoOfLiftIso I n).hom ≫ (ModuleCat.uliftFunctor.{u,v} F₂).map (L.homologyπ n) := by
  simp only [cyclesIsoOfLiftIso, homologyIsoOfLiftIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change _ ≫ (liftHomologyIso K n).inv ≫ HomologicalComplex.homologyMap I.hom n ≫ _ =
    ((liftCyclesIso K n).inv ≫ HomologicalComplex.cyclesMap I.hom n ≫ _) ≫ _
  have hK : (ModuleCat.uliftFunctor.{v,u} F₂).map (K.homologyπ n) ≫
      (liftHomologyIso K n).inv =
      (liftCyclesIso K n).inv ≫ (liftedComplex.{u,v} K).homologyπ n := by
    let E := liftHomologyIso.{u,v} K n
    let : IsIso E.hom := E.isIso_hom
    change _ ≫ E.inv = _
    rw [← cancel_mono E.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, liftHomologyIso_π, Iso.inv_hom_id_assoc]
  rw [← Category.assoc _ (liftHomologyIso K n).inv, hK]
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc, liftHomologyIso_π]

set_option backward.isDefEq.respectTransparency false in
private theorem cyclesIsoOfLiftIso_i {ι : Type} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L) (n : ι) :
    (cyclesIsoOfLiftIso I n).hom ≫ (ModuleCat.uliftFunctor.{u,v} F₂).map (L.iCycles n) =
      (ModuleCat.uliftFunctor.{v,u} F₂).map (K.iCycles n) ≫ I.hom.f n := by
  simp only [cyclesIsoOfLiftIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    liftCyclesIso_i]
  change (liftCyclesIso K n).inv ≫ HomologicalComplex.cyclesMap I.hom n ≫
    (liftedComplex L).iCycles n = _
  rw [HomologicalComplex.cyclesMap_i, ← liftCyclesIso_i K n, Category.assoc, Iso.inv_hom_id_assoc]

/-- Reindexing the actual ordinary singular chains induces a linear
equivalence on their homology. -/
def homologyReindex (e : X ≃ₜ Y) (n : ℤ) :
    JointGeometry.Homology.Specs.H F₂ X n ≃ₗ[F₂] JointGeometry.Homology.Specs.H F₂ Y n := by
  let E : ULift.{v} (JointGeometry.Homology.Specs.H F₂ X n) ≃ₗ[F₂]
      ULift.{u} (JointGeometry.Homology.Specs.H F₂ Y n) := (homologyIsoOfLiftIso (ordinaryChainIso e) n).toLinearEquiv
  exact ULift.moduleEquiv.symm.trans (E.trans ULift.moduleEquiv)

/-- Reindexing the algebraic duals of the singular chains induces a linear
equivalence on ordinary cohomology in the reverse direction. -/
def cohomologyReindex (e : X ≃ₜ Y) (n : ℤ) :
    JointGeometry.Homology.Specs.HC F₂ Y n ≃ₗ[F₂] JointGeometry.Homology.Specs.HC F₂ X n := by
  let E : ULift.{u} (JointGeometry.Homology.Specs.HC F₂ Y n) ≃ₗ[F₂]
      ULift.{v} (JointGeometry.Homology.Specs.HC F₂ X n) := (homologyIsoOfLiftIso (ordinaryCochainIso e) n).toLinearEquiv
  exact ULift.moduleEquiv.symm.trans (E.trans ULift.moduleEquiv)

open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open P103.Specs.Ch10.Complexes (cycles)
open P202.UniversalCoefficientsCohomology (cycleClass_eq cycleClass_surjective)

private def cycleOfLiftIso {ι : Type} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L) (n : ι) (z : cycles K n) :
    cycles L n :=
  (L.sc n).moduleCatCyclesIso.hom
    ((cyclesIsoOfLiftIso I n).hom (ULift.up ((K.sc n).moduleCatCyclesIso.inv z))).down

set_option backward.isDefEq.respectTransparency false in
private theorem cycleOfLiftIso_val {ι : Type} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L) (n : ι) (z : cycles K n) :
    (cycleOfLiftIso I n z).val = (I.hom.f n (ULift.up z.val)).down := by
  have h := congrArg (fun f => (f (ULift.up ((K.sc n).moduleCatCyclesIso.inv z))).down)
    (cyclesIsoOfLiftIso_i I n)
  have hK : K.iCycles n ((K.sc n).moduleCatCyclesIso.inv z) = z.val :=
    congrArg (fun f => f z) (K.sc n).moduleCatCyclesIso_inv_iCycles
  have hL (w : L.cycles n) : ((L.sc n).moduleCatCyclesIso.hom w).val = L.iCycles n w :=
    congrArg (fun f => f w) (L.sc n).moduleCatCyclesIso_hom_i
  dsimp only [cycleOfLiftIso]
  rw [hL]
  change _ = _ at h
  exact h.trans (congrArg (fun y => (I.hom.f n (ULift.up y)).down) hK)

set_option backward.isDefEq.respectTransparency false in
private theorem cycleOfLiftIso_class {ι : Type} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L) (n : ι) (z : cycles K n) :
    (homologyIsoOfLiftIso I n).hom (ULift.up (cycleClass F₂ K n z)) =
      ULift.up (cycleClass F₂ L n (cycleOfLiftIso I n z)) := by
  rw [cycleClass_eq, cycleClass_eq]
  have h := congrArg (fun f => f (ULift.up ((K.sc n).moduleCatCyclesIso.inv z)))
    (cyclesIsoOfLiftIso_π I n)
  change _ = ULift.up (L.homologyπ n
    ((cyclesIsoOfLiftIso I n).hom (ULift.up ((K.sc n).moduleCatCyclesIso.inv z))).down) at h
  refine h.trans ?_
  congr 1
  apply congrArg (fun y => L.homologyπ n y)
  exact ((L.sc n).moduleCatCyclesIso.toLinearEquiv.symm_apply_apply _).symm

open JointGeometry.Homology.Specs (H HC kronecker)

set_option backward.isDefEq.respectTransparency false in
/-- Cochain pullback and chain pushforward preserve the original Kronecker
evaluation, including when the carriers belong to distinct universes. -/
theorem kronecker_reindex (e : X ≃ₜ Y) (n : ℤ) (a : HC F₂ Y n) (z : H F₂ X n) :
    kronecker F₂ X n (cohomologyReindex e n a) z =
      kronecker F₂ Y n a (homologyReindex e n z) := by
  obtain ⟨a, rfl⟩ := cycleClass_surjective F₂ (ordinaryCochains F₂ F₂ Y) n a
  obtain ⟨z, rfl⟩ := cycleClass_surjective F₂ (ordinaryComplex F₂ F₂ X) n z
  have ha := congrArg ULift.down (cycleOfLiftIso_class (ordinaryCochainIso e) n a)
  have hz := congrArg ULift.down (cycleOfLiftIso_class (ordinaryChainIso e) n z)
  change cohomologyReindex e n (cycleClass F₂ _ _ a) = _ at ha
  change homologyReindex e n (cycleClass F₂ _ _ z) = _ at hz
  erw [ha, hz]
  erw [P202.UniversalCoefficients.evaluation_formula F₂ F₂,
    P202.UniversalCoefficients.evaluation_formula F₂ F₂]
  have hA := cycleOfLiftIso_val (ordinaryCochainIso e) n a
  have hZ := cycleOfLiftIso_val (ordinaryChainIso e) n z
  change (cycleOfLiftIso (ordinaryCochainIso e) n a).val =
    ordinaryCochainDegreeReindex e n a.val at hA
  change (cycleOfLiftIso (ordinaryChainIso e) n z).val =
    ordinaryDegreeReindex e n z.val at hZ
  erw [hA, hZ]
  rfl

open P202Specs.CupProduct (cocycleValue oneCochain)
open P202Specs.CohomologyPairs (ordinaryCochainsEquiv)
open P202.CupProduct (classMap classMap_surjective cycleCup cocycleValue_cycleCup
  cocycleValue_injective hCup hCup_rep hOne unitCycle cocycleValue_unitCycle)

private def cohomologyCycleReindex (e : X ≃ₜ Y) (n : ℤ)
    (a : (ordinaryCochains F₂ F₂ Y).cycles n) : (ordinaryCochains F₂ F₂ X).cycles n :=
  ((cyclesIsoOfLiftIso (ordinaryCochainIso e) n).hom (ULift.up a)).down

private theorem cohomologyCycleReindex_π (e : X ≃ₜ Y) (n : ℕ)
    (a : (ordinaryCochains F₂ F₂ Y).cycles (n : ℤ)) :
    cohomologyReindex e n (classMap F₂ Y n a) =
      classMap F₂ X n (cohomologyCycleReindex e n a) :=
  congrArg (fun f => (f (ULift.up a)).down) (cyclesIsoOfLiftIso_π (ordinaryCochainIso e) n)

private theorem cocycleValue_reindex (e : X ≃ₜ Y) (n : ℕ)
    (a : (ordinaryCochains F₂ F₂ Y).cycles (n : ℤ)) :
    cocycleValue F₂ X n (cohomologyCycleReindex e n a) =
      cochainReindex e n (cocycleValue F₂ Y n a) := by
  have h := congrArg (fun f => (f (ULift.up a)).down)
    (cyclesIsoOfLiftIso_i (ordinaryCochainIso e) (n : ℤ))
  change (ordinaryCochains F₂ F₂ X).iCycles (n : ℤ) (cohomologyCycleReindex e n a) =
    ordinaryCochainDegreeReindex e n ((ordinaryCochains F₂ F₂ Y).iCycles (n : ℤ) a) at h
  change ordinaryCochainsEquiv F₂ F₂ X n
    ((ordinaryCochains F₂ F₂ X).iCycles (n : ℤ) (cohomologyCycleReindex e n a)) = _
  rw [h]
  apply LinearMap.ext
  intro c
  let b : (ordinaryComplex F₂ F₂ Y).X (n : ℤ) →ₗ[F₂] F₂ :=
    (ordinaryCochains F₂ F₂ Y).iCycles (n : ℤ) a
  change b ((ordinaryNonnegativeIso F₂ F₂ Y n).inv
        (chainReindex e n ((ordinaryNonnegativeIso F₂ F₂ X n).hom
          ((ordinaryNonnegativeIso F₂ F₂ X n).inv c)))) =
    b ((ordinaryNonnegativeIso F₂ F₂ Y n).inv (chainReindex e n c))
  have hX : (ordinaryNonnegativeIso F₂ F₂ X n).hom
      ((ordinaryNonnegativeIso F₂ F₂ X n).inv c) = c :=
    (ordinaryNonnegativeIso F₂ F₂ X n).toLinearEquiv.apply_symm_apply c
  erw [hX]

/-- The comparison on cohomology preserves the cup product in each bidegree. -/
theorem cohomologyReindex_cup (e : X ≃ₜ Y) (p q : ℕ) (a : HC F₂ Y p) (b : HC F₂ Y q) :
    cohomologyReindex e (↑(p + q) : ℤ) (hCup F₂ Y p q a b) =
      hCup F₂ X p q (cohomologyReindex e p a) (cohomologyReindex e q b) := by
  obtain ⟨a, rfl⟩ := classMap_surjective F₂ Y p a
  obtain ⟨b, rfl⟩ := classMap_surjective F₂ Y q b
  rw [hCup_rep, cohomologyCycleReindex_π, cohomologyCycleReindex_π,
    cohomologyCycleReindex_π, hCup_rep]
  congr 1
  apply cocycleValue_injective F₂ X
  rw [cocycleValue_reindex, cocycleValue_cycleCup, cocycleValue_cycleCup,
    cocycleValue_reindex, cocycleValue_reindex, cochainReindex_cup]

/-- The comparison sends the class represented by the constant one
zero-cochain to the class represented by the same zero-cochain. -/
theorem cohomologyReindex_one (e : X ≃ₜ Y) :
    cohomologyReindex e 0 (hOne F₂ Y) = hOne F₂ X := by
  change cohomologyReindex e (↑(0 : ℕ) : ℤ) (classMap F₂ Y 0 (unitCycle F₂ Y)) =
    classMap F₂ X 0 (unitCycle F₂ X)
  rw [cohomologyCycleReindex_π]
  congr 1
  apply cocycleValue_injective F₂ X
  rw [cocycleValue_reindex, cocycleValue_unitCycle, cocycleValue_unitCycle]
  apply Finsupp.lhom_ext
  intro s r
  rw [cochainReindex_apply, chainReindex_single]
  exact (P202.SingularChains.augmentationLinear_single F₂ F₂ Y _ r).trans
    (P202.SingularChains.augmentationLinear_single F₂ F₂ X _ r).symm

open scoped DirectSum JointGeometry.Characteristic.Specs
open JointGeometry.WhitneySum.Specs (Cohomology homogeneous)
open JointGeometry.Flags.Specs (cupRing)

set_option backward.isDefEq.respectTransparency false in
/-- The graded cohomology algebra comparison obtained from the ordinary
singular cochain comparison in each degree. -/
def cupAlgebraReindex (e : X ≃ₜ Y) : Cohomology Y →ₐ[F₂] Cohomology X := by
  letI := (cupRing.ring X).gradedRing
  letI := (cupRing.ring Y).gradedRing
  letI := (cupRing.ring Y).algebra
  let V := P202Specs.CupProduct.H F₂ X
  exact DirectSum.toAlgebra F₂ (P202Specs.CupProduct.H F₂ Y)
    (fun n => (DirectSum.lof F₂ ℕ V n).comp (cohomologyReindex e n).toLinearMap)
    (by
      change DirectSum.lof F₂ ℕ V 0 (cohomologyReindex e 0 (hOne F₂ Y)) = _
      rw [cohomologyReindex_one, DirectSum.lof_eq_of, DirectSum.one_def]
      rfl)
    (by
      intro p q a b
      rw [(cupRing.ring Y).product_eq]
      change (DirectSum.lof F₂ ℕ V (p+q)) (cohomologyReindex e (↑(p+q) : ℤ) (hCup F₂ Y p q a b)) =
        (DirectSum.lof F₂ ℕ V p (cohomologyReindex e p a)) *
        (DirectSum.lof F₂ ℕ V q (cohomologyReindex e q b))
      rw [cohomologyReindex_cup, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.of_mul_of, (cupRing.ring X).product_eq]
      rfl)

set_option backward.isDefEq.respectTransparency false in
theorem cupAlgebraReindex_homogeneous (e : X ≃ₜ Y) (n : ℕ) (a : HC F₂ Y (n : ℤ)) :
    cupAlgebraReindex e (homogeneous n a) = homogeneous n (cohomologyReindex e n a) := by
  let V := P202Specs.CupProduct.H F₂ Y
  change (DirectSum.toModule F₂ ℕ (Cohomology X) (fun k =>
    (DirectSum.lof F₂ ℕ (P202Specs.CupProduct.H F₂ X) k).comp
      (cohomologyReindex e k).toLinearMap)) (DirectSum.of V n a) = _
  exact DirectSum.toModule_lof F₂ (φ := fun k =>
    (DirectSum.lof F₂ ℕ (P202Specs.CupProduct.H F₂ X) k).comp
      (cohomologyReindex e k).toLinearMap) n a

private theorem simplexReindex_natural {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) (s : Simplex X n) :
    simplexReindex e' n ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) s) =
      (TopCat.toSSet.map g).app (Opposite.op ⦋n⦌) (simplexReindex e n s) := by
  apply (simplexEquiv Y' n).injective
  rw [simplexEquiv_reindex, P202.SingularChains.simplexEquiv_postcomp,
    P202.SingularChains.simplexEquiv_postcomp, simplexEquiv_reindex]
  ext z
  exact h (simplexEquiv X n s z)

private theorem chainReindex_natural {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) (c : Chains F₂ X n) :
    chainReindex e' n (((chainMap F₂ F₂ f).f n).hom c) =
      ((chainMap F₂ F₂ g).f n).hom (chainReindex e n c) := by
  suffices h' : (chainReindex e' n).toLinearMap.comp ((chainMap F₂ F₂ f).f n).hom =
      ((chainMap F₂ F₂ g).f n).hom.comp (chainReindex e n).toLinearMap from
    DFunLike.congr_fun h' c
  apply Finsupp.lhom_ext
  intro s r
  change chainReindex e' n (((chainMap F₂ F₂ f).f n).hom (Finsupp.single s r)) =
    ((chainMap F₂ F₂ g).f n).hom (chainReindex e n (Finsupp.single s r))
  rw [P202.SingularChains.chainMap_single, chainReindex_single, chainReindex_single,
    P202.SingularChains.chainMap_single, simplexReindex_natural e e' f g h]

private theorem ordinary_f_nonnegative {Z Z' : TopCat.{u}} (f : Z ⟶ Z') (n : ℕ) :
    ((ordinaryFunctor F₂ F₂).map f).f (n : ℤ) =
      (ordinaryNonnegativeIso F₂ F₂ Z n).hom ≫
        (chainMap F₂ F₂ f).f n ≫ (ordinaryNonnegativeIso F₂ F₂ Z' n).inv :=
  HomologicalComplex.extendMap_f _ _ (by change (0 : ℤ) + ↑n = ↑n; omega)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryDegreeReindex_natural {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℤ) (c : (ordinaryComplex F₂ F₂ X).X n) :
    ordinaryDegreeReindex e' n (((ordinaryFunctor F₂ F₂).map f).f n c) =
      ((ordinaryFunctor F₂ F₂).map g).f n (ordinaryDegreeReindex e n c) := by
  by_cases hn : n < 0
  · have := ModuleCat.isZero_iff_subsingleton.mp (ordinaryNegative Y' n hn)
    exact Subsingleton.elim _ _
  lift n to ℕ using (by omega : 0 ≤ n)
  rw [ordinary_f_nonnegative, ordinary_f_nonnegative]
  let x := (ordinaryNonnegativeIso F₂ F₂ X n).hom c
  change (ordinaryNonnegativeIso F₂ F₂ Y' n).inv
    (chainReindex e' n ((ordinaryNonnegativeIso F₂ F₂ X' n).hom
      ((ordinaryNonnegativeIso F₂ F₂ X' n).inv (((chainMap F₂ F₂ f).f n).hom x)))) =
    (ordinaryNonnegativeIso F₂ F₂ Y' n).inv (((chainMap F₂ F₂ g).f n).hom
      ((ordinaryNonnegativeIso F₂ F₂ Y n).hom
        ((ordinaryNonnegativeIso F₂ F₂ Y n).inv (chainReindex e n x))))
  have hX (z : Chains F₂ X' n) :
      (ordinaryNonnegativeIso F₂ F₂ X' n).hom ((ordinaryNonnegativeIso F₂ F₂ X' n).inv z) = z :=
    (ordinaryNonnegativeIso F₂ F₂ X' n).toLinearEquiv.apply_symm_apply z
  have hY (z : Chains F₂ Y n) :
      (ordinaryNonnegativeIso F₂ F₂ Y n).hom ((ordinaryNonnegativeIso F₂ F₂ Y n).inv z) = z :=
    (ordinaryNonnegativeIso F₂ F₂ Y n).toLinearEquiv.apply_symm_apply z
  rw [hX, hY, chainReindex_natural e e' f g h]

private abbrev liftChainFunctor :=
  (ModuleCat.uliftFunctor.{v,u} F₂).mapHomologicalComplex (ComplexShape.down ℤ)

theorem ordinaryChainIso_natural {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) :
    liftChainFunctor.{u,v}.map ((ordinaryFunctor F₂ F₂).map f) ≫ (ordinaryChainIso e').hom =
      (ordinaryChainIso e).hom ≫ liftChainFunctor.{v,u}.map ((ordinaryFunctor F₂ F₂).map g) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  exact ordinaryDegreeReindex_natural e e' f g h n x.down

open P202Specs.RelativeSingularChains (Pair inclusion relativeComplex projection)

private abbrev singularFunctor := ordinaryFunctor.{0,0,u} F₂ F₂

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A homeomorphism of pairs induces a comparison of the ordinary relative
complexes by functoriality of the actual cokernel construction. -/
def relativeChainIso {P : Pair.{u}} {Q : Pair.{v}}
    (e : P.space ≃ₜ Q.space) (he : ∀ x, x ∈ P.subspace ↔ e x ∈ Q.subspace) :
    liftedComplex.{u,v} (relativeComplex singularFunctor P) ≅
      liftedComplex.{v,u} (relativeComplex singularFunctor Q) :=
  PreservesCokernel.iso liftChainFunctor.{u,v} (inclusion singularFunctor P) ≪≫
    cokernel.mapIso
      (liftChainFunctor.{u,v}.map (inclusion singularFunctor P))
      (liftChainFunctor.{v,u}.map (inclusion singularFunctor Q))
      (ordinaryChainIso (X := P.sub) (Y := Q.sub) (e.subtype he)) (ordinaryChainIso e)
      (ordinaryChainIso_natural (X := P.sub) (Y := Q.sub)
        (e.subtype he) e P.inclusion Q.inclusion (fun _ => rfl)) ≪≫
    (PreservesCokernel.iso liftChainFunctor.{v,u} (inclusion singularFunctor Q)).symm

set_option backward.isDefEq.respectTransparency false in
theorem relativeChainIso_projection {P : Pair.{u}} {Q : Pair.{v}}
    (e : P.space ≃ₜ Q.space) (he : ∀ x, x ∈ P.subspace ↔ e x ∈ Q.subspace) :
    liftChainFunctor.{u,v}.map (projection singularFunctor P) ≫ (relativeChainIso e he).hom =
      (ordinaryChainIso e).hom ≫ liftChainFunctor.{v,u}.map (projection singularFunctor Q) := by
  simp only [relativeChainIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, projection,
    PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom, cokernel.π_desc_assoc]
  rw [← PreservesCokernel.π_iso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private theorem liftHomologyIso_natural {ι : Type} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{u} F₂) c} (f : K ⟶ L) (n : ι) :
    HomologicalComplex.homologyMap
      (((ModuleCat.uliftFunctor.{v,u} F₂).mapHomologicalComplex c).map f) n ≫
        (liftHomologyIso.{u,v} L n).hom =
      (liftHomologyIso.{u,v} K n).hom ≫
        (ModuleCat.uliftFunctor.{v,u} F₂).map (HomologicalComplex.homologyMap f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map f) (ModuleCat.uliftFunctor F₂)

set_option backward.isDefEq.respectTransparency false in
private theorem homologyIsoOfLiftIso_natural {ι : Type} {c : ComplexShape ι}
    {K K' : HomologicalComplex (ModuleCat.{u} F₂) c}
    {L L' : HomologicalComplex (ModuleCat.{v} F₂) c}
    (I : liftedComplex.{u,v} K ≅ liftedComplex.{v,u} L)
    (I' : liftedComplex.{u,v} K' ≅ liftedComplex.{v,u} L')
    (f : K ⟶ K') (g : L ⟶ L')
    (h : ((ModuleCat.uliftFunctor.{v,u} F₂).mapHomologicalComplex c).map f ≫ I'.hom =
      I.hom ≫ ((ModuleCat.uliftFunctor.{u,v} F₂).mapHomologicalComplex c).map g)
    (n : ι) :
    (ModuleCat.uliftFunctor.{v,u} F₂).map (HomologicalComplex.homologyMap f n) ≫
        (homologyIsoOfLiftIso I' n).hom =
      (homologyIsoOfLiftIso I n).hom ≫
        (ModuleCat.uliftFunctor.{u,v} F₂).map (HomologicalComplex.homologyMap g n) := by
  have h' := congrArg (fun f => HomologicalComplex.homologyMap f n) h
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h'
  apply (cancel_epi (liftHomologyIso K n).hom).mp
  simp only [homologyIsoOfLiftIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change _ ≫ _ ≫ (liftHomologyIso K' n).inv ≫ HomologicalComplex.homologyMap I'.hom n ≫ _ =
    _ ≫ (_ ≫ HomologicalComplex.homologyMap I.hom n ≫ _) ≫ _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← liftHomologyIso_natural_assoc, Iso.hom_inv_id_assoc, ← Category.assoc, h',
    Category.assoc, liftHomologyIso_natural]

open JointGeometry.Homology.Specs (HR)

def relativeHomologyReindex {P : Pair.{u}} {Q : Pair.{v}}
    (e : P.space ≃ₜ Q.space) (he : ∀ x, x ∈ P.subspace ↔ e x ∈ Q.subspace) (n : ℤ) :
    HR F₂ P n ≃ₗ[F₂] HR F₂ Q n := by
  let E : ULift.{v} (HR F₂ P n) ≃ₗ[F₂] ULift.{u} (HR F₂ Q n) :=
    (homologyIsoOfLiftIso (relativeChainIso e he) n).toLinearEquiv
  exact ULift.moduleEquiv.symm.trans (E.trans ULift.moduleEquiv)

theorem relativeHomologyReindex_projection {P : Pair.{u}} {Q : Pair.{v}}
    (e : P.space ≃ₜ Q.space) (he : ∀ x, x ∈ P.subspace ↔ e x ∈ Q.subspace)
    (n : ℤ) (z : H F₂ P.space n) :
    relativeHomologyReindex e he n
        (HomologicalComplex.homologyMap (projection singularFunctor P) n z) =
      HomologicalComplex.homologyMap (projection singularFunctor Q) n (homologyReindex e n z) :=
  congrArg (fun f => (f (ULift.up z)).down)
    (homologyIsoOfLiftIso_natural (ordinaryChainIso e) (relativeChainIso e he)
      (projection singularFunctor P) (projection singularFunctor Q)
      (relativeChainIso_projection e he) n)


open P202Specs.LocalOrientation (IsGenerator localPair)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202.RelativeFundamentalClass.CollarLocalization (absoluteLocalValues_eq_projection)
open JointGeometry.Smooth (Manifold IsClosedManifold)
open _root_.Specs.JointGeometry.GEO13_Fundamental (closedClassValue IsAbsoluteClass)
open JointGeometry.Characteristic.Specs (characteristicNumber tangentClass)

private theorem localPair_mem_iff {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) (x y : M) :
    y ∈ (localPair M x).subspace ↔ e y ∈ (localPair N (e x)).subspace :=
  not_congr e.injective.eq_iff.symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary homology equivalence preserves the generator condition in
every local homology group, including dimension zero. -/
theorem absoluteClass_reindex {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) (d : ℕ)
    (z : H F₂ (TopCat.of M) (d : ℤ)) (hz : IsAbsoluteClass d z) :
    IsAbsoluteClass d (homologyReindex (X := TopCat.of M) (Y := TopCat.of N) e d z) := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hloc := absoluteLocalValues_eq_projection F₂ d
    (homologyReindex (X := TopCat.of M) (Y := TopCat.of N) e d z) (e x)
  have hproj := relativeHomologyReindex_projection (P := localPair M x) (Q := localPair N (e x))
    e (localPair_mem_iff e x) (d : ℤ) z
  have hsrc := absoluteLocalValues_eq_projection F₂ d z x
  erw [hloc, ← hproj, ← hsrc]
  let E := relativeHomologyReindex (P := localPair M x) (Q := localPair N (e x)) e
    (localPair_mem_iff e x) d
  change Function.Bijective (fun r : F₂ => r • E (absoluteLocalValues F₂ d z x))
  have h : (fun r : F₂ => r • E (absoluteLocalValues F₂ d z x)) =
      E ∘ (fun r : F₂ => r • absoluteLocalValues F₂ d z x) := by
    funext r
    exact (E.map_smul r _).symm
  rw [h]
  exact E.bijective.comp (hz x)

/-- The cross-universe chain comparison carries the specified closed
fundamental class to the specified closed fundamental class. -/
theorem closedClass_reindex {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) {d : ℕ} {a b}
    (S : Manifold d a M) (T : Manifold d b N) (hS : IsClosedManifold S) (hT : IsClosedManifold T) :
    homologyReindex (X := TopCat.of M) (Y := TopCat.of N) e d (closedClassValue S hS) =
      closedClassValue T hT :=
  (JointGeometry.Fundamental.closedClass_spec T hT).2 _
    (absoluteClass_reindex e d _ (JointGeometry.Fundamental.closedClass_spec S hS).1)

/-- When the tangent classes correspond, the original scalar evaluations
correspond by naturality of the fundamental class and of the pairing. -/
theorem characteristicNumber_reindex_of_tangentClass {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) {d : ℕ} {a b}
    (S : Manifold d a M) (T : Manifold d b N) (hS : IsClosedManifold S) (hT : IsClosedManifold T)
    (lam : Nat.Partition d)
    (ht : cohomologyReindex (X := TopCat.of M) (Y := TopCat.of N) e d (tangentClass T lam d) =
      tangentClass S lam d) :
    characteristicNumber S hS lam = characteristicNumber T hT lam := by
  unfold characteristicNumber
  rw [← ht]
  exact (kronecker_reindex (X := TopCat.of M) (Y := TopCat.of N) e (d : ℤ)
    (tangentClass T lam d) (closedClassValue S hS)).trans
    (congrArg (kronecker F₂ (TopCat.of N) (d : ℤ) (tangentClass T lam d))
      (closedClass_reindex e S T hS hT))

private theorem tangentClass_zero (M : Type u) [TopologicalSpace M] {a}
    (S : Manifold 0 a M) (lam : Nat.Partition 0) :
    tangentClass S lam 0 = hOne F₂ (TopCat.of M) := by
  change (DirectSum.of _ 0 (hOne F₂ (TopCat.of M))) 0 = _
  exact DFinsupp.single_eq_same

/-- In dimension zero the tangent class is the unit. Hence the scalar
comparison only requires the underlying homeomorphism. -/
theorem characteristicNumber_reindex_zero {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) {a b}
    (S : Manifold 0 a M) (T : Manifold 0 b N) (hS : IsClosedManifold S) (hT : IsClosedManifold T)
    (lam : Nat.Partition 0) :
    characteristicNumber S hS lam = characteristicNumber T hT lam := by
  apply characteristicNumber_reindex_of_tangentClass e S T hS hT
  rw [tangentClass_zero, tangentClass_zero]
  exact cohomologyReindex_one (X := TopCat.of M) (Y := TopCat.of N) e

open _root_.Specs.JointGeometry.GEO13_Bordism (Representative onePiece)
open SmallDescentSpecs (representativeNumber_value representativeNumber_eq_characteristicNumber_type)
open private finiteDiffeomorph_trans finiteDiffeomorph_symm from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private def onePieceHomeomorph {d : ℕ} {a} {M : Type u} [TopologicalSpace M]
    (S : Manifold d a M) : M ≃ₜ (onePiece S).Carrier where
  toFun x := ⟨(0 : Fin 1), x⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, x⟩
    change (⟨(0 : Fin 1), x⟩ : Σ _ : Fin 1, M) = ⟨i, x⟩
    rw [Subsingleton.elim (0 : Fin 1) i]
  continuous_toFun := continuous_sigmaMk (σ := fun _ : Fin 1 => M) (i := 0)
  continuous_invFun := continuous_sigma fun _ => continuous_id

private def ordinaryHomeomorph {d : ℕ} {a b} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold d a M} {T : Manifold d b N}
    (D : (onePiece S).Diffeomorph (onePiece T)) : M ≃ₜ N :=
  (onePieceHomeomorph S).trans (D.toHomeomorph.trans (onePieceHomeomorph T).symm)

private theorem ordinaryHomeomorph_smooth {d : ℕ} {a b} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold d a M} {T : Manifold d b N}
    (D : (onePiece S).Diffeomorph (onePiece T)) :
    JointGeometry.Smooth.IsSmoothMap S T (ordinaryHomeomorph D) := by
  intro x
  obtain ⟨j, g, hg, he⟩ := D.smooth_toFun (0 : Fin 1) x
  change SmoothManifolds.ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val g x at hg
  exact SmoothManifolds.manifoldContDiffAt_congr hg (by
    filter_upwards [he] with y hy
    exact (congrArg (fun p : (onePiece T).Carrier => (onePieceHomeomorph T).symm p) hy).symm)

open _root_.Specs.Geo0702.Spin.Lines (UnitVectorChoice chooseUnitVectors edgePath)
open _root_.Specs.Geo0702.Spin.OrientationClass (SignBundle discrepancy cochain IsCocycle classFromChoice w1)

private def sectionOfSignCoverHomeomorph {M P : Type u} {N Q : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    {A : SignBundle M P} {B : SignBundle N Q}
    (e : M ≃ₜ N) (E : P ≃ₜ Q) (hE : ∀ x, B.proj (E x) = e (A.proj x))
    (s : UnitVectorChoice B) : UnitVectorChoice A :=
  ⟨fun x => E.symm (s.vector (e x)),
    fun x => e.injective <| (hE _).symm.trans (by rw [E.apply_symm_apply, s.over])⟩

private theorem discrepancy_reindex {M P : Type u} {N Q : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    (A : SignBundle M P) (B : SignBundle N Q)
    (e : M ≃ₜ N) (E : P ≃ₜ Q) (hE : ∀ x, B.proj (E x) = e (A.proj x))
    (s : UnitVectorChoice B) (σ : Simplex (TopCat.of M) 1) :
    discrepancy A (sectionOfSignCoverHomeomorph e E hE s) σ =
      discrepancy B s (simplexReindex (X := TopCat.of M) (Y := TopCat.of N) e 1 σ) := by
  classical
  have edge (t : unitInterval) :
      edgePath (simplexReindex (X := TopCat.of M) (Y := TopCat.of N) e 1 σ) t =
        e (edgePath σ t) := rfl
  unfold discrepancy
  congr 1
  apply propext
  constructor
  · rintro ⟨L, hL, h0, h1⟩
    refine ⟨(⟨E, E.continuous⟩ : C(P, Q)).comp L, ?_, ?_, ?_⟩
    · funext t
      exact (hE (L t)).trans ((congrArg e (congrFun hL t)).trans (edge t).symm)
    · change E (L 0) = s.vector _
      rw [h0, edge]
      exact E.apply_symm_apply _
    · change E (L 1) = s.vector _
      rw [h1, edge]
      exact E.apply_symm_apply _
  · rintro ⟨L, hL, h0, h1⟩
    refine ⟨(⟨E.symm, E.symm.continuous⟩ : C(Q, P)).comp L, ?_, ?_, ?_⟩
    · funext t
      apply e.injective
      change e (A.proj (E.symm (L t))) = e (edgePath σ t)
      rw [← hE, E.apply_symm_apply]
      exact (congrFun hL t).trans (edge t)
    · change E.symm (L 0) = E.symm (s.vector (e (edgePath σ 0)))
      rw [h0, edge]
    · change E.symm (L 1) = E.symm (s.vector (e (edgePath σ 1)))
      rw [h1, edge]

set_option backward.isDefEq.respectTransparency false in
private theorem signCochain_reindex {M P : Type u} {N Q : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    (A : SignBundle M P) (B : SignBundle N Q)
    (e : M ≃ₜ N) (E : P ≃ₜ Q) (hE : ∀ x, B.proj (E x) = e (A.proj x))
    (s : UnitVectorChoice B) :
    ordinaryCochainDegreeReindex (X := TopCat.of M) (Y := TopCat.of N) e 1 (cochain B s) =
      cochain A (sectionOfSignCoverHomeomorph e E hE s) := by
  apply (ordinaryCochainsEquiv F₂ F₂ (TopCat.of M) 1).injective
  unfold cochain
  rw [LinearEquiv.apply_symm_apply]
  have hconj (b : Cochain F₂ (TopCat.of N) 1) :
      ordinaryCochainsEquiv F₂ F₂ (TopCat.of M) 1
        (ordinaryCochainDegreeReindex (X := TopCat.of M) (Y := TopCat.of N) e 1
          ((ordinaryCochainsEquiv F₂ F₂ (TopCat.of N) 1).symm b)) = cochainReindex e 1 b := by
    apply LinearMap.ext
    intro c
    let iM := (ordinaryNonnegativeIso F₂ F₂ (TopCat.of M) 1).toLinearEquiv
    let iN := (ordinaryNonnegativeIso F₂ F₂ (TopCat.of N) 1).toLinearEquiv
    change b (iN (iN.symm (chainReindex e 1 (iM (iM.symm c))))) = b (chainReindex e 1 c)
    simp only [LinearEquiv.apply_symm_apply]
  rw [hconj]
  apply Finsupp.lhom_ext
  intro σ r
  rw [cochainReindex_apply, chainReindex_single]
  simp only [Finsupp.llift_apply, Finsupp.lift_apply]
  rw [Finsupp.sum_single_index (h := fun x r => r • discrepancy B s x) (zero_smul _ _),
    Finsupp.sum_single_index (h := fun x r =>
      r • discrepancy A (sectionOfSignCoverHomeomorph e E hE s) x) (zero_smul _ _),
    discrepancy_reindex A B e E hE s σ]

/-- The orientation class of a line is preserved by an identification of its
unit-frame covers across universes. -/
theorem signClass_reindex {M P : Type u} {N Q : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    (A : SignBundle M P) (B : SignBundle N Q)
    (e : M ≃ₜ N) (E : P ≃ₜ Q) (hE : ∀ x, B.proj (E x) = e (A.proj x)) :
    cohomologyReindex (X := TopCat.of M) (Y := TopCat.of N) e 1 (w1 B) = w1 A := by
  let s := chooseUnitVectors B
  let t := sectionOfSignCoverHomeomorph e E hE s
  have ha := Geo0702.Spin.OrientationClass.cocycle A t
  have hb := Geo0702.Spin.OrientationClass.cocycle B s
  rw [← Geo0702.Spin.OrientationClass.choiceIndependent A t,
    ← Geo0702.Spin.OrientationClass.choiceIndependent B s]
  unfold classFromChoice
  rw [dite_eq_left ha, dite_eq_left hb]
  let b : cycles (ordinaryCochains F₂ F₂ (TopCat.of N)) 1 := ⟨cochain B s, hb⟩
  let I := ordinaryCochainIso (X := TopCat.of M) (Y := TopCat.of N) e
  have h := congrArg ULift.down (cycleOfLiftIso_class I 1 b)
  change cohomologyReindex e 1 (cycleClass F₂ _ 1 b) = cycleClass F₂ _ 1 (cycleOfLiftIso I 1 b) at h
  erw [h]
  congr 1
  apply Subtype.ext
  exact (cycleOfLiftIso_val I 1 b).trans (signCochain_reindex A B e E hE s)

open JointGeometry.Homology.Specs (homologyFunctor cohomologyFunctor)
open P202Specs.UniversalCoefficientsCohomology (dualMap)

theorem homologyReindex_natural {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℤ) (z : H F₂ X n) :
    homologyReindex e' n ((homologyFunctor F₂ n).map f z) =
      (homologyFunctor F₂ n).map g (homologyReindex e n z) :=
  congrArg (fun k => (k (ULift.up z)).down)
    (homologyIsoOfLiftIso_natural (ordinaryChainIso e) (ordinaryChainIso e')
      ((ordinaryFunctor F₂ F₂).map f) ((ordinaryFunctor F₂ F₂).map g)
      (ordinaryChainIso_natural e e' f g h) n)

private theorem kronecker_pullback {Z Z' : TopCat.{u}} (f : Z ⟶ Z') (n : ℤ)
    (a : HC F₂ Z' n) (z : H F₂ Z n) :
    kronecker F₂ Z n ((cohomologyFunctor F₂ n).map f.op a) z =
      kronecker F₂ Z' n a ((homologyFunctor F₂ n).map f z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    (C := ordinaryComplex F₂ F₂ Z') (D := ordinaryComplex F₂ F₂ Z)
    ((ordinaryFunctor F₂ F₂).map f) LinearMap.id n a z
  erw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem cohomologyReindex_natural {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℤ) (a : HC F₂ Y' n) :
    cohomologyReindex e n ((cohomologyFunctor F₂ n).map g.op a) =
      (cohomologyFunctor F₂ n).map f.op (cohomologyReindex e' n a) := by
  apply (P202.UniversalCoefficients.evaluation_bijective F₂ (ordinaryComplex F₂ F₂ X) n).injective
  apply LinearMap.ext
  intro z
  calc
    _ = kronecker F₂ Y n ((cohomologyFunctor F₂ n).map g.op a) (homologyReindex e n z) :=
      kronecker_reindex e n _ _
    _ = kronecker F₂ Y' n a ((homologyFunctor F₂ n).map g (homologyReindex e n z)) :=
      kronecker_pullback g n _ _
    _ = kronecker F₂ Y' n a (homologyReindex e' n ((homologyFunctor F₂ n).map f z)) :=
      congrArg (kronecker F₂ Y' n a) (homologyReindex_natural e e' f g h n z).symm
    _ = kronecker F₂ X' n (cohomologyReindex e' n a) ((homologyFunctor F₂ n).map f z) :=
      (kronecker_reindex e' n _ _).symm
    _ = _ := (kronecker_pullback f n _ _).symm

open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.CupProduct (hPullback)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (Coefficient term formula projection)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (Coefficients SatisfiesRelation coefficients)
open private formula_ring_eq product_eq power_eq from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney

private theorem cohomologyReindex_cast (e : X ≃ₜ Y) {p q : ℤ} (h : p = q) (a : HC F₂ Y p) :
    cohomologyReindex e q (cast (congrArg (fun n => (HC F₂ Y n : Type v)) h) a) =
      cast (congrArg (fun n => (HC F₂ X n : Type u)) h) (cohomologyReindex e p a) := by
  subst q
  rfl

private theorem cohomologyReindex_power (e : X ≃ₜ Y) (x : HC F₂ Y 1) (n : ℕ) :
    cohomologyReindex e (n : ℤ) (cupPower (cupRing.ring Y) x n) =
      cupPower (cupRing.ring X) (cohomologyReindex e 1 x) n := by
  induction n with
  | zero => exact cohomologyReindex_one e
  | succ n ih =>
    change cohomologyReindex e (↑(n+1) : ℤ)
        (hCup F₂ Y n 1 (cupPower (cupRing.ring Y) x n) x) =
      hCup F₂ X n 1 (cupPower (cupRing.ring X) (cohomologyReindex e 1 x) n)
        (cohomologyReindex e 1 x)
    exact (cohomologyReindex_cup e n 1 _ _).trans
      (congrArg (fun z => hCup F₂ X n 1 z (cohomologyReindex e 1 x)) ih)

set_option backward.isDefEq.respectTransparency false in
private theorem cohomologyReindex_term {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (x : HC F₂ Y 1) (k j : ℕ)
    (a : Coefficient Y' k j) :
    cohomologyReindex e (k : ℤ) (term g cupRing x k j a) =
      term f cupRing (cohomologyReindex e 1 x) k j (cohomologyReindex e' ((k : ℤ) - j) a) := by
  unfold term
  split_ifs with hj
  · dsimp only
    let hsub : (k : ℤ) - j = ((k - j : ℕ) : ℤ) := by omega
    let hadd : ((k - j + j : ℕ) : ℤ) = (k : ℤ) := by omega
    let b : HC F₂ Y' (k - j : ℕ) :=
      cast (congrArg (fun n => (HC F₂ Y' n : Type v)) hsub) a
    have h₁ := cohomologyReindex_cast e hadd
      (hCup F₂ Y (k-j) j (hPullback F₂ g (k-j) b) (cupPower (cupRing.ring Y) x j))
    have h₂ := cohomologyReindex_cast e' hsub a
    change cohomologyReindex e (k : ℤ) (cast _ (hCup F₂ Y (k-j) j
      (hPullback F₂ g (k-j) b) (cupPower (cupRing.ring Y) x j))) =
      cast _ (hCup F₂ X (k-j) j
        (hPullback F₂ f (k-j) (cast _ (cohomologyReindex e' ((k : ℤ) - j) a)))
        (cupPower (cupRing.ring X) (cohomologyReindex e 1 x) j))
    rw [h₁, cohomologyReindex_cup, cohomologyReindex_power, ← h₂]
    congr 2
    exact congrArg (hCup F₂ X (k-j) j) (cohomologyReindex_natural e e' f g h (↑(k-j : ℕ) : ℤ) b)
  · exact map_zero _

set_option backward.isDefEq.respectTransparency false in
private theorem cohomologyReindex_formula {X' : TopCat.{u}} {Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (x : HC F₂ Y 1) (r k : ℕ)
    (a : ∀ j : Fin r, Coefficient Y' k j.val) :
    cohomologyReindex e k (formula g cupRing x r k a) =
      formula f cupRing (cohomologyReindex e 1 x) r k
        (fun j => cohomologyReindex e' ((k : ℤ) - j.val) (a j)) := by
  unfold formula
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => cohomologyReindex_term e e' f g h x k j.val (a j))

open Bundle
open SmoothManifolds.ModelData (Euclidean)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.Lines (dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Geo0702.Spin.Lines (realizeFrames)
open private unitFrameHomeomorph from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney

section Projective

universe w w'

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {m : ℕ} {I : Type w} {J : Type w'} {E : M → Type u} {F : N → Type v}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
  (A : MetricBundle m I E) (B : MetricBundle m J F)

private def projectiveReindex (U : A.UnitVectors ≃ₜ B.UnitVectors)
    (hU : ∀ p, U (A.antipodal p) = B.antipodal (U p)) : A.Space ≃ₜ B.Space :=
  Homeomorph.Quotient.congr (rX := A.antipodalSetoid) (rY := B.antipodalSetoid) U fun p q => by
    change p = q ∨ p = A.antipodal q ↔ U p = U q ∨ U p = B.antipodal (U q)
    rw [← hU, U.injective.eq_iff, U.injective.eq_iff]

private theorem projectiveReindex_proj (e : M ≃ₜ N)
    (U : A.UnitVectors ≃ₜ B.UnitVectors) (hU : ∀ p, U (A.antipodal p) = B.antipodal (U p))
    (hp : ∀ p, (U p).val.proj = e p.val.proj) (x : A.Space) :
    e (projection A x) = projection B (projectiveReindex A B U hU x) := by
  induction x using Quotient.ind with
  | _ p => exact (hp p).symm

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveReindex_line (U : A.UnitVectors ≃ₜ B.UnitVectors)
    (hU : ∀ p, U (A.antipodal p) = B.antipodal (U p))
    {K : Type (max u w)} {L : Type (max v w')}
    (T : A.TautologicalPresentation K) (S : B.TautologicalPresentation L)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (G : FramePrincipalType (liftTransitions (dual S.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (hG : FramePrincipalFormula (liftTransitions (dual S.transitions)) G) :
    cohomologyReindex (X := TopCat.of A.Space) (Y := TopCat.of B.Space)
      (projectiveReindex A B U hU) 1 (w1 G) = w1 D := by
  obtain ⟨D', hD'⟩ := realizeFrames (liftTransitions T.transitions)
  obtain ⟨G', hG'⟩ := realizeFrames (liftTransitions S.transitions)
  let f := unitFrameHomeomorph A T D' hD'
  let g := unitFrameHomeomorph B S G' hG'
  let V := f.symm.trans (U.trans g)
  have hV (p : _) : G'.proj (V p) = projectiveReindex A B U hU (D'.proj p) := by
    obtain ⟨q, rfl⟩ := f.surjective p
    change G'.proj (g (U (f.symm (f q)))) = _
    rw [f.symm_apply_apply]
    have hdq : D'.proj (f q) = A.quotient q := hD'.1 _
    have hgq : G'.proj (g (U q)) = B.quotient (U q) := hG'.1 _
    rw [hdq, hgq]
    rfl
  rw [Geo0702.Spin.OrientationClass.dual T.transitions D' D hD' hD,
    Geo0702.Spin.OrientationClass.dual S.transitions G' G hG' hG]
  exact signClass_reindex D' G' (projectiveReindex A B U hU) V hV

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unique coefficients in the monic projective relation are transported
by an identification of the actual antipodal unit-vector covers. -/
theorem projectiveCoefficients_reindex (e : M ≃ₜ N)
    (U : A.UnitVectors ≃ₜ B.UnitVectors) (hU : ∀ p, U (A.antipodal p) = B.antipodal (U p))
    (hp : ∀ p, (U p).val.proj = e p.val.proj) (j : Fin (m+1)) :
    cohomologyReindex (X := TopCat.of M) (Y := TopCat.of N)
      e ((m+1 : ℕ) - (j.val : ℤ)) (coefficients B j) = coefficients A j := by
  let a : Coefficients (TopCat.of M) (m+1) := fun k =>
    cohomologyReindex (X := TopCat.of M) (Y := TopCat.of N)
      e ((m+1 : ℕ) - (k.val : ℤ)) (coefficients B k)
  suffices ha : SatisfiesRelation A a from
    congrFun ((JointGeometry.Flags.relation A).2 a ha) j
  intro K T D hD μ
  let S := (Geo0702.Spin.Projectivization.tautologicalPresentation B).2
  obtain ⟨G, hG⟩ := realizeFrames (liftTransitions (dual S.transitions))
  let V := projectiveReindex A B U hU
  have hL := projectiveReindex_line A B U hU T S D G hD hG
  have hB := (JointGeometry.Flags.relation B).1 S G hG cupRing
  have h := congrArg
    (cohomologyReindex (X := TopCat.of A.Space) (Y := TopCat.of B.Space) V (↑(m+1 : ℕ) : ℤ)) hB
  rw [map_add, map_zero, cohomologyReindex_power, cohomologyReindex_formula V e
    (projection A) (projection B) (projectiveReindex_proj A B e U hU hp), hL] at h
  rw [formula_ring_eq (projection A) μ cupRing, power_eq (μ.ring _) (cupRing.ring _)]
  exact h

open JointGeometry.Flags.Specs (whitneyValue)

set_option backward.isDefEq.respectTransparency false in
private theorem whitney_reindex_positive (e : M ≃ₜ N)
    (U : A.UnitVectors ≃ₜ B.UnitVectors) (hU : ∀ p, U (A.antipodal p) = B.antipodal (U p))
    (hp : ∀ p, (U p).val.proj = e p.val.proj) (i : ℕ) (hi : 0 < i) (hr : i ≤ m+1) :
    cohomologyReindex (X := TopCat.of M) (Y := TopCat.of N) e (i : ℤ) (whitneyValue B i) =
      whitneyValue A i := by
  simp only [whitneyValue, dite_eq_right hi.ne', dite_eq_left hr, _root_.Specs.Geo0702.Spin.StiefelWhitney.w]
  let j : Fin (m+1) := ⟨m+1-i, by omega⟩
  have h : (↑(m+1 : ℕ) : ℤ) - ↑j.val = ↑i := by dsimp [j]; omega
  exact (cohomologyReindex_cast (X := TopCat.of M) (Y := TopCat.of N) e h (coefficients B j)).trans
    (congrArg (cast (congrArg (fun n : ℤ => (HC F₂ (TopCat.of M) n : Type u)) h))
      (projectiveCoefficients_reindex A B e U hU hp j))

set_option backward.isDefEq.respectTransparency false in
/-- The monomial class follows by applying the graded algebra comparison to
the elementary expression in the Whitney classes. -/
theorem bundleClass_reindex (e : M ≃ₜ N)
    (U : A.UnitVectors ≃ₜ B.UnitVectors) (hU : ∀ p, U (A.antipodal p) = B.antipodal (U p))
    (hp : ∀ p, (U p).val.proj = e p.val.proj) {d : ℕ} (lam : Nat.Partition d) :
    cupAlgebraReindex (X := TopCat.of M) (Y := TopCat.of N) e
        (JointGeometry.Characteristic.Specs.bundleClass B lam) =
      JointGeometry.Characteristic.Specs.bundleClass A lam := by
  unfold JointGeometry.Characteristic.Specs.bundleClass
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  rw [cupAlgebraReindex_homogeneous,
    whitney_reindex_positive A B e U hU hp _ (by omega) (by have := i.isLt; omega)]

end Projective

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.ModelData (ModelChart)
open SmoothManifolds (ManifoldSmoothAt LocalCoordinateExtension)
open SmoothManifolds.PartitionData (ScalarContDiffAt)
open SmoothManifolds.TangentData (SmoothGerm TangentSpace germEvaluation germRealAlgebra
  GermChartExtension)
open SmoothManifolds.TangentBundleData (TangentBundleStructure)
open P202.MetricData (tangentRealization tangentStructure)
open Filter Set
open scoped Topology ContDiff

section Tangent

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {d : ℕ} {a : ModelKind} (S : Manifold d a M) (T : Manifold d a N) (e : M ≃ₜ N)
  (hf : JointGeometry.Smooth.IsSmoothMap S T e)
  (hg : JointGeometry.Smooth.IsSmoothMap T S e.symm)

private def pullbackGerm (p : M) : Germ (𝓝 (e p)) ℝ →ₐ[ℝ] Germ (𝓝 p) ℝ where
  toFun g := g.compTendsto e e.continuous.continuousAt
  map_zero' := rfl
  map_one' := rfl
  map_add' g h := Germ.inductionOn g (fun _ => Germ.inductionOn h (fun _ => rfl))
  map_mul' g h := Germ.inductionOn g (fun _ => Germ.inductionOn h (fun _ => rfl))
  commutes' _ := rfl

include hf in
private theorem germ_pullback_smooth (p : M) (g : SmoothGerm T (e p)) :
    pullbackGerm e p g.val ∈ SmoothManifolds.TangentData.smoothGermAlgebra S p := by
  obtain ⟨r, hr, he⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T (e p) g.val).mp
    g.property
  rw [he]
  apply Algebra.subset_adjoin
  refine ⟨r ∘ e, ⟨hr.1.comp (hf p).1, ?_⟩, rfl⟩
  intro c hc hp
  obtain ⟨b, hb, hbp⟩ := T.smoothStructure.property.1.1 (e p)
  exact LocalCoordinateExtension.comp
    (LocalCoordinateExtension.precomp (hr.2 b hb hbp) (hf p).1 rfl) ((hf p).2 c hc b hb hp hbp)

private def pullbackSmoothGerm (p : M) : SmoothGerm T (e p) →ₐ[ℝ] SmoothGerm S p :=
  ((pullbackGerm e p).comp (SmoothManifolds.TangentData.smoothGermAlgebra T (e p)).val).codRestrict
    _ (germ_pullback_smooth S T e hf p)

private def tangentPushLinear (p : M) : TangentSpace S p →ₗ[ℝ] TangentSpace T (e p) where
  toFun z := ⟨z.val.comp (pullbackSmoothGerm S T e hf p).toLinearMap, by
    intro f g
    change z.val (pullbackSmoothGerm S T e hf p (f * g)) = _
    rw [map_mul, z.property]
    have h (q : SmoothGerm T (e p)) :
        germEvaluation S p (pullbackSmoothGerm S T e hf p q) = germEvaluation T (e p) q := by
      change (pullbackGerm e p q.val).value = q.val.value
      induction q.val using Germ.inductionOn with | _ r => rfl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

private def transportedChart (c : ModelChart d a M) : ModelChart d a N :=
  e.symm.toOpenPartialHomeomorph.trans c

include hf hg in
private theorem transportedChart_mem (c : ModelChart d a M) (hc : c ∈ S.smoothStructure.val) :
    transportedChart e c ∈ T.smoothStructure.val :=
  SmoothManifolds.transportAtlas_subset_of_maps T.smoothStructure.property e hf hg ⟨c, hc, rfl⟩

private theorem transportedChart_source (c : ModelChart d a M) (p : M) (hp : p ∈ c.source) :
    e p ∈ (transportedChart e c).source := by
  change e p ∈ Set.univ ∧ e.symm (e p) ∈ c.source
  rw [e.symm_apply_apply]
  exact ⟨Set.mem_univ _, hp⟩

private theorem tangentPush_coordinates (c : ModelChart d a M) (hc : c ∈ S.smoothStructure.val)
    {p : M} (hp : p ∈ c.source) (z : TangentSpace S p) :
    (tangentStructure T).fiberCoordinates.equiv (transportedChart e c)
      (transportedChart_mem S T e hf hg c hc) (e p) (transportedChart_source e c p hp)
      (tangentPushLinear S T e hf p z) =
    (tangentStructure S).fiberCoordinates.equiv c hc p hp z := by
  obtain ⟨f, hfv, hfe⟩ := (tangentStructure T).fiberCoordinates.isCoordinates (transportedChart e c)
      (transportedChart_mem S T e hf hg c hc) (e p) (transportedChart_source e c p hp)
  obtain ⟨g, hgv, hge⟩ := (tangentStructure S).fiberCoordinates.isCoordinates c hc p hp
  ext i
  rw [hfe, hge]
  change z.val (pullbackSmoothGerm S T e hf p (f i)) = z.val (g i)
  congr 1
  apply Subtype.ext
  change pullbackGerm e p (f i).val = (g i).val
  rw [hfv, hgv]
  change Germ.ofFun (fun y => ((transportedChart e c) (e y)).val i) = _
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun y => by
    change (c (e.symm (e y))).val i = (c y).val i
    rw [e.symm_apply_apply])

private def tangentFiberReindex (p : M) : TangentSpace S p ≃ₗ[ℝ] TangentSpace T (e p) :=
  LinearEquiv.ofBijective (tangentPushLinear S T e hf p) (by
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    let A := (tangentStructure S).fiberCoordinates.equiv c hc p hp
    let B := (tangentStructure T).fiberCoordinates.equiv (transportedChart e c)
      (transportedChart_mem S T e hf hg c hc) (e p) (transportedChart_source e c p hp)
    have h : tangentPushLinear S T e hf p = (A.trans B.symm).toLinearMap := by
      apply LinearMap.ext
      intro z
      apply B.injective
      exact (tangentPush_coordinates S T e hf hg c hc hp z).trans (B.apply_symm_apply _).symm
    rw [h]
    exact (A.trans B.symm).bijective)

end Tangent

section TangentContinuity

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {d : ℕ} {a : ModelKind} (S : Manifold d a M) (T : Manifold d a N) (e : M ≃ₜ N)
  (hf : JointGeometry.Smooth.IsSmoothMap S T e)
  (hg : JointGeometry.Smooth.IsSmoothMap T S e.symm)

private def totalSpaceSigma (P : Type*) (G : P → Type*) :
    TotalSpace (Euclidean d) G ≃ Σ p, G p :=
  ⟨fun z => ⟨z.proj, z.snd⟩, fun z => ⟨z.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩

private def tangentTotalEquiv :
    TotalSpace (Euclidean d) (TangentSpace S) ≃ TotalSpace (Euclidean d) (TangentSpace T) :=
  (totalSpaceSigma M _).trans ((Equiv.sigmaCongr e.toEquiv (fun p =>
    (tangentFiberReindex S T e hf hg p).toEquiv)).trans (totalSpaceSigma N _).symm)

private theorem tangentTotalEquiv_chart
    (c : ModelChart d a M) (hc : c ∈ S.smoothStructure.val)
    (p : TotalSpace (Euclidean d) (TangentSpace S)) (hp : p.proj ∈ c.source) :
    let R := tangentRealization S
    let Q := tangentRealization T
    letI := R.space.topology
    letI := Q.space.topology
    (Q.space.bundle.trivialization ⟨transportedChart e c, transportedChart_mem S T e hf hg c hc⟩)
        (tangentTotalEquiv S T e hf hg p) =
      (e p.proj, (R.space.bundle.trivialization ⟨c, hc⟩ p).2) := by
  let R := tangentRealization S
  let Q := tangentRealization T
  let := R.space.topology
  let := Q.space.topology
  apply Prod.ext
  · let k := (⟨transportedChart e c, transportedChart_mem S T e hf hg c hc⟩ :
        SmoothManifolds.BundleOperationsData.TangentIndex T)
    let q := tangentTotalEquiv S T e hf hg p
    let B := Q.space.bundle.trivialization k
    have hq : q ∈ B.source := by
      rw [B.mem_source, Q.space.bundle.trivialization_baseSet, Q.baseSet]
      exact transportedChart_source e c p.proj hp
    exact B.proj_toFun q hq
  · rw [Q.coordinates _ _ (transportedChart_source e c p.proj hp), R.coordinates _ _ hp]
    exact tangentPush_coordinates S T e hf hg c hc hp p.snd

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_tangentTotalEquiv :
    letI := (tangentRealization S).space.topology
    letI := (tangentRealization T).space.topology
    Continuous (tangentTotalEquiv S T e hf hg) := by
  let R := tangentRealization S
  let Q := tangentRealization T
  let := R.space.topology
  let := Q.space.topology
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.proj
  let A := R.space.bundle.trivialization ⟨c, hc⟩
  let B := Q.space.bundle.trivialization ⟨transportedChart e c, transportedChart_mem S T e hf hg c hc⟩
  let f := tangentTotalEquiv S T e hf hg
  have hA (y : _) : y ∈ A.source ↔ y.proj ∈ c.source := by
    rw [A.mem_source]
    exact show _ ↔ _ by simp only [A, R.space.bundle.trivialization_baseSet, R.baseSet]
  have hB (y : _) : f y ∈ B.source ↔ y.proj ∈ c.source := by
    rw [B.mem_source]
    change e y.proj ∈ B.baseSet ↔ _
    simp only [B, Q.space.bundle.trivialization_baseSet, Q.baseSet]
    change (e y.proj ∈ Set.univ ∧ e.symm (e y.proj) ∈ c.source) ↔ _
    simp
  let g := fun y => B.toOpenPartialHomeomorph.symm (e y.proj, (A y).2)
  have htarget : (e p.proj, (A p).2) ∈ B.target := by
    rw [← tangentTotalEquiv_chart S T e hf hg c hc p hp]
    exact B.map_source ((hB p).mpr hp)
  have hproj : ContinuousAt (fun y => e y.proj) p :=
    e.continuous.continuousAt.comp (A.continuousAt_proj ((hA p).mpr hp))
  have hBcont : ContinuousAt (fun z : N × Euclidean d => B.toOpenPartialHomeomorph.symm z)
      (e p.proj, (A p).2) := B.toOpenPartialHomeomorph.symm.continuousAt htarget
  have hpair : ContinuousAt (fun y : TotalSpace (Euclidean d) (TangentSpace S) =>
      (e y.proj, (A y).2)) p := hproj.prodMk ((A.continuousAt ((hA p).mpr hp)).snd)
  have hcont : ContinuousAt g p := hBcont.comp_of_eq hpair rfl
  apply hcont.congr
  filter_upwards [A.open_source.mem_nhds ((hA p).mpr hp)] with y hy
  have hc' := (hA y).mp hy
  change B.toOpenPartialHomeomorph.symm (e y.proj, (A y).2) = f y
  rw [← tangentTotalEquiv_chart S T e hf hg c hc y hc']
  exact B.symm_apply_apply ((hB y).mpr hc')

private theorem transportedChart_cancel (c : ModelChart d a M) :
    transportedChart e.symm (transportedChart e c) = c := by
  apply OpenPartialHomeomorph.ext
  · intro y
    change c (e.symm (e y)) = c y
    rw [e.symm_apply_apply]
  · intro y
    change e.symm (e (c.symm y)) = c.symm y
    rw [e.symm_apply_apply]
  · ext y
    change (y ∈ univ ∧ (e y ∈ univ ∧ e.symm (e y) ∈ c.source)) ↔ y ∈ c.source
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem tangentTotalEquiv_leftInverse :
    Function.LeftInverse (tangentTotalEquiv T S e.symm hg hf) (tangentTotalEquiv S T e hf hg) := by
  intro p
  let R := tangentRealization S
  let Q := tangentRealization T
  let := R.space.topology
  let := Q.space.topology
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.proj
  let c' := transportedChart e c
  have hc' := transportedChart_mem S T e hf hg c hc
  let q := tangentTotalEquiv S T e hf hg p
  let z := tangentTotalEquiv T S e.symm hg hf q
  have hq : q.proj ∈ c'.source := transportedChart_source e c p.proj hp
  have hz : z.proj = p.proj := e.symm_apply_apply p.proj
  let A := R.space.bundle.trivialization ⟨c, hc⟩
  apply A.injOn
  · rw [A.mem_source]
    change z.proj ∈ A.baseSet
    simpa only [A, R.space.bundle.trivialization_baseSet, R.baseSet, hz] using hp
  · rw [A.mem_source]
    simpa only [A, R.space.bundle.trivialization_baseSet, R.baseSet] using hp
  have H := tangentTotalEquiv_chart T S e.symm hg hf c' hc' q hq
  have H' := tangentTotalEquiv_chart S T e hf hg c hc p hp
  have hc'' : (⟨transportedChart e.symm c', transportedChart_mem T S e.symm hg hf c' hc'⟩ :
      SmoothManifolds.BundleOperationsData.TangentIndex S) = ⟨c, hc⟩ :=
    Subtype.ext (transportedChart_cancel e c)
  rw [hc''] at H
  refine H.trans (Prod.ext ?_ ((congrArg (fun z : N × Euclidean d => z.2) H')))
  change e.symm (e p.proj) = (A p).1
  rw [e.symm_apply_apply]
  exact (A.proj_toFun p
    (A.mem_source.mpr (by simpa only [A, R.space.bundle.trivialization_baseSet, R.baseSet] using hp))).symm

private def tangentTotalHomeomorph :
    letI := (tangentRealization S).space.topology
    letI := (tangentRealization T).space.topology
    TotalSpace (Euclidean d) (TangentSpace S) ≃ₜ TotalSpace (Euclidean d) (TangentSpace T) where
  toEquiv := tangentTotalEquiv S T e hf hg
  continuous_toFun := continuous_tangentTotalEquiv S T e hf hg
  continuous_invFun := by
    have hh := (tangentTotalEquiv_leftInverse S T e hf hg).eq_rightInverse
      (tangentTotalEquiv S T e hf hg).right_inv
    rw [← hh]
    exact continuous_tangentTotalEquiv T S e.symm hg hf


end TangentContinuity

open JointGeometry.Characteristic.BundleAlgebra (bundleClass_metric_independent bundleDegree
  tangentClass_localDiffeomorphism)
open JointGeometry.Characteristic.Specs (bundleClass)
open private continuous_sameFibrePairing from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

section TangentCharacteristic

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {m : ℕ} {a : ModelKind} (S : Manifold (m+1) a M) (T : Manifold (m+1) a N) (e : M ≃ₜ N)
  (hf : JointGeometry.Smooth.IsSmoothMap S T e)
  (hg : JointGeometry.Smooth.IsSmoothMap T S e.symm)

private abbrev tangentMetricBundle {M : Type u} [TopologicalSpace M] {m : ℕ} {a : ModelKind}
    (S : Manifold (m+1) a M) :=
  let R := tangentRealization S
  letI := R.space.topology
  let g := Classical.choice (Geo0702.exists_riemannianMetric S)
  (Geo0702.Spin.Projectivization.underlyingMetricBundle R.space.bundle g).val

set_option backward.isDefEq.respectTransparency false in
private def pullbackTangentMetric :
    letI := (tangentRealization S).space.topology
    MetricBundle m (SmoothManifolds.BundleOperationsData.TangentIndex S) (TangentSpace S) := by
  let R := tangentRealization S
  let Q := tangentRealization T
  letI := R.space.topology
  letI := Q.space.topology
  let A := tangentMetricBundle S
  let B := tangentMetricBundle T
  let L := tangentFiberReindex S T e hf hg
  let H := tangentTotalHomeomorph S T e hf hg
  exact { A with
    metric := fun x => (B.metric (e x)).compl₁₂ (L x).toLinearMap (L x).toLinearMap
    symmetric := fun x v w => B.symmetric (e x) (L x v) (L x w)
    positive := fun x v hv => B.positive (e x) (L x v) (fun h => hv ((L x).map_eq_zero_iff.mp h))
    continuousMetric := by
      intro i
      let Z := (A.chart i).baseSet × Euclidean (m+1) × Euclidean (m+1)
      let f (p : Z) := (A.chart i).symm p.1.val p.2.1
      let g (p : Z) := (A.chart i).symm p.1.val p.2.2
      have h₁ : Continuous (fun p : Z => (⟨p.1.val, f p⟩ : TotalSpace (Euclidean (m+1)) (TangentSpace S))) :=
        (A.chart i).continuousOn_symm.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
          (fun p => ⟨p.1.property, Set.mem_univ _⟩)
      have h₂ : Continuous (fun p : Z => (⟨p.1.val, g p⟩ : TotalSpace (Euclidean (m+1)) (TangentSpace S))) :=
        (A.chart i).continuousOn_symm.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
          (fun p => ⟨p.1.property, Set.mem_univ _⟩)
      exact continuous_sameFibrePairing B (fun p : Z => ⟨e p.1.val, L p.1.val (g p)⟩)
        (fun p => L p.1.val (f p)) (H.continuous.comp h₂) (H.continuous.comp h₁) }

private def unitTangentHomeomorph :
    (pullbackTangentMetric S T e hf hg).UnitVectors ≃ₜ (tangentMetricBundle T).UnitVectors :=
  (tangentTotalHomeomorph S T e hf hg).subtype (fun _ => Iff.rfl)

private theorem tangent_neg_one_smul {P : Type w} [TopologicalSpace P]
    {d : ℕ} {b : ModelKind} {V : Manifold d b P} {x : P} (v : TangentSpace V x) :
    (-1 : ℝ) • v = -v := by
  apply Subtype.ext
  apply LinearMap.ext
  intro g
  change (-1 : ℝ) * v.val g = -(v.val g)
  exact neg_one_mul _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem unitTangentHomeomorph_antipodal
    (p : (pullbackTangentMetric S T e hf hg).UnitVectors) :
    unitTangentHomeomorph S T e hf hg ((pullbackTangentMetric S T e hf hg).antipodal p) =
      (tangentMetricBundle T).antipodal (unitTangentHomeomorph S T e hf hg p) := by
  apply Subtype.ext
  let L := (tangentFiberReindex S T e hf hg p.val.proj).toLinearMap
  let z := p.val.snd
  let mk := fun v => (⟨e p.val.proj, v⟩ : TotalSpace (Euclidean (m+1)) (TangentSpace T))
  change mk (L (-z)) = mk (-L z)
  have hn : L (-z) = -L z := by
    have hs := L.map_smul' (-1 : ℝ) z
    change L ((-1 : ℝ) • z) = (-1 : ℝ) • L z at hs
    have hz := @tangent_neg_one_smul M _ (m+1) a S p.val.proj z
    have hz' := @tangent_neg_one_smul N _ (m+1) a T (e p.val.proj) (L z)
    exact (congrArg (fun x => L x) hz.symm).trans (hs.trans hz')
  exact congrArg mk hn

include hf hg in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem tangentClass_reindex_positive (lam : Nat.Partition (m+1)) :
    cohomologyReindex (X := TopCat.of M) (Y := TopCat.of N) e (↑(m+1 : ℕ) : ℤ)
      (tangentClass T lam (m+1)) = tangentClass S lam (m+1) := by
  let R := tangentRealization S
  let Q := tangentRealization T
  let := R.space.topology
  let := Q.space.topology
  let A := tangentMetricBundle S
  let B := tangentMetricBundle T
  let A' := pullbackTangentMetric S T e hf hg
  let U := unitTangentHomeomorph S T e hf hg
  have h := bundleClass_reindex A' B e U (unitTangentHomeomorph_antipodal S T e hf hg)
    (fun _ => rfl) lam
  rw [← bundleClass_metric_independent A A' lam] at h
  have hdegree := bundleDegree B lam
  have h' : cupAlgebraReindex (X := TopCat.of M) (Y := TopCat.of N) e
      (homogeneous (m+1) (bundleClass B lam (m+1))) = bundleClass A lam :=
    (congrArg (cupAlgebraReindex (X := TopCat.of M) (Y := TopCat.of N) e) hdegree).symm.trans h
  rw [cupAlgebraReindex_homogeneous] at h'
  have H := congrArg (fun z : Cohomology (TopCat.of M) => z (m+1)) h'
  change (DFinsupp.single (m+1 : ℕ) _) (m+1) = _ at H
  rw [DFinsupp.single_eq_same] at H
  exact H

end TangentCharacteristic

private theorem characteristicNumber_closedEuclidean {M : Type u} [TopologicalSpace M]
    {d : ℕ} {a} (S : Manifold d a M) (T : Manifold d .euclidean M)
    (hS : IsClosedManifold S) (hT : IsClosedManifold T)
    (hf : JointGeometry.Smooth.IsSmoothMap S T id) (hg : JointGeometry.Smooth.IsSmoothMap T S id)
    (lam : Nat.Partition d) :
    characteristicNumber S hS lam = characteristicNumber T hT lam := by
  have hlocal : SmoothManifolds.TensorData.IsLocalDiffeomorphism S T id :=
    ⟨hf, fun p => ⟨id, hg p, rfl, EventuallyEq.rfl, EventuallyEq.rfl⟩⟩
  have H := tangentClass_localDiffeomorphism S T id hlocal lam
  change tangentClass S lam =
    JointGeometry.WhitneySum.totalPullback (𝟙 (TopCat.of M)) (tangentClass T lam) at H
  have h := congrArg (fun c : Cohomology (TopCat.of M) => c d) H
  rw [JointGeometry.WhitneySum.totalPullback_component] at h
  change tangentClass S lam d = (cohomologyFunctor F₂ (d : ℤ)).map
    (𝟙 (TopCat.of M)).op (tangentClass T lam d) at h
  rw [op_id, CategoryTheory.Functor.map_id] at h
  change tangentClass S lam d = tangentClass T lam d at h
  unfold characteristicNumber
  rw [h]
  rfl

private theorem characteristicNumber_reindex_euclidean {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {d : ℕ}
    (S : Manifold d .euclidean M) (T : Manifold d .euclidean N)
    (hS : IsClosedManifold S) (hT : IsClosedManifold T)
    (e : M ≃ₜ N) (hf : JointGeometry.Smooth.IsSmoothMap S T e)
    (hg : JointGeometry.Smooth.IsSmoothMap T S e.symm) (lam : Nat.Partition d) :
    characteristicNumber S hS lam = characteristicNumber T hT lam := by
  cases d with
  | zero => exact characteristicNumber_reindex_zero e S T hS hT lam
  | succ m =>
    exact characteristicNumber_reindex_of_tangentClass e S T hS hT lam
      (tangentClass_reindex_positive S T e hf hg lam)

private theorem ordinaryHomeomorph_symm_smooth {d : ℕ} {a b} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold d a M} {T : Manifold d b N}
    (D : (onePiece S).Diffeomorph (onePiece T)) :
    JointGeometry.Smooth.IsSmoothMap T S (ordinaryHomeomorph D).symm :=
  ordinaryHomeomorph_smooth (finiteDiffeomorph_symm D)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full-universe comparison, conditional on the frozen Type-zero
representative comparison. -/
theorem representativeNumber_eq_characteristicNumber_universe_conditional
    (small : representativeNumber_eq_characteristicNumber_type) :
    UniverseComparisonSpecs.representativeNumber_eq_characteristicNumber_universe_type.{u} := by
  intro d a M _ S hS A D lam
  obtain ⟨T, hT, ⟨F⟩⟩ := JointGeometry.Bordism.realize A
  let D' := finiteDiffeomorph_trans D F
  let e := ordinaryHomeomorph D'
  have hforward := ordinaryHomeomorph_smooth D'
  have hbackward := ordinaryHomeomorph_symm_smooth D'
  obtain ⟨E, K, hK⟩ := JointGeometry.Smooth.closedEuclidean S hS
  have hE : IsClosedManifold E := ⟨hS.1, SmoothManifolds.intrinsicBoundary_euclidean E⟩
  have hSE : JointGeometry.Smooth.IsSmoothMap S E id := by
    have h := K.contDiff_toFun
    change JointGeometry.Smooth.IsSmoothMap S E K.toEquiv at h
    rwa [hK] at h
  have hES : JointGeometry.Smooth.IsSmoothMap E S id := by
    have h := K.contDiff_invFun
    change JointGeometry.Smooth.IsSmoothMap E S K.toEquiv.symm at h
    rwa [hK] at h
  have hET : JointGeometry.Smooth.IsSmoothMap E T e :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hES hforward
  have hTE : JointGeometry.Smooth.IsSmoothMap T E e.symm :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hbackward hSE
  calc
    representativeNumber_value lam A = characteristicNumber T hT lam :=
      small T hT A (finiteDiffeomorph_symm F) lam
    _ = characteristicNumber E hE lam :=
      (characteristicNumber_reindex_euclidean E T hE hT e hET hTE lam).symm
    _ = characteristicNumber S hS lam :=
      (characteristicNumber_closedEuclidean S E hS hE hSE hES lam).symm

end

end JointGeometry.Characteristic.UniverseComparison

universe v8_closure_ea4b342b61cdc586_u0
theorem _root_.«JointGeometry».«Characteristic».«UniverseComparison».«representativeNumber_eq_characteristicNumber_universe» : _root_.«JointGeometry».«Characteristic».«UniverseComparisonSpecs».«representativeNumber_eq_characteristicNumber_universe_type».{v8_closure_ea4b342b61cdc586_u0} :=
  @_root_.«JointGeometry».«Characteristic».«UniverseComparison».«representativeNumber_eq_characteristicNumber_universe_conditional».{v8_closure_ea4b342b61cdc586_u0} (@_root_.«JointGeometry».«Characteristic».«SmallDescent».«representativeNumber_eq_characteristicNumber»)
