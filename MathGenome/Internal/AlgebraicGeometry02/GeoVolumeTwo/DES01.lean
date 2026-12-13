import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DES01
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.EffectiveModuleDescent
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.FiniteProjectiveDescent
import Batteries.Tactic.OpenPrivate

open CategoryTheory StrictModuleDataSpec DerivedFormalization.Descent
open scoped ChangeOfRings TensorProduct

namespace GeoVolumeTwo.DES01
universe u v w
noncomputable section

attribute [local instance] StrictModuleDataSpec.category
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

theorem exactness : Exactness.{u,v,w} := by
  constructor
  · intro A B _ _ _ _ M q
    exact AmitsurExactness.exactAt A B M q
  · intro A B _ _ _ _ M q
    exact AmitsurExactness.lifted_exactAt A B M q

open private baseChangeTensor from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.DescentCounit

theorem descent : Descent.{u,v,w} := by
  intro A B _ _ _ _
  let e := EffectiveModuleDescent.equivalence.{u,v,w} A B
  let P := finiteProjective.{u,max u v w} A
  let Q := finiteData.{u,v,w} A B
  let F := P.ι ⋙ e.functor
  have h : ∀ X, Q (F.obj X) := by
    intro X
    obtain ⟨hf,hp⟩ := X.property
    let t := baseChangeTensor.{u,v,w} (B := B) X.obj
    exact ⟨Module.Finite.equiv t.symm, Module.Projective.of_equiv' t.symm⟩
  refine ⟨EffectiveModuleDescent.effectiveEquivalence A B, h, ?_⟩
  change (Q.lift F h).IsEquivalence
  have : (Q.lift F h).EssSurj := by
    constructor
    intro Y
    let M := e.inverse.obj Y.obj
    let c : (B ⊗[A] M) ≃ₗ[B] Y.obj.module :=
      (baseChangeTensor.{u,v,w} (B := B) M).symm.trans ((StrictModuleDataSpec.forget).mapIso (e.counitIso.app Y.obj)).toLinearEquiv
    obtain ⟨hf,hp⟩ := Y.property
    have := Module.Finite.equiv c.symm
    have := Module.Projective.of_equiv' c.symm
    exact ⟨⟨M, finiteProjectiveDescent A B M⟩, ⟨Q.isoMk (e.counitIso.app Y.obj)⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

open private diagonalPosition_inv_generator diagonalPosition_hom_tmul
  alongTheta_generator insertPosition insertPosition_tmul from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.DescentCounit
open DescentCounitSpec (generator)

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

private def mult (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) : Power A B n →ₐ[A] B :=
  AmitsurAlgebras.liftFactors fun _ => AlgHom.id A B

private theorem mult_factor {n : ℕ} (i : Fin n) (b : B) :
    mult A B n (factor A B i b) = b :=
  AmitsurAlgebras.liftFactors_factor (fun _ => AlgHom.id A B) i b

private def collapse {n : ℕ} (i : Fin n) (N : ModuleCat.{max u v w} B) :
    (atPosition A B i).obj N ⟶ (ModuleCat.restrictScalars (mult A B n).toRingHom).obj N :=
  ((ModuleCat.extendRestrictScalarsAdj.{max u v w} (factor A B i).toRingHom).homEquiv _ _).symm
    (ConcreteCategory.ofHom (C := ModuleCat B) {
      toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro b x
        change b • x = mult A B n (factor A B i b) • x
        rw [mult_factor] })

private theorem collapse_gen {n : ℕ} (i : Fin n) (N : ModuleCat.{max u v w} B) (x : N) :
    collapse.{u,v,w} (A := A) i N (generator i x) = (show N from x) := by
  change ((ModuleCat.extendRestrictScalarsAdj.{max u v w} (factor A B i).toRingHom).homEquiv
    N ((ModuleCat.restrictScalars (mult A B n).toRingHom).obj N)
      (collapse.{u,v,w} (A := A) i N)) x = _
  unfold collapse
  rw [Equiv.apply_symm_apply]
  rfl

private theorem collapse_tmul {n : ℕ} (i : Fin n) (N : ModuleCat.{max u v w} B)
    (p : Power A B n) (x : N) :
    collapse.{u,v,w} (A := A) i N (p ⊗ₜ[B,(factor A B i).toRingHom] x) =
      (show N from mult A B n p • x) := by
  have h : p • generator.{u,v,w} (A := A) i x = p ⊗ₜ[B,(factor A B i).toRingHom] x := by
    unfold generator
    erw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rw [← h, map_smul, collapse_gen]
  rfl

-- Multiplying all factors is unchanged by inserting units.
private theorem mult_map (f : Fin 2 → Fin 3) (p : Power A B 2) :
    mult A B 3 (AmitsurAlgebras.map f p) = diagonal A B p := by
  have h : (mult A B 3).comp (AmitsurAlgebras.map f) = mult A B 2 := by
    apply AmitsurAlgebras.hom_ext
    intro i
    rw [AlgHom.comp_assoc, AmitsurAlgebras.map_comp_factor]
    exact (AmitsurAlgebras.liftFactors_comp_factor (fun _ => AlgHom.id A B) (f i)).trans
      (AmitsurAlgebras.liftFactors_comp_factor (fun _ => AlgHom.id A B) i).symm
  exact DFunLike.congr_fun h p

private theorem collapse_insert (f : Fin 2 → Fin 3) (N : ModuleCat.{max u v w} B)
    (z : (atPosition A B (1 : Fin 2)).obj N) :
    collapse.{u,v,w} (A := A) (f 1) N (insertPosition.{u,v,w} f 1 N z) =
      (diagonalPosition.{u,v,w} A B 1).hom.app N
        ((1 : B) ⊗ₜ[Power A B 2,(diagonal A B).toRingHom] z) := by
  obtain ⟨t, rfl⟩ := (StrictModuleData.secondTensor A B N).symm.surjective z
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul b x =>
    rw [StrictModuleData.secondTensor_symm_tmul, insertPosition_tmul, collapse_tmul,
      mult_map, diagonalPosition_hom_tmul, one_mul]

private theorem collapse_along (f : Fin 2 → Fin 3) {N : ModuleCat.{max u v w} B}
    (θ : Theta.{u,v,w} A B N) (z : (atPosition A B (f 0)).obj N) :
    collapse.{u,v,w} (A := A) (f 1) N ((alongTheta f θ).hom z) =
      (diagonalTheta θ).hom (collapse.{u,v,w} (A := A) (f 0) N z) := by
  have h : (alongTheta f θ).hom ≫ collapse.{u,v,w} (A := A) (f 1) N =
      collapse.{u,v,w} (A := A) (f 0) N ≫
        (ModuleCat.restrictScalars (mult A B 3).toRingHom).map (diagonalTheta θ).hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change collapse.{u,v,w} (A := A) (f 1) N
      ((alongTheta f θ).hom (generator (f 0) x)) =
      (diagonalTheta θ).hom (collapse.{u,v,w} (A := A) (f 0) N (generator (f 0) x))
    rw [alongTheta_generator, collapse_insert, collapse_gen]
    change _ = (diagonalPosition.{u,v,w} A B 1).hom.app N
      ((ModuleCat.extendScalars (diagonal A B).toRingHom).map θ.hom
        ((diagonalPosition.{u,v,w} A B 0).inv.app N x))
    rw [diagonalPosition_inv_generator, ModuleCat.ExtendScalars.map_tmul]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z

/-- Pull the cocycle back to the small diagonal. The resulting idempotent
is an isomorphism, hence the identity. -/
theorem normalization : Normalization.{u,v,w} := by
  intro A B _ _ _ N θ h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z := generator.{u,v,w} (A := A) (N := N) (0 : Fin 3) x
  let d := diagonalTheta θ
  let c := collapse.{u,v,w} (A := A) (0 : Fin 3) N
  have hc : c z = x := collapse_gen _ N x
  have hx := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z
  apply d.toLinearEquiv.injective
  change d.hom (d.hom x) = d.hom x
  calc
    _ = d.hom (d.hom (c z)) := by rw [hc]
    _ = d.hom (collapse.{u,v,w} (A := A) (1 : Fin 3) N
          ((alongTheta (pair 2) θ).hom z)) :=
      congrArg (fun y : N => d.hom y) (collapse_along (pair 2) θ z).symm
    _ = collapse.{u,v,w} (A := A) (2 : Fin 3) N
          ((alongTheta (pair 0) θ).hom ((alongTheta (pair 2) θ).hom z)) :=
      (collapse_along (pair 0) θ _).symm
    _ = collapse.{u,v,w} (A := A) (2 : Fin 3) N ((alongTheta (pair 1) θ).hom z) :=
      congrArg (fun y => collapse.{u,v,w} (A := A) (2 : Fin 3) N y) hx
    _ = d.hom (c z) := collapse_along (pair 1) θ z
    _ = d.hom x := by rw [hc]

end
end GeoVolumeTwo.DES01
