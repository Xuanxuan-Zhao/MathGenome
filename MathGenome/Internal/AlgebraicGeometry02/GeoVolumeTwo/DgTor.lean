import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgResolution
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgTor
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.OrdinaryDGTensorComparison
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.OrdinaryStalkComparison

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Specs.GeoVolumeTwo.DgTor
universe u v
namespace GeoVolumeTwo.DgTor
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
section
variable {A : Type v} [CommRing A] (F : ModuleCat.{v} A ⥤ ModuleCat.{v} A) [F.Additive]
  (X : ChainComplex (ModuleCat.{v} A) ℕ)


private def component : ∀ i : Option ℕ, F.obj (extend.X X i) ≅ extend.X ((F.mapHomologicalComplex (.down ℕ)).obj X) i
  | some _ => Iso.refl _
  | none => F.mapZeroObject

-- Tensoring commutes with extension by zero along i ↦ -i.
private def commute : (F.mapHomologicalComplex (.up ℤ)).obj (co X) ≅ co ((F.mapHomologicalComplex (.down ℕ)).obj X) :=
  Hom.isoOfComponents (fun i => component F X (ComplexShape.embeddingDownNat.r i)) (by
    intro i j _
    symm
    change F.map (extend.d X (ComplexShape.embeddingDownNat.r i) (ComplexShape.embeddingDownNat.r j)) ≫ (component F X (ComplexShape.embeddingDownNat.r j)).hom =
      (component F X (ComplexShape.embeddingDownNat.r i)).hom ≫ extend.d ((F.mapHomologicalComplex (.down ℕ)).obj X) (ComplexShape.embeddingDownNat.r i) (ComplexShape.embeddingDownNat.r j)
    generalize ComplexShape.embeddingDownNat.r i = a
    generalize ComplexShape.embeddingDownNat.r j = b
    cases a <;> cases b <;> simp [extend.d, component, extend.X])

private lemma natural {Y : ChainComplex (ModuleCat.{v} A) ℕ} (p : X ⟶ Y) :
    (F.mapHomologicalComplex (.up ℤ)).map (extendMap p ComplexShape.embeddingDownNat) ≫ (commute F Y).hom =
      (commute F X).hom ≫ extendMap ((F.mapHomologicalComplex (.down ℕ)).map p) ComplexShape.embeddingDownNat := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map (extend.mapX p (ComplexShape.embeddingDownNat.r i)) ≫ (component F Y (ComplexShape.embeddingDownNat.r i)).hom =
    (component F X (ComplexShape.embeddingDownNat.r i)).hom ≫ extend.mapX ((F.mapHomologicalComplex (.down ℕ)).map p) (ComplexShape.embeddingDownNat.r i)
  generalize ComplexShape.embeddingDownNat.r i = a
  cases a <;> simp [extend.mapX, component, extend.X]

-- Right exactness gives degree zero via the cokernel of the first differential.
private lemma aug [PreservesFiniteColimits F] {M : ModuleCat.{v} A}
    (P : ProjectiveResolution M)
    (h : ∀ i : ℕ, IsZero ((F.leftDerived (i+1)).obj M)) :
    QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map P.π) := by
  constructor
  intro i
  cases i with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · rw [ShortComplex.exact_and_epi_g_iff_g_is_cokernel]
      exact ⟨CokernelCofork.mapIsColimit _ P.isColimitCokernelCofork F⟩
    all_goals simp
  | succ i =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [exactAt_iff_isZero_homology]
      exact (h i).of_iso (P.isoLeftDerivedObj F (i+1)).symm
    · apply ExactAt.of_isZero
      exact F.map_isZero (isZero_single_obj_X _ _ _ _ (by simp))

theorem calculation : Specs.GeoVolumeTwo.DgTor.calculation.{v} := by
  intro A B C _ _ _ _ _ P F
  let T := left A B
  constructor
  · intro i
    exact ⟨(homologyFunctor _ _ (-(i : ℤ))).mapIso (commute T P.complex) ≪≫
      extendHomologyIso _ ComplexShape.embeddingDownNat (j := i) (j' := -(i : ℤ)) rfl ≪≫
      (P.isoLeftDerivedObj T i).symm⟩
  · intro h
    refine (quasiIso_iff_of_arrow_mk_iso _ (extendMap ((T.mapHomologicalComplex (.down ℕ)).map P.π) ComplexShape.embeddingDownNat)
      (Arrow.isoMk (commute T _) (commute T _) (natural T _ P.π).symm)).2 ?_
    exact (quasiIso_extendMap_iff _ ComplexShape.embeddingDownNat).2 (aug T P h)
end

open DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.OrdinaryDGTensorComparison
open Specs.DerivedFormalization.Descent.PerfectHomBaseChange (scalarExtension)
open private represented quasiIsoIso from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open Specs.DerivedFormalization.Affine.OrdinaryStalkComparison (Comparison)
open Specs.DerivedFormalization.Affine.Tensor (restrictFunctor regular restrict)

private def input {k : Type u} [Field k] [CharZero k] {A : Type v} [CommRing A] [Algebra k A]
    (E : Comparison.{u,v,0} k A) : StrictComparison.{u,v,0} k A where
  scalar := E.scalar
  scalar_apply := E.scalar_apply
  strict := E.strict.functor
  terms := E.terms.app
  terms_natural := fun a => E.terms.hom.naturality a
  action := E.action

private def asModuleIso {A : Type v} [CommRing A] {X Y : ModuleCat.{v} A}
    (e : X ≃ₗ[A] Y) : X ≅ Y := e.toModuleIso

-- The tensor functor is scalar extension followed by restriction.
private def changeRing (A B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    left A B ≅ scalarExtension.{v,v,v} A B ⋙ ModuleCat.restrictScalars (algebraMap A B) :=
  NatIso.ofComponents (fun X => asModuleIso {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => (IsScalarTower.algebraMap_smul (M := TensorProduct A B X) B r x).symm }) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl)

private def localized {k : Type u} [Field k] [CharZero k] {A : CommDGAlgebra.{u,v} k}
    {M N : A.Module} (e : M ≅ N) : represented M ≅ represented N :=
  quasiIsoIso e.hom (by
    intro i
    exact quasiIso_of_isIso ((DerivedFormalization.RightDGModuleModel.eval i).mapIso e).hom)

private def restrictBase {k : Type u} [Field k] [CharZero k] {A B : CommDGAlgebra.{u,v} k}
    (f : A ⟶ B) (M : A.Module) :
    Tensor.over M (restrict f (regular B)) ≅ restrict f ((Tensor.baseChange f).obj M) :=
  (Tensor.restrictTensorIso (𝟙 A) f M (regular B)).symm ≪≫
    (restrictFunctor f).mapIso (eqToIso (congrArg (fun g => (Tensor.baseChange g).obj M)
      (Category.id_comp f)))

open private dgIsoOfTerms termEquiv termEquiv_d termEquiv_action transported_eq_zero
  transportedMap_scalar from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.OrdinaryDGTensorComparison
open Specs.DerivedFormalization.Affine.Tensor (act term)

section
variable {k : Type u} [Field k] [CharZero k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  (E : StrictComparison.{u,v,0} k A) (G : StrictComparison.{u,v,0} k B)
  (Y : CochainComplex (ModuleCat.{v} B) ℤ)

private abbrev res := ((ModuleCat.restrictScalars (algebraMap A B)).mapHomologicalComplex
  (.up ℤ)).obj Y

private def reindex (n : ℤ) :
    term (G.strict.obj Y) n ≃ₗ[k] term (E.strict.obj (res (A := A) Y)) n :=
  (termEquiv G Y n).symm.trans
    (((ModuleCat.restrictScalarsComp' (algebraMap k A) (algebraMap A B) (algebraMap k B)
      (IsScalarTower.algebraMap_eq k A B)).app (Y.X n)).toLinearEquiv.trans
        (termEquiv E (res (A := A) Y) n))

private lemma reindex_apply (n : ℤ) (x : Y.X n) :
    reindex E G Y n (termEquiv G Y n x) = termEquiv E (res (A := A) Y) n x := by
  unfold reindex
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

local instance degreeRing : CommRing (transported.{u,v,0} k A).DegreeZero :=
  CommDGAlgebra.instCommRingDegreeZero _

local instance degreeAlgebra : Algebra k (transported.{u,v,0} k A).DegreeZero :=
  CommDGAlgebra.instAlgebraDegreeZero _

-- Restricting a strict dg module realizes the ordinary restriction of its complex.
private def restrictionIso :
    restrict (scalarMap.{u,v,0} k A B) (G.strict.obj Y) ≅
      E.strict.obj (res (A := A) Y) := by
  refine dgIsoOfTerms (reindex E G Y) ?_ ?_
  · intro n x
    obtain ⟨x, rfl⟩ := (termEquiv G Y n).surjective x
    change _ = reindex E G Y (n+1) (((G.strict.obj Y).complex ()).d n (n+1) _)
    rw [reindex_apply, termEquiv_d, termEquiv_d, reindex_apply]
    rfl
  · intro i j n h x a
    by_cases hj : j = 0
    · subst j
      have hn : n = i := by omega
      cases hn.symm
      obtain ⟨x, rfl⟩ := (termEquiv G Y i).surjective x
      obtain ⟨r, rfl⟩ := E.scalar.surjective a
      change reindex E G Y i (act (G.strict.obj Y) i 0 i (add_zero i) _
        ((transportedMap.{u,v,0} (IsScalarTower.toAlgHom k A B)).chainMap.f 0 (E.scalar r))) = _
      rw [transportedMap_scalar E G, termEquiv_action, reindex_apply, reindex_apply,
        termEquiv_action]
      rfl
    · rw [transported_eq_zero j hj a, map_zero, map_zero, map_zero]
end

set_option maxHeartbeats 800000 in
theorem comparison : Specs.GeoVolumeTwo.DgTor.comparison.{u,v} := by
  intro k _ _ A B C _ _ _ _ _ _ _ _ _ _
  obtain ⟨E⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k A
  obtain ⟨G⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k B
  refine ⟨E, ?_⟩
  intro P f M N Z
  obtain ⟨b⟩ := OrdinaryDGTensorComparison.scalarExtension.{u,v,0}
    (input E) (input G) (Tensor.moduleTensorModel k) (Tensor.moduleTensor_formulas f _)
  let p := extendMap P.π ComplexShape.embeddingDownNat
  have hp : QuasiIso p := (quasiIso_extendMap_iff _ _).2 P.quasiIso
  let q := quasiIsoIso (E.strict.functor.map p) ((E.quasiIso p).mp hp)
  have h := DerivedTensor.kProjective_kFlat ((E.projective (co P.complex)).mp
    (by unfold Specs.DerivedFormalization.CochainModels.isKProjectiveValue co; infer_instance))
  -- Swap the strict factors so that B occurs as the extending algebra.
  exact ⟨(DerivedTensor.derivedTensor (transported.{u,v,0} k A)).mapIso
      ((Iso.refl (represented N)).prod q.symm) ≪≫
    DerivedTensor.onFlatRight N h ≪≫
    localized (Tensor.swap N _ ≪≫ restrictBase f _ ≪≫
      (restrictFunctor f).mapIso (b.iso.app (co P.complex)).symm ≪≫
      restrictionIso (input E) (input G) _ ≪≫
      E.strict.functor.mapIso ((Functor.mapHomologicalComplexCompIso
        (changeRing A B).symm (.up ℤ)).app (co P.complex)))⟩

end
end GeoVolumeTwo.DgTor
