import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EuclideanSphereUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_2

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
open JointGeometry.Spectra.Specs SmoothManifolds.ModelData
open scoped OnePoint
namespace IndexGeometry.TOP05.EuclideanSphereUnit
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec DualTestSpec
open Enriched

/-- At source dimension zero the embedding coordinate is unique. -/
private def coordinates (q : ℕ) : Total 0 q ≃ₜ V q where
  toFun := Total.vec
  invFun v := ⟨LinearMap.isometryOfInner (0 : V 0 →ₗ[ℝ] V q) (by
    intro x y; rw [Subsingleton.elim x 0]; simp), v, by
      intro x; rw [Subsingleton.elim x 0]; simp⟩
  left_inv p := by
    apply closed_coords.injective
    refine Prod.ext ?_ rfl
    funext x
    change (0 : V 0 →ₗ[ℝ] V q) x = p.emb x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  right_inv _ := rfl
  continuous_toFun := (@closed_coords 0 q).continuous.snd
  continuous_invFun := (@closed_coords 0 q).isEmbedding.continuous_iff.mpr
    (continuous_const.prodMk continuous_id)

private def compactCoordinates (q : ℕ) : OnePoint (Euclidean q) ≃ₜ homSpace.{0} 0 q :=
  ((PiLp.homeomorph 2 (fun _ : Fin q => ℝ)).symm.trans
    (coordinates q).symm).onePointCongr.trans Homeomorph.ulift.symm

private def atLevel {A B : ConvenientSpectrum.{0}} (a : A ≅ B) (q : ℕ) :
    A.obj.stage q ≃ₜ B.obj.stage q where
  toFun := a.hom.hom.level q
  invFun := a.inv.hom.level q
  left_inv x := congrArg (fun f : A ⟶ A => f.hom.level q x) a.hom_inv_id
  right_inv x := congrArg (fun f : B ⟶ B => f.hom.level q x) a.inv_hom_id
  continuous_toFun := (a.hom.hom.level q).hom.continuous
  continuous_invFun := (a.inv.hom.level q).hom.continuous

private lemma freeIso (K L : Spaces.Objects.{0}) (e : K.val ≃ₜ L.val)
    (h : e K.val.point = L.val.point) : Nonempty (S K ≅ S L) := by
  let u : BasedMap K.val L.val := ⟨⟨e,e.continuous⟩,h⟩
  let v : BasedMap L.val K.val :=
    ⟨⟨e.symm,e.symm.continuous⟩,by rw [← h]; exact e.symm_apply_apply _⟩
  obtain ⟨f,hf⟩ := (seqZero K (S L)).surjective u
  obtain ⟨g,hg⟩ := (seqZero L (S K)).surjective v
  change f.hom.level 0 = u at hf
  change g.hom.level 0 = v at hg
  refine ⟨⟨f,g,?_,?_⟩⟩
  · apply (seqZero K (S K)).injective
    change (g.hom.level 0).comp (f.hom.level 0) = BasedMap.id K.val
    rw [hf,hg]
    exact BasedMap.ext e.symm_apply_apply
  · apply (seqZero L (S L)).injective
    change (f.hom.level 0).comp (g.hom.level 0) = BasedMap.id L.val
    rw [hf,hg]
    exact BasedMap.ext e.apply_symm_apply

/-- Recording the structure maps as transports makes the shift comparison
depend only on equality of the stage families. -/
private def stages (A : ℕ → BasedSpace.{0}) (h : ∀ n, suspension (A n) = A (n+1)) :
    Spectrum.{0} := ⟨A,fun n => h n ▸ BasedMap.id (suspension (A n))⟩

private lemma stagesEq {A B : ℕ → BasedSpace.{0}} (h k) (w : A = B) :
    stages A h = stages B k := by subst B; rfl

private lemma shifted (X : BasedSpace.{0}) (q : ℕ) :
    forwardShift^[q] (suspensionSpectrum X) =
      suspensionSpectrum ((suspensionSpectrum X).stage q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',ih]
    change stages _ (fun _ => rfl) = stages _ (fun _ => rfl)
    apply stagesEq
    funext n
    induction n with
    | zero => rfl
    | succ n hn => exact congrArg suspension hn

open DualTest StableModelSpec JointGeometry.StableModels

/-- Recover the pointed q-sphere from the orthogonal unit's coordinates
and its sequential suspension-spectrum model. -/
private lemma sphereIso (U : Sp.{0}) (b : ∀ n, homSpace.{0} 0 n ≃ₜ U.val.level n)
    (hb : ∀ n, b n ⟨∞⟩ = (U.val.level n).point)
    (a : F two 0 ≅ U) (q : ℕ) (R : AtiyahSpec.Suspension (Euclidean q)) :
    Nonempty (S R.space ≅ convenientShift (q : ℤ) (S two)) := by
  let i : S two ≅ OrthogonalSpec.restriction.obj U :=
    (suspensionIso two).some ≪≫ OrthogonalSpec.restriction.mapIso a
  let K : Spaces.Objects.{0} := ⟨(S two).obj.stage q,(S two).property q⟩
  let e : R.space.val ≃ₜ K.val :=
    ((compactCoordinates q).trans (b q)).trans (atLevel i.symm q)
  have he : e R.space.val.point = K.val.point := by
    change i.inv.hom.level q (b q ⟨∞⟩) = _
    rw [hb]
    exact (i.inv.hom.level q).point_eq
  have w : convenientShift (q : ℤ) (S two) = S K := by
    apply ObjectProperty.FullSubcategory.ext
    exact shifted two.val q
  rw [w]
  exact freeIso _ _ e he

private lemma transferIso {X : Type} [TopologicalSpace X] (R : AtiyahSpec.Suspension X)
    (t : orthQ.{0} ⋙ stableComparison.inverse ≅ OrthogonalSpec.restriction ⋙ stableLocalization) :
    Nonempty ((transfer stableComparison).obj (S R.space) ≅ R.obj) := by
  let c : stableLocalization.obj (S R.space) ≅ stableComparison.inverse.obj R.obj :=
    stableLocalization.mapIso (suspensionIso R.space).some ≪≫ t.symm.app R.sp
  exact ⟨stableComparison.functor.mapIso c ≪≫ stableComparison.counitIso.app _⟩

set_option maxHeartbeats 1000000 in
theorem result : EuclideanSphereUnitSpec.result := by
  intro M T B C Jm d b hb ha hm hw hc H J K cl q R
  let t : orthQ ⋙ stableComparison.inverse ≅ OrthogonalSpec.restriction ⋙ stableLocalization :=
    Localization.fac _ invertRestriction orthQ
  let a := (sphereFree _ b hb ha).some
  have co := DualTest.Suspension.stableSuspension hw hc (DerivedSmash.boxOfDay hw hc d hm)
  let α := stableShiftEquivalence_forward.{0}.some
  have u := transferUnit stableComparison t a (S two) rfl
  obtain ⟨_,inverses⟩ := FiniteDual.shifts _ (S two) u.some _ (compareShift _ _ α) co
  let L := transfer stableComparison.{0}
  let j : R.obj ≅ L.obj (convenientShift (q : ℤ) (S two)) :=
    (transferIso R t).some.symm ≪≫ L.mapIso (sphereIso _ b hb a q R).some
  let I := L.obj (convenientShift (-(q : ℤ)) (S two))
  exact ⟨I,⟨(tensorRight I).mapIso j ≪≫ (inverses q).some⟩⟩

end IndexGeometry.TOP05.EuclideanSphereUnit
