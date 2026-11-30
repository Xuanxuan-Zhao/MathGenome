import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitelyPresentableMonadQuotientDescent
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitelyGeneratedMonadAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraRegularImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadQuotientApproximations

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- A finitely presentable monad algebra has a finitely generated subalgebra
of relations that suffices to present it as a quotient of a free algebra. -/
theorem exists_finitelyGenerated_kernelPair_subalgebra :
    Specs.UniversalAlgebra.exists_finitelyGenerated_kernelPair_subalgebra.{w, v, u} := by
  intro C _ _ _ T _ hT B hB
  have hgen : IsFinitelyGenerated.{w} B := by
    intro J _ _ D _
    infer_instance
  have hcover := isFinitelyGenerated_iff_exists_regularEpi_from_freeObj.{w, v, u} T hT B
  obtain ⟨P, hP, q, hq⟩ := hcover.mp hgen
  let : HasLimitsOfSize.{w, w} T.Algebra := hasLimitsOfSize_monadAlgebra.{w, v, u} T
  let R := pullback q q
  let r : R ⟶ T.free.obj P := pullback.fst q q
  let s : R ⟶ T.free.obj P := pullback.snd q q
  have kernel : IsKernelPair q r s := IsKernelPair.of_hasPullback q
  obtain ⟨J, _, _, relations, hrelations, ⟨approx⟩⟩ :=
    existsMonadQuotientApproximation.{w, v, u} T hT q r s hq kernel
  let pres := approx.presentation
  obtain ⟨i, σ, hσ⟩ := IsFinitelyPresentable.exists_hom_of_isColimit pres.isColimit (𝟙 B)
  change σ ≫ pres.ι.app i = 𝟙 B at hσ
  let : IsFinitelyPresentable.{w} (pres.diag.obj i) := approx.finitelyPresentable i
  -- The two endomorphisms at stage i agree in the colimit and hence along one transition.
  have agree : (pres.ι.app i ≫ σ) ≫ pres.ι.app i = (𝟙 _) ≫ pres.ι.app i := by
    rw [Category.assoc, hσ, Category.id_comp]
    exact Category.comp_id (show pres.diag.obj i ⟶ B from pres.ι.app i)
  obtain ⟨j, f, hf⟩ :=
    exists_eq_of_preservesColimit_coyoneda_self pres.isColimit _ _ agree
  let a := pres.diag.map f
  let : Epi a := approx.epi_map f
  have ha : a ≫ pres.ι.app j = pres.ι.app i := pres.w f
  let stageIso : pres.diag.obj j ≅ B :=
    { hom := pres.ι.app j
      inv := σ ≫ a
      hom_inv_id := by
        apply (cancel_epi a).1
        change a ≫ pres.ι.app j ≫ σ ≫ a = a ≫ 𝟙 _
        rw [← Category.assoc, ha, ← Category.assoc, hf, Category.id_comp, Category.comp_id]
      inv_hom_id := by
        change (σ ≫ a) ≫ pres.ι.app j = 𝟙 B
        rw [Category.assoc, ha, hσ] }
  let u : T.free.obj (relations.diag.obj j) ⟶ R :=
    (T.adj.homEquiv (relations.diag.obj j) R).symm (relations.ι.app j)
  have hu : (u ≫ r) ≫ q = (u ≫ s) ≫ q := by
    simp only [Category.assoc, kernel.w]
  have coeq : IsColimit (Cofork.ofπ q hu) :=
    (approx.isCoequalizer j).ofIsoColimit (Cofork.ext stageIso (approx.quotient_comp_ι j))
  let := hasFactorization_monadAlgebra.{w, v, u} T hT
  let image := MorphismProperty.factorizationData
    ((MorphismProperty.regularEpi C).inverseImage T.forget)
    ((MorphismProperty.monomorphisms C).inverseImage T.forget) u
  have hm : Mono image.p := T.forget.mono_of_mono_map image.hp
  have hg : IsFinitelyGenerated.{w} image.Z :=
    (isFinitelyGenerated_iff_exists_regularEpi_from_freeObj.{w, v, u} T hT image.Z).mpr
      ⟨relations.diag.obj j, hrelations j, image.i, image.hi⟩
  have condition : (image.p ≫ r) ≫ q = (image.p ≫ s) ≫ q := by
    simp only [Category.assoc, kernel.w]
  refine ⟨P, hP, q, hq, R, r, s, kernel, image.Z, image.p, hm, hg, condition, ⟨?_⟩⟩
  let : IsRegularEpi q.f := hq
  let : Epi q := Monad.algebra_epi_of_epi T q
  refine Cofork.IsColimit.mk' (Cofork.ofπ q condition) (fun t => ?_)
  have ht : (u ≫ r) ≫ t.π = (u ≫ s) ≫ t.π := by
    simpa only [← Category.assoc, image.fac] using
      congrArg (fun g => image.i ≫ g) t.condition
  let g := Cofork.IsColimit.desc coeq t.π ht
  have hfac : q ≫ g = t.π := Cofork.IsColimit.π_desc' coeq _ _
  exact ⟨g, hfac, fun {g'} hg' => (cancel_epi q).1 (hg'.trans hfac.symm)⟩

end UniversalAlgebra
