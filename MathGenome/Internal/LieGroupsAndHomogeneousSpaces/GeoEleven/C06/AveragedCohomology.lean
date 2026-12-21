import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.AveragedCohomology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantCohomology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RelativeComplex
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold
open MeasureTheory
open Specs.GeoEleven.AveragedCohomology Specs.GeoEleven.DeRhamAlgebra
open Specs.GeoEleven.InvariantCohomology Specs.GeoEleven.RelativeComplex

namespace GeoEleven.AveragedCohomology

noncomputable section

theorem averagedDeRham : averagedDeRhamType := by
  intro E F L G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hI hact
  let := GeoEleven.hasAmbientSmoothAtlas_isManifold hI
  let : ContMDiffSMul 𝓘(ℝ, E) I ∞ G M :=
    ⟨contMDiffOn_univ.mp (GeoEleven.ambientSmoothOn_contMDiffOn hact)⟩
  obtain ⟨C⟩ := GeoEleven.DeRhamAlgebra.exists_deRhamAlgebra (E := E) (G := G) (M := M) I
  obtain ⟨A, K, hK, hA⟩ := GeoEleven.InvariantCohomology.exists_invariantCohomology hI hact C
  exact ⟨C, A, K, hK, hA⟩

theorem averagedDeRham_boundaryless : averagedDeRham_boundarylessType := by
  intro E F L G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _
  obtain ⟨C⟩ := GeoEleven.DeRhamAlgebra.exists_deRhamAlgebra (E := E) (G := G) (M := M) I
  obtain ⟨A, K, hK, hA⟩ :=
    GeoEleven.InvariantCohomology.exists_invariantCohomology_boundaryless (E := E) C
  exact ⟨C, A, K, hK, hA⟩

open private formComplex cohomologyAlgebra makeInclusion gradedRingOf gradedAlgebraOf
  cyclesUnit cyclesWedge cyclesWedge_val cohomologyWedge cohomologyWedge_mk
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DeRhamAlgebra

section Relative

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Subgroup G} [ChartedSpace F (G ⧸ H)]
  {A : Submodule ℝ E}
  {e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (QuotientGroup.mk (1 : G) : G ⧸ H)}
  {ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))}
  (R : Correspondence H A e ρ)

private def cycleEquiv (q : ℕ) : R.forms.cycles q ≃ₗ[ℝ] R.cycles q :=
  (R.eval q).ofSubmodules _ _ (by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      change R.d q (R.eval q a) = 0
      rw [← R.chain, show R.forms.d q a = 0 from ha, map_zero]
    · intro hb
      obtain ⟨a, rfl⟩ := (R.eval q).surjective b
      refine ⟨a, ?_, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply (R.eval (q + 1)).injective
      rw [R.chain, map_zero]
      exact hb)

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem boundary_map (q : ℕ) :
    (R.forms.boundaries q).map (cycleEquiv R q).toLinearMap = R.boundaries q := by
  cases q with
  | zero =>
    exact Submodule.map_bot _
  | succ q =>
    ext b
    constructor
    · rintro ⟨a, ⟨u, rfl⟩, rfl⟩
      exact ⟨R.eval q u, Subtype.ext (R.chain q u).symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ := (R.eval q).surjective u
      refine ⟨⟨R.forms.d q v, R.forms.d_sq v⟩, ⟨v, rfl⟩, ?_⟩
      exact Subtype.ext (R.chain q v)

private def gradeEquiv (q : ℕ) : R.forms.Cohomology q ≃ₗ[ℝ] R.Cohomology q :=
  @Submodule.Quotient.equiv ℝ _ ℝ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
    ↥(R.forms.cycles q) ↥(R.cycles q)
    (R.forms.cycles q).addCommGroup (R.forms.cycles q).module
    (R.cycleAddCommGroup q) (R.cycles q).module
    (R.forms.boundaries q) (R.boundaries q) (cycleEquiv R q) (boundary_map R q)

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem gradeEquiv_classOf {q : ℕ} (a : R.forms.cycles q) :
    gradeEquiv R q (R.forms.classOf a) = R.classOf (R.evalCycle a) := rfl

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem cast_gradeEquiv {p q : ℕ} (h : p = q) (a : R.forms.Cohomology p) :
    (h ▸ gradeEquiv R p a : R.Cohomology q) = gradeEquiv R q (h ▸ a) := by
  cases h
  rfl

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

private def relativeUnit : R.Cohomology 0 :=
  gradeEquiv R 0 (R.forms.classOf (cyclesUnit 𝓘(ℝ, F) R.forms))

private def relativeProduct {p q : ℕ} : R.Cohomology p →ₗ[ℝ] R.Cohomology q →ₗ[ℝ]
    R.Cohomology (p + q) :=
  ((cohomologyWedge 𝓘(ℝ, F) R.forms).compl₁₂ (gradeEquiv R p).symm.toLinearMap
    (gradeEquiv R q).symm.toLinearMap).compr₂ (gradeEquiv R (p + q)).toLinearMap

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem relativeProduct_apply {p q : ℕ} (a : R.forms.Cohomology p)
    (b : R.forms.Cohomology q) :
    relativeProduct R (gradeEquiv R p a) (gradeEquiv R q b) =
      gradeEquiv R (p + q) (cohomologyWedge 𝓘(ℝ, F) R.forms a b) := by
  change gradeEquiv R (p + q) (cohomologyWedge 𝓘(ℝ, F) R.forms
    ((gradeEquiv R p).symm (gradeEquiv R p a))
    ((gradeEquiv R q).symm (gradeEquiv R q b))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

@[instance_reducible]
private def relativeRing : DirectSum.GRing R.Cohomology := by
  let C := R.forms
  letI := (cohomologyAlgebra 𝓘(ℝ, F) C).gradedRing
  have cast_of {p q : ℕ} (h : p = q) (a : C.Cohomology p) :
      DirectSum.of C.Cohomology q (h ▸ a) = DirectSum.of C.Cohomology p a := by
    cases h
    rfl
  refine gradedRingOf (relativeUnit R) (fun {_ _} => relativeProduct R) ?_ ?_ ?_
  · intro p x
    obtain ⟨a, rfl⟩ := (gradeEquiv R p).surjective x
    unfold relativeUnit
    rw [relativeProduct_apply, cast_gradeEquiv]
    apply congrArg (gradeEquiv R p)
    apply DirectSum.of_injective (β := C.Cohomology) p
    rw [cast_of]
    change DirectSum.of C.Cohomology (0 + p)
      (GradedMonoid.GMul.mul (A := C.Cohomology) GradedMonoid.GOne.one a) = _
    rw [← DirectSum.of_mul_of, ← DirectSum.one_def, one_mul]
  · intro p x
    obtain ⟨a, rfl⟩ := (gradeEquiv R p).surjective x
    unfold relativeUnit
    rw [relativeProduct_apply]
    apply congrArg (gradeEquiv R p)
    apply DirectSum.of_injective (β := C.Cohomology) p
    change DirectSum.of C.Cohomology (p + 0)
      (GradedMonoid.GMul.mul (A := C.Cohomology) a GradedMonoid.GOne.one) = _
    rw [← DirectSum.of_mul_of, ← DirectSum.one_def, mul_one]
  · intro p q r x y z
    obtain ⟨a, rfl⟩ := (gradeEquiv R p).surjective x
    obtain ⟨b, rfl⟩ := (gradeEquiv R q).surjective y
    obtain ⟨c, rfl⟩ := (gradeEquiv R r).surjective z
    simp only [relativeProduct_apply, cast_gradeEquiv]
    apply congrArg (gradeEquiv R (p + (q + r)))
    apply DirectSum.of_injective (β := C.Cohomology) (p + (q + r))
    rw [cast_of]
    change DirectSum.of C.Cohomology ((p + q) + r)
      (GradedMonoid.GMul.mul (A := C.Cohomology) (GradedMonoid.GMul.mul a b) c) =
      DirectSum.of C.Cohomology (p + (q + r))
        (GradedMonoid.GMul.mul (A := C.Cohomology) a (GradedMonoid.GMul.mul b c))
    simp only [← DirectSum.of_mul_of, mul_assoc]

private def relativeAlgebra : R.RelativeCohomologyAlgebra where
  gradedRing := relativeRing R
  gradedAlgebra := by
    letI := relativeRing R
    exact gradedAlgebraOf (fun {_ _} => relativeProduct R) (fun _ _ => rfl)
  one_eq := by
    refine ⟨R.evalCycle (cyclesUnit 𝓘(ℝ, F) R.forms), R.map_one, ?_⟩
    exact gradeEquiv_classOf R _
  mul_eq := by
    intro p q x y
    obtain ⟨a, rfl⟩ := (cycleEquiv R p).surjective x
    obtain ⟨b, rfl⟩ := (cycleEquiv R q).surjective y
    refine ⟨R.evalCycle (cyclesWedge 𝓘(ℝ, F) R.forms a b), ?_, ?_⟩
    · change R.eval (p + q) (cyclesWedge 𝓘(ℝ, F) R.forms a b).val = _
      have h : (cyclesWedge 𝓘(ℝ, F) R.forms a b).val =
          @GradedMonoid.GMul.mul ℕ (fun q => R.forms.forms q) _
            R.forms.gradedRing.toGSemiring.toGNonUnitalNonAssocSemiring.toGMul p q a.val b.val := by
        apply Subtype.ext
        exact (cyclesWedge_val 𝓘(ℝ, F) R.forms a b).trans (R.forms.mul_eq a.val b.val).symm
      rw [h]
      exact R.map_mul a.val b.val
    · change relativeProduct R (R.classOf (R.evalCycle a)) (R.classOf (R.evalCycle b)) =
        R.classOf (R.evalCycle (cyclesWedge 𝓘(ℝ, F) R.forms a b))
      rw [← gradeEquiv_classOf, ← gradeEquiv_classOf, relativeProduct_apply,
        cohomologyWedge_mk, gradeEquiv_classOf]

omit [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem relativeEvaluation :
    letI := (cohomologyAlgebra 𝓘(ℝ, F) R.forms).gradedRing
    letI := (cohomologyAlgebra 𝓘(ℝ, F) R.forms).gradedAlgebra
    letI := (relativeAlgebra R).gradedRing
    letI := (relativeAlgebra R).gradedAlgebra
    ∃ f : DirectSum ℕ R.forms.Cohomology ≃ₐ[ℝ] DirectSum ℕ R.Cohomology,
      ∀ q a, f (DirectSum.of R.forms.Cohomology q a) =
        DirectSum.of R.Cohomology q (gradeEquiv R q a) := by
  let := (cohomologyAlgebra 𝓘(ℝ, F) R.forms).gradedRing
  let := (cohomologyAlgebra 𝓘(ℝ, F) R.forms).gradedAlgebra
  let := (relativeAlgebra R).gradedRing
  let := (relativeAlgebra R).gradedAlgebra
  let C := R.forms
  let g (q : ℕ) := (DirectSum.lof ℝ ℕ R.Cohomology q).comp (gradeEquiv R q).toLinearMap
  have hone : g 0 (GradedMonoid.GOne.one (A := C.Cohomology)) = 1 := rfl
  have hmul {p q} (a : C.Cohomology p) (b : C.Cohomology q) :
      g (p + q) (GradedMonoid.GMul.mul (A := C.Cohomology) a b) = g p a * g q b := by
    change DirectSum.of R.Cohomology (p + q) (gradeEquiv R (p + q) (cohomologyWedge 𝓘(ℝ, F) C a b)) =
      DirectSum.of R.Cohomology p (gradeEquiv R p a) * DirectSum.of R.Cohomology q (gradeEquiv R q b)
    rw [DirectSum.of_mul_of]
    exact congrArg (DirectSum.of R.Cohomology (p + q)) (relativeProduct_apply R a b).symm
  let f := DirectSum.toAlgebra ℝ C.Cohomology g hone @hmul
  have hf q (a : C.Cohomology q) : f (DirectSum.of C.Cohomology q a) =
      DirectSum.of R.Cohomology q (gradeEquiv R q a) :=
    DirectSum.toSemiring_of (fun n => (g n).toAddMonoidHom) hone @hmul q a
  let k (q : ℕ) := (gradeEquiv R q).toLinearMap.toAddMonoidHom
  have hm : f.toAddMonoidHom = DirectSum.map k :=
    DirectSum.addHom_ext fun q a => (hf q a).trans (DirectSum.map_of k q a).symm
  have hb : Function.Bijective f := by
    change Function.Bijective f.toAddMonoidHom
    rw [hm]
    exact ⟨(DirectSum.map_injective k).2 fun q => (gradeEquiv R q).injective,
      (DirectSum.map_surjective k).2 fun q => (gradeEquiv R q).surjective⟩
  exact ⟨AlgEquiv.ofBijective f hb, hf⟩

end Relative

theorem relativeDeRham : relativeDeRhamType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, s, A, B, hA, hAB, c, m, hp, e, ρ, he, hρ, ⟨R⟩⟩ :=
    GeoEleven.RelativeComplex.exists_relativeComplex (E := E) H hH
  let := t
  let := s
  let := c
  let := m
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := GeoEleven.cosetAction_smooth H hp
  let J := 𝓘(ℝ, B)
  let D := formComplex J (∅ : Set ((G ⧸ H) → (G ⧸ H))) (fun _ h => h.elim)
  let C : Construction J (actionMaps (M := G ⧸ H) G) :=
    ⟨D, R.forms, cohomologyAlgebra J D, cohomologyAlgebra J R.forms,
      makeInclusion J R.forms D (Set.empty_subset _)⟩
  obtain ⟨avg, K, hK, hInduced⟩ :=
    GeoEleven.InvariantCohomology.exists_invariantCohomology_boundaryless (E := E) C
  obtain ⟨f, hf, _⟩ := hInduced
  obtain ⟨g, hg⟩ := relativeEvaluation R
  let := (cohomologyAlgebra J R.forms).gradedRing
  let := (cohomologyAlgebra J R.forms).gradedAlgebra
  let := (cohomologyAlgebra J D).gradedRing
  let := (cohomologyAlgebra J D).gradedAlgebra
  let := (relativeAlgebra R).gradedRing
  let := (relativeAlgebra R).gradedAlgebra
  refine ⟨t, s, A, B, hA, hAB, c, m, hp, e, ρ, he, hρ, R,
    D, C.invariantCohomology, C.fullCohomology, C.inclusion, relativeAlgebra R,
    g.symm.trans f, ?_⟩
  intro q a
  rw [AlgEquiv.trans_apply, ← gradeEquiv_classOf, ← hg, AlgEquiv.symm_apply_apply]
  change f.toAlgHom (DirectSum.of R.forms.Cohomology q (R.forms.classOf a)) = _
  rw [hf, C.inclusion.algebraMap_apply]

end

end GeoEleven.AveragedCohomology
