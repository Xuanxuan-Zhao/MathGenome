import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.PathPullbackProjection
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeCubeLifting

noncomputable section

open CategoryTheory
open scoped unitInterval Topology
open KTheoryFoundations.TopologyModelSpec (IsWeakEquivalence kification)
open KTheoryFoundations.Topology (whiteheadCompatibility)
open KTheoryFoundations.Topology.RelativeCubeLifting (weakEquivalence_iff_hasRelativeCubeLifting)

universe u

namespace KTheoryFoundations.Homotopy.PathPullbackProjection

abbrev secondProjection := @PathPullbackProjectionSpec.secondProjection
abbrev ordinarySecondProjection := @PathPullbackProjectionSpec.ordinarySecondProjection

@[simp] theorem secondProjection_coordinates :
    PathPullbackProjectionSpec.secondProjectionCoordinates.{u} :=
  fun _ _ _ ↦ rfl

@[simp] theorem ordinarySecondProjection_coordinates :
    PathPullbackProjectionSpec.ordinarySecondProjectionCoordinates.{u} :=
  fun _ _ _ ↦ rfl

open private coarsen from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
open private continuous_kification_of_small_compact cubeBoundary_compact
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

private def coarsening (T : TopCat.{u}) : C(kification T, T) :=
  @ContinuousMap.mk _ _ (kification T).str T.str id (coarsen T)

private def liftCompactMap {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    {T : TopCat.{u}} (v : C(D, T)) : C(D, kification T) :=
  @ContinuousMap.mk _ _ _ (kification T).str v
    (continuous_kification_of_small_compact (Y := T) v)

/-- The relative cube tests for a map out of a space are invariant under
coarsening its kification, since both the cube and its boundary are compact Hausdorff. -/
private theorem weakEquivalence_comp_coarsening_iff {T E : TopCat.{u}} (r : C(T, E)) :
    IsWeakEquivalence (r.comp (coarsening T)) ↔ IsWeakEquivalence r := by
  simp only [weakEquivalence_iff_hasRelativeCubeLifting]
  constructor
  · intro h n b v hb
    let := cubeBoundary_compact n
    obtain ⟨w, hw, H⟩ := h n (liftCompactMap b) v hb
    exact ⟨(coarsening T).comp w, hw, H⟩
  · intro h n b v hb
    obtain ⟨w, hw, H⟩ := h n ((coarsening T).comp b) v hb
    exact ⟨liftCompactMap w, hw, H⟩

private def shrink (t s : I) : I := σ (σ t * σ s)

private theorem continuous_shrink : Continuous (Function.uncurry shrink) := by
  exact unitInterval.continuous_symm.comp
    ((unitInterval.continuous_symm.comp continuous_fst).mul
      (unitInterval.continuous_symm.comp continuous_snd))

/-- For the identity first leg, move the first coordinate along the path while
shortening the path toward its fixed terminal point. -/
private theorem ordinarySecondProjection_id_weakEquivalence {E Y : TopCat.{u}} (p : E ⟶ Y) :
    IsWeakEquivalence (ordinarySecondProjection (𝟙 Y) p).hom := by
  let T := PathPullbackSpec.subspace (𝟙 Y) p
  let r : C(T, E) := (ordinarySecondProjection (𝟙 Y) p).hom
  let j : C(E, T) :=
    ⟨fun e ↦ ⟨(p e, e, ContinuousMap.const I (p e)), rfl, rfl⟩,
      (p.hom.continuous.prodMk (continuous_id.prodMk
        (ContinuousMap.continuous_const'.comp p.hom.continuous))).subtype_mk _⟩
  let paths : C(T, C(I, Y)) :=
    ⟨fun q ↦ q.val.2.2, (continuous_snd.comp continuous_snd).comp continuous_subtype_val⟩
  let shortPaths : C(I × T, C(I, Y)) :=
    (⟨fun z ↦ paths z.1.2 (shrink z.1.1 z.2),
      ContinuousEval.continuous_eval.comp
        ((paths.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_shrink.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩ :
      C((I × T) × I, Y)).curry
  let H : (ContinuousMap.id T).Homotopy (j.comp r) :=
    { toFun := fun z ↦ ⟨(shortPaths z 0, r z.2, shortPaths z), rfl, by
        change z.2.val.2.2 (shrink z.1 1) = p z.2.val.2.1
        simpa [shrink] using z.2.property.2⟩
      continuous_toFun :=
        (((continuous_eval_const (0 : I)).comp shortPaths.continuous).prodMk
          ((r.continuous.comp continuous_snd).prodMk shortPaths.continuous)).subtype_mk _
      map_zero_left := by
        intro q
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext rfl (ContinuousMap.ext fun s ↦ ?_))
        · change q.val.2.2 (shrink 0 0) = q.val.1
          simpa [shrink] using q.property.1
        · change q.val.2.2 (shrink 0 s) = q.val.2.2 s
          simp [shrink]
      map_one_left := by
        intro q
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext rfl (ContinuousMap.ext fun s ↦ ?_))
        · change q.val.2.2 (shrink 1 0) = p q.val.2.1
          simpa [shrink] using q.property.2
        · change q.val.2.2 (shrink 1 s) = p q.val.2.1
          simpa [shrink] using q.property.2 }
  exact (whiteheadCompatibility r).mpr
    (P202.Topology.weakHomotopyEquivalence_of_deformation r j (fun _ ↦ rfl) H)

private theorem identity_hasRelativeCubeLifting (T : TopCat.{u}) :
    Topology.RelativeCubeLifting.HasLift (𝟙 T : T ⟶ T).hom := by
  intro n b v hb
  exact ⟨v, fun x ↦ (hb x).symm, ⟨ContinuousMap.HomotopyRel.refl v _⟩⟩

theorem secondProjection_weakEquivalence :
    PathPullbackProjectionSpec.secondProjectionWeakEquivalence.{u} := by
  intro X E Y a p ha
  let F := PathPullbackSpec.map (f := a) (g := p) (f' := 𝟙 Y) (g' := p)
    a (𝟙 E) (𝟙 Y) (by simp) (by simp)
  have hF : IsWeakEquivalence F.hom :=
    (weakEquivalence_iff_hasRelativeCubeLifting F.hom).mpr
      (Topology.PathPullback.map_hasRelativeCubeLifting a (𝟙 E) (𝟙 Y) (by simp) (by simp)
        ((weakEquivalence_iff_hasRelativeCubeLifting a.hom).mp ha)
        (identity_hasRelativeCubeLifting E) (identity_hasRelativeCubeLifting Y))
  have hr : IsWeakEquivalence (secondProjection (𝟙 Y) p).hom :=
    (weakEquivalence_comp_coarsening_iff (ordinarySecondProjection (𝟙 Y) p).hom).mpr
      (ordinarySecondProjection_id_weakEquivalence p)
  have hcomp : (secondProjection (𝟙 Y) p).hom.comp F.hom = (secondProjection a p).hom :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [← hcomp]
  apply (whiteheadCompatibility _).mpr
  exact P202.Topology.weakHomotopyEquivalence_comp _ _
    ((whiteheadCompatibility _).mp hF) ((whiteheadCompatibility _).mp hr)

theorem ordinarySecondProjection_weakEquivalence :
    PathPullbackProjectionSpec.ordinarySecondProjectionWeakEquivalence.{u} := by
  intro X E Y a p ha
  exact (weakEquivalence_comp_coarsening_iff (ordinarySecondProjection a p).hom).mp
    (secondProjection_weakEquivalence a p ha)

end KTheoryFoundations.Homotopy.PathPullbackProjection
