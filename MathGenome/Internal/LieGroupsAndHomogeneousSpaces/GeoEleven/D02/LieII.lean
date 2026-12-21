import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LieI
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.HomUniqueness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieCoverCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SimplyConnectedSheet
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

namespace GeoEleven.LieII

open private differential_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LieI

/-- Integrate a Lie algebra map from a simply connected group by integrating its graph. -/
theorem existsUnique_integratingHom :
    Specs.GeoEleven.LieII.existsUnique_integratingHomType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ A
  let : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  let : ChartedSpace (E × F) (G × H) := prodChartedSpace E G F H
  let : LieGroup 𝓘(ℝ, E × F) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F))
  let : IsManifold 𝓘(ℝ, E × F) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) G H
  let : LieGroup 𝓘(ℝ, E × F) (minSmoothness ℝ 3) (G × H) :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨D, hD⟩ := exists_lieEquivProd (E := E) (G := G) (F := F) (H := H)
  -- Realize the graph in the ambient product Lie algebra.
  let graphMap := D.symm.toLieHom.comp (LieHom.id.prod A)
  let V := graphMap.range
  have hgraph (z : GroupLieAlgebra 𝓘(ℝ, E × F) (G × H)) :
      z ∈ V.toSubmodule ↔ (D z).2 = A (D z).1 := by
    change z ∈ graphMap.range ↔ _
    rw [LieHom.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      change (D (D.symm (v, A v))).2 = A (D (D.symm (v, A v))).1
      rw [D.apply_symm_apply]
    · intro hz
      refine ⟨(D z).1, D.injective ?_⟩
      change D (D.symm ((D z).1, A (D z).1)) = D z
      rw [D.apply_symm_apply, ← hz]
  obtain ⟨L, grp, top, hausdorff, secondCountable, connected, charts, smooth, smoothGroup,
    S, hS, _⟩ := LieI.existsConnectedImmersedSubgroup (E := E × F) (G := G × H) V
  let P := Fin (Module.finrank ℝ V) → ℝ
  let := grp
  let := top
  let := hausdorff
  let := secondCountable
  let := connected
  let : ChartedSpace P L := charts
  let : IsManifold 𝓘(ℝ, P) ∞ L := smooth
  let : LieGroup 𝓘(ℝ, P) ∞ L := smoothGroup
  let q := (MonoidHom.fst G H).comp S.inclusion
  let r := (MonoidHom.snd G H).comp S.inclusion
  have hfst : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, E) ∞ (MonoidHom.fst G H) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, F) ∞ (MonoidHom.snd G H) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hq : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ q := hfst.comp S.smooth
  have hr : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, F) ∞ r := hsnd.comp S.smooth
  let dS := groupHomDifferential (E := P) (F := E × F) S.inclusion
  let dq := groupHomDifferential (E := P) (F := E) q
  let dr := groupHomDifferential (E := P) (F := F) r
  have hrange : dS.toLinearMap.range = V.toSubmodule := hS
  have hpair (w : P) : D (dS w) = (dq w, dr w) := by
    have hq' : dq = (groupHomDifferential (E := E × F) (F := E) (MonoidHom.fst G H)).comp dS :=
      groupHomDifferential_comp S.inclusion (MonoidHom.fst G H) S.smooth hfst
    have hr' : dr = (groupHomDifferential (E := E × F) (F := F) (MonoidHom.snd G H)).comp dS :=
      groupHomDifferential_comp S.inclusion (MonoidHom.snd G H) S.smooth hsnd
    rw [hq', hr']
    exact hD (dS w)
  have hrel (w : P) : dr w = A (dq w) := by
    have hw : dS w ∈ V.toSubmodule := hrange ▸ LinearMap.mem_range_self dS.toLinearMap w
    have h := (hgraph _).mp hw
    rw [hpair w] at h
    exact h
  -- The first projection identifies the graph with the source Lie algebra.
  have hbij : Function.Bijective dq := by
    constructor
    · intro x y hxy
      have h₂ : dr x = dr y := (hrel x).trans ((congrArg A hxy).trans (hrel y).symm)
      exact differential_injective S (D.injective
        ((hpair x).trans ((Prod.ext hxy h₂).trans (hpair y).symm)))
    · intro v
      let z := D.symm (v, A v)
      have hz : z ∈ V.toSubmodule := by
        apply (hgraph z).mpr
        dsimp only [z]
        rw [D.apply_symm_apply]
      rw [← hrange] at hz
      obtain ⟨w, hw⟩ := hz
      change dS w = z at hw
      refine ⟨w, ?_⟩
      have heq := hpair w
      rw [hw] at heq
      dsimp only [z] at heq
      rw [D.apply_symm_apply] at heq
      exact (congrArg Prod.fst heq).symm
  obtain ⟨hsurj, hcover, hlocal, _, _⟩ :=
    GeoEleven.D02.lieCoverCriterion (E := P) (F := E) q hq hbij
  have hbased : GeoElevenSpecs.D02.BasedCover q (1 : L) (1 : G) :=
    ⟨hcover, hsurj, q.map_one⟩
  obtain ⟨e, _, he⟩ := GeoEleven.D02.simplyConnectedCoverDiffeomorph
    (E := P) (F := E) hbased hlocal
  -- The covering projection is a diffeomorphism and a group homomorphism.
  let iso : L ≃* G :=
    { e.toEquiv with
      map_mul' := fun x y => (he (x * y)).trans ((q.map_mul x y).trans
        (congrArg₂ (· * ·) (he x).symm (he y).symm)) }
  let s := iso.symm.toMonoidHom
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, P) ∞ s := e.symm.contMDiff
  have hqs : q.comp s = MonoidHom.id G :=
    MonoidHom.ext fun x => (he (s x)).symm.trans (iso.apply_symm_apply x)
  have hds := groupHomDifferential_comp s q hs hq
  rw [hqs, groupHomDifferential_id (E := E) (G := G)] at hds
  let f := r.comp s
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := hr.comp hs
  have hdf (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
      groupHomDifferential (E := E) (F := F) f v = A v := by
    change Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := E) (F := F) (r.comp s) v = A v
    rw [groupHomDifferential_comp s r hs hr]
    change dr (groupHomDifferential (E := E) (F := P) s v) = A v
    exact (hrel _).trans (congrArg A (congrArg (fun T : E →L[ℝ] E => T v) hds).symm)
  refine ⟨⟨f, hf⟩, hdf, ?_, ?_⟩
  · exact (isConnected_range hf.continuous).subset_connectedComponent ⟨1, f.map_one⟩
  · intro u hu
    apply Subtype.ext
    exact hom_eq_of_differential_eq u.val f u.property hf
      (ContinuousLinearMap.ext fun v => (hu v).trans (hdf v).symm)

end GeoEleven.LieII
