import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeCone
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsHomology

open CategoryTheory HomologicalComplex P202Specs.SingularChains P202Specs.CohomologyPairs
open P202Specs.UniversalCoefficientsHomology P202.UniversalCoefficientsHomology
open HomotopyCategory CategoryTheory.Pretriangulated
universe u v w
namespace JointTopology.Homotopy.HBChange
set_option backward.isDefEq.respectTransparency false

private theorem cone {B : Type u} [CommRing B]
    {K L : CochainComplex (ModuleCat.{v} B) ℤ} (g : K ⟶ L)
    (h : homotopyEquivalences _ _ g) :
    Nonempty (Homotopy (𝟙 (CochainComplex.mappingCone g)) 0) := by
  apply (isZero_quotient_obj_iff _).mp
  exact (Triangle.isZero₃_iff_isIso₁ _ (mappingCone_triangleh_distinguished g)).mpr
    ((isIso_quotient_map_iff_homotopyEquivalences g).mpr h)

variable (B : Type u) [CommRing B] (M : Type v) [AddCommGroup M] [Module B M]
  {X Y : TopCat.{w}} (f : X ⟶ Y)

private theorem projective (X : TopCat.{w}) (n : ℕ) :
    Projective ((complex B B X).X n) := by
  let := ordinary_free B X n
  infer_instance

private theorem dual {K L : ChainComplex (ModuleCat.{w} B) ℤ} (g : K ⟶ L)
    (h : homotopyEquivalences _ _ g) :
    QuasiIso ((dualComplexFunctor B M (.down ℤ)).map g.op) := by
  obtain ⟨e, rfl⟩ := h
  apply homotopyEquivalences_le_quasiIso _ _
  apply (dualFunctor B M).homotopyEquivalences_mapHomologicalComplex_map
  exact ⟨⟨_, (opFunctor _ (.down ℤ)).map e.inv.op,
    e.homotopyInvHomId.op, e.homotopyHomInvId.op⟩, rfl⟩

private theorem tensor (h : homotopyEquivalences _ _ (chainMap B B f)) :
    QuasiIso (chainMap B M f) := by
  let g := ((tensorFunctor B M).mapHomologicalComplex _).map (chainMap B B f)
  have hg : QuasiIso g := homotopyEquivalences_le_quasiIso _ _ _
    ((tensorFunctor B M).homotopyEquivalences_mapHomologicalComplex_map _ h)
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.uliftFunctor.{u} B)).mp
  refine quasiIso_of_arrow_mk_iso g _ (Arrow.isoMk (absoluteTensorIso B M X)
    (absoluteTensorIso B M Y) ?_)
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  exact (P202.SingularChains.tensorEquiv_natural B M f n z).symm

theorem comparison :
  ∀ (B : Type u) [CommRing B] {X Y : TopCat.{w}} (f : X ⟶ Y),
    (∀ n : ℤ, IsIso ((P202Specs.SingularChains.homologyFunctor B B n).map f)) →
    (let C := CochainComplex.mappingCone
       (extendMap (chainMap B B f) ComplexShape.embeddingDownNat)
     Nonempty (Homotopy (𝟙 C) 0)) ∧
    ∀ (M : Type v) [AddCommGroup M] [Module B M] (n : ℤ),
      IsIso ((ordinaryCohomologyFunctor B M n).map f.op) ∧
      IsIso ((P202Specs.SingularChains.homologyFunctor B M n).map f) := by
  intro B _ X Y f hf
  have hq : QuasiIso (chainMap B B f) := by
    apply (quasiIso_extendMap_iff _ (degreeEmbedding 0)).mp
    exact (quasiIso_iff _).mpr fun n =>
      (quasiIsoAt_iff_isIso_homologyMap _ n).mpr (hf n)
  let := projective B X
  let := projective B Y
  have he := HFreeCone.equivalence _ hq
  refine ⟨cone _ ((homotopyEquivalences_extendMap_iff _ _).mpr he), ?_⟩
  intro M _ _ n
  have hd := dual B M _ ((homotopyEquivalences_extendMap_iff _ (degreeEmbedding 0)).mpr he)
  have ht := (quasiIso_extendMap_iff _ (degreeEmbedding 0)).mpr (tensor B M f he)
  exact ⟨(quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hd n),
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp ht n)⟩

end JointTopology.Homotopy.HBChange
