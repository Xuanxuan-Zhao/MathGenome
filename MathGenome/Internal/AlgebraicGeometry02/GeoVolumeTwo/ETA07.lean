import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA07
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGaloisCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open GeoVolumeTwo.Etale GeoVolumeTwo.EtaFiniteCovers
universe u
namespace GeoVolumeTwo.ETA07

section
variable {C : Type*} [Category* C] (F : C ⥤ FintypeCat.{u})

private theorem evaluationEmbedding :
    Topology.IsEmbedding (fun g : Aut F => fun (Y : C) (y : F.obj Y) =>
      g.asIso.hom.app Y y) := by
  have h : Continuous (fun g : Aut F => fun (Y : C) (y : F.obj Y) =>
      g.asIso.hom.app Y y) :=
    continuous_pi fun Y => continuous_pi fun y =>
      (continuous_id.smul (continuous_const (y := y)))
  refine (h.isClosedEmbedding ?_).isEmbedding
  intro g k e
  ext Y y
  exact congrFun (congrFun e Y) y

variable [GaloisCategory C] [FiberFunctor F]

private theorem connectedIff (Y : C) :
    PreGaloisCategory.IsConnected Y ↔
      Nonempty (F.obj Y) ∧ MulAction.IsPretransitive (Aut F) (F.obj Y) := by
  constructor
  · intro h
    exact ⟨nonempty_fiber_of_isConnected F Y, FiberFunctor.isPretransitive_of_isConnected F Y⟩
  rintro ⟨hne, ht⟩
  refine ⟨(not_initial_iff_fiber_nonempty F Y).mpr hne, ?_⟩
  intro Z i _ hn
  obtain ⟨z⟩ := (not_initial_iff_fiber_nonempty F Z).mp hn
  suffices IsIso (F.map i) from isIso_of_reflects_iso i F
  refine (ConcreteCategory.isIso_iff_bijective (F.map i)).mpr
    ⟨ConcreteCategory.injective_of_mono_of_preservesPullback (F.map i), ?_⟩
  intro y
  obtain ⟨g, hg⟩ := ht.exists_smul_eq (F.map i z) y
  exact ⟨g • z, (mulAction_naturality F g i z).symm.trans hg⟩

end

theorem classification : Specs.GeoVolumeTwo.ETA07.classification.{u} := by
  intro X _ _ Ω _ _ s
  let h := EtaFiniteCovers.finite s
  let F := EtaFiniteCovers.fiber s h
  obtain ⟨p,hf⟩ := EtaGaloisCategory.geometricFiber s h
  have : GaloisCategory (Cover X) := { hasFiberFunctor := ⟨F, hf⟩ }
  refine ⟨h, inferInstance, inferInstance, inferInstance, inferInstance,
    evaluationEmbedding F, inferInstance, fun _ _ _ => rfl, ?_⟩
  intro Y
  exact (EtaGaloisCategory.connected Y).symm.trans (connectedIff F Y)

end GeoVolumeTwo.ETA07
