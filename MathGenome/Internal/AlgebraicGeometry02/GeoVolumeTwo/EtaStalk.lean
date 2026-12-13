import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStalk

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
universe v u
noncomputable section
namespace GeoVolumeTwo.EtaStalk
set_option maxHeartbeats 800000

theorem fiberSet : Specs.GeoVolumeTwo.EtaStalk.fiberSet.{v,u} := by
  intro X Ω _ _ s
  exact ⟨⟨(Scheme.pointSmallEtale s).presheafToSheafCompSheafFiberIso _⟩,
    inferInstance, inferInstance⟩

theorem isoSetFamily : Specs.GeoVolumeTwo.EtaStalk.isoSetFamily.{v,u} := by
  intro X ι Ω _ _ s hs F G f
  constructor
  · intro h i
    infer_instance
  · intro h
    have hc := (Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms_type
    apply (hc.isIso_iff f).2
    rintro ⟨_, ⟨i⟩⟩
    exact h i

theorem isoSet : Specs.GeoVolumeTwo.EtaStalk.isoSet.{u} := by
  intro X F G f
  constructor
  · intro h Ω _ _ s
    infer_instance
  · intro h
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms_type
    apply (hc.isIso_iff f).2
    rintro ⟨_, ⟨i⟩⟩
    exact h _ _

theorem fiberAb : Specs.GeoVolumeTwo.EtaStalk.fiberAb.{v,u} := by
  intro X Ω _ _ s
  exact ⟨⟨(Scheme.pointSmallEtale s).presheafToSheafCompSheafFiberIso _⟩,
    inferInstance, inferInstance⟩

theorem isoAbFamily : Specs.GeoVolumeTwo.EtaStalk.isoAbFamily.{v,u} := by
  intro X ι Ω _ _ s hs F G f
  constructor
  · intro h i
    infer_instance
  · intro h
    have hc := (Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms (AddCommGrpCat.{u})
    apply (hc.isIso_iff f).2
    rintro ⟨_, ⟨i⟩⟩
    exact h i

theorem exactAbFamily : Specs.GeoVolumeTwo.EtaStalk.exactAbFamily.{v,u} := by
  intro X ι Ω _ _ s hs K
  constructor
  · intro h i
    exact h.map _
  · intro h
    have hc := (Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms (AddCommGrpCat.{u})
    apply (hc.exact_iff K).2
    rintro ⟨_, ⟨i⟩⟩
    exact h i

theorem isoAb : Specs.GeoVolumeTwo.EtaStalk.isoAb.{u} := by
  intro X F G f
  constructor
  · intro h Ω _ _ s
    infer_instance
  · intro h
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (AddCommGrpCat.{u})
    apply (hc.isIso_iff f).2
    rintro ⟨_, ⟨i⟩⟩
    exact h _ _

theorem exactAb : Specs.GeoVolumeTwo.EtaStalk.exactAb.{u} := by
  intro X K
  constructor
  · intro h Ω _ _ s
    exact h.map _
  · intro h
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (AddCommGrpCat.{u})
    apply (hc.exact_iff K).2
    rintro ⟨_, ⟨i⟩⟩
    exact h _ _

theorem freeAbFiber : Specs.GeoVolumeTwo.EtaStalk.freeAbFiber.{u} := by
  intro X Ω _ _ s U
  let Φ := Scheme.pointSmallEtale s
  let e : Φ.presheafFiber.obj (yoneda.obj U) ≅ Φ.fiber.obj U :=
    Φ.presheafFiber.mapIso (shrinkYonedaIsoYoneda.app U).symm ≪≫
      Φ.shrinkYonedaCompPresheafFiberIso.app U
  exact ⟨(Φ.presheafToSheafCompSheafFiberIso (AddCommGrpCat.{u})).app
    (yoneda.obj U ⋙ AddCommGrpCat.free) ≪≫
    (Φ.presheafFiberCompIso (AddCommGrpCat.free)).app (yoneda.obj U) ≪≫
    (AddCommGrpCat.free).mapIso e⟩

theorem fiberMod : Specs.GeoVolumeTwo.EtaStalk.fiberMod.{v,u} := by
  intro X R _ Ω _ _ s
  exact ⟨⟨(Scheme.pointSmallEtale s).presheafToSheafCompSheafFiberIso _⟩,
    inferInstance, inferInstance⟩

theorem isoModFamily : Specs.GeoVolumeTwo.EtaStalk.isoModFamily.{v,u} := by
  intro X R _ ι Ω _ _ s hs F G f
  constructor
  · intro h i
    infer_instance
  · intro h
    have hc := (Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms (ModuleCat.{u} R)
    apply (hc.isIso_iff f).2
    rintro ⟨_, ⟨i⟩⟩
    exact h i

theorem exactModFamily : Specs.GeoVolumeTwo.EtaStalk.exactModFamily.{v,u} := by
  intro X R _ ι Ω _ _ s hs K
  constructor
  · intro h i
    exact h.map _
  · intro h
    have hc := (Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms (ModuleCat.{u} R)
    apply (hc.exact_iff K).2
    rintro ⟨_, ⟨i⟩⟩
    exact h i

theorem isoMod : Specs.GeoVolumeTwo.EtaStalk.isoMod.{u} := by
  intro X R _ F G f
  constructor
  · intro h Ω _ _ s
    infer_instance
  · intro h
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (ModuleCat.{u} R)
    apply (hc.isIso_iff f).2
    rintro ⟨_, ⟨i⟩⟩
    exact h _ _

theorem exactMod : Specs.GeoVolumeTwo.EtaStalk.exactMod.{u} := by
  intro X R _ K
  constructor
  · intro h Ω _ _ s
    exact h.map _
  · intro h
    have hc := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (ModuleCat.{u} R)
    apply (hc.exact_iff K).2
    rintro ⟨_, ⟨i⟩⟩
    exact h _ _

theorem freeModFiber : Specs.GeoVolumeTwo.EtaStalk.freeModFiber.{u} := by
  intro X R _ Ω _ _ s U
  let Φ := Scheme.pointSmallEtale s
  have : (ModuleCat.free R).IsLeftAdjoint := (ModuleCat.adj R).isLeftAdjoint
  let e : Φ.presheafFiber.obj (yoneda.obj U) ≅ Φ.fiber.obj U :=
    Φ.presheafFiber.mapIso (shrinkYonedaIsoYoneda.app U).symm ≪≫
      Φ.shrinkYonedaCompPresheafFiberIso.app U
  exact ⟨(Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} R)).app
    (yoneda.obj U ⋙ ModuleCat.free R) ≪≫
    (Φ.presheafFiberCompIso (ModuleCat.free R)).app (yoneda.obj U) ≪≫
    (ModuleCat.free R).mapIso e⟩

end GeoVolumeTwo.EtaStalk
