import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_05

open CategoryTheory CategoryTheory.Limits
namespace JointFoundations.FND08

universe v w u z

theorem initialSingleton : Specs.JointFoundations.FND08.initialSingleton.{v,u} := by
  intro C _ X
  constructor
  · rintro ⟨h⟩ Y
    exact ⟨h.to Y, trivial, fun f _ => h.hom_ext f _⟩
  · intro h
    exact ⟨IsInitial.ofUniqueHom (fun Y => (h Y).exists.choose)
      (fun Y f => (h Y).unique trivial trivial)⟩

theorem initialUniqueIso : Specs.JointFoundations.FND08.initialUniqueIso.{v,u} := by
  intro C _ X Y hX hY
  exact ⟨hX.uniqueUpToIso hY, trivial, fun e _ => Iso.ext (hX.hom_ext _ _)⟩

theorem initialUniversalIff : Specs.JointFoundations.FND08.initialUniversalIff.{v,w,u,z} := by
  intro A _ B _ U b X
  constructor
  · intro h
    have k (Y : StructuredArrow b U) := h Y.right Y.hom
    refine ⟨IsInitial.ofUniqueHom (fun Y =>
      StructuredArrow.homMk (k Y).exists.choose (k Y).exists.choose_spec) ?_⟩
    intro Y m
    exact StructuredArrow.ext _ _ ((k Y).unique (StructuredArrow.w m)
      (k Y).exists.choose_spec)
  · rintro ⟨h⟩ a g
    let Y : StructuredArrow b U := StructuredArrow.mk g
    refine ⟨(h.to Y).right, StructuredArrow.w (h.to Y), ?_⟩
    intro f hf
    let m : X ⟶ Y := StructuredArrow.homMk f hf
    exact congrArg (fun t : X ⟶ Y => t.right) (h.hom_ext m (h.to Y))

theorem initialComparison : Specs.JointFoundations.FND08.initialComparison.{v,w,u,z} := by
  intro A _ B _ U b X Y hX hY
  let i := hX.uniqueUpToIso hY
  let P := StructuredArrow.proj b U
  refine ⟨P.mapIso i, StructuredArrow.w i.hom, ?_⟩
  intro e he
  let j : X ≅ Y := StructuredArrow.isoMk e he
  exact Iso.ext (congrArg P.map (hX.hom_ext j.hom i.hom))

theorem terminalSingleton : Specs.JointFoundations.FND08.terminalSingleton.{v,u} := by
  intro C _ X
  constructor
  · rintro ⟨h⟩ Y
    exact ⟨h.from Y, trivial, fun f _ => h.hom_ext f _⟩
  · intro h
    exact ⟨IsTerminal.ofUniqueHom (fun Y => (h Y).exists.choose)
      (fun Y f => (h Y).unique trivial trivial)⟩

theorem terminalUniqueIso : Specs.JointFoundations.FND08.terminalUniqueIso.{v,u} := by
  intro C _ X Y hX hY
  exact ⟨hX.uniqueUpToIso hY, trivial, fun e _ => Iso.ext (hY.hom_ext _ _)⟩

theorem terminalUniversalIff : Specs.JointFoundations.FND08.terminalUniversalIff.{v,w,u,z} := by
  intro A _ B _ U b X
  constructor
  · intro h
    have k (Y : CostructuredArrow U b) := h Y.left Y.hom
    refine ⟨IsTerminal.ofUniqueHom (fun Y =>
      CostructuredArrow.homMk (k Y).exists.choose (k Y).exists.choose_spec) ?_⟩
    intro Y m
    exact CostructuredArrow.ext _ _ ((k Y).unique (CostructuredArrow.w m)
      (k Y).exists.choose_spec)
  · rintro ⟨h⟩ a g
    let Y : CostructuredArrow U b := CostructuredArrow.mk g
    refine ⟨(h.from Y).left, CostructuredArrow.w (h.from Y), ?_⟩
    intro f hf
    let m : Y ⟶ X := CostructuredArrow.homMk f hf
    exact congrArg (fun t : Y ⟶ X => t.left) (h.hom_ext m (h.from Y))

theorem terminalComparison : Specs.JointFoundations.FND08.terminalComparison.{v,w,u,z} := by
  intro A _ B _ U b X Y hX hY
  let i := hX.uniqueUpToIso hY
  let P := CostructuredArrow.proj U b
  refine ⟨P.mapIso i, CostructuredArrow.w i.hom, ?_⟩
  intro e he
  let j : X ≅ Y := CostructuredArrow.isoMk e he
  exact Iso.ext (congrArg P.map (hY.hom_ext j.hom i.hom))

end JointFoundations.FND08
