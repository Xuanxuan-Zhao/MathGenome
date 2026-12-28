import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Kan

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Category
namespace JointFoundations.FND08

set_option backward.isDefEq.respectTransparency false

theorem chosenLeftKan : Specs.JointFoundations.FND08.chosenLeftKan := by
  intro A _ B _ C _ K F s hs
  let m {b d : B} (v : b ⟶ d) : (s b).pt ⟶ (s d).pt :=
    (hs b).desc (Cocone.mk (s d).pt
      { app := fun j => (s d).ι.app ((CostructuredArrow.map v).obj j)
        naturality := fun _ _ f => by
          simpa using (s d).w ((CostructuredArrow.map v).map f) })
  have leg {b d : B} (v : b ⟶ d) {a : A} (u : K.obj a ⟶ b) :
      (s b).ι.app (CostructuredArrow.mk u) ≫ m v =
        (s d).ι.app (CostructuredArrow.mk (u ≫ v)) :=
    (hs b).fac _ _
  let L : B ⥤ C :=
    { obj := fun b => (s b).pt
      map := m
      map_id := fun b => (hs b).hom_ext fun j => by
        rw [CostructuredArrow.eq_mk j, leg, comp_id, comp_id]
      map_comp := fun {b d e} v w => (hs b).hom_ext fun j => by
        rw [CostructuredArrow.eq_mk j, ← assoc, leg, leg, leg, assoc] }
  let η : F ⟶ K ⋙ L :=
    { app := fun a => (s (K.obj a)).ι.app (CostructuredArrow.mk (𝟙 (K.obj a)))
      naturality := fun {a a'} f => by
        dsimp [L]
        rw [leg, id_comp]
        let φ : CostructuredArrow.mk (K.map f) ⟶ CostructuredArrow.mk (𝟙 (K.obj a')) :=
          CostructuredArrow.homMk f
        exact (s (K.obj a')).w φ }
  have eq (b : B) : (LeftExtension.mk L η).coconeAt b = s b := by
    apply congrArg (Cocone.mk (s b).pt)
    ext j
    change (s (K.obj j.left)).ι.app (CostructuredArrow.mk (𝟙 (K.obj j.left))) ≫
      m j.hom = (s b).ι.app j
    rw [leg, id_comp]
    congr 1
  have h : (LeftExtension.mk L η).IsPointwiseLeftKanExtension := fun b => by
    change IsColimit ((LeftExtension.mk L η).coconeAt b)
    rw [eq]
    exact hs b
  let : L.IsLeftKanExtension η := h.isLeftKanExtension
  refine ⟨L, η, eq, fun G => (L.homEquivOfIsLeftKanExtension η G).bijective, ?_⟩
  intro G H β γ
  ext a
  simp

theorem chosenRightKan : Specs.JointFoundations.FND08.chosenRightKan := by
  intro A _ B _ C _ K F s hs
  let m {b d : B} (v : b ⟶ d) : (s b).pt ⟶ (s d).pt :=
    (hs d).lift (Cone.mk (s b).pt
      { app := fun j => (s b).π.app ((StructuredArrow.map v).obj j)
        naturality := fun _ _ f => by
          simpa using ((s b).w ((StructuredArrow.map v).map f)).symm })
  have leg {b d : B} (v : b ⟶ d) {a : A} (u : d ⟶ K.obj a) :
      m v ≫ (s d).π.app (StructuredArrow.mk u) =
        (s b).π.app (StructuredArrow.mk (v ≫ u)) :=
    (hs d).fac _ _
  let R : B ⥤ C :=
    { obj := fun b => (s b).pt
      map := m
      map_id := fun b => (hs b).hom_ext fun j => by
        rw [StructuredArrow.eq_mk j, leg, id_comp, id_comp]
      map_comp := fun {b d e} v w => (hs e).hom_ext fun j => by
        rw [StructuredArrow.eq_mk j, assoc, leg, leg, leg, assoc] }
  let θ : K ⋙ R ⟶ F :=
    { app := fun a => (s (K.obj a)).π.app (StructuredArrow.mk (𝟙 (K.obj a)))
      naturality := fun {a a'} f => by
        dsimp [R]
        rw [leg, comp_id]
        let φ : StructuredArrow.mk (𝟙 (K.obj a)) ⟶ StructuredArrow.mk (K.map f) :=
          StructuredArrow.homMk f
        exact ((s (K.obj a)).w φ).symm }
  have eq (b : B) : (RightExtension.mk R θ).coneAt b = s b := by
    apply congrArg (Cone.mk (s b).pt)
    ext j
    change m j.hom ≫ (s (K.obj j.right)).π.app (StructuredArrow.mk (𝟙 (K.obj j.right))) =
      (s b).π.app j
    rw [leg, comp_id]
    congr 1
  have h : (RightExtension.mk R θ).IsPointwiseRightKanExtension := fun b => by
    change IsLimit ((RightExtension.mk R θ).coneAt b)
    rw [eq]
    exact hs b
  let : R.IsRightKanExtension θ := h.isRightKanExtension
  refine ⟨R, θ, eq, fun G => (R.homEquivOfIsRightKanExtension θ G).bijective, ?_⟩
  intro G H β γ
  ext a
  simp

end JointFoundations.FND08
