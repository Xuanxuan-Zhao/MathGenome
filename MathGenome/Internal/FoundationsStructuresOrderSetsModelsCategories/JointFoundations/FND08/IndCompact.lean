import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IndCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IndElements
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D02_01

open CategoryTheory Limits Opposite
namespace JointFoundations.FND08
universe w
variable {A : Type w} [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular]

theorem cardinalIndOfRetract {P : Aᵒᵖ ⥤ Type w} {a : A}
    (s : Retract P (yoneda.obj a)) : IsCardinalInd A κ P := by
  apply (isCardinalInd_iff κ P).mpr
  constructor
  intro J _ F _
  let f (j : J) : (F.obj j).unop.obj.unop ⟶ a := s.i.app _ (F.obj j).unop.val
  let x := s.r.app (op a) (𝟙 a)
  have hx (j : J) : P.map (f j).op x = (F.obj j).unop.val := by
    unfold x
    rw [← s.r.naturality_apply]
    change s.r.app _ (f j ≫ 𝟙 a) = _
    rw [Category.comp_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.retract _) (F.obj j).unop.val
  refine ⟨{ pt := element P a x
            ι := { app := fun j => elementHom P (f j) (hx j)
                   naturality := ?_ } }⟩
  intro j k g
  apply elementHom_ext
  change (F.map g).unop.hom.unop ≫ f k = f j ≫ 𝟙 a
  rw [Category.comp_id]
  exact (s.i.naturality_apply (F.map g).unop.hom (F.obj k).unop.val).symm.trans
    (congrArg (s.i.app _) (F.map g).unop.map_val)

theorem cardinalIndYonedaPresentable (a : A) :
    CardinalPresentable ((cardinalIndYoneda A κ).obj a) κ where
  preservesColimitOfShape J _ _ := by
    have := cardinalIndClosed A κ
    have := (IsCardinalInd A κ).ι.preservesColimitsOfShape_of_isCardinalAccessible κ J
    let e : coyoneda.obj (op ((cardinalIndYoneda A κ).obj a)) ≅
        (IsCardinalInd A κ).ι ⋙ (evaluation _ _).obj (op a) :=
      NatIso.ofComponents (fun P =>
        Equiv.toIso ((IsCardinalInd A κ).fullyFaithfulι.homEquiv.trans
          (yonedaEquiv (X := a) (F := P.obj)))) (by
            intro P Q g
            ext f
            rfl)
    exact preservesColimitsOfShape_of_natIso e.symm

theorem cardinalIndGenerator (A : Type w) [SmallCategory A] (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    (ObjectProperty.ofObj (cardinalIndYoneda A κ).obj).IsCardinalFilteredGenerator κ := by
  apply ObjectProperty.IsCardinalFilteredGenerator.isoClosure_iff.mp
  constructor
  · rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
    exact cardinalIndYonedaPresentable κ
  · intro X
    obtain ⟨J, _, h, ⟨p⟩⟩ := X.property
    have hp (j : J) : IsCardinalInd A κ (p.diag.obj j) := by
      obtain ⟨a, ⟨e⟩⟩ := p.prop_diag_obj j
      exact cardinalIndOfRetract κ (Retract.ofIso e.symm)
    let D := (IsCardinalInd A κ).lift p.diag hp
    let t : D ⟶ (Functor.const J).obj X :=
      { app := fun j => ObjectProperty.homMk (p.ι.app j)
        naturality := fun i j f => (IsCardinalInd A κ).ι.map_injective (p.ι.naturality f) }
    refine ⟨J, inferInstance, h, ⟨{ diag := D, ι := t, isColimit := ?_, prop_diag_obj := ?_ }⟩⟩
    · apply isColimitOfReflects (IsCardinalInd A κ).ι
      exact p.isColimit
    · intro j
      obtain ⟨a, ⟨e⟩⟩ := p.prop_diag_obj j
      exact ⟨_, ⟨a⟩, ⟨(IsCardinalInd A κ).isoMk e.symm⟩⟩

theorem cardinalIndAccessible (A : Type w) [SmallCategory A]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    CardinalAccessibleCategory (CardinalInd A κ) κ := by
  have := cardinalIndClosed A κ
  exact (cardinalAccessible_iff_small_generator _ κ).mpr
    ⟨inferInstance, ObjectProperty.ofObj (cardinalIndYoneda A κ).obj,
      inferInstance, cardinalIndGenerator A κ⟩

theorem cardinalIndPresentable_iff (P : CardinalInd A κ) :
    CardinalPresentable P κ ↔ ∃ a : A, Nonempty (Retract P.obj (yoneda.obj a)) := by
  change isCardinalPresentable _ κ P ↔ _
  rw [(cardinalIndGenerator A κ).isPresentable_eq_retractClosure]
  constructor
  · rintro ⟨_, ⟨a⟩, ⟨s⟩⟩
    exact ⟨a, ⟨s.map (IsCardinalInd A κ).ι⟩⟩
  · rintro ⟨a, ⟨s⟩⟩
    exact ⟨_, ⟨a⟩, ⟨{ i := ObjectProperty.homMk s.i
                      r := ObjectProperty.homMk s.r
                      retract := (IsCardinalInd A κ).ι.map_injective s.retract }⟩⟩

theorem cardinalIndRepresentable [IsIdempotentComplete A]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (P : CardinalInd A κ)
    (h : CardinalPresentable P κ) : ∃ a : A, Nonempty (yoneda.obj a ≅ P.obj) := by
  obtain ⟨a, ⟨s⟩⟩ := (cardinalIndPresentable_iff κ P).mp h
  let p := yoneda.preimage (s.r ≫ s.i)
  have hp : yoneda.map p = s.r ≫ s.i := yoneda.map_preimage _
  have hid : p ≫ p = p := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hp]
    simp
  obtain ⟨b, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split a p hid
  have h₁ : yoneda.map i ≫ yoneda.map e = 𝟙 _ := by
    rw [← Functor.map_comp, hi, yoneda.map_id]
  have h₂ : yoneda.map e ≫ yoneda.map i = s.r ≫ s.i := by
    rw [← Functor.map_comp, he, hp]
  refine ⟨b, ⟨{ hom := yoneda.map i ≫ s.r
                inv := s.i ≫ yoneda.map e
                hom_inv_id := ?_
                inv_hom_id := ?_ }⟩⟩
  · rw [Category.assoc, ← Category.assoc s.r, ← h₂, ← Category.assoc,
      ← Category.assoc, h₁, Category.id_comp, h₁]
  · rw [Category.assoc, ← Category.assoc (yoneda.map e), h₂]
    simp

end JointFoundations.FND08
