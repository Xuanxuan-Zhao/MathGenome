import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.Category

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

namespace KTheoryFoundations.Waldhausen

/-- A Waldhausen category structure on the given category. -/
abbrev WaldhausenCategory (C : Type u) [Category.{v} C] := WaldhausenStructure C

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An exact functor preserves zero objects, cofibrations, weak equivalences
and pushouts along cofibrations. -/
def IsExact (W : WaldhausenCategory C) (V : WaldhausenCategory D) (F : C ⥤ D) : Prop :=
  IsZero (F.obj W.zero) ∧
    (∀ ⦃A B : C⦄ (i : A ⟶ B), W.cofibrations i → V.cofibrations (F.map i)) ∧
    (∀ ⦃A B : C⦄ (f : A ⟶ B), W.weakEquivalences f → V.weakEquivalences (F.map f)) ∧
    (∀ ⦃A B X P : C⦄ ⦃i : A ⟶ B⦄ ⦃f : A ⟶ X⦄ ⦃j : B ⟶ P⦄ ⦃k : X ⟶ P⦄,
      W.cofibrations i → IsPushout i f j k →
        IsPushout (F.map i) (F.map f) (F.map j) (F.map k))

/-- A functor equipped with its Waldhausen exactness proof. -/
def ExactFunctor (W : WaldhausenCategory C) (V : WaldhausenCategory D) :=
  {F : C ⥤ D // IsExact W V F}

/-- A cofibration followed by its pushout quotient over the chosen zero object. -/
def IsCofibrationSequence (W : WaldhausenCategory C) ⦃A B Q : C⦄
    (i : A ⟶ B) (q : B ⟶ Q) : Prop :=
  W.cofibrations i ∧ IsPushout i (W.zeroIsZero.from_ A) q (W.zeroIsZero.to_ Q)

/-- The comparison from the pushout of the upper and left arrows to the
lower-right object is a cofibration. -/
def IsRelativeCofibration (W : WaldhausenCategory C)
    ⦃A B A' B' : C⦄ ⦃i : A ⟶ B⦄ ⦃a : A ⟶ A'⦄ ⦃b : B ⟶ B'⦄ ⦃i' : A' ⟶ B'⦄
    (sq : CommSq i a b i') : Prop :=
  ∃ (P : C) (j : B ⟶ P) (k : A' ⟶ P) (h : IsPushout i a j k),
    W.cofibrations (h.desc b i' sq.w)

/-- An objectwise cofibration sequence of exact functors with the relative
cofibration condition on each cofibration of the source category. -/
def IsExactNaturalCofibrationSequence (W : WaldhausenCategory C) (V : WaldhausenCategory D)
    ⦃F' F F'' : ExactFunctor W V⦄ (ι : F'.val ⟶ F.val) (π : F.val ⟶ F''.val) : Prop :=
  (∀ X, IsCofibrationSequence V (ι.app X) (π.app X)) ∧
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W.cofibrations f →
      IsRelativeCofibration V
        (⟨(ι.naturality f).symm⟩ :
          CommSq (ι.app X) (F'.val.map f) (F.val.map f) (ι.app Y))

/-- A single pushout can be used to test the relative cofibration condition. -/
theorem isRelativeCofibration_iff (W : WaldhausenCategory C)
    {A B A' B' P : C} {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : CommSq i a b i') {j : B ⟶ P} {k : A' ⟶ P} (h : IsPushout i a j k) :
    IsRelativeCofibration W sq ↔ W.cofibrations (h.desc b i' sq.w) := by
  constructor
  · rintro ⟨P', j', k', h', hc⟩
    let e := h.isoIsPushout _ _ h'
    have he : h.desc b i' sq.w = e.hom ≫ h'.desc b i' sq.w := by
      apply h.hom_ext
      · simp [e]
      · simp [e]
    rw [he]
    exact W.cofibrations.comp_mem _ _
      (W.isomorphisms_le_cofibrations _ (MorphismProperty.isomorphisms.infer_property _)) hc
  · exact fun hc => ⟨P, j, k, h, hc⟩

/-- The pushout of a cofibration along the map to zero gives a cofibration sequence. -/
theorem isCofibrationSequence_pushout (W : WaldhausenCategory C)
    {A B : C} {i : A ⟶ B} (hi : W.cofibrations i)
    [HasPushout i (W.zeroIsZero.from_ A)] :
    IsCofibrationSequence W i (pushout.inl i (W.zeroIsZero.from_ A)) := by
  refine ⟨hi, ?_⟩
  rw [W.zeroIsZero.to_eq (pushout.inr i (W.zeroIsZero.from_ A))]
  exact IsPushout.of_hasPushout _ _

/-- Every cofibration extends to a cofibration sequence. -/
theorem exists_cofibrationSequence (W : WaldhausenCategory C)
    {A B : C} {i : A ⟶ B} (hi : W.cofibrations i) :
    ∃ (Q : C) (q : B ⟶ Q), IsCofibrationSequence W i q := by
  let _ := W.hasPushout i (W.zeroIsZero.from_ A) hi
  exact ⟨_, _, isCofibrationSequence_pushout W hi⟩

end KTheoryFoundations.Waldhausen
