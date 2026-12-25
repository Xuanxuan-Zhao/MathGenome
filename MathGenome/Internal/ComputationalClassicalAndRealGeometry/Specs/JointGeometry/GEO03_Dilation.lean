import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

namespace JointGeometry.DilationSpec

universe u v
-- The universes of these type aliases are used separately in their bodies.
set_option linter.checkUnivs false

def pencilLineType :=
  (P : ProjectivePlane.{u, v}) → P.Line → P.Point → Type v

def pencilLineValue : pencilLineType.{u, v} :=
  fun P H J => {l : (P.toIncidenceStructure.deleteLine H).Line // P.Incident J l.val}

def pencilPointType :=
  (P : ProjectivePlane.{u, v}) → (H : P.Line) → (J : P.Point) →
    pencilLineValue P H J → (P.toIncidenceStructure.deleteLine H).Point → Prop

def pencilPointValue : pencilPointType.{u, v} :=
  fun P _ J l X => P.Incident X.val l.val.val ∧ X.val ≠ J

def preservesDirectionsType :=
  (A : AffinePlane.{u, v}) → (f : A.Point → A.Point) → Function.Injective f → Prop

def preservesDirectionsValue : preservesDirectionsType.{u, v} :=
  fun A _ hf =>
    ∀ ⦃X Y : A.Point⦄ (h : X ≠ Y),
      A.toIncidenceStructure.Parallel (A.join h) (A.join (fun he => h (hf he)))

def dilationType := (A : AffinePlane.{u, v}) → (A.Point ≃ A.Point) → Prop

def dilationValue : dilationType.{u, v} :=
  fun A f => preservesDirectionsValue A f f.injective

def translationType := dilationType.{u, v}

def translationValue : translationType.{u, v} :=
  fun A t => dilationValue A t ∧ (t = Equiv.refl A.Point ∨ ∀ X : A.Point, X ≠ t X)

def directionalTranslationType :=
  (A : AffinePlane.{u, v}) → A.Line → (A.Point ≃ A.Point) → Prop

def directionalTranslationValue : directionalTranslationType.{u, v} :=
  fun A d t =>
    translationValue A t ∧
      ∀ (X : A.Point) (h : X ≠ t X), A.toIncidenceStructure.Parallel (A.join h) d

def idealPencil : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (J : P.Point)
    (_hJ : P.Incident J H) (l : pencilLineValue P H J)
    (m : (P.toIncidenceStructure.deleteLine H).Line),
    P.Incident J m.val ↔ (P.toIncidenceStructure.deleteLine H).Parallel m l.val

def uniquePencilLine : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (J : P.Point)
    (X : (P.toIncidenceStructure.deleteLine H).Point),
    X.val ≠ J → ∃! l : pencilLineValue P H J, pencilPointValue P H J l X

def inverseDilation : Prop :=
  ∀ (A : AffinePlane.{u, v}) (f : A.Point ≃ A.Point),
    dilationValue A f → dilationValue A f.symm

def mapLine : Prop :=
  ∀ (A : AffinePlane.{u, v}) (f : A.Point ≃ A.Point), dilationValue A f →
    ∀ l : A.Line, ∃ m : A.Line, A.toIncidenceStructure.Parallel l m ∧
      ∀ X : A.Point, A.Incident (f X) m ↔ A.Incident X l

def identityOfEveryDirection : Prop :=
  ∀ (A : AffinePlane.{u, v}) (d : A.Line),
    directionalTranslationValue A d (Equiv.refl A.Point)

end JointGeometry.DilationSpec
