import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenWaldhausenComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SmallModuleModels
import Mathlib.Algebra.Category.ModuleCat.Abelian

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u u' v' v

namespace KTheoryFoundations.Specs.GilletWaldhausen

open BoundedComplexes Waldhausen.ConnectiveSpectrumSpec TopologyModelSpec
open C09Flags (Models)
open IntervalNerveSpec (horizontalPairedSubdivision)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

noncomputable section

/-- The spectrum map induced by putting an object in degree zero, with
isomorphism weak equivalences at the source and quasi-isomorphisms at the target. -/
def DegreeZeroEquivalence [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u})
    {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} [i.Additive]
    (W : Waldhausen.WaldhausenStructure E) (V : Waldhausen.WaldhausenStructure (Bounded i)) :
    Prop :=
  Models D W ∧ V.cofibrations = cofibrations D ∧ V.weakEquivalences = w ∧
    ∃ h₀ : Exact W V (single i none 0 trivial),
      spectrumWeakEquivalences
        (waldhausenSpectrumMap S (normalizedExact (C := WaldhausenCat.of W) (D := WaldhausenCat.of V)
          (single i none 0 trivial) h₀))

/-- Apply an additive functor degreewise to the full subcategory of bounded complexes. -/
def mapBounded {E E' : Type u} [Category.{u} E] [Preadditive E]
    [Category.{u} E'] [Preadditive E']
    {A B : Type u'} [Category.{v'} A] [Abelian A] [Category.{v'} B] [Abelian B]
    (i : E ⥤ A) [i.Additive] (i' : E' ⥤ B) [i'.Additive] (F : E ⥤ E') [F.Additive] :
    Bounded i ⥤ Bounded i' :=
  (objects i' none false).lift ((objects i none false).ι ⋙ F.mapHomologicalComplex (.up ℤ))
    (fun X => by
      obtain ⟨a, b, hab⟩ := X.property.1
      exact ⟨⟨a, b, fun j hj => F.map_isZero (hab j hj)⟩, by simp⟩)

/-- Degreewise application of an exact functor preserves the ambient weak equivalences. -/
def ExactFunctorPreservesWeakEquivalences : Prop :=
  ∀ {E E' : Type u} [Category.{u} E] [Category.{u} E']
    [Preadditive E] [Preadditive E'] [HasFiniteBiproducts E] [HasFiniteBiproducts E']
    {A B : Type u'} [Category.{v'} A] [Category.{v'} B] [Abelian A] [Abelian B]
    {D : ExactStructureData E} {D' : ExactStructureData E'} {i : E ⥤ A} {i' : E' ⥤ B}
    (h : Embedding D i) (h' : Embedding D' i') {F : E ⥤ E'} (hF : C01.isExactFunctorValue D D' F),
    letI := h.additive
    letI := h'.additive
    letI := hF.choose
    ∀ ⦃X Y : Bounded i⦄ (f : X ⟶ Y), w f → w ((mapBounded i i' F).map f)

/-- Naturality for exact functors of the input exact categories. -/
def NaturalDegreeZero [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u}) : Prop :=
  ∀ {E E' : Type u} [Category.{u} E] [Category.{u} E']
    [Preadditive E] [Preadditive E'] [HasFiniteBiproducts E] [HasFiniteBiproducts E']
    {A B : Type u'} [Category.{v'} A] [Category.{v'} B] [Abelian A] [Abelian B]
    {D : ExactStructureData E} {D' : ExactStructureData E'} {i : E ⥤ A} {i' : E' ⥤ B}
    (h : Embedding D i) (h' : Embedding D' i') {F : E ⥤ E'} (hF : C01.isExactFunctorValue D D' F),
    letI := h.additive
    letI := h'.additive
    letI := hF.choose
    let G := mapBounded i i' F
    ∀ (W : Waldhausen.WaldhausenStructure E) (W' : Waldhausen.WaldhausenStructure E')
      (V : Waldhausen.WaldhausenStructure (Bounded i))
      (V' : Waldhausen.WaldhausenStructure (Bounded i')),
      Models D W → Models D' W' →
      V.cofibrations = cofibrations D → V'.cofibrations = cofibrations D' →
      V.weakEquivalences = w → V'.weakEquivalences = w →
      ∃ (hS : Exact W W' F) (hT : Exact V V' G)
        (h₀ : Exact W V (single i none 0 trivial))
        (h₀' : Exact W' V' (single i' none 0 trivial)),
        let C := WaldhausenCat.of W
        let C' := WaldhausenCat.of W'
        let T := WaldhausenCat.of V
        let T' := WaldhausenCat.of V'
        stableMap S (C := C) (D := T) (single i none 0 trivial) h₀ ≫
            stableMap S (C := T) (D := T') G hT =
          stableMap S (C := C) (D := C') F hS ≫
            stableMap S (C := C') (D := T') (single i' none 0 trivial) h₀'

/-- The degree-zero equivalence of the actual connective S-spectra. The exact
category model also compares with the loop space of its Quillen classifying
space, via the paired-subdivision comparison. -/
def Statement : Prop :=
  ∃ M : RelativeSModels.{u}, letI := M
  ∃ S : WaldhausenSpectrumStructure.{u},
    (∀ (C : WaldhausenCat.{u}) (r : ℕ),
      PathConnectedSpace (spectrumSpace C (r + 1)) ∧
      ∀ d, d < r → Subsingleton (PiSucc d (spectrumBasepoint C (r + 1)))) ∧
    NaturalDegreeZero.{u,u',v'} S ∧
    ∃ (p : horizontalPairedSubdivision.{u} ⋙ bisimplicialRealization ≅
          bisimplicialRealization),
    ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
      {A : Type u'} [Category.{v'} A] [Abelian A]
      {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i),
      letI := h.additive
      ∃ (W : Waldhausen.WaldhausenStructure E)
        (V : Waldhausen.WaldhausenStructure (Bounded i)),
        DegreeZeroEquivalence (D := D) S W V ∧ Nonempty (C09.SpaceComparison D W p)

/-- The small model of finite projective right modules, embedded in all right modules. -/
abbrev projectiveEmbedding (R : Type u) [Ring R] :
    C02SmallModels.SmallFiniteProjective R ⥤ RightModuleCat.{u, max u v} R :=
  C02SmallModels.projectiveComparison.{u,v} R ⋙ inclusion R

/-- The finite projective example has the split exact structure, satisfies the
embedding hypotheses, and its bounded weak equivalences are precisely cochain
homotopy equivalences. The acyclic complexes have contracting homotopies and
the cycle conflations split. -/
def ProjectiveComplexes : Prop :=
  ∀ (R : Type u) [Ring R],
    let E := C02SmallModels.SmallFiniteProjective R
    let i := projectiveEmbedding.{u,v} R
    ∃ (bip : HasFiniteBiproducts E), letI := bip
      ∃ (D : ExactStructureData E) (h : Embedding D i), letI := h.additive
        (∀ S : ShortComplex E, D.IsConflation S ↔ Nonempty S.Splitting) ∧
        (∀ (X : BoundedAcyclic i), Nonempty (Homotopy (𝟙 X.obj) 0)) ∧
        (∀ (X Y : Bounded i) (f : X ⟶ Y), w f ↔
          HomologicalComplex.homotopyEquivalences E (ComplexShape.up ℤ) f.hom)

/-- The degree-zero spectrum equivalence for the small model of finitely
generated projective right modules with its split exact structure. -/
def ProjectiveDegreeZero : Prop :=
  ∀ (R : Type u) [Ring R],
    let E := C02SmallModels.SmallFiniteProjective R
    let i := projectiveEmbedding.{u,v} R
    ∃ (bip : HasFiniteBiproducts E), letI := bip
    ∃ (D : ExactStructureData E) (h : Embedding D i), letI := h.additive
    ∃ M : RelativeSModels.{u}, letI := M
    ∃ (S : WaldhausenSpectrumStructure.{u})
      (W : Waldhausen.WaldhausenStructure E)
      (V : Waldhausen.WaldhausenStructure (Bounded i)),
      DegreeZeroEquivalence (D := D) S W V ∧
      (∀ T : ShortComplex E, D.IsConflation T ↔ Nonempty T.Splitting)

end

end KTheoryFoundations.Specs.GilletWaldhausen
