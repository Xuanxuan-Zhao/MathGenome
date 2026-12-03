import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.MarkedIntervals
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StandardExactStructures
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

noncomputable section

namespace KTheoryFoundations.Specs.ExtensionBase

open MarkedIntervals

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The fixed exact structure consists of the split short complexes. -/
def IsSplit (A : ExactStructureData E) : Prop :=
  ∀ S : ShortComplex E, A.IsConflation S ↔ Nonempty S.Splitting

/-- Extensions of the actual object `C`, with common additions allowed in the arrows. -/
def Extensions (A : ExactStructureData E) (C : E) := Fixed A C

variable {A : ExactStructureData E} {C : E}

abbrev Extensions.fixed (I : Extensions A C) : Fixed A C := I

/-- A common summand and a conflation isomorphism over the identity of the quotient. -/
structure Representative (I J : Extensions A C) where
  summand : E
  leg : Fixed.add summand I.fixed ⟶ J.fixed

namespace Representative

open Action.Stabilized

private abbrev withKernel (I : Extensions A C) : StabilizedFixed A C := ⟨I.fixed.kernel, I⟩

private def lift {I J : Extensions A C} (f : Representative I J) :
    Rep (Fixed.action A C) (withKernel I) (withKernel J) :=
  ⟨f.summand, Fixed.Hom.left f.leg, f.leg⟩

/-- The relation only changes the chosen added summand. -/
def Related {I J : Extensions A C} (f g : Representative I J) : Prop :=
  ∃ e : f.summand ≅ g.summand, Fixed.addMap e (𝟙 I.fixed) ≫ g.leg = f.leg

private theorem related_iff {I J : Extensions A C} (f g : Representative I J) :
    f.Related g ↔ Action.Stabilized.Related f.lift g.lift := by
  constructor
  · rintro ⟨e, h⟩
    refine ⟨e, ?_, h⟩
    have hl := congrArg (fun k => (Fixed.Hom.left k).hom) h
    change biprod.map e.hom (𝟙 I.fixed.kernel) ≫ (Fixed.Hom.left g.leg).hom =
      (Fixed.Hom.left f.leg).hom
    exact hl
  · rintro ⟨e, _, h⟩
    exact ⟨e, h⟩

instance {I J : Extensions A C} : Setoid (Representative I J) where
  r := Related
  iseqv := by
    constructor
    · intro f
      exact (related_iff f f).mpr (Setoid.refl f.lift)
    · intro f g h
      apply (related_iff g f).mpr
      exact Setoid.symm (a := f.lift) (b := g.lift) ((related_iff f g).mp h)
    · intro f g h hf hg
      apply (related_iff f h).mpr
      exact Setoid.trans (a := f.lift) (b := g.lift) (c := h.lift)
        ((related_iff f g).mp hf) ((related_iff g h).mp hg)

def id (I : Extensions A C) : Representative I I :=
  ⟨0, ((Fixed.action A C).unit I.fixed).hom⟩

def comp {I J K : Extensions A C} (f : Representative I J) (g : Representative J K) :
    Representative I K :=
  let a := Fixed.action A C
  ⟨g.summand ⊞ f.summand,
    (a.assoc g.summand f.summand I.fixed).hom ≫ a.map (Iso.refl g.summand) f.leg ≫ g.leg⟩

private theorem lift_id (I : Extensions A C) :
    (id I).lift = idRep (withKernel I) := by
  rfl

private theorem lift_comp {I J K : Extensions A C} (f : Representative I J)
    (g : Representative J K) : (f.comp g).lift = compRep f.lift g.lift := by
  rfl

instance : Category (Extensions A C) where
  Hom I J := Quotient (inferInstance : Setoid (Representative I J))
  id I := ⟦id I⟧
  comp := Quotient.map₂ comp fun f f' hf g g' hg => by
    apply (related_iff _ _).mpr
    rw [lift_comp, lift_comp]
    exact comp_related ((related_iff f f').mp hf) ((related_iff g g').mp hg)
  id_comp f := Quotient.inductionOn f fun r => Quotient.sound <| (related_iff _ _).mpr <| by
    rw [lift_comp, lift_id]
    exact id_comp_related r.lift
  comp_id f := Quotient.inductionOn f fun r => Quotient.sound <| (related_iff _ _).mpr <| by
    rw [lift_comp, lift_id]
    exact comp_id_related r.lift
  assoc f g h := Quotient.inductionOn₃ f g h fun r s t =>
    Quotient.sound <| (related_iff _ _).mpr <| by
      simp only [lift_comp]
      exact assoc_related r.lift s.lift t.lift

abbrev arrow {I J : Extensions A C} (f : Representative I J) : I ⟶ J := ⟦f⟧

theorem arrow_eq_iff {I J : Extensions A C} (f g : Representative I J) :
    f.arrow = g.arrow ↔ f.Related g := Quotient.eq

@[simp] theorem arrow_id (I : Extensions A C) : (id I).arrow = 𝟙 I := rfl

@[simp] theorem arrow_comp {I J K : Extensions A C} (f : Representative I J)
    (g : Representative J K) : f.arrow ≫ g.arrow = (f.comp g).arrow := rfl

end Representative

/-- Forgetting the denominator preserves the extension arrow and its common summand. -/
def forgetDenominator (A : ExactStructureData E) (C : E) :
    StabilizedFixed A C ⥤ Extensions A C where
  obj I := I.interval
  map := Quotient.map (fun f => ⟨f.summand, f.leg⟩) (by
    rintro _ _ ⟨e, _, h⟩
    exact ⟨e, h⟩)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

/-- The unit extension has zero kernel and identity projection. -/
def unit (h : IsSplit A) (C : E) : Extensions A C := by
  let S : ShortComplex E := ShortComplex.mk (0 : (0 : E) ⟶ C) (𝟙 C) (by simp)
  refine ⟨0, C, 0, 𝟙 C, S.zero, (h S).mpr ⟨?_⟩⟩
  exact ShortComplex.Splitting.ofIsZeroOfIsIso S (by exact isZero_zero E) (by dsimp [S]; infer_instance)

abbrev classifyingSpace (A : ExactStructureData E) (C : E) :=
  TopologyModelSpec.classifyingSpace.obj (Cat.of (Extensions A C))

/-- The product of extensions and its diagonal, with their representative formulas.
The kernel comparison identifies the direct sum of the kernels with the new kernel. -/
structure PullbackProduct (A : ExactStructureData E) (C : E) where
  functor : Extensions A C × Extensions A C ⥤ Extensions A C
  first : ∀ I J, (functor.obj (I, J)).fixed.middle ⟶ I.fixed.middle
  second : ∀ I J, (functor.obj (I, J)).fixed.middle ⟶ J.fixed.middle
  isPullback : ∀ I J, IsPullback (first I J) (second I J) I.fixed.projection J.fixed.projection
  over : ∀ I J, first I J ≫ I.fixed.projection = (functor.obj (I, J)).fixed.projection
  kernelIso : ∀ I J, I.fixed.kernel ⊞ J.fixed.kernel ≅ (functor.obj (I, J)).fixed.kernel
  kernel_first : ∀ I J,
    (kernelIso I J).hom ≫ (functor.obj (I, J)).fixed.inclusion ≫ first I J =
      biprod.fst ≫ I.fixed.inclusion
  kernel_second : ∀ I J,
    (kernelIso I J).hom ≫ (functor.obj (I, J)).fixed.inclusion ≫ second I J =
      biprod.snd ≫ J.fixed.inclusion
  mapLeg : ∀ {I J I' J' : Extensions A C}
    (f : Representative I I') (g : Representative J J'),
    Fixed.add (f.summand ⊞ g.summand) (functor.obj (I, J)).fixed ⟶ (functor.obj (I', J')).fixed
  map_first : ∀ {I J I' J' : Extensions A C}
    (f : Representative I I') (g : Representative J J'),
    (Fixed.Hom.right (mapLeg f g)).hom ≫ first I' J' =
      biprod.map biprod.fst (first I J) ≫ (Fixed.Hom.right f.leg).hom
  map_second : ∀ {I J I' J' : Extensions A C}
    (f : Representative I I') (g : Representative J J'),
    (Fixed.Hom.right (mapLeg f g)).hom ≫ second I' J' =
      biprod.map biprod.snd (second I J) ≫ (Fixed.Hom.right g.leg).hom
  map_arrow : ∀ {I J I' J' : Extensions A C}
    (f : Representative I I') (g : Representative J J'),
    functor.map (CategoryTheory.Prod.mkHom f.arrow g.arrow) =
      (Representative.mk (f.summand ⊞ g.summand) (mapLeg f g)).arrow
  diagonal : 𝟭 (Extensions A C) ⟶ (𝟭 _).prod' (𝟭 _) ⋙ functor
  diagonalLeg : ∀ I : Extensions A C,
    Fixed.add I.fixed.kernel I.fixed ⟶ (functor.obj (I, I)).fixed
  diagonal_first : ∀ I, (Fixed.Hom.right (diagonalLeg I)).hom ≫ first I I = biprod.snd
  diagonal_second : ∀ I, (Fixed.Hom.right (diagonalLeg I)).hom ≫ second I I =
    biprod.snd + biprod.fst ≫ I.fixed.inclusion
  diagonal_arrow : ∀ I, diagonal.app I = (Representative.mk I.fixed.kernel (diagonalLeg I)).arrow

/-- The realized squaring construction comes from the pullback product and
its natural diagonal in the category of stabilized extensions. -/
def HasPullbackProduct : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (_ : IsSplit A) (C : E), Nonempty (PullbackProduct A C)

def Contractible : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (h : IsSplit A) (C : E),
    (ContinuousMap.id (classifyingSpace A C)).Homotopic
      (ContinuousMap.const _ (TopologyModelSpec.classifyingVertex (unit h C)))

set_option linter.checkUnivs false

def ExtensionsType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → E → Type (max u v)

abbrev extensionsValue : ExtensionsType := @Extensions

def ForgetDenominatorType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (C : E), StabilizedFixed A C ⥤ Extensions A C

def UnitType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E}, IsSplit A → ∀ C : E, Extensions A C

end KTheoryFoundations.Specs.ExtensionBase
