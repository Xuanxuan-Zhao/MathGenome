import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.FlagAdditivity

noncomputable section

open CategoryTheory

universe u uL vL

namespace KTheoryFoundations.Waldhausen.LocalizedFlagAdditivitySpec

open RelativeCofibrationSpec
open FlagAdditivitySpec (successiveQuotients successiveQuotients_zero)
open SConstructionSpec (S normalizeZeros normalize_isExact exactComposite)
open _root_.Specs.KTheoryFoundations.Waldhausen (exactFunctor isExactNaturalCofibrationSequence)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

/-- An assignment on exact functors that strictly preserve the chosen zero. -/
structure StrictExactAssignment (L : Type uL) [Category.{vL} L] where
  obj : ∀ {C : Type u} [Category.{u} C], WaldhausenStructure C → L
  map : ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {F : C ⥤ D},
    Exact W V F → (F.obj W.zero = V.zero) → (obj W ⟶ obj V)
  map_id : ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)
    (h : Exact W W (𝟭 C)), map h rfl = 𝟙 (obj W)
  map_comp : ∀ {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {U : WaldhausenStructure E}
    {F : C ⥤ D} {G : D ⥤ E} (hF : Exact W V F) (hG : Exact V U G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj V.zero = U.zero),
    map (exactComposite hF hG) ((congrArg G.obj zF).trans zG) = map hF zF ≫ map hG zG

variable {L : Type uL} [Category.{vL} L]

def RespectsNaturalIso (A : StrictExactAssignment.{u, uL, vL} L) : Prop :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {F G : C ⥤ D}
    (hF : Exact W V F) (hG : Exact W V G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj W.zero = V.zero),
    (F ≅ G) → A.map hF zF = A.map hG zG

/-- Apply the assignment to an ordinary exact functor using its chosen-zero normalization. -/
def ordinaryMap (A : StrictExactAssignment.{u, uL, vL} L)
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {F : C ⥤ D}
    (hF : Exact W V F) : A.obj W ⟶ A.obj V :=
  A.map (exactComposite hF (normalize_isExact V)) (ite_eq_left hF.1)

/-- The upstream relative and pointwise structures, together with their split flag. -/
structure FlagModel {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ) where
  relative : WaldhausenStructure (S W n)
  family : WaldhausenStructure (Fin n → C)
  isRelative : IsRelativeStructure W n relative
  isPointwise : pointwiseFamily W n family
  split : (Fin n → C) ⥤ S W n
  splitExact : Exact family relative split
  splitData : SplitFlagData W n split
  quotientsExact : Exact relative family (successiveQuotients W n)

abbrev FlagModels :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ), FlagModel W n

def strictQuotientsMap (A : StrictExactAssignment.{u, uL, vL} L)
    {C : Type u} [Category.{u} C] {W : WaldhausenStructure C} {n : ℕ} (M : FlagModel W n) :
    A.obj M.relative ⟶ A.obj M.family :=
  A.map M.quotientsExact (successiveQuotients_zero W n _ _ M.isRelative M.isPointwise)

def pairedFunctor {C D : Type u} [Category.{u} C] [Category.{u} D] (F G : C ⥤ D) :
    C ⥤ (Fin 2 → D) :=
  Functor.pi' fun j : Fin 2 => if j = 0 then F else G

def sumFunctors {C D : Type u} [Category.{u} C] [Category.{u} D]
    {V : WaldhausenStructure D} (M : FlagModel V 2) (F G : C ⥤ D) : C ⥤ D :=
  pairedFunctor F G ⋙ M.split ⋙ middle V

def PairedFunctorExact : Prop :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {P : WaldhausenStructure (Fin 2 → D)}, pointwiseFamily V 2 P →
    ∀ {F G : C ⥤ D}, Exact W V F → Exact W V G → Exact W P (pairedFunctor F G)

def Laws (A : StrictExactAssignment.{u, uL, vL} L) (models : FlagModels.{u}) : Prop :=
  (∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)
    (h : Exact W W (𝟭 C)), ordinaryMap A h = 𝟙 (A.obj W)) ∧
  (∀ {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {U : WaldhausenStructure E}
    {F : C ⥤ D} {G : D ⥤ E} (hF : Exact W V F) (hG : Exact V U G),
    ordinaryMap A (exactComposite hF hG) = ordinaryMap A hF ≫ ordinaryMap A hG) ∧
  (∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {F G : C ⥤ D}
    (hF : Exact W V F) (hG : Exact W V G), (F ≅ G) → ordinaryMap A hF = ordinaryMap A hG) ∧
  (∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ),
    let M := models W n
    let q := ordinaryMap A M.quotientsExact
    let s := ordinaryMap A M.splitExact
    q ≫ s = 𝟙 _ ∧ s ≫ q = 𝟙 _) ∧
  (∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F₁ F₂ F₃ : exactFunctor W V} (i : F₁.val ⟶ F₂.val) (p : F₂.val ⟶ F₃.val),
    isExactNaturalCofibrationSequence W V i p →
    ∃ h : Exact W V (sumFunctors (models V 2) F₁.val F₃.val),
      ordinaryMap A F₂.property = ordinaryMap A h)

def LocalizedFlagAdditivity : Prop :=
  ∀ {L : Type uL} [Category.{vL} L]
    (A : StrictExactAssignment.{u, uL, vL} L) (models : FlagModels.{u}),
    RespectsNaturalIso A →
    (∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ),
      IsIso (strictQuotientsMap A (models W n))) →
    Laws A models

end KTheoryFoundations.Waldhausen.LocalizedFlagAdditivitySpec
