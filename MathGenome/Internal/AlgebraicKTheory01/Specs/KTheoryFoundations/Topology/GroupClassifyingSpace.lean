import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Covers
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.EdgePresentation
import Mathlib.CategoryTheory.SingleObj

noncomputable section

open CategoryTheory P202Specs.Topology
open scoped unitInterval

universe u v w

namespace KTheoryFoundations.GroupClassifyingSpec

open TopologyModelSpec CoverSpec

abbrev GroupCategory (G : Type u) := ULift.{u} (SingleObj G)

instance {G : Type u} [Group G] : Category.{u} (GroupCategory G) :=
  uliftCategory (SingleObj G)

def groupObject (G : Type u) : GroupCategory G := ULift.up (SingleObj.star G)

abbrev BG (G : Type u) [Group G] := classifyingSpace.obj (Cat.of (GroupCategory G))

def bgPoint (G : Type u) [Group G] : BG G := classifyingVertex (groupObject G)

/-- The action category for left multiplication through a group homomorphism. -/
@[ext]
structure Translation {G Q : Type u} [Group G] [Group Q] (_ : G →* Q) where
  value : Q

instance {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q) :
    Category (Translation ρ) where
  Hom a b := {g : G // ρ g * a.value = b.value}
  id a := ⟨1, by simp⟩
  comp f g := ⟨g.val * f.val, by rw [map_mul, mul_assoc, f.property, g.property]⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

def translationProjection {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q) :
    Translation ρ ⥤ GroupCategory G where
  obj _ := groupObject G
  map f := f.val

abbrev TranslationSpace {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q) :=
  classifyingSpace.obj (Cat.of (Translation ρ))

def translationPoint {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q) :
    TranslationSpace ρ := classifyingVertex (⟨1⟩ : Translation ρ)

def translationMap {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q) :
    C(TranslationSpace ρ, BG G) :=
  (classifyingSpace.map (translationProjection ρ).toCatHom).hom

abbrev EG (G : Type u) [Group G] := TranslationSpace (MonoidHom.id G)

abbrev QuotientModel {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :=
  TranslationSpace (QuotientGroup.mk' N)

def quotientFunctor {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    Translation (MonoidHom.id G) ⥤ Translation (QuotientGroup.mk' N) where
  obj a := ⟨QuotientGroup.mk' N a.value⟩
  map {a b} f := ⟨f.val, by
    change QuotientGroup.mk' N f.val * QuotientGroup.mk' N a.value =
      QuotientGroup.mk' N b.value
    rw [← map_mul]
    exact congrArg (QuotientGroup.mk' N) f.property⟩

def toQuotientModel {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    C(EG G, QuotientModel N) :=
  (classifyingSpace.map (quotientFunctor N).toCatHom).hom

def subgroupInclusion {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    GroupCategory N ⥤ Translation (QuotientGroup.mk' N) where
  obj _ := ⟨(1 : G ⧸ N)⟩
  map f := ⟨f.val, by simp [(QuotientGroup.eq_one_iff f.val).2 f.property]⟩
  map_id _ := rfl

/-- Deck maps are right translations by the inverse. This makes their order
ordinary composition and agrees with the first-path-first Pi1. -/
def rightTranslation {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q) (q : Q) :
    Translation ρ ⥤ Translation ρ where
  obj a := ⟨a.value * q⁻¹⟩
  map {a b} f := ⟨f.val, by
    change ρ f.val * (a.value * q⁻¹) = b.value * q⁻¹
    rw [← mul_assoc, f.property]⟩

def subgroupConjugation {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (g : G) :
    N →* N where
  toFun n := ⟨g * n.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ n.property g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

def groupFunctor {G : Type u} {H : Type u} [Group G] [Group H] (f : G →* H) :
    GroupCategory G ⥤ GroupCategory H where
  obj _ := groupObject H
  map x := f x
  map_id _ := f.map_one
  map_comp _ _ := f.map_mul _ _

/-- The equivalence for Mathlib's later-path-first group sends the positive
oriented edge directly to its label. -/
def EdgeFormula {G : Type u} [Group G] (κ : G ≃* FundamentalGroup (BG G) (bgPoint G)) : Prop :=
  ∀ g : G, ∃ p : Path (bgPoint G) (bgPoint G),
    (∀ t : I, p t = edgePathMap (nerve.edgeMk
      (x := groupObject G) (y := groupObject G) g) (ULift.up t)) ∧
    κ g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

/-- Inversion converts the same group to the first-path-first cover convention. -/
def sourcePiOne {G : Type u} [Group G]
    (κ : G ≃* FundamentalGroup (BG G) (bgPoint G)) :
    G ≃* Pi1 (BG G) (bgPoint G) where
  toFun g := MulOpposite.op (κ g⁻¹)
  invFun g := (κ.symm g.unop)⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := by simp [mul_inv_rev]

def groupFundamentalGroup : Prop :=
  ∀ (G : Type u) [Group G], ∃ κ : G ≃* FundamentalGroup (BG G) (bgPoint G), EdgeFormula κ

def groupUniversalCover : Prop :=
  ∀ (G : Type u) [Group G],
    let ρ := MonoidHom.id G
    ContractibleSpace (EG G) ∧ Covering (translationMap ρ) ∧
    ∃ e : EG G ≃ₜ UniversalCover (bgPoint G),
      e (translationPoint ρ) = universalPoint (bgPoint G) ∧
      ∀ z, universalEndpoint (bgPoint G) (e z) = translationMap ρ z

/-- The realized quotient category is the orbit-space quotient of the realized
translation category, with the quotient topology. -/
def translationQuotient : Prop :=
  ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
    Topology.IsQuotientMap (toQuotientModel N) ∧
    ∀ x y : EG G, toQuotientModel N x = toQuotientModel N y ↔
      ∃ n : N, (classifyingSpace.map
        (rightTranslation (MonoidHom.id G) n.val).toCatHom) x = y

def subgroupModel : Prop :=
  ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal],
    ∃ e : BasedHomotopyEquiv (bgPoint N) (translationPoint (QuotientGroup.mk' N)),
      e.forward.map = (classifyingSpace.map (subgroupInclusion N).toCatHom).hom

/-- The projection and distinguished lift are preserved by the comparison. -/
def quotientPullback : Prop :=
  ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (κ : G ≃* FundamentalGroup (BG G) (bgPoint G)), EdgeFormula κ →
    ∀ {Y : Type v} {E : Type w} [TopologicalSpace Y] [TopologicalSpace E]
      [SimplyConnectedSpace E] {y : Y} {e : E}
      (f : BasedMap (bgPoint G) y) (p : BasedMap e y),
      Covering p.map →
      ∀ φ : (G ⧸ N) ≃* Pi1 Y y,
        (∀ g, f.induced (sourcePiOne κ g) = φ (QuotientGroup.mk' N g)) →
        ∃ h : QuotientModel N ≃ₜ CoverPullback f.map p.map,
          h (translationPoint (QuotientGroup.mk' N)) = pullbackPoint f p ∧
          ∀ z, pullbackProjection f.map p.map (h z) = translationMap (QuotientGroup.mk' N) z

def quotientDeckConjugation : Prop :=
  ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (κ : G ≃* FundamentalGroup (BG G) (bgPoint G)), EdgeFormula κ →
      let ρ := QuotientGroup.mk' N
      ∃ (hpnt : translationMap ρ (translationPoint ρ) = bgPoint G)
        (Φ : (G ⧸ N) ≃* deck (translationMap ρ)),
        (∀ q, (⟨(Φ q).val, (Φ q).val.continuous⟩ : C(QuotientModel N, QuotientModel N)) =
          (classifyingSpace.map (rightTranslation ρ q).toCatHom).hom) ∧
        (∀ g, deckFiber (translationMap ρ) (bgPoint G) (Φ (ρ g)) ⟨_, hpnt⟩ =
          fiberAction (translationMap ρ) (bgPoint G) ⟨_, hpnt⟩ (sourcePiOne κ g)) ∧
        ∀ (g : G) (i : ℤ),
          let j := (integralHomology i).map (classifyingSpace.map (subgroupInclusion N).toCatHom)
          j ≫ (integralHomology i).map (TopCat.ofHom ⟨(Φ (ρ g)).val, (Φ (ρ g)).val.continuous⟩) =
            (integralHomology i).map
              (classifyingSpace.map (groupFunctor (subgroupConjugation N g)).toCatHom) ≫ j

/-- The deck map of the universal cover selected by transport along the
image of a loop pulls back to the corresponding right translation. -/
def pullbackDeckComparison : Prop :=
  ∀ {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (κ : G ≃* FundamentalGroup (BG G) (bgPoint G)), EdgeFormula κ →
    ∀ {Y : Type v} {E : Type w} [TopologicalSpace Y] [TopologicalSpace E]
      {y : Y} {e : E} (f : BasedMap (bgPoint G) y) (p : BasedMap e y),
      Covering p.map →
      let ρ := QuotientGroup.mk' N
      ∀ h : QuotientModel N ≃ₜ CoverPullback f.map p.map,
        h (translationPoint ρ) = pullbackPoint f p →
        (∀ z, pullbackProjection f.map p.map (h z) = translationMap ρ z) →
        ∀ (g : G) (d : deck p.map),
          deckFiber p.map y d ⟨e, p.point⟩ =
            fiberAction p.map y ⟨e, p.point⟩ (f.induced (sourcePiOne κ g)) →
          ∀ z, h ((classifyingSpace.map (rightTranslation ρ (ρ g)).toCatHom) z) =
            (pullbackDeck f.map p.map d).val (h z)

set_option linter.checkUnivs false

def BGType := type_of% (@BG)
def bgPointType := type_of% (@bgPoint)
def TranslationType := type_of% (@Translation)
def TranslationValue := @Translation
def TranslationSpaceType := type_of% (@TranslationSpace)
def translationProjectionType := type_of% (@translationProjection)
def translationPointType := type_of% (@translationPoint)
def translationMapType := type_of% (@translationMap)
def EGType := type_of% (@EG)
def QuotientModelType := type_of% (@QuotientModel)
def quotientFunctorType := type_of% (@quotientFunctor)
def toQuotientModelType := type_of% (@toQuotientModel)
def subgroupInclusionType := type_of% (@subgroupInclusion)
def rightTranslationType := type_of% (@rightTranslation)
def subgroupConjugationType := type_of% (@subgroupConjugation)
def sourcePiOneType := type_of% (@sourcePiOne)

end KTheoryFoundations.GroupClassifyingSpec
