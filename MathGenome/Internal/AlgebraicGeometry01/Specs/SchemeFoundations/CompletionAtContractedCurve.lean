import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractingLinearSystem
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FormalFunctions
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.RegularLocalRing.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace

universe u

namespace Specs.SchemeFoundations.CompletionAtContractedCurve

open ContractingLinearSystem
open AssociatedAffineSheaves (structureMap)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open FormalFunctions (globalBaseMap)
open NormalSchemes (isNormal)
open RelativeProjectiveSpace (projectiveSpace)

variable {X E Y : Scheme.{u}}

/-- The part of the contraction over the spectrum of the local ring at the image point. -/
abbrev localModel (g : X ⟶ Y) (z : Y) : Scheme.{u} :=
  pullback g (Y.fromSpecStalk z)

abbrev localProjection (g : X ⟶ Y) (z : Y) :
    localModel g z ⟶ Spec (Y.presheaf.stalk z) :=
  pullback.snd _ _

/-- The ideal of the base change of the original closed curve. -/
abbrev curveIdeal (i : E ⟶ X) (g : X ⟶ Y) (z : Y) :
    (localModel g z).IdealSheafData :=
  i.ker.comap (pullback.fst g (Y.fromSpecStalk z))

abbrev thickening (J : X.IdealSheafData) (n : ℕ) : Scheme.{u} :=
  (J ^ n).subscheme

abbrev thickeningι (J : X.IdealSheafData) (n : ℕ) : thickening J n ⟶ X :=
  (J ^ n).subschemeι

def thickeningTransition (J : X.IdealSheafData) {m n : ℕ} (h : m ≤ n) :
    thickening J m ⟶ thickening J n :=
  Scheme.IdealSheafData.inclusion (fun _ ↦ Ideal.pow_le_pow_right h :
    (J ^ n) ≤ (J ^ m))

/-- The inverse limit of rings of sections on the powers of the curve ideal. -/
def restrictionLimit (J : X.IdealSheafData) : Subring (∀ n : ℕ, Γ(thickening J n, ⊤)) where
  carrier := {s | ∀ (m n : ℕ) (h : m ≤ n), (thickeningTransition J h).appTop (s n) = s m}
  zero_mem' := by intro m n h; exact map_zero (thickeningTransition J h).appTop.hom
  one_mem' := by intro m n h; exact map_one (thickeningTransition J h).appTop.hom
  add_mem' := by
    intro a b ha hb m n h
    exact (map_add (thickeningTransition J h).appTop.hom _ _).trans
      (congrArg₂ (· + ·) (ha m n h) (hb m n h))
  neg_mem' := by
    intro a ha m n h
    exact (map_neg (thickeningTransition J h).appTop.hom _).trans (congrArg Neg.neg (ha m n h))
  mul_mem' := by
    intro a b ha hb m n h
    exact (map_mul (thickeningTransition J h).appTop.hom _ _).trans
      (congrArg₂ (· * ·) (ha m n h) (hb m n h))

def restrictionEval (J : X.IdealSheafData) (n : ℕ) :
    restrictionLimit J →+* Γ(thickening J n, ⊤) where
  toFun s := s.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Restriction of a function from the local base to the indicated thickening. -/
def baseRestriction {A : CommRingCat.{u}} (f : X ⟶ Spec A)
    (J : X.IdealSheafData) (n : ℕ) : A →+* Γ(thickening J n, ⊤) :=
  (globalBaseMap (thickeningι J n ≫ f)).hom

/-- The algebra on the stalk is the pullback of constants along the structural morphism. -/
abbrev stalkAlgebra {k : Type u} [Field k] (q : Y ⟶ Spec (.of k)) (z : Y) :
    Algebra k (Y.presheaf.stalk z) :=
  ((globalBaseMap q ≫ Y.presheaf.germ ⊤ z trivial).hom).toAlgebra

/-- The local conclusions for the specified contraction and the specified original curve.
The degree-one functions are their actual restrictions to the second thickening. -/
def HasContractedCompletion {k : Type u} [Field k]
    (i : E ⟶ X) (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y) : Prop :=
  let z := y (closedPoint k)
  let A := Y.presheaf.stalk z
  let m := maximalIdeal A
  let F := localProjection g z
  let J := curveIdeal i g z
  letI := stalkAlgebra q z
  letI : Algebra k (AdicCompletion m A) :=
    ((algebraMap A (AdicCompletion m A)).comp (algebraMap k A)).toAlgebra
  IsRegularLocalRing A ∧ ringKrullDim A = 2 ∧
  (y.ker.comap g = i.ker) ∧
  ∃ (t : Fin 2 → A)
    (e : AdicCompletion m A ≃+* restrictionLimit J)
    (s : MvPowerSeries (Fin 2) k ≃ₐ[k] AdicCompletion m A),
    Ideal.span (Set.range t) = m ∧
    Scheme.IdealSheafData.ofIdealTop
      (Ideal.span (Set.range (fun j ↦ (globalBaseMap F).hom (t j)))) = J ∧
    (∀ a : A, ∀ n, restrictionEval J n (e (algebraMap A (AdicCompletion m A) a)) =
      baseRestriction F J n a) ∧
    (∀ n, RingHom.ker ((restrictionEval J n).comp e.toRingHom) =
      (m.map (algebraMap A (AdicCompletion m A))) ^ n) ∧
    (∀ j, s (MvPowerSeries.X j) = algebraMap A (AdicCompletion m A) (t j)) ∧
    (∀ n, RingHom.ker ((restrictionEval J n).comp (s.toRingEquiv.trans e).toRingHom) =
      (maximalIdeal (MvPowerSeries (Fin 2) k)) ^ n) ∧
    (∀ j, (thickeningTransition J (by decide : 1 ≤ 2)).appTop
      (baseRestriction F J 2 (t j)) = 0) ∧
    (∀ b : Γ(thickening J 2, ⊤),
      (thickeningTransition J (by decide : 1 ≤ 2)).appTop b = 0 →
      ∃! c : Fin 2 → k,
        b = ∑ j, baseRestriction F J 2 (algebraMap k A (c j)) * baseRestriction F J 2 (t j))

/-- The completion calculation applies to every contraction with the preceding properties. -/
def completionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {X E Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i],
    Nonempty (Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1) →
    HasSelfIntersection p hn i (-1) →
    ∀ (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y),
    g ≫ q = p → isNormal Y → topologicalKrullDim Y = 2 → ClassicallyProjective q →
    IsProper g → IsIso (structureMap g) → IsContractionPoint i q g y →
    HasContractedCompletion i q g y

/-- A contraction as in the preceding result, equipped with the completed local description. -/
def existsCompletedContractionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i],
    Nonempty (Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1) →
    HasSelfIntersection p hn i (-1) →
    ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y),
      g ≫ q = p ∧ IsIntegral Y ∧ isNormal Y ∧ topologicalKrullDim Y = 2 ∧
      ClassicallyProjective q ∧ IsProper g ∧ IsIso (structureMap g) ∧
      ∃ y : Spec (.of k) ⟶ Y, IsContractionPoint i q g y ∧ HasContractedCompletion i q g y

end Specs.SchemeFoundations.CompletionAtContractedCurve
