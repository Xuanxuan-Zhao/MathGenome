import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialTransitivity
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.RegularLocalRing.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SchemeFoundations.DivisorSpecs
open SchemeFoundations.LineBundleSpecs (IsLineBundle ModuleStalk StalkRing)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open scoped TensorProduct

namespace Specs.SchemeFoundations.RelativeDifferentialRamification

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The structural morphism of a smooth projective integral curve in the source. -/
structure Curve (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) : Prop where
  projective : ClassicallyProjective p
  quasiCompact : QuasiCompact p
  dimension : topologicalKrullDim X = 1

def Nonconstant {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ x x' : X, f x ≠ f x'

/-- Separability over the actual pullback of rational functions. -/
def Separable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) : Prop :=
  ∃ h : IsDominant f, letI := h
    letI := (functionFieldPullback f).toAlgebra
    Algebra.IsSeparable Y.functionField X.functionField

/-- The first map of the differential sequence, normalized by its adjoint. -/
def IsDifferential {X Y S : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ S)
    (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)) : Prop :=
  ∀ (V : Y.Opens) (b : Γ(Y, V)),
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ df).val.app
        (op V) ((relativeDifferential p).d b) =
      (relativeDifferential (f ≫ p)).d (f.c.app (op V) b)

/-- The linear map on the actual stalks of module sheaves. -/
def stalkLinear {X : Scheme.{u}} {M N : X.Modules} (a : M ⟶ N) (x : X) :
    ModuleStalk M x →ₗ[StalkRing x] ModuleStalk N x where
  __ := ((TopCat.Presheaf.stalkFunctor Ab x).map
    ((Scheme.Modules.toPresheaf X).map a)).hom
  map_smul' r m := by
    obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hy, m, rfl⟩ := M.presheaf.exists_germ_eq m
    -- Use representatives on the intersection.
    let W := U ⊓ V
    let hW : x ∈ W := ⟨hx, hy⟩
    let i : W ⟶ U := homOfLE inf_le_left
    let j : W ⟶ V := homOfLE inf_le_right
    rw [← X.presheaf.germ_res_apply i x hW r, ← M.presheaf.germ_res_apply j x hW m]
    let rW := X.presheaf.map i.op r
    let mW := M.presheaf.map j.op m
    let a' : M.presheaf ⟶ N.presheaf := (Scheme.Modules.toPresheaf X).map a
    let aₓ : ModuleStalk M x → ModuleStalk N x :=
      (TopCat.Presheaf.stalkFunctor Ab x).map a'
    have compat (z : Γ(M, W)) :
        aₓ (M.presheaf.germ W x hW z) = N.presheaf.germ W x hW (a.val.app (op W) z) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW a' z
    change aₓ (X.presheaf.germ W x hW rW • M.presheaf.germ W x hW mW) =
      X.presheaf.germ W x hW rW • aₓ (M.presheaf.germ W x hW mW)
    calc
      _ = aₓ (M.presheaf.germ W x hW (rW • mW)) := congrArg aₓ
        (PresheafOfModules.germ_smul (R := X.presheaf) M.val x W hW rW mW).symm
      _ = N.presheaf.germ W x hW (a.val.app (op W) (rW • mW)) := compat _
      _ = N.presheaf.germ W x hW (rW • (show Γ(N, W) from a.val.app (op W) mW)) := congrArg
        (fun z : Γ(N, W) ↦ N.presheaf.germ W x hW z) ((a.val.app (op W)).hom.map_smul rW mW)
      _ = _ := (PresheafOfModules.germ_smul (R := X.presheaf) N.val x W hW rW _).trans
        (congrArg (fun z : ModuleStalk N x ↦ X.presheaf.germ W x hW rW • z) (compat mW).symm)

/-- The affine coordinate (k)-algebra determined by the structural map. -/
abbrev chartAlgebra {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (U : X.Opens) :
    Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ U (by simp)).hom.toAlgebra

/-- The (k)-algebra of the stalk at a point of the curve. -/
abbrev pointAlgebra {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (x : X) :
    Algebra k (StalkRing x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x trivial).hom.toAlgebra

def curveStalks : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p],
    Curve X p → (∀ x : X, IsRegularLocalRing (StalkRing x)) ∧
      (∀ x : X, IsClosed {x} →
        ringKrullDim (StalkRing x) = 1 ∧ IsDiscreteValuationRing (StalkRing x))

def differentialLine : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p],
    Curve X p → IsLineBundle (relativeDifferentials p)

def dominant : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsFinite f], topologicalKrullDim Y = 1 → Nonconstant f → IsDominant f

section Comparisons

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Spec (.of k))

/-- An affine comparison is normalized on the generators (db) and (1\otimes da),
and identifies the actual first map with scalar extension of the differential map. -/
def AffineComparison
    (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)) (U : X.Opens) (V : Y.Opens)
    (h : U ≤ f ⁻¹ᵁ V) : Prop :=
  letI := chartAlgebra p V
  letI := chartAlgebra (f ≫ p) U
  letI := (f.appLE V U h).hom.toAlgebra
  ∃ tower : IsScalarTower k Γ(Y, V) Γ(X, U), letI := tower
    ∃ (e : Γ(X, U) ⊗[Γ(Y, V)] Ω[Γ(Y, V)⁄k] ≃ₗ[Γ(X, U)]
          PresheafOfModulesOfCommRing.obj (R := X.presheaf)
            ((Scheme.Modules.pullback f).obj (relativeDifferentials p)).val (op U))
      (e' : Ω[Γ(X, U)⁄k] ≃ₗ[Γ(X, U)]
          PresheafOfModulesOfCommRing.obj (R := X.presheaf)
            (relativeDifferentials (f ≫ p)).val (op U)),
      (∀ a : Γ(Y, V), e (1 ⊗ₜ KaehlerDifferential.D k Γ(Y, V) a) =
        ((Scheme.Modules.pullback f).obj (relativeDifferentials p)).val.map (homOfLE h).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            (relativeDifferentials p)).val.app (op V) ((relativeDifferential p).d a))) ∧
      (∀ b : Γ(X, U), e' (KaehlerDifferential.D k Γ(X, U) b) =
        (relativeDifferential (f ≫ p)).d b) ∧
      ∀ m, df.val.app (op U) (e m) =
        e' (KaehlerDifferential.mapBaseChange k Γ(Y, V) Γ(X, U) m)

/-- The stalk comparison uses the stalk algebra and sends germs of universal
differentials to their corresponding generators. In particular it applies at
the generic points and uses the induced function-field extension there. -/
def StalkComparison
    (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)) (x : X) : Prop :=
  letI := pointAlgebra p (f x)
  letI := pointAlgebra (f ≫ p) x
  letI := (f.stalkMap x).hom.toAlgebra
  ∃ tower : IsScalarTower k (StalkRing (f x)) (StalkRing x), letI := tower
    let M := (Scheme.Modules.pullback f).obj (relativeDifferentials p)
    let N := relativeDifferentials (f ≫ p)
    ∃ (e : StalkRing x ⊗[StalkRing (f x)] Ω[StalkRing (f x)⁄k] ≃ₗ[StalkRing x] ModuleStalk M x)
      (e' : Ω[StalkRing x⁄k] ≃ₗ[StalkRing x] ModuleStalk N x),
      (∀ (V : Y.Opens) (hv : f x ∈ V) (a : Γ(Y, V)),
        e (1 ⊗ₜ KaehlerDifferential.D k (StalkRing (f x)) (Y.presheaf.germ V (f x) hv a)) =
          M.presheaf.germ (f ⁻¹ᵁ V) x hv
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
              (relativeDifferentials p)).val.app (op V) ((relativeDifferential p).d a))) ∧
      (∀ (U : X.Opens) (hu : x ∈ U) (b : Γ(X, U)),
        e' (KaehlerDifferential.D k (StalkRing x) (X.presheaf.germ U x hu b)) =
          N.presheaf.germ U x hu ((relativeDifferential (f ≫ p)).d b)) ∧
      ∀ m, stalkLinear df x (e m) =
        e' (KaehlerDifferential.mapBaseChange k (StalkRing (f x)) (StalkRing x) m)


def compareDifferential : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Spec (.of k))
    (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)), IsDifferential f p df →
    IsLineBundle (relativeDifferentials p) →
    (∀ (U : X.Opens) (V : Y.Opens), IsAffineOpen U → IsAffineOpen V →
      ∀ h : U ≤ f ⁻¹ᵁ V, AffineComparison f p df U V h) ∧
    ∀ x : X, StalkComparison f p df x

end Comparisons

/-- Cokernel length of the differential at a point. -/
def coefficient {X : Scheme.{u}} {M N : X.Modules} (df : M ⟶ N) (x : X) : ℕ∞ :=
  Module.length (StalkRing x) (ModuleStalk N x ⧸ LinearMap.range (stalkLinear df x))

/-- The intrinsic length computed in any pair of local frames. -/
def localOrder : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules} (df : M ⟶ N) (x : X)
    [IsDiscreteValuationRing (StalkRing x)]
    (s : StalkRing x ≃ₗ[StalkRing x] ModuleStalk M x)
    (t : StalkRing x ≃ₗ[StalkRing x] ModuleStalk N x),
    Function.Injective (stalkLinear df x) →
    let a := t.symm (stalkLinear df x (s 1))
    a ≠ 0 ∧ coefficient df x = Ring.ord (StalkRing x) a ∧ coefficient df x ≠ ⊤

/-- At every stalk, the image is the canonical negative-divisor twist inside
the target line. Membership is expressed using the fractional ideal
`O(-R)`, in any local frame of the target. -/
def ImageIsTwist {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules} (df : M ⟶ N)
    (R : CartierDiv X) : Prop :=
  Nonempty (image df ≅ SchemeFoundations.LineBundleSpecs.tensor N (associatedModule (-R))) ∧
    ∀ (x : X) (t : StalkRing x ≃ₗ[StalkRing x] ModuleStalk N x) (b : StalkRing x),
      t b ∈ LinearMap.range (stalkLinear df x) ↔
        InFractionalStalk (-R) x (algebraMap (StalkRing x) X.functionField b)

/-- The global ramification divisor and the canonical divisor class identity. -/
def ramification : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k)) [IsFinite f] [Smooth p] [Smooth (f ≫ p)],
    Curve X (f ≫ p) → Curve Y p → Nonconstant f → Separable f →
    ∃ (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
          relativeDifferentials (f ≫ p)) (hd : IsDominant f), letI := hd
      IsDifferential f p df ∧
      Function.Bijective (stalkLinear df (genericPoint X)) ∧ Mono df ∧
      (∀ x : X, Function.Injective (stalkLinear df x)) ∧
      (∀ (x : X) (v : ModuleStalk _ x ⧸ LinearMap.range (stalkLinear df x)),
        ∃ a : StalkRing x, a ≠ 0 ∧ a • v = 0) ∧
      (∃ Z : Set X, Z.Finite ∧ IsClosed Z ∧
        (∀ x ∈ Z, IsClosed {x}) ∧
        ∀ x : X, x ∈ Z ↔ Nontrivial (ModuleStalk _ x ⧸ LinearMap.range (stalkLinear df x))) ∧
      ∃ (hN : IsLocallyNoetherian X), letI := hN
        ∃ (R : CartierDiv X) (E : EffectiveCartier X) (W : WeilDiv X),
          (∀ (U : X.affineOpens) [Nonempty U.1] (a : Γ(X, U.1))
              (ha : a ∈ nonZeroDivisors Γ(X, U.1)),
            E.val.ideal U = Ideal.span {a} →
            HasEquation R U.1 (Units.mk0 (X.germToFunctionField U.1 a)
              (fun z ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
                (X.germToFunctionField_injective U.1 (z.trans (map_zero _).symm))))) ∧
          (∀ (U : X.Opens) (a : X.functionFieldˣ), HasEquation R U a →
            ∀ x : U, weilCoefficient W x.1 = Scheme.ord a.val x.1) ∧
          (∀ x : X, coefficient df x ≠ ⊤ ∧
            weilCoefficient W x = ((coefficient df x).toNat : ℤ)) ∧
          ImageIsTwist df R ∧
          ∃ pull : CartierDiv Y →+ CartierDiv X,
            (∀ (D : CartierDiv Y) (V : Y.Opens) (a : Y.functionFieldˣ),
              HasEquation D V a → HasEquation (pull D) (f ⁻¹ᵁ V)
                (Units.map (functionFieldPullback f).toMonoidHom a)) ∧
            ∀ (KX : CartierDiv X) (KY : CartierDiv Y),
              Nonempty (associatedModule KX ≅ relativeDifferentials (f ≫ p)) →
              Nonempty (associatedModule KY ≅ relativeDifferentials p) →
              KX - (pull KY + R) ∈ (principalCartierHom X).range

end Specs.SchemeFoundations.RelativeDifferentialRamification
