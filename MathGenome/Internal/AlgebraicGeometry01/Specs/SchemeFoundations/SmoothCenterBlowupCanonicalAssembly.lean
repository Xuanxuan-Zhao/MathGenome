import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCanonical
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupStrata
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalCartierImage
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! The canonical line and the canonical divisor formula in SUR04 for smooth
varieties of locally varying dimension. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.SmoothDimensionStrata
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.SmoothCenterBlowupCanonical
open Specs.SchemeFoundations.SmoothCenterBlowupStrata (blowupOpen)
open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.DivisorSpecs

namespace Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly

universe u

noncomputable section

variable {X Y S : Scheme.{u}}

/-- On each rank stratum take the top exterior power of the actual relative
differentials. The product of the pushforwards is the compatible-family
description of their gluing along the disjoint open cover. -/
def canonicalForms (s : X ⟶ S) : X.Modules :=
  ∏ᶜ fun d : ℕ ↦
    (Scheme.Modules.pushforward (dimensionStratum s d).ι).obj
      (relativeDifferentialForms ((dimensionStratum s d).ι ≫ s) d)

def canonicalFormsType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → X.Modules

def toStratum (s : X ⟶ S) (d : ℕ) :
    canonicalForms s ⟶ (Scheme.Modules.pushforward (dimensionStratum s d).ι).obj
      (relativeDifferentialForms ((dimensionStratum s d).ι ≫ s) d) :=
  Pi.π _ d

/-- The restriction map from the glued sheaf to its constituent sheaf. -/
def stratumComparison (s : X ⟶ S) (d : ℕ) :
    (canonicalForms s).restrict (dimensionStratum s d).ι ⟶
      relativeDifferentialForms ((dimensionStratum s d).ι ≫ s) d :=
  (Scheme.Modules.restrictFunctor (dimensionStratum s d).ι).map (toStratum s d) ≫
    (Scheme.Modules.restrictAdjunction (dimensionStratum s d).ι).counit.app _

/-- The canonical line restricts to the top degree on each stratum, compatibly
with exterior powers of the ambient differentials. Degree zero is the unit. -/
def canonicalLineType : Prop :=
  ∀ {X S : Scheme.{u}} (s : X ⟶ S) [Smooth s],
    IsLineBundle (canonicalForms s) ∧
    (∀ d, IsIso (stratumComparison s d) ∧
      ∃ β : (Scheme.Modules.pullback (dimensionStratum s d).ι).obj
          (relativeDifferentialForms s d) ⟶
            relativeDifferentialForms ((dimensionStratum s d).ι ≫ s) d,
        IsIso β ∧ IsDeterminantPullback s (dimensionStratum s d).ι d β) ∧
    Nonempty (relativeDifferentialForms ((dimensionStratum s 0).ι ≫ s) 0 ≅
      unit (dimensionStratum s 0).toScheme)

/-- A local wedge viewed in the canonical line via its stratum component. -/
def IsCanonicalWedge (s : X ⟶ S) (d : ℕ) (U : X.Opens)
    (x : Fin d → Γ(X, U)) (m : Γ(canonicalForms s, U)) : Prop :=
  let j := (dimensionStratum s d).ι
  (toStratum s d).app U m =
    exteriorProduct (relativeDifferentials (j ≫ s)) d (j ⁻¹ᵁ U)
      (fun a ↦ (relativeDifferential (j ≫ s)).d (j.app U (x a)))

/-- A smooth morphism of pure relative dimension has the usual fixed top degree. -/
def canonicalFormsPureDimensionType : Prop :=
  ∀ {X S : Scheme.{u}} (s : X ⟶ S) (d : ℕ) [SmoothOfRelativeDimension d s],
    ∃ e : canonicalForms s ≅ relativeDifferentialForms s d,
      ∀ (U : X.Opens) (x : Fin d → Γ(X, U)), IsCanonicalWedge s d U x
        (e.inv.app U (exteriorProduct (relativeDifferentials s) d U
          (fun j ↦ (relativeDifferential s).d (x j))))

/-- The section given by the tensor power of a section of a module. -/
def powerSection {M : X.Modules} {U : X.Opens} (m : Γ(M, U)) :
    (n : ℕ) → Γ(tensorPower M n, U)
  | 0 => (1 : Γ(X, U))
  | n + 1 => tensorSection (tensorPower M n) M U (powerSection m n) m

/-- Multiplication by the actual ideal, characterized on local pure tensors. -/
def IsPowerInclusion (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    (μ : tensor (tensorPower (idealModule I) n) M ⟶ M) : Prop :=
  ∀ (U : X.Opens) (a : RingHom.ker ((i I).app U).hom) (m : Γ(M, U)),
    μ.app U (tensorSection (tensorPower (idealModule I) n) M U
      (powerSection (idealSection I U a) n) m) = a.val ^ n • m

/-- The determinant and its image and factorization on the full blowup.
The final equation identifies the twist using the duals of the actual local
ideal frames. -/
structure CanonicalComparison (I : X.IdealSheafData) (s : X ⟶ S) (c : ℕ) where
  sourceLine : IsLineBundle (canonicalForms s)
  targetLine : IsLineBundle (canonicalForms (π I ≫ s))
  exceptionalCartier : IsEffectiveCartier (exceptionalIdeal I)
  exceptionalLine : IsLineBundle (idealModule (exceptionalIdeal I))
  rank_eq : ∀ y : B I, dimensionRank (π I ≫ s) y = dimensionRank s (π I y)
  determinant : (Scheme.Modules.pullback (π I)).obj (canonicalForms s) ⟶
    canonicalForms (π I ≫ s)
  mono_determinant : Mono determinant
  wedge : ∀ (d : ℕ) (U : X.Opens) (_ : U ≤ dimensionStratum s d)
    (x : Fin d → Γ(X, U)),
    ∃ m : Γ(canonicalForms s, U), IsCanonicalWedge s d U x m ∧
      IsCanonicalWedge (π I ≫ s) d (π I ⁻¹ᵁ U) (fun a ↦ (π I).app U (x a))
        (determinant.app (π I ⁻¹ᵁ U) (pullSection (π I) (canonicalForms s) U m))
  affine_image : ∀ V : (B I).affineOpens,
    LinearMap.range (onSections determinant V.1) =
      ((exceptionalIdeal I).ideal V ^ (c - 1)) •
        (⊤ : Submodule Γ(B I, V.1) Γ(canonicalForms (π I ≫ s), V.1))
  inclusion : tensor (tensorPower (idealModule (exceptionalIdeal I)) (c - 1))
      (canonicalForms (π I ≫ s)) ⟶ canonicalForms (π I ≫ s)
  is_inclusion : IsPowerInclusion (exceptionalIdeal I) (c - 1) _ inclusion
  mono_inclusion : Mono inclusion
  factor : (Scheme.Modules.pullback (π I)).obj (canonicalForms s) ≅
    tensor (tensorPower (idealModule (exceptionalIdeal I)) (c - 1))
      (canonicalForms (π I ≫ s))
  factor_comm : factor.hom ≫ inclusion = determinant
  twist : canonicalForms (π I ≫ s) ≅
    tensor ((Scheme.Modules.pullback (π I)).obj (canonicalForms s))
      (tensorPower (dual (idealModule (exceptionalIdeal I))) (c - 1))
  twist_frame :
    let J := idealModule (exceptionalIdeal I)
    let W := (Scheme.Modules.pullback (π I)).obj (canonicalForms s)
    let n := c - 1
    ∀ (V : (B I).Opens) (a : RingHom.ker ((e I).app V).hom)
      (b : Γ(dual J, V)) (m : Γ(canonicalForms (π I ≫ s), V)) (w : Γ(W, V))
      (ev : tensor (dual J) J ⟶ unit (B I)),
      IsEvaluation J (unit (B I)) ev →
      ev.app V (tensorSection (dual J) J V b (idealSection (exceptionalIdeal I) V a)) = (1 : Γ(B I, V)) →
      factor.hom.app V w = tensorSection (tensorPower J n) _ V
        (powerSection (idealSection (exceptionalIdeal I) V a) n) m →
      twist.hom.app V m = tensorSection W (tensorPower (dual J) n) V w (powerSection b n)

def canonicalComparisonType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] (c : ℕ),
    0 < c → ConstantCodimension (i I) c → Nonempty (CanonicalComparison I s c)

/-- The correction in codimension one has degree zero. -/
def determinantIsIsoCodimensionOneType : Prop :=
  ∀ {X S : Scheme.{u}} {s : X ⟶ S} {I : X.IdealSheafData}
    (C : CanonicalComparison I s 1), IsIso C.determinant

/-- A rational section is an element of the generic fibre. -/
abbrev RationalSection {T : Scheme.{u}} [IsIntegral T] (M : T.Modules) :=
  ModuleStalk M (genericPoint T)

/-- The divisor of a nonzero rational section is given by its coefficient in
each regular local frame, using the shared Cartier divisor operations. -/
def IsDivisorOf {T : Scheme.{u}} [IsIntegral T] {M : T.Modules}
    (τ : RationalSection M) (D : CartierDiv T) : Prop :=
  ∀ (U : T.Opens) (hη : genericPoint T ∈ U) (m : Γ(M, U)),
    IsIso (sectionMap m) → ∃ a : T.functionFieldˣ,
      τ = (a : T.functionField) • germ (genericPoint T) hη m ∧ HasEquation D U a

/-- Existence and independence of the Cartier class of rational representatives. -/
def rationalDivisorType : Prop :=
  ∀ {T : Scheme.{u}} [IsIntegral T] (M : T.Modules), IsLineBundle M →
    (∀ τ : RationalSection M, τ ≠ 0 → ∃! D, IsDivisorOf τ D) ∧
    (∀ (τ : RationalSection M) (a : T.functionFieldˣ) (D D' : CartierDiv T),
      IsDivisorOf τ D → IsDivisorOf ((a : T.functionField) • τ) D' →
      D' = D + principalCartierHom T (Additive.ofMul a))

instance principalCartierRangeNormal (T : Scheme.{u}) [IsIntegral T] :
    (principalCartierHom T).range.Normal := by
  let _ : IsAddCommutative (CartierDiv T) := IsAddCommutative.of_comm (fun a b ↦ add_comm a b)
  exact AddSubgroup.normal_of_isAddCommutative _

/-- Two rational sections of one line give the same Cartier divisor class. -/
def rationalDivisorClassEqType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] {M : X.Modules}, IsLineBundle M →
    ∀ {τ τ' : RationalSection M} {D D' : CartierDiv X},
      IsDivisorOf τ D → IsDivisorOf τ' D' →
      QuotientAddGroup.mk' (principalCartierHom X).range D =
        QuotientAddGroup.mk' (principalCartierHom X).range D'

/-- Pullback characterized by its local equations descends to Cartier classes. -/
def cartierClassComparisonType : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    (p : CartierDiv X →+ CartierDiv Y),
    Specs.SchemeFoundations.RationalCartierImage.HasPullbackEquations f p →
    ∃ q : (CartierDiv X ⧸ (principalCartierHom X).range) →+
        (CartierDiv Y ⧸ (principalCartierHom Y).range),
      (∀ D, q (QuotientAddGroup.mk' (principalCartierHom X).range D) =
        QuotientAddGroup.mk' (principalCartierHom Y).range (p D)) ∧
      ∀ (D : CartierDiv X) (D' E : CartierDiv Y) (n : ℕ), D' = p D + n • E →
        QuotientAddGroup.mk' (principalCartierHom Y).range D' =
          q (QuotientAddGroup.mk' (principalCartierHom X).range D) +
            n • QuotientAddGroup.mk' (principalCartierHom Y).range E

/-- The determinant applied on an integral component, expressed using a local
representative of the rational section at the generic point. -/
def IsRationalPullback {T R : Scheme.{u}} [IsIntegral T] [IsIntegral R]
    (f : R ⟶ T) [IsDominant f] {M : T.Modules} {N : R.Modules}
    (δ : (Scheme.Modules.pullback f).obj M ⟶ N)
    (τ : RationalSection M) (τ' : RationalSection N) : Prop :=
  ∃ (U : T.Opens) (hη : genericPoint T ∈ U) (m : Γ(M, U)),
    let hη' : genericPoint R ∈ f ⁻¹ᵁ U := by simpa [generic_image f] using hη
    τ = germ (genericPoint T) hη m ∧
    τ' = germ (genericPoint R) hη' (δ.app (f ⁻¹ᵁ U) (pullSection f M U m))

/-- Restrict a pulled-back module using the actual open pullback square. -/
def pullbackRestrict (f : Y ⟶ X) (U : X.Opens) (M : X.Modules) :
    (Scheme.Modules.pullback (f ∣_ U)).obj (M.restrict U.ι) ≅
      ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι :=
  (Scheme.Modules.pullback (f ∣_ U)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M) ≪≫
    (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U)).app M ≪≫
    ((Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app M).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _).symm

def componentDeterminant {I : X.IdealSheafData} {s : X ⟶ S} {c : ℕ}
    (C : CanonicalComparison I s c) (U : X.Opens) :
    (Scheme.Modules.pullback (π I ∣_ U)).obj ((canonicalForms s).restrict U.ι) ⟶
      (canonicalForms (π I ≫ s)).restrict (blowupOpen I U).ι :=
  (pullbackRestrict (π I) U (canonicalForms s)).hom ≫
    (Scheme.Modules.restrictFunctor (blowupOpen I U).ι).map C.determinant

/-- On each clopen integral component the comparison is exactly the Cartier
divisor identity for any nonzero rational top form and its actual pullback. -/
def canonicalDivisorType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] (c : ℕ),
    0 < c → ConstantCodimension (i I) c →
    ∃ C : CanonicalComparison I s c,
      ∀ (U : X.Opens) (_ : IsClopen (U : Set X)) [IsIntegral U.toScheme],
      ∃ (_ : IsIntegral (blowupOpen I U).toScheme) (_ : IsDominant (π I ∣_ U)),
      let V := blowupOpen I U
      let f := π I ∣_ U
      let J := imageIdeal (exceptionalIdeal I) V.ι
      ∃ (_ : IsEffectiveCartier J) (E : CartierDiv V.toScheme)
        (p : CartierDiv U.toScheme →+ CartierDiv V.toScheme),
        (∀ (A : V.toScheme.affineOpens) [Nonempty A.1]
          (a : Γ(V.toScheme, A.1)) (ha : a ∈ nonZeroDivisors Γ(V.toScheme, A.1)),
          J.ideal A = Ideal.span {a} →
          HasEquation E A.1 (Units.mk0 (V.toScheme.germToFunctionField A.1 a)
            (fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
              (V.toScheme.germToFunctionField_injective A.1 (h.trans (map_zero _).symm))))) ∧
        (∀ (D : CartierDiv U.toScheme) (A : U.toScheme.Opens) (a : U.toScheme.functionFieldˣ),
          HasEquation D A a →
          HasEquation (p D) (f ⁻¹ᵁ A) (Units.map (functionFieldPullback f).toMonoidHom a)) ∧
        (∀ τ : RationalSection ((canonicalForms s).restrict U.ι), τ ≠ 0 →
          ∃ (τ' : RationalSection ((canonicalForms (π I ≫ s)).restrict V.ι))
            (D : CartierDiv U.toScheme) (D' : CartierDiv V.toScheme),
            τ' ≠ 0 ∧ IsRationalPullback f (componentDeterminant C U) τ τ' ∧
              IsDivisorOf τ D ∧ IsDivisorOf τ' D' ∧ D' = p D + (c - 1) • E)

end

end Specs.SchemeFoundations.SmoothCenterBlowupCanonicalAssembly
