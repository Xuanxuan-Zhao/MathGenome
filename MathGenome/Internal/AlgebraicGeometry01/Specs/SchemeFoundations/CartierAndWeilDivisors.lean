import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Topology.LocallyConstant.Basic
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order

universe u

namespace SchemeFoundations.DivisorSpecs

noncomputable section

variable {X Y : Scheme.{u}}

/-- The image of the units of the local ring in the units of the function field. -/
def localUnits (X : Scheme.{u}) [IsIntegral X] (x : X) : Subgroup X.functionFieldˣ :=
  (Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom).range

abbrev CartierFiber (X : Scheme.{u}) [IsIntegral X] (x : X) :=
  X.functionFieldˣ ⧸ localUnits X x

def equationClass [IsIntegral X] (x : X) : X.functionFieldˣ →* CartierFiber X x :=
  QuotientGroup.mk' (localUnits X x)

/-- The quotient sheaf is represented by functions into the stalk quotients,
locally given by a single rational unit. -/
def cartierPredicate (X : Scheme.{u}) [IsIntegral X] :
    TopCat.LocalPredicate (fun x : X.carrier ↦ CartierFiber X x) where
  pred {U} d := ∀ x : U, ∃ (V : X.Opens) (_ : x.1 ∈ V) (i : V ⟶ U)
    (f : X.functionFieldˣ), ∀ y : V, d (i y) = equationClass y.1 f
  res {U V} i d hd x := by
    obtain ⟨W, hx, j, f, hf⟩ := hd (i x)
    refine ⟨U ⊓ W, ⟨x.2, hx⟩, homOfLE inf_le_left, f, ?_⟩
    intro y
    exact hf ⟨y.1, y.2.2⟩
  locality {U} d hd x := by
    obtain ⟨V, hx, i, hV⟩ := hd x
    obtain ⟨W, hw, j, f, hf⟩ := hV ⟨x.1, hx⟩
    exact ⟨W, hw, j ≫ i, f, hf⟩

/-- Sections over an arbitrary open, with the local-equation condition. -/
abbrev CartierSections (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) :=
  {d : ∀ x : U, CartierFiber X x // (cartierPredicate X).pred d}

def cartierSheaf (X : Scheme.{u}) [IsIntegral X] : TopCat.Sheaf (Type u) X.carrier :=
  TopCat.subsheafToTypes (cartierPredicate X)

/-- The divisor group law multiplies the equations. -/
def addCartier [IsIntegral X] (D E : CartierSections X ⊤) : CartierSections X ⊤ := by
  refine ⟨fun x ↦ D.val x * E.val x, ?_⟩
  intro x
  obtain ⟨U, hx, i, f, hf⟩ := D.property x
  obtain ⟨V, hx', j, g, hg⟩ := E.property x
  refine ⟨U ⊓ V, ⟨hx, hx'⟩, homOfLE le_top, f * g, ?_⟩
  intro y
  change D.val ⟨y.1, trivial⟩ * E.val ⟨y.1, trivial⟩ = equationClass y.1 (f * g)
  rw [show D.val ⟨y.1, trivial⟩ = _ from hf ⟨y.1, y.2.1⟩,
    show E.val ⟨y.1, trivial⟩ = _ from hg ⟨y.1, y.2.2⟩, map_mul]

def principalCartier [IsIntegral X] (f : X.functionFieldˣ) : CartierSections X ⊤ :=
  ⟨fun x ↦ equationClass x.1 f, fun x ↦ ⟨⊤, x.2, 𝟙 _, f, fun _ ↦ rfl⟩⟩

def negCartier [IsIntegral X] (D : CartierSections X ⊤) : CartierSections X ⊤ := by
  refine ⟨fun x ↦ (D.val x)⁻¹, ?_⟩
  intro x
  obtain ⟨U, hx, i, f, hf⟩ := D.property x
  exact ⟨U, hx, i, f⁻¹, fun y ↦ by
    change (D.val (i y))⁻¹ = equationClass y.1 f⁻¹
    rw [hf y, map_inv]⟩

def cartierSubgroup (X : Scheme.{u}) [IsIntegral X] :
    Subgroup (∀ x : (⊤ : X.Opens), CartierFiber X x.1) where
  carrier := {d | (cartierPredicate X).pred d}
  one_mem' := by
    intro x
    exact ⟨⊤, x.2, 𝟙 _, 1, fun y ↦ (map_one (equationClass y.1)).symm⟩
  mul_mem' {d e} hd he := (addCartier (⟨d, hd⟩ : CartierSections X ⊤)
    (⟨e, he⟩ : CartierSections X ⊤)).property
  inv_mem' {d} hd := (negCartier (⟨d, hd⟩ : CartierSections X ⊤)).property

abbrev CartierDiv (X : Scheme.{u}) [IsIntegral X] : Type u := Additive (cartierSubgroup X)

def HasEquation [IsIntegral X] (D : CartierDiv X) (U : X.Opens)
    (f : X.functionFieldˣ) : Prop :=
  ∀ x : U, D.toMul.val ⟨x.1, trivial⟩ = equationClass x.1 f

def principalCartierHom (X : Scheme.{u}) [IsIntegral X] :
    Additive X.functionFieldˣ →+ CartierDiv X :=
  (show X.functionFieldˣ →* cartierSubgroup X from
    { toFun := fun f ↦ principalCartier f
      map_one' := Subtype.ext (funext fun x ↦ map_one (equationClass x.1))
      map_mul' f g := Subtype.ext (funext fun x ↦ map_mul (equationClass x.1) f g) }).toAdditive

/-- The ring map from sections to rational functions, evaluated at a point. -/
def sectionInField {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} (x : U) :
    Γ(X, U) →+* X.functionField :=
  (algebraMap (X.presheaf.stalk x.1) X.functionField).comp (X.presheaf.germ U x.1 x.2).hom

lemma sectionInField_eq [IsIntegral X] {U : X.Opens} (x y : U) (r : Γ(X, U)) :
    sectionInField x r = sectionInField y r := by
  let : Nonempty U := ⟨x⟩
  exact (X.algebraMap_germ_eq_germToFunctionField x.2 r).trans
    (X.algebraMap_germ_eq_germToFunctionField y.2 r).symm

/-- Evaluate the scalar section in the function field at each point. -/
def sectionInFunctions (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) :
    Γ(X, U) →+* (U → X.functionField) where
  toFun r x := sectionInField x r
  map_one' := funext fun _ ↦ map_one _
  map_mul' r s := funext fun _ ↦ map_mul _ r s
  map_zero' := funext fun _ ↦ map_zero _
  map_add' r s := funext fun _ ↦ map_add _ r s

instance functionModule {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) :
    Module Γ(X, U) (U → X.functionField) :=
  Module.compHom _ (sectionInFunctions X U)

/-- All functions into the function field, with pointwise scalar action. -/
abbrev allFunctionPresheaf (X : Scheme.{u}) [IsIntegral X] :
    PresheafOfModulesOfCommRing X.presheaf := by
  let F : (Opens X.carrier)ᵒᵖ ⥤ Ab :=
    { obj := fun U ↦ AddCommGrpCat.of (U.unop → X.functionField)
      map := fun i ↦ AddCommGrpCat.ofHom
        { toFun := fun a x ↦ a (i.unop x)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl } }
  letI : ∀ U, Module (X.ringCatSheaf.obj.obj U) (F.obj U) :=
    fun U ↦ functionModule (X := X) U.unop
  refine PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) F ?_
  intro U V i r a
  funext x
  change sectionInField (i.unop x) r * a (i.unop x) =
    sectionInField x (X.presheaf.map i r) * a (i.unop x)
  have h := X.presheaf.germ_res_apply i.unop x.1 x.2 (show Γ(X, U.unop) from r)
  exact congrArg (fun z : X.presheaf.stalk x.1 ↦
    algebraMap (X.presheaf.stalk x.1) X.functionField z * a (i.unop x)) h.symm

/-- Belonging to the fractional stalk generated by the inverse of an equation.
The condition is imposed for every representative of the local divisor class. -/
def InFractionalStalk [IsIntegral X] (D : CartierDiv X) (x : X) (a : X.functionField) : Prop :=
  ∀ f : X.functionFieldˣ, equationClass x f = D.toMul.val ⟨x, trivial⟩ →
    ∃ r : X.presheaf.stalk x, a = (↑f⁻¹ : X.functionField) *
      algebraMap (X.presheaf.stalk x) X.functionField r

/-- Rational sections are locally constant functions with values in the generic stalk. -/
def rationalSubmodule (X : Scheme.{u}) [IsIntegral X] :
    (allFunctionPresheaf X).Submodule where
  obj U :=
    { carrier := {a | IsLocallyConstant (show U.unop → X.functionField from a)}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun ha hb ↦ ha.comp₂ hb (· + ·)
      smul_mem' := fun r _a ha ↦
        (IsLocallyConstant.of_constant (fun x : U.unop ↦ sectionInField x r)
          (fun x y ↦ sectionInField_eq x y r)).comp₂ ha (· * ·) }
  map i _a h := h.comp_continuous (Opens.isOpenEmbedding_of_le i.unop.le).continuous

/-- The local fractional ideal as a submodule of the presheaf of rational functions. -/
def fractionalSubmodule [IsIntegral X] (D : CartierDiv X) :
    (rationalSubmodule X).toPresheafOfModules.Submodule where
  obj U :=
    { carrier := {a | ∀ x : U.unop, InFractionalStalk D x.1 (a.val x)}
      zero_mem' := fun _ f _ ↦ ⟨0, by
        change 0 = (↑f⁻¹ : X.functionField) * algebraMap _ _ 0
        simp⟩
      add_mem' := fun {a b} ha hb x f hf ↦ by
        obtain ⟨r, hr⟩ := ha x f hf
        obtain ⟨s, hs⟩ := hb x f hf
        refine ⟨r + s, ?_⟩
        change a.val x + b.val x = _
        rw [hr, hs, map_add, mul_add]
      smul_mem' := fun r a ha x f hf ↦ by
        obtain ⟨s, hs⟩ := ha x f hf
        refine ⟨X.presheaf.germ U.unop x.1 x.2 r * s, ?_⟩
        change sectionInField x r * a.val x = _
        rw [hs, map_mul]
        unfold sectionInField
        rw [RingHom.comp_apply]
        ring }
  map i a ha x := ha (i.unop x)

abbrev fractionalPresheaf [IsIntegral X] (D : CartierDiv X) :=
  (fractionalSubmodule D).toPresheafOfModules

abbrev FractionalSection [IsIntegral X] (D : CartierDiv X) (U : X.Opens) :=
  (fractionalPresheaf D).obj (op U)

def fractionalValue [IsIntegral X] {D : CartierDiv X} {U : X.Opens}
    (s : FractionalSection D U) (x : U) : X.functionField := s.val.val x

def associatedModule [IsIntegral X] (D : CartierDiv X) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (fractionalPresheaf D)

/-- The rational function sheaf, with scalars acting through their generic germs. -/
def rationalFunctionModule (X : Scheme.{u}) [IsIntegral X] : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (rationalSubmodule X).toPresheafOfModules

/-- The inclusion of \(\mathcal O_X(D)\) into rational functions. -/
def associatedInclusion [IsIntegral X] (D : CartierDiv X) :
    associatedModule D ⟶ rationalFunctionModule X :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (fractionalSubmodule D).ι

def AssociatedInclusionMono : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (D : CartierDiv X), Mono (associatedInclusion D)

def toAssociatedModule [IsIntegral X] (D : CartierDiv X) :
    fractionalPresheaf D ⟶ (associatedModule D).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

def FractionalSheaf : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (D : CartierDiv X),
    TopCat.Presheaf.IsSheaf (fractionalPresheaf D).presheaf

def FractionalFrame : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (D : CartierDiv X) (U : X.Opens)
    (f : X.functionFieldˣ), HasEquation D U f →
    ∃ s : FractionalSection D U,
      (∀ x : U, fractionalValue s x = (↑f⁻¹ : X.functionField)) ∧
      IsIso (LineBundleSpecs.sectionMap (M := associatedModule D) (U := U)
        ((toAssociatedModule D).app (op U) s))

def AssociatedLine : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (D : CartierDiv X),
    LineBundleSpecs.IsLineBundle (associatedModule D)

def AssociatedTensor : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (D E : CartierDiv X),
    ∃ e : LineBundleSpecs.tensor (associatedModule D) (associatedModule E) ≅
        associatedModule (D + E),
      ∀ (U : X.Opens) (s : FractionalSection D U) (t : FractionalSection E U),
        ∃ v : FractionalSection (D + E) U,
          (∀ x : U, fractionalValue v x = fractionalValue s x * fractionalValue t x) ∧
          e.hom.app U (LineBundleSpecs.tensorSection _ _ U
            ((toAssociatedModule D).app (op U) s) ((toAssociatedModule E).app (op U) t)) =
            (toAssociatedModule (D + E)).app (op U) v

lemma generic_image [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  symm
  apply (genericPoint_spec Y).eq
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec X).image f.continuous

/-- The pullback of rational functions along a dominant morphism of integral schemes. -/
def functionFieldPullback [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    Y.functionField →+* X.functionField :=
  (f.stalkMap (genericPoint X)).hom.comp
    (Y.presheaf.stalkCongr (Inseparable.of_eq (generic_image f).symm)).hom.hom

def CartierPullback : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f],
    ∃ p : CartierDiv Y →+ CartierDiv X,
      (∀ (D : CartierDiv Y) (U : Y.Opens) (a : Y.functionFieldˣ), HasEquation D U a →
        HasEquation (p D) (f ⁻¹ᵁ U) (Units.map (functionFieldPullback f).toMonoidHom a)) ∧
      (∀ D, Nonempty ((Scheme.Modules.pullback f).obj (associatedModule D) ≅
        associatedModule (p D)))

/-- A quasi-coherent ideal locally generated by a nonzerodivisor.
The condition is on all schemes, including the empty scheme. -/
def IsEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1)
    (a : Γ(X, U.1)), a ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {a}

def EffectiveCartier (X : Scheme.{u}) : Type u :=
  {I : X.IdealSheafData // IsEffectiveCartier I}

def EffectiveToCartier : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X],
    ∃ toCartier : EffectiveCartier X → CartierDiv X,
      ∀ (I : EffectiveCartier X) (U : X.affineOpens) [Nonempty U.1]
        (a : Γ(X, U.1)) (ha : a ∈ nonZeroDivisors Γ(X, U.1)),
        I.val.ideal U = Ideal.span {a} →
        HasEquation (toCartier I) U.1
          (Units.mk0 (X.germToFunctionField U.1 a)
            (fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
              (X.germToFunctionField_injective U.1 (h.trans (map_zero _).symm))))

/-- The additive group of codimension-one locally finite cycles. -/
abbrev WeilDiv (X : Scheme.{u}) : Type u := AlgebraicCycle.weilDivisors X ℤ

def weilCoefficient (D : WeilDiv X) (x : X) : ℤ := D.val x

def PrincipalWeil (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] :
    AddSubgroup (WeilDiv X) where
  carrier := {D | ∃ f : X.functionFieldˣ, ∀ x, weilCoefficient D x = Scheme.ord f.val x}
  zero_mem' := by
    refine ⟨1, fun x ↦ ?_⟩
    have h : Scheme.ord (1 : X.functionField) x =
        Scheme.ord (1 : X.functionField) x + Scheme.ord (1 : X.functionField) x := by
      simpa only [one_mul] using Scheme.ord_mul (x := x)
        (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
    have hz : Scheme.ord (1 : X.functionField) x = 0 := by omega
    exact hz.symm
  add_mem' := by
    rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f * g, fun x ↦ by
      change weilCoefficient _ x + weilCoefficient _ x = Scheme.ord (f.val * g.val) x
      rw [Scheme.ord_mul f.ne_zero g.ne_zero, hf, hg]⟩
  neg_mem' := by
    rintro _ ⟨f, hf⟩
    refine ⟨f⁻¹, fun x ↦ ?_⟩
    change -weilCoefficient _ x = Scheme.ord (↑f⁻¹ : X.functionField) x
    rw [hf]
    have h := Scheme.ord_mul (x := x) f.ne_zero (f⁻¹).ne_zero
    rw [← Units.val_mul, mul_inv_cancel] at h
    have h' := Scheme.ord_mul (x := x)
      (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
    simp only [Units.val_one, one_mul] at h h'
    omega

def WeilClassGroup (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] :=
  (WeilDiv X) ⧸ PrincipalWeil X

def PrincipalWeilLocallyFinite : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (f : X.functionFieldˣ)
    (x : X), ∃ U ∈ nhds x, (U ∩ Function.support (Scheme.ord f.val)).Finite

/-- The canonical Weil divisor, independent of the well-definedness proof. -/
def principalWeilOf (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (h : ∀ (f : X.functionFieldˣ) (x : X),
      ∃ U ∈ nhds x, (U ∩ Function.support (Scheme.ord f.val)).Finite) :
    Additive X.functionFieldˣ →+ WeilDiv X where
  toFun f := ⟨⟨Scheme.ord f.toMul.val, Set.subset_univ _, fun x _ ↦ h f.toMul x⟩,
    fun x hx ↦ by
      by_contra hh
      exact hx (Scheme.ord_eq_zero_of_coheight_neq_one hh _)⟩
  map_zero' := by
    apply Subtype.ext
    ext x
    have h' := Scheme.ord_mul (x := x)
      (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
    simp only [one_mul] at h'
    change Scheme.ord (1 : X.functionField) x = 0
    omega
  map_add' f g := by
    apply Subtype.ext
    ext x
    exact Scheme.ord_mul f.toMul.ne_zero g.toMul.ne_zero

def PrincipalWeilComparison : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X],
    ∃ div : Additive X.functionFieldˣ →+ WeilDiv X,
      (∀ (f : X.functionFieldˣ) (x : X),
        weilCoefficient (div (Additive.ofMul f)) x = Scheme.ord f.val x) ∧
      div.range = PrincipalWeil X

def NormalizedOrder : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (hx : coheight x = 1)
    (a : X.functionField),
    X.ordHom x hx a =
      ((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation X.functionField a)⁻¹

def cartierDivType := (X : Scheme.{u}) → [IsIntegral X] → Type u
def cartierSheafType := (X : Scheme.{u}) → [IsIntegral X] → TopCat.Sheaf (Type u) X.carrier
def hasEquationType := {X : Scheme.{u}} → [IsIntegral X] → CartierDiv X → X.Opens → X.functionFieldˣ → Prop
def principalCartierHomType := (X : Scheme.{u}) → [IsIntegral X] → Additive X.functionFieldˣ →+ CartierDiv X
def effectiveCartierType := Scheme.{u} → Type u
def isEffectiveCartierType := {X : Scheme.{u}} → X.IdealSheafData → Prop
def rationalFunctionModuleType := (X : Scheme.{u}) → [IsIntegral X] → X.Modules
def associatedInclusionType := {X : Scheme.{u}} → [IsIntegral X] → (D : CartierDiv X) →
  associatedModule D ⟶ rationalFunctionModule X
def associatedModuleType := {X : Scheme.{u}} → [IsIntegral X] → CartierDiv X → X.Modules
def functionFieldPullbackType := {X Y : Scheme.{u}} → [IsIntegral X] → [IsIntegral Y] → (f : X ⟶ Y) → [IsDominant f] → (Y.functionField →+* X.functionField)
def weilDivType := Scheme.{u} → Type u
def weilClassGroupType := (X : Scheme.{u}) → [IsIntegral X] → [IsLocallyNoetherian X] → Type u
def principalWeilSubgroupType := (X : Scheme.{u}) → [IsIntegral X] → [IsLocallyNoetherian X] → AddSubgroup (WeilDiv X)
def weilCoefficientType := {X : Scheme.{u}} → WeilDiv X → X → ℤ

end

end SchemeFoundations.DivisorSpecs
