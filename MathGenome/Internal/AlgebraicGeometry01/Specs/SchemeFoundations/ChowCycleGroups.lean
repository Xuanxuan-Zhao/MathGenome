import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeDimension
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Length
import Mathlib.Algebra.BigOperators.Finsupp.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ChowCycleSpecs

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- The dimension of the reduced irreducible closure of a point. -/
def pointDim (x : X) : WithBot ℕ∞ := topologicalKrullDim (closure ({x} : Set X))

def HasDimension (d : WithBot ℕ∞) (r : ℤ) : Prop :=
  0 ≤ r ∧ d = (r.toNat : WithBot ℕ∞)

def dimBound (r : ℤ) : WithBot ℕ∞ :=
  if 0 ≤ r then (r.toNat : WithBot ℕ∞) else ⊥

abbrev CyclePoint (X : Scheme.{u}) (r : ℤ) := {x : X // HasDimension (pointDim x) r}

/-- The free abelian group on the generic points of dimension-`r` integral closures. -/
abbrev Cycles (X : Scheme.{u}) (r : ℤ) := CyclePoint X r →₀ ℤ

def reducedClosureIdeal (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure {x})

abbrev reducedClosure (x : X) : Scheme := (reducedClosureIdeal x).subscheme

abbrev reducedClosureι (x : X) : reducedClosure x ⟶ X :=
  (reducedClosureIdeal x).subschemeι

def toCycle {r : ℤ} (c : Cycles X r) : AlgebraicCycle X ℤ := by
  let d := c.embDomain ⟨Subtype.val, Subtype.val_injective⟩
  exact ⟨d, Set.subset_univ _, fun x _ ↦ ⟨Set.univ, Filter.univ_mem,
    d.support.finite_toSet.subset (fun a h ↦ Finsupp.mem_support_iff.mpr h.2)⟩⟩

def cutCycle [CompactSpace X] (r : ℤ) (c : AlgebraicCycle X ℤ) : Cycles X r :=
  Finsupp.ofSupportFinite (fun x ↦ c x.1)
    (c.finite_support.preimage Subtype.val_injective.injOn)

abbrev ModuleStalk (F : X.Modules) (x : X) := SchemeFoundations.LineBundleSpecs.ModuleStalk F x

def moduleSupport (F : X.Modules) : Set X := {x | Nontrivial (ModuleStalk F x)}

abbrev IsCoherent {X : Scheme.{u}} := Specs.SchemeFoundations.CoherentModules.IsCoherent (X := X)

/-- Generic points of the irreducible components of a closed subset, viewed in the ambient scheme. -/
def genericPointsIn (s : Set X) : Set X :=
  Subtype.val '' genericPoints s

lemma finite_genericPointsIn [IsNoetherian X] (s : Set X) : (genericPointsIn s).Finite :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image Subtype.val

/-- The dimension component of the generic-length cycle. For a coherent sheaf its
support is closed, and the indicated lengths are finite. -/
def moduleCycle [IsNoetherian X] (r : ℤ) (F : X.Modules) : Cycles X r := by
  classical
  let s := genericPointsIn (closure (moduleSupport F))
  refine Finsupp.ofSupportFinite (fun x ↦
    if x.1 ∈ s then ((Module.length (X.presheaf.stalk x.1) (ModuleStalk F x.1)).toNat : ℤ)
    else 0) ((finite_genericPointsIn (closure (moduleSupport F))).preimage Subtype.val_injective.injOn |>.subset ?_)
  intro x hx
  by_contra h
  exact hx (ite_eq_right h)

abbrev closedModule (i : Z ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)

def closedCycle [IsNoetherian X] (r : ℤ) (i : Z ⟶ X) [IsClosedImmersion i] :
    Cycles X r := moduleCycle r (closedModule i)

@[simp]
lemma toCycle_apply_of_dim {r : ℤ} (c : Cycles X r) (x : CyclePoint X r) :
    toCycle c x.1 = c x :=
  Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩ c x

lemma toCycle_apply_of_not_dim {r : ℤ} (c : Cycles X r) (x : X)
    (h : ¬ HasDimension (pointDim x) r) :
    toCycle c x = 0 := by
  change (c.embDomain ⟨Subtype.val, Subtype.val_injective⟩) x = 0
  rw [Finsupp.embDomain_of_notMem_range]
  rintro ⟨⟨z, hz⟩, rfl⟩
  exact h hz

@[simp]
lemma cutCycle_apply [CompactSpace X] {r : ℤ} (c : AlgebraicCycle X ℤ)
    (x : CyclePoint X r) : cutCycle r c x = c x.1 := rfl

lemma toCycle_cutCycle [CompactSpace X] {r : ℤ} (c : AlgebraicCycle X ℤ)
    (hc : c.support ⊆ {x : X | HasDimension (pointDim x) r}) :
    toCycle (cutCycle r c) = c := by
  ext x
  by_cases h : HasDimension (pointDim x) r
  · exact toCycle_apply_of_dim (cutCycle r c) ⟨x, h⟩
  · rw [toCycle_apply_of_not_dim _ _ h]
    by_contra hn
    exact h (hc (show x ∈ c.support from Ne.symm hn))

/-- Raw dimension-preserving pushforward, including zero when the image drops dimension. -/
def pushGenerator (f : X ⟶ Y) {r : ℤ} (x : CyclePoint X r) : Cycles Y r := by
  classical
  exact if h : HasDimension (pointDim (f x.1)) r then
    Finsupp.single ⟨f x.1, h⟩ (f.residueDegree x.1 : ℤ) else 0

def properPush (f : X ⟶ Y) [IsProper f] (r : ℤ) : Cycles X r →+ Cycles Y r :=
  Finsupp.liftAddHom (fun x ↦ (zmultiplesHom _ (pushGenerator f x)))

/-- Pure dimension of every nonempty fibre, allowing empty fibres. -/
def PureRelativeDimension (f : X ⟶ Y) (e : ℕ) : Prop :=
  ∀ y : Y, ∀ z ∈ genericPoints (f.fiber y),
    pointDim (X := f.fiber y) z = (e : WithBot ℕ∞)

def PureDimensional (X : Scheme.{u}) (n : ℕ) : Prop :=
  ∀ z ∈ genericPoints X, pointDim z = (n : WithBot ℕ∞)

abbrev inverseImageClosure (f : X ⟶ Y) (y : Y) : X.IdealSheafData :=
  (reducedClosureIdeal y).comap f

/-- The inverse image scheme, retaining the structure from scheme-theoretic base change. -/
def flatPull [IsNoetherian X] (f : X ⟶ Y) [Flat f] (r : ℤ) (e : ℕ)
    (_ : PureRelativeDimension f e) : Cycles Y r →+ Cycles X (r + (e : ℤ)) :=
  Finsupp.liftAddHom fun y ↦ zmultiplesHom _
    (closedCycle (r + (e : ℤ)) (inverseImageClosure f y.1).subschemeι)

/-- The image of a principal Weil cycle under a closed immersion, in the specified degree. -/
def principalImage [CompactSpace X] (r : ℤ) (i : Z ⟶ X) [IsClosedImmersion i]
    (D : SchemeFoundations.DivisorSpecs.WeilDiv Z) : Cycles X r := by
  classical
  exact cutCycle r (AlgebraicCycle.map i pointDim pointDim D.val)

def RationalEquivalence (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) :
    AddSubgroup (Cycles X r) :=
  AddSubgroup.closure {c | ∃ (Z : Scheme.{u}) (i : Z ⟶ X)
    (_ : IsClosedImmersion i) (_ : IsIntegral Z)
    (_ : HasDimension (topologicalKrullDim Z) (r + 1)),
    letI := LocallyOfFiniteType.isLocallyNoetherian i
    ∃ D ∈ SchemeFoundations.DivisorSpecs.PrincipalWeil Z, c = principalImage r i D}

def Chow (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) : Type u :=
  Cycles X r ⧸ RationalEquivalence X r

def ChowCodim (X : Scheme.{u}) [IsNoetherian X] (n : ℕ) (_ : PureDimensional X n)
    (j : ℤ) : Type u :=
  Chow X ((n : ℤ) - j)

def degree {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) : Cycles X 0 →+ ℤ :=
  Finsupp.liftAddHom fun x ↦ zmultiplesHom _ (p.residueDegree x.1 : ℤ)

def finiteTypeNoetherianType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], IsNoetherian X

def cycleCoordinatesType :=
  ∀ (X : Scheme.{u}) [CompactSpace X] (r : ℤ),
    Cycles X r ≃+ Function.locallyFinsuppWithin.supported ℤ Set.univ
      {x : X | HasDimension (pointDim x) r}

def cycleCoordinates : cycleCoordinatesType.{u} := by
  intro X _ r
  refine
    { toFun := fun c ↦ ⟨toCycle c, fun x hx ↦ ?_⟩
      invFun := fun c ↦ cutCycle r c.1
      left_inv := fun c ↦ Finsupp.ext (fun x ↦ toCycle_apply_of_dim c x)
      right_inv := fun c ↦ Subtype.ext (toCycle_cutCycle c.1 c.2)
      map_add' := fun a b ↦ ?_ }
  · by_contra hn
    exact hx (toCycle_apply_of_not_dim c x hn)
  · apply Subtype.ext
    ext x
    by_cases h : HasDimension (pointDim x) r
    · exact (toCycle_apply_of_dim (a + b) ⟨x, h⟩).trans
        (congrArg₂ (· + ·) (toCycle_apply_of_dim a ⟨x, h⟩)
          (toCycle_apply_of_dim b ⟨x, h⟩)).symm
    · change toCycle (a + b) x = toCycle a x + toCycle b x
      rw [toCycle_apply_of_not_dim _ _ h, toCycle_apply_of_not_dim a _ h,
        toCycle_apply_of_not_dim b _ h, add_zero]


def reducedClosureIntegralType : Prop :=
  ∀ {X : Scheme.{u}} (x : X), IsIntegral (reducedClosure x)

def reducedClosureDimensionType : Prop :=
  ∀ {X : Scheme.{u}} (x : X),
    topologicalKrullDim (reducedClosure x) = pointDim x

def negativeCyclesType : Prop :=
  ∀ (X : Scheme.{u}) (r : ℤ), r < 0 → Subsingleton (Cycles X r)

def negativeChowType : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (r : ℤ), r < 0 → Subsingleton (Chow X r)

def moduleSupportClosedType : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules),
    IsCoherent F → IsClosed (moduleSupport F)

def genericStalkSupportType : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules) (η : X),
    IsCoherent F → η ∈ genericPointsIn (moduleSupport F) →
    Module.support (X.presheaf.stalk η) (ModuleStalk F η) =
      {IsLocalRing.closedPoint (X.presheaf.stalk η)}

def genericStalkLengthType : Prop :=
  ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules) (η : X),
    IsCoherent F → η ∈ genericPointsIn (moduleSupport F) →
    IsFiniteLength (X.presheaf.stalk η) (ModuleStalk F η)

def moduleCycleCoefficientType : Prop := by
  classical
  exact ∀ {X : Scheme.{u}} [IsNoetherian X] (r : ℤ) (F : X.Modules) (x : CyclePoint X r),
    IsCoherent F → topologicalKrullDim (moduleSupport F) ≤ dimBound r →
    moduleCycle r F x =
      if x.1 ∈ genericPointsIn (moduleSupport F) then
        ((Module.length (X.presheaf.stalk x.1) (ModuleStalk F x.1)).toNat : ℤ)
      else 0

def moduleCycleZeroType : Prop :=
  ∀ {X : Scheme.{u}} [IsNoetherian X] (r : ℤ) (F : X.Modules),
    IsCoherent F → (∀ x : CyclePoint X r, x.1 ∉ genericPointsIn (moduleSupport F)) →
    moduleCycle r F = 0

def closedModuleCoherentType : Prop :=
  ∀ {Z X : Scheme.{u}} [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i],
    IsCoherent (closedModule i)

def closedModuleSupportType : Prop :=
  ∀ {Z X : Scheme.{u}} [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i],
    moduleSupport (closedModule i) = Set.range i

def principalImageFullType : Prop :=
  ∀ {k : Type u} [Field k] {Z X : Scheme.{u}} [IsNoetherian X] [IsIntegral Z]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (i : Z ⟶ X) [IsClosedImmersion i]
    (r : ℤ), HasDimension (topologicalKrullDim Z) (r + 1) →
    ∀ D : SchemeFoundations.DivisorSpecs.WeilDiv Z,
      toCycle (principalImage r i D) =
        AlgebraicCycle.map i pointDim pointDim D.val

def properPushMapType : Prop :=
  ∀ {X Y : Scheme.{u}} [CompactSpace X] [CompactSpace Y] (f : X ⟶ Y) [IsProper f]
    (r : ℤ) (c : Cycles X r),
    toCycle (properPush f r c) = AlgebraicCycle.map f pointDim pointDim (toCycle c)

def flatInverseImagePureType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (_ : PureRelativeDimension f e) (r : ℤ) (y : CyclePoint Y r),
    ∀ x ∈ genericPoints (inverseImageClosure f y.1).subscheme,
      HasDimension (pointDim (X := (inverseImageClosure f y.1).subscheme) x) (r + (e : ℤ))

def degreeFormulaType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (x : CyclePoint X 0),
    letI := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p x.1
    degree p (Finsupp.single x 1) = (Module.finrank k (X.residueField x.1) : ℤ)

attribute [local instance] specializationOrder in
def principalOrderLengthType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (x : X)
    (_ : Order.coheight x = 1)
    (a b : nonZeroDivisors (X.presheaf.stalk x)),
    Scheme.ord (IsLocalization.mk' X.functionField a.1 b) x =
      ((Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸
        Ideal.span {a.1})).toNat : ℤ) -
      ((Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸
        Ideal.span {b.1})).toNat : ℤ)

def flatPullSingleType : Prop :=
  ∀ {X Y : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Y) [Flat f]
    (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e) (y : CyclePoint Y r),
    flatPull f r e he (Finsupp.single y 1) =
      closedCycle (r + (e : ℤ)) (inverseImageClosure f y.1).subschemeι

def pointDimType := ∀ {X : Scheme.{u}}, X → WithBot ℕ∞
def CyclesType := Scheme.{u} → ℤ → Type u
def reducedClosureIdealType := ∀ {X : Scheme.{u}}, X → X.IdealSheafData
def toCycleType := ∀ {X : Scheme.{u}} {r : ℤ}, Cycles X r → AlgebraicCycle X ℤ
def cutCycleType := ∀ {X : Scheme.{u}} [CompactSpace X] (r : ℤ), AlgebraicCycle X ℤ → Cycles X r
def moduleSupportType := ∀ {X : Scheme.{u}}, X.Modules → Set X
def moduleCycleType := ∀ {X : Scheme.{u}} [IsNoetherian X] (r : ℤ), X.Modules → Cycles X r
def closedCycleType := ∀ {X Z : Scheme.{u}} [IsNoetherian X] (r : ℤ) (i : Z ⟶ X) [IsClosedImmersion i],
  Cycles X r
def pushGeneratorType := ∀ {X Y : Scheme.{u}} (_f : X ⟶ Y) {r : ℤ}, CyclePoint X r → Cycles Y r
def properPushType := ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (r : ℤ), Cycles X r →+ Cycles Y r
def PureRelativeDimensionType := ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → ℕ → Prop
def flatPullType := ∀ {X Y : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Y) [Flat f] (r : ℤ) (e : ℕ),
  PureRelativeDimension f e → (Cycles Y r →+ Cycles X (r + (e : ℤ)))
def principalImageType := ∀ {X Z : Scheme.{u}} [CompactSpace X] (r : ℤ) (i : Z ⟶ X) [IsClosedImmersion i],
  SchemeFoundations.DivisorSpecs.WeilDiv Z → Cycles X r
def RationalEquivalenceType := ∀ (X : Scheme.{u}) [IsNoetherian X] (r : ℤ), AddSubgroup (Cycles X r)
def ChowType := ∀ (X : Scheme.{u}) [IsNoetherian X], ℤ → Type u
def ChowCodimType := ∀ (X : Scheme.{u}) [IsNoetherian X] (n : ℕ), PureDimensional X n → ℤ → Type u
def degreeType := ∀ {X : Scheme.{u}} {k : Type u} [Field k], (X ⟶ Spec (.of k)) → (Cycles X 0 →+ ℤ)

end
end SchemeFoundations.ChowCycleSpecs
