import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularKoszulResolution
import Mathlib.RingTheory.LocalRing.Length

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u v

namespace Specs.SchemeFoundations.CartierRestrictionOfCycles

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.DivisorSpecs
open _root_.AdvCommAlg.Koszul (homology)

noncomputable section

variable {X Y : Scheme.{u}}

/-- Multiplication by one equation on a module. -/
abbrev mulMap {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (t : R) : M →ₗ[R] M := LinearMap.lsmul R M t

abbrev MulCoker {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (t : R) := M ⧸ LinearMap.range (mulMap M t)

def intLength (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] : ℤ :=
  (Module.length R M).toNat

/-- Euler length of the two-term multiplication complex, in degrees 1 and 0. -/
def mulEuler {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (t : R) : ℤ :=
  intLength R (MulCoker M t) - intLength R (LinearMap.ker (mulMap M t))

def finiteLengthEulerType : Prop :=
  ∀ {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M],
    IsFiniteLength R M → ∀ t : R, mulEuler M t = 0

def flatLocalLengthType : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (M : Type v) [AddCommGroup M] [Module A M],
    Module.length B (B ⊗[A] M) =
      Module.length A M * Module.length B
        (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))

def koszulEulerPair {R : Type u} [CommRing R] (t a : R) : ℤ :=
  intLength R (homology R [t, a] 0) - intLength R (homology R [t, a] 1) +
    intLength R (homology R [t, a] 2)

/-- The first equation is injective on the domain. The other equation can
have a kernel on the quotient by the first equation. -/
def koszulEulerExchangeType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (t a : R), t ≠ 0 → a ≠ 0 → IsFiniteLength R (R ⧸ Ideal.span {t, a}) →
    (∀ j : ℕ, IsFiniteLength R (homology R [t, a] j)) ∧
    mulEuler (R ⧸ Ideal.span {t}) a = koszulEulerPair t a ∧
    koszulEulerPair t a = mulEuler (R ⧸ Ideal.span {a}) t

/-- Clearing a fraction on a finite collection of prime localizations. The
local hypotheses express a unit as a fraction of two elements outside the prime. -/
def simultaneousDenominatorsType : Prop :=
  ∀ {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (g : Kˣ) (s : Finset (PrimeSpectrum R)),
    (∀ p ∈ s, ∃ a b : R, a ∉ p.asIdeal ∧ b ∉ p.asIdeal ∧
      algebraMap R K a = (g : K) * algebraMap R K b) →
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ p ∈ s, a ∉ p.asIdeal ∧ b ∉ p.asIdeal) ∧
      algebraMap R K a = (g : K) * algebraMap R K b

/-- The quotient on the Cartier subscheme, obtained by restricting scalars
to its structure sheaf via tensor pullback. -/
abbrev quotientOnDivisor (I : X.IdealSheafData) (F : X.Modules) : I.subscheme.Modules :=
  (Scheme.Modules.pullback I.subschemeι).obj F

/-- Intersection on each integral generator uses its actual scheme-theoretic
intersection with the closed subscheme, viewed as a cycle on that subscheme. -/
def restrictCycle (I : X.IdealSheafData) [IsNoetherian I.subscheme] (r : ℤ) :
    Cycles X r →+ Cycles I.subscheme (r - 1) :=
  Finsupp.liftAddHom fun y ↦ zmultiplesHom _
    (closedCycle (r - 1) ((reducedClosureIdeal y.1).comap I.subschemeι).subschemeι)

/-- The same intersection with its coefficients indexed by ambient points. -/
def restrictCycleAmbient [IsNoetherian X] (I : X.IdealSheafData) (r : ℤ) :
    Cycles X r →+ Cycles X (r - 1) :=
  Finsupp.liftAddHom fun y ↦ zmultiplesHom _
    (closedCycle (r - 1) (I ⊔ reducedClosureIdeal y.1).subschemeι)

def ModuleRegular (I : X.IdealSheafData) (F : X.Modules) : Prop :=
  ∀ (U : X.affineOpens) (x : U.1) (t : Γ(X, U.1)),
    I.ideal U = Ideal.span {t} →
    Function.Injective (mulMap (ModuleStalk F x.1)
      (X.presheaf.germ U.1 x.1 x.2 t))

def MeetsProperly (I : X.IdealSheafData) {r : ℤ} (c : Cycles X r) : Prop :=
  ∀ y ∈ c.support, y.1 ∉ I.support

/-- A finite-type source over a Noetherian scheme is Noetherian. -/
theorem noetherianSource (f : X ⟶ Y) [IsNoetherian Y] [LocallyOfFiniteType f]
    [QuasiCompact f] : IsNoetherian X := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  constructor

def moduleRestrictionType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], letI := noetherianSource p
    ∀ (I : EffectiveCartier X) (F : X.Modules) (r : ℤ),
      IsCoherent F → topologicalKrullDim (moduleSupport F) ≤ dimBound r →
      ModuleRegular I.val F →
      letI := noetherianSource I.val.subschemeι
      properPush I.val.subschemeι (r - 1) (restrictCycle I.val r (moduleCycle r F)) =
          restrictCycleAmbient I.val r (moduleCycle r F) ∧
      restrictCycle I.val r (moduleCycle r F) =
        moduleCycle (r - 1) (quotientOnDivisor I.val F) ∧
      restrictCycleAmbient I.val r (moduleCycle r F) =
        moduleCycle (r - 1) ((Scheme.Modules.pushforward I.val.subschemeι).obj
          (quotientOnDivisor I.val F))

/-- Coefficient formula for generic avoidance. This includes the quotients
with embedded components needed in the two-order computation. -/
def restrictionEulerType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], letI := noetherianSource p
    ∀ (I : EffectiveCartier X) (F : X.Modules) (r : ℤ),
      IsCoherent F → topologicalKrullDim (moduleSupport F) ≤ dimBound r →
      (∀ x ∈ genericPointsIn (moduleSupport F), x ∉ I.val.support) →
      ∀ (U : X.affineOpens) (x : CyclePoint X (r - 1)) (hx : x.1 ∈ U.1)
        (t : Γ(X, U.1)), I.val.ideal U = Ideal.span {t} →
        let a := X.presheaf.germ U.1 x.1 hx t
        IsFiniteLength (X.presheaf.stalk x.1) (MulCoker (ModuleStalk F x.1) a) ∧
        IsFiniteLength (X.presheaf.stalk x.1) (LinearMap.ker (mulMap (ModuleStalk F x.1) a)) ∧
        restrictCycleAmbient I.val r (moduleCycle r F) x = mulEuler (ModuleStalk F x.1) a

def flatRestrictionType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ (I : EffectiveCartier Y) (r : ℤ) (c : Cycles Y r), MeetsProperly I.val c →
      let q := show Cycles X ((r + e) - 1) from
        (show (r - 1) + (e : ℤ) = (r + e) - 1 by omega) ▸
          flatPull f (r - 1) e he (restrictCycleAmbient I.val r c)
      IsEffectiveCartier (I.val.comap f) ∧
      MeetsProperly (I.val.comap f) (flatPull f r e he c) ∧
      restrictCycleAmbient (I.val.comap f) (r + e) (flatPull f r e he c) = q

def flatModuleCycleType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ (F : Y.Modules) (r : ℤ), IsCoherent F →
      topologicalKrullDim (moduleSupport F) ≤ dimBound r →
      moduleCycle (r + e) ((Scheme.Modules.pullback f).obj F) =
        flatPull f r e he (moduleCycle r F)

def rationalModuleRestrictionType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p], letI := noetherianSource p
    ∀ (A B : EffectiveCartier X) (F : X.Modules) (r : ℤ),
      IsCoherent F → topologicalKrullDim (moduleSupport F) ≤ dimBound r →
      ModuleRegular A.val F → ModuleRegular B.val F →
      restrictCycleAmbient A.val r (moduleCycle r F) -
          restrictCycleAmbient B.val r (moduleCycle r F) =
        moduleCycle (r - 1) ((Scheme.Modules.pushforward A.val.subschemeι).obj
          (quotientOnDivisor A.val F)) -
        moduleCycle (r - 1) ((Scheme.Modules.pushforward B.val.subschemeι).obj
          (quotientOnDivisor B.val F))

/-- The actual principal ideal on the spectrum of a coordinate ring. -/
def affinePrincipal (R : CommRingCat.{u}) (a : R) : (Spec R).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso R).inv a})

/-- A numerator and denominator on an affine chart representing the local
Cartier equation and avoiding every generic point of the Cartier subscheme
in the chart. -/
def AdmissiblePair [IsIntegral X] (T : EffectiveCartier X) (D : CartierDiv X)
    (U : X.affineOpens) (a b : Γ(X, U.1)) : Prop :=
  ∃ (y : U.1) (g : X.functionFieldˣ), HasEquation D U.1 g ∧ a ≠ 0 ∧ b ≠ 0 ∧
    sectionInField y a = (g : X.functionField) * sectionInField y b ∧
    ∀ z ∈ genericPoints (T.val.comap U.2.fromSpec).subscheme,
      let z' := (T.val.comap U.2.fromSpec).subschemeι z
      z' ∉ (affinePrincipal Γ(X, U.1) a).support ∧
      z' ∉ (affinePrincipal Γ(X, U.1) b).support

/-- The equality of global codimension-two cycles is specified by its
coefficients on affine charts. The cycle on the left is computed by cutting
the fundamental cycle of T with the numerator and denominator on a chart.
The cycle on the right cuts the signed divisor cycle of D with T. -/
def rationalExchangeType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianSource p
    ∀ (n : ℕ), topologicalKrullDim X = (n : WithBot ℕ∞) →
    ∀ (T : EffectiveCartier X) (D : CartierDiv X),
      (∀ z ∈ genericPoints T.val.subscheme,
        D.toMul.val ⟨T.val.subschemeι z, trivial⟩ = 1) →
      ∃ W : Cycles X ((n : ℤ) - 1), ∃ C : Cycles X ((n : ℤ) - 1 - 1),
        (∀ y : CyclePoint X ((n : ℤ) - 1), ∀ (U : X.Opens)
          (_ : y.1 ∈ U) (g : X.functionFieldˣ), HasEquation D U g →
          W y = Scheme.ord g.val y.1) ∧
        MeetsProperly T.val W ∧
        (∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a b : Γ(X, U.1)),
          AdmissiblePair T D U a b) ∧
        (∀ (U : X.affineOpens) (a b : Γ(X, U.1)), AdmissiblePair T D U a b →
          ∀ (z : CyclePoint (Spec Γ(X, U.1)) ((n : ℤ) - 1 - 1))
            (hz : HasDimension (pointDim (U.2.fromSpec z.1)) ((n : ℤ) - 1 - 1)),
          letI := IsLocallyNoetherian.component_noetherian U
          letI : IsNoetherian (Spec Γ(X, U.1)) := inferInstance
          let T' := T.val.comap U.2.fromSpec
          let c := closedCycle ((n : ℤ) - 1) T'.subschemeι
          C ⟨U.2.fromSpec z.1, hz⟩ =
            (restrictCycleAmbient (affinePrincipal Γ(X, U.1) a) ((n : ℤ) - 1) c -
              restrictCycleAmbient (affinePrincipal Γ(X, U.1) b) ((n : ℤ) - 1) c) z) ∧
        C = restrictCycleAmbient T.val ((n : ℤ) - 1) W

end
end Specs.SchemeFoundations.CartierRestrictionOfCycles
