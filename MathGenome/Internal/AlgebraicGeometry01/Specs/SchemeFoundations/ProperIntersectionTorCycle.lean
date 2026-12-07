import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularKoszulResolution
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry BigOperators TensorProduct

universe u

namespace Specs.SchemeFoundations.ProperIntersectionTorCycle

open _root_.SchemeFoundations.ChowCycleSpecs
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs
  (cutoffEuler)
open _root_.AdvCommAlg.Koszul (homology listIdeal)

noncomputable section

variable {P U V : Scheme.{u}}

/-- The generic points of the components of the scheme-theoretic intersection
are taken in its underlying closed subset of the ambient scheme. -/
def ProperIn (S : Set P) (d : ℤ) : Prop :=
  ∀ x ∈ genericPointsIn S, pointDim x ≤ dimBound d

abbrev IntersectionSupport (i : U ⟶ P) (j : V ⟶ P) : Set P :=
  Set.range i ∩ Set.range j

abbrev intersectionι (i : U ⟶ P) (j : V ⟶ P) : pullback i j ⟶ P :=
  pullback.fst i j ≫ i

abbrev stalkModule (F : P.Modules) (x : P) : ModuleCat.{u} (P.presheaf.stalk x) :=
  ModuleCat.of (P.presheaf.stalk x) (ModuleStalk F x)

abbrev stalkTor (F G : P.Modules) (x : P) (q : ℕ) :=
  Tor (stalkModule F x) (stalkModule G x) q

/-- The cutoff is the embedding dimension of the ambient local ring. At the
smooth stalks it is the Krull dimension, and Tor vanishes above it. -/
def torCoefficient (F G : P.Modules) (x : P) : ℤ :=
  cutoffEuler (stalkModule F x) (stalkModule G x)
    (IsLocalRing.maximalIdeal (P.presheaf.stalk x)).spanFinrank

/-- On a proper pair this is the intersection cycle. Finiteness of its
support follows from Noetherianity, including for a negative degree. -/
def intersectionCycle [IsNoetherian P] (d : ℤ) (i : U ⟶ P) (j : V ⟶ P) : Cycles P d := by
  classical
  exact Finsupp.ofSupportFinite
    (fun x => if x.1 ∈ genericPointsIn (IntersectionSupport i j) then
      torCoefficient (closedModule i) (closedModule j) x.1 else 0)
    ((finite_genericPointsIn (IntersectionSupport i j)).preimage
      Subtype.val_injective.injOn |>.subset fun x hx => by
        by_contra h
        exact hx (ite_eq_right h))

/-- Properness of two cycles is tested on every pair of components with
nonzero coefficients. -/
def CyclesMeetProperly {r s : ℤ} (n : ℕ) (a : Cycles P r) (b : Cycles P s) : Prop :=
  ∀ x ∈ a.support, ∀ y ∈ b.support,
    ProperIn (closure ({x.1} : Set P) ∩ closure ({y.1} : Set P)) (r + s - n)

/-- The linear extension of the component formula, used on proper pairs. -/
def cycleProduct [IsNoetherian P] (n : ℕ) {r s : ℤ} (a : Cycles P r) (b : Cycles P s) :
    Cycles P (r + s - n) :=
  a.sum fun x m => b.sum fun y l =>
    (m * l) • intersectionCycle (r + s - n) (reducedClosureι x.1) (reducedClosureι y.1)

def cycleProductType := ∀ {P : Scheme.{u}} [IsNoetherian P] (n : ℕ) {r s : ℤ},
  Cycles P r → Cycles P s → Cycles P (r + s - n)

def intersectionCycleType :=
  ∀ {P U V : Scheme.{u}} [IsNoetherian P] (d : ℤ), (U ⟶ P) → (V ⟶ P) → Cycles P d

def smoothStalksType : Prop :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) [Smooth p]
    (x : P), IsRegularLocalRing (P.presheaf.stalk x)

def finiteStalkResolutionType : Prop :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}} [IsIntegral P]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] (x : P)
    (M : ModuleCat.{u} (P.presheaf.stalk x)) [Module.Finite (P.presheaf.stalk x) M],
    ∃ (h : ℕ) (Q : ProjectiveResolution M),
      ringKrullDim (P.presheaf.stalk x) = (h : WithBot ℕ∞) ∧
      (∀ j, Module.Finite (P.presheaf.stalk x) (Q.complex.X j)) ∧
      (∀ j, Module.Free (P.presheaf.stalk x) (Q.complex.X j)) ∧
      (∀ j : ℕ, h < j → Subsingleton (Q.complex.X j))

def stalkTorFiniteLengthType : Prop :=
  ∀ {P : Scheme.{u}} [IsLocallyNoetherian P] (F G : P.Modules) (x : P),
    IsCoherent F → IsCoherent G →
    x ∈ genericPointsIn (moduleSupport F ∩ moduleSupport G) →
    ∀ q : ℕ, IsFiniteLength (P.presheaf.stalk x) (stalkTor F G x q)

def stalkTorVanishesType : Prop :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [Smooth p] [IsLocallyNoetherian P] (F G : P.Modules) (x : P),
    IsCoherent F → ∀ q : ℕ,
    (IsLocalRing.maximalIdeal (P.presheaf.stalk x)).spanFinrank < q → Subsingleton (stalkTor F G x q)

def intersectionDimensionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P U V : Scheme.{u}}
    [IsIntegral P] [IsIntegral U] [IsIntegral V]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j]
    (n a b : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    topologicalKrullDim U = (a : WithBot ℕ∞) → topologicalKrullDim V = (b : WithBot ℕ∞) →
    ∀ x ∈ genericPointsIn (IntersectionSupport i j),
      dimBound ((a : ℤ) + b - n) ≤ pointDim x

def properDimensionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P U V : Scheme.{u}}
    [IsIntegral P] [IsIntegral U] [IsIntegral V]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j]
    (n a b : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    topologicalKrullDim U = (a : WithBot ℕ∞) → topologicalKrullDim V = (b : WithBot ℕ∞) →
    let d : ℤ := (a : ℤ) + b - n
    ProperIn (IntersectionSupport i j) d →
    (∀ x ∈ genericPointsIn (IntersectionSupport i j), HasDimension (pointDim x) d) ∧
      (d < 0 → IntersectionSupport i j = ∅)

abbrev affineSpace (k : Type u) [Field k] (n : ℕ) :=
  Spec (CommRingCat.of (MvPolynomial (Fin n) k))

abbrev affineSpaceToField (k : Type u) [Field k] (n : ℕ) :
    affineSpace k n ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))

/-- At the diagonal of a chart, pull back the coordinate difference from the
two projections. The section is evaluated in the actual product stalk. -/
def coordinateDifferences {k : Type u} [Field k] {W : Scheme.{u}} {n : ℕ}
    (e : W ⟶ affineSpace k n) (x : W) :
    List ((pullback (e ≫ affineSpaceToField k n) (e ≫ affineSpaceToField k n)).presheaf.stalk
      (pullback.diagonal (e ≫ affineSpaceToField k n) x)) :=
  let f := e ≫ affineSpaceToField k n
  let Z := pullback f f
  let z := pullback.diagonal f x
  let a := (pullback.fst f f ≫ e).appTop
  let b := (pullback.snd f f ≫ e).appTop
  List.ofFn fun i : Fin n =>
    let t := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv (MvPolynomial.X i)
    Z.presheaf.germ ⊤ z trivial (a t - b t)

def etaleDiagonalEquationsType : Prop :=
  ∀ {k : Type u} [Field k] {W : Scheme.{u}} {n : ℕ}
    (e : W ⟶ affineSpace k n) [Etale e] (x : W),
    let f := e ≫ affineSpaceToField k n
    let δ := pullback.diagonal f
    let A := (pullback f f).presheaf.stalk (δ x)
    let z := coordinateDifferences e x
    RingTheory.Sequence.IsRegular A z ∧
      RingHom.ker (δ.stalkMap x).hom = listIdeal z ∧ Function.Surjective (δ.stalkMap x)

def etaleChartsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P : Scheme.{u}} [IsIntegral P]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (n : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    ∀ x : P, ∃ (W : P.Opens) (_ : x ∈ W) (_ : IsAffineOpen W)
      (e : W.toScheme ⟶ affineSpace k n),
      Etale e ∧ e ≫ affineSpaceToField k n = W.ι ≫ p

def integralProductDimensionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {U V : Scheme.{u}} [IsIntegral U] [IsIntegral V]
    (f : U ⟶ Spec (.of k)) (g : V ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [LocallyOfFiniteType g] [QuasiCompact g]
    (a b : ℕ), topologicalKrullDim U = (a : WithBot ℕ∞) →
    topologicalKrullDim V = (b : WithBot ℕ∞) →
    IsIntegral (pullback f g) ∧ topologicalKrullDim ↥(pullback f g) = ((a + b : ℕ) : WithBot ℕ∞)

def intersectionSymmType : Prop :=
  ∀ {P U V : Scheme.{u}} [IsNoetherian P] (d : ℤ) (i : U ⟶ P) (j : V ⟶ P),
    intersectionCycle d i j = intersectionCycle d j i

def cycleProductAddLeftType : Prop :=
  ∀ {P : Scheme.{u}} [IsNoetherian P] (n : ℕ) {r s : ℤ}
    (a a' : Cycles P r) (b : Cycles P s),
    cycleProduct n (a + a') b = cycleProduct n a b + cycleProduct n a' b

def cycleProductAddRightType : Prop :=
  ∀ {P : Scheme.{u}} [IsNoetherian P] (n : ℕ) {r s : ℤ}
    (a : Cycles P r) (b b' : Cycles P s),
    cycleProduct n a (b + b') = cycleProduct n a b + cycleProduct n a b'

def cycleProductSymmType : Prop :=
  ∀ {P : Scheme.{u}} [IsNoetherian P] (n : ℕ) {r s : ℤ}
    (a : Cycles P r) (b : Cycles P s) (x : P),
    toCycle (cycleProduct n a b) x = toCycle (cycleProduct n b a) x

def torIndependentType : Prop :=
  ∀ {P U V : Scheme.{u}} [IsNoetherian P]
    (d : ℤ) (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j],
    (∀ x ∈ genericPointsIn (IntersectionSupport i j), ∀ q : ℕ, 0 < q →
      Subsingleton (stalkTor (closedModule i) (closedModule j) x q)) →
    intersectionCycle d i j = closedCycle d (intersectionι i j)

/-- The two pullbacks to the product, tensored as sheaves of modules. -/
abbrev externalProduct {S : Scheme.{u}} (p : P ⟶ S) (F G : P.Modules) :=
  _root_.SchemeFoundations.LineBundleSpecs.tensor
    ((Scheme.Modules.pullback (pullback.fst p p)).obj F)
    ((Scheme.Modules.pullback (pullback.snd p p)).obj G)

def diagonalTorComparisonType : Prop :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [IsSeparated p] (F G : P.Modules), IsCoherent F → IsCoherent G →
    ∀ x : P,
    let δ := pullback.diagonal p
    let A := (pullback p p).presheaf.stalk (δ x)
    let B := P.presheaf.stalk x
    letI : Algebra A B := (δ.stalkMap x).hom.toAlgebra
    ∀ z : List A, RingTheory.Sequence.IsRegular A z →
      listIdeal z = RingHom.ker (δ.stalkMap x).hom →
      ∀ q : ℕ,
        letI : Module A (stalkTor F G x q) :=
          Module.compHom (stalkTor F G x q) (δ.stalkMap x).hom
        Nonempty (homology (ModuleStalk (externalProduct p F G) (δ x)) z q ≃ₗ[A]
          stalkTor F G x q) ∧
        Module.length A (stalkTor F G x q) = Module.length B (stalkTor F G x q)

/-- A coherent Tor sheaf with both the affine-section and the stalk
computations, over their respective actual coefficient rings. -/
def IsTorSheaf (F G T : P.Modules) (q : ℕ) : Prop :=
  IsCoherent T ∧
    (∀ W : P.Opens, IsAffineOpen W →
      let sections := _root_.Specs.SchemeFoundations.AffineModuleOperations.sectionsOn P W
      Nonempty (sections.obj T ≃ₗ[Γ(P, W)] Tor (sections.obj F) (sections.obj G) q)) ∧
    (∀ x : P, Nonempty (ModuleStalk T x ≃ₗ[P.presheaf.stalk x] stalkTor F G x q))

def coherentTorType : Prop :=
  ∀ {P : Scheme.{u}} [IsLocallyNoetherian P] (F G : P.Modules) (q : ℕ),
    IsCoherent F → IsCoherent G →
    ∃ T : P.Modules, IsTorSheaf F G T q ∧ moduleSupport T ⊆ moduleSupport F ∩ moduleSupport G

def coherentProductType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P : Scheme.{u}}
    [IsIntegral P] [IsNoetherian P] (p : P ⟶ Spec (.of k))
    [Smooth p] [QuasiCompact p] [IsSeparated p]
    (n : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    ∀ (F G : P.Modules) (r s : ℤ), IsCoherent F → IsCoherent G →
    topologicalKrullDim (moduleSupport F) ≤ dimBound r →
    topologicalKrullDim (moduleSupport G) ≤ dimBound s →
    topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound (r + s - n) →
    ∀ T : ℕ → P.Modules, (∀ q, IsTorSheaf F G (T q) q) →
      CyclesMeetProperly n (moduleCycle r F) (moduleCycle s G) ∧
      cycleProduct n (moduleCycle r F) (moduleCycle s G) =
        ∑ q ∈ Finset.range (n + 1), ((-1 : ℤ) ^ q) • moduleCycle (r + s - n) (T q)

end
end Specs.SchemeFoundations.ProperIntersectionTorCycle
