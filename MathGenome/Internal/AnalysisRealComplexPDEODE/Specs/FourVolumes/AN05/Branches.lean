import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Spaces
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

noncomputable section
open Filter Topology
open scoped Polynomial
universe u
namespace FourVolumes.AN05
variable {n : ℕ} {a : Cn n}

/-- Only the behavior on a neighborhood of a matters. -/
abbrev AnalyticSetGerm (a : Cn n) :=
  {s : Germ (𝓝 a) Prop // ∃ U Z : Set (Cn n), a ∈ U ∧ IsAnalyticSubset U Z ∧
    ((fun x => x ∈ Z) : Germ (𝓝 a) Prop) = s}

def RepresentsGerm (S : AnalyticSetGerm a) (Z : Set (Cn n)) : Prop :=
  ((fun x => x ∈ Z) : Germ (𝓝 a) Prop) = S.val

def GermVanishes (S : AnalyticSetGerm a) (f : germRing a) : Prop :=
  Germ.LiftRel (fun p c => p → c = 0) S.val f.val

private lemma vanishingAdd (s : Germ (𝓝 a) Prop) (f g : Germ (𝓝 a) ℂ) :
    Germ.LiftRel (fun p c => p → c = 0) s f →
    Germ.LiftRel (fun p c => p → c = 0) s g →
    Germ.LiftRel (fun p c => p → c = 0) s (f + g) := by
  induction s, f, g using Germ.inductionOn₃ with
  | _ S F G =>
    intro h k
    exact (h.and k).mono fun x hx hp => show F x + G x = 0 by rw [hx.1 hp, hx.2 hp, add_zero]

private lemma vanishingMul (s : Germ (𝓝 a) Prop) (f g : Germ (𝓝 a) ℂ) :
    Germ.LiftRel (fun p c => p → c = 0) s g →
    Germ.LiftRel (fun p c => p → c = 0) s (f * g) := by
  induction s, f, g using Germ.inductionOn₃ with
  | _ S F G =>
    intro h
    exact h.mono fun x hx hp => show F x * G x = 0 by rw [hx hp, mul_zero]

def germVanishingIdeal (S : AnalyticSetGerm a) : Ideal (germRing a) where
  carrier := {f | GermVanishes S f}
  zero_mem' := by
    change Germ.LiftRel (fun p c => p → c = 0) S.val (0 : Germ (𝓝 a) ℂ)
    obtain ⟨U,Z,_,_,e⟩ := S.property
    rw [← e]
    exact Eventually.of_forall fun _ _ => rfl
  add_mem' := by
    intro f g hf hg
    exact vanishingAdd S.val f.val g.val hf hg
  smul_mem' f g := vanishingMul _ f.val g.val

/-- V(J) as a greatest common zero germ, independent of any generating list. -/
def IsZeroGermOf (J : Ideal (germRing a)) (S : AnalyticSetGerm a) : Prop :=
  IsGreatest {T : AnalyticSetGerm a | J ≤ germVanishingIdeal T} S

def IrreducibleGerm (S : AnalyticSetGerm a) : Prop :=
  S.val ≠ Germ.const False ∧
  ∀ T U : AnalyticSetGerm a, T < S → U < S → Germ.map₂ Or T.val U.val ≠ S.val

def GermBranch (S T : AnalyticSetGerm a) : Prop :=
  IrreducibleGerm T ∧ T ≤ S ∧
    ∀ U : AnalyticSetGerm a, IrreducibleGerm U → T ≤ U → U ≤ S → U = T

/-- Local holomorphic coordinates on the reduced set, with ambient
holomorphic extensions of the coordinate functions. -/
def ReducedRegularAt (Z : Set (Cn n)) (x : Cn n) (d : ℕ) : Prop :=
  x ∈ Z ∧ ∃ (U : Set (Cn n)) (V : Set (Cn d)) (f : Cn n → Cn d) (g : Cn d → Cn n),
    x ∈ U ∧ HolomorphicMapOn f U ∧ HolomorphicMapOn g V ∧
    Set.MapsTo f (U ∩ Z) V ∧ Set.MapsTo g V (U ∩ Z) ∧
    Set.LeftInvOn g f (U ∩ Z) ∧ Set.LeftInvOn f g V

def NearbyRegularDimensions (S : AnalyticSetGerm a) : Set ℕ :=
  {d | ∃ Z, RepresentsGerm S Z ∧ ∃ᶠ x in 𝓝 a, ReducedRegularAt Z x d}

def GermDimension (S : AnalyticSetGerm a) (d : ℕ) : Prop :=
  IsGreatest (NearbyRegularDimensions S) d

def PureGermDimension (S : AnalyticSetGerm a) (d : ℕ) : Prop :=
  ∀ T, GermBranch S T → GermDimension T d

variable {X : TopCat.{u}}

def ChartSetGerm {O : LocalComplexSheaf X} (e : AnalyticChart O n) (x : e.domain) :
    AnalyticSetGerm (e.coord x) :=
  ⟨((fun z => z ∈ Set.range e.coord) : Germ (𝓝 (e.coord x)) Prop), e.ambient, Set.range e.coord,
    e.inside x, ⟨e.ambient.isOpen, by rw [e.image]; exact fun _ h => h.1, by
      intro y hy
      refine ⟨e.ambient, e.ambient.isOpen, hy, Set.Subset.rfl, e.count, e.eqn, e.holo, ?_⟩
      intro z hz
      rw [e.image]
      exact ⟨fun h => h.2, fun h => ⟨hz,h⟩⟩⟩, rfl⟩

def LocalDimension (A : ComplexSpace X) (x : X) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (e : AnalyticChart A.toLocalComplexSheaf m) (h : x ∈ e.domain),
    GermDimension (ChartSetGerm e ⟨x,h⟩) d

def PureDimension (A : ComplexSpace X) (d : ℕ) : Prop :=
  ∀ x : X, ∃ (m : ℕ) (e : AnalyticChart A.toLocalComplexSheaf m) (h : x ∈ e.domain),
    PureGermDimension (ChartSetGerm e ⟨x,h⟩) d

def DimensionLE (A : ComplexSpace X) (d : ℕ) : Prop :=
  ∀ x : X, ∀ k, LocalDimension A x k → k ≤ d

abbrev ProjectionA (d : ℕ) := Rn d
abbrev ProjectionR (P : Ideal (Rn n)) := Rn n ⧸ P
abbrev ProjectionK (d : ℕ) := FractionRing (ProjectionA d)
abbrev ProjectionL (P : Ideal (Rn n)) := FractionRing (ProjectionR P)

/-- The input ideal stays in the original coordinates. The pullback is
along the first d entries of the new linear coordinate system. -/
structure ProjectionBase (P : Ideal (Rn n)) (d : ℕ) where
  prime : P.IsPrime
  le : d ≤ n
  coords : Cn n ≃ₗ[ℂ] Cn n
  z : Fin n → Rn n
  z_eq : ∀ i, (z i).val = ((fun x => coords x i) : Germ (𝓝 (0 : Cn n)) ℂ)
  pull : ProjectionA d →+* Rn n
  pull_eq : ∀ (b : ProjectionA d) (f : Cn d → ℂ),
    b.val = (f : Germ (𝓝 (0 : Cn d)) ℂ) →
    (pull b).val = ((fun x => f (fun j => coords x (Fin.castLE le j))) :
      Germ (𝓝 (0 : Cn n)) ℂ)
  injective : Function.Injective ((Ideal.Quotient.mk P).comp pull)
  finite : ((Ideal.Quotient.mk P).comp pull).Finite

variable {P : Ideal (Rn n)} {d : ℕ}

def projectionInclusion (b : ProjectionBase P d) : ProjectionA d →+* ProjectionR P :=
  (Ideal.Quotient.mk P).comp b.pull

def projectionCoordinate (b : ProjectionBase P d) (i : Fin n) : ProjectionR P :=
  Ideal.Quotient.mk P (b.z i)

/-- Minimality over the fraction field, with a monic model over A. -/
def ProjectionMinimal (ι : ProjectionK d →+* ProjectionL P)
    (x : ProjectionR P) (F : Polynomial (ProjectionA d)) : Prop :=
  let j := algebraMap (ProjectionA d) (ProjectionK d)
  let y := algebraMap (ProjectionR P) (ProjectionL P) x
  F.Monic ∧ (F.map j).eval₂ ι y = 0 ∧
    ∀ G : Polynomial (ProjectionK d), G.eval₂ ι y = 0 → F.map j ∣ G

def projectionDelta (Q : Polynomial (ProjectionA d)) : ProjectionA d := Q.discr

/-- The power basis condition expresses both primitivity and q = [L : K].
Transverse indices use zero-based numbering. -/
structure ProjectionData (b : ProjectionBase P d) where
  inclusion : ProjectionK d →+* ProjectionL P
  inj : Function.Injective inclusion
  extendsBase : ∀ x, inclusion (algebraMap (ProjectionA d) (ProjectionK d) x) =
    algebraMap (ProjectionR P) (ProjectionL P) (projectionInclusion b x)
  q : ℕ
  positive : 0 < q
  theta : ProjectionR P
  linearForm : ∃ (c : Fin n → ℂ) (t : Rn n), Ideal.Quotient.mk P t = theta ∧
    t.val = ((fun x => ∑ i : Fin n, if d ≤ i.val then c i * b.coords x i else 0) :
      Germ (𝓝 (0 : Cn n)) ℂ)
  trivialExtension : Function.Surjective inclusion → theta = 0
  powerBasis : ∀ y : ProjectionL P, ∃! v : Fin q → ProjectionK d,
    y = ∑ j : Fin q, inclusion (v j) *
      (algebraMap (ProjectionR P) (ProjectionL P) theta) ^ j.val
  Q : Polynomial (ProjectionA d)
  minimal : ProjectionMinimal inclusion theta Q
  degreeQ : Q.natDegree = q
  specialQ : Q.map (germValue 0) = Polynomial.X ^ q
  nonzero : projectionDelta Q ≠ 0
  degreeOne : q = 1 → projectionDelta Q = 1
  B : {i : Fin n // d ≤ i.val} → Polynomial (ProjectionA d)
  degreeB : ∀ i, (B i).natDegree < q
  relation : ∀ i, projectionInclusion b (projectionDelta Q) * projectionCoordinate b i.val =
    (B i).eval₂ (projectionInclusion b) theta
  W : Fin n → Polynomial (ProjectionA d)
  minimalW : ∀ i, ProjectionMinimal inclusion (projectionCoordinate b i) (W i)
  specialW : ∀ i, (W i).map (germValue 0) = Polynomial.X ^ (W i).natDegree

namespace Expected
def AnalyticSetGermType := type_of% (@AnalyticSetGerm)
def RepresentsGermType := type_of% (@RepresentsGerm)
def GermVanishesType := type_of% (@GermVanishes)
def germVanishingIdealType := type_of% (@germVanishingIdeal)
def IsZeroGermOfType := type_of% (@IsZeroGermOf)
def IrreducibleGermType := type_of% (@IrreducibleGerm)
def GermBranchType := type_of% (@GermBranch)
def ReducedRegularAtType := type_of% (@ReducedRegularAt)
def NearbyRegularDimensionsType := type_of% (@NearbyRegularDimensions)
def GermDimensionType := type_of% (@GermDimension)
def PureGermDimensionType := type_of% (@PureGermDimension)
def ChartSetGermType := type_of% (@ChartSetGerm.{u})
def LocalDimensionType := type_of% (@LocalDimension.{u})
def PureDimensionType := type_of% (@PureDimension.{u})
def DimensionLEType := type_of% (@DimensionLE.{u})
def ProjectionAType := type_of% (@ProjectionA)
def ProjectionRType := type_of% (@ProjectionR)
def ProjectionKType := type_of% (@ProjectionK)
def ProjectionLType := type_of% (@ProjectionL)
def ProjectionBaseType := type_of% (@ProjectionBase)
def ProjectionBaseValue := @ProjectionBase
def projectionInclusionType := type_of% (@projectionInclusion)
def projectionCoordinateType := type_of% (@projectionCoordinate)
def ProjectionMinimalType := type_of% (@ProjectionMinimal)
def projectionDeltaType := type_of% (@projectionDelta)
def ProjectionDataType := type_of% (@ProjectionData)
def ProjectionDataValue := @ProjectionData
end Expected
end FourVolumes.AN05
