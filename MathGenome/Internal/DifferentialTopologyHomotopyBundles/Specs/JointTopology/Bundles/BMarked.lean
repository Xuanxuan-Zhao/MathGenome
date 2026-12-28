import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChange

noncomputable section
namespace JointTopology.Bundles.Marked
open Specs.Geo0702.Core.Principal
universe u v
variable {H G X P : Type u} [Group H] [Group G]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace P]

/-- The identification is part of the data, even when several identifications exist. -/
structure Lift (φ : H →* G) (B : PrincipalBundle G X P) where
  continuous : Continuous φ
  source : PrincipalObject H X
  extended : Change.Extension source.bundle φ
  marking : PrincipalIso extended.bundle B

variable {φ : H →* G} {B : PrincipalBundle G X P}

/-- Commutation on representatives [q,g] of the extended bundle. -/
structure LiftIso (Q R : Lift φ B) where
  iso : PrincipalIso Q.source.bundle R.source.bundle
  commutes : ∀ q g,
    R.marking.toHomeomorph (Change.mk R.source.bundle φ (iso.toHomeomorph q) g) =
    Q.marking.toHomeomorph (Change.mk Q.source.bundle φ q g)

def LiftClasses (φ : H →* G) (B : PrincipalBundle G X P) :=
  Quot (fun Q R : Lift φ B => Nonempty (LiftIso Q R))

variable {E : Type u} [TopologicalSpace E] (Q : Lift φ B) (L : PrincipalBundle φ.ker X E)

abbrev TwistPairs :=
  {z : Q.source.total × E // Q.source.bundle.proj z.1 = L.proj z.2}

/-- Generating identifications (qa,l) ∼ (q,la) for right actions. -/
def TwistRel (s t : TwistPairs Q L) : Prop :=
  ∃ a : φ.ker, s.val.1 = Q.source.bundle.action.act t.val.1 a.val ∧
    t.val.2 = L.action.act s.val.2 a

abbrev TwistTotal := Quot (TwistRel Q L)

def twistMk (z : TwistPairs Q L) : TwistTotal Q L := Quot.mk _ z

/-- A realization of the quotient with the action on the first factor and
the marking induced from Q. Existence for central extensions is separate. -/
structure TwistIso (R : Lift φ B) where
  identify : TwistTotal Q L ≃ₜ R.source.total
  over_base : ∀ z, R.source.bundle.proj (identify (twistMk Q L z)) =
    Q.source.bundle.proj z.val.1
  equivariant : ∀ z h,
    R.source.bundle.action.act (identify (twistMk Q L z)) h =
    identify (twistMk Q L ⟨(Q.source.bundle.action.act z.val.1 h, z.val.2),
      (Q.source.bundle.proj_act _ _).trans z.property⟩)
  commutes : ∀ z g,
    R.marking.toHomeomorph (Change.mk R.source.bundle φ (identify (twistMk Q L z)) g) =
    Q.marking.toHomeomorph (Change.mk Q.source.bundle φ z.val.1 g)

/-- Unique transport includes both freeness and transitivity. -/
def IsTorsor (A : Type u) (S : Type v) [CommGroup A] [MulAction A S] : Prop :=
  Nonempty S ∧ ∀ x y : S, ∃! a : A, a • x = y

def IsAddTorsor (A : Type u) (S : Type v) [AddCommGroup A] [AddAction A S] : Prop :=
  Nonempty S ∧ ∀ x y : S, ∃! a : A, a +ᵥ x = y

namespace Expected
abbrev LiftType := type_of% @Lift
abbrev LiftValue : LiftType := @Lift
abbrev LiftIsoType := type_of% @LiftIso
abbrev LiftIsoValue : LiftIsoType := @LiftIso
abbrev LiftClassesType := type_of% @LiftClasses
abbrev LiftClassesValue : LiftClassesType := @LiftClasses
abbrev TwistPairsType := type_of% @TwistPairs
abbrev TwistPairsValue : TwistPairsType := @TwistPairs
abbrev TwistRelType := type_of% @TwistRel
abbrev TwistRelValue : TwistRelType := @TwistRel
abbrev TwistTotalType := type_of% @TwistTotal
abbrev TwistTotalValue : TwistTotalType := @TwistTotal
abbrev twistMkType := type_of% @twistMk
abbrev twistMkValue : twistMkType := @twistMk
abbrev TwistIsoType := type_of% @TwistIso
abbrev TwistIsoValue : TwistIsoType := @TwistIso
abbrev IsTorsorType := type_of% @IsTorsor
abbrev IsTorsorValue : IsTorsorType := @IsTorsor
abbrev IsAddTorsorType := type_of% @IsAddTorsor
abbrev IsAddTorsorValue : IsAddTorsorType := @IsAddTorsor
end Expected
end JointTopology.Bundles.Marked
