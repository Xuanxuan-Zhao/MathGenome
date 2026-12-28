import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMarked

noncomputable section
namespace JointTopology.Bundles.Marked
open Specs.Geo0702.Core.Principal
universe u
variable {H G X P : Type u} [Group H] [Group G]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace P]
  {φ : H →* G} {B : PrincipalBundle G X P}

structure Central (φ : H →* G) : Prop where
  commute : ∀ (a : φ.ker) (h : H), a.val * h = h * a.val
  localSections : ∀ g : G, ∃ U : Set G, IsOpen U ∧ g ∈ U ∧
    ∃ s : C(U,H), ∀ z, φ (s z) = z.val

def mark (Q : Lift φ B) (q : Q.source.total) :=
  Q.marking.toHomeomorph (Change.mk Q.source.bundle φ q 1)

abbrev Matched (Q R : Lift φ B) :=
  {z : Q.source.total × R.source.total // mark Q z.1 = mark R z.2}

def diagonal (Q R : Lift φ B) (z w : Matched Q R) : Prop :=
  ∃ h : H, w.val.1 = Q.source.bundle.action.act z.val.1 h ∧
    w.val.2 = R.source.bundle.action.act z.val.2 h

abbrev Diff (Q R : Lift φ B) := Quot (diagonal Q R)
def pair (Q R : Lift φ B) (z : Matched Q R) : Diff Q R := Quot.mk _ z

structure Difference (Q R : Lift φ B) where
  bundle : PrincipalBundle φ.ker X (Diff Q R)
  proj : ∀ z, bundle.proj (pair Q R z) = Q.source.bundle.proj z.val.1
  act : ∀ z (a : φ.ker), ∃ h, bundle.action.act (pair Q R z) a =
    pair Q R ⟨(z.val.1,R.source.bundle.action.act z.val.2 a.val),h⟩

abbrev cls (Q : Lift φ B) : LiftClasses φ B := Quot.mk _ Q
abbrev pc {K : Type u} [Group K] [TopologicalSpace K] (L : PrincipalObject K X) :
    PrincipalClasses K X := Quot.mk _ L

/-- A continuous fiberwise pairing equivariant in each factor presents the
contracted product of two abelian torsors. -/
def Tensor {K : Type u} [Group K] [TopologicalSpace K]
    (L M N : PrincipalObject K X) : Prop :=
  ∃ f : C(FiberProductTotal L.bundle.proj M.bundle.proj,N.total),
    (∀ z, N.bundle.proj (f z) = L.bundle.proj z.val.1) ∧
    ∀ z a,
      f ⟨(L.bundle.action.act z.val.1 a,z.val.2),
        (L.bundle.proj_act _ _).trans z.property⟩ = N.bundle.action.act (f z) a ∧
      f ⟨(z.val.1,M.bundle.action.act z.val.2 a),
        z.property.trans (M.bundle.proj_act _ _).symm⟩ = N.bundle.action.act (f z) a

namespace Expected
def difference : Prop :=
  ∀ {H G X P : Type u} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace P]
    {φ : H →* G} {B : PrincipalBundle G X P}, Central φ →
    ∀ Q R : Lift φ B, ∃ D : Difference Q R, ∃ e : TwistIso Q D.bundle R,
      ∀ z : Matched Q R, ∀ h,
        e.identify (twistMk Q D.bundle ⟨(z.val.1,pair Q R z),h⟩) = z.val.2

def recover : Prop :=
  ∀ {H G X P : Type u} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace P]
    {φ : H →* G} {B : PrincipalBundle G X P}, Central φ →
    ∀ (Q : Lift φ B) (L : PrincipalObject φ.ker X),
    (∃ R, Nonempty (TwistIso Q L.bundle R)) ∧
    ∀ (R : Lift φ B) (e : TwistIso Q L.bundle R) (D : Difference Q R),
      ∃ i : PrincipalIso L.bundle D.bundle, ∀ z : TwistPairs Q L.bundle, ∃ h,
        i.toHomeomorph z.val.2 =
          pair Q R ⟨(z.val.1,e.identify (twistMk Q L.bundle z)),h⟩

def torsor : Prop :=
  ∀ {H G X P : Type u} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace P]
    {φ : H →* G} {B : PrincipalBundle G X P}, Central φ → Nonempty (Lift φ B) →
    ∃ _ : CommGroup (PrincipalClasses φ.ker X),
    ∃ _ : MulAction (PrincipalClasses φ.ker X) (LiftClasses φ B),
      IsTorsor (PrincipalClasses φ.ker X) (LiftClasses φ B) ∧
      (∀ (L M N : PrincipalObject φ.ker X), Tensor L M N ↔ pc L * pc M = pc N) ∧
      ∀ (Q R : Lift φ B) (L : PrincipalObject φ.ker X),
        Nonempty (TwistIso Q L.bundle R) ↔ pc L • cls Q = cls R
end Expected
end JointTopology.Bundles.Marked
