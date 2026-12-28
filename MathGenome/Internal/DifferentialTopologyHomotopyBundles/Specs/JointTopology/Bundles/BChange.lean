import Mathlib.Algebra.Group.PUnit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumerable

noncomputable section
namespace JointTopology.Bundles.Change
open Specs.Geo0702.Core.Principal Set
universe u
variable {G H K X Y P Q : Type u} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]

def left (φ : G →* H) : G →* Equiv.Perm H where
  toFun g := Equiv.mulLeft (φ g)
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp

abbrev Total (B : PrincipalBundle G X P) (φ : G →* H) := AssociatedTotal B (left φ)
abbrev mk (B : PrincipalBundle G X P) (φ : G →* H) := associatedMk B (left φ)

structure Extension (B : PrincipalBundle G X P) (φ : G →* H) where
  bundle : PrincipalBundle H X (Total B φ)
  proj : ∀ p h, bundle.proj (mk B φ p h) = B.proj p
  act : ∀ p h k, bundle.action.act (mk B φ p h) k = mk B φ p (h*k)
  charts : ∀ c : PrincipalChart B.proj B.action,
    ∃ d : PrincipalChart bundle.proj bundle.action, d.baseSet = c.baseSet

structure Pair (B : PrincipalBundle G X P) (D : PrincipalBundle H Y Q) where
  bundle : PrincipalBundle (G × H) (X × Y) (P × Q)
  proj : ∀ z, bundle.proj z = (B.proj z.1, D.proj z.2)
  act : ∀ z g, bundle.action.act z g = (B.action.act z.1 g.1, D.action.act z.2 g.2)
  charts : ∀ (c : PrincipalChart B.proj B.action) (d : PrincipalChart D.proj D.action),
    ∃ e : PrincipalChart bundle.proj bundle.action, e.baseSet = c.baseSet ×ˢ d.baseSet

def Iterate (B : PrincipalBundle G X P) : ℕ → ∀ {H Y Q : Type u} [Group H]
    [TopologicalSpace H] [TopologicalSpace Y] [TopologicalSpace Q],
    PrincipalBundle H Y Q → Prop
  | 0, _, _, _, _, _, _, _, D => NumerablePrincipal D
  | n+1, _, _, _, _, _, _, _, D => ∃ A : Pair B D,
      NumerablePrincipal A.bundle ∧ Iterate B n A.bundle

namespace Expected
def extension : Prop :=
  ∀ {G H X P : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [TopologicalSpace X] [TopologicalSpace P]
    (B : PrincipalBundle G X P) (φ : G →* H), Continuous φ → Nonempty (Extension B φ)

def identify : Prop :=
  ∀ {G H X Y P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    (B : PrincipalBundle G X P) (φ : G →* H) (A : Extension B φ)
    (D : PrincipalBundle H Y Q) (f : C(X,Y)) (a : C(P,Q)),
    (∀ p, D.proj (a p) = f (B.proj p)) →
    (∀ p g, a (B.action.act p g) = D.action.act (a p) (φ g)) →
    ∃ e : PrincipalIso A.bundle (pullback D f f.continuous),
      ∀ p h, (e.toHomeomorph (mk B φ p h)).val = (B.proj p, D.action.act (a p) h)

def natural : Prop :=
  ∀ {G H X Y P : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    (B : PrincipalBundle G X P) (φ : G →* H) (A : Extension B φ)
    (f : C(Y,X)) (D : Extension (pullback B f f.continuous) φ),
    ∃ e : PrincipalIso D.bundle (pullback A.bundle f f.continuous),
      ∀ p h, (e.toHomeomorph (mk _ φ p h)).val = (p.val.1, mk B φ p.val.2 h)

def compose : Prop :=
  ∀ {G H K X P : Type u} [Group G] [Group H] [Group K] [TopologicalSpace G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace P]
    (B : PrincipalBundle G X P) (φ : G →* H) (ψ : H →* K), Continuous ψ →
    ∀ (A : Extension B φ) (D : Extension A.bundle ψ) (E : Extension B (ψ.comp φ)),
    ∃ e : PrincipalIso D.bundle E.bundle, ∀ p h k,
      e.toHomeomorph (mk _ ψ (mk B φ p h) k) = mk B (ψ.comp φ) p (ψ h * k)

def product : Prop :=
  ∀ {G H X Y P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    (B : PrincipalBundle G X P) (D : PrincipalBundle H Y Q), Nonempty (Pair B D)

def weights : Prop :=
  ∀ {X Y ι κ : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (ρ : PartitionOfUnity ι X univ) (σ : PartitionOfUnity κ Y univ),
    ∃ τ : PartitionOfUnity (ι × κ) (X × Y) univ,
      τ.IsSubordinate (fun p => tsupport (ρ p.1) ×ˢ tsupport (σ p.2)) ∧
      ∀ i j x y, τ (i,j) (x,y) = ρ i x * σ j y

def numerable : Prop :=
  ∀ {G H X Y P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    (B : PrincipalBundle G X P) (D : PrincipalBundle H Y Q),
    NumerablePrincipal B → NumerablePrincipal D → ∀ A : Pair B D, NumerablePrincipal A.bundle

def preserve : Prop :=
  ∀ {G H X P : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace P] (B : PrincipalBundle G X P) (φ : G →* H)
    (A : Extension B φ), NumerablePrincipal B → NumerablePrincipal A.bundle

def pull : Prop :=
  ∀ {G X Y P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace P] (B : PrincipalBundle G X P) (f : C(Y,X)),
    NumerablePrincipal B → NumerablePrincipal (pullback B f f.continuous)

def fiberwise : Prop :=
  ∀ {G H X P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
    (B : PrincipalBundle G X P) (D : PrincipalBundle H X Q) (A : Pair B D),
    let E := pullback A.bundle (fun x => (x,x)) (continuous_id.prodMk continuous_id)
    (∀ (c : PrincipalChart B.proj B.action) (d : PrincipalChart D.proj D.action),
      ∃ e : PrincipalChart E.proj E.action, e.baseSet = c.baseSet ∩ d.baseSet) ∧
    (NumerablePrincipal B → NumerablePrincipal D → NumerablePrincipal E)

def powers : Prop :=
  ∀ {G X P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] (B : PrincipalBundle G X P), NumerablePrincipal B →
    ∀ n, Iterate B n B

def emptyProduct : Prop :=
  ∃ B : PrincipalBundle PUnit.{u+1} PUnit.{u+1} PUnit.{u+1}, NumerablePrincipal B

def fiberwisePull : Prop :=
  ∀ {G H X Y P Q : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    (B : PrincipalBundle G X P) (D : PrincipalBundle H X Q) (A : Pair B D)
    (f : C(Y,X)) (R : Pair (pullback B f f.continuous) (pullback D f f.continuous)),
    let E := pullback A.bundle (fun x => (x,x)) (continuous_id.prodMk continuous_id)
    let F := pullback R.bundle (fun y => (y,y)) (continuous_id.prodMk continuous_id)
    ∃ e : PrincipalIso F (pullback E f f.continuous), ∀ z,
      (e.toHomeomorph z).val.1 = z.val.1 ∧
      (e.toHomeomorph z).val.2.val.2 = (z.val.2.1.val.2,z.val.2.2.val.2)
end Expected
end JointTopology.Bundles.Change
