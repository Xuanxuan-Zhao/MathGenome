import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoinChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDisjoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChange

namespace JointTopology.Bundles.Classification
open Specs.Geo0702.Core.Principal
universe u

/-- The bijection on representatives, with the explicit classifying lift. -/
def classificationType : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (U : PrincipalBundle G (BG G) (EG G)), U.proj = EG.proj → U.action = EG.action G →
    NumerablePrincipal U →
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
    (∀ f : C(X,BG G), NumerablePrincipal (pullback U f f.continuous)) ∧
    (∀ f g : C(X,BG G), f.Homotopic g ↔
      Nonempty (PrincipalIso (pullback U f f.continuous) (pullback U g g.continuous))) ∧
    (∀ {P : Type u} [TopologicalSpace P] (B : PrincipalBundle G X P),
      NumerablePrincipal B →
      ∃ (f : C(X,BG G)) (a : PrincipalMap B U f)
        (e : PrincipalIso B (pullback U f f.continuous))
        (c : ℕ → PrincipalChart B.proj B.action) (ρ : PartitionOfUnity ℕ X Set.univ),
        ρ.IsSubordinate (fun n => (c n).baseSet) ∧
        (∀ p, (e.toHomeomorph p).val = (B.proj p,a.toFun p)) ∧
        ∀ p i, (a.toFun p).weight i = ρ i.natPred (B.proj p) ∧
          ∀ h : 0 < (a.toFun p).weight i, ∃ k : B.proj p ∈ (c i.natPred).baseSet,
            (a.toFun p).label i h = ((c i.natPred).trivialization ⟨p,k⟩).2) ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (f : C(X,BG G)) (g : C(Y,X)),
      Nonempty (PrincipalIso (pullback (pullback U f f.continuous) g g.continuous)
        (pullback U (f.comp g) (f.comp g).continuous))

def changeType : Prop :=
  ∀ {G H X P : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace P]
    (U : PrincipalBundle G (BG G) (EG G)) (V : PrincipalBundle H (BG H) (EG H)),
    U.proj = EG.proj → U.action = EG.action G →
    V.proj = EG.proj → V.action = EG.action H →
    ∀ (φ : ContinuousMonoidHom G H) (B : PrincipalBundle G X P)
      (A : Change.Extension B φ.toMonoidHom) (f : C(X,BG G)) (a : PrincipalMap B U f),
    let g := (BG.map φ).comp f
    ∃ e : PrincipalIso A.bundle (pullback V g g.continuous),
      ∀ p h, (e.toHomeomorph (Change.mk B φ.toMonoidHom p h)).val =
        (B.proj p, (EG.action H).act (EG.map φ (a.toFun p)) h)
end JointTopology.Bundles.Classification
