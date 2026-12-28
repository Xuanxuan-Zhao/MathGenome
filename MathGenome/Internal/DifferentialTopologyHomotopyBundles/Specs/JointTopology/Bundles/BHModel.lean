import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClassify

noncomputable section
namespace JointTopology.Bundles.BHModel
open Specs.Geo0702.Core.Principal SmoothManifolds.ModelData Reduction
universe u

def geometryType : Prop :=
  ∀ {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    (S : Manifold n .euclidean G), LieStructure S →
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (U : PrincipalBundle G (BG G) (EG G)), U.proj = EG.proj →
    U.action = EG.action G → NumerablePrincipal U →
    T2Space (Space U H) ∧
    (∃ B : OrdinaryBundle (G ⧸ H) (BG G) (Space U H),
      B.proj = proj U H ∧ NumerableBundle B) ∧
    ∃ D : PrincipalBundle H (Space U H) (EG G),
      D.proj = Quotient.mk (orbits U H) ∧
      (∀ p h, D.action.act p h = U.action.act p h.val) ∧ NumerablePrincipal D

def modelType : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    (H : Subgroup G) (U : PrincipalBundle G (BG G) (EG G)),
    U.proj = EG.proj → U.action = EG.action G →
    ∀ (D : PrincipalBundle H (Space U H) (EG G)),
    D.proj = Quotient.mk (orbits U H) →
    (∀ p h, D.action.act p h = U.action.act p h.val) →
    NumerablePrincipal D → T2Space (Space U H) →
    let φ : ContinuousMonoidHom H G := ⟨H.subtype,continuous_subtype_val⟩
    ∃ (r : C(Space U H,BG G)) (i : C(BG H,Space U H)) (j : C(Space U H,BG H)),
      ⇑r = proj U H ∧
      (∀ p, i (EG.proj p) = D.proj (EG.map φ p)) ∧
      r.comp i = BG.map φ ∧
      (j.comp i).Homotopic (ContinuousMap.id _) ∧
      (i.comp j).Homotopic (ContinuousMap.id _) ∧
      ((BG.map φ).comp j).Homotopic r ∧
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
      (∀ (V : PrincipalBundle H (BG H) (EG H)), V.proj = EG.proj → V.action = EG.action H →
        ∀ f : C(X,BG H), Nonempty (PrincipalIso (pullback V f f.continuous)
          (pullback D (i.comp f) (i.comp f).continuous))) ∧
      (∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (f : C(X,Space U H)) (g : C(Y,X)),
        Nonempty (PrincipalIso (pullback (pullback D f f.continuous) g g.continuous)
          (pullback D (f.comp g) (f.comp g).continuous))) ∧
      (∀ f : C(X,Space U H), NumerablePrincipal (pullback D f f.continuous)) ∧
      (∀ f g : C(X,Space U H), f.Homotopic g ↔
        Nonempty (PrincipalIso (pullback D f f.continuous) (pullback D g g.continuous))) ∧
      (∀ {P : Type u} [TopologicalSpace P] (B : PrincipalBundle H X P),
        NumerablePrincipal B →
        ∃ (f : C(X,Space U H)) (_a : PrincipalMap B D f),
          Nonempty (PrincipalIso B (pullback D f f.continuous))) ∧
      ∀ {P : Type u} [TopologicalSpace P] (B : PrincipalBundle H X P)
        (f : C(X,Space U H)) (a : PrincipalMap B D f) (A : Change.Extension B H.subtype),
        ∃ e : PrincipalIso A.bundle (pullback U (r.comp f) (r.comp f).continuous),
          ∀ p g, (e.toHomeomorph (Change.mk B H.subtype p g)).val =
            (B.proj p,U.action.act (a.toFun p) g)

end JointTopology.Bundles.BHModel
