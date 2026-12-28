import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_1

noncomputable section
namespace JointTopology.Bundles.FrameEquivalence
open Frames Specs.Geo0702.Core.Principal
variable {K G X Y P Q : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] {n : ℕ}

def standardPerm (ρ : G →* GeneralLinear K n) : G →* Equiv.Perm (Std K n) where
  toFun g := (ρ g).toEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def form {V : VBundle K X} (m : Option V.Metric) (x : X) (u v : V.E x) : K :=
  match m with
  | none => 0
  | some b => b.inner x u v

def standardForm (b : Bool) (u v : Std K n) : K := if b then pairing u v else 0

/-- A joint presentation of a vector bundle and a principal bundle.
The vectors in the fiber over x are parametrized by each p over x. -/
structure Link (ρ : G →* GeneralLinear K n) (B : PrincipalBundle G X P)
    (V : VBundle K X) (m : Option V.Metric) where
  rank : V.rank = n
  ev : P → Std K n → V.Total
  cont : Continuous (Function.uncurry ev)
  act : ∀ p g v, ev (B.action.act p g) v = ev p (ρ g v)
  linear : ∀ x p, B.proj p = x → ∃ a : Std K n ≃ₗ[K] V.E x,
    (∀ v, ev p v = ⟨x,a v⟩) ∧ ∀ v w, form m x (a v) (a w) = standardForm m.isSome v w

structure VIso {V W : VBundle K X} (m : Option V.Metric) (l : Option W.Metric)
    extends V.Iso W where
  preserves : ∀ x v w, form l x (equiv x v) (equiv x w) = form m x v w

def VIso.map {V W : VBundle K X} {m : Option V.Metric} {l : Option W.Metric}
    (e : VIso m l) (z : V.Total) : W.Total := ⟨z.1,e.equiv z.1 z.2⟩

def Correspondence (ρ : G →* GeneralLinear K n) (b : Bool) : Prop :=
  (∀ {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    (B : PrincipalBundle G X P), ∃ (V : VBundle K X) (m : Option V.Metric),
      m.isSome = b ∧ Nonempty (Link ρ B V m)) ∧
  ∀ {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {B : PrincipalBundle G X P} {V : VBundle K X} {m : Option V.Metric},
    m.isSome = b → ∀ L : Link ρ B V m,
    (∃ e : AssociatedTotal B (standardPerm ρ) ≃ₜ V.Total,
       ∀ p v, e (associatedMk B (standardPerm ρ) p v) = L.ev p v) ∧
    (∀ {Q : Type} [TopologicalSpace Q] {D : PrincipalBundle G X Q}
      {W : VBundle K X} {l : Option W.Metric}, l.isSome = b → ∀ J : Link ρ D W l,
      ∃ E : PrincipalIso B D ≃ VIso m l, ∀ i p v,
        (E i).map (L.ev p v) = J.ev (i.toHomeomorph p) v) ∧
    (∀ {Y : Type} [TopologicalSpace Y] (f : C(Y,X)),
      ∃ l : Option (V.pullback f).Metric, l.isSome = b ∧
        (∀ y u v, form l y u v = form m (f y) u v) ∧
        ∃ J : Link ρ (pullback B f f.continuous) (V.pullback f) l,
          ∀ p v, (⟨f (J.ev p v).1,(J.ev p v).2⟩ : V.Total) = L.ev p.val.2 v)

def statement : Prop :=
  ∀ (K : Type) [RCLike K],
    (∀ n : ℕ, Correspondence (MonoidHom.id (GeneralLinear K n)) false ∧
      Correspondence (isometryGroup K n).subtype true) ∧
    ∀ {X : Type} [TopologicalSpace X] (V : VBundle K X),
    (∃ B : PrincipalBundle (GeneralLinear K V.rank) X (Frame V),
      B.proj = Frame.base ∧ B.action.act = right V ∧
      ∃ L : Link (MonoidHom.id _) B V none, ∀ p v, L.ev p v = ⟨p.base,p.iso v⟩) ∧
    ∀ m : V.Metric, ∃ B : PrincipalBundle (isometryGroup K V.rank) X (OrthoFrame V m),
      B.proj = (fun p => p.val.base) ∧ B.action.act = orthoRight V m ∧
      ∃ L : Link (isometryGroup K V.rank).subtype B V (some m),
        ∀ p v, L.ev p v = ⟨p.val.base,p.val.iso v⟩

end JointTopology.Bundles.FrameEquivalence
