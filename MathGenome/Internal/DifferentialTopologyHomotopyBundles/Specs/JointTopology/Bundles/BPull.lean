import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOperations

namespace JointTopology.Bundles.BaseChange
open Specs.Geo0702.Core.Principal
universe u

def charts : Prop :=
  ∀ {X Y E I : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    {F : I → Type u} [∀ i, TopologicalSpace (F i)] (B : LocalBundle F X E) (f : C(Y, X)),
    ∃ A : LocalBundle F Y (BundlePullbackTotal B.proj f),
      A.proj = bundlePullbackProj B.proj f ∧ A.index = B.index ∘ f ∧
      ∀ i, ∀ c ∈ B.charts i, ∃ d ∈ A.charts i, d.baseSet = f ⁻¹' c.baseSet ∧
        ∀ z : A.proj ⁻¹' d.baseSet, ∀ h : B.proj z.val.val.2 ∈ c.baseSet,
          (d.trivialization z).2 = (c.trivialization ⟨z.val.val.2, h⟩).2

def products : Prop :=
  ∀ {X E D I J : Type u} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace D]
    {F : I → Type u} {H : J → Type u} [∀ i, TopologicalSpace (F i)]
    [∀ j, TopologicalSpace (H j)] (B : LocalBundle F X E) (C : LocalBundle H X D),
    ∃ A : LocalBundle (fun ij : I × J => F ij.1 × H ij.2) X (FiberProductTotal B.proj C.proj),
      A.proj = fiberProductProj B.proj C.proj ∧ A.index = (fun x => (B.index x, C.index x)) ∧
      ∀ i j, ∀ c ∈ B.charts i, ∀ d ∈ C.charts j, ∃ e ∈ A.charts (i,j),
        e.baseSet = c.baseSet ∩ d.baseSet ∧ ∀ z : A.proj ⁻¹' e.baseSet,
        ∀ h : B.proj z.val.val.1 ∈ c.baseSet, ∀ k : C.proj z.val.val.2 ∈ d.baseSet,
          (e.trivialization z).2 =
            ((c.trivialization ⟨z.val.val.1,h⟩).2, (d.trivialization ⟨z.val.val.2,k⟩).2)

def universal : Prop :=
  ∀ {X Y E Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [TopologicalSpace Z] (π : E → X) (f : Y → X) (a : C(Z,Y)) (b : C(Z,E)),
    (∀ z, f (a z) = π (b z)) → ∃! l : C(Z, BundlePullbackTotal π f),
      ∀ z, bundlePullbackProj π f (l z) = a z ∧ bundlePullbackMap π f (l z) = b z

/-- Map between pullbacks induced by a commutative diagram of cospans. -/
def induced : Prop :=
  ∀ {X Y E X' Y' D : Type u} [TopologicalSpace Y] [TopologicalSpace E]
    [TopologicalSpace Y'] [TopologicalSpace D] (π : E → X) (σ : D → X')
    (f : Y → X) (g : Y' → X') (a : C(Y,Y')) (b : C(E,D)) (k : X → X'),
    (∀ y, g (a y) = k (f y)) → (∀ e, σ (b e) = k (π e)) →
      ∃ l : C(BundlePullbackTotal π f, BundlePullbackTotal σ g),
        ∀ z, (l z).val = (a z.val.1, b z.val.2)

def identity : Prop :=
  ∀ {X Y E : Type u} (π : E → X) (f : Y → X)
    (l : BundlePullbackTotal π f → BundlePullbackTotal π f),
    (∀ z, (l z).val = (z.val.1, z.val.2)) → l = id

def composition : Prop :=
  ∀ {X Y E X' Y' D X'' Y'' T : Type u}
    (π : E → X) (σ : D → X') (τ : T → X'') (f : Y → X) (g : Y' → X') (h : Y'' → X'')
    (a : Y → Y') (b : E → D) (c : Y' → Y'') (d : D → T)
    (l : BundlePullbackTotal π f → BundlePullbackTotal σ g)
    (m : BundlePullbackTotal σ g → BundlePullbackTotal τ h)
    (n : BundlePullbackTotal π f → BundlePullbackTotal τ h),
    (∀ z, (l z).val = (a z.val.1, b z.val.2)) →
    (∀ z, (m z).val = (c z.val.1, d z.val.2)) →
    (∀ z, (n z).val = (c (a z.val.1), d (b z.val.2))) → m ∘ l = n

def successive : Prop :=
  ∀ {X Y E Z : Type u} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace Z]
    (π : E → X) (f : Y → X) (g : C(Z,Y)),
    ∃ e : BundlePullbackTotal (bundlePullbackProj π f) g ≃ₜ BundlePullbackTotal π (f ∘ g),
      ∀ z, (e z).val = (z.val.1, z.val.2.val.2)

def productIso : Prop :=
  ∀ {X Y E D : Type u} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace D]
    (π : E → X) (σ : D → X) (f : Y → X),
    ∃ e : BundlePullbackTotal (fiberProductProj π σ) f ≃ₜ
      FiberProductTotal (bundlePullbackProj π f) (bundlePullbackProj σ f),
      ∀ z, (e z).val.1.val = (z.val.1,z.val.2.val.1) ∧
        (e z).val.2.val = (z.val.1,z.val.2.val.2)

def principal : Prop :=
  ∀ {G X Y E X' Y' D : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace D]
    (B : PrincipalBundle G X E) (P : PrincipalBundle G X' D)
    (f : C(Y,X)) (g : C(Y',X')) (a : C(Y,Y')) (k : C(X,X')) (b : PrincipalMap B P k),
    (∀ y, g (a y) = k (f y)) →
      ∃ l : PrincipalMap (pullback B f f.continuous) (pullback P g g.continuous) a,
        ∀ z, (l.toFun z).val = (a z.val.1, b.toFun z.val.2)

def principalSuccessive : Prop :=
  ∀ {G X Y E Z : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace Z]
    (B : PrincipalBundle G X E) (f : C(Y,X)) (g : C(Z,Y)),
    ∃ e : PrincipalIso (pullback (pullback B f f.continuous) g g.continuous)
      (pullback B (f ∘ g) (f.continuous.comp g.continuous)),
      ∀ z, (e.toHomeomorph z).val = (z.val.1,z.val.2.val.2)

def projections : Prop :=
  ∀ {X Y E : Type u} [TopologicalSpace Y] [TopologicalSpace E] (π : E → X) (f : Y → X),
    Continuous (bundlePullbackProj π f) ∧ Continuous (bundlePullbackMap π f) ∧
    ∀ z, f (bundlePullbackProj π f z) = π (bundlePullbackMap π f z)

end JointTopology.Bundles.BaseChange
