import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology

/-! Finite jets for the boundaryless chapter. The set-theoretic definitions work
uniformly for either model kind, so no choice of Euclidean atlas is required. -/
namespace JointTopology
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.MapData
noncomputable section
universe u v

def symmetricTerm (m n k : ℕ) : Submodule ℝ (Euclidean m [×k]→L[ℝ] Euclidean n) where
  carrier := {A | ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → Euclidean m), A (w ∘ σ) = A w}
  zero_mem' := by intro σ w; rfl
  add_mem' := by
    intro A B hA hB σ w
    exact congrArg₂ (· + ·) (hA σ w) (hB σ w)
  smul_mem' := by
    intro t A hA σ w
    exact congrArg (t • ·) (hA σ w)

/-- Source, value and all positive orders. At order zero the last factor is a singleton. -/
abbrev JetCoordinates (m n r : ℕ) : Type :=
  Euclidean m × Euclidean n × ((i : Fin r) → ↥(symmetricTerm m n (i.val + 1)))

def OrderedConfig (M : Type u) (q : ℕ) : Type u :=
  {x : Fin q → M // Function.Injective x}

variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {r : ℕ} {q : ℕ}

/-- Only the behavior near x is constrained. A local map can be filled in elsewhere with its value at x. -/
def GermRep (S : Manifold m a M) (T : Manifold n b N) (x : M) : Type (max u v) :=
  {f : M → N // ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f x}

/-- Test every valid chart pair. The value is the order-zero condition. -/
def jetSetoid (S : Manifold m a M) (T : Manifold n b N) (r : ℕ) (x : M) : Setoid (GermRep S T x) where
  r f g := f.val x = g.val x ∧
    ∀ c ∈ S.smoothStructure.val, ∀ d ∈ T.smoothStructure.val,
      x ∈ c.source → f.val x ∈ d.source → ∀ i : Fin r,
        chartDerivative c d f.val x (i.val + 1) = chartDerivative c d g.val x (i.val + 1)
  iseqv := by
    constructor
    · exact fun f => ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩
    · intro f g h
      exact ⟨h.1.symm, fun c hc d hd hx hy i =>
        (h.2 c hc d hd hx (h.1.symm ▸ hy) i).symm⟩
    · intro f g l h k
      exact ⟨h.1.trans k.1, fun c hc d hd hx hy i =>
        (h.2 c hc d hd hx hy i).trans (k.2 c hc d hd hx (h.1 ▸ hy) i)⟩

def Jet (S : Manifold m a M) (T : Manifold n b N) (r : ℕ) : Type (max u v) :=
  Σ x : M, Quotient (jetSetoid S T r x)

def jetSource (z : Jet S T r) : M :=
  z.1

def jetTarget (z : Jet S T r) : N :=
  Quotient.lift (s := jetSetoid S T r z.1) (fun f : GermRep S T z.1 => f.val z.1) (fun _ _ h => h.1) z.2

/-- Graph of the chart in symmetric coordinates, testing every representative. -/
def HasJetCoordinates (c : ModelChart m a M) (d : ModelChart n b N)
    (z : Jet S T r) (p : JetCoordinates m n r) : Prop :=
  c ∈ S.smoothStructure.val ∧ d ∈ T.smoothStructure.val ∧
    z.1 ∈ c.source ∧ jetTarget z ∈ d.source ∧
    p.1 = (c z.1).val ∧ p.2.1 = (d (jetTarget z)).val ∧
    ∀ f : GermRep S T z.1, Quotient.mk (jetSetoid S T r z.1) f = z.2 →
      ∀ i : Fin r, (p.2.2 i).val = chartDerivative c d f.val z.1 (i.val + 1)

def jetExtension (r : ℕ) (f : SmoothMaps S T) (x : M) : Jet S T r :=
  ⟨x, Quotient.mk (jetSetoid S T r x) ⟨f.val, f.property x⟩⟩

def MultiJet (S : Manifold m a M) (T : Manifold n b N) (r q : ℕ) : Type (max u v) :=
  {z : Fin q → Jet S T r // Function.Injective (fun i => jetSource (z i))}

def multiJetSource (z : MultiJet S T r q) : OrderedConfig M q :=
  ⟨fun i => jetSource (z.val i), z.property⟩

def multiJetExtension (r q : ℕ) (f : SmoothMaps S T) (x : OrderedConfig M q) : MultiJet S T r q :=
  ⟨fun i => jetExtension r f (x.val i), x.property⟩

namespace JetContracts

def symmetricTermType :=
  ∀ (m n k : ℕ), Submodule ℝ (Euclidean m [×k]→L[ℝ] Euclidean n)

def symmetricTermValue : symmetricTermType := @symmetricTerm

def JetCoordinatesType :=
  ∀ (m n r : ℕ), Type

def JetCoordinatesValue : JetCoordinatesType := @JetCoordinates

def OrderedConfigType :=
  ∀ (M : Type u) (q : ℕ), Type u

def OrderedConfigValue : OrderedConfigType := @OrderedConfig

def GermRepType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (x : M), Type (max u v)

def GermRepValue : GermRepType := @GermRep

def jetSetoidType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (r : ℕ) (x : M), Setoid (GermRep S T x)

def jetSetoidValue : jetSetoidType := @jetSetoid

def JetType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (r : ℕ), Type (max u v)

def JetValue : JetType := @Jet

def jetSourceType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {r : ℕ}
    (z : Jet S T r), M

def jetSourceValue : jetSourceType := @jetSource

def jetTargetType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {r : ℕ}
    (z : Jet S T r), N

def jetTargetValue : jetTargetType := @jetTarget

def HasJetCoordinatesType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {r : ℕ}
    (c : ModelChart m a M) (d : ModelChart n b N)
    (z : Jet S T r) (p : JetCoordinates m n r), Prop

def HasJetCoordinatesValue : HasJetCoordinatesType := @HasJetCoordinates

def jetExtensionType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}
    (r : ℕ) (f : SmoothMaps S T) (x : M), Jet S T r

def jetExtensionValue : jetExtensionType := @jetExtension

def MultiJetType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (r q : ℕ), Type (max u v)

def MultiJetValue : MultiJetType := @MultiJet

def multiJetSourceType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {r : ℕ} {q : ℕ}
    (z : MultiJet S T r q), OrderedConfig M q

def multiJetSourceValue : multiJetSourceType := @multiJetSource

def multiJetExtensionType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}
    (r q : ℕ) (f : SmoothMaps S T) (x : OrderedConfig M q), MultiJet S T r q

def multiJetExtensionValue : multiJetExtensionType := @multiJetExtension

end JetContracts
end
end JointTopology
