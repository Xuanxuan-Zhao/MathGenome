import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Jets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

namespace JointTopology.JetAtlas
noncomputable section
open SmoothManifolds SmoothManifolds.ModelData Filter Topology
universe u v w
variable {m n r : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

abbrev Arrays (m n r : ℕ) := (i : Fin r) → ↥(symmetricTerm m n (i.val + 1))

def polynomial (p : JetCoordinates m n r) (z : Euclidean m) : Euclidean n :=
  p.2.1 + ∑ i : Fin r, ((Nat.factorial (i.val + 1) : ℝ)⁻¹) •
    (p.2.2 i).val (fun _ => z - p.1)

def polynomialType : Prop :=
  ∀ {m n r : ℕ} (p : JetCoordinates m n r),
    ContDiff ℝ (⊤ : ℕ∞) (polynomial p) ∧ polynomial p p.1 = p.2.1 ∧
    ∀ i : Fin r, iteratedFDeriv ℝ (i.val + 1) (polynomial p) p.1 = (p.2.2 i).val

abbrev Chart (S : Manifold m a M) := ↥S.smoothStructure.val

def domain (c : Chart S) (d : Chart T) (r : ℕ) : Set (Jet S T r) :=
  {z | jetSource z ∈ c.val.source ∧ jetTarget z ∈ d.val.source}

def region (c : Chart S) (d : Chart T) (r : ℕ) : Set (JetCoordinates m n r) :=
  {p | p.1 ∈ Subtype.val '' c.val.target ∧ p.2.1 ∈ Subtype.val '' d.val.target}

def independentType : Prop :=
  ∀ {m n r : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}, IsBoundaryless S → IsBoundaryless T →
    ∀ (c : Chart S) (d : Chart T) (x : M) (f g : GermRep S T x),
    x ∈ c.val.source → f.val x ∈ d.val.source → f.val x = g.val x →
    (∀ i : Fin r, chartDerivative c.val d.val f.val x (i.val+1) =
      chartDerivative c.val d.val g.val x (i.val+1)) →
    Quotient.mk (jetSetoid S T r x) f = Quotient.mk (jetSetoid S T r x) g

def realizeType : Prop :=
  ∀ {m n r : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}, IsBoundaryless S → IsBoundaryless T →
    ∀ (c : Chart S) (d : Chart T) (p : JetCoordinates m n r), p ∈ region c d r →
    ∃ (x : M) (f : GermRep S T x), ChartExtension c.val d.val f.val x (polynomial p) ∧
      HasJetCoordinates c.val d.val (S := S) (T := T) (r := r)
        ⟨x, Quotient.mk (jetSetoid S T r x) f⟩ p

abbrev Index (S : Manifold m a M) (T : Manifold n b N) := Chart S × Chart T

/-- Product charts on every open part of the power, including the distinct-source locus.
The restriction keeps the ambient product as domain type and cuts down the chart sources. -/
def ProductCharts {X : Type*} [TopologicalSpace X] {I : Type*}
    (e : I → OpenPartialHomeomorph X (JetCoordinates m n r)) (q : ℕ) : Prop :=
  ∀ (U : Set (Fin q → X)) (ho : IsOpen U),
    let P := fun i : Fin q → I => (OpenPartialHomeomorph.pi (fun a => e (i a))).restrOpen U ho
    (∀ z ∈ U, ∃ i, z ∈ (P i).source) ∧
    ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) ((P j) ∘ (P i).symm) ((P i).symm.trans (P j)).source

/-- A generating smooth atlas, with the graph fixed on every chart domain. -/
def atlasType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N), IsBoundaryless S → IsBoundaryless T →
    ∀ r : ℕ, ∃ _t : TopologicalSpace (Jet S T r),
    FiniteDimensional ℝ (JetCoordinates m n r) ∧
    T2Space (Jet S T r) ∧ SecondCountableTopology (Jet S T r) ∧
    Continuous (jetSource (S := S) (T := T) (r := r)) ∧
    Continuous (jetTarget (S := S) (T := T) (r := r)) ∧
    ∃ e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r),
    (∀ z, ∃ i, z ∈ (e i).source) ∧
    (∀ i, (e i).source = domain i.1 i.2 r ∧ (e i).target = region i.1 i.2 r ∧
      ∀ z p, HasJetCoordinates i.1.val i.2.val z p ↔ z ∈ (e i).source ∧ e i z = p) ∧
    (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) ((e j) ∘ (e i).symm) ((e i).symm.trans (e j)).source) ∧
    (∀ i j k z, z ∈ (e i).source → z ∈ (e j).source → z ∈ (e k).source →
      e k ((e j).symm (e j ((e i).symm (e i z)))) = e k ((e i).symm (e i z))) ∧
    ∀ q : ℕ, ProductCharts e q ∧ IsOpen {z : Fin q → Jet S T r | Function.Injective (fun i => jetSource (z i))} ∧
      IsOpen {x : Fin q → M | Function.Injective x}

/-- Over one source chart, trivialize against the fiber at x. In every target
chart the forward and inverse maps are identity on the full vertical block. -/
def bundleType : Prop :=
  ∀ {m n r : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}, IsBoundaryless S → IsBoundaryless T →
    ∀ (c c₀ : Chart S) (x : M), x ∈ c₀.val.source →
    ∃ e : {z : Jet S T r // jetSource z ∈ c.val.source} ≃
        (↥c.val.source × {z : Jet S T r // jetSource z = x}),
      ∀ z, (e z).1.val = jetSource z.val ∧
        jetTarget (e z).2.val = jetTarget z.val ∧
        ∀ (d : Chart T) (v : Euclidean n × Arrays m n r),
          HasJetCoordinates c.val d.val z.val ((c.val (jetSource z.val)).val, v) ↔
          HasJetCoordinates c₀.val d.val (e z).2.val ((c₀.val x).val, v)

def verticalType : Prop :=
  ∀ m n r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : JetCoordinates m n r → Euclidean m) ∧
    ∀ p v : JetCoordinates m n r, fderiv ℝ Prod.fst p v = (0 : Euclidean m) ↔
      ∃ w : Euclidean n × Arrays m n r, v = (0,w)

def forget {k : ℕ} (h : k ≤ r) (p : JetCoordinates m n r) : JetCoordinates m n k :=
  (p.1, p.2.1, fun i => p.2.2 (Fin.castLE h i))

def splitType : Prop :=
  ∀ {k r : ℕ} (h : k ≤ r) (m n : ℕ),
    ContDiff ℝ (⊤ : ℕ∞) (forget (m := m) (n := n) h) ∧
    ∀ p : JetCoordinates m n r, Function.Surjective (fderiv ℝ (forget h) p)

def truncationType : Prop :=
  ∀ {m n r k : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (h : k ≤ r),
    ∃ π : Jet S T r → Jet S T k,
      (∀ x (f : GermRep S T x), π ⟨x, Quotient.mk (jetSetoid S T r x) f⟩ =
        ⟨x, Quotient.mk (jetSetoid S T k x) f⟩) ∧
      ∀ (c : Chart S) (d : Chart T) z p, HasJetCoordinates c.val d.val z p →
        HasJetCoordinates c.val d.val (π z) (forget h p)

def sectionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}, IsBoundaryless S → IsBoundaryless T →
    ∀ (r : ℕ) (f : SmoothMaps S T), (∀ x, jetSource (jetExtension r f x) = x) ∧
    ∀ (c : Chart S) (d : Chart T) x, x ∈ c.val.source → f.val x ∈ d.val.source →
    ∃ G : Euclidean m → JetCoordinates m n r, ∃ U, IsOpen U ∧ (c.val x).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
      ∀ᶠ y in 𝓝 x, HasJetCoordinates c.val d.val (jetExtension r f y) (G (c.val y).val)

def familyType : Prop :=
  ∀ {l m n : ℕ} {j a b : ModelKind} {P : Type w} {M : Type u} {N : Type v}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
    {A : Manifold l j P} {S : Manifold m a M} {T : Manifold n b N},
    IsBoundaryless S → IsBoundaryless T → ∀ F : P × M → N, IsSmoothFamily A S T F →
    ∃ f : P → SmoothMaps S T, (∀ p x, (f p).val x = F (p,x)) ∧
    ∀ (r : ℕ) (e : Chart A) (c : Chart S) (d : Chart T) z,
      z.1 ∈ e.val.source → z.2 ∈ c.val.source → F z ∈ d.val.source →
      ∃ G : Euclidean l × Euclidean m → JetCoordinates m n r,
        ∃ U, IsOpen U ∧ ((e.val z.1).val, (c.val z.2).val) ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
        ∀ᶠ y in 𝓝 z, HasJetCoordinates c.val d.val (jetExtension r (f y.1) y.2)
          (G ((e.val y.1).val, (c.val y.2).val))
end
end JointTopology.JetAtlas
