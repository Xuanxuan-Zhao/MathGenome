import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuadraticAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DLinearSign

noncomputable section
namespace IndexGeometry.TOP08.IntersectionSpec
open Quadratic GEO12 Geometry P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v

/-- Each point occurs in one two-element orbit. The Boolean chooses whether
to reverse its branches. For mutual intersections it must stay false. -/
def Paired {G : Type u} [Group G] {I : Type v} (s : Finset I)
    (a : I → Lambda G) (mode : Option ℕ) : Prop :=
  ∃ (r : I → I) (b : I → Bool),
    let w := fun i => match mode with
      | none => a i
      | some k => if b i then epsilon G k * bar (a i) else a i
    ∀ i ∈ s, r i ∈ s ∧ r (r i) = i ∧ r i ≠ i ∧
      (mode = none → b i = false) ∧ w (r i) = -w i

def cancellation : Prop := ∀ (G : Type u) [Group G] (I : Type v) (s : Finset I)
    (g : I → G) (z : I → ℤ), (∀ i ∈ s, z i = 1 ∨ z i = -1) →
    let a := fun i => MonoidAlgebra.single (g i) (z i)
    ((∑ i ∈ s, a i) = 0 → Paired s a none) ∧
    ∀ k, project k (∑ i ∈ s, a i) = 0 → Paired s a (some k)

abbrev E (p : ℕ) := Fin p → ℝ
abbrev Cn (X : Type) [TopologicalSpace X] (p : ℕ) := Chains ℤ (TopCat.of X) p
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}
def cycle (c : Cn X p) : Prop :=
  ∀ j, ((complex ℤ ℤ (TopCat.of X)).d p j).hom c = 0
def homologous (c d : Cn X p) : Prop :=
  ∃ w, boundary ℤ ℤ (TopCat.of X) p w = c - d
abbrev imageChain (f : C(X,Y)) (c : Cn X p) : Cn Y p :=
  ((chainMap ℤ ℤ (TopCat.ofHom f)).f p).hom c

/-- Local multiplicity in the given chart, measured against the ordered cube. -/
def Weight (c : Cn X p) (x : X) (e : OpenPartialHomeomorph X (E p)) (m : ℤ) : Prop :=
  ∃ h : x ∈ e.source,
  let a : e.source := ⟨x,h⟩
  let j : localPair e.source a ⟶ localPair X x :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩, fun _ h' he => h' (Subtype.ext he)⟩
  let t : localPair e.source a ⟶ localPair (E p) 0 :=
    ⟨TopCat.ofHom ⟨fun y : e.source => e y.val - e x,
      e.continuousOn.restrict.sub continuous_const⟩,
      fun y hy he => hy (Subtype.ext (e.injOn y.property h (sub_eq_zero.mp he)))⟩
  ∃ d u, JointTopology.LinearSignSpec.Oriented ℤ
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)) 1 u ∧
    JointTopology.DiskSpec.Represents ℤ (localPair X x) c
      ((relativeHomologyFunctor ℤ ℤ p).map j d) ∧
    (relativeHomologyFunctor ℤ ℤ p).map t d = m • u

variable {M : Space} {b : M}
abbrev down (u : Total b) : M := u.1
abbrev interiorLift (b : M) := {u : Total b | down u ∈ M.model.interior M}
def chartSign (o : GEO12.Orientation M) (x : M) : ℤ :=
  if 0 < o.sign x (Pi.basisFun ℝ (Fin M.dim)) then 1 else -1

def localFund (o : GEO12.Orientation M) (c : Cn (Total b) M.dim) (x : Total b) : Prop :=
  ∃ e : OpenPartialHomeomorph (Total b) (E M.dim),
    (∀ᶠ y in 𝓝 x, e y = extChartAt M.model (down x) (down y)) ∧
    Weight c x e (chartSign o (down x))

def Dual (o : GEO12.Orientation M) (h : p+q=M.dim) (y : Cn (Total b) q)
    (φ : Cn (Total b) p →ₗ[ℤ] ℤ) : Prop :=
  ∃ K : Set (Total b), IsCompact K ∧ K ⊆ interiorLift b ∧
    (∀ w, φ (boundary ℤ ℤ (TopCat.of (Total b)) p w) = 0) ∧
    (∀ σ, Set.range (simplexEquiv (TopCat.of (Total b)) p σ) ⊆ Kᶜ →
      φ (Finsupp.single σ 1) = 0) ∧
    ∃ c : Cn (Total b) M.dim,
      (∃ u, JointTopology.DiskSpec.Represents ℤ (supportedPair (Total b) K) c u) ∧
      (∀ x ∈ K, localFund o c x) ∧
      homologous y ((TensorProduct.lid ℤ _)
        (TensorProduct.map φ LinearMap.id (LocalSpec.Singular.awPart (TopCat.of (Total b)) h c)))

def right (D : Pi1 M b → C(Total b,Total b)) (c : Cn (Total b) p)
    (a : Lambda (Pi1 M b)) : Cn (Total b) p :=
  a.coeff.sum fun g z => z • imageChain (D g⁻¹) c

def Laws (D : Pi1 M b → C(Total b,Total b))
    (L : Cn (Total b) p → Cn (Total b) q → Lambda (Pi1 M b)) : Prop :=
  ∀ x y, cycle x → cycle y →
    (∀ x' y', cycle x' → cycle y' → homologous x x' → homologous y y' → L x y = L x' y') ∧
    (∀ x', cycle x' → L (x+x') y = L x y + L x' y) ∧
    (∀ y', cycle y' → L x (y+y') = L x y + L x y') ∧
    ∀ a d, L (right D x a) (right D y d) = bar a * L x y * d

def block (h : p+q=M.dim) (A : E p →L[ℝ] E M.dim) (B : E q →L[ℝ] E M.dim) :=
  Matrix.of fun i j : Fin M.dim =>
    Fin.append (fun l => A (Pi.single l 1) i) (fun l => B (Pi.single l 1) i) (Fin.cast h.symm j)

def sign (d : ℝ) : ℤ := if 0 < d then 1 else -1
def derivAt (f : C(X,Total b)) (x : X) (e : OpenPartialHomeomorph X (E p)) :=
  fderiv ℝ (fun v => extChartAt M.model (down (f x)) (down (f (e.symm v)))) (e x)

def Hit (h : p+q=M.dim) (o : GEO12.Orientation M)
    (f : C(X,Total b)) (g : C(Y,Total b)) (c : Cn X p) (d : Cn Y q)
    (x : X) (y : Y) (z : ℤ) : Prop :=
  ∃ (e : OpenPartialHomeomorph X (E p)) (l : OpenPartialHomeomorph Y (E q)) (m n : ℤ),
    Weight c x e m ∧ Weight d y l n ∧
    ContMDiffAt 𝓘(ℝ,E p) M.model 1 (fun v => down (f (e.symm v))) (e x) ∧
    ContMDiffAt 𝓘(ℝ,E q) M.model 1 (fun v => down (g (l.symm v))) (l y) ∧
    let det := (block h (derivAt f x e) (derivAt g y l)).det
    det ≠ 0 ∧ z = m * n * chartSign o (down (f x)) * sign det

/-- Singular cycles on compact parameter spaces need manifold charts only
at actual hits. The local weights include orientation and multiplicity. -/
def Counts (h : p+q=M.dim) (o : GEO12.Orientation M)
    (L : Cn (Total b) p → Cn (Total b) q → Lambda (Pi1 M b)) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] (f : C(X,Total b)) (g : C(Y,Total b))
    (c : Cn X p) (d : Cn Y q), cycle c → cycle d →
    Set.range f ⊆ interiorLift b → Set.range g ⊆ interiorLift b →
    ∀ (a : X × Y → Pi1 M b) (z : X × Y → ℤ),
    (∀ i : X × Y, down (f i.1) = down (g i.2) →
      prepend (a i) (g i.2) = f i.1 ∧ Hit h o f g c d i.1 i.2 (z i)) →
    ∃ s : Finset (X × Y), (∀ i, i ∈ s ↔ down (f i.1) = down (g i.2)) ∧
      L (imageChain f c) (imageChain g d) = ∑ i ∈ s, MonoidAlgebra.single (a i) (z i)

def comparison : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
    (p q : ℕ) (h : p+q=M.dim),
    ∃ (D : Pi1 M b → C(Total b,Total b))
      (L : Cn (Total b) p → Cn (Total b) q → Lambda (Pi1 M b)),
      (∀ g x, D g x = prepend g x) ∧ Laws D L ∧ Counts h o L ∧
      ∀ y, cycle y → (∃ φ, Dual o h y φ) ∧
        ∀ φ, Dual o h y φ → ∀ x, cycle x → ∀ g,
          (L x y).coeff g = φ (imageChain (D g⁻¹) x)

variable {P : Space}
abbrev baseMap (f : C(P,Total b)) := fun x => down (f x)
abbrev derivative (f : C(P,Total b)) (x : P) : E P.dim →L[ℝ] E M.dim :=
  mfderiv P.model M.model (baseMap f) x

def orientedSign (h : P.dim+P.dim=M.dim) (o : GEO12.Orientation M)
    (u : GEO12.Orientation P) (f g : C(P,Total b)) (x y : P) : ℤ :=
  chartSign u x * chartSign u y * chartSign o (baseMap f x) *
    sign (block h (derivative f x) (derivative g y)).det

def exchange : Prop := ∀ (M P : Space) (b : M) (h : P.dim+P.dim=M.dim)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P) (f : C(P,Total b))
    (x y : P) (a : Pi1 M b), prepend a (f y) = f x →
    (block h (derivative f x) (derivative f y)).det ≠ 0 →
    prepend a⁻¹ (f x) = f y ∧
    orientedSign h o u f f y x = (-1 : ℤ)^P.dim * orientedSign h o u f f x y

def Framing (f : C(P,Total b)) (V : Fin P.dim → P → E M.dim) : Prop :=
  (∀ i, ContMDiff P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
    (fun x => (⟨baseMap f x,V i x⟩ : TangentBundle M.model M))) ∧
  ∀ x, Function.Bijective (fun z : E P.dim × E P.dim =>
    derivative f x z.1 + ∑ i, z.2 i • V i x)

def pushOff : Prop :=
  ∀ (M P : Space) [ConnectedSpace M] (b : M) (h : P.dim+P.dim=M.dim)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P) (f : C(P,Total b))
    (V : Fin P.dim → P → E M.dim) (j : Fin P.dim),
    ClosedSpace P → Set.range f ⊆ interiorLift b → Immersion P M (baseMap f) →
    Framing f V →
    (∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0) →
    (∀ x y z, baseMap f x = baseMap f y → baseMap f x = baseMap f z →
      x = y ∨ x = z ∨ y = z) →
    ∃ s : Finset (P × P),
      (∀ i, i ∈ s ↔ i.1 ≠ i.2 ∧ baseMap f i.1 = baseMap f i.2) ∧
      ∃ H : ℝ → C(P,Total b), H 0 = f ∧ Continuous (fun z : ℝ × P => H z.1 z.2) ∧
        ContMDiff (𝓘(ℝ,ℝ).prod P.model) M.model ∞
          (fun z : ℝ × P => baseMap (H z.1) z.2) ∧
        (∀ x, @id (E M.dim) (mfderiv 𝓘(ℝ,ℝ) M.model (fun t => baseMap (H t) x) 0 (1 : ℝ)) =
          V j x) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), Set.range (H t) ⊆ interiorLift b ∧
          Immersion P M (baseMap (H t)) ∧
          ∃ T : Finset (P × P),
            (∀ i, i ∈ T ↔ baseMap f i.1 = baseMap (H t) i.2) ∧
            (∀ i ∈ T, (block h (derivative f i.1) (derivative (H t) i.2)).det ≠ 0) ∧
            ∀ (r : Finset (P × P)), r ⊆ s → (∀ i ∈ s, i ∈ r ↔ i.swap ∉ r) →
            ∀ a d : P × P → Pi1 M b,
            (∀ i ∈ r, prepend (a i) (f i.2) = f i.1) →
            (∀ i ∈ T, prepend (d i) (H t i.2) = f i.1) →
            let v := ∑ i ∈ r, MonoidAlgebra.single (a i) (orientedSign h o u f f i.1 i.2)
            (∑ i ∈ T, MonoidAlgebra.single (d i) (orientedSign h o u f (H t) i.1 i.2)) =
              v + epsilon (Pi1 M b) P.dim * bar v

end IndexGeometry.TOP08.IntersectionSpec
