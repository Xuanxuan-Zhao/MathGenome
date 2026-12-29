import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LinearContinuation

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology Metric
universe u
namespace JointExpansions.AN19.Horizontal
variable {n r : ℕ}

abbrev Coeff (n r : ℕ) := Fin n → Cn n → Cn r →L[ℂ] Cn r

def nabla (A : Coeff n r) (i : Fin n) (f : Cn n → Cn r) (x : Cn n) :=
  fderiv ℂ f x (Pi.single i 1) + A i x (f x)

/-- Integrability in any bundle trivialization over a coordinate open. -/
def Flat (A : Coeff n r) (U : Set (Cn n)) : Prop :=
  (∀ i, DifferentiableOn ℂ (A i) U) ∧
  ∀ V ⊆ U, IsOpen V → ∀ f : Cn n → Cn r, DifferentiableOn ℂ f V →
    (∀ j, DifferentiableOn ℂ (nabla A j f) V) ∧
    ∀ x ∈ V, ∀ i j, nabla A i (nabla A j f) x = nabla A j (nabla A i f) x

def Parallel (A : Coeff n r) (U : Set (Cn n)) (f : Cn n → Cn r) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ x ∈ U, ∀ i, nabla A i f x = 0

def Frame (A : Coeff n r) (U : Set (Cn n)) (F : Cn n → Cn r ≃ₗ[ℂ] Cn r) : Prop :=
  ∀ v, Parallel A U (fun x => F x v)

def framesType : Prop :=
  ∀ {n r} {A : Coeff n r} {U : Set (Cn n)}, IsOpen U → Flat A U →
    ∀ a ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ ball a ρ ⊆ U ∧
      ∃ F, Frame A (ball a ρ) F ∧ F a = LinearEquiv.refl ℂ _

/-- Both frames expressed in the same local bundle coordinates on an overlap. -/
def transitionsType : Prop :=
  ∀ {n r} {A : Coeff n r} {U : Set (Cn n)}, IsOpen U → Flat A U →
    ∀ F G, Frame A U F → Frame A U G → ∀ a ∈ U,
      ∀ᶠ x in 𝓝 a, (F x).trans (G x).symm = (F a).trans (G a).symm

def coordinateType : Prop :=
  ∀ {n r} {A : Coeff n r} {U : Set (Cn n)}, IsOpen U →
    ∀ F, Frame A U F → ∀ f : Cn n → Cn r, DifferentiableOn ℂ f U →
    ∀ x ∈ U, ∀ i, nabla A i (fun y => F y (f y)) x =
      F x (fderiv ℂ f x (Pi.single i 1))

variable {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)

/-- Descent data in horizontal coordinates. Only the pointwise values of the
locally constant changes are used in the action, even on disconnected overlaps.
No cocycle assumption is needed for preservation of the matching conditions. -/
structure Cover (X : TopCat.{u}) where
  I : Type u
  dom : I → Opens X
  covers : ∀ x : X, ∃ i, x ∈ dom i
  rank : I → ℕ
  change : ∀ i j, X → Fin (rank i) → Fin (rank j) → ℂ
  local_const : ∀ i j x, x ∈ dom i → x ∈ dom j →
    ∀ᶠ y in 𝓝 x, change i j y = change i j x

variable (C : Cover X) (U : Opens X)

abbrev Data := (i : C.I) → (x : U) → PLift (x.val ∈ C.dom i) → Fin (C.rank i) → OperatorSpec.Germ O x.val

def Sections (s : Data O C U) : Prop :=
  (∀ i (x : U) (h : x.val ∈ C.dom i) k,
    ∃ (V : Opens X) (_ : x.val ∈ V) (a : Scalars O.ring V),
      ∀ (y : U) (hy : y.val ∈ C.dom i) (hv : y.val ∈ V),
      s i y ⟨hy⟩ k = TopCat.Presheaf.germ O.ring.obj V y.val hv a) ∧
  ∀ i j (x : U) (h : x.val ∈ C.dom i) (g : x.val ∈ C.dom j) k,
    s i x ⟨h⟩ k = ∑ l, OperatorSpec.germScalar O x.val (C.change i j x.val k l) * s j x ⟨g⟩ l

def act (P : OperatorSpec.operators O U) (s : Data O C U) : Data O C U :=
  fun i x h k => P.val x (s i x h k)

def res {U V : Opens X} (i : V ⟶ U) (s : Data O C U) : Data O C V :=
  fun j x => s j (i x)

def actionType : Prop :=
  ∀ {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
    (C : Cover X) (U : Opens X),
    (∃ S : AddSubgroup (Data O C U), (∀ s, s ∈ S ↔ Sections O C U s) ∧
      ∃ L : OperatorSpec.operators O U →+* AddMonoid.End S,
        ∀ P (s : S), (L P s).val = act O C U P s.val) ∧
    ∀ (V : Opens X) (i : V ⟶ U) (s : Data O C U), Sections O C U s →
      Sections O C V (res O C i s) ∧ ∀ P,
        res O C i (act O C U P s) = act O C V (OperatorSpec.restrictOp O i P) (res O C i s)


/-- Bundle coordinates chosen at each point. The statement only needs the
horizontal part of the connection transformation law. It applies to arbitrary
changes satisfying that law, in particular the transition cocycle of a bundle.
Maps away from the overlap may be extended by zero. -/
structure LocalConnection {X : TopCat.{u}} (B : ComplexAtlas X) where
  dim : X → ℕ
  rank : X → ℕ
  chart : ∀ i, AnalyticSpec.coordinateChart B (dim i)
  dom : X → Opens X
  center : ∀ i, i ∈ dom i
  inside : ∀ i, dom i ≤ AnalyticSpec.chartDomain (chart i)
  coeff : ∀ i, Coeff (dim i) (rank i)
  flat : ∀ i, Flat (coeff i) ((chart i).val '' (dom i : Set X))
  tr : ∀ i j, X → Cn (rank j) →ₗ[ℂ] Cn (rank i)
  compatible : ∀ i j (V : Opens X), V ≤ dom i → V ≤ dom j →
    ∀ f, Parallel (coeff j) ((chart j).val '' (V : Set X)) f →
      Parallel (coeff i) ((chart i).val '' (V : Set X)) (fun z =>
        tr i j ((chart i).val.symm z) (f ((chart j).val ((chart i).val.symm z))))

variable (D : LocalConnection B)
abbrev Gauge := ∀ i : X, Cn (D.dim i) → Cn (D.rank i) ≃ₗ[ℂ] Cn (D.rank i)

def entry (F : Gauge D) (i j x : X) (k : Fin (D.rank i)) (l : Fin (D.rank j)) : ℂ :=
  (F i ((D.chart i).val x)).symm
    (D.tr i j x (F j ((D.chart j).val x) (Pi.single l 1))) k

def reductionType : Prop :=
  ∀ {X : TopCat.{u}} {B : ComplexAtlas X} (D : LocalConnection B),
    ∃ (V : X → Opens X) (F : Gauge D),
      (∀ i, i ∈ V i ∧ V i ≤ D.dom i ∧
        Frame (D.coeff i) ((D.chart i).val '' (V i : Set X)) (F i)) ∧
      ∀ i j x, x ∈ V i → x ∈ V j → ∀ᶠ y in 𝓝 x, entry D F i j y = entry D F i j x

/-- The horizontal presentation obtained from a reduction. -/
def flatCover (V : X → Opens X) (F : Gauge D) (hv : ∀ i, i ∈ V i)
    (hc : ∀ i j x, x ∈ V i → x ∈ V j → ∀ᶠ y in 𝓝 x, entry D F i j y = entry D F i j x) :
    Cover X where
  I := X
  dom := V
  rank := D.rank
  covers x := ⟨x,hv x⟩
  change := entry D F
  local_const := hc

end JointExpansions.AN19.Horizontal
