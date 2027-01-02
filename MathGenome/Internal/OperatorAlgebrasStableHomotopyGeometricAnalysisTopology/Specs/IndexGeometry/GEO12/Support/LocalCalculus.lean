import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Classical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConicData

noncomputable section
open JointExpansions.AN19
namespace IndexGeometry.GEO12.Psi

/-- Transport the rank index before applying the square-system definition. -/
def squareElliptic {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q}
    {R : FrameBundle A p} (m : ℝ) (K : BundleKernel B R) (h : p = q) :
    PuncturedCotangent A → Prop := by
  subst p
  exact BundleEllipticAt m K

end IndexGeometry.GEO12.Psi
namespace Specs.IndexGeometry.GEO12.LocalCalculus
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi

def frames : Prop := ∀ {M : Manifold}, Closed M → ∀ D T : SmoothBundle M ℂ,
  Nonempty (Presentation D T)

def proper : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  (C : Presentation D T) (K : BundleKernel C.src C.dst), BundleProperlySupported K

def action : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  (C : Presentation D T) {m : ℝ} {K : BundleKernel C.src C.dst}, ClassicalKernel m K →
  ∃! P, Acts C K P

def transport : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P : Action D T}, IsClassical m P → ∀ C : Presentation D T,
  ∃ (K : BundleKernel C.src C.dst) (a : BundleCalculus.Field C.atlas T.rank D.rank)
    (σ : Symbol D T), Acts C K P ∧ ClassicalKernel m K ∧ Leading m K a ∧ Represents C a σ ∧
    ∀ τ, PrincipalSymbol m P τ ↔ ∀ x ξ, ξ ≠ 0 → τ x ξ = σ x ξ

def coordinates : Prop := ∀ {M : Manifold} {D T : SmoothBundle M ℂ}
  (C : Presentation D T) {m : ℝ} {K : BundleKernel C.src C.dst} {a},
  Leading m K a → ∀ i j t, t ∈ overlap C.atlas i j → ∀ ξ, ξ ≠ 0 →
    a i (transition C.atlas i j t, cotangentTransition C.atlas i j t ξ) * C.src.S i j t =
      C.dst.S i j t * a j (t, ξ)

def ellipticity : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  (C : Presentation D T) {m : ℝ} {K : BundleKernel C.src C.dst} {P : Action D T},
  Acts C K P → ClassicalKernel m K →
  (Elliptic m P ↔ ∀ z : PuncturedCotangent C.atlas, ∃ h : T.rank = D.rank,
    squareElliptic m K h z)

def differential : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {d : ℕ} (P : DifferentialOperator D T d), PrincipalSymbol d P.act P.symbol

def composition : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T U : SmoothBundle M ℂ}
  {m l : ℝ} {P : Action D T} {Q : Action T U} {σ τ},
  PrincipalSymbol m P σ → PrincipalSymbol l Q τ →
  PrincipalSymbol (l+m) (Q.comp P) (fun x ξ => (τ x ξ).comp (σ x ξ))

/-- Independent supports include off-diagonal kernel tests. -/
def adjointIndependentCharts : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  (ρ : _root_.IndexGeometry.GEO12.PositiveDensity M) (h : D.Metric) (g : T.Metric)
  {m : ℝ} {P : Action D T} {σ}, PrincipalSymbol m P σ →
  ∃ (Q : Action T D) (τ : Symbol T D), PrincipalSymbol m Q τ ∧
    (∀ x ξ, ξ ≠ 0 → ∀ v w, g.h x (σ x ξ v) w = h.h x v (τ x ξ w)) ∧
    ∀ a b (s : D.sections) (t : T.sections), sectionSupport s ⊆ chartDomain a →
      sectionSupport t ⊆ chartDomain b →
      chartIntegral ρ b (fun x => g.h x ((P s).val x) (t.val x)) =
        chartIntegral ρ a (fun x => h.h x (s.val x) ((Q t).val x))

/-- Common-chart specialization. -/
def adjoint : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  (ρ : _root_.IndexGeometry.GEO12.PositiveDensity M) (h : D.Metric) (g : T.Metric)
  {m : ℝ} {P : Action D T} {σ}, PrincipalSymbol m P σ →
  ∃ (Q : Action T D) (τ : Symbol T D), PrincipalSymbol m Q τ ∧
    (∀ x ξ, ξ ≠ 0 → ∀ v w, g.h x (σ x ξ v) w = h.h x v (τ x ξ w)) ∧
    ∀ a (s : D.sections) (t : T.sections), sectionSupport s ⊆ chartDomain a →
      sectionSupport t ⊆ chartDomain a →
      chartIntegral ρ a (fun x => g.h x ((P s).val x) (t.val x)) =
        chartIntegral ρ a (fun x => h.h x (s.val x) ((Q t).val x))

def cutoff : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P : Action D T} {σ}, PrincipalSymbol m P σ → ∀ f g : M → ℂ,
  ScalarOn M Set.univ f → ScalarOn M Set.univ g →
  ∃ (F : Action T T) (G : Action D D),
    (∀ s x, (F s).val x = f x • s.val x) ∧ (∀ s x, (G s).val x = g x • s.val x) ∧
    PrincipalSymbol m (F.comp (P.comp G)) (fun x ξ => (f x * g x) • σ x ξ) ∧
    ∀ s, sectionSupport (F (P (G s))) ⊆ tsupport f ∧ sectionSupport (G s) ⊆ tsupport g

def remainder : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P Q : Action D T} {σ}, PrincipalSymbol m P σ → PrincipalSymbol m Q σ →
  IsClassical (m-1) (P-Q)

end Specs.IndexGeometry.GEO12.LocalCalculus

namespace IndexGeometry.GEO12.Psi
variable {M : Manifold}

/-- A smooth summand. No rank is prescribed for the image. A zero-order
differential operator records the smooth matrix of the projection. -/
structure Summand (M : Manifold) where
  B : SmoothBundle M ℂ
  e : DifferentialOperator B B 0
  point : ∀ s x, (e.act s).val x = e.symbol x 0 (s.val x)
  idem : ∀ x v, e.symbol x 0 (e.symbol x 0 v) = e.symbol x 0 v

namespace Summand
variable (D T : Summand M)
abbrev p (x : M) := D.e.symbol x 0
def fiber (x : M) := LinearMap.ker (D.p x - LinearMap.id)
def sections := LinearMap.ker (D.e.act - LinearMap.id)
def project (x : M) : D.B.fiber x →ₗ[ℂ] D.fiber x :=
  (D.p x).codRestrict _ fun v => sub_eq_zero.mpr (D.idem x v)
def proj : D.B.sections →ₗ[ℂ] D.sections :=
  D.e.act.codRestrict _ fun s => by
    apply sub_eq_zero.mpr
    apply Subtype.ext
    funext x
    rw [LinearMap.id_apply, D.point, D.point, D.idem]
abbrev Op := D.sections →ₗ[ℂ] T.sections
abbrev Symb := ∀ x : M, Cotangent M x → D.fiber x →ₗ[ℂ] T.fiber x
variable {D T}
def extendOp (P : D.Op T) : Action D.B T.B :=
  T.sections.subtype.comp (P.comp D.proj)
def extendSym (σ : D.Symb T) : Symbol D.B T.B :=
  fun x ξ => (T.fiber x).subtype.comp ((σ x ξ).comp (D.project x))
def compress (D T : Summand M) (P : Action D.B T.B) : D.Op T :=
  T.proj.comp (P.comp D.sections.subtype)
def restrictSym (D T : Summand M) (σ : Symbol D.B T.B) : D.Symb T :=
  fun x ξ => (T.project x).comp ((σ x ξ).comp (D.fiber x).subtype)
def Principal (m : ℝ) (P : D.Op T) (σ : D.Symb T) :=
  PrincipalSymbol m (extendOp P) (extendSym σ)
def Orthogonal (D : Summand M) (h : D.B.Metric) :=
  ∀ x v w, h.h x (D.p x v) w = h.h x v (D.p x w)
def columns (D : Summand M) (a x : M) :=
  Set.range (fun v : D.fiber x => D.B.coord a x v.val)
end Summand
end IndexGeometry.GEO12.Psi

namespace Specs.IndexGeometry.GEO12.LocalCalculus
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi
open _root_.IndexGeometry.GEO12.Psi.Summand

def compression : Prop := ∀ {M : Manifold}, Closed M → ∀ (D T : Summand M)
  {m : ℝ} {P : Action D.B T.B} {σ}, PrincipalSymbol m P σ →
  Principal m (compress D T P) (restrictSym D T σ) ∧
  (∀ s x, (compress D T P s).val.val x = T.p x ((P s.val).val x))

def imageAction : Prop := ∀ {M : Manifold}, Closed M → ∀ (D T : Summand M)
  (C : Presentation D.B T.B) {m : ℝ} {K : BundleKernel C.src C.dst},
  ClassicalKernel m K → ∃ (P : Action D.B T.B) (a : BundleCalculus.Field C.atlas T.B.rank D.B.rank) (σ : Symbol D.B T.B),
    Acts C K P ∧ Leading m K a ∧ Represents C a σ ∧
    Principal m (compress D T P) (restrictSym D T σ)

def imageTransport : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : Summand M}
  {m : ℝ} {P : D.Op T}, IsClassical m (extendOp P) → ∀ C : Presentation D.B T.B,
  ∃ (K : BundleKernel C.src C.dst) (a : BundleCalculus.Field C.atlas T.B.rank D.B.rank) (σ : D.Symb T),
    Acts C K (extendOp P) ∧ ClassicalKernel m K ∧ Leading m K a ∧
    Represents C a (extendSym σ) ∧ Principal m P σ ∧
    (∀ τ, Principal m P τ ↔ ∀ x ξ, ξ ≠ 0 → τ x ξ = σ x ξ) ∧
    ∀ i x, C.base x ∈ (C.atlas.chart i).source → ∀ ξ : Cotangent M x, ξ ≠ 0 →
      (Function.Bijective (σ x ξ) ↔
       Set.BijOn (Matrix.toLin' (a i (C.atlas.chart i (C.base x),
         WithLp.toLp 2 (fun l => ξ (chartBasis (C.center i) x l)))))
         (D.columns (C.center i) x) (T.columns (C.center i) x))

def imageComposition : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T U : Summand M}
  {m l : ℝ} {P : D.Op T} {Q : T.Op U} {σ τ},
  Principal m P σ → Principal l Q τ →
  Principal (l+m) (Q.comp P) (fun x ξ => (τ x ξ).comp (σ x ξ))

def imageRemainder : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : Summand M}
  {m : ℝ} {P Q : D.Op T} {σ}, Principal m P σ → Principal m Q σ →
  IsClassical (m-1) ((extendOp P - extendOp Q))

def imageAdjoint : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : Summand M}
  (ρ : _root_.IndexGeometry.GEO12.PositiveDensity M) (h : D.B.Metric) (g : T.B.Metric),
  Orthogonal D h → Orthogonal T g → ∀ {m : ℝ} {P : D.Op T} {σ}, Principal m P σ →
  ∃ (Q : T.Op D) (τ : T.Symb D), Principal m Q τ ∧
    (∀ x ξ, ξ ≠ 0 → ∀ v w, g.h x (σ x ξ v).val w.val = h.h x v.val (τ x ξ w).val) ∧
    ∀ a b (s : D.sections) (t : T.sections), sectionSupport s.val ⊆ chartDomain a →
      sectionSupport t.val ⊆ chartDomain b →
      chartIntegral ρ b (fun x => g.h x ((P s).val.val x) (t.val.val x)) =
        chartIntegral ρ a (fun x => h.h x (s.val.val x) ((Q t).val.val x))

def imageCutoff : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : Summand M}
  {m : ℝ} {P : D.Op T} {σ}, Principal m P σ → ∀ f g : M → ℂ,
  ScalarOn M Set.univ f → ScalarOn M Set.univ g →
  ∃ (F : T.Op T) (G : D.Op D),
    (∀ s x, (F s).val.val x = f x • s.val.val x) ∧
    (∀ s x, (G s).val.val x = g x • s.val.val x) ∧
    Principal m (F.comp (P.comp G)) (fun x ξ => (f x * g x) • σ x ξ) ∧
    ∀ s, sectionSupport (F (P (G s))).val ⊆ tsupport f ∧ sectionSupport (G s).val ⊆ tsupport g

def imageDifferential : Prop := ∀ {M : Manifold}, Closed M → ∀ (D T : Summand M)
  {d : ℕ} (P : DifferentialOperator D.B T.B d),
  Principal d (compress D T P.act) (restrictSym D T P.symbol)
end Specs.IndexGeometry.GEO12.LocalCalculus

namespace Specs.IndexGeometry.GEO12.LocalCalculus
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi

/-- Comparison with AN19 in any local frames of the actual image ranks.
The small local system need only represent the leading matrix at this covector. -/
def imageFrameCriterion : Prop := ∀ {M : Manifold} {D T : Summand M}
  (x : M) (L : D.fiber x →ₗ[ℂ] T.fiber x) {p q : ℕ}
  (S : D.fiber x ≃ₗ[ℂ] (Fin q → ℂ)) (R : T.fiber x ≃ₗ[ℂ] (Fin p → ℂ))
  {A : SmoothAtlas M.dim} {B : FrameBundle A q} {F : FrameBundle A p}
  {m : ℝ} {K : BundleKernel B F} {a}, ClassicalKernel m K → Leading m K a →
  ∀ (z : PuncturedCotangent A) i (hi : z.val.1 ∈ (A.chart i).source),
  (∀ v, R (L v) = Matrix.toLin' (a i (A.chart i z.val.1, z.val.2.coord i hi)) (S v)) →
  (Function.Bijective L ↔ ∃ h : p = q, squareElliptic m K h z)
end Specs.IndexGeometry.GEO12.LocalCalculus

namespace IndexGeometry.GEO12.Psi.Summand
open TopologicalSpace
variable {n : ℕ}

def patchChart (V : Opens (E n)) (h : Nonempty V) :
    OpenPartialHomeomorph V (E n) where
  toFun := Subtype.val
  invFun := (V.openPartialHomeomorphSubtypeCoe h).symm
  source := Set.univ
  target := V
  map_source' x _ := x.property
  map_target' _ _ := Set.mem_univ _
  left_inv' x _ := (V.openPartialHomeomorphSubtypeCoe h).left_inv (Set.mem_univ _)
  right_inv' x hx := (V.openPartialHomeomorphSubtypeCoe h).right_inv
    (by rw [V.openPartialHomeomorphSubtypeCoe_target h]; exact hx)
  open_source := isOpen_univ
  open_target := V.isOpen
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    have e := (V.openPartialHomeomorphSubtypeCoe h).continuousOn_symm
    rw [V.openPartialHomeomorphSubtypeCoe_target h] at e
    exact e

def patchAtlas (V : Opens (E n)) (h : Nonempty V) : SmoothAtlas n where
  Base := V
  Index := Unit
  chart _ := patchChart V h
  cover _ := ⟨(),Set.mem_univ _⟩
  smooth _ _ := contDiffOn_id.congr fun _ hx => (patchChart V h).right_inv hx.1

def constantFrame (A : SmoothAtlas n) (r : ℕ) : FrameBundle A r where
  S _ _ _ := 1
  smooth _ _ _ _ := contDiffOn_const
  unit _ _ _ := rfl
  cocycle _ _ _ _ _ _ := one_mul _
end IndexGeometry.GEO12.Psi.Summand

namespace Specs.IndexGeometry.GEO12.LocalCalculus
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi
open _root_.IndexGeometry.GEO12.Psi.Summand

/-- A genuine local system around every point. The input basis consists of
projected coordinate vectors and the output coordinates are selected rows.
Testing each entry independently determines the whole distribution kernel. -/
def imageLocalSystem : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : Summand M}
    {m : ℝ} {P : D.Op T} {σ}, Principal m P σ → ∀ x : M,
  ∃ (C : Presentation D.B T.B) (i : C.atlas.Index)
    (_ : C.base x ∈ (C.atlas.chart i).source)
    (h : Nonempty (patch C.atlas i)) (q p : ℕ)
    (c : Fin q → Fin D.B.rank) (r : Fin p → Fin T.B.rank),
    let A := patchAtlas (patch C.atlas i) h
    ∃ (K : BundleKernel (constantFrame A q) (constantFrame A p))
      (a : BundleCalculus.Field A p q),
      ClassicalKernel m K ∧ Leading m K a ∧
      (∀ b : Fin q, ∀ u : TestSpace (patch C.atlas i), ∃ s : D.sections,
        sectionSupport s.val ⊆ C.base ⁻¹' (C.atlas.chart i).source ∧
        (∀ y, C.base y ∈ (C.atlas.chart i).source →
          s.val.val y = u (C.atlas.chart i (C.base y)) •
            D.p y ((D.B.coord (C.center i) y).symm (Pi.single (c b) 1))) ∧
        ∀ d : Fin p, ∀ v : TestSpace (patch C.atlas i),
          K.val () () d b (productTest v u) = testPairing (fun t =>
            let y := C.base.symm ((C.atlas.chart i).symm t)
            T.B.coord (C.center i) y ((P s).val.val y) (r d)) v) ∧
      ∀ y, C.base y ∈ (C.atlas.chart i).source →
        ∃ (S : D.fiber y ≃ₗ[ℂ] (Fin q → ℂ)) (R : T.fiber y ≃ₗ[ℂ] (Fin p → ℂ)),
          (∀ b, S.symm (Pi.single b 1) =
            D.project y ((D.B.coord (C.center i) y).symm (Pi.single (c b) 1))) ∧
          (∀ v d, R v d = T.B.coord (C.center i) y v.val (r d)) ∧
          ∀ ξ : Cotangent M y, ξ ≠ 0 →
            ∃ z : PuncturedCotangent A, ∃ hz : z.val.1 ∈ (A.chart ()).source,
              A.chart () z.val.1 = C.atlas.chart i (C.base y) ∧
              z.val.2.coord () hz = WithLp.toLp 2 (fun l => ξ (chartBasis (C.center i) y l)) ∧
              (∀ v, R (σ y ξ v) = Matrix.toLin' (a () (A.chart () z.val.1,
                z.val.2.coord () hz)) (S v)) ∧
              (Function.Bijective (σ y ξ) ↔ ∃ e : p = q, squareElliptic m K e z)
end Specs.IndexGeometry.GEO12.LocalCalculus
