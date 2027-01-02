import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductSumApproximation

noncomputable section
namespace IndexGeometry.GEO12.Support.BottGridCharacter
open CompactProduct LiftBundleGeometry Equivariant.Relative ProductSumApproximation D01_03
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

structure Full {M : Manifold} (B : SmoothBundle M ℂ) where
  e : DifferentialOperator B B 0
  point : ∀ s x, (e.act s).val x = e.symbol x 0 (s.val x)
  idem : ∀ x v, e.symbol x 0 (e.symbol x 0 v) = e.symbol x 0 v
  identity : ∀ x, e.symbol x 0 = LinearMap.id

def Full.obj {M : Manifold} {B : SmoothBundle M ℂ} (F : Full B) : Psi.Summand M :=
  ⟨B,F.e,F.point,F.idem⟩

/-- Compare backward transport with the inverse of the forward action. -/
def Induced {K : CompactGroup} {M : Manifold} [MulAction K.G M] {z : BaseAction K M}
    {D E : SmoothBundle M ℂ} (a : LinearAction z D) (b : LinearAction z E)
    (S : SumBundle D E) (F : Full S.bundle)
    (A : Equivariant.SummandAction (G := K.G) K.G.model F.obj) : Prop :=
  ∀ g x (v : F.obj.fiber (g⁻¹ • x)) (w : D.fiber x × E.fiber x),
    HEq v.val (S.fiber _ (a.map g⁻¹ x w.1,b.map g⁻¹ x w.2)) →
      (A.act g x v).val = S.fiber x w

structure GridSeam {d : BundleData} (J : ProductAction d) {c : Corners d} (p : Grid c)
    (Z : LinearAction J.z c.fourth.total) where
  S : SumBundle d.D.total c.fourth.total
  T : SumBundle d.H.total d.W.total
  smoothS : SmoothSum S
  smoothT : SmoothSum T
  closed : Closed d.M
  [base : MulAction J.group.G d.M]
  [smooth : ContMDiffSMul J.group.G.model d.M.model ∞ J.group.G d.M]
  agrees : ∀ (g : J.group.G) x, g • x = J.z.act g x
  D : Full S.bundle
  E : Full T.bundle
  a : Equivariant.SummandAction (G := J.group.G) J.group.G.model D.obj
  b : Equivariant.SummandAction (G := J.group.G) J.group.G.model E.obj
  source : Induced J.src Z S D a
  target : Induced J.hor J.ver T E b
  seam : Seam a b
  core : seam.K = Set.univ
  norm : CotNorm d.M
  invariant : ∀ g x ξ, norm.size _ (pushCov (z := J.z) g x ξ) = norm.size x ξ
  outer : ∀ x ξ, ξ ≠ 0 → Psi.Summand.extendSym (seam.s 1) x ξ =
    ((norm.size x ξ : ℂ)⁻¹) • p.path S T 0 x ξ

def Spec.character : Prop :=
  ∀ {d : BundleData} (J : ProductAction d) {c : Corners d} (p : Grid c)
    (Z : LinearAction J.z c.fourth.total),
    MatrixGroup J.group → Subsingleton d.K.G → d.P.n = 1 → p.Result →
    TensorAction c.fourth J.i J.globalChart J.e' J.f' Z J.product →
    Intertwines J.e' J.e c.a.op → Intertwines J.f' J.f c.b.op →
    (∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t)) →
    ∀ (W : GridSeam J p Z)
      (u : Representation ℂ J.group.G (LinearMap.ker p.plus.graded))
      (v : Representation ℂ J.group.G (LinearMap.ker p.minus.graded)),
      PairAction (T := p.plus.graded) J.src Z u →
      CokerAction (G := J.group) (PairTranslates J.hor J.ver) p.plus.graded p.minus.graded v →
      letI := W.base
      letI := W.smooth
      ∃ k, ClosedValue W.seam k ∧ ∀ g, char k g =
        LinearMap.trace ℂ _ (u g) - LinearMap.trace ℂ _ (v g)

end IndexGeometry.GEO12.Support.BottGridCharacter
