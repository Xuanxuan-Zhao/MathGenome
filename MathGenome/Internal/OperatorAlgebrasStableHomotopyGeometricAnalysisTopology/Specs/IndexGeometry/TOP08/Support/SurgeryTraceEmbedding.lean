import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryTopCollar
noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.TOP05.BordismSpec Set Filter
namespace IndexGeometry.TOP08.SurgeryTraceEmbedding
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec

variable {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
  (R : PairMap Y n z) (A : Datum R.rep.M p r)
open scoped Classical
structure Data {G : Germs A} (P : Presentation A G) (m : ℕ) where
  W : Set (Ambient (R.rep.b.ambient+m))
  slab : ∀ w : W, w.val.1 ∈ Icc (0:ℝ) 1
  e : Surgery.Trace A ≃ₜ W
  D : W → Submodule ℝ (Ambient (R.rep.b.ambient+m))
  smooth : ∀ w : W, Patch W w.val (n+1)
    ((if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) +
      (if w ∈ e '' (cylinder A '' {z | z.1 ∈ bd R.rep.M}) then 1 else 0)) (D w)
  bottom : ∀ x, (e (incoming A x)).val = (0,Fin.append (R.rep.b.emb x) (0 : Coord m))
  bottomFull : ∀ w : W, w.val.1 = 0 → ∃ x, e (incoming A x) = w
  u : P.N → Coord (R.rep.b.ambient+m)
  embedded : Embedded P.N u
  top : ∀ x, (e (outgoingMap A x)).val = (1,u (P.level x))
  topFull : ∀ w : W, w.val.1 = 1 → ∃ x, e (outgoingMap A x) = w
  ends : ∀ w : W, ∀ t : unitInterval, w.val.1 = t.val → t.val = 0 ∨ t.val = 1 →
    ∀ᶠ y : W × unitInterval in 𝓝 (w,t), ∃ q : W, q.val = (y.2.val,y.1.val.2) ∧
      (y.1 ∈ e '' (cylinder A '' {z | z.1 ∈ bd R.rep.M}) ↔
        q ∈ e '' (cylinder A '' {z | z.1 ∈ bd R.rep.M}))
  U : Set R.rep.M
  openU : IsOpen U
  covers : bd R.rep.M ⊆ U
  avoids : ∀ u, A.a u ∉ U
  δ : ℝ
  pos : 0 < δ
  product : ∀ (x : R.rep.M) (s : unitInterval), x ∈ U ∨ s.val < δ →
    (e (cylinder A (x,s))).val = (s.val,Fin.append (R.rep.b.emb x) (0 : Coord m)) ∧
    (D (e (cylinder A (x,s))) : Set _) = range (fun v : ℝ × GEO12.Tangent R.rep.M x =>
      (v.1,Fin.append (derivative R.rep.M R.rep.b.emb x v.2) (0 : Coord m)))
  regular : ∀ y : P.W, (∀ (x : R.rep.M), x ∈ bd R.rep.M → ∀ s : unitInterval,
      s.val = 0 ∨ s.val = 1 → y ≠ P.body (cylinder A (x,s))) →
    let f := Subtype.val ∘ e ∘ P.body.symm
    let I := 𝓘(ℝ,Ambient (R.rep.b.ambient+m))
    ContMDiffAt P.W.model I ∞ f y ∧
    Function.Injective (mfderiv P.W.model I f y) ∧
    LinearMap.range (mfderiv P.W.model I f y).toLinearMap = D (e (P.body.symm y))

abbrev DataType := type_of% @Data
def DataValue : DataType := @Data

def existence : Prop :=
  ∀ {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    (R : PairMap Y n z) (A : Datum R.rep.M p r), p+1 ≤ n-1 →
    ∀ b : ℕ, ∃ (G : Germs A) (P : Presentation A G) (_ : Rounding.Ends G P)
      (m : ℕ), b ≤ m ∧ Even m ∧ Nonempty (Data R A P m)

end IndexGeometry.TOP08.SurgeryTraceEmbedding
