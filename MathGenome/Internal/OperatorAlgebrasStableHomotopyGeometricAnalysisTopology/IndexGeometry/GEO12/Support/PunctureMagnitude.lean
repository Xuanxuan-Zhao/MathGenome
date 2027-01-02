import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureMagnitude
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureInequality

open scoped Matrix Topology
open Filter
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Gauge Geometry C601 CurvatureRegularityD0202

variable {n : ℕ} {G : StructureGroup n} {p : Patch}

/-- Curvature only depends on the germ of the connection form. -/
private lemma curvatureAt_congr {M : Manifold} {A B : Form M n 1} {x : M}
    (he : ∀ᶠ y in 𝓝 x, ∀ v, part A y v = part B y v) (v w : Tangent M x) :
    curvatureAt A x v w = curvatureAt B x v w := by
  have e (X : TangentField M) : ev A X =ᶠ[𝓝 x] ev B X :=
    he.mono fun y h => h (X y)
  rw [C601.curv, C601.curv, Rext, Rext, dir_congr (e (extend x w)), dir_congr (e (extend x v)),
    (e (extend x v)).self_of_nhds, (e (extend x w)).self_of_nhds]

variable (d : Data p G)

private lemma size_transform (i : d.I) {W : Set p.M} {B : Form p.M n 1}
    {H : Form p.M n 2} {u : p.M → Mat n}
    (o : IsOpen W) (sub : W ⊆ d.U i) (hc : Curvature W B H)
    (su : SmoothMatrix W u) (hu : ∀ y ∈ W, u y ∈ G.carrier)
    (he : ∀ y ∈ W, ∀ v, part B y v = transform (d.A i) u y v)
    (x : p.M) (hx : x ∈ W) : size p.g H G x = size p.g (d.F i) G x := by
  have sa : SmoothOnForm W (d.A i) :=
    fun V hv hs => d.potential i V hv (hs.trans sub)
  have hg : FrameChange W u := ⟨su, fun y hy => G.unitary _ (hu y hy)⟩
  have germ : ∀ᶠ y in 𝓝 x, ∀ v, part B y v = part (transformed (d.A i) u) y v :=
    eventually_of_mem (o.mem_nhds hx) he
  have conjugate (v : Fin 2 → Tangent p.M x) :
      H x v = (u x)ᴴ * d.F i x v * u x := by
    rw [hc.2 x hx, curvatureAt_congr germ, cov o sa hx hg, Fe o sa hx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      (d.curv i).2 x (sub hx), C601.curv]
  have mem (v : Fin 2 → Tangent p.M x) : d.F i x v ∈ G.lie := by
    have h := CurvatureEstimate.curvature_mem G (d.opened i) (d.potential i)
      (d.lie i) (d.curv i) (sub hx) (v 0) (v 1)
    simp only [(d.curv i).2 x (sub hx), Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [(d.curv i).2 x (sub hx)]
    exact h
  unfold size formPair
  dsimp only
  apply congrArg Real.sqrt
  apply congrArg (HMul.hMul ((Nat.factorial 2 : ℝ)⁻¹))
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [conjugate, conjugate, G.invariant _ (hu x hx) _ (mem _) _ (mem _)]

lemma magnitude_eq (i : d.I) (x : p.M) (hx : x ∈ d.U i) :
    d.magnitude x = size p.g (d.F i) G x := by
  have h : ∃ j, x ∈ d.U j := ⟨i, hx⟩
  rw [magnitude, dite_eq_left h]
  let j := h.choose
  have c : Curvature (d.U i ∩ d.U j) (d.A j) (d.F j) :=
    ⟨fun V hv hs => (d.curv j).1 V hv (hs.trans Set.inter_subset_right),
      fun y hy => (d.curv j).2 y hy.2⟩
  exact d.size_transform i ((d.opened i).inter (d.opened j)) Set.inter_subset_left
    c (d.smooth i j) (d.group i j) (d.change i j) x ⟨hx, h.choose_spec⟩

lemma magnitude_transform (i : d.I) {W : Set p.M} {B : Form p.M n 1}
    {H : Form p.M n 2} {u : p.M → Mat n}
    (o : IsOpen W) (sub : W ⊆ d.U i) (_sb : SmoothOnForm W B) (hc : Curvature W B H)
    (su : SmoothMatrix W u) (hu : ∀ y ∈ W, u y ∈ G.carrier)
    (he : ∀ y ∈ W, ∀ v, part B y v = transform (d.A i) u y v)
    (x : p.M) (hx : x ∈ W) : size p.g H G x = d.magnitude x :=
  (d.size_transform i o sub hc su hu he x hx).trans (d.magnitude_eq i x (sub hx)).symm

end IndexGeometry.GEO12.YM.Puncture.Data
