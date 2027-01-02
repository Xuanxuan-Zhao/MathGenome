import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Frame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FramePath
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace IndexGeometry.AN10.D01.Frame
open StableData.Spec
open scoped unitInterval
universe u v
variable {C : Type u} [CStarAlgebra C] {n : ℕ}

private lemma range_proj {x : C} (h : (star x * x) * (star x * x) = star x * x) :
    IsStarProjection (x * star x) := by
  have he : x * (star x * x) = x := by
    apply sub_eq_zero.mp
    apply star_mul_self_eq_zero.mp
    rw [star_sub, star_mul, star_mul, star_star, sub_mul, mul_sub, mul_sub,
      mul_assoc _ (star x) (x * _), ← mul_assoc (star x) x, mul_assoc _ (star x) x,h]
    simp [h]
  exact ⟨by rw [IsIdempotentElem, ← mul_assoc, mul_assoc x (star x) x, he],
    by simp [IsSelfAdjoint]⟩

private lemma rotate {x y : C} (hx : (star x * x) * (star x * x) = star x * x)
    (hy : star y * y = star x * x) (ho : star x * y = 0) :
    JoinedIn {z : C | IsStarProjection z} (x * star x) (y * star y) := by
  let z := fun t : I => Real.cos (t.val * (Real.pi / 2)) • x +
    Real.sin (t.val * (Real.pi / 2)) • y
  have hc : Continuous z := by unfold z; fun_prop
  refine ⟨⟨⟨fun t => z t * star (z t), hc.mul hc.star⟩, ?_, ?_⟩, ?_⟩
  · simp [z]
  · simp [z]
  intro t
  have ho' : star y * x = 0 := by simpa using congrArg star ho
  have hz : star (z t) * z t = star x * x := by
    simp only [z, star_add, star_smul, star_trivial, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, ho, ho', hy, smul_zero, add_zero, zero_add, smul_smul]
    rw [← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
  exact range_proj (by rw [hz,hx])

private lemma bm (a b c d e f g h : Mat C n) :
    blocks a b c d * blocks e f g h =
    blocks (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  apply CStarMatrix.ofMatrix.symm.injective
  let j := (finSumFinEquiv (m := n) (n := n)).symm
  let M := fun a b c d : Mat C n => Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a)
    (CStarMatrix.ofMatrix.symm b) (CStarMatrix.ofMatrix.symm c) (CStarMatrix.ofMatrix.symm d)
  change (M a b c d).submatrix j j * (M e f g h).submatrix j j = _
  rw [Matrix.submatrix_mul_equiv]
  unfold M
  rw [Matrix.fromBlocks_multiply]
  rfl

private lemma bs (a b c d : Mat C n) :
    star (blocks a b c d) = blocks (star a) (star c) (star b) (star d) := by
  apply CStarMatrix.ofMatrix.symm.injective
  let j := (finSumFinEquiv (m := n) (n := n)).symm
  change (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a) (CStarMatrix.ofMatrix.symm b)
    (CStarMatrix.ofMatrix.symm c) (CStarMatrix.ofMatrix.symm d)).conjTranspose.submatrix j j = _
  rw [Matrix.fromBlocks_conjTranspose]
  rfl

private lemma blockEntry {m : ℕ} (p : Mat C n) (i j : Fin (n+m)) :
    blockSum p (0 : Mat C m) i j =
      if hi : i.val < n then if hj : j.val < n then p ⟨_,hi⟩ ⟨_,hj⟩ else 0 else 0 := by
  revert i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) <;>
    simp [blockSum, blocks, Matrix.submatrix_apply, CStarMatrix.zero_apply]

private lemma padEntry {m : ℕ} (h : n ≤ m) (p : Mat C n) (i j : Fin m) :
    zeroPad C h p i j =
      if hi : i.val < n then if hj : j.val < n then p ⟨_,hi⟩ ⟨_,hj⟩ else 0 else 0 :=
  blockEntry (m := m-n) p (Fin.cast (Nat.add_sub_of_le h).symm i)
    (Fin.cast (Nat.add_sub_of_le h).symm j)

lemma padDouble {m : ℕ} (h : n ≤ m) (p : Mat C n) :
    zeroPad C (show n ≤ m+m by omega) p = blockSum (zeroPad C h p) (0 : Mat C m) := by
  apply CStarMatrix.ext_iff.mp
  intro i j
  rw [padEntry, blockEntry]
  split_ifs <;> try omega
  all_goals simp only [padEntry]
  all_goals split_ifs; rfl

private lemma bz : blocks (0 : Mat C n) 0 0 (0 : Mat C n) = 0 := by
  apply CStarMatrix.ext_iff.mp
  intro i j
  change blockSum (0 : Mat C n) (0 : Mat C n) i j = _
  simp [blockEntry, CStarMatrix.zero_apply]

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private lemma columnPath {p q : Mat C n} (hp : Projection C p)
    (v : Mat C n) (hv : star v * v = p) (hw : v * star v = q) :
    JoinedIn {z : Mat C (n+n) | IsStarProjection z}
      (blockSum p (0 : Mat C n)) (blockSum (0 : Mat C n) q) := by
  let x := blocks p 0 0 (0 : Mat C n)
  let y := blocks (0 : Mat C n) 0 v (0 : Mat C n)
  have hx : star x * x = x := by simp [x, bs, bm, hp.1, hp.2]
  have hxx : x * x = x := by simp [x, bm, hp.2]
  have hy : star y * y = x := by simp [x, y, bs, bm, hv]
  have ho : star x * y = 0 := by simp [x, y, bs, bm, bz]
  have h := rotate (x := x) (y := y) (by rw [hx,hxx]) (hy.trans hx.symm) ho
  have ha : x * star x = x := by simp [x, bs, bm, hp.1, hp.2]
  have hb : y * star y = blocks (0 : Mat C n) 0 0 q := by simp [y, bs, bm, hw]
  rw [ha,hb] at h
  exact h

lemma stableIff (x y : Projections C) :
    StableEquivalent C x y ↔ StableProjectionPath C x y := by
  constructor
  · rintro ⟨N,hx,hy,v,⟨hp,hq⟩,hv,hw⟩
    rw [hv] at hp
    rw [hw] at hq
    let q := zeroPad C hy y.2.val
    have hqq : star q * q = q := by rw [show star q = q from hq.1]; exact hq.2
    have hqq' : q * star q = q := by rw [show star q = q from hq.1]; exact hq.2
    obtain ⟨γ,hγ⟩ := (columnPath hp v hv hw).trans (columnPath hq q hqq hqq').symm
    refine ⟨N+N,by omega,by omega,γ,γ.continuous,?_,?_,fun t =>
      ⟨(hγ t).isSelfAdjoint, (hγ t).isIdempotentElem.eq⟩⟩
    · exact γ.source.trans (padDouble hx _).symm
    · exact γ.target.trans (padDouble hy _).symm
  · rintro ⟨N,hx,hy,p,hc,h0,h1,hp⟩
    refine ⟨N,hx,hy,?_⟩
    rw [← h0, ← h1]
    obtain ⟨w,_,_,hw,_⟩ := FramePath.single.{u,0} (Mat C N) p hc
      (fun t => ⟨(hp t).2,(hp t).1⟩)
    have hu : star (w 1) * w 1 = 1 := (hw 1).1.1
    have ha : star (w 1 * p 0) * (w 1 * p 0) = p 0 := by
      rw [star_mul, (hp 0).1, mul_assoc, ← mul_assoc (star _), hu, one_mul, (hp 0).2]
    have hb : w 1 * p 0 * star (w 1 * p 0) = p 1 := by
      rw [star_mul, (hp 0).1, ← mul_assoc, mul_assoc (w 1), (hp 0).2, (hw 1).2]
    exact ⟨_, ⟨ha.symm ▸ hp 0, hb.symm ▸ hp 1⟩, ha,hb⟩

theorem changingFrame : Spec.ChangingFrame.{u,v} :=
  ⟨FramePath.localFrame, FramePath.single, fun _ _ => stableIff⟩

end IndexGeometry.AN10.D01.Frame
