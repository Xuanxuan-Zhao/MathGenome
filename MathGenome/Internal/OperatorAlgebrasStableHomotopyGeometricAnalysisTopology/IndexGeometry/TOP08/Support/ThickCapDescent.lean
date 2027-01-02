import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickCapDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagCap

noncomputable section
namespace IndexGeometry.TOP08.ThickCap
open Classical LocalSpec DualCells FlagComparison FlagCap P202Specs.SingularChains
open CategoryTheory P202Specs.AlexanderWhitney P202.AlexanderWhitney
open scoped Simplicial
universe v
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
  (f : C(N,X)) (L : System.{0,v} X) {n k q : ℕ}
set_option backward.isDefEq.respectTransparency false

namespace Descent

def tailChain (s : S N n) (x : (pull f L).F (pt s)) (g : ⦋q⦌ ⟶ ⦋n⦌) : Cn L q :=
  incl L (restrict (mapped f s) (affine g))
    (move L (mapped f s) (base n) (affine g (base q)) x)

lemma tail_face (s : S N (n+1)) (x : (pull f L).F (pt s))
    (i : Fin (n+2)) (g : ⦋q⦌ ⟶ ⦋n⦌) :
    tailChain f L (face i s) (edge (pull f L) s i x) g =
    tailChain f L s x (g ≫ SimplexCategory.δ i) := by
  unfold tailChain
  rw [affine_comp]
  exact congrArg (fun u => incl L (restrict (mapped f (face i s)) (affine g)) u)
    (DFunLike.congr_fun (move_comp (pull f L) s (faceInclusion i) (base _)
      (base _) (affine g (base q))) x)

lemma tail_d (s : S N n) (x : (pull f L).F (pt s)) (g : ⦋q+1⦌ ⟶ ⦋n⦌) :
    d L q (tailChain f L s x g) =
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val • tailChain f L s x (SimplexCategory.δ i ≫ g) := by
  unfold tailChain
  rw [d_incl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [affine_comp]
  exact congrArg (fun u => (-1 : ℤ)^i.val • incl L (face i (restrict (mapped f s) (affine g))) u)
    (DFunLike.congr_fun (move_comp L (mapped f s) (affine g) (base _)
      (base _) (faceInclusion i (base q))) x)

lemma project_incl (e : k+q=n) (U : Co (integers N) k)
    (s : S N n) (x : (pull f L).F (pt s)) :
    project f L e U (incl (pull f L) s x) =
    (U (front e s) : ℤ) • tailChain f L s x (intervalInclusion k q n e.le) := by
  unfold project incl insertCoeff
  rw [DirectSum.toModule_lof]
  rfl

lemma integral_delta (U : Co (integers N) k) (s : S N (k+1)) (y : Cn L q) :
    (δ (integers N) U s : ℤ) • y =
    ∑ i : Fin (k+2), (-1 : ℤ)^i.val • ((U (face i s) : ℤ) • y) := by
  change (∑ i : Fin (k+2), (-1 : ℤ)^i.val • (U (face i s) : ℤ)) • y = _
  simp only [Finset.sum_smul, smul_assoc]

lemma swap_sign (a : ℤ) (i : ℕ) (z : Cn L q) :
    a • ((-1 : ℤ)^i • z) = (-1 : ℤ)^i • a • z := smul_comm _ _ _

lemma differential (U : Co (integers N) k) (y : Cn (pull f L) (k+q+1)) :
    project f L (q := q) (by omega) (δ (integers N) U) y +
    (-1 : ℤ)^k • d L q (project f L (q := q+1) (by omega) U y) =
    project f L (q := q) rfl U (d (pull f L) (k+q) y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, smul_add, ← ha, ← hb]
    abel
  | of s x =>
    change project f L (q := q) (by omega) (δ (integers N) U) (incl (pull f L) s x) +
      (-1 : ℤ)^k • d L q (project f L (q := q+1) (by omega) U (incl (pull f L) s x)) =
      project f L (q := q) rfl U (d (pull f L) (k+q) (incl (pull f L) s x))
    simp only [d_incl, map_sum, map_zsmul, project_incl, tail_d,
      tail_face, front]
    rw [integral_delta L U, Fin.sum_univ_castSucc (n := k+1), Fin.sum_univ_succ (n := q+1), sum_split k q]
    let a : S N k → ℤ := U
    have au (s : S N k) : (U s : ℤ) = a s := rfl
    simp only [au, smul_add, Finset.smul_sum, swap_sign L (a (interval s 0 k (by omega)))]
    simp only [interval_face_front_left k q s, back_face_left, interval_face_front_right k q s,
      back_face_right, face_interval_front_last k q s, back_zero, Fin.val_castSucc,
      Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul, pow_add, mul_smul,
      neg_one_zsmul, smul_neg, pow_succ]
    abel

lemma kills_support {B : Set N} (e : k+q=n) {U : Co (integers N) k}
    (hu : vanishes (integers N) B U) {y : Cn (pull f L) n}
    (hy : onSet (pull f L) B y) : project f L e U y = 0 := by
  rw [← DirectSum.sum_support_of y, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have h : inside B s := by
    by_contra hn
    exact (DFinsupp.mem_support_iff.mp hs) (hy s hn)
  change project f L e U (incl (pull f L) s (y s)) = 0
  rw [project_incl, hu _ (fun t => h (affine (intervalInclusion 0 k n (by omega)) t))]
  exact zero_smul ℤ _

lemma closed_d {U : Co (integers N) k} (hu : δ (integers N) U = 0)
    (y : Cn (pull f L) (k+q+1)) :
    (-1 : ℤ)^k • d L q (project f L (q := q+1) (by omega) U y) =
    project f L (q := q) rfl U (d (pull f L) (k+q) y) := by
  have hz : project f L (q := q) (by omega) (δ (integers N) U) y = 0 :=
    kills_support f L _ (B := Set.univ) (by rw [hu]; intro s _; rfl)
      (fun s h => (h (fun _ => Set.mem_univ _)).elim)
  exact (zero_add _).symm.trans ((congrArg (· + _) hz.symm).trans (differential f L U y))

end Descent
open Descent

theorem descentProof : projectDescent.{v} := by
  intro N X _ _ f L B k j q e U hu y
  subst j
  constructor
  · cases q with
    | zero => exact fun _ => trivial
    | succ q =>
      intro hy
      apply FlagCap.unsign L k
      have h := (closed_d f L (q := q) hu.2 y).trans
        (kills_support f L (q := q) rfl hu.1 (y := d (pull f L) (k+q) y) hy)
      exact fun s _ => congrArg (fun z : Cn L q => z s) h
  · rintro ⟨w,hw⟩
    refine ⟨(-1 : ℤ)^k • project f L (q := q+1) (by omega) U w, ?_⟩
    rw [map_zsmul, closed_d f L hu.2, ← map_sub, kills_support f L rfl hu.1 hw]
    exact fun _ _ => rfl

end IndexGeometry.TOP08.ThickCap
