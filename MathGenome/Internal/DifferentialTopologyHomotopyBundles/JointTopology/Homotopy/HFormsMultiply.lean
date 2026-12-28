import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormsMultiply
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import Mathlib.Tactic.Ring

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace JointTopology.Homotopy.PL.Integration.Product
open JointTopology.SimpCochain P202Specs.AlexanderWhitney P202.AlexanderWhitney
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {S : SimplexSystem} (I : Integral S)

variable {n : ℕ}
def aw (n p q : ℕ) (e : p+q = n) : A S n →ₗ[ℚ] A S n →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).compl₁₂
    ((I p).comp (S.pull (intervalInclusion 0 p n (by omega))).toAlgHom.toLinearMap)
    ((I q).comp (S.pull (intervalInclusion p q n (by omega))).toAlgHom.toLinearMap)

def defect (n : ℕ) : Local S n := fun p =>
  (LinearMap.compRight ℚ (I n)).comp (LinearMap.mul ℚ (A S n)) -
    if h : p ≤ n then aw I n p (n-p) (by omega) else 0

lemma defect_eq (p q : ℕ) (e : p+q = n) (a b : A S n) :
    defect I n p a b = I n (a*b) - aw I n p q e a b := by
  unfold defect
  rw [dite_eq_left (show p ≤ n by omega)]
  have t : n-p = q := by omega
  subst q
  rfl

def cob (F : Local S n) : Local S (n+1) := fun p =>
  ∑ i : Fin (n+2), (-1 : ℚ)^i.val •
    (F p).compl₁₂ (S.pull (SimplexCategory.δ i)).toAlgHom.toLinearMap
      (S.pull (SimplexCategory.δ i)).toAlgHom.toLinearMap

lemma cob_eq (F : Local S n) (p) (a b : A S (n+1)) :
    cob F p a b = ∑ i : Fin (n+2), (-1 : ℚ)^i.val *
      F p ((S.pull (SimplexCategory.δ i)).toAlgHom a)
          ((S.pull (SimplexCategory.δ i)).toAlgHom b) := by
  simp only [cob, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

lemma aw_chain (hi : Laws S I) (p q : ℕ) (a b : A S (p+q+1))
    (ha : a ∈ (A S (p+q+1)).grade p) (hb : b ∈ (A S (p+q+1)).grade q) :
    aw I _ (p+1) q (show p+1+q = p+q+1 by omega) ((A S _).d a) b +
    (-1 : ℚ)^p * aw I (p+q+1) p (q+1) rfl a ((A S (p+q+1)).d b) =
    ∑ i : Fin (p+q+2), (-1 : ℚ)^i.val *
      aw I _ p q rfl ((S.pull (SimplexCategory.δ i)).toAlgHom a)
          ((S.pull (SimplexCategory.δ i)).toAlgHom b) := by
  have st (k : ℕ) (f : ⦋k+1⦌ ⟶ ⦋p+q+1⦌) (x : A S (p+q+1))
      (hx : x ∈ (A S (p+q+1)).grade k) :=
    hi.2.1 k _ ((S.pull f).graded hx)
  simp only [aw, LinearMap.compl₁₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    show ∀ x y : ℚ, LinearMap.mul ℚ ℚ x y = x*y from fun _ _ => rfl, CDGA.Hom.chain]
  rw [st p _ a ha, st q _ b hb, Fin.sum_univ_castSucc (n := p+1),
    Fin.sum_univ_succ (n := q+1), sum_split p q]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  simp only [← S.composition, front_face_left, back_face_left, front_face_right,
    back_face_right, front_last, back_zero, Fin.val_castSucc, Fin.val_last,
    Fin.val_zero, Fin.val_succ,
    pow_zero, one_mul, pow_add, pow_one, add_mul, mul_add,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [add_assoc, ← add_assoc ( (-1 : ℚ) ^ p * _)]
  simp only [neg_one_mul, mul_neg, neg_add_cancel, zero_add]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intros
  ring

lemma defect_chain (hi : Laws S I) (p q : ℕ) (e : p+q = n) (a b : A S (n+1))
    (ha : a ∈ (A S (n+1)).grade p) (hb : b ∈ (A S (n+1)).grade q) :
    defect I (n+1) (p+1) ((A S _).d a) b +
    (-1 : ℚ)^p * defect I (n+1) p a ((A S _).d b) = cob (defect I n) p a b := by
  subst n
  have st := hi.2.1 _ _ (SetLike.mul_mem_graded ha hb)
  rw [CDGA.leibniz, CDGA.parity_mem _ ha, smul_mul_assoc, map_add, map_smul,
    smul_eq_mul] at st
  simp only [map_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at st
  rw [defect_eq I (p+1) q (by omega), defect_eq I (n := p+q+1) p (q+1) rfl, cob_eq]
  simp only [defect_eq I p q rfl, mul_sub, Finset.sum_sub_distrib]
  rw [← st, ← aw_chain I hi p q a b ha hb]
  ring

-- Pair the two orders of deleting each pair of vertices.
lemma cob_sq (F : Local S n) (p) (a b : A S (n+2)) : cob (cob F) p a b = 0 := by
  simp only [cob_eq, ← S.composition, Finset.mul_sum, ← Finset.sum_product']
  let U := Fin (n+3) × Fin (n+2)
  let s : Finset U := Finset.univ.filter (fun ij : U => ij.1.val ≤ ij.2.val)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl s, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let f : ∀ ij : U, ij ∈ s → U := fun ij h =>
    (ij.2.succ, ij.1.castLT (lt_of_le_of_lt (Finset.mem_filter.mp h).2 ij.2.isLt))
  apply Finset.sum_bij f
  · intro ij h
    simp [s,f]
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g t
    exact Prod.ext (Fin.ext (congrArg (fun x : U => x.2.val) t))
      (Fin.ext (Nat.succ.inj (congrArg (fun x : U => x.1.val) t)))
  · rintro ⟨i,j⟩ h
    simp [s] at h
    have t : i ≠ 0 := by intro z; subst i; simp at h
    refine ⟨(j.castSucc,i.pred t), ?_, ?_⟩
    · simp [s]; omega
    · simp [f]
  · rintro ⟨i,j⟩ h
    have t : i ≤ j.castSucc := Fin.le_def.mpr (Finset.mem_filter.mp h).2
    dsimp [f]
    rw [← SimplexCategory.δ_comp_δ'' t, pow_succ]
    ring

def Closed (F : Local S n) : Prop := ∀ p q : ℕ, p+q+1 = n → ∀ a b : A S n,
  a ∈ (A S n).grade p → b ∈ (A S n).grade q →
  F (p+1) ((A S n).d a) b + (-1 : ℚ)^p * F p a ((A S n).d b) = 0

def Solves (F H : Local S n) : Prop := ∀ p q : ℕ, p+q = n → ∀ a b : A S n,
  a ∈ (A S n).grade p → b ∈ (A S n).grade q →
  H (p+1) ((A S n).d a) b + (-1 : ℚ)^p * H p a ((A S n).d b) = F p a b

lemma solve (F : Local S n) (hc : Closed F) (hv : n = 0 → F 0 1 1 = 0) :
    ∃ H, Solves F H := by
  obtain ⟨ε,h,_,he,_,hd,hz,eq⟩ := C5_12.contraction ⦋n⦌ (S.form ⦋n⦌)
  let B := A S n
  let E : B →ₗ[ℚ] B := (Algebra.linearMap ℚ B).comp ε.toLinearMap
  have Eeq (a : B) : E a = ε a • (1 : B) := Algebra.algebraMap_eq_smul_one _
  have de (a : B) : B.d (E a) = 0 := by rw [Eeq, map_smul, B.d_one, smul_zero]
  have idh (a : B) : h (B.d a) = a - E a - B.d (h a) :=
    eq_sub_of_add_eq' (eq a)
  let H : Local S n := fun p => match p with
    | 0 => (F 0).compl₁₂ E h
    | i+1 => (F i).compl₁₂ h LinearMap.id
  refine ⟨H, ?_⟩
  intro p q e a b ha hb
  cases p with
  | succ i =>
    change F (i+1) (h (B.d a)) b + (-1 : ℚ)^(i+1) * F i (h a) (B.d b) = _
    have t := hc i q (by omega) (h a) b (hd i a ha) hb
    have ea : E a = 0 := by rw [Eeq, he i a ha, zero_smul]
    rw [idh, ea, sub_zero, map_sub, LinearMap.sub_apply, pow_succ]
    change F (i+1) (B.d (h a)) b + (-1 : ℚ)^i * F i (h a) (B.d b) = 0 at t
    rw [eq_neg_of_add_eq_zero_left t]
    ring
  | zero =>
    change F 0 (h (B.d a)) b + (-1 : ℚ)^0 * F 0 (E a) (h (B.d b)) = _
    have aux : F 0 (E a) (h (B.d b)) = F 0 (E a) b := by
      rw [idh, map_sub, map_sub]
      cases q with
      | zero =>
        rw [hz b hb, map_zero, map_zero, sub_zero, Eeq, Eeq, map_smul,
          LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hv (by omega), smul_zero, smul_zero, sub_zero]
      | succ j =>
        have eb : E b = 0 := by rw [Eeq, he j b hb, zero_smul]
        have g : E a ∈ B.grade 0 := by
          rw [Eeq]; exact (B.grade 0).smul_mem _ (SetLike.one_mem_graded B.grade)
        have t := hc 0 j (by omega) (E a) (h b) g (hd j b hb)
        change F 1 (B.d (E a)) (h b) + (-1 : ℚ)^0 * F 0 (E a) (B.d (h b)) = 0 at t
        simp only [de, map_zero, LinearMap.zero_apply, zero_add, pow_zero, one_mul] at t
        rw [eb, map_zero, t, sub_zero, sub_zero]
    rw [aux, idh, hz a ha, map_zero, sub_zero, map_sub, LinearMap.sub_apply,
      pow_zero, one_mul, sub_add_cancel]

structure Stage (n : ℕ) where
  F : Local S n
  H : Local S n
  solved : Solves F H
  compat : ∀ p a b, cob F p a b = cob (defect I n) p a b

def first (hi : Laws S I) : Stage I 0 := by
  have v : defect I 0 0 1 1 = 0 := by
    have h : I 0 1 = 1 := by
      simpa [term, volume, iterate] using hi.1 0 0 (fun _ => 0)
    rw [defect_eq I 0 0 rfl]
    change I 0 (1*1) - I 0 ((S.pull _).toAlgHom 1) * I 0 ((S.pull _).toAlgHom 1) = 0
    simp only [map_one, one_mul, h, sub_self]
  have t := solve (defect I 0) (by intro p q e; omega) (fun _ => v)
  exact ⟨_, t.choose, t.choose_spec, fun _ _ _ => rfl⟩

lemma next_closed (hi : Laws S I) (s : Stage I n) :
    Closed (defect I (n+1) - cob s.H) := by
  intro p q e a b ha hb
  have d := defect_chain I hi p q (show p+q = n by omega) a b ha hb
  have t : cob s.H (p+1) ((A S _).d a) b +
      (-1 : ℚ)^p * cob s.H p a ((A S _).d b) = cob s.F p a b := by
    rw [cob_eq, cob_eq, cob_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    let f := S.pull (SimplexCategory.δ i)
    rw [f.chain, f.chain, ← s.solved p q (by omega) _ _ (f.graded ha) (f.graded hb)]
    ring
  simp only [Pi.sub_apply, LinearMap.sub_apply]
  rw [s.compat] at t
  rw [← t] at d
  rw [mul_sub, sub_add_sub_comm, d, sub_self]

def advance (hi : Laws S I) (s : Stage I n) : Stage I (n+1) := by
  have t := solve _ (next_closed I hi s) (by omega)
  refine ⟨_, t.choose, t.choose_spec, ?_⟩
  intro p a b
  have z := cob_sq s.H p a b
  rw [cob_eq] at z
  rw [cob_eq, cob_eq]
  simp only [Pi.sub_apply, LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib, z, sub_zero]

def stages (hi : Laws S I) : ∀ n, Stage I n :=
  Nat.rec (first I hi) (fun _ => advance I hi)

variable (hi : Laws S I) (Q : PolynomialForms.{u} S) (X : SSet.{u})

lemma local_boundary (hi : Laws S I) (p : ℕ) (a b : (Q.obj X).A)
    (x : X _⦋n⦌) :
    let f := ((Q.obj X).ev ⦋n⦌ x).toAlgHom
    defect I n p (f a) (f b) =
      boundary (fun k => (stages I hi k).H) Q X p a b n x +
      (stages I hi n).F p (f a) (f b) := by
  cases n with
  | zero =>
    change _ = (0 : ℚ) + defect I 0 p _ _
    rw [zero_add]
  | succ n =>
    let f := ((Q.obj X).ev ⦋n+1⦌ x).toAlgHom
    change defect I (n+1) p (f a) (f b) = _ +
      (defect I (n+1) - cob (stages I hi n).H) p (f a) (f b)
    simp only [Pi.sub_apply, LinearMap.sub_apply]
    suffices h : boundary (fun k => (stages I hi k).H) Q X p a b (n+1) x =
        cob (stages I hi n).H p (f a) (f b) by rw [h, add_sub_cancel]
    rw [cob_eq]
    change (∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      eval (fun k => (stages I hi k).H) Q X n p a b (X.δ i x)) = _
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f, eval]
    rw [(Q.obj X).compatible a (SimplexCategory.δ i) x,
        (Q.obj X).compatible b (SimplexCategory.δ i) x]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl

theorem homotopy : homotopySpec.{u} := by
  intro T J hj
  refine ⟨fun k => (stages J hj k).H, ?_⟩
  intro P K
  constructor
  · intro p q a b ha hb x
    let f := (P.obj K).ev ⦋p+q⦌ x
    have t := local_boundary J P K hj p a b x
    dsimp only at t
    rw [defect_eq J p q rfl, ← (stages J hj (p+q)).solved p q rfl _ _
      (f.graded ha) (f.graded hb)] at t
    simp only [aw, LinearMap.compl₁₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      show ∀ x y : ℚ, LinearMap.mul ℚ ℚ x y = x*y from fun _ _ => rfl] at t
    rw [(P.obj K).compatible a (intervalInclusion 0 p (p+q) (by omega)) x,
      (P.obj K).compatible b (intervalInclusion p q (p+q) (by omega)) x] at t
    simp only [cup, eval, map_mul, CDGA.Hom.chain, add_assoc]
    exact t
  · intro L n p a b h x hx
    unfold eval
    rcases h with h | h
    · rw [h n x hx, map_zero, LinearMap.zero_apply]
    · rw [h n x hx, map_zero]

end JointTopology.Homotopy.PL.Integration.Product
