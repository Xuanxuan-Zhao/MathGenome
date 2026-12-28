import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeAlgebra
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Algebra.Operations

noncomputable section
open scoped DirectSum TensorProduct
namespace JointTopology.Homotopy.HFreeAlgebra.Signed
open GradedTensorProduct
variable (A B : CDGA)

abbrev ProdAlg := A.grade ᵍ⊗[ℚ] B.grade
abbrev castTensor := GradedTensorProduct.of ℚ A.grade B.grade

def total (n : ℕ) : Submodule ℚ (ProdAlg A B) :=
  Submodule.span ℚ {z | ∃ i j : ℕ, i+j = n ∧
    ∃ a ∈ A.grade i, ∃ b ∈ B.grade j, z = castTensor A B (a ⊗ₜ[ℚ] b)}

theorem pure_mem {i j} {a : A} {b : B} (ha : a ∈ A.grade i) (hb : b ∈ B.grade j) :
    castTensor A B (a ⊗ₜ[ℚ] b) ∈ total A B (i+j) :=
  Submodule.subset_span ⟨i,j,rfl,a,ha,b,hb,rfl⟩

theorem signed_mul {i j} (a : A) {b : B} {c : A} (d : B)
    (hb : b ∈ B.grade i) (hc : c ∈ A.grade j) :
    castTensor A B (a ⊗ₜ[ℚ] b) * castTensor A B (c ⊗ₜ[ℚ] d) =
      ((-1 : ℚ)^(i*j)) • castTensor A B ((a*c) ⊗ₜ[ℚ] (b*d)) := by
  have h := tmul_coe_mul_coe_tmul A.grade B.grade a ⟨b,hb⟩ ⟨c,hc⟩ d
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ] at h
  simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one] using h

instance totalMonoid : SetLike.GradedMonoid (total A B) where
  one_mem := by
    change (1 : ProdAlg A B) ∈ total A B 0
    rw [← GradedTensorProduct.of_one A.grade B.grade, Algebra.TensorProduct.one_def]
    exact Submodule.subset_span ⟨0,0,rfl,1,SetLike.one_mem_graded A.grade,1,SetLike.one_mem_graded B.grade,rfl⟩
  mul_mem := by
    intro i j a b ha hb
    refine Submodule.span_induction₂
      (p := fun x y _ _ => x*y ∈ total A B (i+j)) ?_
      (by intros; simp) (by intros; simp)
      (by intros; rw [add_mul]; exact add_mem ‹_› ‹_›)
      (by intros; rw [mul_add]; exact add_mem ‹_› ‹_›)
      (by intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›)
      (by intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›) ha hb
    rintro _ _ ⟨p,q,rfl,x,hx,y,hy,rfl⟩ ⟨s,t,rfl,z,hz,w,hw,rfl⟩
    rw [signed_mul A B x w hy hz, add_add_add_comm]
    exact Submodule.smul_mem _ _ (pure_mem A B (SetLike.mul_mem_graded hx hz)
      (SetLike.mul_mem_graded hy hw))

def pairMap (i j : ℕ) : A.grade i ⊗[ℚ] B.grade j →ₗ[ℚ] total A B (i+j) :=
  ((castTensor A B).toLinearMap.comp
    (TensorProduct.map (A.grade i).subtype (B.grade j).subtype)).codRestrict (total A B (i+j)) (by
      intro x
      induction x using TensorProduct.inductionOn with
      | add _ _ h k => rw [map_add]; exact add_mem h k
      | tmul a b => exact pure_mem A B a.property b.property)

abbrev family := fun n => ↥(total A B n)

def split : ProdAlg A B →ₗ[ℚ] ⨁ n, family A B n :=
  (DirectSum.toModule ℚ (ℕ × ℕ) _ (fun ij =>
    (DirectSum.lof ℚ ℕ (family A B) (ij.1+ij.2)).comp (pairMap A B ij.1 ij.2))).comp
    ((auxEquiv ℚ A.grade B.grade).trans
      (TensorProduct.directSum ℚ ℚ (fun i => ↥(A.grade i)) (fun j => ↥(B.grade j)))).toLinearMap

theorem split_pure {i j} {a : A} {b : B} (ha : a ∈ A.grade i) (hb : b ∈ B.grade j) :
    split A B (castTensor A B (a ⊗ₜ[ℚ] b)) =
    DirectSum.lof ℚ ℕ (family A B) (i+j) ⟨_,pure_mem A B ha hb⟩ := by
  unfold split castTensor
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
    auxEquiv_tmul A.grade B.grade a b, DirectSum.decompose_of_mem _ ha,
    DirectSum.decompose_of_mem _ hb, ← DirectSum.lof_eq_of ℚ, ← DirectSum.lof_eq_of ℚ,
    TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof]
  rfl

theorem split_mem (n) (x : ProdAlg A B) (hx : x ∈ total A B n) :
    split A B x = DirectSum.lof ℚ ℕ (family A B) n ⟨x,hx⟩ := by
  induction hx using Submodule.span_induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y _ _ h k => rw [map_add,h,k,← map_add]; rfl
  | smul r x _ h => rw [map_smul,h,← map_smul]; rfl
  | mem x hx =>
    obtain ⟨i,j,rfl,a,ha,b,hb,rfl⟩ := hx
    exact split_pure A B ha hb

theorem join_split (z : ProdAlg A B) :
    DirectSum.coeLinearMap (total A B) (split A B z) = z := by
  obtain ⟨x,rfl⟩ := (castTensor A B).surjective z
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn A.grade with
    | zero => simp
    | add _ _ h k => rw [TensorProduct.add_tmul,map_add,map_add,map_add,h,k]
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn B.grade with
      | zero => simp
      | add _ _ h k => rw [TensorProduct.tmul_add,map_add,map_add,map_add,h,k]
      | @homogeneous j b =>
        rw [split_pure A B a.property b.property,DirectSum.coeLinearMap_lof]

instance totalGrading : GradedAlgebra (total A B) where
  decompose' := split A B
  left_inv := join_split A B
  right_inv := by
    suffices (split A B).comp (DirectSum.coeLinearMap (total A B)) = LinearMap.id from
      DFunLike.congr_fun this
    apply DirectSum.linearMap_ext ℚ
    intro i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,DirectSum.coeLinearMap_lof,LinearMap.id_apply]
    exact split_mem A B i x x.property

private theorem sign_eq (p q s t : ℕ) :
    ((-1 : ℚ)^(q*s) * (-1)^(p*s)) * (-1)^(q*t) =
    (-1)^((p+q)*(s+t)) * (-1)^(t*p) := by
  simp only [← pow_add]
  rw [show (p+q)*(s+t)+t*p = q*s+p*s+q*t+2*(t*p) by ring, pow_add _ _ (2*(t*p)),
    pow_mul _ 2, neg_one_sq, one_pow, mul_one]

theorem totalComm {i j a b} (ha : a ∈ total A B i) (hb : b ∈ total A B j) :
    a*b = ((-1 : ℚ)^(i*j)) • (b*a) := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ => x*y = ((-1 : ℚ)^(i*j)) • (y*x)) ?_
    (by intros; simp) (by intros; simp)
    (by intros; simp_all only [add_mul, mul_add, smul_add])
    (by intros; simp_all only [add_mul, mul_add, smul_add])
    (by intro r x y _ _ h; rw [smul_mul_assoc, h, mul_smul_comm, smul_comm])
    (by intro r x y _ _ h; rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]) ha hb
  rintro _ _ ⟨p,q,rfl,x,hx,y,hy,rfl⟩ ⟨s,t,rfl,z,hz,w,hw,rfl⟩
  rw [signed_mul A B x w hy hz, signed_mul A B z y hw hx, A.comm hx hz, B.comm hy hw,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
    smul_smul, smul_smul, smul_smul, sign_eq]

abbrev model : CDGA where
  Carrier := ProdAlg A B
  grade := total A B
  comm := totalComm A B
  d := 0
  degree := by intros; exact zero_mem _
  square := by simp
  leibniz := by simp

end JointTopology.Homotopy.HFreeAlgebra.Signed
end
noncomputable section
open scoped DirectSum TensorProduct
namespace JointTopology.Homotopy.HFreeAlgebra
universe u v w
variable (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
variable {R : Type v} [Semiring R] [Algebra ℚ R]

theorem gen_ext {F G : Lambda V →ₐ[ℚ] R}
    (h : ∀ i x, F (generator V i x) = G (generator V i x)) : F = G := by
  apply RingQuot.ringQuot_ext' ℚ
  apply TensorAlgebra.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro i
  exact LinearMap.ext (h i)

theorem lift_exists : ∀ (S : Type v) [Semiring S] [Algebra ℚ S] (f : ∀ i, V i →ₗ[ℚ] S),
    (∀ i j x y, f i x * f j y = ((-1 : ℚ)^(i*j)) • (f j y * f i x)) →
    ∃! F : Lambda V →ₐ[ℚ] S, ∀ i x, F (generator V i x) = f i x := by
  intro S _ _ f hf
  let L := TensorAlgebra.lift ℚ (DirectSum.toModule ℚ ℕ S f)
  have hl (i) (x : V i) : L (letter V i x) = f i x := by
    simp [L, letter]
  have hr : ∀ ⦃x y⦄, GradedRelation V x y → L x = L y := by
    rintro _ _ ⟨i,j,x,y⟩
    simp only [map_mul, map_smul, hl, hf i j x y]
  let F := RingQuot.liftAlgHom ℚ (s := GradedRelation V) ⟨L,hr⟩
  have hF (i) (x : V i) : F (generator V i x) = f i x :=
    (RingQuot.liftAlgHom_mkAlgHom_apply ℚ L hr _).trans (hl i x)
  exact ⟨F,hF,fun G hG => gen_ext V fun i x => (hG i x).trans (hF i x).symm⟩

theorem universal : Universal.{u,v} V := fun S _ _ => lift_exists V S

theorem swap (i j) (x : V i) (y : V j) :
    generator V i x * generator V j y =
    ((-1 : ℚ)^(i*j)) • (generator V j y * generator V i x) := by
  have h := RingQuot.mkAlgHom_rel ℚ (GradedRelation.swap i j x y)
  rw [map_mul, map_smul, map_mul] at h
  exact h

theorem gen_mem (i) (x : V i) : generator V i x ∈ lambdaGrade V i :=
  Submodule.subset_span (show Monomial V i _ by
    simpa using Monomial.cons i x Monomial.unit)

theorem finitePieces : FinitePieces V := by
  intro hz hf n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let M (i : Fin n) := LinearMap.range (generator V (n-i.val)) * lambdaGrade V i.val
    let N : Submodule ℚ (Lambda V) := Submodule.span ℚ {1} ⊔ iSup M
    have hN : N.FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_iSup M fun i =>
      (Submodule.fg_range _).mul ((Submodule.fg_iff_finiteDimensional _).mpr (ih _ i.isLt)))
    have h : lambdaGrade V n ≤ N := by
      apply Submodule.span_le.mpr
      intro x hx
      change Monomial V n x at hx
      cases hx with
      | unit => exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
      | @cons j w i x hw =>
        by_cases hi : i = 0
        · subst i
          rw [Subsingleton.elim x 0, map_zero, zero_mul]
          exact zero_mem _
        apply Submodule.mem_sup_right
        apply Submodule.mem_iSup_of_mem (⟨j,by omega⟩ : Fin (i+j))
        dsimp [M]
        rw [Nat.add_sub_cancel]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (Submodule.subset_span hw)
    have := (Submodule.fg_iff_finiteDimensional _).mp hN
    exact FiniteDimensional.of_injective (V₂ := ↥N) (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem mono_mul {i j a b} (ha : Monomial V i a) (hb : Monomial V j b) :
    Monomial V (i+j) (a*b) := by
  induction ha with
  | unit => simpa
  | cons k x _ ih => rw [mul_assoc, Nat.add_assoc]; exact .cons k x ih

instance gradedMul : SetLike.GradedMonoid (lambdaGrade V) where
  one_mem := Submodule.subset_span Monomial.unit
  mul_mem := by
    intro i j a b ha hb
    exact Submodule.span_induction₂
      (p := fun x y _ _ => x*y ∈ lambdaGrade V (i+j))
      (fun _ _ hx hy => Submodule.subset_span (mono_mul V hx hy))
      (by intros; simp) (by intros; simp)
      (by intros; rw [add_mul]; exact add_mem ‹_› ‹_›)
      (by intros; rw [mul_add]; exact add_mem ‹_› ‹_›)
      (by intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›)
      (by intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›) ha hb

theorem gen_comm (i) (x : V i) {j b} (hb : Monomial V j b) :
    generator V i x * b = ((-1 : ℚ)^(i*j)) • (b * generator V i x) := by
  induction hb with
  | unit => simp
  | cons k y _ ih =>
    rw [← mul_assoc, swap, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
      smul_smul, ← pow_add, ← Nat.mul_add, mul_assoc]

theorem mono_comm {i j a b} (ha : Monomial V i a) (hb : Monomial V j b) :
    a*b = ((-1 : ℚ)^(i*j)) • (b*a) := by
  induction ha with
  | unit => simp
  | cons k x _ ih =>
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, gen_comm V k x hb,
      smul_mul_assoc, smul_smul, ← pow_add, Nat.add_comm (_*j), ← Nat.add_mul, mul_assoc]

theorem gradedComm {i j a b} (ha : a ∈ lambdaGrade V i) (hb : b ∈ lambdaGrade V j) :
    a*b = ((-1 : ℚ)^(i*j)) • (b*a) := by
  exact Submodule.span_induction₂
    (p := fun x y _ _ => x*y = ((-1 : ℚ)^(i*j)) • (y*x))
    (fun _ _ hx hy => mono_comm V hx hy)
    (by intros; simp) (by intros; simp)
    (by intros; simp_all only [add_mul, mul_add, smul_add])
    (by intros; simp_all only [add_mul, mul_add, smul_add])
    (by intro r x y _ _ h; rw [smul_mul_assoc, h, mul_smul_comm, smul_comm])
    (by intro r x y _ _ h; rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]) ha hb

abbrev Pieces := fun i => ↥(lambdaGrade V i)

def pack (i) : V i →ₗ[ℚ] ⨁ j, ↥(lambdaGrade V j) :=
  (DirectSum.lof ℚ ℕ (Pieces V) i).comp ((generator V i).codRestrict _ (gen_mem V i))

theorem pack_swap (i j) (x : V i) (y : V j) :
    pack V i x * pack V j y = ((-1 : ℚ)^(i*j)) • (pack V j y * pack V i x) := by
  simp only [pack, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of,
    ← DirectSum.of_smul]
  have aux {n m : ℕ} (a : Pieces V n) (b : Pieces V m) (e : n = m)
      (h : a.val = b.val) : DirectSum.of (Pieces V) n a = DirectSum.of (Pieces V) m b := by
    subst m
    exact congrArg _ (Subtype.ext h)
  exact aux _ _ (Nat.add_comm i j) (swap V i j x y)

instance graded : GradedAlgebra (lambdaGrade V) := by
  let F := (lift_exists.{u,u} V (⨁ j, ↥(lambdaGrade V j)) (pack V) (pack_swap V)).choose
  have hF : ∀ i x, F (generator V i x) = pack V i x :=
    (lift_exists.{u,u} V (⨁ j, ↥(lambdaGrade V j)) (pack V) (pack_swap V)).choose_spec.1
  refine GradedAlgebra.ofAlgHom _ F (gen_ext V ?_) ?_
  · intro i x
    rw [AlgHom.comp_apply, hF]
    exact DirectSum.coeAlgHom_of _ _ _
  · rintro i ⟨x,hx⟩
    change F x = DirectSum.lof ℚ ℕ (Pieces V) i ⟨x,hx⟩
    induction hx using Submodule.span_induction with
    | zero => exact (map_zero F).trans (map_zero _).symm
    | add x y _ _ h k => rw [map_add,h,k,← map_add]; rfl
    | smul r x _ h => rw [map_smul,h,← map_smul]; rfl
    | mem x hx =>
      change Monomial V i x at hx
      induction hx with
      | unit => rw [map_one]; rfl
      | cons k y _ ih =>
        rw [map_mul,hF,ih]
        exact DirectSum.of_mul_of _ _

theorem grading : Grading V := ⟨⟨graded V⟩,fun _ _ _ _ => gradedComm V⟩
section Differential
variable (T : CDGA.{w})

abbrev Op := Module.End ℚ (T × T)

def tri (n : ℕ) (a d : T) : Op T where
  toFun z := (a*z.1, d*z.1 + ((-1 : ℚ)^n) • (a*z.2))
  map_add' := by intros; simp [mul_add, smul_add, add_add_add_comm]
  map_smul' := by intro q z; simp [smul_add]; try rw [smul_comm q]

theorem tri_mul (i j) (a d b e : T) :
    tri T i a d * tri T j b e =
    tri T (i+j) (a*b) (d*b + ((-1 : ℚ)^i) • (a*e)) := by
  apply LinearMap.ext
  intro z
  simp [tri, mul_assoc, add_mul, mul_add, smul_add,
    smul_smul, pow_add, add_assoc]

theorem tri_smul (i) (a d : T) (q : ℚ) :
    q • tri T i a d = tri T i (q • a) (q • d) := by
  apply LinearMap.ext
  intro z
  simp [tri, smul_add]
  try rw [smul_comm q]

theorem tri_add (i) (a d b e : T) :
    tri T i a d + tri T i b e = tri T i (a+b) (d+e) := by
  apply LinearMap.ext
  intro z
  simp [tri, add_mul, smul_add, add_add_add_comm]

theorem tri_swap {i j} {a d b e : T}
    (ha : a ∈ T.grade i) (hd : d ∈ T.grade (i+1))
    (hb : b ∈ T.grade j) (he : e ∈ T.grade (j+1)) :
    tri T i a d * tri T j b e =
    ((-1 : ℚ)^(i*j)) • (tri T j b e * tri T i a d) := by
  rw [tri_mul, tri_mul, tri_smul, Nat.add_comm j i, T.comm ha hb]
  congr 1
  rw [T.comm hd hb, T.comm ha he, smul_add, smul_smul, smul_smul,
    Nat.add_mul, Nat.mul_add, one_mul, mul_one, pow_add, pow_add, add_comm]
  have h : (-1 : ℚ)^i * ((-1)^ (i*j) * (-1)^i) = (-1)^(i*j) := by
    rw [mul_left_comm, ← mul_pow]; simp
  rw [h]

def recover : Op T →ₗ[ℚ] T :=
  (LinearMap.snd ℚ T T).comp (LinearMap.applyₗ (R := ℚ) (M₂ := T × T) (1,0))

@[simp] theorem recover_tri (n) (a d : T) : recover T (tri T n a d) = d := by
  simp [recover, tri]

def triangular (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℚ W]
    (a d : W →ₗ[ℚ] T) : W →ₗ[ℚ] Op T where
  toFun x := tri T n (a x) (d x)
  map_add' := by intros; rw [map_add,map_add,tri_add]
  map_smul' := by intros; rw [map_smul,map_smul,RingHom.id_apply,tri_smul]

variable (r : Lambda V →ₐ[ℚ] T)
    (hr : ∀ i x, r (generator V i x) ∈ T.grade i)
    (δ : ∀ i, V i →ₗ[ℚ] T) (hδ : ∀ i x, δ i x ∈ T.grade (i+1))

include hr hδ in
theorem tri_lift :
    ∃ F : Lambda V →ₐ[ℚ] Op T, ∀ i x, F (generator V i x) =
      tri T i (r (generator V i x)) (δ i x) :=
  (universal V (Op T) (fun i => triangular T i (r.toLinearMap.comp (generator V i)) (δ i))
    (fun i j x y => tri_swap T (hr i x) (hδ i x) (hr j y) (hδ j y))).exists

include hr hδ in
theorem along :
    ∃ D : Lambda V →ₗ[ℚ] T, (∀ i x, D (generator V i x) = δ i x) ∧
      (∀ i a, a ∈ lambdaGrade V i → r a ∈ T.grade i ∧ D a ∈ T.grade (i+1) ∧
      ∀ b, D (a*b) = D a * r b + ((-1 : ℚ)^i) • (r a * D b)) := by
  obtain ⟨F,hF⟩ := tri_lift V T r hr δ hδ
  let D := (recover T).comp F.toLinearMap
  have hg (i) (x : V i) : D (generator V i x) = δ i x := by
    simp [D,hF]
  have hh (i) (a) (ha : a ∈ lambdaGrade V i) :
      r a ∈ T.grade i ∧ D a ∈ T.grade (i+1) ∧ F a = tri T i (r a) (D a) := by
    induction ha using Submodule.span_induction with
    | zero =>
      simp only [map_zero, zero_mem, true_and]
      apply LinearMap.ext
      intro z
      simp [tri]
      rfl
    | add a b _ _ h k =>
      rw [map_add,map_add,map_add,h.2.2,k.2.2,tri_add]
      exact ⟨add_mem h.1 k.1, add_mem h.2.1 k.2.1,rfl⟩
    | smul q a _ h =>
      rw [map_smul,map_smul,map_smul,h.2.2,tri_smul]
      exact ⟨Submodule.smul_mem _ _ h.1,Submodule.smul_mem _ _ h.2.1,rfl⟩
    | mem a ha =>
      change Monomial V i a at ha
      induction ha with
      | unit =>
        have ho : (1 : Op T) = tri T 0 1 0 := by
          apply LinearMap.ext
          intro z
          simp [tri]
        have hd : D 1 = 0 := by simp [D,ho]
        rw [hd,map_one,map_one]
        exact ⟨SetLike.one_mem_graded _,zero_mem _,ho⟩
      | @cons j b k x _ ih =>
        have eq := congrArg (recover T) (map_mul F (generator V k x) b)
        rw [hF,ih.2.2,tri_mul,recover_tri] at eq
        change D _ = _ at eq
        rw [eq,map_mul,map_mul,hF,ih.2.2,tri_mul]
        refine ⟨SetLike.mul_mem_graded (hr k x) ih.1,add_mem ?_ ?_,rfl⟩
        · rw [show k+j+1 = k+1+j by omega]
          exact SetLike.mul_mem_graded (hδ k x) ih.1
        · rw [Nat.add_assoc]
          exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hr k x) ih.2.1)
  have fst (b) : (F b (1,0)).1 = r b := by
    induction b using DirectSum.Decomposition.inductionOn (lambdaGrade V) with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | @homogeneous j x => rw [(hh j x x.property).2.2]; simp [tri]
  refine ⟨D,hg,fun i a ha => ⟨(hh i a ha).1,(hh i a ha).2.1,fun b => ?_⟩⟩
  change recover T (F (a*b)) = _
  rw [map_mul,(hh i a ha).2.2]
  change D a * (F b (1,0)).1 + ((-1 : ℚ)^i) • (r a * D b) = _
  rw [fst]

theorem square_mul (D : T →ₗ[ℚ] T) (hD : IsDifferential T.grade D)
    {i a b} (ha : a ∈ T.grade i) (h : D (D a) = 0) (k : D (D b) = 0) :
    D (D (a*b)) = 0 := by
  rw [hD.2 i a ha,map_add,map_smul,hD.2 _ _ (hD.1 i a ha),hD.2 i a ha,h,k,pow_succ]
  simp

abbrev plain : CDGA where
  Carrier := Lambda V
  grade := lambdaGrade V
  comm := gradedComm V
  d := 0
  degree := by intros; exact zero_mem _
  square := by simp
  leibniz := by simp

theorem deriv_one (D : T →ₗ[ℚ] T) (h : IsDifferential T.grade D) : D 1 = 0 := by
  have e := h.2 0 1 (SetLike.one_mem_graded _) 1
  simp at e
  exact e

theorem extension : Extension V := by
  intro g hg
  obtain ⟨D,hD,h⟩ := along V (plain V) (AlgHom.id ℚ (Lambda V)) (gen_mem V) g hg
  have hd : IsDifferential (lambdaGrade V) D :=
    ⟨fun i a ha => (h i a ha).2.1,fun i a ha => (h i a ha).2.2⟩
  refine ⟨D,⟨hd,hD,?_⟩,?_⟩
  · intro hs a
    induction a using DirectSum.Decomposition.inductionOn (lambdaGrade V) with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | @homogeneous i a =>
      obtain ⟨a,ha⟩ := a
      change D (D a) = 0
      induction ha using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h k => simp [h,k]
      | smul _ _ _ h => simp [h]
      | mem a ha =>
        change Monomial V i a at ha
        induction ha with
        | unit => rw [deriv_one (plain V) D hd,map_zero]
        | cons k x _ ih =>
          exact square_mul (plain V) D hd (gen_mem V k x) (by rw [hD,hs]) ih
  · rintro L ⟨hl,hlg,_⟩
    apply LinearMap.ext
    intro a
    induction a using DirectSum.Decomposition.inductionOn (lambdaGrade V) with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | @homogeneous i a =>
      obtain ⟨a,ha⟩ := a
      change L a = D a
      induction ha using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h k => simp [h,k]
      | smul _ _ _ h => simp [h]
      | mem a ha =>
        change Monomial V i a at ha
        induction ha with
        | unit => rw [deriv_one (plain V) L hl,deriv_one (plain V) D hd]
        | cons k x _ ih =>
          rw [hl.2 _ _ (gen_mem V k x), hd.2 _ _ (gen_mem V k x),hlg,hD,ih]

variable (A : CDGA.{v}) (l : A →ₐ[ℚ] T)
    (hl : ∀ i a, a ∈ A.grade i → l a ∈ T.grade i)
    (e : (A ⊗[ℚ] Lambda V) ≃ₗ[ℚ] T) (he : ∀ a b, e (a ⊗ₜ[ℚ] b) = l a * r b)

include he in
theorem tensor_ind (P : T → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (pure : ∀ i a, a ∈ A.grade i → ∀ j b, b ∈ lambdaGrade V j → P (l a * r b)) :
    ∀ z, P z := by
  intro z
  obtain ⟨z,rfl⟩ := e.surjective z
  induction z using TensorProduct.inductionOn with
  | add x y h k => rw [map_add]; exact add _ _ h k
  | tmul a b =>
    rw [he]
    induction a using DirectSum.Decomposition.inductionOn A.grade with
    | zero => simpa
    | add _ _ h k => rw [map_add,add_mul]; exact add _ _ h k
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn (lambdaGrade V) with
      | zero => simpa
      | add _ _ h k => rw [map_add,mul_add]; exact add _ _ h k
      | @homogeneous j b => exact pure i a a.property j b b.property

def combine (d : Lambda V →ₗ[ℚ] T) : T →ₗ[ℚ] T :=
  ((LinearMap.mul' ℚ T).comp
    (TensorProduct.map (l.toLinearMap.comp A.d) r.toLinearMap +
     TensorProduct.map (l.toLinearMap.comp (parity A.grade)) d)).comp e.symm.toLinearMap

include he in
theorem combine_pure (d : Lambda V →ₗ[ℚ] T) {i a} (ha : a ∈ A.grade i) (b) :
    combine V T r A l e d (l a * r b) =
      l (A.d a) * r b + ((-1 : ℚ)^i) • (l a * d b) := by
  rw [← he]
  simp [combine,A.parity_mem ha]

include he hl in
theorem tensor_hom_ind (n) (P : T → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (hrg : ∀ j b, b ∈ lambdaGrade V j → r b ∈ T.grade j)
    (pure : ∀ i a, a ∈ A.grade i → ∀ j b, b ∈ lambdaGrade V j → n = i+j → P (l a * r b)) :
    ∀ z ∈ T.grade n, P z := by
  intro z hz
  suffices ∀ y, P (GradedAlgebra.proj T.grade n y) by
    simpa only [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ hz,
      DirectSum.of_eq_same] using this z
  refine tensor_ind V T r A l e he _ (by simpa) (fun x y h k => by rw [map_add]; exact add _ _ h k) ?_
  intro i a ha j b hb
  rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem _
    (SetLike.mul_mem_graded (hl i a ha) (hrg j b hb))]
  by_cases h : n = i+j
  · subst n
    rw [DirectSum.of_eq_same]
    exact pure i a ha j b hb rfl
  · rw [DirectSum.of_eq_of_ne _ _ _ h]
    exact zero

theorem cross {S : Type*} [Ring S] [Algebra ℚ S] (a b c d : S) (q : ℚ)
    (h : b*c = q • (c*b)) : a*b*(c*d) = q • (a*c*(b*d)) := by
  rw [mul_assoc, ← mul_assoc b,h,smul_mul_assoc,mul_smul_comm,mul_assoc,mul_assoc]

include hl he in
theorem relative_rule (d : Lambda V →ₗ[ℚ] T)
    (hd : ∀ i a, a ∈ lambdaGrade V i → r a ∈ T.grade i ∧ d a ∈ T.grade (i+1) ∧
      ∀ b, d (a*b) = d a * r b + ((-1 : ℚ)^i) • (r a * d b)) :
    IsDifferential T.grade (combine V T r A l e d) := by
  let D := combine V T r A l e d
  have cp := @combine_pure V _ _ T r A l e he d
  have rg := fun j b hb => (hd j b hb).1
  constructor
  · intro n
    refine tensor_hom_ind V T r A l hl e he n _ (by simp)
      (fun x y h k => by rw [map_add]; exact add_mem h k) rg ?_
    rintro i a ha j b hb rfl
    rw [cp ha]
    apply add_mem
    · rw [show i+j+1 = i+1+j by omega]
      exact SetLike.mul_mem_graded (hl _ _ (A.degree ha)) (rg j b hb)
    · rw [Nat.add_assoc]
      exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hl i a ha) (hd j b hb).2.1)
  · intro n
    refine tensor_hom_ind V T r A l hl e he n _ (by simp) ?_ rg ?_
    · intro x y h k b
      rw [add_mul,map_add,h,k,map_add,add_mul,add_mul,smul_add,add_add_add_comm]
    rintro i a ha j b hb rfl
    refine tensor_ind V T r A l e he _ (by simp) ?_ ?_
    · intro x y h k
      rw [mul_add,map_add,h,k,mul_add,map_add,mul_add,smul_add,add_add_add_comm]
    intro k c hc m f hf
    let L := fun (i : ℕ) (a : A) => tri T i (l a) (l (A.d a))
    let R := fun (j : ℕ) (b : Lambda V) => tri T j (r b) (d b)
    have pair (i a) (ha : a ∈ A.grade i) (j b) :
        L i a * R j b = tri T (i+j) (l a * r b) (D (l a * r b)) := by
      unfold L R D
      rw [tri_mul,cp ha]
    have ll : L i a * L k c = L (i+k) (a*c) := by
      unfold L
      rw [tri_mul,A.leibniz,A.parity_mem ha,map_add,map_mul,map_mul,smul_mul_assoc,map_smul,map_mul]
    have rr : R j b * R m f = R (j+m) (b*f) := by
      unfold R
      rw [tri_mul,map_mul,(hd j b hb).2.2]
    have eq := cross (L i a) (R j b) (L k c) (R m f) ((-1 : ℚ)^(j*k))
      (tri_swap T (rg j b hb) (hd j b hb).2.1 (hl k c hc) (hl _ _ (A.degree hc)))
    rw [ll,rr,pair _ _ ha,pair _ _ hc,pair _ _ (SetLike.mul_mem_graded ha hc),tri_mul] at eq
    have eq' := congrArg (recover T) eq
    rw [recover_tri,map_smul,recover_tri,map_mul l,map_mul r] at eq'
    rw [cross _ _ _ _ _ (T.comm (rg j b hb) (hl k c hc)),map_smul]
    exact eq'.symm

theorem relativeExtension : RelativeExtension.{u,v,w} V := by
  intro B S f g hf hg E hE Δ hΔ
  obtain ⟨d,hgδ,hd⟩ := along V S g hg Δ hΔ
  let D := combine V S g B f E d
  have hD : IsDifferential S.grade D := relative_rule V S g B f hf E hE d hd
  have ho : d 1 = 0 := by
    have t := (hd 0 1 (SetLike.one_mem_graded _)).2.2 1
    simpa using t.symm
  have hleft (a) : D (f a) = f (B.d a) := by
    induction a using DirectSum.Decomposition.inductionOn B.grade with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | @homogeneous i a =>
      simpa [D,ho] using combine_pure V S g B f E hE d a.property 1
  have hright (i x) : D (g (generator V i x)) = Δ i x := by
    simpa [D,B.d_one,hgδ] using combine_pure V S g B f E hE d
      (SetLike.one_mem_graded B.grade) (generator V i x)
  refine ⟨D,⟨hD,hleft,hright,?_⟩,?_⟩
  · intro hs
    refine tensor_ind V S g B f E hE _ (by simp) (by intros; simp_all only [map_add,add_zero]) ?_
    intro i a ha j b hb
    apply square_mul S D hD (hf i a ha) (by rw [hleft,hleft,B.square,map_zero])
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => simp [h,k]
    | smul _ _ _ h => simp [h]
    | mem b hb =>
      change Monomial V j b at hb
      induction hb with
      | unit => rw [map_one,deriv_one S D hD,map_zero]
      | cons k x _ ih =>
        rw [map_mul]
        exact square_mul S D hD (hg k x) (by rw [hright,hs]) ih
  · rintro L ⟨hL,hfL,hgL,_⟩
    apply LinearMap.ext
    refine tensor_ind V S g B f E hE _ (by simp) (fun x y h k => by simp [h,k]) ?_
    intro i a ha j b hb
    have eq : L (g b) = D (g b) := by
      induction hb using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h k => simp [h,k]
      | smul _ _ _ h => simp [h]
      | mem b hb =>
        change Monomial V j b at hb
        induction hb with
        | unit => rw [map_one,deriv_one S L hL,deriv_one S D hD]
        | cons k x _ ih =>
          rw [map_mul,hL.2 _ _ (hg k x),hD.2 _ _ (hg k x),hgL,hright,ih]
    rw [hL.2 _ _ (hf i a ha),hD.2 _ _ (hf i a ha),hfL,hleft,eq]

end Differential
section Basis
open Algebra.TensorProduct
variable (I : ℕ → Type v) (b : ∀ i, Module.Basis (I i) ℚ (V i))
abbrev P := MvPolynomial (E I) ℚ
abbrev X := ExteriorAlgebra ℚ (O I →₀ ℚ)
abbrev PX := P I ⊗[ℚ] X I

def evenVar (a : E I) : PX I := MvPolynomial.X a ⊗ₜ[ℚ] (1 : X I)
def oddVar (a : O I) : PX I := (1 : P I) ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ (Finsupp.single a (1 : ℚ))

def variableAt (n : ℕ) (x : I n) : PX I := by
  classical
  exact if h : Even n then evenVar I ⟨⟨n,h⟩,x⟩ else oddVar I ⟨⟨n,Nat.not_even_iff_odd.mp h⟩,x⟩

theorem minus_one {M : Type*} [AddCommGroup M] [Module ℚ M] (a : M) : (-1 : ℚ) • a = -a := by
  simp

theorem var_swap (i j) (x : I i) (y : I j) :
    variableAt I i x * variableAt I j y =
    ((-1 : ℚ)^(i*j)) • (variableAt I j y * variableAt I i x) := by
  classical
  rcases Nat.even_or_odd i with hi|hi <;> rcases Nat.even_or_odd j with hj|hj
  · simp [variableAt,hi,hj,(hi.mul_right j).neg_one_pow,evenVar,tmul_mul_tmul,mul_comm]
  · simp [variableAt,hi,(Nat.not_even_iff_odd.mpr hj),(hi.mul_right j).neg_one_pow,evenVar,oddVar,tmul_mul_tmul]
  · simp [variableAt,(Nat.not_even_iff_odd.mpr hi),hj,(hj.mul_left i).neg_one_pow,evenVar,oddVar,tmul_mul_tmul]
  · simp only [variableAt,dite_eq_right (Nat.not_even_iff_odd.mpr hi),dite_eq_right (Nat.not_even_iff_odd.mpr hj),(hi.mul hj).neg_one_pow,
      oddVar,tmul_mul_tmul,one_mul]
    refine Eq.trans ?_ (minus_one (M := PX I) _).symm
    rw [← TensorProduct.tmul_neg]
    exact congrArg (fun z : X I => (1 : P I) ⊗ₜ[ℚ] z)
      (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℚ) _ _))

theorem basis_swap {U W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]
    {J K : Type*} (c : Module.Basis J ℚ U) (d : Module.Basis K ℚ W)
    (f : U →ₗ[ℚ] R) (g : W →ₗ[ℚ] R) (q : ℚ)
    (h : ∀ x y, f (c x) * g (d y) = q • (g (d y) * f (c x))) (a : U) (z : W) :
    f a * g z = q • (g z * f a) := by
  have ha : a ∈ Submodule.span ℚ (Set.range c) := by rw [c.span_eq]; trivial
  have hz : z ∈ Submodule.span ℚ (Set.range d) := by rw [d.span_eq]; trivial
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,add_mul,h,k,mul_add,smul_add]
  | smul r _ _ h => rw [map_smul,smul_mul_assoc,h,mul_smul_comm,smul_comm]
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,mul_add,h,k,add_mul,smul_add]
    | smul r _ _ h => rw [map_smul,mul_smul_comm,h,smul_mul_assoc,smul_comm]
    | mem y hy => obtain ⟨y,rfl⟩ := hy; exact h x y

include b in
theorem forward : ∃ F : Lambda V →ₐ[ℚ] PX I,
    ∀ i x, F (generator V i (b i x)) = variableAt I i x := by
  let f := fun i => (b i).constr ℚ (variableAt I i)
  obtain ⟨F,hF,_⟩ := universal V (PX I) f (fun i j =>
    basis_swap (b i) (b j) (f i) (f j) _ (by
      intro x y
      simp only [f,Module.Basis.constr_basis]
      exact var_swap I i j x y))
  exact ⟨F,fun i x => by rw [hF]; exact Module.Basis.constr_basis _ _ _ _⟩

def evenGen (a : E I) := generator V a.1.val (b _ a.2)
def oddGen (a : O I) := generator V a.1.val (b _ a.2)

theorem central (a : E I) : evenGen V I b a ∈ Subalgebra.center ℚ (Lambda V) := by
  apply Subalgebra.mem_center_iff.mpr
  intro y
  induction y using DirectSum.Decomposition.inductionOn (lambdaGrade V) with
  | zero => simp
  | add _ _ h k => rw [mul_add,add_mul,h,k]
  | @homogeneous i x =>
    unfold evenGen
    rw [gradedComm V x.property (gen_mem V a.1.val (b _ a.2)),(a.1.property.mul_left i).neg_one_pow,
      one_smul]

theorem odd_lift :
    ∃ G : X I →ₐ[ℚ] Lambda V, ∀ a : O I,
      G (ExteriorAlgebra.ι ℚ (Finsupp.single a (1 : ℚ))) = oddGen V I b a := by
  let c : Module.Basis (O I) ℚ (O I →₀ ℚ) := Finsupp.basisSingleOne
  let f := c.constr ℚ (oddGen V I b)
  have h (a) : f (c a) = oddGen V I b a := c.constr_basis _ _ _
  have hs (z) : f z * f z = 0 := by
    have eq := basis_swap c c f f (-1) (by
      intro x y
      rw [h,h]
      unfold oddGen
      rw [swap,(x.1.property.mul y.1.property).neg_one_pow]) z z
    have hz : (2 : ℚ) • (f z * f z) = 0 := by
      rw [two_smul]
      exact (congrArg (fun y => y + f z * f z) (eq.trans (minus_one (f z * f z)))).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp hz).resolve_left (by decide)
  refine ⟨ExteriorAlgebra.lift ℚ ⟨f,hs⟩,fun a => ?_⟩
  rw [ExteriorAlgebra.lift_ι_apply]
  exact h a

theorem backward :
    ∃ G : PX I →ₐ[ℚ] Lambda V, (∀ a, G (evenVar I a) = evenGen V I b a) ∧
      (∀ a, G (oddVar I a) = oddGen V I b a) := by
  obtain ⟨H,hH⟩ := odd_lift V I b
  let C := Subalgebra.center ℚ (Lambda V)
  let u : E I → C := fun a => ⟨_,central V I b a⟩
  let L : P I →ₐ[ℚ] Lambda V := C.val.comp (MvPolynomial.aeval u)
  have hL (a) : L (MvPolynomial.X a) = evenGen V I b a := by
    unfold L
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    rfl
  have hc (x y) : Commute (L x) (H y) :=
    (Subalgebra.mem_center_iff.mp (MvPolynomial.aeval u x).property (H y)).symm
  refine ⟨Algebra.TensorProduct.lift L H hc,?_,?_⟩
  · intro a
    rw [evenVar,lift_tmul,map_one,mul_one,hL]
  · intro a
    rw [oddVar,lift_tmul,map_one,one_mul,hH]

theorem split_equiv :
    ∃ G : PX I ≃ₐ[ℚ] Lambda V, (∀ a, G (evenVar I a) = evenGen V I b a) ∧
      (∀ a, G (oddVar I a) = oddGen V I b a) := by
  classical
  obtain ⟨G,hE,hO⟩ := backward V I b
  obtain ⟨F,hF⟩ := forward V I b
  have left : F.comp G = AlgHom.id ℚ (PX I) := by
    apply Algebra.TensorProduct.ext
    · apply MvPolynomial.algHom_ext
      intro a
      change F (G (evenVar I a)) = evenVar I a
      rw [hE,evenGen,hF,variableAt]; simp [a.1.property]
    · apply ExteriorAlgebra.hom_ext
      apply (Finsupp.basisSingleOne (ι := O I) (R := ℚ)).ext
      intro a
      change F (G (oddVar I a)) = oddVar I a
      rw [hO,oddGen,hF]
      simp [variableAt,Nat.not_even_iff_odd.mpr a.1.property]
  have right : G.comp F = AlgHom.id ℚ (Lambda V) := by
    apply gen_ext
    intro i
    suffices (G.comp F).toLinearMap.comp (generator V i) = generator V i from
      fun x => DFunLike.congr_fun this x
    apply (b i).ext
    intro x
    change G (F (generator V i (b i x))) = _
    rw [hF,variableAt]
    split
    · rw [hE]; rfl
    · rw [hO]; rfl
  exact ⟨AlgEquiv.ofAlgHom G F right left,hE,hO⟩

theorem list_weight {J : Type*} (w : J → ℕ) (g : J → Lambda V)
    (hg : ∀ a, g a ∈ lambdaGrade V (w a)) (l : List J) :
    (l.map g).prod ∈ lambdaGrade V (l.map w).sum := by
  induction l with
  | nil => exact SetLike.one_mem_graded _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    exact SetLike.mul_mem_graded (hg a) ih

theorem even_poly (p : E I →₀ ℕ) :
    MvPolynomial.basisMonomials (E I) ℚ p =
      (p.toMultiset.toList.map (MvPolynomial.X : E I → P I)).prod := by
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList,
      Finsupp.toMultiset_map,Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [MvPolynomial.monomial_eq]

variable [LinearOrder (O I)]

abbrev oddBasis := (Finsupp.basisSingleOne (ι := O I) (R := ℚ)).ExteriorAlgebra

theorem odd_poly (s : Finset (O I)) :
    oddBasis I s =
      (s.sort.map fun a => ExteriorAlgebra.ι ℚ (Finsupp.single a (1 : ℚ))).prod := by
  rw [oddBasis,ExteriorAlgebra.basis_apply]
  unfold ExteriorAlgebra.ιMulti_family
  rw [
    ExteriorAlgebra.ιMulti_apply,List.ofFn_eq_map]
  conv_rhs => rw [← Finset.listMap_orderEmbOfFin_finRange s rfl,List.map_map]
  rfl

omit [LinearOrder (O I)] in
theorem even_weight (p : E I →₀ ℕ) :
    (p.toMultiset.toList.map (fun a => a.1.val)).sum = p.sum (fun a k => a.1.val*k) := by
  rw [← Multiset.sum_coe,← Multiset.map_coe,Multiset.coe_toList,Finsupp.toMultiset_map,
    Finsupp.sum_toMultiset,Finsupp.sum_mapDomain_index (h := fun (a n : ℕ) => n • a) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp [smul_eq_mul,Nat.mul_comm]

theorem odd_weight (s : Finset (O I)) :
    (s.sort.map (fun a => a.1.val)).sum = ∑ a ∈ s, a.1.val := by
  rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.sort_eq]
  rfl

set_option maxHeartbeats 800000 in
theorem gradedBasis : GradedBasis.{u,v} V := by
  intro J _ c
  obtain ⟨G,hE,hO⟩ := split_equiv V J c
  let B := (MvPolynomial.basisMonomials (E J) ℚ).tensorProduct (oddBasis J)
  refine ⟨B.map G.toLinearEquiv,fun p s => ?_⟩
  have eq : B.map G.toLinearEquiv (p,s) =
      (p.toMultiset.toList.map (evenGen V J c)).prod * (s.sort.map (oddGen V J c)).prod := by
    rw [Module.Basis.map_apply]
    unfold B
    rw [Module.Basis.tensorProduct_apply,even_poly,odd_poly]
    let L : P J →ₐ[ℚ] PX J := includeLeft
    let H : X J →ₐ[ℚ] PX J := includeRight
    have prod (a : P J) (b : X J) : G.toLinearEquiv (a ⊗ₜ[ℚ] b) =
        (G.toAlgHom.comp L) a * (G.toAlgHom.comp H) b := by
      simp [L,H,← map_mul,tmul_mul_tmul]
    rw [prod,map_list_prod,map_list_prod,List.map_map,List.map_map]
    have e1 : (G.toAlgHom.comp L) ∘ MvPolynomial.X = evenGen V J c := funext hE
    have e2 : (G.toAlgHom.comp H) ∘ (fun a => ExteriorAlgebra.ι ℚ (Finsupp.single a (1 : ℚ))) =
        oddGen V J c := funext hO
    rw [e1,e2]
  refine ⟨?_,eq⟩
  rw [eq,← even_weight,← odd_weight]
  exact SetLike.mul_mem_graded
    (list_weight V (fun a => a.1.val) (evenGen V J c) (fun a => gen_mem V _ (c _ a.2)) _)
    (list_weight V (fun a => a.1.val) (oddGen V J c) (fun a => gen_mem V _ (c _ a.2)) _)

end Basis

set_option maxHeartbeats 600000 in
open Signed in
theorem relativeModel : RelativeModel.{u,v} V := by
  intro C
  let B := plain V
  refine ⟨model C B, GradedTensorProduct.includeLeft C.grade B.grade,
    GradedTensorProduct.includeRight C.grade B.grade, castTensor C B, ?_, ?_, ?_,
    fun _ => rfl, ?_⟩
  · intro i a ha
    change castTensor C B (a ⊗ₜ[ℚ] (1 : B)) ∈ total C B i
    exact Submodule.subset_span ⟨i,0,add_zero i,a,ha,1,SetLike.one_mem_graded B.grade,rfl⟩
  · intro i x
    change castTensor C B ((1 : C) ⊗ₜ[ℚ] generator V i x) ∈ total C B i
    exact Submodule.subset_span ⟨0,i,zero_add i,1,SetLike.one_mem_graded C.grade,
      generator V i x,gen_mem V i x,rfl⟩
  · intro a b
    change castTensor C B (a ⊗ₜ[ℚ] b) = castTensor C B (a ⊗ₜ[ℚ] (1 : B)) *
      castTensor C B ((1 : C) ⊗ₜ[ℚ] b)
    exact (GradedTensorProduct.tmul_one_mul_one_tmul C.grade B.grade a b).symm
  · intro i j a b c d hb hc
    exact signed_mul C B (i := i) (j := j) a (b := b) (c := c) d hb hc

end JointTopology.Homotopy.HFreeAlgebra
