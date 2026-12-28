import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SurfaceRegionsEuler
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SimplicialComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_13
import Mathlib.Algebra.Polynomial.AlgebraMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_19
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeAlgebra

noncomputable section
namespace JointTopology.Homotopy.C5_19
open SphereModels PL
open HFreeAlgebra hiding X
universe u
variable {n : ℕ} (hn : 2 ≤ n)

def assign {R : Type*} [AddCommGroup R] [Module ℚ R] (n : ℕ) (x y : R)
    (i : ℕ) : W n i →ₗ[ℚ] R :=
  (line n i).subtype.smulRight (if i = n then x else y)

theorem assign_apply {R : Type*} [AddCommGroup R] [Module ℚ R] (x y : R)
    (i : ℕ) (z : W n i) :
    assign n x y i z = z.val • (if i = n then x else y) := rfl

theorem casesLine {i : ℕ} (z : W n i) :
    z.val = 0 ∨ i = n ∨ Even n ∧ i = 2*n-1 := by
  by_cases h : z.val = 0
  · exact .inl h
  · exact .inr (z.property h)

abbrev delta (n : ℕ) := assign n 0 (a n * a n)

include hn in
theorem deg (i : ℕ) (z : W n i) : delta n i z ∈ lambdaGrade (W n) (i+1) := by
  rw [delta,assign_apply]
  rcases casesLine z with h|rfl|⟨_,h⟩
  · simp [h]
  · simp
  · rw [ite_eq_right (by omega),show i+1 = n+n by omega]
    exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded (gen_mem _ _ _) (gen_mem _ _ _))

def D := (extension (W n) (delta n) (deg hn)).choose
theorem rule : IsDifferential (lambdaGrade (W n)) (D hn) :=
  (extension (W n) (delta n) (deg hn)).choose_spec.1.1
theorem dg (i z) : D hn (generator (W n) i z) = delta n i z :=
  (extension (W n) (delta n) (deg hn)).choose_spec.1.2.1 i z

theorem da : D hn (a n) = 0 := by rw [a,dg,delta,assign_apply]; simp
theorem db (h : Even n) : D hn (b n h) = a n ^ 2 := by
  rw [b,dg,delta,assign_apply,ite_eq_right (by omega),pow_two]
  exact one_smul ℚ _

abbrev source : CDGA where
  Carrier := Lambda (W n)
  grade := lambdaGrade (W n)
  comm := gradedComm _
  d := D hn
  degree := (rule hn).1 _ _
  square := by
    apply (extension (W n) (delta n) (deg hn)).choose_spec.1.2.2
    intro i z
    change D hn _ = _
    have ha : a n ∈ lambdaGrade (W n) n := gen_mem _ _ _
    rw [delta,assign_apply,map_smul]
    split
    · simp
    · rw [(rule hn).2 n _ ha,da]; simp
  leibniz := by
    intro x y
    induction x using DirectSum.Decomposition.inductionOn (lambdaGrade (W n)) with
    | zero => simp
    | add _ _ h k => simp only [add_mul,map_add,h,k]; abel
    | @homogeneous i x =>
      rw [(plain (W n)).parity_mem x.property,smul_mul_assoc]
      exact (rule hn).2 i x x.property y

def minimal : Minimal (source hn) where
  V := W n
  low := by
    intro i hi
    have hz (z : W n i) : z.val = 0 := by
      rcases casesLine z with h|h|⟨_,h⟩ <;> first | exact h | omega
    exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
  e := AlgEquiv.refl
  graded := fun _ _ => Iff.rfl
  decomposable := by
    intro i z
    change D hn (generator (W n) i z) ∈ _
    rw [dg,delta,assign_apply]
    rcases casesLine z with h|h|⟨_,h⟩
    · rw [h,zero_smul]; exact zero_mem _
    · rw [ite_eq_left h,smul_zero]; exact zero_mem _
    · rw [ite_eq_right (by omega)]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨n,n,hn,hn,by omega,a n,gen_mem _ _ _,a n,gen_mem _ _ _,rfl⟩

variable (B : CDGA.{u}) (x y : B)

include hn in
theorem lift (hx : x ∈ B.grade n) (dx : B.d x = 0)
    (hy : Even n → y ∈ B.grade (2*n-1)) (dy : Even n → B.d y = x*x) :
    ∃ f : CDGA.Hom (source hn) B, f.toAlgHom (a n) = x ∧
      ∀ h, f.toAlgHom (b n h) = y := by
  have hd (i) (z : W n i) : assign n x y i z ∈ B.grade i := by
    rw [assign_apply]
    rcases casesLine z with h|h|⟨e,h⟩
    · simp [h]
    · rw [ite_eq_left h]; subst i; exact Submodule.smul_mem _ _ hx
    · rw [ite_eq_right (by omega)]; subst i; exact Submodule.smul_mem _ _ (hy e)
  obtain ⟨F,hF,_⟩ := universal (W n) B (assign n x y)
    (fun i j u v => B.comm (hd i u) (hd j v))
  have fa : F (a n) = x := by
    rw [a,hF,assign_apply,ite_eq_left rfl]
    exact one_smul ℚ _
  have hc (i) (z : W n i) :
      F (D hn (generator (W n) i z)) = B.d (F (generator (W n) i z)) := by
    rw [dg,hF,delta,assign_apply,assign_apply,map_smul,map_smul]
    rcases casesLine z with h|h|⟨e,h⟩
    · simp [h]
    · simp [h,dx]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),map_mul,fa,dy e]
  have both (i t) (ht : t ∈ lambdaGrade (W n) i) :
      F t ∈ B.grade i ∧ F (D hn t) = B.d (F t) := by
    induction ht using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => simp only [map_add,h.2,k.2]; exact ⟨add_mem h.1 k.1,trivial⟩
    | smul _ _ _ h => simp only [map_smul,h.2]; exact ⟨Submodule.smul_mem _ _ h.1,trivial⟩
    | mem t ht =>
      change Monomial (W n) i t at ht
      induction ht with
      | unit =>
        rw [map_one,deriv_one (plain (W n)) _ (rule hn),map_zero,B.d_one]
        exact ⟨SetLike.one_mem_graded _,rfl⟩
      | cons j z _ ih =>
        have hz := hd j z
        rw [← hF] at hz
        rw [(rule hn).2 _ _ (gen_mem _ j z),map_add,map_smul,map_mul,map_mul,map_mul,
          B.leibniz,B.parity_mem hz,smul_mul_assoc,ih.2,hc]
        exact ⟨SetLike.mul_mem_graded hz ih.1,rfl⟩
  have chain (t) : F (D hn t) = B.d (F t) := by
    induction t using DirectSum.Decomposition.inductionOn (lambdaGrade (W n)) with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | homogeneous t => exact (both _ _ t.property).2
  refine ⟨⟨F,fun h => (both _ _ h).1,chain⟩,fa,?_⟩
  intro h
  change F (b n h) = _
  rw [b,hF,assign_apply,ite_eq_right (by omega)]
  exact one_smul ℚ _

theorem oddSquare {i : ℕ} (hi : Odd i) (hx : x ∈ B.grade i) : x*x = 0 := by
  have e := B.comm hx hx
  rw [(hi.mul hi).neg_one_pow,neg_one_smul] at e
  exact (smul_eq_zero.mp (show (2:ℚ) • (x*x) = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left (by norm_num)

theorem genCases (i : ℕ) (z : W n i) :
    generator (W n) i z = 0 ∨ generator (W n) i z = z.val • a n ∨
    ∃ e, generator (W n) i z = z.val • b n e := by
  rcases casesLine z with h|h|⟨e,h⟩
  · left
    have hz : z = 0 := Subtype.ext h
    rw [hz,map_zero]
  · subst i
    right; left
    rw [a,← map_smul]
    congr 1
    exact Subtype.ext (mul_one _).symm
  · subst i
    refine .inr (.inr ⟨e,?_⟩)
    rw [b,← map_smul]
    congr 1
    exact Subtype.ext (mul_one _).symm

theorem words (P : Lambda (W n) → Prop) (hz : P 0) (hu : P 1)
    (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ (r : ℚ) x, P x → P (r • x))
    (left : ∀ x, P x → P (a n * x)) (right : ∀ h x, P x → P (b n h * x))
    (t : Lambda (W n)) : P t := by
  induction t using DirectSum.Decomposition.inductionOn (lambdaGrade (W n)) with
  | zero => exact hz
  | add _ _ u v => exact add _ _ u v
  | @homogeneous i t =>
    obtain ⟨t,h⟩ := t
    change P t
    induction h using Submodule.span_induction with
    | zero => exact hz
    | add _ _ _ _ u v => exact add _ _ u v
    | smul r _ _ u => exact smul r _ u
    | mem s hs =>
      change Monomial (W n) i s at hs
      induction hs with
      | unit => exact hu
      | cons j z _ ih =>
        rcases genCases j z with h|h|⟨e,h⟩
        · rw [h,zero_mul]; exact hz
        · rw [h,smul_mul_assoc]; exact smul _ _ (left _ ih)
        · rw [h,smul_mul_assoc]; exact smul _ _ (right e _ ih)

open Polynomial
abbrev ev (n : ℕ) : ℚ[X] →ₐ[ℚ] Lambda (W n) := aeval (a n)

include hn in
theorem normal (e : Even n) (t : Lambda (W n)) :
    ∃ p q : ℚ[X], t = ev n p + b n e * ev n q := by
  have hab : a n * b n e = b n e * a n := by
    rw [gradedComm _ (gen_mem _ n (unitVec (.inl rfl))) (gen_mem _ _ (unitVec (.inr ⟨e,rfl⟩))),
      (e.mul_right _).neg_one_pow,one_smul]
  have hb : b n e * b n e = 0 :=
    oddSquare (plain (W n)) _ (show Odd (2*n-1) from ⟨n-1,by omega⟩) (gen_mem _ _ _)
  apply words (n := n) (fun t => ∃ p q : ℚ[X], t = ev n p + b n e * ev n q) _ _ _ _ _ _ t
  · exact ⟨0,0,by simp⟩
  · exact ⟨1,0,by simp⟩
  · rintro _ _ ⟨p,q,rfl⟩ ⟨r,s,rfl⟩
    exact ⟨p+r,q+s,by rw [map_add,map_add,mul_add]; abel⟩
  · rintro r _ ⟨p,q,rfl⟩
    exact ⟨r • p,r • q,by rw [map_smul,map_smul,smul_add,mul_smul_comm]⟩
  · rintro _ ⟨p,q,rfl⟩
    refine ⟨X*p,X*q,?_⟩
    rw [map_mul,map_mul,show ev n X = a n from aeval_X _,mul_add,← mul_assoc,hab,mul_assoc]
  · rintro h _ ⟨p,q,rfl⟩
    exact ⟨0,p,by rw [map_zero,zero_add,mul_add,← mul_assoc,hb,zero_mul,add_zero]⟩

theorem retract (e : Even n) :
    ∃ F : Lambda (W n) →ₐ[ℚ] ℚ[X], ∀ p, F (ev n p) = p := by
  obtain ⟨F,hF,_⟩ := universal (W n) ℚ[X] (assign n X 0) (by
    intro i j u v
    by_cases h : i = n
    · rw [((show Even i by rwa [h]).mul_right j).neg_one_pow,one_smul,mul_comm]
    · simp [assign_apply,h])
  have ha : F (a n) = X := by
    rw [a,hF,assign_apply,ite_eq_left rfl]
    exact one_smul ℚ _
  exact ⟨F,fun p => by rw [ev,← aeval_algHom_apply,ha,aeval_X_left_apply]⟩

theorem dev (p : ℚ[X]) : D hn (ev n p) = 0 := by
  induction p using Polynomial.induction_on with
  | C r =>
    rw [ev,aeval_C,Algebra.algebraMap_eq_smul_one,map_smul,
      deriv_one (plain (W n)) _ (rule hn),smul_zero]
  | add _ _ u v => rw [map_add,map_add,u,v,add_zero]
  | monomial k r ih =>
    rw [pow_succ,← mul_assoc,map_mul,show ev n X = a n from aeval_X _]
    exact (source hn).leibniz _ _ |>.trans (by
      change D hn _ * _ + _ * D hn (a n) = 0
      rw [ih,da,zero_mul,mul_zero,add_zero])

theorem dbev (e : Even n) (p : ℚ[X]) :
    D hn (b n e * ev n p) = a n ^ 2 * ev n p := by
  rw [(rule hn).2 _ _ (gen_mem _ _ _),db hn e,dev,mul_zero,smul_zero,add_zero]

theorem reducePoly (p : ℚ[X]) :
    ∃ (r s : ℚ) (q : ℚ[X]), p = C r + C s * X + X^2*q := by
  induction p using Polynomial.induction_on with
  | C r => exact ⟨r,0,0,by simp⟩
  | add _ _ u v =>
    obtain ⟨r,s,p,h⟩ := u
    obtain ⟨t,l,q,k⟩ := v
    exact ⟨r+t,s+l,p+q,by rw [h,k,map_add,map_add]; ring⟩
  | monomial k r ih =>
    obtain ⟨t,l,q,h⟩ := ih
    exact ⟨0,t,C l+X*q,by rw [pow_succ,← mul_assoc,h,map_zero]; ring⟩

theorem cyclesForm (t : Lambda (W n)) (ht : D hn t = 0) :
    ∃ (r s : ℚ) (z : Lambda (W n)), t = r • (1 : Lambda (W n)) + s • a n + D hn z := by
  by_cases e : Even n
  · obtain ⟨p,q,rfl⟩ := normal hn e t
    rw [map_add,dev,dbev,zero_add] at ht
    obtain ⟨F,hF⟩ := retract e
    have ha : F (a n) = X := by simpa [ev] using hF X
    have h := congrArg F ht
    rw [map_mul,map_pow,ha,hF,map_zero] at h
    have hq := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 X_ne_zero)
    obtain ⟨r,s,w,hp⟩ := reducePoly p
    refine ⟨r,s,b n e * ev n w,?_⟩
    rw [hq,map_zero,mul_zero,add_zero,hp,dbev]
    simp only [ev,map_add,map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
  · have aa : a n * a n = 0 :=
      oddSquare (plain (W n)) _ (Nat.not_even_iff_odd.mp e) (gen_mem _ _ _)
    have aux : ∃ r s : ℚ, t = r • (1 : Lambda (W n)) + s • a n := by
      apply words (n := n) (fun u => ∃ r s : ℚ, u = r • (1 : Lambda (W n)) + s • a n) _ _ _ _ _ _ t
      · exact ⟨0,0,by simp⟩
      · exact ⟨1,0,by simp⟩
      · rintro _ _ ⟨r,s,rfl⟩ ⟨p,q,rfl⟩
        exact ⟨r+p,s+q,by rw [add_smul,add_smul]; abel⟩
      · rintro r _ ⟨p,q,rfl⟩
        exact ⟨r*p,r*q,by rw [smul_add,smul_smul,smul_smul]⟩
      · rintro _ ⟨p,q,rfl⟩
        exact ⟨0,p,by rw [mul_add,mul_smul_comm,mul_smul_comm,aa]; simp⟩
      · exact fun h => (e h).elim
    obtain ⟨r,s,h⟩ := aux
    exact ⟨r,s,0,by rw [map_zero,add_zero,h]⟩

def TwoClasses : Prop :=
  (∀ (r s : ℚ) (t : B), B.d t = r • (1 : B) + s • x → r = 0 ∧ s = 0) ∧
  ∀ t : B, B.d t = 0 → ∃ (r s : ℚ) (u : B), t = r • (1 : B) + s • x + B.d u

theorem quasi (A : CDGA) (g : A) (dg0 : A.d g = 0)
    (spanA : ∀ t : A, A.d t = 0 → ∃ (r s : ℚ) (z : A), t = r • (1 : A) + s • g + A.d z)
    (f : CDGA.Hom A B) (fa : f.toAlgHom g = x)
    (basis : TwoClasses B x) : f.IsQuasiIso := by
  constructor
  · apply (injective_iff_map_eq_zero f.onCohomology).mpr
    intro c hc
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective c
    change Ideal.Quotient.mk B.boundaries (f.onCycles t) = 0 at hc
    obtain ⟨u,hu⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hc
    change B.d u = f.toAlgHom t.val at hu
    obtain ⟨r,s,z,hz⟩ := spanA t.val t.property
    change t.val = r • (1 : A) + s • g + A.d z at hz
    rw [hz,map_add,map_add,map_smul,map_smul,map_one,fa,f.chain] at hu
    obtain ⟨rfl,rfl⟩ := basis.1 r s (u - f.toAlgHom z) (by rw [map_sub,hu,add_sub_cancel_right])
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact ⟨z,by simpa only [zero_smul,zero_add] using hz.symm⟩
  · intro c
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨r,s,u,hu⟩ := basis.2 t.val t.property
    let v : A.cycles :=
      ⟨r • (1 : A) + s • g,by
        change A.d _ = 0
        rw [map_add,map_smul,map_smul,CDGA.d_one,dg0]
        simp⟩
    refine ⟨Ideal.Quotient.mk A.boundaries v,?_⟩
    symm
    change Ideal.Quotient.mk B.boundaries t = Ideal.Quotient.mk B.boundaries (f.onCycles v)
    apply Ideal.Quotient.eq.mpr
    refine ⟨u,?_⟩
    change B.d u = t.val - f.toAlgHom (r • (1 : A) + s • g)
    rw [map_add,map_smul,map_smul,map_one,fa,hu,add_sub_cancel_left]

include hn in
theorem fromClasses (hx : x ∈ B.grade n) (dx : B.d x = 0)
    (basis : TwoClasses B x)
    (primitive : Even n → ∃ z ∈ B.grade (2*n-1), B.d z = x*x) :
    HasModel n B := by
  have ex : ∃ y : B, (Even n → y ∈ B.grade (2*n-1)) ∧ (Even n → B.d y = x*x) := by
    by_cases h : Even n
    · obtain ⟨z,hz,dz⟩ := primitive h
      exact ⟨z,fun _ => hz,fun _ => dz⟩
    · exact ⟨0,fun e => (h e).elim,fun e => (h e).elim⟩
  obtain ⟨z,hz,dz⟩ := ex
  obtain ⟨f,fa,_⟩ := lift hn B x z hx dx hz dz
  exact ⟨source hn,AlgEquiv.refl,⟨minimal hn⟩,fun _ _ => Iff.rfl,da hn,db hn,f,quasi B x (source hn) (a n) (da hn) (cyclesForm hn) f fa basis⟩

abbrev component (i : ℕ) := GradedAlgebra.proj B.grade i

theorem component_of_mem {i j : ℕ} (h : x ∈ B.grade j) :
    component B i x = if i = j then x else 0 := by
  rw [component,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ h]
  split
  · subst i; rw [DirectSum.of_eq_same]
  · rename_i hij; rw [DirectSum.of_eq_of_ne _ _ _ hij]; rfl

theorem component_d (i : ℕ) (t : B) :
    component B (i+1) (B.d t) = B.d (component B i t) := by
  induction t using DirectSum.Decomposition.inductionOn B.grade with
  | zero => simp
  | add _ _ u v => simp only [map_add,u,v]
  | @homogeneous j t =>
    rw [component_of_mem _ _ (B.degree t.property),component_of_mem _ _ t.property]
    by_cases h : i = j <;> simp [h]

theorem component_zero_d (t : B) : component B 0 (B.d t) = 0 := by
  induction t using DirectSum.Decomposition.inductionOn B.grade with
  | zero => simp
  | add _ _ u v => simp only [map_add,u,v,add_zero]
  | homogeneous t => rw [component_of_mem _ _ (B.degree t.property)]; simp

def SphereClasses (n : ℕ) : Prop :=
  (∀ r : ℚ, r • (1 : B) = 0 → r = 0) ∧
  (∀ t ∈ B.grade 0, B.d t = 0 → ∃ r : ℚ, t = r • (1 : B)) ∧
  (∀ s : ℚ, ∀ u ∈ B.grade (n-1), B.d u = s • x → s = 0) ∧
  ∀ i, ∀ t ∈ B.grade (i+1), B.d t = 0 →
    ∃ (s : ℚ) (u : B), u ∈ B.grade i ∧ (i+1 ≠ n → s = 0) ∧ t = s • x + B.d u

include hn in
theorem ofGraded (hx : x ∈ B.grade n) (dx : B.d x = 0)
    (h : SphereClasses B x n) : HasModel n B := by
  classical
  obtain ⟨h1,h0,hi,hs⟩ := h
  apply fromClasses hn B x hx dx
  · constructor
    · intro r s u hu
      have c := congrArg (component B 0) hu
      have one : (1 : B) ∈ B.grade 0 := SetLike.one_mem_graded _
      rw [component_zero_d,map_add,map_smul,map_smul,component_of_mem _ _ one,
        component_of_mem _ _ hx,ite_eq_left rfl,ite_eq_right (by omega),smul_zero,add_zero] at c
      have hr := h1 r c.symm
      rw [hr,zero_smul,zero_add] at hu
      refine ⟨hr,hi s (component B (n-1) u) (DirectSum.decompose B.grade u (n-1)).property ?_⟩
      rw [← component_d,hu,map_smul,component_of_mem _ _ hx,ite_eq_left (by omega)]
    · intro t ht
      have aux (i : ℕ) : ∃ (r s : ℚ) (u : B),
          component B i t = r • (1 : B) + s • x + B.d u := by
        have hd : B.d (component B i t) = 0 := by rw [← component_d,ht,map_zero]
        have hm : component B i t ∈ B.grade i := (DirectSum.decompose B.grade t i).property
        cases i with
        | zero =>
          obtain ⟨r,hr⟩ := h0 _ hm hd
          exact ⟨r,0,0,by simp [hr]⟩
        | succ i =>
          obtain ⟨s,u,_,_,he⟩ := hs i _ hm hd
          exact ⟨0,s,u,by simp [he]⟩
      choose r s u haux using aux
      let I := (DirectSum.decompose B.grade t).support
      refine ⟨∑ i ∈ I, r i, ∑ i ∈ I, s i, ∑ i ∈ I, u i,?_⟩
      rw [Finset.sum_smul,Finset.sum_smul,map_sum,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      simp_rw [← haux]
      exact (DirectSum.sum_support_decompose B.grade t).symm
  · intro _
    have hm : x*x ∈ B.grade (2*n-1+1) := by
      rw [show 2*n-1+1 = n+n by omega]; exact SetLike.mul_mem_graded hx hx
    obtain ⟨s,u,hu,hz,he⟩ := hs _ _ hm (by rw [B.leibniz,dx,zero_mul,mul_zero,add_zero])
    rw [hz (by omega),zero_smul,zero_add] at he
    exact ⟨u,hu,he.symm⟩

section Comparison
open DeRham Layers Compare SimpCochain
open scoped Simplicial
variable {S : SimplexSystem} (P : PolynomialForms.{u} S) (K : SSet.{u})
abbrev Co (i : ℕ) := SimpCochain.C (absSub K) i
abbrev cob (i : ℕ) := δc (absSub K) i
abbrev integrate (G : Transform P) (i : ℕ) : Forms P i K →ₗ[ℚ] Co K i :=
  (normalized i K).subtype.comp (G i K)

def CochainSphere (k : ℕ) : Prop :=
  Nonempty (K _⦋0⦌) ∧
  (∀ t : Co K 0, cob K 0 t = 0 → ∃ r : ℚ, ∀ v, t.val v = r) ∧
  (∃ y : Co K (k+1), cob K (k+1) y = 0 ∧
    (∀ (r : ℚ) (b : Co K k), cob K k b = r • y → r = 0) ∧
    ∀ t : Co K (k+1), cob K (k+1) t = 0 → ∃ (r : ℚ) (b : Co K k),
      t - r • y = cob K k b) ∧
  ∀ i, i ≠ k → ∀ t : Co K (i+1), cob K (i+1) t = 0 →
    ∃ b : Co K i, t = cob K i b

set_option backward.isDefEq.respectTransparency false in
theorem fromCochains (k : ℕ) (hk : 2 ≤ k+1) (h : CochainSphere K k) :
    HasModel (k+1) (P.obj K).A := by
  obtain ⟨⟨v⟩,h0,⟨y,hy,hi,hs⟩,hv⟩ := h
  obtain ⟨⟨I,hI⟩,comp⟩ := comparisonTheorem P
  obtain ⟨G,d,_,chain,_,_,_,_,unit,iso⟩ := comp I hI
  obtain ⟨inj,_,exactness,surj⟩ := (iso K (absSub K)).1
  let F := integrate P K G
  have ch (i) (t : Forms P i K) : F (i+1) (df P i K t) = cob K i (F i t) :=
    chain i K t
  let one : Forms P 0 K := ⟨1,SetLike.one_mem_graded _⟩
  have un (w) : (F 0 one).val w = 1 := unit K w
  obtain ⟨a,b,_,da,ha⟩ := surj k y hy
  have fa : F (k+1) a - y = cob K k b := Subtype.ext ha
  have closed (i) (t : Forms P i K) (ht : df P i K t = 0) : cob K i (F i t) = 0 := by
    rw [← ch,ht,map_zero]
  have ex (i) (t : Forms P (i+1) K) (ht : df P (i+1) K t = 0)
      (w : Co K i) (he : F (i+1) t = cob K i w) : ∃ z, df P i K z = t := by
    obtain ⟨z,_,hz⟩ := exactness i t (restrictEmpty P _ _) ht w (congrArg Subtype.val he)
    exact ⟨z,hz⟩
  apply ofGraded hk _ a.val a.property (congrArg Subtype.val da)
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr
    have er : r • one = 0 := Subtype.ext hr
    have eq := congrArg (F 0) er
    rw [map_smul,map_zero] at eq
    have ev0 : r * (F 0 one).val v = 0 := congrArg (fun z : Co K 0 => z.val v) eq
    rwa [un,mul_one] at ev0
  · intro t ht dt
    let z : Forms P 0 K := ⟨t,ht⟩
    have dz : df P 0 K z = 0 := Subtype.ext dt
    obtain ⟨r,hr⟩ := h0 _ (closed 0 z dz)
    have d1 : df P 0 K one = 0 := Subtype.ext (P.obj K).A.d_one
    have eq : F 0 z = r • F 0 one := by
      apply Subtype.ext
      funext w
      change (F 0 z).val w = r * (F 0 one).val w
      rw [hr,un,mul_one]
    have hz := inj (z - r • one) (restrictEmpty P _ _)
      (by rw [map_sub,map_smul,dz,d1,smul_zero,sub_zero])
      (by
        have e : F 0 (z - r • one) = 0 := by rw [map_sub,map_smul,eq,sub_self]
        exact congrArg Subtype.val e)
    exact ⟨r,congrArg Subtype.val (sub_eq_zero.mp hz)⟩
  · intro r u hu du
    let z : Forms P k K := ⟨u,hu⟩
    have dz : df P k K z = r • a := Subtype.ext du
    apply hi r (F k z - r • b)
    rw [map_sub,map_smul,← ch,dz,map_smul,← fa,smul_sub,sub_sub_cancel]
  · intro i t ht dt
    let z : Forms P (i+1) K := ⟨t,ht⟩
    have dz : df P (i+1) K z = 0 := Subtype.ext dt
    by_cases e : i = k
    · subst i
      obtain ⟨r,w,hw⟩ := hs _ (closed _ z dz)
      have ee : F (k+1) (z - r • a) = cob K k (w - r • b) := by
        rw [map_sub,map_smul,map_sub,map_smul,← hw,← fa,smul_sub]; abel
      obtain ⟨u,hu⟩ := ex k (z - r • a)
        (by rw [map_sub,map_smul,dz,da,smul_zero,sub_zero]) _ ee
      refine ⟨r,u.val,u.property,by simp,?_⟩
      exact congrArg Subtype.val (sub_eq_iff_eq_add'.mp hu.symm)
    · obtain ⟨w,hw⟩ := hv i e _ (closed _ z dz)
      obtain ⟨u,hu⟩ := ex i z dz w hw
      refine ⟨0,u.val,u.property,fun _ => rfl,?_⟩
      rw [zero_smul,zero_add]
      exact congrArg Subtype.val hu.symm

end Comparison
end JointTopology.Homotopy.C5_19

namespace JointTopology.Homotopy.C5_19
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.RelativeParametrizations
open P202Specs.SimplicialComparison P202Specs.SingularChains
universe w
variable {V : Type w} [o : LinearOrder V] (K : AbstractSimplicialComplex V)

abbrev orderedChains := deltaComplex ℚ ℚ (orderedDelta K o)

theorem orderedComparison (i : ℕ) :
    Nonempty ((orderedChains K).homology i ≃ₗ[ℚ]
      P202Specs.SingularChains.homology ℚ ℚ (TopCat.of K.Realization) (i : ℤ)) := by
  let L := Simplicial.Subcomplex.empty K
  obtain ⟨F,hF,_⟩ := P202.SimplicialComparison.simplicialComparison ℚ ℚ K L
  obtain ⟨_,_,T,_,_,_,_,_,ht,_⟩ := P202.SimplicialComparison.orderIndependence ℚ ℚ K L o
  let := hF i
  let := (ht i).2.2.1
  let e := (complex ℚ ℚ (TopCat.of K.Realization)).extendHomologyIso (degreeEmbedding 0)
    (show (degreeEmbedding 0).f i = (i : ℤ) by simp [degreeEmbedding])
  exact ⟨(asIso (homologyMap T i)).toLinearEquiv.symm.trans
    ((asIso (homologyMap F.absolute i)).toLinearEquiv.trans e.toLinearEquiv.symm)⟩

theorem orderedSphereHomology (k : ℕ) (h : K.Realization ≃ₜ Sphere (k+1+1)) (i : ℕ) :
    ((i = 0 ∨ i = k+1) → Nonempty ((orderedChains K).homology i ≃ₗ[ℚ] ℚ)) ∧
    (i ≠ 0 → i ≠ k+1 → Subsingleton ((orderedChains K).homology i)) := by
  let X := P202Specs.SpheresDisks.sphere (k+1)
  let e := (Classical.choice (orderedComparison K i)).trans
    (P202.SurfaceRegionsEuler.homeomorphHomologyEquiv ℚ h i)
  by_cases hi : i = 0
  · subst i
    have := P202.SpheresDisks.sphere_pathConnected k
    let z := Classical.choice (P202.SingularDegreeZero.degreeZero ℚ ℚ X)
    exact ⟨fun _ => ⟨e.trans (z.trans (Finsupp.uniqueLinearEquiv ℚ ℚ
      (Classical.choice (inferInstance : Nonempty (ZerothHomotopy X)))))⟩,
      fun hn => (hn rfl).elim⟩
  · let f := e.trans (P202.SingularDegreeZero.reducedPositiveIso ℚ ℚ X i
      (Nat.pos_of_ne_zero hi)).toLinearEquiv.symm
    obtain ⟨top,zero⟩ := Singular.sphereHomology ℚ ℚ (k+1) i
    refine ⟨fun h' => ⟨f.trans (Classical.choice (top (h'.resolve_left hi)))⟩,?_⟩
    intro _ h'
    have := ModuleCat.subsingleton_of_isZero (zero h')
    exact f.injective.subsingleton


open SphereModels Layers SimpCochain
open scoped Simplicial
abbrev OS := orderedSet K
abbrev DS := orderedDelta K o
abbrev DC (i : ℕ) := DeltaChains ℚ (DS K) i
abbrev bd (i : ℕ) : DC K (i+1) →ₗ[ℚ] DC K i := ((orderedChains K).d (i+1) i).hom

def embed {i} (s : (DS K).Simplex i) : (OS K) _⦋i⦌ :=
  ⟨⟨s.val,s.val.monotone⟩,s.property⟩

theorem nd_iff {i} (t : (OS K) _⦋i⦌) :
    t ∈ (OS K).nonDegenerate i ↔ Function.Injective t.val := by
  constructor
  · intro h
    suffices ∀ a b : Fin (i+1), a < b → t.val a ≠ t.val b from
      (show StrictMono t.val from fun a b e => lt_of_le_of_ne (t.val.monotone e.le)
        (this a b e)).injective
    intro a b hab he
    let g : Fin (i+1) →o Fin (i+1) :=
      ⟨fun j => if a ≤ j ∧ j ≤ b then a else j,by
        intro l r hl; dsimp; split <;> split <;> grind⟩
    have hg : (OS K).map (SimplexCategory.mkHom g).op t = t := by
      apply Subtype.ext
      apply OrderHom.ext
      funext j
      change t.val (g j) = t.val j
      change t.val (if a ≤ j ∧ j ≤ b then a else j) = t.val j
      split
      · rename_i e
        exact le_antisymm (t.val.monotone e.1) ((t.val.monotone e.2).trans he.ge)
      · rfl
    have inj : Function.Injective g := SimplexCategory.mono_iff_injective.mp
      ((OS K).mono_of_nonDegenerate ⟨t,h⟩ (SimplexCategory.mkHom g) t hg)
    have eq (j) : g j = if a ≤ j ∧ j ≤ b then a else j := rfl
    exact hab.ne (inj (show g a = g b by rw [eq,eq]; simp [hab.le]))
  · intro inj
    rintro ⟨m,hm,f,y,hy⟩
    subst t
    have hf : Function.Injective f.toOrderHom := fun _ _ e => inj (congrArg y.val e)
    have := Fintype.card_le_of_injective _ hf
    simp at this
    omega

def evaluate (i : ℕ) : Co (OS K) i →ₗ[ℚ] (DC K i →ₗ[ℚ] ℚ) where
  toFun t := Finsupp.linearCombination ℚ (fun s => t.val (embed K s))
  map_add' := by
    intro t u
    apply Finsupp.lhom_ext
    intro s r
    simp [Finsupp.linearCombination_single,mul_add]
  map_smul' := by
    intro r t
    apply Finsupp.lhom_ext
    intro s q
    simp [Finsupp.linearCombination_single,mul_left_comm]

theorem evaluate_single {i} (t : Co (OS K) i) (s : (DS K).Simplex i) (r : ℚ) :
    evaluate K i t (Finsupp.single s r) = r * t.val (embed K s) :=
  Finsupp.linearCombination_single _ _ _

theorem evaluate_d (i) (t : Co (OS K) i) :
    evaluate K (i+1) (cob (OS K) i t) = (evaluate K i t).comp (bd K i) := by
  apply Finsupp.lhom_ext
  intro s r
  change evaluate K (i+1) _ (Finsupp.single s r) =
    evaluate K i t (bd K i (Finsupp.single s r))
  rw [evaluate_single,bd,P202.RelativeParametrizations.deltaBoundary_eq,
    P202.RelativeParametrizations.deltaBoundary_single,map_sum]
  rw [show (cob (OS K) i t).val (embed K s) = _ from faces _ i t (embed K s),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,evaluate_single,mul_smul_comm]
  rfl


theorem eval_faithful (i) (t : Co (OS K) i) (ht : Normal (absSub (OS K)) t)
    (h : evaluate K i t = 0) : t = 0 := by
  apply Subtype.ext
  funext z
  by_cases hz : Function.Injective z.val
  · let s : (DS K).Simplex i :=
      ⟨OrderEmbedding.ofStrictMono _ (z.val.monotone.strictMono_of_injective hz),z.property⟩
    have he := DFunLike.congr_fun h (Finsupp.single s 1)
    rw [evaluate_single,one_mul] at he
    exact he
  · exact ht z (by rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate,nd_iff])

theorem eval_onto (i) (l : DC K i →ₗ[ℚ] ℚ) :
    ∃ t : Co (OS K) i, Normal (absSub (OS K)) t ∧ evaluate K i t = l := by
  classical
  let t : Co (OS K) i := ⟨fun z => if h : Function.Injective z.val then
    l (Finsupp.single (⟨OrderEmbedding.ofStrictMono _
      (z.val.monotone.strictMono_of_injective h),z.property⟩ : (DS K).Simplex i) 1)
    else 0,by intros _ h; exact h.elim⟩
  refine ⟨t,?_,?_⟩
  · intro z hz
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,nd_iff] at hz
    exact dite_eq_right hz
  · apply Finsupp.lhom_ext
    intro s r
    rw [evaluate_single]
    have he : t.val (embed K s) = l (Finsupp.single s 1) := dite_eq_left s.val.injective
    rw [he,← smul_eq_mul,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]

section Linear
variable {U W Z : Type w} [AddCommGroup U] [AddCommGroup W] [AddCommGroup Z]
  [Module ℚ U] [Module ℚ W] [Module ℚ Z]

theorem factor (g : W →ₗ[ℚ] Z) (l : W →ₗ[ℚ] ℚ) (hl : ∀ x, g x = 0 → l x = 0) :
    ∃ q : Z →ₗ[ℚ] ℚ, l = q.comp g := by
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr g.surjective_rangeRestrict)
  obtain ⟨q,hq⟩ := (l.comp s).exists_extend
  refine ⟨q,?_⟩
  ext x
  have he : g (s (g.rangeRestrict x)) = g x :=
    congrArg Subtype.val (DFunLike.congr_fun hs (g.rangeRestrict x))
  have h := hl (x - s (g.rangeRestrict x)) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at h
  exact h.trans (DFunLike.congr_fun hq (g.rangeRestrict x)).symm

def RankOne (f : U →ₗ[ℚ] W) (g : W →ₗ[ℚ] Z) : Prop :=
  ∃ (z : W) (l : W →ₗ[ℚ] ℚ), g z = 0 ∧ l.comp f = 0 ∧ l z = 1 ∧
    ∀ t : W →ₗ[ℚ] ℚ, t.comp f = 0 → t z = 0 → ∃ q : Z →ₗ[ℚ] ℚ, t = q.comp g

variable (S : ShortComplex (ModuleCat.{w} ℚ))

theorem rankOneOf (e : S.homology ≃ₗ[ℚ] ℚ) : RankOne S.f.hom S.g.hom := by
  let R := S.moduleCatToCycles.range
  let E : (S.g.hom.ker ⧸ R) ≃ₗ[ℚ] ℚ := S.moduleCatHomologyIso.toLinearEquiv.symm.trans e
  let p := E.toLinearMap.comp R.mkQ
  have ker (x : S.g.hom.ker) : p x = 0 ↔ x ∈ R := by
    change E (R.mkQ x) = 0 ↔ _
    rw [map_eq_zero_iff _ E.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨z,hz⟩ : ∃ z, p z = 1 := (E.surjective.comp R.mkQ_surjective) 1
  obtain ⟨l,hl⟩ := p.exists_extend
  have el (x : S.g.hom.ker) : l x.val = p x := DFunLike.congr_fun hl x
  refine ⟨z.val,l,z.property,?_,(el z).trans hz,?_⟩
  · ext x
    exact (el (S.moduleCatToCycles x)).trans ((ker _).mpr ⟨x,rfl⟩)
  · intro t ht htz
    apply factor
    intro x hx
    let y : S.g.hom.ker := ⟨x,hx⟩
    obtain ⟨a,ha⟩ := (ker (y - p y • z)).mp (by rw [map_sub,map_smul,hz,smul_eq_mul,mul_one,sub_self])
    have he : t (x - p y • z.val) = 0 :=
      (congrArg t (congrArg Subtype.val ha.symm)).trans (DFunLike.congr_fun ht a)
    simpa [htz] using he

theorem rankZeroOf (h : Subsingleton S.homology)
    (t : S.X₂ →ₗ[ℚ] ℚ) (ht : t.comp S.f.hom = 0) :
    ∃ q : S.X₃ →ₗ[ℚ] ℚ, t = q.comp S.g.hom := by
  apply factor
  intro x hx
  let y : S.g.hom.ker := ⟨x,hx⟩
  let R := S.moduleCatToCycles.range
  have sub : Subsingleton (S.g.hom.ker ⧸ R) :=
    S.moduleCatHomologyIso.toLinearEquiv.symm.injective.subsingleton
  have hy : y ∈ R := by rw [← Submodule.Quotient.mk_eq_zero]; exact sub.elim _ _
  obtain ⟨a,ha⟩ := hy
  exact (congrArg t (congrArg Subtype.val ha.symm)).trans (DFunLike.congr_fun ht a)

end Linear

open DeRham
open private pr pr_normal pr_chain pr_cycle from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_13

abbrev Nrm {i} (t : Co (OS K) i) := Normal (absSub (OS K)) t

theorem normal_cob (i) (t : Co (OS K) i) (h : Nrm K t) :
    Nrm K (cob (OS K) i t) := by
  have he : pr (absSub (OS K)) i t = t := (fixed_iff _ _).mpr h
  apply (fixed_iff _ _).mp
  exact (pr_chain _ i t).symm.trans (congrArg (cob (OS K) i) he)

theorem closed_eval (i) (t : Co (OS K) i) (ht : cob (OS K) i t = 0) :
    (evaluate K i t).comp (bd K i) = 0 := by rw [← evaluate_d,ht,map_zero]

theorem exact_eval (i) (t : Co (OS K) (i+1)) (ht : cob (OS K) (i+1) t = 0)
    (q : DC K i →ₗ[ℚ] ℚ) (hq : evaluate K (i+1) t = q.comp (bd K i)) :
    ∃ b : Co (OS K) i, t = cob (OS K) i b := by
  let A := absSub (OS K)
  obtain ⟨b,hb⟩ := pr_cycle A i t ht
  obtain ⟨u,hu,eu⟩ := eval_onto K i (evaluate K i b + q)
  have eq : pr A (i+1) t - cob (OS K) i u = 0 := by
    apply eval_faithful K
    · exact (normalized _ _).sub_mem (pr_normal _ _ _) (normal_cob K i u hu)
    · change pr A (i+1) t = cob (OS K) i b + t at hb
      rw [map_sub,hb,map_add,evaluate_d,evaluate_d,eu,LinearMap.add_comp,hq,sub_self]
  refine ⟨u-b,?_⟩
  rw [map_sub,← sub_eq_zero.mp eq]
  change pr A (i+1) t = cob (OS K) i b + t at hb
  rw [hb,add_sub_cancel_left]

theorem positive (k : ℕ) (h : RankOne (bd K (k+1)) (bd K k)) :
    ∃ y : Co (OS K) (k+1), cob (OS K) (k+1) y = 0 ∧
    (∀ (r : ℚ) (b : Co (OS K) k), cob (OS K) k b = r • y → r = 0) ∧
    ∀ t : Co (OS K) (k+1), cob (OS K) (k+1) t = 0 → ∃ (r : ℚ) (b : Co (OS K) k),
      t - r • y = cob (OS K) k b := by
  obtain ⟨z,l,hz,hl,el,span⟩ := h
  obtain ⟨y,hy,ey⟩ := eval_onto K (k+1) l
  have cy : cob (OS K) (k+1) y = 0 := eval_faithful K _ _ (normal_cob K _ _ hy)
    (by rw [evaluate_d,ey,hl])
  refine ⟨y,cy,?_,?_⟩
  · intro r b hb
    have e := congrArg (evaluate K (k+1)) hb
    rw [evaluate_d,map_smul,ey] at e
    have he := DFunLike.congr_fun e z
    simpa [hz,el] using he.symm
  · intro t ht
    let r := evaluate K (k+1) t z
    let w := t - r • y
    have cw : cob (OS K) (k+1) w = 0 := by simp [w,ht,cy]
    obtain ⟨q,hq⟩ := span _ (closed_eval K _ w cw) (by simp [w,ey,el,r])
    exact ⟨r,exact_eval K k w cw q hq⟩

theorem zeroClasses (h : RankOne (bd K 0) (0 : DC K 0 →ₗ[ℚ] DC K 0)) :
    Nonempty ((OS K) _⦋0⦌) ∧
    ∀ t : Co (OS K) 0, cob (OS K) 0 t = 0 → ∃ r : ℚ, ∀ v, t.val v = r := by
  obtain ⟨z,l,_,_,el,span⟩ := h
  have ne : Nonempty ((OS K) _⦋0⦌) := by
    by_contra hn
    have hz : z = 0 := by
      apply Finsupp.ext
      intro s
      exact (hn ⟨embed K s⟩).elim
    rw [hz,map_zero] at el
    exact zero_ne_one el
  have detect (t : Co (OS K) 0) (ht : cob (OS K) 0 t = 0) (he : evaluate K 0 t z = 0) :
      t = 0 := by
    obtain ⟨q,hq⟩ := span _ (closed_eval K _ t ht) he
    apply eval_faithful K
    · intro s hs
      exact (SSet.mem_nonDegenerate_iff_notMem_degenerate (OS K) s |>.mp
        (by rw [SSet.nonDegenerate_zero]; trivial) hs).elim
    · rw [hq,LinearMap.comp_zero]
  let one : Co (OS K) 0 := ⟨fun _ => 1,by intros _ hh; exact hh.elim⟩
  have c : cob (OS K) 0 one = 0 := by
    apply Subtype.ext
    funext s
    change (cob (OS K) 0 one).val s = 0
    rw [show (cob (OS K) 0 one).val s = _ from faces _ 0 one s]
    simp [Fin.sum_univ_two,one]
  have nz : evaluate K 0 one z ≠ 0 := by
    intro he
    have eq := detect one c he
    exact one_ne_zero (congrArg (fun t : Co (OS K) 0 => t.val (Classical.choice ne)) eq : (1 : ℚ) = 0)
  refine ⟨ne,?_⟩
  intro t ht
  let r := evaluate K 0 t z / evaluate K 0 one z
  have eq := detect (t - r • one) (by rw [map_sub,map_smul,ht,c,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ nz,sub_self])
  refine ⟨r,fun v => ?_⟩
  rw [sub_eq_zero.mp eq]
  exact mul_one r

abbrev trip (i : ℕ) := (orderedChains K).sc' (i+1) i (i-1)
def tripEquiv (i : ℕ) : (orderedChains K).homology i ≃ₗ[ℚ] (trip K i).homology :=
  (ShortComplex.homologyMapIso ((orderedChains K).isoSc' (i+1) i (i-1)
    (by simp) (by cases i <;> simp))).toLinearEquiv

theorem triangulated (k : ℕ) (h : K.Realization ≃ₜ Sphere (k+1+1)) :
    CochainSphere (OS K) k := by
  have rank (i : ℕ) (hi : i = 0 ∨ i = k+1) :=
    rankOneOf (trip K i) ((tripEquiv K i).symm.trans
      (Classical.choice ((orderedSphereHomology K k h i).1 hi)))
  have r0 := rank 0 (.inl rfl)
  change RankOne (bd K 0) (((orderedChains K).d 0 0).hom) at r0
  rw [show (orderedChains K).d 0 0 = 0 from
    P202.RelativeParametrizations.deltaBoundary_zero ℚ ℚ (DS K) 0,ModuleCat.hom_zero] at r0
  obtain ⟨ne,c⟩ := zeroClasses K r0
  refine ⟨ne,c,positive K k (rank _ (.inr rfl)),?_⟩
  intro i hi t ht
  have := (orderedSphereHomology K k h (i+1)).2 (by omega) (by omega)
  have sub : Subsingleton (trip K (i+1)).homology :=
    (tripEquiv K (i+1)).symm.injective.subsingleton
  exact (rankZeroOf (trip K (i+1)) sub (evaluate K (i+1) t) (closed_eval K _ t ht)).elim
    (fun q hq => exact_eval K i t ht q hq)

theorem sphereModels : SphereModels.sphereModels.{w} := by
  intro S P n hn V o K _ h
  cases n with
  | zero => omega
  | succ k => exact fromCochains P (OS K) k hn (triangulated K k h)

end JointTopology.Homotopy.C5_19
