import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEMInduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_14
import Mathlib.Algebra.Polynomial.Coeff

noncomputable section
universe u
namespace JointTopology.Homotopy.HEMInduct
open HUniversalPrimitive.Spec HFreeAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev L (m : ℕ) := Lambda (V Unit m)
abbrev t (m : ℕ) : L m := letterAt m ()
variable {m : ℕ}

lemma eval {R : Type*} [Ring R] [Algebra ℚ R] (x : R)
    (hx : x*x = ((-1:ℚ)^(m*m)) • (x*x)) :
    ∃ f : L m →ₐ[ℚ] R, f (t m) = x := by
  let g := fun i => Finsupp.linearCombination ℚ (fun _ : {_i : Unit // i = m} => x)
  have hg (i j) (a : V Unit m i) (b : V Unit m j) :
      g i a * g j b = ((-1:ℚ)^(i*j)) • (g j b * g i a) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add,add_mul,mul_add,h,k,smul_add]
    | single u q =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add _ _ h k => rw [map_add,add_mul,mul_add,h,k,smul_add]
      | single v r =>
        obtain ⟨_,rfl⟩ := u
        obtain ⟨_,rfl⟩ := v
        simp only [g,Finsupp.linearCombination_single,smul_mul_assoc,mul_smul_comm]
        rw [smul_comm ((-1:ℚ)^(j*j)) q,smul_comm ((-1:ℚ)^(j*j)) r,← hx,smul_comm q r]
  obtain ⟨f,hf⟩ := (universal (V Unit m) R g hg).exists
  exact ⟨f,by simp [t,letterAt,hf,g]⟩

lemma scaled (i : ℕ) (x : V Unit m i) :
    ∃ q : ℚ, generator (V Unit m) i x = q • t m := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add _ _ h k =>
    obtain ⟨q,h⟩ := h
    obtain ⟨r,k⟩ := k
    exact ⟨q+r,by rw [map_add,h,k,add_smul]⟩
  | single u q =>
    obtain ⟨⟨⟩,rfl⟩ := u
    exact ⟨q,by simp [t,letterAt,← map_smul]⟩

lemma powers (x : L m) : x ∈ Submodule.span ℚ (Set.range fun k : ℕ => t m ^ k) := by
  let := (grading (V Unit m)).1.some
  induction x using DirectSum.Decomposition.inductionOn (lambdaGrade (V Unit m)) with
  | zero => exact zero_mem _
  | add _ _ h k => exact add_mem h k
  | @homogeneous i v =>
    apply show lambdaGrade (V Unit m) i ≤ _ from Submodule.span_le.mpr ?_ <;> try exact v.property
    intro w hw
    change Monomial _ _ _ at hw
    suffices ∃ (q : ℚ) (k : ℕ), w = q • t m ^ k by
      obtain ⟨q,k,rfl⟩ := this
      exact Submodule.smul_mem _ q (Submodule.subset_span ⟨k,rfl⟩)
    clear v
    induction hw with
    | unit => exact ⟨1,0,by simp⟩
    | cons i a _ h =>
      obtain ⟨q,k,rfl⟩ := h
      obtain ⟨r,e⟩ := scaled i a
      exact ⟨r*q,k+1,by rw [e,pow_succ',smul_mul_assoc,mul_smul_comm,mul_smul]⟩

section
variable {A : CDGA.{u}} {ω : Unit → ↥(A.grade (m+1))} (D : Extension A m ω)
abbrev U := D.j (t m)
abbrev l := D.l.toAlgHom
abbrev w (ω : Unit → ↥(A.grade (m+1))) := (ω ()).val

def act (f : L m →ₗ[ℚ] L m) : D.T →ₗ[ℚ] D.T :=
  D.e.toLinearMap.comp ((TensorProduct.map LinearMap.id f).comp D.e.symm.toLinearMap)

lemma act_pure (f : L m →ₗ[ℚ] L m) (a : A) (v : L m) :
    act D f (l D a * D.j v) = l D a * D.j (f v) := by
  unfold l
  rw [← D.pure]
  simp [act]
  exact D.pure _ _

lemma base_inj : Function.Injective (l D) := by
  obtain ⟨f,_⟩ := eval (m := m) (0 : ℚ) (by simp)
  intro a b e
  have he : a ⊗ₜ[ℚ] (1 : L m) = b ⊗ₜ[ℚ] (1 : L m) := D.e.injective (by
    simpa [D.pure] using e)
  simpa using congrArg (fun z => (TensorProduct.rid ℚ A) (TensorProduct.map
    (LinearMap.id (M := A)) f.toLinearMap z)) he

lemma terms (Q : D.T → Prop) (add : ∀ x y, Q x → Q y → Q (x+y))
    (term : ∀ (a : A) (k : ℕ), Q (l D a * U D ^ k)) (x : D.T) : Q x := by
  have z : Q 0 := by simpa using term 0 0
  obtain ⟨y,rfl⟩ := D.e.surjective x
  induction y using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add]; exact add _ _ h k
  | tmul a v =>
    have hv := powers v
    rw [D.pure]
    revert a
    induction hv using Submodule.span_induction with
    | zero => simpa
    | add _ _ _ _ h k => intro a; rw [map_add,mul_add]; exact add _ _ (h a) (k a)
    | smul q x _ h => intro a; simpa using h (q • a)
    | mem _ h => obtain ⟨k,rfl⟩ := h; intro a; rw [map_pow]; exact term a k

/-- Every total cycle is cohomologous to a scalar. Non-exactness of the unit is checked separately. -/
def Simple (T : CDGA) : Prop :=
  ∀ x : T, T.d x = 0 → ∃ (q : ℚ) (z : T), x = q • (1:T) + T.d z

lemma memU : U D ∈ D.T.grade m := D.graded _ _ (gen_mem _ _ _)

lemma commute {B : CDGA} {a : B} {i : ℕ} (ha : a ∈ B.grade i) (hi : Even i) (b : B) :
    a*b = b*a := by
  induction b using DirectSum.Decomposition.inductionOn B.grade with
  | zero => simp
  | add _ _ h k => rw [add_mul,mul_add,h,k]
  | @homogeneous j x => rw [B.comm ha x.property,(hi.mul_right j).neg_one_pow,one_smul]

lemma square_zero {B : CDGA} {a : B} {i : ℕ} (ha : a ∈ B.grade i) (hi : Odd i) :
    a*a = 0 := by
  have e := B.comm ha ha
  rw [(hi.mul hi).neg_one_pow,neg_smul,one_smul] at e
  exact (smul_eq_zero.mp (show (2:ℚ) • (a*a) = 0 by
    rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left (by norm_num)

/-- Evaluate the fiber letter at a square-zero endomorphism of the plane to read its linear coefficient. -/
lemma sep (a b : A) (h : l D a = l D b * U D) : b = 0 := by
  let N : Module.End ℚ (ℚ × ℚ) := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)
  have nn : N*N = 0 := by ext <;> simp [N]
  obtain ⟨f,hf⟩ := eval (m := m) N (by rw [nn,smul_zero])
  let g := (LinearMap.snd ℚ ℚ ℚ).comp ((LinearMap.applyₗ (R := ℚ)
    (M₂ := ℚ × ℚ) ((1,0) : ℚ × ℚ)).comp f.toLinearMap)
  have hg : g 1 = 0 := by simp [g]
  have ht : g (t m) = 1 := by simp [g,hf,N]
  have he : a ⊗ₜ[ℚ] (1 : L m) = b ⊗ₜ[ℚ] t m := D.e.injective (by
    simpa [D.pure] using h)
  simpa [hg,ht] using (congrArg (fun z => (TensorProduct.rid ℚ A) (TensorProduct.map
    (LinearMap.id (M := A)) g z)) he).symm

lemma two (hm : Odd m) (z : D.T) : ∃ a b : A, z = l D a + l D b * U D := by
  apply terms D _ _ _ z
  · rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by rw [map_add,map_add,add_mul,add_add_add_comm]⟩
  · intro a k
    match k with
    | 0 => exact ⟨a,0,by simp⟩
    | 1 => exact ⟨0,a,by simp⟩
    | k+2 => exact ⟨0,0,by rw [pow_add,pow_two,square_zero (memU D) hm];simp⟩

lemma parity_l (a : A) : parity D.T.grade (l D a) = l D (parity A.grade a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | homogeneous x => rw [A.parity_mem x.property,map_smul,D.T.parity_mem (D.l.graded x.property)]

lemma dtwo (a b : A) : D.T.d (l D a + l D b * U D) =
    l D (A.d a + parity A.grade b * w ω) + l D (A.d b) * U D := by
  rw [map_add,D.T.leibniz,parity_l,map_add,map_mul]
  unfold U l t w
  rw [D.twist,D.l.chain,D.l.chain,add_comm (D.T.d _ * _),add_assoc]

lemma two_eq (a b c d : A) (e : l D a + l D b * U D = l D c + l D d * U D) :
    a = c ∧ b = d := by
  have hb : d - b = 0 := sep D (a-c) (d-b) (by
    rw [map_sub,map_sub,sub_mul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [e, add_comm]) )
  have h := sub_eq_zero.mp hb
  subst d
  exact ⟨base_inj D (add_right_cancel e),rfl⟩

/-- When the base generator has even degree, compare the two coefficients of a primitive in the exterior extension. -/
lemma evenCalc (hm : Odd m) (hs : Simple D.T) (hw : A.d (w ω) = 0) :
    let v := Ideal.Quotient.mk A.boundaries ⟨w ω,hw⟩
    (∀ x : A.Cohomology, ∃ (q : ℚ) (y : A.Cohomology), x = q • (1 : A.Cohomology) + v*y) ∧
    Function.Injective (fun x : A.Cohomology => v*x) := by
  let c : A.cycles := ⟨w ω,hw⟩
  let π := Ideal.Quotient.mkₐ ℚ A.boundaries
  have cw (a : A) : w ω * a = a * w ω :=
    commute (B := A) (ω ()).property hm.add_one a
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,z,e⟩ := hs (l D a.val) (by rw [← D.l.chain,show A.d a.val = 0 from a.property,map_zero])
    obtain ⟨b,d,rfl⟩ := two D hm z
    rw [dtwo] at e
    have h := two_eq D a.val 0 (q • (1:A) + (A.d b + parity A.grade d * w ω)) (A.d d)
      (by simpa [map_add,add_assoc] using e)
    let y : A.cycles := ⟨parity A.grade d,by change A.d (parity A.grade d) = 0; rw [A.d_parity,← h.2,map_zero,neg_zero]⟩
    refine ⟨q,π y,?_⟩
    change π a = q • (1 : A.Cohomology) + π c * π y
    rw [← map_mul,← map_one π,← map_smul,← map_add]
    apply Ideal.Quotient.eq.mpr
    refine ⟨b,?_⟩
    change A.d b = a.val - (q • (1:A) + w ω * parity A.grade d)
    rw [h.1,cw]; abel
  · have ker (x : A.Cohomology) (e : π c * x = 0) : x = 0 := by
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      change π c * π a = 0 at e
      rw [← map_mul] at e
      obtain ⟨b,hb⟩ := (Ideal.Quotient.eq_zero_iff_mem.mp e : ∃ b, A.d b = w ω * a.val)
      change A.d b = w ω * a.val at hb
      have closed : D.T.d (l D (-b) + l D (parity A.grade a.val) * U D) = 0 := by
        rw [dtwo,A.d_parity,show A.d a.val = 0 from a.property,map_zero,neg_zero,
          A.parity_sq,map_neg,hb,cw,neg_add_cancel,map_zero,zero_mul,add_zero]
      obtain ⟨q,z,hz⟩ := hs _ closed
      obtain ⟨s,d,rfl⟩ := two D hm z
      rw [dtwo] at hz
      have h := two_eq D (-b) (parity A.grade a.val)
        (q • (1:A) + (A.d s + parity A.grade d * w ω)) (A.d d)
        (by simpa [map_add,add_assoc] using hz)
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact ⟨-parity A.grade d,by rw [map_neg,A.d_parity,← h.2,A.parity_sq,neg_neg]⟩
    intro x y e
    exact sub_eq_zero.mp (ker (x-y) (by rw [mul_sub];exact sub_eq_zero.mpr e))

open Polynomial in
lemma prescribe (hm : Even m) (g : ℕ → L m) :
    ∃ f : L m →ₗ[ℚ] L m, ∀ k : ℕ, f (t m ^ k) = g k := by
  obtain ⟨p,hp⟩ := eval (m := m) (X : ℚ[X]) (by rw [(hm.mul_right m).neg_one_pow,one_smul])
  refine ⟨(lsum (fun k => (LinearMap.id (R := ℚ) (M := ℚ)).smulRight (g k))).comp
    p.toLinearMap,?_⟩
  intro k
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_pow,hp,lsum_apply]
  rw [← one_mul (Polynomial.X ^ k : ℚ[X]),← C_1,C_mul_X_pow_eq_monomial,sum_monomial_index] <;> simp

lemma dpow (hm : Even m) (k : ℕ) :
    D.T.d (U D ^ (k+1)) = ((k:ℚ)+1) • (l D (w ω) * U D ^ k) := by
  have h : D.T.d (U D) = l D (w ω) := D.twist ()
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [pow_succ',D.T.leibniz,h,D.T.parity_mem (memU D),hm.neg_one_pow,one_smul,ih,
      mul_smul_comm,commute (B := D.T) (memU D) hm, mul_assoc,← pow_succ,Nat.cast_succ,
      add_smul,one_smul,add_comm]
    simp only [add_smul,one_smul]

/-- In even fiber degree, formal differentiation commutes with the twisted differential. Termwise integration proves surjectivity and identifies the kernel. -/
lemma calculus (hm : Even m) :
    ∃ δ : D.T →ₗ[ℚ] D.T, (∀ a, δ (l D a) = 0) ∧ δ (U D) = 1 ∧
      (∀ x, δ (D.T.d x) = D.T.d (δ x)) ∧ Function.Surjective δ ∧
      (∀ x, δ x = 0 → ∃ a, x = l D a) := by
  obtain ⟨f,hf⟩ := prescribe hm (fun k => (k:ℚ) • (t m ^ (k-1)))
  obtain ⟨g,hg⟩ := prescribe hm (fun k => ((k:ℚ)+1)⁻¹ • (t m ^ (k+1)))
  let δ := act D f
  let I := act D g
  have df (a : A) (k : ℕ) :
      δ (l D a * U D ^ k) = (k:ℚ) • (l D a * U D ^ (k-1)) := by
    unfold δ U
    rw [← map_pow,act_pure,hf,map_smul,map_pow,mul_smul_comm]
  have ig (a : A) (k : ℕ) :
      I (l D a * U D ^ k) = ((k:ℚ)+1)⁻¹ • (l D a * U D ^ (k+1)) := by
    unfold I U
    rw [← map_pow,act_pure,hg,map_smul,map_pow,mul_smul_comm]
  have dl (a : A) : δ (l D a) = 0 := by simpa using df a 0
  have diff (a : A) (k : ℕ) :
      D.T.d (l D a * U D ^ (k+1)) =
      l D (A.d a) * U D ^ (k+1) + ((k:ℚ)+1) •
        (l D (parity A.grade a * w ω) * U D ^ k) := by
    rw [D.T.leibniz,parity_l,dpow D hm,mul_smul_comm,map_mul,mul_assoc,← D.l.chain]
  refine ⟨δ,dl,by simpa using df 1 1,?_,?_,?_⟩
  · intro x
    apply terms D _ _ _ x
    · intro a b h k;rw [map_add,map_add,map_add,map_add,h,k]
    · intro a k
      match k with
      | 0 => rw [pow_zero,mul_one,dl,map_zero,← D.l.chain,dl]
      | 1 => rw [diff,map_add,map_smul,df,df,df]; simp [D.l.chain,l]
      | k+2 =>
        rw [diff,map_add,map_smul,df,df,df]
        simp only [show k+2-1 = k+1 by omega,Nat.add_sub_cancel,Nat.cast_succ,map_smul,diff,smul_add]
  · have right (x : D.T) : δ (I x) = x := by
      apply terms D _ _ _ x
      · intro a b h k; rw [map_add,map_add,h,k]
      · intro a k
        rw [ig,map_smul,df,Nat.add_sub_cancel,Nat.cast_succ,inv_smul_smul₀ (by positivity)]
    exact fun x => ⟨I x,right x⟩
  · have decomp (x : D.T) : ∃ a, x - I (δ x) = l D a := by
      apply terms D _ _ _ x
      · rintro a b ⟨y,h⟩ ⟨z,k⟩
        exact ⟨y+z,by rw [map_add,map_add,map_add,← h,← k];abel⟩
      · intro a k
        cases k with
        | zero => exact ⟨a,by simp [dl]⟩
        | succ k => exact ⟨0,by rw [df,map_smul,Nat.add_sub_cancel,ig,Nat.cast_succ,
            smul_inv_smul₀ (by positivity),sub_self,map_zero]⟩
    intro x hx
    simpa [hx] using decomp x

/-- Given a primitive z modulo constants, its fiber derivative is closed. Lift a primitive of that derivative modulo constants and subtract a boundary from z to reduce it to a linear polynomial. -/
lemma oddSpan (hm : Even m) (hs : Simple D.T) (hw : A.d (w ω) = 0) :
    ∀ x : A.Cohomology, ∃ q r : ℚ,
      x = q • (1 : A.Cohomology) + r • Ideal.Quotient.mk A.boundaries ⟨w ω,hw⟩ := by
  obtain ⟨δ,dl,du,chain,sur,ker⟩ := calculus D hm
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,z,e⟩ := hs (l D a.val) (by rw [← D.l.chain,show A.d a.val = 0 from a.property,map_zero])
  have one : δ 1 = 0 := by simpa using dl 1
  have dz : D.T.d (δ z) = 0 := by
    have eq := congrArg δ e
    rw [dl,map_add,map_smul,one,smul_zero,zero_add,chain] at eq
    exact eq.symm
  obtain ⟨r,y,ey⟩ := hs _ dz
  obtain ⟨p,rfl⟩ := sur y
  obtain ⟨b,hb⟩ := ker (z - (r • U D + D.T.d p)) (by
    rw [map_sub,map_add,map_smul,chain,du,← ey,sub_self])
  rw [sub_eq_iff_eq_add.mp hb,map_add,map_add,map_smul,D.T.square,add_zero,
    show D.T.d (U D) = l D (w ω) from D.twist (),← D.l.chain] at e
  have ea : a.val = q • (1:A) + (A.d b + r • w ω) := base_inj D (by
    rw [map_add,map_add,map_smul,map_smul,map_one];exact e)
  refine ⟨q,r,?_⟩
  let π := Ideal.Quotient.mkₐ ℚ A.boundaries
  change π a = q • (1 : A.Cohomology) + r • π ⟨w ω,hw⟩
  rw [← map_one π,← map_smul,← map_smul,← map_add]
  apply Ideal.Quotient.eq.mpr
  refine ⟨b,?_⟩
  change A.d b = a.val - (q • (1:A) + r • w ω)
  rw [ea];abel

lemma calculation (hs : Simple D.T) (hw : A.d (w ω) = 0)
    (ε : A →ₐ[ℚ] ℚ) (ed : ∀ a, ε (A.d a) = 0) (ew : ε (w ω) = 0)
    (non : ∀ z, D.T.d z ≠ 1) :
    Spec.Calculation A (m+1) (Ideal.Quotient.mk A.boundaries ⟨w ω,hw⟩) := by
  let c : A.cycles := ⟨w ω,hw⟩
  let π := Ideal.Quotient.mkₐ ℚ A.boundaries
  refine ⟨?_,?_,?_⟩
  · intro q x h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change q • (1 : A.Cohomology) = π c * π a at h
    rw [← map_one π,← map_smul,← map_mul] at h
    obtain ⟨z,hz⟩ := Ideal.Quotient.eq.mp h
    change A.d z = q • (1:A) - w ω * a.val at hz
    have e := ed z
    simpa [hz,ew] using e
  · intro hn
    exact evenCalc D (Nat.even_add_one.mp hn |> Nat.not_even_iff_odd.mp) hs hw
  · intro hn
    have hm : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hn)
    refine ⟨?_,?_,oddSpan D hm hs hw⟩
    · change π c * π c = 0
      rw [← map_mul,show c * c = 0 from Subtype.ext (square_zero (B := A) (ω ()).property hn),map_zero]
    · intro h
      obtain ⟨a,ha⟩ := Ideal.Quotient.eq_zero_iff_mem.mp h
      change A.d a = w ω at ha
      obtain ⟨δ,dl,du,chain,_⟩ := calculus D hm
      obtain ⟨q,z,e⟩ := hs (U D - l D a) (by
        rw [map_sub,← D.l.chain,ha,show D.T.d (U D) = l D (w ω) from D.twist (),sub_self])
      have one : δ 1 = 0 := by simpa using dl 1
      apply non (δ z)
      have ee := congrArg δ e
      rw [map_sub,du,dl,sub_zero,map_add,map_smul,one,smul_zero,zero_add,chain] at ee
      exact ee.symm
end

open P202.Cellular P202Specs.SingularChains CategoryTheory Opposite PL PL.Integration
open scoped Simplicial
open HCG (forgetK)
open HReplacements.Spec
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def vertex (x : X) : (TopCat.toSSet.obj (TopCat.of X)).obj (op ⦋0⦌) :=
  (simplexEquiv (TopCat.of X) 0).symm (ContinuousMap.const _ x)

lemma aug (hc : simplexContraction) (x : X) :
    ∃ ε : Alg P X →ₐ[ℚ] ℚ, (∀ a, ε ((Alg P X).d a) = 0) ∧
      ∀ i a, a ∈ (Alg P X).grade (i+1) → ε a = 0 := by
  obtain ⟨ε,_,_,hi,hd,_⟩ := hc _ (S.form ⦋0⦌)
  let f := (P.obj (TopCat.toSSet.obj (TopCat.of X))).ev ⦋0⦌ (vertex x)
  exact ⟨ε.comp f.toAlgHom,fun a => by rw [AlgHom.comp_apply,f.chain,hd],
    fun i a ha => hi i _ (f.graded ha)⟩

lemma scalar0 (hc : simplexContraction) [Subsingleton X] (x : X)
    (a : Alg P X) (ha : a ∈ (Alg P X).grade 0) (da : (Alg P X).d a = 0) :
    ∃ q : ℚ, a = q • (1 : Alg P X) := by
  let K := TopCat.toSSet.obj (TopCat.of X)
  let v := vertex x
  let f := (P.obj K).ev ⦋0⦌ v
  obtain ⟨ε,h,_,_,_,_,hz,hh⟩ := hc _ (S.form ⦋0⦌)
  have eq := hh (f.toAlgHom a)
  rw [hz _ (f.graded ha),← f.chain,da,map_zero,map_zero,map_zero,add_zero,
    eq_comm,sub_eq_zero,Algebra.algebraMap_eq_smul_one] at eq
  refine ⟨ε (f.toAlgHom a), (P.obj K).separate _ _ ?_⟩
  intro m y
  let g : m ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  have hy : K.map g.op v = y := by
    apply (simplexEquiv (TopCat.of X) m.len).injective
    exact ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have e := (P.obj K).compatible a g v
  dsimp only at e
  rw [hy] at e
  rw [← e,eq,map_smul,map_one,map_smul,map_one]
  simp

/-- Recover the point in the identity homotopy fiber from the starting point of the path. -/
def back (y : Y) : C(Paths y,hofib (ContinuousMap.id Y) y) where
  toFun z := forgetK.symm ⟨forgetK.symm ⟨(start y z,(forgetK z).val),rfl⟩,(forgetK z).property⟩
  continuous_toFun := by
    apply (HCGMaps.liftMap _).mpr
    apply Continuous.subtype_mk
    apply (HCGMaps.liftMap _).mpr
    apply Continuous.subtype_mk
    exact ((HCGMaps.eval Y).comp
      ((continuous_subtype_val.comp HCGMaps.forgetContinuous).prodMk continuous_const)).prodMk
      (continuous_subtype_val.comp HCGMaps.forgetContinuous)

lemma back_left (y : Y) (z : hofib (ContinuousMap.id Y) y) :
    back y (forgetBase (ContinuousMap.id Y) y z) = z := by
  apply forgetK.injective
  apply Subtype.ext
  apply forgetK.injective
  apply Subtype.ext
  exact Prod.ext (forgetK (forgetK z).val).property rfl

lemma transfer {A B : CDGA.{u}} (F : CDGA.Hom A B) (hf : F.IsQuasiIso)
    (hs : Simple B) : Simple A := by
  intro a ha
  obtain ⟨q,b,hb⟩ := hs (F.toAlgHom a) (by rw [← F.chain,ha,map_zero])
  let x : A.cycles := ⟨a,ha⟩
  let y : A.cycles := q • (1:A.cycles)
  have e : Ideal.Quotient.mk A.boundaries x = Ideal.Quotient.mk A.boundaries y := by
    apply hf.1
    apply Ideal.Quotient.eq.mpr
    refine ⟨b,?_⟩
    change B.d b = F.toAlgHom a - F.toAlgHom (q • (1:A))
    rw [hb,map_smul,map_one,add_sub_cancel_left]
  obtain ⟨z,hz⟩ := Ideal.Quotient.eq.mp e
  change A.d z = a - q • (1:A) at hz
  exact ⟨q,z,by rw [hz,add_sub_cancel]⟩

lemma nonexact {A : CDGA.{u}} (F : CDGA.Hom A (Alg P X)) (x : X) :
    ∀ z, A.d z ≠ 1 := by
  obtain ⟨ε,h,_⟩ := aug P C5_12.contraction x
  intro z e
  have he := h (F.toAlgHom z)
  rw [← F.chain,e,map_one,map_one] at he
  exact one_ne_zero he

lemma step (stages : C5_14.Spec.principalStages.{u})
    (acyclic : ∀ (S : SimplexSystem) (P : PolynomialForms.{u} S)
      (Y : Type u) [TopologicalSpace Y] (y : Y),
      Simple (Alg P (hofib (ContinuousMap.id Y) y))) :
    Spec.inductionStep.{u} := by
  intro S P J hJ
  obtain ⟨h,hn,st⟩ := stages P J hJ
  refine ⟨h,hn,?_⟩
  intro W _ _ _ b r Y _ _ M
  obtain ⟨pc,ex,hp⟩ := st W Unit b r Y M
  refine ⟨pc,ex,?_⟩
  intro free α ha
  let := C1_6.cwGenerated Y
  obtain ⟨_,_,_,D,F,_,_,_,_,hf,_⟩ := hp free Y
    ⟨Y,inferInstance,inferInstance,⟨ContinuousMap.HomotopyEquiv.refl Y⟩⟩
    (ContinuousMap.id Y) α ha α (fun i => ⟨0,by
      change _ = _ + (Alg P Y).d 0
      rw [map_zero,add_zero]
      exact ((C5_11.spaceLaws P).1 _ _).symm⟩)
  obtain ⟨ε,ed,ew⟩ := aug P C5_12.contraction M.point
  exact calculation D (transfer F hf (acyclic S P Y M.point)) (ha ()).1 ε ed
    (ew (r+1) _ (α ()).property) (nonexact P F (forgetK.symm ⟨constantPath _ M.point,rfl⟩))

open HUniversalPrimitive
lemma path_contract (y : Y) : ContinuousMap.Homotopic
    (ContinuousMap.id (hofib (ContinuousMap.id Y) y))
    (ContinuousMap.const _ (back y (fixedPath y))) := by
  let f := pathMap (ContinuousMap.id Y) y
  let H := ((ContinuousMap.Homotopy.refl (back y)).comp (contraction y)).comp
    (ContinuousMap.Homotopy.refl f)
  have e : ((back y).comp (ContinuousMap.id _)).comp f = ContinuousMap.id _ :=
    ContinuousMap.ext (back_left y)
  rw [← e]
  exact ⟨H⟩

lemma constant_scalar (x : X) (a : Form P X m) (ha : (Alg P X).d a.val = 0) :
    ∃ q : ℚ, (pull P (ContinuousMap.const X x)).toAlgHom a.val = q • (1 : Alg P X) := by
  cases m with
  | succ n => exact ⟨0,by rw [zero_smul,constant_zero]⟩
  | zero =>
    let f := ContinuousMap.const X (PUnit.unit : PUnit.{u+1})
    let g := ContinuousMap.const PUnit.{u+1} x
    obtain ⟨q,hq⟩ := scalar0 P C5_12.contraction PUnit.unit _
      ((pull P g).graded a.property) (by rw [← (pull P g).chain,ha,map_zero])
    exact ⟨q,by
      change (pull P (g.comp f)).toAlgHom a.val = _
      rw [← pull_comp,hq,map_smul,map_one]⟩

lemma contract_simple (x : X) (h : ContinuousMap.Homotopic
    (ContinuousMap.id X) (ContinuousMap.const X x)) : Simple (Alg P X) := by
  intro a ha
  refine HHirschDisk.cycle_induction (Alg P X)
    (fun z => ∃ (q : ℚ) (b : Alg P X), z = q • (1 : Alg P X) + (Alg P X).d b)
    ⟨0,0,by simp⟩ ?_ ?_ a ha
  · rintro _ _ ⟨q,b,rfl⟩ ⟨r,c,rfl⟩
    exact ⟨q+r,b+c,by rw [add_smul,map_add,add_add_add_comm]⟩
  · intro i z dz
    obtain ⟨q,eq⟩ := constant_scalar P x z dz
    obtain ⟨b,eb⟩ := HHirschDisk.homotopy_cycle P h z.val dz
    rw [eq,show (pull P (ContinuousMap.id X)).toAlgHom z.val = z.val from
        (C5_11.spaceLaws P).1 _ _] at eb
    exact ⟨q,-b,by rw [map_neg,eb]; abel⟩

/-- Apply the principal stage to the identity of the labelled space.
The two coefficient calculations above avoid an induction on possible
higher differentials. -/
theorem inductionStep : Spec.inductionStep.{u} :=
  step C5_14.principalStages fun _ Q _ _ y => contract_simple Q _ (path_contract y)

end JointTopology.Homotopy.HEMInduct
