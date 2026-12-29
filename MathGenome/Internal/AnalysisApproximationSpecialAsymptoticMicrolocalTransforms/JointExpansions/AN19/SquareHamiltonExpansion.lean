import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SquareHamiltonExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactComposition

noncomputable section
namespace JointExpansions.AN19.SquareHamiltonExpansion
open Commutator RealPrincipal.Geometry CompactComposition Bookkeeping
open private degAdd word len from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {n : ℕ}

private lemma indices_two :
    indices n 2 = insert 0 (Finset.univ.image (unitMI (n := n))) := by
  ext α
  rw [index_mem, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro h
    by_cases hz : α = 0
    · exact Or.inl hz
    obtain ⟨j,hj⟩ : ∃ j, α j ≠ 0 := by
      by_contra! he
      exact hz (funext he)
    have he := unit_sub α j hj
    have hd := congrArg degree he
    rw [degAdd, unitDeg] at hd
    have hu : α - unitMI j = 0 := by
      funext i
      have hi : (α - unitMI j) i ≤ degree (α - unitMI j) :=
        Finset.single_le_sum (f := α - unitMI j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change _ = (0 : ℕ)
      omega
    rw [hu, zero_add] at he
    exact Or.inr ⟨j,Finset.mem_univ _,he⟩
  · rintro (rfl | ⟨i,_,rfl⟩)
    · simp [degree]
    · simp

private lemma baseAxis (i : Fin n) (r : Sym n) (z : Phase n) :
    mixed (unitMI i) 0 r z = fderiv ℝ r z (X i) := by
  have hm : X i ∈ word (unitMI i) 0 := by
    apply List.mem_append_left
    apply List.mem_map_of_mem (f := fun v : E n => (v,(0 : E n)))
    exact List.mem_flatMap.mpr ⟨i,by simp,by simp [unitMI]⟩
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp ((len (unitMI i) 0).trans
    (by simp [degree,unitMI,Pi.single_apply]))
  rw [hv,List.mem_singleton] at hm
  change partials (word (unitMI i) 0) r z = _
  rw [hv,hm]
  rfl

theorem expansion_two {n : ℕ} (p r : Sym n) (z : Phase n) :
    expansion p r 2 z = p z * r z + (-Complex.I) *
      ∑ i, fderiv ℝ p z (Y i) * fderiv ℝ r z (X i) := by
  have hn : (0 : MI n) ∉ Finset.univ.image unitMI := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have := unitDeg i
    rw [hi] at this
    simp [degree] at this
  have hinj : Function.Injective (unitMI (n := n)) := by
    intro i j h
    by_contra hij
    have := congrFun h i
    simp [unitMI,Pi.single_apply,hij] at this
  rw [expansion,indices_two,Finset.sum_insert hn,Finset.sum_image hinj.injOn,Finset.mul_sum]
  congr 1
  · simp [mix0,degree]
  · apply Finset.sum_congr rfl
    intro i _
    have hf : (∏ j, ((unitMI i j).factorial : ℂ)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      by_cases h : j = i <;> simp [unitMI,Pi.single_apply,h]
    rw [hf,div_one,freqAxis,baseAxis,unitDeg,pow_one,mul_left_comm]
    rfl

private lemma grad_coord (f : E n → ℝ) (x : E n) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (axis i) := by
  rw [← inner_gradient_left]
  simp only [axis,EuclideanSpace.inner_single_right,conj_trivial,one_mul]

private lemma field_sum {q : Phase n → ℝ} {z : Phase n} (hq : DifferentiableAt ℝ q z) :
    principalHamiltonField q z =
      ∑ i, (fderiv ℝ q z (Y i) • X i - fderiv ℝ q z (X i) • Y i) := by
  have hy : HasFDerivAt (fun y : E n => (z.1,y))
      (ContinuousLinearMap.inr ℝ (E n) (E n)) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hx : HasFDerivAt (fun x : E n => (x,z.2))
      (ContinuousLinearMap.inl ℝ (E n) (E n)) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have ey (i : Fin n) : gradient (fun y => q (z.1,y)) z.2 i = fderiv ℝ q z (Y i) := by
    rw [grad_coord,show fderiv ℝ (fun y => q (z.1,y)) z.2 = _ from
      (hq.hasFDerivAt.comp z.2 hy).fderiv]
    rfl
  have ex (i : Fin n) : gradient (fun x => q (x,z.2)) z.1 i = fderiv ℝ q z (X i) := by
    rw [grad_coord,show fderiv ℝ (fun x => q (x,z.2)) z.1 = _ from
      (hq.hasFDerivAt.comp z.1 hx).fderiv]
    rfl
  apply Prod.ext
  · rw [Prod.fst_sum]
    change gradient (fun y => q (z.1,y)) z.2 = _
    exact (axis_sum _).symm.trans (Finset.sum_congr rfl fun i _ => by
      rw [ey]
      simp [X,Y,axis])
  · rw [Prod.snd_sum]
    change -gradient (fun x => q (x,z.2)) z.1 = _
    rw [← axis_sum (gradient (fun x => q (x,z.2)) z.1), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ex]
    simp [X,Y,axis]

private lemma complex_diff {q : Phase n → ℝ} {z : Phase n}
    (hq : DifferentiableAt ℝ q z) (v : Phase n) :
    fderiv ℝ (fun w => (q w : ℂ)) z v = (fderiv ℝ q z v : ℂ) := by
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp z hq.hasFDerivAt).fderiv v

theorem hamilton_real {n : ℕ} {q a : Phase n → ℝ} {z : Phase n}
    (hq : DifferentiableAt ℝ q z) (ha : DifferentiableAt ℝ a z) :
    hamilton (fun w => (q w : ℂ)) (fun w => (a w : ℂ)) z = (hamiltonAction q a z : ℂ) := by
  rw [hamilton,hamiltonAction,field_sum hq,map_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [complex_diff hq,complex_diff ha,map_sub,map_smul,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul]

end JointExpansions.AN19.SquareHamiltonExpansion
