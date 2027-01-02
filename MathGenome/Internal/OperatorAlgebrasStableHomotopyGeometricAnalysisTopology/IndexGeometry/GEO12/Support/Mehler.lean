import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Mehler
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section
namespace IndexGeometry.GEO12.Mehler
open Matrix
variable {m r : ℕ}

theorem series_zero {B : Type} [Ring B] [Algebra ℝ B] (k : ℕ) :
    series k (0 : B) = 1 := by
  unfold series
  rw [Finset.sum_range_succ']
  simp

theorem diagonal (R : Spatial m) (F : Mat m r) : Diagonal R F := by
  intro t _
  simp [kernel, gaussian, quadratic, series_zero, q, smul_assoc]

theorem A_commute (R B : Spatial m) (t : ℝ) (h : Commute R B) :
    Commute (A R t) B := by
  unfold A
  apply Commute.smul_left
  apply Commute.mul_left
  · exact Commute.sum_left _ _ _ fun _ _ => ((h.smul_left _).pow_left _).smul_left _
  · unfold ratio
    refine Commute.sum_left _ _ _ fun i _ => Commute.pow_left ?_ i
    apply (Commute.one_left B).sub_left
    exact Commute.sum_left _ _ _ fun _ _ => ((h.smul_left _).pow_left _).smul_left _

theorem A_symm (R : Spatial m) (h : Rᵀ = -R) (t : ℝ) :
    (A R t).IsSymm := by
  have hp (j : ℕ) : (((t/2) • R)^(2*j))ᵀ = ((t/2) • R)^(2*j) := by
    rw [transpose_pow, transpose_smul, h, smul_neg]
    exact (even_two_mul j).neg_pow ((t/2) • R)
  have hs : (sinhc R t)ᵀ = sinhc R t := by
    simp only [sinhc, transpose_sum, transpose_smul, hp]
  have hc : (ch R t)ᵀ = ch R t := by
    simp only [ch, transpose_sum, transpose_smul, hp]
  have hr : (ratio R t)ᵀ = ratio R t := by
    simp only [ratio, transpose_sum, transpose_pow, transpose_sub, transpose_one, hs]
  have hR : Commute (ratio R t) R := by
    unfold ratio
    refine Commute.sum_left _ _ _ fun i _ => Commute.pow_left ?_ i
    apply (Commute.one_left R).sub_left
    exact Commute.sum_left _ _ _ fun _ _ =>
      (((Commute.refl R).smul_left _).pow_left _).smul_left _
  have hh : Commute (ch R t) (ratio R t) :=
    Commute.sum_left _ _ _ fun _ _ => ((hR.symm.smul_left _).pow_left _).smul_left _
  rw [IsSymm, A, transpose_smul, transpose_mul, hc, hr, hh.eq]

def J (m : ℕ) := Ideal.span {a : S m | Two a}

theorem degree_vanish (n k : ℕ) (hk : 2*m < k + 2*n)
    (y : S m) (hy : y.val ∈ ⋀[ℂ]^k (V m)) (x : S m) (hx : x ∈ J m ^ n) :
    x * y = 0 := by
  induction n generalizing k x y with
  | zero =>
    have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (Pi.basisFun ℂ (Fin (2*m))) (Module.Basis.span_eq _) k
      (by simpa using hk)
    have hz : y = 0 := Subtype.ext (congrArg (fun z : ⋀[ℂ]^k (V m) => z.val)
      (Subsingleton.elim (⟨y.val, hy⟩ : ⋀[ℂ]^k (V m)) 0))
    rw [hz, mul_zero]
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.smul_induction_on (p := fun z : S m => z * y = 0) (R := S m) (A := S m) (M := S m) (I := J m ^ n) (N := J m) hx ?_ ?_
    · intro a ha b hb
      change a * b * y = 0
      induction hb using Submodule.span_induction with
      | mem b hb =>
        rw [mul_assoc]
        apply ih (k+2) (by omega) _ _ _ ha
        rw [mul_comm b y]
        change y.val * b.val ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ (M := V m))) ^ (k+2)
        rw [pow_add]
        exact Submodule.mul_mem_mul hy (show Two b from hb)
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add, add_mul, hu, hv, add_zero]
      | smul c u _ hu => rw [smul_eq_mul, mul_left_comm, mul_assoc c, hu, mul_zero]
    · intro u v hu hv
      rw [add_mul, hu, hv, add_zero]

theorem J_nil {x : S m} (hx : x ∈ J m ^ (m+1)) : x = 0 := by
  simpa using degree_vanish (m+1) 0 (by omega) (1 : S m)
    (by change (1 : E m) ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ (M := V m))) ^ 0
        rw [pow_zero]; exact Submodule.one_le.mp le_rfl) x hx

def reduce (m r : ℕ) := (Ideal.Quotient.mkₐ ℝ (J m)).mapMatrix (m := Fin r)

theorem reduce_two (B : Mat m r) (h : ∀ i j, Two (B i j)) : reduce m r B = 0 := by
  apply Matrix.ext; intro i j
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (h i j))

theorem reduce_sinhc (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    reduce m (2*m) (sinhc R t) = 1 := by
  unfold sinhc
  rw [Finset.sum_range_succ']
  simp [map_smul, reduce_two R h]

theorem reduce_ratio (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    reduce m (2*m) (ratio R t) = 1 := by
  unfold ratio
  rw [Finset.sum_range_succ']
  simp [reduce_sinhc R h]

theorem matrix_nil (B : Mat m r) (h : reduce m r B = 0) : B^(m+1) = 0 := by
  have hb (i j : Fin r) : B i j ∈ J m :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun M => M i j) h)
  have hp (n : ℕ) (i j : Fin r) : (B^n) i j ∈ J m ^ n := by
    induction n generalizing i j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_mul (ih i k) (hb k j)
  apply Matrix.ext; intro i j
  exact J_nil (hp _ i j)

theorem ratio_inverse (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    sinhc R t * ratio R t = 1 := by
  have hn := matrix_nil (1 - sinhc R t) (by rw [map_sub, map_one, reduce_sinhc R h, sub_self])
  have he := mul_geom_sum (1 - sinhc R t) (m+1)
  rw [hn, zero_sub, sub_right_comm, sub_self, zero_sub] at he
  exact neg_injective ((neg_mul (sinhc R t) (ratio R t)).symm.trans he)

private theorem root_aux {B : Type} [CommRing B] [Algebra ℝ B] (I : Ideal B)
    (d : B) (hd : d - 1 ∈ I) (n : ℕ) :
    let y := (fun z : B => (1/2 : ℝ) • (d - 1 - z^2))^[n] 0
    y ∈ I ∧ d - (1+y)^2 ∈ I^(n+1) := by
  let a := algebraMap ℝ B (1/2)
  have ha : 2*a = 1 := by
    unfold a
    rw [← map_ofNat (algebraMap ℝ B) 2, ← map_mul]
    norm_num
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let y := (fun z : B => (1/2 : ℝ) • (d - 1 - z^2))^[n] 0
    obtain ⟨hy, he⟩ : y ∈ I ∧ d - (1+y)^2 ∈ I^(n+1) := ih
    let w := a * (d - 1 - y^2)
    have hw : w ∈ I := I.mul_mem_left _ (I.sub_mem hd (by rw [sq]; exact I.mul_mem_left _ hy))
    rw [Algebra.smul_def]
    refine ⟨hw, ?_⟩
    change d - (1+w)^2 ∈ I^(n+1+1)
    have hw' : 2*w = d - 1 - y^2 := by unfold w; rw [← mul_assoc, ha, one_mul]
    have he' : y - w = -a * (d - (1+y)^2) := by
      linear_combination -y * ha - a * hw' + w * ha
    have hrew : d - (1+w)^2 = (y-w)*(y+w) := by linear_combination -hw'
    rw [hrew, he', pow_succ _ (n+1)]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ he) (I.add_mem hy hw)

private theorem det_mem {B : Type} [CommRing B] [Algebra ℝ B] (I : Ideal B)
    (T : Matrix (Fin r) (Fin r) B) (h : (Ideal.Quotient.mkₐ ℝ I).mapMatrix T = 1) :
    T.det - 1 ∈ I := by
  apply Ideal.Quotient.eq.mp
  rw [map_one, RingHom.map_det]
  exact (congrArg Matrix.det h).trans det_one

theorem root_square (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    (root R t)^2 = (ratio R t).det := by
  have hd := det_mem (J m) (ratio R t) (reduce_ratio R h t)
  exact (sub_eq_zero.mp (J_nil (root_aux _ _ hd m).2)).symm

theorem formula (R : Spatial m) (hs : Rᵀ = -R) (h : ∀ i j, Two (R i j)) :
    Formula R := fun t _ =>
  ⟨ratio_inverse R h t, root_square R h t, A_symm R hs t, A_commute R R t (.refl _)⟩


private theorem term_D {B : Type} [Ring B] [Algebra ℝ B] (z : B)
    (l : B →ₗ[ℝ] ℝ) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s : ℝ => l ((((j+1).factorial : ℝ)⁻¹) • (s • z)^(j+1)))
      (l (z * (((j.factorial : ℝ)⁻¹) • (t • z)^j))) t := by
  simp only [smul_pow, map_smul, smul_eq_mul, mul_smul_comm, ← pow_succ']
  convert (((hasDerivAt_pow (j+1) t).mul_const (l (z^(j+1)))).const_mul
    (((j+1).factorial : ℝ)⁻¹)) using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem series_D {B : Type} [Ring B] [Algebra ℝ B] (z : B)
    (n : ℕ) (hz : z^(n+1) = 0) (t : ℝ) :
    D (fun s => series n (s • z)) t (z * series n (t • z)) := by
  intro l
  unfold series
  rw [Finset.sum_range_succ, mul_add, smul_pow, mul_smul_comm, mul_smul_comm, ← pow_succ', hz, smul_zero, smul_zero, add_zero,
    Finset.mul_sum, map_sum]
  simp_rw [Finset.sum_range_succ' (n := n), map_add, map_sum, pow_zero]
  exact (HasDerivAt.fun_sum (u := Finset.range n) fun j _ => term_D z l t j).add_const _

theorem twist_D (F : Mat m r) (h : ∀ i j, Two (F i j)) (t : ℝ) :
    D (twist F) t ((-F) * twist F t) := by
  have hn := matrix_nil (-F) (by rw [map_neg, reduce_two F h, neg_zero])
  unfold twist
  simpa only [twist, smul_neg, neg_smul] using series_D (-F) m hn t


theorem skew_quadratic (B : Spatial m) (h : Bᵀ = -B) (x : X m) :
    quadratic B x = 0 := by
  have he : quadratic B x = -quadratic B x := by
    unfold quadratic
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : B j i = -B i j := congrArg (fun C => C i j) h
    rw [mul_comm (x j)]
    exact (congrArg (fun b : S m => (x i * x j) • b) hij).trans (smul_neg _ _)
  have hz : (2 : ℝ) • quadratic B x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem drift_zero (R : Spatial m) (hs : Rᵀ = -R) (t : ℝ) (x : X m) :
    quadratic (Rᵀ * A R t) x = 0 := by
  apply skew_quadratic
  have ha : (A R t)ᵀ = A R t := A_symm R hs t
  rw [transpose_mul, transpose_transpose, ha, (A_commute R R t (.refl _)).eq, hs]
  exact (congrArg Neg.neg (neg_mul R (A R t))).trans (neg_neg _) |>.symm


open ExteriorAlgebra in
theorem two_central (a : E m) (ha : a ∈ ⋀[ℂ]^2 (V m)) : a ∈ S m := by
  change a ∈ (LinearMap.range (ι ℂ (M := V m))) ^ 2 at ha
  rw [sq] at ha
  refine Submodule.mul_induction_on ha ?_ (fun _ _ hu hv => (S m).add_mem hu hv)
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  apply Subalgebra.mem_center_iff.mpr
  intro b
  change Commute b (ι ℂ u * ι ℂ v)
  induction b using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes _ _
  | mul _ _ ha hb => exact ha.mul_left hb
  | add _ _ ha hb => exact ha.add_left hb
  | ι w =>
    have hn (p q : V m) := eq_neg_iff_add_eq_zero.mpr (ι_add_mul_swap (R := ℂ) p q)
    show ι ℂ w * (ι ℂ u * ι ℂ v) = (ι ℂ u * ι ℂ v) * ι ℂ w
    rw [← mul_assoc, hn w u, neg_mul, mul_assoc, hn w v, mul_neg, neg_neg, mul_assoc]


section
variable {B C : Type} [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
  {t : ℝ} {f g : ℝ → B} {a b : B}

/-- A derivative witnessed by finite linear combinations of real curves. -/
inductive Jet (t : ℝ) : (ℝ → B) → B → Prop
  | term (x : B) {r : ℝ → ℝ} {u : ℝ} (h : HasDerivAt r u t) :
      Jet t (fun s => r s • x) (u • x)
  | add {f g : ℝ → B} {a b : B} (hf : Jet t f a) (hg : Jet t g b) :
      Jet t (fun s => f s + g s) (a+b)

theorem Jet.weak (h : Jet t f a) : D f t a := by
  intro l
  induction h with
  | term x h => simpa only [map_smul, smul_eq_mul] using h.mul_const (l x)
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

theorem Jet.const (t : ℝ) (x : B) : Jet t (fun _ => x) 0 := by
  simpa only [one_smul, zero_smul] using Jet.term x (hasDerivAt_const t (1 : ℝ))

theorem Jet.map (h : Jet t f a) (L : B →ₗ[ℝ] C) :
    Jet t (fun s => L (f s)) (L a) := by
  induction h with
  | term x h => simp only [map_smul]; exact Jet.term _ h
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

theorem Jet.scale {r : ℝ → ℝ} {u : ℝ} (hf : Jet t f a) (hr : HasDerivAt r u t) :
    Jet t (fun s => r s • f s) (u • f t + r t • a) := by
  induction hf with
  | term x h =>
    simp only [smul_smul, ← add_smul]
    exact Jet.term _ (hr.mul h)
  | add _ _ ih ig =>
    simp only [smul_add]
    rw [add_add_add_comm]
    exact ih.add ig

theorem Jet.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → B} {a : ι → B}
    (h : ∀ i ∈ s, Jet t (f i) (a i)) :
    Jet t (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem D.unique (ha : D f t a) (hb : D f t b) : a = b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  rw [map_sub, (ha l).unique (hb l), sub_self]
end

section
variable {B : Type} [Ring B] [Algebra ℝ B] {t : ℝ} {f g : ℝ → B} {a b : B}

theorem Jet.mul (hf : Jet t f a) (hg : Jet t g b) :
    Jet t (fun s => f s * g s) (a * g t + f t * b) := by
  induction hf with
  | term x h =>
    simp only [smul_mul_assoc]
    exact (hg.map (LinearMap.mulLeft ℝ x)).scale h
  | add _ _ ih ig =>
    simp only [add_mul]
    rw [add_add_add_comm]
    exact ih.add ig

def Reg (t : ℝ) (f : ℝ → B) := ∃ a, Jet t f a

theorem Reg.pow (hf : Reg t f) (n : ℕ) : Reg t (fun s => f s ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨_, Jet.const _ _⟩
  | succ n ih =>
    simp only [pow_succ]
    exact ⟨_, ih.choose_spec.mul hf.choose_spec⟩

theorem Reg.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → B}
    (h : ∀ i, Reg t (f i)) : Reg t (fun x => ∑ i ∈ s, f i x) :=
  ⟨_, Jet.sum s fun i _ => (h i).choose_spec⟩

theorem Reg.sub (hf : Reg t f) (hg : Reg t g) : Reg t (fun s => f s - g s) := by
  have hn := hg.choose_spec.scale (hasDerivAt_const t (-1 : ℝ))
  simp only [neg_one_smul] at hn
  simp only [sub_eq_add_neg]
  exact ⟨_, hf.choose_spec.add hn⟩
end

def U (R : Spatial m) (t : ℝ) := t • sinhc R t

section
variable {B : Type} [Ring B] [Algebra ℝ B]

private def mon (n : ℕ) (t : ℝ) := ((n.factorial : ℝ)⁻¹) * t^n

private theorem monD (n : ℕ) (t : ℝ) : HasDerivAt (mon (n+1)) (mon n t) t := by
  unfold mon
  convert (hasDerivAt_pow (n+1) t).const_mul (((n+1).factorial : ℝ)⁻¹) using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private def oddSum (z : B) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), mon (2*j+1) t • z^(2*j)
private def evenSum (z : B) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), mon (2*j) t • z^(2*j)

private theorem oddD (z : B) (n : ℕ) (t : ℝ) :
    Jet t (oddSum z n) (evenSum z n t) :=
  Jet.sum (Finset.range (n+1)) fun j _ => Jet.term (z^(2*j)) (monD (2*j) t)

private theorem evenD (z : B) (n : ℕ) (hz : z^(n+1) = 0) (t : ℝ) :
    Jet t (evenSum z n) (z^2 * oddSum z n t) := by
  have he (j : ℕ) : z^2 * (mon (2*j+1) t • z^(2*j)) =
      mon (2*j+1) t • z^(2*(j+1)) := by
    rw [mul_smul_comm, ← pow_add, show 2 + 2*j = 2*(j+1) by omega]
  unfold oddSum evenSum
  rw [Finset.mul_sum, Finset.sum_range_succ, he n, pow_mul' z 2 (n+1), hz,
    zero_pow (by decide : 2 ≠ 0), smul_zero, add_zero]
  simp_rw [he, Finset.sum_range_succ' (n := n)]
  have hj (j : ℕ) : Jet t (fun s => mon (2*(j+1)) s • z^(2*(j+1)))
      (mon (2*j+1) t • z^(2*(j+1))) := by
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    exact Jet.term _ (monD _ _)
  have hh := (Jet.sum (Finset.range n) fun j _ => hj j).add (Jet.const t (1 : B))
  simpa [mon] using hh

end

private theorem ch_eq (R : Spatial m) : ch R = evenSum ((1/2 : ℝ) • R) m := by
  funext t
  simp only [ch, evenSum, mon, ← smul_smul, ← smul_pow, smul_smul t (1/2 : ℝ),
    mul_one_div]

private theorem U_eq (R : Spatial m) : U R = oddSum ((1/2 : ℝ) • R) m := by
  funext t
  unfold U sinhc oddSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show t / 2 = t * (1/2 : ℝ) by ring, ← smul_smul, smul_pow,
    smul_smul, smul_smul, mon, pow_succ]
  congr 1
  ring

theorem U_jet (R : Spatial m) (t : ℝ) : Jet t (U R) (ch R t) := by
  rw [U_eq, ch_eq]
  exact oddD _ _ _

theorem ch_jet (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    Jet t (ch R) (((1/4 : ℝ) • R^2) * U R t) := by
  have hn := matrix_nil ((1/2 : ℝ) • R) (by rw [map_smul, reduce_two R h, smul_zero])
  rw [U_eq, ch_eq, show (1/4 : ℝ) = (1/2 : ℝ)^2 by norm_num, ← smul_pow]
  exact evenD _ _ hn _

theorem ratio_reg (R : Spatial m) (t : ℝ) : Reg t (ratio R) := by
  have hs : Reg t (sinhc R) := by
    unfold sinhc
    apply Reg.sum
    intro j
    have hh : Reg t (fun s => (s/2) • R) :=
      ⟨_, Jet.term R ((hasDerivAt_id' t).div_const 2)⟩
    exact ⟨_, ((hh.pow (2*j)).choose_spec.scale
      (hasDerivAt_const t (((2*j+1).factorial : ℝ)⁻¹)))⟩
  unfold ratio
  apply Reg.sum
  intro j
  exact (Reg.sub (f := fun _ => 1) ⟨_, Jet.const t _⟩ hs).pow j

theorem A_reg (R : Spatial m) (h : ∀ i j, Two (R i j)) {t : ℝ} (ht : 0 < t) :
    Reg t (A R) := by
  exact ⟨_, ((ch_jet R h t).mul (ratio_reg R t).choose_spec).scale
    ((hasDerivAt_id' t).inv ht.ne')⟩

theorem UV (R : Spatial m) (h : ∀ i j, Two (R i j)) {t : ℝ} (ht : 0 < t) :
    U R t * (t⁻¹ • ratio R t) = 1 := by
  rw [U, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ ht.ne', ratio_inverse R h]

theorem AU (R : Spatial m) (h : ∀ i j, Two (R i j)) {t : ℝ} (ht : 0 < t) :
    A R t * U R t = ch R t := by
  have hv := mul_eq_one_comm.mp (UV R h ht)
  rw [A, ← mul_smul_comm, mul_assoc, hv, mul_one]

theorem A_jet (R : Spatial m) (h : ∀ i j, Two (R i j)) {t : ℝ} (ht : 0 < t) :
    Jet t (A R) ((1/4 : ℝ) • R^2 - (A R t)^2) := by
  obtain ⟨a, ha⟩ := A_reg R h ht
  have hd : D (ch R) t (a * U R t + A R t * ch R t) := by
    intro l
    apply ((ha.mul (U_jet R t)).weak l).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [AU R h hs]
  have he := hd.unique (ch_jet R h t).weak
  rw [← AU R h ht, ← mul_assoc, ← sq] at he
  have he' := congrArg (fun z : Spatial m => z * (t⁻¹ • ratio R t)) he
  simp only [add_mul, mul_assoc, UV R h ht, mul_one] at he'
  rwa [← eq_sub_of_add_eq he']

section
variable {B : Type} [CommRing B] [Algebra ℝ B] {t : ℝ}
  {ι : Type} [DecidableEq ι]

theorem Jet.prod (s : Finset ι) {f : ι → ℝ → B} {a : ι → B}
    (h : ∀ i, Jet t (f i) (a i)) :
    Jet t (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, ∏ j ∈ s, if j = i then a j else f j t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact .const _ _
  | insert i s hi ih =>
    have he : (∏ j ∈ s, if j = i then a j else f j t) = ∏ j ∈ s, f j t :=
      Finset.prod_congr rfl fun j hj => ite_eq_right (by rintro rfl; contradiction)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ite_true, he]
    have hh := (h i).mul ih
    rw [Finset.mul_sum] at hh
    convert hh using 1
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (by rintro rfl; contradiction)]

variable [Fintype ι]
omit [Algebra ℝ B] in
private theorem row_expansion (M : Matrix ι ι B) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : B) * ∏ i, M i (σ i) := by
  rw [← det_transpose, det_apply']
  rfl

theorem Jet.det {M : ℝ → Matrix ι ι B} {N : Matrix ι ι B} (h : Jet t M N) :
    Jet t (fun x => (M x).det) (∑ i, ((M t).updateRow i (N i)).det) := by
  simp_rw [row_expansion]
  rw [Finset.sum_comm]
  apply Jet.sum
  intro σ _
  let c : B := ((Equiv.Perm.sign σ : ℤ) : B)
  have he (i : ι) : Jet t (fun x => M x i (σ i)) (N i (σ i)) :=
    h.map (Matrix.entryLinearMap ℝ B i (σ i))
  have hh := (Jet.const t c).mul (Jet.prod Finset.univ he)
  simp only [zero_mul, zero_add, Finset.mul_sum] at hh
  convert hh using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

theorem Jet.det_trace {M : ℝ → Matrix ι ι B} {P : Matrix ι ι B}
    (h : Jet t M (P * M t)) :
    Jet t (fun x => (M x).det) (P.trace * (M t).det) := by
  have he (i : ι) : (P * M t) i = ∑ j, P i j • M t j := by
    ext k
    simp [Matrix.mul_apply, Finset.sum_apply]
  simpa only [he, det_updateRow_sum, smul_eq_mul, trace, diag_apply,
    Finset.sum_mul] using h.det
end

theorem q_reg (R : Spatial m) {t : ℝ} (ht : 0 < t) : Reg t (q R) := by
  have hr : Reg t (root R) := by
    have hy (n : ℕ) : Reg t (fun s =>
        (fun y : S m => (1/2 : ℝ) • ((ratio R s).det - 1 - y^2))^[n] 0) := by
      induction n with
      | zero => exact ⟨_, Jet.const t _⟩
      | succ n ih =>
        simp only [Function.iterate_succ_apply']
        have hd : Reg t (fun s => (ratio R s).det) :=
          ⟨_, (ratio_reg R t).choose_spec.det⟩
        have hh := (hd.sub (g := fun _ => 1) ⟨_, Jet.const _ _⟩).sub (ih.pow 2)
        exact ⟨_, hh.choose_spec.scale (hasDerivAt_const _ (1/2 : ℝ))⟩
    exact ⟨_, (Jet.const t 1).add (hy m).choose_spec⟩
  have hp : DifferentiableAt ℝ (pref m) t := by
    unfold pref
    exact (differentiableAt_const (4 * Real.pi) |>.mul differentiableAt_id |>.pow m).inv
      (by change (4 * Real.pi * t)^m ≠ 0; positivity)
  exact ⟨_, hr.choose_spec.scale hp.hasDerivAt⟩

private theorem det_real_smul {B : Type} [CommRing B] [Algebra ℝ B]
    (T : Matrix (Fin r) (Fin r) B) (t : ℝ) : (t • T).det = t^r • T.det := by
  have he : t • T = (algebraMap ℝ B t) • T := by
    ext i j; simp [Algebra.smul_def]
  rw [he, det_smul, Fintype.card_fin, Algebra.smul_def, map_pow]

theorem constant_prefactor (R : Spatial m) (h : ∀ i j, Two (R i j)) {t : ℝ}
    (ht : 0 < t) : (q R t * q R t) * (U R t).det =
      (pref m 1)^2 • (1 : S m) := by
  have he : (ratio R t).det * (sinhc R t).det = 1 := by
    exact (det_mul _ _).symm.trans ((congrArg Matrix.det (mul_eq_one_comm.mp (ratio_inverse R h t))).trans det_one)
  rw [q, U, det_real_smul, ← sq, smul_pow, root_square R h,
    smul_mul_assoc, mul_smul_comm, he, smul_smul]
  congr 1
  unfold pref
  rw [mul_one, mul_pow, mul_comm 2 m, pow_mul]
  field_simp

private theorem trace_solve {B : Type} [CommRing B] [Algebra ℝ B] (q v d a : B)
    (hu : IsUnit (q*q*d)) (he : (v*q+q*v)*d + q*q*(a*d) = 0) :
    v = (-1/2 : ℝ) • (a*q) := by
  have ha : 2 * algebraMap ℝ B (-1/2) = -1 := by
    rw [← map_ofNat (algebraMap ℝ B) 2, ← map_mul]
    norm_num
  have hu' : IsUnit (2 : B) := by
    rw [← map_ofNat (algebraMap ℝ B) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map (algebraMap ℝ B)
  rw [Algebra.smul_def]
  apply (hu'.mul hu).mul_left_cancel
  linear_combination q * he - q^3 * a * d * ha

theorem q_jet (R : Spatial m) (h : ∀ i j, Two (R i j)) {t : ℝ} (ht : 0 < t) :
    Jet t (q R) ((-1/2 : ℝ) • ((A R t).trace * q R t)) := by
  obtain ⟨v,hv⟩ := q_reg R ht
  have hj := U_jet R t
  rw [← AU R h ht] at hj
  have hd := ((hv.mul hv).mul hj.det_trace).weak
  have hc : D (fun s => q R s * q R s * (U R s).det) t 0 := by
    intro l
    rw [map_zero]
    apply (hasDerivAt_const t (l ((pref m 1)^2 • (1 : S m)))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [constant_prefactor R h hs]
  have hu : IsUnit (q R t * q R t * (U R t).det) := by
    rw [constant_prefactor R h ht, Algebra.smul_def, mul_one]
    exact (isUnit_iff_ne_zero.mpr (by unfold pref; positivity : (pref m 1)^2 ≠ 0)).map _
  rwa [← trace_solve _ _ _ _ hu (hd.unique hc)]

theorem evolution (R : Spatial m) (h : ∀ i j, Two (R i j)) : Evolution R :=
  fun _ ht => ⟨(A_jet R h ht).weak, (q_jet R h ht).weak⟩

section
variable {B : Type} [AddCommGroup B] [Module ℝ B]
  {t : ℝ} {f g : ℝ → B} {a b : B}

theorem Jet.scal (h : Jet t f a) (c : ℝ) :
    Jet t (fun s => c • f s) (c • a) := by
  simpa only [zero_smul,zero_add] using h.scale (hasDerivAt_const t c)

theorem Jet.sub (h : Jet t f a) (k : Jet t g b) :
    Jet t (fun s => f s - g s) (a-b) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (k.scal (-1))

theorem Jet.act {C : Type} [Ring C] [Algebra ℝ C] [Module C B] [IsScalarTower ℝ C B]
    [SMulCommClass ℝ C B] {u : ℝ → C} {v : C} (hu : Jet t u v) (hf : Jet t f a) :
    Jet t (fun s => u s • f s) (v • f t + u t • a) := by
  induction hu with
  | term x h =>
    simp only [smul_assoc]
    exact (hf.map (x • LinearMap.id : B →ₗ[ℝ] B)).scale h
  | add _ _ ih ig =>
    simp only [add_smul]
    rw [add_add_add_comm]
    exact ih.add ig

end

section
variable {B : Type} [CommRing B] [Algebra ℝ B] {t : ℝ} {f : ℝ → B} {a : B}

theorem Jet.power (h : Jet t f a) (j : ℕ) :
    Jet t (fun s => f s ^ (j+1)) (((j+1 : ℕ) : ℝ) • (a * f t ^ j)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simp only [pow_succ _ (j+1)]
    have he := ih.mul h
    rw [smul_mul_assoc, mul_assoc, ← pow_succ, mul_comm (f t ^ (j+1))] at he
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    exact he

theorem Jet.series (h : Jet t f a) (I : Ideal B) (ha : a ∈ I) (hf : f t ∈ I)
    (n : ℕ) (hn : ∀ x ∈ I^(n+1), x = 0) :
    Jet t (fun s => Mehler.series n (f s)) (a * Mehler.series n (f t)) := by
  have hz : a * f t^n = 0 := hn _ (by
    rw [pow_succ']; exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hf _))
  unfold Mehler.series
  rw [Finset.sum_range_succ, mul_add, mul_smul_comm, hz, smul_zero, add_zero, Finset.mul_sum]
  simp_rw [Finset.sum_range_succ' (n := n), pow_zero]
  have hh (j : ℕ) : Jet t (fun s => (((j+1).factorial : ℝ)⁻¹) • f s^(j+1))
      (a * (((j.factorial : ℝ)⁻¹) • f t ^ j)) := by
    have he := (h.power j).scal (((j+1).factorial : ℝ)⁻¹)
    rw [smul_smul, show (((j+1).factorial : ℝ)⁻¹) * ↑(j+1 : ℕ) = ((j.factorial : ℝ)⁻¹) by
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp] at he
    rw [mul_smul_comm]
    exact he
  simpa only [add_zero] using (Jet.sum (Finset.range n) fun j _ => hh j).add
    (Jet.const t (((Nat.factorial 0 : ℝ)⁻¹) • (1 : B)))
end

section
variable {B : Type} [CommRing B] [Algebra ℝ B] {t : ℝ} {f : ℝ → B} {a : B}

theorem Jet.exponential (h : Jet t f a) (I : Ideal B) {e : ℝ → ℝ}
    (he : DifferentiableAt ℝ e t) (hf : ∀ s, f s - e s • (1 : B) ∈ I)
    (n : ℕ) (hn : ∀ x ∈ I^(n+1), x = 0) :
    Jet t (fun s => Real.exp (e s) • Mehler.series n (f s - e s • (1 : B)))
      (a * (Real.exp (e t) • Mehler.series n (f t - e t • (1 : B)))) := by
  have hj := h.sub (Jet.term (1 : B) he.hasDerivAt)
  have ha : a - deriv e t • (1 : B) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hm := (hj.map (Ideal.Quotient.mkₐ ℝ I).toLinearMap).weak
    apply hm.unique
    have hz (s : ℝ) : (Ideal.Quotient.mkₐ ℝ I).toLinearMap (f s - e s • 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hf s)
    simp only [hz]
    exact (Jet.const _ _).weak
  have hh := (hj.series I ha (hf t) n hn).scale he.hasDerivAt.exp
  rw [mul_smul_comm]
  convert hh using 1
  simp only [Algebra.smul_def, map_mul]
  ring
end

def phase (R : Spatial m) (t : ℝ) (x : X m) :=
  (-1/4 : ℝ) • quadratic (A R t) x
def body (t : ℝ) (x : X m) := -(∑ i, x i ^ 2) / (4*t)

theorem reduce_ch (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    reduce m (2*m) (ch R t) = 1 := by
  unfold ch
  rw [Finset.sum_range_succ']
  simp [map_smul, reduce_two R h]

theorem phase_eq (R : Spatial m) (t : ℝ) (x : X m) :
    phase R t x - body t x • (1 : S m) =
      (-1/4 : ℝ) • quadratic (A R t - t⁻¹ • (1 : Spatial m)) x := by
  have hi : quadratic (t⁻¹ • (1 : Spatial m)) x =
      ((∑ i, x i ^ 2) * t⁻¹) • (1 : S m) := by
    simp [quadratic, Matrix.one_apply, smul_ite, smul_smul, ← Finset.sum_smul,
      Finset.sum_mul, sq]
  have hs : ∀ B C : Spatial m, quadratic (B-C) x = quadratic B x - quadratic C x := by
    intros; simp only [quadratic, Matrix.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [hs, hi, smul_sub, smul_smul, phase]
  congr 2
  unfold body
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem phase_mem (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) (x : X m) :
    phase R t x - body t x • (1 : S m) ∈ J m := by
  have hz : reduce m (2*m) (A R t - t⁻¹ • (1 : Spatial m)) = 0 := by
    rw [map_sub, A, map_smul, map_smul, map_mul, reduce_ch R h, reduce_ratio R h,
      map_one, one_mul, sub_self]
  have he (i j : Fin (2*m)) : (Ideal.Quotient.mkₐ ℝ (J m))
      ((A R t - t⁻¹ • (1 : Spatial m)) i j) = 0 :=
    congrArg (fun C => C i j) hz
  rw [phase_eq]
  suffices (Ideal.Quotient.mkₐ ℝ (J m))
      ((-1/4 : ℝ) • quadratic (A R t - t⁻¹ • (1 : Spatial m)) x) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mp this
  simp only [quadratic, map_smul, map_sum, he, smul_zero, Finset.sum_const_zero]

theorem gaussian_jet (R : Spatial m) (h : ∀ i j, Two (R i j))
    {u : ℝ → ℝ} {y : ℝ → X m} {s : ℝ} {a : S m}
    (he : DifferentiableAt ℝ (fun z => body (u z) (y z)) s)
    (hp : Jet s (fun z => phase R (u z) (y z)) a) :
    Jet s (fun z => gaussian R (u z) (y z)) (a * gaussian R (u s) (y s)) := by
  have hh := hp.exponential (J m) he (fun z => phase_mem R h (u z) (y z)) m
    (fun _ hx => J_nil hx)
  simp only [gaussian, ← phase_eq]
  exact hh

theorem time_gaussian (R : Spatial m) (h : ∀ i j, Two (R i j)) {t : ℝ} (ht : 0 < t)
    (x : X m) :
    Jet t (fun s => gaussian R s x)
      (((-1/4 : ℝ) • quadratic ((1/4 : ℝ) • R^2 - (A R t)^2) x) * gaussian R t x) := by
  apply gaussian_jet R h (u := id) (y := fun _ => x)
  · unfold body
    exact differentiableAt_const _ |>.div (differentiableAt_const _ |>.mul differentiableAt_id)
      (by change 4 * t ≠ 0; positivity)
  unfold phase quadratic
  exact (Jet.sum Finset.univ fun i _ => Jet.sum Finset.univ fun j _ =>
    ((A_jet R h ht).map (Matrix.entryLinearMap ℝ (S m) i j)).scal (x i*x j)).scal _

def line (x : X m) (i : Fin (2*m)) (s : ℝ) : X m := x + s • Pi.single i (1 : ℝ)
@[simp] theorem line_zero (x : X m) (i : Fin (2*m)) : line x i 0 = x := by simp [line]

def row (B : Spatial m) (x : X m) (i : Fin (2*m)) : S m :=
  ∑ j, x j • B i j

theorem line_jet (x : X m) (i j : Fin (2*m)) :
    HasDerivAt (fun s => line x i s j) (if j = i then 1 else 0) 0 := by
  simpa [line, Pi.single_apply] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i (1 : ℝ) : X m) j)).const_add (x j))

theorem row_jet (B : Spatial m) (x : X m) (i k : Fin (2*m)) :
    Jet 0 (fun s => row B (line x i s) k) (B k i) := by
  simpa [ite_smul, row] using Jet.sum Finset.univ fun j _ => Jet.term (B k j) (line_jet x i j)

theorem quadratic_jet (B : Spatial m) (hs : B.IsSymm) (x : X m) (i : Fin (2*m)) :
    Jet 0 (fun s => quadratic B (line x i s))
      ((2 : ℝ) • row B x i) := by
  have he (y : X m) : quadratic B y = ∑ j, y j • row B y j := by
    simp only [quadratic, row, Finset.smul_sum, smul_smul]
  simp_rw [he]
  have hh := Jet.sum Finset.univ fun j _ => (row_jet B x i j).scale (line_jet x i j)
  have hji (j : Fin (2*m)) : B j i = B i j := congrArg (fun M => M i j) hs
  simp only [line_zero, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hji] at hh
  rw [two_smul]
  exact hh

def slope (R : Spatial m) (t : ℝ) (i : Fin (2*m)) (x : X m) :=
  (-1/2 : ℝ) • row (A R t) x i

theorem space_kernel (R : Spatial m) (F : Mat m r) (hs : Rᵀ = -R)
    (h : ∀ i j, Two (R i j)) (t : ℝ) (x : X m) (i : Fin (2*m)) :
    Jet 0 (fun s => kernel R F t (line x i s)) (slope R t i x • kernel R F t x) := by
  have hp : Jet 0 (fun s => phase R t (line x i s)) (slope R t i x) := by
    have hj := (quadratic_jet _ (A_symm R hs t) x i).scal (-1/4)
    rw [smul_smul, show (-1/4 : ℝ)*2 = -1/2 by norm_num] at hj
    exact hj
  have he : DifferentiableAt ℝ (fun s => body t (line x i s)) 0 := by
    unfold body
    apply DifferentiableAt.div_const
    apply DifferentiableAt.neg
    exact DifferentiableAt.fun_sum fun j _ => (line_jet x i j).differentiableAt.pow _
  have hg := gaussian_jet R h (u := fun _ => t) (y := line x i) he hp
  have hk := ((Jet.const 0 (q R t)).mul hg).act (Jet.const 0 (twist F t))
  simp only [zero_mul, zero_add, smul_zero, add_zero, line_zero] at hk
  rw [mul_left_comm (q R t), mul_smul] at hk
  exact hk

theorem connection_eq (R : Spatial m) (i : Fin (2*m)) (x : X m) :
    connection R i x = (1/4 : ℝ) • row R x i := by
  simp only [connection, row, Finset.smul_sum, smul_smul, one_mul, div_eq_mul_inv,
    mul_comm (4 : ℝ)⁻¹]

def bfield (R : Spatial m) (t : ℝ) (i : Fin (2*m)) (x : X m) :=
  slope R t i x - connection R i x

theorem bfield_jet (R : Spatial m) (hs : Rᵀ = -R) (t : ℝ) (x : X m) (i : Fin (2*m)) :
    Jet 0 (fun s => bfield R t i (line x i s)) ((-1/2 : ℝ) • A R t i i) := by
  have hd : R i i = 0 := by
    have he : R i i = -R i i := congrArg (fun M => M i i) hs
    have hz : (2 : ℝ) • R i i = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  simp only [bfield, slope, connection_eq]
  have hb := ((row_jet (A R t) x i i).scal (-1/2)).sub ((row_jet R x i i).scal (1/4))
  rw [hd, smul_zero, sub_zero] at hb
  exact hb

theorem rows_product (B C : Spatial m) (x : X m) :
    (∑ i, row B x i * row C x i) = quadratic (Bᵀ * C) x := by
  simp only [row, quadratic, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
    Finset.smul_sum, smul_mul_assoc]
  simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem b_sq {B : Type} [CommRing B] [Algebra ℝ B] (x y : B) :
    ((-1/2 : ℝ) • x - (1/4 : ℝ) • y)^2 =
      (1/4 : ℝ) • (x*x) + (1/4 : ℝ) • (y*x) + (1/16 : ℝ) • (y*y) := by
  simp only [sub_sq, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [two_mul, add_mul, smul_add, ← add_smul, sub_eq_add_neg, ← neg_smul, mul_comm x y]
  norm_num [sq]

theorem sum_b (R : Spatial m) (hs : Rᵀ = -R) (t : ℝ) (x : X m) :
    (∑ i, bfield R t i x ^ 2) =
      (-1/4 : ℝ) • quadratic ((1/4 : ℝ) • R^2 - (A R t)^2) x := by
  have ha : (A R t)ᵀ = A R t := A_symm R hs t
  have hb (i : Fin (2*m)) : bfield R t i x ^ 2 =
      (1/4 : ℝ) • (row (A R t) x i * row (A R t) x i) +
      (1/4 : ℝ) • (row R x i * row (A R t) x i) + (1/16 : ℝ) • (row R x i * row R x i) := by
    rw [bfield, slope, connection_eq]; exact b_sq _ _
  simp only [hb, Finset.sum_add_distrib,
    ← Finset.smul_sum, rows_product, drift_zero R hs, smul_zero, add_zero, ha]
  have hr : Rᵀ * R = -(R^2) := by rw [hs, sq]; exact neg_mul _ _
  rw [hr, ← sq]
  have hn (B : Spatial m) : quadratic (-B) x = -quadratic B x := by
    simp only [quadratic, Matrix.neg_apply, smul_neg, Finset.sum_neg_distrib]
  have he (B C : Spatial m) : quadratic ((1/4 : ℝ) • B - C) x =
      (1/4 : ℝ) • quadratic B x - quadratic C x := by
    simp only [quadratic, Matrix.sub_apply, Matrix.smul_apply, smul_sub,
      Finset.sum_sub_distrib, Finset.smul_sum, smul_comm (1/4 : ℝ)]
  rw [hn, he, smul_sub, smul_smul, sub_eq_add_neg, add_comm, smul_neg,
    ← neg_smul, ← neg_smul]
  norm_num

def vfield (R : Spatial m) (t : ℝ) (i : Fin (2*m)) (x : X m) :=
  (-1/2 : ℝ) • A R t i i + bfield R t i x ^ 2

theorem covariant (R : Spatial m) (F : Mat m r) (hs : Rᵀ = -R)
    (h : ∀ i j, Two (R i j)) (t : ℝ) (i : Fin (2*m)) :
    Cov R i (kernel R F t) (fun x => bfield R t i x • kernel R F t x) ∧
    Cov R i (fun x => bfield R t i x • kernel R F t x)
      (fun x => vfield R t i x • kernel R F t x) := by
  constructor
  · intro x
    rw [← add_smul, bfield, sub_add_cancel]
    exact (space_kernel R F hs h t x i).weak
  · intro x
    have hh := (bfield_jet R hs t x i).act (space_kernel R F hs h t x i)
    rw [line_zero, ← mul_smul, ← add_smul] at hh
    rw [← mul_smul, ← add_smul, vfield, add_assoc, sq, mul_comm (connection R i x),
      ← mul_add, show bfield R t i x + connection R i x = slope R t i x from sub_add_cancel _ _]
    exact hh.weak

theorem twist_jet (F : Mat m r) (h : ∀ i j, Two (F i j)) (t : ℝ) :
    Jet t (twist F) ((-F) * twist F t) := by
  have hr : Reg t (twist F) := by
    unfold twist series
    apply Reg.sum
    intro i
    have he : Reg t (fun s : ℝ => (-s) • F) := ⟨_, Jet.term F (hasDerivAt_id' t).neg⟩
    exact ⟨_, (he.pow i).choose_spec.scal _⟩
  obtain ⟨a,ha⟩ := hr
  rwa [← ha.weak.unique (twist_D F h t)]

theorem heat (R : Spatial m) (F : Mat m r) (hs : Rᵀ = -R)
    (h : ∀ i j, Two (R i j)) (hf : ∀ i j, Two (F i j)) : Heat R F := by
  intro t ht
  refine ⟨fun i x => bfield R t i x • kernel R F t x,
    fun i x => vfield R t i x • kernel R F t x, covariant R F hs h t, ?_⟩
  intro x
  have hj := (((q_jet R h ht).mul (time_gaussian R h ht x)).act (twist_jet F hf t)).weak
  rw [← Finset.sum_smul]
  simp only [vfield, Finset.sum_add_distrib, sum_b R hs, ← Finset.smul_sum]
  change D _ _ ((((-1/2 : ℝ) • (A R t).trace +
    (-1/4 : ℝ) • quadratic ((1/4 : ℝ) • R^2 - A R t^2) x)) • kernel R F t x -
    F * kernel R F t x)
  unfold kernel
  rw [← mul_smul, add_mul, smul_mul_assoc, ← mul_assoc (A R t).trace, ← smul_mul_assoc, mul_left_comm _ (q R t),
    mul_smul_comm, sub_eq_add_neg, ← smul_neg]
  rw [show -F * twist F t = -(F * twist F t) from neg_mul _ _] at hj
  exact hj
open MeasureTheory Filter Topology
def weight (y : X m) := pref m 1 * Real.exp (body 1 y)

theorem weight_mass (m : ℕ) : ∫ y : X m, weight y = 1 := by
  have he (y : X m) : Real.exp (body 1 y) =
      ∏ i, Real.exp (-(1/4 : ℝ) * (y i)^2) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, body]
    congr 1
    ring
  unfold weight
  simp_rw [he]
  rw [integral_const_mul, volume_pi,
    integral_fintype_prod_eq_prod (fun _ x => Real.exp (-(1/4 : ℝ) * x^2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_mul, Real.sq_sqrt (by positivity), pref, mul_one, show Real.pi / (1 / 4) = 4 * Real.pi by ring,
    inv_mul_cancel₀ (by positivity)]

theorem weight_pos (y : X m) : 0 < weight y := by
  unfold weight pref
  positivity

theorem weight_cont (m : ℕ) : Continuous (weight (m := m)) := by
  unfold weight body
  fun_prop

theorem weight_limit (g : ℝ × X m → ℝ) (hg : Continuous g) (φ : X m → ℝ)
    (hp : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∫ y, weight y * (φ (Real.sqrt t • y) * g (t, Real.sqrt t • y)))
      (𝓝[>] 0) (𝓝 (φ 0 * g (0,0))) := by
  let f : ℝ × X m → ℝ := fun p => φ p.2 * g p
  have hf : Continuous f := (hp.comp continuous_snd).mul hg
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod hc).exists_bound_of_continuousOn
    hf.continuousOn
  have hw : Integrable (weight (m := m)) := by
    by_contra hn
    exact one_ne_zero ((weight_mass m).symm.trans (integral_undef hn))
  have hi : (∫ y : X m, weight y * f (0,0)) = φ 0 * g (0,0) := by
    rw [integral_mul_const, weight_mass, one_mul]
  rw [← hi]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => weight y * |C|)
  · apply Eventually.of_forall
    intro t
    have hct : Continuous (fun y : X m => weight y * f (t, Real.sqrt t • y)) :=
      (weight_cont m).mul (hf.comp (show Continuous (fun y : X m => (t, Real.sqrt t • y)) by fun_prop))
    exact hct.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    apply ae_of_all
    intro y
    rw [norm_mul, Real.norm_of_nonneg (weight_pos y).le]
    apply mul_le_mul_of_nonneg_left _ (weight_pos y).le
    by_cases hy : Real.sqrt t • y ∈ tsupport φ
    · exact (hC (t, Real.sqrt t • y) ⟨⟨le_of_lt ht,le_of_lt ht'⟩,hy⟩).trans (le_abs_self C)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · exact hw.mul_const _
  · apply ae_of_all
    intro y
    have hl : Continuous (fun t : ℝ => weight y * f (t, Real.sqrt t • y)) := by fun_prop
    simpa [f] using (hl.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto

section
variable {Y B C : Type} [TopologicalSpace Y] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] {f g : Y → B}

inductive FinCont : (Y → B) → Prop
  | term (x : B) {r : Y → ℝ} (hr : Continuous r) : FinCont (fun s => r s • x)
  | add {f g : Y → B} (hf : FinCont f) (hg : FinCont g) : FinCont (fun s => f s + g s)

theorem FinCont.const (x : B) : FinCont (fun _ : Y => x) := by
  simpa only [one_smul] using FinCont.term x (continuous_const (X := Y) (y := (1 : ℝ)))

theorem FinCont.weak (h : FinCont f) (l : B →ₗ[ℝ] ℝ) : Continuous (fun s => l (f s)) := by
  induction h with
  | term x h => simp only [map_smul, smul_eq_mul]; exact h.mul continuous_const
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

theorem FinCont.map (h : FinCont f) (l : B →ₗ[ℝ] C) : FinCont (fun s => l (f s)) := by
  induction h with
  | term x h => simp only [map_smul]; exact .term _ h
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

theorem FinCont.scale (hf : FinCont f) {r : Y → ℝ} (hr : Continuous r) :
    FinCont (fun s => r s • f s) := by
  induction hf with
  | term x h => simp only [smul_smul]; exact .term _ (hr.mul h)
  | add _ _ ih ig => simp only [smul_add]; exact ih.add ig

theorem FinCont.sub (hf : FinCont f) (hg : FinCont g) : FinCont (fun s => f s - g s) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    hf.add (hg.scale (continuous_const (y := (-1 : ℝ))))

theorem FinCont.sum {ι : Type} (s : Finset ι) {f : ι → Y → B}
    (h : ∀ i, FinCont (f i)) : FinCont (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem FinCont.act {A : Type} [Ring A] [Algebra ℝ A] [Module A B] [IsScalarTower ℝ A B]
    [SMulCommClass ℝ A B] {u : Y → A} (hu : FinCont u) (hf : FinCont f) :
    FinCont (fun s => u s • f s) := by
  induction hu with
  | term x h =>
    simp only [smul_assoc]
    exact (hf.map (x • LinearMap.id : B →ₗ[ℝ] B)).scale h
  | add _ _ ih ig => simp only [add_smul]; exact ih.add ig
end

section
variable {Y B : Type} [TopologicalSpace Y] [Ring B] [Algebra ℝ B] {f g : Y → B}

theorem FinCont.mul (hf : FinCont f) (hg : FinCont g) : FinCont (fun s => f s * g s) :=
  hf.act hg

theorem FinCont.pow (h : FinCont f) (n : ℕ) : FinCont (fun s => f s ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem FinCont.series (h : FinCont f) (n : ℕ) :
    FinCont (fun s => Mehler.series n (f s)) :=
  FinCont.sum _ fun j => (h.pow j).scale continuous_const
end

section
variable {Y B : Type} [TopologicalSpace Y] [CommRing B] [Algebra ℝ B]

theorem FinCont.prod {ι : Type} (s : Finset ι) {f : ι → Y → B}
    (h : ∀ i, FinCont (f i)) : FinCont (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem FinCont.det {M : Y → Matrix (Fin r) (Fin r) B} (h : FinCont M) :
    FinCont (fun s => (M s).det) := by
  simp_rw [det_apply']
  exact FinCont.sum _ fun σ => (FinCont.const _).mul
    (FinCont.prod _ fun i => h.map (Matrix.entryLinearMap ℝ B (σ i) i))
end

section
variable {Y : Type} [TopologicalSpace Y] {u : Y → ℝ}

theorem ratio_cont (R : Spatial m) (hu : Continuous u) : FinCont (fun s => ratio R (u s)) := by
  have hs : FinCont (fun s => sinhc R (u s)) := by
    unfold sinhc
    apply FinCont.sum
    intro j
    exact ((FinCont.term R (hu.div_const 2)).pow (2*j)).scale continuous_const
  unfold ratio
  exact FinCont.sum _ fun j => ((FinCont.const 1).sub hs).pow j

theorem root_cont (R : Spatial m) (hu : Continuous u) : FinCont (fun s => root R (u s)) := by
  have hy (n : ℕ) : FinCont (fun s =>
      (fun y : S m => (1/2 : ℝ) • ((ratio R (u s)).det - 1 - y^2))^[n] 0) := by
    induction n with
    | zero => exact .const _
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ((((ratio_cont R hu).det.sub (.const 1)).sub (ih.pow 2))).scale continuous_const
  exact (FinCont.const 1).add (hy m)

theorem scaled_tail (R : Spatial m) (hu : Continuous u) (c : ℕ → ℝ) :
    FinCont (fun s => (u s)⁻¹ • ∑ j ∈ Finset.range m,
      c j • ((u s / 2) • R)^(2*(j+1))) := by
  simp only [Finset.smul_sum]
  apply FinCont.sum
  intro j
  have he (t : ℝ) : t⁻¹ • (c j • ((t / 2) • R)^(2*(j+1))) =
      (c j * t^(2*j+1)) • ((1/2 : ℝ) • R)^(2*(j+1)) := by
    by_cases ht : t = 0
    · simp [ht]
    rw [show t/2 = t * (1/2 : ℝ) by ring, ← smul_smul, smul_pow,
      smul_smul, smul_smul]
    congr 1
    rw [show 2*(j+1) = 2*j+1+1 by omega, pow_succ _ (2*j+1)]
    field_simp
  simp_rw [he]
  exact FinCont.term _ (continuous_const.mul (hu.pow _))

theorem regular_A (R : Spatial m) (h : ∀ i j, Two (R i j)) (hu : Continuous u) :
    FinCont (fun s => A R (u s) - (u s)⁻¹ • (1 : Spatial m)) := by
  have hc : FinCont (fun s => (u s)⁻¹ • (ch R (u s) - 1)) := by
    unfold ch
    simp only [Finset.sum_range_succ', Nat.mul_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, one_smul, add_sub_cancel_right]
    exact scaled_tail R hu fun j => (((2*(j+1)).factorial : ℝ)⁻¹)
  have hs : FinCont (fun s => (u s)⁻¹ • (sinhc R (u s) - 1)) := by
    unfold sinhc
    simp only [Finset.sum_range_succ', Nat.mul_zero, zero_add, Nat.factorial_one, Nat.cast_one,
      inv_one, pow_zero, one_smul, add_sub_cancel_right]
    exact scaled_tail R hu fun j => (((2*(j+1)+1).factorial : ℝ)⁻¹)
  have hh := (hc.sub hs).mul (ratio_cont R hu)
  have he (t : ℝ) : (ch R t - sinhc R t) * ratio R t = ch R t * ratio R t - 1 :=
    (sub_mul _ _ _).trans (congrArg (fun z => ch R t * ratio R t - z) (ratio_inverse R h t))
  simp only [← smul_sub, sub_sub_sub_cancel_right, smul_mul_assoc, he] at hh
  simp only [A, ← smul_sub]
  exact hh
end

def correction (R : Spatial m) (F : Mat m r) (p : ℝ × X m) :=
  (root R p.1 * series m ((-1/4 : ℝ) • quadratic
    (A R p.1 - p.1⁻¹ • (1 : Spatial m)) p.2)) • twist F p.1

theorem correction_cont (R : Spatial m) (F : Mat m r) (h : ∀ i j, Two (R i j)) :
    FinCont (correction R F) := by
  have ha := regular_A R h (continuous_fst (Y := X m))
  have hb : FinCont (fun p : ℝ × X m =>
      quadratic (A R p.1 - p.1⁻¹ • (1 : Spatial m)) p.2) := by
    unfold quadratic
    apply FinCont.sum
    intro i
    apply FinCont.sum
    intro j
    exact (ha.map (Matrix.entryLinearMap ℝ (S m) i j)).scale
      (show Continuous (fun p : ℝ × X m => p.2 i * p.2 j) by fun_prop)
  exact ((root_cont R continuous_fst).mul ((hb.scale
    (continuous_const (y := (-1/4 : ℝ)))).series m)).act
    ((FinCont.term F continuous_fst.neg).series m)

theorem correction_zero (R : Spatial m) (F : Mat m r) :
    correction R F (0,0) = 1 := by
  have hs : sinhc R 0 = 1 := by
    unfold sinhc
    rw [Finset.sum_range_succ']
    simp
  have hr : ratio R 0 = 1 := by
    unfold ratio
    rw [Finset.sum_range_succ']
    simp [hs]
  have he : root R 0 = 1 := by
    unfold root
    have hz : (fun y : S m => (1/2 : ℝ) • ((ratio R 0).det - 1 - y^2)) 0 = 0 := by
      simp [hr]
    rw [Function.iterate_fixed hz, add_zero]
  simp [correction, he, quadratic, twist, series_zero]

theorem body_rescale {t : ℝ} (ht : 0 < t) (y : X m) :
    body t (Real.sqrt t • y) = body 1 y := by
  simp only [body, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ht.le,
    ← Finset.mul_sum]
  field_simp

theorem kernel_rescale (R : Spatial m) (F : Mat m r) {t : ℝ} (ht : 0 < t) (y : X m) :
    t^m • kernel R F t (Real.sqrt t • y) =
      weight y • correction R F (t, Real.sqrt t • y) := by
  have hp : t^m * pref m t = pref m 1 := by
    unfold pref
    rw [mul_one, mul_pow]
    field_simp
  have hg : gaussian R t (Real.sqrt t • y) = Real.exp (body 1 y) •
      series m ((-1/4 : ℝ) • quadratic (A R t - t⁻¹ • (1 : Spatial m)) (Real.sqrt t • y)) := by
    rw [← body_rescale ht]; rfl
  unfold kernel q weight correction
  rw [hg, ← smul_assoc, smul_mul_assoc, smul_smul, hp, mul_smul_comm,
    smul_smul, smul_assoc]

theorem integral_rescale (R : Spatial m) (F : Mat m r) (l : Mat m r →ₗ[ℝ] ℝ) (φ : X m → ℝ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, φ x * l (kernel R F t x)) =
      ∫ y, weight y * (φ (Real.sqrt t • y) * l (correction R F (t, Real.sqrt t • y))) := by
  have hh := Measure.integral_comp_smul_of_nonneg (volume : Measure (X m))
    (fun x => φ x * l (kernel R F t x)) (Real.sqrt t) (hR := Real.sqrt_nonneg t)
  rw [Module.finrank_pi, Fintype.card_fin, pow_mul, Real.sq_sqrt ht.le] at hh
  rw [← smul_inv_smul₀ (pow_ne_zero m ht.ne') (∫ x, φ x * l (kernel R F t x)), ← hh,
    ← integral_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have he := congrArg l (kernel_rescale R F ht y)
  simp only [map_smul, smul_eq_mul] at he
  dsimp only
  rw [smul_eq_mul, mul_left_comm, he, mul_left_comm]

theorem pole (R : Spatial m) (F : Mat m r) (h : ∀ i j, Two (R i j)) : Pole R F := by
  intro l φ hp hc
  have hh := weight_limit _ ((correction_cont R F h).weak l) φ hp hc
  rw [correction_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_rescale R F l φ ht).symm

end IndexGeometry.GEO12.Mehler

namespace IndexGeometry.GEO12.Support
open Mehler
theorem mehler : Specs.IndexGeometry.GEO12.Mehler.mehlerType := by
  intro m r R F hs h hf
  exact ⟨formula R hs h, evolution R h, heat R F hs h hf, pole R F h, diagonal R F⟩
end IndexGeometry.GEO12.Support
