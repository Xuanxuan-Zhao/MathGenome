import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureSpinPolynomial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSpinForms
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.SignatureSpinPolynomial
open Characteristic Roots LocalSpinForms Matrix Polynomial
open scoped Matrix
variable {n : ℕ}
set_option maxHeartbeats 1000000
open private detAh from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Roots
open private lSimilar series from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSpinForms

private def rotated (U : Mat n) (i : Fin n) : Spin.Mat n :=
  ∑ a, U a i • Spin.generator n a

private def CAR (g : Fin n → Spin.Mat n) : Prop :=
  ∀ i j, g i * g j + g j * g i =
    if i = j then (-2 : ℂ) • (1 : Spin.Mat n) else 0

private lemma rotatedCAR (U : Mat n) (hu : Uᵀ * U = 1) : CAR (rotated U) := by
  intro i j
  have e : ∑ a, U a i * U a j = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A => A i j) hu
  unfold rotated
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  trans ∑ a, (U a i * U a j) • ((-2 : ℂ) • (1 : Spin.Mat n))
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (U _ j) (U a i),
      ← smul_add,SpinAction.generatorCAR]
    simp [smul_ite, smul_smul]
  · rw [← Finset.sum_smul,e]
    split <;> simp

private def tr (g : Fin n → Spin.Mat n) (l : List (Fin n)) :=
  Matrix.trace (l.map g).prod

private lemma swapTrace {g : Fin n → Spin.Mat n} (h : CAR g)
    (p t : List (Fin n)) (i j : Fin n) :
    tr g (p ++ i :: j :: t) + tr g (p ++ j :: i :: t) =
      (if i = j then (-2 : ℂ) else 0) * tr g (p ++ t) := by
  simp only [tr,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
    ← Matrix.trace_add, ← mul_add, ← Matrix.mul_assoc (g _), ← add_mul,h i j]
  split <;> simp [Matrix.trace_smul]

private lemma sameTrace {g f : Fin n → Spin.Mat n} (hg : CAR g) (hf : CAR f)
    (l : List (Fin n)) (hl : l.length % 2 = 0) : tr g l = tr f l := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    cases l with
    | nil => rfl
    | cons i l =>
      simp only [List.length_cons] at hl
      let D := fun t => tr g t - tr f t
      have move (t p : List (Fin n)) (e : p.length + t.length = l.length) :
          D (p ++ i :: t) = (-1 : ℂ)^t.length * D ((p ++ t) ++ [i]) := by
        induction t generalizing p with
        | nil => simp
        | cons j t ht =>
          simp only [List.length_cons] at e
          have a := ih (p ++ t) (by change (p ++ t).length < (i :: l).length
                                    simp only [List.length_append,List.length_cons]; omega)
            (by rw [List.length_append]; omega)
          have b := swapTrace hg p t i j
          rw [a, ← swapTrace hf] at b
          have c := ht (p ++ [j]) (by simp; omega)
          simp only [List.append_assoc,List.cons_append,List.nil_append] at c ⊢
          rw [List.length_cons,pow_succ,mul_neg_one,neg_mul,← c]
          unfold D
          linear_combination b
      have z := move l [] (by simp)
      have odd : Odd l.length := Nat.odd_iff.mpr (by omega)
      have cyc (u : Fin n → Spin.Mat n) : tr u (l ++ [i]) = tr u (i :: l) := by
        simp [tr, Matrix.trace_mul_comm (l.map u).prod]
      simp only [List.nil_append,odd.neg_one_pow,D,cyc,neg_one_mul] at z
      linear_combination z / 2

private def action (A : Mat n) (g : Fin n → Spin.Mat n) :=
  (1/4 : ℂ) • ∑ i, ∑ j, A j i • (g i * g j)

private lemma rotateAction (U A : Mat n) :
    lift (U * A * Uᵀ) = action A (rotated U) := by
  unfold lift action rotated
  congr 1
  simp only [Matrix.mul_apply,transpose_apply,Finset.sum_mul,Finset.sum_smul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
  have rearrange (F : Fin n → Fin n → Fin n → Fin n → Spin.Mat n) :
      (∑ a, ∑ b, ∑ i, ∑ j, F a b i j) = ∑ i, ∑ j, ∑ b, ∑ a, F a b i j := by
    have step (G : Fin n → Fin n → Fin n → Spin.Mat n) :
        (∑ a, ∑ i, ∑ j, G a i j) = ∑ i, ∑ j, ∑ a, G a i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc
      _ = ∑ b, ∑ a, ∑ i, ∑ j, F a b i j := Finset.sum_comm
      _ = ∑ b, ∑ i, ∑ j, ∑ a, F a b i j := Finset.sum_congr rfl fun b _ => step (fun a i j => F a b i j)
      _ = _ := step (fun b i j => ∑ a, F a b i j)
  rw [rearrange]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ring

private lemma tracePowers {g f : Fin n → Spin.Mat n} (hg : CAR g) (hf : CAR f)
    (A : Mat n) (k : ℕ) (l : List (Fin n)) (hl : l.length % 2 = 0) :
    Matrix.trace ((action A g)^k * (l.map g).prod) =
    Matrix.trace ((action A f)^k * (l.map f).prod) := by
  induction k generalizing l with
  | zero => simpa only [tr,pow_zero,one_mul] using sameTrace hg hf l hl
  | succ k ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,Matrix.mul_assoc ((action A f)^k)]
    conv_lhs => arg 1; rhs; lhs; unfold action
    conv_rhs => arg 1; rhs; lhs; unfold action
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      Matrix.trace_smul,Matrix.trace_sum,Matrix.mul_assoc]
    refine congrArg (fun x : ℂ => (1/4 : ℂ) • x) ?_
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show Matrix.trace (action A g ^ k * (g i * (g j * (l.map g).prod))) =
        Matrix.trace (action A f ^ k * (f i * (f j * (l.map f).prod))) from
        ih (i :: j :: l) (by simp; omega)]

private def D (A : Mat n) := normFactor • (-(lift A)ᵀ)

private def char (k : ℕ) (A : Mat n) :=
  ∑ j ∈ Finset.range (k+1), C ((Nat.factorial j : ℂ)⁻¹) *
    (C (Matrix.trace ((D A)^j)) * X^j)

private lemma charInvariant (k : ℕ) (U A : Mat n) (hu : Uᵀ * U = 1) :
    char k (U * A * Uᵀ) = char k A := by
  apply Finset.sum_congr rfl
  intro j _
  have h : Matrix.trace (lift (U * A * Uᵀ) ^ j) = Matrix.trace (lift A ^ j) := by
    rw [rotateAction]
    simpa only [List.map_nil,List.prod_nil,mul_one] using!
      tracePowers (rotatedCAR U hu) (f := Spin.generator n) SpinAction.generatorCAR A j [] rfl
  simp only [D,smul_neg,← neg_smul,smul_pow,← Matrix.transpose_pow,Matrix.trace_smul, Matrix.trace_transpose,h]

private lemma charActual (k : ℕ) (x : Spin.Rotation n) :
    (∑ i, (∑ j ∈ Finset.range (k+1),
      C ((Nat.factorial j : ℂ)⁻¹) • (formalMatrix (SignatureRadial.dual x))^j) i i) =
      char k (x.map Complex.ofReal) := by
  let e := Fintype.equivFin (Spin.Word n)
  let T := Matrix.reindexRingEquiv ℂ e
  let A := D (x.map Complex.ofReal)
  have h : formalMatrix (SignatureRadial.dual x) = (X : Polynomial ℂ) • C.mapMatrix (T A) := by
    apply Matrix.ext
    intro i j
    change C (normFactor * SignatureRadial.dual x i j) * X =
      X * C (normFactor * SignatureRadial.dual x i j)
    rw [mul_comm]
  simp only [Matrix.sum_apply,h,smul_pow,← map_pow,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_comm (X^j)]
  congr 2
  change (∑ i, C ((A^j) (e.symm i) (e.symm i))) = C (∑ i, (A^j) i i)
  rw [map_sum]
  exact e.symm.sum_comp (fun i => C ((A^j) i i))

private lemma charPlane (he : Even n) (a : Fin (n/2) → ℝ) (k : ℕ) :
    char k (rotation n a) = ∑ J : Spin.Word n, expSeries k (z (D (rotation n a) J J)) := by
  unfold char expSeries D
  rw [normalizedWeights a (weightsProof n he).1,Finset.sum_comm (s := (Finset.univ : Finset (Spin.Word n)))]
  simp only [Matrix.diagonal_pow,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,
    Pi.pow_apply,map_sum,z,mul_pow,map_pow,Finset.sum_mul,Finset.mul_sum]

private def genus (k : ℕ) (A : Mat n) :=
  sqrtUnit k (reciprocal k (sinhRatio k (C ((2:ℂ)⁻¹) • formalMatrix A))).det

private lemma genusSimilar (k : ℕ) {A B U : Mat n}
    (hu : IsUnit U.det) (h : U*A = B*U) : genus k A = genus k B := by
  let V := C.mapMatrix U
  let F := fun T : Mat n => C ((2:ℂ)⁻¹) • formalMatrix T
  have e (T : Mat n) : F T = (C ((2:ℂ)⁻¹) * (C normFactor * X)) • C.mapMatrix T := by
    apply Matrix.ext
    intro i j
    change C ((2:ℂ)⁻¹) * (C (normFactor * T i j) * X) =
      C ((2:ℂ)⁻¹) * (C normFactor * X) * C (T i j)
    rw [map_mul]
    ring
  have hv : SemiconjBy V (F A) (F B) := by
    rw [e,e]
    unfold SemiconjBy V
    rw [mul_smul_comm,smul_mul_assoc,← map_mul,← map_mul,h]
  have hs : SemiconjBy V (sinhRatio k (F A)) (sinhRatio k (F B)) :=
    series _ _ _ hv _ (fun j => C ((Nat.factorial (2*j+1) : ℂ)⁻¹)) (fun j => 2*j)
  have ht : SemiconjBy V (1 - sinhRatio k (F A)) (1 - sinhRatio k (F B)) := by
    unfold SemiconjBy
    rw [mul_sub,sub_mul,mul_one,one_mul,hs.eq]
  have hr : V * reciprocal k (sinhRatio k (F A)) = reciprocal k (sinhRatio k (F B)) * V := by
    unfold reciprocal
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (ht.pow_right j).eq
  have hd := congrArg Matrix.det hr
  rw [det_mul,det_mul,mul_comm _ V.det] at hd
  have u : IsUnit V.det := by
    unfold V
    rw [← RingHom.map_det]
    exact hu.map C
  exact congrArg (sqrtUnit k) (u.mul_left_cancel hd)

private lemma sqrtMul (k : ℕ) (p t : Polynomial ℂ) (hp : constantCoeff p = 1) :
    (sqrtUnit k (p^2) * t).coeff k = (p*t).coeff k := by
  have err (j : ℕ) : X^(j+1) ∣ sqrtUnit j (p^2) - p := by
    induction j with
    | zero =>
      rw [pow_one,X_dvd_iff,← constantCoeff_apply]
      simp [sqrtUnit,-constantCoeff_apply,hp]
    | succ j ih =>
      let s := sqrtUnit j (p^2)
      have hs : constantCoeff s = 1 := by
        have a := X_pow_dvd_iff.mp ih 0 (by omega)
        rw [← constantCoeff_apply,map_sub,hp,sub_eq_zero] at a
        exact a
      have hd : X ∣ C ((2:ℂ)⁻¹) * (2 - s - p) := by
        rw [X_dvd_iff,← constantCoeff_apply,map_mul,map_sub,map_sub,hs,hp,map_ofNat]
        ring
      have eq : sqrtUnit (j+1) (p^2) - p = (s-p) * (C ((2:ℂ)⁻¹) * (2-s-p)) := by
        have two : 2 * C ((2:ℂ)⁻¹) = (1 : Polynomial ℂ) := by
          rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
        unfold s sqrtUnit
        rw [Function.iterate_succ_apply']
        linear_combination (p-1) * two
      rw [eq,pow_succ X (j+1)]
      exact mul_dvd_mul ih hd
  have h := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (err k) t) k (by omega)
  rwa [sub_mul,coeff_sub,sub_eq_zero] at h

private lemma planeValue (he : Even n) (a : Fin (n/2) → ℝ) :
    (genus (n/2) (rotation n a) * char (n/2) (rotation n a)).coeff (n/2) =
    lPoly (n/2) (rotation n a) := by
  rw [← productSignature a,characterOfDual he a false,charPlane he]
  unfold genus
  rw [detAh,sqrtMul]
  · simp [D]
  · simp only [ah,invSeries,sh,z,map_prod,map_sum,map_pow,map_mul,map_sub,map_one]
    simp [zero_pow_eq,mul_ite]

private lemma skewValue (he : Even n) (A : Mat n) (h : realSkew A) :
    (genus (n/2) A * char (n/2) A).coeff (n/2) = lPoly (n/2) A := by
  obtain ⟨U,a,hu,rfl⟩ := orientedNormalForm A h
  have unit : IsUnit U.det := hu.2.1.symm ▸ isUnit_one
  have eq : U * rotation n a = (U * rotation n a * Uᵀ) * U := by
    rw [Matrix.mul_assoc _ Uᵀ,hu.1,mul_one]
  rw [← genusSimilar _ unit eq,charInvariant _ U _ hu.1,← lSimilar _ unit eq]
  exact planeValue he a

theorem coefficient : spinPolynomial := by
  intro m x hx
  have h : realSkew (x.map Complex.ofReal) := by
    constructor
    · apply Matrix.ext
      intro i j
      have e : x j i = -x i j := congrArg (fun M => M i j) hx
      simp [e]
    · intro i j
      simp
  unfold indexSeries
  dsimp only
  rw [charActual]
  have e := skewValue (even_two_mul m) _ h
  rw [Nat.mul_div_cancel_left m (by decide : 0 < 2)] at e
  exact e

end IndexGeometry.GEO12.SignatureSpinPolynomial
