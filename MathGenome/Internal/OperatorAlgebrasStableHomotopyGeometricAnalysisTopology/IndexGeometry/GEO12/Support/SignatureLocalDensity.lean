import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureLocalDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureSpinPolynomial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureFrameEvaluation
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.SignatureLocalDensity
open Geometry Forms Characteristic SignatureRadial SupertraceDensity Getzler
open SignatureFrameEvaluation (frameCurvature left right alt)
open SignatureSpinPolynomial (indexSeries)
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Elementwise Matrix
set_option maxHeartbeats 800000
variable {M : Manifold} {k n m : ℕ} {g : RiemannianMetric M} {o : Orientation M} {p : M}

def exteriorIndex (A : Fin (2*m) → Fin (2*m) → Spin.Rotation (2*m)) : ℂ :=
  let R : FM (2*m) (2*m) := Matrix.of fun a b =>
    twoForm fun i j => (A i j a b : ℂ)
  let W : FM (2*m) (rank (2*m)) := Matrix.of fun a b =>
    twoForm fun i j => dual (A i j) a b
  let ch := ∑ j ∈ Finset.range (m+1),
    ((Nat.factorial j : ℂ)⁻¹) • (normFactor • W)^j
  top (2*m) (ahat R * ∑ i, ch i i)

lemma twistDerivative (R : SignatureRadial.Model g o k p)
    (D : Spin.Rotation (2*(2*k)) →L[ℝ] Coef (rank (2*(2*k))))
    (hD : ∀ A, D A = dual A) (i j : Fin (2*(2*k))) :
    pd i (R.Q.W j) 0 = D (pd i (R.Q.LC j) 0) := by
  have e : R.Q.W j =ᶠ[𝓝 0] D ∘ R.Q.LC j :=
    R.twist.mono fun x hx => (hx j).trans (hD _).symm
  have d := (R.Q.smooth.2.2 j).1.differentiableAt (by simp)
  unfold pd
  rw [((D.hasFDerivAt.comp 0 d.hasFDerivAt).congr_of_eventuallyEq e).fderiv]
  rfl

lemma radialReduction (R : SignatureRadial.Model g o k p)
    (D : Spin.Rotation (2*(2*k)) →L[ℝ] Coef (rank (2*(2*k))))
    (hD : ∀ A, D A = dual A) :
    SupertraceDensity.density R.Q (fun _ => true) =
      exteriorIndex (frameCurvature g p (R.b p) R.dim) := by
  let A := frameCurvature g p (R.b p) R.dim
  have ha (i j : Fin (2*(2*k))) :
      pd i (R.Q.LC j) 0 - pd j (R.Q.LC i) 0 = A i j :=
    Matrix.ext (R.curvature i j)
  have hw (i j : Fin (2*(2*k))) (a b : Fin (rank (2*(2*k)))) :
      pd i (R.Q.W j) 0 a b - pd j (R.Q.W i) 0 a b = dual (A i j) a b := by
    change (pd i (R.Q.W j) 0 - pd j (R.Q.W i) 0) a b = _
    rw [twistDerivative R D hD, twistDerivative R D hD, ← map_sub, ha, hD]
  have hl : (twoForm fun i j => pd i (R.Q.L j) 0 - pd j (R.Q.L i) 0) = 0 := by
    simp [R.detLine, pd, twoForm, show (0 : X (2*(2*k)) → ℂ) = fun _ => 0 from rfl]
  have hz : (∑ j ∈ Finset.range (2*k+1),
      ((Nat.factorial j : ℂ)⁻¹) • ((normFactor/2) • (0 : Λ (2*(2*k))))^j) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
  unfold SupertraceDensity.density exteriorIndex
  dsimp only
  simp only [hl, hz, mul_one, hw, R.curvature, A, frameCurvature, Matrix.of_apply, ite_true]

def word (a : Fin k → Fin n) : Λ n := (List.ofFn fun i => wedge (a i)).prod

lemma word_eq (a : Fin k → Fin n) :
    word a = ExteriorAlgebra.ιMulti ℂ k ((Pi.basisFun ℂ (Fin n)) ∘ a) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [Function.comp_def, Pi.basisFun_apply]
  rfl

lemma top_word_other (a : Fin k → Fin n) (h : k ≠ n) :
    top n (word a) = 0 := by
  rw [word_eq, top, ExteriorAlgebra.liftAlternating_apply_ιMulti, dite_eq_right h]
  rfl

lemma top_word (a : Fin n → Fin n) :
    top n (word a) = (Pi.basisFun ℂ (Fin n)).det ((Pi.basisFun ℂ (Fin n)) ∘ a) := by
  rw [word_eq, top, ExteriorAlgebra.liftAlternating_apply_ιMulti, dite_eq_left rfl]

lemma top_sum (z : (Fin n → Fin n) → ℂ) :
    top n (∑ a, z a • word a) =
    ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • z σ := by
  rw [map_sum]
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => ⇑σ)
    (fun _ _ h => Equiv.ext (congrFun h)) _ _ ?_ ?_
  · intro a ha
    have h : ¬ Function.Injective ((Pi.basisFun ℂ (Fin n)) ∘ a) := by
      intro hi
      exact ha ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp
        (Function.Injective.of_comp hi)), rfl⟩
    rw [map_smul, top_word, AlternatingMap.map_eq_zero_of_not_injective _ _ h, smul_zero]
  · intro σ
    rw [map_smul, top_word, AlternatingMap.map_perm, Module.Basis.det_self,
      smul_eq_mul, mul_smul_comm, mul_one]

lemma pairWord (a : Fin (2*k) → Fin n) :
    word a = (List.ofFn fun i : Fin k => wedge (a (left i)) * wedge (a (right i))).prod := by
  unfold word
  rw [List.ofFn_mul', List.prod_flatten, List.map_ofFn]
  simp [Function.comp_def, List.ofFn_succ, left, right]

lemma expand {I : Type} [Fintype I] (c : Fin k → I → ℂ) (v : Fin k → I → Λ n) :
    (List.ofFn fun i => ∑ j, c i j • v i j).prod =
      ∑ a : Fin k → I, (∏ i, c i (a i)) • (List.ofFn fun i => v i (a i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => c i.succ) (fun i => v i.succ),
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => I)), Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [List.ofFn_succ, Fin.prod_univ_succ, Fin.consEquiv,
      smul_smul, mul_comm]

def pairEquiv : Fin k × Fin 2 ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

def splitPairs : (Fin (2*k) → Fin n) ≃ (Fin k → Fin n × Fin n) :=
  ((pairEquiv.symm.arrowCongr (Equiv.refl (Fin n))).trans
    (Equiv.curry _ _ _)).trans ((Equiv.refl (Fin k)).arrowCongr
      { toFun := fun f => (f 0, f 1)
        invFun := fun x => ![x.1,x.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun x => rfl })

lemma splitPairs_apply (a : Fin (2*k) → Fin n) (i : Fin k) :
    splitPairs a i = (a (left i), a (right i)) := by
  change (a (pairEquiv (i,0)), a (pairEquiv (i,1))) = _
  have h0 : pairEquiv (i,0) = left i := Fin.ext (Nat.zero_add _)
  have h1 : pairEquiv (i,1) = right i := Fin.ext (Nat.add_comm 1 _)
  rw [h0,h1]

lemma expandForms (f : Fin k → Fin n → Fin n → ℂ) :
    (List.ofFn fun i => twoForm (f i)).prod =
    ∑ a : Fin (2*k) → Fin n,
      ((∏ i, f i (a (left i)) (a (right i))) / 2^k) • word a := by
  let c := fun i (j : Fin n × Fin n) => f i j.1 j.2 / 2
  let v := fun (_ : Fin k) (j : Fin n × Fin n) => wedge j.1 * wedge j.2
  have e (i) : twoForm (f i) = ∑ j, c i j • v i j := by
    rw [Fintype.sum_prod_type]
    rfl
  simp_rw [e]
  rw [expand]
  symm
  apply Fintype.sum_equiv splitPairs
  intro a
  simp only [splitPairs_apply, pairWord, c, v, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma topForms (f : Fin k → Fin (2*k) → Fin (2*k) → ℂ) :
    top (2*k) (List.ofFn fun i => twoForm (f i)).prod =
      ∑ σ : Equiv.Perm (Fin (2*k)), Equiv.Perm.sign σ •
        ((∏ i, f i (σ (left i)) (σ (right i))) / 2^k) := by
  rw [expandForms, top_sum]

open Polynomial
abbrev Family (n : ℕ) := Spin.Rotation n → Polynomial ℂ

/-- Substitution of the entries of a matrix of two-forms for the degree-one
variables of the formal curvature calculation. -/
inductive Subst (A : Fin n → Fin n → Spin.Rotation n) : Family n → Λ n → Prop
  | const (c : ℂ) : Subst A (fun _ => C c) (c • 1)
  | linear (f : Spin.Rotation n → ℂ) (hf : ∀ a b, f (a+b) = f a + f b) :
      Subst A (fun x => C (f x) * Polynomial.X) (twoForm fun i j => f (A i j))
  | add {p q u v} : Subst A p u → Subst A q v → Subst A (fun x => p x + q x) (u+v)
  | mul {p q u v} : Subst A p u → Subst A q v → Subst A (fun x => p x * q x) (u*v)

variable {A : Fin n → Fin n → Spin.Rotation n} {r : ℕ}
namespace Subst
variable {p q : Family n} {u v : Λ n}

lemma zero : Subst A (fun _ => 0) 0 := by simpa using Subst.const (A:=A) 0
lemma one : Subst A (fun _ => 1) 1 := by simpa using Subst.const (A:=A) 1

lemma scale (h : Subst A p u) (c : ℂ) :
    Subst A (fun x => C c * p x) (c • u) := by
  simpa only [smul_mul_assoc, one_mul] using (Subst.const (A:=A) c).mul h

lemma sub (hp : Subst A p u) (hq : Subst A q v) :
    Subst A (fun x => p x - q x) (u-v) := by
  simpa [sub_eq_add_neg] using hp.add (hq.scale (-1))

lemma pow (h : Subst A p u) (j : ℕ) : Subst A (fun x => p x ^ j) (u ^ j) := by
  induction j with
  | zero => simpa using (one (A:=A))
  | succ j ih => simpa only [pow_succ] using ih.mul h

lemma sum {I : Type} (s : Finset I) {p : I → Family n} {u : I → Λ n}
    (h : ∀ i, Subst A (p i) (u i)) :
    Subst A (fun x => ∑ i ∈ s, p i x) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (A:=A))
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

lemma prod {p : Fin r → Family n} {u : Fin r → Λ n}
    (h : ∀ i, Subst A (p i) (u i)) :
    Subst A (fun x => ∏ i, p i x) (List.ofFn u).prod := by
  induction r with
  | zero => simpa using (one (A:=A))
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons]
    simp_rw [Fin.prod_univ_succ]
    exact (h 0).mul (ih (fun i => h i.succ))

lemma rootIter (h : Subst A p u) (j : ℕ) :
    Subst A (fun x => sqrtUnit j (p x))
      (1 + (fun y => (1/2 : ℂ) • (u-1-y^2))^[j] 0) := by
  unfold sqrtUnit
  apply one.add
  induction j with
  | zero => exact zero
  | succ j ih =>
    simp only [Function.iterate_succ_apply', one_div] at ih ⊢
    exact ((h.sub one).sub (ih.pow 2)).scale _
end Subst

def MatSubst (A : Fin n → Fin n → Spin.Rotation n)
    (P : Spin.Rotation n → PMat r) (U : FM n r) :=
  ∀ i j, Subst A (fun x => P x i j) (U i j)

namespace MatSubst
variable {P Q : Spin.Rotation n → PMat r} {U V : FM n r}

lemma one : MatSubst A (fun _ => 1) (1 : FM n r) := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact Subst.one
  · exact Subst.zero

lemma mul (h : MatSubst A P U) (g : MatSubst A Q V) :
    MatSubst A (fun x => P x * Q x) (U*V) := by
  intro i j
  exact Subst.sum Finset.univ (fun l => (h i l).mul (g l j))

lemma sub (h : MatSubst A P U) (g : MatSubst A Q V) :
    MatSubst A (fun x => P x - Q x) (U-V) :=
  fun i j => (h i j).sub (g i j)

lemma scale (h : MatSubst A P U) (c : ℂ) :
    MatSubst A (fun x => C c • P x) (c • U) :=
  fun i j => (h i j).scale c

lemma pow (h : MatSubst A P U) (j : ℕ) :
    MatSubst A (fun x => P x ^ j) (U ^ j) := by
  induction j with
  | zero => simpa using (one (A:=A) (r:=r))
  | succ j ih => simpa only [pow_succ] using ih.mul h

lemma sum {I : Type} (s : Finset I) {P : I → Spin.Rotation n → PMat r} {U : I → FM n r}
    (h : ∀ i, MatSubst A (P i) (U i)) :
    MatSubst A (fun x => ∑ i ∈ s, P i x) (∑ i ∈ s, U i) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact Subst.sum s fun l => h l i j

lemma det (h : MatSubst A P U) : Subst A (fun x => (P x).det) (detEven U) := by
  simp only [Matrix.det_apply',detEven]
  apply Subst.sum
  intro σ
  simpa using (Subst.prod fun i => h (σ i) i).scale ((Equiv.Perm.sign σ : ℤ) : ℂ)
end MatSubst

lemma formalSubst (f : Spin.Rotation n → Mat r) (hf : ∀ x y, f (x+y) = f x + f y) :
    MatSubst A (fun x => formalMatrix (f x))
      (normFactor • (Matrix.of fun a b => twoForm fun i j => f (A i j) a b : FM n r)) := by
  intro a b
  have h := (Subst.linear (A:=A) (fun x => f x a b)
    (fun x y => by rw [hf, Matrix.add_apply])).scale normFactor
  simpa only [formalMatrix, Matrix.of_apply, Matrix.smul_apply, map_mul, mul_assoc] using h

lemma exteriorSubst (A : Fin (2*m) → Fin (2*m) → Spin.Rotation (2*m))
    (hd : ∀ x y : Spin.Rotation (2*m), dual (x+y) = dual x + dual y) :
    ∃ u, Subst A (indexSeries m) u ∧ exteriorIndex A = top (2*m) u := by
  have hR := (formalSubst (A:=A) (fun x => x.map Complex.ofReal)
    (fun x y => by ext i j; simp)).scale ((2:ℂ)⁻¹)
  rw [smul_smul, mul_comm _ normFactor, ← div_eq_mul_inv] at hR
  have hS := MatSubst.sum (Finset.range (m+1)) fun j =>
    (hR.pow (2*j)).scale ((Nat.factorial (2*j+1) : ℂ)⁻¹)
  have hdet := (MatSubst.sum (Finset.range (m+1)) fun j =>
    (MatSubst.one.sub hS).pow j).det
  have hW := formalSubst (A:=A) dual hd
  have hch := MatSubst.sum (Finset.range (m+1)) fun j =>
    (hW.pow j).scale ((Nat.factorial j : ℂ)⁻¹)
  exact ⟨_, (hdet.rootIter m).mul (Subst.sum Finset.univ fun i => hch i i), rfl⟩

def monoSeries (f : Fin k → Spin.Rotation n →+ ℂ) : Family n :=
  fun x => ∏ i, C (f i x) * Polynomial.X

def monoForms (A : Fin n → Fin n → Spin.Rotation n)
    (f : Fin k → Spin.Rotation n →+ ℂ) :=
  (List.ofFn fun i => twoForm fun a b => f i (A a b)).prod

lemma substInduction {P : Family n → Λ n → Prop}
    (add : ∀ p q u v, P p u → P q v → P (fun x => p x + q x) (u+v))
    (scale : ∀ c : ℂ, ∀ p u, P p u → P (fun x => C c * p x) (c • u))
    (base : ∀ k (f : Fin k → Spin.Rotation n →+ ℂ), P (monoSeries f) (monoForms A f))
    {p u} (h : Subst A p u) : P p u := by
  let Q := fun (q : Family n) (v : Λ n) => ∀ k (f : Fin k → Spin.Rotation n →+ ℂ),
    P (fun x => q x * monoSeries f x) (v * monoForms A f)
  have aux : ∀ q v, Q q v → Q (fun x => q x * p x) (v*u) := by
    induction h with
    | const c =>
      intro q v h k f
      simpa only [mul_smul_comm, mul_one, smul_mul_assoc, mul_comm _ (C c), mul_assoc]
        using scale c _ _ (h k f)
    | linear l hl =>
      intro q v h k f
      let L : Spin.Rotation n →+ ℂ := AddMonoidHom.mk' l hl
      have e := h (k+1) (Fin.cons L f)
      simp only [monoSeries, monoForms, Fin.prod_univ_succ, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ, List.prod_cons] at e
      simp only [mul_assoc] at e ⊢
      exact e
    | add _ _ ih jh =>
      intro q v h k f
      simp only [mul_add, add_mul]
      exact add _ _ _ _ (ih q v h k f) (jh q v h k f)
    | mul _ _ ih jh =>
      intro q v h
      simpa only [mul_assoc] using jh _ _ (ih q v h)
  have e : Q (fun _ => 1) 1 := by
    intro k f
    simpa only [one_mul] using base k f
  simpa [monoSeries, monoForms] using aux _ _ e 0 Fin.elim0

open Equiv

def permPairs (τ : Perm (Fin k)) : Perm (Fin (2*k)) :=
  pairEquiv.permCongr (prodCongrLeft (fun _ : Fin 2 => τ))

lemma permPairs_sign (τ : Perm (Fin k)) : Perm.sign (permPairs τ) = 1 := by
  rw [permPairs, Perm.sign_permCongr, Perm.sign_prodCongrLeft, Fin.prod_univ_two]
  exact Int.units_mul_self _

lemma permPairs_left (τ : Perm (Fin k)) (i : Fin k) :
    permPairs τ (left i) = left (τ i) := by
  have e (j : Fin k) : left j = pairEquiv (j,0) := (Fin.ext (Nat.zero_add _)).symm
  rw [e, e, permPairs, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

lemma permPairs_right (τ : Perm (Fin k)) (i : Fin k) :
    permPairs τ (right i) = right (τ i) := by
  have e (j : Fin k) : right j = pairEquiv (j,1) := (Fin.ext (Nat.add_comm 1 _)).symm
  rw [e, e, permPairs, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

lemma monoCoeff (f : Fin k → Spin.Rotation n →+ ℂ) (x : Spin.Rotation n) :
    (monoSeries f x).coeff m = if k = m then ∏ i, f i x else 0 := by
  simp [monoSeries, Finset.prod_mul_distrib, ← map_prod, eq_comm]

open private count_slots from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernTransgression

/-- Permuting whole pairs preserves the sign. The resulting sum over the
orders of the pairs cancels the factorial in the polarization. -/
lemma altMono (A : Fin (2*m) → Fin (2*m) → Spin.Rotation (2*m))
    (f : Fin m → Spin.Rotation (2*m) →+ ℂ) :
    alt A (fun x => ∏ i, f i x) = top (2*m) (monoForms A f) := by
  unfold monoForms
  rw [topForms]
  let z := fun σ : Perm (Fin (2*m)) => Perm.sign σ •
    ((∏ i, f i (A (σ (left i)) (σ (right i)))) / 2^m)
  have aux (σ : Perm (Fin (2*m))) :
      (∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℂ)^(m-s.card) * ∏ j, f j (∑ i ∈ s, A (σ (left i)) (σ (right i)))) =
        ∑ τ : Perm (Fin m), ∏ j, f j (A (σ (left (τ j))) (σ (right (τ j)))) := by
    simp_rw [map_sum]
    simp only [Finset.prod_univ_sum]
    exact count_slots (fun a => ∏ j, f j (A (σ (left (a j))) (σ (right (a j)))))
  calc
    _ = (∑ σ : Perm (Fin (2*m)), ∑ τ : Perm (Fin m), z (σ * permPairs τ)) /
        (Nat.factorial m : ℂ) := by
      unfold alt
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [aux, Finset.sum_div, Finset.sum_div, Finset.smul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [z, map_mul, permPairs_sign, mul_one, Perm.mul_apply, permPairs_left,
        permPairs_right, Units.smul_def, zsmul_eq_mul]
      ring
    _ = ∑ σ, z σ := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ τ : Perm (Fin m), (∑ σ, z (σ * permPairs τ)) = ∑ σ, z σ from
        fun τ => Equiv.sum_comp (Equiv.mulRight (permPairs τ)) z]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero m)]

lemma substTop (A : Fin (2*m) → Fin (2*m) → Spin.Rotation (2*m))
    {p u} (h : Subst A p u) :
    alt A (fun x => (p x).coeff m) = top (2*m) u := by
  refine substInduction (P:=fun q v => alt A (fun x => (q x).coeff m) = top (2*m) v) ?_ ?_ ?_ h
  · intro p q u v hp hq
    rw [map_add, ← hp, ← hq]
    simp only [alt, coeff_add, mul_add, Finset.sum_add_distrib, add_div, smul_add]
  · intro c p u hp
    rw [map_smul, ← hp]
    simp only [alt, coeff_C_mul, smul_eq_mul, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
    ring
  · intro k f
    by_cases hk : k = m
    · subst k
      simp only [monoCoeff, ite_true]
      exact altMono A f
    · unfold monoForms
      rw [expandForms, map_sum]
      have hkm : 2*k ≠ 2*m := by omega
      simp [monoCoeff, hk, alt, map_smul, top_word_other _ hkm]

lemma radialAlt (R : SignatureRadial.Model g o k p) :
    SupertraceDensity.density R.Q (fun _ => true) =
      alt (frameCurvature g p (R.b p) R.dim) (fun x => (indexSeries (2*k) x).coeff (2*k)) := by
  rw [radialReduction R (dualLinear _) (fun _ => rfl)]
  obtain ⟨u,hu,e⟩ := exteriorSubst (frameCurvature g p (R.b p) R.dim)
    (fun x y => map_add (dualLinear _) x y)
  exact e.trans (substTop _ hu).symm

lemma alt_eq_of_skew {A : Fin (2*m) → Fin (2*m) → Spin.Rotation (2*m)}
    (h : ∀ i j, (A i j)ᵀ = -A i j) :
    alt A (fun x => (indexSeries m x).coeff m) =
    alt A (fun x => lPoly m (x.map Complex.ofReal)) := by
  unfold alt
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e (s : Finset (Fin m)) :
      (∑ i ∈ s, A (σ (left i)) (σ (right i)))ᵀ =
      -(∑ i ∈ s, A (σ (left i)) (σ (right i))) := by
    simp only [Matrix.transpose_sum, h, Finset.sum_neg_distrib]
  simp only [SignatureSpinPolynomial.coefficient m _ (e _)]

/-- In a positive radial frame the ordinary dual character gives exactly
the smooth top L-form of the Riemannian metric. -/
theorem density : densityType := by
  intro M hM g o k hd hpos
  obtain ⟨hs, he⟩ := SignatureFrameEvaluation.evaluateFrame hM g o k hd hpos
  refine ⟨hs, fun p R => ?_⟩
  obtain ⟨U,_,hu,_,hb⟩ := R.frame
  obtain ⟨ho,hor⟩ := hb p hu
  have ha (i j : Fin (2*(2*k))) :
      (frameCurvature g p (R.b p) R.dim i j)ᵀ = -frameCurvature g p (R.b p) R.dim i j :=
    Matrix.ext fun _ _ => TensorCalculus.lastSkew g _ _ _ _
  exact (he p (R.b p) ho hor).trans ((alt_eq_of_skew ha).symm.trans
    (radialAlt R).symm)

end IndexGeometry.GEO12.SignatureLocalDensity
