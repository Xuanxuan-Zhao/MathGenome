import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSpinForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernTransgression
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureRadial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureFrameEvaluation
import Mathlib.LinearAlgebra.Multilinear.Curry
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.SignatureFrameEvaluation
open Geometry Forms Characteristic Equiv Polynomial
open scoped _root_.Manifold ContDiff Topology Matrix
variable {M : Manifold} {n k m : ℕ}
set_option maxHeartbeats 800000

/-- A polynomial in entries carrying one formal degree per entry. -/
inductive Generated (n : ℕ) : (Mat n → Polynomial ℂ) → Prop where
  | const (c : ℂ) : Generated n (fun _ => C c)
  | add {f g} : Generated n f → Generated n g → Generated n (fun A => f A + g A)
  | step (i j : Fin n) {f} : Generated n f →
      Generated n (fun A => f A * C (A i j) * X)

namespace Generated
variable {f g : Mat n → Polynomial ℂ}

lemma scale (h : Generated n f) (c : ℂ) : Generated n (fun A => f A * C c) := by
  induction h with
  | const d => simpa using (const (n:=n) (d*c))
  | add _ _ a b => simpa only [add_mul] using a.add b
  | step i j _ a => convert a.step i j using 1; funext; ring

lemma mul (h : Generated n f) (e : Generated n g) : Generated n (fun A => f A * g A) := by
  induction e with
  | const d => exact h.scale d
  | add _ _ a b => simpa only [mul_add] using a.add b
  | step i j _ a => simpa only [mul_assoc] using a.step i j

lemma sub (h : Generated n f) (e : Generated n g) : Generated n (fun A => f A - g A) := by
  simpa [sub_eq_add_neg] using h.add (e.scale (-1))

lemma zero : Generated n (fun _ => 0) := by simpa using (const (n:=n) 0)
lemma one : Generated n (fun _ => 1) := by simpa using (const (n:=n) 1)

lemma sum {ι : Type} (s : Finset ι) (F : ι → Mat n → Polynomial ℂ)
    (h : ∀ i, Generated n (F i)) : Generated n (fun A => ∑ i ∈ s, F i A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n:=n))
  | @insert i s hi ih => simpa [hi] using (h i).add ih

lemma prod {ι : Type} (s : Finset ι) (F : ι → Mat n → Polynomial ℂ)
    (h : ∀ i, Generated n (F i)) : Generated n (fun A => ∏ i ∈ s, F i A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (n:=n))
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

def Entries (F : Mat n → PMat n) := ∀ i j, Generated n (fun A => F A i j)
variable {F G : Mat n → PMat n}

lemma unit : Entries (n:=n) (fun _ => 1) := by
  intro i j
  by_cases e : i = j
  · simpa [Matrix.one_apply,e] using (one (n:=n))
  · simpa [Matrix.one_apply,e] using (zero (n:=n))

lemma Entries.mul (a : Entries F) (b : Entries G) : Entries (fun A => F A * G A) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply sum
  exact fun l => (a i l).mul (b l j)

lemma Entries.pow (a : Entries F) (r : ℕ) : Entries (fun A => F A ^ r) := by
  induction r with
  | zero => simpa using (unit (n:=n))
  | succ r ih => simpa only [pow_succ] using ih.mul a

lemma Entries.series (a : Entries F) (r : ℕ) (c : ℕ → ℂ) (d : ℕ → ℕ) :
    Entries (fun A => ∑ l ∈ Finset.range r, C (c l) • (F A ^ d l)) := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply sum
  exact fun l => (const (c l)).mul (a.pow (d l) i j)

lemma Entries.det (a : Entries F) : Generated n (fun A => (F A).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ
  apply Generated.mul
  · simpa using (const (n:=n) ((Perm.sign σ : ℤ) : ℂ))
  · apply prod
    intro i
    apply a

lemma sqrt (a : Generated n f) (r : ℕ) : Generated n (fun A => sqrtUnit r (f A)) := by
  unfold sqrtUnit
  apply one.add
  induction r with
  | zero => exact zero
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    have pow2 {q : Mat n → Polynomial ℂ} (hq : Generated n q) : Generated n (fun A => q A ^ 2) := by simpa only [sq] using hq.mul hq
    exact (const ((2 : ℂ)⁻¹)).mul ((a.sub one).sub (pow2 ih))

lemma seriesL (r : ℕ) : Generated n (fun A =>
    sqrtUnit r (((∑ j ∈ Finset.range (r+1),
    C ((Nat.factorial (2*j) : ℂ)⁻¹) • (formalMatrix A)^(2*j)) *
    reciprocal r (sinhRatio r (formalMatrix A))).det)) := by
  have b : Entries (n:=n) formalMatrix := by
    intro i j
    simp only [formalMatrix, Matrix.of_apply,map_mul]
    exact (const _).step i j
  have t : Entries (n:=n) (fun A => 1 - sinhRatio r (formalMatrix A)) :=
    fun i j => (unit i j).sub (b.series (r+1) (fun j => (Nat.factorial (2*j+1) : ℂ)⁻¹)
      (fun j => 2*j) i j)
  have u : Entries (n:=n) (fun A => reciprocal r (sinhRatio r (formalMatrix A))) := by
    intro i j
    simp only [reciprocal,Matrix.sum_apply]
    apply sum
    exact fun l => t.pow l i j
  exact ((b.series (r+1) (fun j => (Nat.factorial (2*j) : ℂ)⁻¹)
    (fun j => 2*j)).mul u).det.sqrt r

end Generated

abbrev Tensor (n k : ℕ) := MultilinearMap ℝ (fun _ : Fin k => Mat n) ℂ

lemma Generated.diagonal {f : Mat n → Polynomial ℂ} (h : Generated n f) (r : ℕ) :
    ∃ T : Tensor n r, ∀ A, (f A).coeff r = T (fun _ => A) := by
  induction h generalizing r with
  | const c =>
    cases r with
    | zero => exact ⟨MultilinearMap.constOfIsEmpty _ _ c, fun _ => coeff_C_zero⟩
    | succ r => exact ⟨0, fun _ => by simp⟩
  | add _ _ ih jh =>
    obtain ⟨T,a⟩ := ih r
    obtain ⟨S,b⟩ := jh r
    exact ⟨T+S,fun A => by rw [coeff_add,a,b]; rfl⟩
  | step i j _ ih =>
    cases r with
    | zero => exact ⟨0,fun _ => coeff_mul_X_zero _⟩
    | succ r =>
      obtain ⟨T,a⟩ := ih r
      let entry : Mat n →ₗ[ℝ] ℂ :=
        { toFun := fun A => A i j
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      let D : Mat n →ₗ[ℝ] Tensor n r := entry.smulRight T
      refine ⟨LinearMap.uncurryLeft (M := fun _ : Fin (r+1) => Mat n) D,fun A => ?_⟩
      rw [coeff_mul_X,coeff_mul_C,a,mul_comm]
      rfl

lemma smoothMul {U : Set M} {s t : M → ℂ}
    (hs : ScalarOn M U s) (ht : ScalarOn M U t) :
    ScalarOn M U (fun x => s x * t x) :=
  ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn hs).clm_apply ht

lemma Generated.smooth {f : Mat n → Polynomial ℂ} (h : Generated n f) (r : ℕ)
    {U : Set M} {B : M → Mat n}
    (hb : ∀ i j, ScalarOn M U (fun y => B y i j)) :
    ScalarOn M U (fun y => (f (B y)).coeff r) := by
  induction h generalizing r with
  | const => exact contMDiffOn_const
  | add _ _ ih jh => simp only [coeff_add]; exact ContMDiffOn.add (ih r) (jh r)
  | step i j _ ih =>
    cases r with
    | zero => simp only [coeff_mul_X_zero]; exact contMDiffOn_const
    | succ r => simp only [coeff_mul_X,coeff_mul_C]; exact smoothMul (ih r) (hb i j)

open private count_slots from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernTransgression

/-- Symmetrizing the diagonal presentation gives the powerset polarization
with the exterior product normalization included. -/
lemma polarization (n k : ℕ) :
    ∃ T : Tensor n k, ∀ A, polarize k (lPoly k) A / 2^k = T A := by
  obtain ⟨D,hd⟩ := (Generated.seriesL (n:=n) k).diagonal k
  have h (A : Mat n) : lPoly k A = D (fun _ => A) := hd A
  refine ⟨(2^k : ℂ)⁻¹ • ((Nat.factorial k : ℂ)⁻¹ •
    ∑ σ : Perm (Fin k), D.domDomCongr σ), fun A => ?_⟩
  have e : (∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℂ)^(k-s.card) * lPoly k (∑ i ∈ s, A i)) =
        ∑ σ : Perm (Fin k), D (A ∘ σ) := by
    refine Eq.trans ?_ (count_slots fun a => D (A ∘ a))
    apply Finset.sum_congr rfl
    intro s _
    rw [h,D.map_sum_finset (fun _ => A) (fun _ => s)]
    rfl
  unfold polarize
  rw [e]
  simp only [smul_apply, sum_apply,
    MultilinearMap.domDomCongr_apply, smul_eq_mul,div_eq_mul_inv,Function.comp_def]
  ring

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]
def pairs (B : V →ₗ[ℝ] V →ₗ[ℝ] Mat n) (v : Fin (2*k) → V) (i : Fin k) :=
  B (v (left i)) (v (right i))

lemma singleSlot (B : V →ₗ[ℝ] V →ₗ[ℝ] Mat n) (v : Fin (2*k) → V) (a : Fin (2*k)) :
    ∃ (i : Fin k) (L : V →ₗ[ℝ] Mat n), ∀ x,
      pairs B (Function.update v a x) = Function.update (pairs B v) i (L x) := by
  let i : Fin k := ⟨a.val/2, by omega⟩
  have diff (j : Fin k) (hj : j ≠ i) : left j ≠ a ∧ right j ≠ a := by
    simp only [left,right,i,Ne,Fin.ext_iff] at *
    omega
  by_cases ha : left i = a
  · refine ⟨i,B.flip (v (right i)),fun x => ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      have hr : right i ≠ a := by rw [← ha]; simp [left,right]
      simp [pairs, ha, hr]
    · simp [pairs,hj,(diff j hj).1,(diff j hj).2]
  · have hr : right i = a := by
      simp only [left,right,i,Ne,Fin.ext_iff] at *
      omega
    refine ⟨i,B (v (left i)),fun x => ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp [pairs,hr,ha]
    · simp [pairs,hj,(diff j hj).1,(diff j hj).2]

def pairTensor (T : Tensor n k) (B : V →ₗ[ℝ] V →ₗ[ℝ] Mat n) :
    MultilinearMap ℝ (fun _ : Fin (2*k) => V) ℂ :=
  MultilinearMap.mk' (fun v => T (pairs B v))
    (by
      intro v a x y
      obtain ⟨i,L,h⟩ := singleSlot B v a
      rw [h,h,h,map_add,T.map_update_add])
    (by
      intro v a c x
      obtain ⟨i,L,h⟩ := singleSlot B v a
      rw [h,h,map_smul,T.map_update_smul])

lemma expandBasis (T : MultilinearMap ℝ (fun _ : Fin k => V) ℂ)
    (b : Module.Basis (Fin n) ℝ V) (v : Fin k → V) :
    (∑ a : Fin k → Fin n, (∏ i, b.coord (a i) (v i)) • T (b ∘ a)) = T v := by
  have e : (fun i => ∑ j, b.coord j (v i) • b j) = v :=
    funext fun i => b.sum_repr (v i)
  conv_rhs => rw [← e, T.map_sum (fun i j => b.coord j (v i) • b j)]
  exact Finset.sum_congr rfl fun a _ =>
    (T.map_smul_univ (fun i => b.coord (a i) (v i)) (b ∘ a)).symm

end

variable {p : M} (g : RiemannianMetric M) (b : Frame M p)

/-- The curvature two-form in the chosen orthonormal frame. -/
def R (u v : Tangent M p) : Mat M.dim :=
  Matrix.of fun i j => (rm g p u v (b j) (b i) : ℂ)

/-- The coordinate change intertwines the two matrices of the same curvature operator. -/
lemma changeBasis (hb : orthonormal g p b)
    (u v : Tangent M p) :
    Complex.ofRealHom.mapMatrix (b.toMatrix (basis p)) * tangentMatrix g p u v =
      R g b u v * Complex.ofRealHom.mapMatrix (b.toMatrix (basis p)) := by
  have h (i j : Fin M.dim) : g.g p (b i) (b j) = if i = j then 1 else 0 := by
    change gram g p b i j = _
    rw [show gram g p b = 1 from hb, Matrix.one_apply]
  have coord (v : Tangent M p) (i) : b.repr v i = g.g p v (b i) := by
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,h]
    simp
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let w := curvature g (extend p u) (extend p v) (coordField p j) p
  change (∑ l, (b.repr (basis p l) i : ℂ) * ((basis p).repr w l : ℂ)) =
    ∑ l, (rm g p u v (b l) (b i) : ℂ) * (b.repr (basis p j) l : ℂ)
  calc
    _ = (g.g p w (b i) : ℂ) := by
      conv_rhs => rw [← (basis p).sum_repr w]
      simp only [coord,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
        smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]
    _ = _ := by
      change (rm g p u v (basis p j) (b i) : ℂ) = _
      have t (z : Tangent M p) : rm g p u v z (b i) =
          ∑ l, b.repr z l * rm g p u v (b l) (b i) := by
        have pair := TensorCalculus.pair_of_last_skew g (x := p) (TensorCalculus.lastSkew g)
        rw [pair u v z]
        change TensorCalculus.rmFirst g (b i) u v z = _
        conv_lhs => rw [← b.sum_repr z]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, smul_eq_mul,pair u v (b l)]
        rfl
      rw [t]
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]

open private lSimilar from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSpinForms

lemma polarChange
    (eq : ∀ u v : Tangent M p, Complex.ofRealHom.mapMatrix (b.toMatrix (basis p)) *
      tangentMatrix g p u v = R g b u v * Complex.ofRealHom.mapMatrix (b.toMatrix (basis p)))
    (v : Fin (2*k) → Tangent M p) :
    polarize k (lPoly k) (fun i => tangentMatrix g p (v (left i)) (v (right i))) =
    polarize k (lPoly k) (fun i => R g b (v (left i)) (v (right i))) := by
  unfold polarize
  refine congrArg (fun z : ℂ => z / (Nat.factorial k : ℂ)) ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  refine congrArg (fun z : ℂ => (-1 : ℂ)^(k-s.card) * z) ?_
  apply lSimilar k (U := Complex.ofRealHom.mapMatrix (b.toMatrix (basis p)))
  · rw [← RingHom.map_det]
    exact (b.isUnit_det (basis p)).map Complex.ofRealHom
  · rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => eq _ _

open TensorCalculus in
def bilinear :
    Tangent M p →ₗ[ℝ] Tangent M p →ₗ[ℝ] Mat M.dim where
  toFun u := {
    toFun := R g b u
    map_add' := by
      intro v t
      apply Matrix.ext
      intro i j
      simp only [R,Matrix.of_apply,Matrix.add_apply]
      have sk := firstSkew M g p
      rw [sk u (v+t),rm_add,sk v u,sk t u]
      simp [add_comm]
    map_smul' := by
      intro c v
      apply Matrix.ext
      intro i j
      simp only [R,Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
      have sk := firstSkew M g p
      rw [sk u (c • v),rm_smul,sk v u]
      simp [Complex.real_smul] }
  map_add' := by
    intro u t
    apply LinearMap.ext
    intro v
    apply Matrix.ext
    intro i j
    change (rm g p (u+t) v (b j) (b i) : ℂ) =
      (rm g p u v (b j) (b i) : ℂ) + (rm g p t v (b j) (b i) : ℂ)
    rw [rm_add,Complex.ofReal_add]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    apply Matrix.ext
    intro i j
    change (rm g p (c • u) v (b j) (b i) : ℂ) = c • (rm g p u v (b j) (b i) : ℂ)
    rw [rm_smul,Complex.ofReal_mul,Complex.real_smul]

def value (v : Fin (2*k) → Tangent M p) : ℂ :=
  ∑ σ : Perm (Fin (2*k)), Perm.sign σ •
    (polarize k (lPoly k) (fun i => R g b (v (σ (left i))) (v (σ (right i)))) / 2^k)

/-- The chart expansion before alternation agrees with the paired tensor
on arbitrary inputs, by multilinearity in each of the two slots of each pair. -/
lemma evaluateAux (hk : 2*k ≤ M.dim)
    (T : Tensor M.dim k) (hT : ∀ A, polarize k (lPoly k) A / 2^k = T A)
    (B : Tangent M p →ₗ[ℝ] Tangent M p →ₗ[ℝ] Mat M.dim)
    (hB : ∀ u v, B u v = R g b u v)
    (change : ∀ v : Fin (2*k) → Tangent M p,
      polarize k (lPoly k) (fun i => tangentMatrix g p (v (left i)) (v (right i))) =
      polarize k (lPoly k) (fun i => R g b (v (left i)) (v (right i))))
    (v : Fin (2*k) → Tangent M p) :
    lForm g k p v = value g b v := by
  let D := pairTensor T B
  have e (w : Fin (2*k) → Tangent M p) :
      polarize k (lPoly k) (fun i => R g b (w (left i)) (w (right i))) / 2^k = D w := by
    simp_rw [hT,← hB]
    rfl
  unfold lForm evaluate value
  rw [ite_eq_left hk,MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine congrArg (fun z : ℂ => Perm.sign σ • z) ?_
  simp only [MultilinearMap.domDomCongr_apply, sum_apply,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply]
  refine Eq.trans ?_ ((expandBasis D (basis p) (v ∘ σ)).trans (e (v ∘ σ)).symm)
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg ((∏ i, (basis p).coord (a i) (v (σ i))) • ·)
    ((congrArg (· / 2^k) (change (basis p ∘ a))).trans (e (basis p ∘ a)))

lemma smoothValue {U : Set M} (ho : IsOpen U) {c : ∀ p : M, Frame M p}
    (hc : FrameOn M U c) {v : Fin (2*k) → TangentField M}
    (hv : ∀ i, VectorFieldOn M U (v i)) :
    ScalarOn M U (fun y => value g (c y) (fun i => v i y)) := by
  have entry (i j : Fin (2*k)) (a d : Fin M.dim) :
      ScalarOn M U (fun y => R g (c y) (v i y) (v j y) a d) := by
    apply Complex.ofRealCLM.contMDiff.comp_contMDiffOn
    exact TensorCalculus.slice_smooth g (hv j) (hc d) U ho (Set.Subset.rfl) _ _ (hv i) (hc a)
  unfold value polarize
  simp only [Units.smul_def,zsmul_eq_mul,div_eq_mul_inv]
  apply contMDiffOn_finsetSum
  intro σ _
  apply smoothMul contMDiffOn_const
  apply smoothMul _ contMDiffOn_const
  apply smoothMul _ contMDiffOn_const
  apply contMDiffOn_finsetSum
  intro s _
  apply smoothMul contMDiffOn_const
  apply (Generated.seriesL (n := M.dim) k).smooth k
  intro a d
  simp only [Matrix.sum_apply]
  exact contMDiffOn_finsetSum fun i _ => entry _ _ a d

lemma castEval {n m : ℕ} (h : n = m) (α : ScalarForm M ℂ n)
    (v : Fin m → Tangent M p) :
    (show ScalarForm M ℂ m from h ▸ α) p v = α p (fun i => v (Fin.cast h i)) := by
  subst m
  rfl

lemma reindexSum (h : n = M.dim) (s : Finset (Fin k)) (u v : Fin k → Tangent M p) :
    lPoly k (∑ i ∈ s, R g b (u i) (v i)) =
      lPoly k ((∑ i ∈ s, (Matrix.of fun a d : Fin n =>
        rm g p (u i) (v i) (b (Fin.cast h d)) (b (Fin.cast h a)))).map Complex.ofReal) := by
  subst n
  apply congrArg (lPoly k)
  apply Matrix.ext
  intro a d
  simp [R,Matrix.sum_apply]

lemma valueFrame (h : 2*k = M.dim) :
    value g b (fun i => b (Fin.cast h i)) =
      alt (frameCurvature g p b h) (fun x => lPoly k (x.map Complex.ofReal)) := by
  unfold value alt polarize
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine congrArg (fun z : ℂ => Perm.sign σ • ((z / (Nat.factorial k : ℂ)) / 2^k)) ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (fun z : ℂ => (-1 : ℂ)^(k-s.card) * z)
    (reindexSum g b h s (fun i => b (Fin.cast h (σ (left i))))
      (fun i => b (Fin.cast h (σ (right i)))))

/-- The top L-form is smooth and has the prescribed curvature expansion
on every positively oriented orthonormal frame. -/
theorem evaluateFrame : frameEvaluation := by
  intro M cl g o k hd hp
  let h : 2*(2*k) = M.dim := by omega
  obtain ⟨T,hT⟩ := polarization M.dim (2*k)
  have eval (p : M) (b : Frame M p) (hb : orthonormal g p b)
      (v : Fin (2*(2*k)) → Tangent M p) : lForm g (2*k) p v = value g b v := by
    let B := bilinear g b
    apply evaluateAux g b h.le T hT B (fun _ _ => rfl) _ v
    apply polarChange g b
    exact changeBasis g b hb
  constructor
  · intro U ho X hx p hpu
    obtain ⟨D⟩ := SignatureRadial.modelExists cl g o k hd hp p
    obtain ⟨V,hv,hpv,hb,hor⟩ := D.frame
    have hw := ho.inter hv
    have hn := hw.mem_nhds (show p ∈ U ∩ V from ⟨hpu,hpv⟩)
    have smooth := smoothValue g hw (c := D.b)
      (fun i => (hb i).mono Set.inter_subset_right)
      (v := fun i : Fin (2*(2*k)) => X (Fin.cast h i))
      (fun i => (hx _).mono Set.inter_subset_left)
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffOn.contMDiffAt smooth hn).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact (castEval h (lForm g (2*k)) (fun i => X i y)).trans
      (eval y (D.b y) (hor y hy.2).1 _)
  · intro p b hb _
    exact (castEval h (lForm g (2*k)) b).trans
      ((eval p b hb _).trans (valueFrame g b h))

end IndexGeometry.GEO12.SignatureFrameEvaluation
