import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatNormalRadius
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinChartRadius
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompatibleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupertraceDensity
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace IndexGeometry.GEO12.SupertraceDensity
open Spin Matrix Getzler
open scoped Kronecker TensorProduct

variable {n m r : ℕ}

private lemma move (B : Spin.Mat n) (l : List (Fin n))
    (h : ∀ i ∈ l, B * generator n i = -(generator n i * B)) :
    B * (l.map (generator n)).prod =
      (-1 : ℂ)^l.length • ((l.map (generator n)).prod * B) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc,h a (by simp),neg_mul,mul_assoc,ih (fun i hi => h i (by simp [hi])),
      mul_smul_comm,← mul_assoc,pow_succ',mul_smul,neg_one_smul]

private lemma vanish (A B : Spin.Mat n) (h : B*A = -(A*B))
    (hs : B*B = 1 ∨ B*B = -1) : trace A = 0 := by
  have t := trace_mul_cycle B A B
  rw [h,neg_mul, mul_assoc,trace_neg] at t
  rcases hs with e|e <;> simp [e] at t
  · linear_combination -t / 2
  · linear_combination t / 2

private theorem shortAux
    (v : volumeMatrix (2*m) * volumeMatrix (2*m) = 1)
    (a : ∀ i, volumeMatrix (2*m) * generator (2*m) i =
      -(generator (2*m) i * volumeMatrix (2*m)))
    (s : ∀ i, generator (2*m) i * generator (2*m) i = -1)
    (b : ∀ i j, i ≠ j → generator (2*m) i * generator (2*m) j =
      -(generator (2*m) j * generator (2*m) i))
    (l : List (Fin (2*m))) (hl : l.length < 2*m) :
    trace (volumeMatrix (2*m) * (l.map (generator (2*m))).prod) = 0 := by
  rcases Nat.even_or_odd l.length with he|ho
  · obtain ⟨i,hi⟩ : ∃ i, i ∉ l := by
      by_contra! h
      have eq : l.toFinset = Finset.univ := by ext; simp [h]
      have := l.toFinset_card_le
      rw [eq,Finset.card_univ,Fintype.card_fin] at this
      omega
    have e := move (generator (2*m) i) l (fun j hj => b i j (by rintro rfl; contradiction))
    rw [he.neg_one_pow,one_smul] at e
    apply vanish _ _ _ (Or.inr (s i))
    rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr (a i), neg_mul, mul_assoc, e, mul_assoc]
  · have e := move _ l (fun i _ => a i)
    rw [ho.neg_one_pow,neg_one_smul] at e
    apply vanish _ _ _ (Or.inl v)
    rw [mul_assoc, e, mul_neg]

private lemma topAux (h : volumeMatrix (2*m) * volumeMatrix (2*m) = 1) :
    trace (volumeMatrix (2*m) *
      ((List.finRange (2*m)).map (generator (2*m))).prod) = (-2 * Complex.I)^m := by
  have eq : (List.finRange (2*m)).map (generator (2*m)) =
      (List.range (2*m)).map (paired (2*m)) := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [generator,show i < 2*m by simpa using hi]
  rw [eq]
  have vol : volumeMatrix (2*m) =
      Complex.I^m • ((List.range (2*m)).map (paired (2*m))).prod := by
    simp [volumeMatrix]
  apply mul_left_cancel₀ (pow_ne_zero m Complex.I_ne_zero)
  rw [← smul_eq_mul, ← trace_smul,← mul_smul_comm,← vol,h,trace_one,← mul_pow]
  have hi : Complex.I * (-2 * Complex.I) = 2 := by
    linear_combination -2 * Complex.I_mul_I
  rw [hi]
  simp [Word]

private lemma density_zero (Q : Ball (2*0) r) (s : Fin r → Bool) :
    density Q s = ∑ i, if s i then (1:ℂ) else -1 := by
  have e : top 0 1 = 1 := by
    unfold top
    rw [ExteriorAlgebra.liftAlternating_one]
    change (Pi.basisFun ℂ (Fin 0)).det 0 = 1
    rw [Subsingleton.elim (0 : Fin 0 → Fin 0 → ℂ) (⇑(Pi.basisFun ℂ (Fin 0)))]
    exact Module.Basis.det_self _
  simp [density,ahat,map_sum,apply_ite (top 0),e]

theorem zero_dim : dimensionZero := by
  intro M E g C G h
  constructor
  · intro f
    have : IsEmpty (Fin M.dim) := by rw [h]; infer_instance
    funext x
    simp [dirac,contraction]
  intro r p B
  refine ⟨?_,density_zero _ _⟩
  rw [density_zero,supertrace,mul_one,← LinearMap.trace_conj' _ (B.frame p)]
  have e := B.grade.self_of_nhds
  rw [B.center] at e
  have eq : (B.frame p).conj (G.gamma p) =
      Matrix.toLin' (volumeMatrix (2*0) ⊗ₖ gradingMatrix B.s) := by
    apply LinearMap.ext
    intro v
    change B.frame p (G.gamma p ((B.frame p).symm v)) = _
    rw [e,LinearEquiv.apply_symm_apply,Matrix.toLin'_apply]
  rw [eq, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
  change (LinearMap.toMatrix' (Matrix.toLin' _)).trace = _
  rw [LinearMap.toMatrix'_toLin',trace_kronecker]
  simp [volumeMatrix,trace_one,Word,gradingMatrix]

private def cw (l : List (Fin n)) := (l.map (generator n)).prod
private def ew (l : List (Fin n)) := (l.map wedge).prod

private lemma permWords (b : ∀ i j, i ≠ j → generator n i * generator n j =
      -(generator n j * generator n i)) {l k : List (Fin n)} (h : l.Perm k) :
    (cw l = cw k ∧ ew l = ew k) ∨ (cw l = -cw k ∧ ew l = -ew k) := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons i _ ih =>
    simp only [cw, ew, List.map_cons, List.prod_cons] at *
    rcases ih with ⟨h,g⟩|⟨h,g⟩ <;> simp [h,g]
  | swap i j l =>
    by_cases e : j = i
    · subst j; exact .inl ⟨rfl,rfl⟩
    right
    have a : wedge j * wedge i = -(wedge i * wedge j) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    simp only [cw,ew,List.map_cons,List.prod_cons,← mul_assoc,b j i e,a,neg_mul,and_self]
  | trans _ _ h g =>
    rcases h with ⟨h,a⟩|⟨h,a⟩ <;> rcases g with ⟨g,c⟩|⟨g,c⟩ <;> simp [h,a,g,c]

private lemma dup {l : List (Fin n)} (h : ¬l.Nodup) : ∃ i k, l.Perm (i::i::k) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a ∈ l
    · exact ⟨a,_,(List.perm_cons_erase e).cons a⟩
    obtain ⟨i,k,p⟩ := ih (by simpa [e] using h)
    exact ⟨i,a::k,(p.cons a).trans ((List.Perm.swap i a _).trans
      ((List.Perm.swap i a _).cons i))⟩

private lemma topWord (l : List (Fin n)) (h : l.length < n) : top n (ew l) = 0 := by
  have e : ew l = ExteriorAlgebra.ιMulti ℂ l.length
      (fun i => Pi.single (l.get i) (1:ℂ)) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    change (l.map wedge).prod = (List.ofFn (wedge ∘ l.get)).prod
    rw [← List.map_ofFn,List.ofFn_get]
  rw [e,top,ExteriorAlgebra.liftAlternating_apply_ιMulti,dite_eq_right h.ne]
  rfl

private lemma topFull (n : ℕ) : top n (ew (List.finRange n)) = 1 := by
  have e : ew (List.finRange n) = ExteriorAlgebra.ιMulti ℂ n (Pi.basisFun ℂ (Fin n)) := by
    rw [ExteriorAlgebra.ιMulti_apply,List.ofFn_eq_map]
    simp [ew,Pi.basisFun_apply]
    rfl
  rw [e,top,ExteriorAlgebra.liftAlternating_apply_ιMulti,dite_eq_left rfl]
  exact Module.Basis.det_self _

private lemma wordTrace (hs : cancellation) (ht : constant)
    (s : ∀ i, generator (2*m) i * generator (2*m) i = -1)
    (b : ∀ i j, i ≠ j → generator (2*m) i * generator (2*m) j =
      -(generator (2*m) j * generator (2*m) i))
    (l : List (Fin (2*m))) (h : l.length ≤ 2*m) :
    trace (volumeMatrix (2*m) * cw l) = (-2 * Complex.I)^m * top (2*m) (ew l) := by
  rcases h.eq_or_lt with e|e
  · suffices ∃ k, l.Perm k ∧ trace (volumeMatrix (2*m) * cw k) =
        (-2 * Complex.I)^m * top (2*m) (ew k) by
      obtain ⟨k,p,t⟩ := this
      rcases permWords b p with ⟨a,d⟩|⟨a,d⟩ <;> simp only [a,d,mul_neg,map_neg,trace_neg,t]
    by_cases hn : l.Nodup
    · refine ⟨List.finRange _,?_,by rw [topFull,mul_one]; exact ht m⟩
      have hu : l.toFinset = Finset.univ := Finset.eq_univ_of_card _
        (by rw [List.toFinset_card_of_nodup hn,Fintype.card_fin,e])
      apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
      intro i
      rw [← List.mem_toFinset,hu]
      simp
    obtain ⟨i,k,p⟩ := dup hn
    have he := p.length_eq
    simp only [List.length_cons] at he
    refine ⟨_,p,?_⟩
    have z : wedge i * wedge i = 0 := ExteriorAlgebra.ι_sq_zero _
    simp only [cw,ew,List.map_cons,List.prod_cons,← mul_assoc (generator _ i),
      ← mul_assoc (wedge i),s,z,neg_mul,one_mul,zero_mul,map_zero,mul_zero,mul_neg,trace_neg,
      hs m k (by omega),neg_zero]
  · rw [topWord l e,mul_zero]
    exact hs m l e

/-- Extend a comparison on pure words to simultaneous filtered expansions.
Quantifying both functionals lets the product case fix one factor at a time. -/
private lemma extendWords {d : ℤ} {a : Cl n (Coef r)} {x : Getzler.Forms n (Coef r)}
    (h : Degree n (Coef r) d a x) :
    ∀ (f : Cl n (Coef r) →ₗ[ℂ] ℂ) (g : Getzler.Forms n (Coef r) →ₗ[ℂ] ℂ),
    (∀ (l : List (Fin n)) (c : Coef r), (l.length : ℤ) ≤ d →
      f (cw l ⊗ₜ[ℂ] c) = if (l.length : ℤ) = d then g (ew l ⊗ₜ[ℂ] c) else 0) →
    f a = g x := by
  induction h with
  | zero => intros; simp
  | coeff c =>
    intro f g h
    simpa [cw,ew] using h [] c (by simp)
  | gen i =>
    intro f g h
    simpa [cw,ew] using h [i] 1 (by simp)
  | add _ _ ia ib =>
    intro f g h
    rw [map_add,map_add,ia f g h,ib f g h]
  | scale _ _ ih =>
    intro f g h
    rw [map_smul,map_smul,ih f g h]
  | @lower d e a x hd _ ih =>
    intro f g h
    rw [map_zero]
    apply (ih f 0 ?_).trans rfl
    intro l c hl
    rw [h l c (by omega),ite_eq_right (by omega)]
    simp
  | @mul d e a b x y _ _ ia ib =>
    intro f g h
    apply ia (f.comp (LinearMap.mulRight ℂ b)) (g.comp (LinearMap.mulRight ℂ y))
    intro l c hl
    simp only [LinearMap.comp_apply,LinearMap.mulRight_apply]
    split_ifs with he
    · apply ib (f.comp (LinearMap.mulLeft ℂ (cw l ⊗ₜ[ℂ] c)))
        (g.comp (LinearMap.mulLeft ℂ (ew l ⊗ₜ[ℂ] c)))
      intro k u hk
      have a := h (l++k) (c*u) (by simp; omega)
      simp only [cw,ew,List.map_append,List.prod_append,List.length_append,Nat.cast_add,
        ← he,add_right_inj] at a
      simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,Algebra.TensorProduct.tmul_mul_tmul,
        cw,ew] using a
    · apply (ib (f.comp (LinearMap.mulLeft ℂ (cw l ⊗ₜ[ℂ] c))) 0 ?_).trans rfl
      intro k u hk
      have a := h (l++k) (c*u) (by simp; omega)
      rw [ite_eq_right (by simp; omega)] at a
      simp only [cw,List.map_append,List.prod_append] at a
      simpa [Algebra.TensorProduct.tmul_mul_tmul,cw] using a

private lemma symbolAux (hs : cancellation) (ht : constant)
    (s : ∀ {n} i, generator n i * generator n i = -1)
    (b : ∀ {n} i j, i ≠ j → generator n i * generator n j =
      -(generator n j * generator n i)) : symbolTrace := by
  intro m r d a y hd ha Z
  let f : Cl (2*m) (Coef r) →ₗ[ℂ] ℂ :=
    { toFun := fun a => trace ((volumeMatrix (2*m) ⊗ₖ Z) *
        TensorProduct.lift (Matrix.kroneckerBilinear (R := ℂ)) a)
      map_add' := by intros; rw [map_add,mul_add,trace_add]
      map_smul' := by intros; simp }
  let g : Getzler.Forms (2*m) (Coef r) →ₗ[ℂ] ℂ :=
    { toFun := fun y => (-2 * Complex.I)^m * top (2*m)
        (∑ i, ∑ j, Z i j • NormalOperator.entry m j i y)
      map_add' := by intros; simp [smul_add,Finset.sum_add_distrib,mul_add]
      map_smul' := by
        intro z x
        simp only [map_smul,RingHom.id_apply,smul_comm (Z _ _) z,← Finset.smul_sum,
          smul_eq_mul]
        ring }
  apply extendWords ha f g
  intro l c hl
  change trace ((volumeMatrix (2*m) ⊗ₖ Z) * (cw l ⊗ₖ c)) = _
  rw [← mul_kronecker_mul,trace_kronecker]
  split_ifs with he
  · rw [wordTrace hs ht s b l (by omega)]
    have E : (∑ i, ∑ j, Z i j • NormalOperator.entry m j i (ew l ⊗ₜ[ℂ] c)) =
        trace (Z*c) • ew l := by
      simp only [trace,diag_apply,Matrix.mul_apply,Finset.sum_smul,mul_smul]
      rfl
    change _ = (-2 * Complex.I)^m * top (2*m) _
    rw [E,map_smul,smul_eq_mul]
    ring
  · unfold cw
    rw [hs m l (by omega),zero_mul]

open Geometry Heat Heat.Radial
variable {M : Manifold} {E : SmoothBundle M ℂ} {A : Data E}
  {C : CliffordModule A.g E} {G : Grading C} {p : M}

private lemma size_frame (hh : A.h = C.h) (B : LocalSpin G m r p) (w : E.fiber p) :
    size A p w = Real.sqrt (∑ i, ‖B.frame p w i‖^2) := by
  have e := B.unitary.self_of_nhds
  rw [B.center] at e
  simp [size,hh,e,Complex.re_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,-Complex.ofReal_pow]

lemma supertrace_bound (hh : A.h = C.h) (B : LocalSpin G m r p)
    (U : Module.End ℂ (E.fiber p)) (a : ℝ)
    (ha : ∀ w, size A p (U w) ≤ a * size A p w) :
    ‖supertrace G p U‖ ≤ Fintype.card (Word (2*m) × Fin r) * a := by
  let b := Module.Basis.ofEquivFun (B.frame p)
  rw [supertrace,LinearMap.trace_eq_matrix_trace ℂ b,trace]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  let w := U (b i)
  rw [diag_apply,LinearMap.toMatrix_apply,show b = Module.Basis.ofEquivFun (B.frame p) from rfl,Module.Basis.ofEquivFun_repr_apply]
  change ‖B.frame p (G.gamma p w) i‖ ≤ a
  have hw : size A p (b i) = 1 := by
    rw [size_frame hh B]
    simp [b,Module.Basis.coe_ofEquivFun,Pi.single_apply,apply_ite norm,ite_pow]
  have eg : size A p (G.gamma p w) = size A p w := by
    have e : G.gamma p (G.gamma p w) = w := DFunLike.congr_fun (G.square p) w
    rw [size,size,hh,G.symmetric,e]
  have hb := ha (b i)
  rw [hw,mul_one] at hb
  refine le_trans ?_ (eg.le.trans hb)
  rw [size_frame hh B, ← Real.sqrt_sq (norm_nonneg (B.frame p (G.gamma p w) i))]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j => ‖B.frame p (G.gamma p w) j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma remainder_bound (hh : A.h = C.h) (B : LocalSpin G m r p)
    (K : Module.End ℂ (E.fiber p)) (u : ℕ → Module.End ℂ (E.fiber p))
    (hl : ∀ j < m, supertrace G p (u j) = 0)
    (t c : ℝ) (ht : 0 < t)
    (he : ∀ w, size A p ((((4 * Real.pi * t)^m : ℝ) : ℂ) • K w -
      ∑ j ∈ Finset.range (m+1), (t:ℂ)^j • u j w) ≤ c * t^(m+1) * size A p w) :
    ‖supertrace G p K - supertrace G p (u m) / ((4 * Real.pi : ℝ) : ℂ)^m‖ ≤
      (Fintype.card (Word (2*m) × Fin r) * c / (4 * Real.pi)^m) * t := by
  let U := (((4 * Real.pi * t)^m : ℝ) : ℂ) • K -
      ∑ j ∈ Finset.range (m+1), (t:ℂ)^j • u j
  have hU := supertrace_bound hh B U (c*t^(m+1)) (by
    intro w
    simpa [U,LinearMap.sum_apply] using he w)
  have htr : supertrace G p U = (((4 * Real.pi * t)^m : ℝ) : ℂ) *
      (supertrace G p K - supertrace G p (u m) / ((4 * Real.pi : ℝ) : ℂ)^m) := by
    have hz : ∑ j ∈ Finset.range m, (t:ℂ)^j * supertrace G p (u j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hl j (Finset.mem_range.mp hj),mul_zero]
    simp only [U,supertrace,mul_sub,mul_add,map_add,mul_smul_comm,Finset.mul_sum,map_sub,map_smul,map_sum,
      smul_eq_mul,Finset.sum_range_succ] at hz ⊢
    rw [hz,zero_add,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]
    have hp : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (4:ℝ)*Real.pi ≠ 0)
    field_simp
  rw [htr,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hU
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4 * Real.pi * t)^m)
  refine hU.trans_eq ?_
  field_simp
  ring

def modelDensity (s : Fin r → Bool) (x : Getzler.Forms (2*m) (Coef r)) :=
  ((-2 * Complex.I)^m * top (2*m)
    (∑ i, ∑ j, gradingMatrix s i j • NormalOperator.entry m j i x)) /
    ((4 * Real.pi : ℝ) : ℂ)^m

def matrixAt (B : LocalSpin G m r p) (U : Module.End ℂ (E.fiber p)) :=
  LinearMap.toMatrix' ((B.frame p).conj U)

lemma trace_in_frame (B : LocalSpin G m r p) (U : Module.End ℂ (E.fiber p)) :
    supertrace G p U =
      trace ((volumeMatrix (2*m) ⊗ₖ gradingMatrix B.s) * matrixAt B U) := by
  have e := B.grade.self_of_nhds
  rw [B.center] at e
  have eq : (B.frame p).conj (G.gamma p * U) =
      Matrix.toLin' ((volumeMatrix (2*m) ⊗ₖ gradingMatrix B.s) * matrixAt B U) := by
    apply LinearMap.ext
    intro v
    change B.frame p (G.gamma p (U ((B.frame p).symm v))) = _
    rw [e,Matrix.toLin'_apply,← Matrix.mulVec_mulVec,matrixAt,
      ← Matrix.toLin'_apply (LinearMap.toMatrix' _) v,Matrix.toLin'_toMatrix']
    rfl
  rw [supertrace,← LinearMap.trace_conj' _ (B.frame p),eq,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
  change (LinearMap.toMatrix' (Matrix.toLin' _)).trace = _
  rw [LinearMap.toMatrix'_toLin']

lemma model_estimate (hs : symbolTrace) (hh : A.h = C.h) (B : LocalSpin G m r p)
    (K : Module.End ℂ (E.fiber p)) (u : ℕ → Module.End ℂ (E.fiber p))
    (P : Local (2*m) (Coef r))
    (h : ∀ j ≤ m, TensorProduct.lift (Matrix.kroneckerBilinear (R := ℂ)) (P.heat j []) =
      matrixAt B (u j) ∧ Degree (2*m) (Coef r) (2*j) (P.heat j []) (P.model j []))
    (t c : ℝ) (ht : 0 < t)
    (he : ∀ w, size A p ((((4 * Real.pi * t)^m : ℝ) : ℂ) • K w -
      ∑ j ∈ Finset.range (m+1), (t:ℂ)^j • u j w) ≤ c * t^(m+1) * size A p w) :
    ‖supertrace G p K - modelDensity B.s (P.model m [])‖ ≤
      (Fintype.card (Word (2*m) × Fin r) * c / (4 * Real.pi)^m) * t := by
  have hl (j : ℕ) (hj : j < m) : supertrace G p (u j) = 0 := by
    obtain ⟨eq,d⟩ := h j hj.le
    rw [trace_in_frame B,← eq,hs _ _ _ le_rfl (d.lower (e := 2*(m:ℤ)) (by omega))]
    simp
  have bound := remainder_bound hh B K u hl t c ht he
  obtain ⟨eq,d⟩ := h m le_rfl
  rw [trace_in_frame B (u m),← eq,hs _ _ _ le_rfl d] at bound
  exact bound

section Shift

def expForm (m : ℕ) {D : Type} [Ring D] [Algebra ℂ D] (x : D) :=
  ∑ k ∈ Finset.range (m+1), ((k.factorial : ℂ)⁻¹) • x^k

private lemma exp_eq {D : Type} [Ring D] [Algebra ℂ D] [Module ℚ D]
    (x : D) (h : x^(m+1) = 0) : expForm m x = IsNilpotent.exp x := by
  rw [expForm,IsNilpotent.exp_eq_sum h]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using ratCast_smul_eq ℂ ℚ ((k.factorial : ℚ)⁻¹) (x^k)

private lemma nil_two (W : FM (2*m) r)
    (hw : ∀ i j, W i j ∈ ⋀[ℂ]^2 (Mehler.V m)) : W^(m+1) = 0 := by
  have hp (k : ℕ) (i j : Fin r) : (W^k) i j ∈
      (LinearMap.range (ExteriorAlgebra.ι ℂ (M := Mehler.V m)))^(2*k) := by
    induction k generalizing i j with
    | zero =>
      simp only [pow_zero,one_apply,mul_zero]
      split
      · exact Submodule.one_le.mp le_rfl
      · exact Submodule.zero_mem _
    | succ k ih =>
      rw [pow_succ,mul_apply,Nat.mul_succ,pow_add]
      exact Submodule.sum_mem _ fun a _ => Submodule.mul_mem_mul (ih i a) (hw a j)
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt
    (Pi.basisFun ℂ (Fin (2*m))) (Module.Basis.span_eq _) (2*(m+1)) (by simp)
  ext i j
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨_,hp (m+1) i j⟩ : ⋀[ℂ]^(2*(m+1)) (Mehler.V m)) 0)

lemma central_shift (W : FM (2*m) r) (z : Λ (2*m))
    (hw : ∀ i j, W i j ∈ ⋀[ℂ]^2 (Mehler.V m))
    (hz : z ∈ ⋀[ℂ]^2 (Mehler.V m)) (hc : z ∈ Mehler.S m) :
    expForm m (Matrix.scalar (Fin r) z + W) =
      Matrix.scalar (Fin r) (expForm m z) * expForm m W := by
  let Z := Matrix.scalar (Fin r) z
  have hZ (i j : Fin r) : Z i j ∈ ⋀[ℂ]^2 (Mehler.V m) := by
    simp only [Z,scalar_apply,diagonal_apply]
    split
    · exact hz
    · exact Submodule.zero_mem _
  have comm : Commute Z W :=
    Matrix.scalar_commute z (fun x => (Subalgebra.mem_center_iff.mp hc x).symm) W
  have e : Matrix.scalar (Fin r) (expForm m z) = expForm m Z := by
    unfold expForm Z
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_pow]
    ext i j
    simp [scalar_apply,diagonal_apply,smul_ite]
  rw [e,exp_eq _ (nil_two Z hZ),exp_eq _ (nil_two W hw),
    exp_eq _ (nil_two (Z+W) (fun i j => Submodule.add_mem _ (hZ i j) (hw i j)))]
  exact IsNilpotent.exp_add_of_commute comm ⟨_,nil_two Z hZ⟩ ⟨_,nil_two W hw⟩

end Shift

lemma twoForm_mem (f : Fin n → Fin n → ℂ) : twoForm f ∈ ⋀[ℂ]^2 (Fin n → ℂ) := by
  change twoForm f ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ (M := Fin n → ℂ))) ^ 2
  rw [sq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _)
      (LinearMap.mem_range_self _ _))

lemma twoForm_central (f : Fin n → Fin n → ℂ) (x : Λ n) : Commute x (twoForm f) := by
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    Commute.smul_right ?_ _
  induction x using ExteriorAlgebra.induction with
  | algebraMap => exact Algebra.commutes _ _
  | add _ _ a b => exact a.add_left b
  | mul _ _ a b => exact a.mul_left b
  | ι v =>
    have h (a : Fin n) : ExteriorAlgebra.ι ℂ v * wedge a = -(wedge a * ExteriorAlgebra.ι ℂ v) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    change _ * (wedge i * wedge j) = (wedge i * wedge j) * _
    rw [← mul_assoc,h,neg_mul,mul_assoc,h,mul_neg,neg_neg,mul_assoc]

def gradedTrace (s : Fin r → Bool) (W : FM n r) :=
  ∑ i, if s i then W i i else -W i i

lemma determinant_factor (s : Fin r → Bool) (W : FM (2*m) r)
    (hw : ∀ i j, W i j ∈ ⋀[ℂ]^2 (Mehler.V m))
    (l : Fin (2*m) → Fin (2*m) → ℂ) (c : ℂ) :
    gradedTrace s (expForm m (Matrix.scalar (Fin r) ((c/2) • twoForm l) + c • W)) =
      expForm m ((c/2) • twoForm l) * gradedTrace s (expForm m (c • W)) := by
  rw [central_shift (c • W) ((c/2) • twoForm l) (fun i j => Submodule.smul_mem _ c (hw i j))
    (Submodule.smul_mem _ _ (twoForm_mem l))
    (Subalgebra.mem_center_iff.mpr fun x => (twoForm_central l x).smul_right _)]
  simp [gradedTrace,scalar_apply,diagonal_mul,Finset.mul_sum,mul_ite]

def dilation (n : ℕ) (z : ℂ) : Λ n →ₐ[ℂ] Λ n :=
  ExteriorAlgebra.map (z • LinearMap.id)

lemma top_dilation (z : ℂ) (x : Λ n) :
    top n (dilation n z x) = z^n * top n x := by
  suffices (top n).comp (dilation n z).toLinearMap = z^n • top n from
    DFunLike.congr_fun this x
  apply ExteriorAlgebra.lhom_ext
  intro i
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,dilation,ExteriorAlgebra.map_apply_ιMulti,top,
    ExteriorAlgebra.liftAlternating_apply_ιMulti,LinearMap.smul_apply]
  by_cases h : i = n
  · subst i
    simpa [Function.comp_def] using (Pi.basisFun ℂ (Fin n)).det.map_smul_univ (fun _ => z) v
  · simp [h]

lemma dilation_twoForm (z : ℂ) (f : Fin n → Fin n → ℂ) :
    dilation n z (twoForm f) = z^2 • twoForm f := by
  simp only [twoForm,map_sum,map_smul,Finset.smul_sum,map_mul,wedge,dilation,
    ExteriorAlgebra.map_apply_ι,LinearMap.smul_apply,LinearMap.id_apply,
    smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring_nf

lemma normalize_top (z : ℂ) (h : z^2 = -Characteristic.normFactor) (x : Λ (2*m)) :
    (-2 * Complex.I)^m * top (2*m) x / ((4 * Real.pi : ℝ) : ℂ)^m =
      top (2*m) (dilation (2*m) z x) := by
  rw [top_dilation,pow_mul,h,mul_div_right_comm,← div_pow]
  congr 2
  unfold Characteristic.normFactor
  push_cast
  field_simp
  ring

theorem trace_short : cancellation := by
  intro m
  apply shortAux (SpinAction.volumeProps _).2 _ SpinAction.generatorSquare SpinAction.generatorAnti
  intro i
  have h : i.val < 2 * (2*m/2) := by omega
  rw [generator,ite_eq_left h]
  exact SpinAction.volumeAnti _ h

theorem trace_top : constant := fun _ => topAux (SpinAction.volumeProps _).2

theorem trace_symbol : symbolTrace :=
  symbolAux trace_short trace_top SpinAction.generatorSquare SpinAction.generatorAnti


/-- The determinant factor before curvature normalization, at time one. -/
def bareRoot (R : FM (2*m) (2*m)) : Λ (2*m) :=
  let B := (1/2 : ℂ) • R
  let S := ∑ j ∈ Finset.range (m+1), ((Nat.factorial (2*j+1) : ℂ)⁻¹) • B^(2*j)
  let d := detEven (∑ j ∈ Finset.range (m+1), (1-S)^j)
  1 + (fun y => (1/2 : ℂ) • (d - 1 - y^2))^[m] 0

lemma map_detEven (f : Λ n →ₐ[ℂ] Λ n) (R : FM n r) :
    f (detEven R) = detEven (f.mapMatrix R) := by
  simp only [detEven,map_sum,map_smul,map_list_prod,List.map_ofFn]
  rfl

private lemma map_root_iter (f : Λ n →ₐ[ℂ] Λ n) (d : Λ n) (k : ℕ) :
    f ((fun y => (1/2 : ℂ) • (d - 1 - y^2))^[k] 0) =
      (fun y => (1/2 : ℂ) • (f d - 1 - y^2))^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply',map_smul,map_sub,map_pow,map_one,ih]

lemma map_bareRoot (f : Λ (2*m) →ₐ[ℂ] Λ (2*m)) (R : FM (2*m) (2*m))
    (h : f.mapMatrix R = -Characteristic.normFactor • R) :
    f (bareRoot R) = ahat R := by
  have e : (1/2:ℂ) • (-Characteristic.normFactor • R) =
      -((Characteristic.normFactor / 2) • R) := by
    rw [smul_smul,← neg_smul]
    congr 1
    ring
  simp only [bareRoot,ahat,map_add,map_one,map_root_iter,map_detEven,map_sum,map_pow,map_sub,
    map_smul,h,e,(even_two_mul _).neg_pow]

lemma map_expForm (f : Λ n →ₐ[ℂ] Λ n) (W : FM n r) :
    f.mapMatrix (expForm m W) = expForm m (f.mapMatrix W) := by
  simp only [expForm,map_sum,map_smul,map_pow]

lemma map_gradedTrace (f : Λ n →ₐ[ℂ] Λ n) (W : FM n r) (s : Fin r → Bool) :
    f (gradedTrace s W) = gradedTrace s (f.mapMatrix W) := by
  simp only [gradedTrace,map_sum,apply_ite f,map_neg]
  rfl

def curvatureMatrix (F : Fin r → Fin r → Fin n → Fin n → ℂ) : FM n r :=
  Matrix.of fun a b => twoForm (F a b)

lemma dilation_matrix (z : ℂ) (F : Fin r → Fin r → Fin n → Fin n → ℂ) :
    (dilation n z).mapMatrix (curvatureMatrix F) = z^2 • curvatureMatrix F := by
  ext i j
  exact dilation_twoForm z (F i j)

open scoped Matrix.Norms.Elementwise
def tangentField (Q : Ball n r) (a b i j : Fin n) : ℂ :=
  ((pd i (Q.LC j) 0 a b - pd j (Q.LC i) 0 a b : ℝ) : ℂ)

def twistField (Q : Ball n r) (a b : Fin r) (i j : Fin n) : ℂ :=
  pd i (Q.W j) 0 a b - pd j (Q.W i) 0 a b

def lineField (Q : Ball n r) (i j : Fin n) : ℂ := pd i (Q.L j) 0 - pd j (Q.L i) 0

def effective (Q : Ball n r) : FM n r :=
  Matrix.scalar (Fin r) ((1/2:ℂ) • twoForm (lineField Q)) + curvatureMatrix (twistField Q)

def bareDiagonal (Q : Ball (2*m) r) (s : Fin r → Bool) : Λ (2*m) :=
  bareRoot (curvatureMatrix (tangentField Q)) * gradedTrace s (expForm m (-effective Q))

private lemma scale_effective (Q : Ball n r) (z : ℂ) (hz : z^2 = -Characteristic.normFactor) :
    (dilation n z).mapMatrix (-effective Q) =
      Matrix.scalar (Fin r) ((Characteristic.normFactor/2) • twoForm (lineField Q)) +
      Characteristic.normFactor • curvatureMatrix (twistField Q) := by
  have e (x : Λ n) : (dilation n z).mapMatrix (Matrix.scalar (Fin r) x) =
      Matrix.scalar (Fin r) (dilation n z x) := by
    ext i j
    change dilation n z (Matrix.scalar (Fin r) x i j) = _
    simp [scalar_apply,diagonal_apply,apply_ite (dilation n z)]
  have h : (1/2:ℂ) * -Characteristic.normFactor = -(Characteristic.normFactor/2) := by ring
  rw [effective,map_neg,map_add,e,dilation_matrix,map_smul,dilation_twoForm,hz,smul_smul,h,
    neg_smul,map_neg,neg_smul,← neg_add,neg_neg]

/-- Apply the supertrace and Euclidean heat factors to the diagonal polynomial
in (5). Scaling the exterior generators by a square root scales each two-form
by its square, and the determinant series is even. -/
theorem normalize_diagonal (Q : Ball (2*m) r) (s : Fin r → Bool) :
    (-2 * Complex.I)^m * top (2*m) (bareDiagonal Q s) / ((4 * Real.pi : ℝ) : ℂ)^m =
      density Q s := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-Characteristic.normFactor) (n := 2) (by decide)
  have hR := dilation_matrix z (tangentField Q)
  rw [hz] at hR
  rw [normalize_top z hz,bareDiagonal,map_mul,map_bareRoot _ _ hR,map_gradedTrace,map_expForm,
    scale_effective Q z hz,determinant_factor s (curvatureMatrix (twistField Q)) (fun i j => twoForm_mem (twistField Q i j)),
    ← mul_assoc]
  rfl


lemma curvature_sign (Q : Ball (2*m) r) (P : Local (2*m) (Coef r))
    (h : ∀ i j a b, P.R i j a b = ((Ball.curv Q.LC i j 0 b a : ℝ) : ℂ))
    (i j : Fin (2*m)) :
    NormalOperator.curvature P i j = -curvatureMatrix (tangentField Q) i j := by
  have rm (a b c d : Fin (2*m)) :
      Q.RM 0 a b c d = Ball.curv Q.LC a b 0 d c := by
    simp [Ball.RM_exp,Q.e_zero,Matrix.one_apply,ite_mul,mul_ite]
  have eq (a b : Fin (2*m)) : P.R i j a b = -tangentField Q i j a b := by
    have H := Q.regular.self_of_nhds
    rw [h,← rm,← H.pair,H.last,rm]
    simp [tangentField,Ball.curv,(Q.radialLC a).1,(Q.radialLC b).1]
  simp [NormalOperator.curvature,curvatureMatrix,twoForm,eq,neg_div,Finset.sum_neg_distrib]

lemma twoForm_upper (f : Fin n → Fin n → ℂ) (h : ∀ i j, f j i = -f i j) :
    twoForm f = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j • (wedge i * wedge j) := by
  let g (i j : Fin n) := (f i j / 2) • (wedge i * wedge j)
  have sym (i j : Fin n) : g j i = g i j := by
    have e : wedge j * wedge i = -(wedge i * wedge j) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    unfold g
    rw [h i j,e,neg_div,neg_smul,smul_neg,neg_neg]
  have eq (i : Fin n) :
      ∑ j, g i j = (∑ j ∈ Finset.univ.filter (i < ·), g i j) +
        ∑ j ∈ Finset.univ.filter (· < i), g i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·) (g i)]
    congr 1
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with e|e|e
    · simp [e,e.not_gt]
    · subst j; simp [g,wedge]
    · simp [e,e.not_gt]
  change ∑ i, ∑ j, g i j = _
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  have swap : (∑ i, ∑ j ∈ Finset.univ.filter (· < i), g i j) =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym i j]
  rw [swap,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  rw [← add_smul,add_halves]

lemma potential_entries (Q : Ball (2*m) r) (P : Local (2*m) (Coef r))
    (h : ∀ i j, P.F i j [] = Ball.curv Q.W i j 0 +
      (lineField Q i j / 2) • (1 : Coef r))
    (a b : Fin r) : NormalOperator.entry m a b P.modelPotential = effective Q a b := by
  have e (i j) : P.F i j [] a b = twistField Q a b i j +
      (if a = b then lineField Q i j / 2 else 0) := by
    simp [h,twistField,Ball.curv,(Q.radialW i).1,(Q.radialW j).1,
      Matrix.one_apply,mul_ite]
  have skew (i j) : P.F j i [] a b = -P.F i j [] a b := by
    rw [e,e]
    unfold twistField lineField
    split <;> ring
  simp only [Local.modelPotential,map_sum]
  change (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), P.F i j [] a b • (wedge i * wedge j)) = _
  rw [← twoForm_upper (fun i j => P.F i j [] a b) skew]
  by_cases he : a = b
  · subst b
    simp only [effective,curvatureMatrix,Matrix.add_apply,Matrix.of_apply,scalar_apply,
      diagonal_apply_eq,twoForm,Finset.smul_sum,smul_smul,e,ite_true]
    rw [add_comm,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← add_smul]
    congr 1
    ring
  · simp [effective,curvatureMatrix,scalar_apply,he,twoForm,e]

lemma bareRoot_neg (R : FM (2*m) (2*m)) : bareRoot (-R) = bareRoot R := by
  simp only [bareRoot,smul_neg,(even_two_mul _).neg_pow]

def modelMatrix (P : Local (2*m) (Coef r)) (j : ℕ) : FM (2*m) r :=
  Matrix.of fun a b => NormalOperator.entry m a b (P.model j [])

def modelSpatial (P : Local (2*m) (Coef r)) : FM (2*m) (2*m) :=
  Matrix.of (NormalOperator.curvature P)

def modelTwist (P : Local (2*m) (Coef r)) : FM (2*m) r :=
  Matrix.of fun a b => NormalOperator.entry m a b P.modelPotential

lemma model_trace (P : Local (2*m) (Coef r)) (s : Fin r → Bool) :
    modelDensity s (P.model m []) =
      (-2 * Complex.I)^m * top (2*m) (gradedTrace s (modelMatrix P m)) /
        ((4 * Real.pi : ℝ) : ℂ)^m := by
  simp [modelDensity,gradedTrace,modelMatrix,gradingMatrix,diagonal_apply,ite_smul]

/-- Comparison between the radial recurrence and the Mehler
polynomial. This only involves jets and exterior algebra. -/
def ModelComparison : Prop :=
  ∀ {m r : ℕ} (P : Local (2*m) (Coef r)) (i : Fin r),
    top (2*m) (modelMatrix P m i i) =
      top (2*m) (bareRoot (modelSpatial P) * expForm m (-modelTwist P) i i)

lemma identify_model (hc : ModelComparison) (Q : Ball (2*m) r) (s : Fin r → Bool)
    (P : Local (2*m) (Coef r))
    (hR : ∀ i j a b, P.R i j a b = ((Ball.curv Q.LC i j 0 b a : ℝ) : ℂ))
    (hF : ∀ i j, P.F i j [] = Ball.curv Q.W i j 0 +
      (lineField Q i j / 2) • (1 : Coef r)) :
    modelDensity s (P.model m []) = density Q s := by
  have e : modelSpatial P = -curvatureMatrix (tangentField Q) :=
    Matrix.ext (curvature_sign Q P hR)
  have f : modelTwist P = effective Q := Matrix.ext (potential_entries Q P hF)
  rw [model_trace,← normalize_diagonal]
  have g (i : Fin r) := hc P i
  simp only [e,f,bareRoot_neg] at g
  simp only [gradedTrace,bareDiagonal,Finset.mul_sum,mul_ite,mul_neg,map_sum,
    apply_ite (top (2*m)),map_neg,g]

/-- Once the transport in a radial frame is known, the constants in the
supertrace estimate depend only on dimension, rank and the kernel bound. -/
lemma transport_estimate (hc : ModelComparison) (hh : A.h = C.h) (B : LocalSpin G m r p)
    (K : Module.End ℂ (E.fiber p)) (u : ℕ → Module.End ℂ (E.fiber p))
    (v : ℕ → Getzler.X (2*m) → Total (2*m) r)
    (hv : B.Q.transport m v) (hu : ∀ j ≤ m, v j 0 = matrixAt B (u j))
    (t c : ℝ) (ht : 0 < t)
    (he : ∀ w, size A p ((((4 * Real.pi * t)^m : ℝ) : ℂ) • K w -
      ∑ j ∈ Finset.range (m+1), (t:ℂ)^j • u j w) ≤ c * t^(m+1) * size A p w) :
    ‖supertrace G p K - density B.Q B.s‖ ≤
      (Fintype.card (Word (2*m) × Fin r) * c / (4 * Real.pi)^m) * t := by
  obtain ⟨P,hR,hF,_,_,h,_⟩ := NormalOperator.rescaled B.Q
  rw [← identify_model hc B.Q B.s P hR hF]
  apply model_estimate trace_symbol hh B K u P _ t c ht he
  intro j hj
  obtain ⟨hj₁,_,hj₂⟩ := h m v hv j hj
  exact ⟨(hj₁ []).trans (hu j hj),hj₂⟩

/-- The local transport equations and the uniform remainder refer to the
same coefficients of the heat kernel. No trace conditions are imposed. -/
def RadialComparison : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
    (C : CliffordModule A.g E) (G : Grading C), A.h = C.h →
    (∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U, Heat.L A f x = dirac C (dirac C f) x) →
    ∀ {m r : ℕ}, M.dim = 2*m → ∀ B : ∀ p, LocalSpin G m r p,
    ∀ (μ : Volume A.g) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (P : Presentation A μ H) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
      IsKernel A μ P T K → C03_01.Evolution A μ P T →
      ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∀ p : M,
        ∃ (u : ℕ → Module.End ℂ (E.fiber p)) (v : ℕ → Getzler.X (2*m) → Total (2*m) r),
          (B p).Q.transport m v ∧ (∀ j ≤ m, v j 0 = matrixAt (B p) (u j)) ∧
          ∀ t ∈ Set.Ioc (0:ℝ) δ, ∀ w, size A p ((((4 * Real.pi * t)^m : ℝ) : ℂ) • K t p p w -
            ∑ j ∈ Finset.range (m+1), (t:ℂ)^j • u j w) ≤ c * t^(m+1) * size A p w

theorem uniform_of_comparisons (hm : ModelComparison) (hr : RadialComparison) :
    uniformDensity := by
  intro M E A C G hh hL m r hd B μ H _ _ _ P T K hk he
  obtain ⟨c,δ,hc,hδ,h⟩ := hr A C G hh hL hd B μ P T K hk he
  refine ⟨Fintype.card (Word (2*m) × Fin r) * c / (4 * Real.pi)^m,δ,by positivity,hδ,?_⟩
  intro t ht p
  obtain ⟨u,v,hv,hu,hb⟩ := h p
  exact transport_estimate hm hh (B p) _ u v hv hu t c ht.1 (hb t ht)

end IndexGeometry.GEO12.SupertraceDensity

namespace IndexGeometry.GEO12.SupertraceDensity.Wick
open Getzler Matrix

variable {n : ℕ} {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
abbrev Rows (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A

/-- Taylor derivatives of multiplication by the linear form with row a. -/
def insertLinear (a : Fin n → A) (u : Jet n V) (l : List (Fin n)) :=
  ∑ j : Fin l.length, a (l.get j) • u (l.eraseIdx j)

local notation "X" => insertLinear
local notation "∂" => partialJet

lemma insert_cons (a : Fin n → A) (u : Jet n V) (i : Fin n) (l : List (Fin n)) :
    X a u (i :: l) = a i • u l + X a (∂ i u) l := by
  unfold insertLinear
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp [partialJet]

lemma insert_smul (a : Fin n → A) (u : Jet n V) (c : A) :
    X a (c • u) = c • X a u := by
  funext l
  simp only [insertLinear,Pi.smul_apply,Finset.smul_sum,smul_comm c]

lemma insert_add (a : Fin n → A) (u v : Jet n V) :
    X a (u+v) = X a u + X a v := by
  funext l
  simp [insertLinear,smul_add,Finset.sum_add_distrib]

lemma insert_row_add (a b : Fin n → A) (u : Jet n V) :
    X (a+b) u = X a u + X b u := by
  funext l
  simp [insertLinear,add_smul,Finset.sum_add_distrib]

lemma insert_comm (a b : Fin n → A) (u : Jet n V) :
    X a (X b u) = X b (X a u) := by
  funext l
  induction l generalizing u with
  | nil => simp [insertLinear]
  | cons i l ih =>
    have e (c : Fin n → A) : ∂ i (X c u) = c i • u + X c (∂ i u) :=
      funext (insert_cons c u i)
    rw [insert_cons,insert_cons b,e,e,insert_add,insert_add,insert_smul,insert_smul]
    simp only [Pi.add_apply,Pi.smul_apply,ih]
    abel

/-- Gaussian jet with prescribed value at the origin. -/
def gaussian (B : Rows n A) (v : V) : Jet n V
  | [] => v
  | i::l => ∑ j : Fin l.length, B i (l.get j) • gaussian B v (l.eraseIdx j)
termination_by l => l.length
decreasing_by simp [List.length_eraseIdx, j.isLt]

lemma gradient (B : Rows n A) (v : V) (i : Fin n) :
    ∂ i (gaussian B v) = X (B i) (gaussian B v) := by
  funext l
  unfold partialJet
  unfold gaussian
  rfl

def lap (C : Rows n A) (u : Jet n V) : Jet n V :=
  ∑ j, (∂ j (∂ j u + X (C j) u) + X (C j) (∂ j u + X (C j) u))

lemma lap_formula (B C : Rows n A) (v : V) :
    lap C (gaussian B v) = (B+C).trace • gaussian B v +
      ∑ j, X ((B+C) j) (X ((B+C) j) (gaussian B v)) := by
  let u := gaussian B v
  have e (j : Fin n) : ∂ j u + X (C j) u = X ((B+C) j) u :=
    (congrArg (· + X (C j) u) (gradient B v j)).trans (insert_row_add _ _ u).symm
  change lap C u = _
  unfold lap
  rw [trace,Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have d (a : Fin n → A) : ∂ j (X a u) = a j • u + X a (X (B j) u) := by
    rw [← show ∂ j u = _ from gradient B v j]
    exact funext (insert_cons a u j)
  rw [e,d,insert_comm _ (B j),add_assoc,← insert_row_add]
  rfl

lemma insert_sum {ι : Type} (s : Finset ι) (a : Fin n → A) (u : ι → Jet n V) :
    X a (∑ i ∈ s, u i) = ∑ i ∈ s, X a (u i) := by
  funext l
  simp only [insertLinear,Finset.sum_apply,Finset.smul_sum]
  rw [Finset.sum_comm]

lemma insert_gram (M : Rows n A) (i : Fin n) (u : Jet n V) :
    X ((M.transpose * M) i) u = ∑ j, M j i • X (M j) u := by
  funext l
  simp only [insertLinear,mul_apply,transpose_apply,Finset.sum_smul,
    Finset.sum_apply,Pi.smul_apply,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

lemma lap_gradient (B C : Rows n A) (v : V) (i : Fin n) :
    ∂ i (lap C (gaussian B v)) =
      X (B i) (lap C (gaussian B v)) +
      (2:A) • X (((B+C).transpose * (B+C)) i) (gaussian B v) := by
  let M := B+C
  let u := gaussian B v
  have d (a : Fin n → A) (w : Jet n V) :
      ∂ i (X a w) = a i • w + X a (∂ i w) := funext (insert_cons a w i)
  have e (a : Fin n → A) :
      ∂ i (X a (X a u)) = X (B i) (X a (X a u)) + (2:A) • (a i • X a u) := by
    rw [d,d,show ∂ i u = _ from gradient B v i,insert_add,insert_smul,
      insert_comm a (B i),insert_comm a (B i),two_smul]
    abel
  have ds (w : Fin n → Jet n V) : ∂ i (∑ j, w j) = ∑ j, ∂ i (w j) := by
    funext l; simp [partialJet]
  rw [lap_formula,insert_add,insert_smul,insert_sum,insert_gram,Finset.smul_sum]
  change M.trace • (∂ i u) + ∂ i (∑ j, X (M j) (X (M j) u)) = _
  rw [show ∂ i u = _ from gradient B v i,ds,add_assoc,← Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => e (M j))

def evolve (C : Rows n A) (F : V →ₗ[A] V) (u : Jet n V) : Jet n V :=
  fun l => lap C u l - F (u l)

lemma evolution_rule (B C : Rows n A) (F : V →ₗ[A] V) (v : V) (i : Fin n) :
    ∂ i (evolve C F (gaussian B v)) =
      X (B i) (evolve C F (gaussian B v)) +
      (2:A) • X (((B+C).transpose * (B+C)) i) (gaussian B v) := by
  funext l
  have e := congrFun (lap_gradient B C v i) l
  simp only [evolve,partialJet,Pi.add_apply,Pi.smul_apply] at e ⊢
  rw [e,show gaussian B v (i::l) = _ from congrFun (gradient B v i) l]
  simp only [insertLinear,evolve,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]
  abel

lemma jet_induction (B C : Rows n A) (F : V →ₗ[A] V) (v : V)
    (J : ℕ → V → V → Prop)
    (base : J 0 v ((B+C).trace • v - F v))
    (sum : ∀ {k d : ℕ} (f g : Fin d → V), (∀ i, J k (f i) (g i)) → J k (∑ i, f i) (∑ i, g i))
    (step : ∀ {k x y} (i j : Fin n), J k x y → J (k+2) (B i j • x)
      (B i j • y + (2:A) • (((B+C).transpose * (B+C)) i j • x))) :
    ∀ l, J l.length (gaussian B v l) (evolve C F (gaussian B v) l) := by
  intro l
  induction l using (measure (List.length (α := Fin n))).wf.induction with
  | h l ih =>
    cases l with
    | nil =>
      simpa only [evolve,lap_formula,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,
        insertLinear,List.length_nil,Finset.univ_eq_empty,Finset.sum_empty,Finset.sum_const_zero,
        add_zero,gaussian] using base
    | cons i l =>
      rw [show gaussian B v (i::l) = _ from congrFun (gradient B v i) l,
          show evolve C F (gaussian B v) (i::l) = _ from congrFun (evolution_rule B C F v i) l]
      simp only [Pi.add_apply,Pi.smul_apply,insertLinear,Finset.smul_sum,
        ← Finset.sum_add_distrib]
      apply sum
      intro j
      have h := step i (l.get j) (ih (l.eraseIdx j) (by change (l.eraseIdx j).length < (i::l).length; simp [List.length_eraseIdx,j.isLt]))
      rw [show (l.eraseIdx j).length + 2 = (i::l).length by
        have := j.isLt; simp [List.length_eraseIdx,j.isLt]; omega] at h
      exact h

end IndexGeometry.GEO12.SupertraceDensity.Wick

namespace IndexGeometry.GEO12.SupertraceDensity
open Getzler Matrix ExteriorAlgebra

variable {n m r : ℕ}

/-- Homogeneous component, extended by zero to negative degrees. -/
def component (d : ℤ) : Λ n →ₗ[ℂ] Λ n :=
  liftAlternating fun k => if (k:ℤ) = d then ιMulti ℂ k else 0

lemma component_word (d : ℤ) {k : ℕ} (v : Fin k → (Fin n → ℂ)) :
    component d (ιMulti ℂ k v) = if (k:ℤ) = d then ιMulti ℂ k v else 0 := by
  rw [component,liftAlternating_apply_ιMulti]
  split <;> rfl

lemma component_ι (d : ℤ) (a : Fin n → ℂ) (x : Λ n) :
    component d (ι ℂ a * x) = ι ℂ a * component (d-1) x := by
  suffices (component d).comp (LinearMap.mulLeft ℂ (ι ℂ a)) =
      (LinearMap.mulLeft ℂ (ι ℂ a)).comp (component (d-1)) from DFunLike.congr_fun this x
  apply lhom_ext
  intro k
  apply AlternatingMap.ext
  intro v
  have e : ι ℂ a * ιMulti ℂ k v = ιMulti ℂ (k+1) (Fin.cons a v) := by
    rw [ιMulti_succ_apply]
    simp [Matrix.vecTail]
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply,component_word,e]
  split_ifs <;> first | exact e.symm | solve | rw [mul_zero] | omega

lemma component_two (d : ℤ) (a x : Λ n) (ha : a ∈ ⋀[ℂ]^2 (Fin n → ℂ)) :
    component d (a*x) = a * component (d-2) x := by
  change a ∈ (LinearMap.range (ι ℂ (M := Fin n → ℂ))) ^ 2 at ha
  rw [sq] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [mul_assoc,component_ι,component_ι,mul_assoc,show d-1-1=d-2 by omega]
  · intro a b ha hb
    rw [add_mul,map_add,ha,hb,add_mul]

lemma component_negative (d : ℤ) (hd : d < 0) (x : Λ n) : component d x = 0 := by
  suffices (component d : Λ n →ₗ[ℂ] Λ n) = 0 from DFunLike.congr_fun this x
  apply lhom_ext
  intro k
  apply AlternatingMap.ext
  intro v
  rw [LinearMap.compAlternatingMap_apply,component_word,ite_eq_right (by omega)]
  rfl

lemma component_dilate (k : ℕ) (z : ℂ) (x : Λ n) :
    component k (dilation n z x) = z^k • component k x := by
  suffices (component k).comp (dilation n z).toLinearMap = z^k • component k from
    DFunLike.congr_fun this x
  apply lhom_ext
  intro i
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    dilation,map_apply_ιMulti,LinearMap.smul_apply,component_word]
  by_cases h : i = k
  · subst i
    simpa [Function.comp_def] using (ιMulti ℂ k (M := Fin n → ℂ)).map_smul_univ (fun _ => z) v
  · simp [h]

lemma component_one (n : ℕ) : component 0 (1 : Λ n) = 1 := by
  simp [component,ιMulti_zero_apply]

lemma dilate_two (a : Λ n) (ha : a ∈ ⋀[ℂ]^2 (Fin n → ℂ)) (z : ℂ) :
    dilation n z a = z^2 • a := by
  change a ∈ (LinearMap.range (ι ℂ (M := Fin n → ℂ))) ^ 2 at ha
  rw [sq] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    simp [dilation,smul_smul,sq]
  · intro a b ha hb
    rw [map_add,ha,hb,smul_add]

namespace Wick
open Mehler
open scoped Matrix

/-- Exterior dilation preserves the center, also at the zero parameter. -/
lemma central_dilation (z : ℂ) (x : S m) : dilation (2*m) z x.val ∈ S m := by
  apply Subalgebra.mem_center_iff.mpr
  intro b
  by_cases h : z = 0
  · subst z
    generalize x.val = a
    change Commute b (dilation (2*m) 0 a)
    induction a using ExteriorAlgebra.induction with
    | algebraMap => rw [AlgHom.commutes]; exact (Algebra.commutes _ _).symm
    | ι => simp [dilation]
    | add _ _ h k => rw [map_add]; exact h.add_right k
    | mul _ _ h k => rw [map_mul]; exact h.mul_right k
  have e : dilation (2*m) z (dilation (2*m) z⁻¹ b) = b := by
    induction b using ExteriorAlgebra.induction with
    | algebraMap => simp
    | ι => simp [dilation,smul_smul,h]
    | add _ _ h k => rw [map_add,map_add,h,k]
    | mul _ _ h k => rw [map_mul,map_mul,h,k]
  have c : Commute (dilation (2*m) z⁻¹ b) x.val :=
    Subalgebra.mem_center_iff.mp x.property _
  simpa only [e] using (c.map (dilation (2*m) z)).eq

def dil (m : ℕ) (t : ℝ) : S m →ₐ[ℝ] S m :=
  (((dilation (2*m) t).restrictScalars ℝ).comp (S m).val).codRestrict (S m)
    (central_dilation t)

lemma dil_one (x : S m) : dil m 1 x = x := by
  apply Subtype.ext
  change dilation (2*m) (↑(1:ℝ)) x.val = x.val
  simp [dilation]

lemma dil_two (x : S m) (h : Two x) (t : ℝ) : dil m t x = t^2 • x := by
  apply Subtype.ext
  change dilation (2*m) t x.val = (t^2:ℝ) • x.val
  rw [dilate_two _ h,← Complex.ofReal_pow,Complex.coe_smul]
  rfl

lemma dil_mat (T : Mehler.Mat m r) (h : ∀ i j, Two (T i j)) (t : ℝ) :
    (dil m t).mapMatrix T = t^2 • T := Matrix.ext fun i j => dil_two _ (h i j) _

lemma dil_ratio (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    (dil m t).mapMatrix (ratio R 1) = ratio R (t^2) := by
  simp only [ratio,sinhc,map_sum,map_pow,map_sub,map_one,map_smul,dil_mat R h,smul_smul,
    show (1/2:ℝ)*t^2 = t^2/2 by ring]

lemma dil_root (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) :
    dil m t (root R 1) = root R (t^2) := by
  have e : dil m t (ratio R 1).det = (ratio R (t^2)).det := by
    rw [← dil_ratio R h t]
    exact RingHom.map_det (dil m t).toRingHom _
  unfold root
  rw [map_add,map_one]
  congr 1
  suffices ∀ k : ℕ, dil m t ((fun y : S m => (1/2:ℝ) • ((ratio R 1).det - 1 - y^2))^[k] 0) =
      (fun y : S m => (1/2:ℝ) • ((ratio R (t^2)).det - 1 - y^2))^[k] 0 from this m
  intro k
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply',map_smul,map_sub,map_one,map_pow,e,ih]

def slope (R : Spatial m) := (1/2:ℝ) • (1 - Mehler.A R 1)
def drift (R : Spatial m) := (-1/4:ℝ) • R
def gram (R : Spatial m) := (slope R + drift R)ᵀ * (slope R + drift R)

private lemma gram_calc {D : Type} [Ring D] [Algebra ℝ D] (a b : D) (h : a*b = b*a) :
    (4:ℝ) • (((1/2:ℝ) • (1-a) + (-1/4:ℝ) • (-b)) *
      ((1/2:ℝ) • (1-a) + (-1/4:ℝ) • b)) =
      1 - (2:ℝ) • a - ((1/4:ℝ) • b^2 - a^2) := by
  simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    neg_mul,one_mul,mul_one,sq,h]
  module

lemma four_gram (R : Spatial m) (hs : Rᵀ = -R) :
    (4:ℝ) • gram R = 1 - (2:ℝ) • Mehler.A R 1 -
        ((1/4:ℝ) • R^2 - Mehler.A R 1 ^ 2) := by
  have e : (Mehler.A R 1)ᵀ = Mehler.A R 1 := A_symm R hs _
  have c : Mehler.A R 1 * R = R * Mehler.A R 1 := A_commute R R 1 (.refl _)
  simp only [gram,slope,drift,transpose_add,transpose_smul,transpose_sub,transpose_one,e,hs]
  exact gram_calc _ _ c

lemma square_jet {V : Type} [AddCommGroup V] [Module ℝ V] {f : ℝ → V} {a : V}
    (h : Mehler.Jet 1 f a) : Mehler.Jet 1 (fun t : ℝ => f (t^2)) ((2:ℝ) • a) := by
  induction h with
  | term x h =>
    have p := (hasDerivAt_id' (1:ℝ)).pow 2
    norm_num at p
    have e := h.comp_of_eq (1:ℝ) (show HasDerivAt (fun t : ℝ => t^2) 2 1 from p) (by simp)
    rw [smul_smul,mul_comm]
    exact .term _ e
  | add _ _ a b => rw [smul_add]; exact a.add b

lemma dil_slope (R : Spatial m) (h : ∀ i j, Two (R i j)) (t : ℝ) (ht : 0 < t) :
    (dil m t).mapMatrix (slope R) =
      (1/2:ℝ) • (1 - t^2 • Mehler.A R (t^2)) := by
  have e : (dil m t).mapMatrix (ch R 1) = ch R (t^2) := by
    simp only [ch,map_sum,map_smul,map_pow,dil_mat R h,smul_smul,
      show (1/2:ℝ)*t^2 = t^2/2 by ring]
  simp only [slope,Mehler.A,inv_one,one_smul,map_smul,map_sub,map_one,map_mul,e,dil_ratio R h,
    smul_inv_smul₀ (by positivity : t^2 ≠ 0)]

lemma slope_jet (R : Spatial m) (h : ∀ i j, Two (R i j)) (hs : Rᵀ = -R) :
    ∃ f : ℝ → Spatial m, Mehler.Jet 1 f ((4:ℝ) • gram R) ∧
      ∀ t : ℝ, 0 < t → f t = t^2 • (dil m t).mapMatrix (slope R) := by
  have p : HasDerivAt (fun t : ℝ => t^2) 2 1 := by
    simpa [Pi.pow_def] using! (hasDerivAt_id' (1:ℝ)).pow 2
  have a := square_jet (A_jet R h (t := 1) one_pos)
  have b := (((Mehler.Jet.const 1 (1 : Spatial m)).sub (a.scale p)).scal (1/2)).scale p
  refine ⟨_,?_,fun t ht => by rw [dil_slope R h t ht]⟩
  rw [four_gram R hs]
  convert b using 1
  norm_num
  module

lemma trace_slope (R : Spatial m) (hs : Rᵀ = -R) :
    (slope R + drift R).trace =
      (m:ℝ) • (1 : S m) + (-1/2:ℝ) • (Mehler.A R 1).trace := by
  have e : R.trace = 0 := by
    have h : R.trace = -R.trace := by rw [← trace_neg,← hs,trace_transpose]
    have t : (2:ℝ) • R.trace = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp t).resolve_left (by norm_num)
  have t : (1 : Spatial m).trace = (2*(m:ℝ)) • (1:S m) := by
    rw [trace_one,Fintype.card_fin,show 2*(m:ℝ) = ((2*m:ℕ):ℝ) by push_cast; rfl, Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
  rw [trace_add,slope,drift,trace_smul,trace_smul,trace_sub,e,t]
  module

def seed (R : Spatial m) (F : Mehler.Mat m r) := root R 1 • twist F 1

def leftF (F : Mehler.Mat m r) := LinearMap.mulLeft (S m) F

lemma root_jet (R : Spatial m) (h : ∀ i j, Two (R i j)) (hs : Rᵀ = -R) :
    ∃ f : ℝ → S m, Mehler.Jet 1 f ((slope R + drift R).trace * root R 1) ∧
      ∀ t : ℝ, 0 < t → f t = root R t := by
  have p : HasDerivAt (fun t : ℝ => t^m) (m:ℝ) 1 := by
    simpa [Pi.pow_def] using! (hasDerivAt_id' (1:ℝ)).pow m
  have a := ((q_jet R h (t := 1) one_pos).scale p).scal ((4*Real.pi)^m)
  have e (t : ℝ) (ht : 0 < t) :
      (4*Real.pi)^m • (t^m • q R t) = root R t := by
    rw [q,pref,mul_pow (4*Real.pi) t,smul_smul,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  refine ⟨_,?_,e⟩
  have e1 := e 1 one_pos
  rw [one_pow,one_smul] at e1
  rw [trace_slope _ hs,← e1]
  convert a using 1
  simp only [one_pow,one_smul,add_mul,smul_mul_assoc,one_mul,mul_smul_comm]


def Scaled (k : ℕ) (a b : Mehler.Mat m r) :=
  ∃ f : ℝ → Mehler.Mat m r, Mehler.Jet 1 f ((2:ℝ) • b) ∧
    ∀ t : ℝ, 0 < t → f t = t^k • (dil m t).mapMatrix a

lemma dil_act (t : ℝ) (a : S m) (b : Mehler.Mat m r) :
    (dil m t).mapMatrix (a • b) = dil m t a • (dil m t).mapMatrix b :=
  Matrix.ext fun i j => map_mul (dil m t) a (b i j)

lemma seed_scaled (R : Spatial m) (h : ∀ i j, Two (R i j)) (hs : Rᵀ = -R)
    (F : Mehler.Mat m r) (hf : ∀ i j, Two (F i j)) :
    Scaled 0 (seed R F) ((slope R + drift R).trace • seed R F - leftF F (seed R F)) := by
  obtain ⟨f,hj,he⟩ := root_jet R h hs
  have j := square_jet (hj.act (twist_jet F hf 1))
  rw [he 1 one_pos,show -F * twist F 1 = -(F * twist F 1) from neg_mul _ _,smul_neg,mul_smul,← mul_smul_comm (root R 1) F,← sub_eq_add_neg] at j
  refine ⟨_,j,?_⟩
  intro t ht
  rw [pow_zero,one_smul,seed,dil_act,dil_root R h,he _ (by positivity)]
  simp only [twist,series,map_sum,map_smul,map_pow,dil_mat F hf,smul_smul,
    neg_one_mul]

lemma scaled_sum {k d : ℕ} (a b : Fin d → Mehler.Mat m r)
    (h : ∀ i, Scaled k (a i) (b i)) :
    Scaled k (∑ i, a i) (∑ i, b i) := by
  unfold Scaled at *
  choose f hf he using h
  rw [Finset.smul_sum]
  refine ⟨_,Mehler.Jet.sum _ (fun i _ => hf i),fun t ht => ?_⟩
  simp only [map_sum,Finset.smul_sum,fun i => he i t ht]

lemma scaled_step (R : Spatial m) (h : ∀ i j, Two (R i j)) (hs : Rᵀ = -R)
    {k : ℕ} {a b : Mehler.Mat m r} (i j : Fin (2*m)) (hJ : Scaled k a b) :
    Scaled (k+2) (slope R i j • a)
      (slope R i j • b + (2:S m) • (gram R i j • a)) := by
  obtain ⟨f,hf,ef⟩ := slope_jet R h hs
  obtain ⟨g,hg,eg⟩ := hJ
  have e : Mehler.Jet 1 (fun t => f t i j) ((4:ℝ) • gram R i j) :=
    hf.map (Matrix.entryLinearMap ℝ _ i j)
  have d := e.act hg
  have u {d : ℕ} (a : Mehler.Mat m d) : (dil m 1).mapMatrix a = a :=
    Matrix.ext fun i j => dil_one (a i j)
  rw [eg _ one_pos,ef _ one_pos,one_pow,one_pow,one_smul,one_smul,u,u] at d
  refine ⟨fun s => f s i j • g s,?_,fun t ht => ?_⟩
  · convert d using 1
    rw [smul_assoc (4:ℝ),show (4:ℝ)=2+2 by norm_num,add_smul]
    simp only [two_smul,smul_add]
    abel
  · dsimp only
    erw [ef _ ht,eg _ ht,Matrix.smul_apply,smul_assoc,smul_comm _ (t^k),smul_smul,
      mul_comm (t^2) (t^k),pow_add t k 2,dil_act]
    rfl

def gauss (R : Spatial m) (F : Mehler.Mat m r) := gaussian (slope R) (seed R F)

lemma scaled_gauss (R : Spatial m) (h : ∀ i j, Two (R i j)) (hs : Rᵀ = -R)
    (F : Mehler.Mat m r) (hf : ∀ i j, Two (F i j)) (l : List (Fin (2*m))) :
    Scaled l.length (gauss R F l) (evolve (drift R) (leftF F) (gauss R F) l) :=
  jet_induction _ _ _ _ Scaled (seed_scaled R h hs F hf)
    (fun a b => scaled_sum a b) (fun i j => scaled_step R h hs i j) l

def projectEntry (d : ℤ) (i j : Fin r) : Mehler.Mat m r →ₗ[ℝ] Λ (2*m) :=
  ((component d).restrictScalars ℝ).comp
    ((S m).val.toLinearMap.comp (Matrix.entryLinearMap ℝ _ i j))

lemma project_dil (a : Mehler.Mat m r) (i j : Fin r) (d : ℕ) (t : ℝ) :
    projectEntry d i j ((dil m t).mapMatrix a) = t^d • projectEntry d i j a := by
  change component d (dilation (2*m) t (a i j).val) = t^d • component d (a i j).val
  rw [component_dilate,← Complex.ofReal_pow,Complex.coe_smul]
  rfl

lemma scaled_component {k : ℕ} {a b : Mehler.Mat m r} (h : Scaled k a b)
    (i j : Fin r) (q : ℕ) :
    projectEntry (2*q+k) i j b = ((q:ℂ)+k) • projectEntry (2*q+k) i j a := by
  obtain ⟨f,hf,ef⟩ := h
  let d := 2*q+k
  let L : Mehler.Mat m r →ₗ[ℝ] Λ (2*m) := projectEntry d i j
  have hp : HasDerivAt (fun t : ℝ => t^(k+d)) ((k+d:ℕ):ℝ) 1 := by
    simpa [Pi.pow_def] using! (hasDerivAt_id' (1:ℝ)).pow (k+d)
  have eq : L ((2:ℝ) • b) = ((k+d:ℕ):ℝ) • L a := by
    apply (hf.map L).weak.unique
    intro l
    apply ((Mehler.Jet.term (L a) hp).weak l).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with t ht
    erw [ef t ht,map_smul,show L ((dil m t).mapMatrix a) = _ from project_dil a i j d t,
      smul_smul,pow_add t k d]
  have e : L b = ((q:ℝ)+k) • L a := by
    apply (smul_right_injective _ (two_ne_zero : (2:ℝ) ≠ 0))
    rw [map_smul] at eq
    dsimp only
    erw [eq,smul_smul]
    congr 1
    unfold d
    push_cast
    ring
  erw [← Complex.coe_smul] at e
  push_cast at e
  simpa only [L,d,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using e

lemma low_component (k : ℕ) (d : ℤ) (hd : d < 2*k) (x : S m) (hx : x ∈ J m ^ k) :
    component d x.val = 0 := by
  induction k generalizing d x with
  | zero => exact component_negative d (by omega) _
  | succ k ih =>
    rw [pow_succ'] at hx
    refine Submodule.smul_induction_on (p := fun x : S m => component d x.val = 0)
      (R := S m) (A := S m) (M := S m) (I := J m) (N := J m ^ k) hx ?_ ?_
    · intro a ha b hb
      change component d (a * b).val = 0
      induction ha using Submodule.span_induction generalizing b with
      | mem a ha =>
        change component d (a.val * b.val) = 0
        rw [component_two d _ _ (show Two a from ha),ih (d-2) (by omega) b hb,mul_zero]
      | zero => simp
      | add u v _ _ hu hv =>
        rw [add_mul,Subalgebra.coe_add,map_add,hu b hb,hv b hb,add_zero]
      | smul c u _ hu =>
        rw [smul_eq_mul,mul_comm c,mul_assoc]
        exact hu _ (Ideal.mul_mem_left _ _ hb)
    · intro u v hu hv
      rw [Subalgebra.coe_add,map_add,hu,hv,add_zero]

set_option maxHeartbeats 650000 in
lemma slope_mem (R : Spatial m) (h : ∀ i j, Two (R i j)) (i j : Fin (2*m)) :
    slope R i j ∈ J m ^ 2 := by
  let p := Ideal.Quotient.mkₐ ℝ (J m ^ 2)
  let f := p.mapMatrix (m := Fin (2*m))
  have sq0 : f (R^2) = 0 := by
    ext a b
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    erw [sq R,Matrix.mul_apply,sq]
    exact Submodule.sum_mem _ fun k _ =>
      Ideal.mul_mem_mul (Ideal.subset_span (h a k)) (Ideal.subset_span (h k b))
  have e (j : ℕ) : ((1/2:ℝ) • f R) ^ (2*(j+1)) = 0 := by
    rw [pow_mul,smul_pow,← map_pow,sq0,smul_zero,zero_pow (by omega)]
  have ec : f (ch R 1) = 1 := by
    simp only [ch,Finset.sum_range_succ',map_add,map_sum,map_smul,map_pow,e,smul_zero,Finset.sum_const_zero]
    simp
  have es : f (sinhc R 1) = 1 := by
    simp only [sinhc,Finset.sum_range_succ',map_add,map_sum,map_smul,map_pow,e,smul_zero,Finset.sum_const_zero]
    simp
  have er : f (ratio R 1) = 1 := by
    unfold ratio
    rw [Finset.sum_range_succ']
    simp [es]
  have eq : f (slope R) = 0 := by simp [slope,Mehler.A,ec,er]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun T => T i j) eq)

lemma gauss_mem (R : Spatial m) (h : ∀ i j, Two (R i j)) (F : Mehler.Mat m r)
    (l : List (Fin (2*m))) (i j : Fin r) : gauss R F l i j ∈ J m ^ l.length := by
  induction l using (measure (List.length (α := Fin (2*m)))).wf.induction with
  | h l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      unfold gauss
      rw [gaussian,Matrix.sum_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      have hlen : 2 + (l.eraseIdx a).length = (b::l).length := by
        have := a.isLt
        simp [List.length_eraseIdx,a.isLt]
        omega
      rw [← hlen,pow_add]
      exact Ideal.mul_mem_mul (slope_mem R h b (l.get a)) (ih _ (by
        change (l.eraseIdx a).length < (b::l).length
        omega))

lemma seed_zero (R : Spatial m) (h : ∀ i j, Two (R i j))
    (F : Mehler.Mat m r) (hf : ∀ i j, Two (F i j)) (i j : Fin r) :
    projectEntry 0 i j (seed R F) = if i = j then 1 else 0 := by
  have e : (dil m 0).mapMatrix (seed R F) = 1 := by
    have a := correction_zero R F
    simp [correction,quadratic,series_zero,twist] at a
    have ed : (dil m 0).mapMatrix (twist F 1) = 1 := by
      unfold twist series
      simp only [map_sum,map_smul,map_pow,dil_mat F hf,zero_pow (by decide : 2 ≠ 0),zero_smul,smul_zero]
      exact series_zero _
    rw [seed,dil_act,dil_root _ h,ed,zero_pow (by decide : 2 ≠ 0)]
    exact a
  have b := project_dil (seed R F) i j 0 0
  erw [e,pow_zero,one_smul,Nat.cast_zero] at b
  rw [← b]
  change component 0 ((1 : Mehler.Mat m r) i j).val = _
  erw [Matrix.one_apply]
  split
  · exact component_one _
  · exact map_zero _

open scoped TensorProduct in -- tensor bridge
lemma entry_tmul (a : Λ (2*m)) (b : Coef r) (i j : Fin r) :
    NormalOperator.entry m i j (a ⊗ₜ[ℂ] b) = b i j • a := rfl

open scoped TensorProduct
abbrev ExteriorMatrix (m r : ℕ) := Getzler.Forms (2*m) (Coef r)
open NormalOperator (entry)

lemma entry_mul (x y : ExteriorMatrix m r) (a b : Fin r) :
    entry m a b (x*y) = ∑ i, entry m a i x * entry m i b y := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [add_mul,map_add,hu,hv]; simp [add_mul,Finset.sum_add_distrib]
  | tmul s M =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => rw [mul_add,map_add,hu,hv]; simp [mul_add,Finset.sum_add_distrib]
    | tmul t N =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,entry_tmul,Matrix.mul_apply,
        Finset.sum_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (M a i)]

def Match (d : ℤ) (u : Getzler.Jet (2*m) (ExteriorMatrix m r))
    (v : Getzler.Jet (2*m) (Mehler.Mat m r)) :=
  ∀ l i j, entry m i j (u l) = projectEntry (d+l.length) i j (v l)

variable {d : ℤ} {u : Getzler.Jet (2*m) (ExteriorMatrix m r)}
  {v : Getzler.Jet (2*m) (Mehler.Mat m r)}

lemma Match.deriv (h : Match d u v) (i : Fin (2*m)) :
    Match (d+1) (partialJet i u) (partialJet i v) := by
  intro l a b
  simpa [partialJet,add_assoc,add_comm,add_left_comm] using h (i::l) a b

lemma Match.linear (h : Match d u v)
    (w : Getzler.Jet (2*m) (ExteriorMatrix m r)) (c : Fin (2*m) → S m)
    (h0 : w [] = 0)
    (hc : ∀ i, Two (c i))
    (hw : ∀ i, partialJet i w = constJet ((c i).val ⊗ₜ[ℂ] (1:Coef r))) :
    Match (d+1) (product w u) (insertLinear c v) := by
  intro l a b
  induction l generalizing d u v with
  | nil => simp [product,splits,h0,insertLinear]
  | cons i l ih =>
    have e : product w u (i::l) = ((c i).val ⊗ₜ[ℂ] (1:Coef r)) * u l +
        product w (partialJet i u) l := by
      have a := congrFun (product_partial w u i) l
      rw [hw,product_const] at a
      exact a
    rw [e,map_add,entry_mul,ih (h.deriv i),insert_cons,map_add]
    have t : d+1+((i::l).length:ℤ) = d+1+1+l.length := by simp; omega
    rw [t]
    congr 1
    simp only [entry_tmul,Matrix.one_apply,ite_smul,one_smul,zero_smul,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [h l a b]
    change _ = component _ ((c i).val * (v l a b).val)
    rw [component_two _ _ _ (hc i),show d+1+1+(l.length:ℤ)-2=d+l.length by omega]
    rfl

structure Coefficients (P : Local (2*m) (Coef r)) (R : Spatial m) (F : Mehler.Mat m r) : Prop where
  skew : Rᵀ = -R
  twoR : ∀ i j, Two (R i j)
  twoF : ∀ i j, Two (F i j)
  spatial : ∀ i j, (R i j).val = NormalOperator.curvature P i j
  conn : ∀ i j, P.modelConnection i [j] =
      ((-1/4 : ℂ) • (R i j).val) ⊗ₜ[ℂ] (1 : Coef r)
  potential : ∀ i j, (F i j).val = entry m i j P.modelPotential

variable {P : Local (2*m) (Coef r)} {R : Spatial m} {F : Mehler.Mat m r}

lemma Match.covariant (h : Match d u v) (hp : Coefficients P R F) (i : Fin (2*m)) :
    Match (d+1) (cov P.modelConnection i u)
      (partialJet i v + insertLinear (drift R i) v) := by
  have hc (j) : Two (drift R i j) := by
    change (-1/4:ℝ) • (R i j).val ∈ ⋀[ℂ]^2 (Mehler.V m)
    exact Submodule.smul_of_tower_mem _ _ (hp.twoR i j)
  have hw (j) : partialJet j (P.modelConnection i) =
      constJet ((drift R i j).val ⊗ₜ[ℂ] (1:Coef r)) := by
    funext l
    cases l with
    | nil =>
      change P.modelConnection i [j] = _
      rw [hp.conn,constJet]
      have eq : (-1/4:ℂ) • (R i j).val = (drift R i j).val := by
        change _ = (-1/4:ℝ) • (R i j).val
        simpa using! (Complex.coe_smul (-1/4:ℝ) (R i j).val)
      rw [eq]
    | cons k l => rfl
  intro l a b
  rw [cov,Pi.add_apply,map_add,h.deriv i l a b,h.linear _ _ rfl hc hw l a b,Pi.add_apply,map_add]

lemma Match.potential (h : Match d u v) (hp : Coefficients P R F)
    (l : List (Fin (2*m))) (a b : Fin r) :
    entry m a b (P.modelPotential * u l) =
      projectEntry (d+2+l.length) a b (leftF F (v l)) := by
  change _ = component _ ((S m).val ((F * v l) a b))
  rw [entry_mul,Matrix.mul_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hp.potential,h l j b,map_mul (S m).val]
  change _ = component _ ((F a j).val * (v l j b).val)
  rw [component_two _ _ _ (hp.twoF a j),
    show d+2+(l.length:ℤ)-2=d+l.length by omega]
  rfl

lemma Match.square (h : Match d u v) (hp : Coefficients P R F) :
    Match (d+2) (-P.H u) (evolve (drift R) (leftF F) v) := by
  intro l a b
  unfold Local.H evolve lap
  simp only [product_const,Pi.neg_apply,Pi.add_apply,Finset.sum_apply,neg_add_rev,
    neg_neg,map_add,map_neg,sub_eq_neg_add,map_sum,h.potential hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show d+2=d+1+1 by omega,← map_add]
  exact ((h.covariant hp i).covariant hp i) l a b

lemma model_match (hp : Coefficients P R F) (q : ℕ) :
    Match (2*q) (P.model q) (gauss R F) := by
  induction q with
  | zero =>
    intro l a b
    rw [Local.model]
    cases l with
    | nil =>
      simp only [constJet,gauss,gaussian,List.length_nil,Nat.cast_zero,mul_zero,zero_add]
      rw [seed_zero R hp.twoR F hp.twoF,Algebra.TensorProduct.one_def,entry_tmul]
      simp [Matrix.one_apply,ite_smul]
    | cons i l =>
      rw [constJet,map_zero]
      symm
      exact low_component _ _ (by simp) _ (gauss_mem R hp.twoR F (i::l) a b)
  | succ q ih =>
    intro l a b
    have e := ih.square hp l a b
    rw [show (2:ℤ)*q+2=2*(q+1:ℕ) by push_cast; ring] at e
    rw [Local.model,inverseEuler,map_smul,e,
      scaled_component (scaled_gauss R hp.twoR hp.skew F hp.twoF l) a b (q+1),
      inv_smul_smul₀ (by rw [← Nat.cast_add]; exact_mod_cast (by omega : q+1+l.length ≠ 0) : ((q+1:ℕ):ℂ) + l.length ≠ 0)]

lemma top_component (x : Λ n) : top n (component n x) = top n x := by
  suffices (top n).comp (component n) = top n from DFunLike.congr_fun this x
  apply lhom_ext
  intro i
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,component_word]
  by_cases h : i = n
  · simp [h]
  · simp [h,top]

lemma val_det (M : Mehler.Mat m r) :
    (S m).val M.det = detEven ((S m).val.mapMatrix M) := by
  rw [Matrix.det_apply,detEven,map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Fin.prod_ofFn]
  change (S m).val ((Equiv.Perm.sign σ : ℤ) • _) = _
  rw [map_zsmul,map_list_prod,List.map_ofFn,Int.cast_smul_eq_zsmul]
  rfl

lemma val_root_iter (d : S m) (k : ℕ) :
    (S m).val ((fun y : S m => (1/2 : ℝ) • (d-1-y^2))^[k] 0) =
      (fun y : Λ (2*m) => (1/2 : ℂ) • (d.val-1-y^2))^[k] 0 := by
  induction k with
  | zero => exact map_zero _
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    erw [map_smul (S m).val,map_sub,map_sub,map_one,map_pow,ih]
    erw [← Complex.coe_smul (1/2:ℝ)]
    push_cast
    rfl

lemma val_root (hp : Coefficients P R F) :
    (S m).val (root R 1) = bareRoot (modelSpatial P) := by
  have er : (S m).val.mapMatrix R = modelSpatial P := Matrix.ext hp.spatial
  have scale (c : ℝ) (B : FM (2*m) (2*m)) : c • B = (c:ℂ) • B := by
    ext i j
    exact (Complex.coe_smul _ _).symm
  have es : (S m).val.mapMatrix (sinhc R 1) =
      ∑ j ∈ Finset.range (m+1), ((Nat.factorial (2*j+1) : ℂ)⁻¹) •
        ((1/2:ℂ) • modelSpatial P)^(2*j) := by
    rw [sinhc,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_smul (S m).val.mapMatrix,map_pow,map_smul (S m).val.mapMatrix,er,scale (1/2:ℝ) (modelSpatial P),scale ((↑(2*j+1).factorial : ℝ)⁻¹)]
    erw [Complex.ofReal_inv ((Nat.factorial (2*j+1)):ℝ)]
    push_cast
    rfl
  rw [root,map_add,map_one,val_root_iter]
  have he : (ratio R 1).det.val = detEven ((S m).val.mapMatrix (ratio R 1)) :=
    val_det _
  rw [he]
  simp only [ratio,map_sum,map_pow,map_sub,map_one,es,bareRoot]

lemma val_twist (hp : Coefficients P R F) :
    (S m).val.mapMatrix (twist F 1) = expForm m (-modelTwist P) := by
  have ef : (S m).val.mapMatrix F = modelTwist P := Matrix.ext hp.potential
  have scale (c : ℝ) (B : FM (2*m) r) : c • B = (c:ℂ) • B := by
    ext i j
    exact (Complex.coe_smul _ _).symm
  rw [twist,series,neg_one_smul,map_sum,expForm]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_smul (S m).val.mapMatrix,map_pow,map_neg,ef,scale]
  push_cast
  rfl

lemma match_top (hp : Coefficients P R F) (i : Fin r) :
    top (2*m) (modelMatrix P m i i) =
      top (2*m) (bareRoot (modelSpatial P) * expForm m (-modelTwist P) i i) := by
  have e := model_match hp m [] i i
  rw [List.length_nil,Nat.cast_zero,add_zero,← Nat.cast_ofNat (R := ℤ) (n := 2),
    ← Nat.cast_mul,gauss,gaussian] at e
  change top (2*m) (entry m i i (P.model m [])) = _
  rw [e]
  change top (2*m) (component (2*m:ℕ) ((seed R F i i).val)) = _
  rw [top_component,← val_root hp,← val_twist hp]
  rfl

open private curvature_mem twist_mem skew linear_term from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_06

theorem model_comparison : ModelComparison := by
  intro m r P i
  let R : Spatial m := Matrix.of fun a b =>
    ⟨NormalOperator.curvature P a b, two_central _ (curvature_mem P a b)⟩
  let F : Mehler.Mat m r := Matrix.of fun a b =>
    ⟨entry m a b P.modelPotential, two_central _ (twist_mem P a b)⟩
  have hp : Coefficients P R F :=
    ⟨Matrix.ext fun a b => Subtype.ext (skew P a b),curvature_mem P,twist_mem P,
      fun _ _ => rfl,linear_term P,fun _ _ => rfl⟩
  exact match_top hp i

end Wick
end IndexGeometry.GEO12.SupertraceDensity

namespace IndexGeometry.GEO12.SupertraceDensity

theorem uniform_of_radial (h : RadialComparison) : uniformDensity :=
  uniform_of_comparisons Wick.model_comparison h

end IndexGeometry.GEO12.SupertraceDensity

namespace IndexGeometry.GEO12.SupertraceDensity

open Getzler Spin Geometry Heat Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology Kronecker

namespace Columns
variable {n r m : ℕ}
abbrev Label (n r : ℕ) := Word n × Fin r

def assemble : (Label n r → Fiber n r) →L[ℝ] Total n r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => Matrix.of fun i j => f j i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def column (j : Label n r) : Total n r →L[ℝ] Fiber n r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

lemma column_mul (j : Label n r) (M N : Total n r) :
    column j (M*N) = M.mulVec (column j N) := rfl

lemma column_smul (j : Label n r) (c : ℂ) (M : Total n r) :
    column j (c • M) = c • column j M := rfl

lemma local_action (Q : Ball n r) (f : X n → Total n r) (x : X n)
    (h : DifferentiableAt ℝ f x) (j : Label n r) :
    column j (Q.D f x) = localD Q (fun y => column j (f y)) x := by
  simp only [Ball.D,localD,map_sum,column_smul,column_mul,map_add]
  have e : ∀ i, column j (pd i f x) = pd i (fun y => column j (f y)) x :=
    fun i => (Ball.pd_map (column j) h i).symm
  simp only [e]

lemma D_congr (Q : Ball n r) {f g : X n → Total n r} (e : f =ᶠ[𝓝 0] g) :
    Q.D f =ᶠ[𝓝 0] Q.D g := by
  filter_upwards [e.eventually_nhds] with x h
  simp only [Ball.D,h.self_of_nhds,Ball.pd_eq h]

variable {M : Manifold} {E : SmoothBundle M ℂ} {A : Data E}
    {C : CliffordModule A.g E} {G : Grading C} {p : M}

abbrev Sections (E : SmoothBundle M ℂ) (n r : ℕ) := Label n r → Sec E

def pull (B : LocalSpin G m r p) (s : Sections E (2*m) r) (x : X (2*m)) :=
  assemble (fun j => B.frame (B.chart x) (s j (B.chart x)))

variable (B : LocalSpin G m r p)
  {s : Sections E (2*m) r} {U : Set M}

lemma pull_smooth (ho : IsOpen U) (hp : p ∈ U) (hs : ∀ j, E.SectionOn U (s j)) :
    ContDiffAt ℝ ∞ (pull B s) 0 :=
  assemble.contDiff.contDiffAt.comp 0
    (contDiffAt_pi.mpr fun j => (B.action U ho hp _ (hs j)).1)

lemma pull_D (ho : IsOpen U) (hp : p ∈ U) (hs : ∀ j, E.SectionOn U (s j)) :
    B.Q.D (pull B s) =ᶠ[𝓝 0] pull B (fun j => dirac C (s j)) := by
  filter_upwards [smooth_diff (pull_smooth B ho hp hs),
    eventually_all.mpr (fun j => (B.action U ho hp _ (hs j)).2)] with x hx he
  apply Matrix.ext
  intro i j
  exact congrFun ((local_action B.Q (pull B s) x hx j).trans (he j).symm) i

lemma pull_square
    (hL : ∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U,
      Heat.L A f x = dirac C (dirac C f) x)
    (ho : IsOpen U) (hp : p ∈ U) (hs : ∀ j, E.SectionOn U (s j)) :
    B.Q.D (B.Q.D (pull B s)) =ᶠ[𝓝 0] pull B (fun j => Heat.L A (s j)) := by
  have hD := fun j => Support.CompatibleDirac.diracSmooth C ho (hs j)
  refine ((D_congr B.Q (pull_D B ho hp hs)).trans
    (pull_D B (s := fun j => dirac C (s j)) ho hp hD)).trans ?_
  filter_upwards [(B.chart.continuousAt B.mem).eventually
    (ho.eventually_mem (B.center.symm ▸ hp))] with x hx
  unfold pull
  simp only [fun j => hL U ho (s j) (hs j) (B.chart x) hx]

lemma pull_center (u : Module.End ℂ (E.fiber p))
    (hs : ∀ a, s a p = u ((B.frame p).symm (Pi.single a 1))) :
    pull B s 0 = matrixAt B u := by
  unfold pull
  rw [B.center]
  ext i j
  change B.frame p (s j p) i = _
  rw [hs, matrixAt, LinearMap.toMatrix'_apply]
  rfl

lemma transport_of_columns
    (hL : ∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U,
      Heat.L A f x = dirac C (dirac C f) x)
    (s : ℕ → Sections E (2*m) r)
    (ho : IsOpen U) (hp : p ∈ U) (hs : ∀ j ≤ m, ∀ a, E.SectionOn U (s j a))
    (h0 : ∀ a, ∀ᶠ x in 𝓝 0, B.frame (B.chart x) (s 0 a (B.chart x)) =
      (B.Q.Jhalf x)⁻¹ • Pi.single a 1)
    (he : ∀ j < m, ∀ a, ∀ᶠ x in 𝓝 0,
      let w := fun y => B.Q.Jhalf y • B.frame (B.chart y) (s (j+1) a (B.chart y))
      ((j+1:ℕ):ℂ) • w x + fderiv ℝ w x x =
        -(B.Q.Jhalf x • B.frame (B.chart x) (Heat.L A (s j a) (B.chart x)))) :
    B.Q.transport m (fun j => pull B (s j)) := by
  have sm := fun j hj => pull_smooth B ho hp (hs j hj)
  refine ⟨sm,?_,?_⟩
  · filter_upwards [eventually_all.mpr h0] with x hx
    apply Matrix.ext
    intro i a
    change B.frame (B.chart x) (s 0 a (B.chart x)) i = _
    rw [hx]
    simp [Pi.single_apply, Matrix.one_apply]
  intro j hj
  let f := fun y => B.Q.Jhalf y • pull B (s (j+1)) y
  have hf : ContDiffAt ℝ ∞ f 0 := B.Q.Jhalf_smooth.smul (sm _ hj)
  filter_upwards [smooth_diff hf, pull_square B hL ho hp (hs j hj.le),
    eventually_all.mpr (he j hj)] with x hx hsq h
  rw [euler_sum,hsq]
  apply Matrix.ext
  intro i a
  have d := ((column a).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  have eq := h a
  change ((j+1:ℕ):ℂ) • column a (f x) + fderiv ℝ ((column a) ∘ f) x x = _ at eq
  rw [d] at eq
  exact congrFun eq i

end Columns
end IndexGeometry.GEO12.SupertraceDensity

namespace IndexGeometry.GEO12.SupertraceDensity.Columns
open Getzler Spin Geometry Heat Heat.Radial Heat.Radial.C0303 Filter Set
open scoped Matrix.Norms.Elementwise ContDiff Topology

open ChartComparison (euler_constant linear_sum_diff linear_sum_deriv theta_entry
  theta_entry_deriv theta_euler gauss_coframe)

variable {M : Manifold} {E : SmoothBundle M ℂ} {A : Data E}
  {C : CliffordModule A.g E} {G : Grading C} {p : M}
  {m r : ℕ} {ρ : ℝ} (N : Normal A.g ρ) (B : LocalSpin G m r p)

def weighted (s : Sec E) (x : X (2*m)) :=
  B.Q.Jhalf x • B.frame (B.chart x) (s (B.chart x))

/-- The local first-order operator comparison needed for all orders. -/
def radialIdentity : Prop :=
  ∀ s, E.SectionOn {z | tube A N z p} s → ∀ᶠ x in 𝓝 0,
    fderiv ℝ (weighted B s) x x = weighted B (radialOp A N p s) x

variable {N B}

lemma weighted_initial (hi : radialIdentity N B)
    (ho : IsOpen {z | tube A N z p}) (hp : tube A N p p)
    {s : Sec E} (hs : E.SectionOn {z | tube A N z p} s)
    (h : ∀ z, tube A N z p → radialOp A N p s z = 0) :
    ∀ᶠ x in 𝓝 0, B.frame (B.chart x) (s (B.chart x)) =
      (B.Q.Jhalf x)⁻¹ • B.frame p (s p) := by
  have hf : ContDiffAt ℝ ∞ (weighted B s) 0 :=
    B.Q.Jhalf_smooth.smul (B.action _ ho hp s hs).1
  have hc : ∀ᶠ x in 𝓝 0, weighted B s x = weighted B s 0 := by
    apply euler_constant
    filter_upwards [smooth_diff hf,hi s hs,(B.chart.continuousAt B.mem).eventually
      (ho.eventually_mem (show B.chart 0 ∈ {z | tube A N z p} by rw [B.center]; exact hp))]
      with x hx he ht
    exact ⟨hx,he.trans (by simp [weighted,h _ ht])⟩
  filter_upwards [hc,B.Q.Jhalf_smooth.continuousAt.eventually_ne
    (show B.Q.Jhalf 0 ≠ 0 by rw [B.Q.Jhalf_zero]; exact one_ne_zero)] with x hx hn
  simp only [weighted,B.Q.Jhalf_zero,one_smul] at hx
  rw [B.center] at hx
  rw [← hx, inv_smul_smul₀ hn]

lemma weighted_step (hi : radialIdentity N B)
    (ho : IsOpen {z | tube A N z p}) (hp : tube A N p p)
    {s t : Sec E} (hs : E.SectionOn {z | tube A N z p} s)
    (c : ℂ) (h : ∀ z, tube A N z p → radialOp A N p s z + c • s z = -Heat.L A t z) :
    ∀ᶠ x in 𝓝 0, c • weighted B s x + fderiv ℝ (weighted B s) x x =
      -weighted B (Heat.L A t) x := by
  filter_upwards [hi s hs,(B.chart.continuousAt B.mem).eventually
    (ho.eventually_mem (show B.chart 0 ∈ {z | tube A N z p} by rw [B.center]; exact hp))]
    with x he ht
  rw [he,add_comm]
  unfold weighted
  rw [smul_comm c,← smul_add,← map_smul,← map_add,h _ ht,map_neg,smul_neg]

section DensityDerivative
variable {n : ℕ}
open Matrix

lemma Jhalf_derivative (Q : Ball n r) :
    ∀ᶠ x in 𝓝 0, fderiv ℝ Q.Jhalf x x =
      Q.Jhalf x * ((trace (Q.e x * fderiv ℝ Q.θ x x) / 2 : ℝ) : ℂ) := by
  have hc : ContinuousAt (fun x => (Q.θ x).det) 0 := by
    exact continuous_id.matrix_det.continuousAt.comp Q.smooth.1.continuousAt
  have hp := hc.eventually (lt_mem_nhds (show 0 < (Q.θ 0).det by simp [Q.origin]))
  filter_upwards [smooth_diff Q.smooth.1,smooth_diff Q.Jhalf_smooth,Q.dual,hp]
    with x hd hj hi hx
  change 0 < (Q.θ x).det at hx
  let g := fun t : ℝ => Q.θ (t • x)
  have ht : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hentry (i j : Fin n) :
      HasDerivAt (fun t => g t i j) (fderiv ℝ Q.θ x x i j) 1 := by
    have h := (theta_entry hd i j).hasFDerivAt
    rw [← theta_entry_deriv hd i j x]
    exact h.comp_hasDerivAt_of_eq 1 ht (one_smul ℝ x).symm
  have h1 : g 1 = Q.θ x := by simp [g]
  have d := P202.Geometry.VolumeFirstVariation.sqrt_det_derivative g (fderiv ℝ Q.θ x x) 1
    hentry (h1.symm ▸ hx)
  rw [h1,Matrix.inv_eq_right_inv hi] at d
  have hg : HasDerivAt (fun t : ℝ => Q.Jhalf (t • x)) (fderiv ℝ Q.Jhalf x x) 1 :=
    hj.hasFDerivAt.comp_hasDerivAt_of_eq 1 ht (one_smul ℝ x).symm
  have e : (fun t : ℝ => Q.Jhalf (t • x)) =ᶠ[𝓝 1]
      fun t => (Real.sqrt (g t).det : ℂ) := by
    have he : ContinuousAt (fun t => (g t).det) 1 := by
      have h : ContinuousAt g 1 := hd.continuousAt.comp_of_eq ht.continuousAt (one_smul ℝ x)
      exact continuous_id.matrix_det.continuousAt.comp h
    filter_upwards [he.eventually (lt_mem_nhds (show 0 < (g 1).det by rwa [h1]))]
      with t ht
    exact congrArg (fun a => (Real.sqrt a : ℂ)) (abs_of_pos ht)
  have dc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 d
  rw [hg.unique (dc.congr_of_eventuallyEq e)]
  simp only [Ball.Jhalf,abs_of_pos hx,Complex.ofRealCLM_apply]
  push_cast
  ring

end DensityDerivative

section Contraction
variable {n : ℕ}
open Matrix
open scoped Matrix

lemma gauss_frame (Q : Ball n r) : ∀ᶠ x in 𝓝 0,
    ((Q.e x)ᵀ).mulVec x = x ∧ (Q.e x).mulVec x = x := by
  filter_upwards [gauss_coframe Q,Q.radial,Q.dual] with x hθ hr hd
  constructor
  · have he := congrArg (fun y => ((Q.e x)ᵀ).mulVec y) hθ
    simpa only [mulVec_mulVec,← transpose_mul,hd,transpose_one,one_mulVec] using he.symm
  · have he := congrArg (fun y => (Q.e x).mulVec y) hr.1
    simpa only [mulVec_mulVec,mul_eq_one_comm.mp hd,one_mulVec] using he.symm

lemma coframe_deriv (Q : Ball n r) : ∀ᶠ x in 𝓝 0, ∀ i j,
    Q.θ x i j + (((pd i Q.θ x)ᵀ).mulVec x) j = (Pi.single i 1 : X n) j := by
  filter_upwards [smooth_diff Q.smooth.1,(gauss_coframe Q).eventually_nhds] with x hd hr
  intro i j
  have e : (fun y => ∑ a, Q.θ y a j * y a) =ᶠ[𝓝 x] fun y => y j :=
    hr.mono fun y hy => congrFun hy j
  have he := congrArg (fun D : X n →L[ℝ] ℝ => D (Pi.single i 1)) e.fderiv_eq
  rw [linear_sum_deriv (fun a y => Q.θ y a j) (fun a => theta_entry hd a j),
    Finset.sum_add_distrib,(hasFDerivAt_apply j x (𝕜 := ℝ)).fderiv] at he
  simpa [theta_entry_deriv hd,Pi.single_apply,pd,mulVec,dotProduct] using! he

lemma gamma_radial (Q : Ball n r) : ∀ᶠ x in 𝓝 0, ∀ i j,
    (((Q.gamma i x)ᵀ).mulVec x) j =
      (1 - (Q.θ x + fderiv ℝ Q.θ x x)ᵀ * Q.θ x : Rotation n) i j := by
  filter_upwards [gauss_frame Q,coframe_deriv Q,theta_euler Q,Q.skew] with x hf hd ht hs
  intro i j
  rw [Ball.gamma,transpose_mul,← mulVec_mulVec,hf.1,Ball.deriv,transpose_add,
    add_mulVec,transpose_mul,← mulVec_mulVec,(hs i).1,neg_mulVec,mulVec_neg,Pi.add_apply,
    Pi.neg_apply,Matrix.sub_apply,Matrix.mul_apply]
  have e : (∑ k, (Q.θ x + fderiv ℝ Q.θ x x)ᵀ i k * Q.θ x k j) =
      Q.θ x i j + (((Q.θ x)ᵀ).mulVec ((Q.LC i x).mulVec x)) j := by
    simp only [transpose_apply, Matrix.add_apply, ht, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [e,← sub_eq_add_neg]
  have H := hd i j
  rw [show (1 : Rotation n) i j = (Pi.single i 1 : X n) j by
    simp [Matrix.one_apply,Pi.single_apply,eq_comm],← H]
  ring

lemma drift_identity (Q : Ball n r) : ∀ᶠ x in 𝓝 0,
    trace (Q.e x * (Q.e x)ᵀ) - ∑ k, Q.drift k x * x k =
      (n : ℝ) + trace (Q.e x * fderiv ℝ Q.θ x x) := by
  filter_upwards [gamma_radial Q,Q.dual] with x hg hi
  let G := Q.e x * (Q.e x)ᵀ
  let D := Q.θ x + fderiv ℝ Q.θ x x
  have h : ∑ k, Q.drift k x * x k = trace (G * (1 - Dᵀ * Q.θ x)ᵀ) := by
    simp only [Ball.drift,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    unfold trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,diag_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [transpose_apply,← Finset.mul_sum]
    exact congrArg (fun z => G i j * z) (hg i j)
  have hG : G * (Q.θ x)ᵀ = Q.e x := by
    unfold G
    rw [mul_assoc,← transpose_mul,hi,transpose_one,mul_one]
  rw [h,transpose_sub,transpose_one,transpose_mul,transpose_transpose,mul_sub,mul_one,
    ← Matrix.mul_assoc,hG,trace_sub]
  unfold D
  rw [Matrix.mul_add,mul_eq_one_comm.mp hi,trace_add,trace_one,Fintype.card_fin]
  change trace G - (trace G - _) = _
  ring
end Contraction

section Quadratic
open Matrix
open scoped Matrix
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def quad (x : X n) : ℝ := ∑ i, x i * x i / 2

lemma quad_smooth : ContDiff ℝ ∞ (@quad n) := by
  unfold quad
  fun_prop

lemma quad_pd (x : X n) (i : Fin n) : pd i quad x = x i := by
  have he : quad = fun y : X n => (∑ j, y j * y j) / 2 :=
    funext fun y => (Finset.sum_div ..).symm
  unfold pd
  rw [he]
  simp only [div_eq_inv_mul]
  rw [fderiv_const_mul (linear_sum_diff (fun j y => y j) (fun j => differentiableAt_apply j x)),
    _root_.smul_apply,linear_sum_deriv (fun j y => y j)
    (fun j => differentiableAt_apply j x)]
  simp [fun j => (hasFDerivAt_apply j x (𝕜 := ℝ)).fderiv,Pi.single_apply,
    Finset.sum_add_distrib]
  ring

lemma contract (G : Rotation n) (x : X n) (h : G.mulVec x = x)
    (hs : Gᵀ = G) (d : Fin n → ℝ) (q : ℝ) (f : V) (u : Fin n → V)
    (v : Fin n → Fin n → V) :
    -(∑ i, ∑ j, G i j • (q • v i j + x i • u j + x j • u i +
      (Pi.single i 1 : X n) j • f)) +
        (∑ i, d i • (q • u i + x i • f)) =
    q • (-(∑ i, ∑ j, G i j • v i j) + ∑ i, d i • u i) -
      ((G.trace - ∑ i, d i * x i) • f + ∑ i, x i • u i + ∑ i, x i • u i) := by
  have h1 : ∑ i, ∑ j, G i j • x j • u i = ∑ i, x i • u i := by
    simp only [smul_smul,← Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • u i) (congrFun h i)
  have h2 : ∑ i, ∑ j, G i j • x i • u j = ∑ i, x i • u i := by
    rw [Finset.sum_comm,← h1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· • x j • u i) (congrArg (fun A : Rotation n => A i j) hs)
  have h3 : ∑ i, ∑ j, G i j • (Pi.single i 1 : X n) j • f = G.trace • f := by
    simp [Matrix.trace,Pi.single_apply,ite_smul,smul_ite,Finset.sum_smul]
  simp only [smul_add,Finset.sum_add_distrib,h1,h2,h3,sub_smul,smul_neg,Finset.smul_sum,
    Finset.sum_smul,mul_smul,smul_comm q]
  abel

end Quadratic

section Product
open Matrix
open scoped Matrix
variable {n : ℕ} {Q : Ball n r} {x : X n} {f : X n → Total n r}

lemma nabla_scalar (Q : Ball n r) {u : X n → ℝ}
    (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    Q.nabla i (fun y => u y • f y) x =
      u x • Q.nabla i f x + pd i u x • f x := by
  simp only [Ball.nabla,pd,fderiv_fun_smul hu hf, _root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, mul_smul_comm,smul_add]
  abel

lemma nabla_quad (Q : Ball n r) (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ x in 𝓝 0, ∀ i j,
      Q.nabla i (Q.nabla j (fun y => quad y • f y)) x =
      quad x • Q.nabla i (Q.nabla j f) x + x i • Q.nabla j f x +
        x j • Q.nabla i f x + (Pi.single i 1 : X n) j • f x := by
  have dq := (quad_smooth (n := n)).differentiable (by simp)
  filter_upwards [Q.regular,Ball.near2 hf,(smooth_diff hf).eventually_nhds] with x hr h2 h
  intro i j
  have hj : Q.nabla j (fun y => quad y • f y) =ᶠ[𝓝 x]
      fun y => quad y • Q.nabla j f y + y j • f y := by
    filter_upwards [h] with y hy
    rw [nabla_scalar Q (dq y) hy,quad_pd]
  have dj : DifferentiableAt ℝ (Q.nabla j f) x :=
    (Ball.pd_diff h2 j).add (Ball.mat_diff (hr.dc j) h.self_of_nhds)
  have eq := Ball.pd_eq hj i
  have hi := nabla_scalar Q (dq x) dj i
  rw [quad_pd] at hi
  have hk := nabla_scalar Q (differentiableAt_apply j x) h.self_of_nhds i
  rw [show pd i (fun y : X n => y j) x = (Pi.single i 1 : X n) j by
    unfold pd; rw [(hasFDerivAt_apply j x (𝕜 := ℝ)).fderiv]; rfl] at hk
  rw [add_assoc (_ + _),← hk,← hi]
  have outer (g : X n → Total n r) : Q.nabla i g x = pd i g x + Q.conn i x * g x := rfl
  simp only [outer]
  rw [eq,hj.self_of_nhds,Ball.pd_add (f := fun y => quad y • Q.nabla j f y)
    (g := fun y => y j • f y) ((dq x).smul dj)
    ((differentiableAt_apply j x).smul h.self_of_nhds),mul_add]
  abel

lemma conn_radial (Q : Ball n r) : ∀ᶠ x in 𝓝 0, ∑ i, x i • Q.conn i x = 0 := by
  filter_upwards [Q.radial] with x hx
  simp only [Ball.conn_lin,Ball.twist_eq,smul_add,Finset.sum_add_distrib,
    ← map_smul,← map_sum,hx.2.1,hx.2.2.1,hx.2.2.2,map_zero,add_zero]

lemma nabla_radial (Q : Ball n r) (f : X n → Total n r) :
    ∀ᶠ x in 𝓝 0, ∑ i, x i • Q.nabla i f x = fderiv ℝ f x x := by
  filter_upwards [conn_radial Q] with x hx
  simp only [Ball.nabla,smul_add,Finset.sum_add_distrib,← smul_mul_assoc,
    ← Finset.sum_mul,hx,zero_mul,add_zero,euler_sum]

lemma square_quad (Q : Ball n r) (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ x in 𝓝 0, Q.D (Q.D (fun y => quad y • f y)) x =
      quad x • Q.D (Q.D f) x -
        (((n:ℝ) + trace (Q.e x * fderiv ℝ Q.θ x x)) • f x +
          fderiv ℝ f x x + fderiv ℝ f x x) := by
  filter_upwards [Q.regular,Ball.near2 hf,nabla_quad Q hf,drift_identity Q,
    nabla_radial Q f,gauss_frame Q,smooth_diff hf] with x hr h2 hn hd he hg hx
  have hc : Ball.CAR n r := Ball.liftedCAR SpinAction.generatorCAR
  have hq : ContDiffAt ℝ 2 (fun y => quad y • f y) x :=
    (quad_smooth.contDiffAt.of_le (by simp)).smul h2
  rw [hr.square hc hq,hr.square hc h2]
  have hG : (Q.e x * (Q.e x)ᵀ).mulVec x = x := by
    rw [← mulVec_mulVec,hg.1,hg.2]
  have e := contract _ x hG (by simp) (fun i => Q.drift i x) (quad x) (f x)
    (fun i => Q.nabla i f x) (fun i j => Q.nabla i (Q.nabla j f) x)
  rw [hd,he] at e
  have d := (quad_smooth (n := n)).differentiable (by simp) x
  simp only [hn,nabla_scalar Q d hx,quad_pd,Ball.inverseMetric,Complex.coe_smul,
    mul_smul_comm]
  rw [e]
  simp only [smul_add]
  abel
end Product

lemma center_tube (N : Normal A.g ρ) (p : M) : tube A N p p := by
  have hz : radius A.g p 0 = 0 := by simpa using Bounds.radius_smul A.g p 0 0
  have hm := normal_tube N (y := p) (v := 0) (hz ▸ N.pos)
  rwa [center_eq N p] at hm

/-- The commutator of the geometric heat operator with half the squared
radius contains the radial operator, including its volume correction. -/
lemma L_halfSquare (μ : Volume A.g) {s : Sec E}
    (hs : E.SectionOn {z | tube A N z p} s) {z : M} (hz : tube A N z p) :
    Heat.L A (fun y => (Gaussian.halfSquare A N p y : ℂ) • s y) z =
      (Gaussian.halfSquare A N p z : ℂ) • Heat.L A s z -
        (((M.dim:ℝ) : ℂ) • s z + radialOp A N p s z + radialOp A N p s z) := by
  obtain ⟨b,hb⟩ := frame_exists A.g p
  rw [Gaussian.L_real_scale A (Bounds.tube_open A N p) (Gaussian.halfSquare_smooth A N p) hs hz,
    Gaussian.gradient_radial N p hz, Gaussian.laplacian_halfSquare N p μ hz.1 b,
    radialOp_eq N μ p s z hz b hb]
  unfold radialFormula
  dsimp only
  push_cast
  module

lemma pull_entry (B : LocalSpin G m r p) (s : Sections E (2*m) r)
    (x : X (2*m)) (i j : Label (2*m) r) :
    pull B s x i j = B.frame (B.chart x) (s j (B.chart x)) i := rfl

private lemma cancel_radial {V : Type} [AddCommGroup V] [Module ℝ V]
    (v w u : V) (d k : ℝ) (h : d • v + u + u = (d+k) • v + w + w) :
    u = w + (k/2) • v := by
  calc
    u = (1/2:ℝ) • ((d • v + u + u) - d • v) := by module
    _ = _ := by rw [h]; module

/-- Compare the two commutators in one chart. The sections can be chosen
independently in the columns, with no regularity required in the center. -/
lemma pull_radial (B : LocalSpin G m r p) (μ : Volume A.g)
    (hL : ∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U,
      Heat.L A f x = dirac C (dirac C f) x)
    (hd : M.dim = 2*m) {s : Sections E (2*m) r}
    (hs : ∀ j, E.SectionOn {z | tube A N z p} (s j)) :
    ∀ᶠ x in 𝓝 0, pull B (fun j => radialOp A N p (s j)) x =
      fderiv ℝ (pull B s) x x +
        (Matrix.trace (B.Q.e x * fderiv ℝ B.Q.θ x x) / 2 : ℝ) • pull B s x := by
  have ho := Bounds.tube_open A N p
  have hp := center_tube N p
  let q := Gaussian.halfSquare A N p
  let g : Sections E (2*m) r := fun j y => (q y : ℂ) • s j y
  have hg : ∀ j, E.SectionOn {z | tube A N z p} (g j) := fun j =>
    Gaussian.section_scale
      (Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (Gaussian.halfSquare_smooth A N p))
      (hs j)
  have hq : ∀ᶠ x in 𝓝 0, q (B.chart x) = quad x := chart_radius A hd B N
  have eg : pull B g =ᶠ[𝓝 0] fun x => quad x • pull B s x := by
    filter_upwards [hq] with x hx
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply, pull_entry, g, map_smul, Pi.smul_apply, hx]
    exact Complex.coe_smul _ _
  have ep := (D_congr B.Q (D_congr B.Q eg)).symm.trans (pull_square B hL ho hp hg)
  have ht := (B.chart.continuousAt B.mem).eventually
    (ho.eventually_mem (show B.chart 0 ∈ {z | tube A N z p} by rw [B.center]; exact hp))
  filter_upwards [ep, square_quad B.Q (pull_smooth B ho hp hs), pull_square B hL ho hp hs,
    ht, hq] with x hprod hquad hsq hz hx
  have hl : pull B (fun j => Heat.L A (g j)) x =
      quad x • pull B (fun j => Heat.L A (s j)) x -
        ((M.dim:ℝ) • pull B s x + pull B (fun j => radialOp A N p (s j)) x +
          pull B (fun j => radialOp A N p (s j)) x) := by
    apply Matrix.ext
    intro i j
    unfold q at hx
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, pull_entry, g, q,
      L_halfSquare μ (hs j) hz, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, hx]
    simp only [Complex.coe_smul]
  rw [hquad, hsq, hl, hd, sub_right_inj] at hprod
  exact cancel_radial _ _ _ _ _ hprod.symm

/-- Multiplication by the square root of the volume density absorbs the
trace term. -/
lemma weighted_radial (B : LocalSpin G m r p) (μ : Volume A.g)
    (hL : ∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U,
      Heat.L A f x = dirac C (dirac C f) x)
    (hd : M.dim = 2*m) {s : Sections E (2*m) r}
    (hs : ∀ j, E.SectionOn {z | tube A N z p} (s j)) :
    ∀ᶠ x in 𝓝 0, fderiv ℝ (fun y => B.Q.Jhalf y • pull B s y) x x =
      B.Q.Jhalf x • pull B (fun j => radialOp A N p (s j)) x := by
  have hf := pull_smooth B (Bounds.tube_open A N p) (center_tube N p) hs
  filter_upwards [pull_radial B μ hL hd hs, Jhalf_derivative B.Q,
    smooth_diff B.Q.Jhalf_smooth, smooth_diff hf] with x he hdj hj hx
  refine (DFunLike.congr_fun (fderiv_fun_smul hj hx) x).trans ?_
  change B.Q.Jhalf x • fderiv ℝ (pull B s) x x +
    fderiv ℝ B.Q.Jhalf x x • pull B s x = _
  rw [he, hdj, mul_smul, Complex.coe_smul, smul_add]

/-- Repeating a section in each column and reading the diagonal works
also when the coefficient rank is zero. -/
theorem radial_identity (N : Normal A.g ρ) (B : LocalSpin G m r p) (μ : Volume A.g)
    (hL : ∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U,
      Heat.L A f x = dirac C (dirac C f) x)
    (hd : M.dim = 2*m) : radialIdentity N B := by
  intro s hs
  let u : Sections E (2*m) r := fun _ => s
  have hu : ∀ j, E.SectionOn {z | tube A N z p} (u j) := fun _ => hs
  let f := fun y => B.Q.Jhalf y • pull B u y
  have hf : ContDiffAt ℝ ∞ f 0 := B.Q.Jhalf_smooth.smul
    (pull_smooth B (Bounds.tube_open A N p) (center_tube N p) hu)
  filter_upwards [smooth_diff hf, weighted_radial B μ hL hd hu] with x hx he
  funext i
  have d := ((column i).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  change fderiv ℝ ((column i) ∘ f) x x i = _
  rw [d]
  change column i (fderiv ℝ f x x) i = _
  change fderiv ℝ f x x = _ at he
  rw [he]
  rfl

/-- Retain the radial equations for the very coefficients used to bound
the heat kernel. The order of truncation can vary with the estimate. -/
theorem diagonal_series (A : Data E) (μ : Volume A.g) {ρ : ℝ} (N : Normal A.g ρ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Presentation A μ H} {T : ℝ → H →L[ℂ] H} {K : Kernel E}
    (hk : IsKernel A μ P T K) (he : C03_01.Evolution A μ P T)
    (hd : M.dim = 2*m) :
    ∃ (u : ℕ → Coeff E) (c : ℝ), 0 ≤ c ∧
      (∀ j, smoothCoeff A N (u j)) ∧ (∀ y, u 0 y y = LinearMap.id) ∧
      (∀ x y, tube A N x y → ∀ w : E.fiber y,
        radialOp A N y (fun z => u 0 z y w) x = 0 ∧
        ∀ j, radialOp A N y (fun z => u (j+1) z y w) x +
          ((j+1 : ℕ) : ℂ) • u (j+1) x y w = -Heat.L A (fun z => u j z y w) x) ∧
      ∀ p, ∀ t ∈ Ioc (0:ℝ) (1/2), ∀ w, size A p
        ((((4 * Real.pi * t)^m : ℝ) : ℂ) • K t p p w -
          ∑ j ∈ Finset.range (m+1), (t:ℂ)^j • u j p p w) ≤ c * t^(m+1) * size A p w := by
  obtain ⟨χ,hχ⟩ := cutoff_exists N.pos
  have g := normalGeometry A μ N
  obtain ⟨b,hb,hs,h⟩ := leadingExists A μ N
  have hz := fun x y hxy => (h x y hxy).2
  choose next hn using transport_step N μ hs (fun x y hxy => (h x y hxy).1) hz
  let v : ℕ → {f : Coeff E // smoothCoeff A N f} := Nat.rec ⟨b,hs⟩ next
  let u := fun j => (v j).val
  have hu : ∀ j, smoothCoeff A N (u j) := fun j => (v j).property
  have ht (x y : M) (hy : tube A N x y) (w : E.fiber y) (j : ℕ) :
      radialOp A N y (fun z => u (j+1) z y w) x + ((j+1:ℕ):ℂ) • u (j+1) x y w =
        -Heat.L A (fun z => u j z y w) x := hn j (v j) x y hy w
  have hr (k : ℕ) := series_residual A N χ μ hχ k u (fun j _ => hu j)
    (fun x y hy w => ⟨hz x y hy w,fun j _ => ht x y hy w j⟩)
  obtain ⟨c,hc,hK⟩ := C03_04.uniformBound A μ N hk he g hχ hu hb
    (fun k => smooth_kernel_of_radius A N hχ k u (fun j _ => hu j) g.continuous g.square) hr m
  refine ⟨u,(4*Real.pi)^m*c,by positivity,hu,hb.1,
    fun x y hy w => ⟨hz x y hy w,ht x y hy w⟩,?_⟩
  intro p t htime w
  have Ht := C03_04.diagonalBound A N g hχ htime.1 p w (hK t htime p p w)
  have hm : (M.dim:ℝ) / 2 = m := by rw [hd]; push_cast; ring
  simpa only [hm,Real.rpow_natCast] using Ht

/-- A common normal radius for heat transport, together with the
first-order operator comparison in each local spin frame. -/
def normalComparison : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
    (C : CliffordModule A.g E) (G : Grading C), A.h = C.h →
    (∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U, Heat.L A f x = dirac C (dirac C f) x) →
    ∀ {m r : ℕ}, M.dim = 2*m → ∀ B : ∀ p, LocalSpin G m r p,
    ∀ _μ : Volume A.g, ∃ ρ, ∃ N : Normal A.g ρ, ∀ p, radialIdentity N (B p)

theorem radial_of_normal (h : normalComparison) : RadialComparison := by
  intro M E A C G hh hL m r hd B μ H _ _ _ P T K hk he
  obtain ⟨ρ,N,hi⟩ := h A C G hh hL hd B μ
  obtain ⟨u,c,hc,hs,hu,ht,hK⟩ := diagonal_series A μ N hk he hd
  refine ⟨c,1/2,hc,by norm_num,?_⟩
  intro p
  have ho := Bounds.tube_open A N p
  have hp := center_tube N p
  let w := fun a : Label (2*m) r => ((B p).frame p).symm (Pi.single a 1)
  let s : ℕ → Sections E (2*m) r := fun j a z => u j z p (w a)
  have hsec (j : ℕ) (a : Label (2*m) r) : E.SectionOn {z | tube A N z p} (s j a) :=
    Bounds.coeff_section A N (hs j) p (w a)
  refine ⟨fun j => u j p p,fun j => pull (B p) (s j),?_,
    fun j _ => pull_center (B p) _ (fun _ => rfl),hK p⟩
  refine transport_of_columns (B p) hL s ho hp (fun j _ => hsec j) ?_ ?_
  · intro a
    have e := weighted_initial (hi p) ho hp (hsec 0 a) (fun z hz => (ht z p hz (w a)).1)
    simpa only [s,hu,LinearMap.id_apply,w,LinearEquiv.apply_symm_apply] using e
  intro j _ a
  exact weighted_step (hi p) ho hp (t := s j a) (hsec (j+1) a) ((j+1:ℕ):ℂ)
    (fun z hz => (ht z p hz (w a)).2 j)

theorem uniform_of_normal (h : normalComparison) : uniformDensity :=
  uniform_of_radial (radial_of_normal h)

theorem normal_comparison : normalComparison := by
  intro M E A C G _ hL m r hd B μ
  obtain ⟨ρ,⟨N⟩⟩ := normal_exists A
  exact ⟨ρ,N,fun p => radial_identity N (B p) μ hL hd⟩

end IndexGeometry.GEO12.SupertraceDensity.Columns

namespace IndexGeometry.GEO12.SupertraceDensity

/-- The local supertrace formula with a uniform linear remainder, for a
graded twist and with the half-determinant contribution in the Spinᶜ case. -/
theorem uniform : uniformDensity := Columns.uniform_of_normal Columns.normal_comparison

open Spin Geometry Heat Filter Set
open scoped Topology
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}

/-- The heat data for a positive-dimensional compatible Dirac square. -/
def diracData (C : CliffordModule g E) (h : 1 ≤ M.dim) : Data E where
  closed := C.closed
  dim := h
  g := g
  h := C.h
  D := C.D
  metric := C.unitary
  V := (Support.CompatibleDirac.square C).choose
  smooth := fun U ho s hs => ((Support.CompatibleDirac.square C).choose_spec.2 U ho s hs).2.1
  symmetric := (Support.CompatibleDirac.square C).choose_spec.1

lemma diracData_L (C : CliffordModule g E) (h : 1 ≤ M.dim) (U : Set M) (ho : IsOpen U)
    (s : Sec E) (hs : E.SectionOn U s) (x : M) (hx : x ∈ U) :
    Heat.L (diracData C h) s x = dirac C (dirac C s) x :=
  (((Support.CompatibleDirac.square C).choose_spec.2 U ho s hs).2.2 x hx).1.symm

/-- Apply the estimate to the spectral heat kernel constructed from the
given Dirac operator and Riemannian volume. -/
theorem dirac_kernel (C : CliffordModule g E) (G : Grading C) (h : 1 ≤ M.dim)
    {m r : ℕ} (hd : M.dim = 2*m) (B : ∀ p, LocalSpin G m r p) (μ : Volume g) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (P : Presentation (diracData C h) μ H) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
      IsKernel (diracData C h) μ P T K ∧ C03_01.Evolution (diracData C h) μ P T ∧
      (∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∀ t ∈ Ioc (0:ℝ) δ, ∀ p,
        ‖supertrace G p (K t p p) - density (B p).Q (B p).s‖ ≤ c*t) ∧
      TendstoUniformly (fun t p => supertrace G p (K t p p))
        (fun p => density (B p).Q (B p).s) (𝓝[>] (0:ℝ)) := by
  obtain ⟨D⟩ := Sobolev.Scale.partition_exists C.closed E
  obtain ⟨H, n, i, cH, ⟨P⟩⟩ := C03_01.existsPresentation (diracData C h) μ
  obtain ⟨_,_,_,_,_,T,K,_,_,_,_,_,hk,he,_⟩ :=
    C03_01.spectralHeatKernel (diracData C h) μ D P
  have bound := uniform (diracData C h) C G rfl (diracData_L C h) hd B μ P T K hk he
  refine ⟨H,n,i,cH,P,T,K,hk,he,bound,Metric.tendstoUniformly_iff.mpr ?_⟩
  obtain ⟨c,δ,_,hδ,hb⟩ := bound
  have lim : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun t : ℝ => c*t) (Ioi 0) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    simpa only [mul_zero] using hc.tendsto
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT hδ, lim (gt_mem_nhds hε)] with t ht hlt p
  rw [dist_comm, dist_eq_norm]
  exact (hb t ht p).trans_lt hlt

end IndexGeometry.GEO12.SupertraceDensity
