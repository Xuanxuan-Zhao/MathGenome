import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernTransgression
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernLocalFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernPoly

noncomputable section
namespace IndexGeometry.GEO12.ChernTransgression
open Geometry Forms Characteristic ChernForms DeRhamCompare Polynomial
open scoped _root_.Manifold
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {W : SmoothBundle M ℂ} {q k r : ℕ}

theorem smoothZero : SmoothScalar (0 : ScalarForm M ℂ q) := by
  intro U _ X _
  exact contMDiffOn_const

theorem closedConstant {a : ScalarForm M ℂ q} (z : ℂ)
    (h : ∀ x v, a x v = z) : DeRham a 0 := by
  refine ⟨?_, smoothZero, ?_⟩
  · intro U _ X _
    simp only [h]
    exact contMDiffOn_const
  · intro x v
    change (0 : ℂ) = _
    symm
    apply Finset.sum_eq_zero
    intro i _
    have e : (fun y => a y (fun j => extend x (v (i.succAbove j)) y)) = fun _ => z :=
      funext fun y => h y _
    rw [e, mfderiv_const]
    exact mul_zero _

theorem zeroInvariant (a : W.Connection → ScalarForm M ℂ q) (h : ∀ D, a D = 0) :
    Invariant (E := W) a := by
  intro D _ _
  rw [h]
  refine ⟨closedConstant 0 (fun _ _ => rfl), ?_⟩
  intro D' _ _
  rw [h, sub_self]
  suffices ∀ n, Exact n (0 : ScalarForm M ℂ n) from this q
  rintro (_ | n)
  · rfl
  · exact ⟨0, closedConstant 0 (fun _ _ => rfl)⟩

theorem evaluateZero (F : Curv M r) (P : Mat r → ℂ) (x : M)
    (v : Fin (2*0) → Tangent M x) :
    evaluate F 0 (fun _ => P) x v = P 0 := by
  simp [evaluate, polarize, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply]

theorem degreeZero (P : Mat W.rank → ℂ) :
    Invariant (E := W) (fun D => evaluate (bundleMatrix D) 0 (fun _ => P)) := by
  intro D _ _
  refine ⟨closedConstant (P 0) (evaluateZero _ P), ?_⟩
  intro D' _ _
  change _ - _ = (0 : ScalarForm M ℂ (2*0))
  apply sub_eq_zero.mpr
  funext x
  ext v : 1
  rw [evaluateZero, evaluateZero]

theorem aboveDimension (h : M.dim < 2*k) (P : Mat W.rank → ℂ) :
    Invariant (E := W) (fun D => evaluate (bundleMatrix D) k (fun _ => P)) := by
  apply zeroInvariant
  intro D
  funext x
  simp [evaluate, not_le.mpr h]

theorem detCoeff (A : Mat r) :
    chernPoly k A = (JointTopology.Bundles.Chern.total A).coeff k := by
  have h : formalMatrix A = (X : Polynomial ℂ) •
      (JointTopology.Bundles.Chern.factor • A).map C := by
    ext i j : 1
    exact mul_comm (C (normFactor * A i j)) X
  unfold chernPoly JointTopology.Bundles.Chern.total
  rw [h]

theorem aboveRank (hk : W.rank < k) :
    Invariant (E := W) (fun D => chern D k) := by
  have h (A : Mat W.rank) : chernPoly k A = 0 := by
    rw [detCoeff]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (JointTopology.Bundles.Chern.laws A A).1 (by simpa using hk))
  apply zeroInvariant
  intro D
  funext x
  simp [chern, evaluate, polarize, h, MultilinearMap.mkPiRing_zero]

theorem traceCoeff (A : Mat r) :
    characterPoly k A = normFactor^k * Matrix.trace (A^k) / (k.factorial : ℂ) := by
  have h : formalMatrix A = (X : Polynomial ℂ) • (normFactor • A).map C := by
    ext i j : 1
    exact mul_comm (C (normFactor * A i j)) X
  unfold characterPoly
  rw [h, smul_pow, Matrix.trace_smul, ← C.mapMatrix_apply, ← map_pow,
    C.mapMatrix_apply, ← AddMonoidHom.map_trace, smul_pow, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, mul_comm, coeff_C_mul_X_pow]
  simp

def ConjugationInvariant (P : Mat r → ℂ) :=
  ∀ (g : (Mat r)ˣ) A, P (g.val * A * g.inv) = P A

theorem detInvariant : ConjugationInvariant (r := r) (chernPoly k) := by
  intro g A
  rw [detCoeff, detCoeff, (JointTopology.Bundles.Chern.matrix (n := r) k).2]

theorem traceInvariant : ConjugationInvariant (r := r) (characterPoly k) := by
  intro g A
  rw [traceCoeff, traceCoeff]
  have hp : (g.val * A * g.inv)^k = g.val * A^k * g.inv := Units.conj_pow g A k
  have ht : Matrix.trace (g.val * A^k * g.inv) = Matrix.trace (A^k) :=
    Matrix.trace_units_conj g (A^k)
  rw [hp, ht]

theorem polarizeInvariant {P : Mat r → ℂ} (h : ConjugationInvariant P)
    (g : (Mat r)ˣ) (A : Fin k → Mat r) :
    polarize k P (fun i => g.val * A i * g.inv) = polarize k P A := by
  unfold polarize
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul, ← Finset.mul_sum, h g]

open ChernLocalFrames

section Integration
open scoped ContDiff

def component (a : ScalarForm M ℂ q) (x : M) (v : Fin q → Tangent M x) (y : M) :=
  a y (fun i => extend x (v i) y)

lemma componentDiff {a : ScalarForm M ℂ q} (ha : SmoothScalar a) (x : M)
    (v : Fin q → Tangent M x) :
    MDifferentiableAt M.model 𝓘(ℝ,ℂ) (component a x v) x :=
  ((ha _ (isOpen_extChartAt_source x) _ (fun i => Transport.Native.extend_smooth x (v i))).contMDiffAt
    ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))).mdifferentiableAt (by simp)

def derivSum (a : ScalarForm M ℂ q) (x : M) (v : Fin (q+1) → Tangent M x) :=
  ∑ i : Fin (q+1), (-1 : ℂ)^i.val *
    mvfderiv M.model (component a x (v ∘ i.succAbove)) x (v i)

lemma derivSumAdd {a b : ScalarForm M ℂ q} (ha : SmoothScalar a) (hb : SmoothScalar b)
    (x : M) (v : Fin (q+1) → Tangent M x) :
    derivSum (a+b) x v = derivSum a x v + derivSum b x v := by
  unfold derivSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : component (a+b) x (v ∘ i.succAbove) =
      component a x (v ∘ i.succAbove) + component b x (v ∘ i.succAbove) := rfl
  rw [e, mvfderiv_add (componentDiff ha _ _) (componentDiff hb _ _),
    add_apply, mul_add]

lemma derivSumScale {a : ScalarForm M ℂ q} (ha : SmoothScalar a) (t : ℝ)
    (x : M) (v : Fin (q+1) → Tangent M x) :
    derivSum (t • a) x v = t • derivSum a x v := by
  unfold derivSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : component (t • a) x (v ∘ i.succAbove) =
      (fun _ : M => t) • component a x (v ∘ i.succAbove) := rfl
  rw [e, mvfderiv_smul mdifferentiableAt_const (componentDiff ha _ _)]
  rw [mvfderiv_const]
  simp [mul_left_comm]

def boundaries (M : Manifold) (q : ℕ) : Submodule ℝ (ScalarForm M ℂ (q+1)) where
  carrier := {a | Exact (q+1) a}
  zero_mem' := ⟨0, closedConstant 0 (fun _ _ => rfl)⟩
  add_mem' := by
    rintro a b ⟨u, hu, ha, ea⟩ ⟨w, hw, hb, eb⟩
    refine ⟨u+w, fun U ho X hX => (hu U ho X hX).add (hw U ho X hX),
      fun U ho X hX => (ha U ho X hX).add (hb U ho X hX), ?_⟩
    intro x v
    change a x v + b x v = derivSum (u+w) x v
    rw [derivSumAdd hu hw, ea, eb]
    rfl
  smul_mem' := by
    rintro t a ⟨u, hu, ha, ea⟩
    refine ⟨t • u, fun U ho X hX => (show ScalarOn M U (fun _ => t) from contMDiffOn_const).smul (hu U ho X hX),
      fun U ho X hX => (show ScalarOn M U (fun _ => t) from contMDiffOn_const).smul (ha U ho X hX), ?_⟩
    intro x v
    change t • a x v = derivSum (t • u) x v
    rw [derivSumScale hu, ea]
    rfl

/-- Apply arbitrary algebraic linear functionals annihilating exact forms.
This avoids choosing a topology on smooth sections or integrating local primitives. -/
theorem exactEndpoints (a da : ℝ → ScalarForm M ℂ (q+1))
    (hd : ∀ (L : Module.Dual ℝ (ScalarForm M ℂ (q+1))) t,
      HasDerivAt (fun s => L (a s)) (L (da t)) t)
    (he : ∀ t, Exact (q+1) (da t)) : Exact (q+1) (a 1 - a 0) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (boundaries M q) _).mp
  intro L hL
  have hz (t : ℝ) : HasDerivAt (fun s => L (a s)) 0 t := by
    have e : L (da t) = 0 := ((boundaries M q).mem_dualAnnihilator L).mp hL (da t) (he t)
    rw [← e]
    exact hd L t
  rw [map_sub, sub_eq_zero]
  exact is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv) 1 0
end Integration

def sample (x : M) (v : Fin q → Tangent M x) : ScalarForm M ℂ q →ₗ[ℝ] ℂ where
  toFun a := a x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def polynomialCurve (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ L : ℂ →ₗ[ℝ] ℝ, ∃ p : ℝ[X], p.degree < n ∧ ∀ t, L (f t) = p.eval t

def weight (n i : ℕ) : ℝ[X] := Lagrange.basis (Finset.range n) (Nat.cast : ℕ → ℝ) i

lemma interpolateCurve {n : ℕ} {f : ℝ → ℂ} (h : polynomialCurve n f) (t : ℝ) :
    f t = ∑ i ∈ Finset.range n, (weight n i).eval t • f i := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  obtain ⟨p,hp,e⟩ := h L
  have hi : Set.InjOn (Nat.cast : ℕ → ℝ) (Finset.range n) :=
    (Nat.cast_injective (R := ℝ)).injOn
  have he := Lagrange.eq_interpolate (f := p) hi (by simpa using hp)
  rw [map_sub, sub_eq_zero, e, map_sum]
  conv => lhs; rw [he, Lagrange.interpolate_apply, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, map_smul, e, smul_eq_mul, mul_comm]
  rfl

theorem weakDerivative {n : ℕ} (a da : ℝ → ScalarForm M ℂ q)
    (hp : ∀ x v, polynomialCurve n (fun t => a t x v))
    (hd : ∀ t x v, HasDerivAt (fun s => a s x v) (da t x v) t)
    (L : Module.Dual ℝ (ScalarForm M ℂ q)) (t : ℝ) :
    HasDerivAt (fun s => L (a s)) (L (da t)) t := by
  have e (s : ℝ) : a s = ∑ i ∈ Finset.range n, (weight n i).eval s • a i := by
    funext x
    ext v : 1
    change a s x v = sample x v _
    rw [map_sum]
    simp only [map_smul]
    exact interpolateCurve (hp x v) s
  have d : da t = ∑ i ∈ Finset.range n, (weight n i).derivative.eval t • a i := by
    funext x
    ext v : 1
    change da t x v = sample x v _
    apply (hd t x v).unique
    change HasDerivAt (fun s => sample x v (a s)) _ _
    conv => arg 1; ext s; rw [e s]
    simp only [map_sum, map_smul]
    exact HasDerivAt.fun_sum (fun i _ => ((weight n i).hasDerivAt t).smul_const _)
  rw [d]
  conv => arg 1; ext s; rw [e s]
  simp only [map_sum, map_smul]
  exact HasDerivAt.fun_sum (fun i _ => ((weight n i).hasDerivAt t).smul_const _)

theorem localFormula {P : Mat W.rank → ℂ} (h : ConjugationInvariant P)
    (D : W.Connection) {U : Set M} (b : ChernLocalFrames.FrameOn W U) (x : M) (hx : x ∈ U) :
    evaluate (bundleMatrix D) k (fun _ => P) x =
    evaluate (F D b) k (fun _ => P) x := by
  let g : (Mat W.rank)ˣ := ⟨change (original W x) b x, change b (original W x) x,
    inverseChange _ _ _, inverseChange _ _ _⟩
  have e (u v : Tangent M x) :
      bundleMatrix D x u v = g.val * F D b x u v * g.inv :=
    (frameLaws D b).comparison x hx u v
  simp only [evaluate, e, polarizeInvariant h]

variable {U V : Set M} (D₁ D₀ : W.Connection) (b : ChernLocalFrames.FrameOn W U) (c : ChernLocalFrames.FrameOn W V)

def delta (x : M) (u : Tangent M x) : Mat W.rank :=
  A D₁ b x u - A D₀ b x u

theorem deltaChange (x : M) (hx : x ∈ U) (hy : x ∈ V) (u : Tangent M x) :
    delta D₁ D₀ c x u = change c b x * delta D₁ D₀ b x u * change b c x := by
  unfold delta
  rw [((frameLaws D₁ b).overlap c x hx hy).2.2.1,
    ((frameLaws D₀ b).overlap c x hx hy).2.2.1, add_sub_add_right_eq_sub,
    mul_sub, sub_mul]

/-- Quadratic interpolation of curvature along the affine path from D₀ to D₁. -/
def pathF (t : ℝ) (x : M) (u v : Tangent M x) : Mat W.rank :=
  (1-t) • F D₀ b x u v + t • F D₁ b x u v +
    (t*(t-1)) • (delta D₁ D₀ b x u * delta D₁ D₀ b x v -
      delta D₁ D₀ b x v * delta D₁ D₀ b x u)

theorem pathStart : pathF D₁ D₀ b 0 = F D₀ b := by
  funext x u v
  simp [pathF]

theorem pathEnd : pathF D₁ D₀ b 1 = F D₁ b := by
  funext x u v
  simp [pathF]

theorem pathChange (t : ℝ) (x : M) (hx : x ∈ U) (hy : x ∈ V) (u v : Tangent M x) :
    pathF D₁ D₀ c t x u v =
      change c b x * pathF D₁ D₀ b t x u v * change b c x := by
  have prod (a d : Mat W.rank) :
      change c b x * a * change b c x * (change c b x * d * change b c x) =
        change c b x * (a*d) * change b c x := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (change b c x), inverseChange,
      mul_one, mul_assoc (change c b x) a d]
  unfold pathF
  rw [((frameLaws D₀ b).overlap c x hx hy).2.2.2,
    ((frameLaws D₁ b).overlap c x hx hy).2.2.2,
    deltaChange D₁ D₀ b c x hx hy, deltaChange D₁ D₀ b c x hx hy, prod, prod]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

def globalF (t : ℝ) : Curv M W.rank :=
  fun x => pathF D₁ D₀ (original W x) t x

theorem globalLocal {P : Mat W.rank → ℂ} (h : ConjugationInvariant P)
    (t : ℝ) (x : M) (hx : x ∈ U) :
    evaluate (globalF D₁ D₀ t) k (fun _ => P) x =
    evaluate (pathF D₁ D₀ b t) k (fun _ => P) x := by
  let g : (Mat W.rank)ˣ := ⟨change (original W x) b x, change b (original W x) x,
    inverseChange _ _ _, inverseChange _ _ _⟩
  have e (u v : Tangent M x) :
      globalF D₁ D₀ t x u v = g.val * pathF D₁ D₀ b t x u v * g.inv :=
    pathChange D₁ D₀ b (original W x) t x hx (W.covers x) u v
  simp only [evaluate, e, polarizeInvariant h]

def formPath (k : ℕ) (P : Mat W.rank → ℂ) (t : ℝ) : ScalarForm M ℂ (2*k) :=
  evaluate (globalF D₁ D₀ t) k (fun _ => P)

theorem formPathEnds {P : Mat W.rank → ℂ} (h : ConjugationInvariant P) :
    formPath D₁ D₀ k P 1 = evaluate (bundleMatrix D₁) k (fun _ => P) ∧
    formPath D₁ D₀ k P 0 = evaluate (bundleMatrix D₀) k (fun _ => P) := by
  constructor
  · funext x
    unfold formPath
    rw [globalLocal D₁ D₀ (original W x) h _ x (W.covers x), pathEnd,
      localFormula h D₁ (original W x) x (W.covers x)]
  · funext x
    unfold formPath
    rw [globalLocal D₁ D₀ (original W x) h _ x (W.covers x), pathStart,
      localFormula h D₀ (original W x) x (W.covers x)]

theorem pathExact {n : ℕ} (hq : 0 < q) (a da : ℝ → ScalarForm M ℂ q)
    (hp : ∀ x v, polynomialCurve n (fun t => a t x v))
    (hd : ∀ t x v, HasDerivAt (fun s => a s x v) (da t x v) t)
    (he : ∀ t, Exact q (da t)) : Exact q (a 1 - a 0) := by
  cases q with
  | zero => omega
  | succ q => exact exactEndpoints a da (weakDerivative a da hp hd) he

theorem invariantOfVariation {P : Mat W.rank → ℂ} (h : ConjugationInvariant P)
    (hc : ∀ D : W.Connection, DeRham (evaluate (bundleMatrix D) k (fun _ => P)) 0)
    (hv : ∀ D₁ D₀ : W.Connection, ∃ (n : ℕ) (da : ℝ → ScalarForm M ℂ (2*k)),
      (∀ x v, polynomialCurve n (fun t => formPath D₁ D₀ k P t x v)) ∧
      (∀ t x v, HasDerivAt (fun s => formPath D₁ D₀ k P s x v) (da t x v) t) ∧
      ∀ t, Exact (2*k) (da t)) :
    Invariant (E := W) (fun D => evaluate (bundleMatrix D) k (fun _ => P)) := by
  by_cases hz : k = 0
  · subst k
    exact degreeZero _
  intro D _ _
  refine ⟨hc D, ?_⟩
  intro D' _ _
  obtain ⟨n, da, hp, hd, he⟩ := hv D D'
  have e := pathExact (by omega) (formPath D D' k P) da hp hd he
  rw [(formPathEnds D D' h).1, (formPathEnds D D' h).2] at e
  exact e


section PolynomialPath
open private minorTensor from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernPoly

def Diagonal (k : ℕ) (P : Mat r → ℂ) :=
  ∃ T : MultilinearMap ℝ (fun _ : Fin k => Mat r) ℂ, ∀ A, T (fun _ => A) = P A

lemma detDiagonal : Diagonal (r := r) k (chernPoly k) := by
  let S := (Finset.univ : Finset (Fin r)).powersetCard k
  choose T hT using fun s : S => minorTensor s.val
    (Finset.mem_powersetCard.mp s.prop).2
  refine ⟨∑ s : S, T s, fun A => ?_⟩
  rw [detCoeff, JointTopology.Bundles.Chern.total, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  conv_rhs => rw [← Finset.sum_attach]
  simp only [_root_.sum_apply, hT, Finset.attach_eq_univ]
  rfl

lemma traceDiagonal : Diagonal (r := r) k (characterPoly k) := by
  let L : Mat r →ₗ[ℝ] ℂ :=
    (normFactor^k / (k.factorial : ℂ)) • Matrix.traceLinearMap (Fin r) ℝ ℂ
  refine ⟨L.compMultilinearMap (MultilinearMap.mkPiAlgebraFin ℝ k (Mat r)), fun A => ?_⟩
  rw [LinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply_const, traceCoeff]
  change normFactor^k / (k.factorial : ℂ) * Matrix.trace (A^k) = _
  ring

variable {n : ℕ}

lemma polynomialCurve.sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i, polynomialCurve (n+1) (f i)) :
    polynomialCurve (n+1) (fun t => ∑ i ∈ s, f i t) := by
  intro L
  choose p hp he using fun i => h i L
  refine ⟨∑ i ∈ s, p i, ?_, fun t => ?_⟩
  · apply lt_of_le_of_lt (degree_sum_le s p)
    exact (Finset.sup_lt_iff (by simp)).mpr (fun i _ => hp i)
  · simp only [map_sum, he, eval_finsetSum]

lemma polynomialCurve.map {f : ℝ → ℂ} (h : polynomialCurve n f) (L : ℂ →ₗ[ℝ] ℂ) :
    polynomialCurve n (fun t => L (f t)) := fun K => h (K.comp L)

lemma polynomialCurve.scale {f : ℝ → ℂ} (h : polynomialCurve n f) (c : ℂ) :
    polynomialCurve n (fun t => c * f t) :=
  h.map (c • LinearMap.id)

def pathWeight : Fin 3 → ℝ[X] := ![1-X, X, X*(X-1)]

lemma pathWeightBound (i : Fin 3) : (pathWeight i).natDegree ≤ 2 := by
  fin_cases i
  · exact (natDegree_sub_le _ _).trans (by simp)
  · simp [pathWeight]
  · change (X * (X-1) : ℝ[X]).natDegree ≤ 2
    exact natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_sub_le _ _) _).trans (by simp))

lemma diagonalCurve {P : Mat r → ℂ} (h : Diagonal k P) (a : Fin 3 → Mat r) :
    polynomialCurve (2*k+1) (fun t => P (∑ j, (pathWeight j).eval t • a j)) := by
  obtain ⟨T,hT⟩ := h
  simp_rw [← hT, T.map_sum (fun _ j => (pathWeight j).eval _ • a j)]
  apply polynomialCurve.sum
  intro f L
  let p : ℝ[X] := ∏ i, pathWeight (f i)
  refine ⟨p * C (L (T fun i => a (f i))), ?_, fun t => ?_⟩
  · have hp : p.natDegree ≤ 2*k := by
      apply (natDegree_prod_le _ _).trans
      exact (Finset.sum_le_sum (fun i _ => pathWeightBound (f i))).trans (by simp [mul_comm])
    apply lt_of_le_of_lt degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    exact Nat.lt_succ_of_le (natDegree_mul_le.trans (by simpa using hp))
  · dsimp only
    rw [T.map_smul_univ (fun i => (pathWeight (f i)).eval t) (fun i => a (f i)),
      map_smul, smul_eq_mul, eval_mul, eval_C]
    simp [p, eval_prod]

lemma polynomialCurve.div {f : ℝ → ℂ} (h : polynomialCurve n f) (c : ℂ) :
    polynomialCurve n (fun t => f t / c) := by
  simpa only [div_eq_mul_inv, mul_comm] using h.scale c⁻¹

lemma polynomialCurve.realScale {f : ℝ → ℂ} (h : polynomialCurve n f) (c : ℝ) :
    polynomialCurve n (fun t => c • f t) :=
  h.map (c • LinearMap.id)

lemma polarCurve {P : Mat r → ℂ} (h : Diagonal k P) (a : Fin k → Fin 3 → Mat r) :
    polynomialCurve (2*k+1) (fun t =>
      polarize k P (fun i => ∑ j, (pathWeight j).eval t • a i j)) := by
  unfold polarize
  apply polynomialCurve.div
  apply polynomialCurve.sum
  intro s
  apply polynomialCurve.scale
  have e (t : ℝ) : (∑ i ∈ s, ∑ j, (pathWeight j).eval t • a i j) =
      ∑ j, (pathWeight j).eval t • (∑ i ∈ s, a i j) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.smul_sum]
  simp_rw [e]
  exact diagonalCurve h _

lemma globalExpansion (x : M) (u v : Tangent M x) :
    ∃ a : Fin 3 → Mat W.rank, ∀ t, globalF D₁ D₀ t x u v =
      ∑ j, (pathWeight j).eval t • a j := by
  let e := original W x
  let d := delta D₁ D₀ e x
  refine ⟨![F D₀ e x u v, F D₁ e x u v, d u * d v - d v * d u], fun t => ?_⟩
  simp [globalF, pathF, Fin.sum_univ_succ, pathWeight, d, e, add_assoc]

lemma pathPolynomial {P : Mat W.rank → ℂ} (h : Diagonal k P) (x : M)
    (v : Fin (2*k) → Tangent M x) :
    polynomialCurve (2*k+1) (fun t => formPath D₁ D₀ k P t x v) := by
  by_cases hk : 2*k ≤ M.dim
  · choose a ha using globalExpansion D₁ D₀ x
    simp only [formPath, evaluate, ite_eq_left hk, MultilinearMap.alternatization_apply,
      MultilinearMap.domDomCongr_apply, _root_.sum_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiRing_apply, ha]
    apply polynomialCurve.sum
    intro σ
    have hs {f : ℝ → ℂ} (hf : polynomialCurve (2*k+1) f) :
        polynomialCurve (2*k+1) (fun t => Equiv.Perm.sign σ • f t) := by
      change polynomialCurve _ (fun t => (Equiv.Perm.sign σ : ℤ) • f t)
      exact hf.map ((Equiv.Perm.sign σ : ℤ) • LinearMap.id)
    apply hs
    apply polynomialCurve.sum
    intro j
    apply polynomialCurve.realScale
    apply polynomialCurve.div
    exact polarCurve h _
  · intro L
    exact ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun t => by simp [formPath, evaluate, hk]⟩
end PolynomialPath

/-- Remaining local differential identities in the nonvanishing degree range. -/
def Variation (W : SmoothBundle M ℂ) (k : ℕ) (P : Mat W.rank → ℂ) : Prop :=
  (∀ D : W.Connection, DeRham (evaluate (bundleMatrix D) k (fun _ => P)) 0) ∧
  ∀ D₁ D₀ : W.Connection, ∃ da : ℝ → ScalarForm M ℂ (2*k),
    (∀ t x v, HasDerivAt (fun s => formPath D₁ D₀ k P s x v) (da t x v) t) ∧
    ∀ t, Exact (2*k) (da t)

theorem reduceToVariation
    (det : ∀ (M : Manifold) (W : SmoothBundle M ℂ) (k : ℕ), 0 < k → 2*k ≤ M.dim →
      k ≤ W.rank → Variation W k (chernPoly k))
    (tr : ∀ (M : Manifold) (W : SmoothBundle M ℂ) (k : ℕ), 0 < k → 2*k ≤ M.dim →
      Variation W k (characterPoly k)) : complexInvariantType := by
  intro M W k
  rcases k.eq_zero_or_pos with hz | hk
  · subst k
    exact ⟨degreeZero _, degreeZero _⟩
  by_cases h : 2*k ≤ M.dim
  · constructor
    · by_cases hr : k ≤ W.rank
      · obtain ⟨hc, hv⟩ := det M W k hk h hr
        apply invariantOfVariation detInvariant hc
        intro D D'
        obtain ⟨da, hd, he⟩ := hv D D'
        exact ⟨_, da, pathPolynomial D D' detDiagonal, hd, he⟩
      · exact aboveRank (lt_of_not_ge hr)
    · obtain ⟨hc, hv⟩ := tr M W k hk h
      apply invariantOfVariation traceInvariant hc
      intro D D'
      obtain ⟨da, hd, he⟩ := hv D D'
      exact ⟨_, da, pathPolynomial D D' traceDiagonal, hd, he⟩
  · exact ⟨aboveDimension (lt_of_not_ge h) _, aboveDimension (lt_of_not_ge h) _⟩

section Bianchi
open Transport.Native TensorCalculus Filter Set
open scoped Topology
variable {x : M}

def Regular (U : Set M) (p : M → Mat r) : Prop :=
  ∀ i j, ScalarOn M U (fun y => p y i j)

def partialM (u : Tangent M x) (p : M → Mat r) (y : M) :=
  dm p y (extend x u y)

variable {p z : M → Mat r}

lemma Regular.partialM' (hu : IsOpen U) (hs : U ⊆ (extChartAt M.model x).source)
    (hp : Regular U p) (u : Tangent M x) : Regular U (partialM u p) :=
  fun i j => actC hu (hp i j) ((extend_smooth x u).mono hs)

lemma Regular.sub (hp : Regular U p) (hz : Regular U z) : Regular U (p-z) :=
  fun i j => (hp i j).sub (hz i j)

lemma Regular.add (hp : Regular U p) (hz : Regular U z) : Regular U (p+z) :=
  fun i j => (hp i j).add (hz i j)

lemma Regular.mul (hp : Regular U p) (hz : Regular U z) : Regular U (p*z) := by
  intro i j
  change ScalarOn M U (fun y => ∑ l, p y i l * z y l j)
  suffices ∀ s : Finset (Fin r), ScalarOn M U (fun y => ∑ l ∈ s, p y i l * z y l j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contMDiffOn_const
  | @insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    exact (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn (hp i l)).clm_apply (hz l j)).add ih

lemma partialAdd (hu : IsOpen U) (hx : x ∈ U) (hp : Regular U p) (hz : Regular U z)
    (u : Tangent M x) :
    partialM u (p+z) x = partialM u p x + partialM u z x := by
  ext i j : 1
  exact cadd (cdOf hu hx (hp i j)) (cdOf hu hx (hz i j)) _

lemma partialSub (hu : IsOpen U) (hx : x ∈ U) (hp : Regular U p) (hz : Regular U z)
    (u : Tangent M x) :
    partialM u (p-z) x = partialM u p x - partialM u z x := by
  ext i j : 1
  exact congrArg (fun l : Tangent M x →L[ℝ] ℂ => l (extend x u x))
    (mvfderiv_sub (cdOf hu hx (hp i j)) (cdOf hu hx (hz i j)))

lemma partialMul (hu : IsOpen U) (hx : x ∈ U) (hp : Regular U p) (hz : Regular U z)
    (u : Tangent M x) :
    partialM u (p*z) x = partialM u p x * z x + p x * partialM u z x := by
  ext i j : 1
  exact (prodRule p (fun y l => z y l j) (fun a b => cdOf hu hx (hp a b))
    (fun a => cdOf hu hx (hz a j)) (extend x u x) i).2

lemma partialComm (hu : IsOpen U) (hx : x ∈ U) (hs : U ⊆ (extChartAt M.model x).source)
    (hp : Regular U p) (u v : Tangent M x) :
    partialM u (partialM v p) x = partialM v (partialM u p) x := by
  ext i j : 1
  have e := commC hu hx (hp i j) ((extend_smooth x u).mono hs) ((extend_smooth x v).mono hs)
  rw [bracket_extend x u v x (hs hx)] at e
  unfold diff at e
  rw [map_zero] at e
  exact sub_eq_zero.mp e

def chartCurvature (a : Tangent M x → M → Mat r) (u v : Tangent M x) : M → Mat r :=
  partialM u (a v) - partialM v (a u) + (a u * a v - a v * a u)

def covPartial (a : Tangent M x → M → Mat r) (u : Tangent M x) (p : M → Mat r) :=
  partialM u p x + (a u x * p x - p x * a u x)

lemma bianchi (hu : IsOpen U) (hx : x ∈ U) (hs : U ⊆ (extChartAt M.model x).source)
    (a : Tangent M x → M → Mat r) (ha : ∀ v, Regular U (a v)) (u v w : Tangent M x) :
    covPartial a u (chartCurvature a v w) + covPartial a v (chartCurvature a w u) +
      covPartial a w (chartCurvature a u v) = 0 := by
  have e (i j l : Tangent M x) :
      partialM i (chartCurvature a j l) x =
        partialM i (partialM j (a l)) x - partialM i (partialM l (a j)) x +
        ((partialM i (a j) x * a l x + a j x * partialM i (a l) x) -
        (partialM i (a l) x * a j x + a l x * partialM i (a j) x)) := by
    have d (s t) := Regular.partialM' hu hs (ha s) t
    unfold chartCurvature
    rw [partialAdd hu hx ((d l j).sub (d j l)) (((ha j).mul (ha l)).sub ((ha l).mul (ha j))),
      partialSub hu hx (d l j) (d j l), partialSub hu hx ((ha j).mul (ha l)) ((ha l).mul (ha j)),
      partialMul hu hx (ha j) (ha l), partialMul hu hx (ha l) (ha j)]
  unfold covPartial
  rw [e, e, e, partialComm hu hx hs (ha w) u v, partialComm hu hx hs (ha v) u w,
    partialComm hu hx hs (ha u) v w]
  simp only [chartCurvature, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  noncomm_ring

def chartA (D : W.Connection) (e : ChernLocalFrames.FrameOn W U) (x : M)
    (u : Tangent M x) (y : M) := A D e y (extend x u y)

def affineA (t : ℝ) (x : M) (u : Tangent M x) :=
  (1-t) • chartA D₀ b x u + t • chartA D₁ b x u

lemma regularChartA (D : W.Connection) (e : ChernLocalFrames.FrameOn W U)
    (x : M) (u : Tangent M x) :
    Regular (U ∩ (extChartAt M.model x).source) (chartA D e x u) :=
  smA D e (e.opened.inter (isOpen_extChartAt_source x)) inter_subset_left
    ((extend_smooth x u).mono inter_subset_right)

lemma regularAffine (t : ℝ) (x : M) (u : Tangent M x) :
    Regular (U ∩ (extChartAt M.model x).source) (affineA D₁ D₀ b t x u) := by
  intro i j
  have c (s : ℝ) : ScalarOn M (U ∩ (extChartAt M.model x).source) (fun _ => s) :=
    contMDiffOn_const
  exact ((c (1-t)).smul (regularChartA D₀ b x u i j)).add
    ((c t).smul (regularChartA D₁ b x u i j))

lemma chartF (D : W.Connection) (e : ChernLocalFrames.FrameOn W U)
    (x : M) (u v : Tangent M x) (y : M) (hy : y ∈ U ∩ (extChartAt M.model x).source) :
    chartCurvature (chartA D e x) u v y = F D e y (extend x u y) (extend x v y) := by
  have h := exterior D e (e.opened.inter (isOpen_extChartAt_source x)) inter_subset_left hy
    ((extend_smooth x u).mono inter_subset_right) ((extend_smooth x v).mono inter_subset_right)
  have hz : A D e y 0 = 0 := by
    ext i j : 1
    exact map_zero (entryL D e y i j)
  rw [bracket_extend x u v y hy.2, hz, sub_zero] at h
  unfold F
  rw [h]
  rfl

lemma dmAffine (hu : IsOpen U) {y : M} (hy : y ∈ U) (hp : Regular U p) (hz : Regular U z)
    (s t : ℝ) (v : Tangent M y) :
    dm (s • p + t • z) y v = s • dm p y v + t • dm z y v := by
  ext i j : 1
  have h (c : ℝ) : MDifferentiableAt M.model 𝓘(ℝ,ℝ) (fun _ : M => c) y :=
    mdifferentiableAt_const
  have hf := cdOf hu hy (hp i j)
  have hg := cdOf hu hy (hz i j)
  have he := mvfderiv_add ((h s).smul hf) ((h t).smul hg)
  rw [mvfderiv_smul (h s) hf, mvfderiv_smul (h t) hg, mvfderiv_const, mvfderiv_const] at he
  simp only [ContinuousLinearMap.zero_smulRight, add_zero] at he
  exact congrArg (fun l : Tangent M y →L[ℝ] ℂ => l v) he

lemma affineCurvature (t : ℝ) (x : M) (u v : Tangent M x) (y : M)
    (hy : y ∈ U ∩ (extChartAt M.model x).source) :
    chartCurvature (affineA D₁ D₀ b t x) u v y =
      pathF D₁ D₀ b t y (extend x u y) (extend x v y) := by
  have h (i j : Tangent M x) :
      partialM i (affineA D₁ D₀ b t x j) y =
      (1-t) • partialM i (chartA D₀ b x j) y + t • partialM i (chartA D₁ b x j) y :=
    dmAffine (b.opened.inter (isOpen_extChartAt_source x)) hy (regularChartA D₀ b x j)
      (regularChartA D₁ b x j) _ _ _
  unfold pathF delta
  rw [← chartF D₀ b x u v y hy, ← chartF D₁ b x u v y hy]
  simp only [chartCurvature, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h]
  simp only [affineA, chartA, Pi.add_apply, Pi.smul_apply, add_mul, mul_add,
    sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
  module

theorem pathBianchi (t : ℝ) (x : M) (hx : x ∈ U) (u v w : Tangent M x) :
    let a := affineA D₁ D₀ b t x
    covPartial a u (chartCurvature a v w) + covPartial a v (chartCurvature a w u) +
      covPartial a w (chartCurvature a u v) = 0 :=
  bianchi (b.opened.inter (isOpen_extChartAt_source x)) ⟨hx, mem_extChartAt_source x⟩
    inter_subset_right _ (regularAffine D₁ D₀ b t x) u v w

lemma regularCurvature (t : ℝ) (x : M) (u v : Tangent M x) :
    Regular (U ∩ (extChartAt M.model x).source)
      (chartCurvature (affineA D₁ D₀ b t x) u v) := by
  have h := regularAffine D₁ D₀ b t x
  have d (i j) := Regular.partialM' (b.opened.inter (isOpen_extChartAt_source x))
    inter_subset_right (h j) i
  exact ((d u v).sub (d v u)).add (((h u).mul (h v)).sub ((h v).mul (h u)))

def chartDelta (x : M) (u : Tangent M x) := chartA D₁ b x u - chartA D₀ b x u

def velocity (t : ℝ) (x : M) (u v : Tangent M x) :=
  covPartial (affineA D₁ D₀ b t x) u (chartDelta D₁ D₀ b x v) -
  covPartial (affineA D₁ D₀ b t x) v (chartDelta D₁ D₀ b x u)

lemma velocityEq (t : ℝ) (x : M) (hx : x ∈ U) (u v : Tangent M x) :
    velocity D₁ D₀ b t x u v = F D₁ b x u v - F D₀ b x u v +
      (2*t-1) • (delta D₁ D₀ b x u * delta D₁ D₀ b x v -
      delta D₁ D₀ b x v * delta D₁ D₀ b x u) := by
  have hx' : x ∈ U ∩ (extChartAt M.model x).source := ⟨hx, mem_extChartAt_source x⟩
  have h (i j : Tangent M x) : partialM i (chartDelta D₁ D₀ b x j) x =
      partialM i (chartA D₁ b x j) x - partialM i (chartA D₀ b x j) x :=
    partialSub (b.opened.inter (isOpen_extChartAt_source x)) hx' (regularChartA D₁ b x j)
      (regularChartA D₀ b x j) i
  have e (D : W.Connection) := chartF D b x u v x hx'
  simp only [extend_self] at e
  rw [← e D₁, ← e D₀]
  simp only [velocity, covPartial, chartCurvature, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h]
  simp only [affineA, chartDelta, chartA, delta, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, extend_self, add_mul, mul_add, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
  module

lemma pathFDerivative (t : ℝ) (x : M) (hx : x ∈ U) (u v : Tangent M x)
    (i j : Fin W.rank) :
    HasDerivAt (fun s => pathF D₁ D₀ b s x u v i j) (velocity D₁ D₀ b t x u v i j) t := by
  let p := delta D₁ D₀ b x u * delta D₁ D₀ b x v - delta D₁ D₀ b x v * delta D₁ D₀ b x u
  have e := hasDerivAt_id' t
  have h := (((e.const_sub 1).smul_const (F D₀ b x u v i j)).add
    (e.smul_const (F D₁ b x u v i j))).add ((e.mul (e.sub_const 1)).smul_const (p i j))
  rw [velocityEq D₁ D₀ b t x hx]
  convert h using 1 <;> try rfl
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, p, neg_smul, one_smul]
  module
end Bianchi

end IndexGeometry.GEO12.ChernTransgression

namespace IndexGeometry.GEO12.ChernTransgression
open Geometry Forms Characteristic ChernForms DeRhamCompare Polynomial
open scoped _root_.Manifold
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {W : SmoothBundle M ℂ} {q k r : ℕ}

section Alternation
open Equiv Finset
variable {V E : Type} [AddCommGroup E] [Module ℝ E]

def altSum (f : (Fin q → V) → ℂ) (v : Fin q → V) :=
  ∑ σ : Perm (Fin q), ((Perm.sign σ : ℤ) : ℂ) * f (v ∘ σ)

lemma altSumPerm (f : (Fin q → V) → ℂ) (v : Fin q → V) (π : Perm (Fin q))
    (h : Perm.sign π = 1) :
    altSum (fun w => f (w ∘ π)) v = altSum f v := by
  unfold altSum
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight π)]
  simp only [show ∀ σ, (Equiv.mulRight π) σ = σ * π from fun _ => rfl, map_mul, h, mul_one]
  rfl

lemma altSumCycle (f : (Fin q → V) → ℂ) (v : Fin q → V) (π : Perm (Fin q))
    (h : Perm.sign π = 1) (e : ∀ w, f w + f (w ∘ π) + f ((w ∘ π) ∘ π) = 0) :
    altSum f v = 0 := by
  have he : altSum f v + altSum (fun w => f (w ∘ π)) v +
      altSum (fun w => f ((w ∘ π) ∘ π)) v = 0 := by
    unfold altSum
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun σ _ => by rw [← mul_add, ← mul_add, e, mul_zero]
  rw [altSumPerm (fun w => f (w ∘ π)) v π h, altSumPerm f v π h] at he
  linear_combination he / 3

def dAlt (f : V → (Fin q → V) → ℂ) (v : Fin (q+1) → V) :=
  ∑ i : Fin (q+1), (-1 : ℂ)^i.val * altSum (f (v i)) (v ∘ i.succAbove)

lemma dAlt_eq (hq : 0 < q) (f : V → (Fin q → V) → ℂ) (v : Fin (q+1) → V) :
    dAlt f v = altSum (fun w => f (w 0) (w ∘ Fin.succ)) v := by
  cases q with
  | zero => omega
  | succ n =>
    unfold dAlt altSum
    rw [← Perm.decomposeFin'.symm.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro σ _
    simp only [Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, mul_assoc]
    rfl

def evenSlot (i : Fin k) : Fin (2*k) := ⟨2*i.val, by omega⟩
def oddSlot (i : Fin k) : Fin (2*k) := ⟨2*i.val+1, by omega⟩

def pairs (B : V → V → E) (w : Fin (2*k) → V) (i : Fin k) :=
  B (w (evenSlot i)) (w (oddSlot i))

def differentiated (T : MultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (B : V → V → E) (G : V → V → V → E) (a : V) (w : Fin (2*k) → V) :=
  ∑ i : Fin k, T (Function.update (pairs B w) i (pairs (G a) w i))

lemma cyclicSlot (T : MultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (B : V → V → E) (G : V → V → V → E)
    (h : ∀ a b c, G a b c + G b c a + G c a b = 0)
    (i : Fin k) (v : Fin (2*k+1) → V) :
    altSum (fun w => T (Function.update (pairs B (w ∘ Fin.succ)) i
      (pairs (G (w 0)) (w ∘ Fin.succ) i))) v = 0 := by
  let b := (evenSlot i).succ
  let c := (oddSlot i).succ
  have hbc : b ≠ c := by simp [b,c, evenSlot, oddSlot, Fin.ext_iff]
  let π := swap 0 b * swap b c
  have hs : Perm.sign π = 1 := by
    simp [π, Perm.sign_swap hbc, Perm.sign_swap (show 0 ≠ b from (Fin.succ_ne_zero _).symm)]
  apply altSumCycle _ v π hs
  intro w
  have p0 : π 0 = b := by simp [π, swap_apply_def, show 0 ≠ b from (Fin.succ_ne_zero _).symm, show 0 ≠ c from (Fin.succ_ne_zero _).symm]
  have pb : π b = c := by simp [π, swap_apply_def, hbc.symm, show c ≠ 0 from Fin.succ_ne_zero _]
  have pc : π c = 0 := by simp [π]
  have fix (j : Fin (2*k)) (hj : j ≠ evenSlot i) (hj' : j ≠ oddSlot i) :
      π j.succ = j.succ := by simp [π, swap_apply_def, b, c, hj, hj']
  have unchanged (z : Fin (2*k+1) → V) (d : E) :
      Function.update (pairs B ((z ∘ π) ∘ Fin.succ)) i d =
      Function.update (pairs B (z ∘ Fin.succ)) i d := by
    funext j
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e, Function.update_of_ne e]
    have hj : j.val ≠ i.val := fun eq => e (Fin.ext eq)
    unfold pairs
    simp only [Function.comp_apply, fix (evenSlot j) (by unfold evenSlot; grind)
      (by unfold evenSlot oddSlot; grind), fix (oddSlot j) (by unfold oddSlot evenSlot; grind)
      (by unfold oddSlot; grind)]
  rw [unchanged (w ∘ π), unchanged w, unchanged w]
  have g (z : Fin (2*k+1) → V) :
      pairs (G (z 0)) (z ∘ Fin.succ) i = G (z 0) (z b) (z c) := rfl
  rw [g w, g (w ∘ π), g ((w ∘ π) ∘ π)]
  simp only [Function.comp_apply, p0, pb, pc]
  rw [← T.map_update_add, ← T.map_update_add, h, T.map_update_zero]

lemma cyclicClosed (hk : 0 < k) (T : MultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (B : V → V → E) (G : V → V → V → E)
    (h : ∀ a b c, G a b c + G b c a + G c a b = 0)
    (v : Fin (2*k+1) → V) : dAlt (differentiated T B G) v = 0 := by
  rw [dAlt_eq (by omega)]
  unfold altSum differentiated
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => cyclicSlot T B G h i v
end Alternation

section Symmetrization
open Finset
private theorem count_slots {k : ℕ} (f : (Fin k → Fin k) → ℂ) :
    (∑ s ∈ (univ : Finset (Fin k)).powerset,
      (-1 : ℂ)^(k-s.card) * ∑ a ∈ Fintype.piFinset (fun _ : Fin k => s), f a) =
        ∑ σ : Equiv.Perm (Fin k), f σ := by
  classical
  let S := fun i : Fin k => univ.filter (fun a : Fin k → Fin k => ∀ j, a j ≠ i)
  rw [← show (∑ a ∈ univ.inf (fun i => (S i)ᶜ), f a) =
      ∑ σ : Equiv.Perm (Fin k), f σ from by
    symm
    have h (a : Fin k → Fin k) : a ∈ univ.inf (fun i => (S i)ᶜ) ↔ Function.Surjective a := by
      simp [mem_inf, S, Function.Surjective]
    refine sum_bij (fun (σ : Equiv.Perm (Fin k)) _ => ⇑σ) ?_ ?_ ?_ ?_
    · exact fun σ _ => (h _).mpr σ.surjective
    · exact fun _ _ _ _ e => Equiv.ext (congrFun e)
    · intro a ha
      exact ⟨Equiv.ofBijective a (Finite.surjective_iff_bijective.mp ((h a).mp ha)),
        mem_univ _, rfl⟩
    · intros; rfl]
  rw [inclusion_exclusion_sum_inf_compl]
  refine sum_bij' (fun s _ => sᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp
  · intro s _
    have e : sᶜ.inf S = Fintype.piFinset (fun _ : Fin k => s) := by
      ext a
      simp only [mem_inf, mem_compl, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun h j => Classical.byContradiction fun hj => h _ hj j rfl,
        fun h i hi j he => hi (he ▸ h j)⟩
    rw [e, card_compl, Fintype.card_fin, zsmul_eq_mul]
    norm_cast

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def symmetricAverage (T : MultilinearMap ℝ (fun _ : Fin k => E) ℂ) :=
  ((k.factorial : ℝ)⁻¹) • (∑ σ : Equiv.Perm (Fin k), T.domDomCongr σ)

lemma symmetricAverage_apply (T : MultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (v : Fin k → E) :
    symmetricAverage T v = (∑ s ∈ (univ : Finset (Fin k)).powerset,
       (-1 : ℂ)^(k-s.card) * T (fun _ => ∑ i ∈ s, v i)) / (k.factorial : ℂ) := by
  have e := count_slots (k := k) (fun a => T (v ∘ a))
  simp only [symmetricAverage, smul_apply, _root_.sum_apply, MultilinearMap.domDomCongr_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]
  simp only [Function.comp_def] at e
  rw [mul_comm, ← e]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [T.map_sum_finset (fun _ => v) (fun _ => s)]
end Symmetrization

section PairTensor
variable {V E : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
open Function

lemma slotCases (j : Fin (2*k)) :
    ∃ i : Fin k, j = evenSlot i ∨ j = oddSlot i := by
  refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
  simp only [evenSlot, oddSlot, Fin.ext_iff]
  omega

lemma pairUpdate (B : V →ₗ[ℝ] V →ₗ[ℝ] E) (w : Fin (2*k) → V) (j : Fin (2*k)) :
    ∃ (i : Fin k) (L : V →ₗ[ℝ] E), ∀ z,
      pairs (fun a => B a) (update w j z) =
      update (pairs (fun a => B a) w) i (L z) := by
  obtain ⟨i, rfl|rfl⟩ := slotCases j
  · refine ⟨i, B.flip (w (oddSlot i)), fun z => ?_⟩
    funext l
    have h : oddSlot l ≠ evenSlot i := by unfold oddSlot evenSlot; grind
    by_cases e : l = i
    · subst l
      simp [pairs, h]
    · have h' : evenSlot l ≠ evenSlot i := by unfold evenSlot; grind
      simp [pairs, update_of_ne e, update_of_ne h, update_of_ne h']
  · refine ⟨i, B (w (evenSlot i)), fun z => ?_⟩
    funext l
    have h : evenSlot l ≠ oddSlot i := by unfold oddSlot evenSlot; grind
    by_cases e : l = i
    · subst l
      simp [pairs, h]
    · have h' : oddSlot l ≠ oddSlot i := by unfold oddSlot; grind
      simp [pairs, update_of_ne e, update_of_ne h, update_of_ne h']

def pairTensor (T : MultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] E) : MultilinearMap ℝ (fun _ : Fin (2*k) => V) ℂ :=
  MultilinearMap.mk' (fun w => T (pairs (fun a => B a) w))
    (by
      intro m j x y
      obtain ⟨i,L,e⟩ := pairUpdate B m j
      rw [e, e, e, map_add, T.map_update_add])
    (by
      intro m j c x
      obtain ⟨i,L,e⟩ := pairUpdate B m j
      rw [e, e, map_smul, T.map_update_smul])

lemma pairTensor_alt (T : MultilinearMap ℝ (fun _ : Fin k => E) ℂ)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] E) (w : Fin (2*k) → V) :
    (pairTensor T B).alternatization w =
      altSum (fun z => T (pairs (fun a => B a) z)) w := by
  rw [MultilinearMap.alternatization_apply]
  unfold altSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (Equiv.Perm.sign σ : ℤ) • (pairTensor T B) (w ∘ σ) = _
  rw [zsmul_eq_mul]
  rfl
end PairTensor

open ChernLocalFrames
section MatrixCalculus
open NormedSpace
open scoped Matrix.Norms.Operator ContDiff

abbrev Tensor (k r : ℕ) := MultilinearMap ℝ (fun _ : Fin k => Mat r) ℂ

def continuousTensor (T : Tensor k r) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Mat r) ℂ where
  toMultilinearMap := T
  cont := by
    let b := Module.finBasis ℝ (Mat r)
    have e (a : Fin k → Mat r) : T a =
        ∑ j : Fin k → Fin (Module.finrank ℝ (Mat r)),
          (∏ i, b.coord (j i) (a i)) • T (fun i => b (j i)) := by
      conv_lhs => rw [show a = fun i => ∑ j, b.coord j (a i) • b j from
        funext fun i => (b.sum_repr (a i)).symm]
      rw [T.map_sum (fun i j => b.coord j (a i) • b j)]
      exact Finset.sum_congr rfl fun j _ => T.map_smul_univ _ _
    change Continuous (⇑T)
    rw [show (⇑T) = _ from funext e]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_finsetProd _ fun i _ =>
        (b.coord (j i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul
          continuous_const

def tensorD (T : Tensor k r) (a d : Fin k → Mat r) :=
  ∑ i, T (Function.update a i (d i))

lemma tensorDeriv (T : Tensor k r) (f : ℝ → Fin k → Mat r) (d : Fin k → Mat r) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => f s i) (d i) t) :
    HasDerivAt (fun s => T (f s)) (tensorD T (f t) d) t := by
  have e := ((continuousTensor T).hasFDerivAt (f t)).comp_hasDerivAt t
    (hasDerivAt_pi.mpr h : HasDerivAt f d t)
  rw [ContinuousMultilinearMap.linearDeriv_apply] at e
  exact e

def tensorInvariant (T : Tensor k r) :=
  ∀ (g : (Mat r)ˣ) (a : Fin k → Mat r), T (fun i => g.val * a i * g.inv) = T a

lemma commutatorCancel (T : Tensor k r) (h : tensorInvariant T) (B : Mat r)
    (a : Fin k → Mat r) :
    tensorD T a (fun i => B * a i - a i * B) = 0 := by
  let f (t : ℝ) (i : Fin k) := exp (t • B) * a i * exp (t • (-B))
  have e (t : ℝ) : T (f t) = T a := by
    let g : (Mat r)ˣ := ⟨exp (t • B), exp (t • (-B)), by
      rw [smul_neg, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero], by
      rw [smul_neg, ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]⟩
    exact h g a
  have d (i : Fin k) : HasDerivAt (fun s => f s i) (B * a i - a i * B) 0 := by
    simpa [f, sub_eq_add_neg] using!
      ((hasDerivAt_exp_smul_const B (0 : ℝ)).mul_const (a i)).mul
        (hasDerivAt_exp_smul_const (-B) (0 : ℝ))
  have hd := tensorDeriv T f _ 0 d
  rw [show f 0 = a by funext i; simp [f], funext e] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma tensorDCov (T : Tensor k r) (h : tensorInvariant T) (B : Mat r)
    (a d : Fin k → Mat r) :
    tensorD T a (fun i => d i + (B * a i - a i * B)) = tensorD T a d := by
  unfold tensorD
  simp only [T.map_update_add, Finset.sum_add_distrib]
  exact add_eq_left.mpr (commutatorCancel T h B a)

def matrixEquiv (r : ℕ) : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv

lemma matrixDeriv {f : ℝ → Mat r} {d : Mat r} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (d i j) t) : HasDerivAt f d t := by
  have e : HasDerivAt (fun s i j => f s i j) (fun i j => d i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact (matrixEquiv r).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t e

variable {U : Set M} {x : M}
lemma matrixSmooth {f : M → Mat r} (h : ∀ i j, ScalarOn M U (fun y => f y i j)) :
    ContMDiffOn M.model 𝓘(ℝ, Mat r) ∞ f U := by
  have e : ContMDiffOn M.model 𝓘(ℝ, Fin r → Fin r → ℂ) ∞ (fun y i j => f y i j) U :=
    contMDiffOn_pi_module_iff.mpr fun i => contMDiffOn_pi_module_iff.mpr (h i)
  exact (matrixEquiv r).toContinuousLinearMap.contMDiff.comp_contMDiffOn e

lemma tensorSmooth (T : Tensor k r) (f : M → Fin k → Mat r)
    (h : ∀ l i j, ScalarOn M U (fun y => f y l i j)) :
    ScalarOn M U (fun y => T (f y)) :=
  (continuousTensor T).contDiff.contMDiff.comp_contMDiffOn
    (show ContMDiffOn M.model 𝓘(ℝ, Fin k → Mat r) ∞ f U from
      contMDiffOn_pi_module_iff.mpr fun l => matrixSmooth (h l))

lemma tensorDiff (T : Tensor k r) (f : M → Fin k → Mat r)
    (ho : IsOpen U) (hx : x ∈ U) (h : ∀ l i j, ScalarOn M U (fun y => f y l i j))
    (v : Tangent M x) :
    diff (fun y => T (f y)) x v =
    tensorD T (f x) (fun l => dm (fun y => f y l) x v) := by
  have hf : MDifferentiableAt M.model 𝓘(ℝ, Fin k → Mat r) f x :=
    mdifferentiableAt_pi_space.mpr fun l =>
      ((matrixSmooth (f := fun y => f y l) (h l)).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt
        (by simp)
  have p : @id (Fin k → Mat r) (mfderiv M.model 𝓘(ℝ, Fin k → Mat r) f x v) =
      fun l => dm (fun y => f y l) x v := by
    funext l
    ext i j : 1
    let L : (Fin k → Mat r) →L[ℝ] ℂ :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.comp (ContinuousLinearMap.proj l)
    change _ = mfderiv M.model 𝓘(ℝ,ℂ) (L ∘ f) x v
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hf, mfderiv_eq_fderiv,L.fderiv]
    rfl
  let S := continuousTensor T
  change @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (S ∘ f) x v) = _
  rw [mfderiv_comp x (S.hasFDerivAt (f x)).differentiableAt.mdifferentiableAt hf,
    mfderiv_eq_fderiv, (S.hasFDerivAt (f x)).fderiv]
  change S.linearDeriv (f x) (@id (Fin k → Mat r) (mfderiv M.model 𝓘(ℝ, Fin k → Mat r) f x v)) = _
  rw [p, ContinuousMultilinearMap.linearDeriv_apply]
  rfl
end MatrixCalculus
section Slices
open DeRhamCompare ChernLocalFrames
abbrev ExtendedForm (M : Manifold) (q : ℕ) :=
  ℝ → ∀ x : M, AlternatingMap ℝ (ℝ × Tangent M x) ℂ (Fin q)

def liftDir {V : Type} [Zero V] : Option V → ℝ × V
  | none => (1,0)
  | some v => (0,v)

def probe (a : ExtendedForm M q) (t : ℝ) (x : M)
    (v : Fin q → Option (Tangent M x)) := a t x (liftDir ∘ v)

def fieldAt (X : Option (TangentField M)) (x : M) : Option (Tangent M x) :=
  X.map (fun Y => Y x)

def fieldGood (U : Set M) (X : Option (TangentField M)) :=
  ∀ Y, X = some Y → VectorFieldOn M U Y

def extSmooth (a : ExtendedForm M q) :=
  ∀ t U, IsOpen U → ∀ X : Fin q → Option (TangentField M), (∀ i, fieldGood U (X i)) →
    ScalarOn M U (fun x => probe a t x (fun i => fieldAt (X i) x))

def spacePart (a : ExtendedForm M q) (t : ℝ) : ScalarForm M ℂ q :=
  fun x => (a t x).compLinearMap (LinearMap.inr ℝ ℝ (Tangent M x))

def timePart (a : ExtendedForm M (q+1)) (t : ℝ) : ScalarForm M ℂ q :=
  fun x => ((a t x).curryLeft (1,0)).compLinearMap (LinearMap.inr ℝ ℝ (Tangent M x))

lemma spaceProbe (a : ExtendedForm M q) (t : ℝ) (x : M) (v : Fin q → Tangent M x) :
    spacePart a t x v = probe a t x (some ∘ v) := rfl

lemma timeProbe (a : ExtendedForm M (q+1)) (t : ℝ) (x : M) (v : Fin q → Tangent M x) :
    timePart a t x v = probe a t x (Fin.cons none (some ∘ v)) := by
  change a t x (Matrix.vecCons _ _) = a t x _
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

lemma spaceSmooth {a : ExtendedForm M q} (h : extSmooth a) (t : ℝ) :
    SmoothScalar (spacePart a t) := by
  intro U ho X hX
  exact h t U ho (some ∘ X) (fun i Y e => (Option.some.inj e) ▸ hX i)

lemma timeSmooth {a : ExtendedForm M (q+1)} (h : extSmooth a) (t : ℝ) :
    SmoothScalar (timePart a t) := by
  intro U ho X hX
  let Z : Fin (q+1) → Option (TangentField M) := Fin.cons none (some ∘ X)
  have hz : ∀ i, fieldGood U (Z i) := by
    intro i Y e
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => exact (Option.some.inj e) ▸ hX i
  have e (x : M) : timePart a t x (fun i => X i x) =
      probe a t x (fun i => fieldAt (Z i) x) := by
    rw [timeProbe]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  simp_rw [e]
  exact h t U ho Z hz

def probeD (a : ExtendedForm M q) (t : ℝ) (x : M) (u : Option (Tangent M x))
    (v : Fin q → Option (Tangent M x)) : ℂ :=
  match u with
  | none => deriv (fun s => probe a s x v) t
  | some z => diff (fun y => probe a t y (fun i => fieldAt ((v i).map (extend x)) y)) x z

def extClosed (a : ExtendedForm M q) :=
  ∀ t (x : M) (v : Fin (q+1) → Option (Tangent M x)),
    ∑ i, (-1 : ℂ)^i.val * probeD a t x (v i) (v ∘ i.succAbove) = 0

lemma spaceClosed {a : ExtendedForm M q} (hs : extSmooth a) (hc : extClosed a) (t : ℝ) :
    DeRham (spacePart a t) 0 := by
  refine ⟨spaceSmooth hs t, smoothZero, ?_⟩
  intro x v
  exact (hc t x (some ∘ v)).symm

lemma timeDifferential {a : ExtendedForm M (q+1)} (hs : extSmooth a) (hc : extClosed a)
    (t : ℝ) (b : ScalarForm M ℂ (q+1)) (hb : SmoothScalar b)
    (hd : ∀ x v, HasDerivAt (fun s => spacePart a s x v) (b x v) t) :
    DeRham (timePart a t) b := by
  refine ⟨timeSmooth hs t, hb, ?_⟩
  intro x v
  let w : Fin (q+2) → Option (Tangent M x) := Fin.cons none (some ∘ v)
  have e := hc t x w
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul] at e
  have e0 : probeD a t x (w 0) (w ∘ (0 : Fin (q+2)).succAbove) = b x v := by
    simp only [w, Function.comp_def, Fin.zero_succAbove, Fin.cons_zero, Fin.cons_succ]
    exact (hd x v).deriv
  rw [e0] at e
  apply eq_neg_of_add_eq_zero_left at e
  rw [e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_neg]
  have ew : w ∘ i.succ.succAbove = Fin.cons none (some ∘ v ∘ i.succAbove) := by
    funext j
    cases j using Fin.cases <;> simp [w]
  rw [ew]
  have ef (y : M) :
      (fun j => fieldAt (((Fin.cons none (some ∘ v ∘ i.succAbove) :
        Fin (q+1) → Option (Tangent M x)) j).map (extend x)) y) =
      Fin.cons none (some ∘ (fun j => extend x (v (i.succAbove j)) y)) := by
    funext j
    cases j using Fin.cases <;> rfl
  simp only [w, Fin.cons_succ, Function.comp_apply, probeD, ef, ← timeProbe]
  rfl

lemma slices {a : ExtendedForm M q} (hq : 0 < q) (hs : extSmooth a) (hc : extClosed a)
    {n : ℕ} (hp : ∀ x v, polynomialCurve n (fun t => spacePart a t x v)) :
    (∀ t, DeRham (spacePart a t) 0) ∧
    ∃ da : ℝ → ScalarForm M ℂ q,
      (∀ t x v, HasDerivAt (fun s => spacePart a s x v) (da t x v) t) ∧
      ∀ t, Exact q (da t) := by
  refine ⟨spaceClosed hs hc, ?_⟩
  cases q with
  | zero => omega
  | succ q =>
    let da (t : ℝ) := ∑ i ∈ Finset.range n, (weight n i).derivative.eval t • spacePart a i
    have hd (t : ℝ) (x : M) (v : Fin (q+1) → Tangent M x) :
        HasDerivAt (fun s => spacePart a s x v) (da t x v) t := by
      have e := funext (interpolateCurve (hp x v))
      change HasDerivAt (fun s => spacePart a s x v) (sample x v (da t)) t
      rw [e]
      unfold da
      simp only [map_sum, map_smul]
      exact HasDerivAt.fun_sum fun i _ => ((weight n i).hasDerivAt t).smul_const _
    refine ⟨da, hd, fun t => ⟨timePart a t, timeDifferential hs hc t _ ?_ (hd t)⟩⟩
    suffices ∀ S : Finset ℕ,
        SmoothScalar (∑ i ∈ S, (weight n i).derivative.eval t • spacePart a i) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact smoothZero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      intro U ho X hX
      have h : ScalarOn M U (fun _ => (weight n i).derivative.eval t) := contMDiffOn_const
      exact (h.smul (spaceSmooth hs i U ho X hX)).add (ih U ho X hX)
end Slices
section ExtendedMatrix
open ChernLocalFrames
variable {Z : Type} [AddCommGroup Z] [Module ℝ Z]

def combineB (B : Z → Z → Mat r) (d : Z → Mat r) (a b : ℝ × Z) :=
  B a.2 b.2 + a.1 • d b.2 - b.1 • d a.2

def bilinearOfSkew (f : Z → Z → Mat r)
    (hl : ∀ u v w (s : ℝ), f (u+s • v) w = f u w + s • f v w)
    (hs : ∀ u v, f u v = -f v u) : Z →ₗ[ℝ] Z →ₗ[ℝ] Mat r := by
  have ha (u v w) : f (u+v) w = f u w + f v w := by simpa using hl u v w 1
  have hm (s : ℝ) (v w) : f (s • v) w = s • f v w :=
    add_left_cancel (show f 0 w + f (s • v) w = f 0 w + s • f v w by
      rw [← ha, hl])
  exact LinearMap.mk₂ ℝ f ha hm
    (fun u v w => by rw [hs, ha, neg_add, ← hs u v, ← hs u w])
    (fun s v w => by rw [hs, hm, ← smul_neg, ← hs v w])

def extendedB (B : Z → Z → Mat r) (d : Z → Mat r)
    (hl : ∀ u v w (s : ℝ), B (u+s • v) w = B u w + s • B v w)
    (hs : ∀ u v, B u v = -B v u)
    (hd : ∀ u v (s : ℝ), d (u+s • v) = d u + s • d v) :
    (ℝ × Z) →ₗ[ℝ] (ℝ × Z) →ₗ[ℝ] Mat r :=
  bilinearOfSkew (combineB B d)
    (by
      intro u v w s
      simp only [combineB, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        hl, hd, smul_eq_mul]
      module)
    (by
      intro u v
      unfold combineB
      rw [hs u.2 v.2]
      abel)

def mix {V E : Type} [AddCommGroup E] (B : V → V → E) (d : V → E) :
    Option V → Option V → E
  | none, none => 0
  | none, some v => d v
  | some u, none => -d u
  | some u, some v => B u v

lemma extendedB_lift (B : Z → Z → Mat r) (d : Z → Mat r)
    (hl : ∀ u v w (s : ℝ), B (u+s • v) w = B u w + s • B v w)
    (hs : ∀ u v, B u v = -B v u)
    (hd : ∀ u v (s : ℝ), d (u+s • v) = d u + s • d v)
    (a b : Option Z) :
    extendedB B d hl hs hd (liftDir a) (liftDir b) = mix B d a b := by
  have hz (w) : B 0 w = 0 := by
    have e := hl 0 0 w 1
    simpa using e.symm
  have hz' (w) : B w 0 = 0 := by rw [hs, hz, neg_zero]
  change combineB B d _ _ = _
  cases a <;> cases b <;> simp [combineB, hz, hz', liftDir, mix]

lemma evalToAlt {n : ℕ} (b : Module.Basis (Fin n) ℝ Z)
    (T : MultilinearMap ℝ (fun _ : Fin q => Z) ℂ) :
    (∑ a : Fin q → Fin n, (MultilinearMap.mkPiRing ℝ (Fin q) (T (b ∘ a))).compLinearMap
      (fun i => b.coord (a i))) = T := by
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro v
  simp only [_root_.sum_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply]
  rw [Finset.sum_eq_single v]
  · simp [Function.comp_def]
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp [Module.Basis.coord_apply, Finsupp.single_apply]
      exact Ne.symm hi), zero_smul]
  · simp

lemma scalarSum {U : Set M} {ι : Type} (s : Finset ι) (f : ι → M → ℂ)
    (h : ∀ i, ScalarOn M U (f i)) : ScalarOn M U (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contMDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma scalarMul {U : Set M} {f : M → ℂ} (h : ScalarOn M U f) (c : ℂ) :
    ScalarOn M U (fun y => c * f y) :=
  (ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp_contMDiffOn h

lemma dirSum {U : Set M} {ι : Type} {x : M} (ho : IsOpen U) (hx : x ∈ U)
    (s : Finset ι) (f : ι → M → ℂ) (h : ∀ i, ScalarOn M U (f i)) (v : Tangent M x) :
    diff (fun y => ∑ i ∈ s, f i y) x v = ∑ i ∈ s, diff (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, diff, mfderiv_const]; rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    exact congrArg (fun l : Tangent M x →L[ℝ] ℂ => l v)
      (mvfderiv_add (((h i).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
        (((scalarSum s f h).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)))

lemma dirMul {U : Set M} {x : M} (ho : IsOpen U) (hx : x ∈ U)
    {f : M → ℂ} (h : ScalarOn M U f) (v : Tangent M x) (c : ℂ) :
    diff (fun y => c * f y) x v = c * diff f x v := by
  let L := ContinuousLinearMap.mul ℝ ℂ c
  have hf := (h.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  change mfderiv M.model 𝓘(ℝ, ℂ) (L ∘ f) x v = _
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hf, mfderiv_eq_fderiv, L.fderiv]
  rfl
end ExtendedMatrix

section AltCalculus
open ChernLocalFrames
open scoped Matrix.Norms.Operator
variable {Z : Type} {U : Set M} {x : M}

lemma altSmooth (T : Tensor k r) (B : M → Z → Z → Mat r)
    (h : ∀ u v i j, ScalarOn M U (fun y => B y u v i j)) (w : Fin (2*k) → Z) :
    ScalarOn M U (fun y => altSum (fun z => T (pairs (B y) z)) w) := by
  unfold altSum
  apply scalarSum
  intro σ
  apply scalarMul
  apply tensorSmooth
  intro l
  exact h _ _

lemma altDiff (T : Tensor k r) (hi : tensorInvariant T) (B : M → Z → Z → Mat r)
    (ho : IsOpen U) (hx : x ∈ U)
    (h : ∀ u v i j, ScalarOn M U (fun y => B y u v i j)) (w : Fin (2*k) → Z)
    (v : Tangent M x) (A : Mat r) (G : Z → Z → Mat r)
    (hg : ∀ a b, G a b = dm (fun y => B y a b) x v + (A * B x a b - B x a b * A)) :
    diff (fun y => altSum (fun z => T (pairs (B y) z)) w) x v =
      altSum (fun z => tensorD T (pairs (B x) z) (pairs G z)) w := by
  let f (σ : Equiv.Perm (Fin (2*k))) (y : M) := pairs (B y) (w ∘ σ)
  have hf (σ) (l : Fin k) : ∀ i j, ScalarOn M U (fun y => f σ y l i j) :=
    h _ _
  unfold altSum
  rw [dirSum ho hx _ _ (fun σ => scalarMul (tensorSmooth T (f σ) (hf σ)) _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [dirMul ho hx (tensorSmooth T (f σ) (hf σ)), tensorDiff T (f σ) ho hx (hf σ)]
  have e : pairs G (w ∘ σ) = fun l => dm (fun y => f σ y l) x v +
      (A * f σ x l - f σ x l * A) := funext fun _ => hg _ _
  dsimp only
  rw [e, tensorDCov T hi A (f σ x)]

lemma altDeriv (T : Tensor k r) (B : ℝ → Z → Z → Mat r)
    (t : ℝ) (G : Z → Z → Mat r) (h : ∀ a b, HasDerivAt (fun s => B s a b) (G a b) t)
    (w : Fin (2*k) → Z) :
    HasDerivAt (fun s => altSum (fun z => T (pairs (B s) z)) w)
      (altSum (fun z => tensorD T (pairs (B t) z) (pairs G z)) w) t := by
  unfold altSum
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  exact tensorDeriv T (fun s => pairs (B s) (w ∘ σ)) _ t (fun _ => h _ _)
end AltCalculus

section BundlePath
open ChernLocalFrames Transport.Native Filter Set
open scoped Topology

variable {U V : Set M} (D₁ D₀ : W.Connection) (b : ChernLocalFrames.FrameOn W U)

lemma deltaLin (x : M) (u v : Tangent M x) (s : ℝ) :
    delta D₁ D₀ b x (u + s • v) = delta D₁ D₀ b x u + s • delta D₁ D₀ b x v := by
  unfold delta
  rw [linA, linA, smul_sub]
  abel

lemma pathLin (t : ℝ) (x : M) (hx : x ∈ U) (u v w : Tangent M x) (s : ℝ) :
    pathF D₁ D₀ b t x (u+s • v) w =
      pathF D₁ D₀ b t x u w + s • pathF D₁ D₀ b t x v w := by
  unfold pathF
  rw [linF D₀ b hx, linF D₁ b hx, deltaLin, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

lemma pathSkew (t : ℝ) (x : M) (u v : Tangent M x) :
    pathF D₁ D₀ b t x u v = -pathF D₁ D₀ b t x v u := by
  unfold pathF
  rw [swapF D₀ b u v, swapF D₁ b u v]
  module

def mixedF (t : ℝ) (x : M) :=
  mix (pathF D₁ D₀ b t x) (delta D₁ D₀ b x)

def liftedF (t : ℝ) (x : M) :=
  extendedB (globalF D₁ D₀ t x) (delta D₁ D₀ (original W x) x)
    (pathLin D₁ D₀ (original W x) t x (W.covers x))
    (pathSkew D₁ D₀ (original W x) t x) (deltaLin D₁ D₀ (original W x) x)

def totalForm (T : Tensor k W.rank) : ExtendedForm M (2*k) :=
  fun t x => (pairTensor T (liftedF D₁ D₀ t x)).alternatization

lemma mixedChange (t : ℝ) (x : M) (hx : x ∈ U)
    (u v : Option (Tangent M x)) :
    mixedF D₁ D₀ (original W x) t x u v =
      change (original W x) b x * mixedF D₁ D₀ b t x u v * change b (original W x) x := by
  cases u <;> cases v <;> simp only [mixedF, mix, mul_zero, zero_mul, mul_neg, neg_mul,
    deltaChange D₁ D₀ b (original W x) x hx (W.covers x),
    pathChange D₁ D₀ b (original W x) t x hx (W.covers x)]

lemma localProbe {T : Tensor k W.rank} (h : tensorInvariant T) (t : ℝ) (x : M)
    (hx : x ∈ U) (w : Fin (2*k) → Option (Tangent M x)) :
    probe (totalForm D₁ D₀ T) t x w =
      altSum (fun z => T (pairs (mixedF D₁ D₀ b t x) z)) w := by
  let g : (Mat W.rank)ˣ := ⟨change (original W x) b x, change b (original W x) x,
    inverseChange _ _ _, inverseChange _ _ _⟩
  unfold probe totalForm
  rw [pairTensor_alt]
  unfold altSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Eq.trans ?_ (h g (pairs (mixedF D₁ D₀ b t x) (w ∘ σ)))
  apply congrArg T
  funext i
  change liftedF D₁ D₀ t x (liftDir (w (σ (evenSlot i)))) (liftDir (w (σ (oddSlot i)))) = _
  unfold liftedF
  rw [extendedB_lift]
  exact mixedChange D₁ D₀ b t x hx _ _

lemma regularF (D : W.Connection) (ho : IsOpen V) (hu : V ⊆ U)
    {X Y : TangentField M} (hX : VectorFieldOn M V X) (hY : VectorFieldOn M V Y) :
    Regular V (fun y => F D b y (X y) (Y y)) := by
  have hA := smA D b ho hu hX
  have hB := smA D b ho hu hY
  have hd : Regular V (fun y => dA D b y (X y) (Y y)) := by
    intro i j
    have h := ((actC ho (hB i j) hX).sub (actC ho (hA i j) hY)).sub
      (smA D b ho hu (bracket_smooth ho hX hY) i j)
    apply h.congr
    intro y hy
    exact congrArg (fun a : Mat W.rank => a i j) (exterior D b ho hu hy hX hY)
  have e : Regular V (fun y => A D b y (X y)) := hA
  have f : Regular V (fun y => A D b y (Y y)) := hB
  exact hd.add ((e.mul f).sub (f.mul e))

lemma Regular.scale {p : M → Mat r} (hp : Regular V p) (s : ℝ) : Regular V (s • p) := by
  have c : ScalarOn M V (fun _ => s) := contMDiffOn_const
  exact fun i j => c.smul (hp i j)

lemma regularMixed (ho : IsOpen V) (hu : V ⊆ U) (t : ℝ)
    {X Y : Option (TangentField M)} (hX : fieldGood V X) (hY : fieldGood V Y) :
    Regular V (fun y => mixedF D₁ D₀ b t y (fieldAt X y) (fieldAt Y y)) := by
  have d (Z : TangentField M) (hZ : VectorFieldOn M V Z) :
      Regular V (fun y => delta D₁ D₀ b y (Z y)) :=
    fun i j => (smA D₁ b ho hu hZ i j).sub (smA D₀ b ho hu hZ i j)
  cases X with
  | none =>
    cases Y with
    | none => exact fun _ _ => contMDiffOn_const
    | some Y => exact d Y (hY Y rfl)
  | some X =>
    have x := hX X rfl
    cases Y with
    | none => exact fun i j => (d X x i j).neg
    | some Y =>
      have y := hY Y rfl
      have p := d X x
      have q' := d Y y
      exact (((regularF b D₀ ho hu x y).scale (1-t)).add
        ((regularF b D₁ ho hu x y).scale t)).add
          (((p.mul q').sub (q'.mul p)).scale (t*(t-1)))

lemma totalSmooth {T : Tensor k W.rank} (h : tensorInvariant T) :
    extSmooth (totalForm D₁ D₀ T) := by
  intro t V ho X hX x hx
  let e := original W x
  let S := V ∩ W.patch x
  have hs : IsOpen S := ho.inter (W.opened x)
  have hxs : x ∈ S := ⟨hx, W.covers x⟩
  have good (i) : fieldGood S (X i) :=
    fun Y hy => (hX i Y hy).mono inter_subset_left
  let B (y : M) (i j : Fin (2*k)) :=
    mixedF D₁ D₀ e t y (fieldAt (X i) y) (fieldAt (X j) y)
  have reg (i j) : Regular S (fun y => B y i j) :=
    regularMixed D₁ D₀ e hs inter_subset_right t (good i) (good j)
  have H := altSmooth T B reg id
  apply ContMDiffAt.contMDiffWithinAt
  apply (H.contMDiffAt (hs.mem_nhds hxs)).congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds hxs] with y hy
  exact localProbe D₁ D₀ e h t y hy.2 _
end BundlePath

section MixedBianchi
open ChernLocalFrames Transport.Native Filter Set
open scoped Topology Matrix.Norms.Operator
variable {U : Set M} (D₁ D₀ : W.Connection) (b : ChernLocalFrames.FrameOn W U)

def chartMix (t : ℝ) (x y : M) :=
  mix (fun u v => chartCurvature (affineA D₁ D₀ b t x) u v y)
    (fun u => chartDelta D₁ D₀ b x u y)

def mixG (t : ℝ) (x : M) :
    Option (Tangent M x) → Option (Tangent M x) → Option (Tangent M x) → Mat W.rank
  | none => mix (velocity D₁ D₀ b t x) (fun _ => 0)
  | some z =>
    let a := affineA D₁ D₀ b t x
    mix (fun u v => covPartial a z (chartCurvature a u v))
      (fun v => covPartial a z (chartDelta D₁ D₀ b x v))

private lemma mixedIdentity {Z E : Type} [AddCommGroup E]
    (g : Z → Z → Z → E) (d : Z → Z → E)
    (hg : ∀ u v w, g u v w + g v w u + g w u v = 0)
    (u v w : Option Z) :
    let H : Option Z → Option Z → Option Z → E :=
      fun a => match a with
        | none => mix (fun s t => d s t - d t s) (fun _ => 0)
        | some s => mix (g s) (d s)
    H u v w + H v w u + H w u v = 0 := by
  cases u <;> cases v <;> cases w <;> simp [mix, hg]
  abel

lemma mixCyclic (t : ℝ) (x : M) (hx : x ∈ U) (u v w : Option (Tangent M x)) :
    mixG D₁ D₀ b t x u v w + mixG D₁ D₀ b t x v w u + mixG D₁ D₀ b t x w u v = 0 := by
  let a := affineA D₁ D₀ b t x
  have H := mixedIdentity (fun i j l => covPartial a i (chartCurvature a j l))
    (fun i j => covPartial a i (chartDelta D₁ D₀ b x j))
    (pathBianchi D₁ D₀ b t x hx) u v w
  cases u <;> cases v <;> cases w <;> exact H

lemma chartMixAt (t : ℝ) (x y : M) (hy : y ∈ U ∩ (extChartAt M.model x).source)
    (u v : Option (Tangent M x)) :
    chartMix D₁ D₀ b t x y u v =
      mixedF D₁ D₀ b t y (fieldAt (u.map (extend x)) y) (fieldAt (v.map (extend x)) y) := by
  cases u <;> cases v
  · rfl
  · rfl
  · rfl
  · exact affineCurvature D₁ D₀ b t x _ _ y hy

lemma chartCenter (t : ℝ) (x : M) (hx : x ∈ U) :
    chartMix D₁ D₀ b t x x = mixedF D₁ D₀ b t x := by
  have e (u : Option (Tangent M x)) : fieldAt (u.map (extend x)) x = u := by
    cases u <;> simp [fieldAt, extend_self]
  funext u v
  rw [chartMixAt D₁ D₀ b t x x ⟨hx, mem_extChartAt_source x⟩, e, e]

lemma chartMixRegular (t : ℝ) (x : M) (u v : Option (Tangent M x)) :
    Regular (U ∩ (extChartAt M.model x).source) (fun y => chartMix D₁ D₀ b t x y u v) := by
  have d (a : Tangent M x) :
      Regular (U ∩ (extChartAt M.model x).source) (chartDelta D₁ D₀ b x a) :=
    (regularChartA D₁ b x a).sub (regularChartA D₀ b x a)
  cases u with
  | none =>
    cases v with
    | none => exact fun _ _ => contMDiffOn_const
    | some v => exact d v
  | some u =>
    cases v with
    | none => exact fun i j => (d u i j).neg
    | some v => exact regularCurvature D₁ D₀ b t x u v

lemma chartMixD (t : ℝ) (x : M) (z : Tangent M x) (u v : Option (Tangent M x)) :
    mixG D₁ D₀ b t x (some z) u v =
      dm (fun y => chartMix D₁ D₀ b t x y u v) x z +
        (affineA D₁ D₀ b t x z x * chartMix D₁ D₀ b t x x u v -
         chartMix D₁ D₀ b t x x u v * affineA D₁ D₀ b t x z x) := by
  have h0 : dm (fun _ : M => (0 : Mat W.rank)) x z = 0 := by
    ext i j : 1
    simp only [dm, Matrix.of_apply, diff, mfderiv_const]
    rfl
  have hn (f : M → Mat W.rank) : dm (fun y => -f y) x z = -dm f x z := by
    ext i j : 1
    exact congrArg (fun l : Tangent M x →L[ℝ] ℂ => l z)
      (mvfderiv_neg (I := M.model) (g := fun y => f y i j) (x := x))
  cases u <;> cases v <;> simp only [mixG, mix, chartMix, covPartial, partialM,
    extend_self, h0, hn, mul_zero, zero_mul, sub_zero, add_zero, mul_neg, neg_mul]
  abel

lemma mixedDeriv (t : ℝ) (x : M) (hx : x ∈ U) (u v : Option (Tangent M x)) :
    HasDerivAt (fun s => mixedF D₁ D₀ b s x u v) (mixG D₁ D₀ b t x none u v) t := by
  cases u <;> cases v <;> simp only [mixedF, mixG, mix, neg_zero]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact matrixDeriv (pathFDerivative D₁ D₀ b t x hx _ _)

lemma probeDerivative {T : Tensor k W.rank} (h : tensorInvariant T) (t : ℝ)
    (x : M) (hx : x ∈ U) (u : Option (Tangent M x))
    (w : Fin (2*k) → Option (Tangent M x)) :
    probeD (totalForm D₁ D₀ T) t x u w =
      altSum (differentiated T (mixedF D₁ D₀ b t x) (mixG D₁ D₀ b t x) u) w := by
  cases u with
  | none =>
    have e := altDeriv T (fun s => mixedF D₁ D₀ b s x) t _
      (mixedDeriv D₁ D₀ b t x hx) w
    unfold probeD
    simp only [localProbe D₁ D₀ b h _ x hx]
    exact e.deriv
  | some z =>
    let V := U ∩ (extChartAt M.model x).source
    have ho : IsOpen V := b.opened.inter (isOpen_extChartAt_source x)
    have hv : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
    have eq : (fun y => probe (totalForm D₁ D₀ T) t y
        (fun i => fieldAt ((w i).map (extend x)) y)) =ᶠ[𝓝 x]
        fun y => altSum (fun l => T (pairs (chartMix D₁ D₀ b t x y) l)) w := by
      filter_upwards [ho.mem_nhds hv] with y hy
      rw [localProbe D₁ D₀ b h t y hy.1]
      unfold altSum
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      apply congrArg T
      exact funext fun _ => (chartMixAt D₁ D₀ b t x y hy _ _).symm
    have e := altDiff T h (chartMix D₁ D₀ b t x) ho hv (chartMixRegular D₁ D₀ b t x)
      w z (affineA D₁ D₀ b t x z x) _ (chartMixD D₁ D₀ b t x z)
    rw [chartCenter D₁ D₀ b t x hx] at e
    simp only [probeD, diff, eq.mfderiv_eq]
    exact e

lemma totalClosed {T : Tensor k W.rank} (hk : 0 < k) (h : tensorInvariant T) :
    extClosed (totalForm D₁ D₀ T) := by
  intro t x v
  simp only [probeDerivative D₁ D₀ (original W x) h t x (W.covers x)]
  exact cyclicClosed hk T _ _ (mixCyclic D₁ D₀ (original W x) t x (W.covers x)) v
end MixedBianchi

/-- Symmetrize the diagonal polynomial and absorb the exterior normalization. -/
lemma normalizedTensor {P : Mat r → ℂ} (hd : Diagonal k P) (hi : ConjugationInvariant P) :
    ∃ T : Tensor k r, tensorInvariant T ∧ ∀ a, T a = polarize k P a / 2^k := by
  obtain ⟨R,hR⟩ := hd
  let T : Tensor k r := ((2 : ℝ)^k)⁻¹ • symmetricAverage R
  have e (a) : T a = polarize k P a / 2^k := by
    simp only [T, smul_apply, symmetricAverage_apply, hR, polarize, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  refine ⟨T, ?_, e⟩
  intro g a
  rw [e, e, polarizeInvariant hi]

lemma slice_eq (D₁ D₀ : W.Connection) (hk : 2*k ≤ M.dim)
    {P : Mat W.rank → ℂ} (T : Tensor k W.rank)
    (hT : ∀ a, T a = polarize k P a / 2^k) :
    spacePart (totalForm D₁ D₀ T) = formPath D₁ D₀ k P := by
  funext t x
  let L := LinearMap.inr ℝ ℝ (Tangent M x)
  let R := (pairTensor T (liftedF D₁ D₀ t x)).compLinearMap (fun _ => L)
  have e (a : Fin (2*k) → Fin M.dim) :
      R (basis x ∘ a) = (polarize k P fun i =>
        globalF D₁ D₀ t x (basis x (a (evenSlot i))) (basis x (a (oddSlot i)))) / 2^k := by
    change T (pairs (fun u => liftedF D₁ D₀ t x u) (fun i => L (basis x (a i)))) = _
    rw [hT]
    congr 2
    funext i
    change globalF D₁ D₀ t x _ _ + (0 : ℝ) • _ - (0 : ℝ) • _ = _
    rw [zero_smul, zero_smul, add_zero, sub_zero]
    rfl
  unfold spacePart totalForm formPath evaluate
  rw [ite_eq_left hk, ← MultilinearMap.alternatization_compLinearMap]
  have H := evalToAlt (basis x) R
  simp_rw [e] at H
  exact congrArg MultilinearMap.alternatization H.symm

theorem variation {P : Mat W.rank → ℂ} (hd : Diagonal k P) (hi : ConjugationInvariant P)
    (hk : 0 < k) (hm : 2*k ≤ M.dim) : Variation W k P := by
  obtain ⟨T,hT,e⟩ := normalizedTensor hd hi
  have H (D D' : W.Connection) :
      (∀ t, DeRham (formPath D D' k P t) 0) ∧
      ∃ da : ℝ → ScalarForm M ℂ (2*k),
        (∀ t x v, HasDerivAt (fun s => formPath D D' k P s x v) (da t x v) t) ∧
        ∀ t, Exact (2*k) (da t) := by
    rw [← slice_eq D D' hm T e]
    apply slices (n := 2*k+1) (by omega) (totalSmooth D D' hT) (totalClosed D D' hk hT)
    rw [slice_eq D D' hm T e]
    exact pathPolynomial D D' hd
  refine ⟨fun D => ?_, fun D D' => (H D D').2⟩
  rw [← (formPathEnds (k := k) D D hi).1]
  exact (H D D).1 1

theorem complexInvariant : complexInvariantType := by
  apply reduceToVariation
  · intro M W k hk hm _
    exact variation detDiagonal detInvariant hk hm
  · intro M W k hk hm
    exact variation traceDiagonal traceInvariant hk hm

end IndexGeometry.GEO12.ChernTransgression
