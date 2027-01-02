import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Exterior
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open scoped Manifold ContDiff Matrix
namespace IndexGeometry.GEO12.Charge
open Geometry Gauge YM YM.Bundle Forms DeRhamCompare ChernForms
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric} {D : E.Connection}

lemma compatible (hd : UnitaryConnection h D) : Integration.Compatible D h := by
  intro s t L x v
  let z := fun y => h.h y (s.val y) (t.val y)
  have hz : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ z x :=
    (h.smooth _ isOpen_univ _ _ s.property t.property).contMDiffAt (Filter.univ_mem)
  have hl : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) L (z x) := L.differentiableAt.mdifferentiableAt
  have e := mvfderiv_comp_apply x hl (hz.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv, L.fderiv] at e
  refine e.trans ?_
  rw [← map_add, ← hd _ isOpen_univ _ _ s.property t.property x (Set.mem_univ _) v]
  rfl

/-- The negative integrated second Chern character extends the charge along
all unitary variations, even those which change the determinant connection. -/
def number (d : M.dim = 4) (o : Orientation M) (P : ChartPartition M)
    (D : E.Connection) : ℝ :=
  -(integrateForm o P (top d.symm (Characteristic.chernCharacter D 2))).re

lemma sameIntegral {q : ℕ} (e : q = M.dim) (hm : Closed M) (o : Orientation M)
    (P : ChartPartition M) {a b : ScalarForm M ℂ q} (ha : DeRham a 0)
    (hb : DeRham b 0) (he : Exact q (a-b)) :
    integrateForm o P (top e a) = integrateForm o P (top e b) := by
  subst q
  obtain ⟨z,hz⟩ := DeRhamCompare.comparison.1 M hm o
  obtain ⟨C,hC,_⟩ := compare_classes
  have hcb := (hC.reflects M hm _ a b ha hb).mpr he
  change integrateForm o P a = integrateForm o P b
  rw [← (hC.integral M hm o P z hz a ha.1).2, ← (hC.integral M hm o P z hz b hb.1).2]
  exact sub_eq_zero.mp (coboundary_eval hcb hz.1)

lemma invariantNumber (hm : Closed M) (d : M.dim = 4) (o : Orientation M)
    (P : ChartPartition M) (hd : UnitaryConnection h D) {D' : E.Connection}
    (hd' : UnitaryConnection h D') : number d o P D = number d o P D' := by
  have hi := ((connection_independence M).1 E 2).2
  have ha := hi D h (compatible hd)
  have hb := hi D' h (compatible hd')
  unfold number
  rw [sameIntegral d.symm hm o P ha.1 hb.1 (ha.2 D' h (compatible hd'))]

variable (hm : Closed M) (d : M.dim = 4) (o : Orientation M)
  (g : RiemannianMetric M) (P : ChartPartition M)

def Bound : Prop :=
  ∀ D : E.Connection, UnitaryConnection h D → ∀ L : LocalData h D,
    4 * Real.pi^2 * |number d o P D| ≤ (2 : ℝ)⁻¹ * normSq g P (curv L)

include hm in
/-- Apply the first variation to a minimum along each affine path. -/
lemma minimizer (hd : UnitaryConnection h D) (L : LocalData h D)
    (hb : Bound (h := h) d o g P)
    (he : (2 : ℝ)⁻¹ * normSq g P (curv L) = 4 * Real.pi^2 * |number d o P D|) :
    UnitaryYangMills h D g := by
  have hc := connectionOf L
  apply (equation L g hd).mpr
  apply (firstVariation hm (atlasOf L) g P L.A hc).2.mp
  apply (weak_criterion g P hm hc).mpr
  intro a ha
  apply IsLocalMin.hasDerivAt_eq_zero _ (first_derivative g P hm hc ha)
  filter_upwards with t
  simp only [zero_smul, add_zero]
  let Dt := shift L _ (scaled ha t)
  have ht := shift_frames hd ha t
  let K : LocalData h Dt := ⟨L.patch,L.covers,L.frame,L.A + t • a,ht.2⟩
  have bound := hb Dt ht.1 K
  rw [← invariantNumber hm d o P hd ht.1, ← he] at bound
  exact bound

variable {r : ℕ}
open Support.HodgeSquare
lemma onNorm (F : Form M r 2) (x : M) (b : Frame M x) (hb : orthonormal g x b) :
    formPair g tracePair F F x =
      (2 : ℝ)⁻¹ * ∑ I : Fin 2 → Fin M.dim,
        tracePair (F x (b ∘ I)) (F x (b ∘ I)) := by
  change inFrame g F basis x = _
  rw [frame_eq, frameChange g F x (basis x) b]
  have hu (i) : dual g b i = b i := by
    unfold dual
    rw [show gram g x b = 1 from hb, inv_one]
    simp [Matrix.one_apply, ite_smul]
  simp only [frameSum, hu, Function.comp_def]
  norm_num [Nat.factorial]

lemma positiveNorm (F : Form M r 2) (sk : ∀ x v, (F x v)ᴴ = -F x v) :
    0 ≤ normSq g P F := by
  unfold normSq integral
  apply tsum_nonneg
  intro i
  apply MeasureTheory.integral_nonneg
  intro z
  apply mul_nonneg _ (Real.sqrt_nonneg _)
  generalize (extChartAt M.model (P.center i)).symm z = x
  obtain ⟨b,hb⟩ := existsON g x
  change 0 ≤ formPair g tracePair F F x
  rw [onNorm g F x b hb]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro I _
  rw [trace_self _ _ (sk x _)]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

def StarOf (F S : Form M r 2) : Prop :=
  ∀ x, hodgeStar g o x (show 2+2 = M.dim from d.symm) (F x) (S x)

lemma starExists (F : Form M r 2) : ∃ S, StarOf d o g F S := by
  choose S hS using fun x => existsStar (p := 2) g o x d.symm (F x)
  exact ⟨S,hS⟩

lemma skewStar {F S : Form M r 2} (hs : StarOf d o g F S)
    (sk : ∀ x v, (F x v)ᴴ = -F x v) (x : M) (v : Fin 2 → Tangent M x) :
    (S x v)ᴴ = -S x v := by
  let J : Mat r →ₗ[ℝ] Mat r :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intros; simp }
  have he : J.compAlternatingMap (S x) = -S x := by
    apply uniqueStar (g := g) o (show 2+2 = M.dim from d.symm) (-F x)
    · intro b hb
      rw [LinearMap.compAlternatingMap_apply, hs x b hb, map_smul]
      change _ • (_ : Mat r)ᴴ = _
      rw [sk]
      rfl
    · intro b hb
      simp only [neg_apply, hs x b hb, smul_neg]
  exact DFunLike.congr_fun he v

def lo (F S : Form M r 2) := (2 : ℝ)⁻¹ • (F - S)
def hi (F S : Form M r 2) := (2 : ℝ)⁻¹ • (F + S)

lemma nonnegParts (L : LocalData h D) {S : Form M E.rank 2}
    (hs : StarOf d o g (curv L) S) :
    0 ≤ normSq g P (lo (curv L) S) ∧ 0 ≤ normSq g P (hi (curv L) S) := by
  have sk : ∀ x v, (curv L x v)ᴴ = -curv L x v :=
    fun x v => field_skew (connectionOf L) x (L.covers x) v
  have ss := skewStar d o g hs sk
  constructor <;> apply positiveNorm <;> intro x v <;>
    simp [lo,hi,sk,ss,sub_eq_add_neg] <;> abel

lemma zeroNorm : normSq g P (0 : Form M r 2) = 0 := by
  simp [normSq, integral, formPair, tracePair]

lemma arithmetic {a b k n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a+b = n) (hdiff : a-b = 8 * Real.pi^2 * k) :
    4 * Real.pi^2 * |k| ≤ (2 : ℝ)⁻¹ * n ∧
    (b = 0 → (2 : ℝ)⁻¹ * n = 4 * Real.pi^2 * |k| ∧ 0 ≤ k) ∧
    (a = 0 → (2 : ℝ)⁻¹ * n = 4 * Real.pi^2 * |k| ∧ k ≤ 0) := by
  have hp : 0 < 8 * Real.pi^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · rcases le_total 0 k with hk|hk
    · rw [abs_of_nonneg hk]; linarith
    · rw [abs_of_nonpos hk]; linarith
  · intro h
    have hk : 0 ≤ k := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 8 * Real.pi^2 * k) hp
    rw [abs_of_nonneg hk]
    exact ⟨by linarith,hk⟩
  · intro h
    have hk : k ≤ 0 := nonpos_of_mul_nonpos_right (by linarith : 8 * Real.pi^2 * k ≤ 0) hp
    rw [abs_of_nonpos hk]
    exact ⟨by linarith,hk⟩

def SplitIntegrals : Prop :=
  ∀ {E : SmoothBundle M ℂ} {h : E.Metric} {D : E.Connection}, UnitaryConnection h D →
  ∀ (L : LocalData h D) (S : Form M E.rank 2), StarOf d o g (curv L) S →
    normSq g P (lo (curv L) S) + normSq g P (hi (curv L) S) = normSq g P (curv L) ∧
    normSq g P (lo (curv L) S) - normSq g P (hi (curv L) S) = 8 * Real.pi^2 * number d o P D

def TraceIntegrals : Prop :=
  ∀ {E : SmoothBundle M ℂ} {h : E.Metric} {D : E.Connection}, UnitaryConnection h D →
  ∀ L : LocalData h D, Special L →
    ∃ T : ScalarForm M ℂ 4, (∀ x v, T x v = (wedge (curv L) (curv L) x v).trace) ∧
      integrateForm o P (top d.symm (Characteristic.chern D 2)) = (number d o P D : ℂ) ∧
      integrateForm o P (top d.symm T) = (8 * Real.pi^2 * number d o P D : ℝ)

lemma boundOfSplit (split : SplitIntegrals d o g P) : Bound (h := h) d o g P := by
  intro D hd L
  obtain ⟨S,hs⟩ := starExists d o g (curv L)
  obtain ⟨ha,hb⟩ := nonnegParts d o g P L hs
  obtain ⟨he,hk⟩ := split hd L S hs
  exact (arithmetic ha hb he hk).1

open JointTopology.ProjectiveFormula in
lemma pairNumber {q : ℕ} (e : q = M.dim) {C : Family ℂ} (hc : Comparison C)
    {hm : Closed M} {a : ScalarForm M ℂ q} {y : Cl M ℤ q} (hi : IntegralImage C hm a y)
    {k : ℝ} (he : integrateForm o P (top e a) = (k : ℂ)) :
    ∀ z : IC M q, Fundamental o (e ▸ z) → ∀ c : IC M q →ₗ[ℤ] ℤ,
      Rep y (fun s => c (Finsupp.single s 1)) → k = (c z : ℝ) := by
  subst q
  intro z hz c hr
  obtain ⟨w,hw,cast⟩ := hi
  let b : SC M ℂ M.dim := (Int.castRingHom ℂ).toAddMonoidHom.toIntLinearMap.comp c
  have hn := (evaluate_numbers C hc M hm).2 o P z hz a w hw b (cast _ hr)
  have hcast : (k : ℂ) = (c z : ℂ) := he.symm.trans hn
  exact_mod_cast hcast

theorem reduction
    (split : ∀ {M : Manifold}, Closed M → ∀ d o g P, SplitIntegrals (M := M) d o g P)
    (trace : ∀ {M : Manifold}, Closed M → ∀ d o (_g : RiemannianMetric M) P, TraceIntegrals (M := M) d o P) :
    statement := by
  obtain ⟨C,hC,classes⟩ := compare_classes
  refine ⟨C,hC,?_⟩
  intro M hm d o g P E h D hd L hL
  obtain ⟨S,hs⟩ := starExists d o g (curv L)
  obtain ⟨T,ht,hc,hw⟩ := trace hm d o g P hd L hL
  have hsplit : SplitIntegrals d o g P := split hm d o g P
  obtain ⟨he,hk⟩ := hsplit hd L S hs
  obtain ⟨ha,hb⟩ := nonnegParts d o g P L hs
  obtain ⟨bound,anti,self⟩ := arithmetic ha hb he hk
  have hym := minimizer hm d o g P hd L (boundOfSplit d o g P hsplit)
  refine ⟨number d o P D,S,T,hs,ht,?_,hc,hw,?_,hk,bound,?_,?_⟩
  · intro V u μ
    have hi := (classes M hm μ).1 E V u D h (compatible hd) 2
    exact ⟨hi,pairNumber o P d.symm hC hi hc⟩
  · exact (uniqueEnergy L g P hd _).mpr rfl
  · intro eq
    obtain ⟨e,k⟩ := anti (by rw [hi,eq,add_neg_cancel,smul_zero,zeroNorm])
    exact ⟨e,hym e,k⟩
  · intro eq
    obtain ⟨e,k⟩ := self (by rw [lo,eq,sub_self,smul_zero,zeroNorm])
    exact ⟨e,hym e,k⟩

open scoped Topology
open Filter
def localFrame (L : LocalData h D) (i : M) : ChernLocalFrames.FrameOn E (L.patch i) where
  opened := (L.frame i).opened
  coord := (L.frame i).coord
  smooth j := (L.frame i).smooth _
  inverse _ ho sub _ hs := coordS (L.frame i) ho sub hs

lemma coefficients (L : LocalData h D) (i x : M) (hx : x ∈ L.patch i) (v : Tangent M x) :
    ChernLocalFrames.A D (localFrame L i) x v = part (L.A i) x v := by
  ext a b : 1
  exact col_der (L.frame i) (L.represents i) x hx v a b

lemma localCurvature (L : LocalData h D) (x : M) (u v : Tangent M x) :
    curv L x ![u,v] = ChernLocalFrames.F D (localFrame L x) x u v := by
  have he (a b : Tangent M x) :
      C601.dir (extend x a) (C601.ev (L.A x) (extend x b)) x =
      ChernLocalFrames.dm (fun y => ChernLocalFrames.A D (localFrame L x) y (extend x b y)) x a := by
    have hEq : C601.ev (L.A x) (extend x b) =ᶠ[𝓝 x]
        fun y => ChernLocalFrames.A D (localFrame L x) y (extend x b y) := by
      filter_upwards [(L.frame x).opened.mem_nhds (L.covers x)] with y hy
      exact (coefficients L x y hy _).symm
    rw [C601.dir_congr hEq, C601.dir, C601.ext_self]
    rfl
  change field (atlasOf L) L.A x x ![u,v] = _
  rw [field_formula (connectionOf L) x x (L.covers x), ext_one, wedge_one,
    ChernLocalFrames.F,ChernLocalFrames.dA, coefficients L x x (L.covers x),
    coefficients L x x (L.covers x),he,he]
  rfl

lemma conjugateCurvature (L : LocalData h D) (x : M) :
    ∃ U : (Mat E.rank)ˣ, ∀ u v, Characteristic.bundleMatrix D x u v =
      U.val * curv L x ![u,v] * U.inv := by
  let b := localFrame L x
  let c := ChernLocalFrames.original E x
  refine ⟨⟨ChernLocalFrames.change c b x,ChernLocalFrames.change b c x,
    ChernLocalFrames.inverseChange c b x,ChernLocalFrames.inverseChange b c x⟩,?_⟩
  intro u v
  rw [ChernLocalFrames.originalF,localCurvature]
  exact ChernLocalFrames.conjugate D b c (L.covers x) (E.covers x) u v

lemma traceless (L : LocalData h D) (hs : Special L) (x : M) (v : Fin 2 → Tangent M x) :
    (curv L x v).trace = 0 := by
  have he (a b : Tangent M x) :
      (C601.dir (extend x a) (C601.ev (L.A x) (extend x b)) x).trace = 0 := by
    let f := C601.ev (L.A x) (extend x b)
    have hf : C601.S x f :=
      C601.evS (L.frame x).opened (L.represents x).1.1 (L.covers x) (C601.extVF b)
    have hz : (fun y => ∑ i, f y i i) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [(L.frame x).opened.mem_nhds (L.covers x)] with y hy
      exact hs.2 x y hy _
    change ∑ i, ChernLocalFrames.diff (fun y => f y i i) x (extend x a x) = 0
    rw [← ChernLocalFrames.csum Finset.univ (fun i y => f y i i) (fun i => hf.md i i),
      ChernLocalFrames.diff,hz.mfderiv_eq,mfderiv_const]
    rfl
  change (field (atlasOf L) L.A x x v).trace = _
  rw [field_formula (connectionOf L) x x (L.covers x), ext_one, wedge_one,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,he,he,Matrix.trace_mul_comm]
  abel

section Newton
open Polynomial

/-- Compare the quadratic terms of det(1+zA)det(1-zA) and det(1-z²A²). -/
lemma secondCoeff (A : Mat r) (ht : A.trace = 0) :
    (1 + (X : ℂ[X]) • A.map C).det.coeff 2 = -(A^2).trace / 2 := by
  let p := (1 + (X : ℂ[X]) • A.map C).det.divX.divX
  let q := (1 + (X : ℂ[X]) • (A^2).map C).det.divX.divX
  have hp (z : ℂ) : (1 + z • A).det = 1 + p.eval z * z^2 := by
    rw [Matrix.det_one_add_smul,ht,zero_mul,add_zero]
  have hd (z : ℂ) : (1 + z • A).det * (1 + (-z) • A).det =
      (1 + (-(z^2)) • (A^2)).det := by
    rw [← Matrix.det_mul,neg_smul,neg_smul,← _root_.smul_pow]
    congr 1
    rw [← sub_eq_add_neg 1 (z • A),mul_sub,mul_one,add_mul,one_mul,pow_two]
    abel
  have eq : (1 + p * X^2) * (1 + p.comp (-X) * X^2) =
      1 + (-C (A^2).trace + q.comp (-(X^2)) * X^2) * X^2 := by
    apply Polynomial.funext
    intro z
    simp only [eval_mul,eval_add,eval_one,eval_pow,eval_X,eval_comp,eval_neg,eval_C]
    have h := hd z
    rw [hp,hp,Matrix.det_one_add_smul] at h
    change _ = 1 + (A^2).trace * (-(z^2)) + q.eval (-(z^2)) * (-(z^2))^2 at h
    linear_combination h
  have e := congrArg (fun f : ℂ[X] => f.coeff 2) eq
  simp only [add_mul,mul_add,one_mul,mul_one,coeff_add,coeff_mul_X_pow',
    coeff_zero_eq_eval_zero,eval_comp,eval_neg,eval_X,eval_C,eval_mul,eval_pow] at e
  change p.coeff 0 = _
  rw [coeff_zero_eq_eval_zero]
  norm_num [coeff_zero_eq_eval_zero,eval_comp] at e
  rw [← mul_assoc (p * X^2) (p.comp (-X)) (X^2),coeff_mul_X_pow'] at e
  norm_num [coeff_zero_eq_eval_zero] at e
  linear_combination e / 2

lemma specialPoly (A : Mat r) (ht : A.trace = 0) :
    Characteristic.chernPoly 2 A = -Characteristic.characterPoly 2 A := by
  have e : Characteristic.formalMatrix A =
      (X : ℂ[X]) • (Characteristic.normFactor • A).map C := by
    ext i j : 1
    exact mul_comm _ _
  rw [Characteristic.chernPoly, e, secondCoeff _ (by rw [Matrix.trace_smul,ht,smul_zero]),
    ChernTransgression.traceCoeff, _root_.smul_pow, Matrix.trace_smul,smul_eq_mul]
  norm_num [Nat.factorial,neg_div]

end Newton

lemma traceBundle (L : LocalData h D) (hs : Special L) (x : M) (u v : Tangent M x) :
    (Characteristic.bundleMatrix D x u v).trace = 0 := by
  obtain ⟨U,hU⟩ := conjugateCurvature L x
  rw [hU, Matrix.trace_mul_comm, ← mul_assoc, U.inv_val,one_mul,traceless L hs]

lemma specialForm (L : LocalData h D) (hs : Special L) :
    Characteristic.chern D 2 = -Characteristic.chernCharacter D 2 := by
  funext x
  apply (basis x).ext_alternating
  intro t _
  by_cases he : 2*2 ≤ M.dim
  · rw [Pi.neg_apply,neg_apply,Characteristic.chern,Characteristic.chernCharacter,
      evaluate_basis _ _ _ _ he,evaluate_basis _ _ _ _ he,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← smul_neg]
    congr 1
    unfold paired Characteristic.polarize
    rw [← neg_div, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [specialPoly, mul_neg]
    rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun _ _ => traceBundle L hs x _ _
  · simp [Characteristic.chern,Characteristic.chernCharacter,Characteristic.evaluate,he]

open Support.HodgeAdjoint (countExtensions chartWeight topTransform)
lemma countReal (A : (Fin 2 ⊕ Fin 2) ≃ Fin M.dim)
    (f : (Fin 2 → Fin M.dim) → ℝ) (hf : ∀ t, ¬Function.Injective t → f t = 0) :
    (∑ σ : Equiv.Perm (Fin M.dim), f (fun i => σ (A (.inl i)))) = 2 * ∑ t, f t := by
  have e := countExtensions A (fun t => (f t : ℂ)) (fun t ht => by rw [hf t ht];simp)
  norm_num [Nat.factorial,← Complex.ofReal_sum] at e
  exact_mod_cast e

lemma isometry {F S : Form M r 2} (hs : StarOf d o g F S) (x : M) :
    formPair g tracePair S S x = formPair g tracePair F F x := by
  obtain ⟨b,hb⟩ := existsON g x
  let A : (Fin 2 ⊕ Fin 2) ≃ Fin M.dim := finSumFinEquiv.trans (finCongr d.symm)
  let B := (Equiv.sumComm (Fin 2) (Fin 2)).trans A
  let f (U : Form M r 2) (t : Fin 2 → Fin M.dim) :=
    tracePair (U x (b ∘ t)) (U x (b ∘ t))
  have hz (U : Form M r 2) (t : Fin 2 → Fin M.dim) (ht : ¬ Function.Injective t) :
      f U t = 0 := by
    simp [f,(U x).map_eq_zero_of_not_injective (b ∘ t) (fun hi => ht hi.of_comp),tracePair]
  rw [onNorm g S x b hb,onNorm g F x b hb]
  congr 1
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  change 2 * ∑ t, f S t = 2 * ∑ t, f F t
  rw [← countReal B _ (hz S),← countReal A _ (hz F)]
  apply Finset.sum_congr rfl
  intro σ _
  let c := b.reindex σ.symm
  have e := hs x c (reindexON hb σ)
  simp only [c,Module.Basis.reindex_apply,Equiv.symm_symm] at e
  change S x (b ∘ fun i => σ (B (.inl i))) = o.sign x c •
    F x (b ∘ fun i => σ (A (.inl i))) at e
  unfold f
  rw [e]
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (o.unit x c) with h|h <;>
    simp [h,tracePair]

def trMul (r : ℕ) : Mat r →ₗ[ℝ] Mat r →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun a b => (a*b).trace)
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

def traceForm (F : Form M r 2) : ScalarForm M ℂ 4 := fun x =>
  let m := MultilinearMap.domCoprod (F x).toMultilinearMap (F x).toMultilinearMap
  let L := TensorProduct.lift (trMul r)
  (4:ℝ)⁻¹ • (L.compMultilinearMap (m.domDomCongr finSumFinEquiv)).alternatization

lemma traceForm_apply (F : Form M r 2) (x : M) (v : Fin 4 → Tangent M x) :
    traceForm F x v = (wedge F F x v).trace := by
  unfold traceForm wedge
  simp only [smul_apply,MultilinearMap.alternatization_apply,Matrix.trace_smul,
    Matrix.trace_sum,Units.smul_def]
  norm_num [Nat.factorial]
  <;> rfl

lemma polTwo (a : Fin 2 → Mat r) :
    Characteristic.polarize 2 (Characteristic.characterPoly 2) a =
      Characteristic.normFactor^2 / 2 * (a 0 * a 1).trace := by
  have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅,{0},{1},{0,1}} := by decide
  unfold Characteristic.polarize
  rw [hp,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  norm_num [Finset.sum_insert,ChernTransgression.traceCoeff,Nat.factorial,
    pow_two,add_mul,mul_add,Matrix.trace_add]
  <;> rw [Matrix.trace_mul_comm (a 1) (a 0)] <;> ring

lemma characterForm (L : LocalData h D) :
    Characteristic.chernCharacter D 2 =
      (Characteristic.normFactor^2 / 2) • traceForm (curv L) := by
  funext x
  apply (basis x).ext_alternating
  intro t ht
  have he : 2*2 ≤ M.dim := by simpa using Fintype.card_le_of_injective t ht
  obtain ⟨U,hU⟩ := conjugateCurvature L x
  rw [Characteristic.chernCharacter,evaluate_basis _ _ x t he,
    Pi.smul_apply,smul_apply,traceForm_apply]
  unfold wedge
  rw [Matrix.trace_smul, Matrix.trace_sum,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  unfold paired
  rw [polTwo]
  rw [Matrix.trace_smul]
  simp only [hU,Units.smul_def,zsmul_eq_mul,Complex.real_smul,
    smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hc (a b : Mat E.rank) :
      (U.val * a * U.inv * (U.val * b * U.inv)).trace = (a*b).trace := by
    rw [← mul_assoc,← mul_assoc, mul_assoc (U.val*a),U.inv_val,mul_one,
      Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,U.inv_val,one_mul]
  rw [hc]
  let v := fun i => basis x (t (σ i))
  have hl : (fun i : Fin 2 => v (Fin.castAdd 2 i)) = ![v 0,v 1] := by
    funext i; fin_cases i <;> rfl
  have hr : (fun i : Fin 2 => v (Fin.natAdd 2 i)) = ![v 2,v 3] := by
    funext i; fin_cases i <;> rfl
  simp only [v] at hl hr
  rw [hl,hr]
  norm_num [Nat.factorial,Function.comp_def]
  <;> ring

lemma castTrace {n : ℕ} (e : 4 = n) (F : Form M r 2) (x : M) (b : Fin n → Tangent M x) :
    (e ▸ traceForm F : ScalarForm M ℂ n) x b =
      (4 : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        (F x (fun i => b (σ (Fin.cast e (Fin.castAdd 2 i)))) *
         F x (fun i => b (σ (Fin.cast e (Fin.natAdd 2 i))))).trace := by
  subst n
  unfold traceForm
  rw [smul_apply,MultilinearMap.alternatization_apply]
  rfl

lemma realTrace (a b : Mat r) (ha : aᴴ = -a) (hb : bᴴ = -b) :
    (a*b).trace = ((-tracePair a b : ℝ) : ℂ) := by
  have H := Matrix.trace_conjTranspose (a*b)
  rw [Matrix.conjTranspose_mul,ha,hb,neg_mul_neg,Matrix.trace_mul_comm] at H
  apply Complex.ext
  · simp [tracePair]
  · have h := congrArg Complex.im H
    simp at h ⊢
    <;> linarith

def sqD (g : RiemannianMetric M) (F : Form M r 2) : M → ℝ :=
  fun x => formPair g tracePair F F x
def diffD (g : RiemannianMetric M) (F S : Form M r 2) :=
  sqD g (lo F S) - sqD g (hi F S)

lemma traceDifference (a b : Mat r) :
    tracePair ((2:ℝ)⁻¹ • (a-b)) ((2:ℝ)⁻¹ • (a-b)) -
    tracePair ((2:ℝ)⁻¹ • (a+b)) ((2:ℝ)⁻¹ • (a+b)) = -tracePair a b := by
  simp only [tracePair,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul,sub_mul,mul_sub,add_mul,mul_add,Matrix.trace_add,
    Matrix.trace_sub,Complex.add_re,Complex.sub_re,Matrix.trace_mul_comm b a]
  ring

lemma diffOn (F S : Form M r 2) (x : M) (b : Frame M x) (hb : orthonormal g x b) :
    diffD g F S x = (2 : ℝ)⁻¹ * ∑ t : Fin 2 → Fin M.dim,
      -tracePair (F x (b ∘ t)) (S x (b ∘ t)) := by
  unfold diffD sqD
  rw [Pi.sub_apply,onNorm g _ x b hb,onNorm g _ x b hb,← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact traceDifference _ _

lemma traceOn {F S : Form M r 2} (hs : StarOf d o g F S)
    (sk : ∀ x v, (F x v)ᴴ = -F x v) (x : M) (b : Frame M x) (hb : orthonormal g x b) :
    top d.symm (traceForm F) x b = o.sign x b • (diffD g F S x : ℂ) := by
  have hS : hodgeStar g o x (show 2+2 = M.dim from d.symm) (S x) (F x) := by
    have H := Support.HodgeSquare.square o _ _ (hs x)
    norm_num at H
    exact H
  let f := fun t : Fin 2 → Fin M.dim => (F x (b ∘ t) * S x (b ∘ t)).trace
  let A : (Fin 2 ⊕ Fin 2) ≃ Fin M.dim := finSumFinEquiv.trans (finCongr d.symm)
  have hz (t) (ht : ¬Function.Injective t) : f t = 0 := by
    simp [f,(F x).map_eq_zero_of_not_injective (b ∘ t) (fun hi => ht hi.of_comp)]
  have hsum : (∑ t, f t) = ↑(∑ t, -tracePair (F x (b ∘ t)) (S x (b ∘ t))) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun t _ => realTrace _ _ (sk x _) (skewStar d o g hs sk x _)
  rw [top,castTrace, diffOn g F S x b hb,Complex.ofReal_mul,← hsum]
  have cnt := countExtensions A f hz
  have he : (2:ℂ) * ∑ t, f t =
      ∑ σ : Equiv.Perm (Fin M.dim), f (fun i => σ (A (.inl i))) := by
    simpa [Nat.factorial] using cnt.symm
  rw [show (↑((2 : ℝ)⁻¹) : ℂ) * ∑ t, f t = (4:ℝ)⁻¹ • (2 * ∑ t, f t) by
        rw [Complex.real_smul]; push_cast; ring,he,smul_comm (o.sign x b)]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let c := b.reindex σ.symm
  have H := hS c (reindexON hb σ)
  have hc : ⇑c = ⇑b ∘ σ := by funext i; simp [c]
  rw [← vol o hb (show orthonormal g x c from reindexON hb σ)] at H
  simp only [hc,Function.comp_apply,b.det.map_perm,Module.Basis.det_self] at H
  rw [H,mul_smul_comm,Matrix.trace_smul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;> simp [hσ] <;> exact Or.inl rfl

lemma integralTrace {F S : Form M r 2} (hs : StarOf d o g F S)
    (sk : ∀ x v, (F x v)ᴴ = -F x v) :
    integrateForm o P (top d.symm (traceForm F)) = (integral g P (diffD g F S) : ℂ) := by
  have hp (a x : M) : chartSign o a x • top d.symm (traceForm F) x (chartFrame a x) =
      ((diffD g F S x * Integration.weight g a x : ℝ) : ℂ) := by
    obtain ⟨b,hb⟩ := existsON g x
    rw [topTransform b,traceOn d o g hs sk x b hb,← chartWeight o a hb]
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  unfold integrateForm integral
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  dsimp only
  simp_rw [hp,integral_complex_ofReal]
  try rfl

lemma topScale {q : ℕ} (e : q = M.dim) (a : ScalarForm M ℂ q) (t : ℂ) :
    integrateForm o P (top e (t • a)) = t * integrateForm o P (top e a) := by
  subst q
  unfold integrateForm
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  have scale (x : M) (v : Fin M.dim → Tangent M x) (z : ℝ) :
      z • top (M := M) rfl (t • a) x v = t * (z • top (M := M) rfl a x v) := by
    change z • (t • a x v) = _
    rw [smul_comm z t];rfl
  dsimp only
  simp_rw [scale,MeasureTheory.integral_const_mul]

lemma sumD {F S : Form M r 2} (hs : StarOf d o g F S) :
    sqD g (lo F S) + sqD g (hi F S) = sqD g F := by
  funext x
  obtain ⟨b,hb⟩ := existsON g x
  have h := isometry d o g hs x
  unfold sqD
  rw [Pi.add_apply,show formPair g tracePair F F x =
      (formPair g tracePair F F x + formPair g tracePair S S x) / 2 by rw [h];ring]
  simp only [onNorm g _ x b hb,← mul_add,← Finset.sum_add_distrib,← Finset.sum_div,
    ← mul_div_assoc]
  rw [mul_div_assoc,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp only [lo,hi,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_apply,sub_apply,add_apply,
    tracePair,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,
    sub_mul,mul_sub,add_mul,mul_add,Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re]
  ring

lemma smoothTrace (hd : UnitaryConnection h D) (L : LocalData h D) :
    SmoothScalar (top d.symm (traceForm (curv L))) := by
  have ha := (((connection_independence M).1 E 2).2 D h (compatible hd)).1.1
  let t := Characteristic.normFactor^2 / 2
  have ht : t ≠ 0 := by
    unfold t Characteristic.normFactor
    exact div_ne_zero (pow_ne_zero _ (div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)))) (by norm_num)
  have hT : SmoothScalar (traceForm (curv L)) := by
    rw [show traceForm (curv L) = t⁻¹ • Characteristic.chernCharacter D 2 by
      rw [characterForm L];exact (inv_smul_smul₀ ht _).symm]
    intro U ho X hX
    exact scalarMul (show ScalarOn M U (fun _ => t⁻¹) from contMDiffOn_const) (ha U ho X hX)
  exact (show ∀ {q : ℕ} (e : q = M.dim) (a : ScalarForm M ℂ q),
      SmoothScalar a → SmoothScalar (top e a) from by
        intro q e a ha; subst q; exact ha) d.symm _ hT

lemma diffContinuous (hd : UnitaryConnection h D) (L : LocalData h D)
    {S : Form M E.rank 2} (hs : StarOf d o g (curv L) S) :
    Continuous (diffD g (curv L) S) := by
  have sk : ∀ x v, (curv L x v)ᴴ = -curv L x v :=
    fun x v => field_skew (connectionOf L) x (L.covers x) v
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨V,hv,hx,b,hb,hon⟩ := Support.HodgeAdjoint.localFrameON g x
  have hT := (smoothTrace d hd L V hv (fun i y => b y i) hb).continuousOn.continuousAt
    (hv.mem_nhds hx)
  have ho := (o.continuous V hv b hb).continuousAt (hv.mem_nhds hx)
  apply (ho.mul (Complex.continuous_re.continuousAt.comp hT)).congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds hx] with y hy
  change diffD g (curv L) S y =
    o.sign y (b y) * (top d.symm (traceForm (curv L)) y (b y)).re
  rw [traceOn d o g hs sk y _ (hon y hy),Complex.smul_re,smul_eq_mul,Complex.ofReal_re,
    ← mul_assoc,← sq,← sq_abs,o.unit,one_pow,one_mul]

lemma normalizedFactor :
    Characteristic.normFactor^2 / 2 = -((8 * Real.pi^2 : ℝ) : ℂ)⁻¹ := by
  unfold Characteristic.normFactor
  rw [div_pow,Complex.I_sq]
  push_cast
  field_simp
  <;> ring

lemma numberEq (L : LocalData h D) {S : Form M E.rank 2} (hs : StarOf d o g (curv L) S) :
    integrateForm o P (top d.symm (Characteristic.chernCharacter D 2)) =
      -(number d o P D : ℂ) ∧
    integral g P (diffD g (curv L) S) = 8 * Real.pi^2 * number d o P D := by
  have sk : ∀ x v, (curv L x v)ᴴ = -curv L x v :=
    fun x v => field_skew (connectionOf L) x (L.covers x) v
  unfold number
  rw [characterForm L,topScale,integralTrace d o g P hs sk,normalizedFactor,
    ← Complex.ofReal_inv,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re]
  constructor
  · simp
  · field_simp

include hm in
lemma splitProof : SplitIntegrals d o g P := by
  intro E h D hd L S hs
  have hsum := sumD d o g hs
  have hreg : Regular g P (sqD g (curv L)) :=
    convergence hm (atlasOf L) g P L.A (connectionOf L)
  obtain ⟨G,hg⟩ := matching g
  have hdiff : Regular g P (diffD g (curv L) S) :=
    regular_continuous hm G hg _ (diffContinuous d o g hd L hs)
  rw [← hsum] at hreg
  let a := sqD g (lo (curv L) S)
  let b := sqD g (hi (curv L) S)
  change Regular g P (a+b) at hreg
  change Regular g P (a-b) at hdiff
  have ha : Regular g P a := by
    have H := (hreg.add hdiff).scale (2:ℝ)⁻¹
    rwa [show (2:ℝ)⁻¹ • (a+b+(a-b)) = a by module] at H
  have hb : Regular g P b := by
    have H := hreg.sub ha
    rwa [add_sub_cancel_left] at H
  constructor
  · exact (sum_step ha hb).2.symm.trans (congrArg (integral g P) hsum)
  · rw [← (numberEq d o g P L hs).2]
    change integral g P a - integral g P b = integral g P (a-b)
    have H := (sum_step ha (hb.scale (-1))).2
    rw [(scale_step hb (-1)).2] at H
    simpa [sub_eq_add_neg] using H.symm

include g in
lemma traceProof : TraceIntegrals d o P := by
  intro E h D hd L hL
  obtain ⟨S,hs⟩ := starExists d o g (curv L)
  have sk : ∀ x v, (curv L x v)ᴴ = -curv L x v :=
    fun x v => field_skew (connectionOf L) x (L.covers x) v
  obtain ⟨hc,hi⟩ := numberEq d o g P L hs
  refine ⟨traceForm (curv L),traceForm_apply _,?_,?_⟩
  · rw [specialForm L hL,← neg_one_smul ℂ (Characteristic.chernCharacter D 2),
      topScale,hc,neg_mul_neg,one_mul]
  · rw [integralTrace d o g P hs sk,hi]

theorem charge : statement :=
  reduction (fun hm d o g P => splitProof hm d o g P)
    (fun _ d o g P => traceProof d o g P)

end IndexGeometry.GEO12.Charge
