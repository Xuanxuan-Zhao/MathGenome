import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.FiniteBetti
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureAdjoints
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamCompare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeAdjoint
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.GEO12.SignatureTrace
open LinearMap Module
set_option maxHeartbeats 600000

lemma phase_succ (p : ℕ) : phase (p+1) = (-1 : ℂ)^p * phase p := by
  unfold phase
  rw [← Nat.choose_two_right, ← Nat.choose_two_right,
    Nat.choose_succ_succ' p 1, Nat.choose_one_right, pow_add]

private lemma sign_square (d : ℕ) : (-1 : ℂ)^d * (-1)^d = 1 := by
  rw [← pow_add, Even.neg_one_pow ⟨d,rfl⟩]

lemma volume_aux (w : List Bool) (r : ℕ) :
    volumeCoeff r w = (-1 : ℂ)^((r + degree w)*w.length) * phase (degree w) * starCoeff w := by
  induction w generalizing r with
  | nil => simp [volumeCoeff, degree, phase, starCoeff]
  | cons b w ih =>
    cases b
    · have h : degree (false :: w) = degree w := by simp [degree]
      rw [volumeCoeff, ih, h, starCoeff, List.length_cons, Nat.mul_add, Nat.mul_one,
        pow_add _ (_ * w.length), pow_add _ r (degree w)]
      simp only [Bool.toNat_false, Nat.add_zero]
      linear_combination (norm := ring) -((-1 : ℂ)^((r+degree w)*w.length) *
        (-1)^r * phase (degree w) * starCoeff w) * sign_square (degree w)
    · have h : degree (true :: w) = degree w + 1 := by simp [degree]
      rw [volumeCoeff, ih, h, starCoeff, List.length_cons, Nat.mul_add, Nat.mul_one,
        phase_succ, pow_add _ (_ * w.length), show r + (degree w + 1) = r + 1 + degree w by omega,
        pow_add _ (r+1) (degree w)]
      simp only [Bool.toNat_true]
      linear_combination (norm := ring) -((-1 : ℂ)^((r+1+degree w)*w.length) *
        (-1)^(r+1) * phase (degree w) * starCoeff w) * sign_square (degree w)

theorem volume : Expected.volume := by
  constructor
  · intro w h
    rw [volume_aux, Even.neg_one_pow (h.mul_left _), one_mul]
  · intro k
    induction k with
    | zero => simp [phase]
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, Complex.I_sq, phase_succ, phase_succ,
        pow_succ, Even.neg_one_pow (even_two.mul_right k)]
      convert ih using 1
      ring

theorem cancellation : Expected.cancellation := by
  intro U W _ _ _ _ _ _ f h
  let a := h.comp (snd ℂ U W)
  let b := f.comp (fst ℂ U W)
  have he : a.prod b = (inl ℂ U W).comp a + (inr ℂ U W).comp b := by
    ext <;> simp
  change trace ℂ _ (a.prod b) = _
  rw [he,map_add,trace_comp_comm',trace_comp_comm' b]
  have ha : a.comp (inl ℂ U W) = 0 := by ext; simp [a]
  have hb : b.comp (inr ℂ U W) = 0 := by ext; simp [b]
  rw [ha,hb,map_zero,map_zero,add_zero]

theorem complexification : Expected.complexification := by
  intro V _ _ _ S
  exact trace_baseChange S ℂ

section
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (S : Module.End K V) (h : ∀ x, S (S x) = x)
include h

lemma projections :
    IsProj (S - LinearMap.id).ker ((2 : K)⁻¹ • (LinearMap.id + S)) ∧
    IsProj (S + LinearMap.id).ker ((2 : K)⁻¹ • (LinearMap.id - S)) := by
  constructor
  · constructor
    · intro x
      simp [h, add_comm]
    · intro x hx
      simp [sub_eq_zero] at hx
      simp only [LinearMap.smul_apply, LinearMap.add_apply, id_apply, hx, ← two_smul K x]
      exact inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0) x
  · constructor
    · intro x
      simp [h]
    · intro x hx
      simp at hx
      have e : S x = -x := eq_neg_of_add_eq_zero_left hx
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, id_apply, e, sub_neg_eq_add, ← two_smul K x]
      exact inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0) x

lemma trace_involution [FiniteDimensional K V] :
    trace K V S = (finrank K (S - LinearMap.id).ker : K) -
      finrank K (S + LinearMap.id).ker := by
  obtain ⟨a,b⟩ := projections S h
  rw [← a.trace, ← b.trace, ← map_sub]
  congr 1
  rw [← smul_sub, show (LinearMap.id + S) - (LinearMap.id - S) = (2 : K) • S by
    rw [two_smul]; abel]
  symm; exact inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0) S

end

lemma signature_trace {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : Module.End ℝ V) (h : ∀ x, S (S x) = x) (B : LinearMap.BilinForm ℝ V)
    (pos : ∀ x, x ≠ 0 → 0 < B x (S x)) :
    trace ℝ V S = (TOP08.signature B : ℝ) := by
  let P := (S - LinearMap.id).ker
  let N := (S + LinearMap.id).ker
  have hp (x : V) (hx : x ∈ P) : S x = x := sub_eq_zero.mp hx
  have hn (x : V) (hx : x ∈ N) : S x = -x := eq_neg_of_add_eq_zero_left hx
  have p (x : V) (hx : x ∈ P) (ne : x ≠ 0) : 0 < B.toQuadraticMap x := by
    change 0 < B x x
    simpa only [hp x hx] using pos x ne
  have n (x : V) (hx : x ∈ N) (ne : x ≠ 0) : 0 < (-B.toQuadraticMap) x := by
    change 0 < -(B x x)
    simpa only [hn x hx, map_neg] using pos x ne
  have lo := le_sigPos_of_posDef B.toQuadraticMap (V := P)
    (fun x hx => p x x.property (by simpa using hx))
  have ln := le_sigNeg_of_negDef B.toQuadraticMap (V := N)
    (fun x hx => n x x.property (by simpa using hx))
  have up := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := B.toQuadraticMap) (V := N) (by
    intro x hx
    by_cases he : x = 0
    · simp [he]
    exact (neg_pos.mp (n x hx he)).le)
  have un := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -B.toQuadraticMap) (V := P) (by
    intro x hx
    by_cases he : x = 0
    · simp [he]
    exact neg_nonpos.mpr (p x hx he).le)
  rw [sigPos_neg] at un
  have co := (projections S h).1.isCompl
  have eq : ((2:ℝ)⁻¹ • (LinearMap.id + S)).ker = N := by
    ext x
    simp [N, add_comm, -smul_add]
  rw [eq] at co
  have dim : finrank ℝ P + finrank ℝ N = finrank ℝ V :=
    Submodule.finrank_add_eq_of_isCompl co
  rw [trace_involution S h, TOP08.signature, show sigPos B.toQuadraticMap = finrank ℝ P by omega,
    show sigNeg B.toQuadraticMap = finrank ℝ N by omega]
  simp [P,N]


lemma phase_add (p q : ℕ) :
    phase (p+q) = phase p * phase q * (-1 : ℂ)^(p*q) := by
  induction q with
  | zero => simp [phase]
  | succ q ih =>
    rw [← Nat.add_assoc, phase_succ, ih, phase_succ, Nat.mul_succ, pow_add, pow_add]
    ring

lemma phase_four (k : ℕ) : phase (4*k) = 1 := by
  have e := volume.2 (2*k)
  rw [← mul_assoc, show 2*2 = (4:ℕ) by decide, pow_mul, show Complex.I ^ 4 = 1 by
    rw [show 4 = 2*2 by decide,pow_mul,Complex.I_sq]; norm_num, one_pow, one_mul] at e
  exact e

open _root_.IndexGeometry.GEO12.Geometry Forms Support.HodgeSquare
variable {M : Manifold} {g : RiemannianMetric M} {o : Orientation M} {k : ℕ}

lemma middle_involution (e : 2*k+2*k=M.dim)
    {V : Submodule ℝ (ScalarForm M ℝ (2*k))} (S : Module.End ℝ V)
    (hs : ∀ u : V, StarPair g o e u.val (S u).val) (u : V) : S (S u) = u := by
  apply Subtype.ext
  funext x
  have h := square o e _ (hs u x)
  rw [Even.neg_one_pow ((even_two.mul_right k).mul_right _), one_smul] at h
  exact uniqueStar o e _ (hs (S u) x) h

lemma gamma_square (hd : M.dim = 4*k) {u v w : Total M}
    (hu : ∀ p, M.dim < p → u p = 0) (hv : Gamma g o k u v) (hw : Gamma g o k v w) :
    w = u := by
  funext p
  by_cases hp : M.dim < p
  · rw [hu p hp,hw.1 p hp]
  let q := M.dim - p
  have e : p+q=M.dim := by dsimp [q]; omega
  have d : q+p=M.dim := by omega
  obtain ⟨a,ha,hv'⟩ := hv.2 p q e
  obtain ⟨b,hb,hw'⟩ := hw.2 q p d
  rw [hv'] at hb
  have he : b = (Complex.I^(2*k) * phase p) • ((-1:ℝ)^(p*q) • u p) := by
    funext x
    apply uniqueStar o d _ (hb x)
    intro c hc
    have h := square o e _ (ha x) c hc
    simp only [Pi.smul_apply, _root_.smul_apply] at h ⊢
    rw [h, smul_comm]
  have sign : (Complex.I^(2*k) * phase q) * (Complex.I^(2*k) * phase p) *
      (-1 : ℂ)^(p*q) = 1 := by
    have h := phase_add p q
    rw [e,hd,phase_four] at h
    rw [pow_mul,Complex.I_sq]
    linear_combination phase p * phase q * (-1 : ℂ)^(p*q) * sign_square k - h
  rw [hw',he,smul_smul, ← Complex.coe_smul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,smul_smul,sign,one_smul]

open scoped TensorProduct

/-- Reduction to the geometric decomposition into degrees below, above,
and equal to the middle, in that order. -/
lemma trace_decomposition {V H U W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℝ V] [FiniteDimensional ℂ H]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (S : Module.End ℝ V) (G : Module.End ℂ H)
    (e : H ≃ₗ[ℂ] (U × W) × (ℂ ⊗[ℝ] V))
    (f : U →ₗ[ℂ] W) (h : W →ₗ[ℂ] U)
    (he : ∀ x, e (G x) = ((h (e x).1.2, f (e x).1.1), S.baseChange ℂ (e x).2)) :
    trace ℂ H G = (trace ℝ V S : ℂ) := by
  let A := (h.comp (snd ℂ U W)).prod (f.comp (fst ℂ U W))
  have E : e.conj G = A.prodMap (S.baseChange ℂ) := by
    apply LinearMap.ext
    intro x
    change e (G (e.symm x)) = _
    rw [he,e.apply_symm_apply]
    rfl
  rw [← trace_conj' G e, E, trace_prodMap', show trace ℂ _ A = 0 from cancellation f h,
    zero_add, complexification S]


open DeRhamCompare TOP05.ProductSpec
open Specs.Geo0702.Euler.DeRhamBridge (singularRing)
set_option backward.isDefEq.respectTransparency false
section
variable {p q : ℕ}

lemma change_cocycle (x : Z ℝ M p) (a : SC M ℝ p)
    (ha : Coboundary p (a - representative M ℝ p x)) :
    ∃ y : Z ℝ M p, representative M ℝ p y = a ∧ classOf y = classOf x := by
  have hd : d (a - representative M ℝ p x) = 0 := by
    cases p with
    | zero => rw [show a - representative M ℝ 0 x = 0 from ha]; rfl
    | succ p =>
      obtain ⟨b,hb⟩ := ha
      rw [← hb,TOP05.ProductSpec.d,TOP05.ProductSpec.d,LinearMap.comp_assoc,P202.SingularChains.boundary_squared]
      exact comp_zero _
  rw [show d (a - representative M ℝ p x) = d a - d (representative M ℝ p x) from rfl,
    representative_closed,sub_zero] at hd
  obtain ⟨y,hy⟩ := representative_surjective a hd
  exact ⟨y,hy,(classOf_eq _ _).mpr (hy.symm ▸ ha)⟩

def evalClass (z : IC M q) (hz : Cycle q z) : H M ℝ q →ₗ[ℝ] ℝ where
  toFun x := realize x z
  map_add' x y := by
    have h := coboundary_eval (realize_linear x y 1) hz
    simp only [one_smul,LinearMap.sub_apply,LinearMap.add_apply,sub_eq_zero] at h
    exact h
  map_smul' r x := by
    have h₀ : realize (0 : H M ℝ q) z = 0 :=
      coboundary_eval ((representative_exact _).mp (class_liftClass _)) hz
    have h := coboundary_eval (realize_linear x 0 r) hz
    simp only [add_zero,LinearMap.sub_apply,LinearMap.add_apply,h₀,LinearMap.smul_apply,
      sub_eq_zero] at h
    exact h

lemma eval_product (z : IC M (p+q)) (hz : Cycle (p+q) z) (x : Z ℝ M p) (y : Z ℝ M q) :
    evalClass z hz ((singularRing (TopCat.of M)).product p q (classOf x) (classOf y)) =
      cup (LinearMap.mul ℤ ℝ) rfl (representative M ℝ p x) (representative M ℝ q y) z := by
  obtain ⟨c,hc,he⟩ := product_representative (singularRing (TopCat.of M)) x y
  rw [← hc, ← he]
  exact sub_eq_zero.mp (coboundary_eval ((classOf_eq _ _).mp (class_liftClass (classOf c))) hz)


lemma pairing_exists {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (e : p+p=n) (z : IC M n) (hz : Cycle n z) (f : V → Z ℝ M p)
    (F : V →ₗ[ℝ] H M ℝ p) (hf : ∀ x, F x = classOf (f x)) :
    ∃ B : LinearMap.BilinForm ℝ V, ∀ x y (a b : SC M ℝ p),
      Coboundary p (a - representative M ℝ p (f x)) →
      Coboundary p (b - representative M ℝ p (f y)) →
      B x y = cup (LinearMap.mul ℤ ℝ) e a b z := by
  subst n
  let P := (singularRing (TopCat.of M)).product p p
  let B : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ
    (fun x y => evalClass z hz (P (F x) (F y)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  refine ⟨B,?_⟩
  intro x y a b ha hb
  obtain ⟨u,rfl,hu⟩ := change_cocycle _ a ha
  obtain ⟨v,rfl,hv⟩ := change_cocycle _ b hb
  change evalClass z hz (P (F x) (F y)) = _
  rw [hf,hf,← hu,← hv]
  exact eval_product z hz u v

open private cb_linear from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamCompare

lemma closed_classes {K : Type} [RCLike K] (h : Closed M)
    (V : Submodule K (ScalarForm M K p)) (cl : ∀ x : V, DeRham x.val 0)
    {R : Family K} (r : Comparison R) :
    ∃ (f : V → Z K M p) (F : V →ₗ[K] H M K p),
      (∀ x, representative M K p (f x) = R M h p x.val) ∧
      ∀ x, F x = classOf (f x) := by
  choose f hf using fun x : V => representative_surjective _ (r.cocycle M h p _ (cl x))
  have lin (x y : V) (k : K) :
      classOf (f (k • x + y)) = k • classOf (f x) + classOf (f y) := by
    unfold classOf
    rw [← map_smul, ← map_add]
    apply (classOf_eq _ _).mpr
    rw [map_add, map_smul, hf, hf, hf]
    exact (r.linear M h p _ _ k (cl x) (cl y)).2
  have add (x y : V) : classOf (f (x + y)) = classOf (f x) + classOf (f y) := by
    simpa using lin x y 1
  let F : V →ₗ[K] H M K p :=
    { toFun := fun x => classOf (f x)
      map_add' := add
      map_smul' := fun k x => by
        have a := lin x 0 k
        have zer : classOf (f 0) = 0 := by
          have b := add 0 0
          rw [zero_add] at b
          exact add_left_cancel ((add_zero _).trans b) |>.symm
        rw [add_zero,zer,add_zero] at a
        exact a }
  exact ⟨f,F,hf,fun _ => rfl⟩

lemma cup_of_representatives (h : Closed M) (e : p+p=M.dim) (z : IC M M.dim)
    (hz : Cycle M.dim z) (V : Submodule ℝ (ScalarForm M ℝ p))
    (cl : ∀ x : V, DeRham x.val 0)
    (inj : ∀ x y : V, Exact p (x.val - y.val) → x = y)
    (sur : ∀ a : ScalarForm M ℝ p, DeRham a 0 → ∃ x : V, Exact p (a - x.val))
    {R : Family ℝ} (r : Comparison R) :
    ∃ B : LinearMap.BilinForm ℝ V, CupModel e z V B ∧
      ∀ x y : V, B x y = cup (LinearMap.mul ℤ ℝ) e (R M h p x.val) (R M h p y.val) z := by
  obtain ⟨f,F,hf,hF⟩ := closed_classes h V cl r
  obtain ⟨B,hB⟩ := pairing_exists e z hz f F hF
  simp only [hf] at hB
  have zero (a : SC M ℝ p) : Coboundary p (a - a) := by
    rw [sub_self]
    cases p <;> simp [Coboundary]
    exact ⟨0,rfl⟩
  refine ⟨B,⟨fun x => R M h p x.val,fun x => r.cocycle M h p _ (cl x),
    fun x y k => (r.linear M h p _ _ k (cl x) (cl y)).2,?_,?_,hB⟩,
    fun x y => hB x y _ _ (zero _) (zero _)⟩
  · intro x
    change Coboundary p (R M h p x.val) ↔ x = 0
    rw [← hf, ← representative_exact]
    change classOf (f x) = 0 ↔ x = 0
    rw [← hF]
    refine ⟨fun hx => inj x 0 ?_,fun hx => hx ▸ map_zero F⟩
    apply (r.reflects M h p _ _ (cl x) (cl 0)).mp
    rw [← hf, ← hf, ← classOf_eq]
    rw [← hF,← hF]
    exact hx.trans (map_zero F).symm
  · intro a ha
    obtain ⟨b,hb,hba⟩ := r.onto M h p a ha
    obtain ⟨x,hx⟩ := sur b hb
    have hcb := cb_linear (-1) hba ((r.reflects M h p _ _ hb (cl x)).mpr hx)
    refine ⟨x,?_⟩
    rw [neg_one_smul] at hcb
    convert hcb using 2
    abel

end

lemma cup_integral {p q : ℕ} (h : Closed M) (e : p+q=M.dim)
    {z : IC M M.dim} (hz : Fundamental o z)
    {R : Family ℝ} (r : Comparison R) {a : ScalarForm M ℝ p} {b : ScalarForm M ℝ q}
    (ha : DeRham a 0) (hb : DeRham b 0) :
    ∃ t : ScalarForm M ℝ (p+q), Wedge a b t ∧ SmoothScalar (e ▸ t : ScalarForm M ℝ M.dim) ∧
      ∀ P : ChartPartition M, cup (LinearMap.mul ℤ ℝ) e (R M h p a) (R M h q b) z =
        integrateForm o P (e ▸ t : ScalarForm M ℝ M.dim) := by
  obtain ⟨t,ht,hd,hc⟩ := r.products M h p q a b ha hb
  refine ⟨t,ht,?_⟩
  have aux {n : ℕ} (en : p+q=n) :
      SmoothScalar (en ▸ t : ScalarForm M ℝ n) ∧
      Coboundary n (R M h n (en ▸ t) -
        cup (LinearMap.mul ℤ ℝ) en (R M h p a) (R M h q b)) := by
    subst n
    exact ⟨hd.1,hc⟩
  obtain ⟨hs,he⟩ := aux e
  refine ⟨hs,fun P => ?_⟩
  exact (sub_eq_zero.mp (coboundary_eval he hz.1)).symm.trans
    (r.integral M h o P z hz _ hs).2

lemma index_from_trace {H : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (G : Module.End ℂ H) (h : ∀ u, G (G u) = u) (n : ℤ) (he : trace ℂ H G = (n : ℂ)) :
    (finrank ℂ (G - LinearMap.id).ker : ℤ) - finrank ℂ (G + LinearMap.id).ker = n := by
  rw [trace_involution G h] at he
  exact_mod_cast he


open private cb_linear from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamCompare

lemma closed_zero {K : Type} [RCLike K] (h : Closed M) {R : Family K} (r : Comparison R) (p : ℕ) :
    DeRham (0 : ScalarForm M K p) 0 := by
  obtain ⟨a,ha,_⟩ := r.onto M h p 0 rfl
  simpa using (r.linear M h p a a (-1) ha ha).1

lemma positive_exact_zero {p q : ℕ} (h : Closed M) (e : p+q=M.dim)
    {z : IC M M.dim} (hz : Fundamental o z) (u : ScalarForm M ℝ p) (v : ScalarForm M ℝ q)
    (hu₀ : DeRham u 0) (hv : DeRham v 0) (ex : Exact p u)
    (pos : u ≠ 0 → ∀ t, Wedge u v t → SmoothScalar (e ▸ t : ScalarForm M ℝ M.dim) →
      ∃ P : ChartPartition M, 0 < integrateForm o P (e ▸ t : ScalarForm M ℝ M.dim)) : u = 0 := by
  obtain ⟨R,_,r,_⟩ := comparison.2
  by_contra ne
  obtain ⟨t,ht,hsm,he⟩ := cup_integral h e hz r hu₀ hv
  obtain ⟨P,hp⟩ := pos ne t ht hsm
  rw [← he P] at hp
  have hu := (r.reflects M h p u 0 hu₀ (closed_zero h r p)).mpr (by rwa [sub_zero])
  have h₀ := (r.linear M h p 0 0 1 (closed_zero h r p) (closed_zero h r p)).2
  simp only [one_smul,add_zero, sub_add_cancel_left] at h₀
  have hc : Coboundary p (R M h p u) := by
    have hh := cb_linear (-1) h₀ hu
    simp only [neg_one_smul,neg_neg] at hh
    convert hh using 2
    abel
  obtain ⟨a,ha⟩ := representative_surjective _ (r.cocycle M h p _ hu₀)
  obtain ⟨b,hb⟩ := representative_surjective _ (r.cocycle M h q _ hv)
  have hca : classOf a = 0 := (representative_exact a).mpr (by rwa [ha])
  have zero {n : ℕ} (d : p+q=n) (w : IC M n) (hw : Cycle n w) :
      cup (LinearMap.mul ℤ ℝ) d (representative M ℝ p a) (representative M ℝ q b) w = 0 := by
    subst n
    rw [← eval_product w hw,hca,map_zero,LinearMap.zero_apply,map_zero]
  have H := zero e z hz.1
  rw [ha,hb] at H
  exact hp.ne H.symm

lemma unique_of_positive (h : Closed M) (e : 2*k+2*k=M.dim)
    {z : IC M M.dim} (hz : Fundamental o z)
    (V : Submodule ℝ (ScalarForm M ℝ (2*k))) (S : Module.End ℝ V)
    (cl : ∀ u : V, DeRham u.val 0)
    (pos : ∀ u : V, u ≠ 0 → ∀ t, Wedge u.val (S u).val t →
      SmoothScalar (e ▸ t : ScalarForm M ℝ M.dim) →
      ∃ P : ChartPartition M, 0 < integrateForm o P (e ▸ t : ScalarForm M ℝ M.dim))
    (x y : V) (ex : Exact (2*k) (x.val-y.val)) : x = y := by
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact positive_exact_zero h e hz (x-y).val (S (x-y)).val (cl _) (cl _) ex
    (fun ne => pos _ (fun he => ne (congrArg Subtype.val he)))

/-- Assemble the index equality from the analytic Hodge identification,
positivity of the wedge norm and the computed middle trace. -/
lemma index_of_trace
    (h : Closed M) (hd : M.dim = 4*k) (e : 2*k+2*k=M.dim)
    {z : IC M M.dim} (hz : Fundamental o z)
    (V : Submodule ℝ (ScalarForm M ℝ (2*k))) (S : Module.End ℝ V)
    (L : Submodule ℂ (Total M)) (G : Module.End ℂ L)
    [FiniteDimensional ℝ V] [FiniteDimensional ℂ L]
    (hv : ∀ u, u ∈ V ↔ DeRham u 0 ∧ ∃ v, StarPair g o e u v ∧ DeRham v 0)
    (hs : ∀ u : V, StarPair g o e u.val (S u).val)
    (sur : ∀ a : ScalarForm M ℝ (2*k), DeRham a 0 → ∃ x : V, Exact (2*k) (a - x.val))
    (pos : ∀ u : V, u ≠ 0 → ∀ t, Wedge u.val (S u).val t →
      SmoothScalar (e ▸ t : ScalarForm M ℝ M.dim) →
      ∃ P : ChartPartition M, 0 < integrateForm o P (e ▸ t : ScalarForm M ℝ M.dim))
    (hl : ∀ u, u ∈ L ↔ Kernel g o u)
    (hg : ∀ u : L, Gamma g o k u.val (G u).val)
    (tr : trace ℂ L G = (trace ℝ V S : ℂ)) :
    ∃ B : LinearMap.BilinForm ℝ V, CupModel e z V B ∧ (∀ u, G (G u) = u) ∧
      trace ℂ L G = (trace ℝ V S : ℂ) ∧
      trace ℝ V S = (TOP08.signature B : ℝ) ∧
      (finrank ℂ (G - LinearMap.id).ker : ℤ) -
        finrank ℂ (G + LinearMap.id).ker = TOP08.signature B := by
  obtain ⟨R,_,r,_⟩ := comparison.2
  have cl (x : V) := ((hv x.val).mp x.property).1
  have inj := unique_of_positive h e hz V S cl pos
  obtain ⟨B,model,hB⟩ := cup_of_representatives h e z hz.1 V cl inj sur r
  have hG (x : L) : G (G x) = x := by
    apply Subtype.ext
    exact gamma_square hd ((hl _).mp x.property).2.1 (hg x) (hg (G x))
  have sig : trace ℝ V S = (TOP08.signature B : ℝ) := by
    apply signature_trace S (middle_involution e S hs) B
    intro u hu
    obtain ⟨t,ht,hsm,eq⟩ := cup_integral h e hz r (cl u) (cl (S u))
    obtain ⟨P,hp⟩ := pos u hu t ht hsm
    rw [hB,eq P]
    exact hp
  refine ⟨B,model,hG,tr,sig,index_from_trace G hG _ ?_⟩
  rw [tr,sig]
  simp


section
variable {K : Type} [RCLike K] {p q : ℕ}

/-- Construct the linear star directly from the pointwise graph. -/
lemma linear_star (g : RiemannianMetric M) (o : Orientation M) (e : p+q=M.dim) :
    ∃ T : ScalarForm M K p →ₗ[K] ScalarForm M K q, ∀ u, StarPair g o e u (T u) := by
  choose F hF using fun (u : ScalarForm M K p) (x : M) =>
    (starSquare g o x e (u x)).1.exists
  refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ },hF⟩
  · intro a b
    funext x
    apply uniqueStar o e _ (hF (a+b) x)
    intro c hc
    simp only [Pi.add_apply, _root_.add_apply, hF a x c hc, hF b x c hc, smul_add]
  · intro k a
    funext x
    apply uniqueStar o e _ (hF (k • a) x)
    intro c hc
    simp only [Pi.smul_apply, _root_.smul_apply, RingHom.id_apply, hF a x c hc]
    rw [smul_comm]

lemma harmonic_space (h : Closed M) {R : Family K} (r : Comparison R)
    (g : RiemannianMetric M) (o : Orientation M) (e : p+q=M.dim) :
    ∃ V : Submodule K (ScalarForm M K p), ∀ u, u ∈ V ↔
      DeRham u 0 ∧ ∃ v, StarPair g o e u v ∧ DeRham v 0 := by
  obtain ⟨T,ht⟩ := linear_star (K := K) g o e
  let C (n : ℕ) : Submodule K (ScalarForm M K n) :=
    { carrier := {u | DeRham u 0}
      zero_mem' := closed_zero h r n
      add_mem' := fun {a b} ha hb => by simpa using (r.linear M h n a b 1 ha hb).1
      smul_mem' := fun k a ha => by
        simpa using (r.linear M h n a 0 k ha (closed_zero h r n)).1 }
  refine ⟨C p ⊓ (C q).comap T,fun u => ⟨fun hu => ⟨hu.1, T u, ht u, hu.2⟩,?_⟩⟩
  rintro ⟨hu,v,hv,hc⟩
  have H : T u = v := funext fun x => uniqueStar o e _ (ht u x) (hv x)
  exact ⟨hu,show DeRham (T u) 0 by rwa [H]⟩

lemma middle_star (e : 2*k+2*k=M.dim)
    (V : Submodule K (ScalarForm M K (2*k)))
    (hv : ∀ u, u ∈ V ↔ DeRham u 0 ∧ ∃ v, StarPair g o e u v ∧ DeRham v 0) :
    ∃ S : Module.End K V, ∀ u : V, StarPair g o e u.val (S u).val := by
  obtain ⟨T,ht⟩ := linear_star (K := K) g o e
  have maps (u : V) : T u.val ∈ V := by
    obtain ⟨hu,v,hv',hc⟩ := (hv _).mp u.property
    have H : T u.val = v := funext fun x => uniqueStar o e _ (ht _ x) (hv' x)
    rw [H,hv]
    refine ⟨hc,u.val,?_,hu⟩
    intro x
    have h := square o e _ (hv' x)
    rw [Even.neg_one_pow ((even_two.mul_right k).mul_right _), one_smul] at h
    exact h
  exact ⟨(T.comp V.subtype).codRestrict V maps, fun u => ht u.val⟩

end

section Degrees
variable {K : Type} [RCLike K] {p q : ℕ}

def Harmonic (g : RiemannianMetric M) (o : Orientation M) (e : p+q=M.dim)
    (u : ScalarForm M K p) :=
  DeRham u 0 ∧ ∃ v, StarPair g o e u v ∧ DeRham v 0

lemma part_star {e : p+q=M.dim} {u : ScalarForm M ℂ p} {v : ScalarForm M ℂ q}
    (hv : StarPair g o e u v) (L : ℂ →L[ℝ] ℝ) :
    StarPair g o e (part L u) (part L v) := by
  intro x b hb
  rw [part_apply, hv x b hb, map_smul, part_apply]

lemma harmonic_parts (e : p+q=M.dim) (u : ScalarForm M ℂ p) :
    Harmonic g o e u ↔ Harmonic g o e (part Complex.reCLM u) ∧
      Harmonic g o e (part Complex.imCLM u) := by
  obtain ⟨T,hT⟩ := linear_star (K := ℂ) g o e
  constructor
  · rintro ⟨hu,v,hs,hv⟩
    obtain ⟨a,b⟩ := (closed_parts u).mp hu
    obtain ⟨c,d⟩ := (closed_parts v).mp hv
    exact ⟨⟨a,_,part_star hs _,c⟩,b,_,part_star hs _,d⟩
  · rintro ⟨⟨a,v,hv,c⟩,b,w,hw,d⟩
    have hr : part Complex.reCLM (T u) = v :=
      funext fun x => uniqueStar o e _ (part_star (hT u) _ x) (hv x)
    have hi : part Complex.imCLM (T u) = w :=
      funext fun x => uniqueStar o e _ (part_star (hT u) _ x) (hw x)
    refine ⟨(closed_parts _).mpr ⟨a,b⟩,_,hT u,(closed_parts _).mpr ?_⟩
    rw [hr,hi]
    exact ⟨c,d⟩

open TensorProduct in
lemma tensor_parts {V : Type} [AddCommGroup V] [Module ℝ V] (t : ℂ ⊗[ℝ] V) :
    ∃ x y : V, t = (1:ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨x,y,rfl⟩ := ha
    obtain ⟨z,w,rfl⟩ := hb
    exact ⟨x+z,y+w,by rw [tmul_add,tmul_add]; abel⟩
  | tmul a x =>
    refine ⟨a.re • x,a.im • x,?_⟩
    rw [← smul_tmul,← smul_tmul,← add_tmul,Complex.real_smul,Complex.real_smul,
      mul_one,Complex.re_add_im]

lemma star_complexification (e : p+p=M.dim)
    {V : Submodule ℝ (ScalarForm M ℝ p)} {W : Submodule ℂ (ScalarForm M ℂ p)}
    (hv : ∀ u, u ∈ V ↔ Harmonic g o e u) (hw : ∀ u, u ∈ W ↔ Harmonic g o e u)
    (S : Module.End ℝ V) (T : Module.End ℂ W)
    (hs : ∀ x : V, StarPair g o e x.val (S x).val)
    (ht : ∀ x : W, StarPair g o e x.val (T x).val) :
    ∃ E : (ℂ ⊗[ℝ] V) ≃ₗ[ℂ] W, E.conj (S.baseChange ℂ) = T := by
  have mem (a : ScalarForm M ℂ p) :
      a ∈ W ↔ part Complex.reCLM a ∈ V ∧ part Complex.imCLM a ∈ V := by
    rw [hw,harmonic_parts,hv,hv]
  let i : V →ₗ[ℝ] W :=
    { toFun := fun u => ⟨combine u.val 0, (mem _).mpr (by simp)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        apply AlternatingMap.ext
        intro v
        simp
      map_smul' := by
        intro r a
        apply Subtype.ext
        funext x
        apply AlternatingMap.ext
        intro v
        simp [Complex.real_smul] }
  let F := i.liftBaseChange ℂ
  have ev (x y : V) : (F ((1:ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y)).val =
      combine x.val y.val := by
    funext a
    apply AlternatingMap.ext
    intro v
    simp [F,i]
  have bij : Function.Bijective F := by
    constructor
    · intro a b h
      obtain ⟨x,y,rfl⟩ := tensor_parts a
      obtain ⟨z,w,rfl⟩ := tensor_parts b
      have hc := congrArg Subtype.val h
      rw [ev,ev] at hc
      have hx : x = z := Subtype.ext (by simpa using congrArg (part Complex.reCLM) hc)
      have hy : y = w := Subtype.ext (by simpa using congrArg (part Complex.imCLM) hc)
      rw [hx,hy]
    · intro a
      obtain ⟨hr,hi⟩ := (mem a.val).mp a.property
      refine ⟨_,Subtype.ext ((ev ⟨_,hr⟩ ⟨_,hi⟩).trans (combine_parts _))⟩
  let E := LinearEquiv.ofBijective F bij
  have comm (x : V) : i (S x) = T (i x) := by
    apply Subtype.ext
    funext a
    apply uniqueStar o e _ _ (ht (i x) a)
    intro b hb
    change combine (S x).val 0 a _ = _ • combine x.val 0 a _
    simpa [Complex.real_smul] using congrArg Complex.ofReal (hs x a b hb)
  refine ⟨E,?_⟩
  apply LinearMap.ext
  intro a
  obtain ⟨t,rfl⟩ := E.surjective a
  change E (S.baseChange ℂ (E.symm (E t))) = T (E t)
  rw [E.symm_apply_apply]
  change F _ = T (F t)
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul z x => simp [F,comm]


lemma trace_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, FiniteDimensional ℂ (A i)] (G : Module.End ℂ (∀ i, A i)) :
    trace ℂ _ G = ∑ i, trace ℂ (A i)
      ((LinearMap.proj i).comp (G.comp (LinearMap.single ℂ A i))) := by
  have h : G = ∑ i, (G.comp (LinearMap.single ℂ A i)).comp (LinearMap.proj i) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, comp_apply, proj_apply, single_apply, ← map_sum,
      Finset.univ_sum_single]
  conv_lhs => rw [h,map_sum]
  exact Finset.sum_congr rfl fun i _ => trace_comp_comm' _ _

lemma harmonic_star {e : p+q=M.dim} {u : ScalarForm M ℂ p} {v : ScalarForm M ℂ q}
    (hu : Harmonic g o e u) (hs : StarPair g o e u v) (hc : Closed M) :
    Harmonic g o (show q+p=M.dim by omega) v := by
  obtain ⟨h,w,hw,hd⟩ := hu
  have eq : v = w := funext fun x => uniqueStar o e _ (hs x) (hw x)
  refine ⟨eq.symm ▸ hd,((-1:ℝ)^(p*q)) • u,fun x => square o e _ (hs x),?_⟩
  obtain ⟨_,_,_,r,_⟩ := comparison.2
  have a := (r.linear M hc p u 0 (((-1:ℝ)^(p*q) : ℝ) : ℂ) h (closed_zero hc r p)).1
  rwa [add_zero,Complex.coe_smul] at a

/-- Coordinates of a total form, including zero extension past the top degree. -/
def pack (A : ∀ p, Submodule ℂ (ScalarForm M ℂ p)) :
    (∀ i : Fin (M.dim+1), A i.val) →ₗ[ℂ] Total M where
  toFun u p := if h : p < M.dim+1 then (u ⟨p,h⟩).val else 0
  map_add' u v := by
    funext p
    by_cases h : p < M.dim+1 <;> simp only [Pi.add_apply, Pi.smul_apply,RingHom.id_apply, h, ↓reduceDIte, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_zero,add_zero]
  map_smul' z u := by
    funext p
    by_cases h : p < M.dim+1 <;> simp only [Pi.add_apply, Pi.smul_apply,RingHom.id_apply, h, ↓reduceDIte, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_zero,add_zero]

lemma pack_at (A : ∀ p, Submodule ℂ (ScalarForm M ℂ p))
    (u : ∀ i : Fin (M.dim+1), A i.val) (i : Fin (M.dim+1)) :
    pack A u i.val = (u i).val := by
  change (if h : i.val < M.dim+1 then (u ⟨i.val,h⟩).val else (0 : ScalarForm M ℂ i.val)) = _
  rw [dif_pos i.isLt]

lemma pack_injective (A : ∀ p, Submodule ℂ (ScalarForm M ℂ p)) :
    Function.Injective (pack A) := by
  intro u v e
  funext i
  apply Subtype.ext
  rw [← pack_at,← pack_at,e]


lemma reversed_degree {n : ℕ} (i : Fin (n+1)) : i.rev.val+i.val=n := by
  change n+1-(i.val+1)+i.val=n
  omega

lemma degree_action (hc : Closed M) (g : RiemannianMetric M) (o : Orientation M)
    (k : ℕ) (A : ∀ p, Submodule ℂ (ScalarForm M ℂ p))
    (ha : ∀ p q (e : p+q=M.dim) u, u ∈ A p ↔ Harmonic g o e u) :
    ∃ D : Module.End ℂ (∀ i : Fin (M.dim+1), A i.val),
      (∀ u, Gamma g o k (pack A u) (pack A (D u))) ∧
      ∀ i : Fin (M.dim+1), ∀ u : (∀ j : Fin (M.dim+1), A j.val), u i.rev = 0 → D u i = 0 := by
  have aux (i : Fin (M.dim+1)) :
      ∃ T : A i.rev.val →ₗ[ℂ] A i.val, ∀ u : A i.rev.val,
        StarPair g o (reversed_degree i) u.val (T u).val := by
    have e := reversed_degree i
    obtain ⟨T,hT⟩ := linear_star (K := ℂ) g o e
    have maps (u : A i.rev.val) : T u.val ∈ A i.val :=
      (ha _ _ (by omega : i.val + i.rev.val = M.dim) _).mpr
        (harmonic_star ((ha _ _ e _).mp u.property) (hT _) hc)
    exact ⟨(T.comp (A i.rev.val).subtype).codRestrict _ maps,fun u => hT u.val⟩
  choose T ht using aux
  let D : Module.End ℂ (∀ i : Fin (M.dim+1), A i.val) :=
    LinearMap.pi fun i => (Complex.I^(2*k) * phase i.rev.val) •
      ((T i).comp (LinearMap.proj i.rev))
  have hd (u) (i : Fin (M.dim+1)) :
      D u i = (Complex.I^(2*k) * phase i.rev.val) • T i (u i.rev) := rfl
  have main (u) (i : Fin (M.dim+1)) (p : ℕ) (e : p+i.val=M.dim) :
      ∃ a, StarPair g o e (pack A u p) a ∧
        pack A (D u) i.val = (Complex.I^(2*k) * phase p) • a := by
    have z : p = i.rev.val := Nat.add_right_cancel (e.trans (reversed_degree i).symm)
    subst p
    refine ⟨(T i (u i.rev)).val,?_,?_⟩
    · rw [pack_at]
      exact ht i _
    · rw [pack_at,hd]
      rfl
  refine ⟨D,fun u => ⟨fun p hp => above_dimension hp _,fun p q e =>
    main u ⟨q,by omega⟩ p e⟩,?_⟩
  intro i u hu
  rw [hd,hu,map_zero,smul_zero]

lemma trace_degrees (hd : M.dim=4*k) (e : 2*k+2*k=M.dim)
    (A : ∀ p, Submodule ℂ (ScalarForm M ℂ p))
    [∀ i : Fin (M.dim+1), FiniteDimensional ℂ (A i.val)]
    (D : Module.End ℂ (∀ i : Fin (M.dim+1), A i.val))
    (hD : ∀ u, Gamma g o k (pack A u) (pack A (D u)))
    (zero : ∀ i : Fin (M.dim+1), ∀ u : (∀ j : Fin (M.dim+1), A j.val), u i.rev = 0 → D u i = 0)
    (T : Module.End ℂ (A (2*k))) (ht : ∀ u : A (2*k), StarPair g o e u.val (T u).val) :
    trace ℂ _ D = trace ℂ _ T := by
  let m : Fin (M.dim+1) := ⟨2*k,by omega⟩
  let B := fun i : Fin (M.dim+1) => ↥(A i.val)
  have diag : (LinearMap.proj m).comp (D.comp (LinearMap.single ℂ B m)) = T := by
    apply LinearMap.ext
    intro u
    let x := LinearMap.single ℂ B m u
    obtain ⟨a,ha,h⟩ := (hD x).2 _ _ e
    change StarPair g o e (pack A x m.val) a at ha
    rw [pack_at,show x m = u by simp [x]] at ha
    change pack A (D x) m.val = _ at h
    rw [pack_at, volume.2, one_smul] at h
    apply Subtype.ext
    exact h.trans (funext fun y => uniqueStar o e _ (ha y) (ht u y))
  rw [trace_diagonal B D, Finset.sum_eq_single m]
  · rw [diag]
  · intro i _ hi
    have ne : i.rev ≠ i := by
      intro eq
      have a := congrArg Fin.val eq
      simp only [Fin.rev] at a
      apply hi
      apply Fin.ext
      dsimp [m]
      omega
    have z : (LinearMap.proj i).comp (D.comp (LinearMap.single ℂ B i)) = 0 := by
      apply LinearMap.ext
      intro u
      apply zero
      exact Pi.single_eq_of_ne ne _
    rw [z,map_zero]
  · simp


lemma pack_range (A : ∀ p, Submodule ℂ (ScalarForm M ℂ p)) (u : Total M) :
    u ∈ (pack A).range ↔ ∀ p ≤ M.dim, u p ∈ A p := by
  constructor
  · rintro ⟨v,rfl⟩ p hp
    let i : Fin (M.dim+1) := ⟨p,by omega⟩
    change pack A v i.val ∈ A i.val
    rw [pack_at]
    exact (v i).property
  · intro h
    let v : ∀ i : Fin (M.dim+1), A i.val := fun i => ⟨u i.val,h i.val (by omega)⟩
    refine ⟨v,?_⟩
    funext p
    by_cases hp : p ≤ M.dim
    · exact pack_at A v ⟨p,by omega⟩
    · rw [above_dimension (by omega : M.dim < p) (pack A v p),
        above_dimension (by omega : M.dim < p) (u p)]

lemma grading_exists (hc : Closed M) (hd : M.dim=4*k) (e : 2*k+2*k=M.dim)
    (A : ∀ p, Submodule ℂ (ScalarForm M ℂ p))
    [∀ i : Fin (M.dim+1), FiniteDimensional ℂ (A i.val)]
    (ha : ∀ p q (e : p+q=M.dim) u, u ∈ A p ↔ Harmonic g o e u)
    (V : Submodule ℝ (ScalarForm M ℝ (2*k))) [FiniteDimensional ℝ V]
    (hv : ∀ u, u ∈ V ↔ Harmonic g o e u)
    (S : Module.End ℝ V) (hs : ∀ u : V, StarPair g o e u.val (S u).val) :
    FiniteDimensional ℂ (pack A).range ∧
      ∃ G : Module.End ℂ (pack A).range,
        (∀ x : (pack A).range, Gamma g o k x.val (G x).val) ∧
        trace ℂ _ G = (trace ℝ _ S : ℂ) := by
  let F := LinearEquiv.ofInjective (pack A) (pack_injective A)
  letI := F.finiteDimensional
  letI : FiniteDimensional ℂ (A (2*k)) :=
    (inferInstance : (∀ i : Fin (M.dim+1), FiniteDimensional ℂ (A i.val))) ⟨2*k,by omega⟩
  obtain ⟨D,hD,hz⟩ := degree_action hc g o k A ha
  obtain ⟨T,ht⟩ := middle_star e (A (2*k)) (ha _ _ e)
  obtain ⟨E,hE⟩ := star_complexification e hv (ha _ _ e) S T hs ht
  refine ⟨inferInstance,F.conj D,?_,?_⟩
  · intro x
    obtain ⟨u,rfl⟩ := F.surjective x
    change Gamma g o k (pack A u) (pack A (D (F.symm (F u))))
    rw [F.symm_apply_apply]
    exact hD u
  · rw [trace_conj',trace_degrees hd e A D hD hz T ht,← hE,trace_conj',
      complexification S]


lemma scalar_star_smooth {e : p+q=M.dim} {u : ScalarForm M ℂ p} {v : ScalarForm M ℂ q}
    (hu : SmoothScalar u) (hs : StarPair g o e u v) : SmoothScalar v := by
  have h : SmoothForm (E := scalarLine M) u := by
    intro U ho X hX a i
    exact (hu U ho X hX).mono Set.inter_subset_left
  have H := Support.HodgeAdjoint.smoothStar (g := g) (E := scalarLine M)
    (α := u) (β := v) o e h hs
  intro U ho X hX x hx
  apply (H U ho X hX x (0 : Fin 1) x ⟨hx,Set.mem_univ _⟩).mono
  exact (by
    simpa [scalarLine] using (Set.Subset.rfl : U ⊆ U))

lemma exact_closed (hc : Closed M) {u : ScalarForm M ℂ p} (hu : Exact p u) :
    DeRham u 0 := by
  cases p with
  | zero =>
    rw [show u = 0 from hu]
    obtain ⟨_,_,_,r,_⟩ := comparison.2
    exact closed_zero hc r _
  | succ p =>
    obtain ⟨v,hv⟩ := hu
    obtain ⟨w,⟨hw,hd⟩,_⟩ := DeRhamSquare.scalarSquare hc v hv.1
    rwa [DeRhamSquare.scalar_unique hv hw]

lemma star_zero (g : RiemannianMetric M) (o : Orientation M) (e : p+q=M.dim) :
    StarPair g o e (0 : ScalarForm M ℂ p) 0 := by
  intro x b hb
  simp

lemma kernel_degrees (hc : Closed M)
    (noExact : ∀ p q (e : p+q=M.dim) (u : ScalarForm M ℂ p),
      Harmonic g o e u → Exact p u → u = 0)
    (u : Total M) :
    Kernel g o u ↔ ∀ p q (e : p+q=M.dim), Harmonic g o e (u p) := by
  obtain ⟨_,_,_,r,_⟩ := comparison.2
  constructor
  · rintro ⟨smooth,_,eq⟩
    have vanish (q : ℕ) (hq : q ≤ M.dim) :
        (match q with
         | 0 => True
         | p+1 => DeRham (u p) 0) ∧
        (∀ h : q < M.dim, ∃ a : ScalarForm M ℂ (M.dim-(q+1)),
          StarPair g o (by omega) (u (q+1)) a ∧ DeRham a 0) := by
      obtain ⟨v,hv,he⟩ := eq q hq
      have ex : Exact q v := by
        cases q with
        | zero => exact hv
        | succ p => exact ⟨u p,hv⟩
      have both : v = 0 ∧ (∀ h : q < M.dim, ∃ a : ScalarForm M ℂ (M.dim-(q+1)),
          StarPair g o (by omega) (u (q+1)) a ∧ DeRham a 0) := by
        by_cases h : q < M.dim
        · rw [dif_pos h] at he
          obtain ⟨a,b,ha,hb,hs⟩ := he
          have eb : Exact _ b := ⟨a,hb⟩
          have z := noExact _ _ (by omega : M.dim-(q+1)+1+q=M.dim) b
            ⟨exact_closed hc eb,v,hs,exact_closed hc ex⟩ eb
          subst b
          exact ⟨funext fun x => uniqueStar o _ _ (hs x) (star_zero g o _ x),
            fun _ => ⟨a,ha,hb⟩⟩
        · rw [dif_neg h] at he
          exact ⟨he,fun hh => (h hh).elim⟩
      refine ⟨?_,both.2⟩
      rw [both.1] at hv
      cases q with
      | zero => trivial
      | succ p => exact hv
    intro p q e
    constructor
    · by_cases h : p < M.dim
      · exact (vanish (p+1) h).1
      · have hp : p = M.dim := by omega
        subst p
        exact top_closed hc _ (smooth _)
    · cases p with
      | zero =>
        have hq : q = M.dim := by omega
        subst q
        obtain ⟨T,ht⟩ := linear_star (K := ℂ) g o e
        exact ⟨_,ht _,top_closed hc _ (scalar_star_smooth (smooth _) (ht _))⟩
      | succ p =>
        have hq : q = M.dim-(p+1) := by omega
        subst q
        exact (vanish p (by omega)).2 (by omega)
  · intro h
    refine ⟨?_,fun p hp => above_dimension hp _,?_⟩
    · intro p
      by_cases hp : p ≤ M.dim
      · exact (h p (M.dim-p) (by omega)).1.1
      · rw [above_dimension (by omega : M.dim < p) (u p)]
        exact (closed_zero hc r _).1
    · intro q hq
      refine ⟨0,?_,?_⟩
      · cases q with
        | zero => rfl
        | succ p => exact (h p (M.dim-p) (by omega)).1
      · split
        · obtain ⟨a,ha,hd⟩ := (h (q+1) (M.dim-(q+1)) (by omega)).2
          exact ⟨a,0,ha,hd,star_zero g o _⟩
        · rfl


lemma real_finite (e : p+q=M.dim)
    {V : Submodule ℝ (ScalarForm M ℝ p)} {W : Submodule ℂ (ScalarForm M ℂ p)}
    (hv : ∀ u, u ∈ V ↔ Harmonic g o e u) (hw : ∀ u, u ∈ W ↔ Harmonic g o e u)
    [FiniteDimensional ℂ W] : FiniteDimensional ℝ V := by
  let r : W →ₗ[ℝ] V :=
    { toFun := fun w => ⟨part Complex.reCLM w.val,
        (hv _).mpr (((harmonic_parts e _).mp ((hw _).mp w.property)).1)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        apply AlternatingMap.ext
        intro v
        simp
      map_smul' := by
        intro k a
        apply Subtype.ext
        funext x
        apply AlternatingMap.ext
        intro v
        simp }
  letI := FiniteDimensional.trans ℝ ℂ W
  apply FiniteDimensional.of_surjective r
  intro a
  have H : combine a.val 0 ∈ W := by
    rw [hw,harmonic_parts,part_re,part_im,← hv,← hv]
    exact ⟨a.property,V.zero_mem⟩
  exact ⟨⟨_,H⟩,Subtype.ext (part_re _ _)⟩

/-- The purely analytic statements needed of the scalar de Rham complex. -/
def ScalarHodge (g : RiemannianMetric M) (o : Orientation M) : Prop :=
  ∀ p q (e : p+q=M.dim),
    (∀ A : Submodule ℂ (ScalarForm M ℂ p), (∀ u, u ∈ A ↔ Harmonic g o e u) →
      FiniteDimensional ℂ A) ∧
    (∀ u : ScalarForm M ℂ p, Harmonic g o e u → Exact p u → u = 0) ∧
    (p = q → ∀ a : ScalarForm M ℂ p, DeRham a 0 →
      ∃ b, Harmonic g o e b ∧ Exact p (a-b))

lemma real_surjective (hc : Closed M) (hh : ScalarHodge g o) (e : p+p=M.dim)
    (V : Submodule ℝ (ScalarForm M ℝ p)) (hv : ∀ u, u ∈ V ↔ Harmonic g o e u)
    (a : ScalarForm M ℝ p) (ha : DeRham a 0) : ∃ x : V, Exact p (a-x.val) := by
  obtain ⟨_,_,r,_⟩ := comparison.2
  have H : DeRham (combine a 0) 0 := by
    rw [closed_parts,part_re,part_im]
    exact ⟨ha,closed_zero hc r p⟩
  obtain ⟨b,hb,hex⟩ := (hh _ _ e).2.2 rfl _ H
  refine ⟨⟨_,(hv _).mpr ((harmonic_parts e _).mp hb).1⟩,?_⟩
  simpa only [part_sub,part_re] using ((exact_parts _).mp hex).1

lemma index_of_scalar_hodge (hc : Closed M) (hd : M.dim=4*k)
    {z : IC M M.dim} (hz : Fundamental o z)
    (hh : ScalarHodge g o)
    (pos : ∀ (e : 2*k+2*k=M.dim) (u v : ScalarForm M ℝ (2*k)),
      DeRham u 0 → DeRham v 0 → StarPair g o e u v → u ≠ 0 →
      ∀ t, Wedge u v t → SmoothScalar (e ▸ t : ScalarForm M ℝ M.dim) →
      ∃ P : ChartPartition M, 0 < integrateForm o P (e ▸ t : ScalarForm M ℝ M.dim)) :
    let e : 2*k+2*k=M.dim := by omega
    ∃ (V : Submodule ℝ (ScalarForm M ℝ (2*k))) (S : Module.End ℝ V)
      (B : LinearMap.BilinForm ℝ V) (H : Submodule ℂ (Total M)) (G : Module.End ℂ H),
      FiniteDimensional ℝ V ∧ FiniteDimensional ℂ H ∧
      (∀ u, u ∈ V ↔ Harmonic g o e u) ∧
      (∀ u : V, StarPair g o e u.val (S u).val) ∧ CupModel e z V B ∧
      (∀ u, u ∈ H ↔ Kernel g o u) ∧ (∀ u : H, Gamma g o k u.val (G u).val) ∧
      (∀ u, G (G u) = u) ∧
      trace ℂ H G = (trace ℝ V S : ℂ) ∧
      trace ℝ V S = (TOP08.signature B : ℝ) ∧
      (finrank ℂ (G - LinearMap.id).ker : ℤ) -
        finrank ℂ (G + LinearMap.id).ker = TOP08.signature B := by
  intro e
  obtain ⟨_,_,r,c,_⟩ := comparison.2
  obtain ⟨V,hv⟩ := harmonic_space hc r g o e
  obtain ⟨S,hs⟩ := middle_star e V hv
  have aux (p : ℕ) : ∃ W : Submodule ℂ (ScalarForm M ℂ p),
      ∀ q (d : p+q=M.dim) u, u ∈ W ↔ Harmonic g o d u := by
    by_cases h : p ≤ M.dim
    · obtain ⟨W,hw⟩ := harmonic_space hc c g o (by omega : p+(M.dim-p)=M.dim)
      refine ⟨W,?_⟩
      intro q d
      have a : q = M.dim-p := by omega
      subst q
      exact hw
    · exact ⟨⊥,fun q d => by omega⟩
  choose A ha using aux
  have fin (p : ℕ) (h : p ≤ M.dim) : FiniteDimensional ℂ (A p) :=
    (hh p (M.dim-p) (by omega)).1 _ (ha p (M.dim-p) (by omega))
  letI : ∀ i : Fin (M.dim+1), FiniteDimensional ℂ (A i.val) := fun i => fin _ (by omega)
  letI := fin (2*k) (by omega)
  letI := real_finite e hv (ha _ _ e)
  obtain ⟨fl,G,hg,tr⟩ := grading_exists hc hd e A ha V hv S hs
  have hl (u) : u ∈ (pack A).range ↔ Kernel g o u := by
    rw [pack_range,kernel_degrees hc (fun p q d => (hh p q d).2.1)]
    exact ⟨fun h p q d => (ha _ _ d _).mp (h p (by omega)),
      fun h p hp => (ha p (M.dim-p) (by omega) _).mpr (h p (M.dim-p) (by omega))⟩
  have cl (u : V) := ((hv _).mp u.property).1
  obtain ⟨B,model,inv,t,sig,idx⟩ := index_of_trace hc hd e hz V S _ G hv hs
    (real_surjective hc hh e V hv) (fun u hu =>
      pos e _ _ (cl u) (cl (S u)) (hs u) (fun h => hu (Subtype.ext h))) hl hg tr
  exact ⟨V,S,B,_,G,inferInstance,fl,hv,hs,model,hl,hg,inv,t,sig,idx⟩

open scoped _root_.Manifold

open Support.HodgeAdjoint (chartWeight)
open Equiv (Perm)

/-- Express the defining alternating sum in any dimension index identified
with the top degree, so permutations act on the actual orthonormal frame. -/
lemma wedge_eval {n : ℕ} (e : p+q=n)
    {u : ScalarForm M ℝ p} {v : ScalarForm M ℝ q} {t : ScalarForm M ℝ (p+q)}
    (ht : Wedge u v t) (x : M) (b : Fin n → Tangent M x) :
    (e ▸ t : ScalarForm M ℝ n) x b =
      ((p.factorial : ℝ)*q.factorial)⁻¹ *
        ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) *
          u x (fun i => b (σ (Fin.cast e (Fin.castAdd q i)))) *
          v x (fun j => b (σ (Fin.cast e (Fin.natAdd p j)))) := by
  subst n
  exact ht x b

def frameSquares (e : p+q=M.dim) (u : ScalarForm M ℝ p) (x : M) (b : Frame M x) :=
  ∑ σ : Perm (Fin M.dim), (u x (fun i => b (σ (Fin.cast e (Fin.castAdd q i)))))^2

lemma frameSquares_pos (e : p+q=M.dim) (u : ScalarForm M ℝ p) (x : M) (b : Frame M x)
    (h : u x ≠ 0) : 0 < frameSquares e u x b := by
  have ex : ∃ t : Fin p → Fin M.dim, Function.Injective t ∧ u x (b ∘ t) ≠ 0 := by
    by_contra! hc
    apply h
    apply b.ext_alternating
    exact hc
  obtain ⟨t,hi,hn⟩ := ex
  let L := fun i : Fin p => Fin.cast e (Fin.castAdd q i)
  have hl : Function.Injective L := by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val M.dim) he)
  obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair L t hl hi
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  refine ⟨σ,Finset.mem_univ _,sq_pos_of_ne_zero ?_⟩
  change u x (fun i => b (σ (L i))) ≠ 0
  simpa only [hσ,Function.comp_def] using hn

lemma wedge_frame {e : p+q=M.dim} {u : ScalarForm M ℝ p} {v : ScalarForm M ℝ q}
    {t : ScalarForm M ℝ (p+q)} (hs : StarPair g o e u v) (ht : Wedge u v t)
    (x : M) (b : Frame M x) (hb : orthonormal g x b) :
    (e ▸ t : ScalarForm M ℝ M.dim) x b =
      ((p.factorial : ℝ)*q.factorial)⁻¹ * (o.sign x b * frameSquares e u x b) := by
  rw [wedge_eval e ht, frameSquares]
  conv_rhs => arg 2; rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have H := hs x _ (reindexON hb σ)
  rw [← vol o hb (reindexON hb σ)] at H
  have c : ⇑(b.reindex σ.symm) = ⇑b ∘ σ := by funext i; simp
  simp only [c,Function.comp_apply,b.det.map_perm,Basis.det_self,smul_eq_mul] at H
  rw [H]
  rcases Int.units_eq_one_or (Perm.sign σ) with hz | hz <;> simp [hz] <;> ring

lemma wedge_chart {e : p+q=M.dim} {u : ScalarForm M ℝ p} {v : ScalarForm M ℝ q}
    {t : ScalarForm M ℝ (p+q)} (hs : StarPair g o e u v) (ht : Wedge u v t)
    (a x : M) (b : Frame M x) (hb : orthonormal g x b) :
    chartSign o a x • (e ▸ t : ScalarForm M ℝ M.dim) x (chartFrame a x) =
      Integration.weight g a x * ((p.factorial : ℝ)*q.factorial)⁻¹ * frameSquares e u x b := by
  let f := (e ▸ t : ScalarForm M ℝ M.dim) x
  have H : f (chartFrame a x) = b.det (chartFrame a x) * f b := by
    have h := congrArg (fun l : FormAt x ℝ M.dim => l (chartFrame a x))
      (f.eq_smul_basis_det b)
    simpa [mul_comm] using h
  change chartSign o a x • f (chartFrame a x) = _
  rw [H,show f b = _ from wedge_frame hs ht x b hb,← chartWeight o a hb,smul_eq_mul]
  ring

lemma weight_self_pos (g : RiemannianMetric M) (o : Orientation M) (x : M)
    (b : Frame M x) (hb : orthonormal g x b) : 0 < Integration.weight g x x := by
  have he : chartFrame x x = ⇑(basis x) := by
    funext i
    unfold chartFrame Geometry.extend
    have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := x) (y := x)
      (by rw [extChartAt_source]; exact mem_chart_source _ _)
    exact hi.inverse_apply_eq.mpr rfl
  have hn : Integration.weight g x x ≠ 0 := by
    rw [← chartWeight o x hb, FundamentalIntegration.chartSign_self,he]
    have s (c : Frame M x) : o.sign x c ≠ 0 := by
      intro h
      simpa [h] using o.unit x c
    exact mul_ne_zero (mul_ne_zero (s _) (b.isUnit_det (basis x)).ne_zero) (s _)
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) hn.symm

open MeasureTheory Filter Topology
open scoped _root_.Manifold
lemma partition_first (hc : Closed M) (x : M) (K : Set M) (hk : IsCompact K)
    (hsub : K ⊆ (extChartAt M.model x).source) :
    ∃ P : ChartPartition M, Finite P.indices ∧ ∃ i, P.center i = x ∧ P.piece i = K := by
  classical
  letI : CompactSpace M := hc.1
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let U (a : M) := (extChartAt M.model a).source
  have ho (a : M) : IsOpen (U a) := by
    simp only [U,extChartAt_source]
    exact (chartAt _ a).open_source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun a _ => Set.mem_iUnion.mpr ⟨a,mem_extChartAt_source a⟩)
  let I := Set.Iic s.card
  let j : I := ⟨0,Nat.zero_le _⟩
  let E := s.equivFin
  let a (i : I) := if h : 0 < i.val then
    (E.symm ⟨i.val-1,by have hi : i.val ≤ s.card := i.property; omega⟩).val else x
  let V (i : I) := if i = j then K else U (a i)
  have aj : a j = x := dif_neg (Nat.lt_irrefl _)
  have m (i) : MeasurableSet (V i) := by
    unfold V
    split
    · exact hk.measurableSet
    · exact (ho _).measurableSet
  have cover : (⋃ i, V i) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨b,hb,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    let l := E ⟨b,hb⟩
    let i : I := ⟨l.val+1,l.isLt⟩
    have hi : 0 < i.val := Nat.succ_pos _
    have ne : i ≠ j := by intro h; rw [h] at hi; exact Nat.lt_irrefl 0 hi
    have ai : a i = b := by
      unfold a
      rw [dif_pos hi]
      change (E.symm l).val = b
      simp [l]
    exact Set.mem_iUnion.mpr ⟨i,by simpa only [V,if_neg ne,ai] using hy⟩
  refine ⟨⟨I,a,disjointed V,?_,?_,disjoint_disjointed V,
    iUnion_disjointed.trans cover⟩, Set.finite_Iic _,j,aj,?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (m i).inter (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => (m l).compl)
  · intro i
    apply Set.Subset.trans (disjointed_subset V i)
    change V i ⊆ U (a i)
    by_cases h : i = j
    · rw [h,aj]
      simpa [V,U] using hsub
    · simp [V,h]
  · change disjointed V j = K
    rw [disjointed_eq_self (by intro i hi; exact (Nat.not_lt_zero _ hi).elim)]
    simp [V]


open private smoothExt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

lemma positive_top (hc : Closed M) {t : ScalarForm M ℝ M.dim} (ht : SmoothScalar t)
    (hn : ∀ a y : M, 0 ≤ chartSign o a y • t y (chartFrame a y))
    (x : M) (hp : 0 < chartSign o x x • t x (chartFrame x x)) :
    ∃ P : ChartPartition M, 0 < integrateForm o P t := by
  classical
  letI : CompactSpace M := hc.1
  let c := extChartAt M.model x
  let f := fun y : M => chartSign o x y • t y (chartFrame x y)
  let r := o.sign x (basis x)
  obtain ⟨_,s,_,hs⟩ := Support.Integration.signedCharts M o
  have hnbr : ∀ᶠ y in 𝓝 x, chartSign o x y = r := FundamentalIntegration.sign_nhds o s hs x
  have cont : ContinuousOn (fun y => r • t y (chartFrame x y)) c.source := by
    have h := ht (Atlas.chart M x).source (Atlas.chart M x).open_source
      (fun i y => chartFrame x y i) (fun i => smoothExt x _)
    change ContinuousOn _ (extChartAt M.model x).source
    rw [extChartAt_source]
    exact (continuousOn_const (c := r)).mul h.continuousOn
  have hn' : c.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have pos : ∀ᶠ y in 𝓝 x, 0 < f y := by
    rw [FundamentalIntegration.chartSign_self] at hp
    filter_upwards [hnbr,(cont.continuousAt hn').eventually (lt_mem_nhds hp)] with y hy hy'
    unfold f
    rw [hy]
    exact hy'
  obtain ⟨K,hK,hsub,hx⟩ := LocallyCompactSpace.local_compact_nhds x _
    (inter_mem hn' (inter_mem hnbr pos))
  have sub : K ⊆ c.source := fun y hy => (hsub hy).1
  have fc : ContinuousOn f K := by
    refine (cont.mono sub).congr ?_
    intro y hy
    exact congrArg (fun a : ℝ => a • t y (chartFrame x y)) (hsub hy).2.1
  have ci : IsCompact (c '' K) := hx.image_of_continuousOn ((continuousOn_extChartAt x).mono sub)
  have cs : c '' K ⊆ c.target := Set.image_subset_iff.mpr fun _ hy => c.map_source (sub hy)
  have fi : ContinuousOn (fun z => f (c.symm z)) (c '' K) := by
    refine fc.comp ((continuousOn_extChartAt_symm x).mono cs) ?_
    rintro _ ⟨y,hy,rfl⟩
    rwa [c.left_inv (sub hy)]
  have hμ : c '' K ∈ 𝓝 (c x) := by
    have ix : M.model.IsInteriorPoint x := (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      (by change x ∉ M.model.boundary M; simp [hc.2])
    exact extChartAt_image_nhds_mem_nhds_of_mem_interior_range (mem_extChartAt_source x) ix hK
  have hi : 0 < ∫ z in c '' K, f (c.symm z) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z => hn x (c.symm z))) (fi.integrableOn_compact ci)).mpr
    apply Measure.measure_pos_of_mem_nhds (μ := MeasureTheory.volume) (x := c x)
    refine inter_mem (Filter.mem_of_superset hμ ?_) hμ
    rintro _ ⟨y,hy,rfl⟩
    change f (c.symm (c y)) ≠ 0
    rw [c.left_inv (sub hy)]
    exact (hsub hy).2.2.ne'
  obtain ⟨P,hfin,i,hi₁,hi₂⟩ := partition_first hc x K hx sub
  letI := Fintype.ofFinite P.indices
  refine ⟨P,?_⟩
  rw [integrateForm,tsum_fintype]
  apply Finset.sum_pos'
  · intro j _
    exact integral_nonneg fun z => hn _ _
  · refine ⟨i,Finset.mem_univ _,?_⟩
    dsimp only
    rw [hi₁,hi₂]
    exact hi

lemma positive_wedge {e : p+q=M.dim} {u : ScalarForm M ℝ p} {v : ScalarForm M ℝ q}
    {t : ScalarForm M ℝ (p+q)} (hc : Closed M) (hs : StarPair g o e u v) (ht : Wedge u v t)
    (ne : u ≠ 0) (sm : SmoothScalar (e ▸ t : ScalarForm M ℝ M.dim)) :
    ∃ P : ChartPartition M, 0 < integrateForm o P (e ▸ t : ScalarForm M ℝ M.dim) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  refine positive_top hc sm ?_ x ?_
  · intro a y
    obtain ⟨b,hb⟩ := existsON g y
    rw [wedge_chart hs ht a y b hb]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · obtain ⟨b,hb⟩ := existsON g x
    rw [wedge_chart hs ht x x b hb]
    exact mul_pos (mul_pos (weight_self_pos g o x b hb) (by positivity))
      (frameSquares_pos e u x b hx)

lemma index_of_scalarHodge
    (analytic : ∀ {M : Manifold}, Closed M → ∀ k : ℕ, M.dim = 4*k →
      ∀ (g : RiemannianMetric M) (o : Orientation M), ScalarHodge g o) : Expected.index := by
  intro M hc k hd g o z hz
  exact index_of_scalar_hodge hc hd hz (analytic hc k hd g o)
    (fun _ _ _ _ _ hs ne _ ht sm => positive_wedge hc hs ht ne sm)


open private Geo0702.FiniteBetti.finiteGoodCover Geo0702.FiniteBetti.cohomologyOfFiniteGoodCover
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.FiniteBetti

lemma finite_cohomology (hc : Closed M) (p : ℕ) : FiniteDimensional ℂ (H M ℂ p) := by
  letI : CompactSpace M := hc.1
  obtain ⟨_,_,_,⟨_,S,G,_⟩,_⟩ := Support.GoodCover.finiteGoodCover M hc
    (fun _ : Unit => Set.univ) (fun _ => isOpen_univ)
    (Set.iUnion_eq_univ_iff.mpr fun x => ⟨(),Set.mem_univ x⟩)
  obtain ⟨ι,hf,ho,U,hu⟩ := Geo0702.FiniteBetti.finiteGoodCover S G
  letI := hf
  letI := ho
  exact (Geo0702.FiniteBetti.cohomologyOfFiniteGoodCover hu).1 ℂ p

lemma harmonic_exact_zero (hc : Closed M) {z : IC M M.dim} (hz : Fundamental o z)
    (e : p+q=M.dim) (u : ScalarForm M ℂ p) (hu : Harmonic g o e u) (he : Exact p u) :
    u = 0 := by
  have aux (a : ScalarForm M ℝ p) (ha : Harmonic g o e a) (ex : Exact p a) : a = 0 := by
    obtain ⟨hd,v,hs,hv⟩ := ha
    exact positive_exact_zero hc e hz a v hd hv ex
      (fun ne _ hw sm => positive_wedge hc hs hw ne sm)
  obtain ⟨hr,hi⟩ := (harmonic_parts e u).mp hu
  obtain ⟨er,ei⟩ := (exact_parts u).mp he
  rw [← combine_parts u,aux _ hr er,aux _ hi ei]
  funext x
  apply AlternatingMap.ext
  intro v
  simp

lemma harmonic_finite (hc : Closed M) {z : IC M M.dim} (hz : Fundamental o z)
    (e : p+q=M.dim) (A : Submodule ℂ (ScalarForm M ℂ p))
    (ha : ∀ u, u ∈ A ↔ Harmonic g o e u) : FiniteDimensional ℂ A := by
  obtain ⟨_,_,_,r,_⟩ := comparison.2
  have cl (u : A) := ((ha _).mp u.property).1
  obtain ⟨f,F,hf,hF⟩ := closed_classes hc A cl r
  letI := finite_cohomology hc p
  apply FiniteDimensional.of_injective F
  intro a b eq
  rw [hF,hF,classOf_eq,hf,hf] at eq
  have ex := (r.reflects M hc p _ _ (cl a) (cl b)).mp eq
  exact sub_eq_zero.mp (Subtype.ext (harmonic_exact_zero hc hz e _
    ((ha _).mp (a-b).property) ex))


open Operators
open private harmonicZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02

/-- Transfer the analytic Hodge theorem through a realization of the middle
three terms of the scalar de Rham complex. The maps on sections must identify
cycles, carry boundaries to exact forms, and detect closedness of the star
when the backward adjoint vanishes. -/
lemma representative_of_complex {n : ℕ} (hc : Closed M)
    (e : p+p=M.dim) (C : FirstOrderComplex M ℂ n) (ell : C.Elliptic)
    (A : C.Adjoints) (ν : Sobolev.DensityMeasure A.density) (i : Fin n)
    (J : (C.B i).sections →ₗ[ℂ] ScalarForm M ℂ p)
    (onto : ∀ a, SmoothScalar a → ∃ s, J s = a)
    (closed : ∀ s, s ∈ C.cycles i ↔ DeRham (J s) 0)
    (boundary : ∀ s, Exact p (J (block C.d (prev i) i s)))
    (coclosed : ∀ s, C.adjointBlock A (prev i) i s = 0 →
      ∃ v, StarPair g o e (J s) v ∧ DeRham v 0)
    (a : ScalarForm M ℂ p) (ha : DeRham a 0) :
    ∃ b, Harmonic g o e b ∧ Exact p (a-b) := by
  let P : C01_05.Parts C := fun j =>
    Classical.choice (Sobolev.Scale.partition_exists hc (C.B j))
  let X (s : ℝ) : C01_05.Scale C A P s := fun j =>
    Classical.choice (Sobolev.Scale.model_exists (d := A.density) hc (P j) s)
  obtain ⟨_,_,dec⟩ := C02_02.hodge hc C ell A ν P (X 1) (X 0)
  obtain ⟨s,rfl⟩ := onto a ha.1
  obtain ⟨b,⟨hb,t,ht⟩,_⟩ := (dec i).2.2 s ((closed s).mpr ha)
  obtain ⟨h₁,h₂⟩ := harmonicZero hc ν P i b hb
  refine ⟨J b,⟨(closed b).mp h₁,coclosed b h₂⟩,?_⟩
  rw [← map_sub,← ht]
  exact boundary t

lemma zero_degree_representative (hc : Closed M) (e : 0+0=M.dim)
    (g : RiemannianMetric M) (o : Orientation M) (a : ScalarForm M ℂ 0) (ha : DeRham a 0) :
    ∃ b, Harmonic g o e b ∧ Exact 0 (a-b) := by
  obtain ⟨T,ht⟩ := linear_star (K := ℂ) g o e
  refine ⟨a,⟨ha,_,ht a,?_⟩,show a-a = 0 from sub_self _⟩
  obtain ⟨v,⟨hv,_⟩,_⟩ := DeRhamSquare.scalarSquare hc _ (scalar_star_smooth ha.1 (ht a))
  rwa [above_dimension (by omega : M.dim < 0+1) v] at hv

lemma index_of_representatives
    (reps : ∀ {M : Manifold}, Closed M → ∀ k : ℕ, 0 < k → M.dim = 4*k →
      ∀ (g : RiemannianMetric M) (o : Orientation M) (e : 2*k+2*k=M.dim)
        (a : ScalarForm M ℂ (2*k)), DeRham a 0 → ∃ b, Harmonic g o e b ∧ Exact (2*k) (a-b)) :
    Expected.index := by
  apply index_of_scalarHodge
  intro M hc k hd g o p q e
  obtain ⟨z,hz⟩ := comparison.1 M hc o
  refine ⟨harmonic_finite hc hz e, harmonic_exact_zero hc hz e,?_⟩
  intro eq
  subst q
  have h : p = 2*k := by omega
  subst p
  by_cases hk : 0 < k
  · exact reps hc k hk hd g o e
  · have h : k = 0 := by omega
    subst k
    exact zero_degree_representative hc e g o

end Degrees

/-- The chiral index on the smooth de Rham kernel is the signature of
the real middle cup product evaluated on the oriented fundamental class. -/
theorem index : Expected.index := by
  apply index_of_representatives
  intro M hc k hk hd g o e a ha
  let i : Fin (M.dim + 1) := ⟨2*k, by omega⟩
  obtain ⟨R⟩ := DeRhamBundle.realization hc
  obtain ⟨A, ⟨ν⟩, coclosed⟩ := scalar_adjoints hc k hk hd g o e R
  exact representative_of_complex hc e R.complex R.elliptic A ν i
    (DeRhamBundle.J M (2*k)) DeRhamBundle.onto (DeRhamBundle.cycles R i)
    (DeRhamBundle.boundary R i) (coclosed i rfl) a ha

end IndexGeometry.GEO12.SignatureTrace
