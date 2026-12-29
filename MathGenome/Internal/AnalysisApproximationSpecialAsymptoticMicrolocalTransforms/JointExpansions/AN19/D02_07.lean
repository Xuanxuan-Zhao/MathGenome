import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TransportSymbols
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_03
import Mathlib.Analysis.Calculus.Deriv.Star
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped ContDiff Topology
open Filter
namespace JointExpansions.AN19.D02_07
open Transport WeylOscillation D02_03
open private chosen from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_02
open private Quant quantize Quant.sub Quant.scale odd_quant from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_03
open private slice zeroSym from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TransportSymbols
set_option maxHeartbeats 1000000
variable {d : ℕ} {p : Phase d → ℝ}
open private slab from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TransportSymbols

private lemma frozenAt {b : ℝ → Phase d → ℂ} (hb : boundedOnSlabs b) (t : ℝ) :
    IsSemiSymbol (fun _ => b t) := by
  refine ⟨fun _ => slice hb.1 t,fun k => ?_⟩
  obtain ⟨C,e⟩ := hb.2 |t| k
  exact ⟨C,fun _ => e t le_rfl⟩

private lemma pSym (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    IsSemiSymbol (fun _ z => (p z : ℂ)) := by
  apply frozenAt (b := fun _ z => (p z : ℂ)) _ 0
  apply slab hc _ zeroSym
  · intro t z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  · exact Complex.ofRealCLM.contDiff.comp (hp.comp contDiff_snd)

private lemma Hstar (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) (h : SemiParam) :
    star (H p h) = H p h := by
  change ContinuousLinearMap.adjoint (H p h) = _
  unfold H
  simpa using (D02_02.extension (pSym hp hc) h).2.2

private lemma realOp (r : ℝ) (A : Op d) : (r : ℂ) • A = r • A := Complex.coe_smul r A
private lemma negOp (A : Op d) : (-1 : ℂ) • A = -A := neg_one_smul ℂ A

theorem unitarity : Expected.unitarity := by
  intro d p hp hc h t
  letI : NormedAlgebra ℚ (Op d) := .restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  erw [← realOp,star_smul,star_smul,Hstar hp hc]
  simp [neg_div]
  exact (show ∀ (r s : ℂ) (A : Op d), r • s • A = -(r • (-s) • A) from
    fun r s A => by rw [neg_smul s A,smul_neg,neg_neg]) _ _ _

private lemma uniform {ι : Type} (a : ι → Family d)
    (ha : ∀ i, IsSemiSymbol (a i))
    (ub : ∀ k : ℕ, ∃ C : ℝ, ∀ i h z, ‖iteratedFDeriv ℝ k (a i h) z‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i h, ‖boundedWeyl h (a i h)‖ ≤ C := by
  obtain ⟨B,hB,bd⟩ := D02_02.bound d (d+1) (by omega)
  by_contra! bad
  choose i h e using fun n : ℕ => bad n (Nat.cast_nonneg n)
  have u : WeylIdentity.UniformBounds (fun n => a (i n) (h n)) := by
    intro k
    obtain ⟨D,hD⟩ := ub k
    exact ⟨D, fun n => hD (i n) (h n)⟩
  obtain ⟨A,hA⟩ := WeylIdentity.uniformSum u (2*(d+1))
  obtain ⟨n,hn⟩ := exists_nat_gt (B*A)
  exact (not_lt_of_ge ((bd _ (ha (i n)) (h n)).trans
    (mul_le_mul_of_nonneg_left (hA n) hB.le))) (hn.trans (e n))

private lemma qder {b v : ℝ → Phase d → ℂ} (ev : evolves b v) (h : SemiParam) (t : ℝ) :
    HasDerivAt (fun s => boundedWeyl h (b s)) (boundedWeyl h (v t)) t := by
  let S := {s : ℝ // |s| ≤ 1 ∧ s ≠ 0}
  let f (s : ℝ) := b (t+s) - b t - s • v t
  let g (s : S) : Family d := fun _ z => (s.val^2)⁻¹ • f s.val z
  have fs (s : ℝ) : ContDiff ℝ ∞ (f s) :=
    ((slice ev.1.1 _).sub (slice ev.1.1 _)).sub (contDiff_const.smul (slice ev.2.1.1 t))
  have ub : ∀ k : ℕ, ∃ C : ℝ, ∀ i h z, ‖iteratedFDeriv ℝ k (g i h) z‖ ≤ C := by
    intro k
    obtain ⟨C,e⟩ := ev.2.2.2 t k
    refine ⟨C,fun s _ z => ?_⟩
    unfold g
    rw [iteratedFDeriv_const_smul_apply' ((fs _).of_le
      (show (k : ℕ∞ω) ≤ ∞ by simp)).contDiffAt, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_mul_le_iff₀ (sq_pos_of_ne_zero s.property.2), mul_comm]
    exact e _ s.property.1 z
  have gs (s : S) : IsSemiSymbol (g s) := by
    refine ⟨fun _ => (contDiff_const (c := (s.val^2)⁻¹)).smul (fs s),fun k => ?_⟩
    obtain ⟨C,e⟩ := ub k
    exact ⟨C,e s⟩
  obtain ⟨C,hC,bd⟩ := uniform g gs ub
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have small : ∀ᶠ s : ℝ in 𝓝 0, |s| * C < ε :=
    (continuousAt_id.abs.mul continuousAt_const).eventually (gt_mem_nhds (by simpa))
  filter_upwards [small, Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with s hs h1
  by_cases hn : s = 0
  · simp [hn]
  let i : S := ⟨s, (show |s| < 1 by simpa [Metric.mem_ball] using h1).le, hn⟩
  have q := Quant.sub (Quant.sub (quantize (frozenAt ev.1 (t+s)) h)
    (quantize (frozenAt ev.1 t) h)) (Quant.scale (quantize (frozenAt ev.2.1 t) h) (s : ℂ))
  erw [Complex.coe_smul, realOp] at q
  have eq : boundedWeyl h (g i h) = (s^2)⁻¹ •
      (boundedWeyl h (b (t+s)) - boundedWeyl h (b t) - s • boundedWeyl h (v t)) := by
    have r := Quant.scale q (((s^2)⁻¹ : ℝ) : ℂ)
    erw [Complex.coe_smul, realOp] at r
    exact chosen h r.1
  have m := bd i h
  erw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    inv_mul_le_iff₀ (sq_pos_of_ne_zero hn)] at m
  apply m.trans
  rw [Real.norm_eq_abs, ← sq_abs s, sq, mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)

private lemma qsum {h : SemiParam} {f : ℕ → Phase d → ℂ} {A : ℕ → Op d} (n : ℕ)
    (q : ∀ i < n, Quant h (f i) (A i)) :
    Quant h (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, A i) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have e := quantize (zeroSym (d:=d)) h
    simpa only [sub_self] using Quant.sub e e
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have e := Quant.sub (ih (fun i hi => q i (by omega))) (Quant.scale (q n (by omega)) (-1))
    simpa only [negOp, neg_one_smul, sub_neg_eq_add] using e

private lemma remBound {a b : ℝ → Family d} (T : ℝ)
    (ha : ∀ t, IsSemiSymbol (a t)) (hb : ∀ t, IsSemiSymbol (b t))
    (ua : ∀ N, ∃ A, ∀ t : ℝ, |t| ≤ T → BoundedThrough N (a t) A)
    (ub : ∀ N, ∃ A, ∀ t : ℝ, |t| ≤ T → BoundedThrough N (b t) A)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ T → ∀ h,
      ‖boundedWeyl h (remainder n (a t) (b t) h)‖ ≤ C := by
  let f (i : {t : ℝ // |t| ≤ T}) := remainder n (a i.val) (b i.val)
  have u : ∀ k : ℕ, ∃ C : ℝ, ∀ i h z, ‖iteratedFDeriv ℝ k (f i h) z‖ ≤ C := by
    intro k
    obtain ⟨N,C,_,e⟩ := estimate d n k
    obtain ⟨A,eA⟩ := ua N
    obtain ⟨B,eB⟩ := ub N
    exact ⟨C*A*B, fun i => e _ _ (ha _) (hb _) A B (eA _ i.property) (eB _ i.property)⟩
  obtain ⟨C,hC,e⟩ := uniform f (fun i => (expansion _ _ (ha _) (hb _) n hn).1) u
  exact ⟨C,hC,fun t ht => e ⟨t,ht⟩⟩

private lemma slabBound {b : ℝ → Phase d → ℂ} (hb : boundedOnSlabs b) (T : ℝ) (N : ℕ) :
    ∃ A, ∀ t : ℝ, |t| ≤ T → BoundedThrough N (fun _ => b t) A := by
  induction N with
  | zero =>
    obtain ⟨C,e⟩ := hb.2 T 0
    exact ⟨C,fun t ht k hk _ => by rw [Nat.eq_zero_of_le_zero hk]; exact e t ht⟩
  | succ n ih =>
    obtain ⟨C,e⟩ := ih
    obtain ⟨D,g⟩ := hb.2 T (n+1)
    refine ⟨max C D,fun t ht k hk h z => ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · exact le_max_of_le_right (g t ht z)
    · exact le_max_of_le_left (e t ht k (by omega) h z)

private lemma oddEq (p : Phase d → ℝ) (b : Phase d → ℂ) (h : SemiParam) (n : ℕ) :
    (Complex.I / (h.val : ℂ)) • oddTerms (2*n+1) (fun _ z => (p z : ℂ)) (fun _ => b) h =
      ∑ i ∈ Finset.range n, (h.val : ℂ)^(2*i) • coefficient p i b := by
  have hn : (h.val : ℂ) ≠ 0 := by exact_mod_cast h.property.1.ne'
  funext z
  simp only [oddTerms, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ _ n, ite_eq_left (show Odd (2*n+1) from ⟨n,rfl⟩),
      ite_eq_right (show ¬Odd (2*n+1+1) by rw [Nat.odd_iff]; omega), add_zero, mul_add, ih]
    congr 1
    simp only [coefficient, div_pow, pow_succ, one_pow]
    field_simp [Complex.I_ne_zero]

private lemma triangle {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (n-j), F j i =
    ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+1), F (k-i) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => ∑ i ∈ Finset.range (k+1), F (k-i) i), ← ih]
    have e : ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1-j), F j i =
        ∑ j ∈ Finset.range (n+1), ((∑ i ∈ Finset.range (n-j), F j i) + F j (n-j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show n+1-j = n-j+1 by have := Finset.mem_range.mp hj; omega, Finset.sum_range_succ]
    rw [e, Finset.sum_add_distrib, Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range (n-j), F j i),
      Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero,
      ← Finset.sum_range_reflect (fun j => F j (n-j))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n+1-1-i = n-i by omega, show n-(n-i) = i by omega]
private def speed (p : Phase d → ℝ) (b : ℕ → ℝ → Phase d → ℂ) (j : ℕ)
    (t : ℝ) (z : Phase d) := coefficient p 0 (b j t) z + forcing p b j t z

private def oddSym (p : Phase d → ℝ) (b : Phase d → ℂ) (h : SemiParam) (n : ℕ) :=
  oddTerms (2*n+1) (fun _ z => (p z : ℂ)) (fun _ => b) h

private lemma regroup (p : Phase d → ℝ) (b : ℕ → ℝ → Phase d → ℂ) (h : SemiParam)
    (t : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, (h.val : ℂ)^(2*j) •
      ((Complex.I / (h.val : ℂ)) • oddSym p (b j t) h (J-j)) =
    ∑ k ∈ Finset.range J, (h.val : ℂ)^(2*k) • speed p b k t := by
  let F (j i : ℕ) := (h.val : ℂ)^(2*j) • ((h.val : ℂ)^(2*i) • coefficient p i (b j t))
  simp only [oddSym, oddEq, Finset.smul_sum]
  rw [triangle F J]
  apply Finset.sum_congr rfl
  intro k _
  have e : ∑ i ∈ Finset.range (k+1), F (k-i) i =
      (h.val : ℂ)^(2*k) • ∑ i ∈ Finset.range (k+1), coefficient p i (b (k-i) t) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    unfold F
    rw [smul_smul, ← pow_add, show 2*(k-i)+2*i = 2*k by omega]
  rw [e]
  congr 1
  funext z
  rw [Finset.sum_apply, Finset.sum_range_succ', add_comm, Nat.sub_zero]
  unfold speed forcing
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show k-(i+1) = k-1-i by omega]

private instance realStar : StarModule ℝ (Op d) where
  star_smul r A := by rw [← realOp, ← realOp, star_smul]; simp

private lemma integrate {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    [StarRing E] [CStarRing E] [StarModule ℝ E] (P : E) (c : ℂ)
    (g : star (-c • P) = c • P) (V : ℝ → E)
    (uv : ∀ s, V s ∈ unitary E) (vz : V 0 = 1)
    (du : ∀ s, HasDerivAt V ((-c • P) * V s) s)
    (B D : ℝ → E) (hd : ∀ t, HasDerivAt B (D t) t)
    (T K : ℝ) (bd : ∀ t : ℝ, |t| ≤ T → ‖D t - c • (P * B t - B t * P)‖ ≤ K)
    (t : ℝ) (ht : |t| ≤ T) : ‖star (V t) * B 0 * V t - B t‖ ≤ K * |t| := by
  let F (s : ℝ) := star (V s) * B (t-s) * V s
  have df (s : ℝ) : HasDerivAt F
      (star (V s) * -(D (t-s) - c • (P * B (t-s) - B (t-s) * P)) * V s) s := by
    have u := du s
    have v : HasDerivAt (fun r => B (t-r)) (-D (t-s)) s := by
      simpa using! (hd (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    convert (u.star.mul v).mul u using 1 <;> try rfl
    rw [star_mul,g]
    simp only [Pi.mul_apply, sub_eq_add_neg, mul_add, add_mul, neg_add_rev, neg_neg, smul_add, smul_neg,
      neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
  have e := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (df s).differentiableAt) (C := K) (by
      intro s hs
      have us := uv s
      rw [(df s).deriv, CStarRing.norm_mul_mem_unitary _ us,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem us), norm_neg]
      apply bd
      rw [Set.mem_uIcc] at hs
      rcases hs with hs|hs <;> rw [abs_le] <;> rw [abs_le] at ht <;> constructor <;> linarith)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [F,vz,Real.norm_eq_abs] using e

private def bracketMap {E : Type} [Ring E] [Algebra ℂ E] (P : E) (c : ℂ) : E →ₗ[ℂ] E where
  toFun A := c • (P * A - A * P)
  map_add' A B := by rw [mul_add,add_mul,add_sub_add_comm,smul_add]
  map_smul' r A := by
    change _ = r • _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm]

private def L (p : Phase d → ℝ) (h : SemiParam) : Op d →ₗ[ℂ] Op d :=
  bracketMap (H p h) (Complex.I / (h.val : ℂ))

private def term (p : Phase d → ℝ) (b : Phase d → ℂ) (h : SemiParam) (n : ℕ) :=
  (Complex.I / (h.val : ℂ)) • boundedWeyl h (oddSym p b h n)

private lemma qterm (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    {b : Phase d → ℂ} (hb : IsSemiSymbol (fun _ => b)) (h : SemiParam) (n : ℕ) :
    Quant h ((Complex.I / (h.val : ℂ)) • oddSym p b h n) (term p b h n) := by
  have q := odd_quant (pSym hp hc) hb (2*n+1) (by omega) h
  unfold term oddSym
  rw [chosen h q.1]
  exact Quant.scale q _

private lemma termBound (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    {b : ℝ → Phase d → ℂ} (hb : boundedOnSlabs b) (n : ℕ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ T → ∀ h : SemiParam,
      ‖term p (b t) h n - L p h (boundedWeyl h (b t))‖ ≤ C * h.val^(2*n) := by
  let a : Family d := fun _ z => (p z : ℂ)
  let f (t : ℝ) : Family d := fun _ => b t
  have ha : IsSemiSymbol a := pSym hp hc
  have hf : ∀ t, IsSemiSymbol (f t) := frozenAt hb
  have ua : ∀ N, ∃ A, ∀ t : ℝ, |t| ≤ T → BoundedThrough N a A := by
    intro N
    obtain ⟨A,e⟩ := symbol_bound ha N
    exact ⟨A, fun _ _ => e⟩
  obtain ⟨A,hA,e⟩ := remBound T (fun _ => ha) hf ua (slabBound hb T) (2*n+1) (by omega)
  obtain ⟨B,hB,g⟩ := remBound T hf (fun _ => ha) (slabBound hb T) ua (2*n+1) (by omega)
  refine ⟨A+B,add_nonneg hA hB,fun t ht h => ?_⟩
  have ph := h.property.1
  change ‖(Complex.I / (h.val : ℂ)) • boundedWeyl h (oddTerms (2*n+1) a (f t) h) -
    (Complex.I / (h.val : ℂ)) • comm a (f t) h‖ ≤ _
  rw [chosen h (odd_quant ha (hf t) (2*n+1) (by omega) h).1]
  erw [← smul_sub, sub_right_comm, sub_self, zero_sub, norm_smul, norm_neg,
    norm_smul, norm_div, Complex.norm_I, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ph]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (e t ht h) (g t ht h))) (by positivity :
    0 ≤ h.val^(2*n+1))) (by positivity : 0 ≤ 1/h.val)).trans
  exact le_of_eq (by rw [pow_succ]; field_simp)

private def poly (b : ℕ → ℝ → Phase d → ℂ) (J : ℕ) (h : SemiParam) :=
  ∑ j ∈ Finset.range J, (h.val : ℂ)^(2*j) • (fun t => boundedWeyl h (b j t))

private lemma polyEq {b : ℕ → ℝ → Phase d → ℂ} (hb : ∀ j, boundedOnSlabs (b j))
    (J : ℕ) (h : SemiParam) : partialOp b J h = poly b J h := by
  funext t
  unfold partialOp poly
  rw [Finset.sum_apply]
  apply chosen
  exact (qsum J (f := fun j => (h.val : ℂ)^(2*j) • b j t)
    (A := fun j => (h.val : ℂ)^(2*j) • boundedWeyl h (b j t))
    (fun j _ => Quant.scale (quantize (frozenAt (hb j) t) h) _)).1

private lemma polyDer {b : ℕ → ℝ → Phase d → ℂ}
    (ev : ∀ j, evolves (b j) (speed p b j)) (J : ℕ) (h : SemiParam) (t : ℝ) :
    HasDerivAt (partialOp b J h) (poly (speed p b) J h t) t := by
  rw [polyEq (fun j => (ev j).1)]
  unfold poly
  rw [Finset.sum_apply]
  exact HasDerivAt.sum (fun j _ => (qder (ev j) h t).const_smul _)

private lemma polySpeed (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    {b : ℕ → ℝ → Phase d → ℂ} (ev : ∀ j, evolves (b j) (speed p b j))
    (J : ℕ) (h : SemiParam) (t : ℝ) :
    poly (speed p b) J h t =
      ∑ j ∈ Finset.range J, (h.val : ℂ)^(2*j) • term p (b j t) h (J-j) := by
  rw [← polyEq (fun j => (ev j).2.1)]
  unfold partialOp
  rw [← regroup]
  apply chosen
  exact (qsum J (fun j _ => Quant.scale (qterm hp hc (frozenAt (ev j).1 t) h (J-j)) _)).1

private lemma defect (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    {b : ℕ → ℝ → Phase d → ℂ} (ev : ∀ j, evolves (b j) (speed p b j))
    (J : ℕ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SemiParam, ∀ t : ℝ, |t| ≤ T →
      ‖poly (speed p b) J h t - L p h (partialOp b J h t)‖ ≤ C * h.val^(2*J) := by
  choose C hC e using fun j => termBound hp hc (ev j).1 (J-j) T
  refine ⟨∑ j ∈ Finset.range J, C j, Finset.sum_nonneg (fun j _ => hC j),fun h t ht => ?_⟩
  rw [polySpeed hp hc ev, polyEq (fun j => (ev j).1),poly,Finset.sum_apply,
    map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have := Finset.mem_range.mp hj
  have ph := h.property.1
  erw [Pi.smul_apply, map_smul, ← smul_sub, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ph]
  apply (mul_le_mul_of_nonneg_left (e j t ht h) (by positivity : 0 ≤ h.val^(2*j))).trans
  rw [mul_left_comm, ← pow_add,show 2*j+2*(J-j) = 2*J by omega]

theorem egorov : Expected.egorov := by
  intro d p hp hc Φ hf a ha
  obtain ⟨b,lead,init,supp,ev⟩ := symbols p hp hc Φ hf a ha
  refine ⟨b,lead,fun j => (ev j).1,supp,fun J hJ T => ?_⟩
  obtain ⟨C,hC,bd⟩ := defect hp hc (b:=b) ev J T
  refine ⟨C * max 1 T,mul_nonneg hC (le_max_of_le_left zero_le_one),fun h t ht => ?_⟩
  have ph := h.property.1
  have hd := polyDer (p:=p) (b:=b) ev J h
  constructor
  · refine ⟨_,hd t,(bd h t ht).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (le_max_left _ _)) (by positivity)
  have initial : partialOp b J h 0 = boundedWeyl h a := by
    unfold partialOp
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hJ)]
    · have e : b 0 0 = a := funext fun z => (lead 0 z).trans (congrArg a (hf.2.1 z))
      simp [e]
    · intro j _ hj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [show b (k+1) 0 = 0 from funext (init k), smul_zero]
  let c := Complex.I / (h.val : ℂ)
  have g : star (-c • H p h) = c • H p h := by
    unfold c
    erw [star_smul,Hstar hp hc]
    simp [neg_div]
  have vz : U p h 0 = 1 := by
    unfold U
    erw [zero_smul ℝ (-c • H p h), NormedSpace.exp_zero]
  have e := integrate (H p h) c g (U p h) (unitarity p hp hc h) vz
    (fun s => hasDerivAt_exp_smul_const' (-c • H p h) s) _ _ hd T (C * h.val^(2*J))
    (bd h) t ht
  rw [initial] at e
  apply e.trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ht.trans (le_max_right _ _)) hC) (by positivity)

end JointExpansions.AN19.D02_07
