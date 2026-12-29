import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeylIdentity
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_03
open WeylOscillation
open private chosen from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_02
set_option maxHeartbeats 800000
variable {d : ℕ} {a b : Family d}

theorem calculus : Expected.calculus :=
  ⟨WeylIdentity.composition, convergence, expansion, estimate⟩

private def flipPair : PairSpace d →L[ℝ] PairSpace d :=
  (ContinuousLinearMap.snd ℝ (Phase d) (Phase d)).prod
    (ContinuousLinearMap.fst ℝ (Phase d) (Phase d))

private lemma flip_reg {f : Amp d} (hf : Regular f) : Regular (f ∘ Prod.swap) := by
  apply hf.pull flipPair
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖(p.2,p.1)‖ ≤ 1 * ‖p‖
  simp [Prod.norm_def, max_comm]

private lemma flip_dir {f : Amp d} (hf : Regular f) (u : PairSpace d) :
    dir u (f ∘ Prod.swap) = dir u.swap f ∘ Prod.swap := by
  funext p
  have e := (hf.smooth.differentiable (by simp) (flipPair p)).hasFDerivAt.comp p
    (flipPair (d:=d)).hasFDerivAt
  change fderiv ℝ (f ∘ flipPair) p u = _
  rw [e.fderiv]
  rfl

private lemma flip_lam {f : Amp d} (hf : Regular f) :
    lam (f ∘ Prod.swap) = -(lam f ∘ Prod.swap) := by
  have e (u v : Phase d) : mixed u v (f ∘ Prod.swap) = mixed v u f ∘ Prod.swap := by
    unfold mixed
    rw [flip_dir hf, flip_dir (hf.direction _), dir_comm hf.smooth]
    rfl
  funext p
  simp only [lam, Finset.sum_apply, bracket, e, Pi.sub_apply, Pi.neg_apply,
    Function.comp_apply, ← Finset.sum_neg_distrib, neg_sub]

private lemma flip_iter {f : Amp d} (hf : Regular f) (j : ℕ) :
    lam^[j] (f ∘ Prod.swap) = ((-1 : ℝ)^j) • (lam^[j] f ∘ Prod.swap) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      lam_scale (flip_reg (hf.lam_iter j)), flip_lam (hf.lam_iter j),
      pow_succ, mul_smul, neg_one_smul]

theorem parity : Expected.parity := by
  intro d a b ha hb j h z
  have eq : tensor b a h = tensor a b h ∘ Prod.swap := by
    funext p
    exact mul_comm _ _
  have e := congrFun (congrFun (lam_power (tensor_regular ha hb h) j).symm z) z
  have g := congrFun (congrFun (lam_power (tensor_regular hb ha h) j).symm z) z
  refine g.trans ?_
  rw [← show lam^[j] (tensor a b h) (z,z) = weylLambdaPower j (a h) (b h) z from e.symm]
  change lam^[j] (tensor b a h) (z,z) = _
  rw [eq, flip_iter (tensor_regular ha hb h), Pi.smul_apply, Complex.real_smul]
  simp

private lemma odd_diff (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (J : ℕ) (h : SemiParam) :
    oddTerms J a b h = polynomial J a b h - polynomial J b a h := by
  funext z
  rw [Pi.sub_apply, polynomial, polynomial, ← Finset.sum_sub_distrib, oddTerms]
  apply Finset.sum_congr rfl
  intro j _
  rw [parity a b ha hb]
  by_cases hj : Odd j
  · rw [ite_eq_left hj, hj.neg_one_pow]
    ring
  · rw [ite_eq_right hj, (Nat.not_odd_iff_even.mp hj).neg_one_pow]
    ring

private def Quant (h : SemiParam) (f : Phase d → ℂ) (T : L2 d →L[ℂ] L2 d) : Prop :=
  RepresentsWeyl h f T ∧ ∀ u v : SchwartzMap (E d) ℂ,
    Integrable (fun z => f z * weylTest h u v z) (volume.prod volume)

private lemma quantize (ha : IsSemiSymbol a) (h : SemiParam) :
    Quant h (a h) (boundedWeyl h (a h)) :=
  ⟨(D02_02.extension ha h).1, fun u v => ((SemiPairing.pairing ha h).1 u v).2⟩

variable {h : SemiParam} {f g : Phase d → ℂ} {T U : L2 d →L[ℂ] L2 d}

private lemma Quant.sub (hf : Quant h f T) (hg : Quant h g U) :
    Quant h (f - g) (T - U) := by
  constructor
  · intro u v
    rw [sub_apply, inner_sub_right, hf.1 u v, hg.1 u v]
    unfold weylPairing
    simp only [Pi.sub_apply, sub_mul]
    rw [← mul_sub]
    congr 1
    exact (integral_sub (hf.2 u v) (hg.2 u v)).symm
  · intro u v
    simp only [Pi.sub_apply, sub_mul]
    exact (hf.2 u v).sub (hg.2 u v)

private lemma Quant.scale (hf : Quant h f T) (r : ℂ) : Quant h (r • f) (r • T) := by
  constructor
  · intro u v
    rw [smul_apply, inner_smul_right, hf.1 u v]
    exact (WeylIdentity.pairScale h f r u v).symm
  · intro u v
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hf.2 u v).const_mul r

private lemma product_quant (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (h : SemiParam) :
    Quant h (product a b h) ((boundedWeyl h (a h)).comp (boundedWeyl h (b h))) := by
  rw [← WeylIdentity.composition a b ha hb h]
  exact quantize ((convergence d).2 a b ha hb).2 h

private lemma odd_quant (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (J : ℕ) (hj : 1 ≤ J) (h : SemiParam) :
    Quant h (oddTerms J a b h) (comm a b h - (h.val : ℂ)^J •
      (boundedWeyl h (remainder J a b h) - boundedWeyl h (remainder J b a h))) := by
  obtain ⟨ra,ea⟩ := expansion a b ha hb J hj
  obtain ⟨rb,eb⟩ := expansion b a hb ha J hj
  have eq : oddTerms J a b h = product a b h - product b a h -
      (h.val : ℂ)^J • (remainder J a b h - remainder J b a h) := by
    rw [odd_diff ha hb]
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ea h z, eb h z]
    ring
  rw [eq]
  exact ((product_quant ha hb h).sub (product_quant hb ha h)).sub
    (((quantize ra h).sub (quantize rb h)).scale _)

lemma uniform_operator_bound (ha : IsSemiSymbol a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ‖boundedWeyl h (a h)‖ ≤ C := by
  obtain ⟨B,hB,bd⟩ := D02_02.bound d (d+1) (by omega)
  by_contra! bad
  choose s hs using fun n : ℕ => bad n (Nat.cast_nonneg n)
  have ub : WeylIdentity.UniformBounds (a ∘ s) := by
    intro k
    obtain ⟨D,hD⟩ := ha.2 k
    exact ⟨D, fun n => hD (s n)⟩
  obtain ⟨A,hA⟩ := WeylIdentity.uniformSum ub (2*(d+1))
  obtain ⟨n,hn⟩ := exists_nat_gt (B*A)
  exact (not_lt_of_ge ((bd a ha (s n)).trans
    (mul_le_mul_of_nonneg_left (hA n) hB.le))) (hn.trans (hs n))

theorem bounds : Expected.bounds := by
  intro d a b ha hb J hj
  obtain ⟨A,pa,ea⟩ := uniform_operator_bound (expansion a b ha hb J hj).1
  obtain ⟨B,pb,eb⟩ := uniform_operator_bound (expansion b a hb ha J hj).1
  refine ⟨A+B, add_nonneg pa pb, fun h => ?_⟩
  have ph := h.property.1
  have sc (T : L2 d →L[ℂ] L2 d) (ht : ‖T‖ ≤ A+B) :
      ‖(h.val : ℂ)^J • T‖ ≤ (A+B)*h.val^J := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ph, mul_comm]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  refine ⟨sc _ ((ea h).trans (le_add_of_nonneg_right pb)), ?_⟩
  rw [chosen h (odd_quant ha hb J hj h).1, sub_sub_cancel]
  exact sc _ ((norm_sub_le _ _).trans (add_le_add (ea h) (eb h)))

private lemma third (a b : Family d) (h : SemiParam) :
    (Complex.I / (h.val : ℂ)) • oddTerms 3 a b h = poissonBracket (a h) (b h) := by
  have hn : (h.val : ℂ) ≠ 0 := by exact_mod_cast h.property.1.ne'
  funext z
  simp [oddTerms, Finset.sum_range_succ, poissonBracket, Nat.odd_iff]
  field_simp [Complex.I_ne_zero]

theorem poisson : Expected.poisson := by
  intro d a b ha hb
  obtain ⟨C,hC,e⟩ := bounds a b ha hb 3 (by decide)
  refine ⟨C,hC,fun h => ?_⟩
  have ph := h.property.1
  have q := odd_quant ha hb 3 (by decide) h
  have eq : boundedWeyl h (poissonBracket (a h) (b h)) =
      (Complex.I / (h.val : ℂ)) • boundedWeyl h (oddTerms 3 a b h) := by
    rw [← third a b h, chosen h (q.scale _).1, chosen h q.1]
  erw [eq, ← smul_sub (Complex.I / (h.val : ℂ)) (comm a b h) (boundedWeyl h (oddTerms 3 a b h)), norm_smul, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ph]
  apply (mul_le_mul_of_nonneg_left (e h).2 (by positivity : 0 ≤ 1 / h.val)).trans
  exact le_of_eq (by field_simp)

end JointExpansions.AN19.D02_03
