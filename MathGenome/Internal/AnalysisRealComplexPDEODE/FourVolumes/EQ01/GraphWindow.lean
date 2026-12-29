import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GraphWindow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpectralHeat
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA ExpandedFA.Unbounded Filter Set
open scoped NNReal Topology Polynomial
namespace FourVolumes.EQ01.GraphWindow
open PositiveOperators.Expected
open private q bq BM liftBM liftR from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpectralHeat
universe u

private def heat (t s : ℝ≥0) := Real.exp (-(t : ℝ) * s)

private lemma near (r : ℝ) (hr : 0 < r) (δ t : ℝ≥0) (hd : 0 < δ) 
    (ε : ℝ) (he : 0 < ε) :
    ∃ p : ℝ[X], ∀ᶠ y in 𝓝 t, δ ≤ y → ∀ s,
      |p.eval (q r s) - p.eval 0 - heat y s| ≤ ε := by
  let F (y : ℝ≥0) (z : ℝ) :=
    Real.exp ((y : ℝ) * r) * expNegInvGlue (z / max (δ : ℝ) (y : ℝ))
  have hc : Continuous (fun a : ℝ≥0 × ℝ => F a.1 a.2) := by
    unfold F
    refine Continuous.mul (by fun_prop) ((expNegInvGlue.contDiff (n := 0)).continuous.comp
      (continuous_snd.div (by fun_prop) fun a => ?_))
    exact (lt_of_lt_of_le (show (0 : ℝ) < δ by exact_mod_cast hd) (le_max_left _ _)).ne'
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 r⁻¹ (F t)
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn (ε/3) (by positivity)
  have hz := hp 0 ⟨le_rfl, by positivity⟩
  simp [F] at hz
  let U := {a : ℝ≥0 × ℝ | |p.eval a.2 - F a.1 a.2| < ε/3}
  have ho : IsOpen U := isOpen_lt (((p.continuous.comp continuous_snd).sub hc).abs)
    continuous_const
  obtain ⟨u,v,hu,_,htu,hv,huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (isCompact_Icc (a := 0) (b := r⁻¹)) ho (by
      rintro ⟨y,z⟩ ⟨hy,hz'⟩
      change y = t at hy
      subst y
      exact hp z hz')
  refine ⟨p, ?_⟩
  filter_upwards [hu.mem_nhds (htu (mem_singleton t))] with y hy dy s
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hd.trans_le dy
  have hq : 0 < q r s := by unfold q; positivity
  have h : |p.eval (q r s) - F y (q r s)| < ε/3 :=
    huv (show (y,q r s) ∈ u ×ˢ v from ⟨hy,hv ⟨hq.le,inv_anti₀ hr (le_add_of_nonneg_right s.2)⟩⟩)
  have e : F y (q r s) = heat y s := by
    unfold F heat expNegInvGlue
    rw [max_eq_right (show (δ : ℝ) ≤ y by exact_mod_cast dy),
      ite_eq_right (not_le.mpr (div_pos hq hy')), ← Real.exp_add]
    unfold q
    rw [inv_div, div_inv_eq_mul]
    congr 1
    ring
  rw [e] at h
  rw [abs_le]
  constructor <;> linarith [abs_lt.mp h, abs_lt.mp hz]

variable {𝕜 : Type} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]

private structure Laws (B : (ℝ≥0 → ℝ) → H →L[𝕜] H) : Prop where
  add : ∀ f g, BM f → BM g → B (f + g) = B f + B g
  scale : ∀ a : ℝ, ∀ f, BM f → B (a • f) = algebraMap ℝ 𝕜 a • B f
  mul : ∀ f g, BM f → BM g → B (f * g) = B f * B g
  bound : ∀ f M, BM f → 0 ≤ M → (∀ s, |f s| ≤ M) → ‖B f‖ ≤ M

private def liftB (K : ClosedSubmodule 𝕜 H) (B : (ℝ≥0 → ℝ) → K →L[𝕜] K)
    (f : ℝ≥0 → ℝ) :=
  K.toSubmodule.subtypeL ∘L B f ∘L K.toSubmodule.orthogonalProjectionOnto

private lemma lifted (K : ClosedSubmodule 𝕜 H) (B : (ℝ≥0 → ℝ) → K →L[𝕜] K)
    (h : Laws B) : Laws (liftB K B) := by
  constructor
  · intro f g hf hg
    unfold liftB
    rw [h.add _ _ hf hg]
    ext x
    simp
  · intro a f hf
    unfold liftB
    rw [h.scale _ _ hf]
    ext x
    simp
  · intro f g hf hg
    unfold liftB
    rw [h.mul _ _ hf hg]
    ext x
    simp
    exact congrArg (B f) (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K.toSubmodule) (B g (K.toSubmodule.orthogonalProjectionOnto x))).symm
  · intro f M hf hm hb
    apply ContinuousLinearMap.opNorm_le_bound _ hm
    intro x
    exact ((B f).le_of_opNorm_le (h.bound f M hf hm hb) _).trans
      (mul_le_mul_of_nonneg_left (K.toSubmodule.norm_orthogonalProjectionOnto_apply_le x) hm)

private lemma bmScale (a : ℝ) {f} (hf : BM f) : BM (a • f) := by
  obtain ⟨hm,M,h⟩ := hf
  refine ⟨measurable_const.mul hm, |a| * M, fun s => ?_⟩
  simpa [abs_mul] using mul_le_mul_of_nonneg_left (h s) (abs_nonneg a)

private lemma bmAdd {f g} (hf : BM f) (hg : BM g) : BM (f + g) := by
  obtain ⟨hm,M,h⟩ := hf
  obtain ⟨hn,N,k⟩ := hg
  exact ⟨hm.add hn, M+N, fun s => (abs_add_le _ _).trans (add_le_add (h s) (k s))⟩

variable {B : (ℝ≥0 → ℝ) → H →L[𝕜] H} {D : ℕ → (ℝ≥0 → ℝ) → H →L[𝕜] H}

private lemma estimate (h : Laws B) {f g} (hf : BM f) (hg : BM g)
    {M : ℝ} (hm : 0 < M) (hb : ∀ s, |f s - g s| ≤ M) (x : H) :
    dist (B f x) (B g x) ≤ M * ‖x‖ := by
  have hh := h.bound _ M (bmAdd hf (bmScale (-1) hg)) hm.le
    (by intro s; simpa [sub_eq_add_neg] using hb s)
  rw [h.add _ _ hf (bmScale (-1) hg), h.scale _ _ hg] at hh
  simp only [map_neg, map_one, neg_smul, one_smul, ← sub_eq_add_neg] at hh
  rw [dist_eq_norm]
  exact (B f - B g).le_of_opNorm_le hh x

private def Good (D : ℕ → (ℝ≥0 → ℝ) → H →L[𝕜] H) (B : (ℝ≥0 → ℝ) → H →L[𝕜] H)
    (f : ℝ≥0 → ℝ) := BM f ∧ StrongConvergenceValue (fun n => D n f) (B f)

variable (h : Laws B) (k : ∀ n, Laws (D n))
include h k

private lemma scaleGood (a : ℝ) {f} (hf : Good D B f) : Good D B (a • f) := by
  refine ⟨bmScale a hf.1, fun x => ?_⟩
  simp only [fun n => (k n).scale a f hf.1, h.scale _ _ hf.1, _root_.smul_apply]
  exact tendsto_const_nhds.smul (hf.2 x)

private lemma mulGood {f g} (hf : Good D B f) (hg : Good D B g) : Good D B (f * g) := by
  obtain ⟨M,hm⟩ := hf.1.2
  obtain ⟨N,hn⟩ := hg.1.2
  have hM := (abs_nonneg _).trans (hm 0)
  refine ⟨⟨hf.1.1.mul hg.1.1, M*N, fun s => ?_⟩, fun x => ?_⟩
  · rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hm _) (hn _) (abs_nonneg _) hM
  simp only [fun n => (k n).mul f g hf.1 hg.1, h.mul _ _ hf.1 hg.1, mul_apply_eq_comp]
  have hz : Tendsto (fun n => D n f (D n g x - B g x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (D n f).le_of_opNorm_le ((k n).bound f M hf.1 hM hm) _) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hg.2 x)).const_mul M
  simpa only [map_sub, sub_add_cancel, zero_add] using hz.add (hf.2 (B g x))

private lemma polyGood {r : ℝ} (hq : Good D B (q r)) (p : ℝ[X]) :
    Good D B (fun s => p.eval (q r s) - p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p l hp hl =>
    have e : (fun s => (p+l).eval (q r s) - (p+l).eval 0) =
        (fun s => p.eval (q r s) - p.eval 0) + (fun s => l.eval (q r s) - l.eval 0) := by
      funext s
      simp
      ring
    rw [e]
    refine ⟨bmAdd hp.1 hl.1, fun x => ?_⟩
    simp only [fun n => (k n).add _ _ hp.1 hl.1, h.add _ _ hp.1 hl.1,
      _root_.add_apply]
    exact (hp.2 x).add (hl.2 x)
  | monomial n a =>
    cases n with
    | zero =>
      have e : (fun s => (Polynomial.monomial 0 a).eval (q r s) -
          (Polynomial.monomial 0 a).eval 0) = (0 : ℝ) • q r := by ext; simp
      rw [e]
      exact scaleGood h k _ hq
    | succ n =>
      have hp : Good D B ((q r) ^ (n+1)) := by
        induction n with
        | zero => simpa
        | succ n ih => rw [pow_succ]; exact mulGood h k ih hq
      simpa [Polynomial.eval_monomial, Pi.smul_def, Pi.pow_def] using scaleGood h k a hp

omit h k in
private lemma heatBM (y : ℝ≥0) : BM (heat y) := by
  refine ⟨by unfold heat; fun_prop, 1, fun s => ?_⟩
  unfold heat
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr y.2) s.2

private lemma uniform (r : ℝ) (hr : 0 < r)
    (hc : StrongConvergenceValue (fun n => D n (q r)) (B (q r))) :
    StrongAwayFromZeroValue (fun n t => D n (heat t)) (fun t => B (heat t)) := by
  intro δ b hd _ x
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he t _
  let M := ε / 4 / (‖x‖ + 1)
  have hm : 0 < M := by unfold M; positivity
  have sm : M * ‖x‖ < ε / 4 := by
    calc
      _ < M * (‖x‖ + 1) := by gcongr; linarith
      _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hp⟩ := near r hr δ t hd M hm
  let f := fun s => p.eval (q r s) - p.eval 0
  have hg : Good D B f := polyGood h k (r := r) ⟨bq hr,hc⟩ p
  let U := {y | ∀ s, |f s - heat y s| ≤ M}
  have hu : U ∈ 𝓝[Icc δ b] t := by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    exact hy hy'.1
  refine ⟨U,hu,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hg.2 x) (ε/4) (by positivity)] with n hn y hy
  have hl := estimate h hg.1 (heatBM y) hm hy x
  have hj := estimate (k n) hg.1 (heatBM y) hm hy x
  rw [dist_comm] at hl hn
  exact (dist_triangle4 _ (B f x) (D n f x) _).trans_lt (by linarith)

omit h k

private theorem window (𝕜 : Type) [RCLike 𝕜]
    (existsB : ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
      [CompleteSpace X] (A : Operator 𝕜 X X), NonnegativeSelfAdjointValue A →
      ∃ B, Laws B ∧ SpectralHeat.Expected.Conclusion A B) : Expected.Window.{u} 𝕜 := by
  intro H _ _ _ K A L E ha he r hc
  obtain ⟨F,hF,hA⟩ := existsB A ha
  choose G hG hE using fun n => existsB (E n) (he n)
  have hr : ∀ n, projectedResolventValue (L n) (E n) r = liftB (L n) (G n) (q r.val) := by
    intro n
    unfold projectedResolventValue liftB
    rw [((hE n).2.2.2 r.val r.property).2.1]
    rfl
  have hr' : projectedResolventValue K A r = liftB K F (q r.val) := by
    unfold projectedResolventValue liftB
    rw [(hA.2.2.2 r.val r.property).2.1]
    rfl
  simp only [hr,hr'] at hc
  have ht : ∀ n, projectedHeatValue (L n) (E n) = fun t => liftB (L n) (G n) (heat t) := by
    intro n
    funext t
    unfold projectedHeatValue liftB
    rw [(hE n).2.2.1 t]
    rfl
  have ht' : projectedHeatValue K A = fun t => liftB K F (heat t) := by
    funext t
    unfold projectedHeatValue liftB
    rw [hA.2.2.1 t]
    rfl
  simp only [ht, ht']
  exact uniform (lifted K F hF) (fun n => lifted (L n) (G n) (hG n)) r.val r.property hc

theorem realWindow : Expected.realWindow.{u} := by
  apply window ℝ
  intro X _ _ _ A ha
  obtain ⟨C,he,_⟩ := PositiveSpectrum.realSpectrum A ha
  exact ⟨C.bounded, ⟨C.bounded_add,C.bounded_smul,C.bounded_mul,C.bounded_bound⟩,
    SpectralHeat.realHeat A ha C he⟩

theorem complexWindow : Expected.complexWindow.{u} := by
  apply window ℂ
  intro X _ _ _ A ha
  obtain ⟨E,C,he,_⟩ := PositiveSpectrum.complexSpectrum A ha
  refine ⟨fun f => C.integral (liftR f), ?_, SpectralHeat.complexHeat A ha C he⟩
  constructor
  · intro f g hf hg
    have e : liftR (f + g) = liftR f + liftR g := by funext; simp [liftR]
    rw [e, C.add _ _ (liftBM hf) (liftBM hg)]
  · intro a f hf
    have e : liftR (a • f) = algebraMap ℝ ℂ a • liftR f := by funext; simp [liftR]
    rw [e, C.smul _ _ (liftBM hf)]
  · intro f g hf hg
    have e : liftR (f * g) = liftR f * liftR g := by funext; simp [liftR]
    rw [e, C.mul _ _ (liftBM hf) (liftBM hg)]
  · intro f M hf hm hb
    exact C.bound _ M (liftBM hf) hm (fun s => by simpa [liftR] using hb s)

end FourVolumes.EQ01.GraphWindow
