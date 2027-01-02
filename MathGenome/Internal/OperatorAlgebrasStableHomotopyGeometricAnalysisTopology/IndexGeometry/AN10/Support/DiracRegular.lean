import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiracRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FlatDirac
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

noncomputable section
open MeasureTheory UnitAddTorus ExpandedFA.Unbounded
namespace IndexGeometry.AN10.FlatDirac
open Torus
variable {d : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

private def vec (k : Freq d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

private lemma vec_norm (k : Freq d) : ‖vec k‖ = lengthK k := by
  simp [EuclideanSpace.norm_eq, vec, lengthK, Real.norm_eq_abs]

private lemma gap (k m : Freq d) : |weight k - weight (k-m)| ≤ weight m := by
  have e : vec k - vec (k-m) = vec m := by
    ext i
    simp [vec]
  unfold weight
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp_rw [← vec_norm]
  exact mul_le_mul_of_nonneg_left (by simpa [e] using abs_norm_sub_norm_le (vec k) (vec (k-m)))
    (by positivity)

private lemma rapidW (f : C(T d,ℂ)) (hf : Smooth f) (n : ℕ) :
    Summable fun m => weight m ^ n * ‖mFourierCoeff f m‖ := by
  have h := weighted_euclidean (b := fun k => mFourierCoeff f k) (rapid d ℂ f hf n)
  simp_rw [show ∀ k : Freq d, ‖(WithLp.toLp 2 (fun i => (k i : ℝ)) :
    EuclideanSpace ℝ (Fin d))‖ = lengthK k from vec_norm] at h
  refine Summable.of_nonneg_of_le (fun k => by unfold weight lengthK; positivity)
    (fun k => ?_) (h.mul_left ((2 * Real.pi)^n))
  rw [← mul_assoc, ← mul_pow]
  unfold weight lengthK
  gcongr
  linarith

private lemma liftDiag (B : Freq d → S →L[ℂ] S) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ k v, ‖B k v‖ ≤ r * ‖v‖) :
    ∃ T : H d S →L[ℂ] H d S, ‖T‖ ≤ r ∧ ∀ x k, T x k = B k (x k) := by
  have h (x : H d S) : x ∈ (diagonal B).domain := by
    apply (diag_mem _ _).mpr
    have hx : HasSum (fun i => ‖x i‖^2) (‖x‖^2) := by
      simpa using lp.hasSum_norm (by norm_num) x
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (hx.summable.mul_left (r^2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb k _) _
  let A := (diagonal B).toFun.comp (LinearMap.id.codRestrict _ h)
  have he (x : H d S) (k) : A x k = B k (x k) := diag_eval B ⟨x,h x⟩ k
  have hn (x) : ‖A x‖ ≤ r * ‖x‖ :=
    norm_bound _ _ hr fun k => by rw [he]; exact hb k _
  exact ⟨A.mkContinuous r hn, ContinuousLinearMap.opNorm_le_bound _ hr hn, he⟩

variable [CompleteSpace S]
private abbrev Rep (d : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S] := C(T d,ℂ) →⋆ₐ[ℂ] (H d S →L[ℂ] H d S)

private def ShiftLaw (M : Rep d S) : Prop :=
  ∀ m x k, M (mFourier m) x k = x (k-m)

private lemma shifts (U : Lp S 2 (haar d) ≃ₗᵢ[ℂ] H d S) (M : Rep d S)
    (hu : ∀ k v, U ((mode k v).toLp 2 (haar d) ℂ) = lp.single 2 k v)
    (hm : ∀ f x, ∀ᵐ t ∂haar d, U.symm (M f (U x)) t = f t • x t) :
    ShiftLaw M := by
  intro m x k
  have hs (l : Freq d) (v : S) :
      M (mFourier m) (lp.single 2 l v) = lp.single 2 (m+l) v := by
    rw [← hu, ← hu]
    apply U.symm.injective
    rw [U.symm_apply_apply]
    apply Lp.ext
    filter_upwards [hm (mFourier m) ((mode l v).toLp 2 (haar d) ℂ),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haar d) (mode l v),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haar d) (mode (m+l) v)] with t h h₁ h₂
    rw [h,h₁,h₂]
    simp [mode, mFourier_add, mul_smul]
  let E (j) := lp.evalCLM ℂ (fun _ : Freq d => S) 2 j
  have a := lp.hasSum_single (by simp) x
  refine ((E k).hasSum ((M (mFourier m)).hasSum a)).unique ?_
  convert (E (k-m)).hasSum a using 1
  funext l
  change M _ (lp.single 2 l (x l)) k = (lp.single 2 l (x l) : H d S) (k-m)
  simp [hs, lp.single_apply, Pi.single_apply, sub_eq_iff_eq_add']
  rfl

private lemma multiplier (M : Rep d S) (hm : ShiftLaw M)
    (a : Freq d → ℂ) (f : C(T d,ℂ)) (h : HasSum (fun m => a m • mFourier m) f)
    (x : H d S) (k : Freq d) :
    HasSum (fun m => a m • x (k-m)) (M f x k) := by
  let A := M.toAlgHom.toLinearMap.mkContinuous 1 (fun g => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le M g)
  let E := lp.evalCLM ℂ (fun _ : Freq d => S) 2 k
  refine (E.hasSum ((ContinuousLinearMap.apply ℂ (H d S) x).hasSum (A.hasSum h))).congr_fun ?_
  intro m
  change _ = M (a m • mFourier m) x k
  rw [map_smul]
  change _ = a m • M (mFourier m) x k
  rw [hm]

private lemma comm {D : Operator ℂ (H d S) (H d S)} {B : Freq d → S →L[ℂ] S}
    (hd : Acts D B) (A C : H d S →L[ℂ] H d S)
    (h : ∀ (x : D.domain) k, C x k + A (D x) k = B k (A x k)) :
    Triple.Spec.BoundedCommutator D A C := by
  intro x
  have hg := (hd (A x) (C x + A (D x))).mpr (h x)
  obtain ⟨y,hy,he⟩ := D.mem_graph_iff.mp hg
  change (y : H d S) = A x at hy
  refine ⟨hy ▸ y.property, ?_⟩
  rw [show (⟨_,_⟩ : D.domain) = y from Subtype.ext hy.symm, he]
  exact add_sub_cancel_right _ _

private lemma series (M : Rep d S) (hm : ShiftLaw M)
    (b : Freq d → S →L[ℂ] S) (hb : ∀ n : ℕ, Summable fun m => weight m ^ n * ‖b m‖)
    (n : ℕ) :
    ∃ A : H d S →L[ℂ] H d S, ∀ x k,
      HasSum (fun m => (weight k - weight (k-m))^n • b m (x (k-m))) (A x k) := by
  have aux (m : Freq d) := liftDiag
    (fun k => (weight k - weight (k-m))^n • b m) (weight m ^ n * ‖b m‖)
    (by have := weight_pos m; positivity) (by
      intro k v
      rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_pow, mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (gap k m) _)
        ((b m).le_opNorm _) (norm_nonneg _) (pow_nonneg (weight_pos m) _))
  choose T ht he using aux
  let F (m) := (T m).comp (M (mFourier m))
  have h : Summable F := by
    refine Summable.of_norm_bounded (hb n) fun m => ?_
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have hM := NonUnitalStarAlgHom.norm_apply_le M (mFourier m)
    rw [mFourier_norm] at hM
    exact (mul_le_of_le_one_right (norm_nonneg _) hM).trans (ht m)
  refine ⟨∑' m, F m, fun x k => ?_⟩
  refine ((lp.evalCLM ℂ (fun _ : Freq d => S) 2 k).hasSum
    ((ContinuousLinearMap.apply ℂ (H d S) x).hasSum h.hasSum)).congr_fun ?_
  intro m
  change _ = T m (M (mFourier m) x) k
  rw [he, hm, smul_apply]

private lemma iterates (M : Rep d S) (hm : ShiftLaw M)
    {L : Operator ℂ (H d S) (H d S)}
    (hl : Acts L (fun k => weight k • (1 : S →L[ℂ] S)))
    (b : Freq d → S →L[ℂ] S) (hb : ∀ n : ℕ, Summable fun m => weight m ^ n * ‖b m‖) :
    ∃ A : H d S →L[ℂ] H d S, Triple.Spec.Smooth L A ∧
      ∀ x k, HasSum (fun m => b m (x (k-m))) (A x k) := by
  choose X hx using series M hm b hb
  refine ⟨X 0, ⟨X,rfl,fun n => comm hl _ _ ?_⟩, fun x k => by simpa using hx 0 x k⟩
  intro x k
  refine ((hx (n+1) x k).add (hx n (L x) k)).unique ?_
  change HasSum _ (weight k • X n x k)
  refine ((hx n x k).const_smul (weight k)).congr_fun ?_
  intro m
  have e : L x (k-m) = weight (k-m) • (x : H d S) (k-m) :=
    (hl _ _).mp (L.mem_graph x) _
  have em (v : S) : b m (weight (k-m) • v) = weight (k-m) • b m v := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  simp only [e, em, smul_smul, ← add_smul, pow_succ]
  congr 1
  ring

private lemma expansion (f : C(T d,ℂ)) (hf : Smooth f) :
    HasSum (fun m => mFourierCoeff f m • mFourier m) f := by
  refine (inversion d ℂ f hf).congr_fun ?_
  intro m
  ext x
  simp [mul_comm]

set_option maxHeartbeats 800000 in
private lemma derivatives (f : C(T d,ℂ)) (hf : Smooth f) (j : Fin d) :
    ∃ g : C(T d,ℂ), (∀ x, HasDerivAt (fun t : ℝ => f (x + project (Pi.single j t))) (g x) 0) ∧
      HasSum (fun m => (partialMode m j 0 * mFourierCoeff f m) • mFourier m) g := by
  let a (m : Freq d) := partialMode m j 0 * mFourierCoeff f m
  let F (m : Freq d) := a m • mFourier m
  have hn : Summable (fun m => ‖F m‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) ((rapid d ℂ f hf 1).mul_left (2 * Real.pi))
    simp only [F, a, norm_smul, mFourier_norm, mul_one, norm_mul, partial_formula,
      show mFourier m 0 = 1 by simp [mFourier], Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast,
      pow_one]
    rw [← mul_assoc]
    have h := norm_le_pi_norm m j
    norm_num
    gcongr
    simpa [Int.norm_eq_abs] using h.trans (show ‖m‖ ≤ 1 + ‖m‖ by linarith)
  have ha : Summable F := hn.of_norm
  refine ⟨_, ?_, ha.hasSum⟩
  intro x
  let z (t : ℝ) := x + project (Pi.single j t)
  let G (m : Freq d) (t : ℝ) := (mFourierCoeff f m • mFourier m) (z t)
  have hg (m : Freq d) (t : ℝ) : HasDerivAt (G m) (F m (z t)) t := by
    have h := character_derivative m j (z t)
    have hh := (HasDerivAt.comp_sub_const t t (by simpa using h :
      HasDerivAt (fun u : ℝ => mFourier m (z t + project (Pi.single j u)))
        (2 * Real.pi * Complex.I * (m j : ℂ) * mFourier m (z t)) (t-t))).const_mul
          (mFourierCoeff f m)
    convert hh using 1
    · funext u
      have he : z t + project (Pi.single j (u-t)) = z u := by
        ext i
        by_cases hi : i = j
        · subst i; simp [z, project]
        · simp [z, project, Pi.single_eq_of_ne hi]
      rw [he]; rfl
    · simp [F, a, partial_formula, mFourier]; ring
  have hs (t : ℝ) : HasSum (fun m => G m t) (f (z t)) :=
    (ContinuousMap.evalCLM ℂ (z t)).hasSum (expansion f hf)
  have h := hasDerivAt_tsum (g' := fun m t => F m (z t)) hn hg
    (fun m t => (F m).norm_coe_le_norm _) (hs 0).summable 0
  have hz : z 0 = x := by ext i; simp [z, project]
  simp_rw [fun t => (hs t).tsum_eq, hz] at h
  have he : (∑' m, F m x) = (∑' m, F m) x := ((ContinuousMap.evalCLM ℂ x).hasSum ha.hasSum).tsum_eq
  rw [he] at h
  exact h

omit [CompleteSpace S] in
private lemma block_add (c : Fin d → S →L[ℂ] S) (k m : Freq d) (v : S) :
    block c m v + block c (k-m) v = block c k v := by
  have h (a b : Freq d) : block c (a+b) = block c a + block c b := by
    simp [block, add_smul, Finset.sum_add_distrib, smul_add]
  rw [← _root_.add_apply, ← h, add_sub_cancel]

private lemma block_bound {c : Fin d → S →L[ℂ] S} (hc : Clifford c) (m : Freq d) :
    ‖block c m‖ ≤ weight m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (weight_pos _) fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (weight_pos _) (norm_nonneg _))).mp
  rw [mul_pow, block_norm hc]

set_option maxHeartbeats 800000 in
theorem regular : Specs.regular := by
  intro d _ S _ _ _ _
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  intro c hc U M hu hm D L hd hl f hf
  have sh := shifts U M hu hm
  let a (m : Freq d) := mFourierCoeff f m
  have hM := multiplier M sh a f (expansion f hf)
  constructor
  · obtain ⟨A,hA,he⟩ := iterates M sh hl (fun m => a m • (1 : S →L[ℂ] S)) (by
      intro n
      simpa [norm_smul, a] using rapidW f hf n)
    have eq : A = M f := by
      apply ContinuousLinearMap.ext
      intro x
      apply lp.ext
      funext k
      exact (he x k).unique (by simpa using hM x k)
    exact eq ▸ hA
  obtain ⟨C,hC,he⟩ := iterates M sh hl (fun m => a m • block c m) (by
    intro n
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg (weight_pos _) _) (norm_nonneg _))
      (fun m => ?_) (rapidW f hf (n+1))
    rw [norm_smul, pow_succ, mul_assoc, mul_comm (weight m)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (block_bound hc _) (norm_nonneg _))
      (pow_nonneg (weight_pos _) _))
  choose g hg hgs using derivatives f hf
  refine ⟨C,g,hg,?_,?_,hC⟩
  · intro x k
    have hgM (j : Fin d) := (c j).hasSum
      (multiplier M sh (fun m => partialMode m j 0 * a m) (g j) (hgs j) x k)
    refine (he x k).unique ?_
    refine ((hasSum_sum (s := Finset.univ) (fun j _ => hgM j)).const_smul (-Complex.I)).congr_fun ?_
    intro m
    rw [smul_apply, ← block_mode]
    simp only [map_smul, mul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul]
    congr 1
    ring
  · apply comm hd
    intro x k
    refine ((he x k).add (hM (D x) k)).unique ?_
    refine ((block c k).hasSum (hM x k)).congr_fun ?_
    intro m
    rw [(hd _ _).mp (D.mem_graph x) (k-m), smul_apply, ← smul_add, block_add, map_smul]

end IndexGeometry.AN10.FlatDirac
