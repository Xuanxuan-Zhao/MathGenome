import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerComparableExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerParameterMorse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactSymbolTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SymbolStationary

noncomputable section
open scoped ContDiff
open Module Topology Filter MeasureTheory
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem shellBounds_iff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} {s : ℝ} {F : ℝ → P → ℂ} :
    shellBounds K s F ↔ ∀ d, Jet K s F d := by
  constructor
  · intro h d
    induction d generalizing F with
    | zero => rw [Jet]; exact h []
    | succ d ih =>
      rw [Jet]
      refine ⟨by rw [Jet]; exact h [], fun v => ih ?_⟩
      intro ds
      have a := h (ds ++ [v])
      simp only [partials,List.foldr_append,List.foldr_cons,List.foldr_nil] at a
      exact a
  · intro h ds
    suffices Jet K s (fun r => partials ds (F r)) 0 by
      rw [Jet] at this
      exact this
    induction ds using List.reverseRecOn generalizing F with
    | nil => exact h 0
    | append_singleton l v ih =>
      simp only [partials,List.foldr_append,List.foldr_cons,List.foldr_nil]
      apply ih (F := fun r => dir v (F r))
      intro d
      have a := h (d+1)
      rw [Jet] at a
      exact a.2 v

theorem comparable_order {n l N : ℕ} (m : ℝ) (hn : n ≤ l) (he : l-n ≤ N) :
    phaseOrder (n+n) N (m+m) + N - ((N+n-(l-n) : ℕ) : ℝ)/2 =
      2*m + ((l : ℝ)-n)/2 := by
  unfold phaseOrder
  rw [Nat.cast_sub (by omega : l-n ≤ N+n), Nat.cast_sub hn]
  push_cast
  ring

variable {n N : ℕ}

theorem shellExpansion.rapid {s : ℝ} {F : ℝ → Sym n}
    (h : ∀ X : Set (E n), IsCompact X → ∀ t d, Jet (X ×ˢ frequencyBand n) t F d) :
    shellExpansion s F := by
  refine ⟨fun _ _ => 0, fun _ => Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
  intro L X hX
  simp only [smul_zero, Finset.sum_const_zero, sub_zero]
  exact shellBounds_iff.mpr (h X hX _)

theorem shellExpansion.sum {ι : Type} {s : ℝ} (I : Finset ι) (F : ι → ℝ → Sym n)
    (h : ∀ i ∈ I, shellExpansion s (F i)) :
    shellExpansion s (fun R p => ∑ i ∈ I, F i R p) := by
  classical
  choose! c hc he using h
  refine ⟨fun j p => ∑ i ∈ I, c i j p, ?_, ?_⟩
  · intro j
    filter_upwards [(eventually_all_finset I (p := fun i p => ContDiffAt ℝ ∞ (c i j) p)).mpr (fun i hi => hc i hi j)] with p hp
    exact ContDiffAt.sum (fun i hi => hp i hi)
  · intro L X hX
    apply shellBounds_iff.mpr
    intro d
    have b := Jet.sum I (fun i hi => shellBounds_iff.mp (he i hi L X hX) d)
    apply b.congr
    intro R _ p _
    apply Eventually.of_forall
    intro q
    simp only [Finset.smul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := I) (t := Finset.range L)]

section Morse
open BolkerParameterMorse
variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ X]

def centeredPhase (f : P × X → ℝ) (c : P → X) (W : Submodule ℝ X)
    (z : P × W) : ℝ := f (z.1, c z.1 + z.2.val)

theorem centered_morse
    (f : P × X → ℝ) (c : P → X) (W : Submodule ℝ X) (p : P)
    (hf : ∀ᶠ z in 𝓝 (p,c p), ContDiffAt ℝ ∞ f z)
    (hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q ∧ f (q,c q) = 0 ∧
      fderiv ℝ (fun x => f (q,x)) (c q) = 0)
    (hi : Function.Injective (fderiv ℝ (fderiv ℝ
      (fun u : W => f (p,c p + u.val))) 0)) :
    let F := centeredPhase f c W
    let H := normalH F p
    Function.Bijective H ∧ (∀ u v, H u v = H v u) ∧
      ∃ e : OpenPartialHomeomorph (P × W) (P × W),
        (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧ regularChart e ∧ regularChart e.symm ∧
        ∀ z ∈ e.target, f (z.1,c z.1 + (e.symm z).2.val) = H z.2 z.2 / 2 := by
  let F := centeredPhase f c W
  let u : P × W → P × X := fun z => (z.1,c z.1 + z.2.val)
  have du (z : P × W) (hz : ContDiffAt ℝ ∞ c z.1) : ContDiffAt ℝ ∞ u z :=
    contDiffAt_fst.prodMk ((hz.comp z contDiffAt_fst).add
      (W.subtypeL.contDiff.contDiffAt.comp z contDiffAt_snd))
  have hu : Tendsto u (𝓝 (p,0)) (𝓝 (p,c p)) := by
    simpa [u] using (du (p,0) hc.self_of_nhds.1).continuousAt.tendsto
  have smooth : ∀ᶠ z in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ F z := by
    filter_upwards [hu.eventually hf, continuousAt_fst.eventually hc] with z hz h
    exact hz.comp z (du z h.1)
  have stationary : ∀ᶠ q in 𝓝 p, F (q,0) = 0 ∧ normalD F (q,0) = 0 := by
    filter_upwards [hc, (continuousAt_id.prodMk_nhds hc.self_of_nhds.1.continuousAt).eventually hf]
      with q h hq
    refine ⟨by simpa [F,centeredPhase] using h.2.1, ?_⟩
    have df : HasFDerivAt (fun x => f (q,x)) (0 : X →L[ℝ] ℝ) (c q) := by
      rw [← h.2.2]
      exact (hq.comp (c q) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp) |>.hasFDerivAt
    have da : HasFDerivAt (fun v : W => c q + v.val) W.subtypeL 0 :=
      W.subtypeL.hasFDerivAt.const_add _
    have df' : HasFDerivAt (fun x => f (q,x)) (0 : X →L[ℝ] ℝ) (c q + (0 : W).val) := by simpa using df
    have db := df'.comp (0 : W) da
    exact db.fderiv.trans (by simp)
  have dim : finrank ℝ W = finrank ℝ (W →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] W →L[ℝ] ℝ).finrank_eq,
      finrank_linearMap ℝ ℝ]
    simp
  have bij : Function.Bijective (normalH F p) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := (normalH F p).toLinearMap)).mp hi⟩
  obtain ⟨sym,e,hs,ht,r,t,a⟩ := parameterMorse P W F p smooth stationary bij
  refine ⟨bij,sym,e,hs,ht,r,t,?_⟩
  intro z hz
  have b := a (e.symm z) (e.map_target hz)
  rw [e.right_inv hz] at b
  simpa only [F,centeredPhase,(t.2 z hz).1] using b

variable [MeasurableSpace X] [BorelSpace X]
open MeasureTheory.Measure

def fiberMap (e : OpenPartialHomeomorph (P × X) (P × X)) (p : P) (x : X) :=
  (e (p,x)).2

def fiberDomain (e : OpenPartialHomeomorph (P × X) (P × X)) (p : P) :=
  {x : X | (p,x) ∈ e.source}

omit [FiniteDimensional ℝ P] in
theorem morse_integral (μ : Measure X) [IsAddHaarMeasure μ]
    (e : OpenPartialHomeomorph (P × X) (P × X))
    (he : regularChart e) (ht : regularChart e.symm)
    (p : P) (F Q : X → ℝ) (h : ∀ x ∈ fiberDomain e.symm p, F (fiberMap e.symm p x) = Q x)
    (a : X → ℂ) (R : ℝ) :
    (∫ x in fiberDomain e p, Complex.exp (Complex.I * R * F x) * a x ∂μ) =
    ∫ x in fiberDomain e.symm p, Complex.exp (Complex.I * R * Q x) *
      (|(fderiv ℝ (fiberMap e.symm p) x).det| • a (fiberMap e.symm p x)) ∂μ := by
  let g := fiberMap e.symm p
  let S := fiberDomain e.symm p
  have eq (x) (hx : x ∈ S) : e.symm (p,x) = (p,g x) :=
    Prod.ext (ht.2 _ hx).1 rfl
  have inv (x) (hx : x ∈ S) : e (p,g x) = (p,x) := by
    rw [← eq x hx, e.right_inv hx]
  have image : g '' S = fiberDomain e p := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      show (p,g x) ∈ e.source
      rw [← eq x hx]
      exact e.map_target hx
    · intro hy
      have ey : e (p,y) = (p,fiberMap e p y) := Prod.ext (he.2 _ hy).1 rfl
      refine ⟨fiberMap e p y, ?_, ?_⟩
      · show (p,fiberMap e p y) ∈ e.target
        rw [← ey]
        exact e.map_source hy
      · change (e.symm (p,fiberMap e p y)).2 = y
        rw [← ey,e.left_inv hy]
  have inj : Set.InjOn g S := by
    intro x hx y hy hxy
    have b := inv x hx
    rw [hxy,inv y hy] at b
    exact (congrArg Prod.snd b).symm
  have op : IsOpen S := e.open_target.preimage
    (show Continuous (fun x : X => (p,x)) from continuous_const.prodMk continuous_id)
  have dif (x) (hx : x ∈ S) : HasFDerivWithinAt g (fderiv ℝ g x) S x := by
    have de := ht.1.contDiffAt (e.symm.open_source.mem_nhds (show (p,x) ∈ e.symm.source from hx))
    have du : ContDiffAt ℝ ∞ (fun x : X => (p,x)) x := contDiffAt_const.prodMk contDiffAt_id
    exact ((de.comp x du).snd.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← image, integral_image_eq_integral_abs_det_fderiv_smul μ op.measurableSet dif inj]
  refine setIntegral_congr_fun op.measurableSet ?_
  intro x hx
  dsimp only [g]
  rw [h x hx, mul_smul_comm]

end Morse

section Amplitude
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem improve_large_radius {K : Set P} {s B : ℝ} {L d : ℕ} {F G : ℝ → P → ℂ}
    (h : Jet K s F d) (g : Jet K (s-L) G d)
    (e : ∀ R : ℝ, 1 ≤ R → B < R → ∀ p ∈ K, F R =ᶠ[𝓝 p] G R) :
    Jet K (s-L) F d := by
  have base {F G : ℝ → P → ℂ} (a : Jet K s F 0) (b : Jet K (s-L) G 0)
      (eq : ∀ R : ℝ, 1 ≤ R → B < R → ∀ p ∈ K, F R =ᶠ[𝓝 p] G R) :
      Jet K (s-L) F 0 := by
    rw [Jet] at a b ⊢
    obtain ⟨sm,C,hC,bc⟩ := a
    obtain ⟨_,D,hD,bd⟩ := b
    refine ⟨sm,max D (C * |B| ^ L),le_max_of_le_left hD,?_⟩
    intro R hR p hp
    have rp : 0 < R := by linarith
    by_cases hr : B < R
    · rw [(eq R hR hr p hp).eq_of_nhds]
      exact (bd R hR p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · apply (bc R hR p hp).trans
      calc
        C * R ^ s = C * R ^ L * R ^ (s-L) := by
          rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add rp,add_sub_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_of_le_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le
            ((le_of_not_gt hr).trans (le_abs_self B)) _) hC)) (by positivity)
  induction d generalizing F G with
  | zero => exact base h g e
  | succ d ih =>
    rw [Jet] at h g ⊢
    refine ⟨base h.1 g.1 e, fun v => ih (h.2 v) (g.2 v) ?_⟩
    intro R hR hr p hp
    filter_upwards [(e R hR hr p hp).fderiv (𝕜 := ℝ)] with q hq
    exact DFunLike.congr_fun hq v

/-- The same homogeneous coefficients work on every compact away from the zero
section, even at bounded radii where the symbol cutoff need not equal one. -/
theorem annular_amplitude {s : ℝ} {a : P × E N → ℂ}
    (ha : classicalPhaseAmplitude Set.univ s a) :
    ∃ b : ℕ → P × E N → ℂ,
      (∀ j p, p.2 ≠ 0 → ContDiffAt ℝ ∞ (b j) p) ∧
      ∀ K : Set (P × E N), IsCompact K → (∀ p ∈ K, p.2 ≠ 0) →
      ∀ L d : ℕ, Jet K (s-L) (fun R p => a (dilate R p) -
        ∑ j ∈ Finset.range L, (R ^ (s-j) : ℝ) • b j p) d := by
  obtain ⟨sym,σ,b,hs,hb,hr⟩ := ha
  have sm (j) (p : P × E N) (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (b j) p :=
    (hb j).1.contDiffAt ((isOpen_univ.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds
      (show p ∈ Set.univ ×ˢ {t | t ≠ 0} from ⟨trivial,hp⟩))
  refine ⟨b,sm,?_⟩
  intro K hK hn L d
  have basic := symbolJet sym isOpen_univ hK (fun _ _ => trivial) hn d
  have terms (j : ℕ) (_ : j ∈ Finset.range L) :
      Jet K s (fun R p => (R ^ (s-j) : ℝ) • b j p) d :=
    (Jet.weight hK (s-j) d (fun p hp => sm j p (hn p hp))).up (by simp)
  have neg := Jet.fixed hK d (f := fun _ => (-1 : ℂ)) (fun _ _ => contDiffAt_const)
  have sub := neg.mul (Jet.sum _ terms)
  rw [zero_add] at sub
  have low := basic.add sub
  simp only [neg_one_mul,← sub_eq_add_neg,Function.comp_def] at low
  have high : Jet K (s-L) (fun R => remTerm a (truncCoeff σ b) L ∘ dilate R) d := by
    cases L with
    | zero => simpa [remTerm, Function.comp_def] using basic
    | succ L => exact symbolJet (hr _ (Nat.succ_pos _)) isOpen_univ hK (fun _ _ => trivial) hn d
  obtain ⟨B,cut⟩ := largeCut hK continuous_snd hn hs
  refine improve_large_radius (B := B) low high ?_
  intro R hR hB p hp
  filter_upwards [cut R hR hB p hp, (isOpen_ne_fun continuous_snd continuous_const).mem_nhds
    (show p ∈ {z : P × E N | z.2 ≠ 0} from hn p hp)] with q hq hne
  simp only [Function.comp_apply,remTerm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change _ = σ (R • q.2) * b j (q.1,R • q.2)
  rw [hq,one_mul,(hb j).2 q.1 trivial q.2 hne R (by linarith)]

end Amplitude

theorem frequencyBand_compact (n : ℕ) : IsCompact (frequencyBand n) := by
  apply (isCompact_closedBall (0 : E n) 2).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2

theorem shellExpansion.scale {s : ℝ} {F : ℝ → Sym n} (h : shellExpansion s F)
    (z : ℂ) (t : ℝ) :
    shellExpansion (t+s) (fun R p => z * ((R ^ t : ℝ) • F R p)) := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨fun j p => z * b j p, fun j => (hb j).mono fun p hp => contDiffAt_const.mul hp, ?_⟩
  intro L X hX
  apply shellBounds_iff.mpr
  intro d
  have w := Jet.weight (hX.prod (frequencyBand_compact n)) t d
    (f := fun _ => z) (fun _ _ => contDiffAt_const)
  have a := w.mul (shellBounds_iff.mp (h L X hX) d)
  rw [← add_sub_assoc] at a
  apply a.congr
  intro R hR p _
  refine Eventually.of_forall fun q => ?_
  dsimp only
  rw [mul_sub,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [add_sub_assoc, Real.rpow_add (by linarith : 0 < R),mul_smul,
    smul_mul_assoc,mul_smul_comm]

def unscaledIntegral (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ) (ψ : E N → ℂ)
    (R : ℝ) : Sym n :=
  fun p => ∫ w : E n × E N, Complex.exp (Complex.I * R *
    jointPhase D φ p.1 (InnerProductSpace.toDual ℝ (E n) p.2) w) *
      (a (D.symm (p.1,w.1), R • w.2) * ψ w.2)

theorem comparable_of_unscaled {l : ℕ} {m : ℝ}
    (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ) (ψ : E N → ℂ)
    (hn : n ≤ l) (he : l-n ≤ N)
    (h : shellExpansion (phaseOrder (n+n) N (m+m) - ((N+n-(l-n) : ℕ) : ℝ)/2)
      (unscaledIntegral D φ a ψ)) :
    shellExpansion (2*m + ((l : ℝ)-n)/2) (comparableIntegral D φ a ψ) := by
  have g := h.scale (phaseFactor (n+n) N) N
  rw [← add_sub_assoc, add_comm (N : ℝ), comparable_order m hn he] at g
  unfold comparableIntegral
  simpa only [unscaledIntegral,comparableIntegral,Real.rpow_natCast,Complex.real_smul,
    Complex.ofReal_pow,mul_assoc] using g

theorem comparable_zero {s : ℝ} (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ)
    {ψ : E N → ℂ} (hz : ∀ x, ψ x = 0) :
    shellExpansion s (comparableIntegral D φ a ψ) := by
  apply shellExpansion.rapid
  intro X _ t d
  have z := Jet.sum (K := X ×ˢ frequencyBand n) (s := t) (d := d)
    (∅ : Finset ℕ) (A := fun _ _ _ => 0) (by simp)
  unfold comparableIntegral
  simpa [comparableIntegral,hz] using z

theorem comparable_no_frequency {s : ℝ} (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E 0 → ℝ) (a : E (n+n) × E 0 → ℂ)
    {ψ : E 0 → ℂ} (h : 0 ∉ tsupport ψ) :
    shellExpansion s (comparableIntegral D φ a ψ) := by
  apply comparable_zero
  intro x
  rw [Subsingleton.elim x 0]
  exact not_ne_iff.mp (fun hx => h (subset_tsupport ψ hx))


section NormalMatrix
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ}

theorem normal_matrix (T : E d ≃L[ℝ] W) (H : W →L[ℝ] W →L[ℝ] ℝ)
    (hi : Function.Injective H) (hs : ∀ u v, H u v = H v u) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, M.IsHermitian ∧ M.det ≠ 0 ∧
      ∀ x y : E d, dot x (M.toEuclideanLin y) = H (T x) (T y) := by
  let B : E d →L[ℝ] E d →L[ℝ] ℝ :=
    (T.toContinuousLinearMap.precomp ℝ).comp (H.comp T.toContinuousLinearMap)
  let A : E d →ₗ[ℝ] E d :=
    (InnerProductSpace.toDual ℝ (E d)).symm.toLinearEquiv.toLinearMap.comp B.toLinearMap
  have pair (x y : E d) : inner ℝ (A x) y = H (T x) (T y) := by
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := B x) (x := y)
  have inj : Function.Injective A := by
    intro x y he
    apply T.injective
    apply hi
    ext w
    obtain ⟨z,rfl⟩ := T.surjective w
    rw [← pair,← pair,he]
  let M := Matrix.toEuclideanLin.symm A
  have eq : M.toEuclideanLin = A := Matrix.toEuclideanLin.apply_symm_apply _
  refine ⟨M, Matrix.isSymmetric_toEuclideanLin_iff.mp ?_, ?_, ?_⟩
  · rw [eq]
    intro x y
    rw [pair,real_inner_comm,pair,hs]
  · have hdet : LinearMap.det M.toEuclideanLin ≠ 0 := by
      rw [eq, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot]
      exact not_not.mpr (LinearMap.ker_eq_bot.mpr inj)
    exact fun h => hdet ((LinearMap.det_toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis M).trans h)
  · intro x y
    rw [dot,eq,real_inner_comm,pair,hs]
end NormalMatrix

section Density
open BolkerParameterMorse
variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem det_smooth {D : P → X →L[ℝ] X} {p : P}
    (h : ContDiffAt ℝ ∞ D p) :
    ContDiffAt ℝ ∞ (fun q => (D q).det) p := by
  let b := Module.finBasis ℝ X
  let M := fun q => LinearMap.toMatrix b b (D q).toLinearMap
  have entry (i j) : ContDiffAt ℝ ∞ (fun q => M q i j) p := by
    let c := (b.coord i).toContinuousLinearMap
    have u : ContDiffAt ℝ ∞ (fun q => D q (b j)) p := h.clm_apply contDiffAt_const
    have hh := c.contDiff.contDiffAt.comp p u
    have hc (x : X) : c x = b.repr x i := by simp [c, LinearMap.toContinuousLinearMap]
    simpa only [M, LinearMap.toMatrix_apply, Function.comp_def, hc, ContinuousLinearMap.coe_coe] using hh
  have det (q) : (D q).det = (M q).det := (LinearMap.det_toMatrix b _).symm
  simp only [det,Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  generalize (Finset.univ : Finset (Fin (finrank ℝ X))) = I
  induction I using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (entry (σ i) i).mul ih

def fiberDensity (e : OpenPartialHomeomorph (P × X) (P × X)) (q : P × X) :=
  |(fderiv ℝ (fiberMap e q.1) q.2).det|

theorem fiberDensity_smooth {e : OpenPartialHomeomorph (P × X) (P × X)}
    (h : regularChart e) {q : P × X} (hq : q ∈ e.source) :
    ContDiffAt ℝ ∞ (fiberDensity e) q ∧ 0 < fiberDensity e q := by
  let B := ContinuousLinearMap.inr ℝ P X
  let f := fun z => (e z).2
  have sm (z) (hz : z ∈ e.source) : ContDiffAt ℝ ∞ f z :=
    (h.1.contDiffAt (e.open_source.mem_nhds hz)).snd
  have eq (z : P × X) (hz : z ∈ e.source) :
      fderiv ℝ (fiberMap e z.1) z.2 = (fderiv ℝ f z).comp B := by
    have d : HasFDerivAt (fun x : X => (z.1,x)) B z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact (((sm z hz).differentiableAt (by simp)).hasFDerivAt.comp z.2 d).fderiv
  have ds : ContDiffAt ℝ ∞ (fun z : P × X => fderiv ℝ (fiberMap e z.1) z.2) q := by
    apply (((sm q hq).fderiv_right (m := ∞) (by simp)).clm_comp
      (contDiffAt_const (c := B))).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hq] with z hz
    exact eq z hz
  have ne : (fderiv ℝ (fiberMap e q.1) q.2).det ≠ 0 := (h.2 q hq).2.2
  refine ⟨?_,abs_pos.mpr ne⟩
  unfold fiberDensity
  simpa only [Real.norm_eq_abs] using (det_smooth ds).norm ℝ ne

end Density

section Fiber
open CompactSymbolTransform
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {e : ℕ} {K : Set (E e)}

def fiberDirs (ds : List P) := ds.map (fun x => (x,(0 : E e)))

theorem fiber_partials {f : P × E e → ℂ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x t, t ∉ K → f (x,t) = 0) (ds : List P) :
    ContDiff ℝ ∞ (partials (fiberDirs (e := e) ds) f) ∧
    ∀ x t, t ∉ K → partials (fiberDirs (e := e) ds) f (x,t) = 0 := by
  induction ds with
  | nil => exact ⟨hf,hz⟩
  | cons v ds ih =>
    exact ⟨(ih.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := (v,0))),
      fun x t ht => DFunLike.congr_fun (paramD_zero ih.1 ih.2 x t ht) v⟩

theorem fiber_integral_partials {f : P × E e → ℂ} (hf : ContDiff ℝ ∞ f)
    (hK : IsCompact K) (hz : ∀ x t, t ∉ K → f (x,t) = 0) (ds : List P) :
    partials ds (fun x => ∫ t, f (x,t)) =
      fun x => ∫ t, partials (fiberDirs (e := e) ds) f (x,t) := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext x
    change fderiv ℝ (partials ds _) x v = _
    obtain ⟨hs,hz'⟩ := fiber_partials hf hz ds
    rw [ih, (compact_diff hs hK hz' x).fderiv, ContinuousLinearMap.integral_apply
      (compact_int (paramD_smooth hs) hK (paramD_zero hs hz') x)]
    rfl

theorem fiber_integral_bounds {F : ℝ → P × E e → ℂ} {X : Set P} {s : ℝ}
    (hK : IsCompact K) (hs : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (F R))
    (hz : ∀ R, 1 ≤ R → ∀ x t, t ∉ K → F R (x,t) = 0)
    (hb : shellBounds (X ×ˢ K) s F) :
    shellBounds X s (fun R x => ∫ t, F R (x,t)) := by
  intro ds
  constructor
  · intro R hR x _
    rw [fiber_integral_partials (hs R hR) hK (hz R hR)]
    obtain ⟨a,b⟩ := fiber_partials (hs R hR) (hz R hR) ds
    exact (compact_smooth a hK b).contDiffAt
  obtain ⟨C,hC,b⟩ := (hb (fiberDirs (e := e) ds)).2
  refine ⟨C * volume.real K, by positivity, ?_⟩
  intro R hR x hx
  obtain ⟨_,h0⟩ := fiber_partials (hs R hR) (hz R hR) ds
  rw [fiber_integral_partials (hs R hR) hK (hz R hR)]
  dsimp only
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (h0 x),mul_right_comm C]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    (fun t ht => b R hR (x,t) ⟨hx,ht⟩)


theorem fiber_expansion {s : ℝ} {F : ℝ → (E n × E n) × E e → ℂ}
    {c : ℕ → (E n × E n) × E e → ℂ}
    (hK : IsCompact K)
    (hs : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (F R))
    (hz : ∀ R, 1 ≤ R → ∀ x t, t ∉ K → F R (x,t) = 0)
    (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hc0 : ∀ j x t, t ∉ K → c j (x,t) = 0)
    (hb : ∀ (L : ℕ) (X : Set (E n)), IsCompact X →
      shellBounds ((X ×ˢ frequencyBand n) ×ˢ K) (s-L)
        (fun R q => F R q - ∑ j ∈ Finset.range L, (R ^ (s-j) : ℝ) • c j q)) :
    shellExpansion s (fun R x => ∫ t, F R (x,t)) := by
  refine ⟨fun j x => ∫ t, c j (x,t), fun j => Eventually.of_forall fun _ =>
    (compact_smooth (hc j) hK (hc0 j)).contDiffAt, ?_⟩
  intro L X hX
  have sm (R : ℝ) (hR : 1 ≤ R) : ContDiff ℝ ∞ (fun q =>
      F R q - ∑ j ∈ Finset.range L, (R ^ (s-j) : ℝ) • c j q) :=
    (hs R hR).sub (ContDiff.sum fun j _ => (contDiff_const (c := (R ^ (s-j) : ℝ))).smul (hc j))
  have a := fiber_integral_bounds hK sm
    (fun R hR x t ht => by simp [hz R hR x t ht, fun j => hc0 j x t ht]) (hb L X hX)
  apply shellBounds_iff.mpr
  intro d
  apply (shellBounds_iff.mp a d).congr
  intro R hR p _
  refine Eventually.of_forall fun x => ?_
  have hi (j : ℕ) (_ : j ∈ Finset.range L) :
      Integrable (fun t => (R ^ (s-j) : ℝ) • c j (x,t)) :=
    (compact_int (hc j) hK (hc0 j) x).smul (R ^ (s-j) : ℝ)
  dsimp only
  rw [integral_sub (compact_int (hs R hR) hK (hz R hR) x) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi]
  simp only [integral_smul]

end Fiber

section Disintegration
open MeasureTheory.Measure
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {d e : ℕ}

omit [FiniteDimensional ℝ X] in
theorem split_equiv (L : X →L[ℝ] E e) (hL : Function.Surjective L)
    (T : E d ≃L[ℝ] LinearMap.ker L.toLinearMap) :
    ∃ (A : E e →ₗ[ℝ] X) (B : (E e × E d) ≃L[ℝ] X),
      (∀ t, L (A t) = t) ∧ ∀ t y, B (t,y) = A t + (T y).val := by
  obtain ⟨A,hA⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hL)
  have ha (t) : L (A t) = t := DFunLike.congr_fun hA t
  let B := A.coprod ((LinearMap.ker L.toLinearMap).subtype.comp T.toLinearEquiv.toLinearMap)
  have hb (t y) : B (t,y) = A t + (T y).val := rfl
  have left (t y) : L (B (t,y)) = t := by
    rw [hb,map_add,ha,show L (T y).val = 0 from (T y).property,add_zero]
  have bij : Function.Bijective B := by
    constructor
    · rintro ⟨t,y⟩ ⟨u,z⟩ h
      have eq := congrArg L h
      rw [left,left] at eq
      subst u
      rw [hb,hb] at h
      exact Prod.ext rfl (T.injective (Subtype.ext (add_left_cancel h)))
    · intro x
      let y : LinearMap.ker L.toLinearMap := ⟨x - A (L x), by
        change L (x - A (L x)) = 0
        rw [map_sub,ha,sub_self]⟩
      refine ⟨(L x,T.symm y), ?_⟩
      rw [hb,T.apply_symm_apply]
      change A (L x) + (x - A (L x)) = x
      abel
  exact ⟨A,(LinearEquiv.ofBijective B bij).toContinuousLinearEquiv,ha,hb⟩

variable [MeasurableSpace X] [BorelSpace X]
open scoped ENNReal

omit [FiniteDimensional ℝ X] in
theorem split_integral (μ : Measure X) [IsAddHaarMeasure μ]
    (L : X →L[ℝ] E e) (hL : Function.Surjective L)
    (T : E d ≃L[ℝ] LinearMap.ker L.toLinearMap) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : E e → X, (∀ t, L (c t) = t) →
      ∀ F : X → ℂ, Continuous F → HasCompactSupport F →
      (∫ x, F x ∂μ) = C • ∫ t, ∫ y, F (c t + (T y).val) := by
  obtain ⟨A,B,hA,hB⟩ := split_equiv L hL T
  let ν : Measure (E e × E d) := volume.prod volume
  let ρ := μ.map B.symm
  have : IsAddHaarMeasure ρ := B.symm.isAddHaarMeasure_map μ
  let k := addHaarScalarFactor ρ ν
  have eq : ρ = (k : ℝ≥0∞) • ν := isAddLeftInvariant_eq_smul ρ ν
  refine ⟨k,addHaarScalarFactor_pos_of_isAddHaarMeasure ρ ν,?_⟩
  intro c hc F hF hf
  have hi : Integrable (F ∘ B) ν :=
    (hF.comp B.continuous).integrable_of_hasCompactSupport (hf.comp_homeomorph B.toHomeomorph)
  have changeVar : (∫ x, F x ∂μ) = ∫ z, (F ∘ B) z ∂ρ := by
    have a := integral_map_equiv (μ := μ) B.symm.toHomeomorph.toMeasurableEquiv (F ∘ B)
    change (∫ z, (F ∘ B) z ∂ρ) = ∫ x, F (B (B.symm x)) ∂μ at a
    simpa using a.symm
  rw [changeVar,eq,integral_smul_measure,ENNReal.coe_toReal,integral_prod _ hi]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  let u : LinearMap.ker L.toLinearMap := ⟨c t - A t, by
    change L (c t - A t) = 0
    rw [map_sub,hc,hA,sub_self]⟩
  dsimp only
  rw [← integral_add_left_eq_self (fun y => (F ∘ B) (t,y)) (T.symm u)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [Function.comp_apply,hB,map_add,T.apply_symm_apply,Submodule.coe_add]
  change F (A t + (c t - A t + _)) = _
  congr 1
  abel

end Disintegration

section EuclideanMorse
open BolkerParameterMorse MeasureTheory.Measure
variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {d : ℕ}

def chartAmplitude (e : OpenPartialHomeomorph (P × W) (P × W))
    (T : E d ≃L[ℝ] W) (a : P × W → ℂ) (z : P × E d) : ℂ :=
  e.target.indicator (fun q => fiberDensity e.symm q • a (e.symm q)) (z.1,T z.2)

theorem euclidean_morse (T : E d ≃L[ℝ] W)
    (e : OpenPartialHomeomorph (P × W) (P × W))
    (he : regularChart e) (ht : regularChart e.symm)
    (p : P) (F : W → ℝ) (H : W →L[ℝ] W →L[ℝ] ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ x y : E d, dot x (M.toEuclideanLin y) = H (T x) (T y))
    (h : ∀ x ∈ fiberDomain e.symm p, F (fiberMap e.symm p x) = H x x / 2)
    (a : P × W → ℂ) (ha : ∀ x, (p,x) ∉ e.source → a (p,x) = 0) (R : ℝ) :
    (∫ x, Complex.exp (Complex.I * R * F (T x)) * a (p,T x)) =
      ∫ y, Complex.exp (Complex.I * R * (dot y (M.toEuclideanLin y) : ℂ) / 2) *
        chartAmplitude e T a (p,y) := by
  let μ := volume.map T
  have : IsAddHaarMeasure μ := T.isAddHaarMeasure_map volume
  have b := morse_integral μ e he ht p F (fun x => H x x / 2) h (fun x => a (p,x)) R
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := fiberDomain e p)
      (f := fun x => Complex.exp (Complex.I * R * F x) * a (p,x))
      (fun x hx => mul_eq_zero_of_right _ (ha x hx))] at b
  let U := T.toHomeomorph.toMeasurableEquiv
  have push (f : W → ℂ) : (∫ x, f x ∂μ) = ∫ y, f (T y) := integral_map_equiv U f
  have pushS (f : W → ℂ) (S : Set W) :
      (∫ x in S, f x ∂μ) = ∫ y in T ⁻¹' S, f (T y) := setIntegral_map_equiv U f S
  rw [push, pushS] at b
  refine b.trans ?_
  have hm : MeasurableSet (T ⁻¹' fiberDomain e.symm p) := (e.open_target.preimage
    (show Continuous (fun y : E d => (p,T y)) from continuous_const.prodMk T.continuous)).measurableSet
  rw [← integral_indicator hm]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : (p,T y) ∈ e.target
  · have eq : e.symm (p,T y) = (p,fiberMap e.symm p (T y)) := Prod.ext (ht.2 _ hy).1 rfl
    rw [Set.indicator_of_mem (show y ∈ T ⁻¹' fiberDomain e.symm p from hy)]
    simp only [chartAmplitude,Set.indicator_of_mem hy,eq,hM,Complex.ofReal_div,
      Complex.ofReal_ofNat,mul_div_assoc,fiberDensity]
  · rw [Set.indicator_of_notMem (show y ∉ T ⁻¹' fiberDomain e.symm p from hy)]
    simp [chartAmplitude,hy]


omit [MeasurableSpace W] [BorelSpace W] in
theorem chart_transport [FiniteDimensional ℝ P]
    (T : E d ≃L[ℝ] W) (e : OpenPartialHomeomorph (P × W) (P × W))
    (ht : regularChart e.symm) {K : Set (P × W)}
    (hK : IsCompact K) (hk : K ⊆ e.source) :
    ∃ S : Set (P × E d), IsCompact S ∧
      (∀ a : P × W → ℂ, (∀ q, q ∉ K → a q = 0) →
        ∀ z, z ∉ S → chartAmplitude e T a z = 0) ∧
      ∀ (s : ℝ) (a : ℝ → P × W → ℂ), (∀ R, 1 ≤ R → ∀ q, q ∉ K → a R q = 0) →
      shellBounds K s a → shellBounds Set.univ s (fun R => chartAmplitude e T (a R)) := by
  let U := (ContinuousLinearEquiv.refl ℝ P).prodCongr T
  let S := U.symm '' (e '' K)
  have hs : IsCompact S := (hK.image_of_continuousOn (e.continuousOn.mono hk)).image
    U.symm.continuous
  have mem (z) (hz : z ∈ S) : U z ∈ e.target ∧ e.symm (U z) ∈ K := by
    obtain ⟨_,⟨q,hq,rfl⟩,rfl⟩ := hz
    rw [U.apply_symm_apply,e.left_inv (hk hq)]
    exact ⟨e.map_source (hk hq),hq⟩
  have zero (a : P × W → ℂ) (ha : ∀ q, q ∉ K → a q = 0)
      (z) (hz : z ∉ S) : chartAmplitude e T a z = 0 := by
    change e.target.indicator _ (U z) = 0
    by_cases h : U z ∈ e.target
    · have out : e.symm (U z) ∉ K := fun hq =>
        hz ⟨U z,⟨_,hq,e.right_inv h⟩,U.symm_apply_apply z⟩
      rw [Set.indicator_of_mem h,ha _ out,smul_zero]
    · exact Set.indicator_of_notMem h _
  refine ⟨S,hs,zero,?_⟩
  intro s a ha hb
  let f := e.symm ∘ U
  let g := fun z => (fiberDensity e.symm (U z) : ℂ)
  have fs (z) (hz : z ∈ S) : ContDiffAt ℝ ∞ f z :=
    (ht.1.contDiffAt (e.open_target.mem_nhds (mem z hz).1)).comp z U.contDiff.contDiffAt
  have gs (z) (hz : z ∈ S) : ContDiffAt ℝ ∞ g z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((fiberDensity_smooth ht (mem z hz).1).1.comp z U.contDiff.contDiffAt)
  have sub : shellBounds (f '' S) s a := by
    intro ds
    obtain ⟨sm,C,hC,b⟩ := hb ds
    have incl : f '' S ⊆ K := by rintro _ ⟨z,hz,rfl⟩; exact (mem z hz).2
    exact ⟨fun R hR q hq => sm R hR q (incl hq),C,hC,fun R hR q hq => b R hR q (incl hq)⟩
  have localBound : shellBounds S s (fun R => chartAmplitude e T (a R)) := by
    apply shellBounds_iff.mpr
    intro k
    have j := (Jet.fixed hs k gs).mul (Jet.comp hs fs (shellBounds_iff.mp sub k))
    rw [zero_add] at j
    apply j.congr
    intro R _ z hz
    filter_upwards [U.continuous.continuousAt (e.open_target.mem_nhds (mem z hz).1)] with w hw
    change e.target.indicator _ (U w) = g w * a R (f w)
    rw [Set.indicator_of_mem (show U w ∈ e.target from hw),Complex.real_smul]
    rfl
  intro ds
  obtain ⟨sm,C,hC,b⟩ := localBound ds
  have van (R : ℝ) (hR : 1 ≤ R) (z) (hz : z ∉ S) :
      partials ds (chartAmplitude e T (a R)) =ᶠ[𝓝 z] fun _ => 0 := by
    clear sm b
    induction ds with
    | nil => exact (hs.isClosed.isOpen_compl.eventually_mem hz).mono fun w hw => zero _ (ha R hR) w hw
    | cons v ds ih =>
      filter_upwards [ih.eventuallyEq_nhds] with w hw
      change fderiv ℝ (partials ds _) w v = 0
      rw [hw.fderiv_eq]
      simp
  refine ⟨?_,C,hC,?_⟩
  · intro R hR z _
    by_cases hz : z ∈ S
    · exact sm R hR z hz
    · exact contDiffAt_const.congr_of_eventuallyEq (van R hR z hz)
  · intro R hR z _
    by_cases hz : z ∈ S
    · exact b R hR z hz
    · rw [(van R hR z hz).self_of_nhds,norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (by linarith) _)

end EuclideanMorse

section UniformQuadratic
open SymbolStationary JointExpansions.AN15
open scoped Real
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ℕ}

theorem shellBounds.direction {K : Set P} {s : ℝ} {a : ℝ → P → ℂ}
    (h : shellBounds K s a) (v : P) :
    shellBounds K s (fun R => dir v (a R)) := by
  apply shellBounds_iff.mpr
  intro k
  have b := shellBounds_iff.mp h (k+1)
  rw [Jet] at b
  exact b.2 v

theorem normal_derivative_bounds {a : ℝ → P × E d → ℂ}
    (h : shellBounds Set.univ 0 a) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p y,
      ‖iteratedFDeriv ℝ j (fun z => a R (p,z)) y‖ ≤ C := by
  induction j generalizing a with
  | zero =>
    obtain ⟨C,hC,b⟩ := (h []).2
    refine ⟨C,hC,fun R hR p y => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    simpa only [Real.rpow_zero,mul_one,partials,List.foldr_nil] using b R hR (p,y) trivial
  | succ j ih =>
    choose C hc b using fun i : Fin d => ih (h.direction (0,KernelLimit.axis i))
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hc i),fun R hR p y => ?_⟩
    have sm : ContDiff ℝ ∞ (a R) := contDiff_iff_contDiffAt.mpr fun q => (h []).1 R hR q trivial
    have sc : ContDiff ℝ ∞ (fun z => a R (p,z)) :=
      sm.comp (contDiff_const.prodMk contDiff_id)
    apply (KernelLimit.coord_norm (U := ⊤) sc.contDiffOn (x := y) trivial j).trans
    apply Finset.sum_le_sum
    intro i _
    have eq : (fun z => fderiv ℝ (fun t => a R (p,t)) z (KernelLimit.axis i)) =
        fun z => dir (0,KernelLimit.axis i) (a R) (p,z) := by
      funext z
      have hd := ((sm.differentiable (by simp)) (p,z)).hasFDerivAt.comp z
        ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id z))
      exact DFunLike.congr_fun hd.fderiv (KernelLimit.axis i)
    rw [eq]
    exact b i R hR p y

def fixedChart (P : Type) : Chart (Set.Ici (1:ℝ) × P) Empty where
  R z := z.1.val
  lower z := z.1.property
  radial := Empty.elim
  path := Empty.elim
  interval := Empty.elim
  start i := i.elim
  mem i := i.elim
  convex i := i.elim
  speed i := i.elim

theorem uniform_amplitude {a : ℝ → P × E d → ℂ} {K : Set (E d)}
    (hK : IsCompact K) (h : shellBounds Set.univ 0 a)
    (ha : ∀ R, 1 ≤ R → ∀ p y, y ∉ K → a R (p,y) = 0) :
    Amplitude (fixedChart P) K (fun _ z y => a z.1.val (z.2,y)) := by
  refine ⟨hK,?_,?_,?_,fun _ _ i => i.elim⟩
  · intro _ z
    have sm : ContDiff ℝ ∞ (a z.1.val) :=
      contDiff_iff_contDiffAt.mpr fun q => (h []).1 _ z.1.property q trivial
    exact sm.comp (contDiff_const.prodMk contDiff_id)
  · intro _ z
    apply closure_minimal _ hK.isClosed
    intro y hy
    exact Classical.byContradiction fun hn => hy (ha _ z.1.property _ _ hn)
  · intro _ m
    choose C hc b using normal_derivative_bounds h
    refine ⟨∑ i ∈ Finset.range (m+1), C i,Finset.sum_nonneg (fun i _ => hc i),?_⟩
    intro z i hi y _
    exact (b i _ z.1.property z.2 y).trans
      (Finset.single_le_sum (f := C) (fun j _ => hc j) (Finset.mem_range.mpr (by omega)))


variable (H : Matrix (Fin d) (Fin d) ℝ)

def normalOp (b : P × E d → ℂ) (q : P × E d) :=
  quadraticOp H (fun y => b (q.1,y)) q.2

def normalIter (j : ℕ) (b : P × E d → ℂ) (q : P × E d) :=
  quadraticOpIterate H j (fun y => b (q.1,y)) q.2

theorem normalOp_formula {b : P × E d → ℂ} (hb : ContDiff ℝ ∞ b) :
    normalOp H b = fun q => ∑ i, ∑ j, (H⁻¹ i j : ℂ) *
      dir (0,KernelLimit.axis i) (dir (0,KernelLimit.axis j) b) q := by
  have eq {a : P × E d → ℂ} (ha : ContDiff ℝ ∞ a) (p : P) (i : Fin d) :
      coordPartial i (fun y => a (p,y)) = fun y => dir (0,KernelLimit.axis i) a (p,y) := by
    funext y
    exact DFunLike.congr_fun (((ha.differentiable (by simp)) (p,y)).hasFDerivAt.comp y
      ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id y))).fderiv (KernelLimit.axis i)
  funext q
  unfold normalOp quadraticOp
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have sm : ContDiff ℝ ∞ (dir (0,KernelLimit.axis j) b) :=
    (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [eq hb,eq sm]

theorem dir_smooth {f : P → ℂ} (hf : ContDiff ℝ ∞ f) (v : P) :
    ContDiff ℝ ∞ (dir v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dir_weighted_sum {ι : Type} (I : Finset ι) (z : ι → ℂ) (a : ι → P → ℂ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (v : P) :
    dir v (fun p => ∑ i ∈ I, z i * a i p) =
      fun p => ∑ i ∈ I, z i * dir v (a i) p := by
  funext x
  unfold dir
  rw [fderiv_fun_sum (fun i _ => ((ha i).differentiable (by simp) x).const_mul (z i)),
    sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact DFunLike.congr_fun (((ha i).differentiable (by simp) x).hasFDerivAt.const_mul (z i)).fderiv v

theorem normalIter_smooth {b : P × E d → ℂ} (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    ContDiff ℝ ∞ (normalIter H j b) ∧ ∀ v, dir v (normalIter H j b) =
      normalIter H j (dir v b) := by
  induction j with
  | zero => exact ⟨hb,fun _ => rfl⟩
  | succ j ih =>
    have recEq (a : P × E d → ℂ) :
        normalIter H (j+1) a = normalOp H (normalIter H j a) := by
      funext q
      simp only [normalIter,quadraticOpIterate,Function.iterate_succ_apply',normalOp]
    rw [recEq,normalOp_formula H ih.1]
    let a := normalIter H j b
    let D := fun i : Fin d => ((0 : P),KernelLimit.axis i)
    have sm (i k) : ContDiff ℝ ∞ (dir (D i) (dir (D k) a)) :=
      dir_smooth (dir_smooth ih.1 _) _
    have ss (i) : ContDiff ℝ ∞ (fun q => ∑ k, (H⁻¹ i k : ℂ) * dir (D i) (dir (D k) a) q) :=
      ContDiff.sum fun k _ => contDiff_const.mul (sm i k)
    refine ⟨ContDiff.sum fun i _ => ss i,?_⟩
    intro v
    rw [recEq,← ih.2 v,normalOp_formula H (dir_smooth ih.1 _)]
    have swap (i k) : dir v (dir (D i) (dir (D k) a)) = dir (D i) (dir (D k) (dir v a)) := by
      funext q
      exact KernelLimit.partials_perm isOpen_univ ih.1.contDiffOn
        (show [v,D i,D k].Perm [D i,D k,v] from
          (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))) (Set.mem_univ q)
    have outer := dir_weighted_sum Finset.univ (fun _ : Fin d => (1:ℂ)) _ ss v
    simp only [one_mul] at outer
    rw [outer]
    funext q
    apply Finset.sum_congr rfl
    intro i _
    rw [dir_weighted_sum _ _ _ (sm i)]
    simp only [swap]
    rfl


def qWave (R : ℝ) (y : E d) :=
  Complex.exp (Complex.I * R * (dot y (H.toEuclideanLin y) : ℂ) / 2)

def qFactor (R : ℝ) : ℂ :=
  ↑((2 * π / R) ^ ((d : ℝ) / 2) : ℝ) *
    Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)

def qWeight (R : ℝ) (j : ℕ) : ℂ :=
  qFactor H R * ((Complex.I / 2) ^ j / (j.factorial * (R : ℂ) ^ j))

def qIntegral (R : ℝ) (b : P × E d → ℂ) (x : P) :=
  ∫ y, qWave H R y * b (x,y)

def qError (L : ℕ) (R : ℝ) (b : P × E d → ℂ) (x : P) :=
  qIntegral H R b x - ∑ j ∈ Finset.range L, qWeight H R j * normalIter H j b (x,0)

theorem qFactor_scale {R : ℝ} (hR : 0 < R) :
    qFactor H R = (R ^ (-(d : ℝ)/2) : ℝ) • qFactor H 1 := by
  unfold qFactor
  rw [Real.div_rpow (by positivity) hR.le,neg_div,Real.rpow_neg hR.le,div_one,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div]
  ring

theorem qError_bound (hh : H.IsHermitian) (hd : H.det ≠ 0) {a : ℝ → P × E d → ℂ}
    {K : Set (E d)} (hK : IsCompact K) (h : shellBounds Set.univ 0 a)
    (ha : ∀ R, 1 ≤ R → ∀ p y, y ∉ K → a R (p,y) = 0) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p,
      ‖qError H L R (a R) p‖ ≤ C * R ^ (-(d : ℝ)/2 - L) := by
  obtain ⟨r,_,hb,he⟩ := SymbolStationary.expansion (uniform_amplitude hK h ha) H hh hd L
  obtain ⟨C,hC,b⟩ := hb []
  refine ⟨‖qFactor H 1‖ * C,by positivity,?_⟩
  intro R hR p
  let z : Set.Ici (1:ℝ) × P := (⟨R,hR⟩,p)
  have eq : qError H L R (a R) p = qFactor H R * r [] z := by
    have hz := he z
    rw [mul_add,Finset.mul_sum] at hz
    apply sub_eq_of_eq_add'
    simp only [qWeight,mul_assoc]
    exact hz
  have rp : 0 < R := by linarith
  rw [eq,norm_mul,qFactor_scale H rp,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos rp _),Real.rpow_sub rp,Real.rpow_natCast]
  have est : ‖r [] z‖ ≤ C * (R ^ L)⁻¹ := b z
  exact (mul_le_mul_of_nonneg_left est (by positivity :
    0 ≤ R ^ (-(d : ℝ)/2) * ‖qFactor H 1‖)).trans_eq (by ring)

theorem qWave_smooth (R : ℝ) : ContDiff ℝ ∞ (qWave H R) := by
  have w : ContDiff ℝ ∞ (fun y => dot y (H.toEuclideanLin y)) :=
    contDiff_id.inner ℝ H.toEuclideanLin.toContinuousLinearMap.contDiff
  unfold qWave
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp w)).div_const _).cexp


open CompactSymbolTransform
variable [FiniteDimensional ℝ P]

theorem qError_direction {b : P × E d → ℂ} {K : Set (E d)}
    (hK : IsCompact K) (hb : ContDiff ℝ ∞ b)
    (hz : ∀ p y, y ∉ K → b (p,y) = 0) (L : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (qError H L R b) ∧ ∀ v,
      dir v (qError H L R b) = qError H L R (dir (v,0) b) := by
  let f := fun z : P × E d => qWave H R z.2 * b z
  have fs : ContDiff ℝ ∞ f := ((qWave_smooth H R).comp contDiff_snd).mul hb
  have fz (p y) (hy : y ∉ K) : f (p,y) = 0 := mul_eq_zero_of_right _ (hz p y hy)
  have is : ContDiff ℝ ∞ (qIntegral H R b) := compact_smooth fs hK fz
  have di (v : P) : dir v (qIntegral H R b) = qIntegral H R (dir (v,0) b) := by
    funext p
    change fderiv ℝ (fun x => ∫ y, f (x,y)) p v = _
    rw [(compact_diff fs hK fz p).fderiv,ContinuousLinearMap.integral_apply
      (compact_int (paramD_smooth fs) hK (paramD_zero fs fz) p)]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have eq := (paramD_at fs p y).unique ((paramD_at hb p y).const_mul (qWave H R y))
    exact DFunLike.congr_fun eq v
  let c := fun j (p : P) => normalIter H j b (p,0)
  have cs (j) : ContDiff ℝ ∞ (c j) :=
    (normalIter_smooth H hb j).1.comp (contDiff_id.prodMk contDiff_const)
  have dc (v : P) (j) : dir v (c j) = fun p => normalIter H j (dir (v,0) b) (p,0) := by
    funext p
    rw [← (normalIter_smooth H hb j).2]
    exact DFunLike.congr_fun (paramD_at (normalIter_smooth H hb j).1 p 0).fderiv v
  let g := fun p => ∑ j ∈ Finset.range L, qWeight H R j * c j p
  have gs : ContDiff ℝ ∞ g := ContDiff.sum fun j _ => contDiff_const.mul (cs j)
  refine ⟨is.sub gs,?_⟩
  intro v
  have dg : dir v g = _ := dir_weighted_sum (Finset.range L) (qWeight H R) c cs v
  funext p
  change fderiv ℝ (fun x => qIntegral H R b x - g x) p v = _
  rw [fderiv_fun_sub (is.differentiable (by simp) p) (gs.differentiable (by simp) p),
    sub_apply]
  change dir v (qIntegral H R b) p - dir v g p = _
  rw [di,dg]
  simp only [dc]
  rfl

theorem qError_estimate (hh : H.IsHermitian) (hd : H.det ≠ 0) {a : ℝ → P × E d → ℂ}
    {K : Set (E d)} (hK : IsCompact K) (h : shellBounds Set.univ 0 a)
    (ha : ∀ R, 1 ≤ R → ∀ p y, y ∉ K → a R (p,y) = 0) (L : ℕ) :
    shellBounds Set.univ (-(d : ℝ)/2 - L) (fun R => qError H L R (a R)) := by
  apply shellBounds_iff.mpr
  intro k
  induction k generalizing a with
  | zero =>
    rw [Jet]
    obtain ⟨C,hC,b⟩ := qError_bound H hh hd hK h ha L
    refine ⟨fun R hR p _ => ?_,C,hC,fun R hR p _ => b R hR p⟩
    exact (qError_direction H hK (contDiff_iff_contDiffAt.mpr fun q =>
      (h []).1 R hR q trivial) (ha R hR) L R).1.contDiffAt
  | succ k ih =>
    rw [Jet]
    refine ⟨(ih h ha).base,fun v => ?_⟩
    have sm (R) (hR : 1 ≤ R) : ContDiff ℝ ∞ (a R) :=
      contDiff_iff_contDiffAt.mpr fun q => (h []).1 R hR q trivial
    apply (ih (h.direction (v,0)) (fun R hR p y hy =>
      DFunLike.congr_fun (paramD_zero (sm R hR) (ha R hR) p y hy) v)).congr
    intro R hR p _
    exact Filter.EventuallyEq.of_eq ((qError_direction H hK (sm R hR) (ha R hR) L R).2 v)


omit [FiniteDimensional ℝ P] in
theorem shellBounds.scale {K : Set P} {s : ℝ} {a : ℝ → P → ℂ}
    (h : shellBounds K s a) (t : ℝ) :
    shellBounds K (t+s) (fun R x => (R ^ t : ℝ) • a R x) := by
  apply shellBounds_iff.mpr
  intro k
  have wt : Jet K t (fun R _ => ((R ^ t : ℝ) : ℂ)) k := by
    induction k with
    | zero =>
      rw [Jet]
      refine ⟨fun _ _ _ _ => contDiffAt_const,1,zero_le_one,fun R hR _ _ => ?_⟩
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        one_mul]
    | succ k ih =>
      rw [Jet]
      refine ⟨ih.base,fun v => ?_⟩
      have z := Jet.sum (K := K) (s := t) (d := k)
        (∅ : Finset ℕ) (A := fun _ _ _ => 0) (by simp)
      apply z.congr
      intro R _ p _
      exact Eventually.of_forall fun q => by simp [dir]
  simpa only [Complex.real_smul] using wt.mul (shellBounds_iff.mp h k)

theorem quadratic_order (hh : H.IsHermitian) (hd : H.det ≠ 0) {a : ℝ → P × E d → ℂ}
    {K : Set (E d)} {s : ℝ} (hK : IsCompact K) (h : shellBounds Set.univ s a)
    (ha : ∀ R, 1 ≤ R → ∀ p y, y ∉ K → a R (p,y) = 0) :
    shellBounds Set.univ (s-d/2) (fun R => qIntegral H R (a R)) := by
  have g := h.scale (-s)
  rw [neg_add_cancel] at g
  have b := qError_estimate H hh hd hK g (fun R hR p y hy =>
    by simp [ha R hR p y hy]) 0
  have c := b.scale s
  rw [Nat.cast_zero,sub_zero,neg_div,← sub_eq_add_neg] at c
  apply shellBounds_iff.mpr
  intro k
  apply (shellBounds_iff.mp c k).congr
  intro R hR p _
  refine Eventually.of_forall fun x => ?_
  have rp : 0 < R := by linarith
  simp only [qError,Finset.range_zero,Finset.sum_empty,sub_zero,qIntegral,
    mul_smul_comm,integral_smul,smul_smul,Real.rpow_neg rp.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos rp s).ne',one_smul]

theorem qWeight_scale (j : ℕ) {R : ℝ} (hR : 0 < R) :
    qWeight H R j = (R ^ (-(d : ℝ)/2 - j) : ℝ) • qWeight H 1 j := by
  unfold qWeight
  rw [qFactor_scale H hR,Real.rpow_sub hR,Real.rpow_natCast]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_one,
    one_pow,mul_one,div_eq_mul_inv,mul_inv_rev]
  ring

def qCoeff (c : ℕ → P × E d → ℂ) (k : ℕ) (p : P) :=
  ∑ ij ∈ Finset.antidiagonal k, qWeight H 1 ij.2 * normalIter H ij.2 (c ij.1) (p,0)

omit [FiniteDimensional ℝ P] in
theorem qCoeff_smooth {c : ℕ → P × E d → ℂ} (hc : ∀ j, ContDiff ℝ ∞ (c j)) (k : ℕ) :
    ContDiff ℝ ∞ (qCoeff H c k) := by
  apply ContDiff.sum
  intro ij _
  exact contDiff_const.mul ((normalIter_smooth H (hc ij.1) ij.2).1.comp
    (contDiff_id.prodMk contDiff_const))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem qCoeff_sum (c : ℕ → P × E d → ℂ) (s : ℝ) (L : ℕ) (p : P)
    {R : ℝ} (hR : 0 < R) :
    (∑ k ∈ Finset.range L, (R ^ (s-d/2-k) : ℝ) • qCoeff H c k p) =
      ∑ i ∈ Finset.range L, (R ^ (s-i) : ℝ) •
        ∑ j ∈ Finset.range (L-i), qWeight H R j * normalIter H j (c i) (p,0) := by
  let f := fun ij : ℕ × ℕ => (R ^ (s-ij.1) : ℝ) •
    (qWeight H R ij.2 * normalIter H ij.2 (c ij.1) (p,0))
  refine Eq.trans ?_ ((triangle L f).trans ?_)
  · apply Finset.sum_congr rfl
    intro k _
    unfold qCoeff
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have e := Finset.mem_antidiagonal.mp hij
    unfold f
    rw [qWeight_scale H _ hR,smul_mul_assoc,smul_smul,← Real.rpow_add hR,← e,Nat.cast_add]
    congr 2
    ring
  · simp only [f,Finset.smul_sum]


theorem quadratic_expansion (hh : H.IsHermitian) (hd : H.det ≠ 0)
    {a : ℝ → P × E d → ℂ} {c : ℕ → P × E d → ℂ}
    {K : Set (E d)} {s : ℝ} (hK : IsCompact K)
    (ha : ∀ R, 1 ≤ R → ∀ p y, y ∉ K → a R (p,y) = 0)
    (hc : ∀ j, shellBounds Set.univ 0 (fun _ => c j))
    (hz : ∀ j p y, y ∉ K → c j (p,y) = 0)
    (hb : ∀ L : ℕ, shellBounds Set.univ (s-L) (fun R q =>
      a R q - ∑ j ∈ Finset.range L, (R ^ (s-j) : ℝ) • c j q)) (L : ℕ) :
    shellBounds Set.univ (s-d/2-L) (fun R p => qIntegral H R (a R) p -
      ∑ j ∈ Finset.range L, (R ^ (s-d/2-j) : ℝ) • qCoeff H c j p) := by
  have inErr := quadratic_order H hh hd hK (hb L) (fun R hR p y hy =>
    by simp [ha R hR p y hy,fun j => hz j p y hy])
  rw [show s-L-d/2 = s-d/2-L by ring] at inErr
  have terms (i : ℕ) (hi : i ∈ Finset.range L) :
      shellBounds Set.univ (s-d/2-L)
        (fun R p => (R ^ (s-i) : ℝ) • qError H (L-i) R (c i) p) := by
    have w := (qError_estimate H hh hd hK (hc i) (fun _ _ => hz i) (L-i)).scale (s-i)
    rw [Nat.cast_sub (Finset.mem_range.mp hi).le,
      show s-i+(-(d : ℝ)/2-(L-i)) = s-d/2-L by ring] at w
    exact w
  apply shellBounds_iff.mpr
  intro k
  have tot := Jet.sum (Finset.range L) (fun i hi => shellBounds_iff.mp (terms i hi) k)
  apply ((shellBounds_iff.mp inErr k).add tot).congr
  intro R hR p _
  refine Eventually.of_forall fun x => ?_
  have rp : 0 < R := by linarith
  have sm : ContDiff ℝ ∞ (a R) := by
    have g := hb 0
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero] at g
    exact contDiff_iff_contDiffAt.mpr fun q => (g []).1 R hR q trivial
  have sc (j) : ContDiff ℝ ∞ (c j) :=
    contDiff_iff_contDiffAt.mpr fun q => (hc j []).1 1 le_rfl q trivial
  have hi : Integrable (fun y => qWave H R y * a R (x,y)) :=
    compact_int (((qWave_smooth H R).comp contDiff_snd).mul sm) hK
      (fun p y hy => mul_eq_zero_of_right _ (ha R hR p y hy)) x
  have hj (j : ℕ) (_ : j ∈ Finset.range L) :
      Integrable (fun y => (R ^ (s-j) : ℝ) • (qWave H R y * c j (x,y))) :=
    (compact_int (((qWave_smooth H R).comp contDiff_snd).mul (sc j)) hK
      (fun p y hy => mul_eq_zero_of_right _ (hz j p y hy)) x).smul (R ^ (s-j) : ℝ)
  dsimp only
  rw [qCoeff_sum H c s L x rp]
  simp only [qError,qIntegral,mul_sub,Finset.mul_sum,mul_smul_comm,smul_sub]
  rw [integral_sub hi (integrable_finsetSum _ hj),integral_finsetSum _ hj]
  simp only [integral_smul,Finset.sum_sub_distrib]
  abel


omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem qCoeff_vanish {c : ℕ → P × E d → ℂ} {p : P}
    (h : ∀ i y, c i (p,y) = 0) (k : ℕ) : qCoeff H c k p = 0 := by
  have z (j : ℕ) : quadraticOpIterate H j 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold quadraticOpIterate at ih ⊢
      rw [Function.iterate_succ_apply',ih]
      funext y
      have zero (i : Fin d) : coordPartial i 0 = 0 := by funext t; simp [coordPartial]
      simp [quadraticOp,zero]
  apply Finset.sum_eq_zero
  intro ij _
  unfold normalIter
  simp only [h]
  exact mul_eq_zero_of_right _ (congrFun (z ij.2) 0)

theorem integrated_quadratic {e : ℕ} (hh : H.IsHermitian) (hd : H.det ≠ 0)
    {a : ℝ → ((E n × E n) × E e) × E d → ℂ}
    {c : ℕ → ((E n × E n) × E e) × E d → ℂ}
    {S : Set (((E n × E n) × E e) × E d)} {s : ℝ} (hS : IsCompact S)
    (ha : ∀ R, 1 ≤ R → ∀ q, q ∉ S → a R q = 0)
    (hc : ∀ j, shellBounds Set.univ 0 (fun _ => c j))
    (hz : ∀ j q, q ∉ S → c j q = 0)
    (hb : ∀ L : ℕ, shellBounds Set.univ (s-L) (fun R q =>
      a R q - ∑ j ∈ Finset.range L, (R ^ (s-j) : ℝ) • c j q)) :
    shellExpansion (s-d/2) (fun R x => ∫ t, qIntegral H R (a R) (x,t)) := by
  let K := Prod.snd '' S
  let Y := (fun q : ((E n × E n) × E e) × E d => q.1.2) '' S
  have hk : IsCompact K := hS.image continuous_snd
  have hy : IsCompact Y := hS.image (continuous_snd.comp continuous_fst)
  have hb' := quadratic_expansion H hh hd hk
    (fun R hR p y hn => ha R hR (p,y) fun h => hn ⟨_,h,rfl⟩) hc
    (fun j p y hn => hz j (p,y) fun h => hn ⟨_,h,rfl⟩) hb
  apply fiber_expansion (c := qCoeff H c) hy
  · intro R hR
    have g := hb' 0
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero] at g
    exact contDiff_iff_contDiffAt.mpr fun q => (g []).1 R hR q trivial
  · intro R hR x t ht
    have ne (y : E d) : ((x,t),y) ∉ S := fun h => ht ⟨_,h,rfl⟩
    simp [qIntegral,fun y => ha R hR _ (ne y)]
  · exact qCoeff_smooth H fun j => contDiff_iff_contDiffAt.mpr fun q =>
      (hc j []).1 1 le_rfl q trivial
  · intro j x t ht
    exact qCoeff_vanish H (fun i y => hz i _ fun h => ht ⟨_,h,rfl⟩) j
  · intro L X _ ds
    obtain ⟨sm,C,hC,b⟩ := hb' L ds
    exact ⟨fun R hR q _ => sm R hR q trivial,C,hC,fun R hR q _ => b R hR q trivial⟩

end UniformQuadratic

theorem shellExpansion.congr {s : ℝ} {F G : ℝ → Sym n} (h : shellExpansion s F)
    (he : ∀ R, 1 ≤ R → ∀ p, F R p = G R p) : shellExpansion s G := by
  obtain ⟨c,hc,b⟩ := h
  refine ⟨c,hc,?_⟩
  intro L X hX
  apply shellBounds_iff.mpr
  intro k
  apply (shellBounds_iff.mp (b L X hX) k).congr
  intro R hR p _
  exact Eventually.of_forall fun q => by dsimp only; rw [he R hR]

section LocalMorse
open BolkerParameterMorse
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {e d : ℕ}

abbrev LocalParam (n e : ℕ) := (E n × E n) × E e

theorem localized_morse_expansion
    (T : E d ≃L[ℝ] W)
    (u : OpenPartialHomeomorph (LocalParam n e × W) (LocalParam n e × W))
    (hu : regularChart u) (hv : regularChart u.symm)
    (F : LocalParam n e × W → ℝ) (H : W →L[ℝ] W →L[ℝ] ℝ)
    (hi : Function.Injective H) (hs : ∀ x y, H x y = H y x)
    (hF : ∀ q ∈ u.target, F (u.symm q) = H q.2 q.2 / 2)
    {K : Set (LocalParam n e × W)} (hK : IsCompact K) (hk : K ⊆ u.source)
    {s : ℝ} {a : ℝ → LocalParam n e × W → ℂ} {c : ℕ → LocalParam n e × W → ℂ}
    (ha : ∀ R, 1 ≤ R → ∀ q, q ∉ K → a R q = 0)
    (hc : ∀ j q, q ∈ K → ContDiffAt ℝ ∞ (c j) q)
    (hz : ∀ j q, q ∉ K → c j q = 0)
    (hb : ∀ L : ℕ, shellBounds K (s-L)
      (fun R q => a R q - ∑ j ∈ Finset.range L, (R ^ (s-j) : ℝ) • c j q)) :
    shellExpansion (s-d/2) (fun R x => ∫ t, ∫ y,
      Complex.exp (Complex.I * R * F ((x,t),T y)) * a R ((x,t),T y)) := by
  obtain ⟨M,hm,hd,hM⟩ := normal_matrix T H hi hs
  obtain ⟨S,hS,z,b⟩ := chart_transport T u hv hK hk
  have rem (L : ℕ) : shellBounds Set.univ (s-L)
      (fun R q => chartAmplitude u T (a R) q -
        ∑ j ∈ Finset.range L, (R ^ (s-j) : ℝ) • chartAmplitude u T (c j) q) := by
    have r := b _ _ (fun R hR q hq => by simp [ha R hR q hq,fun j => hz j q hq]) (hb L)
    apply shellBounds_iff.mpr
    intro k
    apply (shellBounds_iff.mp r k).congr
    intro R _ p _
    refine Eventually.of_forall fun q => ?_
    by_cases h : (q.1,T q.2) ∈ u.target
    · simp only [chartAmplitude,Set.indicator_of_mem h,smul_sub,Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact smul_comm _ _ _
    · simp [chartAmplitude,h]
  have coeff (j) : shellBounds Set.univ 0 (fun _ => chartAmplitude u T (c j)) :=
    b 0 (fun _ => c j) (fun _ _ => hz j) (shellBounds_iff.mpr fun k => Jet.fixed hK k (hc j))
  apply (integrated_quadratic M hm hd hS (fun R hR => z _ (ha R hR)) coeff
    (fun j => z _ (hz j)) rem).congr
  intro R hR x
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  let p : LocalParam n e := (x,t)
  have phase (w) (hw : w ∈ fiberDomain u.symm p) :
      F (p,fiberMap u.symm p w) = H w w / 2 := by
    have eq : u.symm (p,w) = (p,fiberMap u.symm p w) := Prod.ext (hv.2 _ hw).1 rfl
    rw [← eq]
    exact hF _ hw
  exact (euclidean_morse T u hu hv p (fun w => F (p,w)) H M hM phase (a R)
    (fun w hw => ha R hR _ fun h => hw (hk h)) R).symm

end LocalMorse

section Stationary
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {e d : ℕ}

theorem stationary_neighborhood
    (f : LocalParam n e × X → ℝ) (c : LocalParam n e → X)
    (W : Submodule ℝ X) (T : E d ≃L[ℝ] W) (p : LocalParam n e)
    (hf : ∀ᶠ z in 𝓝 (p,c p), ContDiffAt ℝ ∞ f z)
    (hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q ∧ f (q,c q) = 0 ∧
      fderiv ℝ (fun x => f (q,x)) (c q) = 0)
    (hi : Function.Injective (fderiv ℝ (fderiv ℝ
      (fun u : W => f (p,c p + u.val))) 0)) :
    ∃ U ∈ 𝓝 (p,(0 : W)), ∀ (K : Set (LocalParam n e × W)), IsCompact K → K ⊆ U →
      ∀ (g : LocalParam n e × W → E (n+n) × E N),
      (∀ q ∈ K, ContDiffAt ℝ ∞ g q ∧ (g q).2 ≠ 0) →
      ∀ (χ : LocalParam n e × W → ℂ), (∀ q ∈ K, ContDiffAt ℝ ∞ χ q) →
      (∀ q, q ∉ K → χ q = 0) →
      ∀ (s : ℝ) (a : E (n+n) × E N → ℂ), classicalPhaseAmplitude Set.univ s a →
        shellExpansion (s-d/2) (fun R x => ∫ t, ∫ y,
          Complex.exp (Complex.I * R * centeredPhase f c W ((x,t),T y)) *
            (χ ((x,t),T y) * a (dilate R (g ((x,t),T y))))) := by
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  obtain ⟨bij,sym,u,hu,_,reg,inv,quad⟩ := centered_morse f c W p hf hc hi
  refine ⟨u.source,u.open_source.mem_nhds hu,?_⟩
  intro K hK hk g hg χ hχ hz s a ha
  obtain ⟨b,hb,est⟩ := annular_amplitude ha
  let A := fun R q => χ q * a (dilate R (g q))
  let C := fun j q => χ q * b j (g q)
  have ph (q) (hq : q ∈ u.target) :
      centeredPhase f c W (u.symm q) =
        BolkerParameterMorse.normalH (centeredPhase f c W) p q.2 q.2 / 2 := by
    unfold centeredPhase
    rw [(inv.2 q hq).1]
    exact quad q hq
  apply localized_morse_expansion T u reg inv _ _ bij.1 sym ph hK hk (a := A) (c := C)
  · intro R _ q hq
    simp [A,hz q hq]
  · intro j q hq
    exact (hχ q hq).mul ((hb j _ (hg q hq).2).comp q (hg q hq).1)
  · intro j q hq
    simp [C,hz q hq]
  · intro L
    apply shellBounds_iff.mpr
    intro k
    have cg : ContinuousOn g K := fun q hq => (hg q hq).1.continuousAt.continuousWithinAt
    have onImage := est (g '' K) (hK.image_of_continuousOn cg)
      (by rintro _ ⟨q,hq,rfl⟩; exact (hg q hq).2) L k
    have j := (Jet.fixed hK k hχ).mul (Jet.comp hK (fun q hq => (hg q hq).1) onImage)
    rw [zero_add] at j
    apply j.congr
    intro R _ q _
    exact Eventually.of_forall fun z => by
      simp only [A,C,Function.comp_apply,mul_sub,Finset.mul_sum,mul_smul_comm]

end Stationary

theorem shellExpansion.add {s : ℝ} {F G : ℝ → Sym n}
    (hf : shellExpansion s F) (hg : shellExpansion s G) :
    shellExpansion s (fun R p => F R p + G R p) := by
  let A := fun i : Fin 2 => if i = 0 then F else G
  have b := shellExpansion.sum Finset.univ A (by
    intro i _
    unfold A
    split <;> assumption)
  simpa [Fin.sum_univ_two,A] using b

theorem compact_localization {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {K : Set Z} (hK : IsCompact K)
    (Good : (Z → ℂ) → Prop) (zero : Good 0)
    (add : ∀ f g, Good f → Good g → Good (fun z => f z + g z))
    (loc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∀ f : Z → ℂ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ U → Good f) :
    ∃ f : Z → ℂ, ContDiff ℝ ∞ f ∧ Set.EqOn f (fun _ => 1) K ∧ Good f := by
  let P := fun S : Set Z => ∃ g : Z → ℂ, ContDiff ℝ ∞ g ∧ Set.EqOn g (fun _ => 1) S ∧
    ∀ f : Z → ℂ, ContDiff ℝ ∞ f → Good (fun z => g z * f z)
  suffices P K by
    obtain ⟨g,hg,he,h⟩ := this
    exact ⟨g,hg,he,by simpa using h (fun _ => 1) contDiff_const⟩
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0,contDiff_const,by simp,fun f _ => by simp only [zero_mul]; exact zero⟩
  · rintro S T h ⟨g,hg,he,b⟩
    exact ⟨g,hg,he.mono h,b⟩
  · rintro S T ⟨g,hg,eg,bg⟩ ⟨h,hh,eh,bh⟩
    refine ⟨fun z => g z + h z * (1 - g z),hg.add (hh.mul (contDiff_const.sub hg)),?_,?_⟩
    · intro z hz
      rcases hz with hz | hz
      · simp [eg hz]
      · simp [eh hz]
    · intro f hf
      have eq : (fun z => (g z + h z * (1 - g z)) * f z) =
          fun z => g z * f z + h z * ((1-g z) * f z) := by
        funext z
        ring
      rw [eq]
      exact add _ _ (bg f hf) (bh _ ((contDiff_const.sub hg).mul hf))
  · intro z hz
    obtain ⟨U,hu,b⟩ := loc z hz
    obtain ⟨X,hX,hzX,hU⟩ := exists_compact_between (isCompact_singleton (x := z))
      isOpen_interior (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hu))
    obtain ⟨Y,hY,hzY,hy⟩ := exists_compact_between isCompact_singleton isOpen_interior hzX
    obtain ⟨g,hg,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      isOpen_interior hY.isClosed hy
    refine ⟨Y,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hzY (Set.mem_singleton z))),
      fun w => (g w : ℂ),Complex.ofRealCLM.contDiff.comp hg,?_,?_⟩
    · intro w hw
      simp [(he w).mp hw]
    · intro f hf
      have incl : tsupport (fun w => (g w : ℂ) * f w) ⊆ X := by
        apply closure_minimal _ hX.isClosed
        intro w hw
        have h : w ∈ Function.support g := fun e => hw (by simp [e])
        rw [hs] at h
        exact interior_subset h
      exact b _ ((Complex.ofRealCLM.contDiff.comp hg).mul hf)
        (hX.of_isClosed_subset (isClosed_tsupport _) incl) (incl.trans (hU.trans interior_subset))


theorem expansion_of_local {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasureSpace W]
    {K : Set ((E n × E n) × W)} (hK : IsCompact K)
    {s : ℝ} (F : ℝ → (E n × E n) × W → ℂ)
    (support : ∀ R, 1 ≤ R → ∀ p ∈ Set.univ ×ˢ frequencyBand n,
      ∀ᶠ q in 𝓝 p, ∀ w, F R (q,w) ≠ 0 → (q,w) ∈ K)
    (loc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∀ f : (E n × E n) × W → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ R, 1 ≤ R → ∀ p, Integrable (fun w => f (p,w) * F R (p,w))) ∧
      shellExpansion s (fun R p => ∫ w, f (p,w) * F R (p,w))) :
    shellExpansion s (fun R p => ∫ w, F R (p,w)) := by
  let G := fun f : (E n × E n) × W → ℂ =>
    (∀ R, 1 ≤ R → ∀ p, Integrable (fun w => f (p,w) * F R (p,w))) ∧
    shellExpansion s (fun R p => ∫ w, f (p,w) * F R (p,w))
  have gz : G 0 := by
    refine ⟨by simp,?_⟩
    have h := shellExpansion.sum (s := s) (n := n) (∅ : Finset ℕ) (fun _ _ _ => 0) (by simp)
    simpa using h
  have ga (f g) (hf : G f) (hg : G g) : G (fun z => f z + g z) := by
    refine ⟨?_,(hf.2.add hg.2).congr ?_⟩
    · intro R hR p
      simpa only [add_mul,Pi.add_def] using (hf.1 R hR p).add (hg.1 R hR p)
    · intro R hR p
      simp only [add_mul,integral_add (hf.1 R hR p) (hg.1 R hR p)]
  obtain ⟨f,_,he,_,c,hc,b⟩ := compact_localization hK G gz ga loc
  refine ⟨c,hc,?_⟩
  intro L X hX
  apply shellBounds_iff.mpr
  intro k
  apply (shellBounds_iff.mp (b L X hX) k).congr
  intro R hR p hp
  filter_upwards [support R hR p ⟨trivial,hp.2⟩] with q hq
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  by_cases h : F R (q,w) = 0
  · simp [h]
  · simp [he (hq w h)]


abbrev ComparablePoint (n N : ℕ) := (E n × E n) × E n × E N

def comparablePhase (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E N → ℝ) (q : ComparablePoint n N) :=
  jointPhase D φ q.1.1 (InnerProductSpace.toDual ℝ (E n) q.1.2) q.2

def comparableIntegrand (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E N → ℝ) (a : E (n+n) × E N → ℂ) (ψ : E N → ℂ)
    (R : ℝ) (q : ComparablePoint n N) :=
  Complex.exp (Complex.I * R * comparablePhase D φ q) *
    (a (D.symm (q.1.1,q.2.1), R • q.2.2) * ψ q.2.2)

theorem comparable_compact (D : E (n+n) ≃L[ℝ] E n × E n)
    {Ω : Set (E (n+n) × E N)} (φ : E (n+n) × E N → ℝ)
    {a : E (n+n) × E N → ℂ} {ψ : E N → ℂ}
    (hΩ : PhaseCone Ω) (ha : angularLocalization Ω a)
    (hp : HasCompactSupport ψ) (hz : 0 ∉ tsupport ψ) :
    ∃ K : Set (ComparablePoint n N), IsCompact K ∧
      (∀ q ∈ K, embedY D q.1.1 q.2 ∈ Ω) ∧
      ∀ R, 1 ≤ R → ∀ p ∈ Set.univ ×ˢ frequencyBand n, ∀ᶠ q in 𝓝 p,
        ∀ w, comparableIntegrand D φ a ψ R (q,w) ≠ 0 → (q,w) ∈ K := by
  obtain ⟨S,hS,hs,b⟩ := ha
  let B := Metric.closedBall (0 : E n) 3
  let g := fun z : ((E (n+n) × E N) × E N) × E n =>
    (((D z.1.1.1).1,z.2), (D z.1.1.1).2, ‖z.1.2‖ • z.1.1.2)
  have cg : Continuous g := by unfold g; fun_prop
  refine ⟨g '' ((S ×ˢ tsupport ψ) ×ˢ B),
    ((hS.prod hp).prod (isCompact_closedBall _ _)).image cg,?_,?_⟩
  · rintro _ ⟨⟨⟨z,y⟩,η⟩,⟨⟨hsz,hy⟩,_⟩,rfl⟩
    have ne : y ≠ 0 := fun h => hz (h ▸ hy)
    simpa only [embedY,g,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply] using
      (hΩ.2 z (hs hsz)).2 ‖y‖ (norm_pos_iff.mpr ne)
  intro R hR p hband
  have lt : ‖p.2‖ < 3 := lt_of_le_of_lt hband.2.2 (by norm_num)
  filter_upwards [(continuous_snd.norm.continuousAt (x := p)).eventually (gt_mem_nhds lt)]
    with q hq
  rintro ⟨y,t⟩ ht
  have nz : a (D.symm (q.1,y), R • t) * ψ t ≠ 0 := right_ne_zero_of_mul ht
  have ht' := subset_tsupport ψ (right_ne_zero_of_mul nz)
  have ne : t ≠ 0 := fun h => hz (h ▸ ht')
  have rp : 0 < R := by linarith
  have v := b (D.symm (q.1,y),R • t) (subset_tsupport a (left_ne_zero_of_mul nz))
    (smul_ne_zero rp.ne' ne)
  have normeq : ‖R • t‖⁻¹ • R • t = ‖t‖⁻¹ • t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ rp.ne',mul_one]
  rw [normeq] at v
  have mq : q.2 ∈ B := Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact le_of_lt hq)
  refine ⟨((_,t),q.2),⟨⟨v,ht'⟩,mq⟩,?_⟩
  simp [g,smul_inv_smul₀ (norm_ne_zero_iff.mpr ne)]


section StationaryPiece
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {e d : ℕ}
abbrev BasePoint (n : ℕ) := E n × E n

def sliceMap (L : X →L[ℝ] E e) (c : LocalParam n e → X)
    (q : LocalParam n e × LinearMap.ker L.toLinearMap) : BasePoint n × X :=
  (q.1.1,c q.1 + q.2.val)

omit [FiniteDimensional ℝ X] in
theorem slice_localization (L : X →L[ℝ] E e) (c : LocalParam n e → X)
    (hc : ∀ q, L (c q) = q.2) (p : LocalParam n e)
    (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q)
    {U : Set (LocalParam n e × LinearMap.ker L.toLinearMap)} (hu : U ∈ 𝓝 (p,0)) :
    ∃ V ∈ 𝓝 (p.1,c p), ∀ S : Set (BasePoint n × X), IsCompact S → S ⊆ V →
      IsCompact (sliceMap L c ⁻¹' S) ∧ sliceMap L c ⁻¹' S ⊆ U := by
  let t : BasePoint n × X → LocalParam n e := fun z => (z.1,L z.2)
  let g := fun z : BasePoint n × X =>
    (t z, (⟨z.2 - c (t z),by
      change L (z.2 - c (t z)) = 0
      rw [map_sub,hc]
      exact sub_self _⟩ : LinearMap.ker L.toLinearMap))
  have left : Function.LeftInverse g (sliceMap L c) := by
    intro q
    have eq : t (sliceMap L c q) = q.1 := by
      simp only [t,sliceMap,map_add,hc,show L q.2.val = 0 from q.2.property,add_zero]
    exact Prod.ext eq (Subtype.ext (by
      change c q.1 + q.2.val - c (t (sliceMap L c q)) = q.2.val
      rw [eq,add_sub_cancel_left]))
  have right : Function.RightInverse g (sliceMap L c) := by
    intro z
    exact Prod.ext rfl (by change c (t z) + (z.2 - c (t z)) = z.2; abel)
  have ct : Continuous t := continuous_fst.prodMk (L.continuous.comp continuous_snd)
  have tp : t (p.1,c p) = p := by simp [t,hc]
  have cg : ∀ᶠ z in 𝓝 (p.1,c p), ContinuousAt g z := by
    have atp : Tendsto t (𝓝 (p.1,c p)) (𝓝 p) := by simpa only [tp] using (ct.continuousAt (x := (p.1,c p))).tendsto
    filter_upwards [atp.eventually hs] with z hz
    apply Tendsto.prodMk_nhds ct.continuousAt
    apply tendsto_subtype_rng.mpr
    exact continuousAt_snd.sub (hz.continuousAt.comp ct.continuousAt)
  have gp : g (p.1,c p) = (p,0) := by
    simpa [sliceMap] using left (p,0)
  have pre : g ⁻¹' U ∈ 𝓝 (p.1,c p) := cg.self_of_nhds (by rw [gp]; exact hu)
  refine ⟨_,inter_mem pre cg,?_⟩
  intro S hS hsub
  have eq : sliceMap L c ⁻¹' S = g '' S := by
    ext q
    exact ⟨fun h => ⟨_,h,left q⟩,by rintro ⟨z,h,rfl⟩; change sliceMap L c (g z) ∈ S; rw [right z]; exact h⟩
  rw [eq]
  refine ⟨hS.image_of_continuousOn (fun z hz => (hsub hz).2.continuousWithinAt),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hsub hz).1


variable [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem stationary_piece
    (L : X →L[ℝ] E e) (hL : Function.Surjective L)
    (T : E d ≃L[ℝ] LinearMap.ker L.toLinearMap)
    (c : LocalParam n e → X) (hc : ∀ q, L (c q) = q.2) (p : LocalParam n e)
    (f : BasePoint n × X → ℝ) (g : BasePoint n × X → E (n+n) × E N)
    (hf : ∀ᶠ z in 𝓝 (p.1,c p), ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧ (g z).2 ≠ 0)
    (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q ∧ f (q.1,c q) = 0 ∧
      fderiv ℝ (fun x => f (q.1,x)) (c q) = 0)
    (hi : Function.Injective (fderiv ℝ (fderiv ℝ
      (fun u : LinearMap.ker L.toLinearMap => f (p.1,c p + u.val))) 0))
    {s : ℝ} {a : E (n+n) × E N → ℂ} (ha : classicalPhaseAmplitude Set.univ s a) :
    ∃ V ∈ 𝓝 (p.1,c p), ∀ χ : BasePoint n × X → ℂ,
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ V →
      let F := fun (R : ℝ) (z : BasePoint n × X) =>
        Complex.exp (Complex.I * R * f z) * (χ z * a (dilate R (g z)))
      (∀ R : ℝ, 1 ≤ R → ∀ x, Integrable (fun w => F R (x,w))) ∧
      shellExpansion (s-d/2) (fun R x => ∫ w, F R (x,w)) := by
  let b := fun z : LocalParam n e × X => (z.1.1,z.2)
  have bs : ContDiff ℝ ∞ b := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have sm : ∀ᶠ z in 𝓝 (p,c p), ContDiffAt ℝ ∞ (f ∘ b) z := by
    filter_upwards [(bs.continuous.continuousAt (x := (p,c p))).eventually hf] with z hz
    exact hz.1.comp z bs.contDiffAt
  obtain ⟨U,hu,expan⟩ := stationary_neighborhood (N := N) (f ∘ b) c _ T p sm hs hi
  have cc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q := hs.mono fun _ h => h.1
  obtain ⟨V,hv,pre⟩ := slice_localization L c hc p cc
    (inter_mem hu (continuousAt_fst.eventually cc :
      ∀ᶠ q in 𝓝 (p,(0 : LinearMap.ker L.toLinearMap)), ContDiffAt ℝ ∞ c q.1))
  refine ⟨_,inter_mem hv hf,?_⟩
  intro χ hχ hcχ hsub F
  have cont (R : ℝ) : Continuous (F R) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · obtain ⟨h1,h2,_⟩ := (hsub hz).2
      have ca : Continuous a := (contDiffOn_univ.mp (by
        simpa using ha.1.1 : ContDiffOn ℝ ∞ a Set.univ)).continuous
      exact (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h1.continuousAt))).mul
        (hχ.continuous.continuousAt.mul (ca.continuousAt.comp
          ((dilate R).continuous.continuousAt.comp h2.continuousAt)))
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with q hq
      simp [F,image_eq_zero_of_notMem_tsupport hq]
  have supp (R : ℝ) (x : BasePoint n) : HasCompactSupport (fun w => F R (x,w)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (Prod.snd '' tsupport χ) from IsCompact.image hcχ continuous_snd)
    intro w hw
    refine ⟨(x,w),subset_tsupport χ ?_,rfl⟩
    exact fun h => hw (by simp [F,h])
  have cw (R : ℝ) (x : BasePoint n) : Continuous (fun w => F R (x,w)) :=
    (cont R).comp (continuous_const.prodMk continuous_id)
  refine ⟨fun R _ x => (cw R x).integrable_of_hasCompactSupport (supp R x),?_⟩
  let u := sliceMap L c
  obtain ⟨hk,sub⟩ := pre _ hcχ (fun _ h => (hsub h).1)
  have us (q) (hq : q ∈ u ⁻¹' tsupport χ) : ContDiffAt ℝ ∞ u q :=
    (contDiffAt_fst.comp q contDiffAt_fst).prodMk
      (((show ContDiffAt ℝ ∞ c q.1 from (sub hq).2).comp q contDiffAt_fst).add
        ((LinearMap.ker L.toLinearMap).subtypeL.contDiff.contDiffAt.comp q contDiffAt_snd))
  have h := expan _ hk (fun _ h => (sub h).1) (g ∘ u)
    (fun q h => ⟨(hsub h).2.2.1.comp q (us q h),(hsub h).2.2.2⟩)
    (χ ∘ u) (fun q h => hχ.contDiffAt.comp q (us q h))
    (fun q h => not_ne_iff.mp (fun ne => h (subset_tsupport χ ne))) s a ha
  obtain ⟨C,_,int⟩ := split_integral volume L hL T
  have sc := h.scale (C : ℂ) 0
  rw [zero_add] at sc
  apply sc.congr
  intro R _ x
  rw [int (fun t => c (x,t)) (fun t => hc (x,t)) _ (cw R x) (supp R x),
    Real.rpow_zero,one_smul,Complex.real_smul]
  rfl

end StationaryPiece

/- Local calculations adapted from the parent working notes. The diagonal
projection has a linear left inverse on the image of the phase lift. -/
namespace Comparable
variable (D : E (n+n) ≃L[ℝ] E n × E n)
  {Ω : Set (E (n+n) × E N)} {φ : E (n+n) × E N → ℝ}
  {Γ : Set (Cot (E (n+n)))}
section Stationary
open private euler liftDiff fiberDim tangent_retract mappedDim from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

variable {e : ℕ}

private def secondLeg (D : E (n+n) ≃L[ℝ] E n × E n) : E n →L[ℝ] E (n+n) :=
  D.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)

private def stationaryParam (D : E (n+n) ≃L[ℝ] E n × E n) : Cot (E (n+n)) →L[ℝ] Cot (E n) :=
  let u := ContinuousLinearMap.fst ℝ (E (n+n)) (E (n+n) →L[ℝ] ℝ)
  let v := ContinuousLinearMap.snd ℝ (E (n+n)) (E (n+n) →L[ℝ] ℝ)
  ((ContinuousLinearMap.fst ℝ _ _).comp (D.toContinuousLinearMap.comp u)).prod
    (-(((secondLeg D).precomp ℝ).comp v))

private def diagonalLift (D : E (n+n) ≃L[ℝ] E n × E n) : Cot (E n) →L[ℝ] Cot (E (n+n)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (D.symm (p.1,p.1),(p.2.coprod (-p.2)).comp D.toContinuousLinearMap)
    map_add' := by
      intro p q
      refine Prod.ext ?_ ?_
      · exact map_add D.symm (p.1,p.1) (q.1,q.1)
      · ext x
        simp
        ring
    map_smul' := by
      intro r p
      refine Prod.ext ?_ ?_
      · exact map_smul D.symm r (p.1,p.1)
      · ext x
        simp
        ring }

private theorem stationary_inverse {q : Cot (E (n+n))} (hq : q ∈ diagonal D) :
    diagonalLift D (stationaryParam D q) = q := by
  obtain ⟨x,ξ,rfl⟩ := hq
  have h : stationaryParam D (D.symm (x,x),(ξ.coprod (-ξ)).comp D.toContinuousLinearMap) =
      (x,ξ) := by
    refine Prod.ext ?_ ?_
    · change (D (D.symm (x,x))).1 = x
      simp
    · ext y
      change -(ξ.coprod (-ξ)) (D (D.symm (0,y))) = ξ y
      simp
  rw [h]
  rfl

/-- The equation for the second base variable and the original frequency
equations, differentiated with the first base variable fixed. -/
private def stationaryHessian (D : E (n+n) ≃L[ℝ] E n × E n)
    (φ : E (n+n) × E N → ℝ) (q : E (n+n) × E N) :=
  let v := (secondLeg D).toLinearMap.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)
  let L := (fderiv ℝ (phaseLift φ) q).toLinearMap
  let P := (stationaryParam D).toLinearMap.comp L
  (((LinearMap.snd ℝ (E n) (E n →L[ℝ] ℝ)).comp P).prod (phaseThetaDifferential φ q)).comp v

private theorem stationary_kernel (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {q} (hq : q ∈ criticalSet Ω φ) :
    (LinearMap.ker (stationaryHessian D φ q)).map
      ((secondLeg D).toLinearMap.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)) =
      fiberTangent φ q := by
  let L := fderiv ℝ (phaseLift φ) q
  let v := (secondLeg D).toLinearMap.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)
  have dl := (liftDiff h.1 hq.1).1
  have base (w : E (n+n) × E N) : (L w).1 = w.1 :=
    DFunLike.congr_fun (dl.hasFDerivAt.fst.unique hasFDerivAt_fst) w
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    change ((stationaryParam D (L (v u))).2,phaseThetaDifferential φ q (v u)) = 0 at hu
    have ht : phaseThetaDifferential φ q (v u) = 0 := congrArg Prod.snd hu
    refine ⟨ht,?_⟩
    have he : stationaryParam D (L (v u)) = 0 := by
      refine Prod.ext ?_ (congrArg Prod.fst hu)
      change (D (L (v u)).1).1 = 0
      rw [base]
      change (D (D.symm (0,u.1))).1 = 0
      simp
    have hr := tangent_retract (Z := Cot (E (n+n))) (Y := Cot (E n))
      (m := stationaryParam D) (g := diagonalLift D) (h.2.2.2.2 q hq).2.2.1
      (diagonalLift D).differentiableAt (.of_forall fun y hy => stationary_inverse D (hd hy))
      (L (v u)) ⟨⟨v u,ht⟩,rfl⟩
    rw [he,map_zero] at hr
    exact hr.symm
  · intro hw
    have hl : L w = 0 := hw.2
    have hb : w.1 = 0 := (base w).symm.trans (congrArg Prod.fst hl)
    have hv : v (0,w.2) = w := Prod.ext ((map_zero (secondLeg D)).trans hb.symm) rfl
    refine ⟨(0,w.2),?_,hv⟩
    change ((stationaryParam D (L (v (0,w.2)))).2,phaseThetaDifferential φ q (v (0,w.2))) = 0
    rw [hv,hl,map_zero,show phaseThetaDifferential φ q w = 0 from hw.1]
    rfl

private def pack (n N : ℕ) :
    ((E n × E N) →L[ℝ] ℝ) →L[ℝ] ((E n →L[ℝ] ℝ) × (Fin N → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => (-f.comp (ContinuousLinearMap.inl ℝ _ _),
      fun j => f (0,EuclideanSpace.single j 1))
    map_add' := by
      intro f g
      refine Prod.ext ?_ rfl
      ext y
      simp [add_comm]
    map_smul' := by
      intro r f
      refine Prod.ext ?_ rfl
      ext y
      simp }

private theorem pack_injective : Function.Injective (pack n N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h1 (y : E n) : f (y,0) = 0 := by
    have h : -f (y,0) = 0 := DFunLike.congr_fun (congrArg Prod.fst hf) y
    exact neg_eq_zero.mp h
  have h2 (i : Fin N) : f (0,EuclideanSpace.single i 1) = 0 :=
    congrFun (congrArg Prod.snd hf) i
  apply ContinuousLinearMap.ext
  rintro ⟨y,t⟩
  have hs : (y,t) = ((y,0) : E n × E N) +
      ∑ i, t i • ((0 : E n), EuclideanSpace.single i 1) := by
    ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Pi.single_apply]
  rw [hs,map_add,map_sum,h1]
  simp only [map_smul,h2,smul_zero,Finset.sum_const_zero,add_zero,zero_apply]

private def varyY (D : E (n+n) ≃L[ℝ] E n × E n) (N : ℕ) :=
  (secondLeg D).prodMap (ContinuousLinearMap.id ℝ (E N))

private theorem embedY_deriv (x : E n) (w : E n × E N) :
    HasFDerivAt (embedY D x) (varyY D N) w := by
  exact (D.symm.hasFDerivAt.comp w
    ((hasFDerivAt_const x w).prodMk hasFDerivAt_fst)).prodMk hasFDerivAt_snd

variable {x : E n} {ξ : E n →L[ℝ] ℝ} {w : E n × E N}

private theorem joint_deriv (h : IsPhase Ω φ) (hw : embedY D x w ∈ Ω) (ξ : E n →L[ℝ] ℝ) :
    pack n N (fderiv ℝ (jointPhase D φ x ξ) w) =
      ((stationaryParam D (phaseLift φ (embedY D x w))).2 - ξ,
        fun j => phasePartial φ j (embedY D x w)) := by
  let q := embedY D x w
  have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have dz := (hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hz : (phaseLift φ q).2 = (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ _ _) :=
    (df.comp q.1 dz).fderiv
  have ht := (df.comp w (embedY_deriv D x w)).add
    (ξ.hasFDerivAt.comp w ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub_const x))
  unfold jointPhase
  erw [ht.fderiv]
  refine Prod.ext ?_ ?_
  · ext y
    change -(fderiv ℝ φ q (secondLeg D y,0) + ξ y) =
      -(phaseLift φ q).2 (secondLeg D y) - ξ y
    rw [hz]
    simp [sub_eq_add_neg,add_comm]
  · funext j
    change fderiv ℝ φ q (secondLeg D 0,EuclideanSpace.single j 1) + ξ 0 =
      fderiv ℝ φ q (0,EuclideanSpace.single j 1)
    simp


private theorem joint_critical (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (hw : embedY D x w ∈ Ω) (hstat : fderiv ℝ (jointPhase D φ x ξ) w = 0) :
    embedY D x w ∈ criticalSet Ω φ ∧ w.1 = x ∧
    phaseLift φ (embedY D x w) = diagonalLift D (x,ξ) ∧
    ξ ≠ 0 ∧ jointPhase D φ x ξ w = 0 := by
  let q := embedY D x w
  have hp := joint_deriv D h.1 hw ξ
  rw [hstat,map_zero] at hp
  have hc : q ∈ criticalSet Ω φ := ⟨hw,fun j => (congrFun (congrArg Prod.snd hp) j).symm⟩
  have hq : phaseLift φ q ∈ Γ := h.2.2.1 ▸ Set.mem_image_of_mem _ hc
  have he := stationary_inverse D (hd hq)
  have ht : stationaryParam D (phaseLift φ q) = (x,ξ) := by
    refine Prod.ext ?_ (sub_eq_zero.mp (congrArg Prod.fst hp.symm))
    change (D (D.symm (x,w.1))).1 = x
    simp
  rw [ht] at he
  have hy : w.1 = x := congrArg Prod.snd (D.symm.injective
    (show D.symm (x,w.1) = D.symm (x,x) from congrArg Prod.fst he.symm))
  refine ⟨hc,hy,he.symm,?_,?_⟩
  · intro hξ
    apply (h.2.2.2.1 _ hq).1
    rw [← he,hξ]
    ext z
    change ((0 : E n →L[ℝ] ℝ).coprod (-0)) (D z) = 0
    simp
  · change φ q + ξ (w.1-x) = 0
    rw [euler h.1 hc,hy,sub_self,map_zero,add_zero]

private theorem joint_hessian (h : IsPhase Ω φ) (hw : embedY D x w ∈ Ω) (ξ : E n →L[ℝ] ℝ) :
    (pack n N).toLinearMap.comp
      (fderiv ℝ (fderiv ℝ (jointPhase D φ x ξ)) w).toLinearMap =
      stationaryHessian D φ (embedY D x w) := by
  let Q := embedY (N := N) D x
  let f := jointPhase D φ x ξ
  have dQ := embedY_deriv D x w
  obtain ⟨dl,dt⟩ := liftDiff h hw
  have dg := ((stationaryParam D).hasFDerivAt.comp w
    (dl.hasFDerivAt.comp w dQ)).snd.sub_const ξ
  have dh := dg.prodMk (dt.hasFDerivAt.comp w dQ)
  have dc : ContDiffAt ℝ ∞ f w := by
    have d : ContDiffAt ℝ ∞ Q w := by unfold Q embedY; fun_prop
    have dφ : ContDiffAt ℝ ∞ φ (Q w) := h.2.1.contDiffAt (h.1.1.mem_nhds hw)
    exact (dφ.comp w d).add (ξ.contDiff.contDiffAt.comp w (contDiffAt_fst.sub contDiffAt_const))
  have df := (dc.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have eq := (pack n N).hasFDerivAt.comp w df.hasFDerivAt
  have hm : pack n N ∘ fderiv ℝ f =ᶠ[𝓝 w] fun t =>
      ((stationaryParam D (phaseLift φ (Q t))).2 - ξ,fun j => phasePartial φ j (Q t)) := by
    filter_upwards [dQ.continuousAt.eventually (h.1.1.eventually_mem hw)] with t ht
    exact joint_deriv D h ht ξ
  exact congrArg ContinuousLinearMap.toLinearMap (eq.unique (dh.congr_of_eventuallyEq hm))

end Stationary

section FiberCharts

open private post chart liftDiff fiberDim mappedDim tangent_retract from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

/-- Local coordinates on an embedded patch from a submersive map of
equal dimension. Apply the linear projection theorem to its graph. -/
private theorem nonlinear_chart {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {S O : Set X} {q : X} {d : ℕ} {T : Submodule ℝ X} (he : EmbeddedPatchAt S q d T)
    {F : X → Y} (ho : IsOpen O) (hq : q ∈ O) (hf : ContDiffOn ℝ ∞ F O)
    (hd : finrank ℝ Y = d) (hi : ∀ v ∈ T, fderiv ℝ F q v = 0 → v = 0) :
    ∃ g : Y → X, (∀ᶠ y in 𝓝 (F q), ContDiffAt ℝ ∞ g y ∧ g y ∈ S ∧ F (g y) = y) ∧
      ∀ᶠ u in 𝓝 q, u ∈ S → g (F u) = u := by
  let graph := {u : X × Y | u.1 ∈ S ∧ F u.1 = u.2}
  let A := (LinearMap.id : X →ₗ[ℝ] X).prod (fderiv ℝ F q).toLinearMap
  have hg : EmbeddedPatchAt graph (q,F q) d (T.map A) := by
    obtain ⟨U,V,f,c,hU,hV,hVq,hS,hs,hc,him,hl,ht⟩ := he
    let W := U ∩ f ⁻¹' O
    have hw : IsOpen W := isOpen_iff_mem_nhds.mpr fun t ht => inter_mem (hU.mem_nhds ht.1)
      ((hs.contDiffAt (hU.mem_nhds ht.1)).continuousAt (ho.mem_nhds ht.2))
    refine ⟨W,(V ∩ O) ×ˢ Set.univ,fun t => (f t,F (f t)),c ∘ Prod.fst,
      hw,(hV.inter ho).prod isOpen_univ,⟨⟨hVq,hq⟩,trivial⟩,⟨hS,rfl⟩,
      (hs.mono Set.inter_subset_left).prodMk
        (hf.comp (hs.mono Set.inter_subset_left) fun z hz => hz.2),
      hc.comp contDiffOn_fst (fun z hz => hz.1.1),?_,fun z hz => hl hz.1,?_⟩
    · ext ⟨x,y⟩
      constructor
      · rintro ⟨t,ht,he⟩
        rw [← he]
        have hm : f t ∈ V ∩ S := him ▸ Set.mem_image_of_mem _ ht.1
        exact ⟨⟨⟨hm.1,ht.2⟩,trivial⟩,hm.2,rfl⟩
      · rintro ⟨⟨⟨hx,hx'⟩,_⟩,hy,eq⟩
        obtain ⟨t,ht,rfl⟩ := (show x ∈ f '' U by rw [him]; exact ⟨hx,hy⟩)
        exact ⟨t,⟨ht,hx'⟩,Prod.ext rfl eq⟩
    · obtain ⟨t,ht',rfl⟩ := (show q ∈ f '' U by rw [him]; exact ⟨hVq,hS⟩)
      have df := ((hs.contDiffAt (hU.mem_nhds ht')).differentiableAt (by simp)).hasFDerivAt
      have dg := ((hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      have dp := df.prodMk (dg.comp t df)
      simp only [Function.comp_apply,hl ht'] at ht ⊢
      erw [dp.fderiv,← ht,← LinearMap.range_comp]
      rfl
  obtain ⟨g,hg₁,hg₂⟩ := chart (Z := X × Y) (Y := Y) hg
    (ContinuousLinearMap.snd ℝ X Y) hd (by
      rintro _ ⟨v,hv,rfl⟩ hz
      exact Prod.ext (hi v hv hz) hz)
  refine ⟨Prod.fst ∘ g,?_,?_⟩
  · exact hg₁.mono fun y hy => ⟨hy.1.fst,hy.2.1.1,hy.2.1.2.trans hy.2.2⟩
  · have hcont := (hf.contDiffAt (ho.mem_nhds hq)).continuousAt
    filter_upwards [(continuousAt_id.prodMk hcont).eventually hg₂] with x hx
    intro h
    exact congrArg Prod.fst (hx ⟨h,rfl⟩)


private theorem smooth_lift (h : IsPhase Ω φ) : ContDiffOn ℝ ∞ (phaseLift φ) Ω := by
  let i := ContinuousLinearMap.inl ℝ (E (n+n)) (E N)
  have hf := h.2.1.fderiv_of_isOpen (m := ∞) h.1.1 (by simp)
  apply (contDiffOn_fst.prodMk (hf.clm_comp (contDiffOn_const (c := i)))).congr
  intro p hp
  have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dz := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
  exact Prod.ext rfl (df.comp p.1 dz).fderiv

/-- Along the critical manifold one can use object position, object
covector, and e linear fiber coordinates as a smooth local chart. -/
private theorem fiber_coordinates {e : ℕ} (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {q} (hq : q ∈ criticalSet Ω φ) :
    ∃ (R : E (n+n) × E N →L[ℝ] E e) (g : Cot (E n) × E e → E (n+n) × E N),
      let F := fun z => (stationaryParam D (phaseLift φ z), R z)
      (∀ v ∈ fiberTangent φ q, R v = 0 → v = 0) ∧
      (∀ᶠ y in 𝓝 (F q), ContDiffAt ℝ ∞ g y ∧ g y ∈ criticalSet Ω φ ∧ F (g y) = y) ∧
      ∀ᶠ u in 𝓝 q, u ∈ criticalSet Ω φ → g (F u) = u := by
  let T := fiberTangent φ q
  obtain ⟨r,hr⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  have he : finrank ℝ T = finrank ℝ (E e) := by
    rw [show finrank ℝ T = e from fiberDim h hq]
    simp [E]
  let b := LinearEquiv.ofFinrankEq T (E e) he
  let R := (b.toLinearMap.comp r).toContinuousLinearMap
  let F := fun z => (stationaryParam D (phaseLift φ z),R z)
  have hinj : ∀ v ∈ T, R v = 0 → v = 0 := by
    intro v hv hR
    let u : T := ⟨v,hv⟩
    have hu : b u = 0 := by
      change b (r (T.subtype u)) = 0 at hR
      rw [show r (T.subtype u) = u from DFunLike.congr_fun hr u] at hR
      exact hR
    exact congrArg Subtype.val (b.map_eq_zero_iff.mp hu)

  refine ⟨R,?_⟩
  suffices ∃ g : Cot (E n) × E e → E (n+n) × E N,
      (∀ᶠ y in 𝓝 (F q), ContDiffAt ℝ ∞ g y ∧ g y ∈ criticalSet Ω φ ∧ F (g y) = y) ∧
      ∀ᶠ u in 𝓝 q, u ∈ criticalSet Ω φ → g (F u) = u by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,hinj,hg⟩
  have hf : ContDiffOn ℝ ∞ F Ω :=
    ((stationaryParam D).contDiff.comp_contDiffOn (smooth_lift h.1)).prodMk R.contDiff.contDiffOn
  have hdim : finrank ℝ (Cot (E n) × E e) = finrank ℝ (E (n+n)) + e := by
    have hd' : (E n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [finrank_prod,finrank_prod,← hd'.finrank_eq,finrank_linearMap ℝ ℝ]
    simp [E]
  apply nonlinear_chart (h.2.2.2.2 q hq).2.1 h.1.1.1 hq.1 hf hdim
  intro v hv hz
  have df := ((stationaryParam D).hasFDerivAt.comp q
    (liftDiff h.1 hq.1).1.hasFDerivAt).prodMk R.hasFDerivAt
  erw [df.fderiv] at hz
  have hp : stationaryParam D (fderiv ℝ (phaseLift φ) q v) = 0 := congrArg Prod.fst hz
  have hR : R v = 0 := congrArg Prod.snd hz
  have ht := tangent_retract (Z := Cot (E (n+n))) (Y := Cot (E n))
    (m := stationaryParam D) (g := diagonalLift D) (h.2.2.2.2 q hq).2.2.1
    (diagonalLift D).differentiableAt (.of_forall fun y hy => stationary_inverse D (hd hy))
    (fderiv ℝ (phaseLift φ) q v) ⟨⟨v,hv⟩,rfl⟩
  rw [hp,map_zero] at ht
  exact hinj v ⟨hv,ht.symm⟩ hR

private theorem criticalCoordinates {e : ℕ} (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    {x : E n} {ξ : E n →L[ℝ] ℝ} {w : E n × E N}
    (hw : embedY D x w ∈ Ω) (hstat : fderiv ℝ (jointPhase D φ x ξ) w = 0) :
    ∃ (L : E n × E N →L[ℝ] E e) (c : Cot (E n) × E e → E n × E N),
      let H := (fderiv ℝ (fderiv ℝ (jointPhase D φ x ξ)) w).toLinearMap
      IsCompl (LinearMap.ker H) (LinearMap.ker L.toLinearMap) ∧
      finrank ℝ (LinearMap.ker L.toLinearMap) = N+n-e ∧
      c ((x,ξ),L w) = w ∧
      ∀ᶠ p in 𝓝 ((x,ξ),L w), ContDiffAt ℝ ∞ c p ∧ L (c p) = p.2 ∧
        embedY D p.1.1 (c p) ∈ Ω ∧ jointPhase D φ p.1.1 p.1.2 (c p) = 0 ∧
        fderiv ℝ (jointPhase D φ p.1.1 p.1.2) (c p) = 0 := by
  let q := embedY D x w
  let H := (fderiv ℝ (fderiv ℝ (jointPhase D φ x ξ)) w).toLinearMap
  have hc := (joint_critical D hd h hw hstat).1
  obtain ⟨R,g,hinj,hg,hi⟩ := fiber_coordinates D hd h hc
  let L := R.comp (varyY D N)
  let P := fun p : Cot (E n) × E e => (p.1,p.2 + R (embedY D p.1.1 (0,0)))
  let c := fun p => ((D (g (P p)).1).2,(g (P p)).2)
  have hk : finrank ℝ (LinearMap.ker H) = e := by
    have ke : LinearMap.ker H = LinearMap.ker (stationaryHessian D φ q) := by
      unfold q
      rw [← joint_hessian D h.1 hw ξ]
      ext u
      change H u = 0 ↔ pack n N (H u) = 0
      rw [← map_zero (pack n N),pack_injective.eq_iff]
    have inj : Function.Injective ((secondLeg D).toLinearMap.prodMap
        (LinearMap.id : E N →ₗ[ℝ] E N)) := by
      intro x y he
      have hh : D.symm (0,x.1) = D.symm (0,y.1) := congrArg Prod.fst he
      exact Prod.ext (congrArg Prod.snd (D.symm.injective hh))
        (congrArg (fun t : E (n+n) × E N => t.2) he)
    rw [ke,← mappedDim _ _ inj,stationary_kernel D hd h hc,fiberDim h hc]
  have hcpl : IsCompl (LinearMap.ker H) (LinearMap.ker L.toLinearMap) := by
    apply (Submodule.isCompl_iff_disjoint _ _ ?_).mpr
    · apply Submodule.disjoint_def.mpr
      intro u hu hv
      have hr : u ∈ LinearMap.ker (stationaryHessian D φ q) := by
        unfold q
        rw [← joint_hessian D h.1 hw ξ]
        change pack n N (H u) = 0
        rw [show H u = 0 from hu,map_zero]
      have hm : varyY D N u ∈ fiberTangent φ q := by
        rw [← stationary_kernel D hd h hc]
        exact ⟨u,hr,rfl⟩
      have hz := hinj _ hm hv
      have ht : D.symm (0,u.1) = 0 := congrArg Prod.fst hz
      rw [← map_zero D.symm] at ht
      exact Prod.ext (congrArg Prod.snd (D.symm.injective ht))
        (congrArg (fun t : E (n+n) × E N => t.2) hz)
    · have hr := L.toLinearMap.finrank_range_add_finrank_ker
      have hb := Submodule.finrank_le (LinearMap.range L.toLinearMap)
      rw [show finrank ℝ (E e) = e by simp [E]] at hb
      omega
  have hrank := Submodule.finrank_add_eq_of_isCompl hcpl
  rw [hk,finrank_prod,show finrank ℝ (E n) = n by simp [E],
    show finrank ℝ (E N) = N by simp [E]] at hrank
  let F := fun z => (stationaryParam D (phaseLift φ z),R z)
  have hP (x : E n) (ξ : E n →L[ℝ] ℝ) (u : E n × E N) :
      P ((x,ξ),L u) = ((x,ξ), R (embedY D x u)) := by
    refine Prod.ext rfl ?_
    change R (varyY D N u) + R (embedY D x (0,0)) = _
    rw [← map_add]
    congr 1
    change (D.symm (0,u.1),u.2) + (D.symm (x,0),0) = (D.symm (x,u.1),u.2)
    rw [Prod.mk_add_mk,← map_add]
    simp
  have hparam : stationaryParam D (phaseLift φ q) = (x,ξ) := by
    have ht := joint_deriv D h.1 hw ξ
    rw [hstat,map_zero] at ht
    refine Prod.ext ?_ (sub_eq_zero.mp (congrArg Prod.fst ht.symm))
    change (D (D.symm (x,w.1))).1 = x
    simp
  have h0 : P ((x,ξ),L w) = F q := by rw [hP]; unfold F; rw [hparam]
  refine ⟨L,c,hcpl,by omega,?_,?_⟩
  · have ht : g (F q) = q := hi.self_of_nhds hc
    unfold c
    rw [h0,ht]
    simp [q,embedY]
  · have hpc : ContDiff ℝ ∞ P := by unfold P embedY; fun_prop
    have hpt : Tendsto P (𝓝 ((x,ξ),L w)) (𝓝 (F q)) := h0 ▸ hpc.continuous.continuousAt
    filter_upwards [hpt.eventually hg] with p hp
    obtain ⟨hs,ht,he⟩ := hp
    have hpar : stationaryParam D (phaseLift φ (g (P p))) = p.1 := congrArg Prod.fst he
    have hR : R (g (P p)) = p.2 + R (embedY D p.1.1 (0,0)) := congrArg Prod.snd he
    have hx : (D (g (P p)).1).1 = p.1.1 := congrArg Prod.fst hpar
    have hem : embedY D p.1.1 (c p) = g (P p) := by
      refine Prod.ext ?_ rfl
      change D.symm (p.1.1,(D (g (P p)).1).2) = _
      rw [← hx,Prod.mk.eta,D.symm_apply_apply]
    have hL : L (c p) = p.2 := by
      apply add_right_cancel (b := R (embedY D p.1.1 (0,0)))
      have heq := congrArg Prod.snd (hP p.1.1 p.1.2 (c p))
      rw [hem] at heq
      exact heq.trans hR
    have hm : embedY D p.1.1 (c p) ∈ Ω := hem.symm ▸ ht.1
    have hd' : fderiv ℝ (jointPhase D φ p.1.1 p.1.2) (c p) = 0 := by
      apply pack_injective
      rw [joint_deriv D h.1 hm,hem,hpar,map_zero,sub_self]
      exact Prod.ext rfl (funext ht.2)
    have hu := hs.comp p hpc.contDiffAt
    exact ⟨(D.contDiff.contDiffAt.comp p hu.fst).snd.prodMk hu.snd,hL,hm,
      (joint_critical D hd h hm hd').2.2.2.2,hd'⟩


/-- Restricting the phase to an affine complement of its Hessian
kernel gives an ordinary nondegenerate stationary point. -/
private theorem restrictHessian {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {w : X} (hf : ContDiffAt ℝ ∞ f w) (hd : fderiv ℝ f w = 0)
    {W : Submodule ℝ X}
    (hc : IsCompl (LinearMap.ker (fderiv ℝ (fderiv ℝ f) w).toLinearMap) W) :
    let g := fun u : W => f (w + u.val)
    fderiv ℝ g 0 = 0 ∧ Function.Injective (fderiv ℝ (fderiv ℝ g) 0) := by
  let a := fun u : W => w + u.val
  have h0 : a 0 = w := by simp [a]
  have da (u : W) : HasFDerivAt a W.subtypeL u :=
    W.subtypeL.hasFDerivAt.const_add w
  have eq : fderiv ℝ (f ∘ a) =ᶠ[𝓝 (0 : W)] fun u => (fderiv ℝ f (a u)).comp W.subtypeL := by
    have ht : Tendsto a (𝓝 0) (𝓝 w) := h0 ▸ (da 0).continuousAt
    filter_upwards [ht.eventually ((hf.of_le (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) by simp)).eventually
      (by simp))] with u hu
    exact ((hu.differentiableAt one_ne_zero).hasFDerivAt.comp u (da u)).fderiv
  change fderiv ℝ (f ∘ a) 0 = 0 ∧ _
  refine ⟨by rw [eq.self_of_nhds]; simp [h0,hd],?_⟩
  have df := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  let P : (X →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ) := W.subtypeL.precomp ℝ
  have db := post (X := W) (Y := X →L[ℝ] ℝ) (Z := W →L[ℝ] ℝ)
    ((show HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) (a 0) by rw [h0]; exact df).comp 0 (da 0)) P
  change Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ a)) 0)
  rw [eq.fderiv_eq]
  erw [db.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hz (v : W) : fderiv ℝ (fderiv ℝ f) w u v = 0 := DFunLike.congr_fun hu v
  apply Subtype.ext
  apply (Submodule.disjoint_def.mp hc.1) _ _ u.property
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ LinearMap.ker (fderiv ℝ (fderiv ℝ f) w).toLinearMap ⊔ W by rw [hc.sup_eq_top]; trivial)
  change fderiv ℝ (fderiv ℝ f) w u (p+q) = 0
  rw [map_add,hz ⟨q,hq⟩,add_zero,hf.isSymmSndFDerivAt (by simp) u p,
    show fderiv ℝ (fderiv ℝ f) w p = 0 from hp]
  rfl
end FiberCharts

open Nonstationary
open Matching MeasureTheory Measure Module Topology Filter
open scoped ContDiff
section ByParts
variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {K : Set (P × W)} {B : Set P} {φ : P × W → ℝ}
  {s : ℝ} {A : ℝ → P × W → ℂ}
omit [FiniteDimensional ℝ W] in
private lemma osc_smooth {q} (hf : ContDiffAt ℝ ∞ φ q) (r : ℝ) :
    ContDiffAt ℝ ∞ (osc φ r) q :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q hf)).cexp

omit [FiniteDimensional ℝ W] in
private lemma osc_dir {q} (hf : ContDiffAt ℝ ∞ φ q) (r : ℝ) (x : P × W) :
    dir x (osc φ r) q = osc φ r q * (Complex.I * r * fderiv ℝ φ q x) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).const_mul (Complex.I * r)).cexp
  exact DFunLike.congr_fun h.fderiv x

variable [MeasureSpace W] [BorelSpace W] [IsAddHaarMeasure (volume : Measure W)]

private lemma zero_deriv {g : W → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (u : W) :
    Integrable (fun w => fderiv ℝ g w u) ∧ (∫ w, fderiv ℝ g w u) = 0 := by
  have hd : Integrable (fun w => fderiv ℝ g w u) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ u)
  refine ⟨hd,?_⟩
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1:ℂ)) (g := g) (v := u) (μ := volume)
    (by simp) (by simpa using! hd) (by simpa using! hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hg.differentiable (by simp) z)
  simpa using he

variable [FiniteDimensional ℝ P]
omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
private lemma param_integral {g : P × W → ℂ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Differentiable ℝ (fun p : P => ∫ w, g (p,w)) ∧
    ∀ u : P, dir u (fun p : P => ∫ w, g (p,w)) =
      fun p => ∫ w, dir (u,0) g (p,w) := by
  let D := fun q => (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ P W)
  have dc : Continuous D := (hs.continuous_fderiv (by simp)).clm_comp continuous_const
  let S := Prod.snd '' tsupport g
  have k : IsCompact S := hc.image continuous_snd
  have dz (p : P) (w : W) (h : w ∉ S) : D (p,w) = 0 := by
    simp [D,fderiv_of_notMem_tsupport ℝ (show (p,w) ∉ tsupport g from fun t => h ⟨_,t,rfl⟩)]
  have di (p : P) : Integrable (fun w => D (p,w)) := by
    apply (dc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact k
    exact fun w h => by_contra fun t => h (dz p w t)
  have gi (p : P) : Integrable (fun w => g (p,w)) := by
    apply (hs.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact k
    exact fun w h => ⟨_,subset_tsupport g (show g (p,w) ≠ 0 from h),rfl⟩
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn dc.continuousOn
  have diff (p : P) : HasFDerivAt (fun y : P => ∫ w, g (y,w)) (∫ w, D (p,w)) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y w => g (y,w)) (F' := fun y w => D (y,w))
      (bound := S.indicator (fun _ => |C|)) (s := Set.univ) Filter.univ_mem
      (.of_forall fun y => (gi y).aestronglyMeasurable) (gi p) (di p).aestronglyMeasurable
      (.of_forall fun w y _ => ?_)
      ((integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_ne_top))
      (.of_forall fun w y _ => ((hs.differentiable (by simp)) (y,w)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const w y)))
    by_cases h : (y,w) ∈ tsupport g
    · rw [Set.indicator_of_mem (show w ∈ S from ⟨_,h,rfl⟩)]
      exact (hC _ h).trans (le_abs_self _)
    · simp only [D,fderiv_of_notMem_tsupport ℝ h,ContinuousLinearMap.zero_comp,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  refine ⟨fun p => (diff p).differentiableAt,?_⟩
  intro u
  funext p
  rw [dir,(diff p).fderiv,ContinuousLinearMap.integral_apply (di p)]
  rfl

private lemma param_smooth {g : P × W → ℂ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun p : P => ∫ w, g (p,w)) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing g with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (param_integral hs hc).1.continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨(param_integral hs hc).1,by simp,fun u => ?_⟩
    change ContDiff ℝ (k : ℕ∞ω) (dir u _)
    rw [(param_integral hs hc).2 u]
    exact ih ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      (hc.fderiv_apply ℝ (u,0))


private def confined (K : Set (P × W)) (A : ℝ → P × W → ℂ) :=
  ∀ r, 1 ≤ r → ∀ z, z ∉ K → A r =ᶠ[𝓝 z] 0

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] [MeasureSpace W] [BorelSpace W] [IsAddHaarMeasure (volume : Measure W)] in
private lemma waveSupport (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (hl : confined K A) (ha : Jet K s A 0) {r : ℝ} (hr : 1 ≤ r) :
    ContDiff ℝ ∞ (fun q => osc φ r q * A r q) ∧
    HasCompactSupport (fun q => osc φ r q * A r q) := by
  have hz (q) (hq : q ∉ K) : (fun z => osc φ r z * A r z) =ᶠ[𝓝 q] 0 := by
    filter_upwards [hl r hr q hq] with z he
    simp [show A r z = 0 from he]
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ K
    · exact (osc_smooth (hf q hq) r).mul (ha.smooth hr hq)
    exact contDiffAt_const.congr_of_eventuallyEq (hz q hq)
  · apply HasCompactSupport.of_support_subset_isCompact hk
    exact fun q hq => by_contra fun hn => hq (hz q hn).eq_of_nhds

omit [NormedSpace ℝ P] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
private lemma sliceInt {g : P × W → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    (p : P) : Integrable (fun w => g (p,w)) := by
  apply (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  exact fun w h => ⟨_,subset_tsupport g (show g (p,w) ≠ 0 from h),rfl⟩

private lemma gain (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (v : W) (hn : ∀ q ∈ K, fderiv ℝ φ q (0,v) ≠ 0)
    (hl : confined K A) (ha : shellBounds K s A) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ p, ‖integralPhase φ A r p‖ ≤ C * r ^ (s-m) := by
  induction m generalizing A with
  | zero =>
    rw [Nat.cast_zero,sub_zero]
    obtain ⟨C,hC,b⟩ := (ha []).2
    let S := Prod.snd '' K
    refine ⟨C * volume.real S,by positivity,?_⟩
    intro r hr p
    have hz (w : W) (hw : (p,w) ∉ K) : A r (p,w) = 0 := (hl r hr _ hw).eq_of_nhds
    unfold integralPhase
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (by
      intro w hw
      rw [hz w (fun h => hw ⟨(p,w),h,rfl⟩),mul_zero]),mul_right_comm C]
    apply norm_setIntegral_le_of_norm_le_const (hk.image continuous_snd).measure_lt_top
    intro w _
    rw [norm_mul,show ‖osc φ r (p,w)‖ = 1 by
      unfold osc
      rw [mul_assoc,mul_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I],one_mul]
    by_cases h : (p,w) ∈ K
    · exact b r hr _ h
    rw [hz w h,norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
  | succ m ih =>
    let b := fun q => (↑(fderiv ℝ φ q (0,v)) : ℂ)⁻¹
    have bs (q) (hq : q ∈ K) : ContDiffAt ℝ ∞ b q :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp q
        (((hf q hq).fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiffAt_const (c := ((0 : P),v))))).inv (Complex.ofReal_ne_zero.mpr (hn q hq))
    let G := fun r q => A r q * b q
    have gl : confined K G := by
      intro r hr q hq
      filter_upwards [hl r hr q hq] with z hz
      simp [G,show A r z = 0 from hz]
    have gs : shellBounds K s G := by
      apply shellBounds_iff.mpr
      intro k
      simpa only [add_zero] using (shellBounds_iff.mp ha k).mul (Jet.fixed hk k bs)
    let B := fun r => dir (0,v) (G r)
    have bl : confined K B := by
      intro r hr q hq
      filter_upwards [(gl r hr q hq).fderiv (𝕜 := ℝ)] with z hz
      simp [B,dir,hz]
    obtain ⟨C,hC,est⟩ := ih bl (gs.direction (0,v))
    refine ⟨C,hC,?_⟩
    intro r hr p
    let F := fun q => osc φ r q * G r q
    let H := fun w => osc φ r (p,w) * A r (p,w)
    have ⟨fs,fc⟩ := waveSupport hk hf gl (shellBounds_iff.mp gs 0) hr
    have ⟨as',ac⟩ := waveSupport hk hf hl (shellBounds_iff.mp ha 0) hr
    have hi : Integrable H := sliceInt as'.continuous ac p
    have ff : HasCompactSupport (fun w => F (p,w)) := by
      apply HasCompactSupport.of_support_subset_isCompact (fc.image continuous_snd)
      exact fun w hw => ⟨_,subset_tsupport F (show F (p,w) ≠ 0 from hw),rfl⟩
    let J := fun w => fderiv ℝ (fun y => F (p,y)) w v
    have ji : Integrable J ∧ (∫ w, J w) = 0 :=
      zero_deriv (fs.comp (contDiff_const.prodMk contDiff_id)) ff v
    have eq : (fun w => osc φ r (p,w) * B r (p,w)) =
        fun w => J w - Complex.I * r * H w := by
      funext w
      have dj : J w = dir (0,v) F (p,w) :=
        DFunLike.congr_fun (((fs.differentiable (by simp)) (p,w)).hasFDerivAt.comp w
          ((hasFDerivAt_const (𝕜 := ℝ) p w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))).fderiv v
      rw [dj]
      by_cases hw : (p,w) ∈ K
      · have df := (((osc_smooth (hf _ hw) r).differentiableAt (by simp)).hasFDerivAt.mul
          (((shellBounds_iff.mp gs 0).smooth hr hw).differentiableAt (by simp)).hasFDerivAt).fderiv
        have he := osc_dir (hf _ hw) r (0,v)
        have hb : (↑(fderiv ℝ φ (p,w) (0,v)) : ℂ) * b (p,w) = 1 :=
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hn _ hw))
        unfold F B dir
        erw [df]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
        unfold dir at he
        rw [he]
        unfold H G
        linear_combination -osc φ r (p,w) * Complex.I * r * A r (p,w) * hb
      · have fl : F =ᶠ[𝓝 (p,w)] 0 := by
          filter_upwards [gl r hr _ hw] with z hz
          simp [F,show G r z = 0 from hz]
        simp [H,show B r (p,w) = 0 from (bl r hr _ hw).eq_of_nhds,
          show A r (p,w) = 0 from (hl r hr _ hw).eq_of_nhds,dir,fl.fderiv_eq (𝕜 := ℝ)]
    have ieq : integralPhase φ B r p = -(Complex.I * r) * integralPhase φ A r p := by
      unfold integralPhase
      rw [eq,integral_sub ji.1 (hi.const_mul _),integral_const_mul,ji.2]
      simp [H]
    have rp : 0 < r := by linarith
    specialize est r hr p
    rw [ieq,norm_mul,norm_neg,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_of_nonneg rp.le,one_mul] at est
    rw [Nat.cast_succ,← sub_sub,Real.rpow_sub rp,Real.rpow_one,← mul_div_assoc]
    exact (le_div_iff₀ rp).mpr (by rwa [mul_comm])

private def differentiated (φ : P × W → ℝ) (A : ℝ → P × W → ℂ) (u : P) (r : ℝ) (q : P × W) :=
  dir (u,0) (A r) q + (r • (Complex.I * ↑(fderiv ℝ φ q (u,0)))) * A r q

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] [MeasureSpace W] [BorelSpace W] [IsAddHaarMeasure (volume : Measure W)] in
private lemma diff_zero (u : P) {r : ℝ} {q : P × W} (h : A r =ᶠ[𝓝 q] 0) :
    differentiated φ A u r =ᶠ[𝓝 q] 0 := by
  filter_upwards [h,h.fderiv (𝕜 := ℝ)] with z hz hd
  simp [differentiated,dir,hd,show A r z = 0 from hz]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] [MeasureSpace W] [BorelSpace W] [IsAddHaarMeasure (volume : Measure W)] in
private lemma factor_smooth (u : P) {q : P × W} (hf : ContDiffAt ℝ ∞ φ q) :
    ContDiffAt ℝ ∞ (fun z => Complex.I * ↑(fderiv ℝ φ z (u,0))) q := by
  have h : ContDiffAt ℝ ∞ (fun z => fderiv ℝ φ z (u,0)) q :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q h)

private lemma diff_jet (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (ha : ∀ d, Jet K s A d) (u : P) (d : ℕ) : Jet K (s+1) (differentiated φ A u) d := by
  have h := ha (d+1)
  rw [Jet] at h
  have z := Jet.weight hk 1 d (f := fun q => Complex.I * ↑(fderiv ℝ φ q (u,0)))
    (fun q hq => factor_smooth u (hf q hq))
  have y := z.mul (ha d)
  simp only [Real.rpow_one,add_comm 1 s] at y
  exact ((h.2 (u,0)).up (by linarith : s ≤ s+1)).add y


private theorem localDecay (hk : IsCompact K) (hf : ∀ q ∈ K, ContDiffAt ℝ ∞ φ q)
    (v : W) (hn : ∀ q ∈ K, fderiv ℝ φ q (0,v) ≠ 0)
    (hl : confined K A) (ha : shellBounds K s A) (B : Set P) (t : ℝ) (k : ℕ) :
    Jet B t (integralPhase φ A) k := by
  induction k generalizing s A with
  | zero =>
    obtain ⟨m,hm⟩ := exists_nat_gt (s-t)
    apply Jet.up (s := s-m) _ (by linarith)
    rw [Jet]
    obtain ⟨C,hC,b⟩ := gain hk hf v hn hl ha m
    refine ⟨?_,C,hC,fun r hr p _ => b r hr p⟩
    intro r hr p _
    obtain ⟨hs,hc⟩ := waveSupport hk hf hl (shellBounds_iff.mp ha 0) hr
    exact (param_smooth hs hc).contDiffAt
  | succ k ih =>
    rw [Jet]
    refine ⟨(ih hl ha).base,fun u => ?_⟩
    have l : confined K (differentiated φ A u) :=
      fun r hr q hq => diff_zero (A := A) u (hl r hr q hq)
    apply (ih l (shellBounds_iff.mpr (diff_jet hk hf (shellBounds_iff.mp ha) u))).congr
    intro r hr p _
    apply EventuallyEq.of_eq
    obtain ⟨hs,hc⟩ := waveSupport hk hf hl (shellBounds_iff.mp ha 0) hr
    refine ((param_integral hs hc).2 u).trans ?_
    funext x
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : (x,w) ∈ K
    · have d := (((osc_smooth (hf _ hw) r).differentiableAt (by simp)).hasFDerivAt.mul
        (((shellBounds_iff.mp ha 0).smooth hr hw).differentiableAt (by simp)).hasFDerivAt).fderiv
      unfold dir differentiated
      erw [d]
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Complex.real_smul,dir]
      have he := osc_dir (hf _ hw) r (u,0)
      unfold dir at he
      rw [he]
      ring
    · have hz : (fun z => osc φ r z * A r z) =ᶠ[𝓝 (x,w)] 0 := by
        filter_upwards [hl r hr _ hw] with z h
        simp [show A r z = 0 from h]
      simp [dir,hz.fderiv_eq (𝕜 := ℝ),show differentiated φ A u r (x,w) = 0 from
        (l r hr _ hw).eq_of_nhds]

end ByParts

private def arguments (D : E (n+n) ≃L[ℝ] E n × E n) (z : ComparablePoint n N) :=
  embedY D z.1.1 z.2

private theorem argumentsSmooth : ContDiff ℝ ∞ (arguments (N := N) D) := by
  unfold arguments embedY
  fun_prop

private theorem regularPhase (h : IsPhase Ω φ) {z : ComparablePoint n N}
    (hz : arguments D z ∈ Ω) :
    ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ (comparablePhase D φ) q ∧
      ContDiffAt ℝ ∞ (arguments D) q ∧ (arguments D q).2 ≠ 0 := by
  have hg := argumentsSmooth (N := N) D
  filter_upwards [hg.continuous.continuousAt (h.1.1.mem_nhds hz)] with q hq
  refine ⟨?_,hg.contDiffAt,(h.1.2 _ hq).1⟩
  have w : ContDiffAt ℝ ∞ (fun r : ComparablePoint n N =>
      InnerProductSpace.toDual ℝ (E n) r.1.2) q :=
    (InnerProductSpace.toDual ℝ (E n)).contDiff.contDiffAt.comp q
      (contDiffAt_snd.comp q contDiffAt_fst)
  exact ((h.2.1.contDiffAt (h.1.1.mem_nhds hq)).comp q hg.contDiffAt).add
    (w.clm_apply ((contDiffAt_fst.comp q contDiffAt_snd).sub
      (contDiffAt_fst.comp q contDiffAt_fst)))

private def patch (D : E (n+n) ≃L[ℝ] E n × E n) (φ : E (n+n) × E N → ℝ)
    (a : E (n+n) × E N → ℂ) (z : ComparablePoint n N) (t : ℝ) : Prop :=
  ∃ V ∈ 𝓝 z, ∀ χ : ComparablePoint n N → ℂ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ V →
    let F := fun (R : ℝ) (q : ComparablePoint n N) =>
      osc (comparablePhase D φ) R q * (χ q * a (dilate R (arguments D q)))
    (∀ R : ℝ, 1 ≤ R → ∀ x, Integrable (fun w => F R (x,w))) ∧
    shellExpansion t (fun R x => ∫ w, F R (x,w))

variable {a : E (n+n) × E N → ℂ} {s : ℝ} {z : ComparablePoint n N}

private theorem offCritical (h : IsPhase Ω φ) (hz : arguments D z ∈ Ω)
    (ha : classicalPhaseAmplitude Set.univ s a)
    (hn : fderiv ℝ (fun w => comparablePhase D φ (z.1,w)) z.2 ≠ 0)
    (t : ℝ) : patch D φ a z t := by
  let f := comparablePhase D φ
  let g := arguments (N := N) D
  have reg := regularPhase D h hz
  have ne : ∃ v : E n × E N, fderiv ℝ f z (0,v) ≠ 0 := by
    by_contra! he
    apply hn
    have dg : HasFDerivAt (fun w : E n × E N => (z.1,w))
        (ContinuousLinearMap.inr ℝ (BasePoint n) (E n × E N)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have df := (reg.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp z.2 dg
    exact df.fderiv.trans (ContinuousLinearMap.ext fun v => he v)
  obtain ⟨v,hv⟩ := ne
  have cont : ContinuousAt (fun q => fderiv ℝ f q (0,v)) z :=
    ((reg.self_of_nhds.1.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0 : BasePoint n),v)))).continuousAt
  refine ⟨_,inter_mem reg (cont.eventually_ne hv),?_⟩
  intro χ hχ hK sub F
  let K := tsupport χ
  let A := fun (R : ℝ) (q : ComparablePoint n N) => χ q * a (dilate R (g q))
  have fs : ∀ q ∈ K, ContDiffAt ℝ ∞ f q := fun _ hq => (sub hq).1.1
  have nz : ∀ q ∈ K, fderiv ℝ f q (0,v) ≠ 0 := fun _ hq => (sub hq).2
  have hl : confined K A := by
    intro r _ q hq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hq] with w hw
    simp [A,show χ w = 0 from hw]
  have bound : shellBounds K s A := by
    obtain ⟨_,_,b⟩ := annular_amplitude ha
    have gs : ContDiff ℝ ∞ g := argumentsSmooth D
    apply shellBounds_iff.mpr
    intro k
    have j := b (g '' K) (hK.image gs.continuous)
      (by rintro _ ⟨q,hq,rfl⟩; exact (sub hq).1.2.2) 0 k
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,Nat.cast_zero] at j
    have u := (Jet.fixed hK k (f := χ) (fun _ _ => hχ.contDiffAt)).mul
      (Jet.comp hK (fun _ _ => gs.contDiffAt) j)
    rw [zero_add] at u
    exact u
  let _ : (volume : Measure (E n × E N)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (E n)).prod (volume : Measure (E N))).IsAddHaarMeasure
  refine ⟨?_,shellExpansion.rapid (fun X _ u k => localDecay hK fs v nz hl bound _ u k)⟩
  intro R hR x
  obtain ⟨sm,cp⟩ := waveSupport hK fs hl (shellBounds_iff.mp bound 0) hR
  exact sliceInt sm.continuous cp x

private theorem atCritical {e : ℕ} (hd : Γ ⊆ diagonal D) (h : IsCleanPhase Ω φ e Γ)
    (hz : arguments D z ∈ Ω) (ha : classicalPhaseAmplitude Set.univ s a)
    (hstat : fderiv ℝ (fun w => comparablePhase D φ (z.1,w)) z.2 = 0) :
    patch D φ a z (s-((N+n-e : ℕ) : ℝ)/2) := by
  classical
  let ξ := InnerProductSpace.toDual ℝ (E n) z.1.2
  obtain ⟨L,c,cmp,dim,center,hc⟩ := criticalCoordinates D hd h (x := z.1.1)
    (ξ := ξ) (w := z.2) hz hstat
  have sur : Function.Surjective L := by
    change Function.Surjective L.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have r := L.toLinearMap.finrank_range_add_finrank_ker
    rw [dim,finrank_prod,show finrank ℝ (E n) = n by simp [E],
      show finrank ℝ (E N) = N by simp [E]] at r
    rw [show finrank ℝ (E e) = e by simp [E]]
    have := h.2.1
    omega
  let T := (LinearEquiv.ofFinrankEq (E (N+n-e)) (LinearMap.ker L.toLinearMap)
    (by rw [dim]; simp [E])).toContinuousLinearEquiv
  let p : LocalParam n e := (z.1,L z.2)
  let u := fun q : LocalParam n e =>
    ((q.1.1,InnerProductSpace.toDual ℝ (E n) q.1.2),q.2)
  have us : ContDiff ℝ ∞ u :=
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((InnerProductSpace.toDual ℝ (E n)).contDiff.comp
        (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd
  let C := fun q : LocalParam n e =>
    if L (c (u q)) = q.2 then c (u q) else Function.surjInv sur q.2
  have lc (q) : L (C q) = q.2 := by
    unfold C
    split
    · assumption
    · exact Function.surjInv_eq sur _
  have ev := (us.continuous.continuousAt (x := p)).eventually hc
  have eq : C =ᶠ[𝓝 p] c ∘ u := by
    filter_upwards [ev] with q hq
    exact ite_eq_left hq.2.1
  have cp : C p = z.2 := eq.eq_of_nhds.trans center
  have ds : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ C q ∧ comparablePhase D φ (q.1,C q) = 0 ∧
      fderiv ℝ (fun w => comparablePhase D φ (q.1,w)) (C q) = 0 := by
    filter_upwards [ev,eq.eventually_nhds] with q hq he
    refine ⟨(hq.1.comp q us.contDiffAt).congr_of_eventuallyEq he,?_⟩
    rw [(show C =ᶠ[𝓝 q] c ∘ u from he).eq_of_nhds]
    exact hq.2.2.2
  have reg := regularPhase D h.1 hz
  have sw : ContDiffAt ℝ ∞ (jointPhase D φ z.1.1 ξ) z.2 :=
    reg.self_of_nhds.1.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)
  have inj := (restrictHessian sw hstat cmp).2
  have qeq : (p.1,C p) = z := Prod.ext rfl cp
  unfold patch
  rw [← qeq] at reg
  let _ : (volume : Measure (E n × E N)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (E n)).prod (volume : Measure (E N))).IsAddHaarMeasure
  have out := stationary_piece L sur T C lc p (comparablePhase D φ) (arguments D)
    reg ds (by rw [cp]; exact inj) ha
  rw [qeq] at out
  exact out


private theorem assembleExpansion {e : ℕ} (hd : Γ ⊆ diagonal D)
    (h : IsCleanPhase Ω φ e Γ) (ha : classicalPhaseAmplitude Set.univ s a)
    (hl : angularLocalization Ω a)
    (ψ : E N → ℂ) (hs : ContDiff ℝ ∞ ψ) (hp : HasCompactSupport ψ) (hz : 0 ∉ tsupport ψ) :
    shellExpansion (s-((N+n-e : ℕ) : ℝ)/2) (unscaledIntegral D φ a ψ) := by
  obtain ⟨K,hK,sub,supp⟩ := comparable_compact D φ h.1.1 hl hp hz
  apply expansion_of_local hK (comparableIntegrand D φ a ψ) supp
  intro q hq
  have loc : patch D φ a q (s-((N+n-e : ℕ) : ℝ)/2) := by
    by_cases hc : fderiv ℝ (fun w => comparablePhase D φ (q.1,w)) q.2 = 0
    · exact atCritical D hd h (sub q hq) ha hc
    · exact offCritical D h.1 (sub q hq) ha hc _
  obtain ⟨V,hv,b⟩ := loc
  refine ⟨V,hv,?_⟩
  intro f hf fc fs
  let g := fun z : ComparablePoint n N => ψ z.2.2
  have gs : ContDiff ℝ ∞ g := hs.comp (contDiff_snd.comp contDiff_snd)
  have a' := b (f*g) (hf.mul gs) fc.mul_right (tsupport_mul_subset_left.trans fs)
  have eq (r : ℝ) (z : ComparablePoint n N) :
      f z * comparableIntegrand D φ a ψ r z =
        osc (comparablePhase D φ) r z * ((f*g) z * a (dilate r (arguments D z))) := by
    change f z * (osc (comparablePhase D φ) r z * (a (dilate r (arguments D z)) * g z)) =
      _ * (f z * g z * _)
    ring
  simp only [eq]
  exact a'

end Comparable

/-- The comparable contribution needs no cutoff-limit premise. -/
theorem comparable_expansion_conditional : Expected.comparable_expansion := by
  intro n N l m S φ a Γ D hn _ hd h _ ψ hs hp hz
  obtain ⟨_,clean,amp,loc,_⟩ := h.1
  apply comparable_of_unscaled D _ _ ψ hn clean.2.1
  exact Comparable.assembleExpansion D hd clean amp loc ψ hs hp hz

end JointExpansions.AN19.Bolker.DiagonalPsi

theorem _root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«comparable_expansion» : _root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«Expected».«comparable_expansion» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«comparable_expansion_conditional»
