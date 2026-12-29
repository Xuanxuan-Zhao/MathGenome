import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_STATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.StationaryPartition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_QUADRATIC_STATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_NONSTATIONARY
import Batteries.Tactic.OpenPrivate

noncomputable section
open Metric Filter Topology Set MeasureTheory Complex
open scoped ContDiff Real
namespace JointExpansions.AN15.Stationary
open JointExpansions.AN19
variable {d : ℕ} {φ : Space d → ℝ} {a : Space d → ℂ} {x : Space d}

private lemma detCoord (H : Matrix (Fin d) (Fin d) ℝ) :
    H.toEuclideanLin.toContinuousLinearMap.det = H.det := by
  change LinearMap.det H.toEuclideanLin = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem hess_inner (φ : Space d → ℝ) (x u v : Space d) :
    inner ℝ ((HessMatrix φ x).toEuclideanLin u) v = hess (fun z => φ (x+z)) 0 u v := by
  rw [HessMatrix, LinearEquiv.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply

private lemma matrixReg (h : RegularCenter (fun z => φ (x+z))) :
    (HessMatrix φ x).IsHermitian ∧ (HessMatrix φ x).det ≠ 0 := by
  obtain ⟨_,hs,e,he⟩ := h
  constructor
  · apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    intro u v
    rw [real_inner_comm _ u, hess_inner, hess_inner, hs]
  · rw [← detCoord]
    change LinearMap.det (HessMatrix φ x).toEuclideanLin ≠ 0
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    rw [HessMatrix, LinearEquiv.apply_symm_apply, ← he]
    exact (InnerProductSpace.toDual ℝ (Space d)).symm.injective.comp e.injective

private def moment (N : ℕ) (b : Space d → ℂ) :=
  ∫ ξ : E d, ‖ξ‖ ^ (2*N) * ‖fourier b ξ‖

private def cost (N : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) (b : Space d → ℂ) :=
  (2 * π) ^ ((d : ℝ)/2) * (Real.sqrt |H.det|)⁻¹ *
    (((2 * π) ^ d)⁻¹ / (2 ^ N * N.factorial)) *
    ‖(H⁻¹).toEuclideanLin.toContinuousLinearMap‖ ^ N * moment N b

set_option maxHeartbeats 800000 in
private lemma localError (p : Patch φ x) (h : RegularCenter (fun z => φ (x+z)))
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (N : ℕ) (hN : 1 ≤ N)
    (t : ℝ) (ht : 0 < t) :
    ‖wave t (φ x) * osc (quad φ x) (p.pull a) t - mainTerm φ a N t x p‖ ≤
      cost N (HessMatrix φ x) (p.pull a) * t ^ (-(d : ℝ)/2 - N) := by
  let H := HessMatrix φ x
  let b := p.pull a
  obtain ⟨hh,hd⟩ := matrixReg h
  obtain ⟨hb,hk,_⟩ := p.pull_props ha hc
  obtain ⟨r,hr,hr'⟩ := quadraticStationary H hh hd b hb hk N hN t ht
  have eq : osc (quad φ x) b t = ∫ y, exp (I * t * ↑(dot y (H.toEuclideanLin y)) / 2) * b y := by
    unfold osc
    congr 1
    funext y
    unfold wave quad dot H
    rw [real_inner_comm, hess_inner]
    push_cast
    congr 2
    ring
  let A : ℂ := ↑((2 * π / t) ^ ((d : ℝ) / 2) : ℝ) *
    exp (I * t * ↑(φ x) + I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)
  have e : wave t (φ x) * osc (quad φ x) b t - mainTerm φ a N t x p = A * r := by
    rw [eq,hr]
    simp only [A, mainTerm, wave, exp_add, H, b]
    ring
  rw [e,norm_mul]
  refine (mul_le_mul_of_nonneg_left hr' (norm_nonneg A)).trans ?_
  have he : ‖exp (I * t * ↑(φ x) + I * π * ↑(hessianSignature H) / 4)‖ = 1 := by
    rw [norm_exp]
    simp [div_ofNat_re]
  unfold A cost moment
  rw [norm_div,norm_mul,he,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.div_rpow (by positivity) ht.le, Real.rpow_sub ht, neg_div,
    Real.rpow_neg ht.le, Real.rpow_natCast]
  exact le_of_eq (by unfold H b; ring)

private abbrev eu (d : ℕ) : Transport.Space d ≃L[ℝ] Space d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

private lemma oscCoords (φ : Space d → ℝ) (a : Space d → ℂ) (t : ℝ) :
    osc φ a t = ∫ z, exp (I * t * coords φ z) * (a ∘ eu d) z := by
  exact ((PiLp.volume_preserving_toLp (Fin d)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Transport.Space d)) (fun y => wave t (φ y) * a y)).symm

private lemma nearCoords {z : Transport.Space d}
    (h : ∀ᶠ y in 𝓝 (eu d z), ContDiffAt ℝ ∞ φ y) : Transport.NearSmooth (coords φ) z := by
  filter_upwards [(eu d).continuous.continuousAt.eventually h] with y hy
  exact ofRealCLM.contDiff.contDiffAt.comp y (hy.comp y (eu d).contDiff.contDiffAt)

private lemma partialCoords {z : Transport.Space d} (h : DifferentiableAt ℝ φ (eu d z))
    (k : Fin d) : Transport.partialD k (coords φ) z =
      ↑(fderiv ℝ φ (eu d z) (eu d (Pi.single k 1))) := by
  change fderiv ℝ (ofRealCLM ∘ φ ∘ eu d) z _ = _
  rw [(ofRealCLM.hasFDerivAt.comp z (h.hasFDerivAt.comp z (eu d).hasFDerivAt)).fderiv]
  rfl

private lemma energyPos {z : Transport.Space d} (h : DifferentiableAt ℝ φ (eu d z))
    (hn : fderiv ℝ φ (eu d z) ≠ 0) : 0 < Transport.energy (coords φ) z := by
  have ex : ∃ k, Transport.partialD k (coords φ) z ≠ 0 := by
    by_contra! he
    apply hn
    let L := (fderiv ℝ φ (eu d z)).comp (eu d).toContinuousLinearMap
    have hl : L.toLinearMap = 0 := by
      apply (Pi.basisFun ℝ (Fin d)).ext
      intro i
      rw [Pi.basisFun_apply]
      change fderiv ℝ φ (eu d z) (eu d (Pi.single i 1)) = 0
      simpa! only [partialCoords h, ofReal_eq_zero] using he i
    ext y
    obtain ⟨w,rfl⟩ := (eu d).surjective y
    exact DFunLike.congr_fun hl w
  obtain ⟨k,hk⟩ := ex
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hk) _⟩

private lemma jet {n : ℕ} {B : ℝ} (ha : ContDiff ℝ ∞ a) (z : Transport.Space d)
    (h : ∀ k ≤ n, ‖iteratedFDeriv ℝ k a (eu d z)‖ ≤ B) :
    Transport.jetBound B z n (a ∘ eu d) := by
  induction n generalizing a with
  | zero => simpa [Transport.jetBound] using h 0 le_rfl
  | succ n ih =>
    refine ⟨by simpa using h 0 (Nat.zero_le _),fun i => ?_⟩
    let v := eu d (Pi.single i 1)
    have hv : ‖v‖ = 1 := by
      change ‖(PiLp.single 2 i (1 : ℝ) : Space d)‖ = 1
      rw [PiLp.norm_single, norm_one]
    have eq : Transport.partialD i (a ∘ eu d) =
        (fun y => fderiv ℝ a y v) ∘ eu d := by
      funext y
      unfold Transport.partialD
      rw [((ha.differentiable (by simp) _).hasFDerivAt.comp y (eu d).hasFDerivAt).fderiv]
      rfl
    rw [eq]
    have hd := ha.fderiv_right (m := ∞) (by simp)
    apply ih (hd.clm_apply contDiff_const)
    intro k hk
    refine (norm_iteratedFDeriv_clm_apply_const (c := v) hd.contDiffAt (by simp)).trans ?_
    rw [hv,one_mul,norm_iteratedFDeriv_fderiv]
    exact h _ (Nat.succ_le_succ hk)


private lemma Admissible.cont (h : Admissible φ a) :
    ∀ z ∈ tsupport a, ContinuousAt φ z :=
  fun z hz => (h.2.2.1 z hz).self_of_nhds.continuousAt

private lemma combine (h : Admissible φ a) (S : Finset (Space d))
    (p : ∀ x ∈ S, Patch φ x) (hs : ↑S = critical φ a) (hd : Separated S p)
    (N : ℕ) (hN : 1 ≤ N) (L : ℕ) (hl : S.card ≤ L)
    (B C : ℝ) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hB : ∀ i : S, cost N (HessMatrix φ i) ((p i i.property).pull a) ≤ B)
    (hC : ∀ t : ℝ, 1 ≤ t → ‖osc φ (rest a S p) t‖ ≤ C * (t ^ (d+N))⁻¹) :
    Expansion φ a S p N (C + L * B) := by
  obtain ⟨_,_,_,hp,he⟩ := stationarySplit φ a h.1 h.2.1 h.cont S p hd
  refine ⟨fun i => (hp i).2.2.1,fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  let r := t ^ (-(d : ℝ)/2 - N)
  have hr : 0 ≤ r := by unfold r; positivity
  have hext : (t ^ (d+N))⁻¹ ≤ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht'.le]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [he,add_sub_assoc,← Finset.sum_sub_distrib,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hC t ht).trans
    (mul_le_mul_of_nonneg_left hext hc)) ((norm_sum_le _ _).trans ?_))
  calc
    _ ≤ ∑ _i ∈ S.attach, B * r := by
      apply Finset.sum_le_sum
      intro i _
      have hi : i.val ∈ critical φ a := hs ▸ (show i.val ∈ (S : Set _) from i.property)
      exact (localError _ (h.2.2.2 _ hi) h.1 h.2.1 N hN t ht').trans
        (mul_le_mul_of_nonneg_right (hB i) hr)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_attach,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hb) hr

private lemma separatedCase (h : Admissible φ a) (S : Finset (Space d))
    (p : ∀ x ∈ S, Patch φ x) (hs : ↑S = critical φ a) (hd : Separated S p)
    (N : ℕ) (hN : 1 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧ Expansion φ a S p N C := by
  obtain ⟨ha,hk,hsub,_⟩ := stationarySplit φ a h.1 h.2.1 h.cont S p hd
  obtain ⟨C,hc,hC⟩ := nonstationary (coords φ) (rest a S p ∘ eu d)
    (ha.comp (eu d).contDiff) (hk.comp_homeomorph (eu d).toHomeomorph) (by
      intro z hz
      obtain ⟨hz',ho⟩ := hsub (tsupport_comp_subset_preimage _ (eu d).continuous hz)
      have hf := h.2.2.1 _ hz'
      refine ⟨nearCoords hf, le_rfl, energyPos (hf.self_of_nhds.differentiableAt (by simp)) ?_⟩
      intro he
      have hm : eu d z ∈ S := by
        change eu d z ∈ (S : Set _)
        rw [hs]
        exact ⟨hz',he⟩
      exact ho ⟨_,hm⟩ (mem_ball_self (p _ hm).small)) (d+N)
  let f := fun i : S => cost N (HessMatrix φ i) ((p i i.property).pull a)
  obtain ⟨B,hB⟩ := (finite_range f).bddAbove
  refine ⟨C + S.card * max B 0,by positivity,combine h S p hs hd N hN S.card le_rfl
    _ _ (le_max_right _ _) hc (fun i => (hB (mem_range_self i)).trans (le_max_left _ _)) ?_⟩
  intro t ht
  rw [oscCoords]
  exact hC t ht


open private boundsSmul chooseBounds from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.StationaryPartition
open private finiteBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.HessianCongruence
open private Transport.jetBound.mono from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.TransportIBP

variable {ι : Type} {m : ℕ}

private lemma commonBound {f : ι → Space d → ℂ}
    (hf : BoundsThrough m f (fun _ => univ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i k, k ≤ m → ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ B := by
  obtain ⟨b,hb⟩ := chooseBounds hf
  obtain ⟨B,hB,hB'⟩ := finiteBound b m
  exact ⟨B,zero_le_one.trans hB,fun i k hk x =>
    (hb k hk i x (mem_univ _)).trans (hB' k hk)⟩

private lemma costBound (N : ℕ) (D M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (H : Matrix (Fin d) (Fin d) ℝ) (b : Space d → ℂ),
      ‖(H⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ D →
      moment N b ≤ M → cost N H b ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Op (Space d)) D).exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ)).continuousOn
  refine ⟨(2 * π) ^ ((d : ℝ)/2) * Real.sqrt C *
    (((2 * π) ^ d)⁻¹ / (2 ^ N * N.factorial)) * |D| ^ N * M, by positivity, ?_⟩
  intro H b hD hm
  have hd := hC (H⁻¹).toEuclideanLin.toContinuousLinearMap
    (by rwa [mem_closedBall,dist_zero_right])
  rw [detCoord,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Real.norm_eq_abs,abs_inv] at hd
  have he : (Real.sqrt |H.det|)⁻¹ ≤ Real.sqrt C := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt hd
  have hn := hD.trans (le_abs_self D)
  have h0 : 0 ≤ moment N b := integral_nonneg fun _ => by positivity
  unfold cost
  gcongr

private lemma restBounds (φ : ι → Space d → ℝ) (a : ι → Space d → ℂ)
    (S : ι → Finset (Space d)) (p : ∀ i x, x ∈ S i → Patch (φ i) x)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (L : ℕ) (hl : ∀ i, (S i).card ≤ L)
    (ba : BoundsThrough m a (fun _ => univ))
    (bc : BoundsThrough m (fun j : Σ i, ↥(S i) => (p j.1 j.2 j.2.property).χ) (fun _ => univ)) :
    BoundsThrough m (fun i => rest (a i) (S i) (p i)) (fun _ => univ) := by
  let J := Σ i, ↥(S i)
  have ba' : BoundsThrough m (fun j : J => a j.1) (fun _ => univ) := by
    intro k hk
    obtain ⟨C,hC⟩ := ba k hk
    exact ⟨C,fun j => hC j.1⟩
  have b := boundsSmul (fun _ => isOpen_univ)
    (fun j : J => (p j.1 j.2 j.2.property).cut.contDiffOn)
    (fun j : J => (ha j.1).contDiffOn) bc ba'
  intro k hk
  obtain ⟨A,hA⟩ := ba k hk
  obtain ⟨B,hB⟩ := b k hk
  refine ⟨A + L * |B|,fun i x _ => ?_⟩
  let f := fun j : S i => (p i j j.property).localAmp (a i)
  have hf : ∀ j, ContDiff ℝ k (f j) :=
    fun j => ((p i j j.property).cut.smul (ha i)).of_le (by simp)
  have hsum : ContDiff ℝ k (∑ j ∈ (S i).attach, f j) := by
    rw [show (∑ j ∈ (S i).attach, f j) = fun y => ∑ j ∈ (S i).attach, f j y from
      funext fun y => Finset.sum_apply y _ _]
    exact ContDiff.sum fun j _ => hf j
  unfold rest
  rw [iteratedFDeriv_sub ((ha i).of_le (by simp)) hsum,Pi.sub_apply,
    iteratedFDeriv_sum_apply (fun j _ => (hf j).contDiffAt)]
  refine (norm_sub_le _ _).trans (add_le_add (hA i x (mem_univ _)) ((norm_sum_le _ _).trans ?_))
  calc
    _ ≤ ∑ _j ∈ (S i).attach, |B| := Finset.sum_le_sum fun j _ =>
      (hB ⟨i,j⟩ x (mem_univ _)).trans (le_abs_self _)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_attach,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl i) (abs_nonneg _)


set_option maxHeartbeats 1000000 in
theorem stationaryPhaseUniform : ExpectedStationaryUniform := by
  intro d K hK R N hN
  obtain ⟨m,M,hM,hMom⟩ := FourierMoments.momentBound
    (closedBall (0 : Space d) R) (isCompact_closedBall _ _) (2*N)
  let n := max m (d+N)
  refine ⟨n,?_⟩
  intro ι φ a S p J q h hL hr hD ba bc bx hext
  obtain ⟨L,hl⟩ := hL
  obtain ⟨D,hd⟩ := hD
  obtain ⟨c,B,hc,hg⟩ := hext
  have ha := fun i => (h i).1.1
  have ba' : BoundsThrough n (fun j : J => a j.1) (fun _ => univ) := by
    intro k hk
    obtain ⟨A,hA⟩ := ba k hk
    exact ⟨A,fun j => hA j.1⟩
  obtain ⟨hs,hb⟩ := stationaryUniformThrough n J (fun j => φ j.1) (fun j => a j.1)
    (fun j => j.2.val) q R (fun j => ha j.1) hr ba' bc bx
  obtain ⟨A,hA,hA'⟩ := commonBound hb
  obtain ⟨U,hU,hU'⟩ := costBound (d := d) N D (M*A) (mul_nonneg hM hA)
  obtain ⟨F,_,hF⟩ := commonBound (restBounds φ a S p ha L hl ba bc)
  obtain ⟨C,hC,hC'⟩ := nonstationaryUniform ((eu d).symm '' K)
    (hK.image (eu d).symm.continuous) (d+N) c (max B F) hc
  refine ⟨C + L * U, by positivity, fun i => ?_⟩
  obtain ⟨hi,hk,hiS,hiD⟩ := h i
  apply combine hi _ _ hiS hiD N hN L (hl i) U C hU hC
  · intro j
    apply hU' _ _ (hd ⟨i,j⟩)
    apply hMom _ ((p i j j.property).pull_props hi.1 hi.2.1).1 (hs ⟨i,j⟩) A hA
    exact fun k hk' y _ => hA' ⟨i,j⟩ k (hk'.trans (le_max_left _ _)) y
  · obtain ⟨hsmooth,_,hsub,_⟩ := stationarySplit _ _ hi.1 hi.2.1 hi.cont _ _ hiD
    let b := rest (a i) (S i) (p i)
    have sub : ∀ z ∈ tsupport (b ∘ eu d), eu d z ∈ tsupport b :=
      fun _ hz => tsupport_comp_subset_preimage b (eu d).continuous hz
    intro t ht
    rw [oscCoords]
    refine hC' _ _ (hsmooth.comp (eu d).contDiff) ?_ ?_ t ht
    · intro z hz
      exact ⟨eu d z,hk (hsub (sub z hz)).1,(eu d).symm_apply_apply z⟩
    · intro z hz
      obtain ⟨hz',hout⟩ := hsub (sub z hz)
      obtain ⟨he,hj⟩ := hg i _ hz' hout
      exact ⟨nearCoords (hi.2.2.1 _ hz'),le_rfl,he,
        fun k => Transport.jetBound.mono (hj k) (le_max_left _ _),
        jet hsmooth z (fun k hk' =>
          (hF i k (hk'.trans (le_max_right _ _)) _).trans (le_max_right _ _))⟩



/-- Only the germ of the amplitude enters the coefficients. -/
private lemma iterateCongr (H : Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    {f g : Space d → ℂ} (h : f =ᶠ[𝓝 0] g) :
    quadraticOpIterate H n f =ᶠ[𝓝 0] quadraticOpIterate H n g := by
  have deriv : ∀ {u v : Space d → ℂ}, u =ᶠ[𝓝 0] v →
      ∀ k, coordPartial k u =ᶠ[𝓝 0] coordPartial k v := by
    intro u v huv k
    filter_upwards [huv.fderiv (𝕜 := ℝ)] with y hy
    simp only [coordPartial,hy]
  unfold quadraticOpIterate
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ']
    have he := eventually_all.mpr fun j => eventually_all.mpr fun k => deriv (deriv ih k) j
    filter_upwards [he] with y hy
    simp only [Function.comp_apply,quadraticOp,hy]

private def shrink (p q : Patch φ x) : Patch φ x :=
  { p with
    χ := fun z => p.χ z * q.χ z
    cut := p.cut.mul q.cut
    inside := tsupport_mul_subset_left.trans p.inside
    s := min p.s q.s
    small := lt_min p.small q.small
    one := by
      intro z hz
      rw [mem_ball,lt_min_iff] at hz
      rw [p.one z (mem_ball.mpr hz.1),q.one z (mem_ball.mpr hz.2),one_mul] }

private lemma shrinkTerm (p q : Patch φ x) (a : Space d → ℂ) (N : ℕ) (t : ℝ) :
    mainTerm φ a N t x (shrink p q) = mainTerm φ a N t x p := by
  have hx := (p.smooth 0 (mem_ball_self p.pos)).continuousAt
  have he : (shrink p q).pull a =ᶠ[𝓝 0] p.pull a := by
    have hn : ball x q.s ∈ 𝓝 (p.X 0) := by rw [p.center]; exact ball_mem_nhds _ q.small
    filter_upwards [hx.preimage_mem_nhds hn,ball_mem_nhds (0 : Space d) p.pos] with y hy h
    have hq := q.one (p.X y) hy
    simp only [Patch.pull,shrink,indicator_of_mem h,Patch.localAmp,hq,mul_one]
  simp only [mainTerm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(iterateCongr (HessMatrix φ x) j he).eq_of_nhds]

theorem stationary : ExpectedStationary := by
  intro d φ a h
  obtain ⟨T,q,ht,hd,_⟩ := stationaryPartition φ a h.1 h.2.1 h.2.2.1 h.2.2.2
  have hq : Separated T q := fun i j hij =>
    (hd i j hij).mono (q i i.property).inside (q j j.property).inside
  refine ⟨⟨T,q,ht,hq⟩,?_⟩
  intro S p hs N hN
  have he : T = S := Finset.coe_injective (ht.trans hs.symm)
  subst T
  let r := fun x hx => shrink (p x hx) (q x hx)
  have hr : Separated S r := fun i j hij =>
    (hq i j hij).mono tsupport_mul_subset_right tsupport_mul_subset_right
  obtain ⟨C,hC,_,hc⟩ := separatedCase h S r hs hr N hN
  refine ⟨C,hC,fun i => ((p i i.property).pull_props h.1 h.2.1).2.2.1,fun t ht' => ?_⟩
  simpa only [r,shrinkTerm] using hc t ht'

end JointExpansions.AN15.Stationary
