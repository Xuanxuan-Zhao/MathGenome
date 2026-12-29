import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LaplaceLocalize
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_QUADRATIC_CHART
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Batteries.Tactic.OpenPrivate

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff RealInnerProductSpace MatrixOrder
noncomputable section
namespace JointExpansions.AN15.Laplace
variable {d : ℕ} {ι : Type}
set_option maxHeartbeats 1200000

private theorem root {f : Space d → ℝ} {H : Op (Space d)}
    (hs : ContDiffAt ℝ ∞ f 0) (hz : fderiv ℝ f 0 = 0)
    (hh : ∀ x y, ⟪H x,y⟫ = hess f 0 x y)
    (hp : ∀ x ≠ 0, 0 < ⟪H x,x⟫) :
    RegularCenter f ∧ ∃ L : Space d ≃L[ℝ] Space d,
      (∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) ∧ (∀ x, 0 ≤ ⟪L x,x⟫) ∧
      L.toContinuousLinearMap * L.toContinuousLinearMap = H := by
  have sym : ∀ x y, hess f 0 x y = hess f 0 y x :=
    hs.isSymmSndFDerivAt (by simp)
  have inj : Function.Injective H.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change H x = 0 at hx
    by_contra h
    simpa [hx] using hp x h
  constructor
  · let e := (LinearEquiv.ofInjectiveEndo H.toLinearMap inj).toContinuousLinearEquiv
    refine ⟨hz,sym,e.trans (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearEquiv,?_⟩
    ext x y
    exact hh x y
  let A := Matrix.toEuclideanLin.symm H.toLinearMap
  have ha : A.toEuclideanLin = H.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have pos : A.PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff, ha, LinearMap.isPositive_iff]
    constructor
    · intro x y
      change ⟪H x,y⟫ = ⟪x,H y⟫
      rw [real_inner_comm (H y),hh,hh,sym]
    · intro x
      by_cases h : x = 0
      · simp [h]
      exact (hp x h).le
  let B := CFC.sqrt A
  have pb := (LinearMap.isPositive_iff B.toEuclideanLin).mp
    (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)))
  have sq : B.toEuclideanLin.comp B.toEuclideanLin = H.toLinearMap := by
    rw [← ha, ← show (B * B).toEuclideanLin = B.toEuclideanLin.comp B.toEuclideanLin from
      Matrix.toLpLin_mul 2 2 2 B B, show B * B = A from CFC.sqrt_mul_sqrt_self A pos.nonneg]
  have bi : Function.Injective B.toEuclideanLin := by
    intro x y h
    apply inj
    rw [← sq, LinearMap.comp_apply, LinearMap.comp_apply, h]
  refine ⟨(LinearEquiv.ofInjectiveEndo B.toEuclideanLin bi).toContinuousLinearEquiv,
    pb.1,pb.2,?_⟩
  exact ContinuousLinearMap.coe_injective sq

private theorem rootBound {L : Op (Space d)} {C : ℝ}
    (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) (hb : ∀ x, ‖L (L x)‖ ≤ C * ‖x‖) :
    ‖L‖ ≤ Real.sqrt |C| := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq, ← hs, mul_pow, Real.sq_sqrt (abs_nonneg C)]
  exact (real_inner_le_norm _ _).trans (by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hb x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (norm_nonneg _))

open private finiteBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.HessianCongruence

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {t : Set F} {f : ι → E → F} {g : ι → F → G}

private structure Smooth (f : ι → E → F) (s : Set E) : Prop where
  diff : ∀ i, ContDiffOn ℝ ∞ (f i) s
  bound : ∀ n : ℕ, ∃ C : ℝ, ∀ i z, z ∈ s → ‖iteratedFDeriv ℝ n (f i) z‖ ≤ C

private theorem Smooth.comp (hg : Smooth g t) (hf : Smooth f s)
    (hs : IsOpen s) (ht : IsOpen t) (hm : ∀ i, MapsTo (f i) s t) :
    Smooth (fun i => g i ∘ f i) s := by
  refine ⟨fun i => (hg.diff i).comp (hf.diff i) (hm i),fun n => ?_⟩
  choose c hc using hg.bound
  choose e he using hf.bound
  obtain ⟨C,_,hC⟩ := finiteBound c n
  obtain ⟨D,hD,hD'⟩ := finiteBound e n
  refine ⟨n.factorial * C * D^n,fun i z hz => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n hs hz]
  apply norm_iteratedFDerivWithin_comp_le (hg.diff i) (hf.diff i) (by simp)
    ht.uniqueDiffOn hs.uniqueDiffOn (hm i) hz
  · intro k hk
    rw [iteratedFDerivWithin_of_isOpen k ht (hm i hz)]
    exact (hc k i _ (hm i hz)).trans (hC k hk)
  · intro k hk hk'
    rw [iteratedFDerivWithin_of_isOpen k hs hz]
    exact (he k i z hz).trans ((hD' k hk').trans (le_self_pow₀ hD (by omega)))

private theorem Smooth.smul {a : ι → E → ℝ} (ha : Smooth a s) (hf : Smooth f s)
    (hs : IsOpen s) : Smooth (fun i z => a i z • f i z) s := by
  refine ⟨fun i => (ha.diff i).smul (hf.diff i),fun n => ?_⟩
  choose C hC using ha.bound
  choose D hD using hf.bound
  refine ⟨∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * C k * D (n-k), fun i z hz => ?_⟩
  have h := norm_iteratedFDerivWithin_smul_le (ha.diff i) (hf.diff i) hs.uniqueDiffOn hz
    (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hz] at h
  refine h.trans (Finset.sum_le_sum fun k _ => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC k i z hz) (by positivity))
    (hD (n-k) i z hz) (norm_nonneg _)
    (mul_nonneg (by positivity) ((norm_nonneg _).trans (hC k i z hz)))

private theorem Smooth.clm [ProperSpace E] {L : ι → E →L[ℝ] F} {C : ℝ}
    (h : ∀ i, ‖L i‖ ≤ C) (r : ℝ) :
    Smooth (fun i x => L i x) (ball 0 r) := by
  refine ⟨fun i => (L i).contDiff.contDiffOn,fun n => ?_⟩
  have hi : ContDiff ℝ ∞ (id : E → E) := contDiff_id
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (hi.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  refine ⟨C*D,fun i z hz => ?_⟩
  exact ((L i).norm_iteratedFDeriv_comp_left (hi.contDiffAt (x := z)) (n := n) (by simp)).trans
    (mul_le_mul (h i) (hD z (ball_subset_closedBall hz)) (norm_nonneg _) ((norm_nonneg _).trans (h i)))

private theorem smoothFixed [ProperSpace E] {a : E → F} (h : ContDiff ℝ ∞ a) (r : ℝ) :
    Smooth (fun _ : ι => a) (ball 0 r) := by
  refine ⟨fun _ => h.contDiffOn,fun n => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (h.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  exact ⟨C,fun _ z hz => hC z (ball_subset_closedBall hz)⟩

private theorem Smooth.deriv (hf : Smooth f s) (hs : IsOpen s) :
    Smooth (fun i => fderiv ℝ (f i)) s := by
  refine ⟨fun i z hz => (((hf.diff i).contDiffAt (hs.mem_nhds hz)).fderiv_right
    (m := ∞) (by simp)).contDiffWithinAt,fun n => ?_⟩
  obtain ⟨C,hC⟩ := hf.bound (n+1)
  exact ⟨C,fun i z hz => by rw [norm_iteratedFDeriv_fderiv]; exact hC i z hz⟩

private theorem Smooth.abs {a : ι → E → ℝ} (ha : Smooth a s) (hs : IsOpen s)
    (hn : ∀ i z, z ∈ s → a i z ≠ 0) : Smooth (fun i z => |a i z|) s := by
  constructor
  · intro i z hz
    simpa only [Real.norm_eq_abs] using
      (((ha.diff i).contDiffAt (hs.mem_nhds hz)).norm ℝ (hn i z hz)).contDiffWithinAt (s := s)
  intro n
  obtain ⟨C,hC⟩ := ha.bound n
  refine ⟨C,fun i z hz => ?_⟩
  have hc := ((ha.diff i).contDiffAt (hs.mem_nhds hz)).continuousAt
  rcases (hn i z hz).lt_or_gt with h|h
  · have he : (fun x => |a i x|) =ᶠ[𝓝 z] -a i :=
      (hc.eventually (gt_mem_nhds h)).mono fun _ hx => abs_of_neg hx
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_neg, Pi.neg_apply,norm_neg]
    exact hC i z hz
  · have he : (fun x => |a i x|) =ᶠ[𝓝 z] a i :=
      (hc.eventually (lt_mem_nhds h)).mono fun _ hx => abs_of_pos hx
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    exact hC i z hz
end

private theorem detSmooth : ContDiff ℝ ∞ (fun A : Op (Space d) => A.det) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  change ContDiff ℝ ∞ (fun A : Op (Space d) => LinearMap.det A.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  simp only [LinearMap.toMatrix_apply]
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp (contDiff_id.clm_apply contDiff_const)

private theorem tail {S T : Set (Space d)} {F G : Space d → ℂ} {w : Space d → ℝ}
    {D M : ℝ} (hS : NullMeasurableSet S volume) (hT : MeasurableSet T) (sub : T ⊆ S)
    (hF : AEMeasurable F (volume.restrict S)) (hG : IntegrableOn G T)
    (hw : IntegrableOn w S) (hM : (∫ x in S, w x) ≤ M) (hD : 0 ≤ D)
    (h : ∀ x ∈ S, ‖F x - T.indicator G x‖ ≤ D * w x) :
    ‖(∫ x in S, F x) - ∫ x in T, G x‖ ≤ D*M := by
  have hi : Integrable (T.indicator G) (volume.restrict S) :=
    (hG.integrable_indicator hT).restrict
  have hj : Integrable (fun x => F x - T.indicator G x) (volume.restrict S) :=
    (hw.integrable.const_mul D).mono'
      (hF.aestronglyMeasurable.sub
        hi.aestronglyMeasurable) ((ae_restrict_mem₀ hS).mono h)
  have hf : Integrable F (volume.restrict S) := by
    simpa only [Pi.add_def, sub_add_cancel] using hj.add hi
  have hh := norm_integral_le_of_norm_le (hw.integrable.const_mul D)
    (f := fun x => F x - T.indicator G x) ((ae_restrict_mem₀ hS).mono h)
  rw [integral_sub hf hi, setIntegral_indicator hT, inter_eq_self_of_subset_right sub,
    integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hM hD)

private theorem estimate {S : Set (Space d)} {φ : Space d → ℝ} {a b : Space d → ℂ}
    {c : Space d} {X U : Space d → Space d} {χ : Space d → ℝ}
    {R ρ t M k : ℝ} (hS : NullMeasurableSet S volume)
    (hp : AEMeasurable φ (volume.restrict S)) (ha : AEMeasurable a (volume.restrict S))
    (hw : IntegrableOn (fun x => Real.exp (-t * (φ x - φ c)) * ‖a x‖) S)
    (hM : (∫ x in S, Real.exp (-t * (φ x - φ c)) * ‖a x‖) ≤ M)
    (hgap : ∀ x ∈ S, a x ≠ 0 → ρ ≤ ‖x - c‖ → k ≤ φ x - φ c)
    (hc : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hsmall : ∀ z ∈ ball (0 : Space d) ρ, U z ∈ ball 0 R ∧ X (U z) = z ∧ χ (U z) = 1)
    (hX : ∀ u ∈ ball (0 : Space d) R, ContDiffAt ℝ ∞ X u ∧ c + X u ∈ S ∧
      U (X u) = u ∧ φ (c + X u) = φ c + ‖u‖^2/2)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ ball 0 R)
    (he : ∀ u, b u = χ u • density a c X u) (l : ℝ) (hl : t ≤ l) :
    ‖Real.exp (l * φ c) • (∫ x in S, Real.exp (-l * φ x) • a x) -
      (∫ u, Real.exp (-l * (‖u‖^2/2)) • b u)‖ ≤ Real.exp (-k * (l-t)) * M := by
  let F := fun x => Real.exp (-l * (φ x - φ c)) • a x
  let G := fun x => χ (U (x-c)) • F x
  let P := fun u => c + X u
  let B := ball (0 : Space d) R
  let T := P '' B
  let J := fun u => Real.exp (-l * (‖u‖^2/2)) • b u
  have hd : ∀ u ∈ B, HasFDerivWithinAt P (fderiv ℝ X u) B u :=
    fun u hu => ((((hX u hu).1.differentiableAt (by simp)).hasFDerivAt).const_add c).hasFDerivWithinAt
  have inj : InjOn P B := by
    intro u hu v hv huv
    exact (hX u hu).2.2.1.symm.trans ((congrArg U (add_left_cancel huv)).trans (hX v hv).2.2.1)
  have hT : MeasurableSet T := measurableSet_ball.image_of_continuousOn_injOn
    (fun u hu => (hd u hu).continuousWithinAt) inj
  have sub : T ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hX u hu).2.1
  have eq : EqOn (fun u => |(fderiv ℝ X u).det| • G (P u)) J B := by
    intro u hu
    simp only [G,P,F,J,add_sub_cancel_left,(hX u hu).2.2.1,(hX u hu).2.2.2,he,density]
    simp only [smul_smul]
    ring_nf
  have ji : Integrable J := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (show Continuous (fun u : Space d => Real.exp (-l * (‖u‖^2/2))) by fun_prop).smul hb.continuous
    · exact hbc.smul_left (f := fun u : Space d => Real.exp (-l * (‖u‖^2/2)))
  have gi : IntegrableOn G T :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball hd inj G).mpr
      (ji.integrableOn.congr_fun eq.symm measurableSet_ball)
  have gj : (∫ x in T, G x) = ∫ u, J u := by
    rw [show T = P '' B from rfl, integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_ball hd inj G, setIntegral_congr_fun measurableSet_ball eq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have h : b u = 0 := by
      by_contra hn
      exact hu (hbs (subset_tsupport b hn))
    simp [J,h]
  have fe : Real.exp (l * φ c) • (∫ x in S, Real.exp (-l * φ x) • a x) = ∫ x in S, F x := by
    rw [← integral_smul]
    apply setIntegral_congr_fun₀ hS
    intro x _
    simp only [F,smul_smul,← Real.exp_add]
    ring_nf
  rw [fe,← gj]
  have mf : AEMeasurable F (volume.restrict S) :=
    ((aemeasurable_const.mul (hp.sub aemeasurable_const)).exp).smul ha
  apply tail hS hT sub mf gi hw hM (by positivity)
  intro x hx
  by_cases h : a x = 0
  · simp [indicator,G,F,h]
  by_cases hs : ‖x-c‖ < ρ
  · obtain ⟨hu,hz,hχ⟩ := hsmall (x-c) (by simpa [mem_ball] using hs)
    have ht : x ∈ T := ⟨_,hu,by simp [P,hz]⟩
    rw [indicator_of_mem ht]
    simp only [G,hχ,one_smul,sub_self,norm_zero]
    positivity
  have le : ‖F x - T.indicator G x‖ ≤ ‖F x‖ := by
    by_cases ht : x ∈ T
    · rw [indicator_of_mem ht]
      change ‖F x - χ (U (x-c)) • F x‖ ≤ _
      rw [show F x - χ (U (x-c)) • F x = (1 - χ (U (x-c))) • F x by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hc _).2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hc _).1)
    simp [ht]
  refine le.trans ?_
  rw [show F x = _ from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hgap x hx h (le_of_not_gt hs)))]

private theorem jacobian {X Y : Space d → Space d} {L : Op (Space d)} {u : Space d}
    (hd : DifferentiableAt ℝ X u) (hy : DifferentiableAt ℝ Y (X u))
    (he : ∀ᶠ v in 𝓝 u, L (Y (X v)) = v) :
    L.det * (fderiv ℝ Y (X u)).det * (fderiv ℝ X u).det = 1 := by
  have h : HasFDerivAt id ((L.comp (fderiv ℝ Y (X u))).comp (fderiv ℝ X u)) u :=
    (((L.hasFDerivAt).comp (X u) hy.hasFDerivAt).comp u hd.hasFDerivAt).congr_of_eventuallyEq
      (EventuallyEq.symm he)
  have eq : (L.comp (fderiv ℝ Y (X u))).comp (fderiv ℝ X u) = ContinuousLinearMap.id ℝ _ :=
    h.unique (hasFDerivAt_id _)
  have a := congrArg ContinuousLinearMap.det eq
  change LinearMap.det ((L.toLinearMap.comp (fderiv ℝ Y (X u)).toLinearMap).comp
    (fderiv ℝ X u).toLinearMap) = LinearMap.det LinearMap.id at a
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_id] at a
  exact a

private theorem value {X Y : Space d → Space d} {L H : Op (Space d)}
    {a : Space d → ℂ} {c : Space d}
    (h : L.det * (fderiv ℝ Y (X 0)).det * (fderiv ℝ X 0).det = 1)
    (hx : X 0 = 0) (hy : fderiv ℝ Y 0 = ContinuousLinearMap.id ℝ _)
    (hs : L * L = H) : density a c X 0 = a c / (Real.sqrt H.det : ℂ) := by
  have h1 : (ContinuousLinearMap.id ℝ (Space d)).det = 1 := LinearMap.det_id
  rw [hx,hy,h1,mul_one] at h
  have sq : H.det = L.det ^ 2 := by
    rw [← hs,sq]
    exact LinearMap.det_comp _ _
  have inv : |(fderiv ℝ X 0).det| = |L.det|⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← abs_mul,h,abs_one]
  rw [density,hx,add_zero,inv,sq,Real.sqrt_sq_eq_abs,Complex.real_smul,Complex.ofReal_inv,
    div_eq_mul_inv,mul_comm]

private theorem cutoff {X : ι → Space d → Space d} {g : ι → Space d → ℂ} {R r : ℝ}
    {χ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (ht : tsupport χ ⊆ ball 0 R)
    (hx : Smooth X (ball 0 R)) (hg : Smooth g (ball 0 r))
    (hm : ∀ i, MapsTo (X i) (ball 0 R) (ball 0 r))
    (hn : ∀ i z, z ∈ ball (0 : Space d) R → (fderiv ℝ (X i) z).det ≠ 0) :
    let b := fun i z => χ z • (|(fderiv ℝ (X i) z).det| • g i (X i z))
    BoundedJets b univ ∧ ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
      tsupport (b i) ⊆ ball 0 R := by
  intro b
  have hb : ∀ i, tsupport (b i) ⊆ ball 0 R :=
    fun i => (tsupport_smul_subset_left χ (fun z => |(fderiv ℝ (X i) z).det| • g i (X i z))).trans ht
  have hz : ∀ i z, z ∉ ball (0 : Space d) R → b i =ᶠ[𝓝 z] 0 :=
    fun i z h => notMem_tsupport_iff_eventuallyEq.mp fun h' => h (hb i h')
  have hd := hx.deriv isOpen_ball
  obtain ⟨C,hC⟩ := hd.bound 0
  have hD := (smoothFixed (ι := ι) (detSmooth (d := d)) (C+1)).comp hd isOpen_ball isOpen_ball
    (fun i z h => by
      have hh := hC i z h
      rw [norm_iteratedFDeriv_zero] at hh
      rw [mem_ball,dist_zero_right]
      exact hh.trans_lt (lt_add_one _))
  have hs : Smooth b (ball 0 R) := (smoothFixed hχ R).smul
    ((hD.abs isOpen_ball hn).smul (hg.comp hx isOpen_ball isOpen_ball hm) isOpen_ball) isOpen_ball
  constructor
  · intro n
    obtain ⟨D,hD'⟩ := hs.bound n
    refine ⟨max D 0,fun i z _ => ?_⟩
    by_cases h : z ∈ ball (0 : Space d) R
    · exact (hD' i z h).trans (le_max_left _ _)
    rw [((hz i z h).iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact le_max_right _ _
  intro i
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) R)
      ((subset_tsupport _).trans ((hb i).trans ball_subset_closedBall)),hb i⟩
  by_cases h : z ∈ ball (0 : Space d) R
  · exact (hs.diff i).contDiffAt (isOpen_ball.mem_nhds h)
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hz i z h)

private theorem rootBounds {f : Space d → ℝ} {H : Op (Space d)} {C D : ℝ}
    (reg : RegularCenter f) (hh : ∀ x y, ⟪H x,y⟫ = hess f 0 x y)
    (L : Space d ≃L[ℝ] Space d) (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (sq : L.toContinuousLinearMap * L.toContinuousLinearMap = H)
    (hC : ‖iteratedFDeriv ℝ 2 f 0‖ ≤ C) (hD : ‖(hess f 0).inverse‖ ≤ D) :
    ‖L.toContinuousLinearMap‖ ≤ Real.sqrt |C| ∧
    ‖L.symm.toContinuousLinearMap‖ ≤ Real.sqrt |D| := by
  let T := InnerProductSpace.toDual ℝ (Space d)
  have he : ∀ x, T (L (L x)) = hess f 0 x := by
    intro x
    ext y
    change ⟪(L.toContinuousLinearMap * L.toContinuousLinearMap) x,y⟫ = _
    rw [sq,hh]
  constructor
  · apply rootBound hs
    intro x
    have hc : ‖hess f 0‖ ≤ C := by
      rw [← @norm_iteratedFDeriv_zero ℝ _ _ _ _ _ _ _ (hess f) 0,hess,
        norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact hC
    change ‖L (L x)‖ ≤ _
    rw [← T.norm_map (L (L x)),he]
    exact (hess f 0).le_of_opNorm_le hc x
  · apply rootBound
    · intro x y
      change ⟪L.symm x,y⟫ = ⟪x,L.symm y⟫
      simpa using (hs (L.symm x) (L.symm y)).symm
    intro x
    have e := he (L.symm (L.symm x))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at e
    have h := (hess f 0).inverse.le_of_opNorm_le hD (T x)
    rw [T.norm_map,e,← ContinuousLinearMap.comp_apply, normalized_center reg] at h
    exact h

private theorem singleBound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → Space d → F} {r : ℝ} (hr : 0 < r) (h : Subsingleton ι)
    (hs : ∀ i, ContDiffOn ℝ ∞ (g i) (ball 0 r)) : BoundedJets g (ball 0 (r/2)) := by
  intro n
  cases isEmpty_or_nonempty ι with
  | inl hi => exact ⟨0,fun i => isEmptyElim i⟩
  | inr hi =>
    obtain ⟨j⟩ := hi
    have hd : ∀ z ∈ closedBall (0 : Space d) (r/2), ContDiffAt ℝ ∞ (g j) z :=
      fun z hz => (hs j).contDiffAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (half_lt_self hr) hz))
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space d) (r/2)).exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ n (g j))
      (fun z hz => ((hd z hz).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    refine ⟨C,fun i z hz => ?_⟩
    rw [h.elim i j]
    exact hC z (ball_subset_closedBall hz)

set_option maxHeartbeats 4000000 in
theorem localizeLebesgue : ExpectedLebesgueLocalization := by
  intro d I E S φ a c H r t M hr _ f g w hdata hgap hu
  have data := hdata
  simp only [forall_and] at data
  obtain ⟨hS,hφ,ha,hreg,hf,hg,hzero,hh,hpos,hw,hM⟩ := data
  have roots := fun i => root ((hf i).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
    (hzero i) (hh i) (hpos i)
  have reg := fun i => (roots i).1
  choose L hsym hnn hsq using fun i => (roots i).2
  have sub : ball (0 : E) (r/2) ⊆ ball 0 r := ball_subset_ball (half_lt_self hr).le
  have bounds :
      (∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ i z, z ∈ ball (0 : E) (r/2) →
        ‖iteratedFDeriv ℝ n (f i) z‖ ≤ C) ∧ BoundedJets g (ball 0 (r/2)) ∧
        (∃ D : ℝ, ∀ i, ‖(hess (f i) 0).inverse‖ ≤ D) := by
    rcases hu with h|⟨h1,h2,h3⟩
    · refine ⟨fun n _ => singleBound hr h hf n,singleBound hr h hg,?_⟩
      cases isEmpty_or_nonempty I with
      | inl hi => exact ⟨0,fun i => isEmptyElim i⟩
      | inr hi =>
        obtain ⟨j⟩ := hi
        exact ⟨‖(hess (f j) 0).inverse‖,fun i => by rw [h.elim i j]⟩
    refine ⟨fun n hn => ?_,fun n => ?_,h3⟩
    · obtain ⟨C,hC⟩ := h1 n hn
      exact ⟨C,fun i z hz => hC i z (sub hz)⟩
    · obtain ⟨C,hC⟩ := h2 n
      exact ⟨C,fun i z hz => hC i z (sub hz)⟩
  obtain ⟨p,hp,hpr,Y,Z,hY,hQ,hZ,hBY,hBZ⟩ := quadraticFamily (d := d) I φ c (r/2)
    (half_pos hr) (fun i => ⟨(hf i).mono sub,reg i⟩) bounds.1 bounds.2.2
  obtain ⟨C,hC⟩ := bounds.1 2 (by decide)
  obtain ⟨D,hD⟩ := bounds.2.2
  have hL := fun i => rootBounds (reg i) (hh i) (L i) (hsym i) (hsq i)
    (hC i 0 (mem_ball_self (half_pos hr))) (hD i)
  let A := fun i => (L i).toContinuousLinearMap
  let B := fun i => (L i).symm.toContinuousLinearMap
  have sB := Smooth.clm (L := B) (fun i => (hL i).2) 1
  obtain ⟨R,hR,hle,hm⟩ := uniformRadius (A := fun i => ⇑(B i)) zero_lt_one (half_pos hp)
    (fun i => map_zero _) sB.diff (sB.bound 1)
  let X := fun i => Z i ∘ B i
  let U := fun i => A i ∘ Y i
  have sZ : Smooth Z (ball 0 (p/2)) :=
    ⟨fun i y hy => (hZ i y hy).2.2.1.contDiffWithinAt,hBZ⟩
  have sX : Smooth X (ball 0 R) :=
    sZ.comp (Smooth.clm (L := B) (fun i => (hL i).2) R) isOpen_ball isOpen_ball hm
  have mx : ∀ i, MapsTo (X i) (ball 0 R) (ball 0 p) :=
    fun i u h => (hZ i _ (hm i h)).1
  have ux : ∀ i u, u ∈ ball (0 : E) R → U i (X i u) = u := by
    intro i u h
    change L i (Y i (Z i (B i u))) = u
    rw [(hZ i _ (hm i h)).2.1]
    exact (L i).apply_symm_apply _
  have x0 : ∀ i, X i 0 = 0 := by
    intro i
    apply (hY i).2.2 (ball_subset_closedBall (mx i (mem_ball_self hR)))
      (mem_closedBall_self hp.le)
    change Y i (Z i (B i 0)) = _
    rw [(hZ i _ (hm i (mem_ball_self hR))).2.1,map_zero,(hY i).1]
  have ydiff : ∀ i z, z ∈ ball (0 : E) p → ContDiffAt ℝ ∞ (Y i) z :=
    fun i z hz => (hQ i z (ball_subset_closedBall hz)).1
  have xdiff : ∀ i u, u ∈ ball (0 : E) R → ContDiffAt ℝ ∞ (X i) u :=
    fun i u hu => (sX.diff i).contDiffAt (isOpen_ball.mem_nhds hu)
  have jac : ∀ i u, u ∈ ball (0 : E) R →
      (A i).det * (fderiv ℝ (Y i) (X i u)).det * (fderiv ℝ (X i) u).det = 1 :=
    fun i u h => jacobian ((xdiff i u h).differentiableAt (by simp))
      ((ydiff i _ (mx i h)).differentiableAt (by simp))
      ((eventually_mem_set.mpr (isOpen_ball.mem_nhds h)).mono (ux i))
  have phase : ∀ i u, u ∈ ball (0 : E) R → f i (X i u) = f i 0 + ‖u‖^2/2 := by
    intro i u h
    have q : f i (X i u) = f i 0 + (1/2 : ℝ) *
        hess (f i) 0 (Y i (X i u)) (Y i (X i u)) :=
      (hQ i _ (ball_subset_closedBall (mx i h))).2.2
    rw [q,← hh,← hsq]
    have e : L i (Y i (X i u)) = u := ux i u h
    change _ + 1/2 * ⟪L i (L i (Y i (X i u))), Y i (X i u)⟫ = _
    rw [hsym,e,real_inner_self_eq_norm_sq]
    ring
  let χ : ContDiffBump (0 : E) := ⟨R/2/2,R/2,half_pos (half_pos hR),half_lt_self (half_pos hR)⟩
  have hi : χ.rIn < R := χ.rIn_lt_rOut.trans (half_lt_self hR)
  have ht : tsupport ⇑χ ⊆ ball 0 R := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (half_lt_self hR)
  have hχ : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  have su : ∀ i, ContDiffOn ℝ ∞ (U i) (ball 0 p) :=
    fun i z hz => ((A i).contDiff.contDiffAt.comp z (ydiff i z hz)).contDiffWithinAt
  obtain ⟨K,hK⟩ := hBY 1
  have ub : ∃ D : ℝ, ∀ i z, z ∈ ball (0 : E) p → ‖iteratedFDeriv ℝ 1 (U i) z‖ ≤ D :=
    ⟨Real.sqrt |C| * K,fun i z hz =>
      ((A i).norm_iteratedFDeriv_comp_left (ydiff i z hz) (n := 1) (by simp)).trans
        (mul_le_mul (hL i).1 (hK i z (ball_subset_closedBall hz)) (norm_nonneg _) (by positivity))⟩
  have u0 : ∀ i, U i 0 = 0 := fun i => by simp [U,(hY i).1]
  obtain ⟨q,hq,hqp,hmu⟩ := uniformRadius hp χ.rIn_pos u0 su ub
  obtain ⟨ρ,⟨k,hk,gap⟩,hρ,hρq,hρi⟩ := (hgap.and
    (show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < q ∧ x < χ.rIn from
      (show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and ((eventually_lt_nhds hq).filter_mono nhdsWithin_le_nhds |>.and
        ((eventually_lt_nhds χ.rIn_pos).filter_mono nhdsWithin_le_nhds)))).exists
  have small : ∀ i z, z ∈ ball (0 : E) ρ →
      U i z ∈ ball 0 R ∧ X i (U i z) = z ∧ χ (U i z) = 1 := by
    intro i z hz
    have hu := hmu i (ball_subset_ball hρq.le hz)
    have h := ball_subset_ball hi.le hu
    refine ⟨h,?_,χ.one_of_mem_closedBall (ball_subset_closedBall hu)⟩
    apply (hY i).2.2 (ball_subset_closedBall (mx i h))
      (ball_subset_closedBall (ball_subset_ball (hρq.le.trans hqp) hz))
    exact (L i).injective (ux i (U i z) h)
  let b := fun i u => χ u • density (a i) (c i) (X i) u
  have sG : Smooth g (ball 0 (r/2)) := ⟨fun i => (hg i).mono sub,bounds.2.1⟩
  obtain ⟨bj,bs⟩ := cutoff hχ ht sX sG
    (fun i _ hz => ball_subset_ball hpr.le (mx i hz)) (fun i z hz => by
      intro h
      have j := jac i z hz
      rw [h,mul_zero] at j
      exact zero_ne_one j)
  have one : ∀ u ∈ ball (0 : E) ρ, χ u = 1 :=
    fun u hu => χ.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball hρi.le hu))
  refine ⟨R,hR,ρ,hρ,k,hk,Y,X,A,χ,b,hχ,ht,one,bj,fun i => ?_⟩
  have xm : ∀ u ∈ ball (0 : E) R, X i u ∈ ball 0 r :=
    fun _ h => sub (ball_subset_ball hpr.le (mx i h))
  refine ⟨hsym i,hnn i,hsq i,(hY i).1,(hY i).2.1,fun z hz => ?_,x0 i,
    fun u h => ⟨xdiff i u h,xm u h,ux i u h,phase i u h⟩,
    (bs i).1,(bs i).2.1,(bs i).2.2,fun _ => rfl,?_,?_,?_⟩
  · have h := ball_subset_ball (hρq.le.trans hqp) hz
    exact ⟨ydiff i z h,(small i z hz).2.1,(hQ i z (ball_subset_closedBall h)).2.2⟩
  · unfold b
    rw [one _ (mem_ball_self hρ),one_smul]
    exact value (jac i 0 (mem_ball_self hR)) (x0 i) (hY i).2.1 (hsq i)
  · intro ψ hψ n
    have eq : b i =ᶠ[𝓝 0] (fun u => ψ u • density (a i) (c i) (X i) u) := by
      filter_upwards [hψ,ball_mem_nhds (0 : E) hρ] with u hu hz
      simp only [b,one u hz,hu]
    exact (eq.iteratedFDeriv ℝ n).eq_of_nhds
  · apply estimate (hS i) (hφ i) (ha i) (hw i) (hM i) (gap i)
      (fun u => ⟨χ.nonneg,χ.le_one⟩) (small i) _ (bs i).1 (bs i).2.1 (bs i).2.2 (fun _ => rfl)
    intro u h
    refine ⟨xdiff i u h,hreg i _ (xm u h),ux i u h,?_⟩
    simpa only [f,add_zero] using phase i u h

/-- The Borel formulation follows by passing to restricted volume. -/
theorem localize : ExpectedLocalization := by
  intro d I E S φ a c H r t M hr ht f g w hdata hgap hu
  refine localizeLebesgue (d := d) I S φ a c H r t M hr ht (fun i => ?_) hgap hu
  obtain ⟨hS,hφ,ha,hrest⟩ := hdata i
  exact ⟨hS.nullMeasurableSet,
    aemeasurable_restrict_of_measurable_subtype (f := φ i) hS hφ,
    aemeasurable_restrict_of_measurable_subtype (f := a i) hS ha,hrest⟩

end JointExpansions.AN15.Laplace
