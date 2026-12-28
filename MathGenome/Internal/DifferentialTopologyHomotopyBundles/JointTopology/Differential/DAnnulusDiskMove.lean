import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldExtension
import Mathlib.Analysis.InnerProductSpace.Spectrum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusDiskMove
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import Batteries.Tactic.OpenPrivate

namespace JointTopology.AnnulusDiskMove
open SmoothManifolds ModelData HandleData Set Filter Topology Metric
open scoped ContDiff NNReal
noncomputable section
universe u
open private perturb from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def ExtendsIn (U : Set E) (f : E → E) : Prop :=
  ∃ F : E ≃ₜ E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧ F =ᶠ[𝓝 0] f ∧
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ z ∉ K, F z = z

omit [FiniteDimensional ℝ E] in
private theorem cutoffBound {r C ε : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (b : E → ℝ) (g : E → E) (h0 : g 0 = 0)
    (hb : ∀ x, ‖b x‖ ≤ 1) (hz : ∀ x, r ≤ ‖x‖ → b x = 0)
    (hl : ∀ x y, ‖b x - b y‖ ≤ C / r * ‖x-y‖)
    (hg : ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
      ‖g x - g y‖ ≤ ε * ‖x-y‖) (x y : E) :
    ‖b x • g x - b y • g y‖ ≤ (1+C)*ε*‖x-y‖ := by
  have h (x y : E) (hx : x ∈ closedBall (0:E) r) :
      ‖b x • g x - b y • g y‖ ≤ (1+C)*ε*‖x-y‖ := by
    rw [show b x • g x - b y • g y =
      (b x - b y) • g x + b y • (g x - g y) by rw [sub_smul,smul_sub]; abel]
    have h1 : ‖g x‖ ≤ ε * r := by
      have hh := hg x hx 0 (mem_closedBall_self hr.le)
      rw [h0,sub_zero,sub_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by simpa using hx) he)
    have h2 : ‖b y • (g x - g y)‖ ≤ ε * ‖x-y‖ := by
      by_cases hy : y ∈ closedBall (0:E) r
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb y)).trans (hg x hx y hy)
      · rw [hz y (by simp at hy; exact hy.le),zero_smul,norm_zero]
        positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add (mul_le_mul (hl x y) h1 (norm_nonneg _) (by positivity)) h2).trans ?_
    exact le_of_eq (by field_simp; ring)
  by_cases hx : x ∈ closedBall (0:E) r
  · exact h x y hx
  by_cases hy : y ∈ closedBall (0:E) r
  · rw [norm_sub_rev,norm_sub_rev x y]
    exact h y x hy
  rw [hz x (by simp at hx; exact hx.le),hz y (by simp at hy; exact hy.le),
    zero_smul,zero_smul,sub_zero,norm_zero]
  positivity

theorem smallGerm (U : Set E) (hu : U ∈ 𝓝 (0:E)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : E → E), g 0 = 0 →
      (∀ᶠ x in 𝓝 (0:E), ContDiffAt ℝ ∞ g x) →
      ‖fderiv ℝ g 0‖ < δ → ExtendsIn U (fun x => x + g x) := by
  let B : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨C,hC⟩ := (B.contDiff (n := ⊤)).lipschitzWith_of_hasCompactSupport
    B.hasCompactSupport (by simp)
  let δ : ℝ := (1 + (C:ℝ))⁻¹ / 4
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun g h0 hs hD => ?_⟩
  obtain ⟨s,hso,ha⟩ := (hs.self_of_nhds.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (c := ⟨δ,hd.le⟩) (.inr hd)
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp (inter_mem hu (inter_mem hso hs))
  let a := r/2
  have hp : 0 < a := half_pos hr
  have sub := (closedBall_subset_ball (half_lt_self hr)).trans hrb
  let b : E → ℝ := fun x => B (a⁻¹ • x)
  have hz (x : E) (hx : a ≤ ‖x‖) : b x = 0 := by
    apply B.zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_eq_div]
    exact (one_le_div hp).mpr hx
  have hc : ContDiff ℝ ∞ (fun x => b x • g x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x ∈ closedBall (0:E) a
    · exact (B.contDiffAt.comp x (contDiffAt_const.smul contDiffAt_id)).smul (sub h).2.2
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
      simp only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at hy
      rw [hz y hy.le,zero_smul]
  have hg : ∀ x ∈ closedBall (0:E) a, ∀ y ∈ closedBall (0:E) a,
      ‖g x - g y‖ ≤ (δ+δ) * ‖x-y‖ := by
    intro x hx y hy
    have h := ha x (sub hx).2.1 y (sub hy).2.1
    rw [add_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h
      (((fderiv ℝ g 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right hD.le (norm_nonneg _))))
  let L : ℝ≥0 := ⟨(1+(C:ℝ))*(δ+δ),by positivity⟩
  have hl : LipschitzWith L (fun x => b x • g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    refine cutoffBound hp C.coe_nonneg (by positivity : 0 ≤ δ+δ) b g h0
      (fun z => ?_) hz (fun z w => ?_) hg x y
    · rw [Real.norm_eq_abs,abs_of_nonneg B.nonneg]
      exact B.le_one
    · have h := hC.dist_le_mul (a⁻¹ • z) (a⁻¹ • w)
      rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs (a⁻¹),abs_inv,
        abs_of_pos hp,← mul_assoc,← div_eq_mul_inv] at h
      exact h
  have hL : L < 1 := by
    change (1+(C:ℝ))*(δ+δ) < (1:ℝ)
    unfold δ
    have h : 0 < 1+(C:ℝ) := by positivity
    field_simp
    norm_num
  obtain ⟨F,hF,hG,hEq⟩ := perturb hc hl hL
  refine ⟨F,hF,hG,?_,closedBall 0 a,isCompact_closedBall _ _,fun _ h => (sub h).1,?_⟩
  · have ht : Tendsto (fun x : E => a⁻¹ • x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul a⁻¹ (T := E)).tendsto (0:E)
    filter_upwards [ht.eventually B.eventuallyEq_one] with x hx
    change b x = 1 at hx
    rw [hEq,hx,one_smul]
  · intro x hx
    simp only [mem_closedBall,dist_zero_right,not_le] at hx
    rw [hEq,hz x hx.le,zero_smul,add_zero]

def CarriesGerm (U : Set E) (f g : E → E) : Prop :=
  ∃ F : E ≃ₜ E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧ (F ∘ f) =ᶠ[𝓝 0] g ∧
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ z ∉ K, F z = z

omit [FiniteDimensional ℝ E] in
theorem CarriesGerm.trans {U : Set E} {f g h : E → E}
    (a : CarriesGerm U f g) (b : CarriesGerm U g h) : CarriesGerm U f h := by
  obtain ⟨F,hF,hi,e,K,hK,s,m⟩ := a
  obtain ⟨G,hG,hj,d,L,hL,t,n⟩ := b
  refine ⟨F.trans G,hG.comp hF,hi.comp hj,?_,K ∪ L,hK.union hL,union_subset s t,?_⟩
  · filter_upwards [e,d] with x hx hy
    exact (congrArg G hx).trans hy
  · intro x hx
    exact (congrArg G (m x (fun h => hx (.inl h)))).trans (n x (fun h => hx (.inr h)))

omit [FiniteDimensional ℝ E] in
theorem CarriesGerm.symm {U : Set E} {f g : E → E}
    (a : CarriesGerm U f g) : CarriesGerm U g f := by
  obtain ⟨F,hF,hi,e,K,hK,s,m⟩ := a
  refine ⟨F.symm,hi,hF,?_,K,hK,s,fun x hx => F.symm_apply_eq.mpr (m x hx).symm⟩
  filter_upwards [e] with x hx
  exact F.symm_apply_eq.mpr hx.symm

theorem nearbyDerivative {U : Set E} (hu : U ∈ 𝓝 (0:E)) (A : E →L[ℝ] E)
    (ha : Function.Injective A) :
    ∀ᶠ D in 𝓝 A, ∀ g : E → E, g 0 = 0 → (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x) →
      HasFDerivAt g D 0 → CarriesGerm U A g := by
  let L := (LinearEquiv.ofBijective A.toLinearMap
    ⟨ha, LinearMap.injective_iff_surjective.mp ha⟩).toContinuousLinearEquiv
  let B := L.symm.toContinuousLinearMap
  have inv (x : E) : B (A x) = x := L.symm_apply_apply x
  obtain ⟨δ,hδ,h⟩ := smallGerm U hu
  have hc : Continuous (fun D : E →L[ℝ] E => ‖(D-A).comp B‖) :=
    (((ContinuousLinearMap.compL ℝ E E E).flip B).continuous.comp
      (continuous_id.sub continuous_const)).norm
  filter_upwards [hc.continuousAt (x := A) |>.eventually
    (gt_mem_nhds (show ‖(A-A).comp B‖ < δ by simpa))] with D hD
  intro g hg hs hd
  let q := (g - ⇑A) ∘ B
  have hb : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
  have hq : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x := by
    filter_upwards [hb.eventually hs] with x hx
    exact (hx.sub A.contDiff.contDiffAt).comp x B.contDiff.contDiffAt
  have dq : HasFDerivAt q ((D-A).comp B) 0 :=
    ((show HasFDerivAt g D (B 0) by rwa [map_zero]).sub A.hasFDerivAt).comp 0 B.hasFDerivAt
  obtain ⟨F,hF,hi,e,K,hK,s,m⟩ := h q (by simp [q,hg]) hq (by rw [dq.fderiv]; exact hD)
  refine ⟨F,hF,hi,?_,K,hK,s,m⟩
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
  filter_upwards [ht.eventually e] with x hx
  change F (A x) = A x + q (A x) at hx
  simpa [q,inv] using hx

theorem germAlongPath {U : Set E} (hu : U ∈ 𝓝 (0:E))
    (A : ℝ → E →L[ℝ] E) (hc : Continuous A)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (A t)) :
    CarriesGerm U (A 0) (A 1) := by
  refine isPreconnected_Icc.induction₂ (fun x y => CarriesGerm U (A x) (A y))
    ?_ (fun _ _ _ _ _ _ => CarriesGerm.trans) (fun _ _ _ _ => CarriesGerm.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro x hx
  filter_upwards [(hc.continuousAt.eventually
    (nearbyDerivative hu _ (ha x hx))).filter_mono nhdsWithin_le_nhds] with y hy
  exact hy (A y) (map_zero _) (Eventually.of_forall fun _ => (A y).contDiff.contDiffAt)
    (A y).hasFDerivAt

theorem extendGerm {U : Set E} (hu : U ∈ 𝓝 (0:E))
    (A : ℝ → E →L[ℝ] E) (hc : Continuous A)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (A t))
    (h0 : A 0 = ContinuousLinearMap.id ℝ E)
    (g : E → E) (hg : g 0 = 0) (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x)
    (hd : HasFDerivAt g (A 1) 0) : ExtendsIn U g := by
  have H := (germAlongPath hu A hc ha).trans
    ((nearbyDerivative hu _ (ha 1 (right_mem_Icc.mpr zero_le_one))).self_of_nhds g hg hs hd)
  rw [h0] at H
  exact H
end
open scoped RealInnerProductSpace
open Module
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem positiveAxes (A : E →L[ℝ] E) (ha : Function.Injective A) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (c : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E),
      ∀ i, ∃ r : ℝ, 0 < r ∧ A (Q (c i)) = r • c i := by
  let T := A.toLinearMap
  have ht := T.isSymmetric_adjoint_comp_self
  let b := ht.eigenvectorBasis rfl
  have hp (i) : 0 < ‖A (b i)‖ :=
    norm_pos_iff.mpr (fun h => b.orthonormal.ne_zero i (ha (h.trans (map_zero A).symm)))
  let v := fun i => ‖A (b i)‖⁻¹ • A (b i)
  have hv : Orthonormal ℝ v := by
    constructor
    · intro i
      simp only [v,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (hp i),
        inv_mul_cancel₀ (hp i).ne']
    · intro i j hij
      have h : inner ℝ (A (b i)) (A (b j)) = 0 := by
        change inner ℝ (T (b i)) (T (b j)) = 0
        rw [← LinearMap.adjoint_inner_left]
        change inner ℝ ((LinearMap.adjoint T ∘ₗ T) (b i)) (b j) = 0
        rw [ht.apply_eigenvectorBasis rfl i,inner_smul_left,b.inner_eq_zero hij,mul_zero]
      simp [v,inner_smul_left,inner_smul_right,h]
  let c := OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨c.equiv b (Equiv.refl _),c,fun i => ⟨_,hp i,?_⟩⟩
  rw [OrthonormalBasis.equiv_apply_basis,Equiv.refl_apply]
  have he : c i = v i := by simp [c]
  rw [he]
  exact (smul_inv_smul₀ (hp i).ne' _).symm

theorem orthogonalGerm {U : Set E} (hu : U ∈ 𝓝 (0:E))
    (g : E → E) (hg : g 0 = 0) (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x)
    (hi : Function.Injective (fderiv ℝ g 0)) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ExtendsIn U (g ∘ Q) := by
  let A := fderiv ℝ g 0
  obtain ⟨Q,c,hc⟩ := positiveAxes A hi
  let B := Q.toContinuousLinearEquiv.toContinuousLinearMap
  let P := fun t : ℝ => (1-t) • ContinuousLinearMap.id ℝ E + t • A.comp B
  have inj (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Function.Injective (P t) := by
    change Function.Injective (P t).toLinearMap
    rw [LinearMap.injective_iff_surjective,← LinearMap.range_eq_top,eq_top_iff,
      ← c.toBasis.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨r,hr,he⟩ := hc i
    have hp : 0 < 1-t+t*r := by
      rcases ht.1.eq_or_lt with e|h
      · simp [← e]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hr)
    refine ⟨(1-t+t*r)⁻¹ • c i,?_⟩
    change P t ((1-t+t*r)⁻¹ • c i) = c i
    rw [map_smul]
    change (1-t+t*r)⁻¹ • ((1-t) • c i + t • A (Q (c i))) = c i
    rw [he,smul_smul,← add_smul,inv_smul_smul₀ hp.ne']
  refine ⟨Q,extendGerm hu P (by unfold P; fun_prop) inj (by simp [P])
    _ (by simp [hg]) ?_ ?_⟩
  · have ht : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
    filter_upwards [ht.eventually hs] with x hx
    exact hx.comp x B.contDiff.contDiffAt
  · rw [show P 1 = A.comp B by simp [P]]
    have hd : HasFDerivAt g A (B 0) := by
      rw [map_zero]
      exact (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact hd.comp 0 B.hasFDerivAt
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def Scales (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (R a b : ℝ) : Prop :=
  ∃ F : E ≃ₜ E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
    (∀ x : E, ‖x‖ ≤ 1 → F (a • x) = b • x) ∧ ∀ x : E, R ≤ ‖x‖ → F x = x

theorem scalesDisk (R : ℝ) (hr : 1 < R) {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) 1) : Scales E R a b := by
  refine isPreconnected_Ioc.induction₂ (Scales E R) ?_ ?_ ?_ ha hb
  · intro t ht
    let B : ContDiffBump (0:E) := ⟨1,R,zero_lt_one,hr⟩
    let g := fun x : E => B x • x
    have hg : ContDiff ℝ ∞ g := B.contDiff.smul contDiff_id
    have hk : HasCompactSupport g := B.hasCompactSupport.smul_right
    obtain ⟨C,hC⟩ := hg.lipschitzWith_of_hasCompactSupport hk (by simp)
    let k := fun y : ℝ => y / t - 1
    have hct : Continuous (fun y => ‖k y‖₊ * C) := by unfold k; fun_prop
    filter_upwards [(hct.continuousAt (x := t) |>.eventually
      (gt_mem_nhds (show ‖k t‖₊ * C < 1 by simp [k,div_self ht.1.ne']))).filter_mono
        nhdsWithin_le_nhds] with y hy
    have hl : LipschitzWith (‖k y‖₊ * C) (fun x => k y • g x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x z
      rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm (g x) (g z),NNReal.coe_mul,coe_nnnorm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x z) (norm_nonneg _)
    obtain ⟨F,hF,hG,h⟩ := perturb (contDiff_const.smul hg) hl hy
    refine ⟨F,hF,hG,fun x hx => ?_,fun x hx => ?_⟩
    · have h1 : B (t • x) = 1 := by
        apply B.one_of_mem_closedBall
        rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
        exact (mul_le_of_le_one_right ht.1.le hx).trans ht.2
      rw [h]
      change t • x + k y • g (t • x) = y • x
      rw [show g (t • x) = t • x by simp [g,h1],smul_smul,← add_smul]
      congr 1
      try unfold k
      field_simp [ht.1.ne']
      ring
    · have h0 : B x = 0 := B.zero_of_le_dist (by rwa [dist_zero_right])
      simp [h,g,h0]
  · rintro x y z _ _ _ ⟨F,hF,hi,e,m⟩ ⟨G,hG,hj,d,n⟩
    refine ⟨F.trans G,hG.comp hF,hi.comp hj,fun p hp => ?_,fun p hp => ?_⟩
    · exact (congrArg G (e p hp)).trans (d p hp)
    · exact (congrArg G (m p hp)).trans (n p hp)
  · rintro x y _ _ ⟨F,hF,hi,e,m⟩
    exact ⟨F.symm,hi,hF,fun p hp => F.symm_apply_eq.mpr (e p hp).symm,
      fun p hp => F.symm_apply_eq.mpr (m p hp).symm⟩
end

section
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}

theorem compose {f g : X → X} (hf : IsDiffeomorphism S S f)
    (hg : IsDiffeomorphism S S g) : IsDiffeomorphism S S (g ∘ f) := by
  obtain ⟨h,a,ha,al,ar⟩ := hf
  obtain ⟨j,b,hb,bl,br⟩ := hg
  have c := manifoldContDiff_comp (⊤ : ℕ∞) S.smoothStructure.val S.smoothStructure.val
    S.smoothStructure.val S.smoothStructure.property.1.1
  refine ⟨c f g h j,a ∘ b,c b a hb ha,bl.comp al,fun x => ?_⟩
  simp only [Function.comp_apply,ar (b x),br x]

theorem alignCenters [ConnectedSpace X] (hs : IsBoundaryless S)
    (p q : Fin 2 → X) (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ f, IsDiffeomorphism S S f ∧ ∀ i, f (p i) = q i := by
  obtain ⟨f,hf,e,_⟩ := MovePoints.finiteMotion S hs le_rfl ∅ finite_empty
    (p 0) (by simp) (q 0) (by simp)
  have hi := hf.2.choose_spec.2.1.injective
  have h1 : f (p 1) ∉ ({q 0} : Set X) := by
    rw [← e]
    exact fun h => one_ne_zero (hp (hi h))
  obtain ⟨g,hg,d,K,_,s,m⟩ := MovePoints.finiteMotion S hs le_rfl _ (finite_singleton (q 0))
    _ h1 (q 1) (fun h => one_ne_zero (hq h))
  refine ⟨g ∘ f,compose hf hg,fun i => ?_⟩
  fin_cases i
  · exact (congrArg g e).trans (m _ (fun h => s h rfl))
  · exact d
end

section
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}

abbrev Plane := V 2

/-- A coordinate disk with room to extend across its rim. -/
structure Room (S : Manifold 2 k X) where
  p : OpenPartialHomeomorph Plane X
  R : ℝ
  large : 1 < R
  inside : closedBall 0 R ⊆ p.source
  lift : ∀ F : Plane ≃ₜ Plane, ContDiff ℝ ∞ F → ContDiff ℝ ∞ F.symm →
    (∀ x, R ≤ ‖x‖ → F x = x) →
    ∃ f, IsDiffeomorphism S S f ∧ (∀ x ∈ p.source, f (p x) = p (F x)) ∧
      ∀ y ∉ p.target, f y = y

def Room.disk (c : Room S) (r : ℝ) : Set X :=
  (fun x : Plane => c.p (r • x)) '' closedBall 0 1

theorem Room.zero (c : Room S) : (0:Plane) ∈ c.p.source :=
  c.inside (mem_closedBall_self (zero_le_one.trans c.large.le))

theorem Room.shrink (c : Room S) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ f, IsDiffeomorphism S S f ∧ f '' c.disk 1 = c.disk r ∧
      ∀ y ∉ c.p.target, f y = y := by
  obtain ⟨F,hF,hG,e,m⟩ := scalesDisk (E := Plane) c.R c.large
    (right_mem_Ioc.mpr zero_lt_one) hr
  obtain ⟨f,hf,h,l⟩ := c.lift F hF hG m
  refine ⟨f,hf,?_,l⟩
  rw [disk,disk,image_image]
  apply image_congr
  intro x hx
  rw [h _ (by rw [one_smul]; exact c.inside (closedBall_subset_closedBall c.large.le hx)),
    e x (by simpa using hx)]

end

section
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}

theorem Room.subset (c : Room S) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    c.disk r ⊆ c.p.target := by
  rintro _ ⟨x,hx,rfl⟩
  apply c.p.map_source
  apply c.inside
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
  exact (mul_le_of_le_one_right hr.1.le (by simpa using hx)).trans (hr.2.trans c.large.le)

def Transition (c d : Room S) (f : X → X) : Prop :=
  let g := d.p.symm ∘ f ∘ c.p
  (∀ᶠ x in 𝓝 (0:Plane), ContDiffAt ℝ ∞ g x) ∧ Function.Injective (fderiv ℝ g 0)

theorem Room.compare (c d : Room S) {f : X → X}
    (hf : IsDiffeomorphism S S f) (he : f (c.p 0) = d.p 0) (ht : Transition c d f) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ h, IsDiffeomorphism S S h ∧
      h '' d.disk r = f '' c.disk r ∧ ∀ y ∉ d.p.target, h y = y := by
  let g := d.p.symm ∘ f ∘ c.p
  have hg : g 0 = 0 := by simp only [g,Function.comp_apply,he,d.p.left_inv d.zero]
  obtain ⟨Q,F,hF,hG,eq,K,_,s,m⟩ := orthogonalGerm
    (ball_mem_nhds (0:Plane) (zero_lt_one.trans d.large)) g hg ht.1 ht.2
  obtain ⟨h,hh,hhp,fixh⟩ := d.lift F hF hG (fun x hx => m x
    (fun hk => (not_lt.mpr hx) (by simpa using s hk)))
  have H : ContinuousAt (f ∘ c.p ∘ Q) 0 := by
    apply (hf.1 _).1.comp
    exact (c.p.continuousAt (by simpa using c.zero : Q 0 ∈ c.p.source)).comp
      Q.continuous.continuousAt
  have mem : (f ∘ c.p ∘ Q) 0 ∈ d.p.target := by
    simpa [he] using d.p.map_source d.zero
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem eq (inter_mem (d.p.open_source.mem_nhds d.zero)
      (H.preimage_mem_nhds (d.p.open_target.mem_nhds mem))))
  let r := min (a/2) 1
  have hr : 0 < r := lt_min (half_pos ha) zero_lt_one
  refine ⟨r,⟨hr,min_le_right _ _⟩,h,hh,?_,fixh⟩
  have key (x : Plane) (hx : x ∈ closedBall (0:Plane) 1) :
      h (d.p (r • x)) = f (c.p (r • Q x)) := by
    have h1 : r • x ∈ ball (0:Plane) a := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (by simpa using hx)).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self ha))
    obtain ⟨e,hx',hy⟩ := sub h1
    change F (r • x) = d.p.symm (f (c.p (Q (r • x)))) at e
    change f (c.p (Q (r • x))) ∈ d.p.target at hy
    rw [hhp _ hx',e,d.p.right_inv hy,map_smul]
  rw [disk,disk,image_image,image_image]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨Q x,by simpa using hx,(key x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨Q.symm x,by simpa using hx,?_⟩
    simpa only [Q.apply_symm_apply] using key (Q.symm x) (by simpa using hx)
end

section
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}

def Separate (c : Fin 2 → Room S) : Prop :=
  Pairwise (fun i j => Disjoint (c i).p.target (c j).p.target)

theorem combine {c : Fin 2 → Room S} (hs : Separate c) (F : Fin 2 → X → X)
    (hf : ∀ i, IsDiffeomorphism S S (F i))
    (fixF : ∀ i y, y ∉ (c i).p.target → F i y = y) :
    ∃ f, IsDiffeomorphism S S f ∧ ∀ i, f '' (c i).disk 1 = F i '' (c i).disk 1 := by
  have stay (i) (x) (hx : x ∈ (c i).disk 1) : F i x ∈ (c i).p.target := by
    by_contra h
    have e := (hf i).2.choose_spec.2.1.injective (fixF i _ h)
    exact h (e.symm ▸ (c i).subset (right_mem_Ioc.mpr zero_lt_one) hx)
  refine ⟨F 1 ∘ F 0,compose (hf 0) (hf 1),fun i => image_congr ?_⟩
  intro x hx
  fin_cases i
  · exact fixF 1 _ (Set.disjoint_left.mp (hs zero_ne_one) (stay 0 x hx))
  · exact congrArg (F 1) (fixF 0 x (Set.disjoint_left.mp (hs one_ne_zero)
      ((c 1).subset (right_mem_Ioc.mpr zero_lt_one) hx)))

theorem moveRooms [ConnectedSpace X] (hb : IsBoundaryless S)
    (c d : Fin 2 → Room S) (hc : Separate c) (hd : Separate d)
    (ht : ∀ f, IsDiffeomorphism S S f → ∀ i, f ((c i).p 0) = (d i).p 0 →
      Transition (c i) (d i) f) :
    ∃ F, IsDiffeomorphism S S F ∧ F '' (⋃ i, (c i).disk 1) = ⋃ i, (d i).disk 1 := by
  have inj (p : Fin 2 → Room S) (h : Separate p) :
      Function.Injective (fun i => (p i).p 0) := by
    intro i j e
    by_contra ne
    exact Set.disjoint_left.mp (h ne) ((p i).p.map_source (p i).zero)
      (by change (p i).p 0 = (p j).p 0 at e; rw [e]; exact (p j).p.map_source (p j).zero)
  obtain ⟨f,hf,e⟩ := alignCenters hb _ _ (inj c hc) (inj d hd)
  choose r hr H hH eq fixH using fun i => (c i).compare (d i) hf (e i) (ht f hf i (e i))
  choose A hA ea ma using fun i => (c i).shrink (hr i)
  choose B hB eb mb using fun i => (d i).shrink (hr i)
  obtain ⟨a,ha,aa⟩ := combine hc A hA ma
  obtain ⟨b,hb',bb⟩ := combine hd (fun i => H i ∘ B i)
    (fun i => compose (hB i) (hH i))
    (fun i y hy => (congrArg (H i) (mb i y hy)).trans (fixH i y hy))
  obtain ⟨j,g,hg,gl,gr⟩ := hb'
  refine ⟨g ∘ f ∘ a,compose (compose ha hf) ⟨hg,b,j,gr,gl⟩,?_⟩
  rw [image_iUnion]
  apply iUnion_congr
  intro i
  have be := bb i
  rw [image_comp,eb i,eq i] at be
  rw [image_comp,image_comp,aa i,ea i,← be,← image_comp,
    show g ∘ b = id from funext gl,image_id]
end
end
section
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}

/-- Coordinate regularity on both sides, expressed using ambient extensions. -/
def Regular (S : Manifold 2 k X) (p : OpenPartialHomeomorph Plane X) : Prop :=
  ∀ z ∈ p.source, ∀ c ∈ S.smoothStructure.val, p z ∈ c.source →
    (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun t => (c (p t)).val) w) ∧
    ∃ U : Set (ModelData.Euclidean 2), IsOpen U ∧ (c (p z)).val ∈ U ∧
      ∃ G : ModelData.Euclidean 2 → Plane, ContDiffOn ℝ ∞ G U ∧
        (fun y => G (c y).val) =ᶠ[𝓝 (p z)] p.symm

theorem transitionSmooth {c d : Room S} (hc : Regular S c.p) (hd : Regular S d.p)
    {f : X → X} (hf : IsSmooth S S f) {z : Plane}
    (hz : z ∈ c.p.source) (hy : f (c.p z) ∈ d.p.target) :
    ContDiffAt ℝ ∞ (d.p.symm ∘ f ∘ c.p) z := by
  obtain ⟨a,ha,ax⟩ := S.smoothStructure.property.1.1 (c.p z)
  obtain ⟨b,hb,by'⟩ := S.smoothStructure.property.1.1 (f (c.p z))
  have dc := (hc z hz a ha ax).1.self_of_nhds
  obtain ⟨U,o,u,F,hF,e⟩ := (hf _).2 a ha b hb ax by'
  have dg := (hd _ (d.p.map_target hy) b hb (by rwa [d.p.right_inv hy])).2
  rw [d.p.right_inv hy] at dg
  obtain ⟨V,o',v,G,hG,e'⟩ := dg
  have eq : F (a (c.p z)).val = (b (f (c.p z))).val := e.self_of_nhds
  have H := (hG.contDiffAt (o'.mem_nhds (eq.symm ▸ v : F (a (c.p z)).val ∈ V))).comp z
    (show ContDiffAt ℝ ∞ (F ∘ (fun t => (a (c.p t)).val)) z from
      (hF.contDiffAt (o.mem_nhds u)).comp z dc)
  apply H.congr_of_eventuallyEq
  filter_upwards [(c.p.continuousAt hz).eventually e,
    (c.p.continuousAt hz).eventually ((hf _).1.eventually e')] with w hw hw'
  exact (hw'.symm.trans (congrArg G hw.symm))

theorem regularTransition {c d : Room S} (hc : Regular S c.p) (hd : Regular S d.p)
    {f : X → X} (hf : IsDiffeomorphism S S f) (he : f (c.p 0) = d.p 0) :
    Transition c d f := by
  obtain ⟨hf,g,hg,gl,gr⟩ := hf
  let A := d.p.symm ∘ f ∘ c.p
  let B := c.p.symm ∘ g ∘ d.p
  have hy : f (c.p 0) ∈ d.p.target := he.symm ▸ d.p.map_source d.zero
  have h : ∀ᶠ w in 𝓝 (0:Plane), w ∈ c.p.source ∧ f (c.p w) ∈ d.p.target :=
    (c.p.open_source.eventually_mem c.zero).and
      ((c.p.continuousAt c.zero).eventually ((hf _).1.eventually (d.p.open_target.eventually_mem hy)))
  have da : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ A w :=
    h.mono fun _ hw => transitionSmooth hc hd hf hw.1 hw.2
  have db : ContDiffAt ℝ ∞ B (A 0) := by
    apply transitionSmooth hd hc hg (d.p.map_target hy)
    simp only [d.p.right_inv hy,gl _,c.p.map_source c.zero]
  have e : B ∘ A =ᶠ[𝓝 0] id := by
    filter_upwards [h] with w hw
    simp only [B,A,Function.comp_apply,d.p.right_inv hw.2,gl _,c.p.left_inv hw.1,id_eq]
  have D := (db.differentiableAt (by simp)).hasFDerivAt.comp 0
    (da.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have eq := (D.congr_of_eventuallyEq e.symm).unique (hasFDerivAt_id _)
  refine ⟨da,fun x y hxy => ?_⟩
  have E := congrArg (fderiv ℝ B (A 0)) hxy
  change ((fderiv ℝ B (A 0)).comp (fderiv ℝ A 0)) x =
    ((fderiv ℝ B (A 0)).comp (fderiv ℝ A 0)) y at E
  rw [eq] at E
  exact E
end
section
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}

private theorem localLift {p : OpenPartialHomeomorph Plane X} (hp : Regular S p)
    (F : Plane ≃ₜ Plane) (hF : ContDiff ℝ ∞ F)
    {f : X → X} (eq : ∀ x ∈ p.target, f x = p (F (p.symm x)))
    (x : X) (hx : x ∈ p.target) (hm : F (p.symm x) ∈ p.source) :
    MapData.ManifoldContDiffAt ⊤ S.smoothStructure.val S.smoothStructure.val f x := by
  constructor
  · apply ((p.continuousAt hm).comp (f := F ∘ p.symm)
      (F.continuous.continuousAt.comp (f := p.symm) (p.symm.continuousAt hx))).congr
    exact (p.open_target.eventually_mem hx).mono fun y hy => (eq y hy).symm
  intro a ha b hb ax bx
  have inv := (hp _ (p.map_target hx) a ha (by rwa [p.right_inv hx])).2
  rw [p.right_inv hx] at inv
  obtain ⟨U,o,u,G,hG,e⟩ := inv
  rw [eq x hx] at bx
  have d := (hp _ hm b hb bx).1
  have E : G (a x).val = p.symm x := e.self_of_nhds
  have c : ContinuousAt (F ∘ G) (a x).val :=
    F.continuous.continuousAt.comp (hG.continuousOn.continuousAt (o.mem_nhds u))
  rw [← E] at d
  obtain ⟨V,sub,vo,v⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds u) (c.eventually d))
  refine ⟨V,vo,v,(fun z => (b (p z)).val) ∘ F ∘ G,?_,?_⟩
  · intro z hz
    have hh : ContDiffAt ℝ ∞ (fun t => (b (p t)).val) ((F ∘ G) z) := (sub hz).2
    exact (hh.comp z (hF.contDiffAt.comp z
      (hG.contDiffAt (o.mem_nhds (sub hz).1)))).contDiffWithinAt
  · filter_upwards [e,p.open_target.eventually_mem hx] with y hy hy'
    simp only [Function.comp_apply,eq y hy',show G (a y).val = p.symm y from hy]

theorem roomOfRegular {p : OpenPartialHomeomorph Plane X} (hp : Regular S p)
    {R : ℝ} (hr : 1 < R) (hs : closedBall 0 R ⊆ p.source) :
    ∃ c : Room S, c.p = p := by
  classical
  let := S.topologicalManifold.hausdorff
  refine ⟨⟨p,R,hr,hs,?_⟩,rfl⟩
  intro F hF hG m
  let lift := fun (A : Plane ≃ₜ Plane) (x : X) =>
    if x ∈ p.target then p (A (p.symm x)) else x
  let K := p '' closedBall 0 R
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (p.continuousOn.mono hs)
  have aux (A : Plane ≃ₜ Plane) (h : ContDiff ℝ ∞ A) (fixA : ∀ x, R ≤ ‖x‖ → A x = x) :
      IsSmooth S S (lift A) ∧ Function.LeftInverse (lift A.symm) (lift A) := by
    have mem (z : Plane) (hz : z ∈ p.source) : A z ∈ p.source := by
      by_contra hn
      have hn' : R ≤ ‖A z‖ := le_of_not_ge fun h => hn (hs (by simpa using h))
      exact hn ((A.injective (fixA _ hn')).symm ▸ hz)
    constructor
    · intro x
      by_cases hx : x ∈ p.target
      · exact localLift hp A h (fun _ hy => ite_eq_left hy) x hx (mem _ (p.map_target hx))
      have hn : x ∉ K := by
        rintro ⟨z,hz,rfl⟩
        exact hx (p.map_source (hs hz))
      apply manifoldContDiffAt_congr (manifoldContDiff_id _ _ S.smoothStructure.property.1 x)
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn] with y hy
      by_cases ht : y ∈ p.target
      · have h1 : R ≤ ‖p.symm y‖ := le_of_not_ge fun hh =>
          hy ⟨_,by simpa using hh,p.right_inv ht⟩
        simp [lift,ht,fixA _ h1,p.right_inv ht]
      · simp [lift,ht]
    · intro x
      by_cases hx : x ∈ p.target
      · have hz := mem _ (p.map_target hx)
        simp only [lift,ite_eq_left hx,ite_eq_left (p.map_source hz),p.left_inv hz,
          A.symm_apply_apply,p.right_inv hx]
      · simp [lift,hx]
  obtain ⟨a,b⟩ := aux F hF m
  obtain ⟨c,d⟩ := aux F.symm hG (fun x hx => F.symm_apply_eq.mpr (m x hx).symm)
  exact ⟨lift F,⟨a,lift F.symm,c,b,d⟩,fun x hx => by simp [lift,p.map_source hx,p.left_inv hx],
    fun x hx => ite_eq_right hx⟩
end
end JointTopology.AnnulusDiskMove

namespace JointTopology.AnnulusDiskMove
open SmoothManifolds ModelData HandleData Set Filter Topology Metric
open scoped ContDiff
noncomputable section
universe u
variable {X : Type u} [TopologicalSpace X] {k : ModelKind} {S : Manifold 2 k X}
abbrev Vec := ModelData.Euclidean 2
abbrev coord := EuclideanSpace.equiv (Fin 2) ℝ

def Good (E : Manifold 2 .euclidean X) (G : X → Plane) (x : X) : Prop :=
  ∃ c ∈ E.smoothStructure.val, x ∈ c.source ∧
    ∃ H : Vec → Plane, (∀ᶠ z in 𝓝 (c x).val, ContDiffAt ℝ ∞ H z) ∧
      (fderiv ℝ H (c x).val).IsInvertible ∧
      (fun y => H (c y).val) =ᶠ[𝓝 x] G

theorem goodOpen {E : Manifold 2 .euclidean X} {G : X → Plane} :
    IsOpen {x | Good E G x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨c,hc,hx,H,d,i,e⟩
  have C := continuousAt_subtype_val.comp (c.continuousAt hx)
  have T := d.self_of_nhds.continuousAt_fderiv (by simp)
  filter_upwards [c.open_source.eventually_mem hx,C.eventually d.eventually_nhds,
    C.eventually (T.eventually i.eventually_nhds),e.eventuallyEq_nhds] with y hy a b l
  exact ⟨c,hc,hy,H,a,b,l⟩

theorem Good.localChart {E : Manifold 2 .euclidean X} {G : X → Plane} {x : X}
    (h : Good E G x) :
    ∃ p : OpenPartialHomeomorph X Plane, x ∈ p.source ∧ p =ᶠ[𝓝 x] G := by
  obtain ⟨c,hc,hx,H,d,⟨L,hl⟩,e⟩ := h
  have dh : HasFDerivAt H (L : Vec →L[ℝ] Plane) (c x).val := by
    rw [hl]
    exact (d.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let p := d.self_of_nhds.toOpenPartialHomeomorph H dh (by simp)
  exact ⟨(MovePoints.chartE c).trans p,⟨⟨hx,trivial⟩,
    d.self_of_nhds.mem_toOpenPartialHomeomorph_source dh (by simp)⟩,e⟩

theorem chartAroundCompact [Nonempty X] {E : Manifold 2 .euclidean X} {G : X → Plane}
    {K U : Set X} (hK : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U)
    (hc : Continuous G) (hi : InjOn G K) (hg : ∀ x ∈ K, Good E G x) :
    ∃ p : OpenPartialHomeomorph X Plane, (⇑p) = G ∧ K ⊆ p.source ∧ p.source ⊆ U ∧
      ∀ x ∈ p.source, Good E G x := by
  let W : Set (X × X) := {z | G z.1 = G z.2 → z.1 = z.2}
  have sub : K ×ˢ K ⊆ interior W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : G x = G y
    · have hxy : x = y := hi hx hy he
      subst y
      obtain ⟨p,hp,e⟩ := (hg x hx).localChart
      have m := inter_mem (p.open_source.mem_nhds hp) e
      rw [nhds_prod_eq]
      exact mem_of_superset (prod_mem_prod m m) fun z hz h =>
        p.injOn hz.1.1 hz.2.1 (hz.1.2.trans (h.trans hz.2.2.symm))
    · exact mem_of_superset ((isClosed_eq (hc.comp continuous_fst)
        (hc.comp continuous_snd)).isOpen_compl.mem_nhds he) fun _ hn e => (hn e).elim
  obtain ⟨A,B,oa,ob,sa,sb,s⟩ := generalized_tube_lemma hK hK isOpen_interior sub
  let V := (A ∩ B) ∩ (U ∩ {x | Good E G x})
  have ov : IsOpen V := (oa.inter ob).inter (ho.inter goodOpen)
  have iv : InjOn G V := fun x hx y hy => interior_subset (s (show (x,y) ∈ A ×ˢ B from
    ⟨hx.1.1,hy.1.2⟩))
  have op : IsOpenMap (V.domRestrict G) := by
    apply IsOpenMap.of_nhds_le
    intro x
    obtain ⟨p,hp,e⟩ := Good.localChart x.property.2.2
    change 𝓝 (G x.val) ≤ Filter.map (G ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map,ov.isOpenEmbedding_subtypeVal.map_nhds_eq,← Filter.map_congr e,
      p.map_nhds_eq hp,e.self_of_nhds]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (iv.toPartialEquiv G V)
    hc.continuousOn op ov,rfl,fun x hx => ⟨⟨sa hx,sb hx⟩,hu hx,hg x hx⟩,
    fun _ hx => hx.2.1,fun _ hx => hx.2.2⟩

def SmoothPlane (S : Manifold 2 k X) (G : X → Plane) : Prop :=
  ∀ x, MapData.ManifoldContDiffToEuclideanAt ⊤ S.smoothStructure.val (coord ∘ G) x

theorem regularOfGood {E : Manifold 2 .euclidean X} (hES : IsSmooth E S id)
    {p : OpenPartialHomeomorph X Plane} (hG : SmoothPlane S p)
    (hg : ∀ x ∈ p.source, Good E p x) : Regular S p.symm := by
  intro z hz b hb by'
  constructor
  · filter_upwards [p.open_target.eventually_mem hz,
      (p.symm.continuousAt hz).eventually (b.open_source.eventually_mem by')] with w hw hw'
    obtain ⟨c,hc,hx,H,d,⟨L,hl⟩,e⟩ := hg _ (p.map_target hw)
    have dh : HasFDerivAt H (L : Vec →L[ℝ] Plane) (c (p.symm w)).val := by
      rw [hl]
      exact (d.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    let q := d.self_of_nhds.toOpenPartialHomeomorph H dh (by simp)
    have hq : (c (p.symm w)).val ∈ q.source :=
      d.self_of_nhds.mem_toOpenPartialHomeomorph_source dh (by simp)
    have eq : H (c (p.symm w)).val = w := e.self_of_nhds.trans (p.right_inv hw)
    have D : ContDiffAt ℝ ∞ q.symm w := by
      have hh := d.self_of_nhds.to_localInverse dh (by simp)
      rw [eq] at hh
      exact hh
    have inv : (fun t => (c (p.symm t)).val) =ᶠ[𝓝 w] q.symm := by
      have C := p.symm.continuousAt hw
      have C' := continuousAt_subtype_val.comp ((c.continuousAt hx).comp C)
      filter_upwards [C'.eventually (q.open_source.eventually_mem hq), C.eventually e,
        p.open_target.eventually_mem hw] with t ht he ht'
      have h : q (c (p.symm t)).val = t := he.trans (p.right_inv ht')
      exact (q.left_inv ht).symm.trans (congrArg q.symm h)
    obtain ⟨U,o,u,F,hF,ef⟩ := (hES _).2 c hc b hb hx hw'
    apply ((hF.contDiffAt (o.mem_nhds u)).comp w (D.congr_of_eventuallyEq inv)).congr_of_eventuallyEq
    exact ((p.symm.continuousAt hw).eventually ef).mono fun _ ht => ht.symm
  · obtain ⟨U,o,u,F,hF,ef⟩ := (hG _).2 b hb by'
    refine ⟨U,o,u,coord.symm ∘ F,coord.symm.contDiff.comp_contDiffOn hF,?_⟩
    filter_upwards [ef] with x hx
    exact (congrArg coord.symm hx).trans (coord.symm_apply_apply _)

theorem invertibleOfDisk {H : Vec → Plane} {D : Plane → Vec} {x : Plane} (hx : ‖x‖ ≤ 1)
    (d : ContDiffAt ℝ ∞ D x) (h : ContDiffAt ℝ ∞ H (D x))
    (e : H ∘ D =ᶠ[𝓝[closedBall 0 1] x] id) :
    (fderiv ℝ H (D x)).IsInvertible := by
  have h0 : (interior (closedBall (0:Plane) 1)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  have hx' : x ∈ closedBall (0:Plane) 1 := by simpa using hx
  have d1 := (h.differentiableAt (by simp)).hasFDerivAt.comp x
    (d.differentiableAt (by simp)).hasFDerivAt
  have eq := (uniqueDiffOn_convex (convex_closedBall _ _) h0 x hx').eq
    (d1.hasFDerivWithinAt.congr_of_eventuallyEq e.symm (e.symm.eq_of_nhdsWithin hx'))
    (hasFDerivAt_id _).hasFDerivWithinAt
  let T := (fderiv ℝ H (D x)).toLinearMap
  have surj : Function.Surjective T := fun y => ⟨fderiv ℝ D x y, DFunLike.congr_fun eq y⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    coord.symm.toLinearEquiv.finrank_eq).mpr surj
  exact ⟨(LinearEquiv.ofBijective T ⟨inj,surj⟩).toContinuousLinearEquiv,rfl⟩

section
variable {N : Body.{u} 2} {d : (Fin 2 × Disk 2) ≃ₜ N.X}
def SheetPlots (N : Body.{u} 2) (d : (Fin 2 × Disk 2) ≃ₜ N.X) : Prop :=
  ∀ i p, matchesAt (ambient Subtype.val) (charts N.smooth) (fun z : Disk 2 => d (i,z)) p

theorem sheetSmooth (hd : SheetPlots N d) :
    SmoothPlane N.smooth (fun x => (d.symm x).2.val) := by
  intro x
  refine ⟨(coord.continuous.comp (continuous_subtype_val.comp
    (continuous_snd.comp d.symm.continuous))).continuousAt,?_⟩
  intro c hc hx
  let z := c x
  let i := (d.symm x).1
  let q := fun w : ModelData.ModelSpace 2 N.kind => (d.symm (c.symm w)).2
  let j := fun a : Disk 2 => d (i,a)
  have cz : z ∈ c.target := c.map_source hx
  have e : j ∘ q =ᶠ[𝓝 z] c.symm := by
    have C := continuous_fst.continuousAt.comp
      (d.symm.continuous.continuousAt.comp (c.symm.continuousAt cz))
    have h : (d.symm (c.symm z)).1 ∈ ({i} : Set (Fin 2)) := by
      simp [z,i,c.left_inv hx]
    filter_upwards [C.eventually ((isOpen_discrete _).eventually_mem h)] with w hw
    change (d.symm (c.symm w)).1 = i at hw
    simp only [Function.comp_apply,j,q,← hw,Prod.mk.eta,d.apply_symm_apply]
  have hc' : charts N.smooth (ModelData.modelSet 2 N.kind) (j ∘ q) z := by
    refine ⟨(c.symm.continuousAt cz).congr e.symm,?_⟩
    intro b hb h
    rw [e.self_of_nhds,show c.symm z = x from c.left_inv hx] at h
    obtain ⟨U,o,u,F,hF,ef⟩ := (manifoldContDiff_id ⊤ _ N.smooth.smoothStructure.property.1 x).2
      c hc b hb hx h
    refine ⟨U,o,u,F,hF,?_⟩
    have C : Tendsto c.symm (𝓝 z) (𝓝 x) := by
      simpa only [c.left_inv hx,z] using (c.symm.continuousAt cz).tendsto
    filter_upwards [C.eventually ef,e,c.open_target.eventually_mem cz] with w hw he ht
    change F (c (c.symm w)).val = (b (c.symm w)).val at hw
    rw [c.right_inv ht] at hw
    exact hw.trans (congrArg (fun y => (b y).val) he.symm)
  obtain ⟨U,o,u,G,hG,eg⟩ := (hd i _ 2 _ q z rfl).mpr hc'
  refine ⟨U,o,u,coord ∘ G,coord.contDiff.comp_contDiffOn hG,?_⟩
  filter_upwards [(c.continuousAt hx).eventually eg,c.open_source.eventually_mem hx] with y hy h
  change G (c y).val = (d.symm (c.symm (c y))).2.val at hy
  rw [c.left_inv h] at hy
  exact congrArg coord hy

theorem diskForward (hd : SheetPlots N d) (i : Fin 2) (x : Disk 2)
    {c : ModelData.ModelChart 2 N.kind N.X} (hc : c ∈ N.smooth.smoothStructure.val)
    (hx : d (i,x) ∈ c.source) :
    ∃ D : Plane → Vec, ContDiffAt ℝ ∞ D x.val ∧
      (fun y : Disk 2 => D y.val) =ᶠ[𝓝 x] (fun y => (c (d (i,y))).val) := by
  let s : Set Vec := {v | ‖coord.symm v‖ ≤ 1}
  let q := fun z : s => (⟨coord.symm z.val,z.property⟩ : Disk 2)
  let a : Disk 2 → s := fun z => ⟨coord z.val,by
    change ‖coord.symm (coord _)‖ ≤ 1
    rw [coord.symm_apply_apply]
    exact z.property⟩
  have ca : Continuous a := (coord.continuous.comp continuous_subtype_val).subtype_mk _
  have eq (y) : q (a y) = y := Subtype.ext (coord.symm_apply_apply _)
  have h : ambient Subtype.val s q (a x) :=
    ⟨univ,isOpen_univ,trivial,coord.symm,coord.symm.contDiff.contDiffOn,.rfl⟩
  have hq := (hd i x 2 s q (a x) (eq x)).mp h
  obtain ⟨U,o,u,F,hF,e⟩ := hq.2 c hc (by simpa only [Function.comp_apply,eq])
  refine ⟨F ∘ coord,(hF.contDiffAt (o.mem_nhds u)).comp x.val coord.contDiff.contDiffAt,?_⟩
  filter_upwards [ca.continuousAt.eventually e] with y hy
  simpa only [Function.comp_apply,eq] using hy
end

section
variable {N : Body.{u} 2} {d : (Fin 2 × Disk 2) ≃ₜ N.X} {j : N.X → X}
theorem diskGood {E : Manifold 2 .euclidean X} (hd : SheetPlots N d)
    (hj : IsSmooth N.smooth E j) {G : X → Plane} (hg : SmoothPlane E G)
    (eq : ∀ y, G (j y) = (d.symm y).2.val) (i : Fin 2) (x : Disk 2) :
    Good E G (j (d (i,x))) := by
  let a := d (i,x)
  obtain ⟨b,hb,hx⟩ := N.smooth.smoothStructure.property.1.1 a
  obtain ⟨c,hc,hy⟩ := E.smoothStructure.property.1.1 (j a)
  obtain ⟨D,dD,eD⟩ := diskForward hd i x hb hx
  obtain ⟨U,o,u,F,hF,eF⟩ := (hj a).2 b hb c hc hx hy
  obtain ⟨V,v,w,L,hL,eL⟩ := (hg _).2 c hc hy
  let H := coord.symm ∘ L
  have e : (fun y => H (c y).val) =ᶠ[𝓝 (j a)] G := by
    filter_upwards [eL] with y hy'
    exact (congrArg coord.symm hy').trans (coord.symm_apply_apply _)
  have h : ∀ᶠ z in 𝓝 (c (j a)).val, ContDiffAt ℝ ∞ H z := by
    filter_upwards [v.eventually_mem w] with z hz
    exact coord.symm.contDiff.contDiffAt.comp z (hL.contDiffAt (v.mem_nhds hz))
  have ct : Tendsto (fun y : Disk 2 => d (i,y)) (𝓝 x) (𝓝 a) :=
    (d.continuous.comp (continuous_const.prodMk continuous_id)).tendsto x
  have e1 : (fun y : Disk 2 => (F ∘ D) y.val) =ᶠ[𝓝 x] fun y => (c (j (d (i,y)))).val := by
    filter_upwards [eD,ct.eventually eF] with y e' e''
    exact (congrArg F e').trans e''
  refine ⟨c,hc,hy,H,h,?_,e⟩
  have hD : ContDiffAt ℝ ∞ (F ∘ D) x.val :=
    (hF.contDiffAt (o.mem_nhds (show D x.val ∈ U by rw [show D x.val = (b a).val from eD.self_of_nhds]; exact u))).comp x.val dD
  have e2 : (F ∘ D) x.val = (c (j a)).val := e1.self_of_nhds
  rw [← e2]
  apply invertibleOfDisk x.property hD (by rw [e2]; exact h.self_of_nhds)
  let s : Set Plane := {y | ‖y‖ ≤ 1}
  rw [show closedBall (0:Plane) 1 = s by ext; simp [s],
    nhdsWithin_eq_map_subtype_coe (show x.val ∈ s from x.property)]
  apply eventually_map.mpr
  change ∀ᶠ (y : Disk 2) in 𝓝 x, H ((F ∘ D) y.val) = y.val
  filter_upwards [e1,ct.eventually ((hj a).1.eventually e)] with y h1 h2
  exact (congrArg H h1).trans (h2.trans ((eq _).trans (by rw [d.symm_apply_apply])))

theorem diskExtension (hd : SheetPlots N d) (hj : IsSmoothEmbedding N.smooth S j) :
    ∃ G : X → Plane, SmoothPlane S G ∧ ∀ y, G (j y) = (d.symm y).2.val := by
  let := S.topologicalManifold.hausdorff
  have : CompactSpace (Disk 2) := isCompact_iff_compactSpace.mp (by
    have h := isCompact_closedBall (0:Plane) 1
    simp only [Metric.closedBall,dist_zero_right] at h
    exact h)
  have := d.compactSpace
  have cj : Continuous j := continuous_iff_continuousAt.mpr (fun x => (hj.1 x).1)
  obtain ⟨L,hL,eq⟩ := SubmanifoldExtension.embedding_extension_closed N.smooth S j hj
    (isCompact_range cj).isClosed _ (sheetSmooth hd)
  refine ⟨coord.symm ∘ L,?_,fun y => (congrArg coord.symm (eq y)).trans (coord.symm_apply_apply _)⟩
  unfold SmoothPlane
  rw [show coord ∘ coord.symm ∘ L = L from funext fun y => coord.apply_symm_apply (L y)]
  exact hL
end

section
variable {N : Body.{u} 2} {d : (Fin 2 × Disk 2) ≃ₜ N.X} {j : N.X → X}

theorem diskRoom [Nonempty X] (hb : IsBoundaryless S) (hd : SheetPlots N d)
    (hj : IsSmoothEmbedding N.smooth S j) (i : Fin 2)
    {U : Set X} (ho : IsOpen U)
    (hK : IsCompact (range fun x : Disk 2 => j (d (i,x))))
    (hu : (range fun x : Disk 2 => j (d (i,x))) ⊆ U) :
    ∃ c : Room S, Regular S c.p ∧ c.p.target ⊆ U ∧
      c.disk 1 = range (fun x : Disk 2 => j (d (i,x))) := by
  obtain ⟨E,hSE,hES⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  obtain ⟨G,hG,e⟩ := diskExtension hd hj
  have he (x : Disk 2) : G (j (d (i,x))) = x.val := (e _).trans (by rw [d.symm_apply_apply])
  have hc : Continuous G := by
    have C := continuous_iff_continuousAt.mpr (fun x => (hG x).1)
    exact (coord.symm.continuous.comp C).congr (fun x => coord.symm_apply_apply (G x))
  have hGE : SmoothPlane E G := fun x =>
    SubmanifoldExtension.euclidean_smooth_comp S.smoothStructure.property.1.1 (hES x) (hG x)
  have hJE : IsSmooth N.smooth E j :=
    manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 _ id hj.1 hSE
  have hinj : InjOn G (range fun x : Disk 2 => j (d (i,x))) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    rw [he,he] at h
    rw [show x = y from Subtype.ext h]
  have good : ∀ x ∈ range (fun x : Disk 2 => j (d (i,x))), Good E G x := by
    rintro _ ⟨x,rfl⟩
    exact diskGood hd hJE hGE e i x
  obtain ⟨p,ep,s,t,g⟩ := chartAroundCompact hK ho hu hc hinj good
  have r : Regular S p.symm := regularOfGood hES (by rwa [ep]) (by rwa [ep])
  have cp (x : Disk 2) : p (j (d (i,x))) = x.val := by rw [ep,he]
  have h1 : closedBall (0:Plane) 1 ⊆ p.target := by
    intro z hz
    let x : Disk 2 := ⟨z,by simpa using hz⟩
    have h := p.map_source (s (mem_range_self x))
    rw [cp] at h
    exact h
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open p.open_target h1
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  obtain ⟨c,ec⟩ := roomOfRegular r (show 1 < δ+1 by linarith) hsub
  refine ⟨c,ec.symm ▸ r,by rw [ec]; exact t,?_⟩
  have h2 (x : Disk 2) : p.symm x.val = j (d (i,x)) :=
    (congrArg p.symm (cp x).symm).trans (p.left_inv (s (mem_range_self x)))
  rw [Room.disk,ec]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,by simpa using hz⟩,by simpa only [one_smul] using (h2 ⟨z,by simpa using hz⟩).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,by simpa using x.property,by simpa only [one_smul] using h2 x⟩
end

theorem pairRooms [ConnectedSpace X] (hs : IsClosedManifold S)
    {N : Body.{u} 2} (hn : Cap.Disks N 2) {j : N.X → X}
    (hj : IsSmoothEmbedding N.smooth S j) :
    ∃ c : Fin 2 → Room S, Separate c ∧ (∀ i, Regular S (c i).p) ∧
      (⋃ i, (c i).disk 1) = range j := by
  let := S.topologicalManifold.hausdorff
  let := hs.1
  obtain ⟨d,hd,_⟩ := hn
  have : CompactSpace (Disk 2) :=
    isCompact_iff_compactSpace.mp (by
      have h := isCompact_closedBall (0:Plane) 1
      simp only [Metric.closedBall,dist_zero_right] at h
      exact h)
  let K := fun i => range (fun x : Disk 2 => j (d (i,x)))
  have cj : Continuous j := continuous_iff_continuousAt.mpr (fun x => (hj.1 x).1)
  have hk (i) : IsCompact (K i) :=
    isCompact_range (cj.comp (d.continuous.comp (continuous_const.prodMk continuous_id)))
  have dis : Disjoint (K 0) (K 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact one_ne_zero (congrArg Prod.fst (d.injective (hj.2.1 h)))
  obtain ⟨U,V,o,v,s,t,h⟩ := normal_separation (hk 0).isClosed (hk 1).isClosed dis
  obtain ⟨a,ra,sa,ea⟩ := diskRoom hs.2 (d := d) hd hj 0 o (hk 0) s
  obtain ⟨b,rb,sb,eb⟩ := diskRoom hs.2 (d := d) hd hj 1 v (hk 1) t
  let c : Fin 2 → Room S := ![a,b]
  refine ⟨c,?_,?_,?_⟩
  · intro i l ne
    fin_cases i <;> fin_cases l
    · exact (ne rfl).elim
    · exact h.mono sa sb
    · exact h.symm.mono sb sa
    · exact (ne rfl).elim
  · intro i
    fin_cases i
    · exact ra
    · exact rb
  have eq (i) : (c i).disk 1 = K i := by
    fin_cases i
    · exact ea
    · exact eb
  simp_rw [eq]
  ext y
  constructor
  · intro hy
    obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hy
    exact mem_range_self _
  · rintro ⟨z,rfl⟩
    obtain ⟨⟨i,x⟩,rfl⟩ := d.surjective z
    exact mem_iUnion.mpr ⟨i,x,rfl⟩

theorem movePair : movePairType.{u} := by
  intro X _ _ k S hs N₀ N₁ h₀ h₁ j₀ j₁ e₀ e₁
  obtain ⟨c,hc,rc,ec⟩ := pairRooms hs h₀ e₀
  obtain ⟨d,hd,rd,ed⟩ := pairRooms hs h₁ e₁
  rw [← ec,← ed]
  exact moveRooms hs.2 c d hc hd (fun _ hf i he => regularTransition (rc i) (rd i) hf he)

end
end JointTopology.AnnulusDiskMove
