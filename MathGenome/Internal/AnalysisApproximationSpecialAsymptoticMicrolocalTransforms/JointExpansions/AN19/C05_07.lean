import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DiagonalWavefront
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SingularProjection
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GraphWeight
open TopologicalSpace MeasureTheory
namespace JointExpansions.AN19.GraphSobolev
variable {n r : ℕ} {X Y : Opens (E n)}

theorem outputEstimate {F : Bolker.Family Y X r} {m : ℝ}
    {T : DistributionSpace X →L[ℂ] DistributionSpace Y}
    {K : Kernel Y} {A : DistributionSpace Y →L[ℂ] DistributionSpace Y}
    (hT : GraphWeight.Estimate F m T) (hK : IsProperPsi 0 K)
    (hA : LocalMapping.DualAction K A) (δ : TestSpace Y)
    {ψ : TestSpace X} (hψ : GraphWeight.Covers F ψ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, FiniteNorm s ψ v →
      FiniteNorm (s-m) δ (A (T v)) ∧
      localSobolevSeminorm (s-m) δ (A (T v)) ≤ C * localSobolevSeminorm s ψ v := by
  obtain ⟨hm, hb⟩ := (LocalMapping.mapping hK).2 A hA
  obtain ⟨θ, _, hθ⟩ := hb δ
  obtain ⟨D,hd,hD⟩ := hθ (s-m)
  obtain ⟨B,hb0,hB⟩ := hT θ ψ hψ s
  refine ⟨D * B, mul_nonneg hd hb0, fun v hv => ?_⟩
  have ht : memLocalSobolev (s-m) (T v) := by
    intro ξ
    obtain ⟨_,_,h⟩ := hT ξ ψ hψ s
    exact (h v hv).1
  have h := hm _ _ ht δ
  have e := hD _ ht
  rw [sub_zero] at h e
  rw [mul_assoc]
  exact ⟨h, e.trans (mul_le_mul_of_nonneg_left (hB v hv).2 hd)⟩

theorem addEstimate {s : ℝ} {δ : TestSpace Y} {v w : DistributionSpace Y}
    (hv : FiniteNorm s δ v) (hw : FiniteNorm s δ w) :
    FiniteNorm s δ (v+w) ∧ localSobolevSeminorm s δ (v+w) ≤
      localSobolevSeminorm s δ v + localSobolevSeminorm s δ w := by
  have eq : sobolevWeight s (localizedFourier (v+w) δ) =
      sobolevWeight s (localizedFourier v δ) + sobolevWeight s (localizedFourier w δ) := by
    funext ξ
    exact smul_add _ _ _
  unfold FiniteNorm localSobolevSeminorm sobolevFourierNorm
  rw [eq, ← mul_add]
  exact ⟨MemLp.add hv hw, mul_le_mul_of_nonneg_left (lpNorm_add_le hv (by norm_num))
    (by positivity)⟩

/-- With no frequency variables the symbol estimates are independent of order. -/
private theorem changeOrder (P : FioLimits.Patch Y X 0) (d : ℝ) :
    productPhaseKernel Y X P.Ω P.φ d P.a P.K := by
  obtain ⟨ho,hp,hl,⟨ha,χ,b,hχ,hb,hs⟩,hk⟩ := P.rep
  refine ⟨ho,hp,hl,?_,hk⟩
  have allOrders (t : ℝ) : phaseSymbol (rectangle Y X) t P.a := by
    refine ⟨ha.1, fun K hK hc v w => ?_⟩
    obtain ⟨C,hC,h⟩ := ha.2 K hK hc v w
    refine ⟨C,hC,fun q hq => ?_⟩
    simpa only [rho, Subsingleton.elim q.2 (0 : E 0), norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one, Real.one_rpow] using h q hq
  refine ⟨allOrders _,χ,fun _ _ => 0,hχ,fun _ => ⟨contDiffOn_const,?_⟩,?_⟩
  · intro x _ t ht
    exact (ht (Subsingleton.elim _ _)).elim
  · intro k _
    simpa using allOrders (phaseOrder (Module.finrank ℝ (E n × E n)) 0 d - k)

private def singleton (P : FioLimits.Patch Y X 0) (d : ℝ) : Bolker.Family Y X 1 :=
  ⟨fun _ => 0, fun _ => { P with order := d, rep := changeOrder P d }⟩

private theorem singletonHyp (P : FioLimits.Patch Y X 0) (d : ℝ) :
    Bolker.Hyp (singleton P d) ∅ d := by
  have empty (j : Fin 1) (q) (h : q ∈ Bolker.active (singleton P d) j) : False :=
    h.2.1 (Subsingleton.elim (α := E 0) _ _)
  have none : Bolker.relevant (singleton P d) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨j,q,hq,_⟩ := Set.mem_iUnion.mp hc
    exact empty j q hq
  constructor
  · intro j; rfl
  · rw [none]; exact Set.injOn_empty _
  · exact fun j q h => (empty j q h).elim
  · exact fun j q h => (empty j q h).elim
  · rw [none]; simp
  · intro z _
    simp [none]

/-- Distributional action of a compact smooth kernel in zero-frequency
phase notation. No norm estimate is part of this representation. -/
def SmoothError (Eop : DistributionSpace X →L[ℂ] DistributionSpace Y)
    (χ : TestSpace X) : Prop :=
  ∃ P : FioLimits.Patch Y X 0, GraphWeight.Covers (singleton P 0) χ ∧
    GraphWeight.DualAction (singleton P 0) Eop

theorem compareViaCutoff (weight : GraphWeight.Expected.weighted)
    {F : Bolker.Family Y X r} {m : ℝ}
    {T : DistributionSpace X →L[ℂ] DistributionSpace Y}
    {K : Kernel Y} {A : DistributionSpace Y →L[ℂ] DistributionSpace Y}
    {R : DistributionSpace X →L[ℂ] DistributionSpace X}
    (hT : GraphWeight.Estimate F m T) (hK : IsProperPsi 0 K)
    (hA : LocalMapping.DualAction K A) (δ : TestSpace Y)
    {ψ χ : TestSpace X} (hψ : GraphWeight.Covers F ψ)
    {θ : TestSpace X} (he : SmoothError (A.comp (T.comp R)) θ)
    (loc : ∀ u, ∃ w, localizedFourier w θ = localizedFourier u χ ∧ A (T (R w)) = A (T (R u))) :
    Comparison m T A R δ ψ χ := by
  intro s
  obtain ⟨C,hC,hmain⟩ := outputEstimate hT hK hA δ hψ s
  refine ⟨C,hC,fun L => ?_⟩
  obtain ⟨P,hχ,hP⟩ := he
  let d := -L - (s-m)
  have h := (weight (singleton P d) ∅ d (singletonHyp P d)).2.2
    (A.comp (T.comp R)) hP δ θ hχ (-L)
  rw [show -L - d = s-m by unfold d; ring] at h
  obtain ⟨D,hD,herr⟩ := h
  refine ⟨D,hD,fun u hu hv => ?_⟩
  obtain ⟨h₁,b₁⟩ := hmain (u - R u) hu
  obtain ⟨w,hw,ew⟩ := loc u
  have hh := herr w
  simp only [ContinuousLinearMap.comp_apply,ew,localSobolevSeminorm,hw] at hh
  obtain ⟨h₂,b₂⟩ := hh hv
  obtain ⟨hm,hb⟩ := addEstimate h₁ h₂
  have e : A (T (u - R u)) + A.comp (T.comp R) u = A (T u) := by
    simp only [ContinuousLinearMap.comp_apply,map_sub,sub_add_cancel]
  exact e ▸ (show FiniteNorm (s-m) δ (A (T (u-R u)) + A.comp (T.comp R) u) ∧
      localSobolevSeminorm (s-m) δ (A (T (u-R u)) + A.comp (T.comp R) u) ≤ _ from
    ⟨hm,hb.trans (add_le_add b₁ b₂)⟩)

theorem compareOfSmooth (weight : GraphWeight.Expected.weighted)
    {F : Bolker.Family Y X r} {m : ℝ}
    {T : DistributionSpace X →L[ℂ] DistributionSpace Y}
    {K : Kernel Y} {A : DistributionSpace Y →L[ℂ] DistributionSpace Y}
    {R : DistributionSpace X →L[ℂ] DistributionSpace X}
    (hT : GraphWeight.Estimate F m T) (hK : IsProperPsi 0 K)
    (hA : LocalMapping.DualAction K A) (δ : TestSpace Y)
    {ψ χ : TestSpace X} (hψ : GraphWeight.Covers F ψ)
    (he : SmoothError (A.comp (T.comp R)) χ) :
    Comparison m T A R δ ψ χ := by
  exact compareViaCutoff weight hT hK hA δ hψ he (fun u => ⟨u,rfl,rfl⟩)

open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

private theorem smoothAmplitude (a : (E n × E n) × E 0 → ℂ)
    (ha : ContDiff ℝ ∞ a) (m : ℝ) :
    classicalPhaseAmplitude (rectangle Y X) m a := by
  have allOrders (s : ℝ) : phaseSymbol (rectangle Y X) s a := by
    refine ⟨ha.contDiffOn, fun K hK hc v w => ?_⟩
    let ds := v.map (fun x => (x, (0 : E 0))) ++ w.map (fun t => (0,t))
    have hd := contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ ha.contDiffOn ds)
    obtain ⟨C,hC⟩ := (hc.prod (isCompact_univ (X := E 0))).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
    have h := (hC q hq).trans (le_max_left C 0)
    simpa [rho, Subsingleton.elim q.2 (0 : E 0), ds] using h
  refine ⟨allOrders _,fun _ => 0,fun _ _ => 0,?_,fun _ => ⟨contDiffOn_const,?_⟩,?_⟩
  · refine ⟨contDiff_const,Eventually.of_forall (fun _ => rfl),0, fun t ht => ?_⟩
    exact (ne_of_gt ht (by rw [Subsingleton.elim t 0, norm_zero])).elim
  · intro x _ t ht
    exact (ht (Subsingleton.elim _ _)).elim
  · intro k _
    simpa using allOrders (m-k)

/-- Convert a smooth compact kernel to a patch, retaining both support
projections and compensating the half-density normalization. -/
theorem smoothErrorOfKernel {Eop : DistributionSpace X →L[ℂ] DistributionSpace Y}
    {χ : TestSpace X} (k : RectangleTest Y X)
    (cover : ∀ z ∈ tsupport k, ∀ᶠ x in 𝓝 z.2, χ x = 1)
    (K : RectangleTest Y X →L[ℂ] ℂ) (hk : ∀ v, K v = ∫ z, k z * v z)
    (S : TestSpace Y →L[ℂ] TestSpace X)
    (hs : ∀ v u, FioLimits.pair (S v) u = phaseAction K u v)
    (he : ∀ u v, Eop u v = u (S v)) : SmoothError Eop χ := by
  let c := phaseFactor (Module.finrank ℝ (E n × E n)) 0
  let b := (volume : Measure (E 0)).real Set.univ
  have hc : c ≠ 0 := by unfold c phaseFactor; exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hb : 0 < b := ENNReal.toReal_pos
    (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' isCompact_univ.measure_lt_top.ne
  let a := fun q : (E n × E n) × E 0 => (c * (b : ℂ))⁻¹ * k q.1
  have supp : tsupport a ⊆ Prod.fst ⁻¹' tsupport k :=
    tsupport_mul_subset_right.trans (tsupport_comp_subset_preimage k continuous_fst)
  have rep : productPhaseKernel Y X ∅ (fun _ => 0) 0 a K := by
    refine ⟨Set.empty_subset _, ⟨⟨⟨isOpen_empty,by simp⟩,contDiffOn_const,by simp⟩,
      by simp [criticalSet]⟩, ⟨∅,isCompact_empty,Set.empty_subset _,?_⟩,
      smoothAmplitude a (contDiff_const.mul (k.contDiff.comp contDiff_fst)) _,?_⟩
    · intro q _ h
      exact (h (Subsingleton.elim _ _)).elim
    intro σ hσ v
    have eq (ε : ℝ) (z : E n × E n) :
        phaseCutoffKernel (fun _ => 0) a σ ε z = k z := by
      have one (t : E 0) : σ t = 1 := by
        rw [Subsingleton.elim t 0]; exact hσ.2.2.self_of_nhds
      simp only [phaseCutoffKernel,one,a,mul_one,Complex.ofReal_zero,mul_zero,
        Complex.exp_zero,one_mul,integral_const,Complex.real_smul]
      change c * ((b : ℂ) * ((c * (b : ℂ))⁻¹ * k z)) = k z
      rw [← mul_assoc, mul_inv_cancel_left₀ (mul_ne_zero hc (by exact_mod_cast hb.ne'))]
    simp only [ite_true,eq,hk]
    exact tendsto_const_nhds
  have compact : IsCompact (tsupport k) := k.hasCompactSupport
  let P : FioLimits.Patch Y X 0 := {
    Ω := ∅, φ := fun _ => 0, a := a, K := K, order := 0, rep := rep
    properSupport := ⟨_,_,compact.image continuous_fst,
      Set.image_subset_iff.mpr (fun _ h => (k.tsupport_subset h).1),
      compact.image continuous_snd,
      Set.image_subset_iff.mpr (fun _ h => (k.tsupport_subset h).2),
      fun q h => ⟨⟨⟨_,supp h,rfl⟩,⟨_,supp h,rfl⟩⟩,Set.mem_univ _⟩⟩
    legs := by simp [criticalSet] }
  refine ⟨P,fun _ q h => cover q.1 (supp h), S, fun v u => ?_, he⟩
  rw [Fin.sum_univ_one]
  exact hs v u

theorem existsErrorCutoff {F : Bolker.Family Y X r} {H : Kernel X}
    (hH : IsProperPsi 0 H) {ψ : TestSpace X} (hψ : GraphWeight.Covers F ψ) :
    ∃ χ, CoversError F H χ := by
  obtain ⟨χ,hχ,_⟩ := ProperAction.insert_cutoff hH.2 ψ
  refine ⟨χ, fun j q hq x hx => hχ _ hx ?_⟩
  exact subset_tsupport _ (show ψ q.1.2 ≠ 0 by rw [(hψ j q hq).self_of_nhds]; exact one_ne_zero)

/-- The remaining kernel identification is stated on test tensors only.
Here S, Q and D are the transposes of T, A and I-B respectively. -/
def SeparatedKernel : Prop :=
  ∀ {n r : ℕ} {X Y : Opens (E n)} (F : Bolker.Family Y X r)
    (G : Set (Bolker.Rel n n)) (m : ℝ), Bolker.Hyp F G m →
    ∀ (K : Kernel Y) (H : Kernel X), IsProperPsi 0 K → IsProperPsi 0 H →
    GraphSeparation.Separated K H (graph F) →
    ∀ (S : TestSpace Y →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y)
      (D : TestSpace X →L[ℂ] TestSpace X),
    (∀ v u, FioLimits.pair (S v) u = ∑ j, phaseAction (F.P j).K u v) →
    (∀ u v, kernelAction K u v = testPairing (Q v) u) →
    (∀ u v, kernelAction H u v = testPairing (D v) u) →
    ∀ χ, CoversError F H χ →
    ∃ (k : RectangleTest Y X) (M : RectangleTest Y X →L[ℂ] ℂ),
      (∀ z ∈ tsupport k, ∀ᶠ x in 𝓝 z.2, χ x = 1) ∧
      (∀ v, M v = ∫ z, k z * v z) ∧
      ∀ v u, FioLimits.pair (D (S (Q v))) u = phaseAction M u v

theorem reduceToKernel (weight : GraphWeight.Expected.weighted)
    (sep : SeparatedKernel) : Expected.microlocal := by
  intro n r X Y F G m hF
  obtain ⟨_,existT,h⟩ := weight F G m hF
  refine ⟨existT,?_⟩
  intro T hT K H hK hH hsep A R hA hR δ ψ χ hψ hχ
  apply compareOfSmooth weight (h T hT) hK hA δ hψ
  obtain ⟨S,hs,ht⟩ := hT
  obtain ⟨Q,hq,ha⟩ := hA
  obtain ⟨D,hd,hr⟩ := hR
  obtain ⟨k,M,hc,hm,hpair⟩ := sep F G m hF K H hK hH hsep S Q D hs hq hd χ hχ
  apply smoothErrorOfKernel k hc M hm (D.comp (S.comp Q)) hpair
  intro u v
  simp only [ContinuousLinearMap.comp_apply,ha,ht,hr]


open private pairCLM pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

noncomputable def cutTest (χ u : TestSpace X) : TestSpace X :=
  P102.U4.coefficientTestProduct ⟨χ,χ.contDiff.contDiffOn⟩ u

/-- A smooth output can only be nonzero at a point if the support
relation links that point to the support of the input test. -/
private lemma pointSupport (J : Set (E n × E n)) (f g : TestSpace X)
    (hc : IsCompact (J ∩ Prod.snd ⁻¹' tsupport f))
    (hv : ∀ v : TestSpace X, (∀ z ∈ J, z.1 ∈ tsupport v → z.2 ∉ tsupport f) →
      testPairing g v = 0) (x : E n) (h : ∀ y, (x,y) ∈ J → y ∉ tsupport f) :
    g x = 0 := by
  by_cases hx : x ∈ X
  case neg => exact image_eq_zero_of_notMem_tsupport (fun e => hx (g.tsupport_subset e))
  let L := Prod.fst '' (J ∩ Prod.snd ⁻¹' tsupport f)
  have hl : IsClosed L := (hc.image continuous_fst).isClosed
  let V : Opens (E n) := ⟨(X : Set _) ∩ Lᶜ, X.isOpen.inter hl.isOpen_compl⟩
  have hxv : x ∈ V := by
    refine ⟨hx,?_⟩
    rintro ⟨⟨a,b⟩,⟨hj,hb⟩,ha⟩
    change a = x at ha
    subst a
    exact h b hj hb
  obtain ⟨ρ,hρ⟩ := ProperAction.compact_cutoff (U := V) (isCompact_singleton (x := x))
    (Set.singleton_subset_iff.mpr hxv)
  let b : TestSpace X := ⟨ρ,ρ.contDiff,ρ.hasCompactSupport,fun _ e => (ρ.tsupport_subset e).1⟩
  have eq : cutTest b g = 0 := by
    apply pair_ext
    intro w
    rw [map_zero,pair_apply]
    have hz := hv (cutTest b w) (by
      intro z hj hz hf
      have hmem : z.1 ∈ tsupport ρ :=
        tsupport_mul_subset_left (f := ⇑ρ) (g := ⇑w) hz
      exact (ρ.tsupport_subset hmem).2 ⟨z,⟨hj,hf⟩,rfl⟩)
    rw [← hz]
    apply integral_congr_ae
    filter_upwards with y
    change b y * g y * w y = g y * (b y * w y)
    ring
  have e : ρ x * g x = 0 := DFunLike.congr_fun eq x
  rwa [(hρ x rfl).self_of_nhds,one_mul] at e

private lemma kernelVanish {K : Kernel X} (f v : TestSpace X)
    (h : ∀ z ∈ kernelSupport K, z.1 ∈ tsupport v → z.2 ∉ tsupport f) :
    kernelAction K f v = 0 := by
  apply ProperAction.vanish
  intro z hz
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hm
  have hp := ProperAction.tensor_support f v hm
  exact h z hz hp.1 hp.2

private lemma cutAway {χ : TestSpace X} {x : E n} (h : ∀ᶠ y in 𝓝 x, χ y = 1)
    (u : TestSpace X) : x ∉ tsupport (u - cutTest χ u) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [h] with y hy
  change u y - χ y * u y = 0
  rw [hy,one_mul,sub_self]

lemma inputCut {H : Kernel X} (hp : ProperlySupported H)
    (U : TestSpace X →L[ℂ] TestSpace X)
    (hu : ∀ u v, kernelAction H u v = testPairing (U u) v)
    {χ : TestSpace X} {x : E n}
    (hc : ∀ y, (x,y) ∈ kernelSupport H → ∀ᶠ z in 𝓝 y, χ z = 1)
    (u : TestSpace X) : U u x = U (cutTest χ u) x := by
  let f := u - cutTest χ u
  have e := pointSupport (kernelSupport H) f (U f)
    (hp _ f.tsupport_subset f.hasCompactSupport).2
    (fun v h => (hu f v).symm.trans (kernelVanish f v h)) x
    (fun y hy => cutAway (hc y hy) u)
  unfold f at e
  rw [map_sub] at e
  exact sub_eq_zero.mp e

lemma outputCut {K : Kernel Y} (hp : ProperlySupported K)
    (Q : TestSpace Y →L[ℂ] TestSpace Y)
    (hq : ∀ u v, kernelAction K u v = testPairing (Q v) u)
    {δ : TestSpace Y} {y : E n}
    (hc : ∀ x, (x,y) ∈ kernelSupport K → ∀ᶠ z in 𝓝 x, δ z = 1)
    (v : TestSpace Y) : Q v y = Q (cutTest δ v) y := by
  let f := v - cutTest δ v
  have compact : IsCompact (Prod.swap ⁻¹' kernelSupport K ∩ Prod.snd ⁻¹' tsupport f) := by
    convert ((hp _ f.tsupport_subset f.hasCompactSupport).1.image continuous_swap) using 1
    ext z
    constructor
    · exact fun h => ⟨z.swap,h,rfl⟩
    · rintro ⟨w,hw,rfl⟩; exact hw
  have e := pointSupport _ f (Q f) compact (fun u h => (hq u f).symm.trans
    (kernelVanish u f (fun z hz hf hu => h z.swap hz hu hf))) y
    (fun x hx => cutAway (hc x hx) v)
  unfold f at e
  rw [map_sub] at e
  exact sub_eq_zero.mp e

variable {N : ℕ}

/-- Only values of the two input tests on the base projection of the
amplitude enter the cutoff integrals. This does not require the projection
itself to be closed. -/
lemma patchCongr (P : FioLimits.Patch Y X N) {u u' : TestSpace X} {v v' : TestSpace Y}
    (hu : ∀ q ∈ tsupport P.a, u q.1.2 = u' q.1.2)
    (hv : ∀ q ∈ tsupport P.a, v q.1.1 = v' q.1.1) :
    phaseAction P.K u v = phaseAction P.K u' v' := by
  obtain ⟨σ,hσ⟩ := KernelLimit.exists_cutoff N
  have lim := P.rep.2.2.2.2 σ hσ
  refine tendsto_nhds_unique (lim (productTest v u)) ((lim (productTest v' u')).congr ?_)
  intro ε
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : ∃ t, (z,t) ∈ tsupport P.a
  · obtain ⟨t,ht⟩ := h
    exact congrArg (fun w => phaseCutoffKernel (if N = 0 then fun _ => 0 else P.φ)
      P.a σ ε z * w) (congrArg₂ (· * ·) (hv (z,t) ht).symm (hu (z,t) ht).symm)
  · have zero (t) : P.a (z,t) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => h ⟨t,ht⟩)
    simp [phaseCutoffKernel,zero]

lemma patchCut (P : FioLimits.Patch Y X N) {H : Kernel X} {K : Kernel Y}
    (hH : ProperlySupported H) (hK : ProperlySupported K)
    (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y)
    (hu : ∀ u v, kernelAction H u v = testPairing (U u) v)
    (hq : ∀ u v, kernelAction K u v = testPairing (Q v) u)
    {χ : TestSpace X} (hc : ∀ q ∈ tsupport P.a, ∀ x, (q.1.2,x) ∈ kernelSupport H →
      ∀ᶠ z in 𝓝 x, χ z = 1) :
    ∃ δ : TestSpace Y, ∀ v u, phaseAction P.K (U u) (Q v) =
      phaseAction P.K (U (cutTest χ u)) (Q (cutTest δ v)) := by
  obtain ⟨L,_,hL,hY,_,_,hs⟩ := P.properSupport
  obtain ⟨δ,hδ⟩ := ProperAction.compact_cutoff (U := Y)
    ((hK L hY hL).2.image continuous_fst) (by
      rintro _ ⟨z,hz,rfl⟩
      exact hz.1.1.1)
  refine ⟨δ,fun v u => patchCongr P (fun q h => inputCut hH U hu (hc q h) u) ?_⟩
  intro q h
  exact outputCut hK Q hq (fun x hx => hδ x ⟨(x,q.1.1),⟨hx,(hs h).1.1⟩,rfl⟩) v

/-- The forward test action of the input remainder and its transpose
are related using the bilinear pairing. -/
lemma transfer (H : Kernel X)
    (U D : TestSpace X →L[ℂ] TestSpace X)
    (hu : ∀ u v, kernelAction H u v = testPairing (U u) v)
    (hd : ∀ u v, kernelAction H u v = testPairing (D v) u)
    {F : Bolker.Family Y X r} (S : TestSpace Y →L[ℂ] TestSpace X)
    (hs : ∀ v u, FioLimits.pair (S v) u = ∑ j, phaseAction (F.P j).K u v)
    (v : TestSpace Y) (u : TestSpace X) :
    FioLimits.pair (D (S v)) u = ∑ j, phaseAction (F.P j).K (U u) v := by
  rw [← hs]
  change testPairing (D (S v)) u = testPairing (S v) (U u)
  rw [← hd,hu]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

lemma insertInput {F : Bolker.Family Y X r}
    {T : DistributionSpace X →L[ℂ] DistributionSpace Y}
    {R : DistributionSpace X →L[ℂ] DistributionSpace X}
    {H : Kernel X} (hH : IsProperPsi 0 H)
    (ht : GraphWeight.DualAction F T) (hr : LocalMapping.DualAction H R)
    {χ θ : TestSpace X} (hc : CoversError F H χ)
    (hθ : ∀ x ∈ tsupport χ, ∀ᶠ z in 𝓝 x, θ z = 1)
    (u : DistributionSpace X) :
    ∃ w, localizedFourier w θ = localizedFourier u χ ∧ T (R w) = T (R u) := by
  obtain ⟨S,hs,ht⟩ := ht
  obtain ⟨D,hd,hr⟩ := hr
  obtain ⟨_,_,U,_,hu,_⟩ := ProperAction.actions hH
  refine ⟨P102.U4.distributionMultiplier ⟨χ,χ.contDiff.contDiffOn⟩ u,?_,?_⟩
  · funext ξ
    unfold localizedFourier JointAnalysis.AN11.localizedFourier
      JointAnalysis.AN11.Expected.localizedFourierValue
    dsimp only
    rw [P102.U4.distributionMultiplier_apply]
    apply congrArg u
    have eq (a : P102.U4.SmoothCoefficient ℂ X) : cutTest χ (P102.U4.coefficientTestProduct a θ) =
        P102.U4.coefficientTestProduct a χ := by
      ext x
      change χ x * (a.val x * θ x) = a.val x * χ x
      by_cases hx : x ∈ tsupport χ
      · rw [(hθ x hx).self_of_nhds,mul_one,mul_comm]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    exact eq _
  · apply ContinuousLinearMap.ext
    intro v
    rw [ht,ht,hr,hr,P102.U4.distributionMultiplier_apply]
    apply congrArg u
    apply pair_ext
    intro f
    rw [pair_apply,pair_apply]
    have e : FioLimits.pair (D (S v)) (cutTest χ f) = FioLimits.pair (D (S v)) f := by
      rw [transfer H U D hu.1 hd S hs,transfer H U D hu.1 hd S hs]
      exact Finset.sum_congr rfl fun j _ =>
        patchCongr _ (fun q h => (inputCut hH.2 U hu.1 (hc j q h) f).symm) (fun _ _ => rfl)
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards with x
    change χ x * D (S v) x * f x = D (S v) x * (χ x * f x)
    ring

noncomputable def regularKernel (k : RectangleTest Y X) : RectangleTest Y X →L[ℂ] ℂ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume k

lemma regularKernel_apply (k w : RectangleTest Y X) :
    regularKernel k w = ∫ z, k z * w z := by
  unfold regularKernel
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (B := ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (f := w) (φ := k)
    (k.continuous.locallyIntegrable.locallyIntegrableOn _)]
  exact integral_congr_ae (.of_forall fun z => mul_comm (w z) (k z))

private lemma regularComm (k w : RectangleTest Y X) : regularKernel k w = regularKernel w k := by
  rw [regularKernel_apply,regularKernel_apply]
  exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

/-- Single phase version of the outstanding smoothing assertion. The
tests at both ends may already be multiplied by arbitrary compact cutoffs. -/
def PatchSmoothing : Prop :=
  ∀ {n N : ℕ} {X Y : Opens (E n)} (P : FioLimits.Patch Y X N)
    (K : Kernel Y) (H : Kernel X), IsProperPsi 0 K → IsProperPsi 0 H →
    ∀ G, GraphSeparation.Separated K H G →
    (∀ p : (E n × E n) × (E n × E n),
      (Bolker.object p.1, Bolker.object p.2) ∈
        Bolker.lift P '' (criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a) → p ∈ G) →
    ∀ (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y),
    (∀ u v, kernelAction H u v = testPairing (U u) v) →
    (∀ u v, kernelAction K u v = testPairing (Q v) u) →
    ∀ (δ : TestSpace Y) (χ : TestSpace X), ∃ k : RectangleTest Y X,
      ∀ v u, phaseAction P.K (U (cutTest χ u)) (Q (cutTest δ v)) =
        regularKernel k (productTest v u)

lemma assemblePatches (smooth : PatchSmoothing)
    (F : Bolker.Family Y X r) {K : Kernel Y} {H : Kernel X}
    (hK : IsProperPsi 0 K) (hH : IsProperPsi 0 H)
    (sep : GraphSeparation.Separated K H (graph F))
    (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y)
    (hu : ∀ u v, kernelAction H u v = testPairing (U u) v)
    (hq : ∀ u v, kernelAction K u v = testPairing (Q v) u)
    {χ : TestSpace X} (hc : CoversError F H χ) :
    ∃ k : RectangleTest Y X, ∀ v u,
      ∑ j, phaseAction (F.P j).K (U u) (Q v) = regularKernel k (productTest v u) := by
  have step (j : Fin r) : ∃ k : RectangleTest Y X, ∀ v u,
      phaseAction (F.P j).K (U u) (Q v) = regularKernel k (productTest v u) := by
    obtain ⟨δ,hδ⟩ := patchCut (F.P j) hH.2 hK.2 U Q hu hq (hc j)
    obtain ⟨k,hk⟩ := smooth (F.P j) K H hK hH (graph F) sep
      (fun _ h => Set.mem_iUnion.mpr ⟨j,h⟩) U Q hu hq δ χ
    exact ⟨k,fun v u => (hδ v u).trans (hk v u)⟩
  choose k hk using step
  refine ⟨∑ j, k j, fun v u => ?_⟩
  rw [regularComm, map_sum]
  exact Finset.sum_congr rfl fun i _ => (hk i v u).trans (regularComm _ _)

/-- The support restriction on the smoothing remainder follows from the
original projection hypothesis. It need not be added to PatchSmoothing. -/
theorem reduceToPatch (weight : GraphWeight.Expected.weighted)
    (smooth : PatchSmoothing) : Expected.microlocal := by
  intro n r X Y F G m hF
  obtain ⟨_,existT,h⟩ := weight F G m hF
  refine ⟨existT,?_⟩
  intro T hT K H hK hH hsep A R hA hR δ ψ χ hψ hχ
  obtain ⟨_,_,U,_,hu,_⟩ := ProperAction.actions hH
  obtain ⟨Q,hq,ha⟩ := hA
  obtain ⟨k,hk⟩ := assemblePatches smooth F hK hH hsep U Q hu.1 hq hχ
  have compact : IsCompact (tsupport k) := k.hasCompactSupport
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff (U := X)
    ((compact.image continuous_snd).union χ.hasCompactSupport)
    (Set.union_subset (Set.image_subset_iff.mpr (fun z hz => (k.tsupport_subset hz).2))
      χ.tsupport_subset)
  apply compareViaCutoff weight (h T hT) hK ⟨Q,hq,ha⟩ δ hψ (θ := θ)
  · obtain ⟨S,hs,ht⟩ := hT
    obtain ⟨D,hd,hr⟩ := hR
    apply smoothErrorOfKernel k (fun z hz => hθ _ (.inl ⟨z,hz,rfl⟩))
      (regularKernel k) (regularKernel_apply k) (D.comp (S.comp Q))
    · exact fun v u => (transfer H U D hu.1 hd S hs (Q v) u).trans (hk v u)
    · intro u v
      simp only [ContinuousLinearMap.comp_apply,ha,ht,hr]
  · intro u
    obtain ⟨w,hw,he⟩ := insertInput hH hT hR hχ (θ := θ) (fun x hx => hθ x (.inr hx)) u
    exact ⟨w,hw,congrArg A he⟩

open JointAnalysis.AN07 (splitCoords productOpen)
open KernelPairing (flatten expand)
open private allDecay inverseSmooth from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SingularProjection

/-- Compact localization of a distribution with empty wavefront has
a smooth representative, by rapid decay in every direction. -/
lemma smoothOnTests {d : ℕ} {V : Opens (E d)} (M : DistributionSpace V)
    (hw : smoothWavefrontSet M = ∅) (b : TestSpace V) :
    ∃ f : E d → ℂ, ContDiff ℝ ∞ f ∧ ∀ w : TestSpace V,
      tsupport w ⊆ tsupport b → M w = ∫ z, f z * w z := by
  obtain ⟨a,ha⟩ := ProperAction.compact_cutoff b.hasCompactSupport b.tsupport_subset
  have hr := allDecay M a (by change Disjoint _ (smoothWavefrontSet M); rw [hw]; simp)
  obtain ⟨hc,he⟩ := JointAnalysis.AN11.localizedFourier_spec M a
  rw [he] at hr
  obtain ⟨f,hf,hrep⟩ := inverseSmooth _ hc hr
  refine ⟨f,hf,fun w h => ?_⟩
  let t : TestSpace (n := d) ⊤ := ⟨w,w.contDiff,w.hasCompactSupport,Set.subset_univ _⟩
  refine Eq.trans ?_ (hrep t)
  unfold JointAnalysis.AN11.localize
  rw [(JointAnalysis.AN11.localize_spec M a).2]
  apply congrArg M
  ext z
  change w z = w z * a z
  by_cases hz : z ∈ tsupport w
  · rw [(ha z (h hz)).self_of_nhds,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hz]

lemma localRectangle (M : DistributionSpace (productOpen Y X))
    (hw : smoothWavefrontSet M = ∅) (δ : TestSpace Y) (χ : TestSpace X) :
    ∃ k : RectangleTest Y X, ∀ v u,
      M (flatten (productTest (cutTest δ v) (cutTest χ u))) =
        regularKernel k (productTest v u) := by
  let b := productTest δ χ
  obtain ⟨f,hf,h⟩ := smoothOnTests M hw (flatten b)
  let e := splitCoords n n
  let g := fun z => f (e.symm z) * b z
  have hg : tsupport g ⊆ tsupport b := tsupport_mul_subset_right
  let k : RectangleTest Y X := ⟨g,(hf.comp e.symm.contDiff).mul b.contDiff,
    b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hg,hg.trans b.tsupport_subset⟩
  refine ⟨k,fun v u => ?_⟩
  let w := flatten (productTest (cutTest δ v) (cutTest χ u))
  have ew (z : E (n+n)) : w z = flatten b z * productTest v u (e z) := by
    change δ (e z).1 * v (e z).1 * (χ (e z).2 * u (e z).2) =
      δ (e z).1 * χ (e z).2 * (v (e z).1 * u (e z).2)
    ring
  have sub : tsupport w ⊆ tsupport (flatten b) := by
    rw [show ⇑w = fun z => flatten b z * productTest v u (e z) from funext ew]
    exact tsupport_mul_subset_left
  rw [regularKernel_apply]
  refine (h w sub).trans ?_
  have vol := (JointAnalysis.AN11.Diagonal.split_volume n).integral_comp
    e.toHomeomorph.measurableEmbedding (fun z => k z * productTest v u z)
  refine Eq.trans ?_ vol
  apply integral_congr_ae
  filter_upwards with z
  rw [ew]
  change f z * (b (e z) * productTest v u (e z)) =
    f (e.symm (e z)) * b (e z) * productTest v u (e z)
  rw [ContinuousLinearEquiv.symm_apply_apply,mul_assoc]

/-- The Schwartz kernel of the actual composition, characterized on
tensor tests. The end operators act on the tests in opposite directions. -/
def RepresentsPatch (P : FioLimits.Patch Y X N)
    (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y)
    (M : DistributionSpace (productOpen Y X)) : Prop :=
  ∀ v u, phaseAction P.K (U u) (Q v) = M (flatten (productTest v u))

theorem compositeExists (P : FioLimits.Patch Y X N)
    (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y) :
    ∃ M, RepresentsPatch P U Q M := by
  let B : KernelPairing.Form Y X :=
    ((FioLimits.kernelForm P.K).comp Q.toLinearMap).flip.comp U.toLinearMap |>.flip
  have hb : KernelPairing.Separate B :=
    ⟨fun u => ((FioLimits.kernelSeparate P.K).1 (U u)).comp Q.continuous,
     fun v => ((FioLimits.kernelSeparate P.K).2 (Q v)).comp U.continuous⟩
  obtain ⟨L,hL,_⟩ := (KernelPairing.rectangleForms n n Y X B).mp hb
  refine ⟨L.comp expand, fun v u => ?_⟩
  rw [ContinuousLinearMap.comp_apply,KernelPairing.expand_flatten]
  exact hL v u

def PatchGraph (P : FioLimits.Patch Y X N) (p : (E n × E n) × (E n × E n)) : Prop :=
  (Bolker.object p.1, Bolker.object p.2) ∈
    Bolker.lift P '' (criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a)

/-- A surviving direction requires a match on both intermediate legs.
The signs in the two kernel wavefront sets are untwisted. -/
def PatchMatching : Prop :=
  ∀ {n N : ℕ} {X Y : Opens (E n)} (P : FioLimits.Patch Y X N)
    (K : Kernel Y) (H : Kernel X), IsProperPsi 0 K → IsProperPsi 0 H →
    ∀ (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y),
    (∀ u v, kernelAction H u v = testPairing (U u) v) →
    (∀ u v, kernelAction K u v = testPairing (Q v) u) →
    ∀ M, RepresentsPatch P U Q M → ∀ z ∈ smoothWavefrontSet M,
      ∃ y x η ξ : E n, PatchGraph P ((y,η),(x,ξ)) ∧
        (((splitCoords n n z.1).1,y),((splitCoords n n z.2).1,-η)) ∈ Diagonal.kernelWavefront K ∧
        ((x,(splitCoords n n z.1).2),(ξ,(splitCoords n n z.2).2)) ∈ Diagonal.kernelWavefront H

theorem smoothingOfMatching (matchWF : PatchMatching) : PatchSmoothing := by
  intro n N X Y P K H hK hH G hsep hG U Q hu hq δ χ
  obtain ⟨M,hM⟩ := compositeExists P U Q
  have hw : smoothWavefrontSet M = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨y,x,η,ξ,hp,h₁,h₂⟩ := matchWF P K H hK hH U Q hu hq M hM z hz
    obtain ⟨hy,he,hleft⟩ := Diagonal.containment hK _ h₁
    have hr := (Diagonal.containment hH _ h₂).2.2
    change (splitCoords n n z.1).1 = y at hy
    change -η = -(splitCoords n n z.2).1 at he
    change ((splitCoords n n z.1).1,(splitCoords n n z.2).1) ∈ kernelMicrosupport K at hleft
    rw [hy,← neg_injective he] at hleft
    exact hr.2.2 ((hsep ((y,η),(x,ξ)) (hG _ hp)).2.2 hleft)
  obtain ⟨k,hk⟩ := localRectangle M hw δ χ
  exact ⟨k,fun v u => (hM _ _).trans (hk v u)⟩

theorem reduceToMatching (weight : GraphWeight.Expected.weighted)
    (matchWF : PatchMatching) : Expected.microlocal :=
  reduceToPatch weight (smoothingOfMatching matchWF)

lemma patchLegs (P : FioLimits.Patch Y X N) {y x η ξ : E n}
    (h : PatchGraph P ((y,η),(x,ξ))) : η ≠ 0 ∧ ξ ≠ 0 := by
  obtain ⟨q,hq,e⟩ := h
  have h₁ := congrArg (fun p : Bolker.Rel n n => p.1.2) e
  have h₂ := congrArg (fun p : Bolker.Rel n n => p.2.2) e
  simp only [Bolker.lift,Bolker.object] at h₁ h₂
  constructor
  · intro hy
    rw [hy,map_zero] at h₁
    exact (P.legs q hq).1 h₁
  · intro hx
    rw [hx,map_zero,neg_eq_zero] at h₂
    exact (P.legs q hq).2 h₂

/-- Permit each factor to contribute the zero covector as in the
distribution product theorem. Even the base support requirement is
unnecessary in these zero alternatives. -/
def AugmentedMatch (P : FioLimits.Patch Y X N) (K : Kernel Y) (H : Kernel X)
    (z : E (n+n) × E (n+n)) : Prop :=
  ∃ y x η ξ : E n, (PatchGraph P ((y,η),(x,ξ)) ∨ η = 0 ∧ ξ = 0) ∧
    ((((splitCoords n n z.1).1,y),((splitCoords n n z.2).1,-η)) ∈ Diagonal.kernelWavefront K ∨
      (splitCoords n n z.2).1 = 0 ∧ η = 0) ∧
    (((x,(splitCoords n n z.1).2),(ξ,(splitCoords n n z.2).2)) ∈ Diagonal.kernelWavefront H ∨
      ξ = 0 ∧ (splitCoords n n z.2).2 = 0)

theorem removeZeroLegs (P : FioLimits.Patch Y X N) {K : Kernel Y} {H : Kernel X}
    (hK : IsProperPsi 0 K) (hH : IsProperPsi 0 H)
    (z : E (n+n) × E (n+n)) (hz : z.2 ≠ 0) (h : AugmentedMatch P K H z) :
    ∃ y x η ξ : E n, PatchGraph P ((y,η),(x,ξ)) ∧
      (((splitCoords n n z.1).1,y),((splitCoords n n z.2).1,-η)) ∈ Diagonal.kernelWavefront K ∧
      ((x,(splitCoords n n z.1).2),(ξ,(splitCoords n n z.2).2)) ∈ Diagonal.kernelWavefront H := by
  obtain ⟨y,x,η,ξ,hp,h₁,h₂⟩ := h
  rcases hp with hp | ⟨e,f⟩
  · obtain ⟨hη,hξ⟩ := patchLegs P hp
    exact ⟨y,x,η,ξ,hp,h₁.resolve_right (fun h => hη h.2),
      h₂.resolve_right (fun h => hξ h.1)⟩
  · exfalso
    apply hz
    apply (splitCoords n n).injective
    rw [map_zero]
    apply Prod.ext
    · rcases h₁ with h₁ | h₁
      · exact (neg_injective (Diagonal.containment hK _ h₁).2.1).symm.trans e
      · exact h₁.1
    · rcases h₂ with h₂ | h₂
      · exact (Diagonal.containment hH _ h₂).2.1.trans (by simp [f])
      · exact h₂.2

theorem compositeUnique {P : FioLimits.Patch Y X N}
    {U : TestSpace X →L[ℂ] TestSpace X} {Q : TestSpace Y →L[ℂ] TestSpace Y}
    {M L : DistributionSpace (productOpen Y X)}
    (hm : RepresentsPatch P U Q M) (hl : RepresentsPatch P U Q L) : M = L := by
  have e : M.comp flatten = L.comp flatten :=
    KernelPairing.rectangle_ext _ _ fun v u => (hm v u).symm.trans (hl v u)
  apply ContinuousLinearMap.ext
  intro φ
  have eq : flatten (expand φ) = φ := by
    exact TestFunction.ext fun z => congrArg φ ((splitCoords n n).symm_apply_apply z)
  simpa only [ContinuousLinearMap.comp_apply,eq] using DFunLike.congr_fun e (expand φ)

/-- It suffices to obtain the augmented inclusion for any kernel
representing the tensor form. Uniqueness identifies it with the
kernel constructed by separate continuity. -/
theorem reduceToAugmented (weight : GraphWeight.Expected.weighted)
    (push : ∀ {n N : ℕ} {X Y : Opens (E n)} (P : FioLimits.Patch Y X N)
      (K : Kernel Y) (H : Kernel X), IsProperPsi 0 K → IsProperPsi 0 H →
      ∀ (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y),
      (∀ u v, kernelAction H u v = testPairing (U u) v) →
      (∀ u v, kernelAction K u v = testPairing (Q v) u) →
      ∃ M, RepresentsPatch P U Q M ∧ ∀ z ∈ smoothWavefrontSet M, AugmentedMatch P K H z) :
    Expected.microlocal := by
  apply reduceToMatching weight
  intro n N X Y P K H hK hH U Q hu hq M hm z hz
  obtain ⟨L,hl,h⟩ := push P K H hK hH U Q hu hq
  rw [compositeUnique hm hl] at hz
  exact removeZeroLegs P hK hH z hz.2.1 (h z hz)
section CoordinateTransport
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma partialsEquiv (e : V ≃L[ℝ] W) (a : W → ℂ) (l : List V) :
    partials l (a ∘ e) = partials (l.map e) a ∘ e := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    funext z
    change fderiv ℝ (partials l (a ∘ e)) z x = _
    rw [ih,e.comp_right_fderiv]
    rfl

private noncomputable abbrev extBase (e : V ≃L[ℝ] W) (N : ℕ) :=
  e.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))

variable (e : V ≃L[ℝ] W) {Ω : Set (W × E N)} {φ : W × E N → ℝ}
    {a : W × E N → ℂ} {s : ℝ}

private lemma boundsEquiv (h : phaseBounds Ω s a) :
    phaseBounds (extBase e N ⁻¹' Ω) s (a ∘ extBase e N) := by
  intro v w
  obtain ⟨C,hc,hC⟩ := h (v.map e) w
  refine ⟨C,hc,fun q hq => ?_⟩
  rw [partialsEquiv]
  have hq' := hC (extBase e N q) hq
  simp only [List.map_append,List.map_map,Function.comp_def,extBase,
    ContinuousLinearEquiv.prodCongr_apply,ContinuousLinearEquiv.refl_apply,map_zero] at hq' ⊢
  exact hq'

private lemma symbolEquiv {D : Set W} (h : phaseSymbol D s a) :
    phaseSymbol (e ⁻¹' D) s (a ∘ extBase e N) := by
  refine ⟨h.1.comp (extBase e N).contDiff.contDiffOn (fun q hq => ⟨hq.1,trivial⟩),?_⟩
  intro K hs hk v w
  obtain ⟨C,hc,hC⟩ := boundsEquiv e (h.2 (e '' K) (Set.image_subset_iff.mpr hs)
    (hk.image e.continuous)) v w
  exact ⟨C,hc,fun q hq => hC q ⟨⟨q.1,hq.1,rfl⟩,trivial⟩⟩

private lemma classicalEquiv {D : Set W} (h : classicalPhaseAmplitude D s a) :
    classicalPhaseAmplitude (e ⁻¹' D) s (a ∘ extBase e N) := by
  obtain ⟨ha,χ,b,hχ,hb,hr⟩ := h
  refine ⟨symbolEquiv e ha,χ,fun j => b j ∘ extBase e N,hχ,fun j => ⟨?_,?_⟩,?_⟩
  · exact (hb j).1.comp (extBase e N).contDiff.contDiffOn (fun q hq => ⟨hq.1,hq.2⟩)
  · exact fun x hx => (hb j).2 (e x) hx
  · exact fun k hk => symbolEquiv e (hr k hk)

private lemma coneEquiv (h : PhaseCone Ω) : PhaseCone (extBase e N ⁻¹' Ω) :=
  ⟨h.1.preimage (extBase e N).continuous, fun q hq => h.2 (extBase e N q) hq⟩

private lemma essentialEquiv {q : V × E N}
    (h : q ∈ phaseEssentialSupport (a ∘ extBase e N)) :
    extBase e N q ∈ phaseEssentialSupport a := by
  refine ⟨h.1,?_⟩
  rintro ⟨G,hG,hq,hb⟩
  exact h.2 ⟨_,coneEquiv e hG,hq,fun m => boundsEquiv e (hb m)⟩

private lemma angularEquiv (h : angularLocalization Ω a) :
    angularLocalization (extBase e N ⁻¹' Ω) (a ∘ extBase e N) := by
  obtain ⟨K,hK,hs,h⟩ := h
  exact ⟨extBase e N ⁻¹' K,(extBase e N).toHomeomorph.isCompact_preimage.mpr hK,
    Set.preimage_mono hs,fun q hq hn =>
      h (extBase e N q) (tsupport_comp_subset_preimage a (extBase e N).continuous hq) hn⟩

private lemma phasePartialEquiv (j : Fin N) :
    phasePartial (φ ∘ extBase e N) j = phasePartial φ j ∘ extBase e N := by
  funext q
  simp only [phasePartial,ContinuousLinearEquiv.comp_right_fderiv,ContinuousLinearMap.comp_apply,
    Function.comp_apply,extBase,ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.refl_apply,map_zero]

private lemma criticalEquiv {q : V × E N}
    (h : q ∈ criticalSet (extBase e N ⁻¹' Ω) (φ ∘ extBase e N)) :
    extBase e N q ∈ criticalSet Ω φ := by
  refine ⟨h.1,fun j => ?_⟩
  have hj := h.2 j
  rw [phasePartialEquiv] at hj
  exact hj

private lemma liftEquiv (q : V × E N) :
    (phaseLift (φ ∘ extBase e N) q).2 =
    ((phaseLift φ (extBase e N q)).2).comp e.toContinuousLinearMap :=
  e.comp_right_fderiv (f := fun z => φ (z,q.2)) (x := q.1)

private lemma nondegenerateEquiv (h : NondegeneratePhase Ω φ) :
    NondegeneratePhase (extBase e N ⁻¹' Ω) (φ ∘ extBase e N) := by
  refine ⟨⟨coneEquiv e h.1.1,h.1.2.1.comp (extBase e N).contDiff.contDiffOn
    (Set.mapsTo_preimage _ _),fun q hq => h.1.2.2 _ hq⟩,?_⟩
  intro q hq
  obtain ⟨hi,hn⟩ := h.2 _ (criticalEquiv e hq)
  constructor
  · simp_rw [phasePartialEquiv,ContinuousLinearEquiv.comp_right_fderiv]
    let L := (extBase e N).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    exact hi.map' L.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  · rw [liftEquiv]
    intro hz
    apply hn
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    exact DFunLike.congr_fun hz v

end CoordinateTransport

open JointAnalysis.AN07 (splitCoords productOpen pullTest)
open JointAnalysis.AN11.Diagonal (split_inner split_volume)
private lemma flatRep {Ω : Set ((E n × E n) × E N)} {φ : (E n × E n) × E N → ℝ}
    {a : (E n × E n) × E N → ℂ} {m : ℝ} {K : RectangleTest Y X →L[ℂ] ℂ}
    (h : productPhaseKernel Y X Ω φ m a K) (L : DistributionSpace (productOpen Y X))
    (hl : ∀ v, ∃ w : RectangleTest Y X, L v = K w ∧ ∀ z, w (splitCoords n n z) = v z) :
    phaseKernel (productOpen Y X) (extBase (splitCoords n n) N ⁻¹' Ω)
      (φ ∘ extBase (splitCoords n n) N) m (a ∘ extBase (splitCoords n n) N) L := by
  let e := splitCoords n n
  obtain ⟨ho,hp,hloc,hc,hr⟩ := h
  have dim := e.toLinearEquiv.finrank_eq
  refine ⟨fun q hq => ⟨(ho hq).1,trivial⟩,nondegenerateEquiv e hp,
    angularEquiv e hloc,?_,?_⟩
  · rw [dim]
    exact classicalEquiv e hc
  intro χ hχ v
  obtain ⟨w,hw,he⟩ := hl v
  rw [hw]
  refine (hr χ hχ w).congr ?_
  intro ε
  refine ((split_volume n).integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => phaseCutoffKernel (if N = 0 then fun _ => 0 else φ) a χ ε z * w z)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [he]
  unfold phaseCutoffKernel
  rw [dim]
  split <;> rfl

private lemma splitLift {Ω : Set ((E n × E n) × E N)} {φ : (E n × E n) × E N → ℝ}
    (h : IsPhase Ω φ) {q : E (n+n) × E N} (hq : extBase (splitCoords n n) N q ∈ Ω)
    {ξ : E (n+n)}
    (he : ∀ z, (phaseLift (φ ∘ extBase (splitCoords n n) N) q).2 z = dot z ξ) :
    let p := extBase (splitCoords n n) N q
    fderiv ℝ (fun y => φ ((y,p.1.2),p.2)) p.1.1 =
      InnerProductSpace.toDual ℝ (E n) (splitCoords n n ξ).1 ∧
    fderiv ℝ (fun x => φ ((p.1.1,x),p.2)) p.1.2 =
      InnerProductSpace.toDual ℝ (E n) (splitCoords n n ξ).2 := by
  let e := splitCoords n n
  let p := extBase e N q
  have eq (y x : E n) : (phaseLift φ p).2 (y,x) =
      inner ℝ y (e ξ).1 + inner ℝ x (e ξ).2 := by
    have a := he (e.symm (y,x))
    rw [liftEquiv,ContinuousLinearMap.comp_apply,dot,split_inner] at a
    change (phaseLift φ p).2 (e (e.symm (y,x))) =
      inner ℝ (e (e.symm (y,x))).1 (e ξ).1 + inner ℝ (e (e.symm (y,x))).2 (e ξ).2 at a
    rwa [e.apply_symm_apply] at a
  have hd : DifferentiableAt ℝ (fun z => φ (z,p.2)) p.1 :=
    ((h.2.1.contDiffAt (h.1.1.mem_nhds hq)).differentiableAt (by simp)).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const _))
  constructor
  · have D := hd.hasFDerivAt.comp p.1.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1.1).prodMk (hasFDerivAt_const p.1.2 p.1.1))
    ext y
    refine (DFunLike.congr_fun D.fderiv y).trans ?_
    change (phaseLift φ p).2 (y,0) = inner ℝ (e ξ).1 y
    rw [eq,inner_zero_left,add_zero,real_inner_comm]
  · have D := hd.hasFDerivAt.comp p.1.2
      ((hasFDerivAt_const p.1.1 p.1.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.1.2))
    ext x
    refine (DFunLike.congr_fun D.fderiv x).trans ?_
    change (phaseLift φ p).2 (0,x) = inner ℝ (e ξ).2 x
    rw [eq,inner_zero_left,zero_add,real_inner_comm]


theorem patchWavefront (P : FioLimits.Patch Y X N) {z ξ : E (n+n)}
    (hw : (z,ξ) ∈ smoothWavefrontSet (P.K.comp expand)) :
    PatchGraph P (GraphSeparation.twist n n (z,ξ)) := by
  have hr := flatRep P.rep (P.K.comp expand) (fun v =>
    ⟨expand v,rfl,fun x => congrArg v ((splitCoords n n).symm_apply_apply x)⟩)
  obtain ⟨K,_,hu,hk⟩ := phaseWavefront.2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1
  rw [hu _ hr] at hw
  obtain ⟨q,⟨hc,ha⟩,hz,he⟩ := hk hw
  have hq := criticalEquiv (splitCoords n n) hc
  obtain ⟨h₁,h₂⟩ := splitLift P.rep.2.1.1 hq.1 he
  refine ⟨_,⟨hq,essentialEquiv (splitCoords n n) ha⟩,?_⟩
  change q.1 = z at hz
  subst z
  unfold Bolker.lift
  dsimp only at h₁ h₂
  rw [h₁,h₂]
  simp only [GraphSeparation.twist,Bolker.object,map_neg]
  rfl
open private probe probe_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02

private lemma coeffDecay (e : E (n+n) ≃L[ℝ] E n × E n)
    (v : E (n+n)) :
    1 + ‖v‖ ≤ (1 + ‖e.symm.toContinuousLinearMap‖) * (1 + ‖(2 * Real.pi) • e v‖) := by
  have h := e.symm.toContinuousLinearMap.le_opNorm (e v)
  change ‖e.symm (e v)‖ ≤ _ at h
  rw [e.symm_apply_apply] at h
  have ht : ‖e v‖ ≤ ‖(2 * Real.pi) • e v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  have h' := h.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  rw [add_mul,one_mul,mul_add,mul_one]
  linarith [norm_nonneg e.symm.toContinuousLinearMap, norm_nonneg ((2 * Real.pi) • e v)]

lemma endWavefront {K : Kernel X} (M : DistributionSpace (productOpen X X))
    (hm : ∀ χ : KernelTest X, M (pullTest ℂ (splitCoords n n) (fun _ h => h) χ) = K χ)
    {z ξ : E (n+n)} (hw : (z,ξ) ∈ smoothWavefrontSet M) :
    (splitCoords n n z, splitCoords n n ξ) ∈ Diagonal.kernelWavefront K := by
  let e := splitCoords n n
  let pull : KernelTest X →L[ℂ] TestSpace (productOpen X X) :=
    pullTest ℂ e (fun _ h => h)
  refine ⟨hw.1,fun he => hw.2.1 (e.injective (he.trans (map_zero e).symm)),?_⟩
  rintro ⟨χ,hχ,Γ,ho,hξ,hz,hs,hb⟩
  apply hw.2.2
  refine ⟨pull χ,e.continuous.continuousAt.eventually hχ,e ⁻¹' Γ,
    ⟨ho.preimage e.continuous,?_,?_⟩,hξ,?_⟩
  · exact fun h => hz (by simpa using (show e 0 ∈ Γ from h))
  · intro w hw t ht
    change e (t • w) ∈ Γ
    rw [map_smul]
    exact hs _ hw _ ht
  intro k
  obtain ⟨C,hC⟩ := hb k
  let D := 1 + ‖e.symm.toContinuousLinearMap‖
  refine ⟨D^k * C,fun w hw => ?_⟩
  let p := (2 * Real.pi) • e w
  have eq : probe (pull χ) w = pull (Diagonal.modulate χ p) := by
    ext x
    rw [probe_eq,dot,split_inner,map_smul]
    rfl
  change ‖M (probe (pull χ) w)‖ ≤ _
  rw [eq, show M (pull (Diagonal.modulate χ p)) = K _ from hm _,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖K (Diagonal.modulate χ p)‖ * (D * (1 + ‖p‖)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (coeffDecay e w) k)
        (norm_nonneg _)
    _ = D ^ k * (‖K (Diagonal.modulate χ p)‖ * (1 + ‖p‖)^k) := by rw [mul_pow,mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC p (hs _ hw _ (by positivity)))
      (by unfold D; positivity)
noncomputable section
namespace Triple
private abbrev fst (d : ℕ) := (ContinuousLinearMap.fst ℝ (E d) (E d)).comp
    (splitCoords d d).toContinuousLinearMap
private abbrev snd (d : ℕ) := (ContinuousLinearMap.snd ℝ (E d) (E d)).comp
    (splitCoords d d).toContinuousLinearMap

private abbrev join {d i j : ℕ} (f : E d →L[ℝ] E i) (g : E d →L[ℝ] E j) :=
  (splitCoords i j).symm.toContinuousLinearMap.comp (f.prod g)

/-- Send ((a,b),(y,x)) to (((a,y),(x,b)),(y,x)). -/
def duplicate (n : ℕ) : E ((n+n)+(n+n)) →L[ℝ] E (((n+n)+(n+n))+(n+n)) :=
  let l := fst (n+n)
  let r := snd (n+n)
  join (join (join ((fst n).comp l) ((fst n).comp r))
    (join ((snd n).comp r) ((snd n).comp l))) r

local notation "e" => splitCoords n n
local notation "s" => splitCoords (n+n) (n+n)
local notation "t" => splitCoords ((n+n)+(n+n)) (n+n)

lemma duplicate_eq (u : E ((n+n)+(n+n))) :
    t (duplicate n u) =
      ((s).symm ((e).symm ((e (s u).1).1,(e (s u).2).1),
        (e).symm ((e (s u).2).2,(e (s u).1).2)),(s u).2) :=
  (t).apply_symm_apply _


private lemma splitAny {i j : ℕ} (x y : E (i+j)) :
    inner ℝ x y = inner ℝ (splitCoords i j x).1 (splitCoords i j y).1 +
      inner ℝ (splitCoords i j x).2 (splitCoords i j y).2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Fin.sum_univ_add]
  rfl

lemma maps : Set.MapsTo (duplicate n) (productOpen (productOpen Y X) (productOpen Y X))
    (productOpen (productOpen (productOpen Y Y) (productOpen X X)) (productOpen Y X)) := by
  intro z hz
  change (t (duplicate n z)).1 ∈ productOpen (productOpen Y Y) (productOpen X X) ∧
    (t (duplicate n z)).2 ∈ productOpen Y X
  rw [duplicate_eq]
  refine ⟨?_,hz.2⟩
  change (s ((s).symm _)).1 ∈ productOpen Y Y ∧ (s ((s).symm _)).2 ∈ productOpen X X
  rw [ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · change e ((e).symm _) ∈ (Y : Set _) ×ˢ (Y : Set _)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hz.1.1,hz.2.1⟩
  · change e ((e).symm _) ∈ (X : Set _) ×ˢ (X : Set _)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hz.2.2,hz.1.2⟩

lemma adjoint (u : E (((n+n)+(n+n))+(n+n))) :
    let k := e (s (t u).1).1
    let h := e (s (t u).1).2
    let p := e (t u).2
    s ((duplicate n).adjoint u) =
      ((e).symm (k.1,h.2),(e).symm (k.2 + p.1,h.1 + p.2)) := by
  intro k h p
  rw [← ContinuousLinearEquiv.eq_symm_apply]
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,splitAny u,duplicate_eq]
  simp only [split_inner,ContinuousLinearEquiv.apply_symm_apply,k,h,p,inner_add_left]
  ring
open JointAnalysis.AN11 (IteratedPairing tensorProduct tensorWavefront noncharacteristicPullback)
open JointAnalysis.AN11.Expected (wavefrontSetZeroValue IsPullbackLimit)

abbrev ends (Y X : Opens (E n)) :=
  productOpen (productOpen Y Y) (productOpen X X)
abbrev outer (Y X : Opens (E n)) :=
  productOpen (productOpen Y X) (productOpen Y X)
abbrev space (Y X : Opens (E n)) :=
  productOpen (ends Y X) (productOpen Y X)

variable {K : Kernel Y} {H : Kernel X} {P : FioLimits.Patch Y X N}
  {B : DistributionSpace (ends Y X)} {C : DistributionSpace (space Y X)}

structure TensorData (P : FioLimits.Patch Y X N) (K : Kernel Y) (H : Kernel X)
    (B : DistributionSpace (ends Y X)) (C : DistributionSpace (space Y X)) : Prop where
  first : IteratedPairing (s).symm (GraphSeparation.flat K) (GraphSeparation.flat H) B
  second : IteratedPairing (t).symm B (P.K.comp expand) C

lemma existsTensor (P : FioLimits.Patch Y X N) (K : Kernel Y) (H : Kernel X) :
    ∃ B C, TensorData P K H B C := by
  obtain ⟨B,hB,_⟩ := tensorProduct _ _ _ _ (GraphSeparation.flat K) (GraphSeparation.flat H)
  obtain ⟨C,hC,_⟩ := tensorProduct _ _ _ _ B (P.K.comp expand)
  exact ⟨B,C,hB,hC⟩

def Edge (K : Kernel Y) (a y α τ : E n) :=
  ((a,y),(α,τ)) ∈ Diagonal.kernelWavefront K ∨ α = 0 ∧ τ = 0

lemma Edge.opposite {a y α τ : E n} (h : Edge K a y α τ) (hk : IsProperPsi 0 K) :
    τ = -α := by
  rcases h with h|⟨rfl,rfl⟩
  · exact (Diagonal.containment hk _ h).2.1
  · simp

lemma edge {z ξ : E (n+n)} (h : (z,ξ) ∈ wavefrontSetZeroValue (GraphSeparation.flat K)) :
    Edge K (e z).1 (e z).2 (e ξ).1 (e ξ).2 := by
  rcases h with h|h
  · exact Or.inl (endWavefront (K := K) (GraphSeparation.flat K)
      (fun χ => congrArg K (KernelPairing.expand_flatten χ)) h)
  · have he : ξ = 0 := h.2
    right
    rw [he,map_zero]
    exact ⟨rfl,rfl⟩

lemma twoEdges {z ξ : E ((n+n)+(n+n))}
    (hB : IteratedPairing (s).symm (GraphSeparation.flat K) (GraphSeparation.flat H) B)
    (h : (z,ξ) ∈ wavefrontSetZeroValue B) :
    Edge K (e (s z).1).1 (e (s z).1).2 (e (s ξ).1).1 (e (s ξ).1).2 ∧
    Edge H (e (s z).2).1 (e (s z).2).2 (e (s ξ).2).1 (e (s ξ).2).2 := by
  rcases h with h|h
  · obtain ⟨_,hk,hh⟩ := tensorWavefront hB _ _ h
    exact ⟨edge hk,edge hh⟩
  · have he : ξ = 0 := h.2
    rw [he,map_zero]
    simp [Edge]

lemma threeEdges (D : TensorData P K H B C) {z : E ((n+n)+(n+n))}
    {u : E (((n+n)+(n+n))+(n+n))}
    (hw : (duplicate n z,u) ∈ smoothWavefrontSet C) :
    let a := e (s z).1
    let b := e (s z).2
    let k := e (s (t u).1).1
    let l := e (s (t u).1).2
    let p := e (t u).2
    Edge K a.1 b.1 k.1 k.2 ∧ Edge H b.2 a.2 l.1 l.2 ∧
    (PatchGraph P ((b.1,p.1),(b.2,-p.2)) ∨ p.1 = 0 ∧ p.2 = 0) := by
  obtain ⟨_,h₁,h₂⟩ := tensorWavefront D.second _ _ hw
  have a := twoEdges D.first h₁
  simp only [duplicate_eq,ContinuousLinearEquiv.apply_symm_apply] at a
  refine ⟨a.1,a.2,?_⟩
  rw [duplicate_eq] at h₂
  rcases h₂ with h|h
  · exact Or.inl (patchWavefront P h)
  · have eq : (t u).2 = 0 := h.2
    right
    rw [eq,map_zero]
    exact ⟨rfl,rfl⟩

lemma noCancellation (D : TensorData P K H B C) (hk : IsProperPsi 0 K)
    (hh : IsProperPsi 0 H) {z : E ((n+n)+(n+n))}
    {u : E (((n+n)+(n+n))+(n+n))}
    (hw : (duplicate n z,u) ∈ smoothWavefrontSet C) :
    (duplicate n).adjoint u ≠ 0 := by
  intro hu
  obtain ⟨a,b,_⟩ := threeEdges D hw
  have ak := a.opposite hk
  have bh := b.opposite hh
  have E := adjoint u
  rw [hu,map_zero] at E
  have fst0 := congrArg (fun p => e (Prod.fst p)) E.symm
  have snd0 := congrArg (fun p => e (Prod.snd p)) E.symm
  simp only [map_zero,ContinuousLinearEquiv.apply_symm_apply,
    Prod.zero_eq_mk,Prod.mk.injEq] at fst0 snd0
  rw [fst0.1,neg_zero] at ak
  have bh' := neg_eq_zero.mp (bh.symm.trans fst0.2)
  rw [ak,bh',zero_add,zero_add] at snd0
  apply hw.2.1
  apply (t).injective
  rw [map_zero]
  apply Prod.ext
  · apply (s).injective
    change s _ = s 0
    rw [map_zero]
    apply Prod.ext
    · apply (e).injective
      change e _ = e 0
      rw [map_zero]
      exact Prod.ext fst0.1 ak
    · apply (e).injective
      change e _ = e 0
      rw [map_zero]
      exact Prod.ext bh' fst0.2
  · apply (e).injective
    change e _ = e 0
    rw [map_zero]
    exact Prod.ext snd0.1 snd0.2

lemma verticalMatch (D : TensorData P K H B C)
    {z : E ((n+n)+(n+n))} {u : E (((n+n)+(n+n))+(n+n))}
    (hw : (duplicate n z,u) ∈ smoothWavefrontSet C)
    {w : E (n+n)} (h : s ((duplicate n).adjoint u) = (w,0)) :
    AugmentedMatch P K H ((s z).1,w) := by
  obtain ⟨a,b,c⟩ := threeEdges D hw
  rw [adjoint] at h
  have h₁ := congrArg (fun p => e (Prod.fst p)) h
  have h₂ := congrArg (fun p => e (Prod.snd p)) h
  simp only [ContinuousLinearEquiv.apply_symm_apply,map_zero,Prod.zero_eq_mk,Prod.mk.injEq] at h₁ h₂
  have hK := eq_neg_of_add_eq_zero_left h₂.1
  have hH := eq_neg_of_add_eq_zero_left h₂.2
  have e₁ := congrArg Prod.fst h₁
  have e₂ := congrArg Prod.snd h₁
  dsimp only at e₁ e₂
  rw [e₁,hK] at a
  rw [e₂,hH] at b
  refine ⟨_,_,_,_,c.imp_right (fun h => ⟨h.1,neg_eq_zero.mpr h.2⟩),?_,b⟩
  exact a.imp_right (fun h => ⟨h.1,neg_eq_zero.mp h.2⟩)

theorem productKernel (D : TensorData P K H B C) (hk : IsProperPsi 0 K)
    (hh : IsProperPsi 0 H) :
    ∃ W : DistributionSpace (outer Y X), IsPullbackLimit (duplicate n) C W ∧
      ∀ z w, (z,(s).symm (w,0)) ∈ smoothWavefrontSet W →
        AugmentedMatch P K H ((s z).1,w) := by
  obtain ⟨W,hW,_,_,_,wf⟩ := noncharacteristicPullback (duplicate n) C
    (maps (X := X) (Y := Y)) (duplicate n).contDiff.contDiffOn (by
      intro z _ u hw
      rw [ContinuousLinearMap.fderiv]
      exact noCancellation D hk hh hw)
  refine ⟨W,hW,fun z w hw => ?_⟩
  obtain ⟨u,hu,eq⟩ := wf _ _ hw
  rw [ContinuousLinearMap.fderiv] at eq
  exact verticalMatch D hu (by rw [eq,ContinuousLinearEquiv.apply_symm_apply])


/-- Modulation of a tensor test factors, in MathGenome's 2π convention. -/
lemma modProduct (v : TestSpace Y) (u : TestSpace X) (ξ : E (n+n)) :
    probe (flatten (productTest v u)) ξ =
      flatten (productTest (probe v (e ξ).1) (probe u (e ξ).2)) := by
  ext z
  rw [probe_eq]
  change _ * (v (e z).1 * u (e z).2) =
    probe v (e ξ).1 (e z).1 * probe u (e ξ).2 (e z).2
  rw [probe_eq,probe_eq,dot,split_inner,map_smul]
  simp only [dot,Prod.smul_fst,Prod.smul_snd,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

lemma verticalProbe (v u : TestSpace X) (ξ : E n) :
    probe (flatten (productTest v u)) ((e).symm (ξ,0)) = flatten (productTest (probe v ξ) u) := by
  have hz : probe u 0 = u := by
    ext x
    simp [probe_eq,dot]
  rw [modProduct,ContinuousLinearEquiv.apply_symm_apply,hz]

private lemma verticalNorm (ξ : E n) : ‖(e).symm (ξ,0)‖ = ‖ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,split_inner,ContinuousLinearEquiv.apply_symm_apply,
    inner_zero_left,add_zero,real_inner_self_eq_norm_sq]

lemma verticalDecay (W : DistributionSpace (productOpen X X))
    (h : ∀ z w, (z,(e).symm (w,0)) ∉ smoothWavefrontSet W)
    (b : TestSpace (productOpen X X)) :
    JointAnalysis.AN11.RapidDecayOn
      (fun ξ => W (probe b ((e).symm (ξ,0)))) {0}ᶜ := by
  let L := Metric.sphere (0 : E (n+n)) 1 ∩ {w | (e w).2 = 0}
  have hc : IsClosed L := Metric.isClosed_sphere.inter
    (isClosed_eq (e).continuous.snd continuous_const)
  have hd : Disjoint (tsupport b ×ˢ L) (smoothWavefrontSet W) := by
    apply Set.disjoint_left.mpr
    rintro ⟨z,w⟩ hz hw
    apply h z (e w).1
    have he : (e w).2 = 0 := hz.2.2
    rwa [← he,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]
  intro k
  obtain ⟨C,hC⟩ := JointAnalysis.AN11.wavefrontCutoffDecay W _ L
    b.hasCompactSupport b.tsupport_subset hc Set.inter_subset_left hd b Set.Subset.rfl k
  refine ⟨C,fun ξ hξ => ?_⟩
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have mem : (e).symm (‖ξ‖⁻¹ • ξ,0) ∈ L := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,verticalNorm,norm_smul,
        Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    · change (e ((e).symm _)).2 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply]
  have eq : (e).symm (ξ,0) = ‖ξ‖ • (e).symm (‖ξ‖⁻¹ • ξ,0) := by
    rw [← map_smul,Prod.smul_mk,smul_inv_smul₀ hp.ne',smul_zero]
  have a := hC _ ⟨_,mem,_,hp,eq⟩
  rw [verticalNorm] at a
  exact a

def Evaluates (P : FioLimits.Patch Y X N)
    (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y)
    (W : DistributionSpace (outer Y X)) : Prop :=
  ∀ (v : TestSpace Y) (u : TestSpace X) (b : TestSpace Y) (c : TestSpace X),
    W (flatten (productTest (flatten (productTest v u)) (flatten (productTest b c)))) =
      phaseAction P.K (cutTest c (U u)) (cutTest b (Q v))

lemma projectedSmooth {U : TestSpace X →L[ℂ] TestSpace X} {Q : TestSpace Y →L[ℂ] TestSpace Y}
    {M : DistributionSpace (productOpen Y X)} (hm : RepresentsPatch P U Q M)
    {W : DistributionSpace (outer Y X)} (hev : Evaluates P U Q W)
    (h : ∀ z w, (z,(s).symm (w,0)) ∉ smoothWavefrontSet W) :
    smoothWavefrontSet M = ∅ := by
  obtain ⟨L,R,hL,hY,hR,hX,hs⟩ := P.properSupport
  obtain ⟨b,hb⟩ := ProperAction.compact_cutoff hL hY
  obtain ⟨c,hc⟩ := ProperAction.compact_cutoff hR hX
  let ρ := flatten (productTest b c)
  have eval (v : TestSpace Y) (u : TestSpace X) :
      W (flatten (productTest (flatten (productTest v u)) ρ)) = M (flatten (productTest v u)) := by
    rw [← hm]
    refine (hev v u b c).trans (patchCongr P ?_ ?_)
    · intro q hq
      change c q.1.2 * U u q.1.2 = U u q.1.2
      rw [(hc _ (hs hq).1.2).self_of_nhds,one_mul]
    · intro q hq
      change b q.1.1 * Q v q.1.1 = Q v q.1.1
      rw [(hb _ (hs hq).1.1).self_of_nhds,one_mul]
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨z,ξ⟩ hz
  obtain ⟨v,hv⟩ := ProperAction.compact_cutoff (U := Y) (isCompact_singleton (x := (e z).1))
    (Set.singleton_subset_iff.mpr hz.1.1)
  obtain ⟨u,hu⟩ := ProperAction.compact_cutoff (U := X) (isCompact_singleton (x := (e z).2))
    (Set.singleton_subset_iff.mpr hz.1.2)
  let a := flatten (productTest v u)
  apply hz.2.2
  refine ⟨a,?_,{0}ᶜ,⟨isClosed_singleton.isOpen_compl,fun he => he rfl,
    fun _ hw _ ht => smul_ne_zero ht.ne' hw⟩,hz.2.1,?_⟩
  · filter_upwards [(e).continuous.fst.continuousAt.eventually (hv _ rfl),
      (e).continuous.snd.continuousAt.eventually (hu _ rfl)] with w h₁ h₂
    change v (e w).1 * u (e w).2 = 1
    rw [h₁,h₂,mul_one]
  · have hr := verticalDecay W h (flatten (productTest a ρ))
    have eq : (fun ξ => W (probe (flatten (productTest a ρ)) ((s).symm (ξ,0)))) =
        JointAnalysis.AN11.localizedFourier M a := by
      funext w
      change _ = M (probe a w)
      rw [verticalProbe]
      unfold a
      rw [modProduct,eval]
    rwa [eq] at hr

/-- Tensor testing of the noncharacteristic pullback is the remaining
identification. No wavefront or Sobolev estimate is assumed here. -/
def PullbackPairing : Prop :=
  ∀ {n N : ℕ} {X Y : Opens (E n)} (P : FioLimits.Patch Y X N)
    (K : Kernel Y) (H : Kernel X), IsProperPsi 0 K → IsProperPsi 0 H →
    ∀ (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y),
    (∀ u v, kernelAction H u v = testPairing (U u) v) →
    (∀ u v, kernelAction K u v = testPairing (Q v) u) →
    ∀ B C, TensorData P K H B C →
    ∀ W : DistributionSpace (outer Y X), IsPullbackLimit (duplicate n) C W →
      Evaluates P U Q W

theorem smoothOfPairing (pair : PullbackPairing) : PatchSmoothing := by
  intro n N X Y P K H hK hH G hsep hG U Q hu hq δ χ
  obtain ⟨M,hM⟩ := compositeExists P U Q
  obtain ⟨B,C,D⟩ := existsTensor P K H
  obtain ⟨W,hW,matchW⟩ := productKernel D hK hH
  have hw : smoothWavefrontSet M = ∅ := by
    apply projectedSmooth hM (pair P K H hK hH U Q hu hq B C D W hW)
    intro z w hz
    have hn : w ≠ 0 := by
      intro he
      apply hz.2.1
      rw [he,← Prod.zero_eq_mk,map_zero]
    obtain ⟨y,x,η,ξ,hp,h₁,h₂⟩ := removeZeroLegs P hK hH _ hn (matchW z w hz)
    obtain ⟨hy,he,hleft⟩ := Diagonal.containment hK _ h₁
    have hr := (Diagonal.containment hH _ h₂).2.2
    change (splitCoords n n (splitCoords (n+n) (n+n) z).1).1 = y at hy
    change -η = -(splitCoords n n w).1 at he
    change ((splitCoords n n (splitCoords (n+n) (n+n) z).1).1,
      (splitCoords n n w).1) ∈ kernelMicrosupport K at hleft
    rw [hy,← neg_injective he] at hleft
    exact hr.2.2 ((hsep ((y,η),(x,ξ)) (hG _ hp)).2.2 hleft)
  obtain ⟨k,hk⟩ := localRectangle M hw δ χ
  exact ⟨k,fun v u => (hM _ _).trans (hk v u)⟩

theorem reduceToPairing (weight : GraphWeight.Expected.weighted)
    (pair : PullbackPairing) : Expected.microlocal :=
  reduceToPatch weight (smoothOfPairing pair)
open P102.U4 (WholeTests localConvolution convolutionDomain convolutionTest localConvolution_pairing)
open P102.U4.Mollification (scaledKernel scaledKernel_apply eventuallyAdmissible)
open private cutoff_agrees from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackLimit
open JointAnalysis.AN11 (localize_spec)
open JointAnalysis.AN11.Diagonal (split_volume)
variable {i j : ℕ} {V : Opens (E i)} {Z : Opens (E j)}

lemma testedLimit {F : E i → E j} (hF : Continuous F) (hm : Set.MapsTo F V Z)
    {A : DistributionSpace Z} {B : DistributionSpace V} (h : IsPullbackLimit F A B)
    (φ : TestSpace V) (ρ : WholeTests j ℂ) (hi : (∫ x, ρ x) = 1) :
    Tendsto (fun ε => ∫ x, localConvolution A (scaledKernel ρ ε) (F x) * φ x)
      (𝓝[>] 0) (𝓝 (B φ)) := by
  have hc := φ.hasCompactSupport.image hF
  obtain ⟨a,ha⟩ := ProperAction.compact_cutoff (U := Z) hc
    (Set.image_subset_iff.mpr (fun x hx => hm (φ.tsupport_subset hx)))
  have ag := cutoff_agrees A a ha
  apply (h φ _ (localize_spec A a).1 ag ρ hi).congr'
  obtain ⟨O,hO,hZ,he⟩ := ag
  filter_upwards [eventuallyAdmissible j ℂ O ρ ⟨_,hc⟩ hO] with ε hε
  obtain ⟨_,hs,hd⟩ := hε
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · have he' := hd (hs ⟨x,hx,rfl⟩)
    have hu : F x ∈ convolutionDomain Z (scaledKernel ρ ε) := fun y hy => hZ (he' y hy)
    have ht : F x ∈ convolutionDomain ⊤ (scaledKernel ρ ε) := fun _ _ => trivial
    rw [localConvolution_pairing _ _ _ _ _ _ ht,localConvolution_pairing _ _ _ A _ _ hu]
    exact congrArg (· * φ x) (he _ (convolutionTest _ _ he').tsupport_subset _ (fun _ => rfl))
  · simp [image_eq_zero_of_notMem_tsupport hx]

def tensorBump (ρ : WholeTests i ℂ) (σ : WholeTests j ℂ) : WholeTests (i+j) ℂ :=
  let b := flatten (productTest ρ σ)
  ⟨b,b.contDiff,b.hasCompactSupport,Set.subset_univ _⟩

lemma bumpMass {ρ : WholeTests i ℂ} {σ : WholeTests j ℂ}
    (hr : (∫ x, ρ x) = 1) (hs : (∫ y, σ y) = 1) :
    (∫ z, tensorBump ρ σ z) = 1 := by
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ (E i) (E j)
  let L := ((splitCoords i j).trans A.symm).toLinearEquiv.isometryOfInner (by
    intro x y
    change inner ℝ (splitCoords i j x).1 (splitCoords i j y).1 +
      inner ℝ (splitCoords i j x).2 (splitCoords i j y).2 = inner ℝ x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    rw [Fin.sum_univ_add (a := i) (b := j)]
    rfl)
  have vol : MeasurePreserving (splitCoords i j) :=
    (WithLp.volume_preserving_ofLp _ _).comp L.measurePreserving
  exact (vol.integral_comp (splitCoords i j).toHomeomorph.measurableEmbedding
    (fun p => ρ p.1 * σ p.2)).trans ((integral_prod_mul ρ σ).trans (by rw [hr,hs,one_mul]))

lemma factorConv {A : DistributionSpace V} {B : DistributionSpace Z}
    {C : DistributionSpace (productOpen V Z)}
    (h : IteratedPairing (splitCoords i j).symm A B C)
    (ρ : WholeTests i ℂ) (σ : WholeTests j ℂ) {ε : ℝ} (he : 0 < ε)
    (p : E (i+j)) (hp : p ∈ convolutionDomain (productOpen V Z) (scaledKernel (tensorBump ρ σ) ε))
    (hx : (splitCoords i j p).1 ∈ convolutionDomain V (scaledKernel ρ ε))
    (hy : (splitCoords i j p).2 ∈ convolutionDomain Z (scaledKernel σ ε)) :
    localConvolution C (scaledKernel (tensorBump ρ σ) ε) p =
      localConvolution A (scaledKernel ρ ε) (splitCoords i j p).1 *
      localConvolution B (scaledKernel σ ε) (splitCoords i j p).2 := by
  rw [localConvolution_pairing _ _ _ C _ _ hp,localConvolution_pairing _ _ _ A _ _ hx,
    localConvolution_pairing _ _ _ B _ _ hy]
  apply JointAnalysis.AN11.Tensor.separated h
  intro x y
  have hb (w) : tensorBump ρ σ w = ρ (splitCoords i j w).1 * σ (splitCoords i j w).2 := rfl
  change scaledKernel (tensorBump ρ σ) ε (p - (splitCoords i j).symm (x,y)) =
    scaledKernel ρ ε ((splitCoords i j p).1 - x) * scaledKernel σ ε ((splitCoords i j p).2 - y)
  simp only [scaledKernel_apply _ he.ne',hb,map_smul,map_sub,ContinuousLinearEquiv.apply_symm_apply,
    Complex.real_smul,pow_add,mul_inv,Complex.ofReal_mul,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
    Prod.snd_sub]
  exact mul_mul_mul_comm _ _ _ _

lemma domainOver {F : E i → E j} (hf : Continuous F) (hm : Set.MapsTo F V Z)
    (φ : TestSpace V) (ρ : WholeTests j ℂ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport φ, F x ∈ convolutionDomain Z (scaledKernel ρ ε) := by
  have hc := φ.hasCompactSupport.image hf
  filter_upwards [eventuallyAdmissible j ℂ Z ρ ⟨_,hc⟩
    (Set.image_subset_iff.mpr (fun x hx => hm (φ.tsupport_subset hx)))] with ε hε
  obtain ⟨_,hs,hd⟩ := hε
  exact fun x hx => hd (hs ⟨x,hx,rfl⟩)


/-- Use three independent unit-mass kernels. The middle factor need not
use the same regularizer as the end factors. -/
theorem tripleLimit (D : TensorData P K H B C)
    {W : DistributionSpace (outer Y X)} (hw : IsPullbackLimit (duplicate n) C W)
    (φ : TestSpace (outer Y X)) (ρ σ τ : WholeTests (n+n) ℂ)
    (hr : (∫ x, ρ x) = 1) (hs : (∫ x, σ x) = 1) (ht : (∫ x, τ x) = 1) :
    Tendsto (fun ε => ∫ z,
      localConvolution (GraphSeparation.flat K) (scaledKernel ρ ε) (GraphSeparation.left n n z) *
      localConvolution (GraphSeparation.flat H) (scaledKernel σ ε) (GraphSeparation.right n n z) *
      localConvolution (P.K.comp expand) (scaledKernel τ ε) (s z).2 * φ z)
      (𝓝[>] 0) (𝓝 (W φ)) := by
  let F := fun z => (t (duplicate n z)).1
  let G := fun z => (t (duplicate n z)).2
  let L := fun z => (s (F z)).1
  let R := fun z => (s (F z)).2
  have hf : Continuous F := ((t).continuous.comp (duplicate n).continuous).fst
  have hg : Continuous G := ((t).continuous.comp (duplicate n).continuous).snd
  have hl : Continuous L := ((s).continuous.comp hf).fst
  have hR : Continuous R := ((s).continuous.comp hf).snd
  have hF : Set.MapsTo F (outer Y X) (ends Y X) := fun _ h => (maps h).1
  have hG : Set.MapsTo G (outer Y X) (productOpen Y X) := fun _ h => (maps h).2
  have hL : Set.MapsTo L (outer Y X) (productOpen Y Y) := fun _ h => (hF h).1
  have hR' : Set.MapsTo R (outer Y X) (productOpen X X) := fun _ h => (hF h).2
  apply (testedLimit (duplicate n).continuous maps hw φ _ (bumpMass (bumpMass hr hs) ht)).congr'
  filter_upwards [self_mem_nhdsWithin,
    domainOver (duplicate n).continuous maps φ (tensorBump (tensorBump ρ σ) τ),
    domainOver hf hF φ (tensorBump ρ σ),domainOver hg hG φ τ,
    domainOver hl hL φ ρ,domainOver hR hR' φ σ] with ε (hε : 0 < ε) h₀ h₁ h₂ h₃ h₄
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · rw [factorConv D.second _ _ hε _ (h₀ z hz) (h₁ z hz) (h₂ z hz),
      factorConv D.first _ _ hε _ (h₁ z hz) (h₃ z hz) (h₄ z hz)]
    simp only [F,duplicate_eq,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hz]
-- Regularization on converging sequences
open P102.U4 (stageInclusion FixedSupport coordinateSupSeminorm testMultiplier)
open P102.U4.Mollification (reflectedSmoothing)
open JointAnalysis.AN07 (BoundedSets.convergent_sequence_bounded D02_07.boundedCriterion
  D02_07.sequenceCriterion productCompact productStage productStage_bound)
open JointAnalysis.AN11 (reflectedEstimate RealKernel regularization regularize complexKernel)
open scoped Topology
variable {ε : ℕ → ℝ}

lemma varyingApprox (ρ : WholeTests i ℂ) (hs : tsupport ρ ⊆ Metric.closedBall 0 1)
    (hi : (∫ x, ρ x) = 1) (he : Tendsto ε atTop (𝓝[>] 0))
    {u : ℕ → TestSpace V} {v : TestSpace V} (hu : Tendsto u atTop (𝓝 v)) :
    ∃ w : ℕ → TestSpace V, Tendsto w atTop (𝓝 v) ∧
      ∀ᶠ l in atTop, ∀ x, w l x = reflectedSmoothing (scaledKernel ρ (ε l)) (u l) x := by
  classical
  obtain ⟨K,hK,S,hS,hb⟩ := (JointAnalysis.AN07.D02_07.boundedCriterion i ℂ V _).mp
    (JointAnalysis.AN07.BoundedSets.convergent_sequence_bounded ℝ _ _ _ hu)
  have lifts (l : ℕ) : ∃ f ∈ S, stageInclusion ℂ hK f = u l := by
    have h := Set.mem_range_self (f := u) l
    rw [hS] at h
    exact h
  choose f hf hval using lifts
  obtain ⟨L',hc,hkl,hl⟩ := exists_compact_between K.isCompact V.isOpen hK
  let L : Compacts (E i) := ⟨L',hc⟩
  let I := ∫ z, ‖z‖ * ‖ρ z‖
  have ev : ∀ᶠ l in atTop, ∃ δ : FixedSupport i ℂ L,
      (∀ x, δ x = reflectedSmoothing (scaledKernel ρ (ε l)) (u l) x - u l x) ∧
      ∀ m, coordinateSupSeminorm ℂ L m δ ≤
        Real.sqrt i * ε l * coordinateSupSeminorm ℂ K (m+1) (f l) * I := by
    filter_upwards [he.eventually (reflectedEstimate i ℂ ρ ρ.contDiff hs hi K L hkl),
      he.eventually self_mem_nhdsWithin] with l ha (hε : 0 < ε l)
    obtain ⟨ψ,δ,hψ,hδ,hbound⟩ := ha (f l)
    refine ⟨δ,?_,hbound⟩
    intro x
    rw [hδ,hψ,← hval l,reflectedSmoothing,← integral_add_left_eq_self
      (fun y => scaledKernel ρ (ε l) (y-x) * stageInclusion ℂ hK (f l) y) x]
    simp only [add_sub_cancel_left,scaledKernel_apply ρ hε.ne']
    rfl
  obtain ⟨S,hm,hgood⟩ := eventually_iff_exists_mem.mp ev
  choose! δ hδ' using hgood
  have hδ := (eventually_mem_set.mpr hm).mono hδ'
  have ht : Tendsto δ atTop (𝓝 0) := by
    apply ((JointAnalysis.AN07.TestStages.stages i ℂ L).2.2.tendsto_nhds δ 0).mpr
    intro m η hη
    obtain ⟨A,hA⟩ := hb (m+1)
    have hlim : Tendsto (fun l => Real.sqrt i * ε l * A * I) atTop (𝓝 0) := by
      simpa using (((tendsto_nhdsWithin_iff.mp he).1.const_mul (Real.sqrt i)).mul_const A).mul_const I
    filter_upwards [hδ,he.eventually self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds hη)]
      with l hd (hε : 0 < ε l) he'
    rw [sub_zero]
    exact lt_of_le_of_lt ((hd.2 m).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA (Set.mem_image_of_mem _ (hf l))) (by positivity))
      (integral_nonneg fun _ => by positivity))) he'
  refine ⟨fun l => stageInclusion ℂ (K := L) hl (δ l) + u l,?_,?_⟩
  · simpa only [Function.comp_def,map_zero,zero_add] using
      (((stageInclusion ℂ (K := L) hl).continuous.continuousAt.tendsto.comp ht).add hu)
  · filter_upwards [hδ] with l hd x
    exact (congrArg (· + u l x) (hd.1 x)).trans (sub_add_cancel _ _)

open JointAnalysis.AN07.D02_07 (sequenceCriterion boundedCriterion)
open JointAnalysis.AN07.BoundedSets (convergent_sequence_bounded)

lemma productZero {u : ℕ → TestSpace V} {v : ℕ → TestSpace Z} {w : TestSpace Z}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun l => flatten (productTest (u l) (v l))) atTop (𝓝 0) ∧
    Tendsto (fun l => flatten (productTest (v l) (u l))) atTop (𝓝 0) := by
  obtain ⟨K,hK,f,rfl,hf⟩ := (sequenceCriterion i ℂ V u).mp hu
  obtain ⟨L,hL,S,hS,hb⟩ := (boundedCriterion j ℂ Z _).mp
    (convergent_sequence_bounded ℝ _ _ _ hv)
  have lifts (l : ℕ) : ∃ g ∈ S, stageInclusion ℂ hL g = v l := by
    have h := Set.mem_range_self (f := v) l
    rw [hS] at h
    exact h
  choose g hg hval using lifts
  have ht (m : ℕ) : Tendsto (fun l => coordinateSupSeminorm ℂ K m (f l) *
      coordinateSupSeminorm ℂ L m (g l)) atTop (𝓝 0) := by
    obtain ⟨A,hA⟩ := hb m
    exact squeeze_zero (fun _ => mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      (fun l => mul_le_mul_of_nonneg_left (hA (Set.mem_image_of_mem _ (hg l))) (apply_nonneg _ _))
      (by simpa using (hf m).mul_const A)
  have eq : v = stageInclusion ℂ hL ∘ g := (funext hval).symm
  rw [eq]
  constructor
  · apply (sequenceCriterion _ _ _ _).mpr
    refine ⟨productCompact K L,fun _ h => ⟨hK h.1,hL h.2⟩,fun l => productStage (f l) (g l),
      rfl,fun m => ?_⟩
    exact squeeze_zero (fun _ => apply_nonneg _ _) (fun _ => productStage_bound _ _ m) (ht m)
  · apply (sequenceCriterion _ _ _ _).mpr
    refine ⟨productCompact L K,fun _ h => ⟨hL h.1,hK h.2⟩,fun l => productStage (g l) (f l),
      rfl,fun m => ?_⟩
    exact squeeze_zero (fun _ => apply_nonneg _ _) (fun l =>
      (productStage_bound (g l) (f l) m).trans_eq (mul_comm _ _)) (ht m)

lemma productLimit {u : ℕ → TestSpace V} {v : ℕ → TestSpace Z} {a : TestSpace V}
    {b : TestSpace Z} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun l => flatten (productTest (u l) (v l))) atTop (𝓝 (flatten (productTest a b))) := by
  have ha : Tendsto (fun l => u l - a) atTop (𝓝 0) := by simpa using hu.sub_const a
  have hb : Tendsto (fun l => v l - b) atTop (𝓝 0) := by simpa using hv.sub_const b
  have h₁ := (productZero ha hv).1
  have h₂ := (productZero hb (tendsto_const_nhds (x := a))).2
  have h := (h₁.add h₂).add (tendsto_const_nhds (x := flatten (productTest a b)))
  rw [zero_add,zero_add] at h
  apply h.congr
  intro l
  ext z
  let p := splitCoords i j z
  change (u l p.1 - a p.1) * v l p.2 + a p.1 * (v l p.2 - b p.2) +
    a p.1 * b p.2 = u l p.1 * v l p.2
  ring

lemma middleLimit (T : DistributionSpace V) (ρ : RealKernel i)
    (hn : ∀ x, 0 ≤ ρ x) (hi : (∫ x, ρ x) = 1) (hs : tsupport ρ ⊆ Metric.closedBall 0 1)
    (he : Tendsto ε atTop (𝓝[>] 0))
    {u : ℕ → TestSpace V} {v : TestSpace V} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun l => ∫ x, regularize T ρ (ε l) x * u l x) atTop (𝓝 (T v)) := by
  have hb := convergent_sequence_bounded ℝ _ _ _ hu
  have h0 : Tendsto (fun l => (∫ x, regularize T ρ (ε l) x * u l x) - T (u l))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [he.eventually ((regularization V T ρ hn hi hs).2.2.1 _ hb η hη)] with l h
    rw [dist_zero_right]
    exact (h _ (Set.mem_range_self l)).2.2
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    h0.add (T.continuous.continuousAt.tendsto.comp hu)

open P102.U4.Mollification (integralPairing)
open P102.U4 (localConvolution_smooth localConvolution_openDomain)

lemma endEval (K : Kernel X) (ρ : WholeTests n ℂ) {r : ℝ} (hr : 0 < r)
    {x y : E n} (hx : x ∈ convolutionDomain X (scaledKernel ρ r))
    (hy : y ∈ convolutionDomain X (scaledKernel ρ r))
    (hz : (e).symm (x,y) ∈ convolutionDomain (productOpen X X)
      (scaledKernel (tensorBump ρ ρ) r)) :
    localConvolution (GraphSeparation.flat K) (scaledKernel (tensorBump ρ ρ) r)
      ((e).symm (x,y)) =
      kernelAction K (convolutionTest _ _ hy) (convolutionTest _ _ hx) := by
  rw [localConvolution_pairing _ _ _ _ _ _ hz]
  apply congrArg K
  ext z
  change scaledKernel (tensorBump ρ ρ) r ((e).symm (x,y) - (e).symm z) =
    scaledKernel ρ r (x - z.1) * scaledKernel ρ r (y - z.2)
  have hb (w) : tensorBump ρ ρ w = ρ (e w).1 * ρ (e w).2 := rfl
  simp only [scaledKernel_apply _ hr.ne',hb,map_smul,map_sub,ContinuousLinearEquiv.apply_symm_apply,
    Complex.real_smul,pow_add,mul_inv,Complex.ofReal_mul,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
    Prod.snd_sub]
  exact mul_mul_mul_comm _ _ _ _

def smoothedEnd (K : Kernel X) (ρ : WholeTests n ℂ) (r : ℝ) (x y : E n) :=
  localConvolution (GraphSeparation.flat K) (scaledKernel (tensorBump ρ ρ) r) ((e).symm (x,y))

lemma testTranspose (K : Kernel X) (ρ : WholeTests n ℂ) {r : ℝ} (hr : 0 < r)
    (even : ∀ x, ρ (-x) = ρ x)
    (Q : TestSpace X →L[ℂ] TestSpace X)
    (hq : ∀ u v, kernelAction K u v = testPairing (Q v) u)
    (v w : TestSpace X) (hw : ∀ x, w x = reflectedSmoothing (scaledKernel ρ r) v x)
    (hv : tsupport v ⊆ convolutionDomain X (scaledKernel ρ r))
    (y : E n) (hy : y ∈ convolutionDomain X (scaledKernel ρ r))
    (hz : ∀ x ∈ tsupport v, (e).symm (x,y) ∈ convolutionDomain (productOpen X X)
      (scaledKernel (tensorBump ρ ρ) r)) :
    (∫ x, smoothedEnd K ρ r x y * v x) = reflectedSmoothing (scaledKernel ρ r) (Q w) y := by
  let f := convolutionTest _ _ hy
  let A : DistributionSpace X := ⟨(FioLimits.kernelForm K).flip f,
    (FioLimits.kernelSeparate K).1 f⟩
  obtain ⟨u,hu,_,he⟩ := integralPairing n ℂ X A _ v hv
  have eq : u = w := TestFunction.ext fun x => (hu x).trans (hw x).symm
  rw [eq] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport v
    · rw [localConvolution_pairing _ _ _ A _ _ (hv hx)]
      exact congrArg (· * v x) (endEval K ρ hr (hv hx) hy (hz x hx))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · change kernelAction K f w = _
    rw [hq]
    apply integral_congr_ae
    filter_upwards with x
    change Q w x * scaledKernel ρ r (y-x) = scaledKernel ρ r (x-y) * Q w x
    rw [← neg_sub x y,scaledKernel_apply ρ hr.ne',scaledKernel_apply ρ hr.ne',
      smul_neg,even,mul_comm]


lemma testForward (K : Kernel X) (ρ : WholeTests n ℂ) {r : ℝ} (hr : 0 < r)
    (even : ∀ x, ρ (-x) = ρ x)
    (Q : TestSpace X →L[ℂ] TestSpace X)
    (hq : ∀ u v, kernelAction K u v = testPairing (Q u) v)
    (v w : TestSpace X) (hw : ∀ x, w x = reflectedSmoothing (scaledKernel ρ r) v x)
    (hv : tsupport v ⊆ convolutionDomain X (scaledKernel ρ r))
    (y : E n) (hy : y ∈ convolutionDomain X (scaledKernel ρ r))
    (hz : ∀ x ∈ tsupport v, (e).symm (y,x) ∈ convolutionDomain (productOpen X X)
      (scaledKernel (tensorBump ρ ρ) r)) :
    (∫ x, smoothedEnd K ρ r y x * v x) = reflectedSmoothing (scaledKernel ρ r) (Q w) y := by
  let f := convolutionTest _ _ hy
  let A : DistributionSpace X := ⟨(FioLimits.kernelForm K) f,
    (FioLimits.kernelSeparate K).2 f⟩
  obtain ⟨u,hu,_,he⟩ := integralPairing n ℂ X A _ v hv
  have eq : u = w := TestFunction.ext fun x => (hu x).trans (hw x).symm
  rw [eq] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport v
    · rw [localConvolution_pairing _ _ _ A _ _ (hv hx)]
      exact congrArg (· * v x) (endEval K ρ hr hy (hv hx) (hz x hx))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · change kernelAction K w f = _
    rw [hq]
    apply integral_congr_ae
    filter_upwards with x
    change Q w x * scaledKernel ρ r (y-x) = scaledKernel ρ r (x-y) * Q w x
    rw [← neg_sub x y,scaledKernel_apply ρ hr.ne',scaledKernel_apply ρ hr.ne',
      smul_neg,even,mul_comm]

lemma domainImage {A : Type} [TopologicalSpace A] {D : Set A} (hc : IsCompact D)
    (F : A → E i) (hf : Continuous F) (hm : Set.MapsTo F D V) (ρ : WholeTests i ℂ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ D, F x ∈ convolutionDomain V (scaledKernel ρ r) := by
  filter_upwards [eventuallyAdmissible i ℂ V ρ ⟨_,hc.image hf⟩
    (Set.image_subset_iff.mpr hm)] with r h
  obtain ⟨_,hs,hd⟩ := h
  exact fun x hx => hd (hs ⟨x,hx,rfl⟩)

def Valid (ρ : WholeTests n ℂ) (v b : TestSpace X) (r : ℝ) :=
  tsupport v ⊆ convolutionDomain X (scaledKernel ρ r) ∧
  tsupport b ⊆ convolutionDomain X (scaledKernel ρ r) ∧
  ∀ a ∈ tsupport v, ∀ y ∈ tsupport b, (e).symm (a,y) ∈ convolutionDomain
    (productOpen X X) (scaledKernel (tensorBump ρ ρ) r)

lemma validSmall (ρ : WholeTests n ℂ) (v b : TestSpace X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Valid ρ v b r := by
  have hm : Set.MapsTo (e).symm (tsupport v ×ˢ tsupport b) (productOpen X X) := by
    intro z hz
    change e ((e).symm z) ∈ (X : Set _) ×ˢ (X : Set _)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨v.tsupport_subset hz.1,b.tsupport_subset hz.2⟩
  filter_upwards [domainOver (Z := X) continuous_id (fun _ h => h) v ρ,
    domainOver (Z := X) continuous_id (fun _ h => h) b ρ,
    domainImage (v.hasCompactSupport.prod b.hasCompactSupport) _ (e).symm.continuous hm
      (tensorBump ρ ρ)] with r hv hb h
  exact ⟨fun _ => hv _,fun _ => hb _,fun a ha y hy => h (a,y) ⟨ha,hy⟩⟩


lemma continuousSmall {A : Type} [TopologicalSpace A] {D : Set A} (hc : IsCompact D)
    (F : A → E i) (hf : Continuous F) (hm : Set.MapsTo F D V) (ρ : WholeTests i ℂ)
    (T : DistributionSpace V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ D,
      ContinuousAt (fun z => localConvolution T (scaledKernel ρ r) (F z)) x := by
  filter_upwards [domainImage hc F hf hm ρ] with r h x hx
  exact ((localConvolution_smooth i ℂ V T _).continuousOn.continuousAt
    ((localConvolution_openDomain i ℂ V _).mem_nhds (h x hx))).comp hf.continuousAt

abbrev PairSpace (n : ℕ) := E (n+n) × E (n+n)

def joint (K : Kernel Y) (H : Kernel X) (T : DistributionSpace (productOpen Y X))
    (ρ : WholeTests n ℂ) (τ : RealKernel (n+n)) (v : TestSpace Y) (u : TestSpace X)
    (b : TestSpace Y) (c : TestSpace X) (r : ℝ) (z : PairSpace n) :=
  smoothedEnd K ρ r (e z.1).1 (e z.2).1 * smoothedEnd H ρ r (e z.2).2 (e z.1).2 *
    regularize T τ r z.2 *
    productTest (flatten (productTest v u)) (flatten (productTest b c)) z

lemma integrableSmall (K : Kernel Y) (H : Kernel X) (T : DistributionSpace (productOpen Y X))
    (ρ : WholeTests n ℂ) (τ : RealKernel (n+n)) (v : TestSpace Y) (u : TestSpace X)
    (b : TestSpace Y) (c : TestSpace X) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (joint K H T ρ τ v u b c r) := by
  let f := productTest (flatten (productTest v u)) (flatten (productTest b c))
  let L := fun z : PairSpace n => (e).symm ((e z.1).1,(e z.2).1)
  let R := fun z : PairSpace n => (e).symm ((e z.2).2,(e z.1).2)
  have hl : Set.MapsTo L (tsupport f) (productOpen Y Y) := by
    intro z hz
    change e (L z) ∈ (Y : Set _) ×ˢ (Y : Set _)
    simp only [L,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨(f.tsupport_subset hz).1.1,(f.tsupport_subset hz).2.1⟩
  have hr : Set.MapsTo R (tsupport f) (productOpen X X) := by
    intro z hz
    change e (R z) ∈ (X : Set _) ×ˢ (X : Set _)
    simp only [R,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨(f.tsupport_subset hz).2.2,(f.tsupport_subset hz).1.2⟩
  have hm : Set.MapsTo Prod.snd (tsupport f) (productOpen Y X) :=
    fun _ hz => (f.tsupport_subset hz).2
  filter_upwards [continuousSmall f.hasCompactSupport L (by unfold L; fun_prop) hl
    (tensorBump ρ ρ) (GraphSeparation.flat K),
    continuousSmall f.hasCompactSupport R (by unfold R; fun_prop) hr
    (tensorBump ρ ρ) (GraphSeparation.flat H),
    continuousSmall f.hasCompactSupport _ continuous_snd hm (complexKernel τ) T] with r h₁ h₂ h₃
  let g := fun z : PairSpace n => localConvolution (GraphSeparation.flat K)
    (scaledKernel (tensorBump ρ ρ) r) (L z) * localConvolution (GraphSeparation.flat H)
    (scaledKernel (tensorBump ρ ρ) r) (R z) * regularize T τ r z.2
  change Integrable (fun z => g z * f z)
  apply Continuous.integrable_of_hasCompactSupport _
    (HasCompactSupport.mul_left (f := g) f.hasCompactSupport)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (((h₁ z hz).mul (h₂ z hz)).mul (h₃ z hz)).mul f.continuous.continuousAt
  apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with w hw
  simp [image_eq_zero_of_notMem_tsupport (show w ∉ tsupport f from hw)]

lemma integrateOuter (K : Kernel Y) (H : Kernel X) (T : DistributionSpace (productOpen Y X))
    (ρ : WholeTests n ℂ) (τ : RealKernel (n+n)) (v : TestSpace Y) (u : TestSpace X)
    (b : TestSpace Y) (c : TestSpace X) (r : ℝ) (q : E (n+n)) :
    (∫ p, joint K H T ρ τ v u b c r (p,q)) =
    (∫ a, smoothedEnd K ρ r a (e q).1 * v a) *
    (∫ d, smoothedEnd H ρ r (e q).2 d * u d) *
    (regularize T τ r q * (b (e q).1 * c (e q).2)) := by
  let A := fun a => smoothedEnd K ρ r a (e q).1 * v a
  let D := fun d => smoothedEnd H ρ r (e q).2 d * u d
  let R := regularize T τ r q * (b (e q).1 * c (e q).2)
  have vol := (split_volume n).integral_comp (e).toHomeomorph.measurableEmbedding
    (fun z => A z.1 * D z.2 * R)
  refine Eq.trans ?_ (vol.trans ?_)
  swap
  · rw [integral_mul_const]
    exact congrArg (· * R) (integral_prod_mul (μ := volume) (ν := volume) A D)
  apply integral_congr_ae
  filter_upwards with p
  change smoothedEnd K ρ r (e p).1 (e q).1 * smoothedEnd H ρ r (e q).2 (e p).2 *
    regularize T τ r q * (v (e p).1 * u (e p).2 * (b (e q).1 * c (e q).2)) =
    A (e p).1 * D (e p).2 * R
  unfold A D R
  ring

lemma jointEval (K : Kernel Y) (H : Kernel X) (T : DistributionSpace (productOpen Y X))
    (ρ : WholeTests n ℂ) (τ : RealKernel (n+n)) (v : TestSpace Y) (u : TestSpace X)
    (b : TestSpace Y) (c : TestSpace X) (r : ℝ) (hr : 0 < r)
    (even : ∀ x, ρ (-x) = ρ x)
    (U : TestSpace X →L[ℂ] TestSpace X) (Q : TestSpace Y →L[ℂ] TestSpace Y)
    (hu : ∀ u v, kernelAction H u v = testPairing (U u) v)
    (hq : ∀ u v, kernelAction K u v = testPairing (Q v) u)
    (wv g : TestSpace Y) (wu h : TestSpace X)
    (ev : ∀ x, wv x = reflectedSmoothing (scaledKernel ρ r) v x)
    (eu : ∀ x, wu x = reflectedSmoothing (scaledKernel ρ r) u x)
    (eg : ∀ x, g x = reflectedSmoothing (scaledKernel ρ r) (Q wv) x)
    (eh : ∀ x, h x = reflectedSmoothing (scaledKernel ρ r) (U wu) x)
    (hv : Valid ρ v b r) (hc : Valid ρ c u r)
    (hi : Integrable (joint K H T ρ τ v u b c r)) :
    (∫ z, joint K H T ρ τ v u b c r z) =
      ∫ q, regularize T τ r q * flatten (productTest (cutTest b g) (cutTest c h)) q := by
  refine (integral_prod_symm _ (μ := volume) (ν := volume) hi).trans ?_
  apply integral_congr_ae
  filter_upwards with q
  rw [integrateOuter]
  change _ = regularize T τ r q * (b (e q).1 * g (e q).1 * (c (e q).2 * h (e q).2))
  by_cases hy : (e q).1 ∈ tsupport b
  · by_cases hx : (e q).2 ∈ tsupport c
    · rw [testTranspose K ρ hr even Q hq v wv ev hv.1 _ (hv.2.1 hy)
        (fun a ha => hv.2.2 a ha _ hy),
        testForward H ρ hr even U hu u wu eu hc.2.1 _ (hc.1 hx) (hc.2.2 _ hx),
        ← eg,← eh]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]; ring
  · rw [image_eq_zero_of_notMem_tsupport hy]; ring

lemma cutLimit (b : TestSpace X) {u : ℕ → TestSpace X} {v : TestSpace X}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun l => cutTest b (u l)) atTop (𝓝 (cutTest b v)) :=
  (testMultiplier (Ω := X) (𝕜 := ℂ) ⟨b,b.contDiff.contDiffOn⟩).continuous.continuousAt.tendsto.comp h

theorem pairing : PullbackPairing := by
  intro n N X Y P K H _ _ U Q hu hq B C D W hw v u b c
  obtain ⟨ρ,_,_,hs,hm,even⟩ := JointAnalysis.AN11.Diagonal.evenKernel n
  obtain ⟨τ,hn,hi,ht,htm,_⟩ := JointAnalysis.AN11.Diagonal.evenKernel (n+n)
  obtain ⟨δ,hd⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  let κ := complexKernel ρ
  have hκ : tsupport κ ⊆ Metric.closedBall 0 1 :=
    (tsupport_comp_subset Complex.ofReal_zero ρ).trans hs
  obtain ⟨wv,hv,ev⟩ := varyingApprox κ hκ hm hd (tendsto_const_nhds (x := v))
  obtain ⟨wu,hw',eu⟩ := varyingApprox κ hκ hm hd (tendsto_const_nhds (x := u))
  obtain ⟨g,hg,eg⟩ := varyingApprox κ hκ hm hd (Q.continuous.continuousAt.tendsto.comp hv)
  obtain ⟨h,hh,eh⟩ := varyingApprox κ hκ hm hd (U.continuous.continuousAt.tendsto.comp hw')
  let T := P.K.comp expand
  let φ := flatten (productTest (flatten (productTest v u)) (flatten (productTest b c)))
  have h₁ := (tripleLimit D hw φ _ _ _ (bumpMass hm hm) (bumpMass hm hm) htm).comp hd
  have h₂ := middleLimit T τ hn hi ht hd (productLimit (cutLimit b hg) (cutLimit c hh))
  have eq : T (flatten (productTest (cutTest b (Q v)) (cutTest c (U u)))) =
      phaseAction P.K (cutTest c (U u)) (cutTest b (Q v)) := by
    unfold T
    rw [ContinuousLinearMap.comp_apply,KernelPairing.expand_flatten]
    rfl
  refine Eq.trans (tendsto_nhds_unique h₁ (h₂.congr' ?_)) eq
  filter_upwards [hd.eventually self_mem_nhdsWithin,ev,eu,eg,eh,
    hd.eventually (validSmall κ v b),hd.eventually (validSmall κ c u),
    hd.eventually (integrableSmall K H T κ τ v u b c)] with l (hl : 0 < δ l) av au ag ah ab ac ai
  exact (jointEval K H T κ τ v u b c _ hl even U Q hu hq (wv l) (g l) (wu l) (h l)
    av au ag ah ab ac ai).symm.trans
    ((JointAnalysis.AN11.Diagonal.split_volume (n+n)).integral_comp (splitCoords (n+n) (n+n)).toHomeomorph.measurableEmbedding
      (joint K H T κ τ v u b c (δ l))).symm
end Triple
end

theorem microlocal_conditional (weight : GraphWeight.Expected.weighted) : Expected.microlocal :=
  Triple.reduceToPairing weight Triple.pairing
end JointExpansions.AN19.GraphSobolev

theorem _root_.«JointExpansions».«AN19».«GraphSobolev».«microlocal» : _root_.«JointExpansions».«AN19».«GraphSobolev».«Expected».«microlocal» :=
  @_root_.«JointExpansions».«AN19».«GraphSobolev».«microlocal_conditional» (@_root_.«JointExpansions».«AN19».«GraphWeight».«weighted»)
