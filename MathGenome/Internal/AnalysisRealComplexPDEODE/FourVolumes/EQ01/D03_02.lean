import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TimeLift
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletScale

noncomputable section
namespace FourVolumes.EQ01.D03_02
open MeasureTheory Time Triple.Spec Forms.Spec Spec Filter
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open private weighted from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TimeLift
variable {b : {t : ℝ // 0 < t}}
local notation "μ" => timeMeasure b

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {u v d g : ℝ → Y}

private lemma replaceDeriv (h : HasTimeDeriv b u d)
    (hu : u =ᵐ[μ] v) (hd : d =ᵐ[μ] g) : HasTimeDeriv b v g := by
  refine ⟨h.1.congr hu, h.2.1.congr hd, fun η hη => ?_⟩
  refine Eq.trans (congrArg Neg.neg (integral_congr_ae ?_)) ((h.2.2 η hη).trans
    (integral_congr_ae ?_))
  · filter_upwards [hu] with t ht
    rw [ht]
  · filter_upwards [hd] with t ht
    rw [ht]

private lemma addDeriv (hu : MemLp u 2 μ) (hd : MemLp d 2 μ)
    (hv : MemLp v 2 μ) (hg : MemLp g 2 μ)
    (h : HasTimeDeriv b u d) (k : HasTimeDeriv b v g) :
    HasTimeDeriv b (u + v) (d + g) := by
  refine ⟨h.1.add k.1, h.2.1.add k.2.1, fun η hη => ?_⟩
  have hc := hη.1.continuous_deriv (by simp)
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (weighted hu hc hη.2.1.deriv) (weighted hv hc hη.2.1.deriv),
    integral_add (weighted hd hη.1.continuous hη.2.1) (weighted hg hη.1.continuous hη.2.1),
    ← h.2.2 η hη, ← k.2.2 η hη]
  abel

private lemma subDeriv (hu : MemLp u 2 μ) (hd : MemLp d 2 μ)
    (hv : MemLp v 2 μ) (hg : MemLp g 2 μ)
    (h : HasTimeDeriv b u d) (k : HasTimeDeriv b v g) :
    HasTimeDeriv b (u - v) (d - g) := by
  refine ⟨h.1.sub k.1, h.2.1.sub k.2.1, fun η hη => ?_⟩
  have hc := hη.1.continuous_deriv (by simp)
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub (weighted hu hc hη.2.1.deriv) (weighted hv hc hη.2.1.deriv),
    integral_sub (weighted hd hη.1.continuous hη.2.1) (weighted hg hη.1.continuous hη.2.1),
    ← h.2.2 η hη, ← k.2.2 η hη]
  abel

end

private lemma applyFamily {𝕜 X Y : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {A : ℝ → X →L[𝕜] Y} {K : ℝ} {u : ℝ → X}
    (ha : ∀ z, AEStronglyMeasurable (fun t => A t z) μ)
    (hk : ∀ᵐ t ∂μ, ‖A t‖ ≤ K) (hu : MemLp u 2 μ) :
    MemLp (fun t => A t (u t)) 2 μ := by
  refine hu.of_le_mul (c := K) ?_ ?_
  · obtain ⟨v,hv,he⟩ := hu.aestronglyMeasurable
    apply aestronglyMeasurable_of_tendsto_ae (f := fun n t => A t (hv.approx n t)) atTop
    · intro n
      let s := hv.approx n
      have eq : (⋃ z : ↥s.range, s ⁻¹' {z.val}) = Set.univ := by
        ext t
        exact iff_of_true (Set.mem_iUnion.mpr ⟨⟨s t,s.mem_range_self t⟩,rfl⟩) trivial
      have hm : AEStronglyMeasurable (fun t => A t (s t))
          ((μ).restrict (⋃ z : ↥s.range, s ⁻¹' {z.val})) := by
        apply AEStronglyMeasurable.iUnion
        intro z
        apply (ha z.val).restrict.congr
        filter_upwards [ae_restrict_mem (s.measurableSet_fiber z.val)] with t ht
        exact congrArg (A t) (Eq.symm ht)
      simpa only [eq, Measure.restrict_univ] using hm
    · filter_upwards [he] with t ht
      rw [ht]
      exact ((A t).continuous.tendsto _).comp (hv.tendsto_approx t)
  · filter_upwards [hk] with t ht
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
variable {𝕜 X V H B : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  (i : HilbertTriple 𝕜 V H) (e : V →L[𝕜] X) (p : X →L[𝕜] H)
local notation "D" => Antidual 𝕜 V

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma transfer {G F u : ℝ → X}
    (hd : ∃ z : ℝ → V, (∀ᵐ t ∂μ, e (z t) = F t - G t) ∧
      MemLp z 2 μ ∧ MemTimeH1 b (J i ∘ z))
    (hu : Admissible i e b G u) : Admissible i e b F u := by
  obtain ⟨w,hw,hj,he⟩ := hu
  obtain ⟨z,hz,hm,hk⟩ := hd
  refine ⟨w-z,hw.sub hm,?_,?_⟩
  · have eq : J i ∘ (w-z) = (J i ∘ w) - (J i ∘ z) := by
      funext t
      simp only [Function.comp_apply,Pi.sub_apply,map_sub]
    rw [eq]
    exact TimeLift.subH1 hj hk
  · filter_upwards [he,hz] with t ht h
    rw [ht, Pi.sub_apply,map_sub,h]
    abel

variable [IsScalarTower ℝ 𝕜 X] [TopologicalSpace.SeparableSpace V]
  (T : X →L[ℝ] B)

private theorem solve (hp : ∀ z, p (e z) = i.val z) (ht : ∀ z, T (e z) = 0)
    {h : ℝ → B} {G : ℝ → X} (hG : MemTimeH1 b G) (hT : T ∘ G =ᵐ[μ] h)
    (A : ℝ → X →L[𝕜] D) (K M ω α : ℝ) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜)
    (ha : ∀ z, AEStronglyMeasurable (fun t => A t z) μ)
    (hk : ∀ᵐ t ∂μ, ‖A t‖ ≤ K)
    (he : ∀ t v w, a t v w = A t (e v) w)
    (hm : MeasurableFamily b a M) (hc : ShiftedCoercive i b a ω α)
    (x : H) (f : ℝ → D) (hf : MemLp f 2 μ) :
    ∃ u, Admissible i e b G u ∧ Solution i p T b A x f h u ∧
      ∀ v, Admissible i e b G v → Solution i p T b A x f h v → v =ᵐ[μ] u := by
  have eqA : ∀ᵐ t ∂μ, ∀ z, action a M t z = A t (e z) := by
    filter_upwards [Triple.action_ae hm] with t hact z
    exact ContinuousLinearMap.ext fun y => (hact z y).trans (he t z y)
  obtain ⟨hg,g,hg',hd⟩ := hG
  have : IsFiniteMeasure μ := by change IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) b.val)); infer_instance
  obtain ⟨c,hr⟩ := primitiveRepresentative b G g (hg.integrable (by norm_num))
    (hg'.integrable (by norm_num)) hd
  let R := fun t => c + ∫ s in (0 : ℝ)..t, g s
  have hR : G =ᵐ[μ] R := hr.1
  have hcont : ContinuousOn (p ∘ R) (Set.Icc 0 b.val) :=
    p.continuous.comp_continuousOn hr.2.2.1
  let Q := ((j i).comp p).restrictScalars ℝ
  have hQ := TimeLift.mapDerivative Q hg hg' hd
  have hF := (hf.sub (Q.comp_memLp' hg')).sub (applyFamily ha hk hg)
  let F := hF.toLp _
  have rep : ∀ᵐ t ∂μ, F t = f t - Q (g t) - A t (G t) := hF.coeFn_toLp
  obtain ⟨_,_,lions⟩ := C06_06.lions.{0,0,0} M α ω b hc.1
  obtain ⟨w,⟨hw,hwA,r,hrw,hr0⟩,unique⟩ := (lions i a hm hc F (x - p (R 0))).1
  let u := fun t => e (w.ofLp.1 t) + G t
  have hwJ := (J i).comp_memLp w.ofLp.1
  have hwD : HasTimeDeriv b (J i ∘ w.ofLp.1) w.ofLp.2 := hw
  refine ⟨u, ⟨w.ofLp.1,Lp.memLp _,⟨hwJ,_,Lp.memLp _,hwD⟩,Eventually.of_forall fun _ => rfl⟩,
    ⟨?_,?_,?_⟩,?_⟩
  · filter_upwards [hT] with t hgh
    simp only [Function.comp_apply,u,map_add,ht,zero_add] at hgh ⊢
    exact hgh
  · apply replaceDeriv (addDeriv hwJ (Lp.memLp _) (Q.comp_memLp' hg)
      (Q.comp_memLp' hg') hwD hQ)
    · filter_upwards with t
      change j i (i.val (w.ofLp.1 t)) + j i (p (G t)) = _
      rw [show u t = e (w.ofLp.1 t) + G t from rfl, map_add, hp, map_add]
    · filter_upwards [hwA,rep,eqA] with t h1 h2 h3
      rw [h3,h2] at h1
      change w.ofLp.2 t + Q (g t) = f t - A t (e (w.ofLp.1 t) + G t)
      rw [map_add, eq_sub_of_add_eq h1]
      abel
  · refine ⟨r + p ∘ R,hrw.1.add hcont,?_,?_⟩
    · filter_upwards [hrw.2,hR] with t h1 h2
      simp only [Function.comp_apply,Pi.add_apply,u,map_add,hp,h1,h2]
    · simp only [Pi.add_apply,Function.comp_apply,hr0,sub_add_cancel]
  · rintro v ⟨z,hz,_,hv⟩ ⟨_,hvD,s,hs,hsv,hs0⟩
    have mv : MemLp v 2 μ := ((e.comp_memLp' hz).add hg).ae_eq (EventuallyEq.symm hv)
    have md := hf.sub (applyFamily ha hk mv)
    have md' := md.sub (Q.comp_memLp' hg')
    let q : EnergyPair 𝕜 V b := WithLp.toLp 2 (hz.toLp _,md'.toLp _)
    have qz : ∀ᵐ t ∂μ, q.ofLp.1 t = z t := hz.coeFn_toLp
    have qd : ∀ᵐ t ∂μ, q.ofLp.2 t = f t - A t (v t) - Q (g t) := md'.coeFn_toLp
    have sol : IsEnergySolution i b (action a M) F (x - p (R 0)) q := by
      refine ⟨?_,?_,s - p ∘ R,⟨hs.sub hcont,?_⟩,?_⟩
      · change HasTimeDeriv b (J i ∘ q.ofLp.1) q.ofLp.2
        apply replaceDeriv (subDeriv (Q.comp_memLp' mv) md (Q.comp_memLp' hg)
          (Q.comp_memLp' hg') hvD hQ) _ (EventuallyEq.symm qd)
        filter_upwards [hv,qz] with t h1 h2
        change j i (p (v t)) - j i (p (G t)) = j i (i.val (q.ofLp.1 t))
        rw [h1,map_add,hp,map_add,add_sub_cancel_right,h2]
      · filter_upwards [qd,qz,eqA,hv,rep] with t h1 h2 h3 h4 h5
        rw [h1,h2,h3,h4,map_add,h5]
        abel
      · filter_upwards [hsv,hv,hR,qz] with t h1 h2 h3 h4
        simp only [Pi.sub_apply,h1,Function.comp_apply,h2,map_add,hp,h3,h4,add_sub_cancel_right]
      · simp only [Pi.sub_apply,Function.comp_apply,hs0]
    have qw := unique q sol
    filter_upwards [hv,qz] with t h1 h2
    rw [h1,← h2,qw]

open P201
private theorem onDomain {n : ℕ} {Ω : Domain n}
    (tr : P201.H 𝕜 Ω 1 →L[ℝ] B) (L : B →L[ℝ] P201.H 𝕜 Ω 1)
    (ker : ∀ x, tr x = 0 ↔ x ∈ P201Specs.hZeroSubmodule 𝕜 Ω)
    (acts : TimeLift.Spec.Acts tr L) : OnDomain tr := by
  obtain ⟨c,act⟩ := acts
  obtain ⟨_,_,sep,_,inj,dense,_⟩ := DirichletEmbedding.embedding 𝕜 Ω
  let ι : HilbertTriple 𝕜 (H10 𝕜 Ω) (P201.Lp 𝕜 Ω 2) :=
    ⟨hZeroUnderlying Ω,inj,dense⟩
  let E := (P201Specs.hZeroSubmodule 𝕜 Ω).subtypeL
  refine ⟨c,ι,rfl,fun b => ?_⟩
  obtain ⟨lift,diff⟩ := act b
  refine ⟨fun h hh => ⟨L ∘ h,(lift h hh).1,Eventually.of_forall (lift h hh).2.1⟩,?_⟩
  intro h G hg ht
  refine ⟨?_, solve ι E (hUnderlying Ω 1) tr (fun _ => rfl)
    (fun z => (ker _).mpr z.property) hg ht⟩
  intro F hf hs u
  exact ⟨transfer ι E (diff F G hf hg (hs.trans ht.symm)),
    transfer ι E (diff G F hg hf (ht.trans hs.symm))⟩

theorem realBoundaryLift : realStatement := by
  intro m Ω h
  obtain ⟨tr,L,sm,sur,inv,ker,act⟩ := TimeLift.realTimeLift m Ω h
  refine ⟨tr,L,sm,sur,inv,ker,onDomain tr L ?_ act⟩
  intro x
  rw [← ker]
  rfl

theorem complexBoundaryLift : complexStatement := by
  intro m Ω h
  obtain ⟨tr,L,ex,act⟩ := TimeLift.complexTimeLift m Ω h
  exact ⟨tr,L,ex,onDomain tr L ex.2.2.2.2.1 act⟩

end FourVolumes.EQ01.D03_02
