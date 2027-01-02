import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Tomita
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TomitaInclusion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormalStateModel
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D03
open Modular.Spec Star.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Semigroups.Stone Filter Topology
open scoped InnerProductSpace
open private sandwich sandwich_apply U U_cont U_neg_cont U_norm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TomitaInclusion
open private anti_inner from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositivePowers
open private weak from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
open private closedNorm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {Ω : H}
  {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)

private lemma adj (a : Operator H) (x y : H) :
    ⟪star a x,y⟫_ℂ = ⟪x,a y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left a y x

private lemma jAdj (J : H ≃ₗᵢ⋆[ℂ] H) (ji : Function.Involutive J)
    (a : Operator H) : star (sandwich J a) = sandwich J (star a) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [adj, sandwich_apply J ji, sandwich_apply J ji]
  calc
    _ = star (inner ℂ (J x) (a (J y))) := by rw [← anti_inner J, ji]
    _ = _ := by rw [← adj, ← anti_inner J, ji]

set_option maxHeartbeats 900000 in
private lemma reverseComm (h : Setting H M Ω) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hj : IsPolar H M Ω J (power C (1/2)).graph) (ho : J Ω = Ω)
    (hf : ∀ x y, (x,y) ∈ Sadj H M Ω ↔ (J x,y) ∈ (power C (1/2)).graph)
    (inc : ∀ b ∈ Set.centralizer (M : Set (Operator H)), sandwich J b ∈ M)
    (x : M) : sandwich J x.val ∈ Set.centralizer (M : Set (Operator H)) := by
  have ji := hj.2.2.2.1
  have fj (v w : H) (hv : (v,w) ∈ S H M Ω) : (J v,J w) ∈ Sadj H M Ω := by
    rw [hf, ji]
    rw [hj.2.2.2.2.2.2.2.2] at hv
    obtain ⟨⟨a,b⟩,hab,he⟩ := hv
    change (a,J b) = (v,w) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rwa [ji]
  have orbit (y : M) : sandwich J x.val (y.val Ω) = y.val (J (x.val Ω)) := by
    apply ext_inner_left ℂ
    suffices he : (fun z => ⟪z,sandwich J x.val (y.val Ω)⟫_ℂ) =
        (fun z => ⟪z,y.val (J (x.val Ω))⟫_ℂ) from congrFun he
    apply Continuous.ext_on (polar H M Ω h).2.2.2.1
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    rintro _ ⟨b,hb,rfl⟩
    let a : M := star x * ⟨sandwich J b, inc b hb⟩
    have hs : (a.val Ω,star a.val Ω) ∈ S H M Ω := subset_closure ⟨a,rfl⟩
    have ht := fj _ _ hs
    change (J (star x.val (sandwich J b Ω)),J (star (star x.val * sandwich J b) Ω)) ∈
      Sadj H M Ω at ht
    rw [star_mul, star_star, jAdj J ji, mul_apply_eq_comp,
      sandwich_apply J ji, ho, sandwich_apply J ji, ji] at ht
    have he := ht (star y.val Ω,star (star y.val) Ω) (subset_closure ⟨star y,rfl⟩)
    rw [star_star] at he
    change ⟪J (star x.val (J (b Ω))),y.val Ω⟫_ℂ =
      ⟪star y.val Ω,star b (J (x.val Ω))⟫_ℂ at he
    change ⟪b Ω,sandwich J x.val (y.val Ω)⟫_ℂ = ⟪b Ω,y.val (J (x.val Ω))⟫_ℂ
    rw [← adj, jAdj J ji, sandwich_apply J ji, ← adj y.val (b Ω)]
    have comm : star y.val (b Ω) = b (star y.val Ω) :=
      congrArg (fun T : Operator H => T Ω)
        (Set.mem_centralizer_iff.mp hb _ (star_mem (s := M) y.property))
    rw [comm]
    rw [he]
    exact ContinuousLinearMap.adjoint_inner_right b _ _
  rw [Set.mem_centralizer_iff]
  intro a ha
  apply DFunLike.coe_injective
  apply Continuous.ext_on h.2.1 (a * sandwich J x.val).continuous
    (sandwich J x.val * a).continuous
  rintro _ ⟨y,hy,rfl⟩
  exact (congrArg a (orbit ⟨y,hy⟩)).trans (orbit ⟨a*y,M.mul_mem ha hy⟩).symm

private lemma uz : U C 0 = 1 :=
  spectralOperator_zero (C.map Real.log Real.measurable_log)

private lemma ua (t s : ℝ) : U C (t+s) = U C t * U C s :=
  spectralOperator_add (C.map Real.log Real.measurable_log) t s

private lemma ui (t : ℝ) : U C (-t) * U C t = 1 := by
  rw [← ua, neg_add_cancel, uz]

private lemma us (t : ℝ) : star (U C t) = U C (-t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adj]
  have hh : ⟪U C t (U C (-t) x), U C t y⟫_ℂ = ⟪U C (-t) x,y⟫_ℂ :=
    (spectralUnitary (C.map Real.log Real.measurable_log) t).inner_map_map _ _
  rwa [← mul_apply_eq_comp, ← ua, add_neg_cancel, uz, one_apply_eq_self] at hh

private def act (t : ℝ) (x : Operator H) := U C t * x * U C (-t)

private lemma actAdd (t s : ℝ) (x : Operator H) :
    act C (t+s) x = act C t (act C s x) := by
  unfold act
  rw [neg_add_rev, ua, ua]
  simp only [mul_assoc]

private lemma actZero (x : Operator H) : act C 0 x = x := by
  simp [act, uz]

private lemma actMul (t : ℝ) (x y : Operator H) :
    act C t (x*y) = act C t x * act C t y := by
  unfold act
  simp only [mul_assoc]
  rw [← mul_assoc (U C (-t)) (U C t), ui, one_mul]

private lemma actStar (t : ℝ) (x : Operator H) : act C t (star x) = star (act C t x) := by
  simp only [act, star_mul, us, neg_neg, mul_assoc]

private lemma actCont (x : Operator H) (v : H) :
    Continuous (fun t => act C t x v) := by
  simpa only [Function.comp_def, neg_neg, act, mul_apply_eq_comp] using
    (U_neg_cont C (x.continuous.comp (U_cont C v))).comp continuous_neg

private lemma restrictGroup (hm : ∀ t, ∀ x : M, act C t x.val ∈ M) :
    ∃ σ, Spec.modularGroup H M σ ∧ ∀ t x, (σ t x).val = act C t x.val := by
  let f (t : ℝ) (x : M) : M := ⟨_, hm t x⟩
  have add (t s : ℝ) (x : M) : f (t+s) x = f t (f s x) := Subtype.ext (actAdd C t s _)
  have zero (x : M) : f 0 x = x := Subtype.ext (actZero C _)
  let σ (t : ℝ) : M ≃⋆ₐ[ℂ] M :=
    { toFun := f t
      invFun := f (-t)
      left_inv := fun x => by rw [← add, neg_add_cancel, zero]
      right_inv := fun x => by rw [← add, add_neg_cancel, zero]
      map_add' := fun x y => Subtype.ext (show act C t (x.val + y.val) = _ by
        unfold act
        rw [mul_add, add_mul]; rfl)
      map_mul' := fun x y => Subtype.ext (actMul C t x.val y.val)
      map_star' := fun x => Subtype.ext (actStar C t x.val)
      map_smul' := fun r x => Subtype.ext (show act C t (r • x.val) = _ by
        unfold act
        rw [mul_smul_comm, smul_mul_assoc]; rfl) }
  refine ⟨σ,⟨zero,add,fun x v => ⟨actCont C x.val v,?_⟩⟩,fun _ _ => rfl⟩
  change Continuous (fun t => star (act C t x.val) v)
  simp only [← actStar]
  exact actCont C _ _

set_option maxHeartbeats 1200000 in
theorem tomita : Spec.tomita.{u} := by
  intro H _ _ _ M Ω h
  obtain ⟨_,_,_,_,_,E,C,J,hE,hd,hs,hp,hi,hj,ho,hdo,hjd,hf,ha,hg⟩ := polar H M Ω h
  have ji := hj.2.2.2.1
  have inc (b) (hb : b ∈ Set.centralizer (M : Set (Operator H))) (t : ℝ) :
      sandwich J (act C (-t) b) ∈ M := by
    obtain ⟨a,he⟩ := tomitaInclusion H M Ω h E C J hE hd hs hp hi hj ha b hb t
    suffices heq : sandwich J (act C (-t) b) = a.val by rw [heq]; exact a.property
    apply ContinuousLinearMap.ext
    intro v
    rw [sandwich_apply J ji, he]
    simp only [act, U, neg_neg, Complex.ofReal_neg, mul_neg, mul_apply_eq_comp]
  have base (b) (hb : b ∈ Set.centralizer (M : Set (Operator H))) : sandwich J b ∈ M := by
    simpa only [neg_zero, actZero] using inc b hb 0
  have rev := reverseComm C h J hj ho hf base
  have jm (b : Operator H) : b ∈ Set.centralizer (M : Set (Operator H)) ↔
      ∃ x : M, ∀ v, b v = J (x.val (J v)) := by
    constructor
    · intro hb
      refine ⟨⟨_,base b hb⟩,fun v => ?_⟩
      change b v = J (sandwich J b (J v))
      rw [sandwich_apply J ji, ji, ji]
    · rintro ⟨x,hx⟩
      rw [show b = sandwich J x.val from ContinuousLinearMap.ext (fun v =>
        (hx v).trans (sandwich_apply J ji _ _).symm)]
      exact rev x
  have stable (t : ℝ) (x : M) : act C t x.val ∈ M := by
    change act C t x.val ∈ (M : Set (Operator H))
    rw [(C05.isVonNeumann_iff_bicommutant H M).mp h.1, Set.mem_centralizer_iff]
    intro b hb
    have hin : act C (-t) b ∈ Set.centralizer (M : Set (Operator H)) := by
      apply (jm _).mpr
      refine ⟨⟨_,inc b hb t⟩,fun v => ?_⟩
      change _ = J (sandwich J _ (J v))
      rw [sandwich_apply J ji, ji, ji]
    have he := congrArg (act C t) (Set.mem_centralizer_iff.mp hin x.val x.property)
    rw [actMul, actMul, ← actAdd, add_neg_cancel, actZero] at he
    exact he.symm
  obtain ⟨σ,hσ,he⟩ := restrictGroup C stable
  exact ⟨σ,hσ,E,C,J,hE,hd,hs,hp,hi,hj,ho,hdo,hjd,hf,ha,hg,jm,by simpa only [act,U,Complex.ofReal_neg] using he⟩

open C05.Spec
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : StarSubalgebra ℂ (Operator K)}

private lemma autoNorm (hm : isVonNeumann H M) (e : M ≃⋆ₐ[ℂ] M) (x : M) :
    ‖(e x).val‖ = ‖x.val‖ := by
  let : IsClosed (M : Set (Operator H)) := closedNorm M hm
  let : CStarAlgebra M := {}
  exact (StarAlgEquiv.isometry e).norm_map_of_map_zero (map_zero e) x

private lemma weakTransport (hm : isVonNeumann H M) (hn : isVonNeumann K N)
    (e : M ≃⋆ₐ[ℂ] N)
    (he : isNormal K H N M e.symm.toAlgEquiv.toLinearEquiv.toLinearMap)
    (σ : ℝ → M ≃⋆ₐ[ℂ] M) (τ : ℝ → N ≃⋆ₐ[ℂ] N)
    (ht : Spec.modularGroup K N τ) (hc : ∀ t x, e (σ t x) = τ t (e x))
    (x : M) (v w : H) : Continuous (fun t => ⟪w,(σ t x).val v⟫_ℂ) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hu : Tendsto (fun t => (τ t (e x)).val) (𝓝 s)
      (@nhds _ (ultraweak K) (τ s (e x)).val) := by
    apply (C05.boundedConvergence K ℝ (𝓝 s) (fun t => (τ t (e x)).val)
      (τ s (e x)).val ‖(e x).val‖ (Eventually.of_forall fun t => (autoNorm hn _ _).le)).1.mp
    apply weak.mpr
    intro a b
    exact (continuous_const.inner (ht.2.2 (e x) a).1).tendsto s
  change @Continuous N M (.induced Subtype.val (ultraweak K))
    (.induced Subtype.val (ultraweak H)) e.symm at he
  have hd := (@continuous_iff_continuousAt N M (.induced Subtype.val (ultraweak K))
    (.induced Subtype.val (ultraweak H)) _).mp he (τ s (e x))
  unfold ContinuousAt at hd
  rw [@nhds_induced _ _ (ultraweak K), @nhds_induced _ _ (ultraweak H), tendsto_comap_iff] at hd
  have hi := hd.comp (show Tendsto (fun t => τ t (e x)) (𝓝 s)
      (comap Subtype.val (@nhds _ (ultraweak K) (τ s (e x)).val)) from
        tendsto_comap_iff.mpr hu)
  simp only [Function.comp_def, ← hc, StarAlgEquiv.symm_apply_apply] at hi
  exact weak.mp ((C05.boundedConvergence H ℝ (𝓝 s) (fun t => (σ t x).val)
    (σ s x).val ‖x.val‖ (Eventually.of_forall fun t => (autoNorm hm _ _).le)).1.mpr hi) v w

private lemma strongOfWeak (σ : ℝ → M ≃⋆ₐ[ℂ] M)
    (hw : ∀ (x : M) (v w : H), Continuous (fun t => ⟪w,(σ t x).val v⟫_ℂ))
    (x : M) (v : H) : Continuous (fun t => (σ t x).val v) := by
  let f (t : ℝ) := (σ t x).val v
  have hsq : Continuous (fun t => ⟪f t,f t⟫_ℂ) := by
    apply (hw (star x * x) v v).congr
    intro t
    rw [map_mul, map_star]
    exact ContinuousLinearMap.adjoint_inner_right (σ t x).val _ _
  rw [continuous_iff_continuousAt]
  intro s
  have h1 : Continuous (fun t => ⟪f s,f t⟫_ℂ) := hw x v _
  have h2 : Continuous (fun t => ⟪f t,f s⟫_ℂ) := by
    simpa only [Function.comp_def, inner_conj_symm] using
      (RCLike.continuous_conj (K := ℂ)).comp h1
  have hn : Continuous (fun t => ‖f t - f s‖) := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right]
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
      ((hsq.sub h1).sub (h2.sub (continuous_const (y := ⟪f s,f s⟫_ℂ)))))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self, norm_zero] using hn.tendsto s

theorem tomitaState : Spec.tomitaState.{u} := by
  intro H _ _ _ M hm φ hp hn hnormal hf
  obtain ⟨K,g,ip,comp,N,Ω,e,h,hφ,he,hei⟩ :=
    Modular.normalStateModel H M hm φ hp hn hnormal hf
  obtain ⟨τ,ht,hi⟩ := tomita K N Ω h
  let σ (t : ℝ) := (e.trans (τ t)).trans e.symm
  have hc (t : ℝ) (x : M) : e (σ t x) = τ t (e x) := e.apply_symm_apply _
  have hs := strongOfWeak σ (weakTransport hm h.1 e hei σ τ ht hc)
  refine ⟨K,g,ip,comp,N,Ω,e,h,hφ,he,hei,σ,τ,⟨?_,?_,?_⟩,ht,hi,hc⟩
  · intro x
    apply e.injective
    change e (σ 0 x) = e x
    rw [hc, ht.1]
  · intro t s x
    apply e.injective
    change e (σ (t+s) x) = e (σ t (σ s x))
    rw [hc, hc, hc, ht.2.1]
  · intro x v
    refine ⟨hs x v,?_⟩
    exact (hs (star x) v).congr (fun t => by rw [map_star]; rfl)

end IndexGeometry.AN10.D03
