import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_03
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiLocality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter Topology Metric Set
open scoped ContDiff
namespace JointExpansions.AN19.SemiLocality
open WeylOscillation
set_option maxHeartbeats 800000
variable {d : ℕ}

private lemma jetContinuous {A V W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : ℕ) (f : A → V → W) (a : A)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (a, 0)) :
    ContinuousAt (fun p => ‖iteratedFDeriv ℝ k (f p) 0‖) a := by
  induction k generalizing W with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact (hf.continuousAt.comp (f := fun p : A => (p,(0 : V))) (by fun_prop)).norm
  | succ k ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    apply ih (fun p => fderiv ℝ (f p))
    have h := hf.comp ((a, (0 : V)), (0 : V))
      (show ContDiffAt ℝ ∞ (fun p : (A × V) × V => (p.1.1,p.2)) _ from by fun_prop)
    exact ContDiffAt.fderiv (f := fun p : A × V => f p.1) (g := Prod.snd)
      h contDiffAt_snd (by simp)

private abbrev Chart (d : ℕ) := E d × ℝ × E d

private def shiftChart (p : Chart d) (v : Phase d) : Chart d :=
  let u := p.2.2 + p.2.1 • v.2
  (p.1 + v.1, p.2.1 * ‖u‖⁻¹, ‖u‖⁻¹ • u)

private lemma shiftSmooth (x θ : E d) (hθ : ‖θ‖ = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (shiftChart (d := d))) ((x,0,θ),0) := by
  let u := fun w : Chart d × Phase d => w.1.2.2 + w.1.2.1 • w.2.2
  have hu : ContDiffAt ℝ ∞ u ((x,0,θ),0) := by unfold u; fun_prop
  have hn : u ((x,0,θ),0) ≠ 0 := by
    simp [u, ← norm_ne_zero_iff (E := E d), hθ]
  have hi := (hu.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
  exact (contDiffAt_fst.fst.add contDiffAt_snd.fst).prodMk
    ((contDiffAt_fst.snd.fst.mul hi).prodMk (hi.smul hu))

private lemma shiftEq (z v : Phase d) (hz : 0 < ‖z.2‖) :
    shiftChart (z.1, radialCoords (finiteFiber z.2)) v =
      ((z+v).1, radialCoords (finiteFiber (z+v).2)) := by
  change (z.1 + v.1, ‖z.2‖⁻¹ * ‖‖z.2‖⁻¹ • z.2 + ‖z.2‖⁻¹ • v.2‖⁻¹,
    ‖‖z.2‖⁻¹ • z.2 + ‖z.2‖⁻¹ • v.2‖⁻¹ • (‖z.2‖⁻¹ • z.2 + ‖z.2‖⁻¹ • v.2)) =
      (z.1+v.1, ‖z.2+v.2‖⁻¹, ‖z.2+v.2‖⁻¹ • (z.2+v.2))
  rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz),
    mul_inv, inv_inv, smul_smul, mul_comm _ ‖z.2‖⁻¹]
  simp [hz.ne']

private lemma jetEq {b : CompactPhase d → ℂ} {U : Set (Chart d)}
    {F : Chart d → ℂ} (ho : IsOpen U)
    (he : ∀ y q, q ≠ finiteFiber 0 → (y, radialCoords q) ∈ U → b (y,q) = F (y,radialCoords q))
    (z : Phase d) (hz : 0 < ‖z.2‖) (hu : (z.1,radialCoords (finiteFiber z.2)) ∈ U)
    (k : ℕ) :
    iteratedFDeriv ℝ k (finiteSymbol b) z =
    iteratedFDeriv ℝ k (fun v => F (shiftChart (z.1,radialCoords (finiteFiber z.2)) v)) 0 := by
  have hn := norm_pos_iff.mp hz
  have ht : ContinuousAt (fun v : Phase d =>
      ((z+v).1, ‖(z+v).2‖⁻¹, ‖(z+v).2‖⁻¹ • (z+v).2)) 0 := by
    simp only [Prod.fst_add, Prod.snd_add]
    fun_prop (disch := simp [hz.ne'])
  have eq : (fun v => finiteSymbol b (z+v)) =ᶠ[𝓝 0]
      (fun v => F (shiftChart (z.1,radialCoords (finiteFiber z.2)) v)) := by
    filter_upwards [ht (ho.mem_nhds (by simp only [add_zero]; exact hu)),
      (show ∀ᶠ v : Phase d in 𝓝 0, (z+v).2 ≠ 0 from
        (show Continuous (fun v : Phase d => (z+v).2) by fun_prop).continuousAt.eventually_ne
          (by simpa using hn))] with v hv hv'
    rw [shiftEq z v hz]
    exact he _ _ (fun e => hv' (Sum.inl.inj e)) hv
  simpa only [iteratedFDeriv_comp_add_left, add_zero] using
    (eq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds

lemma radialBound {b : CompactPhase d → ℂ} (hb : IsRadiallySmooth b)
    {K : Set (E d)} (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, ∀ z : Phase d, z.1 ∈ K → ‖iteratedFDeriv ℝ k (finiteSymbol b) z‖ ≤ C := by
  by_contra! bad
  have escape (n : ℕ) : ∃ z : Phase d, z.1 ∈ K ∧ (n : ℝ) < ‖z.2‖ ∧
      (n : ℝ) < ‖iteratedFDeriv ℝ k (finiteSymbol b) z‖ := by
    obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0 : E d) (n : ℝ))).exists_bound_of_continuousOn
      (hb.1.continuous_iteratedFDeriv (show (k : ℕ∞ω) ≤ ∞ by simp)).continuousOn
    obtain ⟨z,hz,h⟩ := bad (max C n)
    refine ⟨z,hz,?_,(le_max_right _ _).trans_lt h⟩
    by_contra! hn
    exact (not_lt_of_ge (hC z ⟨hz,by simpa using hn⟩)) ((le_max_left _ _).trans_lt h)
  choose z hx hr hj using escape
  let a := fun n => ((z n).1, ‖(z n).2‖⁻¹ • (z n).2)
  have hp (n : ℕ) := lt_of_le_of_lt (Nat.cast_nonneg n) (hr n)
  obtain ⟨⟨x,θ⟩,⟨_,hθ⟩,φ,hφ,ht⟩ :=
    (hK.prod (isCompact_sphere (0 : E d) 1)).tendsto_subseq (x := a)
      (fun n => ⟨hx n, by simp [a, norm_smul, (hp n).ne']⟩)
  have hθ' : ‖θ‖ = 1 := by simpa [mem_sphere] using hθ
  let p := fun n => ((z (φ n)).1, radialCoords (finiteFiber (z (φ n)).2))
  have tr : Tendsto (fun n => ‖(z n).2‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hr n).le) tendsto_natCast_atTop_atTop
  have tp : Tendsto p atTop (𝓝 (x,0,θ)) :=
    ht.fst_nhds.prodMk_nhds ((tendsto_inv_atTop_zero.comp (tr.comp hφ.tendsto_atTop)).prodMk_nhds ht.snd_nhds)
  obtain ⟨U,F,ho,hu,hF,he⟩ := hb.2 x ⟨θ,hθ'⟩
  let G := fun p : Chart d => fun v : Phase d => F (shiftChart p v)
  have hs : ContDiffAt ℝ ∞ (Function.uncurry G) ((x,0,θ),0) :=
    (hF.contDiffAt (ho.mem_nhds (by simpa [Function.uncurry,shiftChart,hθ'] using hu))).comp
      _ (shiftSmooth x θ hθ')
  have tj := (jetContinuous k G _ hs).tendsto.comp tp
  obtain ⟨n,hn,h1,h2⟩ := ((tp.eventually (ho.mem_nhds hu)).and
    ((tj.eventually (gt_mem_nhds (lt_add_one _))).and
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
        (eventually_ge_atTop (‖iteratedFDeriv ℝ k (G (x,0,θ)) 0‖ + 1))))).exists
  have h := hj (φ n)
  rw [jetEq ho he _ (hp _) hn] at h
  exact (not_lt_of_ge h2) (h.trans h1)

theorem tests : Expected.tests := by
  rintro d b ⟨hb,K,hK,h⟩
  refine ⟨fun _ => hb.1, fun k => ?_⟩
  obtain ⟨C,hC⟩ := radialBound hb hK k
  refine ⟨max C 0, fun _ z => ?_⟩
  by_cases hz : z.1 ∈ K
  · exact (hC z hz).trans (le_max_left _ _)
  have he : finiteSymbol b =ᶠ[𝓝 z] 0 := by
    filter_upwards [continuous_fst.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hz)]
      with w hw using h _ hw _
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  simp

private lemma baseSmooth (χ : E d → ℂ) (h : ContDiff ℝ ∞ χ) :
    IsRadiallySmooth (fun z : CompactPhase d => χ z.1) :=
  ⟨h.comp contDiff_fst, fun _ _ =>
    ⟨univ, fun p => χ p.1,isOpen_univ,mem_univ _,(h.comp contDiff_fst).contDiffOn,
      fun _ _ _ _ => rfl⟩⟩

theorem factors : Expected.factors := by
  rintro d χ ψ ⟨hχ,hK,hψ⟩
  have h0 : ∀ x ∉ tsupport χ, ∀ q : CompactFiber d, χ x = 0 :=
    fun _ hx _ => image_eq_zero_of_notMem_tsupport hx
  refine ⟨⟨⟨(baseSmooth χ hχ).1.mul hψ.1, ?_⟩,tsupport χ,hK,?_⟩,
    tests _ ⟨baseSmooth χ hχ,tsupport χ,hK,h0⟩, hψ.1 |> fun h => ⟨fun _ => h,?_⟩⟩
  · intro x θ
    obtain ⟨U,F,ho,hu,hF,he⟩ := hψ.2 x θ
    refine ⟨U,fun p => χ p.1 * F p,ho,hu,(hχ.comp contDiff_fst).contDiffOn.mul hF,?_⟩
    intro y q hn h
    exact congrArg (χ y * ·) (he y q hn h)
  · intro x hx q
    simp [separated,h0 x hx q]
  · intro k
    obtain ⟨C,hC⟩ := radialBound hψ (isCompact_singleton (x := 0)) k
    refine ⟨C,fun _ z => ?_⟩
    let f := fun w : Phase d => ψ (finiteFiber w.2)
    have e (w : Phase d) := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) k w 0
    have H := hC (0,z.2) rfl
    change ‖iteratedFDeriv ℝ k f (0,z.2)‖ ≤ C at H
    change ‖iteratedFDeriv ℝ k f z‖ ≤ C
    simp only [add_zero] at e
    rw [← e] at H ⊢
    exact H

private def generators (d : ℕ) : Set (Set (CompactFiber d)) := {s |
    (∃ U : Set (E d), IsOpen U ∧ s = finiteFiber '' U) ∨
    (∃ U : Set (ℝ × E d), IsOpen U ∧
      s = {q | q ≠ finiteFiber 0 ∧ radialCoords q ∈ U})}

lemma finiteOpen {U : Set (E d)} (h : IsOpen U) : IsOpen (finiteFiber '' U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := generators d) (Or.inl ⟨U,h,rfl⟩)

lemma radialOpen {U : Set (ℝ × E d)} (h : IsOpen U) :
    IsOpen {q : CompactFiber d | q ≠ finiteFiber 0 ∧ radialCoords q ∈ U} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := generators d) (Or.inr ⟨U,h,rfl⟩)

lemma finiteContinuous : Continuous (finiteFiber (d := d)) := by
  apply (continuous_generateFrom_iff (b := generators d)).mpr
  rintro _ (⟨U,h,rfl⟩|⟨U,h,rfl⟩)
  · rwa [preimage_image_eq _ (show Function.Injective (finiteFiber (d := d)) from
      fun _ _ e => Sum.inl.inj e)]
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hu⟩
    have hn : x ≠ 0 := fun e => hx (congrArg finiteFiber e)
    have hc : ContinuousAt (fun y : E d => (‖y‖⁻¹, ‖y‖⁻¹ • y)) x := by
      fun_prop (disch := simp [hn])
    filter_upwards [hc (h.mem_nhds hu), isOpen_ne.mem_nhds hn] with y hy hy'
    exact ⟨fun e => hy' (Sum.inl.inj e),hy⟩

private lemma radialBasis {V : Set (CompactFiber d)} (θ : FiberDirection d)
    (h : V ∈ 𝓝 (infiniteFiber θ)) :
    ∃ U : Set (ℝ × E d), U ∈ 𝓝 (0,θ.val) ∧
      ∀ q, q ≠ finiteFiber 0 → radialCoords q ∈ U → q ∈ V := by
  obtain ⟨W,hw,ho,hq⟩ := _root_.mem_nhds_iff.mp h
  suffices ∃ U : Set (ℝ × E d), U ∈ 𝓝 (0,θ.val) ∧
      ∀ q, q ≠ finiteFiber 0 → radialCoords q ∈ U → q ∈ W by
    obtain ⟨U,hU,h'⟩ := this
    exact ⟨U,hU,fun q e m => hw (h' q e m)⟩
  clear hw
  change TopologicalSpace.GenerateOpen (generators d) W at ho
  induction ho with
  | basic s hs =>
    rcases hs with ⟨U,_,rfl⟩|⟨U,hu,rfl⟩
    · obtain ⟨x,_,e⟩ := hq
      cases e
    · exact ⟨U,hu.mem_nhds hq.2,fun _ e m => ⟨e,m⟩⟩
  | univ => exact ⟨univ,univ_mem,fun _ _ _ => trivial⟩
  | inter _ _ _ _ ih jh =>
    obtain ⟨U,hU,u⟩ := ih hq.1
    obtain ⟨T,hT,t⟩ := jh hq.2
    exact ⟨U ∩ T,inter_mem hU hT,fun q e m => ⟨u q e m.1,t q e m.2⟩⟩
  | sUnion S _ ih =>
    obtain ⟨s,hs,hq⟩ := mem_sUnion.mp hq
    obtain ⟨U,hU,u⟩ := ih s hs hq
    exact ⟨U,hU,fun q e m => mem_sUnion.mpr ⟨s,hs,u q e m⟩⟩

private lemma bump {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {x : A} {U : Set A} (h : U ∈ 𝓝 x) :
    ∃ f : A → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ f =ᶠ[𝓝 x] 1 := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩
  have sub : tsupport (fun y => (b y : ℂ)) ⊆ closedBall x r := by
    change closure _ ⊆ _
    rw [show Function.support (fun y => (b y : ℂ)) = Function.support b by ext; simp]
    exact b.tsupport_eq.le
  refine ⟨_,Complex.ofRealCLM.contDiff.comp b.contDiff,
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hs,?_⟩
  filter_upwards [b.eventuallyEq_one] with y hy
  change b y = 1 at hy
  simp [hy]

private lemma finiteEventually {P : CompactFiber d → Prop} {x : E d}
    (h : ∀ᶠ y in 𝓝 x, P (finiteFiber y)) : ∀ᶠ q in 𝓝 (finiteFiber x), P q := by
  obtain ⟨U,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  filter_upwards [(finiteOpen ho).mem_nhds (mem_image_of_mem finiteFiber hx)] with q hq
  obtain ⟨y,hy,rfl⟩ := hq
  exact hs hy

private lemma radialEventually {P : CompactFiber d → Prop} {q : CompactFiber d}
    (hq : q ≠ finiteFiber 0) {U : Set (ℝ × E d)} (hu : U ∈ 𝓝 (radialCoords q))
    (h : ∀ w, w ≠ finiteFiber 0 → radialCoords w ∈ U → P w) : ∀ᶠ w in 𝓝 q, P w := by
  obtain ⟨V,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp hu
  filter_upwards [(radialOpen ho).mem_nhds ⟨hq,hx⟩] with w hw using h w hw.1 (hs hw.2)

private lemma finiteCut (x : E d) {V : Set (CompactFiber d)} (hv : V ∈ 𝓝 (finiteFiber x)) :
    ∃ ψ : CompactFiber d → ℂ, IsRadiallySmooth (fun z : CompactPhase d => ψ z.2) ∧
      ψ =ᶠ[𝓝 (finiteFiber x)] 1 ∧ tsupport ψ ⊆ V := by
  obtain ⟨f,hf,hK,hs,he⟩ := bump (finiteContinuous.continuousAt.preimage_mem_nhds hv)
  let ψ : CompactFiber d → ℂ := Sum.elim f (fun _ => 0)
  obtain ⟨R,hR,h⟩ := hK.isBounded.exists_pos_norm_lt
  have van : ∀ q, q ≠ finiteFiber (0 : E d) → (radialCoords q).1 < R⁻¹ → ψ q = 0 := by
    rintro (y|θ) hn hy
    · apply image_eq_zero_of_notMem_tsupport (f := f)
      intro hm
      have hp : 0 < ‖y‖ := norm_pos_iff.mpr (fun e => hn (congrArg finiteFiber e))
      exact (not_lt_of_ge (one_div_le_one_div_of_le hp (h y hm).le)) (by simpa only [one_div] using
        (show ‖y‖⁻¹ < R⁻¹ from hy))
    · rfl
  refine ⟨ψ,⟨hf.comp contDiff_snd,?_⟩,finiteEventually he,?_⟩
  · intro y θ
    exact ⟨{p | p.2.1 < R⁻¹},fun _ => 0,isOpen_lt continuous_snd.fst continuous_const,
      inv_pos.mpr hR,contDiffOn_const,fun _ => van⟩
  · rintro (y|θ) hm
    · apply hs
      by_contra hn
      exact (notMem_tsupport_iff_eventuallyEq.mpr
        (finiteEventually (x := y) (notMem_tsupport_iff_eventuallyEq.mp hn))) hm
    · apply False.elim
      apply (notMem_tsupport_iff_eventuallyEq.mpr _ : infiniteFiber θ ∉ tsupport ψ) hm
      exact radialEventually (by intro e; cases e)
        (U := {p | p.1 < R⁻¹}) ((isOpen_lt continuous_fst continuous_const).mem_nhds
          (inv_pos.mpr hR)) van

private lemma infiniteCut (θ : FiberDirection d) {V : Set (CompactFiber d)}
    (hv : V ∈ 𝓝 (infiniteFiber θ)) :
    ∃ ψ : CompactFiber d → ℂ, IsRadiallySmooth (fun z : CompactPhase d => ψ z.2) ∧
      ψ =ᶠ[𝓝 (infiniteFiber θ)] 1 ∧ tsupport ψ ⊆ V := by
  obtain ⟨U,hu,hs⟩ := radialBasis θ hv
  obtain ⟨f,hf,hK,ht,he⟩ := bump hu
  classical
  let ψ : CompactFiber d → ℂ := fun q => if q = finiteFiber 0 then 0 else f (radialCoords q)
  have eq (q : CompactFiber d) (hq : q ≠ finiteFiber 0) : ψ q = f (radialCoords q) := ite_eq_right hq
  obtain ⟨R,hR,h⟩ := hK.isBounded.exists_pos_norm_lt
  have van : ψ =ᶠ[𝓝 (finiteFiber 0)] 0 := by
    apply finiteEventually
    filter_upwards [ball_mem_nhds (0 : E d) (inv_pos.mpr hR)] with y hy
    by_cases hn : y = 0
    · simp [hn,ψ]
    rw [eq (finiteFiber y) (fun e => hn (Sum.inl.inj e))]
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have h1 : ‖y‖⁻¹ < R := lt_of_le_of_lt
      (show ‖y‖⁻¹ ≤ ‖radialCoords (finiteFiber y)‖ by
        simp [radialCoords,finiteFiber]) (h _ hm)
    exact (not_lt_of_ge (inv_le_comm₀ (norm_pos_iff.mpr hn) hR |>.mp h1.le))
      (by simpa using hy)
  refine ⟨ψ,⟨?_,fun _ _ => ⟨univ,fun p => f p.2,isOpen_univ,mem_univ _,
    (hf.comp contDiff_snd).contDiffOn,fun _ q e _ => eq q e⟩⟩,?_,?_⟩
  · apply ContDiff.comp (f := Prod.snd) (g := fun y : E d => ψ (finiteFiber y))
    · apply contDiff_iff_contDiffAt.mpr
      intro x
      by_cases hx : x = 0
      · subst x
        exact contDiffAt_const.congr_of_eventuallyEq (van.comp_tendsto finiteContinuous.continuousAt)
      have hc : ContDiffAt ℝ ∞ (fun y : E d => (‖y‖⁻¹, ‖y‖⁻¹ • y)) x := by
        have hi := ((contDiffAt_id (n := ∞) (x := x)).norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
        exact hi.prodMk (hi.smul contDiffAt_id)
      apply (hf.contDiffAt.comp x hc).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using eq _ (fun e => hy (Sum.inl.inj e))
    · exact contDiff_snd
  · exact radialEventually (by intro e; cases e) (U := {p | f p = 1}) he
      (fun q hn hm => (eq q hn).trans hm)
  · intro q hq
    have hn : q ≠ finiteFiber 0 := by
      rintro rfl
      exact (notMem_tsupport_iff_eventuallyEq.mpr van) hq
    apply hs q hn
    apply ht
    by_contra hq'
    apply (notMem_tsupport_iff_eventuallyEq.mpr _ : q ∉ tsupport ψ) hq
    exact radialEventually hn (U := {p | f p = 0}) (notMem_tsupport_iff_eventuallyEq.mp hq')
      (fun w e m => (eq w e).trans m)

theorem cutoffs : Expected.cutoffs := by
  rintro d ⟨x,q⟩ U hu
  obtain ⟨A,ha,V,hv,h⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨χ,hχ,hK,hA,e⟩ := bump ha
  have p : ∃ ψ : CompactFiber d → ℂ, IsRadiallySmooth (fun z : CompactPhase d => ψ z.2) ∧
      ψ =ᶠ[𝓝 q] 1 ∧ tsupport ψ ⊆ V := by
    cases q with
    | inl y => exact finiteCut y hv
    | inr θ => exact infiniteCut θ hv
  obtain ⟨ψ,hψ,f,hV⟩ := p
  refine ⟨χ,ψ,⟨hχ,hK,hψ⟩,?_,?_⟩
  · filter_upwards [continuous_fst.continuousAt.eventually e,
      continuous_snd.continuousAt.eventually f] with z hz hw
    exact (congrArg₂ (· * ·) hz hw).trans (one_mul _)
  · apply Subset.trans _ (Subset.trans (prod_mono hA hV) h)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    exact ⟨subset_closure (show χ z.1 ≠ 0 from left_ne_zero_of_mul hz),
      subset_closure (show ψ z.2 ≠ 0 from right_ne_zero_of_mul hz)⟩

open Specs.AN06.Fourier (L2)
open private chosen from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_02
open private product_quant quantize Quant.sub Quant.scale from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D02_03
variable {a b : Family d} {J : ℕ}

lemma polynomialSemi (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (hj : 1 ≤ J) :
    IsSemiSymbol (polynomial J a b) := by
  obtain ⟨hr,he⟩ := expansion a b ha hb J hj
  have hp := ((convergence d).2 a b ha hb).2
  have eq (h : SemiParam) : polynomial J a b h =
      product a b h - (h.val : ℂ)^J • remainder J a b h := by
    funext z
    simp [he]
  constructor
  · intro h
    rw [eq]
    exact (hp.1 h).sub (contDiff_const.smul (hr.1 h))
  intro k
  obtain ⟨A,hA⟩ := hp.2 k
  obtain ⟨B,hB⟩ := hr.2 k
  refine ⟨A+B,fun h z => ?_⟩
  have hr' := (hr.1 h).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  have hp' := (hp.1 h).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  rw [eq,iteratedFDeriv_sub hp' (show ContDiff ℝ k ((h.val : ℂ)^J • remainder J a b h) from contDiff_const.smul hr'), Pi.sub_apply,
    iteratedFDeriv_const_smul_apply hr'.contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add (hA h z) (le_trans ?_ (hB h z)))
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h.property.1.le h.property.2)

private abbrev Op (d : ℕ) := L2 d →L[ℂ] L2 d
private def op (a : Family d) (h : SemiParam) := boundedWeyl h (a h)
private def Approx (J : ℕ) (T U : SemiParam → Op d) :=
  ∃ C : ℝ, ∀ h : SemiParam, ‖T h - U h‖ ≤ C * h.val^J

private lemma expandOp (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (hj : 1 ≤ J) :
    Approx J (op a * op b) (op (polynomial J a b)) := by
  obtain ⟨C,_,hC⟩ := D02_03.bounds a b ha hb J hj
  obtain ⟨hr,he⟩ := expansion a b ha hb J hj
  refine ⟨C,fun h => ?_⟩
  have eq : polynomial J a b h = product a b h - (h.val : ℂ)^J • remainder J a b h := by
    funext z
    simp [he]
  change ‖(boundedWeyl h (a h)).comp (boundedWeyl h (b h)) - boundedWeyl h (polynomial J a b h)‖ ≤ _
  rw [eq, chosen h (Quant.sub (product_quant ha hb h) (Quant.scale (quantize hr h) ((h.val : ℂ)^J))).1,
    sub_sub_cancel]
  exact (hC h).1


variable {T U W : SemiParam → Op d}

private lemma Approx.trans (p : Approx J T U) (q : Approx J U W) : Approx J T W := by
  obtain ⟨C,hC⟩ := p
  obtain ⟨D,hD⟩ := q
  refine ⟨C+D,fun h => ?_⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U h) _).trans (add_le_add (hC h) (hD h))

private lemma Approx.symm (p : Approx J T U) : Approx J U T := by
  obtain ⟨C,hC⟩ := p
  exact ⟨C,fun h => (norm_sub_rev _ _).le.trans (hC h)⟩

private lemma Approx.right (p : Approx J T U) (ha : IsSemiSymbol a) :
    Approx J (T * op a) (U * op a) := by
  obtain ⟨C,hC⟩ := p
  obtain ⟨D,hD,e⟩ := D02_03.uniform_operator_bound ha
  refine ⟨C*D,fun h => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,← sub_mul,mul_right_comm C]
  exact (norm_mul_le _ _).trans (mul_le_mul (hC h) (e h) (norm_nonneg _) ((norm_nonneg _).trans (hC h)))

private lemma Approx.left (p : Approx J T U) (ha : IsSemiSymbol a) :
    Approx J (op a * T) (op a * U) := by
  obtain ⟨C,hC⟩ := p
  obtain ⟨D,hD,e⟩ := D02_03.uniform_operator_bound ha
  refine ⟨D*C,fun h => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,← mul_sub,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul (e h) (hC h) (norm_nonneg _) hD)

private lemma negligible (p : ∀ J, 1 ≤ J → Approx J T U) : IsSemiNegligible (T - U) := by
  intro K _
  obtain ⟨n,hn⟩ := exists_nat_gt K
  obtain ⟨C,hC⟩ := p (n+1) (by omega)
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0,Eventually.of_forall fun h => ?_⟩
  have hp := h.property.1
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  apply (hC h).trans
  refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hp h.property.2 (by push_cast; linarith)

private lemma lambda_zero {F : Phase d → Phase d → ℂ} {V : Set (Phase d)} (hv : IsOpen V)
    (e : ∀ p ∈ V, ∀ q ∈ V, F p q = F p p) :
    ∀ p ∈ V, ∀ q ∈ V, weylLambda F p q = 0 := by
  intro p hp q hq
  have aux (v : Phase d) : fderiv ℝ (fun x => fderiv ℝ (F x) q v) p = 0 := by
    have eq : (fun x => fderiv ℝ (F x) q v) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := by
      filter_upwards [hv.mem_nhds hp] with x hx
      have he : F x =ᶠ[𝓝 q] (fun _ => F x x) := by
        filter_upwards [hv.mem_nhds hq] with y hy using e x hx y hy
      rw [he.fderiv_eq]
      simp
    rw [eq.fderiv_eq]
    simp
  simp [weylLambda,aux]

private lemma localPolynomial (hj : 1 ≤ J) (h : SemiParam) (z : Phase d)
    (rect : ∃ V ∈ 𝓝 z, ∀ p ∈ V, ∀ q ∈ V, a h p * b h q = a h p * b h p) :
    polynomial J a b h z = a h z * b h z := by
  obtain ⟨S,hs,he⟩ := rect
  obtain ⟨V,sub,hv,hz⟩ := _root_.mem_nhds_iff.mp hs
  let F := fun p q => a h p * b h q
  have van (j : ℕ) : ∀ p ∈ V, ∀ q ∈ V, (weylLambda^[j+1]) F p q = 0 := by
    induction j with
    | zero => exact lambda_zero hv (fun p hp q hq => he p (sub hp) q (sub hq))
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact lambda_zero hv (fun p hp q hq => (ih p hp q hq).trans (ih p hp p hp).symm)
  unfold polynomial
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hj)]
  · simp [weylLambdaPower]
  · rintro (_|j) _ hn
    · contradiction
    · rw [show weylLambdaPower (j+1) (a h) (b h) z = 0 from van j z hz z hz,mul_zero]

private def fixed (c : CompactPhase d → ℂ) : Family d := fun _ => finiteSymbol c
private def pos (χ : E d → ℂ) : Family d := fun _ z => χ z.1
private def mom (ψ : CompactFiber d → ℂ) : Family d := fun _ z => ψ (finiteFiber z.2)

private lemma dichotomy {c b : CompactPhase d → ℂ} (e : OneNear b c) (z : Phase d) :
    (∀ᶠ w in 𝓝 z, finiteSymbol c w = 0) ∨ (∀ᶠ w in 𝓝 z, finiteSymbol b w = 1) := by
  let i := fun w : Phase d => (w.1,finiteFiber w.2)
  have hi : Continuous i := continuous_fst.prodMk (finiteContinuous.comp continuous_snd)
  by_cases h : i z ∈ tsupport c
  · exact Or.inr (hi.continuousAt.eventually (e _ h))
  · exact Or.inl (hi.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h))

private lemma polynomialZero (hj : 1 ≤ J) (h : SemiParam) {z : Phase d}
    (e : ∀ᶠ w in 𝓝 z, a h w = 0) :
    ∀ᶠ w in 𝓝 z, polynomial J a b h w = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr e] with w hw
  rw [localPolynomial hj h w,hw.self_of_nhds,zero_mul]
  refine ⟨{p | a h p = 0},hw,?_⟩
  intro p hp q _
  rw [show a h p = 0 from hp,zero_mul,zero_mul]

/-- On a rectangle the crossed value of the two factors equals their diagonal
product whenever that product is constant. This also covers reciprocal constants. -/
private lemma crossed (hj : 1 ≤ J) (h : SemiParam) {z : Phase d} {r : ℂ}
    {χ : E d → ℂ} {ψ : CompactFiber d → ℂ}
    (e : ∀ᶠ w in 𝓝 z, finiteSymbol (separated χ ψ) w = r) :
    ∀ᶠ w in 𝓝 z, polynomial J (mom ψ) (pos χ) h w = r := by
  filter_upwards [eventually_eventually_nhds.mpr e] with w hw
  rw [localPolynomial hj h w]
  · exact (mul_comm _ _).trans hw.self_of_nhds
  obtain ⟨X,hX,Y,hY,hs⟩ := mem_nhds_prod_iff.mp hw
  refine ⟨X ×ˢ Y,prod_mem_nhds hX hY,?_⟩
  intro p hp q hq
  have cross (v : Phase d) (hv : v ∈ X ×ˢ Y) : mom ψ h p * pos χ h v = r :=
    (mul_comm _ _).trans (hs (show (v.1,p.2) ∈ X ×ˢ Y from ⟨hv.1,hp.2⟩))
  exact (cross q hq).trans (cross p hp).symm

private lemma absorbApprox (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (e : ∀ h z, (∀ᶠ w in 𝓝 z, a h w = 0) ∨ (∀ᶠ w in 𝓝 z, b h w = 1))
    (hj : 1 ≤ J) : Approx J (op a * op b) (op a) := by
  have eq : polynomial J a b = a := by
    funext h z
    rcases e h z with hz|ho
    · exact (polynomialZero (b := b) hj h hz).self_of_nhds.trans hz.self_of_nhds.symm
    rw [localPolynomial hj h z,ho.self_of_nhds,mul_one]
    refine ⟨{p | b h p = 1},ho,?_⟩
    intro p hp q hq
    rw [show b h p = 1 from hp,show b h q = 1 from hq]
  simpa only [eq] using expandOp ha hb hj

theorem absorb : Expected.absorb := by
  intro d c b hc hb e
  exact negligible (T := op (fixed c) * op (fixed b)) (U := op (fixed c))
    (fun _ hj => absorbApprox (tests c hc) (tests b hb) (fun _ => dichotomy e) hj)

private lemma triple (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) {c : Family d}
    (hc : IsSemiSymbol c) (e : ∀ J, 1 ≤ J → ∀ h z,
      (∀ᶠ w in 𝓝 z, polynomial J a b h w = 0) ∨ (∀ᶠ w in 𝓝 z, c h w = 1)) :
    IsSemiNegligible (op a * op b * op c - op a * op b) := by
  apply negligible
  intro J hj
  have p := expandOp ha hb hj
  exact (p.right hc).trans ((absorbApprox (polynomialSemi ha hb hj) hc (e J hj) hj).trans p.symm)

theorem insert : Expected.insert := by
  intro d c b a hc hb ha e
  have p := triple (a := fixed c) (b := a) (c := fixed b)
    (tests _ hc) ha (tests _ hb) (fun _ hj h z =>
      (dichotomy e z).imp_left fun hz => polynomialZero hj h hz)
  change IsSemiNegligible (op (fixed c) * op a * (1 - op (fixed b)))
  rw [mul_sub,mul_one,← neg_sub]
  exact fun K hk => (p K hk).neg_left

theorem productAbsorb : Expected.productAbsorb := by
  intro d χ ψ b hp hb e
  obtain ⟨_,hχ,hψ⟩ := factors χ ψ hp
  exact triple (a := mom ψ) (b := pos χ) (c := fixed b)
    hψ hχ (tests _ hb) (fun _ hj h z =>
      (dichotomy e z).imp_left fun hz => crossed hj h hz)

theorem absorbProduct : Expected.absorbProduct := by
  intro d c χ ψ hc hp e
  obtain ⟨_,hχ,hψ⟩ := factors χ ψ hp
  change IsSemiNegligible (op (fixed c) * (op (mom ψ) * op (pos χ)) - op (fixed c))
  apply negligible
  intro J hj
  have p := expandOp (a := mom ψ) (b := pos χ) hψ hχ hj
  exact (p.left (a := fixed c) (tests c hc)).trans
    (absorbApprox (tests c hc) (polynomialSemi hψ hχ hj)
      (fun h z => (dichotomy e z).imp_right fun ho => crossed hj h ho) hj)

/-- Finite localization can be restricted to any prescribed bounded ball. -/
lemma finiteCutoffs (x ξ : E d) {U : Set (CompactPhase d)} (hu : U ∈ 𝓝 (x,finiteFiber ξ))
    {r : ℝ} (hr : 0 < r) :
    ∃ χ ψ, IsProductCutoff χ ψ ∧ (∀ᶠ w in 𝓝 (x,finiteFiber ξ), separated χ ψ w = 1) ∧
      tsupport (separated χ ψ) ⊆ U ∩ {w | w.2 ∈ finiteFiber '' ball ξ r} :=
  cutoffs _ _ (inter_mem hu (continuous_snd.continuousAt.preimage_mem_nhds
    ((finiteOpen isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hr)))))

/-- A prescribed angular patch and lower radius can be imposed simultaneously. -/
lemma angularCutoffs (x : E d) (θ : FiberDirection d) {U : Set (CompactPhase d)}
    (hu : U ∈ 𝓝 (x,infiniteFiber θ)) {R : ℝ} (hr : 0 < R)
    {A : Set (E d)} (ha : IsOpen A) (hθ : θ.val ∈ A) :
    ∃ χ ψ, IsProductCutoff χ ψ ∧ (∀ᶠ w in 𝓝 (x,infiniteFiber θ), separated χ ψ w = 1) ∧
      tsupport (separated χ ψ) ⊆ U ∧
      ∀ y ξ, (y,finiteFiber ξ) ∈ tsupport (separated χ ψ) → R < ‖ξ‖ ∧ ‖ξ‖⁻¹ • ξ ∈ A := by
  let V := {q : CompactFiber d | q ≠ finiteFiber 0 ∧ radialCoords q ∈ Iio R⁻¹ ×ˢ A}
  have hv : V ∈ 𝓝 (infiniteFiber θ) :=
    (radialOpen (isOpen_Iio.prod ha)).mem_nhds ⟨(by intro e; cases e),inv_pos.mpr hr,hθ⟩
  obtain ⟨χ,ψ,hp,he,hs⟩ := cutoffs (x,infiniteFiber θ) (U ∩ Prod.snd ⁻¹' V)
    (inter_mem hu (continuous_snd.continuousAt.preimage_mem_nhds hv))
  refine ⟨χ,ψ,hp,he,hs.trans inter_subset_left,fun y ξ hm => ?_⟩
  have h : finiteFiber ξ ∈ V := (hs hm).2
  have hn : ξ ≠ 0 := fun e => h.1 (congrArg finiteFiber e)
  exact ⟨(inv_lt_inv₀ (norm_pos_iff.mpr hn) hr).mp h.2.1,h.2.2⟩

open MeasureTheory in
/-- Identification on a dense test space of the right and left factors in productOp. -/
lemma factorPairings {χ : E d → ℂ} {ψ : CompactFiber d → ℂ} (hp : IsProductCutoff χ ψ)
    (h : SemiParam) (u v : SchwartzMap (E d) ℂ) :
    inner ℂ (v.toLp 2 volume)
      (boundedWeyl h (fun z : Phase d => χ z.1) (u.toLp 2 volume)) =
        l2Pairing (fun x => χ x * u x) v ∧
    inner ℂ (v.toLp 2 volume)
      (boundedWeyl h (fun z : Phase d => ψ (finiteFiber z.2)) (u.toLp 2 volume)) =
        l2Pairing (semiMultiplier h (fun ξ => ψ (finiteFiber ξ)) u) v := by
  obtain ⟨_,hχ,hψ⟩ := factors χ ψ hp
  exact ⟨((D02_02.extension hχ h).1 u v).trans
    (SemiPairing.position (fun _ => χ) hχ h u v),
    ((D02_02.extension hψ h).1 u v).trans
    (SemiPairing.momentum (fun _ ξ => ψ (finiteFiber ξ)) hψ h u v)⟩

end JointExpansions.AN19.SemiLocality
