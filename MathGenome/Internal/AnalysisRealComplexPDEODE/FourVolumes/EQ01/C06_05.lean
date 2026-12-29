import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Geometry.NearestPairWeakConvergence

noncomputable section
namespace FourVolumes.EQ01.C06_05
open Triple.Spec Forms.Spec Filter MeasureTheory Set
open scoped Topology
open private pairing proj from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_04
open private antiIP riesz from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_02
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
local notation "μ" => Time.timeMeasure T
local notation "G" => C06_02.graph i T

private lemma extract (p : ℕ → G) (hb : Bornology.IsBounded (range p)) :
    ∃ (x : G) (r : ℕ → ℕ), StrictMono r ∧ ∀ L : G →L[𝕜] 𝕜,
      Tendsto (fun n => L (p (r n))) atTop (𝓝 (L x)) := by
  let := antiIP (riesz 𝕜 V)
  let : CompleteSpace G := (C06_02.graph_closed i T).completeSpace_coe
  obtain ⟨x,r,hr,h⟩ :=
    ExpandedFA.Geometry.NearestPairWeakConvergence.bounded_weak_subsequence 𝕜 G p hb
  refine ⟨x,r,hr,fun L => ?_⟩
  exact ((WeakBilin.eval_continuous (topDualPairing 𝕜 G).flip L).tendsto _).comp h

private def asEnergy (x : G) : energySpace i T :=
  ⟨x.val, by change x.val ∈ Triple.energySpace i T; rw [← C06_02.graph_eq]; exact x.property⟩

private lemma trace :
    ∃ L : G →L[𝕜] H, ∀ x : G,
      (∃ r, IsRepresentative i T x.val.ofLp.1 r ∧ r 0 = L x) ∧
      ∀ r, IsRepresentative i T x.val.ofLp.1 r → r 0 = L x := by
  obtain ⟨r,hr,hc⟩ := EnergyTrace.energyTrace i T
  let R := fun x : G => r (asEnergy i T x)
  have rep (x : G) : IsRepresentative i T x.val.ofLp.1 (R x) := (hr _).1
  have hz : (0 : ℝ) ∈ Icc 0 T.val := ⟨le_rfl,T.property.le⟩
  have uniq (x : G) (s) (hs : IsRepresentative i T x.val.ofLp.1 s) :
      s 0 = R x 0 := (hr (asEnergy i T x)).2.1 s hs hz
  have cont : Continuous (fun x : G => R x 0) := by
    rw [Metric.continuous_iff]
    intro x ε he
    obtain ⟨δ,hd,h⟩ := hc (asEnergy i T x) ε he
    exact ⟨δ,hd,fun y hy => h (asEnergy i T y) hy 0 hz⟩
  let L : G →L[𝕜] H :=
    { toFun := fun x => R x 0
      map_add' := by
        intro x y
        symm
        apply uniq (x+y) (R x + R y)
        refine ⟨(rep x).1.add (rep y).1, ?_⟩
        change ∀ᵐ t ∂μ, R x t + R y t = i.val ((x.val.ofLp.1 + y.val.ofLp.1) t)
        filter_upwards [(rep x).2,(rep y).2,Lp.coeFn_add x.val.ofLp.1 y.val.ofLp.1]
          with t hx hy h
        rw [hx,hy,h,Pi.add_apply,map_add]
      map_smul' := by
        intro c x
        symm
        apply uniq (c • x) (c • R x)
        refine ⟨continuousOn_const.smul (rep x).1, ?_⟩
        change ∀ᵐ t ∂μ, c • R x t = i.val ((c • x.val.ofLp.1) t)
        filter_upwards [(rep x).2,Lp.coeFn_smul c x.val.ofLp.1] with t hx h
        rw [hx,h,Pi.smul_apply,map_smul]
      cont := cont }
  exact ⟨L,fun x => ⟨⟨R x,rep x,rfl⟩,uniq x⟩⟩

omit [CompleteSpace V] in
private lemma total (w : ℕ → V)
    (hd : (Submodule.span 𝕜 (range w)).topologicalClosure = ⊤)
    (x : V) (h : ∀ n, inner 𝕜 (w n) x = 0) : x = 0 := by
  have hs : Submodule.span 𝕜 (range w) ≤ (innerSLFlip 𝕜 x).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact h n
  have hx := (Submodule.span 𝕜 (range w)).topologicalClosure_minimal hs
    (innerSLFlip 𝕜 x).isClosed_ker
  rw [hd] at hx
  have hz : inner 𝕜 x x = 0 := hx (show x ∈ (⊤ : Submodule 𝕜 V) from trivial)
  exact inner_self_eq_zero.mp hz

private lemma pass {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {p : ℕ → X} {x : X}
    (hw : ∀ L : X →L[𝕜] 𝕜, Tendsto (fun n => L (p n)) atTop (𝓝 (L x)))
    (B : X →L[𝕜] Y) (y : Y) (he : ∀ᶠ n in atTop, B (p n) = y) : B x = y := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr
  intro L
  apply tendsto_nhds_unique (hw (L.comp B))
  exact tendsto_const_nhds.congr' (he.mono fun n hn => congrArg L hn.symm)

private def first : G →L[𝕜] Lp V 2 μ :=
  (WithLp.fstL 2 𝕜 _ _).comp (C06_02.graph i T).subtypeL
private def second : G →L[𝕜] Lp (Antidual 𝕜 V) 2 μ :=
  (WithLp.sndL 2 𝕜 _ _).comp (C06_02.graph i T).subtypeL

private lemma identify [TopologicalSpace.SeparableSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    (b : ℕ → V) (ev : ℕ → ℝ)
    (ho : Orthonormal 𝕜 (fun j => i.val (b j)))
    (hd : (Submodule.span 𝕜 (range fun j => i.val (b j))).topologicalClosure = ⊤)
    (hp : ∀ j, 0 < ev j)
    (he : ∀ j v, inner 𝕜 (b j) v = (ev j : 𝕜) * inner 𝕜 (i.val (b j)) (i.val v))
    {M : ℝ} {a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜}
    (ha : MeasurableFamily T a M) (f : Lp (Antidual 𝕜 V) 2 μ) (g : H)
    (p : ℕ → G) (u : ℕ → ℝ → V)
    (hs : ∀ m, GalerkinPath.Solution i (fun j : Fin m => b j.val) T a f g (u m))
    (hr : ∀ m, ∀ᵐ t ∂μ, first i T (p m) t = u m t ∧ second i T (p m) t = J i (deriv (u m) t))
    (x : G) (r : ℕ → ℕ) (hmono : StrictMono r)
    (hw : ∀ L : G →L[𝕜] 𝕜, Tendsto (fun n => L (p (r n))) atTop (𝓝 (L x))) :
    IsEnergySolution i T (action a M) f g x.val := by
  have mem (j m : ℕ) (h : j < m) :
      b j ∈ Submodule.span 𝕜 (range fun k : Fin m => b k.val) :=
    Submodule.subset_span ⟨⟨j,h⟩,rfl⟩
  refine ⟨(asEnergy i T x).property, ?_, ?_⟩
  · have ha' : MeasurableFamily T a |M| := by
      refine ⟨ha.1, ?_⟩
      filter_upwards [ha.2] with t ht v w
      exact (ht v w).trans (by gcongr; exact le_abs_self M)
    obtain ⟨A,_,hA⟩ := FormAction.boundedAction (abs_nonneg M) ha'
    let D := second i T + A.comp (first i T)
    have rep (y : G) : ∀ᵐ t ∂μ, ∀ z, D y t z =
        second i T y t z + a t (first i T y t) z := by
      filter_upwards [Lp.coeFn_add (second i T y) (A (first i T y)), hA (first i T y),
        Triple.action_ae ha'] with t h h' ht z
      change (second i T y + A (first i T y)) t z = _
      rw [h, Pi.add_apply, add_apply, h']
      exact congrArg (_ + ·) (ht _ _)
    have each (j : ℕ) : ∀ᵐ t ∂μ, D x t (b j) = f t (b j) := by
      let L : Antidual 𝕜 V →L[𝕜] 𝕜 := ContinuousLinearMap.apply' 𝕜 (starRingEnd 𝕜) (b j)
      have eq : L.compLp (D x) = L.compLp f := by
        apply pass hw ((L.compLpL 2 μ).comp D)
        filter_upwards [hmono.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
        apply Lp.ext
        filter_upwards [L.coeFn_compLp (D (p (r n))), L.coeFn_compLp f, rep (p (r n)),
          hr (r n), (hs (r n)).2.2.2] with t h1 h2 h3 h4 h5
        obtain ⟨w,hder,heq⟩ := h5
        refine h1.trans (Eq.trans ?_ h2.symm)
        change D (p (r n)) t (b j) = f t (b j)
        rw [h3,h4.1,h4.2,hder.deriv]
        exact heq _ (mem _ _ hn)
      have h := L.coeFn_compLp (D x)
      rw [eq] at h
      filter_upwards [h,L.coeFn_compLp f] with t ht ht'
      exact ht.symm.trans ht'
    filter_upwards [ae_all_iff.mpr each,rep x,Triple.action_ae ha] with t ht hx hat
    have eq : D x t - f t = 0 := by
      obtain ⟨v,hv⟩ := (riesz 𝕜 V).surjective (D x t - f t)
      have hz : i.val v = 0 := by
        apply total _ hd
        intro j
        have h : inner 𝕜 (b j) v = 0 := by
          change riesz 𝕜 V v (b j) = 0
          rw [hv,sub_apply,ht,sub_self]
        exact (mul_eq_zero.mp ((he j v).symm.trans h)).resolve_left
          (RCLike.ofReal_ne_zero.mpr (hp j).ne')
      rw [← hv, i.property.1 (hz.trans (map_zero i.val).symm),map_zero]
    apply ContinuousLinearMap.ext
    intro z
    rw [← sub_eq_zero.mp eq,hx,add_apply,hat]
    rfl
  · obtain ⟨L,hL⟩ := trace i T
    obtain ⟨s,hs',h0⟩ := (hL x).1
    refine ⟨s,hs',h0.trans (sub_eq_zero.mp ?_)⟩
    apply total _ hd
    intro j
    rw [inner_sub_right, sub_eq_zero]
    apply pass hw ((innerSL 𝕜 (i.val (b j))).comp L)
    filter_upwards [hmono.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
    have hc := (hs (r n)).2.1.continuousOn
    rw [uIcc_of_le T.property.le] at hc
    have h0' := (hL (p (r n))).2 (i.val ∘ u (r n))
      ⟨i.val.continuous.comp_continuousOn hc, (hr (r n)).mono fun t ht => congrArg i.val ht.1.symm⟩
    change inner 𝕜 (i.val (b j)) (L (p (r n))) = _
    rw [← h0',Function.comp_apply,(hs (r n)).1]
    exact pairing i _ (ho.comp Fin.val Fin.val_injective) g _ (mem _ _ hn)

theorem limits [TopologicalSpace.SeparableSpace V]
    (b : ℕ → V) (ev : ℕ → ℝ)
    (ho : Orthonormal 𝕜 (fun j => i.val (b j)))
    (hd : (Submodule.span 𝕜 (range fun j => i.val (b j))).topologicalClosure = ⊤)
    (hp : ∀ j, 0 < ev j)
    (he : ∀ j v, inner 𝕜 (b j) v = (ev j : 𝕜) * inner 𝕜 (i.val (b j)) (i.val v)) :
    Limits i b := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  intro T M α ω a ha hco f g
  obtain ⟨C,_,hc⟩ := C06_04.systems i b ev ho he T M α ω a ha hco
  choose u y hs _ hr hbound using hc f g
  let p : ℕ → C06_02.graph i T := fun n => ⟨(y n).val, by
    change (y n).val ∈ (C06_02.graph i T : Set _)
    rw [C06_02.graph_eq]
    exact (y n).property⟩
  have hb : Bornology.IsBounded (range p) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C * (‖g‖ ^ 2 + ‖f‖ ^ 2) + 1, ?_⟩
    rintro _ ⟨n,rfl⟩
    have h0 : 0 ≤ sSup ((fun t => ‖i.val (u n t)‖ ^ 2) '' Icc 0 T.val) := by
      apply Real.sSup_nonneg
      rintro _ ⟨t,_,rfl⟩
      exact sq_nonneg _
    change ‖(y n).val‖ ≤ _
    have hsq : ‖(y n).val‖ ^ 2 = ‖(y n).val.ofLp.1‖ ^ 2 + ‖(y n).val.ofLp.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 _
    nlinarith [hbound n, sq_nonneg (‖(y n).val‖ - 1)]
  refine ⟨fun n => (p n).val, fun m => ⟨u m,hs m,hr m⟩, ?_, ?_⟩
  · obtain ⟨x,r,hmono,hw⟩ := extract i T p hb
    exact ⟨x.val,r,hmono,fun L => hw (L.comp (first i T)),fun L => hw (L.comp (second i T))⟩
  rintro q ⟨r,hm,h1,h2⟩
  obtain ⟨x,s,hs',hw⟩ := extract i T (p ∘ r) (hb.subset (range_comp_subset_range _ _))
  have eq1 : q.ofLp.1 = first i T x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr
    intro L
    exact tendsto_nhds_unique ((h1 L).comp hs'.tendsto_atTop) (hw (L.comp (first i T)))
  have eq2 : q.ofLp.2 = second i T x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr
    intro L
    exact tendsto_nhds_unique ((h2 L).comp hs'.tendsto_atTop) (hw (L.comp (second i T)))
  have eq : q = x.val := by
    change WithLp.toLp 2 (q.ofLp.1,q.ofLp.2) = _
    rw [eq1,eq2]
    rfl
  rw [eq]
  exact identify i T b ev ho hd hp he ha f g p u hs hr x (r ∘ s) (hm.comp hs') hw

theorem weakGalerkin : statement := by
  intro d 𝕜 inst Ω _ hΩ
  obtain ⟨hc, sep, k, i, E, _, hk, hE, _, tr⟩ := DirichletScale.scale
    (Nat.succ_pos d) 𝕜 Ω (P201.Dirichlet.lipschitz_isBounded Ω hΩ)
  have hi (u) : i.val (E u) = P201.hZeroUnderlying Ω u := by rw [tr.1, hk]
  refine ⟨hc,i,E,hE,hi,?_⟩
  intro e ev he
  apply limits i (E ∘ e) ev
  · simp only [Function.comp_apply, hi]
    exact he.2.2.1
  · simp only [Function.comp_apply, hi]
    exact he.2.2.2.1
  · exact he.2.2.2.2.1
  · intro j v
    obtain ⟨u,rfl⟩ := E.surjective v
    simp only [Function.comp_apply, hi]
    change inner 𝕜 (E (e j)).val (E u).val = _
    rw [hE,hE]
    exact he.2.2.2.2.2 j u

end FourVolumes.EQ01.C06_05
