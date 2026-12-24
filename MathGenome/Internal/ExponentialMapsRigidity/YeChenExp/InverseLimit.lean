import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.InverseLimit
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section

open Filter Set Metric
open scoped Topology NNReal

namespace YeChenExp

private theorem restrict_holomorphic {D V : Set ℂ} {f : ℂ → ℂ}
    (hf : D12Complex.HolomorphicOn D f) (hV : IsOpen V) (hVD : V ⊆ D) :
    D12Complex.HolomorphicOn V f :=
  ⟨hV, fun x hx => hf.2 x (hVD hx)⟩

private theorem deriv_ne_zero_of_univalent {D : Set ℂ} {f : ℂ → ℂ}
    (hf : UnivalentOn D f) {x : ℂ} (hx : x ∈ D) : deriv f x ≠ 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hf.1.1 x hx
  have hx' : x ∈ ball x r := mem_ball_self hr
  exact D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
    (ball x r) f ⟨⟨x, hx'⟩, isOpen_ball, (convex_ball x r).isPreconnected⟩
    (restrict_holomorphic hf.1 isOpen_ball hsub) (hf.2.mono hsub) x hx'

private theorem univalent_inverse {D : Set ℂ} {f : ℂ → ℂ} (hf : UnivalentOn D f) :
    D12Complex.BiholomorphicPair D (f '' D) f (Function.invFunOn f D) := by
  let g := Function.invFunOn f D
  have hm : MapsTo g (f '' D) D := (surjOn_image f D).mapsTo_invFunOn
  have hl : LeftInvOn g f D := hf.2.leftInvOn_invFunOn
  have hr : RightInvOn g f (f '' D) := (surjOn_image f D).rightInvOn_invFunOn
  have hlocal : ∀ w ∈ f '' D, ∃ V, w ∈ V ∧ V ⊆ f '' D ∧ D12Complex.HolomorphicOn V g := by
    intro w hw
    obtain ⟨U, V, h, _, hwV, hUD, hp, _, _⟩ :=
      D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse D f (g w) hf.1 (hm hw)
        (deriv_ne_zero_of_univalent hf (hm hw))
    have hsub : V ⊆ f '' D := fun v hv => ⟨h v, hUD (hp.2.2.2.1 hv), hp.2.2.2.2.2 hv⟩
    have heq : EqOn h g V := fun v hv =>
      hf.2 (hUD (hp.2.2.2.1 hv)) (hm (hsub hv)) ((hp.2.2.2.2.2 hv).trans (hr (hsub hv)).symm)
    refine ⟨V, hr hw ▸ hwV, hsub, hp.2.1.1, fun v hv => ?_⟩
    exact (hp.2.1.2 v hv).congr_of_eventuallyEq
      (show h =ᶠ[𝓝 v] g from mem_of_superset (hp.2.1.1.mem_nhds hv) heq).symm
  refine ⟨hf.1, ⟨isOpen_iff_mem_nhds.mpr ?_, ?_⟩, mapsTo_image f D, hm, hl, hr⟩
  · intro w hw
    obtain ⟨V, hwV, hsub, hV⟩ := hlocal w hw
    exact mem_of_superset (hV.1.mem_nhds hwV) hsub
  · intro w hw
    obtain ⟨V, hwV, _, hV⟩ := hlocal w hw
    exact hV.2 w hwV

private theorem approx_of_deriv {f : ℂ → ℂ} {S : Set ℂ} {a : ℂ} {c : ℝ≥0}
    (ha : a ≠ 0) (hS : Convex ℝ S) (hf : ∀ x ∈ S, DifferentiableAt ℂ f x)
    (hd : ∀ x ∈ S, ‖deriv f x - a‖₊ ≤ c) :
    ApproximatesLinearOn f
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 a ha) : ℂ →L[ℂ] ℂ) S c := by
  have hder (x : ℂ) (hx : x ∈ S) :
      HasDerivAt (fun t => f t - t * a) (deriv f x - a) x := by
    convert (hf x hx).hasDerivAt.sub ((hasDerivAt_id x).mul_const a) using 1
    · rfl
    · simp
  have hLip := hS.lipschitzOnWith_of_nnnorm_deriv_le (C := c)
    (fun x hx => (hder x hx).differentiableAt) (fun x hx => by rw [(hder x hx).deriv]; exact hd x hx)
  intro x hx y hy
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
    Units.val_mk0, dist_eq_norm, sub_mul,
    show (f x - f y - (x * a - y * a)) = (f x - x * a - (f y - y * a)) by abel]
    using hLip.dist_le_mul x hx y hy

theorem regularInverseGermConvergence :
    Specs.YeChenExp.InverseLimit.regularInverseGermConvergence_type := by
  classical
  intro ι l _ O D f F z N h hz hdz hN hzN
  -- A single linear approximation gives a common inverse radius and Lipschitz bound.
  let A : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv F z) hdz)
  let b : ℝ≥0 := ‖(A.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹
  have hb : 0 < b := by
    apply inv_pos.mpr
    apply pos_iff_ne_zero.mpr
    intro he
    have hA : (A.symm : ℂ →L[ℂ] ℂ) = 0 := nnnorm_eq_zero.mp he
    have := congrArg (fun L : ℂ →L[ℂ] ℂ => A (L 1)) hA
    simp at this
  let c : ℝ≥0 := b / 2
  have hc : c < b := half_lt_self hb
  have hcp : 0 < c := half_pos hb
  have hdF : DifferentiableOn ℂ F D := fun x hx => (h.1.2 x hx).differentiableWithinAt
  have hdC := ((hdF.deriv h.1.1).continuousOn z hz).continuousAt (h.1.1.mem_nhds hz)
  have hn : D ∩ N ∈ 𝓝 z := (h.1.1.inter hN).mem_nhds ⟨hz, hzN⟩
  have hsmall : (deriv F) ⁻¹' ball (deriv F z) ((c : ℝ) / 2) ∈ 𝓝 z :=
    hdC (ball_mem_nhds _ (by positivity))
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hn hsmall)
  have hsub : closedBall z r ⊆ D ∩ N := fun x hx => (hrsub hx).1
  have hbd (x : ℂ) (hx : x ∈ closedBall z r) : ‖deriv F x - deriv F z‖ < (c : ℝ) / 2 :=
    by simpa only [mem_preimage, mem_ball, dist_eq_norm] using (hrsub hx).2
  have hK := h.2.2 (isCompact_closedBall z r) (hsub.trans inter_subset_left)
  have hK' := iteratedDeriv_compactConvergesOn l O D f F h 1
    (isCompact_closedBall z r) (hsub.trans inter_subset_left)
  have hderClose : ∀ᶠ i in l, ∀ x ∈ closedBall z r, ‖deriv (f i) x - deriv F x‖ < (c : ℝ) / 2 := by
    simpa only [iteratedDeriv_one, dist_eq_norm, norm_sub_rev] using
      (Metric.tendstoUniformlyOn_iff.mp hK'.2 _ (show 0 < (c : ℝ) / 2 by positivity))
  let B := ball z r
  have hFB : D12Complex.HolomorphicOn B F :=
    restrict_holomorphic h.1 isOpen_ball (ball_subset_closedBall.trans (hsub.trans inter_subset_left))
  have hFA : ApproximatesLinearOn F (A : ℂ →L[ℂ] ℂ) B c := by
    apply approx_of_deriv hdz (convex_ball z r) hFB.2
    intro x hx
    exact_mod_cast (show ‖deriv F x - deriv F z‖ ≤ (c : ℝ) by
      exact (hbd x (ball_subset_closedBall hx)).le.trans (by linarith [show (0 : ℝ) ≤ c by positivity]))
  have hfA : ∀ᶠ i in l, D12Complex.HolomorphicOn B (f i) ∧
      ApproximatesLinearOn (f i) (A : ℂ →L[ℂ] ℂ) B c := by
    filter_upwards [h.2.1, hK.1, hderClose] with i hi hinc hclose
    have hfB : D12Complex.HolomorphicOn B (f i) := restrict_holomorphic hi isOpen_ball
      (ball_subset_closedBall.trans hinc)
    refine ⟨hfB, approx_of_deriv hdz (convex_ball z r) hfB.2 fun x hx => ?_⟩
    have hx' : x ∈ closedBall z r := ball_subset_closedBall hx
    exact_mod_cast (show ‖deriv (f i) x - deriv F z‖ ≤ (c : ℝ) by
      calc
        _ ≤ ‖deriv (f i) x - deriv F x‖ + ‖deriv F x - deriv F z‖ := by
          simpa only [dist_eq_norm] using dist_triangle (deriv (f i) x) (deriv F x) (deriv F z)
        _ ≤ _ := by linarith [hclose x hx', hbd x hx'])
  let R : ℝ := ((b : ℝ) - c) * (r / 2)
  have hR : 0 < R := mul_pos (sub_pos.mpr (by exact_mod_cast hc)) (half_pos hr)
  let s : ℝ := R / 2
  have hs : 0 < s := half_pos hR
  let T := ball (F z) s
  have hsource : closedBall z (r / 2) ⊆ B := closedBall_subset_ball (half_lt_self hr)
  have hcover (u : ℂ → ℂ) (hu : ApproximatesLinearOn u (A : ℂ →L[ℂ] ℂ) B c)
      (hclose : dist (u z) (F z) < s) : T ⊆ u '' B := by
    have hs' := hu.closedBall_subset_target (Or.inr hc) isOpen_ball (half_pos hr).le hsource
    rw [ApproximatesLinearOn.toOpenPartialHomeomorph_target] at hs'
    refine fun w hw => hs' (show w ∈ closedBall (u z) R from ?_)
    have hw' : dist w (F z) < s := hw
    rw [mem_closedBall]
    calc
      _ ≤ dist w (F z) + dist (F z) (u z) := dist_triangle _ _ _
      _ ≤ R := by rw [dist_comm (F z)]; dsimp [s] at *; linarith
  have hcoverF : T ⊆ F '' B := hcover F hFA (by simpa using hs)
  have hcoverf : ∀ᶠ i in l, T ⊆ f i '' B := by
    filter_upwards [hfA, Metric.tendstoUniformlyOn_iff.mp hK.2 s hs] with i hi hclose
    exact hcover (f i) hi.2 (by simpa only [dist_comm] using hclose z (mem_closedBall_self hr.le))
  let g := Function.invFunOn F B
  let G := fun i => Function.invFunOn (f i) B
  have huniF : UnivalentOn B F := ⟨hFB, hFA.injOn (Or.inr hc)⟩
  have hpf := univalent_inverse huniF
  have hpg : ∀ᶠ i in l, D12Complex.BiholomorphicPair B (f i '' B) (f i) (G i) :=
    hfA.mono fun i hi => univalent_inverse ⟨hi.1, hi.2.injOn (Or.inr hc)⟩
  have hunif : TendstoUniformlyOn G g l T := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let L : ℝ≥0 := (b - c)⁻¹
    let δ : ℝ := ε / ((L : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hfA, hpg, hcoverf, Metric.tendstoUniformlyOn_iff.mp hK.2 δ hδ]
      with i hi hp ht he w hw
    have hGw := hp.2.2.2.1 (ht hw)
    have hgw := hpf.2.2.2.1 (hcoverF hw)
    have hle := (hi.2.antilipschitzWith (Or.inr hc)).le_mul_dist
      (⟨G i w, hGw⟩ : B) (⟨g w, hgw⟩ : B)
    change dist (G i w) (g w) ≤ (L : ℝ) * dist (f i (G i w)) (f i (g w)) at hle
    have hfw : F (g w) = w := hpf.2.2.2.2.2 (hcoverF hw)
    have hgfw : dist w (f i (g w)) = dist (F (g w)) (f i (g w)) :=
      congrArg (fun v => dist v (f i (g w))) hfw.symm
    rw [hp.2.2.2.2.2 (ht hw), hgfw, dist_comm (G i w) (g w)] at hle
    have hd := he (g w) (ball_subset_closedBall hgw)
    calc
      _ ≤ (L : ℝ) * dist (F (g w)) (f i (g w)) := hle
      _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left hd.le (by positivity)
      _ < ε := by
        dsimp [δ]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
  have hconv : HolomorphicConvergesOn l (fun _ => T) T G g := by
    refine ⟨restrict_holomorphic hpf.2.1 isOpen_ball hcoverF, ?_, fun _ _ hKT => ?_⟩
    · filter_upwards [hpg, hcoverf] with i hp ht
      exact restrict_holomorphic hp.2.1 isOpen_ball ht
    · exact ⟨Eventually.of_forall fun _ => hKT, hunif.mono hKT⟩
  refine ⟨r, s, hr, hs, hsub, g, G, huniF, hpf.2.2.2.1.comp hcoverF,
    fun _ hw => hpf.2.2.2.2.2 (hcoverF hw), hpf.2.2.2.2.1 (mem_ball_self hr), ?_, hconv,
    iteratedDeriv_compactConvergesOn l _ T G g hconv⟩
  filter_upwards [hK.1, hfA, hpg, hcoverf] with i hinc hi hp ht
  exact ⟨hinc, ⟨hi.1, hi.2.injOn (Or.inr hc)⟩, hp.2.2.2.1.comp ht,
    fun _ hw => hp.2.2.2.2.2 (ht hw)⟩

theorem markedInverseGermConvergence :
    Specs.YeChenExp.InverseLimit.markedInverseGermConvergence_type := by
  intro ι l _ O D f F z x y h hz hd hx hy
  obtain ⟨r, s, hr, hs, hrD, g, G, _, _, _, hgz, he, hc, hdconv⟩ :=
    regularInverseGermConvergence l O D f F z D h hz hd h.1.1 hz
  have hxB := hx.eventually (ball_mem_nhds z hr)
  have hyB := hy.eventually (ball_mem_nhds (F z) hs)
  have hxK : Tendsto x l (𝓝[closedBall z r] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, hxB.mono fun _ hi => ball_subset_closedBall hi⟩
  have hfx : Tendsto (fun i => f i (x i)) l (𝓝 (F z)) :=
    (h.2.2 (isCompact_closedBall z r) (hrD.trans inter_subset_left)).2.tendsto_comp
      (h.1.2 z hz).continuousAt.continuousWithinAt hxK
  refine ⟨s, hs, g, G, hgz, hc, hfx, ?_, ?_⟩
  · filter_upwards [he, hxB, hyB, hfx.eventually (ball_mem_nhds (F z) hs)] with i hi hxi hyi hfi
    exact ⟨hi.2.2.2, hyi, hfi, hi.2.1.2 (hi.2.2.1 hfi) hxi (hi.2.2.2 hfi)⟩
  · intro k
    let K := closedBall (F z) (s / 2)
    have hK : K ⊆ ball (F z) s := closedBall_subset_ball (half_lt_self hs)
    have hn : K ∈ 𝓝 (F z) := closedBall_mem_nhds _ (half_pos hs)
    have hdiff : DifferentiableOn ℂ g (ball (F z) s) :=
      fun w hw => (hc.1.2 w hw).differentiableWithinAt
    have ha := hdiff.analyticAt (ball_mem_nhds (F z) hs)
    have hcont : ContinuousAt (iteratedDeriv k g) (F z) :=
      by
        have han (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m g) (F z) := by
          induction m with
          | zero => simpa only [iteratedDeriv_zero] using ha
          | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
        exact (han k).continuousAt
    exact ((hdconv k (isCompact_closedBall _ _) hK).2).tendsto_comp
      hcont.continuousWithinAt (tendsto_nhdsWithin_iff.mpr ⟨hy, hy.eventually hn⟩)

private theorem eventually_forall_compact {ι X : Type} [TopologicalSpace X]
    {l : Filter ι} {K : Set X} (hK : IsCompact K) {P : ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ q : ι × X in l ×ˢ 𝓝 x, P q.1 q.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  have he : ∀ᶠ q : ι × X in l ×ˢ 𝓝ˢ K, P q.1 q.2 :=
    hK.mem_prod_nhdsSet_of_forall (s := {q | P q.1 q.2}) h
  exact he.curry.mono fun _ hi => hi.self_of_nhdsSet

private theorem eventually_injOn_compact {ι : Type} {l : Filter ι} [l.NeBot]
    {O : ι → Set ℂ} {D : Set ℂ} {f : ι → ℂ → ℂ} {F : ℂ → ℂ}
    (h : HolomorphicConvergesOn l O D f F) (hF : InjOn F D)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∀ᶠ i in l, InjOn (f i) K := by
  have hlocal (p : ℂ × ℂ) (hp : p ∈ K ×ˢ K) :
      ∀ᶠ q : ι × (ℂ × ℂ) in l ×ˢ 𝓝 p,
        q.2 ∈ K ×ˢ K → f q.1 q.2.1 = f q.1 q.2.2 → q.2.1 = q.2.2 := by
    rcases p with ⟨x, y⟩
    have hx := hKD hp.1
    have hy := hKD hp.2
    rw [nhds_prod_eq]
    -- Near the diagonal use local injectivity. Away from it the limit separates the pair.
    by_cases heq : x = y
    · subst y
      obtain ⟨r, s, hr, _, _, g, G, _, _, _, _, he, _, _⟩ :=
        regularInverseGermConvergence l O D f F x D h hx
          (deriv_ne_zero_of_univalent ⟨h.1, hF⟩ hx) h.1.1 hx
      have hb : ∀ᶠ w in 𝓝 x, w ∈ ball x r := ball_mem_nhds x hr
      exact (he.prod_mk (hb.prod_mk hb)).mono
        fun q hq _ he => hq.1.2.1.2 hq.2.1 hq.2.2 he
    · have hfne : F x ≠ F y := fun hxy => heq (hF hx hy hxy)
      let ε : ℝ := dist (F x) (F y) / 5
      have hε : 0 < ε := div_pos (dist_pos.mpr hfne) (by norm_num)
      have hx' : ∀ᶠ u in 𝓝 x, F u ∈ ball (F x) ε := (h.1.2 x hx).continuousAt (ball_mem_nhds (F x) hε)
      have hy' : ∀ᶠ v in 𝓝 y, F v ∈ ball (F y) ε := (h.1.2 y hy).continuousAt (ball_mem_nhds (F y) hε)
      have hu := Metric.tendstoUniformlyOn_iff.mp (h.2.2 hK hKD).2 ε hε
      refine (hu.prod_mk (hx'.prod_mk hy')).mono fun ⟨i, u, v⟩ hq hmem he => ?_
      have hxu : dist (F u) (F x) < ε := hq.2.1
      have hyv : dist (F v) (F y) < ε := hq.2.2
      have hu' := hq.1 u hmem.1
      have hv' := hq.1 v hmem.2
      have htri₁ := dist_triangle (F x) (F u) (F y)
      have htri₂ := dist_triangle (F u) (f i u) (F y)
      have htri₃ := dist_triangle (f i v) (F v) (F y)
      rw [dist_comm (F x) (F u)] at htri₁
      rw [he] at htri₂
      rw [he] at hu'
      rw [dist_comm (f i v) (F v)] at htri₃
      dsimp [ε] at *
      exfalso
      linarith
  filter_upwards [eventually_forall_compact (hK.prod hK)
    (P := fun i p => p ∈ K ×ˢ K → f i p.1 = f i p.2 → p.1 = p.2) hlocal] with i hi x hx y hy he
  exact hi (x,y) ⟨hx,hy⟩ ⟨hx,hy⟩ he

theorem eventually_univalent_near_compact :
    Specs.YeChenExp.InverseLimit.eventually_univalent_near_compact_type := by
  intro ι l _ O D f F h hF K hK hKD
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hK h.1.1 hKD
  refine ⟨interior L, isOpen_interior, hKL, interior_subset.trans hLD, ?_⟩
  filter_upwards [h.2.1, (h.2.2 hL hLD).1, eventually_injOn_compact h hF hL hLD]
    with i hi hinc hinj
  exact ⟨interior_subset.trans hinc,
    restrict_holomorphic hi isOpen_interior (interior_subset.trans hinc), hinj.mono interior_subset⟩

theorem inverseOnCompacta :
    Specs.YeChenExp.InverseLimit.inverseOnCompacta_type := by
  classical
  intro ι l _ O D f F h hF
  let _ : LocallyCompactSpace D := h.1.1.locallyCompactSpace
  let E := CompactExhaustion.choice D
  let K : ℕ → Set ℂ := fun n => Subtype.val '' E n
  have hK (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hKD (n : ℕ) : K n ⊆ D := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hmono : Monotone K := fun _ _ hnm => image_mono (E.subset hnm)
  have hstep (n : ℕ) : K n ⊆ interior (K (n + 1)) := by
    exact (image_mono (E.subset_interior_succ n)).trans
      (h.1.1.isOpenEmbedding_subtypeVal.isOpenMap.image_interior_subset _)
  -- The union of the eligible nested source pieces retains injectivity.
  let good := fun i n => K n ⊆ O i ∧ InjOn (f i) (K n)
  have hgood (n : ℕ) : ∀ᶠ i in l, good i n :=
    ((h.2.2 (hK n) (hKD n)).1).and (eventually_injOn_compact h hF (hK n) (hKD n))
  let V := fun i => ⋃ n, ⋃ (_ : good i n), interior (K n)
  have hVopen (i : ι) : IsOpen (V i) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  have hVsub (i : ι) : V i ⊆ O i ∩ D := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨hgood, hz⟩ := mem_iUnion.mp hn
    exact ⟨hgood.1 (interior_subset hz), hKD n (interior_subset hz)⟩
  have hVin (i : ι) : InjOn (f i) (V i) := by
    intro x hx y hy he
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    obtain ⟨hm', hx'⟩ := mem_iUnion.mp hm
    obtain ⟨hn', hy'⟩ := mem_iUnion.mp hn
    rcases le_total m n with hmn | hnm
    · exact hn'.2 (hmono hmn (interior_subset hx')) (interior_subset hy') he
    · exact hm'.2 (interior_subset hx') (hmono hnm (interior_subset hy')) he
  have hVex (L : Set ℂ) (hL : IsCompact L) (hLD : L ⊆ D) : ∀ᶠ i in l, L ⊆ V i := by
    have hpre : IsCompact (Subtype.val ⁻¹' L : Set D) :=
      h.1.1.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr (by
        rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hLD])
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hpre
    filter_upwards [hgood (n + 1)] with i hi x hx
    have hxK : x ∈ K n := ⟨⟨x, hLD hx⟩, hn hx, rfl⟩
    exact mem_iUnion.mpr ⟨n + 1, mem_iUnion.mpr ⟨hi, hstep n hxK⟩⟩
  let g := Function.invFunOn F D
  let G := fun i => Function.invFunOn (f i) (V i)
  have hg := univalent_inverse (show UnivalentOn D F from ⟨h.1, hF⟩)
  have hG : ∀ᶠ i in l, D12Complex.BiholomorphicPair (V i) (f i '' V i) (f i) (G i) :=
    h.2.1.mono fun i hi => univalent_inverse
      ⟨restrict_holomorphic hi (hVopen i) ((hVsub i).trans inter_subset_left), hVin i⟩
  have hloc (w : ℂ) (hw : w ∈ F '' D) :
      ∃ T : Set ℂ, T ∈ 𝓝 w ∧ T ⊆ F '' D ∧
        (∀ᶠ i in l, T ⊆ f i '' V i) ∧ TendstoUniformlyOn G g l T := by
    have hz := hg.2.2.2.1 hw
    have hFw := hg.2.2.2.2.2 hw
    obtain ⟨r, s, hr, hs, hrD, j, J, _, hjm, hjr, _, hJi, hc, _⟩ :=
      regularInverseGermConvergence l O D f F (g w) D h hz
        (deriv_ne_zero_of_univalent ⟨h.1, hF⟩ hz) h.1.1 hz
    let S := closedBall (g w) r
    let T := closedBall (F (g w)) (s / 2)
    have hTb : T ⊆ ball (F (g w)) s := closedBall_subset_ball (half_lt_self hs)
    have hSD : S ⊆ D := hrD.trans inter_subset_left
    have hjD (v : ℂ) (hv : v ∈ T) : j v ∈ D :=
      hSD (ball_subset_closedBall (hjm (hTb hv)))
    have hTD : T ⊆ F '' D := fun v hv => ⟨j v, hjD v hv, hjr (hTb hv)⟩
    have hjg : EqOn j g T := fun v hv =>
      hF (hjD v hv) (hg.2.2.2.1 (hTD hv)) ((hjr (hTb hv)).trans (hg.2.2.2.2.2 (hTD hv)).symm)
    have hTV : ∀ᶠ i in l, T ⊆ f i '' V i ∧ EqOn (J i) (G i) T := by
      filter_upwards [hJi, hVex S (isCompact_closedBall _ _) hSD, hG] with i hi hS hi'
      have hJV (v : ℂ) (hv : v ∈ T) : J i v ∈ V i :=
        hS (ball_subset_closedBall (hi.2.2.1 (hTb hv)))
      have hTi : T ⊆ f i '' V i := fun v hv => ⟨J i v, hJV v hv, hi.2.2.2 (hTb hv)⟩
      exact ⟨hTi, fun v hv => hVin i (hJV v hv) (hi'.2.2.2.1 (hTi hv))
        ((hi.2.2.2 (hTb hv)).trans (hi'.2.2.2.2.2 (hTi hv)).symm)⟩
    refine ⟨T, hFw ▸ closedBall_mem_nhds (F (g w)) (half_pos hs), hTD, hTV.mono fun _ hi => hi.1, ?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hu := Metric.tendstoUniformlyOn_iff.mp
      (hc.2.2 (isCompact_closedBall _ _) hTb).2 ε hε
    filter_upwards [hTV, hu] with i hi hui v hv
    rw [← hi.2 hv, ← hjg hv]
    exact hui v hv
  have hconv : HolomorphicConvergesOn l (fun i => f i '' V i) (F '' D) G g := by
    refine ⟨hg.2.1, hG.mono fun _ hi => hi.2.1, ?_⟩
    intro L hL hLD
    constructor
    · apply eventually_forall_compact hL (P := fun i w => w ∈ f i '' V i)
      intro w hw
      obtain ⟨T, hwT, _, hTi, _⟩ := hloc w (hLD hw)
      exact (hTi.prod_mk (show ∀ᶠ v in 𝓝 w, v ∈ T from hwT)).mono fun _ hq => hq.1 hq.2
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      apply eventually_forall_compact hL (P := fun i w => dist (g w) (G i w) < ε)
      intro w hw
      obtain ⟨T, hwT, _, _, hu⟩ := hloc w (hLD hw)
      exact ((Metric.tendstoUniformlyOn_iff.mp hu ε hε).prod_mk
        (show ∀ᶠ v in 𝓝 w, v ∈ T from hwT)).mono fun _ hq => hq.1 _ hq.2
  exact ⟨V, g, G, hVsub, hVex, hg, hG, hconv, iteratedDeriv_compactConvergesOn l _ _ G g hconv⟩

end YeChenExp
