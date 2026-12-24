import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPatches
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

open Set Filter Metric
open scoped Topology Matrix

noncomputable section

namespace YeChenII

open HiPatchesSpec
open D12Complex (SphereCoordinate sphereCoordinate)
open GermSpec (Model Holomorphic chart coordinateMap)
open CompactConvergenceSpec (coordinateDomain)
open private holomorphic_restrict analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private injOn_of_derivative_close from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem open_cover_reachable {X I : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsPreconnected U) (V : I → Set X) (R : I → Prop)
    (ho : ∀ i, IsOpen (V i)) (hV : ∀ i, V i ⊆ U) (hcover : U ⊆ ⋃ i, V i)
    (hstep : ∀ i j, R i → (V i ∩ V j).Nonempty → R j)
    {i₀ : I} (hi₀ : R i₀) (hne : (V i₀).Nonempty) :
    U ⊆ ⋃ i : {i // R i}, V i := by
  classical
  let L := ⋃ i : {i // R i}, V i
  let M := ⋃ i : {i // ¬ R i}, V i
  apply IsPreconnected.subset_left_of_subset_union (u := L) (v := M)
      (isOpen_iUnion fun i => ho i) (isOpen_iUnion fun i => ho i) _ _ _ hU
  · refine disjoint_left.mpr fun z hzL hzM => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzL
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzM
    exact j.2 (hstep i j i.2 ⟨z, hi, hj⟩)
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    by_cases h : R i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
  · obtain ⟨z, hz⟩ := hne
    exact ⟨z, hV i₀ hz, mem_iUnion.mpr ⟨⟨i₀, hi₀⟩, hz⟩⟩

private theorem isPathConnected_ball_diff_countable {E : Set ℂ} (hE : E.Countable)
    (a : ℂ) {r : ℝ} (hr : 0 < r) : IsPathConnected (ball a r \ E) := by
  let g := OpenPartialHomeomorph.univBall a r
  have hs : g.source = univ := OpenPartialHomeomorph.univBall_source a r
  have ht : g.target = ball a r := OpenPartialHomeomorph.univBall_target a hr
  have hginj : Function.Injective g := fun _ _ =>
    g.injOn (by simp [hs]) (by simp [hs])
  have hc := hE.preimage hginj
  have hp := hc.isPathConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
  have himg : g '' (g ⁻¹' E)ᶜ = ball a r \ E := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨ht ▸ g.map_source (by simp [hs]), hw⟩
    · intro hz
      have hz' : z ∈ g.target := ht.symm ▸ hz.1
      exact ⟨g.symm z, by simpa [g.right_inv hz'] using hz.2, g.right_inv hz'⟩
  rw [← himg]
  exact hp.image (OpenPartialHomeomorph.continuous_univBall a r)

theorem joinedIn_diff_discrete : joinedIn_diff_discrete_type := by
  intro U E hU _ _ hiso x hx y hy
  have hE : E.Countable := by
    apply (HereditarilyLindelofSpace.isLindelof E).countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro e he
    obtain ⟨r, hr, hsub⟩ := hiso e he
    exact ⟨ball e r, isOpen_ball, hsub.antisymm (singleton_subset_iff.mpr ⟨mem_ball_self hr, he⟩)⟩
  let I := {p : ℂ × ℝ // 0 < p.2 ∧ ball p.1 p.2 ⊆ U}
  let V (p : I) := ball p.val.1 p.val.2
  have hcover : U ⊆ ⋃ i, V i := by
    intro z hz
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU.2.1 z hz
    exact mem_iUnion.mpr ⟨⟨(z, r), hr, hsub⟩, mem_ball_self hr⟩
  let R (p : I) := ∀ z ∈ V p \ E, JoinedIn (U \ E) x z
  have path (i : I) : IsPathConnected (V i \ E) :=
    isPathConnected_ball_diff_countable hE _ i.2.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx.1)
  have hR : R i := fun z hz =>
    ((path i).joinedIn x ⟨hi, hx.2⟩ z hz).mono (sdiff_subset_sdiff_left i.2.2)
  have hstep (i j : I) (hi : R i) (hij : (V i ∩ V j).Nonempty) : R j := by
    obtain ⟨w, hw, hw'⟩ := (hE.dense_compl ℝ).inter_open_nonempty _ (isOpen_ball.inter isOpen_ball) hij
    exact fun z hz => (hi w ⟨hw.1, hw'⟩).trans
      (((path j).joinedIn w ⟨hw.2, hw'⟩ z hz).mono (sdiff_subset_sdiff_left j.2.2))
  have hh := open_cover_reachable hU.2.2 V R (fun _ => isOpen_ball) (fun i => i.2.2)
    hcover hstep hR ⟨x, hi⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hh hy.1)
  exact j.2 y ⟨hj, hy.2⟩

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

private theorem kernel_domain (hh : HasRescaledPatchConvergence h) : IsDomain h.kernel :=
  isDomain_pointedKernel h.complementLimit hh.1.1 hh.1.2.1

open D12Complex.Mobius
open D12Complex (finiteCoordinate planeSphereHolomorphicAt_iff_chart)

private theorem physical_chart_mobius (c : SphereCoordinate) (v : UnitPhase) (x : S)
    {r : ℝ} (hr : 0 < r) :
    ∃ M : Coefficients, Regular M ∧ DiskSpec.A c v x r = mobiusMap M ∘ sphereFinite := by
  obtain ⟨P, hP, he⟩ := rotationAt_mobius c v x
  let Q : Coefficients := !![(r : ℂ), 0; 0, 1]
  have hQ : Regular Q := by
    change Q.det ≠ 0
    simpa [Q, Matrix.det_fin_two] using (Complex.ofReal_ne_zero.mpr hr.ne')
  refine ⟨P * Q, regular_mul P Q hP hQ, ?_⟩
  rw [mobiusMap_mul P Q hP hQ]
  funext z
  change rotationAt c v x (sphereFinite ((r : ℂ) * z)) =
    mobiusMap P (mobiusMap Q (sphereFinite z))
  rw [he]
  congr 1
  have hq := mobiusMap_pair Q z 1 (Or.inr one_ne_zero)
  simpa [Q, spherePair] using hq.symm

private theorem finite_embedding_holomorphic : PlaneSphereHolomorphicOn univ sphereFinite := by
  refine ⟨isOpen_univ, fun z _ => ?_⟩
  apply (planeSphereHolomorphicAt_iff_chart _ z .finite (OnePoint.coe_ne_infty z)).mpr
  exact ⟨D12Complex.continuous_sphereFinite.continuousAt, analytic_germ.mpr analyticAt_id⟩

private theorem physical_prefix_holomorphic (n j : ℕ) (hs : 0 < h.sourceScale n) :
    PlaneSphereHolomorphicOn univ (h.physicalPrefix j n) := by
  obtain ⟨M, hM, he⟩ := physical_chart_mobius h.sourceCoord h.sourcePhase
    (h.levels.history n).source hs
  have hS : Holomorphic (M := .plane) (N := .sphere) univ (h.sourceChart n) := by
    change Holomorphic (M := .plane) (N := .sphere) univ
      (DiskSpec.A h.sourceCoord h.sourcePhase (h.levels.history n).source (h.sourceScale n))
    rw [he]
    exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      finite_embedding_holomorphic (mobiusMap_holomorphic M hM) (mapsTo_univ _ _)
  obtain ⟨g, hg⟩ := rat_iterate f ((h.levels.history n).length - j)
  change Holomorphic (M := .plane) (N := .sphere) univ
    (RatdefsSpec.ratIterate f ((h.levels.history n).length - j) ∘ h.sourceChart n)
  rw [← hg]
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    hS (rat_holomorphic g) (mapsTo_univ _ _)

private theorem eventually_chart_data (hh : HasRescaledPatchConvergence h) :
    ∀ᶠ n in LimitSpec.freeFilter u, 0 < h.sourceScale n ∧
      ∃ M : Coefficients, Regular M ∧ h.terminalChart n = mobiusMap M ∘ sphereFinite := by
  filter_upwards [hh.2.1] with n ⟨hs, ht⟩
  refine ⟨hs, ?_⟩
  cases he : h.terminal with
  | positiveScale =>
      simp only [he] at ht
      simp only [HiRescaledSpec.RescaledHistory.terminalChart, he]
      exact physical_chart_mobius h.targetCoord h.targetPhase h.q ht
  | smallerScale c v y s k =>
      simp only [he] at ht
      simp only [HiRescaledSpec.RescaledHistory.terminalChart, he]
      exact physical_chart_mobius c v (y n) ht

private theorem chart_inv_holomorphic {g : ℂ → S} {A : ℂ → S} {T : S → S}
    (hg : PlaneSphereHolomorphicOn univ g) (hT : SphereHolomorphicOn univ T)
    (hinj : Function.Injective T) (hA : ∀ z, T (A z) = sphereFinite z) :
    HolomorphicOn (g ⁻¹' range A) (LimitSpec.chartInverse univ A ∘ g) := by
  have hAg : Function.Injective A :=
    fun x y hxy => by
      have hh : sphereFinite x = sphereFinite y := by simpa only [hA] using congrArg T hxy
      exact OnePoint.coe_injective hh
  have hcomp : PlaneSphereHolomorphicOn univ (T ∘ g) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hg hT (mapsTo_univ _ _)
  have hcont : Continuous (T ∘ g) :=
    continuous_iff_continuousAt.mpr fun z => (hcomp.2 z trivial).1
  have hdom : g ⁻¹' range A = (T ∘ g) ⁻¹' (sphereCoordinate .finite).source := by
    ext z
    change (∃ w, A w = g z) ↔ T (g z) ≠ sphereInfty
    constructor
    · rintro ⟨w, hw⟩
      rw [← hw, hA]
      exact OnePoint.coe_ne_infty w
    · intro hz
      cases he : T (g z) using OnePoint.rec with
      | infty => exact (hz he).elim
      | coe w => exact ⟨w, hinj ((hA w).trans he.symm)⟩
  have ho : IsOpen (g ⁻¹' range A) := by
    rw [hdom]
    exact isClosed_singleton.isOpen_compl.preimage hcont
  refine ⟨ho, fun z hz => ?_⟩
  have hz' := hdom ▸ hz
  have hd := ((planeSphereHolomorphicAt_iff_chart (T ∘ g) z .finite hz').mp
    (hcomp.2 z trivial)).2.differentiableAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with w hw
  obtain ⟨a, ha⟩ := hw
  change LimitSpec.chartInverse univ A (g w) = finiteCoordinate (T (g w))
  rw [← ha, hA]
  exact hAg.injOn.leftInvOn_invFunOn (mem_univ a)

theorem rescaledFullHolomorphicConvergence : rescaledFullHolomorphicConvergence_type := by
  intro d f u h hh
  refine ⟨(kernel_domain hh).2.1, ?_, hh.2.2⟩
  filter_upwards [eventually_chart_data hh] with n ⟨hs, M, hM, he⟩
  let T := mobiusMap (inverseCoefficients M)
  exact chart_inv_holomorphic (physical_prefix_holomorphic n 0 hs)
    (mobiusMap_holomorphic _ (regular_inverseCoefficients _ hM))
    (mobiusMap_bijective _ (regular_inverseCoefficients _ hM)).injective
    (fun z => by rw [he]; exact (mobiusMap_inverse M hM).1 (sphereFinite z))

theorem rescaledZeroLagLimit : rescaledZeroLagLimit_type := by
  intro d f u h hh
  let : NeBot (LimitSpec.freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  refine ⟨holomorphicLimit (rescaledFullHolomorphicConvergence hh), ?_⟩
  exact ⟨⟨fun _ => 0, Eventually.of_forall fun _ => Nat.zero_le _⟩, rfl, hh.2.2⟩

private theorem analytic_limit (hh : HasRescaledPatchConvergence h) :
    AnalyticOnNhd ℂ h.F h.kernel := by
  have hd : DifferentiableOn ℂ h.F h.kernel := fun z hz =>
    ((rescaledZeroLagLimit hh).1.2 z hz).differentiableWithinAt
  exact hd.analyticOnNhd (kernel_domain hh).2.1

theorem rescaledRegularSource : rescaledRegularSource_type := by
  intro d f u h hh hnonconst
  have hB := kernel_domain hh
  have hF := analytic_limit hh
  have hdiff : DifferentiableOn ℂ h.F h.kernel := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hd := hF.deriv
  obtain ⟨x, hx, y, hy, hxy⟩ := hnonconst
  have hn : ¬ EqOn (deriv h.F) 0 h.kernel := by
    intro he
    apply hxy
    exact (hB.2.1.eqOn_of_deriv_eq hB.2.2 hdiff (differentiableOn_const (h.F y))
      (fun z hz => by simpa only [deriv_const, Pi.zero_apply] using he hz) hy rfl) hx
  let E := {z ∈ h.kernel | deriv h.F z = 0}
  have heq : h.kernel \ E = regularSource h := by
    ext z
    simp [E, regularSource]
  have ho : IsOpen (regularSource h) :=
    (hd.continuousOn).isOpen_inter_preimage hB.2.1 isClosed_singleton.isOpen_compl
  have hiso (e : ℂ) (he : e ∈ E) : ∃ r > 0, ball e r ∩ E ⊆ {e} := by
    have hne : ∀ᶠ z in 𝓝[≠] e, deriv h.F z ≠ 0 :=
      not_frequently.mp (fun hh => hn (hd.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hB.2.2 he.1 hh))
    rw [eventually_nhdsWithin_iff] at hne
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hne
    refine ⟨r, hr, fun z hz => mem_singleton_iff.mpr ?_⟩
    by_contra hze
    exact hsub hz.1 hze hz.2.2
  have hregular : (regularSource h).Nonempty := by
    by_contra he
    apply hn
    intro b hb
    by_contra hdb
    exact he ⟨b, hb, hdb⟩
  obtain ⟨b, hb⟩ := hregular
  refine ⟨ho, b, hb, ?_⟩
  intro z hz
  rw [← heq] at ho hb hz ⊢
  exact joinedIn_diff_discrete hB (fun _ he => he.1) ho hiso b hb z hz


private theorem prefix_injective {V : Set ℂ} {n : ℕ} (hfull : InjOn (h.prefix 0 n) V)
    (j : ℕ) (hj : j ≤ (h.levels.history n).length) :
    InjOn (h.physicalPrefix j n) V := by
  intro x hx y hy he
  apply hfull hx hy
  apply congrArg (LimitSpec.chartInverse univ (h.terminalChart n))
  change f.val^[((h.levels.history n).length - j)] (h.sourceChart n x) =
    f.val^[((h.levels.history n).length - j)] (h.sourceChart n y) at he
  change f.val^[(h.levels.history n).length - 0] (h.sourceChart n x) =
    f.val^[(h.levels.history n).length - 0] (h.sourceChart n y)
  rw [Nat.sub_zero, ← Nat.add_sub_of_le hj, Function.iterate_add_apply, Function.iterate_add_apply, he]

theorem rescaledRegularDisk : rescaledRegularDisk_type := by
  intro d f u h hh z hz
  have han := analytic_limit hh
  have ho : IsOpen (regularSource h) :=
    han.deriv.continuousOn.isOpen_inter_preimage (kernel_domain hh).2.1
      isClosed_singleton.isOpen_compl
  have hF := (han z hz.1).deriv.continuousAt
  let a := deriv h.F z
  have ha : a ≠ 0 := hz.2
  have hp : 0 < ‖a‖ / 4 := by positivity
  have hm : regularSource h ∩ (deriv h.F) ⁻¹' ball a (‖a‖ / 4) ∈ 𝓝 z :=
    inter_mem (ho.mem_nhds hz) (hF (ball_mem_nhds a hp))
  obtain ⟨R, hR, hclosed⟩ := nhds_basis_closedBall.mem_iff.mp hm
  refine ⟨R, hR, fun r hr hrR => ⟨hr, R, hrR, hclosed.trans inter_subset_left, ?_⟩⟩
  have hc := rescaledFullHolomorphicConvergence hh
  have hsub : closedBall z R ⊆ h.kernel := fun w hw => (hclosed hw).1.1
  let : NeBot (LimitSpec.freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  have hder := coordinateDerivativeConvergence hc () () 1
  have hder' : LimitSpec.TendstoLocallyUniformlyOn (LimitSpec.freeFilter u) dist
      (h.prefixDomain 0) (fun n => deriv (h.prefix 0 n)) h.kernel (deriv h.F) := by
    have he (g : ℂ → ℂ) : coordinateMap (M := .plane) (N := .plane) () () g = g := rfl
    simpa [coordinateDomain, chart, he, iteratedDeriv_one] using hder
  filter_upwards [hc.2.1, hc.2.2.1 _ (isCompact_closedBall z R) hsub,
    hder'.2 _ (isCompact_closedBall z R) hsub _ hp, eventually_chart_data hh] with
      n hn hdom hd ⟨hs, M, hM, he⟩
  have hD := ball_subset_closedBall.trans hdom
  have hnear (w : ℂ) (hw : w ∈ ball z R) : ‖deriv (h.prefix 0 n) w - a‖ ≤ ‖a‖ / 2 := by
    have hw' := ball_subset_closedBall hw
    have h1 : ‖deriv (h.prefix 0 n) w - deriv h.F w‖ < ‖a‖ / 4 := by
      simpa [dist_eq_norm] using hd w hw'
    have h2 : ‖deriv h.F w - a‖ < ‖a‖ / 4 := by
      simpa [dist_eq_norm] using (hclosed hw').2
    have hh := dist_triangle (deriv (h.prefix 0 n) w) (deriv h.F w) a
    simp only [dist_eq_norm] at hh
    linarith
  have hn' : HolomorphicOn (h.prefixDomain 0 n) (h.prefix 0 n) := hn
  have hfull : InjOn (h.prefix 0 n) (ball z R) :=
    injOn_of_derivative_close (convex_ball z R) ha (fun w hw => hn'.2 w (hD hw)) hnear
  let T := mobiusMap (inverseCoefficients M)
  have hT : SphereHolomorphicOn univ T :=
    mobiusMap_holomorphic _ (regular_inverseCoefficients _ hM)
  have hTin : Function.Injective T :=
    (mobiusMap_bijective _ (regular_inverseCoefficients _ hM)).injective
  refine ⟨hdom, ⟨⟨isOpen_ball, fun w hw => hn'.2 w (hD hw)⟩, hfull⟩, T, hT, hTin,
    fun w => ?_, fun j hj => ?_⟩
  · rw [he]
    exact (mobiusMap_inverse M hM).1 (sphereFinite w)
  · have hhol : Holomorphic (M := .plane) (N := .sphere) (ball z R) (h.physicalPrefix j n) :=
      holomorphic_restrict (physical_prefix_holomorphic n j hs) isOpen_ball (subset_univ _)
    have hji := prefix_injective hfull j hj
    exact ⟨⟨hhol, hji⟩,
      ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hhol hT (mapsTo_univ _ _),
        hTin.comp_injOn hji⟩⟩

theorem rescaledRegularDiskChains : rescaledRegularDiskChains_type := by
  classical
  intro d f u h hh hnonconst b hb K hK hsub
  let I := {D : ℂ × ℝ // IsRescaledRegularDisk h D}
  let V (i : I) := diskInterior i.val
  have hV (i : I) : V i ⊆ regularSource h := by
    obtain ⟨_, R, hR, hclosed, _⟩ := i.2
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.le)).trans hclosed
  have hcover : regularSource h ⊆ ⋃ i, V i := by
    intro z hz
    obtain ⟨δ, hδ, hd⟩ := rescaledRegularDisk hh z hz
    have hp : 0 < δ / 2 := by positivity
    exact mem_iUnion.mpr ⟨⟨(z, δ / 2), hd _ hp (by linarith)⟩, mem_ball_self hp⟩
  let Good (c : List (ℂ × ℝ) × (ℂ × ℝ)) : Prop :=
    let L := c.1 ++ [c.2]
    (∀ D ∈ L, IsRescaledRegularDisk h D) ∧ L.IsChain diskOverlap ∧
      ∃ D, L.head? = some D ∧ b ∈ diskInterior D
  let R (i : I) := ∃ L, Good (L, i.val)
  have hstep (i j : I) (hi : R i) (hij : (V i ∩ V j).Nonempty) : R j := by
    obtain ⟨L, hL, hc, D, hhead, hbD⟩ := hi
    refine ⟨L ++ [i.val], ?_, ?_, D, ?_, hbD⟩
    · intro E hE
      rcases List.mem_append.mp hE with hm | hm
      · exact hL E hm
      · simpa using (List.mem_singleton.mp hm).symm ▸ j.2
    · refine hc.append (by simp) ?_
      simpa [diskOverlap, V] using hij
    · change ((L ++ [i.val]) ++ [j.val]).head? = some D
      change (L ++ [i.val]).head? = some D at hhead
      rw [List.head?_append, hhead]
      rfl
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hb)
  have hRi : R i := ⟨[], by simpa using i.2, by simp, i.val, rfl, hi⟩
  have hK' : K ⊆ ⋃ c : {c // Good c}, diskInterior c.val.2 := by
    intro z hz
    have hreach := open_cover_reachable (IsPathConnected.isConnected (rescaledRegularSource hh hnonconst).2).2 V R
      (fun _ => isOpen_ball) hV hcover hstep hRi ⟨b, hi⟩ (hsub hz)
    obtain ⟨j, hj⟩ := mem_iUnion.mp hreach
    obtain ⟨L, hL⟩ := j.2
    exact mem_iUnion.mpr ⟨⟨(L, j.val.val), hL⟩, hj⟩
  obtain ⟨C, hC⟩ := hK.elim_finite_subcover (fun c : {c // Good c} => diskInterior c.val.2)
    (fun _ => isOpen_ball) hK'
  refine ⟨C.image Subtype.val, ?_, ?_⟩
  · intro c hc
    obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hc
    exact c'.2
  · intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hC hz)
    obtain ⟨hm, hz'⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨c.val, mem_iUnion.mpr ⟨Finset.mem_image_of_mem Subtype.val hm, hz'⟩⟩

end YeChenII
