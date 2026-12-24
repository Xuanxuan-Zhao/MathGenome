import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Mergers
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPuncture
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiInterior
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNoTrap
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPuncture
open Set Filter Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open DiskSpec HiRescaledSpec LimitSpec RatdefsSpec HiFactoringSpec
open HiManyLiftsSpec HiInteriorSpec HistorySpec CoverdefsSpec KerneldefsSpec
open MergersSpec HiPunctureSpec
open GermSpec (Holomorphic derivativeNorm chosenChart)

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

private structure InteriorMerger (h : HiRescaledSpec.RescaledHistory f u) (Ψ : ℂ → ℂ) (Z : ℂ) (γ : ℝ)
    (i : RescaledLagSequence h) where
  label : HistoryCriticalPoint f
  julia : label.val ∈ DynSpec.juliaSet f
  coord : SphereCoordinate
  phase : UnitPhase
  coord_mem : label.val ∈ (sphereCoordinate coord).source
  center : Tendsto (lagCenter i) (freeFilter u) (𝓝 label.val)
  E : Set S
  g : ℂ → ℂ
  ζ : ℂ
  kernel : IsLagKernel i coord phase E
  prefixLimit : HasIterateChartLimit f u (fun n => (h.levels.history n).length - i.val n)
    h.sourceChart (fun n => (h.levels.history n).level (h.levels.history n).length)
    (lagChart i coord phase) h.kernel g
  maps : MapsTo g h.kernel (pointedKernel E)
  nonconstant : ∃ z ∈ h.kernel, ∃ w ∈ h.kernel, g z ≠ g w
  label_range : ∀ᶠ n in freeFilter u, label.val ∈ range (lagChart i coord phase n)
  label_limit : Tendsto (fun n => chartInverse univ (lagChart i coord phase n) label.val)
    (freeFilter u) (𝓝 ζ)
  ζ_mem : ζ ∈ pointedKernel E
  path_limit : Tendsto (fun ν : ℝ => g (Ψ (ν : ℂ))) atTop (𝓝 ζ)
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter u,
    γ * (h.units n label).val ≤ sphericalDist (h.physicalPrefix (i.val n) n Z) label.val ∧
    sphericalDist (h.physicalPrefix (i.val n) n Z) label.val ≤ C * lagRadius i n ∧
    coveringRadius (lagLevel i n) label.val ≤ (h.units n label).val
  comparable : ScalesComparable (freeFilter u) (lagRadius i)
    (fun n => coveringRadius (lagLevel i n) label.val)

private theorem ratNonconstantOnSphere (f : Rat d) :
    GermSpec.ComponentwiseNonconstant univ f.val := by
  intro y _ hy
  apply rat_nonconstant f
  refine ⟨f.val y, funext fun w => hy ?_⟩
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ w

open private chart_open chart_continuous analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem historyCriticalLabelsFinite (f : Rat d) : Finite (HistoryCriticalPoint f) := by
  let C := GermSpec.criticalPoints (M := .sphere) (N := .sphere) univ f.val
  have hf : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ f.val :=
    rat_holomorphic f
  have hn := ratNonconstantOnSphere f
  have hC : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    let c := chosenChart .sphere x
    let e := chosenChart .sphere (f.val x)
    let G := GermSpec.coordinateMap c e f.val
    have hc := Germs.chart_valid .sphere x
    have he := Germs.chart_valid .sphere (f.val x)
    have hx' : x ∉ C := hx
    have hGx : deriv G (GermSpec.chart c x) ≠ 0 :=
      fun hz => hx' ((Germs.derivative_order c e hf hn (mem_univ x) hc he).2.mpr hz)
    have hAt := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp hf).2 x (mem_univ x)
    have hcont := (analytic_germ.mp (hAt.2 c e hc he)).deriv.continuousAt
    have hchart := chart_continuous c hc
    have hne : ∀ᶠ y in 𝓝 x, deriv G (GermSpec.chart c y) ≠ 0 :=
      (hcont.tendsto.comp hchart.tendsto).eventually (isOpen_ne.mem_nhds hGx)
    filter_upwards [(chart_open c).mem_nhds hc, hAt.1.eventually ((chart_open e).mem_nhds he), hne]
      with y hy hy' hy''
    exact fun hcy => hy'' ((Germs.derivative_order c e hf hn (mem_univ y) hy hy').2.mp hcy)
  exact (hC.isCompact.finite (Germs.discrete_critical hf hn).1).to_subtype

private theorem repeatedMerger
    (α : ℝ) (hp : IsPositiveRescaledHistory h) (hα : ‖h.F 0‖ < α) (hα₀ : α < h.α₀)
    {a : ℂ} {M Mi Φ Ψ : ℂ → ℂ} (ha : a ∈ disk 0 α)
    (hM : D12Complex.BiholomorphicPair (disk 0 α) unitDisk M Mi) (hMa : M a = 0)
    (hΦ : D12Complex.BiholomorphicPair (h.positiveComponent α) rightHalfPlane Φ Ψ)
    (he : EqOn (M ∘ h.F) (fun z => Complex.exp (-Φ z)) (h.positiveComponent α)) :
    ∃ Z γ, 0 < γ ∧ ∃ (i j : RescaledLagSequence h)
      (I : InteriorMerger h Ψ Z γ i) (J : InteriorMerger h Ψ Z γ j),
      I.label = J.label ∧ ∀ᶠ n in freeFilter u, 0 < i.val n ∧ i.val n < j.val n := by
  classical
  have hzero : (0 : ℂ) ∈ h.kernel :=
    mem_connectedComponentIn hp.1.2.2.2.1.2.1
  have h0 : (0 : ℂ) ∈ h.positiveComponent α :=
    mem_connectedComponentIn ⟨hzero, Metric.mem_ball.mpr (by simpa using hα)⟩
  obtain ⟨V, p, hlifts⟩ := positiveManyLocalLifts h α hp hα hα₀ ha hMa hM hΦ he 0 h0
  obtain ⟨a', b', l, hab, hl⟩ := positiveLiftMergers hp hlifts
  let i (k : Fin (criticalCount f + 1)) : RescaledLagSequence h :=
    ⟨fun n => l n k, hl.mono fun _ hn => (hn.2 k).2.1⟩
  have hi (k : Fin (criticalCount f + 1)) : ∀ᶠ n in freeFilter u, 0 < (i k).val n :=
    hl.mono fun _ hn => (hn.2 k).1
  obtain ⟨Z, hZ, hZreg, γ, hγ, hpast⟩ := hp.1.2.2.2.2.2.2.2.2
  have hmerger (k) : Nonempty (InteriorMerger h Ψ Z γ (i k)) := by
    obtain ⟨c, x, hx, hcenter⟩ := lagChartChoice (i k)
    let p₀ : UnitPhase := ⟨1, norm_one⟩
    obtain ⟨E, g, H, hE, hg, hH, hmaps, hnc, _, hfactor⟩ :=
      historyFactors h (i k) c p₀ hp (hi k) ⟨x, hx, hcenter⟩
    have hmerge : ∀ᶠ n in freeFilter u,
        0 < (i k).val n ∧
        h.physicalPrefix ((i k).val n) n (p (a' k) n 0) ≠
          h.physicalPrefix ((i k).val n) n (p (b' k) n 0) ∧
        RatdefsSpec.ratIterate f ((h.levels.history n).length - (i k).val n + 1)
          (h.sourceChart n (p (a' k) n 0)) =
        RatdefsSpec.ratIterate f ((h.levels.history n).length - (i k).val n + 1)
          (h.sourceChart n (p (b' k) n 0)) :=
      hl.mono fun _ hn => ⟨(hn.2 k).1, (hn.2 k).2.2.1, (hn.2 k).2.2.2⟩
    obtain ⟨⟨hcrit, hJulia⟩, hRange, ζ, ξ, hζ, _, hξ, hrot⟩ :=
      historyMergerRoot (a' k) (b' k) (i k) c p₀ x g hp ha hMa hM hΦ he
        hlifts (hab k) hx hcenter hmerge hg
    let label : HistoryCriticalPoint f := ⟨x, hcrit⟩
    have hm : 0 < ((b' k).val : ℤ) - ((a' k).val : ℤ) := by
      exact sub_pos.mpr (by exact_mod_cast (hab k : (a' k).val < (b' k).val))
    obtain ⟨hζmem, hpath, _, _, ⟨C, hC, hbounds⟩, hcomp⟩ :=
      historyMergerInterior (i k) c p₀ label E g H ζ ξ _ Z γ hp hα hα₀
        ha hMa hM hΦ he hx hcenter (hi k) hE hg hH hmaps hfactor hRange hζ
        hξ hm hrot hZ hZreg hγ hpast
    exact ⟨⟨label, hJulia, c, p₀, hx, hcenter, E, g, ζ, hE, hg, hmaps, hnc, hRange,
      hζ, hζmem, hpath, ⟨C, hC, hbounds.mono fun _ hn => hn.2.2⟩, hcomp⟩⟩
  let A (k) := Classical.choice (hmerger k)
  have hninj : ¬ Injective (fun k => (A k).label) := by
    intro hinj
    letI := historyCriticalLabelsFinite f
    letI := Fintype.ofFinite (HistoryCriticalPoint f)
    have hc := Fintype.card_le_of_injective _ hinj
    change Fintype.card (Fin (criticalCount f + 1)) ≤ Fintype.card (HistoryCriticalPoint f) at hc
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hc
    change criticalCount f + 1 ≤ criticalCount f at hc
    omega
  obtain ⟨a, b, hab, hn⟩ := not_injective_iff.mp hninj
  rcases lt_or_gt_of_ne hn with hab' | hba'
  · exact ⟨Z, γ, hγ, i a, i b, A a, A b, hab, hl.mono fun n hn => ⟨(hn.2 a).1, hn.1 hab'⟩⟩
  · exact ⟨Z, γ, hγ, i b, i a, A b, A a, hab.symm,
      hl.mono fun n hn => ⟨(hn.2 b).1, hn.1 hba'⟩⟩


open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private physicalHolomorphic physicalDerivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private coordinate_iterate_holomorphic apply_coordinate_inverse lag_geometry
  lag_coord_eventually moving_point_limit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFactoring
open private thicknessData from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private level_mem_family from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private iterated_deriv_converges compact_convergence_complex
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem criticalIterateDerivative (f : Rat d) (x : HistoryCriticalPoint f) {k : ℕ}
    (hk : 0 < k) : derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f k) x.val = 0 := by
  let c := chosenChart .sphere x.val
  let e := chosenChart .sphere (f.val x.val)
  have hnc := ratNonconstantOnSphere f
  have hc := Germs.chart_valid .sphere x.val
  have he := Germs.chart_valid .sphere (f.val x.val)
  have hd := (Germs.derivative_order c e (rat_holomorphic f) hnc (mem_univ x.val) hc he).2.mp
    (show x.val ∈ GermSpec.criticalPoints (M := .sphere) (N := .sphere) univ f.val from
      ⟨mem_univ _, by
        rw [Germs.sphere_degree]
        exact x.property.2⟩)
  have hzero : derivativeNorm (M := .sphere) (N := .sphere) f.val x.val = 0 := by
    rw [Germs.derivative_norm_in_charts c e (rat_holomorphic f) (mem_univ _) hc he, hd]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change derivativeNorm (M := .sphere) (N := .sphere) (f.val^[k + 1]) x.val = 0
  rw [Function.iterate_succ]
  change derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f k ∘ f.val) x.val = 0
  rw [Germs.derivative_norm_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (rat_holomorphic f) (iterate_holomorphic f k)
      (mapsTo_univ _ _) (mem_univ _), hzero, mul_zero]

private theorem criticalInLagCoordinates (f : Rat d) (x : HistoryCriticalPoint f)
    (k : ℕ) (hk : 0 < k) (ci cj : SphereCoordinate) (pi pj : UnitPhase)
    (xi xj : S) (ri rj : ℝ) (hri : 0 < ri) (hrj : 0 < rj)
    {U : Set S} (hU : IsOpen U)
    {w : ℂ} (hw : A cj pj xj rj w = x.val)
    (hdom : w ∈ A cj pj xj rj ⁻¹' U ∩
      (ratIterate f k ∘ A cj pj xj rj) ⁻¹' range (A ci pi xi ri)) :
    deriv (chartInverse univ (A ci pi xi ri) ∘ ratIterate f k ∘ A cj pj xj rj) w = 0 := by
  let P := A cj pj xj rj
  let Q := A ci pi xi ri
  let G := chartInverse univ Q ∘ ratIterate f k ∘ P
  let D := P ⁻¹' U ∩ (ratIterate f k ∘ P) ⁻¹' range Q
  have hG : HolomorphicOn D G := coordinate_iterate_holomorphic hU k cj ci pj pi xj xi hrj hri
  have hhol : Holomorphic (M := .plane) (N := .plane) D G := hG
  have hcomp := Germs.holomorphic_comp hhol (physicalHolomorphic ci pi xi hri) (mapsTo_univ _ _)
  have hcomp' := Germs.holomorphic_comp (physicalHolomorphic cj pj xj hrj)
    (iterate_holomorphic f k) (mapsTo_univ _ _)
  have heq : Q ∘ G =ᶠ[𝓝 w] ratIterate f k ∘ P := by
    filter_upwards [hG.1.mem_nhds hdom] with z hz
    exact apply_coordinate_inverse hz.2
  have heq' : derivativeNorm (M := .plane) (N := .sphere) (Q ∘ G) w =
      derivativeNorm (M := .plane) (N := .sphere) (ratIterate f k ∘ P) w := by
    have h1 := Germs.derivative_norm_distance_limit hcomp hdom
    have h2 := Germs.derivative_norm_distance_limit hcomp' (mem_univ w)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    have hEqW := heq.eq_of_nhds
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds] with z hz
    rw [hz, hEqW]
  have hright := Germs.derivative_norm_comp (physicalHolomorphic cj pj xj hrj)
    (iterate_holomorphic f k) (mapsTo_univ _ _) (mem_univ w)
  rw [show DiskSpec.A cj pj xj rj w = x.val from hw,
    criticalIterateDerivative f x hk, zero_mul] at hright
  change derivativeNorm (M := .plane) (N := .sphere) (ratIterate f k ∘ P) w = 0 at hright
  have hl := Germs.derivative_norm_comp hhol (physicalHolomorphic ci pi xi hri)
    (mapsTo_univ _ _) hdom
  change derivativeNorm (M := .plane) (N := .sphere) (Q ∘ G) w =
    derivativeNorm (M := .plane) (N := .sphere) Q (G w) * ‖deriv G w‖ at hl
  rw [hl, hright, physicalDerivative ci pi xi hri] at heq'
  have hpos : 0 < ri / (1 + ri ^ 2 * ‖G w‖ ^ 2) := by positivity
  exact norm_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left hpos.ne')

private theorem interveningCriticalLimit {Ψ : ℂ → ℂ} {Z γ i j}
    (I : InteriorMerger h Ψ Z γ i) (J : InteriorMerger h Ψ Z γ j)
    (hp : IsPositiveRescaledHistory h)
    (hij : ∀ᶠ n in freeFilter u, 0 < i.val n ∧ i.val n < j.val n)
    (hpath : ∀ᶠ ν : ℝ in atTop, Ψ (ν : ℂ) ∈ h.kernel) :
    ∃ K, HasIterateChartLimit f u (fun n => j.val n - i.val n)
        (lagChart j J.coord J.phase) (lagLevel j) (lagChart i I.coord I.phase)
        (pointedKernel J.E) K ∧ K J.ζ = I.ζ ∧ deriv K J.ζ = 0 := by
  letI : (freeFilter u).NeBot := u.val.neBot
  have hi := hij.mono fun _ hn => hn.1
  have hj := hij.mono fun _ hn => hn.1.trans hn.2
  have hci := lag_coord_eventually i ⟨_, I.coord_mem, I.center⟩
  have hcj := lag_coord_eventually j ⟨_, J.coord_mem, J.center⟩
  have hri := (lag_geometry i hi I.coord I.phase hci).1
  have hrj := (lag_geometry j hj J.coord J.phase hcj).1
  obtain ⟨K, hK, _, _, heq⟩ := historyInterveningFactor h i j I.coord J.coord I.phase J.phase
    I.E J.E I.g J.g hp hij ⟨_, I.coord_mem, I.center⟩ ⟨_, J.coord_mem, J.center⟩
    I.kernel J.kernel I.prefixLimit J.prefixLimit J.maps I.nonconstant
  refine ⟨K, hK, ?_, ?_⟩
  · have ht := (hK.1.2 J.ζ J.ζ_mem).continuousAt.tendsto.comp J.path_limit
    exact tendsto_nhds_unique ht (I.path_limit.congr' (hpath.mono fun _ hn => (heq hn).symm))
  let B := pointedKernel J.E
  let D (n : ℕ) := lagChart j J.coord J.phase n ⁻¹' lagLevel j n ∩
    (ratIterate f (j.val n - i.val n) ∘ lagChart j J.coord J.phase n) ⁻¹'
      range (lagChart i I.coord I.phase n)
  let G (n : ℕ) := chartInverse univ (lagChart i I.coord I.phase n) ∘
    ratIterate f (j.val n - i.val n) ∘ lagChart j J.coord J.phase n
  let W (n : ℕ) := chartInverse univ (lagChart j J.coord J.phase n) J.label.val
  have hopen (n : ℕ) : IsOpen (lagLevel j n) := by
    obtain ⟨_, _, hlevels⟩ := thicknessData h.levels.uniform_thickness
    exact (hlevels _ (level_mem_family h.levels n (j.val n))).1.1
  have hhol : ∀ᶠ n in freeFilter u, HolomorphicOn (D n) (G n) := by
    filter_upwards [hri, hrj] with n hn hn'
    exact coordinate_iterate_holomorphic (hopen n) _ _ _ _ _ _ _ hn' hn
  obtain ⟨R, hR, hRB⟩ := Metric.mem_nhds_iff.mp (hK.1.1.mem_nhds J.ζ_mem)
  let V := Metric.ball J.ζ (R / 2)
  have hcl : Metric.closedBall J.ζ (R / 2) ⊆ B :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRB
  have hVU : V ⊆ Metric.closedBall J.ζ (R / 2) := Metric.ball_subset_closedBall
  have hG : ∀ᶠ n in freeFilter u, DifferentiableOn ℂ (G n) V := by
    filter_upwards [hhol, hK.2.1 _ (isCompact_closedBall _ _) hcl] with n hn hn'
    exact fun z hz => (hn.2 z (hn' (hVU hz))).differentiableWithinAt
  have hconv := (compact_convergence_complex hK.1.1 hK.2).mono (hVU.trans hcl)
  have hder := iterated_deriv_converges Metric.isOpen_ball hG hconv 1
  simp only [iteratedDeriv_one] at hder
  have hWV : ∀ᶠ n in freeFilter u, W n ∈ V :=
    J.label_limit.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hR)))
  have hdiff : DifferentiableOn ℂ K B := fun z hz => (hK.1.2 z hz).differentiableWithinAt
  have hAan : AnalyticOnNhd ℂ K B := hdiff.analyticOnNhd hK.1.1
  have hder' : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist (fun _ => V)
      (fun n => deriv (G n)) V (deriv K) := by
    refine ⟨fun L hL hLV => Eventually.of_forall fun _ => hLV, fun L hL hLV ε hε => ?_⟩
    have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hder L hLV hL
    exact (Metric.tendstoUniformlyOn_iff.mp hh ε hε).mono fun _ hn z hz => by
      simpa only [dist_comm] using hn z hz
  have ht := (moving_point_limit hder' Metric.isOpen_ball
    (fun z hz => (hAan z (hcl (hVU hz))).deriv.continuousAt.continuousWithinAt)
    (Metric.mem_ball_self (half_pos hR)) J.label_limit).2
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [hri, hrj, hWV, J.label_range, hij,
    hK.2.1 _ (isCompact_closedBall _ _) hcl] with n hni hnj hnW hnR hnij hnD
  exact (criticalInLagCoordinates f J.label _ (Nat.sub_pos_of_lt hnij.2)
    I.coord J.coord I.phase J.phase _ _ _ _ hni hnj (hopen n)
    (apply_coordinate_inverse hnR) (hnD (hVU hnW))).symm


open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private physical_near_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private physical_dist_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private dist_zero_infty from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

private theorem mergerScaleBound {Ψ : ℂ → ℂ} {Z γ i j}
    (I : InteriorMerger h Ψ Z γ i) (J : InteriorMerger h Ψ Z γ j)
    (hγ : 0 < γ) (hlabel : I.label = J.label) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in freeFilter u, lagRadius i n ≤ B * lagRadius j n := by
  obtain ⟨A, hApos, hA⟩ := I.comparable.1.2.exists_pos
  obtain ⟨D, _, hi⟩ := I.bounds
  obtain ⟨C, hC, hbounds⟩ := J.bounds
  refine ⟨A * C / γ, by positivity, ?_⟩
  filter_upwards [hA.bound, hi, hbounds, I.comparable.2.1, I.comparable.1.1] with n hn hi hj hc hr
  rw [Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hc.le] at hn
  have hlate := hi.2.2
  have hlate' : coveringRadius (lagLevel i n) I.label.val ≤ (h.units n J.label).val := by
    rw [← hlabel]
    exact hlate
  have hj' := hj.1.trans hj.2.1
  calc
    lagRadius i n ≤ A * coveringRadius (lagLevel i n) I.label.val := hn
    _ ≤ A * (h.units n J.label).val := mul_le_mul_of_nonneg_left hlate' hApos.le
    _ ≤ A * (C * lagRadius j n / γ) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hγ).mpr (by simpa [mul_comm] using hj')) hApos.le
    _ = A * C / γ * lagRadius j n := by ring

private theorem trapAtRepeatedMerger {Ψ : ℂ → ℂ} {Z γ i j}
    (I : InteriorMerger h Ψ Z γ i) (J : InteriorMerger h Ψ Z γ j)
    (hγ : 0 < γ)
    (hlabel : I.label = J.label)
    (hij : ∀ᶠ n in freeFilter u, 0 < i.val n ∧ i.val n < j.val n)
    {K : ℂ → ℂ}
    (hK : HasIterateChartLimit f u (fun n => j.val n - i.val n)
      (lagChart j J.coord J.phase) (lagLevel j) (lagChart i I.coord I.phase)
      (pointedKernel J.E) K)
    (hKζ : K J.ζ = I.ζ) (hKd : deriv K J.ζ = 0) : False := by
  letI : (freeFilter u).NeBot := u.val.neBot
  let P := lagChart j J.coord J.phase
  let Q := lagChart i I.coord I.phase
  let W (n : ℕ) := chartInverse univ (P n) J.label.val
  let X (n : ℕ) := chartInverse univ (Q n) I.label.val
  let F (n : ℕ) := ratIterate f (j.val n - i.val n)
  let G (n : ℕ) := chartInverse univ (Q n) ∘ F n ∘ P n
  have hi := hij.mono fun _ hn => hn.1
  have hj := hij.mono fun _ hn => hn.1.trans hn.2
  have hci := lag_coord_eventually i ⟨_, I.coord_mem, I.center⟩
  have hcj := lag_coord_eventually j ⟨_, J.coord_mem, J.center⟩
  obtain ⟨hri, _, _⟩ := lag_geometry i hi I.coord I.phase hci
  obtain ⟨hrj, hrj0, _⟩ := lag_geometry j hj J.coord J.phase hcj
  obtain ⟨B, hB, hratio⟩ := mergerScaleBound I J hγ hlabel
  let ε := 1 / (16 * (Real.pi + 1) * (B + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ∀ᶠ w in 𝓝 J.ζ, ‖K w - I.ζ‖ ≤ ε * ‖w - J.ζ‖ := by
    have hd := (show DifferentiableAt ℂ K J.ζ from hK.1.2 J.ζ J.ζ_mem).hasDerivAt
    rw [hKd] at hd
    simpa [hKζ] using (Asymptotics.isLittleO_iff.mp hd.isLittleO hε)
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hK.1.1.mem_nhds J.ζ_mem) hsmall)
  let t := R / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have hcl : Metric.closedBall J.ζ (3 * t) ⊆
      pointedKernel J.E ∩ {w | ‖K w - I.ζ‖ ≤ ε * ‖w - J.ζ‖} :=
    (Metric.closedBall_subset_ball (by dsimp [t]; linarith)).trans hRsub
  let M := 4 * (‖J.ζ‖ + t + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨δ, hδ, hmetric⟩ := physicalChart_scaledDist
    (Metric.closedBall (0 : ℂ) M) (isCompact_closedBall _ _) t ht
  have hscale : ∀ᶠ n in freeFilter u, lagRadius j n * M ≤ 1 ∧
      lagRadius j n < δ ∧ t * lagRadius j n < Real.pi / 2 := by
    have ha := (hrj0.mul_const M).eventually_lt_const (show 0 * M < 1 by simp)
    have hb := hrj0.eventually_lt_const hδ
    have hc := (hrj0.const_mul t).eventually_lt_const (show t * 0 < Real.pi / 2 by
      simpa using half_pos Real.pi_pos)
    exact (ha.and (hb.and hc)).mono fun _ hn => ⟨hn.1.le, hn.2⟩
  have hW := Metric.tendsto_nhds.mp J.label_limit t ht
  have hX := Metric.tendsto_nhds.mp I.label_limit (ε * t) (mul_pos hε ht)
  have hdom := hK.2.1 _ (isCompact_closedBall J.ζ (3 * t)) (hcl.trans inter_subset_left)
  have hlim := hK.2.2 _ (isCompact_closedBall J.ζ (3 * t)) (hcl.trans inter_subset_left)
    (ε * t) (mul_pos hε ht)
  have hcontract : (Real.pi / 2) * B * (5 * ε) < 1 := by
    dsimp [ε]
    have hden : 0 < 16 * (Real.pi + 1) * (B + 1) := by positivity
    rw [show (Real.pi / 2) * B * (5 * (1 / (16 * (Real.pi + 1) * (B + 1)))) =
      ((Real.pi / 2) * B * 5) / (16 * (Real.pi + 1) * (B + 1)) by ring, div_lt_iff₀ hden]
    nlinarith [mul_pos Real.pi_pos hB]
  have hall := hri.and (hrj.and (hcj.and (hratio.and (hscale.and
    (hW.and (hX.and (I.label_range.and (J.label_range.and
    (hdom.and (hlim.and hij))))))))))
  obtain ⟨n, hn⟩ := hall.exists
  obtain ⟨hri, hrj, hcj, hratio, ⟨hMsmall, hδsmall, hrad⟩, hW, hX, hIR, hJR, hdom, hlim, hij⟩ := hn
  letI := sphericalSpace
  have hdist (x y : S) : dist x y = sphericalDist x y := sphericalSpace_dist _ _
  let r := t * lagRadius j n
  have hr : 0 < r := mul_pos ht hrj
  have hpw : P n (W n) = J.label.val := apply_coordinate_inverse hJR
  have hqx : Q n (X n) = J.label.val := by
    rw [← hlabel]
    exact apply_coordinate_inverse hIR
  have hproper : {y : S | sphericalDist J.label.val y ≤ r} ≠ univ := by
    intro he
    let y := rotationAt J.coord J.phase J.label.val sphereInfty
    have hy : sphericalDist J.label.val y ≤ r := by exact (he ▸ mem_univ y : y ∈ _)
    have hdist' : sphericalDist J.label.val y = Real.pi / 2 := by
      change DiskSpec.sphericalDist J.label.val
        (DiskSpec.rotationAt J.coord J.phase J.label.val DiskSpec.sphereInfty) = _
      nth_rw 1 [← rotationAt_center J.coord J.phase J.label.val J.coord_mem]
      rw [(rotationAt_isometry J.coord J.phase J.label.val).2, dist_zero_infty]
    exact (not_le_of_gt hrad) (hdist' ▸ hy)
  apply noTrap_sphericalBall f (h.levels.history n).admissible.1
    (Nat.sub_pos_of_lt hij.2) J.julia hr hproper
  intro y hy
  change sphericalDist J.label.val y ≤ r at hy
  have hWnorm : ‖W n‖ < ‖J.ζ‖ + t := by
    change dist (W n) J.ζ < t at hW
    rw [dist_eq_norm] at hW
    have hh := norm_add_le (W n - J.ζ) J.ζ
    rw [sub_add_cancel] at hh
    linarith
  have hynear : sphericalDist (lagCenter j n) y < lagRadius j n * M / 2 := by
    have htri := dist_triangle (lagCenter j n) J.label.val y
    simp only [hdist] at htri
    have hcenterDist : sphericalDist (lagCenter j n) J.label.val =
        Real.arctan (lagRadius j n * ‖W n‖) := by
      rw [← hpw]
      exact physicalChart_dist J.coord J.phase _ hcj _ hrj _
    rw [hcenterDist] at htri
    have har := Real.arctan_le_self (show 0 ≤ lagRadius j n * ‖W n‖ by positivity)
    have hm := mul_lt_mul_of_pos_left hWnorm hrj
    dsimp [M, r] at *
    nlinarith [mul_pos hrj ht, mul_nonneg hrj.le (norm_nonneg J.ζ)]
  obtain ⟨w, hw, hwM⟩ := physical_near_center hcj hrj hM hMsmall hynear
  change P n w = y at hw
  have hzM : W n ∈ Metric.closedBall (0 : ℂ) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [M]
    linarith [norm_nonneg J.ζ]
  have hwM' : w ∈ Metric.closedBall (0 : ℂ) M := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hwM.le
  have hs := hmetric J.coord J.phase (lagCenter j n) (lagRadius j n) hrj hδsmall
    (W n) hzM w hwM'
  change |sphericalDist (P n (W n)) (P n w) / lagRadius j n - dist (W n) w| < t at hs
  rw [hpw, hw, abs_lt] at hs
  have hyd : sphericalDist J.label.val y / lagRadius j n ≤ t := by
    rw [div_le_iff₀ hrj]
    exact hy
  have hwclose : w ∈ Metric.closedBall J.ζ (3 * t) := by
    rw [Metric.mem_closedBall]
    change dist (W n) J.ζ < t at hW
    have ht := dist_triangle w (W n) J.ζ
    rw [dist_comm w (W n)] at ht
    linarith [hs.1]
  have hFG : Q n (G n w) = F n y := by
    have hd : F n (P n w) ∈ range (Q n) := (hdom hwclose).2
    change Q n (chartInverse univ (Q n) (F n (P n w))) = F n y
    rw [← hw]
    exact apply_coordinate_inverse hd
  have hGclose := hlim w hwclose
  change dist (G n w) (K w) < ε * t at hGclose
  have hKsmall : ‖K w - I.ζ‖ ≤ ε * ‖w - J.ζ‖ := (hcl hwclose).2
  have hdistw : ‖w - J.ζ‖ ≤ 3 * t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hwclose
  have hnorm : ‖X n - G n w‖ < 5 * ε * t := by
    rw [← dist_eq_norm]
    change dist (X n) I.ζ < ε * t at hX
    have h₁ := dist_triangle (X n) I.ζ (G n w)
    have h₂ := dist_triangle I.ζ (K w) (G n w)
    rw [dist_comm I.ζ (K w), dist_eq_norm (K w), dist_comm (K w) (G n w)] at h₂
    linarith [mul_le_mul_of_nonneg_left hdistw hε.le]
  change sphericalDist J.label.val (F n y) < r
  rw [← hqx, ← hFG]
  calc
    _ ≤ (Real.pi / 2) * lagRadius i n * ‖X n - G n w‖ :=
      physical_dist_le I.coord I.phase _ hri.le _ _
    _ ≤ (Real.pi / 2) * (B * lagRadius j n) * (5 * ε * t) := by gcongr
    _ = ((Real.pi / 2) * B * (5 * ε)) * r := by dsimp [r]; ring
    _ < r := by simpa only [one_mul] using mul_lt_mul_of_pos_right hcontract hr

theorem positiveComponentSurjective_conditional :
    rescaledFiberPuncture_type → positiveComponentSurjective_type := by
  intro puncture d f u h α hp hα hα₀
  have hsub : h.positiveComponent α ⊆ h.kernel ∩ h.F ⁻¹' disk 0 α :=
    connectedComponentIn_subset _ _
  apply Subset.antisymm
  · rintro a ⟨z, hz, rfl⟩
    exact (hsub hz).2
  · intro a ha
    by_contra homit
    obtain ⟨M, Mi, Φ, Ψ, hM, hMa, hΦ, he⟩ := puncture α hp hα hα₀ a ha homit
    obtain ⟨Z, γ, hγ, i, j, I, J, hlabel, hij⟩ :=
      repeatedMerger α hp hα hα₀ ha hM hMa hΦ he
    have hpath : ∀ᶠ ν : ℝ in atTop, Ψ (ν : ℂ) ∈ h.kernel := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
      exact (hsub (hΦ.2.2.2.1 (by simpa [rightHalfPlane] using hν))).1
    obtain ⟨K, hK, hζ, hd⟩ := interveningCriticalLimit I J hp hij hpath
    exact trapAtRepeatedMerger I J hγ hlabel hij hK hζ hd

end YeChenII

theorem _root_.«YeChenII».«positiveComponentSurjective» : _root_.«YeChenII».«MergersSpec».«positiveComponentSurjective_type» :=
  @_root_.«YeChenII».«positiveComponentSurjective_conditional» (@_root_.«YeChenII».«rescaledFiberPuncture»)
