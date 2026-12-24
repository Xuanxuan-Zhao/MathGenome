import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M163
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTubeCutoff
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTubeCutoff
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Filter Function Metric Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open CPuzzleDef CHeightDef MImages MSingularSet Limits

private theorem unitDisk_open : IsOpen Base.unitDisk := isOpen_ball

private theorem unitDisk_zero : (0 : ℂ) ∈ Base.unitDisk := mem_ball_self zero_lt_one

private theorem unitDisk_simplyConnected : IsSimplyConnected Base.unitDisk := by
  change IsSimplyConnected (ball (0 : ℂ) 1)
  let := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, unitDisk_zero⟩
  exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) 1))

/-- A bounded family of inverse branches on a disk has a holomorphic ultralimit
on that disk, even if the branches were defined only on a large set of indices. -/
private theorem bounded_disk_ultralimit (U : FreeUltrafilter)
    {w : ℂ} {R : ℝ} {g : ℕ → ℂ → ℂ}
    (hg : ∀ᶠ n in freeFilter U,
      D12Complex.HolomorphicOn (ball w R) (g n) ∧
      MapsTo (g n) (ball w R) Base.unitDisk) :
    ∃ h : ℂ → ℂ, D12Complex.HolomorphicOn (ball w R) h ∧
      MapsTo h (ball w R) (closedBall 0 1) ∧
      TendstoLocallyUniformlyOn g h (freeFilter U) (ball w R) := by
  let : (freeFilter U).NeBot := U.1.neBot
  have hpt (x : ℂ) (hx : x ∈ ball w R) :
      ∃ y ∈ closedBall (0 : ℂ) 1, Tendsto (fun n => g n x) (freeFilter U) (𝓝 y) := by
    refine (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds'
      (U.1.map fun n => g n x) ?_
    change ∀ᶠ n in freeFilter U, g n x ∈ closedBall (0 : ℂ) 1
    exact hg.mono fun n hn => ball_subset_closedBall (hn.2 hx)
  classical
  let h : ℂ → ℂ := fun x => if hx : x ∈ ball w R then (hpt x hx).choose else 0
  have hlim {x : ℂ} (hx : x ∈ ball w R) :
      Tendsto (fun n => g n x) (freeFilter U) (𝓝 (h x)) := by
    simpa only [h, dite_eq_left hx] using (hpt x hx).choose_spec.2
  have hconv : TendstoLocallyUniformlyOn g h (freeFilter U) (ball w R) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have hxR : dist x w < R := hx
    let d := (R - dist x w) / 3
    have hd : 0 < d := by dsimp [d]; linarith
    have hdd : d + d + dist x w < R := by dsimp [d]; linarith
    have hs {y : ℂ} (hy : y ∈ ball x d) : ball y d ⊆ ball w R := by
      intro v hv
      have h₁ : dist v y < d := hv
      have h₂ : dist y x < d := hy
      have h₃ := dist_triangle v y w
      have h₄ := dist_triangle y x w
      change dist v w < R
      linarith
    have hsub : ball x d ⊆ ball w R := hs (mem_ball_self hd)
    have hLip : ∀ᶠ n in freeFilter U, ∀ y ∈ ball x d,
        dist (g n y) (g n x) ≤ (2 / d) * dist y x := by
      filter_upwards [hg] with n hn y hy
      simp only [dist_eq_norm]
      refine Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hn.1.2 z (hsub hz)) ?_ (convex_ball x d) (mem_ball_self hd) hy
      intro z hz
      exact Complex.norm_deriv_le_div_of_mapsTo_ball
        (fun t ht => (hn.1.2 t (hs hz ht)).differentiableWithinAt)
        (fun t ht => by
          have ht' : dist (g n t) 0 < 1 := hn.2 (hs hz ht)
          have hz' : dist (g n z) 0 < 1 := hn.2 (hsub hz)
          rw [mem_closedBall]
          have h := dist_triangle (g n t) 0 (g n z)
          rw [dist_comm 0] at h
          linarith) hd
    have hLipLim (y : ℂ) (hy : y ∈ ball x d) :
        dist (h y) (h x) ≤ (2 / d) * dist y x :=
      le_of_tendsto ((hlim (hsub hy)).dist (hlim hx)) (hLip.mono fun n hn => hn y hy)
    let s := min d (ε * d / 8)
    have hspos : 0 < s := lt_min hd (by positivity)
    refine ⟨ball x s, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hspos), ?_⟩
    filter_upwards [hLip, (Metric.tendsto_nhds.mp (hlim hx)) (ε / 2) (by positivity)]
      with n hn hnear y hy
    have hyd : y ∈ ball x d := ball_subset_ball (min_le_left _ _) hy
    have hys : dist y x < ε * d / 8 := lt_of_lt_of_le hy (min_le_right _ _)
    have hsmall : (2 / d) * dist y x < ε / 4 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
      nlinarith
    have hh := dist_triangle (h y) (h x) (g n y)
    have hh' := dist_triangle (h x) (g n x) (g n y)
    rw [dist_comm (h x) (g n x), dist_comm (g n x) (g n y)] at hh'
    linarith [hLipLim y hyd, hn y hyd]
  refine ⟨h, ⟨isOpen_ball, fun x hx => ?_⟩, ?_, hconv⟩
  · exact (hconv.differentiableOn (hg.mono fun n hn x hx =>
        (hn.1.2 x hx).differentiableWithinAt) isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hx)
  · intro x hx
    simpa only [h, dite_eq_left hx] using (hpt x hx).choose_spec.1

private theorem moving_evaluation {l : Filter ℕ} {V : Set ℂ} (hV : IsOpen V)
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hf : TendstoLocallyUniformlyOn f F l V)
    (hF : ContinuousOn F V) {x : ℕ → ℂ} {z : ℂ} (hz : z ∈ V)
    (hx : Tendsto x l (𝓝 z)) : Tendsto (fun n => f n (x n)) l (𝓝 (F z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D, hD, hbound⟩ :=
    Metric.tendstoLocallyUniformlyOn_iff.mp hf (ε / 2) (by positivity) z hz
  have hDz : D ∈ 𝓝 z := by rwa [hV.nhdsWithin_eq hz] at hD
  have hc := (hF.continuousAt (hV.mem_nhds hz)).tendsto.comp hx
  filter_upwards [hx.eventually hDz, hbound,
    Metric.tendsto_nhds.mp hc (ε / 2) (by positivity)] with n hn hb hc'
  change dist (F (x n)) (F z) < ε / 2 at hc'
  have hh := dist_triangle (f n (x n)) (F (x n)) (F z)
  have he := hb (x n) hn
  rw [dist_comm] at he
  linarith


private theorem central_ball {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hr : Exp.Recurs c) :
    ∃ e : ℝ, 0 < e ∧ ball (0 : ℂ) e ⊆ (puzzleBoundaryAt c Γ m)ᶜ := by
  have hclosed : IsClosed (puzzleBoundaryAt c Γ m) :=
    hΓ.2.2.1.preimage ((continuous_const.mul Complex.continuous_exp).iterate m)
  apply Metric.isOpen_iff.mp hclosed.isOpen_compl 0
  intro hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΓ.2.2.1.isOpen_compl 0 hΓ.2.2.2.2.1
  let b₀ := min (b c m) (ENNReal.ofReal ε)
  have hb₀ : 0 < b₀ := lt_min (b_pos hΓ.1 m) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hr).2 b₀ hb₀).exists
  obtain ⟨j, hj, hjlt⟩ := (Finset.inf_lt_iff.mp hn)
  have hjm : m ≤ j := by
    by_contra! h
    exact (not_lt_of_ge ((min_le_left _ _).trans
      (Finset.inf_le (f := fun t => ENNReal.ofReal ‖a c t‖)
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h.le⟩)))) hjlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
  have hmem : a c (m + k) ∈ Γ := by
    rw [a, Nat.add_comm, iterate_add_apply]
    exact hΓ.2.2.2.1.iterate k hm
  apply hball _ hmem
  rw [mem_ball, dist_zero_right]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hjlt.trans_le (min_le_right _ _))

private theorem finite_source_section {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m k : ℕ}
    {χ φ : ℂ → ℂ} (hχ : IsLagRiemannPair c Γ x q m k χ φ)
    (hc : c ≠ 0) {ρ : ℂ} (hρ : ρ ≠ 0) {w z : ℂ} {R : ℝ}
    (hz : z ∈ Base.unitDisk)
    (hmark : (Exp.f c)^[k] (χ z) / ρ ∈ ball w R)
    (havoid : ∀ j < k, Exp.a c j / ρ ∉ ball w R)
    (hbase : ∀ y ∈ ball w R, ρ * y ∈ (puzzleBoundaryAt c Γ m)ᶜ) :
    ∃ g : ℂ → ℂ, D12Complex.HolomorphicOn (ball w R) g ∧
      MapsTo g (ball w R) Base.unitDisk ∧
      g ((Exp.f c)^[k] (χ z) / ρ) = z ∧
      ∀ y ∈ ball w R, (Exp.f c)^[k] (χ (g y)) / ρ = y := by
  let e := Homeomorph.mulLeft₀ ρ hρ
  let D := e '' ball w R
  have hDopen : IsOpen D := e.isOpenMap _ isOpen_ball
  have hR : 0 < R := (dist_nonneg (x := (Exp.f c)^[k] (χ z) / ρ) (y := w)).trans_lt hmark
  have hDsc : IsSimplyConnected D := by
    apply e.isEmbedding.isSimplyConnected_image.mpr
    let := (convex_ball w R).contractibleSpace ⟨w, mem_ball_self hR⟩
    exact (inferInstance : SimplyConnectedSpace (ball w R))
  have hDpath : IsPathConnected D := hDsc.isPathConnected
  have hmk : (Exp.f c)^[k] (χ z) ∈ D := by
    refine ⟨_, hmark, ?_⟩
    change ρ * ((Exp.f c)^[k] (χ z) / ρ) = _
    rw [mul_comm, div_mul_cancel₀ _ hρ]
  have hav (j : ℕ) (hj : j < k) : a c j ∉ D := by
    rintro ⟨y, hy, he⟩
    change ρ * y = a c j at he
    apply havoid j hj
    change a c j / ρ ∈ ball w R
    rw [← he, mul_comm, mul_div_cancel_right₀ _ hρ]
    exact hy
  obtain ⟨J, ⟨_, hJmark, hJ, hJinv⟩, _, _⟩ :=
    MarkedLog.exists_markedInverseBranch hc
      ⟨⟨_, hmk⟩, hDopen, hDpath.isConnected.isPreconnected⟩
      hDsc hav hmk (show (f c)^[k] (χ z) = _ from rfl)
  obtain ⟨hχh, hφh, hχmap, hφmap, hleft, hright⟩ := hχ.1
  have hJpiece : MapsTo J D (lagPiece c Γ x q m k) := by
    have hpre : IsPreconnected (J '' D) :=
      hDpath.isConnected.isPreconnected.image J
        (fun y hy => (hJ.1.2 y hy).continuousAt.continuousWithinAt)
    have hmarkpiece := hχmap hz
    have hsubset : J '' D ⊆ (puzzleBoundaryAt c Γ (m + k))ᶜ := by
      rintro _ ⟨y, ⟨v, hv, rfl⟩, rfl⟩
      have hEq : (Exp.f c)^[k] (J (e v)) = e v := hJinv (mem_image_of_mem e hv)
      change (Exp.f c)^[m + k] (J (e v)) ∉ Γ
      rw [iterate_add_apply, hEq]
      exact hbase v hv
    have hmarkImage : χ z ∈ J '' D := ⟨_, hmk, hJmark⟩
    have hconn := hpre.subset_connectedComponentIn hmarkImage hsubset
    change χ z ∈ connectedComponentIn _ _ at hmarkpiece
    rw [← connectedComponentIn_eq hmarkpiece] at hconn
    exact fun y hy => hconn (mem_image_of_mem J hy)
  refine ⟨fun y => φ (J (ρ * y)), ⟨isOpen_ball, ?_⟩, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : ρ * y ∈ D := mem_image_of_mem e hy
    exact (hφh.2 _ (hJpiece hy')).comp y
      ((hJ.1.2 _ hy').comp y (differentiableAt_id.const_mul ρ))
  · exact fun y hy => hφmap (hJpiece (mem_image_of_mem e hy))
  · change φ (J (ρ * ((Exp.f c)^[k] (χ z) / ρ))) = z
    rw [mul_comm, div_mul_cancel₀ _ hρ, hJmark]
    exact hleft hz
  · intro y hy
    have hy' : ρ * y ∈ D := mem_image_of_mem e hy
    rw [hright (hJpiece hy')]
    have hEq : (Exp.f c)^[k] (J (ρ * y)) = ρ * y := hJinv hy'
    rw [hEq, mul_comm, mul_div_cancel_right₀ _ hρ]


private theorem limit_source_section (U : FreeUltrafilter)
    {F : ℂ → ℂ} (hF : D12Complex.HolomorphicOn Base.unitDisk F)
    {P : ℕ → ℂ → ℂ} (hP : TendstoLocallyUniformlyOn P F (freeFilter U) Base.unitDisk)
    {w z : ℂ} {R : ℝ} (hz : z ∈ Base.unitDisk) (hw : F z ∈ ball w R)
    (hfin : ∀ᶠ n in freeFilter U, ∃ g : ℂ → ℂ,
      D12Complex.HolomorphicOn (ball w R) g ∧ MapsTo g (ball w R) Base.unitDisk ∧
      g (P n z) = z ∧ RightInvOn g (P n) (ball w R)) :
    ∃ g : ℂ → ℂ, D12Complex.HolomorphicOn (ball w R) g ∧
      MapsTo g (ball w R) Base.unitDisk ∧ g (F z) = z ∧ RightInvOn g F (ball w R) := by
  classical
  let : (freeFilter U).NeBot := U.1.neBot
  let g : ℕ → ℂ → ℂ := fun n => if h : ∃ g : ℂ → ℂ,
      D12Complex.HolomorphicOn (ball w R) g ∧ MapsTo g (ball w R) Base.unitDisk ∧
      g (P n z) = z ∧ RightInvOn g (P n) (ball w R)
    then h.choose else 0
  have hg : ∀ᶠ n in freeFilter U,
      D12Complex.HolomorphicOn (ball w R) (g n) ∧ MapsTo (g n) (ball w R) Base.unitDisk ∧
      g n (P n z) = z ∧ RightInvOn (g n) (P n) (ball w R) :=
    hfin.mono fun n hn => by simpa only [g, dite_eq_left hn] using hn.choose_spec
  obtain ⟨G, hG, hGmap, hGconv⟩ := bounded_disk_ultralimit U (hg.mono fun n hn =>
    ⟨hn.1, hn.2.1⟩)
  have hGc : ContinuousOn G (ball w R) :=
    fun y hy => (hG.2 y hy).continuousAt.continuousWithinAt
  have hmark : G (F z) = z :=
    tendsto_nhds_unique
      ((moving_evaluation isOpen_ball hGconv hGc hw (hP.tendsto_at hz)).congr'
        (hg.mono fun n hn => hn.2.2.1)) tendsto_const_nhds
  have hmap : MapsTo G (ball w R) Base.unitDisk := by
    intro y hy
    have hle : ‖G y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hGmap hy
    change dist (G y) 0 < 1
    rw [dist_zero_right]
    apply lt_of_le_of_ne hle
    intro he
    have hmax : IsMaxOn (norm ∘ G) (ball w R) y := by
      intro t ht
      change ‖G t‖ ≤ ‖G y‖
      rw [he]
      simpa [mem_closedBall, dist_zero_right] using hGmap ht
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball w R).isPreconnected isOpen_ball
      (fun t ht => (hG.2 t ht).differentiableWithinAt) hy hmax hw
    have hn : ‖z‖ < 1 := by simpa [Base.unitDisk, Base.disk, mem_ball, dist_zero_right] using hz
    change G (F z) = G y at hconst
    rw [hmark] at hconst
    rw [hconst, he] at hn
    exact (lt_irrefl _ hn)
  refine ⟨G, hG, hmap, hmark, ?_⟩
  intro y hy
  have hFc : ContinuousOn F Base.unitDisk :=
    fun u hu => (hF.2 u hu).continuousAt.continuousWithinAt
  exact tendsto_nhds_unique
    ((moving_evaluation unitDisk_open hP hFc (hmap hy) (hGconv.tendsto_at hy)).congr'
      (hg.mono fun n hn => hn.2.2.2 hy)) tendsto_const_nhds

/-- Apply the cutoff to the constant path at the center value, with a
neighborhood that also contains the whole closed target disk. This lets the
marked logarithmic lift on the target disk start at the finite image of any
prescribed source coordinate. -/
private theorem cutoff_source_maps (hcut : MTubeCutoff.source_tube_cutoff_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {m : ℕ} {H : SourceDiskData} {F : ℂ → ℂ}
    (hH : IsSourceDiskHistory c μ Γ U r m H) (hcap : SourceCapHypotheses c Γ U r m H F)
    {w : ℂ} {R : ℝ} (hD : closedBall w R ⊆ (closedSingularSet c U r)ᶜ) :
    ∃ P : ℕ → ℂ → ℂ,
      TendstoLocallyUniformlyOn P F (freeFilter U) Base.unitDisk ∧
      (∀ᶠ n in freeFilter U, D12Complex.HolomorphicOn Base.unitDisk (P n)) ∧
      ∀ z ∈ Base.unitDisk, F z ∈ ball w R → ∀ᶠ n in freeFilter U,
        ∃ g : ℂ → ℂ, D12Complex.HolomorphicOn (ball w R) g ∧
          MapsTo g (ball w R) Base.unitDisk ∧ g (P n z) = z ∧ RightInvOn g (P n) (ball w R) := by
  classical
  have hF0 : F 0 ∈ (closedSingularSet c U r)ᶜ :=
    fun h => Set.disjoint_left.mp hcap.2.2 (mem_image_of_mem F unitDisk_zero) h
  let K := insert (F 0) (closedBall w R)
  have hK : IsCompact K := (isCompact_closedBall w R).insert _
  have hKo : K ⊆ (closedSingularSet c U r)ᶜ := insert_subset hF0 hD
  have hO : IsOpen (closedSingularSet c U r)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨d, hd, hdsub⟩ := hK.exists_cthickening_subset_open hO hKo
  let T := thickening d K
  have hKT : K ⊆ T := self_subset_thickening hd K
  have hTcl : closure T ⊆ (closedSingularSet c U r)ᶜ :=
    (closure_thickening_subset_cthickening d K).trans hdsub
  have hTc : IsCompact (closure T) := hK.cthickening.of_isClosed_subset isClosed_closure
    (closure_thickening_subset_cthickening d K)
  have hpath : range (Path.refl (F 0)) ⊆ T := by
    rintro y ⟨t, rfl⟩
    exact hKT (mem_insert _ _)
  obtain ⟨phase, _, _, hH', _, htube⟩ := hcut c μ Γ U r m H F hH hcap
  obtain ⟨δ, _, hav, _, _, hconv⟩ :=
    htube (F 0) (Path.refl (F 0)) T isOpen_thickening hTc hpath (Set.disjoint_left.mpr fun _ hx hy => hTcl hx hy)
  let H' : SourceDiskData := { H with
    chart := fun n i z => H.chart n i (phase n i * z)
    invChart := fun n i y => (phase n i)⁻¹ * H.invChart n i y }
  let N n := MRescale.cutoffTime c r ((δ n).1 : ℝ) n
  let k n := min (H.q n) (N n)
  let P n z := (Exp.f c)^[k n] (H'.chart n (k n) z) / (r n : ℂ)
  change TendstoLocallyUniformlyOn P F (freeFilter U) Base.unitDisk at hconv
  have hchart : ∀ᶠ n in freeFilter U, IsLagRiemannPair c Γ (H.x n) (H.q n) m (k n)
      (H'.chart n (k n)) (H'.invChart n (k n)) :=
    hH'.2.2.2.1.mono fun n hn => hn.2.2 _ (min_le_left _ _)
  have hc : c ≠ 0 := hH.2.1.1
  refine ⟨P, hconv, hchart.mono (fun n hn => ⟨unitDisk_open, fun z hz => ?_⟩), ?_⟩
  · exact (((hasDerivAt_iterate c (k n) _).differentiableAt.comp z
      (hn.1.1.2 z hz)).div_const _)
  intro z hz hw
  obtain ⟨ε, hε, hεsub⟩ := central_ball hH.2.1 hH.1.2
  have hscale : Scales.IsScale U r := hH.2.2.1
  let M := ‖w‖ + |R| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hrsmall := hscale.2.eventually_lt_const (div_pos hε hM)
  have hw' := (hconv.tendsto_at hz).eventually (isOpen_ball.mem_nhds hw)
  filter_upwards [hchart, hav, hrsmall, hw'] with n hn ha hrn hwn
  apply finite_source_section hn hc (Complex.ofReal_ne_zero.mpr (hscale.1 n).ne') hz hwn
  · intro j hj hmem
    have hnz : (0 : ℂ) ∉ closure T :=
      fun H => hTcl H (subset_closure (mem_insert _ _))
    by_cases hj0 : j = 0
    · subst j
      apply hnz
      apply subset_closure
      apply hKT
      apply mem_insert_of_mem
      apply ball_subset_closedBall
      simpa [Exp.a] using hmem
    · exact (ha.2 j (Nat.one_le_iff_ne_zero.mpr hj0)
        (hj.le.trans (min_le_right _ _)))
        (subset_closure (hKT (mem_insert_of_mem _ (ball_subset_closedBall hmem))))
  · intro y hy
    apply hεsub
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hscale.1 n)]
    have hyn : ‖y‖ ≤ M := by
      have hh := norm_sub_norm_le y w
      rw [← dist_eq_norm] at hh
      have hy' : dist y w < R := hy
      dsimp [M]
      linarith [le_abs_self R]
    exact (mul_le_mul_of_nonneg_left hyn (hscale.1 n).le).trans_lt ((lt_div_iff₀ hM).mp hrn)


open private evenlyCovered_of_sections from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover

/-- Sections through every point over the same target disk give the evenly
covered neighborhood, including sections marked off the disk center. -/
private theorem cover_from_disk_sections {V : Set ℂ} {F : ℂ → ℂ}
    (hV : IsOpen V) (hVc : IsConnected V)
    (hF : D12Complex.HolomorphicOn Base.unitDisk F) (hm : MapsTo F Base.unitDisk V)
    (hsec : ∀ (w : ℂ) (R : ℝ), closedBall w R ⊆ V →
      ∀ z ∈ Base.unitDisk, F z ∈ ball w R →
        ∃ g : ℂ → ℂ, D12Complex.HolomorphicOn (ball w R) g ∧
          MapsTo g (ball w R) Base.unitDisk ∧ g (F z) = z ∧ RightInvOn g F (ball w R)) :
    Specs.YeChenExp.Geometry.PlaneHolomorphicCover Base.unitDisk V F := by
  have hbasis {w : ℂ} (hw : w ∈ V) : ∃ R : ℝ, 0 < R ∧ closedBall w R ⊆ V := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV w hw
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  have hcritical (z : ℂ) (hz : z ∈ Base.unitDisk) : deriv F z ≠ 0 := by
    obtain ⟨R, hR, hsub⟩ := hbasis (hm hz)
    have hz' : F z ∈ ball (F z) R := mem_ball_self hR
    obtain ⟨g, hg, _, hgz, hright⟩ := hsec (F z) R hsub z hz hz'
    have hdf : HasDerivAt F (deriv F z) (g (F z)) := by
      rw [hgz]
      exact (hF.2 z hz).hasDerivAt
    have hd := hdf.comp (F z) (hg.2 (F z) hz').hasDerivAt
    have hlocal : (id : ℂ → ℂ) =ᶠ[𝓝 (F z)] F ∘ g :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz') (fun _ hy => (hright hy).symm)
    have he := hd.congr_of_eventuallyEq hlocal
    intro heq
    have := he.deriv
    simp [heq] at this
  have hloc : IsLocalHomeomorphOn F Base.unitDisk := by
    intro z hz
    obtain ⟨W, D, g, hzW, _, _, hpair, _, _⟩ :=
      D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse _ F z hF hz (hcritical z hz)
    obtain ⟨hW, hD, hFD, hgW, hleft, hright⟩ := hpair
    let e : OpenPartialHomeomorph ℂ ℂ :=
      { toFun := F
        invFun := g
        source := W
        target := D
        map_source' := hFD
        map_target' := hgW
        left_inv' := hleft
        right_inv' := hright
        open_source := hW.1
        open_target := hD.1
        continuousOn_toFun := fun y hy => (hW.2 y hy).continuousAt.continuousWithinAt
        continuousOn_invFun := fun y hy => (hD.2 y hy).continuousAt.continuousWithinAt }
    exact ⟨e, hzW, rfl⟩
  let p := hm.restrict F Base.unitDisk V
  have hloc' : IsLocalHomeomorph p := by
    have hcomp : IsLocalHomeomorph (F ∘ (Subtype.val : Base.unitDisk → ℂ)) := by
      rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
      exact hloc.comp unitDisk_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.property)
    have hpc : Continuous p := (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn F Base.unitDisk from fun z hz =>
        (hF.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _
    exact IsLocalHomeomorph.of_comp hcomp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph hpc
  have hdisks (w : V) : ∃ (D : Set V), w ∈ D ∧ IsOpen D ∧
      ∀ (y : D) (z : Base.unitDisk), p z = y →
        ∃! s : C(D, Base.unitDisk), s y = z ∧ p ∘ s = Subtype.val := by
    obtain ⟨R, hR, hsub⟩ := hbasis w.property
    let D : Set V := Subtype.val ⁻¹' ball (w : ℂ) R
    have hDb : ball (w : ℂ) R ⊆ V := ball_subset_closedBall.trans hsub
    refine ⟨D, mem_ball_self hR, isOpen_ball.preimage continuous_subtype_val, ?_⟩
    have hDpre : IsPreconnected D := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.mpr hDb]
      exact (convex_ball (w : ℂ) R).isPreconnected
    let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hDpre
    intro y z hz
    have hy : F z ∈ ball (w : ℂ) R := by
      rw [show F z = (y.val : ℂ) from congrArg Subtype.val hz]
      exact y.property
    obtain ⟨g, hg, hgm, hgz, hgr⟩ := hsec w R hsub z z.property hy
    have hval : Continuous (fun a : D => (a.val : ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    let s : C(D, Base.unitDisk) :=
      ⟨fun a => ⟨g a.val, hgm a.property⟩,
        ((show ContinuousOn g (ball (w : ℂ) R) from fun t ht =>
          (hg.2 t ht).continuousAt.continuousWithinAt).comp_continuous hval
            (fun a => a.property)).subtype_mk _⟩
    have hsy : s y = z := Subtype.ext (by change g (y.val : ℂ) = z; rwa [← congrArg Subtype.val hz])
    have hps : p ∘ s = Subtype.val := funext fun a => Subtype.ext (hgr a.property)
    refine ⟨s, ⟨hsy, hps⟩, ?_⟩
    rintro t ⟨hty, hpt⟩
    apply ContinuousMap.coe_injective
    exact (T2Space.isSeparatedMap p).eq_of_comp_eq hloc'.isLocallyInjective
      t.continuous s.continuous (hpt.trans hps.symm) y (hty.trans hsy.symm)
  have hsurj : Surjective p := by
    let : ConnectedSpace V := isConnected_iff_connectedSpace.mp hVc
    have hclosed : IsClosed (range p) := by
      apply isOpen_compl_iff.mp
      rw [isOpen_iff_mem_nhds]
      intro w hw
      obtain ⟨D, hwD, hD, hDs⟩ := hdisks w
      apply mem_of_superset (hD.mem_nhds hwD)
      rintro _ hy ⟨z, rfl⟩
      obtain ⟨s, ⟨_, hs⟩, _⟩ := hDs ⟨p z, hy⟩ z rfl
      exact hw ⟨s ⟨w, hwD⟩, congr_fun hs ⟨w, hwD⟩⟩
    have hopen : IsOpen (range p) := by
      simpa only [image_univ] using hloc'.isOpenMap univ isOpen_univ
    have heq := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, mem_range_self (⟨0, unitDisk_zero⟩ : Base.unitDisk)⟩
    exact fun w => show w ∈ range p from heq.symm ▸ mem_univ w
  have hcov : IsCoveringMap p := by
    intro w
    obtain ⟨D, hwD, hD, hDs⟩ := hdisks w
    exact evenlyCovered_of_sections hloc' hD hwD hDs
  exact Cover.plane_cover_of_noncritical hV ⟨hF, hcritical⟩ hm hsurj hcov

theorem source_terminal_universal_cover_conditional
    (hcut : MTubeCutoff.source_tube_cutoff_type) :
    M163.source_terminal_universal_cover_type := by
  intro c μ Γ U r m H F hH hcap
  let O := (closedSingularSet c U r)ᶜ
  have hO : IsOpen O := isClosed_closure.isOpen_compl
  have hmap : MapsTo F Base.unitDisk O :=
    fun _ hz H => Set.disjoint_left.mp hcap.2.2 (mem_image_of_mem F hz) H
  have hF0 := hmap unitDisk_zero
  have hF : D12Complex.HolomorphicOn Base.unitDisk F := by
    obtain ⟨P, hP, hPh, _⟩ := cutoff_source_maps hcut hH hcap
      (show closedBall (F 0) 0 ⊆ O by simpa using hF0)
    let : (freeFilter U).NeBot := U.1.neBot
    have hdiff := hP.differentiableOn (hPh.mono fun n hn z hz =>
      (hn.2 z hz).differentiableWithinAt) unitDisk_open
    exact ⟨unitDisk_open, fun z hz => hdiff.differentiableAt (unitDisk_open.mem_nhds hz)⟩
  let V := connectedComponentIn O (F 0)
  have hV : IsOpen V := hO.connectedComponentIn
  have hVc : IsConnected V :=
    ⟨⟨F 0, mem_connectedComponentIn hF0⟩, isPreconnected_connectedComponentIn⟩
  have hcmap : MapsTo F Base.unitDisk V := by
    have him : IsPreconnected (F '' Base.unitDisk) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image F
        (fun z hz => (hF.2 z hz).continuousAt.continuousWithinAt)
    have himO : F '' Base.unitDisk ⊆ O := hmap.image_subset
    have himV : F '' Base.unitDisk ⊆ V :=
      him.subset_connectedComponentIn (mem_image_of_mem F unitDisk_zero) himO
    exact fun z hz => himV (mem_image_of_mem F hz)
  refine ⟨cover_from_disk_sections hV hVc hF hcmap ?_, unitDisk_simplyConnected⟩
  intro w R hsub z hz hw
  obtain ⟨P, hP, _, hfin⟩ := cutoff_source_maps hcut hH hcap
    (hsub.trans (connectedComponentIn_subset O (F 0)))
  exact limit_source_section U hF hP hz hw (hfin z hz hw)

end YeChenExp

theorem YeChenExp.source_terminal_universal_cover :
    Specs.YeChenExp.M163.source_terminal_universal_cover_type :=
  YeChenExp.source_terminal_universal_cover_conditional YeChenExp.source_tube_cutoff
