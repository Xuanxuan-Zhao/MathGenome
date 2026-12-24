import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOneBand
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Bands
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiBandRange
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Bands
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace YeChenII

open Set Filter Function DiskSpec CoverdefsSpec HistorySpec HiBandSpec RatdefsSpec
open scoped Topology
open D12Complex.Chordal

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalDisk_preconnected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private local instance oneBandMetricSpace : MetricSpace S := sphericalSpace

namespace OneBand

private theorem dist_eq_spherical (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem disk_eq_ball (x : S) (r : ℝ) : DiskSpec.sphericalDisk x r = Metric.ball x r := by
  ext z
  change DiskSpec.sphericalDist x z < r ↔ dist z x < r
  rw [← dist_eq_spherical, dist_comm]

/-- A spherical derivative bound controls distances along a shortest arc, provided
that arc stays inside the domain of the bound. -/
private theorem dist_le_mul_of_derivative {T : S → S} {x y p : S} {R K : ℝ}
    (hT : DiskSpec.SphereHolomorphicOn (Metric.ball p R) T)
    (hK : ∀ z ∈ Metric.ball p R, DiskSpec.sphereSphericalDeriv T z ≤ K)
    (hxy : dist x p + dist x y < R) :
    dist (T x) (T y) ≤ K * dist x y := by
  classical
  by_cases he : x = y
  · simp [he]
  obtain ⟨γ, h0, h1, hγ⟩ := sphericalGeodesic x y
  have hdxy : DiskSpec.sphericalDist x y = dist x y := (dist_eq_spherical x y).symm
  rw [hdxy] at h1
  simp only [hdxy, ← dist_eq_spherical] at hγ
  let b := dist x y
  have hb : 0 < b := dist_pos.mpr he
  have hγlip : LipschitzOnWith 1 γ (Icc 0 b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    simpa [Real.dist_eq] using (hγ s hs t ht).le
  have hγB : MapsTo γ (Icc 0 b) (Metric.ball p R) := by
    intro t ht
    rw [Metric.mem_ball]
    have h := hγ t ht 0 ⟨le_rfl, hb.le⟩
    rw [h0, sub_zero, abs_of_nonneg ht.1] at h
    linarith [dist_triangle (γ t) x p, ht.2]
  let u := fun t => dist (T (γ t)) (T x)
  have htc : ContinuousOn T (Metric.ball p R) := fun z hz => (hT.2 z hz).1.continuousWithinAt
  have hu : ContinuousOn u (Icc 0 b) :=
    continuous_dist.continuousOn.comp
      ((htc.comp hγlip.continuousOn hγB).prodMk continuousOn_const) (mapsTo_univ _ _)
  have hu0 : u 0 = 0 := by simp [u, h0]
  have hu1 : u b = dist (T x) (T y) := by simp [u, b, h1, dist_comm]
  rw [← hu1]
  refine image_le_of_liminf_slope_right_le_deriv_boundary hu (B := fun t => K * t)
    (B' := fun _ => K) (by simp [hu0]) (continuousOn_const.mul continuousOn_id)
    (fun t _ => by simpa using (hasDerivWithinAt_id t (Ici t)).const_mul K) ?_
    ⟨hb.le, le_rfl⟩
  intro t ht k hk
  have ht' : t ∈ Icc 0 b := ⟨ht.1, ht.2.le⟩
  have hd := Germs.derivative_norm_distance_limit (M := .sphere) (N := .sphere)
    hT (hγB ht')
  change Tendsto (fun z => DiskSpec.sphericalDist (T z) (T (γ t)) / DiskSpec.sphericalDist z (γ t))
    (𝓝[≠] γ t) (𝓝 (DiskSpec.sphereSphericalDeriv T (γ t))) at hd
  simp only [← dist_eq_spherical] at hd
  have hgt : Tendsto γ (𝓝[>] t) (𝓝[≠] γ t) := by
    rw [tendsto_nhdsWithin_iff]
    have hevent : ∀ᶠ s in 𝓝[>] t, s ∈ Icc 0 b ∧ t < s := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs hs'
      exact ⟨⟨ht.1.trans hs.le, hs'.le⟩, hs⟩
    refine ⟨(hγlip.continuousOn t ht').mono_left (le_inf nhdsWithin_le_nhds ?_), ?_⟩
    · exact le_principal_iff.mpr (hevent.mono fun _ hs => hs.1)
    · filter_upwards [hevent] with s hs
      change γ s ≠ γ t
      intro heq
      have hh := hγ s hs.1 t ht'
      rw [heq, dist_self, abs_of_pos (sub_pos.mpr hs.2)] at hh
      linarith [hs.2]
  have hh := (hd.comp hgt).eventually (gt_mem_nhds ((hK _ (hγB ht')).trans_lt hk))
  have hte : ∀ᶠ s in 𝓝[>] t, s ∈ Icc 0 b ∧ t < s := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)]
      with s hs hs'
    exact ⟨⟨ht.1.trans hs.le, hs'.le⟩, hs⟩
  apply Eventually.frequently
  filter_upwards [hh, hte] with s hs hst
  have hds := hγ s hst.1 t ht'
  rw [abs_of_pos (sub_pos.mpr hst.2)] at hds
  change dist (T (γ s)) (T (γ t)) / dist (γ s) (γ t) < k at hs
  rw [hds] at hs
  rw [slope_def_field]
  apply lt_of_le_of_lt _ hs
  exact div_le_div_of_nonneg_right (by
    dsimp [u]
    linarith [dist_triangle (T (γ s)) (T (γ t)) (T x)]) (sub_nonneg.mpr hst.2.le)

/-- Finite labels at any spherical scale, obtained from a fixed Euclidean net. -/
private theorem scaledBallLabels (B δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ (x : S) (s : ℝ), 0 < s →
      ∃ label : Metric.ball x (B * s) → Fin m,
        ∀ a b, label a = label b → dist (a : S) (b : S) < δ * s := by
  classical
  let ε := δ / Real.pi
  have hε : 0 < ε := div_pos hδ Real.pi_pos
  obtain ⟨V, -, hV, hcover⟩ :=
    (isCompact_closedBall (0 : Euclidean3) (2 * B)).finite_cover_balls hε
  let := hV.fintype
  refine ⟨Fintype.card V, fun x s hs => ?_⟩
  let P := fun a : Metric.ball x (B * s) =>
    s⁻¹ • (stereographic a.val - stereographic x)
  have hn (a b : S) :
      ‖stereographic a - stereographic b‖ = 2 * chordal a b := by
    rw [chordal_half_chord, dist_eq_norm]
    ring
  have hP (a : Metric.ball x (B * s)) : P a ∈ Metric.closedBall 0 (2 * B) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [P]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), hn, ← div_eq_inv_mul]
    apply (div_le_iff₀ hs).mpr
    have ha := Metric.mem_ball.mp a.property
    rw [dist_eq_spherical] at ha
    linarith [(sphericalChordalBounds a.val x).2.2]
  have hchoose (a : Metric.ball x (B * s)) : ∃ v : V, dist (P a) v.val < ε := by
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover (hP a))
    obtain ⟨hvV, hv⟩ := mem_iUnion.mp hv
    exact ⟨⟨v, hvV⟩, hv⟩
  choose center hcenter using hchoose
  let eqv := Fintype.equivFin V
  refine ⟨eqv ∘ center, fun a b hab => ?_⟩
  have heq : center a = center b := eqv.injective hab
  have hdist : dist (P a) (P b) < 2 * ε := by
    have h := hcenter b
    rw [← heq, dist_comm] at h
    linarith [dist_triangle (P a) (center a).val (P b), hcenter a]
  rw [dist_eq_norm] at hdist
  change ‖s⁻¹ • _ - s⁻¹ • _‖ < 2 * ε at hdist
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), hn, ← div_eq_inv_mul] at hdist
  have h := (div_lt_iff₀ hs).mp hdist
  have hlow := (sphericalChordalBounds a.val b.val).2.1
  rw [dist_eq_spherical]
  have hmul := mul_lt_mul_of_pos_right h Real.pi_pos
  dsimp [ε] at hmul
  have h' : 2 * (δ / Real.pi) * s * Real.pi = 2 * δ * s := by
    field_simp
  have h'' := mul_le_mul_of_nonneg_right hlow Real.pi_pos.le
  have h''' : 2 / Real.pi * DiskSpec.sphericalDist a.val b.val * Real.pi =
      2 * DiskSpec.sphericalDist a.val b.val := by field_simp
  rw [h'''] at h''
  rw [h'] at hmul
  nlinarith

/-- Uniform finite sampling of a common ball gives two uniformly close maps
among sufficiently many maps with a common scaled Lipschitz bound. -/
private theorem closePair (A B H δ : ℝ) (hA : 0 < A) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ {ι : Type} [Fintype ι] (x y : S) (s r : ℝ), 0 < s → 0 < r →
      m < Fintype.card ι → ∀ T : ι → S → S,
      (∀ i, MapsTo (T i) (Metric.ball x (A * s)) (Metric.ball y (B * r))) →
      (∀ i, ∀ p ∈ Metric.ball x (A * s), ∀ q ∈ Metric.ball x (A * s),
        dist (T i p) (T i q) ≤ (H * r / s) * dist p q) →
      ∃ i j, i ≠ j ∧ ∀ p ∈ Metric.ball x (A * s), dist (T i p) (T j p) < δ * r := by
  classical
  let α := δ / (4 * H)
  have hα : 0 < α := div_pos hδ (by positivity)
  obtain ⟨m, hm⟩ := scaledBallLabels A α hα
  obtain ⟨n, hn⟩ := scaledBallLabels B (δ / 2) (by positivity)
  refine ⟨n ^ m, fun {ι} _ x y s r hs hr hcard T hmap hlip => ?_⟩
  obtain ⟨li, hli⟩ := hm x s hs
  obtain ⟨lo, hlo⟩ := hn y r hr
  let x₀ : Metric.ball x (A * s) := ⟨x, Metric.mem_ball_self (mul_pos hA hs)⟩
  let rep (k : Fin m) : Metric.ball x (A * s) :=
    if h : ∃ z, li z = k then h.choose else x₀
  have hrep (z : Metric.ball x (A * s)) : li (rep (li z)) = li z := by
    have he : ∃ w, li w = li z := ⟨z, rfl⟩
    simpa only [rep, dite_eq_left he] using he.choose_spec
  let code (i : ι) (k : Fin m) := lo ⟨T i (rep k), hmap i (rep k).property⟩
  have hni : ¬ Injective code := by
    intro hi
    have := Fintype.card_le_of_injective code hi
    simpa using (not_le_of_gt hcard) (by simpa using this)
  rw [Function.not_injective_iff] at hni
  obtain ⟨i, j, hij, he⟩ := hni
  refine ⟨i, j, he, fun p hp => ?_⟩
  let z : Metric.ball x (A * s) := ⟨p, hp⟩
  let w := rep (li z)
  have hd := hli w z (hrep z)
  change dist w.val p < α * s at hd
  have ho := hlo ⟨T i w, hmap i w.property⟩ ⟨T j w, hmap j w.property⟩
    (congrFun hij (li z))
  change dist (T i w.val) (T j w.val) < δ / 2 * r at ho
  have hi' := hlip i w w.property p hp
  have hj' := hlip j w w.property p hp
  have hpos : 0 < H * r / s := div_pos (mul_pos hH hr) hs
  have hcalc : H * r / s * (α * s) = δ * r / 4 := by
    dsimp [α]
    field_simp
  have hp' := mul_lt_mul_of_pos_left hd hpos
  rw [hcalc] at hp'
  linarith [dist_triangle (T i p) (T i w) (T j p),
    dist_triangle (T i w) (T j w) (T j p), dist_comm (T i p) (T i w)]

/-- A holomorphic embedding uniformly close to the identity covers the
smaller ball. Use the compact closed ball to exclude escape at its boundary. -/
private theorem ball_subset_image_of_close {T : S → S} {x : S} {r : ℝ}
    (hr : 0 < r)
    (hT : DiskSpec.SphereUnivalentOn (Metric.ball x (3 * r)) T)
    (hclose : ∀ z ∈ Metric.closedBall x (2 * r), dist (T z) z < r) :
    Metric.ball x r ⊆ T '' Metric.ball x (2 * r) := by
  have hsub : Metric.closedBall x (2 * r) ⊆ Metric.ball x (3 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hsub' : Metric.ball x (2 * r) ⊆ Metric.ball x (3 * r) :=
    Metric.ball_subset_ball (by linarith)
  have ho : IsOpen (T '' Metric.ball x (2 * r)) :=
    Germs.open_image (M := .sphere) (N := .sphere) hT.1
      (componentwiseNonconstant_of_injOn (M := .sphere) (N := .sphere)
        Metric.isOpen_ball hT.2) Metric.isOpen_ball hsub'
  have hc : IsClosed (T '' Metric.closedBall x (2 * r)) :=
    ((isCompact_closedBall x (2 * r)).image_of_continuousOn (fun z hz => (hT.1.2 z (hsub hz)).1.continuousWithinAt)).isClosed
  have hpre : IsPreconnected (Metric.ball x r) := by
    rw [← disk_eq_ball]
    by_cases hπ : r ≤ Real.pi / 2
    · exact sphericalDisk_preconnected hr hπ
    · have he : DiskSpec.sphericalDisk x r = univ := eq_univ_of_forall fun p =>
        (sphericalDist_le_half_pi x p).trans_lt (lt_of_not_ge hπ)
      rw [he]
      exact isPreconnected_univ
  refine hpre.subset_of_closure_inter_subset ho ?_ ?_
  · have hx : x ∈ Metric.ball x (2 * r) := Metric.mem_ball_self (by positivity)
    exact ⟨T x, hclose x (Metric.ball_subset_closedBall hx), mem_image_of_mem _ hx⟩
  · rintro z ⟨hz, hzr⟩
    have hz' := closure_minimal (image_mono Metric.ball_subset_closedBall) hc hz
    obtain ⟨p, hp, rfl⟩ := hz'
    refine mem_image_of_mem _ (Metric.mem_ball.mpr ?_)
    have h := hclose p hp
    have hz'' := Metric.mem_ball.mp hzr
    linarith [dist_triangle p (T p) x, dist_comm p (T p)]

private theorem repetitionOfPair {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) {a l L q : Fin (N + 1)}
    (haL : a < L) (hLq : L < q) (hql : q ≤ l)
    {κ κ₀ e τ : ℝ} (hκ₀ : 0 < κ₀) (he : 0 < e) (hτ : 0 < τ)
    (I : Fin (N + 1) → S → S)
    (hI : ∀ i, HistorySpec.IsHistoryInverseBranch h i 0 (κ * HistorySpec.historyWidth h i) (I i))
    (hact : ∀ (i : Fin (N + 1)) (j : ℕ) (_hj : j ≤ i.val),
      EqOn (RatdefsSpec.ratIterate f j ∘ I i)
        (I ⟨i.val - j, (Nat.sub_le _ _).trans_lt i.isLt⟩)
        (DiskSpec.sphericalDisk (h.mark 0) (κ * HistorySpec.historyWidth h i)))
    (hB : ∀ i ≤ l, 4 * (κ₀ * e) ≤ κ * HistorySpec.historyWidth h i)
    (hnear : ∀ z ∈ Metric.closedBall (h.mark 0) (2 * (κ₀ * e)),
      dist (I ⟨q.val - L.val, (Nat.sub_le _ _).trans_lt q.isLt⟩ z) z <
        min (κ₀ * e) (τ * e / 2))
    (hcomp : EqOn (I q) (I L ∘ I ⟨q.val - L.val, (Nat.sub_le _ _).trans_lt q.isLt⟩)
      (Metric.ball (h.mark 0) (κ₀ * e))) :
    HasHistoryBandRepetition h a l e κ κ₀ τ := by
  let D : Fin (N + 1) := ⟨q.val - L.val, (Nat.sub_le _ _).trans_lt q.isLt⟩
  let x := h.mark 0
  let r := κ₀ * e
  have hr : 0 < r := mul_pos hκ₀ he
  have hDl : D ≤ l := (Nat.sub_le _ _).trans hql
  have hsub (i : Fin (N + 1)) (hil : i ≤ l) :
      Metric.ball x (3 * r) ⊆ DiskSpec.sphericalDisk x (κ * HistorySpec.historyWidth h i) := by
    rw [disk_eq_ball]
    exact Metric.ball_subset_ball (by linarith [hB i hil])
  have hsmall : Metric.ball x r ⊆ Metric.ball x (3 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hmedium : Metric.ball x (2 * r) ⊆ Metric.ball x (3 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hID : DiskSpec.SphereUnivalentOn (Metric.ball x (3 * r)) (I D) :=
    ⟨⟨Metric.isOpen_ball, fun z hz => (hI D).2.2.2.1.1.2 z (hsub D hDl hz)⟩,
      (hI D).2.2.2.1.2.mono (hsub D hDl)⟩
  have hcover := ball_subset_image_of_close hr hID
      (fun z hz => (hnear z hz).trans_le (min_le_left ..))
  have hmaps : MapsTo (I D) (Metric.ball x r) (Metric.ball x (3 * r)) := by
    intro z hz
    have hh := (hnear z (Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (show r ≤ 2 * r by linarith) hz))).trans_le (min_le_left ..)
    have hz' := Metric.mem_ball.mp hz
    exact Metric.mem_ball.mpr (by linarith [dist_triangle (I D z) z x])
  change 0 < κ₀ ∧ 0 < τ ∧ _
  refine ⟨hκ₀, hτ, L, D, I, haL, ?_, ?_, hI D, ?_, ?_, ?_⟩
  · exact Nat.sub_pos_of_lt hLq
  · change L.val + (q.val - L.val) ≤ l.val
    omega
  · rw [disk_eq_ball]
    exact hsmall.trans (hsub D hDl)
  · intro j k hj hk
    have hjl : j ≤ l := hj.trans (hLq.le.trans hql)
    have hkl : k ≤ l := by
      change k.val ≤ l.val
      have h1 : j.val ≤ L.val := hj
      have h2 : L.val ≤ q.val := hLq.le
      have h3 : q.val ≤ l.val := hql
      change k.val = j.val + (q.val - L.val) at hk
      omega
    refine ⟨hI j, hI k, ?_, ?_, ?_⟩
    · rw [disk_eq_ball]
      exact hsmall.trans (hsub k hkl)
    · rw [disk_eq_ball x r]
      exact fun z hz => hsub j hjl (hmaps hz)
    · rw [disk_eq_ball x r]
      intro z hz
      let n := L.val - j.val
      have hnL : n ≤ L.val := Nat.sub_le _ _
      have hnq : n ≤ q.val := hnL.trans hLq.le
      have eq₁ : (⟨L.val - n, (Nat.sub_le _ _).trans_lt L.isLt⟩ : Fin (N + 1)) = j :=
        Fin.ext (by dsimp [n]; omega)
      have eq₂ : (⟨q.val - n, (Nat.sub_le _ _).trans_lt q.isLt⟩ : Fin (N + 1)) = k := by
        apply Fin.ext
        change q.val - (L.val - j.val) = k.val
        change k.val = j.val + (q.val - L.val) at hk
        omega
      have h₁ := hact L n hnL (hsub L (hLq.le.trans hql) (hmaps hz))
      have h₂ := hact q n hnq (hsub q hql (hsmall hz))
      rw [eq₁] at h₁
      rw [eq₂] at h₂
      rw [← h₂, comp_apply, hcomp hz]
      exact h₁
  · rw [disk_eq_ball x r]
    intro z hz
    obtain ⟨w, hw, hzw⟩ := hcover hz
    have hright := (hI D).2.2.2.2.2.2 (hsub D hDl (hmedium hw))
    have hright' : RatdefsSpec.ratIterate f D.val z = w := by
      rw [← hzw]
      simpa using hright
    change DiskSpec.sphericalDist (I D z) z + DiskSpec.sphericalDist (RatdefsSpec.ratIterate f D.val z) z ≤ τ * e
    rw [← dist_eq_spherical, ← dist_eq_spherical, hright']
    have hc (v : S) (hv : v ∈ Metric.ball x (2 * r)) :
        dist (I D v) v ≤ τ * e / 2 :=
      (hnear v (Metric.ball_subset_closedBall hv)).le.trans (min_le_right ..)
    have hz' : z ∈ Metric.ball x (2 * r) := Metric.ball_subset_ball (by linarith) hz
    have hforward : dist w z ≤ τ * e / 2 := by
      rw [← hzw, dist_comm]
      exact hc w hw
    linarith [hc z hz', hforward]


end OneBand

open OneBand

theorem historyOneBandRepetition_conditional
    (multiplicity : BandsSpec.historyBandMultiplicity_type) :
    HiOneBandSpec.historyOneBandRepetition_type := by
  classical
  intro d f 𝒰 hd h𝒰 η ε hη hε
  obtain ⟨β, κ, a₀, c, C, M, Λ, hβ, hκ, ha₀, hc, hC, hM, hΛ, hlocal⟩ :=
    historyLocalEstimates f 𝒰 h𝒰 η ε hη hε
  obtain ⟨ξ₀, hξ₀, hmult⟩ := multiplicity f 𝒰 hd h𝒰 η ε hη hε
  obtain ⟨A, K, R, hA, hK, hR, hmult⟩ := hmult ξ₀ ⟨hξ₀, le_rfl⟩
  let g := β ^ 2 / A
  let H := M * K / g
  let Q := M * K
  let s := min (κ * g / 8) (κ / (32 * K * H))
  have hAp : 0 < A := by linarith
  have hg : 0 < g := div_pos (pow_pos hβ.1 2) hAp
  have hKp : 0 < K := by linarith
  have hMp : 0 < M := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hQ : 0 < Q := mul_pos hMp hKp
  have hκp : 0 < κ := hκ.1
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hswidth : 8 * s ≤ κ * g := by
    linarith [min_le_left (κ * g / 8) (κ / (32 * K * H))]
  have hssmall : H * s ≤ κ / (32 * K) := by
    have h := mul_le_mul_of_nonneg_left
      (min_le_right (κ * g / 8) (κ / (32 * K * H))) hH.le
    have heq : H * (κ / (32 * K * H)) = κ / (32 * K) := by
      field_simp
    simpa only [heq] using h
  refine ⟨A, κ, s / 4, hA, hκ, by positivity, fun F bands hlevels hseq τ hτ => ?_⟩
  let δ := min (κ / (32 * K)) (min (s / (8 * Q)) (τ / (4 * Q)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ₁ : δ ≤ κ / (32 * K) := min_le_left ..
  have hδ₂ : Q * δ ≤ s / 8 := by
    have h := (min_le_right (κ / (32 * K)) _).trans
      (min_le_left (s / (8 * Q)) (τ / (4 * Q)))
    have heq : Q * (s / (8 * Q)) = s / 8 := by field_simp
    simpa only [heq] using mul_le_mul_of_nonneg_left h hQ.le
  have hδ₃ : Q * δ ≤ τ / 4 := by
    have h := (min_le_right (κ / (32 * K)) _).trans
      (min_le_right (s / (8 * Q)) (τ / (4 * Q)))
    have heq : Q * (τ / (4 * Q)) = τ / 4 := by field_simp
    simpa only [heq] using mul_le_mul_of_nonneg_left h hQ.le
  obtain ⟨m, hm⟩ := closePair s (H * s + 2 * ξ₀ + 1) H δ hs hH hδ
  filter_upwards [hmult F bands hlevels hseq (m + 1)] with n hn
  let b := bands n
  let h := b.history
  let x := h.mark 0
  let w := HistorySpec.historyWidth h
  let ρ := HistorySpec.historyRadius h
  let e := historyBandScale b.initialScale b.gridIndex
  obtain ⟨y, r, J, hr, hrR, hJ, hmarks⟩ := hn
  obtain ⟨hclear, hband, _, _⟩ := hseq.2.2.1 n
  obtain ⟨hw, _, hratio, I₂, hlocal', hact, hscale, _⟩ :=
    hlocal h (hlevels n) b.cutoffs b.units hclear
  let I := fun i => I₂ i 0
  have hmono : Antitone w :=
    Fin.antitone_iff_succ_le.mpr fun i => (div_le_one (hw i.castSucc)).mp (hratio i).2
  obtain ⟨a', l', _, hends, _, hEa, _, hwl, _⟩ :=
    historyBandRange h hβ hw hratio hA hband.2.1 hband.2.2.1 hband.2.2.2.1
  obtain ⟨rfl, rfl⟩ := hends b.a b.l hband
  have he : 0 < e := by
    have hh := hw 0
    rw [historyWidth_zero] at hh
    exact div_pos ((half_pos hh).trans_le hband.2.1) (by positivity)
  have hwl' (i : Fin (b.N + 1)) (hi : i ≤ b.l) : g * e ≤ w i :=
    ((mul_le_mul_of_nonneg_left hEa hg.le).trans hwl).trans (hmono hi)
  have hB (i : Fin (b.N + 1)) (hi : i ≤ b.l) : 8 * (s * e) ≤ κ * w i := by
    have h₁ := mul_le_mul_of_nonneg_right hswidth he.le
    have h₂ := mul_le_mul_of_nonneg_left (hwl' i hi) hκ.1.le
    nlinarith only [h₁, h₂]
  have hdata (i : Fin (b.N + 1)) :
      0 < ρ i ∧ DiskSpec.SphereUnivalentOn (DiskSpec.sphericalDisk (h.mark i) (κ * ρ i))
        (RatdefsSpec.ratIterate f i.val) ∧
      HiLiftsSpec.HasDiskBounds (RatdefsSpec.ratIterate f i.val) (h.mark i) x (ρ i) (w i) κ c C M ∧
      HistorySpec.IsHistoryInverseBranch h i 0 (κ * w i) (I i) ∧
      HiLiftsSpec.HasDiskBounds (I i) x (h.mark i) (w i) (ρ i) κ c C M := by
    obtain ⟨hρ, _, _, huni, _, hfwd, hI, hinv⟩ := hlocal' i 0 (Fin.zero_le i)
    simpa only [w, ρ, x, I, HistorySpec.historyWidth, Fin.val_zero, Nat.sub_zero] using
      And.intro hρ (And.intro huni (And.intro hfwd (And.intro hI hinv)))
  have hI (i : Fin (b.N + 1)) : HistorySpec.IsHistoryInverseBranch h i 0 (κ * w i) (I i) :=
    (hdata i).2.2.2.1
  let W := Metric.ball x (s * e)
  have hsub {i : Fin (b.N + 1)} (hi : i ≤ b.l) :
      Metric.ball x (3 * (s * e)) ⊆ DiskSpec.sphericalDisk x (κ * w i) := by
    rw [disk_eq_ball]
    exact Metric.ball_subset_ball (by linarith [hB i hi, mul_pos hs he])
  have hinvLip (i : Fin (b.N + 1)) (hi : i ∈ J) (z : S) (hzW : z ∈ W) (p : S) (hpW : p ∈ W) :
      dist (I i z) (I i p) ≤ H * r / e * dist z p := by
    obtain ⟨_, hil, _, _, hρ⟩ := hmarks i hi
    have hcent : x ∈ DiskSpec.sphericalDisk x (κ * w i) := by
      rw [disk_eq_ball]
      exact Metric.mem_ball_self (mul_pos hκ.1 (hw i))
    apply dist_le_mul_of_derivative (p := x) (R := κ * w i)
    · simpa only [disk_eq_ball] using (hI i).2.2.2.1.1
    · intro v hv
      have hv' : v ∈ DiskSpec.sphericalDisk x (κ * w i) := by simpa only [disk_eq_ball] using hv
      obtain ⟨hp, hrat⟩ := (hdata i).2.2.2.2.1 v hv' x hcent
      have hrat' := (div_le_iff₀ hp).mp hrat
      have hder : DiskSpec.sphereSphericalDeriv (I i) x = ρ i / w i := hscale i
      rw [hder] at hrat'
      refine hrat'.trans ?_
      have hp₁ : 0 < g * e := mul_pos hg he
      have hle : ρ i / w i ≤ K * r / (g * e) :=
        div_le_div₀ (by positivity) hρ hp₁ (hwl' i hil)
      calc
        M * (ρ i / w i) ≤ M * (K * r / (g * e)) :=
          mul_le_mul_of_nonneg_left hle hMp.le
        _ = H * r / e := by dsimp [H]; ring
    · have hz := Metric.mem_ball.mp hzW
      have hp := Metric.mem_ball.mp hpW
      linarith [dist_triangle z x p, dist_comm x p, hB i hil, mul_pos hs he]
  have hxW : x ∈ W := Metric.mem_ball_self (mul_pos hs he)
  have hIx (i : Fin (b.N + 1)) : I i x = h.mark i := (hI i).2.2.2.2.2.1
  have hinvNear (i : Fin (b.N + 1)) (hi : i ∈ J) (z : S) (hzW : z ∈ W) :
      dist (I i z) (h.mark i) ≤ H * s * r := by
    have hh := hinvLip i hi z hzW x hxW
    rw [hIx] at hh
    have hp : 0 ≤ H * r / e := by positivity
    have heq : H * r / e * (s * e) = H * s * r := by field_simp
    refine hh.trans ?_
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hzW).le hp
  obtain ⟨i, j, hij, hclose⟩ := hm (ι := ↥J) x y e r he hr
    (by simpa using hJ) (fun i => I i.val) (by
      intro i z hz
      rw [Metric.mem_ball]
      have hh := (hmarks i.val i.property).2.2.1
      rw [← dist_eq_spherical] at hh
      nlinarith only [dist_triangle (I i.val z) (h.mark i.val) y,
        hinvNear i.val i.property z hz, hh, hr]) (fun i => hinvLip i.val i.property)
  obtain ⟨L, q, hLmem, hqmem, hLq, hpclose⟩ :
      ∃ L q, L ∈ J ∧ q ∈ J ∧ L < q ∧
        ∀ z ∈ W, dist (I L z) (I q z) < δ * r := by
    rcases lt_or_gt_of_ne (fun he => hij (Subtype.ext he)) with hlt | hlt
    · exact ⟨i, j, i.property, j.property, hlt, hclose⟩
    · exact ⟨j, i, j.property, i.property, hlt, fun z hz => by
        rw [dist_comm]; exact hclose z hz⟩
  have hLl := (hmarks L hLmem).2.1
  have hql := (hmarks q hqmem).2.1
  let D : Fin (b.N + 1) := ⟨q.val - L.val, (Nat.sub_le _ _).trans_lt q.isLt⟩
  let T := RatdefsSpec.ratIterate f L.val
  have hρL := (hmarks L hLmem).2.2.2.1
  have hρLp := (hdata L).1
  have hwLe : w L ≤ e := by
    by_contra! hh
    exact (not_le_of_gt (hmarks L hLmem).1) (hband.2.2.2.2.1.2 hh.le)
  have htest {i : Fin (b.N + 1)} (hi : i ≤ b.l) :
      W ⊆ DiskSpec.sphericalDisk x (κ * w i) :=
    (Metric.ball_subset_ball (show s * e ≤ 3 * (s * e) by linarith [mul_pos hs he])).trans
      (hsub hi)
  have hleft (z : S) (hzW : z ∈ W) : T (I L z) = z := by
    have hh := (hI L).2.2.2.2.2.2 (htest hLl hzW)
    simpa only [Fin.val_zero, Nat.sub_zero, comp_apply, id_eq] using hh
  have hright (z : S) (hzW : z ∈ W) : T (I q z) = I D z :=
    hact q L.val hLq.le (htest hql hzW)
  have hcenter (z : S) (hzW : z ∈ W) : dist (I L z) (h.mark L) ≤ κ * ρ L / 32 := by
    have hh := hinvNear L hLmem z hzW
    have h₁ := mul_le_mul_of_nonneg_right hssmall hr.le
    have h₂ := mul_le_mul_of_nonneg_left hρL hκ.1.le
    have heq : κ / (32 * K) * r = κ * (r / K) / 32 := by ring
    rw [heq] at h₁
    linarith
  have hpδ (z : S) (hzW : z ∈ W) : dist (I L z) (I q z) < κ * ρ L / 32 := by
    have hh := hpclose z hzW
    have h₁ := mul_le_mul_of_nonneg_right hδ₁ hr.le
    have h₂ := mul_le_mul_of_nonneg_left hρL hκ.1.le
    have heq : κ / (32 * K) * r = κ * (r / K) / 32 := by ring
    rw [heq] at h₁
    linarith
  have hnear (z : S) (hzW : z ∈ W) : dist (I D z) z < Q * δ * e := by
    have hT : DiskSpec.SphereHolomorphicOn (Metric.ball (h.mark L) (κ * ρ L)) T := by
      simpa only [disk_eq_ball] using (hdata L).2.1.1
    have hT' (p : S) (hpW : p ∈ Metric.ball (h.mark L) (κ * ρ L)) :
        DiskSpec.sphereSphericalDeriv T p ≤ Q * e / r := by
      have hctr : h.mark L ∈ DiskSpec.sphericalDisk (h.mark L) (κ * ρ L) := by
        rw [disk_eq_ball]
        exact Metric.mem_ball_self (mul_pos hκ.1 hρLp)
      have hp : p ∈ DiskSpec.sphericalDisk (h.mark L) (κ * ρ L) := by
        simpa only [disk_eq_ball] using hpW
      obtain ⟨hp₀, hp₁⟩ := (hdata L).2.2.1.1 p hp (h.mark L) hctr
      have hh := (div_le_iff₀ hp₀).mp hp₁
      have hdT : DiskSpec.sphereSphericalDeriv T (h.mark L) = w L / ρ L := by
        dsimp [w, ρ, T, HistorySpec.historyWidth]
        exact (mul_div_cancel_left₀ _ hρLp.ne').symm
      rw [hdT] at hh
      refine hh.trans ?_
      have hp₂ := div_le_div₀ he.le hwLe (div_pos hr hKp) hρL
      calc
        _ ≤ M * (e / (r / K)) := mul_le_mul_of_nonneg_left hp₂ hMp.le
        _ = Q * e / r := by dsimp [Q]; field_simp
    have hlip := dist_le_mul_of_derivative hT hT' (x := I L z) (y := I q z)
      (by linarith [hcenter z hzW, hpδ z hzW, mul_pos hκ.1 hρLp])
    rw [hleft z hzW, hright z hzW, dist_comm z] at hlip
    refine hlip.trans_lt ?_
    have hh := mul_lt_mul_of_pos_left (hpclose z hzW) (by positivity : 0 < Q * e / r)
    convert hh using 1
    field_simp
  apply repetitionOfPair h (hmarks L hLmem).1 hLq hql (by positivity) he hτ I hI hact
  · intro i hi
    have hh := hB i hi
    nlinarith only [hh, mul_pos hs he]
  · intro z hz
    have hz' : z ∈ W := Metric.mem_ball.mpr (by
      have hh := Metric.mem_closedBall.mp hz
      nlinarith only [hh, mul_pos hs he])
    refine (hnear z hz').trans_le (le_min ?_ ?_)
    · nlinarith only [mul_le_mul_of_nonneg_right hδ₂ he.le, mul_pos hs he]
    · nlinarith only [mul_le_mul_of_nonneg_right hδ₃ he.le, mul_pos hτ he]
  · intro z hz
    have hz' : z ∈ W := Metric.mem_ball.mpr (by
      have hh := Metric.mem_ball.mp hz
      nlinarith only [hh, mul_pos hs he])
    have hw' : I D z ∈ W := Metric.mem_ball.mpr (by
      have hh := Metric.mem_ball.mp hz
      linarith [dist_triangle (I D z) z x, hnear z hz',
        mul_le_mul_of_nonneg_right hδ₂ he.le, mul_pos hs he])
    apply (hdata L).2.1.2
    · rw [disk_eq_ball]
      apply Metric.mem_ball.mpr
      linarith [hcenter z hz', hpδ z hz', dist_triangle (I q z) (I L z) (h.mark L),
        dist_comm (I q z) (I L z), mul_pos hκ.1 hρLp]
    · rw [disk_eq_ball]
      apply Metric.mem_ball.mpr
      change dist (I L (I D z)) (h.mark L) < κ * ρ L
      linarith [hcenter (I D z) hw', mul_pos hκ.1 hρLp]
    · change T (I q z) = T (I L (I D z))
      rw [hright z hz', hleft (I D z) hw']

end YeChenII

theorem _root_.«YeChenII».«historyOneBandRepetition» : _root_.«YeChenII».«HiOneBandSpec».«historyOneBandRepetition_type» :=
  @_root_.«YeChenII».«historyOneBandRepetition_conditional» (@_root_.«YeChenII».«historyBandMultiplicity»)
