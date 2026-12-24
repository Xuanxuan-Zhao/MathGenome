import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLifts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNoTrap

noncomputable section

namespace YeChenII

open Set Function Filter RbLocalSpec
open scoped Topology

open private iterate_holomorphic history_step_value thick_compl_nonempty
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private identity_of_germ holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private sphereSphericalDeriv_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History
open private sphericalDist_triangle sphericalDist_nonneg
  sphericalDist_le_half_pi sphericalDisk_open exists_rotation_center physicalChart_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private lemma spherical_center_mem (x : S) {r : ℝ} (hr : 0 < r) :
    x ∈ DiskSpec.sphericalDisk x r := by
  let : MetricSpace S := sphericalSpace
  change DiskSpec.sphericalDist x x < r
  have he : DiskSpec.sphericalDist x x = 0 :=
    (sphericalSpace_dist x x).symm.trans (dist_self x)
  rwa [he]

private lemma sphericalDisk_mono {x : S} {r t : ℝ} (hrt : r ≤ t) :
    DiskSpec.sphericalDisk x r ⊆ DiskSpec.sphericalDisk x t :=
  fun _ hy => (show DiskSpec.sphericalDist x _ < r from hy).trans_le hrt

private lemma sphericalDisk_preconnected {x : S} {r : ℝ} (hr : 0 < r)
    (hπ : r ≤ Real.pi / 2) : IsPreconnected (DiskSpec.sphericalDisk x r) := by
  have hdisk (t : Ioo (0 : ℝ) r) : IsPreconnected (DiskSpec.sphericalDisk x t.val) := by
    obtain ⟨c, u, hx, _⟩ := exists_rotation_center x
    rw [← physicalChart_disk c u x hx 1 one_pos t.val t.property.1.le
      (t.property.2.trans_le hπ)]
    exact (Metric.isPreconnected_ball (x := (0 : ℂ))).image _ (fun z _ =>
      (physicalChart_holomorphic c u x 1 one_pos z).1.continuousWithinAt)
  have he : DiskSpec.sphericalDisk x r = ⋃ t : Ioo (0 : ℝ) r, DiskSpec.sphericalDisk x t.val := by
    ext y
    constructor
    · intro hy
      change DiskSpec.sphericalDist x y < r at hy
      let t := (DiskSpec.sphericalDist x y + r) / 2
      have ht : t ∈ Ioo (0 : ℝ) r := ⟨by dsimp [t]; linarith [sphericalDist_nonneg x y],
        by dsimp [t]; linarith⟩
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, show DiskSpec.sphericalDist x y < t by dsimp [t]; linarith⟩
    · intro hy
      obtain ⟨t, hy⟩ := mem_iUnion.mp hy
      exact sphericalDisk_mono t.property.2.le hy
  rw [he]
  exact isPreconnected_iUnion
    ⟨x, mem_iInter.mpr fun t => spherical_center_mem x t.property.1⟩ hdisk

private lemma history_segment_mark {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (i : Fin (N + 1)) (j : ℕ) (hj : j ≤ i.val) :
    RatdefsSpec.ratIterate f j (h.mark i) = h.mark ⟨i.val - j, (Nat.sub_le _ _).trans_lt i.isLt⟩ := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    let p : Fin N := ⟨i.val - 1, by omega⟩
    have hp : p.succ = i := Fin.ext (by dsimp [p]; omega)
    change f.val^[j + 1] (h.mark i) = _
    rw [← hp, iterate_succ_apply, history_step_value h p]
    have he := ih p.castSucc (show j ≤ p.castSucc.val by dsimp [p]; omega)
    change f.val^[j] (h.mark p.castSucc) = _ at he
    rw [he]
    congr 1
    apply Fin.ext
    dsimp [p]
    omega

private lemma inverse_scale_at_mark {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    {h : BackwardHistory f U N} {i : Fin (N + 1)} {r : ℝ} {I : S → S}
    (hI : HistorySpec.IsHistoryInverseBranch h i 0 r I) (hw : 0 < HistorySpec.historyWidth h i) :
    DiskSpec.sphereSphericalDeriv I (h.mark 0) = HistorySpec.historyInverseScale h i := by
  obtain ⟨_, hr, _, hI, _, hmark, he⟩ := hI
  let D := DiskSpec.sphericalDisk (h.mark 0) r
  have hx : h.mark 0 ∈ D := spherical_center_mem _ hr
  have hT := iterate_holomorphic f i.val
  have hTI := Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere)
    hI.1 hT (mapsTo_univ I D)
  have hId : GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ (id : S → S) :=
    iterate_holomorphic f 0
  have hEq : DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val ∘ I) (h.mark 0) = 1 := by
    rw [← sphereSphericalDeriv_id (h.mark 0)]
    apply tendsto_nhds_unique _
      (Germs.derivative_norm_distance_limit (M := .sphere) (N := .sphere) hId (mem_univ (h.mark 0)))
    apply (Germs.derivative_norm_distance_limit (M := .sphere) (N := .sphere) hTI hx).congr'
    have he' : EqOn (RatdefsSpec.ratIterate f i.val ∘ I) id D := by simpa using he
    filter_upwards [nhdsWithin_le_nhds ((sphericalDisk_open _ _).mem_nhds hx)] with y hy
    rw [he' hy, he' hx]
  have hc := Germs.derivative_norm_comp (M := .sphere) (N := .sphere) (P := .sphere)
    hI.1 hT (mapsTo_univ I D) hx
  change DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val ∘ I) (h.mark 0) =
    DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val) (I (h.mark 0)) *
      DiskSpec.sphereSphericalDeriv I (h.mark 0) at hc
  rw [hEq, hmark] at hc
  apply (eq_div_iff hw.ne').mpr
  change DiskSpec.sphereSphericalDeriv I (h.mark 0) *
    (HistorySpec.historyRadius h i * DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val) (h.mark i)) = _
  calc
    _ = HistorySpec.historyRadius h i * (DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val) (h.mark i) *
        DiskSpec.sphereSphericalDeriv I (h.mark 0)) := by ring
    _ = HistorySpec.historyRadius h i := by rw [← hc, mul_one]

-- The two continuations agree at the center. On a neighborhood of the
-- center, apply univalence of the shorter iterate, then the identity theorem.
private lemma compatible_history_inverses {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    {h : BackwardHistory f U N} {i : Fin (N + 1)} {j : ℕ} (hj : j ≤ i.val)
    {r t u : ℝ} (hu : 0 < u) (hrt : r ≤ t)
    {I J : S → S}
    (hI : HistorySpec.IsHistoryInverseBranch h i 0 r I)
    (hJ : HistorySpec.IsHistoryInverseBranch h ⟨i.val - j, (Nat.sub_le _ _).trans_lt i.isLt⟩ 0 t J)
    (hinj : InjOn (RatdefsSpec.ratIterate f (i.val - j))
      (DiskSpec.sphericalDisk (h.mark ⟨i.val - j, (Nat.sub_le _ _).trans_lt i.isLt⟩) u))
    (hproper : (U 0)ᶜ.Nonempty) :
    EqOn (RatdefsSpec.ratIterate f j ∘ I) J (DiskSpec.sphericalDisk (h.mark 0) r) := by
  let x := h.mark 0
  let k : Fin (N + 1) := ⟨i.val - j, (Nat.sub_le _ _).trans_lt i.isLt⟩
  let D := DiskSpec.sphericalDisk x r
  let W := DiskSpec.sphericalDisk (h.mark k) u
  obtain ⟨_, hr, hDU, hIhol, _, hIx, hIinv⟩ := hI
  obtain ⟨_, _, _, hJhol, _, hJx, hJinv⟩ := hJ
  have hDr : IsOpen D := sphericalDisk_open _ _
  have hDπ : r ≤ Real.pi / 2 := by
    obtain ⟨y, hy⟩ := hproper
    exact (le_of_not_gt (fun hlt => hy (hDU hlt))).trans (sphericalDist_le_half_pi x y)
  have hx : x ∈ D := spherical_center_mem _ hr
  have hF := Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .sphere)
    hIhol.1 (iterate_holomorphic f j) (mapsTo_univ I D)
  have hG := holomorphic_restrict (M := .sphere) (N := .sphere) hJhol.1 hDr (sphericalDisk_mono hrt)
  apply identity_of_germ hF hG (sphericalDisk_preconnected hr hDπ) Subset.rfl hx
  have hcF := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp hF).2 x hx
  have hcG := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp hG).2 x hx
  have hxF : (RatdefsSpec.ratIterate f j ∘ I) x ∈ W := by
    change RatdefsSpec.ratIterate f j (I (h.mark 0)) ∈ W
    rw [hIx, history_segment_mark h i j hj]
    exact spherical_center_mem _ hu
  have hxG : J x ∈ W := by
    change J (h.mark 0) ∈ W
    rw [hJx]
    exact spherical_center_mem _ hu
  have hW := sphericalDisk_open (h.mark k) u
  filter_upwards [hDr.mem_nhds hx, hcF.1 (hW.mem_nhds hxF), hcG.1 (hW.mem_nhds hxG)]
    with y hy hyF hyG
  apply hinj hyF hyG
  calc
    _ = RatdefsSpec.ratIterate f i.val (I y) := by
      change f.val^[i.val - j] (f.val^[j] (I y)) = f.val^[i.val] (I y)
      rw [← iterate_add_apply, Nat.sub_add_cancel hj]
    _ = y := by simpa using hIinv hy
    _ = RatdefsSpec.ratIterate f (i.val - j) (J y) := by
      symm
      simpa using hJinv (sphericalDisk_mono hrt hy)

private lemma no_trap_radius_bound {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    {h : BackwardHistory f U N} {i : Fin (N + 1)} {I : S → S} {κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hρ : 0 < HistorySpec.historyRadius h i)
    (hI : HistorySpec.IsHistoryInverseBranch h i 0 (κ * HistorySpec.historyWidth h i) I)
    (himage : DiskSpec.sphericalDisk (h.mark i) (c * κ * HistorySpec.historyRadius h i) ⊆
      I '' DiskSpec.sphericalDisk (h.mark 0) (κ * HistorySpec.historyWidth h i))
    (hproper : (U i.val)ᶜ.Nonempty) :
    HistorySpec.historyRadius h i ≤ (1 + (κ + 1) / (c * κ)) *
      (HistorySpec.historyDistance h i + HistorySpec.historyWidth h i) := by
  let ρ := HistorySpec.historyRadius h i
  let w := HistorySpec.historyWidth h i
  let δ := HistorySpec.historyDistance h i
  have hw : 0 < w := pos_of_mul_pos_right hI.2.1 hκ.le
  have hδ : 0 ≤ δ := sphericalDist_nonneg _ _
  by_cases hi : i = 0
  · subst i
    rw [historyWidth_zero]
    have hδ₀ : 0 ≤ HistorySpec.historyDistance h 0 := sphericalDist_nonneg _ _
    have hL : 1 ≤ 1 + (κ + 1) / (c * κ) := by
      linarith [div_pos (show 0 < κ + 1 by positivity) (mul_pos hc hκ)]
    exact (le_add_of_nonneg_left hδ₀).trans
      (le_mul_of_one_le_left (add_nonneg hδ₀ hρ.le) hL)
  have hi' : 0 < i.val := by
    by_contra! hn
    exact hi (Fin.ext (by simpa using hn))
  change ρ ≤ (1 + (κ + 1) / (c * κ)) * (δ + w)
  by_contra! hfail
  have hsum : 0 ≤ δ + w := add_nonneg hδ hw.le
  have hratio : (κ + 1) / (c * κ) * (δ + w) < ρ := by linarith
  have hsmall : (κ + 1) * (δ + w) < c * κ * ρ := by
    rw [div_mul_eq_mul_div₀, div_lt_iff₀ (mul_pos hc hκ)] at hratio
    simpa only [mul_comm ρ (c * κ)] using hratio
  -- The inverse image covers a proper closed ball with radius greater than the width of its domain.
  let r := (κ + 1) * w
  have hr : 0 < r := mul_pos (by positivity) hw
  have hwidth : κ * w < r := by dsimp [r]; linarith
  let B := {y : S | DiskSpec.sphericalDist (h.mark 0) y ≤ r}
  have hB : B ⊆ DiskSpec.sphericalDisk (h.mark i) (c * κ * ρ) := by
    intro y hy
    change DiskSpec.sphericalDist (h.mark 0) y ≤ r at hy
    change DiskSpec.sphericalDist (h.mark i) y < c * κ * ρ
    have ht := sphericalDist_triangle (h.mark i) (h.mark 0) y
    change DiskSpec.sphericalDist (h.mark i) y ≤ δ + DiskSpec.sphericalDist (h.mark 0) y at ht
    have hle : δ + r ≤ (κ + 1) * (δ + w) := by dsimp [r]; nlinarith [mul_nonneg hκ.le hδ]
    exact (ht.trans ((add_le_add le_rfl hy).trans hle)).trans_lt hsmall
  obtain ⟨_, _, _, _, hmaps, _, he⟩ := hI
  have hBU : B ⊆ U i.val := hB.trans (himage.trans hmaps.image_subset)
  have hBproper : B ≠ univ := by
    obtain ⟨y, hy⟩ := hproper
    intro heq
    exact hy (hBU (heq.symm ▸ mem_univ y))
  apply noTrap_sphericalBall f h.degree_ge_two hi' h.terminal_mem_julia hr hBproper
  intro y hy
  obtain ⟨z, hz, rfl⟩ := himage (hB hy)
  have hz' : RatdefsSpec.ratIterate f i.val (I z) = z := by simpa using he hz
  rw [hz']
  exact sphericalDisk_mono hwidth.le hz

@[inherit_doc RbLocalSpec.historyLocalEstimates_type]
theorem historyLocalEstimates : historyLocalEstimates_type := by
  classical
  intro d f F hF η ε hη hε
  obtain ⟨a, ha, hclear⟩ := historyCriticalClearance f F hF η ε hη hε
  obtain ⟨β, hβ, hratio⟩ := historyWidthRatios f F hF η ε hη hε
  obtain ⟨κ, c, C, M, hκ, hc, hC, hM, hdisks⟩ := historySegmentDisks f F hF η ε hη hε
  refine ⟨β, κ, a, c, C, M, 1 + (κ + 1) / (c * κ), hβ, hκ, ha, hc, hC, hM,
    add_pos one_pos (div_pos (add_pos hκ.1 one_pos) (mul_pos hc hκ.1)), ?_⟩
  intro N U h hU m s hh
  obtain ⟨hwidth, hrat⟩ := hratio h hU m s hh
  have hw : Antitone (HistorySpec.historyWidth h) :=
    Fin.antitone_iff_succ_le.mpr fun i =>
      (div_le_one (hwidth i.castSucc)).mp (hrat i).2
  have hforward := hdisks h hU m s hh
  simp only at hforward
  have hbranches i j hji := (hforward i j hji).2.2.2.2.2.2
  choose J hJ using hbranches
  let I : Fin (N + 1) → Fin (N + 1) → S → S :=
    fun i j => if hji : j ≤ i then J i j hji else id
  have hI (i j : Fin (N + 1)) (hji : j ≤ i) :
      let b := HistorySpec.historyRadius h i *
        DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (i.val - j.val)) (h.mark i)
      HistorySpec.IsHistoryInverseBranch h i j (κ * b) (I i j) ∧
        HiLiftsSpec.HasDiskBounds (I i j) (h.mark j) (h.mark i)
          b (HistorySpec.historyRadius h i) κ c C M := by
    simpa only [I, dite_eq_left hji] using hJ i j hji
  have hbase (i : Fin (N + 1)) :
      HistorySpec.IsHistoryInverseBranch h i 0 (κ * HistorySpec.historyWidth h i) (I i 0) ∧
      HiLiftsSpec.HasDiskBounds (I i 0) (h.mark 0) (h.mark i)
        (HistorySpec.historyWidth h i) (HistorySpec.historyRadius h i) κ c C M := by
    simpa only [Fin.val_zero, Nat.sub_zero, HistorySpec.historyWidth] using hI i 0 (Fin.zero_le i)
  refine ⟨hwidth, hclear h hU m s hh, hrat, I, ?_, ?_, ?_, ?_⟩
  · intro i j hji
    obtain ⟨hpos, hb, hD, hu, hm, hbds, _⟩ := hforward i j hji
    exact ⟨hpos, hb, hD, hu, hm, hbds, hI i j hji⟩
  · intro i j hj
    let k : Fin (N + 1) := ⟨i.val - j, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hki : k ≤ i := Nat.sub_le _ _
    obtain ⟨hpos, _, _, huniv, _⟩ := hforward k 0 (Fin.zero_le k)
    have hinj : InjOn (RatdefsSpec.ratIterate f (i.val - j))
        (DiskSpec.sphericalDisk (h.mark k) (κ * HistorySpec.historyRadius h k)) := by
      simpa only [Fin.val_zero, Nat.sub_zero] using huniv.2
    exact compatible_history_inverses hj (mul_pos hκ.1 hpos)
      (mul_le_mul_of_nonneg_left (hw hki) hκ.1.le)
      (hbase i).1 (hbase k).1 hinj (thick_compl_nonempty hF (hU (mem_range_self 0)))
  · intro i
    exact inverse_scale_at_mark (hbase i).1 (hwidth i)
  · intro i
    exact no_trap_radius_bound hκ.1 hc (hforward i 0 (Fin.zero_le i)).1
      (hbase i).1 (hbase i).2.2.1 (thick_compl_nonempty hF (hU (mem_range_self i.val)))

end YeChenII
