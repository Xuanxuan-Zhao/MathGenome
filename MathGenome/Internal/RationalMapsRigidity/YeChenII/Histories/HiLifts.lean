import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLifts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz

noncomputable section

namespace YeChenII

open Set Function Filter Metric GermSpec HiLiftsSpec
open HistorySpec (historyRadius IsHistoryInverseBranch)
open scoped Topology

open private history_preimage history_step_value thick_hyperbolic iterate_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private cover_mapsTo holContinuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private sphericalDisk_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

private lemma disk_zero_mem {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ DiskSpec.disk 0 r :=
  mem_ball_self hr

private lemma disk_holomorphic_diff {g : ℂ → ℂ} (hg : DiskSpec.HolomorphicOn DiskSpec.unitDisk g) :
    DifferentiableOn ℂ g DiskSpec.unitDisk :=
  fun z hz => (hg.2 z hz).differentiableWithinAt

-- Bound the variation of the derivative by two applications of Cauchy's estimate.
private lemma small_disk_injections {β : ℝ} (hβ : 0 < β) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ g : ℂ → ℂ,
      DiskSpec.HolomorphicOn DiskSpec.unitDisk g → MapsTo g DiskSpec.unitDisk DiskSpec.unitDisk →
      β ≤ ‖deriv g 0‖ →
      InjOn g (DiskSpec.disk 0 r) := by
  let r := min (1 / 4) (β / 64)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₁ : r ≤ 1 / 4 := min_le_left _ _
  have hr₂ : r ≤ β / 64 := min_le_right _ _
  have hru : r < 1 := hr₁.trans_lt (by norm_num)
  refine ⟨r, ⟨hr, hru⟩, fun g hg hm hgd => ?_⟩
  have hd := disk_holomorphic_diff hg
  have hball {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
      closedBall x (1 / 4) ⊆ DiskSpec.unitDisk := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    have hdist := mem_closedBall.mp hz
    rw [dist_eq_norm] at hdist
    calc
      ‖z‖ = ‖z - x + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 := by linarith
  have h₁ {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) : ‖deriv g x‖ ≤ 4 := by
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := x) (R := 1 / 4) (C := 1) (by norm_num)
      (hd.diffContOnCl_ball (hball hx))
      (fun z hz => (mem_ball_zero_iff.mp (hm (hball hx (sphere_subset_closedBall hz)))).le)
  have h₂ {x : ℂ} (hx : ‖x‖ ≤ 1 / 4) : ‖deriv (deriv g) x‖ ≤ 16 := by
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := x) (R := 1 / 4) (C := 4) (by norm_num)
      ((hd.deriv isOpen_ball).diffContOnCl_ball (hball (hx.trans (by norm_num))))
      (fun z hz => h₁ (by
        have hdist := mem_sphere.mp hz
        rw [dist_eq_norm] at hdist
        calc
          ‖z‖ = ‖z - x + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 1 / 2 := by linarith))
    norm_num at hb
    exact hb
  have hinn : DiskSpec.disk 0 r ⊆ DiskSpec.unitDisk := ball_subset_ball hru.le
  have hnear (x : ℂ) (hx : x ∈ DiskSpec.disk 0 r) :
      ‖deriv g x - deriv g 0‖ ≤ β / 2 := by
    have hb := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hd.deriv isOpen_ball z (hinn hz)).differentiableAt
        (isOpen_ball.mem_nhds (hinn hz)))
      (fun z hz => h₂ ((mem_ball_zero_iff.mp hz).le.trans hr₁))
      (disk_zero_mem hr) hx
    rw [sub_zero] at hb
    have hzx := mem_ball_zero_iff.mp hx
    linarith
  intro x hx y hy he
  let q : ℂ → ℂ := fun z => g z - deriv g 0 * z
  have hq (z : ℂ) (hz : z ∈ DiskSpec.disk 0 r) :
      HasDerivAt q (deriv g z - deriv g 0) z := by
    exact ((hd z (hinn hz)).differentiableAt (isOpen_ball.mem_nhds (hinn hz))).hasDerivAt.sub
      (by simpa using (hasDerivAt_id z).const_mul (deriv g 0))
  have hb := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hq z hz).hasDerivWithinAt) hnear hx hy
  have heq : q y - q x = -(deriv g 0 * (y - x)) := by dsimp [q]; rw [he]; ring
  rw [heq, norm_neg, norm_mul] at hb
  by_contra hxy
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have := (mul_le_mul_iff_of_pos_right hn).mp hb
  linarith

private lemma plane_chain_congr {g : ℂ → S} {k : ℂ → S} {V : Set ℂ}
    (hg : Holomorphic (M := .plane) (N := .sphere) V g)
    (hk : Holomorphic (M := .plane) (N := .sphere) V k)
    (he : EqOn g k V) {z : ℂ} (hz : z ∈ V) :
    DiskSpec.planeSphericalDeriv g z = DiskSpec.planeSphericalDeriv k z := by
  have hV := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) V g).mp hg).1
  apply tendsto_nhds_unique _ (Germs.derivative_norm_distance_limit (M := .plane) (N := .sphere) hk hz)
  apply (Germs.derivative_norm_distance_limit (M := .plane) (N := .sphere) hg hz).congr'
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hz)] with y hy
  rw [he hy, he hz]

theorem historyDiskLifts : historyDiskLifts_type := by
  intro d f F hF η ε hη hε
  by_cases hd : 2 ≤ d
  swap
  · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    intro N U h
    exact (hd h.degree_ge_two).elim
  obtain ⟨a, ha, hclear⟩ := historyCriticalClearance f F hF η ε hη hε
  obtain ⟨β, hβ, hratio⟩ := historyStepRadiusRatio f hd F hF a ha
  obtain ⟨r₁, hr₁, hr₁u, hcover⟩ := thick_coverUnivalent hF
  obtain ⟨r₂, hr₂, hinj⟩ := small_disk_injections hβ.1
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂.1
  have hru : r < 1 := (min_le_left _ _).trans_lt hr₁u
  have hrsub : DiskSpec.disk 0 r ⊆ DiskSpec.unitDisk := ball_subset_ball hru.le
  refine ⟨r, ⟨hr, hru⟩, ?_⟩
  intro N U h hU m s hc
  have hHyp i := thick_hyperbolic hF (hU (mem_range_self i))
  choose p hp using fun i : Fin (N + 1) => (hHyp i.val).2 (h.mark i) (h.mem_level i)
  have hp' (i) : RadiusSpec.PointedDiskCover (M := .sphere) (U i.val) (h.mark i) (p i) := hp i
  have hpc (i) := (hp' i).2.1
  have hid {D : Set ℂ} (ho : IsOpen D) : Holomorphic (M := .plane) (N := .plane) D id :=
    ⟨ho, fun _ _ => differentiableAt_id⟩
  have hpu (i) : DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 r) (p i) := by
    have hh := hcover _ (hU (mem_range_self i.val)) _ _ (hp i)
    have hsub : DiskSpec.disk 0 r ⊆ DiskSpec.disk 0 r₁ := ball_subset_ball (min_le_left _ _)
    exact ⟨holomorphic_restrict (M := .plane) (N := .sphere) hh.1 isOpen_ball hsub,
      hh.2.mono hsub⟩
  have hsteps (i : Fin N) :
      ∃ g, IsSegmentLift h p i.succ i.castSucc g ∧
        DiskSpec.UnivalentOn (DiskSpec.disk 0 r) g ∧ MapsTo g (DiskSpec.disk 0 r) (DiskSpec.disk 0 r) := by
    have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
    have hm : MapsTo f.val (U (i.val + 1)) (U i.val) := fun x hx =>
      mem_preimage.mp ((history_preimage h i.val) ▸ hx)
    have hmc : MapsTo f.val (connectedComponentIn (U i.succ.val) (h.mark i.succ))
        (connectedComponentIn (U i.castSucc.val) (h.mark i.castSucc)) := by
      rw [← history_step_value h i]
      exact ((holContinuous hf).mono (subset_univ _)).mapsTo_connectedComponentIn
        (h.mem_level i.succ) |>.mono_right (connectedComponentIn_mono _ hm.image_subset)
    have hfp : Holomorphic (M := .plane) (N := .sphere) DiskSpec.unitDisk (f.val ∘ p i.succ) :=
      Germs.holomorphic_comp (hpc i.succ).1 hf (mapsTo_univ _ _)
    have hzero : p i.castSucc 0 = (f.val ∘ p i.succ) 0 := by
      dsimp only [comp_apply]
      rw [(hp i.succ).2.2, (hp i.castSucc).2.2, history_step_value h i]
    obtain ⟨g, hg, hgm, hg0, hcomm, _⟩ :=
      Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere)
        Lift.unitDisk_simplyConnected
        (hpc i.castSucc) hfp (hmc.comp (cover_mapsTo (hpc i.succ)))
        (disk_zero_mem zero_lt_one) (disk_zero_mem zero_lt_one) hzero
    have hq := (hratio (hU (mem_range_self (i.val + 1))) (hU (mem_range_self i.val))
      (history_preimage h i.val) _ (h.mem_level i.succ)
      (hclear h hU m s hc i.succ (by simp))).1
    have hrad (j) : CoverdefsSpec.coveringRadius (U j.val) (h.mark j) =
        DiskSpec.planeSphericalDeriv (p j) 0 ∧
        0 < CoverdefsSpec.coveringRadius (U j.val) (h.mark j) :=
      pointedDiskCover_radius (hp' j)
    have hchain := Germs.derivative_norm_comp (hpc i.succ).1 hf
      (mapsTo_univ _ _) (disk_zero_mem zero_lt_one)
    have hchain' := Germs.derivative_norm_comp hg (hpc i.castSucc).1 hgm
      (disk_zero_mem zero_lt_one)
    have he := plane_chain_congr (Germs.holomorphic_comp hg (hpc i.castSucc).1 hgm)
      hfp hcomm (disk_zero_mem zero_lt_one)
    have hgd : β ≤ ‖deriv g 0‖ := by
      change DiskSpec.planeSphericalDeriv (f.val ∘ p i.succ) 0 = DiskSpec.sphereSphericalDeriv f.val (p i.succ 0) * DiskSpec.planeSphericalDeriv (p i.succ) 0 at hchain
      change DiskSpec.planeSphericalDeriv (p i.castSucc ∘ g) 0 = DiskSpec.planeSphericalDeriv (p i.castSucc) (g 0) * ‖deriv g 0‖ at hchain'
      rw [hg0, ← (hrad i.castSucc).1] at hchain'
      rw [(hp i.succ).2.2, ← (hrad i.succ).1] at hchain
      rw [hchain', hchain] at he
      change β ≤ CoverdefsSpec.coveringRadius (U (i.val + 1)) (h.mark i.succ) *
        DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) /
          CoverdefsSpec.coveringRadius (U i.val) (f.val (h.mark i.succ)) at hq
      rw [history_step_value h i] at hq
      have hb := (le_div_iff₀ (hrad i.castSucc).2).mp hq
      apply (mul_le_mul_iff_right₀ (hrad i.castSucc).2).mp
      change CoverdefsSpec.coveringRadius (U i.val) (h.mark i.castSucc) * ‖deriv g 0‖ =
        DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) *
          CoverdefsSpec.coveringRadius (U (i.val + 1)) (h.mark i.succ) at he
      rw [mul_comm β] at hb
      change CoverdefsSpec.coveringRadius (U i.val) (h.mark i.castSucc) * β ≤
        CoverdefsSpec.coveringRadius (U i.val) (h.mark i.castSucc) * ‖deriv g 0‖
      rw [he, mul_comm (DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ))]
      exact hb
    have hgres := hinj g hg hgm hgd
    have hrs : DiskSpec.disk 0 r ⊆ DiskSpec.disk 0 r₂ := ball_subset_ball (min_le_right _ _)
    refine ⟨g, ⟨hg, hgm, hg0, ?_⟩,
      ⟨holomorphic_restrict (M := .plane) (N := .plane) hg isOpen_ball hrsub,
        hgres.mono hrs⟩, ?_⟩
    · change EqOn (p i.castSucc ∘ g) (RatdefsSpec.ratIterate f (i.succ.val - i.castSucc.val) ∘ p i.succ)
        DiskSpec.unitDisk
      simpa [RatdefsSpec.ratIterate] using hcomm
    · intro z hz
      have hzn := mem_ball_zero_iff.mp hz
      exact mem_ball_zero_iff.mpr ((Complex.norm_le_norm_of_mapsTo_ball
        (disk_holomorphic_diff hg) (hgm.mono_right ball_subset_closedBall) hg0
        (hzn.trans hru)).trans_lt hzn)
  refine ⟨p, fun i => ⟨hp i, hpu i⟩, ?_⟩
  intro i
  refine Fin.induction (motive := fun i => ∀ j, j ≤ i → ∃ g, IsSegmentLift h p i j g ∧
    DiskSpec.UnivalentOn (DiskSpec.disk 0 r) g ∧
    MapsTo g (DiskSpec.disk 0 r) (DiskSpec.disk 0 r)) ?_ ?_ i
  · intro j hj
    have : j = 0 := le_antisymm hj (Fin.zero_le j)
    subst j
    refine ⟨id, ⟨hid isOpen_ball, mapsTo_id _, rfl, ?_⟩,
      ⟨hid isOpen_ball, injective_id.injOn⟩, mapsTo_id _⟩
    simp [RatdefsSpec.ratIterate, EqOn]
  · intro k ih j hj
    by_cases hji : j = k.succ
    · subst j
      refine ⟨id, ⟨hid isOpen_ball, mapsTo_id _, rfl, ?_⟩,
        ⟨hid isOpen_ball, injective_id.injOn⟩, mapsTo_id _⟩
      simp [RatdefsSpec.ratIterate, EqOn]
    have hjk : j ≤ k.castSucc := by
      have hv : j.val ≠ k.succ.val := fun he => hji (Fin.ext he)
      change j.val ≤ k.succ.val at hj
      change j.val ≤ k.castSucc.val
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
    obtain ⟨g, ⟨hg, hgm, hg0, hge⟩, hgu, hgr⟩ := hsteps k
    obtain ⟨q, ⟨hq, hqm, hq0, hqe⟩, hqu, hqr⟩ := ih j hjk
    refine ⟨q ∘ g, ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
      hg hq hgm, hqm.comp hgm, by simp [hg0, hq0], ?_⟩,
      ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
        hgu.1 hqu.1 hgr, hqu.2.comp hgu.2 hgr⟩, hqr.comp hgr⟩
    intro z hz
    simp only [comp_apply]
    have hqz := hqe (hgm hz)
    change p j (q (g z)) = RatdefsSpec.ratIterate f (k.castSucc.val - j.val) (p k.castSucc (g z)) at hqz
    rw [hqz]
    have hstep : k.succ.val - k.castSucc.val = 1 := by simp
    have hseg : k.succ.val - j.val = k.castSucc.val - j.val + 1 := by
      change j.val ≤ k.val at hjk
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have hgz := hge hz
    change p k.castSucc (g z) = RatdefsSpec.ratIterate f (k.succ.val - k.castSucc.val) (p k.succ z) at hgz
    rw [hstep, RatdefsSpec.ratIterate, iterate_one] at hgz
    rw [hgz, hseg]
    simp only [RatdefsSpec.ratIterate, iterate_succ_apply]


-- Pull the physical disk back between two concentric chart disks.
private lemma disk_image_transport {P Q : ℂ → S} {T : S → S} {R κ c C u v M : ℝ}
    (hP : DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 R) P)
    (hQ : DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 R) Q)
    (hT : Holomorphic (M := .sphere) (N := .sphere) (P '' DiskSpec.disk 0 R) T)
    (hcomp : EqOn (T ∘ P) Q (DiskSpec.disk 0 R))
    (hc : 0 < c) (hC : 0 < C) (hM : 1 ≤ M)
    (hu : DiskSpec.disk 0 u ⊆ DiskSpec.disk 0 R) (hv : DiskSpec.disk 0 v ⊆ DiskSpec.disk 0 R)
    (hcu : C * u = κ) (hcv : c * v = κ)
    (hPu : P '' DiskSpec.disk 0 u ⊆ DiskSpec.sphericalDisk (P 0) (C * u * DiskSpec.planeSphericalDeriv P 0))
    (hQu : DiskSpec.sphericalDisk (Q 0) (c * u * DiskSpec.planeSphericalDeriv Q 0) ⊆ Q '' DiskSpec.disk 0 u)
    (hPv : DiskSpec.sphericalDisk (P 0) (c * v * DiskSpec.planeSphericalDeriv P 0) ⊆ P '' DiskSpec.disk 0 v)
    (hQv : Q '' DiskSpec.disk 0 v ⊆ DiskSpec.sphericalDisk (Q 0) (C * v * DiskSpec.planeSphericalDeriv Q 0))
    (hp : ∀ z ∈ DiskSpec.disk 0 v, 0 < DiskSpec.planeSphericalDeriv P z ∧
      ∀ w ∈ DiskSpec.disk 0 v, DiskSpec.planeSphericalDeriv P z / DiskSpec.planeSphericalDeriv P w ≤ M)
    (hq : ∀ z ∈ DiskSpec.disk 0 v, 0 < DiskSpec.planeSphericalDeriv Q z ∧
      ∀ w ∈ DiskSpec.disk 0 v, DiskSpec.planeSphericalDeriv Q z / DiskSpec.planeSphericalDeriv Q w ≤ M) :
    let D := DiskSpec.sphericalDisk (P 0) (κ * DiskSpec.planeSphericalDeriv P 0)
    D ⊆ P '' DiskSpec.disk 0 R ∧ MapsTo T D (Q '' DiskSpec.disk 0 R) ∧ DiskSpec.SphereUnivalentOn D T ∧
    HasDiskBounds T (P 0) (Q 0) (DiskSpec.planeSphericalDeriv P 0) (DiskSpec.planeSphericalDeriv Q 0)
      κ (c / C) (C / c) (M * M) := by
  dsimp only
  let D := DiskSpec.sphericalDisk (P 0) (κ * DiskSpec.planeSphericalDeriv P 0)
  have hlower : P '' DiskSpec.disk 0 u ⊆ D := by simpa only [hcu] using hPu
  have hupper : D ⊆ P '' DiskSpec.disk 0 v := by simpa only [hcv] using hPv
  have hsub : D ⊆ P '' DiskSpec.disk 0 R := hupper.trans (image_mono hv)
  have hmaps : MapsTo T D (Q '' DiskSpec.disk 0 R) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hsub hy
    exact ⟨z, hz, (hcomp hz).symm⟩
  have hTD : Holomorphic (M := .sphere) (N := .sphere) D T :=
    holomorphic_restrict hT (sphericalDisk_open _ _) hsub
  refine ⟨hsub, hmaps, ⟨hTD, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨z, hz, rfl⟩ := hsub hx
    obtain ⟨w, hw, rfl⟩ := hsub hy
    exact congrArg P (hQ.2 hz hw ((hcomp hz).symm.trans (he.trans (hcomp hw))))
  · have hder (z : ℂ) (hz : z ∈ DiskSpec.disk 0 v) :
        DiskSpec.sphereSphericalDeriv T (P z) = DiskSpec.planeSphericalDeriv Q z / DiskSpec.planeSphericalDeriv P z := by
      have hm : MapsTo P (DiskSpec.disk 0 R) (P '' DiskSpec.disk 0 R) := mapsTo_image _ _
      have hc₁ := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
        hP.1 hT hm (hv hz)
      have hc₂ := plane_chain_congr (Germs.holomorphic_comp (M := .plane) (N := .sphere)
        (P := .sphere) hP.1 hT hm) hQ.1 hcomp (hv hz)
      change DiskSpec.planeSphericalDeriv (T ∘ P) z = _ at hc₁
      rw [hc₂] at hc₁
      exact (eq_div_iff (hp z hz).1.ne').mpr hc₁.symm
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := hupper hx
    obtain ⟨w, hw, rfl⟩ := hupper hy
    rw [hder z hz, hder w hw]
    refine ⟨div_pos (hq w hw).1 (hp w hw).1, ?_⟩
    calc
      _ = (DiskSpec.planeSphericalDeriv Q z / DiskSpec.planeSphericalDeriv Q w) *
          (DiskSpec.planeSphericalDeriv P w / DiskSpec.planeSphericalDeriv P z) := by
            field_simp [(hp z hz).1.ne', (hp w hw).1.ne', (hq w hw).1.ne']
      _ ≤ M * M := mul_le_mul ((hq z hz).2 w hw) ((hp w hw).2 z hz)
        (div_pos (hp w hw).1 (hp z hz).1).le (by linarith)
  · have he : (c / C) * κ = c * u := by rw [← hcu]; field_simp
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hQu (he ▸ hy)
    exact ⟨P z, hlower ⟨z, hz, rfl⟩, hcomp (hu hz)⟩
  · have he : (C / c) * κ = C * v := by rw [← hcv]; field_simp
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hupper hx
    rw [show T (P z) = Q z from hcomp (hv hz), he]
    exact hQv ⟨z, hz, rfl⟩

theorem historySegmentDisks : historySegmentDisks_type := by
  intro d f F hF η ε hη hε
  obtain ⟨R, hR, hlifts⟩ := historyDiskLifts f F hF η ε hη hε
  obtain ⟨σ, hσ, htriple⟩ := hF.1
  have hkR : closedBall (0 : ℂ) (R / 2) ⊆ DiskSpec.disk 0 R :=
    closedBall_subset_ball (by linarith [hR.1])
  obtain ⟨⟨B, M, hB, hM, hder⟩, _⟩ := sphericalDistortionDerivatives
    0 0 R (R / 2) σ hR.1 (by linarith [hR.1]) hσ hkR
  obtain ⟨c, C, r₀, hc, hC, hr₀, hdisks⟩ := sphericalDistortionDisks
    0 0 R (R / 2) σ hR.1 (by linarith [hR.1]) hσ hkR
  let t := min r₀ (R / 2) / 2
  have ht : 0 < t := div_pos (lt_min hr₀ (by linarith [hR.1])) (by norm_num)
  have ht₀ : t < r₀ := by
    have := min_le_left r₀ (R / 2)
    dsimp [t]; linarith
  have htR : t ≤ R / 2 := by
    have := min_le_right r₀ (R / 2)
    dsimp [t]; linarith [hR.1]
  let κ := min (1 / 2) (min c C * t)
  have hκ : 0 < κ := lt_min (by norm_num) (mul_pos (lt_min hc hC) ht)
  let u := κ / C
  let v := κ / c
  have hu : 0 < u := div_pos hκ hC
  have hv : 0 < v := div_pos hκ hc
  have hut : u ≤ t := by
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm t C]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
  have hvt : v ≤ t := by
    apply (div_le_iff₀ hc).mpr
    rw [mul_comm t c]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  have hus : DiskSpec.disk 0 u ⊆ DiskSpec.disk 0 R :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (hut.trans htR))).trans hkR
  have hvs : DiskSpec.disk 0 v ⊆ DiskSpec.disk 0 R :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (hvt.trans htR))).trans hkR
  have hvc : DiskSpec.disk 0 v ⊆ closedBall (0 : ℂ) (R / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (hvt.trans htR))
  have hcu : C * u = κ := mul_div_cancel₀ _ hC.ne'
  have hcv : c * v = κ := mul_div_cancel₀ _ hc.ne'
  refine ⟨κ, c / C, C / c, M * M,
    ⟨hκ, (min_le_left _ _).trans_lt (by norm_num)⟩,
    div_pos hc hC, div_pos hC hc, ?_, ?_⟩
  · nlinarith
  intro N U h hU m s hh i j hji
  obtain ⟨p, hp, hseg⟩ := hlifts h hU m s hh
  obtain ⟨g, ⟨hg, hgm, hg0, hge⟩, hgu, hgr⟩ := hseg i j hji
  let P := p i
  let Q := p j ∘ g
  let T := RatdefsSpec.ratIterate f (i.val - j.val)
  have hP := (hp i).2
  have hQ : DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 R) Q := ⟨
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere) hgu.1 (hp j).2.1 hgr,
    (hp j).2.2.comp hgu.2 hgr⟩
  have hcover (k) : RadiusSpec.PointedDiskCover (M := .sphere) (U k.val) (h.mark k) (p k) :=
    (hp k).1
  have hmaps (k) : MapsTo (p k) (DiskSpec.disk 0 R) (U k.val) :=
    ((cover_mapsTo (hcover k).2.1).mono_right (connectedComponentIn_subset _ _)).mono_left
      (ball_subset_ball hR.2.le)
  have hPU : P '' DiskSpec.disk 0 R ⊆ U i.val := (hmaps i).image_subset
  have hQU : Q '' DiskSpec.disk 0 R ⊆ U j.val := ((hmaps j).comp hgr).image_subset
  have hfamily {k : ℕ} {A : ℂ → S} (hA : DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 R) A)
      (hAU : A '' DiskSpec.disk 0 R ⊆ U k) : A ∈ GeomDistortionSpec.family (DiskSpec.disk 0 R) σ := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, _, _⟩ := htriple (U k) (hU (mem_range_self k))
    exact ⟨hA, x, y, fun h => hx (hAU h), fun h => hy (hAU h), hxy⟩
  have hPf := hfamily hP hPU
  have hQf := hfamily hQ hQU
  have hzK : (0 : ℂ) ∈ closedBall 0 (R / 2) := mem_closedBall_self (by linarith [hR.1])
  have hDu {A} (hAf : A ∈ GeomDistortionSpec.family (DiskSpec.disk 0 R) σ) :=
    hdisks A hAf 0 hzK u hu (hut.trans_lt ht₀)
  have hDv {A} (hAf : A ∈ GeomDistortionSpec.family (DiskSpec.disk 0 R) σ) :=
    hdisks A hAf 0 hzK v hv (hvt.trans_lt ht₀)
  have hD {A} (hAf : A ∈ GeomDistortionSpec.family (DiskSpec.disk 0 R) σ) (z) (hz : z ∈ DiskSpec.disk 0 v) :
      0 < DiskSpec.planeSphericalDeriv A z ∧ ∀ w ∈ DiskSpec.disk 0 v,
        DiskSpec.planeSphericalDeriv A z / DiskSpec.planeSphericalDeriv A w ≤ M :=
    ⟨(hder A hAf z (hvc hz)).1, fun w hw => (hder A hAf z (hvc hz)).2.2 w (hvc hw)⟩
  have hT : Holomorphic (M := .sphere) (N := .sphere) univ T :=
    iterate_holomorphic f (i.val - j.val)
  have he : EqOn (T ∘ P) Q (DiskSpec.disk 0 R) :=
    (hge.symm).mono (ball_subset_ball hR.2.le)
  let W := Q '' DiskSpec.disk 0 R
  let J := P ∘ Function.invFunOn Q (DiskSpec.disk 0 R)
  have hJi : MapsTo (invFunOn Q (DiskSpec.disk 0 R)) W (DiskSpec.disk 0 R) :=
    (surjOn_image Q (DiskSpec.disk 0 R)).mapsTo_invFunOn
  have hJ : Holomorphic (M := .sphere) (N := .sphere) W J :=
    Germs.holomorphic_comp (M := .sphere) (N := .plane) (P := .sphere)
      (inverse_holomorphic (M := .plane) (N := .sphere) hQ.1 hQ.2) hP.1 hJi
  have hje : EqOn (J ∘ Q) P (DiskSpec.disk 0 R) := fun z hz =>
    congrArg P (hQ.2.leftInvOn_invFunOn hz)
  have hT' : Holomorphic (M := .sphere) (N := .sphere) (P '' DiskSpec.disk 0 R) T := by
    have hI := inverse_holomorphic (M := .plane) (N := .sphere) hP.1 hP.2
    exact holomorphic_restrict hT ((Germs.holomorphic_iff (M := .sphere) (N := .plane) _ _).mp hI).1 (subset_univ _)
  have hp0 : P 0 = h.mark i := (hp i).1.2.2
  have hq0 : Q 0 = h.mark j := by simp only [Q, comp_apply, hg0, (hp j).1.2.2]
  have hPa : DiskSpec.planeSphericalDeriv P 0 = historyRadius h i :=
    (pointedDiskCover_radius (hcover i)).1.symm
  have hQb : DiskSpec.planeSphericalDeriv Q 0 =
      historyRadius h i * DiskSpec.sphereSphericalDeriv T (h.mark i) := by
    have hz := disk_zero_mem hR.1
    have hch := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
      hP.1 hT (mapsTo_univ _ _) hz
    have hδ := plane_chain_congr
      (Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        hP.1 hT (mapsTo_univ _ _)) hQ.1 he hz
    change DiskSpec.planeSphericalDeriv (T ∘ P) 0 =
      DiskSpec.sphereSphericalDeriv T (P 0) * DiskSpec.planeSphericalDeriv P 0 at hch
    rw [← hδ, hch, hPa, hp0, mul_comm]
  obtain ⟨hDi, hTi, hTu, hTb⟩ := disk_image_transport (P := P) (Q := Q) hP hQ hT' he hc hC hM
    hus hvs hcu hcv (hDu hPf).2 (hDu hQf).1 (hDv hPf).1 (hDv hQf).2 (hD hPf) (hD hQf)
  obtain ⟨hDj, hJi', hJu, hJb⟩ := disk_image_transport (P := Q) (Q := P) hQ hP hJ hje hc hC hM
    hus hvs hcu hcv (hDu hQf).2 (hDu hPf).1 (hDv hQf).1 (hDv hPf).2 (hD hQf) (hD hPf)
  have ha := (hder P hPf 0 hzK).1
  have hb := (hder Q hQf 0 hzK).1
  change 0 < DiskSpec.planeSphericalDeriv P 0 at ha
  change 0 < DiskSpec.planeSphericalDeriv Q 0 at hb
  have hright : EqOn (T ∘ J) id W := by
    rintro _ ⟨z, hz, rfl⟩
    change T (J (Q z)) = Q z
    rw [show J (Q z) = P z from hje hz]
    exact he hz
  have hJ0 : J (Q 0) = P 0 := hje (disk_zero_mem hR.1)
  have hInv : IsHistoryInverseBranch h i j (κ * DiskSpec.planeSphericalDeriv Q 0) J := by
    change j ≤ i ∧ _
    rw [← hq0, ← hp0]
    exact ⟨hji, mul_pos hκ hb, hDj.trans hQU, hJu, hJi'.mono_right hPU, hJ0, hright.mono hDj⟩
  exact ⟨by simpa only [hPa] using ha, by simpa only [hQb] using hb,
    by simpa only [hp0, hPa] using hDi.trans hPU,
    by simpa only [hp0, hPa] using hTu,
    by simpa only [hp0, hPa] using hTi.mono_right hQU,
    by simpa only [hp0, hq0, hPa, hQb] using hTb,
    J, by simpa only [hQb] using hInv,
    by simpa only [hp0, hq0, hPa, hQb] using hJb⟩

end YeChenII
