import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFirstCount
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstLoss
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbEnergy
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Function Filter Topology
open DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec HiPullLossSpec
open HiFirstCountSpec HiEnergySpec HiShiftSpec DegreeDefsSpec GreenSpec
open scoped Topology BigOperators ENNReal

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDisk_open sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private spherical_center_mem history_segment_mark from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
open private history_step_value iterate_holomorphic thick_hyperbolic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private firstLossContinuous local_disk_dist_bound from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstLoss
open private iterate_add_eq iterate_mark iterate_critical_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss

attribute [local instance] sphericalSpace

local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "historyBallPullback" => HiPullLossSpec.historyBallPullback
local notation "sphereGreenExtended" => GreenSpec.sphereGreenExtended
local notation "historyBandGreenHeight" => HiBandSpec.historyBandGreenHeight
local notation "degree" => GermSpec.degree (M := GermSpec.Model.sphere) (N := GermSpec.Model.sphere)
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem count_index {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a m : Fin (N + 1)) (r δ : ℝ)
    {i : ℤ} (hi : i ∈ (firstCountData h a m r δ).indices) :
    ∃ k : Fin (N + 1), (k.val : ℤ) = i ∧ k ∈ Finset.Ioc a m := by
  change i ∈ Finset.Icc ((a.val : ℤ) + 1) (m.val : ℤ) at hi
  obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
  have hm := m.isLt
  let k : Fin (N + 1) := ⟨i.toNat, by omega⟩
  refine ⟨k, ?_, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · change (i.toNat : ℤ) = i
    omega
  · change a.val < i.toNat
    omega
  · change i.toNat ≤ m.val
    omega

private theorem count_mark_nat {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a m k : Fin (N + 1)) (r δ : ℝ) :
    (firstCountData h a m r δ).z (k.val : ℤ) = h.mark k := by
  change h.mark (Fin.ofNat (N + 1) (Int.toNat (k.val : ℤ))) = h.mark k
  congr 1
  apply Fin.ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]

private theorem count_pullback_nat {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a m k : Fin (N + 1)) (r δ : ℝ) :
    (firstCountData h a m r δ).D (k.val : ℤ) =
      historyBallPullback f (h.mark 0) r k.val (h.mark k) := by
  change historyBallPullback f _ (r) (Int.toNat (k.val : ℤ))
    ((firstCountData h a m r δ).z (k.val : ℤ)) = _
  rw [count_mark_nat, Int.toNat_natCast]

private theorem history_pullback_maps {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (r : ℝ) (i a : Fin (N + 1)) (ha : a ≤ i) :
    MapsTo (ratIterate f (i.val - a.val))
      (historyBallPullback f (h.mark 0) r i.val (h.mark i))
      (historyBallPullback f (h.mark 0) r a.val (h.mark a)) := by
  let B := sphericalDisk (h.mark 0) r
  let W := ratIterate f i.val ⁻¹' B
  let J := ratIterate f (i.val - a.val)
  have ha' : a.val ≤ i.val := ha
  have hmark : J (h.mark i) = h.mark a := by
    have hj := history_segment_mark h i (i.val - a.val) (Nat.sub_le _ _)
    have he : (⟨i.val - (i.val - a.val), (Nat.sub_le _ _).trans_lt i.isLt⟩ :
      Fin (N + 1)) = a := Fin.ext (by dsimp; omega)
    exact hj.trans (congrArg h.mark he)
  have hpre : MapsTo J W (ratIterate f a.val ⁻¹' B) := by
    intro y hy
    change ratIterate f a.val (ratIterate f (i.val - a.val) y) ∈ B
    rw [← comp_apply (f := ratIterate f a.val), ← iterate_add_eq,
      Nat.add_sub_of_le ha']
    exact hy
  intro y hy
  change y ∈ connectedComponentIn W (h.mark i) at hy
  have hn : h.mark i ∈ W := by
    by_contra he
    rw [connectedComponentIn_eq_empty he] at hy
    exact hy
  have hconn : IsPreconnected (J '' connectedComponentIn W (h.mark i)) :=
    isPreconnected_connectedComponentIn.image J
      ((firstLossContinuous (iterate_holomorphic f (i.val - a.val))).mono (subset_univ _))
  exact hconn.subset_connectedComponentIn
    (by rw [← hmark]; exact mem_image_of_mem J (mem_connectedComponentIn hn))
    (fun _ ⟨z, hz, hz'⟩ => hz' ▸ hpre (connectedComponentIn_subset _ _ hz))
    (mem_image_of_mem _ hy)

private theorem count_card {c₀ C γ : ℝ} {P : ℕ} (hC : 0 < C) (hγ : 0 < γ)
    (h : c₀ ≤ C * γ * (1 + (P : ℝ))) : (c₀ / C) / γ - 1 ≤ (P : ℝ) := by
  rw [sub_le_iff_le_add, div_le_iff₀ hγ, div_le_iff₀ hC]
  simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using h

private theorem count_ratio {T E L w ρ R b : ℝ} (hT : 0 < T) (hE : 0 < E)
    (hρ : 0 < ρ) (hR : 0 < R) (hL : L = R / ρ * w)
    (hupper : L ≤ 2 * T * E) (hlower : b * E ≤ w) :
    b / (2 * T) ≤ ρ / R := by
  rw [hL, div_mul_eq_mul_div, div_le_iff₀ hρ] at hupper
  have h := (mul_le_mul_of_nonneg_left hlower hR.le).trans hupper
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * T) hR]
  apply le_of_mul_le_mul_right _ hE
  convert h using 1 <;> ring

open private ball_frontier_distance from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss
open private radius_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios

private theorem count_iterate_mark {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (j k : Fin (N + 1)) (hkj : k ≤ j) :
    ratIterate f (j.val - k.val) (h.mark j) = h.mark k := by
  have h' : k.val ≤ j.val := hkj
  exact (history_segment_mark h j (j.val - k.val) (Nat.sub_le _ _)).trans
    (congrArg h.mark (Fin.ext (by dsimp; omega)))

private theorem count_segment_maps {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (j k : Fin (N + 1)) (hkj : k ≤ j) :
    MapsTo (ratIterate f (j.val - k.val)) (U j.val) (U k.val) := by
  intro z hz
  have h' : k.val ≤ j.val := hkj
  rw [h.system.2.1 j.val] at hz
  rw [h.system.2.1 k.val]
  change ratIterate f k.val (ratIterate f (j.val - k.val) z) ∈ U 0
  rw [← comp_apply (f := ratIterate f k.val), ← iterate_add_eq, Nat.add_sub_of_le h']
  exact hz

private theorem count_distortion {J : S → S} {x y : S} {r M : ℝ}
    (hJ : SphereHolomorphicOn (sphericalDisk x r) J) (hy : y ∈ sphericalDisk x r)
    (hM : ∀ z ∈ sphericalDisk x r, 0 < sphereSphericalDeriv J x ∧
      sphereSphericalDeriv J z / sphereSphericalDeriv J x ≤ M) :
    sphericalDist (J x) (J y) ≤ M * sphereSphericalDeriv J x * sphericalDist x y :=
  local_disk_dist_bound hJ hy fun z hz => (div_le_iff₀ (hM z hz).1).mp (hM z hz).2

private theorem count_contact_push {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a i j k : Fin (N + 1)) (hai : a ≤ i) (hij : i ≤ j)
    (hk : k.val = a.val + (j.val - i.val)) (r : ℝ) {α κ M R : ℝ}
    (hα : 0 < α) (hακ : α < κ) (hM : 0 ≤ M)
    (hR : 0 < R) (hRj : R ≤ historyRadius h j)
    (hUj : IsHyperbolic (U j.val)) (hUk : IsHyperbolic (U k.val))
    (hH : SphereHolomorphicOn (sphericalDisk (h.mark j) (κ * historyRadius h j))
      (ratIterate f (j.val - k.val)))
    (hder : ∀ z ∈ sphericalDisk (h.mark j) (κ * historyRadius h j),
      0 < sphereSphericalDeriv (ratIterate f (j.val - k.val)) (h.mark j) ∧
      sphereSphericalDeriv (ratIterate f (j.val - k.val)) z /
        sphereSphericalDeriv (ratIterate f (j.val - k.val)) (h.mark j) ≤ M)
    {v : S} (hvA : v ∈ frontier (sphericalDisk (h.mark j) (α * R)))
    (hvD : v ∈ historyBallPullback f (h.mark 0) r i.val (h.mark i)) :
    ∃ z ∈ historyBallPullback f (h.mark 0) r a.val (h.mark a),
      sphericalDist z (h.mark k) ≤ M * α * historyRadius h k := by
  have hik : i.val ≤ j.val := hij
  have hak : a.val ≤ i.val := hai
  have hkj : k ≤ j := show k.val ≤ j.val by omega
  have htime : j.val - k.val = i.val - a.val := by omega
  let J := ratIterate f (j.val - k.val)
  have hdist : sphericalDist (h.mark j) v = α * R := ball_frontier_distance hvA
  have hv : v ∈ sphericalDisk (h.mark j) (κ * historyRadius h j) := by
    change sphericalDist (h.mark j) v < _
    rw [hdist]
    exact (mul_le_mul_of_nonneg_left hRj hα.le).trans_lt
      (mul_lt_mul_of_pos_right hακ (hR.trans_le hRj))
  have hc : sphereSphericalDeriv J (h.mark j) * historyRadius h j ≤ historyRadius h k := by
    have hHol := holomorphic_restrict (M := .sphere) (N := .sphere)
      (iterate_holomorphic f (j.val - k.val)) hUj.1 (subset_univ _)
    have he := coveringRadius_comp_le (M := .sphere) (N := .sphere) hUj hUk
      hHol (count_segment_maps h j k hkj) _ (h.mem_level j)
    rw [count_iterate_mark h j k hkj] at he
    exact he
  refine ⟨J v, ?_, ?_⟩
  · dsimp [J]; rw [htime]; exact history_pullback_maps h r i a hai hvD
  have hb := count_distortion (x := h.mark j) (y := v)
    hH hv hder
  change sphericalDist (J (h.mark j)) (J v) ≤ _ at hb
  rw [show J (h.mark j) = h.mark k from count_iterate_mark h j k hkj, hdist] at hb
  rw [sphericalDist_comm]
  refine hb.trans ?_
  have hmono := mul_le_mul_of_nonneg_left hRj (hder v hv).1.le
  calc
    _ = (M * α) * (sphereSphericalDeriv J (h.mark j) * R) := by ring
    _ ≤ (M * α) * historyRadius h k :=
      mul_le_mul_of_nonneg_left (hmono.trans hc) (mul_nonneg hM hα.le)

private theorem count_return_cutoff {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a j Q : Fin (N + 1))
    (hj : j.val = a.val + Q.val) {ξ κ M K₀ : ℝ} (hρ : 0 < historyRadius h a)
    (hκ : 2 * ξ < κ) (hM : 1 ≤ M) (hK : 2 * M * ξ ≤ K₀)
    (hd : sphericalDist (h.mark a) (h.mark j) ≤ 2 * ξ * historyRadius h a)
    (hH : SphereHolomorphicOn (sphericalDisk (h.mark a) (κ * historyRadius h a))
      (ratIterate f a.val))
    (hder : ∀ z ∈ sphericalDisk (h.mark a) (κ * historyRadius h a),
      0 < sphereSphericalDeriv (ratIterate f a.val) (h.mark a) ∧
      sphereSphericalDeriv (ratIterate f a.val) z /
        sphereSphericalDeriv (ratIterate f a.val) (h.mark a) ≤ M) :
    historyDistance h Q ≤ K₀ * historyWidth h a := by
  have hmem : h.mark j ∈ sphericalDisk (h.mark a) (κ * historyRadius h a) :=
    hd.trans_lt (mul_lt_mul_of_pos_right hκ hρ)
  have hA := iterate_mark f h.mark (history_step_value h) a
  have hQ : ratIterate f a.val (h.mark j) = h.mark Q := by
    have h' := history_segment_mark h j a.val (by omega)
    exact h'.trans (congrArg h.mark (Fin.ext (by dsimp; omega)))
  have hb := count_distortion (x := h.mark a) (y := h.mark j)
    hH hmem hder
  rw [hA, hQ, sphericalDist_comm] at hb
  change sphericalDist (h.mark Q) (h.mark 0) ≤ _
  refine hb.trans ?_
  have hder₀ : 0 < sphereSphericalDeriv (ratIterate f a.val) (h.mark a) :=
    (hder _ hmem).1
  calc
    _ ≤ (M * sphereSphericalDeriv (ratIterate f a.val) (h.mark a)) *
      (2 * ξ * historyRadius h a) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) hder₀.le)
    _ = (2 * M * ξ) * historyWidth h a := by unfold historyWidth HistorySpec.historyWidth; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (mul_pos hρ hder₀).le


open private thick_union ball_simplyConnected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss
open private thick_compl_nonempty from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private boundary_eq_infDist boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private model_locallyPathConnected from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

local instance : LocallyPathConnectedSpace S := model_locallyPathConnected .sphere

private theorem count_ball_eq (x : S) (r : ℝ) : sphericalDisk x r = Metric.ball x r := by
  ext y
  rw [Metric.mem_ball, dist_comm y x, sphericalSpace_dist]
  rfl

private theorem count_ball_boundary {x y : S} {r : ℝ} (hr : 0 ≤ r)
    (hry : r ≤ sphericalDist x y) : boundaryDistance (sphericalDisk x r) x = r := by
  obtain ⟨g, hg0, _, hg⟩ := sphericalGeodesic x y
  have hgr : sphericalDist x (g r) = r := by
    rw [← hg0, hg 0 ⟨le_rfl, hr.trans hry⟩ r ⟨hr, hry⟩, zero_sub, abs_neg,
      abs_of_nonneg hr]
  have hnot : g r ∉ sphericalDisk x r := by
    change ¬ sphericalDist x (g r) < r
    rw [hgr]
    exact lt_irrefl _
  apply le_antisymm
  · exact (boundary_le_dist (x := x) hnot).trans_eq hgr
  rw [boundary_eq_infDist, Metric.le_infDist ⟨g r, hnot⟩]
  intro z hz
  rw [sphericalSpace_dist]
  exact le_of_not_gt hz

private theorem count_disk_in_family {d : ℕ} {f : Rat d} {𝒰 : Set (Set S)} {σ : ℝ}
    {W : Set S} {x : S} {r : ℝ}
    (hr : 0 < r) (hrπ : r < Real.pi / 2) (hsub : sphericalDisk x r ⊆ W)
    (ho : ∃ a ∉ W, ∃ b ∉ W, ∃ c ∉ W,
      σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a c ∧ σ ≤ sphericalDist b c) :
    sphericalDisk x r ∈ EnPullthickSpec.pullbackFamily f 𝒰 σ := by
  let B := sphericalDisk x r
  have hB := ball_simplyConnected x hr hrπ
  have hx : x ∈ B := spherical_center_mem x hr
  have hc : connectedComponentIn B x = B := hB.isPathConnected.isConnected.2.connectedComponentIn hx
  refine ⟨B, 0, x, sphericalDisk_open x r, Or.inr hB, hx, hc.symm, ?_⟩
  intro j hj
  have hzero : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  change ∃ a ∉ id '' B, ∃ b ∉ id '' B, ∃ c ∉ id '' B, _
  rw [image_id]
  obtain ⟨a, ha, b, hb, c, hc', hs⟩ := ho
  exact ⟨a, fun hm => ha (hsub hm), b, fun hm => hb (hsub hm),
    c, fun hm => hc' (hsub hm), hs⟩

private theorem count_pullback_in_family {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (𝒰 : Set (Set S)) (h : BackwardHistory f U N) (hU : range U ⊆ 𝒰)
    {σ : ℝ} (homit : ∀ W ∈ 𝒰, ∃ a ∉ W, ∃ b ∉ W, ∃ c ∉ W,
      σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a c ∧ σ ≤ sphericalDist b c)
    {r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (hrU : sphericalDisk (h.mark 0) r ⊆ U 0) (i : Fin (N + 1)) :
    historyBallPullback f (h.mark 0) r i.val (h.mark i) ∈
      EnPullthickSpec.pullbackFamily f 𝒰 σ := by
  let B := sphericalDisk (h.mark 0) r
  refine ⟨B, i.val, h.mark i, sphericalDisk_open _ _, Or.inr (ball_simplyConnected _ hr hrπ),
    ?_, rfl, ?_⟩
  · rw [iterate_mark f h.mark (history_step_value h) i]
    exact spherical_center_mem _ hr
  intro j hj
  have hsub : ratIterate f j '' historyBallPullback f (h.mark 0) r i.val (h.mark i) ⊆
      U (i.val - j) := by
    rintro _ ⟨z, hz, rfl⟩
    have hm := connectedComponentIn_subset _ _ hz
    change ratIterate f i.val z ∈ B at hm
    rw [h.system.2.1 (i.val - j)]
    change ratIterate f (i.val - j) (ratIterate f j z) ∈ U 0
    rw [← comp_apply (f := ratIterate f (i.val - j)), ← iterate_add_eq, Nat.sub_add_cancel hj]
    exact hrU hm
  obtain ⟨a, ha, b, hb, c, hc, hs⟩ := homit _ (hU (mem_range_self (i.val - j)))
  exact ⟨a, fun h => ha (hsub h), b, fun h => hb (hsub h), c, fun h => hc (hsub h), hs⟩

private theorem count_energy_eq {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a m : Fin (N + 1)) (r δ : ℝ) (c : S) :
    ∑ i ∈ Finset.Ioc a m, sphereGreen ((firstCountData h a m r δ).D i.val) (h.mark i) c ^ 2 =
      (firstCountData h a m r δ).energySum c := by
  classical
  change _ = ∑ i ∈ (firstCountData h a m r δ).indices,
    sphereGreen ((firstCountData h a m r δ).D i) ((firstCountData h a m r δ).z i) c ^ 2
  refine Finset.sum_nbij (fun i : Fin (N + 1) => (i.val : ℤ))
    (fun i hi => ?_) ?_ ?_ (fun i _ => ?_)
  · obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hi
    change (i.val : ℤ) ∈ Finset.Icc ((a.val : ℤ) + 1) (m.val : ℤ)
    have h' : a.val < i.val := h₁
    have h'' : i.val ≤ m.val := h₂
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    exact Fin.ext (Int.ofNat_inj.mp hij)
  · intro i hi
    obtain ⟨k, hk, hm⟩ := count_index h a m r δ hi
    exact ⟨k, hm, hk⟩
  · simp only [count_mark_nat]

private theorem count_ambient {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a j l : Fin (N + 1)) (haj : a < j) (hjl : j ≤ l)
    {η ε : ℝ} (cutoffs : HistoryCutoffs f) (units : HistoryUnits f)
    (hclear : HasHistoryClearance h η ε cutoffs units)
    (c : HistoryCriticalPoint f) (hc : cutoffs c ≤ (a.val : ℕ∞)) :
    sphereGreenExtended (U a.val) c.val (h.mark j) ≤
      ENNReal.ofReal (historyBandGreenHeight h cutoffs a l) := by
  have haj' : a.val < j.val := haj
  have hcj := hc.trans (show (a.val : ℕ∞) ≤ (j.val : ℕ∞) by
    exact_mod_cast haj'.le)
  have hsep := ((hclear.2.2 j (by omega) c).2 hcj).1
  change ε * (units c).val ≤ DiskSpec.sphericalDist (h.mark j) c.val at hsep
  have hne : h.mark j ≠ c.val := by
    intro he
    have hzero : DiskSpec.sphericalDist (h.mark j) c.val = 0 :=
      (sphericalSpace_dist (h.mark j) c.val).symm.trans (dist_eq_zero.mpr he)
    exact (not_le_of_gt (mul_pos hclear.2.1 (units c).property)) (hsep.trans_eq hzero)
  have hf : (historyBandGreenValues h cutoffs a l).Finite := by
    let : Finite (HistoryCriticalPoint f) :=
      (show (criticalSet univ f.val).Finite from
        (iterate_critical_finite f h.degree_ge_two 1 : _)).to_subtype
    refine (Set.finite_range (fun z : Fin (N + 1) × HistoryCriticalPoint f =>
      sphereGreen (U a.val) z.2.val (h.mark z.1))).subset ?_
    rintro _ ⟨i, c', _, _, _, rfl⟩
    exact ⟨(i, c'), rfl⟩
  have hmem : sphereGreen (U a.val) c.val (h.mark j) ∈
      historyBandGreenValues h cutoffs a l := ⟨j, c, haj, hjl, hcj, rfl⟩
  unfold GreenSpec.sphereGreenExtended HiBandSpec.historyBandGreenHeight
  rw [ite_eq_right (fun hh => hne hh.1), ite_eq_left (show
    (historyBandGreenValues h cutoffs a l).Nonempty from ⟨_, hmem⟩)]
  exact ENNReal.ofReal_le_ofReal (le_csSup hf.bddAbove hmem)

private theorem count_from_smooth_pullbacks
    (smooth : ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
      (h : BackwardHistory f U N) {r : ℝ}, 0 < r → r < Real.pi / 2 →
      (∀ i ≤ N, Disjoint (frontier (sphericalDisk (h.mark 0) r))
        (ratIterate f i '' criticalSet univ (ratIterate f i))) →
      ∀ i : Fin (N + 1), IsSmoothlyBoundedDomain
        (historyBallPullback f (h.mark 0) r i.val (h.mark i))) :
    historyBandFirstCount_type := by
  classical
  intro d f 𝒰 h𝒰 η ε hη hε
  by_cases hd : 2 ≤ d
  swap
  · refine ⟨1, one_pos, fun _ _ _ _ => ⟨1, one_pos, 1, one_pos, 1, le_rfl, 1, le_rfl,
      1, one_pos, ?_⟩⟩
    intro N U h
    exact (hd h.degree_ge_two).elim
  obtain ⟨σ, hσ, ho⟩ := h𝒰.1
  let 𝒲 := 𝒰 ∪ EnPullthickSpec.pullbackFamily f 𝒰 σ
  have h𝒲 : IsUniformlyThick 𝒲 := thick_union h𝒰 (en_pullthick hd f 𝒰 h𝒰 σ hσ)
  obtain ⟨β₀, hβ₀, hEnergy⟩ := rbEnergy 𝒲 h𝒲
  obtain ⟨u, H, hu, hH, hgeom⟩ := h𝒲.2
  obtain ⟨lambda₀, C, hlambda₀, _, hsmall⟩ := thick_smallBall h𝒲
  obtain ⟨κ, c, C', M, hκ, hc, hC', hM, hlocal⟩ :=
    historySegmentDisks f 𝒰 h𝒰 η ε hη hε
  obtain ⟨ξ₁, hξ₁, K, hK, hcmp⟩ := history_nestedRadiusComparison h𝒰
  let ξ₀ := min ξ₁ (κ / 4)
  refine ⟨ξ₀, lt_min hξ₁ (div_pos hκ.1 (by norm_num)), ?_⟩
  intro ξ hξ c₀ hc₀
  have hξκ : 2 * ξ < κ := by
    have hh := hξ.2.trans (min_le_right ξ₁ (κ / 4))
    linarith [hκ.1]
  obtain ⟨α₀, hα₀, hnear⟩ := hcmp ξ ⟨hξ.1, hξ.2.trans (min_le_left _ _)⟩
    M (by linarith)
  let δ := min lambda₀ (min (u / 2) (β₀ * u))
  have hδ : 0 < δ := lt_min hlambda₀ (lt_min (half_pos hu) (mul_pos hβ₀ hu))
  have hδsmall : δ ≤ lambda₀ := min_le_left _ _
  have hδu : δ ≤ u / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδβ : δ / u ≤ β₀ := (div_le_iff₀ hu).2 ((min_le_right _ _).trans (min_le_right _ _))
  let α := min α₀ (min (κ / 2) (lambda₀ / 2))
  have hα : 0 < α := lt_min hα₀ (lt_min (half_pos hκ.1) (half_pos hlambda₀))
  have hακ : α < κ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hκ.1)
  have hαsmall : α < lambda₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hlambda₀)
  let K₀ := max 1 (2 * M * ξ)
  obtain ⟨Cₑ, hCₑ, henergy⟩ := hEnergy (δ / H) α (div_pos hδ (hH)) hα
  refine ⟨δ, hδ, α, hα, max 1 K, le_max_left _ _, K₀, le_max_left _ _,
    c₀ / Cₑ, div_pos hc₀ hCₑ, ?_⟩
  intro N U h hU cutoffs units hclear a m l ham hml r bₛ hr hrπ hbₛ hrU hregular
  dsimp only
  intro hDa hwidth hγ hγ₁ c' hcl hcu hsum T hT hshift
  let D := firstCountData h a m r δ
  let q : ℤ := (m.val : ℤ) - a.val
  let γ := historyBandGreenHeight h cutoffs a l
  have haU : U a.val ∈ 𝒰 := hU (mem_range_self _)
  have hB : ∀ i : Fin (N + 1), D.D i.val ⊆ U i.val := by
    intro i
    rw [count_pullback_nat, h.system.2.1 i.val]
    exact (connectedComponentIn_subset _ _).trans (preimage_mono hrU)
  have hD_family (i : ℤ) (hi : i ∈ D.indices) :
      D.D i ∈ EnPullthickSpec.pullbackFamily f 𝒰 σ := by
    obtain ⟨k, rfl, _⟩ := count_index h a m r δ hi
    rw [count_pullback_nat]
    exact count_pullback_in_family 𝒰 h hU ho hr hrπ hrU k
  have hDmem (i : ℤ) (hi : i ∈ D.indices) : D.z i ∈ D.D i := by
    obtain ⟨k, rfl, _⟩ := count_index h a m r δ hi
    rw [count_mark_nat, count_pullback_nat]
    apply mem_connectedComponentIn
    change ratIterate f k.val (h.mark k) ∈ sphericalDisk (h.mark 0) r
    rw [iterate_mark f h.mark (history_step_value h) k]
    exact spherical_center_mem _ hr
  have hDthick (i : ℤ) (hi : i ∈ D.indices) : D.D i ∈ 𝒲 := Or.inr (hD_family i hi)
  have hRpos (i : ℤ) (hi : i ∈ D.indices) : 0 < D.r i :=
    radius_positive (thick_hyperbolic h𝒲 (hDthick i hi)) (hDmem i hi)
  have hVsub (i : ℤ) (hi : i ∈ D.indices) : D.V i ⊆ D.D i :=
    (hsmall _ (hDthick i hi) _ (hDmem i hi) δ hδ hδsmall).1.trans
      (connectedComponentIn_subset _ _)
  have hVfacts (i : ℤ) (hi : i ∈ D.indices) :
      δ * D.r i < Real.pi / 2 ∧ boundaryDistance (D.V i) (D.z i) = δ * D.r i := by
    obtain ⟨y, hy⟩ := thick_compl_nonempty h𝒲 (hDthick i hi)
    have hdist := ((hgeom _ (hDthick i hi)).2 _ (hDmem i hi)).1.trans
      (boundary_le_dist (x := D.z i) hy)
    change u * D.r i ≤ DiskSpec.sphericalDist (D.z i) y at hdist
    have hle : δ * D.r i ≤ (u * D.r i) / 2 := by
      calc
        _ ≤ (u / 2) * D.r i := mul_le_mul_of_nonneg_right hδu (hRpos i hi).le
        _ = _ := by ring
    exact ⟨by linarith [sphericalDist_le_half_pi (D.z i) y, Real.pi_pos],
      count_ball_boundary (y := y) (mul_pos hδ (hRpos i hi)).le
        ((hle.trans (half_le_self (mul_pos hu (hRpos i hi)).le)).trans hdist)⟩
  have hYeq (i : ℤ) (hi : i ∈ D.indices) : D.Y i = D.V i := by
    change connectedComponentIn (D.D i ∩ D.V i) (D.z i) = D.V i
    rw [inter_eq_right.mpr (hVsub i hi)]
    have hSC := ball_simplyConnected (D.z i) (mul_pos hδ (hRpos i hi)) (hVfacts i hi).1
    exact hSC.isPathConnected.isConnected.2.connectedComponentIn (spherical_center_mem _ (mul_pos hδ (hRpos i hi)))
  have hYthick (i : ℤ) (hi : i ∈ D.indices) : D.Y i ∈ 𝒲 := by
    rw [hYeq i hi]
    obtain ⟨k, rfl, _⟩ := count_index h a m r δ hi
    apply Or.inr
    apply count_disk_in_family (mul_pos hδ (hRpos _ hi)) (hVfacts _ hi).1
      ((hVsub _ hi).trans (hB k))
    exact ho _ (hU (mem_range_self k.val))
  have hYmem (i : ℤ) (hi : i ∈ D.indices) : D.z i ∈ D.Y i :=
    (hYeq i hi).symm ▸ spherical_center_mem _ (mul_pos hδ (hRpos i hi))
  have hmarks : D.HasMarkedDomains := by
    refine ⟨(hgeom _ (Or.inl haU)).1, ?_⟩
    intro i hi
    obtain ⟨k, rfl, hk⟩ := count_index h a m r δ hi
    refine ⟨?_, (hB k).trans (h.system.1 (Finset.mem_Ioc.mp hk).1.le),
      sphericalDisk_open _ _, hDmem _ hi, spherical_center_mem _ (mul_pos hδ (hRpos _ hi))⟩
    rw [count_pullback_nat]
    exact smooth h hr hrπ hregular k
  have hcomparison : D.HasRadiusComparison (δ / H) (δ / u) := by
    refine ⟨div_pos hδ (hH), div_pos hδ hu, ?_⟩
    intro i hi
    obtain ⟨hl, hh⟩ := (hgeom _ (hYthick i hi)).2 _ (hYmem i hi)
    rw [(show boundaryDistance (D.Y i) (D.z i) = δ * D.r i from
      (congrArg (fun V => boundaryDistance V (D.z i)) (hYeq i hi)).trans (hVfacts i hi).2)] at hl hh
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ (hH)]
      exact hh.trans_eq (mul_comm _ _)
    · rw [div_mul_eq_mul_div, le_div_iff₀ hu]
      exact (mul_comm _ _).trans_le hl
  have hballs : D.HasCompactInnerBalls α := by
    refine ⟨hα, ?_⟩
    intro i hi
    refine ⟨isClosed_closure.isCompact, ?_⟩
    have hYpos := radius_positive (thick_hyperbolic h𝒲 (hYthick i hi)) (hYmem i hi)
    change closure (sphericalDisk (D.z i) (α * CoverdefsSpec.coveringRadius (D.Y i) (D.z i))) ⊆ D.Y i
    rw [count_ball_eq]
    exact ((closure_minimal (Metric.ball_subset_closedBall (x := D.z i))
      Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (mul_lt_mul_of_pos_right hαsmall hYpos))).trans
      (by simpa only [← count_ball_eq, MarkedEnergyData.A] using
        ((hsmall _ (hYthick i hi) _ (hYmem i hi) lambda₀ hlambda₀ le_rfl).1.trans
          (connectedComponentIn_subset _ _)))
  have hcut : D.HasCutoff q := by
    change 1 ≤ q ∧ _
    have ham' : a.val < m.val := ham
    refine ⟨by dsimp [q]; omega, ?_⟩
    intro i hi j hj hij
    change i ∈ Finset.Icc ((a.val : ℤ) + 1) (m.val : ℤ) at hi
    change j ∈ Finset.Icc ((a.val : ℤ) + 1) (m.val : ℤ) at hj
    obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hj
    exfalso
    dsimp [q] at hij
    omega
  have hambient : D.HasAmbientGreenBound c'.val γ := by
    intro i hi
    obtain ⟨k, rfl, hk⟩ := count_index h a m r δ hi
    rw [count_mark_nat]
    exact count_ambient h a k l (Finset.mem_Ioc.mp hk).1
      ((Finset.mem_Ioc.mp hk).2.trans hml) cutoffs units hclear c' hcl
  have hbound := henergy D (δ / u) q c'.val γ hmarks
    ⟨h𝒲, Or.inl haU, fun i hi => ⟨hDthick i hi, hYthick i hi⟩⟩
    hcomparison hδβ hballs hcut hcu hγ hγ₁ hambient
  rw [count_energy_eq] at hsum
  refine ⟨count_card hCₑ hγ (hsum.trans hbound), ?_⟩
  intro Q hQ
  change Q ∈ (Finset.Ioo 0 q).filter _ at hQ
  obtain ⟨hQ, i, hi, j, hj, hji, hcontact⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hQpos, _⟩ := Finset.mem_Ioo.mp hQ
  obtain ⟨ii, hiene, hii⟩ := count_index h a m r δ hi
  obtain ⟨jj, hjne, hjj⟩ := count_index h a m r δ hj
  have hai := (Finset.mem_Ioc.mp hii).1.le
  have hij : ii ≤ jj := show ii.val ≤ jj.val by omega
  have hjm := (Finset.mem_Ioc.mp hjj).2
  let k : Fin (N + 1) := ⟨a.val + Q.toNat, by
    have hm := m.isLt
    have hjm' : jj.val ≤ m.val := hjm
    have hai' : a.val ≤ ii.val := hai
    omega⟩
  have hak : a ≤ k := show a.val ≤ a.val + Q.toNat by omega
  have hkm : k ≤ m := by
    show a.val + Q.toNat ≤ m.val
    have hjm' : jj.val ≤ m.val := hjm
    have hai' : a.val ≤ ii.val := hai
    omega
  have hk : k.val = a.val + (jj.val - ii.val) := by dsimp [k]; omega
  let R := coveringRadius (D.Y j) (D.z j)
  have hRp : 0 < R := radius_positive (thick_hyperbolic h𝒲 (hYthick j hj)) (hYmem j hj)
  have hUj := thick_hyperbolic h𝒰 (hU (mem_range_self jj.val))
  have hUk := thick_hyperbolic h𝒰 (hU (mem_range_self k.val))
  have hRj : R ≤ historyRadius h jj := by
    have hs : D.Y j ⊆ U jj.val := by
      rw [hYeq j hj]
      exact (hVsub j hj).trans (hjne ▸ hB jj)
    have ht := coveringRadius_mono (M := .sphere) (thick_hyperbolic h𝒲 (hYthick j hj)) hUj hs
      (D.z j)
    change CoverdefsSpec.coveringRadius (D.Y j) (D.z j) ≤
      CoverdefsSpec.coveringRadius (U jj.val) (D.z j) at ht
    have hmark : D.z j = h.mark jj := hjne ▸ count_mark_nat h a m jj r δ
    rw [hmark] at ht
    exact (congrArg (CoverdefsSpec.coveringRadius (D.Y j)) hmark).le.trans ht
  obtain ⟨v, hvA, hvD⟩ := hcontact.2
  have hvA' : v ∈ frontier (sphericalDisk (h.mark jj) (α * R)) := by
    change v ∈ frontier (sphericalDisk (D.z j) (α * R)) at hvA
    rwa [← hjne, count_mark_nat] at hvA
  have hvD' : v ∈ historyBallPullback f (h.mark 0) r ii.val (h.mark ii) := by
    rwa [← hiene, count_pullback_nat] at hvD
  have hkj : k ≤ jj := show k.val ≤ jj.val by omega
  obtain ⟨hrj, hb, hsub, huj, hmj, hdb, _, _, _⟩ :=
    hlocal h hU cutoffs units hclear jj k hkj
  have hctr := spherical_center_mem (h.mark jj) (mul_pos hκ.1 hrj)
  obtain ⟨z, hz, hzdist⟩ :=
    count_contact_push h a ii jj k hai hij hk r hα hακ (by linarith)
      hRp hRj hUj hUk huj.1 (fun w hw => hdb.1 w hw _ hctr) hvA' hvD'
  have hz' : z ∈ sphericalDisk (h.mark a) (ξ * historyRadius h a) := by
    apply hDa
    rwa [count_pullback_nat]
  obtain ⟨hdist, hrad₁, hrad₂⟩ :=
    hnear α ⟨hα, min_le_left _ _⟩ h hU a k hak _ (h.mem_level a) z hz' hzdist
  let Q' : Fin (N + 1) := ⟨Q.toNat, by have := k.isLt; dsimp [k] at this; omega⟩
  obtain ⟨hra, hba, hsa, hua, hma, hda, _, _, _⟩ :=
    hlocal h hU cutoffs units hclear a 0 (Fin.zero_le a)
  simp only [Fin.val_zero, Nat.sub_zero] at hua hda
  have hreturn : historyDistance h Q' ≤ K₀ * historyWidth h a :=
    count_return_cutoff h a k Q' rfl hra hξκ hM (le_max_right _ _) hdist
    hua.1 (fun v hv => hda.1 v hv _ (spherical_center_mem _ (mul_pos hκ.1 hra)))
  obtain ⟨β, _, hratios⟩ := historyWidthRatios f 𝒰 h𝒰 η ε hη hε
  obtain ⟨hwidths, hrat⟩ := hratios h hU cutoffs units hclear
  have hanti : Antitone (historyWidth h) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    exact ((div_le_iff₀ (hwidths i.castSucc)).mp (hrat i).2).trans_eq (one_mul _)
  have hΛ := hshift Q.toNat (by omega) (show a.val + Q.toNat ≤ m.val from hkm) hreturn
  have hQeq : (k.val : ℤ) = (a.val : ℤ) + Q := by dsimp [k]; omega
  refine ⟨k, hQeq, hdist, hrad₁.trans ?_, hrad₂.trans ?_, hreturn, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hra.le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (radius_positive (thick_hyperbolic h𝒰 haU) (h.system.1 hak (h.mem_level k))).le
  apply count_ratio (L := shiftedHistoryWidth h Q.toNat (by have := k.isLt; dsimp [k] at this; omega)
      ⟨a.val, by have := k.isLt; dsimp [k] at this; omega⟩)
      (zero_lt_two.trans_le hT) (hwidths a)
      (radius_positive hUk (h.mem_level k))
      (radius_positive (thick_hyperbolic h𝒰 haU) (h.system.1 hak (h.mem_level k)))
  · rfl
  · exact hΛ
  · exact hwidth.trans (hanti hkm)

open GermSpec
open private ball_chart ball_analytic_boundary from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss
open private regular_preimage_degree rat_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private continuousOn_holomorphic degree_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper

private theorem count_smooth_definer {g : ℂ → ℂ} {W : Set ℂ} {x : ℂ} {R : ℝ}
    (hW : IsOpen W) (hg : DifferentiableOn ℂ g W) (hx : x ∈ W)
    (hd : deriv g x ≠ 0) (hR : 0 < R) (he : ‖g x‖ = R) :
    let ρ := fun z => ‖g z‖ ^ 2 - R ^ 2
    ContDiffOn ℝ ⊤ ρ W ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 := by
  let ρ := fun z => ‖g z‖ ^ 2 - R ^ 2
  have hs : ContDiffOn ℂ ⊤ g W := hg.contDiffOn hW
  have hρ : ContDiffOn ℝ ⊤ ρ W :=
    ((hs.restrict_scalars ℝ).norm_sq ℝ).sub contDiffOn_const
  refine ⟨hρ, by simp [he], ?_⟩
  have hf := ((hg x hx).differentiableAt (hW.mem_nhds hx)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hb := (hf.norm_sq).sub_const (R ^ 2)
  change fderiv ℝ (fun z => ‖g z‖ ^ 2 - R ^ 2) x ≠ 0
  rw [hb.fderiv]
  intro hzero
  have hz := DFunLike.congr_fun hzero (g x / deriv g x)
  have hmodule : deriv g x * (g x / deriv g x) = g x := by field_simp
  have hx' : g x ≠ 0 := by
    intro hh
    exact hR.ne' (by simpa [hh] using he.symm)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, innerSL_apply_apply, zero_apply] at hz
  rw [mul_comm (g x / deriv g x), hmodule, real_inner_self_eq_norm_sq] at hz
  have hpos : (0 : ℝ) < 2 • ‖g x‖ ^ 2 := by positivity
  exact hpos.ne' hz

private theorem count_smooth_component {F : S → S} {x : S} {R : ℝ} (hR : 0 < R)
    (hF : Holomorphic (M := .sphere) (N := .sphere) univ F)
    (hn : ComponentwiseNonconstant univ F)
    (hx : F x ∈ sphereFinite '' Metric.ball 0 R)
    (hregular : ∀ z ∈ frontier (connectedComponentIn (F ⁻¹' (sphereFinite '' Metric.ball 0 R)) x),
      degree F z = 1 ∧ F z ∈ sphereFinite '' Metric.sphere 0 R) :
    IsSmoothlyBoundedDomain (connectedComponentIn (F ⁻¹' (sphereFinite '' Metric.ball 0 R)) x) := by
  let B := sphereFinite '' Metric.ball (0 : ℂ) R
  let V := connectedComponentIn (F ⁻¹' B) x
  have hBo : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hFo := hBo.preimage (continuousOn_univ.mp (continuousOn_holomorphic hF))
  have hVo : IsOpen V := hFo.connectedComponentIn
  refine ⟨hVo, isConnected_connectedComponentIn_iff.mpr hx, ?_⟩
  intro z hz
  obtain ⟨hd, w', hw', hzw⟩ := hregular z hz
  let c := chosenChart .sphere z
  let e := homeChart (M := .sphere) c
  let w := chart (M := .sphere) .finite (F z)
  have heChart : e.toPartialEquiv = chart c := homeChart_equiv c
  have hzc : z ∈ (chart c).source := Germs.chart_valid .sphere z
  have hzce : z ∈ e.source := by rw [← heChart] at hzc; exact hzc
  have hzF : F z ∈ (chart (M := .sphere) .finite).source :=
    hzw ▸ OnePoint.coe_ne_infty _
  have hw : ‖w‖ = R := by
    change ‖D12Complex.finiteCoordinate (F z)‖ = R
    rw [← hzw, D12Complex.finiteCoordinate_sphereFinite]
    simpa [Metric.mem_sphere, dist_zero_right] using hw'
  obtain ⟨s, W, φ, ψ, hs, _, hzW, hWsub, hpair, hφz, hform, _, _, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) c .finite hF hn (mem_univ z) hzc hzF
  let g := coordinateMap (M := .sphere) (N := .sphere) c .finite F
  have hWopen : IsOpen W := hpair.1.1
  have hWchart : W ⊆ (chart c).target := fun _ ht => (hWsub ht).1
  have hWe : W ⊆ e.target := by rw [← heChart] at hWchart; exact hWchart
  have hzWe : e z ∈ W := by rw [← heChart] at hzW; exact hzW
  have hg (y : ℂ) (hy : y ∈ W) : g y = φ y + w := by
    have hh := hform y hy
    rw [hd, pow_one] at hh
    exact sub_eq_iff_eq_add.mp hh
  have hφdiff : DifferentiableOn ℂ φ W := fun y hy => (hpair.1.2 y hy).differentiableWithinAt
  have hgdiff : DifferentiableOn ℂ g W :=
    (hφdiff.add (differentiableOn_const w)).congr hg
  have hgz : g (chart c z) = w := by rw [hg _ hzW, hφz, zero_add]
  have hgd : deriv g (chart c z) ≠ 0 := by
    intro hzero
    have hcrit := (Germs.derivative_order (M := .sphere) (N := .sphere) c .finite hF hn (mem_univ z) hzc hzF).2.mpr hzero
    exact (Nat.lt_irrefl 1) (hd ▸ hcrit.2)
  obtain ⟨hρ, hρz, hρd⟩ := count_smooth_definer hWopen hgdiff hzW hgd hR (hgz.symm ▸ hw)
  refine ⟨c, hzc, W, (fun y => ‖g y‖ ^ 2 - R ^ 2),
    hWopen, hzW, hWchart, hρ.of_le le_top, hρz, hρd, ?_⟩
  have hB_iff (y : ℂ) (hy : y ∈ W) : F (e.symm y) ∈ B ↔ ‖g y‖ < R := by
    have hsrc := (hWsub hy).2.2
    change F ((chart c).symm y) ∈ (chart (M := .sphere) .finite).source at hsrc
    have harg : (chart c).symm y = e.symm y := by rw [← heChart]; rfl
    have heq : sphereFinite (g y) = F (e.symm y) := by
      rw [← harg]
      exact (chart (M := .sphere) .finite).left_inv hsrc
    rw [← heq]
    exact ⟨fun ⟨t, ht, he⟩ => by
      have he' := OnePoint.coe_injective he
      simpa [he', Metric.mem_ball, dist_zero_right] using ht,
      fun hlt => ⟨g y, by simpa [Metric.mem_ball, dist_zero_right] using hlt, rfl⟩⟩
  let L := Metric.ball (0 : ℂ) s ∩ Metric.ball (-w) R
  have hL (u : ℂ) : u ∈ L ↔ u ∈ Metric.ball 0 s ∧ ‖u + w‖ < R := by
    simp [L, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
  have hLconn : IsPreconnected L := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hLsub : L ⊆ Metric.ball (0 : ℂ) s := inter_subset_left
  have hψ (u : ℂ) (hu : u ∈ L) : ψ u ∈ W := hpair.2.2.2.1 (hLsub hu)
  let I := e.symm '' (ψ '' L)
  have hIconn : IsPreconnected I :=
    (hLconn.image ψ ((continuousOn_holomorphic (M := .plane) (N := .plane)
      hpair.2.1).mono hLsub)).image _ (e.symm.continuousOn.mono (by
        rintro _ ⟨u, hu, rfl⟩
        exact hWe (hψ _ hu)))
  have hIsub : I ⊆ F ⁻¹' B := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    apply (hB_iff _ (hψ _ hu)).mpr
    rw [hg _ (hψ _ hu), hpair.2.2.2.2.2 (hLsub hu)]
    exact (hL _).mp hu |>.2
  have hMemI (y : ℂ) (hy : y ∈ W) (hyR : ‖g y‖ < R) : e.symm y ∈ I := by
    refine mem_image_of_mem _ ⟨φ y, (hL _).mpr ⟨hpair.2.2.1 hy, ?_⟩,
      hpair.2.2.2.2.1 hy⟩
    rwa [← hg _ hy]
  have hNopen : IsOpen (e.symm '' W) := e.symm.isOpen_image_of_subset_source hWopen hWe
  have hzN : z ∈ e.symm '' W := ⟨e z, hzWe, e.left_inv hzce⟩
  obtain ⟨p, ⟨y, hy, rfl⟩, hp⟩ :=
    mem_closure_iff.mp (frontier_subset_closure hz) _ hNopen hzN
  have hp' : F (e.symm y) ∈ B :=
    connectedComponentIn_subset (F ⁻¹' B) x hp
  have hIp : e.symm y ∈ I := hMemI y hy ((hB_iff y hy).mp hp')
  have hIV : I ⊆ V := by
    change I ⊆ connectedComponentIn (F ⁻¹' B) x
    rw [connectedComponentIn_eq hp]
    exact hIconn.subset_connectedComponentIn hIp hIsub
  unfold GreenSpec.sphereChartRegion
  rw [show D12Complex.sphereCoordinate c = e.toPartialEquiv from heChart.symm]
  ext y
  change (y ∈ W ∧ y ∈ e.target ∧ e.symm y ∈ V) ↔ y ∈ W ∧ ‖g y‖ ^ 2 - R ^ 2 < 0
  constructor
  · rintro ⟨hy, _, hY⟩
    have ht := (hB_iff y hy).mp (connectedComponentIn_subset (F ⁻¹' B) x hY)
    exact ⟨hy, by nlinarith [norm_nonneg (g y)]⟩
  · rintro ⟨hy, hρy⟩
    have ht : ‖g y‖ < R := by nlinarith [norm_nonneg (g y)]
    exact ⟨hy, hWe hy, hIV (hMemI y hy ht)⟩

private theorem count_smooth_pullbacks {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) {r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (hregular : ∀ i ≤ N, Disjoint (frontier (sphericalDisk (h.mark 0) r))
      (ratIterate f i '' criticalSet univ (ratIterate f i))) (i : Fin (N + 1)) :
    IsSmoothlyBoundedDomain (historyBallPullback f (h.mark 0) r i.val (h.mark i)) := by
  let B := sphericalDisk (h.mark 0) r
  let G := ratIterate f i.val
  let R := Real.tan r
  obtain ⟨e, ⟨e₁, he₁⟩, he⟩ := ball_chart (h.mark 0) hr hrπ
  obtain ⟨M, hM, hMval⟩ := (degree_one_iff_mobius e₁.val).mp ⟨e₁, rfl⟩
  let J := D12Complex.Mobius.inverseCoefficients M
  have hJ := D12Complex.Mobius.regular_inverseCoefficients M hM
  have he' : (e.symm : S → S) = D12Complex.Mobius.mobiusMap J := by
    funext z
    apply e.injective
    rw [e.apply_symm_apply]
    rw [congrFun (he₁.symm.trans hMval) (D12Complex.Mobius.mobiusMap J z)]
    exact ((D12Complex.Mobius.mobiusMap_inverse M hM).2 z).symm
  obtain ⟨e₂, he₂⟩ := (degree_one_iff_mobius (e.symm : S → S)).mpr ⟨J, hJ, he'⟩
  obtain ⟨g, hg⟩ := rat_iterate f i.val
  have hgH := iterate_holomorphic f i.val
  have hgn := Proper.sphere_componentwiseNonconstant (hg ▸ (rat_data g).2.2)
  have heH : Holomorphic (M := .sphere) (N := .sphere) univ e.symm := he₂ ▸ rat_holomorphic e₂
  have hen := Proper.sphere_componentwiseNonconstant (he₂ ▸ (rat_data e₂).2.2)
  let F := e.symm ∘ G
  have hFH := Germs.holomorphic_comp hgH heH (mapsTo_univ _ _)
  have hFn : ComponentwiseNonconstant univ F := by
    intro z hz hz'
    exact hgn z hz (fun y hy => e.symm.injective (hz' hy))
  have hR : 0 < R := Real.tan_pos_of_pos_of_lt_pi_div_two hr hrπ
  have hB : B = e '' (sphereFinite '' Metric.ball 0 R) := by
    rw [image_image]
    exact he.symm
  have hpre : G ⁻¹' B = F ⁻¹' (sphereFinite '' Metric.ball 0 R) := by
    rw [hB]
    ext z
    change (G z ∈ e '' (sphereFinite '' Metric.ball 0 R)) ↔
      e.symm (G z) ∈ sphereFinite '' Metric.ball 0 R
    exact ⟨fun ⟨u, hu, hzu⟩ => by rwa [← hzu, e.symm_apply_apply],
      fun hz => ⟨F z, hz, e.apply_symm_apply (G z)⟩⟩
  have hcenter : G (h.mark i) ∈ B := by
    change ratIterate f i.val (h.mark i) ∈ B
    rw [iterate_mark f h.mark (history_step_value h) i]
    exact spherical_center_mem _ hr
  have hreg := hregular i.val (Nat.le_of_lt_succ i.isLt)
  have hdom : BranchdefsSpec.IsProperAnalyticBoundaryMap
      (historyBallPullback f (h.mark 0) r i.val (h.mark i)) B G := by
    change ratIterate f i.val (h.mark i) ∈ B at hcenter
    rw [← hg] at hreg hcenter
    simpa only [HiPullLossSpec.historyBallPullback, hg] using
      AnalyticBoundary.pullback g (sphericalDisk_open _ _)
        (ball_simplyConnected _ hr hrπ).isPathConnected.isConnected
        (ball_analytic_boundary _ hr hrπ) hreg hcenter
  have hfront : frontier B = e '' (sphereFinite '' Metric.sphere 0 R) := by
    let H := e ∘ sphereFinite
    have hH : IsOpenEmbedding H := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
    rw [image_image]
    change frontier B = H '' Metric.sphere 0 R
    rw [← show H '' Metric.ball 0 R = B from he,
      frontier, (hH.isOpenMap _ Metric.isOpen_ball).interior_eq]
    have hclosed : IsClosed (H '' closure (Metric.ball 0 R)) := by
      rw [closure_ball _ hR.ne']
      exact ((isCompact_closedBall (0 : ℂ) R).image hH.continuous).isClosed
    have hclosure : closure (H '' Metric.ball 0 R) = H '' closure (Metric.ball 0 R) :=
      (closure_minimal (image_mono subset_closure) hclosed).antisymm
        (image_closure_subset_closure_image hH.continuous)
    rw [hclosure, ← image_sdiff hH.injective, closure_ball _ hR.ne',
      Metric.closedBall_sdiff_ball]
  change IsSmoothlyBoundedDomain (connectedComponentIn (G ⁻¹' B) (h.mark i))
  rw [hpre]
  have hx : h.mark i ∈ F ⁻¹' (sphereFinite '' Metric.ball 0 R) := hpre ▸ hcenter
  apply count_smooth_component hR (show Holomorphic (M := .sphere) (N := .sphere) univ F from hFH)
    hFn hx
  intro z hz
  have hz' : z ∈ frontier (historyBallPullback f (h.mark 0) r i.val (h.mark i)) := by
    change z ∈ frontier (connectedComponentIn (G ⁻¹' B) (h.mark i))
    rwa [hpre]
  have hzB := AnalyticBoundary.boundary_maps_to hdom (subset_univ _) hgH (fun _ _ => rfl) hz'
  have hGd : degree (ratIterate f i.val) z = 1 := regular_preimage_degree hgH hgn
    (hregular _ (Nat.le_of_lt_succ i.isLt)) hzB
  have hed : degree e.symm (ratIterate f i.val z) = 1 := by
    have hbound := rat_localDegree_le e₂ (G z)
    rw [he₂] at hbound
    change degree e.symm (ratIterate f i.val z) ≤ 1 at hbound
    have hpos : 0 < degree e.symm (ratIterate f i.val z) := degree_positive heH hen (mem_univ _)
    exact le_antisymm hbound hpos
  refine ⟨by rw [Germs.degree_comp hgH heH (mapsTo_univ _ _) hgn hen (mem_univ _),
    hGd, hed, one_mul], ?_⟩
  rw [hfront] at hzB
  obtain ⟨u, hu, hzu⟩ := hzB
  change e.symm (ratIterate f i.val z) ∈ _
  rwa [← hzu, e.symm_apply_apply]

/-- The first pullbacks give many contacts with comparable radii under the width cutoff. -/
theorem historyBandFirstCount : historyBandFirstCount_type :=
  count_from_smooth_pullbacks count_smooth_pullbacks

end YeChenII
