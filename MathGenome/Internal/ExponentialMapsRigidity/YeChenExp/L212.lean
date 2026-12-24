import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L212
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L211
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChartLower
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.PlanarEquivalences

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L211
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChartLower
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M162
open Filter Function Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Base Specs.YeChenExp.Geometry Specs.YeChenExp.LLiftData
open Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CHeightDef Specs.YeChenExp.M162
open Specs.YeChenExp.L212 Specs.YeChenExp.MWidthTail

private theorem disk_geometry {D : Set ℂ} {c z : ℂ} {φ ψ : ℂ → ℂ}
    (h : Specs.YeChenExp.CAnnulusDef.IsAnnulusRiemannCoordinate D c φ ψ)
    (hD0 : (0 : ℂ) ∉ closure D) (hz : z ∈ D) :
    IsOpen D ∧ IsSimplyConnected D ∧ D ≠ univ ∧
      0 < Geometry.conformalRadius D z ∧ Base.disk z (Geometry.conformalRadius D z / 4) ⊆ D := by
  have hp := h.2.1
  have ho : IsOpen D := hp.1.1
  let : ContractibleSpace (Base.unitDisk : Set ℂ) := Metric.contractibleSpace_ball zero_lt_one
  have hs : IsSimplyConnected D :=
    (D12Complex.PlanarEquivalences.biholomorphicPairHomeomorph hp).toHomotopyEquiv.simplyConnectedSpace
  have hproper : D ≠ univ := by
    intro he
    exact hD0 (subset_closure (he ▸ mem_univ 0))
  have hR := isRiemannComponent_of_domain ho hs hproper hz
  obtain ⟨_, hχ, hχz, _⟩ := normalized_riemann_pair hR
  let χ := (Geometry.normalizedRiemannPair D z).1
  have hr := conformalRadius_eq_norm_deriv hR hχ hχz
  rw [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz] at hχ
  refine ⟨ho, hs, hproper, conformalRadius_pos hR, ?_⟩
  have hUniv : Base.UnivalentOn Base.unitDisk χ :=
    ⟨hχ.1, hχ.2.2.2.2.1.injOn⟩
  have hq := quarter χ 0 1 zero_lt_one hUniv
  dsimp only [χ] at hq
  rw [hχz, one_mul, ← hr] at hq
  exact hq.trans hχ.2.2.1.image_subset

private theorem central_radius_antitone {param : ℂ} {Γ : Set ℂ}
    (hΓ : PuzzleBoundary param Γ) (hrec : Exp.Recurs param) :
    Antitone (CPuzzleDef.centralRadius param Γ) := by
  have hav (n : ℕ) : CPuzzleDef.PuzzlePieceDefined param Γ n 0 :=
    recurs_centralOrbitAvoids hΓ hrec n
  intro m n hmn
  have hm := puzzlePiece_domain hΓ (hav m)
  have hn := puzzlePiece_domain hΓ (hav n)
  have hm0 : (0 : ℂ) ∈ centralPiece param Γ m := mem_connectedComponentIn (hav m)
  have hn0 : (0 : ℂ) ∈ centralPiece param Γ n := mem_connectedComponentIn (hav n)
  have hsub := puzzlePiece_nested hΓ hmn ⟨0, hn0, hm0⟩
  have hM := isRiemannComponent_of_domain hm.1.2.1 hm.2.1 hm.2.2 hm0
  have hN := isRiemannComponent_of_domain hn.1.2.1 hn.2.1 hn.2.2 hn0
  have hcompm : connectedComponentIn (CPuzzleDef.centralPiece param Γ m) 0 = _ :=
    hm.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hm0
  have hcompn : connectedComponentIn (CPuzzleDef.centralPiece param Γ n) 0 = _ :=
    hn.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hn0
  have hmaps : MapsTo (id : ℂ → ℂ) (connectedComponentIn (centralPiece param Γ n) 0)
      (connectedComponentIn (centralPiece param Γ m) 0) := by
    rw [hcompm, hcompn]
    exact hsub
  have hhol : D12Complex.HolomorphicOn (connectedComponentIn (centralPiece param Γ n) 0) id := by
    rw [hcompn]
    exact ⟨hn.1.2.1, fun _ _ => differentiableAt_id⟩
  simpa only [id_eq, deriv_id, norm_one, one_mul, CPuzzleDef.centralRadius, CPuzzleDef.centralPiece] using
    conformalRadius_comp_le hN hM hhol hmaps

private theorem bounded_entry_heights {param : ℂ} {Γ : Set ℂ} {x : ℂ} {k T : ℕ}
    {r C κ : ℝ} (hΓ : PuzzleBoundary param Γ) (hrec : Exp.Recurs param)
    (hadm : PuzzleAdmissible param Γ x k T) (hr : 0 < r) (hκ : 0 < κ)
    (hR : CPuzzleDef.centralRadius param Γ T ≤ C * r)
    (hmark : ∀ j ≤ k, j < k ∨ j = 0 → κ * r ≤ ‖CPuzzleDef.lagPoint param x k j‖) :
    ∀ j ≤ k, j < k ∨ j = 0 →
      lagHeight param Γ x k T j ≤ ENNReal.ofReal (Real.sqrt (C / κ)) := by
  intro j hj hjs
  have hnorm := hmark j hj hjs
  have hnpos := (mul_pos hκ hr).trans_le hnorm
  have hne := norm_pos_iff.mp hnpos
  have hav : CPuzzleDef.PuzzlePieceDefined param Γ (T + j) 0 :=
    recurs_centralOrbitAvoids hΓ hrec _
  have h := lagHeight_le_sqrt hΓ hadm hj hne hav
  have hbase := (central_radius_antitone hΓ hrec (Nat.le_add_right T j)).trans hR
  have htop : lagHeight param Γ x k T j ≠ ⊤ :=
    fun he => hne ((lagHeight_eq_top_iff param Γ x k T j hadm hj).mp he)
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans (Real.sqrt_le_sqrt ?_)
  apply (div_le_div_iff₀ hnpos hκ).2
  calc
    CPuzzleDef.centralRadius param Γ (T + j) * κ ≤ (C * r) * κ :=
      mul_le_mul_of_nonneg_right hbase hκ.le
    _ = C * (κ * r) := by ring
    _ ≤ C * ‖CPuzzleDef.lagPoint param x k j‖ := by
      apply mul_le_mul_of_nonneg_left hnorm
      have hd := puzzlePiece_domain hΓ (recurs_centralOrbitAvoids hΓ hrec T)
      have hp := conformalRadius_pos (isRiemannComponent_of_domain hd.1.2.1 hd.2.1 hd.2.2
        (mem_connectedComponentIn (recurs_centralOrbitAvoids hΓ hrec T)))
      exact nonneg_of_mul_nonneg_left (hp.le.trans hR) hr

private theorem uniform_effective_avoidance {ι : Type} {l : Ultrafilter ι}
    {param : ℂ} {D : ι → Set ℂ} {r : ι → ℝ}
    (havoid : ∀ t : ι → ℕ,
      (∃ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ENNReal.ofReal (δ * r i) ≤ Exp.b param (t i)) →
      ∀ᶠ i in l.toFilter, ∀ j ≤ t i, Exp.a param j ∉ D i) :
    ∀ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ t : ℕ,
      ENNReal.ofReal (δ * r i) ≤ Exp.b param t → ∀ j ≤ t, Exp.a param j ∉ D i := by
  classical
  intro δ hδ
  by_contra hn
  have hb : ∀ᶠ i in l.toFilter, ∃ t, ENNReal.ofReal (δ * r i) ≤ Exp.b param t ∧
      ∃ j ≤ t, Exp.a param j ∈ D i := by
    simpa only [not_forall, not_imp, not_not, exists_prop] using
      (Ultrafilter.eventually_not.mpr hn)
  let t (i : ι) : ℕ := if h : ∃ t, ENNReal.ofReal (δ * r i) ≤ Exp.b param t ∧
      ∃ j ≤ t, Exp.a param j ∈ D i then h.choose else 0
  have ht : ∀ᶠ i in l.toFilter, ENNReal.ofReal (δ * r i) ≤ Exp.b param (t i) ∧
      ∃ j ≤ t i, Exp.a param j ∈ D i := by
    filter_upwards [hb] with i hi
    simpa only [t, dite_eq_left hi] using hi.choose_spec
  obtain ⟨i, hi, j, hj, hmem⟩ := ((havoid t ⟨δ, hδ, ht.mono fun _ hi => hi.1⟩).and
    (ht.mono fun _ hi => hi.2)).exists
  exact hi j hj hmem


open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private disk_distance_lt_real_iff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem entry_ball_open {D : Set ℂ} {z : ℂ}
    (hD : IsOpen D) (hs : IsSimplyConnected D) (hp : D ≠ univ) (hz : z ∈ D) (K : ℝ) :
    IsOpen (Geometry.hyperbolicBall D z (ENNReal.ofReal K)) := by
  obtain ⟨_, hpair, hφ, _⟩ :=
    normalized_riemann_pair (isRiemannComponent_of_domain hD hs hp hz)
  let φ := (Geometry.normalizedRiemannPair D z).1
  let ψ := (Geometry.normalizedRiemannPair D z).2
  have hcover : PointedDiskCover planeCharts (connectedComponentIn D z) z φ :=
    ⟨plane_cover_of_pair hpair, hφ⟩
  rw [hyperbolicBall_image hD hcover]
  have hB : Geometry.hyperbolicBall unitDisk 0 (ENNReal.ofReal K) =
      disk 0 (Real.tanh (K / 2)) := by
    ext w
    exact disk_distance_lt_real_iff.trans mem_ball_zero_iff.symm
  rw [hB]
  have hsub : disk 0 (Real.tanh (K / 2)) ⊆ unitDisk := fun _ hw =>
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw).trans (Real.tanh_lt_one _))
  have heq : φ '' disk 0 (Real.tanh (K / 2)) =
      connectedComponentIn D z ∩ ψ ⁻¹' disk 0 (Real.tanh (K / 2)) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hpair.2.2.1 (hsub hv), ?_⟩
      change ψ (φ v) ∈ disk 0 (Real.tanh (K / 2))
      change (Geometry.normalizedRiemannPair D z).2 ((Geometry.normalizedRiemannPair D z).1 v) ∈ _
      rwa [hpair.2.2.2.2.1 (hsub hv)]
    · rintro ⟨hw, hv⟩
      exact ⟨ψ w, hv, hpair.2.2.2.2.2 hw⟩
  rw [heq]
  exact (show ContinuousOn ψ (connectedComponentIn D z) from fun _ hw =>
    (hpair.2.1.2 _ hw).continuousAt.continuousWithinAt).isOpen_inter_preimage
      hpair.2.1.1 Metric.isOpen_ball

private theorem exclude_width_drop {U : Specs.YeChenExp.Limits.FreeUltrafilter}
    {c : ℂ} {Γ : Set ℂ} {x z : ℕ → ℂ} {k T : ℕ → ℕ} {e : ℕ → ℝ} {D : ℕ → Set ℂ}
    (hout : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      z n = CPuzzleDef.lagPoint c (x n) (k n) 0 ∧
      ∀ j < k n, ((Exp.f c)^[j]) (x n) ∉ D n)
    (hquarter : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U, 0 < e n ∧
      Base.disk (z n) (e n / 4) ⊆ D n) :
    ¬ ∃ t, IsWidthDropReturn U c Γ false x k T e t := by
  rintro ⟨t, ht⟩
  let : NeBot (Specs.YeChenExp.Limits.freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  have hnear := ht.2.2.2.1.bound (show (0 : ℝ) < 1/8 by norm_num)
  obtain ⟨n, hn, hq, hl, hdist⟩ := (hout.and (hquarter.and (ht.2.1.and hnear))).exists
  have hIn : CPuzzleDef.lagPoint c (x n) (k n) (t n) ∈ D n := by
    apply hq.2
    change dist (CPuzzleDef.lagPoint c (x n) (k n) (t n)) (z n) < e n / 4
    rw [dist_eq_norm, hn.1]
    change ‖CPuzzleDef.lagPoint c (x n) (k n) (t n) - CPuzzleDef.lagPoint c (x n) (k n) 0‖ ≤
      (1/8 : ℝ) * ‖e n‖ at hdist
    rw [Real.norm_eq_abs, abs_of_pos hq.1] at hdist
    linarith
  exact hn.2 (k n - t n) (by omega) hIn

private structure EntryGeometry (c : ℂ) (Γ D : Set ℂ) (r c₀ κ C R : ℝ)
    (x z : ℂ) (k T : ℕ) : Prop where
  scale_pos : 0 < r
  isOpen : IsOpen D
  simplyConnected : IsSimplyConnected D
  proper : D ≠ univ
  firstEntry : IsFirstLiftEntry c D r c₀ x k z
  admissible : PuzzleAdmissible c Γ x k T
  disk_subset : D ⊆ CPuzzleDef.lagPiece c Γ x k T 0
  centralRadius_le : CPuzzleDef.centralRadius c Γ T ≤ C * r
  marks_lower : ∀ j ≤ k, j < k ∨ j = 0 → κ * r ≤ ‖CPuzzleDef.lagPoint c x k j‖
  radius_pos : 0 < Geometry.conformalRadius D z
  radius_le : Geometry.conformalRadius D z ≤ R
  quarter_subset : Base.disk z (Geometry.conformalRadius D z / 4) ⊆ D

/-- Apply the sequence corollary to a sequence selected from a failed eventual
assertion. Each fixed singular-orbit cutoff is enforced at an ordinary tail. -/
private theorem continue_first_entries {ι : Type} {l : Ultrafilter ι}
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {D : ι → Set ℂ}
    {r : ι → ℝ} {x z : ι → ℂ} {k T : ι → ℕ} {c₀ κ C R : ℝ}
    (hM : Specs.YeChenExp.MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ)
    (hr0 : Tendsto r l.toFilter (𝓝 0)) (hκ : 0 < κ) (hR : 0 < R)
    (hgeom : ∀ᶠ i in l.toFilter, EntryGeometry c Γ (D i) (r i) c₀ κ C R
      (x i) (z i) (k i) (T i))
    (havoid : ∀ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ t : ℕ,
      ENNReal.ofReal (δ * r i) ≤ Exp.b c t → ∀ j ≤ t, Exp.a c j ∉ D i)
    (hcontinue : continuation_on_hyperbolic_balls_type) :
    FirstEntryContinuation l c D x z k := by
  classical
  intro K
  by_cases hK : 0 < K
  swap
  · apply Eventually.of_forall
    intro i
    have he : Geometry.hyperbolicBall (D i) (z i) (ENNReal.ofReal K) = ∅ := by
      rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hK)]
      ext w
      simp [Geometry.hyperbolicBall]
    let J : ℂ → ℂ := fun _ => x i
    exact ⟨J, rfl, by rw [he]; exact ⟨⟨isOpen_empty, by simp⟩, by simp⟩,
      by rw [he]; simp⟩
  by_contra hbad
  have hFail := Ultrafilter.eventually_not.mpr hbad
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have δpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hPick (n : ℕ) :
      ∃ i, (¬ ∃ J, IsMarkedInverse c (k i) (Geometry.hyperbolicBall (D i) (z i)
          (ENNReal.ofReal K)) (z i) (x i) J) ∧
        EntryGeometry c Γ (D i) (r i) c₀ κ C R (x i) (z i) (k i) (T i) ∧
        r i < δ n ∧ ∀ t : ℕ,
          ENNReal.ofReal (δ n * r i) ≤ Exp.b c t → ∀ j ≤ t, Exp.a c j ∉ D i := by
    exact (hFail.and (hgeom.and ((hr0.eventually_lt_const (δpos n)).and
      (havoid (δ n) (δpos n))))).exists
  choose sel hsel using hPick
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let W : Specs.YeChenExp.Limits.FreeUltrafilter := ⟨U, hU⟩
  let s := r ∘ sel
  let fU := Specs.YeChenExp.Limits.freeFilter W
  let : NeBot (Specs.YeChenExp.Limits.freeFilter W) := inferInstanceAs (NeBot U.toFilter)
  let xx := x ∘ sel
  let zz := z ∘ sel
  let V := D ∘ sel
  let q := k ∘ sel
  let m := T ∘ sel
  let e := fun n => Geometry.conformalRadius (V n) (zz n)
  have hh (n : ℕ) := (hsel n).2.1
  have hz (n : ℕ) : zz n = CPuzzleDef.lagPoint c (xx n) (q n) 0 := by
    simpa [zz, xx, q, CPuzzleDef.lagPoint] using (hh n).firstEntry.1
  have hq (n : ℕ) : 1 ≤ q n := by
    by_contra hn
    have hzq : k (sel n) = 0 := by change ¬ 1 ≤ k (sel n) at hn; omega
    have hj := (hh n).firstEntry
    apply (hsel n).1
    refine ⟨id, by simpa [hzq] using hj.1, ?_, ?_⟩
    · exact ⟨⟨entry_ball_open (hh n).isOpen (hh n).simplyConnected (hh n).proper hj.2.1 K,
        fun _ _ => differentiableAt_id⟩, injOn_id _⟩
    · intro w hw
      simp [hzq]
  have hδvan : ∀ ε > 0, ∀ᶠ n in fU, δ n ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    apply hU
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    apply le_trans _ hN.le
    dsimp [δ]
    gcongr
  have hs : Specs.YeChenExp.Scales.IsScale W s := by
    refine ⟨fun n => (hh n).scale_pos, Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    filter_upwards [hδvan ε hε] with n hn
    change dist (r (sel n)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh n).scale_pos]
    exact (hsel n).2.2.1.trans_le hn
  let B := Real.sqrt (C / κ)
  have hheight (n j : ℕ) (hj : j ≤ q n) (hj' : j < q n ∨ j = 0) :
      lagHeight c Γ (xx n) (q n) (m n) j ≤ ENNReal.ofReal B := by
    exact bounded_entry_heights hΓ hM.2 (hh n).admissible (hh n).scale_pos hκ
      (hh n).centralRadius_le (hh n).marks_lower j hj hj'
  have hD :
      ∀ᶠ n in fU, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧
        CPuzzleDef.lagPoint c (xx n) (q n) 0 ∈ V n ∧ V n ⊆ CPuzzleDef.lagPiece c Γ (xx n) (q n) (m n) 0 :=
    Eventually.of_forall fun n => ⟨(hh n).isOpen, (hh n).simplyConnected,
      hz n ▸ (hh n).firstEntry.2.1, (hh n).disk_subset⟩
  have hInv (i : ℕ → ℕ) (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c W s)
      (hik : ∀ᶠ n in fU, 1 ≤ i n ∧ i n ≤ q n) :
      ∀ᶠ n in fU, ∃ J, IsMarkedInverse c (i n) (V n)
        (CPuzzleDef.lagPoint c (xx n) (q n) 0) (CPuzzleDef.lagPoint c (xx n) (q n) (i n)) J := by
    obtain ⟨η, hη, hEff⟩ := hi
    filter_upwards [hEff, hδvan η hη, hik] with n heff hδη hiq
    have hcut := (hsel n).2.2.2 (i n) ((ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hδη (hh n).scale_pos.le)).trans heff)
    have hdom : D12Complex.IsDomain (V n) :=
      ⟨⟨zz n, (hh n).firstEntry.2.1⟩, (hh n).isOpen,
        (hh n).simplyConnected.isPathConnected.isConnected.isPreconnected⟩
    have horbit : (Exp.f c)^[i n] (CPuzzleDef.lagPoint c (xx n) (q n) (i n)) =
        CPuzzleDef.lagPoint c (xx n) (q n) 0 := by
      simp only [CPuzzleDef.lagPoint, ← iterate_add_apply, Nat.add_sub_of_le hiq.2, Nat.sub_zero]
    obtain ⟨J, hJ, _⟩ := MarkedLog.exists_markedInverseBranch hΓ.1 hdom (hh n).simplyConnected
      (fun j hj => hcut j hj.le) (hz n ▸ (hh n).firstEntry.2.1) horbit
    exact ⟨J, hJ.2⟩
  have hNo := exclude_width_drop (U := W) (Γ := Γ) (T := m) (e := e) (D := V)
    (Eventually.of_forall fun n => ⟨hz n, fun j hj => ((hh n).firstEntry.2.2 j hj).1⟩)
    (Eventually.of_forall fun n => ⟨(hh n).radius_pos,
      (hh n).quarter_subset⟩)
  have hresult := hcontinue c μ Γ W s e xx q m false V hM hΓ hs
    (Eventually.of_forall fun n => ⟨hq n, (hh n).admissible⟩) B κ R
    (Real.sqrt_nonneg _) hκ hR (Eventually.of_forall fun n => ⟨
      fun j hj => hheight n j (Finset.mem_Ico.mp hj).2.le (Or.inl (Finset.mem_Ico.mp hj).2),
      fun j hj => (hh n).marks_lower j (Finset.mem_Ico.mp hj).2.le
        (Or.inl (Finset.mem_Ico.mp hj).2)⟩) hD
    (Eventually.of_forall fun n => ⟨hheight n 0 (Nat.zero_le _) (Or.inr rfl),
      by change e n = Geometry.conformalRadius (V n) (CPuzzleDef.lagPoint c (xx n) (q n) 0)
         rw [← hz n],
      (hh n).radius_le⟩)
    hInv hNo K hK
  obtain ⟨n, J, hJ⟩ := hresult.exists
  exact (hsel n).1 ⟨J, by
    change IsMarkedInverse c (q n) (Geometry.hyperbolicBall (V n)
      (CPuzzleDef.lagPoint c (xx n) (q n) 0) (ENNReal.ofReal K))
      (CPuzzleDef.lagPoint c (xx n) (q n) 0) (CPuzzleDef.lagPoint c (xx n) (q n) (q n)) J at hJ
    rw [← hz n] at hJ
    simpa only [xx, V, q, zz, comp_apply, CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using hJ⟩


open Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef Specs.YeChenExp.CAnnulus
open Specs.YeChenExp.CNesting Specs.YeChenExp.JordanSides
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private height_cells_finite baseHeight_strictMono sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusBaseHeight_full from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem inner_disk_subset_of_trace {H H' X X' : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {Ψ : ℝ → AddCircle H' → ℂ}
    (hH : 0 < H') {d : RegularJordanLoop}
    (hd : ∀ t : ℝ, d.curve (t : ParameterCircle) = Ψ X' (↑(H' * t)))
    (htrace : range (Φ X) ⊆ annulusInnerDisk Ψ X') :
    annulusInnerDisk Φ X ⊆ annulusInnerDisk Ψ X' := by
  obtain ⟨_, E, hE⟩ := section_sides hH hd
  have hcl : closure E = (annulusInnerDisk Ψ X')ᶜ := by
    rw [closure_eq_self_union_frontier, hE.frontier_outside]
    ext w
    have hu : w ∈ annulusInnerDisk Ψ X' ∪ E ↔ w ∉ d.trace := by
      rw [hE.union_eq]
      rfl
    have hdis : w ∈ annulusInnerDisk Ψ X' → w ∉ E := fun hw => Set.disjoint_left.mp hE.disjoint hw
    change (w ∈ E ∨ w ∈ d.trace) ↔ w ∉ annulusInnerDisk Ψ X'
    change (w ∈ annulusInnerDisk Ψ X' ∨ w ∈ E) ↔ w ∉ d.trace at hu
    tauto
  intro w hw
  by_contra hw'
  have hwE : w ∈ closure E := hcl.symm ▸ hw'
  have hsub := hE.connected_outside.isPreconnected.closure.subset_connectedComponentIn hwE
    ((show closure E ⊆ (range (Φ X))ᶜ from hcl.symm ▸ compl_subset_compl.mpr htrace))
  exact hE.unbounded_outside (hw.2.subset (subset_closure.trans hsub))

private theorem section_slice {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ} {a b X : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (y : AddCircle (returnHeight p q a b)) :
    ∃ (j : ℤ) (v : ℝ), v ∈ Icc 0 (annulusSliceHeight p q a b j) ∧
      annulusPhi f chart U V p q a b X y =
        annulusIterateChart f chart p q j (annulusSliceCoordinate f chart U V p q a b j X v) := by
  obtain ⟨hH, hc⟩ := height_cells_finite hp hq ha hb
  obtain ⟨j, v, hj, hv, rfl⟩ := hc y
  have hs := annulusBaseHeight_succ p q a b (j : ℤ)
  let Y := annulusBaseHeight p q a b j + v
  have hY : Y ∈ Ico (annulusBaseHeight p q a b j) (annulusBaseHeight p q a b ((j : ℤ)+1)) :=
    ⟨by dsimp [Y]; linarith [hv.1], by dsimp [Y]; linarith [hv.2]⟩
  have hmono := (baseHeight_strictMono (p := p) (q := q) ha hb).monotone
  have hbot : 0 ≤ annulusBaseHeight p q a b (j : ℤ) := by
    simpa only [annulusBaseHeight_zero] using hmono (show (0 : ℤ) ≤ j by positivity)
  have htop : annulusBaseHeight p q a b ((j : ℤ) + 1) ≤ returnHeight p q a b := by
    rw [← annulusBaseHeight_full hp hq a b]
    exact hmono (by exact_mod_cast (Nat.succ_le_of_lt hj))
  refine ⟨j, v, Ico_subset_Icc_self hv, ?_⟩
  rw [annulusPhi_on_slice ha hb hH hj ⟨hbot.trans hY.1, hY.2.trans_le htop⟩ hY]
  rw [show Y - annulusBaseHeight p q a b j = v by dsimp [Y]; ring]
  rfl

private theorem slice_in_rectangle {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q : ℕ} {a b X ε v : ℝ} {j : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hε1 : ε ≤ 1)
    (hv : v ∈ Icc 0 (annulusSliceHeight p q a b j))
    (hp : dist (returnMap f chart U p X) ((X : ℂ) + (a : ℂ) * Complex.I) < ε)
    (hq : dist (annulusBackwardReturn f chart U V q X) ((X : ℂ) + (b : ℂ) * Complex.I) < ε) :
    annulusSliceCoordinate f chart U V p q a b j X v ∈
      returnRectangle (X - ε) (X + ε) (-(max a b + 1)) (max a b + 1) := by
  let E := annulusSliceHeight p q a b j
  let F := annulusTransition f chart U V p q j X
  let Z := annulusSliceCoordinate f chart U V p q a b j X v
  have hE := sliceHeight_bounds p q a b j
  have hEpos : 0 < E := (lt_min ha hb).trans_le hE.1
  have hF : ‖F - ((X : ℂ) + (E : ℂ) * Complex.I)‖ < ε := by
    rw [← dist_eq_norm_sub]
    change dist (Specs.YeChenExp.CAnnulusDef.annulusTransition f chart U V p q j ↑X)
      (↑X + ↑(Specs.YeChenExp.CAnnulusDef.annulusSliceHeight p q a b j) * Complex.I) < ε
    unfold Specs.YeChenExp.CAnnulusDef.annulusTransition Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    split_ifs <;> assumption
  have heq : Z - ((X : ℂ) + (v : ℂ) * Complex.I) =
      ((v / E : ℝ) : ℂ) * (F - ((X : ℂ) + (E : ℂ) * Complex.I)) := by
    change ((X : ℂ) + ((v / E : ℝ) : ℂ) * (F - (X : ℂ))) -
      ((X : ℂ) + (v : ℂ) * Complex.I) = _
    have hmul : ((v / E : ℝ) : ℂ) * (E : ℂ) = (v : ℂ) := by
      exact_mod_cast div_mul_cancel₀ v hEpos.ne'
    linear_combination Complex.I * hmul
  have hn : ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε := by
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hv.1 hEpos.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hEpos).2 hv.2)).trans_lt hF
  have hre := (Complex.abs_re_le_norm (Z - ((X : ℂ) + (v : ℂ) * Complex.I))).trans_lt hn
  have him := (Complex.abs_im_le_norm (Z - ((X : ℂ) + (v : ℂ) * Complex.I))).trans_lt hn
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  exact ⟨⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩,
    by linarith [(abs_lt.mp him).1, hv.1, ha, le_max_left a b],
    by linarith [(abs_lt.mp him).2, hv.2, hE.2]⟩

private theorem lift_disk_omits_translate {ι : Type} {l : Ultrafilter ι}
    {param : ℂ} {μ : ℂ → ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ}
    {p q : ι → ℕ} {a b α γ X σ : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    ∀ᶠ i in l.toFilter, ∀ z ∈ liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X,
      z + (2 * Real.pi : ℝ) * Complex.I ∉ liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X := by
  obtain ⟨hstanding, _, _, hret, hI, _, hX, _, _, _, hfp, hbq, _⟩ := h
  have hXmem := hI.2 hX
  obtain ⟨η, hη, hηI⟩ := Metric.isOpen_iff.mp hret.2.2.1 X hXmem
  let ε := min (η / 8) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right ..
  let L := X - 4 * ε
  let G := X + 4 * ε
  have hLG : IsAnnulusInterval I L G := by
    refine ⟨by dsimp [L, G]; linarith, fun y hy => hηI ?_⟩
    have hle : ε ≤ η / 8 := min_le_left ..
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨U', V', σ', hσ', hn, hc, _, _⟩ := annulus hret hLG
  let X' := X - σ' * (3 * ε)
  have hX' : X' ∈ Ioo L G := by
    rcases hσ' with hs | hs <;> dsimp [X', L, G] <;> rw [hs] <;>
      exact ⟨by linarith, by linarith⟩
  have hA : L < X - ε := by dsimp [L]; linarith
  have hB : X + ε < G := by dsimp [G]; linarith
  have hAB : X - ε ≤ X + ε := by linarith
  have hfp' := Metric.tendstoUniformlyOn_iff.mp hfp ε hε
  have hbq' := Metric.tendstoUniformlyOn_iff.mp hbq ε hε
  filter_upwards [hret.2.2.2.2.2.2.2.1, hn 1 zero_lt_one,
    hc L G Subset.rfl X' hX' 1 zero_lt_one (X - ε) (X + ε) hA hAB hB
      (max a b + 1) (by have := hret.2.2.2.2.2.1; positivity) ε hε,
    hfp', hbq'] with i hi hiN hiC hip hiq
  let f := Exp.f param
  let T := returnTime (p i) (q i)
  let Φ := annulusPhi f (chart i) U V (p i) (q i) a b
  let Ψ := annulusPhi f (chart i) (U' i) (V' i) (p i) (q i) a b
  have ha := hret.2.2.2.2.2.1
  have hb := hret.2.2.2.2.2.2.1
  have htime₀ : ((0 : ℕ) : ℝ) ≤ 1 * returnTime (p i) (q i) := by
    simpa only [Nat.cast_zero, one_mul] using (Nat.cast_nonneg (α := ℝ) (returnTime (p i) (q i)))
  have hN₀ := hiN 0 htime₀
  obtain ⟨d, hd⟩ := hN₀.2.1 X' (Ioo_subset_Icc_self hX')
  -- Compact slice coordinates put the original boundary inside an outward
  -- section of the auxiliary annulus, regardless of its return neighborhoods.
  have htrace : range (Φ X) ⊆ annulusInnerDisk Ψ X' := by
    rintro w ⟨y, rfl⟩
    obtain ⟨j, v, hv, hsl⟩ := section_slice hi.1 hi.2 ha hb y
    change Φ X y = _ at hsl
    rw [hsl]
    have hz := slice_in_rectangle ha hb hε1 hv
      (by simpa only [dist_comm] using hip X ⟨X, hX, rfl⟩)
      (by simpa only [dist_comm] using hiq X ⟨X, hX, rfl⟩)
    let Z := annulusSliceCoordinate f (chart i) U V (p i) (q i) a b j X v
    have hin := (hiC 0 htime₀ j).2.2 Z hz
    have hmargin : ε ≤ σ' * (Z.re - X') := by
      rcases hσ' with hs | hs
      · have hh := hz.1.1
        change X - ε ≤ Z.re at hh
        dsimp [X']; rw [hs]
        linarith
      · have hh := hz.1.2
        change Z.re ≤ X + ε at hh
        dsimp [X']; rw [hs]
        linarith
    simpa only [iterate_zero, id_eq, image_id] using hin hmargin
  have hsub : annulusInnerDisk Φ X ⊆ annulusInnerDisk Ψ X' :=
    inner_disk_subset_of_trace (period_positive hi.1 hi.2 ha hb)
      (by simpa only [iterate_zero, id_eq] using hd) htrace
  have hInject := ((hiN 1 (by
    have hT : 1 ≤ T := by change 1 ≤ p i + q i; omega
    simpa only [one_mul, Nat.cast_one] using (show (1 : ℝ) ≤ T by exact_mod_cast hT))).2.2.1
    X' (Ioo_subset_Icc_self hX')).1.injOn
  intro z hz hz'
  let τ : ℂ := (2 * Real.pi : ℝ) * Complex.I
  have hτ : τ ≠ 0 := mul_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero))
    Complex.I_ne_zero
  have heq : (f^[1]) (z + τ) = (f^[1]) z := by
    simp only [iterate_one]
    exact (f_eq_iff hstanding.1 _ _).2 ⟨1, by simp [τ, mul_assoc]⟩
  exact hτ (add_left_cancel ((hInject (subset_closure (hsub hz')) (subset_closure (hsub hz)) heq).trans
    (add_zero z).symm))

private theorem first_entry_from_annulus {ι : Type} {l : Ultrafilter ι}
    {param : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ} {r : ι → ℝ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q k cutoff : ι → ℕ} {a b α γ X σ c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (hA : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ)
    (hΓ : PuzzleBoundary param Γ) (hrec : Exp.Recurs param)
    (hLocation : Specs.YeChenExp.L211.InnerDiskLocation l param Γ r chart p q U V a b X)
    (hLower : Specs.YeChenExp.LChartLower.InitialIterateBounds l param Γ r
      (returnStrip I) chart p q cutoff U V a b X)
    (hcontinue : continuation_on_hyperbolic_balls_type) :
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    FirstLiftEntryData l param μ E D r c₀ x z k → FirstEntryContinuation l param D x z k := by
  intro D hentry
  have htranslate := lift_disk_omits_translate hA
  obtain ⟨hstanding, hr, hr0, _, _, _, _, _, _, _, _, _, hcoord⟩ := hA
  obtain ⟨hloc, ⟨C, _, hR⟩, hav⟩ := hLocation
  obtain ⟨_, _, ε, hε, hεD⟩ := hLower
  obtain ⟨_, hc₀, hentry⟩ := hentry
  let κ := min ε c₀
  have hκ : 0 < κ := lt_min hε hc₀
  apply continue_first_entries (T := fun i => returnTime (p i) (q i)) (c₀ := c₀) (C := C)
    ⟨hstanding, hrec⟩ hΓ hr0 hκ (show 0 < 8 * Real.pi by positivity) _
    (uniform_effective_avoidance hav) hcontinue
  filter_upwards [hr, hcoord, hloc, hR, hεD, hentry, htranslate]
    with i hri hci hli hRi hεi hei htranslate
  obtain ⟨w, hwdef, hw⟩ := hli
  obtain ⟨_, hez, hzD, hep⟩ := hei
  have hzi := hw hzD
  have hlag : CPuzzleDef.lagPoint param (x i) (k i) 0 = z i := by
    simpa [CPuzzleDef.lagPoint] using hez.symm
  have hwz : CPuzzleDef.puzzlePiece param Γ (returnTime (p i) (q i)) w =
      CPuzzleDef.puzzlePiece param Γ (returnTime (p i) (q i)) (z i) := connectedComponentIn_eq hzi
  have hd0 : CPuzzleDef.PuzzlePieceDefined param Γ (returnTime (p i) (q i)) (z i) :=
    connectedComponentIn_subset _ _ hzi
  have hadm : PuzzleAdmissible param Γ (x i) (k i) (returnTime (p i) (q i)) :=
    (puzzleAdmissible_iff param Γ (x i) (k i) _).2 (by simpa [hlag, CPuzzleDef.PuzzlePieceDefined] using hd0)
  have hsubset : D i ⊆ CPuzzleDef.lagPiece param Γ (x i) (k i) (returnTime (p i) (q i)) 0 := by
    simpa [CPuzzleDef.lagPiece, hlag, ← hwz] using hw
  obtain ⟨ho, hs, hproper, hρpos, hquarter⟩ :=
    disk_geometry hci.2.2.2.2.2.2.1 hci.2.2.2.2.2.1 hzD
  have hρ : Geometry.conformalRadius (D i) (z i) ≤ 8 * Real.pi := by
    by_contra! hn
    apply htranslate (z i) hzD
    apply hquarter
    change dist (z i + (2 * Real.pi : ℝ) * Complex.I) (z i) < _
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  refine ⟨hri, ho, hs, hproper, ⟨hez, hzD, hep⟩, hadm, hsubset, hRi.2, ?_, hρpos, hρ, hquarter⟩
  intro j hj hj'
  by_cases hzero : j = 0
  · subst j
    rw [hlag]
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) hri.le).trans
      (by simpa using hεi (z i) hzD 0 (Nat.zero_le (cutoff i)))
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) hri.le).trans
      (hep (k i - j) (by omega)).2

private theorem recurs_of_small_cutoffs {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {r : ι → ℝ} {T : ι → ℕ}
    (hr : ∀ᶠ i in l.toFilter, 0 < r i)
    (hr0 : Tendsto r l.toFilter (𝓝 0))
    (hb : Tendsto (fun i => Exp.b param (T i) / ENNReal.ofReal (r i)) l.toFilter (𝓝 0)) :
    Exp.Recurs param := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hsm : ∀ᶠ i in l.toFilter, ENNReal.ofReal (r i) ≤ δ := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr0
    exact (h.eventually_lt_const (by simpa using hδ)).mono fun _ hi => hi.le
  have hb' := hb.eventually_lt_const (show (0 : ℝ≥0∞) < 1 by norm_num)
  obtain ⟨i, hi, hsmall, hratio⟩ := (hr.and (hsm.and hb')).exists
  have hi' : ENNReal.ofReal (r i) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hi)
  have hle : Exp.b param (T i) ≤ ENNReal.ofReal (r i) := by
    calc
      Exp.b param (T i) = (Exp.b param (T i) / ENNReal.ofReal (r i)) *
          ENNReal.ofReal (r i) := (ENNReal.div_mul_cancel hi' ENNReal.ofReal_ne_top).symm
      _ ≤ 1 * ENNReal.ofReal (r i) := mul_le_mul_of_nonneg_right hratio.le zero_le
      _ = _ := one_mul _
  exact eventually_atTop.mpr ⟨T i, fun n hn => (b_antitone param hn).trans (hle.trans hsmall)⟩

theorem parabolic_first_entry_continuation_conditional
    (hLoc : Specs.YeChenExp.L211.parabolic_innerDisk_location_type.{0})
    (hLow : Specs.YeChenExp.LChartLower.parabolic_initial_iterate_bounds_type.{0})
    (hInv : continuation_on_hyperbolic_balls_type) :
    parabolic_first_entry_continuation_type := by
  intro ι l param μ Γ E r chart p q d k mark P Pinv a b α γ X c₀ U V c x z φ ψ
    hsetup hΓ
  have hrec : Exp.Recurs param := by
    obtain ⟨e, W, _, hW⟩ := hsetup.2
    exact hW.1.1.2
  exact first_entry_from_annulus hsetup.1 hΓ hrec (hLoc hsetup hΓ) (hLow hsetup hΓ) hInv

theorem affine_first_entry_continuation_conditional
    (hLoc : Specs.YeChenExp.L211.affine_innerDisk_location_type.{0})
    (hLow : Specs.YeChenExp.LChartLower.affine_initial_iterate_bounds_type.{0})
    (hInv : continuation_on_hyperbolic_balls_type) :
    affine_first_entry_continuation_type := by
  intro ι l param μ Γ E r chart p q k ζ ξ Z₀ s a b α γ X σ c₀ U V c x z φ ψ hsetup hΓ
  have hrec : Exp.Recurs param :=
    recurs_of_small_cutoffs hsetup.1.2.1 hsetup.1.2.2.1 hsetup.2.2.2.2.1
  exact first_entry_from_annulus hsetup.1 hΓ hrec (hLoc hsetup hΓ) (hLow hsetup hΓ) hInv

end YeChenExp

theorem YeChenExp.affine_first_entry_continuation :
    Specs.YeChenExp.L212.affine_first_entry_continuation_type :=
  YeChenExp.affine_first_entry_continuation_conditional
    YeChenExp.affine_innerDisk_location YeChenExp.affine_initial_iterate_bounds
    YeChenExp.continuation_on_hyperbolic_balls

theorem YeChenExp.parabolic_first_entry_continuation :
    Specs.YeChenExp.L212.parabolic_first_entry_continuation_type :=
  YeChenExp.parabolic_first_entry_continuation_conditional
    YeChenExp.parabolic_innerDisk_location YeChenExp.parabolic_initial_iterate_bounds
    YeChenExp.continuation_on_hyperbolic_balls
