import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamPeriodic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClNeutral
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClNoescape
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClReturnauto
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDeckquot
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology

namespace YeChenII

open private fatou_iterate_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClReturnauto
open private pointwise_at from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "fatouComponent" => DynSpec.fatouComponent
local notation "returnMultiplier" => CyclesSpec.returnMultiplier

private theorem iterate_fatouComponent_image {d : ℕ} (f : Rat d) {a : S}
    (ha : a ∈ fatouSet f) (j : ℕ) :
    ratIterate f j '' fatouComponent f a = fatouComponent f (ratIterate f j a) := by
  induction j with
  | zero => exact image_id _
  | succ j ih =>
    have haj : ratIterate f j a ∈ fatouSet f := by
      change a ∈ ratIterate f j ⁻¹' DynSpec.fatouSet f
      have hpre : ratIterate f j ⁻¹' DynSpec.fatouSet f = DynSpec.fatouSet f :=
        fatou_iterate_preimage f j
      rwa [hpre]
    obtain ⟨⟨hm, _⟩, hs⟩ := fatouComponent_proper f haj
    change (f.val^[j + 1]) '' fatouComponent f a =
      fatouComponent f (f.val^[j + 1] a)
    rw [iterate_succ', image_comp]
    change f.val '' (ratIterate f j '' fatouComponent f a) = _
    rw [ih]
    exact hs.image_eq_of_mapsTo hm

private theorem attracting_fatou_cycle {d : ℕ} {f : Rat d} {U : Set S} {m : ℕ}
    (hU : ClRotationSpec.HasExactFatouPeriod f U m)
    {a : S} (ha : a ∈ U) {p : ℕ} (hp : HasExactPeriod f a p)
    (hatt : ‖returnMultiplier f a p‖ < 1) :
    ∃ (b : S) (C : Cycle f),
      HasExactPeriod f b m ∧ C.val = forwardOrbit f b ∧ b ∈ U ∧
      ∀ j < m, let Uj := ratIterate f j '' U
        Uj ∈ immediateBasinComponents C ∧ Uj ∩ C.val = {ratIterate f j b} := by
  obtain ⟨⟨x, _, hxU⟩, hm, hret, hleast⟩ := hU
  have hax : a ∈ fatouComponent f x := hxU ▸ ha
  have hUa : U = fatouComponent f a := hxU.trans (connectedComponentIn_eq hax)
  let C := CyclesSpec.cycleOf f a ⟨p, hp⟩
  have hperiod : IsPeriodicPt f.val p a := hp.2.1
  have haC : a ∈ C.val := ⟨0, rfl⟩
  have hCatt : IsAttractingCycle C := by
    change ‖CyclesSpec.cycleMultiplier C‖ < 1
    rwa [← multiplier_cycle C haC hp]
  obtain ⟨hCb, _, hbF, _⟩ := attracting_basin C hCatt
  have haF := hbF (hCb haC)
  have hphase (j : ℕ) : ratIterate f j a ∈ C.val := ⟨j, rfl⟩
  have hpj (j : ℕ) : HasExactPeriod f (ratIterate f j a) p := by
    refine ⟨hp.1, hperiod.apply_iterate j, fun k hk hkp he => hp.2.2 k hk hkp ?_⟩
    exact isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate
      (mk_mem_periodicPts hp.1 hperiod) (n := j) he
  have hcycle (j : ℕ) : CyclesSpec.cycleOf f (ratIterate f j a) ⟨p, hpj j⟩ = C := by
    apply Subtype.ext
    change range (fun i : ℕ => f.val^[i] (f.val^[j] a)) =
      range (fun i : ℕ => f.val^[i] a)
    have hback : f.val^[p - j % p] (f.val^[j] a) = a := by
      rw [← hperiod.iterate_mod_apply j, ← iterate_add_apply,
        Nat.sub_add_cancel (Nat.mod_lt j hp.1).le]
      exact hp.2.1
    apply Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact ⟨i + j, iterate_add_apply f.val i j a⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨i + (p - j % p), by
        dsimp only
        rw [iterate_add_apply, hback]⟩
  have hconv (j : ℕ) := fatouComponent_attracting f (hpj j)
    (show ‖returnMultiplier f (ratIterate f j a) p‖ < 1 by
      rw [multiplier_cycle C (hphase j) (hpj j)]
      exact hCatt)
  have honly (j : ℕ) {b : S}
      (hb : b ∈ fatouComponent f (ratIterate f j a)) (hbC : b ∈ C.val) :
      b = ratIterate f j a := by
    obtain ⟨i, rfl⟩ := hbC
    have hlim := pointwise_at ((hconv j).2.1 0 (hpj j).1) hb
    have hconst : ∀ n : ℕ, ratIterate f (p * n + 0) (ratIterate f i a) =
        ratIterate f i a := fun n => (hperiod.apply_iterate i).mul_const n
    have hlim' : Tendsto (fun _ : ℕ => ratIterate f i a) atTop
        (𝓝 (ratIterate f 0 (ratIterate f j a))) := by
      simpa only [hconst] using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim'
  have hp_le : p ≤ m := by
    have hma : ratIterate f m a ∈ U := hret ▸ mem_image_of_mem _ ha
    have hfix : ratIterate f m a = a := honly 0 (hUa ▸ hma) (hphase m)
    exact le_of_not_gt fun h => hp.2.2 m hm h hfix
  have hpret : ratIterate f p '' U = U := by
    have hfix : ratIterate f p a = a := hp.2.1
    rw [hUa, iterate_fatouComponent_image f haF, hfix]
  have hmp : m = p := le_antisymm (le_of_not_gt fun h => hleast p hp.1 h hpret) hp_le
  refine ⟨a, C, hmp.symm ▸ hp, rfl, ha, ?_⟩
  intro j _
  let b := ratIterate f j a
  have hbC : b ∈ C.val := hphase j
  have hbj := hCb hbC
  rw [hUa, iterate_fatouComponent_image f haF]
  have hcomp : fatouComponent f b = connectedComponentIn (cycleBasin C) b := by
    apply Subset.antisymm
    · have hsub : fatouComponent f b ⊆ CyclesSpec.cycleBasin C := by
        simpa only [hcycle j] using (hconv j).2.2
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hconv j).1) hsub
    · exact connectedComponentIn_mono b hbF
  refine ⟨⟨hCatt, b, hbC, hbj, hcomp⟩, ?_⟩
  apply Subset.antisymm
  · intro y hy
    exact mem_singleton_iff.mpr (honly j hy.1 hy.2)
  · exact singleton_subset_iff.mpr ⟨mem_connectedComponentIn (hconv j).1, hbC⟩

private theorem locallyUniform_identity_joint {U : Set S} (hU : IsOpen U)
    {F : ℕ → S → S}
    (h : LimitSpec.TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U) F U id)
    {x : S} (hx : x ∈ U) :
    Tendsto (fun q : ℕ × S => F q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
  let := sphericalSpace
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hclose := h.2 (Metric.closedBall x r) Metric.isClosed_closedBall.isCompact
    hrU (ε / 2) (half_pos hε)
  have hball : Metric.ball x (min r (ε / 2)) ∈ 𝓝 x :=
    Metric.ball_mem_nhds _ (lt_min hr (half_pos hε))
  apply mem_of_superset (prod_mem_prod hclose hball)
  rintro ⟨n, y⟩ ⟨hn, hy⟩
  have hyr : dist y x < r := (lt_min_iff.mp (Metric.mem_ball.mp hy)).1
  have hyε : dist y x < ε / 2 := (lt_min_iff.mp (Metric.mem_ball.mp hy)).2
  have hd : dist (F n y) y < ε / 2 := by
    rw [sphericalSpace_dist]
    exact hn y (Metric.mem_closedBall.mpr hyr.le)
  change dist (F n y) x < ε
  exact (dist_triangle _ y _).trans_lt (by linarith)

theorem parameterBall_periodicFatou : ParamPeriodicSpec.parameterBall_periodicFatou_type := by
  intro d B t U m f hU
  by_cases hatt : ∃ a ∈ U, ∃ p : ℕ, HasExactPeriod f a p ∧ ‖returnMultiplier f a p‖ < 1
  · obtain ⟨a, ha, p, hp, hpatt⟩ := hatt
    exact Or.inl (attracting_fatou_cycle hU ha hp hpatt)
  right
  obtain ⟨⟨x, hx, rfl⟩, hm, hret, hleast⟩ := hU
  have hxU : x ∈ fatouComponent f x := mem_connectedComponentIn hx
  have hneutral (a : S) (k : ℕ) (hk : 0 < k) (hfix : ratIterate f k a = a) :
      ‖returnMultiplier f a k‖ ≠ 1 :=
    parameterBall_noNeutral B t k hk a hfix
  have hno (a : S) (ha : a ∈ fatouComponent f x) (k : ℕ)
      (hk : HasExactPeriod f a k) : ¬ ‖returnMultiplier f a k‖ < 1 :=
    fun h => hatt ⟨a, ha, k, hk, h⟩
  have hcomponent : fatouComponent f (ratIterate f m x) = fatouComponent f x :=
    (iterate_fatouComponent_image f hx m).symm.trans hret
  have hleastComponent (k : ℕ) (hk : 0 < k) (hkm : k < m) :
      fatouComponent f (ratIterate f k x) ≠ fatouComponent f x :=
    fun h => hleast k hk hkm ((iterate_fatouComponent_image f hx k).trans h)
  obtain ⟨a, ha, n, hn, hlim⟩ := periodicFatou_noEscape f B.degree_ge_two
    (fun a k hk => hneutral a k hk.1 hk.2.1) hx hm hret hleast hno x hxU
  have horbit : Tendsto (fun j => (ratIterate f m)^[n j] x) atTop (𝓝 a) := by
    simpa only [RatdefsSpec.ratIterate, iterate_mul] using hlim
  obtain ⟨⟨l, hl, hrec⟩, hG, hmap, K, hK, hKmap, hleft, hright⟩ :=
    periodicFatouReturnAutomorphism f B.degree_ge_two hx hm hcomponent hleastComponent
      (fun a ha p hp => le_of_not_gt (hno a ha p hp)) ⟨a, n, ha, hn, horbit⟩
  obtain ⟨q, _, hcover, _⟩ := fatouComponent_diskCover f B.degree_ge_two hx x hxU
  have hconn : IsPreconnected (fatouComponent f x) := isPreconnected_connectedComponentIn
  rw [hconn.connectedComponentIn hxU] at hcover
  exact ClDeckquot.recurrentFirstReturn_rotationAnnulus
    ⟨⟨x, hx, rfl⟩, hm, hret, hleast⟩ hcover ⟨hG, hK, hmap, hKmap, hleft, hright⟩
    hneutral hl (fun _ hy => locallyUniform_identity_joint hG.1 hrec hy)

end YeChenII
