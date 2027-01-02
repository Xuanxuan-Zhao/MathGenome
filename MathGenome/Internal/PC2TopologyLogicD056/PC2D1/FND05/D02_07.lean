import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ZeroToInterval
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.IntervalToZero
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniqueZero

namespace PC2D1.FND05.D02_07
open MetricNames RationalCodes Weihrauch Filter Topology
universe u

private theorem transfer {P Q : Problem} (r : Reducible P Q) :
    hasSelector Q → hasSelector P := by
  obtain ⟨K,H,h⟩ := r
  obtain ⟨hk,hh⟩ := Weihrauch.continuity h
  rintro ⟨S,hs,sol⟩
  have good := fun p hp => sol (K p) (h.2.2.1 p hp)
  refine ⟨fun p => H p (S (K p)), ?_, fun p hp => h.2.2.2 p hp _ (good p hp)⟩
  exact hh.comp (continuousOn_id.prodMk (hs.comp hk h.2.2.1))
    (fun p hp => ⟨hp,good p hp⟩)

private theorem delayed (x : UnitSeg) :
    ∃ p : ℕ → Name, Tendsto p atTop (𝓝 (fun _ => 0)) ∧
      ∀ n, NegativeName unitCenter (p n) (Set.Icc x x) := by
  classical
  let U := (Set.Icc x x)ᶜ
  let p : ℕ → Name := fun n t =>
    if n ≤ t ∧ basic unitCenter (t-n) ⊆ U then t-n+1 else 0
  refine ⟨p, tendsto_pi_nhds.mpr ?_, ?_⟩
  · intro i
    rw [nhds_discrete ℕ, tendsto_pure]
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [p, hn.not_ge]
  intro n y
  constructor
  · intro hy
    obtain ⟨k,hk,hs⟩ := D02_01.basic_inside centersTheorem.2.1
      (show IsOpen U from isClosed_Icc.isOpen_compl) hy
    exact ⟨k+n,k,by simp [p,hs],hk⟩
  · rintro ⟨t,k,ht,hk⟩
    unfold p at ht
    split at ht
    · rename_i h
      obtain rfl := Nat.succ.inj ht
      exact h.2 hk
    · omega

private theorem noChoice : ¬ hasSelector (intervalChoice unitCenter) := by
  rintro ⟨S,hS,sol⟩
  let pause : Name := fun _ => 0
  have full : pause ∈ (intervalChoice unitCenter).dom := by
    refine ⟨Set.univ, ?_, 0, 1, zero_le_one, ?_⟩
    · unfold NegativeName
      rw [Set.compl_univ]
      exact pauseTheorem unitCenter
    · ext x
      exact iff_of_true (Set.mem_univ _) x.property
  have close (x : UnitSeg) : dist (unitCenter (S pause 2)) x < error 2 := by
    obtain ⟨p,hp,hn⟩ := delayed x
    have dom (n : ℕ) : p n ∈ (intervalChoice unitCenter).dom :=
      ⟨_,hn n,x,x,le_rfl,rfl⟩
    have ht : Tendsto p atTop (𝓝[(intervalChoice unitCenter).dom] pause) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp,Eventually.of_forall dom⟩
    have he : Tendsto (fun n => S (p n) 2) atTop (𝓝 (S pause 2)) :=
      (continuous_apply 2).continuousAt.tendsto.comp ((hS pause full).tendsto.comp ht)
    rw [nhds_discrete ℕ, tendsto_pure] at he
    obtain ⟨n,en⟩ := he.exists
    obtain ⟨y,hy,hm⟩ := sol _ (dom n) _ (hn n) ⟨x,x,le_rfl,rfl⟩
    have ey : y = x := le_antisymm hm.2 hm.1
    rw [← ey, ← en]
    exact hy 2
  have ht := dist_triangle_left (0 : UnitSeg) 1 (unitCenter (S pause 2))
  have d : dist (0 : UnitSeg) 1 = 1 := by
    change dist (0 : ℝ) 1 = 1
    norm_num [Real.dist_eq]
  rw [d] at ht
  have h0 := close 0
  have h1 := close 1
  norm_num [error] at h0 h1
  linarith

theorem zerosAndChoice : statement.{u} := by
  obtain ⟨F,hF,_⟩ := ZeroToInterval.forward
  obtain ⟨K,H,_,_,hK,_⟩ := IntervalToZero.main
  have back : Reducible (intervalChoice unitCenter) ZeroToInterval.zeros := ⟨K,H,hK⟩
  exact ⟨⟨⟨F,_,hF⟩,back⟩,fun h => noChoice (transfer back h),noChoice,
    ZeroToInterval.instanceZero, UniqueZero.uniform.{u}⟩

end PC2D1.FND05.D02_07
