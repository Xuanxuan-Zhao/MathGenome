import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_07

namespace PC2D1.FND06.D03_08
open FND05 Presented D03_07 C05_01 FND04.Pair FND04.PairData RationalCodes
universe u v

theorem countableSections : Expected.countableSections.{u,v} := by
  intro X tx Y ty z D E he P hp hc
  have points : HasPoints z D E P := by
    rintro x ⟨y, hy⟩
    exact ⟨y, hy, ThinSections.sections z D E he P hp.1 x (hc x) y hy⟩
  have h := criterion z D E he P hp
  exact ⟨h.2 points, h.1.mpr points⟩

@[instance_reducible] private noncomputable def disc (X : Type) [DecidableEq X] : MetricSpace X where
  dist i j := if i = j then 0 else 1
  dist_self := by simp
  dist_comm := by intros; simp [eq_comm]
  dist_triangle := by intros; split_ifs <;> norm_num; grind
  eq_of_dist_eq_zero := by intros; split_ifs at * <;> simp_all

private noncomputable def listing {X : Type} [t : TopologicalSpace X] [DiscreteTopology X]
    [DecidableEq X] (f : ℕ → X) (hf : Function.Surjective f) : Data X := by
  have ht : t = ⊥ := DiscreteTopology.eq_bot
  letI := disc X
  haveI : DiscreteUniformity X := by
    apply discreteUniformity_iff_setRelId_mem_uniformity.mpr
    apply Filter.mem_of_superset (Metric.dist_mem_uniformity zero_lt_one)
    rintro ⟨i,j⟩ h
    change (if i = j then (0 : ℝ) else 1) < 1 at h
    change i = j
    exact of_not_not fun e => by simp [e] at h
  exact ⟨disc X, DiscreteTopology.eq_bot.trans ht.symm, inferInstance, f, fun x => @subset_closure X (disc X).toUniformSpace.toTopologicalSpace (Set.range f) x (hf x)⟩

private theorem recursiveRel {m r : ℕ} {z : Lightface.Base}
    {f g : FastCodes.Args m r → ℕ} {R : ℕ → ℕ → Prop}
    (pr : PrimrecRel R) (u : FastCodes.N z f) (v : FastCodes.N z g)
    {P : Lightface.Relation m r} (e : ∀ a x, R (f (a,x)) (g (a,x)) ↔ P a x) :
    Lightface.RecursiveTest z P := by
  obtain ⟨i, hi⟩ := ((u.pair v).map (truthPR (pr.comp fstT_pr sndT_pr))).program
  refine ⟨i,fun a x => ?_⟩
  have h := hi (a,x)
  simp [e] at h
  exact h

private theorem recursiveMetric {X : Type} [TopologicalSpace X] (D : Data X)
    (d : ℕ → ℕ → ℕ) (hd : Primrec₂ d)
    (he : ∀ i j, @dist X D.metric.toDist (D.centers i) (D.centers j) =
      (rat (d i j) : ℝ)) (z : Lightface.Base) : Recursive z D := by
  obtain ⟨a,t⟩ := headTail z 2 0
  obtain ⟨b,s⟩ := C.splitNum (a := fun p : FastCodes.Args 3 0 => Fin.tail p.1) t
  have c := (C.splitNum (a := fun p : FastCodes.Args 3 0 => Fin.tail (Fin.tail p.1)) s).1
  have le := arithmeticTheorem.2.2.2.2.2.2.2.1
  have lt := arithmeticTheorem.2.2.2.2.2.2.2.2.1
  constructor
  · apply recursiveRel lt (a.bin b hd) c
    intro i x
    rw [he, Rat.cast_lt]
    rfl
  · apply recursiveRel le (a.bin b hd) c
    intro i x
    rw [he, Rat.cast_le]
    rfl

private noncomputable def star := listing (fun _ => ()) (fun _ => ⟨0,rfl⟩)
private noncomputable def naturals := listing (X := ℕ) id Function.surjective_id

private theorem starRec (z) : Recursive z star := by
  apply recursiveMetric star (fun _ _ => code 0) (Primrec.const _).to₂
  intro i j
  rw [rat_code, Rat.cast_zero]
  rfl

private theorem natRec (z) : Recursive z naturals := by
  apply recursiveMetric naturals (fun i j => if i = j then code 0 else code 1)
    (Primrec.ite (Primrec.eq.comp .fst .snd) (.const _) (.const _)).to₂
  intro i j
  change (if i = j then (0 : ℝ) else 1) = _
  split <;> simp_all [rat_code]

private theorem digit (k : ℕ) : canonical naturals k 0 = k := by
  have h := (least naturals k).1 0
  change (if canonical naturals k 0 = k then (0 : ℝ) else 1) < MetricNames.error 0 at h
  by_contra e
  simp [e,MetricNames.error] at h

private theorem testRec (z : Lightface.Base) (R : ℕ → Unit → ℕ → Prop)
    (h : R ∈ ({remaining, selected} : Set (ℕ → Unit → ℕ → Prop))) :
    Lightface.RecursiveTest z (test R) := by
  have pr : PrimrecRel (fun n k => R n () k) := by
    rcases h with rfl | h
    · exact (Primrec.eq.comp .snd (.const 0)).or
        (Primrec.nat_le.comp (Primrec.succ.comp .fst) .snd)
    · obtain rfl : R = selected := h
      exact Primrec.eq.comp .snd (Primrec.succ.comp .fst)
  exact recursiveRel pr (headTail z 0 2).1
    ((parts z 1 2 1).atIndex (C.const _ 0)) (fun _ _ => Iff.rfl)

private theorem deltaTest {z : Lightface.Base} {R : ℕ → Unit → ℕ → Prop}
    (h : Lightface.RecursiveTest z (test R)) :
    Lightface.Delta11 z (test R) ∧ ∀ n, DeltaPair z star naturals (R n) := by
  have a := Lightface.Arith.atom h
  refine ⟨⟨FastCodes.sigmaArith a, FastCodes.sigmaArith a.neg⟩, ?_⟩
  intro n
  have b := arithSub (m := 0) (r := 2) a (fun _ _ => n) Prod.snd
    (C.const _ (num (m := 1) (fun _ => n))) (combine (parts z 0 2))
  have e (x : Unit) (k : ℕ) : R n x k ↔ test R (fun _ => n)
      (Fin.cons (canonical star x) (fun _ => canonical naturals k)) := by
    change R n x k ↔ R n () (canonical naturals k 0)
    rw [digit]
  exact ⟨⟨_,FastCodes.sigmaArith b,e⟩,⟨_,FastCodes.sigmaArith b.neg,
    fun x k => not_congr (e x k)⟩⟩

theorem deletion : Expected.deletion := by
  refine ⟨star,naturals,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,digit,?_,?_,?_,?_,?_⟩
  · intro z
    refine ⟨starRec z,natRec z,fun R h => ⟨testRec z R h,deltaTest (testRec z R h)⟩,?_⟩
    intro n
    exact (countableSections z star naturals (.inl (natRec z)) (remaining n)
      ((deltaTest (testRec z remaining (by simp))).2 n) (fun _ => Set.to_countable _)).1
  · intro n x
    refine ⟨Set.to_countable _,⟨0,.inl rfl⟩,⟨n+1,rfl,fun _ h => h⟩,?_⟩
    unfold selected remaining
    intro k hk
    refine ⟨Or.inr (by omega), by omega, ?_⟩
    intro j hj hp
    omega
  · unfold remaining
    omega
  · unfold remaining selected
    omega
  · ext ⟨x,k⟩
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Set.mem_singleton_iff,Prod.mk.injEq,
      remaining]
    constructor
    · intro h
      exact ⟨trivial, (h k).resolve_right (by omega)⟩
    · exact fun h _ => Or.inl h.2

end PC2D1.FND06.D03_08
