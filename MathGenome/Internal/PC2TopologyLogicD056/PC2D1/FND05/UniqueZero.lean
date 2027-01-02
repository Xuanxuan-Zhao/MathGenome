import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniqueZero
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RealOperations
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.UniqueZero
open MetricNames Oracle RationalCodes PrefixOpen
open RealOperations (eps eps_cast pos qeps fixed readName Runs)
open FND04.PairData FND04.Pair
open OracleBlocks (Generated generatedInterpreter)
open private outputOracle from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
open private small from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section
universe u
variable {X : Type u} [MetricSpace X] {a : ℕ → X}

private def safe (j : ℕ) := eps (sndT j) ≤ |rat (fstT j)|
private instance (j : ℕ) : Decidable (safe j) := by unfold safe; infer_instance

private theorem offZero (y : ℝ) :
    y ≠ 0 ↔ ∃ j, safe j ∧ y ∈ basic center (dyBall (fstT j) (sndT j)) := by
  have hs (j) : safe j ↔ error (sndT j) ≤ dist 0 (center (fstT j)) := by
    rw [← eps_cast, Real.dist_eq, zero_sub, abs_neg, center, safe]
    norm_cast
  simp only [hs,dyBall_mem]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := small (half_pos (dist_pos.mpr h.symm))
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp realTheorem.1 y _ (pos n)
    refine ⟨pairT i n,?_⟩
    simp only [(projections i n).1,(projections i n).2]
    exact ⟨by linarith [dist_triangle_right (0 : ℝ) y (center i)],hi⟩
  · rintro ⟨j,hj,hy⟩ rfl
    exact (not_lt.mpr hj) hy

private def lookup (t : ℕ) :=
  pairT (dyBall (fstT (fstT t)) (sndT (fstT t))) (sndT t)

private def stream (p : Name) (b : ℕ) : Name := fun t =>
  if t = 0 then b+1 else
    if safe (fstT t.pred) then p (lookup t.pred) else 0

private theorem names {p : Name} {f : X → ℝ} (hp : FunctionName a center p f) (b : ℕ) :
    OpenName a (stream p b) (basic a b ∪ {y | f y ≠ 0}) := by
  intro y
  constructor
  · rintro (hy | hy)
    · exact ⟨0,b,by simp [stream],hy⟩
    obtain ⟨j,hj,h⟩ := (offZero _).mp hy
    obtain ⟨t,k,ht,hk⟩ := (hp _ y).mp h
    exact ⟨(pairT j t).succ,k,by simp [stream,lookup,hj,ht],hk⟩
  · rintro ⟨_|t,k,ht,hk⟩
    · simp [stream] at ht
      exact Or.inl (ht.symm ▸ hk)
    · simp only [stream,Nat.succ_ne_zero,ite_false,Nat.pred_succ] at ht
      split at ht
      · exact Or.inr ((offZero _).mpr ⟨fstT t,by assumption,
          (hp _ y).mpr ⟨sndT t,k,ht,hk⟩⟩)
      · simp at ht

private theorem streamIndex :
    ∃ d : ℕ → ℕ, Primrec d ∧ ∀ p b, computes (d b) (graph p) (stream p b) := by
  have hl : Primrec lookup := pairT_pr.comp (Primrec₂.natPair.comp (fstT_pr.comp fstT_pr)
    (dyadicTheorem.2.2.1.comp (sndT_pr.comp fstT_pr))) sndT_pr
  let post : ℕ → ℕ := fun w =>
    if sndT (fstT w) = 0 then fstT (fstT w) + 1 else
      if safe (fstT (sndT (fstT w)).pred) then sndT w else 0
  have hpost : Primrec post :=
    Primrec.ite (Primrec.eq.comp (sndT_pr.comp fstT_pr) (.const 0))
      (Primrec.succ.comp (fstT_pr.comp fstT_pr))
      (Primrec.ite ((qeps (sndT_pr.comp (fstT_pr.comp (Primrec.pred.comp
        (sndT_pr.comp fstT_pr))))).le (Q.read (fstT_pr.comp (fstT_pr.comp
          (Primrec.pred.comp (sndT_pr.comp fstT_pr))))).absolute) sndT_pr (.const 0))
  obtain ⟨e,he⟩ := ((fixed hpost).comp ((fixed Primrec.id).pair
    (readName.comp (fixed (hl.comp (Primrec.pred.comp sndT_pr)))))).index
  obtain ⟨s,hs,_,h⟩ := OraclePrograms.specialization
  refine ⟨s e,hs.comp (.const e) .id,fun p b t => ?_⟩
  rw [h]
  simpa [post,stream] using he p (pairT b t)

/-- Run the coverage program with a synthesized oracle for the enlarged open set. -/
private theorem branch :
    ∃ r, ∀ c p n i,
      phi r (graph p) (pairT (pairT c n) i) =
        phi c (join ∅ (graph (stream p (dyBall i n)))) 0 := by
  obtain ⟨d,hd,hd'⟩ := streamIndex
  obtain ⟨k,hk,hk'⟩ := outputOracle
  obtain ⟨sub,hs,hs'⟩ := OraclePrograms.substitution
  let call := fun z => pairT
    (sub (k (d (dyBall (sndT z) (sndT (fstT z))))) (fstT (fstT z))) 0
  have hc : Primrec call := pairT_pr.comp
    (hs.comp (hk.comp (hd.comp (Primrec₂.natPair.comp sndT_pr
      (dyadicTheorem.2.2.1.comp (sndT_pr.comp fstT_pr))))) (fstT_pr.comp fstT_pr)) (.const 0)
  obtain ⟨r,hr⟩ := ((Generated.pr _ hc).bind generatedInterpreter).uniform
  refine ⟨r,fun c p n i => ?_⟩
  rw [hr]
  simp only [Part.bind_some,call,OracleBlocks.Machine.left,OracleBlocks.Machine.right]
  simpa using congrFun (hs' _ c _ _ (hk' _ _ _ (hd' p (dyBall i n)))) 0

theorem uniform : uniformSpec.{u} := by
  obtain ⟨r,hr⟩ := branch
  obtain ⟨race,_,h⟩ := OraclePrograms.dovetail
  have run : Generated (phi (race r)) :=
    OracleBlocks.Uniform.generated ⟨_,fun _ _ => rfl⟩
  obtain ⟨solve,hs,hsolve⟩ := (run.bind (.pr _ fstT_pr)).uniform.parameters
  refine ⟨solve,hs,?_⟩
  intro X inst a ha c hc f p hp x hx hu
  have test (n i : ℕ) :
      (phi r (graph p) (pairT (pairT c n) i)).Dom ↔ dist x (a i) < error n := by
    rw [hr,hc _ _ (names hp _),← dyBall_mem (a := a)]
    constructor
    · intro he
      have hm := Set.eq_univ_iff_forall.mp he x
      exact Or.resolve_right hm (fun hn => hn hx)
    · intro hi
      apply Set.eq_univ_iff_forall.mpr
      intro y
      by_cases hy : f y = 0
      · exact Or.inl (hu y hy ▸ hi)
      · exact Or.inr hy
  have total (n : ℕ) : ∃ z, z ∈ phi (race r) (graph p) (pairT c n) := by
    apply Part.dom_iff_mem.mp
    apply (h r _ _).1.mpr
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp ha.1 x _ (pos n)
    exact ⟨i,(test n i).mpr hi⟩
  choose z hz using total
  refine ⟨fun n => fstT (z n),fun n => ?_,fun n => ?_⟩
  · rw [hsolve]
    exact Part.mem_bind_iff.mpr ⟨_,hz n,Part.mem_some _⟩
  · rw [dist_comm]
    exact (test n _).mp (Part.dom_iff_mem.mpr ⟨_,(h r _ _).2 _ (hz n)⟩)

end
end PC2D1.FND05.UniqueZero
