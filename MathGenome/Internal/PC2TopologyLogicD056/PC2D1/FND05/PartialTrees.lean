import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartialTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pair
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.PartialTree
open FND04 FND04.PairData
open PRScheme (pack unpack arity unpack_pack)
open private smaller from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR

variable {n m : ℕ}

abbrev denote {k : ℕ} (s : PartialTree k) := eval s

theorem mem_gather (p : Fin m → Part ℕ) (y : Fin m → ℕ) :
    y ∈ gather p ↔ ∀ i, y i ∈ p i := by
  constructor
  · rintro ⟨h, rfl⟩ i
    exact ⟨h i, rfl⟩
  · intro h
    exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩

theorem mem_comp : Spec.strict := by
  intro n m f gs x v
  simp only [eval, Part.mem_bind_iff, mem_gather]

theorem prec_zero : Spec.base := by
  intro n g h x
  rw [eval, Fin.init_snoc, Fin.snoc_last]
  rfl

theorem prec_succ : Spec.step := by
  intro n g h x j
  simp only [eval, Fin.init_snoc, Fin.snoc_last]

theorem mem_mu : Spec.search := by
  intro n g x j
  rw [eval]
  erw [Nat.mem_rfind]
  simp [Part.mem_map_iff]

theorem eval_liftPR : Spec.extension := by
  intro n g
  induction g with
  | zero | succ | proj => intro x; rfl
  | comp f gs hf hg =>
    intro x
    apply Part.eq_some_iff.mpr
    rw [liftPR, mem_comp]
    exact ⟨fun i => (gs i).eval x, fun i => Part.eq_some_iff.mp (hg i x),
      Part.eq_some_iff.mp (hf _)⟩
  | @prec n g h hg hh =>
    intro x
    rw [← Fin.snoc_init_self x, liftPR]
    generalize Fin.init x = y
    generalize x (Fin.last n) = j
    induction j with
    | zero => rw [prec_zero, PRScheme.eval_prec_zero, hg]
    | succ j ih =>
      rw [prec_succ, PRScheme.eval_prec_succ, ih]
      simp [hh]

theorem unpack_ofFn : ∀ {k} (x : Fin k → ℕ), unpackTuple k (tupleT (List.ofFn x)) = x
  | 0, x => funext fun i => Fin.elim0 i
  | 1, x => by
    funext i
    have e : i = 0 := Subsingleton.elim _ _
    simp [unpackTuple, List.ofFn_succ, tupleT, e]
  | k+2, x => by
    rw [List.ofFn_succ]
    have e (z : ℕ) (y : Fin (k+1) → ℕ) :
        tupleT (z :: List.ofFn y) = pairT z (tupleT (List.ofFn y)) := by
      rw [List.ofFn_succ, tupleT]
    rw [e, unpackTuple, (Pair.projections _ _).1, (Pair.projections _ _).2, unpack_ofFn]
    exact Fin.cons_self_tail x

theorem packed_eval : Spec.packing := by
  intro n g x
  rw [packedEval, unpack_ofFn]

theorem arity_code (g : PartialTree n) : arity g.code = n := by
  cases g <;> simp [arity, code]

theorem parse_code (g : PartialTree n) (t : ℕ) (bound : g.code ≤ t) :
    parse t n g.code = g := by
  induction g generalizing t with
  | zero | succ | proj =>
    cases t with
    | zero => simp [code, pack] at bound
    | succ t => simp [code, parse]
  | @comp n m f gs hf hg =>
    cases t with
    | zero => simp [code, pack] at bound
    | succ t =>
      rw [code] at bound ⊢
      obtain ⟨ha, hl⟩ := smaller n 3 f.code (List.ofFn fun i => (gs i).code)
      rw [parse.eq_def]
      dsimp only
      rw [unpack_pack]
      dsimp only
      rw [List.length_ofFn]
      rw [hf t (by omega)]
      refine congrArg (comp f) (show (fun i : Fin m => parse t n ((List.ofFn fun j => (gs j).code).getD i.val 0)) = gs from ?_)
      funext i
      have hi := hl _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      simpa [List.getD] using hg i t (by omega)
  | @prec n g h hg hh =>
    cases t with
    | zero => simp [code, pack] at bound
    | succ t =>
      rw [code] at bound ⊢
      obtain ⟨a,b⟩ := smaller (n+1) 4 g.code [h.code]
      have c := b h.code (by simp)
      simp [parse, List.getD, hg t (by omega), hh t (by omega)]
  | @mu n g hg =>
    cases t with
    | zero => simp [code, pack] at bound
    | succ t =>
      rw [code] at bound ⊢
      have a := (smaller n 5 g.code []).1
      simp [parse, hg t (by omega)]

theorem decode_code : Spec.decoding :=
  fun g => ⟨arity_code g, parse_code g _ le_rfl⟩

end PC2D1.FND05.PartialTree
