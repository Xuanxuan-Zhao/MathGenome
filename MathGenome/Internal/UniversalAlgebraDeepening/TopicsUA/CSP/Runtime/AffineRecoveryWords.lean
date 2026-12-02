import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryProjectedWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.MembershipQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords

open scoped BigOperators
section Bounds

open Affine
open Affine.MembershipQuerySpec (Program collect recoveryProgram seeds moves coordinates budget)
open Affine.LiftingQueriesSpec (ProjectedEquation projectionSpace blockCoordinates)
open AffineRecoveryWordsSpec
open TimeModelSpec (Word)
open OracleDriver (WordRoutine)

open private length_add_moves from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.MembershipQueries

/-- Maximum number of requested replies along any path, including seed checkpoints. -/
def scheduleDepth : Schedule → Nat
  | .done _ => 0
  | .seed _ _ next => scheduleDepth next + 1
  | .ask _ _ next => max (scheduleDepth (next false)) (scheduleDepth (next true)) + 1

private theorem depth_ask_le {s x next} {n : Nat} (h : ∀ b, scheduleDepth (next b) ≤ n) :
    scheduleDepth (.ask s x next) ≤ n + 1 :=
  Nat.add_le_add_right (max_le (h false) (h true)) 1

theorem depth_recoveryCollect {P : PrimeSpace} {α β : Type}
    (s : Option Word) (finish : β → Schedule) (point : α → P.Point) (want : Bool)
    (entries : List α) (next : List α → Program P β) (n : Nat)
    (h : ∀ hits, scheduleDepth (recoverySchedule s finish (next hits)) ≤ n) :
    scheduleDepth (recoverySchedule s finish (collect point want entries next)) ≤
      entries.length + n := by
  induction entries generalizing next with
  | nil => simpa only [collect, List.length_nil, Nat.zero_add] using h []
  | cons e rest ih =>
    simp only [collect, recoverySchedule, List.length_cons]
    rw [show rest.length + 1 + n = (rest.length + n) + 1 by omega]
    apply depth_ask_le
    intro b
    apply ih
    intro hits
    exact h _

theorem depth_recovery {P : PrimeSpace} (s : Option Word)
    (finish : MembershipQuerySpec.Result P → Schedule) (n : Nat)
    (h : ∀ e, scheduleDepth (finish e) ≤ n) :
    scheduleDepth (recoverySchedule s finish (recoveryProgram P)) ≤ budget P + n := by
  have hm (t : P.Point) : (seeds P).length + (moves t).length = budget P := by
    have he := length_add_moves t
    simp only [seeds, List.length_cons, List.length_map, budget]
    omega
  rw [← hm (0 : P.Point), Nat.add_assoc]
  unfold recoveryProgram
  apply depth_recoveryCollect
  intro hits
  cases hits with
  | nil => exact (h none).trans (Nat.le_add_left _ _)
  | cons t rest =>
    have hlen : (moves t).length = (moves (0 : P.Point)).length := by
      have h₁ := hm t
      have h₂ := hm (0 : P.Point)
      omega
    rw [← hlen]
    apply depth_recoveryCollect
    intro hits
    exact h _

theorem depth_fullness {P : PrimeSpace} (s : Word) (full missing : Schedule)
    (seeds : List P.Point) (n : Nat) (hfull : scheduleDepth full ≤ n)
    (hmissing : scheduleDepth missing ≤ n) :
    scheduleDepth (fullnessSchedule s full missing seeds) ≤ seeds.length + n := by
  induction seeds with
  | nil => simpa only [fullnessSchedule, List.length_nil, Nat.zero_add] using hfull
  | cons x xs ih =>
    simp only [fullnessSchedule, List.length_cons]
    rw [show xs.length + 1 + n = (xs.length + n) + 1 by omega]
    apply depth_ask_le
    intro b
    cases b
    · exact hmissing.trans (Nat.le_add_left _ _)
    · exact ih

theorem depth_linked (P : PrimeSpace) : scheduleDepth (linkedSchedule P) ≤ budget P := by
  simpa only [linkedSchedule, Nat.add_zero] using (depth_recovery none (fun e => .done (encodeRecovery e)) 0 (fun _ => Nat.le_refl _))

private theorem coordinates_length (P : PrimeSpace) :
    (coordinates P).length = ∑ p : P.primes, P.dimension p := by
  classical
  simp only [coordinates, List.length_flatMap, List.length_map, List.length_finRange]
  rw [← List.sum_toFinset _ (Finset.sort_nodup (Finset.univ : Finset P.primes) (· ≤ ·))]
  simp

private theorem ambient_bound {P : PrimeSpace} {m : Nat} (hm : BasicSpec.validArity P m)
    (s : Finset P.Coordinate) :
    (seeds (projectionSpace P s)).length ≤ 1 + (coordinates P).length ∧
    budget (projectionSpace P s) ≤ 1 + (coordinates P).length * (m - 1) := by
  let Q := projectionSpace P s
  have hdim (p : P.primes) : Q.dimension p ≤ P.dimension p := by
    simpa [Q] using Finset.card_le_univ (blockCoordinates P s p)
  have hcoords : (coordinates Q).length ≤ (coordinates P).length := by
    rw [coordinates_length Q, coordinates_length P]
    exact Finset.sum_le_sum fun p _ => hdim p
  constructor
  · change (seeds Q).length ≤ _
    simp only [seeds, List.length_cons, List.length_map]
    omega
  · unfold budget
    have hsum :
        (∑ c : Q.Coordinate, c.1.val) ≤ Fintype.card Q.Coordinate * (m - 1) := by
      have hstep : ∀ c : Q.Coordinate, c.1.val ≤ m - 1 := fun c =>
        Nat.le_of_dvd (by have := hm.1; omega)
          (hm.2 c.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt (c.2.isLt.trans_le (hdim c.1)))))
      calc
        (∑ c : Q.Coordinate, c.1.val) ≤ ∑ _ : Q.Coordinate, (m - 1) :=
          Finset.sum_le_sum fun c _ => hstep c
        _ = _ := by simp
    have hcard : Fintype.card Q.Coordinate = (coordinates Q).length := by
      simp [PrimeSpace.Coordinate, Fintype.card_sigma, coordinates_length]
    rw [hcard] at hsum
    exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ hcoords)) _

theorem depth_projectedFrom (P : PrimeSpace) {m : Nat} (hm : BasicSpec.validArity P m)
    (pending : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) :
    scheduleDepth (projectedScheduleFrom P pending free rows) ≤
      pending.length * (4 + (coordinates P).length + (coordinates P).length * (m - 1)) := by
  generalize hN : 4 + (coordinates P).length + (coordinates P).length * (m - 1) = n
  induction pending generalizing free rows with
  | nil => simp [projectedScheduleFrom, scheduleDepth]
  | cons c cs ih =>
    let s := insert c free
    let Q := projectionSpace P s
    let mask := FieldArithmeticSpec.encodeSelected P s
    have hb := ambient_bound hm s
    have hrec :
        scheduleDepth (recoverySchedule (some mask) (fun
          | none => .done (encodeProjection (P := P) none)
          | some e => projectedScheduleFrom P cs free (⟨s, e⟩ :: rows))
          (recoveryProgram Q)) ≤ budget Q + cs.length * n := by
      apply depth_recovery
      intro e
      cases e with
      | none => exact Nat.zero_le _
      | some e => exact ih free (⟨s, e⟩ :: rows)
    have hmiss : scheduleDepth (seedCheckpoint Q (recoverySchedule (some mask) (fun
          | none => .done (encodeProjection (P := P) none)
          | some e => projectedScheduleFrom P cs free (⟨s, e⟩ :: rows))
          (recoveryProgram Q))) ≤ budget Q + cs.length * n + 1 :=
      Nat.add_le_add_right hrec 1
    have hfull : scheduleDepth (projectedScheduleFrom P cs s rows) ≤
        budget Q + cs.length * n + 1 := by
      have := ih s rows
      omega
    have hstep := depth_fullness (P := Q) mask _ _ (seeds Q) _ hfull hmiss
    have ha := Nat.add_le_add_right hstep 1
    change scheduleDepth (projectedScheduleFrom P (c :: cs) free rows) ≤ _
    refine ha.trans ?_
    rw [List.length_cons, Nat.succ_mul]
    change (seeds Q).length + (budget Q + cs.length * n + 1) + 1 ≤ _
    change (seeds Q).length ≤ _ ∧ budget Q ≤ _ at hb
    omega

theorem depth_projected (P : PrimeSpace) {m : Nat} (hm : BasicSpec.validArity P m) :
    scheduleDepth (projectedSchedule P) ≤
      (coordinates P).length *
        (4 + (coordinates P).length + (coordinates P).length * (m - 1)) + 1 := by
  unfold projectedSchedule
  apply depth_ask_le
  intro b
  cases b
  · exact Nat.zero_le _
  · exact depth_projectedFrom P hm _ _ _

private theorem eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

private theorem routineWork_le {X Y : Type} {source : X → Word} {target : Y → Word}
    {f : X → Y} (r : WordRoutine source target f)
    {input : X} {size : Nat} (h : (source input).length ≤ size) :
    r.work input ≤ r.code.time.eval size :=
  (r.code.outputsFun input).steps_le_m.trans (eval_mono _ h)

noncomputable def resumeTime (C : Controller) (width : Polynomial Nat) : Polynomial Nat :=
  width + width + (C.seedCode.code.time + C.boolCode.code.time).comp width + 1

theorem runs_work_le {C : Controller} {width : Polynomial Nat} {n : Nat}
    {schedule tape i port cost}
    (h : Runs C (width.eval n) schedule tape i port cost) :
    cost ≤ scheduleDepth schedule * (resumeTime C width).eval n := by
  have he : (resumeTime C width).eval n = width.eval n + width.eval n +
      (C.seedCode.code.time.eval (width.eval n) + C.boolCode.code.time.eval (width.eval n)) + 1 := by
    simp [resumeTime, Polynomial.eval_comp]
  induction h with
  | done => simp
  | @seed tape i req result saved next cost hout hin tail ih =>
    have hwork := routineWork_le C.seedCode (input := TimeModelSpec.pairWords result saved) hin
    change C.seedCode.work (TimeModelSpec.pairWords result saved) ≤ _ at hwork
    simp only [scheduleDepth, Nat.add_mul, Nat.one_mul]
    have hr :
        (portWord (.seed req saved)).length + (TimeModelSpec.pairWords result saved).length +
          C.seedCode.work (TimeModelSpec.pairWords result saved) + 1 ≤
          (resumeTime C width).eval n := by omega
    omega
  | @ask tape i selection point saved next cost hout hin tail ih =>
    have hwork := routineWork_le C.boolCode hin
    have hr :
        (portWord (.ask selection point saved)).length + (tape i :: saved).length +
          C.boolCode.work (tape i :: saved) + 1 ≤ (resumeTime C width).eval n := by omega
    have hmax : scheduleDepth (next (tape i)) ≤
        max (scheduleDepth (next false)) (scheduleDepth (next true)) := by
      cases tape i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hi := ih.trans (Nat.mul_le_mul_right ((resumeTime C width).eval n) hmax)
    simp only [scheduleDepth, Nat.add_mul, Nat.one_mul]
    omega

/-- Assemble a whole-run transition bound from a depth bound and bounded ports. -/
theorem boundedRun_of_runs {C : Controller} {start : Word → Port}
    (code : WordRoutine id portWord start) (input : Word) (schedule : Schedule)
    (width calls : Polynomial Nat)
    (hdepth : scheduleDepth schedule ≤ calls.eval input.length)
    (hruns : ∀ tape, ∃ cost, Runs C (width.eval input.length) schedule tape 0 (start input) cost) :
    BoundedRun C start code width (Polynomial.X + code.code.time + calls * resumeTime C width)
      input schedule := by
  intro tape
  obtain ⟨cost, hrun⟩ := hruns tape
  refine ⟨cost, hrun, ?_⟩
  have hcost := (runs_work_le hrun).trans
    (Nat.mul_le_mul_right ((resumeTime C width).eval input.length) hdepth)
  have hcode := (code.code.outputsFun input).steps_le_m
  change code.work input ≤ code.code.time.eval input.length at hcode
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul]
  exact Nat.add_le_add (Nat.add_le_add_left hcode _) hcost

end Bounds
namespace ProjectedRecovery

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec AffineRecoveryWordsSpec
open FieldArithmeticSpec (Request encodeList encodeSelected encodeSpace encodeVector)
open TimeModelSpec (Word)

private theorem encodeShape_cons_length (p n : Nat) (ds : List (Nat × Nat)) :
    (encodeShape ((p, n) :: ds)).length = (encodeShape ds).length + p + n + 3 := by
  simp [encodeShape, encodeList, TimeModelSpec.unary]
  omega

private theorem scalarAddresses_length_le (ds : List (Nat × Nat)) :
    (scalarAddresses ds).length ≤ (encodeShape ds).length := by
  induction ds with
  | nil => simp [scalarAddresses]
  | cons b ds ih =>
    obtain ⟨p, n⟩ := b
    simp only [scalarAddresses, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, encodeShape_cons_length] at *
    omega

theorem encodeSelected_length_le (P : PrimeSpace) (s : Finset P.Coordinate) :
    (encodeSelected P s).length ≤ (encodeSpace P).length := by
  simpa only [scalarAddresses_spaceShape, encodeShape_spaceShape, encodeSelected,
    List.length_map] using scalarAddresses_length_le (spaceShape P)

private theorem entry_length_le_encodeShape {ds : List (Nat × Nat)} {b : Nat × Nat}
    (h : b ∈ ds) : b.1 + b.2 + 2 ≤ (encodeShape ds).length := by
  induction ds with
  | nil => simp at h
  | cons a rest ih =>
    obtain ⟨p, n⟩ := a
    rw [encodeShape_cons_length]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have hh := ih h'
      omega

private theorem unary_length (n : Nat) : (TimeModelSpec.unary n).length = n + 1 := by
  simp [TimeModelSpec.unary]

private theorem block_length_le (P : PrimeSpace) (p : P.primes) (x : P.Block p) :
    ((List.finRange (P.dimension p)).flatMap (fun i => TimeModelSpec.unary (x i).val)).length ≤
      P.dimension p * p.val := by
  have h (xs : List (Fin (P.dimension p))) :
      (xs.flatMap (fun i => TimeModelSpec.unary (x i).val)).length ≤ xs.length * p.val := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.length_append, unary_length, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hi := ZMod.val_lt (x i)
      omega
  simpa only [List.length_finRange] using h (List.finRange _)

theorem encodeRecovered_length_le {P : PrimeSpace}
    (e : MembershipQuerySpec.RecoveredEquation P) :
    (encodeRecovered e).length ≤ (encodeSpace P).length + 2 * (encodeSpace P).length ^ 2 := by
  have he : (e.prime.val, P.dimension e.prime) ∈ spaceShape P :=
    List.mem_map.mpr ⟨e.prime, by simp, rfl⟩
  have hp := entry_length_le_encodeShape he
  rw [encodeShape_spaceShape] at hp
  have hc := block_length_le P e.prime e.coefficient
  have ha := block_length_le P e.prime e.anchor
  have hmul : P.dimension e.prime * e.prime.val ≤ (encodeSpace P).length ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  simp only [encodeRecovered, List.length_append, unary_length]
  omega

theorem encodeProjected_length_le {P : PrimeSpace} (e : ProjectedEquation P) :
    (encodeProjected e).length ≤ 2 * (encodeSpace P).length + 2 * (encodeSpace P).length ^ 2 := by
  have hm := encodeSelected_length_le P e.selected
  have hr := encodeRecovered_length_le e.equation
  have hs := encodeSpace_projection_length_le P e.selected
  have hp : (encodeSpace (projectionSpace P e.selected)).length ^ 2 ≤ (encodeSpace P).length ^ 2 :=
    Nat.pow_le_pow_left hs 2
  simp only [encodeProjected, List.length_append]
  omega

theorem encodeProjection_cons_length {P : PrimeSpace} (e : ProjectedEquation P)
    (es : List (ProjectedEquation P)) :
    (encodeProjection (some (e :: es))).length =
      (encodeProjection (some es)).length + (encodeProjected e).length + 1 := by
  simp [encodeProjection, encodeList, TimeModelSpec.unary]
  omega

/-- Each subsequently learned equation increases the encoded list by at most the
ambient quadratic row bound. Any rows carried into `reconstructFrom` are
charged at their original encoded length. -/
theorem encodeProjection_growth {P : PrimeSpace} (learned initial : List (ProjectedEquation P)) :
    (encodeProjection (some (learned ++ initial))).length ≤
      (encodeProjection (some initial)).length +
        learned.length * (2 * (encodeSpace P).length + 2 * (encodeSpace P).length ^ 2 + 1) := by
  induction learned with
  | nil => simp
  | cons e es ih =>
    simp only [List.cons_append, encodeProjection_cons_length, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have h := encodeProjected_length_le e
    omega

/-- The common shape header charges both the total number of coordinates and
the maximum unary scalar field. Their product bounds any vector word. -/
theorem encodePoint_length_le (P : PrimeSpace) (x : P.Point) :
    (encodeVector x).length ≤ (encodeSpace P).length ^ 2 := by
  let n := (encodeSpace P).length
  let order := (Finset.univ : Finset P.primes).sort
  have indices : (order.map fun p => P.dimension p).sum ≤ n := by
    have h := scalarAddresses_length_le (spaceShape P)
    rw [scalarAddresses_length, encodeShape_spaceShape] at h
    simpa only [spaceShape, order, List.map_map, Function.comp_def] using h
  have hp (p : P.primes) : p.val ≤ n := by
    have h : (p.val, P.dimension p) ∈ spaceShape P :=
      List.mem_map.mpr ⟨p, by simp, rfl⟩
    have hb := entry_length_le_encodeShape h
    rw [encodeShape_spaceShape] at hb
    change p.val + P.dimension p + 2 ≤ n at hb
    omega
  have sumBlock (ps : List P.primes) :
      (ps.flatMap fun p => (List.finRange (P.dimension p)).flatMap
        fun i => TimeModelSpec.unary (x p i).val).length ≤
      (ps.map fun p => P.dimension p).sum * n := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add
        ((block_length_le P p (x p)).trans (Nat.mul_le_mul_left _ (hp p))) ih
  calc
    (encodeVector x).length ≤ (order.map fun p => P.dimension p).sum * n := sumBlock order
    _ ≤ n * n := Nat.mul_le_mul_right _ indices
    _ = n ^ 2 := (pow_two _).symm

theorem seedResult_length_le (P : PrimeSpace) :
    (Request.seeds P).result.length ≤
      2 + ((encodeSpace P).length + 1) * ((encodeSpace P).length ^ 2 + 1) := by
  let n := (encodeSpace P).length
  have coords : (MembershipQuerySpec.coordinates P).length ≤ n := by
    simpa only [scalarAddresses_spaceShape, List.length_map, encodeShape_spaceShape] using
      scalarAddresses_length_le (spaceShape P)
  have h (xs : List P.Point) : (xs.flatMap fun x => encodeVector x).length ≤ xs.length * n ^ 2 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (xs.length * n ^ 2)]
      exact Nat.add_le_add (encodePoint_length_le P x) ih
  have he : (MembershipQuerySpec.seeds P).length ≤ n + 1 := by
    simpa only [MembershipQuerySpec.seeds, List.length_cons, List.length_map] using Nat.succ_le_succ coords
  have t := h (MembershipQuerySpec.seeds P)
  have ht : (MembershipQuerySpec.seeds P).length * n ^ 2 ≤ (n + 1) * n ^ 2 :=
    Nat.mul_le_mul_right _ he
  change (Request.seeds P).result.length ≤ 2 + (n + 1) * (n ^ 2 + 1)
  simp only [Request.result, encodeList, List.length_cons, List.length_append, unary_length,
    Nat.mul_add, Nat.mul_one]
  omega

end ProjectedRecovery
namespace AuditAgreement

open Affine
open Affine.MembershipQuerySpec (Program RecoveredEquation Result collect coordinates
  readCoefficient readEquation recoveryProgram seeds moves)
open Affine.LiftingQueriesSpec (ProjectedEquation projectionSpace)
open AffineRecoveryWordsSpec
open FieldArithmeticSpec (FieldOp encodeSelected)
open TimeModelSpec (Word)

private theorem canonical_auditVector {K : Type} (n : Nat)
    (get : Fin n → (K → AuditSchedule) → AuditSchedule)
    (value : Fin n → K) (finish : (Fin n → K) → AuditSchedule)
    (hget : ∀ i k, (get i k).canonical = (k (value i)).canonical) :
    (auditVector n get finish).canonical = (finish value).canonical := by
  induction n with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → K) = value := funext (fun i => i.elim0)
    rw [auditVector, h]
  | succ n ih =>
    rw [auditVector, hget]
    have h : Fin.cons (value 0) (fun j => value j.succ) = value := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [ih (fun j => get j.succ) (fun j => value j.succ) _ (fun j => hget j.succ), h]

theorem canonical_auditReadEquation {P : PrimeSpace} (t : P.Point)
    (hits : List (P.Coordinate × P.Point)) (finish : Result P → AuditSchedule) :
    (auditReadEquation t hits finish).canonical = (finish (readEquation t hits)).canonical := by
  cases hits with
  | nil => rfl
  | cons hit rest =>
    simp only [auditReadEquation, readEquation]
    apply canonical_auditVector (value := readCoefficient t (hit :: rest) hit.1.1)
    intro i k
    unfold readCoefficient
    cases h : (hit :: rest).find? (fun x => decide (x.1 = ⟨hit.1.1, i⟩)) <;>
      simp only [AuditSchedule.canonical, FieldOp.eval]

private theorem canonical_auditRecoveryProgram {P : PrimeSpace} {α : Type} (selected : Option Word)
    (finish : α → AuditSchedule) (program : Program P α) :
    (auditRecoveryProgram selected finish program).canonical =
      recoverySchedule selected (fun a => (finish a).canonical) program := by
  induction program with
  | done a => rfl
  | ask x next ih =>
    simp only [auditRecoveryProgram, AuditSchedule.canonical, recoverySchedule]
    congr 1
    funext b
    exact ih b

private def bindProgram {P : PrimeSpace} {α β : Type}
    (k : α → Program P β) : Program P α → Program P β
  | .done a => k a
  | .ask x next => .ask x fun b => bindProgram k (next b)

private theorem bindProgram_collect {P : PrimeSpace} {α β γ : Type}
    (point : α → P.Point) (answer : Bool) (xs : List α)
    (cont : List α → Program P β) (k : β → Program P γ) :
    bindProgram k (collect point answer xs cont) =
      collect point answer xs (fun ys => bindProgram k (cont ys)) := by
  induction xs generalizing cont with
  | nil => rfl
  | cons a xs ih =>
    simp only [collect, bindProgram]
    congr 1
    funext b
    exact ih _

private theorem recoverySchedule_bind {P : PrimeSpace} {α β : Type} (mask : Option Word)
    (cont : α → Program P β) (finish : β → Schedule) (program : Program P α) :
    recoverySchedule mask finish (bindProgram cont program) =
      recoverySchedule mask (fun a => recoverySchedule mask finish (cont a)) program := by
  induction program with
  | done a => rfl
  | ask x next ih =>
    simp only [bindProgram, recoverySchedule]
    congr 1
    funext b
    exact ih b

private theorem recoverySchedule_collect {P : PrimeSpace} {α β : Type} (mask : Option Word)
    (point : α → P.Point) (answer : Bool) (xs : List α)
    (cont : List α → Program P β) (finish : β → Schedule) :
    recoverySchedule mask finish (collect point answer xs cont) =
      recoverySchedule mask (fun ys => recoverySchedule mask finish (cont ys))
        (collect point answer xs Program.done) := by
  rw [← recoverySchedule_bind, bindProgram_collect]
  rfl

theorem canonical_auditRecoveryFrom {P : PrimeSpace} (selected : Option Word)
    (points : List P.Point) (finish : Result P → AuditSchedule) :
    (auditRecoveryFrom selected points finish).canonical =
      recoverySchedule selected (fun a => (finish a).canonical)
        (collect id false points (fun
          | [] => .done none
          | anchor :: _ => collect Prod.snd true (moves anchor)
              (fun hits => .done (readEquation anchor hits)))) := by
  rw [auditRecoveryFrom, canonical_auditRecoveryProgram]
  conv_rhs => rw [recoverySchedule_collect]
  congr 1
  funext missing
  cases missing with
  | nil => rfl
  | cons anchor rest =>
    simp only [canonical_auditRecoveryProgram]
    conv_rhs => rw [recoverySchedule_collect]
    simp [recoverySchedule, canonical_auditReadEquation]

theorem canonical_auditRecovery {P : PrimeSpace} (selected : Option Word)
    (finish : Result P → AuditSchedule) :
    (auditRecoveryFrom selected (seeds P) finish).canonical =
      recoverySchedule selected (fun a => (finish a).canonical) (recoveryProgram P) :=
  canonical_auditRecoveryFrom selected (seeds P) finish

theorem canonical_linkedAudit (P : PrimeSpace) :
    (linkedAudit P (seeds P)).canonical = linkedSchedule P := by
  rw [linkedAudit, canonical_auditRecoveryFrom]
  rfl

private theorem canonical_auditFullness {P : PrimeSpace} (mask : Word)
    (full missing : AuditSchedule) (points : List P.Point) :
    (auditFullness mask full missing points).canonical =
      fullnessSchedule mask full.canonical missing.canonical points := by
  induction points with
  | nil => rfl
  | cons x xs ih =>
    simp only [auditFullness, AuditSchedule.canonical, fullnessSchedule]
    congr 1
    funext b
    cases b
    · rfl
    · exact ih

theorem canonical_projectedAuditFrom (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) :
    (projectedAuditFrom P cs free rows).canonical = projectedScheduleFrom P cs free rows := by
  induction cs generalizing free rows with
  | nil => rfl
  | cons c cs ih =>
    simp only [projectedAuditFrom, projectedScheduleFrom, AuditSchedule.canonical,
      canonical_auditFullness, canonical_auditRecovery, ih]
    congr 4
    funext result
    cases result
    · rfl
    · exact ih _ _

theorem canonical_projectedAudit (P : PrimeSpace) :
    (projectedAudit P).canonical = projectedSchedule P := by
  simp only [projectedAudit, projectedSchedule, AuditSchedule.canonical]
  congr 1
  funext b
  cases b
  · rfl
  · exact canonical_projectedAuditFrom P _ _ _

end AuditAgreement

/-- The data-dependent local audit erases to the exact public schedules. -/
theorem referenceAgreement : AffineRecoveryWordsSpec.ReferenceAgreement := by
  intro P
  exact ⟨AuditAgreement.canonical_linkedAudit P, AuditAgreement.canonical_projectedAudit P,
    AuditAgreement.canonical_projectedAuditFrom P⟩

namespace AuditAgreement

open Affine
open Affine.MembershipQuerySpec (Program Result coordinates seeds)
open Affine.LiftingQueriesSpec (ProjectedEquation projectionSpace selectLinear)
open AffineRecoveryWordsSpec
open TimeModelSpec (Word)

/-- Every field request is valid on every branch, including arbitrary typed
seed batches and membership replies. -/
def Valid (m : Nat) : AuditSchedule → Prop
  | .done _ => True
  | .seed P next => BasicSpec.validArity P m ∧ ∀ batch, Valid m (next batch)
  | .ask _ _ next => ∀ reply, Valid m (next reply)
  | .scalar p _ _ _ _ next => p ∣ m - 1 ∧ ∀ result, Valid m (next result)

private theorem valid_auditVector {K : Type} (m n : Nat)
    (get : Fin n → (K → AuditSchedule) → AuditSchedule)
    (finish : (Fin n → K) → AuditSchedule)
    (hget : ∀ i k, (∀ v, Valid m (k v)) → Valid m (get i k))
    (hfinish : ∀ value, Valid m (finish value)) :
    Valid m (auditVector n get finish) := by
  induction n with
  | zero => exact hfinish _
  | succ n ih =>
    rw [auditVector]
    apply hget
    intro v
    exact ih (fun i => get i.succ) (fun rest => finish (Fin.cons v rest))
      (fun i => hget i.succ) (fun rest => hfinish (Fin.cons v rest))

theorem valid_auditReadEquation {P : PrimeSpace} {m : Nat} (arity : BasicSpec.validArity P m)
    (t : P.Point) (hits : List (P.Coordinate × P.Point)) (finish : Result P → AuditSchedule)
    (hfinish : ∀ result, Valid m (finish result)) :
    Valid m (auditReadEquation t hits finish) := by
  cases hits with
  | nil => exact hfinish _
  | cons hit rest =>
    simp only [auditReadEquation]
    apply valid_auditVector
    · intro i k hk
      cases (hit :: rest).find? (fun x => decide (x.1 = ⟨hit.1.1, i⟩))
      · exact hk _
      · have d : hit.1.1.val ∣ m - 1 :=
          arity.2 hit.1.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
        exact ⟨d, fun _ => ⟨d, hk⟩⟩
    · exact fun value => hfinish _

private theorem valid_auditRecoveryProgram {P : PrimeSpace} {α : Type} (m : Nat)
    (selected : Option Word) (finish : α → AuditSchedule) (program : Program P α)
    (hfinish : ∀ result, Valid m (finish result)) :
    Valid m (auditRecoveryProgram selected finish program) := by
  induction program with
  | done a => exact hfinish a
  | ask _ _ ih => exact ih

theorem valid_auditRecoveryFrom {P : PrimeSpace} {m : Nat} (arity : BasicSpec.validArity P m)
    (selected : Option Word) (points : List P.Point) (finish : Result P → AuditSchedule)
    (hfinish : ∀ result, Valid m (finish result)) :
    Valid m (auditRecoveryFrom selected points finish) := by
  unfold auditRecoveryFrom
  apply valid_auditRecoveryProgram
  intro missing
  cases missing with
  | nil => exact hfinish _
  | cons anchor rest =>
    apply valid_auditRecoveryProgram
    exact fun hits => valid_auditReadEquation arity anchor hits finish hfinish

theorem valid_linkedAudit {m : Nat} {P : PrimeSpace} (arity : BasicSpec.validArity P m)
    (points : List P.Point) :
    Valid m (linkedAudit P points) :=
  valid_auditRecoveryFrom arity none points _ (fun _ => trivial)

private theorem valid_auditFullness {P : PrimeSpace} (m : Nat) (mask : Word)
    (full missing : AuditSchedule) (points : List P.Point)
    (hfull : Valid m full) (hmissing : Valid m missing) :
    Valid m (auditFullness mask full missing points) := by
  induction points with
  | nil => exact hfull
  | cons x xs ih =>
    intro b
    cases b
    · exact hmissing
    · exact ih

theorem valid_projectedAuditFrom {m : Nat} {P : PrimeSpace} (arity : BasicSpec.validArity P m)
    (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) :
    Valid m (projectedAuditFrom P cs free rows) := by
  induction cs generalizing free rows with
  | nil => trivial
  | cons c cs ih =>
    let s := insert c free
    let Q := projectionSpace P s
    have arityQ : BasicSpec.validArity Q m :=
      (selectLinear (⟨P, arity⟩ : PrimeLinearSpace m) s).validArity
    simp only [projectedAuditFrom, Valid]
    refine ⟨arityQ, fun points => ?_⟩
    apply valid_auditFullness
    · exact ih _ _
    · refine ⟨arityQ, fun batch => ?_⟩
      apply valid_auditRecoveryFrom arityQ
      intro result
      cases result
      · trivial
      · exact ih _ _

theorem valid_projectedAudit {m : Nat} {P : PrimeSpace} (arity : BasicSpec.validArity P m) :
    Valid m (projectedAudit P) := by
  intro b
  cases b
  · trivial
  · exact valid_projectedAuditFrom arity _ _ _

end AuditAgreement
section AuditedCosts

open AffineRecoveryWordsSpec
open TimeModelSpec (Word)
open OracleDriver (WordRoutine)
open FieldArithmeticSpec (Request)
open Polynomial (C X)

open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

/-- Count visits along the path that consumes the supplied Boolean and seed
replies. Each scalar action is one visit with two checked local invocations. -/
def auditedVisits (tape : Nat → Bool) (replies : SeedReplies) :
    AuditSchedule → Nat → Nat → Nat
  | .done _, _, _ => 0
  | .seed P next, i, j => auditedVisits tape replies (next (replies.batch P j)) i (j + 1) + 1
  | .ask _ _ next, i, j => auditedVisits tape replies (next (tape i)) (i + 1) j + 1
  | .scalar p hp op a b next, i, j =>
    letI : Fact p.Prime := ⟨hp⟩
    auditedVisits tape replies (next (op.eval a b)) i j + 1

/-- Uniform local bound for all three action cases, including both scalar
submachine executions and the work of copying the two port words. -/
noncomputable def auditedVisitTime (controller : AuditedController) : Polynomial Nat :=
  C 2 * X + controller.seedCode.code.time + controller.boolCode.code.time +
    controller.dispatchScalarCode.code.time + controller.resumeScalarCode.code.time + 1

private theorem routine_work_le {α : Type} {out : α → Word} {f : Word → α}
    (code : WordRoutine id out f) {w : Word} {size : Nat}
    (fits : w.length ≤ size) : code.work w ≤ code.code.time.eval size :=
  (code.code.outputsFun w).steps_le_m.trans
    (FrameWordScans.polynomial_eval_mono _ fits)

private theorem evaluatedVisitTime (controller : AuditedController) (size : Nat) :
    (auditedVisitTime controller).eval size =
      2 * size + controller.seedCode.code.time.eval size + controller.boolCode.code.time.eval size +
        controller.dispatchScalarCode.code.time.eval size +
        controller.resumeScalarCode.code.time.eval size + 1 := by
  simp [auditedVisitTime]

/-- Bound the actual charged work of an audited run by its visits and the
largest encoded port or reply word. -/
theorem auditedWork_le {controller : AuditedController} {m size : Nat}
    {tape : Nat → Bool} {replies : SeedReplies} {s : AuditSchedule}
    {i j : Nat} {port : Port} {cost : Nat}
    (run : AuditedRuns controller m size tape replies s i j port cost) :
    cost ≤ auditedVisits tape replies s i j * (auditedVisitTime controller).eval size := by
  induction run with
  | done _ => simp [auditedVisits]
  | @seed i j P next saved cost valid smallOut smallIn tail ih =>
    have work := routine_work_le controller.seedCode smallIn
    have first :
        (portWord (.seed (Request.seeds P).encode saved)).length +
          (TimeModelSpec.pairWords (encodeSeedBatch P (replies.batch P j)) saved).length +
          controller.seedCode.work (TimeModelSpec.pairWords (encodeSeedBatch P (replies.batch P j)) saved) + 1 ≤
          (auditedVisitTime controller).eval size := by
      rw [evaluatedVisitTime]
      omega
    rw [auditedVisits, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add first ih).trans_eq (Nat.add_comm _ _)
  | @ask i j selected point saved next cost smallOut smallIn tail ih =>
    have work := routine_work_le controller.boolCode smallIn
    have first :
        (portWord (.ask selected point saved)).length + (tape i :: saved).length +
          controller.boolCode.work (tape i :: saved) + 1 ≤
          (auditedVisitTime controller).eval size := by
      rw [evaluatedVisitTime]
      omega
    rw [auditedVisits, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add first ih).trans_eq (Nat.add_comm _ _)
  | @scalar i j p hp op a b next saved cost valid smallOut smallIn tail ih =>
    have hsize : (Request.field p hp op a b).encode.length ≤ size := by
      simp only [portWord, List.length_cons, TopicsUA.CSP.pairWords_length] at smallOut
      omega
    have dispatch := routine_work_le controller.dispatchScalarCode hsize
    have receive := routine_work_le controller.resumeScalarCode smallIn
    have first :
        (portWord (.scalar (Request.field p hp op a b).encode saved)).length +
          (TimeModelSpec.pairWords (controller.dispatchScalar (Request.field p hp op a b).encode) saved).length +
          controller.dispatchScalarCode.work (Request.field p hp op a b).encode +
          controller.resumeScalarCode.work
            (TimeModelSpec.pairWords (controller.dispatchScalar (Request.field p hp op a b).encode) saved) + 1 ≤
          (auditedVisitTime controller).eval size := by
      rw [evaluatedVisitTime]
      omega
    rw [auditedVisits, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add first ih).trans_eq (Nat.add_comm _ _)

theorem auditedBoundedRun_of_runs (controller : AuditedController) (m : Nat)
    (start : Word → Port) (code : WordRoutine id portWord start) (width visits : Polynomial Nat)
    (input : Word) (schedule : AuditSchedule)
    (visitBound : ∀ tape replies, auditedVisits tape replies schedule 0 0 ≤ visits.eval input.length)
    (runs : ∀ tape replies, ∃ cost, AuditedRuns controller m (width.eval input.length)
      tape replies schedule 0 0 (start input) cost) :
    AuditedBoundedRun controller m start code width
      (X + code.code.time + visits * (auditedVisitTime controller).comp width) input schedule := by
  intro tape replies
  obtain ⟨cost, run⟩ := runs tape replies
  refine ⟨cost, run, ?_⟩
  have hwork := routine_work_le code (w := input) (size := input.length) le_rfl
  have hcost := (auditedWork_le run).trans
    (Nat.mul_le_mul_right _ (visitBound tape replies))
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_comp]
  omega

end AuditedCosts
namespace AuditAgreement

open Affine
open Affine.MembershipQuerySpec (Program Result collect coordinates moves seeds budget)
open AffineRecoveryWordsSpec
open FieldArithmeticSpec (FieldOp)
open TimeModelSpec (Word)

open private length_add_moves from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.MembershipQueries

/-- A visit bound must hold at every index of both reply streams. -/
def Within (n : Nat) (s : AuditSchedule) : Prop :=
  ∀ tape replies i j, auditedVisits tape replies s i j ≤ n

theorem Within.mono {a b : Nat} {s : AuditSchedule} (h : Within a s) (hle : a ≤ b) :
    Within b s :=
  fun tape replies i j => (h tape replies i j).trans hle

private theorem within_auditVector {K : Type} (d : Nat)
    (get : Fin d → (K → AuditSchedule) → AuditSchedule)
    (finish : (Fin d → K) → AuditSchedule) (n : Nat)
    (step : ∀ i k r, (∀ a, Within r (k a)) → Within (2 + r) (get i k))
    (finishBound : ∀ out, Within n (finish out)) :
    Within (2 * d + n) (auditVector d get finish) := by
  induction d with
  | zero =>
    simpa only [auditVector, Nat.mul_zero, Nat.zero_add] using finishBound Fin.elim0
  | succ d ih =>
    simp only [auditVector]
    have h := step 0 _ (2 * d + n) fun a =>
      ih (fun i => get i.succ) (fun as => finish (Fin.cons a as))
        (fun i => step i.succ) (fun as => finishBound (Fin.cons a as))
    exact h.mono (by omega)

private theorem dimension_le_coordinateCount {P : PrimeSpace} (p : P.primes) :
    P.dimension p ≤ (coordinates P).length := by
  rw [ScopedFieldWords.coordinateCount]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : Fin (P.dimension p) => (⟨p, i⟩ : P.Coordinate))
    (fun _ _ h => by simpa using h)

theorem within_auditReadEquation {P : PrimeSpace} (anchor : P.Point)
    (hits : List (P.Coordinate × P.Point)) (finish : Result P → AuditSchedule) (n : Nat)
    (finishBound : ∀ e, Within n (finish e)) :
    Within (2 * (coordinates P).length + n) (auditReadEquation anchor hits finish) := by
  cases hits with
  | nil =>
    exact (finishBound none).mono (by omega)
  | cons hit rest =>
    simp only [auditReadEquation]
    apply Within.mono (a := 2 * P.dimension hit.1.1 + n)
    · apply within_auditVector
      · intro i k r cont
        split
        · exact (cont 0).mono (by omega)
        · rename_i entry heq
          intro tape replies j l
          simp only [auditedVisits, FieldOp.eval]
          have h := cont ((entry.2 hit.1.1 i - anchor hit.1.1 i)⁻¹) tape replies j l
          omega
      · exact fun cs => finishBound (some ⟨hit.1.1, cs, anchor hit.1.1⟩)
    · have dim := dimension_le_coordinateCount hit.1.1
      omega

private theorem within_auditCollect {P : PrimeSpace} {α β : Type}
    (selected : Option Word) (finish : β → AuditSchedule) (point : α → P.Point)
    (answer : Bool) (entries : List α) (cont : List α → Program P β) (n : Nat)
    (finishBound : ∀ kept, Within n (auditRecoveryProgram selected finish (cont kept))) :
    Within (entries.length + n)
      (auditRecoveryProgram selected finish (collect point answer entries cont)) := by
  induction entries generalizing cont with
  | nil => simpa only [collect, List.length_nil, Nat.zero_add] using finishBound []
  | cons entry rest ih =>
    intro tape replies i j
    simp only [collect, auditRecoveryProgram, auditedVisits, List.length_cons]
    have h := ih
      (fun kept => cont (if tape i == answer then entry :: kept else kept))
      (fun kept => finishBound _) tape replies (i + 1) j
    omega

theorem moves_and_seeds_length {P : PrimeSpace} (anchor : P.Point) :
    (moves anchor).length + (seeds P).length = budget P := by
  have h := length_add_moves anchor
  simp only [budget, seeds, List.length_cons, List.length_map]
  omega

private theorem within_auditRecoveryFrom_budget {P : PrimeSpace} (selected : Option Word)
    (points : List P.Point) (finish : Result P → AuditSchedule) (n : Nat)
    (finishBound : ∀ e, Within n (finish e)) :
    Within (points.length + (budget P - (seeds P).length) + 2 * (coordinates P).length + n)
      (auditRecoveryFrom selected points finish) := by
  unfold auditRecoveryFrom
  rw [show points.length + (budget P - (seeds P).length) + 2 * (coordinates P).length + n =
    points.length + ((budget P - (seeds P).length) + (2 * (coordinates P).length + n)) by omega]
  apply within_auditCollect
  intro missing
  cases missing with
  | nil =>
    simpa only [auditRecoveryProgram] using (finishBound none).mono
      (show n ≤ (budget P - (seeds P).length) + (2 * (coordinates P).length + n) by omega)
  | cons anchor rest =>
    simp only [auditRecoveryProgram]
    have h := moves_and_seeds_length anchor
    rw [show budget P - (seeds P).length = (moves anchor).length by omega]
    apply within_auditCollect
    exact fun hits => within_auditReadEquation anchor hits finish n finishBound

theorem within_auditRecoveryFrom {P : PrimeSpace} (selected : Option Word)
    (points : List P.Point) (finish : Result P → AuditSchedule) (n : Nat)
    (finishBound : ∀ e, Within n (finish e)) :
    Within (points.length + budget P + 2 * (coordinates P).length + n)
      (auditRecoveryFrom selected points finish) :=
  (within_auditRecoveryFrom_budget selected points finish n finishBound).mono (by omega)

theorem within_auditRecoveryFrom_capped {P : PrimeSpace} (selected : Option Word)
    (points : List P.Point) (pointsBound : points.length ≤ (seeds P).length)
    (finish : Result P → AuditSchedule) (n : Nat) (finishBound : ∀ e, Within n (finish e)) :
    Within (budget P + 2 * (coordinates P).length + n)
      (auditRecoveryFrom selected points finish) :=
  (within_auditRecoveryFrom_budget selected points finish n finishBound).mono (by
    have h := moves_and_seeds_length (0 : P.Point)
    omega)

theorem within_linkedAudit (P : PrimeSpace) (points : List P.Point) :
    Within (points.length + budget P + 2 * (coordinates P).length) (linkedAudit P points) := by
  simpa only [linkedAudit, Nat.add_zero] using
    within_auditRecoveryFrom none points (fun e => .done (encodeRecovery e)) 0
      (fun _ _ _ _ _ => by simp [auditedVisits])

open scoped BigOperators

theorem within_linkedAudit_input {P : PrimeSpace} {m : Nat}
    (valid : BasicSpec.validArity P m) (points : List P.Point) :
    Within ((m + 2) * (linkedBatchInput P points).length + 1) (linkedAudit P points) := by
  let inputSize := (linkedBatchInput P points).length
  let dim := (coordinates P).length
  have hdim : dim ≤ inputSize := by
    have hspace := ScopedFieldWords.coordinateCount_le_spaceLength P
    rw [← ScopedFieldWords.coordinateCount] at hspace
    change dim ≤ (FieldArithmeticSpec.encodeSpace P).length at hspace
    unfold inputSize linkedBatchInput
    rw [TopicsUA.CSP.pairWords_length]
    exact hspace.trans (by omega)
  have hpoints : points.length ≤ inputSize := by
    unfold inputSize linkedBatchInput encodeSeedBatch FieldArithmeticSpec.encodeList
    simp only [TopicsUA.CSP.pairWords_length, TimeModelSpec.unary,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hbudget : budget P ≤ 1 + dim * (m - 1) := by
    have hm := valid.1
    have hs :
        (∑ c : P.Coordinate, c.1.val) ≤ ∑ _ : P.Coordinate, (m - 1) :=
      Finset.sum_le_sum fun c _ =>
        Nat.le_of_dvd (by omega) (valid.2 c.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt c.2.isLt)))
    rw [budget]
    apply Nat.add_le_add_left
    simpa [dim, ScopedFieldWords.coordinateCount] using hs
  refine (within_linkedAudit P points).mono ?_
  change points.length + budget P + 2 * dim ≤ (m + 2) * inputSize + 1
  have hmul := Nat.mul_le_mul_right (m - 1) hdim
  have hm := valid.1
  have hexpand : (m + 2) * inputSize = inputSize * (m - 1) + 3 * inputSize := by
    calc
      (m + 2) * inputSize = ((m - 1) + 3) * inputSize := by
        rw [show m + 2 = (m - 1) + 3 by omega]
      _ = inputSize * (m - 1) + 3 * inputSize := by
        rw [Nat.add_mul, Nat.mul_comm inputSize]
  rw [hexpand]
  omega

end AuditAgreement
namespace AuditAgreement

open Affine
open Affine.MembershipQuerySpec (Result seeds coordinates budget)
open Affine.LiftingQueriesSpec (ProjectedEquation projectionSpace)
open AffineRecoveryWordsSpec
open FieldArithmeticSpec (encodeSelected encodeSpace encodeList)
open TimeModelSpec (Word unary)
open Polynomial (C X)

private theorem within_of_le {a b : Nat} {s : AuditSchedule} (h : Within a s) (hle : a ≤ b) :
    Within b s :=
  fun tape replies i j => (h tape replies i j).trans hle

private theorem within_seed {P : PrimeSpace} {n : Nat} (next : List P.Point → AuditSchedule)
    (h : ∀ points, points.length ≤ (seeds P).length → Within n (next points)) :
    Within (n + 1) (.seed P next) :=
  fun tape replies i j =>
    Nat.succ_le_succ (h (replies.batch P j) (replies.batchLength P j) tape replies i (j + 1))

private theorem within_fullness {P : PrimeSpace} {n : Nat} (mask : Word)
    (full missing : AuditSchedule) (points : List P.Point)
    (hfull : Within n full) (hmissing : Within n missing) :
    Within (points.length + n) (auditFullness mask full missing points) := by
  induction points with
  | nil => simpa only [auditFullness, List.length_nil, Nat.zero_add] using hfull
  | cons x xs ih =>
    intro tape replies i j
    simp only [auditFullness, auditedVisits, List.length_cons]
    cases h : tape i with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hm := hmissing tape replies (i + 1) j
      omega
    | true =>
      simp only [ite_true]
      have ht := ih tape replies (i + 1) j
      omega

theorem within_projectedAuditFrom {P : PrimeSpace} {m : Nat} (arity : BasicSpec.validArity P m)
    (pending : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) :
    Within (pending.length * (4 + 3 * (coordinates P).length + (coordinates P).length * (m - 1)))
      (projectedAuditFrom P pending free rows) := by
  let d := (coordinates P).length
  let step := 4 + 3 * d + d * (m - 1)
  induction pending generalizing free rows with
  | nil => intro tape replies i j; simp [projectedAuditFrom, auditedVisits]
  | cons c cs ih =>
    let s := insert c free
    let Q := projectionSpace P s
    let mask := encodeSelected P s
    let finish : Result Q → AuditSchedule := fun
      | none => .done (encodeProjection (P := P) none)
      | some e => projectedAuditFrom P cs free (⟨s, e⟩ :: rows)
    let next := cs.length * step
    let missingBound := (1 + d * (m - 1)) + 2 * d + next + 1
    have hq := ambient_bound arity s
    have hs : (seeds Q).length ≤ 1 + d := hq.1
    have hbudget : budget Q ≤ 1 + d * (m - 1) := hq.2
    have hdim : (coordinates Q).length ≤ d := by
      simp only [seeds, List.length_cons, List.length_map] at hs
      omega
    have hfinish (e : Result Q) : Within next (finish e) := by
      cases e with
      | none => intro tape replies i j; exact Nat.zero_le _
      | some e => exact ih free (⟨s, e⟩ :: rows)
    have hmissing : Within missingBound (.seed Q (fun batch =>
        auditRecoveryFrom (some mask) batch finish)) := by
      apply within_seed
      intro batch hb
      refine within_of_le (within_auditRecoveryFrom_capped (some mask) batch hb finish next hfinish) ?_
      omega
    have hfull : Within missingBound (projectedAuditFrom P cs s rows) := by
      refine within_of_le (ih s rows) ?_
      change next ≤ missingBound
      dsimp only [missingBound]
      omega
    have hbody (points : List Q.Point) (hp : points.length ≤ (seeds Q).length) :
        Within (1 + d + missingBound)
          (auditFullness mask (projectedAuditFrom P cs s rows)
            (.seed Q (fun batch => auditRecoveryFrom (some mask) batch finish)) points) :=
      within_of_le (within_fullness _ _ _ points hfull hmissing)
        (Nat.add_le_add_right (hp.trans hs) _)
    have hstep := within_seed _ hbody
    refine within_of_le hstep ?_
    change 1 + d + missingBound + 1 ≤ (cs.length + 1) * step
    rw [Nat.succ_mul]
    change 1 + d + missingBound + 1 ≤ next + step
    dsimp only [missingBound, step]
    omega

theorem within_projectedAudit {P : PrimeSpace} {m : Nat} (arity : BasicSpec.validArity P m) :
    Within ((coordinates P).length * (4 + 3 * (coordinates P).length + (coordinates P).length * (m - 1)) + 1)
      (projectedAudit P) := by
  intro tape replies i j
  simp only [projectedAudit, auditedVisits]
  cases b : tape i
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact Nat.succ_le_succ (within_projectedAuditFrom arity _ ∅ [] tape replies (i + 1) j)

/-- One visit polynomial serves the linked and both projected entry points. -/
noncomputable def visitsPolynomial (m : Nat) : Polynomial Nat :=
  C (m + 2) * X + X * (C 4 + C 3 * X + X * C (m - 1)) + 1

private theorem eval_visitsPolynomial (m n : Nat) :
    (visitsPolynomial m).eval n = (m + 2) * n + n * (4 + 3 * n + n * (m - 1)) + 1 := by
  simp [visitsPolynomial]

private theorem projectedVisits_mono {m entries dim inputSize : Nat}
    (he : entries ≤ inputSize) (hd : dim ≤ inputSize) :
    entries * (4 + 3 * dim + dim * (m - 1)) ≤
      inputSize * (4 + 3 * inputSize + inputSize * (m - 1)) := by
  apply Nat.mul_le_mul he
  have h₁ := Nat.mul_le_mul_left 3 hd
  have h₂ := Nat.mul_le_mul_right (m - 1) hd
  omega

theorem within_linkedAudit_polynomial {P : PrimeSpace} {m : Nat} (arity : BasicSpec.validArity P m)
    (points : List P.Point) :
    Within ((visitsPolynomial m).eval (linkedBatchInput P points).length) (linkedAudit P points) := by
  refine (within_linkedAudit_input arity points).mono ?_
  rw [eval_visitsPolynomial]
  omega

theorem within_projectedAudit_polynomial {P : PrimeSpace} {m : Nat}
    (arity : BasicSpec.validArity P m) :
    Within ((visitsPolynomial m).eval (encodeSpace P).length) (projectedAudit P) := by
  refine (within_projectedAudit arity).mono ?_
  have hc := ScopedFieldWords.coordinateCount_le_spaceLength P
  rw [← ScopedFieldWords.coordinateCount] at hc
  change (coordinates P).length ≤ (encodeSpace P).length at hc
  have h := projectedVisits_mono (m := m) hc hc
  rw [eval_visitsPolynomial]
  omega

theorem within_projectedAuditFrom_polynomial {P : PrimeSpace} {m : Nat}
    (arity : BasicSpec.validArity P m) (pending : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) :
    Within ((visitsPolynomial m).eval (projectedFromInput P pending free rows).length)
      (projectedAuditFrom P pending free rows) := by
  let n := (projectedFromInput P pending free rows).length
  have hp : pending.length ≤ n := by
    unfold n projectedFromInput encodeList
    simp only [List.length_append, unary, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hd : (coordinates P).length ≤ n := by
    have hc := ScopedFieldWords.coordinateCount_le_spaceLength P
    rw [← ScopedFieldWords.coordinateCount] at hc
    change (coordinates P).length ≤ (encodeSpace P).length at hc
    apply hc.trans
    unfold n projectedFromInput
    simp only [List.length_append]
    omega
  have h := projectedVisits_mono (m := m) hp hd
  refine (within_projectedAuditFrom arity pending free rows).mono ?_
  change _ ≤ (visitsPolynomial m).eval n
  rw [eval_visitsPolynomial]
  omega

end AuditAgreement
namespace ScalarClosure

open TimeModelSpec (Word pairWords unpairWords optionalPair separatePair polyTime)
open AffineRecoveryWordsSpec (Port portWord AuditedController)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)

/-- Decode only scalar-port payloads. Other port tags remain as they are. -/
def scalarPayload : Word → Option Word
  | true :: false :: true :: tail => some tail
  | _ => none

private def matchScalarPrefix (seen : Word) : Option Word :=
  if seen = [true, false, true] then some [] else none

private def optWord (p : Option Word) : Word := (p.map (true :: ·)).getD []

theorem scalarPayload_time : polyTime id optWord scalarPayload := by
  have ht := BoundedPrefix.time 3 0 matchScalarPrefix (fun seen answer _ h => by
    by_cases he : seen = [true, false, true]
    · simp only [matchScalarPrefix, he, ite_true, Option.some.injEq] at h
      subst answer
      rfl
    · simp [matchScalarPrefix, he] at h)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => cases a <;> rfl
    | cons b w =>
      cases w with
      | nil => cases a <;> cases b <;> rfl
      | cons c w => cases a <;> cases b <;> cases c <;> rfl


open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem bitPrefix_time (b : Bool) : polyTime (id : Word → Word) id (List.cons b) := by
  exact FrameEncoding.TableReplyParts.prependTime [b]

def completeScalar (C : AuditedController) (args : Word × Word) : Word :=
  portWord (C.resumeScalar (pairWords (C.dispatchScalar args.1) args.2))

theorem completeScalar_time (C : AuditedController) :
    polyTime separatePair id (completeScalar C) := by
  have hd : polyTime id id C.dispatchScalar := ⟨C.dispatchScalarCode.code, ⟨C.dispatchScalarCode.finiteAlphabet⟩⟩
  have hr : polyTime id portWord C.resumeScalar := ⟨C.resumeScalarCode.code, ⟨C.resumeScalarCode.finiteAlphabet⟩⟩
  have hh := polyTime_comp
    (polyTime_comp (RetainedPair.mapLeft hd) TopicsUA.CSP.pairWords_polyTime) hr
  exact reencode (id : Word × Word → Word × Word) (ea := separatePair) (eb := portWord)
    (fun _ => rfl) (fun _ => rfl) hh

private def scalarArg (w : Word) : Option (Word × Word) :=
  (scalarPayload w).bind unpairWords

private def scalarCandidate (C : AuditedController) (w : Word) : Word :=
  ((scalarArg w).map (fun x => false :: completeScalar C x)).getD []

private theorem scalarCandidate_time (C : AuditedController) : polyTime id id (scalarCandidate C) := by
  have handler : polyTime separatePair id (fun x => false :: completeScalar C x) :=
    polyTime_comp (completeScalar_time C) (bitPrefix_time false)
  have decode : polyTime id id
      (fun w => ((unpairWords w).map fun x => false :: completeScalar C x).getD []) :=
    polyTime_comp TopicsUA.CSP.unpairWords_polyTime
      (reencode (id : Option (Word × Word) → Option (Word × Word))
        (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional handler))
  have ht := polyTime_comp scalarPayload_time (RetainedPair.runOptional decode)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  simp only [scalarCandidate, scalarArg, Function.comp_apply, id_eq]
  cases scalarPayload w <;> rfl

/-- A single scalar action over encoded ports. Words not carrying a complete
scalar request pass through unchanged. The finalizer rejects scalar ports that
still remain after the bounded loop. -/
def advanceWord (C : AuditedController) (w : Word) : Word :=
  ((scalarArg w).map (completeScalar C)).getD w

theorem advanceWord_time (C : AuditedController) : polyTime id id (advanceWord C) := by
  have hc := polyTime_comp (scalarCandidate_time C) (FrameEncoding.ControlSummary.replyOr_polyTime [true])
  have pair := RetainedPair.fanout (bitPrefix_time false) hc
  have ht := polyTime_comp (polyTime_comp pair RetainedPair.selectPayloadTime) tail_time
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases h : scalarArg w with
  | none => simp [advanceWord, scalarCandidate, h, FrameEncoding.ControlSummary.replyOr,
      RetainedPair.selectPayload, Function.comp_apply]
  | some args => simp [advanceWord, scalarCandidate, h, FrameEncoding.ControlSummary.replyOr,
      RetainedPair.selectPayload, Function.comp_apply]

def advancePort (C : AuditedController) : Port → Port
  | .scalar request saved => C.resumeScalar (pairWords (C.dispatchScalar request) saved)
  | other => other

theorem advanceWord_portWord (C : AuditedController) (port : Port) :
    advanceWord C (portWord port) = portWord (advancePort C port) := by
  cases port <;> simp [advanceWord, scalarArg, scalarPayload, portWord, advancePort,
    completeScalar, TopicsUA.CSP.unpairWords_pair]

theorem advancePort_time (C : AuditedController) : polyTime portWord portWord (advancePort C) :=
  reencode portWord (fun _ => rfl) (fun p => (advanceWord_portWord C p).symm) (advanceWord_time C)

end ScalarClosure
namespace ScalarClosure

open TimeModelSpec (Word unary readUnary separatePair pairWords polyTime)
open AffineRecoveryWordsSpec (Port portWord VisiblePort visibleWord AuditedController closeScalars)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private FrameEncoding.TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- The unary bit length is obtained from the checked length-delimited encoder. -/
theorem unaryLength_time : polyTime (id : Word → Word) id (fun w => unary w.length) := by
  have h := polyTime_comp RetainedPair.frameReportTime FrameEncoding.DomainHeader.unaryPrefixTime
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  have hr : readUnary (pairWords w []) = some (w.length, w) :=
    readUnary_exact.mpr (by simp [TimeModelSpec.pairWords, unary, List.append_assoc])
  simp [FrameEncoding.DomainHeader.unaryPrefix, hr, Function.comp_apply]

private def acceptLengthPrefix : Word → Option Word
  | [true, false, _] => some []
  | _ => none

private theorem acceptLengthPrefix_eq (x : Ordering) :
    BoundedPrefix.reply 3 acceptLengthPrefix (true :: FrameWordScansSpec.orderCode x) =
      if x = .gt then [] else [true] := by cases x <;> rfl

def weightedWord (p : Nat × Word) : Word :=
  separatePair (unary p.1, p.2)

private def sizeGuard (p : Nat × Word) : Word :=
  if p.2.length ≤ p.1 then p.2 else []

private theorem sizeGuard_time : polyTime weightedWord id sizeGuard := by
  have hl : polyTime separatePair id (fun p : Word × Word => p.2) :=
    RetainedPair.secondTime
  have hcompare : polyTime id id FrameWordScansSpec.compareIdentifiers :=
    RetainedPair.forget FrameWordScans.compareIdentifiersTime
  have hprefix : polyTime id id (BoundedPrefix.reply 3 acceptLengthPrefix) :=
    BoundedPrefix.time 3 0 acceptLengthPrefix (fun seen answer _ he => by
      unfold acceptLengthPrefix at he
      split at he
      · cases he; rfl
      · contradiction)
  have ht := polyTime_comp
    (polyTime_comp (RetainedPair.mapLeft unaryLength_time) RetainedPair.concatTime)
    (polyTime_comp hcompare hprefix)
  have gate : polyTime weightedWord id
      (fun p => BoundedPrefix.reply 3 acceptLengthPrefix
        (FrameWordScansSpec.compareIdentifiers (unary p.2.length ++ unary p.1))) := by
    have hh := polyTime_comp RetainedPair.swapTime ht
    exact reencode (fun p : Nat × Word => (unary p.1, p.2)) (fun _ => rfl) (fun _ => rfl) hh
  have hkeep : polyTime weightedWord id Prod.snd :=
    reencode (fun p : Nat × Word => (unary p.1, p.2)) (fun _ => rfl) (fun _ => rfl) hl
  have hout := polyTime_comp (RetainedPair.fanout hkeep gate) RetainedPair.selectPayloadTime
  apply reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) ?_ hout
  rintro ⟨n, w⟩
  have ha : readUnary (unary w.length ++ unary n) = some (w.length, unary n) :=
    readUnary_exact.mpr rfl
  have hb : readUnary (unary n) = some (n, []) :=
    readUnary_exact.mpr (by simp)
  simp only [Function.comp_apply, id_eq, FrameWordScansSpec.compareIdentifiers,
    FrameWordScansSpec.reply, ha, hb, pure, bind, Option.bind_some, acceptLengthPrefix_eq,
    RetainedPair.selectPayload, sizeGuard]
  by_cases le : w.length ≤ n
  · have hng : compare w.length n ≠ .gt := Nat.compare_ne_gt.mpr le
    simp [le, hng]
  · have hg : compare w.length n = .gt := Nat.compare_eq_gt.mpr (Nat.lt_of_not_ge le)
    simp [le, hg]

private def guardedAdvance (C : AuditedController) (p : Nat × Word) : Nat × Word :=
  (p.1, sizeGuard (p.1, advanceWord C (sizeGuard p)))

private theorem guardedAdvance_time (C : AuditedController) :
    polyTime weightedWord weightedWord (guardedAdvance C) := by
  have raw {f : Nat × Word → Word} (hf : polyTime weightedWord id f) :
      polyTime weightedWord weightedWord (fun p => (p.1, f p)) := by
    have hfirst : polyTime weightedWord id (fun p => unary p.1) :=
      reencode (fun p : Nat × Word => (unary p.1, p.2)) (fun _ => rfl) (fun _ => rfl)
        (polyTime_comp RetainedPair.swapTime RetainedPair.secondTime)
    exact reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout hfirst hf)
  have mid := raw (polyTime_comp sizeGuard_time (advanceWord_time C))
  exact raw (polyTime_comp mid sizeGuard_time)

private theorem guardedAdvance_snd_le (C : AuditedController) (p : Nat × Word) :
    (guardedAdvance C p).2.length ≤ p.1 := by
  change (sizeGuard (p.1, advanceWord C (sizeGuard p))).length ≤ p.1
  rw [sizeGuard]
  split
  · assumption
  · exact Nat.zero_le _

private theorem guardedIterate_fst (C : AuditedController) (i : Nat) (p : Nat × Word) :
    ((guardedAdvance C)^[i] p).1 = p.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', guardedAdvance, ih]

private theorem guardedIterate_size (C : AuditedController) (i : Nat) (p : Nat × Word) :
    (weightedWord ((guardedAdvance C)^[i] p)).length ≤
      3 * (weightedWord p).length + 3 := by
  cases i with
  | zero => simp; omega
  | succ i =>
    have hs := guardedAdvance_snd_le C ((guardedAdvance C)^[i] p)
    rw [guardedIterate_fst] at hs
    have hpre : p.1 ≤ (weightedWord p).length := by
      simp [weightedWord, TopicsUA.CSP.separatePair_length, unary]
      omega
    rw [Function.iterate_succ_apply']
    simp only [weightedWord, TopicsUA.CSP.separatePair_length, unary, List.length_append,
      List.length_replicate, List.length_singleton, guardedAdvance, guardedIterate_fst]
    change (sizeGuard (_,_)).length ≤ _ at hs
    rw [guardedIterate_fst] at hs
    omega

def loopInput (p : Nat × (Nat × Word)) : Word :=
  CountedWordLoop.encodeWith weightedWord p

private theorem guardedIterate_time (C : AuditedController) :
    polyTime loopInput weightedWord (fun p => (guardedAdvance C)^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime (guardedAdvance_time C) (3 * Polynomial.X + 3)
  intro n w i hi
  have hb := guardedIterate_size C i w
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  simp only [CountedWordLoop.encodeWith, List.length_append]
  omega

private def eraseScalarWord (w : Word) : Word :=
  if (scalarPayload w).isSome then [] else w

private theorem eraseScalarWord_time : polyTime id id eraseScalarWord := by
  have hfalse : polyTime (id : Word → Word) id (fun _ => [false]) :=
    FrameEncoding.TableReplyParts.constantTime [false]
  have hc := polyTime_comp scalarPayload_time (RetainedPair.runOptional hfalse)
  have hg := polyTime_comp hc (FrameEncoding.ControlSummary.replyOr_polyTime [true])
  have hp := RetainedPair.fanout (bitPrefix_time false) hg
  have ht := polyTime_comp (polyTime_comp hp RetainedPair.selectPayloadTime) tail_time
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases h : scalarPayload w <;>
    simp [h, eraseScalarWord, FrameEncoding.ControlSummary.replyOr, RetainedPair.selectPayload,
      Function.comp_apply]

private def finishWord (p : Nat × Word) : Word :=
  eraseScalarWord (sizeGuard p)

private theorem finishWord_time : polyTime weightedWord id finishWord :=
  polyTime_comp sizeGuard_time eraseScalarWord_time

def closeWord (C : AuditedController) (p : Nat × (Nat × Word)) : Word :=
  finishWord ((guardedAdvance C)^[p.1] p.2)

/-- Checked iteration over a unary fuel and unary width. The width guard is
applied on every transition, so no malformed input can cause iterated
polynomial growth of intermediate words. -/
theorem closeWord_time (C : AuditedController) :
    polyTime loopInput id (closeWord C) :=
  polyTime_comp (guardedIterate_time C) finishWord_time

private theorem sizeGuard_of_le {n : Nat} {w : Word} (h : w.length ≤ n) :
    sizeGuard (n, w) = w := by simp [sizeGuard, h]

private theorem sizeGuard_of_gt {n : Nat} {w : Word} (h : n < w.length) :
    sizeGuard (n, w) = [] := by simp [sizeGuard, Nat.not_le_of_gt h]

@[simp] private theorem guardedAdvance_nil (C : AuditedController) (n : Nat) :
    guardedAdvance C (n, []) = (n, []) := by
  simp [guardedAdvance, sizeGuard, advanceWord, scalarArg, scalarPayload]

private theorem closeWord_nil (C : AuditedController) (fuel width : Nat) :
    closeWord C (fuel, width, []) = [] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simpa [closeWord, Function.iterate_succ_apply, guardedAdvance_nil] using ih

private theorem closeWord_succ (C : AuditedController) (fuel width : Nat) (w : Word) :
    closeWord C (fuel + 1, width, w) =
      closeWord C (fuel, guardedAdvance C (width, w)) := by
  simp [closeWord, Function.iterate_succ_apply]

private theorem closeWord_big (C : AuditedController) (fuel width : Nat) (w : Word)
    (h : width < w.length) :
    closeWord C (fuel, width, w) = [] := by
  cases fuel with
  | zero => simp [closeWord, finishWord, sizeGuard_of_gt h, eraseScalarWord, scalarPayload]
  | succ f =>
    have he : guardedAdvance C (width, w) = (width, []) := by
      unfold guardedAdvance
      rw [sizeGuard_of_gt h]
      simp [sizeGuard, advanceWord, scalarArg, scalarPayload]
    rw [closeWord_succ, he, closeWord_nil]

private theorem eraseScalarWord_match (p : Port) :
    eraseScalarWord (portWord p) =
      match p with
      | .done r => visibleWord (some (.done r))
      | .seed req saved => visibleWord (some (.seed req saved))
      | .ask sel point saved => visibleWord (some (.ask sel point saved))
      | .scalar .. => [] := by cases p <;> rfl

private theorem closeWord_fixed (C : AuditedController) (fuel width : Nat) (w : Word)
    (h : w.length ≤ width) (hf : advanceWord C w = w) :
    closeWord C (fuel, width, w) = eraseScalarWord w := by
  have he : guardedAdvance C (width, w) = (width, w) := by
    simp [guardedAdvance, sizeGuard_of_le h, hf]
  induction fuel with
  | zero => simp [closeWord, finishWord, sizeGuard_of_le h]
  | succ f ih => rw [closeWord_succ, he, ih]

theorem closeWord_eq (C : AuditedController) (fuel width : Nat) (p : Port) :
    closeWord C (fuel, width, portWord p) = visibleWord (closeScalars C width fuel p) := by
  induction fuel generalizing p with
  | zero =>
    by_cases hw : width < (portWord p).length
    · rw [closeWord_big C 0 width _ hw]
      cases p <;> simp [closeScalars, hw, visibleWord]
    · have hle : (portWord p).length ≤ width := Nat.le_of_not_lt hw
      rw [show closeWord C (0, width, portWord p) = eraseScalarWord (portWord p) by
        simp [closeWord, finishWord, sizeGuard_of_le hle]]
      cases p <;> simp only [closeScalars, hw, ite_false, eraseScalarWord_match, visibleWord]
  | succ n ih =>
    by_cases hw : width < (portWord p).length
    · rw [closeWord_big C (n + 1) width _ hw]
      cases p <;> simp [closeScalars, hw, visibleWord]
    · have hle : (portWord p).length ≤ width := Nat.le_of_not_lt hw
      have hfixed (h : advancePort C p = p) :
          closeWord C (n + 1, width, portWord p) = eraseScalarWord (portWord p) :=
        closeWord_fixed C _ _ _ hle (by rw [advanceWord_portWord, h])
      cases p with
      | done r => rw [hfixed rfl, eraseScalarWord_match]; simp [closeScalars, hw]
      | ask s p st => rw [hfixed rfl, eraseScalarWord_match]; simp [closeScalars, hw]
      | seed r st => rw [hfixed rfl, eraseScalarWord_match]; simp [closeScalars, hw]
      | scalar r st =>
        let next := C.resumeScalar (pairWords (C.dispatchScalar r) st)
        have hs : guardedAdvance C (width, portWord (.scalar r st)) =
            (width, sizeGuard (width, portWord next)) := by
          simp only [guardedAdvance, sizeGuard_of_le hle, advanceWord_portWord]
          rfl
        rw [closeWord_succ, hs]
        change closeWord C (n, width, sizeGuard (width, portWord next)) =
          visibleWord (if width < (portWord (.scalar r st)).length then none else
            closeScalars C width n next)
        rw [ite_eq_right hw]
        by_cases hb : width < (portWord next).length
        · rw [sizeGuard_of_gt hb, closeWord_nil, ← ih, closeWord_big C n width _ hb]
        · rw [sizeGuard_of_le (Nat.le_of_not_lt hb), ih]

/-- The total checked scalar transducer, with a typed input record containing
unary fuel, unary width and the initial encoded port. -/
theorem closeScalars_time (C : AuditedController) :
    polyTime (fun p : Nat × (Nat × Port) => loopInput (p.1, p.2.1, portWord p.2.2))
      visibleWord (fun p => closeScalars C p.2.1 p.1 p.2.2) :=
  reencode (fun p : Nat × (Nat × Port) => (p.1, p.2.1, portWord p.2.2))
    (fun _ => rfl) (fun p => (closeWord_eq C p.1 p.2.1 p.2.2).symm) (closeWord_time C)

end ScalarClosure
namespace ScalarClosure

open TimeModelSpec (Word unary separatePair polyTime)
open AffineRecoveryWordsSpec (Port portWord visibleWord AuditedController closeScalars)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)
open private FrameEncoding.TableReplyParts.prependTime FrameEncoding.TableReplyParts.constantTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding


/-- Evaluating the two fixed natural-coefficient polynomials and installing
their unary budgets is itself a checked word computation. -/
theorem closeScalars_eval_time (C : AuditedController) (fuel width : Polynomial Nat) :
    polyTime (fun p : Nat × Port => separatePair (unary p.1, portWord p.2)) visibleWord
      (fun p => closeScalars C (width.eval p.1) (fuel.eval p.1) p.2) := by
  let input (p : Nat × Port) := separatePair (unary p.1, portWord p.2)
  let augmented (p : Nat × Port) := (fuel.eval p.1, width.eval p.1, p.2)
  let augWord (p : Nat × (Nat × Port)) := loopInput (p.1, p.2.1, portWord p.2.2)
  have hfirst (p : Polynomial Nat) : polyTime input id (fun n => unary (p.eval n.1)) := by
    have hfst : polyTime input unary Prod.fst :=
      reencode (fun r : Nat × Port => (unary r.1, portWord r.2)) (fun _ => rfl)
        (fun _ => rfl) (polyTime_comp RetainedPair.swapTime RetainedPair.secondTime)
    exact reencode (id : Nat × Port → Nat × Port) (ea := input) (eb := unary)
      (fun _ => rfl) (fun _ => rfl) (polyTime_comp hfst (UnaryPolynomial.eval_time p))
  have hWidth : polyTime input id (fun n => weightedWord (width.eval n.1, portWord n.2)) := by
    have keep : polyTime input id (fun n => portWord n.2) :=
      reencode (fun r : Nat × Port => (unary r.1, portWord r.2)) (fun _ => rfl)
        (fun _ => rfl) RetainedPair.secondTime
    exact reencode (id : Nat × Port → Nat × Port) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (hfirst width) keep)
  have hPrep : polyTime input augWord augmented := by
    have h := polyTime_comp (RetainedPair.fanout (hfirst fuel) hWidth) RetainedPair.concatTime
    exact reencode (id : Nat × Port → Nat × Port) (ea := input) (eb := id)
      (fun _ => rfl) (fun _ => rfl) h
  exact polyTime_comp hPrep (closeScalars_time C)

end ScalarClosure
namespace ScalarClosure

open TimeModelSpec (Word unary separatePair optionalPair polyTime)
open AffineRecoveryWordsSpec (Port portWord VisiblePort visibleWord closedWord AuditedController closeScalars closeCall closeEntry)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)

private def markPrefix : Word → Option Word
  | [b] => some [b]
  | _ => none

private def markNonempty : Word → Word
  | [] => []
  | b :: tail => true :: b :: tail

private theorem markNonempty_time : polyTime id id markNonempty := by
  have ht := BoundedPrefix.time 1 1 markPrefix (fun seen answer _ h => by
    unfold markPrefix at h
    split at h
    · cases h; rfl
    · contradiction)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases w <;> rfl

private def startedOutput (p : Nat × Option VisiblePort) : Word :=
  separatePair (unary p.1, visibleWord p.2)

private theorem carryLength_time :
    polyTime startedOutput closedWord (fun p => p.2.map fun port => (p.1, port)) := by
  let marked (p : Word × Option VisiblePort) :=
    separatePair (p.1, FrameEncodingSpec.frameReply (p.2.map fun port => visibleWord (some port)))
  have hmark : polyTime startedOutput marked (fun p => (unary p.1, p.2)) := by
    have ht := RetainedPair.mapRight false markNonempty_time
    apply reencode (fun p : Nat × Option VisiblePort => (unary p.1, visibleWord p.2))
      (fun _ => rfl) ?_ ht
    rintro ⟨n, p⟩
    cases p with
    | none => rfl
    | some p => cases p <;> rfl
  have hpromote : polyTime marked optionalPair
      (fun p => p.2.map fun port => (p.1, visibleWord (some port))) :=
    RetainedPair.promoteEncodedTime (fun port => visibleWord (some port))
  let concat (o : Option (Word × Word)) := (o.map fun (x, y) => x ++ y).getD []
  have hconcat : polyTime optionalPair id concat := by
    apply reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun x => by cases x <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional RetainedPair.concatTime)
  have ht := polyTime_comp (polyTime_comp hmark hpromote) hconcat
  apply reencode (id : Nat × Option VisiblePort → Nat × Option VisiblePort) (fun _ => rfl) ?_ ht
  rintro ⟨n, p⟩
  cases p <;> rfl

/-- Install the bounded scalar loop and then attach the retained input length
to its visible output. The scalar stages are wholly inside this routine. -/
theorem closeCall_time (C : AuditedController) (fuel width : Polynomial Nat) :
    polyTime (fun p : Nat × Port => separatePair (unary p.1, portWord p.2)) closedWord
      (fun p => closeCall C fuel width p.1 p.2) := by
  let input (p : Nat × Port) := separatePair (unary p.1, portWord p.2)
  have hfst : polyTime input unary Prod.fst :=
    reencode (fun p : Nat × Port => (unary p.1, portWord p.2)) (fun _ => rfl)
      (fun _ => rfl) (polyTime_comp RetainedPair.swapTime RetainedPair.secondTime)
  have h := RetainedPair.fanout hfst (closeScalars_eval_time C fuel width)
  have hp : polyTime input startedOutput
      (fun p => (p.1, closeScalars C (width.eval p.1) (fuel.eval p.1) p.2)) :=
    reencode (id : Nat × Port → Nat × Port) (fun _ => rfl) (fun _ => rfl) h
  exact polyTime_comp hp carryLength_time

/-- Install the guarded scalar loop after any checked entry transducer. -/
theorem closeEntry_time (C : AuditedController) (fuel width : Polynomial Nat)
    (openCall : Word → Port) (hopen : polyTime id portWord openCall) :
    polyTime id closedWord (closeEntry C fuel width openCall) := by
  let layout (p : Nat × Port) := separatePair (unary p.1, portWord p.2)
  have hprep : polyTime (id : Word → Word) layout (fun w => (w.length, openCall w)) :=
    reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout unaryLength_time hopen)
  exact polyTime_comp hprep (closeCall_time C fuel width)

end ScalarClosure
namespace ScalarClosure

open AffineRecoveryWordsSpec
open TimeModelSpec (Word unary readUnary unpairWords pairWords separatePair optionalPair polyTime)
open OracleDriver (WordRoutine)
open FrameEncoding
open FrameWordScans (polyTime_comp)

open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def portInput (p : Nat × Port) : Word :=
  separatePair (unary p.1, portWord p.2)

private def sizedWord (p : Nat × Word) : Word :=
  separatePair (unary p.1, p.2)

private def separateReply (saved : Word × Word) : Option (Word × Nat × Word) :=
  (readUnary saved.2).map (fun p => (saved.1, p.1, p.2))

private def replyFieldWord (parts : Word × Nat × Word) : Word :=
  separatePair (parts.1, separatePair (unary parts.2.1, parts.2.2))

private def optionalEncoding {α : Type} (e : α → Word) (p : Option α) : Word :=
  (p.map fun a => true :: e a).getD []

private theorem separateReply_time :
    polyTime separatePair (optionalEncoding replyFieldWord) separateReply := by
  have hread : polyTime id id (unarySplitWord ∘ readUnary) :=
    RetainedPair.reencode (id : Word → Word) (eb := unarySplitWord) (ed := id)
      (fun _ => rfl) (fun _ => rfl) readUnary_time
  let code (p : Word × Option (Nat × Word)) : Word :=
    separatePair (p.1, unarySplitWord p.2)
  have hp : polyTime separatePair code (fun p : Word × Word => (p.1, readUnary p.2)) := by
    apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
      (RetainedPair.mapRight false hread)
    intro p
    rfl
  have hm : polyTime code (optionalEncoding replyFieldWord)
      (fun p : Word × Option (Nat × Word) => p.2.map (fun q => (p.1, q.1, q.2))) := by
    apply RetainedPair.reencode (id : Word × Option (Nat × Word) → Word × Option (Nat × Word)) ?_ ?_
      (RetainedPair.promoteEncodedTime sizedWord)
    · rintro ⟨reply, p⟩
      cases p <;> rfl
    · rintro ⟨reply, p⟩
      cases p <;> rfl
  exact polyTime_comp hp hm

private def reassemble (seed : Bool) (p : Word × Nat × Word) : Nat × Word :=
  (p.2.1, if seed then pairWords p.1 p.2.2 else p.1 ++ p.2.2)

private theorem reassemble_time (seed : Bool) :
    polyTime replyFieldWord sizedWord (reassemble seed) := by
  have head := ScopeMask.pairFirst (id : Word → Word) sizedWord
  have tail := ScopeMask.pairSecond (id : Word → Word) sizedWord
  have hlen := polyTime_comp tail (ScopeMask.pairFirst unary (id : Word → Word))
  have hcore := polyTime_comp tail (ScopeMask.pairSecond unary (id : Word → Word))
  have hp := RetainedPair.fanout head hcore
  cases seed with
  | false =>
    have h := RetainedPair.fanout hlen (polyTime_comp hp RetainedPair.concatTime)
    exact RetainedPair.reencode (id : (Word × Nat × Word) → _) (eb := separatePair)
      (ed := sizedWord) (fun _ => rfl) (fun _ => rfl) h
  | true =>
    have h := RetainedPair.fanout hlen (polyTime_comp hp CSP.pairWords_polyTime)
    exact RetainedPair.reencode (id : (Word × Nat × Word) → _) (eb := separatePair)
      (ed := sizedWord) (fun _ => rfl) (fun _ => rfl) h

private def replyPair (seed : Bool) (input : Word) : Option (Word × Word) :=
  if seed then unpairWords input else unpairWords (unary 1 ++ input)

private theorem replyPair_time (seed : Bool) :
    polyTime id optionalPair (replyPair seed) := by
  cases seed
  · change polyTime id optionalPair (unpairWords ∘ fun w => unary 1 ++ w)
    exact polyTime_comp (g := unpairWords) (TableReplyParts.prependTime (unary 1))
      CSP.unpairWords_polyTime
  · exact CSP.unpairWords_polyTime

private theorem closedReceiver_time (C : AuditedController) (fuel width : Polynomial Nat)
    (isSeed : Bool) (f : Word → Port) (hf : polyTime id portWord f) :
    polyTime id closedWord (fun input =>
      ((replyPair isSeed input).bind separateReply).bind (fun parts =>
        let q := reassemble isSeed parts
        closeCall C fuel width q.1 (f q.2))) := by
  have parse :
      polyTime id (optionalEncoding replyFieldWord) (fun input =>
        (replyPair isSeed input).bind separateReply) := by
    have hs := RetainedPair.runOptional separateReply_time
    have liftParse :
        polyTime optionalPair (optionalEncoding replyFieldWord)
          (fun p : Option (Word × Word) => p.bind separateReply) := by
      apply RetainedPair.reencode (id : Option (Word × Word) → _) (eb := id) ?_ ?_ hs
      · intro p
        cases p <;> rfl
      · intro p
        cases p <;> rfl
    exact polyTime_comp (replyPair_time isSeed) liftParse
  have ready : polyTime sizedWord portInput (fun p : Nat × Word => (p.1, f p.2)) := by
    have hl := ScopeMask.pairFirst unary (id : Word → Word)
    have hr := polyTime_comp (ScopeMask.pairSecond unary (id : Word → Word)) hf
    exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hl hr)
  have hc := polyTime_comp (polyTime_comp (reassemble_time isSeed) ready) (closeCall_time C fuel width)
  have hclosed := RetainedPair.runOptional hc
  have hjoin : polyTime (optionalEncoding replyFieldWord) closedWord
      (fun p : Option (Word × Nat × Word) => p.bind (fun parts =>
        let q := reassemble isSeed parts
        closeCall C fuel width q.1 (f q.2))) := by
    apply RetainedPair.reencode id (fun _ => rfl) ?_ hclosed
    intro p
    cases p <;> rfl
  exact polyTime_comp parse hjoin

theorem closeSeedReply_time (C : AuditedController) (fuel width : Polynomial Nat)
    (hf : polyTime id portWord C.resumeSeed) :
    polyTime id closedWord (closeSeedReply C fuel width) := by
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (closedReceiver_time C fuel width true C.resumeSeed hf)
  intro w
  cases hp : unpairWords w with
  | none => simp [closeSeedReply, replyPair, hp]
  | some pair =>
    obtain ⟨reply, saved⟩ := pair
    cases hr : readUnary saved with
    | none => simp [closeSeedReply, replyPair, hp, separateReply, hr]
    | some q => obtain ⟨n, tail⟩ := q
                simp [closeSeedReply, replyPair, hp, separateReply, hr, reassemble]

private theorem replyPair_bool_cons (b : Bool) (w : Word) :
    replyPair false (b :: w) = some ([b], w) := by
  have h : unary 1 ++ (b :: w) = pairWords [b] w := rfl
  simp [replyPair, h, CSP.unpairWords_pair]

theorem closeBoolReply_time (C : AuditedController) (fuel width : Polynomial Nat)
    (hf : polyTime id portWord C.resumeBool) :
    polyTime id closedWord (closeBoolReply C fuel width) := by
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (closedReceiver_time C fuel width false C.resumeBool hf)
  intro w
  cases w with
  | nil => rfl
  | cons b saved =>
    simp only [id_eq]
    rw [replyPair_bool_cons b saved]
    cases hr : readUnary saved with
    | none => simp [closeBoolReply, separateReply, hr]
    | some q => obtain ⟨n, tail⟩ := q
                simp [closeBoolReply, separateReply, hr, reassemble]

end ScalarClosure
section ClosedCosts

open AffineRecoveryWordsSpec
open TimeModelSpec (Word pairWords readUnary unary)
open OracleDriver (WordRoutine)
open Polynomial (C X)

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

@[simp] theorem closeSeedReply_encode (controller : AuditedController)
    (fuel width : Polynomial Nat) (reply saved : Word) (n : Nat) :
    closeSeedReply controller fuel width (pairWords reply (unary n ++ saved)) =
      closeCall controller fuel width n (controller.resumeSeed (pairWords reply saved)) := by
  simp [closeSeedReply, CSP.unpairWords_pair, readUnary_encode]

@[simp] theorem closeBoolReply_encode (controller : AuditedController)
    (fuel width : Polynomial Nat) (reply : Bool) (saved : Word) (n : Nat) :
    closeBoolReply controller fuel width (reply :: (unary n ++ saved)) =
      closeCall controller fuel width n (controller.resumeBool (reply :: saved)) := by
  simp [closeBoolReply, readUnary_encode]

private theorem closedWord_length (outward : VisiblePort) (n : Nat) :
    (closedWord (some (n, outward))).length = (portWord outward.toPort).length + n + 1 := by
  simp only [closedWord, visibleWord, List.length_append, TimeModelSpec.unary, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem retained_seed_argument (rep saved : Word) (n : Nat) :
    (pairWords rep (unary n ++ saved)).length = (pairWords rep saved).length + n + 1 := by
  simp only [CSP.pairWords_length, List.length_append, TimeModelSpec.unary, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem retained_bool_argument (rep : Bool) (saved : Word) (n : Nat) :
    (rep :: (unary n ++ saved)).length = (rep :: saved).length + n + 1 := by
  simp only [List.length_cons, List.length_append, TimeModelSpec.unary, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- Preserve the entire accumulated audit, with scalars consumed by the checked
outward routines. The unary counter sets the same guards on every resumption. -/
theorem closedRuns_of_auditedRuns {controller : AuditedController}
    (K : ClosedController controller) {m size : Nat} {tape : Nat → Bool} {replies : SeedReplies}
    {schedule : AuditSchedule} {i j : Nat} {port : Port} {openCost : Nat}
    (r : AuditedRuns controller m size tape replies schedule i j port openCost)
    (n : Nat) (width : size ≤ K.width.eval n) :
    auditedVisits tape replies schedule i j ≤ K.fuel.eval n →
    ∀ left, auditedVisits tape replies schedule i j ≤ left →
    ∃ cost, ClosedRuns K (size + n + 1) n tape replies schedule i j
      ((closeScalars controller (K.width.eval n) left port).map (fun outward => (n, outward))) cost := by
  induction r with
  | @done i j result hout =>
    intro _ left _
    have hfit := hout.trans width
    rw [closeScalars]
    simp only [not_lt_of_ge hfit, ↓reduceIte, Option.map_some]
    refine ⟨0, .done ?_⟩
    rw [closedWord_length]
    exact Nat.add_le_add_right (Nat.add_le_add_right hout n) 1
  | @seed i j P next saved openCost valid hout hin tail ih =>
    intro hbudget left _
    have hd : auditedVisits tape replies (next (replies.batch P j)) i (j + 1) ≤ K.fuel.eval n := by
      simp only [auditedVisits] at hbudget
      omega
    obtain ⟨cost, htail⟩ := ih hd (K.fuel.eval n) hd
    let reply := encodeSeedBatch P (replies.batch P j)
    have hstart : K.resumeSeed (pairWords reply (unary n ++ saved)) =
        closeCall controller K.fuel K.width n (controller.resumeSeed (pairWords reply saved)) :=
      closeSeedReply_encode controller _ _ reply saved n
    change ClosedRuns K _ _ _ _ _ _ _ (closeCall controller K.fuel K.width n
      (controller.resumeSeed (pairWords reply saved))) _ at htail
    rw [← hstart] at htail
    have hfit := hout.trans width
    rw [closeScalars]
    simp only [not_lt_of_ge hfit, ↓reduceIte, Option.map_some]
    refine ⟨_, .seed ?_ ?_ htail⟩
    · rw [closedWord_length]
      exact Nat.add_le_add_right (Nat.add_le_add_right hout n) 1
    · rw [retained_seed_argument]
      exact Nat.add_le_add_right (Nat.add_le_add_right hin n) 1
  | @ask i j selected point saved next openCost hout hin tail ih =>
    intro hbudget left _
    have hd : auditedVisits tape replies (next (tape i)) (i + 1) j ≤ K.fuel.eval n := by
      simp only [auditedVisits] at hbudget
      omega
    obtain ⟨cost, htail⟩ := ih hd (K.fuel.eval n) hd
    have hstart : K.resumeBool (tape i :: (unary n ++ saved)) =
        closeCall controller K.fuel K.width n (controller.resumeBool (tape i :: saved)) :=
      closeBoolReply_encode controller _ _ (tape i) saved n
    change ClosedRuns K _ _ _ _ _ _ _ (closeCall controller K.fuel K.width n
      (controller.resumeBool (tape i :: saved))) _ at htail
    rw [← hstart] at htail
    have hfit := hout.trans width
    rw [closeScalars]
    simp only [not_lt_of_ge hfit, ↓reduceIte, Option.map_some]
    refine ⟨_, .ask ?_ ?_ htail⟩
    · rw [closedWord_length]
      exact Nat.add_le_add_right (Nat.add_le_add_right hout n) 1
    · rw [retained_bool_argument]
      exact Nat.add_le_add_right (Nat.add_le_add_right hin n) 1
  | @scalar i j p hp op a b next saved openCost valid hout hin tail ih =>
    intro hbudget left hleft
    letI : Fact p.Prime := ⟨hp⟩
    have hfit := hout.trans width
    cases left with
    | zero => simp [auditedVisits] at hleft
    | succ left =>
      have hd : auditedVisits tape replies (next (op.eval a b)) i j ≤ K.fuel.eval n := by
        simp only [auditedVisits] at hbudget
        omega
      have hl : auditedVisits tape replies (next (op.eval a b)) i j ≤ left := by
        simp only [auditedVisits] at hleft
        omega
      obtain ⟨cost, htail⟩ := ih hd left hl
      rw [closeScalars]
      simp only [not_lt_of_ge hfit, ↓reduceIte]
      exact ⟨cost, .scalar htail⟩

/-- The closed machine's transition counts include its entire internal scalar
loop. Unary padding only adds a linear term to the continuation size. -/
noncomputable def closedVisitTime {controller : AuditedController} (K : ClosedController controller) :
    Polynomial Nat := C 2 * X + K.seedCode.code.time + K.boolCode.code.time + 1

private theorem closedVisitTime_eval {controller : AuditedController} (K : ClosedController controller)
    (size : Nat) :
    (closedVisitTime K).eval size = 2 * size + K.seedCode.code.time.eval size +
      K.boolCode.code.time.eval size + 1 := by
  simp [closedVisitTime]

theorem closedWork_le {controller : AuditedController} {K : ClosedController controller}
    {size entryLength : Nat} {tape : Nat → Bool} {replies : SeedReplies} {schedule : AuditSchedule}
    {i j : Nat} {visible : Option (Nat × VisiblePort)} {cost : Nat}
    (r : ClosedRuns K size entryLength tape replies schedule i j visible cost) :
    cost ≤ auditedVisits tape replies schedule i j * (closedVisitTime K).eval size := by
  have he := closedVisitTime_eval K size
  induction r with
  | done => simp [auditedVisits]
  | @seed i j P next saved tailCost hout hin tail ih =>
    let input := pairWords (encodeSeedBatch P (replies.batch P j)) (unary entryLength ++ saved)
    have hstep : K.seedCode.work input ≤ K.seedCode.code.time.eval size :=
      (K.seedCode.code.outputsFun input).steps_le_m.trans (eval_mono _ hin)
    have hh : (closedWord (some (entryLength, .seed (FieldArithmeticSpec.Request.seeds P).encode saved))).length +
        input.length + K.seedCode.work input + 1 ≤ (closedVisitTime K).eval size := by
      change input.length ≤ size at hin
      omega
    change _ + input.length + K.seedCode.work input + 1 + tailCost ≤ _
    simp only [auditedVisits, Nat.add_mul, Nat.one_mul]
    omega
  | @ask i j selected point saved next tailCost hout hin tail ih =>
    let input := tape i :: (unary entryLength ++ saved)
    have hstep : K.boolCode.work input ≤ K.boolCode.code.time.eval size :=
      (K.boolCode.code.outputsFun input).steps_le_m.trans (eval_mono _ hin)
    have hh : (closedWord (some (entryLength, .ask selected point saved))).length +
        input.length + K.boolCode.work input + 1 ≤ (closedVisitTime K).eval size := by
      change input.length ≤ size at hin
      omega
    change _ + input.length + K.boolCode.work input + 1 + tailCost ≤ _
    simp only [auditedVisits, Nat.add_mul, Nat.one_mul]
    omega
  | scalar tail ih =>
    simp only [auditedVisits, Nat.add_mul, Nat.one_mul]
    omega

/-- Assemble outward run correspondence and a polynomial time bound from a
bounded audited run and the checked local compositions. -/
theorem closedBoundedRun_of_audited {controller : AuditedController} (K : ClosedController controller)
    {m : Nat} {start : Word → Port} (input : Word) (schedule : AuditSchedule)
    (code : WordRoutine id closedWord (closeEntry controller K.fuel K.width start))
    (width : Polynomial Nat)
    (fits : width.eval input.length ≤ K.width.eval input.length)
    (visits : ∀ tape replies, auditedVisits tape replies schedule 0 0 ≤ K.fuel.eval input.length)
    (runs : ∀ tape replies, ∃ cost,
      AuditedRuns controller m (width.eval input.length) tape replies schedule 0 0 (start input) cost) :
    ClosedBoundedRun K (closeEntry controller K.fuel K.width start) code
      (width + X + 1)
      (X + code.code.time + K.fuel * (closedVisitTime K).comp (width + X + 1))
      input schedule := by
  intro tape replies
  obtain ⟨openCost, openRun⟩ := runs tape replies
  have hvisits := visits tape replies
  obtain ⟨cost, closedRun⟩ := closedRuns_of_auditedRuns K openRun input.length fits
    hvisits (K.fuel.eval input.length) hvisits
  refine ⟨cost, ?_, ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, closeEntry, closeCall]
      using closedRun
  · have hcost := (closedWork_le closedRun).trans
      (Nat.mul_le_mul_right ((closedVisitTime K).eval (width.eval input.length + input.length + 1))
        hvisits)
    have hstart := (code.code.outputsFun input).steps_le_m
    change code.work input ≤ code.code.time.eval input.length at hstart
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_comp]
    exact Nat.add_le_add (Nat.add_le_add_left hstart _) hcost

end ClosedCosts
section ReplyRouting

open AffineRecoveryWordsSpec (Port portWord)
open TimeModelSpec (Word decisionBit pairWords unpairWords optionalPair separatePair polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)

open private bitWord branchTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryProjectedWords
open private append_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def linkedBoolTag : Word → Bool
  | _ :: false :: _ => true
  | _ => false

private def linkedScalarTag (input : Word) : Bool :=
  match unpairWords input with
  | some (_, false :: _) => true
  | _ => false

/-- Select the Boolean receiver using the tag of the saved continuation. Both
receivers consume the entire reply word, including their original tag. -/
def routeBool (linked projected : Word → Port) (input : Word) : Port :=
  if linkedBoolTag input then linked input else projected input

/-- Select the scalar receiver using the tag inside the saved half of the
pair. The complete dispatcher reply is passed unchanged to that receiver. -/
def routeScalar (linked projected : Word → Port) (input : Word) : Port :=
  if linkedScalarTag input then linked input else projected input

@[simp] theorem routeBool_linked (linked projected : Word → Port) (b : Bool) (saved : Word) :
    routeBool linked projected (b :: false :: saved) = linked (b :: false :: saved) :=
  rfl

@[simp] theorem routeBool_projected (linked projected : Word → Port) (b : Bool) (saved : Word) :
    routeBool linked projected (b :: true :: saved) = projected (b :: true :: saved) :=
  rfl

@[simp] theorem routeScalar_linked (linked projected : Word → Port) (reply saved : Word) :
    routeScalar linked projected (pairWords reply (false :: saved)) =
      linked (pairWords reply (false :: saved)) := by
  simp only [routeScalar, linkedScalarTag, CSP.unpairWords_pair, ite_true]

@[simp] theorem routeScalar_projected (linked projected : Word → Port) (reply saved : Word) :
    routeScalar linked projected (pairWords reply (true :: saved)) =
      projected (pairWords reply (true :: saved)) := by
  simp only [routeScalar, linkedScalarTag, CSP.unpairWords_pair, Bool.false_eq_true, ite_false]

private def prefixMark (tag input : Word) : Word :=
  if (stripWirePrefix tag input).isSome then [true] else []

private theorem prefixMark_time (tag : Word) : polyTime id id (prefixMark tag) := by
  have h : polyTime (id : Word → Word) id (fun _ => ([true] : Word)) :=
    TableReplyParts.constantTime [true]
  have hr := polyTime_comp (stripWirePrefix_time tag) (RetainedPair.runOptional h)
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ hr
  intro input
  cases htag : stripWirePrefix tag input <;> simp [prefixMark, htag, Function.comp_apply]

private theorem prefixMark_exact (tag input : Word) :
    prefixMark tag input = if tag <+: input then [true] else [] := by
  unfold prefixMark
  cases h : stripWirePrefix tag input with
  | none =>
    have hn : ¬ tag <+: input := by
      rintro ⟨tail, htail⟩
      have hs := (stripWirePrefix_exact tag input tail).mpr htail.symm
      rw [h] at hs
      contradiction
    simp [hn]
  | some tail =>
    have hp : tag <+: input := ⟨tail, ((stripWirePrefix_exact tag input tail).mp h).symm⟩
    simp [hp]

private theorem linkedBoolTag_time : polyTime id decisionBit linkedBoolTag := by
  have hp := append_time (prefixMark_time [false, false]) (prefixMark_time [true, false])
  have hf := polyTime_comp hp (ControlSummary.replyOr_polyTime [false])
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ hf
  intro input
  simp only [id_eq, Function.comp_apply, prefixMark_exact]
  rcases input with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [ControlSummary.replyOr, TimeModelSpec.decisionBit, linkedBoolTag]
  · cases a <;> simp [ControlSummary.replyOr, TimeModelSpec.decisionBit, linkedBoolTag]
  · cases a <;> cases b <;> simp [ControlSummary.replyOr, TimeModelSpec.decisionBit, linkedBoolTag]

private theorem linkedScalarTag_time : polyTime id decisionBit linkedScalarTag := by
  have hs : polyTime separatePair id (fun p : Word × Word => prefixMark [false] p.2) :=
    polyTime_comp RetainedPair.secondTime (prefixMark_time [false])
  have ho : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map (fun q => prefixMark [false] q.2)).getD []) := by
    refine RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.runOptional hs)
    · intro p
      cases p <;> rfl
    · intro p
      cases p <;> rfl
  have hf := polyTime_comp (polyTime_comp CSP.unpairWords_polyTime ho)
    (ControlSummary.replyOr_polyTime [false])
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ hf
  intro w
  simp only [id_eq, Function.comp_apply]
  cases h : unpairWords w with
  | none => simp [linkedScalarTag, h, TimeModelSpec.decisionBit, ControlSummary.replyOr]
  | some p =>
    obtain ⟨reply, saved⟩ := p
    rcases saved with _ | ⟨b, saved⟩
    · simp [linkedScalarTag, h, prefixMark_exact, TimeModelSpec.decisionBit, ControlSummary.replyOr]
    · cases b <;> simp [linkedScalarTag, h, prefixMark_exact, TimeModelSpec.decisionBit, ControlSummary.replyOr]

private theorem route_time {choose : Word → Bool}
    (hchoose : polyTime id decisionBit choose)
    {linked projected : Word → Port}
    (hl : polyTime id portWord linked) (hp : polyTime id portWord projected) :
    polyTime id portWord (fun w => if choose w then linked w else projected w) := by
  have hbit : polyTime id id (decisionBit ∘ choose) :=
    RetainedPair.reencode (id : Word → Word) (eb := decisionBit) (ed := id)
      (fun _ => rfl) (fun _ => rfl) hchoose
  have hid : polyTime (id : Word → Word) id id :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have harg : polyTime id (bitWord id) (fun w : Word => (choose w, w)) :=
    RetainedPair.reencode (id : Word → Word) (eb := id) (ed := bitWord id)
      (fun _ => rfl) (fun _ => rfl) (append_time hbit hid)
  exact polyTime_comp harg (branchTime hl hp)

theorem routeBool_time {linked projected : Word → Port}
    (hl : polyTime id portWord linked) (hp : polyTime id portWord projected) :
    polyTime id portWord (routeBool linked projected) :=
  route_time linkedBoolTag_time hl hp

theorem routeScalar_time {linked projected : Word → Port}
    (hl : polyTime id portWord linked) (hp : polyTime id portWord projected) :
    polyTime id portWord (routeScalar linked projected) :=
  route_time linkedScalarTag_time hl hp

end ReplyRouting

namespace Recovery

open Affine AffineRecoveryWordsSpec
open TimeModelSpec (Word pairWords)
open FieldArithmeticSpec (FieldOp Request)

open private LinkedSafe linkedAudit_safe follow_safe from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords

/-- Entry, replies, and size guarantees of the installed linked word routines
on their reachable arguments. Projected replies use the distinct saved tag. -/
structure IntegratedLinked (C : AuditedController) (m : Nat) (width : Polynomial Nat) : Prop where
  start : ∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ points : List P.Point,
    let entry := linkedBatchInput P points
    C.startLinked entry = linkedAuditPort entry [] (linkedAudit P points)
  member : ∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ (points : List P.Point)
      (history : List LinkedReply) (selection : Option Word) (point : Word)
      (next : Bool → AuditSchedule),
    followLinkedAudit (linkedAudit P points) history = some (.ask selection point next) →
    ∀ b : Bool, let entry := linkedBatchInput P points
      C.resumeBool (b :: linkedAuditSaved entry history) =
        linkedAuditPort entry (history ++ [.member b]) (next b)
  fieldResult : ∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ (points : List P.Point)
      (history : List LinkedReply) (p : Nat) (hp : p.Prime) (op : FieldOp)
      (a b : ZMod p) (next : ZMod p → AuditSchedule),
    followLinkedAudit (linkedAudit P points) history = some (.scalar p hp op a b next) →
    ∀ (reply : Word) (value : ZMod p), readScalarResult p reply = some value →
    let entry := linkedBatchInput P points
    C.resumeScalar (pairWords reply (linkedAuditSaved entry history)) =
      linkedAuditPort entry (history ++ [.field reply]) (next value)
  fits : ∀ (P : PrimeSpace), BasicSpec.validArity P m →
    ∀ (points : List P.Point) (history : List LinkedReply) (stage : AuditSchedule),
      followLinkedAudit (linkedAudit P points) history = some stage →
      let entry := linkedBatchInput P points
      let saved := linkedAuditSaved entry history
      let bound := width.eval entry.length
      history.length ≤ bound ∧ saved.length ≤ bound ∧
      (portWord (linkedAuditPort entry history stage)).length ≤ bound ∧
      (match stage with
        | .ask _ _ _ => ∀ b : Bool, (b :: saved).length ≤ bound
        | .scalar p _ _ _ _ _ =>
          ∀ (reply : Word) (value : ZMod p), readScalarResult p reply = some value →
            (pairWords reply saved).length ≤ bound
        | _ => True)

set_option maxHeartbeats 600000 in
/-- The audited execution follows the installed linked methods. Each field
reply is the actual result from the scalar dispatcher for that request. -/
private theorem linkedFollow_audited_runs_of_safe {C : AuditedController} {width : Polynomial Nat}
    (m : Nat) (P : PrimeSpace) (valid : BasicSpec.validArity P m) (points : List P.Point)
    (dispatch : ∀ p (hp : p.Prime) op a b, p ∣ m - 1 →
      C.dispatchScalar (Request.field p hp op a b).encode = (Request.field p hp op a b).result)
    (installed : IntegratedLinked C m width) (tape : Nat → Bool) (seedReplies : SeedReplies)
    (i j : Nat) (stage : AuditSchedule) (history : List LinkedReply)
    (reached : followLinkedAudit (linkedAudit P points) history = some stage)
    {valueWidth count : Nat} (safe : LinkedSafe m valueWidth stage count)
    {size : Nat} (wide : width.eval (linkedBatchInput P points).length ≤ size) :
    ∃ cost, AuditedRuns C m size tape seedReplies stage i j
      (linkedAuditPort (linkedBatchInput P points) history stage) cost := by
  induction safe generalizing history i with
  | done result count _ =>
    have width := (installed.fits P valid points history (.done result) reached).2.2.1
    exact ⟨0, .done (width.trans wide)⟩
  | @ask point next count _ _ ih =>
    have width := (installed.fits P valid points history (.ask none point next) reached).2.2
    let b := tape i
    let nextHistory := history ++ [.member b]
    have reachedNext : followLinkedAudit (linkedAudit P points) nextHistory = some (next b) := by
      simp [nextHistory, followLinkedAudit_append, reached, followLinkedAudit]
    obtain ⟨cost, run⟩ := ih b (i + 1) nextHistory reachedNext
    rw [← installed.member P valid points history none point next reached b] at run
    exact ⟨_, .ask (width.1.trans wide) ((width.2 b).trans wide) run⟩
  | @field p hp op a b next count divides _ ih =>
    let inst : Fact p.Prime := ⟨hp⟩
    have width := (installed.fits P valid points history (.scalar p hp op a b next) reached).2.2
    let request := Request.field p hp op a b
    let reply := C.dispatchScalar request.encode
    let value := op.eval a b
    have parsed : readScalarResult p reply = some value := by
      change readScalarResult p (C.dispatchScalar request.encode) = some value
      rw [dispatch p hp op a b divides]
      exact readScalarResult_request p hp op a b
    let nextHistory := history ++ [.field reply]
    have reachedNext : followLinkedAudit (linkedAudit P points) nextHistory = some (next value) := by
      simp [nextHistory, followLinkedAudit_append, reached, followLinkedAudit, parsed]
    obtain ⟨cost, run⟩ := ih value i nextHistory reachedNext
    rw [← installed.fieldResult P valid points history p hp op a b next reached reply value parsed] at run
    exact ⟨_, .scalar divides (width.1.trans wide) ((width.2 reply value parsed).trans wide) run⟩

/-- The reached linked continuation and its next local call fit the shared
width bound. The loop consumes the supplied reply at its own occurrence. -/
theorem linkedFollow_audited_runs {C : AuditedController} {width : Polynomial Nat}
    (m : Nat) (P : PrimeSpace) (valid : BasicSpec.validArity P m) (points : List P.Point)
    (dispatch : ∀ p (hp : p.Prime) op a b, p ∣ m - 1 →
      C.dispatchScalar (Request.field p hp op a b).encode = (Request.field p hp op a b).result)
    (installed : IntegratedLinked C m width) (tape : Nat → Bool) (seedReplies : SeedReplies)
    (i j : Nat) (stage : AuditSchedule) (history : List LinkedReply)
    (reached : followLinkedAudit (linkedAudit P points) history = some stage)
    {size : Nat} (wide : width.eval (linkedBatchInput P points).length ≤ size) :
    ∃ cost, AuditedRuns C m size tape seedReplies stage i j
      (linkedAuditPort (linkedBatchInput P points) history stage) cost := by
  obtain ⟨_, safe, _⟩ := follow_safe valid.1 (linkedAudit_safe m P valid points) reached
  exact linkedFollow_audited_runs_of_safe m P valid points dispatch installed tape seedReplies
    i j stage history reached safe wide

theorem linked_audited_runs {C : AuditedController} {width : Polynomial Nat}
    (m : Nat) (P : PrimeSpace) (valid : BasicSpec.validArity P m) (points : List P.Point)
    (dispatch : ∀ p (hp : p.Prime) op a b, p ∣ m - 1 →
      C.dispatchScalar (Request.field p hp op a b).encode = (Request.field p hp op a b).result)
    (installed : IntegratedLinked C m width) (tape : Nat → Bool) (seedReplies : SeedReplies)
    (i j : Nat) {size : Nat} (wide : width.eval (linkedBatchInput P points).length ≤ size) :
    ∃ cost, AuditedRuns C m size tape seedReplies (linkedAudit P points) i j
      (C.startLinked (linkedBatchInput P points)) cost := by
  rw [installed.start P valid points]
  exact linkedFollow_audited_runs m P valid points dispatch installed tape seedReplies i j
    (linkedAudit P points) [] (by simp [followLinkedAudit]) wide

end Recovery

namespace ProjectedRecovery

open Affine Affine.LiftingQueriesSpec AffineRecoveryWordsSpec
open FieldArithmeticSpec (Request encodeList encodeSpace encodeSelected encodeVector)
open MembershipQuerySpec (collect moves seeds)
open TimeModelSpec (Word pairWords unary)
open AffineRecoveryProjectedWordsSpec
open AffineRecoveryWordsSpec.ProjectionFields (Fields assemble projectedFields)
open FrameWordScansSpec (writeCounted)
open Recovery (LinkedReply linkedAuditPort linkedAuditSaved followLinkedAudit readScalarResult)


private inductive RecoveryLift {Q : PrimeSpace} (mask : Word)
    (finish : MembershipQuerySpec.Result Q → AuditSchedule) :
    AuditSchedule → AuditSchedule → Prop
  | done (e : MembershipQuerySpec.Result Q) :
    RecoveryLift mask finish (.done (encodeRecovery e)) (finish e)
  | ask (point : Word) {inner outer : Bool → AuditSchedule}
      (next : ∀ b, RecoveryLift mask finish (inner b) (outer b)) :
    RecoveryLift mask finish (.ask none point inner) (.ask (some mask) point outer)
  | scalar (p : Nat) (hp : p.Prime) (op : FieldArithmeticSpec.FieldOp) (a b : ZMod p)
      {inner outer : ZMod p → AuditSchedule}
      (next : ∀ v, RecoveryLift mask finish (inner v) (outer v)) :
    RecoveryLift mask finish (.scalar p hp op a b inner) (.scalar p hp op a b outer)

private theorem auditVector_lift {Q : PrimeSpace} {K : Type} (mask : Word)
    (finish : MembershipQuerySpec.Result Q → AuditSchedule) (d : Nat)
    (left right : Fin d → (K → AuditSchedule) → AuditSchedule)
    (tailLeft tailRight : (Fin d → K) → AuditSchedule)
    (get : ∀ j a b, (∀ v, RecoveryLift mask finish (a v) (b v)) →
      RecoveryLift mask finish (left j a) (right j b))
    (tails : ∀ v, RecoveryLift mask finish (tailLeft v) (tailRight v)) :
    RecoveryLift mask finish (auditVector d left tailLeft) (auditVector d right tailRight) := by
  induction d with
  | zero => exact tails _
  | succ d ih =>
    apply get
    intro a
    apply ih
    · intro j
      exact get j.succ
    · intro b
      exact tails (Fin.cons a b)

private theorem auditReadEquation_lift {Q : PrimeSpace} (mask : Word)
    (finish : MembershipQuerySpec.Result Q → AuditSchedule)
    (anchor : Q.Point) (hits : List (Q.Coordinate × Q.Point)) :
    RecoveryLift mask finish (auditReadEquation anchor hits (fun e => .done (encodeRecovery e)))
      (auditReadEquation anchor hits finish) := by
  cases hits with
  | nil => exact .done none
  | cons hit rest =>
    unfold auditReadEquation
    apply auditVector_lift
    · intro i left right tails
      split
      · exact tails 0
      · exact .scalar _ _ _ _ _ (fun _ => .scalar _ _ _ _ _ tails)
    · intro coefficients
      exact .done _

private theorem auditRecoveryProgram_lift {Q : PrimeSpace} {α : Type} (mask : Word)
    (finish : MembershipQuerySpec.Result Q → AuditSchedule)
    (left right : α → AuditSchedule) (prog : MembershipQuerySpec.Program Q α)
    (hf : ∀ a, RecoveryLift mask finish (left a) (right a)) :
    RecoveryLift mask finish (auditRecoveryProgram none left prog)
      (auditRecoveryProgram (some mask) right prog) := by
  induction prog with
  | done a => exact hf a
  | ask p next ih => exact .ask _ ih

private theorem linkedAudit_lift {Q : PrimeSpace} (mask : Word)
    (finish : MembershipQuerySpec.Result Q → AuditSchedule) (points : List Q.Point) :
    RecoveryLift mask finish (linkedAudit Q points) (auditRecoveryFrom (some mask) points finish) := by
  unfold linkedAudit auditRecoveryFrom
  apply auditRecoveryProgram_lift
  intro hits
  cases hits with
  | nil => exact .done none
  | cons anchor rest =>
    apply auditRecoveryProgram_lift
    exact auditReadEquation_lift mask finish anchor

/-- Pointwise equations for the checked linked and projected word routines.
The linked callbacks are installed on the false continuation tag. -/
structure InstalledProjection (C : AuditedController) (m : Nat) (width : Polynomial Nat) where
  linked : Recovery.IntegratedLinked C m width
  linkedBool : Word → Port
  linkedScalar : Word → Port
  routeLinkBool : ∀ b saved, C.resumeBool (b :: false :: saved) = linkedBool (b :: false :: saved)
  routeLinkScalar : ∀ reply saved, C.resumeScalar (pairWords reply (false :: saved)) =
    linkedScalar (pairWords reply (false :: saved))
  advance : Fields → Port
  continueFullness : Fields × Word → Port
  continueRecovery : Fields × Port → Port
  startProjected : AffineRecoveryProjectionLayoutWordsSpec.StartProjected C.startProjected
  advances : Advances advance
  fullness : ContinuesFullness advance continueFullness
  recovery : ContinuesRecovery advance continueRecovery
  startFrom : StartsFrom advance C.startProjectedFrom
  seed : SeedEquations C.startLinked continueFullness continueRecovery C.resumeSeed
  member : BoolEquations linkedBool advance continueFullness continueRecovery C.resumeBool
  fieldResult : ScalarEquation linkedScalar continueRecovery C.resumeScalar

private theorem tagInitial_length (state : Fields) (payload : Word) :
    (tagInitial state payload).length = 2 * (assemble state).length + payload.length + 4 := by
  simp only [tagInitial, List.cons_append, List.nil_append, List.length_cons, CSP.pairWords_length]
  omega

private theorem tagFullness_length (state : Fields) (payload : Word) :
    (tagFullness state payload).length = 2 * (assemble state).length + payload.length + 4 := by
  simp only [tagFullness, List.cons_append, List.nil_append, List.length_cons, CSP.pairWords_length]
  omega

private theorem tagRecovery_length (state : Fields) (payload : Word) :
    (tagRecovery state payload).length = 2 * (assemble state).length + payload.length + 4 := by
  simp only [tagRecovery, List.cons_append, List.nil_append, List.length_cons, CSP.pairWords_length]
  omega

private theorem liftRun {C : AuditedController} {m : Nat} {width : Polynomial Nat}
    (install : InstalledProjection C m width) (dispatcher : C.scalarCorrect m)
    (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P))
    (valid : BasicSpec.validArity (projectionSpace P (insert c free)) m)
    (finish : MembershipQuerySpec.Result (projectionSpace P (insert c free)) → AuditSchedule)
    (points : List (projectionSpace P (insert c free)).Point)
    (tape : Nat → Bool) (batches : SeedReplies) {outside : Nat}
    (extra : width.eval (linkedBatchInput (projectionSpace P (insert c free)) points).length +
      2 * (assemble (projectedFields P (c :: cs) free rows)).length +
      2 * (encodeSelected P (insert c free)).length + 4 ≤ outside)
    (final : ∀ e i j, ∃ cost, AuditedRuns C m outside tape batches (finish e) i j
      (install.continueRecovery (projectedFields P (c :: cs) free rows, .done (encodeRecovery e))) cost)
    {left right : AuditSchedule}
    (related : RecoveryLift (encodeSelected P (insert c free)) finish left right)
    (history : List LinkedReply) (i j : Nat)
    (reached : followLinkedAudit (linkedAudit (projectionSpace P (insert c free)) points) history =
      some left) (safe : AuditAgreement.Valid m left) :
    ∃ cost, AuditedRuns C m outside tape batches right i j
      (install.continueRecovery (projectedFields P (c :: cs) free rows,
        linkedAuditPort (linkedBatchInput (projectionSpace P (insert c free)) points) history left)) cost := by
  let Q := projectionSpace P (insert c free)
  let state := projectedFields P (c :: cs) free rows
  let entry := linkedBatchInput Q points
  let mask := encodeSelected P (insert c free)
  let inside := width.eval entry.length
  change inside + 2 * (assemble state).length + 2 * mask.length + 4 ≤ outside at extra
  induction related generalizing history i j with
  | done e => exact final e i j
  | @ask point inner outer agree ih =>
    let saved := linkedAuditSaved entry history
    let b := tape i
    have hnext : followLinkedAudit (linkedAudit Q points) (history ++ [.member b]) = some (inner b) := by
      rw [Recovery.followLinkedAudit_append, reached]
      simp [followLinkedAudit]
    obtain ⟨cost, nextRun⟩ := ih b (history ++ [.member b]) (i + 1) j hnext (safe b)
    have hlocal : C.resumeBool (b :: saved) = linkedAuditPort entry (history ++ [.member b]) (inner b) :=
      install.linked.member Q valid points history none point inner reached b
    have hroute : install.linkedBool (b :: saved) = C.resumeBool (b :: saved) :=
      (install.routeLinkBool b _).symm
    have hresume : C.resumeBool (b :: tagRecovery state saved) =
        install.continueRecovery (state, linkedAuditPort entry (history ++ [.member b]) (inner b)) := by
      rw [install.member.2.2 P c cs free rows saved b, hroute, hlocal]
    rw [← hresume] at nextRun
    change ∃ cost, AuditedRuns C m outside tape batches (.ask (some mask) point outer) i j
      (install.continueRecovery (state, .ask none point saved)) cost
    rw [install.recovery.2.1 P c cs free rows point saved]
    have fit := install.linked.fits Q valid points history (.ask none point inner) reached
    have smallOut : (portWord (.ask none point saved)).length ≤ inside := fit.2.2.1
    have smallIn : (b :: saved).length ≤ inside := fit.2.2.2 b
    have htag := tagRecovery_length state saved
    have ho : (portWord (.ask (some mask) point (tagRecovery state saved))).length ≤ outside := by
      simp only [portWord, encodeSelection, List.length_cons, List.length_nil, CSP.pairWords_length] at smallOut ⊢
      rw [htag]
      omega
    have hi : (b :: tagRecovery state saved).length ≤ outside := by
      simp only [List.length_cons] at smallIn ⊢
      rw [htag]
      omega
    exact ⟨_, .ask ho hi nextRun⟩
  | @scalar p hp op a b inner outer agree ih =>
    letI : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ m - 1 := safe.1
    let saved := linkedAuditSaved entry history
    let req := Request.field p hp op a b
    let reply := C.dispatchScalar req.encode
    let result := op.eval a b
    have hresult : readScalarResult p reply = some result := by
      change readScalarResult p (C.dispatchScalar req.encode) = some result
      rw [dispatcher.1 p hp op a b hd]
      exact Recovery.readScalarResult_request p hp op a b
    have hnext : followLinkedAudit (linkedAudit Q points) (history ++ [.field reply]) = some (inner result) := by
      rw [Recovery.followLinkedAudit_append, reached]
      simp [followLinkedAudit, hresult]
    obtain ⟨cost, nextRun⟩ := ih result (history ++ [.field reply]) i j hnext (safe.2 result)
    have hlocal : C.resumeScalar (pairWords reply saved) =
        linkedAuditPort entry (history ++ [.field reply]) (inner result) :=
      install.linked.fieldResult Q valid points history p hp op a b inner reached reply result hresult
    have hroute : install.linkedScalar (pairWords reply saved) =
        C.resumeScalar (pairWords reply saved) :=
      (install.routeLinkScalar reply _).symm
    have hresume : C.resumeScalar (pairWords reply (tagRecovery state saved)) =
        install.continueRecovery (state, linkedAuditPort entry (history ++ [.field reply]) (inner result)) := by
      rw [install.fieldResult P c cs free rows saved reply, hroute, hlocal]
    rw [← hresume] at nextRun
    change ∃ cost, AuditedRuns C m outside tape batches (.scalar p hp op a b outer) i j
      (install.continueRecovery (state, .scalar req.encode saved)) cost
    rw [install.recovery.2.2.1 P c cs free rows req.encode saved]
    have fit := install.linked.fits Q valid points history (.scalar p hp op a b inner) reached
    have smallOut : (portWord (.scalar req.encode saved)).length ≤ inside := fit.2.2.1
    have smallIn : (pairWords reply saved).length ≤ inside := fit.2.2.2 reply result hresult
    have htag := tagRecovery_length state saved
    have ho : (portWord (.scalar req.encode (tagRecovery state saved))).length ≤ outside := by
      simp only [portWord, List.length_cons, CSP.pairWords_length] at smallOut ⊢
      rw [htag]
      omega
    have hi : (pairWords reply (tagRecovery state saved)).length ≤ outside := by
      simp only [CSP.pairWords_length] at smallIn ⊢
      rw [htag]
      omega
    exact ⟨_, .scalar hd ho hi nextRun⟩

private theorem encodeList_length_le {α : Type} (f : α → Word) (xs : List α) (n : Nat)
    (len : ∀ x ∈ xs, (f x).length ≤ n) :
    (encodeList f xs).length ≤ 1 + xs.length * (n + 1) := by
  have hFlat : (xs.flatMap f).length ≤ xs.length * n := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ha := len a List.mem_cons_self
      have hs := ih (fun x hx => len x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  simp only [encodeList, List.length_append, unary_length, Nat.mul_add, Nat.mul_one]
  omega

private def rowCharge (n : Nat) : Nat := 2 * n + 2 * n ^ 2 + 1
private def rowBudget (n : Nat) : Nat := n + 2 + n * rowCharge n
private def stateWidth (n : Nat) : Nat := 2 * n + 1 + n * (2 * n + 3) + rowBudget n
private def batchWidth (n : Nat) : Nat := 2 + (n + 1) * (n ^ 2 + 1)
private def savedBatchWidth (n : Nat) : Nat := 1 + (n + 1) * (2 * n ^ 2 + 2)
private def linkedInputWidth (n : Nat) : Nat := 2 * n + 1 + batchWidth n

/-- Polynomial width of the projected controller, including all nested linked
recovery words, both seed checkpoint phases, and the learned rows. -/
def projectedAuditWidth (linkedWidth : Polynomial Nat) (n : Nat) : Nat :=
  linkedWidth.eval (linkedInputWidth n) +
    2 * stateWidth n + 2 * n + savedBatchWidth n + 2 * batchWidth n + 32

private structure FitsState (P : PrimeSpace) (n : Nat) (cs : List P.Coordinate)
    (rows : List (ProjectedEquation P)) : Prop where
  header : (encodeSpace P).length ≤ n
  pending : cs.length ≤ n
  rows : (encodeProjection (some rows)).length + cs.length * rowCharge n ≤ rowBudget n

private theorem FitsState.next {P : PrimeSpace} {n : Nat} {cs : List P.Coordinate}
    {c : P.Coordinate} {rows : List (ProjectedEquation P)}
    (h : FitsState P n (c :: cs) rows) : FitsState P n cs rows := by
  refine ⟨h.header, ?_, ?_⟩
  · have hc := h.pending
    simp only [List.length_cons] at hc
    omega
  · have hr := h.rows
    simp only [List.length_cons, Nat.succ_mul] at hr
    omega

private theorem FitsState.learn {P : PrimeSpace} {n : Nat} {cs : List P.Coordinate}
    {c : P.Coordinate} {rows : List (ProjectedEquation P)}
    (h : FitsState P n (c :: cs) rows) (row : ProjectedEquation P) :
    FitsState P n cs (row :: rows) := by
  refine ⟨h.header, h.next.pending, ?_⟩
  have hnew := encodeProjected_length_le row
  have hpow := Nat.pow_le_pow_left h.header 2
  have hheader := h.header
  have hr := h.rows
  simp only [List.length_cons, Nat.succ_mul] at hr
  rw [encodeProjection_cons_length]
  unfold rowCharge at *
  omega

private theorem encodedAddress_length_le {P : PrimeSpace} {n : Nat}
    (hheader : (encodeSpace P).length ≤ n) (c : P.Coordinate) :
    (encodeCoordinate c).length ≤ 2 * n + 2 := by
  have hm : (c.1.val, P.dimension c.1) ∈ spaceShape P :=
    List.mem_map.mpr ⟨c.1, by simp, rfl⟩
  have hb := entry_length_le_encodeShape hm
  rw [encodeShape_spaceShape] at hb
  have hi := c.2.isLt
  simp only [encodeCoordinate, List.length_append, unary_length]
  omega

private theorem FitsState.fieldsWord {P : PrimeSpace} {n : Nat} {cs : List P.Coordinate}
    {rows : List (ProjectedEquation P)}
    (h : FitsState P n cs rows) (free : Finset P.Coordinate) :
    (assemble (projectedFields P cs free rows)).length ≤ stateWidth n := by
  have hAddress := encodeList_length_le (fun c : P.Coordinate => encodeCoordinate c) cs
    (2 * n + 2) (fun c _ => encodedAddress_length_le h.header c)
  have hAddress' : (encodeList encodeCoordinate cs).length ≤ 1 + cs.length * (2 * n + 3) := hAddress
  have hMask := (encodeSelected_length_le P free).trans h.header
  have hProduct := Nat.mul_le_mul_right (2 * n + 3) h.pending
  have hRow := h.rows
  change (true :: encodeList encodeProjected rows).length + _ ≤ _ at hRow
  change (encodeSpace P ++ encodeList encodeCoordinate cs ++ encodeSelected P free ++
    encodeList encodeProjected rows).length ≤ _
  simp only [List.length_append, List.length_cons] at hRow hAddress ⊢
  unfold stateWidth
  have hh := h.header
  omega

private theorem fitsState_projectedFromInput (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) :
    FitsState P (projectedFromInput P cs free rows).length cs rows := by
  let n := (projectedFromInput P cs free rows).length
  have hn : n = (encodeSpace P).length + (encodeList encodeCoordinate cs).length +
      (encodeSelected P free).length + (encodeList encodeProjected rows).length := by
    simp only [n, projectedFromInput, List.length_append]
  have hCount : cs.length ≤ (encodeList encodeCoordinate cs).length := by
    simp only [encodeList, List.length_append, unary_length]
    omega
  have hPending : cs.length ≤ n := by omega
  refine ⟨by omega, hPending, ?_⟩
  have hProduct := Nat.mul_le_mul_right (rowCharge n) hPending
  change (true :: encodeList encodeProjected rows).length + cs.length * rowCharge n ≤ rowBudget n
  unfold rowBudget
  simp only [List.length_cons]
  omega

private theorem fitsState_projectedInput (P : PrimeSpace) :
    FitsState P (encodeSpace P).length (MembershipQuerySpec.coordinates P) [] := by
  have hCount := encodeSelected_length_le P ∅
  simp only [encodeSelected, List.length_map] at hCount
  refine ⟨le_rfl, hCount, ?_⟩
  have hProduct := Nat.mul_le_mul_right (rowCharge (encodeSpace P).length) hCount
  simp only [encodeProjection, encodeList, List.length_nil, List.flatMap_nil, List.append_nil,
    List.length_cons, unary_length, rowBudget]
  omega

private theorem count_seeds {P : PrimeSpace} {n : Nat} (hheader : (encodeSpace P).length ≤ n) :
    (seeds P).length ≤ n + 1 := by
  have hMask := (encodeSelected_length_le P ∅).trans hheader
  simp only [seeds, encodeSelected, List.length_cons, List.length_map] at hMask ⊢
  omega

private theorem point_length {P : PrimeSpace} {n : Nat}
    (hheader : (encodeSpace P).length ≤ n) (x : P.Point) :
    (encodeVector x).length ≤ n ^ 2 :=
  (encodePoint_length_le P x).trans (Nat.pow_le_pow_left hheader 2)

private theorem seedBatch_length {P : PrimeSpace} {n : Nat}
    (hheader : (encodeSpace P).length ≤ n) (xs : List P.Point)
    (hcount : xs.length ≤ n + 1) : (encodeSeedBatch P xs).length ≤ batchWidth n := by
  have hList := encodeList_length_le (fun x : P.Point => encodeVector x) xs (n ^ 2)
    (fun x _ => point_length hheader x)
  have hTotal := Nat.mul_le_mul_right (n ^ 2 + 1) hcount
  simp only [encodeSeedBatch, List.length_cons, batchWidth]
  omega

private theorem savedBatch_length {n : Nat} (xs : List Word)
    (hcount : xs.length ≤ n + 1) (hpoint : ∀ x ∈ xs, x.length ≤ n ^ 2) :
    (writeCounted xs).length ≤ savedBatchWidth n := by
  have hList := encodeList_length_le (fun w => pairWords w []) xs (2 * n ^ 2 + 1) (by
    intro x hx
    simp only [CSP.pairWords_length, List.length_nil, Nat.add_zero]
    have := hpoint x hx
    omega)
  have hTotal := Nat.mul_le_mul_right (2 * n ^ 2 + 2) hcount
  change (writeCounted xs).length ≤ 1 + (n + 1) * (2 * n ^ 2 + 2)
  have hSaved : (writeCounted xs).length ≤ 1 + xs.length * (2 * n ^ 2 + 2) := hList
  omega

private theorem linkedInput_length {P : PrimeSpace} {n : Nat}
    (hheader : (encodeSpace P).length ≤ n) (xs : List P.Point) (hcount : xs.length ≤ n + 1) :
    (linkedBatchInput P xs).length ≤ linkedInputWidth n := by
  have hb := seedBatch_length hheader xs hcount
  simp only [linkedBatchInput, CSP.pairWords_length, linkedInputWidth]
  omega

private theorem projectedAuditWidth_ge_initial (P : PrimeSpace) (linkedWidth : Polynomial Nat)
    (tape : Nat → Bool) (i : Nat) :
    let n := (encodeSpace P).length
    let state := projectedFields P (MembershipQuerySpec.coordinates P) ∅ []
    (portWord (.ask (some (encodeSelected P ∅)) [] (tagInitial state []))).length ≤
        projectedAuditWidth linkedWidth n ∧
    (tape i :: tagInitial state []).length ≤ projectedAuditWidth linkedWidth n := by
  intro n state
  have hstate := (fitsState_projectedInput P).fieldsWord ∅
  change (assemble state).length ≤ stateWidth n at hstate
  have hmask := encodeSelected_length_le P ∅
  change (encodeSelected P ∅).length ≤ n at hmask
  simp only [portWord, encodeSelection, List.length_cons, CSP.pairWords_length,
    tagInitial_length, List.length_nil, Nat.add_zero]
  unfold projectedAuditWidth
  omega


private theorem seed_fits {P : PrimeSpace} {n : Nat} {linkedWidth : Polynomial Nat}
    {cs : List P.Coordinate} {rows : List (ProjectedEquation P)}
    (h : FitsState P n cs rows) (free s : Finset P.Coordinate)
    (fullness : Bool) (points : List (projectionSpace P s).Point)
    (count : points.length ≤ (seeds (projectionSpace P s)).length) :
    let state := projectedFields P cs free rows
    let Q := projectionSpace P s
    (portWord (.seed (Request.seeds Q).encode (fullness :: assemble state))).length ≤
        projectedAuditWidth linkedWidth n ∧
    (pairWords (encodeSeedBatch Q points) (fullness :: assemble state)).length ≤
        projectedAuditWidth linkedWidth n := by
  intro state Q
  have hstate := h.fieldsWord free
  change (assemble state).length ≤ stateWidth n at hstate
  have hheader := (encodeSpace_projection_length_le P s).trans h.header
  change (encodeSpace Q).length ≤ n at hheader
  have hpoints := seedBatch_length hheader points (count.trans (count_seeds hheader))
  simp only [portWord, List.length_cons, CSP.pairWords_length, Request.encode,
    List.length_append, unary_length]
  unfold projectedAuditWidth
  omega

private theorem fullness_runs {C : AuditedController} {m n : Nat} {linkedWidth : Polynomial Nat}
    (install : InstalledProjection C m linkedWidth)
    (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) (fits : FitsState P n (c :: cs) rows)
    (tape : Nat → Bool) (batches : SeedReplies) (j : Nat)
    (full missing : AuditSchedule)
    (yes : ∀ i, ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches full i j
      (install.advance (projectedFields P cs (insert c free) rows)) cost)
    (no : ∀ i, ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches missing i j
      (.seed (Request.seeds (projectionSpace P (insert c free))).encode
        (false :: assemble (projectedFields P (c :: cs) free rows))) cost)
    (points : List (projectionSpace P (insert c free)).Point)
    (count : points.length ≤ n + 1) (i : Nat) :
    ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches
      (auditFullness (encodeSelected P (insert c free)) full missing points) i j
      (install.continueFullness (projectedFields P (c :: cs) free rows,
        writeCounted (points.map (fun x => encodeVector x)))) cost := by
  let state := projectedFields P (c :: cs) free rows
  let mask := encodeSelected P (insert c free)
  let Q := projectionSpace P (insert c free)
  have hstate := fits.fieldsWord free
  change (assemble state).length ≤ stateWidth n at hstate
  have hmask := (encodeSelected_length_le P (insert c free)).trans fits.header
  change mask.length ≤ n at hmask
  have hheader : (encodeSpace Q).length ≤ n :=
    (encodeSpace_projection_length_le P (insert c free)).trans fits.header
  induction points generalizing i with
  | nil =>
    rw [auditFullness, List.map_nil, install.fullness.1 P c cs free rows]
    exact yes i
  | cons x xs ih =>
    have hcount : xs.length ≤ n + 1 := by simp only [List.length_cons] at count; omega
    let rest := xs.map (fun x : Q.Point => encodeVector x)
    let saved := tagFullness state (writeCounted rest)
    have htag := tagFullness_length state (writeCounted rest)
    have hrecords : (writeCounted rest).length ≤ savedBatchWidth n := by
      apply savedBatch_length
      · simpa only [rest, List.length_map] using hcount
      · intro w hw
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
        exact point_length hheader v
    have hpoint := point_length hheader x
    have hbo : n ^ 2 ≤ batchWidth n := by
      have hmul := Nat.mul_le_mul_right (n ^ 2 + 1) (show 1 ≤ n + 1 by omega)
      simp only [Nat.one_mul] at hmul
      unfold batchWidth
      omega
    have hout : (portWord (.ask (some mask) (encodeVector x) saved)).length ≤
        projectedAuditWidth linkedWidth n := by
      simp only [saved, portWord, encodeSelection, List.length_cons, CSP.pairWords_length, htag]
      unfold projectedAuditWidth
      omega
    have hin : (tape i :: saved).length ≤ projectedAuditWidth linkedWidth n := by
      simp only [saved, List.length_cons, htag]
      unfold projectedAuditWidth
      omega
    rw [auditFullness, List.map_cons, install.fullness.2 P c cs free rows (encodeVector x) rest]
    have he : C.resumeBool (tape i :: saved) =
        if tape i then install.continueFullness (state, writeCounted rest) else
          .seed (Request.seeds Q).encode (false :: assemble state) := by
      exact install.member.2.1 P c cs free rows rest (tape i)
    have htail : ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches
        ((fun b => if b then auditFullness mask full missing xs else missing) (tape i))
        (i + 1) j (C.resumeBool (tape i :: saved)) cost := by
      rw [he]
      cases hb : tape i
      · exact no (i + 1)
      · exact ih hcount (i + 1)
    obtain ⟨cost, hrun⟩ := htail
    exact ⟨_, .ask hout hin hrun⟩

private theorem projectedFrom_runs {C : AuditedController} {m n : Nat} {linkedWidth : Polynomial Nat}
    (install : InstalledProjection C m linkedWidth) (dispatcher : C.scalarCorrect m)
    (P : PrimeSpace) (valid : BasicSpec.validArity P m)
    (cs : List P.Coordinate) (free : Finset P.Coordinate) (rows : List (ProjectedEquation P))
    (fits : FitsState P n cs rows) (tape : Nat → Bool) (batches : SeedReplies) (i j : Nat) :
    ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches (projectedAuditFrom P cs free rows)
      i j (install.advance (projectedFields P cs free rows)) cost := by
  induction cs generalizing free rows i j with
  | nil =>
    rw [projectedAuditFrom, install.advances.1 P free rows]
    refine ⟨0, .done ?_⟩
    simp only [portWord, List.length_cons]
    have hrows := fits.rows
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hrows
    unfold projectedAuditWidth stateWidth
    omega
  | cons c cs ih =>
    let s := insert c free
    let Q := projectionSpace P s
    let state := projectedFields P (c :: cs) free rows
    let mask := encodeSelected P s
    let yes := projectedAuditFrom P cs s rows
    let finish : MembershipQuerySpec.Result Q → AuditSchedule := fun
      | none => .done (encodeProjection (P := P) none)
      | some e => projectedAuditFrom P cs free (⟨s, e⟩ :: rows)
    let no := AuditSchedule.seed Q (fun points => auditRecoveryFrom (some mask) points finish)
    let points := batches.batch Q j
    have hvalid : BasicSpec.validArity Q m :=
      (selectLinear (⟨P, valid⟩ : PrimeLinearSpace m) s).validArity
    have hheader : (encodeSpace Q).length ≤ n :=
      (encodeSpace_projection_length_le P s).trans fits.header
    have hstate := fits.fieldsWord free
    change (assemble state).length ≤ stateWidth n at hstate
    have hmask : mask.length ≤ n := (encodeSelected_length_le P s).trans fits.header
    have hyes (i' : Nat) : ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches
        yes i' (j + 1) (install.advance (projectedFields P cs s rows)) cost :=
      ih s rows fits.next i' (j + 1)
    have hno (i' : Nat) : ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches
        no i' (j + 1) (.seed (Request.seeds Q).encode (false :: assemble state)) cost := by
      let batch := batches.batch Q (j + 1)
      let entry := linkedBatchInput Q batch
      have hb := batches.batchLength Q (j + 1)
      have hlink : linkedWidth.eval entry.length ≤ linkedWidth.eval (linkedInputWidth n) :=
        eval_mono linkedWidth (linkedInput_length hheader batch (hb.trans (count_seeds hheader)))
      have hextra : linkedWidth.eval entry.length + 2 * (assemble state).length +
          2 * mask.length + 4 ≤ projectedAuditWidth linkedWidth n := by
        unfold projectedAuditWidth
        omega
      have hfinal (e : MembershipQuerySpec.Result Q) (i'' j'' : Nat) :
          ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth n) tape batches
            (finish e) i'' j'' (install.continueRecovery (state, .done (encodeRecovery e))) cost := by
        cases e with
        | none =>
          have he : install.continueRecovery (state, .done (encodeRecovery (P := Q) none)) =
              .done [false] := install.recovery.2.2.2 P c cs free rows
          rw [he]
          exact ⟨0, .done (by simp [portWord, encodeProjection, projectedAuditWidth])⟩
        | some e =>
          rw [install.recovery.1 P c cs free rows e]
          exact ih free (⟨s, e⟩ :: rows) (fits.learn _) i'' j''
      obtain ⟨work', run'⟩ := liftRun install dispatcher P c cs free rows hvalid finish batch
        tape batches hextra hfinal (linkedAudit_lift mask finish batch) [] i' (j + 2)
        (by simp [followLinkedAudit, Q, s])
        (AuditAgreement.valid_linkedAudit hvalid batch)
      have he : C.resumeSeed (pairWords (encodeSeedBatch Q batch) (false :: assemble state)) =
          install.continueRecovery (state, linkedAuditPort entry [] (linkedAudit Q batch)) := by
        rw [install.seed.2 P c cs free rows batch, install.linked.start Q hvalid batch]
      rw [← he] at run'
      obtain ⟨hout, hin⟩ := seed_fits (linkedWidth := linkedWidth) fits free s false batch hb
      exact ⟨_, .seed hvalid hout hin run'⟩
    obtain ⟨work, run⟩ := fullness_runs install P c cs free rows fits tape batches (j + 1)
      yes no hyes hno points ((batches.batchLength Q j).trans (count_seeds hheader)) i
    have he : C.resumeSeed (pairWords (encodeSeedBatch Q points) (true :: assemble state)) =
        install.continueFullness (state, writeCounted (points.map (fun x => encodeVector x))) :=
      install.seed.1 P c cs free rows points
    rw [← he] at run
    obtain ⟨hout, hin⟩ := seed_fits (linkedWidth := linkedWidth) fits free s true points (batches.batchLength Q j)
    rw [install.advances.2 P c cs free rows]
    exact ⟨_, .seed hvalid hout hin run⟩

/-- Every projected reconstruction from a supplied state has exactly the
audited trace, with arbitrary per-occurrence Boolean and seed replies. -/
theorem projectedFrom_audited_runs {C : AuditedController} {m : Nat} {linkedWidth : Polynomial Nat}
    (install : InstalledProjection C m linkedWidth) (dispatcher : C.scalarCorrect m)
    (P : PrimeSpace) (valid : BasicSpec.validArity P m)
    (cs : List P.Coordinate) (free : Finset P.Coordinate) (rows : List (ProjectedEquation P))
    (tape : Nat → Bool) (batches : SeedReplies) :
    ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth (projectedFromInput P cs free rows).length)
      tape batches (projectedAuditFrom P cs free rows) 0 0
      (C.startProjectedFrom (projectedFromInput P cs free rows)) cost := by
  rw [install.startFrom P cs free rows]
  exact projectedFrom_runs install dispatcher P valid cs free rows
    (fitsState_projectedFromInput P cs free rows) tape batches 0 0

/-- Projected entry issues the empty-selection membership query before starting
the coordinate passes. -/
theorem projected_audited_runs {C : AuditedController} {m : Nat} {linkedWidth : Polynomial Nat}
    (install : InstalledProjection C m linkedWidth) (dispatcher : C.scalarCorrect m)
    (P : PrimeSpace) (valid : BasicSpec.validArity P m) (tape : Nat → Bool) (batches : SeedReplies) :
    ∃ cost, AuditedRuns C m (projectedAuditWidth linkedWidth (encodeSpace P).length)
      tape batches (projectedAudit P) 0 0 (C.startProjected (encodeSpace P)) cost := by
  rw [install.startProjected.2.2 P]
  change ∃ cost, AuditedRuns C m _ tape batches (projectedAudit P) 0 0
    (.ask (some (encodeSelected P ∅)) (encodeVector (0 : (projectionSpace P ∅).Point))
      (tagInitial (projectedFields P (MembershipQuerySpec.coordinates P) ∅ []) [])) cost
  rw [encodeVector_emptyProjection]
  let n := (encodeSpace P).length
  let W := projectedAuditWidth linkedWidth n
  let state := projectedFields P (MembershipQuerySpec.coordinates P) ∅ []
  let saved := tagInitial state []
  obtain ⟨hout, hin⟩ := projectedAuditWidth_ge_initial P linkedWidth tape 0
  have he : C.resumeBool (tape 0 :: saved) = if tape 0 then install.advance state else .done [false] := by
    exact install.member.1 P (tape 0)
  have htail : ∃ cost, AuditedRuns C m W tape batches
      ((fun b => if b then projectedAuditFrom P (MembershipQuerySpec.coordinates P) ∅ []
        else .done (encodeProjection (P := P) none)) (tape 0)) 1 0
      (C.resumeBool (tape 0 :: saved)) cost := by
    rw [he]
    cases hb : tape 0
    · exact ⟨0, .done (by simp [portWord, encodeProjection, W, projectedAuditWidth])⟩
    · exact projectedFrom_runs install dispatcher P valid _ _ _ (fitsState_projectedInput P)
        tape batches 1 0
  obtain ⟨work, run⟩ := htail
  unfold projectedAudit
  rw [encodeVector_emptyProjection]
  exact ⟨_, .ask hout hin run⟩


theorem projectedAuditWidth_poly (linked : Polynomial Nat) :
    ∃ p : Polynomial Nat, ∀ n, projectedAuditWidth linked n = p.eval n := by
  let X := Polynomial.X (R := Nat)
  let C := Polynomial.C (R := Nat)
  let row := 2 * X + 2 * X ^ 2 + 1
  let state := 2 * X + 1 + X * (2 * X + 3) + (X + 2 + X * row)
  let batch := 2 + (X + 1) * (X ^ 2 + 1)
  let saved := 1 + (X + 1) * (2 * X ^ 2 + 2)
  let entry := 2 * X + 1 + batch
  refine ⟨linked.comp entry + 2 * state + 2 * X + saved + 2 * batch + C 32, ?_⟩
  intro n
  unfold projectedAuditWidth
  simp [rowCharge, rowBudget, stateWidth, batchWidth, savedBatchWidth, linkedInputWidth,
    row, state, batch, saved, entry, X, C, Polynomial.eval_comp]

end ProjectedRecovery

theorem auditedRuns_monoWidth {C : AffineRecoveryWordsSpec.AuditedController} {m n N : Nat}
    {tape : Nat → Bool} {batches : AffineRecoveryWordsSpec.SeedReplies}
    {s : AffineRecoveryWordsSpec.AuditSchedule} {i j : Nat}
    {port : AffineRecoveryWordsSpec.Port} {cost : Nat}
    (h : AffineRecoveryWordsSpec.AuditedRuns C m n tape batches s i j port cost) (hle : n ≤ N) :
    AffineRecoveryWordsSpec.AuditedRuns C m N tape batches s i j port cost := by
  induction h with
  | done len => exact .done (len.trans hle)
  | seed hvalid ho hi _ ih => exact .seed hvalid (ho.trans hle) (hi.trans hle) ih
  | ask ho hi _ ih => exact .ask (ho.trans hle) (hi.trans hle) ih
  | scalar hvalid ho hi _ ih => exact .scalar hvalid (ho.trans hle) (hi.trans hle) ih


section InstalledAuditedRuns

open Affine Affine.LiftingQueriesSpec AffineRecoveryWordsSpec
open FieldArithmeticSpec (encodeSpace)
open ProjectedRecovery (InstalledProjection projectedAuditWidth_poly projected_audited_runs
  projectedFrom_audited_runs)
open Polynomial (X)

/-- One common width bound works for all three entries with a verified
scalar dispatcher. All chronological Boolean and seed replies are allowed. -/
theorem uniform_audited_runs {C : AuditedController} {m : Nat}
    {linked : Polynomial Nat} (install : InstalledProjection C m linked) (dispatcher : C.scalarCorrect m) :
    ∃ width : Polynomial Nat,
      ∀ (P : PrimeSpace), BasicSpec.validArity P m →
      (∀ (points : List P.Point) tape batches, ∃ cost,
        AuditedRuns C m (width.eval (linkedBatchInput P points).length)
          tape batches (linkedAudit P points) 0 0
          (C.startLinked (linkedBatchInput P points)) cost) ∧
      (∀ tape batches, ∃ cost,
        AuditedRuns C m (width.eval (encodeSpace P).length)
          tape batches (projectedAudit P) 0 0
          (C.startProjected (encodeSpace P)) cost) ∧
      (∀ (cs : List P.Coordinate) (free : Finset P.Coordinate)
          (rows : List (ProjectedEquation P)) tape batches, ∃ cost,
        AuditedRuns C m (width.eval (projectedFromInput P cs free rows).length)
          tape batches (projectedAuditFrom P cs free rows) 0 0
          (C.startProjectedFrom (projectedFromInput P cs free rows)) cost) := by
  obtain ⟨projected, projectedEq⟩ := projectedAuditWidth_poly linked
  refine ⟨linked + projected, fun P valid => ⟨?_, ?_, ?_⟩⟩
  · intro points tape batches
    apply Recovery.linked_audited_runs m P valid points dispatcher.1 install.linked tape batches 0 0
    rw [Polynomial.eval_add]
    exact Nat.le_add_right _ _
  · intro tape batches
    obtain ⟨cost, run⟩ := projected_audited_runs install dispatcher P valid tape batches
    refine ⟨cost, auditedRuns_monoWidth run ?_⟩
    rw [Polynomial.eval_add, ← projectedEq]
    exact Nat.le_add_left _ _
  · intro pending free rows tape batches
    obtain ⟨cost, run⟩ :=
      projectedFrom_audited_runs install dispatcher P valid pending free rows tape batches
    refine ⟨cost, auditedRuns_monoWidth run ?_⟩
    rw [Polynomial.eval_add, ← projectedEq]
    exact Nat.le_add_left _ _

end InstalledAuditedRuns

section Assembly

open Affine AffineRecoveryWordsSpec
open TimeModelSpec (Word polyTime)
open OracleDriver (WordRoutine)
open Polynomial (X)
open FieldArithmeticSpec (encodeSpace)

namespace ScalarClosure

private theorem routine_time {α β : Type} {source : α → Word} {target : β → Word}
    {f : α → β} (r : WordRoutine source target f) : polyTime source target f :=
  ⟨r.code, ⟨r.finiteAlphabet⟩⟩

/-- Compose the audited dispatcher with all five outward entry points.
Each resulting code witness is total on its own raw input word. -/
noncomputable def install (C : AuditedController) (fuel width : Polynomial Nat) :
    ClosedController C where
  fuel := fuel
  width := width
  linkedCode := Classical.choice (WordRoutine.of_polyTime
    (closeEntry_time C fuel width C.startLinked (routine_time C.linkedCode)))
  projectedCode := Classical.choice (WordRoutine.of_polyTime
    (closeEntry_time C fuel width C.startProjected (routine_time C.projectedCode)))
  fromCode := Classical.choice (WordRoutine.of_polyTime
    (closeEntry_time C fuel width C.startProjectedFrom (routine_time C.fromCode)))
  seedCode := Classical.choice (WordRoutine.of_polyTime
    (closeSeedReply_time C fuel width (routine_time C.seedCode)))
  boolCode := Classical.choice (WordRoutine.of_polyTime
    (closeBoolReply_time C fuel width (routine_time C.boolCode)))

end ScalarClosure

private noncomputable def entryTime (C : AuditedController) (K : ClosedController C) :
    Polynomial Nat :=
  C.linkedCode.code.time + C.projectedCode.code.time + C.fromCode.code.time +
    K.linkedCode.code.time + K.projectedCode.code.time + K.fromCode.code.time

private noncomputable def recoveryTime (C : AuditedController) (K : ClosedController C)
    (visits width : Polynomial Nat) : Polynomial Nat :=
  X + entryTime C K + visits * (auditedVisitTime C).comp width +
    visits * (closedVisitTime K).comp width

private theorem pairedBoundedRuns {C : AuditedController} {m : Nat} {start : Word → Port}
    (K : ClosedController C) (width : Polynomial Nat) (input : Word) (schedule : AuditSchedule)
    (openCode : WordRoutine id portWord start)
    (closedCode : WordRoutine id closedWord (closeEntry C K.fuel K.width start))
    (openStartFits : openCode.code.time.eval input.length ≤ (entryTime C K).eval input.length)
    (closedStartFits : closedCode.code.time.eval input.length ≤ (entryTime C K).eval input.length)
    (fits : width.eval input.length ≤ K.width.eval input.length)
    (visits : AuditAgreement.Within (K.fuel.eval input.length) schedule)
    (runs : ∀ tape replies, ∃ cost, AuditedRuns C m (width.eval input.length)
      tape replies schedule 0 0 (start input) cost) :
    AuditedBoundedRun C m start openCode (width + X + 1)
      (recoveryTime C K K.fuel (width + X + 1)) input schedule ∧
    ClosedBoundedRun K (closeEntry C K.fuel K.width start) closedCode (width + X + 1)
      (recoveryTime C K K.fuel (width + X + 1)) input schedule := by
  have hvis (tape : Nat → Bool) (replies : SeedReplies) :=
    visits tape replies 0 0
  constructor
  · intro tape replies
    obtain ⟨cost, run⟩ := runs tape replies
    have hwidth : width.eval input.length ≤ (width + X + 1).eval input.length := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    have hwider := auditedRuns_monoWidth run hwidth
    refine ⟨cost, hwider, ?_⟩
    have hstart := (openCode.code.outputsFun input).steps_le_m.trans openStartFits
    change openCode.work input ≤ _ at hstart
    have hcost := (auditedWork_le hwider).trans (Nat.mul_le_mul_right _ (hvis tape replies))
    simp only [recoveryTime, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_one] at hcost ⊢
    omega
  · intro tape replies
    obtain ⟨cost, run, hcost⟩ :=
      closedBoundedRun_of_audited K input schedule closedCode width fits hvis runs tape replies
    refine ⟨cost, run, hcost.trans ?_⟩
    simp only [recoveryTime, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_comp]
    omega

/-- The proof after installation of the audited word machines. This fixes one
uniform resource bound and installs the internal scalar loop on their public
entry points. -/
theorem recoveryWords_of_auditedControllers
    (openMachines : ∀ m : Nat, 3 ≤ m → ∃ (C : AuditedController) (linkedWidth : Polynomial Nat),
      Nonempty (ProjectedRecovery.InstalledProjection C m linkedWidth) ∧ C.scalarCorrect m) :
    RecoveryWords := by
  refine ⟨referenceAgreement, ?_⟩
  intro m hm
  obtain ⟨C, _, ⟨installed⟩, scalar⟩ := openMachines m hm
  obtain ⟨width, adequacy⟩ := uniform_audited_runs installed scalar
  let K := ScalarClosure.install C (AuditAgreement.visitsPolynomial m) width
  refine ⟨C, K, width + X + 1, recoveryTime C K K.fuel (width + X + 1), scalar, ?_⟩
  intro P valid
  obtain ⟨linked, projected, fromRows⟩ := adequacy P valid
  refine ⟨?_, ?_, ?_⟩
  · intro points
    apply pairedBoundedRuns K width _ _ C.linkedCode K.linkedCode _ _ le_rfl
      (AuditAgreement.within_linkedAudit_polynomial valid points) (linked points)
    all_goals
      simp only [entryTime, Polynomial.eval_add]
      omega
  · apply pairedBoundedRuns K width _ _ C.projectedCode K.projectedCode _ _ le_rfl
      (AuditAgreement.within_projectedAudit_polynomial valid) projected
    all_goals
      simp only [entryTime, Polynomial.eval_add]
      omega
  · intro pending free rows
    apply pairedBoundedRuns K width _ _ C.fromCode K.fromCode _ _ le_rfl
      (AuditAgreement.within_projectedAuditFrom_polynomial valid pending free rows)
      (fromRows pending free rows)
    all_goals
      simp only [entryTime, Polynomial.eval_add]
      omega


private theorem auditedController_exists (m : Nat) (hm : 3 ≤ m) :
    ∃ (C : AuditedController) (linkedWidth : Polynomial Nat),
      Nonempty (ProjectedRecovery.InstalledProjection C m linkedWidth) ∧ C.scalarCorrect m := by
  obtain ⟨dispatch, dispatchTime, dispatchCorrect, dispatchMalformed⟩ :=
    FieldArithmetic.scalarWordSubroutine m hm
  obtain ⟨start, linkBool, linkScalar, startTime, linkBoolTime, linkScalarTime,
    linkStart, linkBoolEq, linkScalarEq, linkWidth, linkFits⟩ :=
    AffineRecoveryLinkedWords.linkedWords m hm
  obtain ⟨advance, fullness, recovery, startProjected, startFrom, seedReply, projectBool,
    projectScalar, startProjectedEq, startFromTime, seedTime, projectBoolTime, projectScalarTime,
    advances, fullnessEq, recoveryEq, startFromEq, seedEq, projectBoolEq, projectScalarEq⟩ :=
    ProjectedRecovery.projectedWords start linkBool linkScalar startTime linkBoolTime linkScalarTime
  obtain ⟨linkCode⟩ := WordRoutine.of_polyTime startTime
  obtain ⟨projectCode⟩ := WordRoutine.of_polyTime startProjectedEq.1
  obtain ⟨fromCode⟩ := WordRoutine.of_polyTime startFromTime
  obtain ⟨seedCode⟩ := WordRoutine.of_polyTime seedTime
  obtain ⟨boolCode⟩ := WordRoutine.of_polyTime (routeBool_time linkBoolTime projectBoolTime)
  obtain ⟨scalarCode⟩ := WordRoutine.of_polyTime dispatchTime
  obtain ⟨resultCode⟩ := WordRoutine.of_polyTime (routeScalar_time linkScalarTime projectScalarTime)
  let C : AuditedController := {
    startLinked := start
    startProjected := startProjected
    startProjectedFrom := startFrom
    resumeSeed := seedReply
    resumeBool := routeBool linkBool projectBool
    linkedCode := linkCode
    projectedCode := projectCode
    fromCode := fromCode
    seedCode := seedCode
    boolCode := boolCode
    dispatchScalar := dispatch
    dispatchScalarCode := scalarCode
    resumeScalar := routeScalar linkScalar projectScalar
    resumeScalarCode := resultCode }
  have linked : Recovery.IntegratedLinked C m linkWidth := {
    start := linkStart
    member := by
      intro P valid points history selection point next reached b
      simpa only [C, Recovery.linkedAuditSaved, routeBool_linked] using
        linkBoolEq P valid points history selection point next reached b
    fieldResult := by
      intro P valid points history p hp op a b next reached reply value parsed
      simpa only [C, Recovery.linkedAuditSaved, routeScalar_linked] using
        linkScalarEq P valid points history p hp op a b next reached reply value parsed
    fits := linkFits }
  refine ⟨C, linkWidth, ⟨{
    linked := linked
    linkedBool := linkBool
    linkedScalar := linkScalar
    routeLinkBool := routeBool_linked linkBool projectBool
    routeLinkScalar := routeScalar_linked linkScalar projectScalar
    advance := advance
    continueFullness := fullness
    continueRecovery := recovery
    startProjected := startProjectedEq
    advances := advances
    fullness := fullnessEq
    recovery := recoveryEq
    startFrom := startFromEq
    seed := seedEq
    member := ?_
    fieldResult := ?_ }⟩, dispatchCorrect, dispatchMalformed⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro P b
      exact (routeBool_projected linkBool projectBool b _).trans (projectBoolEq.1 P b)
    · intro P c cs free rows rest b
      exact (routeBool_projected linkBool projectBool b _).trans
        (projectBoolEq.2.1 P c cs free rows rest b)
    · intro P c cs free rows saved b
      exact (routeBool_projected linkBool projectBool b _).trans
        (projectBoolEq.2.2 P c cs free rows saved b)
  · intro P c cs free rows saved result
    exact (routeScalar_projected linkScalar projectScalar result _).trans
      (projectScalarEq P c cs free rows saved result)

/-- The audited and outward word routines, with all charged work bounded by
one polynomial for linked and projected recovery. -/
theorem recoveryWords : RecoveryWords :=
  recoveryWords_of_auditedControllers auditedController_exists

end Assembly
end TopicsUA.CSP.Runtime.AffineRecoveryWords
