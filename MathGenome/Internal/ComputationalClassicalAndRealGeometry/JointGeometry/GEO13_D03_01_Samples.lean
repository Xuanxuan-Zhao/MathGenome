import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Samples
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_AlgebraicRCF
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.CertificateSamples

open OrderedRing JointGeometry.Specs JointGeometry.Specs.CAD
  JointGeometry.Specs.CAD.Verify JointGeometry.Specs.CADQE
open Specs.CAD.Truth (Prefix realPoint matrixTruth)
open Specs.CertificateSamples
open JointGeometry.GEO02_C05_06_Candidates.Specs (decode)
open private readPoint_exact schedule_ofPrefix_wellFormed
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Verify
open private matrixTruth_correct from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Truth

abbrev rationalMatrix := @Specs.CertificateSamples.rationalMatrix
abbrev check := @Specs.CertificateSamples.check
abbrev solveUsing := @Specs.CertificateSamples.solveUsing

theorem encodeAll : EncodeAll := by
  intro n a
  obtain ⟨_, _, repr, _⟩ := GEO02_C05_06.exactArithmetic
  choose code hcode using fun i => repr (a i)
  let c : Codes n := fun i =>
    let p := (code i).polynomial
    ⟨List.ofFn (fun j : Fin (p.natDegree + 1) => p.coeff j), (code i).lower, (code i).upper⟩
  refine ⟨c, fun i => ⟨code i, ?_, rfl, rfl, hcode i⟩⟩
  exact (GEO02_C05_06_Candidates.decode_coefficients _).symm

private theorem withParameters_qf {k n : ℕ} (f : Formula (ℚ ⊕ Fin k) n) (hf : f.IsQF) :
    f.withParameters.IsQF := (Formula.isQF_replace _ _ _).mpr hf

private theorem matrix_qf {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
    (hf : f.IsQF) : (rationalMatrix c f).IsQF := by
  unfold rationalMatrix Specs.CertificateSamples.rationalMatrix
  generalize List.finRange k = is
  induction is with
  | nil => exact withParameters_qf f hf
  | cons i is ih => exact ih

section Realization

variable {R : Type} [CommRing R] [LT R]

omit [LT R] in
private theorem eval_horner {n : ℕ} (ι : ℚ →+* R) (y : Fin n → R)
    (t : Term ℚ n) (cs : List ℚ) :
    (horner t cs).eval ι y = (decode cs).eval₂ ι (t.eval ι y) := by
  induction cs with
  | nil => simp [horner, Term.eval, decode]
  | cons q cs ih => simp [horner, Term.eval, decode, ih, Polynomial.eval₂_add, Polynomial.eval₂_mul]

private theorem matrix_append {k n : ℕ} (ι : ℚ →+* R) (c : Codes k)
    (f : Formula (ℚ ⊕ Fin k) n) (b : Fin k → R) (x : Fin n → R) :
    (rationalMatrix c f).realize ι (Fin.append b x) ↔
      (∀ i, (isolator (.var (i.castAdd n)) (c i)).realize ι (Fin.append b x)) ∧
        f.interpret (Sum.elim ι b) x := by
  unfold rationalMatrix Specs.CertificateSamples.rationalMatrix
  have fold (is : List (Fin k)) :
      (is.foldr (fun i g => .conj (isolator (.var (i.castAdd n)) (c i)) g)
        f.withParameters).realize ι (Fin.append b x) ↔
      (∀ i ∈ is, (isolator (.var (i.castAdd n)) (c i)).realize ι (Fin.append b x)) ∧
        f.interpret (Sum.elim ι b) x := by
    induction is with
    | nil => simpa using Formula.realize_withParameters f ι b x
    | cons i is ih =>
      change ((isolator (.var (i.castAdd n)) (c i)).realize ι (Fin.append b x) ∧
        (is.foldr (fun j g => .conj (isolator (.var (j.castAdd n)) (c j)) g)
          f.withParameters).realize ι (Fin.append b x)) ↔ _
      rw [ih]
      simp only [List.forall_mem_cons, and_assoc]
  simpa using fold (List.finRange k)

end Realization

private theorem isolated_value (c : RawCoordinate) (a : RealAlgebraic)
    (ha : c.denote.Denotes a) (r : ℝ) :
    ((c.lower : ℝ) < r ∧ r < (c.upper : ℝ) ∧
      (decode c.coefficients).eval₂ (algebraMap ℚ ℝ) r = 0) ↔ r = (a : ℝ) := by
  obtain ⟨code, hp, hl, hu, hcode⟩ := ha
  change code.polynomial = decode c.coefficients at hp
  change code.lower = c.lower at hl
  change code.upper = c.upper at hu
  rw [← hp, ← hl, ← hu]
  obtain ⟨v, _, uniq⟩ := code.isolates.2.2.2
  have ha' : ((code.lower : ℝ) < (a : ℝ) ∧ (a : ℝ) < (code.upper : ℝ) ∧
      (code.polynomial.map (algebraMap ℚ ℝ)).eval (a : ℝ) = 0) := by
    simpa only [Specs.Denotes, Polynomial.eval₂_eq_eval_map] using hcode
  constructor
  · intro hr
    exact (uniq r (by simpa only [Polynomial.eval₂_eq_eval_map] using hr)).trans (uniq _ ha').symm
  · rintro rfl
    exact hcode

private theorem ratMap_real (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl

private theorem isolator_real {k n : ℕ} (c : Codes k) (a : Fin k → RealAlgebraic)
    (hc : Encodes c a) (b : Fin k → ℝ) (x : Fin n → ℝ) (i : Fin k) :
    (isolator (.var (i.castAdd n)) (c i)).realize (algebraMap ℚ ℝ) (Fin.append b x) ↔
      b i = (a i : ℝ) := by
  simpa only [isolator, Formula.realize, Formula.interpret, Sign.holds, eval_horner,
    Term.eval, Fin.append_left, ← sub_eq_add_neg, sub_pos, ratMap_real] using
      isolated_value (c i) (a i) (hc i) (b i)

private theorem transfer {n : ℕ} (f : Formula ℚ n) (x : Fin n → RealAlgebraic) :
    f.realize (algebraMap ℚ RealAlgebraic) x ↔ f.realize (algebraMap ℚ ℝ) (realPoint x) := by
  have h := GEO13_QE.elementary (algebraMap RealAlgebraic ℝ) RealAlgebraic.strictMono_algebraMap
    (algebraMap ℚ RealAlgebraic) f x
  have hpoint : (algebraMap RealAlgebraic ℝ : RealAlgebraic → ℝ) ∘ x = realPoint x := by
    funext i
    rfl
  simpa only [← IsScalarTower.algebraMap_eq ℚ RealAlgebraic ℝ, hpoint] using h

private theorem realPoint_append {k n : ℕ} (b : Fin k → RealAlgebraic)
    (x : Fin n → RealAlgebraic) :
    realPoint (Fin.append b x) = Fin.append (realPoint b) (realPoint x) := by
  funext i
  induction i using Fin.addCases <;> simp [realPoint, Fin.append_left]

private theorem isolator_algebraic {k n : ℕ} (c : Codes k) (a : Fin k → RealAlgebraic)
    (hc : Encodes c a) (b : Fin k → RealAlgebraic) (x : Fin n → RealAlgebraic) (i : Fin k) :
    (isolator (.var (i.castAdd n)) (c i)).realize (algebraMap ℚ RealAlgebraic) (Fin.append b x) ↔
      b i = a i := by
  rw [transfer, realPoint_append, isolator_real c a hc]
  exact Subtype.val_injective.eq_iff

private theorem matrix_characterization {R : Type} [CommRing R] [LT R] {k n : ℕ}
    (ι : ℚ →+* R) (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n) (a : Fin k → R)
    (h : ∀ (b : Fin k → R) (x : Fin n → R) (i : Fin k),
      (isolator (.var (i.castAdd n)) (c i)).realize ι (Fin.append b x) ↔ b i = a i)
    (y : Fin (k + n) → R) :
    (rationalMatrix c f).realize ι y ↔
      ∃ x : Fin n → R, y = Fin.append a x ∧ f.interpret (Sum.elim ι a) x := by
  constructor
  · intro hy
    let b := fun i : Fin k => y (i.castAdd n)
    let x := fun i : Fin n => y (Fin.natAdd k i)
    have e : Fin.append b x = y := Fin.append_castAdd_natAdd
    rw [← e, matrix_append] at hy
    have hba : b = a := funext fun i => (h b x i).mp (hy.1 i)
    exact ⟨x, e.symm.trans (congrArg (fun p => Fin.append p x) hba), hba ▸ hy.2⟩
  · rintro ⟨x, rfl, hx⟩
    exact (matrix_append ι c f a x).mpr ⟨fun i => (h a x i).mpr rfl, hx⟩

theorem matrixExact : MatrixExact := by
  intro k n c f a hc
  exact ⟨matrix_qf c f,
    matrix_characterization _ c f _ (isolator_real c a hc),
    matrix_characterization _ c f _ (isolator_algebraic c a hc)⟩

private theorem cast_existsOnly {m n j : ℕ} (e : n = j) (p : Prefix m n) :
    (show Prefix m j from e ▸ p).existsOnly ↔ p.existsOnly := by
  subst j
  rfl

private theorem grow_existsOnly {m : ℕ} (r d : ℕ) (p : Prefix m (d + r))
    (hp : p.existsOnly) : (existentialBlock.grow m r d p).existsOnly := by
  induction r generalizing d with
  | zero => exact hp
  | succ r ih =>
    simp only [existentialBlock.grow, Prefix.existsOnly]
    exact ih _ _ ((cast_existsOnly _ _).mpr hp)

private theorem existentialBlock_only (m : ℕ) : (existentialBlock m).existsOnly := by
  unfold existentialBlock
  apply grow_existsOnly
  have castDone {j : ℕ} (hj : m = j) (e : Prefix m m = Prefix m j) :
      (cast e (.done : Prefix m m)).existsOnly := by
    subst j
    exact True.intro
  exact castDone (Nat.zero_add m).symm _

private theorem prefix_exists {R : Type} [CommRing R] [LT R] (ι : ℚ →+* R)
    {m n : ℕ} (p : Prefix m n) (h : p.existsOnly) (f : Formula ℚ m) (x : Fin n → R) :
    (p.formula f).realize ι x ↔ ∃ y, p.restrict y = x ∧ f.realize ι y := by
  induction p with
  | done => simp [Prefix.formula, Prefix.restrict]
  | @step d q p ih =>
    cases q with
    | all => exact False.elim h
    | ex =>
      change (∃ t, (p.formula f).realize ι (Fin.snoc x t)) ↔
        ∃ y, Fin.init (p.restrict y) = x ∧ f.realize ι y
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨y, hy, hf⟩ := (ih h _).mp ht
        exact ⟨y, by rw [hy, Fin.init_snoc], hf⟩
      · rintro ⟨y, hy, hf⟩
        refine ⟨p.restrict y (Fin.last d), (ih h _).mpr ⟨y, ?_, hf⟩⟩
        rw [← hy, Fin.snoc_init_self]

private theorem block_exists {R : Type} [CommRing R] [LT R] (ι : ℚ →+* R)
    {m : ℕ} (f : Formula ℚ m) :
    ((existentialBlock m).formula f).realize ι Fin.elim0 ↔ ∃ y, f.realize ι y := by
  rw [prefix_exists ι _ (existentialBlock_only m)]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Subsingleton.elim _ _, hy⟩⟩

theorem sentenceExact : SentenceExact := by
  intro k n c f a hc
  obtain ⟨_, hreal, halg⟩ := matrixExact c f a hc
  refine ⟨?_, ?_, ?_⟩
  · rw [block_exists]
    exact ⟨fun ⟨y, hy⟩ => let ⟨x, _, hx⟩ := (hreal y).mp hy; ⟨x, hx⟩,
      fun ⟨x, hx⟩ => ⟨_, (hreal _).mpr ⟨x, rfl, hx⟩⟩⟩
  · rw [block_exists]
    exact ⟨fun ⟨y, hy⟩ => let ⟨x, _, hx⟩ := (halg y).mp hy; ⟨x, hx⟩,
      fun ⟨x, hx⟩ => ⟨_, (halg _).mpr ⟨x, rfl, hx⟩⟩⟩
  · have hzero : realPoint (Fin.elim0 : Fin 0 → RealAlgebraic) = Fin.elim0 := Subsingleton.elim _ _
    simpa only [hzero] using
      (transfer ((existentialBlock (k + n)).formula (rationalMatrix c f)) Fin.elim0).symm

open private opsSign from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Verify

private theorem evalTerm_exact (B : Backend) (hB : B.Exact) {n : ℕ} (x : Fin n → B.Code)
    (t : Term ℚ n) :
    (hB.value (evalTerm B x t) : ℝ) =
      t.eval (algebraMap ℚ ℝ) (realPoint (fun i => hB.value (x i))) := by
  induction t <;> simp_all [evalTerm, Term.eval, realPoint, hB.ops.rat, hB.ops.add, hB.ops.mul,
    hB.ops.neg]

private theorem checkMatrix_exact (B : Backend) (hB : B.Exact) {n : ℕ} (x : Fin n → B.Code)
    (f : Formula ℚ n) (hf : f.IsQF) :
    matrixTruth (fun t => B.ops.sign (evalTerm B x t)) f = true ↔
      f.realize (algebraMap ℚ RealAlgebraic) (fun i => hB.value (x i)) := by
  rw [transfer]
  apply matrixTruth_correct f _ _ hf
  intro t _
  rw [opsSign hB.ops, evalTerm_exact B hB]
  change _ = SignType.sign (MvPolynomial.aeval _ t.toPolynomial)
  rw [MvPolynomial.aeval_def, Term.eval_toPolynomial]

private theorem bareSample_denotes {n : ℕ} (c : Codes n) (a : Fin n → RealAlgebraic)
    (h : (bareSample c).coordinates.length = n) :
    ((bareSample c).denote h).Denotes a ↔ Encodes c a := by
  simp only [Sample.Denotes, Encodes, bareSample, RawSample.denote, List.get_ofFn]
  rfl

private theorem checkPoint_exact (B : Backend) (hB : B.Exact) {n : ℕ}
    (c : Codes n) (f : Formula ℚ n) (hf : f.IsQF) :
    (match readPoint B (bareSample c) with
      | none => false
      | some x => matrixTruth (fun t => B.ops.sign (evalTerm B x t)) f) = true ↔
      ∃ y, Encodes c y ∧ f.realize (algebraMap ℚ RealAlgebraic) y := by
  have hr (y : Fin n → RealAlgebraic) :
      (∃ x, readPoint B (bareSample c) = some x ∧ (fun i => hB.value (x i)) = y) ↔
        Encodes c y := by
    rw [readPoint_exact B hB]
    exact ⟨fun ⟨h, hy⟩ => (bareSample_denotes _ _ h).mp hy,
      fun hy => ⟨by simp [bareSample], (bareSample_denotes _ _ _).mpr hy⟩⟩
  constructor
  · intro h
    cases he : readPoint B (bareSample c) with
    | none => simp [he] at h
    | some x =>
      exact ⟨_, (hr _).mp ⟨x, he, rfl⟩, (checkMatrix_exact B hB x f hf).mp (by simpa [he] using h)⟩
  · rintro ⟨y, hy, hf'⟩
    obtain ⟨x, hx, rfl⟩ := (hr y).mpr hy
    simpa [hx] using (checkMatrix_exact B hB x f hf).mpr hf'

private theorem append_encodes {k n : ℕ} (c : Codes k) (w : Codes n)
    (a : Fin k → RealAlgebraic) (x : Fin n → RealAlgebraic) :
    Encodes (Fin.append c w) (Fin.append a x) ↔ Encodes c a ∧ Encodes w x := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [Fin.append_left] using h (i.castAdd n),
      fun i => by simpa using h (Fin.natAdd k i)⟩
  · rintro ⟨ha, hx⟩ i
    induction i using Fin.addCases
    · simpa [Fin.append_left] using ha _
    · simpa using hx _

theorem checkExact : CheckExact := by
  intro B hB k n c f w hf
  have hpoint : Specs.CertificateSamples.check B c f w = true ↔
      ∃ y, Encodes (Fin.append c w) y ∧ f.withParameters.realize (algebraMap ℚ RealAlgebraic) y := by
    unfold Specs.CertificateSamples.check
    have he := checkPoint_exact B hB (Fin.append c w) f.withParameters (withParameters_qf f hf)
    cases h : readPoint B (bareSample (Fin.append c w)) <;> simpa only [h] using he
  refine hpoint.trans ?_
  constructor
  · rintro ⟨y, hy, hreal⟩
    let a := fun i : Fin k => y (i.castAdd n)
    let x := fun i : Fin n => y (Fin.natAdd k i)
    have e : Fin.append a x = y := Fin.append_castAdd_natAdd
    rw [← e] at hy hreal
    exact ⟨a, x, (append_encodes c w a x).mp hy |>.1, (append_encodes c w a x).mp hy |>.2,
      (Formula.realize_withParameters f _ a x).mp hreal⟩
  · rintro ⟨a, x, ha, hx, hreal⟩
    exact ⟨Fin.append a x, (append_encodes c w a x).mpr ⟨ha, hx⟩,
      (Formula.realize_withParameters f _ a x).mpr hreal⟩

private theorem prefix_append_done {m n : ℕ} (p : Prefix m n) : p.append .done = p := by
  induction p with
  | done => rfl
  | step q p ih => simp [Prefix.append, ih]

private theorem verifiedSample (B : Backend) (hB : B.Exact)
    (run : Schedule 0 → RawTree 0) (hr : ComputesTrees B run)
    {m : ℕ} (f : Formula ℚ m) (hf : f.IsQF) :
    let pre := existentialBlock m
    let schedule := Schedule.ofPrefix f pre
    let tree := run schedule
    verifier B schedule tree = true ∧
    ((witnessFrom pre tree).isSome = true ↔ (pre.formula f).realize (algebraMap ℚ ℝ) Fin.elim0) ∧
    ∀ s, witnessFrom pre tree = some s →
      ∃ (hlen : s.coordinates.length = m) (y : Fin m → RealAlgebraic),
        (s.denote hlen).Denotes y ∧ f.realize (algebraMap ℚ ℝ) (realPoint y) := by
  intro pre schedule tree
  have hv : verifier B schedule tree = true :=
    hr _ (schedule_ofPrefix_wellFormed _ hf _ _)
  let d : PrenexData m := ⟨m, .done, f⟩
  have hs := JointGeometry.CAD.QE.verifiedWitness B hB pre d tree (existentialBlock_only m) hf
  simpa only [d, PrenexData.formula, Prefix.formula, prefix_append_done] using And.intro hv (hs (by
    simpa only [d, prefix_append_done] using hv))

private theorem extractedWitness (B : Backend) (hB : B.Exact) {k n : ℕ}
    (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n) (a : Fin k → RealAlgebraic) (hc : Encodes c a)
    (hf : f.IsQF) (s : RawSample (k + n)) (hlen : s.coordinates.length = k + n)
    (y : Fin (k + n) → RealAlgebraic) (hy : (s.denote hlen).Denotes y)
    (hreal : (rationalMatrix c f).realize (algebraMap ℚ ℝ) (realPoint y)) :
    ∃ w, witnessCodes s = some w ∧ Specs.CertificateSamples.check B c f w = true ∧
      ∃ x : Fin n → RealAlgebraic, Encodes w x ∧
        f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x := by
  obtain ⟨x, rfl, hx⟩ := (matrixExact c f a hc).2.2 y |>.mp ((transfer _ _).mpr hreal)
  let w : Codes n := fun i => s.coordinates.get ((Fin.natAdd k i).cast hlen.symm)
  have hw : Encodes w x := fun i => by
    have hi := hy (Fin.natAdd k i)
    change (w i).denote.Denotes (Fin.append a x (Fin.natAdd k i)) at hi
    simpa only [Fin.append_right] using hi
  exact ⟨w, by simp [witnessCodes, hlen, w], (checkExact B hB c f w hf).mpr ⟨a, x, hc, hw, hx⟩,
    x, hw, hx⟩

theorem solveExact : SolveExact := by
  intro B hB run hr k n c f a hc hf out
  let pre := existentialBlock (k + n)
  let m := rationalMatrix c f
  let schedule := Schedule.ofPrefix m pre
  let tree := run schedule
  obtain ⟨hv, htruth, hs⟩ := verifiedSample B hB run hr m (matrix_qf c f hf)
  have hout : out = (do
    let s ← witnessFrom pre tree
    let w ← witnessCodes s
    if Specs.CertificateSamples.check B c f w then some w else none) := by
    change (if verifier B schedule tree then _ else none) = _
    rw [ite_eq_left hv]
  have hcase (s : RawSample (k + n)) (h : witnessFrom pre tree = some s) :
      ∃ w, out = some w ∧ Specs.CertificateSamples.check B c f w = true ∧
        ∃ x : Fin n → RealAlgebraic, Encodes w x ∧
          f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x := by
    obtain ⟨hlen, y, hy, hreal⟩ := hs s h
    obtain ⟨w, hw, hcheck, hx⟩ := extractedWitness B hB c f a hc hf s hlen y hy hreal
    exact ⟨w, by simp [hout, h, hw, hcheck], hcheck, hx⟩
  have hsome : out.isSome = true ↔ (witnessFrom pre tree).isSome = true := by
    cases h : witnessFrom pre tree with
    | none => simp [hout, h]
    | some s =>
      obtain ⟨w, hw, _⟩ := hcase s h
      simp [hw]
  obtain ⟨hreal, halg, htransfer⟩ := sentenceExact c f a hc
  refine ⟨hsome.trans (htruth.trans hreal), hsome.trans (htruth.trans (htransfer.trans halg)), ?_⟩
  intro w hw
  cases h : witnessFrom pre tree with
  | none => simp [hout, h] at hw
  | some s =>
    obtain ⟨w', hw', hc', hx⟩ := hcase s h
    obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
    exact ⟨hc', hx⟩

open _root_.Specs.JointGeometry.GEO02_C05_06_Compare (RationalContext rationalSubfield)

/-- Both the verifier arithmetic and tree construction use the specified
isolation algorithms. The rational context is the only input. -/
noncomputable def concreteSolver (C : RationalContext rationalSubfield) : Solver :=
  let A := JointGeometry.GEO02_C05_06.algorithms C
  ⟨JointGeometry.CAD.Verify.algebraicBackend C A, JointGeometry.CAD.QE.compute C A⟩

theorem concreteSolver_exact (C : RationalContext rationalSubfield) : (concreteSolver C).Exact :=
  ⟨⟨JointGeometry.CAD.Verify.algebraicBackend_exact C
      (JointGeometry.GEO02_C05_06.algorithms C)⟩,
    JointGeometry.CAD.QE.compute_correct C (JointGeometry.GEO02_C05_06.algorithms C)⟩

theorem effectiveSamples : EffectiveSamples := by
  obtain ⟨C⟩ := JointGeometry.GEO02_C05_06_Compare.rationalContextExists
  exact ⟨concreteSolver C, concreteSolver_exact C⟩

end JointGeometry.CertificateSamples
