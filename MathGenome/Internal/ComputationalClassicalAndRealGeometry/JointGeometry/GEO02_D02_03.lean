import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Loop
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Discriminant
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_FibreRadical
import MathGenome.Internal.AlgebraCore.P103.Ch06.AffineIntegralClosureFinite
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace JointGeometry.Normalization

open _root_.Specs.GEO02.D02_03
open _root_.Specs.GEO02.D02_03.Loop
open _root_.Specs.GEO02.D02_03.Adjunction
open JointGeometry.GEO02_D02_03_Discriminant.Specs
open JointGeometry.GEO02.Normalization (computeRadicalFromRepresentative)
open Polynomial

/-- The conditional procedure with the input radical program. -/
abbrev conditionalNormalization : conditionalNormalizationType := @normalize

open private LoopState LoopState.code LoopState.intermediate LoopState.test LoopState.testValid
  LoopState.testValue LoopState.trace LoopState.mk initialState stepCorrect stateWellFounded submodule_strict
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Loop
open private cmp from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_Adjunction
open private paddedExponent_ofFn currentRepresentative finitePresentedFibre rationalCode paddedExponent ratCode
  ratCode_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_03_FibreRadical

section PlaneLoop

variable {A K : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
  [Algebra ℚ[X] A] [IsScalarTower ℚ ℚ[X] A] [Module.Finite ℚ[X] A]
  [Field K] [Algebra A K] [Algebra ℚ K] [IsScalarTower ℚ A K] [IsFractionRing A K]
  [IsNoetherianRing A] [Module.Finite A (integralClosure A K)]
  (E : EffectiveField ℚ) (P : BasePresentation E.toScalarCoding A)
  (a : ℚ[X]) (ha : a ≠ 0) {p : PolynomialCode}
  (hp : p.Valid E.toScalarCoding P.code.1)
  (hpa : P.evalCode p = algebraMap ℚ[X] A a)
  (hnz : P.evalCode p ≠ 0) (hn : IsIntegrallyClosed (Localization.Away (P.evalCode p)))

set_option backward.isDefEq.respectTransparency false in
private def planeIteration (s : LoopState (K := K) E P p) :
    {Q : EmbeddedPresentation // outputCorrect (K := K) E P (P.evalCode p) Q} := by
  let Q := (LoopState.code s)
  have hr : (Q.evalCode K P (LoopState.test s) : K) = algebraMap A K (algebraMap ℚ[X] A a) :=
    (LoopState.testValue s).trans (congrArg (algebraMap A K) hpa)
  let gs := computeRadicalFromRepresentative P Q (cmp Q.presentation.1)
    (algebraMap ℚ[X] A a) (LoopState.test s) (LoopState.intermediate s).1 (LoopState.testValid s) hr
    (finitePresentedFibre P Q (LoopState.intermediate s) a ha (LoopState.test s) hr)
  have hgs : Q.RadicalGenerators K P (P.evalCode p) gs.val := hpa.symm ▸ gs.property
  let out := quotientProcedure E P Q (LoopState.test s) gs.val
    (LoopState.intermediate s).1 (LoopState.testValid s) hgs.1
  have hc := stepCorrect E P s hnz hn gs.val hgs out.val out.property
  if stop : out.val.2 = true then
    exact ⟨Q, hc.1 stop⟩
  else
    have htest : Q.eval K P ((LoopState.test s).denote E.toScalarCoding Q.presentation.1) ≠ 0 :=
      fun h => hnz (IsFractionRing.injective A K ((LoopState.testValue s).symm.trans (h.trans (map_zero _).symm)))
    let next := adjunctionProcedure E P Q (LoopState.test s) out.val.1
      (LoopState.intermediate s).1 (LoopState.testValid s) out.property.1 htest
    have hstep := hc.2 stop next.val next.property
    let test := currentRepresentative P (cmp P.code.1) next.val
      hstep.2.1.1 p hp (hstep.2.1.2.1 (P.evalCode p))
    let t : LoopState (K := K) E P p :=
      LoopState.mk next.val hstep.2.1 test.val test.property.1 test.property.2
        ((LoopState.trace s).tail hstep)
    have hlt : Q.image K P < (LoopState.code t).image K P := hstep.2.2.choose_spec.2.1
    exact planeIteration t
termination_by s
decreasing_by exact submodule_strict E P (LoopState.intermediate s) (LoopState.intermediate t) hlt

end PlaneLoop

def normalizeFiniteFibre : finiteFibreNormalizationType := by
  intro A K _ _ _ _ _ _ _ _ _ _ _ _ E P a ha p hp hpa hnz hn
  letI : IsNoetherianRing A :=
    isNoetherianRing_of_surjective _ _ P.eval.toRingHom P.surjective
  exact planeIteration (K := K) E P a ha hp hpa hnz hn (initialState E P p hp)

private def encodePlane (E : EffectiveField ℚ) {d : ℕ} (f : Fin (d + 1) → CoefficientCode) :
    {p : PolynomialCode // p.Valid E.toScalarCoding 2} :=
  rationalCode E 2 ((List.ofFn fun i => (f i).map fun (j, q) => ([i.val, j], q)).flatten)

private theorem coordinateMonomial (i j : ℕ) (q : ℚ) :
    planeCoordinates (MvPolynomial.monomial (Exponent.toFinsupp ![i, j]) q) =
      Polynomial.monomial i (Polynomial.monomial j q) := by
  ext k l
  simp only [planeCoordinates, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map, Polynomial.coeff_monomial]
  erw [MvPolynomial.coeff_uniqueAlgEquiv ℚ (σ := Fin 1) _ l,
    MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_monomial]
  have he : Exponent.toFinsupp ![i, j] = (Finsupp.single (default : Fin 1) l).cons k
      ↔ k = i ∧ l = j := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    have hk : (Exponent.toFinsupp ![i, j]) 0 = i := rfl
    have hl : (Exponent.toFinsupp ![i, j]) 1 = j := rfl
    have hl' : ((Finsupp.single (default : Fin 1) l).cons k) 1 = l := by
      change ((Finsupp.single (default : Fin 1) l).cons k) (Fin.succ 0) = l
      rw [Finsupp.cons_succ, show (0 : Fin 1) = default from rfl, Finsupp.single_eq_same]
    rw [hk, hl, hl', Finsupp.cons_zero, eq_comm (a := i), eq_comm (a := j)]
  by_cases hi : k = i
  · rw [ite_eq_left hi.symm, Polynomial.coeff_monomial]
    by_cases hj : l = j
    · rw [ite_eq_left (he.mpr ⟨hi, hj⟩), ite_eq_left hj.symm]
    · rw [ite_eq_right (fun h => hj (he.mp h).2), ite_eq_right (Ne.symm hj)]
  · rw [ite_eq_right (fun h => hi (he.mp h).1), ite_eq_right (Ne.symm hi), Polynomial.coeff_zero]

private theorem denoteEncodePlane (E : EffectiveField ℚ) (F : PlanePolynomial)
    (d : ℕ) (f : Fin (d + 1) → CoefficientCode)
    (hd : F.natDegree = d) (hf : ∀ i, denoteCoefficient (f i) = F.coeff i) :
    planeCoordinates ((encodePlane E f).val.denote E.toScalarCoding 2) = F := by
  let valueTerm (t : List ℕ × ℚ) : PlanePolynomial :=
    planeCoordinates (MvPolynomial.monomial
      (Exponent.toFinsupp (paddedExponent 2 (List.ofFn (paddedExponent 2 t.1))))
      (GEO02.IncrementalLinear.value (ratCode E t.2)))
  have hterm (i j : ℕ) (q : ℚ) : valueTerm ([i, j], q) =
      Polynomial.monomial i (Polynomial.monomial j q) := by
    unfold valueTerm
    rw [ratCode_value]
    rw [paddedExponent_ofFn]
    have he : paddedExponent 2 [i, j] = ![i, j] := by
      funext l
      fin_cases l <;> rfl
    rw [he]
    exact coordinateMonomial i j q
  have hcoeff (i : Fin (d + 1)) :
      (((f i).map fun (j, q) => ([i.val, j], q)).map valueTerm).sum =
        Polynomial.monomial i (F.coeff i) := by
    rw [← hf i, denoteCoefficient, map_list_sum (Polynomial.monomial (i : ℕ))]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨j, q⟩ _
    exact hterm i j q
  unfold encodePlane rationalCode PolynomialCode.denote SparseStorage.denote
  simp only [List.map_map, map_list_sum]
  change ((List.ofFn fun i => (f i).map fun (j, q) => ([i.val, j], q)).flatten.map
    valueTerm).sum = F
  rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn]
  simp only [Function.comp_apply, hcoeff, List.sum_ofFn]
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (F.coeff i))]
  exact (F.as_sum_range' (d + 1) (by omega)).symm

noncomputable def planePresentation : planePresentationType := by
  intro E F d f hd hf
  let r := encodePlane E f
  have hr := denoteEncodePlane E F d f hd hf
  refine ⟨⟨(2, [r.val]), ?_, planeEvaluation F, ?_, ?_⟩, rfl, ?_⟩
  · intro s hs
    have : s = r.val := List.mem_singleton.mp hs
    exact this ▸ r.property
  · exact (AdjoinRoot.mk_surjective (g := F)).comp planeCoordinates.surjective
  · ext g
    change g ∈ Ideal.span {b | ∃ c ∈ [r.val], c.denote E.toScalarCoding 2 = b} ↔ _
    have he : {b | ∃ c ∈ [r.val], c.denote E.toScalarCoding 2 = b} =
        {r.val.denote E.toScalarCoding 2} := by ext b; simp
    rw [he, Ideal.mem_span_singleton, RingHom.mem_ker]
    change r.val.denote E.toScalarCoding 2 ∣ g ↔ AdjoinRoot.mk F (planeCoordinates g) = 0
    rw [AdjoinRoot.mk_eq_zero, ← hr]
    exact ⟨fun h => map_dvd _ h, fun h => by simpa using map_dvd planeCoordinates.symm h⟩
  · ext i
    simp


private theorem renameDenoteCast (E : EffectiveField ℚ) {n m : ℕ} (h : n = m)
    (r : PolynomialCode) :
    MvPolynomial.rename (Fin.cast h) (r.denote E.toScalarCoding n) =
      r.denote E.toScalarCoding m := by
  subst m
  simp

private theorem planeFiniteNormalization {F : PlanePolynomial} (hI : Irreducible F) :
    letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hI.prime
    Module.Finite (AdjoinRoot F) (integralClosure (AdjoinRoot F) (FractionRing (AdjoinRoot F))) := by
  let : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hI.prime
  let K := FractionRing (AdjoinRoot F)
  let : IsScalarTower ℚ (AdjoinRoot F) K := inferInstance
  exact (P103.Ch06.AffineIntegralClosureFinite.affine_integral_closure
    ℚ (AdjoinRoot F) K K).1

set_option backward.isDefEq.respectTransparency false in
noncomputable def normalizePresentedPlane : presentedPlaneNormalizationType := by
  intro E F d f hM hI hd hdF hf P hn hP
  letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hI.prime
  let K := FractionRing (AdjoinRoot F)
  letI : IsScalarTower ℚ (AdjoinRoot F) K := inferInstance
  letI : Module.Finite (AdjoinRoot F) (integralClosure (AdjoinRoot F) K) :=
    planeFiniteNormalization hI
  letI : Module.Finite ℚ[X] (AdjoinRoot F) := hM.finite_adjoinRoot
  let c := GEO02_D02_03_Discriminant.computeDiscriminant d f
  have hc : denoteCoefficient c = F.discr :=
    GEO02_D02_03_Discriminant.discriminantComputation F d f hM hdF hd hf
  let r := encodePlane E (d := 0) fun _ => c
  have hr := denoteEncodePlane E (Polynomial.C F.discr) 0 (fun _ => c) (by simp)
    (fun i => by fin_cases i; simpa using hc)
  have hp : r.val.Valid E.toScalarCoding P.code.1 := hn.symm ▸ r.property
  have hpa : P.evalCode r.val = discriminantImage F := by
    unfold BasePresentation.evalCode
    rw [hP, AlgHom.comp_apply, renameDenoteCast E hn]
    change AdjoinRoot.mk F (planeCoordinates (r.val.denote E.toScalarCoding 2)) = _
    rw [hr]
    rfl
  have hdeg : 0 < F.natDegree := hdF ▸ hd
  have ha := GEO02_D02_03_Discriminant.discriminantNonzero F hM hI hdeg
  have hbase : F.discr ≠ 0 := fun hz => ha (by simp [discriminantImage, hz])
  have hnz : P.evalCode r.val ≠ 0 := hpa.symm ▸ ha
  have hnormal : IsIntegrallyClosed (Localization.Away (P.evalCode r.val)) :=
    hpa.symm ▸ GEO02_D02_03_Discriminant.normalAwayDiscriminant F hM hI hdeg
  let result := normalizeFiniteFibre (K := K) E P F.discr hbase r.val hp hpa hnz hnormal
  exact ⟨result.val, hpa ▸ result.property⟩

noncomputable def normalizePlane : planeNormalizationType := by
  intro E F d f hM hI hd hdF hf
  let P := planePresentation E F d f hdF hf
  let result := normalizePresentedPlane E F d f hM hI hd hdF hf P.val
    P.property.choose P.property.choose_spec
  exact ⟨result.val, P.val, P.property.choose, P.property.choose_spec, result.property⟩

namespace RationalArithmetic

open Nat.Partrec
open Encodable

private structure Program {X Y : Type*} [Primcodable X] [Primcodable Y] (f : X → Y) where
  code : Code
  eval : ∀ x, code.eval (encode x) = Part.some (encode (f x))

namespace Program

set_option backward.isDefEq.respectTransparency false

variable {X Y Z W : Type*} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable W]

private def comp {f : Y → Z} {g : X → Y} (F : Program f) (G : Program g) :
    Program (fun x => f (g x)) :=
  ⟨.comp F.code G.code, fun x => by
    change (G.code.eval (encode x)).bind F.code.eval = _
    rw [G.eval, Part.bind_some, F.eval]⟩

private def fst : Program (@Prod.fst X Y) :=
  ⟨.left, fun ⟨x, y⟩ => by simp [Code.eval, encode_prod_val, Nat.unpair_pair]⟩

private def snd : Program (@Prod.snd X Y) :=
  ⟨.right, fun ⟨x, y⟩ => by simp [Code.eval, encode_prod_val, Nat.unpair_pair]⟩

private def pair {f : X → Y} {g : X → Z} (F : Program f) (G : Program g) :
    Program (fun x => (f x, g x)) :=
  ⟨.pair F.code G.code, fun x => by simp [Code.eval, F.eval, G.eval, encode_prod_val, Seq.seq]⟩

private def binary {f : Y → Z → W} (F : Program (Function.uncurry f))
    {g : X → Y} {h : X → Z} (G : Program g) (H : Program h) : Program (fun x => f (g x) (h x)) :=
  F.comp (G.pair H)

private def natAdd : Program (fun p : ℕ × ℕ => p.1 + p.2) where
  code := .prec Code.id (.comp .succ (.comp .right .right))
  eval := by
    rintro ⟨a, b⟩
    change (Code.prec Code.id _).eval (Nat.pair a b) = _
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Code.eval_prec_succ, ih]
      simp only [Code.eval, Part.bind_eq_bind, Part.bind_some, PFun.coe_val,
        Nat.unpair_pair, encode_nat]
      rfl

private def natMul : Program (fun p : ℕ × ℕ => p.1 * p.2) where
  code := .prec .zero (.comp natAdd.code (.pair (.comp .right .right) .left))
  eval := by
    rintro ⟨a, b⟩
    change (Code.prec .zero _).eval (Nat.pair a b) = _
    induction b with
    | zero => rw [Code.eval_prec_zero]; rfl
    | succ b ih =>
      rw [Code.eval_prec_succ, ih]
      simp only [Code.eval, Part.bind_eq_bind, Part.bind_some, Seq.seq, PFun.coe_val,
        Part.map_eq_map, Part.map_some, Nat.unpair_pair, encode_nat]
      simpa only [encode_prod_val, encode_nat, Nat.mul_succ] using natAdd.eval (a * b, a)

private def natPred : Program Nat.pred where
  code := .comp (.prec .zero (.comp .left .right)) (.pair .zero Code.id)
  eval := by
    intro n
    let p := Code.prec .zero (.comp .left .right)
    change (Code.comp p (.pair .zero Code.id)).eval n = _
    simp only [Code.eval, Seq.seq, pure, PFun.pure, Code.eval_id, Part.bind_eq_bind,
      Part.bind_some, Part.map_eq_map, Part.map_some, encode_nat]
    induction n with
    | zero => exact Code.eval_prec_zero _ _ 0
    | succ n ih =>
      show (Code.prec _ _).eval (Nat.pair 0 (n + 1)) = _
      rw [Code.eval_prec_succ, ih]
      simp only [Code.eval, Part.bind_eq_bind, Part.bind_some, PFun.coe_val, Nat.unpair_pair]
      rfl

private def natSub : Program (fun p : ℕ × ℕ => p.1 - p.2) where
  code := .prec Code.id (.comp natPred.code (.comp .right .right))
  eval := by
    rintro ⟨a, b⟩
    change (Code.prec Code.id _).eval (Nat.pair a b) = _
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Code.eval_prec_succ, ih]
      simp only [Code.eval, Part.bind_eq_bind, Part.bind_some, PFun.coe_val,
        Nat.unpair_pair, encode_nat]
      simpa only [encode_nat, Nat.sub_succ] using natPred.eval (a - b)

private def isZero : Program (fun n : ℕ => n == 0) where
  code := .comp (.prec (.const 1) .zero) (.pair .zero Code.id)
  eval := by
    intro n
    let p := Code.prec (.const 1) .zero
    change (Code.comp p (.pair .zero Code.id)).eval n = _
    simp only [Code.eval, Seq.seq, pure, PFun.pure, Code.eval_id, Part.bind_eq_bind,
      Part.bind_some, Part.map_eq_map, Part.map_some]
    induction n with
    | zero => exact (Code.eval_prec_zero _ _ 0).trans (Code.eval_const 1 0)
    | succ n ih =>
      show (Code.prec _ _).eval (Nat.pair 0 (n + 1)) = _
      rw [Code.eval_prec_succ, ih]
      simp only [Code.eval, Part.bind_eq_bind, Part.bind_some, pure, PFun.pure]
      rfl

private def natEq : Program (fun p : ℕ × ℕ => p.1 == p.2) :=
  let g := isZero.comp (natAdd.comp (natSub.pair (natSub.comp (snd.pair fst))))
  ⟨g.code, fun ⟨a, b⟩ => by
    rw [g.eval]
    congr 2
    change ((a - b + (b - a)) == 0) = (a == b)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega⟩

private def realizer {pre : X → Prop} {post : X → Y → Prop} {f : X → Y}
    (F : Program f) (h : ∀ x, pre x → post x (f x)) :
    Realizer X Y pre post where
  program := F.code
  terminates x _ := by
    have hx : encode (f x) ∈ F.code.eval (encode x) := by simp [F.eval]
    obtain ⟨fuel, hfuel⟩ := Code.evaln_complete.mp hx
    exact ⟨fuel, f x, by simp [runCodeAt, show F.code.evaln fuel (encode x) = some (encode (f x)) from hfuel]⟩
  correct x hx fuel y hy := by
    unfold runCodeAt at hy
    cases hv : F.code.evaln fuel (encode x) with
    | none => simp [hv] at hy
    | some out =>
      have ho := Code.evaln_sound (show out ∈ F.code.evaln fuel (encode x) by simp [hv])
      rw [F.eval] at ho
      have he := Part.mem_some_iff.mp ho
      have : f x = y := by simpa [hv, he] using hy
      exact this ▸ h x hx

end Program

private abbrev Signed := ℕ × ℕ
private abbrev Ratio := Signed × Signed

private def signedValue (a : Signed) : ℚ := (a.1 : ℚ) - a.2

private def signedAdd (a b : Signed) : Signed := (a.1 + b.1, a.2 + b.2)
private def signedMul (a b : Signed) : Signed :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def signedNeg (a : Signed) : Signed := (a.2, a.1)
private def signedEq (a b : Signed) : Bool := a.1 + b.2 == b.1 + a.2

@[simp] private theorem signedValue_add (a b : Signed) :
    signedValue (signedAdd a b) = signedValue a + signedValue b := by
  simp only [signedValue, signedAdd, Nat.cast_add]
  ring

@[simp] private theorem signedValue_mul (a b : Signed) :
    signedValue (signedMul a b) = signedValue a * signedValue b := by
  simp only [signedValue, signedMul, Nat.cast_add, Nat.cast_mul]
  ring

@[simp] private theorem signedValue_neg (a : Signed) :
    signedValue (signedNeg a) = -signedValue a := by
  simp only [signedValue, signedNeg]
  ring

private theorem signedEq_correct (a b : Signed) :
    signedEq a b = true ↔ signedValue a = signedValue b := by
  rw [signedEq, beq_iff_eq, signedValue, signedValue, sub_eq_sub_iff_add_eq_add]
  exact_mod_cast Iff.rfl

private def signedAddProgram : Program (Function.uncurry signedAdd) :=
  (Program.natAdd.binary (Program.fst.comp .fst) (Program.fst.comp .snd)).pair
    (Program.natAdd.binary (Program.snd.comp .fst) (Program.snd.comp .snd))

private def signedMulProgram : Program (Function.uncurry signedMul) :=
  (Program.natAdd.binary
    (Program.natMul.binary (Program.fst.comp .fst) (Program.fst.comp .snd))
    (Program.natMul.binary (Program.snd.comp .fst) (Program.snd.comp .snd))).pair
  (Program.natAdd.binary
    (Program.natMul.binary (Program.fst.comp .fst) (Program.snd.comp .snd))
    (Program.natMul.binary (Program.snd.comp .fst) (Program.fst.comp .snd)))

private def signedEqProgram : Program (Function.uncurry signedEq) :=
  Program.natEq.binary
    (Program.natAdd.binary (Program.fst.comp .fst) (Program.snd.comp .snd))
    (Program.natAdd.binary (Program.fst.comp .snd) (Program.snd.comp .fst))

private def pack (r : Ratio) : ℕ := Nat.pair (Nat.pair r.1.1 r.1.2) (Nat.pair r.2.1 r.2.2)
private def unpack (n : ℕ) : Ratio := (n.unpair.1.unpair, n.unpair.2.unpair)

@[simp] private theorem unpack_pack (r : Ratio) : unpack (pack r) = r := by
  simp [pack, unpack]

private def packProgram : Program pack :=
  ⟨Code.id, fun r => by rw [Code.eval_id]; rfl⟩

private def unpackProgram : Program unpack :=
  ⟨Code.id, fun n => by
    rw [Code.eval_id]
    change Part.some n = Part.some (pack (unpack n))
    rw [show pack (unpack n) = n by simp [pack, unpack]]⟩

private def decode (n : ℕ) : Option ℚ :=
  let r := unpack n
  if signedValue r.2 = 0 then none else some (signedValue r.1 / signedValue r.2)

private theorem decode_pack (r : Ratio) (h : signedValue r.2 ≠ 0) :
    decode (pack r) = some (signedValue r.1 / signedValue r.2) := by
  simp [decode, h]

private def coding : ScalarCoding ℚ where
  decode := decode
  covers q := by
    let z : Signed := (q.num.toNat, (-q.num).toNat)
    have hz : signedValue z = (q.num : ℚ) := by
      unfold z signedValue
      have h : ((q.num.toNat : ℕ) : ℤ) - (((-q.num).toNat : ℕ) : ℤ) = q.num := by omega
      exact_mod_cast h
    refine ⟨pack (z, (q.den, 0)), ?_⟩
    rw [decode_pack _ (by simp [signedValue])]
    rw [hz]
    exact congrArg some (by simpa [signedValue] using Rat.num_div_den q)

private theorem valid (n : ℕ) (h : coding.Valid n) : signedValue (unpack n).2 ≠ 0 := by
  obtain ⟨q, hq⟩ := h
  intro hz
  change decode n = some q at hq
  simp [decode, hz] at hq

private theorem value (n : ℕ) (h : coding.Valid n) :
    coding.value n = signedValue (unpack n).1 / signedValue (unpack n).2 := by
  simp [ScalarCoding.value, coding, decode, valid n h]

private def addRatio (a b : Ratio) : Ratio :=
  (signedAdd (signedMul a.1 b.2) (signedMul b.1 a.2), signedMul a.2 b.2)
private def mulRatio (a b : Ratio) : Ratio := (signedMul a.1 b.1, signedMul a.2 b.2)
private def negRatio (a : Ratio) : Ratio := (signedNeg a.1, a.2)
private def invRatio (a : Ratio) : Ratio := (a.2, a.1)
private def equalRatio (a b : Ratio) : Bool := signedEq (signedMul a.1 b.2) (signedMul b.1 a.2)

private def equalRatioProgram : Program (Function.uncurry equalRatio) :=
  signedEqProgram.binary
    (signedMulProgram.binary (Program.fst.comp .fst) (Program.snd.comp .snd))
    (signedMulProgram.binary (Program.fst.comp .snd) (Program.snd.comp .fst))

private def addRatioProgram : Program (Function.uncurry addRatio) :=
  (signedAddProgram.binary
    (signedMulProgram.binary (Program.fst.comp .fst) (Program.snd.comp .snd))
    (signedMulProgram.binary (Program.fst.comp .snd) (Program.snd.comp .fst))).pair
  (signedMulProgram.binary (Program.snd.comp .fst) (Program.snd.comp .snd))

private def mulRatioProgram : Program (Function.uncurry mulRatio) :=
  (signedMulProgram.binary (Program.fst.comp .fst) (Program.fst.comp .snd)).pair
  (signedMulProgram.binary (Program.snd.comp .fst) (Program.snd.comp .snd))

/-- Exact rational arithmetic implemented by finite programs on ratios of signed
integers. A signed integer is stored as a difference of two naturals. -/
private def effectiveRationals : EffectiveField ℚ := by
  let equal := Program.realizer (pre := fun p : ℕ × ℕ => coding.Valid p.1 ∧ coding.Valid p.2)
    (post := fun p b => b = true ↔ coding.value p.1 = coding.value p.2)
    (equalRatioProgram.binary (unpackProgram.comp .fst) (unpackProgram.comp .snd)) (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      simp only [equalRatio, signedEq_correct, signedValue_mul, value a ha, value b hb]
      exact (div_eq_div_iff (valid a ha) (valid b hb)).symm)
  let add := Program.realizer (pre := fun p : ℕ × ℕ => coding.Valid p.1 ∧ coding.Valid p.2)
    (post := fun p c => coding.decode c = some (coding.value p.1 + coding.value p.2))
    (packProgram.comp (addRatioProgram.binary (unpackProgram.comp .fst) (unpackProgram.comp .snd))) (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change decode (pack (addRatio (unpack a) (unpack b))) = _
      rw [decode_pack _ (by simp [addRatio, valid a ha, valid b hb])]
      simp only [addRatio, signedValue_add, signedValue_mul, value a ha, value b hb]
      congr 1
      field_simp [valid a ha, valid b hb])
  let mul := Program.realizer (pre := fun p : ℕ × ℕ => coding.Valid p.1 ∧ coding.Valid p.2)
    (post := fun p c => coding.decode c = some (coding.value p.1 * coding.value p.2))
    (packProgram.comp (mulRatioProgram.binary (unpackProgram.comp .fst) (unpackProgram.comp .snd))) (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change decode (pack (mulRatio (unpack a) (unpack b))) = _
      rw [decode_pack _ (by simp [mulRatio, valid a ha, valid b hb])]
      simp only [mulRatio, signedValue_mul, value a ha, value b hb, div_mul_div_comm])
  let negRatioProgram : Program negRatio :=
    ((Program.snd.comp Program.fst).pair (Program.fst.comp Program.fst)).pair Program.snd
  let neg := Program.realizer (pre := coding.Valid)
    (post := fun a c => coding.decode c = some (-coding.value a))
    (packProgram.comp (negRatioProgram.comp unpackProgram)) (by
      intro a ha
      change decode (pack (negRatio (unpack a))) = _
      rw [decode_pack (negRatio (unpack a)) (valid a ha)]
      simp [negRatio, value a ha, neg_div])
  let invRatioProgram : Program invRatio := Program.snd.pair Program.fst
  let inv := Program.realizer (pre := fun a => coding.Valid a ∧ coding.value a ≠ 0)
    (post := fun a c => coding.decode c = some (coding.value a)⁻¹)
    (packProgram.comp (invRatioProgram.comp unpackProgram)) (by
      rintro a ⟨ha, hn⟩
      have hz : signedValue (unpack a).1 ≠ 0 := fun hz => hn (by simp [value a ha, hz])
      change decode (pack (invRatio (unpack a))) = _
      rw [decode_pack (invRatio (unpack a)) hz]
      simp [invRatio, value a ha, inv_div])
  refine { coding with
    zeroCode := pack ((0, 0), (1, 0))
    oneCode := pack ((1, 0), (1, 0))
    zero_correct := ?_
    one_correct := ?_
    equal := equal
    add := add
    neg := neg
    mul := mul
    inv := inv }
  · exact (decode_pack _ (by norm_num [signedValue])).trans (by norm_num [signedValue])
  · exact (decode_pack _ (by norm_num [signedValue])).trans (by norm_num [signedValue])

end RationalArithmetic

/-- Plane normalization with fixed finite programs for rational arithmetic. -/
noncomputable def normalizeRationalPlane : rationalPlaneNormalizationType := by
  intro F d f hM hI hd hdF hf
  let E := RationalArithmetic.effectiveRationals
  let result := normalizePlane E F d f hM hI hd hdF hf
  exact ⟨result.val, E, result.property⟩

end JointGeometry.Normalization
