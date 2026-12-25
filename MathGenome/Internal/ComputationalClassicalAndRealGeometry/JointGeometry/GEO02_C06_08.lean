import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Lift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_04
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Hom.Set

namespace JointGeometry.CAD.Algorithm

open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CADAlgorithm
open JointGeometry.Specs.CADProjection (Code)
open JointGeometry.Specs.CADLift (activeMembers)
open JointGeometry.Specs.VariableBlocks
open _root_.Specs.JointGeometry.GEO13_Cylinders
  (pointCell liftCells stackCell sectionCell bandCell)
open _root_.Specs.JointGeometry.GEO02_C05_06 (Algorithms)
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
open _root_.Specs.JointGeometry.GEO02_C06_04
open Polynomial
open scoped BigOperators

open private value value_spec value_unique rat value_rat add mul value_add value_mul
  equal equal_iff poly coeff_fromCoefficients represents_poly represented_eq procedure
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_04
open private denote_cons denote_lastCoeff lastDegree_eq denote_product denote_injOn
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Projection
open private mem_activeMembers activeMember_ne_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_08_Lift

variable {ctx : RationalContext rationalSubfield}

private def powCode (rational : ℚ → ExactCode ctx) (A : Algorithms ctx) (a : ExactCode ctx) :
    ℕ → ExactCode ctx
  | 0 => rational 1
  | e + 1 => mul A (powCode rational A a e) a

private theorem value_powCode (A : Algorithms ctx) (a : ExactCode ctx) (e : ℕ) :
    value (powCode rat A a e) = value a ^ e := by
  induction e with
  | zero => simp [powCode, value_rat]
  | succ e ih => simp [powCode, value_mul, ih, pow_succ]

private def evalRationalCode (rational : ℚ → ExactCode ctx) (A : Algorithms ctx)
    {n : ℕ} (x : Fin n → ExactCode ctx) : Code n → ExactCode ctx
  | [] => rational 0
  | (a, q) :: rest =>
      let m := (List.ofFn fun i => powCode rational A (x i) (a i)).foldr (mul A) (rational 1)
      add A (mul A (rational q) m) (evalRationalCode rational A x rest)

private theorem evalRationalCode_exact (A : Algorithms ctx) {n : ℕ}
    (x : Fin n → ExactCode ctx) (p : Code n) :
    value (evalRationalCode rat A x p) = MvPolynomial.aeval (value ∘ x) p.denote := by
  have hfold (l : List (ExactCode ctx)) :
      value (l.foldr (mul A) (rat 1)) = (l.map value).prod := by
    induction l with
    | nil => simp [value_rat]
    | cons c rest ih => simp [value_mul, ih]
  induction p with
  | nil => simp [evalRationalCode, value_rat, Code.denote]
  | cons aq rest ih =>
    rcases aq with ⟨a, q⟩
    rw [evalRationalCode, value_add, value_mul, value_rat, hfold, List.map_ofFn,
      List.prod_ofFn, ih, denote_cons, map_add, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    congr 2
    exact Finset.prod_congr rfl fun i _ => value_powCode A (x i) (a i)

private def specialized (rational : ℚ → ExactCode ctx) (A : Algorithms ctx) {n : ℕ}
    (x : Fin n → ExactCode ctx) (p : Code (n + 1)) : List (ExactCode ctx) :=
  List.ofFn fun i : Fin (p.lastDegree + 1) => evalRationalCode rational A x (p.lastCoeff i)

private theorem specialized_exact (A : Algorithms ctx) {n : ℕ}
    (x : Fin n → ExactCode ctx) (p : Code (n + 1)) :
    poly (specialized rat A x p) = specializeLastValue (value ∘ x) p.denote := by
  ext j
  rw [show poly (specialized rat A x p) = fromCoefficients ((specialized rat A x p).map value) from rfl,
    coeff_fromCoefficients, Projection.specialize_coeff]
  simp only [specialized, List.map_ofFn, List.getElem?_ofFn]
  by_cases hj : j < p.lastDegree + 1
  · simp [hj, evalRationalCode_exact, denote_lastCoeff]
  · have hz : lastCoefficientValue p.denote j = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [← lastDegree_eq]
      omega
    simp [hj, hz]

private def isZeroCode (rational : ℚ → ExactCode ctx) (A : Algorithms ctx) (cs : List (ExactCode ctx)) : Bool :=
  cs.all fun c => equal A c (rational 0)

private theorem isZeroCode_iff (rational : ℚ → ExactCode ctx)
    (h0 : value (rational 0) = 0) (A : Algorithms ctx) (cs : List (ExactCode ctx)) :
    isZeroCode rational A cs = true ↔ poly cs = 0 := by
  rw [isZeroCode, List.all_eq_true]
  simp only [equal_iff, h0]
  constructor
  · intro hz
    ext j
    rw [show poly cs = fromCoefficients (cs.map value) from rfl, coeff_fromCoefficients]
    simp only [List.getElem?_map, Polynomial.coeff_zero]
    cases he : cs[j]? with
    | none => rfl
    | some c => simpa [he] using hz c (List.mem_of_getElem? he)
  · intro hp c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have h := congrArg (fun p : RealAlgebraic[X] => p.coeff j) hp
    simpa [poly, coeff_fromCoefficients, List.getElem?_eq_getElem hj] using h

private def activeCodes (rational : ℚ → ExactCode ctx) (A : Algorithms ctx) {n : ℕ}
    (x : Fin n → ExactCode ctx) (hs : Finset (Code (n + 1))) :=
  hs.filter fun p => !(isZeroCode rational A (specialized rational A x p))

private noncomputable abbrev realPoint {n : ℕ} (x : Fin n → ExactCode ctx) : Fin n → ℝ :=
  fun i => (value (x i) : ℝ)

private theorem specialize_toReal {n : ℕ} (x : Fin n → ExactCode ctx)
    (p : RationalPolynomial (n + 1)) :
    realPolynomial (specializeLastValue (value ∘ x) p) = specializeLastValue (realPoint x) p := by
  ext j
  rw [realPolynomial, Polynomial.coeff_map]
  change (IsScalarTower.toAlgHom ℚ RealAlgebraic ℝ)
    ((specializeLastValue (value ∘ x) p).coeff j) = _
  rw [Projection.specialize_coeff, Projection.specialize_coeff]
  exact MvPolynomial.comp_aeval_apply (value ∘ x)
    (algebraicClosure ℚ ℝ).val (lastCoefficientValue p j)

private theorem activeCodes_exact (A : Algorithms ctx) {n : ℕ}
    (x : Fin n → ExactCode ctx) (fs : Finset (Code (n + 1))) (base : Cell n)
    (hx : realPoint x ∈ base.carrier) (hs : SignInvariantOn (project (Code.family fs)) base.carrier) :
    Code.family (activeCodes rat A x (Code.derivativeFamily fs)) = activeMembers (Code.family fs) base := by
  classical
  have he := (Projection.compute_exact fs).1
  change Code.family (Code.derivativeFamily fs) = derivativeClosure (Code.family fs) at he
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hm := Finset.mem_filter.mp hq
    have hz : specializeLastValue (value ∘ x) q.denote ≠ 0 := by
      intro heq
      have hh := (isZeroCode_iff rat (by simp [value_rat]) A _).mpr ((specialized_exact A x q).trans heq)
      simpa [hh] using hm.2
    apply mem_activeMembers.mpr
    refine ⟨he ▸ Finset.mem_image.mpr ⟨q, hm.1, rfl⟩, ⟨⟨realPoint x, hx⟩, ?_⟩⟩
    rw [← specialize_toReal]
    exact Polynomial.map_ne_zero hz
  · intro hp
    have hp' := (mem_activeMembers.mp hp).1
    rw [← he] at hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, rfl⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hzero
    have hz := (specialized_exact A x q).symm.trans ((isZeroCode_iff rat (by simp [value_rat]) A _).mp hzero)
    exact activeMember_ne_zero hs hp ⟨realPoint x, hx⟩ (by rw [← specialize_toReal, hz]; simp [realPolynomial])

private def productCoefficients (rational : ℚ → ExactCode ctx) (A : Algorithms ctx) {n : ℕ}
    (x : Fin n → ExactCode ctx) (hs : Finset (Code (n + 1))) :=
  specialized rational A x (Code.product (activeCodes rational A x hs))

private theorem productCoefficients_exact (A : Algorithms ctx) {n : ℕ}
    (x : Fin n → ExactCode ctx) (fs : Finset (Code (n + 1))) (base : Cell n)
    (hx : realPoint x ∈ base.carrier) (hs : SignInvariantOn (project (Code.family fs)) base.carrier) :
    realPolynomial (poly (productCoefficients rat A x (Code.derivativeFamily fs))) =
      specializeLastValue (realPoint x) (∏ p ∈ activeMembers (Code.family fs) base, p) := by
  rw [productCoefficients, specialized_exact, specialize_toReal, denote_product,
    activeCodes_exact A x fs base hx hs]
  exact (denote_injOn fs).mono fun _ h => (Finset.mem_filter.mp h).1

private def fiberOfRoots (rational : ℚ → ExactCode ctx)
    (L : List (RawCode ctx)) (hv : ∀ c ∈ L, CodeValid ctx c) : FiberSamples ctx where
  count := L.length
  height
    | .inl i => ⟨L[i.val], hv _ (List.getElem_mem _)⟩
    | .inr j => rational ((samples L)[j.val]!)

private def fiberOfCoefficients (rational : ℚ → ExactCode ctx)
    (h0 : value (rational 0) = 0) (A : Algorithms ctx) (I : RootProcedure ctx)
    (cs : List (ExactCode ctx)) : FiberSamples ctx :=
  if h : isZeroCode rational A cs = true then fiberOfRoots rational [] (by simp)
  else
    let L := I.run (cs.map Subtype.val)
      (by simp only [List.mem_map]; rintro _ ⟨c, _, rfl⟩; exact c.property)
      (fun p hp hz => h ((isZeroCode_iff rational h0 A cs).mpr ((represented_eq cs hp).trans hz)))
    fiberOfRoots rational L.val L.property.1

private noncomputable def heightValue (f : FiberSamples ctx) (i : f.Index) : ℝ :=
  value (f.height i)

private theorem fiberOfRoots_exact (L : List (RawCode ctx)) (hv : ∀ c ∈ L, CodeValid ctx c)
    (p : ℝ[X]) (hp : p ≠ 0) (rs : List RealAlgebraic)
    (hr : List.Forall₂ (Represents ctx) L rs)
    (hs : (rs.map (fun x : RealAlgebraic => (x : ℝ))).Pairwise (· < ·))
    (hz : ∀ x : ℝ, p.eval x = 0 ↔ x ∈ rs.map (fun y : RealAlgebraic => (y : ℝ)))
    (hq : SamplesSectors (rs.map (fun x : RealAlgebraic => (x : ℝ))) (samples L)) :
    let f := fiberOfRoots rat L hv
    StrictMono (fun i => heightValue f (.inl i)) ∧
    Set.range (fun i => heightValue f (.inl i)) = p.rootSet ℝ ∧
    (∀ (i : Fin f.count) (j : Fin (f.count + 1)), i.val < j.val →
      heightValue f (.inl i) < heightValue f (.inr j)) ∧
    (∀ (i : Fin f.count) (j : Fin (f.count + 1)), j.val ≤ i.val →
      heightValue f (.inr j) < heightValue f (.inl i)) := by
  let f := fiberOfRoots rat L hv
  let R := rs.map (fun x : RealAlgebraic => (x : ℝ))
  have hl : f.count = R.length := by simpa [f, fiberOfRoots, R] using hr.length_eq
  have hroot (i : Fin f.count) : heightValue f (.inl i) = R[i.val]'(hl ▸ i.isLt) := by
    have hi : i.val < rs.length := by simpa [R] using (hl ▸ i.isLt : i.val < R.length)
    have hh := value_unique (f.height (.inl i)) (hr.get i.isLt hi)
    simpa [heightValue, R] using congrArg (fun x : RealAlgebraic => (x : ℝ)) hh
  have hsector (j : Fin (f.count + 1)) :
      heightValue f (.inr j) = ((samples L)[j.val]! : ℝ) := by
    simp [f, fiberOfRoots, heightValue, value_rat]
  have hmono : StrictMono (fun i => heightValue f (.inl i)) := by
    intro i j hij
    change heightValue f (.inl i) < heightValue f (.inl j)
    rw [hroot i, hroot j]
    exact List.pairwise_iff_getElem.mp hs _ _ _ _ hij
  refine ⟨hmono, ?_, ?_, ?_⟩
  · ext y
    rw [Polynomial.mem_rootSet_of_ne hp]
    change (∃ i, heightValue f (.inl i) = y) ↔ p.eval y = 0
    rw [hz, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, hl ▸ i.isLt, (hroot i).symm.trans hi⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hl.symm ▸ hj⟩, hroot _⟩
  · intro i j hij
    let k : Fin f.count := ⟨j.val - 1, (Nat.sub_lt (Nat.zero_lt_of_lt hij) (by decide : 0 < 1)).trans_le
      (Nat.le_of_lt_succ j.isLt)⟩
    have hk : i ≤ k := by change i.val ≤ j.val - 1; omega
    have hj : k.val + 1 = j.val := by dsimp [k]; omega
    refine (hmono.monotone hk).trans_lt ?_
    rw [hroot k, hsector, ← hj]
    exact (hq.2.2 _ (hl ▸ k.isLt)).2
  · intro i j hji
    let k : Fin f.count := ⟨j.val, lt_of_le_of_lt hji i.isLt⟩
    refine lt_of_lt_of_le ?_ (hmono.monotone (show k ≤ i from hji))
    rw [hroot k, hsector]
    exact (hq.2.2 _ (hl ▸ k.isLt)).1

private theorem fiberOfCoefficients_exact (A : Algorithms ctx) (I : RootProcedure ctx)
    (cs : List (ExactCode ctx)) (hp : realPolynomial (poly cs) ≠ 0) :
    let f := fiberOfCoefficients rat (by simp [value_rat]) A I cs
    StrictMono (fun i => heightValue f (.inl i)) ∧
    Set.range (fun i => heightValue f (.inl i)) = (realPolynomial (poly cs)).rootSet ℝ ∧
    (∀ (i : Fin f.count) (j : Fin (f.count + 1)), i.val < j.val →
      heightValue f (.inl i) < heightValue f (.inr j)) ∧
    (∀ (i : Fin f.count) (j : Fin (f.count + 1)), j.val ≤ i.val →
      heightValue f (.inr j) < heightValue f (.inl i)) := by
  have hn : isZeroCode rat A cs ≠ true := by
    intro h
    exact hp (by rw [(isZeroCode_iff rat (by simp [value_rat]) A cs).mp h]; simp [realPolynomial])
  unfold fiberOfCoefficients
  rw [dite_eq_right hn]
  dsimp only
  let L := I.run (cs.map Subtype.val)
    (by simp only [List.mem_map]; rintro _ ⟨c, _, rfl⟩; exact c.property)
    (fun p hp hz => hn ((isZeroCode_iff rat (by simp [value_rat]) A cs).mpr ((represented_eq cs hp).trans hz)))
  obtain ⟨rs, hr, hsort, hz, hsector⟩ := (L.property.2 _ (represents_poly cs)).2
  exact fiberOfRoots_exact L.val L.property.1 _ hp rs hr hsort hz hsector

/-- Build all sample levels from the already computed projection tower. The
input to each lift is just the list of polynomial codes and the sample of
its parent. -/
private def sampleAll (rational : ℚ → ExactCode ctx) (h0 : value (rational 0) = 0)
    (A : Algorithms ctx) (I : RootProcedure ctx) :
    {n : ℕ} → ProjectionFamilies n → Σ α : Type, SampleLevels ctx n α
  | 0, .zero _ => ⟨Unit, .zero⟩
  | _ + 1, .succ _ hs prev =>
    let ⟨_, t⟩ := sampleAll rational h0 A I prev
    let fiber := fun a => fiberOfCoefficients rational h0 A I (productCoefficients rational A (t.coordinates a) hs)
    ⟨_, .succ t fiber⟩

/-- Compute the complete projection tower and lift its exact samples. -/
def computeWith (rational : ℚ → ExactCode ctx)
    (hr : ∀ q, Represents ctx (rational q).val (algebraMap ℚ RealAlgebraic q))
    (A : Algorithms ctx) (I : RootProcedure ctx)
    (n : ℕ) (fs : Finset (Code n)) : Output ctx n :=
  let tower := projectAll fs
  (tower, sampleAll rational (by simpa using value_unique (rational 0) (hr 0)) A I tower)

/-- Use the rational constants and the root procedure from the exact
real-algebraic arithmetic context. -/
noncomputable def compute (A : Algorithms ctx) (n : ℕ) (fs : Finset (Code n)) :
    Output ctx n :=
  computeWith rat (fun q => value_rat q ▸ value_spec (rat q)) A (procedure A) n fs

private theorem equal_ordered_enumerations {m k : ℕ} {u : Fin m → ℝ} {v : Fin k → ℝ}
    (hu : StrictMono u) (hv : StrictMono v) (hr : Set.range u = Set.range v) :
    ∃ e : m = k, ∀ i, u i = v (finCongr e i) := by
  classical
  let w := (Equiv.ofInjective u hu.injective).trans
    ((Set.equivOfEq hr).trans (Equiv.ofInjective v hv.injective).symm)
  have he : m = k := by simpa using Fintype.card_congr w
  subst k
  have h := hu.eq_of_range_eq hv hr
  exact ⟨rfl, fun i => congrFun h i⟩

private theorem sampleInStack {n : ℕ} {base : Cell n} (s : Stack base)
    (x : base.carrier) (f : FiberSamples ctx) (e : f.count = s.count)
    (hr : ∀ i, heightValue f (.inl i) = s.cut (finCongr e i) x)
    (hl : ∀ (i : Fin f.count) (j : Fin (f.count + 1)), i.val < j.val →
      heightValue f (.inl i) < heightValue f (.inr j))
    (hu : ∀ (i : Fin f.count) (j : Fin (f.count + 1)), j.val ≤ i.val →
      heightValue f (.inr j) < heightValue f (.inl i))
    (i : f.Index) :
    Fin.snoc x.val (heightValue f i) ∈ (stackCell s (reindex f e i)).carrier := by
  have hx : Fin.init (Fin.snoc (α := fun _ => ℝ) x.val (heightValue f i)) ∈ base.carrier := by
    simpa only [Fin.init_snoc] using x.property
  cases i with
  | inl i =>
    refine ⟨hx, ?_⟩
    simpa only [Fin.snoc_last, Fin.init_snoc] using hr i
  | inr j =>
    refine ⟨hx, ?_, ?_⟩
    · intro k hk
      let l := (finCongr e).symm k
      have hkl := hr l
      rw [Equiv.apply_symm_apply] at hkl
      simp only [Fin.snoc_last, Fin.init_snoc]
      rw [← hkl]
      exact hl l j hk
    · intro k hk
      let l := (finCongr e).symm k
      have hkl := hr l
      rw [Equiv.apply_symm_apply] at hkl
      simp only [Fin.snoc_last, Fin.init_snoc]
      rw [← hkl]
      exact hu l j hk

private theorem liftMap_bijective {n : ℕ} {α : Type}
    (d : CylindricalDecomposition n) (f : α → d.1) (hf : Function.Bijective f)
    (s : ∀ c : d.1, Stack c.val) (hconn : ∀ c : d.1, IsConnected c.val.carrier)
    (fiber : α → FiberSamples ctx) (e : ∀ a, (fiber a).count = (s (f a)).count) :
    Function.Bijective (liftMap f s fiber e) := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ hab
    let ia := reindex (fiber a) (e a) i
    let jb := reindex (fiber b) (e b) j
    have hcell : stackCell (s (f a)) ia = stackCell (s (f b)) jb := congrArg Subtype.val hab
    have hc : (f a).val.carrier = (f b).val.carrier := by
      rw [← ((stackPartition (s (f a)) (hconn (f a))).2 ia).1, hcell,
        ((stackPartition (s (f b)) (hconn (f b))).2 jb).1]
    obtain ⟨x, hx⟩ := (hconn (f a)).nonempty
    obtain ⟨c, _, uniq⟩ := GEO13.decompositionPartition d x
    have hxb : x ∈ (f b).val.carrier := hc ▸ hx
    have hbase : a = b := hf.1 ((uniq (f a) hx).trans (uniq (f b) hxb).symm)
    subst b
    obtain ⟨z, hz⟩ := ((stackPartition (s (f a)) (hconn (f a))).2 ia).2.nonempty
    have hproj : Fin.init z ∈ (f a).val.carrier := by
      rw [← ((stackPartition (s (f a)) (hconn (f a))).2 ia).1]
      exact ⟨z, hz, rfl⟩
    obtain ⟨k, _, hk⟩ := ((stackPartition (s (f a)) (hconn (f a))).1 z).mp hproj
    have hjz : z ∈ (stackCell (s (f a)) jb).carrier := hcell ▸ hz
    have hidx : ia = reindex (fiber a) (e a) j := (hk _ hz).trans (hk _ hjz).symm
    exact congrArg (Sigma.mk a) ((reindex (fiber a) (e a)).injective hidx)
  · rintro ⟨c, b, j, rfl⟩
    obtain ⟨a, rfl⟩ := hf.2 b
    refine ⟨⟨a, (reindex (fiber a) (e a)).symm j⟩, Subtype.ext ?_⟩
    change stackCell (s (f a)) ((reindex (fiber a) (e a)) ((reindex (fiber a) (e a)).symm j)) = _
    rw [Equiv.apply_symm_apply]

private theorem records_projectAll (A : Algorithms ctx) (I : RootProcedure ctx)
    (n : ℕ) (fs : Finset (Code n)) :
    let t := sampleAll rat (by simp [value_rat]) A I (projectAll fs)
    ∃ (d : CylindricalDecomposition n) (f : t.1 → d.1),
      Records ctx (projectAll fs) t.2 d f ∧ Function.Bijective f ∧
      SignInvariant (Code.family fs) d ∧
      (∀ c : d.1, IsConnected c.val.carrier) ∧
      ∀ a, realPoint (t.2.coordinates a) ∈ (f a).val.carrier := by
  classical
  induction n with
  | zero =>
    refine ⟨⟨_, .zero⟩, zeroCell, .zero fs, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b _
      change Unit at a b
      exact Subsingleton.elim a b
    · intro c
      exact ⟨(), Subtype.ext c.property.symm⟩
    · intro c hc p hp x hx y hy
      rw [Subsingleton.elim x y]
    · rintro ⟨c, hc⟩
      have he : c = pointCell ℝ := hc
      subst c
      exact isConnected_univ
    · intro a
      exact Set.mem_univ _
  | succ n ih =>
    let hcodes := Code.derivativeFamily fs
    let lower := (Code.project fs).2
    have hproj : Code.family lower = project (Code.family fs) :=
      (Projection.compute_exact fs).2
    have hclosure : Code.family hcodes = derivativeClosure (Code.family fs) :=
      (Projection.compute_exact fs).1
    obtain ⟨d, f, hrec, hbij, hsign, hconn, hpoint⟩ := ih lower
    let t := (sampleAll rat (by simp [value_rat]) A I (projectAll lower)).2
    let fiber := fun a => fiberOfCoefficients rat (by simp [value_rat]) A I (productCoefficients rat A (t.coordinates a) hcodes)
    have hbase (c : d.1) : SignInvariantOn (project (Code.family fs)) c.val.carrier :=
      hproj ▸ hsign c.val c.property
    have hstack (c : d.1) := Lift.liftStack (Code.family fs) c.val (hconn c) (hbase c)
    choose s hroots hinc hsigns using hstack
    have hmatch (a : (sampleAll rat (by simp [value_rat]) A I (projectAll lower)).1) :
        ∃ e : (fiber a).count = (s (f a)).count,
        ∀ i : (fiber a).Index,
          Fin.snoc (realPoint (t.coordinates a)) (heightValue (fiber a) i) ∈
            (stackCell (s (f a)) (reindex (fiber a) e i)).carrier := by
      let x : (f a).val.carrier := ⟨realPoint (t.coordinates a), hpoint a⟩
      let p := ∏ q ∈ activeMembers (Code.family fs) (f a).val, q
      have he := productCoefficients_exact A (t.coordinates a) fs (f a).val x.property (hbase (f a))
      obtain ⟨_, _, hp⟩ := Lift.activeProduct (Code.family fs) (f a).val (hbase (f a))
      have hne : realPolynomial (poly (productCoefficients rat A (t.coordinates a) hcodes)) ≠ 0 :=
        he.symm ▸ (hp x).1
      obtain ⟨hmono, hr, hl, hu⟩ := fiberOfCoefficients_exact A I _ hne
      have hrange : Set.range (fun i => heightValue (fiber a) (.inl i)) =
          Set.range (fun i => (s (f a)).cut i x) := hr.trans (he.symm ▸ (hroots (f a) x).symm)
      obtain ⟨e, heq⟩ := equal_ordered_enumerations hmono ((s (f a)).strictMono_cut x) hrange
      exact ⟨e, sampleInStack (s (f a)) x (fiber a) e heq hl hu⟩
    choose e hmem using hmatch
    let lifted : CylindricalDecomposition (n + 1) := ⟨_, .succ d.2 s⟩
    let ff := liftMap f s fiber e
    have hb := liftMap_bijective d f hbij s hconn fiber e
    have hsign' : SignInvariant (Code.family hcodes) lifted := by
      rw [hclosure]
      rintro _ ⟨c, i, rfl⟩
      exact hsigns c i
    have hpt (i : (sampleAll rat (by simp [value_rat]) A I (projectAll fs)).1) :
        realPoint ((SampleLevels.succ t fiber).coordinates i) ∈ (ff i).val.carrier := by
      obtain ⟨a, i⟩ := i
      have hp := hmem a i
      change realPoint (Fin.snoc (t.coordinates a) ((fiber a).height i)) ∈ _
      rw [show realPoint (Fin.snoc (t.coordinates a) ((fiber a).height i)) =
        Fin.snoc (realPoint (t.coordinates a)) (heightValue (fiber a) i) from Fin.comp_snoc (fun c : ExactCode ctx => (value c : ℝ)) _ _]
      exact hp
    have hpoints (i : (sampleAll rat (by simp [value_rat]) A I (projectAll fs)).1) :
        ∃ x ∈ (ff i).val.carrier, (SampleLevels.succ t fiber).RepresentsPoint i x :=
      ⟨_, hpt i, fun j => ⟨_, value_spec _, rfl⟩⟩
    refine ⟨lifted, ff, .succ hrec fs hcodes s fiber e hroots hsign' hpoints hb, hb, ?_, ?_, hpt⟩
    · intro c hc p hp x hx y hy
      apply hsign' c hc p _ x hx y hy
      rw [hclosure]
      exact Finset.mem_union_left _ hp
    · rintro ⟨_, c, i, rfl⟩
      exact ((stackPartition (s c) (hconn c)).2 i).2

theorem compute_correct (A : Algorithms ctx) (n : ℕ) (fs : Finset (Code n)) :
    let out := compute A n fs
    out.1 = projectAll fs ∧
    ∃ (d : CylindricalDecomposition n) (f : out.2.1 → d.1),
      Records ctx out.1 out.2.2 d f ∧ Function.Bijective f ∧
      SignInvariant (Code.family fs) d ∧
      Set.Finite d.1 ∧ (∀ z, ∃! c : d.1, z ∈ c.val.carrier) := by
  obtain ⟨d, f, hr, hb, hs, _, _⟩ := records_projectAll A (procedure A) n fs
  exact ⟨rfl, d, f, hr, hb, hs, GEO13.decompositionFinite d, GEO13.decompositionPartition d⟩

theorem decompose : DecompositionStatement := by
  obtain ⟨ctx, ⟨A⟩, _⟩ := GEO02_C05_06.exactArithmetic
  exact ⟨ctx, compute A, Projection.family_codes_cover, compute_correct A⟩

/-- Enumerate the finite stack indices. Each kind is listed in increasing
order, including the single sector when there are no roots. -/
def stackIndices (m : ℕ) : List (Fin m ⊕ Fin (m + 1)) :=
  (List.ofFn Sum.inl) ++ (List.ofFn Sum.inr)

theorem mem_stackIndices (m : ℕ) (i : Fin m ⊕ Fin (m + 1)) :
    i ∈ stackIndices m := by
  cases i with
  | inl i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  | inr i => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Traverse the entire computed level. These are the paths used to access
all its samples, including the empty path at level zero. -/
def leafIndices : {n : ℕ} → {α : Type} → SampleLevels ctx n α → List α
  | 0, _, .zero => [()]
  | _ + 1, _, .succ t fiber =>
    (leafIndices t).flatMap fun a => ((stackIndices (fiber a).count).map (Sigma.mk a))

theorem mem_leafIndices {n : ℕ} {α : Type} (t : SampleLevels ctx n α) (a : α) :
    a ∈ leafIndices t := by
  induction t with
  | zero => cases a; simp [leafIndices]
  | succ t fiber ih =>
    rcases a with ⟨a, i⟩
    exact List.mem_flatMap.mpr ⟨a, ih a, List.mem_map.mpr ⟨i, mem_stackIndices _ _, rfl⟩⟩

private noncomputable def coordinateRecord (c : ExactCode ctx) : CoordinateCode :=
  ⟨rationalPolynomial ctx c.val.entries, c.val.interval.1, c.val.interval.2⟩

private theorem coordinateRecord_denotes (c : ExactCode ctx) :
    CoordinateCode.Denotes (coordinateRecord c) (value c) := by
  obtain ⟨a, hp, hi, ha⟩ := GEO02_C05_06_Compare.toAlgebraicCode ctx c.val c.property
  exact ⟨a, hp, congrArg Prod.fst hi, congrArg Prod.snd hi, (ha _).mpr (value_spec c)⟩

/-- View an indexed algebraic sample in the shared CAD sample format.
Sign and truth labels can be filled in when evaluating a formula. -/
noncomputable def sampleRecord {n : ℕ} {α : Type} (t : SampleLevels ctx n α) (a : α) :
    Sample n :=
  ⟨fun i => coordinateRecord (t.coordinates a i), [], none⟩

theorem sampleRecord_denotes {n : ℕ} {α : Type} (t : SampleLevels ctx n α) (a : α) :
    Sample.Denotes (sampleRecord t a) (value ∘ t.coordinates a) :=
  fun i => coordinateRecord_denotes (t.coordinates a i)

theorem sampleRecord_extends {n : ℕ} {α : Type} (t : SampleLevels ctx n α)
    (fiber : α → FiberSamples ctx) (a : α) (i : (fiber a).Index) :
    Sample.Extends (sampleRecord (.succ t fiber) ⟨a, i⟩) (sampleRecord t a) := by
  refine ⟨_, sampleRecord_denotes (.succ t fiber) ⟨a, i⟩, ?_⟩
  change Sample.Denotes (sampleRecord t a) (Fin.init (value ∘ Fin.snoc (t.coordinates a) ((fiber a).height i)))
  rw [Fin.comp_snoc, Fin.init_snoc]
  exact sampleRecord_denotes t a

private def unboundedIndex {m : ℕ} : Fin m ⊕ Fin (m + 1) → StackIndex :=
  Sum.map Fin.val Fin.val

private noncomputable def renderTree :
    {n : ℕ} → {α : Type} → SampleLevels ctx n α → (α → SampleTree n) → SampleTree 0
  | 0, _, .zero, atLeaf => atLeaf ()
  | _ + 1, _, .succ t fiber, atLeaf =>
    renderTree t fun a =>
      let f := fiber a
      let children := (stackIndices f.count).foldr
        (fun i rest => Specs.CAD.SampleChildren.cons (unboundedIndex i) (atLeaf ⟨a, i⟩) rest)
        Specs.CAD.SampleChildren.nil
      Specs.CAD.SampleTree.branch (sampleRecord t a) f.count children

/-- Materialize the indexed sample levels as the shared finite sample tree. -/
noncomputable def toSampleTree {n : ℕ} {α : Type} (t : SampleLevels ctx n α) : SampleTree 0 :=
  renderTree t fun a => Specs.CAD.SampleTree.leaf (sampleRecord t a)

end JointGeometry.CAD.Algorithm
