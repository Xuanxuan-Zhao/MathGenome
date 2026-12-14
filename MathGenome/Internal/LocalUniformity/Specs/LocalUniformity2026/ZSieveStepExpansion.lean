import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveKernel

namespace LocalUniformity.Eisenstein.SieveStepExpansionSpec

noncomputable section
open scoped BigOperators
open Classical SieveKernelSpec SieveNormSpec

set_option linter.unusedVariables false


/-- Enumerate a finite set in the canonical classical finset representation. -/
def finiteSet (s : Set NonzeroIdeal) : Finset NonzeroIdeal :=
  if h : s.Finite then h.toFinset else ∅

def retainedRows (M N : ℝ) : Finset NonzeroIdeal :=
  (finiteSet {m | q m.val ≤ 3 * M}).filter
    (fun m => squarefreeCutoff M N < q (idealSquarefreePart m))

def idealDivisors (b : NonzeroIdeal) : Finset NonzeroIdeal :=
  finiteSet {r | b.val ≤ r.val}

abbrev SquarefreeIdeal := {a : NonzeroIdeal // IsSquarefree a}

def smallSquarefree (K : ℝ) : Finset SquarefreeIdeal :=
  if h : {a : SquarefreeIdeal | q a.val.val ≤ K}.Finite then h.toFinset else ∅

def squarefreeTwist (e : NonzeroIdeal) (a : SquarefreeIdeal) : SquarefreeIdeal :=
  if h : ∃ b : SquarefreeIdeal, ∀ P, idealValuation P b.val =
      (idealValuation P a.val + idealValuation P e) % 2
  then h.choose else a

def unitIdeal : NonzeroIdeal := ⟨1, one_ne_zero⟩

def residual (d I : NonzeroIdeal) : NonzeroIdeal :=
  if h : ∃ b : NonzeroIdeal, d.val * b.val = I.val then h.choose else unitIdeal
/-- The weighted Gram coefficient on the retained rows. -/
def retainedPairKernel {S : Set (Ideal Integer)} (W : ℝ → ℝ) (M N : ℝ)
    (n₁ n₂ : Band S N) : ℂ :=
  ∑ m ∈ retainedRows M N, (W (q m.val / M) : ℂ) *
    (quadraticSymbol n₁.val (normalizedGenerator m) *
      star (quadraticSymbol n₂.val (normalizedGenerator m)))


/-- The expression to estimate after removing the diagonal. The norm of
this single sum can be bounded after separating the divisor variables. -/
def offDiagonal {S : Set (Ideal Integer)} (W : ℝ → ℝ) (M N : ℝ)
    (cols : Finset (Band S N)) (z : Band S N → ℂ) : ℂ :=
  ∑ i ∈ cols, ∑ j ∈ cols.erase i, z i * star (z j) * retainedPairKernel W M N i j


def radialRemainder (U : ℝ → ℂ) (Z : ℝ) : ℂ :=
  radialSum U Z - radialMain U Z


def dualScale (M : ℝ) (b c e : NonzeroIdeal) : ℝ :=
  q b.val * q c.val * q e.val / M

def dualWeightFactor (M : ℝ) (b c e : NonzeroIdeal) : ℂ :=
  ((M / Real.sqrt (q b.val * q c.val) : ℝ) : ℂ) *
    ((idealMobius e : ℂ) * pairCharacter b c e / (q e.val : ℂ))


def gcdIdeal (I J : NonzeroIdeal) : NonzeroIdeal :=
  ⟨I.val ⊔ J.val, fun h => I.property (le_bot_iff.mp (le_sup_left.trans_eq h))⟩


def columnGcdDivisors {S : Set (Ideal Integer)} {N : ℝ}
    (cols : Finset (Band S N)) : Finset NonzeroIdeal :=
  cols.biUnion (fun i => idealDivisors i.val)

def columnsWithResidual {S : Set (Ideal Integer)} {N : ℝ}
    (cols : Finset (Band S N)) (d : NonzeroIdeal) : Finset (Band S N) :=
  cols.filter (fun i => i.val.val ≤ d.val ∧ (residual d i.val).val ≠ ⊤)


def independentDivisors (b c : NonzeroIdeal) (F : ℝ → ℂ) : ℂ :=
  ∑ r ∈ idealDivisors b, ∑ s ∈ idealDivisors c,
    (idealMobius r : ℂ) * (idealMobius s : ℂ) * F (q r.val * q s.val)

def factoredDirect (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ a ∈ smallSquarefree K, if SieveKernelSpec.Coprime a.val.val d.val then
    pairCharacter b c a.val *
      ∑ v ∈ idealDivisors d, (idealMobius v : ℂ) *
        independentDivisors b c (fun R =>
          radialRemainder (fun x => (W x : ℂ)) (Real.sqrt (M / q a.val.val) / (R * q v.val)))
    else 0

def factoredDualRow (W : ℝ → ℝ) (M : ℝ) (b c e : NonzeroIdeal)
    (a : {a : NonzeroIdeal // IsSquarefree a}) (profile : (ℝ → ℂ) → ℝ → ℂ) : ℂ :=
  pairCharacter b c a.val *
    independentDivisors b c (fun R =>
      profile (dualWeight W) (Real.sqrt (dualScale M b c e / q a.val.val) / R))

def factoredRetained (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ e ∈ idealDivisors d, dualWeightFactor M b c e *
    ∑ a' ∈ smallSquarefree K, factoredDualRow W M b c e (squarefreeTwist e a') radialRemainder

def factoredTail (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ e ∈ idealDivisors d, dualWeightFactor M b c e *
    ∑' a' : {a : {a : NonzeroIdeal // IsSquarefree a} // a ∉ smallSquarefree K},
      factoredDualRow W M b c e (squarefreeTwist e a'.val) radialSum


def errorPairWeight {S : Set (Ideal Integer)} {N : ℝ} (W : ℝ → ℝ)
    (M : ℝ) (z : Band S N → ℂ) (d : NonzeroIdeal) (i j : Band S N) : ℂ :=
  let b := residual d i.val
  let c := residual d j.val
  let K := squarefreeCutoff M N
  z i * star (z j) *
    (factoredRetained W M K d b c - factoredDirect W M K d b c + factoredTail W M K d b c)


def excludedProducts {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hs : ValidExclusions moduli S) : Finset (Ideal Integer) :=
  hs.2.1.toFinset.powerset.image (fun t => ∏ P ∈ t, P)


def retained_kernel_formulaStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) {W : ℝ → ℝ} (hW : IsWeight W)
    {n₁ n₂ : Band S N} {d b c : NonzeroIdeal} (hp : ColumnPair n₁ n₂ d b c),
    retainedPairKernel W M N n₁ n₂ =
      dualKernel W M d b c - removedKernel W M (squarefreeCutoff M N) d b c

def offDiagonal_common_divisorsStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M) {W : ℝ → ℝ} (hW : IsWeight W)
    (cols : Finset (Band S N)) (z : Band S N → ℂ)
    (hclass : ∀ i ∈ cols, ∀ j ∈ cols,
      QuadraticSpec.residue 4 (normalizedGenerator i.val) =
      QuadraticSpec.residue 4 (normalizedGenerator j.val)),
    offDiagonal W M N cols z =
      ∑ d ∈ columnGcdDivisors cols,
        let cs := columnsWithResidual cols d
        let b := fun i : Band S N => residual d i.val
        ∑ u ∈ cs.biUnion (fun i => idealDivisors (b i)), (idealMobius u : ℂ) *
          ∑ i ∈ cs.filter (fun i => (b i).val ≤ u.val),
            ∑ j ∈ cs.filter (fun j => (b j).val ≤ u.val), errorPairWeight W M z d i j

def residual_length_of_memStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {N : ℝ}
    {cols : Finset (Band S N)} {d : NonzeroIdeal} {i : Band S N}
    (hi : i ∈ columnsWithResidual cols d),
    1 ≤ N / q d.val

def idealDivisors_cardStatement : Prop :=
  ∀ (b : NonzeroIdeal),
    (idealDivisors b).card = idealDivisorCount b

def mem_idealDivisorsStatement : Prop :=
  ∀ (b r : NonzeroIdeal),
    r ∈ idealDivisors b ↔ b.val ≤ r.val

def squarefreeTwist_valStatement : Prop :=
  ∀ (e : NonzeroIdeal) (a : {a : NonzeroIdeal // IsSquarefree a}),
    (squarefreeTwist e a).val.val = squarefreeProduct a.val e

def squarefree_good_partStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hs : ValidExclusions moduli S) (a : NonzeroIdeal) (ha : IsSquarefree a),
    ∃ f h : NonzeroIdeal, f.val * h.val = a.val ∧ f.val ∈ excludedProducts hs ∧
      (∀ P, 0 < idealValuation P f → P ∈ S) ∧ IsSquarefree f ∧
      IsGood S h.val ∧ IsSquarefree h

def squarefreeTwist_norm_quotientStatement : Prop :=
  ∀ (a : {a : NonzeroIdeal // IsSquarefree a})
    (e : NonzeroIdeal) (he : IsSquarefree e),
    let t := gcdIdeal a.val e
    q (squarefreeTwist e a).val.val = q (residual t a.val).val * q e.val / q t.val

def mem_retainedRowsStatement : Prop :=
  ∀ (M N : ℝ) (m : NonzeroIdeal), m ∈ retainedRows M N ↔
    q m.val ≤ 3 * M ∧ squarefreeCutoff M N < q (idealSquarefreePart m)

def mem_columnsWithResidualStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {N : ℝ} (cols : Finset (Band S N))
    (d : NonzeroIdeal) (i : Band S N), i ∈ columnsWithResidual cols d ↔
    i ∈ cols ∧ i.val.val ≤ d.val ∧ (residual d i.val).val ≠ ⊤

def factoredTail_summableStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}, ValidExclusions moduli S →
    ∀ (W : ℝ → ℝ), IsWeight W → ∀ (M : ℝ), 0 < M →
    ∀ (K : ℝ) (b c e : NonzeroIdeal), IsGood S b.val → IsGood S c.val →
      Summable fun a' : {a : SquarefreeIdeal // a ∉ smallSquarefree K} =>
        ‖factoredDualRow W M b c e (squarefreeTwist e a'.val) radialSum‖

def rows_split_dualStatement : Prop :=
  ∀ (e : NonzeroIdeal) (he : IsSquarefree e)
    (a : SquarefreeIdeal),
      let t := gcdIdeal a.val e
      let a₀ := residual t a.val
      t.val * a₀.val = a.val.val ∧ t.val ∣ e.val ∧ IsSquarefree a₀ ∧ Coprime a₀.val e.val ∧
      q a.val.val = q t.val * q a₀.val ∧
      q (squarefreeProduct a.val e) = q a₀.val * q e.val / q t.val

def pairCharacter_mulStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {moduli : Finset (Ideal Integer)},
    ValidExclusions moduli S → ∀ {b c : NonzeroIdeal}, IsGood S b.val → IsGood S c.val →
    ∀ (x y j : NonzeroIdeal), j.val = x.val * y.val → pairCharacter b c j =
      pairCharacter b c x * pairCharacter b c y

def mem_smallSquarefreeStatement : Prop :=
  ∀ (K : ℝ) (a : SquarefreeIdeal), a ∈ smallSquarefree K ↔ q a.val.val ≤ K

def row_good_reindexStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hs : ValidExclusions moduli S) (f : NonzeroIdeal), IsSquarefree f →
    (∀ P, 0 < idealValuation P f → P ∈ S) →
    (∀ h a : NonzeroIdeal, IsGood S h.val → IsSquarefree h → a.val = f.val * h.val →
      IsSquarefree a ∧ residual f a = h ∧ q a.val = q f.val * q h.val)

def row_dual_reindexStatement : Prop :=
  ∀ (e t h a : NonzeroIdeal), IsSquarefree e → IsSquarefree h → Coprime h.val e.val →
    t.val ∣ e.val → a.val = t.val * h.val →
    IsSquarefree a ∧ gcdIdeal a e = t ∧ residual t a = h

def columnsResidualEmbedding_valStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {N : ℝ} (cols : Finset (Band S N)) (d : NonzeroIdeal),
    ∃ e : ↥(columnsWithResidual cols d) ↪ Band S (N / q d.val),
      ∀ i, (e i).val = residual d i.val.val

def retainedRowsType := ℝ → ℝ → Finset NonzeroIdeal
def retainedPairKernelType := ∀ {S : Set (Ideal Integer)} (W : ℝ → ℝ) (M N : ℝ), Band S N → Band S N → ℂ
def offDiagonalType := ∀ {S : Set (Ideal Integer)} (W : ℝ → ℝ) (M N : ℝ), Finset (Band S N) → (Band S N → ℂ) → ℂ
def idealDivisorsType := NonzeroIdeal → Finset NonzeroIdeal
def factoredDirectType := (ℝ → ℝ) → ℝ → ℝ → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ
def factoredRetainedType := (ℝ → ℝ) → ℝ → ℝ → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ
def factoredTailType := (ℝ → ℝ) → ℝ → ℝ → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ
def columnsWithResidualType := ∀ {S : Set (Ideal Integer)} {N : ℝ}, Finset (Band S N) → NonzeroIdeal → Finset (Band S N)

end

end LocalUniformity.Eisenstein.SieveStepExpansionSpec
