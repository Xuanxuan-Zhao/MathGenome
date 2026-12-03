import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.BruhatNormalForm
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.MonomialExtension

/-! The two actions on the monomial pullback in SE02. -/

noncomputable section

universe u

namespace Specs.KTheoryFoundations.Milnor.BruhatActions

open KTheoryFoundations.Specs.Bruhat
open Monomial (Model Stage)
open _root_.KTheoryFoundations.Milnor

variable {F : Type u} [Field F] {n k : ℕ}

abbrev SL (F : Type u) [Field F] (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) F

/-- The cell condition identifies the monomial with the unique pivot of (g). -/
def Pullback (M : Model F n) :=
  {x : SL F n × M.specialSubgroup //
    ∃ m : Monomial F n, M.matrixOf x.2.val = m.matrix ∧ Cell (x.1 : Mat F n) m}

abbrev PullbackType := ∀ {F : Type u} [Field F] {n : ℕ}, Model F n → Type u

theorem rootNe (α : SimpleRoot n) : α.row ≠ α.col := by
  intro h
  have e := congrArg Fin.val h
  have a := α.adjacent
  omega

/-- The two sets of generators have the same parameters. Their simple reflections
use opposite signs. -/
inductive Generator (M : Model F n)
  | upper (a : SL F n) (ha : Upper (a : Mat F n))
  | diagonal (d : M.specialSubgroup)
      (hd : ∃ w : Fin n → Fˣ, M.matrixOf d.val = (Monomial.diagonal w).matrix)
  | reflection (α : SimpleRoot n)
  | central (z : Diagonal.Center F)

def diagonalSL (M : Model F n) (d : M.specialSubgroup) : SL F n :=
  ⟨M.matrixOf d.val, congrArg Units.val (MonoidHom.mem_ker.mp d.prop)⟩

def generatorMatrix {M : Model F n}
    (signedSwap : SimpleRoot n → SL F n) : Generator M → SL F n
  | .upper a _ => a
  | .diagonal d _ => diagonalSL M d
  | .reflection α => signedSwap α
  | .central _ => 1

def leftFactor (M : Model F n) (α : SimpleRoot n) (m : Monomial F n) (u : F) : M.E := by
  classical
  exact if hu : u = 0 then M.W α.row α.col (rootNe α) 1
    else if LeftPositive α m then M.W α.row α.col (rootNe α) 1
    else (M.H α.row α.col (rootNe α) (Units.mk0 u hu))⁻¹

def rightFactor (M : Model F n) (β : SimpleRoot n) (m : Monomial F n) (v : F) : M.E := by
  classical
  exact if hv : v = 0 then M.W β.row β.col (rootNe β) (-1)
    else if RightPositive β m then M.W β.row β.col (rootNe β) (-1)
    else M.H β.row β.col (rootNe β) (Units.mk0 v hv)

structure Actions (M : Model F n) where
  left : Generator M → Equiv.Perm (Pullback M)
  right : Generator M → Equiv.Perm (Pullback M)
  leftSwap : SimpleRoot n → SL F n
  rightSwap : SimpleRoot n → SL F n
  leftSwap_matrix : ∀ α, (leftSwap α : Mat F n) = (α.w (1 : Fˣ)).matrix
  rightSwap_matrix : ∀ β, (rightSwap β : Mat F n) = (β.w (-1 : Fˣ)).matrix
  left_matrix : ∀ s x, (left s x).val.1 = generatorMatrix leftSwap s * x.val.1
  right_matrix : ∀ s x, (right s x).val.1 = x.val.1 * generatorMatrix rightSwap s
  left_upper : ∀ a ha x, (left (.upper a ha) x).val.2 = x.val.2
  right_upper : ∀ a ha x, (right (.upper a ha) x).val.2 = x.val.2
  left_diagonal : ∀ d hd x, (left (.diagonal d hd) x).val.2 = d * x.val.2
  right_diagonal : ∀ d hd x, (right (.diagonal d hd) x).val.2 = x.val.2 * d
  left_central : ∀ z x, (left (.central z) x).val.2.val = M.Z z * x.val.2.val
  right_central : ∀ z x, (right (.central z) x).val.2.val = x.val.2.val * M.Z z
  left_reflection : ∀ α x m u, M.matrixOf x.val.2.val = m.matrix →
    LeftCoordinate α (x.val.1 : Mat F n) m u →
    (left (.reflection α) x).val.2.val = leftFactor M α m u * x.val.2.val
  right_reflection : ∀ β x m v, M.matrixOf x.val.2.val = m.matrix →
    RightCoordinate β (x.val.1 : Mat F n) m v →
    (right (.reflection β) x).val.2.val = x.val.2.val * rightFactor M β m v
  commute : ∀ s t x, left s (right t x) = right t (left s x)

def padMatrix (A : Mat F n) (_h : n ≤ k) : Mat F k :=
  Matrix.of fun i j =>
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then A (i.castLT hi) (j.castLT hj) else 0
    else if (j : ℕ) < n then 0 else (1 : Mat F k) i j

def padRoot (h : n ≤ k) (α : SimpleRoot n) : SimpleRoot k :=
  ⟨α.row.castLE h, α.col.castLE h, α.adjacent⟩

inductive PaddedGenerator {M : Model F n} {N : Model F k}
    (h : n ≤ k) (b : M.E →* N.E) : Generator M → Generator N → Prop
  | upper {a : SL F n} {a' : SL F k} {ha ha'} (e : (a' : Mat F k) = padMatrix (a : Mat F n) h) :
      PaddedGenerator h b (.upper a ha) (.upper a' ha')
  | diagonal {d d' hd hd'} (e : d'.val = b d.val) :
      PaddedGenerator h b (.diagonal d hd) (.diagonal d' hd')
  | reflection (α) : PaddedGenerator h b (.reflection α) (.reflection (padRoot h α))
  | central (z) : PaddedGenerator h b (.central z) (.central z)

def BlockCompatible {M : Model F n} {N : Model F k} (A : Actions M) (B : Actions N)
    (h : n ≤ k) (b : M.E →* N.E) : Prop :=
  ∃ ι : Pullback M → Pullback N, Function.Injective ι ∧
    (∀ x, ((ι x).val.1 : Mat F k) = padMatrix (x.val.1 : Mat F n) h ∧
      (ι x).val.2.val = b x.val.2.val) ∧
    (∀ s, ∃ t, PaddedGenerator h b s t) ∧
    ∀ s t, PaddedGenerator h b s t → ∀ x,
      ι (A.left s x) = B.left t (ι x) ∧ ι (A.right s x) = B.right t (ι x)

def PullbackCriterion : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (M : Model F n) (g : SL F n)
    (d : M.specialSubgroup) (m : Monomial F n), Cell (g : Mat F n) m →
      ((g, d) ∈ {x : SL F n × M.specialSubgroup |
        ∃ p : Monomial F n, M.matrixOf x.2.val = p.matrix ∧ Cell (x.1 : Mat F n) p}
        ↔ M.matrixOf d.val = m.matrix)

def CompatibleActions : Prop :=
  ∀ {F : Type u} [Field F] (M : ∀ n : Stage, Model F n)
    (b : ∀ (n k : Stage), n.val ≤ k.val → (M n).E →* (M k).E),
    Monomial.Compatible M b →
    (∀ n, (M n).RootLaws) →
    (∀ n, (M n).extension.inl.range ≤ Subgroup.center (M n).E) →
    ∃ A : ∀ n, Actions (M n), ∀ n k h, BlockCompatible (A n) (A k) h (b n k h)

/-- The actions exist on the actual compatible monomial extension supplied by SE01. -/
def Construction : Prop :=
  ∀ (F : Type u) [Field F],
    ∃ (M : ∀ n : Stage, Model F n)
      (p : ∀ n : Stage, CliffordPermutationCover.cover n →* Monomial.Perm n)
      (b : ∀ (n k : Stage), n.val ≤ k.val → (M n).E →* (M k).E),
      Monomial.Compatible M b ∧
      (∀ n : Stage, CliffordPermutationCover.ActsOnCoordinates n (p n) ∧
        (∃ ε, (M n).QuotientLaws (p n) ε) ∧
        (M n).extension.inl.range ≤ Subgroup.center (M n).E ∧
        (M n).RootFormula ∧ (M n).RootLaws ∧
        ∃ S : GroupExtension (Monomial.Coeff F) (M n).specialSubgroup (Monomial.Special F n),
          (M n).Restriction S) ∧
      ∃ A : ∀ n, Actions (M n), ∀ n k h, BlockCompatible (A n) (A k) h (b n k h)

end Specs.KTheoryFoundations.Milnor.BruhatActions
