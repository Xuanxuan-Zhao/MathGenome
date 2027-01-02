import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FixedDelta
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PrefixAgreement
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c4

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.OddRound
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity PreExtender FixedDelta
universe u
variable {M : Type u} [Nonempty M] (W : World M) (P : Data M)
  (H : {A // Hierarchy W A})

/-- The graph is a set, but its entries occupy separate labelled positions. -/
def entries (S L k l f x : M) :=
  graphOn W.r f k ∧ Internal.Get W x (W.num 0) S ∧ Internal.Get W x l L ∧
    ∀ i, W.r i k → ∃ j a, Internal.Succ W i j ∧ W.r j l ∧
      graphValue W.r f i a ∧ Internal.Get W x j (W.pair i a)

def realized (s t k L η f κ b : M) :=
  sectionMem W P k s t f ∧ ∃ l n x, Internal.Succ W k l ∧ Internal.Succ W l n ∧
    entries W P.S L k l f x ∧ Internal.Realizes W H.val η P.δ n x κ b

def rootExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    let z := W.num 0
    ∃ κ b r, graphValue W.r Γ z (Internal.pack W (W.num 2) κ b) ∧
      request W P H z z z (W.num 1) (W.num 2) κ b r ∧
      realized W P H z z z L L₁ z κ b ∧
      SetTheory.elementary W.r W.r id ∧
      Restrictions (⟨M,inferInstance,W.r⟩ : Iteration.Stage) ⟨M,inferInstance,W.r⟩ id id

/-- Internal version of the last step, after transporting the earlier witness.
The earlier last index is k, and the new last index is l. -/
def insertionExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    ∀ A, assumptions W P A → ∀ h k l n s t κ b p L η τ d x g,
    Internal.Succ W h k → W.r k P.ω → Internal.Succ W k l →
    sectionTest W P H k s t l n κ b →
    declares W P H l n κ b (fun ν a _ => IsOrdinal W.r a ∧ Internal.Succ W a ν) →
    insertBeforeLast W k l n p → entries W P.S L h k g x →
    Internal.Realizes W H.val η P.δ l x τ d → Internal.Lower W l n p κ b τ d →
    ∃ ν f z a, W.r ν η ∧ Internal.Succ W L ν ∧ sectionMem W P k s t f ∧
      cut W.r f h g ∧ graphValue W.r f h a ∧ Internal.Get W z k (W.pair h a) ∧
      entries W P.S L k l f z ∧ Internal.Realizes W H.val ν P.δ n z κ b ∧
      Internal.Match W l p x z

/-- The supplier uses a standard finite number of slots even when the
ambient model has nonstandard naturals. -/
def supplyExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ H : {B // Hierarchy W B}, ∀ (k : ℕ) δ κ b τ d p β,
    insertBeforeLast W (W.num k) (W.num (k+1)) (W.num (k+2)) p →
    Internal.Elastic W (W.num (k+1)) d →
    Internal.Exceeds W H δ (W.num (k+1)) (W.num (k+2)) p κ b τ d →
    W.r κ δ → W.r β δ →
    ∃ (i : Fin (k+1) ↪ Fin (k+2)), p = injectionCode W i ∧
    ∃ l, D01_09c4.PlusOmega W κ l ∧ ∃ e : Over W,
      inV W e.E.graph δ ∧ e.B.κ = τ ∧ W.r β e.B.support ∧ W.r l e.B.support ∧
      Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
      ∃ y, D01_09c4.Changed.{u,u} W e ⟨τ,d⟩ i ⟨κ,b⟩ y

def image {N : Type u} (j : M → N) : Data N :=
  ⟨j P.ω,j P.δ,j P.X,j P.Y,j P.γ,j P.δPlus,j P.S,j P.μ,j P.χ,j P.θ⟩

abbrev base : Iteration.Stage.{u} := ⟨M,inferInstance,W.r⟩

/-- Transitive presentations of a finite prefix in the given ambient model. -/
structure Prefix (n : ℕ) where
  t : Iteration.FiniteTree (2*n)
  p : ∀ i, (t.M i).X → M
  j : ∀ i, M → (t.M i).X
  view : ∀ i, i ≤ 2*n → View (base W) (t.M i) (p i)
  root : ∀ x, p 0 (j 0 x) = x
  elem : ∀ i, i ≤ 2*n → SetTheory.elementary W.r (t.M i).r (j i)
  classes : ∀ i, i ≤ 2*n → Reflection.Def₂ W.r (fun x y => p i (j i x) = y)
  domains : ∀ i, i ≤ 2*n → Reflection.D W.r (fun s : Unit → M => ∃ x, p i x = s ())
  nice : t.Nice
  marks : t.Marked
  pad : ∀ h, (t.step 0 h).data = none
  active : ∀ i, 0 < i → i < 2*n → ∃ a, t.At i a
  steps : ∀ i a, t.At i a →
    RealStep (V := base W) a (p i) (p (t.parent i)) (p (i+1)) ∧
    W.r P.θ (p i a.B.κ) ∧ W.r (p i a.B.support) P.δ ∧
    Reflection.Def₂ W.r (fun x y => ∃ z, p (t.parent i) z = x ∧ p (i+1) (a.map z) = y)
  coherent : ∀ i h x, (t.step i h).map (j (t.parent i) x) = j (i+1) x
  delta : ∀ i, i ≤ 2*n → p i (j i P.δ) = P.δ


/-- A one-edge extension in the original coordinates. Transport along the
equalities on the used part of the diagram preserves any earlier data there,
including the response and witness graphs and their realizing heights. -/
structure Extension {n : ℕ} (D : Prefix W P n) where
  t : Iteration.FiniteTree.{u} (2*n+1)
  p : ∀ i, (t.M i).X → M
  j : ∀ i, M → (t.M i).X
  stages : ∀ i, i ≤ 2*n → t.M i = D.t.M i
  charts : ∀ i, i ≤ 2*n → HEq (p i) (D.p i)
  maps : ∀ i, i ≤ 2*n → HEq (j i) (D.j i)
  parents : ∀ i, i < 2*n → t.parent i = D.t.parent i
  edges : ∀ i (h : i < 2*n), HEq (t.step i (Nat.lt_succ_of_lt h)) (D.t.step i h)
  history : PrefixAgreement.Rounds W t p
  nice : t.Nice
  marks : t.Marked
  root : ∀ x, p 0 (j 0 x) = x
  pad : ∀ h, (t.step 0 h).data = none
  elem : ∀ i, i ≤ 2*n+1 → SetTheory.elementary W.r (t.M i).r (j i)
  classes : ∀ i, i ≤ 2*n+1 → Reflection.Def₂ W.r (fun x y => p i (j i x) = y)
  codes : ∀ i, i ≤ 2*n+1 → Restrictions (base W) (base W) id (p i ∘ j i)
  steps : ∀ i a, t.At i a →
    RealStep (V := base W) a (p i) (p (t.parent i)) (p (i+1)) ∧
    W.r P.θ (p i a.B.κ) ∧ W.r (p i a.B.support) P.δ ∧
    Reflection.Def₂ W.r (fun x y => ∃ z, p (t.parent i) z = x ∧ p (i+1) (a.map z) = y)
  coherent : ∀ i h x, (t.step i h).map (j (t.parent i) x) = j (i+1) x
  delta : ∀ i, i ≤ 2*n+1 → p i (j i P.δ) = P.δ
  fixed : ∀ i, i ≤ 2*n+1 → ∀ θ', Internal.Succ W P.θ θ' →
    ∀ x, inV W x θ' → p i (j i x) = x

/-- Duplicate the initial presentation, including its chart, before any
letter is chosen. The request is evaluated in that very presentation. -/
def padExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (D : Prefix W P 0) (hD : PrefixAgreement.Rounds W D.t D.p),
    ∃ C : Extension W P D, C.t.parent 0 = 0 ∧ C.t.M 1 = D.t.M 0 ∧
      HEq (C.p 1) (D.p 0) ∧ HEq (C.j 1) (D.j 0) ∧
      HEq (C.t.step 0 (by decide)) (Iteration.Step.pad (n := 0) (D.t.M 0)) ∧
      ∃ U : World (C.t.M 0).X, U.r = (C.t.M 0).r ∧
      ∃ Z : World (C.t.M 1).X, Z.r = (C.t.M 1).r ∧
      ∃ G : {B // Hierarchy Z B}, Defined Z G ∧
      ∃ κ b K b', U.r (U.num 0) (C.j 0 R) ∧
        graphValue U.r (C.j 0 Γ) (U.num 0) (Internal.pack U (U.num 2) κ b) ∧
        C.p 1 K = C.p 0 κ ∧ C.p 1 b' = C.p 0 b ∧
        realized Z (image P (C.j 1)) G (Z.num 0) (Z.num 0) (Z.num 0)
          (C.j 1 L) (C.j 1 L₁) (Z.num 0) K b'

/-- Only the immediate predecessor response is needed. The other prior
responses are left unrestricted except for membership of q in the moved tree. -/
def positiveExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (n m k : ℕ), m < n → ∀ s t v,
    Omega.finiteSeq W.r P.X (W.num (k+1)) s →
    Omega.finiteSeq W.r P.ω (W.num (k+1)) t →
    graphValue W.r T (W.num n) t → graphValue W.r T (W.num m) v → cut W.r t (W.num k) v →
    ∀ (D : Prefix W P n) (hD : PrefixAgreement.Rounds W D.t D.p),
    let i := 2*n
    let a := 2*m+1
    let E := D.t.M i
    let B := D.t.M a
    ∀ (U : World E.X) (V : World B.X), U.r = E.r → V.r = B.r →
    ∀ q, U.r q (D.j i R) → graphOn U.r q (U.num n) →
    (∀ j x, graphValue W.r s j x → ∃ w, graphValue U.r q (D.j i j) (U.pair (D.j i x) w)) →
    ∀ (F : {C // Hierarchy V C}), Defined V F →
    ∀ g τ d η, twoBelow V η (D.j a L) →
    (∃ x, entries V (D.j a P.S) (D.j a L) (V.num k) (V.num (k+1)) g x ∧
      Internal.Realizes V F.val η (D.j a P.δ) (V.num (k+2)) x τ d) →
    (∃ x w, graphValue U.r q (U.num m) (U.pair x w) ∧
      D.p i w = D.p a (Internal.pack V (V.num (k+2)) τ d)) →
    (∀ c, D.t.At a c → aboveOmega V τ c.B.support) →
    ∃ κ b, graphValue U.r (D.j i Γ) q (Internal.pack U (U.num (k+3)) κ b) ∧
    (∃ I : {C // Hierarchy U C}, Defined U I ∧
      let j := D.j i
      let Q := image P j
      (∃ r, request U Q I (U.num (k+1)) (j s) (j t) (U.num (k+2)) (U.num (k+3)) κ b r) ∧
      sectionTest U Q I (U.num (k+1)) (j s) (j t) (U.num (k+2)) (U.num (k+3)) κ b ∧
      transition U Q I (j T) (j Γ) q (U.num n) (U.num (k+1)) (j s) (j t)
        (U.num (k+2)) (U.num (k+3)) κ b) ∧
    ∃ (Y : Iteration.Stage.{u}) (e : Iteration.Active E B Y) (y : Y.X → M),
      (∃ C : Extension W P D, C.t.parent i = a ∧ C.t.M (i+1) = Y ∧
        HEq (C.p (i+1)) y ∧ HEq (C.j (i+1)) (e.map ∘ D.j a) ∧
        ∃ c, C.t.At i c ∧ HEq c e ∧ HEq c.map e.map) ∧
      D.p i e.B.κ = D.p a τ ∧
      (∀ j c, D.t.At j c → W.r (D.p j c.B.support) (D.p i e.B.support)) ∧
      (∀ c, D.t.At a c → W.r (D.p i e.B.κ) (D.p a c.B.support)) ∧
      RealStep (V := base W) e (D.p i) (D.p a) y ∧ e.Nice ∧
      inV U e.E.graph (D.j i P.δ) ∧ e.B.cut = τ ∧ aboveOmega U κ e.B.support ∧
      W.r P.θ (D.p i e.B.κ) ∧ W.r (D.p i e.B.support) P.δ ∧
      (∀ j c, D.t.At j c → Iteration.Smaller (S := D.t.M j) (T := E) c.B.support e.B.support) ∧
      (∀ c, D.t.At a c → Iteration.Smaller (S := E) (T := B) e.B.κ c.B.support) ∧
      SetTheory.elementary B.r Y.r e.map ∧
      Reflection.Def₂ W.r (fun x z => ∃ w, D.p a w = x ∧ y (e.map w) = z) ∧
      Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) ∧
      let J := e.map ∘ D.j a
      y (J P.δ) = P.δ ∧ Restrictions (base W) (base W) id (y ∘ J) ∧
      ∃ Z : World Y.X, Z.r = Y.r ∧ ∃ G : {C // Hierarchy Z C}, Defined Z G ∧
      ∃ f K b' p, y K = D.p i κ ∧ y b' = D.p i b ∧
        insertBeforeLast Z (Z.num (k+1)) (Z.num (k+2)) (Z.num (k+3)) p ∧
        Internal.Lower Z (Z.num (k+2)) (Z.num (k+3)) p K b' (e.map τ) (e.map d) ∧
        cut Z.r f (Z.num k) (e.map g) ∧ cut W.r (y f) (W.num k) (y (e.map g)) ∧
        (∃ z, graphValue Z.r f (Z.num k) z) ∧
        realized Z (image P J) G (J s) (J t) (Z.num (k+1)) (J L) (J L₁) f K b'

/-- The listing gives either the empty word or a word of length k+1
with predecessor m. Only the corresponding part of the input and the
response at m are read. Both cases return an extension with history. -/
def Expected.extendWithHistory : Prop :=
  padExpected.{u} ∧ positiveExpected.{u}

end PC2D1.FND06.OddRound
