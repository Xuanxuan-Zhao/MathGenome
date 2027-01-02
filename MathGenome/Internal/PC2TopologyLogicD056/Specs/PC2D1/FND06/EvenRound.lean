import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.EvenRound
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity PreExtender FixedDelta OddRound
universe u

/-- The high realization uses the same labelled initial segment as the answer. -/
def chooseExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    ∀ A, assumptions W P A → ∀ L L₁, indiscernibles W P H L L₁ →
    ∀ k s t g κ b l n r, realized W P H s t k L L₁ g κ b →
    Internal.Succ W k l → flat W n κ b l r → W.r κ P.δ →
    ∃ τ d L₃, twoBelow W L₃ L ∧ aboveOmega W κ τ ∧ W.r τ P.δ ∧ Inacc W τ ∧
      Internal.Elastic W n d ∧ ∃ x, entries W P.S L k l g x ∧
      Internal.Realizes W H.val L₃ P.δ n x τ d ∧
      ∃ p, initialSlots W l n p ∧ Internal.Exceeds W H P.δ l n p τ d κ r ∧
      ∃ J J₁ y, Domain W J ∧ Internal.Succ W J J₁ ∧ W.r L₃ J₁ ∧
        Internal.Realizes W H.val J₁ P.δ l y κ r ∧ Internal.Match W l p y x

def supplyExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ H : {B // Hierarchy W B}, ∀ (k : ℕ) δ κ r τ d p β,
    initialSlots W (W.num k) (W.num (k+1)) p →
    Internal.Elastic W (W.num k) r →
    Internal.Exceeds W H δ (W.num k) (W.num (k+1)) p τ d κ r →
    W.r τ δ → W.r β δ →
    p = injectionCode W (D01_09c5.keep k) ∧
    ∃ l, D01_09c4.PlusOmega W τ l ∧ ∃ e : Over W,
      inV W e.E.graph δ ∧ e.B.κ = κ ∧ W.r β e.B.support ∧ W.r l e.B.support ∧
      Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
      ∃ y, D01_09c4.Changed.{u,u} W e ⟨κ,r⟩ (D01_09c5.keep k) ⟨τ,d⟩ y

/-- The prefix includes the odd realization and the duplicate root. -/
structure ThroughOdd {M : Type u} [Nonempty M] (W : World M) (P : Data M) (n : ℕ) where
  t : Iteration.FiniteTree (2*n+1)
  p : ∀ i, (t.M i).X → M
  j : ∀ i, M → (t.M i).X
  view : ∀ i, i ≤ 2*n+1 → View (base W) (t.M i) (p i)
  root : ∀ x, p 0 (j 0 x) = x
  elem : ∀ i, i ≤ 2*n+1 → SetTheory.elementary W.r (t.M i).r (j i)
  classes : ∀ i, i ≤ 2*n+1 → Reflection.Def₂ W.r (fun x y => p i (j i x) = y)
  domains : ∀ i, i ≤ 2*n+1 → Reflection.D W.r (fun s : Unit → M => ∃ x, p i x = s ())
  nice : t.Nice
  marks : t.Marked
  pad : ∀ h, (t.step 0 h).data = none
  active : ∀ i, 0 < i → i < 2*n+1 → ∃ a, t.At i a
  steps : ∀ i a, t.At i a →
    RealStep (V := base W) a (p i) (p (t.parent i)) (p (i+1)) ∧
    W.r P.θ (p i a.B.κ) ∧ W.r (p i a.B.support) P.δ ∧
    Reflection.Def₂ W.r (fun x y => ∃ z, p (t.parent i) z = x ∧ p (i+1) (a.map z) = y)
  coherent : ∀ i h x, (t.step i h).map (j (t.parent i) x) = j (i+1) x
  delta : ∀ i, i ≤ 2*n+1 → p i (j i P.δ) = P.δ
  history : PrefixAgreement.Rounds W t p
  duplicate : ∀ x, p 1 (j 1 x) = x

def stepExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (n k : ℕ) (D : ThroughOdd W P n),
    let i := 2*n
    let a := i+1
    let E := D.t.M i
    let O := D.t.M a
    let J := D.j a
    let I := D.j i
    ∀ (U : World E.X) (V : World O.X), U.r = E.r → V.r = O.r →
    ∀ (G : {C // Hierarchy V C}), Defined V G →
    ∀ q κ b K B s t g, U.r q (I R) → graphOn U.r q (U.num n) →
    graphValue U.r (I Γ) q (Internal.pack U (U.num (k+2)) κ b) →
    D.p a K = D.p i κ → D.p a B = D.p i b →
    (∀ c, D.t.At i c → aboveOmega U κ c.B.support) →
    realized V (image P J) G s t (V.num k) (J L) (J L₁) g K B →
    ∃ r r' τ d η, flat U (U.num (k+2)) κ b (U.num (k+1)) r ∧
      D.p i r = D.p a r' ∧ Internal.Elastic V (V.num (k+1)) r' ∧
      twoBelow V η (J L) ∧ aboveOmega V K τ ∧ V.r τ (J P.δ) ∧ Inacc V τ ∧
      Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P J) G s t (V.num k) (J L) η g τ d ∧
      Exceeds V G (J P.δ) (D01_09c5.keep (k+1)) ⟨τ,d⟩ ⟨K,r'⟩ ∧
    ∃ (Y : Iteration.Stage.{u}) (e : Iteration.Active O E Y) (y : Y.X → M),
      RealStep (V := base W) e (D.p a) (D.p i) y ∧ e.Nice ∧
      inV V e.E.graph (J P.δ) ∧ e.B.cut = κ ∧ e.B.κ = K ∧ aboveOmega V τ e.B.support ∧
      W.r P.θ (D.p a e.B.κ) ∧ W.r (D.p a e.B.support) P.δ ∧
      (∀ j c, D.t.At j c → Iteration.Smaller (S := D.t.M j) (T := O) c.B.support e.B.support) ∧
      (∀ c, D.t.At i c → Iteration.Smaller (S := O) (T := E) e.B.κ c.B.support) ∧
      SetTheory.elementary E.r Y.r e.map ∧
      Reflection.Def₂ W.r (fun x z => ∃ w, D.p i w = x ∧ y (e.map w) = z) ∧
      Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) ∧
      let F := e.map ∘ I
      y (F P.δ) = P.δ ∧ Restrictions (base W) (base W) id (y ∘ F) ∧
      y (e.map q) = D.p i q ∧
      (∀ j x w, graphValue U.r q j (U.pair x w) → y (e.map w) = D.p i w) ∧
      ∃ Z : World Y.X, Z.r = Y.r ∧ ∃ C : {A // Hierarchy Z A}, Defined Z C ∧
      ∃ τ' d', y τ' = D.p a τ ∧ y d' = D.p a d ∧
        graphValue Z.r (F Γ) (e.map q) (Internal.pack Z (Z.num (k+2)) (e.map κ) (e.map b)) ∧
        flat Z (Z.num (k+2)) (e.map κ) (e.map b) (Z.num (k+1)) (e.map r) ∧
        response Z (image P F) C (Z.num (k+1)) (Z.num (k+2)) (e.map κ) (e.map r) τ' d' ∧
        ∀ x, W.r x P.X → ∃ q', cut Z.r q' (Z.num n) (e.map q) ∧ graphOn Z.r q' (Z.num (n+1)) ∧
          graphValue Z.r q' (Z.num n) (Z.pair (F x) (Internal.pack Z (Z.num (k+2)) τ' d')) ∧
          Z.r q' (F R)

/-- The same active step is installed before the next letter is read.
The identity pad makes the two parent presentations equal at round zero.
All earlier data can be transported along the vertex and edge equalities. -/
structure Extended {M : Type u} [Nonempty M] {W : World M} {P : Data M} {n : ℕ}
    (D : ThroughOdd W P n) {Y : Iteration.Stage.{u}}
    (e : Iteration.Active (D.t.M (2*n+1)) (D.t.M (2*n)) Y) (y : Y.X → M)
    (C : Prefix W P (n+1)) : Prop where
  history : PrefixAgreement.Rounds W C.t C.p
  stages : ∀ i, i ≤ 2*n+1 → C.t.M i = D.t.M i
  charts : ∀ i, i ≤ 2*n+1 → HEq (C.p i) (D.p i)
  maps : ∀ i, i ≤ 2*n+1 → HEq (C.j i) (D.j i)
  parents : ∀ i, i < 2*n+1 → C.t.parent i = D.t.parent i
  edges : ∀ i (h : i < 2*n+1), HEq (C.t.step i (by omega)) (D.t.step i h)
  parent : C.t.parent (2*n+1) = if n = 0 then 1 else 2*n
  target : C.t.M (2*n+2) = Y
  chart : HEq (C.p (2*n+2)) y
  image : HEq (C.j (2*n+2)) (e.map ∘ D.j (2*n))
  edge : ∃ c, C.t.At (2*n+1) c ∧ HEq c e ∧ HEq c.map e.map
  codes : ∀ i, i ≤ 2*n+2 → Restrictions (base W) (base W) id (C.p i ∘ C.j i)
  fixed : ∀ i, i ≤ 2*n+2 → ∀ θ', Internal.Succ W P.θ θ' →
    ∀ x, inV W x θ' → C.p i (C.j i x) = x

/-- The bound is the last active support in root coordinates, or zero
when the only preceding edge is the pad. -/
def previous {M : Type u} [Nonempty M] {W : World M} {P : Data M} {n : ℕ}
    (D : ThroughOdd W P n) (β : (D.t.M (2*n+1)).X) : Prop :=
  let b := D.p (2*n+1) β
  W.r b P.δ ∧ (n = 0 → b = W.num 0) ∧
  (∀ c, D.t.At (2*n) c → b = D.p (2*n) c.B.support) ∧
  ∀ j c, D.t.At j c → D.p j c.B.support = b ∨ W.r (D.p j c.B.support) b

/-- Joint handoff. The first choice gives the unconditional step. The
universal clause allows a caller to coordinate the eligible odd response
with further requirements on its domain in the root. -/
def Expected.extendWithHistory : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (n k : ℕ) (D : ThroughOdd W P n),
    let i := 2*n
    let a := i+1
    let E := D.t.M i
    let O := D.t.M a
    let J := D.j a
    let I := D.j i
    ∀ (U : World E.X) (V : World O.X), U.r = E.r → V.r = O.r →
    ∀ (G : {C // Hierarchy V C}), Defined V G →
    ∀ q κ b K B s t g, U.r q (I R) → graphOn U.r q (U.num n) →
    graphValue U.r (I Γ) q (Internal.pack U (U.num (k+2)) κ b) →
    D.p a K = D.p i κ → D.p a B = D.p i b →
    (∀ c, D.t.At i c → aboveOmega U κ c.B.support) →
    realized V (image P J) G s t (V.num k) (J L) (J L₁) g K B →
    ∃ r r', flat U (U.num (k+2)) κ b (U.num (k+1)) r ∧
      D.p i r = D.p a r' ∧ flat V (V.num (k+2)) K B (V.num (k+1)) r' ∧
      Internal.Elastic V (V.num (k+1)) r' ∧
    let eligible := fun τ d η =>
      twoBelow V η (J L) ∧ aboveOmega V K τ ∧ V.r τ (J P.δ) ∧ Inacc V τ ∧
      Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P J) G s t (V.num k) (J L) η g τ d
    let finish := fun τ d η =>
      (∃ β C H₂ gap L₂ L₃ H₁, IsOrdinal W.r β ∧ W.r P.δ β ∧ Domain W C ∧
        inV W P.S C ∧ W.r C β ∧ Domain W L ∧ Domain W H₂ ∧ W.r β L ∧ W.r L H₂ ∧
        Domain W gap ∧ W.r L gap ∧ W.r gap H₂ ∧ Internal.Succ W L L₁ ∧
        Internal.Succ W L₁ L₂ ∧ Internal.Succ W L₂ L₃ ∧ Internal.Succ W H₂ H₁ ∧
        W.r L₃ H₁ ∧ D01_09c5.InternalTops W H P.δ β L H₂ L₁ L₃ H₁ ∧
        η = J L₃ ∧ V.r η (J H₁) ∧ ∃ x z,
          entries V (J P.S) (J L) (V.num k) (V.num (k+1)) g z ∧
          Internal.Realizes V G.val η (J P.δ) (V.num (k+2)) z τ d ∧
          Internal.Realizes V G.val (J H₁) (J P.δ) (V.num (k+1)) x K r' ∧
          Internal.Match V (V.num (k+1)) (injectionCode V (D01_09c5.keep (k+1))) x z) ∧
      Exceeds V G (J P.δ) (D01_09c5.keep (k+1)) ⟨τ,d⟩ ⟨K,r'⟩ ∧
      ∃ (Y : Iteration.Stage.{u}) (e : Iteration.Active O E Y) (y : Y.X → M),
        (∃ C : Prefix W P (n+1), Extended D e y C) ∧
        (∃ β, previous D β ∧ V.r β e.B.support) ∧
        (∀ j c, D.t.At j c → W.r (D.p j c.B.support) (D.p a e.B.support)) ∧
        (∀ c, D.t.At i c → W.r (D.p a e.B.κ) (D.p i c.B.support)) ∧
        RealStep (V := base W) e (D.p a) (D.p i) y ∧ e.Nice ∧
        inV V e.E.graph (J P.δ) ∧ e.B.cut = κ ∧ e.B.κ = K ∧ aboveOmega V τ e.B.support ∧
        W.r P.θ (D.p a e.B.κ) ∧ W.r (D.p a e.B.support) P.δ ∧
        (∀ j c, D.t.At j c → Iteration.Smaller (S := D.t.M j) (T := O) c.B.support e.B.support) ∧
        (∀ c, D.t.At i c → Iteration.Smaller (S := O) (T := E) e.B.κ c.B.support) ∧
        SetTheory.elementary E.r Y.r e.map ∧
        Reflection.Def₂ W.r (fun x z => ∃ w, D.p i w = x ∧ y (e.map w) = z) ∧
        Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) ∧
        let F := e.map ∘ I
        y (F P.δ) = P.δ ∧ Restrictions (base W) (base W) id (y ∘ F) ∧
        y (e.map q) = D.p i q ∧
        (∀ j x w, graphValue U.r q j (U.pair x w) → y (e.map w) = D.p i w) ∧
        ∃ Z : World Y.X, Z.r = Y.r ∧ ∃ C : {A // Hierarchy Z A}, Defined Z C ∧
        ∃ τ' d', Inacc Z τ' ∧ y τ' = D.p a τ ∧ y d' = D.p a d ∧
          graphValue Z.r (F Γ) (e.map q) (Internal.pack Z (Z.num (k+2)) (e.map κ) (e.map b)) ∧
          flat Z (Z.num (k+2)) (e.map κ) (e.map b) (Z.num (k+1)) (e.map r) ∧
          response Z (image P F) C (Z.num (k+1)) (Z.num (k+2)) (e.map κ) (e.map r) τ' d' ∧
          ∀ x, W.r x P.X → ∃ q', cut Z.r q' (Z.num n) (e.map q) ∧ graphOn Z.r q' (Z.num (n+1)) ∧
            graphValue Z.r q' (Z.num n) (Z.pair (F x) (Internal.pack Z (Z.num (k+2)) τ' d')) ∧
            Z.r q' (F R)
    (∃ τ d η, eligible τ d η ∧ finish τ d η) ∧
      ∀ τ d η, eligible τ d η → finish τ d η

end PC2D1.FND06.EvenRound
