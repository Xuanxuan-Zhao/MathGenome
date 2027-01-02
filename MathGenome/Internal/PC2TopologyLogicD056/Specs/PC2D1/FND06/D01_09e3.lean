import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.D01_09e3
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity OddRound FixedDelta
universe u
variable {M : Type u} [Nonempty M] (W : World M) (P : Data M)

abbrev Letter := {x // W.r x P.X}

/-- The actual edge in collapsed coordinates, indexed by supplier time. -/
def maps {n : ℕ} (D : Prefix W P n) (a : ℕ) (x y : M) : Prop :=
  ∃ h z, D.p (D.t.parent a) z = x ∧ D.p (a+1) ((D.t.step a h).map z) = y

/-- At round zero the even parent is the second name of the root, so the
pad is not counted as an intervening extender in the marking test. -/
structure Diagram (T R : M) (s : List (Letter W P)) where
  D : Prefix W P s.length
  duplicate : 0 < s.length → ∀ x, D.p 1 (D.j 1 x) = x
  w : ℕ → M
  g : ℕ → M
  q : (D.t.M (2*s.length)).X
  legal : (D.t.M (2*s.length)).r q (D.j (2*s.length) R)
  lengthQ : graphOn W.r (D.p (2*s.length) q) (W.num s.length)
  values : ∀ i (hi : i < s.length), graphValue W.r (D.p (2*s.length) q)
    (W.num i) (W.pair s[i].val (w i))
  even : ∀ i, i < s.length → D.t.parent (2*i+1) = if i = 0 then 1 else 2*i
  fixed : ∀ i j, i < j → j < s.length → maps W P D (2*j+1) (w i) (w i)
  witness : ∀ i, i < s.length →
    ∃ (k : ℕ) (t z : M), k ≤ i ∧ graphValue W.r T (W.num i) t ∧
      Omega.finiteSeq W.r P.ω (W.num k) t ∧
      Omega.finiteSeq W.r P.X (W.num k) z ∧
      (∀ j, j < k → ∀ h : j < s.length, graphValue W.r z (W.num j) s[j].val) ∧
      (∃ κ b, w i = Internal.pack W (W.num (k+2)) κ b ∧ admissible W P (W.num (k+2)) κ b) ∧
      (let a := 2*i+1
       ∃ (V : World (D.t.M a).X), V.r = (D.t.M a).r ∧
       ∃ x y f, D.p a x = z ∧ D.p a y = t ∧ D.p a f = g i ∧
         sectionMem V (image P (D.j a)) (V.num k) x y f) ∧
      (0 < i → ∃ m h v u, m < i ∧ k = h+1 ∧ graphValue W.r T (W.num m) v ∧
        cut W.r t (W.num h) v ∧ D.t.parent (2*i) = 2*m+1 ∧
        maps W P D (2*i) (g m) u ∧ cut W.r (g i) (W.num h) u)

variable {W P} {T R : M} {s t : List (Letter W P)}
structure Agrees (d : Diagram W P T R s) (e : Diagram W P T R t) : Prop where
  stages : ∀ i, i ≤ 2*s.length → d.D.t.M i = e.D.t.M i
  charts : ∀ i, i ≤ 2*s.length → HEq (d.D.p i) (e.D.p i)
  embeddings : ∀ i, i ≤ 2*s.length → HEq (d.D.j i) (e.D.j i)
  parents : ∀ i, i < 2*s.length → d.D.t.parent i = e.D.t.parent i
  edges : ∀ i h h', HEq (d.D.t.step i h) (e.D.t.step i h')
  answers : ∀ i, i < s.length → d.w i = e.w i
  strings : ∀ i, i < s.length → d.g i = e.g i

def expected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∃ F : ∀ s, Diagram W P T R s, ∀ s t, s <+: t → Agrees (F s) (F t)

/-- The history and all restriction codes refer to the coordinates of the
same coherent family. Siblings share the entire round before the last
letter is appended to the legal graph. `Agrees` compares all the used
stages, edges, answers and strings and leaves that graph free to vary. -/
def Expected.coherentWithHistory : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∃ F : ∀ s, Diagram W P T R s,
      (∀ s t, s <+: t → Agrees (F s) (F t)) ∧
      (∀ s, PrefixAgreement.Rounds W (F s).D.t (F s).D.p) ∧
      (∀ s i, i ≤ 2*s.length →
        Restrictions (base W) (base W) id ((F s).D.p i ∘ (F s).D.j i) ∧
        ∀ θ', Internal.Succ W P.θ θ' → ∀ x, inV W x θ' →
          (F s).D.p i ((F s).D.j i x) = x) ∧
      (∀ (s : List (Letter W P)) (x y : Letter W P),
        Agrees (F (s ++ [x])) (F (s ++ [y]))) ∧
      (F []).D.t.M 0 = base W ∧
      HEq ((F []).D.p 0) (@id M) ∧ HEq ((F []).D.j 0) (@id M) ∧
      (F []).D.p 0 (F []).q = W.num 0

end PC2D1.FND06.D01_09e3
