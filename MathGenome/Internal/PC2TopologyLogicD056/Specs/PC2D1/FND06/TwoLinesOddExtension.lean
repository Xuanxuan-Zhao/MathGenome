import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e3

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.TwoLinesOddExtension
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity OddRound FixedDelta EvenRound D01_09e3
universe u
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T R : M} {s : List (Letter W P)}

/-- Old information at the current even node and the selected odd predecessor. -/
def Prepared (d : Diagram W P T R s) (L : M) (m k : ℕ) (z t v : M) : Prop :=
    let i := 2*s.length
    let I := d.D.j i
    m < s.length ∧ k+1 ≤ s.length ∧
      Omega.finiteSeq W.r P.X (W.num (k+1)) z ∧
      (∀ j, j < k+1 → ∀ h : j < s.length, graphValue W.r z (W.num j) s[j].val) ∧
      Omega.finiteSeq W.r P.ω (W.num (k+1)) t ∧
      graphValue W.r T (W.num s.length) t ∧ graphValue W.r T (W.num m) v ∧
      cut W.r t (W.num k) v ∧
    ∃ U : World (d.D.t.M i).X, U.r = (d.D.t.M i).r ∧
      U.r d.q (I R) ∧ graphOn U.r d.q (U.num s.length) ∧
      (∀ j x, graphValue W.r z j x → ∃ w, graphValue U.r d.q (I j) (U.pair (I x) w)) ∧
    let a := 2*m+1
    let J := d.D.j a
    ∃ V : World (d.D.t.M a).X, V.r = (d.D.t.M a).r ∧
    ∃ G : {B // Hierarchy V B}, Defined V G ∧
    ∃ g τ b η, d.D.p a g = d.g m ∧ twoBelow V η (J L) ∧
      (∃ x, entries V (J P.S) (J L) (V.num k) (V.num (k+1)) g x ∧
        Internal.Realizes V G.val η (J P.δ) (V.num (k+2)) x τ b) ∧
      (∃ x w, graphValue U.r d.q (U.num m) (U.pair x w) ∧
        d.D.p i w = d.D.p a (Internal.pack V (V.num (k+2)) τ b)) ∧
      (∀ c, d.D.t.At a c → aboveOmega V τ c.B.support)

/-- Keep witnesses explicit so the even return uses the very same realization. -/
def OddExtension (d : Diagram W P T R s) (L L₁ Γ : M) (m h : ℕ) (z t : M)
    (B : ThroughOdd W P s.length)
    (U : World (B.t.M (2*s.length)).X) (V : World (B.t.M (2*s.length+1)).X)
    (G : {C // Hierarchy V C}) (q κ b : (B.t.M (2*s.length)).X)
    (K b' g : (B.t.M (2*s.length+1)).X) (u : M) : Prop :=
  let i := 2*s.length
  let a := i+1
  (∀ j, j ≤ i → d.D.t.M j = B.t.M j) ∧
  (∀ j, j ≤ i → HEq (d.D.p j) (B.p j)) ∧
  (∀ j, j ≤ i → HEq (d.D.j j) (B.j j)) ∧
  (∀ j, j < i → d.D.t.parent j = B.t.parent j) ∧
  (∀ j r r', HEq (d.D.t.step j r) (B.t.step j r')) ∧
  B.t.parent i = 2*m+1 ∧ U.r = (B.t.M i).r ∧ V.r = (B.t.M a).r ∧ Defined V G ∧
  U.r q (B.j i R) ∧ graphOn U.r q (U.num s.length) ∧ B.p i q = d.D.p i d.q ∧
  graphValue U.r (B.j i Γ) q (Internal.pack U (U.num (h+3)) κ b) ∧
  B.p a K = B.p i κ ∧ B.p a b' = B.p i b ∧
  (∀ c, B.t.At i c → aboveOmega U κ c.B.support) ∧
  (∃ r w, B.p (B.t.parent i) w = d.g m ∧ B.p a ((B.t.step i r).map w) = u) ∧
  cut W.r (B.p a g) (W.num h) u ∧
  realized V (image P (B.j a)) G (B.j a z) (B.j a t) (V.num (h+1))
    (B.j a L) (B.j a L₁) g K b'

def expected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (s : List (Letter W P)) (d : Diagram W P T R s) (hD : PrefixAgreement.Rounds W d.D.t d.D.p)
      (m h : ℕ) (z t v : M),
    Prepared d L m h z t v →
    ∃ B U V G q κ b K b' g u, OddExtension d L L₁ Γ m h z t B U V G q κ b K b' g u

end PC2D1.FND06.TwoLinesOddExtension
