import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TwoLinesOddExtension

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.TwoLinesEvenChoice
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity PreExtender FixedDelta OddRound
open EvenRound D01_09e3 TwoLinesOddExtension
universe u

def expected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {B // Hierarchy W B}),
    Defined W H → ∀ A, assumptions W P A → ∀ T L L₁ R Γ, listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ (s : List (Letter W P)) (d : Diagram W P T R s) (hD : PrefixAgreement.Rounds W d.D.t d.D.p)
      (m h : ℕ) (z t v : M),
    Prepared d L m h z t v →
    ∃ B U V G q κ b K b' g u, OddExtension d L L₁ Γ m h z t B U V G q κ b K b' g u ∧
    let n := s.length
    let k := h+1
    let i := 2*n
    let a := i+1
    let E := B.t.M i
    let O := B.t.M a
    let J := B.j a
    let I := B.j i
    ∃ r r' τ d η, flat U (U.num (k+2)) κ b (U.num (k+1)) r ∧
      B.p i r = B.p a r' ∧ flat V (V.num (k+2)) K b' (V.num (k+1)) r' ∧
      Internal.Elastic V (V.num (k+1)) r' ∧
      twoBelow V η (J L) ∧ aboveOmega V K τ ∧ V.r τ (J P.δ) ∧ Inacc V τ ∧ Inacc W (B.p a τ) ∧
      Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P J) G (J z) (J t) (V.num k) (J L) η g τ d ∧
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
        (∃ C : Prefix W P (n+1), Extended B e y C) ∧
        (∃ β, previous B β ∧ V.r β e.B.support) ∧
        (∀ j c, B.t.At j c → W.r (B.p j c.B.support) (B.p a e.B.support)) ∧
        (∀ c, B.t.At i c → W.r (B.p a e.B.κ) (B.p i c.B.support)) ∧
        RealStep (V := base W) e (B.p a) (B.p i) y ∧ e.Nice ∧
        inV V e.E.graph (J P.δ) ∧ e.B.cut = κ ∧ e.B.κ = K ∧ aboveOmega V τ e.B.support ∧
        W.r P.θ (B.p a e.B.κ) ∧ W.r (B.p a e.B.support) P.δ ∧
        (∀ j c, B.t.At j c → Iteration.Smaller (S := B.t.M j) (T := O) c.B.support e.B.support) ∧
        (∀ c, B.t.At i c → Iteration.Smaller (S := O) (T := E) e.B.κ c.B.support) ∧
        SetTheory.elementary E.r Y.r e.map ∧
        Reflection.Def₂ W.r (fun x z => ∃ w, B.p i w = x ∧ y (e.map w) = z) ∧
        Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) ∧
        let F := e.map ∘ I
        y (F P.δ) = P.δ ∧ Restrictions (base W) (base W) id (y ∘ F) ∧
        y (e.map q) = B.p i q ∧
        (∀ j x w, graphValue U.r q j (U.pair x w) → y (e.map w) = B.p i w) ∧
        ∃ Z : World Y.X, Z.r = Y.r ∧ ∃ C : {A // Hierarchy Z A}, Defined Z C ∧
        ∃ τ' d', Inacc Z τ' ∧ y τ' = B.p a τ ∧ y d' = B.p a d ∧
          graphValue Z.r (F Γ) (e.map q) (Internal.pack Z (Z.num (k+2)) (e.map κ) (e.map b)) ∧
          flat Z (Z.num (k+2)) (e.map κ) (e.map b) (Z.num (k+1)) (e.map r) ∧
          response Z (image P F) C (Z.num (k+1)) (Z.num (k+2)) (e.map κ) (e.map r) τ' d' ∧
          ∀ x, W.r x P.X → ∃ q', cut Z.r q' (Z.num n) (e.map q) ∧ graphOn Z.r q' (Z.num (n+1)) ∧
            graphValue Z.r q' (Z.num n) (Z.pair (F x) (Internal.pack Z (Z.num (k+2)) τ' d')) ∧
            Z.r q' (F R)

end PC2D1.FND06.TwoLinesEvenChoice
