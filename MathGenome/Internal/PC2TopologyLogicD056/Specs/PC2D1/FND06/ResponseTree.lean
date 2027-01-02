import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e1
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c5

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.ResponseTree
open PreExtender TypeRecords LiftData D01_09e1 Homogeneity
universe u
variable {M : Type u} [Nonempty M] (W : World M) (P : Data M)
  (H : {A // Hierarchy W A})

def listing (T : M) : Prop :=
  graphOn W.r T P.ω ∧ graphValue W.r T (W.num 0) (W.num 0) ∧
  (∀ t, word W.r P.ω P.ω t → ∃! i, graphValue W.r T i t) ∧
  ∀ i t, graphValue W.r T i t →
    ∃ k, W.r k P.ω ∧ Omega.finiteSeq W.r P.ω k t ∧ (k = i ∨ W.r k i) ∧
      (∀ j u, W.r j k → cut W.r t j u → ∃ a, W.r a i ∧ graphValue W.r T a u) ∧
      (i ≠ W.num 0 → ∃ j u a, Internal.Succ W j k ∧ cut W.r t j u ∧
        W.r a i ∧ graphValue W.r T a u)

def aboveOmega (a b : M) : Prop := ∃ c, Domain W c ∧ W.r a c ∧ W.r c b

def indiscernibles (L L₁ : M) : Prop :=
  ∃ β C J gap L₂ L₃ J₁, IsOrdinal W.r β ∧ W.r P.δ β ∧ Domain W C ∧
    inV W P.S C ∧ W.r C β ∧ Domain W L ∧ Domain W J ∧ W.r β L ∧ W.r L J ∧
    Domain W gap ∧ W.r L gap ∧ W.r gap J ∧
    Internal.Succ W L L₁ ∧ Internal.Succ W L₁ L₂ ∧ Internal.Succ W L₂ L₃ ∧
    Internal.Succ W J J₁ ∧ W.r L₃ J₁ ∧ D01_09c5.InternalTops W H P.δ β L J L₁ L₃ J₁

/-- In any realization the first slot supplies the tree. Each middle
slot is the corresponding indexed pair from a single witness graph. -/
def sectionTest (k s t l n κ b : M) : Prop :=
  ∀ η x, Internal.Realizes W H.val η P.δ n x κ b →
    ∃ S f q, Internal.Get W x (W.num 0) S ∧ graphOn W.r f k ∧
      sync W P k s t q ∧ node W.r S k q f ∧
      ∀ i, W.r i k → ∃ j a, Internal.Succ W i j ∧ W.r j l ∧
        graphValue W.r f i a ∧ Internal.Get W x j (W.pair i a)

def request (k s t l n κ b r : M) : Prop :=
  Internal.Succ W k l ∧ Internal.Succ W l n ∧ supported W P H k s t κ b ∧
  flat W n κ b l r ∧ Internal.Elastic W l r ∧
  declares W P H l n κ b (fun η a _ => IsOrdinal W.r a ∧ Internal.Succ W a η)

def response (l n κ r τ d : M) : Prop :=
  admissible W P n τ d ∧ Internal.Elastic W n d ∧ bareLower W n τ d l κ r ∧
  declares W P H l n τ d (fun η a S => W.r P.δ a ∧ inV W S a ∧ twoBelow W η a)

def start (L L₁ κ b : M) : Prop :=
  Internal.Realizes W H.val L₁ P.δ (W.num 2)
    (vectorCode W 2 ![P.S,L]) κ b

def transition (T Γ q i k s t l n κ b : M) : Prop :=
  (∀ j v a x m τ d σ e, W.r j i → cut W.r q j v →
    graphValue W.r Γ v (Internal.pack W m τ d) →
    graphValue W.r q j (W.pair x (Internal.pack W a σ e)) →
    aboveOmega W τ κ ∧ aboveOmega W σ κ) ∧
  ∃ j h u v x τ d p, W.r j i ∧ graphValue W.r T j v ∧ Internal.Succ W h k ∧
    cut W.r t h v ∧ cut W.r s h u ∧ graphValue W.r q j (W.pair x (Internal.pack W l τ d)) ∧
    prec W P H k s t κ b h u v τ d ∧ insertBeforeLast W k l n p ∧
    Internal.Exceeds W H P.δ l n p κ b τ d

def construction (T L L₁ R Γ : M) : Prop :=
  ∃ V, (∀ x, W.r x V ↔ inV W x P.δ) ∧ tree W.r P.ω P.X V R ∧
  W.r (W.num 0) R ∧ graphOn W.r Γ R ∧
  ∀ q i, W.r q R → graphOn W.r q i →
    ∃ k s t l n κ b r, graphValue W.r T i t ∧ Omega.finiteSeq W.r P.ω k t ∧
      Omega.finiteSeq W.r P.X k s ∧
      (∀ j, W.r j k → ∃ x w, graphValue W.r q j (W.pair x w) ∧ graphValue W.r s j x) ∧
      graphValue W.r Γ q (Internal.pack W n κ b) ∧
      request W P H k s t l n κ b r ∧ sectionTest W P H k s t l n κ b ∧
      (i = W.num 0 → start W P H L L₁ κ b) ∧
      (i ≠ W.num 0 → transition W P H T Γ q i k s t l n κ b) ∧
      (∀ τ d, response W P H l n κ r τ d → prec W P H k s t τ d k s t κ b) ∧
      ∀ i' q' x w, Internal.Succ W i i' → cut W.r q' i q → graphOn W.r q' i' →
        graphValue W.r q' i (W.pair x w) →
        (W.r q' R ↔ W.r x P.X ∧ ∃ τ d, w = Internal.pack W n τ d ∧ response W P H l n κ r τ d)

def Expected.existsTree : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M), assumptions W P A →
    ∃ (H : {B // Hierarchy W B}) (T L L₁ R Γ : M), Defined W H ∧ listing W P T ∧
      indiscernibles W P H L L₁ ∧ construction W P H T L L₁ R Γ

end PC2D1.FND06.ResponseTree
