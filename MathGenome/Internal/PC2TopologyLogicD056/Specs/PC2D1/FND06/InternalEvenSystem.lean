import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPrefixes

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenSystem
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity
universe u
variable {M : Type u} (W : World M) (P : Data M)

def Bijection (D δ e : M) : Prop :=
  graphOn W.r e D ∧ (∀ x y, graphValue W.r e x y → W.r y δ) ∧
    ∀ y, W.r y δ → ∃! x, graphValue W.r e x y

def Renamed (e R U : M) : Prop :=
  ∀ p, W.r p U ↔ ∃ q n, W.r q R ∧ graphOn W.r q n ∧ graphOn W.r p n ∧
    ∀ i, W.r i n → ∃ x a b, graphValue W.r q i (W.pair x a) ∧
      graphValue W.r e a b ∧ graphValue W.r p i (W.pair x b)

def Labels (F : M) (j : M → M → M → M) (e f : M) : Prop :=
  ∀ s n c k q G, InternalPrefixes.Entry W F s n c k q G →
    ∃ t, graphValue W.r f s t ∧ graphOn W.r t n ∧
      ∀ i, W.r i n → ∃ x a b, graphValue W.r s i x ∧
        graphValue W.r q i (W.pair x a) ∧ graphValue W.r (j (W.num 0) s e) a b ∧
        graphValue W.r t i b

def Expected.data : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ F N j, InternalPrefixes.Family W P T L R Γ F N j →
    ∀ D, (∀ x, W.r x D ↔ inV W x P.δ) →
      (∃ e, Bijection W D P.δ e) ∧
      ∀ e, Bijection W D P.δ e → ∃ U, Renamed W e R U ∧
        parameters W.r P.ω P.X P.δ U P.χ ∧
        (∀ x, projects W.r P.ω P.X P.δ U x ↔ projects W.r P.ω P.X D R x) ∧
        ∃ f, Labels W F j e f ∧ modelData W.r P.ω P.X P.δ U P.χ N j f

end PC2D1.FND06.InternalEvenSystem
