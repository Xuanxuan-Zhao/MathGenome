import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c2
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WoodinSize

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
universe u v
namespace PC2D1.FND06.TypeArchive
variable {M : Type u} (W : World M)

def Index (p a b z : M) := graphValue W.r p (W.pair a b) z

def Table (p δ : M) :=
  ∃ C : Coding W.r δ, ∀ a b z, Index W p a b z ↔
    ∃ (ha : W.r a δ) (hb : W.r b δ), (C.pair ⟨a,ha⟩ ⟨b,hb⟩).val = z

def Triple (p γ i k z : M) :=
  ∃ w, Index W p i k w ∧ Index W p γ w z

def Bit (p H γ i k : M) := ∃ z, Triple W p γ i k z ∧ W.r z H

def EnumV (γ e : M) :=
  graphOn W.r e γ ∧ (∀ x, inV W x γ ↔ ∃ i, graphValue W.r e i x) ∧
  ∀ i k x, graphValue W.r e i x → graphValue W.r e k x → i = k

def Edge (e i k : M) := ∃ x y, graphValue W.r e i x ∧ graphValue W.r e k y ∧ W.r x y

/-- γ itself is a sentinel outside the index domain. The four disjoint
cases mark the domain, arity, formula indices and membership edges. -/
def Entry (γ n e b i k : M) :=
  (i = γ ∧ k = γ) ∨ (i = γ ∧ k = n) ∨
  (W.r i γ ∧ k = γ ∧ ∃ x, graphValue W.r e i x ∧ W.r x b) ∨
  (W.r i γ ∧ W.r k γ ∧ Edge W e i k)

def Decode (p H γ n e b : M) :=
  W.r n γ ∧ Bit W p H γ γ γ ∧
  (∀ k, W.r k γ → (Bit W p H γ γ k ↔ k = n)) ∧
  graphOn W.r e γ ∧
  Collapse.equation W.r (fun i => W.r i γ) (Bit W p H γ) (graphValue W.r e) ∧
  ∀ x, W.r x b ↔ ∃ i, W.r i γ ∧ Bit W p H γ i γ ∧ graphValue W.r e i x


def Slice (p G β θ z : M) :=
  ∃ γ e b n i k, W.r β γ ∧ W.r γ θ ∧ Inacc W γ ∧
    graphValue W.r G γ (W.pair n (W.pair e b)) ∧ Entry W γ n e b i k ∧ Triple W p γ i k z

def Rows (A : M → Stage M) (η δ n x β G : M) :=
  ∃ d, (∀ γ, W.r γ d ↔ W.r β γ ∧ W.r γ δ ∧ Inacc W γ) ∧
    graphOn W.r G d ∧ ∀ γ, W.r γ d → ∃ e b,
      graphValue W.r G γ (W.pair n (W.pair e b)) ∧ EnumV W γ e ∧
      Internal.Realizes W A η δ n x γ b ∧ W.r n γ

namespace Expected
def indexing : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ δ, isInitial W.r δ → (∃ o, Omega.leastInductive W.r o ∧ setIncl W.r o δ) →
    ∃ p, Table W p δ ∧
      (∀ a b z, Index W p a b z → (W.r a z ∨ a = z) ∧ (W.r b z ∨ b = z)) ∧
      ∀ θ, isInitial W.r θ → (∃ o, Omega.leastInductive W.r o ∧ setIncl W.r o θ) →
        setIncl W.r θ δ → ∀ a b z, Index W p a b z →
        (W.r z θ ↔ W.r a θ ∧ W.r b θ)

def archive : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A, Hierarchy W A → ∀ δ η n x β, Woodin.IsWoodin W.r δ →
    IsOrdinal W.r η → W.r δ η → Internal.Tuple W η n x → W.r β δ →
    ∃ p G H, Table W p δ ∧ Rows W A η δ n x β G ∧ setIncl W.r H δ ∧
      (∃ z, W.r z H) ∧ (∀ z, W.r z H → W.r β z) ∧
      ∀ θ, Inacc W θ → setIncl W.r θ δ →
        (∃ h, ∀ z, W.r z h ↔ W.r z H ∧ W.r z θ) ∧
        (∀ z, W.r z H ∧ W.r z θ ↔ Slice W p G β θ z) ∧
        ∀ γ, W.r β γ → W.r γ θ → Inacc W γ → ∃ e b,
          graphValue W.r G γ (W.pair n (W.pair e b)) ∧
          Internal.Realizes W A η δ n x γ b ∧ EnumV W γ e ∧ Decode W p H γ n e b

/-- Tables can have different upper bounds. Only agreement of bits below
a common inaccessible is needed. Identity inclusion gives uniqueness. -/
def absolute : Prop :=
  ∀ {M : Type u} {N : Type v} [Nonempty M] [Nonempty N] (W : World M) (U : World N),
    SetTheory.models W.r Core.ZFC → SetTheory.models U.r Core.ZFC →
    ∀ j : M ↪ N, (∀ x z, U.r z (j x) ↔ ∃ y, W.r y x ∧ j y = z) →
    ∀ θ δ Δ p q, Inacc W θ → Inacc U (j θ) → setIncl W.r θ δ → setIncl U.r (j θ) Δ →
    Table W p δ → Table U q Δ →
    (∀ a b z, W.r a θ → W.r b θ → (Index W p a b z ↔ Index U q (j a) (j b) (j z))) ∧
    ∀ H K, (∀ z, W.r z θ → (W.r z H ↔ U.r (j z) K)) →
    ∀ γ n e b m f c, W.r γ θ → Decode W p H γ n e b → Decode U q K (j γ) m f c →
      j n = m ∧ j e = f ∧ j b = c

end Expected
end PC2D1.FND06.TypeArchive
