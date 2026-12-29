import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_RESULTANT
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NewtonCluster
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Polynomial
open scoped Classical
namespace FourVolumes.AN05.FiberFactors
open private holoIff expandConst from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs

def constantGerm (n : ℕ) : ℂ →+* Rn n where
  toFun c := ⟨_, fun _ => c, ⟨Set.univ, isOpen_univ, Set.mem_univ _,
    (holoIff isOpen_univ).2 (fun x _ => expandConst x c)⟩, rfl⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def constantGermType := (n : ℕ) → ℂ →+* Rn n

def constantRepresentative : Prop :=
  ∀ (n : ℕ) (c : ℂ), (constantGerm n c).val =
    (fun _ : Cn n => c : Germ (𝓝 (0 : Cn n)) ℂ)

def factorization : Prop :=
  ∀ {n m : ℕ} {V : Set (Cn n)} (b : Cn n) (W : Cn n → ℂ[X]),
    IsOpen V → b ∈ V → 0 < m →
    (∀ x ∈ V, (W x).Monic ∧ (W x).natDegree = m) →
    (∀ j, HolomorphicOn (fun x => (W x).coeff j) V) →
    let S := (W b).roots.toFinset
    ∃ (P : (Rn n)[X]) (A : ℂ → (Rn n)[X]),
      P.Monic ∧ P.natDegree = m ∧
      (∀ j, (P.coeff j).val =
        (fun y : Cn n => (W (y + b)).coeff j : Germ (𝓝 (0 : Cn n)) ℂ)) ∧
      P = ∏ a ∈ S, A a ∧
      (S : Set ℂ).Pairwise (fun a c => IsCoprime (A a) (A c)) ∧
      ∀ a ∈ S, let e := (W b).rootMultiplicity a
               0 < e ∧ (A a).Monic ∧ (A a).natDegree = e ∧
               (A a).map (germValue 0) = (X - C a) ^ e ∧
               Distinguished ((A a).comp (X + C (constantGerm n a))) e

end FourVolumes.AN05.FiberFactors
