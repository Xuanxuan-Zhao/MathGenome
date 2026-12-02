import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.WitnessAtCover
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.PrimeWitness

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra

universe u

/-- The least strict stable compatible extension of an irreducible congruence
is the exact projection of a prime-field witness. -/
theorem primeWitnessAtCover {A : Type u} [Finite A] {m : ℕ} (w : (Fin m → A) → A)
    (σ : Congruence (oneOperationAlgebra w)) (R : Set ((A × A) × (A × A)))
    (hm : 3 ≤ m) (hw : IsSpecialWNU w) (hirr : IsIrreducible σ)
    (hR : IsBridge σ σ R) (hdiag : HasFullDiagonal R) :
    let σstar := ⋂₀ strictExtensions σ
    σstar ∈ strictExtensions σ ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
        let F := oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)
        ∃ Z : Set ((A × A) × ZMod p),
          IsCompatibleRelation ((oneOperationAlgebra w).prod (oneOperationAlgebra w)) F Z ∧
          leftProjection Z = σstar ∧
          ∀ a b z, ((a, b), z) ∈ Z → (σ a b ↔ z = 0) := by
  let σstar := ⋂₀ strictExtensions σ
  obtain ⟨_, U, hU⟩ := hirr
  have hleast : IsLeastExtension σ σstar := by
    obtain ⟨_, hEq⟩ := isLeastExtension_iff_eq_sInter.mp hU
    change IsLeastExtension σ (⋂₀ strictExtensions σ)
    rwa [← hEq]
  refine ⟨hleast.1, ?_⟩
  obtain ⟨hcoverCompat, hcoverStable, hcoverStrict⟩ := hleast.1
  obtain ⟨hN, _, _, hreflexive, _, _⟩ := normalizeRight hR
  have hle : σstar ⊆ leftProjection R :=
    hleast.2 hR.leftProjection_mem_strictExtensions
  let T := commonRight R ∩ Set.prod σstar σstar
  have hpair (p : A × A) (hp : p ∈ σstar) : (p, p) ∈ T :=
    ⟨hreflexive p (hle hp), hp, hp⟩
  have hleft : leftProjection T = σstar := by
    ext p
    rw [mem_leftProjection]
    exact ⟨fun ⟨_, h⟩ => h.2.1, fun hp => ⟨p, hpair p hp⟩⟩
  have hright : rightProjection T = σstar := by
    ext p
    rw [mem_rightProjection]
    exact ⟨fun ⟨_, h⟩ => h.2.2, fun hp => ⟨p, hpair p hp⟩⟩
  obtain ⟨hproper, _, hcompat, hsat, _, _, htest⟩ := hN
  have hT : IsBridge σ σ T := by
    refine ⟨hproper, hproper, ?_, ?_, ?_, ?_, fun p q h => htest p q h.1⟩
    · intro f t ht
      exact ⟨hcompat f t (fun i => (ht i).1),
        hcoverCompat f (fun i => (t i).1) (fun i => (ht i).2.1),
        hcoverCompat f (fun i => (t i).2) (fun i => (ht i).2.2)⟩
    · intro a b a' b' c d c' d' ha hb hc hd h
      exact ⟨hsat ha hb hc hd h.1, hcoverStable ha hb h.2.1, hcoverStable hc hd h.2.2⟩
    · change congruenceGraph σ ⊂ leftProjection T
      rwa [hleft]
    · change congruenceGraph σ ⊂ rightProjection T
      rwa [hright]
  have hTdiag : HasFullDiagonal T := by
    have hNdiag : diagonal (commonRight R) = Set.univ := hdiag.commonRight
    have hdiagInCover (a : A) : (a, a) ∈ σstar := hcoverStrict.le (σ.toSetoid.refl' a)
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    have hab : (a, b) ∈ diagonal (commonRight R) :=
      hNdiag.symm ▸ Set.mem_univ (a, b)
    exact ⟨hab, hdiagInCover a, hdiagInCover b⟩
  have hmin : IsMinimalExtension σ (leftProjection T) := by
    rw [hleft]
    exact ⟨hleast.1, fun V hV _ => hleast.2 hV⟩
  obtain ⟨p, hp, hm1, Z, hZ, hproj, hzero⟩ :=
    primeWitness w σ T hm hw hT hTdiag hmin
  exact ⟨p, hp, hm1.symm.dvd', Z, hZ, hproj.trans hleft, hzero⟩

end TopicsUA.CSP.Bridges
