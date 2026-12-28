import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Conjugacy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuationOrbit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.D03_02
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PurelyInseparable.Basic

namespace JointFoundations.FND03.Valued
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {A : ValuationSubring K} {B D : ValuationSubring L}

private theorem restrict_extension (h : IsValuedEmbedding A B (algebraMap K L))
    (M : IntermediateField K L) :
    IsValuedEmbedding A (B.comap (algebraMap M L)) (algebraMap K M) := by
  apply extends_iff_comap.mpr
  apply SetLike.ext
  intro x
  exact (h.mem_iff x).symm

private theorem closed_condition (B D : ValuationSubring L)
    (M : IntermediateField K L) [FiniteDimensional K M] [Normal K M] :
    IsClosed {σ : L ≃ₐ[K] L | ∀ x ∈ M, x ∈ B ↔ σ x ∈ D} := by
  let S := {τ : M ≃ₐ[K] M | ∀ x : M, (x : L) ∈ B ↔ (τ x : L) ∈ D}
  have e : {σ : L ≃ₐ[K] L | ∀ x ∈ M, x ∈ B ↔ σ x ∈ D} =
      (AlgEquiv.restrictNormalHom (K₁ := L) (F := K) M) ⁻¹' S := by
    ext σ
    change (∀ x ∈ M, x ∈ B ↔ σ x ∈ D) ↔
      ∀ x : M, (x : L) ∈ B ↔ algebraMap M L (σ.restrictNormal M x) ∈ D
    simp only [AlgEquiv.restrictNormal_commutes]
    exact ⟨fun h x => h x x.property, fun h x hx => h ⟨x,hx⟩⟩
  rw [e]
  exact (isClosed_discrete S).preimage (InfiniteGalois.restrictNormalHom_continuous M)

theorem galois_conjugacy [IsGalois K L]
    (hB : IsValuedEmbedding A B (algebraMap K L))
    (hD : IsValuedEmbedding A D (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, IsValuedEmbedding B D σ.toRingEquiv.toRingHom := by
  let T (M : FiniteGaloisIntermediateField K L) :=
    {σ : L ≃ₐ[K] L | ∀ x ∈ M.toIntermediateField, x ∈ B ↔ σ x ∈ D}
  have hc (M) : IsClosed (T M) := closed_condition B D M.toIntermediateField
  have hn (M) : (T M).Nonempty := by
    obtain ⟨τ,hτ⟩ := finite_galois_conjugacy (restrict_extension hB M.toIntermediateField)
      (restrict_extension hD M.toIntermediateField)
    refine ⟨τ.liftNormal L, fun x hx => ?_⟩
    let y : M := ⟨x,hx⟩
    change x ∈ B ↔ τ.liftNormal L (algebraMap M L y) ∈ D
    rw [AlgEquiv.liftNormal_commutes]
    exact hτ.mem_iff y
  have ha : Antitone T := by
    intro M N h σ hσ x hx
    exact hσ x ((FiniteGaloisIntermediateField.le_iff M N).mp h hx)
  obtain ⟨σ,hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun M N => ⟨M ⊔ N, ha le_sup_left, ha le_sup_right⟩) hn (fun M => (hc M).isCompact) hc
  refine ⟨σ, extends_iff_comap.mpr ?_⟩
  apply SetLike.ext
  intro x
  exact (Set.mem_iInter.mp hσ (FiniteGaloisIntermediateField.adjoin K {x}) x
    (FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x))).symm

private theorem mem_power_iff (B : ValuationSubring L) (x : L) {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ B ↔ x ∈ B := by
  rw [← B.valuation_le_one_iff, ← B.valuation_le_one_iff, map_pow,
    pow_le_one_iff_of_nonneg zero_le hn]

theorem closure_conjugacy [IsAlgClosure K L] {A : ValuationSubring K} {B D : ValuationSubring L}
    (hB : IsValuedEmbedding A B (algebraMap K L))
    (hD : IsValuedEmbedding A D (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, IsValuedEmbedding B D σ.toRingEquiv.toRingHom := by
  let S := separableClosure K L
  obtain ⟨τ,hτ⟩ := galois_conjugacy (restrict_extension hB S) (restrict_extension hD S)
  refine ⟨τ.liftNormal L, extends_iff_comap.mpr ?_⟩
  apply SetLike.ext
  intro x
  let q := ringExpChar S
  have hq : 0 < q := by
    obtain (h | h) := expChar_is_prime_or_one S q
    · exact h.pos
    · simp [h]
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S q x
  have hn : q ^ n ≠ 0 := (pow_pos hq n).ne'
  change τ.liftNormal L x ∈ D ↔ x ∈ B
  rw [← mem_power_iff D _ hn, ← mem_power_iff B _ hn, ← map_pow, ← hy,
    AlgEquiv.liftNormal_commutes]
  exact (hτ.mem_iff y).symm

theorem extend_valued_embedding [IsAlgClosure K L]
    {E : Type w} [Field E] [IsAlgClosed E]
    {A : ValuationSubring K} {B : ValuationSubring L} {C : ValuationSubring E}
    {j : K →+* E} (hB : IsValuedEmbedding A B (algebraMap K L))
    (hj : IsValuedEmbedding A C j) :
    ∃ f : L →+* E, IsValuedEmbedding B C f ∧ ∀ x : K, f (algebraMap K L x) = j x := by
  obtain ⟨g,hg⟩ := JointFoundations.FND01.extendEmbedding (L := L) j
  have hd : IsValuedEmbedding A (C.comap g) (algebraMap K L) := by
    apply extends_iff_comap.mpr
    apply SetLike.ext
    intro x
    change g (algebraMap K L x) ∈ C ↔ x ∈ A
    rw [hg, hj.mem_iff]
  obtain ⟨σ,hσ⟩ := closure_conjugacy hB hd
  refine ⟨g.comp σ.toRingEquiv.toRingHom, ?_, fun x => ?_⟩
  · have hv : IsValuedEmbedding (C.comap g) C g := extends_iff_comap.mpr rfl
    exact fun x y => (hσ x y).trans (hv _ _)
  · change g (σ (algebraMap K L x)) = j x
    rw [σ.commutes, hg]

end JointFoundations.FND03.Valued
