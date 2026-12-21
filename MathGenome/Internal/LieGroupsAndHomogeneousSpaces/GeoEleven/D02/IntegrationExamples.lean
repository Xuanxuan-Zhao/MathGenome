import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.IntegrationExamples
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.MarkedQuotients
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianClassification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.NilpotentBCH

open scoped ContDiff Manifold GeoEleven.VectorGroup

noncomputable section

namespace GeoEleven.IntegrationExamples

open _root_.Specs.GeoEleven.IntegrationExamples
open _root_.Specs.GeoEleven.MarkedIntegration
open _root_.Specs.GeoEleven.MarkedQuotients
open Module

private theorem simplyConnectedIntegration.{e, g, a, f, h} {E : Type e} {G : Type g} {A : Type a}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G] [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (m : LieGroupMarkingValue E G A) : IsSimplyConnectedIntegration.{e, g, a, f, h} m := by
  refine ⟨inferInstance, ?_⟩
  intro F H _ _ _ _ _ _ _ _ _ _ _ mH
  exact MarkedUniqueness.existsUnique_markedGroupIso m mH

theorem nilpotentIntegration.{a, f, h} : nilpotentIntegrationType.{a, f, h} := by
  intro A _ _ _ _
  obtain ⟨c, hc⟩ := LieModule.IsNilpotent.nilpotent ℝ A A
  obtain ⟨g, hvanish, hmul, hone, hinv, hsc, law, _, m, hm⟩ :=
    C02.NilpotentBCH.global (L := A) c hc
  let := g
  let := law
  let := hsc
  exact ⟨c, hc, g, hvanish, hmul, hone, hinv, law, m, hm, simplyConnectedIntegration m⟩

private theorem latticeInSpan {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (Γ : Subgroup (Multiplicative A)) (hd : IsDiscrete (Γ : Set (Multiplicative A))) :
    LatticeInSpan Γ := by
  let : DiscreteTopology Γ.toAddSubgroup' := isDiscrete_iff_discreteTopology.mp hd
  exact C02.discreteLattice Γ.toAddSubgroup'

section Vector

variable {A : Type*} [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]

private def vectorMarking (h : ∀ x y : A, ⁅x, y⁆ = 0) :
    LieGroupMarkingValue (VectorModel A) (Multiplicative (VectorModel A)) A := by
  let := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue
    (E := VectorModel A) (G := Multiplicative (VectorModel A))
  let := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue
    (E := VectorModel A) (G := Multiplicative (VectorModel A))
  refine
    { toFun := fun v => v
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := ?_ }
  intro x y
  exact (VectorGroup.bracket_eq_zero (E := VectorModel A) x y).trans (h x y).symm

/-- A covering homomorphism from the marked vector group has the same kernel
as the exponential after identifying the two vector spaces by the marking. -/
private theorem productForm {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [ConnectedSpace G] (mG : LieGroupMarkingValue F G A)
    (p : Multiplicative (VectorModel A) →* G) (hp : ContMDiff 𝓘(ℝ, VectorModel A) 𝓘(ℝ, F) ∞ p)
    (hsurj : Function.Surjective p)
    (hD : ∀ v : GroupLieAlgebra 𝓘(ℝ, VectorModel A) (Multiplicative (VectorModel A)),
      mG (groupHomDifferential (E := VectorModel A) (F := F) p v) = (show A from v)) :
    HasProductForm (E := F) (G := G) (finrank ℝ A)
      (finrank ℤ p.ker.toAddSubgroup'.toIntSubmodule) := by
  let : T2Space (Multiplicative (VectorModel A)) := (VectorGroup.topology (E := VectorModel A)).1
  let : SecondCountableTopology (Multiplicative (VectorModel A)) := (VectorGroup.topology (E := VectorModel A)).2
  have hcomm (x y : G) : x * y = y * x := by
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← p.map_mul, ← p.map_mul, mul_comm a b]
  let : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  obtain ⟨f, hexp, _, hle, hcompact, hproduct⟩ :=
    C02.abelianClassification (E := F) (G := G)
  let := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue (E := F) (G := G)
  let := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := F) (G := G)
  let D : VectorModel A ≃ₗ[ℝ] F := mG.symm.toLinearEquiv
  have hmap (x : VectorModel A) : p (Multiplicative.ofAdd x) = f (Multiplicative.ofAdd (D x)) := by
    have hv : groupHomDifferential (E := VectorModel A) (F := F) p x = mG.symm x :=
      mG.injective ((hD x).trans (mG.apply_symm_apply x).symm)
    calc
      p (Multiplicative.ofAdd x) = p (Exponential.exp (E := VectorModel A) x) :=
        congrArg p (VectorGroup.exp_eq (E := VectorModel A) x).symm
      _ = Exponential.exp (E := F) (groupHomDifferential (E := VectorModel A) (F := F) p x) :=
        Exponential.map_exp (E := VectorModel A) (F := F) p hp x
      _ = Exponential.exp (E := F) (mG.symm x) := congrArg (Exponential.exp (E := F)) hv
      _ = f (Multiplicative.ofAdd (D x)) := (hexp (mG.symm x)).symm
  let Λ := p.ker.toAddSubgroup'
  let Λ' := f.ker.toAddSubgroup'
  have hmem (x : VectorModel A) : x ∈ Λ ↔ D x ∈ Λ' := by
    change p (Multiplicative.ofAdd x) = 1 ↔ f (Multiplicative.ofAdd (D x)) = 1
    rw [hmap]
  let e : Λ ≃+ Λ' :=
    { toFun := fun x => ⟨D x, (hmem x).mp x.property⟩
      invFun := fun y => ⟨D.symm y, (hmem (D.symm y)).mpr (by simp [y.property])⟩
      left_inv := fun x => Subtype.ext (D.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (D.apply_symm_apply y)
      map_add' := fun x y => Subtype.ext (D.map_add x y) }
  have hrank : finrank ℤ Λ.toIntSubmodule = finrank ℤ Λ'.toIntSubmodule :=
    e.toIntLinearEquiv.finrank_eq
  change HasProductForm (E := F) (G := G) (finrank ℝ A) (finrank ℤ Λ.toIntSubmodule)
  have hn : finrank ℝ A = finrank ℝ F := D.finrank_eq
  rw [hn, hrank]
  exact ⟨hle, hcompact, hproduct⟩

end Vector

theorem abelianIntegration.{a, f, h} : abelianIntegrationType.{a, f, h} := by
  intro A _ _ _ hab
  let : T2Space (Multiplicative (VectorModel A)) := (VectorGroup.topology (E := VectorModel A)).1
  let : SecondCountableTopology (Multiplicative (VectorModel A)) := (VectorGroup.topology (E := VectorModel A)).2
  let : SimplyConnectedSpace (Multiplicative (VectorModel A)) := (VectorGroup.simplyConnected (E := VectorModel A)).2
  let m := vectorMarking hab
  refine ⟨VectorGroup.lieGroup, m, fun _ => rfl, simplyConnectedIntegration m, ?_, ?_⟩
  · intro Γ hd
    have hc : Γ ≤ Subgroup.center (Multiplicative (VectorModel A)) := by
      rw [Subgroup.center_eq_top]
      exact le_top
    obtain ⟨hT, hSecond, hConnected, B, charts, hM, hLie, mQ, hmQ⟩ :=
      MarkedQuotients.exists_markedQuotient m Γ hc hd
    exact ⟨latticeInSpan Γ hd, hT, hSecond, hConnected, B, charts, hM, hLie, mQ, hmQ, trivial⟩
  · intro F G _ _ _ _ _ _ _ _ _ _ _ mG
    obtain ⟨Γ, hc, hd, hT, hSecond, hConnected, B, charts, hM, hLie, mQ, hmQ, hIso⟩ :=
      MarkedQuotients.exists_iso_markedQuotient m mG
    refine ⟨Γ, hd, latticeInSpan Γ hd, ⟨hT, hSecond, hConnected, B, charts, hM, hLie,
      mQ, hmQ, hIso⟩, ?_⟩
    let := charts
    let := hLie
    let := hM
    obtain ⟨u⟩ := hIso
    let q := QuotientGroup.mk' Γ
    let p := u.val.val.toMonoidHom.comp q
    have hlocal : IsLocalDiffeomorph 𝓘(ℝ, VectorModel A) 𝓘(ℝ, B) ∞ q := hmQ.1
    have hu : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ u.val.val := u.val.property.1
    have hp : ContMDiff 𝓘(ℝ, VectorModel A) 𝓘(ℝ, F) ∞ p := hu.comp hlocal.contMDiff
    have hsurj : Function.Surjective p := u.val.val.surjective.comp (QuotientGroup.mk'_surjective Γ)
    have hker : p.ker = Γ := by
      ext x
      change u.val.val (q x) = 1 ↔ x ∈ Γ
      rw [← u.val.val.map_one, u.val.val.injective.eq_iff]
      exact QuotientGroup.eq_one_iff x
    let := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue (E := F) (G := G)
    let := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := F) (G := G)
    have hD (v : GroupLieAlgebra 𝓘(ℝ, VectorModel A) (Multiplicative (VectorModel A))) :
        mG (groupHomDifferential (E := VectorModel A) (F := F) p v) = (show A from v) := by
      let w := groupHomDifferential (E := VectorModel A) (F := B) q v
      have hchain : groupHomDifferential (E := VectorModel A) (F := F) p =
          (groupHomDifferential (E := B) (F := F) u.val.val.toMonoidHom).comp
            (groupHomDifferential (E := VectorModel A) (F := B) q) :=
        groupHomDifferential_comp q u.val.val.toMonoidHom hlocal.contMDiff hu
      calc
        mG (groupHomDifferential (E := VectorModel A) (F := F) p v) =
            mG (groupHomDifferential (E := B) (F := F) u.val.val.toMonoidHom w) :=
          congrArg (fun D => mG (D v)) hchain
        _ = mQ w := u.property w
        _ = (show A from v) := hmQ.2.2 v
    have hr := congrArg (fun Δ : Subgroup (Multiplicative (VectorModel A)) =>
      finrank ℤ Δ.toAddSubgroup'.toIntSubmodule) hker
    exact (congrArg (HasProductForm (E := F) (G := G) (finrank ℝ A)) hr).mp
      (productForm mG p hp hsurj hD)

end GeoEleven.IntegrationExamples
