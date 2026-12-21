import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FrobeniusHom
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ContinuousFiniteTypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.InductionFunctor

namespace GeoEleven.D03.FrobeniusHom

open AN06.Groups (UnitaryRepresentation)
open MeasureTheory BochnerTranslations
open Specs.GeoEleven.D03.ComplexActions
open Specs.GeoEleven.D03.InducedModel
open Specs.GeoEleven.D03.FrobeniusHom

noncomputable section

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {H : Subgroup G} {σ : UnitaryRepresentation H W}
  {ρ : UnitaryRepresentation G (inducedSubspace H σ)}
  (π : UnitaryRepresentation G V)

private theorem induced_coe (hρ : IsInducedLeft ρ) (a : G) (f : inducedSubspace H σ) :
    (ρ a f).val = leftRegular a f.val :=
  Lp.ext ((hρ a f).trans (leftRegular_ae a f.val).symm)

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℂ V] in
private theorem action_mul (a b : G) (v : V) : π (a * b) v = π a (π b v) := by
  rw [map_mul]
  rfl

omit [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem coefficient_mem (A : ResHom π σ) (v : V) :
    orbitCoefficient π A v ∈ continuousInducedSubspace H σ := by
  intro h g
  change A (π (g * (h : G))⁻¹ v) = σ h⁻¹ (A (π g⁻¹ v))
  rw [mul_inv_rev, action_mul]
  exact Representation.IntertwiningMap.isIntertwining _ _ A h⁻¹ _

private def coefficientLinear (A : ResHom π σ) : V →ₗ[ℂ] C(G, W) where
  toFun := orbitCoefficient π A
  map_add' x y := by
    ext g
    change A (π g⁻¹ (x + y)) = A (π g⁻¹ x) + A (π g⁻¹ y)
    rw [map_add, map_add]
  map_smul' c x := by
    ext g
    change A (π g⁻¹ (c • x)) = c • A (π g⁻¹ x)
    rw [map_smul, map_smul]

/-- Send a subgroup morphism to the induced morphism given by its orbit coefficients. -/
private def fromSubgroup (hρ : IsInducedLeft ρ) :
    ResHom π σ →ₗ[ℂ] IndHom π ρ where
  toFun A :=
    let L := ((continuousToL2 G W).toLinearMap.comp (coefficientLinear π A)).codRestrict
      (inducedSubspace H σ)
      (fun v => (continuousToL2_mem_inducedSubspace σ _).2 (coefficient_mem π A v))
    L.intertwiningMap_of_isIntertwiningMap _ _ (fun a v => by
      apply Subtype.ext
      change continuousToL2 G W (orbitCoefficient π A (π a v)) =
        (ρ a (L v)).val
      rw [induced_coe hρ]
      change continuousToL2 G W (orbitCoefficient π A (π a v)) =
        leftRegular a (continuousToL2 G W (orbitCoefficient π A v))
      rw [leftRegular_continuousToL2]
      congr 1
      ext g
      change A (π g⁻¹ (π a v)) = A (π (a⁻¹ * g)⁻¹ v)
      rw [mul_inv_rev, inv_inv, action_mul])
  map_add' A B := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change continuousToL2 G W (orbitCoefficient π (A + B) v) =
      continuousToL2 G W (orbitCoefficient π A v) + continuousToL2 G W (orbitCoefficient π B v)
    rw [← map_add]
    rfl
  map_smul' c A := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change continuousToL2 G W (orbitCoefficient π (c • A) v) =
      c • continuousToL2 G W (orbitCoefficient π A v)
    rw [← map_smul]
    rfl

private theorem fromSubgroup_apply (hρ : IsInducedLeft ρ) (A : ResHom π σ) (v : V) :
    ((fromSubgroup π hρ A) v).val = continuousToL2 G W (orbitCoefficient π A v) := rfl

omit [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem coefficient_at_one (A : ResHom π σ) (v : V) :
    orbitCoefficient π A v 1 = A v := by
  change A (π (1 : G)⁻¹ v) = A v
  simp

private theorem fromSubgroup_injective (hρ : IsInducedLeft ρ) :
    Function.Injective (fromSubgroup π hρ) := by
  intro A B hab
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hc := congrArg (fun T : IndHom π ρ => (T v).val) hab
  rw [fromSubgroup_apply, fromSubgroup_apply] at hc
  have hf := continuousToL2_injective G W hc
  change A v = B v
  simpa only [coefficient_at_one] using congrArg (fun f : C(G, W) => f 1) hf

variable [FiniteDimensional ℂ W]

private theorem fromSubgroup_surjective (hH : IsClosed (H : Set G)) (hρ : IsInducedLeft ρ) :
    Function.Surjective (fromSubgroup π hρ) := by
  intro T
  have hT (a : G) (v : V) : (T (π a v)).val = leftRegular a (T v).val := by
    have h : T (π a v) = ρ a (T v) :=
      Representation.IntertwiningMap.isIntertwining _ _ T a v
    rw [h, induced_coe hρ]
  obtain ⟨F, ⟨hF, hleft, hright⟩, _⟩ :=
    ContinuousFiniteTypes.existsUnique_continuousLift hH σ π leftRegular
      leftRegular_continuousToL2 T.toLinearMap hT
  let eval : V →ₗ[ℂ] W :=
    { toFun := fun v => F v 1
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c v => by rw [map_smul]; rfl }
  let A : ResHom π σ := eval.intertwiningMap_of_isIntertwiningMap _ _ (fun h v => by
    change F (π (h : G) v) 1 = σ h (F v 1)
    rw [hleft, mul_one]
    simpa using hright h⁻¹ v 1)
  refine ⟨A, Representation.IntertwiningMap.ext (LinearMap.ext fun v => Subtype.ext ?_)⟩
  change ((fromSubgroup π hρ A) v).val = (T.toLinearMap v).val
  rw [fromSubgroup_apply, ← hF v]
  congr 1
  ext g
  change F (π g⁻¹ v) 1 = F v g
  rw [hleft, inv_inv, mul_one]

theorem frobeniusReciprocity : Specs.GeoEleven.D03.FrobeniusHom.frobeniusReciprocityProp := by
  intro G V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ H π σ hH ρ hρ
  let e := (LinearEquiv.ofBijective (fromSubgroup π hρ)
    ⟨fromSubgroup_injective π hρ, fromSubgroup_surjective π hH hρ⟩).symm
  have hinv (A : ResHom π σ) (v : V) :
      ((e.symm A) v).val = continuousToL2 G W (orbitCoefficient π A v) :=
    fromSubgroup_apply π hρ A v
  refine ⟨e, ?_, hinv, ?_⟩
  · intro T v f hf
    have hc := hinv (e T) v
    rw [e.symm_apply_apply] at hc
    have heq := continuousToL2_injective G W (hc.symm.trans hf.symm)
    simpa only [coefficient_at_one] using congrArg (fun k : C(G, W) => k 1) heq
  · intro A
    exact ⟨homEquivBounded _ _ (e.symm A), fun _ => rfl⟩

theorem precomposition : Specs.GeoEleven.D03.FrobeniusHom.precompositionProp := by
  intro G V U W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H σ π₀ π ρ e₀ e he₀ he d T
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro u
  have h := he.2.1 (e T) (d u)
  rw [e.symm_apply_apply] at h
  change e₀ (T.comp d) u = e T (d u)
  rw [he₀.1 (T.comp d) u _ h.symm, coefficient_at_one]

theorem postcomposition : Specs.GeoEleven.D03.FrobeniusHom.postcompositionProp := by
  intro G V W Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H σ τ π ρ ρ' e e' hρ hρ' he he' b T
  let T' : IndHom π ρ' :=
    ((inductionMap b).toLinearMap.comp T.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
      (fun g v => by
        change inductionMap b (T (π g v)) = ρ' g (inductionMap b (T v))
        have h : T (π g v) = ρ g (T v) :=
          Representation.IntertwiningMap.isIntertwining _ _ T g v
        rw [h]
        exact inductionMap_intertwines ρ ρ' hρ hρ' b g (T v))
  refine ⟨T', fun _ => rfl, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h := he.2.1 (e T) v
  rw [e.symm_apply_apply] at h
  let f := orbitCoefficient π (e T) v
  have h' := inductionMap_continuous b (T v) f h.symm
  change e' T' v = b (e T v)
  rw [he'.1 T' v _ h']
  change b (orbitCoefficient π (e T) v 1) = _
  rw [coefficient_at_one]

/-- The natural equivalence for the canonical induced left action. -/
theorem canonicalReciprocity (hH : IsClosed (H : Set G)) :
    ∃ e : ReciprocityEquiv π (inducedLeft σ), IsReciprocity e :=
  frobeniusReciprocity π σ hH (inducedLeft σ) (inducedLeft_ae σ)

end
end GeoEleven.D03.FrobeniusHom
