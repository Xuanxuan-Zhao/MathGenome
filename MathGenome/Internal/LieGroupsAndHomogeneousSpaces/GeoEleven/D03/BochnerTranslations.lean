import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.BochnerTranslations
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace GeoEleven.D03.BochnerTranslations

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar)
open MeasureTheory
open scoped ENNReal

noncomputable section

section

variable (G : Type*) (E : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E]

abbrev HaarL2 := Specs.GeoEleven.D03.BochnerTranslations.HaarL2 G E

variable [SecondCountableTopology G] [InnerProductSpace ℂ E]

abbrev continuousToL2 : C(G, E) →L[ℂ] HaarL2 G E :=
  Specs.GeoEleven.D03.BochnerTranslations.continuousToL2 G E

end

theorem continuousToL2_denseRange : Specs.GeoEleven.D03.BochnerTranslations.continuousToL2_denseRange := by
  intro G E _ _ _ _ _ _ _ _ _ _
  exact ContinuousMap.toLp_denseRange (E := E) (p := 2) (compactHaar G) ℂ (by simp)

theorem continuousToL2_injective : Specs.GeoEleven.D03.BochnerTranslations.continuousToL2_injective := by
  intro G E _ _ _ _ _ _ _ _ _ _
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (compactHaar G)

variable {G : Type*} {E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "μ" => compactHaar G

private def pullback (t : G → G) (ht : MeasurePreserving t μ μ) :
    HaarL2 G E →ₗᵢ[ℂ] HaarL2 G E :=
  Lp.compMeasurePreservingₗᵢ ℂ t ht

private theorem pullback_congr {t u : G → G} {ht : MeasurePreserving t μ μ}
    {hu : MeasurePreserving u μ μ} (h : t = u) (v : HaarL2 G E) :
    pullback t ht v = pullback u hu v := by
  subst u
  rfl

private theorem pullback_ae (t : G → G) (ht : MeasurePreserving t μ μ)
    (v : HaarL2 G E) : (pullback t ht v : G → E) =ᵐ[μ] v ∘ t :=
  Lp.coeFn_compMeasurePreserving v ht

variable [SecondCountableTopology G]

private theorem pullback_continuousToL2 (t : C(G, G)) (ht : MeasurePreserving t μ μ)
    (f : C(G, E)) :
    pullback t ht (continuousToL2 G E f) = continuousToL2 G E (f.comp t) := by
  apply Lp.ext
  exact (pullback_ae t ht _).trans
    ((ht.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f.comp t)).symm)

private theorem continuous_pullback (t : G → C(G, G)) (hcont : Continuous t)
    (ht : ∀ a, MeasurePreserving (t a) μ μ) :
    Continuous (fun p : HaarL2 G E × G => pullback (t p.2) (ht p.2) p.1) := by
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (continuousToL2_denseRange G E) ?_ ?_
  · -- On the dense range, compact-open continuity is continuity in the sup norm.
    rintro _ ⟨f, rfl⟩
    simp only [pullback_continuousToL2]
    exact (continuousToL2 G E).continuous.comp
      ((ContinuousMap.continuous_postcomp f).comp hcont)
  · intro a
    exact (pullback (E := E) (t a) (ht a)).isometry.lipschitzWith

/-- Pullback by an action in reverse composition order gives a left unitary action. -/
private def pullbackRepresentation (t : G → C(G, G)) (hcont : Continuous t)
    (ht : ∀ a, MeasurePreserving (t a) μ μ) (h_one : ⇑(t 1) = id)
    (h_mul : ∀ a b, ⇑(t (a * b)) = t b ∘ t a) : UnitaryRepresentation G (HaarL2 G E) := by
  let T (a : G) := pullback (E := E) (t a) (ht a)
  have one (v : HaarL2 G E) : T 1 v = v := by
    trans pullback id (MeasurePreserving.id μ) v
    · exact pullback_congr h_one v
    · exact Lp.compMeasurePreserving_id_apply v
  have mul (a b : G) (v : HaarL2 G E) : T (a * b) v = T a (T b v) := by
    trans pullback (t b ∘ t a) ((ht b).comp (ht a)) v
    · exact pullback_congr (h_mul a b) v
    · exact Lp.compMeasurePreserving_comp_apply v (ht b) (ht a)
  let equiv (a : G) : HaarL2 G E ≃ₗᵢ[ℂ] HaarL2 G E :=
    LinearIsometryEquiv.ofLinearIsometry (T a) (T a⁻¹).toLinearMap
      (by
        apply LinearMap.ext
        intro v
        change T a (T a⁻¹ v) = v
        rw [← mul, mul_inv_cancel, one])
      (by
        apply LinearMap.ext
        intro v
        change T a⁻¹ (T a v) = v
        rw [← mul, inv_mul_cancel, one])
  exact
    { toMonoidHom :=
        { toFun := equiv
          map_one' := LinearIsometryEquiv.ext one
          map_mul' := fun a b => LinearIsometryEquiv.ext (mul a b) }
      continuous_orbit := fun v =>
        (continuous_pullback (E := E) t hcont ht).comp (continuous_const.prodMk continuous_id) }

private def leftShift (a : G) : C(G, G) :=
  ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩

private def rightShift (b : G) : C(G, G) :=
  ⟨fun x => x * b, continuous_id.mul continuous_const⟩

omit [SecondCountableTopology G] in
private theorem leftShift_preserving (a : G) : MeasurePreserving (leftShift a) μ μ :=
  C06.HaarProbability.compactHaar_measurePreserving_mul_left G a⁻¹

omit [SecondCountableTopology G] in
private theorem rightShift_preserving (b : G) : MeasurePreserving (rightShift b) μ μ :=
  C06.HaarProbability.compactHaar_measurePreserving_mul_right G b

/-- The left regular representation on Bochner L². -/
def leftRegular : UnitaryRepresentation G (HaarL2 G E) :=
  pullbackRepresentation leftShift
    (ContinuousMap.continuous_of_continuous_uncurry _ <|
      continuous_fst.inv.mul continuous_snd)
    leftShift_preserving
    (funext fun x => by simp [leftShift])
    (fun a b => funext fun x => by simp [leftShift, mul_assoc])

/-- The right regular representation on Bochner L². -/
def rightRegular : UnitaryRepresentation G (HaarL2 G E) :=
  pullbackRepresentation rightShift
    (ContinuousMap.continuous_of_continuous_uncurry _ <|
      continuous_snd.mul continuous_fst)
    rightShift_preserving
    (funext fun x => by simp [rightShift])
    (fun a b => funext fun x => by simp [rightShift, mul_assoc])

theorem leftRegular_ae (a : G) (v : HaarL2 G E) :
    (leftRegular a v : G → E) =ᵐ[μ] fun x => v (a⁻¹ * x) :=
  pullback_ae (leftShift a) (leftShift_preserving a) v

theorem rightRegular_ae (b : G) (v : HaarL2 G E) :
    (rightRegular b v : G → E) =ᵐ[μ] fun x => v (x * b) :=
  pullback_ae (rightShift b) (rightShift_preserving b) v

theorem leftRegular_rightRegular_commute (a b : G) (v : HaarL2 G E) :
    leftRegular a (rightRegular b v) = rightRegular b (leftRegular a v) := by
  calc
    _ = pullback (rightShift b ∘ leftShift a)
          ((rightShift_preserving b).comp (leftShift_preserving a)) v :=
      (Lp.compMeasurePreserving_comp_apply v (rightShift_preserving b)
        (leftShift_preserving a)).symm
    _ = pullback (leftShift a ∘ rightShift b)
          ((leftShift_preserving a).comp (rightShift_preserving b)) v :=
      pullback_congr (funext fun x => mul_assoc a⁻¹ x b) v
    _ = _ := Lp.compMeasurePreserving_comp_apply v (leftShift_preserving a)
      (rightShift_preserving b)

theorem leftRegular_continuousToL2 (a : G) (f : C(G, E)) :
    leftRegular a (continuousToL2 G E f) =
      continuousToL2 G E (f.comp ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩) :=
  pullback_continuousToL2 (leftShift a) (leftShift_preserving a) f

theorem rightRegular_continuousToL2 (b : G) (f : C(G, E)) :
    rightRegular b (continuousToL2 G E f) =
      continuousToL2 G E (f.comp ⟨fun x => x * b, continuous_id.mul continuous_const⟩) :=
  pullback_continuousToL2 (rightShift b) (rightShift_preserving b) f

theorem regularTranslations : Specs.GeoEleven.D03.BochnerTranslations.regularTranslations := by
  intro G E _ _ _ _ _ _ _ _ _ _ _
  exact ⟨leftRegular, rightRegular, leftRegular_ae, rightRegular_ae,
    leftRegular_rightRegular_commute, leftRegular_continuousToL2, rightRegular_continuousToL2⟩

end

end GeoEleven.D03.BochnerTranslations
