import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.InjectiveDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open scoped ContDiff Manifold

namespace GeoEleven.InjectiveDifferential

open _root_.Specs.GeoEleven.InjectiveDifferential

set_option linter.overlappingInstances false in
private theorem eq_zero_of_exp_smul_eq_one
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (X : TangentSpace 𝓘(ℝ, E) (1 : G))
    (h : ∀ t : ℝ, Exponential.exp (E := E) (t • X) = 1) : X = 0 := by
  have hcurve : Exponential.gamma (E := E) X = fun _ : ℝ => (1 : G) :=
    funext fun t => (Exponential.gamma_eq_exp_smul X t).trans (h t)
  have hvelocity := (Exponential.gamma_hasInitialVelocity X).2.2.2
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Exponential.gamma (E := E) X) 0 (1 : ℝ) = X at hvelocity
  rw [hcurve, mfderiv_const] at hvelocity
  change 0 = X at hvelocity
  exact hvelocity.symm

theorem differential_eq_zero_iff_exp_mem_ker : differential_eq_zero_iff_exp_mem_kerType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ f hf X
  change groupHomDifferential (E := E) (F := F) f X = 0 ↔
    ∀ t : ℝ, f (Exponential.exp (E := E) (t • X)) = 1
  have hmap (t : ℝ) : f (Exponential.exp (E := E) (t • X)) =
      Exponential.exp (E := F) (t • groupHomDifferential (E := E) (F := F) f X) := by
    exact (Exponential.map_exp f hf (t • X)).trans
      (congrArg (Exponential.exp (E := F) (G := H)) (map_smul _ t X))
  constructor
  · intro h t
    rw [hmap, h, smul_zero, Exponential.exp_zero]
  · intro h
    exact eq_zero_of_exp_smul_eq_one _ fun t => (hmap t).symm.trans (h t)

theorem injective_mfderiv_of_injective : injective_mfderiv_of_injectiveType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ f hf hfinj g
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let A := groupHomDifferential (E := E) (F := F) f
  have hA : Function.Injective A := by
    intro X Y hXY
    apply sub_eq_zero.mp
    apply eq_zero_of_exp_smul_eq_one
    have hzero : A (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
    have hker := (differential_eq_zero_iff_exp_mem_ker (E := E) (F := F) f hf (X - Y)).mp hzero
    intro t
    exact hfinj ((MonoidHom.mem_ker.mp (hker t)).trans f.map_one.symm)
  obtain ⟨L, hL⟩ := leftTranslation_isDiffeomorph (E := E) g
  obtain ⟨R, hR⟩ := leftTranslation_isDiffeomorph (E := F) (f g)
  change (L : G → G) = (g * ·) at hL
  change (R : H → H) = (f g * ·) at hR
  have hLd : IsLocalDiffeomorph I I ∞ (g * ·) := hL ▸ L.isLocalDiffeomorph
  have hRd : IsLocalDiffeomorph J J ∞ (f g * ·) := hR ▸ R.isLocalDiffeomorph
  have hLsurj := (hLd.isInvertible_mfderiv (by simp) (1 : G)).surjective
  have hRinj := (hRd.isInvertible_mfderiv (by simp) (1 : H)).injective
  have htranslate (X : TangentSpace I (1 : G)) :
      mfderiv I J (f : G → H) g (mfderiv I I (g * ·) (1 : G) X) =
        mfderiv J J (f g * ·) (1 : H) (A X) :=
    leftInvariantExtension_related (E := E) (F := F) f hf X g
  intro u v huv
  obtain ⟨X, rfl⟩ := hLsurj u
  obtain ⟨Y, rfl⟩ := hLsurj v
  rw [htranslate, htranslate] at huv
  exact congrArg _ (hA (hRinj huv))

end GeoEleven.InjectiveDifferential
