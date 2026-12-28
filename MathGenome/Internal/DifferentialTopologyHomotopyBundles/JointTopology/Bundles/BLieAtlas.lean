import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLieAtlas
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.GenomeGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeFields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor

open scoped Manifold ContDiff
open GeoEleven SmoothManifolds SmoothManifolds.LieBrackets

namespace JointTopology.Bundles.BLieAtlas

universe e f g h
theorem fromGenome : Contracts.fromGenomeType.{e,g} := GenomeGroup.fromGenome
theorem toGenome : Contracts.toGenomeType.{e,g} := GenomeGroup.toGenome
theorem operations : Contracts.operationsType.{e,g} := GenomeGroup.operations
theorem smoothHom : Contracts.smoothHomType.{e,f,g,h} := GenomeGroup.smoothHom
theorem fibers : Contracts.fibersType.{e,g} := GenomeTangent.fiberComparison
theorem naturality : Contracts.naturalityType.{e,f,g} := GenomeTangent.naturality
theorem lieHom : Contracts.lieHomType.{e,f,g,h} := exists_lieHomDifferential

theorem translations : Contracts.translationsType := by
  intro E G _ _ _ _ _ _ _ n a S hS g
  have l : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => g * x) := contMDiff_mul_left
  have r : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => x * g) := contMDiff_mul_right
  exact ⟨(GenomeAtlas.smoothMaps hS hS _).1.mp l,
    (GenomeAtlas.smoothMaps hS hS _).1.mp r, l, r⟩

private theorem transport_apply {H : Type*} {V : H → Type*} {W : H → Type*}
    {U : Type*} [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [∀ y, TopologicalSpace (V y)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    (K : ∀ y, V y → W y) {p q : H} (hp : p = q) (D : U →L[ℝ] V p) (v : U) :
    Eq.rec (motive := fun y _ => W y) (K p (D v)) hp =
      K q ((Eq.rec (motive := fun y _ => U →L[ℝ] V y) D hp) v) := by
  cases hp
  rfl

theorem homDifferential : Contracts.homDifferentialType := by
  intro E F G H _ _ _ _ _ _ _ _ _ _ _ _ n m a b S T hS hT L K hL hK f hf
  obtain ⟨D,hD⟩ := (differential_exists S T f hf 1).exists
  refine ⟨D,hD,fun v => ?_⟩
  have hs := (GenomeGroup.smoothHom hS hT f).mpr hf
  rw [GenomeTangent.naturality a b S T hS hT L K hL hK f hs 1 D hD v]
  exact transport_apply (V := fun y : H => TangentSpace 𝓘(ℝ, F) y)
    (W := TangentData.TangentSpace T) (fun y => K y) f.map_one
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f 1) v

set_option maxHeartbeats 800000 in
theorem bracket : Contracts.bracketType := by
  intro E G _ _ _ _ _ _ _ _ _ _ n a S hS A L hL v w
  let B := Classical.choice (TangentBundle.exists_bundle S)
  let e := Classical.choose (leftInvariant_correspondence S B A)
  have he := Classical.choose_spec (leftInvariant_correspondence S B A)
  let b := Classical.choose (bracket_exists S B).exists
  have hb := Classical.choose_spec (bracket_exists S B).exists
  let I := 𝓘(ℝ, E)
  let X (u : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
    mfderiv I I (fun x => g * x) (1 : G) u
  have hx (u : GroupLieAlgebra I G) (g : G) :
      (e (L 1 u)).val.val g = L g (X u g) := by
    obtain ⟨D,hD⟩ := (differential_exists S S (fun x => g * x)
      (left_translation_smooth A g) 1).exists
    have eq := he.2 (L 1 u) g D hD
    have hs : ContMDiff I I ∞ (fun x => g * x) := contMDiff_mul_left
    rw [GenomeTangent.naturality a a S S hS hS L L hL hL _ hs 1 D hD u] at eq
    have h := congrArg (fun z : TangentBundleData.TotalSpace S => (L z.1).symm z.2 : _ → E) eq
    apply (L g).symm.injective
    exact h.trans (((L (g * 1)).symm_apply_apply _).trans ((L g).symm_apply_apply (X u g)).symm)
  exact GenomeFields.globalBracketComparison a hS B L hL b hb (X v) (X w)
    (leftInvariantExtension (E := E) v).1 (leftInvariantExtension (E := E) w).1
    (e (L 1 v)).val (e (L 1 w)).val (hx v) (hx w) 1

end JointTopology.Bundles.BLieAtlas
