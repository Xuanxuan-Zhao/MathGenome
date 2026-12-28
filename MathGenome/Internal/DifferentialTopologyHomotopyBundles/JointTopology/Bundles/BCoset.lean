import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCoset
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLieAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.CosetPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SubmersionSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeAtlas

open scoped Manifold ContDiff
open SmoothManifolds.ModelData GeoEleven
open Specs.Geo0702.Core.Principal

namespace JointTopology.Bundles.BCoset
universe u

private noncomputable def restrictChart {G X H : Type u} [Group H]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace H]
    (π : G → X) (A : RightAction H G) (U : Set X) (ho : IsOpen U)
    (e : OpenPartialHomeomorph G (X × H))
    (hs : e.source = π ⁻¹' U) (ht : e.target = U ×ˢ Set.univ)
    (hb : ∀ p ∈ e.source, (e p).1 = π p)
    (he : ∀ p ∈ e.source, ∀ h, e (A.act p h) = ((e p).1, (e p).2 * h)) :
    PrincipalChart π A := by
  have src (p : π ⁻¹' U) : p.val ∈ e.source := hs.symm ▸ p.property
  let pair (z : U × H) : X × H := (z.1.val, z.2)
  have tgt (z : U × H) : pair z ∈ e.target := by
    rw [ht]
    exact ⟨z.1.property, trivial⟩
  have forward := e.continuousOn.comp_continuous continuous_subtype_val src
  have back := e.symm.continuousOn.comp_continuous
    (show Continuous pair from (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) tgt
  let t : (π ⁻¹' U) ≃ₜ (U × H) :=
    { toFun := fun p => (⟨(e p.val).1, by rw [hb _ (src p)]; exact p.property⟩, (e p.val).2)
      invFun := fun z => ⟨e.symm (pair z), by rw [← hs]; exact e.map_target (tgt z)⟩
      left_inv := fun p => Subtype.ext (e.left_inv (src p))
      right_inv := fun z => Prod.ext (Subtype.ext (congrArg Prod.fst (e.right_inv (tgt z))))
        (congrArg (fun w : X × H => w.2) (e.right_inv (tgt z)))
      continuous_toFun := (forward.fst.subtype_mk (fun p => by change (e p.val).1 ∈ U; rw [hb _ (src p)]; exact p.property)).prodMk forward.snd
      continuous_invFun := back.subtype_mk (fun z => by rw [← hs]; exact e.map_target (tgt z)) }
  exact ⟨U, ho, t, fun p => hb _ (src p),
    fun p h _ => congrArg Prod.snd (he _ (src p) h)⟩

theorem cosetBundle : cosetBundleType.{u} := by
  intro n G _ _ S L H hH
  let E := Euclidean n
  obtain ⟨hT, hC, c, m, l, hc, _⟩ :=
    BLieAtlas.fromGenome (ContinuousLinearEquiv.refl ℝ E) S L
  obtain ⟨qT, qC, A, B, cH, d, mH, lH, _, mq, sub, principal, _, left, _⟩ :=
    cosetPrincipalBundle (E := E) H hH
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let π : G → G ⧸ H := QuotientGroup.mk
  obtain ⟨smooth, surj, act, over, cover⟩ := principal
  let R : RightAction H G :=
    ⟨fun g h => g * h.val, fun g => mul_one g, fun g h k => mul_assoc g h.val k.val⟩
  refine ⟨qT, qC, ?_, ?_⟩
  · have : IsTopologicalGroup G := {
      continuous_mul := continuous_iff_continuousAt.mpr fun z => (L.multiplication_smooth z).1
      continuous_inv := continuous_iff_continuousAt.mpr fun z => (L.inversion_smooth z).1 }
    refine ⟨⟨inferInstance, π, smooth.continuous, R, ?_, over, Set.univ, ?_⟩, rfl,
      fun _ _ => rfl⟩
    · exact continuous_fst.mul (continuous_subtype_val.comp continuous_snd)
    · intro x
      obtain ⟨t, hx⟩ := cover x
      exact ⟨restrictChart π R t.baseSet t.baseSet.isOpen t.chart t.source_eq
        t.target_eq t.over_base t.equivariant, trivial, hx⟩
  · obtain ⟨a⟩ := GenomeAtlas.coordinates B
    obtain ⟨Q, hQ⟩ := GenomeAtlas.toGenome (M := G ⧸ H) a
    refine ⟨B, c, d, a, Q, m, hc, mq, hQ, sub, left.contMDiff_smul, ?_⟩
    intro x
    obtain ⟨g, rfl⟩ := surj x
    obtain ⟨U, s, ho, hg, hs, _, sec⟩ := submersionLocalSection sub g
    exact ⟨U, s, ho, hg, hs.continuousOn, hs, sec⟩

end JointTopology.Bundles.BCoset
