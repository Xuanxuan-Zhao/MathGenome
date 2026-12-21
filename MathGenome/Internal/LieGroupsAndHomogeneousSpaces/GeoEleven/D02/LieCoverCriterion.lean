import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieCoverCriterion
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.TotallyDisconnected

open Set
open scoped ContDiff Manifold

namespace GeoEleven.D02

open Specs.GeoEleven.LieCoverCriterion

private theorem ker_discrete_of_localHomeomorph {L G : Type*}
    [Group L] [Group G] [TopologicalSpace L] [TopologicalSpace G]
    [IsTopologicalGroup L] (f : L →* G) (hf : IsLocalHomeomorph f) :
    DiscreteTopology f.ker := by
  obtain ⟨e, hone, he⟩ := hf (1 : L)
  apply discreteTopology_of_isOpen_singleton_one
  have hpre : (Subtype.val : f.ker → L) ⁻¹' e.source = {(1 : f.ker)} := by
    ext x
    change (x : L) ∈ e.source ↔ x ∈ ({1} : Set f.ker)
    rw [mem_singleton_iff]
    refine ⟨fun hx => Subtype.ext (e.injOn hx hone ?_), ?_⟩
    · change e (x : L) = e (1 : L)
      rw [← congrFun he (x : L), ← congrFun he (1 : L), f.map_one]
      exact x.property
    · rintro rfl
      exact hone
  rw [← hpre]
  exact e.open_source.preimage continuous_subtype_val

/-- A continuous local section gives an evenly covered neighborhood when the kernel
is discrete. The kernel coordinate records the translate of the section. -/
private theorem evenlyCovered_of_section {L G : Type*}
    [Group L] [Group G] [TopologicalSpace L] [TopologicalSpace G]
    [IsTopologicalGroup L] (f : L →* G) (hf : Continuous f) [DiscreteTopology f.ker]
    {U : Set G} (hU : IsOpen U) {y : G} (hy : y ∈ U)
    (s : U → L) (hs : Continuous s) (hfs : ∀ z, f (s z) = (z : G)) :
    IsEvenlyCovered f y f.ker := by
  let p : (f ⁻¹' U) → U := fun x => ⟨f x, x.property⟩
  have hp : Continuous p := (hf.comp continuous_subtype_val).subtype_mk _
  let k : (f ⁻¹' U) → f.ker := fun x =>
    ⟨x * (s (p x))⁻¹, by simp [p, hfs]⟩
  have hk : Continuous k :=
    (continuous_subtype_val.mul (hs.comp hp).inv).subtype_mk _
  let lift : U × f.ker → (f ⁻¹' U) := fun z =>
    ⟨z.2 * s z.1, by
      change f ((z.2 : L) * s z.1) ∈ U
      rw [map_mul, hfs, f.mem_ker.mp z.2.property, one_mul]
      exact z.1.property⟩
  have hp_lift (z : U × f.ker) : p (lift z) = z.1 := by
    apply Subtype.ext
    change f ((z.2 : L) * s z.1) = (z.1 : G)
    rw [map_mul, hfs, f.mem_ker.mp z.2.property, one_mul]
  refine ⟨inferInstance, U, hy, hU, hU.preimage hf, ?_⟩
  refine ⟨{
    toFun := fun x => (p x, k x)
    invFun := lift
    left_inv := fun x => Subtype.ext (inv_mul_cancel_right (x : L) (s (p x)))
    right_inv := fun z => Prod.ext (hp_lift z) (Subtype.ext ?_)
    continuous_toFun := hp.prodMk hk
    continuous_invFun :=
      ((continuous_subtype_val.comp continuous_snd).mul (hs.comp continuous_fst)).subtype_mk _
    }, fun _ => rfl⟩
  change (z.2 : L) * s z.1 * (s (p (lift z)))⁻¹ = (z.2 : L)
  rw [hp_lift, mul_inv_cancel_right]

/-- A smooth homomorphism to a connected Lie group with bijective differential at the
identity is a surjective covering local diffeomorphism. Its kernel is discrete and is
central if the source is connected. -/
theorem lieCoverCriterion : lieCoverCriterionType := by
  intro E F L G _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hdiff
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let : IsTopologicalGroup L := topologicalGroup_of_lieGroup I ∞
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have transport_bijective {y : G} (h : y = 1)
      (d : TangentSpace I (1 : L) →L[ℝ] TangentSpace J y) :
      Function.Bijective
        (Eq.rec (motive := fun y _ => TangentSpace I (1 : L) →L[ℝ] TangentSpace J y)
          d h) ↔ Function.Bijective d := by
    cases h
    rfl
  have hbij : Function.Bijective (mfderiv I J (f : L → G) 1) :=
    (transport_bijective f.map_one _).mp hdiff
  obtain ⟨hOne, _⟩ := localInverse hf hbij
  have hLocal : IsLocalDiffeomorph I J ∞ (f : L → G) := by
    intro a
    obtain ⟨l, hl⟩ := leftTranslation_isDiffeomorph (E := E) a⁻¹
    obtain ⟨r, hr⟩ := leftTranslation_isDiffeomorph (E := F) (f a)
    have hla : l a = 1 := by
      rw [congrFun hl a]
      exact inv_mul_cancel a
    have hAt : IsLocalDiffeomorphAt I J ∞ (f : L → G) (l a) := by rwa [hla]
    have h := IsLocalDiffeomorphAt.comp (K := J) (P := G) (l.isLocalDiffeomorph a) hAt
    have h' := IsLocalDiffeomorphAt.comp (K := J) (P := G) h (r.isLocalDiffeomorph ((f ∘ l) a))
    have heq : (r ∘ (f ∘ l)) = (f : L → G) := by
      funext x
      change r (f (l x)) = f x
      rw [congrFun hr _, congrFun hl x]
      change f a * f (a⁻¹ * x) = f x
      rw [← map_mul, mul_inv_cancel_left]
    exact heq ▸ h'
  have hOpen : IsOpen (f.range : Set G) := hLocal.isOpen_range
  have hSurj : Function.Surjective f := by
    apply Set.range_eq_univ.mp
    have hClopen : IsClopen (f.range : Set G) := ⟨f.range.isClosed_of_isOpen hOpen, hOpen⟩
    exact hClopen.eq_univ ⟨1, ⟨1, f.map_one⟩⟩
  let hDisc : DiscreteTopology f.ker := ker_discrete_of_localHomeomorph f
    hLocal.isLocalHomeomorph
  refine ⟨hSurj, ?_, hLocal, hDisc, ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := hSurj y
    let h := hLocal a
    have hEven := evenlyCovered_of_section f hf.continuous h.localInverse_open_source
      h.localInverse_mem_source (fun z => h.localInverse z)
      (continuousOn_iff_continuous_domRestrict.mp h.contMDiffOn_localInverse.continuousOn)
      (fun z => h.localInverse_right_inv z.property)
    exact hEven.to_isEvenlyCovered_preimage
  · intro hConn k hk
    let conj : L → f.ker := fun a =>
      ⟨a * k * a⁻¹, by simp [f.mem_ker.mp hk]⟩
    have hc : Continuous conj :=
      ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _
    apply Subgroup.mem_center_iff.mpr
    intro a
    have heq : conj a = conj 1 := PreconnectedSpace.constant hConn.toPreconnectedSpace hc
    have hval := congrArg Subtype.val heq
    change a * k * a⁻¹ = (1 : L) * k * 1⁻¹ at hval
    have hm := congrArg (fun z : L => z * a) hval
    simpa [mul_assoc] using hm

end GeoEleven.D02
