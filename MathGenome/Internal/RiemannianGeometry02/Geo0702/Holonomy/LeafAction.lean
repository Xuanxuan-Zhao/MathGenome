import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafAction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ImmersedGroup
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Holonomy.LeafAction

open Set Bundle Filter
open SmoothManifolds (differential tangent_dimension coordinateDerivationEquiv
  coordinateDerivationEquiv_isChartCoordinates)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.LieBracketData
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.OrbitData Specs.Geo0702.Holonomy.Accessible
  Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.ImmersedGroup
open Geo0702.Holonomy.Accessible (orbit_eq_of_mem)
open scoped Topology

open private smooth_pair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private openInclusion_injective from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ImmersedGroup
open private local_words_from_base continuousAt_functionWord wordsRightEquivariant
  WordsRightEquivariant from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ImmersedGroup

universe u v

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

local notation "P" => {p : FrameTotal g // True}

variable [TopologicalSpace (ULift.{u} (O r))]
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {ω : FrameConnection F C}

variable [ConnectedSpace M] in
/-- Equivariance of every flow word identifies the translated orbit. -/
theorem orbit_right_iff (X : CoordinateLiftFamily F ω) (p q : P) (a : ULift.{u} (O r)) :
    letI := F.topology
    F.bundle.action.act q a ∈ orbit X.field (F.bundle.action.act p a) ↔
      q ∈ orbit X.field p := by
  letI := F.topology
  have move (p' q' : P) (b : ULift.{u} (O r)) (hq : q' ∈ orbit X.field p') :
      F.bundle.action.act q' b ∈ orbit X.field (F.bundle.action.act p' b) := by
    obtain ⟨w, hw, hq'⟩ := hq
    obtain ⟨hd, he⟩ := wordsRightEquivariant X w p' b hw
    exact ⟨w, hd, he.trans (congrArg (fun z => F.bundle.action.act z b) hq')⟩
  refine ⟨fun h => ?_, move p q a⟩
  have h' := move _ _ a⁻¹ h
  simpa only [F.bundle.action.act_mul, mul_inv_cancel, F.bundle.action.act_one] using h'

private theorem ambient_exists_act_eq_of_same_fiber (p q : P) :
    letI := F.topology
    F.bundle.proj p = F.bundle.proj q → ∃ a : ULift.{u} (O r), F.bundle.action.act p a = q := by
  letI := F.topology
  intro h
  obtain ⟨T, _, hp⟩ := F.bundle.covers (F.bundle.proj p)
  let p' : F.bundle.proj ⁻¹' T.baseSet := ⟨p, hp⟩
  have hq : F.bundle.proj q ∈ T.baseSet := h ▸ hp
  let q' : F.bundle.proj ⁻¹' T.baseSet := ⟨q, hq⟩
  let b := (T.trivialization p').2
  let c := (T.trivialization q').2
  let a := b⁻¹ * c
  have ha : F.bundle.proj (F.bundle.action.act p a) ∈ T.baseSet :=
    (F.bundle.proj_act p a).symm ▸ hp
  let z : F.bundle.proj ⁻¹' T.baseSet := ⟨F.bundle.action.act p a, ha⟩
  have htriv : T.trivialization z = T.trivialization q' := by
    apply Prod.ext
    · exact Subtype.ext ((T.over_base z).trans
        ((F.bundle.proj_act p a).trans (h.trans (T.over_base q').symm)))
    · exact (T.equivariant p' a ha).trans (mul_inv_cancel_left b c)
  exact ⟨a, congrArg Subtype.val (T.trivialization.injective htriv)⟩

theorem ambient_right_injective (p : P) :
    letI := F.topology
    Function.Injective (F.bundle.action.act p) := by
  letI := F.topology
  intro a b hab
  obtain ⟨T, _, hp⟩ := F.bundle.covers (F.bundle.proj p)
  let z : F.bundle.proj ⁻¹' T.baseSet := ⟨p, hp⟩
  have hm (k : ULift.{u} (O r)) : F.bundle.proj (F.bundle.action.act p k) ∈ T.baseSet :=
    (F.bundle.proj_act p k).symm ▸ hp
  have he : (⟨F.bundle.action.act p a, hm a⟩ : F.bundle.proj ⁻¹' T.baseSet) =
      ⟨F.bundle.action.act p b, hm b⟩ := Subtype.ext hab
  have he' := congrArg (fun y => (T.trivialization y).2) he
  rw [T.equivariant z a (hm a), T.equivariant z b (hm b)] at he'
  exact mul_left_cancel he'

section Leaf

variable [ConnectedSpace M]
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : {_p : FrameTotal g // True})
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ {_p : FrameTotal g // True}
      F.topology _ _ X.field u₀)
    (K : FiberGroup hC X u₀ D)

theorem right_preserves_orbit (q : OrbitPoints X u₀) (k : K.subgroup) :
    letI := F.topology
    F.bundle.action.act q.val k.val ∈ orbit X.field u₀ := by
  letI := F.topology
  have hk : F.bundle.action.act u₀ k.val ∈ orbit X.field u₀ :=
    K.frame_eq k ▸ (K.fiberEquiv k).val.property
  have h := (orbit_right_iff X u₀ q.val k.val).mpr q.property
  exact Eq.mp (congrArg (fun U : Set P => F.bundle.action.act q.val k.val ∈ U)
    (orbit_eq_of_mem X.field hk)) h

/-- Right multiplication by the actual holonomy matrices, on the orbit point set. -/
def leafRightAction : RightAction K.subgroup (OrbitPoints X u₀) := by
  letI := F.topology
  exact
    { act := fun q k => ⟨F.bundle.action.act q.val k.val, right_preserves_orbit hC X u₀ D K q k⟩
      act_one := fun q => Subtype.ext (F.bundle.action.act_one q.val)
      act_mul := fun q a b => Subtype.ext (F.bundle.action.act_mul q.val a.val b.val) }

theorem leaf_fiber_torsor (q q' : OrbitPoints X u₀) :
    letI := F.topology
    F.bundle.proj q.val = F.bundle.proj q'.val →
    ∃! k : K.subgroup, (leafRightAction hC X u₀ D K).act q k = q' := by
  letI := F.topology
  intro hp
  obtain ⟨a, ha⟩ := ambient_exists_act_eq_of_same_fiber (F := F) q.val q'.val hp
  have hq' : q'.val ∈ orbit X.field (F.bundle.action.act u₀ a) :=
    ha ▸ (orbit_right_iff X u₀ q.val a).mpr q.property
  have horbit : orbit X.field (F.bundle.action.act u₀ a) = orbit X.field u₀ :=
    (orbit_eq_of_mem X.field hq').symm.trans (orbit_eq_of_mem X.field q'.property)
  have hu : F.bundle.action.act u₀ a ∈ orbit X.field u₀ :=
    horbit ▸ (show F.bundle.action.act u₀ a ∈ orbit X.field (F.bundle.action.act u₀ a) from
      ⟨[], trivial, rfl⟩)
  have hv : F.bundle.proj (F.bundle.action.act u₀ a) = u₀.val.1 :=
    (F.bundle.proj_act u₀ a).trans (F.projection u₀)
  let u : VerticalFiber X u₀ := ⟨⟨F.bundle.action.act u₀ a, hu⟩, hv⟩
  let k := K.fiberEquiv.symm u
  have hka : k.val = a := by
    apply ambient_right_injective (F := F) u₀
    rw [← K.frame_eq]
    exact congrArg (fun z : VerticalFiber X u₀ => z.val.val) (K.fiberEquiv.apply_symm_apply u)
  refine ⟨k, Subtype.ext (by change F.bundle.action.act q.val k.val = q'.val; rwa [hka]), ?_⟩
  intro b hb
  apply Subtype.ext
  apply ambient_right_injective (F := F) q.val
  exact (congrArg Subtype.val hb).trans (ha.symm.trans (congrArg (F.bundle.action.act q.val) hka.symm))


@[simp] theorem leafRightAction_apply (q : OrbitPoints X u₀) (a : K.subgroup) :
    letI := F.topology
    ((leafRightAction hC X u₀ D K).act q a).val = F.bundle.action.act q.val a.val := by
  rfl

theorem leafRightAction_proj (q : OrbitPoints X u₀) (a : K.subgroup) :
    letI := F.topology
    F.bundle.proj ((leafRightAction hC X u₀ D K).act q a).val = F.bundle.proj q.val := by
  letI := F.topology
  exact F.bundle.proj_act q.val a.val

/-- The right action is continuous in the intrinsic orbit and fibre topologies. -/
theorem leafRightAction_continuous :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    Continuous (fun z : OrbitPoints X u₀ × K.subgroup =>
      (leafRightAction hC X u₀ D K).act z.1 z.2) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  let q (a : K.subgroup) : OrbitPoints X u₀ := (K.fiberEquiv a).val
  have hq : Continuous q :=
    continuous_subtype_val.comp (continuous_iff_continuousAt.mpr
      (fun z => (K.fiber_diffeomorphism.1 z).1))
  have hwright : WordsRightEquivariant X := wordsRightEquivariant X
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  obtain ⟨w, hwc, hw⟩ := local_words_from_base D z₀.1
  let A := OrbitPoints X u₀ × K.subgroup
  let w' := w.map (fun j => (j.1, fun z : A => j.2 z.1))
  let action := leafRightAction hC X u₀ D K
  apply continuousAt_functionWord D w' (fun z : A => q z.2)
    (fun z : A => action.act z.1 z.2) z₀
  · intro j hj
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
    exact (hwc j' hj').comp continuousAt_fst
  · exact hq.continuousAt.comp continuousAt_snd
  · filter_upwards [continuousAt_fst.eventually hw] with z hz
    change admissible X.field (w'.map _) (q z.2).val ∧
      endpoint X.field (w'.map _) (q z.2).val = (action.act z.1 z.2).val
    simp only [w', List.map_map, Function.comp_def]
    change admissible X.field _ (K.fiberEquiv z.2).val.val ∧
      endpoint X.field _ (K.fiberEquiv z.2).val.val = (action.act z.1 z.2).val
    rw [K.frame_eq]
    obtain ⟨hdom, heq⟩ := hwright _ u₀ z.2.val hz.1
    exact ⟨hdom, heq.trans (congrArg (fun x => F.bundle.action.act x z.2.val) hz.2)⟩

/-- The action is smooth for any product coordinates on the immersed factors. -/
theorem leafRightAction_smooth :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ R : PrincipalProduct (c := .euclidean) D.manifold K.manifold,
      IsSmoothMap R.manifold D.manifold (fun z => (leafRightAction hC X u₀ D K).act z.1 z.2) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro R
  let A := leafRightAction hC X u₀ D K
  have himm : SmoothManifolds.MapClassData.IsImmersion D.manifold F.bundle.totalManifold
      Subtype.val := fun q =>
    (SmoothManifolds.MapClasses.smooth_tangent_invariants D.manifold F.bundle.totalManifold
      Subtype.val D.inclusion_smooth q _
      (SmoothManifolds.differential_spec D.manifold F.bundle.totalManifold
        Subtype.val D.inclusion_smooth q)).2.1.mpr (D.inclusion_tangent q).1
  have hp := SmoothManifolds.differential_product D.manifold K.manifold R.coordinates
    R.manifold R.atlas_eq
  have hf : IsSmoothMap R.manifold F.bundle.totalManifold (fun z => z.1.val) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ D.manifold.smoothStructure.property.1.1
      Prod.fst Subtype.val hp.1 D.inclusion_smooth
  have hk : IsSmoothMap R.manifold L (fun z => z.2.val) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ K.manifold.smoothStructure.property.1.1
      Prod.snd Subtype.val hp.2.1 K.immersion.1
  have hamb : IsSmoothMap R.manifold F.bundle.totalManifold
      (Subtype.val ∘ fun z => A.act z.1 z.2) :=
    smooth_comp (f := fun z : OrbitPoints X u₀ × K.subgroup => (z.1.val, z.2.val))
      (g := fun z => F.bundle.action.act z.1 z.2)
      (smooth_pair F.bundle.actionProduct _ _ hf hk) F.bundle.smooth_action
  exact SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion R.manifold
    F.bundle.totalManifold D.manifold Subtype.val (fun z => A.act z.1 z.2)
    D.inclusion_smooth himm (leafRightAction_continuous hC X u₀ D K) hamb

private theorem differential_injective_of_comp
    {A B' C' : Type u} [TopologicalSpace A] [TopologicalSpace B'] [TopologicalSpace C']
    {l₁ l₂ l₃ : ℕ} (R : SmoothManifold l₁ .euclidean A)
    (T : SmoothManifold l₂ .euclidean B') (U : SmoothManifold l₃ .euclidean C')
    (f : A → B') (g : B' → C') (k : A → C') (hk : k = g ∘ f)
    (hf : IsSmoothMap R T f) (hg : IsSmoothMap T U g) (hsm : IsSmoothMap R U k)
    (a : A) (hi : Function.Injective (differential R U k hsm a)) :
    Function.Injective (differential R T f hf a) := by
  subst k
  have h := (SmoothManifolds.differential_exists R U (g ∘ f) hsm a).unique
    (SmoothManifolds.differential_spec R U (g ∘ f) hsm a)
    (SmoothManifolds.differential_comp R T U f g hf hg a _ _
      (SmoothManifolds.differential_spec R T f hf a)
      (SmoothManifolds.differential_spec T U g hg (f a)))
  rw [h] at hi
  intro v w hvw
  exact hi (congrArg (differential T U g hg (f a)) hvw)

set_option maxHeartbeats 1800000 in
/-- The differential of a fibre orbit map is injective. A principal frame
chart recovers the subgroup inclusion. -/
theorem leaf_fiber_orbit_immersion :
    letI := F.topology
    letI := D.topology
    letI := K.topology
    ∀ q : OrbitPoints X u₀, let f := (leafRightAction hC X u₀ D K).act q
      ∃ hf : IsSmoothMap K.manifold D.manifold f,
        ∀ a, Function.Injective (differential K.manifold D.manifold f hf a) := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  intro q f
  let coords : SmoothManifolds.ProductData.ProductCoordinates
      (orbitDimension X u₀) .euclidean (orbitDimension X u₀ - n) .euclidean .euclidean :=
    (SmoothManifolds.exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let R := principalProduct D.manifold K.manifold coords
  have hpair : IsSmoothMap K.manifold R.manifold (fun a => (q, a)) :=
    smooth_pair R _ _ (SmoothManifolds.LieBrackets.constant_smooth K.manifold q)
      (SmoothManifolds.manifoldContDiff_id _ _ K.manifold.smoothStructure.property.1)
  have hf : IsSmoothMap K.manifold D.manifold f :=
    smooth_comp (f := fun a => (q, a)) (g := fun z => (leafRightAction hC X u₀ D K).act z.1 z.2)
      hpair (leafRightAction_smooth hC X u₀ D K R)
  refine ⟨hf, fun a => ?_⟩
  let j : K.subgroup → P := fun a => (f a).val
  have hj : IsSmoothMap K.manifold F.bundle.totalManifold j :=
    smooth_comp hf D.inclusion_smooth
  obtain ⟨T, hT, hq⟩ := F.bundle.covers (F.bundle.proj q.val)
  let W := F.bundle.proj ⁻¹' T.baseSet
  have hW : IsOpen W := T.isOpen_baseSet.preimage F.bundle.continuous_proj
  have hmem (a : K.subgroup) : j a ∈ W := by
    change F.bundle.proj (F.bundle.action.act q.val a.val) ∈ T.baseSet
    rwa [F.bundle.proj_act]
  let j' (a : K.subgroup) : W := ⟨j a, hmem a⟩
  have hj' : IsSmoothMap K.manifold (openManifold F.bundle.totalManifold W hW) j' :=
    smooth_to_open hW j hj hmem
  obtain ⟨R', hR', _⟩ := F.bundle.smooth_charts T hT
  let b := (T.trivialization (⟨q.val, hq⟩ : W)).2
  let f' (x : W) : ULift.{u} (O r) := b⁻¹ * (T.trivialization x).2
  have hsnd := (SmoothManifolds.differential_product
    (openManifold S T.baseSet T.isOpen_baseSet) L R'.coordinates R'.manifold R'.atlas_eq).2.1
  have hf' : IsSmoothMap (openManifold F.bundle.totalManifold W hW) L f' :=
    smooth_comp (smooth_comp hR' hsnd) (SmoothManifolds.LieBrackets.left_translation_smooth H b⁻¹)
  have he : f' ∘ j' = (Subtype.val : K.subgroup → ULift.{u} (O r)) := by
    funext a
    change b⁻¹ * (T.trivialization ⟨F.bundle.action.act q.val a.val, _⟩).2 = a.val
    have hp : F.bundle.proj (F.bundle.action.act q.val a.val) ∈ T.baseSet := hmem a
    have ht := T.equivariant (⟨q.val, hq⟩ : F.bundle.proj ⁻¹' T.baseSet) a.val hp
    change (T.trivialization ⟨F.bundle.action.act q.val a.val, hp⟩).2 = b * a.val at ht
    exact (congrArg (fun x => b⁻¹ * x) ht).trans (inv_mul_cancel_left b a.val)
  have himm : Function.Injective (differential K.manifold L Subtype.val K.immersion.1 a) :=
    (SmoothManifolds.MapClasses.smooth_tangent_invariants K.manifold L Subtype.val
      K.immersion.1 a _ (SmoothManifolds.differential_spec K.manifold L Subtype.val
        K.immersion.1 a)).2.1.mp (K.immersion.2 a)
  have hj'_inj : Function.Injective (differential K.manifold
      (openManifold F.bundle.totalManifold W hW) j' hj' a) :=
    differential_injective_of_comp K.manifold (openManifold F.bundle.totalManifold W hW)
      L j' f' Subtype.val he.symm hj' hf' K.immersion.1 a himm
  let A := openManifold F.bundle.totalManifold W hW
  let incl : W → P := Subtype.val
  have hi : IsSmoothMap A F.bundle.totalManifold incl :=
    Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion F.bundle.totalManifold ⟨W, hW⟩
  have hdi : Function.Injective (differential A F.bundle.totalManifold incl hi (j' a)) :=
    openInclusion_injective F.bundle.totalManifold ⟨W, hW⟩ (j' a)
  have h₁ := SmoothManifolds.differential_comp K.manifold A F.bundle.totalManifold
    j' incl hj' hi a _ _ (SmoothManifolds.differential_spec K.manifold A j' hj' a)
    (SmoothManifolds.differential_spec A F.bundle.totalManifold incl hi (j' a))
  have h₂ := SmoothManifolds.differential_comp K.manifold D.manifold F.bundle.totalManifold
    f Subtype.val hf D.inclusion_smooth a _ _
    (SmoothManifolds.differential_spec K.manifold D.manifold f hf a)
    (SmoothManifolds.differential_spec D.manifold F.bundle.totalManifold
      Subtype.val D.inclusion_smooth (f a))
  have h := (SmoothManifolds.differential_exists K.manifold F.bundle.totalManifold j hj a).unique h₁ h₂
  intro v w hvw
  apply hj'_inj
  apply hdi
  have h₁ := congrArg (fun d => d v) h
  have h₂ := congrArg (fun d => d w) h
  exact h₁.trans ((congrArg
    (differential D.manifold F.bundle.totalManifold Subtype.val D.inclusion_smooth (f a))
    hvw).trans h₂.symm)

end Leaf

theorem leafActionExists : Specs.Geo0702.Holonomy.LeafAction.LeafActionExists.{u,v} := by
  intro n r M _ S ι E _ _ _ B g C _ L H F ω _ hC X u₀ D K
  exact ⟨leafRightAction hC X u₀ D K, leafRightAction_apply hC X u₀ D K,
    leafRightAction_proj hC X u₀ D K, leaf_fiber_torsor hC X u₀ D K,
    leafRightAction_smooth hC X u₀ D K, leaf_fiber_orbit_immersion hC X u₀ D K⟩

theorem orbit_dimension_eq_add_fiber_dimension
    (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀)
    (hproj : Projection X u₀ D) :
    n + (orbitDimension X u₀ - n) = orbitDimension X u₀ := by
  letI := F.topology
  letI := D.topology
  obtain ⟨hs, hsurj, hd⟩ := hproj
  obtain ⟨q, _⟩ := hsurj u₀.val.1
  letI : FiniteDimensional ℝ (TangentSpace D.manifold q) := (tangent_dimension D.manifold q).1
  have hle := LinearMap.finrank_le_finrank_of_surjective (hd q)
  rw [(tangent_dimension S _).2, (tangent_dimension D.manifold q).2] at hle
  exact Nat.add_sub_of_le hle

private theorem horizontal_le_distribution (X : CoordinateLiftFamily F ω) (p : P) :
    letI := F.topology
    horizontalSpace F.bundle ω.connection p ≤ distribution X.field p := by
  letI := F.topology
  obtain ⟨i, hi⟩ := X.covers (F.bundle.proj p)
  let e := coordinateDerivationEquiv S (F.bundle.proj p) (X.charts i) (X.charts_mem i) hi
  have he := coordinateDerivationEquiv_isChartCoordinates S (F.bundle.proj p)
    (X.charts i) (X.charts_mem i) hi
  let J := (horizontalSpace F.bundle ω.connection p).subtype.comp
    (e.symm.trans (ω.horizontalLift p)).toLinearMap
  suffices hJ : LinearMap.range J ≤ distribution X.field p by
    intro w hw
    apply hJ
    refine ⟨e ((ω.horizontalLift p).symm ⟨w, hw⟩), ?_⟩
    simp [J]
  rintro w ⟨v, rfl⟩
  have hv := congrArg J ((Pi.basisFun ℝ (Fin n)).sum_repr v)
  rw [← hv, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  have hj : p ∈ ((X.field (i, j)).domain : Set P) := by
    rw [X.domain]
    exact hi
  let z : (X.field (i, j)).domain := ⟨p, hj⟩
  have hfield := Geo0702.Holonomy.OrbitData.field_mem_distribution X.field (i, j) z
  have hz : (ω.horizontalLift z.val (e.symm (Pi.single j 1))).val ∈
      distribution X.field z.val := X.lifts i j z e he ▸ hfield
  change (ω.horizontalLift p (e.symm (Pi.single j 1))).val ∈
    distribution X.field p at hz
  rw [Pi.basisFun_apply]
  exact hz

/-- Pulling back the ambient horizontal subspace along the inclusion preserves
its entire image. This uses the horizontal generators in the plaque tangent space. -/
theorem image_of_horizontal_preimage
    (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) :
    letI := F.topology
    letI := D.topology
    ∀ q : OrbitPoints X u₀,
      let j := differential D.manifold F.bundle.totalManifold Subtype.val D.inclusion_smooth q
      ((horizontalSpace F.bundle ω.connection q.val).comap j).map j =
        horizontalSpace F.bundle ω.connection q.val := by
  letI := F.topology
  letI := D.topology
  intro q j
  rw [Submodule.map_comap_eq_of_le]
  have h := horizontal_le_distribution X q.val
  have hj : j.range = distribution X.field q.val := (D.inclusion_tangent q).2
  exact hj.symm ▸ h

end Geo0702.Holonomy.LeafAction
