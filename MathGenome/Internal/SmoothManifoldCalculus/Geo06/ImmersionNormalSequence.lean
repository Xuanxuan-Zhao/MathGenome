import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ImmersionNormalSequence
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalBundle
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import Batteries.Tactic.OpenPrivate

/-! Exactness of the normal sequence and its invariance under the natural
reparametrization of an embedding by its image. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Geo06.ImmersionNormalSequence

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData SmoothManifolds.ProductData
  SmoothManifolds.QuotientData
open Specs.Geo06.ImmersionNormalSequence
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue IsSmoothlyEmbeddedInclusionValue
  IsImmersionValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Bundle Set

universe u

private theorem differential_agrees
    {m n : ℕ} {a b : ModelKind} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    (T : SmoothManifold m a P) (S : SmoothManifold n b M) (i : P → M)
    (hi : IsSmoothMap T S i) (p : P)
    (L : TangentSpace T p →ₗ[ℝ] TangentSpace S (i p)) (hL : IsDifferential T S i p L) :
    L = differentialValue T S i hi p := by
  obtain ⟨_, _, unique⟩ := TangentDifferential.differential_exists T S i hi p
  exact (unique L hL).trans
    (unique _ (TangentDifferential.differential_spec T S i hi p)).symm

theorem tangent_normal_exact : tangent_normal_exactType.{u} := by
  intro m n a b P M _ _ T S i _ _ hi himm
  obtain ⟨B⟩ := ImmersionNormalBundle.exists_normal T S i hi himm
  let := B.ambientRealization.space.topology
  let := B.sourceRealization.space.topology
  let := B.pullback.space.topology
  let := normalTopology B
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p => differential_agrees T S i hi p _ (B.isDifferential p)
  · exact B.image_smooth
  · exact B.differential_smooth
  · exact B.quotient.projection_smooth
  · intro p
    refine ⟨B.injective p, ?_, ?_⟩
    · exact (@Submodule.ker_mkQ ℝ (TangentSpace S (i p)) _ _ _ (normalImage B p)).symm
    · rintro ⟨v⟩
      exact ⟨v, rfl⟩

open private transportManifold from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothBundleOperations

private theorem transport_boundaryless
    {m : ℕ} {a : ModelKind} {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    (T : SmoothManifold m a P) (h : P ≃ₜ Q) (hT : Boundaryless T) :
    Boundaryless (transportManifold T h) := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, hsource, hface⟩ := hy
  have hp : h.symm y ∈ Specs.Geo06.IntrinsicBoundary.mixedIntrinsicBoundaryValue
      (Specs.Geo06.EmbeddedSubmanifoldSlices.asMixed T.smoothStructure.val) :=
    ⟨⟨a, e⟩, ⟨e, he, rfl⟩, hsource.2, hface⟩
  rw [hT] at hp
  exact hp

/-- Equip the actual image subtype with the transported atlas. The tangent
differential of the inclusion is injective by the chain rule. -/
private theorem embedding_image_manifold
    {m n : ℕ} {a b : ModelKind} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    (T : SmoothManifold m a P) (S : SmoothManifold n b M) (i : P → M)
    (hT : Boundaryless T) (hi : IsSmoothEmbeddingValue T S i) :
    ∃ R : SmoothManifold m a (Set.range i),
      Boundaryless R ∧ IsSmoothlyEmbeddedInclusionValue R S ∧
      IsSmoothMap T R (rangeLift i) ∧
      IsSmoothMap R T (Equiv.ofInjective i hi.1.2.1).symm := by
  let e := Equiv.ofInjective i hi.1.2.1
  obtain ⟨H, hH⟩ := hi.1.2.2
  have he : H.toEquiv = e := Equiv.ext fun p => Subtype.ext (hH p)
  let h : P ≃ₜ Set.range i :=
    ⟨e, by rw [← he]; exact H.continuous, by rw [← he]; exact H.symm.continuous⟩
  let R := transportManifold T h
  obtain ⟨hf, hg⟩ := ManifoldMaps.transportAtlas_maps
    ⊤ T.smoothStructure.val h T.smoothStructure.property.1
  let d : Diffeomorph T.smoothStructure.val R.smoothStructure.val := ⟨e, hf, hg⟩
  let j : Set.range i → M := Subtype.val
  have hji : i ∘ e.symm = j :=
    funext (Equiv.apply_ofInjective_symm hi.1.2.1)
  have hj : IsSmoothMap R S j :=
    hji ▸ (ManifoldMaps.manifoldContDiff_comp ⊤ _ _ _
      T.smoothStructure.property.1.1 _ _ hg hi.2)
  have hjimm : IsImmersionValue R.smoothStructure.val S.smoothStructure.val j := by
    intro y
    obtain ⟨p, rfl⟩ := e.surjective y
    refine (ManifoldMapClasses.smooth_tangent_invariants R S j hj (e p)).2.1.mpr ?_
    obtain ⟨_, hcomp⟩ := TangentDifferential.differential_comp_eq T R S e j hf hj p
    have hinj := (ManifoldMapClasses.smooth_tangent_invariants T S i hi.2 p).2.1.mp (hi.1.1 p)
    obtain ⟨dh, hdh⟩ := TangentDifferential.differential_diffeomorph T R d p
    rw [← differential_agrees T R e hf p _ hdh] at hcomp
    intro v w hvw
    obtain ⟨v', rfl⟩ := dh.surjective v
    obtain ⟨w', rfl⟩ := dh.surjective w
    have h' : v' = w' := hinj (by
      change differentialValue T S (j ∘ e) _ p v' = differentialValue T S (j ∘ e) _ p w'
      simpa only [hcomp, LinearMap.comp_apply, LinearEquiv.coe_coe] using hvw)
    exact congrArg dh h'
  refine ⟨R, transport_boundaryless T h hT, ⟨⟨hjimm, Subtype.val_injective, ?_⟩, hj⟩, hf, hg⟩
  let J : Set.range i ≃ₜ Set.range j :=
    Topology.IsEmbedding.toHomeomorph (f := j) Topology.IsEmbedding.subtypeVal
  exact ⟨J, fun _ => rfl⟩

section BundleComparison

variable {m n r s : ℕ} {a b : ModelKind} {P M : Type u}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : SmoothManifold m a P} {S : SmoothManifold n b M}
  {ι κ : Type u} {E : P → Type u} {F : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean s) F)]

/-- The canonical projection from the pullback along a diffeomorphism
is a diffeomorphism of total spaces. -/
private theorem pullback_diffeomorph (D : SmoothVectorBundle S s κ F)
    (h : Diffeomorph T.smoothStructure.val S.smoothStructure.val)
    (PB : PullbackBundle D T h.toEquiv) :
    letI := PB.space.topology
    ∃ H : Diffeomorph PB.space.bundle.totalManifold.smoothStructure.val
        D.totalManifold.smoothStructure.val,
      ∀ q : Bundle.TotalSpace (Euclidean s) (fun p => F (h.toEquiv p)),
        H.toEquiv q = ⟨h.toEquiv q.proj, q.snd⟩ := by
  let := PB.space.topology
  let f (q : Bundle.TotalSpace (Euclidean s) (fun p => F (h.toEquiv p))) :
      Bundle.TotalSpace (Euclidean s) F := ⟨h.toEquiv q.proj, q.snd⟩
  let v (q : Bundle.TotalSpace (Euclidean s) F) : F (h.toEquiv (h.toEquiv.symm q.proj)) :=
    cast (congrArg F (h.toEquiv.apply_symm_apply q.proj).symm) q.snd
  let g (q : Bundle.TotalSpace (Euclidean s) F) :
      Bundle.TotalSpace (Euclidean s) (fun p => F (h.toEquiv p)) :=
    ⟨h.toEquiv.symm q.proj, v q⟩
  have hfg : Function.RightInverse g f := by
    intro q
    exact TotalSpace.mk_cast (h.toEquiv.apply_symm_apply q.proj).symm q.snd
  have hfinj : Function.Injective f := by
    rintro ⟨p, x⟩ ⟨q, y⟩ heq
    have hp : p = q := h.toEquiv.injective (congrArg TotalSpace.proj heq)
    subst q
    exact congrArg (TotalSpace.mk p) (TotalSpace.mk_inj.mp heq)
  have hgbase : IsSmoothMap D.totalManifold T (fun q => h.toEquiv.symm q.proj) :=
    ManifoldMaps.manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1
      _ _ D.projection_smooth h.contDiff_invFun
  have hv : IsSmoothMap D.totalManifold D.totalManifold (f ∘ g) := by
    rw [show f ∘ g = id from funext hfg]
    exact ManifoldMaps.manifoldContDiff_id ⊤ _ D.totalManifold.smoothStructure.property.1
  have hg : IsSmoothMap D.totalManifold PB.space.bundle.totalManifold g :=
    SmoothManifolds.BundleOperations.pullback_smooth_lift D PB D.totalManifold
      (fun q => h.toEquiv.symm q.proj) v hgbase hv
  exact ⟨⟨⟨f, g, fun q => hfinj (hfg (f q)), hfg⟩, PB.canonical_smooth, hg⟩, fun _ => rfl⟩

/-- A fiberwise linear equivalence with smooth total-space map over the
identity is a diffeomorphism of total spaces. -/
private theorem fiberwise_diffeomorph {G : P → Type u} [∀ p, AddCommGroup (G p)]
    [∀ p, Module ℝ (G p)] [TopologicalSpace (Bundle.TotalSpace (Euclidean s) G)]
    (B : SmoothVectorBundle T r ι E) (D : SmoothVectorBundle T s κ G)
    (e : ∀ p, E p ≃ₗ[ℝ] G p)
    (he : IsSmoothMap B.totalManifold D.totalManifold (fun q => ⟨q.proj, e q.proj q.snd⟩)) :
    ∃ L : Diffeomorph B.totalManifold.smoothStructure.val D.totalManifold.smoothStructure.val,
      ∀ q : Bundle.TotalSpace (Euclidean r) E, L.toEquiv q = ⟨q.proj, e q.proj q.snd⟩ := by
  let L : Bundle.TotalSpace (Euclidean r) E ≃ Bundle.TotalSpace (Euclidean s) G :=
    { toFun := fun q => ⟨q.proj, e q.proj q.snd⟩
      invFun := fun q => ⟨q.proj, (e q.proj).symm q.snd⟩
      left_inv := fun q => TotalSpace.mk_inj.mpr (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun q => TotalSpace.mk_inj.mpr (LinearEquiv.apply_symm_apply _ _) }
  exact ⟨⟨L, he, SmoothManifolds.MetricSplittings.inverse_smooth B D e he⟩, fun _ => rfl⟩

end BundleComparison

/-- Any two realizations of the same germ tangent bundle have smooth identity
map. We compare their maps to and from the original tangent total spaces. -/
private theorem tangent_realization_identity {n : ℕ} {b : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n b M)
    {A D : TangentBundleStructure S} (V : TangentRealization A) (W : TangentRealization D) :
    @IsSmoothMap (n + n) (n + n) (productKind n b n .euclidean) (productKind n b n .euclidean)
      _ _ V.space.topology W.space.topology
      (letI := V.space.topology; V.space.bundle.totalManifold)
      (letI := W.space.topology; W.space.bundle.totalManifold) id := by
  obtain ⟨hi, hId⟩ := TangentFunctor.map_id S
  have hTD := TangentFunctor.map_smooth S S A D id hi
  rw [hId] at hTD
  have h₁ := @ManifoldMaps.manifoldContDiff_comp _ _ _ _ _ _ _ _ _
    V.space.topology A.topology D.topology ⊤ _ _ _
    (letI := A.topology; A.manifold.smoothStructure.property.1.1) _ _ V.smooth_to_original hTD
  exact @ManifoldMaps.manifoldContDiff_comp _ _ _ _ _ _ _ _ _
    V.space.topology D.topology W.space.topology ⊤ _ _ _
    (letI := D.topology; D.manifold.smoothStructure.property.1.1) _ _ h₁ W.smooth_from_original

section NormalData

variable {m n : ℕ} {a b : ModelKind} {P M : Type u}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : SmoothManifold m a P} {S : SmoothManifold n b M} {i : P → M}

private abbrev pullbackSpace (B : NormalBundle T S i) :=
  letI := B.ambientRealization.space.topology
  B.pullback.space

private abbrev normalQuotient (B : NormalBundle T S i) :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  B.quotient

end NormalData

section NormalComparison

variable {m n : ℕ} {a b c : ModelKind} {P Q M : Type u}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace M]
  {T : SmoothManifold m a P} {R : SmoothManifold m c Q} {S : SmoothManifold n b M}
  {j : Q → M} (h : Diffeomorph T.smoothStructure.val R.smoothStructure.val)
  (B : NormalBundle T S (j ∘ h.toEquiv)) (C : NormalBundle R S j)

private theorem normal_image_eq (hj : IsSmoothMap R S j) (p : P) :
    normalImage B p = normalImage C (h.toEquiv p) := by
  obtain ⟨D, hD⟩ := TangentDifferential.differential_diffeomorph T R h p
  obtain ⟨hg, hcomp⟩ :=
    TangentDifferential.differential_comp_eq T R S h.toEquiv j h.contDiff_toFun hj p
  change LinearMap.range (B.differential p) = LinearMap.range (C.differential (h.toEquiv p))
  rw [differential_agrees T S _ hg p _ (B.isDifferential p), hcomp,
    ← differential_agrees R S j hj (h.toEquiv p) _ (C.isDifferential (h.toEquiv p)),
    ← differential_agrees T R _ h.contDiff_toFun p _ hD]
  exact LinearMap.range_comp_of_range_eq_top _ D.range

/-- The map of ambient pullbacks sends a tangent vector to itself over the
corresponding point of the image. -/
private theorem ambient_pullback_change :
    letI := (pullbackSpace B).topology
    letI := (pullbackSpace C).topology
    IsSmoothMap (pullbackSpace B).bundle.totalManifold (pullbackSpace C).bundle.totalManifold
      (fun q => ⟨h.toEquiv q.proj, q.snd⟩) := by
  let := (pullbackSpace B).topology
  let := (pullbackSpace C).topology
  have hbase := ManifoldMaps.manifoldContDiff_comp ⊤ _ _ _ T.smoothStructure.property.1.1
    _ _ (pullbackSpace B).bundle.projection_smooth h.contDiff_toFun
  have hambient := @ManifoldMaps.manifoldContDiff_comp _ _ _ _ _ _ _ _ _
    (pullbackSpace B).topology B.ambientRealization.space.topology C.ambientRealization.space.topology
    ⊤ _ _ _ (letI := B.ambientRealization.space.topology
      B.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1) _ _
    (letI := B.ambientRealization.space.topology; B.pullback.canonical_smooth)
    (tangent_realization_identity S B.ambientRealization C.ambientRealization)
  let := C.ambientRealization.space.topology
  exact SmoothManifolds.BundleOperations.pullback_smooth_lift C.ambientRealization.space.bundle
    C.pullback (pullbackSpace B).bundle.totalManifold
    (fun q => h.toEquiv q.proj) (fun q => q.snd) hbase hambient

private theorem normal_quotient_change
    (e : ∀ p, NormalFiber B p ≃ₗ[ℝ] NormalFiber C (h.toEquiv p))
    (he : ∀ p v, e p (normalProjection B p v) = normalProjection C (h.toEquiv p) v) :
    letI := normalTopology B
    letI := normalTopology C
    ∃ D : Diffeomorph (normalManifold B).smoothStructure.val
        (normalManifold C).smoothStructure.val,
      ∀ q : NormalTotal B, D.toEquiv q = (⟨h.toEquiv q.proj, e q.proj q.snd⟩ : NormalTotal C) := by
  let := (pullbackSpace B).topology
  let := (pullbackSpace C).topology
  let := normalTopology B
  let := normalTopology C
  let QB := (normalQuotient B).bundle
  let QC := (normalQuotient C).bundle
  obtain ⟨K⟩ := SmoothBundleOperations.exists_pullback QC T h.toEquiv h.contDiff_toFun
  let := K.space.topology
  have hamb := ambient_pullback_change h B C
  have hprojected : IsSmoothMap (pullbackSpace B).bundle.totalManifold (normalManifold C)
      (fun q => (⟨h.toEquiv q.proj, normalProjection C (h.toEquiv q.proj) q.snd⟩ :
        NormalTotal C)) :=
    ManifoldMaps.manifoldContDiff_comp ⊤ _ _ _
      (pullbackSpace C).bundle.totalManifold.smoothStructure.property.1.1 _ _
      hamb (normalQuotient C).projection_smooth
  have hlift := SmoothManifolds.BundleOperations.pullback_smooth_lift QC K
    (pullbackSpace B).bundle.totalManifold Bundle.TotalSpace.proj
    (fun q => e q.proj (normalProjection B q.proj q.snd))
    (pullbackSpace B).bundle.projection_smooth
    (by simpa only [he] using hprojected)
  have hquot := (normalQuotient B).descent_smooth K.space.bundle
    (fun p => (e p).toLinearMap) hlift
  obtain ⟨G, hG⟩ := fiberwise_diffeomorph QB K.space.bundle e hquot
  obtain ⟨J, hJ⟩ := pullback_diffeomorph QC h K
  have hforward := ManifoldMaps.manifoldContDiff_comp ⊤ _ _ _
    K.space.bundle.totalManifold.smoothStructure.property.1.1 _ _ G.contDiff_toFun J.contDiff_toFun
  have hback := ManifoldMaps.manifoldContDiff_comp ⊤ _ _ _
    K.space.bundle.totalManifold.smoothStructure.property.1.1 _ _ J.contDiff_invFun G.contDiff_invFun
  refine ⟨⟨G.toEquiv.trans J.toEquiv, hforward, hback⟩, fun q => ?_⟩
  change J.toEquiv (G.toEquiv q) = _
  rw [hG, hJ]

end NormalComparison

set_option maxHeartbeats 1200000 in
theorem embedded_image_normal : embedded_image_normalType.{u} := by
  intro m n a b P M _ _ T S i hT _ hi B
  obtain ⟨R, hR, hj, hd, hdInv⟩ := embedding_image_manifold T S i hT hi
  let h : Diffeomorph T.smoothStructure.val R.smoothStructure.val :=
    ⟨Equiv.ofInjective i hi.1.2.1, hd, hdInv⟩
  obtain ⟨C⟩ := ImmersionNormalBundle.exists_normal R S Subtype.val hj.2 hj.1.1
  have hImage (p : P) : normalImage B p = normalImage C (rangeLift i p) :=
    normal_image_eq (j := (Subtype.val : Set.range i → M)) h B C hj.2 p
  let e (p : P) :=
    @Submodule.quotEquivOfEq ℝ (TangentSpace S (i p)) _ _ _
      (normalImage B p) (normalImage C (rangeLift i p)) (hImage p)
  have he (p : P) (v : TangentSpace S (i p)) :
      e p (normalProjection B p v) = normalProjection C (rangeLift i p) v :=
    rfl
  refine ⟨R, hR, hj, ⟨h, fun _ => rfl⟩, C, e, he, ?_⟩
  exact normal_quotient_change (j := (Subtype.val : Set.range i → M)) h B C e he

end Geo06.ImmersionNormalSequence
