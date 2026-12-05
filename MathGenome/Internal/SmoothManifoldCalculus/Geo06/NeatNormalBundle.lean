import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.NeatNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryVelocityCones
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothOrthogonalSplitting
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Boundary inclusions and their normal bundles for D02.07. -/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Geo06.NeatNormalBundle

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.BundleData SmoothManifolds.QuotientData
  SmoothManifolds.MetricSplittingData SmoothManifolds.ConstantRankData Bundle
open Specs.Geo06.NeatNormalBundle
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set Filter Topology
open scoped Topology

universe u

open private uniform_transition_germ faceChart_inclusion contDiff_dropLast compose_germs
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
open private inclusion_image_in_face_chart from MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryVelocityCones
open private smooth_pullback_lift from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalBundle
open private manifoldContDiffAt_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
private theorem boundary_point_false {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M}
    (h : intrinsicBoundary S = ∅) (p : intrinsicBoundary S) : False :=
  (show p.val ∈ (∅ : Set M) from h ▸ p.property)

theorem exists_induced_boundary : exists_induced_boundaryType.{u} := by
  intro n a M _ S
  cases n with
  | zero =>
    have : IsEmpty (intrinsicBoundary S) := ⟨boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_zero S)⟩
    let : T2Space M := S.topologicalManifold.hausdorff
    let : SecondCountableTopology M := S.topologicalManifold.secondCountable
    have hA : IsContDiffAtlas (⊤ : ℕ∞)
        (∅ : Set (ModelChart 0 .euclidean (intrinsicBoundary S))) :=
      ⟨fun p => isEmptyElim p, fun _ hc => False.elim hc⟩
    let B : SmoothManifold 0 .euclidean (intrinsicBoundary S) :=
      ⟨⟨inferInstance, inferInstance, ∅, hA.1⟩,
        ⟨_, Geo06.SmoothAtlases.maximalExtension_isMaximal hA⟩⟩
    exact ⟨B, rfl, rfl, fun p => isEmptyElim p⟩
  | succ n =>
    obtain ⟨B, hA, hmax, _, hs, _⟩ := Geo06.IntrinsicBoundary.exists_boundary_smoothManifold S
    exact ⟨B, hA, hmax, hs⟩

private theorem boundary_differential_injective
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : InducedBoundary S) (p : intrinsicBoundary S) :
    Function.Injective (differentialValue B.manifold S Subtype.val B.smooth p) := by
  cases n with
  | zero =>
    exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_zero S) p).elim
  | succ n =>
    cases a with
    | euclidean =>
      exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S) p).elim
    | halfSpace =>
      obtain ⟨_, _, _, _, hinj, _⟩ :=
        inclusion_image_in_face_chart S B.manifold ⟨B.atlas, B.maximal⟩ B.smooth p
      exact hinj

section BoundaryEmbedding

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (BS : InducedBoundary S) (BT : InducedBoundary T)
  (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)

private theorem boundary_topologicalEmbedding : IsEmbedding (boundaryInclusion h) :=
  (IsEmbedding.of_comp_iff (g := (Subtype.val : intrinsicBoundary T → M))
    IsEmbedding.subtypeVal).mp (show IsEmbedding
      ((Subtype.val : s → M) ∘ (Subtype.val : intrinsicBoundary S → s)) from
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

private theorem boundary_smooth (hi : IsSmoothMap S T Subtype.val) :
    IsSmoothMap BS.manifold BT.manifold (boundaryInclusion h) := by
  intro p
  cases m with
  | zero =>
    exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_zero S) p).elim
  | succ m =>
    cases n with
    | zero =>
      exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_zero T)
        (boundaryInclusion h p)).elim
    | succ n =>
      cases a with
      | euclidean =>
        exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S) p).elim
      | halfSpace =>
        refine ⟨(boundary_topologicalEmbedding h).continuous.continuousAt, ?_⟩
        intro e he d hd hep hdp
        obtain ⟨e₀, he₀, hpe₀⟩ := BS.manifold.topologicalManifold.covers p
        obtain ⟨d₀, hd₀, hpd₀⟩ := BT.manifold.topologicalManifold.covers (boundaryInclusion h p)
        rw [BS.atlas] at he₀
        rw [BT.atlas] at hd₀
        rw [BS.maximal] at he
        rw [BT.maximal] at hd
        have hfirst := uniform_transition_germ (he e₀ he₀) hep hpe₀
        have hlast := uniform_transition_germ
          (SmoothAtlases.contDiffCompatible_symm (hd d₀ hd₀)) hpd₀ hdp
        obtain ⟨_, c, hc, hsource, _, hcoords⟩ := he₀
        obtain ⟨_, c', hc', hsource', _, hcoords'⟩ := hd₀
        have hpc : p.val ∈ c.source := by simpa only [hsource, mem_preimage] using hpe₀
        have hpc' : p.val.val ∈ c'.source := by
          simpa only [hsource', mem_preimage] using hpd₀
        have hins := faceChart_inclusion
          (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hc) hsource hcoords hpe₀
        obtain ⟨U, hU, hpU, F, hF, hFcoord⟩ := (hi p.val).2 c hc c' hc' hpc hpc'
        have hmid : LocalCoordinateExtension (⊤ : ℕ∞)
            (fun q : intrinsicBoundary S => (c q.val).val)
            (fun q => (c' q.val.val).val) p :=
          ⟨U, hU, hpU, F, hF, hFcoord.comp_tendsto continuous_subtype_val.continuousAt⟩
        have hGcoord : (fun q : intrinsicBoundary T => Fin.init (c' q.val).val) =ᶠ[𝓝 (boundaryInclusion h p)]
            (fun q => (d₀ q).val) := by
          filter_upwards [d₀.open_source.mem_nhds hpd₀] with q hq
          exact (funext (hcoords' q hq)).symm
        have hproj : LocalCoordinateExtension (⊤ : ℕ∞)
            (fun q : intrinsicBoundary S => (c' q.val.val).val)
            (fun q => (d₀ (boundaryInclusion h q)).val) p :=
          ⟨univ, isOpen_univ, mem_univ _, Fin.init, contDiff_dropLast.contDiffOn, hGcoord.comp_tendsto
            (boundary_topologicalEmbedding h).continuous.continuousAt⟩
        obtain ⟨W, hW, hpW, H, hH, hHcoord⟩ := hlast
        have hchange : LocalCoordinateExtension (⊤ : ℕ∞)
            (fun q : intrinsicBoundary S => (d₀ (boundaryInclusion h q)).val)
            (fun q => (d (boundaryInclusion h q)).val) p :=
          ⟨W, hW, hpW, H, hH, hHcoord.comp_tendsto
            (boundary_topologicalEmbedding h).continuous.continuousAt⟩
        exact compose_germs (compose_germs (compose_germs (compose_germs hfirst hins) hmid)
          hproj) hchange

private theorem differential_square (hi : IsSmoothMap S T Subtype.val)
    (hiB : IsSmoothMap BS.manifold BT.manifold (boundaryInclusion h))
    (p : intrinsicBoundary S) :
    (ambientBoundaryDifferential BT h p).comp
      (differentialValue BS.manifold BT.manifold (boundaryInclusion h) hiB p) =
    (differentialValue S T Subtype.val hi p.val).comp
      (differentialValue BS.manifold S Subtype.val BS.smooth p) := by
  obtain ⟨_, h₁⟩ := TangentDifferential.differential_comp_eq BS.manifold BT.manifold T
    (boundaryInclusion h) Subtype.val hiB BT.smooth p
  obtain ⟨_, h₂⟩ := TangentDifferential.differential_comp_eq BS.manifold S T
    Subtype.val Subtype.val BS.smooth hi p
  exact h₁.symm.trans h₂

end BoundaryEmbedding

theorem boundary_embedding : boundary_embeddingType.{u} := by
  intro m n a b M _ s S T BS BT h hi
  have hiB := boundary_smooth BS BT h hi.2
  have htop := boundary_topologicalEmbedding h
  refine ⟨⟨?_, htop.injective, ⟨htop.toHomeomorph, fun _ => rfl⟩⟩, hiB⟩
  intro p
  apply (ManifoldMapClasses.smooth_tangent_invariants
    BS.manifold BT.manifold (boundaryInclusion h) hiB p).2.1.mpr
  have hinj := (ManifoldMapClasses.smooth_tangent_invariants
    S T Subtype.val hi.2 p.val).2.1.mp (hi.1.1 p.val)
  intro v w hvw
  apply boundary_differential_injective S BS p
  apply hinj
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← differential_square BS BT h hi.2 hiB p]
  exact congrArg (ambientBoundaryDifferential BT h p) hvw


open Module

private theorem quotient_equiv
    {V W : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (K : Submodule ℝ V) (L : Submodule ℝ W) (j : V →ₗ[ℝ] W)
    (hmap : K ≤ L.comap j) (hsup : L ⊔ j.range = ⊤)
    (hdim : finrank ℝ V + finrank ℝ L = finrank ℝ W + finrank ℝ K) :
    ∃ e : (V ⧸ K) ≃ₗ[ℝ] (W ⧸ L), QuotientSquare K L e j := by
  let A := K.mapQ L j hmap
  have hsurj : Function.Surjective A := by
    intro z
    obtain ⟨w, rfl⟩ := L.mkQ_surjective z
    have hw : w ∈ L ⊔ j.range := hsup ▸ Submodule.mem_top
    obtain ⟨x, hx, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
    refine ⟨K.mkQ v, ?_⟩
    change L.mkQ (j v) = L.mkQ (x + j v)
    simp [map_add, hx]
  have hqK := K.finrank_quotient_add_finrank
  have hqL := L.finrank_quotient_add_finrank
  have hq : finrank ℝ (V ⧸ K) = finrank ℝ (W ⧸ L) := by omega
  let e := LinearEquiv.ofBijective A
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hq).mpr hsurj, hsurj⟩
  exact ⟨e, fun _ => rfl⟩

private theorem dimension_pos_of_boundary
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (p : intrinsicBoundary S) : 0 < n := by
  cases n with
  | zero => exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_zero S) p).elim
  | succ n => exact Nat.zero_lt_succ n

private theorem equal_differentials
    {m n : ℕ} {a b : ModelKind} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    {S : SmoothManifold m a P} {T : SmoothManifold n b M} {f : P → M}
    (N : NormalBundle S T f) (hf : IsSmoothMap S T f) (p : P) :
    N.differential p = differentialValue S T f hf p := by
  obtain ⟨L, _, huniq⟩ := TangentDifferential.differential_exists S T f hf p
  exact (huniq _ (N.isDifferential p)).trans
    (huniq _ (TangentDifferential.differential_spec S T f hf p)).symm

private theorem tangent_realization_map_smooth
    {m n : ℕ} {a b : ModelKind} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    {S : SmoothManifold m a P} {T : SmoothManifold n b M}
    {SB : SmoothManifolds.TangentBundleData.TangentBundleStructure S}
    {TB : SmoothManifolds.TangentBundleData.TangentBundleStructure T}
    (SR : TangentRealization SB) (TR : TangentRealization TB)
    (f : P → M) (hf : IsSmoothMap S T f) :
    letI := SR.space.topology
    letI := TR.space.topology
    IsSmoothMap SR.space.bundle.totalManifold TR.space.bundle.totalManifold
      (fun q => (⟨f q.proj, differentialValue S T f hf q.proj q.snd⟩ :
        TotalSpace (Euclidean n) (TangentSpace T))) := by
  let := SB.topology
  let := TB.topology
  let := SR.space.topology
  let := TR.space.topology
  intro q
  have hT := TangentFunctor.map_smooth S T SB TB f hf
  exact manifoldContDiffAt_comp TB.manifold.smoothStructure.property.1.1
    (manifoldContDiffAt_comp SB.manifold.smoothStructure.property.1.1
      (SR.smooth_to_original q) (hT _)) (TR.smooth_from_original _)

private noncomputable def quotient_iso_of_precomposition
    {m r k l : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι κ : Type u} {E F : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean l) F)]
    (B : SmoothVectorBundle S r ι E) (K : ∀ p, Submodule ℝ (E p))
    (Q : SmoothQuotient.{u,u,u,u,u} B K k) (D : SmoothVectorBundle S l κ F)
    (e : (p : P) → QuotientFiber K p ≃ₗ[ℝ] F p)
    (he : IsSmoothMap B.totalManifold D.totalManifold
      (fun q => ⟨q.proj, e q.proj (quotientProjection K q.proj q.snd)⟩)) :
    letI := Q.topology
    SmoothBundleIso Q.bundle D := by
  let := Q.topology
  have h := Q.descent_smooth D (fun p => (e p).toLinearMap) he
  exact ⟨e, h, SmoothManifolds.MetricSplittings.inverse_smooth Q.bundle D e h⟩

section NormalComparison

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (BS : InducedBoundary S) (BT : InducedBoundary T)
  (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
  (N : NormalBundle S T Subtype.val)
  (NB : NormalBundle BS.manifold BT.manifold (boundaryInclusion h))

private theorem boundary_normal_fiber (hi : IsSmoothMap S T Subtype.val)
    (htrans : IsTransverseAlongBoundary BT h N) (p : intrinsicBoundary S) :
    let V := TangentSpace BT.manifold (boundaryInclusion h p)
    let W := TangentSpace T p.val.val
    letI : AddCommGroup V := inferInstance
    letI : Module ℝ V := inferInstance
    letI : AddCommGroup W := inferInstance
    letI : Module ℝ W := inferInstance
    ∃ e : (V ⧸ (NB.differential p).range) ≃ₗ[ℝ] (W ⧸ (N.differential p.val).range),
      QuotientSquare (NB.differential p).range (N.differential p.val).range
        e (ambientBoundaryDifferential BT h p) := by
  let q := boundaryInclusion h p
  let V := TangentSpace BT.manifold q
  let W := TangentSpace T p.val.val
  letI : AddCommGroup V := inferInstance
  letI : Module ℝ V := inferInstance
  letI : AddCommGroup W := inferInstance
  letI : Module ℝ W := inferInstance
  have hV := TangentDerivations.tangent_dimension BT.manifold q
  have hW := TangentDerivations.tangent_dimension T p.val.val
  letI : FiniteDimensional ℝ V := hV.1
  letI : FiniteDimensional ℝ W := hW.1
  let K : Submodule ℝ V := (NB.differential p).range
  let L : Submodule ℝ W := (N.differential p.val).range
  let j : V →ₗ[ℝ] W := ambientBoundaryDifferential BT h p
  change ∃ e : (V ⧸ K) ≃ₗ[ℝ] (W ⧸ L), QuotientSquare K L e j
  have hK : finrank ℝ K = m - 1 :=
    (LinearMap.finrank_range_of_inj (NB.injective p)).trans
      (TangentDerivations.tangent_dimension BS.manifold p).2
  have hL : finrank ℝ L = m :=
    (LinearMap.finrank_range_of_inj (N.injective p.val)).trans
      (TangentDerivations.tangent_dimension S p.val).2
  have hdimV : finrank ℝ V = n - 1 := hV.2
  have hdimW : finrank ℝ W = n := hW.2
  have hm := dimension_pos_of_boundary S p
  have hn := dimension_pos_of_boundary T q
  refine quotient_equiv K L j ?_ (htrans p) (by omega)
  rintro _ ⟨v, rfl⟩
  change j (NB.differential p v) ∈ L
  have hiB := boundary_smooth BS BT h hi
  have hcomm := LinearMap.congr_fun (differential_square BS BT h hi hiB p) v
  rw [← equal_differentials NB hiB p, ← equal_differentials N hi p.val] at hcomm
  exact ⟨differentialValue BS.manifold S Subtype.val BS.smooth p v, hcomm.symm⟩

set_option maxHeartbeats 450000 in
private theorem comparison_to_ambient_pullback :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := NB.ambientRealization.space.topology
    letI := NB.pullback.space.topology
    IsSmoothMap NB.pullback.space.bundle.totalManifold N.pullback.space.bundle.totalManifold
      (fun q => (⟨q.proj.val, ambientBoundaryDifferential BT h q.proj q.snd⟩ :
        TotalSpace (Euclidean n) (fun p : s => TangentSpace T p.val))) := by
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := NB.ambientRealization.space.topology
  let := NB.pullback.space.topology
  let X := NB.pullback.space.bundle.totalManifold
  let E := fun p : intrinsicBoundary S => TangentSpace BT.manifold (boundaryInclusion h p)
  let J := ambientBoundaryDifferential BT h
  have hTan : IsSmoothMap NB.ambientRealization.space.bundle.totalManifold
      N.ambientRealization.space.bundle.totalManifold
      (fun q => (⟨q.proj.val, differentialValue BT.manifold T Subtype.val BT.smooth q.proj q.snd⟩ :
        TotalSpace (Euclidean n) (TangentSpace T))) :=
    tangent_realization_map_smooth NB.ambientRealization N.ambientRealization Subtype.val BT.smooth
  have hAmb : IsSmoothMap X N.ambientRealization.space.bundle.totalManifold
      (fun q : TotalSpace (Euclidean (n - 1)) E =>
        (⟨q.proj.val.val, J q.proj q.snd⟩ : TotalSpace (Euclidean n) (TangentSpace T))) :=
    fun q => manifoldContDiffAt_comp NB.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
      (NB.pullback.canonical_smooth q) (hTan _)
  have hBase : IsSmoothMap X S (fun q : TotalSpace (Euclidean (n - 1)) E => q.proj.val) :=
    fun q => manifoldContDiffAt_comp BS.manifold.smoothStructure.property.1.1
      (NB.pullback.space.bundle.projection_smooth q) (BS.smooth q.proj)
  exact smooth_pullback_lift X N.pullback (fun q => J q.proj q.snd) hBase hAmb

set_option maxHeartbeats 450000 in
private theorem comparison_to_normal_pullback :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := NB.ambientRealization.space.topology
    letI := NB.pullback.space.topology
    letI := N.quotient.topology
    let K := fun p => (N.differential p).range
    let qN := @quotientProjection s (fun p => TangentSpace T p.val) _ _ K
    ∀ R : PullbackBundle N.quotient.bundle BS.manifold Subtype.val,
      letI := R.space.topology
      IsSmoothMap NB.pullback.space.bundle.totalManifold R.space.bundle.totalManifold
        (fun q => ⟨q.proj, qN q.proj.val (ambientBoundaryDifferential BT h q.proj q.snd)⟩) := by
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := NB.ambientRealization.space.topology
  let := NB.pullback.space.topology
  let := N.quotient.topology
  intro K qN R
  let := R.space.topology
  let X := NB.pullback.space.bundle.totalManifold
  let E := fun p : intrinsicBoundary S => TangentSpace BT.manifold (boundaryInclusion h p)
  let J := ambientBoundaryDifferential BT h
  have hPB := comparison_to_ambient_pullback BS BT h N NB
  have hQ : IsSmoothMap X N.quotient.bundle.totalManifold
      (fun q : TotalSpace (Euclidean (n - 1)) E =>
        (⟨q.proj.val, qN q.proj.val (J q.proj q.snd)⟩ :
          TotalSpace (Euclidean (n - m)) (@QuotientFiber s (fun p => TangentSpace T p.val) _ _ K))) :=
    fun q => manifoldContDiffAt_comp
      N.pullback.space.bundle.totalManifold.smoothStructure.property.1.1
      (hPB q) (N.quotient.projection_smooth _)
  exact smooth_pullback_lift X R
    (fun q : TotalSpace (Euclidean (n - 1)) E => qN q.proj.val (J q.proj q.snd))
    NB.pullback.space.bundle.projection_smooth hQ

set_option maxHeartbeats 600000 in
private theorem canonical_normal_comparison (hi : IsSmoothMap S T Subtype.val)
    (htrans : IsTransverseAlongBoundary BT h N) :
    HasCanonicalNormalComparison BS BT h N NB := by
  classical
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := NB.ambientRealization.space.topology
  let := NB.pullback.space.topology
  let := N.quotient.topology
  let := NB.quotient.topology
  obtain ⟨R⟩ := SmoothBundleOperations.exists_pullback N.quotient.bundle BS.manifold
    Subtype.val BS.smooth
  let := R.space.topology
  choose e he using boundary_normal_fiber BS BT h N NB hi htrans
  let K := fun p => (N.differential p).range
  let KB := fun p => (NB.differential p).range
  let E := fun p : intrinsicBoundary S => TangentSpace BT.manifold (boundaryInclusion h p)
  let J := ambientBoundaryDifferential BT h
  have hR := comparison_to_normal_pullback BS BT h N NB R
  let qN := @quotientProjection s (fun p => TangentSpace T p.val) _ _ K
  let qNB := @quotientProjection (intrinsicBoundary S) E _ _ KB
  let F := fun p : intrinsicBoundary S => @QuotientFiber s (fun x => TangentSpace T x.val) _ _ K p.val
  let lhs (q : TotalSpace (Euclidean (n - 1)) E) : TotalSpace (Euclidean (n - m)) F :=
    ⟨q.proj, e q.proj (qNB q.proj q.snd)⟩
  let rhs (q : TotalSpace (Euclidean (n - 1)) E) : TotalSpace (Euclidean (n - m)) F :=
    ⟨q.proj, qN q.proj.val (J q.proj q.snd)⟩
  have hEq : lhs = rhs := funext fun q =>
    congrArg (fun x => (⟨q.proj, x⟩ : TotalSpace (Euclidean (n - m)) F)) (he q.proj q.snd)
  have hlhs : IsSmoothMap NB.pullback.space.bundle.totalManifold R.space.bundle.totalManifold lhs :=
    hEq.symm ▸ hR
  let iso := quotient_iso_of_precomposition NB.pullback.space.bundle KB NB.quotient R.space.bundle e hlhs
  exact ⟨R, iso, he⟩

end NormalComparison

private theorem quotient_right_inverse
    {m n k : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type u} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean n) E)]
    (B : SmoothVectorBundle S n ι E) (K : ∀ p, Submodule ℝ (E p))
    (Q : SmoothQuotient.{u,u,u,u,u} B K k) (hK : IsSmoothSubbundle B k K) :
    letI := Q.topology
    ∃ j : SmoothBundleMorphism Q.bundle B,
      ∀ p v, quotientProjection K p (j.linearMap p v) = v := by
  let := Q.topology
  obtain ⟨g⟩ := SmoothBundleMetrics.exists_smoothFiberMetric B
  obtain ⟨W, _, _, hW⟩ := SmoothOrthogonalSplitting.orthogonal_splitting B g K k hK
  let := W.right.topology
  obtain ⟨e, he⟩ := hW Q
  let j : SmoothBundleMorphism Q.bundle B :=
    ⟨fun p => (orthogonal B g K p).subtype.comp (e.equiv p).symm.toLinearMap,
      fun v => manifoldContDiffAt_comp W.right.bundle.totalManifold.smoothStructure.property.1.1
        (e.inverse_smooth v) (W.right_inclusion _)⟩
  exact ⟨j, fun p v => (he p ((e.equiv p).symm v)).symm.trans ((e.equiv p).apply_symm_apply v)⟩

private theorem normal_right_inverse
    {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    {S : SmoothManifold m a P} {T : SmoothManifold n b M} {i : P → M}
    (N : NormalBundle S T i) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    ∃ j : SmoothBundleMorphism N.quotient.bundle N.pullback.space.bundle,
      ∀ p v, (N.differential p).range.mkQ (j.linearMap p v) = v := by
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  exact quotient_right_inverse N.pullback.space.bundle _ N.quotient N.image_smooth

section Patching

open SmoothManifolds.FrameData SmoothManifolds.PartitionData

private theorem bundle_baseSet_open
    {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type u} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (i : ι) : IsOpen (B.baseSet i) :=
  B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet

private theorem constant_frame_section_smooth
    {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type u} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (i : ι) (v : Euclidean r) (p : P) (hp : p ∈ B.baseSet i) :
    ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun x => (⟨x, (B.trivialization i).symm x v⟩ : TotalSpace (Euclidean r) E)) p := by
  apply SmoothBundleOperations.smoothAt_from_trivialization B S.smoothStructure.property.1 i hp
    (ManifoldMaps.manifoldContDiff_id _ _ S.smoothStructure.property.1 p)
    (SmoothBundleOperations.VectorSmoothAt.const _ v p) (fun _ => rfl)
  filter_upwards [(bundle_baseSet_open B i).mem_nhds hp] with x hx
  rw [← B.fiberCoordinates_symm_apply i x hx, ← B.fiberCoordinates_apply i x hx]
  exact (B.fiberCoordinates i x hx).apply_symm_apply v

private theorem partition_sum_smooth
    {m r k : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι κ J : Type u} {E F : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean k) F)]
    (B : SmoothVectorBundle S r ι E) (D : SmoothVectorBundle S k κ F)
    (U : J → Set P) (ρ : J → P → ℝ) (hρ : IsSmoothPartition S.smoothStructure.val ρ)
    (hsub : IsSubordinate U ρ) (L : J → (p : P) → E p →ₗ[ℝ] F p)
    (hL : ∀ i (q : TotalSpace (Euclidean r) E), q.proj ∈ U i →
      ManifoldSmoothAt B.totalManifold.smoothStructure.val D.totalManifold.smoothStructure.val
        (fun x => (⟨x.proj, L i x.proj x.snd⟩ : TotalSpace (Euclidean k) F)) q) :
    IsSmoothMap B.totalManifold D.totalManifold
      (fun q => (⟨q.proj, (∑ᶠ i, ρ i q.proj • L i q.proj) q.snd⟩ :
        TotalSpace (Euclidean k) F)) := by
  classical
  apply SmoothManifolds.MetricSplittings.smooth_of_columns B D
    (fun p => ∑ᶠ i, ρ i p • L i p)
  intro p
  obtain ⟨i, hip⟩ := B.covers p
  obtain ⟨j, hjp⟩ := D.covers p
  obtain ⟨V, hV, hfin⟩ := hρ.2.2.1 p
  refine ⟨i, j, hip, hjp, fun l => ?_⟩
  let c (x : P) := (B.trivialization i).symm x (Pi.single l 1)
  let C (s : (x : P) → F x) (x : P) := ((D.trivialization j) ⟨x, s x⟩).2
  let g (i' : J) (x : P) := ρ i' x • C (fun y => L i' y (c y)) x
  have hg (i' : J) : VectorSmoothAt S.smoothStructure.val (g i') p := by
    by_cases h : p ∈ sectionSupport (ρ i')
    · have hframe := constant_frame_section_smooth B i (Pi.single l 1) p hip
      have hsec := manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
        hframe (hL i' ⟨p, c p⟩ (hsub i' h))
      have hcol := SmoothBundleOperations.VectorSmoothAt.comp
        (g := fun x : P => (⟨x, L i' x (c x)⟩ : TotalSpace (Euclidean k) F))
        D.totalManifold.smoothStructure.property.1.1
        (SmoothBundleOperations.trivializationCoordinates_smoothAt D j ⟨p, L i' p (c p)⟩ hjp)
        hsec
      have hscalar := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hρ.1 i' p)
      exact (SmoothBundleOperations.VectorSmoothAt.prod hscalar hcol).postcomp
        (contDiff_fst.smul contDiff_snd)
    · apply (SmoothBundleOperations.VectorSmoothAt.const _ 0 p).congr
      filter_upwards [isClosed_closure.compl_mem_nhds h] with x hx
      have hz := Function.notMem_support.mp (fun hi' => hx (subset_closure hi'))
      simp [g, hz]
  apply (SmoothBundleOperations.VectorSmoothAt.sum (κ := ↥hfin.toFinset)
    (fun l' => hg l'.val)).congr
  filter_upwards [hV, (bundle_baseSet_open D j).mem_nhds hjp] with x hx hxj
  have hsum : (∑ᶠ i', ρ i' x • L i' x) = ∑ i' ∈ hfin.toFinset, ρ i' x • L i' x := by
    apply finsum_eq_sum_of_support_subset
    intro i' hi'
    apply hfin.mem_toFinset.mpr
    have hi'' : ρ i' x ≠ 0 := fun he => hi' (by simp [he])
    exact ⟨x, subset_closure hi'', hx⟩
  change (∑ i' : ↥hfin.toFinset, (fun j : J => g j x) i'.val) = _
  rw [Finset.sum_coe_sort hfin.toFinset (fun i' => g i' x)]
  change (∑ i' ∈ hfin.toFinset, g i' x) = C (fun y => (∑ᶠ i', ρ i' y • L i' y) (c y)) x
  simp only [g, C, hsum, LinearMap.sum_apply, LinearMap.smul_apply,
    ← D.fiberCoordinates_apply j x hxj, map_sum, map_smul]

end Patching

section BoundaryLift

open SmoothManifolds.FrameData SmoothManifolds.PartitionData

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {s : Set M}
  {S : SmoothManifold m a s} {T : SmoothManifold n b M}
  (BT : InducedBoundary T)
  (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
  (N : NormalBundle S T Subtype.val)

open private inclusion_image from MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryVelocityCones
open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations

set_option maxHeartbeats 1000000 in
private theorem local_boundary_lift
    (htrans : IsTransverseAlongBoundary BT h N) (p : intrinsicBoundary S) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    let E := fun x : s => TangentSpace T x.val
    let K := fun x => (N.differential x).range
    let Q := @QuotientFiber s E _ _ K
    let qN := @quotientProjection s E _ _ K
    ∃ U : Set s, IsOpen U ∧ p.val ∈ U ∧
      ∃ L : (x : s) → Q x →ₗ[ℝ] E x,
        (∀ q : TotalSpace (Euclidean (n - m)) Q, q.proj ∈ U →
          ManifoldSmoothAt N.quotient.bundle.totalManifold.smoothStructure.val
            N.pullback.space.bundle.totalManifold.smoothStructure.val
            (fun y : TotalSpace (Euclidean (n - m)) Q => ⟨y.proj, L y.proj y.snd⟩) q) ∧
        (∀ x ∈ U, ∀ v, qN x (L x v) = v) ∧
        ∀ q : intrinsicBoundary S, q.val ∈ U → ∀ v,
          L q.val v ∈ (ambientBoundaryDifferential BT h q).range := by
  classical
  cases n with
  | zero =>
    exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_zero T)
      (boundaryInclusion h p)).elim
  | succ n =>
    cases b with
    | euclidean =>
      exact (boundary_point_false (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean T)
        (boundaryInclusion h p)).elim
    | halfSpace =>
      let := N.ambientRealization.space.topology
      let := N.sourceRealization.space.topology
      let := N.pullback.space.topology
      let := N.quotient.topology
      let E (x : s) := TangentSpace T x.val
      let K := fun x => (N.differential x).range
      let Q := @QuotientFiber s E _ _ K
      let A := N.sourceRealization.space.bundle
      let B := N.pullback.space.bundle
      let D := N.quotient.bundle
      obtain ⟨j₀, hj₀⟩ := normal_right_inverse N
      obtain ⟨c', hc', hpc'⟩ := T.smoothStructure.property.1.1 p.val.val
      let c : TangentIndex T := ⟨c', hc'⟩
      have hpre (x : s) : x ∈ B.baseSet c ↔ x.val ∈ c'.source := by
        rw [N.pullback.baseSet c, N.ambientRealization.baseSet c]
        rfl
      have hpc : p.val ∈ B.baseSet c := (hpre _).mpr hpc'
      let last : Euclidean (n + 1) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last n)
      let row (x : s) : E x →ₗ[ℝ] ℝ :=
        if hx : x ∈ B.baseSet c then last.comp (B.fiberCoordinates c x hx).toLinearMap else 0
      have hcoord (x : s) (hx : x ∈ B.baseSet c) (v : E x) :
          row x v = ((B.trivialization c) ⟨x, v⟩).2 (Fin.last n) := by
        simp only [row, dite_eq_left hx, LinearMap.comp_apply, LinearEquiv.coe_coe,
          SmoothVectorBundle.fiberCoordinates_apply, last, LinearMap.proj_apply]
      have hker (x : intrinsicBoundary S) (hx : x.val ∈ B.baseSet c) (v : E x.val) :
          v ∈ (ambientBoundaryDifferential BT h x).range ↔ row x.val v = 0 := by
        have hx' := (hpre _).mp hx
        let ec := N.ambientTangent.fiberCoordinates.equiv c' hc' x.val.val hx'
        have hec := N.ambientTangent.fiberCoordinates.isCoordinates c' hc' x.val.val hx'
        rw [hcoord x.val hx v, N.pullback.coordinates c x.val
          ((N.ambientRealization.baseSet c).symm ▸ hx') v,
          N.ambientRealization.coordinates c x.val.val hx' v]
        exact (inclusion_image BoundaryVelocityCones.boundary_curve_cones T BT.manifold
          ⟨BT.atlas, BT.maximal⟩ BT.smooth (boundaryInclusion h x) c'
          (atlasChart_compatible T x.val.val c' hc' hx') ec hec).2 v
      have hex : ∃ u : TangentSpace S p.val, row p.val (N.differential p.val u) ≠ 0 := by
        let v := (B.fiberCoordinates c p.val hpc).symm (Pi.single (Fin.last n) 1)
        have hv : row p.val v = 1 := by
          simp only [row, dite_eq_left hpc, LinearMap.comp_apply, LinearEquiv.coe_coe, v,
            LinearEquiv.apply_symm_apply, last, LinearMap.proj_apply, Pi.single_eq_same]
        have hmem : v ∈ (N.differential p.val).range ⊔
            (ambientBoundaryDifferential BT h p).range := (htrans p) ▸ Submodule.mem_top
        obtain ⟨_, ⟨u, rfl⟩, z, hz, heq⟩ := Submodule.mem_sup.mp hmem
        refine ⟨u, ?_⟩
        rw [← heq, map_add, (hker p hpc z).mp hz, add_zero] at hv
        rw [hv]
        exact one_ne_zero
      obtain ⟨u, hu⟩ := hex
      obtain ⟨d, hd⟩ := A.covers p.val
      let w (x : s) := (A.trivialization d).symm x (A.fiberCoordinates d p.val hd u)
      let wD (x : s) := N.differential x (w x)
      have hw : w p.val = u := by
        change (A.fiberCoordinates d p.val hd).symm (A.fiberCoordinates d p.val hd u) = u
        exact LinearEquiv.symm_apply_apply _ _
      let W (x : s) := ((B.trivialization c) ⟨x, wD x⟩).2
      have hW (x : s) (hxd : x ∈ A.baseSet d) (hxc : x ∈ B.baseSet c) :
          VectorSmoothAt S.smoothStructure.val W x :=
        SmoothBundleOperations.VectorSmoothAt.comp
          (g := fun y : s => (⟨y, wD y⟩ : TotalSpace (Euclidean (n + 1)) E))
          B.totalManifold.smoothStructure.property.1.1
          (SmoothBundleOperations.trivializationCoordinates_smoothAt B c ⟨x, wD x⟩ hxc)
          (manifoldContDiffAt_comp A.totalManifold.smoothStructure.property.1.1
            (constant_frame_section_smooth A d (A.fiberCoordinates d p.val hd u) x hxd)
            (N.differential_smooth _))
      let U := {x | x ∈ A.baseSet d ∧ x ∈ B.baseSet c ∧ W x (Fin.last n) ≠ 0}
      have hU : IsOpen U := by
        apply isOpen_iff_mem_nhds.mpr
        intro x hx
        have hv := (hW x hx.1 hx.2.1).postcomp (contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
        filter_upwards [(bundle_baseSet_open A d).mem_nhds hx.1,
          (bundle_baseSet_open B c).mem_nhds hx.2.1,
          hv.1.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2.2)] with y hyd hyc hy
        exact ⟨hyd, hyc, hy⟩
      have hpU : p.val ∈ U := ⟨hd, hpc, by
        have hrow : row p.val (wD p.val) = W p.val (Fin.last n) := hcoord p.val hpc (wD p.val)
        rw [← hrow]
        simpa only [wD, hw] using hu⟩
      let L (x : s) : Q x →ₗ[ℝ] E x :=
        j₀.linearMap x -
          (LinearMap.toSpanSingleton ℝ (E x) (wD x)).comp
            ((W x (Fin.last n))⁻¹ • (row x).comp (j₀.linearMap x))
      have hL (x : s) (v : Q x) :
          L x v = j₀.linearMap x v -
            (row x (j₀.linearMap x v) / W x (Fin.last n)) • wD x := by
        simp [L, div_eq_mul_inv, mul_comm]
      refine ⟨U, hU, hpU, L, ?_, ?_, ?_⟩
      · intro q hq
        let V (y : TotalSpace (Euclidean (n + 1 - m)) Q) :=
          ((B.trivialization c) ⟨y.proj, j₀.linearMap y.proj y.snd⟩).2
        have hV : VectorSmoothAt D.totalManifold.smoothStructure.val V q :=
          SmoothBundleOperations.VectorSmoothAt.comp
            (g := fun y : TotalSpace (Euclidean (n + 1 - m)) Q =>
              (⟨y.proj, j₀.linearMap y.proj y.snd⟩ : TotalSpace (Euclidean (n + 1)) E))
            B.totalManifold.smoothStructure.property.1.1
            (SmoothBundleOperations.trivializationCoordinates_smoothAt B c
              ⟨q.proj, j₀.linearMap q.proj q.snd⟩ hq.2.1) (j₀.smooth q)
        have hW' := (hW q.proj hq.1 hq.2.1).comp S.smoothStructure.property.1.1
          (D.projection_smooth q)
        let G := {z : Euclidean (n + 1) × Euclidean (n + 1) | z.2 (Fin.last n) ≠ 0}
        have hG : IsOpen G := isOpen_ne.preimage ((continuous_apply _).comp continuous_snd)
        let Φ (z : Euclidean (n + 1) × Euclidean (n + 1)) :=
          z.1 - (z.1 (Fin.last n) / z.2 (Fin.last n)) • z.2
        have ev : ContDiff ℝ (⊤ : ℕ∞) (fun z : Euclidean (n + 1) => z (Fin.last n)) :=
          contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
        have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ G :=
          contDiff_fst.contDiffOn.sub ((((ev.comp contDiff_fst).contDiffOn).div
            ((ev.comp contDiff_snd).contDiffOn) (fun _ hz => hz)).smul contDiff_snd.contDiffOn)
        have hφ := (SmoothBundleOperations.VectorSmoothAt.prod hV hW').postcompOn
          hG hq.2.2 hΦ
        apply SmoothBundleOperations.smoothAt_from_trivialization B
          D.totalManifold.smoothStructure.property.1 c hq.2.1
          (D.projection_smooth q) hφ (fun _ => rfl)
        filter_upwards [(D.projection_smooth q).1.preimage_mem_nhds
          ((bundle_baseSet_open B c).mem_nhds hq.2.1)] with y hy
        change ((B.trivialization c) ⟨y.proj, L y.proj y.snd⟩).2 = Φ (V y, W y.proj)
        rw [hL, hcoord y.proj hy]
        simp only [← B.fiberCoordinates_apply c y.proj hy, Φ, V, W]
        let e := B.fiberCoordinates c y.proj hy
        let v := j₀.linearMap y.proj y.snd
        let w := wD y.proj
        let t := e v (Fin.last n) / e w (Fin.last n)
        calc
          e (v - t • w) = e v - e (t • w) := LinearMap.map_sub e.toLinearMap v (t • w)
          _ = e v - t • e w := congrArg (e v - ·) (LinearMap.map_smul e.toLinearMap t w)
      · intro x _ v
        let q := (@quotientProjection s E _ _ K) x
        change q (L x v) = v
        let t := row x (j₀.linearMap x v) / W x (Fin.last n)
        have hz : q (wD x) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨w x, rfl⟩
        calc
          q (L x v) = q (j₀.linearMap x v - t • wD x) := congrArg q (hL x v)
          _ = q (j₀.linearMap x v) - q (t • wD x) :=
            LinearMap.map_sub q (j₀.linearMap x v) (t • wD x)
          _ = q (j₀.linearMap x v) - t • q (wD x) := congrArg (_ - ·) (q.map_smul t _)
          _ = v := by
            rw [hz, smul_zero, sub_zero]
            exact hj₀ x v
      · intro x hx v
        apply (hker x hx.2.1 _).mpr
        let a := row x.val (j₀.linearMap x.val v)
        let b := W x.val (Fin.last n)
        have hrow : row x.val (wD x.val) = b := hcoord x.val hx.2.1 (wD x.val)
        calc
          row x.val (L x.val v) = row x.val (j₀.linearMap x.val v - (a / b) • wD x.val) :=
            congrArg (row x.val) (hL x.val v)
          _ = a - row x.val ((a / b) • wD x.val) :=
            LinearMap.map_sub (row x.val) (j₀.linearMap x.val v) ((a / b) • wD x.val)
          _ = a - (a / b) * row x.val (wD x.val) :=
            congrArg (a - ·) ((row x.val).map_smul (a / b) _)
          _ = 0 := by rw [hrow, div_mul_cancel₀ _ hx.2.2, sub_self]


set_option maxHeartbeats 700000 in
private theorem exists_boundary_tangent_lift (htrans : IsTransverseAlongBoundary BT h N) :
    HasBoundaryTangentLift BT h N := by
  classical
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  let E (x : s) := TangentSpace T x.val
  let K := fun x => (N.differential x).range
  let Q := @QuotientFiber s E _ _ K
  let B := N.pullback.space.bundle
  let D := N.quotient.bundle
  obtain ⟨j₀, hj₀⟩ := normal_right_inverse N
  choose U₁ hU₁ hpU₁ L₁ hL₁ hright₁ htan₁ using local_boundary_lift BT h N htrans
  let U : Option (intrinsicBoundary S) → Set s
    | none => (intrinsicBoundary S)ᶜ
    | some p => U₁ p
  let L : Option (intrinsicBoundary S) → (x : s) → Q x →ₗ[ℝ] E x
    | none => j₀.linearMap
    | some p => L₁ p
  have hU : ∀ i, IsOpen (U i) := fun i => by
    cases i with
    | none => exact (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isOpen_compl
    | some p => exact hU₁ p
  have hcover : ∀ x : s, ∃ i, x ∈ U i := fun x => by
    by_cases hx : x ∈ intrinsicBoundary S
    · exact ⟨some ⟨x, hx⟩, hpU₁ ⟨x, hx⟩⟩
    · exact ⟨none, hx⟩
  have hL (i : Option (intrinsicBoundary S)) (q : TotalSpace (Euclidean (n - m)) Q)
      (hq : q.proj ∈ U i) :
      ManifoldSmoothAt D.totalManifold.smoothStructure.val B.totalManifold.smoothStructure.val
        (fun y => (⟨y.proj, L i y.proj y.snd⟩ : TotalSpace (Euclidean n) E)) q := by
    cases i with
    | none => exact j₀.smooth q
    | some p => exact hL₁ p q hq
  let qN := @quotientProjection s E _ _ K
  have hright (i : Option (intrinsicBoundary S)) (x : s) (hx : x ∈ U i) (v : Q x) :
      qN x (L i x v) = v := by
    cases i with
    | none => exact hj₀ x v
    | some p => exact hright₁ p x hx v
  have htan (i : Option (intrinsicBoundary S)) (x : intrinsicBoundary S)
      (hx : x.val ∈ U i) (v : Q x.val) :
      L i x.val v ∈ (ambientBoundaryDifferential BT h x).range := by
    cases i with
    | none => exact (hx x.property).elim
    | some p => exact htan₁ p x hx v
  obtain ⟨ρ, hρ, hsub⟩ := SmoothPartitions.exists_smooth_partition S U hU hcover
  let A (x : s) := ∑ᶠ i, ρ i x • L i x
  let j : SmoothBundleMorphism D B := ⟨A, partition_sum_smooth D B U ρ hρ hsub L hL⟩
  have hmem (i : Option (intrinsicBoundary S)) (x : s) (hx : ρ i x ≠ 0) : x ∈ U i :=
    hsub i (subset_closure hx)
  have finite_weights (x : s) : Set.Finite (Function.support (fun i => ρ i x)) := by
    refine (hρ.2.2.1.point_finite x).subset ?_
    exact fun i hi => subset_closure hi
  have hfinite (x : s) :
      A x = ∑ i ∈ (finite_weights x).toFinset, ρ i x • L i x := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact (finite_weights x).mem_toFinset.mpr (fun hn => hi (by simp [hn]))
  refine ⟨j, ?_, ?_⟩
  · intro x v
    change qN x (A x v) = v
    have hweights : (∑ i ∈ (finite_weights x).toFinset, ρ i x) = 1 :=
      (finsum_eq_sum_of_support_subset _ (fun _ hi => (finite_weights x).mem_toFinset.mpr hi)).symm.trans
        (hρ.2.2.2 x)
    rw [hfinite, LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, map_smul]
    calc
      _ = ∑ i ∈ (finite_weights x).toFinset, ρ i x • v := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hright i x (hmem i x ((finite_weights x).mem_toFinset.mp hi)) v]
      _ = v := by rw [← Finset.sum_smul, hweights, one_smul]
  · intro x v
    change A x.val v ∈ (ambientBoundaryDifferential BT h x).range
    rw [hfinite, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (htan i x
      (hmem i x.val ((finite_weights x.val).mem_toFinset.mp hi)) v)

end BoundaryLift

theorem neat_normal : neat_normalType.{u} := by
  intro m n a b M _ s S T BS BT h _ hi N htrans
  have hiB := boundary_embedding S T BS BT h hi
  obtain ⟨NB⟩ := ImmersionNormalBundle.exists_normal
    BS.manifold BT.manifold (boundaryInclusion h) hiB.2 hiB.1.1
  exact ⟨⟨NB, canonical_normal_comparison BS BT h N NB hi.2 htrans⟩,
    exists_boundary_tangent_lift BT h N htrans⟩


end Geo06.NeatNormalBundle
