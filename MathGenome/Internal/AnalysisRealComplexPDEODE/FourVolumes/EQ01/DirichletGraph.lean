import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletGraph
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ZeroExtendedDirichlet
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpectralHeat

noncomputable section
open ExpandedFA ExpandedFA.Unbounded ExpandedFA.Semigroups P102.U4
open scoped NNReal Classical
namespace FourVolumes.EQ01.DirichletGraph
open Spatial.Spec Triple.Spec Forms.Spec OperatorForm.Spec PositiveOperators.Expected
open OperatorDomainsSpec
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem realIdentification : Spec.realIdentification := by
  intro X _ _ _ A ha
  obtain ⟨C,hC,_⟩ := PositiveSpectrum.realSpectrum A ha
  exact ⟨C,hC,SpectralHeat.realHeat A ha C hC⟩

theorem complexIdentification : Spec.complexIdentification := by
  intro X _ _ _ A ha
  obtain ⟨E,C,hC,_⟩ := PositiveSpectrum.complexSpectrum A ha
  exact ⟨E,C,hC,SpectralHeat.complexHeat A ha C hC⟩

section
variable {𝕜 X Y : Type} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

private theorem maximal (A : Operator 𝕜 Y Y) (hd : Dense (A.domain : Set Y))
    (hs : A.IsFormalAdjoint A) (ho : Function.Surjective (fun x : A.domain => (x : Y) + A x)) :
    A.adjoint = A := by
  have hle : A ≤ A.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hs
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)).symm
  intro y hy
  let w : A.adjoint.domain := ⟨y,hy⟩
  obtain ⟨v,hv⟩ := ho (y + A.adjoint w)
  have he : (v : Y) = y := by
    apply ext_inner_right 𝕜
    intro z
    obtain ⟨x,rfl⟩ := ho z
    change inner 𝕜 (v : Y) ((x : Y) + A x) = inner 𝕜 (w : Y) ((x : Y) + A x)
    rw [inner_add_right, inner_add_right, ← hs v x,
      ← LinearPMap.adjoint_isFormalAdjoint hd w x, ← inner_add_left, ← inner_add_left]
    exact congrArg (fun t => inner 𝕜 t (x : Y)) hv
  exact he ▸ v.property

private def energyForm (i : HilbertTriple 𝕜 X Y) : Form 𝕜 X X :=
  (innerSL 𝕜 (E := X)).flip - J i

private theorem realization (i : HilbertTriple 𝕜 X Y) (hi : ∀ x, ‖i.val x‖ ≤ ‖x‖) :
    let A := part i (energyForm i)
    NonnegativeSelfAdjointValue A ∧
    Function.Surjective (fun x : A.domain => (x : Y) + A x) ∧
    (∃ T : C0Semigroup 𝕜 Y, Evolution.Expected.GeneratorValue T = -A) ∧
    ∀ y, resolventValue (1 : 𝕜) (-A) y = i.val (i.val.adjoint y) := by
  intro A
  have diag (v : X) : RCLike.re (energyForm i v v) = ‖v‖ ^ 2 - ‖i.val v‖ ^ 2 := by
    change RCLike.re (inner 𝕜 v v - inner 𝕜 (i.val v) (i.val v)) = _
    rw [map_sub, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re]
  have hc (v : X) : 1 * ‖v‖ ^ 2 ≤ RCLike.re (energyForm i v v) + 1 * ‖i.val v‖ ^ 2 := by
    rw [diag, one_mul, one_mul, sub_add_cancel]
  have hd : Dense (A.domain : Set Y) :=
    (FormResolvent.formResolvent i (energyForm i) 1 1 one_pos hc).2.1
  obtain ⟨T,hT,_⟩ := D02_01.generation i (energyForm i) 1 1 one_pos hc
  have graph (v : X) (y : Y) :
      (i.val v, y) ∈ A.graph ↔ v = i.val.adjoint (i.val v + y) := by
    rw [OperatorForm.mem_part_graph_image]
    constructor
    · intro h
      apply ext_inner_left 𝕜
      intro w
      rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right]
      have e : inner 𝕜 w v - inner 𝕜 (i.val w) (i.val v) = inner 𝕜 (i.val w) y :=
        DFunLike.congr_fun h w
      exact (sub_eq_iff_eq_add'.mp e)
    · intro h
      apply ContinuousLinearMap.ext
      intro w
      change inner 𝕜 w v - inner 𝕜 (i.val w) (i.val v) = inner 𝕜 (i.val w) y
      apply sub_eq_iff_eq_add'.mpr
      rw [← inner_add_right, ← ContinuousLinearMap.adjoint_inner_right, ← h]
  let R := i.val.comp i.val.adjoint
  have left (x : A.domain) : R ((x : Y) + A x) = x := by
    obtain ⟨v,hv,_⟩ := (OperatorForm.mem_part_graph i (energyForm i) _ _).mp (A.mem_graph x)
    have hm := A.mem_graph x
    rw [← hv] at hm ⊢
    exact congrArg i.val ((graph v _).mp hm).symm
  have sol (y : Y) : ∃ x : A.domain, (x : Y) = R y ∧ A x = y - R y := by
    apply (A.mem_graph_iff (x := (R y, y - R y))).mp
    apply (graph (i.val.adjoint y) _).mpr
    change i.val.adjoint y = i.val.adjoint (R y + (y - R y))
    rw [add_sub_cancel]
  have ho : Function.Surjective (fun x : A.domain => (x : Y) + A x) := by
    intro y
    obtain ⟨x,hx,he⟩ := sol y
    exact ⟨x, by dsimp only; rw [hx,he,add_sub_cancel]⟩
  have hs : A.IsFormalAdjoint A := by
    intro x y
    have e : inner 𝕜 (R ((x : Y) + A x)) ((y : Y) + A y) =
        inner 𝕜 ((x : Y) + A x) (R ((y : Y) + A y)) := by
      simp only [R, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right
        (A := i.val) (x := i.val.adjoint ((x : Y) + A x))]
      exact ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [left, left, inner_add_right, inner_add_left] at e
    exact (add_left_cancel e).symm
  refine ⟨⟨hd, maximal A hd hs ho, ?_⟩, ho, ⟨T,hT⟩, ?_⟩
  · intro x
    obtain ⟨v,hv,he⟩ := (OperatorForm.mem_part_graph i (energyForm i) _ _).mp (A.mem_graph x)
    have h : energyForm i v v = inner 𝕜 (x : Y) (A x) := by
      rw [he, ← hv]
      rfl
    rw [← h, diag]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hi v) 2)
  · have hm (y : Y) : R y ∈ A.domain := by
      obtain ⟨x,hx,_⟩ := sol y
      exact hx ▸ x.property
    have hr : Nonempty (ResolventInverse (-A) (1 : 𝕜)) := by
      refine ⟨⟨R, hm, ?_, ?_⟩⟩
      · intro y
        obtain ⟨x,hx,he⟩ := sol y
        change (1 : 𝕜) • R y - -A ⟨R y, hm y⟩ = y
        rw [one_smul, sub_neg_eq_add, show (⟨R y, hm y⟩ : A.domain) = x from
          Subtype.ext hx.symm, he, add_sub_cancel]
      · intro x
        change R ((1 : 𝕜) • (x : Y) - -A x) = x
        rw [one_smul, sub_neg_eq_add]
        exact left x
    intro y
    rw [resolventValue, dite_eq_left hr]
    obtain ⟨x,hx⟩ := ho y
    rw [← hx]
    change hr.some.inverse ((x : Y) + A x) = R ((x : Y) + A x)
    rw [left]
    have e := hr.some.left_inverse x
    change hr.some.inverse ((1 : 𝕜) • (x : Y) - -A x) = x at e
    rwa [one_smul,sub_neg_eq_add] at e
end

section
variable {𝕜 X Y : Type} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

private theorem restrictEmbedding (U : X →L[𝕜] Y) (hu : Function.Injective U)
    (V : ClosedSubmodule 𝕜 X) (K : ClosedSubmodule 𝕜 Y)
    (hk : (K : Set Y) = closure (U '' (V : Set X))) :
    ∃ i : HilbertTriple 𝕜 V K, ∀ v, (i.val v : Y) = U v := by
  have hm (v : V) : U v ∈ K.toSubmodule := by
    change U v ∈ (K : Set Y)
    rw [hk]
    exact subset_closure ⟨v,v.property,rfl⟩
  let L := (U.comp V.toSubmodule.subtypeL).codRestrict K.toSubmodule hm
  refine ⟨⟨L, ?_, ?_⟩, fun _ => rfl⟩
  · intro v w h
    exact Subtype.ext (hu (congrArg Subtype.val h))
  · intro y
    apply closure_subtype.mpr
    have hy : (y : Y) ∈ (K : Set Y) := y.property
    rw [hk] at hy
    refine closure_mono ?_ hy
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨L ⟨v,hv⟩, ⟨⟨v,hv⟩,rfl⟩,rfl⟩

private theorem projected (U : X →L[𝕜] Y)
    (V : ClosedSubmodule 𝕜 X) (K : ClosedSubmodule 𝕜 Y)
    (i : HilbertTriple 𝕜 V K) (hi : ∀ v, (i.val v : Y) = U v)
    (A : Operator 𝕜 K K)
    (hr : ∀ y, resolventValue (1 : 𝕜) (-A) y = i.val (i.val.adjoint y))
    (f : Y) :
    projectedResolventValue K A ⟨1, one_pos⟩ f =
      U (V.toSubmodule.starProjection (U.adjoint f)) := by
  have eq : i.val.adjoint (K.toSubmodule.orthogonalProjectionOnto f) =
      V.toSubmodule.orthogonalProjectionOnto (U.adjoint f) := by
    apply ext_inner_left 𝕜
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      ContinuousLinearMap.adjoint_inner_right, hi]
  change (resolventValue (algebraMap ℝ 𝕜 1) (-A)
    (K.toSubmodule.orthogonalProjectionOnto f) : Y) = _
  rw [map_one,hr,hi,eq]
  rfl
end

open Spec

theorem construction : Spec.construction := by
  intro n 𝕜 _ Ω U
  obtain ⟨E,_,hE,hcl⟩ := ZeroExtendedDirichlet.identification 𝕜 Ω
  let L := lpZeroExtensionLI (𝕜 := 𝕜) Ω 2
  let V : ClosedSubmodule 𝕜 (Energy 𝕜 n) :=
    ⟨LinearMap.range E.toLinearMap, E.isometry.isClosedEmbedding.isClosed_range⟩
  let K : ClosedSubmodule 𝕜 (Pivot 𝕜 n) :=
    ⟨LinearMap.range L.toLinearMap, L.isometry.isClosedEmbedding.isClosed_range⟩
  have hk : (K : Set (Pivot 𝕜 n)) = closure (U '' (V : Set (Energy 𝕜 n))) := by
    change Set.range L = closure (U '' Set.range E)
    rw [← Set.range_comp]
    exact hcl.symm
  have hu : Function.Injective U := by
    intro v w h
    apply (P201Specs.hToW 𝕜 (⊤ : Domain n) 1).injective
    apply sobolevUnderlying_injective (⊤ : Domain n) 1 2
    exact h
  obtain ⟨i,hi⟩ := restrictEmbedding U hu V K hk
  have hn (v : V) : ‖i.val v‖ ≤ ‖v‖ := by
    change ‖(i.val v : Pivot 𝕜 n)‖ ≤ ‖v‖
    rw [hi]
    exact PiLp.norm_apply_le v.val.val (zeroSobolevIndex n 1)
  obtain ⟨hp,ho,ht,hr⟩ := realization i hn
  refine ⟨V,K,i,energyForm i,hE,rfl,hk,hi,?_,hp,ho,ht,?_⟩
  · intro v w
    change inner 𝕜 w.val.val v.val.val -
      inner 𝕜 (i.val w : Pivot 𝕜 n) (i.val v : Pivot 𝕜 n) = _
    rw [hi,hi,PiLp.inner_apply,sub_eq_iff_eq_add]
    exact (Finset.sum_erase_add _ (fun α => inner 𝕜 (w.val.val α) (v.val.val α))
      (Finset.mem_univ (zeroSobolevIndex n 1))).symm
  · intro f g
    exact ⟨fun v => ContinuousLinearMap.adjoint_inner_right U v f,
      projected U V K i hi _ hr f⟩

end FourVolumes.EQ01.DirichletGraph
