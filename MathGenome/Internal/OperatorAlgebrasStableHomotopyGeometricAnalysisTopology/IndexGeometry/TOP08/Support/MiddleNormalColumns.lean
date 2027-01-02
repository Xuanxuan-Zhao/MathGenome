import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleNormalColumns
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace IndexGeometry.TOP08.MiddleNormalColumns
open NormalMapSpec NormalSpec MiddleSpec TOP05 TOP05.BordismSpec Bundle

set_option maxHeartbeats 1600000

/-- On each open rank level the pullback topology is induced by the
base projection and the map back to the original total space. -/
private theorem continuousPull {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (D : PlaneBundle ℝ X) (f : C(Y,X)) (u : C(B,Y))
    (v : ∀ x, D.Fiber (f (u x)))
    (hv : Continuous fun x => D.point (f (u x)) (v x)) :
    Continuous fun x => (D.pullback f).point (u x) (v x) := by
  let P := D.pullback f
  let g : B → P.Total := fun x => P.point (u x) (v x)
  let forget : P.Total → D.Total := fun p => ⟨p.1, ⟨⟨f p.2.1.val, p.2.1.property⟩, p.2.2⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro b
  let n := D.rank (f (u b))
  let S : Set B := {x | D.rank (f (u x)) = n}
  have ho : IsOpen S := (isOpen_discrete ({n} : Set ℕ)).preimage
    (D.rank.continuous.comp (f.continuous.comp u.continuous))
  suffices ContinuousOn g S from this.continuousAt (ho.mem_nhds (show b ∈ S from rfl))
  have factor : ∀ x : S, ∃ z : (P.part n).Total, (⟨n,z⟩ : P.Total) = g x.val := by
    intro x
    have h : (g x.val).1 = n := x.property
    generalize g x.val = p at *
    obtain ⟨m,z⟩ := p
    change m = n at h
    exact h ▸ ⟨z,rfl⟩
  choose a ha using factor
  have ca : Continuous a := by
    let fn : Level P.rank n → Level D.rank n := fun y => ⟨f y.val,y.property⟩
    apply (inducing_pullbackTotalSpaceEmbedding (D.part n).F (D.part n).E fn).continuous_iff.mpr
    apply Continuous.prodMk
    · apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      exact (u.continuous.comp continuous_subtype_val).congr fun x =>
        congrArg P.proj (ha x).symm
    · apply (Topology.IsOpenEmbedding.sigmaMk (σ := fun m => (D.part m).Total)
        (i := n)).isInducing.continuous_iff.mpr
      exact (hv.comp continuous_subtype_val).congr fun x => congrArg forget (ha x).symm
  exact continuousOn_iff_continuous_domRestrict.mpr
    (((continuous_sigmaMk (σ := fun m => (P.part m).Total) (i := n)).comp ca).congr ha)

private theorem moveBasis {X : Type} [TopologicalSpace X] (D : PlaneBundle ℝ X)
    {x y : X} (h : x = y) {r : ℕ} (b : Module.Basis (Fin r) ℝ (D.Fiber x)) :
    ∃ c : Module.Basis (Fin r) ℝ (D.Fiber y),
      ∀ i, HEq (c i) (b i) ∧ D.point y (c i) = D.point x (b i) := by
  subst y
  exact ⟨b, fun _ => ⟨HEq.rfl,rfl⟩⟩

theorem tailProperties : tailPropertiesType := by
  intro k _ X A R B _ _ _ F r same T
  let D := stabilized A R.b.extra
  choose c hc using fun x => moveBasis D (F.rim x) (T.basis (1,x))
  have col (x : B) (i : Fin r) :
      T.tail x (Pi.single i 1) = ((R.b.iso (F.u x)).symm (c x i)).val := by
    obtain ⟨v,hv,he⟩ := T.matchRim x i
    rw [he, eq_of_heq (hv.trans (hc x i).1.symm)]
  constructor
  · have single (i : Fin r) : Continuous fun x => T.tail x (Pi.single i 1) := by
      have cp : Continuous fun x => D.point (R.f (F.u x)) (c x i) :=
        ((T.cont i).comp (continuous_const.prodMk continuous_id)).congr
          fun x => (hc x i).2.symm
      exact (R.b.inverse.comp (continuousPull D R.f F.u (fun x => c x i) cp)).congr
        fun x => (col x i).symm
    apply continuous_clm_apply.mpr
    intro w
    change Continuous fun x => T.tail x w
    let b := Pi.basisFun ℝ (Fin r)
    have hb (i) : Continuous fun x => T.tail x (b i) := by
      rw [show b i = Pi.single i 1 from Pi.basisFun_apply _ _ _]
      exact single i
    have e : (fun x => T.tail x w) = fun x => ∑ i, b.repr w i • T.tail x (b i) := by
      funext x
      conv => lhs; arg 2; rw [← b.sum_repr w]
      simp only [map_sum,map_smul]
    rw [e]
    exact continuous_finsetSum _ fun i _ => (hb i).const_smul (b.repr w i)
  · intro x
    let N := normal R.M R.b.emb (F.u x)
    let L : V r ≃ₗ[ℝ] N := (c x).equivFun.symm.trans (R.b.iso (F.u x)).symm
    have e : T.tail x = N.subtype.comp L.toLinearMap := by
      apply (Pi.basisFun ℝ (Fin r)).ext
      intro i
      rw [Pi.basisFun_apply, col]
      change _ = ((R.b.iso (F.u x)).symm ((c x).equivFun.symm (Pi.single i 1))).val
      rw [Basis.equivFun_symm_single]
    rw [e]
    refine ⟨fun _ _ h => L.injective (Subtype.ext h), ?_⟩
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      exact (L w).property
    · intro hy
      exact ⟨L.symm ⟨y,hy⟩, congrArg Subtype.val (L.apply_symm_apply ⟨y,hy⟩)⟩

end IndexGeometry.TOP08.MiddleNormalColumns
