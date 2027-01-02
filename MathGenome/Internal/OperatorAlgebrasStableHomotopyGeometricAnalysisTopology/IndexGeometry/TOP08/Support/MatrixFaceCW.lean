import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixFaceCW
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.FiniteProperEmbedding
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.EuclideanNeighborhoodRetraction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.LoopSpaceCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitCoverData

noncomputable section
namespace IndexGeometry.TOP08.MatrixFaceCW
open Set Topology P202.Cellular P202.Topology P202Specs.Topology
open KTheoryFoundations.Topology JointTopology.HandleData
open scoped unitInterval
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open private JointTopology.UnitCoverData.localContractions from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitCoverData
open private KTheoryFoundations.Topology.precomposePointedHomotopy from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel

def HasModel (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CWStructure Y),
    Nonempty (ContinuousMap.HomotopyEquiv Y X)

private def interpolation {n : ℕ} {U : Set (Fin n → ℝ)}
    (ho : IsOpen U) : LocalInterpolation U := by
  let D : Set (U × U) := {p | ∃ V, IsOpen V ∧ Convex ℝ V ∧ V ⊆ U ∧
      p.1.val ∈ V ∧ p.2.val ∈ V}
  have small (x : U) : ∃ V, IsOpen V ∧ Convex ℝ V ∧ V ⊆ U ∧ x.val ∈ V := by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp ho x.val x.property
    exact ⟨_, Metric.isOpen_ball, convex_ball _ _, h, Metric.mem_ball_self hr⟩
  have inside (p : D) (t : I) :
      AffineMap.lineMap p.val.1.val p.val.2.val t.val ∈ U := by
    obtain ⟨V, _, hc, hs, ha, hb⟩ := p.property
    exact hs (hc.lineMap_mem ha hb t.property)
  refine { domain := D
           isOpen_domain := ?_
           diag := ?_
           line := ⟨fun p => ⟨_, inside p.1 p.2⟩, ?_⟩
           zero := ?_
           one := ?_
           fixed := ?_
           exists_open := ?_ }
  · apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨V,hv,hc,hs,ha,hb⟩
    exact Filter.mem_of_superset (((hv.preimage continuous_subtype_val).prod
      (hv.preimage continuous_subtype_val)).mem_nhds (show p ∈ _ from ⟨ha,hb⟩))
      (fun _ h => ⟨V,hv,hc,hs,h.1,h.2⟩)
  · intro x
    obtain ⟨V,hv,hc,hs,hx⟩ := small x
    exact ⟨V,hv,hc,hs,hx,hx⟩
  · apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply]
    fun_prop
  · intro p
    apply Subtype.ext
    simp
  · intro p
    apply Subtype.ext
    simp
  · intro x t
    apply Subtype.ext
    simp
  · intro x
    obtain ⟨V,hv,hc,hs,hx⟩ := small x
    exact ⟨Subtype.val ⁻¹' V,hv.preimage continuous_subtype_val,hx,
      fun _ ha _ hb => ⟨V,hv,hc,hs,ha,hb⟩,
      fun _ t ha hb => hc.lineMap_mem ha hb t.property⟩

private theorem emptyModel (X : Type) [TopologicalSpace X] [IsEmpty X] : HasModel X := by
  let : CellStructure X := ⟨fun _ => Empty, fun _ c => nomatch c⟩
  let : CWStructure X := {
    hausdorff := inferInstance
    interior_embedding := fun _ c => nomatch c
    disjoint_interiors := by intro i; exact Empty.elim i.2
    cover := by ext x; exact isEmptyElim x
    boundary_lands := fun _ c => nomatch c
    closure_finite := fun _ c => nomatch c
    weak_topology := fun A => iff_of_true (by simp [Set.eq_empty_of_isEmpty A])
      (fun _ c => nomatch c)
    attachment_quotient := by
      intro n
      apply IsOpenMap.isQuotientMap
      · intro s _
        convert isOpen_empty (X := ↥(skeletonLT X (n+1))) using 1
        ext z; exact isEmptyElim z.val
      · apply continuous_iff_continuousAt.mpr
        rintro (x|⟨c,_⟩)
        · exact isEmptyElim x.val
        · exact Empty.elim c
      · intro x
        exact isEmptyElim x.val }
  exact ⟨X, inferInstance, inferInstance, ⟨.refl X⟩⟩

private theorem retractModel {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    (x : X) (i : C(X,Y)) (r : C(Y,X)) (h : ∀ z, r (i z) = z)
    (E : LocalInterpolation Y) : HasModel X := by
  obtain ⟨A,t,c,a,ha,f,g,⟨H⟩⟩ := LocalInterpolation.pointedCWDominated E (i x)
  let : TopologicalSpace A := t
  let : CWStructure A := c
  let j : PointedMap X Y x (i x) := ⟨i,rfl⟩
  let k : PointedMap Y X (i x) x := ⟨r,h x⟩
  have H' : ((k.comp g).comp (f.comp j)).BasedHomotopy (k.comp j) :=
    (KTheoryFoundations.Topology.precomposePointedHomotopy H j).compContinuousMap r
  have eq : k.comp j = PointedMap.id x := by
    have he : r.comp i = ContinuousMap.id X := ContinuousMap.ext h
    unfold PointedMap.comp PointedMap.id
    simp only [show k.map.comp j.map = ContinuousMap.id X from he]
  rw [eq] at H'
  obtain ⟨Z,s,b,z,_,⟨e⟩⟩ := pointedCWDominance X x
    ⟨A,t,c,a,ha,f.comp j,k.comp g,⟨H'⟩⟩
  let : TopologicalSpace Z := s
  exact ⟨Z,s,b,⟨⟨e.backward.map,e.forward.map,⟨e.right.toHomotopy⟩,⟨e.left.toHomotopy⟩⟩⟩⟩

theorem bodyModel {n : ℕ} (B : Body.{0} n) (hc : CompactSpace B.X) : HasModel B.X := by
  cases isEmpty_or_nonempty B.X with
  | inl h => exact emptyModel B.X
  | inr h =>
    obtain ⟨q,f,_,_,_,e,_⟩ :=
      SmoothManifolds.FiniteProperEmbedding.exists_finite_proper_embedding B.smooth
    let := JointTopology.UnitCoverData.localContractions B
    let := e.symm.isOpenEmbedding.stronglyLocallyContractibleSpace
    have hk : IsCompact (range f) := isCompact_iff_compactSpace.mpr e.compactSpace
    obtain ⟨U,ho,hs,r,hr⟩ := P202.Duality.compact_locallyContractible_hasOpenNeighborhoodRetraction hk
      StronglyLocallyContractibleSpace.locallyContractible
    exact retractModel h.some ((ContinuousMap.inclusion hs).comp e.toHomotopyEquiv.toFun)
      (e.symm.toHomotopyEquiv.toFun.comp r) (fun z => (congrArg e.symm (hr (e z))).trans
        (e.symm_apply_apply z)) (interpolation ho)

open P202.Topology.MappingCylinder

/-- Strictify a comparison that commutes up to homotopy on a subcomplex. -/
theorem strictify {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
    [CWStructure Z] (M : Set W) (A : Subcomplex Z)
    (e : ContinuousMap.HomotopyEquiv Z W)
    (b : ContinuousMap.HomotopyEquiv A.carrier M)
    (h : (e.toFun.comp (HomotopyExtension.subcomplexInclusion A)).Homotopic
      ((ContinuousMap.subtypeVal M).comp b.toFun)) :
    LiftedTestSpec.cwPairType M := by
  obtain ⟨H⟩ := h
  obtain ⟨F,K,hK⟩ := cwHomotopyExtension Z W A e.toFun _ H
  obtain ⟨g,hl,hr⟩ := homotopyInverse_of_homotopic ⟨K.symm⟩
    ⟨e.invFun,e.left_inv,e.right_inv⟩
  refine ⟨Z,_,inferInstance,A,⟨F,g,hl,hr⟩,b,fun x => ?_⟩
  exact (H.map_one_left x).symm.trans ((hK 1 x).symm.trans (K.map_one_left x.val))

/-- A cellular approximation of the map between models gives the required
subcomplex at the bottom of its mapping cylinder. -/
theorem pairModel {W : Type} [TopologicalSpace W] (M : Set W)
    (hw : HasModel W) (hm : HasModel M) : LiftedTestSpec.cwPairType M := by
  obtain ⟨X,tx,cx,⟨a⟩⟩ := hm
  obtain ⟨Y,ty,cy,⟨b⟩⟩ := hw
  let j := (ContinuousMap.subtypeVal M).comp a.toFun
  let f := b.invFun.comp j
  obtain ⟨g,hg,⟨H⟩⟩ := cellularApproximation (emptySubcomplex X) f
    (by intro n x hx; simpa using hx.1)
  let := Cells.cwStructure g hg
  let A := bottomSubcomplex g hg
  let e : X ≃ₜ A.carrier := (bottom_closedEmbedding g).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (bottomSubcomplex_carrier g hg).symm)
  let E := (retractEquivalence g).trans b
  have h : (b.toFun.comp g).Homotopic j :=
    ((ContinuousMap.Homotopic.refl b.toFun).comp
      (show f.Homotopic g from ⟨H.toHomotopy⟩).symm).trans
        (b.right_inv.comp (ContinuousMap.Homotopic.refl j))
  apply strictify M A E (e.symm.toHomotopyEquiv.trans a)
  have he : E.toFun.comp (HomotopyExtension.subcomplexInclusion A) =
      (b.toFun.comp g).comp e.symm.toHomotopyEquiv.toFun := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun y : A.carrier => E y.val) (e.apply_symm_apply x).symm
  rw [he]
  exact h.comp (ContinuousMap.Homotopic.refl e.symm.toHomotopyEquiv.toFun)

theorem faceModel {d : ℕ} {W : Body.{0} (d+1)} {L : Closed.{0} d}
    (F : Face W L) (c : Collar L.smooth W F.map) :
    HasModel (range F.map) := by
  let := L.closed.1
  let := W.smooth.topologicalManifold.hausdorff
  have hc : Continuous F.map := by
    rw [show F.map = fun x => c.j (x,⟨0,le_rfl,c.pos⟩) from funext (fun x => (c.base x).symm)]
    exact c.product.1.continuous.comp (continuous_id.prodMk continuous_const)
  let e := (hc.isClosedEmbedding (Subtype.val_injective.comp F.embedding.2.1)).isEmbedding
  obtain ⟨X,t,s,⟨a⟩⟩ := bodyModel L.toBody L.closed.1
  exact ⟨X,t,s,⟨a.trans e.toHomeomorph.toHomotopyEquiv⟩⟩

theorem faces {d : ℕ} {L N : Closed.{0} d} (C : Cobordism L N) (_hd : 5 ≤ d)
    (T : Collared C) :
    LiftedTestSpec.cwPairType (range C.incoming.map) ∧
    LiftedTestSpec.cwPairType (range C.outgoing.map) := by
  have h := bodyModel C.W C.compact
  exact ⟨pairModel _ h (faceModel C.incoming T.left),
    pairModel _ h (faceModel C.outgoing T.right)⟩

end IndexGeometry.TOP08.MatrixFaceCW
