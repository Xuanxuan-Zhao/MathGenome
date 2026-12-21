import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometryFrames

open scoped Manifold ContDiff Bundle Topology
open Bundle Set Filter TopologicalSpace
open Specs.GeoEleven.FrameCharts

namespace GeoEleven.FrameCharts

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I[" E "]" => 𝓘(ℝ, E)
local notation "T[" E "," M "]" => (TangentSpace I[E] : M → Type _)
local notation "L[" E "]" => (E →L[ℝ] E)
local notation "B[" E "]" => (frameModel E)

private abbrev fiberChart (x : M) := trivializationAt E T[E,M] x

private theorem hom_coordinates (x y : M) (v : E →L[ℝ] T[E,M] y) :
    ContinuousLinearMap.inCoordinates E (Bundle.Trivial M E) E T[E,M] x y x y v =
      ((fiberChart x).continuousLinearMapAt ℝ y).comp v := by
  simp [ContinuousLinearMap.inCoordinates, Bundle.Trivial.fiberBundle_trivializationAt']

private theorem coord_invertible_iff (x : M) (v : FrameHom E M)
    (hx : v.1 ∈ (fiberChart (E := E) x).baseSet) :
    (((trivializationAt L[E] (fun y : M => Bundle.Trivial M E y →L[ℝ] T[E,M] y) x) v).2).IsInvertible
      ↔ v.2.IsInvertible := by
  rw [hom_trivializationAt_apply, hom_coordinates]
  let c := (fiberChart x).continuousLinearEquivAt ℝ v.1 hx
  rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hx]
  exact ContinuousLinearMap.isInvertible_equiv_comp

theorem frameSet_isOpen : frameSet_isOpenType := by
  intro E M _ _ _ _ _ _
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [isOpen_iff_mem_nhds]
  intro v hv
  let e := trivializationAt L[E] (fun y : M => Bundle.Trivial M E y →L[ℝ] T[E,M] y) v.1
  have he : v ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hc : ContinuousAt (fun w : FrameHom E M => (e w).2) v :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds he)).snd
  have hcoord : (e v).2.IsInvertible :=
    (coord_invertible_iff v.1 v (FiberBundle.mem_baseSet_trivializationAt' v.1)).2 hv
  have hn := hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hcoord)
  have hb : ∀ᶠ w : FrameHom E M in 𝓝 v, w.1 ∈ (fiberChart (E := E) v.1).baseSet :=
    (FiberBundle.continuous_proj L[E] (fun y : M => Bundle.Trivial M E y →L[ℝ] T[E,M] y)).continuousAt.preimage_mem_nhds
      ((fiberChart (E := E) v.1).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' v.1))
  filter_upwards [hn, hb] with w hw hb
  exact (coord_invertible_iff v.1 w hb).1 hw

theorem frameEquiv : frameEquivType := by
  intro E M _ _ _ _
  let f : linearFrameBundle (M := M) 𝓘(ℝ, E) → frameSet E M :=
    fun v => ⟨⟨v.1, v.2.toContinuousLinearMap⟩, ⟨v.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, v⟩ ⟨y, w⟩ h
      have hbase : x = y := congrArg (fun z : frameSet E M => z.val.1) h
      subst y
      have hlin : v.toContinuousLinearMap = w.toContinuousLinearMap := by
        exact heq_iff_eq.mp (Bundle.TotalSpace.mk.inj (congrArg Subtype.val h)).2
      exact congrArg (Sigma.mk x) (ContinuousLinearEquiv.coe_injective hlin)
    · rintro ⟨⟨x, v⟩, hv⟩
      obtain ⟨d, hd⟩ := hv
      exact ⟨⟨x, d⟩, Subtype.ext (congrArg (Bundle.TotalSpace.mk x) hd)⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

private theorem bundle_t2 {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [T2Space X] [T2Space F] {V : X → Type*} [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] :
    T2Space (TotalSpace F V) := by
  rw [t2Space_iff_nhds]
  intro v w hne
  by_cases hb : v.1 = w.1
  · let e := trivializationAt F V v.1
    have hv : v ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have hw : w ∈ e.source := e.mem_source.mpr
      (hb ▸ (FiberBundle.mem_baseSet_trivializationAt F V v.1))
    have hn : e v ≠ e w := fun hn => hne (e.injOn hv hw hn)
    obtain ⟨U, W, hU, hW, hd⟩ := t2_separation_nhds hn
    refine ⟨e.source ∩ e ⁻¹' U, inter_mem (e.open_source.mem_nhds hv) ?_,
      e.source ∩ e ⁻¹' W, inter_mem (e.open_source.mem_nhds hw) ?_, ?_⟩
    · exact (e.continuousOn.continuousAt (e.open_source.mem_nhds hv)).preimage_mem_nhds hU
    · exact (e.continuousOn.continuousAt (e.open_source.mem_nhds hw)).preimage_mem_nhds hW
    · exact (hd.preimage e).mono inter_subset_right inter_subset_right
  · obtain ⟨U, W, hU, hW, hd⟩ := t2_separation_nhds hb
    let πV := TotalSpace.proj (F := F) (E := V)
    have hc : Continuous πV := FiberBundle.continuous_proj F V
    exact ⟨πV ⁻¹' U, hc.continuousAt.preimage_mem_nhds hU,
      πV ⁻¹' W, hc.continuousAt.preimage_mem_nhds hW, hd.preimage πV⟩

private theorem bundle_secondCountable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [SecondCountableTopology X] [SecondCountableTopology F] {V : X → Type*}
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] :
    SecondCountableTopology (TotalSpace F V) := by
  let e := trivializationAt F V
  have hc : (⋃ x, (e x).baseSet) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨x, FiberBundle.mem_baseSet_trivializationAt F V x⟩
  obtain ⟨s, hs, hcover⟩ := isOpen_iUnion_countable (fun x => (e x).baseSet)
    (fun x => (e x).open_baseSet)
  let : Countable s := hs.to_subtype
  have (x : s) : SecondCountableTopology ((e x.val).source) :=
    (e x.val).toOpenPartialHomeomorph.secondCountableTopology_source
  refine secondCountableTopology_of_countable_cover (U := fun x : s => (e x.val).source)
    (fun x => (e x.val).open_source) (eq_univ_of_forall fun v => ?_)
  have hv : v.1 ∈ ⋃ x ∈ s, (e x).baseSet := by rw [hcover, hc]; trivial
  obtain ⟨x, hx, hv⟩ := mem_iUnion₂.mp hv
  exact mem_iUnion.mpr ⟨⟨x, hx⟩, (e x).mem_source.mpr hv⟩

theorem frameGeometry : frameGeometryType := by
  intro E M _ _ _ _ _ _ _ _ h
  let : T2Space (FrameHom E M) := bundle_t2
  let : SecondCountableTopology (FrameHom E M) := bundle_secondCountable
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem smooth_frame_inclusion [FiniteDimensional ℝ E] (h : IsOpen (frameSet E M)) :
    ContMDiff B[E] B[E] ∞ (Subtype.val : frameOpen h → FrameHom E M) :=
  contMDiff_subtype_val

private theorem smooth_frame_base [FiniteDimensional ℝ E] (h : IsOpen (frameSet E M)) :
    ContMDiff B[E] I[E] ∞ (fun v : frameOpen h => v.val.1) :=
  (Bundle.contMDiff_proj (IB := I[E]) (fun y : M => Bundle.Trivial M E y →L[ℝ] T[E,M] y)).comp (smooth_frame_inclusion h)

theorem frameProjection_smooth : frameProjection_smoothType := by
  intro E M _ _ _ _ _ _ h
  refine ⟨smooth_frame_base h, smooth_frame_inclusion h, fun a v => ?_⟩
  rw [contMDiffAt_totalSpace]
  refine ⟨smooth_frame_base h v, ?_⟩
  have hv := (contMDiffAt_hom_bundle (Subtype.val : frameOpen h → FrameHom E M)).mp
    (smooth_frame_inclusion h v)
  have hm := (hv.2.clm_apply (contMDiffAt_const (c := a)))
  simp only [hom_coordinates, ContinuousLinearMap.comp_apply] at hm
  apply hm.congr_of_eventuallyEq
  filter_upwards [(smooth_frame_base h v).continuousAt.preimage_mem_nhds
    ((fiberChart (E := E) v.val.1).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' v.val.1))] with w hw
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hw _).symm

private theorem spatial_derivative_smooth {A P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace P] [ChartedSpace A P] [IsManifold I[A] ∞ P] {f : P × M → M} {q₀ : P × M}
    (hf : ContMDiffAt (I[A].prod I[E]) I[E] ∞ f q₀) :
    ContMDiffAt (I[A].prod I[E]) I[L[E]] ∞
      (inTangentCoordinates I[E] I[E] Prod.snd f
        (fun q : P × M => mfderiv I[E] I[E] (fun y => f (q.1, y)) q.2) q₀) q₀ := by
  let k : (P × M) × M → P × M := fun q => (q.1.1, q.2)
  have hk : ContMDiff ((I[A].prod I[E]).prod I[E]) (I[A].prod I[E]) ∞ k :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hd : ContMDiffAt ((I[A].prod I[E]).prod I[E]) I[E] ∞
      (Function.uncurry (fun (q : P × M) (y : M) => f (q.1, y))) (q₀, q₀.2) :=
    hf.comp (q₀, q₀.2) (hk _)
  exact ContMDiffAt.mfderiv (fun (q : P × M) (y : M) => f (q.1, y)) Prod.snd
    hd (contMDiff_snd q₀) (by simp)

set_option maxHeartbeats 900000 in
theorem familyLift_smooth : familyLift_smoothType := by
  intro A P E M _ _ _ _ _ _ _ _ _ _ _ h U f hi hf
  let D := familyDomain h U
  let K := I[A].prod B[E]
  let qmap : D → P × M := fun q => (q.val.1, q.val.2.val.1)
  have hcoe : ContMDiff K K ∞ (Subtype.val : D → P × frameOpen h) := contMDiff_subtype_val
  have hparam : ContMDiff K I[A] ∞ (fun q : D => q.val.1) :=
    contMDiff_fst.comp hcoe
  have hframe : ContMDiff K B[E] ∞ (fun q : D => q.val.2.val) :=
    (smooth_frame_inclusion h).comp (contMDiff_snd.comp hcoe)
  have hqmap : ContMDiff K (I[A].prod I[E]) ∞ qmap :=
    hparam.prodMk ((smooth_frame_base h).comp (contMDiff_snd.comp hcoe))
  intro q₀
  apply (ContMDiffAt.subtypeVal_comp_iff (frameOpen h) _ _).mp
  rw [contMDiffAt_hom_bundle]
  have hf₀ : ContMDiffAt (I[A].prod I[E]) I[E] ∞ f (qmap q₀) :=
    (hf (qmap q₀) q₀.property).contMDiffAt (U.isOpen.mem_nhds q₀.property)
  have hbase : ContMDiffAt K I[E] ∞ (f ∘ qmap) q₀ :=
    hf₀.comp q₀ (hqmap q₀)
  refine ⟨hbase, ?_⟩
  have hmatrix := ((contMDiffAt_hom_bundle (fun q : D => q.val.2.val)).mp (hframe q₀)).2
  simp only [hom_coordinates] at hmatrix
  have hderiv := (spatial_derivative_smooth hf₀).comp q₀ (hqmap q₀)
  apply (hderiv.clm_comp hmatrix).congr_of_eventuallyEq
  have hs : ∀ᶠ q in 𝓝 q₀, (qmap q).2 ∈ (fiberChart (E := E) (qmap q₀).2).baseSet :=
    (hqmap q₀).continuousAt.snd.preimage_mem_nhds
      ((fiberChart (E := E) (qmap q₀).2).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (qmap q₀).2))
  filter_upwards [hs] with q hq
  change ContinuousLinearMap.inCoordinates E (Bundle.Trivial M E) E T[E,M]
      (f (qmap q₀)) (f (qmap q)) (f (qmap q₀)) (f (qmap q))
      ((mfderiv I[E] I[E] (fun y => f ((qmap q).1, y)) (qmap q).2).comp q.val.2.val.2) =
    (inTangentCoordinates I[E] I[E] Prod.snd f
      (fun z : P × M => mfderiv I[E] I[E] (fun y => f (z.1, y)) z.2) (qmap q₀) (qmap q)).comp
      (((fiberChart (E := E) (qmap q₀).2).continuousLinearMapAt ℝ (qmap q).2).comp q.val.2.val.2)
  rw [hom_coordinates]
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  rw [← Trivialization.coe_continuousLinearEquivAt_eq' (fiberChart (E := E) (qmap q₀).2) hq,
    ← Trivialization.symm_continuousLinearEquivAt_eq' (fiberChart (E := E) (qmap q₀).2) hq]
  apply ContinuousLinearMap.ext
  intro a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem diffeomorphLift_smooth : diffeomorphLift_smoothType := by
  intro E M _ _ _ _ _ _ h f hi
  let U : Opens (ℝ × M) := ⊤
  let f' : ℝ × M → M := fun p => f p.2
  have hf : ContMDiff (I[ℝ].prod I[E]) I[E] ∞ f' :=
    f.contMDiff.comp contMDiff_snd
  have hf' (q : ℝ × M) (_ : q ∈ U) :
      (mfderiv I[E] I[E] (fun x => f' (q.1, x)) q.2).IsInvertible :=
    f.isInvertible_mfderiv (by simp)
  let lift (v : frameOpen h) : familyDomain h U := ⟨(0, v), by
    change (0, v.val.1) ∈ U
    trivial⟩
  have hl : ContMDiff B[E] (I[ℝ].prod B[E]) ∞ lift := by
    intro v
    apply (ContMDiffAt.subtypeVal_comp_iff (familyDomain h U) lift v).mp
    exact (contMDiff_const.prodMk contMDiff_id) v
  refine ⟨(familyLift_smooth h U f' hf' hf.contMDiffOn).comp hl, ?_⟩
  intro e he v
  apply Subtype.ext
  rw [he]
  change Bundle.TotalSpace.mk (F := L[E]) (E := fun x : M => Bundle.Trivial M E x →L[ℝ] T[E,M] x)
    (f v.1) ((v.2.trans (f.mfderivToContinuousLinearEquiv (by simp) v.1)).toContinuousLinearMap) = _
  show _ = Bundle.TotalSpace.mk _ _
  have hv : (e v).val = ⟨v.1, v.2.toContinuousLinearMap⟩ := he v
  change _ = (fun w : FrameHom E M =>
    (⟨f w.1, (mfderiv I[E] I[E] f w.1).comp w.2⟩ : FrameHom E M)) (e v).val
  rw [hv]
  rfl

theorem pushFrame_comp : pushFrame_compType := by
  intro E M _ _ _ _ _ _ h f g v hf hg hi hj hk
  apply Subtype.ext
  change Bundle.TotalSpace.mk (F := L[E]) (E := fun y : M => Bundle.Trivial M E y →L[ℝ] T[E,M] y) (g (f v.val.1))
    ((mfderiv I[E] I[E] (g ∘ f) v.val.1).comp v.val.2) =
    Bundle.TotalSpace.mk (g (f v.val.1))
      ((mfderiv I[E] I[E] g (f v.val.1)).comp ((mfderiv I[E] I[E] f v.val.1).comp v.val.2))
  rw [mfderiv_comp _ hg hf, ContinuousLinearMap.comp_assoc]

/-- A germ of an inverse gives the inverse identity at the lifted frame. -/
theorem pushFrame_local_inverse : pushFrame_local_inverseType := by
  intro E M _ _ _ _ _ _ h f g v hf hg hgf hi hj
  have hbase : g (f v.val.1) = v.val.1 :=
    mem_of_mem_nhds (s := {x | (g ∘ f) x = id x}) hgf
  have hcomp : (mfderiv I[E] I[E] g (f v.val.1)).comp (mfderiv I[E] I[E] f v.val.1) =
      ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp _ hg hf, hgf.mfderiv_eq, mfderiv_id]
    ext a
    rfl
  apply Subtype.ext
  refine Bundle.TotalSpace.ext hbase ?_
  apply heq_of_eq
  change (mfderiv I[E] I[E] g (f v.val.1)).comp
    ((mfderiv I[E] I[E] f v.val.1).comp v.val.2) = v.val.2
  apply ContinuousLinearMap.ext
  intro a
  exact DFunLike.congr_fun hcomp (v.val.2 a)

/-- Jointly smooth families whose slices are local diffeomorphisms lift smoothly. -/
theorem localDiffeomorphFamilyLift_smooth {A P : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [TopologicalSpace P] [ChartedSpace A P] [IsManifold I[A] ∞ P]
    [FiniteDimensional ℝ E]
    (h : IsOpen (frameSet E M)) (U : Opens (P × M)) (f : P × M → M)
    (hf : ContMDiffOn (I[A].prod I[E]) I[E] ∞ f U)
    (hloc : ∀ q ∈ U, IsLocalDiffeomorphAt I[E] I[E] ∞ (fun x => f (q.1, x)) q.2) :
    ContMDiff (I[A].prod B[E]) B[E] ∞
      (familyLift h U f (fun q hq => (hloc q hq).isInvertible_mfderiv (by simp))) :=
  familyLift_smooth h U f _ hf

theorem frameLift_id : frameLift_idType := by
  intro E M _ _ _ _
  funext v
  obtain ⟨x, v⟩ := v
  change Sigma.mk x (v.trans _) = Sigma.mk x v
  congr 1
  apply ContinuousLinearEquiv.ext
  funext a
  change mfderiv I[E] I[E] id x (v a) = v a
  rw [mfderiv_id]
  rfl

theorem frameLift_comp : frameLift_compType := by
  intro E M _ _ _ _ f g
  funext v
  obtain ⟨x, v⟩ := v
  change Sigma.mk (β := fun y : M => E ≃L[ℝ] T[E,M] y) (g (f x)) (v.trans ((f.trans g).mfderivToContinuousLinearEquiv (by simp) x)) =
    Sigma.mk (g (f x)) ((v.trans (f.mfderivToContinuousLinearEquiv (by simp) x)).trans
      (g.mfderivToContinuousLinearEquiv (by simp) (f x)))
  congr 1
  apply ContinuousLinearEquiv.ext
  funext a
  change mfderiv I[E] I[E] (g ∘ f) x (v a) =
    mfderiv I[E] I[E] g (f x) (mfderiv I[E] I[E] f x (v a))
  rw [mfderiv_comp _ (g.contMDiff.mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp))]
  rfl

theorem frameLift_inverse : frameLift_inverseType := by
  intro E M _ _ _ _ f
  constructor
  · intro v
    change (diffeomorphFrameLift f.symm ∘
      diffeomorphFrameLift f) v = v
    rw [← frameLift_comp f f.symm, Diffeomorph.self_trans_symm, frameLift_id]
    rfl
  · intro v
    change (diffeomorphFrameLift f ∘
      diffeomorphFrameLift f.symm) v = v
    rw [← frameLift_comp f.symm f, Diffeomorph.symm_trans_self, frameLift_id]
    rfl

end
end GeoEleven.FrameCharts
