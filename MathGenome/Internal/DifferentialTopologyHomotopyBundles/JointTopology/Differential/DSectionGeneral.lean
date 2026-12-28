import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSectionGeneral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.ConstantRankBundles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace JointTopology.SectionResults
open SectionData SmoothManifolds BundleData BundleOperationsData Filter Topology
  MeasureTheory Set FrameData ConstantRankData ConstantRankBundles
open scoped ContDiff
set_option maxHeartbeats 800000
universe u
variable {n m r : ℕ}

private theorem patch {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsLindelof s) {P : Euclidean n → X → Prop}
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ᵐ w ∂volume, ∀ y ∈ U, P w y) :
    ∀ᵐ w ∂volume, ∀ x ∈ s, P w x := by
  choose U ho hg using h
  obtain ⟨t,ht,hc⟩ := hs.elim_nhds_subcover' U ho
  have H : ∀ᵐ w ∂volume, ∀ i ∈ t, ∀ y ∈ U i.val i.property, P w y :=
    (ae_ball_iff ht).mpr fun i _ => hg _ _
  filter_upwards [H] with w hw x hx
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hc hx)
  exact hw i hi x hy

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem sard {U : Set X} (ho : IsOpen U) (G : X → Euclidean n)
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ G x) :
    ∀ᵐ w ∂volume, ∀ x ∈ U, G x = w → Function.Surjective (fderiv ℝ G x) := by
  let e := (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv.symm
  have h := Ch04.euclidean_sard _ n (e ⁻¹' U) (G ∘ e) (ho.preimage e.continuous)
    (fun x hx => ((hg _ hx).comp x e.contDiff.contDiffAt).contDiffWithinAt)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with w hw x hx he
  subst w
  by_contra hn
  apply hw
  refine ⟨e.symm x, ⟨by simpa, ?_⟩, by simp⟩
  rw [fderiv_comp _ (by simpa using (hg x hx).differentiableAt (by simp))
    e.differentiable.differentiableAt, e.apply_symm_apply]
  exact fun hs => hn fun y => by
    obtain ⟨v,hv⟩ := hs y
    exact ⟨_,hv⟩

/-- Project each parameter onto the affine space of parameters giving a zero.
Regularity of the projected parameter forces the spatial derivative to be onto. -/
private theorem affineLocal (A : X → Euclidean n →L[ℝ] Euclidean r)
    (b : X → Euclidean r) (x : X)
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y)
    (hb : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y)
    (hs : Function.Surjective (A x)) :
    ∃ U ∈ 𝓝 x, ∀ᵐ w ∂volume, ∀ y ∈ U, b y + A y w = 0 →
      Function.Surjective (fderiv ℝ (fun z => b z + A z w) y) := by
  obtain ⟨L,hL⟩ := (A x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let R := L.toContinuousLinearMap
  let C := fun z => (A z).comp R
  have hx : (C x).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
    ext v : 1
    exact (LinearMap.congr_fun hL v).symm
  have hc (z) (hz : ContDiffAt ℝ ∞ A z) : ContDiffAt ℝ ∞ C z :=
    hz.clm_comp contDiffAt_const
  have hi : ∀ᶠ z in 𝓝 x, (C z).IsInvertible :=
    (hc x ha.self_of_nhds).continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hx)
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (ha.and (hb.and hi))
  let G := fun z : X × Euclidean n =>
    z.2 - R ((C z.1).inverse (b z.1 + A z.1 z.2))
  have hg (z : X × Euclidean n) (hz : z.1 ∈ U) : ContDiffAt ℝ ∞ G z := by
    obtain ⟨a,d,i⟩ := hU hz
    have inv : ContDiffAt ℝ ∞ (fun t : X × Euclidean n => (C t.1).inverse) z :=
      (i.contDiffAt_map_inverse.comp z.1 (hc _ a)).comp z contDiffAt_fst
    exact contDiffAt_snd.sub (R.contDiff.contDiffAt.comp z
      (inv.clm_apply
        ((d.comp z contDiffAt_fst).add ((a.comp z contDiffAt_fst).clm_apply contDiffAt_snd))))
  refine ⟨U,ho.mem_nhds hxU,?_⟩
  filter_upwards [sard (ho.preimage (continuous_fst (Y := Euclidean n))) G hg] with w hw y hy hz
  have hfix : G (y,w) = w := by simp only [G,hz,map_zero,sub_zero]
  have hsur := hw (y,w) hy hfix
  obtain ⟨a,d,i⟩ := hU hy
  have da := (a.differentiableAt (by simp)).hasFDerivAt
  have dg := ((hg (y,w) hy).differentiableAt (by simp)).hasFDerivAt
  have df := ((d.add (a.clm_apply (contDiffAt_const (c := w)))).differentiableAt
    (by simp)).hasFDerivAt
  have eq : (fun z : X × Euclidean n => A z.1 (w - G z)) =ᶠ[𝓝 (y,w)]
      (fun z => b z.1 + A z.1 w) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ho.mem_nhds hy)] with z hz'
    have hv := (hU hz').2.2
    have hri (v : Euclidean r) : A z.1 (R ((C z.1).inverse v)) = v :=
      (hv.inverse_apply_eq.mp rfl).symm
    simp only [G,map_sub,hri]
    abel
  have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ X (Euclidean n)) (y,w) := hasFDerivAt_fst
  have left := df.comp (y,w) fstD
  have right := (da.comp (y,w) fstD).clm_apply (dg.const_sub w)
  have H := left.unique (right.congr_of_eventuallyEq eq.symm)
  intro v
  obtain ⟨u,hu⟩ := hsur (-R ((C y).inverse v))
  refine ⟨u.1, ?_⟩
  have k := DFunLike.congr_fun H u
  simp [hfix,hu] at k
  exact k.trans (show C y ((C y).inverse v) = v from (i.inverse_apply_eq.mp rfl).symm)

private theorem affine (A : X → Euclidean n →L[ℝ] Euclidean r)
    (b : X → Euclidean r) :
    ∀ᵐ w ∂volume, ∀ x, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y) →
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y) → Function.Surjective (A x) →
      b x + A x w = 0 → Function.Surjective (fderiv ℝ (fun z => b z + A z w) x) := by
  let s := {x | (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y) ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y) ∧ Function.Surjective (A x)}
  have H := patch (HereditarilyLindelofSpace.isLindelof s)
    (P := fun w x => b x + A x w = 0 →
      Function.Surjective (fderiv ℝ (fun z => b z + A z w) x))
    (fun x hx => affineLocal A b x hx.1 hx.2.1 hx.2.2)
  filter_upwards [H] with w hw x a d i
  exact hw x ⟨a,d,i⟩
end

section
variable {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {E : M → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  (D : BundleData.SmoothVectorBundle S r M E)

private theorem baseOpen (i : M) : IsOpen (D.baseSet i) :=
  D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet

private theorem finiteZeros [CompactSpace M] (hr : m = r) (s : ∀ x, E x)
    (hs : BundleDefs.IsSmoothSection D s) (h : Regular D s) :
    {x | s x = 0}.Finite := by
  let Z := {x | s x = 0}
  have loc (x : M) : ∃ U ∈ 𝓝 x, (Z ∩ U).Subsingleton := by
    by_cases hx : s x = 0
    · obtain ⟨i,hi,c,hc,hx',F,hF,he,hf⟩ := h x hx
      let L := fderiv ℝ F (c x).val
      have hinj : Function.Injective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := L.toLinearMap) (by simp [ModelData.Euclidean,hr])).mpr hf
      let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hf⟩).toContinuousLinearEquiv
      have hd : HasStrictFDerivAt F (e : Euclidean m →L[ℝ] Euclidean r) (c x).val :=
        hF.hasStrictFDerivAt (by simp)
      let g := hd.toOpenPartialHomeomorph F
      have hg : (c x).val ∈ g.source := hd.mem_toOpenPartialHomeomorph_source
      have ct : ContinuousAt (fun y => (c y).val) x :=
        continuous_subtype_val.continuousAt.comp (c.continuousAt hx')
      have ht : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ (c y).val ∈ g.source ∧ (s y = 0 → F (c y).val = 0) := by
        filter_upwards [c.open_source.mem_nhds hx', ct.preimage_mem_nhds (g.open_source.mem_nhds hg),
          (baseOpen D i).mem_nhds hi,he] with y hy hy' hyi hey
        refine ⟨hy,hy',fun hz => hey.trans ?_⟩
        exact (congrArg (D.fiberCoordinates i y hyi) hz).trans (map_zero _)
      obtain ⟨U,hU,hu⟩ := ht.exists_mem
      refine ⟨U,hU,?_⟩
      rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
      exact c.injOn (hu y hy').1 (hu z hz').1 (Subtype.ext
        (g.injOn (hu y hy').2.1 (hu z hz').2.1
          (((hu y hy').2.2 hy).trans ((hu z hz').2.2 hz).symm)))
    obtain ⟨i,hi⟩ := D.covers x
    have hn : (D.trivialization i ⟨x,s x⟩).2 ≠ 0 :=
      (map_ne_zero_iff (D.fiberCoordinates i x hi) (D.fiberCoordinates i x hi).injective).mpr hx
    have ht : ∀ᶠ y in 𝓝 x, s y ≠ 0 := by
      filter_upwards [(baseOpen D i).mem_nhds hi,(hs i x hi).1.eventually_ne hn] with y hy hne
      exact fun hz => hne ((congrArg (D.fiberCoordinates i y hy) hz).trans (map_zero _))
    exact ⟨_,ht,fun _ h => (h.2 h.1).elim⟩
  choose U ho hu using loc
  obtain ⟨t,ht⟩ := CompactSpace.elim_nhds_subcover U ho
  refine (t.finite_toSet.biUnion (fun i _ => (hu i).finite)).subset ?_
  intro x hx
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (show x ∈ ⋃ i ∈ t, U i by rw [ht]; trivial)
  exact mem_iUnion₂.mpr ⟨i,hi,hx,hi'⟩

variable (s : Euclidean n → ∀ x, E x)
  (A : M → M → Euclidean n →L[ℝ] Euclidean r)

private def FrameFamily : Prop :=
  ∀ i x, x ∈ D.baseSet i → VectorSmoothAt S.smoothStructure.val (A i) x ∧
    Function.Surjective (A i x) ∧
    ∀ w, A i x w = (D.trivialization i ⟨x,s w x⟩).2

private theorem smooth (h : FrameFamily D s A) (w : Euclidean n) :
    BundleDefs.IsSmoothSection D (s w) := by
  intro i x hx
  apply ((h i x hx).1.clm_apply (VectorSmoothAt.const _ w x)).congr
  filter_upwards [(baseOpen D i).mem_nhds hx] with y hy
  exact (h i y hy).2.2 w

private theorem projected (h : FrameFamily D s A) :
    ∀ᵐ w ∂volume, Regular D (s w) := by
  let := S.topologicalManifold.secondCountable
  suffices H : ∀ᵐ w ∂volume, ∀ x ∈ (univ : Set M), s w x = 0 →
      ∃ i, x ∈ D.baseSet i ∧ ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
      ∃ F : Euclidean m → Euclidean r, ContDiffAt ℝ ∞ F (c x).val ∧
        (fun y => F (c y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,s w y⟩).2) ∧
        Function.Surjective (fderiv ℝ F (c x).val) from
    H.mono fun _ hw x => hw x trivial
  apply patch isLindelof_univ
  intro x _
  obtain ⟨i,hi⟩ := D.covers x
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨V,ho,hv,F,hF,he⟩ := (h i x hi).1.2 c hc hx
  have ct : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have ht := ((baseOpen D i).eventually_mem hi).and ((c.open_source.eventually_mem hx).and
    ((ct.eventually (ho.eventually_mem hv)).and he.eventuallyEq_nhds))
  obtain ⟨U,hU,hu⟩ := ht.exists_mem
  refine ⟨U,hU,?_⟩
  filter_upwards [affine F (fun _ => 0)] with w hw y hy hz
  obtain ⟨hyi,hyc,hyv,hey⟩ := hu y hy
  have ha : ∀ᶠ z in 𝓝 (c y).val, ContDiffAt ℝ ∞ F z :=
    (ho.eventually_mem hyv).mono fun _ hv' => hF.contDiffAt (ho.mem_nhds hv')
  refine ⟨i,hyi,c,hc,hyc,fun z => 0 + F z w,
    contDiffAt_const.add (ha.self_of_nhds.clm_apply contDiffAt_const),?_,?_⟩
  · filter_upwards [(baseOpen D i).mem_nhds hyi,hey] with z hz' hez
    rw [zero_add,show F (c z).val = A i z from hez,(h i z hz').2.2]
  · have eq : F (c y).val = A i y := hey.eq_of_nhds
    apply hw _ ha (Eventually.of_forall fun _ => contDiffAt_const)
    · rw [eq]; exact (h i y hyi).2.1
    · rw [eq,zero_add,(h i y hyi).2.2]
      exact (congrArg (D.fiberCoordinates i y hyi) hz).trans (map_zero _)

private def atTime (H : ℝ → ∀ x, E x) (t : ℝ) (x : M) : Prop :=
  ∃ i, x ∈ D.baseSet i ∧ ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
    ∃ F : ℝ × Euclidean m → Euclidean r, ContDiffAt ℝ ∞ F (t,(c x).val) ∧
      (fun z : ℝ × M => F (z.1,(c z.2).val)) =ᶠ[𝓝 (t,x)]
        (fun z => (D.trivialization i ⟨z.2,H z.1 z.2⟩).2) ∧
      (H t x = 0 → Function.Surjective (fderiv ℝ F (t,(c x).val)))

private def blend (p q v : ∀ x, E x) (u ρ : ℝ → ℝ) (t : ℝ) (x : M) : E x :=
  (1-u t) • p x + u t • q x + ρ t • v x

private theorem frameBlend (p q v : ∀ x, E x) (u ρ : ℝ → ℝ) (t : ℝ)
    (i x : M) (hi : x ∈ D.baseSet i) :
    (D.trivialization i ⟨x,blend p q v u ρ t x⟩).2 =
    (1-u t) • (D.trivialization i ⟨x,p x⟩).2 + u t • (D.trivialization i ⟨x,q x⟩).2 +
      ρ t • (D.trivialization i ⟨x,v x⟩).2 := by
  simp only [blend,← D.fiberCoordinates_apply i x hi,map_add,map_smul]

omit [TopologicalSpace M] in
private theorem blendZero (p q v : ∀ x, E x) (u ρ : ℝ → ℝ) (t : ℝ)
    (ht : u t = 0) (hz : ρ t = 0) : blend p q v u ρ t = p := by
  funext x
  simp [blend,ht,hz]

omit [TopologicalSpace M] in
private theorem blendOne (p q v : ∀ x, E x) (u ρ : ℝ → ℝ) (t : ℝ)
    (ht : u t = 1) (hz : ρ t = 0) : blend p q v u ρ t = q := by
  funext x
  simp [blend,ht,hz]

private theorem fixedSlice (p q v : ∀ x, E x) (u ρ : ℝ → ℝ)
    (hp : BundleDefs.IsSmoothSection D p) (hq : BundleDefs.IsSmoothSection D q)
    (hv : BundleDefs.IsSmoothSection D v) (hr : Regular D p)
    (hu : ContDiff ℝ ∞ u) (hd : ContDiff ℝ ∞ ρ)
    (t : ℝ) (ht : u t = 0) (hz : ρ t = 0) (x : M) :
    atTime D (blend p q v u ρ) t x := by
  obtain ⟨i,hi,c,hc,hx,P,hP,eP,hreg⟩ :
      ∃ i, x ∈ D.baseSet i ∧ ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
      ∃ P : Euclidean m → Euclidean r, ContDiffAt ℝ ∞ P (c x).val ∧
        (fun y => P (c y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,p y⟩).2) ∧
        (p x = 0 → Function.Surjective (fderiv ℝ P (c x).val)) := by
    by_cases h : p x = 0
    · obtain ⟨i,hi,c,hc,hx,P,hP,eP,hreg⟩ := hr x h
      exact ⟨i,hi,c,hc,hx,P,hP,eP,fun _ => hreg⟩
    obtain ⟨i,hi⟩ := D.covers x
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨U,ho,hU,P,hP,eP⟩ := (hp i x hi).2 c hc hx
    exact ⟨i,hi,c,hc,hx,P,hP.contDiffAt (ho.mem_nhds hU),eP,fun h' => (h h').elim⟩
  obtain ⟨U,ho,hU,Q,hQ,eQ⟩ := (hq i x hi).2 c hc hx
  obtain ⟨V,ho',hV,L,hL,eL⟩ := (hv i x hi).2 c hc hx
  let F := fun z : ℝ × Euclidean m =>
    (1-u z.1) • P z.2 + u z.1 • Q z.2 + ρ z.1 • L z.2
  have hF : ContDiffAt ℝ ∞ F (t,(c x).val) := by
    have h1 := hu.contDiffAt.comp (t,(c x).val) contDiffAt_fst
    exact (((contDiffAt_const.sub h1).smul (hP.comp (t,(c x).val) contDiffAt_snd)).add
      (h1.smul ((hQ.contDiffAt (ho.mem_nhds hU)).comp (t,(c x).val) contDiffAt_snd))).add
      ((hd.contDiffAt.comp (t,(c x).val) contDiffAt_fst).smul
        ((hL.contDiffAt (ho'.mem_nhds hV)).comp (t,(c x).val) contDiffAt_snd))
  refine ⟨i,hi,c,hc,hx,F,hF,?_,?_⟩
  · have h2 : Tendsto Prod.snd (𝓝 (t,x)) (𝓝 x) := continuous_snd.continuousAt
    filter_upwards [h2.eventually ((baseOpen D i).eventually_mem hi),
      h2.eventually eP,h2.eventually eQ,h2.eventually eL] with z hzi ep eq el
    dsimp [F] at *
    rw [frameBlend D p q v u ρ _ _ _ hzi,ep,eq,el]
  · rw [blendZero p q v u ρ t ht hz]
    intro h
    let j := fun y : Euclidean m => (t,y)
    have hj : DifferentiableAt ℝ j (c x).val := by unfold j; fun_prop
    have he : F ∘ j = P := by ext y; simp [F,j,ht,hz]
    have H := hreg h
    rw [← he, fderiv_comp _ (hF.differentiableAt (by simp)) hj] at H
    exact fun y => by
      obtain ⟨v,hv'⟩ := H y
      exact ⟨_,hv'⟩

private theorem moving (h : FrameFamily D s A) (p q : ∀ x, E x)
    (hp : BundleDefs.IsSmoothSection D p) (hq : BundleDefs.IsSmoothSection D q)
    (u ρ : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hd : ContDiff ℝ ∞ ρ) :
    ∀ᵐ w ∂volume, ∀ x ∈ (univ : Set M), ∀ t, ρ t ≠ 0 →
      atTime D (blend p q (s w) u ρ) t x := by
  let := S.topologicalManifold.secondCountable
  apply patch isLindelof_univ
  intro x _
  obtain ⟨i,hi⟩ := D.covers x
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨V,ho,hv,F,hF,he⟩ := (h i x hi).1.2 c hc hx
  obtain ⟨U,op,hpU,P,hP,eP⟩ := (hp i x hi).2 c hc hx
  obtain ⟨W,oq,hqW,Q,hQ,eQ⟩ := (hq i x hi).2 c hc hx
  let B := fun z : ℝ × Euclidean m => ρ z.1 • F z.2
  let b := fun z : ℝ × Euclidean m => (1-u z.1) • P z.2 + u z.1 • Q z.2
  have ct : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  let J := V ∩ U ∩ W
  have oj : IsOpen J := (ho.inter op).inter oq
  have ht := ((baseOpen D i).eventually_mem hi).and ((c.open_source.eventually_mem hx).and
    ((ct.eventually (oj.eventually_mem ⟨⟨hv,hpU⟩,hqW⟩)).and
      (he.eventuallyEq_nhds.and (eP.eventuallyEq_nhds.and eQ.eventuallyEq_nhds))))
  obtain ⟨O,hO,hh⟩ := ht.exists_mem
  refine ⟨O,hO,?_⟩
  filter_upwards [affine B b] with w hw y hy t ht'
  obtain ⟨hyi,hyc,hyj,ef,ep,eq⟩ := hh y hy
  let z := (t,(c y).val)
  have hs : ∀ᶠ v in 𝓝 z, ContDiffAt ℝ ∞ B v ∧ ContDiffAt ℝ ∞ b v := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (x := z)
      (oj.mem_nhds hyj)] with v hv'
    obtain ⟨⟨hf,hp'⟩,hq'⟩ := (show v.2 ∈ J from hv')
    have h1 := hu.contDiffAt.comp v contDiffAt_fst
    exact ⟨(hd.contDiffAt.comp v contDiffAt_fst).smul
      ((hF.contDiffAt (ho.mem_nhds hf)).comp v contDiffAt_snd),
      ((contDiffAt_const.sub h1).smul ((hP.contDiffAt (op.mem_nhds hp')).comp v
        contDiffAt_snd)).add (h1.smul ((hQ.contDiffAt (oq.mem_nhds hq')).comp v contDiffAt_snd))⟩
  have H : (fun l : ℝ × M => b (l.1,(c l.2).val) + B (l.1,(c l.2).val) w) =ᶠ[𝓝 (t,y)]
      (fun l => (D.trivialization i ⟨l.2,blend p q (s w) u ρ l.1 l.2⟩).2) := by
    have h2 : Tendsto Prod.snd (𝓝 (t,y)) (𝓝 y) := continuous_snd.continuousAt
    filter_upwards [h2.eventually ((baseOpen D i).eventually_mem hyi),
      h2.eventually ef,h2.eventually ep,h2.eventually eq] with l hl hf hp' hq'
    dsimp [B,b] at hf hp' hq' ⊢
    rw [frameBlend D p q (s w) u ρ _ _ _ hl,hf,hp',hq']
    exact congrArg (_ + ·) (congrArg (ρ l.1 • ·) ((h i l.2 hl).2.2 w))
  refine ⟨i,hyi,c,hc,hyc,fun l => b l + B l w,
    hs.self_of_nhds.2.add (hs.self_of_nhds.1.clm_apply contDiffAt_const),H,?_⟩
  intro hz
  apply hw z (hs.mono fun _ h' => h'.1) (hs.mono fun _ h' => h'.2)
  · intro v
    obtain ⟨k,hk⟩ := (h i y hyi).2.1 ((ρ t)⁻¹ • v)
    refine ⟨k,?_⟩
    change ρ t • F (c y).val k = v
    rw [show F (c y).val = A i y from ef.eq_of_nhds,hk,smul_inv_smul₀ ht']
  · exact H.eq_of_nhds.trans ((congrArg (D.fiberCoordinates i y hyi) hz).trans (map_zero _))

private theorem interpolate (h : FrameFamily D s A) (p q : ∀ x, E x)
    (hp : BundleDefs.IsSmoothSection D p) (hq : BundleDefs.IsSmoothSection D q)
    (rp : Regular D p) (rq : Regular D q) :
    ∃ (u ρ : ℝ → ℝ) (w : Euclidean n),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ ρ ∧
      (∀ t, u t ∈ Icc (0 : ℝ) 1 ∧ ρ t = u t * (1-u t)) ∧
      (∃ δ : ℝ, 0 < δ ∧ (∀ t ≤ δ, u t = 0) ∧ (∀ t ≥ 1-δ, u t = 1)) ∧
      Relative D p q (blend p q (s w) u ρ) := by
  let u := fun t : ℝ => Real.smoothTransition (3*t-1)
  let ρ := fun t => u t * (1-u t)
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hd : ContDiff ℝ ∞ ρ := hu.mul (contDiff_const.sub hu)
  have h0 (t : ℝ) (ht : t ≤ 1/3) : u t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 (t : ℝ) (ht : t ≥ 1-1/3) : u t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨w,hw⟩ := (moving D s A h p q hp hq u ρ hu hd).exists
  have l (t : ℝ) (ht : t ≤ 1/3) : blend p q (s w) u ρ t = p :=
    blendZero _ _ _ _ _ _ (h0 t ht) (by simp [ρ,h0 t ht])
  have r' (t : ℝ) (ht : t ≥ 1-1/3) : blend p q (s w) u ρ t = q :=
    blendOne _ _ _ _ _ _ (h1 t ht) (by simp [ρ,h1 t ht])
  refine ⟨u,ρ,w,hu,hd,fun t => ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,rfl⟩,
    ⟨1/3,by norm_num,h0,h1⟩,?_,⟨1/3,by norm_num,l,r'⟩,?_⟩
  · intro t _ x
    by_cases hz : ρ t = 0
    · rcases mul_eq_zero.mp hz with ht | ht
      · exact fixedSlice D p q (s w) u ρ hp hq (smooth D s A h w) rp hu hd t ht hz x
      have eq : blend p q (s w) u ρ = blend q p (s w) (fun a => 1-u a) ρ := by
        funext a y
        simp only [blend,sub_sub_cancel,add_comm ((1-u a) • p y)]
      rw [eq]
      exact fixedSlice D q p (s w) _ ρ hq hp (smooth D s A h w) rq
        (contDiff_const.sub hu) hd t ht hz x
    exact hw x trivial t hz
  · rw [l 0 (by norm_num),r' 1 (by norm_num)]
    exact ⟨rp,rq,rfl,rfl⟩

end

private theorem frameSurj {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {E F : M → Type u} {ι : Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
    (P : BundleData.SmoothVectorBundle S n ι E) (D : BundleData.SmoothVectorBundle S r M F)
    (L : ConstantRankData.SmoothBundleMorphism P D) (e : ι)
    (he : ∀ x, x ∈ P.baseSet e)
    (sur : ∀ x, Function.Surjective (L.linearMap x)) :
    FrameFamily D (fun w x => L.linearMap x ((P.fiberCoordinates e x (he x)).symm w))
      (morphismMatrix P D L e) := by
  intro i x hi
  refine ⟨morphismMatrix_smoothAt P D L e i x (he x) hi,?_,?_⟩
  · intro v
    obtain ⟨y,hy⟩ := (D.fiberCoordinates i x hi).surjective v
    obtain ⟨z,hz⟩ := sur x y
    refine ⟨P.fiberCoordinates e x (he x) z,?_⟩
    rw [morphismMatrix_apply P D L e i x (he x) hi,LinearEquiv.symm_apply_apply,hz,hy]
  · exact morphismMatrix_apply P D L e i x (he x) hi

private theorem quotientFrame {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {E : M → Type u} {ι : Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean n) E)]
    (P : BundleData.SmoothVectorBundle S n ι E)
    (K : ∀ x, Submodule ℝ (E x)) (Q : QuotientData.SmoothQuotient.{u,u,u,u,u} P K m)
    (e : ι) (he : ∀ x, x ∈ P.baseSet e) :
    letI := Q.topology
    ∃ A, FrameFamily Q.bundle (fun w x => QuotientData.quotientProjection K x
      ((P.fiberCoordinates e x (he x)).symm w)) A := by
  let := Q.topology
  let L : ConstantRankData.SmoothBundleMorphism P Q.bundle :=
    ⟨QuotientData.quotientProjection K,Q.projection_smooth⟩
  exact ⟨_,frameSurj P Q.bundle L e he (fun x => (K x).mkQ_surjective)⟩

section
variable {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}
    (B : NormalBundle S T f) (e : TangentIndex T) (he : e.val.source = univ)

set_option maxHeartbeats 800000 in
private theorem spanning :
    letI := (normal B).topology
    ∃ A, FrameFamily (normal B).bundle (project B e he) A := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := B.quotient.topology
  let P := B.pullback.space.bundle
  have ha (x : M) : f x ∈ B.ambientRealization.space.bundle.baseSet e := by
    rw [B.ambientRealization.baseSet,he]; trivial
  have hx (x : M) : x ∈ P.baseSet e := by
    unfold P
    rw [B.pullback.baseSet]
    exact ha x
  have H := quotientFrame P (fun p => LinearMap.range (B.differential p)) B.quotient e hx
  have hE (x : M) : P.fiberCoordinates e x (hx x) =
      B.ambientTangent.fiberCoordinates.equiv e.val e.property (f x) (by rw [he]; trivial) := by
    ext v : 1
    exact (B.pullback.coordinates e x (ha x) v).trans
      (B.ambientRealization.coordinates e (f x) (by rw [he]; trivial) v)
  simp only [hE] at H
  exact H
end
set_option maxHeartbeats 2000000 in
theorem general : generalType.{u} := by
  intro m a M N _ _ S T f _ hc _ B e he
  let := hc.1
  let := (normal B).topology
  let D := (normal B).bundle
  obtain ⟨A,h⟩ := spanning B e he
  constructor
  · obtain ⟨w,hw⟩ := (projected D _ A h).exists
    have hs := smooth D _ A h w
    exact ⟨w,hs,hw,finiteZeros D (by omega) _ hs hw⟩
  · intro p q hp hq
    exact interpolate D _ A h p.val q.val p.property q.property hp hq
end JointTopology.SectionResults
