import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof
namespace JointTopology.Differential
open SmoothManifolds FiniteRegularity MorseData Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
universe u
variable {n l : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {p : M} {c : ModelChart n a M}

private def readBlock (e : Fin n ↪ Fin l) : Euclidean l →L[ℝ] Euclidean n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

private def insertBlock (e : Fin n ↪ Fin l) : Euclidean n →L[ℝ] Euclidean l :=
  ∑ j, (ContinuousLinearMap.single ℝ (fun _ : Fin l => ℝ) (e j)).comp
    (ContinuousLinearMap.proj j)

private lemma read_insert (e : Fin n ↪ Fin l) (x : Euclidean n) :
    readBlock e (insertBlock e x) = x := by
  ext i
  change insertBlock e x (e i) = _
  simp [insertBlock, sum_apply, Finset.sum_apply, Pi.single_apply,
    e.injective.eq_iff]

private def coords : (Euclidean n →L[ℝ] ℝ) →L[ℝ] Euclidean n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

private def pert (G : Euclidean n → ℝ) (H : Fin l → Euclidean n → ℝ)
    (t : Euclidean l) (y : Euclidean n) := G y + ∑ i, t i * H i y

private lemma shift (G : Euclidean n → ℝ) (H : Fin l → Euclidean n → ℝ)
    (e : Fin n ↪ Fin l) (he : ∀ j y, H (e j) y = y j)
    (t : Euclidean l) (x y : Euclidean n)
    (hd : DifferentiableAt ℝ (pert G H t) y) :
    coords (fderiv ℝ (pert G H (t + insertBlock e x)) y) =
      coords (fderiv ℝ (pert G H t) y) + x := by
  let L : Euclidean n →L[ℝ] ℝ := ∑ j, x j • ContinuousLinearMap.proj j
  have eq : pert G H (t + insertBlock e x) = fun z => pert G H t z + L z := by
    funext z
    simp only [pert, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← add_assoc]
    congr 1
    simp only [insertBlock, sum_apply, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Pi.single_apply, ite_mul, he, L, sum_apply]
  rw [eq, (hd.hasFDerivAt.fun_add L.hasFDerivAt).fderiv, map_add]
  congr 1
  ext j
  change L (Pi.single j 1) = x j
  simp [L, sum_apply, Pi.single_apply]

private lemma regularValues (F : Euclidean l → Euclidean l) :
    ∀ᵐ t ∂volume, ∀ z, DifferentiableAt ℝ F z → F z = t →
      Function.Injective (fderiv ℝ F z) := by
  let s := {z | DifferentiableAt ℝ F z ∧ (fderiv ℝ F z).det = 0}
  have h : volume (F '' s) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ F)
      volume (fun _ hx => hx.1.hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  filter_upwards [ae_iff.mpr (show volume {t | ¬ t ∉ F '' s} = 0 by simpa only [not_not, ofPred_mem_eq] using h)]
    with t ht
  intro z hd hz
  exact ((fderiv ℝ F z).toContinuousLinearEquivOfDetNeZero
    (fun he => ht ⟨z, ⟨hd,he⟩, hz⟩)).injective

private lemma pertSmooth (G : Euclidean n → ℝ) (H : Fin l → Euclidean n → ℝ)
    (t : Euclidean l) {W : Set (Euclidean n)} (hg : ContDiffOn ℝ ∞ G W)
    (hh : ∀ i, ContDiffOn ℝ ∞ (H i) W) :
    ContDiffOn ℝ ∞ (pert G H t) W :=
  hg.add (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hh i))

-- Replace the selected parameter block by a spatial variable. Subtracting the
-- gradient in this block solves the critical point equation.
private lemma euclideanPerturbations (G : Euclidean n → ℝ) (H : Fin l → Euclidean n → ℝ)
    (e : Fin n ↪ Fin l) (he : ∀ j y, H (e j) y = y j) :
    ∀ᵐ t ∂volume, ∀ (x : Euclidean n) (W : Set (Euclidean n)), IsOpen W → x ∈ W →
      ContDiffOn ℝ ∞ G W → (∀ i, ContDiffOn ℝ ∞ (H i) W) →
      fderiv ℝ (pert G H t) x = 0 → IsNonsingular (chartHessian (pert G H t) x) := by
  let A := readBlock e
  let B := insertBlock e
  let F := fun z => z - B (coords (fderiv ℝ (pert G H z) (A z)))
  filter_upwards [regularValues F] with t ht
  intro x W ho hx hg hh hc
  -- choose the origin of the affine slice at A t
  let J := fun y => t + B (y - A t)
  have hj (y) : A (J y) = y := by simp [J,A,B,read_insert]
  have hs := pertSmooth G H t hg hh
  have eq : F ∘ J =ᶠ[𝓝 x] fun y => t - B (coords (fderiv ℝ (pert G H t) y)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [Function.comp_apply, F, hj]
    rw [show J y = t + insertBlock e (y - A t) from rfl,
      shift G H e he t _ y ((hs.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)),
      map_add]
    change t + B (y - A t) - (B _ + B (y - A t)) = _
    abel
  have hz : F (J x) = t := by
    simpa [hc] using eq.eq_of_nhds
  have joint : ContDiffAt ℝ ∞ (Function.uncurry (pert G H)) (J x, A (J x)) := by
    rw [hj]
    exact ((hg.contDiffAt (ho.mem_nhds hx)).comp _ contDiffAt_snd).add
      (ContDiffAt.sum fun i _ =>
        ((ContinuousLinearMap.proj i : Euclidean l →L[ℝ] ℝ).contDiff.contDiffAt.comp _
          contDiffAt_fst).mul (((hh i).contDiffAt (ho.mem_nhds hx)).comp _ contDiffAt_snd))
  have d : DifferentiableAt ℝ F (J x) := by
    have hD := (joint.fderiv (f := pert G H) (g := A) (m := 1)
      A.contDiff.contDiffAt (by simp)).differentiableAt (by simp)
    exact differentiableAt_id.sub (B.differentiableAt.comp _ (coords.differentiableAt.comp _ hD))
  have dj : HasFDerivAt J B x := by
    exact ((B.hasFDerivAt (x := x - A t)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (A t))).const_add t
  have dd := (((hs.contDiffAt (ho.mem_nhds hx)).fderiv_right
    (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have key := (d.hasFDerivAt.comp x dj).unique
    (((B.hasFDerivAt.comp x (coords.hasFDerivAt.comp x dd)).const_sub t).congr_of_eventuallyEq eq)
  intro v hv
  have zero : chartHessian (pert G H t) x v = 0 := ContinuousLinearMap.ext hv
  have hB : B v = 0 := by
    apply ht _ d hz
    rw [map_zero]
    have hk := DFunLike.congr_fun key v
    unfold chartHessian at zero
    simpa [zero] using hk
  simpa [A,B,read_insert] using congrArg A hB

private lemma extendScalar {g : M → ℝ} (hg : IsSmoothReal S g)
    (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    ∃ G, IsChartExtension S g p c G := by
  obtain ⟨W,ho,hx,F,hF,he⟩ := (hg p).2 c hc hp
  refine ⟨fun y => F y 0,hc,hp,W,ho,hx,?_,?_⟩
  · exact (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 1)).comp_contDiffOn hF
  · filter_upwards [he] with q hq using congrFun hq 0

private lemma coordinateExt {g : M → ℝ} (hc : c ∈ S.smoothStructure.val)
    (hp : p ∈ c.source) (j : Fin n) (he : (fun q => (c q).val j) =ᶠ[𝓝 p] g) :
    IsChartExtension S g p c (fun y => y j) :=
  ⟨hc,hp,univ,isOpen_univ,mem_univ _,(contDiff_apply ℝ (fun _ => ℝ) j).contDiffOn,he⟩

private lemma nearbyExt {g : M → ℝ} {G : Euclidean n → ℝ}
    (hg : IsChartExtension S g p c G) :
    ∀ᶠ q in 𝓝 p, IsChartExtension S g q c G := by
  rcases hg with ⟨hc,hp,W,ho,hx,hG,he⟩
  have h := continuous_subtype_val.continuousAt.comp (c.continuousAt hp)
  filter_upwards [c.open_source.mem_nhds hp,h.preimage_mem_nhds (ho.mem_nhds hx),
    eventually_eventually_nhds.mpr he] with q hq hW eq
  exact ⟨hc,hq,W,ho,hW,hG,eq⟩

private def Good (S : Manifold n a M) (g : M → ℝ) (h : Fin l → M → ℝ)
    (t : Euclidean l) (p : M) : Prop :=
  let f := fun x => g x + ∑ i, t i * h i x
  IsCritical S f p → IsNondegenerateCritical S f p

private lemma goodAt {g : M → ℝ} {h : Fin l → M → ℝ}
    {G : Euclidean n → ℝ} {H : Fin l → Euclidean n → ℝ}
    (hg : IsChartExtension S g p c G) (hh : ∀ i, IsChartExtension S (h i) p c (H i))
    (t : Euclidean l)
    (ht : ∀ (x : Euclidean n) (W : Set (Euclidean n)), IsOpen W → x ∈ W →
      ContDiffOn ℝ ∞ G W → (∀ i, ContDiffOn ℝ ∞ (H i) W) →
      fderiv ℝ (pert G H t) x = 0 → IsNonsingular (chartHessian (pert G H t) x)) :
    Good S g h t p := by
  obtain ⟨hc,hp,U,hu,hx,hG,eg⟩ := hg
  choose D hd using fun i => (hh i).2.2
  let W := U ∩ ⋂ i, D i
  have ho : IsOpen W := hu.inter (isOpen_iInter_of_finite fun i => (hd i).1)
  have hw : (c p).val ∈ W := ⟨hx,mem_iInter.mpr fun i => (hd i).2.1⟩
  have sg := hG.mono (show W ⊆ U from inter_subset_left)
  have sh : ∀ i, ContDiffOn ℝ ∞ (H i) W :=
    fun i => (hd i).2.2.1.mono fun _ hy => mem_iInter.mp hy.2 i
  let f := fun x => g x + ∑ i, t i * h i x
  have extn : IsChartExtension S f p c (pert G H t) := by
    refine ⟨hc,hp,W,ho,hw,pertSmooth G H t sg sh,?_⟩
    filter_upwards [eg,eventually_all.mpr fun i => (hd i).2.2.2] with q hq hq'
    exact congrArg₂ (· + ·) hq (Finset.sum_congr rfl fun i _ => congrArg (t i * ·) (hq' i))
  rintro ⟨d,F,hF⟩
  have hz := (Hessian.change S f p c d _ F hF extn).1
  exact ⟨c,_,_,⟨hz,rfl⟩,ht _ W ho hw sg sh hz.2⟩

private def Block (S : Manifold n a M) (h : Fin l → M → ℝ) (p : M) : Prop :=
  ∃ (c : ModelChart n a M) (e : Fin n ↪ Fin l),
    c ∈ S.smoothStructure.val ∧ p ∈ c.source ∧
      ∀ j, (fun q => (c q).val j) =ᶠ[𝓝 p] h (e j)

private lemma localGood {g : M → ℝ} {h : Fin l → M → ℝ}
    (hg : IsSmoothReal S g) (hh : ∀ i, IsSmoothReal S (h i)) (hb : Block S h p) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∀ᵐ t ∂volume, ∀ q ∈ V, Good S g h t q := by
  classical
  obtain ⟨d,e,hd,hp,he⟩ := hb
  obtain ⟨G,hG⟩ := extendScalar hg hd hp
  have ex (i : Fin l) : ∃ H, IsChartExtension S (h i) p d H ∧
      ∀ j, i = e j → ∀ y, H y = y j := by
    by_cases hi : i ∈ range e
    · obtain ⟨j,rfl⟩ := hi
      refine ⟨_,coordinateExt hd hp j (he j),?_⟩
      intro k hk
      rw [e.injective hk]
      exact fun _ => rfl
    · obtain ⟨H,hH⟩ := extendScalar (hh i) hd hp
      exact ⟨H,hH,fun j hj => (hi ⟨j,hj.symm⟩).elim⟩
  choose H hH proj using ex
  obtain ⟨V,hs,ho,hv⟩ := mem_nhds_iff.mp
    ((nearbyExt hG).and (eventually_all.mpr fun i => nearbyExt (hH i)))
  refine ⟨V,ho,hv,?_⟩
  filter_upwards [euclideanPerturbations G H e (fun j => proj _ j rfl)] with t ht
  exact fun q hq => goodAt (hs hq).1 (hs hq).2 t ht

private lemma globalGood {g : M → ℝ} {h : Fin l → M → ℝ} {V : Set M}
    (hg : IsSmoothReal S g) (hh : ∀ i, IsSmoothReal S (h i))
    (hb : ∀ p ∈ V, Block S h p) :
    ∀ᵐ t ∂volume, ∀ q ∈ V, Good S g h t q := by
  let := S.topologicalManifold.secondCountable
  choose D ho hp ha using fun p : V => localGood hg hh (hb p p.property)
  obtain ⟨r,hr,hs⟩ := (HereditarilyLindelofSpace.isLindelof V).elim_countable_subcover D ho
    (fun p h => mem_iUnion.mpr ⟨⟨p,h⟩,hp ⟨p,h⟩⟩)
  let := hr.to_subtype
  filter_upwards [ae_all_iff.mpr fun i : r => ha i.val] with t ht
  intro q hq
  obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp (hs hq)
  exact ht ⟨i,hi⟩ q hqi

private lemma cutoffSmooth {χ : M → ℝ} (hχ : IsSmoothReal S χ)
    (hc : c ∈ S.smoothStructure.val) (hs : tsupport χ ⊆ c.source) (j : Fin n) :
    IsSmoothReal S (fun q => χ q * (c q).val j) := by
  intro x
  by_cases hx : x ∈ c.source
  · constructor
    · apply continuousAt_pi.mpr
      intro i
      exact (continuousAt_pi.mp (hχ x).1 i).mul
        ((continuous_apply j).continuousAt.comp
          (continuous_subtype_val.continuousAt.comp (c.continuousAt hx)))
    · intro d hd hdx
      obtain ⟨_,_,U,hu,hxu,hG,eg⟩ := (extendScalar hχ hd hdx).choose_spec
      obtain ⟨V,hv,hxv,F,hF,ef⟩ := chartContDiffAt_of_compatible
        (S.smoothStructure.property.1.2 d hd c hc) hdx hx
      refine ⟨U ∩ V,hu.inter hv,⟨hxu,hxv⟩,fun y _ =>
        (extendScalar hχ hd hdx).choose y * F y j,?_,?_⟩
      · exact contDiffOn_pi.mpr fun _ => (hG.mono inter_subset_left).mul
          ((contDiffOn_pi.mp hF j).mono inter_subset_right)
      · filter_upwards [eg,ef] with q hq hq'
        exact funext fun _ => congrArg₂ (· * ·) hq (congrFun hq' j)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)
    have eq : (fun _ : M => (0 : Euclidean 1)) =ᶠ[𝓝 x]
        (fun q _ => χ q * (c q).val j) := by
      filter_upwards [hz] with q hq
      funext i
      simp [show χ q = 0 from hq]
    exact ⟨continuousAt_const.congr eq, fun _ _ _ =>
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,eq⟩⟩

private lemma patch (S : Manifold n a M) {U : Set M} (hu : IsOpen U) (hp : p ∈ U) :
    ∃ (V : Set M) (c : ModelChart n a M) (f : Fin n → M → ℝ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ c ∈ S.smoothStructure.val ∧ V ⊆ c.source ∧
      ∀ j, IsSmoothReal S (f j) ∧ IsCompact (tsupport (f j)) ∧ tsupport (f j) ⊆ U ∧
        ∀ q ∈ V, (c q).val j = f j q := by
  obtain ⟨d,hd,hp'⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨η,hη,hk,hs,W,ho,hw,he⟩ := fixedCutoff S {p} (U ∩ d.source)
    isCompact_singleton (hu.inter d.open_source) (singleton_subset_iff.mpr ⟨hp,hp'⟩)
  refine ⟨W ∩ (U ∩ d.source),d,fun j q => (η q).val * (d q).val j,
    ho.inter (hu.inter d.open_source),⟨hw rfl,hp,hp'⟩,fun _ h => h.2.1,hd,
    fun _ h => h.2.2,?_⟩
  intro j
  exact ⟨cutoffSmooth (S := S) hη hd (hs.trans inter_subset_right) j,
    hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,
    tsupport_mul_subset_left.trans (hs.trans inter_subset_left),
    fun q hq => by simp only [he q hq.1,one_mul]⟩

theorem finitePerturbations : Contracts.finitePerturbationsType.{u} := by
  classical
  intro n a M inst S K U hk hu hku _
  by_cases h0 : K = ∅
  · subst K
    exact ⟨0,Fin.elim0,∅,fun _ => ⟨rfl,rfl⟩,fun i => Fin.elim0 i,isOpen_empty,
      subset_rfl,empty_subset _,fun _ hp => hp.elim,
      fun _ _ => Eventually.of_forall fun _ _ hp => hp.elim⟩
  choose D d f ho hp hs hd hc hf using fun p : K => patch S hu (hku p.property)
  obtain ⟨r,hr⟩ := hk.elim_finite_subcover D ho
    (fun p h => mem_iUnion.mpr ⟨⟨p,h⟩,hp ⟨p,h⟩⟩)
  let b := Fintype.equivFin (↥r × Fin n)
  let h := fun i => f (b.symm i).1.val (b.symm i).2
  let V := ⋃ i ∈ r, D i
  have hb : ∀ p ∈ V, Block S h p := by
    intro p hV
    obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp hV
    let e : Fin n ↪ Fin (Fintype.card (↥r × Fin n)) :=
      ⟨fun j => b (⟨i,hi⟩,j),fun _ _ eq => congrArg Prod.snd (b.injective eq)⟩
    refine ⟨d i,e,hd i,hc i hpi,?_⟩
    intro j
    filter_upwards [(ho i).mem_nhds hpi] with q hq
    have ej : b.symm (e j) = (⟨i,hi⟩,j) := b.symm_apply_apply _
    simpa only [h,ej] using (hf i j).2.2.2 q hq
  refine ⟨_,h,V,fun he => (h0 he).elim,?_,isOpen_biUnion fun i _ => ho i,hr,
    iUnion₂_subset fun i _ => hs i,?_,?_⟩
  · intro i
    have H := hf (b.symm i).1.val (b.symm i).2
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  · intro p hV
    obtain ⟨c,e,hm,hp',he⟩ := hb p hV
    refine ⟨c,e,hm,hp',fun j => ⟨_,coordinateExt hm hp' j (he j),?_⟩⟩
    intro v
    exact DFunLike.congr_fun
      ((ContinuousLinearMap.proj j : Euclidean n →L[ℝ] ℝ).hasFDerivAt
        (x := (c p).val)).fderiv v
  · intro g hg
    exact globalGood hg (fun i => (hf (b.symm i).1.val (b.symm i).2).1) hb

end
end JointTopology.Differential
