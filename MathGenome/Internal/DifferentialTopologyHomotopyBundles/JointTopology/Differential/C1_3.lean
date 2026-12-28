import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointTopology.Differential
open SmoothManifolds Filter Topology Set
noncomputable section
universe u

variable {E D H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {N : Type u} [TopologicalSpace N] {n : ℕ} {a : ModelKind}
  {S : Manifold n a N}

omit [NormedSpace ℝ E] in
private theorem tube {K : Set N} (hk : IsCompact K) {p : E × N → Prop}
    (h : ∀ y ∈ K, ∀ᶠ w in 𝓝 ((0:E),y), p w) :
    ∀ᶠ t in 𝓝 (0:E), ∀ y ∈ K, p (t,y) := by
  obtain ⟨U,V,ho,_,hu,hv,hs⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:E))) hk (isOpen_interior (s := {w | p w})) (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change t = 0 at ht
      subst t
      exact mem_interior_iff_mem_nhds.mpr (h y hy))
  filter_upwards [ho.mem_nhds (hu (mem_singleton _))] with t ht y hy
  exact interior_subset (hs (show (t,y) ∈ U ×ˢ V from ⟨ht,hv hy⟩))

private def Reg (S : Manifold n a N) (F : E × N → N) (z : E × N) : Prop :=
  ContinuousAt F z ∧ ∀ c ∈ S.smoothStructure.val, ∀ b ∈ S.smoothStructure.val,
    z.2 ∈ c.source → F z ∈ b.source →
    JointExtension (fun w => (w.1, (c w.2).val)) (fun w => (b (F w)).val) z

private theorem identityReg (S : Manifold n a N) (z : E × N) : Reg S Prod.snd z := by
  refine ⟨continuousAt_snd, ?_⟩
  intro c hc b hb hy hz
  obtain ⟨U,ho,hu,G,hg,he⟩ := (manifoldContDiff_id ⊤ _ S.smoothStructure.property.1 z.2).2
    c hc b hb hy hz
  exact ⟨Prod.snd ⁻¹' U, ho.preimage continuous_snd, hu, G ∘ Prod.snd,
    hg.comp contDiff_snd.contDiffOn (fun _ h => h), he.comp_tendsto continuousAt_snd⟩

private theorem combine {F : E × N → N} {G : D × N → N} {z : H × N}
    (A : H →L[ℝ] E) (B : H →L[ℝ] D)
    (hf : Reg S F (A z.1,z.2)) (hg : Reg S G (B z.1,F (A z.1,z.2))) :
    Reg S (fun w => G (B w.1,F (A w.1,w.2))) z := by
  let f := fun w : H × N => (A w.1,w.2)
  let g := fun w : H × N => (B w.1,F (f w))
  have cf : ContinuousAt f z := (A.continuous.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  have cg : ContinuousAt g z := (B.continuous.continuousAt.comp continuousAt_fst).prodMk_nhds (hf.1.comp (f := f) cf)
  refine ⟨hg.1.comp (f := g) cg, ?_⟩
  intro c hc b hb hy hz
  obtain ⟨d,hd,hy'⟩ := S.smoothStructure.property.1.1 (F (f z))
  obtain ⟨U,ho,hu,P,hp,ep⟩ := hf.2 c hc d hd hy hy'
  obtain ⟨V,hv,hw,Q,hq,eq⟩ := hg.2 d hd b hb hy' hz
  let L := fun x : H × Euclidean n => (A x.1,x.2)
  let R := fun x : H × Euclidean n => (B x.1,P (L x))
  let x := (z.1,(c z.2).val)
  have hl : ContDiff ℝ (⊤ : ℕ∞) L := by unfold L; fun_prop
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) R (L ⁻¹' U) :=
    (B.contDiff.comp contDiff_fst).contDiffOn.prodMk (hp.comp hl.contDiffOn (fun _ h => h))
  have hx : L ⁻¹' U ∈ 𝓝 x := (ho.preimage hl.continuous).mem_nhds hu
  have hyv : R x ∈ V := by
    change (B z.1,P (A z.1,(c z.2).val)) ∈ V
    rw [show P (A z.1,(c z.2).val) = (d (F (f z))).val from ep.eq_of_nhds]
    exact hw
  obtain ⟨W,hsub,hopen,hmem⟩ := mem_nhds_iff.mp
    (inter_mem hx ((hr.continuousOn.continuousAt hx) (hv.mem_nhds hyv)))
  refine ⟨W,hopen,hmem,Q ∘ R,hq.comp (hr.mono fun _ h => (hsub h).1) (fun _ h => (hsub h).2),?_⟩
  filter_upwards [ep.comp_tendsto cf,eq.comp_tendsto cg] with w h k
  change Q (B w.1,P (A w.1,(c w.2).val)) = _
  rw [show P (A w.1,(c w.2).val) = (d (F (f w))).val from h]
  exact k


private def Covers (S : Manifold n a N) (K : Set N) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (F : E × N → N), (∀ y, F (0,y) = y) ∧
    (∀ᶠ t in 𝓝 (0:E), ∀ y, Reg S F (t,y)) ∧
    ∀ y ∈ K, ∃ b ∈ S.smoothStructure.val, y ∈ b.source ∧
      ∃ L : Euclidean n →L[ℝ] E, ∀ᶠ v in 𝓝 0, (b (F (L v,y))).val = (b y).val + v

private theorem unionCover {K T : Set N} (h : Covers S K) (k : Covers S T) :
    Covers S (K ∪ T) := by
  obtain ⟨E,_,_,_,F,hf,rf,sf⟩ := h
  obtain ⟨D,_,_,_,G,hg,rg,sg⟩ := k
  refine ⟨E × D,inferInstance,inferInstance,inferInstance,
    fun w => G (w.1.2,F (w.1.1,w.2)),fun y => by simp [hf,hg],?_,?_⟩
  · filter_upwards [hfilt rf rg] with t ht y
    exact combine (z := (t,y)) (ContinuousLinearMap.fst ℝ E D)
      (ContinuousLinearMap.snd ℝ E D) (ht.1 y) (ht.2 _)
  · rintro y (h|h)
    · obtain ⟨b,hb,hy,L,hl⟩ := sf y h
      refine ⟨b,hb,hy,L.prod 0,?_⟩
      simpa [hg] using hl
    · obtain ⟨b,hb,hy,L,hl⟩ := sg y h
      refine ⟨b,hb,hy,(0 : Euclidean n →L[ℝ] E).prod L,?_⟩
      simpa [hf] using hl
where
  hfilt {E D : Type} [TopologicalSpace E] [TopologicalSpace D] [Zero E] [Zero D]
      {p : E → Prop} {q : D → Prop} (h : ∀ᶠ x in 𝓝 0, p x) (k : ∀ᶠ x in 𝓝 0, q x) :
      ∀ᶠ x in 𝓝 (0 : E × D), p x.1 ∧ q x.2 := h.prodMk_nhds k


private theorem regularShift {c : ModelChart n a N} (hc : c ∈ S.smoothStructure.val)
    {β : N → ℝ} (hβ : PartitionData.ScalarSmooth S.smoothStructure.val β)
    {F : Euclidean n × N → N} {z : Euclidean n × N} (hz : z.2 ∈ c.source)
    (hf : ContinuousAt F z) (hs : F z ∈ c.source)
    (he : ∀ᶠ w in 𝓝 z, (c (F w)).val = (c w.2).val + β w.2 • w.1) :
    Reg S F z := by
  refine ⟨hf,?_⟩
  intro d hd b hb hy hw
  have hi := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  obtain ⟨U,ho,hu,P,hp,ep⟩ := (hi z.2).2 d hd c hc hy hz
  obtain ⟨V,hv,hx,Q,hq,eq⟩ := (hβ z.2).2 d hd hy
  obtain ⟨W,hw',hm,R,hr,er⟩ := (hi (F z)).2 c hc b hb hs hw
  let T := fun x : Euclidean n × Euclidean n => P x.2 + Q x.2 0 • x.1
  let X : Set (Euclidean n × Euclidean n) := Prod.snd ⁻¹' (U ∩ V)
  let x := (z.1,(d z.2).val)
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) T X := by
    have hq' := (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp_contDiffOn hq
    exact (hp.comp contDiff_snd.contDiffOn (fun _ h => h.1)).add
      ((hq'.comp contDiff_snd.contDiffOn (fun _ h => h.2)).smul contDiff_fst.contDiffOn)
  have et : ∀ᶠ w in 𝓝 z, T (w.1,(d w.2).val) = (c (F w)).val := by
    filter_upwards [he,ep.comp_tendsto (continuousAt_snd (p := z)),
      eq.comp_tendsto (continuousAt_snd (p := z))] with w h i j
    exact (congrArg₂ (· + ·) i (congrArg (fun k : Euclidean 1 => k 0 • w.1) j)).trans h.symm
  have hx' : X ∈ 𝓝 x := ((ho.inter hv).preimage continuous_snd).mem_nhds ⟨hu,hx⟩
  have hm' : T x ∈ W := (show T x = (c (F z)).val from et.self_of_nhds).symm ▸ hm
  obtain ⟨O,hsub,hop,hom⟩ := mem_nhds_iff.mp
    (inter_mem hx' ((ht.continuousOn.continuousAt hx') (hw'.mem_nhds hm')))
  refine ⟨O,hop,hom,R ∘ T,hr.comp (ht.mono fun _ h => (hsub h).1) (fun _ h => (hsub h).2),?_⟩
  filter_upwards [et,er.comp_tendsto hf] with w i j
  exact (congrArg R i).trans j

private theorem localCover (hS : IsBoundaryless S) (p : N) :
    ∃ V ∈ 𝓝 p, Covers S V := by
  classical
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨η,hs,hk,hsub,V,hv,hm,he⟩ :=
    fixedCutoff S {p} c.source isCompact_singleton c.open_source (singleton_subset_iff.mpr hp)
  let β := fun y => (η y).val
  let A := fun w : Euclidean n × N => (c w.2).val + β w.2 • w.1
  let R := fun x : Euclidean n => if h : x ∈ modelSet n a then
    (⟨x,h⟩ : ModelSpace n a) else c p
  let F := fun w : Euclidean n × N => if w.2 ∈ c.source then c.symm (R (A w)) else w.2
  have eR (x : ModelSpace n a) : R x.val = x := by simp [R,x.property]
  have eF (y : N) : F (0,y) = y := by
    by_cases h : y ∈ c.source
    · simp [F,A,h,eR,c.left_inv h]
    · simp [F,h]
  have good (y : N) (hy : y ∈ c.source) :
      ∀ᶠ w in 𝓝 ((0 : Euclidean n),y), Reg S F w ∧ (c (F w)).val = A w := by
    let z := ((0 : Euclidean n),y)
    have ca : ContinuousAt A z := by
      have cb : ContinuousAt β y :=
        (continuous_apply (0 : Fin 1)).continuousAt.comp (hs y).1
      have cc : ContinuousAt (fun x => (c x).val) y :=
        continuous_subtype_val.continuousAt.comp (c.continuousAt hy)
      exact (cc.comp (f := Prod.snd) (x := z) continuousAt_snd).add
        ((cb.comp (f := Prod.snd) (x := z) continuousAt_snd).smul continuousAt_fst)
    have az : A z = (c y).val := by simp [A,z]
    have ai : A z ∈ interior (modelSet n a) := by
      rw [az]
      by_contra h
      have : y ∈ boundary S := ⟨c,hc,hy,(mem_modelFace_iff_not_mem_interior _).mpr h⟩
      rw [show boundary S = ∅ from hS] at this
      exact this
    have cr (x : Euclidean n) (hx : x ∈ interior (modelSet n a)) : ContinuousAt R x := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      apply continuousAt_id.congr
      filter_upwards [isOpen_interior.mem_nhds hx] with t ht
      simp [R,interior_subset ht]
    have ct : ContinuousAt (R ∘ A) z := (cr _ ai).comp ca
    have ht : R (A z) ∈ c.target := by rw [az,eR]; exact c.map_source hy
    have ev : ∀ᶠ w in 𝓝 z, w.2 ∈ c.source ∧ A w ∈ interior (modelSet n a) ∧
        R (A w) ∈ c.target :=
      ((continuousAt_snd (p := z)).eventually (c.open_source.eventually_mem hy)).and
        ((ca.eventually (isOpen_interior.eventually_mem ai)).and
        (ct.eventually (c.open_target.eventually_mem ht)))
    have form : ∀ᶠ w in 𝓝 z, (c (F w)).val = A w := by
      filter_upwards [ev] with w h
      simp [F, h.1, c.right_inv h.2.2]
      simp [R,interior_subset h.2.1]
    filter_upwards [ev.eventually_nhds,form.eventually_nhds] with w h e
    have j := h.self_of_nhds
    have cf : ContinuousAt F w := by
      have cw : ContinuousAt A w := by
        have cb : ContinuousAt β w.2 :=
          (continuous_apply (0 : Fin 1)).continuousAt.comp (hs w.2).1
        exact ((continuous_subtype_val.continuousAt.comp (c.continuousAt j.1)).comp
          (f := Prod.snd) continuousAt_snd).add
          ((cb.comp (f := Prod.snd) continuousAt_snd).smul continuousAt_fst)
      apply ((c.continuousAt_symm j.2.2).comp (f := R ∘ A) ((cr _ j.2.1).comp cw)).congr
      filter_upwards [h] with t i
      simp [F,i.1]
    exact ⟨regularShift hc hs j.1 cf (by simp only [F,j.1]; exact c.map_target j.2.2) e,
      e.self_of_nhds⟩
  refine ⟨V ∩ c.source, inter_mem (hv.mem_nhds (hm rfl)) (c.open_source.mem_nhds hp),
    Euclidean n,inferInstance,inferInstance,inferInstance,F,eF,?_,?_⟩
  · filter_upwards [tube (p := Reg S F) hk (fun y h => (good y (hsub h)).mono fun _ i => i.1)]
      with t ht y
    by_cases h : y ∈ tsupport β
    · exact ht y h
    have ef : F =ᶠ[𝓝 (t,y)] Prod.snd := by
      filter_upwards [continuousAt_snd (p := (t,y)) ((isClosed_tsupport β).isOpen_compl.mem_nhds h)]
        with w hw
      have hb : β w.2 = 0 := notMem_tsupport_iff_eventuallyEq.mp hw |>.eq_of_nhds
      by_cases i : w.2 ∈ c.source
      · simp [F,A,i,hb,eR,c.left_inv i]
      · simp [F,i]
    refine ⟨continuousAt_snd.congr ef.symm,?_⟩
    intro d hd b hb hy hz
    rw [ef.eq_of_nhds] at hz
    obtain ⟨U,o,m,P,l,e⟩ := (identityReg S (t,y)).2 d hd b hb hy hz
    exact ⟨U,o,m,P,l,e.trans (ef.symm.fun_comp (fun x => (b x).val))⟩
  · intro y hy
    refine ⟨c,hc,hy.2,ContinuousLinearMap.id ℝ _,?_⟩
    have h : ContinuousAt (fun t : Euclidean n => (t,y)) 0 := by fun_prop
    filter_upwards [h.eventually (good y hy.2)] with t ht
    simpa [A,β,he y hy.1] using ht.2



private def Full (S : Manifold n a N) (F : E × N → N) (z : E × N) : Prop :=
  ∃ b ∈ S.smoothStructure.val, F z ∈ b.source ∧
    Function.Surjective (fderiv ℝ (fun t => (b (F (t,z.2))).val) z.1)

private theorem fullNear {F : E × N → N} {y : N} (hf : F (0,y) = y)
    (hr : Reg S F (0,y)) {b : ModelChart n a N} (hb : b ∈ S.smoothStructure.val)
    (hy : y ∈ b.source) (L : Euclidean n →L[ℝ] E)
    (hl : ∀ᶠ v in 𝓝 0, (b (F (L v,y))).val = (b y).val + v) :
    ∀ᶠ w in 𝓝 ((0:E),y), Full S F w := by
  have hh : F (0,y) ∈ b.source := hf.symm ▸ hy
  obtain ⟨U,ho,hu,P,hp,ep⟩ := hr.2 b hb b hb hy hh
  let i := fun w : E × N => (w.1,(b w.2).val)
  let z := ((0:E),y)
  have ci : ContinuousAt i z := continuousAt_fst.prodMk
    ((continuous_subtype_val.continuousAt.comp (b.continuousAt hy)).comp
      (x := z) (f := Prod.snd) continuousAt_snd)
  let J := ContinuousLinearMap.inl ℝ E (Euclidean n)
  let A := fun w => (fderiv ℝ P (i w)).comp J
  have dP := hp.contDiffAt (ho.mem_nhds (show i z ∈ U from hu))
  have ca : ContinuousAt (fun w => (A w).comp L) z :=
    ((dP.continuousAt_fderiv (by simp)).comp (f := i) ci).clm_comp
      (continuousAt_const (y := J)) |>.clm_comp (continuousAt_const (y := L))
  have hd (w : E × N) (hw : i w ∈ U)
      (he : (fun x => P (i x)) =ᶠ[𝓝 w] fun x => (b (F x)).val) :
      HasFDerivAt (fun t => (b (F (t,w.2))).val) (A w) w.1 := by
    have ct : ContinuousAt (fun t : E => (t,w.2)) w.1 := by fun_prop
    have eq := he.comp_tendsto ct
    apply eq.hasFDerivAt_iff.mp
    have dj : HasFDerivAt (fun t : E => (t,(b w.2).val)) J w.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact ((hp.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp
      w.1 (f := fun t => (t,(b w.2).val)) dj
  have h0 : (A z).comp L = ContinuousLinearMap.id ℝ (Euclidean n) := by
    have df := hd z hu ep
    have dl : HasFDerivAt (fun v => (b (F (L v,y))).val) ((A z).comp L) 0 := by
      refine HasFDerivAt.comp (f := L) (g := fun t => (b (F (t,y))).val) 0 ?_ L.hasFDerivAt
      rw [map_zero]
      exact df
    exact dl.unique ((show (fun v => (b (F (L v,y))).val) =ᶠ[𝓝 0] fun v => (b y).val + v
      from hl).hasFDerivAt_iff.mpr ((hasFDerivAt_id _).const_add _))
  have inv : ((A z).comp L).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _,h0.symm⟩
  filter_upwards [ca.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem inv),
    ci.eventually (ho.eventually_mem hu),ep.eventuallyEq_nhds,hr.1.eventually
      (b.open_source.eventually_mem hh)] with w hw hU he h
  refine ⟨b,hb,h,?_⟩
  rw [(hd w hU he).fderiv]
  intro v
  obtain ⟨x,hx⟩ := (show ((A w).comp L).IsInvertible from hw).bijective.2 v
  exact ⟨L x,hx⟩


/-- TOP02-1.3. Independent supported chart translations, with an extra
real parameter to make the parameter dimension positive in all cases. -/
theorem spanningShifts : Contracts.spanningShiftsType.{u} := by
  intro n a N _ S hs K hk
  have cover : Covers S K := by
    refine hk.induction_on (p := Covers S) ?_ ?_ ?_ ?_
    · exact ⟨ℝ,inferInstance,inferInstance,inferInstance,Prod.snd,fun _ => rfl,
        Eventually.of_forall fun _ _ => identityReg S _,fun _ h => h.elim⟩
    · rintro s t h ⟨E,i,j,k,F,hf,hr,hl⟩
      exact ⟨E,i,j,k,F,hf,hr,fun y hy => hl y (h hy)⟩
    · exact fun _ _ => unionCover
    · intro p _
      obtain ⟨V,hv,hc⟩ := localCover hs p
      exact ⟨V,mem_nhdsWithin_of_mem_nhds hv,hc⟩
  obtain ⟨E,i,j,k,F,hf,hr,hl⟩ := cover
  let d := Module.finrank ℝ E + 1
  let P := EuclideanSpace ℝ (Fin d)
  let e : P ≃L[ℝ] E × ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    simp [P,d,Module.finrank_prod])
  let A := (ContinuousLinearMap.fst ℝ E ℝ).comp e.toContinuousLinearMap
  let G := fun w : P × N => F (A w.1,w.2)
  have hg (y : N) : G (0,y) = y := by simp [G,hf]
  have rg : ∀ᶠ t in 𝓝 (0:P), ∀ y, Reg S G (t,y) := by
    have ha : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
    filter_upwards [ha.eventually hr] with t ht y
    exact combine (z := (t,y)) A (0 : P →L[ℝ] ℝ) (ht y) (identityReg S _)
  have full : ∀ᶠ t in 𝓝 (0:P), ∀ y ∈ K, Full S G (t,y) := by
    apply tube hk
    intro y hy
    obtain ⟨b,hb,hy',L,hL⟩ := hl y hy
    apply fullNear (hg y) (rg.self_of_nhds y) hb hy'
      (e.symm.toContinuousLinearMap.comp (L.prod 0))
    simpa [G,A] using hL
  obtain ⟨r,hr',hball⟩ := Metric.mem_nhds_iff.mp (rg.and full)
  refine ⟨d,Nat.succ_pos _,r,hr',G,hg,?_⟩
  rintro ⟨t,y⟩ ht
  obtain ⟨h₁,h₂⟩ := hball ht
  exact ⟨(h₁ y).1,(h₁ y).2,h₂ y⟩

end
end JointTopology.Differential


