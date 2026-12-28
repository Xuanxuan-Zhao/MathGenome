import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDifferenceZeros
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace JointTopology.DifferenceZeros
open SmoothManifolds ModelData DoubleData DifferenceData Set Filter Topology
open scoped ContDiff RealInnerProductSpace
universe u
set_option maxHeartbeats 1000000

private lemma localInj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : E → F} {x : E} {D : E →L[ℝ] F}
    (h : ContDiffAt ℝ ∞ g x) (d : HasFDerivAt g D x)
    (i : ∀ v, D v = 0 → v = 0) : ∃ U ∈ 𝓝 x, InjOn g U := by
  obtain ⟨L,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr i)
  let R := L.toContinuousLinearMap
  have eq : R.comp D = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    ext v : 1
    exact LinearMap.congr_fun hl v
  have hd := h.hasStrictFDerivAt (by simp)
  rw [d.fderiv] at hd
  have H := R.hasStrictFDerivAt.comp x hd
  rw [eq] at H
  have hi := H.eventually_left_inverse
  refine ⟨_,hi,?_⟩
  intro y hy z hz he
  exact hy.symm.trans ((congrArg _ (congrArg R he)).trans hz)

variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {f s : M → Ambient m} {x y : M}
local notation "E" => ModelData.Euclidean m
local notation "A" => Ambient m
local notation "B" => ModelData.Euclidean m × ModelData.Euclidean m

private lemma normalTest (g : E → A) (p : E) (hg : ContDiffAt ℝ ∞ g p)
    (hi : Function.Injective (fderiv ℝ g p)) :
    ∀ᶠ q : B in 𝓝 (p,p), (∀ v, ⟪fderiv ℝ g q.2 v, g q.1 - g q.2⟫ = 0) → q.1 = q.2 := by
  let L : A →L[ℝ] A →L[ℝ] ℝ := innerSL ℝ
  let G := fun q : B => ((L (g q.1 - g q.2)).comp (fderiv ℝ g q.2), q.2)
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ g) p := hg.fderiv_right (by simp)
  have df := (hD.differentiableAt (by simp)).hasFDerivAt
  have d := ((L.hasFDerivAt.comp (p,p) ((dg.comp (p,p) hasFDerivAt_fst).sub
    (dg.comp (p,p) hasFDerivAt_snd))).clm_comp
    (df.comp (p,p) hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  have h : ContDiffAt ℝ ∞ G (p,p) :=
    ((L.contDiff.contDiffAt.comp (p,p) ((hg.comp (p,p) contDiffAt_fst).sub
      (hg.comp (p,p) contDiffAt_snd))).clm_comp
      (hD.comp (p,p) contDiffAt_snd)).prodMk contDiffAt_snd
  obtain ⟨U,hu,hin⟩ := localInj h d (by
    rintro ⟨v,w⟩ he
    have hw : w = 0 := congrArg Prod.snd he
    subst w
    have hv := DFunLike.congr_fun (congrArg Prod.fst he) v
    change L (g p - g p) _ + L (fderiv ℝ g p v - fderiv ℝ g p 0) (fderiv ℝ g p v) = 0 at hv
    simp at hv
    change ⟪fderiv ℝ g p v, fderiv ℝ g p v⟫ = 0 at hv
    rw [inner_self_eq_zero] at hv
    exact Prod.ext (hi (by simpa using hv)) rfl)
  have ht : Tendsto (fun q : B => (q.2,q.2)) (𝓝 (p,p)) (𝓝 (p,p)) :=
    continuous_snd.continuousAt.prodMk_nhds continuous_snd.continuousAt
  filter_upwards [hu,ht hu] with q hq hr ho
  apply congrArg Prod.fst (hin hq hr ?_)
  refine Prod.ext ?_ rfl
  ext v : 1
  change ⟪g q.1 - g q.2, fderiv ℝ g q.2 v⟫ = ⟪g q.2 - g q.2, fderiv ℝ g q.2 v⟫
  rw [real_inner_comm,ho,sub_self,inner_zero_left]

private lemma param (g h : B → A) (p : B) (hg : ContDiffAt ℝ ∞ g p)
    (hh : ContDiffAt ℝ ∞ h p) (hs : Function.Surjective (fderiv ℝ g p)) :
    let G := fun z : ℝ × B => (z.1,g z.2 - z.1 • h z.2)
    map G (𝓝 (0,p)) = 𝓝 (0,g p) ∧
    (∃ U ∈ 𝓝 (0,p), InjOn G U) ∧
    ∀ᶠ z : ℝ × B in 𝓝 (0,p),
      Function.Surjective (fderiv ℝ (fun q => g q - z.1 • h q) z.2) := by
  intro G
  have dim : Module.finrank ℝ (B) = Module.finrank ℝ (A) := by
    simp [Module.finrank_prod, ModelData.Euclidean, Ambient]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ g p).toLinearMap) dim).mpr hs
  have cg : ContDiffAt ℝ ∞ G (0,p) := contDiffAt_fst.prodMk
    ((hg.comp (0,p) contDiffAt_snd).sub
      (contDiffAt_fst.smul (hh.comp (0,p) contDiffAt_snd)))
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have dh := (hh.differentiableAt (by simp)).hasFDerivAt
  have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ (B)) (0,p) := hasFDerivAt_fst
  have sndD : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ (B)) (0,p) := hasFDerivAt_snd
  have d := fstD.prodMk ((dg.comp (0,p) sndD).sub (fstD.smul (dh.comp (0,p) sndD)))
  refine ⟨?_,localInj cg d ?_,?_⟩
  · have D := cg.hasStrictFDerivAt (by simp)
    have r : LinearMap.range (fderiv ℝ G (0,p)).toLinearMap = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      rintro ⟨t,v⟩
      obtain ⟨w,hw⟩ := hs (v + t • h p)
      refine ⟨(t,w),?_⟩
      change fderiv ℝ G (0,p) (t,w) = _
      rw [D.hasFDerivAt.unique d]
      change (t,fderiv ℝ g p w - ((0:ℝ) • fderiv ℝ h p w + t • h p)) = _
      rw [hw,zero_smul,zero_add,add_sub_cancel_right]
    rw [D.map_nhds_eq_of_surj r]
    simp [G]
  · rintro ⟨t,v⟩ he
    have ht : t = 0 := congrArg Prod.fst he
    subst t
    have hv := congrArg Prod.snd he
    change fderiv ℝ g p v - ((0:ℝ) • fderiv ℝ h p v + (0:ℝ) • h p) = 0 at hv
    simp at hv
    exact Prod.ext rfl (inj (by simpa using hv))
  · let J := fun z : ℝ × B => fderiv ℝ (fun q => g q - z.1 • h q) z.2
    have c : ContDiffAt ℝ ∞ J (0,p) := by
      apply ContDiffAt.fderiv (n := ∞) (f := fun z : ℝ × B => fun q => g q - z.1 • h q)
        _ contDiffAt_snd (by simp)
      exact (hg.comp _ contDiffAt_snd).sub
        ((contDiffAt_fst.comp _ contDiffAt_fst).smul (hh.comp _ contDiffAt_snd))
    have hi : (J (0,p)).IsInvertible := by
      simp only [J,zero_smul,sub_zero]
      exact ⟨(LinearEquiv.ofBijective (fderiv ℝ g p).toLinearMap
        ⟨inj,hs⟩).toContinuousLinearEquiv,rfl⟩
    filter_upwards [c.continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hi)] with z hz
    exact ContinuousLinearMap.IsInvertible.surjective hz

variable (C : Sheet S f s x) (D : Sheet S f s y)

private def coord (C : Sheet S f s x) (z : M) := (C.c z).val
private def xy (C : Sheet S f s x) (D : Sheet S f s y) (p : M × M) :=
  (coord C p.1,coord D p.2)
private def base (C : Sheet S f s x) (D : Sheet S f s y) (q : B) :=
  C.g q.1 - D.g q.2
private def field (D : Sheet S f s y) (q : B) := D.h q.2

private lemma cc : ContinuousAt (coord C) x :=
  continuous_subtype_val.continuousAt.comp (C.c.continuousAt C.mem)

private lemma cm (hs : IsBoundaryless S) : map (coord C) (𝓝 x) = 𝓝 (coord C x) := by
  have h : (C.c x).val ∈ interior (ModelData.modelSet m a) := by
    by_contra hn
    have h' : x ∈ boundary S :=
      ⟨C.c,C.chart,C.mem,(mem_modelFace_iff_not_mem_interior _).mpr hn⟩
    rw [hs] at h'
    exact h'
  change map (Subtype.val ∘ C.c) _ = _
  rw [← map_map,C.c.map_nhds_eq C.mem,map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr
    (mem_interior_iff_mem_nhds.mp h)]
  rfl

private lemma good : ∀ᶠ p : M × M in 𝓝 (x,y),
    p.1 ∈ C.c.source ∧ p.2 ∈ D.c.source ∧
    ContDiffAt ℝ ∞ (base C D) (xy C D p) ∧ ContDiffAt ℝ ∞ (field D) (xy C D p) ∧
    ∀ t, base C D (xy C D p) - t • field D (xy C D p) = difference f s t p := by
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually
      ((C.c.open_source.eventually_mem C.mem).and (C.expr.and ((cc C).eventually C.smooth))),
    (continuous_snd.tendsto (x,y)).eventually
      ((D.c.open_source.eventually_mem D.mem).and (D.expr.and ((cc D).eventually D.smooth)))]
    with p hp hq
  refine ⟨hp.1,hq.1,(hp.2.2.1.comp (xy C D p) contDiffAt_fst).sub
    (hq.2.2.1.comp (xy C D p) contDiffAt_snd),hq.2.2.2.comp (xy C D p) contDiffAt_snd,?_⟩
  intro t
  simp only [base,field,xy,coord,difference,hp.2.1.1,hq.2.1.1,hq.2.1.2.1]

private lemma reg : ∀ᶠ p : M × M in 𝓝 (x,y), ∀ t : ℝ,
    Function.Surjective (fderiv ℝ (fun q => base C D q - t • field D q) (xy C D p)) →
    Regular S (difference f s t) p := by
  filter_upwards [(good C D).eventually_nhds] with p hp t ht
  obtain ⟨h,k,g,h',_⟩ := hp.self_of_nhds
  exact ⟨C.c,C.chart,h,D.c,D.chart,k,fun q => base C D q - t • field D q,hp.mono (fun _ a => a.2.2.2.2 t),
    g.sub ((contDiffAt_const (c := t)).smul h'),ht⟩

include C in
private lemma diagReg (hz : s x = 0) (t : ℝ) (ht : t ≠ 0) :
    Regular S (difference f s t) (x,x) := by
  apply (reg C C).self_of_nhds t
  have dg := (C.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have dh := (C.smooth.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt
  let p := xy C C (x,x)
  have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E E) p := hasFDerivAt_fst
  have sndD : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E E) p := hasFDerivAt_snd
  have d := ((dg.comp p fstD).sub (dg.comp p sndD)).sub
    ((dh.comp p sndD).const_smul t)
  intro z
  obtain ⟨v,w,he⟩ := C.transverse hz z
  let u := t⁻¹ • (-w)
  refine ⟨(v+u,u),?_⟩
  change fderiv ℝ ((C.g ∘ Prod.fst - C.g ∘ Prod.snd) - t • (C.h ∘ Prod.snd)) p (v+u,u) = _
  rw [d.fderiv]
  change fderiv ℝ C.g (C.c x).val (v+u) - fderiv ℝ C.g (C.c x).val u -
    t • fderiv ℝ C.h (C.c x).val u = z
  rw [map_add,add_sub_cancel_right,← map_smul,smul_inv_smul₀ ht,map_neg,sub_neg_eq_add,he]

include C in
private lemma diag : ∀ᶠ p : M × M in 𝓝 (x,x), ∀ t,
    difference f s t p = 0 → p.1 = p.2 := by
  have ct : Tendsto (xy C C) (𝓝 (x,x)) (𝓝 (coord C x,coord C x)) :=
    ((cc C).tendsto.comp (continuous_fst.tendsto (x,x))).prodMk_nhds
      ((cc C).tendsto.comp (continuous_snd.tendsto (x,x)))
  filter_upwards [ct.eventually (normalTest C.g _ C.smooth.self_of_nhds.1 C.immersion),
    (good C C), (continuous_snd.tendsto (x,x)).eventually C.expr] with p hn hg he t ht
  apply C.c.injOn hg.1 hg.2.1
  apply Subtype.ext
  apply hn
  intro v
  have h := (hg.2.2.2.2 t).trans ht
  change base C C (xy C C p) - t • field C (xy C C p) = 0 at h
  change ⟪fderiv ℝ C.g (C.c p.2).val v, base C C (xy C C p)⟫ = 0
  rw [sub_eq_zero.mp h,real_inner_smul_right,show field C (xy C C p) = s p.2 from he.2.1,
    he.2.2 v,mul_zero]

private def Branch (S : Manifold m a M) (f s : M → A) (p : M × M) (W : Set (M × M)) :=
  ∀ U ∈ 𝓝 p, U ⊆ W → ∀ᶠ t in 𝓝 (0 : ℝ),
    (∃! q, q ∈ U ∧ difference f s t q = 0) ∧
    ∀ q ∈ U, Regular S (difference f s t) q

private lemma cross (hs : IsBoundaryless S) (he : f x = f y)
    (ht : ∀ z, ∃ v w, fderiv ℝ C.g (C.c x).val v - fderiv ℝ D.g (D.c y).val w = z) :
    ∃ W ∈ 𝓝 (x,y), Branch S f s (x,y) W := by
  let p := xy C D (x,y)
  have hg := (good C D).self_of_nhds
  have sur : Function.Surjective (fderiv ℝ (base C D) p) := by
    have dg := (C.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have dh := (D.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E E) p := hasFDerivAt_fst
    have sndD : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E E) p := hasFDerivAt_snd
    have d := (dg.comp p fstD).sub (dh.comp p sndD)
    intro z
    obtain ⟨v,w,hw⟩ := ht z
    refine ⟨(v,w),?_⟩
    change fderiv ℝ (C.g ∘ Prod.fst - D.g ∘ Prod.snd) p (v,w) = _
    rw [d.fderiv]
    exact hw
  let G := fun z : ℝ × B => (z.1,base C D z.2 - z.1 • field D z.2)
  obtain ⟨hm,⟨O,ho,hi⟩,hr⟩ := param (base C D) (field D) p hg.2.2.1 hg.2.2.2.1 sur
  have zero : base C D p = 0 := by
    simp only [base,p,xy,coord,C.expr.self_of_nhds.1,D.expr.self_of_nhds.1,he,sub_self]
  rw [zero] at hm
  let k := Prod.map (id : ℝ → ℝ) (xy C D)
  have mk : map k (𝓝 (0,(x,y))) = 𝓝 (0,p) := by
    rw [nhds_prod_eq,← prod_map_right]
    have hxy : map (xy C D) (𝓝 (x,y)) = 𝓝 p := by
      change map (Prod.map (coord C) (coord D)) _ = _
      rw [nhds_prod_eq,← prod_map_map_eq',cm C hs,cm D hs,← nhds_prod_eq]
      rfl
    rw [hxy,← nhds_prod_eq]
  have ev : ∀ᶠ z : ℝ × M × M in 𝓝 (0,(x,y)), k z ∈ O ∧
      Regular S (difference f s z.1) z.2 := by
    have tk : Tendsto k (𝓝 (0,(x,y))) (𝓝 (0,p)) := mk.le
    filter_upwards [tk ho,tk.eventually hr,
      (continuous_snd.tendsto ((0:ℝ),(x,y))).eventually (reg C D)] with z hz h r
    exact ⟨hz,r z.1 h⟩
  rw [nhds_prod_eq] at ev
  obtain ⟨T,hT,W,hW,hw⟩ := eventually_prod_iff.mp ev
  let R := {q | W q ∧ q.1 ∈ C.c.source ∧ q.2 ∈ D.c.source ∧
    ∀ t, base C D (xy C D q) - t • field D (xy C D q) = difference f s t q}
  have hR : R ∈ 𝓝 (x,y) := (hW.and (good C D)).mono fun _ h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩
  refine ⟨R,hR,?_⟩
  intro U hu sub
  have im : (G ∘ k) '' (univ ×ˢ U) ∈ 𝓝 ((0:ℝ),(0:A)) := by
    rw [← hm,← mk, map_map]
    apply image_mem_map
    rw [nhds_prod_eq]
    exact prod_mem_prod univ_mem hu
  have tc : Tendsto (fun t : ℝ => (t,(0:A))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hT,tc im] with t ht h
  refine ⟨?_,fun q hq => (hw ht (sub hq).1).2⟩
  obtain ⟨⟨r,q⟩,⟨_,hq⟩,eq⟩ := h
  have er : r = t := congrArg Prod.fst eq
  subst r
  refine ⟨q,⟨hq,((sub hq).2.2.2 t).symm.trans (congrArg Prod.snd eq)⟩,?_⟩
  rintro b ⟨hb,eb⟩
  have hh : G (k (t,b)) = G (k (t,q)) := by
    refine Eq.trans ?_ eq.symm
    exact Prod.ext rfl (((sub hb).2.2.2 t).trans eb)
  have hxy : xy C D b = xy C D q :=
    congrArg Prod.snd (hi (hw ht (sub hb).1).1 (hw ht (sub hq).1).1 hh)
  exact Prod.ext (C.c.injOn (sub hb).2.1 (sub hq).2.1 (Subtype.ext (congrArg Prod.fst hxy)))
    (D.c.injOn (sub hb).2.2.1 (sub hq).2.2.1 (Subtype.ext (congrArg Prod.snd hxy)))

private lemma cont (C : ∀ x, Sheet S f s x) : Continuous f ∧ Continuous s := by
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  constructor
  · intro z
    exact ((C z).smooth.self_of_nhds.1.continuousAt.comp (f := coord (C z)) (cc (C z))).congr
      ((C z).expr.mono fun _ h => h.1)
  · intro z
    exact ((C z).smooth.self_of_nhds.2.continuousAt.comp (f := coord (C z)) (cc (C z))).congr
      ((C z).expr.mono fun _ h => h.2.1)

omit [TopologicalSpace M] in
private lemma atZero (p : M × M) : difference f s 0 p = 0 ↔ f p.1 = f p.2 := by
  simp [difference,sub_eq_zero]

omit [TopologicalSpace M] in
private lemma onDiag (t : ℝ) (ht : t ≠ 0) (z : M) :
    difference f s t (z,z) = 0 ↔ s z = 0 := by
  simp [difference,ht]

private lemma finite [CompactSpace M] [T2Space M] (C : ∀ x, Sheet S f s x)
    (branch : ∀ i : ↥(pairs f), ∃ W ∈ 𝓝 i.val, Branch S f s i.val W) :
    (pairs f).Finite := by
  suffices H : IsClosed (pairs f) ∧ IsDiscrete (pairs f) from H.1.isCompact.finite H.2
  apply compl_mem_codiscrete_iff.mp
  apply codiscreteWithin_iff_locallyFiniteComplementWithin.mpr
  rintro ⟨u,v⟩ _
  suffices h : ∀ᶠ q in 𝓝 (u,v), q ∈ pairs f → q = (u,v) from
    ⟨_,h,(finite_singleton (u,v)).subset fun _ a => a.1 (by simpa using a.2)⟩
  by_cases huv : u = v
  · subst v
    filter_upwards [diag (C u)] with q h hq
    exact (hq.1 (h 0 ((atZero q).mpr hq.2))).elim
  by_cases he : f u = f v
  · obtain ⟨W,hw,b⟩ := branch ⟨(u,v),huv,he⟩
    have H := (b W hw (Subset.refl _)).self_of_nhds.1
    filter_upwards [hw] with q h hq
    exact H.unique ⟨h,(atZero q).mpr hq.2⟩ ⟨mem_of_mem_nhds hw,(atZero _).mpr he⟩
  have cf := (cont C).1
  filter_upwards [(isClosed_eq (cf.comp continuous_fst) (cf.comp continuous_snd)).isOpen_compl.mem_nhds
    (show (u,v) ∈ _ from he)] with q h hq
  exact (h hq.2).elim

private lemma cover [CompactSpace M] (C : ∀ x, Sheet S f s x)
    (U : ↥(pairs f) → Set (M × M)) (hu : ∀ i, U i ∈ 𝓝 i.val) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (M × M)), difference f s t q = 0 →
      q.1 = q.2 ∨ ∃ i, q ∈ U i := by
  apply isCompact_univ.eventually_forall_of_forall_eventually
  rintro ⟨u,v⟩ _
  by_cases h : u = v
  · subst v
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),(u,u))).eventually (diag (C u))]
      with z hz he
    exact Or.inl (hz _ he)
  by_cases he : f u = f v
  · let i : ↥(pairs f) := ⟨(u,v),h,he⟩
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),(u,v))) (hu i)] with z hz _
    exact Or.inr ⟨i,hz⟩
  obtain ⟨cf,cs⟩ := cont C
  have hc : Continuous (fun z : ℝ × M × M => difference f s z.1 z.2) :=
    ((cf.comp (continuous_fst.comp continuous_snd)).sub
      (cf.comp (continuous_snd.comp continuous_snd))).sub
      (continuous_fst.smul (cs.comp (continuous_snd.comp continuous_snd)))
  have hn : difference f s 0 (u,v) ≠ 0 := mt (atZero _).mp he
  filter_upwards [(hc.tendsto (0,(u,v))).eventually (eventually_ne_nhds hn)] with z hz hq
  exact (hz hq).elim

theorem zeros : zerosType.{u} := by
  intro m a M _ S f s _ hs _ C ht
  let := S.topologicalManifold.hausdorff
  let := hs.1
  have branch : ∀ i : ↥(pairs f), ∃ W ∈ 𝓝 i.val, Branch S f s i.val W :=
    fun i => cross (C i.val.1) (C i.val.2) hs.2 i.property.2 (ht _ _ i.property)
  have fin := finite C branch
  refine ⟨fin,?_⟩
  intro V hv
  let := fin.to_subtype
  choose W hw hb using branch
  obtain ⟨O,ho,hd⟩ := fin.t2_separation
  let U := fun i : ↥(pairs f) => W i ∩ V i ∩ O i.val ∩ {q : M × M | q.1 ≠ q.2}
  have hu (i) : U i ∈ 𝓝 i.val :=
    inter_mem (inter_mem (inter_mem (hw i) (hv i)) ((ho _).2.mem_nhds (ho _).1))
      ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds i.property.1)
  refine ⟨U,fun i => ⟨hu i,fun _ h => h.1.1.2,fun _ h => h.2⟩,?_,?_⟩
  · intro i j h
    exact (hd i.property j.property (mt Subtype.ext h)).mono
      (fun _ h => h.1.2) (fun _ h => h.1.2)
  have allB := eventually_all.mpr (fun i => hb i (U i) (hu i) (fun _ h => h.1.1.1))
  filter_upwards [self_mem_nhdsWithin,allB.filter_mono nhdsWithin_le_nhds,
    (cover C U hu).filter_mono nhdsWithin_le_nhds] with t ht0 b cov
  have hn : t ≠ 0 := ne_of_gt ht0
  refine ⟨fun i => (b i).1,?_,onDiag t hn⟩
  rintro ⟨u,v⟩ he
  rcases cov (u,v) trivial he with h | ⟨i,hi⟩
  · change u = v at h
    subst v
    have hz := (onDiag t hn u).mp he
    exact ⟨diagReg (C u) hz t hn,Or.inl ⟨rfl,hz⟩⟩
  exact ⟨(b i).2 _ hi,Or.inr ⟨i,hi⟩⟩

end JointTopology.DifferenceZeros
