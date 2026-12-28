import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTrackCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace JointTopology.Differential
open SmoothManifolds
  SmoothManifolds.TangentBundleData Filter Topology Set
noncomputable section
universe u v
variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N] {T : Manifold n b N}

private abbrev Field (T : Manifold n b N) := ∀ p : ℝ × N, TangentSpace T p.2
private abbrev coord (d : ModelChart n b N) (p : ℝ × N) := (p.1, (d p.2).val)
private theorem coordCont (d : ModelChart n b N) {p : ℝ × N} (hp : p.2 ∈ d.source) :
    ContinuousAt (coord d) p :=
  continuous_fst.continuousAt.prodMk (continuous_subtype_val.continuousAt.comp
    ((d.continuousAt hp).comp continuous_snd.continuousAt))

private def Regular (K : FiberCoordinates T) (X : Field T) (p : ℝ × N) : Prop :=
  ∀ d, ∀ hd : d ∈ T.smoothStructure.val, p.2 ∈ d.source →
    ∃ E : ℝ × Euclidean n → Euclidean n,
      (∀ᶠ y in 𝓝 (coord d p), ContDiffAt ℝ (⊤ : ℕ∞) E y) ∧
      ∀ᶠ q in 𝓝 p, ∀ hq : q.2 ∈ d.source, K.equiv d hd q.2 hq (X q) = E (coord d q)

private def Matches (K : FiberCoordinates T) (H : unitInterval × M → N)
    (X : Field T) (z : unitInterval × M) : Prop :=
  ∀ d, ∀ hd : d ∈ T.smoothStructure.val, ∀ hz : H z ∈ d.source,
    HasDerivWithinAt (fun t : ℝ => (d (H (projIcc 0 1 zero_le_one t, z.2))).val)
      (K.equiv d hd (H z) hz (X (z.1.val, H z))) (Icc 0 1) z.1.val

private theorem matchChart (K : FiberCoordinates T) (H : unitInterval × M → N)
    (hc : Continuous H) (X : Field T) (z : unitInterval × M)
    (e : ModelChart n b N) (he : e ∈ T.smoothStructure.val) (hz : H z ∈ e.source)
    (hv : HasDerivWithinAt (fun t : ℝ => (e (H (projIcc 0 1 zero_le_one t, z.2))).val)
      (K.equiv e he (H z) hz (X (z.1.val, H z))) (Icc 0 1) z.1.val) :
    Matches K H X z := by
  intro d hd hy
  obtain ⟨U,ho,hu,F,hF,eq⟩ :=
    (manifoldContDiff_id (⊤ : ℕ∞) _ T.smoothStructure.property.1 (H z)).2 e he d hd hz hy
  rw [TangentBundle.transition_jacobian T K e d he hd _ hz hy U F ho hu hF eq]
  let g := fun t : ℝ => H (projIcc 0 1 zero_le_one t,z.2)
  have gg : g z.1.val = H z := by simp [g, projIcc_of_mem zero_le_one z.1.property]
  have ht : Tendsto g (𝓝 z.1.val) (𝓝 (H z)) := by
    rw [← gg]
    exact (hc.comp (continuous_projIcc.prodMk continuous_const)).tendsto _
  have hf := (hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have hder : HasFDerivAt F (fderiv ℝ F (e (H z)).val) (e (g z.1.val)).val := by
    rw [gg]
    exact hf.hasFDerivAt
  apply (hder.comp_hasDerivWithinAt _ hv).congr_of_eventuallyEq
  · exact nhdsWithin_le_nhds (eq.comp_tendsto ht).symm
  · exact (eq.comp_tendsto ht).eq_of_nhds.symm

private theorem regularChart (K : FiberCoordinates T) (X : Field T) (p : ℝ × N)
    (e : ModelChart n b N) (he : e ∈ T.smoothStructure.val) (hp : p.2 ∈ e.source)
    (E : ℝ × Euclidean n → Euclidean n)
    (hs : ∀ᶠ y in 𝓝 (coord e p), ContDiffAt ℝ (⊤ : ℕ∞) E y)
    (hx : ∀ q : ℝ × N, ∀ hq : q.2 ∈ e.source,
      X q = (K.equiv e he q.2 hq).symm (E (coord e q))) :
    Regular K X p := by
  intro d hd hy
  obtain ⟨U,ho,hu,F,hF,eq⟩ :=
    (manifoldContDiff_id (⊤ : ℕ∞) _ T.smoothStructure.property.1 p.2).2 d hd e he hy hp
  obtain ⟨V,vo,hv,A,hA,ha⟩ := TangentBundle.transition_smooth T K e d he hd _ hp hy
  let G := fun y : ℝ × Euclidean n => (y.1,F y.2)
  have ge : G (coord d p) = coord e p := Prod.ext rfl eq.eq_of_nhds
  have gt : Tendsto G (𝓝 (coord d p)) (𝓝 (coord e p)) := by
    rw [← ge]
    have hf : ContinuousAt F (coord d p).2 := hF.continuousOn.continuousAt (ho.mem_nhds hu)
    exact (continuous_fst.continuousAt.prodMk (hf.comp continuous_snd.continuousAt)).tendsto
  refine ⟨fun y => A (G y).2 (E (G y)), ?_, ?_⟩
  · filter_upwards [gt.eventually hs, continuous_snd.continuousAt.eventually
        (ho.eventually_mem hu), (continuous_snd.continuousAt.tendsto.comp gt).eventually
        (vo.eventually_mem hv)] with y hE hf hav
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) G y :=
      contDiffAt_fst.prodMk ((hF.contDiffAt (ho.mem_nhds hf)).comp y contDiffAt_snd)
    exact ((hA.contDiffAt (vo.mem_nhds hav)).comp y hg.snd).clm_apply (hE.comp y hg)
  · filter_upwards [continuous_snd.continuousAt.eventually (e.open_source.eventually_mem hp),
      eq.comp_tendsto (continuous_snd.tendsto p),
      (coordCont e hp).snd.eventually (vo.eventually_mem hv)] with q hq hEq hV
    intro hqd
    rw [hx q hq, show G (coord d q) = coord e q from Prod.ext rfl hEq]
    exact (ha q.2 hq hqd hV _).symm

private def Weight (T : Manifold n b N) (f : ℝ × N → ℝ) : Prop :=
  ∀ p : ℝ × N, ∀ d ∈ T.smoothStructure.val, p.2 ∈ d.source →
    ∃ B : ℝ × Euclidean n → ℝ,
      (∀ᶠ y in 𝓝 (coord d p), ContDiffAt ℝ (⊤ : ℕ∞) B y) ∧ ∀ᶠ q in 𝓝 p, f q = B (coord d q)

private theorem localWeight (T : Manifold n b N) (p : ℝ × N) {O : Set (ℝ × N)}
    (ho : O ∈ 𝓝 p) :
    ∃ f : ℝ × N → ℝ, Weight T f ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧
      ∀ᶠ q in 𝓝 p, f q = 1 := by
  obtain ⟨I,hi,V,hv,hs⟩ := mem_nhds_prod_iff.mp ho
  obtain ⟨r,hr,hi'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  let g : ContDiffBump p.1 := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  obtain ⟨U,hu,huo,hp⟩ := mem_nhds_iff.mp hv
  obtain ⟨η,hη,hc,ht,D,hd,hpd,he⟩ := fixedCutoff T {p.2} U isCompact_singleton huo
    (singleton_subset_iff.mpr hp)
  let f := fun q : ℝ × N => g q.1 * (η q.2).val
  have sub : tsupport f ⊆ tsupport g ×ˢ tsupport (fun x => (η x).val) := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro q hq
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (show g q.1 * (η q.2).val ≠ 0 from hq)
    exact ⟨subset_closure h1,subset_closure h2⟩
  refine ⟨f,?_,(g.hasCompactSupport.isCompact.prod hc).of_isClosed_subset
    (isClosed_tsupport _) sub,sub.trans ((prod_mono ?_ (ht.trans hu)).trans hs),?_⟩
  · intro q d hd' hq
    obtain ⟨A,ha,hqa,F,hF,hEq⟩ := (hη q.2).2 d hd' hq
    refine ⟨fun y => g y.1 * F y.2 0, ?_, ?_⟩
    · filter_upwards [continuous_snd.continuousAt.eventually (ha.eventually_mem hqa)] with y hy
      exact (g.contDiffAt.comp y contDiffAt_fst).mul
        ((contDiffAt_apply ℝ (fun _ : Fin 1 => ℝ) 0 _).comp y
          ((hF.contDiffAt (ha.mem_nhds hy)).comp y contDiffAt_snd))
    · filter_upwards [hEq.comp_tendsto (continuous_snd.tendsto q)] with w hw
      exact congrArg (fun v : Euclidean 1 => g w.1 * v 0) hw.symm
  · rw [g.tsupport_eq]
    exact hi'
  · filter_upwards [g.eventuallyEq_one.comp_tendsto (continuous_fst.tendsto p),
      continuous_snd.continuousAt.eventually (hd.eventually_mem (hpd rfl))] with q hq hq'
    exact (congrArg₂ (· * ·) (show g q.1 = 1 from hq) (he q.2 hq')).trans (one_mul _)

private abbrev graphPoint (H : unitInterval × M → N) (z : unitInterval × M) :=
  (z.1.val, H z)

private theorem localPatch (S : Manifold m a M) (K : FiberCoordinates T)
    (H : unitInterval × M → N) (hS : IsClosedManifold S) (hT : IsBoundaryless T)
    (h : IsEmbeddingIsotopy S T H) (W : Set N) (hw : IsOpen W) (hi : range H ⊆ W)
    (z : unitInterval × M) :
    ∃ (Y : Field T) (f : ℝ × N → ℝ), Weight T f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Prod.snd ⁻¹' W ∧ (∀ᶠ q in 𝓝 (graphPoint H z), f q = 1) ∧
      (∀ q ∈ tsupport f, Regular K Y q) ∧
      ∀ w, graphPoint H w ∈ tsupport f → Matches K H Y w := by
  classical
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 z.2
  obtain ⟨e,he,hy⟩ := T.smoothStructure.property.1.1 (H z)
  obtain ⟨_,_,E,_,hs,O,ho,hz,hd,hv⟩ :=
    (DTrackCharts.charts S T H hS hT h).2.2 z c hc e he hx hy
  let Y : Field T := fun q => if hq : q.2 ∈ e.source then
    (K.equiv e he q.2 hq).symm (E (coord e q)) else 0
  have ye (q : ℝ × N) (hq : q.2 ∈ e.source) :
      Y q = (K.equiv e he q.2 hq).symm (E (coord e q)) := dite_eq_left hq
  have hreg : ∀ᶠ q in 𝓝 (graphPoint H z), Regular K Y q := by
    have es : ∀ᶠ y in 𝓝 (coord e (graphPoint H z)), ContDiffAt ℝ (⊤ : ℕ∞) E y :=
      hs.mono fun _ h' => h'.2
    filter_upwards [ho.eventually_mem hz,
      (coordCont e (p := graphPoint H z) hy).eventually (eventually_eventually_nhds.mpr es)]
      with q hq hE
    exact regularChart K Y q e he (hd q hq) E hE ye
  obtain ⟨f,hf,hfc,hsub,h1⟩ := localWeight T (graphPoint H z)
    (inter_mem ((hw.preimage continuous_snd).mem_nhds (hi (mem_range_self z)))
      (inter_mem (ho.mem_nhds hz) hreg))
  refine ⟨Y,f,hf,hfc,fun _ hq => (hsub hq).1,h1,fun _ hq => (hsub hq).2.2,?_⟩
  intro w hw'
  have hwo := (hsub hw').2.1
  have hwe := hd _ hwo
  apply matchChart K H h.1.1 Y w e he hwe
  rw [ye (graphPoint H w) hwe, LinearEquiv.apply_symm_apply]
  exact (hv w hwo).2.2.2

private def Good (K : FiberCoordinates T) (W : Set N) (X : Field T) : Prop :=
  (∀ p, Regular K X p) ∧ IsCompact (closure {p | X p ≠ 0}) ∧
    closure {p | X p ≠ 0} ⊆ Prod.snd ⁻¹' W

private def blend (X Y : Field T) (f : ℝ × N → ℝ) : Field T :=
  fun q => (1 - f q) • X q + f q • Y q

private theorem blendGood (K : FiberCoordinates T) (W : Set N)
    (X Y : Field T) (f : ℝ × N → ℝ) (hx : Good K W X)
    (hf : Weight T f) (hc : HasCompactSupport f) (hw : tsupport f ⊆ Prod.snd ⁻¹' W)
    (hy : ∀ q ∈ tsupport f, Regular K Y q) : Good K W (blend X Y f) := by
  have outside (q) (hq : q ∉ tsupport f) : blend X Y f q = X q := by
    simp [blend, image_eq_zero_of_notMem_tsupport hq]
  have sub : closure {p | blend X Y f p ≠ 0} ⊆ closure {p | X p ≠ 0} ∪ tsupport f := by
    apply closure_minimal _ (isClosed_closure.union (isClosed_tsupport _))
    intro p hp
    by_cases h : p ∈ tsupport f
    · exact Or.inr h
    · exact Or.inl (subset_closure (show X p ≠ 0 by rw [← outside p h]; exact hp))
  refine ⟨?_,(hx.2.1.union hc.isCompact).of_isClosed_subset isClosed_closure sub,
    sub.trans (union_subset hx.2.2 hw)⟩
  intro p d hd hp
  obtain ⟨A,ha,ea⟩ := hx.1 p d hd hp
  by_cases h : p ∈ tsupport f
  · obtain ⟨B,hb,eb⟩ := hy p h d hd hp
    obtain ⟨C,hc',ec⟩ := hf p d hd hp
    refine ⟨fun y => (1 - C y) • A y + C y • B y,?_,?_⟩
    · filter_upwards [ha,hb,hc'] with y h1 h2 h3
      exact ((contDiffAt_const.sub h3).smul h1).add (h3.smul h2)
    · filter_upwards [ea,eb,ec] with q h1 h2 h3
      intro hq
      simp only [blend, map_add, map_smul, h1 hq, h2 hq, h3]
  · refine ⟨A,ha,?_⟩
    filter_upwards [ea,(isClosed_tsupport f).isOpen_compl.eventually_mem h] with q h1 h2
    intro hq
    rw [outside q h2, h1 hq]

/-- Extend the region of agreement without losing any previous agreement. -/
private def CanExtend (K : FiberCoordinates T) (H : unitInterval × M → N)
    (W : Set N) (A : Set (ℝ × N)) : Prop :=
  ∀ X, Good K W X → ∃ Z, Good K W Z ∧
    ∀ z, Matches K H X z ∨ graphPoint H z ∈ A → Matches K H Z z

omit [TopologicalSpace M] in
private theorem patchExtends (K : FiberCoordinates T) (H : unitInterval × M → N)
    (W : Set N) (Y : Field T) (f : ℝ × N → ℝ) (hf : Weight T f)
    (hc : HasCompactSupport f) (hw : tsupport f ⊆ Prod.snd ⁻¹' W)
    (hy : ∀ q ∈ tsupport f, Regular K Y q)
    (hm : ∀ z, graphPoint H z ∈ tsupport f → Matches K H Y z) :
    CanExtend K H W {q | f q = 1} := by
  intro X hx
  refine ⟨blend X Y f,blendGood K W X Y f hx hf hc hw hy,?_⟩
  intro z hz d hd hzd
  by_cases h0 : f (graphPoint H z) = 0
  · have mx := hz.resolve_right (show f (graphPoint H z) ≠ 1 by rw [h0]; exact zero_ne_one)
    have he : blend X Y f (graphPoint H z) = X (graphPoint H z) := by simp [blend,h0]
    rw [he]
    exact mx d hd hzd
  have my := hm z (subset_closure h0) d hd hzd
  have he : blend X Y f (graphPoint H z) = Y (graphPoint H z) := by
    rcases hz with mx | h1
    · have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) z.1.val z.1.property
      have eq : X (graphPoint H z) = Y (graphPoint H z) :=
        (K.equiv d hd (H z) hzd).injective
          (((mx d hd hzd).derivWithin hu).symm.trans (my.derivWithin hu))
      rw [blend,eq,← add_smul,sub_add_cancel,one_smul]
    · change f (graphPoint H z) = 1 at h1
      simp [blend,h1]
  rw [he]
  exact my

theorem extendVelocity : Contracts.extendVelocityType.{u,v} := by
  intro m n a b M N _ _ S T H hS hT h W hw hi
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists T
  have compact : IsCompact (range (graphPoint H)) :=
    (DTrackCharts.charts S T H hS hT h).2.1
  have ext : CanExtend K H W (range (graphPoint H)) := by
    apply compact.induction_on (p := CanExtend K H W)
    · exact fun X hx => ⟨X,hx,fun _ h' => h'.resolve_right (notMem_empty _)⟩
    · intro A B hs hb X hx
      obtain ⟨Y,hy,hm⟩ := hb X hx
      exact ⟨Y,hy,fun z hz => hm z (hz.imp_right fun h' => hs h')⟩
    · intro A B ha hb X hx
      obtain ⟨Y,hy,hm⟩ := ha X hx
      obtain ⟨Z,hz,hn⟩ := hb Y hy
      refine ⟨Z,hz,?_⟩
      rintro z (h' | h' | h')
      · exact hn z (.inl (hm z (.inl h')))
      · exact hn z (.inl (hm z (.inr h')))
      · exact hn z (.inr h')
    · rintro _ ⟨z,rfl⟩
      obtain ⟨Y,f,hf,hc,hs,h1,hy,hm⟩ := localPatch S K H hS hT h W hw hi z
      exact ⟨_,nhdsWithin_le_nhds h1,patchExtends K H W Y f hf hc hs hy hm⟩
  have zeroGood : Good K W (fun _ => 0) := by
    refine ⟨?_,by simp,by simp⟩
    intro p d hd hp
    exact ⟨fun _ => 0,Eventually.of_forall fun _ => contDiffAt_const,
      Eventually.of_forall fun _ _ => map_zero _⟩
  obtain ⟨X,⟨hx,hc,hs⟩,hm⟩ := ext _ zeroGood
  exact ⟨K,X,hx,hc,hs,fun z => hm z (.inr (mem_range_self z))⟩

end
end JointTopology.Differential
