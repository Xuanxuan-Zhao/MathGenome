import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMorseOpen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import Batteries.Tactic.OpenPrivate

namespace JointTopology.MorseOpen
open SmoothManifolds MorseData Filter Topology Set
open scoped ContDiff
open private nearby smoothAt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {p : M} {c : ModelChart n a M} {g : Euclidean n → ℝ}

lemma extension (f : Functions S) (p : M) :
    ∃ c g, IsChartExtension S f.val p c g := by
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨U,ho,hx,F,hF,he⟩ := (f.property p).2 c hc hp
  refine ⟨c,fun z => F z 0,hc,hp,U,ho,hx,?_,?_⟩
  · exact (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp_contDiffOn hF
  · exact he.fun_comp (fun v => v 0)

private lemma regular {f : M → ℝ} (he : IsChartExtension S f p c g)
    (hd : fderiv ℝ g (c p).val ≠ 0) : ¬ IsCritical S f p := by
  rintro ⟨d,h,hh⟩
  exact hd (Hessian.change S f p c d g h hh he).1.2

private noncomputable def jet (c : ModelChart n a M) (f : M → ℝ)
    (g : Euclidean n → ℝ) (x : M) : Jet M n :=
  (x,f x,fderiv ℝ g (c x).val,chartHessian g (c x).val)

private lemma jetContinuous {f : M → ℝ} (he : IsChartExtension S f p c g) :
    ContinuousAt (jet c f g) p := by
  have ht := continuous_subtype_val.continuousAt.comp (c.continuousAt he.2.1)
  have hg := smoothAt he
  have hd := hg.fderiv_right (m := ∞) (by simp)
  have hh := hd.fderiv_right (m := 1) (by simp)
  have hf : ContinuousAt f p :=
    (hg.continuousAt.comp (f := fun q => (c q).val) ht).congr he.2.2.choose_spec.2.2.2
  exact continuousAt_id.prodMk (hf.prodMk
    ((hd.continuousAt.comp (f := fun q => (c q).val) ht).prodMk (hh.continuousAt.comp (f := fun q => (c q).val) ht)))

theorem finiteCritical : finiteType.{u} := by
  intro n a M _ _ S f hf
  have hc : IsClosed {x | IsCritical S f x} := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro x hx
    obtain ⟨c,g,he⟩ := extension (S := S) ⟨f,hf.1⟩ x
    have hd : fderiv ℝ g (c x).val ≠ 0 := fun hz => hx ⟨c,g,he,hz⟩
    have ht : ContinuousAt (fun q => fderiv ℝ g (c q).val) x :=
      (jetContinuous he).snd.snd.fst
    filter_upwards [nearby he, ht.eventually (isOpen_ne.mem_nhds hd)] with q hq hn
    exact regular hq hn
  apply hc.isCompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp (Hessian.isolated S f x (hf.2 x hx))
  exact ⟨U,ho,Subset.antisymm (fun _ h => hU h.1 h.2) (singleton_subset_iff.mpr ⟨hm,hx⟩)⟩

variable [CompactSpace M]

private lemma localTest (f : Functions S) (he : IsChartExtension S f.val p c g)
    {V : Set (Jet M n)} (hv : V ∈ 𝓝 (jet c f.val g p)) :
    letI := cTwo S
    ∃ K ∈ 𝓝 p, ∀ᶠ h in 𝓝 f, ∀ x ∈ K, ∃ G, IsChartExtension S h.val x c G ∧
      jet c h.val G x ∈ V := by
  let := cTwo S
  let := S.topologicalManifold.hausdorff
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp hv
  obtain ⟨U,hu,huo,hum⟩ := mem_nhds_iff.mp
    ((nearby he).and ((jetContinuous he).eventually (ho.mem_nhds hm)))
  obtain ⟨K,hk,hp,hku⟩ := exists_compact_subset huo hum
  let B := {h : Functions S | ∀ x ∈ K, ∃ G, IsChartExtension S h.val x c G ∧
      jet c h.val G x ∈ W}
  have hb : IsOpen B := TopologicalSpace.GenerateOpen.basic _
    ⟨c,he.1,K,hk,fun _ hx => (hu (hku hx)).1.2.1,W,ho,rfl⟩
  have hf : f ∈ B := fun _ hx => ⟨g,hu (hku hx)⟩
  refine ⟨K,mem_interior_iff_mem_nhds.mp hp,?_⟩
  filter_upwards [hb.mem_nhds hf] with h hh x hx
  obtain ⟨G,hG,hW⟩ := hh x hx
  exact ⟨G,hG,hw hW⟩

omit [CompactSpace M] in
private lemma uniformize (f : Functions S) {A : Set M} (ha : IsCompact A)
    (P : ℝ → Functions S → M → Prop)
    (mono : ∀ {r s h x}, r ≤ s → P s h x → P r h x)
    (loc : letI := cTwo S
           ∀ x ∈ A, ∃ K ∈ 𝓝 x, ∃ r : ℝ, 0 < r ∧ ∀ᶠ h in 𝓝 f, ∀ y ∈ K, P r h y) :
    letI := cTwo S
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ h in 𝓝 f, ∀ y ∈ A, P r h y := by
  let := cTwo S
  apply ha.induction_on (p := fun B => ∃ r : ℝ, 0 < r ∧ ∀ᶠ h in 𝓝 f, ∀ y ∈ B, P r h y)
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ hy => (notMem_empty _ hy).elim⟩
  · rintro s t hst ⟨r,hr,he⟩
    exact ⟨r,hr,he.mono fun _ h _ hy => h _ (hst hy)⟩
  · rintro s t ⟨r,hr,he⟩ ⟨b,hb,hb'⟩
    refine ⟨min r b,lt_min hr hb,?_⟩
    filter_upwards [he,hb'] with h h₁ h₂ y hy
    exact hy.elim (fun hs => mono (min_le_left _ _) (h₁ y hs))
      (fun ht => mono (min_le_right _ _) (h₂ y ht))
  · intro x hx
    obtain ⟨K,hk,hp⟩ := loc x hx
    exact ⟨K,mem_nhdsWithin_of_mem_nhds hk,hp⟩

private lemma nonsingular_iff (H : Euclidean n →L[ℝ] Cov n) :
    IsNonsingular H ↔ Function.Injective H := by
  constructor
  · intro hn v w he
    apply sub_eq_zero.mp
    apply hn
    rw [map_sub,he,sub_self]
    exact fun _ => rfl
  · intro hi v hv
    apply hi
    rw [map_zero]
    exact ContinuousLinearMap.ext hv

theorem isOpenMorse : openType.{u} := by
  intro n a M _ _ S
  let := cTwo S
  rw [isOpen_iff_eventually]
  rintro f ⟨hf,hi⟩
  let P := fun (_ : ℝ) (h : Functions S) (x : M) =>
    IsCritical S h.val x → IsNondegenerateCritical S h.val x ∧ x ∉ boundary S
  suffices H : ∃ r : ℝ, 0 < r ∧ ∀ᶠ h in 𝓝 f, ∀ y ∈ (univ : Set M), P r h y by
    obtain ⟨r,_,hr⟩ := H
    filter_upwards [hr] with h hh
    exact ⟨⟨h.property,fun x hx => (hh x trivial hx).1⟩,fun x hx => (hh x trivial hx).2⟩
  apply uniformize f isCompact_univ P (fun _ h => h)
  intro x _
  by_cases hx : IsCritical S f.val x
  · obtain ⟨c,g,H,⟨hc,rfl⟩,hn⟩ := hf.2 x hx
    let V := {z : Jet M n | z.1 ∉ boundary S ∧ Function.Injective z.2.2.2}
    have ho : IsOpen V := ((isClosed_intrinsicBoundary S).isOpen_compl.preimage
      continuous_fst).inter (ContinuousLinearMap.isOpen_injective.preimage
        continuous_snd.snd.snd)
    have hm : jet c f.val g x ∈ V := ⟨hi x hx,(nonsingular_iff _).mp hn⟩
    obtain ⟨K,hk,he⟩ := localTest f hc.1 (ho.mem_nhds hm)
    refine ⟨K,hk,1,one_pos,?_⟩
    filter_upwards [he] with h hh y hy
    rintro ⟨d,G,hG⟩
    obtain ⟨u,hu,hy',hinj⟩ := hh y hy
    exact ⟨⟨c,u,_,⟨(Hessian.change S h.val y c d u G hG hu).1,rfl⟩,
      (nonsingular_iff _).mpr hinj⟩,hy'⟩
  · obtain ⟨c,g,hg⟩ := extension f x
    let V := {z : Jet M n | z.2.2.1 ≠ 0}
    have ho : IsOpen V := isOpen_ne.preimage continuous_snd.snd.fst
    have hm : jet c f.val g x ∈ V := fun hz => hx ⟨c,g,hg,hz⟩
    obtain ⟨K,hk,he⟩ := localTest f hg (ho.mem_nhds hm)
    refine ⟨K,hk,1,one_pos,?_⟩
    filter_upwards [he] with h hh y hy
    obtain ⟨u,hu,hne⟩ := hh y hy
    exact fun hcrit => (regular hu hne hcrit).elim

theorem uniformLower : lowerType.{u} := by
  intro n a M _ _ S f U ho hu N hN
  let := cTwo S
  let P := fun (r : ℝ) (h : Functions S) (x : M) => ∃ c g,
    IsChartExtension S h.val x c g ∧ r ≤ N c x (fderiv ℝ g (c x).val) ∧
    ¬ IsCritical S h.val x
  apply uniformize f ho.isClosed_compl.isCompact P
  · rintro r s h x hrs ⟨c,g,hg,hs,hx⟩
    exact ⟨c,g,hg,hrs.trans hs,hx⟩
  intro x hx
  obtain ⟨c,g,hg⟩ := extension f x
  have hd : fderiv ℝ g (c x).val ≠ 0 := fun hz => hx (hu ⟨c,g,hg,hz⟩)
  obtain ⟨hcont,hpos⟩ := hN c hg.1 x hg.2.1 (fderiv ℝ g (c x).val)
  obtain ⟨r,hr,hlt⟩ := exists_between (hpos hd)
  let V := {z : Jet M n | r < N c z.1 z.2.2.1 ∧ z.2.2.1 ≠ 0}
  have hv : V ∈ 𝓝 (jet c f.val g x) := by
    have ht : ContinuousAt (fun z : Jet M n => N c z.1 z.2.2.1) (jet c f.val g x) :=
      hcont.comp (x := jet c f.val g x) (f := fun z : Jet M n => (z.1,z.2.2.1))
        (continuous_fst.prodMk continuous_snd.snd.fst).continuousAt
    exact inter_mem (ht.preimage_mem_nhds (Ioi_mem_nhds hlt))
      (show {z : Jet M n | z.2.2.1 ≠ 0} ∈ 𝓝 (jet c f.val g x) from
        (show IsOpen {z : Jet M n | z.2.2.1 ≠ 0} from
          isOpen_ne.preimage continuous_snd.snd.fst).mem_nhds hd)
  obtain ⟨K,hk,he⟩ := localTest f hg hv
  refine ⟨K,hk,r,hr,?_⟩
  filter_upwards [he] with h hh y hy
  obtain ⟨u,hu,hl,hn⟩ := hh y hy
  exact ⟨c,u,hu,le_of_lt hl,regular hu hn⟩

end JointTopology.MorseOpen
