import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHeightImmersion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHeightValues
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBaire
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DProperDouble
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import Batteries.Tactic.OpenPrivate

namespace JointTopology.GeneralPosition
open SmoothManifolds RegularLevelData JetAtlas JetTest HeightValues DoubleData
  ProperDoubleData Filter Topology Set MorseData
open private closedDiscrete ofCompactTest from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DProperDouble
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {n d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {T : Manifold d .euclidean (Euclidean d)}

private lemma localInverseTest {F : Euclidean n → ℝ × Euclidean d} {x : Euclidean n}
    (hs : ContDiffAt ℝ (⊤ : ℕ∞) F x) (hi : Function.Injective (fderiv ℝ F x)) :
    ∃ U ∈ 𝓝 x, InjOn F U := by
  let J := fderiv ℝ F x
  obtain ⟨L,hL⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let A := L.toContinuousLinearMap
  have he : A.comp J = (ContinuousLinearEquiv.refl ℝ (Euclidean n) : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
  have hd : HasStrictFDerivAt (A ∘ F) (A.comp J) x :=
    A.hasStrictFDerivAt.comp x (hs.hasStrictFDerivAt (by simp))
  rw [he] at hd
  refine ⟨_,hd.eventually_left_inverse,?_⟩
  intro p hp q hq e
  exact hp.symm.trans ((congrArg _ (show (A ∘ F) p = (A ∘ F) q by simp [e])).trans hq)

omit [TopologicalSpace M] in
private lemma noTriple {Y : Type*} {f : M → Y}
    (ht : ∀ x : Fin 3 → M, Function.Injective x →
      ¬ (∀ j : Fin 2, f (x 0) = f (x j.succ))) : TripleFree f := by
  intro z
  by_cases h : Set.Subsingleton {x | f x = z}
  · exact Or.inl h
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp h
  refine Or.inr ⟨x,y,?_⟩
  intro p hp
  by_contra! hn
  change f x = z at hx
  change f y = z at hy
  apply ht ![x,y,p]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hn.1,hn.2,hn.1.symm,hn.2.symm]
  · intro j
    fin_cases j <;> simp [hx,hy,hp]

private lemma finiteDoubles {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (S : Manifold n a M) (f : M → Y) (hc : Continuous f) (hp : IsProper f)
    (hl : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U)
    (hi : ∀ x : Fin 2 → M, DoublePair f (x 0) (x 1) →
      ∀ᶠ y in 𝓝 x, f (y 0) = f (y 1) → y = x) :
    ClosedLocallyFinite (images f) ∧ ClosedLocallyFinite (preimages f) := by
  let := S.topologicalManifold.hausdorff
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let P := {x : Fin 2 → M | DoublePair f (x 0) (x 1)}
  have hP : IsClosed P ∧ IsDiscrete P := by
    apply closedDiscrete
    intro x
    by_cases he : f (x 0) = f (x 1)
    · by_cases h : x 0 = x 1
      · obtain ⟨U,hU,hu⟩ := hl (x 0)
        have hv : U ∈ 𝓝 (x 1) := h ▸ hU
        refine ⟨_,inter_mem ((continuous_apply 0).continuousAt.preimage_mem_nhds hU)
          ((continuous_apply 1).continuousAt.preimage_mem_nhds hv),finite_empty.subset ?_⟩
        exact fun y hy => (hy.2.1 (hu hy.1.1 hy.1.2 hy.2.2)).elim
      · exact ⟨_,hi x ⟨h,he⟩,(finite_singleton x).subset fun y hy => hy.1 hy.2.2⟩
    · have ce (i : Fin 2) : Continuous (fun x : Fin 2 → M => f (x i)) := hc.comp (continuous_apply i)
      have ho := (isClosed_eq (ce 0)
        (ce 1)).isOpen_compl
      exact ⟨_,ho.mem_nhds (show x ∈ _ from he),finite_empty.subset fun y hy =>
        (hy.1 hy.2.2).elim⟩
  have H (K : Set Y) (hk : IsCompact K) : (f ⁻¹' K ∩ preimages f).Finite := by
    have hK : IsCompact (univ.pi fun _ : Fin 2 => f ⁻¹' K) :=
      isCompact_univ_pi fun _ => hp K hk
    have hfin := (hK.inter_right hP.1).finite (hP.2.mono inter_subset_right)
    apply (hfin.image (fun x => x 0)).subset
    rintro x ⟨hx,y,hxy⟩
    refine ⟨![x,y],⟨?_,hxy⟩,rfl⟩
    intro j _
    fin_cases j
    · exact hx
    · change f y ∈ K
      rw [← hxy.2]
      exact hx
  constructor
  · apply ofCompactTest
    intro K hk
    apply ((H K hk).image f).subset
    rintro _ ⟨hx,x,hx',rfl⟩
    exact ⟨x,⟨hx,hx'⟩,rfl⟩
  · apply ofCompactTest
    intro K hk
    exact (H _ (hk.image hc)).subset (fun x h => ⟨⟨x,h.1,rfl⟩,h.2⟩)

private lemma chartImmersion (ht : HasStandardEuclideanChart T)
    {h : M → ℝ} {g : SmoothMaps S T} (hg : HeightImmersion.immersive h g)
    (x : M) :
    ∃ (c : Chart S) (F : Euclidean n → ℝ × Euclidean d),
        x ∈ c.val.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (c.val x).val ∧
        (∀ᶠ y in 𝓝 x, F (c.val y).val = (h y,g.val y)) ∧
        Function.Injective (fderiv ℝ F (c.val x).val) := by
  obtain ⟨c,b,H,G,⟨_,hx,U,ho,hu,hH,eH⟩,hb,⟨V,hv,hw,hG,eG⟩,hk⟩ := hg x
  obtain ⟨R,⟨⟨W,hw',hz,hR⟩,hs⟩,er⟩ := inverseChart ht b hb
  let p := (c.val x).val
  have ep : G p = (b.val (g.val x)).val := eG.eq_of_nhds
  have dr : ContDiffAt ℝ (⊤ : ℕ∞) R (G p) := by
    rw [ep]
    exact hR.contDiffAt (hw'.mem_nhds hz)
  have dg := hG.contDiffAt (hv.mem_nhds hw)
  have dh := hH.contDiffAt (ho.mem_nhds hu)
  refine ⟨c,fun z => (H z,(R ∘ G) z),hx,dh.prodMk (dr.comp p dg),?_,?_⟩
  · filter_upwards [eH,eG,(g.property x).1.eventually er] with y h1 h2 h3
    exact Prod.ext h1 ((congrArg R h2).trans h3)
  · have hJ := (dh.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((dr.differentiableAt (by simp)).hasFDerivAt.comp p
        (dg.differentiableAt (by simp)).hasFDerivAt)
    rw [hJ.fderiv]
    have inj : Function.Injective (fderiv ℝ R (G p)) := by
      rw [ep]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ R (b.val (g.val x)).val).toLinearMap) rfl).mpr hs
    intro v w e
    apply sub_eq_zero.mp
    apply hk
    · rw [map_sub,sub_eq_zero]
      exact congrArg Prod.fst e
    · rw [map_sub,sub_eq_zero]
      exact inj (congrArg Prod.snd e)

private lemma constantMap (S : Manifold n a M) (T : Manifold d .euclidean (Euclidean d)) :
    Nonempty (SmoothMaps S T) := by
  refine ⟨⟨fun _ => 0, fun x => ⟨continuousAt_const,?_⟩⟩⟩
  intro c _ b _ _ _
  exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (b 0).val,contDiffOn_const,
    EventuallyEq.rfl⟩

theorem properImmersion : properImmersionType.{u} := by
  intro n a M _ S hS hn
  obtain ⟨_,h,_,_,_,_,hb,hk,hm,hi,hj⟩ := Exhaustion.exhaustion S hS hn
  let T := RegularLevels.standardEuclideanManifold (2*n-1)
  have ht : HasStandardEuclideanChart T := RegularLevels.standardEuclideanManifold_standard _
  let := smoothTopology S T
  let := constantMap S T
  have ht' : ∃ b : Chart T, b.val.source = univ ∧ ∀ y, (b.val y).val = y := by
    obtain ⟨b,bm,bs,be⟩ := ht
    exact ⟨⟨b,bm⟩,bs,be⟩
  obtain ⟨A,⟨U,hu,eu⟩,ha⟩ := HeightImmersion.generic S hS hn h hm hb hk hi hj T ht'
  obtain ⟨B,⟨V,hv,ev⟩,_,hv'⟩ := HeightValues.general S hS hn h hm.1 hj T ht
  have dense := (DBaire.completeTests S T hS (HeightValues.boundaryless T)).2
    (fun j => U j ∩ V j) (fun j => (hu j).1.inter (hv j).1)
    (fun j => (hu j).2.inter_of_isOpen_left (hv j).2 (hu j).1)
  obtain ⟨g,hg⟩ := dense.nonempty
  have hA := ha g (eu.symm ▸ mem_iInter.mpr fun j => (mem_iInter.mp hg j).1)
  obtain ⟨hB,h3⟩ := hv' g (ev.symm ▸ mem_iInter.mpr fun j => (mem_iInter.mp hg j).2)
  let f := fun x => (h x,g.val x)
  have charts := chartImmersion ht hA
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    by
      obtain ⟨c,F,hx,hs,he,_⟩ := charts x
      have cc : ContinuousAt (fun y => (c.val y).val) x :=
        continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx)
      exact (hs.continuousAt.comp (f := fun y => (c.val y).val) cc).congr he
  have hp : IsProper f := by
    intro K hK
    obtain ⟨t,htK⟩ := (hK.image continuous_fst).bddAbove
    exact (hk t).of_isClosed_subset (hK.isClosed.preimage hc)
      fun x hx => htK ⟨f x,hx,rfl⟩
  have hl (x) : ∃ U ∈ 𝓝 x, InjOn f U := by
    obtain ⟨c,F,hx,hs,he,hinj⟩ := charts x
    obtain ⟨U,hu,hu'⟩ := localInverseTest hs hinj
    have cc : ContinuousAt (fun y => (c.val y).val) x :=
      continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx)
    refine ⟨_,inter_mem (c.val.open_source.mem_nhds hx)
      (inter_mem (cc.preimage_mem_nhds hu) he),?_⟩
    intro p h1 q h2 e
    exact c.val.injOn h1.1 h2.1 (Subtype.ext (hu' h1.2.1 h2.2.1
      (h1.2.2.trans (e.trans h2.2.2.symm))))
  have hj' (x : Fin 2 → M) (hx : DoublePair f (x 0) (x 1)) : Function.Injective x := by
    intro i j
    have hne := hx.1
    fin_cases i <;> fin_cases j <;> simp [hne,hne.symm]
  have eq (x : Fin 2 → M) : pair h g.val x = 0 ↔ f (x 0) = f (x 1) :=
    sub_eq_zero (a := f (x 0)) (b := f (x 1))
  have loc := finiteDoubles S f hc hp hl fun x hx =>
    ((hB x (hj' x hx) ((eq x).mpr hx.2)).2).mono fun y hy e => hy ((eq y).mpr e)
  exact ⟨f,hp,charts,fun x hx => (hB x (hj' x hx) ((eq x).mpr hx.2)).1,
    loc.1,loc.2,noTriple h3⟩

end
end JointTopology.GeneralPosition
