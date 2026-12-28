import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SHeightPushforward
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace JointTopology.Marking
open SmoothManifolds SmoothManifolds.ProductData SmoothManifolds.TransverseHomotopy
  SmoothManifolds.TransverseHomotopyData Filter Topology Set
open private transportManifold from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
open private affineTime pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]

private theorem vertical_surj {t : unitInterval} {G : Euclidean (n+1) → ℝ}
    {L : ℝ → Euclidean (n+1)} (hL : DifferentiableAt ℝ L t.val)
    (hG : DifferentiableAt ℝ G (L t.val))
    (he : ∀ᶠ s : unitInterval in 𝓝 t, G (L s.val) = s.val) :
    Function.Surjective (fderiv ℝ G (L t.val)) := by
  have he' : G ∘ L =ᶠ[𝓝[unitInterval] t.val] id := by
    rw [← map_nhds_subtype_val]
    exact he
  have hd := (hG.hasFDerivAt.comp t.val hL.hasFDerivAt).hasFDerivWithinAt (s := unitInterval)
  have eq := (uniqueDiffOn_Icc_zero_one t.val t.property).eq
    (hd.congr_of_eventuallyEq he'.symm (Eventually.self_of_nhds he).symm)
    (hasFDerivAt_id (𝕜 := ℝ) t.val).hasFDerivWithinAt
  exact fun r => ⟨fderiv ℝ L t.val r, DFunLike.congr_fun eq r⟩

private theorem flatten :
    ∃ ρ : unitInterval → unitInterval, Continuous ρ ∧
      (∀ᶠ t in 𝓝 (0 : unitInterval), ρ t = 0) ∧
      (∀ᶠ t in 𝓝 (1 : unitInterval), ρ t = 1) := by
  let f : unitInterval → ℝ := fun t => 3 * t.val - 1
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨fun t => ⟨Real.smoothTransition (f t), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩,
    (Real.smoothTransition.continuous.comp hf).subtype_mk _, ?_, ?_⟩
  · filter_upwards [hf.continuousAt.eventually
      (gt_mem_nhds (show f 0 < 0 by simp [f]))] with t ht
    exact Subtype.ext (Real.smoothTransition.zero_of_nonpos (le_of_lt ht))
  · filter_upwards [hf.continuousAt.eventually
      (lt_mem_nhds (show 1 < f 1 by norm_num [f]))] with t ht
    exact Subtype.ext (Real.smoothTransition.one_of_one_le (le_of_lt ht))

variable (E : Manifold n .euclidean X)
  (I : Manifold 1 .halfSpace unitInterval)
  (hi : I.smoothStructure.val = maximalExtension (⊤ : ℕ∞) intervalAtlas)
  (C : ProductCoordinates n .euclidean 1 .halfSpace .halfSpace)
  (R : Manifold (n+1) .halfSpace (X × unitInterval))
  (hr : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
    (productAtlas C E.smoothStructure.val I.smoothStructure.val))

include hi hr in
private theorem forward (B : Manifold n a X) (g : X → X) (hg : IsSmooth B E g)
    (p : X × unitInterval) (c) (hc : c ∈ B.smoothStructure.val) (hx : p.1 ∈ c.source)
    (d) (hd : d ∈ R.smoothStructure.val) (hp : (g p.1,p.2) ∈ d.source) :
    JointExtension (fun y : X × unitInterval => ((c y.1).val,y.2.val))
      (fun y => (d (g y.1,y.2)).val) p := by
  obtain ⟨q,hq,ht,A,_,ha,_,ea,_⟩ := affineTime p.2
  obtain ⟨b,hb,hx'⟩ := E.smoothStructure.property.1.1 (g p.1)
  obtain ⟨U,ho,hu,F,hF,he⟩ := (hg p.1).2 c hc b hb hx hx'
  have hid : IsSmooth R R id := manifoldContDiff_id _ _ R.smoothStructure.property.1
  have fam := ((DCoordinates.product.{u,0,u} E I C R hr).2.2.1 R id).mp hid
  have cont : ContinuousAt (fun y : X × unitInterval => (g y.1,y.2)) p :=
    ((hg p.1).1.comp continuous_fst.continuousAt).prodMk_nhds continuous_snd.continuousAt
  refine pullLocal (h := fun y : X × unitInterval => (g y.1,y.2)) (y := p)
    (fam.2 (g p.1,p.2) b hb q (intervalAtlas_subset I hi hq) d hd hx' ht hp) cont
    (fun y => ((c y.1).val,y.2.val))
    (fun w : Euclidean n × ℝ => (F w.1,A w.2)) (Prod.fst ⁻¹' U)
    (ho.preimage continuous_fst) hu
    ((hF.comp contDiffOn_fst (fun _ h => h)).prodMk (ha.comp contDiff_snd).contDiffOn) ?_
  filter_upwards [he.comp_tendsto (continuous_fst.continuousAt (x := p))] with y ey
  exact Prod.ext ey (ea y.2)

include hi hr in
private theorem productHeight : IsSubmersiveHeight R := by
  intro p d hd hp
  obtain ⟨q,hq,ht,_,B,_,hB,_,eB⟩ := affineTime p.2
  have hs := (DCoordinates.product.{u,0,u} E I C R hr).2.1
  obtain ⟨U,ho,hu,K,hK,ek⟩ := (hs p).2 d hd q (intervalAtlas_subset I hi hq) hp ht
  let G := B ∘ K
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G U := hB.comp_contDiffOn hK
  have eg : (fun y => G (d y).val) =ᶠ[𝓝 p] (fun y => y.2.val) := by
    filter_upwards [ek] with y ey
    exact (congrArg B ey).trans (eB y.2)
  refine ⟨U,ho,hu,G,hG,eg,?_⟩
  obtain ⟨c,hc,hx⟩ := E.smoothStructure.property.1.1 p.1
  obtain ⟨V,hv,hw,F,hF,ef⟩ := forward E I hi C R hr E id
    (manifoldContDiff_id _ _ E.smoothStructure.property.1) p c hc hx d hd hp
  let L : ℝ → Euclidean (n+1) := fun t => F ((c p.1).val,t)
  have hl : DifferentiableAt ℝ L p.2.val :=
    ((hF.contDiffAt (hv.mem_nhds hw)).differentiableAt (by simp)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have el : L p.2.val = (d p).val := ef.eq_of_nhds
  rw [← el]
  refine vertical_surj (t := p.2) hl ?_ ?_
  · rw [el]
    exact (hG.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  · have ht' : Tendsto (fun t : unitInterval => (p.1,t)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ef.comp_tendsto ht',eg.comp_tendsto ht'] with s es et
    exact (congrArg G es).trans et

variable (H : (X × unitInterval) ≃ₜ (X × unitInterval))
  (time : ∀ y, (H.symm y).2 = y.2)

include time in
private theorem transportedHeight (hs : IsSubmersiveHeight R) :
    IsSubmersiveHeight (transportManifold R H) := by
  rintro z _ ⟨d,hd,rfl⟩ hz
  obtain ⟨U,ho,hu,G,hG,eg,sur⟩ := hs (H.symm z) d hd hz.2
  refine ⟨U,ho,hu,G,hG,?_,sur⟩
  filter_upwards [eg.comp_tendsto (H.symm.continuous.continuousAt (x := z))] with y ey
  exact ey.trans (congrArg Subtype.val (time y))

include hi hr time in
private theorem collar (B : Manifold n a X) (f : X ≃ₜ X)
    (hf : IsSmooth E B f) (hg : IsSmooth B E f.symm)
    (t : unitInterval)
    (hend : ∀ᶠ s in 𝓝 t, ∀ x, H.symm (x,s) = (f.symm x,s)) :
    HasProductCollar B (transportManifold R H) t := by
  refine ⟨interior {s | ∀ x, H.symm (x,s) = (f.symm x,s)}, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hend), ?_⟩
  rintro z hz c hc _ ⟨d,hd,rfl⟩ hx hdz
  have he : ∀ᶠ y in 𝓝 z, H.symm y = (f.symm y.1,y.2) := by
    have hev : ∀ᶠ s in 𝓝 z.2, ∀ x, H.symm (x,s) = (f.symm x,s) :=
      mem_interior_iff_mem_nhds.mp hz
    filter_upwards [continuous_snd.continuousAt.eventually hev] with y hy
    exact hy y.1
  have hp : H.symm z ∈ d.source := hdz.2
  have ez := he.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · obtain ⟨U,ho,hu,F,hF,ef⟩ := forward E I hi C R hr B f.symm hg z c hc hx d hd
      (ez ▸ hp)
    refine ⟨U,ho,hu,F,hF,?_⟩
    filter_upwards [ef,he] with y ey e
    exact ey.trans (congrArg (fun w => (d w).val) e.symm)
  · have hs : IsSmooth R B (f ∘ Prod.fst) :=
      manifoldContDiff_comp _ _ _ _ E.smoothStructure.property.1.1 _ _
        (DCoordinates.product.{u,0,u} E I C R hr).1 hf
    have hx' : f (H.symm z).1 ∈ c.source := by rw [ez]; simpa using hx
    obtain ⟨U,ho,hu,F,hF,ef⟩ := (hs (H.symm z)).2 d hd c hc hp hx'
    refine ⟨U,ho,hu,F,hF,?_⟩
    filter_upwards [ef.comp_tendsto (H.symm.continuous.continuousAt (x := z)),he] with y ey e
    change F (d (H.symm y)).val = (c (f (H.symm y).1)).val at ey
    exact ey.trans (by rw [e]; simp)
  · obtain ⟨U,ho,hu,G,hG,eg,_⟩ := productHeight E I hi C R hr (H.symm z) d hd hp
    refine ⟨U,ho,hu,G,hG,?_⟩
    filter_upwards [eg.comp_tendsto (H.symm.continuous.continuousAt (x := z))] with y ey
    exact ey.trans (congrArg Subtype.val (time y))

theorem heightPushforward : Contracts.heightPushforwardType.{u} := by
  rintro n a X _ A B hA ⟨f,⟨hf,hg⟩,F,h0,h1,hF,hFi⟩
  obtain ⟨ρ,hρ,e0,e1⟩ := flatten
  have cont : Continuous (fun y : X × unitInterval => (y.1,ρ y.2)) :=
    continuous_fst.prodMk (hρ.comp continuous_snd)
  let H : (X × unitInterval) ≃ₜ (X × unitInterval) := {
    toFun := fun y => (F (ρ y.2) y.1,y.2)
    invFun := fun y => ((F (ρ y.2)).symm y.1,y.2)
    left_inv := by intro y; simp
    right_inv := by intro y; simp
    continuous_toFun := (hF.comp cont).prodMk continuous_snd
    continuous_invFun := (hFi.comp cont).prodMk continuous_snd }
  obtain ⟨I,hi⟩ := DCoordinates.time.{u,u} |>.1
  obtain ⟨E,ha,hb,C,R,_,hr⟩ := exists_product_leftBoundaryless A I hA.2
  refine ⟨transportManifold R H, ?_, ?_,
    transportedHeight R H (fun _ => rfl) (productHeight E I hi C R hr)⟩
  · refine collar E I hi C R hr H (fun _ => rfl) A (Homeomorph.refl X) hb ha 0 ?_
    filter_upwards [e0] with s es x
    change ((F (ρ s)).symm x,s) = _
    rw [es,h0]
  · refine collar E I hi C R hr H (fun _ => rfl) B f
      (manifoldContDiff_comp _ _ _ _ A.smoothStructure.property.1.1 id f hb hf)
      (manifoldContDiff_comp _ _ _ _ A.smoothStructure.property.1.1 f.symm id hg ha) 1 ?_
    filter_upwards [e1] with s es x
    change ((F (ρ s)).symm x,s) = _
    rw [es,h1]

end
end JointTopology.Marking
