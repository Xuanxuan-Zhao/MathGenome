import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRootcover
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClImplicit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology D12Complex
open scoped unitInterval

namespace YeChenII

open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private parameterSphereContinuousAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti

open ClRootcoverSpec
open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn)
open DiskSpec (S)

private abbrev rootChart (c : SphereCoordinate) : OpenPartialHomeomorph S ℂ :=
  homeChart (M := .sphere) c

private theorem rootChart_equiv (c : SphereCoordinate) :
    (rootChart c).toPartialEquiv = sphereCoordinate c :=
  homeChart_equiv (M := .sphere) c

theorem holomorphicLocalRoot : holomorphicLocalRoot_type := by
  intro n U R b₀ z₀ hz hs
  obtain ⟨c, V, W, P, hV, hW, hb, hVU, hzc, hw, hWt, hP, hd, heq⟩ := hs
  have hzero : P (b₀.val, sphereCoordinate c z₀) = 0 :=
    (heq _ hb _ hw).mp (by rwa [(sphereCoordinate c).left_inv hzc])
  obtain ⟨V', W', g, hV', hW', hb', hw', hsub, hg₀, hg, hgW, hroot⟩ :=
    holomorphicSimpleZero (hV.prod hW) ⟨hb, hw⟩ hP hzero hd
  have hV'V : V' ⊆ V := fun b hbV => (hsub (show (b, sphereCoordinate c z₀) ∈ V' ×ˢ W' from ⟨hbV, hw'⟩)).1
  have hW'W : W' ⊆ W := fun w hwW => (hsub (show (b₀.val, w) ∈ V' ×ˢ W' from ⟨hb', hwW⟩)).2
  exact ⟨c, V', W', g, hV', hW', hb', hV'V.trans hVU, hzc, hw', hW'W.trans hWt,
    hg₀, hg, hgW, fun b hbV w hwW =>
      (heq b (hV'V hbV) w (hW'W hwW)).trans (hroot b hbV w hwW)⟩

private theorem locallyHomeomorphicProjection {n : ℕ} {U : Set (ParameterSpace n)}
    {R : RootRelation n} (hs : ∀ b : U, ∀ z, R b.val z → SimpleAt R b z) :
    IsLocalHomeomorph (projection (U := U) R) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro p
  obtain ⟨c, V, W, g, hV, hW, hb, _, hzc, hw, hWt, _, hg, hgW, hroot⟩ :=
    holomorphicLocalRoot p.property (hs p.val.1 p.val.2 p.property)
  let e := rootChart c
  have he : e.toPartialEquiv = sphereCoordinate c := rootChart_equiv c
  change p.val.2 ∈ (sphereCoordinate c).source at hzc
  rw [← he] at hzc hw hWt hroot
  let A : Set U := Subtype.val ⁻¹' V
  let B : Set S := e.source ∩ e ⁻¹' W
  let T : Set (incidence U R) := Subtype.val ⁻¹' (A ×ˢ B)
  have hA : IsOpen A := continuous_subtype_val.isOpen_preimage _ hV
  have hB : IsOpen B := e.continuousOn_toFun.isOpen_inter_preimage e.open_source hW
  have hT : IsOpen T := continuous_subtype_val.isOpen_preimage _ (hA.prod hB)
  have hpT : p ∈ T := ⟨hb, hzc, hw⟩
  let k (b : A) : S := e.symm (g b.val.val)
  have hk : Continuous k := by
    apply e.continuousOn_invFun.comp_continuous
    · exact hg.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun b => b.property)
    · exact fun b => hWt (hgW b.property)
  have hkB (b : A) : k b ∈ B :=
    ⟨e.map_target (hWt (hgW b.property)),
      by
        change e (e.symm (g b.val.val)) ∈ W
        rw [e.right_inv (hWt (hgW b.property))]
        exact hgW b.property⟩
  have hkR (b : A) : R b.val.val (k b) := (hroot _ b.property _ (hgW b.property)).mpr rfl
  let φ : T ≃ₜ A :=
    { toFun := fun x => ⟨x.val.val.1, x.property.1⟩
      invFun := fun b => ⟨⟨(b.val, k b), hkR b⟩, b.property, hkB b⟩
      left_inv := by
        intro x
        have hx := x.property.2
        have hz := e.left_inv hx.1
        have hr : R x.val.val.1.val (e.symm (e x.val.val.2)) := by
          rw [hz]
          exact x.val.property
        have h := (hroot _ x.property.1 _ hx.2).mp hr
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl ((congrArg e.symm h).symm.trans hz)
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨T, hT.mem_nhds hpT, ?_⟩
  exact hA.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding

theorem finiteRootCovering : finiteRootCovering_type := by
  intro n U R hclosed hfin hsimple
  have hproj : IsClosedMap (projection (U := U) R) :=
    isClosedMap_fst_of_compactSpace.comp hclosed.isClosedEmbedding_subtypeVal.isClosedMap
  have hfiber (b : U) : ((projection R) ⁻¹' {b}).Finite := by
    refine Finite.of_injOn (f := fun p : incidence U R => p.val.2) ?_ ?_ (hfin b)
    · intro p hp
      change p.val.1 = b at hp
      exact hp ▸ p.property
    · intro p hp q hq heq
      apply Subtype.ext
      exact Prod.ext (hp.trans hq.symm) heq
  have hlocal := locallyHomeomorphicProjection hsimple
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hlocal.continuous, hproj, fun b => (hfiber b).isCompact⟩,
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (hproj.isCoveringMapOn_of_isLocalHomeomorphOn (fun b _ => hfiber b)
        hlocal.isLocalHomeomorphOn), hfiber, ?_⟩
  intro h b
  obtain ⟨z, hz⟩ := h b
  exact ⟨⟨(b, z), hz⟩, rfl⟩

theorem rootPathContinuation : rootPathContinuation_type := by
  intro n U R hclosed hfin hs γ z₀ hz₀
  have cov := (finiteRootCovering hclosed hfin hs).2.1
  let p₀ : incidence U R := ⟨(γ 0, z₀), hz₀⟩
  let L := cov.liftPath γ p₀ (show projection R p₀ = γ 0 from rfl)
  have hL (t) : (L t).val.1 = γ t :=
    congrFun (cov.liftPath_lifts γ p₀ rfl) t
  have hL₀ : L 0 = p₀ := cov.liftPath_zero γ p₀ rfl
  let g : C(I, S) := ⟨fun t => (L t).val.2, by fun_prop⟩
  refine ⟨g, ⟨congrArg (fun p : incidence U R => p.val.2) hL₀, fun t => hL t ▸ (L t).property⟩, ?_⟩
  intro g' hg'
  let L' : C(I, incidence U R) := ⟨fun t => ⟨(γ t, g' t), hg'.2 t⟩, by fun_prop⟩
  have heq : L' = L := (cov.eq_liftPath_iff' (γ := γ) (e := p₀) rfl).mpr
    ⟨rfl, Subtype.ext (Prod.ext rfl hg'.1)⟩
  ext t
  exact congrArg (fun F : C(I, incidence U R) => (F t).val.2) heq

private theorem continuous_isRootLabel {n : ℕ} {U : Set (ParameterSpace n)}
    {R : RootRelation n} {g : U → S} (hg : IsRootLabel R g) : Continuous g := by
  classical
  let f (b : ParameterSpace n) : S := if h : b ∈ U then g ⟨b, h⟩ else D12Complex.sphereInfty
  have hc : ContinuousOn f U :=
    fun _ hb => (parameterSphereContinuousAt hg.2 hb).continuousWithinAt
  convert continuousOn_iff_continuous_domRestrict.mp hc using 1
  ext b
  simp [f, b.property]

private theorem isRootLabel_of_continuous {n : ℕ} {U : Set (ParameterSpace n)}
    {R : RootRelation n} (hU : IsOpen U)
    (hs : ∀ b : U, ∀ z, R b.val z → SimpleAt R b z)
    (g : C(U, S)) (hg : ∀ b : U, R b.val (g b)) : IsRootLabel R g := by
  classical
  let f (b : ParameterSpace n) : S := if h : b ∈ U then g ⟨b, h⟩ else D12Complex.sphereInfty
  have hf (b : U) : f b.val = g b := dite_eq_left b.property
  have hc : ContinuousOn f U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : U.domRestrict f = g := funext hf
    rw [h]
    exact g.continuous
  refine ⟨hg, hU, ?_⟩
  intro b hb
  let b₀ : U := ⟨b, hb⟩
  obtain ⟨c, V, W, k, hV, hW, hbV, hVU, hzc, hzw, _, _, hk, _, hroot⟩ :=
    holomorphicLocalRoot (hg b₀) (hs b₀ (g b₀) (hg b₀))
  let e := rootChart c
  have he : e.toPartialEquiv = sphereCoordinate c := rootChart_equiv c
  rw [← he] at hzc hzw hroot
  let B : Set S := e.source ∩ e ⁻¹' W
  have hB : IsOpen B := e.continuousOn_toFun.isOpen_inter_preimage e.open_source hW
  let V' := V ∩ f ⁻¹' B
  have hV' : IsOpen V' := (hc.mono hVU).isOpen_inter_preimage hV hB
  have hbV' : b ∈ V' := ⟨hbV, by rw [mem_preimage, hf b₀]; exact ⟨hzc, hzw⟩⟩
  refine ⟨c, V', hV', hbV', fun _ ht => hVU ht.1, ?_, ?_⟩
  · rw [← he]
    exact fun _ ht => ht.2.1
  · rw [← he]
    refine (hk.mono inter_subset_left).congr fun t ht => ?_
    have hr : R t (e.symm (e (f t))) := by
      rw [e.left_inv ht.2.1, hf ⟨t, hVU ht.1⟩]
      exact hg ⟨t, hVU ht.1⟩
    exact (hroot t ht.1 _ ht.2.2).mp hr

theorem holomorphicRootLabelsOnBall : holomorphicRootLabelsOnBall_type := by
  classical
  intro n a r R U hclosed hfin hs b₀
  have hU : IsOpen U := Metric.isOpen_ball
  let : ContractibleSpace U :=
    (convex_ball a r).contractibleSpace ⟨b₀.val, b₀.property⟩
  let : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have cov := (finiteRootCovering hclosed hfin hs).2.1
  have lift (b : U) (z : S) (hz : R b.val z) :
      ∃! g : C(U, S), g b = z ∧ ∀ t : U, R t.val (g t) := by
    let p : incidence U R := ⟨(b, z), hz⟩
    obtain ⟨F, ⟨hF₀, hF⟩, huniq⟩ :=
      cov.existsUnique_continuousMap_lifts (ContinuousMap.id U) b p rfl
    have hF₁ (t : U) : (F t).val.1 = t := congrFun hF t
    let g : C(U, S) := ⟨fun t => (F t).val.2, by fun_prop⟩
    refine ⟨g, ⟨congrArg (fun x : incidence U R => x.val.2) hF₀,
      fun t => (congrArg (fun b : U => R b.val (F t).val.2) (hF₁ t)).mp (F t).property⟩, ?_⟩
    intro g' hg'
    let F' : C(U, incidence U R) := ⟨fun t => ⟨(t, g' t), hg'.2 t⟩, by fun_prop⟩
    have heq : F' = F := huniq F' ⟨Subtype.ext (Prod.ext rfl hg'.1), rfl⟩
    ext t
    exact congrArg (fun L : C(U, incidence U R) => (L t).val.2) heq
  choose g hg huniq using lift
  have same (b : U) (g₁ g₂ : C(U, S)) (h₁ : ∀ t : U, R t.val (g₁ t))
      (h₂ : ∀ t : U, R t.val (g₂ t)) (heq : g₁ b = g₂ b) : g₁ = g₂ :=
    (huniq b (g₁ b) (h₁ b) g₁ ⟨rfl, h₁⟩).trans
      (huniq b (g₁ b) (h₁ b) g₂ ⟨heq.symm, h₂⟩).symm
  let G (z : {z : S // R b₀.val z}) := g b₀ z.val z.property
  refine ⟨fun z => G z, ⟨fun z => ⟨isRootLabel_of_continuous hU hs (G z)
      (hg b₀ z.val z.property).2, (hg b₀ z.val z.property).1⟩, ?_⟩, ?_⟩
  · intro b
    constructor
    · intro x y heq
      apply Subtype.ext
      have h := same b (G x) (G y) (hg b₀ x.val x.property).2
        (hg b₀ y.val y.property).2 heq
      exact (hg b₀ x.val x.property).1.symm.trans
        ((congrArg (fun k : C(U, S) => k b₀) h).trans (hg b₀ y.val y.property).1)
    · intro w hw
      let k := g b w hw
      let z : {z : S // R b₀.val z} := ⟨k b₀, (hg b w hw).2 b₀⟩
      have h := same b₀ (G z) k (hg b₀ z.val z.property).2
        (hg b w hw).2 (hg b₀ z.val z.property).1
      exact ⟨z, (congrArg (fun s : C(U, S) => s b) h).trans (hg b w hw).1⟩
  · intro G' hG'
    funext z
    let k : C(U, S) := ⟨G' z, continuous_isRootLabel (hG'.1 z).1⟩
    have h := huniq b₀ z.val z.property k ⟨(hG'.1 z).2, (hG'.1 z).1.1⟩
    exact congrArg (fun s : C(U, S) => (s : U → S)) h

end YeChenII
