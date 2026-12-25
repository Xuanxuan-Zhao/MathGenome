import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AnalyticInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

namespace JointGeometry

open Set ContinuousLinearMap

/-- An analytic map with invertible derivative has an analytic local inverse
whose domain and range are open. -/
theorem analyticInverse
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : Set X} {f : X → Y} {a : X} {A : X ≃L[ℝ] Y}
    (hU : IsOpen U) (ha : a ∈ U) (hf : AnalyticOnNhd ℝ f U)
    (hA : HasFDerivAt f (A : X →L[ℝ] Y) a) :
    ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = f ∧ a ∈ e.source ∧ f a ∈ e.target ∧ e.source ⊆ U ∧
        AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target := by
  have hstrict : HasStrictFDerivAt f (A : X →L[ℝ] Y) a :=
    hA.fderiv ▸ (hf a ha).hasStrictFDerivAt
  let localEquiv := hstrict.toOpenPartialHomeomorph f
  let invertible := range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y)
  let S := U ∩ fderiv ℝ f ⁻¹' invertible
  have hS : IsOpen S :=
    (hf.fderiv_of_isOpen hU).continuousOn.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  let e := localEquiv.restrOpen S hS
  have he : (e : X → Y) = f := rfl
  have hs : e.source = localEquiv.source ∩ S := rfl
  have hae : a ∈ e.source := by
    rw [hs]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, ha, A, hA.fderiv.symm⟩
  have hsub : e.source ⊆ U := fun x hx => (hs ▸ hx).2.1
  have hfOn : AnalyticOnNhd ℝ e e.source := he ▸ hf.mono hsub
  refine ⟨e, he, hae, he ▸ e.map_source hae, hsub, hfOn, ?_⟩
  intro y hy
  have hx := e.map_target hy
  obtain ⟨D, hD⟩ := (hs ▸ hx).2.2
  exact e.analyticAt_symm hy (hfOn _ hx) (he ▸ hD.symm)

/-- Near a zero with invertible partial derivative in the second variable,
an analytic equation determines a unique analytic branch. -/
theorem analyticImplicit
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {U : Set (X × Y)} {F : X × Y → Z} {a : X} {b : Y} {B : Y ≃L[ℝ] Z}
    (hU : IsOpen U) (hab : (a, b) ∈ U) (hF : AnalyticOnNhd ℝ F U)
    (hzero : F (a, b) = 0)
    (hB : HasFDerivAt (fun y => F (a, y)) (B : Y →L[ℝ] Z) b) :
    ∃ (V : Set X) (W : Set Y) (g : X → Y),
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ b ∈ W ∧ V ×ˢ W ⊆ U ∧
        g a = b ∧ AnalyticOnNhd ℝ g V ∧ MapsTo g V W ∧
        ∀ x ∈ V, ∀ y ∈ W, F (x, y) = 0 ↔ y = g x := by
  let G : X × Y → X × Z := fun p => (p.1, F p)
  let L := fderiv ℝ F (a, b)
  have hL : HasFDerivAt F L (a, b) := (hF _ hab).differentiableAt.hasFDerivAt
  have hLy : L.comp (inr ℝ X Y) = (B : Y →L[ℝ] Z) :=
    (hL.comp b (hasFDerivAt_prodMk_right a b)).unique hB
  let D := (ContinuousLinearEquiv.refl ℝ X).skewProd B (L.comp (inl ℝ X Y))
  have hD : (D : (X × Y) →L[ℝ] (X × Z)) = (fst ℝ X Y).prod L := by
    apply ContinuousLinearMap.ext
    intro p
    have hy : B p.2 = L (0, p.2) :=
      (DFunLike.congr_fun hLy p.2).symm
    change (ContinuousLinearEquiv.refl ℝ X).skewProd B (L.comp (inl ℝ X Y)) p =
      (p.1, L p)
    rw [ContinuousLinearEquiv.skewProd_apply, hy]
    change (p.1, L (0, p.2) + L (p.1, 0)) = (p.1, L p)
    rw [← map_add]
    simp
  have hG : AnalyticOnNhd ℝ G U := fun p hp => analyticAt_fst.prod (hF p hp)
  obtain ⟨e, he, hsource, htarget, hsub, _, hinv⟩ :=
    analyticInverse hU hab hG (hD.symm ▸ ((fst ℝ X Y).hasFDerivAt.prodMk hL))
  obtain ⟨V₀, W, hV₀, hW, ha₀, hb, hrect⟩ :=
    isOpen_prod_iff.mp e.open_source a b hsource
  let slice : X → X × Z := fun x => (x, 0)
  let g : X → Y := fun x => (e.symm (slice x)).2
  have hslice {x : X} : AnalyticAt ℝ slice x := analyticAt_id.prod analyticAt_const
  have heG : ∀ p, e p = G p := congrFun he
  have hbase : e (a, b) = slice a := by
    rw [heG]
    simp [G, slice, hzero]
  have hga : g a = b := by
    change (e.symm (slice a)).2 = b
    rw [← hbase, e.left_inv hsource]
  let V₁ := V₀ ∩ slice ⁻¹' e.target
  have hV₁ : IsOpen V₁ :=
    hV₀.inter (e.open_target.preimage (continuous_id.prodMk continuous_const))
  have ha₁ : a ∈ V₁ := by
    refine ⟨ha₀, ?_⟩
    change slice a ∈ e.target
    rw [← hbase]
    exact e.map_source hsource
  have hg : AnalyticOnNhd ℝ g V₁ :=
    fun x hx => analyticAt_snd.comp ((hinv _ hx.2).comp (hslice (x := x)))
  let V := V₁ ∩ g ⁻¹' W
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage hV₁ hW
  have haV : a ∈ V := by
    refine ⟨ha₁, ?_⟩
    change g a ∈ W
    rwa [hga]
  refine ⟨V, W, g, hV, hW, haV, hb, ?_, hga, hg.mono inter_subset_left,
    fun x hx => hx.2, ?_⟩
  · exact fun p hp => hsub (hrect ⟨hp.1.1.1, hp.2⟩)
  · intro x hx y hy
    have hxy := hrect (show (x, y) ∈ V₀ ×ˢ W from ⟨hx.1.1, hy⟩)
    have hsx : slice x ∈ e.target := hx.1.2
    constructor
    · intro h
      have hm : e (x, y) = slice x := by rw [heG]; simp [G, slice, h]
      have hleft := e.left_inv hxy
      rw [hm] at hleft
      exact (congrArg Prod.snd hleft).symm
    · intro h
      have hright := e.right_inv hsx
      rw [heG] at hright
      have hx' : (e.symm (slice x)).1 = x := congrArg Prod.fst hright
      have hy' : (e.symm (slice x)).2 = y := h.symm
      have hpair : e.symm (slice x) = (x, y) := Prod.ext hx' hy'
      rw [hpair] at hright
      exact congrArg Prod.snd hright

end JointGeometry
