import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DJetAtlas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace JointTopology.RankJets
noncomputable section
open SmoothManifolds JetAtlas DJetAtlas Filter Topology Module
set_option backward.isDefEq.respectTransparency false
universe u v
variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

theorem part_eq {c : Chart S} {d : Chart T} {z : Jet S T 1} {p}
    (hp : HasJetCoordinates c.val d.val z p) (hS : IsBoundaryless S)
    (f : GermRep S T z.1) (hf : Quotient.mk (jetSetoid S T 1 z.1) f = z.2)
    {G} (hG : ChartExtension c.val d.val f.val z.1 G) :
    linearPart p = fderiv ℝ G (c.val z.1).val := by
  ext1 x
  unfold linearPart
  rw [continuousMultilinearCurryFin1_apply, hp.2.2.2.2.2.2 f hf 0,
      deriv_eq hS c hp.2.2.1 hG]
  change iteratedFDeriv ℝ 1 G _ _ = _
  rw [iteratedFDeriv_one_apply]
  simp

private theorem comp_bound (J : Euclidean n →L[ℝ] Euclidean n)
    (G : Euclidean m →L[ℝ] Euclidean n) (H : Euclidean m →L[ℝ] Euclidean m) :
    finrank ℝ (LinearMap.range (J.comp (G.comp H)).toLinearMap) ≤
    finrank ℝ (LinearMap.range G.toLinearMap) := by
  change finrank ℝ (LinearMap.range (J.toLinearMap.comp (G.toLinearMap.comp H.toLinearMap))) ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

theorem rank_le (hS : IsBoundaryless S) {c e : Chart S} {d j : Chart T}
    {z : Jet S T 1} {p q} (hp : HasJetCoordinates c.val d.val z p)
    (hq : HasJetCoordinates e.val j.val z q) : rank q ≤ rank p := by
  obtain ⟨x,z⟩ := z
  induction z using Quotient.inductionOn with
  | _ f =>
    obtain ⟨H,hH⟩ := transition e c hq.2.2.1 hp.2.2.1
    obtain ⟨G,hG⟩ := extension f c d hp.2.2.1 hp.2.2.2.1
    obtain ⟨J,hJ⟩ := transition d j (x := f.val x) hp.2.2.2.1 hq.2.2.2.1
    have h₁ : H (e.val x).val = (c.val x).val := (unpack hH).2.eq_of_nhds
    have h₂ : G (c.val x).val = (d.val (f.val x)).val := (unpack hG).2.eq_of_nhds
    have h₃ : Local G (H (e.val x).val) := h₁.symm ▸ (unpack hG).1
    have h₄ : Local J ((G ∘ H) (e.val x).val) := by
      rw [Function.comp_apply,h₁,h₂]; exact (unpack hJ).1
    have hc := chain continuousAt_id hH hG
    have ht := chain (f.property.1.comp continuousAt_id) hc hJ
    unfold rank
    rw [part_eq hp hS f rfl hG, part_eq hq hS f rfl ht]
    change finrank ℝ (LinearMap.range (fderiv ℝ (J ∘ G ∘ H) (e.val x).val).toLinearMap) ≤
      finrank ℝ (LinearMap.range (fderiv ℝ G (c.val x).val).toLinearMap)
    rw [fderiv_comp _ (h₄.atPoint.differentiableAt (by simp))
      ((unpack hc).1.atPoint.differentiableAt (by simp)),
      fderiv_comp _ (h₃.atPoint.differentiableAt (by simp))
      ((unpack hH).1.atPoint.differentiableAt (by simp)),h₁]
    exact comp_bound _ _ _

theorem locus_iff (hS : IsBoundaryless S) (k : ℕ) (c : Chart S) (d : Chart T)
    (z : Jet S T 1) p (hp : HasJetCoordinates c.val d.val z p) :
    z ∈ locus S T k ↔ rank p = k := by
  refine ⟨?_,fun h => ⟨c,d,p,hp,h⟩⟩
  rintro ⟨e,j,q,hq,h⟩
  exact (le_antisymm (rank_le hS hq hp) (rank_le hS hp hq)).trans h

section
variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem smoothLinear (G : E →L[ℝ] F) (p : E) : SmoothNear G p :=
  ⟨Set.univ,isOpen_univ,Set.mem_univ _,G.contDiff.contDiffOn⟩

theorem ontoQuotient (G : E →L[ℝ] F) (p : E) (W : Submodule ℝ F)
    (h : Function.Surjective G) :
    Function.Surjective (W.mkQ.comp (fderiv ℝ G p).toLinearMap) := by
  rw [G.fderiv]
  intro z
  obtain ⟨y,rfl⟩ := W.mkQ_surjective z
  obtain ⟨x,rfl⟩ := h y
  exact ⟨x,rfl⟩

theorem pullback {G : E → F} {g : F → V} {x : E} {s : Set F}
    (hG : SmoothNear G x) (hg : RegularAt s (G x) g)
    (ht : Function.Surjective ((LinearMap.ker (fderiv ℝ g (G x)).toLinearMap).mkQ.comp
      (fderiv ℝ G x).toLinearMap)) : RegularAt (G ⁻¹' s) x (g ∘ G) := by
  have h₁ := Local.atPoint hG
  have h₂ := Local.atPoint hg.1
  refine ⟨Local.compose hg.1 hG, ?_, h₁.continuousAt.eventually hg.2.2⟩
  rw [fderiv_comp _ (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))]
  intro v
  obtain ⟨y,rfl⟩ := hg.2.1 v
  obtain ⟨z,hz⟩ := ht (Submodule.Quotient.mk y)
  have he : fderiv ℝ g (G x) (fderiv ℝ G x z - y) = 0 :=
    (Submodule.Quotient.eq (LinearMap.ker (fderiv ℝ g (G x)).toLinearMap)).mp hz
  rw [map_sub,sub_eq_zero] at he
  exact ⟨z,he⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem norm_rank (A L : E →L[ℝ] F) (P : F →L[ℝ] V)
    (h : ∀ x, P (L x) = P (A x)) (hi : ∀ x, P (A x) = 0 → A x = 0) :
    finrank ℝ (LinearMap.range L.toLinearMap) = finrank ℝ (LinearMap.range A.toLinearMap) ↔
    ∀ x, A x = 0 → L x = 0 := by
  have le : LinearMap.ker L.toLinearMap ≤ LinearMap.ker A.toLinearMap := by
    intro x hx
    apply hi
    rw [← h, show L x = 0 from hx,map_zero]
  have a := A.toLinearMap.finrank_range_add_finrank_ker
  have l := L.toLinearMap.finrank_range_add_finrank_ker
  constructor
  · intro e
    have he := Submodule.eq_of_le_of_finrank_eq le (by omega)
    exact fun _ hx => (le_of_eq he.symm) hx
  · intro he
    have heq := le_antisymm le (show LinearMap.ker A.toLinearMap ≤ LinearMap.ker L.toLinearMap
      from fun x hx => he x hx)
    rw [heq] at l
    omega

private theorem ret (K : Submodule ℝ E) (x : K) : retract K x = x :=
  LinearMap.leftInverse_apply_of_inj K.ker_subtype x

private theorem smooth_inv (B : V → E →L[ℝ] E) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (x : V) (hx : B x = 1) : SmoothNear (fun y => Ring.inverse (B y)) x ∧
    ∀ᶠ y in 𝓝 x, IsUnit (B y) := by
  let := FiniteDimensional.complete ℝ E
  have ho := Units.isOpen.preimage hB.continuous
  have hu : x ∈ B ⁻¹' {z | IsUnit z} := by simp [hx]
  exact ⟨⟨_,ho,hu,((analyticOnNhd_inverse (𝕜 := ℝ)).contDiffOn Units.isOpen.uniqueDiffOn).comp
    hB.contDiffOn (Set.mapsTo_preimage _ _)⟩, ho.mem_nhds hu⟩

omit [FiniteDimensional ℝ E] in
private theorem section_surj {g : E → V} {r : V → E} {x : E}
    (h : SmoothNear g x) (hr : DifferentiableAt ℝ r 0)
    (hx : r 0 = x) (he : g ∘ r = id) : Function.Surjective (fderiv ℝ g x) := by
  subst x
  have eq := fderiv_comp (𝕜 := ℝ) 0 ((Local.atPoint h).differentiableAt (by simp)) hr
  rw [he,fderiv_id] at eq
  exact fun v => ⟨fderiv ℝ r 0 v, DFunLike.congr_fun eq.symm v⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem normalize (A L : E →L[ℝ] F) (P : F →L[ℝ] V) (s : V →L[ℝ] E)
    (hs : ∀ v, P (A (s v)) = v)
    (B : E →L[ℝ] E) (hb : B = 1 + s.comp (P.comp (L-A))) (hu : IsUnit B) :
    let D := L.comp (Ring.inverse B)
    LinearMap.range D.toLinearMap = LinearMap.range L.toLinearMap ∧
    ∀ x, P (D x) = P (A x) := by
  have hl (x : E) : Ring.inverse B (B x) = x := by
    rw [← mul_apply_eq_comp,Ring.inverse_mul_cancel _ hu]; rfl
  have hr (x : E) : B (Ring.inverse B x) = x := by
    rw [← mul_apply_eq_comp,Ring.mul_inverse_cancel _ hu]; rfl
  constructor
  · exact LinearMap.range_comp_of_range_eq_top L.toLinearMap
      (LinearMap.range_eq_top.mpr (show Function.Surjective (Ring.inverse B).toLinearMap
        from fun x => ⟨B x,hl x⟩))
  · have e (y : E) : P (A (B y)) = P (L y) := by
      rw [hb]
      simp only [add_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, map_add, hs, sub_apply, map_sub]
      abel
    intro x
    exact (e (Ring.inverse B x)).symm.trans (by rw [hr])

set_option maxHeartbeats 800000 in
theorem matrix_codim (A : E →L[ℝ] F) :
    let k := finrank ℝ (LinearMap.range A.toLinearMap)
    CodimAt {L : E →L[ℝ] F | finrank ℝ (LinearMap.range L.toLinearMap) = k} A
      ((finrank ℝ E - k)*(finrank ℝ F - k)) := by
  let R := LinearMap.range A.toLinearMap
  let K := LinearMap.ker A.toLinearMap
  let P := retract R
  let W := LinearMap.ker P.toLinearMap
  let Q := retract W
  let I := K.subtypeL
  obtain ⟨s₀,hs₀⟩ := LinearMap.exists_rightInverse_of_surjective A.toLinearMap.rangeRestrict
    A.toLinearMap.range_rangeRestrict
  let s := s₀.toContinuousLinearMap
  have pa (x : E) : P (A x) = A.toLinearMap.rangeRestrict x :=
    ret R (A.toLinearMap.rangeRestrict x)
  have hi (x : E) (hx : P (A x) = 0) : A x = 0 :=
    congrArg Subtype.val ((pa x).symm.trans hx)
  have hs (v : R) : P (A (s v)) = v := (pa _).trans (DFunLike.congr_fun hs₀ v)
  have hP : LinearMap.range P.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (fun v => ⟨v.val,ret R v⟩)
  have hd : finrank ℝ (K →L[ℝ] W) =
      (finrank ℝ E - finrank ℝ R)*(finrank ℝ F - finrank ℝ R) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := K) (F' := W)).finrank_eq,
      finrank_linearMap]
    have a : finrank ℝ R + finrank ℝ K = finrank ℝ E :=
      A.toLinearMap.finrank_range_add_finrank_ker
    have b := P.toLinearMap.finrank_range_add_finrank_ker
    rw [hP,finrank_top] at b
    change finrank ℝ R + finrank ℝ W = finrank ℝ F at b
    congr 1 <;> omega
  -- B changes the source coordinates so that P ∘ L ∘ B⁻¹ = P ∘ A.
  -- The remaining block on K with values in W is the Schur complement.
  let B := fun L : E →L[ℝ] F => 1 + s.comp (P.comp (L-A))
  let g := fun L : E →L[ℝ] F => Q.comp ((L.comp (Ring.inverse (B L))).comp I)
  have hB : ContDiff ℝ (⊤ : ℕ∞) B :=
    contDiff_const.add (contDiff_const.clm_comp (contDiff_const.clm_comp
      (contDiff_id.sub contDiff_const)))
  obtain ⟨⟨U,ho,ha,hu⟩,hev⟩ := smooth_inv B hB A (by simp [B])
  have hg : SmoothNear g A := ⟨U,ho,ha,contDiffOn_const.clm_comp
    ((contDiffOn_id.clm_comp hu).clm_comp contDiffOn_const)⟩
  refine ⟨K →L[ℝ] W, inferInstance, inferInstance, inferInstance,hd,g,hg,?_,?_⟩
  -- Varying only the K → W block keeps B equal to the identity.
  · let r := fun v : K →L[ℝ] W => A + W.subtypeL.comp (v.comp (retract K))
    have hr : ContDiff ℝ (⊤ : ℕ∞) r :=
      contDiff_const.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))
    apply section_surj hg (hr.differentiable (by simp) 0) (by simp [r])
    funext v
    have hb : B (r v) = 1 := by
      ext1 x
      have hw : P (v (retract K x)) = 0 := (v (retract K x)).property
      simp [B,r]
      change s (P (v (retract K x))) = 0
      rw [hw,map_zero]
    ext1 x
    have hx : A (I x) = 0 := x.property
    simp only [Function.comp_apply,g,hb,Ring.inverse_one,ContinuousLinearMap.comp_apply,
      one_apply_eq_self,r,add_apply,hx,zero_add]
    change Q (v (retract K x)) = v x
    rw [ret,ret K x]
  · filter_upwards [hev] with L hL
    let D := L.comp (Ring.inverse (B L))
    obtain ⟨er,ep⟩ := normalize A L P s hs (B L) rfl hL
    change finrank ℝ (LinearMap.range L.toLinearMap) = _ ↔ _
    rw [← er,norm_rank A D P ep hi]
    constructor
    · intro h
      ext1 x
      change Q (D (I x)) = 0
      rw [h (I x) x.property,map_zero]
    · intro h x hx
      have hw : D x ∈ W := show P (D x) = 0 by rw [ep,hx,map_zero]
      have eq : Q (D x) = 0 := DFunLike.congr_fun h (⟨x,hx⟩ : K)
      exact congrArg Subtype.val ((ret W ⟨D x,hw⟩).symm.trans eq)
end

def partMap (m n : ℕ) : JetCoordinates m n 1 →L[ℝ] ModelData.Euclidean m →L[ℝ] ModelData.Euclidean n := by
  let a : JetCoordinates m n 1 →L[ℝ] Arrays m n 1 :=
    (ContinuousLinearMap.snd ℝ (ModelData.Euclidean n) (Arrays m n 1)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let b : Arrays m n 1 →L[ℝ] ↥(symmetricTerm m n 1) := ContinuousLinearMap.proj (0 : Fin 1)
  let e := continuousMultilinearCurryFin1 ℝ (ModelData.Euclidean m) (ModelData.Euclidean n)
  exact e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((symmetricTerm m n 1).subtypeL.comp (b.comp a))

theorem part_onto : Function.Surjective (partMap m n) := by
  intro L
  let e := continuousMultilinearCurryFin1 ℝ (Euclidean m) (Euclidean n)
  have hs : e.symm L ∈ symmetricTerm m n 1 := by
    intro σ w
    exact congrArg (e.symm L) (funext fun i => congrArg w (Subsingleton.elim (σ i) i))
  let t : ↥(symmetricTerm m n 1) := ⟨e.symm L,hs⟩
  let arr : Arrays m n 1 := fun i => Fin.cases t (fun j => Fin.elim0 j) i
  exact ⟨(0,0,arr),e.apply_symm_apply L⟩

theorem codim_pre {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E →L[ℝ] F) (p : E)
    (h : Function.Surjective G) {s : Set F} {k : ℕ} (hd : CodimAt s (G p) k) :
    CodimAt (G ⁻¹' s) p k := by
  obtain ⟨V,i,j,l,hv,g,hg⟩ := hd
  exact ⟨V,i,j,l,hv,g ∘ G,pullback (smoothLinear G p) hg (ontoQuotient G p _ h)⟩

theorem part_apply (p : JetCoordinates m n 1) : partMap m n p = linearPart p := rfl

theorem coordinate_codim (p : JetCoordinates m n 1) :
    CodimAt {q : JetCoordinates m n 1 | rank q = rank p} p ((m-rank p)*(n-rank p)) := by
  have hd := matrix_codim (partMap m n p)
  have hm : finrank ℝ (ModelData.Euclidean m) = m := by simp [ModelData.Euclidean]
  have hn : finrank ℝ (ModelData.Euclidean n) = n := by simp [ModelData.Euclidean]
  dsimp only at hd
  rw [hm,hn] at hd
  have h := codim_pre (E := JetCoordinates m n 1)
    (F := ModelData.Euclidean m →L[ℝ] ModelData.Euclidean n) (partMap m n) p part_onto hd
  simp only [Set.preimage_ofPred_eq,part_apply] at h
  exact h

theorem ranks : ranksType.{u,v} := by
  intro m n a b M N _ _ S T hS _ k _
  refine ⟨locus_iff hS k,?_,?_⟩
  · intro p hp
    subst k
    exact coordinate_codim p
  intro f ht x hx
  obtain ⟨c,d,G,hG,he,hs⟩ := ht x hx
  have hc : x ∈ c.val.source := he.self_of_nhds.2.2.1
  have hr := (locus_iff hS k c d _ _ he.self_of_nhds).mp hx
  have hd := coordinate_codim (G (c.val x).val)
  rw [hr] at hd
  obtain ⟨V,i,j,l,hv,g,hg⟩ := hd
  have hp := pullback hG hg (hs V i j l g hg)
  refine ⟨c,hc,V,i,j,l,hv,g ∘ G,hp.1,hp.2.1,?_⟩
  have hv' := hp.2.2
  rw [← coord_nhds hS c hc] at hv' ⊢
  rw [Filter.eventually_map] at hv' ⊢
  filter_upwards [he,hv',c.val.open_source.mem_nhds hc] with y hy ey cy
  rw [← ey, Set.mem_preimage, Set.mem_ofPred_eq,← locus_iff hS k c d _ _ hy] -- membership in the coordinate preimage
  constructor
  · rintro ⟨z,⟨cz,hz⟩,ez⟩
    exact chart_inj (c := c) cz cy ez ▸ hz
  · exact fun h => ⟨y,⟨cy,h⟩,rfl⟩

end
end JointTopology.RankJets
