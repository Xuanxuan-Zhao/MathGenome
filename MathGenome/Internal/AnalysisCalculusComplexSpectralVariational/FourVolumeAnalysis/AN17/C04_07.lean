import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeProduct
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_07

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 Set Metric
open scoped Topology
universe u

variable {m n k : ℕ}

private lemma reduce_degree (S : (E m × E n) ≃L[ℝ] E k)
    {U : Set (E m)} {V : Set (E k)} {F : E m → E m} {G : E k → E k}
    (hf : admissible F U 0) (hg : admissible G V 0)
    (hu : ∀ x, x ∈ U ↔ S (x,0) ∈ V)
    (haxis : ∀ x, G (S (x,0)) = S (F x,0))
    (hsnd : ∀ y, (S.symm (G y)).2 = (S.symm y).2) :
    degree F U 0 = degree G V 0 := by
  let K := closure U ∩ F ⁻¹' {0}
  have hk : IsCompact K :=
    hf.2.1.isCompact_closure.of_isClosed_subset
      (hf.2.2.1.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
      inter_subset_left
  have hku : K ⊆ U := by
    intro x hx
    by_contra h
    exact hf.2.2.2 ⟨x, ⟨hx.1, fun hi => h (interior_subset hi)⟩, hx.2⟩
  obtain ⟨A,B,ha,hb,hka,hb0,hab⟩ :=
    generalized_tube_lemma hk (isCompact_singleton (x := (0 : E n)))
      (hg.1.preimage S.continuous) (by
        rintro ⟨x,z⟩ ⟨hx,hz⟩
        change z = 0 at hz
        subst z
        exact (hu x).mp (hku hx))
  have h0 : (0 : E n) ∈ B := hb0 (mem_singleton _)
  have hau : A ⊆ U := fun x hx => (hu x).mpr (hab (show (x,0) ∈ A ×ˢ B from ⟨hx,h0⟩))
  obtain ⟨hfa,ea⟩ := degree_excision hf ha hau (fun _ hx he => hka ⟨hx,he⟩)
  let D := B ∩ Metric.ball (0 : E n) 1
  have hd : IsOpen D := hb.inter isOpen_ball
  have hd0 : (0 : E n) ∈ D := ⟨h0, mem_ball_self one_pos⟩
  have hi : admissible id D 0 := by
    refine ⟨hd, isBounded_ball.subset inter_subset_right, continuousOn_id, ?_⟩
    rintro ⟨x,hx,he⟩
    change x = 0 at he
    subst x
    exact hx.2 (hd.interior_eq.symm ▸ hd0)
  let W := S '' (A ×ˢ D)
  have hw : IsOpen W := S.toHomeomorph.isOpenMap _ (ha.prod hd)
  have hwv : W ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact hab (show p ∈ A ×ˢ B from ⟨hp.1,hp.2.1⟩)
  have zeros : ∀ y ∈ closure V, G y = 0 → y ∈ W := by
    intro y hy he
    have hz : (S.symm y).2 = 0 := by rw [← hsnd, he, map_zero]; rfl
    let x := (S.symm y).1
    have ey : S (x,0) = y := by
      conv_lhs => rw [← hz]
      exact S.apply_symm_apply y
    have hv : y ∈ V := by
      by_contra h
      exact hg.2.2.2 ⟨y,⟨hy,fun hi => h (interior_subset hi)⟩,he⟩
    have hx : x ∈ U := (hu x).mpr (ey.symm ▸ hv)
    have he' : S (F x,0) = S 0 := by rw [← haxis,ey,he,map_zero]
    exact ⟨(x,0),⟨hka ⟨subset_closure hx,congrArg Prod.fst (S.injective he')⟩,hd0⟩,ey⟩
  obtain ⟨hgw,eg⟩ := degree_excision hg hw hwv zeros
  let P := S ∘ Prod.map F (id : E n → E n) ∘ S.symm
  obtain ⟨hp,ep⟩ := degree_product S hfa hi
  have ez : S (0,0) = 0 := map_zero S
  rw [ez, degree_id hd hi.2.1 hd0, mul_one] at ep
  let H : ℝ × E k → E k := fun p => G p.2 + p.1 • (P p.2 - G p.2)
  have hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure W) := by
    have cg := hgw.2.2.1.comp continuous_snd.continuousOn
      (show MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ closure W) (closure W) from fun _ h => h.2)
    have cp := hp.2.2.1.comp continuous_snd.continuousOn
      (show MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ closure W) (closure W) from fun _ h => h.2)
    exact cg.add (continuous_fst.continuousOn.smul (cp.sub cg))
  have hav : ∀ t ∈ Icc (0 : ℝ) 1, (0 : E k) ∉ (fun y => H (t,y)) '' frontier W := by
    rintro t _ ⟨y,hy,he⟩
    change G y + t • (P y - G y) = 0 at he
    have hz := congrArg (fun w => (S.symm w).2) he
    simp [P, hsnd] at hz
    have eq : P y = G y := by
      have ey : S ((S.symm y).1,0) = y := by
        rw [← hz]
        exact S.apply_symm_apply y
      rw [← ey]
      simp [P,haxis]
    rw [eq,sub_self,smul_zero,add_zero] at he
    exact hgw.2.2.2 ⟨y,hy,he⟩
  have e := degree_homotopy H (fun _ => 0) hw hgw.2.1 hc continuousOn_const hav
    1 (by simp) 0 (by simp)
  have e1 : (fun y => H (1,y)) = P := by funext y; simp [H]
  have e0 : (fun y => H (0,y)) = G := by funext y; simp [H]
  rw [e1,e0] at e
  exact ea.trans (ep.symm.trans (e.trans eg.symm))

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}

private lemma slice (V : Submodule ℝ X) [FiniteDimensional ℝ V]
    (C : V ≃L[ℝ] E m) (T : X → V) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : ContinuousOn T (closure U)) (hn : ∀ x ∈ frontier U, x ≠ (T x : X)) :
    let F := fun x : V => x - T x
    let D : Set V := Subtype.val ⁻¹' U
    admissible (C ∘ F ∘ C.symm) (C '' D) 0 ∧
    finiteDegree F D 0 = degree (C ∘ F ∘ C.symm) (C '' D) 0 := by
  intro F D
  have od : IsOpen D := ho.preimage continuous_subtype_val
  have bd : Bornology.IsBounded D := isometry_subtype_coe.antilipschitzWith.isBounded_preimage hb
  have incl : MapsTo (Subtype.val : V → X) D U := fun _ hx => hx
  have cl := incl.closure continuous_subtype_val
  have cf : ContinuousOn F (closure D) :=
    continuousOn_id.sub (hc.comp continuous_subtype_val.continuousOn cl)
  have av : (0 : V) ∉ F '' frontier D := by
    rintro ⟨x,hx,he⟩
    rw [od.frontier_eq] at hx
    have hx' : (x : X) ∈ frontier U := by
      rw [ho.frontier_eq]
      exact ⟨cl hx.1,hx.2⟩
    exact hn x hx' (congrArg Subtype.val (sub_eq_zero.mp he))
  simpa only [map_zero] using And.intro (admissible_coordinates C od bd cf av)
    (finiteDegree_eq C od bd cf av)

private lemma split_coordinates (V G : Submodule ℝ X) [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ G] (h : V ≤ G) (A : V ≃L[ℝ] E m) (B : G ≃L[ℝ] E k) :
    ∃ (d : ℕ) (S : (E m × E d) ≃L[ℝ] E k),
      ∀ x : V, S (A x,0) = B (Submodule.inclusion h x) := by
  let i := Submodule.inclusion h
  let R := LinearMap.range i
  obtain ⟨L,hl⟩ := R.exists_isCompl
  let J : V ≃ₗ[ℝ] R := LinearEquiv.ofInjective i (Submodule.inclusion_injective h)
  let C : E (Module.finrank ℝ L) ≃L[ℝ] L :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let Q := (A.symm.trans J.toContinuousLinearEquiv).prodCongr C
  let W := (R.prodEquivOfIsCompl L hl).toContinuousLinearEquiv
  refine ⟨_, Q.trans (W.trans B), fun x => ?_⟩
  change B ((J (A.symm (A x)) : G) + (C 0 : G)) = _
  rw [A.symm_apply_apply,map_zero,Submodule.coe_zero,add_zero]
  rfl

/-- Stabilization of the finite-dimensional degree, AN17-C04-07. -/
theorem finiteDegree_stabilization {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {D : Set Y} (V G : Submodule ℝ Y)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ G]
    (h : V ≤ G) (T : Y → V) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : ContinuousOn T (closure D)) (hn : ∀ x ∈ frontier D, x ≠ (T x : Y)) :
    finiteDegree (fun x : V => x - T x) (Subtype.val ⁻¹' D) 0 =
    finiteDegree (fun x : G => x - Submodule.inclusion h (T x)) (Subtype.val ⁻¹' D) 0 := by
  let A : V ≃L[ℝ] E (Module.finrank ℝ V) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let B : G ≃L[ℝ] E (Module.finrank ℝ G) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let i := Submodule.inclusion h
  obtain ⟨d,S,hs⟩ := split_coordinates V G h A B
  obtain ⟨hf,ef⟩ := slice V A T ho hb hc hn
  obtain ⟨hg,eg⟩ := slice G B (i ∘ T) ho hb
    (i.continuous_of_finiteDimensional.comp_continuousOn hc) hn
  refine ef.trans ((reduce_degree S hf hg ?_ ?_ ?_).trans eg.symm)
  · intro x
    obtain ⟨v,rfl⟩ := A.surjective x
    rw [hs, A.injective.mem_set_image, B.injective.mem_set_image]
    rfl
  · intro x
    obtain ⟨v,rfl⟩ := A.surjective x
    simp only [hs,Function.comp_apply,B.symm_apply_apply,A.symm_apply_apply]
    rw [← map_sub i]
    rfl
  · intro y
    have hz (v : V) : S.symm (B (i v)) = (A v,0) := by
      rw [← hs, S.symm_apply_apply]
    simp only [Function.comp_apply, map_sub, B.apply_symm_apply, hz, Prod.snd_sub, sub_zero]

end FourVolumeAnalysis.AN17.Brouwer
