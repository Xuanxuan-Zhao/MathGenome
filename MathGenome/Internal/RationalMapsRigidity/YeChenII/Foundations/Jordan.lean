import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Jordan
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RegularJordan
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set unitInterval Topology Filter
open P202Specs.PlanarRegionTopology
open D12Complex.Mobius
open YeChenII.RegularJordanSpec (JordanSides)
open YeChenII.DiskSpec (S sphereFinite sphereInfty)

namespace YeChenII

abbrev jordanLoopPath : JordanSpec.jordanLoopPath_type := JordanSpec.jordanLoopPath
abbrev jordanContractsIn : JordanSpec.jordanContractsIn_type := JordanSpec.jordanContractsIn

local instance : LocallyPathConnectedSpace S where
  path_connected_basis x := by
    rw [Filter.hasBasis_self]
    intro W hW
    obtain ⟨p, hpx⟩ := exists_ne x
    obtain ⟨e, _, _, _, he⟩ := jordanProjectionChart p
    have hx : e.symm x ≠ sphereInfty := by
      intro h
      have heq := congrArg e h
      rw [e.apply_symm_apply, he] at heq
      exact hpx heq.symm
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hx
    let f : ℂ → S := e ∘ sphereFinite
    have hf : IsOpenEmbedding f := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
    have hfx : f z = x := by
      change e (sphereFinite z) = x
      rw [show sphereFinite z = e.symm x from hz, e.apply_symm_apply]
    have hpre : f ⁻¹' W ∈ 𝓝 z := hf.continuous.continuousAt (hfx.symm ▸ hW)
    obtain ⟨N, ⟨hN, hcN⟩, hsub⟩ := (path_connected_basis z).mem_iff.mp hpre
    exact ⟨f '' N, hfx ▸ hf.image_mem_nhds.mpr hN, hcN.image hf.continuous,
      image_subset_iff.mpr hsub⟩

-- Join finitely many relatively compact connected neighborhoods to a common point.
private theorem compact_connected_enclosure {F B : Set S}
    (hF : IsCompact F) (hB : IsOpen B) (hcB : IsConnected B) (hFB : F ⊆ B) :
    ∃ C : Set S, IsClosed C ∧ IsConnected C ∧ F ⊆ C ∧ C ⊆ B := by
  classical
  obtain ⟨b, hb⟩ := hcB.nonempty
  have localEnclosure (x : F) :
      ∃ N C : Set S, IsOpen N ∧ x.val ∈ N ∧ N ⊆ C ∧
        IsClosed C ∧ IsPreconnected C ∧ b ∈ C ∧ C ⊆ B := by
    have hx := hFB x.property
    obtain ⟨V, hV, hxV, hVB⟩ :=
      normal_exists_closure_subset (isClosed_singleton (x := x.val)) hB
        (singleton_subset_iff.mpr hx)
    let N := connectedComponentIn V x.val
    have hxN : x.val ∈ N := mem_connectedComponentIn (hxV (mem_singleton _))
    have hcl : closure N ⊆ B :=
      (closure_mono (connectedComponentIn_subset V x.val)).trans hVB
    obtain ⟨p, hp⟩ := (hB.isConnected_iff_isPathConnected.mp hcB).joinedIn _ hb _ hx
    let C := closure N ∪ range p
    have hxp : x.val ∈ range p := ⟨1, p.target⟩
    refine ⟨N, C, hV.connectedComponentIn, hxN, ?_,
      isClosed_closure.union (isCompact_range p.continuous).isClosed,
      (isPreconnected_connectedComponentIn.closure).union x.val (subset_closure hxN) hxp
        (isPreconnected_range p.continuous), Or.inr ⟨0, p.source⟩, ?_⟩
    · exact subset_closure.trans subset_union_left
    · exact union_subset hcl (by rintro _ ⟨t, rfl⟩; exact hp t)
  choose N C hNo hxN hNC hCc hCp hbC hCB using localEnclosure
  obtain ⟨s, hs⟩ := hF.elim_finite_subcover N hNo
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩)
  let D : Option s → Set S := fun i => i.elim {b} (fun x => C x.val)
  have hbD : ∀ i, b ∈ D i := by
    intro i
    cases i with
    | none => exact mem_singleton _
    | some x => exact hbC x.val
  refine ⟨⋃ i, D i, ?_, ⟨⟨b, mem_iUnion.mpr ⟨none, hbD none⟩⟩,
    isPreconnected_iUnion ⟨b, mem_iInter.mpr hbD⟩ ?_⟩, ?_, ?_⟩
  · apply isClosed_iUnion_of_finite
    intro i
    cases i with
    | none => exact isClosed_singleton
    | some x => exact hCc x.val
  · intro i
    cases i with
    | none => exact isPreconnected_singleton
    | some x => exact hCp x.val
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨some ⟨i, hi⟩, hNC i hxi⟩
  · rw [iUnion_subset_iff]
    intro i
    cases i with
    | none => exact singleton_subset_iff.mpr hb
    | some x => exact hCB x.val

-- Every other component has closure meeting C, and its closure misses the chosen component.
private theorem complement_component_connected {C : Set S} (hC : IsClosed C)
    (hcC : IsConnected C) (a : S) :
    IsConnected (connectedComponentIn Cᶜ a)ᶜ := by
  let V := connectedComponentIn Cᶜ a
  let D (x : ↥(Vᶜ)) := C ∪ closure (connectedComponentIn Cᶜ x.val)
  have hCV : C ⊆ Vᶜ := fun x hx h => connectedComponentIn_subset Cᶜ a h hx
  have componentClosure (x : ↥(Vᶜ)) : closure (connectedComponentIn Cᶜ x.val) ⊆ Vᶜ := by
    by_cases hx : x.val ∈ Cᶜ
    · intro y hy hyV
      have hyC := connectedComponentIn_subset Cᶜ a hyV
      have hyX := P202.JordanBrouwer.closure_component_inter_subset hx ⟨hy, hyC⟩
      have heq := (connectedComponentIn_eq hyX).trans (connectedComponentIn_eq hyV).symm
      apply x.property
      change x.val ∈ connectedComponentIn Cᶜ a
      rw [← heq]
      exact mem_connectedComponentIn hx
    · simp [connectedComponentIn_eq_empty hx]
  have hD : ⋃ x, D x = Vᶜ := by
    apply Subset.antisymm
    · exact iUnion_subset (fun x => union_subset hCV (componentClosure x))
    · intro x hx
      apply mem_iUnion.mpr
      refine ⟨⟨x, hx⟩, ?_⟩
      by_cases h : x ∈ C
      · exact Or.inl h
      · exact Or.inr (subset_closure (mem_connectedComponentIn h))
  obtain ⟨b, hb⟩ := hcC.nonempty
  change IsConnected Vᶜ
  rw [← hD]
  refine ⟨⟨b, mem_iUnion.mpr ⟨⟨b, hCV hb⟩, Or.inl hb⟩⟩,
    isPreconnected_iUnion ⟨b, mem_iInter.mpr (fun _ => Or.inl hb)⟩ ?_⟩
  intro x
  by_cases hx : x.val ∈ Cᶜ
  · let Q := connectedComponentIn Cᶜ x.val
    have hQne : Q.Nonempty := ⟨x.val, mem_connectedComponentIn hx⟩
    have hQproper : Q ≠ univ := by
      intro h
      have hbQ : b ∈ Q := h.symm ▸ mem_univ b
      exact connectedComponentIn_subset Cᶜ x.val hbQ hb
    obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨hQne, hQproper⟩
    have hzC : z ∈ C := P202.JordanBrouwer.frontier_component_subset hC hx hz
    exact hcC.isPreconnected.union z hzC (frontier_subset_closure hz)
      isPreconnected_connectedComponentIn.closure
  · simpa [D, connectedComponentIn_eq_empty hx] using hcC.isPreconnected

private theorem closure_side_eq_compl {K A B : Set S} (hs : JordanSides K A B) :
    closure A = Bᶜ := by
  rcases hs with ⟨_, _, _, _, hd, hu, hf, _⟩
  rw [closure_eq_self_union_frontier, hf, ← compl_compl K, ← hu]
  ext x
  simp only [mem_union, mem_compl_iff]
  constructor
  · rintro (h | h) hb
    · exact disjoint_left.mp hd h hb
    · exact h (Or.inr hb)
  · intro hb
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (fun h => h.elim ha hb)

private theorem sides_swap {K A B : Set S} (hs : JordanSides K A B) : JordanSides K B A := by
  rcases hs with ⟨ha, hb, hca, hcb, hd, hu, hfa, hfb⟩
  exact ⟨hb, ha, hcb, hca, hd.symm, (union_comm B A).trans hu, hfb, hfa⟩

theorem jordanFilledNeighborhood : JordanSpec.jordanFilledNeighborhood_type := by
  intro K A B U hs hU hAU
  have hBU : Uᶜ ⊆ B := by simpa [closure_side_eq_compl hs] using compl_subset_compl.mpr hAU
  obtain ⟨C, hC, hcC, hUC, hCB⟩ :=
    compact_connected_enclosure hU.isClosed_compl.isCompact hs.2.1 hs.2.2.2.1 hBU
  have hAC : closure A ⊆ Cᶜ := by rw [closure_side_eq_compl hs]; exact compl_subset_compl.mpr hCB
  obtain ⟨a, ha⟩ := hs.2.2.1.nonempty
  have haC := hAC (subset_closure ha)
  let V := connectedComponentIn Cᶜ a
  have hV : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr haC
  have hVproper : V ≠ univ := nonempty_compl.mp (complement_component_connected hC hcC a).nonempty
  have hAV : closure A ⊆ V := hs.2.2.1.isPreconnected.closure.subset_connectedComponentIn
    (subset_closure ha) hAC
  refine ⟨V, hV, (sphere_simply_connected_iff V hV hVc hVproper).mpr
    (complement_component_connected hC hcC a), hAV, ?_⟩
  exact (connectedComponentIn_subset Cᶜ a).trans (by simpa using compl_subset_compl.mpr hUC)

theorem jordanFilledSideContracts : JordanSpec.jordanFilledSideContracts_type := by
  intro γ A B U hs hU hfill
  have fromSide (A B : Set S) (hs : JordanSides (range γ) A B) (hAU : closure A ⊆ U) :
      jordanContractsIn γ U := by
    obtain ⟨V, _, hV, hAV, hVU⟩ := jordanFilledNeighborhood _ _ _ _ hs hU hAU
    have hpath : ∀ t, jordanLoopPath γ t ∈ V := by
      intro t
      apply hAV
      apply frontier_subset_closure
      rw [hs.2.2.2.2.2.2.1]
      exact ⟨_, rfl⟩
    obtain ⟨H, hH⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hV).2
      _ (jordanLoopPath γ) hpath
    exact ⟨H, fun t => hVU (hH t)⟩
  exact hfill.elim (fromSide A B hs) (fromSide B A (sides_swap hs))


open WindingSpec (Avoids logLift period)

open private exp_logLift integer_eq_of_period_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Winding

private theorem normalized_regular_winding (β : WindingSpec.Loop ℂ)
    (u : ℂ) (hu : Avoids β u) (q : S)
    (hq : ∀ t : I, sphereFinite (β.val t) ≠ q)
    (huq : sphereFinite u ≠ q)
    (hindex : ∀ v : ℂ, sphereFinite v = q →
      ∀ hv : Avoids β v, WindingSpec.windingNumber β v hv = 0) :
    ∃ (N : Coefficients) (δ : WindingSpec.Loop ℂ) (hδ : Avoids δ 0),
      Regular N ∧ mobiusMap N (sphereFinite u) = sphereFinite 0 ∧
      mobiusMap N q = sphereInfty ∧
      (∀ t : I, sphereFinite (δ.val t) = mobiusMap N (sphereFinite (β.val t))) ∧
      WindingSpec.windingNumber δ 0 hδ = WindingSpec.windingNumber β u hu := by
  have hlog := windingNumber_lift β u hu _ (exp_logLift β u hu)
  rcases D12Complex.sphere_eq_infty_or_finite q with rfl | ⟨v, rfl⟩
  · let N : Coefficients := !![1, -u; 0, 1]
    let δ : WindingSpec.Loop ℂ :=
      ⟨β.val - ContinuousMap.const I u, by
        change β.val 1 - u = β.val 0 - u
        rw [β.property]⟩
    have hδ : Avoids δ 0 := fun t => sub_ne_zero.mpr (hu t)
    have eval (z : ℂ) : mobiusMap N (sphereFinite z) = sphereFinite (z - u) := by
      rw [mobiusMap_finite N z (by simp [N])]
      simp [N, sub_eq_add_neg]
    refine ⟨N, δ, hδ, by simp [N, Regular, Matrix.det_fin_two], ?_,
      (mobiusMap_infty N).2 (by simp [N]), fun t => (eval _).symm, ?_⟩
    · rw [eval, sub_self]
    · have h := windingNumber_lift δ 0 hδ (logLift β u hu) (fun t => by
        change Complex.exp (logLift β u hu t) = (β.val t - u) - 0
        rw [sub_zero, exp_logLift])
      exact integer_eq_of_period_eq (h.symm.trans hlog)
  · have hv : Avoids β v := fun t h => hq t (congrArg sphereFinite h)
    have huv : u ≠ v := fun h => huq (congrArg sphereFinite h)
    let N : Coefficients := !![1, -u; 1, -v]
    have hN : Regular N := by
      simpa [N, Regular, Matrix.det_fin_two, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
        using (sub_ne_zero.mpr huv : u - v ≠ 0)
    let δ : WindingSpec.Loop ℂ :=
      ⟨⟨fun t => (β.val t - u) / (β.val t - v),
        (β.val.continuous.sub continuous_const).div (β.val.continuous.sub continuous_const)
          (fun t => sub_ne_zero.mpr (hv t))⟩, by
        change (β.val 1 - u) / (β.val 1 - v) = (β.val 0 - u) / (β.val 0 - v)
        rw [β.property]⟩
    have hδ : Avoids δ 0 := fun t =>
      div_ne_zero (sub_ne_zero.mpr (hu t)) (sub_ne_zero.mpr (hv t))
    have eval (z : ℂ) (hz : z ≠ v) :
        mobiusMap N (sphereFinite z) = sphereFinite ((z - u) / (z - v)) := by
      rw [mobiusMap_finite N z (by simpa [N, ← sub_eq_add_neg] using sub_ne_zero.mpr hz)]
      simp [N, sub_eq_add_neg]
    refine ⟨N, δ, hδ, hN, ?_, ?_, fun t => (eval _ (hv t)).symm, ?_⟩
    · rw [eval u huv, sub_self, zero_div]
    · simpa [N] using mobiusMap_pole N hN (by simp [N])
    · -- The logarithmic increment of the quotient is the difference of the increments.
      let L := logLift β u hu - logLift β v hv
      have hL := windingNumber_lift δ 0 hδ L (fun t => by
        change Complex.exp (logLift β u hu t - logLift β v hv t) =
          (β.val t - u) / (β.val t - v) - 0
        rw [Complex.exp_sub, exp_logLift, exp_logLift, sub_zero])
      have hlogv := windingNumber_lift β v hv _ (exp_logLift β v hv)
      rw [hindex v rfl hv, Int.cast_zero, zero_mul] at hlogv
      apply integer_eq_of_period_eq
      rw [← hL, ← hlog]
      change (logLift β u hu 1 - logLift β v hv 1) -
        (logLift β u hu 0 - logLift β v hv 0) = _
      linear_combination -hlogv

theorem jordanNoncontractibleWinding : JordanSpec.jordanNoncontractibleWinding_type := by
  intro γ U e E hcurve hE he hγ hU hγU hnon
  obtain ⟨A, B, hs, hinfty, k, hk, hA, hB⟩ :=
    regularJordanSphericalSeparation γ (e sphereInfty) e hcurve rfl hγ
  have outside (A B : Set S) (hs : JordanSides (range γ) A B) : (A \ U).Nonempty := by
    by_contra h
    have hsub : A ⊆ U := fun x hx => by
      by_contra hxU
      exact h ⟨x, hx, hxU⟩
    apply hnon
    apply jordanFilledSideContracts γ A B U hs hU
    refine Or.inl ?_
    rw [closure_eq_self_union_frontier, hs.2.2.2.2.2.2.1]
    exact union_subset hsub hγU
  refine ⟨A, B, hs, hinfty, outside A B hs, outside B A (sides_swap hs), ?_⟩
  intro a ha b hb
  have hdis := hs.2.2.2.2.1
  have hane : e.symm a ≠ sphereInfty := by
    intro h
    have h' := congrArg e h
    rw [e.apply_symm_apply] at h'
    exact disjoint_left.mp hdis ha.1 (h'.symm ▸ hinfty)
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp hane
  have haeq : e (sphereFinite u) = a := by
    rw [show sphereFinite u = e.symm a from hu, e.apply_symm_apply]
  let β := regularJordanLoop hcurve
  have hpath (t : I) : jordanLoopPath γ t = e (sphereFinite (β.val t)) := hγ _
  have havoid {P : Set S} (hPU : Disjoint P (range γ)) {x : S} (hx : x ∈ P)
      (t : I) : e (sphereFinite (β.val t)) ≠ x := by
    intro h
    exact disjoint_left.mp hPU hx ⟨((t : ℝ) : ParameterCircle), (hpath t).trans h⟩
  have disjA : Disjoint A (range γ) := by
    apply disjoint_left.mpr
    intro x hx hxγ
    have hmem : x ∈ (range γ)ᶜ := hs.2.2.2.2.2.1 ▸ Or.inl hx
    exact hmem hxγ
  have disjB : Disjoint B (range γ) := by
    apply disjoint_left.mpr
    intro x hx hxγ
    have hmem : x ∈ (range γ)ᶜ := hs.2.2.2.2.2.1 ▸ Or.inr hx
    exact hmem hxγ
  have huavoid : Avoids β u := fun t h =>
    havoid disjA ha.1 t ((congrArg (e ∘ sphereFinite) h).trans haeq)
  have hbavoid (t : I) : sphereFinite (β.val t) ≠ e.symm b := fun h =>
    havoid disjB hb.1 t ((congrArg e h).trans (e.apply_symm_apply b))
  have hab : sphereFinite u ≠ e.symm b := by
    intro h
    have heq : a = b := haeq.symm.trans ((congrArg e h).trans (e.apply_symm_apply b))
    exact disjoint_left.mp hdis ha.1 (heq.symm ▸ hb.1)
  obtain ⟨N, δ, hδ, hN, hNa, hNb, hNδ, hwind⟩ :=
    normalized_regular_winding β u huavoid (e.symm b) hbavoid hab (fun v hv h =>
      hB v (by rw [hv, e.apply_symm_apply]; exact hb.1) h)
  let M := N * inverseCoefficients E
  have hInv (x : S) : mobiusMap (inverseCoefficients E) (e x) = x := by
    rw [congrFun he, (mobiusMap_inverse E hE).1]
  have eval (x : S) : mobiusMap M (e x) = mobiusMap N x := by
    rw [mobiusMap_mul _ _ hN (regular_inverseCoefficients E hE)]
    exact congrArg (mobiusMap N) (hInv x)
  refine ⟨M, δ, hδ, regular_mul _ _ hN (regular_inverseCoefficients _ hE), ?_, ?_, ?_, ?_⟩
  · rw [← haeq, eval, hNa]
  · rw [← e.apply_symm_apply b, eval, hNb]
  · intro t
    rw [hpath, eval, hNδ]
  · rw [hwind, hA u (haeq.symm ▸ ha.1) huavoid]
    exact hk

end YeChenII
