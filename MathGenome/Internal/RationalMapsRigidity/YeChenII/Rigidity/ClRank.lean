import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRank
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClImplicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Max

noncomputable section

open Set Metric
open scoped Topology

namespace YeChenII

open ClRankSpec

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- Complete the derivative, projected to its image, to an invertible map
by adjoining a projection onto its kernel. -/
private theorem derivativeCoordinates (D : E →L[ℂ] F) :
    let I := LinearMap.range D.toLinearMap
    let K := LinearMap.ker D.toLinearMap
    ∃ (p : F →L[ℂ] I) (q : E →L[ℂ] K) (L : E ≃L[ℂ] I × K),
      (L : E →L[ℂ] I × K) = (p.comp D).prod q ∧
      ∀ v : K, L v = (0, v) := by
  dsimp only
  let I := LinearMap.range D.toLinearMap
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨J, hJ⟩ := Submodule.exists_isCompl I
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl K
  let p := (I.projectionOnto J hJ).toContinuousLinearMap
  let q := (K.projectionOnto M hM).toContinuousLinearMap
  let A := (p.comp D).prod q
  have hp (x : E) : p (D x) = (⟨D x, ⟨x, rfl⟩⟩ : I) :=
    I.projectionOnto_apply_left hJ (⟨D x, ⟨x, rfl⟩⟩ : I)
  have hq (v : K) : q v = v := K.projectionOnto_apply_left hM v
  have hin : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro x hx
    have hp0 : p (D x) = 0 := congrArg Prod.fst hx
    have hxK : x ∈ K := by
      change D x = 0
      exact congrArg Subtype.val ((hp x).symm.trans hp0)
    have hq0 : q x = 0 := congrArg Prod.snd hx
    exact congrArg Subtype.val ((hq ⟨x, hxK⟩).symm.trans hq0)
  have hs : Function.Surjective A := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := y.property
    refine ⟨x + ((v - q x : K) : E), Prod.ext ?_ ?_⟩
    · change p (D (x + ((v - q x : K) : E))) = y
      have hz : D ((v - q x : K) : E) = 0 := (v - q x).property
      rw [map_add, hz, add_zero, hp]
      exact Subtype.ext hx
    · change q (x + ((v - q x : K) : E)) = v
      rw [map_add, hq, add_sub_cancel]
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hin, hs⟩).toContinuousLinearEquiv
  refine ⟨p, q, L, rfl, fun v => Prod.ext ?_ (hq v)⟩
  change p (D v) = 0
  have hz : D v = 0 := v.property
  rw [hz, map_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem projectedRangeSurjective {I : Type*} [NormedAddCommGroup I]
    [NormedSpace ℂ I] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {p : F →L[ℂ] I} {q : E →L[ℂ] K} {D : E →L[ℂ] F}
    (h : Function.Surjective ((p.comp D).prod q)) :
    Function.Surjective (p.toLinearMap.comp D.toLinearMap.range.subtype) := by
  intro y
  obtain ⟨x, hx⟩ := h (y, 0)
  exact ⟨⟨D x, ⟨x, rfl⟩⟩, congrArg Prod.fst hx⟩

private theorem isOpen_invertibleDerivative {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {g : E → G} {U : Set E}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    IsOpen (U ∩ (fderiv ℂ g) ⁻¹' range ((↑) : (E ≃L[ℂ] G) → E →L[ℂ] G)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  exact (holomorphicFDerivContinuous hU hg).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen

theorem holomorphicMaxRankBall : holomorphicMaxRankBall_type := by
  intro E F _ _ _ _ _ _ P c R hR hP
  let U := ball c R
  have hc : c ∈ U := mem_ball_self hR
  have hrF (x : E) : complexDerivativeRank P x ≤ Module.finrank ℂ F :=
    Submodule.finrank_le _
  classical
  have hfin : (complexDerivativeRank P '' U).Finite :=
    (Set.finite_le_nat (Module.finrank ℂ F)).subset (by
      rintro _ ⟨x, _, rfl⟩
      exact hrF x)
  obtain ⟨r, hr, hmax⟩ := hfin.toFinset.exists_max_image id
    ⟨complexDerivativeRank P c, hfin.mem_toFinset.mpr (mem_image_of_mem _ hc)⟩
  obtain ⟨a, ha, rfl⟩ := hfin.mem_toFinset.mp hr
  have hmax' (x : E) (hx : x ∈ U) : complexDerivativeRank P x ≤ complexDerivativeRank P a :=
    hmax _ (hfin.mem_toFinset.mpr (mem_image_of_mem _ hx))
  let D := fderiv ℂ P a
  obtain ⟨p, q, L, hL, _⟩ := derivativeCoordinates D
  let g := fun x => (p (P x), q x)
  have hgd (x : E) (hx : x ∈ U) :
      HasFDerivAt g ((p.comp (fderiv ℂ P x)).prod q) x :=
    (p.hasFDerivAt.comp x (hP.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt).prodMk
      q.hasFDerivAt
  have hg : DifferentiableOn ℂ g U :=
    fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt
  let G := (LinearMap.range D.toLinearMap) × (LinearMap.ker D.toLinearMap)
  let V := U ∩ (fderiv ℂ g) ⁻¹' range ((↑) : (E ≃L[ℂ] G) → E →L[ℂ] G)
  let : CompleteSpace (LinearMap.range D.toLinearMap × LinearMap.ker D.toLinearMap) :=
    FiniteDimensional.complete ℂ _
  have hV : IsOpen V := isOpen_invertibleDerivative isOpen_ball hg
  have haV : a ∈ V := ⟨ha, L, hL.trans (hgd a ha).fderiv.symm⟩
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds haV)
  refine ⟨a, ρ, _, hρ, hρV.trans inter_subset_left, hrF a,
    fun x hx => hmax' x hx, fun x hx => ?_⟩
  have hxV := hρV hx
  obtain ⟨Lx, hLx⟩ := hxV.2
  rw [(hgd x hxV.1).fderiv] at hLx
  -- The fixed projection still sees the whole image at the maximizing point.
  have hsurj := projectedRangeSurjective (p := p) (q := q) (D := fderiv ℂ P x)
    (by rw [← hLx]; exact Lx.surjective)
  exact le_antisymm (hmax' x hxV.1)
    (LinearMap.finrank_le_finrank_of_surjective hsurj)

theorem holomorphicRankLevel : holomorphicRankLevel_type := by
  intro E F _ _ _ _ _ _ P U a r hU ha hP hr
  dsimp only
  let D := fderiv ℂ P a
  let I := LinearMap.range D.toLinearMap
  let K := LinearMap.ker D.toLinearMap
  have hI : Module.finrank ℂ I = r := hr a ha
  have hK : Module.finrank ℂ K = Module.finrank ℂ E - r := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℂ I + Module.finrank ℂ K = Module.finrank ℂ E at h
    omega
  refine ⟨hK, ?_⟩
  obtain ⟨p, q, L, hL, hLK⟩ := derivativeCoordinates D
  let g : E → I × K := fun x => (p (P x), q x)
  have hgd (x : E) (hx : x ∈ U) :
      HasFDerivAt g ((p.comp (fderiv ℂ P x)).prod q) x :=
    (p.hasFDerivAt.comp x (hP.differentiableAt (hU.mem_nhds hx)).hasFDerivAt).prodMk
      q.hasFDerivAt
  have hg : DifferentiableOn ℂ g U :=
    fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt
  let V := U ∩ (fderiv ℂ g) ⁻¹' range ((↑) : (E ≃L[ℂ] I × K) → E →L[ℂ] I × K)
  let : CompleteSpace (I × K) := FiniteDimensional.complete ℂ _
  have hV : IsOpen V := isOpen_invertibleDerivative hU hg
  have haV : a ∈ V := ⟨ha, L, hL.trans (hgd a ha).fderiv.symm⟩
  -- Constant rank makes the projection injective on every nearby derivative image.
  have hpinj (x : E) (hx : x ∈ V) :
      Function.Injective
        (p.toLinearMap.comp (fderiv ℂ P x).toLinearMap.range.subtype) := by
    obtain ⟨Lx, hLx⟩ := hx.2
    rw [(hgd x hx.1).fderiv] at hLx
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hr x hx.1).trans hI.symm)).2
      (projectedRangeSurjective (p := p) (q := q) (D := fderiv ℂ P x)
        (by rw [← hLx]; exact Lx.surjective))
  have hdg : HasFDerivAt g (L : E →L[ℂ] I × K) a := hL.symm ▸ hgd a ha
  obtain ⟨e, he, hae, heV, hinv, hinvD⟩ :=
    holomorphicLocalInverse hV haV (hg.mono inter_subset_left) hdg
  obtain ⟨δ, hδ, hδe⟩ :=
    Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hae))
  let W := ball (e a) δ
  let e' := (e.symm.restrOpen W isOpen_ball).symm
  have htarget : e'.target = e.target ∩ W := rfl
  have hmem (x : E) : x ∈ e'.source ↔ x ∈ e.source ∧ e x ∈ W := by
    rfl
  have hae' : a ∈ e'.source := (hmem a).2 ⟨hae, mem_ball_self hδ⟩
  have he'e : e'.source ⊆ e.source := fun x hx => ((hmem x).1 hx).1
  have he'U : e'.source ⊆ U := fun x hx => (heV (he'e hx)).1
  have hchart : (e' : E → I × K) = g := he
  have hinv' : DifferentiableOn ℂ e'.symm e'.target :=
    hinv.mono (by rw [htarget]; exact inter_subset_left)
  -- Work on the connected vertical slice through the base point.
  let B := ball (e a).2 δ
  let j : K → I × K := fun w => ((e a).1, w)
  have hj (w : K) (hw : w ∈ B) : j w ∈ W := by
    change j w ∈ ball ((e a).1, (e a).2) δ
    rw [← ball_prod_same]
    exact ⟨mem_ball_self hδ, hw⟩
  have hje (w : K) (hw : w ∈ B) : j w ∈ e.target := hδe (hj w hw)
  let S := P ∘ e.symm ∘ j
  have hSd (w : K) (hw : w ∈ B) :
      ∃ A : K →L[ℂ] E, HasFDerivAt S ((fderiv ℂ P (e.symm (j w))).comp A) w := by
    have hsrc := e.map_target (hje w hw)
    have hP' := (hP.differentiableAt (hU.mem_nhds (heV hsrc).1)).hasFDerivAt
    have hE' := (hinv.differentiableAt (e.open_target.mem_nhds (hje w hw))).hasFDerivAt
    have hj' := hasFDerivAt_prodMk_right (𝕜 := ℂ) (e a).1 w
    exact ⟨_, hP'.comp w (hE'.comp w hj')⟩
  have hSconst (w : K) (hw : w ∈ B) : p (S w) = (e a).1 := by
    have h := congrArg Prod.fst (e.right_inv (hje w hw))
    rw [he] at h
    exact h
  have hSz (w : K) (hw : w ∈ B) : fderiv ℂ S w = 0 := by
    obtain ⟨A, hA⟩ := hSd w hw
    let D₁ := fderiv ℂ P (e.symm (j w))
    have hpd : HasFDerivAt (fun z => p (S z)) (p.comp (D₁.comp A)) w :=
      p.hasFDerivAt.comp w hA
    have heq : (fun z => p (S z)) =ᶠ[𝓝 w] fun _ => (e a).1 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨B, isOpen_ball.mem_nhds hw, hSconst⟩
    have hpzero : p.comp (D₁.comp A) = 0 :=
      (hpd.congr_of_eventuallyEq heq.symm).fderiv.symm.trans (fderiv_const_apply _)
    rw [hA.fderiv]
    ext v
    have hval : p (D₁ (A v)) = 0 := congrArg (fun T : K →L[ℂ] I => T v) hpzero
    let y : LinearMap.range D₁.toLinearMap := ⟨D₁ (A v), ⟨A v, rfl⟩⟩
    have hy : y = 0 := hpinj _ (heV (e.map_target (hje w hw))) (a₁ := y) (a₂ := 0)
      (show p (D₁ (A v)) = p 0 by rw [hval, map_zero])
    exact congrArg Subtype.val hy
  have hSlevel : EqOn S (fun _ => P a) B := by
    refine isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℂ) (convex_ball _ _).isPreconnected
      (fun w hw => ?_) (differentiableOn_const _) (fun w hw => ?_)
      (mem_ball_self hδ : (e a).2 ∈ B) ?_
    · obtain ⟨_, hA⟩ := hSd w hw
      exact hA.differentiableAt.differentiableWithinAt
    · rw [hSz w hw, fderiv_const_apply]
    · change P (e.symm ((e a).1, (e a).2)) = P a
      rw [Prod.eta, e.left_inv hae]
  have hlevel (x : E) (hx : x ∈ e'.source) : P x = P a ↔ (e' x).1 = (e' a).1 := by
    change P x = P a ↔ (e x).1 = (e a).1
    constructor
    · intro h
      rw [he]
      exact congrArg p h
    · intro h
      have hxB : (e x).2 ∈ B := by
        have hw := ((hmem x).1 hx).2
        change e x ∈ ball ((e a).1, (e a).2) δ at hw
        rw [← ball_prod_same] at hw
        exact hw.2
      have hval := hSlevel hxB
      have hjx : j (e x).2 = e x := Prod.ext h.symm rfl
      change P (e.symm (j (e x).2)) = P a at hval
      rwa [hjx, e.left_inv (he'e hx)] at hval
  refine ⟨e', hae', he'U, hchart ▸ hg.mono he'U, hinv', hlevel, ?_, ?_⟩
  · have hfst : HasFDerivAt (fun x => (e' x).1) (p.comp D) a := by
      rw [hchart]
      exact p.hasFDerivAt.comp a (hP.differentiableAt (hU.mem_nhds ha)).hasFDerivAt
    rw [hfst.fderiv]
    ext x
    have hDx : D x ∈ I := ⟨x, rfl⟩
    constructor
    · intro hx
      let y : I := ⟨D x, hDx⟩
      have h : y = 0 := hpinj a haV (a₁ := y) (a₂ := 0)
        (show p (D x) = p 0 by
          change p (D x) = 0 at hx
          rw [hx, map_zero])
      exact congrArg Subtype.val h
    · intro hx
      change D x = 0 at hx
      change p (D x) = 0
      rw [hx, map_zero]
  · intro v hv
    -- Pull a straight holomorphic disk in the vertical slice back through the chart.
    let k : K := ⟨v, hv⟩
    let ℓ : ℂ → I × K := fun t => e a + t • (0, k)
    have hℓ (t : ℂ) : HasDerivAt ℓ (0, k) t := by
      simpa [ℓ] using ((hasDerivAt_id t).smul_const (0, k)).const_add (e a)
    have hℓ0 : ℓ 0 = e a := by simp [ℓ]
    have hcont : ContinuousAt ℓ 0 := (hℓ 0).continuousAt
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (e'.open_target.mem_nhds (by
        rw [hℓ0, htarget]
        exact ⟨e.map_source hae, mem_ball_self hδ⟩)))
    let γ := e'.symm ∘ ℓ
    have hγ (t : ℂ) (ht : t ∈ ball 0 ε) : γ t ∈ e'.source :=
      e'.map_target (hεt ht)
    refine ⟨ε, γ, hε, ?_, hinv'.comp (fun t _ =>
      (hℓ t).differentiableAt.differentiableWithinAt) hεt, hγ, ?_, ?_⟩
    · change e.symm (ℓ 0) = a
      rw [hℓ0, e.left_inv hae]
    · intro t ht
      apply (hlevel _ (hγ t ht)).2
      have htgt : ℓ t ∈ e'.target := hεt ht
      change (e' (e'.symm (ℓ t))).1 = (e a).1
      rw [e'.right_inv htgt]
      simp [ℓ]
    · have hDinv : HasFDerivAt e.symm (L.symm : I × K →L[ℂ] E) (ℓ 0) := by
        rwa [hℓ0, he]
      have h := hDinv.comp_hasDerivAt 0 (hℓ 0)
      have hKinv : L.symm (0, k) = v := by rw [← hLK k, L.symm_apply_apply]
      exact hKinv ▸ h

end YeChenII
