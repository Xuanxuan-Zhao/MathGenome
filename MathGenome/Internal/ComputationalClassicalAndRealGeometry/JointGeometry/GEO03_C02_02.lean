import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_02_RightChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_02

namespace JointGeometry.AffineChart

open Projective RightChart

abbrev coordinateTorsor := @AffineChartSpec.coordinateTorsor

theorem affine_chart : AffineChartSpec.affineChart := by
  classical
  intro F _ n H hH
  obtain ⟨e, he⟩ := hyperplane_coordinates F n H hH
  have hH' : infinity.map e.symm.toLinearMap = H := (Submodule.map_symm_eq_iff e).mpr he
  let T := Fin n → F
  let P := {p // p ∉ pointSet H}
  let changePoint := projectivity e.symm
  have hbij : Function.Bijective changePoint := projectivity_bijective e.symm
  have hmem (q) : changePoint q ∈ pointSet H ↔ q ∈ pointSet infinity := by
    rw [← hH']
    exact (coordinate_incidence e.symm infinity).2 q
  obtain ⟨hfinj, hfrange⟩ := finite_chart F T
  let toChart (x : T) : P := ⟨changePoint (finitePoint x), fun hx =>
    have : finitePoint (K := F) x ∈ (pointSet infinity)ᶜ :=
      hfrange ▸ Set.mem_range_self x
    this ((hmem _).mp hx)⟩
  have hchart : Function.Bijective toChart := by
    constructor
    · intro x y h
      exact hfinj (hbij.1 (congrArg Subtype.val h))
    · intro p
      obtain ⟨q, hq⟩ := hbij.2 p.val
      have hq' : q ∈ (pointSet infinity)ᶜ :=
        fun h => p.property (hq ▸ (hmem q).mpr h)
      obtain ⟨x, hx⟩ := hfrange.symm ▸ hq'
      exact ⟨x, Subtype.ext ((congrArg changePoint hx).trans hq)⟩
  let c := Equiv.ofBijective toChart hchart
  let chartTrace (L : Submodule F (Fin (n + 1) → F)) : Set P :=
    {p | p.val ∈ pointSet L}
  have hback (L : Submodule F (Fin (n + 1) → F)) :
      (L.map e.toLinearMap).map e.symm.toLinearMap = L :=
    (Submodule.map_symm_eq_iff e).mpr rfl
  have htrace (L : Submodule F (Fin (n + 1) → F)) (x : T) :
      c x ∈ chartTrace L ↔ x ∈ trace (L.map e.toLinearMap) := by
    change projectivity e.symm (finitePoint x) ∈ pointSet L ↔
      finitePoint x ∈ pointSet (L.map e.toLinearMap)
    simpa only [hback L] using
      (coordinate_incidence e.symm (L.map e.toLinearMap)).2 (finitePoint x)
  have hchartTrace (L : Submodule F (Fin (n + 1) → F)) :
      chartTrace L = c '' trace (L.map e.toLinearMap) := by
    ext p
    obtain ⟨x, rfl⟩ := c.surjective p
    constructor
    · intro hx
      exact ⟨x, (htrace L x).mp hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact (htrace L x).mpr (c.injective hxy ▸ hy)
  refine ⟨e, he, c, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v x
    change c (v + c.symm (c x)) = c (v + x)
    rw [c.symm_apply_apply]
  · intro L
    change chartTrace L = ∅ ↔ _
    rw [hchartTrace, Set.image_eq_empty, trace_empty, ← he,
      Submodule.map_le_map_iff_of_injective e.injective]
  · intro L hL hLH
    have hL' := (coordinate_incidence e L).1.mpr hL
    have hLH' : ¬ L.map e.toLinearMap ≤ infinity := by
      rw [← he, Submodule.map_le_map_iff_of_injective e.injective]
      exact hLH
    obtain ⟨a, v, hv, hspan⟩ := (line_meeting_chart _ hL').mp hLH'
    exact ⟨a, v, hv, ((Submodule.map_symm_eq_iff e).mpr hspan).symm⟩
  · intro a v hv
    let S := lineClosure (K := F) a v
    let L₀ := S.map e.symm.toLinearMap
    have hforward : L₀.map e.toLinearMap = S :=
      (Submodule.map_symm_eq_iff e).mp rfl
    have htrace₀ : chartTrace L₀ = c '' affineLine (K := F) a v := by
      rw [hchartTrace, hforward, trace_lineClosure]
    refine ⟨(coordinate_incidence e.symm S).1.mpr (lineClosure_isLine a v hv),
      htrace₀, ?_, ?_⟩
    · ext p
      obtain ⟨q, rfl⟩ := hbij.2 p
      change (changePoint q ∈ pointSet L₀ ∩ pointSet H) ↔
        changePoint q ∈ {changePoint (idealPoint v hv)}
      rw [Set.mem_inter_iff, (coordinate_incidence e.symm S).2 q, hmem,
        ← Set.mem_inter_iff, lineClosure_ideal a v hv,
        Set.mem_singleton_iff, Set.mem_singleton_iff, hbij.1.eq_iff]
    · intro L hL htr
      change chartTrace L = chartTrace L₀ at htr
      rw [hchartTrace, htrace₀] at htr
      have htraceL := Set.image_injective.mpr c.injective htr
      obtain ⟨M, _, huniq⟩ := closure_unique (K := F) a v hv
      have hM := huniq S ⟨lineClosure_isLine a v hv, trace_lineClosure a v⟩
      have hLM := huniq (L.map e.toLinearMap) ⟨(coordinate_incidence e L).1.mpr hL, htraceL⟩
      exact ((Submodule.map_symm_eq_iff e).mpr (hLM.trans hM.symm)).symm
  · intro v w hv hw
    exact hbij.1.eq_iff.trans (ideal_direction v w hv hw)
  · intro p
    obtain ⟨q, rfl⟩ := hbij.2 p
    change changePoint q ∈ pointSet H ↔ ∃ (v : T) (hv : v ≠ 0),
      changePoint q = changePoint (idealPoint v hv)
    simp only [hmem, hbij.1.eq_iff]
    exact ideal_exhaustion q

theorem zero_dimensional_chart : AffineChartSpec.zeroDimensionalChart := by
  intro F _ H hH
  obtain ⟨_, _, c, _⟩ := affine_chart F 0 H hH
  constructor
  · refine ⟨(c 0).val, (c 0).property, ?_⟩
    intro p hp
    obtain ⟨x, hx⟩ := c.surjective ⟨p, hp⟩
    rw [Subsingleton.elim x (0 : Fin 0 → F)] at hx
    exact (congrArg Subtype.val hx).symm
  · intro L hL
    have hle := L.finrank_le
    rw [Module.finrank_fin_fun] at hle
    change Module.finrank F L = 2 at hL
    omega

end JointGeometry.AffineChart
