import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Splitting
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CoordinateDegree
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CylinderIntersection

noncomputable section
namespace FourVolumeAnalysis.AN17.Splitting
open Set Metric Brouwer D04
universe u

private theorem coversEuclidean {n : ℕ} {U : Set (E n)} {F : E n → E n} {y : E n}
    (ha : Brouwer.admissible F U y) (hy : y ∈ U)
    (hf : ∀ x ∈ frontier U, F x = x) : ∃ x ∈ U, F x = y := by
  have ⟨ho,hb,hc,_⟩ := ha
  let H : ℝ × E n → E n := fun p => (1 - p.1) • p.2 + p.1 • F p.2
  have hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U) := by
    exact ((continuous_const.sub continuous_fst).continuousOn.smul
      continuous_snd.continuousOn).add (continuous_fst.continuousOn.smul
        (hc.comp continuous_snd.continuousOn (fun _ h => h.2)))
  have hav : ∀ t ∈ Icc (0 : ℝ) 1, y ∉ (fun x => H (t,x)) '' frontier U := by
    rintro t _ ⟨x,hx,hxy⟩
    change (1 - t) • x + t • F x = y at hxy
    rw [hf x hx, ← add_smul, sub_add_cancel, one_smul] at hxy
    apply hx.2
    rw [ho.interior_eq, hxy]
    exact hy
  have hd := degree_homotopy H (fun _ => y) ho hb hH continuousOn_const hav
    0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
  have he : degree id U y = degree F U y := by
    simp [H] at hd
    exact hd
  apply degree_exists ha
  rw [← he, degree_id ho hb hy]
  exact one_ne_zero

/-- A map fixing the frontier of a compact set covers its interior. -/
theorem coversInterior {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V} (hk : IsCompact K) (f : K → V)
    (hc : Continuous f) (hf : ∀ x : K, x.val ∈ frontier K → f x = x.val)
    {y : V} (hy : y ∈ interior K) : ∃ x : K, f x = y := by
  classical
  let U := interior K
  let F : V → V := fun x => if h : x ∈ K then f ⟨x,h⟩ else x
  have he (x : V) (h : x ∈ K) : F x = f ⟨x,h⟩ := dite_eq_left h
  have hcl : closure U ⊆ K := closure_minimal interior_subset hk.isClosed
  have hcK : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr (fun x => (he x.val x.property).symm)
  have ho : IsOpen U := isOpen_interior
  have hfix (x : V) (hx : x ∈ frontier U) : F x = x := by
    rw [he x (hcl hx.1)]
    apply hf
    exact ⟨subset_closure (hcl hx.1), fun hu => hx.2 (by rw [ho.interior_eq]; exact hu)⟩
  have hav : y ∉ F '' frontier U := by
    rintro ⟨x,hx,hxy⟩
    apply hx.2
    rw [ho.interior_eq, ← hfix x hx, hxy]
    exact hy
  let T : V ≃L[ℝ] E (Module.finrank ℝ V) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have ha := admissible_coordinates T ho (hk.isBounded.subset interior_subset)
    (hcK.mono hcl) hav
  have ht : ∀ x ∈ frontier (T '' U), (T ∘ F ∘ T.symm) x = x := by
    rw [← show T '' frontier U = frontier (T '' U) from T.toHomeomorph.image_frontier U]
    rintro _ ⟨x,hx,rfl⟩
    simp [hfix x hx]
  obtain ⟨_,⟨x,hx,rfl⟩,hxy⟩ := coversEuclidean ha (mem_image_of_mem T hy) ht
  refine ⟨⟨x,interior_subset hx⟩, ?_⟩
  rw [← he x (interior_subset hx)]
  simpa using T.injective hxy

theorem cylinderIntersection {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y Z : Submodule ℝ X) [FiniteDimensional ℝ Y] (h : Y.IsTopCompl Z)
    (e : Z) (he : ‖e‖ = 1) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (γ : admissible (plane Y e) (Q Y e R)) :
    ∃ q : Q Y e R, ∃ z ∈ S Z r, γ.val q = (z : X) := by
  let K := D Y R ×ˢ Icc (0 : ℝ) R
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hy : ((0 : Y),r) ∈ interior K := by
    rw [show K = closedBall (0 : Y) R ×ˢ Icc (0 : ℝ) R from rfl,
      interior_prod_eq, interior_closedBall _ (hr.trans hrR).ne', interior_Icc]
    exact ⟨mem_ball_self (hr.trans hrR), hr, hrR⟩
  let q : K → Q Y e R := fun p => ⟨coord Y e p.val, mem_image_of_mem _ p.property⟩
  have ht := (cylinder_geometry Y Z h e he R (hr.trans hrR)).1
  have hq : Continuous q :=
    (ht.continuous.comp continuous_subtype_val).subtype_mk _
  let g : K → X := fun p => γ.val (q p)
  have hg : Continuous g := γ.val.continuous.comp hq
  let f : K → Y × ℝ := fun p => (PY Y Z h (g p), ‖PZ Y Z h (g p)‖)
  have hc : Continuous f := ((PY Y Z h).continuous.comp hg).prodMk
    ((PZ Y Z h).continuous.comp hg).norm
  have hf (p : K) (hp : p.val ∈ frontier K) : f p = p.val := by
    have hb : q p ∈ boundary (plane Y e) (Q Y e R) := by
      change coord Y e p.val ∈ frontier (coord Y e '' K)
      rw [← ht.image_frontier]
      exact mem_image_of_mem _ hp
    have hg' : g p = (p.val.1 : X) + p.val.2 • (e : X) := γ.property ⟨q p,hb⟩
    have hn : 0 ≤ p.val.2 := p.property.2.1
    dsimp only [f, PY, PZ]
    rw [hg', map_add, map_add, map_smul, map_smul,
      Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right,
      Submodule.projectionOntoL_apply_right, Submodule.projectionOntoL_apply_left,
      smul_zero, add_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, he, mul_one]
  obtain ⟨p,hp⟩ := coversInterior hk f hc hf hy
  have hzero : Y.projectionOntoL Z h (g p) = 0 := congrArg Prod.fst hp
  let z : Z := ⟨g p, (Submodule.projectionOntoL_apply_eq_zero_iff h).mp hzero⟩
  refine ⟨q p,z,?_,rfl⟩
  have hz : ‖Z.projectionOntoL Y h.symm (z : X)‖ = r := congrArg Prod.snd hp
  rw [Submodule.projectionOntoL_apply_left] at hz
  simpa [S, mem_sphere] using hz

end FourVolumeAnalysis.AN17.Splitting
