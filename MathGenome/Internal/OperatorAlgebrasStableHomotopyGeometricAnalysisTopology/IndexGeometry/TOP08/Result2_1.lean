import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology
open Set IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
noncomputable section
namespace IndexGeometry.TOP08.Avoidance
open PositionSpec
open private append from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
/-- Specialize the dimension test to a single codimension-c stratum. -/
theorem oneStratum (P M : Space) (s : Stratum M) (c : ℕ)
    (codim : s.domain.dim + c = M.dim) (lt : P.dim < c) :
    AvoidanceSpec.LowDimensional P M (range s.incl) := by
  refine ⟨1,fun _ => s,?_,fun _ => ?_⟩
  · ext x
    rw [mem_iUnion]
    exact ⟨fun h => ⟨0,h⟩, fun ⟨_,h⟩ => h⟩
  change P.dim + s.domain.dim < M.dim
  omega

/-- Use the intrinsic interior and boundary parametrizations. No
closedness of the interior stratum in the ambient manifold is needed. -/
theorem twoStrata (P M : Space) (s b : Stratum M) (c : ℕ)
    (codim : s.domain.dim + c = M.dim) (face : b.domain.dim + (c+1) = M.dim)
    (lt : P.dim < c) :
    AvoidanceSpec.LowDimensional P M (range s.incl ∪ range b.incl) := by
  let tests := fun i : Fin 2 => if i = 0 then s else b
  refine ⟨2,tests,?_,?_⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rintro ⟨i,hi⟩
      unfold tests at hi
      by_cases e : i = 0
      · rw [if_pos e] at hi
        exact Or.inl hi
      · rw [if_neg e] at hi
        exact Or.inr hi
  · intro i
    unfold tests
    split <;> omega


private theorem dimBound {a b m : ℕ} (A : (Fin a → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (B : (Fin b → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (h : A.range ⊔ B.range = ⊤) : m ≤ a + b := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  rw [h, finrank_top] at e
  have w := (Nat.le_add_right _ _).trans (e.le.trans
    (Nat.add_le_add A.finrank_range_le B.finrank_range_le))
  simpa using w

theorem smoothAvoidance : AvoidanceSpec.smoothAvoidance := by
  rintro P M _ S ⟨r,s,hs,lt⟩ cl ins f C V df hc bd disj ov fv
  obtain ⟨H,_,h,_,_,_,_,smooth,tr⟩ := Position.simultaneous P M r s S hs cl ins f C
    univ (Prod.snd ⁻¹' V) df hc bd disj isOpen_univ (subset_univ _)
    (ov.preimage continuous_snd) (fun x => fv ⟨x,rfl⟩)
  refine ⟨H,h,smooth,?_⟩
  intro x hx
  rw [hs] at hx
  obtain ⟨i,y,he⟩ := mem_iUnion.mp hx
  exact (lt i).not_ge (dimBound (a := P.dim) (b := (s i).domain.dim)
    (m := M.dim) _ _ (tr i x y he.symm))

theorem continuousAvoidance : AvoidanceSpec.continuousAvoidance := by
  intro P M _ S low cl ins f C V cf hc bd disj localSmooth ov fv
  obtain ⟨H,h,df⟩ := Position.smoothing P M f C (Prod.snd ⁻¹' V) cf hc localSmooth
    (ov.preimage continuous_snd) (fun x => fv ⟨x,rfl⟩)
  obtain ⟨J,j,dj,avoid⟩ := smoothAvoidance P M S low cl ins (fun x => H (1,x)) C V
    df hc bd (disjoint_left.mpr (fun x hx hy => disjoint_left.mp disj hx
      (show f x ∈ S by rw [← h.2.2.1 1 x hx]; exact hy))) ov
    (range_subset_iff.mpr (fun x => h.2.2.2 1 x))
  obtain ⟨G,g,eq,_⟩ := append h j
  refine ⟨G,g,?_,fun x => by rw [eq]; exact avoid x⟩
  rw [show (fun x => G (1,x)) = (fun x => J (1,x)) from funext eq]
  exact dj 1
/-- If smoothness is given only on the original collar, shrink the stationary
region inside it while still fixing a neighborhood of the whole boundary. -/
theorem shrinkCollar (P M : Space) [CompactSpace P] (S : Set M)
    (low : AvoidanceSpec.LowDimensional P M S) (cl : IsClosed S)
    (ins : S ⊆ M.model.interior M) (f : P → M) (A : Set P) (V : Set M)
    (cf : Continuous f) (bd : P.model.boundary P ⊆ interior A)
    (disj : Disjoint A (f ⁻¹' S)) (df : ContMDiffOn P.model M.model ∞ f A)
    (ov : IsOpen V) (fv : range f ⊆ V) :
    ∃ C : Set P, IsClosed C ∧ P.model.boundary P ⊆ interior C ∧ C ⊆ interior A ∧
      ∃ H, Deformation P M f C (Prod.snd ⁻¹' V) H ∧
        Smooth P M (fun x => H (1,x)) ∧ ∀ x, H (1,x) ∉ S := by
  obtain ⟨W,ow,bw,wa⟩ := normal_exists_closure_subset
    (P.model.isClosed_boundary (n := ∞) (by simp)) isOpen_interior bd
  exact ⟨closure W,isClosed_closure,bw.trans (interior_maximal subset_closure ow),wa,
    continuousAvoidance P M S low cl ins f _ V cf isClosed_closure (bw.trans subset_closure)
      (disj.mono_left (wa.trans interior_subset))
      ⟨_,isOpen_interior,wa,df.mono interior_subset⟩ ov fv⟩


open SmoothManifolds.TransverseHomotopyData SmoothManifolds.TransverseHomotopy
private abbrev Half := SmoothManifolds.ModelData.ModelSpace 1 .halfSpace
private abbrev Line := Fin 1 → ℝ
private def halfModel : ModelWithCorners ℝ Line Half where
  toFun := Subtype.val
  invFun x := ⟨fun i => max (x i) 0, le_max_right (x 0) 0⟩
  source := univ
  target := {x | 0 ≤ x 0}
  map_source' x _ := x.property
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    ext i
    rw [Subsingleton.elim i 0]
    exact max_eq_left x.property
  right_inv' x hx := by
    funext i
    rw [Subsingleton.elim i 0]
    exact max_eq_left hx
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [Subtype.range_val]
    change Convex ℝ {x : Line | 0 ≤ x 0}
    exact convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  nonempty_interior' := by
    rw [Subtype.range_val]
    exact ⟨fun _ => 1, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply (0 : Fin 1))).mem_nhds
        (show (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) 0 by norm_num)) (fun x h => show 0 ≤ x 0 from le_of_lt h))⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := (continuous_pi fun i => (continuous_apply i).max continuous_const).subtype_mk _

private abbrev intervalCharts : ChartedSpace Half unitInterval where
  atlas := intervalAtlas
  chartAt x := (intervalAtlas_isContDiffAtlas.1 x).choose
  mem_chart_source x := (intervalAtlas_isContDiffAtlas.1 x).choose_spec.2
  chart_mem_atlas x := (intervalAtlas_isContDiffAtlas.1 x).choose_spec.1

private theorem intervalRegular :
    letI := intervalCharts
    IsManifold halfModel ∞ unitInterval := by
  let := intervalCharts
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have affine : ContDiff ℝ ∞ (fun x : Line => 1 - x) := contDiff_const.sub contDiff_id
  have swap (c d : OpenPartialHomeomorph unitInterval Half)
      (eq : ∀ x, halfModel (d x) = 1 - halfModel (c x)) :
      ContDiffOn ℝ ∞ (halfModel ∘ (c.symm.trans d) ∘ halfModel.symm)
        (halfModel.symm ⁻¹' (c.symm.trans d).source ∩ range halfModel) := by
    apply affine.contDiffOn.congr
    rintro _ ⟨h, z, rfl⟩
    rw [mem_preimage,halfModel.left_inv] at h
    simp only [Function.comp_apply,halfModel.left_inv, OpenPartialHomeomorph.trans_apply,
      eq,c.right_inv h.1]
  change e = intervalLeftChart ∨ e = intervalRightChart at he
  change e' = intervalLeftChart ∨ e' = intervalRightChart at he'
  rcases he with rfl|rfl <;> rcases he' with rfl|rfl
  · exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1
  · exact swap _ _ (fun _ => rfl)
  · apply swap
    intro x
    change _ = (1 : Line) - (1 - halfModel (intervalLeftChart x))
    rw [sub_sub_cancel]
  · exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1

private abbrev segmentSpace : Space where
  dim := 1
  kind := .halfSpace
  carrier := unitInterval
  presentation := intervalManifold
  model := halfModel
  inclusion _ := rfl
  charts := intervalCharts
  compatible := intervalAtlas_subset _ rfl
  regular := intervalRegular

private theorem flatten :
    ∃ r : unitInterval → unitInterval, Continuous r ∧
      r =ᶠ[𝓝 0] (fun _ => 0) ∧ r =ᶠ[𝓝 1] (fun _ => 1) := by
  let a : unitInterval := ⟨1/3, by constructor <;> norm_num⟩
  let b : unitInterval := ⟨2/3, by constructor <;> norm_num⟩
  have ha : 0 < a := by change (0 : ℝ) < 1/3; norm_num
  have hb : b < 1 := by change (2 : ℝ)/3 < 1; norm_num
  have hab : a < b := by change (1 : ℝ)/3 < 2/3; norm_num
  obtain ⟨g,g₀,g₁,hg⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_Iic (a := a)) (isClosed_Ici (a := b))
    (disjoint_left.mpr fun _ h k => hab.not_ge (le_trans k h))
  refine ⟨fun x => ⟨g x,hg x⟩,g.continuous.subtype_mk _,?_,?_⟩
  · filter_upwards [gt_mem_nhds ha] with x hx
    exact Subtype.ext (g₀ (le_of_lt hx))
  · filter_upwards [lt_mem_nhds hb] with x hx
    exact Subtype.ext (g₁ (le_of_lt hx))

theorem boundaryPath : AvoidanceSpec.boundaryPath := by
  intro M V ov f cf fv
  obtain ⟨r,cr,h₀,h₁⟩ := flatten
  let C : Set unitInterval := {0,1}
  let O : Set (unitInterval × M) := Prod.snd ⁻¹' V
  let H := fun p : unitInterval × unitInterval => f (Icc.convexComb p.2 (r p.2) p.1)
  have h : Deformation segmentSpace M f C O H := by
    refine ⟨cf.comp (Icc.continuous_convexComb_prod.comp
      (continuous_snd.prodMk ((cr.comp continuous_snd).prodMk continuous_fst))),
      fun x => congrArg f (Icc.convexComb_zero _ _),?_,fun t x => fv ⟨_,rfl⟩⟩
    intro t (x : unitInterval) hx
    have eq : r x = x := by
      rcases (show x = 0 ∨ x = 1 from hx) with rfl|rfl
      · exact h₀.eq_of_nhds
      · exact h₁.eq_of_nhds
    change f (Icc.convexComb x (r x) t) = f x
    rw [eq,Icc.convexComb_eq]
  let g := fun x : unitInterval => H (1,x)
  have eg (x) : g x = f (r x) := congrArg f (Icc.convexComb_one _ _)
  let D := {x | ∃ y : unitInterval, r =ᶠ[𝓝 x] (fun _ => y)}
  have od : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy⟩
    exact Filter.mem_of_superset (eventually_eventually_nhds.mpr hy) (fun _ h => ⟨y,h⟩)
  have cd : C ⊆ D := by
    rintro x (rfl|hx)
    · exact ⟨0,h₀⟩
    · rw [mem_singleton_iff.mp hx]
      exact ⟨1,h₁⟩
  let _ : ChartedSpace Half unitInterval := intervalCharts
  have dg : ContMDiffOn segmentSpace.model M.model ∞ g D := by
    rintro x ⟨y,hy⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := f y)).congr_of_eventuallyEq
    filter_upwards [hy] with z hz
    exact (eg z).trans (congrArg f hz)
  let _ : CompactSpace segmentSpace := inferInstanceAs (CompactSpace unitInterval)
  obtain ⟨J,j,dj⟩ := Position.smoothing segmentSpace M g C O
    (h.1.comp (continuous_const.prodMk continuous_id))
    ((finite_singleton (1 : unitInterval)).insert 0).isClosed ⟨D,od,cd,dg⟩ (ov.preimage continuous_snd) (h.2.2.2 1)
  obtain ⟨G,k,e,_⟩ := append h j
  refine ⟨G,k.1,k.2.1,fun t => ⟨k.2.2.1 t 0 (Or.inl rfl), k.2.2.1 t 1 (Or.inr rfl)⟩,
    k.2.2.2,?_⟩
  apply (GEO12.Support.AtlasComparison.maps segmentSpace M (fun x => G (1,x))).mp
  rw [show (fun x => G (1,x)) = (fun x => J (1,x)) from funext e]
  exact dj

end IndexGeometry.TOP08.Avoidance
