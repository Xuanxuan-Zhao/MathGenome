import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GContactNecessary
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GContactSeparation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_02
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology ENNReal
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem det_increases {A : V →ₗ[ℝ] V} (ha : A.IsSymmetric)
    (ht : 0 < LinearMap.trace ℝ V A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < LinearMap.det (LinearMap.id + t • A) := by
  let a := ha.eigenvalues rfl
  have hp : 0 < ∑ i, a i := by
    rw [ha.trace_eq_sum_eigenvalues rfl] at ht
    simpa using ht
  have hd : HasDerivAt (fun t : ℝ => ∏ i, (1 + t * a i)) (∑ i, a i) 0 := by
    have h (i) (_ : i ∈ Finset.univ) :
        HasDerivAt (fun t : ℝ => 1 + t * a i) (a i) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (a i)).const_add 1
    simpa using HasDerivAt.fun_finsetProd h
  filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually
    (lt_mem_nhds hp), self_mem_nhdsWithin] with t h ht'
  rw [← LinearMap.det_toMatrix (ha.eigenvectorBasis rfl).toBasis,
    map_add, map_smul, LinearMap.toMatrix_id, ha.toMatrix_eigenvectorBasis rfl,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.det_diagonal]
  rw [slope_def_field, sub_zero] at h
  simpa [a] using sub_pos.mp ((div_pos_iff_of_pos_right (show 0 < t from ht')).mp h)

private theorem uniform_linear {X : Type u} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ S, f x ≤ 0) (hact : ∀ x ∈ S, f x = 0 → g x < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S, f x + t * g x ≤ 0 := by
  let U := {p : ℝ × X | g p.2 < 0 ∨ f p.2 + p.1 * g p.2 < 0}
  have ho : IsOpen U := (isOpen_lt (hg.comp continuous_snd) continuous_const).union
    (isOpen_lt ((hf.comp continuous_snd).add
      (continuous_fst.mul (hg.comp continuous_snd))) continuous_const)
  have hh : ({0} : Set ℝ) ×ˢ S ⊆ U := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 0), hx⟩
    rcases (h x hx).eq_or_lt with he | hl
    · exact Or.inl (hact x hx he)
    · exact Or.inr (by simpa using hl)
  obtain ⟨u,w,hu,_,hz,hw,huv⟩ := generalized_tube_lemma isCompact_singleton hs ho hh
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hz (mem_singleton 0))),
    self_mem_nhdsWithin] with t ht ht' x hx
  rcases huv (mk_mem_prod ht (hw hx)) with hg' | hl
  · exact add_nonpos (h x hx) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht') hg'.le)
  · exact hl.le

private theorem ball_norm {x : V} : x ∈ unitBody V ↔ ‖x‖ ≤ 1 := by
  change x ∈ Metric.closedBall (0 : V) 1 ↔ _
  simp [Metric.mem_closedBall]

private theorem active_eq {x u : V} (hx : x ∈ unitBody V) (hu : ‖u‖ = 1)
    (he : 1 ≤ ⟪x,u⟫) : x = u := by
  have hh := norm_sub_sq_real x u
  rw [hu] at hh
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (x-u), norm_nonneg x, ball_norm.mp hx]

private theorem contact_of_bound {K : ConvexBody V} {u : V} (hu : ‖u‖ = 1)
    (hk : u ∈ K) (hb : ∀ x ∈ K, ⟪x,u⟫ ≤ 1) : IsContact K u := by
  refine ⟨hu, subset_closure hk, fun hi => ?_⟩
  have hc : Continuous (fun r : ℝ => r • u) := continuous_id.smul continuous_const
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 1, r • u ∈ (K : Set V) :=
    (hc.continuousWithinAt (x := 1) (s := Ioi 1)).eventually
      (mem_interior_iff_mem_nhds.mp (by simpa using hi))
  obtain ⟨r,hr,hr'⟩ := (hh.and self_mem_nhdsWithin).exists
  have := hb _ hr
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at this
  exact (not_lt_of_ge (by simpa using this : r ≤ 1)) hr'

theorem inscribed_contact_iff {K : ConvexBody V} (hK : IsFullBody K)
    (hb : unitBody V ≤ K) {u : V} (hu : ‖u‖ = 1) :
    IsContact K u ↔ bodySupport K u = 1 := by
  constructor
  · intro h
    have ho : IsOpen (↑(affineSpan ℝ (K : Set V)) : Set V) := by
      rw [K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hK.2,
        AffineSubspace.top_coe]
      exact isOpen_univ
    have hn : u ∉ intrinsicInterior ℝ (K : Set V) := by
      intro hi
      apply h.2.2
      exact interior_maximal (image_preimage_subset _ _ |>.trans' (image_mono interior_subset))
        (ho.isOpenMap_subtype_val _ isOpen_interior) hi
    obtain ⟨w,_,hw,hs,_⟩ := relativeBoundary_unit_support K.nonempty K.convex u ⟨h.2.1,hn⟩
    have he := hs w (hb (ball_norm.mpr hw.le))
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hw, real_inner_comm u w] at he
    have e := active_eq (ball_norm.mpr hu.le) hw (by linarith)
    subst w
    obtain ⟨x,hx,ex⟩ := (support_max K u).1
    have h1 := hs x hx
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, real_inner_comm] at h1
    have h2 := inner_le_bodySupport (K := K) (hb (ball_norm.mpr hu.le)) u
    rw [real_inner_self_eq_norm_sq, hu] at h2
    change ⟪x,u⟫ = _ at ex
    linarith
  · intro he
    exact contact_of_bound hu (hb (ball_norm.mpr hu.le))
      fun x hx => (inner_le_bodySupport hx u).trans_eq he

theorem enclosing_contact_iff {K : ConvexBody V} (hb : K ≤ unitBody V)
    {u : V} (hu : ‖u‖ = 1) : IsContact K u ↔ u ∈ K := by
  refine ⟨fun h => (closure_minimal (Subset.refl _) K.isClosed) h.2.1, fun h => contact_of_bound hu h ?_⟩
  exact fun x hx => (inner_le_bodySupport (K := unitBody V) (hb hx) u).trans_eq
    (support_unitBody u hu)

private theorem mem_of_unit_bounds (Y : ConvexBody V) (z : V)
    (h : ∀ u : V, ‖u‖ = 1 → ⟪z,u⟫ ≤ bodySupport Y u) : z ∈ Y := by
  let Z : ConvexBody V :=
    ⟨{z}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩
  have hz : Z ≤ Y := by
    apply (body_le_iff_unit_support Z Y).mpr
    intro u hu
    obtain ⟨x,hx,he⟩ := (support_max Z u).1
    change x = z at hx
    subst x
    exact he.ge.trans (h u hu)
  exact hz (show z ∈ Z from rfl)

/-- Test each point against each unit support direction. These constraints are
linear in the perturbation parameter even for the enclosing problem. -/
private theorem improving_map (X Y : ConvexBody V) (hxy : X ≤ Y)
    (A : V →ₗ[ℝ] V) (v : V) (ha : A.IsSymmetric) (ht : 0 < LinearMap.trace ℝ V A)
    (hact : ∀ x ∈ X, ∀ u : V, ‖u‖ = 1 → ⟪x,u⟫ = bodySupport Y u →
      ⟪v + A x,u⟫ < 0) :
    ∃ (T : V ≃ₗ[ℝ] V) (b : V), 1 < LinearMap.det T.toLinearMap ∧
      ∀ x ∈ X, b + T x ∈ Y := by
  let f := fun p : V × V => ⟪p.1,p.2⟫ - bodySupport Y p.2
  let g := fun p : V × V => ⟪v + A p.1,p.2⟫
  have hf : Continuous f := (continuous_fst.inner continuous_snd).sub
    ((continuous_bodySupport Y).comp continuous_snd)
  have hg : Continuous g := (continuous_const.add
    (A.continuous_of_finiteDimensional.comp continuous_fst)).inner continuous_snd
  have hs := X.isCompact.prod (isCompact_sphere (0 : V) 1)
  have h := uniform_linear hs hf hg
    (fun p hp => sub_nonpos.mpr (inner_le_bodySupport (K := Y) (hxy hp.1) _))
    (fun p hp e => hact _ hp.1 _ (by simpa [Metric.mem_sphere] using hp.2)
      (sub_eq_zero.mp e))
  obtain ⟨t,hd,hb⟩ := ((det_increases ha ht).and h).exists
  let T := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans hd)))
  refine ⟨T,t • v,by simpa only [T, LinearMap.coe_equivOfIsUnitDet] using hd,fun x hx => mem_of_unit_bounds Y _ fun u hu => ?_⟩
  have hh := hb (x,u) ⟨hx, by simpa [Metric.mem_sphere] using hu⟩
  simp only [T, LinearMap.equivOfIsUnitDet_apply]
  change ⟪t • v + (x + t • A x),u⟫ ≤ _
  simp only [f,g,inner_add_left,real_inner_smul_left] at hh ⊢
  linarith

variable [MeasurableSpace V] [BorelSpace V]

private theorem volume_affine (T : V ≃ₗ[ℝ] V) (b : V) (S : Set V) :
    volume ((fun x => b + T x) '' S) =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume S := by
  rw [← Measure.addHaar_image_linearMap, ← image_image, image_add_left, measure_preimage_add]
  rfl

private theorem volume_growth (T : V ≃ₗ[ℝ] V) (b : V) (S : Set V)
    (hd : 1 < LinearMap.det T.toLinearMap) (hs : volume (unitBody V : Set V) ≤ volume S) :
    volume (unitBody V : Set V) < volume ((fun x => b + T x) '' S) := by
  have hp : 0 < volume (unitBody V : Set V) :=
    Metric.measure_closedBall_pos volume (0 : V) zero_lt_one
  have hf := (unitBody V).isCompact.measure_lt_top (μ := volume)
  have he : 1 < ENNReal.ofReal |LinearMap.det T.toLinearMap| := by
    rw [abs_of_pos (zero_lt_one.trans hd), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hd) |>.mpr hd
  rw [volume_affine]
  exact lt_of_lt_of_le (by simpa using ENNReal.mul_lt_mul_left hp.ne' hf.ne he)
    (mul_le_mul_right hs _)

theorem contactNecessary (K : ConvexBody V)
    (h : IsJohnEllipsoid K (unitBody V : Set V) ∨ IsLoewnerEllipsoid K (unitBody V : Set V)) :
    HasContactDecomposition K := by
  by_contra hn
  have hc : IsCompact {x : V | IsContact K x} :=
    K.isCompact.of_isClosed_subset ((isClosed_eq continuous_norm continuous_const).inter
      isClosed_frontier) (fun _ hx => (closure_minimal (Subset.refl _) K.isClosed) hx.2.1)
  obtain ⟨A,v,ha,ht,hs⟩ := contactSeparation _ hc (fun _ h => h.1) hn
  have neg (x : V) (hx : IsContact K x) : ⟪v + A x,x⟫ < 0 := by
    rw [inner_add_left, real_inner_comm x (A x), add_comm]
    exact hs x hx
  rcases h with ⟨hK,_,hb,hm⟩ | ⟨_,_,hb,hm⟩
  · have act (x : V) (hx : x ∈ unitBody V) (u : V) (hu : ‖u‖ = 1)
        (he : ⟪x,u⟫ = bodySupport K u) : ⟪v + A x,u⟫ < 0 := by
      have hl := (body_le_iff_unit_support _ K).mp (show unitBody V ≤ K from hb) u hu
      rw [support_unitBody u hu, ← he] at hl
      obtain rfl := active_eq hx hu hl
      apply neg
      apply (inscribed_contact_iff hK hb hu).mpr
      rw [← he, real_inner_self_eq_norm_sq, hu, one_pow]
    obtain ⟨T,b,hd,hf⟩ := improving_map (unitBody V) K hb A v ha ht act
    exact (volume_growth T b _ hd (le_refl _)).not_ge
      (hm _ ⟨b,T,rfl⟩ (by rintro _ ⟨x,hx,rfl⟩; exact hf x hx))
  · have act (x : V) (hx : x ∈ K) (u : V) (hu : ‖u‖ = 1)
        (he : ⟪x,u⟫ = bodySupport (unitBody V) u) : ⟪v + A x,u⟫ < 0 := by
      rw [support_unitBody u hu] at he
      obtain rfl := active_eq (hb hx) hu he.ge
      exact neg x ((enclosing_contact_iff hb hu).mpr hx)
    obtain ⟨T,b,hd,hf⟩ := improving_map K (unitBody V) hb A v ha ht act
    let F := (fun x => b + T x) ⁻¹' (unitBody V : Set V)
    have hF : IsEllipsoid F := by
      refine ⟨T.symm (-b),T.symm,Set.ext fun x => ?_⟩
      constructor
      · intro hx
        exact ⟨b + T x,hx,by simp⟩
      · rintro ⟨y,hy,rfl⟩
        change b + T _ ∈ unitBody V
        simpa using hy
    have hv := volume_growth T b F hd (hm F hF (fun x hx => hf x hx))
    exact hv.not_ge (measure_mono (image_preimage_subset _ _))

end A056.Geometry
