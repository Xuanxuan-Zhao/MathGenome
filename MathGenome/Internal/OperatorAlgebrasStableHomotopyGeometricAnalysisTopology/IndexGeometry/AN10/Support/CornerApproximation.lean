import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CornerApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FiniteCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StableData
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace IndexGeometry.AN10.CornerApproximation
open StableData.Spec Compacts.Spec Filter Topology
open scoped CStarAlgebra
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

def ramp (t : ℝ) := max 0 (min 1 (2*t - 1/2))

lemma ramp_cont : Continuous ramp := by unfold ramp; fun_prop

def gap : Set ℝ := Set.Iio (1/4) ∪ Set.Ioi (3/4)

section
variable {D F : Type*} [CStarAlgebra D] [CStarAlgebra F]

def sym (x : D) : D := selfAdjointPart ℝ x

lemma sym_cont : Continuous (sym : D → D) := by
  change Continuous (fun x : D => (⅟2 : ℝ) • (x + star x))
  fun_prop

def retract (x : D) := cfc ramp (sym x)

lemma ret_cont : Continuous (retract : D → D) :=
  Continuous.cfc_of_mem_nhdsSet (s := Set.univ) ramp univ_mem sym_cont
    (fun x => (selfAdjointPart ℝ x).property) ramp_cont.continuousOn

lemma ret_map (g : D →⋆ₐ[ℂ] F) (x : D) : g (retract x) = retract (g x) := by
  have hs : g (sym x) = sym (g x) := by
    change g.restrictScalars ℝ (sym x) = _
    simp only [sym, selfAdjointPart_apply_coe, map_smul, map_add, map_star]
    rfl
  have ha : IsSelfAdjoint (sym x) := (selfAdjointPart ℝ x).property
  unfold retract
  rw [g.map_cfc ramp _ ramp_cont.continuousOn (by fun_prop) ha (ha.map g), hs]

def region (D : Type*) [CStarAlgebra D] :=
  {x : D | gap ∈ 𝓝ˢ (spectrum ℝ (sym x))}

lemma region_open : IsOpen (region D) :=
  ((upperHemicontinuous_spectrum ℝ D).isOpen gap).preimage sym_cont

lemma fixed {x : D} (h : star x = x) (hi : x * x = x) :
    x ∈ region D ∧ retract x = x := by
  have ha : IsSelfAdjoint x := h
  have he : sym x = x := ha.coe_selfAdjointPart_apply ℝ
  have hs := IsIdempotentElem.spectrum_subset ℝ (show IsIdempotentElem x from hi)
  constructor
  · change gap ∈ 𝓝ˢ (spectrum ℝ (sym x))
    rw [he]
    apply (show IsOpen gap from isOpen_Iio.union isOpen_Ioi).mem_nhdsSet.mpr
    intro t ht
    rcases hs ht with h0 | h1
    · left; rw [h0]; norm_num
    · right; rw [Set.mem_singleton_iff.mp h1]; norm_num
  · unfold retract
    rw [he]
    refine (cfc_congr (g := id) ?_).trans (cfc_id ℝ x ha)
    intro t ht
    rcases hs ht with h0 | h1
    · rw [h0]; norm_num [ramp]
    · rw [Set.mem_singleton_iff.mp h1]; norm_num [ramp]

lemma ret_proj {x : D} (h : x ∈ region D) :
    star (retract x) = retract x ∧ retract x * retract x = retract x := by
  refine ⟨cfc_predicate ramp (sym x), ?_⟩
  unfold retract
  rw [← cfc_mul _ _ _ ramp_cont.continuousOn ramp_cont.continuousOn]
  apply cfc_congr
  intro t ht
  have ht' : t ∈ gap := subset_of_mem_nhdsSet h ht
  rcases ht' with hl | hr
  · change t < 1/4 at hl
    have he : ramp t = 0 := max_eq_left (min_le_of_right_le (by linarith))
    simp [he]
  · change 3/4 < t at hr
    have he : ramp t = 1 := by unfold ramp; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [he]
end

variable (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ)
abbrev X := AugMat (B A) n
abbrev Y := Mat (B A) n

def part (x : X A n) : Y A n := x.map (fun a => a.snd)
def liftMat : Y A n →⋆ₙₐ[ℂ] X A n := CStarMatrix.mapₙₐ (Star.Spec.inclusion (B A))

lemma part_cont : Continuous (part A n) := by
  change Continuous (fun x : X A n => fun i j => (x i j).snd)
  exact continuous_pi fun i => continuous_pi fun j =>
    Unitization.continuous_snd.comp ((continuous_apply j).comp (continuous_apply i))

lemma part_add (x : X A n) (y : Y A n) :
    part A n (x + liftMat A n y) = part A n x + y := by
  apply CStarMatrix.ext
  intro i j
  rfl

lemma scalar_add (x : X A n) (y : Y A n) :
    scalarPart (B A) (x + liftMat A n y) = scalarPart (B A) x := by
  apply CStarMatrix.ext
  intro i j
  change (x i j).fst + 0 = (x i j).fst
  simp

lemma ret_corner (m : ℕ) (hm : 0 < m) (x : X A n) (hx : Spec.InCorner A m x) :
    Spec.InCorner A m (retract x) := by
  letI := CStarAlgebra.spectralOrder (Unitization ℂ (B A))
  letI := CStarAlgebra.spectralOrderedRing (Unitization ℂ (B A))
  obtain ⟨E,hc,he,_⟩ := FiniteCorners.comparison A n m hm
  letI := hc
  let y : E := ⟨x,(he x).mpr hx⟩
  apply (he _).mp
  have hr : E.subtype (retract y) = retract x := ret_map (D := ↥E) (F := X A n) E.subtype y
  rw [← hr]
  exact (retract y).property

def aug : X A n →⋆ₐ[ℂ] Mat ℂ n :=
  FiniteCorners.onMat n ({ Unitization.fstHom ℂ (B A) with
    map_star' := fun x => Unitization.fst_star x } : Unitization ℂ (B A) →⋆ₐ[ℂ] ℂ)

lemma ret_scalar (x : X A n) (h : star x = x) (hi : x * x = x)
    (y : X A n) (hy : scalarPart (B A) y = scalarPart (B A) x) :
    scalarPart (B A) (retract y) = scalarPart (B A) x := by
  letI := CStarAlgebra.spectralOrder (Unitization ℂ (B A))
  letI := CStarAlgebra.spectralOrderedRing (Unitization ℂ (B A))
  letI := CStarAlgebra.spectralOrder ℂ
  letI := CStarAlgebra.spectralOrderedRing ℂ
  change aug A n y = aug A n x at hy
  change aug A n (retract y) = aug A n x
  rw [ret_map, hy, ← ret_map, (fixed h hi).2]

/-- A compact path admits one straight compression inside any prescribed
open neighborhood. Postcomposition with r restores the defining equation. -/
lemma family (R : X A n → Prop) (O : Set (X A n)) (r : X A n → X A n)
    (ho : IsOpen O) (hr : Continuous r)
    (hfix : ∀ x, R x → x ∈ O ∧ r x = x)
    (hgood : ∀ x, R x → ∀ y ∈ O, scalarPart (B A) y = scalarPart (B A) x → R (r y))
    (hmem : ∀ m, 0 < m → ∀ x : X A n, Spec.InCorner A m x → Spec.InCorner A m (r x))
    (f : unitInterval → X A n) (hf : Continuous f) (hR : ∀ t, R (f t)) (k : ℕ) :
    ∃ m, 0 < m ∧ ∃ H : unitInterval × unitInterval → X A n,
      Continuous H ∧ (∀ s t, R (H (s,t))) ∧
      (∀ t, H (0,t) = f t) ∧ (∀ t, Spec.InCorner A m (H (1,t))) ∧
      ∀ s t, Spec.InCorner A k (f t) → H (s,t) = f t := by
  letI := CStarAlgebra.spectralOrder (B A)
  letI := CStarAlgebra.spectralOrderedRing (B A)
  letI := CStarAlgebra.spectralOrder (Unitization ℂ (B A))
  letI := CStarAlgebra.spectralOrderedRing (Unitization ℂ (B A))
  have hl : Isometry (liftMat A n) := by
    apply NonUnitalStarAlgHom.isometry
    intro x y e
    apply CStarMatrix.ext
    intro i j
    exact Unitization.inr_injective (R := ℂ) (congrArg (fun z : X A n => z i j) e)
  obtain ⟨δ,hδ,hd⟩ := (isCompact_range hf).exists_thickening_subset_open ho
    (by rintro _ ⟨t,rfl⟩; exact (hfix _ (hR t)).1)
  obtain ⟨c,_,hc,hcfix,hu⟩ := FiniteCorners.compression A n
  let g := part A n ∘ f
  have hg : Continuous g := (part_cont A n).comp hf
  obtain ⟨m,hm,hk,hclose⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop k).and
    (Metric.tendstoUniformlyOn_iff.mp (hu _ (isCompact_range hg)) δ hδ))).exists
  let d := fun t => c m (g t) - g t
  let L := fun z : unitInterval × unitInterval =>
    f z.2 + liftMat A n ((z.1.val : ℂ) • d z.2)
  have hL : Continuous L := by
    have hd' : Continuous d := ((c m).continuous.comp hg).sub hg
    exact (hf.comp continuous_snd).add (hl.continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        (hd'.comp continuous_snd)))
  have inside (s t : unitInterval) : L (s,t) ∈ O := by
    apply hd
    refine Metric.mem_thickening_iff.mpr ⟨f t, Set.mem_range_self t, ?_⟩
    change dist (f t + liftMat A n ((s.val : ℂ) • d t)) (f t) < δ
    rw [dist_eq_norm, add_sub_cancel_left, hl.norm_map_of_map_zero (map_zero _), norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.property.2) ?_
    have h := hclose _ (Set.mem_range_self t)
    rw [dist_comm, dist_eq_norm] at h
    exact h
  refine ⟨m,hm,r ∘ L,hr.comp hL,fun s t => hgood _ (hR t) _ (inside s t)
    (scalar_add A n _ _),?_,?_,?_⟩
  · intro t
    simp [L, (hfix _ (hR t)).2]
  · intro t
    apply hmem m hm
    have he : part A n (L (1,t)) = c m (g t) := by
      simp only [L, show (1 : unitInterval).val = 1 from rfl, Complex.ofReal_one, one_smul, part_add, d]
      change g t + (c m (g t) - g t) = _
      abel
    intro i j
    change (part A n (L (1,t)) i j).val ∈ _
    rw [he]
    exact (hc m _ i j).2
  · intro s t ht
    have he : c m (g t) = g t := hcfix m _ fun i j => Compacts.nested A hk (ht i j)
    simp only [Function.comp_apply, L,d,he,sub_self,smul_zero,map_zero,add_zero,(hfix _ (hR t)).2]

lemma approx_of_retraction (R : X A n → Prop) (O : Set (X A n)) (r : X A n → X A n)
    (ho : IsOpen O) (hr : Continuous r)
    (hfix : ∀ x, R x → x ∈ O ∧ r x = x)
    (hgood : ∀ x, R x → ∀ y ∈ O, scalarPart (B A) y = scalarPart (B A) x → R (r y))
    (hmem : ∀ m, 0 < m → ∀ x : X A n, Spec.InCorner A m x → Spec.InCorner A m (r x))
    : Spec.Approx A R := by
  have h := family A n R O r ho hr hfix hgood hmem
  constructor
  · intro x hx
    obtain ⟨m,hm,H,hH,hR,h0,h1,_⟩ := h (fun _ => x) continuous_const (fun _ => hx) 0
    exact ⟨m,hm,H (1,0),h1 0,fun s => H (s,0),
      hH.comp (continuous_id.prodMk continuous_const), h0 0, rfl, fun s => hR s 0⟩
  · intro f hf hfR a b ha hb
    obtain ⟨m,hm,H,hH,hR,h0,h1,hend⟩ := h f hf hfR (max a b)
    refine ⟨m,hm,H,hH,hR,h0,h1,fun s => ⟨hend s 0 ?_,hend s 1 ?_⟩⟩
    · exact fun i j => Compacts.nested A (le_max_left a b) (ha i j)
    · exact fun i j => Compacts.nested A (le_max_right a b) (hb i j)

theorem invertibles : Spec.InvertiblesApprox.{u} := by
  intro A _ n
  letI := CStarAlgebra.spectralOrder (Unitization ℂ (B A))
  letI := CStarAlgebra.spectralOrderedRing (Unitization ℂ (B A))
  exact approx_of_retraction A n _ {x | IsUnit x} id Units.isOpen continuous_id
    (fun _ hx => ⟨hx.1,rfl⟩) (fun _ hx _ hy e => ⟨hy,e.trans hx.2⟩)
    (fun _ _ _ hx => hx)

theorem projections : Spec.ProjectionsApprox.{u} := by
  intro A _ n P
  letI := CStarAlgebra.spectralOrder (Unitization ℂ (B A))
  letI := CStarAlgebra.spectralOrderedRing (Unitization ℂ (B A))
  refine approx_of_retraction A n _ (region _) retract region_open ret_cont
    (fun _ hx => fixed hx.1.1 hx.1.2) ?_ (ret_corner A n)
  intro x hx y hy e
  exact ⟨ret_proj hy,(ret_scalar A n x hx.1.1 hx.1.2 y e).trans hx.2⟩

end IndexGeometry.AN10.CornerApproximation
