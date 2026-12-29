import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyGenerators
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyCone
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_01
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Convex.Combination

noncomputable section
open scoped Pointwise RealInnerProductSpace
universe u
namespace A056.Geometry
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev LiftE (E : Type u) := WithLp 2 (E × ℝ)
private def pair (x : E) (t : ℝ) : LiftE E := WithLp.toLp 2 (x,t)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem pair_ext {x y : LiftE E} (h : x.fst = y.fst) (k : x.snd = y.snd) :
    x = y := congrArg (WithLp.toLp 2) (Prod.ext h k : x.ofLp = y.ofLp)

private theorem slice_eq (S : Set (LiftE E)) (V W : Set E)
    (hn : ∀ z ∈ S, 0 ≤ z.snd)
    (hp : ∀ z ∈ S, 0 < z.snd → z.snd⁻¹ • z.fst ∈ V)
    (hz : ∀ z ∈ S, ¬0 < z.snd → z.fst ∈ W)
    (hv : ∀ v ∈ V, pair v 1 ∈ PointedCone.hull ℝ S)
    (hw : ∀ w ∈ W, pair w 0 ∈ PointedCone.hull ℝ S) :
    {x | pair x 1 ∈ PointedCone.hull ℝ S} =
      convexHull ℝ V + (PointedCone.hull ℝ W : Set E) := by
  classical
  let C := PointedCone.hull ℝ S
  ext x
  rw [Set.mem_add]
  constructor
  · intro hx
    obtain ⟨t,c,hs,hc,he⟩ := (VariationalNotes.ConvexGeometry.conicHull_description S (pair x 1)).mp hx
    have h₁ := congrArg (WithLp.sndₗ 2 ℝ E ℝ) he
    have h₂ := congrArg (WithLp.fstₗ 2 ℝ E ℝ) he
    rw [map_sum] at h₁ h₂
    change ∑ z ∈ t, c z * z.snd = 1 at h₁
    change ∑ z ∈ t, c z • z.fst = x at h₂
    let p := fun z : LiftE E => 0 < z.snd
    have ht : ∑ z ∈ t.filter p, c z * z.snd = 1 := by
      rw [← h₁]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z h ht'
      have h0 : z.snd = 0 := le_antisymm
        (le_of_not_gt fun hg => ht' (Finset.mem_filter.mpr ⟨h,hg⟩)) (hn z (hs h))
      rw [h0, mul_zero]
    refine ⟨_, ?_, _, ?_, (Finset.sum_filter_add_sum_filter_not t p
      (fun z => c z • z.fst)).trans h₂⟩
    · have H := (convex_convexHull ℝ V).sum_mem
        (z := fun z : LiftE E => z.snd⁻¹ • z.fst)
        (w := fun z => c z * z.snd)
        (fun z h => mul_nonneg (hc z (Finset.mem_filter.mp h).1)
          (hn z (hs (Finset.mem_filter.mp h).1))) ht
        (fun z h => subset_convexHull ℝ V
          (hp z (hs (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2))
      convert H using 1
      apply Finset.sum_congr rfl
      intro z h
      have hh : 0 < z.snd := (Finset.mem_filter.mp h).2
      rw [← mul_smul, mul_assoc, mul_inv_cancel₀ hh.ne', mul_one]
    · apply (PointedCone.hull ℝ W).sum_mem
      intro z h
      obtain ⟨h,hnp⟩ := Finset.mem_filter.mp h
      exact PointedCone.smul_mem _ (hc z h) (PointedCone.subset_hull (hz z (hs h) hnp))
  · rintro ⟨v,hv',w,hw',rfl⟩
    have hcv : Convex ℝ {y : E | pair y 1 ∈ C} := by
      intro a ha b hb r s hr hss hrs
      have eq : pair (r • a + s • b) 1 = r • pair a 1 + s • pair b 1 :=
        pair_ext rfl (by simp [pair, hrs])
      change pair _ _ ∈ C
      rw [eq]
      exact C.add_mem (PointedCone.smul_mem C hr ha) (PointedCone.smul_mem C hss hb)
    have h1 : pair v 1 ∈ C := convexHull_min (fun y h => hv y h) hcv hv'
    let D : PointedCone ℝ E :=
      { carrier := {y | pair y 0 ∈ C}
        zero_mem' := C.zero_mem
        add_mem' := by
          intro a b ha hb
          change pair (a+b) 0 ∈ C
          rw [show pair (a+b) 0 = pair a 0 + pair b 0 from pair_ext rfl (by simp [pair])]
          exact C.add_mem ha hb
        smul_mem' := by
          intro r a ha
          change pair (r.val • a) 0 ∈ C
          rw [show pair (r.val • a) 0 = r.val • pair a 0 from pair_ext rfl (by simp [pair])]
          exact PointedCone.smul_mem C r.property ha }
    have hD : PointedCone.hull ℝ W ≤ D := Submodule.span_le.mpr fun _ h => hw _ h
    change pair (v+w) 1 ∈ C
    rw [show pair (v+w) 1 = pair v 1 + pair w 0 from pair_ext rfl (by simp [pair])]
    exact C.add_mem h1 (hD hw')

variable [FiniteDimensional ℝ E]

theorem isPolyhedron_convexHull_add_conicHull {V W : Set E} (hv : V.Finite) (hw : W.Finite) :
    IsPolyhedron (convexHull ℝ V + (PointedCone.hull ℝ W : Set E)) := by
  let S := (fun v => pair v 1) '' V ∪ (fun w => pair w 0) '' W
  have hs : S.Finite := (hv.image _).union (hw.image _)
  have eq := slice_eq S V W
    (by rintro _ (⟨v,_,rfl⟩ | ⟨w,_,rfl⟩) <;> simp [pair])
    (by rintro _ (⟨v,h,rfl⟩ | ⟨w,h,rfl⟩) <;> simp [pair, h])
    (by rintro _ (⟨v,h,rfl⟩ | ⟨w,h,rfl⟩) <;> simp [pair, h])
    (fun v h => PointedCone.subset_hull (Or.inl ⟨v,h,rfl⟩))
    (fun w h => PointedCone.subset_hull (Or.inr ⟨w,h,rfl⟩))
  rw [← eq]
  obtain ⟨ι,hi,a,b,ha⟩ := isPolyhedron_conicHull hs
  refine ⟨ι,hi,fun i => (a i).fst,fun i => b i - (a i).snd,?_⟩
  change {x | pair x 1 ∈ (PointedCone.hull ℝ S : Set (LiftE E))} = _
  rw [ha]
  ext x
  simp [rowPolyhedron, WithLp.prod_inner_apply, pair, Real.inner_apply, le_sub_iff_add_le]

theorem polyhedron_generators {P : Set E} (hP : IsPolyhedron P) :
    ∃ V W : Set E, V.Finite ∧ W.Finite ∧ (V = ∅ ↔ P = ∅) ∧
      P = convexHull ℝ V + (PointedCone.hull ℝ W : Set E) := by
  obtain ⟨ι,hi,a,b,rfl⟩ := hP
  let A : Option ι → LiftE E := fun i => Option.elim i (pair 0 (-1))
    (fun j => pair (a j) (-b j))
  let K := rowPolyhedron A (fun _ => 0)
  have hk : IsPolyhedron K := ⟨Option ι,inferInstance,A,fun _ => 0,rfl⟩
  have hz : 0 ∈ K := fun i => by simp
  have hm : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ K, t • z ∈ K := by
    intro t ht z h i
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht (h i)
  obtain ⟨S,hs,he⟩ := (polyhedralCone_iff hz hm).mp hk
  have hn : ∀ z ∈ S, 0 ≤ z.snd := by
    intro z h
    have hK : z ∈ K := he.symm ▸ (show z ∈ (PointedCone.hull ℝ S : Set _) from
      PointedCone.subset_hull h)
    simpa [A, pair, WithLp.prod_inner_apply, Real.inner_apply] using hK none
  let V := (fun z : LiftE E => z.snd⁻¹ • z.fst) '' {z ∈ S | 0 < z.snd}
  let W := (fun z : LiftE E => z.fst) '' {z ∈ S | ¬0 < z.snd}
  have eq : rowPolyhedron a b = convexHull ℝ V + (PointedCone.hull ℝ W : Set E) := by
    have hsli := slice_eq S V W hn
      (fun z h hp => ⟨z,⟨h,hp⟩,rfl⟩) (fun z h hp => ⟨z,⟨h,hp⟩,rfl⟩)
      (by
        rintro _ ⟨z,⟨h,hp⟩,rfl⟩
        rw [show pair (z.snd⁻¹ • z.fst) 1 = z.snd⁻¹ • z from
          pair_ext rfl (by simp [pair, hp.ne'])]
        exact PointedCone.smul_mem _ (inv_pos.mpr hp).le (PointedCone.subset_hull h))
      (by
        rintro _ ⟨z,⟨h,hp⟩,rfl⟩
        rw [show pair z.fst 0 = z from pair_ext rfl (le_antisymm (hn z h) (le_of_not_gt hp))]
        exact PointedCone.subset_hull h)
    rw [← hsli]
    change _ = {x | pair x 1 ∈ (PointedCone.hull ℝ S : Set (LiftE E))}
    rw [← he]
    ext x
    simp [K, rowPolyhedron, Option.forall, A, pair, WithLp.prod_inner_apply,
      Real.inner_apply, ← sub_eq_add_neg, sub_nonpos]
  refine ⟨V,W,(hs.sep _).image _,(hs.sep _).image _,?_,eq⟩
  rw [eq]
  constructor
  · intro h
    simp [h]
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro v hv
    have hx : v + 0 ∈ convexHull ℝ V + (PointedCone.hull ℝ W : Set E) :=
      Set.mem_add.mpr ⟨v,subset_convexHull ℝ V hv,0,(PointedCone.hull ℝ W).zero_mem,rfl⟩
    rw [h] at hx
    exact hx

end A056.Geometry
