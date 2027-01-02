import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseNested
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Tube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
noncomputable section
open Set Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.Collapse
open CollapseSpec

variable {X Y Z : Type*} {e : X → Y}

@[simp] theorem inside (he : Function.Injective e) (x : X) :
    inverse e (e x) = ↑x := by
  have h : ∃ z, e z = e x := ⟨x,rfl⟩
  rw [inverse, dite_eq_left h, he h.choose_spec]

theorem outside {y : Y} (hy : y ∉ range e) : inverse e y = ∞ := by
  rw [inverse, dite_eq_right (show ¬ ∃ x, e x = y from hy)]

theorem finite_iff (he : Function.Injective e) (y : Y) (x : X) :
    inverse e y = ↑x ↔ e x = y := by
  by_cases h : y ∈ range e
  · obtain ⟨z,rfl⟩ := h
    rw [inside he, OnePoint.coe_eq_coe, he.eq_iff, eq_comm]
  · rw [outside h]
    exact iff_of_false (OnePoint.infty_ne_coe _) (fun a => h ⟨x,a⟩)

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem inverse_continuous [T2Space Y] (he : IsOpenEmbedding e) :
    Continuous (inverse e) := by
  apply continuous_def.mpr
  intro U hU
  obtain ⟨hc,ho⟩ := OnePoint.isOpen_def.mp hU
  by_cases h : ∞ ∈ U
  · have eq : (inverse e ⁻¹' U)ᶜ = e '' ((↑) ⁻¹' U : Set X)ᶜ := by
      ext y
      by_cases hy : y ∈ range e
      · obtain ⟨x,rfl⟩ := hy
        rw [he.injective.mem_set_image, mem_compl_iff, mem_preimage, inside he.injective]
        rfl
      · exact iff_of_false (fun H => H (show inverse e y ∈ U by rw [outside hy]; exact h))
          (fun H => hy (image_subset_range _ _ H))
    exact isClosed_compl_iff.mp (eq ▸ ((hc h).image he.continuous).isClosed)
  · have eq : inverse e ⁻¹' U = e '' ((↑) ⁻¹' U : Set X) := by
      ext y
      by_cases hy : y ∈ range e
      · obtain ⟨x,rfl⟩ := hy
        rw [he.injective.mem_set_image, mem_preimage, inside he.injective]
        rfl
      · rw [mem_preimage, outside hy]
        exact iff_of_false h (fun H => hy (image_subset_range _ _ H))
    rw [eq]
    exact he.isOpenMap _ ho

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem compactified_eq (he : Function.Injective e) :
    collapse e = inverse (fun x => (↑(e x) : OnePoint Y)) := by
  funext p
  cases p with
  | infty =>
    exact (outside (fun ⟨x,h⟩ => OnePoint.coe_ne_infty (e x) h)).symm
  | coe y =>
    change inverse e y = _
    by_cases h : y ∈ range e
    · obtain ⟨x,rfl⟩ := h
      exact (inside he x).trans (inside (OnePoint.coe_injective.comp he) x).symm
    · rw [outside h, outside (e := fun x => (↑(e x) : OnePoint Y))
        (fun ⟨x,hx⟩ => h ⟨x,OnePoint.coe_injective hx⟩)]

theorem continuous_collapse [T2Space Y] [LocallyCompactSpace Y]
    (he : IsOpenEmbedding e) : Continuous (collapse e) := by
  rw [compactified_eq he.injective]
  exact inverse_continuous (OnePoint.isOpenEmbedding_coe.comp he)

theorem continuous_projection {T : Type*} [TopologicalSpace T] [CompactSpace T] :
    Continuous (OnePoint.map (Prod.snd : T × X → X)) := by
  apply OnePoint.continuous_map continuous_snd
  apply Filter.hasBasis_coclosedCompact.tendsto_right_iff.mpr
  rintro s ⟨hs,hc⟩
  apply Filter.hasBasis_coclosedCompact.mem_iff.mpr
  exact ⟨univ ×ˢ s, ⟨isClosed_univ.prod hs, isCompact_univ.prod hc⟩,
    fun p hp h => hp ⟨mem_univ _,h⟩⟩

theorem continuous_family {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [T2Space Y] (a : T → X → Y)
    (ha : IsOpenEmbedding (fun p : T × X => (p.1, a p.1 p.2))) :
    Continuous (fun p : T × Y => inverse (a p.1) p.2) := by
  refine (continuous_projection (X := X) (T := T) |>.comp
    (inverse_continuous ha)).congr ?_
  rintro ⟨t,y⟩
  have hi : Function.Injective (a t) := fun x z h =>
    congrArg Prod.snd (ha.injective (a₁ := (t,x)) (a₂ := (t,z)) (Prod.ext rfl h))
  change OnePoint.map Prod.snd (inverse _ (t,y)) = inverse (a t) y
  by_cases h : y ∈ range (a t)
  · obtain ⟨x,rfl⟩ := h
    rw [inside hi, inside ha.injective (t,x)]
    rfl
  · rw [outside h, outside (e := fun p : T × X => (p.1, a p.1 p.2)) (y := (t,y)) ?_]
    · rfl
    rintro ⟨⟨s,x⟩,hx⟩
    change (s,a s x) = (t,y) at hx
    cases hx
    exact h ⟨x,rfl⟩

theorem familyContinuous : CollapseSpec.familyContinuous := by
  intro A B _ _ _ _ a ha
  have h := continuous_family (fun t x => (↑(a t x) : OnePoint B))
    ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp ha)
  refine h.congr ?_
  rintro ⟨t,y⟩
  exact congrFun (compactified_eq (e := a t) (fun x z hx =>
    congrArg Prod.snd (ha.injective (a₁ := (t,x)) (a₂ := (t,z)) (Prod.ext rfl hx)))).symm y

section
omit [TopologicalSpace X] [TopologicalSpace Y]

theorem nested {j : Z → X} (he : Function.Injective e) (hj : Function.Injective j) :
    collapse (e ∘ j) = collapse j ∘ collapse e := by
  funext p
  cases p with
  | infty => rfl
  | coe y =>
    change inverse (e ∘ j) y = collapse j (inverse e y)
    by_cases h : y ∈ range e
    · obtain ⟨x,rfl⟩ := h
      rw [inside he]
      change _ = inverse j x
      by_cases hx : x ∈ range j
      · obtain ⟨z,rfl⟩ := hx
        exact (inside (he.comp hj) z).trans (inside hj z).symm
      · rw [outside hx, outside (e := e ∘ j) (fun ⟨z,hz⟩ => hx ⟨z,he hz⟩)]
    · rw [outside h, outside (e := e ∘ j) (fun ⟨z,hz⟩ => h ⟨j z,hz⟩)]
      rfl

theorem restriction {A : Type*} {j : A → Z} (he : Function.Injective e)
    (hj : Function.Injective j) (f : Z → Y) (g : A → X)
    (comm : ∀ x, f (j x) = e (g x)) (full : ∀ z, f z ∈ range e → z ∈ range j) (z : Z) :
    inverse e (f z) = OnePoint.map g (inverse j z) := by
  by_cases h : z ∈ range j
  · obtain ⟨x,rfl⟩ := h
    rw [comm, inside he, inside hj]
    rfl
  · rw [outside h, outside (mt (full z) h)]
    rfl

theorem pullback {A : Type*} {j : A → Z} (he : Function.Injective e)
    (hj : Function.Injective j) (f : Z → Y) (g : A → X)
    (comm : ∀ x, f (j x) = e (g x)) (full : ∀ z, f z ∈ range e → z ∈ range j) :
    collapse e ∘ OnePoint.map f = OnePoint.map g ∘ collapse j := by
  funext p
  cases p with
  | infty => rfl
  | coe z => exact restriction he hj f g comm full z
end

theorem isotopy {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] [LocallyCompactSpace B] (a : I → A → B)
    (ha : IsOpenEmbedding (fun p : I × A => (p.1, a p.1 p.2)))
    (f g : C(OnePoint B, OnePoint A))
    (hf : ⇑f = collapse (a 0)) (hg : ⇑g = collapse (a 1)) :
    f.HomotopicRel g {∞} := by
  refine ⟨{ toFun := family a
            continuous_toFun := familyContinuous a ha
            map_zero_left := fun y => congrFun hf.symm y
            map_one_left := fun y => congrFun hg.symm y
            prop' := ?_ }⟩
  rintro t _ rfl
  exact congrFun hf.symm ∞

variable {W V M : Type*} [TopologicalSpace W] [CompactSpace W] [TopologicalSpace V]
  [T2Space Y] [LocallyCompactSpace Y]

/-- A tube of a compact framed bordism need not respect time in the interior. -/
def bordism (b : W × V → I × Y) (hb : IsOpenEmbedding b) :
    C(I × OnePoint Y, OnePoint V) :=
  ⟨_, continuous_projection.comp (inverse_continuous
    ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp hb))⟩

theorem bordism_infty (b : W × V → I × Y) (hb : IsOpenEmbedding b) (t : I) :
    bordism b hb (t,∞) = ∞ := by
  let k : W × V → I × OnePoint Y := fun z => ((b z).1,↑(b z).2)
  change OnePoint.map Prod.snd (inverse k (t,∞)) = ∞
  have h : (t,∞) ∉ range k := fun ⟨z,hz⟩ =>
    OnePoint.coe_ne_infty _ (congrArg Prod.snd hz)
  rw [outside h]
  rfl

theorem bordism_slice (b : W × V → I × Y) (hb : IsOpenEmbedding b) (t : I)
    (a : M × V → Y) (ha : Function.Injective a) (i : M → W)
    (h : ∀ z : M × V, (t,a z) = b (i z.1,z.2))
    (ex : ∀ y, (t,y) ∈ range b → y ∈ range a) (p : OnePoint Y) :
    bordism b hb (t,p) = OnePoint.map Prod.snd (collapse a p) := by
  cases p with
  | infty => exact bordism_infty b hb t
  | coe y =>
    let k := (Prod.map (id : I → I) (OnePoint.some : Y → OnePoint Y)) ∘ b
    have hk : IsOpenEmbedding k :=
      (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp hb
    have eq := restriction hk.injective ha (fun y => (t,↑y))
      (fun z => (i z.1,z.2)) (fun z => congrArg (Prod.map id OnePoint.some) (h z))
      (fun y ⟨z,hz⟩ => ex y ⟨z, (IsOpenEmbedding.id.prodMap
        OnePoint.isOpenEmbedding_coe).injective hz⟩) y
    change OnePoint.map Prod.snd (inverse k (t,↑y)) = OnePoint.map Prod.snd (inverse a y)
    rw [eq]
    cases inverse a y <;> rfl

section Comparison
variable {A D : Type*} [TopologicalSpace A] [CompactSpace A]
  [TopologicalSpace D]

/-- Pinch the target before extending a local straightening to the whole space.
The exceptional compact set is the union of the two exterior images and the
image swept out by the boundary of the tube. -/
theorem local_comparison (Z : Set D) (d : D)
    (pinch : ∀ K : Set D, IsCompact K → Disjoint K Z →
      ∃ q : C(D,D), (ContinuousMap.id D).HomotopicRel q {d} ∧ ∀ y ∈ K, q y = d)
    (p : A) (f g : C(A,D)) (hf : f p = d) (hg : g p = d)
    (U : Set A) (hU : IsClosed U) (hp : p ∉ U)
    (ofF : ∀ x ∉ interior U, f x ∉ Z) (ofG : ∀ x ∉ interior U, g x ∉ Z)
    (H : I × A → D) (hc : ContinuousOn H (Prod.snd ⁻¹' U))
    (h0 : ∀ x ∈ U, H (0,x) = f x) (h1 : ∀ x ∈ U, H (1,x) = g x)
    (hb : ∀ t x, x ∈ frontier U → H (t,x) ∉ Z) :
    f.HomotopicRel g {p} := by
  classical
  let E := (interior U)ᶜ
  let B : Set (I × A) := Prod.snd ⁻¹' frontier U
  have he : IsCompact E := isOpen_interior.isClosed_compl.isCompact
  have hB : IsCompact B := (isClosed_frontier.preimage continuous_snd).isCompact
  have sub : B ⊆ Prod.snd ⁻¹' U := preimage_mono (frontier_subset_closure.trans
    hU.closure_eq.subset)
  let K := (f '' E ∪ g '' E) ∪ H '' B
  have hk : IsCompact K := ((he.image f.continuous).union (he.image g.continuous)).union
    (hB.image_of_continuousOn (hc.mono sub))
  have hd : Disjoint K Z := by
    rw [Set.disjoint_left]
    rintro _ ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨⟨t,x⟩,hx,rfl⟩)
    · exact ofF x hx
    · exact ofG x hx
    · exact hb t x hx
  obtain ⟨q,⟨Q⟩,kill⟩ := pinch K hk hd
  have deform (a : C(A,D)) (ha : a p = d) : a.HomotopicRel (q.comp a) {p} := by
    refine ⟨{ toFun := fun z => Q (z.1,a z.2)
              continuous_toFun := Q.continuous.comp
                (continuous_fst.prodMk (a.continuous.comp continuous_snd))
              map_zero_left := fun x => Q.apply_zero (a x)
              map_one_left := fun x => Q.apply_one (a x)
              prop' := ?_ }⟩
    intro t x hx; have hx' : x = p := hx; subst x
    exact Q.eq_fst t (show a p ∈ ({d} : Set D) from ha)
  apply (deform f hf).trans
  refine ContinuousMap.HomotopicRel.trans ?_ (deform g hg).symm
  let F := fun z : I × A => if z.2 ∈ U then q (H z) else d
  have cF : Continuous F := by
    have cl : IsClosed (Prod.snd ⁻¹' U : Set (I × A)) := hU.preimage continuous_snd
    apply continuousOn_univ.mp
    apply ContinuousOn.if
    · intro z hz
      apply kill
      apply Or.inr
      refine ⟨z,?_,rfl⟩
      exact continuous_snd.frontier_preimage_subset U hz.2
    · apply q.continuous.comp_continuousOn
      exact hc.mono (inter_subset_right.trans cl.closure_eq.subset)
    · exact continuousOn_const
  refine ⟨{ toFun := F
            continuous_toFun := cF
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    change (if x ∈ U then q (H (0,x)) else d) = q (f x)
    split
    · rw [h0 x ‹_›]
    · exact (kill _ (.inl (.inl ⟨x,mt (fun h => interior_subset h) ‹_›,rfl⟩))).symm
  · intro x
    change (if x ∈ U then q (H (1,x)) else d) = q (g x)
    split
    · rw [h1 x ‹_›]
    · exact (kill _ (.inl (.inr ⟨x,mt (fun h => interior_subset h) ‹_›,rfl⟩))).symm
  · intro t x hx; have hx' : x = p := hx; subst x
    change (if p ∈ U then q (H (t,p)) else d) = q (f p)
    rw [ite_eq_right hp]
    exact (kill _ (.inl (.inl ⟨p,mt (fun h => interior_subset h) hp,rfl⟩))).symm

end Comparison
section Radial
variable {D : Type} [TopologicalSpace D] [MulAction ℝ D] [ContinuousSMul ℝ D]

/-- The radius on a total space only needs homogeneity under positive scalars. -/
structure Radius (D : Type) [TopologicalSpace D] [MulAction ℝ D] where
  ρ : D → ℝ
  cont : Continuous ρ
  nn : ∀ x, 0 ≤ ρ x
  scale : ∀ (a : ℝ), 0 < a → ∀ x, ρ (a • x) = a * ρ x

variable (R : Radius D)

def shrink (c : ℝ) (t : I) (x : D) : D :=
  (1 + (t : ℝ) * c * R.ρ x)⁻¹ • x

theorem shrinking {c : ℝ} (hc : 0 ≤ c) :
    IsOpenEmbedding (fun z : I × D => (z.1, shrink R c z.1 z.2)) := by
  let u (t : I) := (t : ℝ) * c
  have cu : Continuous u := continuous_subtype_val.mul continuous_const
  let f := fun z : I × D => (z.1, shrink R c z.1 z.2)
  let g := fun z : I × D => (z.1, (1 - u z.1 * R.ρ z.2)⁻¹ • z.2)
  let S := {z : I × D | 0 < 1 - u z.1 * R.ρ z.2}
  have ct := (cu.comp (continuous_fst (Y := D))).mul (R.cont.comp continuous_snd)
  have op : IsOpen S := isOpen_lt continuous_const (continuous_const.sub ct)
  have pos (t : I) (x : D) : 0 < 1 + u t * R.ρ x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg t.property.1 hc) (R.nn x))
  have cf : Continuous f := continuous_fst.prodMk
    (((continuous_const.add ct).inv₀ (fun z => (pos z.1 z.2).ne')).smul continuous_snd)
  have cg : ContinuousOn g S := continuous_fst.continuousOn.prodMk
    (((continuous_const.sub ct).continuousOn.inv₀ (fun _ h => ne_of_gt h)).smul
      continuous_snd.continuousOn)
  have eq (t : I) (x : D) :
      1 - u t * R.ρ (shrink R c t x) = (1 + u t * R.ρ x)⁻¹ := by
    change 1 - u t * R.ρ ((1 + u t * R.ρ x)⁻¹ • x) = _
    rw [R.scale _ (inv_pos.mpr (pos t x))]
    have h := pos t x
    field_simp
    ring
  have left : Function.LeftInverse g f := by
    rintro ⟨t,x⟩
    refine Prod.ext rfl ?_
    change (1 - u t * R.ρ (shrink R c t x))⁻¹ • shrink R c t x = x
    rw [eq, inv_inv]
    exact smul_inv_smul₀ (pos t x).ne' x
  have right : ∀ z ∈ S, f (g z) = z := by
    rintro ⟨t,x⟩ (h : 0 < 1 - u t * R.ρ x)
    refine Prod.ext rfl ?_
    change (1 + u t * R.ρ ((1 - u t * R.ρ x)⁻¹ • x))⁻¹ •
      ((1 - u t * R.ρ x)⁻¹ • x) = x
    rw [R.scale _ (inv_pos.mpr h)]
    have e : 1 + u t * ((1 - u t * R.ρ x)⁻¹ * R.ρ x) = (1 - u t * R.ρ x)⁻¹ := by
      field_simp
      ring
    rw [e, inv_inv, smul_inv_smul₀ h.ne']
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap cf left.injective ?_
  intro A ha
  have im : f '' A = S ∩ g ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨⟨t,x⟩,h,rfl⟩
      refine ⟨?_,show g (f (t,x)) ∈ A by rwa [left (t,x)]⟩
      change 0 < 1 - u t * R.ρ (shrink R c t x)
      rw [eq]
      exact inv_pos.mpr (pos t x)
    · exact fun h => ⟨g z,h.2,right z h.1⟩
  exact im.symm ▸ cg.isOpen_inter_preimage op ha

variable [T2Space D] [LocallyCompactSpace D]

theorem radial_pinch (disk : IsCompact {x | R.ρ x ≤ 1})
    (K : Set (OnePoint D)) (hk : IsCompact K)
    (avoid : Disjoint K (OnePoint.some '' {x | R.ρ x = 0})) :
    ∃ q : C(OnePoint D, OnePoint D), (ContinuousMap.id _).HomotopicRel q {∞} ∧
      ∀ y ∈ K, q y = ∞ := by
  let L := {x | R.ρ x ≤ 1} ∩ OnePoint.some ⁻¹' K
  have hL : IsCompact L := disk.inter_right (hk.isClosed.preimage OnePoint.continuous_coe)
  obtain ⟨r,hr,low⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x : D, ↑x ∈ K → r ≤ R.ρ x := by
    by_cases h : L.Nonempty
    · obtain ⟨x,hx,m⟩ := hL.exists_isMinOn h R.cont.continuousOn
      have hpos : 0 < R.ρ x := lt_of_le_of_ne (R.nn x) (fun e =>
        Set.disjoint_left.mp avoid hx.2 ⟨x,e.symm,rfl⟩)
      refine ⟨_,hpos,fun y hy => ?_⟩
      by_cases hle : R.ρ y ≤ 1
      · exact m (show y ∈ L from ⟨hle,hy⟩)
      exact le_trans (show R.ρ x ≤ 1 from hx.1) (le_of_not_ge hle)
    · exact ⟨1,one_pos,fun y hy => le_of_not_ge (fun hle => h ⟨y,hle,hy⟩)⟩
  have he := shrinking R (inv_nonneg.mpr hr.le)
  have cont := familyContinuous _ he
  let q : C(OnePoint D, OnePoint D) :=
    ⟨collapse (shrink R r⁻¹ 1),cont.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨q,isotopy _ he _ q ?_ rfl,?_⟩
  · have e : shrink R r⁻¹ 0 = id := by funext x; simp [shrink]
    rw [e]
    funext p
    cases p with
    | infty => rfl
    | coe x => exact (inside Function.injective_id x).symm
  intro y hy
  cases y with
  | infty => rfl
  | coe x =>
    apply outside (e := shrink R r⁻¹ 1) (y := x)
    rintro ⟨z,rfl⟩
    have h := low _ hy
    simp only [shrink, show ((1 : I) : ℝ) = 1 from rfl, one_mul] at h
    have hn := R.nn z
    have hu : 0 < 1 + r⁻¹ * R.ρ z := by positivity
    rw [R.scale _ (inv_pos.mpr hu), inv_mul_eq_div, le_div_iff₀ hu] at h
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h
    exact (not_le_of_gt (lt_add_of_pos_left _ hr)) h

end Radial

section Derivative
variable {A E : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
open scoped Interval

/-- In a bundle chart take F x s to be the fiber component at s times
the normal vector x. The derivative in s need only vary continuously
on the closed parameter interval. -/
theorem rescale (F J : A → ℝ → E)
    (hz : ∀ x, F x 0 = 0)
    (hd : ∀ x s, s ∈ I → HasDerivAt (F x) (J x s) s)
    (hc : Continuous (fun z : A × I => J z.1 z.2)) :
    ∃ H : C(I × A,E), (∀ x, H (0,x) = J x 0) ∧
      (∀ (t : I) x, (t : ℝ) • H (t,x) = F x t) ∧
      (∀ x, H (1,x) = F x 1) ∧
      ∀ x, J x 0 ≠ 0 → (∀ t : I, t ≠ 0 → F x t ≠ 0) →
        ∀ t : I, H (t,x) ≠ 0 := by
  let L (x : A) (s : ℝ) := J x (Set.projIcc 0 1 zero_le_one s)
  have cL : Continuous (Function.uncurry L) :=
    hc.comp (continuous_fst.prodMk ((show Continuous (projIcc (0:ℝ) 1 zero_le_one) from continuous_projIcc).comp continuous_snd))
  have hL (x : A) (s : ℝ) (h : s ∈ I) : L x s = J x s := by
    simp [L,Set.projIcc_of_mem _ h]
  let G (z : I × A) (s : ℝ) := L z.2 (s * z.1.val)
  have cG : Continuous (Function.uncurry G) := cL.comp
    (continuous_fst.snd.prodMk (continuous_snd.mul
      (continuous_subtype_val.comp continuous_fst.fst)))
  let H : C(I × A,E) := ⟨fun z => ∫ s in (0:ℝ)..1, G z s,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cG 0 1⟩
  have h0 (x : A) : H (0,x) = J x 0 := by
    change (∫ s in (0:ℝ)..1, L x (s * 0)) = _
    simp [hL x 0 (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩),intervalIntegral.integral_const]
  have eq (t : I) (x : A) : (t : ℝ) • H (t,x) = F x t := by
    have d : ∀ s ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun u : ℝ => F x (u * t.val)) (t.val • G (t,x) s) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hs' : s * t.val ∈ I := ⟨mul_nonneg hs.1 t.property.1,
        (mul_le_of_le_one_left t.property.1 hs.2).trans t.property.2⟩
      change HasDerivAt _ (t.val • L x (s * t.val)) s
      rw [hL _ _ hs']
      simpa [Function.comp_def] using (hd x _ hs').scomp s ((hasDerivAt_id' s).mul_const t.val)
    have c : Continuous (G (t,x)) := cG.comp (continuous_const.prodMk continuous_id)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((continuous_const.smul c).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul,one_mul,zero_mul,hz,sub_zero] at e
    exact e
  refine ⟨H,h0,eq,fun x => ?_,?_⟩
  · simpa using eq 1 x
  intro x hx hn t
  by_cases h : t = 0
  · rwa [h,h0]
  intro he
  apply hn t h
  rw [← eq,he,smul_zero]

/-- Based comparison for a framed target. Along each normal ray in the
closed tube, compare the map with its first derivative at the core. -/
theorem framed_comparison {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [ProperSpace V] [CompactSpace A]
    (p : A) (f g : C(A,OnePoint V)) (hf : f p = ∞) (hg : g p = ∞)
    (U : Set A) (hU : IsClosed U) (hp : p ∉ U)
    (ofF : ∀ x ∉ interior U, f x ≠ ↑(0 : V))
    (ofG : ∀ x ∉ interior U, g x ≠ ↑(0 : V))
    (F J : U → ℝ → V) (hz : ∀ x, F x 0 = 0)
    (hd : ∀ x s, s ∈ I → HasDerivAt (F x) (J x s) s)
    (hc : Continuous (fun z : U × I => J z.1 z.2))
    (h0 : ∀ x : U, f x = ↑(J x 0)) (h1 : ∀ x : U, g x = ↑(F x 1))
    (hn : ∀ x : U, x.val ∈ frontier U → ∀ t : I, t ≠ 0 → F x t ≠ 0) :
    f.HomotopicRel g {p} := by
  classical
  let R : Radius V := ⟨norm,continuous_norm,norm_nonneg,fun a ha x => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]⟩
  have disk : IsCompact {x | R.ρ x ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : V) 1
  have zz : OnePoint.some '' {x | R.ρ x = 0} = ({↑(0 : V)} : Set (OnePoint V)) := by
    change OnePoint.some '' {x : V | ‖x‖ = 0} = _
    simp
  obtain ⟨H,e0,_,e1,nonzero⟩ := rescale F J hz hd hc
  let L (z : I × A) : OnePoint V := if h : z.2 ∈ U then ↑(H (z.1,⟨z.2,h⟩)) else ∞
  have val (t : I) (x : A) (hx : x ∈ U) : L (t,x) = ↑(H (t,⟨x,hx⟩)) :=
    dite_eq_left hx
  apply local_comparison {↑(0 : V)} ∞ (zz ▸ radial_pinch R disk) p f g hf hg U hU hp
    ofF ofG L
  · rw [continuousOn_iff_continuous_domRestrict]
    have c : Continuous (fun z : (Prod.snd ⁻¹' U : Set (I × A)) =>
        (z.val.1,(⟨z.val.2,z.property⟩ : U))) :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    exact (OnePoint.continuous_coe.comp (H.continuous.comp c)).congr
      (fun z => (val _ _ z.property).symm)
  · intro x hx
    rw [val _ x hx,e0]
    exact (h0 ⟨x,hx⟩).symm
  · intro x hx
    rw [val _ x hx,e1]
    exact (h1 ⟨x,hx⟩).symm
  · intro t x hx
    have hu : x ∈ U := hU.closure_eq.subset hx.1
    rw [val t x hu,mem_singleton_iff,OnePoint.coe_eq_coe]
    refine nonzero _ ?_ (hn _ hx) t
    intro e
    apply ofF x hx.2
    exact (h0 ⟨x,hu⟩).trans (congrArg OnePoint.some e)

end Derivative
open JointGeometry.Spectra.Specs
open Thom
section Quotient
variable {B : Type} [TopologicalSpace B] (P : PlaneBundle ℝ B) (m : P.Metric)
theorem radiusSq_cont : Continuous (normSq P m) := by
  apply continuous_sigma_iff.mpr
  intro n
  let V := P.part n
  have diag : Continuous (fun z : V.Total =>
      (⟨z.1,z.2,z.2⟩ : (V.sum V).Total)) := by
    apply (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
    exact continuous_id.prodMk continuous_id
  exact (m n).continuous.comp diag

theorem openInterior : IsOpen (boundary P m)ᶜ :=
  (isClosed_eq ((radiusSq_cont P m).comp continuous_subtype_val) continuous_const).isOpen_compl

def diskEquiv : space P m ≃ OnePoint (InteriorDisk P m) := by
  let j : InteriorDisk P m → Disk P m := Subtype.val
  let f : Augmented P m → OnePoint (InteriorDisk P m) := Sum.elim (inverse j) (fun _ => ∞)
  have kill : ∀ z, atInfinity P m z → f z = ∞ := by
    rintro (x|x) hx
    · exact outside (e := j) (y := x) (fun ⟨v,hv⟩ => v.property
        (show v.val ∈ boundary P m by change j v ∈ _; rw [hv]; exact hx))
    · rfl
  refine { toFun := Quot.lift f (fun a b h => (kill a h.1).trans (kill b h.2).symm)
           invFun := fun p => p.elim (space P m).point (fun x => mk P m x.val)
           left_inv := ?_
           right_inv := ?_ }
  · intro q
    rcases point_or_mk P m q with rfl | ⟨x,rfl⟩
    · rfl
    change (inverse j x).elim _ _ = mk P m x
    by_cases hx : x ∈ boundary P m
    · rw [outside (e := j) (y := x) (fun ⟨v,hv⟩ =>
        v.property (show j v ∈ boundary P m by rw [hv]; exact hx))]
      exact ((mk_eq_point_iff P m x).mpr hx).symm
    · rw [show inverse j x = ↑(⟨x,hx⟩ : InteriorDisk P m) from
        inside (e := j) Subtype.val_injective ⟨x,hx⟩]
      rfl
  · intro p
    cases p with
    | infty => rfl
    | coe x => exact inside (e := j) Subtype.val_injective x

theorem levelHausdorff [T2Space B] (n : ℕ) : T2Space (P.part n).Total := by
    let D := P.part n
    apply t2_iff_nhds.mpr
    intro x y h
    have cp := FiberBundle.continuous_proj D.F D.E
    have eq : x.proj = y.proj := tendsto_nhds_unique
      ((cp.tendsto x).mono_left inf_le_left) ((cp.tendsto y).mono_left inf_le_right)
    let e := trivializationAt D.F D.E x.proj
    have hx : x ∈ e.source := e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    have hy : y ∈ e.source := e.mem_source.mpr (eq ▸ (e.mem_source.mp hx))
    apply e.toOpenPartialHomeomorph.injOn hx hy
    exact tendsto_nhds_unique
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).mono_left inf_le_left)
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hy)).mono_left inf_le_right)

theorem totalHausdorff [T2Space B] : T2Space P.Total := by
  haveI level := levelHausdorff P
  unfold PlaneBundle.Total
  infer_instance

variable [T2Space B] [CompactSpace (Disk P m)]
def diskHomeo : space P m ≃ₜ OnePoint (InteriorDisk P m) := by
  letI := totalHausdorff P
  letI : CompactSpace (space P m) :=
    Quot.mk_surjective.compactSpace continuous_quot_mk
  letI : LocallyCompactSpace (InteriorDisk P m) :=
    (openInterior P m).isOpenEmbedding_subtypeVal.locallyCompactSpace
  apply Continuous.homeoOfEquivCompactToT2 (f := diskEquiv P m)
  apply continuous_quot_lift
  apply continuous_sum_dom.mpr
  exact ⟨inverse_continuous (openInterior P m).isOpenEmbedding_subtypeVal,continuous_const⟩

end Quotient

section CompactDisk
open Bundle JointTopology
variable {B : Type} [TopologicalSpace B] (D : VBundle ℝ B)

def scale (r : ℝ) (x : D.Total) : D.Total := ⟨x.proj,r • x.snd⟩

theorem scale_cont (r : ℝ) : Continuous (scale D r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  let e := trivializationAt D.F D.E x.proj
  have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  refine ⟨(FiberBundle.continuous_proj D.F D.E).continuousAt,?_⟩
  have c := (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).snd
  apply (continuousAt_const (y := r) |>.smul c).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact map_smul (e.continuousLinearEquivAt ℝ y.proj (e.mem_source.mp hy)) r y.snd

variable [CompactSpace B] [T2Space B]

theorem totalLocal : WeaklyLocallyCompactSpace D.Total where
  exists_compact_mem_nhds x := by
    let e := (trivializationAt D.F D.E x.proj).toOpenPartialHomeomorph
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    letI := FiniteDimensional.proper ℝ D.F
    obtain ⟨K,hk,hm,hs⟩ := exists_compact_subset e.open_target (e.map_source hx)
    refine ⟨e.symm '' K,hk.image_of_continuousOn (e.continuousOn_invFun.mono hs),?_⟩
    filter_upwards [e.open_source.mem_nhds hx,
      (e.continuousAt hx).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hm)] with y hy h
    exact ⟨e y,h,e.left_inv hy⟩

theorem level_compact (g : D.Metric) [T2Space D.Total] :
    IsCompact {z : D.Total | g.inner z.proj z.snd z.snd ≤ 1} := by
  letI := totalLocal D
  let q (z : D.Total) := g.inner z.proj z.snd z.snd
  have cq : Continuous q := by
    apply g.continuous.comp (f := fun z : D.Total =>
      (⟨z.proj,z.snd,z.snd⟩ : (D.sum D).Total))
    apply (FiberBundle.Prod.isInducing_diag D.F D.E D.F D.E).continuous_iff.mpr
    exact continuous_id.prodMk continuous_id
  have sc (x : D.Total) (r : ℝ) : q (scale D r x) = r * (r * q x) := by
    change g.inner x.proj (r • x.snd) (r • x.snd) = _
    have sym (u v : D.E x.proj) : g.inner x.proj u v = g.inner x.proj v u := by
      simpa using g.symm x.proj u v
    rw [g.smul,sym,g.smul]
  have cz : Continuous (zeroSection D.F D.E) := Bundle.Trivialization.continuous_zeroSection ℝ
  obtain ⟨U,ho,hz,hk⟩ := exists_isOpen_superset_and_isCompact_closure (isCompact_range cz)
  have hfront : IsCompact (frontier U) := hk.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨r,hr,low⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ frontier U, r ≤ q z := by
    by_cases h : (frontier U).Nonempty
    · obtain ⟨z,hz',hmin⟩ := hfront.exists_isMinOn h cq.continuousOn
      have ne : z.snd ≠ 0 := by
        intro he
        apply hz'.2
        rw [ho.interior_eq]
        apply hz
        exact ⟨z.proj,by cases z; simp_all only [zeroSection]⟩
      exact ⟨q z,g.pos _ _ ne,fun y hy => hmin hy⟩
    exact ⟨1,one_pos,fun y hy => (h ⟨y,hy⟩).elim⟩
  let a := min (r/2) 1
  have ha : 0 < a := lt_min (by linarith) one_pos
  have small : a * a < r := lt_of_le_of_lt
    (mul_le_of_le_one_left ha.le (min_le_right _ _))
    ((min_le_left _ _).trans_lt (by linarith))
  apply (hk.image (scale_cont D a⁻¹)).of_isClosed_subset (isClosed_le cq continuous_const)
  intro z hz'
  change q z ≤ 1 at hz'
  refine ⟨scale D a z,subset_closure ?_,?_⟩
  · have c : Continuous (fun t : ℝ => scale D t z) :=
      (FiberBundle.totalSpaceMk_isInducing D.F D.E z.proj).continuous.comp
        (continuous_id.smul continuous_const)
    have path := isPreconnected_Icc.image (fun t => scale D t z)
      (c.continuousOn (s := Icc 0 a))
    apply path.subset_of_closure_inter_subset ho _ _ (mem_image_of_mem _ (right_mem_Icc.mpr ha.le))
    · refine ⟨scale D 0 z,⟨0,left_mem_Icc.mpr ha.le,rfl⟩,hz ⟨z.proj,?_⟩⟩
      simp [scale,zeroSection]
    · rintro _ ⟨hcl,t,ht,rfl⟩
      by_contra h
      have hh := low (scale D t z) ⟨hcl,by rwa [ho.interior_eq]⟩
      rw [sc,← mul_assoc] at hh
      exact small.not_ge (hh.trans ((mul_le_of_le_one_right (mul_self_nonneg _) hz').trans
        (mul_self_le_mul_self ht.1 ht.2)))
  · exact congrArg (fun v => (⟨z.proj,v⟩ : D.Total)) (inv_smul_smul₀ ha.ne' z.snd)

theorem diskCompact (P : PlaneBundle ℝ B) (m : P.Metric) :
    CompactSpace (Disk P m) := by
  haveI := totalHausdorff P
  apply isCompact_iff_compactSpace.mp
  let S (n : ℕ) := {x : (P.part n).Total | (m n).inner x.proj x.snd x.snd ≤ 1}
  have eq : {x | normSq P m x ≤ 1} = (range P.rank).sigma S := by
    ext ⟨n,x⟩
    exact ⟨fun h => ⟨⟨x.proj.val,x.proj.property⟩,h⟩,fun h => h.2⟩
  change IsCompact {x | normSq P m x ≤ 1}
  rw [eq]
  apply Set.isCompact_sigma (isCompact_range P.rank.continuous).finite_of_discrete
  intro n _
  haveI : CompactSpace (Level P.rank n) :=
    isCompact_iff_compactSpace.mp (isClosed_eq P.rank.continuous continuous_const).isCompact
  letI := levelHausdorff P n
  exact level_compact _ (m n)

end CompactDisk

section Twisted
variable {B L : Type} [TopologicalSpace B] [TopologicalSpace L]
  [T2Space B] [T2Space L] [CompactSpace B] [CompactSpace L]
  (P : PlaneBundle ℝ B) (m : P.Metric) (Q : PlaneBundle ℝ L) (n : Q.Metric)

/-- Transport compactified collapse to the actual Thom quotients. -/
def diskCollapse (e : InteriorDisk Q n → InteriorDisk P m) (he : IsOpenEmbedding e) :
    BasedMap (space P m) (space Q n) := by
  letI := diskCompact P m
  letI := diskCompact Q n
  letI := totalHausdorff P
  letI : LocallyCompactSpace (InteriorDisk P m) :=
    (openInterior P m).isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨⟨_,(diskHomeo Q n).symm.continuous.comp
    ((continuous_collapse he).comp (diskHomeo P m).continuous)⟩,rfl⟩

def twisted (i : C(L,B)) (N : PlaneBundle ℝ L) (h : (N.sum (P.pullback i)).Metric)
    (e : InteriorDisk (N.sum (P.pullback i)) h → InteriorDisk P m)
    (he : IsOpenEmbedding e) :
    BasedMap (space P m) (space (N.sum (P.pullback i)) h) :=
  diskCollapse P m _ h e he

theorem diskFormula (e : InteriorDisk Q n → InteriorDisk P m) (he : IsOpenEmbedding e)
    (y : space P m) :
    diskEquiv Q n (diskCollapse P m Q n e he y) = collapse e (diskEquiv P m y) :=
  (diskEquiv Q n).apply_symm_apply _

theorem diskChart (x : InteriorDisk P m) :
    diskEquiv P m (chart P m x) = ↑x :=
  inside (e := fun v : InteriorDisk P m => v.val) Subtype.val_injective x

theorem quotientCollapse : CollapseSpec.quotientCollapse := by
  intro B L _ _ _ _ _ _ P m Q n e he
  have law : Law P m Q n e (diskCollapse P m Q n e he) := by
    constructor
    · intro x
      apply (diskEquiv Q n).injective
      rw [diskFormula,diskChart,diskChart]
      exact inside he.injective x
    · intro y hy
      apply (diskEquiv Q n).injective
      rw [diskFormula,diskChart]
      exact outside hy
  refine ⟨_,law,?_⟩
  intro f hf
  apply BasedMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (diskEquiv P m).symm.surjective y
  cases z with
  | infty => exact f.point_eq.trans (diskCollapse P m Q n e he).point_eq.symm
  | coe y =>
    change f (chart P m y) = diskCollapse P m Q n e he (chart P m y)
    by_cases hy : y ∈ range e
    · obtain ⟨x,rfl⟩ := hy
      exact (hf.1 x).trans (law.1 x).symm
    exact (hf.2 y hy).trans (law.2 y hy).symm

theorem diskNested {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (R : PlaneBundle ℝ K) (o : R.Metric)
    (e : InteriorDisk Q n → InteriorDisk P m) (he : IsOpenEmbedding e)
    (j : InteriorDisk R o → InteriorDisk Q n) (hj : IsOpenEmbedding j) :
    diskCollapse P m R o (e ∘ j) (he.comp hj) =
      (diskCollapse Q n R o j hj).comp (diskCollapse P m Q n e he) := by
  apply BasedMap.ext
  intro x
  apply (diskEquiv R o).injective
  change _ = diskEquiv R o (diskCollapse Q n R o j hj (diskCollapse P m Q n e he x))
  rw [diskFormula,diskFormula,diskFormula,nested he.injective hj.injective]
  rfl

theorem diskIsotopy (a : I → InteriorDisk Q n → InteriorDisk P m)
    (ha : IsOpenEmbedding (fun z : I × InteriorDisk Q n => (z.1,a z.1 z.2)))
    (h0 : IsOpenEmbedding (a 0)) (h1 : IsOpenEmbedding (a 1)) :
    (diskCollapse P m Q n (a 0) h0).hom.HomotopicRel
      (diskCollapse P m Q n (a 1) h1).hom {(space P m).point} := by
  letI := diskCompact P m
  letI := diskCompact Q n
  letI := totalHausdorff P
  letI : LocallyCompactSpace (InteriorDisk P m) :=
    (openInterior P m).isOpenEmbedding_subtypeVal.locallyCompactSpace
  let H := fun z : I × space P m =>
    (diskHomeo Q n).symm (family a (z.1,diskHomeo P m z.2))
  have hc : Continuous H := (diskHomeo Q n).symm.continuous.comp
    ((familyContinuous a ha).comp (continuous_fst.prodMk
      ((diskHomeo P m).continuous.comp continuous_snd)))
  exact ⟨{ toFun := H
           continuous_toFun := hc
           map_zero_left := fun _ => rfl
           map_one_left := fun _ => rfl
           prop' := by rintro t _ rfl; rfl }⟩

variable {B' L' : Type} [TopologicalSpace B'] [TopologicalSpace L']
  [T2Space B'] [T2Space L'] [CompactSpace B'] [CompactSpace L']

def interiorPull (f : C(B',B))
    (x : InteriorDisk (P.pullback f) (pullbackMetric P m f)) : InteriorDisk P m :=
  ⟨diskMap _ _ _ _ (pullbackTotal P f) (fun _ => rfl) x.val,x.property⟩

theorem pullChart (f : C(B',B)) (x : space (P.pullback f) (pullbackMetric P m f)) :
    diskEquiv P m (pullbackMap P m f x) =
      OnePoint.map (interiorPull P m f) (diskEquiv _ _ x) := by
  obtain ⟨z,rfl⟩ := (diskEquiv (P.pullback f) (pullbackMetric P m f)).symm.surjective x
  rw [Equiv.apply_symm_apply]
  cases z with
  | infty => rfl
  | coe z => exact diskChart P m (interiorPull P m f z)

theorem diskPullback (f : C(B',B)) (g : C(L',L))
    (e : InteriorDisk Q n → InteriorDisk P m) (he : IsOpenEmbedding e)
    (j : InteriorDisk (Q.pullback g) (pullbackMetric Q n g) →
      InteriorDisk (P.pullback f) (pullbackMetric P m f)) (hj : IsOpenEmbedding j)
    (comm : ∀ x, interiorPull P m f (j x) = e (interiorPull Q n g x))
    (full : ∀ z, interiorPull P m f z ∈ range e → z ∈ range j) :
    (diskCollapse P m Q n e he).comp (pullbackMap P m f) =
      (pullbackMap Q n g).comp (diskCollapse _ _ _ _ j hj) := by
  apply BasedMap.ext
  intro x
  apply (diskEquiv Q n).injective
  change diskEquiv Q n (diskCollapse P m Q n e he (pullbackMap P m f x)) =
    diskEquiv Q n (pullbackMap Q n g (diskCollapse _ _ _ _ j hj x))
  rw [diskFormula,pullChart,pullChart,diskFormula]
  exact congrFun (pullback he.injective hj.injective _ _ comm full) _

end Twisted

theorem slab : CollapseSpec.slab := by
  intro W V Y _ _ _ _ _ _ b hb
  exact ⟨bordism b hb,bordism_infty b hb,fun t a ha i h ex => bordism_slice b hb t a ha i h ex⟩

section Total
open JointTopology Transport
variable {B A : Type} [TopologicalSpace B] [TopologicalSpace A]
  (P : PlaneBundle ℝ B) (m : P.Metric)

def dilate (a : ℝ) (x : P.Total) : P.Total :=
  ⟨x.1,scale (P.part x.1) a x.2⟩

theorem varying_scale (V : VBundle ℝ B) (r : A → ℝ) (x : A → V.Total)
    (cr : Continuous r) (cx : Continuous x) :
    Continuous (fun z => scale V (r z) (x z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  let e := trivializationAt V.F V.E (x z).proj
  have hx : x z ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  refine ⟨((FiberBundle.continuous_proj V.F V.E).comp cx).continuousAt,?_⟩
  have c := ((e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).comp
    (cx.continuousAt (x := z))).snd
  apply (cr.continuousAt.smul c).congr_of_eventuallyEq
  filter_upwards [cx.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)] with y hy
  exact map_smul (e.continuousLinearEquivAt ℝ (x y).proj (e.mem_source.mp hy)) (r y) (x y).snd

theorem dilate_cont (r : P.Total → ℝ) (cr : Continuous r) :
    Continuous (fun x => dilate P (r x) x) := by
  apply continuous_sigma_iff.mpr
  intro n
  exact continuous_sigmaMk.comp (varying_scale (P.part n) _ id
    (cr.comp continuous_sigmaMk) continuous_id)

theorem dilate_contOn (r : P.Total → ℝ) (U : Set P.Total) (ho : IsOpen U)
    (cr : ContinuousOn r U) : ContinuousOn (fun x => dilate P (r x) x) U := by
  intro x hx
  obtain ⟨n,z⟩ := x
  have c : ContinuousAt (fun z : (P.part n).Total =>
      dilate P (r ⟨n,z⟩) ⟨n,z⟩) z := by
    let f := fun z : (P.part n).Total => (⟨n,z⟩ : P.Total)
    have cf : Continuous f := continuous_sigmaMk («σ» := fun j => (P.part j).Total) (i := n)
    let V := f ⁻¹' U
    have hh : ContinuousOn (fun y => dilate P (r (f y)) (f y)) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_sigmaMk.comp (varying_scale (P.part n) _ Subtype.val
        (cr.comp_continuous (cf.comp continuous_subtype_val) (fun z => z.property))
        continuous_subtype_val)
    exact hh.continuousAt ((ho.preimage cf).mem_nhds hx)
  exact ((IsOpenEmbedding.sigmaMk (i := n) («σ» := fun i => (P.part i).Total)
    ).continuousAt_iff (g := fun x => dilate P (r x) x) |>.mp c).continuousWithinAt

def length (x : P.Total) := Real.sqrt (normSq P m x)

lemma length_scale (x : P.Total) (r : ℝ) (h : 0 ≤ r) :
    length P m (dilate P r x) = r * length P m x := by
  obtain ⟨i,⟨b,v⟩⟩ := x
  change Real.sqrt ((m i).inner b (r • v) (r • v)) =
    r * Real.sqrt ((m i).inner b v v)
  have sym (u w : (P.part i).E b) : (m i).inner b u w = (m i).inner b w u := by
    simpa using (m i).symm b u w
  rw [(m i).smul,sym,(m i).smul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq h]

lemma length_lt (x : P.Total) : length P m x < 1 ↔ normSq P m x < 1 := by
  simpa [length] using Real.sqrt_lt' (x := normSq P m x) (y := 1) one_pos

lemma radial_length (x : P.Total) :
    1 - length P m (radialPoint P m x) = (1 + length P m x)⁻¹ := by
  have h : 0 < 1 + length P m x := by unfold length; positivity
  change 1 - length P m (dilate P (1 + length P m x)⁻¹ x) = _
  rw [length_scale _ _ _ _ (inv_nonneg.mpr h.le)]
  field_simp
  ring

lemma radial_small (x : P.Total) : normSq P m (radialPoint P m x) < 1 := by
  rw [← length_lt,← sub_pos,radial_length]
  unfold length
  positivity

def radialDisk (x : P.Total) : InteriorDisk P m :=
  ⟨⟨radialPoint P m x,(radial_small P m x).le⟩,(radial_small P m x).ne⟩

def fullDisk : P.Total ≃ₜ InteriorDisk P m where
  toFun := radialDisk P m
  invFun x := dilate P (1 - length P m x.val.val)⁻¹ x.val.val
  left_inv x := by
    change dilate P (1 - length P m (radialPoint P m x))⁻¹ (radialPoint P m x) = x
    rw [radial_length,inv_inv]
    have h : 0 < 1 + length P m x := by unfold length; positivity
    exact congrArg (fun v => (⟨x.1,⟨x.2.proj,v⟩⟩ : P.Total))
      (smul_inv_smul₀ h.ne' x.2.snd)
  right_inv x := by
    let z := x.val.val
    have h : 0 < 1 - length P m z := sub_pos.mpr ((length_lt P m z).mpr
      (lt_of_le_of_ne x.val.property x.property))
    apply Subtype.ext
    apply Subtype.ext
    change dilate P (1 + length P m (dilate P (1 - length P m z)⁻¹ z))⁻¹
      (dilate P (1 - length P m z)⁻¹ z) = z
    rw [length_scale _ _ _ _ (inv_nonneg.mpr h.le)]
    have e : 1 + (1 - length P m z)⁻¹ * length P m z = (1 - length P m z)⁻¹ := by
      field_simp
      ring
    rw [e,inv_inv]
    exact congrArg (fun v => (⟨z.1,⟨z.2.proj,v⟩⟩ : P.Total)) (smul_inv_smul₀ h.ne' z.2.snd)
  continuous_toFun := by
    have c : Continuous (fun z => (1 + length P m z)⁻¹) :=
      (continuous_const.add (radiusSq_cont P m).sqrt).inv₀ (fun z => (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne')
    exact ((dilate_cont P _ c).subtype_mk _).subtype_mk _
  continuous_invFun := by
    let U := {z | 0 < 1 - length P m z}
    have c : Continuous (fun z => 1 - length P m z) :=
      continuous_const.sub (radiusSq_cont P m).sqrt
    have h := dilate_contOn P (fun z => (1 - length P m z)⁻¹) U (isOpen_lt continuous_const c)
      (c.continuousOn.inv₀ (fun _ hz => ne_of_gt hz))
    exact h.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun x => sub_pos.mpr ((length_lt P m _).mpr (lt_of_le_of_ne x.val.property x.property)))

def thomEquiv [CompactSpace B] [T2Space B] : OnePoint P.Total ≃ₜ space P m :=
  letI := diskCompact P m
  (fullDisk P m).onePointCongr.trans (diskHomeo P m).symm

theorem thomCompactification : CollapseSpec.thomCompactification := by
  intro B _ _ _ P m
  exact ⟨thomEquiv P m,rfl,fun x => ⟨(radial_small P m x).le,rfl⟩⟩

end Total

section Transport
open JointTopology JointTopology.Bundles JointTopology.Grid Transport
variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z] (P : PlaneBundle ℝ B)

structure Slide (a b : C(Z,B)) where
  T : ∀ z, P.Fiber (a z) ≃ₗ[ℝ] P.Fiber (b z)
  forward : ∀ {A : Type} [TopologicalSpace A] (x : A → Z) (v : ∀ y, P.Fiber (a (x y))),
    Continuous x → Continuous (fun y => P.point (a (x y)) (v y)) →
    Continuous (fun y => P.point (b (x y)) (T (x y) (v y)))
  backward : ∀ {A : Type} [TopologicalSpace A] (x : A → Z) (v : ∀ y, P.Fiber (b (x y))),
    Continuous x → Continuous (fun y => P.point (b (x y)) (v y)) →
    Continuous (fun y => P.point (a (x y)) ((T (x y)).symm (v y)))

variable {a b : C(Z,B)} (D : Slide P a b)

def lifted (x : (P.pullback a).Total) : P.Total :=
  let A := P.pullback a
  P.point (b (A.proj x)) (D.T (A.proj x) (A.vector x))

theorem lifted_cont : Continuous (lifted P D) := by
  let A := P.pullback a
  exact D.forward A.proj A.vector (proj_cont A)
    ((pull_cont P a A.proj (proj_cont A) _).mp (taut A))

theorem lifted_reflect {Y : Type} [TopologicalSpace Y] (hb : IsOpenEmbedding b)
    (u : Y → (P.pullback a).Total) (hu : Continuous (lifted P D ∘ u)) : Continuous u := by
  let A := P.pullback a
  let x := A.proj ∘ u
  have cx : Continuous x := hb.isInducing.continuous_iff.mpr ((proj_cont P).comp hu)
  let v := fun y => A.vector (u y)
  have c := D.backward x (fun y => D.T (x y) (v y)) cx hu
  apply Continuous.congr ((pull_cont P a x cx _).mpr c)
  intro y
  exact (congrArg (A.point (x y)) ((D.T (x y)).symm_apply_apply (v y))).trans (point_vector A (u y))

theorem lift_range : range (lifted P D) = P.proj ⁻¹' range b := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(P.pullback a).proj x,rfl⟩
  · obtain ⟨i,⟨⟨y,hy⟩,v⟩⟩ := y
    subst i
    rintro ⟨z,hz⟩
    change b z = y at hz
    subst y
    exact ⟨(P.pullback a).point z ((D.T z).symm v),
      congrArg (P.point (b z)) ((D.T z).apply_symm_apply v)⟩

lemma point_inj (x : B) : Function.Injective (P.point x) := by
  intro v w h
  have eq := (Topology.IsEmbedding.sigmaMk («σ» := fun i => (P.part i).Total)
    (i := P.rank x)).injective h
  exact Bundle.TotalSpace.mk_injective (F := (P.part (P.rank x)).F) (E := (P.part (P.rank x)).E) (⟨x,rfl⟩ : Level P.rank (P.rank x)) eq

theorem lifted_open (hb : IsOpenEmbedding b) : IsOpenEmbedding (lifted P D) := by
  have hi : Function.Injective (lifted P D) := by
    rintro ⟨i,⟨⟨x,hx⟩,v⟩⟩ ⟨j,⟨⟨y,hy⟩,w⟩⟩ eq
    subst i j
    have e : x = y := hb.injective (congrArg P.proj eq)
    subst y
    have hw : v = w := (D.T x).injective (point_inj P (b x) eq)
    subst w
    rfl
  let e := Equiv.ofInjective (lifted P D) hi
  have ce : Continuous e.symm := by
    apply lifted_reflect P D hb
    exact continuous_subtype_val.congr (fun y => congrArg Subtype.val (e.apply_symm_apply y).symm)
  let H : (P.pullback a).Total ≃ₜ range (lifted P D) :=
    ⟨e,(lifted_cont P D).subtype_mk _,ce⟩
  have ho : IsOpen (range (lifted P D)) := by
    rw [lift_range]
    exact hb.isOpen_range.preimage (proj_cont P)
  exact ho.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

end Transport
section Motion
open JointTopology JointTopology.Bundles JointTopology.Grid Transport
variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z]
  (P : PlaneBundle ℝ B) (H : C(Z × I,B))

def slice (s : I) : C(Z,B) :=
  ⟨fun x => H (x,s),H.continuous.comp (continuous_id.prodMk continuous_const)⟩

def startRank := P.rank.comp (slice H 0)

def track (n : ℕ) : C(Level (startRank P H) n × I,Level P.rank n) where
  toFun z := ⟨H (z.1.val,z.2), (show P.rank (H (z.1.val,z.2)) = P.rank (H (z.1.val,0)) from
    PreconnectedSpace.constant inferInstance ((P.rank.continuous.comp H.continuous).comp
      (continuous_const.prodMk continuous_id))).trans z.1.property⟩
  continuous_toFun := (H.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

abbrev PathMoves (n : ℕ) := JointTopology.Grid.Transport (track P H n)
  (D := (P.part n).E) (fun b v => (⟨b,v⟩ : (P.part n).Total)) (linOp (P.part n))

theorem pathMoves [CompactSpace B] [T2Space B] (n : ℕ) : Nonempty (PathMoves P H n) := by
  let V := P.part n
  haveI : CompactSpace (Level P.rank n) :=
    isCompact_iff_compactSpace.mp (isClosed_eq P.rank.continuous continuous_const).isCompact
  have num : NumerableBy (fun U => ∃ e : Bundle.Trivialization V.F V.proj,
      e.IsLinear ℝ ∧ U ⊆ e.baseSet) := by
    let c := trivializationAt V.F V.E
    refine ⟨_,fun b => (c b).baseSet,paracompactNumerable _ (fun b => (c b).open_baseSet)
      (fun b => ⟨b,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),?_⟩
    exact fun b => ⟨c b,inferInstance,Subset.rfl⟩
  exact ((Covering.vector.{0,0} V num).1.1 (track P H n)).1

variable (M : ∀ n, PathMoves P H n)

def alongLevel {n : ℕ} (x : Level (startRank P H) n) (s t : I) :
    P.Fiber (H (x.val,s)) ≃ₗ[ℝ] P.Fiber (H (x.val,t)) :=
  let a := fun u => track P H n (x,u)
  let l : (P.part n).E (a s) ≃ₗ[ℝ] (P.part n).E (a t) :=
    { toEquiv := ((M n).move x s t).toEquiv
      map_add' := fun v w => (M n).respects x s t none v w
      map_smul' := fun r v => (M n).respects x s t (some ⟨r⟩) v v }
  ((atLevel P n (a s)).trans l).trans (atLevel P n (a t)).symm

def alongPath (x : Z) (s t : I) : P.Fiber (H (x,s)) ≃ₗ[ℝ] P.Fiber (H (x,t)) :=
  alongLevel P H M (n := startRank P H x) ⟨x,rfl⟩ s t

theorem along_eq (x : Z) (s t : I) (n : ℕ) (h : startRank P H x = n) :
    alongPath P H M x s t = alongLevel P H M (n := n) ⟨x,h⟩ s t := by subst n; rfl

lemma along_cont {A : Type} [TopologicalSpace A] (x : A → Z) (s t : I)
    (v : ∀ y, P.Fiber (H (x y,s))) (cx : Continuous x)
    (cv : Continuous (fun y => P.point (H (x y,s)) (v y))) :
    Continuous (fun y => P.point (H (x y,t)) (alongPath P H M (x y) s t (v y))) := by
  let r := (startRank P H).comp ⟨x,cx⟩
  apply local_rank r
  intro n
  let a : Level r n → Level (startRank P H) n := fun y => ⟨x y.val,y.property⟩
  have ca : Continuous a := (cx.comp continuous_subtype_val).subtype_mk _
  let b (u : I) (y : Level r n) := track P H n (a y,u)
  have h := (level_cont P n (b s) (fun y => v y.val)).mp (cv.comp continuous_subtype_val)
  have c := (M n).joint a (fun _ => s) (fun _ => t)
    (fun y => atLevel P n (b s y) (v y.val)) ca continuous_const continuous_const h
  apply (level_cont P n (b t) (fun y => alongPath P H M (x y.val) s t (v y.val))).mpr
  refine c.congr ?_
  intro y
  rw [along_eq P H M (x y.val) s t n y.property]
  exact congrArg (fun w => (⟨b t y,w⟩ : (P.part n).Total))
    ((atLevel P n (b t y)).apply_symm_apply
      ((M n).move (a y) s t (atLevel P n (b s y) (v y.val)))).symm

def pathSlide : Slide P (slice H 0) (slice H 1) where
  T x := alongPath P H M x 0 1
  forward x v := along_cont P H M x 0 1 v
  backward x v cx cv := by
    refine (along_cont P H M x 1 0 v cx cv).congr ?_
    intro y
    apply congrArg (P.point (H (x y,0)))
    let n := startRank P H (x y)
    let a : Level (startRank P H) n := ⟨x y,rfl⟩
    let b (u : I) := atLevel P n (track P H n (a,u))
    change (b 0).symm ((M n).move a 1 0 (b 1 (v y))) =
      (b 0).symm (((M n).move a 0 1).symm (b 1 (v y)))
    rw [(M n).reverse]

lemma stationary (x : Z) (hx : ∀ s t, H (x,s) = H (x,t)) (v : P.Fiber (H (x,0))) :
    P.point (H (x,1)) (alongPath P H M x 0 1 v) = P.point (H (x,0)) v := by
  let n := startRank P H x
  let a : Level (startRank P H) n := ⟨x,rfl⟩
  let b (u : I) := track P H n (a,u)
  have h := (M n).stationary a (fun s t => Subtype.ext (hx s t)) 0 1
    (atLevel P n (b 0) v)
  rw [show P.point (H (x,1)) (alongPath P H M x 0 1 v) = _ from
    level_point P n (b 1) (alongPath P H M x 0 1 v),show P.point (H (x,0)) v = _ from
    level_point P n (b 0) v]
  apply congrArg (Sigma.mk n)
  refine Eq.trans ?_ h
  exact congrArg (fun w => (⟨b 1,w⟩ : (P.part n).Total))
    ((atLevel P n (b 1)).apply_symm_apply _)

end Motion

theorem locallyCompactTotal {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (V : PlaneBundle ℝ B) : LocallyCompactSpace V.Total := by
  letI := totalHausdorff V
  haveI : WeaklyLocallyCompactSpace V.Total := by
    constructor
    rintro ⟨n,x⟩
    letI : CompactSpace (Level V.rank n) :=
      isCompact_iff_compactSpace.mp (isClosed_eq V.rank.continuous continuous_const).isCompact
    letI := totalLocal (V.part n)
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
    exact ⟨Sigma.mk n '' K,hK.image continuous_sigmaMk,isOpenMap_sigmaMk.image_mem_nhds hx⟩
  infer_instance

theorem transportCollapse : CollapseSpec.transportCollapse := by
  intro B Z _ _ _ _ V a b K H h0 h1 fix hb
  have ea : a = slice H 0 := ContinuousMap.ext fun z => (h0 z).symm
  have eb : b = slice H 1 := ContinuousMap.ext fun z => (h1 z).symm
  subst a b
  let M := fun n => Classical.choice (pathMoves V H n)
  let D := pathSlide V H M
  let E := lifted V D
  have he := lifted_open V D hb
  letI := totalHausdorff V
  letI := locallyCompactTotal V
  refine ⟨D.T,E,he,fun z v => rfl,fun z h v => stationary V H M z (fix z h) v,
    lift_range V D,⟨collapse E,continuous_collapse he⟩,rfl,rfl,inside he.injective,?_,?_⟩
  · intro y hy
    apply outside (e := E) (y := y)
    rw [show range E = _ from lift_range V D]
    exact hy
  intro m
  let e := thomEquiv V m
  refine ⟨⟨_,(continuous_collapse he).comp e.symm.continuous⟩,rfl,fun x =>
    ⟨(radial_small V m x).le,?_⟩⟩
  exact congrArg (collapse E) (e.symm_apply_apply (↑x))

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.BundleData SmoothManifolds.PartitionData P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential

theorem codimZeroTwist : CollapseSpec.codimZeroTwist := by
  intro n m L B _ _ _ S T i hi hmn V
  letI := T.topologicalManifold.hausdorff
  obtain ⟨ho,e,he,_⟩ := GEO12.Support.Tube.openImage S T i hi hmn
  have h : IsOpenEmbedding i := by
    rw [show ⇑i = Subtype.val ∘ e from funext fun x => (he x).symm]
    exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  exact transportCollapse V i i univ (i.comp ContinuousMap.fst)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) h

open JointTopology.STubeShrink
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem smoothTwist : CollapseSpec.smoothTwist := by
  intro n m L B _ _ _ _ S T i hi hnm
  letI := T.topologicalManifold.hausdorff
  obtain ⟨h⟩ := P202.Geometry.SmoothMetrics.exists_metric T
  obtain ⟨g,D,hs,hd,tubes⟩ := GEO12.Support.Tube.exponentialTube S T i h hi hnm
  refine ⟨h,g,D,hs,hd,?_⟩
  letI := (normalBundle D).topology
  intro U hU hsub
  obtain ⟨r,c,hr,hc,hcr,eb,sub,_,_⟩ :=
    Transverse.Exponential.disk D (tubes U hU hsub)
  let b : C(NormalVector D,B) := ⟨Transverse.Exponential.compressed D r,eb.continuous⟩
  have be (z : NormalVector D) : b z = normalExp D ⟨z.proj,(r z.proj /
      Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩ := rfl
  have bz (x : L) : b (zeroNormal D x) = i x := by
    rw [be]
    simp only [zeroNormal,smul_zero]
    exact (hd x).2.choose
  let a : C(NormalVector D,B) :=
    ⟨fun z => i z.proj,D.embedding.continuous.comp (projCont (normalBundle D).bundle)⟩
  refine ⟨r,c,a,b,hr,hc,hcr,fun _ => rfl,eb,sub,be,bz,?_⟩
  intro V
  let H : C(NormalVector D × I,B) :=
    ⟨fun z => b ⟨z.1.proj,z.2.val • z.1.snd⟩,
      b.continuous.comp (Families.continuous_ray (normalBundle D).bundle)⟩
  refine transportCollapse V a b _ H ?_ ?_ ?_ eb
  · intro z
    change b ⟨z.proj,(0:ℝ) • z.snd⟩ = _
    rw [zero_smul]
    exact bz z.proj
  · intro z
    change b ⟨z.proj,(1:ℝ) • z.snd⟩ = _
    rw [one_smul]
  · rintro _ ⟨x,rfl⟩ s t
    change b ⟨x,s.val • 0⟩ = b ⟨x,t.val • 0⟩
    rw [smul_zero,smul_zero]

section EuclideanChart
open SmoothManifolds.EuclideanTubularData

lemma openSlice {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : I → A → B) (h : IsOpenEmbedding (fun z : I × A => (z.1,f z.1 z.2))) (t : I) :
    IsOpenEmbedding (f t) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((h.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)).snd) ?_ ?_
  · intro x y he
    exact congrArg Prod.snd (h.injective (a₁ := (t,x)) (a₂ := (t,y)) (Prod.ext rfl he))
  intro U ho
  let g := fun z : I × A => (z.1,f z.1 z.2)
  have eq : f t '' U = (fun y => (t,y)) ⁻¹' (g '' (Prod.snd ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(t,x),hx,rfl⟩
    · rintro ⟨⟨s,x⟩,hx,hxy⟩
      change (s,f s x) = (t,y) at hxy
      cases hxy
      exact ⟨x,hx,rfl⟩
  rw [eq]
  exact (h.isOpenMap _ (ho.preimage continuous_snd)).preimage
    (continuous_const.prodMk continuous_id)

variable {n q : ℕ} {M : Type} [TopologicalSpace M]
  (S : SmoothManifold n .euclidean M) (j : M → Euclidean q)

local instance normalAction : MulAction ℝ (NormalTotal S j) where
  smul := normalScale S j
  one_smul z := Subtype.ext (Prod.ext rfl (one_smul ℝ z.val.2))
  mul_smul a b z := Subtype.ext (Prod.ext rfl (mul_smul a b z.val.2))

local instance normalActionCont : ContinuousSMul ℝ (NormalTotal S j) where
  continuous_smul := by
    apply Continuous.subtype_mk
    have c := continuous_subtype_val.comp
      (continuous_snd (X := ℝ) (Y := NormalTotal S j))
    exact c.fst.prodMk (continuous_fst.smul c.snd)

def normalRadius : Radius (NormalTotal S j) where
  ρ x := ‖x.val.2‖
  cont := continuous_subtype_val.snd.norm
  nn _ := norm_nonneg _
  scale a ha z := by
    change ‖a • z.val.2‖ = _
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos ha]

def compressNormal (c : ℝ) := shrink (normalRadius S j) c 1

lemma compress_formula (c : ℝ) (z : NormalTotal S j) :
    compressNormal S j c z = normalScale S j (1 + c * ‖z.val.2‖)⁻¹ z := by
  unfold compressNormal shrink
  rw [show ((1 : I) : ℝ) = 1 from rfl,one_mul]
  rfl

lemma add_more {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    addTube S j c ∘ compressNormal S j d = addTube S j (c+d) := by
  funext z
  rw [Function.comp_apply,compress_formula]
  change j z.val.1 + (1 + c * ‖(1 + d * ‖z.val.2‖)⁻¹ • z.val.2‖)⁻¹ •
    ((1 + d * ‖z.val.2‖)⁻¹ • z.val.2) = j z.val.1 + (1 + (c+d) * ‖z.val.2‖)⁻¹ • z.val.2
  have h : 0 < 1 + d * ‖z.val.2‖ := by positivity
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),smul_smul,← mul_inv]
  have eq : (1 + c * ((1 + d * ‖z.val.2‖)⁻¹ * ‖z.val.2‖)) * (1 + d * ‖z.val.2‖) =
      1 + (c+d) * ‖z.val.2‖ := by
    field_simp
    ring
  rw [eq]

lemma compare_add {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : IsOpenEmbedding (addTube S j c))
    (F : C(OnePoint (Euclidean q),OnePoint (NormalTotal S j)))
    (hf : ⇑F = collapse (addTube S j c)) :
    ∃ G : C(OnePoint (Euclidean q),OnePoint (NormalTotal S j)),
      ⇑G = collapse (addTube S j (c+d)) ∧ F.HomotopicRel G {∞} := by
  let f (t : I) := addTube S j c ∘ shrink (normalRadius S j) d t
  have h : IsOpenEmbedding (fun z : I × NormalTotal S j => (z.1,f z.1 z.2)) :=
    (IsOpenEmbedding.id.prodMap he).comp (shrinking (normalRadius S j) hd)
  refine ⟨⟨_,continuous_collapse (openSlice f h 1)⟩,congrArg collapse (add_more S j hc hd),
    isotopy f h _ _ ?_ rfl⟩
  rw [hf]
  apply congrArg collapse
  funext z
  simp [f,shrink]

lemma independent_add {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : IsOpenEmbedding (addTube S j c)) (he' : IsOpenEmbedding (addTube S j d))
    (F G : C(OnePoint (Euclidean q),OnePoint (NormalTotal S j)))
    (hf : ⇑F = collapse (addTube S j c)) (hg : ⇑G = collapse (addTube S j d)) :
    F.HomotopicRel G {∞} := by
  obtain ⟨A,ha,hfa⟩ := compare_add S j hc hd he F hf
  obtain ⟨B,hb,hgb⟩ := compare_add S j hd hc he' G hg
  rw [add_comm d c] at hb
  have : A = B := ContinuousMap.ext fun x => congrFun (ha.trans hb.symm) x
  subst B
  exact hfa.trans hgb.symm

theorem boundedEuclidean : CollapseSpec.boundedEuclidean := by
  intro n q M _ _ S T ht j hj U hu hjU
  obtain ⟨N,_,V,W,hV,hW,e,hz,_,he,_⟩ := GEO12.Support.Tube.euclidean S T ht j hj
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun x => (hj.1 x).1
  obtain ⟨R,_,hr⟩ := (isCompact_range cj).isBounded.exists_pos_norm_lt
  let O := V ∩ (normalAddition S j) ⁻¹' (U ∩ Metric.ball 0 R)
  have co : IsOpen O := hV.inter ((hu.inter Metric.isOpen_ball).preimage
    ((cj.comp continuous_subtype_val.fst).add continuous_subtype_val.snd))
  obtain ⟨D,hD,hdo⟩ := isOpen_induced_iff.mp co
  have incl : (univ : Set M) ×ˢ ({0} : Set (Euclidean q)) ⊆ D := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    subst y
    change normalZero S j x ∈ Subtype.val ⁻¹' D
    rw [hdo]
    refine ⟨hz x,?_⟩
    change j x + 0 ∈ U ∩ Metric.ball 0 R
    rw [add_zero]
    exact ⟨hjU ⟨x,rfl⟩,mem_ball_zero_iff.mpr (hr _ ⟨x,rfl⟩)⟩
  obtain ⟨A,B,_,hB,ha,hb,hab⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hD incl
  obtain ⟨r,hpos,hs⟩ := Metric.isOpen_iff.mp hB _ (hb (mem_singleton _))
  let c := r⁻¹
  have hc : 0 < c := inv_pos.mpr hpos
  have small (z : NormalTotal S j) : compressNormal S j c z ∈ O := by
    rw [← hdo,compress_formula]
    apply hab
    refine ⟨ha (mem_univ _),hs (mem_ball_zero_iff.mpr ?_)⟩
    change ‖(1 + c * ‖z.val.2‖)⁻¹ • z.val.2‖ < r
    have h : 0 < 1 + c * ‖z.val.2‖ := by positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_eq_div,div_lt_iff₀ h,
      mul_add,mul_one,← mul_assoc,show r * c = 1 from mul_inv_cancel₀ hpos.ne',one_mul]
    exact lt_add_of_pos_left _ hpos
  let a : NormalTotal S j → V := fun z => ⟨compressNormal S j c z,(small z).1⟩
  have op : IsOpenEmbedding a := hV.isOpenEmbedding_subtypeVal.of_comp a
    (openSlice _ (shrinking (normalRadius S j) hc.le) 1)
  have eq (z : NormalTotal S j) : normalAddition S j (compressNormal S j c z) = addTube S j c z := by
    rw [compress_formula]
    rfl
  have embed : IsOpenEmbedding (addTube S j c) := by
    have fe : addTube S j c = Subtype.val ∘ e ∘ a := funext fun z =>
      (eq z).symm.trans (he (a z)).symm
    rw [fe]
    exact hW.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp op)
  refine ⟨c,R,hc,embed,?_,?_,⟨_,continuous_collapse embed⟩,rfl,rfl,inside embed.injective,
    fun _ h => outside h,?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [← eq]
    exact (small z).2.1
  · intro z
    rw [← eq]
    exact mem_ball_zero_iff.mp (small z).2.2
  · exact fun d hd he' G hg => independent_add S j hc.le hd embed he' _ G rfl hg

end EuclideanChart

namespace Relative
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData Specs.Geo06.TubularParametrizations

theorem ends : CollapseSpec.Relative.ends := by
  intro Y V _ _ _ _ _ s _ b hb hz he
  obtain ⟨H,hH,slices⟩ := slab b hb
  refine ⟨H,hH,?_⟩
  intro t ht
  let S := {x : s | x.val.1 = t}
  let inc : S × V → s × V := Prod.map Subtype.val id
  let a := fun z : S × V => (b (inc z)).2
  have level (x : s) (v : V) : (b (x,v)).1 = t ↔ x.val.1 = t := by
    by_cases h : x.val.1 ∈ ({0,1} : Set I)
    · let f := fun w : V => (b (x,w)).1
      have c : Continuous f := (hb.continuous.comp (continuous_const.prodMk continuous_id)).fst
      have fin : (range f).Finite := ((Set.finite_singleton (1 : I)).insert 0).subset
        (by rintro _ ⟨w,rfl⟩; exact (he (x,w)).mpr h)
      have pc := isPreconnected_range c
      have eq : f v = f 0 := (pc.isDiscrete_iff_subsingleton.mp fin.isDiscrete)
        (mem_range_self v) (mem_range_self 0)
      change f v = t ↔ _
      rw [eq,show f 0 = x.val.1 from congrArg Prod.fst (hz x)]
    · exact iff_of_false (fun e => h ((he (x,v)).mp (e.symm ▸ ht)))
        (fun e => h (e.symm ▸ ht))
  have comm (z : S × V) : b (inc z) = (t,a z) :=
    Prod.ext ((level z.1.val z.2).mpr z.1.property) rfl
  have hin : IsEmbedding inc := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hi : Function.Injective a := by
    intro z w h
    apply hin.injective
    apply hb.injective
    rw [comm,comm,h]
  have full (y : Y) (hy : (t,y) ∈ range b) : y ∈ range a := by
    obtain ⟨⟨x,v⟩,e⟩ := hy
    exact ⟨(⟨x,(level x v).mp (congrArg Prod.fst e)⟩,v),congrArg Prod.snd e⟩
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hb.continuous.comp hin.continuous).snd hi ?_,comm,
    slices t a hi Subtype.val (fun z => (comm z).symm) full⟩
  intro U hU
  obtain ⟨W,hW,eq⟩ := hin.isInducing.isOpen_iff.mp hU
  have imageEq : a '' U = (fun y => (t,y)) ⁻¹' b '' W := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨inc z,show z ∈ inc ⁻¹' W from eq.symm ▸ hz,comm z⟩
    · rintro ⟨⟨x,v⟩,hw,e⟩
      rw [← eq]
      exact ⟨(⟨x,(level x v).mp (congrArg Prod.fst e)⟩,v),hw,congrArg Prod.snd e⟩
  change IsOpen (a '' U)
  rw [imageEq]
  exact (hb.isOpenMap W hW).preimage (continuous_const.prodMk continuous_id)

lemma small_product {A V : Type} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Set (A × V))
    (h : ∀ x, (x,0) ∈ interior D) :
    ∃ c : ℝ, 0 < c ∧
      let f := fun z : A × V => (z.1,(1 + c * ‖z.2‖)⁻¹ • z.2)
      IsOpenEmbedding f ∧ ∀ z, f z ∈ D := by
  obtain ⟨U,W,_,ho,hu,hw,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := A)) (isCompact_singleton (x := (0 : V))) isOpen_interior
    (show (univ : Set A) ×ˢ ({0} : Set V) ⊆ interior D from by
      rintro ⟨x,y⟩ ⟨_,hy⟩
      change y = 0 at hy
      subst y
      exact h x)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho _ (hw (mem_singleton _))
  let c := r⁻¹
  have hc : 0 < c := inv_pos.mpr hr
  let R : Radius V := ⟨norm,continuous_norm,norm_nonneg,fun a ha x => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]⟩
  refine ⟨c,hc,?_,?_⟩
  · have e : shrink R c 1 = fun x : V => (1 + c * ‖x‖)⁻¹ • x := by
      funext x
      simp [shrink,R]
    have op := openSlice _ (shrinking R hc.le) 1
    rw [e] at op
    exact IsOpenEmbedding.id.prodMap op
  · intro z
    apply interior_subset
    apply sub
    refine ⟨hu (mem_univ _),hs (mem_ball_zero_iff.mpr ?_)⟩
    change ‖(1 + c * ‖z.2‖)⁻¹ • z.2‖ < r
    have p : 0 < 1 + c * ‖z.2‖ := by positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_eq_div,div_lt_iff₀ p,
      mul_add,mul_one,← mul_assoc,show r * c = 1 from mul_inv_cancel₀ hr.ne',one_mul]
    exact lt_add_of_pos_left _ hr

open GEO12.Support.Tube.Collar

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem framedTube : CollapseSpec.Relative.framedTube := by
  intro n m a b Y _ s _ S T C B h hi matchCollar N
  letI := normalTopology N
  intro φ Φ hΦ
  obtain ⟨τ,δ,hδ,collar⟩ :=
    GEO12.Support.Tube.collared S T C B h hi matchCollar N
  let Q := τ.tube
  let K := intrinsicBoundary T
  let strip := (Subtype.val : C.neighborhood → s) ''
    (C.toHomeomorph '' {z : CollarSource S | z.2.val < δ})
  have op : IsOpen strip := C.isOpen_neighborhood.isOpenMap_subtype_val _
    (C.toHomeomorph.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const))
  have incl : intrinsicBoundary S ⊆ strip := by
    intro p hp
    exact ⟨_,⟨(⟨p,hp⟩,timeZero),hδ,rfl⟩,C.zero_section ⟨p,hp⟩⟩
  have onStrip (x : s) (v : NormalFiber N x) (hx : x ∈ strip)
      (hv : (⟨x,v⟩ : NormalTotal N) ∈ Q.source) :
      Q.map ⟨x,v⟩ ∈ K ↔ x.val ∈ K := by
    obtain ⟨_,⟨⟨p,t⟩,ht,rfl⟩,rfl⟩ := hx
    obtain ⟨L,hl⟩ := collar p t ht
    obtain ⟨w,rfl⟩ := L.surjective v
    obtain ⟨hy,eq⟩ := (hl w).2 ((hl w).1.mpr hv)
    change τ.tube.map _ ∈ intrinsicBoundary T ↔
      (C.toHomeomorph (p,t)).val ∈ Subtype.val ⁻¹' intrinsicBoundary T
    rw [eq,h,collar_boundary_iff,collar_boundary_iff]
  let D : Set (s × Euclidean (m-n)) := {z | Φ z ∈ Q.source ∧
    (Q.map (Φ z) ∈ K ↔ z.1.val ∈ K)}
  have zero (x : s) : Φ (x,0) = (⟨x,0⟩ : NormalTotal N) := by
    change (⟨x,φ x 0⟩ : NormalTotal N) = _
    rw [map_zero]
  have good (x : s) : (x,0) ∈ interior D := by
    have h0 : Φ (x,0) ∈ Q.source := (zero x).symm ▸ Q.zero_mem x
    have c := hΦ.continuous.continuousAt (x := (x,0))
    have u := c.preimage_mem_nhds (Q.open_source.mem_nhds h0)
    rw [mem_interior_iff_mem_nhds]
    by_cases hx : x.val ∈ K
    · have hs := op.mem_nhds (incl (show x ∈ intrinsicBoundary S by rw [← h]; exact hx))
      filter_upwards [u,continuousAt_fst.preimage_mem_nhds hs] with z hz hstrip
      exact ⟨hz,onStrip z.1 (φ z.1 z.2) hstrip hz⟩
    · have away := (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary T).isOpen_compl
      have hq : Q.map (Φ (x,0)) ∉ K := by rw [zero,Q.zero_eq]; exact hx
      have cm := ((Q.smooth _ h0).1.comp c)
      filter_upwards [u,cm.preimage_mem_nhds (away.mem_nhds hq),
        (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
          (away.mem_nhds hx)] with z hz h1 h2
      exact ⟨hz,iff_of_false h1 h2⟩
  obtain ⟨c,hc,hop,hm⟩ := small_product D good
  let f := fun z : s × Euclidean (m-n) => (z.1,(1+c*‖z.2‖)⁻¹ • z.2)
  let d := Φ ∘ f
  refine ⟨τ,c,δ,hc,hδ,collar,fun z => (hm z).1,?_,?_,fun z => (hm z).2⟩
  · let e : Q.source ≃ₜ Q.target :=
      { toEquiv := Q.bijOn.equiv Q.map
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact continuous_iff_continuousAt.mpr fun z =>
            (Q.smooth _ z.property).1.comp continuousAt_subtype_val
        continuous_invFun := by
          apply Continuous.subtype_mk
          exact continuous_iff_continuousAt.mpr fun z => (Q.inverse_smooth z).1 }
    let j : s × Euclidean (m-n) → Q.source := fun z => ⟨d z,(hm z).1⟩
    have hj : IsOpenEmbedding j := Q.open_source.isOpenEmbedding_subtypeVal.of_comp j
      (hΦ.isOpenEmbedding.comp hop)
    exact Q.open_target.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp hj)
  · intro x
    change Q.map (Φ (x,(1+c*‖(0 : Euclidean (m-n))‖)⁻¹ • 0)) = x.val
    rw [smul_zero,zero,Q.zero_eq]

end Relative

section BundleComparison
variable {B : Type} [TopologicalSpace B] (P : PlaneBundle ℝ B) (m : P.Metric)

local instance totalAction : MulAction ℝ P.Total where
  smul := dilate P
  one_smul x := by
    rcases x with ⟨i,⟨b,v⟩⟩
    exact congrArg (fun w => (⟨i,⟨b,w⟩⟩ : P.Total)) (one_smul ℝ v)
  mul_smul a b x := by
    rcases x with ⟨i,⟨p,v⟩⟩
    exact congrArg (fun w => (⟨i,⟨p,w⟩⟩ : P.Total)) (mul_smul a b v)

local instance totalActionCont : ContinuousSMul ℝ P.Total where
  continuous_smul := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨r,i,x⟩
    have op := (IsOpenEmbedding.id (X := ℝ)).prodMap
      (IsOpenEmbedding.sigmaMk («σ» := fun i => (P.part i).Total) (i := i))
    apply (op.continuousAt_iff (g := fun z : ℝ × P.Total => z.1 • z.2) (x := (r,x))).mp
    exact ((continuous_sigmaMk (i := i) («σ» := fun k => (P.part k).Total)).comp (varying_scale (P.part i) Prod.fst Prod.snd
      continuous_fst continuous_snd)).continuousAt

def bundleRadius : Radius P.Total where
  ρ := length P m
  nn _ := Real.sqrt_nonneg _
  cont := (radiusSq_cont P m).sqrt
  scale a ha x := length_scale P m x a ha.le

lemma bundleDisk [CompactSpace B] [T2Space B] :
    IsCompact {x | (bundleRadius P m).ρ x ≤ 1} := by
  change IsCompact {x | Real.sqrt (normSq P m x) ≤ 1}
  simp only [Real.sqrt_le_one]
  exact isCompact_iff_compactSpace.mpr (diskCompact P m)

variable {A : Type} [TopologicalSpace A] (U : Set A)
  (ray : I × U → A) (f g : C(A,OnePoint P.Total))

open Classical in
def straighten (z : I × U) : OnePoint P.Total :=
  if z.1 = 0 then f z.2.val else
    OnePoint.map (dilate P z.1.val⁻¹) (g (ray z))

lemma straighten_zero (x : U) : straighten P U ray f g (0,x) = f x.val := by
  simp [straighten]

lemma straighten_pos (x : U) (t : I) (ht : t ≠ 0) :
    straighten P U ray f g (t,x) = OnePoint.map (dilate P t.val⁻¹) (g (ray (t,x))) := by
  simp [straighten,ht]

theorem straighten_continuous (h : NormalTerm P U ray f g) :
    Continuous (straighten P U ray f g) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,x⟩
  obtain ⟨W,ho,hx,n,b,e,F,J,ce,hz,hd,cj,hf,hg⟩ := h x
  obtain ⟨H,h0,hscale,_⟩ := rescale F J hz hd cj
  let a : I × W → I × U := Prod.map id Subtype.val
  have ha : IsOpenEmbedding a := IsOpenEmbedding.id.prodMap ho.isOpenEmbedding_subtypeVal
  apply (ha.continuousAt_iff (g := straighten P U ray f g) (x := (s,⟨x,hx⟩))).mp
  apply Continuous.continuousAt
  apply (OnePoint.continuous_coe.comp (ce.comp (continuous_id.prodMk H.continuous))).congr
  rintro ⟨t,w⟩
  change ↑(P.point (b (t,w)) (e (t,w) (H (t,w)))) = straighten P U ray f g (t,w.val)
  by_cases ht : t = 0
  · subst t
    rw [straighten_zero,h0]
    exact (hf w).symm
  simp only [Function.comp_apply] at hg
  rw [straighten_pos _ _ _ _ _ _ _ ht,hg,OnePoint.map_some,← hscale,map_smul]
  apply congrArg OnePoint.some
  have hne : t.val ≠ 0 := fun eq => ht (Subtype.ext eq)
  exact congrArg (P.point (b (t,w))) (inv_smul_smul₀ hne (e (t,w) (H (t,w)))).symm

lemma scale_away (x : OnePoint P.Total) (hx : x ∉ coreImage P m)
    (r : ℝ) (hr : 0 < r) : OnePoint.map (dilate P r) x ∉ coreImage P m := by
  cases x with
  | infty => exact OnePoint.infty_notMem_image_coe
  | coe x =>
    change (↑(dilate P r x) : OnePoint P.Total) ∉ OnePoint.some '' {z | length P m z = 0}
    rw [OnePoint.coe_injective.mem_set_image,mem_ofPred_eq,length_scale _ _ _ _ hr.le]
    exact mul_ne_zero hr.ne' (fun h => hx ⟨x,h,rfl⟩)

theorem bundleComparison : CollapseSpec.bundleComparison := by
  classical
  intro A B _ _ _ _ _ P m p f g hf hg U hu hp ofF ofG ray endpt away term
  letI := totalHausdorff P
  letI := locallyCompactTotal P
  let H := straighten P U ray f g
  let L (z : I × A) : OnePoint P.Total := if h : z.2 ∈ U then H (z.1,⟨z.2,h⟩) else ∞
  have val (t : I) (x : A) (hx : x ∈ U) : L (t,x) = H (t,⟨x,hx⟩) :=
    dite_eq_left hx
  apply local_comparison (coreImage P m) ∞
    (radial_pinch (bundleRadius P m) (bundleDisk P m)) p f g hf hg U hu hp ofF ofG L
  · rw [continuousOn_iff_continuous_domRestrict]
    have c : Continuous (fun z : (Prod.snd ⁻¹' U : Set (I × A)) =>
        (z.val.1,(⟨z.val.2,z.property⟩ : U))) :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    exact ((straighten_continuous P U ray f g term).comp c).congr
      (fun z => (val _ _ z.property).symm)
  · intro x hx
    rw [val 0 x hx]
    exact straighten_zero _ _ _ _ _ _
  · intro x hx
    rw [val 1 x hx]
    unfold H
    rw [straighten_pos _ _ _ _ _ _ _ one_ne_zero,endpt]
    have h : dilate P ((1 : I).val)⁻¹ = id := by
      rw [show (1 : I).val = 1 from rfl,inv_one]
      exact funext fun x => one_smul ℝ x
    rw [h,OnePoint.map_id]
    rfl
  · intro t x hx
    have hmem := hu.closure_eq.subset hx.1
    rw [val _ _ hmem]
    unfold H
    by_cases ht : t = 0
    · subst t
      rw [straighten_zero]
      exact ofF _ hx.2
    rw [straighten_pos _ _ _ _ _ _ _ ht]
    exact scale_away P m _ (away _ hx t ht) _ (inv_pos.mpr
      (lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))))

end BundleComparison

section Transverse
variable {B L Z A X : Type} [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace A]
  (P : PlaneBundle ℝ B)

lemma reindexTerm {f : Z → OnePoint P.Total} {g : I × Z → OnePoint P.Total}
    (h : RayTerm P f g) (a : A → Z) (ha : Continuous a) :
    RayTerm P (f ∘ a) (fun z => g (z.1,a z.2)) := by
  intro x
  obtain ⟨W,ho,hx,n,b,e,F,J,ce,hz,hd,cj,h0,h1⟩ := h (a x)
  let k : (a ⁻¹' W) → W := fun y => ⟨a y.val,y.property⟩
  have ck : Continuous k := (ha.comp continuous_subtype_val).subtype_mk _
  let i := Prod.map (id : I → I) k
  refine ⟨a ⁻¹' W,ho.preimage ha,hx,n,b ∘ i,fun y => e (i y),F ∘ k,J ∘ k,
    ce.comp ((continuous_id.prodMap ck).prodMap continuous_id),fun y => hz (k y),
    fun y => hd (k y),cj.comp (ck.prodMap continuous_id),fun y => h0 (k y),
    fun t y => h1 t (k y)⟩

lemma core_preimage {e : P.Total → X} (he : Function.Injective e) (m : P.Metric) :
    collapse e ⁻¹' coreImage P m = OnePoint.some '' (e '' zeros P m) := by
  ext p
  cases p with
  | infty => exact iff_of_false OnePoint.infty_notMem_image_coe OnePoint.infty_notMem_image_coe
  | coe x =>
    rw [OnePoint.coe_injective.mem_set_image]
    change inverse e x ∈ OnePoint.some '' zeros P m ↔ _
    exact ⟨fun ⟨y,hy,eq⟩ => ⟨y,hy,(finite_iff he _ _).mp eq.symm⟩,
      fun ⟨y,hy,eq⟩ => ⟨y,hy,((finite_iff he _ _).mpr eq).symm⟩⟩

lemma zeros_compact [T2Space B] [CompactSpace B] (m : P.Metric) :
    IsCompact (zeros P m) := by
  have cl : IsClosed (zeros P m) := isClosed_eq (radiusSq_cont P m).sqrt continuous_const
  exact (bundleDisk P m).of_isClosed_subset cl
    (fun x hx => le_trans (le_of_eq (show length P m x = 0 from hx)) zero_le_one)

set_option maxHeartbeats 900000 in
theorem transverseChartComparison : CollapseSpec.transverseChartComparison := by
  intro X Y L B _ _ _ _ _ _ _ _ _ _ _ _ N n P m j e hj he u l hu hl pre der charts
  let F : C(OnePoint X,OnePoint P.Total) := ⟨l ∘ collapse j,
    l.continuous.comp (continuous_collapse hj)⟩
  let G : C(OnePoint X,OnePoint P.Total) := ⟨collapse e ∘ u,
    (continuous_collapse he).comp u.continuous⟩
  refine ⟨F,G,rfl,rfl,?_⟩
  let E := OnePoint.some ∘ j
  have hE := OnePoint.isOpenEmbedding_coe.comp hj
  let K := E '' zeros N n
  have pf : F ⁻¹' coreImage P m = K := by
    change collapse j ⁻¹' (l ⁻¹' coreImage P m) = _
    rw [der,core_preimage N hj.injective,← image_comp]
  have pg : G ⁻¹' coreImage P m = K := by
    change u ⁻¹' (collapse e ⁻¹' coreImage P m) = _
    rw [core_preimage P he.injective,pre,← image_comp]
  obtain ⟨W,ho,hW,hterm⟩ := charts
  have hk : IsCompact K := (zeros_compact N n).image hE.continuous
  have inc : K ⊆ E '' W := image_mono hW
  obtain ⟨V,hv,hkv,hcl⟩ := hk.exists_isOpen_closure_subset
    ((hE.isOpenMap W ho).mem_nhdsSet.mpr inc)
  let U := closure V
  have hin : K ⊆ interior U := hkv.trans (interior_maximal subset_closure hv)
  have avoid : ∞ ∉ U := by
    intro h
    obtain ⟨x,_,hx⟩ := hcl h
    exact OnePoint.coe_ne_infty _ hx
  have choose : ∀ z : U, ∃ x : W, E x.val = z.val := by
    intro z
    obtain ⟨x,hx,h⟩ := hcl z.property
    exact ⟨⟨x,hx⟩,h⟩
  choose a ha using choose
  have ca : Continuous a := IsInducing.subtypeVal.continuous_iff.mpr
    (hE.isInducing.continuous_iff.mpr (continuous_subtype_val.congr
      (fun z => (ha z).symm)))
  let ray := fun z : I × U => E (fiberScale N z.1.val (a z.2).val)
  refine bundleComparison P m ∞ F G hl ?_ U isClosed_closure avoid ?_ ?_ ray ?_ ?_ ?_
  · change collapse e (u ∞) = ∞
    rw [hu]
    rfl
  · intro x hx h
    exact hx (hin (pf ▸ (show x ∈ F ⁻¹' coreImage P m from h)))
  · intro x hx h
    exact hx (hin (pg ▸ (show x ∈ G ⁻¹' coreImage P m from h)))
  · intro x
    change E (fiberScale N 1 (a x).val) = _
    simp only [CollapseSpec.fiberScale,one_smul]
    exact ha x
  · intro x hx t ht bad
    have hmem : ray (t,x) ∈ K := pg ▸ (show ray (t,x) ∈ G ⁻¹' coreImage P m from bad)
    have small : fiberScale N t.val (a x).val ∈ zeros N n :=
      hE.injective.mem_set_image.mp hmem
    have pos : t.val ≠ 0 := fun h => ht (Subtype.ext h)
    have z : (a x).val ∈ zeros N n := by
      change length N n (dilate N t.val (a x).val) = 0 at small
      rw [length_scale _ _ _ _ t.property.1] at small
      exact (mul_eq_zero.mp small).resolve_left pos
    exact hx.2 (hin ⟨_,z,ha x⟩)
  · have eq : (fun x : U => F x.val) = fun x => l ↑(a x).val := by
      funext x
      rw [← ha x]
      exact congrArg l (inside hj.injective (a x).val)
    unfold NormalTerm
    rw [eq]
    exact reindexTerm P hterm a ca

end Transverse

theorem tubeIndependence : CollapseSpec.tubeIndependence := by
  intro X L _ _ _ _ _ _ N n j e hj he fixed charts
  have eq : e '' zeros N n = j '' zeros N n :=
    Set.EqOn.image_eq (fun x hx => (fixed x hx).symm)
  exact transverseChartComparison N n N n j e hj he (ContinuousMap.id _) (ContinuousMap.id _)
    rfl rfl (by rw [eq]; rfl) rfl charts

section Isotopy
open Transport
variable {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
  (P : PlaneBundle ℝ B) (a : C(Z,B)) (b : C(I × Z,B))
  (D : Slide P (a.comp ContinuousMap.snd) b)

def liftAt (t : I) (w : (P.pullback a).Total) : P.Total :=
  let V := P.pullback a
  P.point (b (t,V.proj w)) (D.T (t,V.proj w) (V.vector w))

def trackLift (z : I × (P.pullback a).Total) := (z.1,liftAt P a b D z.1 z.2)

theorem track_cont : Continuous (trackLift P a b D) := by
  let V := P.pullback a
  have cp := proj_cont V
  have cv := (pull_cont P a V.proj cp V.vector).mp (taut V)
  exact continuous_fst.prodMk (D.forward (Prod.map id V.proj)
    (fun z => V.vector z.2) (continuous_id.prodMap cp) (cv.comp continuous_snd))

theorem track_reflect (hb : IsOpenEmbedding (fun z : I × Z => (z.1,b z)))
    {A : Type} [TopologicalSpace A] (u : A → I × (P.pullback a).Total)
    (hc : Continuous (trackLift P a b D ∘ u)) : Continuous u := by
  let V := P.pullback a
  let x := (Prod.map id V.proj) ∘ u
  let v (y : A) := V.vector (u y).2
  have cx : Continuous x := hb.isInducing.continuous_iff.mpr
    (hc.fst.prodMk ((proj_cont P).comp hc.snd))
  have c := D.backward x (fun y => D.T (x y) (v y)) cx hc.snd
  refine Continuous.prodMk hc.fst ?_
  apply Continuous.congr ((pull_cont P a _ cx.snd _).mpr c)
  intro y
  exact (congrArg (V.point (x y).2) ((D.T (x y)).symm_apply_apply (v y))).trans
    (point_vector V (u y).2)

theorem track_open (hb : IsOpenEmbedding (fun z : I × Z => (z.1,b z))) :
    IsOpenEmbedding (trackLift P a b D) := by
  let k := trackLift P a b D
  have inj : Function.Injective k := by
    rintro ⟨t,i,⟨⟨x,hx⟩,v⟩⟩ ⟨u,j,⟨⟨y,hy⟩,w⟩⟩ eq
    subst i j
    have e : (t,x) = (u,y) := hb.injective (congrArg (Prod.map id P.proj) eq)
    cases e
    have ev : v = w := (D.T (t,x)).injective
      (point_inj P (b (t,x)) (congrArg Prod.snd eq))
    subst w
    rfl
  have ran : range k = Prod.map id P.proj ⁻¹' range (fun z : I × Z => (z.1,b z)) := by
    ext y
    constructor
    · rintro ⟨⟨t,w⟩,rfl⟩
      exact ⟨(t,(P.pullback a).proj w),rfl⟩
    · rcases y with ⟨t,i,⟨⟨y,hy⟩,w⟩⟩
      subst i
      rintro ⟨⟨s,z⟩,h⟩
      change (s,b (s,z)) = (t,y) at h
      cases h
      refine ⟨(t,(P.pullback a).point z ((D.T (t,z)).symm w)),Prod.ext rfl ?_⟩
      exact congrArg (P.point (b (t,z))) ((D.T (t,z)).apply_symm_apply w)
  let e := Equiv.ofInjective k inj
  have ce : Continuous e.symm := by
    apply track_reflect P a b D hb
    exact continuous_subtype_val.congr (fun y => congrArg Subtype.val (e.apply_symm_apply y).symm)
  let E : (I × (P.pullback a).Total) ≃ₜ range k :=
    ⟨e,(track_cont P a b D).subtype_mk _,ce⟩
  have ho : IsOpen (range k) := by
    rw [ran]
    exact hb.isOpen_range.preimage (continuous_id.prodMap (proj_cont P))
  exact ho.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding

theorem familyTwist : CollapseSpec.familyTwist := by
  intro Z B _ _ _ _ P a b H h0 h1 hb
  have e0 : slice H 0 = a.comp ContinuousMap.snd := ContinuousMap.ext h0
  have e1 : slice H 1 = b := ContinuousMap.ext h1
  let M := fun n => Classical.choice (pathMoves P H n)
  have aux (A B' : C(I × Z,B)) (hA : slice H 0 = A) (hB : slice H 1 = B') :
      ∃ D : Slide P A B', ∀ y, (∀ s t, H (y,s) = H (y,t)) →
        ∀ v, P.point (B' y) (D.T y v) = P.point (A y) v := by
    subst A B'
    exact ⟨pathSlide P H M,stationary P H M⟩
  obtain ⟨D,hD⟩ := aux _ _ e0 e1
  let E := liftAt P a b D
  have he := track_open P a b D hb
  letI := totalHausdorff P
  letI := locallyCompactTotal P
  exact ⟨D.T,E,fun _ _ _ => rfl,hD,he,familyContinuous E he,
    ⟨_,continuous_collapse (openSlice E he 0)⟩,⟨_,continuous_collapse (openSlice E he 1)⟩,
    rfl,rfl,isotopy E he _ _ rfl rfl⟩

end Isotopy

theorem nestedComparison : CollapseSpec.nestedComparison := by
  intro X Z L _ _ _ _ _ _ _ N Q n j k d hj hk hd fixed charts
  rw [← nested hj.injective hk.injective]
  exact tubeIndependence (N.sum Q) n (j ∘ k) d (hj.comp hk) hd fixed charts

end IndexGeometry.TOP05.Collapse
end

noncomputable section
open Set Topology
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.Collapse
open CollapseSpec CollapseSpec.Geometry JointGeometry.Spectra.Specs Thom
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open SmoothManifolds.BundleData P202.CurveConnectionData
open Transverse Transverse.Moving Transport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open private join_cont tubeMap tube_open tube_pair tube_fixed act compare_sum
  lin lin_pair decompose from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse
namespace Geometry
variable {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {n m k d : ℕ}
  {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
  {i : C(L,X)}

abbrev normal (A : Coordinates S T i) : Normal L X where
  n := n
  m := m
  S := S
  T := T
  i := i
  emb := A.emb
  E := A.E
  ι := A.ι
  bundle := A.bundle
  model := A.model
  di := A.di
  diff := A.diff
  q := A.q
  onto := A.onto
  ker := A.ker

abbrev tube {A : Coordinates S T i} {j : C(A.N.Total,X)} (a : Tubular A j) : Tube (normal A) :=
  ⟨j,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩

section Quotient
variable [CompactSpace L] [CompactSpace X] [T2Space L] [T2Space X]
  (V : PlaneBundle ℝ X) (W : PlaneBundle ℝ L) (g : V.Metric) (h : W.Metric)

lemma radial_eq (z : OnePoint V.Total) : radialClass V g z = thomEquiv V g z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp only [radialClass,OnePoint.elim_some,dite_eq_left (radial_small V g z).le]
    rfl

lemma represent {f : OnePoint V.Total → OnePoint W.Total} (cf : Continuous f) (hf : f ∞ = ∞) :
    ∃! F : BasedMap (space V g) (space W h), Represents f F := by
  let a := thomEquiv V g
  let b := thomEquiv W h
  let F : BasedMap (space V g) (space W h) :=
    ⟨⟨fun x => b (f (a.symm x)),b.continuous.comp (cf.comp a.symm.continuous)⟩,
     show b (f ∞) = _ by rw [hf]; rfl⟩
  have hF : Represents f F := by
    intro z
    rw [radial_eq,radial_eq]
    exact congrArg (b ∘ f) (a.symm_apply_apply z)
  refine ⟨F,hF,fun G hG => BasedMap.ext ?_⟩
  intro x
  obtain ⟨z,rfl⟩ := a.surjective x
  rw [show a z = radialClass V g z from (radial_eq V g z).symm,hG,hF]

lemma realize (k : W.Total → V.Total) (hk : IsOpenEmbedding k) :
    ∃! F : BasedMap (space V g) (space W h), Represents (collapse k) F := by
  let := totalHausdorff V
  let := locallyCompactTotal V
  exact represent V W g h (continuous_collapse hk) rfl

lemma descend {f f' : C(OnePoint V.Total,OnePoint W.Total)}
    (H : f.HomotopicRel f' {∞})
    {F G : BasedMap (space V g) (space W h)}
    (hF : Represents f F) (hG : Represents f' G) :
    F.hom.HomotopicRel G.hom {(space V g).point} := by
  obtain ⟨H⟩ := H
  let a := thomEquiv V g
  let b := thomEquiv W h
  have endpoint (c : OnePoint V.Total → OnePoint W.Total)
      (R : BasedMap (space V g) (space W h)) (hr : Represents c R) (x : space V g) :
      b (c (a.symm x)) = R x := by
    have e := hr (a.symm x)
    rw [radial_eq,radial_eq,show thomEquiv V g (a.symm x) = x from a.apply_symm_apply x] at e
    exact e.symm
  refine ⟨{ toFun := fun z => b (H (z.1,a.symm z.2))
            continuous_toFun := b.continuous.comp (H.continuous.comp
              (continuous_fst.prodMk (a.symm.continuous.comp continuous_snd)))
            map_zero_left := fun x => (congrArg b (H.apply_zero _)).trans (endpoint f F hF x)
            map_one_left := fun x => (congrArg b (H.apply_one _)).trans (endpoint f' G hG x)
            prop' := ?_ }⟩
  rintro t _ rfl
  exact (congrArg b (H.prop t ∞ rfl)).trans (endpoint f F hF (space V g).point)

lemma pullRep (f : C(L,X)) :
    Represents (OnePoint.map (pullbackTotal V f)) (pullbackMap V g f) := by
  intro z
  rw [radial_eq,radial_eq]
  induction z using OnePoint.rec <;> rfl

end Quotient

lemma rep_comp {V : PlaneBundle ℝ X} {W : PlaneBundle ℝ L} {U : PlaneBundle ℝ Y}
    {g : V.Metric} {h : W.Metric} {r : U.Metric}
    {f : OnePoint V.Total → OnePoint W.Total} {k : OnePoint W.Total → OnePoint U.Total}
    {F : BasedMap (space V g) (space W h)} {G : BasedMap (space W h) (space U r)}
    (hk : Represents k G) (hf : Represents f F) : Represents (k ∘ f) (G.comp F) := by
  intro z
  exact (congrArg G (hf z)).trans (hk _)

end Geometry
namespace SumTube
open PlaneBundle
variable {X : Type} [TopologicalSpace X] (N : PlaneBundle ℝ X)
variable {B : Type} [TopologicalSpace B] (V : PlaneBundle ℝ B) (i : C(X,B))

def origin : C(N.Total,B) := i.comp ⟨N.proj,proj_cont N⟩

def merge (p : (V.pullback (origin N i)).Total) : (N.sum (V.pullback i)).Total :=
  let A := V.pullback (origin N i)
  let z := A.proj p
  (N.sum (V.pullback i)).point (N.proj z)
    (Nested.block N (V.pullback i) (N.proj z) (N.vector z,A.vector p))

def separate (p : (N.sum (V.pullback i)).Total) : (V.pullback (origin N i)).Total :=
  let R := N.sum (V.pullback i)
  let x := R.proj p
  let w := (Nested.block N (V.pullback i) x).symm (R.vector p)
  (V.pullback (origin N i)).point (N.point x w.1) w.2

def sumHomeo : (V.pullback (origin N i)).Total ≃ₜ (N.sum (V.pullback i)).Total where
  toFun := merge N V i
  invFun := separate N V i
  left_inv := by
    rintro ⟨j,⟨⟨⟨k,⟨⟨x,hx⟩,u⟩⟩,hj⟩,v⟩⟩
    subst j k
    let f := fun w : N.Fiber x × V.Fiber (i x) =>
      (V.pullback (origin N i)).point (N.point x w.1) w.2
    exact congrArg f ((Nested.block N (V.pullback i) x).symm_apply_apply (u,v))
  right_inv := by
    rintro ⟨j,⟨⟨x,hx⟩,u⟩⟩
    subst j
    exact congrArg ((N.sum (V.pullback i)).point x) ((Nested.block N (V.pullback i) x).apply_symm_apply u)
  continuous_toFun := by
    let A := V.pullback (origin N i)
    have c := (proj_cont N).comp (proj_cont A)
    refine (join_cont N (V.pullback i) _ c (fun p => N.vector (A.proj p)) A.vector).mpr
      ⟨(taut N).comp (proj_cont A),?_⟩
    exact (pull_cont V i _ c _).mpr ((pull_cont V (origin N i) _ (proj_cont A) _).mp (taut A))
  continuous_invFun := by
    let R := N.sum (V.pullback i)
    let w := fun p => (Nested.block N (V.pullback i) (R.proj p)).symm (R.vector p)
    have h := (join_cont N (V.pullback i) R.proj (proj_cont R)
      (fun p => (w p).1) (fun p => (w p).2)).mp (by
        refine (taut R).congr fun p => congrArg (R.point (R.proj p)) ?_
        exact ((Nested.block N (V.pullback i) _).apply_symm_apply (R.vector p)).symm)
    exact (pull_cont V (origin N i) _ h.1 (fun p => (w p).2)).mpr
      ((pull_cont V i _ (proj_cont R) _).mp h.2)

end SumTube

namespace Geometry
variable {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {n m k d : ℕ}
  {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
  {i : C(L,X)} {A : Coordinates S T i} {j : C(A.N.Total,X)}
  {V : PlaneBundle ℝ X} {k₁ : (SumAt A.N V i).Total → V.Total}

lemma packed {N : PlaneBundle ℝ L} (i : C(L,X)) (V : PlaneBundle ℝ X)
    (z : N.Total) (v : V.Fiber (i (N.proj z))) :
    SumTube.sumHomeo N V i ((V.pullback (SumTube.origin N i)).point z v) =
      pairAt N V i (N.proj z) (N.vector z) v := rfl

lemma fromLift {D : Transverse.Normal L X} {a : Tube D} (p : Lift a V) :
    Inserts D.P V D.i a.j (tubeMap p) := by
  refine ⟨tube_open p,?_,tube_fixed p⟩
  intro z
  obtain ⟨x,u,rfl⟩ : ∃ x u, z = D.P.point x u := ⟨_,_,(point_vector _ z).symm⟩
  exact ⟨act p (D.P.point x u),tube_pair p x u⟩

lemma toLift (a : Tubular A j) (hk : Inserts A.N V i j k₁) :
    ∃ p : Lift (tube a) V, tubeMap p = k₁ := by
  choose e he using hk.2.1
  let b := SumTube.origin A.N i
  let H := SumTube.sumHomeo A.N V i
  let p : Lift (tube a) V :=
    { origin := b
      base := fun _ => rfl
      e := k₁ ∘ H
      op := hk.1.comp H.isOpenEmbedding
      iso := e
      formula := he
      fixed := hk.2.2 }
  refine ⟨p,funext fun z => ?_⟩
  obtain ⟨x,u,v,rfl⟩ := decompose A.N (V.pullback i) z
  exact (tube_pair p x u v).trans (he (A.N.point x u) v).symm

lemma insertion_eq {D : Transverse.Normal L X} {a : Tube D} (p : Lift a V)
    {k : (Nested.SumOver D V).Total → V.Total} (hk : Nested.Insertion p k) :
    k = tubeMap p := by
  obtain ⟨_,e,rfl,he⟩ := hk
  obtain ⟨_,d,hd,hd'⟩ := Nested.Proof.insertion p
  rw [hd]
  funext z
  obtain ⟨x,u,v,rfl⟩ := decompose D.P (V.pullback D.i) z
  exact congrArg p.e ((he x u v).trans (hd' x u v).symm)

lemma twist [CompactSpace L] [CompactSpace X] (a : Tubular A j) (V : PlaneBundle ℝ X) :
    Twisted A.N V i j := by
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  obtain ⟨p⟩ := Nested.Proof.lifts transportCollapse (tube a) V
  exact ⟨NormalModel.metrics _,NormalModel.metrics _,⟨_,fromLift p⟩,
    fun k h g r => realize V _ g r k h.1⟩

end Geometry

namespace Geometry
variable {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] {n m k d : ℕ}
  {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
  {i : C(L,X)}

section Zero
open scoped QuotientGroup
open SmoothManifolds.AbstractTubularData SmoothManifolds.BundleOperationsData

lemma zeroGeometry (hi : IsSmoothEmbedding S T i) (hm : m ≤ n)
    (N : NormalBundle S T i)
    (M : @NormalModel _ _ (m-n) (NormalFiber N) _ _ (normalTopology N))
    (ho : IsOpen (range i)) (e : L ≃ₜ range i) (he : ∀ x, (e x).val = i x)
    (hs : ManifoldSmooth (openSubsetAtlas T.smoothStructure.val (range i) ho)
      S.smoothStructure.val e.symm) :
    ∃ A : Coordinates S T i, ∀ U : Set X, IsOpen U → range i ⊆ U →
      ∃ j, Tubular A j ∧ range j ⊆ U := by
  let := normalTopology N
  let B := normalBundle N
  have trivial (x : L) : Subsingleton (NormalFiber N x) := by
    obtain ⟨a,ha⟩ := B.covers x
    have : IsEmpty (Fin (m-n)) := by rw [Nat.sub_eq_zero_of_le hm]; infer_instance
    exact (B.fiberCoordinates a x ha).injective.subsingleton
  have subP (x : L) : Subsingleton (M.plane.Fiber x) :=
    by
      let := trivial x
      exact (M.fiber x).symm.injective.subsingleton
  let q : ∀ x, TangentSpace T (i x) →ₗ[ℝ] M.plane.Fiber x := fun _ => 0
  have hq (x) : Function.Surjective (q x) := fun v => ⟨0,(subP x).elim _ _⟩
  have hk (x) : LinearMap.ker (q x) = LinearMap.range (N.differential x) := by
    let : FiniteDimensional ℝ (TangentSpace S x) := SmoothManifolds.ConstantRankBundles.finite_fiber (P202.ConnectionData.tangentBundle S) x
    let : FiniteDimensional ℝ (TangentSpace T (i x)) := SmoothManifolds.ConstantRankBundles.finite_fiber (P202.ConnectionData.tangentBundle T) (i x)
    have dim := (SmoothManifolds.ConstantRankBundles.finrank_fiber
      (P202.ConnectionData.tangentBundle T) (i x)).trans_le
      (hm.trans (SmoothManifolds.ConstantRankBundles.finrank_fiber
        (P202.ConnectionData.tangentBundle S) x).ge)
    have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective (N.injective x)) dim
    have hs : Function.Surjective (N.differential x) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := TangentSpace S x) (V₂ := TangentSpace T (i x))
      (f := N.differential x) eq).mp (N.injective x)
    rw [LinearMap.range_eq_top.mpr hs]
    exact LinearMap.ker_zero
  let A : Coordinates S T i :=
    { emb := hi, E := NormalFiber N, ι := L, bundle := B, model := M,
      di := N.differential, diff := N.isDifferential, q := q, onto := hq, ker := hk }
  let proj : NormalTotal N ≃ₜ L :=
    { toFun := Bundle.TotalSpace.proj
      invFun := normalZero N
      left_inv := fun z => by
        obtain ⟨x,v⟩ := z
        exact congrArg (fun u => (⟨x,u⟩ : NormalTotal N)) ((trivial x).elim _ _)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_iff_continuousAt.mpr fun z => (B.projection_smooth z).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (B.zero_smooth x).1 }
  have oi : IsOpenEmbedding i := by
    rw [show ⇑i = Subtype.val ∘ e from funext fun x => (he x).symm]
    exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let j : C(M.plane.Total,X) := ⟨i ∘ proj ∘ M.total.symm, i.continuous.comp
    (proj.continuous.comp M.total.symm.continuous)⟩
  have jm (z : NormalTotal N) : j (M.total z) = i z.proj :=
    congrArg (i ∘ proj) (M.total.symm_apply_apply z)
  have jv (x : L) (v : M.plane.Fiber x) : j (M.plane.point x v) = i x := by
    obtain ⟨u,rfl⟩ := (M.fiber x).surjective v
    rw [← M.formula]
    exact jm _
  refine ⟨A,fun U _ sub => ⟨j,⟨oi.comp (proj.isOpenEmbedding.comp M.total.symm.isOpenEmbedding),
    fun x => jv x 0,?_,?_,?_⟩,?_⟩⟩
  · change IsSmoothMap B.totalManifold T (j ∘ M.total)
    rw [show j ∘ M.total = i ∘ Bundle.TotalSpace.proj from funext jm]
    exact SmoothManifolds.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1
      _ _ B.projection_smooth hi.1
  · intro x
    have : Nonempty L := ⟨x⟩
    let g := Function.invFun i
    have gi : Function.LeftInverse g i := Function.leftInverse_invFun oi.injective
    have eq : (fun y : range i => g y.val) = e.symm := by
      funext y
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [he,gi z,e.symm_apply_apply]
    have sg : ManifoldSmoothAt T.smoothStructure.val S.smoothStructure.val g (i x) := by
      apply (SmoothManifolds.manifoldContDiff_restrict_open _ T.smoothStructure.val
        S.smoothStructure.val g _ ho).mpr _ _ (mem_range_self x)
      rw [eq]
      exact hs
    refine ⟨normalZero N ∘ g,
      SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 sg
        (B.zero_smooth _),Filter.Eventually.of_forall ?_⟩
    intro z
    change normalZero N (g (i (proj (M.total.symm z)))) = M.total.symm z
    rw [gi _]
    exact proj.symm_apply_apply _
  · intro x v
    change Vertical A x (fun t => j (M.plane.point x (t • v))) v
    simp only [jv]
    refine ⟨rfl,0,P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mpr
      (P202.Geometry.PiecewiseCurves.hasVelocityAt_const _ _),?_⟩
    exact (subP x).elim _ _
  · rintro _ ⟨z,rfl⟩
    exact sub ⟨proj (M.total.symm z),rfl⟩
end Zero

/-- Turn an open diffeomorphism on a smooth bundle into a normalized
tube in the plane presentation. -/
lemma inModel (A : Coordinates S T i) (U : Set X) (e : A.Z → X)
    (op : IsOpenEmbedding e) (sub : range e ⊆ U)
    (sm : IsSmoothMap A.bundle.totalManifold T e)
    (inv : ∀ z, ∃ b : X → A.Z,
      ManifoldSmoothAt T.smoothStructure.val A.bundle.totalManifold.smoothStructure.val b (e z) ∧
        ∀ w, b (e w) = w)
    (vertical : ∀ (x : L) (v : A.E x), Vertical A x (fun t => e ⟨x,t • v⟩) (A.model.fiber x v)) :
    ∃ j, Tubular A j ∧ range j ⊆ U := by
  let j : C(A.N.Total,X) := ⟨e ∘ A.model.total.symm,op.continuous.comp A.model.total.symm.continuous⟩
  have eq (z : A.Z) : j (A.model.total z) = e z := congrArg e (A.model.total.symm_apply_apply z)
  have center (x : L) : e ⟨x,0⟩ = i x := by
    obtain ⟨h,_⟩ := vertical x 0
    simpa only [smul_zero] using h
  refine ⟨j,⟨op.comp A.model.total.symm.isOpenEmbedding,?_,?_,?_,?_⟩,?_⟩
  · intro x
    rw [← (NormalModel.laws A.model x).1,eq,center]
  · rwa [show j ∘ A.model.total = e from funext eq]
  · intro x
    obtain ⟨b,hb,hb'⟩ := inv ⟨x,0⟩
    rw [center] at hb
    exact ⟨b,hb,Filter.Eventually.of_forall fun z => hb' (A.model.total.symm z)⟩
  · intro x v
    obtain ⟨u,rfl⟩ := (A.model.fiber x).surjective v
    rw [show (fun t : ℝ => j (A.N.point x (t • A.model.fiber x u))) =
      fun t => e ⟨x,t • u⟩ by
        funext t
        rw [← (NormalModel.laws A.model x).2,eq]]
    exact vertical x u
  · rintro _ ⟨z,rfl⟩
    exact sub ⟨A.model.total.symm z,rfl⟩

section Positive
open Specs.Geo0702.Focal.FocalData Transverse.Exponential

lemma geometry [CompactSpace L] (hi : IsSmoothEmbedding S T i) :
    ∃ A : Coordinates S T i, ∀ U : Set X, IsOpen U → range i ⊆ U →
      ∃ j, Tubular A j ∧ range j ⊆ U := by
  rcases le_or_gt m n with h|h
  · obtain ⟨N⟩ := SmoothManifolds.BundleOperations.exists_normal S T i hi
    let := SmoothManifolds.AbstractTubularData.normalTopology N
    obtain ⟨M⟩ := NormalModel.smooth (SmoothManifolds.AbstractTubularData.normalBundle N)
    obtain ⟨ho,e,he,hs⟩ := GEO12.Support.Tube.openImage S T i hi h
    exact zeroGeometry hi h N M ho e he hs
  obtain ⟨g⟩ := P202.Geometry.SmoothMetrics.exists_metric T
  obtain ⟨_,D,_,_,tubes⟩ := GEO12.Support.Tube.exponentialTube S T i g hi h
  let := (normalBundle D).topology
  obtain ⟨M⟩ := NormalModel.smooth (normalBundle D).bundle
  obtain ⟨q,hq,hk,hv⟩ := presentation D M
  let A : Coordinates S T i :=
    { emb := hi, E := fun x => ↥(E D x), ι := _, bundle := (normalBundle D).bundle,
      model := M, di := D.immersion.differential, diff := D.immersion.isDifferential,
      q := q, onto := hq, ker := hk }
  refine ⟨A,fun U ho sub => ?_⟩
  obtain ⟨r,c,_,hc,hcr,op,sub,sm,inv⟩ := Exponential.disk D (tubes U ho sub)
  refine inModel A U (compressed D r) op sub sm inv ?_
  intro x v
  obtain ⟨e,w,hw,eq⟩ := Exponential.velocity D r (fun x => hc.trans (hcr x)) x v
  exact ⟨e,w,hw,(congrArg (q x) eq).trans (hv x v)⟩
end Positive

theorem construction : CollapseSpec.Geometry.construction := by
  intro n m L X _ _ _ _ S T i hi
  obtain ⟨A,t⟩ := geometry hi
  exact ⟨A,t,fun _ a V => twist a V⟩

/-- Identify two quotient realizations by the first isomorphism theorem. -/
lemma quotients {U F G : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (l : U →ₗ[ℝ] F) (r : U →ₗ[ℝ] G) (hl : Function.Surjective l) (hr : Function.Surjective r)
    (eq : LinearMap.ker l = LinearMap.ker r) :
    ∃ f : F ≃ₗ[ℝ] G, ∀ u, f (l u) = r u := by
  let a := l.quotKerEquivOfSurjective hl
  let b := r.quotKerEquivOfSurjective hr
  let e := Submodule.quotEquivOfEq _ _ eq
  refine ⟨(a.symm.trans e).trans b,fun u => ?_⟩
  change b (e (a.symm (a (Submodule.Quotient.mk u)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma pass {k : ℕ} (U : SmoothManifold k .euclidean Y) {x y : Y} (h : x = y) :
    ∃ a : TangentSpace U x →ₗ[ℝ] TangentSpace U y, ∀ v, a v = rebase U h v := by
  subst y
  exact ⟨LinearMap.id,fun _ => rfl⟩

theorem transverse : CollapseSpec.Geometry.transverse := by
  intro n m k d L B X Y _ _ _ _ _ _ _ _ S T R U i b A D f g e hf hg cart df hd r exactness
  have induce (x : L) : ∃ l : A.N.Fiber x ≃ₗ[ℝ] D.N.Fiber (g x),
      ∀ w, l (A.q x w) = r x w := by
    obtain ⟨c,hc⟩ := pass U (e x)
    let t := (D.q (g x)).comp (c.comp (df (i x)))
    have et : ⇑t = r x := funext fun w => congrArg (D.q (g x)) (hc _)
    have ht : Function.Surjective t := by rw [et]; exact (exactness x).1
    have eq : LinearMap.ker (A.q x) = LinearMap.ker t := by
      rw [A.ker]
      ext w
      rw [LinearMap.mem_ker,et]
      exact ((exactness x).2 w).symm
    rw [← et]
    exact quotients (U := TangentSpace T (i x)) (F := A.N.Fiber x) (G := D.N.Fiber (g x)) (A.q x) t (A.onto x) ht eq
  choose l hl using induce
  let s : Square (normal A) (normal D) :=
    ⟨f,g,hf,hg,e,cart,df,hd,l,hl⟩
  refine ⟨l,hl,?_⟩
  intro j j' a a'
  constructor
  · let := S.topologicalManifold.hausdorff
    let := T.topologicalManifold.hausdorff
    let := R.topologicalManifold.hausdorff
    let := U.topologicalManifold.hausdorff
    obtain ⟨a₀⟩ := A.model.metric inferInstance
    obtain ⟨d₀⟩ := D.model.metric inferInstance
    obtain ⟨u,w,hu,hw,pu,pw,pre,der,hc⟩ := Transverse.comparison s (tube a) (tube a') a₀ d₀
    obtain ⟨F,G,hF,hG,H⟩ := transverseChartComparison A.N a₀ D.N d₀ j j' a.1 a'.1 u w pu pw pre der hc
    rw [hw] at hF
    rw [hu] at hG
    refine ⟨s.linear,linear_point s,?_,F,G,hF,hG,H⟩
    rw [← hw]
    exact w.continuous
  intro V p t hp ht
  obtain ⟨p',rfl⟩ := toLift a hp
  obtain ⟨t',rfl⟩ := toLift a' ht
  obtain ⟨cl,F,G,hF,hG,H⟩ := compare_sum s V p' t' transverseChartComparison
  refine ⟨lin s V,?_,?_⟩
  · intro x u v
    exact (lin_pair s V x u v).trans
      (congrArg (pairAt D.N V b (g x) (l x u)) (Nested.Proof.move_eq V (e x) v))
  intro mV mA mD
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  let := R.topologicalManifold.hausdorff
  let := U.topologicalManifold.hausdorff
  obtain ⟨P,hP,_⟩ := realize (V.pullback f) _ (pullbackMetric V mV f) mA _ hp.1
  obtain ⟨Q,hQ,_⟩ := realize V _ mV mD _ ht.1
  obtain ⟨J,hJ,_⟩ := represent (SumAt A.N (V.pullback f) i) (SumAt D.N V b) mA mD cl rfl
  refine ⟨P,Q,J,hP,hQ,hJ,descend _ _ _ _ H ?_ ?_⟩
  · rw [hF]
    exact rep_comp hJ hP
  · rw [hG]
    exact rep_comp hQ (pullRep V mV f)

theorem productDisks : CollapseSpec.Geometry.productDisks := by
  intro L X Y _ _ _ _ _ _ _ P Q m n r j k hj hk S B
  obtain ⟨p,_,hp⟩ := Nested.Proof.radial P Q m n r
  let p' : S.Total ≃ₜ B := p
  let e := p'.symm.trans (fullDisk S r)
  let F : C(OnePoint X,space S r) :=
    ⟨thomEquiv S r ∘ collapse (j ∘ k),
      (thomEquiv S r).continuous.comp (continuous_collapse (hj.comp hk))⟩
  refine ⟨p',e,F,fun z => ⟨(hp z).1,?_⟩,?_,?_,?_,rfl⟩
  · change ((fullDisk S r (p'.symm (p' z))).val).val = _
    rw [p'.symm_apply_apply]
    rfl
  · intro x
    rw [radial_eq]
    exact congrArg (thomEquiv S r) (congrFun (nested hj.injective hk.injective) x)
  · intro u
    change thomEquiv S r (inverse (j ∘ k) ((j ∘ k) (p'.symm u))) = _
    rw [inside (hj.injective.comp hk.injective)]
    rfl
  · intro x hx
    change thomEquiv S r (inverse (j ∘ k) x) = _
    rw [outside hx]
    rfl

theorem composition : CollapseSpec.Geometry.composition := by
  intro n m d L B X _ _ _ _ _ _ S T U i b A D C a j c ha hj hc
  obtain ⟨s,hs,plain,nested_twist⟩ := Nested.Proof.comparison transverseChartComparison
    (A := normal A) (D := normal D) (C := normal C) rfl HEq.rfl rfl HEq.rfl rfl HEq.rfl
    (fun _ => rfl) (tube ha) (tube hj) (tube hc)
  refine ⟨s,hs,?_,?_⟩
  · intro t ht
    obtain ⟨p,rfl⟩ := toLift ha ht
    obtain ⟨k,hk,home,F,G,hF,hG,H⟩ := plain p
    rw [insertion_eq p hk] at hG
    exact ⟨home.homeomorph _,fun x w => rfl,F,G,hF,hG,H⟩
  intro V p t r hp ht hr
  obtain ⟨p',rfl⟩ := toLift hj hp
  obtain ⟨t',rfl⟩ := toLift ha ht
  obtain ⟨r',rfl⟩ := toLift hc hr
  obtain ⟨p,t,r,hp',ht',hr',l,⟨home,F,G,hF,hG,H⟩,hl⟩ := nested_twist V p' t' r'
  rw [insertion_eq p' hp',insertion_eq t' ht'] at hG
  rw [insertion_eq r' hr'] at hF
  let L' := home.homeomorph l
  refine ⟨L',hl,?_⟩
  intro mV mD mA mC
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  let := U.topologicalManifold.hausdorff
  obtain ⟨P,hP,_⟩ := realize V (SumAt D.N V b) mV mD _ hp.1
  obtain ⟨Q,hQ,_⟩ := realize (SumAt D.N V b) (SumAt A.N (SumAt D.N V b) i) mD mA _ ht.1
  obtain ⟨R,hR,_⟩ := realize V (SumAt C.N V (b.comp i)) mV mC _ hr.1
  obtain ⟨J,hJ,_⟩ := represent (SumAt C.N V (b.comp i)) (SumAt A.N (SumAt D.N V b) i) mC mA
    (f := OnePoint.map L') L'.onePointCongr.continuous rfl
  refine ⟨P,Q,R,J,hP,hQ,hR,hJ,descend V _ mV mA H ?_ ?_⟩
  · rw [hF]
    exact rep_comp hJ hR
  · rw [hG]
    exact rep_comp hQ hP

section Identity
variable (V : PlaneBundle ℝ X) (N : PlaneBundle ℝ L)

def forgetId : (V.pullback (ContinuousMap.id X)).Total ≃ₜ V.Total where
  toFun := pullbackTotal V (ContinuousMap.id X)
  invFun z := (V.pullback (ContinuousMap.id X)).point (V.proj z) (V.vector z)
  left_inv z := by
    let W := V.pullback (ContinuousMap.id X)
    obtain ⟨x,v,rfl⟩ : ∃ x v, z = W.point x v := ⟨_,_,(point_vector _ z).symm⟩
    rfl
  right_inv := point_vector V
  continuous_toFun := (pullbackTotal V _).continuous
  continuous_invFun := (pull_cont V (ContinuousMap.id X) _ (proj_cont V) V.vector).mpr (taut V)

def forgetIter (a : C(L,X)) :
    ((V.pullback (ContinuousMap.id X)).pullback a).Total ≃ₜ (V.pullback a).Total := by
  let W := V.pullback (ContinuousMap.id X)
  let P := W.pullback a
  let Q := V.pullback a
  refine
    { toFun := fun z => Q.point (P.proj z) (P.vector z)
      invFun := fun z => P.point (Q.proj z) (Q.vector z)
      left_inv := fun z => point_vector P z
      right_inv := fun z => point_vector Q z
      continuous_toFun := (pull_cont V a _ (proj_cont P) _).mpr ?_
      continuous_invFun := (pull_cont W a _ (proj_cont Q) _).mpr ?_ }
  · exact (forgetId V).continuous.comp ((pull_cont W a _ (proj_cont P) _).mp (taut P))
  · exact (forgetId V).symm.continuous.comp ((pull_cont V a _ (proj_cont Q) _).mp (taut Q))

def forgetSum (i : C(L,X)) :
    (SumAt N (V.pullback (ContinuousMap.id X)) i).Total ≃ₜ (SumAt N V i).Total :=
  (SumTube.sumHomeo N (V.pullback (ContinuousMap.id X)) i).symm.trans
    ((forgetIter V (SumTube.origin N i)).trans (SumTube.sumHomeo N V i))

lemma forget_pair (i : C(L,X)) (x : L) (u : N.Fiber x) (v : V.Fiber (i x)) :
    forgetSum V N i (pairAt N (V.pullback (ContinuousMap.id X)) i x u v) =
      pairAt N V i x u v := by
  let W := V.pullback (ContinuousMap.id X)
  let e := SumTube.sumHomeo N W i
  let z := (W.pullback (SumTube.origin N i)).point (N.point x u) v
  change forgetSum V N i (e z) = _
  exact congrArg ((SumTube.sumHomeo N V i) ∘ forgetIter V (SumTube.origin N i))
    (e.symm_apply_apply z)

lemma forget_insert {j : C(N.Total,X)} {k : (SumAt N V i).Total → V.Total}
    (hk : Inserts N V i j k) :
    Inserts N (V.pullback (ContinuousMap.id X)) i j
      ((forgetId V).symm ∘ k ∘ forgetSum V N i) := by
  refine ⟨(forgetId V).symm.isOpenEmbedding.comp (hk.1.comp (forgetSum V N i).isOpenEmbedding),
    fun z => ?_,fun x v => ?_⟩
  · obtain ⟨e,he⟩ := hk.2.1 z
    refine ⟨e,fun v => ?_⟩
    rw [Function.comp_apply,Function.comp_apply,forget_pair,he]
    rfl
  · rw [Function.comp_apply,Function.comp_apply,forget_pair,hk.2.2]
    rfl
end Identity

lemma precompose {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(OnePoint X,Z)} (h : f.HomotopicRel g {∞}) (a : C(OnePoint Y,OnePoint X))
    (ha : a ∞ = ∞) : (f.comp a).HomotopicRel (g.comp a) {∞} := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun z => H (z.1,a z.2)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk
              (a.continuous.comp continuous_snd))
            map_zero_left := fun x => H.apply_zero (a x)
            map_one_left := fun x => H.apply_one (a x)
            prop' := ?_ }⟩
  rintro t _ rfl
  exact H.prop t _ ha

theorem independence : CollapseSpec.Geometry.independence := by
  intro n m L X _ _ _ _ S T i A j d a b V k k' hk hk' g h F G hF hG
  let s := Transverse.identity (normal A)
  let W := V.pullback (ContinuousMap.id X)
  let E := forgetId V
  let J := forgetSum V A.N i
  let K := E.symm ∘ k ∘ J
  have hK : Inserts A.N W i j K := forget_insert V A.N hk
  obtain ⟨p,hp⟩ := toLift a hK
  obtain ⟨r,hr⟩ := toLift b hk'
  have l : lin s V = J := by
    funext z
    obtain ⟨x,u,v,rfl⟩ := decompose A.N (W.pullback i) z
    exact (lin_pair s V x u v).trans (forget_pair V A.N i x u v).symm
  have equal : collapse k ∘ OnePoint.map E = OnePoint.map J ∘ collapse K := by
    refine pullback hk.1.injective hK.1.injective E J
      (fun x => E.apply_symm_apply (k (J x))) ?_
    rintro z ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := J.surjective y
    exact ⟨x,E.symm_apply_eq.mpr hy⟩
  obtain ⟨_,f,f',hf,hf',H⟩ := compare_sum s V p r transverseChartComparison
  rw [hp,l,← equal] at hf
  rw [hr] at hf'
  let c : C(OnePoint V.Total,OnePoint W.Total) := ⟨_,E.onePointCongr.symm.continuous⟩
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  refine descend V (SumAt A.N V i) g h (precompose H c rfl) ?_ ?_
  · intro z
    rw [hF,ContinuousMap.comp_apply,hf,Function.comp_apply]
    exact congrArg (radialClass _ h ∘ collapse k) (E.onePointCongr.apply_symm_apply z).symm
  · intro z
    rw [hG,ContinuousMap.comp_apply,hf',Function.comp_apply]
    exact congrArg (radialClass _ h ∘ collapse k') (E.onePointCongr.apply_symm_apply z).symm

def changeSquare (A D : Coordinates S T i) (l : ∀ x, A.N.Fiber x ≃ₗ[ℝ] D.N.Fiber x)
    (hl : ∀ x w, l x (A.q x w) = D.q x w) : Square (normal A) (normal D) :=
  let t := Transverse.identity (normal A)
  ⟨t.f,t.g,t.smooth,t.smoothBase,fun _ => rfl,rfl,t.df,t.diff,l,hl⟩

theorem normalChange : CollapseSpec.Geometry.normalChange := by
  intro n m L X _ _ _ S T i A D j d a b
  let := T.topologicalManifold.hausdorff
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace T.topologicalManifold
  let := S.topologicalManifold.hausdorff
  have key (x : L) : LinearMap.ker (A.q x) = LinearMap.ker (D.q x) := by
    have h := (SmoothManifolds.differential_exists S T i A.emb.1 x).unique (A.diff x) (D.diff x)
    rw [A.ker,D.ker,h]
  choose l hl using fun x => quotients (U := TangentSpace T (i x))
    (F := A.N.Fiber x) (G := D.N.Fiber x) (A.q x) (D.q x) (A.onto x) (D.onto x) (key x)
  let s := changeSquare A D l hl
  let t := changeSquare D A (fun x => (l x).symm) (fun x w => (l x).symm_apply_eq.mpr (hl x w).symm)
  obtain ⟨g⟩ := A.model.metric inferInstance
  obtain ⟨h⟩ := D.model.metric inferInstance
  have ch := charts s (tube a) (tube b) g
  let E : A.N.Total ≃ₜ D.N.Total :=
    { toFun := s.linear
      invFun := t.linear
      continuous_toFun := linear_cont s (tube a) (tube b) g ch
      continuous_invFun := linear_cont t (tube b) (tube a) h (charts t (tube b) (tube a) h)
      left_inv := by
        intro z
        rw [← point_vector A.N z]
        exact congrArg (A.N.point _) ((l _).symm_apply_apply _)
      right_inv := by
        intro z
        rw [← point_vector D.N z]
        exact congrArg (D.N.point _) ((l _).apply_symm_apply _) }
  have pre := square_zeros s (tube a) (tube b) g h
  rw [show ⇑s.f = id from rfl,OnePoint.map_id] at ch pre
  obtain ⟨F,G,hF,hG,H⟩ := transverseChartComparison A.N g D.N h j d a.1 b.1
    (.id _) ⟨_,E.onePointCongr.continuous⟩ rfl rfl pre (square_core s g h) ch
  refine ⟨l,E,hl,fun x w => rfl,F,G,hF,hG,H,?_⟩
  intro k φ
  let := totalHausdorff D.N
  let := locallyCompactTotal D.N
  let v : C(OnePoint D.N.Total,OnePoint (Euclidean k)) :=
    ⟨_,continuous_projection.comp (continuous_collapse (φ.trans E).isOpenEmbedding)⟩
  have eq := pullback (φ.trans E).injective φ.injective E id
    (fun _ => rfl) (fun z _ => φ.surjective z)
  rw [OnePoint.map_id] at eq
  refine ⟨v.comp F,v.comp G,?_,?_,H.comp_continuousMap v⟩
  · rw [nested a.1.injective φ.injective]
    funext z
    rw [ContinuousMap.comp_apply,hF]
    exact congrArg (OnePoint.map Prod.snd) (congrFun eq (collapse j z))
  · rw [nested b.1.injective (E.injective.comp φ.injective)]
    funext z
    rw [ContinuousMap.comp_apply,hG]
    rfl

theorem plainIndependence : CollapseSpec.Geometry.plainIndependence := by
  intro n m L X _ _ _ S T i A j d a b
  let := T.topologicalManifold.hausdorff
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace T.topologicalManifold
  let := S.topologicalManifold.hausdorff
  obtain ⟨g⟩ := A.model.metric inferInstance
  have eq : ∀ z ∈ zeros A.N g, j z = d z := by
    intro z hz
    rw [← point_vector A.N z] at hz ⊢
    rw [(zero_iff _ _ _ _).mp hz,a.2.1,b.2.1]
  have hc := charts (Transverse.identity (normal A)) (tube a) (tube b) g
  rw [identity_linear,OnePoint.map_id] at hc
  change InCharts A.N g A.N j d (OnePoint.map id) id at hc
  rw [OnePoint.map_id] at hc
  obtain ⟨F,G,hF,hG,H⟩ := tubeIndependence A.N g j d a.1 b.1 eq hc
  refine ⟨F,G,hF,hG,H,?_⟩
  intro k φ
  let := totalHausdorff A.N
  let := locallyCompactTotal A.N
  let l : C(OnePoint A.N.Total,OnePoint (Euclidean k)) :=
    ⟨_,continuous_projection.comp (continuous_collapse φ.isOpenEmbedding)⟩
  refine ⟨l.comp F,l.comp G,?_,?_,H.comp_continuousMap l⟩
  · rw [nested a.1.injective φ.injective,← hF]
    rfl
  · rw [nested b.1.injective φ.injective,← hG]
    rfl

lemma framed [CompactSpace L] [T2Space X] [LocallyCompactSpace X]
    (N : PlaneBundle ℝ L) (b : I × N.Total → X)
    (hb : IsOpenEmbedding (fun z => (z.1,b z))) : FramedFamily N b := by
  intro k φ hφ a
  have op := Families.frames N φ hφ b hb
  exact ⟨openSlice a op,⟨_,continuous_projection.comp (familyContinuous a op)⟩,
    fun _ => rfl,fun _ _ => rfl⟩

lemma transported [CompactSpace L] [T2Space L] [CompactSpace X] [T2Space X]
    (N : PlaneBundle ℝ L) (i : C(L,X)) (b : I × N.Total → X)
    (hb : IsOpenEmbedding (fun z => (z.1,b z)))
    (zero : ∀ x, b (0,N.point x 0) = i x) (V : PlaneBundle ℝ X) :
    TransportedFamily N i b V := by
  let a := SumTube.origin N i
  let B : C(I × N.Total,X) := ⟨b,hb.continuous.snd⟩
  let H : C((I × N.Total) × I,X) :=
    ⟨fun z => b (z.2 * z.1.1,fiberScale N z.2.val z.1.2),
     B.continuous.comp ((continuous_snd.mul continuous_fst.fst).prodMk ((Transverse.scale_cont N).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.snd)))⟩
  have h0 (y : I × N.Total) : H (y,0) = a y.2 := by
    change b (0 * y.1,fiberScale N 0 y.2) = i (N.proj y.2)
    rw [zero_mul,scale_zero,zero]
  have h1 (y : I × N.Total) : H (y,1) = B y := by
    change b (1 * y.1,fiberScale N 1 y.2) = _
    simp only [one_mul,fiberScale,one_smul]
    rfl
  obtain ⟨τ,E,he,fix,op,_⟩ := familyTwist V a B H h0 h1 hb
  let e := SumTube.sumHomeo N V i
  let k := fun t => E t ∘ e.symm
  have ok : IsOpenEmbedding (fun z : I × (SumAt N V i).Total => (z.1,k z.1 z.2)) :=
    op.comp (IsOpenEmbedding.id.prodMap e.symm.isOpenEmbedding)
  have eq (t : I) (x : L) (u : N.Fiber x) (v : V.Fiber (i x)) :
      k t (pairAt N V i x u v) = V.point (b (t,N.point x u)) (τ (t,N.point x u) v) := by
    let z := (V.pullback a).point (N.point x u) v
    exact (congrArg (E t) (e.symm_apply_apply z)).trans (he t _ _)
  refine ⟨k,fun t x u => τ (t,N.point x u),ok,eq,?_,?_⟩
  · intro x v
    refine (eq 0 x 0 v).trans (fix (0,N.point x 0) ?_ v)
    intro s t
    change b (s * 0,fiberScale N s.val (N.point x 0)) =
      b (t * 0,fiberScale N t.val (N.point x 0))
    rw [mul_zero,mul_zero,scale_point,scale_point,smul_zero,smul_zero]
  intro g h
  let := totalHausdorff V
  let := locallyCompactTotal V
  let d := thomEquiv V g
  let q := thomEquiv (SumAt N V i) h
  refine ⟨⟨fun z => q (collapse (k z.1) (d.symm z.2)),
      q.continuous.comp ((familyContinuous k ok).comp (continuous_fst.prodMk
        (d.symm.continuous.comp continuous_snd)))⟩,fun _ => rfl,?_⟩
  intro t z
  rw [radial_eq,radial_eq]
  exact congrArg (q ∘ collapse (k t)) (d.symm_apply_apply z)

lemma imageKernel {P U V W : Type} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (d : P →ₗ[ℝ] U) (q : U →ₗ[ℝ] W)
    (e : U ≃ₗ[ℝ] V) (h : LinearMap.ker q = LinearMap.range d) :
    LinearMap.ker (q.comp e.symm.toLinearMap) = LinearMap.range (e.toLinearMap.comp d) := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.comp_apply,← LinearMap.mem_ker,h]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x, e.eq_symm_apply.mp hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,(e.symm_apply_apply _).symm⟩

lemma transportVelocity (T : SmoothManifold m .euclidean X) (f : X → X)
    (df : ∀ x, TangentSpace T x ≃ₗ[ℝ] TangentSpace T (f x)) {x y : X}
    (h : x = y) (w : TangentSpace T x) :
    (df y).symm (Transverse.shift T (congrArg f h) (df x w)) = Transverse.shift T h w := by
  subst y
  exact (df x).symm_apply_apply w

lemma moveTube {A : Coordinates S T i} {j : C(A.N.Total,X)} (a : Tubular A j)
    (f : X → X) (hf : JointTopology.IsDiffeomorphism T T f) (emb : IsSmoothEmbedding S T (f ∘ i)) :
    NormalAt S T A.N (f ∘ i) (f ∘ j) := by
  obtain ⟨sm,g,sg,hg,hf⟩ := hf
  let ψ : Diffeomorph T.smoothStructure.val T.smoothStructure.val :=
    ⟨⟨f,g,hg,hf⟩,sm,sg⟩
  choose D hD using SmoothManifolds.differential_diffeomorph T T ψ
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z => (sm z).1
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun z => (sg z).1
  let e : X ≃ₜ X := ⟨ψ.toEquiv,cf,cg⟩
  let i' : C(L,X) := ⟨f ∘ i,cf.comp i.continuous⟩
  let j' : C(A.N.Total,X) := ⟨f ∘ j,cf.comp j.continuous⟩
  let A' : Coordinates S T i' :=
    { emb := emb, E := A.E, ι := A.ι, bundle := A.bundle, model := A.model
      di := fun x => (D (i x)).toLinearMap.comp (A.di x)
      diff := fun x => SmoothManifolds.differential_comp S T T i f A.emb.1 sm x _ _
        (A.diff x) (hD _)
      q := fun x => (A.q x).comp (D (i x)).symm.toLinearMap
      onto := fun x => (A.onto x).comp (D (i x)).symm.surjective
      ker := fun x => imageKernel (P := TangentSpace S x) (U := TangentSpace T (i x))
        (V := TangentSpace T (f (i x))) (W := A.N.Fiber x) (A.di x) (A.q x) (D (i x)) (A.ker x) }
  refine ⟨i',A',j',rfl,⟨e.isOpenEmbedding.comp a.1,fun x => congrArg f (a.2.1 x),
    ?_,?_,?_⟩,rfl,fun _ => rfl⟩
  · exact SmoothManifolds.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1
      (j ∘ A.model.total) f a.2.2.1 sm
  · intro x
    obtain ⟨r,sr,hr⟩ := a.2.2.2.1 x
    have sr' : ManifoldSmoothAt T.smoothStructure.val A.bundle.totalManifold.smoothStructure.val r
        (g (f (i x))) := by rw [hg]; exact sr
    refine ⟨r ∘ g,SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1
      (sg _) sr',hr.mono fun z hz => ?_⟩
    exact (congrArg r (hg (j z))).trans hz
  · intro x v
    let c := fun t : ℝ => j (A.N.point x (t • v))
    obtain ⟨he,w,hw,eq⟩ := a.2.2.2.2 x v
    have vel : HasVelocityWithinAt T (f ∘ c) univ 0 (D (c 0) w) :=
      P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mpr
        (P202.Geometry.PiecewiseCurves.HasVelocityAt.postcomp sm
          (P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mp hw) _ (hD _))
    exact ⟨congrArg f he,D (c 0) w,vel,
      (congrArg (A.q x) (transportVelocity T f D he w)).trans eq⟩

open private ambient from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseFamilies

theorem smoothIsotopy : CollapseSpec.Geometry.smoothIsotopy := by
  intro n m L X _ _ _ S T i hi U ho sub
  let := T.topologicalManifold.hausdorff
  let := S.topologicalManifold.hausdorff
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace T.topologicalManifold
  obtain ⟨Φ,hΦ,along,K,hK,hKU,supp⟩ := JointTopology.Differential.isotopyExtension S T i
    ⟨inferInstance,SmoothManifolds.intrinsicBoundary_euclidean S⟩
    (SmoothManifolds.intrinsicBoundary_euclidean T) hi U ho sub
  have op := ambient hΦ hK supp
  let i₀ : C(L,X) := ⟨fun x => i (0,x),hi.1.1.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨A,choice⟩ := geometry (S := S) (T := T) (i := i₀) (hi.2 0)
  obtain ⟨j,a,ju⟩ := choice U ho (by rintro _ ⟨x,rfl⟩; exact sub ⟨(0,x),rfl⟩)
  let b := fun z : I × A.N.Total => Φ (z.1,j z.2)
  have hb : IsOpenEmbedding (fun z => (z.1,b z)) :=
    op.comp (IsOpenEmbedding.id.prodMap a.1)
  have bz (t : I) (x : L) : b (t,A.N.point x 0) = i (t,x) :=
    (congrArg (fun y => Φ (t,y)) (a.2.1 x)).trans (along t x)
  refine ⟨A.N,b,i₀,fun _ => rfl,hb,?_,bz,?_,familyContinuous _ hb,framed _ _ hb,
    fun _ V => transported A.N i₀ b hb (bz 0) V⟩
  · rintro _ ⟨⟨t,z⟩,rfl⟩
    by_contra bad
    have fixed := supp t (b (t,z)) (fun hz => bad (hKU hz))
    have eq : b (t,z) = j z := congrArg Prod.snd
      (op.injective (a₁ := (t,b (t,z))) (a₂ := (t,j z)) (Prod.ext rfl fixed))
    exact bad (eq.symm ▸ ju (mem_range_self z))
  · intro t
    have eq : (fun x => i (t,x)) = (fun y => Φ (t,y)) ∘ i₀ := funext fun x => (along t x).symm
    rw [eq]
    exact moveTube a _ (hΦ.2.1 t) (eq ▸ hi.2 t)

section Collar
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData Specs.Geo06.TubularParametrizations
open Specs.Geo06.NeatNormalBundle

theorem bordism : CollapseSpec.Geometry.bordism := by
  intro n m a b Y _ _ _ s _ S T C B h ends hi hc N
  let := normalTopology N
  intro φ hφ
  obtain ⟨τ,c,δ,hc',hδ,collar,mem,op,zero,neat⟩ :=
    Relative.framedTube S T C B h hi hc N φ hφ
  refine ⟨τ,c,δ,hc',hδ,collar,mem,op,?_,?_⟩
  · obtain ⟨BS⟩ := Geo06.NeatNormalBundle.exists_induced_boundary S
    obtain ⟨BT⟩ := Geo06.NeatNormalBundle.exists_induced_boundary T
    obtain ⟨NB,comparison,restriction⟩ := Families.boundary S T C B h hi hc N BS BT
    obtain ⟨_,_,_,_,frame⟩ := restriction φ τ c op neat
    exact ⟨BS,BT,NB,comparison,frame⟩
  · apply Relative.ends _ op zero
    intro z
    specialize neat z
    rw [ends] at neat
    exact neat
end Collar

section InverseImage
open SmoothManifolds.TransversePreimage SmoothManifolds.TransversePreimageData
open SmoothManifolds.BoundaryData

lemma surjProjection {V W E F : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (l : V →ₗ[ℝ] W) (j : E →ₗ[ℝ] W) (q : W →ₗ[ℝ] F)
    (h : l.range ⊔ j.range = ⊤) (onto : Function.Surjective q) (ker : q.ker = j.range) :
    Function.Surjective (fun v => q (l v)) := by
  intro y
  obtain ⟨w,rfl⟩ := onto y
  have hw : w ∈ l.range ⊔ j.range := h.symm ▸ Submodule.mem_top
  obtain ⟨_,⟨v,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  rw [← ker,LinearMap.mem_ker] at hz
  exact ⟨v,by rw [map_add,hz,add_zero]⟩

theorem inverseImage : CollapseSpec.Geometry.inverseImage := by
  intro m d k X Y _ _ _ _ T U s _ R f hr hf ht i b g
  let := U.topologicalManifold.hausdorff
  obtain ⟨B,hB⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists T
  have hb : IsTransverse B U R (fun q => f q.val) := by
    intro p
    obtain ⟨x,hp⟩ := p
    have empty : intrinsicBoundary T = ∅ := SmoothManifolds.intrinsicBoundary_euclidean T
    rw [empty] at hp
    exact False.elim hp
  have u := SmoothManifolds.intrinsicBoundary_euclidean U
  have r := SmoothManifolds.intrinsicBoundary_euclidean R
  obtain ⟨P,hP,_,_⟩ := transverse_preimage_structure T U s R f B u r hr hf hB ht hb
  have hg : IsSmoothMap P R g := smooth_subtype_of_smooth_ambient P U s R u hr g
    (SmoothManifolds.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 i f hP.1 hf)
  choose df hd using fun x => (SmoothManifolds.differential_exists T U f hf x).exists
  refine ⟨isCompact_iff_compactSpace.mp
    (((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace s)).isClosed.preimage
      f.continuous).isCompact),?_,P,df,hP,hg,hd,?_⟩
  · change f ⁻¹' (range (Subtype.val : s → Y)) = range (Subtype.val : ↥(f ⁻¹' s) → X)
    rw [Subtype.range_val,Subtype.range_val]
  intro A D x r'
  have eq : LinearMap.range (A.di x) =
      (LinearMap.range (D.di (g x))).comap (df (i x)) :=
    (transverse_preimage_tangent T U s R f u r hr hf ht P hP x (df (i x))
      (D.di (g x)) (A.di x) (hd (i x)) (D.diff (g x)) (A.diff x)).2
  refine ⟨surjProjection (V := TangentSpace T x.val) (W := TangentSpace U (f x.val))
    (E := TangentSpace R (g x)) (F := D.N.Fiber (g x)) (df (i x))
    (D.di (g x)) (D.q (g x)) (ht x.val x.property _ _ (hd (i x)) (D.diff (g x)))
    (D.onto _) (D.ker _),?_⟩
  intro w
  rw [eq,Submodule.mem_comap,← D.ker,LinearMap.mem_ker]
  rfl
end InverseImage

end Geometry
end IndexGeometry.TOP05.Collapse
end
