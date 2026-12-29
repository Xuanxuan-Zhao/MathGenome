import Mathlib.Analysis.Convex.Measure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridSweep
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentData

noncomputable section
open Set
open scoped NNReal ENNReal RealInnerProductSpace
namespace A056.GridSweep

variable {N : ℕ} {δ η : ℝ}

def period (δ η v t : ℝ) := ⌊(t - v + η * δ) / δ⌋

lemma period_bounds (hd : 0 < δ) (v t : ℝ) :
    v + period δ η v t * δ - η*δ ≤ t ∧
    t < v + (period δ η v t + 1 : ℝ)*δ - η*δ := by
  have h := Int.floor_eq_iff.mp (show ⌊(t-v+η*δ)/δ⌋ = period δ η v t from rfl)
  rw [le_div_iff₀ hd, div_lt_iff₀ hd] at h
  constructor <;> linarith

lemma coordinate_bounds (hd : 0 < δ) (hw : gridWidthOK η) (v t : ℝ) :
    let j : ℝ := period δ η v t
    let y := gridCoordinate δ η v t
    j*δ ≤ y ∧ y ≤ (j+1)*δ ∧
    v - η*δ + (1-2*η)*(j*δ) ≤ t - 2*η*y ∧
    t - 2*η*y ≤ v - η*δ + (1-2*η)*((j+1)*δ) := by
  have h := period_bounds (η := η) hd v t
  have hp := hw.1
  have ha := mul_pos (show 0 < 1-2*η by linarith [hw.2]) hd
  dsimp only
  by_cases hr : t ≤ v + period δ η v t * δ + η*δ
  · rw [gridCoordinate_ramp hd hw v t _ ⟨h.1,hr⟩]
    have he := mul_div_cancel₀ (t - (v + period δ η v t * δ - η*δ))
      (show 2*η ≠ 0 by positivity)
    refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h.1) (by positivity)), ?_, ?_, ?_⟩
    · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 2*η)]
      linarith
    all_goals linarith
  · rw [gridCoordinate_gap hd hw v t _ ⟨le_of_not_ge hr,h.2.le⟩]
    refine ⟨?_,le_rfl,?_,?_⟩ <;> linarith

lemma coordinate_displacement (hd : 0 < δ) (hw : gridWidthOK η)
    {v : ℝ} (hv : v ∈ Ioo 0 δ) (t : ℝ) :
    dist (gridCoordinate δ η v t) t ≤ 2*δ := by
  have h := period_bounds (η := η) hd v t
  have b := coordinate_bounds hd hw v t
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [b.1,b.2.1,hv.1,hv.2,mul_pos hw.1 hd,mul_lt_mul_of_pos_right hw.2 hd]

lemma coordinate_order (hd : 0 < δ) (hw : gridWidthOK η)
    (v : ℝ) {x y : ℝ} (h : x ≤ y) :
    gridCoordinate δ η v x ≤ gridCoordinate δ η v y ∧
    2*η*(gridCoordinate δ η v y - gridCoordinate δ η v x) ≤ y-x := by
  have hp := hw.1
  have hj : period δ η v x ≤ period δ η v y :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  rcases hj.eq_or_lt with he | hl
  · unfold gridCoordinate
    dsimp only
    unfold period at he
    rw [he]
    constructor
    · gcongr
    · generalize (↑⌊(y-v+η*δ)/δ⌋ : ℝ)*δ = a
      have h1 := mul_div_cancel₀ (x-v+η*δ-a) (show 2*η ≠ 0 by positivity)
      have h2 := mul_div_cancel₀ (y-v+η*δ-a) (show 2*η ≠ 0 by positivity)
      rcases le_total δ ((x-v+η*δ-a)/(2*η)) with hs|hs
      · rw [min_eq_left hs]
        nlinarith [min_le_left δ ((y-v+η*δ-a)/(2*η))]
      · rw [min_eq_right hs]
        nlinarith [min_le_right δ ((y-v+η*δ-a)/(2*η))]
  · have hi : (period δ η v x + 1 : ℝ) ≤ period δ η v y := by
      exact_mod_cast (show period δ η v x + 1 ≤ period δ η v y by omega)
    have hd' := mul_le_mul_of_nonneg_right hi hd.le
    have hx := coordinate_bounds hd hw v x
    have hy := coordinate_bounds hd hw v y
    exact ⟨hx.2.1.trans (hd'.trans hy.1), by
      linarith [hx.2.2.2,hy.2.2.1,mul_le_mul_of_nonneg_left hd' (show 0 ≤ 1-2*η by linarith [hw.2])]⟩

lemma coordinate_dist (hd : 0 < δ) (hw : gridWidthOK η) (v x y : ℝ) :
    dist (gridCoordinate δ η v x) (gridCoordinate δ η v y) ≤ (2*η)⁻¹ * dist x y := by
  have hp := hw.1
  wlog h : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge h)
  have ha := coordinate_order hd hw v h
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha.1),
    abs_of_nonpos (sub_nonpos.mpr h), le_inv_mul_iff₀ (by positivity : 0 < 2*η)]
  linarith [ha.2]

def compress (δ η : ℝ) (v : E N) (s : Fin N → Prop) [DecidablePred s] (x : E N) : E N :=
  WithLp.toLp 2 fun i => if s i then gridCoordinate δ η (v i) (x i) else x i

lemma compress_lipschitz (hd : 0 < δ) (hw : gridWidthOK η) (v : E N)
    (s : Fin N → Prop) [DecidablePred s] :
    LipschitzWith (⟨(2*η)⁻¹, inv_nonneg.mpr (by linarith [hw.1])⟩ : ℝ≥0)
      (compress δ η v s) := by
  have hp := hw.1
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change _ ≤ (2*η)⁻¹ * dist x y
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff, mul_pow, EuclideanSpace.dist_sq_eq,
    Finset.mul_sum]
  refine ⟨by positivity, Finset.sum_le_sum fun i _ => ?_⟩
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg _ 2
  simp only [compress, WithLp.ofLp_toLp]
  split
  · exact coordinate_dist hd hw _ _ _
  · exact le_mul_of_one_le_left dist_nonneg ((one_le_inv₀ (by positivity : 0 < 2*η)).mpr
      (by linarith [hw.2]))

lemma change_dist (hd : 0 < δ) (hw : gridWidthOK η) {v : E N}
    (hv : v ∈ gridShifts N δ) (i : Fin N) (x : E N) :
    dist (change δ η v i x) x ≤ 2*δ := by
  rw [EuclideanSpace.dist_eq, Finset.sum_eq_single i]
  · rw [Real.sqrt_sq dist_nonneg]
    simpa [change] using coordinate_displacement hd hw (hv i) (x i)
  · intro j _ hj
    simp [change,hj]
  · simp

lemma change_partial (δ η : ℝ) (v : E N) (i : Fin N) (x : E N) :
    change δ η v i (partialCompression δ η v i.val x) =
      partialCompression δ η v (i.val+1) x := by
  ext j
  by_cases h : j = i
  · subst j
    simp [change,partialCompression]
  · have e : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [change,partialCompression,WithLp.ofLp_toLp,ite_eq_right h,e]

lemma partial_dist (hd : 0 < δ) (hw : gridWidthOK η) {v : E N}
    (hv : v ∈ gridShifts N δ) (x : E N) (r : ℕ) (hr : r ≤ N) :
    dist (partialCompression δ η v r x) x ≤ 2*r*δ := by
  induction r with
  | zero =>
    have e : partialCompression δ η v 0 x = x := by ext; simp [partialCompression]
    simp [e]
  | succ r ih =>
    let i : Fin N := ⟨r,hr⟩
    rw [← change_partial δ η v i x]
    refine (dist_triangle _ (partialCompression δ η v r x) _).trans ?_
    refine (add_le_add (change_dist hd hw hv i _) (ih (by omega))).trans ?_
    push_cast
    linarith

private def slab (i : Fin N) (a b : ℝ) : Set (E N × ℝ) :=
  {(-EuclideanSpace.single i 1,-a),(EuclideanSpace.single i 1,b)}

private lemma slab_iff (i : Fin N) (a b : ℝ) (x : E N) :
    (∀ h ∈ slab i a b, ⟪h.1,x⟫ ≤ h.2) ↔ x i ∈ Icc a b := by
  simp [slab,inner_neg_left,EuclideanSpace.inner_single_left]

private lemma slab_finite (i : Fin N) (a b : ℝ) : (slab i a b).Finite :=
  (finite_singleton _).insert _

private lemma coordinate_cells (hd : 0 < δ) (hw : gridWidthOK η) (v : ℝ)
    {K : Set (E N)} (hk : IsCompact K) (i : Fin N) :
    ∃ H : Set (E N × ℝ), H.Finite ∧ ∀ x ∈ K,
      ∃ R ⊆ H, (∀ h ∈ R, ⟪h.1,x⟫ ≤ h.2) ∧
      ∃ a b : ℝ, ∀ y : E N, (∀ h ∈ R, ⟪h.1,y⟫ ≤ h.2) →
        gridCoordinate δ η v (y i) = b + a * y i := by
  have hc : ContinuousOn (fun x : E N => (x i - v + η*δ)/δ) K :=
    ((((EuclideanSpace.proj i : E N →L[ℝ] ℝ).continuous.sub continuous_const).add
      continuous_const).div_const δ).continuousOn
  obtain ⟨l,hl⟩ := hk.bddBelow_image hc
  obtain ⟨u,hu⟩ := hk.bddAbove_image hc
  let L := fun j : ℤ => v + j*δ - η*δ
  let U := fun j : ℤ => v + j*δ + η*δ
  let R := fun j => slab i (L j) (U j)
  let G := fun j => slab i (U j) (L (j+1))
  refine ⟨⋃ j ∈ Icc ⌊l⌋ ⌊u⌋, R j ∪ G j, (finite_Icc _ _).biUnion
    (fun j _ => (slab_finite _ _ _).union (slab_finite _ _ _)), ?_⟩
  intro x hx
  let j := period δ η v (x i)
  have hj : j ∈ Icc ⌊l⌋ ⌊u⌋ :=
    ⟨Int.floor_mono (hl (mem_image_of_mem _ hx)),Int.floor_mono (hu (mem_image_of_mem _ hx))⟩
  have hs : R j ∪ G j ⊆ ⋃ k ∈ Icc ⌊l⌋ ⌊u⌋, R k ∪ G k := fun _ hp => mem_iUnion₂.mpr ⟨j,hj,hp⟩
  have hb := period_bounds (η := η) hd v (x i)
  by_cases ht : x i ≤ U j
  · refine ⟨R j,subset_union_left.trans hs,(slab_iff _ _ _ _).mpr ⟨hb.1,ht⟩,
      (2*η)⁻¹,j*δ - L j / (2*η),?_⟩
    intro y hy
    rw [gridCoordinate_ramp hd hw v _ j ((slab_iff _ _ _ _).mp hy)]
    unfold L
    ring
  · have he : L (j+1) = v + (j+1 : ℝ)*δ - η*δ := by simp [L]
    refine ⟨G j,subset_union_right.trans hs,(slab_iff _ _ _ _).mpr
      ⟨le_of_not_ge ht,by rw [he]; exact hb.2.le⟩,0,(j+1 : ℝ)*δ,?_⟩
    intro y hy
    have h := (slab_iff i (U j) (L (j+1)) y).mp hy
    rw [he] at h
    rw [gridCoordinate_gap hd hw v _ j h,zero_mul,add_zero]

lemma compress_piecewise (hd : 0 < δ) (hw : gridWidthOK η) (v : E N)
    (s : Fin N → Prop) [DecidablePred s] :
    PolyhedralPush.PiecewiseAffine (compress δ η v s) := by
  intro K hk
  choose H hfin h using fun i => coordinate_cells hd hw (v i) hk i
  refine ⟨⋃ i, H i,finite_iUnion hfin,?_⟩
  intro x hx
  choose R hr hxR a b hE using fun i => h i x hx
  let A : E N →ₗ[ℝ] E N :=
    { toFun := fun y => WithLp.toLp 2 fun i => if s i then a i * y i else y i
      map_add' := by
        intro y z
        ext i
        by_cases hi : s i <;> simp [hi,mul_add]
      map_smul' := by
        intro c y
        ext i
        by_cases hi : s i <;> simp [hi,mul_left_comm] }
  refine ⟨⋃ i, R i,iUnion_mono hr,?_,A.toContinuousLinearMap,
    WithLp.toLp 2 (fun i => if s i then b i else 0),?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact hxR i p hi
  · intro y hy
    ext i
    have he := hE i y (fun p hp => hy.2 p (mem_iUnion.mpr ⟨i,hp⟩))
    by_cases hi : s i <;> simp [compress,A,hi,he]

def PartialProperties (δ η : ℝ) (v : E N) (P : Pushes N) : Prop :=
  ∀ r, ∀ (m : ℤ) (A : PolyhedralChain N m),
    IsPushLimit A.val (partialCompression δ η v r) (P r m A).val ∧
    currentSupport (P r m A).val ⊆ partialCompression δ η v r '' currentSupport A.val ∧
    ∀ B : PolyhedralChain N (m-1), B.val = currentBoundary A.val →
      (P r (m-1) B).val = currentBoundary (P r m A).val

theorem partial_push (push : PolyhedralPush.Spec.push) (hd : 0 < δ)
    (hw : gridWidthOK η) (v : E N) : ∃ P, PartialProperties δ η v P := by
  have aux (r : ℕ) := push (compress_lipschitz hd hw v (fun i => i.val < r))
    (compress_piecewise hd hw v (fun i => i.val < r))
  choose P hP using aux
  exact ⟨P,fun r m A => ⟨(hP r |>.1 m A).1,(hP r |>.1 m A).2.2⟩⟩

lemma partial_support (hd : 0 < δ) (hw : gridWidthOK η) {v : E N}
    (hv : v ∈ gridShifts N δ) {P : Pushes N} (hp : PartialProperties δ η v P)
    {r : ℕ} (hr : r ≤ N) (m : ℤ) (A : PolyhedralChain N m) :
    currentSupport (P r m A).val ⊆ nearby (2*r*δ) (currentSupport A.val) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (hp r m A).2.1 hy
  exact ⟨x,hx,partial_dist hd hw hv x r hr⟩

lemma sum_support {m : ℤ} {ι : Type} [Fintype ι] (C : ι → PolyhedralChain N m)
    {K : Set (E N)} (hc : ∀ i, currentSupport (C i).val ⊆ K) :
    currentSupport (∑ i, C i).val ⊆ K := by
  classical
  suffices ∀ s : Finset ι, currentSupport (∑ i ∈ s, C i).val ⊆ K from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun x hx => (hx.2 ⊤ (by simp) (fun _ _ => rfl)).elim
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    intro x hx
    by_contra h
    have off (A : PolyhedralChain N m) (ha : currentSupport A.val ⊆ K) :
        ∃ V : TopologicalSpace.Opens (E N), x ∈ V ∧ currentVanishesOn A.val V := by
      by_contra! hn
      exact h (ha ⟨hx.1,hn⟩)
    obtain ⟨U,hu,hu'⟩ := off _ (hc i)
    obtain ⟨V,hv,hv'⟩ := off _ ih
    apply hx.2 (U ⊓ V) ⟨hu,hv⟩
    intro α hα
    change (C i).val α + (∑ j ∈ s, C j).val α = 0
    rw [hu' α (fun _ hp => (hα hp).1),hv' α (fun _ hp => (hα hp).2),add_zero]

lemma total_eq (P : Pushes N) (S : Fin N → Step N) (m : ℤ) (A : PolyhedralChain N m) :
    total P S m A = ∑ i : Fin N, S i m (P i.val m A) := by
  simp [total]

def fillMap (N : ℕ) (m : ℤ) : PolyhedralChain N (m+1) →+ AmbientCurrent N m where
  toFun := fillingBoundary (m := m)
  map_zero' := by
    unfold fillingBoundary
    have h : currentBoundary (0 : AmbientCurrent N (m+1)) = 0 := rfl
    change (add_sub_cancel_right m 1 ▸ currentBoundary (0 : AmbientCurrent N (m+1)) :
      AmbientCurrent N m) = 0
    rw [h]
    exact Eq.rec (motive := fun k e => (e ▸ (0 : AmbientCurrent N (m+1-1)) : AmbientCurrent N k) = 0)
      rfl (add_sub_cancel_right m 1)
  map_add' := by
    intro X Y
    unfold fillingBoundary
    have h : currentBoundary (X+Y).val = currentBoundary X.val + currentBoundary Y.val := rfl
    rw [h]
    exact (Eq.rec (motive := fun k e => ∀ a b : AmbientCurrent N (m+1-1),
      (e ▸ (a+b) : AmbientCurrent N k) = (e ▸ a : AmbientCurrent N k) + (e ▸ b : AmbientCurrent N k))
      (fun _ _ => rfl) (add_sub_cancel_right m 1)) _ _

def regrade (N : ℕ) {k m : ℤ} (e : k = m) : PolyhedralChain N k →+ AmbientCurrent N m :=
  { toFun := fun A => e ▸ A.val
    map_zero' := by subst m; rfl
    map_add' := by subst m; intros; rfl }

lemma assemble (hd : 0 < δ) (hw : gridWidthOK η) {v : E N}
    (hv : v ∈ gridShifts N δ) {P : Pushes N} (hp : PartialProperties δ η v P)
    {S : Fin N → Step N} (hs : ∀ i, IsStep δ η v i (S i))
    (h0 : ∀ m A, P 0 m A = A)
    (hstep : ∀ (i : Fin N) (m : ℤ) (A : PolyhedralChain N m)
        (B : PolyhedralChain N (m-1)), B.val = currentBoundary A.val →
      (P (i.val+1) m A).val - (P i.val m A).val =
        fillMap N m (S i m (P i.val m A)) +
        regrade N (sub_add_cancel m 1) (S i (m-1) (P i.val (m-1) B))) :
    IsSweep δ η v P S := by
  refine ⟨hs,?_,?_⟩
  · intro r hr m A
    refine ⟨(hp r m A).1,?_,(hp r m A).2.2⟩
    intro y hy
    obtain ⟨x,hx,hxy⟩ := partial_support hd hw hv hp hr m A hy
    exact ⟨x,hx,hxy.trans (by gcongr)⟩
  intro m A
  have near (i : Fin N) : currentSupport (S i m (P i.val m A)).val ⊆
      nearby (2*N*δ) (currentSupport A.val) := by
    intro y hy
    obtain ⟨z,hz,hyz⟩ := ((hs i).1 m _).2.2 hy
    obtain ⟨x,hx,hzx⟩ := partial_support hd hw hv hp i.isLt.le m A hz
    refine ⟨x,hx,(dist_triangle y z x).trans ((add_le_add hyz hzx).trans ?_)⟩
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    linarith [mul_le_mul_of_nonneg_right hi hd.le]
  refine ⟨near,by rw [total_eq]; exact sum_support _ near,?_⟩
  intro B hb
  change _ = fillMap N m (total P S m A) + regrade N (sub_add_cancel m 1) (total P S (m-1) B)
  rw [total_eq,total_eq,map_sum,map_sum,← Finset.sum_add_distrib]
  simp_rw [← hstep _ m A B hb]
  let f := fun r => (P r m A).val
  have ht := Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i) N
  rw [Finset.sum_range_sub] at ht
  simpa only [f,h0] using ht.symm


lemma step_top (S : Step N) (A : PolyhedralChain N N) : S N A = 0 := by
  apply Subtype.ext
  exact (current_outside (Or.inr (by omega))).elim _ _

lemma homotopy_unique {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E N}
    {H J : AmbientCurrent N (m+1)} (h : IsHomotopyCurrent T f g H)
    (j : IsHomotopyCurrent T f g J) : H = J := by
  obtain ⟨P,hp,ph⟩ := h
  obtain ⟨Q,hq,qj⟩ := j
  have e : P = Q := ContinuousLinearMap.ext fun α => (hp α).trans (hq α).symm
  subst Q
  apply ContinuousLinearMap.ext
  intro α
  obtain ⟨F,χ,hf⟩ := (ph α).1
  exact tendsto_nhds_unique ((ph α).2 F χ hf) ((qj α).2 F χ hf)

lemma simplex_induction (cut : PolyhedralPush.Spec.cut)
    (mem : ∀ k (w : Fin (k+1) → E N), orderedSimplex w ∈ polyhedralIn univ k)
    {f : E N → E N} (hf : PolyhedralPush.PiecewiseAffine f)
    {k : ℕ} (L R : PolyhedralChain N k →+ PolyhedralChain N k)
    (h : ∀ w : Fin (k+1) → E N, PolyhedralPush.Adapted f w →
      ∀ A : PolyhedralChain N k, A.val = orderedSimplex w → L A = R A)
    (A : PolyhedralChain N k) : L A = R A := by
  have ha := cut hf A.property
  let G : AddSubgroup (AmbientCurrent N k) :=
    { carrier := {T | ∃ B : PolyhedralChain N k, B.val = T ∧ L B = R B}
      zero_mem' := ⟨0,rfl,by simp⟩
      add_mem' := by
        rintro _ _ ⟨B,rfl,hB⟩ ⟨C,rfl,hC⟩
        exact ⟨B+C,rfl,by rw [map_add,map_add,hB,hC]⟩
      neg_mem' := by
        rintro _ ⟨B,rfl,hB⟩
        exact ⟨-B,rfl,by rw [map_neg,map_neg,hB]⟩ }
  have hg : A.val ∈ G := by
    refine (AddSubgroup.closure_le (K := G)).mpr ?_ ha
    rintro _ ⟨w,_,hw,rfl⟩
    exact ⟨⟨_,mem k w⟩,rfl,h w hw _ rfl⟩
  obtain ⟨B,hB,hE⟩ := hg
  exact (Subtype.ext hB : B = A) ▸ hE

lemma initial (cut : PolyhedralPush.Spec.cut) (push : PolyhedralPush.Spec.push)
    (mem : ∀ k (w : Fin (k+1) → E N), orderedSimplex w ∈ polyhedralIn univ k)
    {v : E N} {P : Pushes N} (hp : PartialProperties δ η v P)
    (m : ℤ) (A : PolyhedralChain N m) : P 0 m A = A := by
  cases m with
  | negSucc j =>
    apply Subtype.ext
    exact (current_outside (Or.inl (by omega))).elim _ _
  | ofNat k =>
    have he : partialCompression δ η v 0 = id := by
      funext x
      ext i
      simp [partialCompression]
    have hf : PolyhedralPush.PiecewiseAffine (id : E N → E N) := by
      intro K _
      exact ⟨∅,finite_empty, fun _ _ => ⟨∅,Subset.rfl,by simp,
        ContinuousLinearMap.id ℝ _,0,by intro x _; simp⟩⟩
    obtain ⟨Q,_,hq,hu⟩ := push LipschitzWith.id hf
    refine simplex_induction cut mem hf (P 0 k) (AddMonoidHom.id _) ?_ A
    intro w hw B hb
    have hl := (hp 0 k B).1
    rw [he] at hl
    apply Subtype.ext
    change (P 0 k B).val = B.val
    rw [← hu k B _ hl,hq k w hw B hb,hb]
    rfl


open PolyhedralPush

lemma split_adapted {k : ℕ} {w : Fin (k+1) → E N} {v : E N} (i : Fin N)
    (h : Adapted (partialCompression δ η v (i.val+1)) w) :
    Adapted (partialCompression δ η v i.val) w ∧
    Adapted (change δ η v i) (partialCompression δ η v i.val ∘ w) := by
  obtain ⟨A,b,hA⟩ := h
  constructor
  · let L : E N →ₗ[ℝ] E N :=
      { toFun := fun y => WithLp.toLp 2 fun j => if j = i then y j else A y j
        map_add' := by intro x y; ext j; by_cases e : j = i <;> simp [e]
        map_smul' := by intro c y; ext j; by_cases e : j = i <;> simp [e] }
    refine ⟨L.toContinuousLinearMap,WithLp.toLp 2 (fun j => if j = i then 0 else b j),?_⟩
    intro y hy
    ext j
    by_cases e : j = i
    · subst j; simp [L,partialCompression]
    have eq : j ≤ i ↔ j < i := by omega
    simpa [L,e,partialCompression,eq] using congrArg (fun z : E N => z j) (hA hy)
  let K := convexHull ℝ (range w)
  have hc : IsCompact K := (finite_range w).isCompact_convexHull ℝ
  have hn : K.Nonempty := ⟨w 0,subset_convexHull ℝ _ (mem_range_self _)⟩
  have cont := (EuclideanSpace.proj i : E N →L[ℝ] ℝ).continuous.continuousOn (s := K)
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn cont
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hn cont
  let p := gridCoordinate δ η (v i)
  have hh (z : E N) (hz : z ∈ K) : p (z i) = b i + A z i := by
    simpa [partialCompression,p] using congrArg (fun u : E N => u i) (hA hz)
  let a := (p (y i) - p (x i)) / (y i - x i)
  have hp (t : ℝ) (ht : t ∈ Icc (x i) (y i)) :
      p t = p (x i) - a * x i + a * t := by
    rcases (ht.1.trans ht.2).eq_or_lt with he|he
    · rw [show t = x i by linarith [ht.1,ht.2]]; ring
    let r := (t - x i) / (y i - x i)
    have hd := sub_pos.mpr he
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ht.1) hd.le
    have hr' : r ≤ 1 := (div_le_one hd).mpr (by linarith [ht.2])
    have hz := (convex_convexHull ℝ (range w)) hx hy (sub_nonneg.mpr hr') hr (sub_add_cancel _ _)
    have e := hh _ hz
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,map_add,map_smul] at e
    have et : (1-r)*x i + r*y i = t := by
      dsimp [r]; field_simp; ring
    rw [et] at e
    rw [e]
    unfold a r
    rw [hh x hx,hh y hy]
    field_simp
    ring
  let L : E N →ₗ[ℝ] E N :=
    { toFun := fun z => WithLp.toLp 2 fun j => if j = i then a*z j else z j
      map_add' := by intro u z; ext j; by_cases e : j = i <;> simp [e,mul_add]
      map_smul' := by intro c z; ext j; by_cases e : j = i <;> simp [e,mul_left_comm] }
  refine ⟨L.toContinuousLinearMap, WithLp.toLp 2 (fun j => if j = i then p (x i)-a*x i else 0),?_⟩
  have hs : range (partialCompression δ η v i.val ∘ w) ⊆
      (EuclideanSpace.proj i : E N →L[ℝ] ℝ) ⁻¹' Icc (x i) (y i) := by
    rintro _ ⟨j,rfl⟩
    have hw : w j ∈ K := subset_convexHull ℝ _ (mem_range_self _)
    change partialCompression δ η v i.val (w j) i ∈ Icc _ _
    simp only [partialCompression,WithLp.ofLp_toLp,lt_self_iff_false,ite_false]
    exact ⟨hmin hw,hmax hw⟩
  intro z hz
  have ht := convexHull_min hs ((convex_Icc _ _).linear_preimage
    (EuclideanSpace.proj i : E N →L[ℝ] ℝ).toLinearMap) hz
  ext j
  by_cases e : j = i
  · subst j; simpa [L,change,p] using hp (z i) ht
  · simp [L,change,e]


lemma consecutive {v : E N} (hd : 0 < δ) (hw : gridWidthOK η)
    {P : Pushes N} (hp : PartialProperties δ η v P)
    (i : Fin N) (m : ℤ) (A : PolyhedralChain N m) :
    IsPushLimit (P i.val m A).val (change δ η v i) (P (i.val+1) m A).val := by
  obtain ⟨Q,hq,_,_⟩ := push (compress_lipschitz hd hw v (fun j => j = i))
    (compress_piecewise hd hw v (fun j => j = i))
  suffices Q m (P i.val m A) = P (i.val+1) m A by
    rw [← this]; exact (hq m _).1
  cases m with
  | negSucc l =>
    apply Subtype.ext
    exact (current_outside (Or.inl (by omega))).elim _ _
  | ofNat k =>
    refine simplex_induction cut (fun _ w => PolyhedralOperations.simplex_mem w (subset_univ _))
      (compress_piecewise hd hw v (fun j => j.val < i.val+1))
      ((Q k).comp (P i.val k)) (P (i.val+1) k) ?_ A
    intro w h B hb
    obtain ⟨h₁,h₂⟩ := split_adapted (δ := δ) (η := η) (v := v) i h
    have e₁ := (simplex (compress_lipschitz hd hw v (fun j => j.val < i.val)) w h₁).1
    have e₂ := (simplex (compress_lipschitz hd hw v (fun j => j.val < i.val+1)) w h).1
    rw [← hb] at e₁ e₂
    have e₃ := (simplex (compress_lipschitz hd hw v (fun j => j = i))
      (partialCompression δ η v i.val ∘ w) h₂).1
    change IsPushLimit (orderedSimplex (partialCompression δ η v i.val ∘ w))
      (change δ η v i) (orderedSimplex (change δ η v i ∘ partialCompression δ η v i.val ∘ w)) at e₃
    have eq : change δ η v i ∘ partialCompression δ η v i.val ∘ w =
        partialCompression δ η v (i.val+1) ∘ w := funext fun j => change_partial _ _ _ _ _
    erw [eq,← NormalPush.unique (hp i.val k B).1 e₁] at e₃
    apply Subtype.ext
    exact (NormalPush.unique (hq k (P i.val k B)).1 e₃).trans (NormalPush.unique (hp (i.val+1) k B).1 e₂).symm

lemma cast_eval {m n : ℤ} (e : m = n) (T : AmbientCurrent N m) (α : AmbientTest N n) :
    (e ▸ T : AmbientCurrent N n) α = T (Eq.mpr (congrArg (AmbientTest N) e) α) := by
  subst n; rfl

lemma fill_eval {m : ℤ} (C : PolyhedralChain N (m+1)) (α : AmbientTest N m) :
    fillMap N m C α = C.val (formD ⊤ m α) := by
  change fillingBoundary C α = _
  unfold fillingBoundary
  rw [cast_eval]
  change C.val (boundaryD ⊤ (m+1) _) = _
  congr 1
  suffices ∀ (n : ℤ) (e : n = m) (g : n+1 = m+1),
      (Eq.mp (congrArg (fun k => AmbientTest N n →L[ℝ] AmbientTest N k) g) (formD ⊤ n))
        (Eq.mpr (congrArg (AmbientTest N) e) α) = formD ⊤ m α from
    this _ (add_sub_cancel_right m 1) (sub_add_cancel (m+1) 1)
  intro n e g
  subst n
  rfl


theorem sweep_of_single (hs : Spec.single) : Spec.sweep := by
  intro N δ η v hd hw hv
  choose S hS using hs hd hw hv
  obtain ⟨P,hP⟩ := partial_push push hd hw v
  have h0 := initial cut push (fun _ w => PolyhedralOperations.simplex_mem w (subset_univ _)) hP
  refine ⟨P,S,assemble hd hw hv hP hS h0 ?_⟩
  intro i m A B hb
  have hid := (hP 0 m (P i.val m A)).1
  have he : partialCompression δ η v 0 = id := by
    funext x; ext j; simp [partialCompression]
  rw [h0,he] at hid
  obtain ⟨H,J,hH,hJ,_,_,eq,_⟩ := NormalPush.homotopy (normal (P i.val m A))
    LipschitzWith.id (compress_lipschitz hd hw v (fun j => j = i)) hid
    (consecutive hd hw hP i m A)
  rw [← (hP i.val m A).2.2 B hb] at hJ
  rw [homotopy_unique hH ((hS i).1 m _).1,homotopy_unique hJ ((hS i).1 (m-1) _).1] at eq
  apply ContinuousLinearMap.ext
  intro α
  rw [ContinuousLinearMap.add_apply,fill_eval]
  unfold regrade
  change _ = _ + ((sub_add_cancel m 1) ▸ (S i (m-1) (P i.val (m-1) B)).val : AmbientCurrent N m) α
  rw [cast_eval]
  exact eq α


open NormalPush Filter
open scoped ContDiff

lemma ambientStep {v : E N} (hd : 0 < δ) (hw : gridWidthOK η)
    (hv : v ∈ gridShifts N δ) (i : Fin N) (m : ℤ) :
    ∃ S : PolyhedralChain N m →+ AmbientCurrent N (m+1),
      ∀ A, IsHomotopyCurrent A.val id (change δ η v i) (S A) ∧
        CompactNormal (S A) ∧ currentSupport (S A) ⊆ nearby (2*δ) (currentSupport A.val) := by
  let g := change δ η v i
  obtain ⟨F,a⟩ := regularize (LipschitzWith.id (α := E N))
  obtain ⟨G,b⟩ := regularize (compress_lipschitz hd hw v (fun j => j = i))
  let R := fun j => straightHomotopy (F j) (G j)
  choose P hp hn hs using fun A : PolyhedralChain N m => SmoothPush.interval (normal A)
  have approx (A) : IsSmoothApproximation (currentSupport (P A)) (straightHomotopy id g) R :=
    straightApprox a b (hn A).1
  choose S hS using fun A => fromApprox (hn A) (approx A)
  have add (A B : PolyhedralChain N m) : S (A+B) = S A + S B := by
    let K := currentSupport (P A) ∪ currentSupport (P B) ∪ currentSupport (P (A+B))
    have hk : IsCompact K := ((hn A).1.union (hn B).1).union (hn (A+B)).1
    obtain ⟨χ,hχ,hc,h1⟩ := bump hk
    have ap (W) (h : currentSupport (P W) ⊆ K) :
        IsPushApproximation (P W) (straightHomotopy id g) R (fun _ => χ) :=
      ⟨approx W,fun j => ⟨hχ,hc,fun x hx => h1 x (h hx),fun _ _ =>
        SmoothHomotopy.smoothAt (a.smooth j).contDiffAt (b.smooth j).contDiffAt⟩⟩
    have pe : P (A+B) = P A + P B := by
      apply ContinuousLinearMap.ext
      intro α
      rw [ContinuousLinearMap.add_apply,hp,hp,hp]
      exact intervalIntegral.integral_add
        ((SmoothPush.sliceCont (normal A) α).intervalIntegrable _ _)
        ((SmoothPush.sliceCont (normal B) α).intervalIntegrable _ _)
    apply ContinuousLinearMap.ext
    intro α
    have l := ((hS A).1 α).2 _ _ (ap A (subset_union_left.trans subset_union_left))
    have r := ((hS B).1 α).2 _ _ (ap B (subset_union_right.trans subset_union_left))
    have t := ((hS (A+B)).1 α).2 _ _ (ap _ subset_union_right)
    rw [pe] at t
    exact tendsto_nhds_unique t (l.add r)
  refine ⟨AddMonoidHom.mk' S add,fun A => ⟨⟨P A,hp A,(hS A).1⟩,(hS A).2.1,?_⟩⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (hS A).2.2.1 hy
  obtain ⟨s,hs,x,hx,rfl⟩ := hs A hz
  refine ⟨x,hx,?_⟩
  have e : spaceProjection N (timeSlice s x) = x := by
    ext j
    change timeSlice s x j.succ = x j
    simp [timeSlice]
  have et : timeSlice s x 0 = s := by simp [timeSlice]
  rw [dist_eq_norm,straightHomotopy,e,et,id_eq,sub_smul,one_smul,
    show x - s • x + s • g x - x = s • (g x - x) by rw [smul_sub]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg hs.2).trans (change_dist hd hw hv i x)


open PolyhedralOperations

def pieceChain {k : ℕ} (p : Piece N k) : PolyhedralChain N k :=
  ⟨_,p.mem (subset_univ _)⟩

def PieceSweep (δ η : ℝ) (v : E N) (i : Fin N) : Prop :=
  ∀ (k : ℕ) (p : Piece N k) (T : AmbientCurrent N ((k : ℤ)+1)),
    IsHomotopyCurrent p.act id (change δ η v i) T →
    T ∈ polyhedralIn univ ((k : ℤ)+1) ∧
    (∀ α : AmbientTest N ((k : ℤ)+1), (∀ x, comass (α x) ≤ 1) →
      |T α| ≤ 2*δ*(H k p.cell).toReal) ∧
    ((∃ u : E k, u ≠ 0 ∧ ∀ j : Fin N, j ≠ i → p.chart.linearIsometry u j = 0) → T = 0)

lemma extendPieces {v : E N} {i : Fin N} (hd : 0 < δ) (h : PieceSweep δ η v i)
    {m : ℤ} (S : PolyhedralChain N m →+ AmbientCurrent N (m+1))
    (hs : ∀ A, IsHomotopyCurrent A.val id (change δ η v i) (S A))
    (A : PolyhedralChain N m) :
    S A ∈ polyhedralIn univ (m+1) ∧
    currentMass (S A) ≤ ENNReal.ofReal (2*δ) * polyhedralMass A := by
  cases m with
  | negSucc j =>
    have he : A = 0 := Subtype.ext ((current_outside (Or.inl (by omega))).elim _ _)
    rw [he,map_zero]
    exact ⟨zero_mem _,by simp [currentMass,currentMassOn]⟩
  | ofNat k =>
    obtain ⟨ι,fi,p,n,_,ho,he⟩ := decompose (k := k) A.property
    have e : A = ∑ j, n j • pieceChain (p j) := by
      apply Subtype.ext
      simpa [pieceChain] using he
    have hp (j) := h k (p j) _ (hs (pieceChain (p j)))
    unfold polyhedralMass
    rw [he,mass p n ho,e,map_sum,Finset.mul_sum]
    simp_rw [map_zsmul]
    constructor
    · exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hp j).1 _
    refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ?_
    let f := fun j => (n j : ℝ) * S (pieceChain (p j)) α
    rw [sum_apply]
    simp only [smul_apply,zsmul_eq_mul]
    refine (ENNReal.ofReal_le_ofReal (show ∑ j, f j ≤ ∑ j, |f j| from
      Finset.sum_le_sum fun _ _ => le_abs_self _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp [f]
    rw [abs_mul,← Int.cast_abs,← Nat.cast_natAbs,ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ((hp j).2.1 α ha)) zero_le).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_left_comm]
    gcongr <;> exact ENNReal.ofReal_toReal_le

theorem step_of_pieces {v : E N} (hd : 0 < δ) (hw : gridWidthOK η)
    (hv : v ∈ gridShifts N δ) (i : Fin N) (h : PieceSweep δ η v i) :
    ∃ S, IsStep δ η v i S := by
  choose T ht using ambientStep hd hw hv i
  have he (m) := extendPieces hd h (T m) (fun A => (ht m A).1)
  let S : Step N := fun m => (T m).codRestrict _ (fun A => (he m A).1)
  refine ⟨S,fun m A => ⟨(ht m A).1,(he m A).2,(ht m A).2.2⟩,?_,step_top S⟩
  intro k p hk A ha
  have e := (ht k A).1
  rw [ha] at e
  exact Subtype.ext ((h k p _ e).2.2 hk)


open MeasureTheory

def verticalPair {k : ℕ} (p : Piece N k) (i : Fin N) (d : E N → ℝ)
    (α : AmbientTest N ((k : ℤ)+1)) : ℝ :=
  ∫ x in p.cell, (∫ t in (0 : ℝ)..d x,
    α (x + t • EuclideanSpace.single i 1)
      (Fin.cons (EuclideanSpace.single i 1) p.frame)) ∂H k

lemma vertical_bound {k : ℕ} (p : Piece N k) (i : Fin N) (d : E N → ℝ)
    (hd : ∀ x, |d x| ≤ 2*δ)
    (α : AmbientTest N ((k : ℤ)+1)) (ha : ∀ x, comass (α x) ≤ 1) :
    |verticalPair p i d α| ≤ 2*δ*(H k p.cell).toReal := by
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (fullPolytope_measure_lt_top p.chart p.full)
    (fun x _ => ?_)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · intro t _
    let y := x + t • EuclideanSpace.single i 1
    let a : E N [⋀^Fin (k+1)]→L[ℝ] ℝ := α y
    have h : ‖a‖ ≤ 1 := (comass_eq_norm (α y)).symm.le.trans (ha y)
    have ho : Orthonormal ℝ p.frame :=
      (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.comp_linearIsometry p.chart.linearIsometry
    refine (a.le_opNorm (Fin.cons (EuclideanSpace.single i 1) p.frame)).trans ?_
    rw [Fin.prod_univ_succ]
    simp [ho.1,h]
  · simpa using hd x

lemma vertical_zero {k : ℕ} (p : Piece N k) (i : Fin N) (d : E N → ℝ)
    (hk : ∃ u : E k, u ≠ 0 ∧ ∀ j : Fin N, j ≠ i → p.chart.linearIsometry u j = 0)
    (α : AmbientTest N ((k : ℤ)+1)) : verticalPair p i d α = 0 := by
  obtain ⟨u,hu,hj⟩ := hk
  let L := p.chart.linearIsometry.toLinearMap
  have e : L u = (L u i) • EuclideanSpace.single i 1 := by
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [h,Ne.symm h,show L u j = 0 from hj j h]
  have hn : L u i ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact hu (p.chart.linearIsometry.injective (e.trans (map_zero L).symm))
  have mem : L u ∈ Submodule.span ℝ (range p.frame) := by
    have he : range p.frame = L '' range (EuclideanSpace.basisFun (Fin k) ℝ) :=
      (range_comp L _)
    erw [he,← Submodule.map_span,(EuclideanSpace.basisFun (Fin k) ℝ).toBasis.span_eq]
    exact ⟨u,Submodule.mem_top,rfl⟩
  have dep : ¬ LinearIndependent ℝ (Fin.cons (EuclideanSpace.single i 1) p.frame) := by
    intro h
    apply (linearIndependent_finCons.mp h).2
    have hm := Submodule.smul_mem _ (L u i)⁻¹ mem
    simpa only [show (L u i)⁻¹ • L u = EuclideanSpace.single i 1 by
      calc
        _ = (L u i)⁻¹ • ((L u i) • EuclideanSpace.single i 1) := congrArg ((L u i)⁻¹ • ·) e
        _ = _ := inv_smul_smul₀ hn _] using hm
  have hz (y : E N) : α y (Fin.cons (EuclideanSpace.single i 1) p.frame) = 0 :=
    (α y).toAlternatingMap.map_linearDependent _ dep
  simp [verticalPair,hz]


def displacement (δ η : ℝ) (v : E N) (i : Fin N) (x : E N) :=
  gridCoordinate δ η (v i) (x i) - x i

lemma pieces_of_vertical {v : E N} {i : Fin N} (hd : 0 < δ) (hw : gridWidthOK η)
    (hv : v ∈ gridShifts N δ)
    (formula : ∀ (k : ℕ) (p : Piece N k) (T : AmbientCurrent N ((k : ℤ)+1)),
      IsHomotopyCurrent p.act id (change δ η v i) T →
      ∀ α, T α = verticalPair p i (displacement δ η v i) α)
    (poly : ∀ (k : ℕ) (p : Piece N k), ∃ C : PolyhedralChain N ((k : ℤ)+1),
      ∀ α, C.val α = verticalPair p i (displacement δ η v i) α) :
    PieceSweep δ η v i := by
  intro k p T ht
  obtain ⟨C,hC⟩ := poly k p
  have he : T = C.val := ContinuousLinearMap.ext fun α => (formula k p T ht α).trans (hC α).symm
  refine ⟨by rw [he]; exact C.property,?_,?_⟩
  · intro α ha
    rw [formula k p T ht]
    refine vertical_bound p i _ (fun x => ?_) α ha
    simpa only [Real.dist_eq,displacement] using coordinate_displacement hd hw (hv i) (x i)
  · intro hk
    exact ContinuousLinearMap.ext fun α =>
      (formula k p T ht α).trans (vertical_zero p i _ hk α)


variable {k : ℕ}

lemma shear (a : E N [⋀^Fin (k+1)]→L[ℝ] ℝ) (e : E N) (w : Fin k → E N)
    (c : Fin k → ℝ) (r : ℝ) :
    a (Fin.cons (r • e) (fun j => w j + c j • e)) = r * a (Fin.cons e w) := by
  let b := a.toAlternatingMap
  let V (s : Finset (Fin k)) : Fin (k+1) → E N :=
    Fin.cons e (fun j => if j ∈ s then w j + c j • e else w j)
  have aux (s) : b (V s) = b (Fin.cons e w) := by
    induction s using Finset.induction_on with
    | empty => simp [V]
    | @insert j s hj ih =>
      have eq : V (insert j s) = Function.update (V s) j.succ (V s j.succ + c j • V s 0) := by
        funext l
        cases l using Fin.cases with
        | zero => rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp [V]
        | succ l =>
          by_cases h : l = j
          · subst l; simp [V,hj]
          · simp [V,h]
      rw [eq,b.map_update_add,b.map_update_smul,b.map_update_self _ (Fin.succ_ne_zero _),
        smul_zero,add_zero,Function.update_eq_self,ih]
  have eq : Fin.cons (r • e) (fun j => w j + c j • e) =
      Function.update (V Finset.univ) 0 (r • V Finset.univ 0) := by
    funext l
    cases l using Fin.cases <;> simp [V]
  change b _ = r • b _
  rw [eq,b.map_update_smul,Function.update_eq_self,aux]

def shift (e : E N) (d : E N → ℝ) (x : E N) := x + d x • e

lemma shift_smooth (e : E N) {d : E N → ℝ} (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (shift e d) := contDiff_id.add (hd.smul contDiff_const)

lemma slice_shift (e : E N) {d : E N → ℝ} (hd : ContDiff ℝ ∞ d)
    (α : AmbientTest N ((k : ℤ)+1)) (x : E N) (s : ℝ) (w : Fin k → E N) :
    timeComponent N k (formPullback ((k : ℤ)+1) (straightHomotopy id (shift e d)) α
      (timeSlice s x)) w =
    d x * α (x + (s*d x) • e) (Fin.cons e w) := by
  let F := straightHomotopy id (shift e d)
  let A := fderiv ℝ F (timeSlice s x)
  obtain ⟨h1,h2⟩ := SmoothHomotopy.derivs s (contDiffAt_id (x := x)) (shift_smooth e hd).contDiffAt
  have he : F (timeSlice s x) = x + (s*d x) • e := by
    unfold F; rw [straightHomotopy_slice]
    simp only [shift,id_eq,sub_smul,one_smul,smul_add,smul_smul]
    abel
  have ha : A ∘ Matrix.vecCons (timeSlice 1 (0 : E N)) (spaceInclusion N ∘ w) =
      Fin.cons (d x • e) (fun j => w j + (s * fderiv ℝ d x (w j)) • e) := by
    funext j
    cases j using Fin.cases with
    | zero => simpa [shift] using h1
    | succ j =>
      change (A.comp (spaceInclusion N)) (w j) = w j + (s * fderiv ℝ d x (w j)) • e
      have hD := (hasFDerivAt_id (𝕜 := ℝ) x).add
        (((hd.differentiable (by simp)) x).hasFDerivAt.smul_const e)
      rw [show A.comp (spaceInclusion N) = _ from h2,show fderiv ℝ (shift e d) x = _ from hD.fderiv]
      simp [sub_smul,smul_add,smul_smul]
      <;> abel
  change α (F (timeSlice s x))
    (A ∘ Matrix.vecCons (timeSlice 1 (0 : E N)) (spaceInclusion N ∘ w)) = _
  erw [he,ha]
  exact shear _ _ _ _ _


open scoped Topology

lemma cellFinite (p : Piece N k) : IsFiniteMeasure ((H k).restrict p.cell) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact fullPolytope_measure_lt_top p.chart p.full⟩

lemma swap_cell (p : Piece N k) (f : ℝ → E N → ℝ) (hf : Continuous f.uncurry) :
    (∫ t in (0 : ℝ)..1, ∫ x in p.cell, f t x ∂H k) =
      ∫ x in p.cell, (∫ t in (0 : ℝ)..1, f t x) ∂H k := by
  haveI := cellFinite p
  simp_rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  apply integral_integral_swap
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod p.compact).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  have hm : ∀ᵐ z ∂(volume.restrict (Icc (0 : ℝ) 1)).prod ((H k).restrict p.cell),
      z ∈ Icc (0 : ℝ) 1 ×ˢ p.cell := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod p.compact.measurableSet)]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem p.compact.measurableSet] with x hx
    exact ⟨ht,hx⟩
  exact hm.mono hC

def fiber (p : Piece N k) (i : Fin N) (α : AmbientTest N ((k : ℤ)+1))
    (x : E N) (t : ℝ) :=
  α (x + t • EuclideanSpace.single i 1) (Fin.cons (EuclideanSpace.single i 1) p.frame)

lemma fiber_cont (p : Piece N k) (i : Fin N) (α : AmbientTest N ((k : ℤ)+1)) :
    Continuous (fiber p i α).uncurry := by
  let a : Covector N ((k : ℤ)+1) →L[ℝ] ℝ :=
    frameVector (Fin.cons (EuclideanSpace.single i 1) p.frame)
  exact a.continuous.comp (α.continuous.comp
    (continuous_fst.add (continuous_snd.smul continuous_const)))

lemma swap_vertical (p : Piece N k) (i : Fin N) (d : E N → ℝ) (hd : Continuous d)
    (α : AmbientTest N ((k : ℤ)+1)) :
    (∫ s in (0 : ℝ)..1, ∫ x in p.cell, d x * fiber p i α x (s*d x) ∂H k) =
      verticalPair p i d α := by
  rw [swap_cell p (fun s x => d x * fiber p i α x (s*d x)) (show Continuous (fun z : ℝ × E N =>
    d z.2 * fiber p i α z.2 (z.1*d z.2)) from
      (hd.comp continuous_snd).mul ((fiber_cont p i α).comp
        (continuous_snd.prodMk (continuous_fst.mul (hd.comp continuous_snd)))))]
  apply setIntegral_congr_fun p.compact.measurableSet
  intro x _
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  simpa only [fiber,smul_eq_mul,zero_mul,one_mul] using
    intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fiber p i α x) (d x)

lemma vertical_limit (p : Piece N k) (i : Fin N) {d : E N → ℝ} {D : ℕ → E N → ℝ}
    (hd : Continuous d) (hD : ∀ n, Continuous (D n)) (h : TendstoUniformlyOn D d atTop p.cell)
    (α : AmbientTest N ((k : ℤ)+1)) :
    Tendsto (fun n => verticalPair p i (D n) α) atTop (𝓝 (verticalPair p i d α)) := by
  let f := fun z : E N × ℝ => ∫ t in (0 : ℝ)..z.2, fiber p i α z.1 t
  have hf : Continuous f :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (fiber_cont p i α)
  obtain ⟨M,hM⟩ := p.compact.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨C,hC⟩ := (p.compact.prod (isCompact_Icc (a := -M-1) (b := M+1))).exists_bound_of_continuousOn
    hf.continuousOn
  haveI := cellFinite p
  change Tendsto (fun n => ∫ x in p.cell, f (x,D n x) ∂H k) atTop
    (𝓝 (∫ x in p.cell, f (x,d x) ∂H k))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun j =>
      (hf.comp (continuous_id.prodMk (hD j))).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with j hj
    filter_upwards [ae_restrict_mem p.compact.measurableSet] with x hx
    have h1 := abs_le.mp (show |d x| ≤ M from hM x hx)
    have h2 := abs_lt.mp (show |d x - D j x| < 1 by simpa [Real.dist_eq] using hj x hx)
    exact hC _ ⟨hx,by change D j x ∈ Icc _ _; constructor <;> linarith⟩
  · filter_upwards [ae_restrict_mem p.compact.measurableSet] with x hx
    exact (hf.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (h.tendsto_at hx))


lemma regular_shift {g : E N → E N} {L : ℝ≥0} (hg : LipschitzWith L g)
    (i : Fin N) (d : E N → ℝ) (he : g = shift (EuclideanSpace.single i 1) d) :
    Continuous d ∧ ∃ (D : ℕ → E N → ℝ) (K : ℝ≥0),
      (∀ j, ContDiff ℝ ∞ (D j)) ∧
      (∀ V, IsCompact V → TendstoUniformlyOn D d atTop V) ∧
      Regularization g (fun j => shift (EuclideanSpace.single i 1) (D j)) K := by
  let π := (EuclideanSpace.proj i : E N →L[ℝ] ℝ)
  let B := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  have eq : π ∘ (g - id) = d := by
    funext x
    simp [π,he,shift]
  obtain ⟨F,a⟩ := regularize (hg.sub LipschitzWith.id)
  let D := fun j => π ∘ F j
  have hu (V) (hv : IsCompact V) : TendstoUniformlyOn D d atTop V := by
    rw [← eq]
    exact π.uniformContinuous.comp_tendstoUniformlyOn (a.conv V hv)
  have hs j : ContDiff ℝ ∞ (D j) := π.contDiff.comp (a.smooth j)
  refine ⟨eq ▸ π.continuous.comp (hg.continuous.sub continuous_id),D,
    1 + ‖B‖₊ * (‖π‖₊ * (L+1)),hs,hu,fun j => shift_smooth _ (hs j),
    fun j => LipschitzWith.id.add (B.lipschitzWith.comp
      (π.lipschitzWith.comp (a.lip j))),?_⟩
  intro V hv
  have hi : TendstoUniformlyOn (fun _ : ℕ => (@id (E N))) id atTop V :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa using he
  rw [he]
  exact hi.add (B.uniformContinuous.comp_tendstoUniformlyOn (hu V hv))

lemma vertical_formula (p : Piece N k) (i : Fin N) {d : E N → ℝ} {L : ℝ≥0}
    (hl : LipschitzWith L (shift (EuclideanSpace.single i 1) d))
    (T : AmbientCurrent N ((k : ℤ)+1))
    (ht : IsHomotopyCurrent p.act id (shift (EuclideanSpace.single i 1) d) T)
    (α : AmbientTest N ((k : ℤ)+1)) : T α = verticalPair p i d α := by
  let e := EuclideanSpace.single i (1 : ℝ)
  obtain ⟨hd,D,K,hD,hu,hreg⟩ := regular_shift hl i d rfl
  have hid : Regularization (@id (E N)) (fun _ => id) 1 :=
    ⟨fun _ => contDiff_id,fun _ => LipschitzWith.id,fun _ _ =>
      Metric.tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ =>
        by simpa using he⟩
  obtain ⟨P,hP,hN,hS⟩ := SmoothPush.interval (normal (pieceChain p))
  obtain ⟨Q,hQ,hT⟩ := ht
  have eq : Q = P := ContinuousLinearMap.ext fun β => (hQ β).trans (hP β).symm
  subst Q
  let R := fun j => straightHomotopy id (shift e (D j))
  let U := (fun z : ℝ × E N => timeSlice z.1 z.2) '' (Icc 0 1 ×ˢ p.cell)
  have hc : IsCompact U := (isCompact_Icc.prod p.compact).image SmoothPush.joint
  obtain ⟨χ,hχ,hcχ,h1⟩ := bump (hN.1.union hc)
  have ap : IsPushApproximation P (straightHomotopy id (shift e d)) R (fun _ => χ) :=
    ⟨straightApprox hid hreg hN.1,fun j =>
      ⟨hχ,hcχ,fun z hz => h1 z (Or.inl hz),fun _ _ =>
        SmoothHomotopy.smoothAt contDiffAt_id (hreg.smooth j).contDiffAt⟩⟩
  refine tendsto_nhds_unique ((hT α).2 _ _ ap)
    ((vertical_limit p i hd (fun j => (hD j).continuous) (hu p.cell p.compact) α).congr'
      (Eventually.of_forall fun j => ?_))
  dsimp only [smoothPushPairing]
  rw [hP,← swap_vertical p i _ (hD j).continuous]
  unfold intervalPairing
  symm
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  change p.act _ = _
  rw [p.eval]
  apply setIntegral_congr_fun p.compact.measurableSet
  intro x hx
  have hχx : χ (timeSlice s x) = 1 := (h1 _ (Or.inr ⟨(s,x),⟨hs,hx⟩,rfl⟩)).eq_of_nhds
  change timeComponent N k (cutoffPullback (R j) χ α (timeSlice s x)) p.frame = _
  rw [cutoffPullback_apply (ap.2 j)]
  dsimp only
  rw [hχx,one_smul]
  exact slice_shift e (hD j) α x s p.frame


open Geometry
variable {n : ℕ}

def Filled (S : Set (E n)) : Prop :=
  IsCompact S ∧ ∃ T : AmbientCurrent n n, T ∈ polyhedralIn S n ∧
    ∀ α, T α = ∫ x in S, α x (EuclideanSpace.basisFun (Fin n) ℝ)

lemma fill_polytope {S : Set (E n)} (h : IsPolytope S) : Filled S := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨h.1.isClosed,h.2⟩,?_⟩
  by_cases hi : (interior S).Nonempty
  · obtain ⟨s,hs,_,he⟩ := nonempty_isPolytope_iff.mp ⟨hi.mono interior_subset,h⟩
    let p : Piece n n := ⟨AffineIsometry.id,S,⟨⟨s,hs,he⟩,hi⟩⟩
    refine ⟨p.act,p.mem (by rintro _ ⟨x,hx,rfl⟩; exact hx),?_⟩
    intro α
    rw [p.eval]
    exact SimplexStokes.plane p.chart p.domain (fun x => frameVector p.frame (α x))
  · have hz : volume S = 0 := by
      refine measure_mono_null ?_ (h.1.convex.addHaar_frontier volume)
      rw [frontier,not_nonempty_iff_eq_empty.mp hi,diff_empty]
      exact subset_closure
    refine ⟨0,zero_mem _,fun α => ?_⟩
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
    rfl

lemma poly_mono {S U : Set (E n)} (h : S ⊆ U) :
    polyhedralIn S n ≤ polyhedralIn U n := by
  apply AddSubgroup.closure_mono
  cases n with
  | zero =>
    rintro _ ⟨x,hx,he⟩
    exact ⟨x,h hx,he⟩
  | succ n =>
    rintro _ ⟨f,P,hp,hf,he⟩
    exact ⟨f,P,hp,hf.trans h,he⟩

lemma fill_union {S U : Set (E n)} (hs : Filled S) (hu : Filled U)
    (hi : Filled (S ∩ U)) : Filled (S ∪ U) := by
  obtain ⟨cs,A,ha,ea⟩ := hs
  obtain ⟨cu,B,hb,eb⟩ := hu
  obtain ⟨ci,C,hc,ec⟩ := hi
  refine ⟨cs.union cu,A+B-C,sub_mem (add_mem (poly_mono subset_union_left ha)
    (poly_mono subset_union_right hb)) (poly_mono (inter_subset_left.trans subset_union_left) hc),?_⟩
  intro α
  let f := fun x => α x (EuclideanSpace.basisFun (Fin n) ℝ)
  have hf : Continuous f := (frameVector (EuclideanSpace.basisFun (Fin n) ℝ)).continuous.comp α.continuous
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ea,eb,ec,sub_eq_iff_eq_add]
  rw [← integral_add_measure (hf.continuousOn.integrableOn_compact cs) (hf.continuousOn.integrableOn_compact cu),
      ← integral_add_measure (hf.continuousOn.integrableOn_compact (cs.union cu)) (hf.continuousOn.integrableOn_compact ci),
      Measure.restrict_union_add_inter S cu.measurableSet]

lemma poly_inter {S U : Set (E n)} (hs : IsPolytope S) (hu : IsPolytope U) :
    IsPolytope (S ∩ U) :=
  ⟨(isPolyhedron_iff_affine _).mpr (VariationalNotes.ConvexGeometry.polyhedron_inter
    ((isPolyhedron_iff_affine _).mp hs.1) ((isPolyhedron_iff_affine _).mp hu.1)),
    hs.2.subset inter_subset_left⟩

lemma fill_finite {ι : Type} (s : Finset ι) (f : ι → Set (E n))
    (h : ∀ j ∈ s, IsPolytope (f j)) : Filled (⋃ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
    exact ⟨isCompact_empty,0,zero_mem _,fun α => by simp⟩
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    have hp := h i (Finset.mem_insert_self _ _)
    have hq : ∀ j ∈ s, IsPolytope (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    apply fill_union (fill_polytope hp) (ih f hq)
    simp_rw [inter_iUnion]
    exact ih (fun j => f i ∩ f j) fun j hj => poly_inter hp (hq j hj)


lemma inter_rows {S U : Set (E n)} (hs : IsPolyhedron S) (hu : IsPolyhedron U) :
    IsPolyhedron (S ∩ U) :=
  (isPolyhedron_iff_affine _).mpr (VariationalNotes.ConvexGeometry.polyhedron_inter
    ((isPolyhedron_iff_affine _).mp hs) ((isPolyhedron_iff_affine _).mp hu))

lemma pull_rows {S : Set (E n)} (hs : IsPolyhedron S) (f : E k →ᵃ[ℝ] E n) :
    IsPolyhedron (f ⁻¹' S) :=
  (isPolyhedron_iff_affine _).mpr (VariationalNotes.ConvexGeometry.polyhedron_affine_preimage
    f S ((isPolyhedron_iff_affine _).mp hs))

lemma le_rows (f g : E n →ᵃ[ℝ] ℝ) : IsPolyhedron {x | f x ≤ g x} := by
  apply (isPolyhedron_iff_affine _).mpr
  refine ⟨{f-g},?_⟩
  ext x
  simp [sub_nonpos]

def region (p : Piece N k) (d : E N → ℝ) (r : ℝ) : Set (E (k+1)) :=
  {z | spaceProjection k z ∈ p.domain ∧ 0 ≤ r * z 0 ∧
    r * z 0 ≤ r * d (p.chart (spaceProjection k z))}

lemma filled_region (hd : 0 < δ) (hw : gridWidthOK η) {v : E N}
    (hv : v ∈ gridShifts N δ) (p : Piece N k) (i : Fin N) (r : ℝ) (hr : r = 1 ∨ r = -1) :
    Filled (region p (displacement δ η v i) r) := by
  classical
  let d := displacement δ η v i
  let S := region p d r
  let X := p.chart.toAffineMap.comp (spaceProjection k).toLinearMap.toAffineMap
  obtain ⟨H,hH,hc⟩ := coordinate_cells hd hw (v i) p.compact i
  let W := fun R : Set (E N × ℝ) => {y : E N | ∀ h ∈ R, ⟪h.1,y⟫ ≤ h.2}
  let ok := fun R => ∃ a b : ℝ, ∀ y ∈ W R, gridCoordinate δ η (v i) (y i) = b + a * y i
  let s := {R | R ⊆ H ∧ ok R}
  have hs : s.Finite := hH.powerset.subset fun _ h => h.1
  let C := fun R => S ∩ X ⁻¹' W R
  have he : S = ⋃ R ∈ hs.toFinset, C R := by
    ext z
    constructor
    · intro hz
      obtain ⟨R,hR,hz',ho⟩ := hc (X z) ⟨_,hz.1,rfl⟩
      exact mem_iUnion₂.mpr ⟨R,hs.mem_toFinset.mpr ⟨hR,ho⟩,hz,hz'⟩
    · intro h
      obtain ⟨R,_,hR⟩ := mem_iUnion₂.mp h
      exact hR.1
  have hp : IsPolytope p.domain := by
    obtain ⟨t,ht,eq⟩ := p.full.1
    rw [eq]; exact isPolytope_convexHull ht
  have hb : Bornology.IsBounded S := by
    have hk := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed,hp.2⟩
    refine ((isCompact_Icc (a := -2*δ) (b := 2*δ) |>.prod hk).image SmoothPush.joint).isBounded.subset ?_
    intro z hz
    have ha : |d (X z)| ≤ 2*δ := by
      simpa [Real.dist_eq,d,displacement] using coordinate_displacement hd hw (hv i) (X z i)
    have h := hz.2
    change 0 ≤ r * z 0 ∧ r * z 0 ≤ r * d (X z) at h
    refine ⟨(z 0,spaceProjection k z),⟨?_,hz.1⟩,TangentialPush.split_join z⟩
    change z 0 ∈ Icc _ _
    rcases hr with rfl|rfl <;> constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  change Filled S
  rw [he]
  apply fill_finite
  intro R hR
  obtain ⟨hR',a,b,hab⟩ := hs.mem_toFinset.mp hR
  refine ⟨?_,hb.subset inter_subset_left⟩
  have hW : IsPolyhedron (W R) := by
    haveI := (hH.subset hR').to_subtype
    refine ⟨↥R,inferInstance,fun h => h.val.1,fun h => h.val.2,?_⟩
    ext x
    simp [W,rowPolyhedron]
  let t := (EuclideanSpace.proj (0 : Fin (k+1)) : E (k+1) →L[ℝ] ℝ).toLinearMap.toAffineMap
  let y := (EuclideanSpace.proj i : E N →L[ℝ] ℝ).toLinearMap.toAffineMap.comp X
  let D := AffineMap.const ℝ (E (k+1)) b + a • y - y
  have hx (z) (hz : X z ∈ W R) : d (X z) = D z := by
    change gridCoordinate δ η (v i) (X z i) - X z i = b + a * X z i - X z i
    rw [hab _ hz]
  have hpoly := inter_rows (inter_rows (pull_rows hp.1 (spaceProjection k).toLinearMap.toAffineMap)
    (inter_rows (le_rows 0 (r • t)) (le_rows (r • t) (r • D)))) (pull_rows hW X)
  convert hpoly using 1
  ext z
  change (spaceProjection k z ∈ p.domain ∧ 0 ≤ r * z 0 ∧ r * z 0 ≤ r * d (X z)) ∧ X z ∈ W R ↔
    (spaceProjection k z ∈ p.domain ∧ 0 ≤ r * z 0 ∧ r * z 0 ≤ r * D z) ∧ X z ∈ W R
  by_cases hz : X z ∈ W R <;> simp [hz,hx]


lemma push_filled {S : Set (E n)} (hs : Filled S) (b : E N) (A : E n →L[ℝ] E N) :
    ∃ C : PolyhedralChain N n, ∀ α, C.val α =
      ∫ z in S, α (b + A z) (A ∘ EuclideanSpace.basisFun (Fin n) ℝ) := by
  obtain ⟨hk,T,ht,he⟩ := hs
  let W : PolyhedralChain n n := ⟨T,poly_mono (subset_univ _) ht⟩
  let f := fun z => b + A z
  have hf : LipschitzWith ‖A‖₊ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [f] using A.lipschitzWith.dist_le_mul x y
  have hp : PiecewiseAffine f := fun _ _ =>
    ⟨∅,finite_empty,fun _ _ => ⟨∅,Subset.rfl,by simp,A,b,fun _ _ => rfl⟩⟩
  obtain ⟨P,hP,_,_⟩ := PolyhedralPush.push hf hp
  obtain ⟨χ,hχ,hc,h1⟩ := bump hk
  have sub := ((support_any W).2.2 S).mp ht
  have cut : IsPushCutoff T f χ :=
    ⟨hχ,hc,fun x hx => h1 x (sub hx),fun _ _ => (contDiff_const.add A.contDiff).contDiffAt⟩
  obtain ⟨U,hu,hi,_⟩ := exists_compact_between (normal W).1 isOpen_univ (subset_univ _)
  have ap : IsPushApproximation T f (fun _ => f) (fun _ => χ) :=
    ⟨⟨U,⟨hu,hi⟩,Metric.tendstoUniformlyOn_iff.mpr fun _ h =>
      Eventually.of_forall fun _ _ _ => by simpa using h,‖A‖,norm_nonneg _,fun _ x _ =>
        ⟨(contDiff_const.add A.contDiff).contDiffAt,
          le_of_eq (congrArg norm ((A.hasFDerivAt (x := x)).const_add b).fderiv)⟩⟩,fun _ => cut⟩
  refine ⟨P n W,fun α => ?_⟩
  have e : (P n W).val α = T (cutoffPullback f χ α) :=
    tendsto_nhds_unique (((hP n W).1 α).2 _ _ ap) tendsto_const_nhds
  rw [e,he]
  apply setIntegral_congr_fun hk.measurableSet
  intro z hz
  dsimp only
  rw [cutoffPullback_apply cut,(h1 _ hz).eq_of_nhds,one_smul,formPullback,
    show fderiv ℝ f z = A from ((A.hasFDerivAt).const_add b).fderiv]
  rfl

def liftLinear (p : Piece N k) (i : Fin N) : E (k+1) →L[ℝ] E N :=
  p.chart.linearIsometry.toContinuousLinearMap.comp (spaceProjection k) +
    (EuclideanSpace.proj (0 : Fin (k+1)) : E (k+1) →L[ℝ] ℝ).smulRight (EuclideanSpace.single i 1)

lemma lift_basis (p : Piece N k) (i : Fin N) :
    liftLinear p i ∘ EuclideanSpace.basisFun (Fin (k+1)) ℝ =
      Fin.cons (EuclideanSpace.single i 1) p.frame := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Function.comp_apply,TangentialPush.basis_time]
    simp [liftLinear,SmoothHomotopy.proj,show timeSlice 1 (0 : E k) 0 = 1 by simp [timeSlice]]
  | succ j =>
    rw [Function.comp_apply,TangentialPush.basis_space]
    simp [liftLinear,SmoothHomotopy.proj,Piece.frame,
      show ∀ y : E k, timeSlice 0 y 0 = 0 by simp [timeSlice]]

lemma lift_eval (p : Piece N k) (i : Fin N) (s : ℝ) (x : E k) :
    p.chart 0 + liftLinear p i (timeSlice s x) =
      p.chart x + s • EuclideanSpace.single i 1 := by
  have hx : p.chart x = p.chart.linearIsometry x + p.chart 0 := by
    simpa using p.chart.map_vadd (0 : E k) x
  simp only [liftLinear,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    SmoothHomotopy.proj,ContinuousLinearMap.smulRight_apply]
  change p.chart 0 + (p.chart.linearIsometry x + timeSlice s x 0 • EuclideanSpace.single i 1) = _
  rw [hx,show timeSlice s x 0 = s by simp [timeSlice]]
  abel


lemma region_slice (p : Piece N k) (d : E N → ℝ) (f : E (k+1) → ℝ)
    {x : E k} (hx : x ∈ p.domain) (t : ℝ) :
    (region p d 1).indicator f (timeSlice t x) - (region p d (-1)).indicator f (timeSlice t x) =
    (Icc 0 (d (p.chart x))).indicator (fun s => f (timeSlice s x)) t -
      (Icc (d (p.chart x)) 0).indicator (fun s => f (timeSlice s x)) t := by
  have ht : timeSlice t x 0 = t := by simp [timeSlice]
  have hp : timeSlice t x ∈ region p d 1 ↔ t ∈ Icc 0 (d (p.chart x)) := by
    simp [region,SmoothHomotopy.proj,hx,ht]
  have hn : timeSlice t x ∈ region p d (-1) ↔ t ∈ Icc (d (p.chart x)) 0 := by
    simp [region,SmoothHomotopy.proj,hx,ht,and_comm]
  simp only [indicator,hp,hn]

lemma interval_indicator (u : ℝ → ℝ) (h : Continuous u) (a : ℝ) :
    (∫ t, (Icc 0 a).indicator u t - (Icc a 0).indicator u t) = ∫ t in (0 : ℝ)..a, u t := by
  have hi (x y : ℝ) : Integrable ((Icc x y).indicator u) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (h.continuousOn.integrableOn_compact isCompact_Icc)
  rw [integral_sub (hi 0 a) (hi a 0), integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  rfl

lemma region_integral (p : Piece N k) (d : E N → ℝ)
    (hp : IsCompact (region p d 1)) (hn : IsCompact (region p d (-1)))
    (f : E (k+1) → ℝ) (hf : Continuous f) :
    (∫ z in region p d 1, f z) - (∫ z in region p d (-1), f z) =
      ∫ x in p.domain, ∫ t in (0 : ℝ)..d (p.chart x), f (timeSlice t x) := by
  let g := fun z => (region p d 1).indicator f z - (region p d (-1)).indicator f z
  have hi := (integrable_indicator_iff hp.measurableSet).mpr (hf.continuousOn.integrableOn_compact hp
    (μ := volume))
  have hj := (integrable_indicator_iff hn.measurableSet).mpr (hf.continuousOn.integrableOn_compact hn
    (μ := volume))
  have hg : Integrable g := hi.sub hj
  let J := TangentialPush.join k
  have hJ := TangentialPush.join_mp k
  have hu : Integrable (g ∘ J) ((volume : Measure ℝ).prod (volume : Measure (E k))) :=
    (hJ.integrable_comp_emb J.measurableEmbedding).mpr hg
  have md : MeasurableSet p.domain := by
    obtain ⟨s,hs,e⟩ := p.full.1
    rw [e]; exact (hs.isCompact_convexHull ℝ).measurableSet
  rw [← integral_indicator hp.measurableSet,← integral_indicator hn.measurableSet,← integral_sub hi hj]
  change (∫ z, g z) = _
  refine (hJ.integral_comp J.measurableEmbedding g).symm.trans ((integral_prod_symm _ hu).trans ?_)
  rw [← integral_indicator md]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ t : ℝ, g (timeSlice t x)) = _
  by_cases hx : x ∈ p.domain
  · rw [indicator_of_mem hx]
    let a := d (p.chart x)
    let u := fun t => f (timeSlice t x)
    have hcont : Continuous u := hf.comp (SmoothPush.joint.comp (continuous_id.prodMk continuous_const))
    have eq (t : ℝ) : g (timeSlice t x) =
        (Icc 0 a).indicator u t - (Icc a 0).indicator u t := region_slice p d f hx t
    simp_rw [eq]
    exact interval_indicator u hcont a
  · rw [indicator_of_notMem hx]
    simp [g,indicator,region,SmoothHomotopy.proj,hx]

lemma vertical_poly (hd : 0 < δ) (hw : gridWidthOK η) {v : E N}
    (hv : v ∈ gridShifts N δ) (i : Fin N) (p : Piece N k) :
    ∃ C : PolyhedralChain N ((k : ℤ)+1),
      ∀ α, C.val α = verticalPair p i (displacement δ η v i) α := by
  let d := displacement δ η v i
  have hp := filled_region hd hw hv p i 1 (.inl rfl)
  have hn := filled_region hd hw hv p i (-1) (.inr rfl)
  obtain ⟨P,hP⟩ := push_filled hp (p.chart 0) (liftLinear p i)
  obtain ⟨Q,hQ⟩ := push_filled hn (p.chart 0) (liftLinear p i)
  refine ⟨P-Q,fun α => ?_⟩
  change P.val α - Q.val α = _
  rw [hP,hQ]
  erw [lift_basis p i]
  let f := fun z => α (p.chart 0 + liftLinear p i z)
    (Fin.cons (EuclideanSpace.single i 1) p.frame)
  have hf : Continuous f :=
    (frameVector (Fin.cons (EuclideanSpace.single i 1) p.frame)).continuous.comp
      (α.continuous.comp (continuous_const.add (liftLinear p i).continuous))
  refine (region_integral p d hp.1 hn.1 f hf).trans ?_
  unfold verticalPair Piece.cell
  rw [SimplexStokes.plane]
  simp only [f,lift_eval,d]

theorem single : Spec.single := by
  intro N δ η v hd hw hv i
  refine step_of_pieces hd hw hv i (pieces_of_vertical hd hw hv ?_
    (fun _ p => vertical_poly hd hw hv i p))
  intro k p T ht α
  have e : change δ η v i = shift (EuclideanSpace.single i 1) (displacement δ η v i) := by
    funext x
    ext j
    by_cases h : j = i
    · subst j; simp [change,shift,displacement]
    · simp [change,shift,h]
  have hl : LipschitzWith _ (change δ η v i) :=
    compress_lipschitz hd hw v (fun j => j = i)
  rw [e] at ht hl
  exact vertical_formula p i hl T ht α

theorem sweep : Spec.sweep := sweep_of_single single

end A056.GridSweep
