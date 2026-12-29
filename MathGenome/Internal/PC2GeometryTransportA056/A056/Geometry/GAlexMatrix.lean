import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAlexMatrix
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanMultilinear
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacetConnected
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_05
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Module MeasureTheory
open scoped RealInnerProductSpace Pointwise Classical
universe u
namespace A056.Geometry.GAlexMatrix
open FanVolume
open private shift_poly from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacetConnected
open private normals_inj full_dir from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
open private facetIndex from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanPerturb
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : ConvexBody V}

private lemma fanShift (S : Set V) (b : V) : normalFan S ⊆ normalFan (b +ᵥ S) := by
  rintro D ⟨x,hx,hD⟩
  refine ⟨b+x,⟨⟨x,hx.1,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ⟨s,t,hs,ht,hst,e⟩
    change s • (b+p) + t • (b+q) = b+x at e
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul] at e
    have he := hx.2 hp hq ⟨s,t,hs,ht,hst,add_left_cancel e⟩
    simp [he]
  · suffices normalCone (b +ᵥ S) (b+x) = normalCone S x by rwa [this]
    ext w
    constructor
    · intro h y hy
      have a : ⟪w,(b+y)-(b+x)⟫ ≤ 0 := h _ ⟨y,hy,rfl⟩
      simpa using a
    · rintro h _ ⟨y,hy,rfl⟩
      change ⟪w,(b+y)-(b+x)⟫ ≤ 0
      simpa using h y hy

theorem center : GAlexMatrixSpec.center.{u} := by
  intro V _ _ _ K C hc
  obtain ⟨c,hc'⟩ := hc.1.2
  let S := -c +ᵥ (C : Set V)
  have h0 : (0:V) ∈ interior S := by
    unfold S
    rw [interior_vadd]
    exact ⟨c,hc',neg_add_cancel _⟩
  let H : ConvexBody V := ⟨S,C.convex.vadd _,
    C.isCompact.image (continuous_const.add continuous_id),0,interior_subset h0⟩
  refine ⟨H,⟨⟨shift_poly _ hc.1.1,0,h0⟩,Eq.trans hc.2 ?_⟩,⟨-c,?_⟩,h0,?_⟩
  · exact Subset.antisymm (fanShift _ _) (by
      have h := fanShift S c
      rw [show c +ᵥ S = (C : Set V) from vadd_neg_vadd _ _] at h
      exact h)
  · change (fun x => -c + x) '' (C : Set V) = _
    simp only [add_comm (-c)]
  · intro i
    obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hz : r • i.val ∈ H := hi (by simp [Metric.mem_closedBall,norm_smul,i.property.1,abs_of_pos hr])
    exact lt_of_eq_of_lt (by simp : (0:ℝ) = 0) ((show 0 < ⟪r • i.val,i.val⟫ by
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,i.property.1]; simpa using hr).trans_le
        (Ridge.bound hz _))

variable [MeasurableSpace V] [BorelSpace V] {n m : ℕ}

lemma positive (hd : finrank ℝ V = n) (hn : 0 < n) {B : Form K n} (hb : Agrees K B)
    {x : Fin n → Coord K} (hx : ∀ j, x j ∈ actualSupportVectors K) : 0 < B x := by
  have : NeZero n := ⟨hn.ne'⟩
  choose P hp using fun j => (hx j).2
  rw [show x = supportCoordinates K ∘ P from funext fun j => (hp j).2.2,hb P (fun j => ⟨(hp j).1,(hp j).2.1⟩)]
  choose H hH ht h0 _ using fun j => center K (P j) ⟨(hp j).1,(hp j).2.1⟩
  choose b eb using ht
  rw [← mixedVolume_translate hd P H b eb]
  choose r hr hi using fun j => Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp (h0 j))
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  let Q : ConvexBody V := ⟨Metric.closedBall 0 (r k),convex_closedBall _ _,isCompact_closedBall _ _,
    0,Metric.mem_closedBall_self (hr k).le⟩
  apply lt_of_lt_of_le _ (mixedVolume_mono hd (fun _ => Q) H
    (fun j => (Metric.closedBall_subset_closedBall (hk j (Finset.mem_univ _))).trans (hi j)))
  rw [mixedVolume_diagonal hd,Measure.real_def]
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 (hr k)).ne'
    Q.isCompact.measure_lt_top.ne

private lemma mapped {i : unitFacetNormals K} (D : Facet K m i)
    {x : Coord K} (hx : x ∈ actualSupportVectors K) : D.T x ∈ actualSupportVectors D.F := by
  obtain ⟨_,P,hp,hf,rfl⟩ := hx
  obtain ⟨G,_,hg,e⟩ := D.maps P ⟨hp,hf⟩
  exact ⟨D.simple.1,G,hg.1,hg.2,e⟩

omit [MeasurableSpace V] [BorelSpace V] in
private lemma planeRank {i : unitFacetNormals K} (hd : finrank ℝ V = m+1) :
    finrank ℝ (Plane i) = m := Nat.add_right_cancel ((Ridge.rank i.property.1).trans hd)

private lemma covers (hk : IsSimplePolytope (K : Set V)) {i : unitFacetNormals K}
    (D : Facet K m i) (w : unitFacetNormals D.F) :
    ∃ j, RidgeAdjacent K i j ∧
      Ridge.liftF K i.val '' supportFace D.F w.val = supportFace K i.val ∩ supportFace K j.val := by
  obtain ⟨ι,_,a,b,e,hr,_,hu⟩ := GFanPerturb.unitPresentation hk.1
  obtain ⟨f,_,ef,eb⟩ := facetIndex e hr hu
  let A := fun k => (ℝ ∙ i.val)ᗮ.orthogonalProjectionOnto (a k)
  let d := fun k => b k - ⟪a k,bodySupport K i.val • i.val⟫
  have eq : (D.F : Set (Plane i)) = rowPolyhedron A d := by
    rw [D.face]
    ext z
    rw [show z ∈ translatedFace K i.val i.property.1 ↔ Ridge.liftF K i.val z ∈ (K : Set V) from
      Ridge.mem.trans ⟨fun h => h.1,fun h => ⟨h,Ridge.plane K i.property.1 z⟩⟩,e]
    change (∀ k, ⟪a k,z.val + bodySupport K i.val • i.val⟫ ≤ b k) ↔ ∀ k, ⟪A k,z⟫ ≤ d k
    apply forall_congr'
    intro k
    unfold A d
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,le_sub_iff_add_le,inner_add_right]
  obtain ⟨S,hS⟩ := delete_redundant_rows (a := A) (b := d) (P := (D.F : Set (Plane i)))
    (fun z => ⟨fun hz => ⟨subset_affineSpan ℝ _ hz,eq ▸ hz⟩,fun hz => eq.symm ▸ hz.2⟩)
  obtain ⟨k,_,he⟩ := (facet_bijection D.simple.1.1.1 D.F.nonempty hS).2.2 w.property.2
  have iffrow (z : Plane i) (hz : z ∈ D.F) :
      z ∈ supportFace D.F w.val ↔ Ridge.liftF K i.val z ∈ supportFace K (f k.val).val := by
    have hz' : z ∈ translatedFace K i.val i.property.1 := D.face ▸ hz
    rw [← he,ef]
    change (z ∈ D.F ∧ ⟪A k.val,z⟫ = d k.val) ↔
      (Ridge.liftF K i.val z ∈ K ∧ ⟪Ridge.liftF K i.val z,a k.val⟫ = bodySupport K (a k.val))
    rw [and_iff_right hz,and_iff_right (Ridge.mem.mp hz').1,real_inner_comm _ (Ridge.liftF K i.val z),eb]
    unfold A d
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,eq_sub_iff_add_eq,← inner_add_right]
    rfl
  have ei : Ridge.liftF K i.val '' supportFace D.F w.val =
      supportFace K i.val ∩ supportFace K (f k.val).val := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨Ridge.mem.mp (D.face.subset hz.1),(iffrow z hz.1).mp hz⟩
    · rintro ⟨hy,hy'⟩
      rw [← Ridge.image K i.property.1,← D.face] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      exact ⟨z,(iffrow z hz).mpr hy',rfl⟩
  refine ⟨f k.val,?_,ei⟩
  simp only [RidgeAdjacent]
  rw [← ei,Set.image_nonempty,Ridge.dim_image]
  refine ⟨w.property.2.2.1,?_⟩
  have h := w.property.2.2.2.2
  rw [Ridge.fullDim D.simple.1] at h
  exact congrArg Nat.succ h |>.trans (Ridge.rank i.property.1)

private lemma coordinate (hk : IsSimplePolytope (K : Set V)) (hn : 2 ≤ finrank ℝ V)
    {i j : unitFacetNormals K} (D : Facet K m i) (hj : RidgeAdjacent K i j) :
    ∃ w : unitFacetNormals D.F,
      Ridge.liftF K i.val '' supportFace D.F w.val = supportFace K i.val ∩ supportFace K j.val ∧
      ∃ d : ℝ, 0 < d ∧ ∀ x : Coord K, x i = 0 → D.T x w = x j / d := by
  obtain ⟨T,hT⟩ := ridge_coordinates K hn hk i
  let k : {j // RidgeAdjacent K i j} := ⟨j,hj⟩
  obtain ⟨hp,et,w,_,hw,hw'⟩ := hT k
  obtain ⟨hmax,hfac,hl⟩ := hw' K hk.1 rfl
  rw [← D.face] at hmax hfac hl
  have es : bodySupport D.F w = T (supportCoordinates K K) k := hmax.csSup_eq
  have hfw : IsFacet (D.F : Set (Plane i)) (supportFace D.F w) := by
    unfold supportFace
    rwa [es]
  let W : unitFacetNormals D.F := ⟨w,hw,hfw⟩
  refine ⟨W,?_,_,Real.sqrt_pos.mpr hp,?_⟩
  · change Ridge.liftF K i.val '' supportFace D.F w = _
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨Ridge.mem.mp (D.face.subset hz.1),(hl z hz.1).mp (hz.2.trans es)⟩
    · rintro ⟨hy,hy'⟩
      rw [← Ridge.image K i.property.1,← D.face] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      exact ⟨z,⟨hz,((hl z hz).mpr hy').trans es.symm⟩,rfl⟩
  · have ev (L) (ha : Actual K L) :
        D.T (supportCoordinates K L) W = T (supportCoordinates K L) k := by
      obtain ⟨G,eg,_,et'⟩ := D.maps L ha
      rw [et']
      have hm := (hw' L ha.1 ha.2).1
      rw [← eg] at hm
      exact hm.csSup_eq
    intro x hx
    have ex : D.T x W = T x k := by
      obtain ⟨P,Q,hp',hq',rfl⟩ := decompose hk x
      rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,ev P hp',ev Q hq']
    rw [ex,et,hx,mul_zero,sub_zero]

private lemma pattern (hk : IsSimplePolytope (K : Set V)) (hn : 2 ≤ finrank ℝ V)
    {i j : unitFacetNormals K} (D : Facet K m i) (hne : i ≠ j) :
    let t := D.T (Pi.single j 1)
    (∀ w, 0 ≤ t w) ∧ ((∃ w, 0 < t w) ↔ RidgeAdjacent K i j) := by
  let x : Coord K := Pi.single j 1
  have hx : x i = 0 := Pi.single_eq_of_ne hne _
  have aux (w : unitFacetNormals D.F) :
      ∃ k, RidgeAdjacent K i k ∧ ∃ d : ℝ, 0 < d ∧ D.T x w = x k / d := by
    obtain ⟨k,hk',ek⟩ := covers hk D w
    obtain ⟨v,ev,d,hd,he⟩ := coordinate hk hn D hk'
    have e : w = v := Subtype.ext (normals_inj (full_dir D.simple.1.2) w.property v.property
      (Set.image_injective.mpr (Ridge.inj K i.val) (ek.trans ev.symm)))
    exact ⟨k,hk',d,hd,e.symm ▸ he x hx⟩
  change (∀ w, 0 ≤ D.T x w) ∧ ((∃ w, 0 < D.T x w) ↔ _)
  refine ⟨fun w => ?_,?_,?_⟩
  · obtain ⟨k,_,d,hd,e⟩ := aux w
    rw [e]
    exact div_nonneg (by simp [x,Pi.single_apply]; split <;> norm_num) hd.le
  · rintro ⟨w,hw⟩
    obtain ⟨k,hk',d,hd,e⟩ := aux w
    by_cases h : k = j
    · exact h ▸ hk'
    rw [e,show x k = 0 from Pi.single_eq_of_ne h _,zero_div] at hw
    exact absurd hw (lt_irrefl _)
  · intro hj
    obtain ⟨w,_,d,hd,e⟩ := coordinate hk hn D hj
    exact ⟨w,by rw [e x hx]; simpa [x] using one_div_pos.mpr hd⟩

private lemma firstSlot (hd : finrank ℝ V = m+2) (hk : IsSimplePolytope (K : Set V))
    {B : Form K (m+2)} (hb : Agrees K B) (x : Coord K) (hx : ∀ i, 0 ≤ x i)
    (y : Fin (m+1) → Coord K) (hy : ∀ j, y j ∈ actualSupportVectors K) :
    0 ≤ B (Fin.cons x y) ∧ (0 < B (Fin.cons x y) ↔ ∃ i, 0 < x i) := by
  obtain ⟨D,e⟩ := faces hd (by omega) K hk B hb
  let : Fintype (unitFacetNormals K) := (facetNormals_finite hk.1.1 (full_dir hk.1.2)).fintype
  let r := fun i => (D i).B (fun j => (D i).T (y j))
  have hr (i) : 0 < r i :=
    positive (planeRank (i := i) hd) (by omega) (D i).agrees (fun j => mapped (D i) (hy j))
  have hs (i) (_ : i ∈ Finset.univ) : 0 ≤ x i * r i := mul_nonneg (hx i) (hr i).le
  have hp : 0 < ((m+2 : ℕ) : ℝ) := by positivity
  rw [← mul_nonneg_iff_of_pos_left hp,← mul_pos_iff_of_pos_left hp,e,finsum_eq_sum_of_fintype]
  refine ⟨Finset.sum_nonneg hs,?_⟩
  rw [Finset.sum_pos_iff_of_nonneg hs]
  simp only [Finset.mem_univ,true_and,mul_pos_iff_of_pos_right (hr _)]

private lemma mapCons {i : unitFacetNormals K} (D : Facet K (m+1) i)
    (x : Coord K) (c : Fin m → Coord K) :
    (fun j => D.T ((Fin.cons x c : Fin (m+1) → Coord K) j)) =
      (Fin.cons (D.T x) (fun j => D.T (c j)) : Fin (m+1) → Coord D.F) := by
  funext j
  cases j using Fin.cases <;> simp

omit [MeasurableSpace V] [BorelSpace V] in
private lemma swapFirst {B : Form K (m+2)} (hs : Symm B)
    (x y : Coord K) (c : Fin m → Coord K) :
    B (Fin.cons y (Fin.cons x c)) = B (Fin.cons x (Fin.cons y c)) := by
  rw [← hs (Fin.cons x (Fin.cons y c)) (Equiv.swap 0 (Fin.succ 0))]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ k =>
    cases k using Fin.cases with
    | zero => simp
    | succ l => simp only [Function.comp_apply, Equiv.swap_apply_def,Fin.succ_ne_zero,Fin.succ_inj,ite_false,Fin.cons_succ]

omit [MeasurableSpace V] [BorelSpace V] in
private lemma consActual {x : Coord K} (hx : x ∈ actualSupportVectors K)
    {y : Fin m → Coord K} (hy : ∀ j, y j ∈ actualSupportVectors K) :
    ∀ j, (Fin.cons x y : Fin (m+1) → Coord K) j ∈ actualSupportVectors K := by
  intro j
  cases j using Fin.cases with
  | zero => simpa using hx
  | succ k => simpa using hy k

set_option maxHeartbeats 800000 in
theorem matrix : GAlexMatrixSpec.matrix.{u} := by
  intro V _ _ _ _ _ m hd K hk B hb H C hH hh hC
  obtain ⟨D,e⟩ := faces hd (by omega) K hk B hb
  refine ⟨D,e,?_⟩
  intro h c b f w p dot
  have hc : ∀ j, c j ∈ actualSupportVectors K :=
    consActual (x := h) (y := supportCoordinates K ∘ C) ⟨hk.1,H,hH.1,hH.2,rfl⟩
      (fun j => ⟨hk.1,C j,(hC j).1,(hC j).2,rfl⟩)
  have hw (i) : 0 < w i := by
    apply positive (planeRank (i := i) hd) (by omega) (D i).agrees
    intro j
    exact mapped (D i) (consActual (x := h) ⟨hk.1,H,hH.1,hH.2,rfl⟩ hc j)
  have hn : 0 < ((m+3 : ℕ) : ℝ) := by positivity
  have hfin : (unitFacetNormals K).Finite := facetNormals_finite hk.1.1 (full_dir hk.1.2)
  obtain ⟨hne,hconn⟩ := facet_connected K (by omega) hk.1
  refine ⟨hw,fun i => div_pos (hw i) (mul_pos hn (hh i)),hfin,hne,hconn,
    fun y hy => positive hd (by omega) hb (consActual hy (consActual hy hc)),?_⟩
  let A : Coord K →ₗ[ℝ] Coord K :=
    { toFun := fun x i => h i * f i x / w i
      map_add' := by
        intro x y
        funext i
        simp only [f,mapCons,← MultilinearMap.curryLeft_apply,map_add,Pi.add_apply]
        simp
        <;> ring
      map_smul' := by
        intro r x
        funext i
        simp only [f,mapCons,← MultilinearMap.curryLeft_apply,map_smul,Pi.smul_apply,RingHom.id_apply]
        simp
        <;> ring }
  have ha (x i) : A x i = h i * f i x / w i := rfl
  let : Fintype (unitFacetNormals K) := hfin.fintype
  have rep (x y) : b x y = dot x (A y) := by
    apply mul_left_cancel₀ hn.ne'
    unfold b dot
    rw [e,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change x i * f i y = _ * (p i * x i * A y i)
    rw [ha]
    unfold p
    have hi : 0 < h i := hh i
    have wi := hw i
    field_simp
  refine ⟨A,ha,?_,rep,?_,?_⟩
  · funext i
    rw [ha]
    exact mul_div_cancel_right₀ _ (hw i).ne'
  · intro x y
    calc
      dot (A x) y = dot y (A x) := by
        unfold dot
        apply congrArg finsum
        funext i
        ring
      _ = b y x := (rep y x).symm
      _ = b x y := swapFirst (symmetric hd hk hb) x y c
      _ = _ := rep x y
  · intro i j hij
    obtain ⟨hnn,hpos⟩ := pattern hk (by omega) (D i) hij
    have r := firstSlot (planeRank (i := i) hd) (D i).simple (D i).agrees _ hnn
      (fun k => (D i).T (c k)) (fun k => mapped (D i) (hc k))
    have hi : 0 < h i := hh i
    rw [ha,le_div_iff₀ (hw i),zero_mul,div_pos_iff_of_pos_right (hw i),
      mul_nonneg_iff_of_pos_left hi,mul_pos_iff_of_pos_left hi]
    unfold f
    rw [mapCons]
    exact ⟨r.1,r.2.trans hpos⟩

end A056.Geometry.GAlexMatrix
