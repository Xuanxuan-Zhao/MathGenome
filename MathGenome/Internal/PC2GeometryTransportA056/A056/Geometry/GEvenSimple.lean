import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEvenSimple
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPrisms
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSmoothSymmetric
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GZonoidDifference
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GTriangulateComplex
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Combination
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.GEvenSimple
open GCylinders
variable {n : ℕ} {φ : Set (E n) → ℝ} {K : Set (E n)}

theorem symmetric (hn : 2 ≤ n) (hv : IsContinuousInvariantValuation φ)
    (hz : GPrisms.conclusion φ) (B : ConvexBody (E n)) (hb : -(B : Set (E n)) = B) :
    φ B = 0 := by
  obtain ⟨L,hl,h⟩ := smooth_symmetric_approximation hn B hb
  have z (i : ℕ) : φ (L i) = 0 := by
    obtain ⟨g,P,M,_,_,_,hp,hm,eq⟩ := zonoidDifference hn (L i) (h i).1 (by
      intro u
      refine ⟨bodySupport (L i),{0}ᶜ,isClosed_singleton.isOpen_compl,?_,(h i).2,fun _ _ => rfl⟩
      have hu : ‖u.val‖ = 1 := by simpa using u.property
      exact show u.val ≠ 0 from fun e => by simp [e] at hu)
    rw [← hz.2.2.1 _ (L i).isCompact (L i).convex M hm.1, ← ConvexBody.coe_add,eq]
    exact hz.2.2.2 P hp.1
  exact tendsto_nhds_unique (hv.2.1.continuousAt.tendsto.comp hl)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (z i).symm))

private theorem point_test (B : ConvexBody (E n)) (x : E n) :
    x ∈ B ↔ ∀ u : E n, ‖u‖ = 1 → ⟪x,u⟫ ≤ bodySupport B u := by
  let A : ConvexBody (E n) := ⟨{x},convex_singleton _,isCompact_singleton,singleton_nonempty _⟩
  refine ⟨fun h u _ => inner_le_bodySupport (K := B) h u,fun h => ?_⟩
  have le : A ≤ B := by
    apply (body_le_iff_unit_support A B).mpr
    intro u hu
    obtain ⟨y,hy,e⟩ := (support_max A u).1
    obtain rfl : y = x := hy
    exact e ▸ h u hu
  exact le (show x ∈ A from rfl)

private theorem stable_mem (B : ConvexBody (E n)) (x : E n)
    (hx : x ∉ frontier (B : Set (E n))) :
    ∀ᶠ L in 𝓝 B, x ∈ L ↔ x ∈ B := by
  by_cases h : x ∈ B
  · obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (mem_interior_iff_mem_nhds.mp (show x ∈ interior (B : Set (E n)) from
        by_contra fun hn => hx ⟨subset_closure h,hn⟩))
    filter_upwards [Metric.ball_mem_nhds B hr] with L hl
    refine iff_of_true ((point_test L x).mpr ?_) h
    intro u hu
    have hxu : x + r • u ∈ B := hs (by
      rw [Metric.mem_closedBall, dist_eq_norm,add_sub_cancel_left,norm_smul,hu,
        Real.norm_of_nonneg hr.le,mul_one])
    have a := inner_le_bodySupport (K := B) hxu u
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu] at a
    have b := (abs_le.mp ((dist_le_iff_support L B r hr.le).mp
      (Metric.mem_ball.mp hl).le u hu)).1
    linarith
  · rw [point_test] at h
    push Not at h
    obtain ⟨u,hu,lt⟩ := h
    let r := (⟪x,u⟫ - bodySupport B u)/2
    have hr : 0 < r := by unfold r; linarith
    filter_upwards [Metric.ball_mem_nhds B hr] with L hl
    have b := (abs_le.mp ((dist_le_iff_support L B r hr.le).mp
      (Metric.mem_ball.mp hl).le u hu)).2
    unfold r at b
    exact iff_of_false (fun e => by linarith [inner_le_bodySupport (K := L) e u])
      (fun e => lt.not_ge (inner_le_bodySupport (K := B) e u))

theorem vol_cont : IsHausdorffContinuous (fun K : Set (E n) => volume.real K) := by
  rw [IsHausdorffContinuous,continuous_iff_continuousAt]
  intro B
  let f := fun L : ConvexBody (E n) => (L : Set (E n)).indicator (fun _ => (1 : ℝ))
  let A := B + (1 : ℝ) • unitBody (E n)
  have eq (L : ConvexBody (E n)) : (∫ x, f L x) = volume.real (L : Set (E n)) := by
    simp [f,integral_indicator L.isClosed.measurableSet]
  simp_rw [← eq]
  apply tendsto_integral_filter_of_dominated_convergence (f A)
  · exact Eventually.of_forall fun L => stronglyMeasurable_const.aestronglyMeasurable.indicator
      L.isClosed.measurableSet
  · filter_upwards [Metric.ball_mem_nhds B zero_lt_one] with L hl
    have le : L ≤ A := ((dist_le_iff_parallel L B 1 zero_le_one).mp
      (Metric.mem_ball.mp hl).le).1
    exact ae_of_all _ fun x => by
      by_cases h : x ∈ L
      · simp [f, show x ∈ (L : Set (E n)) from h,show x ∈ (A : Set (E n)) from le h]
      · simp [f,show x ∉ (L : Set (E n)) from h,indicator_nonneg (fun _ _ => zero_le_one)]
  · exact (integrableOn_const A.isCompact.measure_lt_top.ne).integrable_indicator
      A.isClosed.measurableSet
  · have ae : ∀ᵐ x ∂(volume : Measure (E n)), x ∉ frontier (B : Set (E n)) :=
      ae_iff.mpr (by simpa using B.convex.addHaar_frontier volume)
    filter_upwards [ae] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [stable_mem B x hx] with L hl
    change x ∈ (L : Set (E n)) ↔ x ∈ (B : Set (E n)) at hl
    by_cases h : x ∈ (B : Set (E n))
    · exact (indicator_of_mem h _).trans (indicator_of_mem (hl.mpr h) (fun _ => (1 : ℝ))).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt hl.mp h) _).symm

theorem normalize (hv : IsContinuousInvariantValuation φ) (hs : IsSimpleValuation φ)
    (he : IsEvenValuation φ) :
    let ψ := fun K => φ K - φ (cube n) * volume.real K
    IsContinuousInvariantValuation ψ ∧ IsSimpleValuation ψ ∧ IsEvenValuation ψ ∧
      ψ (cube n) = 0 := by
  intro ψ
  have val : IsConvexValuation ψ := by
    refine ⟨by simp [ψ,hv.1.1],?_⟩
    intro K L hk ck hl cl cu
    have a := measureReal_union_add_inter (μ := volume) (s := K) hl.measurableSet
      hk.measure_lt_top.ne hl.measure_lt_top.ne
    unfold ψ
    linear_combination hv.1.2 K L hk ck hl cl cu - φ (cube n) * a
  refine ⟨⟨val,hv.2.1.sub (continuous_const.mul vol_cont),?_,?_⟩,⟨val,?_⟩,⟨val,?_⟩,?_⟩
  · intro K hk ck a
    have eq : (fun x => a + x) '' K = (fun x => -a + x) ⁻¹' K := by
      ext x
      rw [GPrisms.shifted]
      simp [sub_eq_add_neg,add_comm]
    unfold ψ
    rw [hv.2.2.1 K hk ck,eq,measureReal_def,measure_preimage_add]; rfl
  · intro K hk ck g
    have eq : volume (g.val '' K) = volume K := by
      rw [← g.val.measurePreserving.measure_preimage_emb g.val.toHomeomorph.measurableEmbedding
        (g.val '' K),preimage_image_eq _ g.val.injective]
    simp only [ψ,hv.2.2.2 K hk ck,measureReal_def,eq]
  · intro K hk ck hd
    have ne : affineSpan ℝ K ≠ ⊤ := by
      intro e
      rw [affineDim,e,AffineSubspace.direction_top,finrank_top] at hd
      simp [E] at hd
    have z := measure_mono_null (subset_affineSpan ℝ K) (Measure.addHaar_affineSubspace volume _ ne)
    simp [ψ,hs.2 K hk ck hd,measureReal_def,z]
  · intro K hk ck
    have eq : volume (-K) = volume K :=
      (LinearIsometryEquiv.neg ℝ : O n).measurePreserving.measure_preimage_emb
        (LinearIsometryEquiv.neg ℝ : O n).toHomeomorph.measurableEmbedding K
    simp only [ψ,he.2 K hk ck,measureReal_def,eq]
  · simp [ψ,measureReal_def,cube_volume]

theorem central (hn : 2 ≤ n) (hv : IsContinuousInvariantValuation φ)
    (hz : GPrisms.conclusion φ) (hk : IsCompact K) (hc : Convex ℝ K)
    (a : E n) (ha : ∀ x ∈ K, a - x ∈ K) : φ K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact hv.1.1
  let b := (-1/2 : ℝ) • a
  let B : ConvexBody (E n) := ⟨(fun x => b+x) '' K,hc.translate b,
    hk.image (continuous_const.add continuous_id),hne.image _⟩
  rw [← hv.2.2.1 K hk hc b]
  apply symmetric hn hv hz B
  have aux : ∀ x ∈ B, -x ∈ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,ha x hx,by dsimp [b]; module⟩
  ext x
  exact ⟨fun h => neg_neg x ▸ aux (-x) h,aux x⟩

open private cut vanishes from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDissection
open InnerProductSpace

private theorem split_affine (hs : IsSimpleValuation φ) (hk : IsCompact K) (hc : Convex ℝ K)
    (f : E n →ᵃ[ℝ] ℝ) (hf : Function.Surjective f) (t : ℝ) :
    φ K = φ (K ∩ {x | f x ≤ t}) + φ (K ∩ {x | t ≤ f x}) := by
  let u := (toDual ℝ (E n)).symm f.linear.toContinuousLinearMap
  have eq (x : E n) : ⟪u,x⟫ = f x - f 0 := by
    unfold u
    rw [toDual_symm_apply]
    simpa using f.linear_apply_vsub x 0
  have ne : u ≠ 0 := by
    obtain ⟨x,hx⟩ := hf (f 0 + 1)
    intro h
    have a := eq x
    rw [h,inner_zero_left,hx] at a
    linarith
  simpa only [eq,sub_le_sub_iff_right] using cut hs hk hc ne (t - f 0)


/- Take the hull of the vertices and their reflections. In all coordinates other
than i the reflection sends t to 1 - t. Thus the cap where coordinate i is
nonnegative is exactly the simplex. The opposite cap ends at 2 - n. -/
set_option maxHeartbeats 800000 in
theorem basis_zero (hn : 2 ≤ n) (hv : IsContinuousInvariantValuation φ)
    (hs : IsSimpleValuation φ) (he : IsEvenValuation φ) (hz : GPrisms.conclusion φ)
    {ι : Type} [Fintype ι] (b : AffineBasis ι ℝ (E n)) (i : ι) :
    φ (convexHull ℝ (range b)) = 0 := by
  classical
  have card : Fintype.card ι = n+1 := by simpa [E] using b.card_eq_finrank_add_one
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let a := (∑ j, (b j - b i)) + b i + b i
  let R : E n →ᵃ[ℝ] E n := AffineMap.const ℝ _ a - AffineMap.id ℝ _
  have rr (x) : R (R x) = x := sub_sub_cancel a x
  have coord (j : ι) (x : E n) :
      b.coord j (R x) = 1 + (1 - (n : ℝ)) * b.coord j (b i) - b.coord j x := by
    have e : R x = ((∑ k, (b k -ᵥ b i)) + (b i -ᵥ x)) +ᵥ b i := by
      change a - x = (∑ k, (b k - b i)) + (b i - x) + b i
      unfold a
      abel
    rw [e,AffineMap.map_vadd,map_add,map_sum]
    simp only [AffineMap.linear_apply_vsub]
    simp only [vadd_eq_add,vsub_eq_sub,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have sum : ∑ k, b.coord j (b k) = 1 := by simp [b.coord_apply]
    rw [sum]
    ring
  let P := convexHull ℝ (range b ∪ R '' range b)
  let S := convexHull ℝ (range b)
  let f := b.coord i
  let d := 2 - (n : ℝ)
  have hd : d ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hn)
  have rf (x) : f (R x) = d - f x := by
    unfold f d
    rw [coord,b.coord_apply_eq]
    ring
  have kp : IsCompact P := ((finite_range b).union ((finite_range b).image R)).isCompact_convexHull ℝ
  have cp : Convex ℝ P := convex_convexHull _ _
  have rp (x) (hx : x ∈ P) : R x ∈ P := by
    have h : R '' P ⊆ P := by
      unfold P
      rw [R.image_convexHull]
      apply convexHull_mono
      rintro _ ⟨y,hy,rfl⟩
      rcases hy with h|⟨z,hz',rfl⟩
      · exact .inr (mem_image_of_mem R h)
      · rw [rr]; exact .inl hz'
    exact h (mem_image_of_mem _ hx)
  have lower : P ∩ {x | 0 ≤ f x} = S := by
    refine Subset.antisymm ?_ (subset_inter (convexHull_mono subset_union_left) ?_)
    · rintro x ⟨hx,hf⟩
      rw [show S = _ from b.convexHull_eq_nonneg_coord]
      intro j
      by_cases e : j = i
      · subst j; exact hf
      have sub : P ⊆ b.coord j ⁻¹' Ici 0 := by
        refine convexHull_min ?_ ((convex_Ici _).affine_preimage _)
        rintro _ (⟨k,rfl⟩|⟨_,⟨k,rfl⟩,rfl⟩)
        · simp [b.coord_apply]; split <;> norm_num
        · simp [coord,b.coord_apply,e]; split <;> norm_num
      exact sub hx
    · intro x hx
      rw [show S = _ from b.convexHull_eq_nonneg_coord] at hx
      exact hx i
  let T := P ∩ {x | f x ≤ 0}
  have upper : T ∩ {x | f x ≤ d} = (fun y => a + y) '' (-S) := by
    ext x
    rw [GPrisms.shifted,Set.mem_neg,neg_sub,← lower]
    change (x ∈ P ∧ f x ≤ 0) ∧ f x ≤ d ↔ R x ∈ P ∧ 0 ≤ f (R x)
    rw [rf]
    exact ⟨fun h => ⟨rp x h.1.1,sub_nonneg.mpr h.2⟩, fun h =>
      ⟨⟨rr x ▸ rp _ h.1,(sub_nonneg.mp h.2).trans hd⟩,sub_nonneg.mp h.2⟩⟩
  have kt : IsCompact T := kp.inter_right (isClosed_le f.continuous_of_finiteDimensional continuous_const)
  have ct : Convex ℝ T := cp.inter ((convex_Iic _).affine_preimage f)
  have mid : φ (T ∩ {x | d ≤ f x}) = 0 := by
    apply central hn hv hz (kt.inter_right (isClosed_le continuous_const f.continuous_of_finiteDimensional))
      (ct.inter ((convex_Ici _).affine_preimage f)) a
    rintro x ⟨⟨hx,h0⟩,hdx⟩
    change (R x ∈ P ∧ f (R x) ≤ 0) ∧ d ≤ f (R x)
    rw [rf]
    exact ⟨⟨rp x hx,sub_nonpos.mpr hdx⟩,by change f x ≤ 0 at h0; linarith⟩
  have ks : IsCompact S := (finite_range b).isCompact_convexHull ℝ
  have cs : Convex ℝ S := convex_convexHull _ _
  have z := central hn hv hz kp cp a rp
  rw [split_affine hs kp cp f (b.surjective_coord i) 0,lower,
    split_affine hs kt ct f (b.surjective_coord i) d,upper,mid,
    hv.2.2.1 _ ks.neg cs.neg,he.2 _ ks cs] at z
  change φ S = 0
  linarith

theorem triangulation (hp : IsPolytope K) (hne : K.Nonempty) :
    ∃ D, IsTriangulation D K := by
  classical
  let C := {F | IsFace K F ∧ F.Nonempty}
  have self : K ∈ C := ⟨⟨hp.1.convex,IsExtreme.rfl⟩,hne⟩
  have hc : IsPolytopeComplex C := by
    refine ⟨?_,fun F h => ⟨⟨face_polyhedral hp.1 h.1,hp.2.subset h.1.2.subset⟩,h.2⟩,
      fun P h F hf ne => ⟨face_trans h.1 hf,ne⟩,?_⟩
    · apply ((finite_vertices hp.1).powerset.image (convexHull ℝ)).subset
      intro F h
      refine ⟨K.extremePoints ℝ ∩ F,inter_subset_left,?_⟩
      have hf := h.1
      rw [polytope_eq_convexHull_vertices hp hne] at hf
      exact (Pulling.face_hull (finite_vertices hp.1) hf).symm
    · intro P h Q k
      have m : IsFace K (P ∩ Q) := ⟨h.1.1.inter k.1.1,h.1.2.inter k.1.2⟩
      exact .inr ⟨face_nested h.1 m inter_subset_left,face_nested k.1 m inter_subset_right⟩
  have order (α : Type) : ∃ r : α → α → Prop, (∀ x y, r x y ∨ r y x) ∧
      (∀ x y, r x y → r y x → x = y) ∧ ∀ x y z, r x y → r y z → r x z := by
    let : LinearOrder α := linearOrderOfSTO WellOrderingRel
    exact ⟨(· ≤ ·),le_total,fun _ _ => le_antisymm,fun _ _ _ => le_trans⟩
  obtain ⟨r,t,u,v⟩ := order (E n)
  obtain ⟨D,_,_,_,h⟩ := Pulling.triangulate r hc
    ⟨fun x _ y _ => t x y, fun x _ y _ => u x y, fun x _ y _ z _ => v x y z⟩
  exact ⟨_,(h K self).1⟩

theorem poly_zero (hn : 2 ≤ n) (hv : IsContinuousInvariantValuation φ)
    (hs : IsSimpleValuation φ) (he : IsEvenValuation φ) (hz : GPrisms.conclusion φ)
    (hp : IsPolytope K) (hne : K.Nonempty) : φ K = 0 := by
  classical
  obtain ⟨D,hc,ht,eq⟩ := triangulation hp hne
  let := hc.1.fintype
  have disj : Pairwise (fun i j : D => Disjoint (interior i.val) (interior j.val)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hx : x ∈ i.val ∩ j.val := ⟨interior_subset hi,interior_subset hj⟩
    rcases hc.2.2.2 _ i.property _ j.property with h|⟨h,k⟩
    · exact (show (i.val ∩ j.val).Nonempty from ⟨x,hx⟩).ne_empty h
    have sub (P Q : Set (E n)) (p : P ∈ D) (f : IsFace P Q) (hi : x ∈ interior P)
        (e : x ∈ Q) : P ⊆ Q :=
      IsFace.subset_of_intrinsicInterior_mem ⟨(hc.2.1 _ p).1.1.convex,IsExtreme.rfl⟩ f
        (interior_subset_intrinsicInterior hi) e
    exact hij (Subtype.ext (Subset.antisymm
      ((sub _ _ i.property h hi hx).trans inter_subset_right)
      ((sub _ _ j.property k hj hx).trans inter_subset_left)))
  have union : (⋃ i : D, i.val) = K := by
    rw [← eq]
    ext x
    simp [complexSupport]
  rw [GDissection.additive hs hp (fun i : D => i.val) (fun i => (hc.2.1 _ i.property).1) union disj]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨S,hf,⟨v,hv'⟩,hi,hi'⟩ := ht i.val i.property
  rw [hi']
  by_cases h : (interior (convexHull ℝ S)).Nonempty
  · let := hf.fintype
    have span := (convex_convexHull ℝ S).interior_nonempty_iff_affineSpan_eq_top.mp h
    rw [affineSpan_convexHull] at span
    let b : AffineBasis S ℝ (E n) := ⟨Subtype.val,hi,by simpa using span⟩
    have e : range b = S := Subtype.range_val
    exact e ▸ basis_zero hn hv hs he hz b ⟨v,hv'⟩
  · exact vanishes hs (hf.isCompact_convexHull ℝ) (convex_convexHull _ _) h

private theorem additive_zero (f : ℝ → ℝ) (hc : Continuous (fun x => f |x|))
    (hz : f 0 = 0) (ha : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (ho : f 1 = 0) (t : ℝ) (ht : 0 ≤ t) : f t = 0 := by
  have mul (k : ℕ) (x : ℝ) (hx : 0 ≤ x) : f (k*x) = k*f x := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,ha _ _ (by positivity) hx,ih,add_mul,one_mul]
  have eq : (fun x : ℝ => f |x|) = fun _ => 0 := by
    apply Rat.denseRange_cast.equalizer hc continuous_const
    funext q
    change f |(q : ℝ)| = 0
    have pos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    apply mul_left_cancel₀ pos.ne'
    rw [← mul _ _ (abs_nonneg _),mul_zero]
    have e : (q.den : ℝ) * |(q : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [Rat.cast_def,abs_div,abs_of_pos pos,mul_div_cancel₀ _ pos.ne',Nat.cast_natAbs,Int.cast_abs]
    rw [e,← mul_one (q.num.natAbs : ℝ),mul _ _ zero_le_one,ho,mul_zero]
  simpa [abs_of_nonneg ht] using congrFun eq t

open GPrisms
open scoped NNReal

theorem intervals {ψ : Set (E 1) → ℝ} (hv : IsContinuousInvariantValuation ψ)
    (hs : IsSimpleValuation ψ) (hz : ψ (cube 1) = 0)
    (K : Set (E 1)) (hk : IsCompact K) (hc : Convex ℝ K) : ψ K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact hv.1.1
  let e : E 1 := WithLp.toLp 2 (fun _ => 1)
  let J := fun t => sweep {(0 : E 1)} e t
  have seg (t : ℝ) (ht : 0 ≤ t) : J t = segment ℝ 0 (t • e) := by
    unfold J
    rw [sweep_eq ht,Set.singleton_zero,zero_add]
  have mem (t : ℝ) (x : E 1) : x ∈ J t ↔ x 0 ∈ Icc 0 t := by
    unfold J sweep
    rw [Set.singleton_zero,zero_add]
    constructor
    · rintro ⟨r,h,rfl⟩
      simpa [e] using h
    · intro h
      refine ⟨_,h,?_⟩
      ext i
      fin_cases i
      simp [e]
  have cube_eq : J 1 = cube 1 := by
    ext x
    rw [mem]
    exact ⟨fun h i => by fin_cases i; exact h, fun h => h 0⟩
  have pt : ψ {0} = 0 := hs.2 _ isCompact_singleton (convex_singleton _)
    (by simp [affineDim])
  have cont : Continuous (fun x : ℝ => ψ (J |x|)) := by
    let B : ConvexBody (E 1) := ⟨J 1,by rw [cube_eq]; exact box_convex _,
      by rw [cube_eq]; exact box_compact _,⟨0,(mem _ _).mpr (by simp)⟩⟩
    let g : ℝ → ℝ≥0 := fun x => ⟨|x|,abs_nonneg _⟩
    have cg : Continuous g := continuous_abs.subtype_mk _
    have c : Continuous (fun x : ℝ => ψ (↑(|x| • B) : Set (E 1))) :=
      hv.2.1.comp (continuous_body_smul.comp (cg.prodMk continuous_const))
    apply c.congr
    intro x
    rw [ConvexBody.coe_smul,← Set.image_smul]
    change ψ ((fun y => |x| • y) '' J 1) = _
    rw [seg _ zero_le_one,one_smul,seg _ (abs_nonneg _)]
    have h := image_segment ℝ ((|x| • LinearMap.id : E 1 →ₗ[ℝ] E 1).toAffineMap) 0 e
    simpa using congrArg ψ h
  have zero (t : ℝ) (ht : 0 ≤ t) : ψ (J t) = 0 := by
    refine additive_zero (fun t => ψ (J t)) cont ?_ ?_ (cube_eq ▸ hz) t ht
    · rw [seg _ le_rfl,zero_smul,segment_same,pt]
    · intro x y hx hy
      have h := sweep_add hv (K := {(0 : E 1)}) isCompact_singleton (convex_singleton _) e hx hy
      rw [pt,add_zero] at h
      exact h
  have c : Continuous (fun x : E 1 => x 0) := PiLp.continuous_apply _ _ _
  obtain ⟨a,ha,lo⟩ := hk.exists_isMinOn hne c.continuousOn
  obtain ⟨b,hb,hi⟩ := hk.exists_isMaxOn hne c.continuousOn
  have ab : a 0 ≤ b 0 := lo hb
  let t := b 0 - a 0
  have ht : 0 ≤ t := sub_nonneg.mpr ab
  have eq : K = (fun y => a + y) '' J t := by
    apply Subset.antisymm
    · intro x hx
      rw [shifted,mem]
      exact ⟨sub_nonneg.mpr (lo hx),sub_le_sub (hi hx) le_rfl⟩
    · rw [seg _ ht,segment_translate_image,add_zero]
      have e' : a + t • e = b := by
        ext i
        fin_cases i
        simp [t,e]
      rw [e']
      exact hc.segment_subset ha hb
  rw [eq,hv.2.2.1 _ (compact_sweep isCompact_singleton e t)
    (convex_sweep (convex_singleton _) e ht),zero t ht]

theorem classify : ∀ n : ℕ, 1 ≤ n → classification n := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    intro φ hv hs he
    obtain ⟨v,s,_,z⟩ := normalize hv hs he
    exact ⟨φ (cube 1), fun K hk hc => sub_eq_zero.mp (intervals v s z K hk hc)⟩
  | succ m hm ih =>
    intro φ hv hs he
    let ψ := fun K => φ K - φ (cube (m+1)) * volume.real K
    obtain ⟨v,s,e,z⟩ := normalize hv hs he
    have hz := GPrisms.invariance hm ih ψ v s e z
    refine ⟨φ (cube (m+1)),fun K hk hc => sub_eq_zero.mp (show ψ K = 0 from ?_)⟩
    rcases K.eq_empty_or_nonempty with rfl|hne
    · exact v.1.1
    let B : ConvexBody (E (m+1)) := ⟨K,hc,hk,hne⟩
    obtain ⟨P,hp,lim⟩ := exists_inscribed_polytopes B
    have h (i : ℕ) : ψ (P i) = 0 := poly_zero (by omega) v s e hz (hp i).1 (P i).nonempty
    exact tendsto_nhds_unique (v.2.1.continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr fun i => (h i).symm)

end A056.Geometry.GEvenSimple
