import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCylinders
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.GCylinders
variable {m : ℕ} {φ : Set (E (m+1)) → ℝ} {A : Set (E m)} {t : ℝ}

def splitE (m : ℕ) : E (m+1) ≃ₗ[ℝ] ℝ × E m where
  toFun x := (x 0, WithLp.toLp 2 fun i => x i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.1 (⇑p.2))
  left_inv x := by ext i; cases i using Fin.cases <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_norm (x : E (m+1)) :
    ‖x‖^2 = ((splitE m x).1)^2 + ‖(splitE m x).2‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem slab_eq : slab t A = (splitE m).symm '' (Icc 0 t ×ˢ A) := by
  rw [LinearEquiv.image_symm_eq_preimage]
  rfl

theorem sc (h : IsCompact A) (t : ℝ) : IsCompact (slab t A) := by
  rw [slab_eq]
  exact (isCompact_Icc.prod h).image (splitE m).symm.continuous_of_finiteDimensional

theorem sv (h : Convex ℝ A) (t : ℝ) : Convex ℝ (slab t A) := by
  rw [slab_eq]
  exact ((convex_Icc _ _).prod h).linear_image (splitE m).symm.toLinearMap

def liftO (u : ℝ ≃ₗᵢ[ℝ] ℝ) (g : O m) : O (m+1) where
  toLinearEquiv := (splitE m).trans ((u.toLinearEquiv.prodCongr g.toLinearEquiv).trans (splitE m).symm)
  norm_map' x := by
    change ‖(splitE m).symm (u (splitE m x).1, g (splitE m x).2)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), split_norm, split_norm x,
      LinearEquiv.apply_symm_apply, g.norm_map]
    simp [← Real.norm_eq_abs, ← sq_abs (u _), ← sq_abs (splitE m x).1, ← Real.norm_eq_abs]

theorem sign_det (g : O m) :
    LinearMap.det g.toLinearEquiv.toLinearMap = 1 ∨ LinearMap.det g.toLinearEquiv.toLinearMap = -1 := by
  let b := stdOrthonormalBasis ℝ (E m)
  have h := b.det_to_matrix_orthonormalBasis_real (b.map g)
  rw [OrthonormalBasis.coe_map] at h
  have e := b.toBasis.det_comp g.toLinearEquiv.toLinearMap b.toBasis
  rw [Module.Basis.det_self, mul_one] at e
  rw [← e]
  exact h

theorem lift_det (u : ℝ ≃ₗᵢ[ℝ] ℝ) (g : O m) :
    LinearMap.det (liftO u g).toLinearEquiv.toLinearMap =
    LinearMap.det u.toLinearEquiv.toLinearMap * LinearMap.det g.toLinearEquiv.toLinearMap :=
  (LinearMap.det_conj (u.toLinearEquiv.toLinearMap.prodMap g.toLinearEquiv.toLinearMap)
    (splitE m).symm).trans (LinearMap.det_prodMap _ _)

theorem split_lift (u : ℝ ≃ₗᵢ[ℝ] ℝ) (g : O m) (x : E (m+1)) :
    splitE m (liftO u g x) = (u (splitE m x).1, g (splitE m x).2) :=
  (splitE m).apply_symm_apply _

theorem mem_slab {x : E (m+1)} :
    x ∈ slab t A ↔ (splitE m x).1 ∈ Icc 0 t ∧ (splitE m x).2 ∈ A := Iff.rfl

theorem frame (hv : IsContinuousInvariantValuation φ) (hk : IsCompact A)
    (hc : Convex ℝ A) (t : ℝ) (a : E (m+1)) (g : O (m+1)) :
    φ ((fun x => a + g x) '' slab t A) = φ (slab t A) := by
  have tr (b : E (m+1)) : φ ((fun x => b + g x) '' slab t A) = φ (g '' slab t A) := by
    simpa only [image_image] using hv.2.2.1 _ ((sc hk t).image g.continuous)
      ((sv hc t).linear_image g.toLinearEquiv.toLinearMap) b
  rw [tr]
  rcases sign_det g with h | h
  · exact hv.2.2.2 _ (sc hk t) (sv hc t) ⟨g,h⟩
  let F : O (m+1) := liftO (LinearIsometryEquiv.neg ℝ) (LinearIsometryEquiv.refl ℝ (E m))
  have hd : LinearMap.det (F.trans g).toLinearEquiv.toLinearMap = 1 := by
    rw [show (F.trans g).toLinearEquiv.toLinearMap =
      g.toLinearEquiv.toLinearMap.comp F.toLinearEquiv.toLinearMap from rfl,
      LinearMap.det_comp, h, lift_det]
    have hn : (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearEquiv.toLinearMap =
        (-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by ext; simp
    rw [hn, LinearMap.det_smul]
    change -1 * ((-1 : ℝ) ^ Module.finrank ℝ ℝ * LinearMap.det (LinearMap.id : ℝ →ₗ[ℝ] ℝ) * LinearMap.det (LinearMap.id : E m →ₗ[ℝ] E m)) = 1
    simp
  let b := (splitE m).symm (t, 0)
  have hf : (fun x => b + F x) '' slab t A = slab t A := by
    have eq (x) : splitE m (b + F x) = (t - (splitE m x).1, (splitE m x).2) := by
      simp [b, F, split_lift, sub_eq_add_neg]
    have iff' (x) : b + F x ∈ slab t A ↔ x ∈ slab t A := by
      rw [mem_slab, eq, mem_slab, mem_Icc, mem_Icc]
      dsimp
      exact and_congr (by constructor <;> intro h' <;> constructor <;> linarith [h'.1,h'.2]) Iff.rfl
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩; exact (iff' x).mpr hx
    intro y hy
    have e : b + F (F.symm (y - b)) = y := by simp
    exact ⟨_, (iff' _).mp (e.symm ▸ hy : b + F (F.symm (y - b)) ∈ slab t A), e⟩
  have r := hv.2.2.2 _ (sc hk t) (sv hc t) ⟨F.trans g,hd⟩
  change φ ((fun x => g (F x)) '' slab t A) = _ at r
  rw [← tr (-(g b))]
  conv_lhs => arg 1; arg 2; rw [← hf]
  simpa only [image_image, map_add, neg_add_cancel_left] using r
theorem slab_val (hv : IsConvexValuation φ) (t : ℝ) :
    IsConvexValuation (fun A => φ (slab t A)) := by
  constructor
  · simpa [slab_eq] using hv.1
  intro A B ak ac bk bc cu
  have u : slab t A ∪ slab t B = slab t (A ∪ B) := by
    ext; simp [mem_slab, and_or_left]
  have i : slab t A ∩ slab t B = slab t (A ∩ B) := by
    ext; simp [mem_slab, and_assoc, and_left_comm]
  have h := hv.2 _ _ (sc ak t) (sv ac t) (sc bk t) (sv bc t) (u.symm ▸ sv cu t)
  rwa [u,i] at h

theorem slab_simple (hs : IsSimpleValuation φ) (t : ℝ) :
    IsSimpleValuation (fun A => φ (slab t A)) := by
  refine ⟨slab_val hs.1 t, ?_⟩
  intro A hk hc hd
  rcases (slab t A).eq_empty_or_nonempty with h | h
  · dsimp only; rw [h]; exact hs.1.1
  apply hs.2 _ (sc hk t) (sv hc t)
  have hn : (affineSpan ℝ (slab t A)).direction ≠ ⊤ := by
    intro he
    have hi := (sv hc t).interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        (h.mono (subset_affineSpan ℝ _))).mp he)
    have ho : IsOpenMap (fun x => (splitE m x).2) :=
      isOpenMap_snd.comp (splitE m).toContinuousLinearEquiv.toHomeomorph.isOpenMap
    have ha : (interior A).Nonempty := (hi.image (fun x => (splitE m x).2)).mono
      (interior_maximal (by rintro _ ⟨x,hx,rfl⟩; exact (mem_slab.mp (interior_subset hx)).2)
        (ho _ isOpen_interior))
    rw [affineDim, hc.interior_nonempty_iff_affineSpan_eq_top.mp ha, AffineSubspace.direction_top] at hd
    simp [E] at hd
  simpa [affineDim, E] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)

def body (ht : 0 ≤ t) (K : ConvexBody (E m)) : ConvexBody (E (m+1)) :=
  ⟨slab t K, sv K.convex t, sc K.isCompact t, by
    rw [slab_eq]
    exact ((nonempty_Icc.mpr ht).prod K.nonempty).image _⟩

theorem body_cont (ht : 0 ≤ t) :
    Continuous (body (m := m) ht) := by
  have one (K L : ConvexBody (E m)) (r : ℝ) (hr : dist K L < r) :
      ∀ x ∈ slab t (K : Set (E m)), ∃ y ∈ slab t (L : Set (E m)), dist x y ≤ r := by
    intro x hx
    obtain ⟨z,hz,hz'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (mem_slab.mp hx).2
      hr (ConvexBody.hausdorffEDist_ne_top (K := K) (L := L))
    refine ⟨(splitE m).symm ((splitE m x).1,z), mem_slab.mpr ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]; exact ⟨(mem_slab.mp hx).1,hz⟩
    apply le_trans _ hz'.le
    rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), split_norm,
      map_sub, LinearEquiv.apply_symm_apply]
    simp
  apply Metric.continuous_iff.mpr
  intro K ε hε
  refine ⟨ε/2, half_pos hε, fun L h => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le (one L K _ h)
    (one K L _ (by rwa [dist_comm]))

theorem slab_orth (hv : IsContinuousInvariantValuation φ) (hk : IsCompact A)
    (hc : Convex ℝ A) (t : ℝ) (g : O m) : φ (slab t (g '' A)) = φ (slab t A) := by
  let G := liftO (LinearIsometryEquiv.refl ℝ ℝ) g
  have eq : slab t (g '' A) = G '' slab t A := by
    ext x
    obtain ⟨y,rfl⟩ := G.surjective x
    rw [G.injective.mem_set_image, mem_slab, mem_slab]
    simp [G, split_lift, g.injective.mem_set_image]
  rw [eq]
  simpa only [zero_add] using frame hv hk hc t 0 G

theorem proportional (ih : classification m) (hv : IsContinuousInvariantValuation φ)
    (hs : IsSimpleValuation φ) (ht : 0 ≤ t) :
    ∃ c : ℝ, ∀ A : Set (E m), IsCompact A → Convex ℝ A →
      φ (slab t A) = c * (volume A).toReal := by
  apply ih (fun A => φ (slab t A)) _ (slab_simple hs t)
  · refine ⟨slab_val hv.1 t, ?_⟩
    intro K hk hc
    simp only [← image_neg_eq_neg]
    exact slab_orth hv hk hc t (LinearIsometryEquiv.neg ℝ)
  refine ⟨slab_val hv.1 t, hv.2.1.comp (body_cont ht), ?_, fun K hk hc g =>
    slab_orth hv hk hc t g.val⟩
  intro K hk hc a
  let b := (splitE m).symm (0,a)
  have e : slab t ((fun x => a + x) '' K) = (fun x => b + x) '' slab t K := by
    ext x
    obtain ⟨y,rfl⟩ := (Equiv.addLeft b).surjective x
    change b + y ∈ _ ↔ b + y ∈ _
    rw [(add_right_injective b).mem_set_image, mem_slab, mem_slab]
    simp [b]
  exact (congrArg φ e).trans (hv.2.2.1 _ (sc hk t) (sv hc t) b)

theorem box_compact (w : Fin m → ℝ) : IsCompact (box w) := by
  have eq : box w = (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph ⁻¹'
      (Set.pi univ fun i => Icc 0 (w i)) := by
    ext x; exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩
  rw [eq, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun i => isCompact_Icc

theorem box_convex (w : Fin m → ℝ) : Convex ℝ (box w) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc _ _ (hx i) (hy i) ha hb hab

theorem cube_volume (m : ℕ) : volume (cube m) = 1 := by
  have e : cube m = (@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹'
      (Set.pi univ fun _ => Icc (0 : ℝ) 1) := by
    ext x; exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩
  rw [e, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

theorem box_slab (w : Fin (m+1) → ℝ) :
    box w = slab (w 0) (box fun i => w i.succ) := by
  ext x
  exact Fin.forall_fin_succ

theorem from_cube (ih : classification m) (hv : IsContinuousInvariantValuation φ)
    (hs : IsSimpleValuation φ) (ht : 0 ≤ t) (h : φ (slab t (cube m)) = 0)
    (hk : IsCompact A) (hc : Convex ℝ A) : φ (slab t A) = 0 := by
  obtain ⟨c,eq⟩ := proportional ih hv hs ht
  rw [eq (cube m) (box_compact _) (box_convex _), cube_volume] at h
  simp at h
  rw [eq A hk hc,h,zero_mul]

theorem slabs_zero (hm : 1 ≤ m) (ih : classification m)
    (hv : IsContinuousInvariantValuation φ) (hs : IsSimpleValuation φ)
    (hz : φ (cube (m+1)) = 0) (ht : 0 ≤ t) (hk : IsCompact A) (hc : Convex ℝ A) :
    φ (slab t A) = 0 := by
  apply from_cube ih hv hs ht _ hk hc
  rw [cube, box_slab] at hz
  let i : Fin m := ⟨0,hm⟩
  let σ := Equiv.swap (0 : Fin (m+1)) i.succ
  let g : O (m+1) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let w : Fin (m+1) → ℝ := Fin.cons t (fun _ => 1)
  have eq : g '' slab t (cube m) = box (w ∘ σ.symm) := by
    have b : box w = slab t (cube m) := by rw [box_slab]; simp [w,cube]
    rw [← b]
    ext x
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [g.injective.mem_set_image]
    change (∀ j, y j ∈ Icc 0 (w j)) ↔ ∀ j, y (σ.symm j) ∈ Icc 0 (w (σ.symm j))
    exact σ.symm.surjective.forall
  have h := frame hv (box_compact (m := m) (fun _ => 1)) (box_convex _) t 0 g
  simp only [zero_add] at h
  change φ (g '' slab t (cube m)) = φ (slab t (cube m)) at h
  rw [← h,eq,box_slab,show (w ∘ σ.symm) 0 = 1 by simp [σ,w]]
  exact from_cube ih hv hs zero_le_one hz (box_compact _) (box_convex _)

theorem cylinder_coordinates {e : E (m+1)} (he : ‖e‖ = 1) {b : ℝ} (ht : 0 ≤ t)
    {K : Set (E (m+1))} (hk : IsCompact K) (hc : Convex ℝ K)
    (hp : ∀ x ∈ K, ⟪e,x⟫ = b) :
    ∃ (g : O (m+1)) (B : Set (E m)), IsCompact B ∧ Convex ℝ B ∧
      K + segment ℝ 0 (t • e) = (fun y => b • e + g y) '' slab t B := by
  let u : E (m+1) := EuclideanSpace.single 0 1
  let g : O (m+1) := (ℝ ∙ (u - e))ᗮ.reflection
  have gu : g u = e := Submodule.reflection_sub (by simp [u,he])
  let D := g.symm.toLinearEquiv.trans (splitE m)
  let p := (LinearMap.snd ℝ ℝ (E m)).comp D.toLinearMap
  refine ⟨g,p '' K,hk.image p.continuous_of_finiteDimensional,hc.linear_image p,?_⟩
  have de : D e = (1,0) := by
    change splitE m (g.symm e) = _
    rw [← gu, g.symm_apply_apply]
    apply Prod.ext
    · change (EuclideanSpace.single (0 : Fin (m+1)) (1 : ℝ)) 0 = 1
      simp [PiLp.single_apply]
    · ext i
      change (EuclideanSpace.single (0 : Fin (m+1)) (1 : ℝ)) i.succ = 0
      simp [PiLp.single_apply]
  have dx (x) (hx : x ∈ K) : D x = (b,p x) := by
    refine Prod.ext ?_ rfl
    change (g.symm x) 0 = b
    have hi := g.inner_map_map u (g.symm x)
    rw [gu,g.apply_symm_apply,hp x hx] at hi
    simpa [u,EuclideanSpace.inner_single_left] using hi.symm
  have eq (x) (hx : x ∈ K) (r : ℝ) :
      b • e + g ((splitE m).symm (r,p x)) = x + r • e := by
    apply D.injective
    have dg (z) : D (g z) = splitE m z := by
      change splitE m (g.symm (g z)) = _
      rw [g.symm_apply_apply]
    rw [map_add,map_add,map_smul,map_smul,de,dg,dx x hx,LinearEquiv.apply_symm_apply]
    simp
  have seg : segment ℝ 0 (t • e) = (fun r : ℝ => r • e) '' Icc 0 t := by
    have h := image_segment ℝ (LinearMap.toSpanSingleton ℝ _ e).toAffineMap 0 t
    rw [segment_eq_Icc ht] at h
    simpa using h.symm
  rw [seg,slab_eq]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨_,⟨(r,p x),⟨hr,⟨x,hx,rfl⟩⟩,rfl⟩,eq x hx r⟩
  · rintro _ ⟨_,⟨⟨r,z⟩,⟨hr,hz⟩,rfl⟩,rfl⟩
    change z ∈ p '' K at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x,hx,_,⟨r,hr,rfl⟩,(eq x hx r).symm⟩

theorem zero_properties (ψ : Set (E m) → ℝ)
    (h : ∀ A, IsCompact A → Convex ℝ A → ψ A = 0) :
    IsContinuousInvariantValuation ψ ∧ IsSimpleValuation ψ ∧ IsEvenValuation ψ := by
  have hv : IsConvexValuation ψ := by
    refine ⟨h _ isCompact_empty convex_empty, ?_⟩
    intro K L hk ck hl cl hu
    rw [h _ (hk.union hl) hu,h _ (hk.inter hl) (ck.inter cl),h K hk ck,h L hl cl]
  refine ⟨⟨hv,?_,?_,?_⟩,⟨hv,fun K hk ck _ => h K hk ck⟩,⟨hv,?_⟩⟩
  · have eq : (fun K : ConvexBody (E m) => ψ (K : Set (E m))) = fun _ => 0 :=
      funext fun K => h K K.isCompact K.convex
    rw [IsHausdorffContinuous,eq]; exact continuous_const
  · intro K hk ck a
    rw [h K hk ck]
    exact h _ (hk.image (continuous_const.add continuous_id)) (ck.translate a)
  · intro K hk ck g
    rw [h K hk ck]
    exact h _ (hk.image g.val.continuous) (ck.linear_image g.val.toLinearEquiv.toLinearMap)
  · intro K hk ck
    rw [h K hk ck,h _ hk.neg ck.neg]

theorem vanish {m : ℕ} (hm : 1 ≤ m) (ih : classification m) (φ : Set (E (m+1)) → ℝ)
    (hv : IsContinuousInvariantValuation φ) (hs : IsSimpleValuation φ) (_he : IsEvenValuation φ)
    (hz : φ (cube (m+1)) = 0) : conclusion φ := by
  have zero (a : E (m+1)) (g : O (m+1)) (t : ℝ) (ht : 0 ≤ t)
      (A : Set (E m)) (hk : IsCompact A) (hc : Convex ℝ A) :
      φ ((fun x => a + g x) '' slab t A) = 0 :=
    (frame hv hk hc t a g).trans (slabs_zero hm ih hv hs hz ht hk hc)
  refine ⟨?_,?_,?_⟩
  · intro a g w hw
    rw [box_slab]
    exact zero a g _ (hw 0) _ (box_compact _) (box_convex _)
  · intro a g
    have h := zero a g 1 zero_le_one
    obtain ⟨hv',hs',he'⟩ := zero_properties _ h
    exact ⟨hv',hs',he',h _ (box_compact _) (box_convex _),h⟩
  · intro e he b t ht K hk hc hp
    obtain ⟨g,B,bk,bc,eq⟩ := cylinder_coordinates he ht hk hc hp
    rw [eq]
    exact zero _ g t ht B bk bc

end A056.Geometry.GCylinders
