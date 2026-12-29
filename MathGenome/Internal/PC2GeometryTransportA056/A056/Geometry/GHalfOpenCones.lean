import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHalfOpenCones
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GTriangulateComplex

noncomputable section
open Filter Topology Module Set
namespace A056.Geometry.HalfOpen
variable {d : ℕ} {Q S : Set (E d)} {D : Set (Set (E d))}
theorem ordered {V : Type} (C : Set (Set V)) : ∃ r, Pulling.Ordered C r := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨(· ≤ ·),fun x _ y _ => le_total x y,fun _ _ _ _ => le_antisymm,fun _ _ _ _ _ _ => le_trans⟩


theorem triang (hp : IsPolytope Q) (hn : Q.Nonempty) (hd : affineDim Q = d) :
    ∃ D, IsTriangulation D Q ∧ complexVertices D = Q.extremePoints ℝ ∧
      ∀ S : MaxCell D, affineDim S.val = d := by
  classical
  let C := {F | IsFace Q F ∧ F.Nonempty}
  have hq : Q ∈ C := ⟨⟨hp.1.convex, IsExtreme.refl _ _⟩, hn⟩
  have hc : IsPolytopeComplex C := by
    obtain ⟨U,hu,_,he⟩ := nonempty_isPolytope_iff.mp ⟨hn,hp⟩
    refine ⟨(hu.finite_subsets.image (convexHull ℝ)).subset ?_, ?_, ?_, ?_⟩
    · intro F hf
      exact ⟨U ∩ F, inter_subset_left, (Pulling.face_hull hu (he ▸ hf.1 : IsFace (convexHull ℝ U) F)).symm⟩
    · intro F hf
      exact ⟨⟨face_polyhedral hp.1 hf.1,hp.2.subset hf.1.2.subset⟩,hf.2⟩
    · intro F hf G hg ng
      exact ⟨face_trans hf.1 hg,ng⟩
    · intro F hf G hg
      have hi : IsFace Q (F ∩ G) := ⟨hf.1.1.inter hg.1.1,hf.1.2.inter hg.1.2⟩
      exact Or.inr ⟨face_nested hf.1 hi inter_subset_left,face_nested hg.1 hi inter_subset_right⟩
  have hs : complexSupport C = Q := Subset.antisymm
    (sUnion_subset fun _ hf => hf.1.2.subset) (subset_sUnion_of_mem hq)
  have hv : complexVertices C = Q.extremePoints ℝ := by
    ext x
    exact ⟨fun h => isExtreme_singleton.mp (show {x} ∈ C from h).1.2, Pulling.vertex hc hq⟩
  obtain ⟨r,hr⟩ := ordered C
  obtain ⟨D,ht,hv',_,hh⟩ := Pulling.triangulate r hc hr
  rw [hs] at ht
  have sub {S} (h : S ∈ D) : S ⊆ Q := ht.2.2 ▸ (subset_sUnion_of_mem h : S ⊆ complexSupport D)
  refine ⟨D, ht, hv'.trans hv, fun S => Eq.trans ((hh Q hq).2.2.1 S.val
    ⟨S.property.1,sub S.property.1⟩ (fun T h => S.property.2 T h.1)) hd⟩

theorem cover (ht : IsTriangulation D Q) {x} (hx : x ∈ Q) : ∃ S : MaxCell D, x ∈ S.val := by
  rw [← ht.2.2] at hx
  obtain ⟨T,hT,hx⟩ := mem_sUnion.mp hx
  obtain ⟨S,hs,hm⟩ := Set.Finite.exists_maximalFor id {U ∈ D | x ∈ U}
    (ht.1.1.sep _) ⟨T,hT,hx⟩
  exact ⟨⟨S,hs.1,fun U hu h => hm ⟨hu,h hs.2⟩ h⟩,hs.2⟩

theorem liftBasis (ht : IsTriangulation D Q) (hv : complexVertices D = Q.extremePoints ℝ)
    (M : MaxCell D) (hd : affineDim M.val = d) :
    ∃ b : Frame d, (∀ i, b i ∈ (fun x => (x, (1 : ℝ))) '' Q.extremePoints ℝ) ∧
      M.val = convexHull ℝ (range fun i => (b i).1) := by
  classical
  obtain ⟨U,hf,hn,hi,he⟩ := ht.2.1 _ M.property.1
  letI := hf.fintype
  letI : Nonempty U := hn.to_subtype
  rw [affineDim,he,affineSpan_convexHull,direction_affineSpan] at hd
  have hc := hi.finrank_vectorSpan_add_one
  rw [Subtype.range_coe,hd] at hc
  let e : Fin (d+1) ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
  let p := fun i => (e i).val
  have ha : AffineIndependent ℝ p := (affineIndependent_equiv e).mpr hi
  let v := fun i => (p i,(1 : ℝ))
  have hl : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    exact ha.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := w)
      (by simpa [Prod.snd_sum,v] using congrArg Prod.snd hw)
      (by simpa [Prod.fst_sum,v] using congrArg Prod.fst hw) i (Finset.mem_univ _)
  let b := basisOfLinearIndependentOfCardEqFinrank hl (by simp [finrank_prod,E])
  have hb : ⇑b = v := by simp [b]
  refine ⟨b,?_,?_⟩
  · intro i
    rw [hb,← hv]
    refine ⟨p i,?_,rfl⟩
    apply ht.1.2.2.1 _ M.property.1 _ _ (singleton_nonempty _)
    rw [he,← convexHull_singleton (𝕜 := ℝ) (p i)]
    exact Pulling.simplex_face hf hi (singleton_subset_iff.mpr (e i).property)
  · rw [hb,he]
    change _ = convexHull ℝ (range (Subtype.val ∘ e : Fin (d+1) → E d))
    rw [e.surjective.range_comp,Subtype.range_coe]

theorem coords (b : Frame d) (h : ∀ i, (b i).2 = 1)
    (he : S = convexHull ℝ (range fun i => (b i).1)) (z : E d × ℝ) :
    z ∈ cone S ↔ ∀ i, 0 ≤ b.repr z i := by
  classical
  have hf : ∑ i, b.repr z i • (b i).1 = z.1 := by
    simpa [-Basis.sum_repr,Prod.fst_sum] using congrArg Prod.fst (b.sum_repr z)
  have hs : ∑ i, b.repr z i = z.2 := by
    simpa [-Basis.sum_repr,Prod.snd_sum,h] using congrArg Prod.snd (b.sum_repr z)
  constructor
  · rintro ⟨ht,x,hx,hz⟩ i
    rw [he,convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s,w,hw,ho,hx⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ho] at hx
    have eq : z = z.2 • ∑ j ∈ s, w j • b j := by
      ext1
      · simpa [Prod.fst_sum,hx] using hz
      · simp [Prod.snd_sum,h,ho]
    change 0 ≤ b.coord i z
    conv_rhs => rhs; rw [eq]
    rw [map_smul,map_sum,smul_eq_mul]
    refine mul_nonneg ht (Finset.sum_nonneg fun j hj => ?_)
    rw [map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self_apply]
    exact mul_nonneg (hw j hj) (by split <;> norm_num)
  · intro hz
    have ht : 0 ≤ z.2 := hs ▸ Finset.sum_nonneg fun i _ => hz i
    refine ⟨ht,?_⟩
    rw [he]
    rcases ht.eq_or_lt with ht|ht
    · have hw := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hz i)).mp (hs.trans ht.symm)
      refine ⟨(b 0).1,subset_convexHull ℝ _ ⟨0,rfl⟩,?_⟩
      rw [← hf,← ht]
      simp [fun i => hw i (Finset.mem_univ _)]
    · refine ⟨_, (convex_convexHull ℝ _).sum_mem (t := Finset.univ)
        (w := fun i => z.2⁻¹ * b.repr z i) (z := fun i => (b i).1)
        (fun i _ => mul_nonneg (by positivity) (hz i))
        (by rw [← Finset.mul_sum,hs,inv_mul_cancel₀ ht.ne'])
        (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩),?_⟩
      simp_rw [mul_smul,← Finset.smul_sum,hf,smul_inv_smul₀ ht.ne']

theorem shift (z u : E d × ℝ) :
    Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous (fun t : ℝ => z + t • u) := by fun_prop
  simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

theorem slice {t : ℝ} (ht : 0 < t) :
    {x | (x,t) ∈ interior (cone Q)} = interior ((fun x => t • x) '' Q) := by
  ext x
  constructor
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    have hc : Continuous (fun y : E d => (y,t)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h)]
      with y hy
    obtain ⟨_,p,hp,he⟩ := (show (y,t) ∈ cone Q from hy)
    exact ⟨p,hp,he.symm⟩
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun z : E d × ℝ => (t/z.2) • z.1) (x,t) := by
      exact (continuousAt_const.div continuousAt_snd ht.ne').smul continuousAt_fst
    have hh := hc.tendsto
    simp only [div_self ht.ne',one_smul] at hh
    filter_upwards [hh (mem_interior_iff_mem_nhds.mp h),
      (continuous_snd.continuousAt (x := (x,t))).eventually (lt_mem_nhds ht)] with z hz hp
    obtain ⟨p,hp',he⟩ := (show (t/z.2) • z.1 ∈ (fun x => t • x) '' Q from hz)
    change 0 < z.2 at hp
    refine ⟨hp.le,p,hp',?_⟩
    change t • p = _ at he
    rw [div_eq_mul_inv,mul_smul] at he
    rw [smul_right_injective _ ht.ne' he,smul_inv_smul₀ hp.ne']

theorem cone_add (hq : Convex ℝ Q) {z w : E d × ℝ}
    (hz : z ∈ cone Q) (hw : w ∈ cone Q) : z + w ∈ cone Q := by
  obtain ⟨hz,x,hx,ex⟩ := hz
  obtain ⟨hw,y,hy,ey⟩ := hw
  change 0 ≤ z.2 + w.2 ∧ ∃ p ∈ Q, z.1 + w.1 = (z.2 + w.2) • p
  rw [ex,ey]
  refine ⟨add_nonneg hz hw,?_⟩
  rcases (add_nonneg hz hw).eq_or_lt with e|e
  · exact ⟨x,hx,by simp [show z.2 = 0 by linarith,show w.2 = 0 by linarith]⟩
  refine ⟨_,hq hx hy (div_nonneg hz e.le) (div_nonneg hw e.le)
    (by rw [← add_div, div_self e.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne']

theorem cone_scale {z : E d × ℝ} (hz : z ∈ cone Q) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ cone Q := by
  obtain ⟨hz,x,hx,ex⟩ := hz
  exact ⟨mul_nonneg ht hz,x,hx,by simp [ex,mul_smul]⟩

theorem forward (hq : Convex ℝ Q) {z u : E d × ℝ} (hz : z ∈ cone Q)
    (hu : u ∈ interior (cone Q)) {t : ℝ} (ht : 0 < t) :
    z + t • u ∈ interior (cone Q) := by
  have hc : Continuous (fun w : E d × ℝ => t⁻¹ • (w-z)) := by fun_prop
  have hh := hc.tendsto (z + t • u)
  simp only [add_sub_cancel_left,inv_smul_smul₀ ht.ne'] at hh
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hh (mem_interior_iff_mem_nhds.mp hu)] with w hw
  have ha := cone_add hq hz (cone_scale (show t⁻¹ • (w-z) ∈ cone Q from hw) ht.le)
  simpa [smul_inv_smul₀ ht.ne'] using ha

theorem signs (b : Frame d) (z u : E d × ℝ) (hu : ∀ i, b.repr u i ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (piece b u z → ∀ i, 0 < b.repr (z + t • u) i) ∧
      ((∀ i, 0 ≤ b.repr (z + t • u) i) → piece b u z) := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      (0 < b.repr z i → 0 < b.repr (z + t • u) i) ∧
      (b.repr z i < 0 → b.repr (z + t • u) i < 0) := by
    rw [eventually_all]
    intro i
    have hc := ((b.coord i).continuous_of_finiteDimensional.tendsto z).comp (shift z u)
    rcases lt_trichotomy 0 (b.repr z i) with h|h|h
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht
      exact ⟨fun _ => ht,fun e => (h.not_gt e).elim⟩
    · exact Eventually.of_forall fun t => ⟨fun e => (e.ne h).elim,fun e => (e.ne h.symm).elim⟩
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with t ht
      exact ⟨fun e => (e.not_gt h).elim,fun _ => ht⟩
  filter_upwards [h,self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  constructor
  · intro p i
    rcases p i with h|⟨h,k⟩
    · exact (ht i).1 h
    · simpa [map_add,map_smul,h] using mul_pos hp k
  · intro p i
    rcases lt_trichotomy 0 (b.repr z i) with h|h|h
    · exact Or.inl h
    · have k := p i
      simp [map_add,map_smul,← h] at k
      exact Or.inr ⟨h.symm,lt_of_le_of_ne (nonneg_of_mul_nonneg_right k hp) (hu i).symm⟩
    · exact ((ht i).2 h |>.not_ge (p i)).elim

theorem strict_interior (b : Frame d) (h : ∀ z, z ∈ cone S ↔ ∀ i, 0 ≤ b.repr z i)
    {z} (hz : ∀ i, 0 < b.repr z i) : z ∈ interior (cone S) := by
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ w in 𝓝 z, ∀ i, 0 < b.repr w i := by
    rw [eventually_all]
    exact fun i => ((b.coord i).continuous_of_finiteDimensional.tendsto z).eventually
      (lt_mem_nhds (hz i))
  exact he.mono fun w hw => (h w).mpr fun i => (hw i).le

theorem inside_cell {z : E d × ℝ} (hz : z ∈ interior (cone S)) :
    z.2⁻¹ • z.1 ∈ interior S := by
  have hp : 0 < z.2 := by
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • (0,(-1 : ℝ)) ∈ cone S :=
      shift z _ (mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨t,ht,h⟩ := (hh.and self_mem_nhdsWithin).exists
    have he := ht.1
    simp at he
    change 0 < t at h
    linarith
  have hc : Continuous (fun x : E d => (z.2 • x,z.2)) := by fun_prop
  have hh := hc.tendsto (z.2⁻¹ • z.1)
  simp only [smul_inv_smul₀ hp.ne',Prod.mk.eta] at hh
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hh (mem_interior_iff_mem_nhds.mp hz)] with x hx
  obtain ⟨_,y,hy,e⟩ := (show (z.2 • x,z.2) ∈ cone S from hx)
  exact (smul_right_injective _ hp.ne' (show z.2 • x = z.2 • y from e)).symm ▸ hy

theorem unique_cell (ht : IsTriangulation D Q) {M N : MaxCell D} {z}
    (hm : z ∈ interior (cone M.val)) (hn : z ∈ interior (cone N.val)) : M = N := by
  have hc := (ht.1.2.1 _ M.property.1).1.1.convex
  have hf := Pulling.meet ht.1 M.property.1 N.property.1
  have hs := IsFace.subset_of_intrinsicInterior_mem
    (show IsFace M.val M.val from ⟨hc,IsExtreme.refl _ _⟩) hf
    (interior_subset_intrinsicInterior (inside_cell hm))
    ⟨interior_subset (inside_cell hm),interior_subset (inside_cell hn)⟩
  have h : M.val ⊆ N.val := hs.trans inter_subset_right
  exact Subtype.ext (Subset.antisymm h (M.property.2 _ N.property.1 h))

theorem generic [Finite (MaxCell D)] (b : MaxCell D → Frame d)
    (hn : (interior (cone Q)).Nonempty) :
    ∃ u ∈ interior (cone Q), ∀ M i, (b M).repr u i ≠ 0 := by
  let U := fun p : MaxCell D × Fin (d+1) => {z | (b p.1).repr z p.2 ≠ 0}
  have ho (p) : IsOpen (U p) :=
    isOpen_ne_fun ((b p.1).coord p.2).continuous_of_finiteDimensional continuous_const
  have hd (p) : Dense (U p) := by
    rw [dense_iff_inter_open]
    rintro W hw ⟨z,hz⟩
    by_cases h : (b p.1).repr z p.2 = 0
    · have he : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • b p.1 p.2 ∈ W :=
        shift z _ (hw.mem_nhds hz)
      obtain ⟨t,ht,hp⟩ := (he.and self_mem_nhdsWithin).exists
      refine ⟨_,ht,?_⟩
      change (b p.1).repr (z + t • b p.1 p.2) p.2 ≠ 0
      simp [h,show t ≠ 0 from (show 0 < t from hp).ne']
    exact ⟨z,hz,h⟩
  obtain ⟨u,hu,h⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open isOpen_interior hn
  exact ⟨u,h,fun M i => mem_iInter.mp hu (M,i)⟩

theorem cell_sub (ht : IsTriangulation D Q) (M : MaxCell D) :
    cone M.val ⊆ cone Q := by
  rintro z ⟨h,x,hx,e⟩
  refine ⟨h,x,?_,e⟩
  rw [← ht.2.2]
  exact mem_sUnion.mpr ⟨M.val,M.property.1,hx⟩

theorem partition_of_shift [Finite (MaxCell D)] (ht : IsTriangulation D Q)
    (b : MaxCell D → Frame d)
    (hb : ∀ M z, z ∈ cone M.val ↔ ∀ i, 0 ≤ (b M).repr z i)
    (u : E d × ℝ) (hu : ∀ M i, (b M).repr u i ≠ 0)
    (C : Set (E d × ℝ))
    (hin : ∀ z ∈ C, ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • u ∈ cone Q)
    (hout : ∀ z M, piece (b M) u z → z ∈ C) : partition D b u C := by
  constructor
  · intro z
    have he := eventually_all.mpr (fun M => signs (b M) z u (hu M))
    constructor
    · constructor
      · intro hz
        obtain ⟨t,hs,hw⟩ := (he.and (hin z hz)).exists
        obtain ⟨hp,x,hx,hx'⟩ := hw
        obtain ⟨M,hm⟩ := cover ht hx
        exact ⟨M,(hs M).2 ((hb M _).mp ⟨hp,x,hm,hx'⟩)⟩
      · rintro ⟨M,hm⟩
        exact hout z M hm
    · intro M N hm hn
      obtain ⟨t,hs⟩ := he.exists
      exact unique_cell ht (M := M) (N := N)
        (strict_interior _ (hb M) ((hs M).1 hm)) (strict_interior _ (hb N) ((hs N).1 hn))
  · intro z M
    have he := signs (b M) z u (hu M)
    constructor
    · exact fun h => he.mono fun _ hs => hs.1 h
    · intro h
      obtain ⟨t,hs,hh⟩ := (he.and h).exists
      exact hs.2 fun i => (hh i).le
theorem halfOpen :
  ∀ {d : ℕ}, 1 ≤ d → ∀ Q : Set (E d), IsPolytope Q → Q.Nonempty → affineDim Q = d →
    (∀ x ∈ Q.extremePoints ℝ, ∀ j, ∃ n : ℤ, x j = n) →
    ∃ D : Set (Set (E d)), IsTriangulation D Q ∧ complexVertices D = Q.extremePoints ℝ ∧
    ∃ (b : MaxCell D → Frame d) (u : E d × ℝ),
      (∀ S, (∀ i, b S i ∈ (fun x => (x, (1 : ℝ))) '' Q.extremePoints ℝ) ∧
        S.val = convexHull ℝ (Set.range fun i => (b S i).1) ∧
        ∀ z, z ∈ cone S.val ↔ ∀ i, 0 ≤ (b S).repr z i) ∧
      u ∈ interior (cone Q) ∧ (∀ S i, (b S).repr u i ≠ 0) ∧
      (0 : E d × ℝ) ∈ cone Q ∧
      partition D b u (cone Q) ∧ partition D b (-u) (interior (cone Q)) ∧
      ∀ t : ℝ, 0 < t → {x | (x,t) ∈ interior (cone Q)} =
        interior ((fun x => t • x) '' Q) := by
  classical
  intro d _ Q hp hn hd _
  obtain ⟨D,ht,hv,hfull⟩ := triang hp hn hd
  letI : Finite D := ht.1.1
  letI : Finite (MaxCell D) := Finite.of_injective
    (fun M : MaxCell D => (⟨M.val,M.property.1⟩ : D))
    (fun _ _ e => Subtype.ext (congrArg (fun X : D => X.val) e))
  choose b hb he using fun M => liftBasis ht hv M (hfull M)
  have hc (M : MaxCell D) := coords (b M) (fun i => by
    obtain ⟨x,_,h⟩ := hb M i
    rw [← h]) (he M)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨M,hm⟩ := cover ht hx
  have hi : (interior (cone Q)).Nonempty := by
    let z := (b M).equivFun.symm (fun _ => 1)
    refine ⟨z,interior_mono (cell_sub ht M) (strict_interior _ (hc M) ?_)⟩
    intro i
    rw [← Basis.equivFun_apply]
    simp [z]
  obtain ⟨u,hu,hg⟩ := generic b hi
  refine ⟨D,ht,hv,b,u,fun S => ⟨hb S,he S,hc S⟩,hu,hg,
    ⟨le_rfl,x,hx,by simp⟩,?_,?_,fun _ h => slice h⟩
  · apply partition_of_shift ht b hc u hg
    · intro z hz
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact interior_subset (forward hp.1.convex hz hu ht')
    · intro z N h
      apply cell_sub ht N
      exact (hc N z).mpr fun i => (h i).elim (fun k => k.le) (fun k => k.1.ge)
  · have hg' : ∀ N i, (b N).repr (-u) i ≠ 0 := by simp [hg]
    apply partition_of_shift ht b hc (-u) hg'
    · exact fun z hz => shift z _ (mem_interior_iff_mem_nhds.mp hz)
    · intro z N h
      obtain ⟨t,hs,ht'⟩ := ((signs (b N) z (-u) (hg' N)).and self_mem_nhdsWithin).exists
      have hw := cell_sub ht N ((hc N _).mpr fun i => ((hs.1 h) i).le)
      simpa using forward hp.1.convex hw hu (show 0 < t from ht')

end A056.Geometry.HalfOpen
