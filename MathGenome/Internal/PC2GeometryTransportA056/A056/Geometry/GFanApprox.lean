import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanApprox
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanPerturb
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox
import Batteries.Tactic.OpenPrivate

open Filter Topology Set
open scoped Pointwise RealInnerProductSpace NNReal
universe u v
namespace A056.Geometry.GFanApprox
open private normal_iff support_le maxVertex cone coneLe vertex inj dim rows incidence counts facetIndex from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanPerturb
open private smallCube approx_limit from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {U L : ConvexBody V} {κ : Type} [Finite κ] {a : κ → V} {b : κ → ℝ}

private lemma presentation (hu : IsFullPolytope (U : Set V))
    (e : (U : Set V) = rowPolyhedron a b)
    (lift : ∀ x ∈ (U : Set V).extremePoints ℝ, ∃ z ∈ L,
      normalCone (U : Set V) x ⊆ normalCone (L : Set V) z) :
    (L : Set V) = rowPolyhedron a (fun i => bodySupport L (a i)) := by
  refine subset_antisymm (fun z hz i => support_le L _ hz) ?_
  intro z hz
  let Z : ConvexBody V := ⟨{z}, convex_singleton _, isCompact_singleton, singleton_nonempty _⟩
  suffices Z ≤ L from this (show z ∈ Z from rfl)
  apply (body_le_iff_unit_support Z L).2
  intro w _
  obtain ⟨x,hx,hw⟩ := maxVertex hu w
  obtain ⟨y,hy,hs⟩ := lift x hx
  have hx' : x ∈ rowPolyhedron a b := e ▸ hx.1
  have he := (normal_iff w hy).mp (hs hw)
  have hz' : w ∈ normalCone (Z : Set V) z := by
    rintro t (rfl : t = z)
    simp
  rw [← (normal_iff w (show z ∈ Z from rfl)).mp hz', ← he, ← sub_nonpos, ← inner_sub_right]
  rw [e,cone hx'] at hw hs
  refine coneLe ?_ hw
  rintro v ⟨i,hi,rfl⟩
  have hm := hs (PointedCone.subset_hull (mem_image_of_mem a hi))
  rw [inner_sub_right,(normal_iff _ hy).mp hm]
  exact sub_nonpos.mpr (hz i)

private lemma compareRows {d : κ → ℝ}
    (hu : IsSimplePolytope (rowPolyhedron a b))
    (hr : IsIrredundantPresentation (rowPolyhedron a b) a b)
    (hl : IsFullPolytope (rowPolyhedron a d))
    (hd : IsIrredundantPresentation (rowPolyhedron a d) a d)
    (up : ∀ x ∈ (rowPolyhedron a b).extremePoints ℝ, ∃ z ∈ rowPolyhedron a d,
      activeIndices a b x = activeIndices a d z)
    (down : ∀ z ∈ (rowPolyhedron a d).extremePoints ℝ, ∃ x ∈ rowPolyhedron a b,
      activeIndices a d z ⊆ activeIndices a b x) :
    IsSimplePolytope (rowPolyhedron a d) ∧ SameNormalFan (rowPolyhedron a b) (rowPolyhedron a d) := by
  have rev (z) (hz : z ∈ (rowPolyhedron a d).extremePoints ℝ) :
      ∃ x ∈ (rowPolyhedron a b).extremePoints ℝ,
        activeIndices a d z = activeIndices a b x := by
    obtain ⟨x,hx,hs⟩ := down z hz
    have vx := vertex hx hs (inj hl hz)
    have ge : Module.finrank ℝ V ≤ (activeIndices a d z).ncard := by
      rw [← dim]
      exact LinearMap.finrank_le_finrank_of_injective (inj hl hz)
    exact ⟨x,vx,eq_of_subset_of_ncard_le hs ((counts hu hr x vx).le.trans ge)⟩
  refine ⟨⟨hl,?_⟩,subset_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨x,hx,he⟩ := rev z hz
    rw [incidence hd hz.1,he,counts hu hr x hx]
  · rintro C ⟨x,hx,hf⟩
    obtain ⟨z,hz,he⟩ := up x hx
    refine ⟨z,vertex hz he.subset (inj hu.1 hx),?_⟩
    rwa [cone hz,← he,← cone hx.1]
  · rintro C ⟨z,hz,hf⟩
    obtain ⟨x,hx,he⟩ := rev z hz
    refine ⟨x,hx,?_⟩
    rwa [cone hx.1,← he,← cone hz.1]

private lemma addRefiner (Q U : ConvexBody V) (hu : IsSimplePolytope (U : Set V))
    (lin : ∀ x ∈ (U : Set V).extremePoints ℝ, ∃ q ∈ Q,
      ∀ w ∈ normalCone (U : Set V) x, bodySupport Q w = ⟪w,q⟫)
    (ε : ℝ) (hε : 0 < ε) :
    IsSimplePolytope ((Q + ε • U : ConvexBody V) : Set V) ∧
      SameNormalFan (U : Set V) ((Q + ε • U : ConvexBody V) : Set V) := by
  let M := Q + ε • U
  obtain ⟨ι,_,v,c,e,hr,_,hv⟩ := GFanPerturb.unitPresentation hu.1
  obtain ⟨_,_,_,hc⟩ := facetIndex e hr hv
  let d (i : ι) := bodySupport M (v i)
  have formula (w : V) : bodySupport M w = bodySupport Q w + ε * bodySupport U w := by
    rw [show M = Q + ε • U from rfl, support_add,support_smul _ _ hε.le]
  have lift (x) (hx : x ∈ (U : Set V).extremePoints ℝ) :
      ∃ z ∈ M, normalCone (U : Set V) x ⊆ normalCone (M : Set V) z := by
    obtain ⟨q,hq,he⟩ := lin x hx
    have hz : q + ε • x ∈ M := add_mem_add hq (smul_mem_smul_set hx.1)
    refine ⟨_,hz,fun w hw => (normal_iff w hz).2 ?_⟩
    rw [formula,he w hw,inner_add_right,real_inner_smul_right,(normal_iff w hx.1).1 hw]
  have ed : (M : Set V) = rowPolyhedron v d := presentation hu.1 e lift
  have hi : (interior (M : Set V)).Nonempty := by
    have hs : (interior ((ε • U : ConvexBody V) : Set V)).Nonempty := by
      rw [ConvexBody.coe_smul,interior_smul₀ hε.ne']
      exact hu.1.2.smul_set
    exact (Q.nonempty.add hs).mono subset_interior_add_right
  have hm : IsFullPolytope (M : Set V) :=
    ⟨⟨⟨ι,inferInstance,v,d,ed⟩, M.isBounded⟩,hi⟩
  have hd : IsIrredundantPresentation (M : Set V) v d := by
    have top := M.convex.interior_nonempty_iff_affineSpan_eq_top.mp hi
    refine ⟨fun x => by rw [top,ed]; simp,fun i => ?_⟩
    obtain ⟨y,_,hy,hy'⟩ := hr.2 i
    obtain ⟨q,hq,eq⟩ := (support_max Q (v i)).1
    change ⟪q,v i⟫ = _ at eq
    refine ⟨q + ε • y,by rw [top]; trivial,?_,fun j hj => ?_⟩
    · unfold d
      rw [formula,hc,inner_add_right,real_inner_smul_right,real_inner_comm q (v i),eq]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hy hε) _
    · unfold d
      rw [formula,hc,inner_add_right,real_inner_smul_right]
      exact add_le_add (support_le Q _ hq) (mul_le_mul_of_nonneg_left (hy' j hj) hε.le)
  have sub (z) (hz : z ∈ (M : Set V)) :
      ∃ x ∈ (U : Set V), activeIndices v d z ⊆ activeIndices v c x := by
    change z ∈ (Q : Set V) + ε • (U : Set V) at hz
    obtain ⟨q,hq,t,ht,rfl⟩ := hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp ht
    refine ⟨x,hx,fun i hi' => ?_⟩
    change ⟪v i,q + ε • x⟫ = bodySupport M (v i) at hi'
    rw [formula,inner_add_right,real_inner_smul_right] at hi'
    change ⟪v i,x⟫ = c i
    rw [← hc]
    apply le_antisymm (support_le U _ hx)
    apply le_of_not_gt
    intro h
    exact ne_of_lt (add_lt_add_of_le_of_lt (support_le Q _ hq) (mul_lt_mul_of_pos_left h hε)) hi'
  have up (x) (hx : x ∈ (U : Set V).extremePoints ℝ) :
      ∃ z ∈ (M : Set V), activeIndices v c x = activeIndices v d z := by
    obtain ⟨z,hz,hs⟩ := lift x hx
    have inc : activeIndices v c x ⊆ activeIndices v d z := by
      intro i hi'
      exact (normal_iff _ hz).mp (hs ((normal_iff _ hx.1).mpr
        ((show ⟪v i,x⟫ = c i from hi').trans (hc i).symm)))
    obtain ⟨y,hy,hs'⟩ := sub z hz
    rw [e] at hu hx hy hr
    have vy := vertex hy (inc.trans hs') (inj hu.1 hx)
    refine ⟨z,hz,eq_of_subset_of_ncard_le inc ?_⟩
    rw [counts hu hr x hx,← counts hu hr y vy]
    exact ncard_le_ncard hs'
  change IsSimplePolytope (M : Set V) ∧ SameNormalFan (U : Set V) (M : Set V)
  rw [e] at hu hr up sub ⊢
  rw [ed] at hm hd up sub ⊢
  exact compareRows hu hr hm hd up (fun z hz => sub z hz.1)

theorem summand :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Q R U : ConvexBody V), IsSimplePolytope (U : Set V) →
    (∀ x ∈ (U : Set V).extremePoints ℝ, ∃ y ∈ ((Q + R : ConvexBody V) : Set V).extremePoints ℝ,
      normalCone (U : Set V) x ⊆ normalCone ((Q + R : ConvexBody V) : Set V) y) →
    (∀ x ∈ (U : Set V).extremePoints ℝ, ∃ q ∈ Q,
      ∀ w ∈ normalCone (U : Set V) x, bodySupport Q w = ⟪w,q⟫) ∧
    ∀ ε : ℝ, 0 < ε → IsSimplePolytope ((Q + ε • U : ConvexBody V) : Set V) ∧
      SameNormalFan (U : Set V) ((Q + ε • U : ConvexBody V) : Set V) := by
  intro V _ _ _ Q R U hu h
  suffices lin : ∀ x ∈ (U : Set V).extremePoints ℝ, ∃ q ∈ Q,
      ∀ w ∈ normalCone (U : Set V) x, bodySupport Q w = ⟪w,q⟫ from
    ⟨lin,addRefiner Q U hu lin⟩
  intro x hx
  obtain ⟨y,hy,hs⟩ := h x hx
  obtain ⟨q,hq,r,hr,rfl⟩ := (show y ∈ (Q : Set V) + (R : Set V) from hy.1)
  refine ⟨q,hq,fun w hw => ?_⟩
  have he := (normal_iff w hy.1).mp (hs hw)
  rw [inner_add_right,support_add] at he
  exact le_antisymm (by linarith [support_le R w hr]) (support_le Q w hq)

private lemma refinePoly (P : ConvexBody V) (hp : IsFullPolytope (P : Set V))
    (hn : 2 ≤ Module.finrank ℝ V) :
    ∃ U : ConvexBody V, IsSimplePolytope (U : Set V) ∧
      ∀ x ∈ (U : Set V).extremePoints ℝ, ∃ y ∈ (P : Set V).extremePoints ℝ,
        normalCone (U : Set V) x ⊆ normalCone (P : Set V) y := by
  obtain ⟨ι,_,v,c,e,hr,hv,hv'⟩ := GFanPerturb.unitPresentation hp
  rw [e] at hp hr ⊢
  obtain ⟨d,hd,_,hs⟩ := (GFanPerturb.perturb v c hn hv hv' hp hr).exists
  exact ⟨⟨rowPolyhedron v d,hd.1.1.1.convex,
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hd.1.1.1.isClosed,hd.1.1.2⟩,
    hd.1.2.mono interior_subset⟩,hd,hs⟩

private lemma shrink (U : ConvexBody V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ dist (ε • U) 0 ≤ δ := by
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have h : Tendsto (fun m => (r m : ℝ) • U) atTop (𝓝 (0 : ConvexBody V)) := by
    have h := (continuous_body_smul.tendsto ((0 : ℝ≥0),U)).comp
      (ht.prodMk_nhds (tendsto_const_nhds (x := U)))
    have hz : (0 : ℝ) • U = 0 := zero_smul ℝ≥0 U
    simpa only [Function.comp_def, NNReal.coe_zero,hz] using h
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp h δ hδ).exists
  exact ⟨r m,hr m,hm.le⟩

private lemma stage {ι : Type v} [Finite ι] (Q : ι → ConvexBody V)
    (hq : ∀ i, IsPolytope (Q i : Set V)) (hn : 2 ≤ Module.finrank ℝ V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U B : ConvexBody V, dist B 0 ≤ δ ∧ IsSimplePolytope (U : Set V) ∧
      ∀ i, IsSimplePolytope ((Q i + B : ConvexBody V) : Set V) ∧
        SameNormalFan (U : Set V) ((Q i + B : ConvexBody V) : Set V) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨C,hc,hi,_⟩ := smallCube V hδ
  let S := ∑ i, Q i
  have hs : IsPolytope (S : Set V) := by
    have coe (s : Finset ι) : ((∑ i ∈ s, Q i : ConvexBody V) : Set V) =
        ∑ i ∈ s, (Q i : Set V) := by
      induction s using Finset.induction_on with
      | empty => simp [ConvexBody.coe_zero]
      | @insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,ConvexBody.coe_add,ih]
    unfold S
    rw [coe]
    exact IsPolytope.sum _ _ fun i _ => hq i
  have hp : IsFullPolytope ((S + C : ConvexBody V) : Set V) :=
    ⟨hs.add hc,(S.nonempty.add (show (interior (C : Set V)).Nonempty from ⟨0,hi⟩)).mono
      subset_interior_add_right⟩
  obtain ⟨U,hu,h⟩ := refinePoly _ hp hn
  obtain ⟨ε,he,hd⟩ := shrink U hδ
  refine ⟨U,ε • U,hd,hu,fun i => ?_⟩
  let R := (∑ j ∈ Finset.univ.erase i, Q j) + C
  have eq : Q i + R = S + C := by
    unfold R S
    rw [← add_assoc,Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact (summand (Q i) R U hu (by rw [eq]; exact h)).2 ε he

theorem simultaneous :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Finite ι] (K : ι → ConvexBody V), 2 ≤ Module.finrank ℝ V →
    ∃ (P : ℕ → ι → ConvexBody V) (U : ℕ → ConvexBody V),
      (∀ m, IsSimplePolytope (U m : Set V) ∧ ∀ i, IsSimplePolytope (P m i : Set V) ∧
        SameNormalFan (U m : Set V) (P m i : Set V)) ∧
      ∀ i, Tendsto (fun m => P m i) atTop (𝓝 (K i)) := by
  intro V _ _ _ ι _ K hn
  choose Q hq tq using fun i => exists_inscribed_polytopes (K i)
  obtain ⟨r,_,hr,tr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose U B h using fun m => stage (fun i => Q i m) (fun i => (hq i m).1) hn (hr m)
  have tb : Tendsto B atTop (𝓝 0) := approx_limit tr fun m => (h m).1
  refine ⟨fun m i => Q i m + B m,U,fun m => (h m).2,fun i => ?_⟩
  have t := (continuous_body_add.tendsto (K i, (0 : ConvexBody V))).comp
    ((tq i).prodMk_nhds tb)
  simpa only [Function.comp_def,add_zero] using t

end A056.Geometry.GFanApprox
