import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopicAttachments
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RegularNeighborhood
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.Connected

noncomputable section
open scoped unitInterval Topology
open Set ContinuousMap
namespace IndexGeometry.TOP08.RegularNeighborhood
variable {m : ℕ} (M : Model m) {c : ℝ}

private theorem carrier (K : Geometry.SimplicialComplex ℝ (E m)) (hfin : K.faces.Finite) {x : E m} (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set (E m)) ∧
      ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set (E m)) → s ⊆ t := by
  classical
  let S := {s ∈ K.faces | x ∈ convexHull ℝ (s : Set (E m))}
  obtain ⟨u, hu, hxu⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨s, ⟨hs, hxs⟩, hmin⟩ := Set.exists_min_image S Finset.card
    (hfin.subset fun _ h => h.1) ⟨u, hu, hxu⟩
  refine ⟨s, hs, hxs, fun t ht hxt => ?_⟩
  have hi : x ∈ convexHull ℝ (↑(s ∩ t) : Set (E m)) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨hxs,hxt⟩
  have hn : (s ∩ t).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hi
    simp at hi
  have he := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := t))
    (hmin (s ∩ t) ⟨K.down_closed hs Finset.inter_subset_left hn, hi⟩)
  exact he ▸ (Finset.inter_subset_right : s ∩ t ⊆ t)

private theorem constantFace {x : E m} {s : Finset (E m)} (hs : s ∈ M.K.faces)
    (hx : x ∈ convexHull ℝ (s : Set (E m))) {b : ℝ}
    (h : ∀ v ∈ s, M.height v = b) : M.height x = b := by
  obtain ⟨a, ha⟩ := M.affine s hs
  rw [ha hx]
  have hi : a x ∈ a '' convexHull ℝ (s : Set (E m)) := mem_image_of_mem _ hx
  rw [a.image_convexHull] at hi
  apply convexHull_min _ (convex_singleton b) hi
  rintro _ ⟨v,hv,rfl⟩
  exact (ha (subset_convexHull ℝ _ hv)).symm.trans (h v hv)

private theorem inside (hc : c < 1) : cut M c ⊆ interior M.K.space := by
  intro x hx
  by_contra h
  exact hc.not_ge ((M.outer x hx.1 h) ▸ hx.2 : (1 : ℝ) ≤ c)

private theorem graph (h₀ : 0 < c) (h₁ : c < 1) (x : E m) (hx : x ∈ level M c) :
    ∃ d : E m, d ≠ 0 ∧ ∃ U : Set (E m), IsOpen U ∧ x ∈ U ∧
    U ⊆ interior M.K.space ∧ ∀ y ∈ U, ∀ t : ℝ, y + t • d ∈ U →
      M.height (y + t • d) = M.height y + t := by
  classical
  obtain ⟨s, hs, hxs, hmin⟩ := carrier M.K M.finite hx.1
  obtain ⟨v,hv,hv₀⟩ : ∃ v ∈ s, M.height v = 0 := by
    by_contra! h
    exact h₁.ne (hx.2.symm.trans (constantFace M hs hxs
      fun v hv => (M.binary s hs v hv).resolve_left (h v hv)))
  obtain ⟨w,hw,hw₁⟩ : ∃ w ∈ s, M.height w = 1 := by
    by_contra! h
    exact h₀.ne ((constantFace M hs hxs
      fun v hv => (M.binary s hs v hv).resolve_right (h v hv)).symm.trans hx.2)
  let bad := {u ∈ M.K.faces | x ∉ convexHull ℝ (u : Set (E m))}
  let D := ⋃ u ∈ bad, convexHull ℝ (u : Set (E m))
  have hD : IsClosed D := (M.finite.subset (show bad ⊆ M.K.faces from fun _ h => h.1)
    ).isClosed_biUnion fun u _ => (u.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hout : x ∈ Dᶜ := by
    intro h
    obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.mp h
    exact hu.2 hxu
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp ((isOpen_interior.inter hD.isOpen_compl).mem_nhds
    (show x ∈ interior M.K.space ∩ Dᶜ from ⟨inside M h₁ ⟨hx.1,hx.2.le⟩,hout⟩))
  refine ⟨w - v, sub_ne_zero.mpr (fun e => zero_ne_one (hv₀.symm.trans
    ((congrArg M.height e.symm).trans hw₁))), Metric.ball x r, Metric.isOpen_ball,
    Metric.mem_ball_self hr, fun _ h => (hrU h).1, ?_⟩
  intro y hy t ht
  let f : I → ℝ := fun i => M.height (y + (i.val * t) • (w-v)) - i.val * t
  have hf : Continuous f := by unfold f; fun_prop
  let A (u : M.K.faces) := (M.affine u.val u.property).choose
  have : Finite M.K.faces := M.finite
  have hfin : (range f).Finite := by
    apply (finite_range fun u : M.K.faces => A u y).subset
    rintro _ ⟨i,rfl⟩
    have hi := (convex_ball x r).add_smul_sub_mem hy ht i.property
    rw [add_sub_cancel_left, smul_smul] at hi
    obtain ⟨u,hu,hzu⟩ := Geometry.SimplicialComplex.mem_space_iff.mp
      (interior_subset (hrU hi).1)
    have hsu : s ⊆ u := hmin u hu (by
      by_contra hn
      exact (hrU hi).2 (mem_iUnion₂.mpr ⟨u,⟨hu,hn⟩,hzu⟩))
    let a := A ⟨u,hu⟩
    have ha : EqOn M.height a (convexHull ℝ (u : Set (E m))) :=
      (M.affine u hu).choose_spec
    have av : a v = 0 := (ha (subset_convexHull ℝ _ (hsu hv))).symm.trans hv₀
    have aw : a w = 1 := (ha (subset_convexHull ℝ _ (hsu hw))).symm.trans hw₁
    have hd : a.linear (w-v) = 1 := by
      change a.linear (w -ᵥ v) = 1
      rw [a.linear_apply_vsub, aw, av, vsub_eq_sub, sub_zero]
    refine ⟨⟨u,hu⟩, ?_⟩
    change a y = M.height _ - _
    rw [ha hzu, add_comm y]
    change a y = a ((i.val * t) • (w-v) +ᵥ y) - _
    rw [a.map_vadd, map_smul, hd, smul_eq_mul, mul_one, vadd_eq_add, add_sub_cancel_left]
  have hsub : (range f).Subsingleton := Set.not_nontrivial_iff.mp fun hn =>
    (isPreconnected_range hf).infinite_of_nontrivial hn hfin
  have he := hsub (mem_range_self (f := f) 1) (mem_range_self (f := f) 0)
  simpa [f, sub_eq_iff_eq_add] using he

theorem orientedDomain (h₀ : 0 < c) (h₁ : c < 1) : OrientedDomain M c := by
  have hc : IsCompact (cut M c) :=
    M.compact.inter_right (isClosed_le M.height.continuous continuous_const)
  refine ⟨hc, inside M h₁, ?_, graph M h₀ h₁⟩
  rw [frontier, hc.isClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx.1, hx.2.eq_or_lt.resolve_right fun hlt => hn ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds (inside M h₁ hx),
      (isOpen_lt M.height.continuous (continuous_const (y := c))).mem_nhds hlt] with y hy h
    exact ⟨interior_subset hy, le_of_lt h⟩
  · intro hx
    refine ⟨⟨hx.1,hx.2.le⟩,fun hi => ?_⟩
    obtain ⟨d,_,U,hU,hxU,_,h⟩ := graph M h₀ h₁ x hx
    have ht : Continuous (fun t : ℝ => x + t • d) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ U ∩ interior (cut M c) :=
      (ht.continuousWithinAt).preimage_mem_nhdsWithin
        ((hU.inter isOpen_interior).mem_nhds (by simp [hxU,hi]))
    obtain ⟨t,⟨hu,hc'⟩,hp⟩ := (he.and (Filter.eventually_mem_set.mpr
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0))).exists
    have hle := (show x + t • d ∈ cut M c from interior_subset hc').2
    rw [h x hxU t hu, hx.2] at hle
    exact (lt_add_of_pos_right c (show 0 < t from hp)).not_ge hle

theorem Retracts.equiv {A B : Set (E m)} (h : Retracts A B) :
    Nonempty (HomotopyEquiv A B) := by
  obtain ⟨hs,H,h₀,h₁,hfix⟩ := h
  let f : C(A,B) := ⟨fun x => ⟨(H (1,x)).val,h₁ x⟩, by fun_prop⟩
  let g : C(B,A) := ⟨Set.inclusion hs, continuous_inclusion hs⟩
  refine ⟨⟨f,g,Homotopic.symm ⟨⟨H,h₀,fun _ => rfl⟩⟩,?_⟩⟩
  have he : f.comp g = .id B := by
    ext x : 1
    exact Subtype.ext (congrArg (fun z : A => z.val) (hfix 1 (g x) x.property))
  rw [he]

private theorem interpolate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ (E m)) {s : Finset (E m)} (hs : s ∈ K.faces) (f : E m → F) :
    ∃ a : E m →ᵃ[ℝ] F, EqOn a f s := by
  classical
  obtain ⟨p,hp⟩ := K.nonempty_of_mem_faces hs
  let i : s := ⟨p,hp⟩
  let v : {j : s // j ≠ i} → E m := fun j => j.val.val - p
  have hv : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : s → E m) i).mp (K.indep hs)
  let b := Module.Basis.extend hv.linearIndepOn_id
  let L := b.constr ℝ (fun z => f (z.val + p) - f p)
  refine ⟨L.toAffineMap + AffineMap.const ℝ _ (f p - L p), ?_⟩
  intro x hx
  change L x + (f p - L p) = f x
  by_cases he : x = p
  · rw [he]; abel
  let j : {j : s // j ≠ i} := ⟨⟨x,hx⟩,fun h => he (congrArg Subtype.val h)⟩
  have hj := hv.linearIndepOn_id.subset_extend (Set.subset_univ _) (mem_range_self j)
  have hL : L (x-p) = f x - f p := by
    rw [show x - p = b ⟨v j,hj⟩ from (Module.Basis.extend_apply_self hv.linearIndepOn_id ⟨v j,hj⟩).symm]
    unfold L; rw [Module.Basis.constr_basis]
    simp [v,j]
  rw [map_sub] at hL
  rw [show L x + (f p - L p) = L x - L p + f p by abel, hL, sub_add_cancel]

private theorem glue {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ (E m)) (hfin : K.faces.Finite) (f : E m → F) :
    ∃ P : E m → F, ContinuousOn P K.space ∧
    ∀ s ∈ K.faces, ∃ a : E m →ᵃ[ℝ] F, EqOn a f s ∧
      EqOn P a (convexHull ℝ (s : Set (E m))) := by
  classical
  let A (s : K.faces) := (interpolate K s.property f).choose
  have hA (s : K.faces) : EqOn (A s) f s.val := (interpolate K s.property f).choose_spec
  let P (x : E m) := if h : x ∈ K.space then
    A ⟨(carrier K hfin h).choose,(carrier K hfin h).choose_spec.1⟩ x else 0
  let T (s : K.faces) := convexHull ℝ (s.val : Set (E m))
  have he (s : K.faces) : EqOn P (A s) (T s) := by
    intro x hx
    have h := Geometry.SimplicialComplex.convexHull_subset_space s.property hx
    unfold P
    rw [dite_eq_left h]
    let t : K.faces := ⟨(carrier K hfin h).choose,(carrier K hfin h).choose_spec.1⟩
    have ht : t.val ⊆ s.val := (carrier K hfin h).choose_spec.2.2 _ s.property hx
    have ha : EqOn (A t) (A s) t.val := fun _ hv => (hA t hv).trans (hA s (ht hv)).symm
    exact AffineMap.eqOn_affineSpan ha (convexHull_subset_affineSpan _
      (carrier K hfin h).choose_spec.2.1)
  refine ⟨P,?_,fun s hs => ⟨A ⟨s,hs⟩,hA _,he _⟩⟩
  have : Finite K.faces := hfin
  refine ((locallyFinite_of_finite T).continuousOn_iUnion
    (fun s => (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed)
    (fun s => (A s).continuous_of_finiteDimensional.continuousOn.congr (he s))).mono ?_
  intro x hx
  obtain ⟨s,hs,h⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact mem_iUnion.mpr ⟨⟨s,hs⟩,h⟩


open AffineMap (lineMap)

private theorem splitWeights :
    ∃ P : E m → E m, ContinuousOn P M.K.space ∧
    ∀ x ∈ M.K.space, M.height x < 1 →
      (M.height x = 0 → ∃ s ∈ M.K.faces, (∀ v ∈ s, M.height v = 0) ∧
        x ∈ convexHull ℝ (s : Set (E m))) ∧
      ((M.height x = 0 ∧ P x = x) ∨
      ∃ p q : E m, M.height x ∈ Icc (0 : ℝ) 1 ∧
        x = lineMap p q (M.height x) ∧ P x = (1 - M.height x) • p ∧
        ∀ t ∈ Icc (0 : ℝ) 1, lineMap p q t ∈ level M t) := by
  classical
  let f (v : E m) := if M.height v = 0 then v else 0
  obtain ⟨P,hP,hA⟩ := glue M.K M.finite f
  refine ⟨P,hP,?_⟩
  intro x hx hlt
  obtain ⟨s,hs,hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨a,ha,hpa⟩ := hA s hs
  obtain ⟨b,hb⟩ := M.affine s hs
  let S : Set (E m) := {v ∈ s | M.height v = 0}
  let T : Set (E m) := {v ∈ s | M.height v = 1}
  have hS : S.Nonempty := by
    by_contra hn
    exact hlt.ne (constantFace M hs hxs fun v hv =>
      (M.binary s hs v hv).resolve_left fun h => hn ⟨v,hv,h⟩)
  have haS : EqOn a (AffineMap.id ℝ (E m)) S := by
    intro v hv
    exact (ha hv.1).trans (ite_eq_left hv.2)
  rcases T.eq_empty_or_nonempty with ht | ht
  · have h : ∀ v ∈ s, M.height v = 0 := fun v hv =>
      (M.binary s hs v hv).resolve_right (fun he => (show v ∈ T from ⟨hv,he⟩) |>
        fun h => (show v ∉ T by simp [ht]) h)
    have he : EqOn a (AffineMap.id ℝ (E m)) s := fun v hv => haS ⟨hv,h v hv⟩
    refine ⟨fun _ => ⟨s,hs,h,hxs⟩,?_⟩
    exact .inl ⟨constantFace M hs hxs h, (hpa hxs).trans
      (AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hxs))⟩
  have hu : (s : Set (E m)) = S ∪ T := by
    ext v
    exact ⟨fun hv => (M.binary s hs v hv).imp (fun h => ⟨hv,h⟩) (fun h => ⟨hv,h⟩),
      fun h => h.elim And.left And.left⟩
  have hj := hxs
  rw [hu, convexHull_union hS ht] at hj
  obtain ⟨p,hp,q,hq,hl⟩ := mem_convexJoin.mp hj
  rw [segment_eq_image_lineMap] at hl
  obtain ⟨t,ht',he⟩ := hl
  have haT : EqOn a (AffineMap.const ℝ _ (0 : E m)) T := by
    intro v hv
    exact (ha hv.1).trans (ite_eq_right (hv.2.trans_ne one_ne_zero))
  have hbS : EqOn b (AffineMap.const ℝ _ (0 : ℝ)) S := fun _ hv =>
    (hb (subset_convexHull ℝ _ hv.1)).symm.trans hv.2
  have hbT : EqOn b (AffineMap.const ℝ _ (1 : ℝ)) T := fun _ hv =>
    (hb (subset_convexHull ℝ _ hv.1)).symm.trans hv.2
  have ap : a p = p := AffineMap.eqOn_affineSpan haS (convexHull_subset_affineSpan _ hp)
  have aq : a q = 0 := AffineMap.eqOn_affineSpan haT (convexHull_subset_affineSpan _ hq)
  have bp : b p = 0 := AffineMap.eqOn_affineSpan hbS (convexHull_subset_affineSpan _ hp)
  have bq : b q = 1 := AffineMap.eqOn_affineSpan hbT (convexHull_subset_affineSpan _ hq)
  have seg : ∀ u ∈ Icc (0 : ℝ) 1, lineMap p q u ∈ level M u := by
    intro u hu'
    have hm : lineMap p q u ∈ convexHull ℝ (s : Set (E m)) := by
      apply (convex_convexHull ℝ _).segment_subset
        (convexHull_mono (show S ⊆ s from fun _ h => h.1) hp)
        (convexHull_mono (show T ⊆ s from fun _ h => h.1) hq)
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ hu'
    refine ⟨Geometry.SimplicialComplex.convexHull_subset_space hs hm, ?_⟩
    rw [hb hm, b.apply_lineMap, bp, bq, AffineMap.lineMap_apply_ring]
    simp
  have ht0 : M.height x = t := he ▸ (seg t ht').2
  constructor
  · intro hz
    let u := s.filter (fun v => M.height v = 0)
    have hu : (u : Set (E m)) = S := by ext; simp [u,S]
    have hn : u.Nonempty := Finset.coe_nonempty.mp (hu.symm ▸ hS)
    refine ⟨u,M.K.down_closed hs (Finset.filter_subset _ _) hn,
      fun _ h => (Finset.mem_filter.mp h).2,?_⟩
    rw [← ht0,hz,AffineMap.lineMap_apply_zero] at he
    rw [hu,← he]
    exact hp
  right
  refine ⟨p,q,ht0.symm ▸ ht',by rw [ht0,he],?_,seg⟩
  rw [hpa hxs, ht0, ← he, a.apply_lineMap, ap, aq, AffineMap.lineMap_apply_module,
    smul_zero, add_zero]

private theorem retractAlong {A B : Set (E m)} (h : B ⊆ A)
    (r : E m → E m) (hr : ContinuousOn r A)
    (hs : ∀ x ∈ A, r x ∈ B ∧ (x ∈ B → r x = x) ∧ segment ℝ x (r x) ⊆ A) :
    Retracts A B := by
  let F (z : I × A) := lineMap z.2.val (r z.2.val) z.1.val
  have hc : Continuous F := by
    have h' : Continuous (fun z : I × A => r z.2.val) := hr.domRestrict.comp continuous_snd
    simp only [F, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_fst.subtype_val).smul continuous_snd.subtype_val).add (continuous_fst.subtype_val.smul h')
  have hm (z : I × A) : F z ∈ A := by
    apply (hs _ z.2.property).2.2
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ z.1.property
  refine ⟨h,⟨fun z => ⟨F z,hm z⟩,hc.subtype_mk hm⟩,?_,?_,?_⟩
  · intro x
    exact Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  · intro x
    change lineMap x.val (r x.val) (1 : ℝ) ∈ B
    rw [AffineMap.lineMap_apply_one]
    exact (hs _ x.property).1
  · intro t x hx
    apply Subtype.ext
    change lineMap x.val (r x.val) t.val = x.val
    rw [(hs _ x.property).2.1 hx, AffineMap.lineMap_same]
    rfl

theorem retractions (h₀ : 0 < c) (h₁ : c < 1) :
    Retracts (cut M c) (core M) ∧ Retracts (cut M c \ core M) (level M c) := by
  obtain ⟨P,hP,hs⟩ := splitWeights M
  let p (x : E m) := (1 - M.height x)⁻¹ • P x
  have hn (x : E m) (hx : x ∈ cut M c) := sub_ne_zero.mpr (hx.2.trans_lt h₁).ne'
  have hp : ContinuousOn p (cut M c) :=
    ((continuousOn_const.sub M.height.continuous.continuousOn).inv₀ hn).smul
      (hP.mono fun _ h => h.1)
  constructor
  · refine retractAlong (fun x hx => ⟨hx.1,hx.2.le.trans h₀.le⟩) p hp ?_
    intro x hx
    rcases (hs x hx.1 (hx.2.trans_lt h₁)).2 with ⟨he,hpx⟩ | ⟨u,v,hi,he,hpx,hl⟩
    · have e : p x = x := by simp [p,he,hpx]
      rw [e]
      exact ⟨⟨hx.1,he⟩,fun _ => rfl,by simpa using hx⟩
    have e : p x = u := by unfold p; rw [hpx,inv_smul_smul₀ (hn x hx)]
    rw [e]
    have hu := hl 0 ⟨le_rfl,zero_le_one⟩
    rw [AffineMap.lineMap_apply_zero] at hu
    refine ⟨hu,fun h => ?_,?_⟩
    · rw [h.2,AffineMap.lineMap_apply_zero] at he
      exact he.symm
    · have eq : segment ℝ x u = lineMap u v '' segment ℝ (M.height x) 0 := by
        rw [image_segment,AffineMap.lineMap_apply_zero,← he]
      rw [eq]
      rintro _ ⟨t,ht,rfl⟩
      have ht' := (convex_Icc (𝕜 := ℝ) (0 : ℝ) c).segment_subset
        ⟨hi.1,hx.2⟩ ⟨le_rfl,h₀.le⟩ ht
      have hh := hl t ⟨ht'.1,ht'.2.trans h₁.le⟩
      exact ⟨hh.1,hh.2.le.trans ht'.2⟩
  · let A := cut M c \ core M
    have hsub : A ⊆ cut M c := sdiff_subset
    have hne (x : E m) (hx : x ∈ A) : M.height x ≠ 0 := fun he => hx.2 ⟨hx.1.1,he⟩
    let q (x : E m) := (M.height x)⁻¹ • (x - P x)
    have hq : ContinuousOn q A := (M.height.continuous.continuousOn.inv₀ hne).smul
      (continuousOn_id.sub (hP.mono fun _ h => h.1.1))
    let r (x : E m) := lineMap (p x) (q x) c
    have hr : ContinuousOn r A := by
      simp only [r,AffineMap.lineMap_apply_module]
      exact ((continuousOn_const (c := 1-c)).smul (hp.mono hsub)).add ((continuousOn_const (c := c)).smul hq)
    refine retractAlong (fun x hx => ⟨⟨hx.1,hx.2.le⟩,
      fun h => h₀.ne (h.2.symm.trans hx.2)⟩) r hr ?_
    intro x hx
    obtain ⟨u,v,hi,he,hpx,hl⟩ := (hs x hx.1.1 (hx.1.2.trans_lt h₁)).2.resolve_left
      fun h => hne x hx h.1
    have ep : p x = u := by unfold p; rw [hpx,inv_smul_smul₀ (hn x hx.1)]
    have eq : q x = v := by
      have e : x - P x = M.height x • v := by
        rw [hpx, sub_eq_iff_eq_add, add_comm, ← AffineMap.lineMap_apply_module]
        exact he
      unfold q
      rw [e, inv_smul_smul₀ (hne x hx)]
    unfold r
    rw [ep,eq]
    refine ⟨hl c ⟨h₀.le,h₁.le⟩,fun h => ?_,?_⟩
    · rw [h.2] at he
      exact he.symm
    · have e : segment ℝ x (lineMap u v c) = lineMap u v '' segment ℝ (M.height x) c := by
        rw [image_segment,← he]
      rw [e]
      rintro _ ⟨t,ht,rfl⟩
      have ht' := (convex_Ioc (𝕜 := ℝ) (0 : ℝ) c).segment_subset
        ⟨hi.1.lt_of_ne (hne x hx).symm,hx.1.2⟩ ⟨h₀,le_rfl⟩ ht
      have hh := hl t ⟨ht'.1.le,ht'.2.trans h₁.le⟩
      exact ⟨⟨hh.1,hh.2.le.trans ht'.2⟩,fun h => ht'.1.ne (h.2.symm.trans hh.2)⟩

def AvoidsCore (c : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 2 → ∀ f : C((Fin j → I), cut M c),
    (∀ z ∈ rim j, (f z).val ∈ level M c) →
    ∃ g : C((Fin j → I), cut M c), (∀ z, (g z).val ∉ core M) ∧ f.HomotopicRel g (rim j)

theorem twoConnected_of_avoidance (h₀ : 0 < c) (h₁ : c < 1)
    (ha : AvoidsCore M c) : TwoConnected (cut M c) (level M c) := by
  obtain ⟨hb,H,hstart,hend,hfix⟩ := (retractions M h₀ h₁).2
  refine ⟨hb.trans sdiff_subset,?_⟩
  intro j hj f hf
  obtain ⟨g,hg,⟨F⟩⟩ := ha j hj f hf
  let u : C((Fin j → I), ↥(cut M c \ core M)) :=
    ⟨fun z => ⟨(g z).val,(g z).property,hg z⟩, by fun_prop⟩
  let i : C(↥(cut M c \ core M), cut M c) := ⟨Set.inclusion sdiff_subset,
    continuous_inclusion sdiff_subset⟩
  let G : C(I × (Fin j → I), cut M c) :=
    ⟨fun z => i (H (z.1,u z.2)),by fun_prop⟩
  refine ⟨⟨fun z => G (1,z),by fun_prop⟩,fun z => hend (u z),
    ⟨F.trans ⟨⟨G,fun z => congrArg i (hstart (u z)),fun _ => rfl⟩,?_⟩⟩⟩
  intro t z hz
  have h : (g z).val ∈ level M c := by rw [← F.fst_eq_snd hz]; exact hf z hz
  exact congrArg i (hfix t (u z) h)


theorem TwoConnected.connected {A B : Set (E m)} (h : TwoConnected A B)
    [PathConnectedSpace A] : ConnectedSpace B := by
  have : PathConnectedSpace B := by
    constructor
    · obtain ⟨a⟩ := (inferInstance : Nonempty A)
      obtain ⟨g,hg,_⟩ := h.2 0 (by decide) (.const _ a) (by
        rintro z ⟨i,_⟩; exact Fin.elim0 i)
      exact ⟨⟨_,hg (fun _ => 0)⟩⟩
    · intro x y
      obtain ⟨p⟩ := PathConnectedSpace.joined (Set.inclusion h.1 x) (Set.inclusion h.1 y)
      let f : C((Fin 1 → I), A) := ⟨fun z => p (z 0),by fun_prop⟩
      have hf : ∀ z ∈ rim 1, (f z).val ∈ B := by
        rintro z ⟨i,hi⟩
        change (p (z 0)).val ∈ B
        rw [Subsingleton.elim (0 : Fin 1) i]
        rcases hi with hi|hi
        · rw [hi,p.source]; exact x.property
        · rw [hi,p.target]; exact y.property
      obtain ⟨g,hg,⟨H⟩⟩ := h.2 1 (by decide) f hf
      refine ⟨⟨⟨fun t => ⟨_,hg (fun _ => t)⟩,by fun_prop⟩,?_,?_⟩⟩
      · apply Subtype.ext
        change (g (fun _ => 0)).val = x.val
        rw [← H.fst_eq_snd ⟨0,Or.inl rfl⟩]
        exact congrArg Subtype.val p.source
      · apply Subtype.ext
        change (g (fun _ => 1)).val = y.val
        rw [← H.fst_eq_snd ⟨0,Or.inr rfl⟩]
        exact congrArg Subtype.val p.target
  infer_instance

theorem fromModel {X : TopCat} (hX : ThomFamily.FiniteCW X)
    (e : HomotopyEquiv (core M) X) (h₀ : 0 < c) (h₁ : c < 1) (ha : AvoidsCore M c) :
    OrientedDomain M c ∧ Retracts (cut M c) (core M) ∧
    Retracts (cut M c \ core M) (level M c) ∧ Nonempty (HomotopyEquiv (cut M c) X) ∧
    TwoConnected (cut M c) (level M c) ∧ (ConnectedSpace X → ConnectedSpace (level M c)) := by
  obtain ⟨r,s⟩ := retractions M h₀ h₁
  obtain ⟨a⟩ := r.equiv
  let b := a.trans e
  have h := twoConnected_of_avoidance M h₀ h₁ ha
  refine ⟨orientedDomain M h₀ h₁,r,s,⟨b⟩,h,?_⟩
  intro hc
  obtain ⟨cw,_⟩ := hX
  have : PathConnectedSpace X := P202.Topology.cw_pathConnectedSpace
  have : PathConnectedSpace (cut M c) := by
    obtain ⟨H⟩ := b.left_inv
    refine ⟨Nonempty.map b.invFun inferInstance,fun x y => ?_⟩
    exact (Joined.symm ⟨H.evalAt x⟩).trans
      (((PathConnectedSpace.joined (b x) (b y)).map b.invFun.continuous).trans ⟨H.evalAt y⟩)
  exact h.connected

private theorem smallTranslate {j : ℕ} (hj : j ≤ 2) (hm : 0 < m)
    {g : E j → E m} (hg : Differentiable ℝ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E m, ‖v‖ < ε ∧ ∀ z, g z + v ∉ core M := by
  classical
  let S := {s ∈ M.K.faces | ∀ v ∈ s, M.height v = 0}
  have : Finite S := M.finite.subset (show S ⊆ M.K.faces from fun _ h => h.1)
  let D (s : S) := vectorSpan ℝ (s.val : Set (E m))
  let a (s : S) := (M.K.nonempty_of_mem_faces s.property.1).choose
  let f (s : S) (z : D s × E j) := z.1.val + a s - g z.2
  have hd : dimH (⋃ s : S, range (f s)) ≤ ↑(m-1 : ℕ) := by
    rw [dimH_iUnion]
    apply iSup_le
    intro s
    have ht : Differentiable ℝ (f s) := by
      exact (((D s).subtypeL.differentiable.comp differentiable_fst).add
        (differentiable_const _)).sub (hg.comp differentiable_snd)
    have hc := M.codim _ s.property.1 s.property.2
    have hn := Finset.card_pos.mpr (M.K.nonempty_of_mem_faces s.property.1)
    have he := (M.K.indep s.property.1).finrank_vectorSpan (n := s.val.card - 1)
      (by rw [Fintype.card_coe]; omega)
    have he' : Module.finrank ℝ (D s) = s.val.card - 1 :=
      (congrArg (fun t : Set (E m) => Module.finrank ℝ (vectorSpan ℝ t))
        (show range ((↑) : s.val → E m) = (s.val : Set (E m)) from Subtype.range_coe)).symm.trans he
    apply ht.dimH_range_le.trans
    apply Nat.cast_le.mpr
    rw [Module.finrank_prod, he']
    simp only [E, Module.finrank_pi, Fintype.card_fin]
    omega
  have hlt : dimH (⋃ s : S, range (f s)) < Module.finrank ℝ (E m) := by
    apply hd.trans_lt
    rw [Nat.cast_lt]
    simp [E,hm]
  obtain ⟨v,hv,hv'⟩ := (dense_compl_of_dimH_lt_finrank hlt).exists_dist_lt (0 : E m) hε
  refine ⟨v,by simpa using hv',?_⟩
  intro z hz
  obtain ⟨P,_,hP⟩ := splitWeights M
  obtain ⟨s,hs,hs',hx⟩ := (hP _ hz.1 (hz.2.trans_lt zero_lt_one)).1 hz.2
  let u : S := ⟨s,hs,hs'⟩
  have ha : a u ∈ s := (M.K.nonempty_of_mem_faces hs).choose_spec
  have hm' : g z + v - a u ∈ D u :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (convexHull_subset_affineSpan _ hx) (subset_affineSpan ℝ _ ha)
  apply hv
  refine mem_iUnion.mpr ⟨u,⟨(⟨_,hm'⟩,z),?_⟩⟩
  simp [f]

private theorem approximate {j : ℕ} (hj : j ≤ 2) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) (f : C((Fin j → I), E m)) :
    ∃ g : C((Fin j → I), E m), ∀ z, dist (g z) (f z) < ε ∧ g z ∉ core M := by
  let p : E j → (Fin j → I) := fun z i => projIcc 0 1 zero_le_one (z i)
  have hp : UniformContinuous p := uniformContinuous_pi.mpr fun i =>
    (LipschitzWith.projIcc zero_le_one).uniformContinuous.comp (uniformContinuous_pi.mp (uniformContinuous_id (α := E j)) i)
  have hc := (CompactSpace.uniformContinuous_of_continuous f.continuous).comp hp
  obtain ⟨g,hg,hg'⟩ := hc.exists_contDiff_dist_le (half_pos hε)
  obtain ⟨v,hv,ha⟩ := smallTranslate M hj hm (hg.differentiable (by simp)) (half_pos hε)
  let u : (Fin j → I) → E j := fun z i => (z i).val
  have hu : Continuous u := by unfold u; fun_prop
  refine ⟨⟨fun z => g (u z) + v, (hg.continuous.comp hu).add continuous_const⟩,
    fun z => ⟨?_,ha (u z)⟩⟩
  have he : p (u z) = z := funext fun i => projIcc_of_mem _ (z i).property
  have h := hg' (u z)
  rw [Function.comp_apply,he] at h
  apply lt_of_le_of_lt (dist_triangle _ (g (u z)) _)
  change dist (g (u z) + v) (g (u z)) + _ < _
  rw [dist_eq_norm,add_sub_cancel_left]
  linarith

theorem avoidance (hm : 0 < m) (h₀ : 0 < c) (h₁ : c < 1) : AvoidsCore M c := by
  obtain ⟨a,ha,hac⟩ := exists_between h₀
  obtain ⟨b,hab,hbc⟩ := exists_between hac
  obtain ⟨w,hw₀,hw₁,hw⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_le (continuous_const (y := b)) M.height.continuous)
    (isClosed_le M.height.continuous (continuous_const (y := a)))
    (Set.disjoint_left.mpr (fun _ h k => hab.not_ge (le_trans h k)))
  obtain ⟨δ,hδ,hlo⟩ := (orientedDomain M (ha.trans hab) (hbc.trans h₁)).1.exists_thickening_subset_open
    (isOpen_interior.inter (isOpen_lt M.height.continuous (continuous_const (y := c))))
    (fun x hx => ⟨inside M (hbc.trans h₁) hx,hx.2.trans_lt hbc⟩)
  obtain ⟨η,hη,hhi⟩ := (M.compact.inter_right
    (isClosed_le (continuous_const (y := a)) M.height.continuous)).exists_thickening_subset_open
    (isOpen_lt (continuous_const (y := (0 : ℝ))) M.height.continuous)
    (fun x hx => ha.trans_le hx.2)
  intro j hj f hf
  let F : C((Fin j → I), E m) := ⟨fun z => (f z).val,by fun_prop⟩
  obtain ⟨g,hg⟩ := approximate M hj hm (lt_min hδ hη) F
  let G (t : I) (z : Fin j → I) := lineMap (F z) (g z) (t.val * w (F z))
  have hG : Continuous (fun z : I × (Fin j → I) => G z.1 z.2) := by
    simp only [G,AffineMap.lineMap_apply_module]
    fun_prop
  have hdist (t : I) (z : Fin j → I) : dist (G t z) (F z) < min δ η := by
    have ht : t.val * w (F z) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.property.1 (hw _).1,(mul_le_of_le_one_left (hw _).1 t.property.2).trans (hw _).2⟩
    apply (convex_ball (F z) (min δ η)).segment_subset
      (Metric.mem_ball_self (lt_min hδ hη)) (Metric.mem_ball.mpr (hg z).1)
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  have hfix (t : I) (z : Fin j → I) (hz : b ≤ M.height (F z)) : G t z = F z := by
    have he : w (F z) = 0 := hw₀ hz
    simp [G,he]
  have hmem (t : I) (z : Fin j → I) : G t z ∈ cut M c := by
    rcases le_total b (M.height (F z)) with h|h
    · rw [hfix t z h]; exact (f z).property
    have hh := hlo (Metric.mem_thickening_iff.mpr
      ⟨F z,⟨(f z).property.1,h⟩,(lt_min_iff.mp (hdist t z)).1⟩)
    exact ⟨interior_subset hh.1,le_of_lt hh.2⟩
  let H : C(I × (Fin j → I), cut M c) :=
    ⟨fun z => ⟨G z.1 z.2,hmem _ _⟩,hG.subtype_mk _⟩
  refine ⟨⟨fun z => H (1,z),by fun_prop⟩,?_,⟨⟨⟨H,?_,fun _ => rfl⟩,?_⟩⟩⟩
  · intro z
    change G 1 z ∉ core M
    rcases le_total (M.height (F z)) a with h|h
    · have he : w (F z) = 1 := hw₁ h
      simpa [G,he] using (hg z).2
    · have hp : 0 < M.height (G 1 z) := hhi (Metric.mem_thickening_iff.mpr
        ⟨F z,⟨(f z).property.1,h⟩,(lt_min_iff.mp (hdist 1 z)).2⟩)
      exact fun hh => hp.ne hh.2.symm
  · intro z
    apply Subtype.ext
    change G 0 z = F z
    simp [G]
  · intro t z hz
    exact Subtype.ext (hfix t z (hbc.le.trans (hf z hz).2.ge))

universe u

/-- All geometric and connectivity conclusions follow from construction of
the finite triangulation and its zero subcomplex. -/
theorem of_models
    (models : ∀ X : TopCat.{u}, ThomFamily.FiniteCW X → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ M : Model m, Nonempty (HomotopyEquiv (core M) X)) :
    regularNeighborhood.{u} := by
  intro X hx n
  obtain ⟨m₀,h⟩ := models X hx
  refine ⟨m₀ + 1,?_⟩
  intro k hk
  obtain ⟨M,⟨e⟩⟩ := h (n+k) (by omega)
  exact ⟨M,⟨e⟩,fun _ h₀ h₁ => fromModel M hx e h₀ h₁ (avoidance M (by omega) h₀ h₁)⟩

/-- A full subcomplex specified by its vertex set in a finite triangulation. -/
structure EmbeddingData (m : ℕ) where
  K : Geometry.SimplicialComplex ℝ (E m)
  finite : K.faces.Finite
  convex : Convex ℝ K.space
  V : Set (E m)
  codim : ∀ s ∈ K.faces, (s : Set (E m)) ⊆ V → s.card + 2 ≤ m
  outer : ∀ x ∈ K.space, x ∉ interior K.space →
    ∃ s ∈ K.faces, (s : Set (E m)) ⊆ Vᶜ ∧ x ∈ convexHull ℝ (s : Set (E m))

def EmbeddingData.polyhedron (D : EmbeddingData m) : Set (E m) :=
  {x | ∃ s ∈ D.K.faces, (s : Set (E m)) ⊆ D.V ∧ x ∈ convexHull ℝ (s : Set (E m))}

theorem EmbeddingData.model (D : EmbeddingData m) :
    ∃ M : Model m, core M = D.polyhedron := by
  classical
  let f (x : E m) : ℝ := if x ∈ D.V then 0 else 1
  have hc : IsCompact D.K.space :=
    D.finite.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨P,hP,hA⟩ := glue D.K D.finite f
  let p : C(D.K.space,ℝ) := ⟨_,hP.domRestrict⟩
  obtain ⟨l,hl⟩ := p.exists_restrict_eq hc.isClosed
  have hp : EqOn l P D.K.space := fun x hx => DFunLike.congr_fun hl ⟨x,hx⟩
  have hv (s) (hs : s ∈ D.K.faces) (v) (h : v ∈ s) : l v = f v := by
    obtain ⟨a,ha,he⟩ := hA s hs
    exact (hp (Geometry.SimplicialComplex.subset_space hs h)).trans
      ((he (subset_convexHull ℝ _ h)).trans (ha h))
  have hz (s) (hs : s ∈ D.K.faces) (v) (h : v ∈ s) : l v = 0 ↔ v ∈ D.V := by
    rw [hv s hs v h]
    simp [f]
  have ho (x) (hx : x ∈ D.K.space) (hn : x ∉ interior D.K.space) : l x = 1 := by
    obtain ⟨s,hs,hv',hxs⟩ := D.outer x hx hn
    obtain ⟨a,ha,he⟩ := hA s hs
    have h : EqOn a (AffineMap.const ℝ _ (1 : ℝ)) s :=
      fun _ h => (ha h).trans (ite_eq_right (hv' h))
    exact (hp hx).trans ((he hxs).trans
      (AffineMap.eqOn_affineSpan h (convexHull_subset_affineSpan _ hxs)))
  let N : Model m := {
    K := D.K
    finite := D.finite
    convex := D.convex
    compact := hc
    height := l
    affine := by
      intro s hs
      obtain ⟨a,_,he⟩ := hA s hs
      exact ⟨a,fun _ h => (hp (Geometry.SimplicialComplex.convexHull_subset_space hs h)).trans (he h)⟩
    binary := by
      intro s hs v h
      rw [hv s hs v h]
      unfold f
      split <;> simp
    codim := fun s hs h => D.codim s hs fun v hv' => (hz s hs v hv').mp (h v hv')
    outer := ho }
  refine ⟨N,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_,_,ht⟩ := splitWeights N
    obtain ⟨s,hs,h,hx'⟩ := (ht x hx.1 (hx.2.trans_lt zero_lt_one)).1 hx.2
    exact ⟨s,hs,fun v hv' => (hz s hs v hv').mp (h v hv'),hx'⟩
  · rintro ⟨s,hs,h,hx⟩
    exact ⟨Geometry.SimplicialComplex.convexHull_subset_space hs hx,
      constantFace N hs hx fun v hv' => (hz s hs v hv').mpr (h hv')⟩

theorem of_embeddings
    (embeddings : ∀ X : TopCat.{u}, ThomFamily.FiniteCW X → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ D : EmbeddingData m, Nonempty (HomotopyEquiv D.polyhedron X)) :
    regularNeighborhood.{u} := by
  apply of_models
  intro X hx
  obtain ⟨m₀,h⟩ := embeddings X hx
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨D,e⟩ := h m hm
  obtain ⟨N,he⟩ := D.model
  exact ⟨N,by rw [he]; exact e⟩

open P202.Cellular P202.Topology
namespace Poly
open P202.Cellular.AbstractSimplicialComplex
variable {m : ℕ} {V : Type} {K : P202.Cellular.AbstractSimplicialComplex V}
open scoped Classical

def ev (K : P202.Cellular.AbstractSimplicialComplex V) (a : V → E m)
    (p : K.Realization) : E m := p.1.weights.sum (fun i r => r • a i)

variable {a : V → E m}

private theorem mix {s : Finset V} (hs : s ∈ K.simplices) (w : V → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i = 1) (a : V → E m) :
    ∃ p : K.Realization, p.1.weights.support ⊆ s ∧
      (∀ i ∈ s, p.1.weights i = w i) ∧ ev K a p = ∑ i ∈ s, w i • a i := by
  let f := Finsupp.onFinset s (fun i => if i ∈ s then w i else 0)
    (by intro i h; by_contra hn; simp [hn] at h)
  have he (i) (hi : i ∈ s) : f i = w i := ite_eq_left hi
  have hf : f.support ⊆ s := by
    intro i hi
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (ite_eq_right hn)
  let q : Convexity.StdSimplex ℝ V := ⟨f, by
    intro i
    change 0 ≤ if i ∈ s then w i else 0
    split
    · exact hw _ ‹_›
    · exact le_rfl, by
    rw [Finsupp.sum_of_support_subset _ hf _ (by simp)]
    exact (Finset.sum_congr rfl he).trans ht⟩
  refine ⟨⟨q,K.face hs hf q.support_weights_nonempty⟩,hf,he,?_⟩
  change f.sum _ = _
  rw [Finsupp.sum_of_support_subset _ hf _ (by simp)]
  exact Finset.sum_congr rfl fun i hi => by rw [he i hi]

private theorem independence (hi : Function.Injective (ev K a)) {s : Finset V}
    (hs : s ∈ K.simplices) : AffineIndependent ℝ (fun i : s => a i.val) := by
  rw [affineIndependent_iff]
  intro t w h0 h1 j hj
  let u := t.image Subtype.val
  have hu : u ⊆ s := by
    intro i h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact x.property
  have hj' : j.val ∈ u := Finset.mem_image_of_mem _ hj
  have hU := K.face hs hu ⟨_,hj'⟩
  let z (i : V) := if h : i ∈ s then w ⟨i,h⟩ else 0
  have hz : ∑ i ∈ u, z i = 0 := by
    unfold u
    rw [Finset.sum_image Subtype.val_injective.injOn]
    simpa [z] using h0
  have hza : ∑ i ∈ u, z i • a i = 0 := by
    unfold u
    rw [Finset.sum_image Subtype.val_injective.injOn]
    simpa [z] using h1
  let b (i : V) := |z i| + 1
  let d := ∑ i ∈ u, b i
  have hb (i) : 0 < b i := by unfold b; positivity
  have hd : 0 < d := Finset.sum_pos (fun i _ => hb i) ⟨_,hj'⟩
  obtain ⟨p,_,hp,ep⟩ := mix hU (fun i => d⁻¹ * b i)
    (fun i _ => mul_nonneg (inv_nonneg.mpr hd.le) (hb i).le)
    (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hd.ne') a
  obtain ⟨q,_,hq,eq⟩ := mix hU (fun i => d⁻¹ * (b i + z i))
    (fun i _ => mul_nonneg (inv_nonneg.mpr hd.le) (by unfold b; linarith [neg_le_abs (z i)]))
    (by rw [← Finset.mul_sum, Finset.sum_add_distrib,hz,add_zero]; exact inv_mul_cancel₀ hd.ne') a
  have he : p = q := hi (by
    rw [ep,eq]
    simp only [← smul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib,hza,add_zero])
  have h := hp _ hj'
  rw [he,hq _ hj'] at h
  have h' := mul_left_cancel₀ (inv_ne_zero hd.ne') h
  have hh : z j.val = 0 := by linarith
  simpa [z] using hh

private theorem mem_hull (p : K.Realization) {S : Set (E m)}
    (h : ∀ i ∈ p.1.weights.support, a i ∈ S) : ev K a p ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S).sum_mem (fun i _ => p.1.nonneg i) p.1.total
    (fun i hi => subset_convexHull ℝ _ (h i hi))

private theorem lift_hull (ha : Function.Injective a) {s : Finset V}
    (hs : s ∈ K.simplices) {x : E m} (hx : x ∈ convexHull ℝ (↑(s.image a) : Set (E m))) :
    ∃ p : K.Realization, p.1.weights.support ⊆ s ∧ ev K a p = x := by
  obtain ⟨w,hw,ht,he⟩ := Finset.mem_convexHull'.mp hx
  rw [Finset.sum_image ha.injOn] at ht he
  obtain ⟨p,hp,_,hp'⟩ := mix hs (fun i => w (a i))
    (fun i hi => hw _ (Finset.mem_image_of_mem _ hi)) ht a
  exact ⟨p,hp,hp'.trans he⟩

def geom (ha : Function.Injective a) (hi : Function.Injective (ev K a)) :
    Geometry.SimplicialComplex ℝ (E m) where
  faces := (fun s : Finset V => s.image a) '' K.simplices
  isRelLowerSet_faces := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨(K.nonempty s hs).image _,?_⟩
    intro t ht hn
    obtain ⟨u,hu,rfl⟩ := Finset.subset_image_iff.mp ht
    exact ⟨u,K.face hs hu (Finset.image_nonempty.mp hn),rfl⟩
  indep := by
    rintro _ ⟨s,hs,rfl⟩
    let e : (s : Type) ≃ (s.image a : Type) :=
      Equiv.ofBijective (fun i => ⟨a i.val,Finset.mem_image_of_mem _ i.property⟩)
        ⟨fun i j h => Subtype.ext (ha (congrArg Subtype.val h)),by
          rintro ⟨x,hx⟩
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
          exact ⟨⟨v,hv⟩,rfl⟩⟩
    exact (affineIndependent_equiv e).mp (independence hi hs)
  inter_subset_convexHull := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩ x ⟨hx,hy⟩
    obtain ⟨p,hp,rfl⟩ := lift_hull ha hs hx
    obtain ⟨q,hq,he⟩ := lift_hull ha ht hy
    obtain rfl := hi he
    exact mem_hull _ fun i h => ⟨Finset.mem_image_of_mem _ (hp h),
      Finset.mem_image_of_mem _ (hq h)⟩

theorem geom_space (ha : Function.Injective a) (hi : Function.Injective (ev K a)) :
    (geom ha hi).space = range (ev K a) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,hx⟩
    obtain ⟨p,_,hp⟩ := lift_hull ha hs hx
    exact ⟨p,hp⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,⟨_,p.2,rfl⟩,mem_hull _ fun _ h => Finset.mem_image_of_mem _ h⟩

private theorem vertices_injective (hi : Function.Injective (ev K a))
    (h : ∀ i, ({i} : Finset V) ∈ K.simplices) : Function.Injective a := by
  let p (i : V) : K.Realization := ⟨.single i,by
    rw [Convexity.StdSimplex.weights_single,Finsupp.support_single _ one_ne_zero]; exact h i⟩
  have he (i : V) : ev K a (p i) = a i := by
    simp [ev,p,Convexity.StdSimplex.weights_single]
  intro i j hij
  have heq := hi ((he i).trans (hij.trans (he j).symm))
  have hs := congrArg (fun x : K.Realization => x.1.weights.support) heq
  simpa [p,Convexity.StdSimplex.weights_single] using hs

abbrev ASC := P202.Cellular.AbstractSimplicialComplex

def full (m : ℕ) : ASC (Option (Fin m)) where
  simplices := {s | s.Nonempty}
  nonempty _ h := h
  face _ _ h := h

def std (m : ℕ) : Set (E m) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def coord (m : ℕ) (p : (full m).Realization) : E m := fun i => p.1.weights (some i)

theorem coord_total (p : (full m).Realization) :
    p.1.weights none + ∑ i, coord m p i = 1 := by
  have h := p.1.total
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_option] at h
  exact h

theorem coord_inj : Function.Injective (coord m) := by
  intro p q h
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  ext i
  cases i with
  | some i => exact congrFun h i
  | none =>
    have ht := coord_total p
    rw [h] at ht
    exact add_right_cancel (ht.trans (coord_total q).symm)

theorem range_coord : range (coord m) = std m := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨fun i => p.1.nonneg _,?_⟩
    exact (le_add_of_nonneg_left (p.1.nonneg none)).trans (coord_total p).le
  · intro hx
    let f : Option (Fin m) → ℝ := fun i => i.elim (1 - ∑ j, x j) x
    let w := Finsupp.equivFunOnFinite.symm f
    have he (i) : w i = f i := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) i
    let q : Convexity.StdSimplex ℝ (Option (Fin m)) := ⟨w,by
      intro i
      change 0 ≤ w i
      rw [he]
      cases i with
      | none => exact sub_nonneg.mpr hx.2
      | some i => exact hx.1 i,by
      rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
      simp [he,f]⟩
    exact ⟨⟨q,q.support_weights_nonempty⟩, funext fun i => he (some i)⟩

theorem convex_std : Convex ℝ (std m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  exact (add_le_add (mul_le_of_le_one_right ha hx.2)
    (mul_le_of_le_one_right hb hy.2)).trans hab.le

theorem coord_interior (p : (full m).Realization) (h : ∀ i, i ∈ p.1.weights.support) :
    coord m p ∈ interior (std m) := by
  have hpos (i) := (p.1.nonneg i).lt_of_ne (Finsupp.mem_support_iff.mp (h i)).symm
  let S := ⋂ i : Fin m, {x : E m | 0 < x i}
  have ho : IsOpen S := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (continuous_apply i)
  have ht : IsOpen {x : E m | ∑ i, x i < 1} := isOpen_lt (by fun_prop) continuous_const
  refine mem_interior.mpr ⟨_,?_,ho.inter ht,mem_iInter.mpr fun i => hpos (some i),?_⟩
  · exact fun x hx => ⟨fun i => le_of_lt (mem_iInter.mp hx.1 i),le_of_lt hx.2⟩
  · exact (lt_add_of_pos_left _ (hpos none)).trans_eq (coord_total p)

abbrev twice (K : ASC V) := K.barycentricSubdivision.barycentricSubdivision
abbrev W (m : ℕ) := (full m).barycentricSubdivision.Simplex
def pos (m : ℕ) (s : W m) : E m := fun i => (subdivisionVertexImages (full m) 2 s).weights (some i)

theorem ev_pos (p : (twice (full m)).Realization) :
    ev _ (pos m) p = coord m ((full m).iteratedSubdivisionMap 2 p) := by
  funext i
  unfold coord
  refine Eq.trans ?_ (congrArg (fun q : Convexity.StdSimplex ℝ (Option (Fin m)) => q.weights (some i)) (iteratedSubdivisionMap_coordinates (full m) 2 p).symm)
  let f : W m → Convexity.StdSimplex ℝ (Option (Fin m)) := subdivisionVertexImages (full m) 2
  change _ = ((p.1.map f).weights.sum (fun d r => r • d.weights)) (some i)
  erw [Convexity.StdSimplex.weights_map,Finsupp.sum_mapDomain_index
    (h := fun (d : Convexity.StdSimplex ℝ (Option (Fin m))) (r : ℝ) => r • d.weights)
    (fun d => zero_smul ℝ d.weights) (fun d a b => add_smul a b d.weights)]
  simp only [ev,Finsupp.sum, Finset.sum_apply, Finsupp.coe_finsetSum,Finsupp.smul_apply,
    Pi.smul_apply,smul_eq_mul]
  rfl

theorem ev_pos_injective : Function.Injective (ev (twice (full m)) (pos m)) := by
  intro p q he
  rw [ev_pos,ev_pos] at he
  exact subdivisionMap_injective _ (subdivisionMap_injective _ (coord_inj he))

theorem pos_injective : Function.Injective (pos m) := by
  apply vertices_injective ev_pos_injective
  intro i
  exact ⟨Finset.singleton_nonempty _,fun s hs t ht => by
    rw [Finset.mem_singleton.mp hs,Finset.mem_singleton.mp ht]; exact .inl Finset.Subset.rfl⟩

def ambient (m : ℕ) := geom (pos_injective (m := m)) ev_pos_injective

theorem ambient_space : (ambient m).space = std m := by
  unfold ambient
  rw [geom_space,← range_coord]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,(ev_pos p).symm⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := subdivisionMap_surjective _ p
    obtain ⟨r,rfl⟩ := subdivisionMap_surjective _ q
    exact ⟨r,ev_pos r⟩

def apex (m : ℕ) : (full m).Simplex := ⟨Finset.univ, Finset.univ_nonempty⟩

private theorem interior_of_apex (p : (twice (full m)).Realization)
    (s : W m) (hs : s ∈ p.1.weights.support) (ht : apex m ∈ s.1) :
    ev _ (pos m) p ∈ interior (std m) := by
  rw [ev_pos]
  let K := full m
  let q := K.barycentricSubdivision.subdivisionMap p
  have ha : apex m ∈ q.1.weights.support := by
    obtain ⟨t,h,hmax⟩ := chain_has_largest p.2
    unfold q
    rw [subdivisionMap_weights_linear,barycentricEvalWeights_support _ _ p.1.nonneg p.2 h hmax]
    exact hmax _ hs ht
  apply coord_interior
  change ∀ i, i ∈ (K.subdivisionMap q).1.weights.support
  rw [subdivisionMap_weights_linear,barycentricEvalWeights_support _ _ q.1.nonneg q.2 ha
    (fun _ _ => Finset.subset_univ _)]
  exact Finset.mem_univ

theorem outer (x : E m) (hx : x ∈ (ambient m).space) (hn : x ∉ interior (ambient m).space) :
    ∃ s ∈ (ambient m).faces, (∀ v ∈ s, ∀ t : W m, pos m t = v → apex m ∉ t.val) ∧
      x ∈ convexHull ℝ (s : Set (E m)) := by
  rw [ambient_space] at hn
  unfold ambient at hx
  rw [geom_space] at hx
  obtain ⟨p,rfl⟩ := hx
  refine ⟨_,⟨_,p.2,rfl⟩,?_,mem_hull _ fun _ h => Finset.mem_image_of_mem _ h⟩
  intro v hv t he ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  exact hn (interior_of_apex p t ((pos_injective he).symm ▸ hu) ht)


variable (e : V ↪ Fin m)
def liftFace (s : K.Simplex) : (full m).Simplex :=
  ⟨s.1.image (fun i => some (e i)), (K.nonempty _ s.2).image _⟩

theorem liftFace_subset (s t : K.Simplex) :
    (liftFace e s).1 ⊆ (liftFace e t).1 ↔ s.1 ⊆ t.1 :=
  Finset.image_subset_image_iff (fun _ _ h => e.injective (Option.some.inj h))

theorem liftFace_inj : Function.Injective (liftFace (K := K) e) := by
  intro s t h
  exact Subtype.ext (Finset.Subset.antisymm
    ((liftFace_subset e s t).mp (by rw [h]))
    ((liftFace_subset e t s).mp (by rw [h])))

theorem liftFace_ne (s : K.Simplex) : liftFace e s ≠ apex m := by
  intro h
  have hn : none ∈ (liftFace e s).val := by rw [h]; exact Finset.mem_univ _
  simp [liftFace] at hn

def liftChain (c : K.barycentricSubdivision.Simplex) : W m := by
  refine ⟨insert (apex m) (c.val.image (liftFace e)),Finset.insert_nonempty _ _,?_⟩
  intro s hs t ht
  rcases Finset.mem_insert.mp hs with rfl|hs
  · exact Or.inr (Finset.subset_univ _)
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact Or.inl (Finset.subset_univ _)
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  exact (c.2.2 u hu v hv).imp (liftFace_subset e u v).mpr (liftFace_subset e v u).mpr

theorem liftChain_subset (c d : K.barycentricSubdivision.Simplex) :
    (liftChain e c).1 ⊆ (liftChain e d).1 ↔ c.1 ⊆ d.1 := by
  constructor
  · intro h
    apply (Finset.image_subset_image_iff (liftFace_inj (K := K) e)).mp
    intro s hs
    have hh := Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hs))
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hs
    exact hh.resolve_left (liftFace_ne e u)
  · exact fun h => Finset.insert_subset_insert _ (Finset.image_mono _ h)

theorem liftChain_inj : Function.Injective (liftChain (K := K) e) := by
  intro s t h
  exact Subtype.ext (Finset.Subset.antisymm
    ((liftChain_subset e s t).mp (by rw [h]))
    ((liftChain_subset e t s).mp (by rw [h])))

theorem induced (s : Finset K.barycentricSubdivision.Simplex) :
    s.image (liftChain e) ∈ (twice (full m)).simplices ↔ s ∈ (twice K).simplices := by
  constructor
  · intro h
    refine ⟨Finset.image_nonempty.mp h.1,fun u hu v hv => ?_⟩
    exact (h.2 _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)).imp
      (liftChain_subset e u v).mp (liftChain_subset e v u).mp
  · intro h
    refine ⟨h.1.image _,?_⟩
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact (h.2 _ ha _ hb).imp (liftChain_subset e a b).mpr (liftChain_subset e b a).mpr

def liftPoint (p : (twice K).Realization) : (twice (full m)).Realization :=
  ⟨p.1.map (liftChain e),by
    erw [Convexity.StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg p.1.nonneg]
    exact (induced e _).mpr p.2⟩

theorem liftPoint_ev (p : (twice K).Realization) :
    ev _ (pos m) (liftPoint e p) = ev _ (pos m ∘ liftChain e) p := by
  change (p.1.map (liftChain e)).weights.sum (fun i r => r • pos m i) = _
  erw [Convexity.StdSimplex.weights_map,Finsupp.sum_mapDomain_index
    (h := fun i (r : ℝ) => r • pos m i)
    (fun i => zero_smul ℝ _) (fun i a b => add_smul a b _)]
  rfl

theorem eval_injective :
    Function.Injective (ev (twice K) (pos m ∘ liftChain e)) := by
  intro p q h
  rw [← liftPoint_ev,← liftPoint_ev] at h
  have he := congrArg (fun x : (twice (full m)).Realization => x.1.weights) (ev_pos_injective h)
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  apply Finsupp.mapDomain_injective (liftChain_inj e)
  exact he


variable [Fintype V]
theorem selected {s : Finset (E m)} (hs : s ∈ (ambient m).faces)
    (hv : (s : Set (E m)) ⊆ range (pos m ∘ liftChain (K := K) e)) :
    ∃ t ∈ (twice K).simplices, t.image (pos m ∘ liftChain e) = s := by
  have hK : K.IsFinite := Set.toFinite _
  have : Finite K.barycentricSubdivision.Simplex := (finite_subdivision K hK).to_subtype
  let _ := Fintype.ofFinite K.barycentricSubdivision.Simplex
  have ht : s ⊆ Finset.univ.image (pos m ∘ liftChain (K := K) e) := by
    intro x hx
    obtain ⟨v,rfl⟩ := hv hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  obtain ⟨t,_,rfl⟩ := Finset.subset_image_iff.mp ht
  refine ⟨t,?_,rfl⟩
  obtain ⟨u,hu,he⟩ := hs
  apply (induced e t).mp
  have he' : u = t.image (liftChain e) := Finset.image_injective pos_injective
    (by rw [Finset.image_image]; exact he)
  exact he' ▸ hu

def embed (K : ASC V) (h : Fintype.card V + 2 ≤ m) (e : V ↪ Fin m) :
    EmbeddingData m where
  K := ambient m
  finite := (finite_subdivision _ (finite_subdivision (full m) (Set.toFinite _))).image _
  convex := by rw [ambient_space]; exact convex_std
  V := range (pos m ∘ liftChain (K := K) e)
  codim := by
    intro s hs hv
    obtain ⟨t,ht,rfl⟩ := selected e hs hv
    have hc := subdivision_simplex_card_bound _ (Fintype.card V)
      (subdivision_simplex_card_bound K _ (fun s => Finset.card_le_univ _)) ⟨t,ht⟩
    exact (Nat.add_le_add_right (Finset.card_image_le.trans hc) 2).trans h
  outer := by
    intro x hx hn
    obtain ⟨s,hs,hs',hx'⟩ := outer x hx hn
    refine ⟨s,hs,?_,hx'⟩
    rintro v hv ⟨t,rfl⟩
    exact hs' _ hv (liftChain e t) rfl (Finset.mem_insert_self _ _)

theorem continuous_ev (a : V → E m) :
    Continuous (ev K a) := by
  have he : ev K a = fun p : K.Realization => ∑ i, p.1.weights i • a i :=
    funext fun p => Finsupp.sum_fintype _ _ (by simp)
  rw [he]
  exact continuous_finsetSum _ fun i _ => (continuous_realization_weight K i).smul continuous_const

theorem poly_eq (h : Fintype.card V + 2 ≤ m) :
    (embed K h e).polyhedron = range (ev (twice K) (pos m ∘ liftChain e)) := by
  ext x
  constructor
  · rintro ⟨s,hs,hv,hx⟩
    obtain ⟨t,ht,rfl⟩ := selected e hs hv
    obtain ⟨p,_,he⟩ := lift_hull (pos_injective.comp (liftChain_inj e)) ht hx
    exact ⟨p,he⟩
  · rintro ⟨p,rfl⟩
    let s := p.1.weights.support
    refine ⟨s.image (pos m ∘ liftChain e),?_,?_,mem_hull p fun _ h => Finset.mem_image_of_mem _ h⟩
    · exact ⟨_,(induced e s).mpr p.2,Finset.image_image⟩
    · intro v hv
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨u,rfl⟩

theorem poly_homeo (h : Fintype.card V + 2 ≤ m) :
    Nonempty ((embed K h e).polyhedron ≃ₜ K.Realization) := by
  have hK : K.IsFinite := Set.toFinite _
  obtain ⟨b,_⟩ := subdivisionHomeomorphism K hK 2
  have : Finite K.barycentricSubdivision.Simplex := (finite_subdivision K hK).to_subtype
  let _ := Fintype.ofFinite K.barycentricSubdivision.Simplex
  have : CompactSpace (twice K).Realization :=
    ⟨finiteRealization_compact _ (finite_subdivision _ (finite_subdivision K hK))⟩
  let g := ((continuous_ev _).isClosedEmbedding (eval_injective (K := K) e)).isEmbedding.toHomeomorph
  exact ⟨((Homeomorph.setCongr (poly_eq (K := K) e h)).trans g.symm).trans b⟩

end Poly

def FinitePolyhedralType (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (V : Type) (_ : Fintype V) (K : Poly.ASC V), Nonempty (HomotopyEquiv K.Realization X)

theorem of_finitePolyhedralType
    (h : ∀ X : TopCat.{u}, ThomFamily.FiniteCW X → FinitePolyhedralType X) :
    regularNeighborhood.{u} := by
  apply of_embeddings
  intro X hx
  obtain ⟨V,_,K,⟨b⟩⟩ := h X hx
  refine ⟨Fintype.card V + 2,?_⟩
  intro m hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin m) by rw [Fintype.card_fin]; omega)
  obtain ⟨a⟩ := Poly.poly_homeo (K := K) e hm
  exact ⟨Poly.embed K hm e,⟨a.toHomotopyEquiv.trans b⟩⟩

namespace Attach
open P202.Attachments
open scoped unitInterval
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {n : ℕ}

abbrev One (a : C(Sphere n,X)) := Attached (fun _ : Unit => n) (fun _ => a)
abbrev inc (a : C(Sphere n,X)) : C(X, One a) :=
  inclusion (fun _ : Unit => n) (fun _ => a)
abbrev disk (a : C(Sphere n,X)) : C(Disk n, One a) :=
  cell (fun _ : Unit => diskBoundary n) (fun _ => a) ()

def push (a : C(Sphere n,X)) (f : C(X,Y)) : C(One a,One (f.comp a)) :=
  descend _ _ ((inc _).comp f) (fun _ => disk _) (fun _ z =>
    (cell_boundary (fun _ : Unit => diskBoundary n) (fun _ => f.comp a) () z).symm)

def Invertible (f : C(X,Y)) : Prop :=
  ∃ g : C(Y,X), (g.comp f).Homotopic (.id _) ∧ (f.comp g).Homotopic (.id _)

theorem Invertible.hequiv {f : C(X,Y)} (h : Invertible f) : Nonempty (X ≃ₕ Y) := by
  obtain ⟨g,l,r⟩ := h
  exact ⟨⟨f,g,l,r⟩⟩

theorem Invertible.comp {f : C(X,Y)} {g : C(Y,Z)} (hg : Invertible g) (hf : Invertible f) :
    Invertible (g.comp f) := by
  obtain ⟨u,l,r⟩ := hf
  obtain ⟨v,s,t⟩ := hg
  refine ⟨u.comp v,?_,?_⟩
  · exact ((Homotopic.refl u).comp (s.comp (Homotopic.refl f))).trans l
  · exact ((Homotopic.refl g).comp (r.comp (Homotopic.refl v))).trans t

theorem Invertible.congr {f g : C(X,Y)} (h : Invertible f) (e : f.Homotopic g) :
    Invertible g := by
  obtain ⟨u,l,r⟩ := h
  exact ⟨u,((Homotopic.refl u).comp e.symm).trans l,(e.symm.comp (Homotopic.refl u)).trans r⟩

theorem Invertible.middle {T : Type*} [TopologicalSpace T]
    (f : C(X,Y)) (g : C(Y,Z)) (k : C(Z,T))
    (hg : Invertible (g.comp f)) (hk : Invertible (k.comp g)) : Invertible g := by
  obtain ⟨u,_,r⟩ := hg
  obtain ⟨v,l,_⟩ := hk
  let a := v.comp k
  let b := f.comp u
  have he : a.Homotopic b :=
    ((Homotopic.refl a).comp r.symm).trans (l.comp (Homotopic.refl b))
  exact ⟨a,l,((Homotopic.refl g).comp he).trans r⟩

theorem sameBase (a b : C(Sphere n,X)) (h : a.Homotopic b) :
    Nonempty (One a ≃ₕ One b) := by
  obtain ⟨H⟩ := h
  let E := homotopicAttachmentEquivalence (fun _ : Unit => n) (fun _ => a) (fun _ => b)
    (fun _ => H)
  exact ⟨⟨E.forward,E.backward,⟨E.left.toHomotopy⟩,⟨E.right.toHomotopy⟩⟩⟩

theorem push_id (a : C(Sphere n,X)) (f : C(X,X)) (h : f.Homotopic (.id _)) :
    Invertible (push a f) := by
  obtain ⟨H⟩ := h
  let N := fun _ : Unit => n
  let A := fun _ : Unit => a
  let B := fun _ : Unit => f.comp a
  let L := fun _ : Unit => (H.compContinuousMap a).toContinuousMap
  let b := endEquivalence N L 0 B (fun _ z => H.map_zero_left (a z)) (fun _ => collapseZero n)
  let d := endEquivalence N L 1 A (fun _ z => H.map_one_left (a z)) (fun _ => collapseOne n)
  have e : d.forward.Homotopic (b.forward.comp (push a f)) := by
    apply Homotopic.symm
    let F := descendFamily (fun _ : Unit => diskBoundary n) A
      ((trackBase N L).comp H.toContinuousMap) (fun j => trackCell N L j)
      (fun t j z => (cell_boundary (fun _ => cylinderBoundary n) L j (t,z)).symm)
    refine ⟨⟨F,?_,?_⟩⟩
    · intro p
      refine Quot.inductionOn p ?_
      rintro (x|⟨⟨⟩,y⟩)
      · exact congrArg (trackBase N L) (H.map_zero_left x)
      · rfl
    · intro p
      refine Quot.inductionOn p ?_
      rintro (x|⟨⟨⟩,y⟩)
      · exact congrArg (trackBase N L) (H.map_one_left x)
      · rfl
  have hd : Invertible d.forward := ⟨d.backward,⟨d.left.toHomotopy⟩,⟨d.right.toHomotopy⟩⟩
  have hb : Invertible b.backward := ⟨b.forward,⟨b.right.toHomotopy⟩,⟨b.left.toHomotopy⟩⟩
  exact (hb.comp (hd.congr e)).congr ((show (b.backward.comp b.forward).Homotopic (.id _)
    from ⟨b.left.toHomotopy⟩).comp (Homotopic.refl (push a f)))

theorem push_comp (a : C(Sphere n,X)) (f : C(X,Y)) (g : C(Y,Z)) :
    (push (f.comp a) g).comp (push a f) = push a (g.comp f) := by
  apply hom_ext (fun _ : Unit => diskBoundary n) (fun _ => a)
  · intro x; rfl
  · rintro ⟨⟩ x; rfl

theorem changeBase (a : C(Sphere n,X)) (b : X ≃ₕ Y) :
    Nonempty (One a ≃ₕ One (b.toFun.comp a)) := by
  let c := b.toFun.comp a
  let d := b.invFun.comp c
  have h := Invertible.middle (push a b.toFun) (push c b.invFun) (push d b.toFun)
    (by unfold c; rw [push_comp]; exact push_id _ _ b.left_inv)
    (by unfold d; rw [push_comp]; exact push_id _ _ b.right_inv)
  obtain ⟨u⟩ := h.hequiv
  obtain ⟨v⟩ := sameBase d a (b.left_inv.comp (Homotopic.refl a))
  exact ⟨(u.trans v).symm⟩

theorem cases_one (a : C(Sphere n,X)) (p : One a) :
    (∃ x, p = inc a x) ∨ ∃ z : Disk n, ‖z.val‖ < 1 ∧ p = disk a z := by
  refine Quot.inductionOn p ?_
  rintro (x|⟨⟨⟩,z⟩)
  · exact .inl ⟨x,rfl⟩
  have h : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  rcases h.eq_or_lt with he|hl
  · let v : Sphere n := ⟨z.val,by simpa using he⟩
    exact .inl ⟨a v,cell_boundary (fun _ : Unit => diskBoundary n) (fun _ => a) () v⟩
  · exact .inr ⟨z,hl,rfl⟩

theorem recognize [CompactSpace X] [T2Space Y]
    (a : C(Sphere n,X)) (b : C(X,Y)) (c : C(Disk n,Y))
    (bd : ∀ z, b (a z) = c (boundaryInclusion n z))
    (hb : Function.Injective b)
    (hd : ∀ z : Disk n, ‖z.val‖ < 1 → c z ∉ range b)
    (hc : ∀ z w : Disk n, ‖z.val‖ < 1 → ‖w.val‖ < 1 → c z = c w → z = w)
    (hs : ∀ y, y ∈ range b ∨ y ∈ range c) : Nonempty (One a ≃ₜ Y) := by
  let f : C(One a,Y) := descend (fun _ : Unit => diskBoundary n) (fun _ => a)
    b (fun _ => c) (fun _ => bd)
  have hi : Function.Injective f := by
    intro p q h
    rcases cases_one a p with ⟨x,rfl⟩|⟨z,hz,rfl⟩ <;>
      rcases cases_one a q with ⟨y,rfl⟩|⟨w,hw,rfl⟩
    · exact congrArg (inc a) (hb h)
    · exact (hd w hw ⟨x,h⟩).elim
    · exact (hd z hz ⟨y,h.symm⟩).elim
    · exact congrArg (disk a) (hc z w hz hw h)
  have sur : Function.Surjective f := by
    intro y
    rcases hs y with ⟨x,rfl⟩|⟨z,rfl⟩
    · exact ⟨inc a x,rfl⟩
    · exact ⟨disk a z,rfl⟩
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace (One a) := by
    constructor
    have hu : (univ : Set (One a)) = range (inc a) ∪ range (disk a) := by
      apply Eq.symm
      apply eq_univ_of_forall
      intro p
      rcases cases_one a p with ⟨x,rfl⟩|⟨z,_,rfl⟩
      · exact .inl (mem_range_self _)
      · exact .inr (mem_range_self _)
    rw [hu]
    exact (isCompact_range (inc a).continuous).union (isCompact_range (disk a).continuous)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,sur⟩) f.continuous⟩


def SimplicialAttachment : Prop :=
  ∀ {V : Type} [Fintype V] (K : Poly.ASC V) (n : ℕ) (a : C(Sphere n,K.Realization)),
    FinitePolyhedralType (One a)

theorem extendType (h : SimplicialAttachment) (hx : FinitePolyhedralType X)
    (a : C(Sphere n,X)) : FinitePolyhedralType (One a) := by
  obtain ⟨V,_,K,⟨b⟩⟩ := hx
  obtain ⟨e⟩ := changeBase a b.symm
  obtain ⟨W,hW,L,⟨d⟩⟩ := h K n (b.invFun.comp a)
  exact ⟨W,hW,L,⟨d.trans e.symm⟩⟩

theorem emptyType [IsEmpty X] : FinitePolyhedralType X := by
  let K : Poly.ASC Empty := ⟨∅,by simp,by simp⟩
  have : IsEmpty K.Realization := ⟨fun x => x.2⟩
  exact ⟨Empty,inferInstance,K,⟨Homeomorph.empty.toHomotopyEquiv⟩⟩

variable [CWStructure X]

abbrev Cells (X : Type*) [TopologicalSpace X] [CWStructure X] := Σ n, Cell X n
def part (s : Finset (Cells X)) := ⋃ i ∈ s, openCell X i.1 i.2
def Initial (s : Finset (Cells X)) : Prop :=
  ∀ i ∈ s, ∀ j : Cells X, j.1 < i.1 → j ∈ s

private theorem part_step (h : SimplicialAttachment) (s : Finset (Cells X))
    (c : Cell X n) (ha : (⟨n,c⟩ : Cells X) ∉ s)
    (hl : ∀ j : Cells X, j.1 < n → j ∈ s)
    (hs : IsCompact (part s) ∧ FinitePolyhedralType (part s)) :
    IsCompact (part s ∪ openCell X n c) ∧ FinitePolyhedralType ↥(part s ∪ openCell X n c) := by
  let S := part s
  let T := S ∪ openCell X n c
  let f := characteristic X n c
  have hb (z : Sphere n) : f (boundaryInclusion n z) ∈ S := by
    have hz := CWStructure.boundary_lands n c (mem_univ z)
    obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion₂.mpr ⟨⟨k,i⟩,hl _ hk,hi⟩
  have ho (z : Disk n) (hz : ‖z.val‖ < 1) : f z ∈ openCell X n c :=
    ⟨⟨z.val,by simpa using hz⟩,rfl⟩
  have ht (z : Disk n) : f z ∈ T := by
    have hle : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
    rcases hle.eq_or_lt with he|he
    · exact Or.inl (hb ⟨z.val,by simpa using he⟩)
    · exact Or.inr (ho z he)
  let a : C(Sphere n,S) :=
    ⟨fun z => ⟨_,hb z⟩,(f.continuous.comp (diskBoundary n).continuous).subtype_mk _⟩
  let b : C(S,T) := ⟨Set.inclusion subset_union_left,continuous_inclusion _⟩
  let d : C(Disk n,T) := ⟨fun z => ⟨_,ht z⟩,f.continuous.subtype_mk _⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs.1
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have sur (y : T) : y ∈ range b ∨ y ∈ range d := by
    rcases y.property with hy|⟨p,hp⟩
    · exact Or.inl ⟨⟨_,hy⟩,rfl⟩
    · exact Or.inr ⟨interiorInclusion n p,Subtype.ext hp⟩
  have hdis (z : Disk n) (hz : ‖z.val‖ < 1) : d z ∉ range b := by
    rintro ⟨x,hx⟩
    have hmem : (d z).val ∈ S := hx ▸ (show (b x).val ∈ S from x.property)
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hmem
    have e : (⟨n,c⟩ : Cells X) = i :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ (ho z hz) hxi
    exact ha (e.symm ▸ hi)
  have hinj (z w : Disk n) (hz : ‖z.val‖ < 1) (hw : ‖w.val‖ < 1)
      (he : d z = d w) : z = w := by
    let p : OpenDisk n := ⟨z.val,by simpa using hz⟩
    let q : OpenDisk n := ⟨w.val,by simpa using hw⟩
    have e : p = q := (CWStructure.interior_embedding n c).injective
      (congrArg (fun t : T => t.val) he)
    exact Subtype.ext (congrArg (fun p : OpenDisk n => p.val) e)
  obtain ⟨u⟩ := recognize a b d (fun _ => rfl) (fun _ _ he =>
    Subtype.ext (congrArg (fun t : T => t.val) he)) hdis hinj sur
  obtain ⟨V,hV,K,⟨e⟩⟩ := extendType h hs.2 a
  refine ⟨?_,V,hV,K,⟨e.trans u.toHomotopyEquiv⟩⟩
  apply isCompact_iff_compactSpace.mpr
  constructor
  have he : (univ : Set T) = range b ∪ range d := (eq_univ_of_forall sur).symm
  rw [he]
  exact (isCompact_range b.continuous).union (isCompact_range d.continuous)

theorem part_type (h : SimplicialAttachment) (s : Finset (Cells X)) (hs : Initial s) :
    IsCompact (part s) ∧ FinitePolyhedralType (part s) := by
  classical
  induction s using Finset.strongInductionOn
  case _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · rw [show part (∅ : Finset (Cells X)) = ∅ by simp [part]]
      exact ⟨isCompact_empty,emptyType⟩
    obtain ⟨⟨n,c⟩,hc,hmax⟩ := s.exists_max_image Sigma.fst hn
    let i : Cells X := ⟨n,c⟩
    have hl (j : Cells X) (hj : j.1 < n) : j ∈ s.erase i :=
      Finset.mem_erase.mpr ⟨fun e => hj.ne (congrArg Sigma.fst e),hs i hc j hj⟩
    have hi : Initial (s.erase i) := fun k hk j hj =>
      hl j (hj.trans_le (hmax k (Finset.mem_of_mem_erase hk)))
    have he : part s = part (s.erase i) ∪ openCell X n c := by
      calc
        _ = part (insert i (s.erase i)) := congrArg part (Finset.insert_erase hc).symm
        _ = _ := by
          have ha (t : Finset (Cells X)) : part (insert i t) = part t ∪ openCell X n c := by
            simp [part,i,union_comm]
          exact ha _
    rw [he]
    exact part_step h _ c (Finset.notMem_erase _ _) hl (ih _ (Finset.erase_ssubset hc) hi)

theorem finite_type [Finite (Cells X)] (h : SimplicialAttachment) : FinitePolyhedralType X := by
  let _ := Fintype.ofFinite (Cells X)
  have he : part (Finset.univ : Finset (Cells X)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,c,hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c by
      rw [CWStructure.cover]; trivial)
    exact mem_iUnion₂.mpr ⟨⟨n,c⟩,Finset.mem_univ _,hx⟩
  have hp := (part_type h (Finset.univ : Finset (Cells X)) (fun _ _ _ _ => Finset.mem_univ _)).2
  rw [he] at hp
  obtain ⟨V,hV,K,⟨e⟩⟩ := hp
  exact ⟨V,hV,K,⟨e.trans (Homeomorph.Set.univ X).toHomotopyEquiv⟩⟩

end Attach
namespace Build
open Poly Attach
open scoped Classical unitInterval
open P202.Cellular.AbstractSimplicialComplex
variable {V W : Type} {L : ASC W} {K : ASC V}

variable [DecidableEq V] [DecidableEq W]
def Sends (L : ASC W) (K : ASC V) (f : W → V) :=
  ∀ s ∈ L.simplices, s.image f ∈ K.simplices

def act [Finite V] (f : W → V) (h : Sends L K f) : C(L.Realization,K.Realization) where
  toFun p := ⟨p.1.map f,by
    rw [Convexity.StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg p.1.nonneg]
    exact h _ p.2⟩
  continuous_toFun := by
    apply (finiteRealization_coordinateEmbedding K (Set.toFinite _)).continuous_iff.mpr
    apply continuous_pi
    intro v
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ v).comp
      ((Convexity.StdSimplex.continuous_map ℝ f).comp (continuous_realization_coordinates L))

omit [DecidableEq W] in
theorem act_injective [Finite V] {f : W → V} (h : Sends L K f)
    (hf : Function.Injective f) : Function.Injective (act f h) := by
  intro p q he
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  apply Finsupp.mapDomain_injective hf
  exact congrArg (fun x : K.Realization => x.1.weights) he

def blend (p q : Convexity.StdSimplex ℝ V) (t : I) :=
  Convexity.convexCombPair (1 - t.val) t.val (sub_nonneg.mpr t.property.2)
    t.property.1 (by ring) p q

theorem blend_support (p q : Convexity.StdSimplex ℝ V) (t : I) :
    (blend p q t).weights.support ⊆ p.weights.support ∪ q.weights.support := by
  rw [blend,Convexity.StdSimplex.weights_convexCombPair]
  exact Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)

theorem paths [Finite V] (g : C(K.Realization,K.Realization))
    (h : ∀ p, (p.1.weights.support ∪ (g p).1.weights.support) ∈ K.simplices) :
    (ContinuousMap.id _).Homotopic g := by
  let H (z : I × K.Realization) : K.Realization :=
    ⟨blend z.2.1 (g z.2).1 z.1, K.face (h z.2) (blend_support _ _ _) (Convexity.StdSimplex.support_weights_nonempty _)⟩
  refine ⟨⟨⟨H,?_⟩,?_,?_⟩⟩
  · apply (finiteRealization_coordinateEmbedding K (Set.toFinite _)).continuous_iff.mpr
    apply continuous_pi
    intro v
    change Continuous (fun z : I × K.Realization => (blend z.2.1 (g z.2).1 z.1).weights v)
    simp only [blend,Convexity.StdSimplex.weights_convexCombPair,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul]
    have h := continuous_realization_weight K v
    exact ((continuous_const.sub continuous_fst.subtype_val).mul (h.comp continuous_snd)).add
      (continuous_fst.subtype_val.mul (h.comp (g.continuous.comp continuous_snd)))
  · intro p
    apply Subtype.ext
    change blend p.1 (g p).1 0 = p.1
    simp [blend]
  · intro p
    apply Subtype.ext
    change blend p.1 (g p).1 1 = (g p).1
    simp [blend]

def proj (f : W → V) : W ⊕ V → V := Sum.elim f id

def cyl (L : ASC W) (K : ASC V) (f : W → V) : ASC (W ⊕ V) where
  simplices := {s | s.Nonempty ∧ s.image (proj f) ∈ K.simplices ∧
    (∀ w, Sum.inl w ∈ s → False) ∨ s.Nonempty ∧ s.image (proj f) ∈ K.simplices ∧
    ∃ t ∈ L.simplices, ∀ w, Sum.inl w ∈ s → w ∈ t}
  nonempty _ h := h.elim And.left And.left
  face := by
    intro s t hs ht hn
    have h := K.face (hs.elim (fun h => h.2.1) (fun h => h.2.1))
      (Finset.image_mono (proj f) ht) (hn.image _)
    rcases hs with ⟨_,_,a⟩|⟨_,_,u,hu,b⟩
    · exact Or.inl ⟨hn,h,fun w hw => a w (ht hw)⟩
    · exact Or.inr ⟨hn,h,u,hu,fun w hw => b w (ht hw)⟩

theorem left {f : W → V} (h : Sends L K f) : Sends L (cyl L K f) Sum.inl := by
  intro s hs
  refine Or.inr ⟨(L.nonempty _ hs).image _,?_,s,hs,fun w hw => by simpa using hw⟩
  rw [Finset.image_image]
  exact h _ hs

theorem right (L : ASC W) (K : ASC V) (f : W → V) : Sends K (cyl L K f) Sum.inr := by
  intro s hs
  refine Or.inl ⟨(K.nonempty _ hs).image _,?_,by simp⟩
  rw [Finset.image_image]
  change s.image id ∈ K.simplices
  simpa using hs

omit [DecidableEq W] in
theorem retract (L : ASC W) (K : ASC V) (f : W → V) : Sends (cyl L K f) K (proj f) :=
  fun _ hs => hs.elim (fun h => h.2.1) (fun h => h.2.1)

variable [Finite V] [Finite W]

def cylEquiv (L : ASC W) (K : ASC V) (f : W → V) :
    HomotopyEquiv (cyl L K f).Realization K.Realization where
  toFun := act _ (retract L K f)
  invFun := act _ (right L K f)
  right_inv := by
    have he : (act _ (retract L K f)).comp (act _ (right L K f)) = .id _ := by
      ext p : 1
      apply Subtype.ext
      change (p.1.map Sum.inr).map (proj f) = p.1
      rw [Convexity.StdSimplex.map_map]
      exact p.1.map_id
    rw [he]
  left_inv := by
    apply Homotopic.symm
    apply paths
    intro p
    let s := p.1.weights.support
    let t := s.image (proj f)
    have hs := p.2
    change s ∪ ((p.1.map (proj f)).map Sum.inr).weights.support ∈ (cyl L K f).simplices
    rw [Convexity.StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg
      (p.1.map (proj f)).nonneg,Convexity.StdSimplex.weights_map,
      Finsupp.support_mapDomain_of_nonneg p.1.nonneg]
    have ht : (s ∪ t.image Sum.inr).image (proj f) ∈ K.simplices := by
      rw [Finset.image_union,Finset.image_image]
      change t ∪ t.image id ∈ K.simplices
      simpa [t,s] using (retract L K f _ hs)
    have hn : (s ∪ t.image (Sum.inr : V → W ⊕ V)).Nonempty :=
      p.1.support_weights_nonempty.mono Finset.subset_union_left
    rcases hs with ⟨_,_,a⟩|⟨_,_,u,hu,b⟩
    · exact Or.inl ⟨hn,ht,fun w hw => a w (by simpa [s] using hw)⟩
    · exact Or.inr ⟨hn,ht,u,hu,fun w hw => b w (by simpa [s] using hw)⟩

def apexPt (V : Type) : Convexity.StdSimplex ℝ (Option V) := .single none

def cone (L : ASC W) (K : ASC V) (j : W → V) : ASC (Option V) where
  simplices := {s | s.Nonempty ∧ ((∃ t ∈ K.simplices, s ⊆ t.image some) ∨
    ∃ t : Finset W, (t = ∅ ∨ t ∈ L.simplices) ∧ s ⊆ insert none (t.image (some ∘ j)))}
  nonempty _ h := h.1
  face := by
    intro s t hs ht hn
    refine ⟨hn,?_⟩
    rcases hs.2 with ⟨u,hu,h⟩|⟨u,hu,h⟩
    · exact Or.inl ⟨u,hu,ht.trans h⟩
    · exact Or.inr ⟨u,hu,ht.trans h⟩

omit [DecidableEq W] [Finite V] [Finite W] in
theorem baseSends (L : ASC W) (K : ASC V) (j : W → V) :
    Sends K (cone L K j) some :=
  fun s h => ⟨(K.nonempty s h).image _,Or.inl ⟨s,h,Finset.Subset.rfl⟩⟩

variable (K) (j : W → V)

def tip (L : ASC W) : (cone L K j).Realization :=
  ⟨apexPt V,by
    refine ⟨Convexity.StdSimplex.support_weights_nonempty _,Or.inr ⟨∅,Or.inl rfl,?_⟩⟩
    simp [apexPt,Convexity.StdSimplex.weights_single]⟩

def ray : C(I × L.Realization,(cone L K j).Realization) where
  toFun z := ⟨blend (apexPt V) (z.2.1.map (some ∘ j)) z.1,by
    refine ⟨Convexity.StdSimplex.support_weights_nonempty _,Or.inr
      ⟨_,Or.inr z.2.2,(blend_support _ _ _).trans ?_⟩⟩
    rw [Convexity.StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg z.2.1.nonneg]
    simp [apexPt,Convexity.StdSimplex.weights_single]⟩
  continuous_toFun := by
    apply (finiteRealization_coordinateEmbedding _ (Set.toFinite _)).continuous_iff.mpr
    apply continuous_pi
    intro v
    change Continuous (fun z : I × L.Realization =>
      (blend (apexPt V) (z.2.1.map (some ∘ j)) z.1).weights v)
    simp only [blend,Convexity.StdSimplex.weights_convexCombPair,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul]
    exact ((continuous_const.sub continuous_fst.subtype_val).mul continuous_const).add
      (continuous_fst.subtype_val.mul ((Convexity.StdSimplex.continuous_weights_apply ℝ v).comp
        ((Convexity.StdSimplex.continuous_map ℝ _).comp
          ((continuous_realization_coordinates L).comp continuous_snd))))

omit [DecidableEq W] [Finite W] in
theorem ray_zero (p : L.Realization) : ray K j (0,p) = tip K j L := by
  apply Subtype.ext
  change blend _ _ 0 = _
  simp [blend,tip]

theorem ray_one (hj : Sends L K j) (p : L.Realization) :
    ray K j (1,p) = act _ (baseSends L K j) (act _ hj p) := by
  apply Subtype.ext
  change blend _ _ 1 = (p.1.map j).map some
  simp [blend, Convexity.StdSimplex.map_map, Function.comp_def]

theorem base_weight (p : K.Realization) :
    (act _ (baseSends L K j) p).1.weights none = 0 := by
  change (p.1.map some).weights none = 0
  by_contra hn
  have hs := Finsupp.mem_support_iff.mpr hn
  rw [Convexity.StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg p.1.nonneg] at hs
  simp at hs

omit [DecidableEq W] [Finite W] in
theorem ray_weight (t : I) (p : L.Realization) :
    (ray K j (t,p)).1.weights none = 1 - t.val := by
  have he : (p.1.map (some ∘ j)).weights none = 0 := by
    by_contra hn
    have hs := Finsupp.mem_support_iff.mpr hn
    rw [Convexity.StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg p.1.nonneg] at hs
    simp at hs
  change (blend _ _ t).weights none = _
  rw [blend,Convexity.StdSimplex.weights_convexCombPair,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,he]
  simp [apexPt]


omit [DecidableEq W] [Finite W] in
theorem ray_inj (hj : Function.Injective j) (t : I) (ht : t.val ≠ 0)
    {p q : L.Realization} (h : ray K j (t,p) = ray K j (t,q)) : p = q := by
  have he := congrArg (fun x : (cone L K j).Realization => x.1.weights) h
  change (blend _ _ t).weights = (blend _ _ t).weights at he
  rw [blend,blend,Convexity.StdSimplex.weights_convexCombPair,
    Convexity.StdSimplex.weights_convexCombPair] at he
  have h' := add_left_cancel he
  have hi := (Option.some_injective V).comp hj
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  apply Finsupp.mapDomain_injective hi
  exact (smul_right_injective _ ht) h'

variable {K}
omit [DecidableEq W] [Finite W] in
private theorem normalize {U : Type} [DecidableEq U] {B : ASC W}
    (p : Convexity.StdSimplex ℝ U) (f : W → U) (hf : Function.Injective f)
    {t : Finset W} (ht : t ∈ B.simplices)
    (hs : ∀ i, f i ∈ p.weights.support → i ∈ t)
    {r : ℝ} (hr : 0 < r) (htot : ∑ i ∈ t, p.weights (f i) = r) :
    ∃ q : B.Realization, ∀ i, r * q.1.weights i = p.weights (f i) := by
  let w := r⁻¹ • Finsupp.comapDomain f p.weights hf.injOn
  have he (i) : w i = r⁻¹ * p.weights (f i) := rfl
  have hw : w.support ⊆ t := by
    intro i hi
    apply hs
    rw [Finsupp.mem_support_iff]
    intro h
    exact Finsupp.mem_support_iff.mp hi (by rw [he,h,mul_zero])
  let q : Convexity.StdSimplex ℝ W := ⟨w,by
    intro i
    exact mul_nonneg (inv_pos.mpr hr).le (p.nonneg (f i)),by
    rw [Finsupp.sum_of_support_subset _ hw _ (by simp)]
    change ∑ i ∈ t, w i = 1
    simp only [he,← Finset.mul_sum,htot,inv_mul_cancel₀ hr.ne']⟩
  refine ⟨⟨q,B.face ht hw q.support_weights_nonempty⟩,fun i => ?_⟩
  exact mul_inv_cancel_left₀ hr.ne' _

private theorem unmap {U : Type} [DecidableEq U] {B : ASC W} (p : Convexity.StdSimplex ℝ U)
    (f : W → U) (hf : Function.Injective f) {t : Finset W} (ht : t ∈ B.simplices)
    (hs : p.weights.support ⊆ t.image f) :
    ∃ q : B.Realization, q.1.map f = p := by
  have h := p.total
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp),Finset.sum_image hf.injOn] at h
  obtain ⟨q,hq⟩ := normalize p f hf ht
    (fun i hi => by
      obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (hs hi)
      exact hf e ▸ hx) zero_lt_one h
  refine ⟨q,Convexity.StdSimplex.ext ?_⟩
  rw [Convexity.StdSimplex.weights_map]
  have he : q.1.weights = Finsupp.comapDomain f p.weights hf.injOn := by
    ext i
    simpa using hq i
  rw [he,Finsupp.mapDomain_comapDomain f hf]
  exact fun _ hi => by obtain ⟨i,_,e⟩ := Finset.mem_image.mp (hs hi); exact ⟨i,e⟩

variable (K)
theorem cover (hj : Function.Injective j) (p : (cone L K j).Realization) :
    p ∈ range (act _ (baseSends L K j)) ∨ p = tip K j L ∨
      ∃ t : I, ∃ q : L.Realization, p = ray K j (t,q) := by
  rcases p.2.2 with ⟨s,hs,hm⟩|⟨s,hs,hm⟩
  · obtain ⟨q,hq⟩ := unmap p.1 some (Option.some_injective V) hs hm
    exact Or.inl ⟨q,Subtype.ext hq⟩
  right
  let f := some ∘ j
  have hi : Function.Injective f := (Option.some_injective V).comp hj
  let r := ∑ i ∈ s, p.1.weights (f i)
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => p.1.nonneg _
  have he : p.1.weights none + r = 1 := by
    have h := p.1.total
    rw [Finsupp.sum_of_support_subset _ hm _ (by simp),Finset.sum_insert (by simp),
      Finset.sum_image hi.injOn] at h
    exact h
  have hsub (i : W) (hi' : f i ∈ p.1.weights.support) : i ∈ s := by
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp (hm hi')).resolve_left (by simp [f]))
    exact hi e ▸ hk
  rcases hr.eq_or_lt with hr|hr
  · left
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    change p.1.weights = (apexPt V).weights
    ext v
    by_cases hv : v = none
    · subst v
      simp [apexPt,← hr] at he ⊢
      exact he
    · have hv' : p.1.weights v = 0 := by
        by_contra hn
        obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp
          ((Finset.mem_insert.mp (hm (Finsupp.mem_support_iff.mpr hn))).resolve_left hv)
        exact (ne_of_lt (show 0 < r from Finset.sum_pos' (fun i _ => p.1.weights_nonneg (f i))
          ⟨i,hi',lt_of_le_of_ne (p.1.weights_nonneg _) (Ne.symm hn)⟩)) hr
      simp [hv',apexPt,Ne.symm hv]
  · right
    have hs' : s ∈ L.simplices := hs.resolve_left fun h => by simp [r,h] at hr
    obtain ⟨q,hq⟩ := normalize p.1 f hi hs' hsub hr rfl
    let t : I := ⟨r,hr.le, (le_add_of_nonneg_left (p.1.nonneg none)).trans he.le⟩
    refine ⟨t,q,?_⟩
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext v
    by_cases hv : v = none
    · subst v
      exact (show p.1.weights none = 1 - t.val from eq_sub_of_add_eq he).trans
        (ray_weight K j t q).symm
    change p.1.weights v = (blend (apexPt V) (q.1.map f) t).weights v
    rw [blend,Convexity.StdSimplex.weights_convexCombPair,Finsupp.add_apply,
      Finsupp.smul_apply,Finsupp.smul_apply,Convexity.StdSimplex.weights_map]
    have hz : (apexPt V).weights v = 0 := by simp [apexPt,Ne.symm hv]
    rw [hz,smul_zero,zero_add,smul_eq_mul]
    by_cases h : v ∈ range f
    · obtain ⟨i,rfl⟩ := h
      rw [Finsupp.mapDomain_apply_of_injective hi]
      exact (hq i).symm
    · have h0 : p.1.weights v = 0 := by
        by_contra hn
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp
          ((Finset.mem_insert.mp (hm (Finsupp.mem_support_iff.mpr hn))).resolve_left hv)
        exact h ⟨i,hi⟩
      rw [h0,Finsupp.mapDomain_of_notMem_range _ _ h,mul_zero]

variable {n : ℕ}

abbrev Polar (n : ℕ) := Unit ⊕ I × Sphere n

def radial (n : ℕ) : C(Polar n,Disk n) := by
  let g (z : I × Sphere n) := z.1.val • z.2.val
  have hm (z : I × Sphere n) : g z ∈ Disk n := by
    simp only [Disk,Metric.mem_closedBall,dist_zero_right,g,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg z.1.property.1,mem_sphere_zero_iff_norm.mp z.2.property,mul_one]
    exact z.1.property.2
  exact ⟨Sum.elim (fun _ => ⟨0,by simp [Disk]⟩) (fun z => ⟨_,hm z⟩),
    continuous_sum_dom.mpr ⟨continuous_const,(show Continuous g by unfold g; fun_prop).subtype_mk _⟩⟩

theorem radial_norm (t : I) (s : Sphere n) : ‖(radial n (.inr (t,s))).val‖ = t.val := by
  change ‖t.val • s.val‖ = t.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
    mem_sphere_zero_iff_norm.mp s.property,mul_one]

theorem radial_surjective : Function.Surjective (radial n) := by
  intro z
  by_cases h : z.val = 0
  · exact ⟨.inl (),Subtype.ext h.symm⟩
  have ht := norm_pos_iff.mpr h
  let t : I := ⟨‖z.val‖,ht.le,by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩
  let s : Sphere n := ⟨‖z.val‖⁻¹ • z.val,by
    rw [mem_sphere_zero_iff_norm, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      inv_mul_cancel₀ ht.ne']⟩
  exact ⟨.inr (t,s),Subtype.ext (smul_inv_smul₀ ht.ne' z.val)⟩

def polarCone (e : Sphere n ≃ₜ L.Realization) : C(Polar n,(cone L K j).Realization) :=
  ⟨Sum.elim (fun _ => tip K j L) (fun z => ray K j (z.1,e z.2)),
    continuous_sum_dom.mpr ⟨continuous_const,by fun_prop⟩⟩

theorem radial_factors (e : Sphere n ≃ₜ L.Realization) :
    Function.FactorsThrough (polarCone K j e) (radial n) := by
  have hz (p : Polar n) (hp : ‖(radial n p).val‖ = 0) :
      polarCone K j e p = tip K j L := by
    rcases p with _ | ⟨t,s⟩
    · rfl
    rw [radial_norm] at hp
    obtain rfl : t = 0 := Subtype.ext hp
    exact ray_zero _ _ _
  intro p q h
  by_cases hn : ‖(radial n p).val‖ = 0
  · exact (hz p hn).trans (hz q (h ▸ hn)).symm
  have hn' : ‖(radial n q).val‖ ≠ 0 := h ▸ hn
  rcases p with _|⟨t,s⟩
  · exact (hn (norm_zero)).elim
  rcases q with _|⟨u,r⟩
  · exact (hn' (norm_zero)).elim
  have he := congrArg (fun x : Disk n => ‖x.val‖) h
  simp only [radial_norm] at he hn
  obtain rfl : t = u := Subtype.ext he
  have hsr : s = r := Subtype.ext ((smul_right_injective _ hn)
    (show t.val • s.val = t.val • r.val from congrArg Subtype.val h))
  rw [hsr]

theorem cone_disk (e : Sphere n ≃ₜ L.Realization) :
    ∃ d : C(Disk n,(cone L K j).Realization), ∀ p, d (radial n p) = polarCone K j e p := by
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h := (radial n).continuous.isClosedMap.isQuotientMap (radial n).continuous radial_surjective
  exact ⟨h.lift _ (radial_factors K j e),fun p => DFunLike.congr_fun
    (h.lift_comp _ (radial_factors K j e)) p⟩

theorem cone_type (hj : Function.Injective j) (hj' : Sends L K j)
    (e : Sphere n ≃ₜ L.Realization) :
    FinitePolyhedralType (One ((act j hj').comp e.toHomotopyEquiv.toFun)) := by
  have : CompactSpace K.Realization := ⟨finiteRealization_compact K (Set.toFinite _)⟩
  have : T2Space (cone L K j).Realization :=
    (finiteRealization_coordinateEmbedding _ (Set.toFinite _)).t2Space
  obtain ⟨d,hd⟩ := cone_disk K j e
  have wt (z : Disk n) : (d z).1.weights none = 1 - ‖z.val‖ := by
    obtain ⟨p,rfl⟩ := radial_surjective z
    rw [hd]
    rcases p with _|⟨t,s⟩
    · change (apexPt V).weights none = 1 - ‖(0 : EuclideanSpace ℝ (Fin n))‖
      simp [apexPt]
    · rw [radial_norm]
      exact ray_weight K j t (e s)
  have inj : Function.Injective d := by
    intro x y h
    have he : ‖x.val‖ = ‖y.val‖ := sub_right_injective
      ((wt x).symm.trans ((congrArg (fun p : (cone L K j).Realization => p.1.weights none) h).trans (wt y)))
    by_cases hn : ‖x.val‖ = 0
    · exact Subtype.ext ((norm_eq_zero.mp hn).trans (norm_eq_zero.mp (he.symm.trans hn)).symm)
    have hn' : ‖y.val‖ ≠ 0 := he ▸ hn
    obtain ⟨p,rfl⟩ := radial_surjective x
    obtain ⟨q,rfl⟩ := radial_surjective y
    rcases p with _|⟨t,s⟩
    · exact (hn norm_zero).elim
    rcases q with _|⟨u,r⟩
    · exact (hn' norm_zero).elim
    rw [hd,hd] at h
    simp only [radial_norm] at he hn
    obtain rfl : t = u := Subtype.ext he
    have hsr : s = r := e.injective (ray_inj K j hj t hn h)
    rw [hsr]
  have hbd (z : Sphere n) :
      act _ (baseSends L K j) (act j hj' (e z)) = d (boundaryInclusion n z) := by
    have he : boundaryInclusion n z = radial n (.inr (1,z)) := by
      apply Subtype.ext
      change z.val = (1 : ℝ) • z.val
      rw [one_smul]
    rw [he,hd]
    exact (ray_one K j hj' (e z)).symm
  have hdis (z : Disk n) (hz : ‖z.val‖ < 1) :
      d z ∉ range (act _ (baseSends L K j)) := by
    rintro ⟨p,hp⟩
    have h := wt z
    rw [← hp, base_weight] at h
    exact (sub_pos.mpr hz).ne h
  have hs (p : (cone L K j).Realization) :
      p ∈ range (act _ (baseSends L K j)) ∨ p ∈ range d := by
    rcases cover K j hj p with h|rfl|⟨t,q,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨_,hd (.inl ())⟩
    · obtain ⟨s,rfl⟩ := e.surjective q
      exact Or.inr ⟨_,hd (.inr (t,s))⟩
  obtain ⟨b⟩ := recognize ((act j hj').comp e.toHomotopyEquiv.toFun) (act _ (baseSends L K j)) d
    hbd (act_injective _ (Option.some_injective V)) hdis (fun _ _ _ _ he => inj he) hs
  exact ⟨Option V,Fintype.ofFinite _,cone L K j,⟨b.symm.toHomotopyEquiv⟩⟩

theorem simplicial_type {f : W → V} (hf : Sends L K f)
    (e : Sphere n ≃ₜ L.Realization) :
    FinitePolyhedralType (One ((act f hf).comp e.toHomotopyEquiv.toFun)) := by
  obtain ⟨U,hU,B,⟨b⟩⟩ := cone_type (cyl L K f) Sum.inl Sum.inl_injective (left hf) e
  obtain ⟨c⟩ := changeBase ((act Sum.inl (left hf)).comp e.toHomotopyEquiv.toFun) (cylEquiv L K f)
  have he : (cylEquiv L K f).toFun.comp ((act Sum.inl (left hf)).comp e.toHomotopyEquiv.toFun) =
      (act f hf).comp e.toHomotopyEquiv.toFun := by
    ext z : 1
    apply Subtype.ext
    change ((e z).1.map Sum.inl).map (proj f) = (e z).1.map f
    rw [Convexity.StdSimplex.map_map]
    rfl
  rw [he] at c
  exact ⟨U,hU,B,⟨b.trans c⟩⟩

omit [DecidableEq V] [DecidableEq W] in
theorem approximation_type (g : SimplicialMap L K)
    (hall : ∀ i, ({i} : Finset W) ∈ L.simplices)
    (e : Sphere n ≃ₜ L.Realization) :
    FinitePolyhedralType (One ((⟨g.realization,simplicialMap_continuous g⟩ :
      C(L.Realization,K.Realization)).comp e.toHomotopyEquiv.toFun)) := by
  let f (i : W) := g.vertex ⟨i,hall i⟩
  have hf : Sends L K f := by
    intro s hs
    have he : s.image f = (L.simplexVertices ⟨s,hs⟩).image g.vertex := by
      ext v
      rw [simplexVertices,Finset.map_eq_image,Finset.image_image]
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_attach _ _,rfl⟩
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩
    rw [he]
    exact g.map_simplex ⟨s,hs⟩
  have he : (⟨g.realization,simplicialMap_continuous g⟩ : C(L.Realization,K.Realization)) =
      act f hf := by
    ext p : 1
    apply Subtype.ext
    change (L.activeCoordinates p).map g.vertex = p.1.map f
    exact (Convexity.StdSimplex.map_map (L.activeCoordinates p) Subtype.val f).symm.trans
      (congrArg (Convexity.StdSimplex.map f) (activeCoordinates_map_val _ _))
  rw [he]
  exact simplicial_type K hf e

def boundary (n : ℕ) : ASC (Fin (n+1)) where
  simplices := {s | s.Nonempty ∧ s ≠ Finset.univ}
  nonempty _ h := h.1
  face := fun h hs hn => ⟨hn,fun he => h.2 (Finset.eq_univ_of_forall fun i =>
    hs (he.symm ▸ Finset.mem_univ i))⟩

theorem sphere_homeo (n : ℕ) : Nonempty (Sphere n ≃ₜ (boundary n).Realization) := by
  obtain ⟨d,hd⟩ := diskSimplexParametrization n
  have hm (x : Disk n) :
      (d x).weights.support ∈ (boundary n).simplices ↔ ‖x.val‖ = 1 := by
    have hle : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
    constructor
    · intro hx
      exact hle.eq_or_lt.resolve_right fun h =>
        hx.2 (Finset.eq_univ_of_forall fun i =>
          Finsupp.mem_support_iff.mpr ((hd x).mpr h i).ne')
    · refine fun h => ⟨(d x).support_weights_nonempty,fun he => h.not_lt ((hd x).mp ?_)⟩
      intro v
      exact ((d x).weights_nonneg v).lt_of_ne (Finsupp.mem_support_iff.mp
        (show v ∈ (d x).weights.support by rw [he]; exact Finset.mem_univ _)).symm
  let g (x : Sphere n) : (boundary n).Realization :=
    ⟨d (boundaryInclusion n x),(hm _).mpr (mem_sphere_zero_iff_norm.mp x.property)⟩
  have hc : Continuous g := by
    apply (finiteRealization_coordinateEmbedding _ (Set.toFinite _)).continuous_iff.mpr
    exact continuous_pi fun i => (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
      (d.continuous.comp (P202.Attachments.diskBoundary n).continuous)
  have hi : Function.Injective g := by
    intro p q h
    have he : boundaryInclusion n p = boundaryInclusion n q :=
      d.injective (congrArg (fun x : (boundary n).Realization => x.1) h)
    exact Subtype.ext (congrArg (fun x : Disk n => x.val) he)
  have hs : Function.Surjective g := by
    rintro ⟨p,hp⟩
    obtain ⟨x,rfl⟩ := d.surjective p
    exact ⟨⟨x.val,mem_sphere_zero_iff_norm.mpr ((hm x).mp hp)⟩,rfl⟩
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : T2Space (boundary n).Realization :=
    (finiteRealization_coordinateEmbedding _ (Set.toFinite _)).t2Space
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hi,hs⟩) hc⟩

theorem attach_complex : SimplicialAttachment := by
  intro V hV K n a
  obtain ⟨e⟩ := sphere_homeo n
  let f := a.comp e.symm.toHomotopyEquiv.toFun
  have hb : (boundary n).IsFinite := Set.toFinite _
  obtain ⟨N,hN⟩ := finiteSourceSimplicialApproximation (boundary n) K hb f
  obtain ⟨g,b,H,_,h0,h1⟩ := hN (N+1) (Nat.le_succ _)
  let L := (boundary n).Subdivision (N+1)
  let r := e.trans b.symm
  have hall : ∀ i, ({i} : Finset ((boundary n).iteratedComplex (N+1)).1) ∈ L.simplices := by
    intro i
    change ({i} : Finset ((boundary n).Subdivision N).Simplex) ∈
      ((boundary n).Subdivision N).barycentricSubdivision.simplices
    refine ⟨Finset.singleton_nonempty _,?_⟩
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hv]
    exact Or.inl Finset.Subset.rfl
  have : Finite ((boundary n).iteratedComplex (N+1)).1 :=
    (finite_iteratedSubdivision _ hb N).to_subtype
  let g' : C(L.Realization,K.Realization) := ⟨g.realization,simplicialMap_continuous g⟩
  have ht : FinitePolyhedralType (One (g'.comp r.toHomotopyEquiv.toFun)) :=
    approximation_type K g hall r
  have hom : a.Homotopic (g'.comp r.toHomotopyEquiv.toFun) := by
    refine ⟨⟨⟨fun z => H (r z.2,z.1),by fun_prop⟩,?_,fun x => h1 (r x)⟩⟩
    intro x
    change H (r x,0) = a x
    rw [h0]
    change a (e.symm (b (b.symm (e x)))) = a x
    rw [b.apply_symm_apply,e.symm_apply_apply]
  obtain ⟨u⟩ := sameBase _ _ hom
  obtain ⟨U,hU,B,⟨v⟩⟩ := ht
  exact ⟨U,hU,B,⟨v.trans u.symm⟩⟩
end Build

/-- The barycentric cut gives regular neighborhoods in every sufficiently
large ambient dimension, with the stated relative disk property. -/
theorem exists_regularNeighborhood : regularNeighborhood.{u} := by
  apply of_finitePolyhedralType
  intro X hx
  obtain ⟨cw,hfin⟩ := hx
  exact Attach.finite_type Build.attach_complex

end IndexGeometry.TOP08.RegularNeighborhood
