import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralOperations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush

noncomputable section
open Set MeasureTheory Filter TopologicalSpace A056.Geometry
open scoped NNReal ENNReal RealInnerProductSpace ContDiff Topology
namespace A056.PolyhedralPush
open PolyhedralOperations
variable {N q k : ℕ} {m : ℤ} {f : E N → E q} {L : ℝ≥0}

theorem cut : Spec.cut := by
  intro N q k f hf K T ht
  obtain ⟨C,_,hs,hm⟩ := finite_pieces ht
  refine (AddSubgroup.closure_le _).mpr ?_ hm
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨H,hH,cover⟩ := hf p.cell p.compact
  have poly := (Refinement.support p.chart p.full).1
  obtain ⟨D,tr,_,side,faces,_⟩ := Refinement.common (finite_singleton p.cell)
    (by rintro _ rfl; exact poly) hH
  obtain ⟨t,ht,full,eq⟩ := Refinement.oriented p.chart p.full tr.1.1
    (faces p.cell (mem_singleton _) _ ⟨poly.1.convex,IsExtreme.rfl⟩)
  rw [Piece.act,eq]
  apply AddSubgroup.sum_mem
  intro S hS
  have h : S ∈ Refinement.topCells D p.cell k := ht ▸ (show S ∈ (t : Set _) from hS)
  obtain ⟨v,hv,he⟩ := vertices (tr.2.1 S h.1) h.2.2
  have hc := (tr.1.2.1 S h.1).1.1.convex
  obtain ⟨x,hx⟩ := relativeInterior_nonempty S hc (tr.1.2.1 S h.1).2
  have hx' := intrinsicInterior_subset hx
  obtain ⟨R,hr,hxR,A,b,ha⟩ := cover x (h.2.1 hx')
  have ad : Adapted f v := by
    refine ⟨A,b,ha.mono ?_⟩
    rw [he]
    intro y hy
    refine ⟨h.2.1 hy,fun l hl => ?_⟩
    rcases side S h.1 l (hr hl) with a|a
    · exact a y hy
    obtain ⟨s,hs',hw⟩ :=
      (VariationalNotes.ConvexGeometry.mem_relativeInterior_iff_extendible S hc x hx').mp hx y hy
    have hz := a _ hw
    rw [inner_add_right,real_inner_smul_right,inner_sub_right] at hz
    by_contra! hy'
    have hn := mul_neg_of_pos_of_neg hs' (sub_neg.mpr ((hxR l hl).trans_lt hy'))
    linarith [hxR l hl]
  have aux (G : AddSubgroup (AmbientCurrent N k)) (hg : orderedSimplex v ∈ G) :
      polytopeCurrent p.chart (p.chart ⁻¹' S) ∈ G := by
    obtain ⟨g,P,Hg,eg,sg⟩ := SimplexStokes.identification v hv
    let r : Piece N k := ⟨p.chart,_,(full S hS).1⟩
    change r.act ∈ G
    rcases orientation r ⟨g,P,Hg⟩ ((full S hS).2.trans (eg.trans he).symm) with e|e <;>
      rw [e] <;> rcases sg with a|a <;> rw [a] at hg
    · exact hg
    · exact neg_mem_iff.mp hg
    · exact neg_mem hg
    · exact hg
  exact aux _ (AddSubgroup.subset_closure ⟨v,he.symm ▸ h.2.1.trans (hs p hp),ad,rfl⟩)

lemma normal (T : PolyhedralChain N m) : CompactNormal T.val :=
  ⟨(support_any T).1,(support_any T).2.1,
   (support_any (⟨_,boundary T.property⟩ : PolyhedralChain N (m-1))).2.1⟩

open SmoothManifolds.CornerData SmoothManifolds.SmoothSingularData
  SmoothManifolds.LocalStokesData SmoothManifolds.AmbientSimplexData

lemma param_mem (v : Fin (k+1) → E N) {t : E k} (ht : t ∈ parameterSimplex k) :
    simplexParam v t ∈ convexHull ℝ (range v) := by
  rw [← SimplexStokes.coord_image] at ht
  obtain ⟨x,hx,rfl⟩ := ht
  have e : simplexParam v (SimplexStokes.coord k x) = SimplexStokes.F v x := by
    rw [SimplexStokes.F,SimplexStokes.L_apply]; rfl
  rw [e,SimplexStokes.bary]
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _
    cases i using Fin.cases
    · exact sub_nonneg.mpr hx.2
    · exact hx.1 _
  · simp [Fin.sum_univ_succ, simplexBarycentric]
  · intro i _
    exact subset_convexHull ℝ _ (mem_range_self i)

lemma eval_all (v : Fin (k+1) → E N) (α : AmbientTest N k) :
    orderedSimplex v α = ∫ t in parameterSimplex k,
      α (simplexParam v t) (simplexEdges v) ∂euclideanVolume k := by
  by_cases h : LinearIndependent ℝ (simplexEdges v)
  · exact orderedSimplex_apply v h α
  rw [SimplexStokes.degenerate v h]
  have e (x : E N) : α x (simplexEdges v) = 0 :=
    (α x).toAlternatingMap.map_linearDependent _ h
  simp [e]

lemma bump {K : Set (E N)} (hk : IsCompact K) :
    ∃ χ : E N → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨χ,h,c,_,a,_⟩ := pullback_cutoff (U := ⊤) (f := @id (E N)) 0
    (α := fun _ => 0) hk (subset_univ _) contDiff_id.contDiffOn (fun _ _ => contDiffAt_const)
  exact ⟨χ,h,c,a⟩

theorem simplex : Spec.simplex := by
  intro N q k f L hf v had
  obtain ⟨A,b,he⟩ := had
  let g := fun y => b + A y
  let K := convexHull ℝ (range v)
  have hk : IsCompact K := (finite_range v).isCompact_convexHull ℝ
  have vert (i) : f (v i) = b + A (v i) := he (subset_convexHull ℝ _ (mem_range_self i))
  have edges : simplexEdges (f ∘ v) = A ∘ simplexEdges v := by
    funext i
    simp [simplexEdges,vert]
  have param (t : E k) : simplexParam (f ∘ v) t = g (simplexParam v t) := by
    simp [simplexParam,edges,vert,g,map_sum,add_assoc]
  have meas : MeasurableSet (parameterSimplex k) :=
    ((Set.finite_range (EuclideanSpace.basisFun (Fin k) ℝ)).insert 0).isCompact_convexHull ℝ
      |>.measurableSet
  refine ⟨?_,?_,SimplexStokes.degenerate _⟩
  · let T : PolyhedralChain N k := ⟨orderedSimplex v, simplex_mem v (subset_univ _)⟩
    have hs : currentSupport T.val ⊆ K := ((support_any T).2.2 K).mp (simplex_mem v Subset.rfl)
    obtain ⟨χ,hχ,hc,h1⟩ := bump hk
    have hg : IsPushCutoff T.val g χ :=
      ⟨hχ,hc,fun x hx => h1 x (hs hx),fun _ _ => (contDiff_const.add A.contDiff).contDiffAt⟩
    have smooth : IsSmoothPush T.val g χ (orderedSimplex (f ∘ v)) := by
      refine ⟨hg,fun α => ?_⟩
      change orderedSimplex (f ∘ v) α = orderedSimplex v (cutoffPullback g χ α)
      rw [eval_all,eval_all]
      apply setIntegral_congr_fun meas
      intro t ht
      dsimp only
      rw [cutoffPullback_apply hg,(h1 _ (param_mem v ht)).eq_of_nhds,one_smul,
        formPullback,show fderiv ℝ g (simplexParam v t) = A from
          ((A.hasFDerivAt).const_add b).fderiv,param]
      exact congrArg (fun w : Fin k → E q => α (g (simplexParam v t)) w) edges
    have approx : NormalPush.Approx T.val f (fun _ => g)
        (fun _ => orderedSimplex (f ∘ v)) ‖A‖ := by
      refine ⟨Metric.tendstoUniformlyOn_iff.mpr ?_,norm_nonneg _,?_,fun _ => ⟨χ,smooth⟩⟩
      · intro ε hε
        exact Eventually.of_forall fun _ x hx => by
          rw [show f x = g x from he (hs hx),dist_self]; exact hε
      · intro j x _
        exact le_of_eq (congrArg norm ((A.hasFDerivAt (x := x)).const_add b).fderiv)
    obtain ⟨S,hS,_⟩ := NormalPush.push (normal T) hf
    have e : S = orderedSimplex (f ∘ v) := ContinuousLinearMap.ext fun α =>
      tendsto_nhds_unique (NormalPush.converges (normal T) hS.1 approx α) tendsto_const_nhds
    exact e ▸ hS.1
  · intro α
    rw [eval_all]
    apply setIntegral_congr_fun meas
    intro t ht
    dsimp only
    rw [param,show f (simplexParam v t) = g _ from he (param_mem v ht)]
    rfl

lemma additive (hf : LipschitzWith L f) (T U : PolyhedralChain N m)
    {S R V : AmbientCurrent q m} (hS : IsPushLimit T.val f S)
    (hR : IsPushLimit U.val f R) (hV : IsPushLimit (T+U).val f V) : V = S + R := by
  let K := currentSupport T.val ∪ currentSupport U.val ∪ currentSupport (T+U).val
  have hk : IsCompact K := ((normal T).1.union (normal U).1).union (normal (T+U)).1
  obtain ⟨χ,hχ,hc,h1⟩ := bump hk
  obtain ⟨t,_,_,hs,hu⟩ := NormalPush.mollify hf
  let F := fun j => Smoothing.smooth (Smoothing.byFunction univ f) (t j)
  have ap (W : PolyhedralChain N m) (hw : currentSupport W.val ⊆ K) :
      IsPushApproximation W.val f F (fun _ => χ) := by
    obtain ⟨D,hd,hi,_⟩ := exists_compact_between (normal W).1 isOpen_univ (subset_univ _)
    exact ⟨⟨D,⟨hd,hi⟩,hu D hd,L,L.coe_nonneg,fun j _ _ =>
      ⟨(hs j).1.contDiffAt,norm_fderiv_le_of_lipschitz ℝ (hs j).2⟩⟩,fun j =>
      ⟨hχ,hc,fun x hx => h1 x (hw hx),fun _ _ => (hs j).1.contDiffAt⟩⟩
  apply ContinuousLinearMap.ext
  intro α
  have a := (hS α).2 _ _ (ap T (subset_union_left.trans subset_union_left))
  have b := (hR α).2 _ _ (ap U (subset_union_right.trans subset_union_left))
  have c := (hV α).2 _ _ (ap (T+U) subset_union_right)
  exact tendsto_nhds_unique c (a.add b)

lemma ambient (hf : LipschitzWith L f) (m : ℤ) :
    ∃ P : PolyhedralChain N m →+ AmbientCurrent q m,
      ∀ T : PolyhedralChain N m, NormalPushSpec.properties T.val f (P T) ∧
        currentMass (P T) ≤ ENNReal.ofReal (L : ℝ) ^ m.toNat * polyhedralMass T := by
  choose P hP using fun T : PolyhedralChain N m => NormalPush.push (normal T) hf
  have ha (T U) : P (T+U) = P T + P U :=
    additive hf T U (hP T).1.1 (hP U).1.1 (hP _).1.1
  exact ⟨AddMonoidHom.mk' P ha,hP⟩

lemma image_mem (hf : LipschitzWith L f) (ha : PiecewiseAffine f)
    (P : PolyhedralChain N m →+ AmbientCurrent q m)
    (hP : ∀ T : PolyhedralChain N m, IsPushLimit T.val f (P T))
    (T : PolyhedralChain N m) : P T ∈ polyhedralIn univ m := by
  cases m with
  | negSucc l =>
    have : Subsingleton (AmbientCurrent q (Int.negSucc l)) :=
      current_outside (Or.inl (by omega))
    rw [Subsingleton.elim (P T) 0]
    exact zero_mem _
  | ofNat k =>
    let G := (polyhedralIn (univ : Set (E q)) k).comap P
    let D := G.map (polyhedralIn (univ : Set (E N)) k).subtype
    suffices T.val ∈ D by
      obtain ⟨U,hu,he⟩ := this
      have e : U = T := Subtype.ext he
      exact e ▸ (show P U ∈ polyhedralIn univ k from hu)
    refine (AddSubgroup.closure_le D).mpr ?_ (cut (k := k) ha T.property)
    rintro _ ⟨v,hv,ad,rfl⟩
    let U : PolyhedralChain N k := ⟨_,simplex_mem v hv⟩
    refine ⟨U,?_,rfl⟩
    change P U ∈ polyhedralIn univ k
    rw [NormalPush.unique (hP U) (simplex hf v ad).1]
    exact simplex_mem _ (subset_univ _)

theorem push : Spec.push := by
  intro N q f L hf ha
  choose P hp using ambient hf
  let Q (m : ℤ) : PolyhedralChain N m →+ PolyhedralChain q m :=
    (P m).codRestrict (polyhedralIn univ m)
      (image_mem hf ha (P m) (fun T => (hp m T).1.1))
  refine ⟨Q,?_,?_,?_⟩
  · intro m T
    obtain ⟨⟨h,_,s,b⟩,mass⟩ := hp m T
    refine ⟨h,mass,s,?_⟩
    intro B e
    rw [← e] at b
    exact NormalPush.unique (hp _ B).1.1 b
  · intro k v ad T e
    have h := (hp k T).1.1
    have h' := (simplex hf v ad).1
    rw [← e] at h'
    exact NormalPush.unique h h'
  · intro m T S hs
    exact NormalPush.unique (hp m T).1.1 hs

end A056.PolyhedralPush
