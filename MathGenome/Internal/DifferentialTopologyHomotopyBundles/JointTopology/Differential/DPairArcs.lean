import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DPairArcs
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRelativeJets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Approx
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular

noncomputable section
namespace JointTopology.DPairArcs
open SmoothManifolds PairData RelativeJets Set Filter Topology OrientationCoverData DoubleData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold m a M} {L : Axis}

theorem joinedCover [ConnectedSpace M] (S : Manifold m a M)
    (hn : ¬ Nonempty (DetData.SmoothOrientation S)) (x y : Space S) : Joined x y := by
  let : ConnectedSpace (Space S) := (OrientationCover.connected_classification S).2.mpr hn
  obtain ⟨_,_,T,_⟩ := OrientationCover.construction S
  let := TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  let : PathConnectedSpace (Space S) := .of_locallyPathConnectedSpace
  exact PathConnectedSpace.joined x y

theorem reversing : reversingType := by
  intro m a M _ _ S hn x
  exact joinedCover S hn x (deck S x)

theorem retract (hb : IsBoundaryless S) :
    ∃ (j : M → Euclidean (2*m+1)) (W : Set (Euclidean (2*m+1))) (r : W → M),
      Continuous j ∧ IsOpen W ∧ Continuous r ∧ range j ⊆ W ∧
        ∀ p, ∀ hp : j p ∈ W, r ⟨j p,hp⟩ = p := by
  obtain ⟨E,_,_⟩ := exists_boundaryless_euclidean_smoothManifold S hb
  obtain ⟨j,him,hinj,_,hh⟩ := ProperWhitney.exists_proper_embedding E
  let R := RegularLevels.standardEuclideanManifold (2*m+1)
  have hs := WeakWhitney.toSmoothImmersion E R j
    (RegularLevels.standardEuclideanManifold_standard _) him
  have hi : IsSmoothEmbedding E R j := ⟨hs.1,hinj,hs.2,hh⟩
  obtain ⟨_,_,_,W,_,hw,_,_,_,_,hW,_,_,r,_,hr,_,hrj,_⟩ :=
    EuclideanTubular.euclidean_tubular E R (RegularLevels.singleChartManifold_chart_mem
      (RegularLevels.standardEuclideanChart _) rfl) j hi
  exact ⟨j,W,r,continuous_iff_continuousAt.mpr fun x => (hs.1 x).1,hw,
    continuous_iff_continuousAt.mpr fun x => (hr x).1,hW,hrj⟩

local instance smoothSpace : TopologicalSpace (SmoothMaps L S) := smoothTopology L S

theorem nearby (hb : IsBoundaryless S) (C : Set Line) (g : SmoothMaps L S) :
    ∀ᶠ h : Fixed L S C g.val in 𝓝 ⟨g,fun _ _ => rfl⟩, Relative g h.val C := by
  obtain ⟨j,W,r,hj,hw,hr,hW,hfix⟩ := retract hb
  let X := Fixed L S C g.val
  let b : X := ⟨g,fun _ _ => rfl⟩
  let F (h : X) (z : unitInterval × unitInterval) :=
    (1-z.1.val) • j (g.val (time z.2)) + z.1.val • j (h.val.val (time z.2))
  have ht : Continuous time := continuous_pi fun _ => continuous_subtype_val
  have hc : Continuous (fun z : X × (unitInterval × unitInterval) => F z.1 z.2) := by
    have he := DBaire.evaluation L S
    have ha : Continuous (fun z : X × (unitInterval × unitInterval) => time z.2.2) :=
      ht.comp (continuous_snd.comp continuous_snd)
    have hs : Continuous (fun z : X × (unitInterval × unitInterval) => z.2.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact ((continuous_const.sub hs).smul (hj.comp (he.comp (continuous_const.prodMk ha)))).add
      (hs.smul (hj.comp (he.comp ((continuous_subtype_val.comp continuous_fst).prodMk ha))))
  have eq (h : X) (z : unitInterval × unitInterval)
      (he : h.val.val (time z.2) = g.val (time z.2)) : F h z = j (g.val (time z.2)) := by
    unfold F
    rw [he, ← add_smul, sub_add_cancel, one_smul]
  have ha : ∀ᶠ h in 𝓝 b, ∀ z ∈ univ, F h z ∈ W := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact hc.continuousAt.eventually (hw.eventually_mem (by
      change F b z ∈ W
      rw [eq b z rfl]
      exact hW (mem_range_self _)))
  filter_upwards [ha] with h hh
  refine ⟨h.property,fun z => r ⟨F h z,hh z trivial⟩,
    hr.comp ((hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _),?_,?_,?_⟩
  · intro t
    exact (congrArg r (Subtype.ext (show F h (0,t) = j (g.val (time t)) by simp [F]))).trans
      (hfix _ (hW (mem_range_self _)))
  · intro t
    exact (congrArg r (Subtype.ext (show F h (1,t) = j (h.val.val (time t)) by simp [F]))).trans
      (hfix _ (hW (mem_range_self _)))
  · intro s t ht'
    exact (congrArg r (Subtype.ext (eq h (s,t) (h.property ht')))).trans
      (hfix _ (hW (mem_range_self _)))

theorem move (hl : IsBoundaryless L) (hb : IsBoundaryless S) (hm : 3 ≤ m)
    {C : Set Line} (hc : closure (interior C) = C) {P : Set M} (hp : P.Countable)
    (g h : SmoothMaps L S) (hg : Simple g P C) :
    ∃ u : SmoothMaps L S, Relative g u C ∧ Simple u P univ ∧
      ∀ x ∉ C, ∀ y, u.val x ≠ h.val y := by
  have hcl : IsClosed C := by rw [← hc]; exact isClosed_closure
  obtain ⟨u,hu,hr⟩ := (DRelativeJets.avoidance hl hb hl C hcl g.val P hp h).2.inter_nhds_nonempty
    (nearby hb C g)
  change Good C P h u.val at hu
  refine ⟨u.val,hr,⟨?_,?_,?_⟩,hu.2.2.2 (by omega)⟩
  · intro x _ y _ e
    by_contra ne
    by_cases hx : x ∉ C ∨ y ∉ C
    · exact hu.2.2.1 (by omega) x y ne hx e
    push Not at hx
    exact ne (hg.1 hx.1 hx.2 ((u.property hx.1).symm.trans (e.trans (u.property hx.2))))
  · intro x _
    by_cases hx : x ∈ C
    · have he := DRelativeJets.agreement hl hb C u.val g u.property 1
      rw [hc] at he
      unfold Regular
      rw [he hx]
      exact hg.2.1 x hx
    · exact hu.1 0 (Nat.zero_le _) (by simp; omega) x hx
  · intro x _ hx
    by_cases he : x ∈ C
    · exact hg.2.2 x he (u.property he ▸ hx)
    exact (hu.2.1 (by omega) x he hx).elim

theorem relative : relativeType := by
  intro m a M _ S L hl hb hm C hc _ _ P hp g h hg hh ha
  obtain ⟨u,ru,su,au⟩ := move hl hb hm hc hp g h hg
  obtain ⟨v,rv,sv,av⟩ := move hl hb hm hc hp h u hh
  refine ⟨u,v,ru,rv,su,sv,?_⟩
  intro x _ y _ e
  by_cases hy : y ∈ C
  · rw [rv.1 hy] at e
    by_cases hx : x ∈ C
    · rw [ru.1 hx] at e
      exact ha x hx y hy e
    exact au x hx y e
  exact av y hy x e.symm

open JetAtlas DJetAtlas MapClassData
theorem regular_iff (hl : IsBoundaryless L) (g : SmoothMaps L S) (x : Line) :
    Regular g x ↔ IsImmersionAt L S g.val x := by
  obtain ⟨c,hc,hx⟩ := L.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := S.smoothStructure.property.1.1 (g.val x)
  let e : Chart L := ⟨c,hc⟩
  let k : Chart S := ⟨d,hd⟩
  obtain ⟨p,hp⟩ := coordinates hl e k (z := jetExtension 1 g x) ⟨hx,hy⟩
  let f : GermRep L S x := ⟨g.val,g.property x⟩
  obtain ⟨G,hG⟩ := extension f e k hx hy
  have he : RankJets.linearPart p = FiniteRegularityData.chartDerivative c d g.val x := by
    rw [RankJets.part_eq (c := e) (d := k) hp hl f rfl hG]
    exact (FiniteRegularity.coordinateDerivative_eq c _ x hx _
      ⟨G,((unpack hG).1.atPoint.differentiableAt (by simp)).hasFDerivAt,(unpack hG).2⟩).symm
  unfold Regular
  rw [RankJets.locus_iff hl 0 e k _ p hp,
    (MapClasses.chart_invariants L S g.val
      (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) g.property) x c d hc hd hx hy).2.1]
  unfold RankJets.rank
  rw [he]
  let A := (FiniteRegularityData.chartDerivative c d g.val x).toLinearMap
  change ¬ Module.finrank ℝ (LinearMap.range A) = 0 ↔ Function.Injective A
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have h := A.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ Line = 1 by simp [Line, ModelData.Euclidean]] at h
  omega

theorem composeImmersion {n : ℕ} {b : ModelKind} {N : Type} [TopologicalSpace N]
    {T : Manifold n b N} {f : M → N} {g : Line → M}
    (hf : IsSmoothImmersion S T f) (hg : IsSmoothImmersion L S g) :
    IsSmoothImmersion L T (f ∘ g) := by
  have hs : IsSmooth L T (f ∘ g) := fun x =>
    manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hg.1 x) (hf.1 _)
  refine ⟨hs,fun x => ?_⟩
  obtain ⟨c,hc,hx⟩ := L.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨e,he,hz⟩ := T.smoothStructure.property.1.1 (f (g x))
  apply (MapClasses.chart_invariants L T _ (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hs)
    x c e hc he hx hz).2.1.mpr
  rw [FiniteRegularity.chartDerivative_comp ⊤ (by simp) c d e g f x hx (hg.1 x).1
    ((hg.1 x).2 c hc d hd hx hy) ((hf.1 _).2 d hd e he hy hz)]
  exact ((MapClasses.chart_invariants S T f (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hf.1)
    _ d e hd he hy hz).2.1.mp (hf.2 _)).comp
    ((MapClasses.chart_invariants L S g (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hg.1)
      _ c d hc hd hx hy).2.1.mp (hg.2 _))

theorem imageInjective {N : Type} {f : M → N} (g : SmoothMaps L S)
    (hg : Simple g (Bad f) univ) (hne : f (g.val 0) ≠ f (g.val 1)) :
    Function.Injective (f ∘ g.val) := by
  intro x y he
  change f (g.val x) = f (g.val y) at he
  by_cases h : g.val x = g.val y
  · exact hg.1 trivial trivial h
  rcases hg.2.2 x trivial ⟨_,h,he⟩ with rfl|rfl <;>
    rcases hg.2.2 y trivial ⟨_,Ne.symm h,he.symm⟩ with rfl|rfl
  · rfl
  · exact (hne he).elim
  · exact (hne he.symm).elim
  · rfl

theorem imageMeet {N : Type} {f : M → N} (g h : SmoothMaps L S)
    (hg : Simple g (Bad f) univ) (ha : Apart g h univ)
    (hh : Function.Injective (f ∘ h.val))
    (h0 : f (g.val 0) = f (h.val 0)) (h1 : f (g.val 1) = f (h.val 1)) (x y : Line) :
    f (g.val x) = f (h.val y) ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
  constructor
  · intro e
    rcases hg.2.2 x trivial ⟨_,ha x trivial y trivial,e⟩ with rfl|rfl
    · exact .inl ⟨rfl,hh (e.symm.trans h0)⟩
    · exact .inr ⟨rfl,hh (e.symm.trans h1)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h0
    · exact h1

theorem liftChange {g : Line → M} {h : SmoothMaps L S} {C : Set Line}
    {u : unitInterval → Space S} (hu : Continuous u ∧ ∀ t, projection S (u t) = g (time t))
    (H : unitInterval × unitInterval → M) (hc : Continuous H)
    (h0 : ∀ t, H (0,t) = g (time t)) (h1 : ∀ t, H (1,t) = h.val (time t))
    (hr : ∀ s t, time t ∈ C → H (s,t) = g (time t)) :
    ∃ v, LiftArc h v ∧ ∀ t, time t ∈ C → v t = u t := by
  have cov : IsCoveringMap (projection S) := OrientationCover.isCovering_projection
  let K : C(unitInterval × unitInterval, M) := ⟨H,hc⟩
  let U : C(unitInterval, Space S) := ⟨u,hu.1⟩
  have he' : ∀ t, K (0,t) = projection S (U t) := fun t => (h0 t).trans (hu.2 t).symm
  let V := cov.liftHomotopy K U he'
  have hv (s t) : projection S (V (s,t)) = H (s,t) :=
    congrFun (cov.liftHomotopy_lifts K U he') (s,t)
  refine ⟨fun t => V (1,t),⟨V.continuous.comp (continuous_const.prodMk continuous_id),
    fun t => (hv 1 t).trans (h1 t)⟩,?_⟩
  intro t ht
  have e : (fun s => V (s,t)) = fun _ : unitInterval => u t :=
    cov.eq_of_comp_eq (V.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const (funext fun s => (hv s t).trans ((hr s t ht).trans (hu.2 t).symm))
      0 (cov.liftHomotopy_zero K U he' t)
  exact congrFun e 1

theorem liftRelative {g h : SmoothMaps L S} {C : Set Line} (he : Relative g h C)
    {u : unitInterval → Space S} (hu : LiftArc g u) :
    ∃ v, LiftArc h v ∧ ∀ t, time t ∈ C → v t = u t := by
  obtain ⟨_,H,hc,h0,h1,hr⟩ := he
  exact liftChange (g := g.val) hu H hc h0 h1 hr

open OrientationData TangentData Module
variable {T : Ambient m} {t : DetData.SmoothOrientation T}
  {f : M → Euclidean (m+m)} {x y : Space S} {s : ℝ}

theorem flipBasis {V : Type} [AddCommGroup V] [Module ℝ V] (p : Basis (Fin m) ℝ V)
    {i j : Fin m} (h : i ≠ j) :
    exteriorPower.ιMulti ℝ m (p.reindex (Equiv.swap i j)) =
      -exteriorPower.ιMulti ℝ m p := by
  simpa [Basis.coe_reindex] using (exteriorPower.ιMulti ℝ m (M := V)).map_swap p h

theorem positiveBasis (hm : 2 ≤ m) (S : Manifold m a M) (x : M) (o : DeterminantRay S x) :
    ∃ p : Basis (Fin m) ℝ (TangentData.TangentSpace S x), IsPositive o (exteriorPower.ιMulti ℝ m p) := by
  obtain ⟨hf,hd⟩ := tangent_dimension S x
  let : Module.Free ℝ (TangentData.TangentSpace S x) := @Module.Free.of_divisionRing ℝ (TangentData.TangentSpace S x) _ _ _
  let p := Module.finBasisOfFinrankEq ℝ (TangentData.TangentSpace S x) hd
  have hn := OrientationProducts.basisWedge_ne_zero (V := TangentData.TangentSpace S x) p
  rcases OrientationResults.determinant_ray_eq_or_neg S x o (rayOfNeZero ℝ _ hn) with e|e
  · exact ⟨p,hn,e.symm⟩
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  refine ⟨p.reindex (Equiv.swap i j),?_⟩
  rw [flipBasis (V := TangentData.TangentSpace S x) p h,e,neg_rayOfNeZero]
  exact ⟨_,rfl⟩

theorem signExists (hm : 3 ≤ m) (t : DetData.SmoothOrientation T)
    (hd : TransverseDouble S T f x.1 y.1) : ∃ s, SignAt t f x y s := by
  obtain ⟨he,A,B,hA,hB,hc⟩ := hd
  obtain ⟨p,hp⟩ := positiveBasis (by omega) S x.1 x.2
  obtain ⟨q,hq⟩ := positiveBasis (by omega) S y.1 y.2
  obtain ⟨e,he'⟩ := positiveBasis (by omega) T (f x.1) (t.val _)
  exact ⟨_,he,A,B,p,q,e,hA,hB,hc,hp,hq,he',rfl⟩

theorem signValues (h : SignAt t f x y s) : s = -1 ∨ s = 1 := by
  obtain ⟨_,A,B,p,q,e,_,_,hc,_,_,_,rfl⟩ := h
  let E := e.reindex finSumFinEquiv.symm
  let D := A.coprod B
  have hd : LinearMap.range D = ⊤ := by rw [LinearMap.range_coprod,hc.sup_eq_top]
  let : Module.Free ℝ (TangentData.TangentSpace T (f x.1)) := Module.Free.of_basis e
  obtain ⟨K,hK⟩ := D.exists_rightInverse_of_surjective hd
  have he : joinFrames (LinearMap.toMatrix p E A) (LinearMap.toMatrix q E B) =
      LinearMap.toMatrix (p.prod q) E D := by
    ext i j
    cases j <;> simp [D,joinFrames,LinearMap.toMatrix_apply,LinearMap.coprod_apply]
  apply Real.sign_apply_eq_of_ne_zero
  rw [he]
  intro hz
  have hh := Matrix.det_mul (LinearMap.toMatrix (p.prod q) E D) (LinearMap.toMatrix E (p.prod q) K)
  rw [hz,← LinearMap.toMatrix_comp,hK] at hh
  simp at hh

theorem reverseSign (hm : 3 ≤ m) (h : SignAt t f x y s) :
    SignAt t f (deck S x) y (-s) := by
  obtain ⟨he,A,B,p,q,e,hA,hB,hc,hp,hq,ht,rfl⟩ := h
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let p' := p.reindex (Equiv.swap i j)
  have hp' : IsPositive (-x.2) (exteriorPower.ιMulti ℝ m p') := by
    obtain ⟨hn,he'⟩ := hp
    unfold p'
    rw [flipBasis (V := TangentData.TangentSpace S x.1) p hij,← he',neg_rayOfNeZero]
    exact ⟨_,rfl⟩
  refine ⟨he,A,B,p',q,e,hA,hB,hc,hp',hq,ht,?_⟩
  let E := e.reindex finSumFinEquiv.symm
  let U := LinearMap.toMatrix p E A
  let V := LinearMap.toMatrix q E B
  let σ := Equiv.swap (Sum.inl i : Fin m ⊕ Fin m) (Sum.inl j)
  have eq : joinFrames (LinearMap.toMatrix p' E A) V = (joinFrames U V).submatrix id σ := by
    ext r k
    cases k with
    | inl k =>
      by_cases hi : k = i
      · simp [hi,σ,U,p',joinFrames,LinearMap.toMatrix_apply]
      by_cases hj : k = j
      · simp [hj,σ,U,p',joinFrames,LinearMap.toMatrix_apply]
      simp [σ,U,p',joinFrames,LinearMap.toMatrix_apply,Equiv.swap_apply_def,hi,hj]
    | inr k => simp [σ,joinFrames,Equiv.swap_apply_def]
  change Real.sign (joinFrames (LinearMap.toMatrix p' E A) V).det = -Real.sign (joinFrames U V).det
  rw [eq,Matrix.det_permute',Equiv.Perm.sign_swap (by simp [hij])]
  simp [Real.sign_neg]

theorem switchSign (hm : Odd m) (h : SignAt t f x y s) : SignAt t f y x (-s) := by
  let P (s : ℝ) (b : Euclidean (m+m)) : Prop :=
    ∃ (A : TangentData.TangentSpace S y.1 →ₗ[ℝ] TangentData.TangentSpace T b)
        (B : TangentData.TangentSpace S x.1 →ₗ[ℝ] TangentData.TangentSpace T b)
        (p : Basis (Fin m) ℝ (TangentData.TangentSpace S y.1)) (q : Basis (Fin m) ℝ (TangentData.TangentSpace S x.1))
        (e : Basis (Fin (m+m)) ℝ (TangentData.TangentSpace T b)),
        AtValue S T f y.1 b A ∧ AtValue S T f x.1 b B ∧
        IsCompl (LinearMap.range A) (LinearMap.range B) ∧
        IsPositive y.2 (exteriorPower.ιMulti ℝ m p) ∧
        IsPositive x.2 (exteriorPower.ιMulti ℝ m q) ∧
        IsPositive (t.val b) (exteriorPower.ιMulti ℝ (m+m) e) ∧
        let E := e.reindex finSumFinEquiv.symm
        orderedSign (LinearMap.toMatrix p E A) (LinearMap.toMatrix q E B) = -s
  have hxy := h.1.2
  refine ⟨⟨h.1.1.symm,hxy.symm⟩,?_⟩
  change P s (f y.1)
  rw [← hxy]
  obtain ⟨he,A,B,p,q,e,hA,hB,hc,hp,hq,ht,rfl⟩ := h
  unfold P
  refine ⟨B,A,q,p,e,hB,hA,hc.symm,hq,hp,ht,?_⟩
  dsimp only
  rw [DDoubles.exchange,hm.neg_one_pow,neg_one_mul]

theorem pointAbove (S : Manifold m a M) (p : M) : ∃ x : Space S, x.1 = p := by
  obtain ⟨e⟩ := OrientationCover.two_sheets S p
  exact ⟨(e.symm true).val,(e.symm true).property⟩

theorem chooseEnds [ConnectedSpace M] (hm : 3 ≤ m) (t : DetData.SmoothOrientation T)
    {p r q z : M} (hp : TransverseDouble S T f p r) (hq : TransverseDouble S T f q z)
    (ha : Odd m ∨ (¬ Nonempty (DetData.SmoothOrientation S)) ∨
      ∃ (o : DetData.SmoothOrientation S) (s : ℝ),
        HasOrderedSign o t f p r s ∧ HasOrderedSign o t f q z (-s)) :
    ∃ (x y u v : Space S) (s : ℝ), x.1 = p ∧ y.1 = r ∧
      ((u.1 = q ∧ v.1 = z) ∨ (Odd m ∧ u.1 = z ∧ v.1 = q)) ∧
      Joined x u ∧ Joined y v ∧ SignAt t f x y s ∧ SignAt t f u v (-s) := by
  let := TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let : PathConnectedSpace M := .of_locallyPathConnectedSpace
  have join (o : DetData.SmoothOrientation S) (p q : M) : Joined (sectionOf o p) (sectionOf o q) :=
    (PathConnectedSpace.joined p q).map (OrientationCover.continuous_section o)
  have signs {x y u v : Space S} {s w : ℝ} (h : SignAt t f x y s) (k : SignAt t f u v w) :
      w = -s ∨ w = s := by
    rcases signValues h with rfl|rfl <;> rcases signValues k with rfl|rfl <;> simp
  by_cases hn : ¬ Nonempty (DetData.SmoothOrientation S)
  · obtain ⟨x,rfl⟩ := pointAbove S p
    obtain ⟨y,rfl⟩ := pointAbove S r
    obtain ⟨u,rfl⟩ := pointAbove S q
    obtain ⟨v,rfl⟩ := pointAbove S z
    obtain ⟨s,hs⟩ := signExists (x := x) (y := y) hm t hp
    obtain ⟨w,hw⟩ := signExists (x := u) (y := v) hm t hq
    rcases signs hs hw with rfl|rfl
    · exact ⟨x,y,u,v,s,rfl,rfl,.inl ⟨rfl,rfl⟩,joinedCover S hn _ _,joinedCover S hn _ _,hs,hw⟩
    · exact ⟨x,y,deck S u,v,_,rfl,rfl,.inl ⟨rfl,rfl⟩,joinedCover S hn _ _,joinedCover S hn _ _,
        hs,reverseSign hm hw⟩
  rcases ha with ho|h|⟨o,s,hs,hw⟩
  · obtain ⟨o⟩ := not_not.mp hn
    obtain ⟨s,hs⟩ := signExists (x := sectionOf o p) (y := sectionOf o r) hm t hp
    obtain ⟨w,hw⟩ := signExists (x := sectionOf o q) (y := sectionOf o z) hm t hq
    rcases signs hs hw with rfl|rfl
    · exact ⟨_,_,_,_,_,rfl,rfl,.inl ⟨rfl,rfl⟩,join o p q,join o r z,hs,hw⟩
    · exact ⟨_,_,_,_,_,rfl,rfl,.inr ⟨ho,rfl,rfl⟩,join o p z,join o r q,hs,switchSign ho hw⟩
  · exact (hn h).elim
  · exact ⟨_,_,_,_,s,rfl,rfl,.inl ⟨rfl,rfl⟩,join o p q,join o r z,hs,hw⟩

def Straight (S : Manifold m a M) (g : Line → M) (z : Line) : Prop :=
  ∃ (d : Chart S) (b : Euclidean m), ∀ᶠ w in 𝓝 z,
    g w ∈ d.val.source ∧ (d.val (g w)).val = fun i => w 0 + b i

theorem endCurve (hb : IsBoundaryless S) (x : Space S) (r : ℝ) :
    ∃ g : ℝ → Space S, Continuous g ∧ g r = x ∧
      Straight S (fun z => projection S (g (z 0))) (fun _ => r) := by
  obtain ⟨e,hx,he⟩ := (OrientationCover.isCovering_projection (S := S)).isLocalHomeomorph x
  obtain ⟨d,hd,hy⟩ := S.smoothStructure.property.1.1 (projection S x)
  let c : Chart S := ⟨d,hd⟩
  obtain ⟨D,hD,hc,hv⟩ := decode hb c hy
  let b := fun i => (d (projection S x)).val i - r
  let F (w : ℝ) : Euclidean m := fun i => w + b i
  have hf : Continuous F := continuous_pi fun _ => continuous_id.add continuous_const
  have heq : F r = (d (projection S x)).val := by ext i; simp [F,b]
  let G := e.symm ∘ D ∘ F
  have ht : Tendsto F (𝓝 r) (𝓝 (d (projection S x)).val) := heq ▸ hf.continuousAt (x := r)
  have hi : projection S x ∈ e.target := by rw [he]; exact e.map_source hx
  have hmem : ∀ᶠ w in 𝓝 r, D (F w) ∈ e.target :=
    ht.eventually (hc.eventually (e.open_target.eventually_mem (by rwa [hD])))
  have hlocal : ∀ᶠ w in 𝓝 r, ContinuousAt G w := by
    filter_upwards [hmem, ht.eventually hv.eventually_nhds] with w hw hw'
    have hdc : ContinuousAt D (F w) := by
      have hd' : ContinuousAt (fun u => (d (D u)).val) (F w) :=
        continuousAt_id.congr (hw'.mono fun _ h => h.2.symm)
      have hd'' : ContinuousAt (d ∘ D) (F w) :=
        tendsto_subtype_rng.mpr hd'
      apply ((d.continuousAt_symm (d.map_source hw'.self_of_nhds.1)).comp (f := d ∘ D) hd'').congr
      filter_upwards [hw'] with v h using d.left_inv h.1
    exact (e.continuousAt_symm hw).comp (f := D ∘ F) (hdc.comp hf.continuousAt)
  obtain ⟨l,u,hr,hu,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hlocal
  let g := fun w => G (projIcc l u (hr.1.trans hr.2) w)
  have hg : ∀ᶠ w in 𝓝 r, g w = G w := by
    filter_upwards [hu] with w hw
    simp [g,projIcc_of_mem _ hw]
  refine ⟨g,continuous_iff_continuousAt.mpr (fun w =>
    (show ContinuousAt G _ from hsub (projIcc l u (hr.1.trans hr.2) w).property).comp (f := Subtype.val ∘ projIcc l u (hr.1.trans hr.2))
      (continuous_subtype_val.comp continuous_projIcc).continuousAt),?_,c,b,?_⟩
  · rw [hg.self_of_nhds]
    change e.symm (D (F r)) = x
    rw [heq,hD,he,e.left_inv hx]
  · have hw : Tendsto (fun z : Line => z 0) (𝓝 (fun _ => r)) (𝓝 r) :=
      (continuous_apply _).continuousAt
    filter_upwards [hw.eventually hg,hw.eventually hmem,hw.eventually (ht.eventually hv)]
      with z hz hz' hz''
    have h : projection S (g (z 0)) = D (F (z 0)) := by
      rw [hz,he]
      exact e.right_inv hz'
    rw [h]
    exact hz''

theorem straightCongr {g h : Line → M} {z : Line} (hg : Straight S g z)
    (he : h =ᶠ[𝓝 z] g) : Straight S h z := by
  obtain ⟨d,b,hd⟩ := hg
  refine ⟨d,b,?_⟩
  filter_upwards [he,hd] with w hw hw'
  rw [hw]
  exact hw'

theorem connectEnds (hb : IsBoundaryless S) (h : Joined x y) :
    ∃ g : Line → Space S, Continuous g ∧ g 0 = x ∧ g 1 = y ∧
      Straight S (projection S ∘ g) 0 ∧ Straight S (projection S ∘ g) 1 := by
  obtain ⟨u,hu,hx,hs⟩ := endCurve hb x 0
  obtain ⟨v,hv,hy,ht⟩ := endCurve hb y 1
  have h₀ : Joined (u (1/3)) x := hx ▸ (PathConnectedSpace.joined (1/3 : ℝ) 0).map hu
  have h₁ : Joined y (v (2/3)) := hy ▸ (PathConnectedSpace.joined (1 : ℝ) (2/3)).map hv
  obtain ⟨p⟩ := (h₀.trans h).trans h₁
  let mid := fun t : ℝ => p.extend (3*t-1)
  let right := fun t : ℝ => if t ≤ 2/3 then mid t else v t
  let F := fun t : ℝ => if t ≤ 1/3 then u t else right t
  have hm : Continuous mid := p.continuous_extend.comp (by fun_prop)
  have hr : Continuous right := hm.if_le hv continuous_id continuous_const (by
    intro t he
    change t = 2/3 at he
    subst t
    norm_num [mid,Path.extend_one])
  have hf : Continuous F := hu.if_le hr continuous_id continuous_const (by
    intro t he
    change t = 1/3 at he
    subst t
    norm_num [right,mid,Path.extend_zero])
  refine ⟨fun z => F (z 0),hf.comp (continuous_apply 0),?_,?_,straightCongr hs ?_,straightCongr ht ?_⟩
  · norm_num [F,hx]
  · norm_num [F,right,hy]
  · filter_upwards [(continuous_apply (A := fun _ : Fin 1 => ℝ) 0).continuousAt.eventually
      (gt_mem_nhds (show (0 : Line) 0 < 1/3 by norm_num))] with z hz
    simp only [Function.comp_apply,F,ite_eq_left (le_of_lt hz)]
  · filter_upwards [(continuous_apply (A := fun _ : Fin 1 => ℝ) 0).continuousAt.eventually
      (lt_mem_nhds (show (2:ℝ)/3 < (1 : Line) 0 by norm_num))] with z hz
    simp only [Function.comp_apply,F,right,ite_eq_right (not_le.mpr hz),ite_eq_right (show ¬ z 0 ≤ 1/3 by linarith)]

open RegularLevelData
theorem straightSmooth (hl : HasStandardEuclideanChart L) {g : Line → M} (hg : Continuous g)
    {z : Line} (hs : Straight S g z) :
    MapData.ManifoldSmoothAt L.smoothStructure.val S.smoothStructure.val g z := by
  obtain ⟨c,hc,hu,hi⟩ := hl
  obtain ⟨d,b,he⟩ := hs
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ L.smoothStructure.property.1
    S.smoothStructure.property.1 g z).mpr
  refine ⟨hg.continuousAt,c,hc,d.val,d.property,by rw [hu]; trivial,he.self_of_nhds.1,
    univ,isOpen_univ,trivial,fun w i => w 0 + b i,?_,?_⟩
  · exact (contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1)).add contDiff_const).contDiffOn
  · filter_upwards [he] with w hw
    rw [hi,hw.2]

theorem straightRegular (hm : 3 ≤ m) (hl : HasStandardEuclideanChart L)
    (g : SmoothMaps L S) {z : Line} (hs : Straight S g.val z) : Regular g z := by
  obtain ⟨c,hc,hu,hi⟩ := hl
  obtain ⟨d,b,he⟩ := hs
  have hx : z ∈ c.source := by rw [hu]; trivial
  apply (regular_iff (intrinsicBoundary_euclidean L) g z).mpr
  apply (MapClasses.chart_invariants L S g.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) g.property)
    z c d.val hc d.property hx he.self_of_nhds.1).2.1.mpr
  let A : Line →L[ℝ] Euclidean m := ContinuousLinearMap.pi fun _ =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  have h : FiniteRegularityData.chartDerivative c d.val g.val z = A := by
    apply FiniteRegularity.coordinateDerivative_eq c _ z hx
    refine ⟨fun w => A w + b,(A.hasFDerivAt.add_const b),?_⟩
    filter_upwards [he] with w hw
    rw [hi,hw.2]
    rfl
  rw [h]
  intro u v huv
  ext i
  have h0 : i = 0 := Subsingleton.elim _ _
  rw [h0]
  exact congrFun huv ⟨0,by omega⟩

def ends : Set Line := {0,1}
theorem endsFinite : ends.Finite := (finite_singleton _).insert _

theorem shrinkEnds {U : Set Line} (hu : U ∈ 𝓝ˢ ends) :
    ∃ C, closure (interior C) = C ∧ C ∈ 𝓝ˢ ends ∧ C ⊆ U := by
  obtain ⟨V,hv,hs,hc⟩ := normal_exists_closure_subset endsFinite.isClosed isOpen_interior
    (subset_interior_iff_mem_nhdsSet.mpr hu)
  refine ⟨closure V,?_,mem_of_superset (hv.mem_nhdsSet.mpr hs) subset_closure,
    hc.trans interior_subset⟩
  exact Subset.antisymm isClosed_closure.closure_interior_subset
    (closure_mono (interior_maximal subset_closure hv))

theorem smoothEnds (hb : IsBoundaryless S) (hl : HasStandardEuclideanChart L) (h : Joined x y) :
    ∃ (g : SmoothMaps L S) (u : unitInterval → Space S), LiftArc g u ∧ u 0 = x ∧ u 1 = y ∧
      ∀ z ∈ ends, Straight S g.val z := by
  obtain ⟨G,hc,hx,hy,hs,ht⟩ := connectEnds hb h
  let F := projection S ∘ G
  have hf : Continuous F := OrientationCover.continuous_projection.comp hc
  have hst : ∀ᶠ z in 𝓝ˢ ends, Straight S F z := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro z hz
    have e : Straight S F z := by
      rcases (show z = 0 ∨ z = 1 from hz) with rfl|rfl
      · exact hs
      · exact ht
    obtain ⟨d,b,hd⟩ := e
    exact hd.eventually_nhds.mono fun _ hw => ⟨d,b,hw⟩
  obtain ⟨C,hr,hC,hw⟩ := shrinkEnds hst
  have hcl : IsClosed C := by rw [← hr]; exact isClosed_closure
  obtain ⟨g,hg,he,H,hH,h0,h1,hfix,_⟩ := Approx.relativeApproximation L S C F univ hb hcl hf
    (fun z hz => ⟨interior {w | Straight S F w},isOpen_interior,
      mem_interior_iff_mem_nhds.mpr (by
        obtain ⟨d,b,hd⟩ := show Straight S F z from hw hz
        exact hd.eventually_nhds.mono fun _ hy' => ⟨d,b,hy'⟩),
      F,fun w hw' => straightSmooth hl hf (interior_subset (s := {w | Straight S F w}) hw'),fun _ _ => rfl⟩)
    isOpen_univ (fun _ => trivial)
  have htime : Continuous time := continuous_pi fun _ => continuous_subtype_val
  obtain ⟨u,hu,eu⟩ := liftChange (g := F) (h := (⟨g,hg⟩ : SmoothMaps L S))
    (C := C) (u := G ∘ time) ⟨hc.comp htime,fun _ => rfl⟩
    (fun z => H (z.1,time z.2)) (hH.comp (continuous_fst.prodMk (htime.comp continuous_snd)))
    (fun _ => h0 _) (fun _ => h1 _) (fun s _ hz => hfix s hz)
  refine ⟨⟨g,hg⟩,u,hu,(eu 0 (subset_of_mem_nhdsSet hC (show (0 : Line) ∈ ends from .inl rfl))).trans hx,
    (eu 1 (subset_of_mem_nhdsSet hC (show (1 : Line) ∈ ends from .inr rfl))).trans hy,?_⟩
  intro z hz
  exact straightCongr (hst.self_of_nhdsSet z hz)
    (he.eventuallyEq_of_mem (mem_nhdsSet_iff_forall.mp hC z hz))

theorem squareEnds {P : Line → Line → Prop}
    (h : ∀ x ∈ ends, ∀ y ∈ ends, ∀ᶠ w : Line × Line in 𝓝 (x,y), P w.1 w.2) :
    ∃ U ∈ 𝓝ˢ ends, ∀ x ∈ U, ∀ y ∈ U, P x y := by
  have e : {w : Line × Line | P w.1 w.2} ∈ 𝓝ˢ ends ×ˢ 𝓝ˢ ends := by
    rw [← endsFinite.isCompact.nhdsSet_prod_eq endsFinite.isCompact]
    exact mem_nhdsSet_iff_forall.mpr fun w hw => h w.1 hw.1 w.2 hw.2
  obtain ⟨U,hu,V,hv,hp⟩ := Filter.mem_prod_iff.mp e
  exact ⟨U ∩ V,inter_mem hu hv,fun x hx y hy => hp (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩)⟩

theorem simpleNear (hm : 3 ≤ m) (hl : HasStandardEuclideanChart L)
    {P : Set M} (hp : P.Finite) (g : SmoothMaps L S) (hs : ∀ z ∈ ends, Straight S g.val z)
    (hne : g.val 0 ≠ g.val 1) : ∃ U ∈ 𝓝ˢ ends, ∀ C ⊆ U, Simple g P C := by
  let := S.topologicalManifold.hausdorff
  have hg : Continuous g.val := continuous_iff_continuousAt.mpr fun x => (g.property x).1
  have hinj : InjOn g.val ends := by
    intro x hx y hy e
    rcases (show x = 0 ∨ x = 1 from hx) with rfl|rfl <;>
      rcases (show y = 0 ∨ y = 1 from hy) with rfl|rfl <;> first | rfl | exact (hne e).elim | exact (hne e.symm).elim
  have hpair : ∀ x ∈ ends, ∀ y ∈ ends, ∀ᶠ w : Line × Line in 𝓝 (x,y),
      g.val w.1 = g.val w.2 → w.1 = w.2 := by
    intro x hx y hy
    by_cases e : x = y
    · subst y
      obtain ⟨d,b,hd⟩ := hs x hx
      filter_upwards [continuousAt_fst.eventually hd,continuousAt_snd.eventually hd] with w hw hv he
      have hh := hw.2.symm.trans ((congrArg (fun z => (d.val z).val) he).trans hv.2)
      have h0 : w.1 0 = w.2 0 := add_right_cancel (congrFun hh ⟨0,by omega⟩)
      ext i
      rw [Subsingleton.elim i 0,h0]
    · exact ((ContinuousAt.ne_iff_eventually_ne (x := (x,y))
        (hg.comp continuous_fst).continuousAt (hg.comp continuous_snd).continuousAt).mp
          (fun he => e (hinj hx hy he))).mono fun _ hw he => (hw he).elim
  obtain ⟨U,hu,hi⟩ := squareEnds (P := fun x y => g.val x = g.val y → x = y) hpair
  have hh : ∀ᶠ z in 𝓝ˢ ends, Straight S g.val z ∧ (g.val z ∈ P → z ∈ ends) := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro z hz
    obtain ⟨d,b,hd⟩ := hs z hz
    have ha : ∀ᶠ w in 𝓝 z, g.val w ∈ (P \ {g.val z})ᶜ :=
      hg.continuousAt.eventually (hp.sdiff.isClosed.isOpen_compl.eventually_mem (by simp))
    filter_upwards [hd.eventually_nhds,ha,mem_nhdsSet_iff_forall.mp hu z hz] with w hw ha' hw'
    constructor
    · exact ⟨d,b,hw⟩
    · intro hP
      have he : g.val w = g.val z := by
        by_contra hn
        exact ha' ⟨hP,hn⟩
      rwa [hi w hw' z (subset_of_mem_nhdsSet hu hz) he]
  refine ⟨U ∩ {z | Straight S g.val z ∧ (g.val z ∈ P → z ∈ ends)},inter_mem hu hh,fun C hc =>
    ⟨fun x hx y hy => hi x (hc hx).1 y (hc hy).1,fun x hx => straightRegular hm hl g (hc hx).2.1,
      fun x hx => (hc hx).2.2⟩⟩

theorem apartNear (g h : SmoothMaps L S) (ha : Apart g h ends) :
    ∃ U ∈ 𝓝ˢ ends, Apart g h U := by
  let := S.topologicalManifold.hausdorff
  have hg : Continuous g.val := continuous_iff_continuousAt.mpr fun x => (g.property x).1
  have hh : Continuous h.val := continuous_iff_continuousAt.mpr fun x => (h.property x).1
  apply squareEnds (P := fun x y => g.val x ≠ h.val y)
  intro x hx y hy
  exact (ContinuousAt.ne_iff_eventually_ne (x := (x,y))
    (hg.comp continuous_fst).continuousAt (hh.comp continuous_snd).continuousAt).mp (ha x hx y hy)

theorem endpoints {g : SmoothMaps L S} {u : unitInterval → Space S}
    (hu : LiftArc g u) (hx : u 0 = x) (hy : u 1 = y) :
    g.val 0 = x.1 ∧ g.val 1 = y.1 :=
  ⟨(hu.2 0).symm.trans (congrArg (projection S) hx),
   (hu.2 1).symm.trans (congrArg (projection S) hy)⟩

theorem pairedPaths (hb : IsBoundaryless S) (hl : HasStandardEuclideanChart L)
    (hm : 3 ≤ m) {u v : Space S} (hx : Joined x u) (hy : Joined y v)
    (h0 : DoublePair f x.1 y.1) (h1 : DoublePair f u.1 v.1)
    (hne : f x.1 ≠ f u.1) (hp : (Bad f).Finite) :
    ∃ (g h : SmoothMaps L S) (a b : unitInterval → Space S),
      LiftArc g a ∧ LiftArc h b ∧ a 0 = x ∧ b 0 = y ∧ a 1 = u ∧ b 1 = v ∧
      Simple g (Bad f) univ ∧ Simple h (Bad f) univ ∧ Apart g h univ := by
  obtain ⟨g,a,ha,ax,au,sg⟩ := smoothEnds hb hl hx
  obtain ⟨h,b,hb',by',bv,sh⟩ := smoothEnds hb hl hy
  obtain ⟨g0,g1⟩ := endpoints ha ax au
  obtain ⟨h0',h1'⟩ := endpoints hb' by' bv
  obtain ⟨U,hu,hU⟩ := simpleNear hm hl hp g sg (by
    rw [g0,g1]; exact fun e => hne (congrArg f e))
  obtain ⟨V,hv,hV⟩ := simpleNear hm hl hp h sh (by
    rw [h0',h1']; exact fun e => hne (h0.2.trans ((congrArg f e).trans h1.2.symm)))
  have hap : Apart g h ends := by
    intro i hi j hj
    rcases (show i = 0 ∨ i = 1 from hi) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 from hj) with rfl|rfl <;> simp only [g0,g1,h0',h1']
    · exact h0.1
    · exact fun e => hne ((congrArg f e).trans h1.2.symm)
    · exact fun e => hne (h0.2.trans (congrArg f e.symm))
    · exact h1.1
  obtain ⟨W,hw,hW⟩ := apartNear g h hap
  obtain ⟨C,hc,hn,hs⟩ := shrinkEnds (inter_mem (inter_mem hu hv) hw)
  have c0 : (0 : Line) ∈ C := subset_of_mem_nhdsSet hn (.inl rfl)
  have c1 : (1 : Line) ∈ C := subset_of_mem_nhdsSet hn (.inr rfl)
  obtain ⟨G,H,rg,rh,sG,sH,ap⟩ := relative (intrinsicBoundary_euclidean L) hb hm C hc c0 c1
    (Bad f) hp.countable g h (hU C fun _ h => (hs h).1.1) (hV C fun _ h => (hs h).1.2)
    (fun i hi j hj => hW i (hs hi).2 j (hs hj).2)
  obtain ⟨A,hA,eA⟩ := liftRelative rg ha
  obtain ⟨B,hB,eB⟩ := liftRelative rh hb'
  exact ⟨G,H,A,B,hA,hB,(eA 0 c0).trans ax,(eB 0 c0).trans by',
    (eA 1 c1).trans au,(eB 1 c1).trans bv,sG,sH,ap⟩

theorem pairing : pairingType := by
  intro m a M _ _ S L T hS hm hl _ t f hf hp _ ht p r q z hpr hqz hne ho
  obtain ⟨x,y,u,v,s,hx,hy,hend,jx,jy,hs,hw⟩ :=
    chooseEnds hm t (ht p r hpr) (ht q z hqz) ho
  have ne : f x.1 ≠ f u.1 := by
    rw [hx]
    rcases hend with h|h
    · rwa [h.1]
    · rwa [h.2.1,← hqz.2]
  obtain ⟨g,h,A,B,ha,hb,ax,by',au,bv,sg,sh,ap⟩ :=
    pairedPaths hS.2 hl hm jx jy hs.1 hw.1 ne hp
  obtain ⟨g0,g1⟩ := endpoints ha ax au
  obtain ⟨h0,h1⟩ := endpoints hb by' bv
  have ig : IsSmoothImmersion L S g.val :=
    ⟨g.property,fun i => (regular_iff (intrinsicBoundary_euclidean L) g i).mp (sg.2.1 i trivial)⟩
  have ih : IsSmoothImmersion L S h.val :=
    ⟨h.property,fun i => (regular_iff (intrinsicBoundary_euclidean L) h i).mp (sh.2.1 i trivial)⟩
  have e0 : f (g.val 0) = f (h.val 0) := by rw [g0,h0]; exact hs.1.2
  have e1 : f (g.val 1) = f (h.val 1) := by rw [g1,h1]; exact hw.1.2
  have ng : f (g.val 0) ≠ f (g.val 1) := by rwa [g0,g1]
  have inj := imageInjective h sh (by rwa [← e0,← e1])
  refine ⟨g,h,A,B,s,g0.trans hx,h0.trans hy,?_,sg,sh,ap,ig,ih,composeImmersion hf ig,
    composeImmersion hf ih,imageInjective g sg ng,inj,imageMeet g h sg ap inj e0 e1,ha,hb,?_,?_,?_⟩
  · rwa [g1,h1]
  · rcases signValues hs with rfl|rfl <;> norm_num
  · rwa [ax,by']
  · rwa [au,bv]

/-- Apply to either arc and to either composite. Compact parameter sets
include the closed unit interval and any longer closed bounded interval. -/
theorem embeddedRestriction {g : Line → M} (hg : IsSmoothImmersion L S g)
    (hi : Function.Injective g) {K : Set Line} (hk : IsCompact K) :
    IsClosedEmbedding (fun z : K => g z.val) := by
  let := S.topologicalManifold.hausdorff
  let := isCompact_iff_compactSpace.mp hk
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg.1 x).1
  exact (hc.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)

/-- The standard global chart supplies an ambient orientation. -/
theorem euclideanOrientation {n : ℕ} (R : Manifold n .euclidean (Euclidean n))
    (hr : HasStandardEuclideanChart R) : Nonempty (DetData.SmoothOrientation R) := by
  obtain ⟨c,hc,hu,_⟩ := hr
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists R
  let Q := OrientationCover.coordinateLocal K c hc
  have h (x : Euclidean n) : x ∈ Q.domain := by
    change x ∈ c.source
    rw [hu]; trivial
  exact OrientationCover.orientation_of_section (fun x => Q.lift ⟨x,h x⟩)
    ((OrientationCover.continuous_lift Q).comp (continuous_id.subtype_mk h)) rfl

/-- Concatenating upstairs changes just the terminal orientation. -/
theorem insertLoop [ConnectedSpace M] (hn : ¬ Nonempty (DetData.SmoothOrientation S))
    (p : Path x y) :
    ∃ q : Path y (deck S y), (p.trans q) 1 = deck S y ∧
      projection S (q 0) = projection S (q 1) := by
  obtain ⟨q⟩ := reversing S hn y
  exact ⟨q,(p.trans q).target,by rw [q.source,q.target]; rfl⟩

end JointTopology.DPairArcs
