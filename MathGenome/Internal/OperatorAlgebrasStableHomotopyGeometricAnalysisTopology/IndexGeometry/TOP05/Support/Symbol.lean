import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Support
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ForgetBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Symbol

noncomputable section
namespace IndexGeometry.TOP05.Symbol
open GEO12 RelativeKSpec GluingSpec BundleKSpec Forget SymbolSpec
open scoped OnePoint unitInterval Topology
open Bundle Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Manifold}
abbrev ctChart (x : M) := trivializationAt (Model M →L[ℝ] ℝ)
  (fun x : M => Tangent M x →L[ℝ] Bundle.Trivial M ℝ x) x

theorem haus (M : Manifold) : T2Space (CoT M) := by
  apply t2_iff_nhds.mpr
  intro x y h
  have eq : x.proj = y.proj := tendsto_nhds_unique
    ((base M).continuous.continuousAt (x := x) |>.mono_left inf_le_left)
    ((base M).continuous.continuousAt (x := y) |>.mono_left inf_le_right)
  let e := (ctChart x.proj).toOpenPartialHomeomorph
  have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hy : y ∈ e.source := (ctChart _).mem_source.mpr
    (by rw [← eq]; exact FiberBundle.mem_baseSet_trivializationAt _ _ _)
  exact e.injOn hx hy (tendsto_nhds_unique ((e.continuousAt hx).mono_left inf_le_left)
    ((e.continuousAt hy).mono_left inf_le_right))

theorem localCompact (M : Manifold) [CompactSpace M] : LocallyCompactSpace (CoT M) := by
  let := haus M
  let : WeaklyLocallyCompactSpace (CoT M) := by
    constructor
    intro x
    let e := (ctChart x.proj).toOpenPartialHomeomorph
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    obtain ⟨K,hK,hs,hc⟩ := LocallyCompactSpace.local_compact_nhds (e x) e.target
      (e.open_target.mem_nhds (e.map_source hx))
    refine ⟨e.symm '' K, hc.image_of_continuousOn (e.continuousOn_symm.mono hs),?_⟩
    filter_upwards [e.open_source.mem_nhds hx,e.continuousAt hx hK] with y hy hk
    exact ⟨_,hk,e.left_inv hy⟩
  infer_instance

theorem contFlip : Continuous (flip (M := M)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(base M).continuous.continuousAt,?_⟩
  let e := ctChart x.proj
  have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  apply (e.toOpenPartialHomeomorph.continuousAt hx).snd.neg.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  have l := map_neg (e.linearMapAt ℝ y.proj) y.snd
  simp only [Trivialization.linearMapAt_apply, ite_eq_left (e.mem_source.mp hy)] at l
  exact l

open Gluing Gluing.Classification BundleGroup ProductOperator
variable [T2Space (CoT M)] [LocallyCompactSpace (CoT M)]

omit [T2Space (CoT M)] in
lemma cutExists [CompactSpace M] : Nonempty (Cut M) := by
  obtain ⟨K,hK,h,_⟩ := exists_compact_between (isCompact_range (origin M).continuous)
    isOpen_univ (Set.subset_univ _)
  exact ⟨⟨K,hK,interior K,isOpen_interior,interior_subset,fun x => h (Set.mem_range_self x)⟩⟩

lemma collapseExists (D : Cut M) : ∃ c, Collapses D c := by
  let := D.opened.locallyCompactSpace
  let j : D.U → D.K := fun x => ⟨x.val,D.sub x.property⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.inclusion D.sub (D.opened.preimage continuous_subtype_val)
  have r : Set.range j = (edge D)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact not_not.mpr y.property
    · intro h
      exact ⟨⟨x.val,not_not.mp h⟩,rfl⟩
  obtain ⟨d,h,b⟩ := Support.pairHomeo (closedEdge D) j hj r
  obtain ⟨c,l,k⟩ := Support.collapseOpen _
    (OnePoint.isOpenEmbedding_coe.comp D.opened.isOpenEmbedding_subtypeVal)
  refine ⟨⟨d.symm ∘ c,d.symm.continuous.comp c.continuous⟩,?_,?_⟩
  · intro x
    apply d.symm_apply_eq.mpr
    by_cases hx : x.val ∈ D.U
    · exact (l ⟨_,hx⟩).trans (b ⟨_,hx⟩).symm
    rw [collapse_on (closedEdge D) (⟨x,hx⟩ : edge D),h]
    exact k _ (by rintro ⟨y,e⟩; exact hx ((OnePoint.coe_injective e : y.val = x.val) ▸ y.property))
  · intro y hy
    apply d.symm_apply_eq.mpr
    rw [h]
    exact k _ (by rintro ⟨x,rfl⟩; exact hy ⟨j x,rfl⟩)

section Coordinates
open SymbolRules
variable {E F : SmoothBundle M ℂ} {m : ℕ} {V W : PlaneBundle ℂ M}
  {T : Type} [TopologicalSpace T]

section
omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)]
lemma column_eq (a x : M) (v : E.fiber x) : column E a x v = E.coord a x v := by
  funext i
  change (↑(E.coord a x v i).re + ↑(E.coord a x v i).im * Complex.I : ℂ) = _
  exact Complex.re_add_im _

lemma inFrame (hc : Closed M) (P : DifferentialOperator E F m) (a x : M)
    (hx : x ∈ operatorPatch E F a) (ξ : Cotangent M x) (v : E.fiber x) :
    F.coord a x (P.symbol x ξ v) =
      (polynomial P a x (fun i => ξ (chartBasis a x i))).mulVec (E.coord a x v) := by
  have l := change_column E x a x v
  have r := change_column F a x x (P.symbol x ξ v)
  simp only [column_eq] at l r
  rw [intrinsic hc P P rfl a x hx, ← Matrix.mulVec_mulVec, l, ← Matrix.mulVec_mulVec, ← r]
  simp only [DifferentialOperator.symbol, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]

lemma cotRead (q : T → CoT M) (hq : Continuous q) (z : T) :
    ContinuousAt (Y := Model M) (fun t i => ((q t).snd (chartBasis (q z).proj (q t).proj i) : ℝ)) z := by
  let a := (q z).proj
  let e := trivializationAt (Model M) (TangentSpace M.model) a
  have c := ((ctChart a).toOpenPartialHomeomorph.continuousAt
    (show q z ∈ (ctChart a).source from FiberBundle.mem_trivializationAt_proj_source)).snd.comp
      (hq.continuousAt (x := z))
  apply continuousAt_pi.mpr
  intro i
  apply (c.clm_apply (continuousAt_const (y := (Pi.single i 1 : Model M)))).congr_of_eventuallyEq
  filter_upwards [((base M).continuous.comp hq).continuousAt
    (e.open_baseSet.mem_nhds (show a ∈ e.baseSet from FiberBundle.mem_baseSet_trivializationAt _ _ _))]
    with t ht
  have ht' : (q t).proj ∈ e.baseSet := ht
  change (q t).snd (chartBasis a (q t).proj i) = (ctChart a (q t)).2 _
  unfold chartBasis
  dsimp only [e] at ht'
  simp only [dite_eq_left ht', Module.Basis.map_apply, Pi.basisFun_apply]
  change (q t).snd ((e.continuousLinearEquivAt ℝ _ ht').symm (Pi.single i 1)) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq]
  let u := trivializationAt ℝ (Bundle.Trivial M ℝ) a
  change _ = u.continuousLinearMapAt ℝ (q t).proj ((q t).snd (e.symmL ℝ _ (Pi.single i 1)))
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ u (show (q t).proj ∈ u.baseSet from Set.mem_univ _)]
  rfl

lemma readCoords (h : Underlying E V) (f : T → M) (hf : Continuous f)
    (v : ∀ t, E.fiber (f t)) (hv : Good V f (fun t => h.identify _ (v t))) (z : T) :
    ContinuousAt (fun t => E.coord (f z) (f t) (v t)) z := by
  unfold Good at hv
  simp_rw [Proof.point_frame] at hv
  have ce := IsEmbedding.sigmaMk («σ» := fun n => (V.part n).Total) (i := h.n)
  have c := (ce.isInducing.continuous_iff (f := fun t => (⟨⟨f t,h.level _⟩,Proof.frame h.charts _ (v t)⟩ : (V.part h.n).Total))).mpr hv |>.continuousAt (x := z)
  rw [FiberBundle.continuousAt_totalSpace] at c
  apply (h.charts.model.symm.toContinuousLinearEquiv.continuous.continuousAt.comp c.2).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt ((E.opened (f z)).mem_nhds (E.covers (f z)))] with t ht
  exact (congrArg h.charts.model.symm (Proof.readFrame h.charts (f z) (f t) ht (v t))).trans
    (LinearEquiv.symm_apply_apply _ _) |>.symm

lemma symbolGood (hc : Closed M) (P : DifferentialOperator E F m)
    (h : Underlying E V) (k : Underlying F W) (q : T → CoT M) (hq : Continuous q)
    (v : ∀ t, E.fiber (q t).proj) (hv : Good V (fun t => (q t).proj) (fun t => h.identify _ (v t))) :
    Good W (fun t => (q t).proj)
      (fun t => k.identify _ (P.symbol _ (q t).snd.toLinearMap (v t))) := by
  let f : T → M := fun t => (q t).proj
  have hf : Continuous f := (base M).continuous.comp hq
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Proof.point_continuousAt k f (fun t => P.symbol _ (q t).snd.toLinearMap (v t)) z hf.continuousAt
  let a := f z
  have ha : a ∈ operatorPatch E F a := ⟨⟨mem_extChartAt_source a,E.covers a⟩,F.covers a⟩
  have ho : IsOpen (operatorPatch E F a) := by
    unfold operatorPatch chartDomain
    rw [extChartAt_source]
    exact ((chartAt _ a).open_source.inter (E.opened a)).inter (F.opened a)
  let u : T → M × Model M := fun t => (f t,fun i => (q t).snd (chartBasis a (f t) i))
  have hu : ContinuousAt u z := hf.continuousAt.prodMk_nhds (cotRead q hq z)
  have cv := readCoords h f hf v hv z
  apply continuousAt_pi.mpr
  intro i
  have cm (j : Fin E.rank) :
      ContinuousAt (fun t => polynomial P a (u t).1 (u t).2 i j) z :=
    (((SymbolRules.smooth P a i j).continuousOn).continuousAt
      ((ho.prod isOpen_univ).mem_nhds (show u z ∈ _ from ⟨ha,Set.mem_univ _⟩))).comp hu
  have cs : ContinuousAt (fun t => ∑ j, polynomial P a (u t).1 (u t).2 i j * E.coord a (f t) (v t) j) z :=
    tendsto_finsetSum _ (fun j _ => (cm j).mul (continuousAt_pi.mp cv j))
  apply cs.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (ho.mem_nhds ha)] with t ht
  exact congrFun (inFrame hc P a (f t) ht (q t).snd.toLinearMap (v t)) i

end
omit [LocallyCompactSpace (CoT M)] in
lemma seamExists (hc : Closed M) (P : DifferentialOperator E F m) (hp : P.Elliptic)
    (h : Underlying E V) (k : Underlying F W) (D : Cut M) :
    ∃ s, Matches P h k D s := by
  have nz (y : edge D) : y.val.val.snd.toLinearMap ≠ 0 := by
    intro e
    apply y.property
    have eq : y.val.val = origin M y.val.val.proj := by
      obtain ⟨⟨⟨x,v⟩,hy⟩,hz⟩ := y
      have hv : v = 0 := ContinuousLinearMap.ext (fun w => DFunLike.congr_fun e w)
      subst v
      rfl
    rw [eq]
    exact D.contains _
  let s (y : edge D) : V.Fiber y.val.val.proj ≃ₗ[ℂ] W.Fiber y.val.val.proj :=
    let x := y.val.val.proj
    let ξ : Cotangent M x := y.val.val.snd.toLinearMap
    (((h.identify x).symm.trans (E.coord x x)).trans
      (LinearEquiv.ofBijective (Matrix.toLin' (P.symbolMatrix x ξ)) (hp x ξ (nz y)))).trans
        ((F.coord x x).symm.trans (k.identify x))
  have c : Along (single (V.pullback (foot D))) (single (W.pullback (foot D)))
      (inc (edge D)) (inc (edge D)) (fun y => s y) := by
    intro T _ b v hv
    let q := (inc (edge D)).comp b
    let f := (inc D.K).comp q
    let w := fun t => (h.identify (f t).proj).symm (v t)
    apply (pulled W (foot D) q q.continuous _).mpr
    apply symbolGood hc P h k f f.continuous w
    unfold w
    simp only [LinearEquiv.apply_symm_apply]
    exact (pulled V (foot D) q q.continuous v).mp hv
  refine ⟨⟨s,c,inverse_along _ c⟩,?_⟩
  intro y v
  change s y (h.identify _ v) = _
  simp only [s,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl
end Coordinates

lemma pullDiff {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {f : C(X,Y)} {p} (hp : Pulls f p)
    (G : PlaneBundle ℂ Y) (r : ℕ) :
    p (ofBundle G - ofBundle (.trivial ℂ Y r)) =
      ofBundle (G.pullback f) - ofBundle (.trivial ℂ X r) := by
  rw [map_sub,hp,hp,(@completion.{0,0} X _ _ _).2.1 (pullTrivial f r)]

variable {E F : SmoothBundle M ℂ} {m : ℕ} {V W : PlaneBundle ℂ M}
  {P : DifferentialOperator E F m} {h : Underlying E V} {k : Underlying F W}
  {D B : Cut M} {z w : KC M}

lemma existsClass (hc : Closed M) (hp : P.Elliptic) (h : Underlying E V)
    (k : Underlying F W) (D : Cut M) : ∃ z, Realizes P h k D z := by
  obtain ⟨s,hs⟩ := seamExists hc P hp h k D
  obtain ⟨c,hc'⟩ := collapseExists D
  let := compactPair (closedEdge D)
  let := hausdorffPair (closedEdge D)
  obtain ⟨v,G,r,d,e⟩ := Gluing.total (closedEdge D) (ofBundles _ _ s)
  obtain ⟨p,hp',_⟩ := pull c
  let l := Support.restrict c p hp' ∞ _ (hc'.2 _ (by simp))
  exact ⟨l v,s,c,G,r,hs,hc',d,(congrArg p e).trans (pullDiff hp' G r)⟩

omit [LocallyCompactSpace (CoT M)] in
lemma outside {c} (hc : Collapses D c) (x : CoT M) (hx : x ∉ D.U) :
    c ↑x = (pairSpace _ (closedEdge D)).point := by
  by_cases h : x ∈ D.K
  · exact (hc.1 ⟨x,h⟩).trans (collapse_on _ (⟨⟨x,h⟩,hx⟩ : edge D))
  exact hc.2 _ (by rintro ⟨y,e⟩; exact h ((OnePoint.coe_injective e : y.val = x) ▸ y.property))

variable {V' W' : PlaneBundle ℂ M} {h' : Underlying E V'} {k' : Underlying F W'}

lemma naturality (hz : Realizes P h k D z) (hw : Realizes P h' k' B w)
    (f : C(D.K,B.K)) (hf : Set.MapsTo f (edge D) (edge B))
    (j : C(OnePoint (CoT M),OnePoint (CoT M))) (p) (hp : Pulls j p)
    (onK : ∀ x : D.K, j ↑x.val = ↑(f x).val)
    (offK : ∀ x, x ∉ D.K → ∃ y : CoT M, j ↑x = ↑y ∧ y ∉ B.U) (inf : j ∞ = ∞)
    (compat : ∀ s t, Matches P h k D s → Matches P h' k' B t →
      IsRestriction (ofBundles _ _ s) (ofBundles _ _ t) f hf) :
    p w.val = z.val := by
  obtain ⟨s,c,G,r,hs,hc,d,ez⟩ := hz
  obtain ⟨t,b,H,n,ht,hb,e,ew⟩ := hw
  let := compactPair (closedEdge D)
  let := hausdorffPair (closedEdge D)
  let := compactPair (closedEdge B)
  let := hausdorffPair (closedEdge B)
  obtain ⟨l,hl,hl'⟩ := Descent.liftPair (closedEdge D) ((collapse _ (closedEdge B)).comp f)
    (pairSpace _ (closedEdge B)).point (fun x => collapse_on _ ⟨f x.val,hf x.property⟩)
  have comm : l.comp c = b.comp j := by
    ext x
    change l (c x) = b (j x)
    induction x using OnePoint.rec with
    | infty => rw [inf,hc.2 _ (by simp),hb.2 _ (by simp),hl']
    | coe x =>
      by_cases hx : x ∈ D.K
      · exact (congrArg l (hc.1 ⟨x,hx⟩)).trans ((hl _).trans
          ((hb.1 _).symm.trans (congrArg b (onK ⟨x,hx⟩).symm)))
      obtain ⟨y,hy,hy'⟩ := offK x hx
      rw [hy,outside hb y hy',outside hc x (fun q => hx (D.sub q)),hl']
  have dl := restrictDesc (h := closedEdge D) (compat s t hs ht) l
    (fun x => (hl x).symm) hl'.symm e
  obtain ⟨u,g,gu⟩ := reducedWitness d
  have a := gu.symm.trans (value g dl)
  obtain ⟨pc,hpc,_⟩ := pull c
  obtain ⟨pb,hpb,_⟩ := pull b
  obtain ⟨pl,hpl,_⟩ := pull l
  have cp := composition c l pc pl hpc hpl
  rw [comm] at cp
  have eq := (pull _).unique cp (composition j b p pb hp hpb)
  rw [ew,ez,← pullDiff hpb,← pullDiff hpc,a,← pullDiff hpl]
  exact DFunLike.congr_fun eq.symm _

omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] in
lemma scaleGood [CompactSpace M] {T : Type} [TopologicalSpace T] (x : C(T,M))
    (v : ∀ t, V.Fiber (x t)) (hv : Good V x v) (c : C(T,ℂ)) :
    Good V x (fun t => c t • v t) := by
  obtain ⟨_,⟨R⟩⟩ := embedding V
  apply (good_iff R x.continuous _).mpr
  simp only [map_smul]
  exact c.continuous.smul (R.ci x x.continuous v hv)

lemma phaseCont (m : ℕ) : Continuous (phase m) := by
  unfold phase
  fun_prop

/- The phase acts on the entire target bundle. Composing this family
with the seam gives the phase homotopy on any sphere bundle. -/
omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] in
lemma phaseFamily [CompactSpace M] (h : Underlying E V) (h' : Underlying E V') (m : ℕ) :
    ∃ i : Identification (single V) (single V') (cyl M) (cyl M),
      ∀ x t v, i.e (x,t) (h.identify x v) = phase m t • h'.identify x v := by
  obtain ⟨g,hg⟩ := Proof.compare h h'
  let l := isoId g
  refine ⟨⟨fun y => (l.e y.1).trans
    (LinearEquiv.smulOfNeZero ℂ _ (phase m y.2) (Complex.exp_ne_zero _)),?_,?_⟩,?_⟩
  · intro T _ b v hv
    exact scaleGood (V := V') ((cyl M).comp b) _ (l.cont ((cyl M).comp b) v hv)
      ⟨_,(phaseCont m).comp b.continuous.snd⟩
  · intro T _ b v hv
    exact l.back ((cyl M).comp b) _ (scaleGood (V := V') ((cyl M).comp b) v hv
      ⟨_,((phaseCont m).comp b.continuous.snd).inv₀ (fun _ => Complex.exp_ne_zero _)⟩)
  · intro x t v
    exact congrArg (phase m t • ·) (hg x v)

omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] in
lemma comparison [CompactSpace M] (h : Underlying E V) (h' : Underlying E V')
    (f : C(D.K,B.K)) (m : ℕ) (t : I) :
    ∃ i : Identification (single (V.pullback ((foot B).comp f)))
        (single (V'.pullback (foot B))) (ContinuousMap.id _) f,
      ∀ x v, i.e x (h.identify (foot B (f x)) v) = phase m t • h'.identify _ v := by
  obtain ⟨l,hl⟩ := phaseFamily h h' m
  let a := (foot B).comp f
  let b := (endpoint M t).comp a
  refine ⟨⟨fun x => l.e (b x),?_,?_⟩,fun x => hl (a x) t⟩
  · intro T _ q v hv
    apply (pulled V' (foot B) (f.comp q) (f.comp q).continuous _).mpr
    exact l.cont (b.comp q) v ((pulled V a q q.continuous v).mp hv)
  · intro T _ q v hv
    apply (pulled V a q q.continuous _).mpr
    exact l.back (b.comp q) v ((pulled V' (foot B) (f.comp q) (f.comp q).continuous v).mp hv)

lemma phaseStart (m : ℕ) : phase m 0 = 1 := by simp [phase]

lemma nested [CompactSpace M] (hz : Realizes P h k D z) (hw : Realizes P h' k' B w)
    (le : D.K ⊆ B.K) (sub : B.U ⊆ D.U) : w = z := by
  let f : C(D.K,B.K) := ⟨Set.inclusion le,continuous_subtype_val.subtype_mk _⟩
  have hf : Set.MapsTo f (edge D) (edge B) := fun _ hx hu => hx (sub hu)
  apply Subtype.ext
  refine naturality hz hw f hf (ContinuousMap.id _) _ identity (fun _ => rfl)
    (fun x hx => ⟨x,rfl,fun hy => hx (D.sub (sub hy))⟩) rfl ?_
  intro s t hs ht
  obtain ⟨i,hi⟩ := comparison h h' f m 0
  obtain ⟨j,hj⟩ := comparison k k' f m 0
  simp only [phaseStart,one_smul] at hi hj
  refine ⟨i,j,?_⟩
  intro x v
  obtain ⟨u,rfl⟩ := (h.identify x.val.val.proj).surjective v
  change j.e x.val (s.e x _) = t.e ⟨f x.val,hf x.property⟩ (i.e x.val _)
  rw [hs]
  exact (hj x.val _).trans (((ht ⟨f x.val,hf x.property⟩ u).symm).trans
    (congrArg (t.e ⟨f x.val,hf x.property⟩) (hi x.val u).symm))

lemma independent [CompactSpace M] (hc : Closed M) (hp : P.Elliptic)
    (hz : Realizes P h k D z) (hw : Realizes P h' k' B w) : w = z := by
  let L : Cut M := ⟨D.K ∪ B.K,D.compact.union B.compact,D.U ∩ B.U,D.opened.inter B.opened,
    fun _ hx => Or.inl (D.sub hx.1),fun x => ⟨D.contains x,B.contains x⟩⟩
  obtain ⟨u,hu⟩ := existsClass hc hp h k L
  exact (nested hw hu Set.subset_union_right Set.inter_subset_right).symm.trans
    (nested hz hu Set.subset_union_left Set.inter_subset_left)

omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] in
lemma parity (P : DifferentialOperator E F m) (x : M) (ξ : Cotangent M x) :
    P.symbol x (-ξ) = phase m 1 • P.symbol x ξ := by
  have ep : phase m 1 = (-1 : ℂ)^m := by
    simp only [phase,show (1 : I).val = 1 from rfl,Complex.ofReal_one,mul_one,mul_comm _ (m : ℂ),
      Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have hm := SymbolRules.homogeneous P x ξ (-1)
  simp only [neg_one_smul ℝ ξ,Complex.ofReal_neg,Complex.ofReal_one] at hm
  ext v
  simp only [ep,DifferentialOperator.symbol,hm,LinearMap.comp_apply,LinearMap.smul_apply,
    Matrix.toLin'_apply,map_smul]

omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] in
lemma twice (x : CoT M) : flip (flip x) = x := by
  cases x
  simp [SymbolSpec.flip]
  exact neg_neg _

def reflection (M : Manifold) : CoT M ≃ₜ CoT M :=
  ⟨⟨flip,flip,twice,twice⟩,contFlip,contFlip⟩

lemma reflected [CompactSpace M] (hc : Closed M) (hp : P.Elliptic)
    (hz : Realizes P h k D z) (p) (hp' : Pulls
      ⟨(reflection M).onePointCongr,(reflection M).onePointCongr.continuous⟩ p) :
    p z.val = z.val := by
  let L : Cut M := ⟨D.K ∪ flip '' D.K,D.compact.union (D.compact.image contFlip),
    D.U ∩ flip ⁻¹' D.U,D.opened.inter (D.opened.preimage contFlip),
    fun _ hx => Or.inl (D.sub hx.1),fun x => ⟨D.contains x,by
      change flip (origin M x) ∈ D.U
      rw [show flip (origin M x) = origin M x by change (⟨x,-0⟩ : CoT M) = ⟨x,0⟩; rw [neg_zero]]
      exact D.contains x⟩⟩
  have sub (x : CoT M) (hx : flip x ∈ L.U) : x ∈ D.U := by
    have a : flip (flip x) ∈ D.U := hx.2
    rwa [twice] at a
  obtain ⟨w,hw⟩ := existsClass hc hp h k L
  have eq := independent hc hp hz hw
  subst w
  let f : C(D.K,L.K) := ⟨fun x => ⟨flip x.val,Or.inr ⟨_,x.property,rfl⟩⟩,
    (contFlip.comp continuous_subtype_val).subtype_mk _⟩
  have hf : Set.MapsTo f (edge D) (edge L) := fun x hx hu => hx (sub x.val hu)
  refine naturality hz hw f hf _ p hp' (fun _ => rfl)
    (fun x hx => ⟨flip x,rfl,fun hy => hx (D.sub (sub x hy))⟩) rfl ?_
  intro s t hs ht
  obtain ⟨i,hi⟩ := comparison h h f m 0
  obtain ⟨j,hj⟩ := comparison k k f m 1
  simp only [phaseStart,one_smul] at hi
  refine ⟨i,j,?_⟩
  intro x v
  obtain ⟨u,rfl⟩ := (h.identify x.val.val.proj).surjective v
  change j.e x.val (s.e x _) = t.e ⟨f x.val,hf x.property⟩ (i.e x.val _)
  rw [hs]
  refine (hj x.val _).trans (Eq.trans ?_ ((ht ⟨f x.val,hf x.property⟩ u).symm.trans
    (congrArg (t.e ⟨f x.val,hf x.property⟩) (hi x.val u).symm)))
  change phase m 1 • k.identify _ (P.symbol _ x.val.val.snd.toLinearMap u) =
    k.identify x.val.val.proj (P.symbol _ (-x.val.val.snd.toLinearMap) u)
  rw [parity,LinearMap.smul_apply,map_smul]

lemma onZero [CompactSpace M] (hz : Realizes P h k D z) (p)
    (hp : Pulls (⟨fun x => ↑(origin M x),OnePoint.continuous_coe.comp (origin M).continuous⟩ :
          C(M,OnePoint (CoT M))) p) : p z.val = ofBundle V - ofBundle W := by
  obtain ⟨s,c,G,r,_,hc,d,ez⟩ := hz
  let := compactPair (closedEdge D)
  let := hausdorffPair (closedEdge D)
  let a : C(M,D.K) := ⟨fun x => ⟨origin M x,D.sub (D.contains x)⟩,
    (origin M).continuous.subtype_mk _⟩
  let b : C(M,OnePoint (CoT M)) := ⟨_,OnePoint.continuous_coe.comp (origin M).continuous⟩
  obtain ⟨pc,hpc,_⟩ := pull c
  obtain ⟨pa,hpa,_⟩ := pull a
  obtain ⟨pq,hpq,_⟩ := pull (collapse _ (closedEdge D))
  obtain ⟨pf,hpf,_⟩ := pull (foot D)
  have eq : c.comp b = (collapse _ (closedEdge D)).comp a := ContinuousMap.ext fun x => hc.1 (a x)
  have cp := composition b c p pc hp hpc
  rw [eq] at cp
  have e := (pull _).unique cp (composition a _ pa pq hpa hpq)
  have e' := (pull (ContinuousMap.id M)).unique (composition a (foot D) pa pf hpa hpf) identity
  rw [ez,← pullDiff hpc,← AddMonoidHom.comp_apply,e,AddMonoidHom.comp_apply,
    Gluing.forget d pq hpq (atomRep _) (atomRep _),map_sub,← hpf,← hpf,
    ← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,e']
  rfl

theorem construction : SymbolSpec.construction := by
  intro M hc E F m P hp
  let := hc.1
  let := haus M
  let := localCompact M
  obtain ⟨D⟩ := cutExists (M := M)
  obtain ⟨V,⟨h⟩⟩ := Proof.existsUnderlying E
  obtain ⟨W,⟨k⟩⟩ := Proof.existsUnderlying F
  obtain ⟨z,hz⟩ := existsClass hc hp h k D
  refine ⟨inferInstance,inferInstance,⟨D⟩,phaseCont m,phaseStart m,fun _ => Complex.exp_ne_zero _,parity P,
    z,reflection M,fun _ => rfl,reflected hc hp hz,?_⟩
  · intro V' W' h' k'
    have allD (B : Cut M) : Realizes P h' k' B z := by
      obtain ⟨w,hw⟩ := existsClass hc hp h' k' B
      exact independent hc hp hz hw ▸ hw
    exact ⟨fun B w => ⟨independent hc hp hz,fun e => e.symm ▸ allD B⟩,
      fun _ => onZero (allD D)⟩


section Discrete
variable {X : Type} [TopologicalSpace X] [DiscreteTopology X]

lemma discreteGood {A B : PlaneBundle ℂ X}
    (e : ∀ x, A.Fiber x ≃ₗ[ℂ] B.Fiber x)
    {T : Type} [TopologicalSpace T] (x : T → X) (hx : Continuous x)
    (u : ∀ t, A.Fiber (x t)) (hu : Good A x u) :
    Good B x (fun t => e (x t) (u t)) := by
  let f : C(T,X) := ⟨x,hx⟩
  apply discreteLocal f
  intro y
  let v : Level f y → A.Fiber y := fun t => move A t.property (u t.val)
  have hv : Continuous v := by
    apply (fixedGood A y v).mp
    exact (Continuous.comp hu continuous_subtype_val).congr fun t =>
      (move_point A t.property _).symm
  let l := (e y).toContinuousLinearEquiv
  apply ((fixedGood B y _).mpr (l.continuous.comp hv)).congr
  rintro ⟨t,rfl⟩
  rfl

lemma byRank [CompactSpace X] [T2Space X] (b c : K0 X)
    (h : ∀ x, rankAt ℂ x b = rankAt ℂ x c) : b = c := by
  obtain ⟨A,B,hAB⟩ := BundleK.exists_difference (b-c)
  apply sub_eq_zero.mp
  rw [hAB,sub_eq_zero]
  have dim (x : X) : Module.finrank ℂ (A.Fiber x) = Module.finrank ℂ (B.Fiber x) := by
    have g := congrArg (rankAt ℂ x) hAB
    rw [map_sub,h,sub_self,map_sub,rankBundle,rankBundle] at g
    rw [Support.fiberDimension,Support.fiberDimension]
    omega
  let e := fun x => (ContinuousLinearEquiv.ofFinrankEq (dim x)).toLinearEquiv
  apply BundleK.ofBundle_iso
  refine isoOf e ?_
  intro T _ x hx u
  refine ⟨discreteGood e x hx u,fun hu => ?_⟩
  simpa only [LinearEquiv.symm_apply_apply] using
    discreteGood (A := B) (B := A) (fun y => (e y).symm) x hx _ hu
end Discrete

omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] in
lemma discreteZero (h : M.dim = 0) : DiscreteTopology M := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  let e := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x
  have hx : x ∈ e.source := mem_chart_source _ _
  suffices e.source = {x} by rw [← this]; exact e.open_source
  exact Set.Subset.antisymm (fun y hy => e.injOn hy hx (Subtype.ext (funext fun i =>
    False.elim (by have := i.isLt; omega)))) (Set.singleton_subset_iff.mpr hx)

omit [T2Space (CoT M)] [LocallyCompactSpace (CoT M)] in
lemma underlyingRank (h : Underlying E V) (x : M) : V.rank x = E.rank := by
  rw [← Support.fiberDimension,← (h.identify x).finrank_eq,
    (E.coord x x).finrank_eq,Module.finrank_fin_fun]

section Pieces
variable {J : Type} (N : J → Manifold)
  [∀ i, T2Space (CoT (N i))] [∀ i, LocallyCompactSpace (CoT (N i))]

lemma sumLocal : LocallyCompactSpace (CotSum N) := by
  let : WeaklyLocallyCompactSpace (CotSum N) := by
    constructor
    rintro ⟨i,x⟩
    obtain ⟨K,hc,hK⟩ := exists_compact_mem_nhds x
    refine ⟨Sigma.mk i '' K,hc.image continuous_sigmaMk,?_⟩
    rw [Sigma.nhds_mk]
    exact image_mem_map hK
  infer_instance

def sumFlip (y : CotSum N) : CotSum N := ⟨y.1,flip y.2⟩
omit [∀ i, T2Space (CoT (N i))] [∀ i, LocallyCompactSpace (CoT (N i))] in
lemma sumTwice (y : CotSum N) : sumFlip N (sumFlip N y) = y :=
  congrArg (Sigma.mk y.1) (twice y.2)
omit [∀ i, T2Space (CoT (N i))] [∀ i, LocallyCompactSpace (CoT (N i))] in
lemma sumCont : Continuous (sumFlip N) :=
  continuous_sigma_iff.mpr fun i => continuous_sigmaMk.comp (contFlip (M := N i))
def sumReflection : CotSum N ≃ₜ CotSum N :=
  ⟨⟨sumFlip N,sumFlip N,sumTwice N,sumTwice N⟩,sumCont N,sumCont N⟩

variable [LocallyCompactSpace (CotSum N)]

lemma extendUnique (i : J) (w : KC (N i)) :
    ∃ v, ∀ u, Extends N i w u ↔ u = v := by
  obtain ⟨c,p,l,h,k,hp,hl⟩ := Support.extension
    (@Sigma.mk J (fun j => CoT (N j)) i) IsOpenEmbedding.sigmaMk
  refine ⟨l w,fun u => ⟨?_,fun e => e.symm ▸ ⟨c,p,h,k,hp,hl w⟩⟩⟩
  rintro ⟨d,q,a,b,hq,hu⟩
  have eq : d = c := by
    apply ContinuousMap.ext; intro x
    by_cases hx : x ∈ Set.range (fun y => (↑(Sigma.mk i y : CotSum N) : OnePoint (CotSum N)))
    · obtain ⟨y,rfl⟩ := hx
      exact (a y).trans (h y).symm
    exact (b x hx).trans (k x hx).symm
  subst d
  exact Subtype.ext (hu.trans (((pull c).unique hq hp) ▸ (hl w).symm : q w.val = _))

omit [∀ i, T2Space (CoT (N i))] [∀ i, LocallyCompactSpace (CoT (N i))] [LocallyCompactSpace (CotSum N)] in
lemma otherPiece {i j : J} (h : i ≠ j) (x : CoT (N j)) :
    (↑(Sigma.mk j x : CotSum N) : OnePoint (CotSum N)) ∉
      Set.range (fun y => (↑(Sigma.mk i y : CotSum N) : OnePoint (CotSum N))) :=
  fun ⟨_,e⟩ => h (congrArg Sigma.fst (OnePoint.coe_injective e))

abbrev lifted {X : Type} [TopologicalSpace X] (a : X ≃ₜ X) :
    C(OnePoint X,OnePoint X) := ⟨a.onePointCongr,a.onePointCongr.continuous⟩

lemma extendReflect (i : J) {w : KC (N i)} {v : compactSupport 0 (CotSum N)}
    (hv : Extends N i w v)
    (hw : ∀ p, Pulls (lifted (reflection (N i))) p → p w.val = w.val)
    (p) (hp : Pulls (lifted (sumReflection N)) p) : p v.val = v.val := by
  obtain ⟨c,q,h,k,hq,hv'⟩ := hv
  let a := lifted (sumReflection N)
  let b := lifted (reflection (N i))
  have eq : c.comp a = b.comp c := by
    apply ContinuousMap.ext
    intro x
    change c (a x) = b (c x)
    induction x using OnePoint.rec with
    | infty =>
      have hi := k ∞ (by simp)
      change c ∞ = b (c ∞)
      rw [hi]
      rfl
    | coe x =>
      obtain ⟨j,y⟩ := x
      change c ↑(Sigma.mk j (flip y) : CotSum N) = b (c ↑(Sigma.mk j y : CotSum N))
      by_cases e : i = j
      · subst j
        rw [h,h]
        rfl
      rw [k _ (otherPiece N e _), k _ (otherPiece N e _)]
      rfl
  obtain ⟨r,hr,_⟩ := pull b
  have cp := composition a c p q hp hq
  rw [eq] at cp
  have u := (pull _).unique cp (composition c b q r hq hr)
  rw [hv',← AddMonoidHom.comp_apply,u,AddMonoidHom.comp_apply,hw r hr]

lemma piece (hc : Closed M) [CompactSpace M] (P : DifferentialOperator E F m)
    (hp : P.Elliptic) :
    ∃ w : KC M, (∀ p, Pulls (lifted (reflection M)) p → p w.val = w.val) ∧
    (∀ x, rankAt ℂ (↑(origin M x) : OnePoint (CoT M)) w.val =
      (E.rank : ℤ) - F.rank) ∧
    ∀ {V W : PlaneBundle ℂ M} (h : Underlying E V) (k : Underlying F W),
      ∀ D u, Realizes P h k D u ↔ u = w := by
  obtain ⟨D⟩ := cutExists (M := M)
  obtain ⟨V,⟨h⟩⟩ := Proof.existsUnderlying E
  obtain ⟨W,⟨k⟩⟩ := Proof.existsUnderlying F
  obtain ⟨w,hw⟩ := existsClass hc hp h k D
  refine ⟨w,reflected hc hp hw,?_,?_⟩
  · intro x
    let b : C(M,OnePoint (CoT M)) := ⟨_,OnePoint.continuous_coe.comp (origin M).continuous⟩
    obtain ⟨p,hp',_⟩ := pull b
    change rankAt ℂ (b x) w.val = _
    rw [← Support.rankPull b p hp',onZero hw p hp',map_sub,rankBundle,rankBundle,
      underlyingRank h,underlyingRank k]
  intro V' W' l r B u
  obtain ⟨v,hv⟩ := existsClass hc hp l r B
  exact ⟨independent hc hp hw,fun e => (e.trans (independent hc hp hw hv).symm).symm ▸ hv⟩

lemma sumValue [Fintype J] (v : J → compactSupport 0 (CotSum N)) :
    (∑ i, v i).val = ∑ i, (v i).val := by
  exact map_sum (evaluation ℂ (∞ : OnePoint (CotSum N))).ker.subtype v _

theorem assembly : SymbolSpec.assembly := by
  classical
  intro J _ N hc E F m P hp
  let : ∀ i, CompactSpace (N i) := fun i => (hc i).1
  let : ∀ i, T2Space (CoT (N i)) := fun i => haus _
  let : ∀ i, LocallyCompactSpace (CoT (N i)) := fun i => localCompact _
  let := sumLocal N
  choose w hw using fun i => piece (hc i) (P i) (hp i)
  choose v hv using fun i => extendUnique N i (w i)
  have extn (i : J) := (hv i (v i)).mpr rfl
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,∑ i, v i,sumReflection N,
    fun _ _ => rfl,?_,?_,w,v,rfl,fun i => ⟨cutExists,hv i,(hw i).2.2⟩⟩
  · intro p h
    rw [sumValue,map_sum]
    exact Finset.sum_congr rfl fun i _ => extendReflect N i (extn i) (hw i).1 p h
  intro hd p h
  let : ∀ i, DiscreteTopology (N i) := fun i => discreteZero (hd i)
  let : DiscreteTopology (BaseSum N) := discreteTopology_iff_isOpen_singleton.mpr (by
    rintro ⟨i,x⟩
    simpa only [Set.image_singleton] using (isOpenMap_sigmaMk («σ» := fun j => (N j).carrier) (i := i)
      {x} (isOpen_discrete _)))
  apply byRank
  rintro ⟨i,x⟩
  rw [Support.rankPull _ _ h,sumValue,map_sum,map_sub,rankBundle,rankBundle]
  rw [Finset.sum_eq_single i]
  · obtain ⟨c,q,a,_,hq,eq⟩ := extn i
    rw [eq,Support.rankPull _ _ hq]
    change rankAt ℂ (c ↑(Sigma.mk i (origin (N i) x) : CotSum N)) (w i).val = _
    rw [a]
    exact (hw i).2.1 x
  · intro j _ ne
    obtain ⟨c,q,_,b,hq,eq⟩ := extn j
    rw [eq,Support.rankPull _ _ hq]
    change rankAt ℂ (c ↑(Sigma.mk i (origin (N i) x) : CotSum N)) (w j).val = 0
    rw [b _ (otherPiece N ne (origin (N i) x))]
    exact Support.rankZero (∞ : OnePoint (CoT (N j))) (w j)
  · simp
end Pieces
end IndexGeometry.TOP05.Symbol
