import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualFraming
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_5
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopicAttachments

noncomputable section
namespace IndexGeometry.TOP08.Surgery
open Geometry P202.Attachments
open scoped unitInterval
variable {M : Space} {p q : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

private def disk (x : D p) : P202.Cellular.Disk (p+1) :=
  ⟨x.val, by simpa using x.property⟩

private def back (x : P202.Cellular.Disk (p+1)) : D p :=
  ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩

private def ret (t : I) (x : D p) := cylinderRetract (p+1) (t,disk x)

private theorem ret_fixed (t : I) (x : D p) (h : t = 0 ∨ ‖x.val‖ = 1) :
    (ret t x).val = (t,disk x) :=
  cylinderSqueeze_fixed _ _ _ h

private theorem ret_cases (t : I) (x : D p) :
    (∃ u : D p, (ret t x).val = (0,disk u)) ∨
    ∃ (s : I) (u : S p), (ret t x).val = (s,disk (edge u)) := by
  rcases (ret t x).property with h|h
  · exact .inl ⟨back (ret t x).val.2, Prod.ext h rfl⟩
  · exact .inr ⟨_, ⟨_,mem_sphere_zero_iff_norm.mpr h⟩, rfl⟩

/-- A disk and a homotopy on its boundary with common parameter space Z. -/
private structure Data (p : ℕ) (Z Y : Type) [TopologicalSpace Z] [TopologicalSpace Y] where
  d : D p → Z → Y
  b : I → S p → Z → Y
  hd : Continuous (Function.uncurry d)
  hb : Continuous (fun w : (I × S p) × Z => b w.1.1 w.1.2 w.2)
  eq : ∀ u z, d (edge u) z = b 0 u z

namespace Data
variable [LocallyCompactSpace Z] (L : Data p Z Y)

private def paste : C(EndSide (p+1) 0, C(Z,Y)) :=
  boundaryPasting _ _
    (⟨fun w => L.d (back w.1) w.2, L.hd.comp
      (((continuous_fst.subtype_val).subtype_mk _).prodMk continuous_snd)⟩ :
      C(P202.Cellular.Disk (p+1) × Z,Y)).curry
    (⟨_,L.hb⟩ : C((I × S p) × Z,Y)).curry (by
      intro u
      exact ContinuousMap.ext (L.eq u))

private def run (t : I) (x : D p) (z : Z) := L.paste (ret t x) z

@[fun_prop] private theorem cont {T : Type} [TopologicalSpace T]
    {t : T → I} {x : T → D p} {z : T → Z}
    (ht : Continuous t) (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun w => L.run (t w) (x w) (z w)) :=
  (L.paste.continuous.comp ((cylinderRetract _).continuous.comp
    (ht.prodMk (hx.subtype_val.subtype_mk _)))).eval hz

omit [LocallyCompactSpace Z] in
private theorem bot {t : I} {x u : D p} (h : (ret t x).val = (0,disk u)) (z : Z) :
    L.run t x z = L.d u z := by
  have e : ret t x = (⟨(0,disk u), Or.inl rfl⟩ : EndSide (p+1) 0) := Subtype.ext h
  unfold run paste
  rw [e, boundaryPasting_bottom]
  rfl

omit [LocallyCompactSpace Z] in
private theorem side {t : I} {x : D p} {s : I} {u : S p}
    (h : (ret t x).val = (s,disk (edge u))) (z : Z) :
    L.run t x z = L.b s u z := by
  have e : ret t x = (⟨(s,P202.Cellular.boundaryInclusion _ u), Or.inr
    (mem_sphere_zero_iff_norm.mp u.property)⟩ : EndSide (p+1) 0) := Subtype.ext h
  unfold run paste
  rw [e, boundaryPasting_side]
  rfl

omit [LocallyCompactSpace Z] in
@[simp] private theorem zero (x : D p) (z : Z) : L.run 0 x z = L.d x z :=
  L.bot (ret_fixed _ _ (.inl rfl)) z

omit [LocallyCompactSpace Z] in
@[simp] private theorem wall (t : I) (u : S p) (z : Z) : L.run t (edge u) z = L.b t u z :=
  L.side (ret_fixed _ _ (.inr (mem_sphere_zero_iff_norm.mp u.property))) z
end Data

private def descend {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    {U : Type} {i : U → X} {j : U → W}
    (f : C(X,Y)) (g : C(W,Y)) (h : ∀ u, f (i u) = g (j u)) :
    C(Quot (glue i j),Y) where
  toFun := Quot.lift (Sum.elim f g) (by rintro _ _ ⟨u,rfl,rfl⟩; exact h u)
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨f.continuous,g.continuous⟩)

private def family {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    {U : Type} {i : U → X} {j : U → W}
    (f : C(X × I,Y)) (g : C(W × I,Y)) (h : ∀ u t, f (i u,t) = g (j u,t)) :
    C(I × Quot (glue i j),Y) :=
  ((descend (i := i) (j := j) f.curry g.curry
    (fun u => ContinuousMap.ext (h u))).uncurry).comp ContinuousMap.prodSwap

private instance diskLC : LocallyCompactSpace (D q) :=
  (isClosed_le continuous_norm continuous_const).locallyCompactSpace

private def scale (t : I) (y : D q) : D q :=
  ⟨t.val • y.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans y.property⟩

@[fun_prop] private theorem scale_cont {T : Type} [TopologicalSpace T]
    {t : T → I} {y : T → D q} (ht : Continuous t) (hy : Continuous y) :
    Continuous (fun w => scale (t w) (y w)) :=
  (ht.subtype_val.smul hy.subtype_val).subtype_mk _

@[simp] private lemma scale_zero (y : D q) : scale 0 y = center q := by
  ext1; simp [scale, center]
@[simp] private lemma scale_one (y : D q) : scale 1 y = y := by
  ext1; simp [scale]
@[simp] private lemma scale_center (t : I) : scale t (center q) = center q := by
  ext1; simp [scale,center]

variable (A : Datum M p q)
private def cellMap : C(D p, Cell A) :=
  ⟨fun x => Quot.mk _ (.inr x),continuous_quot_mk.comp continuous_inr⟩

@[fun_prop] private lemma cyl_cont : Continuous (cylinder A) :=
  continuous_quot_mk.comp continuous_inl
@[fun_prop] private lemma blk_cont : Continuous (block A) :=
  continuous_quot_mk.comp continuous_inr
@[fun_prop] private lemma a_cont : Continuous A.a := A.embedding.continuous

private lemma joinBlock (x : S p) (y : D q) :
    block A (edge x,y) = cylinder A (A.a (x,y),1) :=
  (Quot.sound ⟨(x,y),rfl,rfl⟩).symm

private lemma joinCell (x : S p) : cellMap A (edge x) = base A (core A x) :=
  (Quot.sound ⟨x,rfl,rfl⟩).symm

private def radial : Data p (D q) (Cell A) where
  d x _ := cellMap A x
  b t u y := base A (A.a (u,scale t y))
  hd := by unfold Function.uncurry; fun_prop
  hb := by fun_prop
  eq u y := by rw [scale_zero]; exact joinCell A u

private def vertical : Data p (D q) (Trace A) where
  d x y := block A (x,y)
  b t u y := cylinder A (A.a (u,y),unitInterval.symm t)
  hd := blk_cont A
  hb := by fun_prop
  eq u y := by rw [unitInterval.symm_zero]; exact joinBlock A u y

/-- Collapse the cylinder and extend the radial attaching homotopy over the block. -/
private def shrink : C(Trace A, Cell A) :=
  descend (i := fun z : Foot p q => (A.a z,(1 : I))) (j := fun z => (edge z.1,z.2))
    ⟨fun w => base A w.1,by fun_prop⟩
    ⟨fun w => (radial A).run 1 w.1 w.2,by fun_prop⟩ (by
      intro z
      change base A (A.a z) = (radial A).run 1 (edge z.1) z.2
      rw [Data.wall]; simp [radial])

/-- Lower the boundary of the core disk along the cylinder to the incoming level. -/
private def expand : C(Cell A, Trace A) :=
  descend (i := core A) (j := edge) (start A)
    ⟨fun x => (vertical A).run 1 x (center q),by fun_prop⟩ (by
      intro u
      change start A (core A u) = (vertical A).run 1 (edge u) (center q)
      rw [Data.wall]; simp [vertical]; rfl)

private def advance (r t : I) : I :=
  ⟨min 1 (r.val + t.val),le_min zero_le_one (add_nonneg r.property.1 t.property.1),
    min_le_left _ _⟩

@[simp] private lemma advance_zero (t : I) : advance 0 t = t := by
  ext1; simp [advance,min_eq_right t.property.2]
@[simp] private lemma advance_start (r : I) : advance r 0 = r := by
  ext1; simp [advance,min_eq_right r.property.2]
@[simp] private lemma advance_end (r : I) : advance r (unitInterval.symm r) = 1 := by
  ext1; simp [advance]

/-- At height r start with the disk lowered to that height over r y.
Extend along the remaining segment from r y to y. -/
private def sweep : Data p (I × D q) (Trace A) where
  d x z := (vertical A).run (unitInterval.symm z.1) x (scale z.1 z.2)
  b t u z := cylinder A (A.a (u,scale (advance z.1 t) z.2),z.1)
  hd := by unfold Function.uncurry; fun_prop
  hb := by unfold advance; fun_prop
  eq u z := by rw [Data.wall, advance_start]; simp [vertical]

private def sweepCell : Data p I (Cell A) where
  d x r := (radial A).run (unitInterval.symm r) x (center q)
  b _ u _ := base A (core A u)
  hd := by unfold Function.uncurry; fun_prop
  hb := (base A).continuous.comp (A.embedding.continuous.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_const))
  eq u r := by rw [Data.wall]; simp [radial,core]

private lemma sweep_zero (x : D p) (y : D q) :
    (sweep A).run 1 x (0,y) = expand A ((radial A).run 1 x y) := by
  rcases ret_cases 1 x with ⟨u,h⟩ | ⟨s,u,h⟩
  · rw [Data.bot _ h, Data.bot _ h]
    change (vertical A).run (unitInterval.symm 0) u (scale 0 y) = expand A (cellMap A u)
    rw [unitInterval.symm_zero,scale_zero]
    rfl
  · rw [Data.side _ h, Data.side _ h]
    change cylinder A (A.a (u,scale (advance 0 s) y),0) = _
    rw [advance_zero]
    rfl

private lemma cell_zero (x : D p) :
    (sweepCell A).run 1 x 0 = shrink A ((vertical A).run 1 x (center q)) := by
  rcases ret_cases 1 x with ⟨u,h⟩ | ⟨s,u,h⟩
  · rw [Data.bot _ h, Data.bot _ h]
    change (radial A).run (unitInterval.symm 0) u (center q) = _
    rw [unitInterval.symm_zero]
    rfl
  · rw [Data.side _ h, Data.side _ h]
    rfl

private def leftMotion : C(I × Trace A,Trace A) :=
  family (i := fun z : Foot p q => (A.a z,(1 : I))) (j := fun z => (edge z.1,z.2))
    ⟨fun w => cylinder A (w.1.1,w.1.2 * w.2),by fun_prop⟩
    ⟨fun w => (sweep A).run (unitInterval.symm w.2) w.1.1 (w.2,w.1.2),by fun_prop⟩ (by
      intro z r
      change cylinder A (A.a z,1*r) = (sweep A).run (unitInterval.symm r) (edge z.1) (r,z.2)
      rw [Data.wall]; simp [sweep])

private def rightMotion : C(I × Cell A,Cell A) :=
  family (i := core A) (j := edge)
    ⟨fun w => base A w.1,by fun_prop⟩
    ⟨fun w => (sweepCell A).run (unitInterval.symm w.2) w.1 w.2,by fun_prop⟩ (by
      intro u r
      change base A (core A u) = (sweepCell A).run (unitInterval.symm r) (edge u) r
      rw [Data.wall]; rfl)

private def leftInverse :
    ((expand A).comp (shrink A)).HomotopyRel (ContinuousMap.id _) (Set.range (start A)) where
  toContinuousMap := leftMotion A
  map_zero_left := by
    intro v
    refine Quot.inductionOn v ?_
    rintro (⟨m,t⟩|⟨x,y⟩)
    · change cylinder A (m,t*0) = cylinder A (m,0)
      rw [mul_zero]
    · change (sweep A).run (unitInterval.symm 0) x (0,y) = _
      rw [unitInterval.symm_zero]
      exact sweep_zero A x y
  map_one_left := by
    intro v
    refine Quot.inductionOn v ?_
    rintro (⟨m,t⟩|⟨x,y⟩)
    · change cylinder A (m,t*1) = cylinder A (m,t)
      rw [mul_one]
    · change (sweep A).run (unitInterval.symm 1) x (1,y) = block A (x,y)
      rw [unitInterval.symm_one,Data.zero]
      change (vertical A).run (unitInterval.symm 1) x (scale 1 y) = _
      rw [unitInterval.symm_one,scale_one,Data.zero]; rfl
  prop' := by
    rintro t _ ⟨m,rfl⟩
    change cylinder A (m,0*t) = cylinder A (m,0)
    rw [zero_mul]

private def rightInverse :
    ((shrink A).comp (expand A)).HomotopyRel (ContinuousMap.id _) (Set.range (base A)) where
  toContinuousMap := rightMotion A
  map_zero_left := by
    intro v
    refine Quot.inductionOn v ?_
    rintro (m|x)
    · rfl
    · change (sweepCell A).run (unitInterval.symm 0) x 0 = _
      rw [unitInterval.symm_zero]
      exact cell_zero A x
  map_one_left := by
    intro v
    refine Quot.inductionOn v ?_
    rintro (m|x)
    · rfl
    · change (sweepCell A).run (unitInterval.symm 1) x 1 = cellMap A x
      rw [unitInterval.symm_one,Data.zero]
      change (radial A).run (unitInterval.symm 1) x (center q) = _
      rw [unitInterval.symm_one,Data.zero]; rfl
  prop' := by rintro t _ ⟨m,rfl⟩; rfl

theorem relativeCell : relativeCellType := by
  intro M p q A
  exact ⟨⟨shrink A,expand A,fun _ => rfl,fun _ => rfl,leftInverse A,rightInverse A⟩⟩

end IndexGeometry.TOP08.Surgery

namespace IndexGeometry.TOP08.Surgery
open Geometry Topology Set JointTopology.HandleData
open IndexGeometry.TOP08.Rounding

private def ofPlots {M N : Space} (e : M ≃ₜ N)
    (h : ∀ z, matchesAt (charts M.presentation) (charts N.presentation) e z) :
    Diffeo M N where
  toEquiv := e.toEquiv
  contMDiff_toFun := fun x => smooth_of_testing x (fun d s f z hx => (h x d s f z hx).mp)
  contMDiff_invFun := by
    apply show ∀ g : N → M, (∀ y, ∀ d (s : Set (SmoothManifolds.ModelData.Euclidean d))
        (f : s → N) (x : s), f x = y → charts N.presentation s f x →
          charts M.presentation s (g ∘ f) x) → GEO12.Smooth N M g from
      fun _ hh y => smooth_of_testing y (hh y)
    intro y d s f x _ hf
    apply (h _ d s (e.symm ∘ f) x rfl).mpr
    rwa [show e ∘ e.symm ∘ f = f from funext fun z => e.apply_symm_apply (f z)]

variable {M : Space} {p q : ℕ} {A : Datum M p q}
  {G : Germs A} (P : Presentation A G)

/-- Passing a comparison of the raw rounded quotients through the two
presentations also determines the smooth map of the restored levels. -/
theorem comparePresentations {B : Datum P.N q p} {H : Germs B} (Q : Presentation B H)
    (t : Trace B ≃ₜ Trace A)
    (ht : ∀ z, matchesAt (tracePlots B H) (tracePlots A G) t z)
    (hr : range (t ∘ outgoingMap B) = range (incoming A)) :
    ∃ (e : Diffeo Q.W P.W) (l : Diffeo Q.N M),
      (∀ x, e (Q.body x) = P.body (t x)) ∧
      (∀ y, e (Q.body (outgoingMap B y)) = P.body (incoming A (l (Q.level y)))) := by
  let u := Q.body.symm.trans (t.trans P.body)
  have hu (x) : u (Q.body x) = P.body (t x) := by simp [u]
  have hplots : ∀ z, matchesAt (charts Q.W.presentation) (charts P.W.presentation) u z := by
    intro z d s f x _
    let g := Q.body.symm ∘ f
    have e : Q.body ∘ g = f := funext fun y => Q.body.apply_symm_apply (f y)
    have a := Q.traceAtlas _ d s g x rfl
    rw [e] at a
    exact a.symm.trans ((ht _ d s g x rfl).trans (P.traceAtlas _ d s (t ∘ g) x rfl))
  let i := (incoming_closed A).isEmbedding.toHomeomorph
  let j := (t.isEmbedding.comp (outgoing_closed B).isEmbedding).toHomeomorph
  let v := Q.level.symm.trans (j.trans ((Homeomorph.setCongr hr).trans i.symm))
  have hv (y : Q.N) : incoming A (v y) = t (outgoingMap B (Q.level.symm y)) :=
    congrArg Subtype.val (i.apply_symm_apply (Homeomorph.setCongr hr (j (Q.level.symm y))))
  have hlevel : ∀ z, matchesAt (charts Q.N.presentation) (charts M.presentation) v z := by
    intro z d s f x _
    let g := Q.level.symm ∘ f
    have a := Q.levelAtlas _ d s g x rfl
    rw [show Q.level ∘ g = f from funext fun y => Q.level.apply_symm_apply (f y)] at a
    have b := a.symm.trans (ht _ d s (outgoingMap B ∘ g) x rfl)
    rw [show t ∘ outgoingMap B ∘ g = incoming A ∘ v ∘ f from
      funext fun y => (hv (f y)).symm] at b
    exact b.trans ⟨bottom_backward G,bottom_forward G⟩
  refine ⟨ofPlots u hplots,ofPlots v hlevel,hu,fun y => ?_⟩
  change u (Q.body (outgoingMap B y)) = P.body (incoming A (v (Q.level y)))
  rw [hu,hv,Q.level.symm_apply_apply]

/-- Use the swapped disk embedding as the full framing. The trace
comparison transports both the reversed body and its end markings. -/
theorem dualHandle : dualHandleType := by
  intro M p q A G P
  obtain ⟨B,h⟩ := dualFraming P
  obtain ⟨H,⟨Q⟩,t,ht,hb,hr⟩ := dualComparison P B h
  obtain ⟨e,l,he,hl⟩ := comparePresentations P Q t ht hr
  refine ⟨B,H,Q,e,l,congrFun h,fun y => congrFun h (y,center p),?_,hl⟩
  intro x
  rw [he,hb]

end IndexGeometry.TOP08.Surgery
