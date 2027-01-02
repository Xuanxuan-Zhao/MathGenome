import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_9

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.Handles
open JointTopology CategoryTheory HomologicalComplex Topology Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation
open scoped ContDiff

/-- Retain smoothness of the parameter used to test the normal derivative.
The source is the usual round sphere, embedded in its ambient vector space.
In particular a homeomorphism involving a cube root at the center is not enough. -/
def smoothCrossing {k : ℕ} {x : Surface k} (α : LocalDegree.Chart k x)
    (f : Surface k → E k) : Prop :=
  ContDiffAt ℝ ∞ (fun y => (α.e y).val.val) 0 ∧ BeltCount.transverse α f

def smoothGeneralPosition : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k),
    1 ≤ k → ∀ O : Set (T.middle.X × T.middle.X), IsOpen O → (∀ x, (x,x) ∈ O) →
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
    (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧
    ∀ m : {m // m ∈ blocks T.upper},
    let a := fun x : Surface k => φ.act 1 (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))
    (∀ i : {i // i ∈ T.lower.marks},
      let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k (d+1-k)}
      ∃ f : Surface k → E k,
        (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
        ∃ α : ∀ x : P, LocalDegree.Chart k x.val, ∀ x : P, smoothCrossing (α x) f)

namespace Position
open JointTopology Topology Set Filter Metric MeasureTheory
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskSpec JointTopology.Incidence JointTopology.ReorderData.Lower
open scoped ContDiff NNReal
variable {k q d : ℕ}
variable {M : Closed.{0} d} {l : ℕ}
variable {v : V k} {e : (ℝ × V k) ≃ₜ (ℝ × V k)}

theorem Tube.smoothTransverse (T : Tube M q k) (h : Motion v e) (φ : LevelPath M)
    (act : ∀ t (w : U q k), φ.act t (T.i w.val) = T.i (move q h.off (t,w)).2.val)
    (P : M.X → V k) (proj : ∀ w, P (T.i w) = w.2.val)
    (a : Framing M (k+1) l) (C : Coord k) (good : Good C)
    (reg : ∀ y, let g := T.proj ∘ attach a ∘ C.symm
                ContDiffAt ℝ 1 g y → g y = v → Function.Surjective (fderiv ℝ g y))
    (hv : ‖v‖ < 1/4) (x : Surface k) (xc : x ∈ C.source)
    (w : Wall q k) (hw : w.2.val = 0)
    (hx : φ.act 1 (attach a x) = T.i w) :
    ∃ α : LocalDegree.Chart k x, smoothCrossing α (P ∘ φ.act 1 ∘ attach a) := by
  obtain ⟨mem,pv,ct⟩ := T.preimage h φ act hv _ w hw hx
  let y := C x
  let g := T.proj ∘ attach a ∘ C.symm
  have ex : C.symm y = x := C.left_inv xc
  have df : ContDiffAt ℝ 1 g y := T.diff a C good y (ex.symm ▸ mem)
  have gv : g y = v := by simp only [g,Function.comp_apply,ex,pv]
  have sur := reg y df gv
  let B := Homeomorph.addLeft y
  have bz : B 0 = y := add_zero _
  let A := B.toOpenPartialHomeomorph.trans C.symm
  have h0 : 0 ∈ A.source := ⟨mem_univ _,show B 0 ∈ C.target from good.1.symm ▸ mem_univ _⟩
  have ax : A 0 = x := (congrArg C.symm bz).trans ex
  have ca : ContinuousAt (attach a ∘ A) 0 :=
    (attachCont a).continuousAt.comp (A.continuousAt h0)
  have eq : (P ∘ φ.act 1 ∘ attach a) ∘ A =ᶠ[𝓝 0] fun z => g (B z) - v := by
    have cm : (attach a ∘ A) 0 ∈ T.region := by simpa only [Function.comp_apply,ax] using mem
    have cg : ContinuousAt (fun z => g (B z)) 0 :=
      (show ContinuousAt g (B 0) from bz.symm ▸ df.continuousAt).comp B.continuous.continuousAt
    filter_upwards [ca.preimage_mem_nhds (T.op.mem_nhds cm),
      (cg.norm.eventually (gt_mem_nhds (show ‖g (B 0)‖ < 1/4 by rwa [bz,gv])))] with z hz hz'
    exact T.translation h φ act P proj _ hz hz'
  have db : HasFDerivAt B (ContinuousLinearMap.id ℝ (V k)) 0 :=
    (hasFDerivAt_id (0 : V k)).const_add y
  have dg : ContDiffAt ℝ 1 g (B 0) := bz.symm ▸ df
  have dc : ContDiffAt ℝ 1 B 0 := contDiffAt_const.add contDiffAt_id
  have der := (((dg.differentiableAt one_ne_zero).hasFDerivAt.comp 0 db).sub_const v).congr_of_eventuallyEq eq
  refine ⟨⟨A,h0,ax⟩,?_,((dg.comp 0 dc).sub contDiffAt_const).congr_of_eventuallyEq eq,?_⟩
  · change ContDiffAt ℝ ∞ (fun z => (C.symm (B z)).val.val) 0
    have hc : ContDiffAt ℝ ∞ B 0 := contDiffAt_const.add contDiffAt_id
    exact good.2.contDiffAt.comp 0 hc
  change Function.Surjective (fderiv ℝ ((P ∘ φ.act 1 ∘ attach a) ∘ A) 0)
  rw [der.fderiv,bz]
  exact sur
/-- Select a single regular value for all lower tubes, upper cores and
source charts. Near each new intersection the cutoff is identically one. -/
theorem smoothGeneral : smoothGeneralPosition := by
  classical
  intro d k L M C T _ O ho diag
  let I := {i // i ∈ T.lower.marks}
  let J := {m // m ∈ blocks T.upper}
  let q := d+1-k
  let : Finite I := T.lower.marks.finite_toSet
  let : Finite J := (blocks T.upper).finite_toSet
  have mark := (LayerRetract.batchMotion T.lower.handles).1
  choose B hB using fun i : I => tubeExists T.lower.handles i
  have dis : Pairwise fun i j => Disjoint (B i).region (B j).region := by
    intro i j ne
    let : Std.Symm (fun a b : Mark T.initialLevel T.lower.cut k q =>
        Disjoint (range a.2) (range b.2)) := ⟨fun _ _ hd => hd.symm⟩
    have hd := mark.2.2.forall i.property j.property (fun e => ne (Subtype.ext e))
    apply Set.disjoint_left.mpr
    rintro y ⟨w,_,rfl⟩ ⟨w',_,eq⟩
    exact Set.disjoint_left.mp hd ⟨_,(hB i w).symm⟩
      ⟨_,(hB j w').symm.trans (congrArg T.lower.outgoing.map eq)⟩
  obtain ⟨A,good,cover⟩ := chartsExist k
  let f := fun p : I × J × Bool => (B p.1).proj ∘ attach p.2.1.val.1 ∘ (A p.2.2).symm
  have ev := (simultaneous B dis O ho diag).and
    (isOpen_lt (continuous_norm (E := V k)) (continuous_const (y := (1/4:ℝ))) |>.mem_nhds
      (show ‖(0:V k)‖ < 1/4 by norm_num))
  obtain ⟨v,⟨⟨e,h,φ,small,act⟩,hv⟩,reg⟩ :=
    (frequently_ae_mem_iff.mpr
      (Measure.measure_pos_of_mem_nhds (Measure.addHaar : Measure (V k)) ev).ne').and_eventually (regular f) |>.exists
  refine ⟨φ,small,?_⟩
  intro m a i P
  let : Nonempty (Handle k q) := ⟨(⟨0,by simp⟩,⟨0,by simp⟩)⟩
  let R := fun y : T.middle.X => (Function.invFun i.val.2 (T.lower.outgoing.map y)).1.val
  have read (y w) (eq : T.lower.outgoing.map y = i.val.2 w) : R y = w.1.val := by
    unfold R
    rw [eq,Function.leftInverse_invFun (mark.2.1 i.val i.property).1.injective w]
  refine ⟨R ∘ a,fun x => read (a x),?_⟩
  suffices each : ∀ x : P, ∃ α : LocalDegree.Chart k x.val, smoothCrossing α (R ∘ a) by
    choose α hα using each
    exact ⟨α,hα⟩
  intro x
  obtain ⟨w,hw,eq⟩ := x.property
  let z : Wall q k := (⟨w.2.val,hw.2⟩,w.1)
  have hit : a x.val = (B i).i z := by
    apply Subtype.val_injective.comp T.lower.outgoing.embedding.2.1
    exact eq.symm.trans (hB i z).symm
  obtain ⟨b,xb⟩ := cover x.val
  exact (B i).smoothTransverse h φ (act i) R (fun w => read _ _ (hB i w)) m.val.1
    (A b) (good b) (reg (i,m,b)) hv x.val xb z hw.1 hit

end Position

/-- The same lifted class admits an attaching map in general position.
Move the whole framing by one ambient isotopy, with arbitrary graph control. -/
def smoothPerturbation : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k),
    1 ≤ k → ∀ O : Set (T.middle.X × T.middle.X), IsOpen O → (∀ x, (x,x) ∈ O) →
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
    (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧
    ∀ m : {m // m ∈ blocks T.upper},
    let a := fun x : Surface k => φ.act 1 (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))
    (∀ i : {i // i ∈ T.lower.marks},
      let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k (d+1-k)}
      ∃ f : Surface k → E k,
        (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
        ∃ α : ∀ x : P, LocalDegree.Chart k x.val, ∀ x : P, smoothCrossing (α x) f) ∧
    ∀ {D : Type} [TopologicalSpace D] [ConnectedSpace D] {p : D → C.W.X}, regularCover p →
    let Q := liftedPair p (range id) (range T.upper.old)
    ∀ u : diskPair (k+1) ⟶ Q,
    (∀ x, p (u.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) →
    ∃ v : diskPair (k+1) ⟶ Q, pushH (↑(k+1 : ℕ)) v = pushH (↑(k+1 : ℕ)) u ∧
      ∀ x : Surface k, p (v.map x.val).val = T.upper.old (T.intermediate.outgoing.map (a x))

theorem smoothPerturbOfPosition (geo : smoothGeneralPosition) : smoothPerturbation := by
  intro d k L M C T hk O ho hdiag
  obtain ⟨φ,hφ,trans⟩ := geo T hk O ho hdiag
  refine ⟨φ,hφ,?_⟩
  intro m a
  refine ⟨trans m,?_⟩
  intro D _ _ p hp Q u hu
  let coreMap : Surface k → T.middle.X := fun x =>
    m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
  have cc : Continuous coreMap := m.val.1.emb.continuous.comp
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)
  have ct : Continuous (fun z : Surface k × unitInterval => φ.act z.2.val (coreMap z.1)) := by
    have h := continuous_snd.comp (φ.track.continuous.comp
      ((continuous_subtype_val.comp (continuous_snd : Continuous
        (Prod.snd : Surface k × unitInterval → unitInterval))).prodMk (cc.comp continuous_fst)))
    simpa only [Function.comp_def,φ.eval] using h
  have co : Continuous T.intermediate.outgoing.map :=
    continuous_subtype_val.comp (continuous_iff_continuousAt.mpr
      fun x => (T.intermediate.outgoing.embedding.1 x).1)
  have cu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous
  let F : C(Surface k × unitInterval,C.W.X) :=
    ⟨fun z => T.upper.old (T.intermediate.outgoing.map (φ.act z.2.val (coreMap z.1))),
      cu.comp (co.comp ct)⟩
  apply moveCore hp u F
  · intro x
    change _ = T.upper.old (T.intermediate.outgoing.map (φ.act 0 (coreMap x)))
    rw [φ.zero]
    exact Incidence.intersectionMatrix.2.1 T m u hu x
  · exact fun x t => ⟨_,rfl⟩

theorem smoothPerturb : smoothPerturbation := smoothPerturbOfPosition Position.smoothGeneral

open JointTopology.LocalDegree JointTopology.ChartSignSpec

/-- In the original upper basis the coefficient is computed using a moved
representative of that very class. The same motion works for all sheets. -/
def smoothEntries : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k), 1 ≤ k →
    ∀ O : Set (T.middle.X × T.middle.X), IsOpen O → (∀ x, (x,x) ∈ O) →
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
    (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧
    ∀ {D : Type} [TopologicalSpace D] [ConnectedSpace D] {p : D → C.W.X}, regularCover p →
    let q := d+1-k
    let j := T.upper.old ∘ T.lower.afterStrip
    let V := range T.upper.old
    let A := j '' range T.lower.beforeStrip
    let Q := liftedPair p V A
    let I := {m // m ∈ T.lower.marks}
    let S := liftedSequence p (range id) (show A ⊆ V from by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩)
    ∀ (h : DegreewiseShortExact S),
    let δ := connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A V)
    ∀ l : I → Handle k q → D, (∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2) →
    ∀ o : I → H (punctured k) k, (∀ i, IsGenerator ℤ (o i)) →
    ∃ (z : I → H (diskPair k) k) (c : I → (diskPair k ⟶ Q)),
      (∀ i, IsGenerator ℤ (z i) ∧ pushH k (intoLocal k) (z i) = o i) ∧
      (∀ i x, ((c i).map x).val = l i (axis k q (OneLayer.coord k x))) ∧
      ∃ m : Module (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
      letI := m
      (∀ r (x : H Q k), r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x) ∧
      ∃ b : Module.Basis I (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
      (∀ i, b i = pushH k (c i) (z i)) ∧
      ∀ (m : {m // m ∈ blocks T.upper})
        (u₀ : diskPair (k+1) ⟶ liftedPair p (range id) V)
        (w : H (diskPair (k+1)) (↑(k+1 : ℕ))), IsGenerator ℤ w →
      (∀ x, p (u₀.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) →
      let a := fun x : Surface k => φ.act 1 (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))
      ∃ u : diskPair (k+1) ⟶ liftedPair p (range id) V,
      pushH (↑(k+1 : ℕ)) u = pushH (↑(k+1 : ℕ)) u₀ ∧
      (∀ x : Surface k, p (u.map x.val).val = T.upper.old (T.intermediate.outgoing.map (a x))) ∧
      ∃ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
        (K : unitInterval × fullLift p V → fullLift p V),
      CoreData.Strong {y | p y.val ∈ range j} K ∧
      (∀ x : Surface k, ∀ t : unitInterval,
        p (K (t,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val =
          T.upper.old (Cocore.level T.lower.extension (a x) (unitInterval.symm t))) ∧
      let y := fun x : Surface k => (K (1,⟨(u.map x.val).val,u.mapsTo x.property⟩)).val
      (∀ x, p (y x) = j (T.lower.outgoing.map (a x))) ∧
      let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)
      ∀ i : I,
      let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k q}
      ∃ f : Surface k → E k,
      (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
      ∃ α : ∀ x : P, Chart k x.val, (∀ x : P, smoothCrossing (α x) f) ∧
      P.Finite ∧ (∀ x : P, ∃! g : deckGroup p, y x.val ∈ (g.val ∘ l i) '' belt k q) ∧
      ∀ g : deckGroup p,
      let U := {x | y x ∈ (g.val ∘ l i) '' belt k q}
      ∃ (fin : U.Finite) (s : U → ℤˣ) (t : ℤˣ) (R : U → E k ≃L[ℝ] E k),
      Signed ℤ (BeltCount.standard k) t (o i) ∧
      ∃ inc : U ⊆ P,
      (∀ x : U, Signed ℤ (α ⟨x.val,inc x.property⟩) (s x)
        (restrictPoint ℤ (mem_univ x.val) k v) ∧
        Germ (f ∘ (α ⟨x.val,inc x.property⟩).e) (R x)) ∧
      letI := fin.fintype
      (b.repr (δ (pushH (↑(k+1 : ℕ)) u₀ w)) i).coeff g =
        ∑ x : U, (s x).val * t.val * LinearSignSpec.sign (R x)

theorem smoothPositiveEntries : smoothEntries := by
  intro d k L M C T hk O ho diag
  obtain ⟨φ,small,shift⟩ := smoothPerturb T hk O ho diag
  refine ⟨φ,small,?_⟩
  intro D _ _ p hp q j V A Q I S h δ l hl o ho
  obtain ⟨z,c,hz,hc,modu,hm,b,hb,entries⟩ :=
    Incidence.intersectionMatrix.2.2 T hk hp h l hl o ho
  let := modu
  refine ⟨z,c,hz,hc,modu,hm,b,hb,?_⟩
  intro m u₀ w hw hu₀ a
  obtain ⟨u,eq,hu⟩ := (shift m).2 hp u₀ hu₀
  obtain ⟨e,K,hK,vert,py,count⟩ := entries u w hw a hu
  refine ⟨u,eq,hu,e,K,hK,vert,py,?_⟩
  intro v i P
  obtain ⟨f,hf,α,hα⟩ := (shift m).1 i
  refine ⟨f,hf,α,hα,?_⟩
  rw [← eq]
  exact (count i).2 f hf α (fun x => (hα x).2)

end IndexGeometry.TOP08.Handles
