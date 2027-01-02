import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderSort
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IsolatedReattachment
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedUpperGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixRealize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SingleCrossing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace IndexGeometry.TOP08.IsolatedReattachment
open IsolatedReattachmentSpec
open BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.LocalDegree JointTopology.ChartSignSpec

private theorem singleEntry {G X : Type} [Group G] (r : RingOf G)
    (P : Set X) (U : G → Set X) (uniq : ∀ x : P, ∃! g, x.val ∈ U g)
    (each : ∀ g, U g ⊆ P ∧ ∃ (_ : Fintype (U g)) (s : U g → ℤˣ),
      r.coeff g = ∑ x, (s x).val) :
    (P = ∅ → r = 0) ∧ (∀ x, P = {x} → ∃ (g : G) (s : ℤˣ), r = MonoidAlgebra.single g s.val) := by
  classical
  have zero (g : G) (h : ∀ x ∈ P, x ∉ U g) : r.coeff g = 0 := by
    obtain ⟨sub,fin,s,e⟩ := each g
    let := fin
    let : IsEmpty (U g) := ⟨fun x => h _ (sub x.property) x.property⟩
    rw [e, Fintype.sum_empty]
  constructor
  · intro h
    ext g
    exact zero g (by simp [h])
  intro x hx
  have eq (y : X) (hy : y ∈ P) : y = x := by simpa [hx] using hy
  obtain ⟨g,hg,only⟩ := uniq ⟨x,by simp [hx]⟩
  obtain ⟨sub,fin,s,e⟩ := each g
  let := fin
  let a : U g := ⟨x,hg⟩
  let : Unique (U g) := ⟨⟨a⟩,fun y => Subtype.ext (eq _ (sub y.property))⟩
  refine ⟨g,s a,?_⟩
  ext t
  by_cases ht : t = g
  · subst t
    rw [MonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_left rfl,e,Fintype.sum_unique]
    rfl
  · rw [MonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right (Ne.symm ht)]
    exact zero t fun y hy h => ht (only t (eq y hy ▸ h))

private theorem genUnit {X : Type} [AddCommGroup X] [Module ℤ X] {x : X}
    (h : IsGenerator ℤ x) (s : ℤˣ) : IsGenerator ℤ (s.val • x) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simpa
  · simp only [Units.val_neg,Units.val_one,neg_one_zsmul,IsGenerator,smul_neg]
    exact (Equiv.neg X).bijective.comp h

variable {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {p : D → C.W.X}

def att (T : TwoLayer C 2) (a : {m // m ∈ blocks T.upper}) :=
  Handles.Position.attach a.val.1

def hits (T : TwoLayer C 2) (a : {m // m ∈ blocks T.upper})
    (b : {m // m ∈ T.lower.marks}) :=
  {x | T.lower.outgoing.map (att T a x) ∈ b.val.2 '' belt 2 (d+1-2)}

def Regular (T : TwoLayer C 2) (a : {m // m ∈ blocks T.upper})
    (b : {m // m ∈ T.lower.marks}) : Prop :=
  ∃ f : Surface 2 → E 2,
    (∀ x r, T.lower.outgoing.map (att T a x) = b.val.2 r → f x = r.1.val) ∧
    ∃ α : ∀ x : hits T a b, Chart 2 x.val, ∀ x, BeltCount.transverse (α x) f

/-- Recompute the lifted boundary after reattachment. Each lower lift and its
orientation are chosen separately using the unique hit of its partner. -/
theorem identityOfHits [ConnectedSpace D] (hp : regularCover p) (T : TwoLayer C 2)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
    (reg : ∀ i j, Regular T (hi i) (lo j))
    (off : ∀ i j, j ≠ i → hits T (hi i) (lo j) = ∅)
    (diag : ∀ i, ∃ x, hits T (hi i) (lo i) = {x}) :
    MatrixRealizeSpec.incidence T p (1 : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) := by
  classical
  obtain ⟨⟨_,⟨l,hl⟩,_⟩,up,h,_⟩ := Handles.stages T hp
  obtain ⟨a,ha⟩ := up.2.1
  obtain ⟨v,hv⟩ := Handles.orientation 3
  obtain ⟨w,u₀,hw,hu₀,_⟩ := (up.2.2 a ha).2 (fun _ => v) (fun _ => hv)
  have disks : ∃ u : {m // m ∈ blocks T.upper} → (diskPair 3 ⟶
      liftedPair p (range id) (id '' range T.upper.old)), ∀ i x,
      ((u i).map x).val = a i (axis 3 (d-2) (OneLayer.coord 3 x)) := ⟨u₀,hu₀⟩
  rw [image_id] at disks
  obtain ⟨u,hu⟩ := disks
  have pu (i : Fin n) (x) : p ((u (hi i)).map x).val =
      (hi i).val.2 (axis 3 (d-2) (OneLayer.coord 3 x)) := by
    rw [hu]
    exact congrFun (ha _).2 _
  obtain ⟨o,ho⟩ := Handles.orientation 2
  obtain ⟨z,c,hz,hc,m,act,b,hb,entry⟩ :=
    Incidence.intersectionMatrix.2.2 T (by decide) hp h l hl (fun _ => o) (fun _ => ho)
  let := m
  let V := range T.upper.old
  let A := MatrixDualSpec.bottom T
  let δ := connecting h 3 2 (by decide) ≫ pushH 2 (forgetOuter p A V)
  let row := fun i => δ (pushH 3 (u (hi i)) (w (hi i)))
  have coord (i j : Fin n) :
      (hits T (hi i) (lo j) = ∅ → b.repr (row i) (lo j) = 0) ∧
      (∀ x, hits T (hi i) (lo j) = {x} → ∃ (g : deckGroup p) (s : ℤˣ),
        b.repr (row i) (lo j) = MonoidAlgebra.single g s.val) := by
    obtain ⟨_,K,_,_,_,readout⟩ := entry (u (hi i)) (w (hi i)) (hw _).1 (att T (hi i))
      (Incidence.intersectionMatrix.2.1 T (hi i) _ (pu i))
    obtain ⟨f,hf,α,hα⟩ := reg i j
    obtain ⟨_,unique,each⟩ := (readout (lo j)).2 f hf α hα
    let y := fun x : Surface 2 =>
      (K (1,⟨((u (hi i)).map x.val).val,(u (hi i)).mapsTo x.property⟩)).val
    apply singleEntry _ _ (fun g => {x | y x ∈ (g.val ∘ l (lo j)) '' belt 2 (d+1-2)}) unique
    intro g
    obtain ⟨fin,s,t,R,_,inc,_,eq⟩ := each g
    refine ⟨inc,fin.fintype,fun x => s x * t * PairedCrossSigns.detUnit (R x),?_⟩
    simp only [Units.val_mul,PairedCrossSigns.detUnit_val]
    exact eq
  have scaled (i : Fin n) : ∃ (g : deckGroup p) (s : ℤˣ),
      row i = MonoidAlgebra.single g (s.val : ℤ) • b (lo i) := by
    obtain ⟨x,hx⟩ := diag i
    obtain ⟨g,s,e⟩ := (coord i i).2 x hx
    refine ⟨g,s,b.repr.injective ?_⟩
    ext1 r
    obtain ⟨j,rfl⟩ := lo.surjective r
    by_cases hj : j = i
    · subst j
      simp; exact e
    · simp [hj]; exact (coord i j).1 (off i j hj)
  choose g s eq using scaled
  let c' := fun i => c (lo i) ≫ (pairAction p V A (g i)).asHom
  refine ⟨lo,hi,h,c',u ∘ hi,fun i => (s i).val • z (lo i),w ∘ hi,
    fun i => ⟨genUnit (hz _).1 _,(hw _).1⟩,?_,pu,?_⟩
  · intro i x
    refine ((g i).property ((c (lo i)).map x).val).trans ?_
    rw [hc]
    exact congrFun (hl _).2 _
  · intro δ' i
    change row i = _
    rw [eq,act,hb]
    rw [Finset.sum_eq_single i]
    rotate_left
    · intro j _ hj
      rw [Matrix.one_apply_ne (Ne.symm hj),map_zero]
      rfl
    · simp
    rw [Matrix.one_apply_eq,map_one,Module.End.one_apply]
    have actionEq : pushH 2 (c' i) (z (lo i)) =
        (rep (action p (MonoidHom.id _) V A) 2 (g i)) (pushH 2 (c (lo i)) (z (lo i))) := by
      unfold c' pushH
      rw [CategoryTheory.Functor.map_comp]
      rfl
    rw [map_zsmul,actionEq]
    rcases Int.units_eq_one_or (s i) with e|e
    · rw [e,Units.val_one,one_smul,Representation.asAlgebraHom_single_one]
      rfl
    · rw [e,Units.val_neg,Units.val_one,neg_one_zsmul,MonoidAlgebra.single_neg,map_neg,
        Representation.asAlgebraHom_single_one]
      rfl

open Topology Filter
private theorem chartOfEmbedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : Y → X) (hj : IsOpenEmbedding j) (f : X → E 2)
    (hf : IsOpenEmbedding (f ∘ j)) (y : Y) (hy : f (j y) = 0) :
    ∃ c : Chart 2 (j y), BeltCount.transverse c f := by
  let : Nonempty Y := ⟨y⟩
  let e := hf.toOpenPartialHomeomorph (f ∘ j)
  let a := hj.toOpenPartialHomeomorph j
  have h0 : 0 ∈ e.target := hy ▸ e.map_source (show y ∈ e.source from mem_univ _)
  have eq : e.symm 0 = y := by rw [← hy]; exact e.left_inv (mem_univ _)
  let c : Chart 2 (j y) :=
    ⟨e.symm.trans a,⟨h0,mem_univ _⟩,show j (e.symm 0) = j y by rw [eq]⟩
  have h : f ∘ c.e =ᶠ[𝓝 0] id := by
    filter_upwards [e.open_target.mem_nhds h0] with z hz
    exact e.right_inv hz
  refine ⟨c,contDiffAt_id.congr_of_eventuallyEq h,?_⟩
  rw [h.fderiv_eq,fderiv_id]
  exact Function.surjective_id

def boundary : HandleData.Sphere 3 ≃ₜ Surface 2 where
  toFun := surface
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by unfold surface; fun_prop
  continuous_invFun := by fun_prop

open JointTopology.ReorderData

theorem distinctMarks (T : TwoLayer C 2) :
    T.lower.marks.Nodup ∧ (blocks T.upper).Nodup := by
  have nd : T.lower.marks.Nodup := by
    apply (LayerRetract.batchMotion T.lower.handles).1.2.2.imp
    intro a b hab he
    subst b
    let x := axis 2 (d+1-2) ⟨0,by simp⟩
    exact disjoint_left.mp hab (mem_range_self x) (mem_range_self x)
  have nu : (blocks T.upper).Nodup := by
    apply (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.2.2.imp
    intro a b hab he
    subst b
    let x := axis 3 (d-2) ⟨0,by simp⟩
    exact disjoint_left.mp hab (mem_range_self x) (mem_range_self x)
  exact ⟨nd,nu⟩

theorem incidenceOfMatching [ConnectedSpace D] (hp : regularCover p) (T : TwoLayer C 2)
    (m : Matching T.lower T.upper) (e : Fin n ≃ Index T.lower) :
    MatrixRealizeSpec.incidence T p (1 : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) := by
  classical
  obtain ⟨nd,nu⟩ := distinctMarks T
  let lo := e.trans (List.Nodup.getEquiv _ nd)
  let hi := ((e.trans m.partner).trans
    (finCongr (show T.upper.marks.length = (blocks T.upper).length by simp [blocks]))).trans
      (List.Nodup.getEquiv _ nu)
  have hiEq (i) : (hi i).val.1 = (T.upper.marks.get (m.partner (e i))).1 := by
    change ((blocks T.upper).get _).1 = _
    simp [blocks,List.get_eq_getElem]
  have off (i j) (hne : j ≠ i) : hits T (hi i) (lo j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨z,hz,h⟩
    refine disjoint_left.mp (m.apart (e i) (e j) (e.injective.ne hne)) ?_
      (Or.inl (show att T (hi i) x ∈ faceSet T.lower (e j) from ⟨z,hz.2,h⟩))
    unfold att Handles.Position.attach
    rw [hiEq]
    exact mem_range_self _
  obtain ⟨R,hR⟩ := PairedUpperGlue.readout T.lower lo
  have diag (i) : Regular T (hi i) (lo i) ∧ ∃ x, hits T (hi i) (lo i) = {x} := by
    have cr := m.cross (e i)
    rw [← hiEq i] at cr
    obtain ⟨s,uniq,U,hU,hs,q,hq,op⟩ := cr
    have sing : hits T (hi i) (lo i) = {boundary s} := by
      ext t
      exact (uniq (boundary.symm t)).trans boundary.symm_apply_eq
    refine ⟨?_,_,sing⟩
    let f := R i ∘ att T (hi i)
    let j : U → Surface 2 := boundary ∘ Subtype.val
    have hj : IsOpenEmbedding j := boundary.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal
    have proj : f ∘ j = fun t => (q t).1.val :=
      funext fun t => hR i _ _ (hq t).2.symm
    have zero : f (j ⟨s,hs⟩) = 0 := by
      obtain ⟨z,hz,h⟩ := (uniq s).mpr rfl
      exact (hR i _ z h.symm).trans hz.1
    obtain ⟨c,hc⟩ := chartOfEmbedding j hj f (by rw [proj]; exact op.1) ⟨s,hs⟩ zero
    have charts (x : hits T (hi i) (lo i)) :
        ∃ a : Chart 2 x.val, BeltCount.transverse a f := by
      have hx : x.val = boundary s := by simpa only [sing,mem_singleton_iff] using x.property
      rw [hx]
      exact ⟨c,hc⟩
    choose α hα using charts
    exact ⟨f,fun x => hR i _,α,hα⟩
  apply identityOfHits hp T lo hi _ off (fun i => (diag i).2)
  intro i j
  by_cases h : j = i
  · subst j; exact (diag i).1
  refine ⟨R j ∘ att T (hi i),fun x => hR j _,?_⟩
  rw [off i j h]
  exact ⟨fun x => False.elim x.property,fun x => False.elim x.property⟩

section Transport
open JointTopology.Reorder.Sort
variable {k q : ℕ} {M : HandleData.Closed.{0} d} {Z : Cobordism L M}
  {Y : Body.{0} (d+1)} {G : Face Y N}

def carryMark (m : Framing M k q → Framing M k q) (x : Mark M Y k q) :
    Mark M Y k q := (m x.1,x.2)

/-- Precomposition changes only the input coordinates of the batch. The
actual blocks and the recording of the rounded seams are unchanged. -/
def changeBatch (u : Z.W.X → Z.W.X) (hu : IsDiffeomorphism Z.W.smooth Z.W.smooth u)
    (topEq : range (u ∘ Z.outgoing.map) = range Z.outgoing.map)
    (m : Framing M k q → Framing M k q)
    (hm : ∀ a x, u (Z.outgoing.map ((m a).a x)) = Z.outgoing.map (a.a x))
    {f ms} (b : Batch Z.outgoing k q G f ms) :
    Batch Z.outgoing k q G (f ∘ u) (ms.map (carryMark m)) := by
  clear p C
  induction b with
  | start H f hf hr =>
    refine .start H _ (diffeoComp (W := Z.W) (X := Z.W) hu hf) ?_
    rw [hr,Function.comp_assoc,range_comp f,range_comp f,topEq]
  | add prev a c step tr ap loc ih =>
    simp only [List.map_cons,List.map_map]
    refine cast ?_ (Batch.add ih (m a) c step ?_ ?_ ?_)
    · simp only [List.map_map]; rfl
    · rw [tr]
      funext x
      simp only [Function.comp_apply,hm]
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      apply disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
      apply disjoint_left.mp (ap w hw) (mem_range_self x)
      refine ⟨y,(Subtype.val_injective.comp Z.outgoing.embedding.2.1) ?_⟩
      change Z.outgoing.map (w.1.a y) = Z.outgoing.map (a.a x)
      rw [← hm w.1 y,← hm a x,show (m w.1).a y = (m a).a x from hy]
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact loc w hw

theorem germFixed (T : TwoLayer C 2) (u : T.intermediate.W.X → T.intermediate.W.X)
    (h : ∃ U, IsOpen U ∧ range T.intermediate.incoming.map ⊆ U ∧ EqOn u id U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x (t : unitInterval), t.val ≤ ε →
      u (T.lower.old (T.cylinder.j (x,t))) = T.lower.old (T.cylinder.j (x,t)) := by
  obtain ⟨U,ho,sub,fix⟩ := h
  let := L.closed.1
  let f := T.lower.old ∘ T.cylinder.j
  have cf : Continuous f := (LayerRetract.layerMotion T.lower
    (.inl T.initial.compact)).1.1.continuous.comp T.cylinder.product.1.1.continuous
  have incl : univ ×ˢ ({0} : Set unitInterval) ⊆ f ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    apply sub
    exact ⟨x,by simp only [f,Function.comp_apply,T.cylinder.base,← T.lowerBase]⟩
  obtain ⟨A,B,_,op,all,zero,inside⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (ho.preimage cf) incl
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (zero (mem_singleton _)))
  refine ⟨r/2,half_pos hr,fun x t ht => fix (inside (a := (x,t)) ⟨all (mem_univ _),ball ?_⟩)⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
  change |t.val - 0| < r
  rw [sub_zero,abs_of_nonneg t.property.1]
  linarith

open JointTopology.Surgery.Remark JointTopology.Surgery.CollarLift
open JointTopology.ReorderData.Lower
open private slide slide_apply slideProduct cut from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy

def Movable (Z : Cobordism L M) (f : M.X → M.X) : Prop :=
  IsDiffeomorphism M.smooth M.smooth f ∧
  ∃ e : Z.W.X ≃ₜ Z.W.X, IsDiffeomorphism Z.W.smooth Z.W.smooth e ∧
    (∃ U, IsOpen U ∧ range Z.incoming.map ⊆ U ∧ EqOn e id U) ∧
    ∀ x, e (Z.outgoing.map x) = Z.outgoing.map (f x)

theorem Movable.comp {f g : M.X → M.X} (hg : Movable Z g) (hf : Movable Z f) :
    Movable Z (g ∘ f) := by
  obtain ⟨df,e,de,⟨U,ou,su,eu⟩,te⟩ := hf
  obtain ⟨dg,h,dh,⟨V,ov,sv,ev⟩,th⟩ := hg
  refine ⟨⟨C3_1.compose df.1 dg.1,?_⟩,e.trans h,
    diffeoComp (W := Z.W) (X := Z.W) (Y := Z.W) (g := e) (h := h) de dh,
    ⟨U ∩ V,ou.inter ov,subset_inter su sv,fun x hx =>
      (congrArg h (eu hx.1)).trans (ev hx.2)⟩,fun x => (congrArg h (te x)).trans (th _)⟩
  obtain ⟨i,di,li,ri⟩ := df.2
  obtain ⟨j,dj,lj,rj⟩ := dg.2
  exact ⟨i ∘ j,C3_1.compose dj di,fun x => by simp [li _,lj _],fun x => by simp [ri _,rj _]⟩

theorem Movable.ambient (Z : Cobordism L M) {H : unitInterval × M.X → M.X}
    (h : IsAmbientIsotopy M.smooth H) : Movable Z (fun x => H (1,x)) :=
  ⟨h.2.1 1,liftEnd Z h⟩

theorem levelMotion (Z : Cobordism L M) (φ : LevelPath M) : Movable Z (φ.act 1) := by
  let := M.closed.1
  let := Z.W.smooth.topologicalManifold.hausdorff
  obtain ⟨I,J,_,hw,dis⟩ := DCollar.disjoint Z.incoming Z.outgoing Z.separate
  let a : Ico (0 : ℝ) J.width := ⟨0,le_rfl,J.pos⟩
  let b : Ico (0 : ℝ) J.width := ⟨1/2,by norm_num,by rw [hw]; norm_num⟩
  have cp : IsCompact ((univ : Set M.X) ×ˢ Icc a b) := by
    apply isCompact_univ.prod
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert isCompact_Icc (a := a.val) (b := b.val) using 1
    ext t
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,fun ht =>
      ⟨⟨t,a.property.1.trans ht.1,ht.2.trans_lt b.property.2⟩,ht,rfl⟩⟩
  have fix : ∀ p, p ∉ (univ : Set M.X) ×ˢ Icc a b → slide φ J.width p = p := by
    rintro ⟨x,r⟩ h
    have lt : 1/2 < r.val := lt_of_not_ge fun le => h ⟨mem_univ _,r.property.1,le⟩
    have e : cut r.val = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [slide_apply]
    simp only [e,φ.zero,id_eq]
  obtain ⟨t,ht,onJ,off⟩ := extendMotion (chartGerms Z.W) J.product
    (slide φ J.width) (slideProduct φ J.width) cp fix
  refine ⟨?_,t,(smooth_equiv (W := Z.W) ht.2).1,
    ⟨range I.j,I.product.1.isOpen_range,?_,fun x hx => off x (disjoint_left.mp dis hx)⟩,?_⟩
  · let e : M.X ≃ₜ M.X := {
      toFun := φ.act 1
      invFun := fun x => (φ.track.symm (1,x)).2
      left_inv := fun x => congrArg Prod.snd
        ((congrArg φ.track.symm (φ.eval (1,x)).symm).trans (φ.track.symm_apply_apply _))
      right_inv := by
        intro x
        have h := φ.track.apply_symm_apply (1,x)
        rw [φ.eval] at h
        have h1 : (φ.track.symm (1,x)).1 = 1 := congrArg Prod.fst h
        rw [h1] at h
        exact congrArg Prod.snd h
      continuous_toFun := PairedUpperGlue.pathContinuous φ |>.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := by fun_prop }
    apply (smooth_equiv (W := M.toBody) (e := e) ?_).1
    intro _ n s f x _
    have c : ambient (id : ℝ → ℝ) s (fun _ => 1) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,EventuallyEq.rfl⟩
    have h := φ.product.2 _ n s (fun y => ((1:ℝ),f y)) x rfl
    rw [show φ.track ∘ (fun y => ((1:ℝ),f y)) = fun y => ((1:ℝ),φ.act 1 (f y)) from
      funext fun y => φ.eval (1,f y)] at h
    exact ⟨fun g => (h.mp ⟨c,g⟩).2,fun g => (h.mpr ⟨c,g⟩).2⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,I.base x⟩
  · intro x
    have base (y : M.X) : J.j (y,a) = Z.outgoing.map y := J.base y
    have e : cut a.val = 1 := by simp [cut,a,Real.smoothTransition.one]
    rw [← base,onJ,slide_apply]
    simp only [e,base]

/-- A single motion on the whole middle level changes every upper foot at
once, retaining the original incoming germ and both outer markings. -/
theorem transport (T : TwoLayer C 2)
    (H : T.middle.X → T.middle.X) (h : Movable T.intermediate H)
    (m : Framing T.middle 3 (d-2) → Framing T.middle 3 (d-2))
    (hm : ∀ a x, (m a).a x = H (a.a x)) :
    ∃ K : HandleLayer T.intermediate.outgoing C.outgoing 3 (d-2),
      (∃ e : Index T.upper ≃ Index K, ∀ i, (K.marks.get (e i)).1 = m (T.upper.marks.get i).1) ∧
      K.old ∘ T.intermediate.incoming.map = C.incoming.map ∧
      ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < T.collars.left.width ∧
        ∀ a (t : unitInterval) (s : Ico (0 : ℝ) T.collars.left.width), t.val ≤ δ →
          s.val = r * t.val →
          K.old (T.lower.old (T.cylinder.j (a,t))) = T.collars.left.j (a,s) := by
  obtain ⟨e,⟨he,u,hu,l,r⟩,⟨U,op,sub,fix⟩,top⟩ := h.2
  have du : IsDiffeomorphism T.intermediate.W.smooth T.intermediate.W.smooth u :=
    ⟨hu,e,he,r,l⟩
  have fu : EqOn u id U := fun x hx => (congrArg u (fix hx)).symm.trans (l x)
  have eq : range (u ∘ T.intermediate.outgoing.map) = range T.intermediate.outgoing.map := by
    obtain ⟨_,g,_,_,right⟩ := h.1
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨g x,e.injective ?_⟩
      rw [top,Function.comp_apply,r]
      exact congrArg T.intermediate.outgoing.map (right x)
    · rintro ⟨x,rfl⟩
      exact ⟨H x,by rw [Function.comp_apply,← top,l]⟩
  let b := changeBatch u du eq m (fun a x => by rw [hm,← top,l]) T.upper.handles
  let K : HandleLayer T.intermediate.outgoing C.outgoing 3 (d-2) :=
    ⟨T.upper.dim,T.upper.cut,T.upper.outgoing,_,_,b,T.upper.afterStrip,T.upper.extension⟩
  refine ⟨K,?_,?_,?_⟩
  · refine ⟨finCongr (show T.upper.marks.length = K.marks.length by simp [K]),?_⟩
    intro i
    simp [K,List.get_eq_getElem,carryMark]
  · funext x
    change T.upper.old (u _) = _
    rw [show u (T.intermediate.incoming.map x) = T.intermediate.incoming.map x from
      fu (sub (mem_range_self _))]
    exact congrFun T.upperBase x
  obtain ⟨ε,hε,small⟩ := germFixed T u ⟨U,op,sub,fu⟩
  obtain ⟨a,δ,ha,hδ,h1,hw,germ⟩ := T.incomingGerm
  refine ⟨a,min δ ε,ha,lt_min hδ hε,(min_le_left _ _).trans h1,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le).trans_lt hw,?_⟩
  intro x t s ht hs
  change T.upper.old (u _) = _
  rw [small x t (le_min_iff.mp ht).2]
  exact germ x t s (le_min_iff.mp ht).1 hs

end Transport

section Crossing
open JointTopology.Surgery.CrossingProof
open scoped ContDiff

private theorem restrictChart {c : Crossing.Coordinates 2} (hc : Crossing.Chart c)
    (U : Set (HandleData.Sphere 3)) (ho : IsOpen U) (sub : U ⊆ c.source) :
    openProduct (ambient (fun x : U => x.val.val)) (ambient (id : V 2 → V 2))
      (fun x => c x.val) := by
  let e := c.restrOpen U ho
  have es : e.source = U := inter_eq_right.mpr sub
  have he : IsOpenEmbedding (fun x : U => c x.val) := by
    have h : IsOpenEmbedding (fun x : e.source => c x.val) := e.isOpenEmbedding_restrict
    rwa [es] at h
  refine ⟨he,?_⟩
  intro z n s f x _
  have iff (h : ContinuousAt (fun t => (f t).val) x) :=
    hc.2 (fun t => (f t).val) x h (sub (f x).property)
  constructor
  · intro h
    exact (iff (IsInducing.subtypeVal.continuousAt_iff.mpr
      (Germ.cont (f := fun t => (f t).val.val) h))).mp h
  · intro h
    have ct : ContinuousAt f x := he.isInducing.continuousAt_iff.mpr
      (Germ.cont (f := fun t => c (f t).val) h)
    exact (iff (continuousAt_subtype_val.comp ct)).mpr h

variable {M : HandleData.Closed.{0} d} {q r : ℕ}

private theorem normalSmooth (b : Framing M 3 r) (T : Handles.Position.Tube M q 2)
    {c : Crossing.Coordinates 2} (hc : Crossing.Chart c) (X : V 2 → V 2)
    (near : ∀ᶠ u in 𝓝 (0 : V 2), ∃ w, T.i w = b.a (c.symm u,⟨0,by simp⟩) ∧
      X u = w.2.val) : Crossing.NearSmooth X := by
  obtain ⟨A,hA,op,h0⟩ := mem_nhds_iff.mp (near.and (c.open_target.eventually_mem hc.1))
  choose w hw using fun u : A => (hA u.property).1
  obtain ⟨g,⟨W,oW,hW,sg⟩,eg⟩ := fromTests A h0 X (by
    intro n S p y py inA hp
    let l := fun t => c.symm (p t)
    have hy : p y ∈ c.target := (hA (inA y)).2
    have cl : ContinuousAt l y := (c.symm.continuousAt hy).comp hp.cont
    have sl : Germ y (fun t => (l t).val) := by
      apply (hc.2 l y cl (c.map_target hy)).mpr
      exact hp.replace (l := c ∘ l) (Eventually.of_forall fun t =>
        (c.right_inv (hA (inA t)).2).symm)
    let a : S → Wall 3 r := fun t => (l t,⟨0,by simp⟩)
    have sa : wallPlots 3 r S a y := sl.pair (g := fun _ => (0 : V r))
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩
    let j := fun t => w ⟨p t,inA t⟩
    have eq : T.i ∘ j = b.a ∘ a := funext fun t => (hw _).1
    have smooth := (b.smooth _ n S a y rfl).mp sa
    rw [← eq] at smooth
    have sj := (T.plots _ n S j y rfl).mpr smooth
    exact (Germ.snd (p := fun t => ((j t).1.val,(j t).2.val)) sj).replace
      (Eventually.of_forall fun t => (hw ⟨p t,inA t⟩).2.symm))
  obtain ⟨B,hB,oB,hb⟩ := mem_nhds_iff.mp eg
  refine ⟨W ∩ B ∩ A,(oW.inter oB).inter op,⟨⟨hW,hb⟩,h0⟩,?_⟩
  exact (sg.mono (fun _ h => h.1.1)).congr (fun x hx => (hB hx.1.2 hx.2).symm)

variable {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y M}

theorem crossing (P : HandleLayer F G 2 q) (i : Index P) (b : Framing M 3 r)
    {c : Crossing.Coordinates 2} (hc : Crossing.Chart c)
    (uniq : ∀ t, P.outgoing.map (b.a (t,⟨0,by simp⟩)) ∈
      (P.marks.get i).2 '' belt 2 q ↔ t = c.symm 0)
    (X : V 2 → V 2)
    (near : ∀ᶠ u in 𝓝 (0 : V 2), ∃ z, (P.marks.get i).2 z =
      P.outgoing.map (b.a (c.symm u,⟨0,by simp⟩)) ∧ X u = z.1.val)
    (sur : Function.Surjective (fderiv ℝ X 0)) : ReorderData.Crossing P i b := by
  let B := (P.marks.get i).2
  let f := fun t => b.a (t,⟨0,by simp⟩)
  have inj : Function.Injective B :=
    ((LayerRetract.batchMotion P.handles).1.2.1 _ (List.get_mem _ i)).1.injective
  obtain ⟨T,eq⟩ := Handles.Position.tubeExists P.handles ⟨_,List.get_mem _ i⟩
  have center : X 0 = 0 ∧ f (c.symm 0) ∈ T.region := by
    obtain ⟨z,hz,ez⟩ := (uniq _).mpr rfl
    obtain ⟨v,ev,xv⟩ := near.self_of_nhds
    have evz : v = z := inj (ev.trans ez.symm)
    subst v
    refine ⟨xv.trans hz.1, (⟨z.2.val,hz.2⟩,z.1),?_,?_⟩
    · change ‖z.1.val‖ < 1
      rw [show z.1.val = 0 from hz.1,norm_zero]; norm_num
    · apply Subtype.val_injective.comp P.outgoing.embedding.2.1
      exact (eq _).trans ez
  have cf : Continuous f := b.emb.continuous.comp (continuous_id.prodMk continuous_const)
  have localTube : ∀ᶠ u in 𝓝 (0 : V 2), ∃ w, T.i w = f (c.symm u) ∧ X u = w.2.val := by
    filter_upwards [near,((cf.continuousAt.comp (c.symm.continuousAt hc.1)).eventually
      (T.op.eventually_mem center.2))] with u hu hit
    obtain ⟨z,ez,hz⟩ := hu
    obtain ⟨w,_,ew⟩ := hit
    have e : z = free w := inj (ez.trans ((congrArg P.outgoing.map ew.symm).trans (eq w)))
    exact ⟨w,ew,hz.trans (congrArg (fun p : Handle 2 q => p.1.val) e)⟩
  have smooth := normalSmooth b T hc X localTube
  have hinj : Function.Injective (fderiv ℝ X 0) :=
    LinearMap.injective_iff_surjective.mpr
      (show Function.Surjective (fderiv ℝ X 0).toLinearMap from sur)
  obtain ⟨e,he,center',readout,_⟩ := normalChart hc center.1 smooth hinj
  have ht : Tendsto c (𝓝 (c.symm 0)) (𝓝 0) := by
    simpa only [c.right_inv hc.1] using (c.continuousAt (c.map_target hc.1)).tendsto
  have chart : ∀ᶠ t in 𝓝 (c.symm 0), t ∈ e.source ∧
      ∃ w, T.i w = f t ∧ e t = w.2.val := by
    filter_upwards [e.open_source.eventually_mem (center' ▸ e.map_target he.1),
      c.open_source.eventually_mem (c.map_target hc.1),ht.eventually localTube,
      ht.eventually readout] with t ht' htc hw hr
    rw [c.left_inv htc] at hw hr
    obtain ⟨w,ew,xw⟩ := hw
    exact ⟨ht',w,ew,hr.trans xw⟩
  obtain ⟨U,sub,op,hU⟩ := mem_nhds_iff.mp chart
  choose w hw using fun t : U => (sub t.property).2
  refine ⟨_,uniq,U,op,hU,fun t => free (w t),fun t =>
    ⟨(w t).1.property,(eq _).symm.trans (congrArg P.outgoing.map (hw t).1)⟩,?_⟩
  have prod := restrictChart he U op (fun _ h => (sub h).1)
  rwa [show (fun t : U => e t.val) = (fun t => (free (w t)).1.val) from
    funext fun t => (hw t).2] at prod

end Crossing

section Contraction
variable {M : HandleData.Closed.{0} d} {Z : Cobordism L M} {k q : ℕ}
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact
  JointTopology.Surgery.Radial.ballCompact

theorem contractOne (Z : Cobordism L M) (a : Framing M k q)
    (K U : Set M.X) (ck : IsClosed K) (dis : Disjoint (range a.a) K)
    (op : IsOpen U) (small : attaching a ⊆ U) :
    ∃ f, Movable Z f ∧ EqOn f id K ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z, f (a.a z) ∈ U ∧ ∃ y : Disk q, y.val = c • z.2.val ∧ f (a.a z) = a.a (z.1,y) := by
  obtain ⟨c,hc,⟨b,hb,h0,path⟩,fit⟩ := Reorder.shrink a U op small
  have inside (t z) : (b t).a z ∈ Kᶜ := by
    obtain ⟨y,_,eq⟩ := path t z
    exact disjoint_left.mp dis ⟨_,eq.symm⟩
  obtain ⟨H,A,iso,_,sub,away,eq⟩ :=
    JointTopology.Surgery.extendAttachment b hb Kᶜ ck.isOpen_compl inside
  refine ⟨_,Movable.ambient Z iso,fun x hx => away 1 x (fun h => sub h hx),c,hc.1,?_⟩
  intro z
  obtain ⟨y,hy,e⟩ := path 1 z
  have scale : y.val = c • z.2.val := by simpa using hy
  have move : H (1,a.a z) = a.a (z.1,y) := by rw [← h0,eq,h0]; exact e
  refine ⟨move.symm ▸ fit (z.1,y) ?_,y,scale,move⟩
  change ‖y.val‖ ≤ c
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos hc.1]
  exact mul_le_of_le_one_right hc.1.le z.2.property

theorem contractAll (Z : Cobordism L M) (a : Fin n → Framing M k q)
    (apart : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a))
    (U : Fin n → Set M.X) (op : ∀ i, IsOpen (U i)) (small : ∀ i, attaching (a i) ⊆ U i) :
    ∃ f, Movable Z f ∧ ∀ i, ∃ c : ℝ, 0 < c ∧
      ∀ z, f ((a i).a z) ∈ U i ∧ ∃ y : Disk q, y.val = c • z.2.val ∧
        f ((a i).a z) = (a i).a (z.1,y) := by
  classical
  let := M.smooth.topologicalManifold.hausdorff
  let K := fun i => ⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (a j).a
  have cl (i) : IsClosed (K i) := (Set.toFinite _).isClosed_biUnion
    (fun j _ => (isCompact_range (a j).emb.continuous).isClosed)
  have dis (i) : Disjoint (range (a i).a) (K i) :=
    disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
      apart (Ne.symm (show j ≠ i from hj))
  choose g hg fix c hc fit using fun i => contractOne Z (a i) (K i) (U i)
    (cl i) (dis i) (op i) (small i)
  have run (s : Finset (Fin n)) : ∃ f, Movable Z f ∧
      ∀ i z, f ((a i).a z) = if i ∈ s then g i ((a i).a z) else (a i).a z := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_,levelMotion Z (Handles.Position.stationary M),?_⟩
      simp [Handles.Position.stationary]
    | @insert i s hi ih =>
      obtain ⟨f,hf,ef⟩ := ih
      refine ⟨f ∘ g i,hf.comp (hg i),?_⟩
      intro j z
      by_cases h : j = i
      · subst j
        obtain ⟨y,_,e⟩ := (fit i z).2
        simp [e,ef,hi]
      · have hit : (a j).a z ∈ K i := mem_iUnion₂.mpr ⟨j,h,mem_range_self _⟩
        rw [Function.comp_apply,fix i hit,id_eq,ef]
        simp [h]
  obtain ⟨f,hf,ef⟩ := run Finset.univ
  refine ⟨f,hf,fun i => ⟨c i,hc i,fun z => ?_⟩⟩
  rw [ef,ite_eq_left (Finset.mem_univ _)]
  exact fit i z
end Contraction

section Seams
open JointTopology.ReorderData.Lower
variable {M : HandleData.Closed.{0} d} {W Y : Body.{0} (d+1)}
  {F : Face W L} {G : Face Y M} {k q : ℕ}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem shrinkable [CompactSpace W.X] (hd : 2 < d) {g ls}
    (b : Batch F 2 (d+1-2) G g ls) : CanShrink b := by
  induction b with
  | start => exact True.intro
  | add prev a e S tr ap loc ih =>
    let := batchCompact prev
    refine ⟨ih,smallOfCompressible S (compressOfPanels S (moveByPanels wallInRight S ?_))⟩
    intro r δ hr hi hδ hs
    obtain ⟨m,path⟩ := panelMotionExists (k := 2) (q := d+1-2) hδ (hs.trans hr) hi
    exact ⟨m,correctedOfPanelTrace panelTrace (by decide) hd S hδ hs hr hi m path⟩

theorem separatedZone [CompactSpace W.X] (b : Batch F k q G f ms)
    (sep : Separated b) (a : Framing L k q) (m : Mark L Y k q)
    (hm : m ∈ ms) (ne : m.1 ≠ a) :
    Disjoint (closure (zone b a)) (range m.2) := by
  induction b with
  | start => simp at hm
  | @add X N H g ls prev Y M G c e S tr ap loc ih =>
    obtain ⟨sp,K,J,ck,cj,dis,pk,bj,rj⟩ := sep
    have sub : S.glue.old '' zone prev a ⊆ K :=
      (image_mono (zoneFootprint prev a)).trans pk
    have sj : {x | c = a ∧ x ∈ S.glue.rounding.zone} ⊆ J := by
      rintro _ ⟨_,z,_,rfl⟩
      exact rj z
    rw [zone,closure_union]
    rcases List.mem_cons.mp hm with rfl|hm
    · apply disjoint_union_left.mpr
      refine ⟨dis.mono (closure_minimal sub ck) bj,?_⟩
      change c ≠ a at ne
      simp [ne]
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    have ksub : range (S.glue.old ∘ v.2) ⊆ K := by
      rw [range_comp]
      exact (image_mono (markFootprint prev v hv)).trans pk
    refine disjoint_union_left.mpr ⟨?_,dis.symm.mono (closure_minimal sj cj) ksub⟩
    let := batchCompact prev
    let := Y.smooth.topologicalManifold.hausdorff
    have cl : IsClosed (S.glue.old '' closure (zone prev a)) :=
      (isClosed_closure.isCompact.image S.glue.oldEmb.continuous).isClosed
    apply Disjoint.mono_left (closure_minimal (image_mono subset_closure) cl)
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨t,ht⟩
    exact disjoint_left.mp (ih sp v hv ne) hx ⟨_,S.glue.oldEmb.injective ht⟩

variable {A : HandleData.Closed.{0} d} {I : Cobordism A L}

def Refines (P Q : HandleLayer I.outgoing G 2 (d+1-2))
    (e : Index P ≃ Index Q) : Prop :=
  Q.old ∘ I.incoming.map = P.old ∘ I.incoming.map ∧
  (∀ i y z, z ∈ freeFace 2 (d+1-2) →
    (P.outgoing.map y = (P.marks.get i).2 z ↔ Q.outgoing.map y = (Q.marks.get (e i)).2 z)) ∧
  ∀ i, collarSet Q (e i) ⊆ collarSet P i

theorem Refines.faces {P Q : HandleLayer I.outgoing G 2 (d+1-2)}
    {e : Index P ≃ Index Q} (h : Refines P Q e) (i) :
    faceSet Q (e i) = faceSet P i := by
  ext y
  exact ⟨fun ⟨z,hz,ez⟩ => ⟨z,hz,((h.2.1 i y z hz).mpr ez.symm).symm⟩,
    fun ⟨z,hz,ez⟩ => ⟨z,hz,((h.2.1 i y z hz).mp ez.symm).symm⟩⟩

theorem reserve (hd : 2 < d) (P : HandleLayer I.outgoing G 2 (d+1-2))
    (K : Set M.X) (cp : IsCompact K) (miss : ∀ i, Disjoint K (faceSet P i)) :
    ∃ (Q : HandleLayer I.outgoing G 2 (d+1-2)) (e : Index P ≃ Index Q),
      Refines P Q e ∧ Separated Q.handles ∧ ∀ i, Disjoint K (collarSet Q i) := by
  let := I.compact
  let := L.closed.1
  let := P.cut.smooth.topologicalManifold.hausdorff
  let D := (P.beforeStrip ∘ I.outgoing.map) ⁻¹' (P.outgoing.map '' K)
  have cd : IsCompact D := ((cp.image (faceEmbedding P.outgoing).continuous).isClosed.preimage
    ((batchContinuous P.handles).comp (faceEmbedding I.outgoing).continuous)).isCompact
  have md (m) (hm : m ∈ P.marks) : Disjoint D (range m.1.a) := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,ey⟩ ⟨z,rfl⟩
    exact disjoint_left.mp (miss i) hy ⟨wall z,visible P.handles _ (List.get_mem _ i) y z ey,
      ((batchMark P.handles _ (List.get_mem _ i)).2 z).trans ey.symm⟩
  obtain ⟨g,ns,b,len,sep,dis,ag,ends,marks,zones⟩ :=
    reserveBatch P.handles (shrinkable hd P.handles) D cd md
  let Q : HandleLayer I.outgoing G 2 (d+1-2) :=
    ⟨P.dim,P.cut,P.outgoing,g,ns,b,P.afterStrip,P.extension⟩
  refine ⟨Q,finCongr len,⟨?_,?_,?_⟩,sep,?_⟩
  · funext x
    exact congrArg P.afterStrip (ends _ (I.incoming.incl x).property (separateEnds I x))
  · intro i y z hz
    exact iff_of_eq (congrArg (P.outgoing.map y = ·) ((marks i).2 hz).symm)
  · intro i
    change P.outgoing.map ⁻¹' zone b (ns.get (Fin.cast len i)).1 ⊆ _
    rw [(marks i).1]
    exact zones _
  · intro i
    apply disjoint_left.mpr
    intro y hy h
    rcases outgoingCases P.handles y with ⟨x,hx⟩|⟨m,hm,hf⟩
    · have xd : x ∈ D := ⟨y,hy,hx.symm⟩
      exact disjoint_left.mp dis (subset_closure (zoneFootprint b (ns.get i).1 h))
        ⟨x,xd,(ag xd).trans hx⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    exact disjoint_left.mp (miss j) hy hf

theorem clearSeams (hd : 2 < d) (P : HandleLayer I.outgoing G 2 (d+1-2))
    (B : Index P → Framing M 3 (d-2))
    (avoid : ∀ i j, j ≠ i → Disjoint (range (B i).a) (faceSet P j)) :
    ∃ (R : HandleLayer I.outgoing G 2 (d+1-2)) (e : Index P ≃ Index R),
      Refines P R e ∧ ∀ i j, j ≠ i → Disjoint (range (B i).a) (collarSet R (e j)) := by
  classical
  let := I.compact
  let := M.closed.1
  obtain ⟨Q,e,h,sep,_⟩ := reserve hd P ∅ isCompact_empty (by simp)
  let J := {p : Index P × Index P // p.2 ≠ p.1}
  let K : Set M.X := ⋃ p : J, range (B p.val.1).a ∩
    Q.outgoing.map ⁻¹' closure (zone Q.handles (Q.marks.get (e p.val.2)).1)
  have ck : IsCompact K := isCompact_iUnion fun p =>
    (closedFoot (B p.val.1)).isCompact.inter_right
      (isClosed_closure.preimage (faceEmbedding Q.outgoing).continuous)
  have miss (i : Index Q) : Disjoint K (faceSet Q i) := by
    obtain ⟨t,rfl⟩ := e.surjective i
    apply disjoint_iUnion_left.mpr
    intro p
    by_cases hp : p.val.2 = t
    · rw [← hp,h.faces]
      exact (avoid _ _ p.property).mono_left inter_subset_left
    have ne : (Q.marks.get (e t)).1 ≠ (Q.marks.get (e p.val.2)).1 := by
      intro eq
      have dis := feetDisjoint Q _ _ (e.injective.ne (Ne.symm hp))
      rw [eq] at dis
      let w : Wall 2 (d+1-2) := (⟨EuclideanSpace.single 0 1,by simp⟩,⟨0,by simp⟩)
      exact disjoint_left.mp dis (mem_range_self w) (mem_range_self w)
    apply disjoint_left.mpr
    rintro y ⟨_,hy⟩ ⟨z,_,ez⟩
    exact disjoint_left.mp (separatedZone Q.handles sep _ _ (List.get_mem _ _) ne)
      hy ⟨z,ez⟩
  obtain ⟨R,l,hr,_,dis⟩ := reserve hd Q K ck miss
  refine ⟨R,e.trans l,⟨hr.1.trans h.1,fun i y z hz =>
    (h.2.1 i y z hz).trans (hr.2.1 _ y z hz),fun i => (hr.2.2 _).trans (h.2.2 i)⟩,?_⟩
  intro i j ne
  exact disjoint_left.mpr fun y hy hz => disjoint_left.mp (dis (l (e j)))
    (mem_iUnion.mpr ⟨⟨(i,j),ne⟩,hy,subset_closure (hr.2.2 (e j) hz)⟩) hz

end Seams

theorem assemble [ConnectedSpace D] (hp : regularCover p) (hd : 2 < d) (T : TwoLayer C 2)
    (lo : Fin n ≃ Index T.lower) (hi : Fin n ≃ Index T.upper)
    (H : T.middle.X → T.middle.X) (h : Movable T.intermediate H)
    (cross : ∀ i (b : Framing T.middle 3 (d-2)),
      (∀ z, b.a z = H ((T.upper.marks.get (hi i)).1.a z)) →
      ReorderData.Crossing T.lower (lo i) b)
    (apart : ∀ i j, j ≠ i → ∀ z, H ((T.upper.marks.get (hi i)).1.a z) ∉
      faceSet T.lower (lo j)) :
    ∃ S : TwoLayer C 2, Nonempty (Matching S.lower S.upper) ∧
      MatrixRealizeSpec.incidence S p (1 : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) := by
  choose m hm using fun b : Framing T.middle 3 (d-2) => BallTube.carry h.1 b
  obtain ⟨K,⟨e,he⟩,base,_⟩ := transport T H h m (fun a => congrFun (hm a))
  let a := lo.symm.trans (hi.trans e)
  let B := fun i => (K.marks.get (a i)).1
  have eq (i z) : (B (lo i)).a z = H ((T.upper.marks.get (hi i)).1.a z) := by
    simp only [B,a,Equiv.trans_apply,lo.symm_apply_apply,he,hm,Function.comp_apply]
  have miss (i j) (ne : j ≠ i) : Disjoint (range (B i).a) (faceSet T.lower j) := by
    obtain ⟨s,rfl⟩ := lo.surjective i
    obtain ⟨t,rfl⟩ := lo.surjective j
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩
    rw [eq]
    exact apart _ _ (ne_of_apply_ne lo ne) _
  obtain ⟨R,r,hr,away⟩ := clearSeams hd T.lower B miss
  have bot := hr.1.trans T.lowerBase
  obtain ⟨c,germ⟩ := PairedUpperGlue.collars T.cylinder R K bot base
  let S : TwoLayer C 2 :=
    ⟨c,T.initialLevel,T.middle,T.initial,T.cylinder,T.intermediate,R,K,bot,base,germ⟩
  have matchS : Nonempty (Matching R K) := by
    refine ⟨⟨r.symm.trans a,?_,?_⟩⟩
    · intro j
      obtain ⟨i,rfl⟩ := r.surjective j
      rw [Equiv.trans_apply,r.symm_apply_apply]
      obtain ⟨t,rfl⟩ := lo.surjective i
      exact crossingFreeTransport T.lower _ R _ (cross t _ (eq t))
        (fun z => hr.2.1 _ ((B (lo t)).a z))
    intro i j hji
    obtain ⟨s,rfl⟩ := r.surjective i
    obtain ⟨t,rfl⟩ := r.surjective j
    rw [Equiv.trans_apply,r.symm_apply_apply,hr.faces]
    exact disjoint_union_right.mpr
      ⟨miss s t (ne_of_apply_ne r hji),away s t (ne_of_apply_ne r hji)⟩
  exact ⟨S,matchS,incidenceOfMatching hp S matchS.some (lo.trans r)⟩

section Radial
open JointTopology.ReorderData.Lower
variable {M : HandleData.Closed.{0} d} {Z : Cobordism L M} {k q : ℕ}
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact
  JointTopology.Surgery.Radial.ballCompact

theorem Movable.inverse {f : M.X → M.X} (hf : Movable Z f) :
    ∃ g, Movable Z g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  obtain ⟨⟨sf,g,sg,l,r⟩,e,⟨se,u,su,le,re⟩,⟨U,ho,s,h⟩,top⟩ := hf
  have eu : ⇑e.symm = u := funext fun x => e.injective ((e.apply_symm_apply x).trans (re x).symm)
  refine ⟨g,⟨⟨sg,f,sf,r,l⟩,e.symm,?_,⟨U,ho,s,?_⟩,?_⟩,l,r⟩
  · rw [eu]
    exact ⟨su,e,se,re,le⟩
  · intro x hx
    exact e.symm_apply_eq.mpr (h hx).symm
  · intro x
    exact e.symm_apply_eq.mpr (by rw [top,r])

theorem avoidCores (Z : Cobordism L M)
    (a : Fin n → Framing M k q) (b : Fin n → Set M.X)
    (apart : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a))
    (cl : ∀ j, IsClosed (b j))
    (miss : ∀ i j, j ≠ i → Disjoint (attaching (a i)) (b j)) :
    ∃ f, Movable Z f ∧ (∀ i j, j ≠ i → ∀ z, f ((a i).a z) ∉ b j) ∧
      ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ z, ∃ y : Disk q, y.val = c • z.2.val ∧
        f ((a i).a z) = (a i).a (z.1,y) := by
  let U := fun i => (⋃ j ∈ ({i}ᶜ : Set (Fin n)), b j)ᶜ
  have op (i) : IsOpen (U i) := ((Set.toFinite _).isClosed_biUnion fun j _ => cl j).isOpen_compl
  have small (i) : attaching (a i) ⊆ U i := by
    intro x hx he
    obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp he
    exact disjoint_left.mp (miss i j hj) hx hit
  obtain ⟨f,hf,fit⟩ := contractAll Z a apart U op small
  refine ⟨f,hf,?_,?_⟩
  · intro i j ne z hit
    obtain ⟨_,_,e⟩ := fit i
    exact (e z).1 (mem_iUnion₂.mpr ⟨j,ne,hit⟩)
  · intro i
    obtain ⟨c,hc,e⟩ := fit i
    exact ⟨c,hc,fun z => (e z).2⟩

theorem separateFeet {r t : ℕ} (Z : Cobordism L M)
    (a : Fin n → Framing M k q) (b : Fin n → Framing M r t)
    (aa : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a))
    (bb : Pairwise fun i j => Disjoint (range (b i).a) (range (b j).a))
    (miss : ∀ i j, j ≠ i → Disjoint (attaching (a i)) (attaching (b j))) :
    ∃ (f g : M.X → M.X), Movable Z f ∧ Movable Z g ∧
      (∀ i j, j ≠ i → ∀ z w, f ((a i).a z) ≠ g ((b j).a w)) ∧
      (∀ i x, f ((a i).a (x,⟨0,by simp⟩)) = (a i).a (x,⟨0,by simp⟩)) ∧
      ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ z, ∃ y : Disk t, y.val = c • z.2.val ∧
        g ((b j).a z) = (b j).a (z.1,y) := by
  let := M.smooth.topologicalManifold.hausdorff
  have cl (j) : IsClosed (attaching (b j)) :=
    ((isClosed_eq (f := fun z : Wall r t => z.2.val) (by fun_prop)
      (continuous_const (y := (0 : V t)))).isCompact.image (b j).emb.continuous).isClosed
  obtain ⟨f,hf,af,sf⟩ := avoidCores Z a _ aa cl miss
  let K := fun i => range (f ∘ (a i).a)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.1.1 x).1
  have ck (i) : IsClosed (K i) := (isCompact_range (cf.comp (a i).emb.continuous)).isClosed
  have dis (j i) (h : i ≠ j) : Disjoint (attaching (b j)) (K i) := by
    apply disjoint_left.mpr
    rintro _ hy ⟨z,rfl⟩
    exact af i j h.symm z hy
  obtain ⟨g,hg,ag,sg⟩ := avoidCores Z b K bb ck dis
  refine ⟨f,g,hf,hg,fun i j ne z w e => ag j i ne.symm w ⟨z,e⟩,?_,sg⟩
  intro i x
  obtain ⟨c,hc,sc⟩ := sf i
  obtain ⟨y,hy,eq⟩ := sc (x,⟨0,by simp⟩)
  exact eq.trans (congrArg (a i).a (Prod.ext rfl (Subtype.ext (by simpa using hy))))

end Radial

section Scaling
open JointTopology.ReorderData.Lower
variable {M : HandleData.Closed.{0} d} {W Y : Body.{0} (d+1)}
  {F : Face W L} {G : Face Y M} {q r : ℕ}

set_option maxHeartbeats 400000 in
theorem scaledCrossing (P : HandleLayer F G 2 q) (i : Index P)
    (a : Framing M q 2)
    (eq : ∀ w, P.outgoing.map (a.a w) = (P.marks.get i).2 (free w))
    (g : M.X → M.X) (inj : Function.Injective g)
    (scale : ∃ c : ℝ, 0 < c ∧ ∀ z, ∃ y : Disk 2, y.val = c • z.2.val ∧
      g (a.a z) = a.a (z.1,y))
    (b : Framing M 3 r) {e : Crossing.Coordinates 2} (he : Crossing.Chart e)
    (uniq : ∀ t, P.outgoing.map (g (b.a (t,⟨0,by simp⟩))) ∈
      (P.marks.get i).2 '' belt 2 q ↔ t = e.symm 0)
    (X : V 2 → V 2)
    (near : ∀ᶠ u in 𝓝 (0 : V 2), ∃ z, (P.marks.get i).2 z =
      P.outgoing.map (g (b.a (e.symm u,⟨0,by simp⟩))) ∧ X u = z.1.val)
    (sur : Function.Surjective (fderiv ℝ X 0)) : ReorderData.Crossing P i b := by
  obtain ⟨c,hc,scale⟩ := scale
  have fixed (x) (hx : P.outgoing.map x ∈ (P.marks.get i).2 '' belt 2 q) : g x = x := by
    obtain ⟨z,hz,ez⟩ := hx
    let w := freeParam z hz.2
    have ex : a.a w = x := faceInj _ ((eq w).trans ez)
    obtain ⟨y,hy,ey⟩ := scale w
    have zero : w.2.val = 0 := hz.1
    have dy : y = w.2 := Subtype.ext (by rw [hy,zero,smul_zero])
    rw [← ex,ey,dy]
  have diff : DifferentiableAt ℝ X 0 := by
    by_contra bad
    rw [fderiv_zero_of_not_differentiableAt bad] at sur
    obtain ⟨v,hv⟩ := sur (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h : (0 : V 2) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := hv
    simpa using congrArg norm h
  have zero : X 0 = 0 := by
    obtain ⟨z,ez,hz⟩ := near.self_of_nhds
    obtain ⟨w,hw,ew⟩ := (uniq _).mpr rfl
    have zw := (batchMark P.handles _ (List.get_mem _ i)).1.injective (ez.trans ew.symm)
    subst w
    exact hz.trans hw.1
  refine crossing P i b he ?_ (fun u => c⁻¹ • X u) ?_ ?_
  · intro t
    rw [← uniq]
    constructor
    · intro h; rwa [fixed _ h]
    · intro h
      have h' := inj (fixed _ h)
      rwa [h'] at h
  · have small : ∀ᶠ u in 𝓝 (0 : V 2), ‖c⁻¹ • X u‖ < 1 := by
      have tend : Tendsto (fun u => ‖X u‖) (𝓝 0) (𝓝 ‖X 0‖) := diff.continuousAt.norm.tendsto
      have lt : ‖X 0‖ < c := by simpa [zero] using hc
      filter_upwards [tend.eventually (gt_mem_nhds lt)] with u h
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_lt_iff₀ hc,mul_one]
      exact h
    filter_upwards [near,small] with u hu hs
    obtain ⟨z,ez,hz⟩ := hu
    have freeZ := visibleBlock P.handles _ (List.get_mem _ i) _ z ez.symm
    let w := freeParam z freeZ
    let t : Wall q 2 := (w.1,⟨c⁻¹ • X u,hs.le⟩)
    obtain ⟨y,hy,ey⟩ := scale t
    have yw : y = w.2 := Subtype.ext (hy.trans (by
      change c • (c⁻¹ • X u) = z.1.val
      rw [smul_inv_smul₀ hc.ne',hz]))
    have h : a.a t = b.a (e.symm u,⟨0,by simp⟩) := by
      apply inj
      rw [ey,yw]
      exact faceInj _ ((eq w).trans ez)
    exact ⟨free t,(eq t).symm.trans (congrArg P.outgoing.map h),rfl⟩
  · rw [fderiv_fun_const_smul diff]
    intro y
    obtain ⟨v,hv⟩ := sur (c • y)
    exact ⟨v,show c⁻¹ • fderiv ℝ X 0 v = y by rw [hv,inv_smul_smul₀ hc.ne']⟩

end Scaling

open JointTopology.ReorderData.Lower

theorem indices (T : TwoLayer C 2)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks})
    (hi : Fin n ≃ {m // m ∈ blocks T.upper}) :
    ∃ (l : Fin n ≃ Index T.lower) (h : Fin n ≃ Index T.upper),
      (∀ i, T.lower.marks.get (l i) = (lo i).val) ∧
      ∀ i, (T.upper.marks.get (h i)).1 = (hi i).val.1 := by
  classical
  obtain ⟨nd,nu⟩ := distinctMarks T
  let a := List.Nodup.getEquiv _ nd
  let b := List.Nodup.getEquiv _ nu
  let h := finCongr (show (blocks T.upper).length = T.upper.marks.length by simp [blocks])
  refine ⟨lo.trans a.symm,(hi.trans b.symm).trans h,fun i =>
    congrArg Subtype.val (a.apply_symm_apply (lo i)),?_⟩
  intro i
  have eq : ((blocks T.upper).get (b.symm (hi i))).1 = (hi i).val.1 :=
    congrArg (fun x => x.val.1) (b.apply_symm_apply (hi i))
  rw [← eq]
  simp [h,blocks,List.get_eq_getElem]

/-- Contract the transported upper feet first. Contracting the free faces
in the opposite direction then clears all other faces. The diagonal
normal coordinate is rescaled by the inverse contraction factor. -/
theorem attach : IsolatedReattachmentSpec.statement := by
  intro d n L N C hd T D _ _ p hp _ _ φ lo hi isolated
  obtain ⟨l,h,el,eh⟩ := indices T lo hi
  choose t ht using fun i => Handles.Position.tubeExists T.lower.handles (lo i)
  let a := fun i => PairedUpperGlue.moved φ (T.upper.marks.get (h i)).1
  let b : Fin n → Framing T.middle (d+1-2) 2 := fun i =>
    ⟨by omega,(t i).i,(t i).emb,(t i).plots⟩
  have lower (i w) : T.lower.outgoing.map ((b i).a w) =
      (T.lower.marks.get (l i)).2 (free w) := by rw [el]; exact ht _ _
  have upper (i x) : (a i).a (x,⟨0,by simp⟩) =
      IsolatedReattachmentSpec.core T φ (hi i) (surface x) := by
    simp only [a,PairedUpperGlue.moved,eh,Function.comp_apply]
    rfl
  have aa : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a) :=
    PairedUpperGlue.movedApart φ (fun i => (T.upper.marks.get (h i)).1)
      (fun _ _ ne => feetDisjoint T.upper _ _ (h.injective.ne ne))
  have bb : Pairwise fun i j => Disjoint (range (b i).a) (range (b j).a) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,ew⟩
    exact disjoint_left.mp (blocksDisjoint T.lower _ _ (l.injective.ne ne))
      ⟨_,(lower i z).symm⟩ ⟨_,(lower j w).symm.trans (congrArg T.lower.outgoing.map ew)⟩
  have miss (i j) (ne : j ≠ i) : Disjoint (attaching (a i)) (attaching (b j)) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨x,y⟩,hy,rfl⟩ ⟨w,hw,ew⟩
    have yz : y = ⟨0,by simp⟩ := Subtype.ext hy
    subst y
    apply isolated.1 i j ne (surface x)
    dsimp only
    rw [← upper]
    exact ⟨free w,⟨hw,w.1.property⟩,(ht j w).symm.trans (congrArg T.lower.outgoing.map ew)⟩
  obtain ⟨f,g,hf,hg,dis,fix,scale⟩ := separateFeet T.intermediate a b aa bb miss
  obtain ⟨u,hu,ug,gu⟩ := hg.inverse
  refine assemble hp (by omega) T l h (u ∘ f ∘ φ.act 1) (hu.comp (hf.comp (levelMotion _ φ))) ?_ ?_
  · intro i v ev
    have coreEq (x) : g (v.a (x,⟨0,by simp⟩)) =
        IsolatedReattachmentSpec.core T φ (hi i) (surface x) := by
      rw [ev,Function.comp_apply,gu,← upper]
      exact fix i x
    obtain ⟨c,hc,uniq,X,near,sur⟩ := isolated.2 i
    refine scaledCrossing T.lower (l i) (b i) (lower i) g ug.injective (scale i) v hc ?_ X ?_ sur
    · intro x
      rw [coreEq,el,uniq]
      exact boundary.injective.eq_iff
    · filter_upwards [near] with y hy
      rw [coreEq,el]
      exact hy
  · intro i j ne z hit
    obtain ⟨w,hw,e⟩ := hit
    apply dis i j ne z (freeParam w hw)
    apply gu.injective
    rw [ug]
    exact faceInj _ (e.symm.trans (lower j (freeParam w hw)).symm)

end IndexGeometry.TOP08.IsolatedReattachment
