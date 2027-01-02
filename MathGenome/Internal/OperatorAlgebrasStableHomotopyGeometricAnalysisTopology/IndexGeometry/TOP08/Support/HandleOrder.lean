import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIntervalCompress
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanSard
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleOrder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2

noncomputable section
namespace IndexGeometry.TOP08.HandleOrder
open JointTopology HandleData SurgeryData DualData QuadraticTransport Set
universe u
variable {d k q : ℕ} {A B M : Closed.{u} d}

def Cut.reverse {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
    (c : Cut L R C) : Cut (turn R) (turn L) (turn C) where
  i := c.j
  j := c.i
  left := c.right
  right := c.left
  base := c.top
  top := c.base
  meet x y := by
    exact eq_comm.trans ((c.meet y x).trans (exists_congr fun _ => and_comm))
  cover := (union_comm _ _).trans c.cover

theorem exterior_reverse {a : Framing A k q} {R : Replacement a B}
    {S : Replacement (exchanged R) A} (h : Restores R S) :
    exterior S = fun y x => exterior R x y := by
  funext y x
  apply propext
  unfold exterior
  rw [h.1]
  change (y ∉ range R.insert ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨hy,hx,w,hw,hs⟩
    obtain ⟨z,hz⟩ := R.quotientMap.surjective y
    cases z with
    | inr p => exact (hy ⟨p,hz⟩).elim
    | inl z =>
      change R.keep z = y at hz
      obtain ⟨hmem,he⟩ := h.2 z
      have e : (⟨R.keep z,hmem⟩ : ↥(SurgeryData.complement (exchanged R))) = w :=
        Subtype.ext (hz.trans hw.symm)
      rw [e,hs] at he
      exact ⟨hx,hy,z,he.symm,hz⟩
  · rintro ⟨hx,hy,z,rfl,rfl⟩
    obtain ⟨hm,he⟩ := h.2 z
    exact ⟨hy,hx,⟨_,hm⟩,rfl,he⟩

theorem Batch.reverse {C : Cobordism A B} {n f} (b : Batch k q C n f) :
    Nonempty (Batch q k (turn C) n (fun y x => f x y)) := by
  induction b with
  | single t =>
    obtain ⟨s,h⟩ := JointTopology.Surgery.dualTrace t
    rw [← exterior_reverse h]
    exact ⟨.single s⟩
  | join c _ _ h il ir =>
    obtain ⟨l⟩ := il
    obtain ⟨r⟩ := ir
    rw [Nat.add_comm]
    have b := Batch.join c.reverse r l (fun y => (h y).symm)
    simpa only [and_comm] using Nonempty.intro b

theorem Ordered.reverse {C : Cobordism A B} {xs} (p : Ordered C xs) :
    Nonempty (Ordered (turn C) (xs.reverse.map Prod.swap)) := by
  induction p with
  | product l r => exact ⟨.product r l⟩
  | group b =>
    obtain ⟨t⟩ := b.reverse
    rw [List.reverse_replicate,List.map_replicate]
    exact ⟨.group t⟩
  | join c _ _ lt il ir =>
    obtain ⟨l⟩ := il
    obtain ⟨r⟩ := ir
    rw [List.reverse_append,List.map_append]
    refine ⟨.join c.reverse r l ?_⟩
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact (lt b (List.mem_reverse.mp hb) a (List.mem_reverse.mp ha)).symm

theorem reversal : reversalType.{u} := by
  intro d A B C D xs p
  obtain ⟨h⟩ := p.layers.reverse
  exact ⟨⟨turn p.middle,p.embed,p.smooth,p.b,p.a,p.hb,p.ha,p.right,p.left,
    p.apart.symm,p.image.trans (congrArg (·ᶜ) (union_comm _ _)),h⟩⟩

theorem transport : transportType.{u} :=
  ⟨JointTopology.Surgery.traceAttachment,JointTopology.Surgery.transportAttachment,
    Reorder.interchange⟩

theorem lowIndices {C : Cobordism A B} (D : Collared C) (hd : 1 ≤ d) :
    ∃ ks, Nonempty (Reorder.Ordered D ks) ∧ relativePresentation D
      (List.replicate (ks.count 0) 0 ++ List.replicate (ks.count 1) 1 ++ ks.filter (2 ≤ ·)) := by
  obtain ⟨ks,h⟩ := Decomposition.finiteRelative D
  exact ⟨ks,Reorder.reorder D ks hd h⟩


open Reorder.Sort Topology
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact
  JointTopology.Surgery.Radial.ballCompact

/-- Transport every parameter of a subsequent attachment. -/
def carry {f : A.X → B.X} (hf : IsDiffeomorphism A.smooth B.smooth f)
    (a : Framing A k q) : Framing B k q where
  dim := a.dim
  a := f ∘ a.a
  emb := by
    obtain ⟨h,g,hg,l,r⟩ := hf
    let e : A.X ≃ₜ B.X := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (h x).1,
      continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
    exact e.isEmbedding.comp a.emb
  smooth z n s g t ht :=
    (a.smooth z n s g t ht).trans (DGlue.diffeoPlots hf (a.a ∘ g) t)

variable {i j : ℕ}

/-- Use the inverse extension of a radial contraction of the free face.
This works also for an empty foot or an empty free face. -/
theorem radialClear (C : Cobordism A M) (a : Framing M q k) (b : Framing M i j)
    (h : Disjoint (attaching b) (attaching a)) :
    ∃ c, Moves C b c ∧ Disjoint (range c.a) (range a.a) := by
  let := M.smooth.topologicalManifold.hausdorff
  have cl : IsClosed (attachingSphere q k) :=
    isClosed_eq (f := fun p : Wall q k => p.2.val) (by fun_prop) continuous_const
  have op : IsOpen (attaching a)ᶜ := (cl.isCompact.image a.emb.continuous).isClosed.isOpen_compl
  obtain ⟨v,mv,hv⟩ := shrinkAway Reorder.shrink C b op (fun _ hx => disjoint_left.mp h hx)
  obtain ⟨r,hr,⟨w,hw,h0,hw'⟩,small⟩ := Reorder.shrink a (range v.a)ᶜ
    (isCompact_range v.emb.continuous).isClosed.isOpen_compl (fun _ hx hy => hv hy hx)
  obtain ⟨H,_,iso,_,_,_,track⟩ := JointTopology.Surgery.extendAttachment w hw univ
    isOpen_univ (fun _ _ => mem_univ _)
  obtain ⟨e,he,fix,eq⟩ := liftEnd C iso
  obtain ⟨hf,g,hg,l,t⟩ := iso.2.1 1
  have inv : IsDiffeomorphism M.smooth M.smooth g := ⟨hg,_,hf,t,l⟩
  let c := carry inv v
  have move : Moves C c v := by
    refine ⟨e,he,fix,fun p => (eq _).trans (congrArg C.outgoing.map (t (v.a p)))⟩
  refine ⟨c,mv.trans move.symm,disjoint_left.mpr ?_⟩
  rintro _ ⟨p,rfl⟩ ⟨z,hz⟩
  have hz' := track 1 z
  rw [h0,hz] at hz'
  obtain ⟨y,hy,hy'⟩ := hw' 1 z
  have bound : ‖y.val‖ ≤ r := by
    simp only [hy,show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
    exact mul_le_of_le_one_right hr.1.le z.2.property
  exact small (z.1,y) bound ⟨p,(t (v.a p)).symm.trans (hz'.trans hy')⟩

theorem exterior_range {a : Framing A k q} (R : Replacement a B) (y : B.X) :
    (∃ x, exterior R x y) ↔ y ∉ range R.insert := by
  refine ⟨fun ⟨_,h⟩ => h.2.1, fun hy => ?_⟩
  obtain ⟨z,hz⟩ := R.quotientMap.surjective y
  cases z with
  | inr p => exact (hy ⟨p,hz⟩).elim
  | inl z =>
    change R.keep z = y at hz
    refine ⟨z.val,?_,hy,z,rfl,hz⟩
    rintro ⟨w,e⟩
    have hw : ‖w.2.val‖ = 1 := le_antisymm w.2.property
      (le_of_not_gt fun lt => z.property ⟨w,lt,e⟩)
    let u : Rim k q := (w.1,⟨w.2.val,hw⟩)
    exact hy ⟨_,((R.meet z (rim u.swap)).mpr ⟨u,e.symm,rfl⟩).symm.trans hz⟩

theorem exterior_pull {a : Framing A k q} (R : Replacement a B)
    (b : Framing B i j) (h : ∀ z, ∃ x, exterior R x (b.a z)) :
    ∃ c : Framing A i j, ∀ z, exterior R (c.a z) (b.a z) := by
  choose x hx using h
  choose f hf eq using fun z => (hx z).2.2
  have e : R.keep ∘ f = b.a := funext eq
  have emb : IsEmbedding (R.keep ∘ f) := e.symm ▸ b.emb
  have fe : IsEmbedding f := .of_comp
    (R.kept.isInducing.continuous_iff.mpr emb.continuous) R.kept.continuous emb
  refine ⟨⟨b.dim,Subtype.val ∘ f,IsEmbedding.subtypeVal.comp fe,?_⟩,?_⟩
  · intro z n s g t ht
    have r := R.keepSmooth _ n s (f ∘ g) t rfl
    rw [← Function.comp_assoc,e] at r
    exact (b.smooth z n s g t ht).trans r.symm
  · intro z
    change exterior R (f z).val _
    rw [hf]
    exact hx z

theorem Batch.unique {C : Cobordism A B} {n f} (p : Batch k q C n f) :
    ∀ {x x' y}, f x y → f x' y → x = x' := by
  induction p with
  | single t =>
    rintro x x' y ⟨_,_,z,rfl,h⟩ ⟨_,_,w,rfl,g⟩
    exact congrArg Subtype.val (t.step.endMap.kept.injective (h.trans g.symm))
  | join _ _ _ _ l r =>
    rintro x x' y ⟨z,h,g⟩ ⟨w,h',g'⟩
    exact l h ((r g g').symm ▸ h')

/-- A whole later framed wall descends through a disjoint layer. -/
theorem Batch.pull {C : Cobordism A B} {n f} (p : Batch k q C n f) :
    ∀ b : Framing B i j, (∀ z, ∃ x, f x (b.a z)) →
      ∃ c : Framing A i j, ∀ z, f (c.a z) (b.a z) := by
  induction p with
  | single t => exact exterior_pull _
  | join _ _ right _ l r =>
    intro b hb
    choose x y h g using hb
    obtain ⟨v,hv⟩ := r b (fun z => ⟨_,g z⟩)
    obtain ⟨u,hu⟩ := l v (fun z => ⟨_,right.unique (g z) (hv z) ▸ h z⟩)
    exact ⟨u,fun z => ⟨_,hu z,hv z⟩⟩

theorem clearAndPull {C : Cobordism A B} {a : Framing M k q}
    (R : Replacement a B) (b : Framing B i j)
    (h : Disjoint (attaching b) (beltSphere R)) :
    ∃ (v : Framing B i j) (w : Framing M i j),
      Moves C b v ∧ Disjoint (range a.a) (range w.a) ∧
        ∀ z, exterior R (w.a z) (v.a z) := by
  have dis : Disjoint (attaching b) (attaching (exchanged R)) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨p,hp,rfl⟩
    exact disjoint_left.mp h hx ⟨p,⟨hp,p.1.property⟩,rfl⟩
  obtain ⟨v,mv,hv⟩ := radialClear C _ _ dis
  obtain ⟨w,hw⟩ := exterior_pull R v fun z =>
    (exterior_range R _).mpr (disjoint_left.mp hv (mem_range_self z))
  refine ⟨v,w,mv,disjoint_right.mpr ?_,hw⟩
  rintro _ ⟨z,rfl⟩
  exact (hw z).1

/-- A chronological cutting into groups before sorting. Each pair stores
the index and the number of handles, with a final regular strip. -/
inductive Run : {A B : Closed.{u} d} → Cobordism A B → List (ℕ × ℕ) → Prop
  | last {A B : Closed.{u} d} {C : Cobordism A B}
      (p : Cylinder C) (r : Cylinder (turn C)) : Run C []
  | cons {A M B : Closed.{u} d} {L : Cobordism A M} {R : Cobordism M B}
      {C : Cobordism A B} {k q n f xs} (cut : Cut L R C)
      (dim : k + q = d+1) (b : Batch k q L n f) (tail : Run R xs) :
      Run C ((k,n) :: xs)

def expand (d : ℕ) (xs : List (ℕ × ℕ)) :=
  xs.flatMap fun p => List.replicate p.2 (p.1,d+1-p.1)

theorem Run.bound {C : Cobordism A B} {xs} (p : Run C xs) :
    ∀ x ∈ xs, x.1 ≤ d+1 := by
  induction p with
  | last => simp
  | cons _ dim _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact dim ▸ Nat.le_add_right _ _
    · exact ih x h

theorem Run.ordered {C : Cobordism A B} {xs} (p : Run C xs)
    (h : xs.Pairwise (fun x y => x.1 < y.1)) :
    Nonempty (Ordered C (expand d xs)) := by
  induction p with
  | last l r => exact ⟨.product l r⟩
  | @cons A M B L R C k q n f xs c dim b t ih =>
    obtain ⟨lt,pw⟩ := List.pairwise_cons.mp h
    obtain ⟨o⟩ := ih pw
    change Nonempty (Ordered C (List.replicate n (k,d+1-k) ++ expand d xs))
    rw [show d+1-k = q by omega]
    refine ⟨.join c (.group b) o ?_⟩
    intro x hx y hy
    obtain ⟨z,hz,hy'⟩ := List.mem_flatMap.mp hy
    rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy').2]
    have le := t.bound _ hz
    have l : k < z.1 := lt _ hz
    exact ⟨l,show d+1-z.1 < q by omega⟩

/-- Only the first two cuts have to be changed. The arbitrary tail
includes the final regular collar. -/
structure LocalChanges (d : ℕ) : Prop where
  exchange : ∀ {A B : Closed.{u} d} {C : Cobordism A B} {k i n m xs},
    i < k → Run C ((k,n)::(i,m)::xs) → Run C ((i,m)::(k,n)::xs)
  combine : ∀ {A B : Closed.{u} d} {C : Cobordism A B} {k n m xs},
    Run C ((k,n)::(k,m)::xs) → Run C ((k,n+m)::xs)

theorem insertGroup (moves : LocalChanges.{u} d) (x : ℕ × ℕ) (xs : List (ℕ × ℕ))
    (pw : xs.Pairwise (fun a b => a.1 < b.1)) {C : Cobordism A B}
    (p : Run C (x :: xs)) :
    ∃ ys, Run C ys ∧ ys.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ z ∈ ys, z.1 = x.1 ∨ ∃ w ∈ xs, z.1 = w.1 := by
  induction xs generalizing A C with
  | nil => exact ⟨[x],p,by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨lt,h⟩ := List.pairwise_cons.mp pw
    rcases lt_trichotomy x.1 y.1 with l|e|g
    · refine ⟨_,p,List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨lt,h⟩⟩,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|r
        · exact l
        · exact l.trans (lt _ r)
      intro z hz
      rcases List.mem_cons.mp hz with rfl|r
      · exact .inl rfl
      · exact .inr ⟨_,r,rfl⟩
    · obtain ⟨k,n⟩ := x
      obtain ⟨i,m⟩ := y
      change k = i at e
      subst i
      refine ⟨_,moves.combine p,List.pairwise_cons.mpr ⟨lt,h⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|r
      · exact .inl rfl
      · exact .inr ⟨_,List.mem_cons_of_mem _ r,rfl⟩
    · cases moves.exchange g p with
      | cons c dim b t =>
        obtain ⟨zs,r,s,keys⟩ := ih h t
        refine ⟨_,Run.cons c dim b r,List.pairwise_cons.mpr ⟨?_,s⟩,?_⟩
        · intro z hz
          rcases keys z hz with e|⟨w,hw,e⟩
          · rw [e]; exact g
          · rw [e]; exact lt w hw
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h'
        · exact .inr ⟨_,List.mem_cons_self,rfl⟩
        rcases keys z h' with e|⟨w,hw,e⟩
        · exact .inl e
        · exact .inr ⟨w,List.mem_cons_of_mem _ hw,e⟩

theorem Run.sort (moves : LocalChanges.{u} d) {C : Cobordism A B} {xs} (p : Run C xs) :
    ∃ ys, Run C ys ∧ ys.Pairwise (fun a b => a.1 < b.1) := by
  induction p with
  | last l r => exact ⟨[],.last l r,by simp⟩
  | cons c dim b _ ih =>
    obtain ⟨ys,r,h⟩ := ih
    obtain ⟨zs,s,t,_⟩ := insertGroup moves _ ys h (.cons c dim b r)
    exact ⟨zs,s,t⟩

/-- The geometric input still needed from the collared Morse filtration.
No ordering constraint is imposed. -/
structure CutRun {C : Cobordism A B} (D : Collared C) where
  middle : Cobordism A B
  embed : middle.W.X → C.W.X
  smooth : IsSmoothEmbedding middle.W.smooth C.W.smooth embed
  a : ℝ
  b : ℝ
  ha : a ∈ Ioo 0 D.left.width
  hb : b ∈ Ioo 0 D.right.width
  left : ∀ x, embed (middle.incoming.map x) = D.left.j (x,⟨a,ha.1.le,ha.2⟩)
  right : ∀ y, embed (middle.outgoing.map y) = D.right.j (y,⟨b,hb.1.le,hb.2⟩)
  apart : Disjoint (strip D.left a) (strip D.right b)
  image : range embed = (strip D.left a ∪ strip D.right b)ᶜ
  xs : List (ℕ × ℕ)
  run : Run middle xs

theorem reduceExistence
    (cut : ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} (D : Collared C)
      (ks : List ℕ), relativePresentation D ks → Nonempty (CutRun D))
    (moves : ∀ d, LocalChanges.{u} d) : existenceType.{u} := by
  intro d A B C D
  obtain ⟨ks,h⟩ := Decomposition.finiteRelative D
  obtain ⟨p⟩ := cut D ks h
  obtain ⟨ys,r,s⟩ := p.run.sort (moves d)
  obtain ⟨o⟩ := r.ordered s
  exact ⟨_,⟨⟨p.middle,p.embed,p.smooth,p.a,p.b,p.ha,p.hb,p.left,p.right,p.apart,p.image,o⟩⟩⟩


section Avoid
open MeasureTheory Filter
open scoped Topology ContDiff
private abbrev E (n : ℕ) := Fin n → ℝ
private abbrev coord (n : ℕ) : V n ≃L[ℝ] E n := EuclideanSpace.equiv _ _

/-- The domain may be just the part of the sphere mapping into a closed
wall. Smooth extensions of its plots suffice, even at the rim. -/
private theorem nullProjection (h : q ≤ j) (s : Set (E q))
    (hs : ∀ x : s, ‖(coord q).symm x.val‖ = 1) (f : s → E j)
    (hf : ∀ x, ambient id s f x) : volume (range f) = 0 := by
  have null : volume s = 0 := by
    have hz := Measure.addHaar_sphere_of_ne_zero (volume : Measure (V q)) 0
      (one_ne_zero : (1:ℝ) ≠ 0)
    apply measure_mono_null _ ((PiLp.volume_preserving_toLp (Fin q)).quasiMeasurePreserving.preimage_null hz)
    intro x hx
    exact mem_sphere_zero_iff_norm.mpr (hs ⟨x,hx⟩)
  rw [← image_univ]
  apply SmoothManifolds.Ch04.SardVanishingLayer.image_null_of_locally_image_null
  intro x _
  obtain ⟨U,ho,hx,g,hg,eg⟩ := hf x
  obtain ⟨W,sub,hw,mem⟩ := mem_nhds_iff.mp
    (inter_mem eg (continuous_subtype_val.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)))
  refine ⟨W,hw,mem,?_⟩
  have diff := hg.differentiableOn (by simp)
  have im : f '' (univ ∩ W) ⊆ g '' (s ∩ U) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y.val,⟨y.property,(sub hy.2).2⟩,(sub hy.2).1⟩
  apply measure_mono_null im
  rcases h.eq_or_lt with rfl|lt
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (diff.mono inter_subset_right) (measure_mono_null inter_subset_left null)
  · exact measure_mono_null (image_mono inter_subset_right)
      (SmoothManifolds.Ch04.euclidean_image_null_of_dimension_lt lt U g ho diff)


private def badOffsets (a : Framing M q k) (b : Framing M i j) : Set (E j) :=
  {z | ∃ p : Wall i j, b.a p ∈ attaching a ∧ coord j p.2.val = z}

private theorem badOffsets_null (a : Framing M q k) (b : Framing M i j)
    (h : q ≤ j) : volume (badOffsets a b) = 0 := by
  let s : Set (E q) := {x | ∃ p : Wall q k, coord q p.1.val = x ∧
    p.2.val = 0 ∧ a.a p ∈ range b.a}
  choose p hp h0 w hw using fun x : s => x.property
  have eq : b.a ∘ w = a.a ∘ p := funext hw
  have inv (x : s) : (coord q).symm x.val = (p x).1.val := by
    exact (congrArg (coord q).symm (hp x).symm).trans ((coord q).symm_apply_apply _)
  let f : s → E j := fun x => coord j (w x).2.val
  have plots (x : s) : wallPlots i j s w x := by
    apply (b.smooth _ q s w x rfl).mpr
    rw [eq]
    apply (a.smooth _ q s p x rfl).mp
    refine ⟨univ,isOpen_univ,mem_univ _,fun z => ((coord q).symm z,0),
      ((coord q).symm.contDiff.prodMk contDiff_const).contDiffOn,?_⟩
    exact Eventually.of_forall fun y => Prod.ext (inv y) (h0 y).symm
  have nf : volume (range f) = 0 := by
    refine nullProjection h s (fun x => (congrArg norm (inv x)).trans (p x).1.property) f ?_
    intro x
    obtain ⟨U,ho,hx,G,hG,eg⟩ := plots x
    refine ⟨U,ho,hx,fun z => coord j (G z).2,(coord j).contDiff.comp_contDiffOn hG.snd,?_⟩
    filter_upwards [eg] with y hy
    rw [hy]
    rfl
  apply measure_mono_null _ nf
  rintro _ ⟨v,⟨u,hu,e⟩,rfl⟩
  let x : s := ⟨coord q u.1.val,u,rfl,hu,v,e.symm⟩
  have ep : p x = u := Prod.ext (Subtype.ext ((coord q).injective (hp x)))
    (Subtype.ext ((h0 x).trans (show u.2.val = 0 from hu).symm))
  have ew : w x = v := b.emb.injective ((hw x).trans ((congrArg a.a ep).trans e))
  exact ⟨x,congrArg (fun z : Wall i j => coord j z.2.val) ew⟩

/-- A single translation of the normal disk avoids all the specified
belt cores. No nonemptiness of either sphere is required. -/
theorem chooseOffset (S : Set (Framing M q k)) (hs : S.Finite) (b : Framing M i j)
    (h : q ≤ j) : ∃ z : Disk j, ‖z.val‖ < 1 ∧
      ∀ a ∈ S, ∀ v, b.a (v,z) ∉ attaching a := by
  have null : volume (⋃ a ∈ S, badOffsets a b) = 0 :=
    (measure_biUnion_null_iff hs.countable).mpr fun a _ => badOffsets_null a b h
  let U := (coord j).symm ⁻¹' Metric.ball (0 : V j) 1
  have op : IsOpen U := Metric.isOpen_ball.preimage (coord j).symm.continuous
  have pos := op.measure_pos volume (show U.Nonempty from ⟨0,by simp [U]⟩)
  obtain ⟨x,hx,out⟩ := not_subset.mp (show ¬ U ⊆ ⋃ a ∈ S, badOffsets a b from
    fun sub => pos.ne' (measure_mono_null sub null))
  have lt : ‖(coord j).symm x‖ < 1 := mem_ball_zero_iff.mp hx
  refine ⟨⟨_,lt.le⟩,lt,fun a ha v hv => out (mem_iUnion₂.mpr ⟨a,ha,?_⟩)⟩
  exact ⟨_,hv,(coord j).apply_symm_apply x⟩
end Avoid

section Translation
open Filter AttachTransport
open scoped ContDiff

/-- Recenter inside a disk and interpolate linearly. At the endpoint
the radius can be any positive number fitting inside the old disk. -/
private theorem recenter (b : Framing M i j) (z : V j) (r : ℝ) (hr : 0 < r)
    (fit : ‖z‖ + r ≤ 1) :
    ∃ c : unitInterval → Framing M i j, Isotopy c ∧ c 0 = b ∧
      (∀ t, range (c t).a ⊆ range b.a) ∧
      ∀ p, ∃ w : Disk j, w.val = z + r • p.2.val ∧ (c 1).a p = b.a (p.1,w) := by
  let scale (t : ℝ) := 1 - t + t * r
  have pos (t : unitInterval) : 0 < scale t.val := by
    unfold scale
    rcases t.property.1.eq_or_lt with e|lt
    · simp [← e]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos lt hr)
  let diskMap (t : unitInterval) (w : Disk j) : Disk j :=
    ⟨t.val • z + scale t.val • w.val, by
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg t.property.1,abs_of_pos (pos t)]
      have hv := mul_le_of_le_one_right (pos t).le w.property
      unfold scale at *
      nlinarith [mul_le_mul_of_nonneg_left fit t.property.1]⟩
  let F (t : unitInterval) (p : Wall i j) : Wall i j := (p.1,diskMap t p.2)
  have smooth (t : unitInterval) (p : Wall i j) :
      matchesAt (wallPlots i j) (wallPlots i j) (F t) p := by
    intro n s g x _
    constructor
    · rintro ⟨U,o,m,G,hG,e⟩
      refine ⟨U,o,m,fun y => ((G y).1,t.val • z + scale t.val • (G y).2),
        hG.fst.prodMk (contDiffOn_const.add ((contDiffOn_const (c := scale t.val)).smul hG.snd)),?_⟩
      filter_upwards [e] with y hy
      rw [hy]
      rfl
    · rintro ⟨U,o,m,G,hG,e⟩
      refine ⟨U,o,m,fun y => ((G y).1,(scale t.val)⁻¹ • ((G y).2 - t.val • z)),
        hG.fst.prodMk ((contDiffOn_const (c := (scale t.val)⁻¹)).smul (hG.snd.sub (contDiffOn_const (c := t.val • z)))),?_⟩
      filter_upwards [e] with y hy
      rw [hy]
      simp only [Function.comp_apply,F,diskMap,add_sub_cancel_left,inv_smul_smul₀ (pos t).ne']
  have emb (t) : IsEmbedding (F t) := by
    have hc : Continuous (F t) := by unfold F diskMap; fun_prop
    apply (hc.isClosedEmbedding _).isEmbedding
    intro x y e
    have eq : t.val • z + scale t.val • x.2.val = t.val • z + scale t.val • y.2.val :=
      congrArg (fun p : Wall i j => p.2.val) e
    exact Prod.ext (show (F t x).1 = (F t y).1 from congrArg Prod.fst e)
      (Subtype.ext (smul_right_injective _ (pos t).ne' (add_left_cancel eq)))
  let c : unitInterval → Framing M i j := fun t =>
    ⟨b.dim,b.a ∘ F t,b.emb.comp (emb t),fun p n s g x e =>
      (smooth t p n s g x e).trans (b.smooth _ n s (F t ∘ g) x rfl)⟩
  refine ⟨c,?_,?_,fun t => range_comp_subset_range (F t) b.a,fun p => ⟨diskMap 1 p.2,?_,rfl⟩⟩
  · rintro n s g x ⟨U,o,m,G,hG,e⟩
    apply (b.smooth _ n s (fun y => F (g y).1 (g y).2) x rfl).mp
    have sc : ContDiffOn ℝ ∞ (fun y => scale (G y).1) U :=
      (contDiffOn_const.sub hG.fst).add (hG.fst.mul contDiffOn_const)
    refine ⟨U,o,m,fun y => ((G y).2.1,(G y).1 • z + scale (G y).1 • (G y).2.2),
      hG.snd.fst.prodMk ((hG.fst.smul contDiffOn_const).add (sc.smul hG.snd.snd)),?_⟩
    filter_upwards [e] with y hy
    rw [hy]
    rfl
  · have ext : ∀ a a' : Framing M i j, a.a = a'.a → a = a' := by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
      cases e
      rfl
    apply ext
    funext p
    exact congrArg b.a (show F 0 p = p from Prod.ext rfl (Subtype.ext (by simp [F,diskMap,scale])))
  · simp [diskMap,scale]

end Translation

theorem offsetAvoid (S : Set (Framing M q k)) (hs : S.Finite) (b : Framing M i j)
    (h : q ≤ j) :
    ∃ c : unitInterval → Framing M i j, AttachTransport.Isotopy c ∧ c 0 = b ∧
      (∀ t, range (c t).a ⊆ range b.a) ∧
      ∀ a ∈ S, Disjoint (attaching (c 1)) (attaching a) := by
  obtain ⟨z,hz,hgood⟩ := chooseOffset S hs b h
  obtain ⟨c,iso,hc,sub,final⟩ :=
    recenter b z.val _ (sub_pos.mpr hz) (add_sub_cancel _ _).le
  refine ⟨c,iso,hc,sub,fun a ha => disjoint_left.mpr ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨w,hw,eq⟩ := final p
  have e : w = z := Subtype.ext (by rw [hw,show p.2.val = 0 from hp,smul_zero,add_zero])
  rw [eq,e]
  exact hgood a ha p.1

/-- Move a later wall below any single handle of greater or equal index,
preserving the incoming marking. -/
theorem moveBelow {C : Cobordism A B} {a : Framing M k q}
    (R : Replacement a B) (b : Framing B i j) (le : i ≤ k) :
    ∃ (v : Framing B i j) (w : Framing M i j),
      Moves C b v ∧ Disjoint (range a.a) (range w.a) ∧
        ∀ z, exterior R (w.a z) (v.a z) := by
  have h : q ≤ j := by have := a.dim; have := b.dim; omega
  obtain ⟨c,iso,hc,_,dis⟩ := offsetAvoid {exchanged R} (finite_singleton _) b h
  have first := pathMoves C iso
  rw [hc] at first
  have away : Disjoint (attaching (c 1)) (beltSphere R) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨p,hp,rfl⟩
    exact disjoint_left.mp (dis _ (mem_singleton _)) hx ⟨p,hp.1,rfl⟩
  obtain ⟨v,w,m,r,t⟩ := clearAndPull (C := C) R (c 1) away
  exact ⟨v,w,first.trans m,r,t⟩

def Separated (S : Set (Framing M i j)) : Prop :=
  S.Pairwise fun a b => Disjoint (range a.a) (range b.a)

/-- The abstract exterior of a batch is exactly the complement of a
finite set of pairwise disjoint closed walls on the first level. -/
theorem Batch.walls {C : Cobordism A B} {n f} (p : Batch k q C n f) :
    ∃ S : Set (Framing A k q), S.Finite ∧ Separated S ∧
      ∀ x, (¬ ∃ y, f x y) ↔ ∃ a ∈ S, x ∈ range a.a := by
  induction p with
  | @single A B C a T =>
    refine ⟨{a},finite_singleton _,?_,?_⟩
    · intro b hb c hc ne
      exact (ne ((mem_singleton_iff.mp hb).trans (mem_singleton_iff.mp hc).symm)).elim
    obtain ⟨R,hR⟩ := JointTopology.Surgery.reverseReplacement T.step.endMap
    intro x
    have e := exterior_range R x
    rw [exterior_reverse hR,hR.1] at e
    simp [e]
  | @join A M B L R C n m f g cut l r apart il ir =>
    obtain ⟨S,fs,ds,es⟩ := il
    obtain ⟨T,ft,dt,et⟩ := ir
    have lifts (b : T) : ∃ a : Framing A k q, ∀ z, f (a.a z) (b.val.a z) := by
      apply l.pull
      intro z
      exact (apart _).resolve_right ((et _).mpr ⟨b.val,b.property,mem_range_self z⟩)
    choose F hF using lifts
    obtain ⟨rev⟩ := l.reverse
    have across {a} (ha : a ∈ S) (b : T) : Disjoint (range a.a) (range (F b).a) := by
      apply disjoint_left.mpr
      rintro _ hx ⟨z,rfl⟩
      exact (es _).mpr ⟨_,ha,hx⟩ ⟨_,hF b z⟩
    let := ft.fintype
    refine ⟨S ∪ range F,fs.union (finite_range _),?_,?_⟩
    · intro a ha b hb ne
      rcases ha with ha|⟨u,rfl⟩ <;> rcases hb with hb|⟨v,rfl⟩
      · exact ds ha hb ne
      · exact across ha v
      · exact (across hb u).symm
      · apply disjoint_left.mpr
        rintro _ ⟨z,rfl⟩ ⟨w,e⟩
        have neq : u.val ≠ v.val := fun h => ne (congrArg F (Subtype.ext h))
        have t := hF v w
        rw [e] at t
        exact disjoint_left.mp (dt u.property v.property neq) (mem_range_self z)
          ⟨w,rev.unique t (hF u z)⟩
    intro x
    constructor
    · intro hn
      by_cases hx : ∃ y, f x y
      · obtain ⟨y,hy⟩ := hx
        have hg : ¬ ∃ z, g y z := fun ⟨z,hz⟩ => hn ⟨z,y,hy,hz⟩
        obtain ⟨b,hb,w,rfl⟩ := (et _).mp hg
        exact ⟨_,Or.inr (mem_range_self (⟨b,hb⟩ : T)),w,l.unique (hF ⟨b,hb⟩ w) hy⟩
      obtain ⟨a,ha,hx⟩ := (es _).mp hx
      exact ⟨_,Or.inl ha,hx⟩
    · rintro ⟨a,ha,hx⟩ ⟨z,y,hy,hz⟩
      rcases ha with ha|⟨b,rfl⟩
      · exact (es x).mpr ⟨_,ha,hx⟩ ⟨_,hy⟩
      obtain ⟨w,rfl⟩ := hx
      exact (et y).mpr ⟨_,b.property,w,rev.unique (hF b w) hy⟩ ⟨_,hz⟩

section ChangeLevel

private def pushReplacement {N : Closed.{u} d} {a : Framing A k q} (R : Replacement a B)
    (e : B.X ≃ₜ N.X) (he : IsDiffeomorphism B.smooth N.smooth e) : Replacement a N where
  keep := e ∘ R.keep
  insert := e ∘ R.insert
  kept := e.isEmbedding.comp R.kept
  inserted := e.isEmbedding.comp R.inserted
  keepSmooth x n s g t h := (R.keepSmooth x n s g t h).trans
    (DGlue.diffeoPlots he (R.keep ∘ g) t)
  insertSmooth x n s g t h := (R.insertSmooth x n s g t h).trans
    (DGlue.diffeoPlots he (R.insert ∘ g) t)
  meet x y := e.injective.eq_iff.trans (R.meet x y)
  quotientMap := by
    rw [show Sum.elim (e ∘ R.keep) (e ∘ R.insert) = e ∘ Sum.elim R.keep R.insert by
      funext x; cases x <;> rfl]
    exact e.isQuotientMap.comp R.quotientMap
  width := R.width
  pos := R.pos
  seam := e ∘ R.seam
  product := ⟨e.isOpenEmbedding.comp R.product.1,fun x n s g t h =>
    (R.product.2 x n s g t h).trans (DGlue.diffeoPlots he (R.seam ∘ g) t)⟩
  center p h := congrArg e (R.center p h)
  sides p := by
    simp only [Function.comp_apply,range_comp,e.injective.mem_set_image]
    exact R.sides p

private theorem traceMotion {a : Framing A k q} {C : Cobordism A B}
    (T : Trace a C) {H : unitInterval × B.X → B.X} (h : IsAmbientIsotopy B.smooth H) :
    ∃ U : Trace a C, ∀ x y, exterior U.step.endMap x (H (1,y)) ↔
      exterior T.step.endMap x y := by
  obtain ⟨hf,g₀,hg₀,ll,rr⟩ := h.2.1 1
  let e : B.X ≃ₜ B.X := ⟨⟨fun x => H (1,x),g₀,ll,rr⟩,
    continuous_iff_continuousAt.mpr fun x => (hf x).1,
    continuous_iff_continuousAt.mpr fun x => (hg₀ x).1⟩
  have he : IsDiffeomorphism B.smooth B.smooth e := h.2.1 1
  let R := pushReplacement T.step.endMap e he
  obtain ⟨g,hg,⟨_,_,sub,fix⟩,top⟩ := liftEnd C h
  obtain ⟨P,old,block,_⟩ := JointTopology.Surgery.moveAttachment (Z := C.W)
    T.step.glue g (fun _ _ _ f t _ => DGlue.diffeoPlots hg f t)
  have l (x) : C.outgoing.map (R.keep x) = P.old (T.top.map x.val) := by
    rw [old,Function.comp_apply,← T.step.oldEnd]
    exact (top _).symm
  have r (x) : C.outgoing.map (R.insert x) = P.block (free x) := by
    rw [block,Function.comp_apply,← T.step.newEnd]
    exact (top _).symm
  have bot (x) : P.old (T.parametrization (x,0)) = C.incoming.map x := by
    rw [old,Function.comp_apply,T.bottom]
    exact fix (sub (mem_range_self x))
  refine ⟨⟨T.collars,T.cylinder,T.parametrization,T.product,T.top,T.level,⟨P,R,l,r⟩,bot⟩,?_⟩
  intro x y
  change exterior (pushReplacement T.step.endMap e he) x (e y) ↔ _
  simp only [exterior,pushReplacement,Function.comp_apply,range_comp,e.injective.mem_set_image,
    e.injective.eq_iff]

/-- Lift the level isotopy on the last trace. All earlier cuts and the
actual outer markings stay fixed. -/
theorem Batch.motion {C : Cobordism A B} {n f} (p : Batch k q C n f)
    {H : unitInterval × B.X → B.X} (h : IsAmbientIsotopy B.smooth H) :
    ∃ g, Nonempty (Batch k q C n g) ∧ ∀ x y, g x (H (1,y)) ↔ f x y := by
  induction p with
  | single T =>
    obtain ⟨U,e⟩ := traceMotion T h
    exact ⟨_,⟨.single U⟩,e⟩
  | join cut l _ apart _ ih =>
    obtain ⟨g,⟨r⟩,e⟩ := ih h
    refine ⟨_,⟨.join cut l r (fun y => (apart y).imp_right ?_)⟩,?_⟩
    · exact fun ⟨z,hz⟩ => ⟨_,(e _ _).mpr hz⟩
    · intro x y
      exact exists_congr fun z => and_congr_right fun _ => e z y

end ChangeLevel

/-- A compactness bound gives one sufficiently small radius over the
whole shifted core, including the case of an empty forbidden set. -/
theorem fitWall (b : Framing M i j) {U : Set M.X} (ho : IsOpen U)
    (z : Disk j) (hz : ‖z.val‖ < 1) (good : ∀ v, b.a (v,z) ∈ U) :
    ∃ c : unitInterval → Framing M i j, AttachTransport.Isotopy c ∧ c 0 = b ∧
      (∀ t, range (c t).a ⊆ range b.a) ∧ range (c 1).a ⊆ U := by
  have comp := (ho.isClosed_compl.preimage b.emb.continuous).isCompact
  obtain ⟨r,hr,bound⟩ := comp.exists_forall_le'
    (f := fun p => ‖p.2.val - z.val‖) (by fun_prop)
    (fun p hp => norm_pos_iff.mpr fun e => hp (by
      have eq : p.2 = z := Subtype.ext (sub_eq_zero.mp e)
      exact (show p = (p.1,z) from Prod.ext rfl eq).symm ▸ good p.1))
  obtain ⟨s,hs,lt⟩ := exists_between (lt_min hr (sub_pos.mpr hz))
  obtain ⟨c,iso,start,sub,last⟩ := recenter b z.val s hs (by linarith [(lt_min_iff.mp lt).2])
  refine ⟨c,iso,start,sub,?_⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨w,hw,e⟩ := last p
  rw [e]
  by_contra bad
  have h : r ≤ ‖w.val - z.val‖ := bound (p.1,w) bad
  rw [hw,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at h
  exact (lt_min_iff.mp lt).1.not_ge (h.trans (mul_le_of_le_one_right hs.le p.2.property))

/-- Move the remaining walls one at a time. K records the already
positioned footprints, which each subsequent motion fixes pointwise. -/
private theorem placeWalls {C : Cobordism A M} {n : ℕ} (S : Set (Framing M q k))
    (fs : S.Finite) (ds : Separated S) {U : Set M.X} (ho : IsOpen U)
    (good : ∀ a ∈ S, ∃ z : Disk k, ‖z.val‖ < 1 ∧ ∀ v, a.a (v,z) ∈ U)
    {K : Set M.X} (cl : IsClosed K) (inside : K ⊆ U)
    (sep : ∀ a ∈ S, Disjoint (range a.a) K)
    {f} (p : Batch k q C n f)
    (cover : ∀ y, (¬ ∃ x, f x y) → y ∈ K ∨ ∃ a ∈ S, y ∈ range a.a) :
    ∃ g, Nonempty (Batch k q C n g) ∧ ∀ y, (¬ ∃ x, g x y) → y ∈ U := by
  let := M.smooth.topologicalManifold.hausdorff
  induction S,fs using Set.Finite.induction_on generalizing K f with
  | empty =>
    refine ⟨_,⟨p⟩,fun y hy => inside ((cover y hy).resolve_right ?_)⟩
    simp
  | @insert a S ha fs ih =>
    have da (b) (hb : b ∈ S) : Disjoint (range a.a) (range b.a) :=
      ds (mem_insert _ _) (mem_insert_of_mem _ hb) (fun e => ha (e.symm ▸ hb))
    obtain ⟨z,hz,hg⟩ := good a (mem_insert _ _)
    obtain ⟨c,iso,start,sub,last⟩ := fitWall a ho z hz hg
    let W := K ∪ ⋃ b ∈ S, range b.a
    have closed : IsClosed W := cl.union (fs.isClosed_biUnion fun b _ =>
      (isCompact_range b.emb.continuous).isClosed)
    have away : range a.a ⊆ Wᶜ := by
      intro y hy h
      rcases h with h|h
      · exact disjoint_left.mp (sep a (mem_insert _ _)) hy h
      obtain ⟨b,hb,hy'⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (da b hb) hy hy'
    obtain ⟨H,L,hH,_,hl,fix,track⟩ := JointTopology.Surgery.extendAttachment c iso Wᶜ
      closed.isOpen_compl (fun t w => away (sub t (mem_range_self w)))
    rw [start] at track
    have keep (y) (hy : y ∈ W) : H (1,y) = y := fix 1 y (fun e => hl e hy)
    obtain ⟨g,⟨b⟩,eq⟩ := p.motion hH
    refine ih (fun _ hm _ hn => ds (mem_insert_of_mem _ hm) (mem_insert_of_mem _ hn))
      (fun w hw => good w (mem_insert_of_mem _ hw))
      (cl.union (isCompact_range (c 1).emb.continuous).isClosed)
      (union_subset inside last) ?_ b ?_
    · intro w hw
      exact disjoint_union_right.mpr ⟨sep w (mem_insert_of_mem _ hw),
        (da w hw).symm.mono_right (sub 1)⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (hH.2.1 1).2.choose_spec.2.2.surjective y
    dsimp only
    rcases cover x (fun ⟨u,hu⟩ => hy ⟨u,(eq u x).mpr hu⟩) with hx|⟨w,hw,hx⟩
    · rw [keep _ (Or.inl hx)]
      exact Or.inl (Or.inl hx)
    rcases mem_insert_iff.mp hw with rfl|hw
    · obtain ⟨v,rfl⟩ := hx
      exact Or.inl (Or.inr ⟨v,(track 1 v).symm⟩)
    rw [keep _ (Or.inr (mem_iUnion₂.mpr ⟨w,hw,hx⟩))]
    exact Or.inr ⟨w,hw,hx⟩

theorem Batch.place {C : Cobordism A M} {n f} (p : Batch k q C n f)
    {S : Set (Framing M q k)} (fs : S.Finite) (ds : Separated S)
    (cover : ∀ y, (¬ ∃ x, f x y) ↔ ∃ a ∈ S, y ∈ range a.a)
    {U : Set M.X} (ho : IsOpen U)
    (good : ∀ a ∈ S, ∃ z : Disk k, ‖z.val‖ < 1 ∧ ∀ v, a.a (v,z) ∈ U) :
    ∃ g, Nonempty (Batch k q C n g) ∧ ∀ y, (¬ ∃ x, g x y) → y ∈ U :=
  placeWalls S fs ds ho good isClosed_empty (empty_subset _) (by simp) p
    (fun y hy => Or.inr ((cover y).mp hy))

/-- Moving the upper group off the lower belt cores and then contracting
the lower free faces clears the entire interface. The two cobordisms
and both of their marked ends are unchanged. -/
theorem Batch.separate {L : Cobordism A M} {R : Cobordism M B} {n m f g}
    (p : Batch k q L n f) (r : Batch i j R m g) (le : q ≤ j) :
    ∃ f' g', Nonempty (Batch k q L n f') ∧ Nonempty (Batch i j R m g') ∧
      ∀ y, (∃ x, f' x y) ∨ ∃ z, g' y z := by
  let := M.smooth.topologicalManifold.hausdorff
  obtain ⟨lp⟩ := p.reverse
  obtain ⟨rp⟩ := r.reverse
  obtain ⟨S,fs,ds,es⟩ := lp.walls
  obtain ⟨T,ft,dt,et⟩ := r.walls
  have op : IsOpen (⋃ a ∈ S, attaching a)ᶜ := by
    rw [isOpen_compl_iff]
    apply fs.isClosed_biUnion
    intro a _
    have cl : IsClosed (attachingSphere q k) :=
      isClosed_eq (f := fun p : Wall q k => p.2.val) (by fun_prop) continuous_const
    exact (cl.isCompact.image a.emb.continuous).isClosed
  have good (b) (_ : b ∈ T) : ∃ z : Disk j, ‖z.val‖ < 1 ∧
      ∀ v, b.a (v,z) ∈ (⋃ a ∈ S, attaching a)ᶜ := by
    obtain ⟨z,hz,avoid⟩ := chooseOffset S fs b le
    refine ⟨z,hz,fun v h => ?_⟩
    obtain ⟨a,ha,hv⟩ := mem_iUnion₂.mp h
    exact avoid a ha v hv
  obtain ⟨g',⟨r'⟩,avoid⟩ := rp.place ft dt et op good
  obtain ⟨u⟩ := r'.reverse
  obtain ⟨V,fv,_,ev⟩ := u.walls
  have openExt : IsOpen {y | ∃ z, g' z y} := by
    have e : {y | ∃ z, g' z y} = (⋃ b ∈ V, range b.a)ᶜ := by
      ext y
      simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion,exists_prop,← ev y,not_not]
    rw [e]
    exact (fv.isClosed_biUnion fun b _ => (isCompact_range b.emb.continuous).isClosed).isOpen_compl
  have fit (a) (ha : a ∈ S) : ∃ z : Disk k, ‖z.val‖ < 1 ∧
      ∀ v, a.a (v,z) ∈ {y | ∃ z, g' z y} := by
    refine ⟨⟨0,by simp⟩,by simp,fun v => ?_⟩
    apply Classical.byContradiction
    exact fun hn => avoid _ hn (mem_iUnion₂.mpr ⟨a,ha,_,rfl,rfl⟩)
  obtain ⟨f',b,out⟩ := p.place fs ds es openExt fit
  exact ⟨_,_,b,⟨u⟩,fun y => or_iff_not_imp_left.mpr (out y)⟩

theorem Batch.combine {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
    {n m f g} (p : Batch k q L n f) (r : Batch k q R m g) (cut : Cut L R C) :
    ∃ h, Nonempty (Batch k q C (n+m) h) := by
  obtain ⟨_,_,⟨l⟩,⟨s⟩,apart⟩ := p.separate r le_rfl
  exact ⟨_,⟨.join cut l s apart⟩⟩

open private endsRange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange
section Regroup
open C3_1 JointTopology.Surgery.TraceCharts.Prepared Filter SmoothManifolds
open scoped Topology

private theorem compactEmbedding {X Y : Body.{u} (d+1)} {f : X.X → Y.X}
    (cx : CompactSpace X.X) (hf : Param X.smooth Y.smooth f) : IsEmbedding f := by
  let := Y.smooth.topologicalManifold.hausdorff
  exact ((continuous_iff_continuousAt.mpr fun x => (hf.sm x).1).isClosedEmbedding hf.inj).isEmbedding

private theorem smoothEmb {X Y : Body.{u} (d+1)} {f : X.X → Y.X}
    (cx : CompactSpace X.X) (hf : Param X.smooth Y.smooth f) :
    IsSmoothEmbedding X.smooth Y.smooth f :=
  ⟨hf.sm,hf.inj,hf.imm,(compactEmbedding (X := X) (Y := Y) cx hf).toHomeomorph,fun _ => rfl⟩

private def inducedPlots (W : Body.{u} (d+1)) (S : Set W.X) : Plots S :=
  fun s g x => charts W.smooth s (Subtype.val ∘ g) x

private theorem regionChart (W : Body.{u} (d+1)) (S : Set W.X)
    (B : Set S) (U : Set W.X) (ho : IsOpen U) (sub : U ⊆ S)
    (mark : ∀ z : S, z.val ∈ U → (z ∈ B ↔ z.val ∈ boundary W.smooth))
    (R : Plots S) (agree : ∀ {m} {s : Set (ModelData.Euclidean m)} (f : s → S) (x : s),
      (f x).val ∈ U → (R s f x ↔ inducedPlots W S s f x))
    (x : S) (hx : x.val ∈ U) : MarkedAt (d+1) R B x := by
  let V : Set S := Subtype.val ⁻¹' U
  have o : IsOpen V := ho.preimage continuous_subtype_val
  have im : (Subtype.val : S → W.X) '' V = U := by
    ext z
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ (show y.val ∈ U from hy),fun h => ⟨⟨z,sub h⟩,h,rfl⟩⟩
  have emb : IsOpenEmbedding (V.domRestrict (Subtype.val : S → W.X)) :=
    ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,by rw [range_domRestrict,im]; exact ho⟩
  let : Nonempty S := ⟨x⟩
  let e : OpenPartialHomeomorph (↥S) W.X :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      (Subtype.val_injective.injOn.toPartialEquiv Subtype.val V)
      continuous_subtype_val.continuousOn emb.isOpenMap o
  obtain ⟨c,hc,tests,bd,_⟩ := DGlue.standard W.smooth x.val
  refine ⟨e.trans c,⟨hx,hc⟩,?_,?_⟩
  · intro m s g t ht
    refine (agree g t ht.1).trans ?_
    exact (tests s (Subtype.val ∘ g) t ht.2).trans
      (and_congr_left' IsInducing.subtypeVal.continuousAt_iff.symm)
  · intro y hy
    exact (mark y hy.1).trans (bd y.val hy.2)

private theorem subregionChart {W R : Body.{u} (d+1)} (S : Set W.X) (B : Set S)
    (r : R.X → S) (er : IsEmbedding r)
    (pr : Param R.smooth W.smooth (Subtype.val ∘ r))
    (V : Set R.X) (op : IsOpen (r '' V))
    (mark : ∀ y ∈ V, r y ∈ B ↔ y ∈ boundary R.smooth)
    (x : R.X) (hx : x ∈ V) : MarkedAt (d+1) (inducedPlots W S) B (r x) := by
  let P : Reorder.Piece R S := ⟨r,er,V,op⟩
  apply Reorder.Piece.marked (P := P) (R := inducedPlots W S) mark _ _ _ hx
  · exact fun h => IsInducing.subtypeVal.continuousAt_iff.mpr h.1
  · intro m s g h t a e
    exact (DGlue.chartsCongr W.smooth (e.fun_comp Subtype.val)).mp a
  · intro m s g t _
    exact paramPlots pr (IsEmbedding.subtypeVal.comp er) g t


variable {N : Closed.{u} d} {L : Cobordism A M} {R : Cobordism M N}
  {Z : Cobordism N B} {Y : Cobordism M B} {C : Cobordism A B}

theorem Cut.cases (c : Cut L Y C) (x : C.W.X) : x ∈ range c.i ∨ x ∈ range c.j :=
  show x ∈ range c.i ∪ range c.j by rw [c.cover]; trivial

theorem Cut.link (c : Cut L Y C) (y : M.X) :
    c.i (L.outgoing.map y) = c.j (Y.incoming.map y) :=
  (c.meet _ _).mpr ⟨y,rfl,rfl⟩

private theorem avoidEnd (c : Cut L Y C) (r : Cut R Z Y)
    (x : L.W.X) (y : Z.W.X) : c.i x ≠ c.j (r.j y) := by
  intro e
  obtain ⟨v,_,hv⟩ := (c.meet _ _).mp e
  have he : r.i (R.incoming.map v) = r.j y := (congrFun r.base v).trans hv
  obtain ⟨w,hw,_⟩ := (r.meet _ _).mp he
  exact disjoint_left.mp (sepMaps R) (mem_range_self v) ⟨w,hw⟩

private theorem firstMeet (c : Cut L Y C) (r : Cut R Z Y) (x : L.W.X) (z : R.W.X) :
    c.i x = c.j (r.i z) ↔ ∃ y, L.outgoing.map y = x ∧ R.incoming.map y = z := by
  rw [c.meet]
  apply exists_congr
  intro y
  rw [← show r.i (R.incoming.map y) = Y.incoming.map y from congrFun r.base y,
    r.left.2.1.eq_iff]

private theorem regionOpen (c : Cut L Y C) (r : Cut R Z Y) :
    (range (c.j ∘ r.j))ᶜ ⊆ range c.i ∪ range (c.j ∘ r.i) := by
  intro x hx
  rcases c.cases x with h|⟨y,rfl⟩
  · exact Or.inl h
  rcases r.cases y with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact Or.inr ⟨z,rfl⟩
  · exact (hx ⟨z,rfl⟩).elim


/-- Reassociate two nested cuts on the original smooth cobordism.
On the first seam use the ambient atlas, and near the new face use
the second piece's atlas. The embedding plot tests agree on overlaps. -/
theorem Cut.regroup (c : Cut L Y C) (r : Cut R Z Y) :
    ∃ D : Cobordism A N, Nonempty (Cut L R D) ∧ Nonempty (Cut D Z C) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := C.W.smooth.topologicalManifold.secondCountable
  let := L.compact
  let := R.compact
  let := Z.compact
  let S := range c.i ∪ range (c.j ∘ r.i)
  let l : L.W.X → S := fun x => ⟨c.i x,Or.inl (mem_range_self x)⟩
  let t : R.W.X → S := fun y => ⟨c.j (r.i y),Or.inr ⟨y,rfl⟩⟩
  let z := c.j ∘ r.j
  let I := l ∘ L.incoming.map
  let O := t ∘ R.outgoing.map
  let D := range I ∪ range O
  have pl := paramEmb c.left
  have pt := (paramEmb r.left).comp (paramEmb c.right)
  have pz := (paramEmb r.right).comp (paramEmb c.right)
  have el := compactEmbedding (X := L.W) (Y := C.W) L.compact pl
  have et := compactEmbedding (X := R.W) (Y := C.W) R.compact pt
  have ez := compactEmbedding (X := Z.W) (Y := C.W) Z.compact pz
  have ct : Continuous t := et.continuous.subtype_mk _
  have eT : IsEmbedding t := IsEmbedding.of_comp ct continuous_subtype_val
    (show IsEmbedding (Subtype.val ∘ t) from et)
  have meet (x y) : l x = t y ↔ ∃ a, L.outgoing.map a = x ∧ R.incoming.map a = y :=
    Subtype.ext_iff.trans (firstMeet c r x y)
  have out (y) : (O y).val = z (Z.incoming.map y) := congrArg c.j (r.link y)
  have sep (x y) : I x ≠ O y := fun e =>
    avoidEnd c r _ _ ((congrArg Subtype.val e).trans (out y))
  have cover : range l ∪ range t = univ := by
    apply eq_univ_of_forall
    intro x
    rcases x.property with ⟨y,hy⟩|⟨y,hy⟩
    · exact Or.inl ⟨y,Subtype.ext hy⟩
    · exact Or.inr ⟨y,Subtype.ext hy⟩
  have cl : Continuous l := el.continuous.subtype_mk _
  have cs : CompactSpace S := isCompact_iff_compactSpace.mp
    ((isCompact_range el.continuous).union (isCompact_range et.continuous))
  have ambientMark (x : S) (hx : x.val ∈ (range z)ᶜ) :
      x ∈ D ↔ x.val ∈ boundary C.W.smooth := by
    rw [endsRange]
    constructor
    · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
      · exact Or.inl ⟨y,(congrFun c.base y).symm⟩
      · exact (hx ⟨_,(out y).symm⟩).elim
    rintro (⟨y,hy⟩|⟨y,hy⟩)
    · exact Or.inl ⟨y,Subtype.ext ((congrFun c.base y).trans hy)⟩
    · exact (hx ⟨Z.outgoing.map y,(congrArg c.j (congrFun r.top y)).trans
        ((congrFun c.top y).trans hy)⟩).elim
  let V : Set R.W.X := (range R.incoming.map)ᶜ
  have ot : IsOpen (t '' V) := by
    have eq : t '' V = (range l)ᶜ := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩ ⟨w,hw⟩
        obtain ⟨a,_,ha⟩ := (meet w y).mp hw
        exact hy ⟨a,ha⟩
      intro hx
      obtain ⟨y,rfl⟩ := (show x ∈ range l ∨ x ∈ range t from
        show x ∈ range l ∪ range t by rw [cover]; trivial).resolve_left hx
      refine ⟨y,?_,rfl⟩
      rintro ⟨a,rfl⟩
      exact hx ⟨_,(meet _ _).mpr ⟨a,rfl,rfl⟩⟩
    rw [eq]
    exact (isCompact_range cl).isClosed.isOpen_compl
  have rightMark (y) (hy : y ∈ V) : t y ∈ D ↔ y ∈ boundary R.W.smooth := by
    rw [endsRange]
    constructor
    · rintro (⟨x,hx⟩|⟨x,hx⟩)
      · obtain ⟨a,_,ha⟩ := (meet _ y).mp hx
        exact Or.inl ⟨a,ha⟩
      · exact Or.inr ⟨x,eT.injective hx⟩
    rintro (h|⟨x,rfl⟩)
    · exact (hy h).elim
    exact Or.inr ⟨x,rfl⟩
  have test : TestedCover (d+1) (inducedPlots C.W S) D := by
    intro x
    by_cases h : x.val ∈ range z
    · obtain ⟨y,hy⟩ := (show x ∈ range l ∨ x ∈ range t from
        show x ∈ range l ∪ range t by rw [cover]; trivial).resolve_left (by
          rintro ⟨w,rfl⟩
          obtain ⟨u,hu⟩ := h
          exact avoidEnd c r _ _ hu.symm)
      subst x
      apply subregionChart (W := C.W) (R := R.W) S D t eT pt V ot rightMark
      rintro ⟨v,hv⟩
      obtain ⟨u,hu⟩ := h
      exact avoidEnd c r (L.outgoing.map v) u
        ((congrArg Subtype.val ((meet _ _).mpr ⟨v,rfl,hv⟩)).trans hu.symm)
    exact regionChart C.W S D _ (isCompact_range ez.continuous).isClosed.isOpen_compl
      (regionOpen c r) ambientMark _ (fun _ _ _ => Iff.rfl) x h
  obtain ⟨T,bd,plots⟩ := test.build
  let W : Body.{u} (d+1) := ⟨S,.halfSpace,T⟩
  have m : ∀ x : S, matchesAt (charts T) (charts C.W.smooth) Subtype.val x :=
    fun _ _ s g x _ => plots s g x
  have emb := DGlue.embeddingOfMatches IsEmbedding.subtypeVal
    (DGlue.smoothOfMatches continuous_subtype_val m) m
  have il : Param L.W.smooth T l := (paramEmb emb).lift pl cl
  have it : Param R.W.smooth T t := (paramEmb emb).lift pt ct
  obtain ⟨F,G,hF,hG,dis,all⟩ := makeEnds (A := A) (B := N) W I O
    ((faceParam L.incoming).comp il) ((faceParam R.outgoing).comp it) sep bd
  let P : Cobordism A N := ⟨W,cs,F,G,dis,all⟩
  refine ⟨P,⟨⟨l,t,smoothEmb (X := L.W) (Y := W) L.compact il,
    smoothEmb (X := R.W) (Y := W) R.compact it,hF.symm,hG.symm,meet,cover⟩⟩,
    ⟨⟨Subtype.val,z,emb,smoothEmb (X := Z.W) (Y := C.W) Z.compact pz,?_,?_,?_,?_⟩⟩⟩
  · change Subtype.val ∘ F.map = _
    rw [hF]
    exact c.base
  · funext y
    exact (congrArg c.j (congrFun r.top y)).trans (congrFun c.top y)
  · intro x y
    change (x : S).val = z y ↔ ∃ w, G.map w = x ∧ _
    rw [hG]
    constructor
    · intro e
      rcases (show x ∈ range l ∪ range t by rw [cover]; trivial) with ⟨w,rfl⟩|⟨w,rfl⟩
      · exact (avoidEnd c r _ _ e).elim
      obtain ⟨v,hv,hy⟩ := (r.meet _ _).mp (c.right.2.1 e)
      exact ⟨v,congrArg t hv,hy⟩
    rintro ⟨v,rfl,rfl⟩
    exact out v
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ range z
    · exact Or.inr hx
    exact Or.inl ⟨⟨x,regionOpen c r hx⟩,rfl⟩

end Regroup

variable {N : Closed.{u} d} {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}

theorem Cut.regroupRight {P : Cobordism A N} {Q : Cobordism N M}
    (c : Cut L R C) (r : Cut P Q L) :
    ∃ D : Cobordism N B, Nonempty (Cut Q R D) ∧ Nonempty (Cut P D C) := by
  obtain ⟨D,⟨a⟩,⟨b⟩⟩ := c.reverse.regroup r.reverse
  exact ⟨turn D,⟨a.reverse⟩,⟨b.reverse⟩⟩

def Two (C : Cobordism A B) (k q n i j m : ℕ) : Prop :=
  ∃ (M : Closed.{u} d) (L : Cobordism A M) (R : Cobordism M B), ∃ f g,
    Nonempty (Cut L R C) ∧ Nonempty (Batch k q L n f) ∧ Nonempty (Batch i j R m g)

theorem Two.reverse {n m} (p : Two C k q n i j m) : Two (turn C) j i m q k n := by
  obtain ⟨_,_,_,_,_,⟨c⟩,⟨b⟩,⟨r⟩⟩ := p
  exact ⟨_,_,_,_,_,⟨c.reverse⟩,r.reverse,b.reverse⟩

/-- Move a group past the last part of a split group, then past its
first part. Recombine the two equal-index parts in their new position. -/
theorem slideGroup {n f m} (p : Batch k q L n f)
    (single : ∀ {A B : Closed.{u} d} {C : Cobordism A B},
      Two C k q 1 i j m → Two C i j m k q 1)
    (c : Cut L R C) {g} (r : Batch i j R m g) : Two C i j m k q n := by
  induction p generalizing B with
  | single t => exact single ⟨_,_,_,_,_,⟨c⟩,⟨.single t⟩,⟨r⟩⟩
  | join cut _ _ _ il ir =>
    obtain ⟨_,⟨a⟩,⟨b⟩⟩ := c.regroupRight cut
    obtain ⟨_,_,_,_,_,⟨e⟩,⟨s⟩,⟨t⟩⟩ := ir a r
    obtain ⟨_,⟨h⟩,⟨w⟩⟩ := b.regroup e
    obtain ⟨_,_,_,_,_,⟨v⟩,⟨u⟩,⟨l⟩⟩ := il h s
    obtain ⟨_,⟨a'⟩,⟨b'⟩⟩ := w.regroupRight v
    obtain ⟨_,z⟩ := l.combine t a'
    exact ⟨_,_,_,_,_,⟨b'⟩,⟨u⟩,z⟩

theorem Two.exchange {n m} (p : Two C k q n i j m)
    (pair : ∀ {A B : Closed.{u} d} {C : Cobordism A B},
      Two C k q 1 i j 1 → Two C i j 1 k q 1) :
    Two C i j m k q n := by
  obtain ⟨_,_,_,_,_,⟨c⟩,⟨b⟩,⟨r⟩⟩ := p
  refine slideGroup b ?_ c r
  intro A' B' C' h
  obtain ⟨_,_,_,_,_,⟨t⟩,⟨u⟩,⟨v⟩⟩ := h.reverse
  exact (slideGroup u (fun h' => (pair h'.reverse).reverse) t v).reverse

def PairExchange (d : ℕ) : Prop :=
  ∀ {A B : Closed.{u} d} {C : Cobordism A B} {k q i j : ℕ},
    i < k → Two C k q 1 i j 1 → Two C i j 1 k q 1

theorem localChanges (pair : PairExchange.{u} d) : LocalChanges.{u} d where
  combine := by
    intro A B C k n m xs p
    cases p with
    | @cons _ _ _ _ _ _ _ q _ _ _ c dim b tail =>
      cases tail with
      | @cons _ _ _ _ _ _ _ q' _ _ _ r dim' t last =>
        obtain ⟨_,⟨a⟩,⟨h⟩⟩ := c.regroup r
        obtain rfl : q = q' := by omega
        obtain ⟨_,⟨u⟩⟩ := b.combine t a
        exact .cons h dim u last
  exchange := by
    intro A B C k i n m xs le p
    cases p with
    | @cons _ _ _ _ _ _ _ q _ _ _ c dim b tail =>
      cases tail with
      | @cons _ _ _ _ _ _ _ j _ _ _ r dim' t last =>
        obtain ⟨D,⟨a⟩,⟨h⟩⟩ := c.regroup r
        have old : Two D k q n i j m := ⟨_,_,_,_,_,⟨a⟩,⟨b⟩,⟨t⟩⟩
        obtain ⟨_,_,_,_,_,⟨e⟩,⟨u⟩,⟨v⟩⟩ := old.exchange (fun p => pair le p)
        obtain ⟨_,⟨f⟩,⟨g⟩⟩ := h.regroupRight e
        exact .cons g dim' u (.cons f dim v last)

theorem Batch.positive {n f} (p : Batch k q C n f) : 0 < n := by
  induction p with
  | single => exact one_pos
  | join _ _ _ _ l _ => exact Nat.add_pos_left l _

theorem Batch.one {n f} (p : Batch k q C n f) (h : n = 1) :
    ∃ (a : Framing A k q) (T : Trace a C), f = exterior T.step.endMap := by
  cases p with
  | single T => exact ⟨_,T,rfl⟩
  | join _ l r _ =>
    have hl := l.positive
    have hr := r.positive
    omega

theorem exterior_domain {a : Framing A k q} (R : Replacement a B) (x : A.X) :
    (∃ y, exterior R x y) ↔ x ∉ range a.a := by
  obtain ⟨U,h⟩ := JointTopology.Surgery.reverseReplacement R
  have t := exterior_range U x
  rw [exterior_reverse h,h.1] at t
  exact t

/-- The only interchange still needed is for two single traces with
given disjoint feet in the lower level. -/
def DisjointExchange (d : ℕ) : Prop :=
  ∀ {A M B : Closed.{u} d} {L : Cobordism A M} {R : Cobordism M B}
    {C : Cobordism A B} {k q i j : ℕ} {a : Framing A k q} {b : Framing M i j}
    (t : Trace a L) (_u : Trace b R) (_c : Cut L R C) (w : Framing A i j),
    i < k → Disjoint (range a.a) (range w.a) →
    (∀ z, exterior t.step.endMap (w.a z) (b.a z)) → Two C i j 1 k q 1

theorem pairExchange (swap : DisjointExchange.{u} d) : PairExchange.{u} d := by
  rintro A B C k q i j lt ⟨M,L,R,f,g,⟨cut⟩,⟨l⟩,⟨r⟩⟩
  obtain ⟨a,_,_⟩ := l.one rfl
  obtain ⟨b,_,_⟩ := r.one rfl
  have h : q ≤ j := by have := a.dim; have := b.dim; omega
  obtain ⟨f',g',⟨l'⟩,⟨r'⟩,apart⟩ := l.separate r h
  obtain ⟨a',T,rfl⟩ := l'.one rfl
  obtain ⟨b',U,rfl⟩ := r'.one rfl
  obtain ⟨w,hw⟩ := exterior_pull T.step.endMap b' (fun z =>
    (apart _).resolve_right (fun e => (exterior_domain U.step.endMap _).mp e (mem_range_self z)))
  refine swap T U cut w lt (disjoint_right.mpr ?_) hw
  rintro _ ⟨z,rfl⟩
  exact (hw z).1

theorem existenceOfCutAndSwap
    (cut : ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} (D : Collared C)
      (ks : List ℕ), relativePresentation D ks → Nonempty (CutRun D))
    (swap : ∀ d, DisjointExchange.{u} d) : existenceType.{u} :=
  reduceExistence cut fun d => localChanges (pairExchange (swap d))

section Collars
open Filter C3_1
open scoped ContDiff Topology

private theorem shiftInterval {w h : ℝ} (hp : 0 < h) (hw : h < w) :
    ∃ (a : ℝ) (F : Ico (0:ℝ) w → Ico (0:ℝ) w), 0 < a ∧ a < h ∧
      Function.Injective F ∧ Continuous F ∧
      (∀ t, (F t).val = a ↔ t.val = 0) ∧ (∀ t, h ≤ t.val → F t = t) ∧
      (∀ t, t ∈ range F ↔ a ≤ t.val) ∧
      ∀ t, matchesAt (ambient Subtype.val) (ambient Subtype.val) F t := by
  obtain ⟨g,j,hg,hj,H⟩ := JointTopology.Surgery.intervalCompress (-2) (-1) 0 h 1 2 1
    (by norm_num) (by norm_num) hp one_pos (by norm_num) one_pos
  obtain ⟨mg,mj,_,_,li,ri,fix,small⟩ := H 0
  have zero : g (0,0) < 0 := by
    simpa using small 0 (by norm_num) (by norm_num) le_rfl
  have pos : 0 < j (0,0) := mg.lt_iff_lt.mp (by simpa only [ri] using zero.trans_eq (ri 0).symm)
  have fixed (x) (hx : h ≤ x) := (fix x (Or.inr (Or.inr hx))).2
  have high (x : ℝ) (hx : x < w) : j (0,x) < w :=
    (mj hx).trans_eq (fixed w hw.le)
  let F : Ico (0:ℝ) w → Ico (0:ℝ) w := fun x =>
    ⟨j (0,x.val),pos.le.trans (mj.monotone x.property.1),high _ x.property.2⟩
  refine ⟨j (0,0),F,pos,(mj hp).trans_eq (fixed h le_rfl),
    fun _ _ e => Subtype.ext (mj.injective (congrArg Subtype.val e)),?_,
    fun _ => mj.injective.eq_iff,fun _ ht => Subtype.ext (fixed _ ht),?_,?_⟩
  · exact (hj.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  · intro t
    constructor
    · rintro ⟨u,rfl⟩
      exact mj.monotone u.property.1
    intro ht
    have lo : 0 ≤ g (0,t.val) := mj.le_iff_le.mp (by change j (0,0) ≤ j _; rwa [li])
    have hi : g (0,t.val) < w := mj.lt_iff_lt.mp (by
      change j (0,g (0,t.val)) < j (0,w)
      rw [li,fixed w hw.le]
      exact t.property.2)
    exact ⟨⟨_,lo,hi⟩,Subtype.ext (li _)⟩
  intro t n s f x _
  constructor
  · rintro ⟨U,o,m,G,d,e⟩
    refine ⟨U,o,m,fun y => j (0,G y),hj.comp_contDiffOn (contDiffOn_const.prodMk d),?_⟩
    filter_upwards [e] with y hy
    rw [hy]
    rfl
  · rintro ⟨U,o,m,G,d,e⟩
    refine ⟨U,o,m,fun y => g (0,G y),hg.comp_contDiffOn (contDiffOn_const.prodMk d),?_⟩
    filter_upwards [e] with y hy
    rw [hy]
    exact ri _


private theorem collarPush {W : Body.{u} (d+1)} (cw : CompactSpace W.X) {ι : A.X → W.X}
    (J : Collar A.smooth W ι) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (e : W.X → W.X) (a : ℝ) (ha : a ∈ Ioo 0 J.width), a < δ ∧
      IsSmoothEmbedding W.smooth W.smooth e ∧ range e = (strip J a)ᶜ ∧
      (∀ x, e (ι x) = J.j (x,⟨a,ha.1.le,ha.2⟩)) ∧ ∀ x ∉ strip J δ, e x = x := by
  let := W.smooth.topologicalManifold.hausdorff
  let := A.closed.1
  obtain ⟨h,hp,small⟩ := exists_between (lt_min J.pos hδ)
  obtain ⟨hw,hd⟩ := lt_min_iff.mp small
  obtain ⟨a,F,ap,ah,inj,cont,start,stop,im,plots⟩ := shiftInterval hp hw
  let T := A.X × Ico (0:ℝ) J.width
  let f : T → T := Prod.map id F
  let e := Function.extend J.j (J.j ∘ f) id
  have onJ (p : T) : e (J.j p) = J.j (f p) :=
    J.product.1.injective.extend_apply _ _ _
  have off (x) (hx : x ∉ range J.j) : e x = x := Function.extend_apply' _ _ _ hx
  have fixed (x) (hx : x ∉ strip J h) : e x = x := by
    by_cases r : x ∈ range J.j
    · obtain ⟨p,rfl⟩ := r
      have le : h ≤ p.2.val := le_of_not_gt fun lt => hx ⟨p,lt,rfl⟩
      rw [onJ,show f p = p from Prod.ext rfl (stop _ le)]
    exact off x r
  have ie : Function.Injective e := by
    intro x y eq
    by_cases u : x ∈ range J.j <;> by_cases v : y ∈ range J.j
    · obtain ⟨p,rfl⟩ := u
      obtain ⟨q,rfl⟩ := v
      rw [onJ,onJ] at eq
      exact congrArg J.j ((Function.injective_id.prodMap inj) (J.product.1.injective eq))
    · obtain ⟨p,rfl⟩ := u
      rw [onJ,off _ v] at eq
      exact (v ⟨_,eq⟩).elim
    · obtain ⟨q,rfl⟩ := v
      rw [off _ u,onJ] at eq
      exact (u ⟨_,eq.symm⟩).elim
    rwa [off _ u,off _ v] at eq
  let K : Set (Ico (0:ℝ) J.width) := {t | t.val ≤ h}
  have ck : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have eq : Subtype.val '' K = Icc (0:ℝ) h := by
      ext t
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t.property.1,ht⟩
      intro ht
      exact ⟨⟨_,ht.1,ht.2.trans_lt hw⟩,ht.2,rfl⟩
    rw [eq]
    exact isCompact_Icc
  have near (x) (hx : x ∉ range J.j) : e =ᶠ[𝓝 x] id := by
    have closed := ((isCompact_univ.prod ck).image J.product.1.continuous).isClosed
    filter_upwards [closed.isOpen_compl.eventually_mem (show x ∉ J.j '' (univ ×ˢ K) from
      fun ⟨p,_,h⟩ => hx ⟨p,h⟩)] with y hy
    apply fixed
    rintro ⟨p,hp',rfl⟩
    exact hy ⟨_,⟨mem_univ _,show p.2.val ≤ h from le_of_lt hp'⟩,rfl⟩
  have ce : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ range J.j
    · obtain ⟨p,rfl⟩ := hx
      apply (J.product.1.isInducing.continuousAt_iff' (J.product.1.isOpen_range.mem_nhds (mem_range_self p))).mp
      rw [show e ∘ J.j = J.j ∘ f from funext onJ]
      exact (J.product.1.continuous.comp (continuous_id.prodMap cont)).continuousAt
    exact continuousAt_id.congr (near x hx).symm
  have emb := (ce.isClosedEmbedding ie).isEmbedding
  have smooth : ∀ x, matchesAt (charts W.smooth) (charts W.smooth) e x := by
    rintro _ n s g t rfl
    by_cases ht : ContinuousAt g t
    · by_cases hx : g t ∈ range J.j
      · obtain ⟨p,hp'⟩ := hx
        let := (show Nonempty T from ⟨p⟩)
        let u := Function.invFun J.j ∘ g
        have eq : J.j ∘ u =ᶠ[𝓝 t] g :=
          (ht.eventually (J.product.1.isOpen_range.eventually_mem ⟨p,hp'⟩)).mono
            fun _ hy => Function.invFun_eq hy
        have eq' : J.j ∘ f ∘ u =ᶠ[𝓝 t] e ∘ g :=
          eq.mono fun y hy => (onJ (u y)).symm.trans (congrArg e hy)
        refine (DGlue.chartsCongr _ eq).symm.trans ((J.product.2 _ n s u t rfl).symm.trans ?_)
        refine Iff.trans ?_ ((J.product.2 _ n s (f ∘ u) t rfl).trans (DGlue.chartsCongr _ eq'))
        exact and_congr_right' (plots _ n s (Prod.snd ∘ u) t rfl)
      exact DGlue.chartsCongr _ (show e ∘ g =ᶠ[𝓝 t] g from ht.eventually (near _ hx)).symm
    exact iff_of_false (fun h => ht h.1) (fun h => ht (emb.isInducing.continuousAt_iff.mpr h.1))
  refine ⟨e,a,⟨ap,ah.trans hw⟩,ah.trans hd,
    DGlue.embeddingOfMatches emb (DGlue.smoothOfMatches ce smooth) smooth,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩ ⟨p,hp',eq⟩
      by_cases hy : y ∈ range J.j
      · obtain ⟨q,rfl⟩ := hy
        rw [onJ] at eq
        rw [J.product.1.injective eq] at hp'
        exact (not_le.mpr hp') ((im _).mp ⟨q.2,rfl⟩)
      rw [off _ hy] at eq
      exact hy ⟨_,eq⟩
    intro hx
    by_cases hx' : x ∈ range J.j
    · obtain ⟨p,rfl⟩ := hx'
      obtain ⟨u,hu⟩ := (im p.2).mpr (le_of_not_gt fun lt => hx ⟨p,lt,rfl⟩)
      exact ⟨_,(onJ (p.1,u)).trans (congrArg J.j (Prod.ext rfl hu))⟩
    exact ⟨_,off x hx'⟩
  · intro x
    rw [← J.base x,onJ]
    exact congrArg J.j (Prod.ext rfl (Subtype.ext ((start _).mpr rfl)))
  intro x hx
  apply fixed
  rintro ⟨p,lt,rfl⟩
  exact hx ⟨p,lt_trans lt hd,rfl⟩


/-- The given two collars need not themselves be disjoint. Move the two
ends inward on smaller disjoint strips and keep all cuts in the middle. -/
theorem trimRun (D : Collared C) {xs} (p : Run C xs) : Nonempty (CutRun D) := by
  let := A.closed.1
  let := B.closed.1
  obtain ⟨δ,hδ,hsep⟩ := DCollar.disjointStrips (X := A.toBody) (Y := B.toBody)
    D.left D.right (sepMaps C)
  obtain ⟨l,a,ha,la,sl,il,bl,fl⟩ := collarPush (A := A) C.compact D.left δ hδ
  obtain ⟨r,b,hb,lb,sr,ir,br,fr⟩ := collarPush (A := B) C.compact D.right δ hδ
  have sub (F : Closed.{u} d) {i : F.X → C.W.X} (J : Collar F.smooth C.W i)
      {x : ℝ} (hx : x < δ) : strip (A := F) J x ⊆ strip (A := F) J δ :=
    image_mono fun _ h => lt_trans h hx
  have fixed : EqOn r id (strip D.left a) := fun x hx =>
    fr x (disjoint_left.mp hsep (sub A D.left la hx))
  refine ⟨⟨C,r ∘ l,smoothEmb (X := C.W) (Y := C.W) C.compact
    ((paramEmb sl).comp (paramEmb sr)),a,b,ha,hb,?_,?_,
    hsep.mono (sub A D.left la) (sub B D.right lb),?_,xs,p⟩⟩
  · intro x
    rw [Function.comp_apply,bl]
    exact fr _ (disjoint_left.mp hsep ⟨_,la,rfl⟩)
  · intro y
    have hy : C.outgoing.map y ∈ strip D.right δ := ⟨_,hδ,D.right.base y⟩
    rw [Function.comp_apply,fl _ (disjoint_right.mp hsep hy),br]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    have hx : l x ∉ strip D.left a := show l x ∈ (strip D.left a)ᶜ by
      rw [← il]; exact mem_range_self x
    have hy : r (l x) ∉ strip D.right b := show r (l x) ∈ (strip D.right b)ᶜ by
      rw [← ir]; exact mem_range_self _
    rintro (h|h)
    · have e : l x = r (l x) := sr.2.1 (fixed h).symm
      exact hx (e.symm ▸ (show r (l x) ∈ strip D.left a from h))
    exact hy h
  intro hy
  obtain ⟨w,rfl⟩ := (show y ∈ range r by rw [ir]; exact fun h => hy (Or.inr h))
  obtain ⟨x,rfl⟩ := (show w ∈ range l by
    rw [il]
    intro h
    exact hy (Or.inl (show r w ∈ strip D.left a by rw [show r w = w from fixed h]; exact h)))
  exact ⟨x,rfl⟩

end Collars

section Extraction
open JointTopology.TraceMorse JointTopology.Surgery.Remark C3_1
open SmoothManifolds

/-- Retain the signed join embeddings and the marked quadratic trace when
passing from a cumulative attachment to its smooth cut. -/
private theorem makeJoined (L : Cobordism A M) (a : Framing M k q) :
    ∃ (W : Body.{u} (d+1)) (B : Closed.{u} d) (R : Cobordism M B)
      (_t : Trace a R) (s : Attachment L.W W (L.outgoing.map ∘ a.a))
      (l : L.W.X → W.X) (r : R.W.X → W.X),
      IsSmoothEmbedding L.W.smooth W.smooth l ∧
      IsSmoothEmbedding R.W.smooth W.smooth r ∧
      (∀ x y, l x = r y ↔ ∃ z, L.outgoing.map z = x ∧ R.incoming.map z = y) ∧
      range l ∪ range r = univ ∧
      Disjoint (s.old '' range L.incoming.map) s.rounding.zone ∧
      l '' range L.incoming.map = s.old '' range L.incoming.map ∧
      boundary W.smooth = l '' range L.incoming.map ∪ r '' range R.outgoing.map := by
  have c : (0:ℝ) < 1/2 := by norm_num
  have h : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨B,R,G,_,_⟩ := framed_quadratic_height a zero_lt_one
  obtain ⟨t,_,_⟩ := JointTopology.Surgery.ModelTrace.modelTrace G
  obtain ⟨D,hd,_⟩ := Shell.incoming_height G
  obtain ⟨U⟩ := faceCollar L.outgoing
  obtain ⟨W,l,r,_,hl,hr,J⟩ := signedJoin L.compact L.outgoing D U
  obtain ⟨E,hE,bd,fix,meet⟩ := sharpUnion G L.compact L.outgoing J c h h
  obtain ⟨ej,pj⟩ := small_embedding G c h h
  have win := Shell.wallWindows G J hd c h h E (hl.comp hE) (hr.comp pj) meet
  obtain ⟨P,r₀,s,g,hs,hsr,hg,f,φ,hf,hφ,sub,diff,test⟩ := Shell.cornerChart G J hd c h h
  have eq : (l ∘ E) '' (boundary L.W.smooth \ range L.outgoing.map) =
      l '' (boundary L.W.smooth \ range L.outgoing.map) :=
    Set.EqOn.image_eq fun x hx => congrArg l (fix hx)
  have er : range (l ∘ E) = range l := by rw [range_comp,E.surjective.range_eq,image_univ]
  have ab := Shell.absorbJoined G L.compact J hd hr P
  rw [← eq] at ab
  obtain ⟨T,dis,et⟩ := Shell.assemble L.compact (faceFramed L.outgoing a)
    (J.1.comp E.isEmbedding) (J.2.1.comp ej) (hl.comp hE) (hr.comp pj)
    meet win ab hs hsr hg hf hφ (by rw [er]; exact sub) (by rw [er]; exact diff)
    (by
      intro p
      rw [er,eq]
      obtain ⟨u,v,w,x,y,z,m⟩ := test p
      exact ⟨u,v,w,x,y,fun t ht => (bd t).symm.trans (z _ ht),m⟩)
  have bot : boundary L.W.smooth \ range L.outgoing.map = range L.incoming.map := by
    rw [endsRange]
    ext x
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp (sepMaps L) h⟩⟩
  have top := J.2.2.2.2.2.2.1
  rw [bot] at dis eq et top
  exact ⟨W,B,R,t,T,l,r,DGlue.embeddingOfMatches J.1 (DGlue.smoothOfMatches J.1.continuous hl) hl,
    DGlue.embeddingOfMatches J.2.1 (DGlue.smoothOfMatches J.2.1.continuous hr) hr,
    J.2.2.2.1,J.2.2.1,dis,eq.symm.trans et,top⟩

private theorem paramChange {W : Body.{u} (d+1)} {f : A.X → W.X} {g : B.X → W.X}
    (hf : Param A.smooth W.smooth f) (hg : Param B.smooth W.smooth g)
    (eq : range f = range g) : ∃ e : A.X ≃ₜ B.X, IsDiffeomorphism A.smooth B.smooth e ∧
      ∀ x, g (e x) = f x := by
  let := A.closed.1
  let := B.closed.1
  let := W.smooth.topologicalManifold.hausdorff
  have cf := continuous_iff_continuousAt.mpr fun x => (hf.sm x).1
  have cg := continuous_iff_continuousAt.mpr fun x => (hg.sm x).1
  have ef := (cf.isClosedEmbedding hf.inj).isEmbedding
  have eg := (cg.isClosedEmbedding hg.inj).isEmbedding
  choose l hl using fun x => (show f x ∈ range g by rw [← eq]; exact mem_range_self _)
  choose r hr using fun y => (show g y ∈ range f by rw [eq]; exact mem_range_self _)
  have ll (x) : r (l x) = x := hf.inj ((hr _).trans (hl _))
  have rr (x) : l (r x) = x := hg.inj ((hl _).trans (hr _))
  have cl := eg.isInducing.continuous_iff.mpr (show Continuous (g ∘ l) by
    rw [show g ∘ l = f from funext hl]; exact cf)
  have cr := ef.isInducing.continuous_iff.mpr (show Continuous (f ∘ r) by
    rw [show f ∘ r = g from funext hr]; exact cg)
  have sl := hg.lift (f := l) (by rw [show g ∘ l = f from funext hl]; exact hf) cl
  have sr := hf.lift (f := r) (by rw [show f ∘ r = g from funext hr]; exact hg) cr
  exact ⟨⟨⟨l,r,ll,rr⟩,cl,cr⟩,⟨sl.sm,r,sr.sm,ll,rr⟩,hl⟩

private def renameFace {W : Body.{u} (d+1)} (F : Face W A)
    (e : B.X ≃ₜ A.X) (he : IsDiffeomorphism B.smooth A.smooth e) : Face W B := by
  let := B.closed.1
  have pe : Param B.smooth A.smooth e :=
    paramEmb (DGlue.embeddingOfMatches e.isEmbedding he.1
      (fun _ _ _ f x _ => DGlue.diffeoPlots he f x))
  refine ⟨F.incl ∘ e,F.natural,F.induced,(pe.comp (paramEmb F.embedding)).embedding,?_⟩
  rw [range_comp,e.surjective.range_eq,image_univ]
  exact F.components

private def renameEnd (C : Cobordism A B) (e : N.X ≃ₜ B.X)
    (he : IsDiffeomorphism N.smooth B.smooth e) : Cobordism A N := by
  have eq : range (renameFace C.outgoing e he).incl = range C.outgoing.incl := by
    change range (C.outgoing.incl ∘ e) = _
    rw [range_comp,e.surjective.range_eq,image_univ]
  exact ⟨C.W,C.compact,C.incoming,renameFace C.outgoing e he,
    by rw [eq]; exact C.separate,by rw [eq]; exact C.cover⟩

private theorem renamedTrace {a : Framing A k q} (T : Trace a C) (e : N.X ≃ₜ B.X)
    (he : IsDiffeomorphism N.smooth B.smooth e) :
    Nonempty (Trace a (renameEnd C e he)) := by
  have hs : IsDiffeomorphism B.smooth N.smooth e.symm := by
    obtain ⟨h,g,hg,l,r⟩ := he
    have eq : g = e.symm := funext fun y => e.injective ((r y).trans (e.apply_symm_apply y).symm)
    subst g
    exact ⟨hg,e,h,r,l⟩
  let P := pushReplacement T.step.endMap e.symm hs
  obtain ⟨D⟩ := (fromCob (renameEnd C e he)).collars
  refine ⟨⟨D,T.cylinder,T.parametrization,T.product,T.top,T.level,
    ⟨T.step.glue,P,?_,?_⟩,T.bottom⟩⟩
  · intro x
    exact (congrArg C.outgoing.map (e.apply_symm_apply _)).trans (T.step.oldEnd x)
  · intro x
    exact (congrArg C.outgoing.map (e.apply_symm_apply _)).trans (T.step.newEnd x)


/-- Work from the far end so that the initial cylinder becomes the last
strip of a Run. Retain freedom to parametrize both faces independently. -/
def Runs (W : Body.{u} (d+1)) (S : Set W.X) : Prop :=
  ∀ ⦃A B : Closed.{u} d⦄ (C : Cobordism A B) (e : W.X → C.W.X),
    IsDiffeomorphism W.smooth C.W.smooth e → e '' S = range C.incoming.map →
    ∃ xs, Run (turn C) xs

theorem Runs.push {W Y : Body.{u} (d+1)} {S : Set W.X} (p : Runs W S)
    {e : W.X → Y.X} (he : IsDiffeomorphism W.smooth Y.smooth e)
    {T : Set Y.X} (h : e '' S = T) : Runs Y T := by
  intro A B C f hf eq
  exact p C (f ∘ e) (diffeoComp (W := W) (X := Y) (Y := C.W) he hf)
    (by rw [image_comp,h,eq])

private theorem rangeOther {W : Body.{u} (d+1)} {e : W.X → C.W.X}
    (he : IsDiffeomorphism W.smooth C.W.smooth e) {S T : Set W.X}
    (eq : boundary W.smooth = S ∪ T) (dis : Disjoint S T)
    (bot : e '' S = range C.incoming.map) : e '' T = range C.outgoing.map := by
  let h := asHomeo (X := W) (Y := C.W) he
  have bd : e '' boundary W.smooth = boundary C.W.smooth := by
    ext y
    exact (show y ∈ h '' boundary W.smooth ↔ h.symm y ∈ boundary W.smooth from
      ⟨fun ⟨x,hx,hxy⟩ => by rw [← hxy,h.symm_apply_apply]; exact hx,
       fun hy => ⟨_,hy,h.apply_symm_apply y⟩⟩).trans (pullsBoundary (X := W) (Y := C.W) h y)
  have ds : Disjoint (range C.incoming.map) (e '' T) := by
    rw [← bot]
    exact dis.image h.injective.injOn (subset_univ _) (subset_univ _)
  rw [eq,image_union,bot,endsRange] at bd
  ext y
  constructor
  · intro hy
    exact (show y ∈ range C.incoming.map ∪ range C.outgoing.map by
      rw [← bd]; exact Or.inr hy).resolve_left (disjoint_right.mp ds hy)
  intro hy
  exact (show y ∈ range C.incoming.map ∪ e '' T by
    rw [bd]; exact Or.inr hy).resolve_left (disjoint_right.mp (sepMaps C) hy)

private theorem joinedCut {W : Body.{u} (d+1)}
    {l : L.W.X → W.X} {r : R.W.X → W.X}
    (hl : IsSmoothEmbedding L.W.smooth W.smooth l)
    (hr : IsSmoothEmbedding R.W.smooth W.smooth r)
    (meet : ∀ x y, l x = r y ↔ ∃ z, L.outgoing.map z = x ∧ R.incoming.map z = y)
    (cov : range l ∪ range r = univ)
    (bd : boundary W.smooth = l '' range L.incoming.map ∪ r '' range R.outgoing.map) :
    ∀ {X Y : Closed.{u} d} (D : Cobordism X Y) (e : W.X → D.W.X),
    IsDiffeomorphism W.smooth D.W.smooth e →
    e '' (l '' range L.incoming.map) = range D.incoming.map →
    ∃ (u : X.X ≃ₜ A.X) (hu : IsDiffeomorphism X.smooth A.smooth u)
      (v : Y.X ≃ₜ B.X) (hv : IsDiffeomorphism Y.smooth B.smooth v),
      Nonempty (Cut (turn (renameEnd (turn L) u hu)) (renameEnd R v hv) D) := by
  intro X Y D e he bot
  have dis : Disjoint (l '' range L.incoming.map) (r '' range R.outgoing.map) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,_,hy⟩
    obtain ⟨z,hz,_⟩ := (meet _ _).mp hy.symm
    exact disjoint_left.mp (sepMaps L) hx ⟨z,hz⟩
  have top := rangeOther (C := D) (W := W) he bd dis bot
  let E := asHomeo (X := W) (Y := D.W) he
  have pe : Param W.smooth D.W.smooth e := paramEmb
    (DGlue.embeddingOfMatches E.isEmbedding he.1 (fun _ _ _ f x _ => DGlue.diffeoPlots he f x))
  have pl := (paramEmb hl).comp pe
  have pr := (paramEmb hr).comp pe
  obtain ⟨u,hu,low⟩ := paramChange (A := X) (B := A) (W := D.W)
    (faceParam D.incoming) ((faceParam L.incoming).comp pl)
    (by rw [range_comp,image_comp,bot])
  obtain ⟨v,hv,high⟩ := paramChange (A := Y) (B := B) (W := D.W)
    (faceParam D.outgoing) ((faceParam R.outgoing).comp pr)
    (by rw [range_comp,image_comp,top])
  let P := turn (renameEnd (turn L) u hu)
  let Q := renameEnd R v hv
  have cut : Cut P Q D := by
    refine ⟨e ∘ l,e ∘ r,smoothEmb (X := L.W) (Y := D.W) L.compact pl,
      smoothEmb (X := R.W) (Y := D.W) R.compact pr,funext low,funext high,
      fun x y => E.injective.eq_iff.trans (meet x y),?_⟩
    change range (e ∘ l) ∪ range (e ∘ r) = univ
    rw [range_comp,range_comp,← image_union,cov,image_univ]
    exact E.surjective.range_eq
  exact ⟨u,hu,v,hv,⟨cut⟩⟩

private theorem joinedRuns {W : Body.{u} (d+1)} {a : Framing M k q}
    (p : Runs L.W (range L.incoming.map)) (t : Trace a R)
    {l : L.W.X → W.X} {r : R.W.X → W.X}
    (hl : IsSmoothEmbedding L.W.smooth W.smooth l)
    (hr : IsSmoothEmbedding R.W.smooth W.smooth r)
    (meet : ∀ x y, l x = r y ↔ ∃ z, L.outgoing.map z = x ∧ R.incoming.map z = y)
    (cov : range l ∪ range r = univ)
    (bd : boundary W.smooth = l '' range L.incoming.map ∪ r '' range R.outgoing.map) :
    Runs W (l '' range L.incoming.map) := by
  intro X Y D e he bot
  obtain ⟨u,hu,v,hv,⟨cut⟩⟩ := joinedCut (W := W) (L := L) (R := R) hl hr meet cov bd D e he bot
  let P := turn (renameEnd (turn L) u hu)
  obtain ⟨xs,tail⟩ := p P id (JointTopology.Surgery.CollarLift.identity L.W) (by
    change id '' range L.incoming.map = range (L.incoming.map ∘ u)
    rw [image_id,range_comp,u.surjective.range_eq,image_univ])
  obtain ⟨T⟩ := renamedTrace t v hv
  obtain ⟨U,_⟩ := JointTopology.Surgery.dualTrace T
  exact ⟨_,Run.cons cut.reverse (by rw [Nat.add_comm]; exact a.dim) (.single U) tail⟩


private theorem cylinderOfBottom {X : Closed.{u} d} {w : X.X × unitInterval → C.W.X}
    (hw : initialProduct X C.W w)
    (low : range (fun x => w (x,0)) = range C.incoming.map)
    (high : range (fun x => w (x,1)) = range C.outgoing.map) :
    Nonempty (Cylinder C) := by
  obtain ⟨s⟩ := initialStage hw
  have par : Param X.smooth C.W.smooth (fun x => w (x,0)) := s.base ▸ faceParam s.F
  obtain ⟨l,hl,eq⟩ := paramChange (A := A) (B := X) (W := C.W)
    (faceParam C.incoming) par low.symm
  let e := l.prodCongr (Homeomorph.refl unitInterval)
  refine ⟨⟨w ∘ e,⟨⟨hw.1.1.comp e.isOpenEmbedding,?_⟩,hw.2.comp e.surjective⟩,eq,?_⟩⟩
  · intro p n s g x _
    refine Iff.trans ?_ (hw.1.2 _ n s (e ∘ g) x rfl)
    exact and_congr_left' (DGlue.diffeoPlots hl (Prod.fst ∘ g) x)
  change range ((fun x => w (x,1)) ∘ l) = _
  rw [range_comp,l.surjective.range_eq,image_univ,high]

private theorem productRuns {W : Body.{u} (d+1)} {w : A.X × unitInterval → W.X}
    (hw : initialProduct A W w) : Runs W (w '' Reorder.Sort.bottom A) := by
  intro X Y D e he low
  let E := asHomeo (X := W) (Y := D.W) he
  let f := e ∘ w
  have prod : initialProduct A D.W f := by
    refine ⟨⟨E.isOpenEmbedding.comp hw.1.1,?_⟩,E.surjective.comp hw.2⟩
    intro z n s g x h
    exact (hw.1.2 z n s g x h).trans (DGlue.diffeoPlots he (w ∘ g) x)
  obtain ⟨P⟩ := JointTopology.Surgery.TraceCharts.productCylinder A
  let Z : Body.{u} (d+1) := ⟨A.X × unitInterval,.halfSpace,P.S⟩
  let F : Z.X ≃ₜ D.W.X := Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective f ⟨prod.1.1.injective,prod.2⟩) prod.1.1.continuous prod.1.1.isOpenMap
  have df : IsDiffeomorphism Z.smooth D.W.smooth f :=
    Reorder.Germs.diffeoOfMatches (Y := Z) (Z := D.W) F
      (fun z _ s g x h => (P.product s g x).symm.trans (prod.1.2 z _ s g x h))
  have bottom : f '' range (Time.slice (X := A.X) (0 : unitInterval)) = range D.incoming.map := by
    rw [bottom_eq (A := A) (X := W)] at low
    rw [← range_comp] at low ⊢
    exact low
  have top := rangeOther (C := D) (W := Z) df P.bd
    (disjoint_left.mpr (by
      rintro _ ⟨x,rfl⟩ ⟨y,h⟩
      exact one_ne_zero (congrArg Prod.snd h))) bottom
  rw [← range_comp] at bottom top
  obtain ⟨l⟩ := cylinderOfBottom (C := D) prod bottom top
  let rev := (Homeomorph.refl A.X).prodCongr unitInterval.symmHomeomorph
  have revprod : initialProduct A (turn D).W (f ∘ Decomposition.rev A) :=
    ⟨⟨prod.1.1.comp rev.isOpenEmbedding,fun z n s g x h =>
      (Decomposition.reversed A z n s g x h).trans (prod.1.2 _ n s
        (Decomposition.rev A ∘ g) x rfl)⟩,prod.2.comp rev.surjective⟩
  obtain ⟨r⟩ := cylinderOfBottom (C := turn D) revprod (by
    change range (fun x => f (x,unitInterval.symm 0)) = range D.outgoing.map
    rw [unitInterval.symm_zero]; exact top)
    (by
      change range (fun x => f (x,unitInterval.symm 1)) = range D.incoming.map
      rw [unitInterval.symm_one]; exact bottom)
  exact ⟨[],.last r l⟩

theorem Runs.attach {Y : Body.{u} (d+1)} (p : Runs L.W (range L.incoming.map))
    {a : Wall k q → L.W.X} (s : Attachment L.W Y a)
    (away : Disjoint (range L.incoming.map) (range a))
    (fixed : Disjoint (s.old '' range L.incoming.map) s.rounding.zone) :
    Runs Y (s.old '' range L.incoming.map) := by
  obtain ⟨b,e⟩ := (fromCob L).factor s.foot away
  subst a
  obtain ⟨W,B,R,T,u,l,r,hl,hr,m,h,dj,eq,bd⟩ := makeJoined L b
  have t := joinedRuns (W := W) (L := L) (R := R) p T hl hr m h bd
  obtain ⟨g,hg,U,_,incl,agree⟩ := Reorder.compareGerm L u s away dj fixed
  refine t.push hg ?_
  rw [eq,← image_comp]
  exact Set.EqOn.image_eq (agree.mono incl)

private theorem presentationRuns {W X : Body.{u} (d+1)} {w : A.X × unitInterval → W.X}
    {j : A.X × unitInterval → X.X} {ks : List ℕ} (hw : initialProduct A W w)
    (p : Presentation (Reorder.Sort.bottom A) W w ks X j) :
    Runs X (j '' Reorder.Sort.bottom A) := by
  induction p with
  | start => exact productRuns hw
  | rename _ e he ih => exact ih.push he (image_comp _ _ _).symm
  | @collar _ X j Y prev _ s away ih =>
    obtain ⟨S⟩ := stages Reorder.absorbGerm Reorder.compareGerm Reorder.interchange hw prev
    have eq : j '' Reorder.Sort.bottom A = range S.cob.incoming.map :=
      (bottom_eq (A := A) (X := X) j).trans (congrArg range S.base.symm)
    rw [eq] at away
    obtain ⟨g,hg,U,_,incl,agree⟩ := Reorder.absorbGerm S.cob s away
    refine ih.push hg ?_
    rw [image_comp,eq]
    exact Set.EqOn.image_eq (agree.mono incl)
  | @attach _ X j Y _ _ prev _ t away fixed ih =>
    obtain ⟨S⟩ := stages Reorder.absorbGerm Reorder.compareGerm Reorder.interchange hw prev
    have eq : j '' Reorder.Sort.bottom A = range S.cob.incoming.map :=
      (bottom_eq (A := A) (X := X) j).trans (congrArg range S.base.symm)
    rw [eq] at ih away
    rw [image_comp,eq] at fixed ⊢
    exact Runs.attach (L := S.cob) ih t away fixed

/-- Convert a relative presentation with cumulative rounded attachments
to a sequence of embedded marked cuts read from the outgoing end. -/
theorem runFromPresentation (D : Collared C) {ks} (hp : relativePresentation D ks) :
    ∃ xs, Run (turn C) xs := by
  obtain ⟨W,X,w,j,last,hw,⟨p⟩,apart,_,r,δ,_,hd,_,_,left⟩ := hp
  have h := presentationRuns hw p
  obtain ⟨S⟩ := stages Reorder.absorbGerm Reorder.compareGerm Reorder.interchange hw p
  have eq : j '' Reorder.Sort.bottom A = range S.cob.incoming.map :=
    (bottom_eq (A := A) (X := X) j).trans (congrArg range S.base.symm)
  obtain ⟨g,hg,U,_,incl,agree⟩ := Reorder.absorbGerm S.cob last (by rw [← eq]; exact apart)
  refine h C g hg ?_
  rw [Set.EqOn.image_eq (agree.mono (eq.subset.trans incl)),bottom_eq (A := A) (X := X),← range_comp]
  apply congrArg range
  funext x
  exact (left x 0 ⟨0,le_rfl,D.left.pos⟩ hd.le
    (by simp)).trans (D.left.base x)

theorem unsorted (D : Collared C) : ∃ xs, Run C xs := by
  obtain ⟨_,hp⟩ := Decomposition.finiteRelative (backwards D)
  exact runFromPresentation (backwards D) hp

theorem existenceOfSwap (swap : ∀ d, DisjointExchange.{u} d) : existenceType.{u} := by
  intro d A B C D
  obtain ⟨_,p⟩ := unsorted D
  obtain ⟨s⟩ := trimRun D p
  obtain ⟨_,r,h⟩ := s.run.sort (localChanges (pairExchange (swap d)))
  obtain ⟨o⟩ := r.ordered h
  exact ⟨_,⟨⟨s.middle,s.embed,s.smooth,s.a,s.b,s.ha,s.hb,s.left,s.right,s.apart,s.image,o⟩⟩⟩


/-- Split a cumulative second step over a trace, allowing an arbitrary
identification of the whole body that preserves the bottom as a set. -/
theorem twoOfStep {a : Framing A k q} {b : Framing M i j}
    (t : Trace a L) {E : Cobordism A N} (s : Step L.outgoing E.outgoing b)
    (base : s.glue.old ∘ L.incoming.map = E.incoming.map)
    {e : E.W.X → C.W.X} (he : IsDiffeomorphism E.W.smooth C.W.smooth e)
    (low : e '' range E.incoming.map = range C.incoming.map) :
    Two C k q 1 i j 1 := by
  obtain ⟨W,Z,D,T,u,l,r,hl,hr,m,h,dj,eq,bd⟩ := makeJoined L b
  have away : Disjoint (range L.incoming.map) (range (L.outgoing.map ∘ b.a)) :=
    (sepMaps L).mono_right (range_comp_subset_range _ _)
  obtain ⟨g,hg,U,_,incl,agree⟩ := Reorder.compareGerm L u s.glue away dj (zone L s)
  have bot : (e ∘ g) '' (l '' range L.incoming.map) = range C.incoming.map := by
    rw [eq,image_comp,← image_comp g u.old,Set.EqOn.image_eq (agree.mono incl),← range_comp,base,low]
  obtain ⟨x,hx,y,hy,⟨cut⟩⟩ := joinedCut (L := L) (R := D) (W := W) hl hr m h bd C
    (e ∘ g) (diffeoComp (W := W) (X := E.W) (Y := C.W) hg he) bot
  obtain ⟨t',_⟩ := JointTopology.Surgery.dualTrace t
  obtain ⟨V⟩ := renamedTrace t' x hx
  obtain ⟨P,_⟩ := JointTopology.Surgery.dualTrace V
  obtain ⟨Q⟩ := renamedTrace T y hy
  exact ⟨_,_,_,_,_,⟨cut⟩,⟨.single P⟩,⟨.single Q⟩⟩


private theorem baseProduct (A : Closed.{u} d) :
    ∃ (P : Cobordism A A) (w : A.X × unitInterval → P.W.X),
      initialProduct A P.W w ∧ (∀ x, P.incoming.map x = w (x,0)) ∧
      (∀ x, P.outgoing.map x = w (x,1)) := by
  obtain ⟨p⟩ := JointTopology.Surgery.TraceCharts.productCylinder A
  let W : Body.{u} (d+1) := ⟨A.X × unitInterval,.halfSpace,p.S⟩
  have hw : initialProduct A W id :=
    ⟨⟨IsOpenEmbedding.id,fun _ _ s f x _ => p.product s f x⟩,Function.surjective_id⟩
  obtain ⟨s⟩ := initialStage hw
  have bot : Param A.smooth W.smooth (Time.slice (0 : unitInterval)) := by
    have h := faceParam s.F
    rw [s.base] at h
    exact h
  obtain ⟨F,G,hF,hG,dis,all⟩ := makeEnds (A := A) (B := A) W _ _ bot
    (show Param A.smooth W.smooth (Time.slice (1 : unitInterval)) by
      rw [← p.level]; exact faceParam p.top)
    (fun _ _ e => zero_ne_one (congrArg Prod.snd e)) p.bd
  exact ⟨⟨W,s.cob.compact,F,G,dis,all⟩,id,hw,congrFun hF,congrFun hG⟩

private theorem splitPair {P : Cobordism A A} {w : A.X × unitInterval → P.W.X}
    (hw : initialProduct A P.W w) (lo : ∀ x, P.incoming.map x = w (x,0))
    (hi : ∀ x, P.outgoing.map x = w (x,1))
    {a : Framing A k q} {b : Framing A i j} {f g h}
    (p : Reorder.PairOrder (C := P) (E := C) a b f g h)
    (apart : Disjoint (range a.a) (range b.a)) :
    ∃ (M : Closed.{u} d) (L : Cobordism A M) (t : Trace a L)
      (v : Framing M i j) (s : Step L.outgoing C.outgoing v),
      s.glue.old ∘ L.incoming.map = C.incoming.map ∧
      ∀ z, exterior t.step.endMap (b.a z) (v.a z) := by
  obtain ⟨M,L,r,v,s,base,eq,foot,_⟩ := p
  obtain ⟨D⟩ := (fromCob L).collars
  let t : Trace a L := ⟨D,P.W,w,hw,P.outgoing,hi,r,fun x => by
    rw [← lo]; exact congrFun base x⟩
  refine ⟨M,L,t,v,s,eq,fun z => ?_⟩
  obtain ⟨y,hy⟩ := (exterior_domain r.endMap (b.a z)).mpr
    (disjoint_right.mp apart (mem_range_self z))
  obtain ⟨u,hu,e⟩ := hy.2.2
  have yv : y = v.a z := by
    apply (faceParam L.outgoing).inj
    rw [← e,r.oldEnd,hu]
    exact (congrFun foot z).symm
  rw [← yv]
  exact hy


open Marking in
private theorem compareFeet {a : Framing A k q} {b : Framing M i j}
    {D : Cobordism A N} {v : Framing N i j} (t : Trace a L) (s : Trace a D)
    (w : Framing A i j)
    (h : ∀ z, exterior t.step.endMap (w.a z) (b.a z))
    (h' : ∀ z, exterior s.step.endMap (w.a z) (v.a z)) :
    ∃ e : L.W.X ≃ₜ D.W.X, IsDiffeomorphism L.W.smooth D.W.smooth e ∧
      e ∘ L.incoming.map = D.incoming.map ∧
      e ∘ L.outgoing.map ∘ b.a = D.outgoing.map ∘ v.a := by
  obtain ⟨B,fix,hs⟩ := wallReduction s.step.endMap t.step.endMap extendWall
  obtain ⟨f,hk,hi⟩ := identify B fix s.step.endMap t.step.endMap
  have pres := Marking.away B s.step.endMap t.step.endMap hk hi (hs f hk hi)
  obtain ⟨s',eq⟩ := forward B fix s.step.endMap t.step.endMap hk hi s rfl rfl pres
  obtain ⟨e,he,low,top⟩ := JointTopology.RelativeTrace.comparison t s'
    (congrArg Replacement.keep eq.symm) (congrArg Replacement.insert eq.symm)
  refine ⟨e,Reorder.Germs.diffeoOfMatches (Y := L.W) (Z := D.W) e he,funext low,?_⟩
  funext z
  refine (top (b.a z)).trans (congrArg D.outgoing.map ?_)
  obtain ⟨x,hx,bx⟩ := (h z).2.2
  obtain ⟨y,hy,vy⟩ := (h' z).2.2
  have e' : x = y := Subtype.ext (hx.trans hy.symm)
  exact (congrArg f bx.symm).trans ((hk x).trans ((congrArg s.step.endMap.keep e').trans vy))


/-- Absorb the incoming product of a cut-off trace into the lower piece,
presenting the entire union as one rounded attachment to that piece. -/
def AbsorbTrace (d : ℕ) : Prop :=
  ∀ {A M B : Closed.{u} d} {L : Cobordism A M} {R : Cobordism M B}
    {C : Cobordism A B} {i j : ℕ} {b : Framing M i j},
    Trace b R → Cut L R C →
    ∃ s : Attachment L.W C.W (L.outgoing.map ∘ b.a),
      s.old '' range L.incoming.map = range C.incoming.map ∧
      Disjoint (s.old '' range L.incoming.map) s.rounding.zone

theorem swapOfAbsorb (absorb : AbsorbTrace.{u} d) : DisjointExchange.{u} d := by
  intro A M B L R C k q i j a b t u c w _ apart ext
  obtain ⟨P,z,hz,low,high⟩ := baseProduct A
  obtain ⟨F⟩ := (fromCob P).collars
  obtain ⟨N,E,_,_,_,_,p,r,_⟩ := Reorder.interchange F a w apart
  obtain ⟨X,D,T,v,s,base,hv⟩ := splitPair hz low high p apart
  obtain ⟨Y,H,U,v',s',base',_⟩ := splitPair hz low high r apart.symm
  obtain ⟨e,he,bot,foot⟩ := compareFeet t T w ext hv
  have pulled := pullAttachment (X := L.W) (Y := D.W) e he s.glue
  have eq : (⇑e.symm) ∘ D.outgoing.map ∘ v.a = L.outgoing.map ∘ b.a := by
    rw [← foot]; funext x; exact e.symm_apply_apply _
  rw [eq] at pulled
  obtain ⟨g,hg,zg⟩ := pulled
  have bg : g.old '' range L.incoming.map = range E.incoming.map := by
    rw [hg,image_comp,← range_comp,bot,← range_comp,base]
  have ag : Disjoint (g.old '' range L.incoming.map) g.rounding.zone := by
    rw [zg,hg,image_comp,← range_comp,bot]
    exact zone D s
  obtain ⟨h,bh,ah⟩ := absorb u c
  obtain ⟨f,hf,_,_,incl,agree⟩ := Reorder.compareGerm L g h
    ((sepMaps L).mono_right (range_comp_subset_range _ _)) ag ah
  refine twoOfStep U s' base' hf ?_
  rw [← bg,← image_comp,Set.EqOn.image_eq (agree.mono incl),bh]

theorem existenceOfAbsorb (absorb : ∀ d, AbsorbTrace.{u} d) : existenceType.{u} :=
  existenceOfSwap fun d => swapOfAbsorb (absorb d)


end Extraction
section Absorption
open SmoothManifolds C3_1 JointTopology.Surgery.TraceCharts.Prepared Filter
open scoped Topology
open private rimSide from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderSort

private theorem patchAtlas {W X : Body.{u} (d+1)} (S : Set W.X)
    (U : Set W.X) (ho : IsOpen U) (sub : U ⊆ S)
    (Q : Reorder.Piece X S) (B : Set S)
    (mb : ∀ z : S, z.val ∈ U → (z ∈ B ↔ z.val ∈ boundary W.smooth))
    (mq : Q.Marks B) (cov : ∀ z : S, z.val ∉ U → z ∈ Q.put '' Q.use)
    (compat : ∀ x ∈ Q.use, (Q.put x).val ∈ U →
      matchesAt (charts X.smooth) (charts W.smooth) (Subtype.val ∘ Q.put) x) :
    ∃ T : Manifold (d+1) .halfSpace S, boundary T = B ∧ Q.Agrees T ∧
      ∀ z : S, z.val ∈ U → matchesAt (charts T) (charts W.smooth) Subtype.val z := by
  classical
  let := W.smooth.topologicalManifold.hausdorff
  let := W.smooth.topologicalManifold.secondCountable
  let R : Plots S := fun s f x =>
    if (f x).val ∈ U then inducedPlots W S s f x else Q.Plot s f x
  have onU {m} {s : Set (ModelData.Euclidean m)} (f : s → S) (x : s) (h : (f x).val ∈ U) :
      R s f x ↔ inducedPlots W S s f x := by simp only [R,ite_eq_left h]
  have onQ {m} {s : Set (ModelData.Euclidean m)} (g : s → X.X) {x : s} (h : g x ∈ Q.use) :
      charts X.smooth s g x ↔ R s (Q.put ∘ g) x := by
    by_cases a : (Q.put (g x)).val ∈ U
    · exact (compat _ h a _ s g x rfl).trans (onU _ _ a).symm
    simp only [R,Function.comp_apply,ite_eq_right a]
    refine ⟨fun p => ⟨g,h,p,.rfl⟩,?_⟩
    rintro ⟨w,_,hw,e⟩
    exact (DGlue.chartsCongr X.smooth (show w =ᶠ[𝓝 x] g from
      e.mono fun _ eq => Q.emb.injective eq)).mp hw
  have test : TestedCover (d+1) R B := by
    intro z
    by_cases a : z.val ∈ U
    · exact regionChart W S B U ho sub mb R onU z a
    obtain ⟨x,hx,rfl⟩ := cov z a
    apply Reorder.Piece.marked (R := R) mq _ _ (fun {_} {_} g {_} h => onQ g h) hx
    · intro n s f t hf
      unfold R at hf
      split at hf
      · exact IsInducing.subtypeVal.continuousAt_iff.mpr hf.1
      exact Reorder.Piece.continuous hf
    intro n s f g t hf e
    unfold R at hf ⊢
    rw [← e.self_of_nhds]
    split at hf <;> simp only [*,ite_true,ite_false]
    · exact (DGlue.chartsCongr W.smooth (e.fun_comp Subtype.val)).mp hf
    exact Reorder.Piece.congr hf e
  obtain ⟨T,bd,plots⟩ := test.build
  refine ⟨T,bd,?_,?_⟩
  · rintro _ h n s g x rfl
    exact (onQ g h).trans (plots _ _ _).symm
  rintro _ h n s g x rfl
  exact (plots _ _ _).trans (onU g x h)


private theorem enlarge {P : Cobordism M N} (c : Cut L R C)
    {f : P.W.X → R.W.X} {V : Set P.W.X} (patch : Reorder.Germs.Patch P.W R.W f V)
    (inc : range P.incoming.map ⊆ V) (bot : f ∘ P.incoming.map = R.incoming.map) :
    ∃ (D : Cobordism A N) (r : Cut L P D) (o : D.W.X → C.W.X),
      IsEmbedding o ∧ o ∘ r.i = c.i ∧ o ∘ r.j = c.j ∘ f ∧
      ∀ x, matchesAt (charts D.W.smooth) (charts C.W.smooth) o (r.i x) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := L.compact
  let := P.compact
  let := R.compact
  let S := range c.i ∪ range (c.j ∘ f)
  let l : L.W.X → S := fun x => ⟨c.i x,Or.inl (mem_range_self x)⟩
  let t : P.W.X → S := fun y => ⟨c.j (f y),Or.inr ⟨y,rfl⟩⟩
  let I := l ∘ L.incoming.map
  let O := t ∘ P.outgoing.map
  let B' := range I ∪ range O
  have el := compactEmbedding (X := L.W) (Y := C.W) L.compact (paramEmb c.left)
  have ej := compactEmbedding (X := R.W) (Y := C.W) R.compact (paramEmb c.right)
  have et := ej.comp patch.emb
  have cl : Continuous l := el.continuous.subtype_mk _
  have ct : Continuous t := et.continuous.subtype_mk _
  have eL : IsEmbedding l := .of_comp cl continuous_subtype_val
    (show IsEmbedding (Subtype.val ∘ l) from el)
  have eT : IsEmbedding t := .of_comp ct continuous_subtype_val
    (show IsEmbedding (Subtype.val ∘ t) from et)
  have meet (x y) : l x = t y ↔ ∃ z, L.outgoing.map z = x ∧ P.incoming.map z = y := by
    rw [← Subtype.val_inj]
    change c.i x = c.j (f y) ↔ _
    rw [c.meet,← bot]
    simp only [Function.comp_apply,patch.emb.injective.eq_iff]
  have cover : range l ∪ range t = univ := by
    apply eq_univ_of_forall
    intro x
    rcases x.property with ⟨y,hy⟩|⟨y,hy⟩
    · exact Or.inl ⟨y,Subtype.ext hy⟩
    exact Or.inr ⟨y,Subtype.ext hy⟩
  have cs : CompactSpace S := isCompact_iff_compactSpace.mp
    ((isCompact_range el.continuous).union (isCompact_range et.continuous))
  let U := (c.j '' (f '' V)ᶜ ∪ range C.outgoing.map)ᶜ
  let := B.closed.1
  have ho : IsOpen U := ((isClosed_compl_iff.mpr patch.tgt).isCompact.image
    ej.continuous |>.union (isCompact_range (faceEmb C.outgoing).continuous)).isClosed.isOpen_compl
  have left (x) : c.i x ∈ U := by
    rintro (⟨y,hy,e⟩|⟨y,e⟩)
    · obtain ⟨z,_,hz⟩ := (c.meet _ _).mp e.symm
      exact hy ⟨_,inc (mem_range_self z),(congrFun bot z).trans hz⟩
    obtain ⟨z,_,hz⟩ := (c.meet _ _).mp (e.symm.trans (congrFun c.top y).symm)
    exact disjoint_left.mp (sepMaps R) (mem_range_self z) ⟨y,hz.symm⟩
  have right (y) (h : c.j y ∈ U) : y ∈ f '' V := by
    by_contra a
    exact h (.inl ⟨y,a,rfl⟩)
  have sub : U ⊆ S := by
    intro x hx
    rcases c.cases x with a|⟨y,rfl⟩
    · exact .inl a
    obtain ⟨w,_,rfl⟩ := right y hx
    exact .inr ⟨w,rfl⟩
  have part (y) (h : (t y).val ∈ U) : y ∈ V := by
    obtain ⟨w,hw,e⟩ := right _ h
    exact patch.emb.injective e ▸ hw
  have out (y) : (O y).val ∉ U := by
    intro h
    have hy := (patch.boundary_iff (part _ h)).mpr (P.outgoing.incl y).property
    rw [endsRange] at hy
    rcases hy with ⟨z,hz⟩|⟨z,hz⟩
    · exact disjoint_left.mp (sepMaps P) (mem_range_self z)
        ⟨y,(patch.emb.injective ((congrFun bot z).trans hz)).symm⟩
    exact h (.inr ⟨z,(congrFun c.top z).symm.trans (congrArg c.j hz)⟩)
  have mark (x : S) (hx : x.val ∈ U) : x ∈ B' ↔ x.val ∈ boundary C.W.smooth := by
    rw [endsRange]
    constructor
    · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
      · exact Or.inl ⟨y,(congrFun c.base y).symm⟩
      exact (out y hx).elim
    rintro (⟨y,hy⟩|a)
    · exact Or.inl ⟨y,Subtype.ext ((congrFun c.base y).trans hy)⟩
    exact (hx (.inr a)).elim
  let H := (range P.incoming.map)ᶜ
  have ot : t '' H = (range l)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ ⟨w,hw⟩
      obtain ⟨a,_,ha⟩ := (meet w y).mp hw
      exact hy ⟨a,ha⟩
    intro hx
    obtain ⟨y,rfl⟩ := (show x ∈ range l ∪ range t by rw [cover]; trivial).resolve_left hx
    refine ⟨y,?_,rfl⟩
    rintro ⟨a,rfl⟩
    exact hx ⟨_,(meet _ _).mpr ⟨a,rfl,rfl⟩⟩
  let Q : Reorder.Piece P.W S := ⟨t,eT,H,by rw [ot]; exact (isCompact_range cl).isClosed.isOpen_compl⟩
  have mq : Q.Marks B' := by
    change ∀ y ∈ H, t y ∈ B' ↔ _
    intro y hy
    rw [endsRange]
    constructor
    · rintro (⟨x,hx⟩|⟨x,hx⟩)
      · obtain ⟨z,_,hz⟩ := (meet _ _).mp hx
        exact (hy ⟨z,hz⟩).elim
      exact Or.inr ⟨x,eT.injective hx⟩
    rintro (h|⟨x,rfl⟩)
    · exact (hy h).elim
    exact Or.inr ⟨x,rfl⟩
  have cv (z : S) (hz : z.val ∉ U) : z ∈ Q.put '' Q.use := by
    change z ∈ t '' H
    rw [ot]
    rintro ⟨x,rfl⟩
    exact hz (left x)
  obtain ⟨T,bd,ag,am⟩ := patchAtlas (W := C.W) S U ho sub Q B' mark mq cv (by
    rintro y _ a n s g x rfl
    exact (patch.plots _ (part _ a) n s g x rfl).trans
      (paramPlots (paramEmb c.right) ej (f ∘ g) x))
  let W : Body.{u} (d+1) := ⟨S,.halfSpace,T⟩
  have ml : ∀ x, matchesAt (charts L.W.smooth) (charts T) l x := by
    rintro _ n s g x rfl
    exact (paramPlots (paramEmb c.left) el g x).trans (am _ (left _) n s (l ∘ g) x rfl).symm
  have mt : ∀ y, matchesAt (charts P.W.smooth) (charts T) t y := by
    intro y
    by_cases h : y ∈ range P.incoming.map
    · obtain ⟨z,rfl⟩ := h
      have a : (t (P.incoming.map z)).val ∈ U := by
        rw [← (meet _ _).mpr ⟨z,rfl,rfl⟩]; exact left _
      intro n s g x e
      exact (patch.plots _ (inc (mem_range_self z)) n s g x e).trans
        ((paramPlots (paramEmb c.right) ej (f ∘ g) x).trans
          (am _ a n s (t ∘ g) x (congrArg t e)).symm)
    exact ag y h
  have il := DGlue.embeddingOfMatches eL (DGlue.smoothOfMatches cl ml) ml
  have it := DGlue.embeddingOfMatches eT (DGlue.smoothOfMatches ct mt) mt
  obtain ⟨F,G,hF,hG,dis,all⟩ := makeEnds (A := A) (B := N) W I O
    ((faceParam L.incoming).comp (paramEmb il)) ((faceParam P.outgoing).comp (paramEmb it))
    (by intro x y e; exact out y (e ▸ (show (I x).val ∈ U from left _))) bd
  exact ⟨⟨W,cs,F,G,dis,all⟩,⟨l,t,il,it,hF.symm,hG.symm,meet,cover⟩,
    Subtype.val,IsEmbedding.subtypeVal,rfl,rfl,fun x => am _ (left x)⟩


private theorem unpackTrace {b : Framing M i j} (u : Trace b R) :
    ∃ (P : Cobordism M M) (w : M.X × unitInterval → P.W.X)
      (s : Step P.outgoing R.outgoing b), initialProduct M P.W w ∧
      P.incoming.map = (fun x => w (x,0)) ∧ P.outgoing.map = (fun x => w (x,1)) ∧
      s.glue.old ∘ P.incoming.map = R.incoming.map := by
  obtain ⟨S⟩ := initialStage u.product
  obtain ⟨p⟩ := JointTopology.Surgery.TraceCharts.productCylinder M
  let W : Body.{u} (d+1) := ⟨M.X × unitInterval,.halfSpace,p.S⟩
  let e : W.X ≃ₜ u.cylinder.X := Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective u.parametrization ⟨u.product.1.1.injective,u.product.2⟩)
    u.product.1.1.continuous u.product.1.1.isOpenMap
  have he : IsDiffeomorphism W.smooth u.cylinder.smooth u.parametrization :=
    Reorder.Germs.diffeoOfMatches (Y := W) (Z := u.cylinder) e
      (fun z _ s g x h => (p.product s g x).symm.trans (u.product.1.2 z _ s g x h))
  have hi := rangeOther (W := W) (C := S.cob) he p.bd (disjoint_left.mpr (by
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩; exact one_ne_zero (congrArg Prod.snd h)))
    (by erw [← range_comp]; exact congrArg range S.base.symm)
  have eq : range u.top.map = range S.G.map := by
    erw [← range_comp] at hi
    exact (congrArg range (funext u.level)).trans hi
  have top : range u.top.incl = range S.G.incl := by
    apply Set.image_injective.mpr Subtype.val_injective
    rw [← range_comp,← range_comp]; exact eq
  let P : Cobordism M M := ⟨u.cylinder,S.compact,S.F,u.top,by rw [top]; exact S.sep,
    by rw [top]; exact S.cover⟩
  refine ⟨P,u.parametrization,u.step,u.product,S.base,funext u.level,?_⟩
  change u.step.glue.old ∘ S.F.map = _
  rw [S.base]
  exact funext u.bottom

private theorem Cut.upperOpen (c : Cut L R C) :
    c.j '' (range R.incoming.map)ᶜ = (range c.i)ᶜ := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ ⟨w,hw⟩
    obtain ⟨z,_,hz⟩ := (c.meet _ _).mp hw
    exact hy ⟨z,hz⟩
  intro hx
  obtain ⟨y,rfl⟩ := (c.cases x).resolve_left hx
  refine ⟨y,?_,rfl⟩
  rintro ⟨z,rfl⟩
  exact hx ⟨_,c.link z⟩


private theorem insertStep {P : Cobordism M M} {D : Cobordism A M}
    (c : Cut L R C) (r : Cut L P D) {b : Framing M i j}
    (s : Step P.outgoing R.outgoing b) (bot : s.glue.old ∘ P.incoming.map = R.incoming.map)
    {o : D.W.X → C.W.X} (eo : IsEmbedding o) (ol : o ∘ r.i = c.i)
    (op : o ∘ r.j = c.j ∘ s.glue.old)
    (om : ∀ x, matchesAt (charts D.W.smooth) (charts C.W.smooth) o (r.i x)) :
    ∃ a : Attachment D.W C.W (r.j ∘ P.outgoing.map ∘ b.a), a.old = o ∧
      Disjoint (o '' range D.incoming.map) a.rounding.zone := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := D.W.smooth.topologicalManifold.hausdorff
  let := R.compact
  let := P.compact
  let := L.compact
  let := D.compact
  have ej := compactEmbedding (X := R.W) (Y := C.W) R.compact (paramEmb c.right)
  have er := compactEmbedding (X := P.W) (Y := D.W) P.compact (paramEmb r.right)
  have noBlock (p) : s.glue.block p ∉ range R.incoming.map := by
    rintro ⟨z,e⟩
    obtain ⟨w,hw,_⟩ := (s.glue.meet _ _).mp ((congrFun bot z).trans e)
    exact disjoint_left.mp (sepMaps P) (mem_range_self z) ⟨_,hw⟩
  have noOld (y) (h : y ∉ range P.incoming.map) : s.glue.old y ∉ range R.incoming.map := by
    rintro ⟨z,e⟩
    exact h ⟨z,s.glue.oldEmb.injective ((congrFun bot z).trans e)⟩
  let v := c.j ∘ s.glue.block
  have ev := ej.comp s.glue.blockEmb
  have meet (x p) : o x = v p ↔ ∃ z, (r.j ∘ P.outgoing.map ∘ b.a) z = x ∧ wall z = p := by
    constructor
    · intro h
      rcases r.cases x with ⟨y,rfl⟩|⟨y,rfl⟩
      · obtain ⟨z,_,hz⟩ := (c.meet _ _).mp ((congrFun ol y).symm.trans h)
        exact (noBlock p ⟨z,hz⟩).elim
      obtain ⟨z,hz,hp⟩ := (s.glue.meet _ _).mp
        (ej.injective ((congrFun op y).symm.trans h))
      exact ⟨z,congrArg r.j hz,hp⟩
    rintro ⟨z,rfl,rfl⟩
    exact (congrFun op _).trans (congrArg c.j ((s.glue.meet _ _).mpr ⟨z,rfl,rfl⟩))
  have qm : IsQuotientMap (Sum.elim o v) := by
    have co := eo.continuous.sumElim ev.continuous
    apply co.isClosedMap.isQuotientMap co
    intro z
    rcases c.cases z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨.inl (r.i x),congrFun ol x⟩
    obtain ⟨x|p,rfl⟩ := s.glue.quotientMap.surjective y
    · exact ⟨.inl (r.j x),congrFun op x⟩
    exact ⟨.inr p,rfl⟩
  let t : Pushout D.W C.W (r.j ∘ P.outgoing.map ∘ b.a) := ⟨o,v,eo,ev,meet,qm⟩
  have opened : IsOpen (r.j '' (range P.incoming.map)ᶜ) := by
    rw [r.upperOpen]
    exact (isCompact_range (compactEmbedding (X := L.W) (Y := D.W)
      L.compact (paramEmb r.left)).continuous).isClosed.isOpen_compl
  let := M.closed.1
  let := P.W.smooth.topologicalManifold.hausdorff
  have hp : Reorder.Germs.Patch P.W D.W r.j (range P.incoming.map)ᶜ :=
    ⟨er,(isCompact_range (faceEmb P.incoming).continuous).isClosed.isOpen_compl,opened,
      fun _ _ _ _ g x _ => paramPlots (paramEmb r.right) er g x⟩
  let ins : Reorder.Insertion s.glue t c.j := by
    refine ⟨(range P.incoming.map)ᶜ,hp.src,?_,?_,er,opened,hp.plots,
      fun _ h => hp.boundary_iff h,(range R.incoming.map)ᶜ,noOld,?_,ej,?_,
      fun _ _ _ _ g x _ => paramPlots (paramEmb c.right) ej g x,
      congrFun op,fun _ => rfl,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact disjoint_right.mp (sepMaps P) (mem_range_self _)
    · rintro _ ⟨z,rfl⟩ ⟨x,hx⟩
      have bd : s.glue.rounding.left z ∈ boundary P.W.smooth :=
        hx ▸ (P.incoming.incl x).property
      exact disjoint_left.mp (sepMaps P) ⟨x,hx⟩ (rimSide s z bd)
    · rintro _ ⟨p,rfl⟩; exact noBlock p
    · rw [c.upperOpen]
      exact (isCompact_range (compactEmbedding (X := L.W) (Y := C.W)
        L.compact (paramEmb c.left)).continuous).isClosed.isOpen_compl
    intro x h
    rw [r.upperOpen,notMem_compl_iff] at h
    obtain ⟨y,rfl⟩ := h
    exact om y
  refine ⟨ins.attachment,rfl,?_⟩
  change Disjoint _ ins.rounding.zone
  rw [ins.zone,← range_comp,← r.base,← Function.comp_assoc,ol,c.base]
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,_,e⟩
  obtain ⟨z,hz,_⟩ := (c.meet _ _).mp ((congrFun c.base x).trans e.symm)
  exact disjoint_left.mp (sepMaps L) (mem_range_self x) ⟨z,hz⟩


private theorem absorbProduct {P : Cobordism M M} {D : Cobordism A M}
    (r : Cut L P D) {w : M.X × unitInterval → P.W.X} (hw : initialProduct M P.W w)
    (lo : P.incoming.map = fun x => w (x,0)) (hi : P.outgoing.map = fun x => w (x,1)) :
    ∃ e : L.W.X ≃ₜ D.W.X, IsDiffeomorphism L.W.smooth D.W.smooth e ∧
      e ∘ L.outgoing.map = D.outgoing.map ∧ e ∘ L.incoming.map = D.incoming.map := by
  let := L.compact
  let := M.closed.1
  have er := compactEmbedding (X := P.W) (Y := D.W) P.compact (paramEmb r.right)
  have prod (z : M.X × unitInterval) (t : unitInterval) :
      w z ∈ range (fun x => w (x,t)) ↔ z.2 = t := by
    constructor
    · rintro ⟨x,h⟩; exact congrArg Prod.snd (hw.1.1.injective h.symm)
    intro h; exact ⟨z.1,congrArg w (Prod.ext rfl h.symm)⟩
  let S : Layer L.W D.W M := by
    refine ⟨r.i,L.outgoing.incl,L.outgoing.components,
      ⟨(faceParam L.outgoing).sm,(faceParam L.outgoing).inj,(faceParam L.outgoing).imm,
        (faceEmb L.outgoing).toHomeomorph,fun _ => rfl⟩,r.left,r.j ∘ w,er.comp hw.1.1.toIsEmbedding,
      ?_,?_,?_,?_,?_⟩
    · intro z n s g x h
      exact (hw.1.2 z n s g x h).trans (paramPlots (paramEmb r.right) er (w ∘ g) x)
    · intro x
      exact (congrArg r.j (congrFun lo x).symm).trans (r.link x).symm
    · intro z
      rw [← prod z 0,← lo]
      constructor
      · rintro ⟨x,h⟩
        obtain ⟨y,_,hy⟩ := (r.meet _ _).mp h
        exact ⟨y,hy⟩
      rintro ⟨x,h⟩
      exact ⟨_,(r.meet _ _).mpr ⟨x,rfl,h⟩⟩
    · rw [range_comp,hw.2.range_eq,image_univ,union_comm,r.cover]
    intro z
    rw [← prod z 1,← hi,endsRange,← r.top,range_comp]
    constructor
    · rintro (⟨x,h⟩|⟨x,hx,e⟩)
      · obtain ⟨y,hy,_⟩ := (r.meet _ _).mp ((congrFun r.base x).trans h)
        exact (disjoint_left.mp (sepMaps L) (mem_range_self x) ⟨y,hy⟩).elim
      exact er.injective e ▸ hx
    exact fun h => .inr ⟨_,h,rfl⟩
  have ex : Extension L.outgoing D.outgoing r.i :=
    .strip D.outgoing S (fun _ => rfl) (fun x =>
      (congrArg r.j (congrFun hi x).symm).trans (congrFun r.top x))
  obtain ⟨e,he,top,fix⟩ := JointTopology.Surgery.Strip.absorb
    JointTopology.Surgery.Strip.signedExistence ex
  refine ⟨asHomeo (X := L.W) (Y := D.W) he,he,top,funext fun x => ?_⟩
  exact (fix _ (by rw [show r.i (L.incoming.map x) = _ from congrFun r.base x]
                   exact (D.incoming.incl x).property)).trans (congrFun r.base x)


theorem absorbTrace (d : ℕ) : AbsorbTrace.{u} d := by
  intro A M B L R C i j b u c
  obtain ⟨P,w,s,hw,lo,hi,bot⟩ := unpackTrace u
  obtain ⟨V,inc,patch⟩ := Reorder.Germs.oldPatch P s.glue
    ((sepMaps P).mono_right (range_comp_subset_range _ _))
  obtain ⟨D,r,o,eo,ol,op,om⟩ := enlarge (P := P) c patch inc bot
  obtain ⟨a,ha,away⟩ := insertStep c r s bot eo ol op om
  obtain ⟨e,he,top,base⟩ := absorbProduct r hw lo hi
  have pull := pullAttachment (X := L.W) (Y := D.W) e he a
  have eq : (⇑e.symm) ∘ r.j ∘ P.outgoing.map ∘ b.a = L.outgoing.map ∘ b.a := by
    funext z
    exact (congrArg e.symm ((congrFun r.top (b.a z)).trans
      (congrFun top (b.a z)).symm)).trans (e.symm_apply_apply _)
  rw [eq] at pull
  obtain ⟨g,hg,zg⟩ := pull
  have im : g.old '' range L.incoming.map = o '' range D.incoming.map := by
    rw [hg,ha,image_comp,← range_comp,base]
  refine ⟨g,?_,by rw [im,zg]; exact away⟩
  rw [im,← range_comp,← r.base,← Function.comp_assoc,ol,c.base]

end Absorption

theorem existence : existenceType.{u} := existenceOfAbsorb absorbTrace

end IndexGeometry.TOP08.HandleOrder
