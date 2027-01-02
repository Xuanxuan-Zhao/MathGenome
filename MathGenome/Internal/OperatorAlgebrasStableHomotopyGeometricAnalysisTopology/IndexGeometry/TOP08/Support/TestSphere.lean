import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestOldExterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestLongitudeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestUpperInjection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestSpanningChart
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestMarkedBirth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_8_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Data.Finset.Card

namespace IndexGeometry.TOP08.TestSphere

variable {V E : Type*} [DecidableEq V]

/-- The vertices in s are the still isolated balls. Each tube joins one of them
to the component already absorbed into the incoming collar. Edges are labelled
by actual handles, so parallel tubes are allowed. -/
inductive Schedule (ends : E → V → V → Prop) : Finset V → List E → Prop
  | done : Schedule ends ∅ []
  | step {s : Finset V} {x y : V} {e : E} {es : List E}
      (hx : x ∈ s) (hy : y ∉ s) (h : ends e x y)
      (tail : Schedule ends (s.erase x) es) : Schedule ends s (e :: es)

/-- Connectedness in cut form produces a rooted spanning tree in contraction order.
The relation records either ordering of the two feet of each tube. -/
theorem spanningSchedule (ends : E → V → V → Prop)
    (feet : ∀ e x y u v, ends e x y → ends e u v → u = x ∨ u = y)
    (root : V)
    (connected : ∀ s : Finset V, root ∉ s → s.Nonempty →
      ∃ e x y, x ∈ s ∧ y ∉ s ∧ ends e x y)
    (s : Finset V) (hr : root ∉ s) :
    ∃ es : List E, Schedule ends s es ∧ es.Nodup ∧ es.length = s.card ∧
      ∀ e ∈ es, ∃ x y, x ∈ s ∧ ends e x y := by
  induction s using Finset.eraseInduction with
  | H s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨e,x,y,hx,hy,h⟩ := connected s hr hn
      obtain ⟨es,hs,hd,hl,hmem⟩ := ih x hx (fun a => hr (Finset.mem_of_mem_erase a))
      refine ⟨e :: es, .step hx hy h hs, List.nodup_cons.mpr ⟨?_,hd⟩, ?_, ?_⟩
      · intro he
        obtain ⟨u,v,hu,h'⟩ := hmem e he
        obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
        exact (feet e x y u v h h').elim hne (fun eq => hy (eq ▸ hu))
      · rw [List.length_cons, hl, Finset.card_erase_add_one hx]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨x,y,hx,h⟩
        obtain ⟨u,v,hu,h'⟩ := hmem a ha
        exact ⟨u,v,Finset.mem_of_mem_erase hu,h'⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨[], .done, by simp, by simp, by simp⟩

/-- Correct a preliminary longitude by a loop lying entirely in the old exterior.
The correction is appended at its basepoint and leaves the crossing arc intact. -/
theorem correctLongitude {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    (i : C(X,W)) (x : X) (onto : Function.Surjective (FundamentalGroup.map i x))
    (p : Path (i x) (i x)) :
    ∃ a : Path x x, (p.trans (a.map i.continuous)).Homotopic (Path.refl (i x)) := by
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  obtain ⟨b,hb⟩ := onto g⁻¹
  obtain ⟨a,ha⟩ := Quotient.exists_rep (FundamentalGroup.toPath b)
  refine ⟨a,Path.Homotopic.Quotient.exact ?_⟩
  have eq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) = b :=
    congrArg FundamentalGroup.fromPath ha
  have hh : FundamentalGroup.map i x (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk a)) * g = 1 := by
    rw [eq,hb,inv_mul_cancel]
  exact congrArg FundamentalGroup.toPath hh


noncomputable section
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology
universe u
variable {d k j r n m : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
  {g : Rel C} {A : Set (Sheet C k j)} {B : Set (Sheet C j k)}

theorem layerOfBatch (L : Batch H k a b n g) (dim : k+j = d+1) :
    ∃ A B, Layer H k j a b n g A B := by
  induction L with
  | @single a b q P =>
    have e : q = j := Nat.add_left_cancel (P.dim.trans dim.symm)
    subst q
    exact ⟨_,_,.one P⟩
  | join _ _ apart l h =>
    obtain ⟨_,_,left⟩ := l
    obtain ⟨_,_,right⟩ := h
    exact ⟨_,_,.join left right apart⟩

-- Reuse the layer facts proved for the longitude, also for arbitrary indices.
open private Longitude.layerLevels Longitude.layerUnique Longitude.freeOutside
  Longitude.freeSeparate Longitude.freeCover from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestLongitudeCore

theorem layerLevels (L : Layer H k j a b n g A B) :
    ∀ x y, g x y → x ∈ level H.h a ∧ y ∈ level H.h b :=
  Longitude.layerLevels L

/-- Empty layers can occur at either end of a composite. They make
no change to its graph on the other batch. -/
theorem layerBatch (L : Layer H k j a b n g A B) :
    (n = 0 ∧ b = a ∧ g = fun x y => x ∈ level H.h a ∧ x = y) ∨
    Batch H k a b n g := by
  induction L with
  | empty => exact .inl ⟨rfl,rfl,rfl⟩
  | one P => exact .inr (.single P)
  | @join a b c n m g h A B D E L R apart l t =>
    rcases l with ⟨rfl,rfl,rfl⟩ | l
    · have eq : (fun x z => ∃ y, (x ∈ level H.h b ∧ x = y) ∧ h y z) = h := by
        funext x z
        exact propext ⟨by rintro ⟨y,⟨_,rfl⟩,e⟩; exact e,
          fun e => ⟨x,⟨(layerLevels R x z e).1,rfl⟩,e⟩⟩
      rw [eq,Nat.zero_add]
      exact t
    rcases t with ⟨rfl,rfl,rfl⟩ | t
    · have eq : (fun x z => ∃ y, g x y ∧ y ∈ level H.h c ∧ y = z) = g := by
        funext x z
        exact propext ⟨by rintro ⟨y,e,_,rfl⟩; exact e,
          fun e => ⟨z,e,(layerLevels L x z e).2,rfl⟩⟩
      rw [eq]
      exact .inr l
    exact .inr (.join l t apart)

theorem layerSize (L : Layer H k j a b n g A B) :
    (n = 0 ∧ A = ∅ ∧ B = ∅) ∨ (0 < n ∧ k+j = d+1) := by
  induction L with
  | empty => exact .inl ⟨rfl,rfl,rfl⟩
  | one P => exact .inr ⟨Nat.one_pos,P.dim⟩
  | join _ _ _ l t =>
    rcases l with ⟨rfl,rfl,rfl⟩ | ⟨p,e⟩
    · rcases t with ⟨rfl,rfl,rfl⟩ | ⟨p,e⟩
      · left; simp
      exact .inr ⟨by omega,e⟩
    exact .inr ⟨by omega,e⟩

theorem crossOnce (P : Piece H a b k (j+1)) (Q : Piece H b c (k+1) j) :
    Cross P.free Q.foot ↔ Once P Q := Iff.rfl

theorem standardDisk {T : Sheet C (k+1) (r+1)} (s : Standard H b T) :
    ∃ D : Disk (k+1) → level H.h b, IsEmbedding D ∧
      (∀ z, matchesAt (ambient Subtype.val) (plotsOn C _) D z) ∧
      ∀ x : HandleData.Sphere (k+1), (D ⟨x.val,x.property.le⟩).val = axis T x := by
  obtain ⟨φ,L,chart,h⟩ := s
  let i : Disk (k+1) → V (k+1) × V r := fun z => (z.val,0)
  have ei : IsEmbedding i := IsEmbedding.of_comp (by unfold i; fun_prop)
    continuous_fst IsEmbedding.subtypeVal
  refine ⟨φ ∘ i,chart.1.toIsEmbedding.comp ei,?_,?_⟩
  · intro z n U f x hx
    refine Iff.trans ?_ (chart.2 (i z) n U (i ∘ f) x (congrArg i hx))
    constructor
    · rintro ⟨O,o,m,l,d,e⟩
      refine ⟨O,o,m,fun y => (l y,0),d.prodMk contDiffOn_const,?_⟩
      filter_upwards [e] with y ey
      exact Prod.ext ey rfl
    rintro ⟨O,o,m,l,d,e⟩
    refine ⟨O,o,m,fun y => (l y).1,d.fst,?_⟩
    filter_upwards [e] with y ey
    exact congrArg Prod.fst ey
  intro x
  simpa [axis,i] using (h.self_of_nhds x).symm


theorem batchDim (L : Batch H k a b n g) : k ≤ d+1 := by
  induction L with
  | single P => exact (Nat.le_add_right _ _).trans_eq P.dim
  | join _ _ _ l _ => exact l

/-- Read the lowest two batches of an ordered presentation, including a
missing successor index. No hypothesis about the positions of the handles
is needed beyond the separation already in Batch. -/
theorem readWindow {xs : List SideMorse.Group}
    (low : Batch H k 0 b n g) (tail : Runs H b 1 xs)
    (order : Sorted ((k,n)::xs)) (dim : k + (j+1) = d+1) :
    ∃ W : Window H k j, W.n = n ∧ W.b = b ∧ W.lower = g ∧
      (xs = (k+1,W.m)::W.tail ∨ (W.m = 0 ∧ xs = W.tail)) := by
  obtain ⟨A,B,L⟩ := layerOfBatch low dim
  obtain ⟨lt,ord⟩ := List.pairwise_cons.mp order
  by_cases gap : ∀ x ∈ xs, k+1 < x.1
  · exact ⟨⟨b,b,n,0,g,_,A,B,∅,∅,xs,L,.empty _,tail,ord,gap⟩,rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩
  cases tail with
  | nil => exact False.elim (gap (by simp))
  | @cons a b c i m h ys M R =>
    obtain ⟨lt',ord'⟩ := List.pairwise_cons.mp ord
    have e : i = k+1 := by
      have p : k < i := lt _ (List.mem_cons_self ..)
      by_contra ne
      apply gap
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact show k+1 < i by omega
      have t : i < x.1 := lt' x mem
      omega
    subst i
    obtain ⟨D,E,U⟩ := layerOfBatch M (show (k+1)+j = d+1 by omega)
    exact ⟨⟨_,_,n,m,g,h,A,B,D,E,ys,L,U,R,ord',lt'⟩,rfl,rfl,rfl,.inl rfl⟩

/-- An edge across the cut has no foot on any of the other remaining balls.
This form makes injectivity of the selected tube labels immediate. -/
def CutEdges (W : Window H 0 d) : Prop :=
  ∀ S : Set (Sheet C (d+1) 0), S ⊆ W.faces → S.Nonempty →
    ∃ F ∈ S, ∃ e ∈ W.nextFeet, ∃ s t, axis e s ∈ range F ∧
      (∀ G ∈ S, axis e t ∉ range G) ∧
      (∀ G ∈ S, G ≠ F → ∀ u, axis e u ∉ range G)

theorem treeFromCuts (W : Window H 0 d) (finite : W.faces.Finite)
    (size : W.faces.ncard = W.n) (cut : CutEdges W) : Tree W := by
  suffices aux : ∀ n (S : Set (Sheet C (d+1) 0)), S ⊆ W.faces → S.ncard = n →
      ∃ (balls : Fin n → Sheet C (d+1) 0) (edges : Fin n → Sheet C 1 d),
        range balls = S ∧ Function.Injective balls ∧
        range edges ⊆ W.nextFeet ∧ Function.Injective edges ∧
        ∀ i, ∃ s t, axis (edges i) s ∈ range (balls i) ∧
          ∀ l, i ≤ l → axis (edges i) t ∉ range (balls l) from
    aux W.n W.faces Subset.rfl size
  intro n
  induction n with
  | zero =>
    intro S sub h
    rw [(Set.ncard_eq_zero (finite.subset sub)).mp h]
    exact ⟨Fin.elim0,Fin.elim0,by simp,Function.injective_of_subsingleton _,
      by simp,Function.injective_of_subsingleton _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro S sub h
    have hn : S.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e
      simp [e] at h)
    obtain ⟨F,hF,e,he,s,t,hs,ht,away⟩ := cut S sub hn
    obtain ⟨balls,edges,hb,ib,hm,im,step⟩ :=
      ih (S \ {F}) (sdiff_subset.trans sub) (by rw [ncard_sdiff_singleton_of_mem hF,h]; rfl)
    have mem (i) : balls i ∈ S \ {F} := hb ▸ mem_range_self i
    have fresh : e ∉ range edges := by
      rintro ⟨i,rfl⟩
      obtain ⟨u,_,hu,_⟩ := step i
      exact away _ (mem i).1 (mem i).2 u hu
    refine ⟨Fin.cons F balls,Fin.cons e edges,?_,Fin.cons_injective_of_injective ?_ ib,
      ?_,Fin.cons_injective_of_injective fresh im,?_⟩
    · rw [Fin.range_cons,hb,insert_sdiff_singleton,insert_eq_of_mem hF]
    · rw [hb]; simp
    · rw [Fin.range_cons]; exact insert_subset he hm
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      refine ⟨s,t,hs,fun l _ => ht _ ?_⟩
      cases l using Fin.cases with
      | zero => simpa using hF
      | succ l => simpa using (mem l).1
    | succ i =>
      simp only [Fin.cons_succ]
      obtain ⟨u,v,hu,hv⟩ := step i
      refine ⟨u,v,hu,fun l hl => ?_⟩
      cases l using Fin.cases with
      | zero => exact False.elim ((not_le_of_gt (Fin.succ_pos i)) hl)
      | succ l => simpa using hv l (Fin.succ_le_succ_iff.mp hl)


theorem layerUnique (L : Layer H k j a b n g A B) :
    (∀ x y z, g x y → g x z → y = z) ∧ (∀ x y z, g x z → g y z → x = y) :=
  Longitude.layerUnique L

theorem freeOutside (L : Layer H k j a b n g A B) :
    ∀ F ∈ B, ∀ p, F p ∈ level H.h b ∧ ¬ ∃ x, g x (F p) :=
  Longitude.freeOutside L

theorem freeSeparate (L : Layer H k j a b n g A B) :
    ∀ F ∈ B, ∀ G ∈ B, ∀ p q, F p = G q → F = G :=
  Longitude.freeSeparate L

/-- No face is lost in transport across a later disjoint batch. -/
theorem freeCount (L : Layer H k j a b n g A B) (p : Wall j k) :
    B.Finite ∧ B.ncard = n := by
  classical
  induction L with
  | empty => simp
  | one => simp
  | @join a b c n m g h A B D E L R apart l t =>
    have existsOut (F : B) (x) : ∃ z, h (F.val x) z := by
      obtain ⟨mem,miss⟩ := freeOutside L F.val F.property x
      exact (apart _ mem).resolve_left miss
    choose out ho using existsOut
    have inj : Function.Injective out := by
      intro F G eq
      apply Subtype.ext
      funext x
      exact (layerUnique R).2 _ _ _ (ho F x) (by rw [eq]; exact ho G x)
    have image : {f | ∃ e ∈ B, Through h e f} = range out := by
      ext f
      constructor
      · rintro ⟨e,he,hf⟩
        exact ⟨⟨e,he⟩,funext fun x => (layerUnique R).1 _ _ _ (ho ⟨e,he⟩ x) (hf x)⟩
      rintro ⟨e,rfl⟩
      exact ⟨e.val,e.property,ho e⟩
    have dis : Disjoint E (range out) := by
      apply disjoint_left.mpr
      rintro _ he ⟨e,rfl⟩
      exact (freeOutside R _ he p).2 ⟨_,ho e p⟩
    let := l.1.to_subtype
    have fin := finite_range out
    rw [image]
    refine ⟨t.1.union fin,?_⟩
    rw [ncard_union_eq dis t.1 fin,t.2,← image_univ,ncard_image_of_injective _ inj,
      ncard_univ,Nat.card_coe_set_eq,l.2,Nat.add_comm]


theorem treeOfCrossing (W : Window H 0 d)
    (crossing : ∀ S : Set (Sheet C (d+1) 0), S ⊆ W.faces → S.Nonempty →
      ∃ e ∈ W.nextFeet, ∃ s t, (∃ F ∈ S, axis e s ∈ range F) ∧
        ∀ G ∈ S, axis e t ∉ range G) : Tree W := by
  let v : HandleData.Sphere (d+1) := ⟨EuclideanSpace.single 0 (1 : ℝ),by simp⟩
  obtain ⟨fin,card⟩ := freeCount W.low (v,Crossing.disk 0)
  apply treeFromCuts W fin card
  intro S sub hn
  obtain ⟨e,he,s,t,⟨F,hF,p,hp⟩,ht⟩ := crossing S sub hn
  refine ⟨F,hF,e,he,s,t,⟨p,hp⟩,ht,?_⟩
  have ne : s ≠ t := fun h => ht _ hF ⟨p,h ▸ hp⟩
  intro G hG diff u hu
  rcases NoMinima.spherePair s t ne u with rfl|rfl
  · obtain ⟨q,hq⟩ := hu
    exact diff (freeSeparate W.low _ (sub hG) _ (sub hF) q p (hq.trans hp.symm))
  exact ht G hG hu

/-- The side model includes every closed collared cobordism with the
same total space, ends, and collar maps. -/
def voidLevel (d : ℕ) : Closed.{u} d where
  X := ULift.{u} Empty
  kind := .euclidean
  smooth := {
    topologicalManifold := ⟨inferInstance,inferInstance,∅,fun x => isEmptyElim x⟩
    smoothStructure := ⟨univ,⟨fun x => isEmptyElim x,fun c _ _ _ =>
      isEmptyElim (c.symm ⟨0,mem_univ _⟩)⟩,fun _ _ h => eq_univ_of_univ_subset h⟩ }
  closed := ⟨inferInstance,Set.eq_empty_of_isEmpty _⟩

def closedRegion {A B : Closed.{u} d} {D : Cobordism A B} (J : Collared D) :
    Region.{u} d where
  W := D.W
  S := voidLevel (d-1)
  dim := fun ⟨x⟩ => isEmptyElim (show ULift.{u} Empty from x)
  side p := isEmptyElim (show ULift.{u} Empty from p.1.1)
  chart := by
    let : IsEmpty (voidLevel.{u} (d-1)).X := inferInstanceAs (IsEmpty (ULift.{u} Empty))
    exact ⟨IsOpenEmbedding.of_isEmpty _,fun x => isEmptyElim x⟩
  compact := by
    let : IsEmpty (voidLevel.{u} (d-1)).X := inferInstanceAs (IsEmpty (ULift.{u} Empty))
    let := D.compact
    intro r
    rw [Set.eq_empty_of_isEmpty {p : ((voidLevel.{u} (d-1)).X × Radius) × unitInterval |
      p.1.2.val < r.val},image_empty,compl_empty]
    exact isCompact_univ
  escape := fun _ _ => ⟨⟨1/2,by constructor <;> norm_num⟩,fun p =>
    isEmptyElim (show ULift.{u} Empty from p.1.1)⟩
  A := A.toBody
  B := B.toBody
  leftClosed := A.closed.2
  rightClosed := B.closed.2
  lo := D.incoming.map
  hi := D.outgoing.map
  left := J.left
  right := J.right
  apart := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact disjoint_left.mp D.separate (mem_range_self x) ⟨y,Subtype.ext hy⟩
  ends := by
    ext x
    constructor
    · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
      · exact (D.incoming.incl p).property
      exact (D.outgoing.incl p).property
    intro hx
    have m : (⟨x,hx⟩ : boundary D.W.smooth) ∈ range D.incoming.incl ∪ range D.outgoing.incl :=
      D.cover.symm ▸ mem_univ _
    rcases m with ⟨p,hp⟩|⟨p,hp⟩
    · exact .inl ⟨p,congrArg Subtype.val hp⟩
    exact .inr ⟨p,congrArg Subtype.val hp⟩
  bottom p := isEmptyElim (show ULift.{u} Empty from p.1)
  top p := isEmptyElim (show ULift.{u} Empty from p.1)
  corners := ⟨⟨1/2,by constructor <;> norm_num⟩,fun p =>
    isEmptyElim (show ULift.{u} Empty from p.1)⟩


/-- Every family in the common exterior sweeps out a homotopy in W.
Use the parametrized outer cylinders themselves so no global choice of
a gradient flow near critical points is involved. -/
theorem throughHomotopy {X : Type*} [TopologicalSpace X]
    (L : Layer H k j a b n g A B) (f : C(X,C.W.X)) (y : X → C.W.X)
    (along : Through g f y) :
    ∃ hy : Continuous y, ContinuousMap.Homotopic f ⟨y,hy⟩ := by
  induction L generalizing f y with
  | empty =>
    have e : ⇑f = y := funext fun x => (along x).2
    subst y
    exact ⟨f.continuous,.refl f⟩
  | @one a b P =>
    let lo : Icc a b := ⟨a,le_rfl,P.interval.2.1.le⟩
    let hi : Icc a b := ⟨b,P.interval.2.1.le,le_rfl⟩
    let u : X → ↥(level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1}) :=
      fun x => ⟨f x,(layerLevels (.one P) _ _ (along x)).1,
        fun ⟨w,_,e⟩ => (along x).1 ⟨w,e⟩⟩
    have hu : Continuous u := f.continuous.subtype_mk _
    have e (x) : P.outer (u x,hi) = y x := by
      obtain ⟨p,hp,ht,eq⟩ := (along x).2.2
      exact (congrArg P.outer (Prod.ext (Subtype.ext hp.symm) (Subtype.ext ht.symm))).trans eq
    have hy : Continuous y := by
      rw [← funext e]
      exact P.exterior.1.continuous.comp (hu.prodMk continuous_const)
    refine ⟨hy,⟨⟨⟨fun p => P.outer (u p.2,Icc.convexComb lo hi p.1),?_⟩,?_,?_⟩⟩⟩
    · exact P.exterior.1.continuous.comp ((hu.comp continuous_snd).prodMk
        ((Icc.continuous_convexComb lo hi).comp continuous_fst))
    · intro x
      change P.outer (u x,Icc.convexComb lo hi 0) = f x
      rw [Icc.convexComb_zero]
      exact P.start _ rfl
    intro x
    change P.outer (u x,Icc.convexComb lo hi 1) = y x
    rw [Icc.convexComb_one,e]
  | join _ _ _ l t =>
    unfold Through at along
    choose z hz using along
    obtain ⟨cz,p⟩ := l f z (fun x => (hz x).1)
    obtain ⟨cy,q⟩ := t ⟨z,cz⟩ y (fun x => (hz x).2)
    exact ⟨cy,p.trans q⟩

theorem axisContinuous {F : Sheet C k j} (h : Marked H b F) :
    Continuous (axis F) :=
  h.1.continuous.comp (continuous_id.prodMk continuous_const)

theorem testNullInTotal {W : Window H k (r+1)} {F : Sheet C (r+2) k} (T : Test W F) :
    ∃ x : C.W.X, ContinuousMap.Homotopic
      (⟨axis T.early,axisContinuous T.marked⟩ : C(HandleData.Sphere (k+1),C.W.X))
      (ContinuousMap.const _ x) := by
  obtain ⟨_,h⟩ := throughHomotopy W.high ⟨axis T.early,axisContinuous T.marked⟩
    (axis T.late) (fun x => T.carried (x,Crossing.disk 0))
  obtain ⟨φ,L,chart,t⟩ := T.trivial
  refine ⟨(φ (0,0)).val,h.trans ⟨⟨⟨fun p => (φ ((1-p.1.val) • p.2.val,0)).val,?_⟩,?_,?_⟩⟩⟩
  · exact continuous_subtype_val.comp (chart.1.continuous.comp
      (Continuous.prodMk (by fun_prop) continuous_const))
  · intro x
    change (φ ((1-(0 : unitInterval).val) • x.val,0)).val = axis T.late x
    simpa [axis] using (t.self_of_nhds x).symm
  intro x
  change (φ ((1-(1 : unitInterval).val) • x.val,0)).val = (φ (0,0)).val
  simp


@[simp] theorem count_nil (i : ℕ) : count [] i = 0 := rfl

@[simp] theorem count_cons (x : SideMorse.Group) (xs : List SideMorse.Group) (i : ℕ) :
    count (x :: xs) i = (if i = x.1 then x.2 else 0) + count xs i := by
  by_cases e : i = x.1
  · simp [count,e]
  simp [count,e,Ne.symm e]

theorem count_vanish {xs : List SideMorse.Group} (i : ℕ) (h : ∀ x ∈ xs, i < x.1) :
    count xs i = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_cons,ite_eq_right (h x (List.mem_cons_self ..)).ne,
      ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)),zero_add]

theorem runsHead {xs : List SideMorse.Group} (h : Runs H a c ((k,n)::xs)) :
    ∃ b g, Batch H k a b n g ∧ Runs H b c xs := by
  cases h with
  | cons l t => exact ⟨_,_,l,t⟩

theorem lowestZero {xs : List SideMorse.Group} (p : Ordered H xs) (pos : 0 < count xs 0) :
    ∃ W : Window H 0 d, W.n = count xs 0 ∧ W.m = count xs 1 ∧
      ∀ i, 2 ≤ i → count W.tail i = count xs i := by
  obtain ⟨p,ord⟩ := p
  rcases p with run|⟨rfl,_⟩
  · cases xs with
    | nil => exact (Nat.lt_irrefl 0 pos).elim
    | cons x ys =>
        obtain ⟨k,n⟩ := x
        obtain ⟨b,g,L,R⟩ := runsHead run
        have lt : ∀ x ∈ ys, k < x.1 := (List.pairwise_cons.mp ord).1
        have eq : k = 0 := by
          by_contra ne
          have p0 : 0 < k := Nat.pos_of_ne_zero ne
          rw [count_cons,ite_eq_right (show 0 ≠ (k,n).1 from Ne.symm ne),
            count_vanish 0 (fun x hx => p0.trans (lt x hx))] at pos
          exact (Nat.lt_irrefl 0 pos)
        subst k
        obtain ⟨W,wn,_,_,e⟩ := readWindow L R ord (show 0 + (d+1) = d+1 by omega)
        refine ⟨W,by rw [count_cons,count_vanish 0 lt]; simp [wn],?_,?_⟩
        · have h := count_vanish 1 W.large
          rcases e with rfl|⟨hm,rfl⟩
          · simp [h]
          simp [hm,h]
        intro i hi
        rcases e with rfl|⟨_,rfl⟩ <;> simp [show i ≠ 0 by omega,show i ≠ 1 by omega]
  exact (Nat.lt_irrefl 0 pos).elim

theorem runFromLayer (L : Layer H k j a b n g A B) :
    ∃ xs, Runs H a b xs ∧ ∀ i, count xs i = if i = k then n else 0 := by
  rcases layerBatch L with ⟨rfl,rfl,_⟩|h
  · exact ⟨[],.nil _,by simp⟩
  exact ⟨[(k,n)],.cons h (.nil _),by simp⟩

/-- Gluing across the regular slab produced by either cancellation.
The regular slab is allowed to be initial, terminal, or the whole region. -/
def OrderGap (C : Region.{u} d) : Prop :=
  ∀ (H : Height C) (a b : ℝ) (xs ys : List SideMorse.Group),
    Runs H 0 a xs → a < b → regular C H.h a b → Runs H b 1 ys →
    ∃ K : Height C, ∃ zs, Ordered K zs ∧ ∀ i, count zs i = count xs i + count ys i

theorem exposedCount (glue : OrderGap C) {W : Window H k (r+1)}
    {F : Sheet C (r+2) k} {T : Test W F} (move : Exposed T) :
    ∃ K : Height C, ∃ ys, Ordered K ys ∧ ∀ i,
      count ys i = count W.tail i + (if i = k then W.n - 1 else 0) +
        (if i = k+1 then W.m else 0) + (if i = k+2 then 1 else 0) := by
  obtain ⟨J,a,b,c,P,Q,xs,ys,left,right,l,r',_,⟨K,_,reg,_,_,_,pre,post,_⟩,_⟩ := move
  obtain ⟨M,zs,o,h⟩ := glue K a c xs ys (pre xs left)
    (P.interval.2.1.trans Q.interval.2.1) reg (post ys right)
  exact ⟨M,zs,o,fun i => by rw [h,l,r']; omega⟩

theorem appendCounts {xs ys : List SideMorse.Group} (l : Runs H a b xs)
    (t : Runs H b c ys) : ∃ zs, Runs H a c zs ∧ ∀ i, count zs i = count xs i + count ys i := by
  induction l with
  | nil => exact ⟨ys,t,by simp⟩
  | cons L _ ih =>
    obtain ⟨zs,z,h⟩ := ih t
    exact ⟨_ , .cons L z, by simp [h,add_assoc]⟩


theorem rootStepCount (glue : OrderGap C) (W : Window H 0 d) (step : RootStep W) :
    ∃ K : Height C, ∃ ys, Ordered K ys ∧ count ys 0 + 1 = W.n ∧
      count ys 1 + 1 = W.m ∧ ∀ i, 2 ≤ i → count ys i = count W.tail i := by
  obtain ⟨J,a,c,P,Q,p,q,_,⟨_,_,_,L⟩,⟨_,_,_,R⟩,later,K,_,reg,_,_,_,pre,post,_⟩ := step
  have pn : 0 < W.n := (layerSize W.low).resolve_left
    (fun e => Set.notMem_empty _ (e.2.2 ▸ p)) |>.1
  have pm : 0 < W.m := (layerSize W.high).resolve_left
    (fun e => Set.notMem_empty _ (e.2.1 ▸ q)) |>.1
  obtain ⟨xs,l,hl⟩ := runFromLayer L
  obtain ⟨ys,t,ht⟩ := runFromLayer R
  obtain ⟨zs,z,hz⟩ := appendCounts t later
  obtain ⟨M,us,o,hu⟩ := glue K a c xs zs (pre xs l)
    (P.interval.2.1.trans Q.interval.2.1) reg (post zs z)
  have t0 := count_vanish 0 (xs := W.tail) (fun x hx => Nat.zero_lt_one.trans (W.large x hx))
  have t1 := count_vanish 1 W.large
  refine ⟨M,us,o,?_,?_,?_⟩
  · simp [hu,hl,hz,ht,t0,Nat.sub_add_cancel pn]
  · simp [hu,hl,hz,ht,t1,Nat.sub_add_cancel pm]
  intro i hi
  simp [hu,hl,hz,ht,show i ≠ 0 by omega,show i ≠ 1 by omega]

theorem absorbAll (glue : OrderGap C)
    (step : ∀ {J : Height C} (W : Window J 0 d), 0 < W.n → RootStep W)
    {H : Height C} {xs : List SideMorse.Group} (ord : Ordered H xs) :
    ∃ K : Height C, ∃ ys, Ordered K ys ∧ count ys 0 = 0 ∧
      count ys 1 + count xs 0 = count xs 1 ∧ ∀ i, 2 ≤ i → count ys i = count xs i := by
  by_cases pos : 0 < count xs 0
  · obtain ⟨W,wn,wm,tail⟩ := lowestZero ord pos
    obtain ⟨J,ys,o,hn,hm,t⟩ := rootStepCount glue W (step W (wn.symm ▸ pos))
    have dec : count ys 0 < count xs 0 := by omega
    obtain ⟨K,zs,sorted,z,h,u⟩ := absorbAll glue step o
    exact ⟨K,zs,sorted,z,by omega,fun i hi => (u i hi).trans ((t i hi).trans (tail i hi))⟩
  exact ⟨H,xs,ord,by omega,by omega,fun _ _ => rfl⟩
termination_by count xs 0


/-- The graph of a batch preserves the whole parametrized framing in
both directions, including the boundary of the normal disk. -/
def Embedded {X : Type*} [TopologicalSpace X] (H : Height C) (a : ℝ)
    (P : Plots X) (f : X → C.W.X) :=
  IsEmbedding f ∧ range f ⊆ level H.h a ∧
    ∀ z, matchesAt P (charts C.W.smooth) f z

theorem throughEmbedded {X : Type*} [TopologicalSpace X] (P₀ : Plots X)
    (L : Layer H k j a b n g A B) {f y : X → C.W.X} (along : Through g f y) :
    Embedded H a P₀ f ↔ Embedded H b P₀ y := by
  induction L generalizing f y with
  | empty =>
    have e : f = y := funext fun p => (along p).2
    subst y
    rfl
  | @one a b P =>
    let hi : Icc a b := ⟨b,P.interval.2.1.le,le_rfl⟩
    let u : X → ↥(level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1}) :=
      fun p => ⟨f p,(layerLevels (.one P) _ _ (along p)).1,
        fun ⟨w,_,e⟩ => (along p).1 ⟨w,e⟩⟩
    let out := fun x => P.outer (x,hi)
    have eo : IsEmbedding out := P.exterior.1.comp
      (IsEmbedding.of_comp (g := Prod.fst) (continuous_id.prodMk continuous_const)
        continuous_fst IsEmbedding.id)
    have eq : out ∘ u = y := by
      funext p
      obtain ⟨z,hz,ht,e⟩ := (along p).2.2
      exact (congrArg P.outer (Prod.ext (Subtype.ext hz.symm) (Subtype.ext ht.symm))).trans e
    have emb : IsEmbedding f ↔ IsEmbedding y := by
      rw [← eq,eo.of_comp_iff]
      change IsEmbedding (Subtype.val ∘ u) ↔ IsEmbedding u
      exact IsEmbedding.subtypeVal.of_comp_iff
    have sm : (∀ z, matchesAt P₀ (charts C.W.smooth) f z) ↔
        (∀ z, matchesAt P₀ (charts C.W.smooth) y z) := by
      have plot (m) (s : Set (SmoothManifolds.ModelData.Euclidean m)) (v : s → X) (x : s) :
          charts C.W.smooth s (f ∘ v) x ↔ charts C.W.smooth s (y ∘ v) x := by
        rw [← eq]
        refine Iff.trans ?_ (P.exterior.2 _ m s (fun q => (u (v q),hi)) x rfl)
        exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => b,contDiffOn_const,
            Filter.EventuallyEq.rfl⟩,And.left⟩
      exact ⟨fun h z m s v x hx => (h z m s v x hx).trans (plot m s v x),
        fun h z m s v x hx => (h z m s v x hx).trans (plot m s v x).symm⟩
    constructor
    · rintro ⟨e,_,s⟩
      refine ⟨emb.mp e,?_,sm.mp s⟩
      rintro _ ⟨p,rfl⟩
      exact (layerLevels (.one P) _ _ (along p)).2
    rintro ⟨e,_,s⟩
    refine ⟨emb.mpr e,?_,sm.mpr s⟩
    rintro _ ⟨p,rfl⟩
    exact (layerLevels (.one P) _ _ (along p)).1
  | join _ _ _ l t =>
    unfold Through at along
    choose z hz using along
    exact (l (f := f) (y := z) (fun p => (hz p).1)).trans
      (t (f := z) (y := y) (fun p => (hz p).2))

theorem throughMarked {i l : ℕ} (L : Layer H k j a b n g A B)
    {f y : Sheet C i l} (along : Through g f y) :
    Marked H a f ↔ Marked H b y := by
  exact throughEmbedded (wallPlots i l) L along

theorem layerMarkings (L : Layer H k j a b n g A B) :
    (∀ f ∈ A, Marked H a f) ∧ (∀ f ∈ B, Marked H b f) :=
  Longitude.markedWalls L


open SideMorse.Exchange SideMorse.Simultaneous.Avoidance

abbrev Dye (C : Region.{u} d) := C.W.X → Bool

structure Spans (H : Height C) (a b : ℝ) (g : Rel C) (f z : Dye C) : Prop where
  cont : ContinuousOn z (slab H.h a b)
  beginEq : EqOn z f (level H.h a)
  pass : ∀ x y, g x y → z y = f x

theorem paintPiece (P : Piece H a b k j) (f : Dye C)
    (hf : ContinuousOn f (level H.h a)) (v : Bool) (wall : ∀ p, f (P.foot p) = v) :
    ∃ z, Spans H a b P.graph f z ∧ ∀ p, z (P.free p) = v := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨z,inn,out⟩ := labelPiece P v (fun x => f x.val)
    (fun _ _ e => (congrArg f e).trans (wall _))
  have ci : ContinuousOn z (range P.inner) :=
    continuousOn_const.congr (by rintro _ ⟨w,rfl⟩; exact inn w)
  have co : ContinuousOn z (range P.outer) := by
    rw [← image_univ,P.exterior.1.isInducing.continuousOn_image_iff,continuousOn_univ]
    have eq : z ∘ P.outer = fun p => f p.1.val := funext out
    rw [eq]
    exact hf.comp_continuous (continuous_subtype_val.comp continuous_fst)
      (fun p => p.1.property.1)
  refine ⟨z,⟨?_,?_,?_⟩,?_⟩
  · rw [← P.cover]
    exact ci.union_of_isClosed co (innerCompact P).isClosed (Upper.outerClosed P)
  · intro x hx
    have m : x ∈ range P.inner ∪ range P.outer := by
      rw [P.cover]
      exact ⟨le_of_eq (Eq.symm hx),(le_of_eq hx).trans P.interval.2.1.le⟩
    rcases m with h|⟨p,rfl⟩
    · obtain ⟨p,rfl⟩ := bottomFace P hx h
      obtain ⟨w,_,e⟩ := P.low p
      exact (congrArg z e.symm).trans ((inn w).trans (wall _).symm)
    exact (out p).trans (congrArg f (P.start p ((P.height p).symm.trans hx)).symm)
  · rintro _ _ ⟨_,_,p,rfl,_,rfl⟩
    exact out p
  intro p
  obtain ⟨w,_,e⟩ := P.high p
  exact (congrArg z e.symm).trans (inn w)

theorem slabStart (H : Height C) (ab : a ≤ b) :
    level H.h a ⊆ slab H.h a b :=
  fun _ hx => ⟨le_of_eq (Eq.symm hx),(le_of_eq hx).trans ab⟩

theorem slabEnd (H : Height C) (ab : a ≤ b) :
    level H.h b ⊆ slab H.h a b :=
  fun _ hx => ⟨ab.trans (le_of_eq (Eq.symm hx)),le_of_eq hx⟩

theorem sew (H : Height C) (ab : a ≤ b) (bc : b ≤ c)
    {u v : Dye C} (hu : ContinuousOn u (slab H.h a b))
    (hv : ContinuousOn v (slab H.h b c)) (agree : EqOn v u (level H.h b)) :
    ∃ w : Dye C, ContinuousOn w (slab H.h a c) ∧
      EqOn w u (slab H.h a b) ∧ EqOn w v (slab H.h b c) := by
  let w := fun x => if H.h x ≤ b then u x else v x
  have left : EqOn w u (slab H.h a b) := fun _ hx => ite_eq_left hx.2
  have right : EqOn w v (slab H.h b c) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · exact (ite_eq_left e.ge).trans (agree e.symm).symm
    exact ite_eq_right e.not_ge
  refine ⟨w,?_,left,right⟩
  have eq : slab H.h a c = slab H.h a b ∪ slab H.h b c := by
    unfold slab
    rw [← preimage_union,Icc_union_Icc_eq_Icc ab bc]
  rw [eq]
  exact (hu.congr left).union_of_isClosed (hv.congr right)
    (isClosed_Icc.preimage (heightContinuous H)) (isClosed_Icc.preimage (heightContinuous H))

theorem layerLe (L : Layer H k j a b n g A B) : a ≤ b :=
  TestMarkedBirth.Recut.increasing L

theorem footOutside (L : Layer H k j a b n g A B) :
    ∀ F ∈ A, ∀ p, F p ∈ level H.h a ∧ ¬ ∃ y, g (F p) y := by
  induction L with
  | empty => simp
  | one P =>
    rintro F (rfl : F = P.foot) p
    exact ⟨P.left.2.1 (mem_range_self p),fun ⟨_,e⟩ => e.1 (mem_range_self p)⟩
  | join L _ _ l t =>
    rintro F (hf|⟨G,hG,h⟩) p
    · exact ⟨(l _ hf p).1, fun ⟨_,y,e,_⟩ => (l _ hf p).2 ⟨y,e⟩⟩
    refine ⟨(layerLevels L _ _ (h p)).1,?_⟩
    rintro ⟨x,y,u,v⟩
    have e := (layerUnique L).1 _ _ _ u (h p)
    exact (t _ hG p).2 ⟨x,e ▸ v⟩


theorem freeCover (L : Layer H k j a b n g A B) :
    ∀ y ∈ level H.h b, (∃ x, g x y) ∨ (∃ F ∈ B, y ∈ range F) :=
  Longitude.freeCover L

/-- An arbitrary choice of color is possible for a birth. All other
handles take the common color of their (possibly disconnected) wall. -/
theorem paintLayer (L : Layer H k j a b n g A B) (f : Dye C)
    (hf : ContinuousOn f (level H.h a))
    (same : ∀ F ∈ A, k ≠ 0 → ∃ v, ∀ p, f (F p) = v)
    (want : Sheet C j k → Bool) :
    ∃ z, Spans H a b g f z ∧ (k = 0 → ∀ G ∈ B, ∀ p, z (G p) = want G) := by
  classical
  induction L generalizing f want with
  | empty a =>
    refine ⟨f,⟨hf.mono (fun _ h => le_antisymm h.2 h.1),fun _ _ => rfl,?_⟩,by simp⟩
    rintro x y ⟨_,rfl⟩
    rfl
  | one P =>
    by_cases e : k = 0
    · subst k
      obtain ⟨z,h,v⟩ := paintPiece P f hf (want P.free) (by
        intro p
        have zero : p.1.val = 0 := Subsingleton.elim _ _
        have eq := p.1.property
        simp [zero] at eq)
      exact ⟨z,h,by rintro _ G (rfl : G = P.free); exact v⟩
    obtain ⟨v,hv⟩ := same _ rfl e
    obtain ⟨z,h,_⟩ := paintPiece P f hf v hv
    exact ⟨z,h,fun he => (e he).elim⟩
  | @join a b c n m g h A B D E L R apart l t =>
    have lift (F : Sheet C j k) (hF : F ∈ B) : ∃ G, Through h F G := by
      have u (p) : ∃ y, h (F p) y :=
        (apart _ (freeOutside L F hF p).1).resolve_left (freeOutside L F hF p).2
      exact Classical.axiomOfChoice u
    let pick := fun F => if w : F ∈ B then want (lift F w).choose else false
    obtain ⟨u,hu,cu⟩ := l f hf (fun F hF => same F (.inl hF)) pick
    have compat : ∀ F ∈ D, k ≠ 0 → ∃ v, ∀ p, u (F p) = v := by
      intro F hF hk
      have pre (p) : ∃ x, g x (F p) :=
        (apart _ (footOutside R F hF p).1).resolve_right (footOutside R F hF p).2
      choose G hG using pre
      obtain ⟨v,hv⟩ := same G (.inr ⟨F,hF,hG⟩) hk
      exact ⟨v,fun p => (hu.pass _ _ (hG p)).trans (hv p)⟩
    obtain ⟨v,hv,cv⟩ := t u (hu.cont.mono (slabEnd H (layerLe L))) compat want
    obtain ⟨z,hz,left,right⟩ :=
      sew H (layerLe L) (layerLe R) hu.cont hv.cont hv.beginEq
    have top := right.mono (slabEnd H (layerLe R))
    refine ⟨z,⟨hz,(left.mono (slabStart H (layerLe L))).trans hu.beginEq,?_⟩,?_⟩
    · rintro x y ⟨p,e,w⟩
      exact (top (layerLevels R _ _ w).2).trans ((hv.pass _ _ w).trans (hu.pass _ _ e))
    rintro hk G (hg|⟨F,hF,hg⟩) p
    · exact (top (freeOutside R G hg p).1).trans (cv hk G hg p)
    have eq : (lift F hF).choose = G := funext fun q =>
      (layerUnique R).1 _ _ _ ((lift F hF).choose_spec q) (hg q)
    rw [top (layerLevels R _ _ (hg p)).2,hv.pass _ _ (hg p),cu hk _ hF]
    simp [pick,hF,eq]

open private wallConn diskConn from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DForest

theorem paintHigh {xs : List SideMorse.Group} (R : Runs H a b xs)
    (large : ∀ x ∈ xs, 2 ≤ x.1) (f : Dye C) (hf : ContinuousOn f (level H.h a)) :
    ∃ z : Dye C, ContinuousOn z (slab H.h a b) ∧ EqOn z f (level H.h a) := by
  induction R generalizing f with
  | nil => exact ⟨f,hf.mono (fun _ h => le_antisymm h.2 h.1),fun _ _ => rfl⟩
  | @cons a b c k n g xs L R ih =>
    have pos : 2 ≤ k := large _ (List.mem_cons_self ..)
    obtain ⟨A,B,M⟩ := layerOfBatch L (Nat.add_sub_of_le (batchDim L))
    have same : ∀ F ∈ A, k ≠ 0 → ∃ v, ∀ p, f (F p) = v := by
      intro F hF _
      have h := (layerMarkings M).1 F hF
      let := wallConn (q := d+1-k) pos
      obtain ⟨p⟩ := (inferInstance : Nonempty (Wall k (d+1-k)))
      have cont : Continuous (f ∘ F) :=
        hf.comp_continuous h.1.continuous (fun x => h.2.1 (mem_range_self x))
      exact ⟨f (F p),fun x => TotallyDisconnectedSpace.eq_of_continuous _ cont x p⟩
    obtain ⟨u,hu,_⟩ := paintLayer M f hf same (fun _ => false)
    obtain ⟨v,hv,e⟩ := ih (fun x hx => large x (List.mem_cons_of_mem _ hx)) u
      (hu.cont.mono (slabEnd H (layerLe M)))
    obtain ⟨z,hz,left,_⟩ := sew H (layerLe M) R.increasing hu.cont hv e
    exact ⟨z,hz,(left.mono (slabStart H (layerLe M))).trans hu.beginEq⟩


def OverBalls (S : Set (Sheet C (d+1) 0)) (x : C.W.X) : Prop :=
  ∃ F ∈ S, x ∈ range F

theorem ballColor (W : Window H 0 d) (S : Set (Sheet C (d+1) 0)) (sub : S ⊆ W.faces) :
    ∃ u, Spans H 0 W.b W.lower (fun _ => false) u ∧
      ∀ x ∈ level H.h W.b, u x = true ↔ OverBalls S x := by
  classical
  obtain ⟨u,h,hu⟩ := paintLayer W.low (fun _ => false) continuousOn_const
    (fun _ _ e => (e rfl).elim) (fun F => decide (F ∈ S))
  refine ⟨u,h,fun x hx => ⟨fun e => ?_,?_⟩⟩
  · rcases freeCover W.low _ hx with ⟨y,v⟩|⟨F,hF,p,rfl⟩
    · exact Bool.false_ne_true ((h.pass _ _ v).symm.trans e) |>.elim
    exact ⟨F,of_decide_eq_true ((hu rfl F hF p).symm.trans e),p,rfl⟩
  rintro ⟨F,hF,p,rfl⟩
  exact (hu rfl F (sub hF) p).trans (decide_eq_true hF)

theorem colorFoot (W : Window H 0 d) (u : Dye C) (h : ContinuousOn u (level H.h W.b))
    (e : Sheet C 1 d) (he : e ∈ W.nextFeet) (p : Wall 1 d) :
    u (e p) = u (axis e p.1) := by
  let := diskConn d
  have w := (layerMarkings W.high).1 e he
  have t : Continuous (u ∘ e) := h.comp_continuous w.1.continuous
    (fun x => w.2.1 (mem_range_self x))
  have t' : Continuous (fun z : Disk d => u (e (p.1,z))) :=
    t.comp (continuous_const.prodMk continuous_id)
  exact TotallyDisconnectedSpace.eq_of_continuous _ t' p.2 (Crossing.disk 0)

/-- A nonempty selection of zero balls must be crossed by some tube.
Otherwise its indicator extends through the entire cobordism. -/
theorem crossingCut (W : Window H 0 d) (conn : ConnectedEnds C)
    (S : Set (Sheet C (d+1) 0)) (sub : S ⊆ W.faces) (hn : S.Nonempty) :
    ∃ e ∈ W.nextFeet, ∃ s t, OverBalls S (axis e s) ∧ ¬ OverBalls S (axis e t) := by
  classical
  let := conn.1
  let := conn.2
  obtain ⟨u,hu,cut⟩ := ballColor W S sub
  have uc := hu.cont.mono (slabEnd H (layerLe W.low))
  by_contra no
  have same (e) (he : e ∈ W.nextFeet) (_ : (1:ℕ) ≠ 0) :
      ∃ v, ∀ p, u (e p) = v := by
    have m (s) := cut (axis e s)
      (((layerMarkings W.high).1 e he).2.1 (mem_range_self _))
    by_cases yes : ∃ s, OverBalls S (axis e s)
    · obtain ⟨s,hs⟩ := yes
      exact ⟨true,fun p => (colorFoot W u uc e he p).trans ((m _).mpr
        (Classical.byContradiction fun ht => no ⟨e,he,s,p.1,hs,ht⟩))⟩
    refine ⟨false,fun p => (colorFoot W u uc e he p).trans ?_⟩
    exact Bool.eq_false_iff.mpr (fun h => yes ⟨_,(m _).mp h⟩)
  obtain ⟨v,hv,_⟩ := paintLayer W.high u uc same (fun _ => false)
  obtain ⟨w,hw,left,_⟩ := sew H (layerLe W.low) (layerLe W.high) hu.cont hv.cont hv.beginEq
  obtain ⟨z,hz,agree⟩ := paintHigh W.later W.large w
    (hw.mono (slabEnd H ((layerLe W.low).trans (layerLe W.high))))
  obtain ⟨f,hf,lo,_⟩ := sew H ((layerLe W.low).trans (layerLe W.high))
    W.later.increasing hw hz agree
  have cf := continuousOn_univ.mp (hf.mono (fun x _ => H.bounds x))
  have base : EqOn f u (slab H.h 0 W.b) :=
    fun _ hx => (lo (show _ ∈ slab H.h 0 W.c from ⟨hx.1,hx.2.trans (layerLe W.high)⟩)).trans (left hx)
  obtain ⟨x⟩ := (inferInstance : Nonempty C.A.X)
  have hx : C.lo x ∈ level H.h 0 := H.bottom.symm ▸ mem_range_self x
  obtain ⟨F,hF⟩ := hn
  let p : Wall (d+1) 0 := (⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩,Crossing.disk 0)
  have m := (freeOutside W.low _ (sub hF) p).1
  have h0 : f (C.lo x) = false :=
    (base (slabStart H (layerLe W.low) hx)).trans (hu.beginEq hx)
  have h1 : f (F p) = true := (base (slabEnd H (layerLe W.low) m)).trans
    ((cut _ m).mpr ⟨F,hF,p,rfl⟩)
  exact Bool.false_ne_true (h0.symm.trans
    ((TotallyDisconnectedSpace.eq_of_continuous _ cf _ _).trans h1))

theorem spanningTree (W : Window H 0 d) (conn : ConnectedEnds C) : Tree W := by
  apply treeOfCrossing W
  intro S sub hn
  obtain ⟨e,he,s,t,hs,ht⟩ := crossingCut W conn S sub hn
  exact ⟨e,he,s,t,hs,fun G hG h => ht ⟨G,hG,h⟩⟩


open SideMorse.Batching
variable {K : Height C} {l t : ℝ}

def BlockRun (H : Height C) (k j : ℕ) (a b : ℝ) (n : ℕ) :=
  ∃ g A B, Layer H k j a b n g A B

theorem BlockRun.none (H : Height C) (k j : ℕ) (a : ℝ) : BlockRun H k j a a 0 :=
  ⟨_,_,_,.empty _⟩

theorem BlockRun.keep (p : BlockRun H k j a b n) (h : SameLevels H K a b) :
    BlockRun K k j a b n := by
  obtain ⟨g,A,B,L⟩ := p
  exact ⟨g,A,B,TestMarkedBirth.Recut.retain L h⟩

theorem BlockRun.merge (p : BlockRun H k j a b n) (q : BlockRun H k j b c m) :
    BlockRun H k j a c (n+m) := by
  obtain ⟨g,A,B,L⟩ := p
  obtain ⟨h,D,E,R⟩ := q
  rcases layerBatch L with ⟨rfl,rfl,_⟩|l
  · rw [Nat.zero_add]
    exact ⟨_,_,_,R⟩
  rcases layerBatch R with ⟨rfl,rfl,_⟩|t
  · exact ⟨_,_,_,L⟩
  have dim := ((layerSize L).resolve_left (fun e => (Batching.count l).ne' e.1)).2
  obtain ⟨u,both⟩ := Batching.merge (Simultaneous.position SideMorse.avoid C) l t
  exact ⟨u,layerOfBatch both dim⟩

theorem stay (H : Height C) (a c : ℝ) : LocalChange H H a c :=
  ⟨Fixed.refl _ _ _,fun _ _ => rfl⟩

/-- Keep the exact parametrization being moved as well as the full
level equality needed for further exchanges outside the two pieces. -/
theorem interchange {i q : ℕ} (P : Piece H a b k j) (Q : Piece H b c i q)
    (dis : Disjoint (range P.free) (range Q.foot)) :
    ∃ (K : Height C) (t : ℝ) (R : Piece K a t i q) (T : Piece K t c k j),
      LocalChange H K a c ∧ Through P.graph R.foot Q.foot ∧ Through Q.graph P.free T.free := by
  obtain ⟨P',Q',S,_,pg,pe,qf,_,qe,p⟩ := Exchange.prepare P Q dis
  have apart : Disjoint (range P'.free) (range Q'.foot) := by rwa [pg,qf]
  obtain ⟨K,e,fixed⟩ := p.realize
  obtain ⟨M⟩ := Exchange.markedBlocks apart p
  obtain ⟨R,T,h₁,_,h₃,_⟩ := Exchange.exchangeProducts apart p M e
  rw [pe,qf] at h₁
  rw [qe,pg] at h₃
  exact ⟨K,_,R,T,⟨fixed,by rw [e]; exact S.outsideLevel⟩,h₁,h₃⟩



theorem sameTrans {J : Height C} (h : SameLevels H J a b) (e : SameLevels J K a b) :
    SameLevels H K a b := by
  intro t ht
  have x := h t ht
  have y := e t ht
  exact ⟨y.1.trans x.1,fun p hp => (y.2 p (x.1.symm ▸ hp)).trans (x.2 p hp)⟩

theorem BlockRun.le (p : BlockRun H k j a b n) : a ≤ b := by
  obtain ⟨_,_,_,L⟩ := p
  exact layerLe L

theorem pullFirst (L : Layer H k j a b n g A B) (pr : SameLevels H K a b)
    (Q : Piece K b c k j) (F : Sheet C k j) (along : Through g F Q.foot) :
    ∃ (J : Height C) (t : ℝ) (R : Piece J a t k j),
      LocalChange K J a c ∧ R.foot = F ∧ BlockRun J k j t c n := by
  induction L generalizing c F K with
  | empty =>
    exact ⟨_,_,Q,stay _ _ _,funext fun p => (along p).2.symm,.none _ _ _ _⟩
  | one P =>
    obtain ⟨D,_,_,e⟩ := P.retain pr
    rw [← e] at along
    have dis : Disjoint (range D.free) (range Q.foot) := by
      apply disjoint_left.mpr
      rintro _ h ⟨p,rfl⟩
      exact (along p).2.1 h
    obtain ⟨J,t,R,T,ch,u,_⟩ := interchange D Q dis
    exact ⟨J,t,R,ch,funext fun p => (layerUnique (.one D)).2 _ _ _ (u p) (along p),
      _,_,_,.one T⟩
  | @join a b c n m g h A B D E L R _ il ir =>
    unfold Through at along
    choose G hG using along
    obtain ⟨J,t,S,ch,eq,post⟩ := ir (pr.restrict (layerLe L) le_rfl) Q G (fun p => (hG p).2)
    have keep := sameTrans (pr.restrict le_rfl (layerLe R)) (ch.keep (.inl le_rfl))
    obtain ⟨M,u,T,move,foot,rest⟩ := il keep S F (by rw [eq]; exact fun p => (hG p).1)
    exact ⟨M,u,T,(ch.weaken (layerLe L) le_rfl).trans (move.weaken le_rfl post.le),
      foot,rest.merge (post.keep (move.keep (.inr le_rfl)))⟩

theorem pushLast (L : Layer H k j a b n g A B) (pr : SameLevels H K a b)
    (P : Piece K l a k j) (F : Sheet C j k) (along : Through g P.free F) :
    ∃ (J : Height C) (t : ℝ) (T : Piece J t b k j),
      LocalChange K J l b ∧ T.free = F ∧ BlockRun J k j l t n := by
  induction L generalizing l F K with
  | empty =>
    exact ⟨_,_,P,stay _ _ _,funext fun p => (along p).2,.none _ _ _ _⟩
  | one Q =>
    obtain ⟨D,_,_,e⟩ := Q.retain pr
    rw [← e] at along
    have dis : Disjoint (range P.free) (range D.foot) := by
      apply disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ h
      exact (along p).1 h
    obtain ⟨J,t,R,T,ch,_,u⟩ := interchange P D dis
    exact ⟨J,t,T,ch,funext fun p => (layerUnique (.one D)).1 _ _ _ (u p) (along p),
      _,_,_,.one R⟩
  | @join a b c n m g h A B D E L R _ il ir =>
    unfold Through at along
    choose G hG using along
    obtain ⟨J,t,S,ch,eq,pre⟩ := il (pr.restrict le_rfl (layerLe R)) P G (fun p => (hG p).1)
    have keep := sameTrans (pr.restrict (layerLe L) le_rfl) (ch.keep (.inr le_rfl))
    obtain ⟨M,u,T,move,free,rest⟩ := ir keep S F (by rw [eq]; exact fun p => (hG p).2)
    exact ⟨M,u,T,(ch.weaken le_rfl (layerLe R)).trans (move.weaken pre.le le_rfl),
      free,(pre.keep (move.keep (.inl le_rfl))).merge rest⟩

theorem exposeFoot (L : Layer H k j a b n g A B) (F : Sheet C k j) (hf : F ∈ A) :
    ∃ (J : Height C) (t : ℝ) (P : Piece J a t k j),
      LocalChange H J a b ∧ P.foot = F ∧ BlockRun J k j t b (n-1) := by
  induction L generalizing F with
  | empty => exact (notMem_empty _ hf).elim
  | one P =>
    obtain rfl : F = P.foot := hf
    exact ⟨_,_,P,stay _ _ _,rfl,.none _ _ _ _⟩
  | @join a b c n m g h A B D E L R _ il ir =>
    rcases hf with hf|⟨G,hG,hf⟩
    · have pos := ((layerSize L).resolve_left (fun e => notMem_empty _ (e.2.1 ▸ hf))).1
      obtain ⟨J,t,P,ch,eq,post⟩ := il F hf
      have other : BlockRun H k j b c m := ⟨_,_,_,R⟩
      rw [show n+m-1 = n-1+m by omega]
      exact ⟨J,t,P,ch.weaken le_rfl (layerLe R),eq,post.merge (other.keep (ch.keep (.inr le_rfl)))⟩
    have pos := ((layerSize R).resolve_left (fun e => notMem_empty _ (e.2.1 ▸ hG))).1
    obtain ⟨J,t,P,ch,eq,post⟩ := ir G hG
    obtain ⟨M,u,Q,move,foot,rest⟩ :=
      pullFirst L (ch.keep (.inl le_rfl)) P F (by rwa [eq])
    rw [show n+m-1 = n+(m-1) by omega]
    exact ⟨M,u,Q,(ch.weaken (layerLe L) le_rfl).trans (move.weaken le_rfl post.le),
      foot,rest.merge (post.keep (move.keep (.inr le_rfl)))⟩

theorem exposeFree (L : Layer H k j a b n g A B) (F : Sheet C j k) (hf : F ∈ B) :
    ∃ (J : Height C) (t : ℝ) (P : Piece J t b k j),
      LocalChange H J a b ∧ P.free = F ∧ BlockRun J k j a t (n-1) := by
  induction L generalizing F with
  | empty => exact (notMem_empty _ hf).elim
  | one P =>
    obtain rfl : F = P.free := hf
    exact ⟨_,_,P,stay _ _ _,rfl,.none _ _ _ _⟩
  | @join a b c n m g h A B D E L R _ il ir =>
    rcases hf with hf|⟨G,hG,hf⟩
    · have pos := ((layerSize R).resolve_left (fun e => notMem_empty _ (e.2.2 ▸ hf))).1
      obtain ⟨J,t,P,ch,eq,pre⟩ := ir F hf
      have other : BlockRun H k j a b n := ⟨_,_,_,L⟩
      rw [show n+m-1 = n+(m-1) by omega]
      exact ⟨J,t,P,ch.weaken (layerLe L) le_rfl,eq,(other.keep (ch.keep (.inl le_rfl))).merge pre⟩
    have pos := ((layerSize L).resolve_left (fun e => notMem_empty _ (e.2.2 ▸ hG))).1
    obtain ⟨J,t,P,ch,eq,pre⟩ := il G hG
    obtain ⟨M,u,Q,move,free,rest⟩ :=
      pushLast R (ch.keep (.inr le_rfl)) P F (by rwa [eq])
    rw [show n+m-1 = n-1+m by omega]
    exact ⟨M,u,Q,(ch.weaken le_rfl (layerLe R)).trans (move.weaken pre.le le_rfl),
      free,(pre.keep (move.keep (.inl le_rfl))).merge rest⟩


theorem keepLayer (L : Layer H k j a b n g A B) (pr : SameLevels H K a b) :
    Layer K k j a b n g A B :=
  TestMarkedBirth.Recut.retain L pr

theorem wholeFoot (W : Window H 0 d) (S : Set (Sheet C (d+1) 0)) (sub : S ⊆ W.faces)
    (e : Sheet C 1 d) (he : e ∈ W.nextFeet) (p : Wall 1 d) :
    OverBalls S (e p) ↔ OverBalls S (axis e p.1) := by
  obtain ⟨u,h,t⟩ := ballColor W S sub
  have eq := colorFoot W u (h.cont.mono (slabEnd H (layerLe W.low))) e he p
  have mem := ((layerMarkings W.high).1 e he).2.1
  rw [← t _ (mem (mem_range_self p)),← t (axis e p.1) (mem (mem_range_self _)),eq]

/-- The first edge of a rooted tree joins its first ball to the old
component. Cancel this pair, retaining the remaining groups and marking. -/
theorem rootStepOfTree (W : Window H 0 d) (tree : Tree W) (pos : 0 < W.n) :
    RootStep W := by
  obtain ⟨balls,edges,cover,_,mem,_,ends⟩ := tree
  let i : Fin W.n := ⟨0,pos⟩
  let F := balls i
  let e := edges i
  have hF : F ∈ W.faces := cover ▸ mem_range_self i
  have he : e ∈ W.nextFeet := mem (mem_range_self i)
  obtain ⟨s,t,hit,away⟩ := ends i
  have miss : ¬ OverBalls W.faces (axis e t) := by
    rintro ⟨G,hG,p⟩
    rw [← cover] at hG
    obtain ⟨j,rfl⟩ := hG
    exact away j (Nat.zero_le j.val) p
  have ne : s ≠ t := fun eq => miss ⟨F,hF,eq ▸ hit⟩
  obtain ⟨J,a,P,move,hP,left⟩ := exposeFree W.low F hF
  have high := keepLayer W.high (move.keep (.inr le_rfl))
  obtain ⟨K,c,Q,change,hQ,right⟩ := exposeFoot high e he
  obtain ⟨D,_,free,_⟩ := P.retain (change.keep (.inl le_rfl))
  have df := free.trans hP
  have ball (w : Wall 1 d) (hw : w.1 = s) : Q.foot w ∈ range D.inner := by
    have m : OverBalls {F} (axis e w.1) := by rw [hw]; exact ⟨F,rfl,hit⟩
    obtain ⟨G,hG,x,hx⟩ := (wholeFoot W {F} (singleton_subset_iff.mpr hF) e he w).mpr m
    obtain rfl : G = F := hG
    obtain ⟨z,_,hz⟩ := D.high x
    exact ⟨z,by rw [hz,df,hx,hQ]⟩
  have old (w : Wall 1 d) (hw : w.1 ≠ s) :
      Q.foot w ∈ range D.outer ∧ ∀ G ∈ W.faces, Q.foot w ∉ range G := by
    have wt := (NoMinima.spherePair s t ne w.1).resolve_left hw
    have out : ∀ G ∈ W.faces, Q.foot w ∉ range G := by
      rw [hQ]
      intro G hG h
      have m := (wholeFoot W W.faces Subset.rfl e he w).mp ⟨G,hG,h⟩
      exact miss (wt ▸ m)
    have q := Q.left.2.1 (mem_range_self w)
    have m : Q.foot w ∈ range D.inner ∪ range D.outer := by
      rw [D.cover]
      exact slabEnd K D.interval.2.1.le q
    exact ⟨m.resolve_left (fun h => out _ (df.symm ▸ hF) (topFace D q h)),out⟩
  have later := W.later.retain (move.keep (.inr (layerLe W.high)))
  exact ⟨K,a,c,D,Q,df.symm ▸ hF,hQ.symm ▸ he,⟨s,ball,old⟩,
    left.keep (change.keep (.inl D.interval.2.1.le)),right,
    later.retain (change.keep (.inr le_rfl)),
    cancelJoining D Q s ball (fun w hw => (old w hw).1)⟩


theorem rootStep (W : Window H 0 d) (conn : ConnectedEnds C) (pos : 0 < W.n) :
    RootStep W :=
  rootStepOfTree W (spanningTree W conn) pos

open private descent weight swap_lt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse

@[simp] theorem countAppend (xs ys : List SideMorse.Group) (i : ℕ) :
    count (xs ++ ys) i = count xs i + count ys i := by
  simp [count]

private theorem countsExchange (xs ys : List SideMorse.Group) (x y : SideMorse.Group) (i : ℕ) :
    count (xs ++ swapOrMerge x y ++ ys) i = count (xs ++ x :: y :: ys) i := by
  unfold swapOrMerge
  split
  · rename_i e
    by_cases hi : i = y.1 <;> simp [e,hi,add_assoc]
  · simp only [countAppend,count_cons,count_nil]
    omega

/-- The exchange process preserves each multiplicity, including through
the merge of two equal indices. -/
theorem sortCounts {H : Height C} {xs : List SideMorse.Group} (h : Runs H 0 1 xs) :
    ∃ (K : Height C) (ys : List SideMorse.Group), Ordered K ys ∧ ∀ i, count ys i = count xs i := by
  by_cases ok : Sorted xs
  · exact ⟨_,_,⟨.inl h,ok⟩,fun _ => rfl⟩
  obtain ⟨l,x,y,r,eq,le⟩ := descent xs ok
  obtain ⟨J,step⟩ := Runs.exchangeAt SideMorse.exchange (eq ▸ h : Runs H 0 1 (l ++ x :: y :: r)) le
  obtain ⟨K,zs,ordered,counts⟩ := sortCounts step
  exact ⟨K,zs,ordered,fun i => (counts i).trans (by rw [eq,countsExchange])⟩
termination_by (xs.length,weight xs)
decreasing_by
  rw [eq]
  unfold swapOrMerge
  split
  · apply Prod.Lex.left
    simp
  · rename_i he
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    have hl : (l ++ y :: x :: r).length = (l ++ x :: y :: r).length := by simp
    rw [hl]
    exact Prod.Lex.right _ (swap_lt l r x y (lt_of_le_of_ne le (Ne.symm he)))

open SideMorse.Trace SideMorse.Trace.Reheight

/-- The unique critical point determines the index of every piece
description on this slab. -/
theorem pieceCenter (P : Piece H a b k j) :
    ∃ p, a < H.h p ∧ H.h p < b ∧ IsCritical C.W.smooth H.h p ∧
      HasIndex C.W.smooth H.h p k ∧
      ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p := by
  obtain ⟨z,hz,idx,only⟩ := P.critical
  have t := P.time z
  rw [hz] at t
  simp [QuadraticData.f] at t
  have l : a < H.h (P.inner z) := by linarith [P.interval.2.1]
  have r : H.h (P.inner z) < b := by linarith [P.interval.2.1]
  exact ⟨_,l,r,(only _ ⟨l.le,r.le⟩).mpr rfl,idx,fun x hx => (only x hx).mp⟩

/-- Rebuild a single critical slab between more distant regular cuts.
The smaller Morse chart fixes the index. Scalar germs outside the cuts
retain both adjacent runs, even if a cut is an end of the region. -/
theorem enlarge {p : C.W.X} (ha : 0 ≤ a) (hb : b ≤ 1)
    (lo : a < H.h p) (hi : H.h p < b) (hp : IsCritical C.W.smooth H.h p)
    (idx : HasIndex C.W.smooth H.h p k)
    (only : ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x → x = p) :
    ∃ (K : Height C) (q : ℕ), Nonempty (Piece K a b k q) ∧
      SameLevels H K 0 a ∧ SameLevels H K b 1 := by
  obtain ⟨i,q,small⟩ := Trace.Radial.smallPiece hp lo hi only
  obtain ⟨t,⟨P⟩,pt,al,ub,_⟩ := (small.and (Trace.Radial.tiny lo hi one_pos)).exists
  obtain ⟨x,l,r,cx,ix,_⟩ := pieceCenter P
  have xp : x = p := only x ⟨(al.trans l).le,(r.trans ub).le⟩ cx
  subst x
  have eq : i = k := by
    obtain ⟨u,g,_,⟨hg,rfl⟩,rfl⟩ := ix
    obtain ⟨v,f,_,⟨hf,rfl⟩,rfl⟩ := idx
    exact (Hessian.change _ _ _ u v g f hf hg.1).2.2.1
  subst i
  obtain ⟨V⟩ := Reheight.depth H
  obtain ⟨J⟩ := Reheight.clock ha al l r ub hb
  let D : Reheight.Data H p a (H.h p-t^2) (H.h p+t^2) b :=
    ⟨ha,hb,al,l,r,ub,hp,only,J,V⟩
  obtain ⟨K,e⟩ := D.height
  have preserve (s : ℝ) (h : s ≤ a ∨ b ≤ s) :
      level K.h s = level H.h s ∧ ∀ x ∈ level H.h s, K.h =ᶠ[𝓝 x] H.h := by
    rw [e]
    exact ⟨D.J.levels D.V h,fun x hx => D.J.germ D.V (by
      rw [show H.h x = s from hx]; exact h)⟩
  exact ⟨K,q,⟨(D.stretch K e).piece P⟩,fun s hs => preserve s (.inl hs.2),
    fun s hs => preserve s (.inr hs.1)⟩


theorem batchEnds (L : Batch H k a b n g) :
    (∃ t j xs, Nonempty (Piece H a t k j) ∧ Runs H t b xs ∧
      ∀ i, (if i = k then 1 else 0) + count xs i = if i = k then n else 0) ∧
    (∃ t j xs, Runs H a t xs ∧ Nonempty (Piece H t b k j) ∧
      ∀ i, count xs i + (if i = k then 1 else 0) = if i = k then n else 0) := by
  induction L with
  | single P =>
    exact ⟨⟨_,_,[],⟨P⟩,.nil _,by simp⟩,⟨_,_,[],.nil _,⟨P⟩,by simp⟩⟩
  | @join a b c n m g h L R _ l r =>
    obtain ⟨t,j,xs,p,s,hs⟩ := l.1
    obtain ⟨u,i,ys,v,q,hv⟩ := r.2
    have x : Runs H b c [(k,m)] := .cons R (.nil _)
    have y : Runs H a b [(k,n)] := .cons L (.nil _)
    refine ⟨⟨t,j,_,p,s.append x,?_⟩,⟨u,i,_,y.append v,q,?_⟩⟩
    · intro i
      rw [countAppend,← add_assoc,hs]
      by_cases e : i = k <;> simp [e]
    intro i
    rw [countAppend,add_assoc,hv]
    by_cases e : i = k <;> simp [e]

theorem splitEnd {xs : List SideMorse.Group} (h : Runs H a b xs) :
    (a = b ∧ xs = []) ∨
    ∃ t k j ys, Runs H a t ys ∧ Nonempty (Piece H t b k j) ∧
      ∀ i, count xs i = count ys i + (if i = k then 1 else 0) := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons L _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨t,k,j,ys,v,p,hv⟩
    · obtain ⟨t,j,xs,u,p,hu⟩ := (batchEnds L).2
      exact ⟨t,_,j,xs,u,p,fun i => by simp [hu]⟩
    exact ⟨t,k,j,_,.cons L v,p,fun i => by simp [hv,add_assoc]⟩

theorem splitStart {xs : List SideMorse.Group} (h : Runs H a b xs) :
    (a = b ∧ xs = []) ∨
    ∃ t k j ys, Nonempty (Piece H a t k j) ∧ Runs H t b ys ∧
      ∀ i, count xs i = (if i = k then 1 else 0) + count ys i := by
  cases h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons L R =>
    obtain ⟨t,j,xs,p,u,hu⟩ := (batchEnds L).1
    refine .inr ⟨t,_,j,_,p,u.append R,fun i => ?_⟩
    rw [count_cons,countAppend,← add_assoc,hu]

/-- Combine a regular gap with a neighboring critical slab. -/
theorem orderGap (C : Region.{u} d) : OrderGap C := by
  intro H a b xs ys L gap reg R
  rcases splitEnd L with ⟨ha,rfl⟩|⟨t,k,j,us,U,⟨P⟩,hU⟩
  · subst a
    rcases splitStart R with ⟨hb,rfl⟩|⟨t,k,j,vs,⟨Q⟩,V,hV⟩
    · subst b
      exact ⟨H,[],⟨.inr ⟨rfl,reg⟩,.nil⟩,by simp⟩
    obtain ⟨p,lo,hi,hp,idx,only⟩ := pieceCenter Q
    have uniq : ∀ x ∈ slab H.h 0 t, IsCritical C.W.smooth H.h x → x = p := by
      intro x hx hc
      rcases le_total b (H.h x) with l|r
      · exact only x ⟨l,hx.2⟩ hc
      exact (reg x ⟨hx.1,r⟩ hc).elim
    obtain ⟨J,q,⟨S⟩,_,keep⟩ := enlarge le_rfl V.increasing (gap.trans lo) hi hp idx uniq
    obtain ⟨K,zs,o,h⟩ := sortCounts (.cons (.single S) (V.retain keep))
    exact ⟨K,zs,o,fun i => by simp [h,hV]⟩
  obtain ⟨p,lo,hi,hp,idx,only⟩ := pieceCenter P
  have uniq : ∀ x ∈ slab H.h t b, IsCritical C.W.smooth H.h x → x = p := by
    intro x hx hc
    rcases le_total (H.h x) a with l|r
    · exact only x ⟨hx.1,l⟩ hc
    exact (reg x ⟨r,hx.2⟩ hc).elim
  obtain ⟨J,q,⟨S⟩,pre,post⟩ := enlarge U.increasing R.increasing lo (hi.trans gap) hp idx uniq
  obtain ⟨K,zs,o,h⟩ := sortCounts ((U.retain pre).append (.cons (.single S) (R.retain post)))
  exact ⟨K,zs,o,fun i => by simp [h,hU,add_assoc]⟩

theorem zero : zeroType.{u} := by
  intro d C H xs _ conn ord
  exact ⟨fun W => ⟨spanningTree W conn,rootStep W conn⟩,
    absorbAll (orderGap C) (fun W => rootStep W conn) ord⟩


variable {W : Window H k (r+1)} {F : Sheet C (r+2) k}

/-- A common change of level leaves every equation between points
of the two parametrized walls unchanged. -/
theorem sendsEq {X Y : Type*} {e : level H.h a ≃ₜ level K.h b}
    {f f' : X → C.W.X} {g g' : Y → C.W.X}
    (u : Sends e f f') (v : Sends e g g') (x : X) (y : Y) :
    f' x = g' y ↔ f x = g y := by
  obtain ⟨s,hs,es⟩ := u x
  obtain ⟨t,ht,et⟩ := v y
  rw [← es,← et,← hs,← ht]
  exact ⟨fun h => congrArg Subtype.val (e.injective (Subtype.ext h)),
    fun h => congrArg (fun z => (e z).val) (Subtype.ext h)⟩

theorem sendsCross {e : level H.h a ≃ₜ level K.h b}
    {U U' : Sheet C (j+1) k} {V V' : Sheet C (k+1) j}
    (u : Sends e U U') (v : Sends e V V') (cr : Cross U V) :
    Cross U' V' := by
  obtain ⟨c,chart,h,X,hX,onto⟩ := cr
  refine ⟨c,chart,?_,X,?_,onto⟩
  · intro t
    refine Iff.trans ?_ (h t)
    exact exists_congr fun s => sendsEq u v (s,Crossing.disk 0) (t,Crossing.disk 0)
  filter_upwards [hX] with y hy
  obtain ⟨p,hp,x⟩ := hy
  exact ⟨p,(sendsEq u v _ _).mpr hp,x⟩

open TestMarkedBirth (MarkedBirth)

variable {T : Test W F}

theorem insertedOfBirth (D : MarkedBirth T) : Inserted T :=
  ⟨D.J,D.b,D.c,D.t,D.u,D.first,D.second,⟨_,_,_,D.low⟩,⟨_,_,_,D.high⟩,
    D.tail,⟨D.chart,D.ball,D.inside,D.link⟩,D.once,
    cancelWithTransport D.first D.second D.once,D.top,D.topId,D.attaching⟩

/-- Move the new first attachment through the unchanged exterior and
put the original chosen piece last. The common cut stays pointwise fixed
by these exchanges, so the transversality calculation still applies. -/
theorem exposedOfBirth (D : MarkedBirth T) : Exposed T := by
  obtain ⟨J,t,R,move,foot,rest⟩ :=
    pullFirst D.high (stay D.J D.b D.b |>.keep (.inr le_rfl)) D.first D.test D.carried
  have low := keepLayer D.low (move.keep (.inl le_rfl))
  obtain ⟨K,a,P,ch,free,pre⟩ := exposeFree low D.chosen D.mem
  obtain ⟨Q,qf,_,_⟩ := R.retain (ch.keep (.inr le_rfl))
  have q := qf.trans foot
  have once : Once P Q := by
    rw [← crossOnce,free,q]
    exact sendsCross D.belt D.early T.once
  have mid : level K.h D.b = level D.J.h D.b :=
    (ch.2 _ (by simp)).trans (move.2 _ (by simp))
  let e := D.middle.trans (Homeomorph.setCongr mid.symm)
  have id : Identifies H K W.b D.b e :=
    TestMarkedBirth.Recut.identifyChange D.midId mid.symm
  have sF : Sends e F P.free := by rw [free]; exact D.belt
  have sT : Sends e T.early Q.foot := by rw [q]; exact D.early
  obtain ⟨_,_,_,L⟩ := pre
  obtain ⟨xs,l,hl⟩ := runFromLayer L
  obtain ⟨_,_,_,M⟩ := rest.keep (ch.keep (.inr R.interval.2.1.le))
  obtain ⟨ys,m,hm⟩ := runFromLayer M
  have later : Runs D.J D.t 1 ((k+2,1)::W.tail) := .cons (.single D.second) D.tail
  have suffix := (later.retain (move.keep (.inr le_rfl))).retain
    (ch.keep (.inr ((layerLe D.high).trans D.first.interval.2.1.le)))
  refine ⟨K,a,D.b,t,P,Q,xs,_,l,m.append suffix,hl,?_,once,
    cancelWithTransport P Q once,e,id,sF,sT⟩
  intro i
  rw [countAppend,hm,count_cons]
  dsimp
  omega

theorem removalOfBirth (D : MarkedBirth T) :
    Inserted T ∧ Exposed T ∧
    ∃ K : Height C, ∃ ys, Ordered K ys ∧ ∀ i,
      count ys i = count W.tail i + (if i = k then W.n - 1 else 0) +
        (if i = k+1 then W.m else 0) + (if i = k+2 then 1 else 0) :=
  ⟨insertedOfBirth D,exposedOfBirth D,exposedCount (orderGap C) (exposedOfBirth D)⟩

/-- Insert the marked local pair, commute its first handle through the
unchanged exterior and cancel against the selected lower handle. -/
theorem removal : removalType.{u} := by
  intro d k r C H W F T hd hk bound
  obtain ⟨D⟩ := TestMarkedBirth.birth T hd hk bound
  exact removalOfBirth D

section LoopTransport
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Path.Homotopic.Quotient in
theorem moveNull {f g : C(X,Y)} (H : f.Homotopy g) {x : X} (p : Path x x)
    (zero : (p.map f.continuous).Homotopic (Path.refl (f x))) :
    (p.map g.continuous).Homotopic (Path.refl (g x)) := by
  have eq := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  rw [mk_trans,mk_trans,Path.Homotopic.Quotient.eq.mpr zero,mk_refl,refl_trans] at eq
  have h := congrArg (fun u => trans (symm (mk (H.evalAt x))) u) eq
  rw [symm_trans,← trans_assoc,symm_trans,refl_trans] at h
  exact Path.Homotopic.Quotient.exact h.symm

theorem reflectNull (i : C(Y,Z)) {y : Y} (inj : Function.Injective (FundamentalGroup.map i y))
    (q : Path y y) (h : (q.map i.continuous).Homotopic (Path.refl (i y))) :
    q.Homotopic (Path.refl y) := by
  apply Path.Homotopic.Quotient.exact
  have e : FundamentalGroup.map i y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.map i y 1 := by
    rw [map_one]
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)
  exact congrArg FundamentalGroup.toPath (inj e)

open Path.Homotopic.Quotient in
theorem homotopyOnto {f g : C(X,Y)} (H : f.Homotopy g) {x : X}
    (hg : Function.Surjective (FundamentalGroup.map g x)) :
    Function.Surjective (FundamentalGroup.map f x) := by
  intro a
  let t := mk (H.evalAt x)
  obtain ⟨b,hb⟩ := hg (FundamentalGroup.fromPath
    (trans (trans (symm t) (FundamentalGroup.toPath a)) t))
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath b)
  have eb : FundamentalGroup.fromPath (mk p) = b := congrArg FundamentalGroup.fromPath hp
  have gb : mk (p.map g.continuous) = trans (trans (symm t) (FundamentalGroup.toPath a)) t :=
    congrArg FundamentalGroup.toPath ((congrArg (FundamentalGroup.map g x) eb).trans hb)
  have eq := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  rw [mk_trans,mk_trans,gb] at eq
  change trans (mk (p.map f.continuous)) t = trans t _ at eq
  have e := congrArg (fun u => trans u (symm t)) eq
  simp only [trans_assoc,trans_symm,trans_refl] at e
  rw [← trans_assoc,trans_symm,refl_trans] at e
  exact ⟨FundamentalGroup.fromPath (mk p),congrArg FundamentalGroup.fromPath e⟩

theorem ontoComp (f : C(X,Y)) (g : C(Y,Z)) (x : X)
    (hf : Function.Surjective (FundamentalGroup.map f x))
    (hg : Function.Surjective (FundamentalGroup.map g (f x))) :
    Function.Surjective (FundamentalGroup.map (g.comp f) x) := by
  intro a
  obtain ⟨b,rfl⟩ := hg a
  obtain ⟨c,rfl⟩ := hf b
  refine ⟨c,?_⟩
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath c)
  have ec : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = c :=
    congrArg FundamentalGroup.fromPath hp
  rw [← ec]
  rfl
end LoopTransport

theorem footCover (L : Layer H k j a b n g A B) :
    ∀ z ∈ level H.h a, (∀ F ∈ A, z ∉ range F) → ∃ y, g z y := by
  induction L with
  | empty => exact fun z hz _ => ⟨z,hz,rfl⟩
  | one P =>
    intro z hz miss
    exact (P.domain hz).mpr (miss _ rfl)
  | @join a b c n m g h A B D E L R apart l t =>
    intro z hz miss
    obtain ⟨y,hy⟩ := l z hz (fun F hF => miss F (.inl hF))
    have avoid : ∀ F ∈ D, y ∉ range F := by
      rintro F hF ⟨p,hp⟩
      have pre (q) : ∃ w, g w (F q) :=
        (apart _ (footOutside R F hF q).1).resolve_right (footOutside R F hF q).2
      choose G hG using pre
      exact miss G (.inr ⟨F,hF,hG⟩) ⟨p,(layerUnique L).2 _ _ _ (hG p) (hp.symm ▸ hy)⟩
    obtain ⟨w,hw⟩ := t y (layerLevels L _ _ hy).2 avoid
    exact ⟨w,y,hy,hw⟩

/-- The exterior is taken in the original incoming end, before transport
through the one-handles. This excludes the entire closed footprint. -/
def OldPart (W : Window H 1 j) : Set C.A.X :=
  {x | ∃ y, W.lower (C.lo x) y}

def inclMap {X : Type*} [TopologicalSpace X] (S : Set X) : C(S,X) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem oldPartExact (W : Window H 1 j) (x : C.A.X) :
    x ∈ OldPart W ↔ ∀ F ∈ W.feet, C.lo x ∉ range F := by
  constructor
  · rintro ⟨y,h⟩ F hF ⟨p,hp⟩
    exact (footOutside W.low F hF p).2 ⟨y,hp.symm ▸ h⟩
  intro miss
  have mem : C.lo x ∈ level H.h 0 := H.bottom.symm ▸ mem_range_self x
  suffices lift : ∀ z ∈ level H.h 0, (∀ F ∈ W.feet, z ∉ range F) → ∃ y, W.lower z y from
    lift _ mem miss
  exact footCover W.low

/-- A preliminary longitude may be corrected at any basepoint in the
transported exterior. The only remaining surjectivity here is the inclusion
of the footprint complement into the incoming manifold. -/
theorem exteriorCorrection (W : Window H 1 j) (iso : IncomingIso C)
    (x : OldPart W) (onto : Function.Surjective (FundamentalGroup.map (inclMap (OldPart W)) x)) :
    ∃ u : C(OldPart W,C.W.X), (∀ z, W.lower (C.lo z.val) (u z)) ∧
      (∀ z, ∀ F ∈ W.faces, u z ∉ range F) ∧
      ∀ p : Path (u x) (u x), ∃ q : Path x x,
        (p.trans (q.map u.continuous)).Homotopic (Path.refl (u x)) := by
  obtain ⟨i,ei,hi⟩ := iso
  let f := i.comp (inclMap (OldPart W))
  have atBase (z : OldPart W) : f z = C.lo z.val := congrFun ei _
  have lift (z : OldPart W) : ∃ y, W.lower (f z) y := by rw [atBase]; exact z.property
  choose y hy using lift
  obtain ⟨cy,⟨transport⟩⟩ := throughHomotopy W.low f y hy
  let u : C(OldPart W,C.W.X) := ⟨y,cy⟩
  have full : Function.Surjective (FundamentalGroup.map u x) :=
    homotopyOnto transport.symm (ontoComp _ _ x onto (hi _).2)
  refine ⟨u,fun z => (atBase z) ▸ hy z,?_,correctLongitude u x full⟩
  rintro z F hF ⟨p,hp⟩
  exact (freeOutside W.low F hF p).2 ⟨f z,by rw [hp]; exact hy z⟩

/-- Passing to the upper level need not keep a basepoint fixed.
The cylinder homotopy conjugates the two loop classes, so triviality
passes through the graph whenever the upper inclusion is injective. -/
theorem nullAbove {X : Type*} [TopologicalSpace X] (W : Window H k j)
    (f : C(X,C.W.X)) (y : X → C.W.X) (along : Through W.upper f y)
    (inj : ∀ x, Function.Injective (FundamentalGroup.map (inclMap (level H.h W.c)) x)) :
    ∃ u : C(X,level H.h W.c), (∀ x, (u x).val = y x) ∧
      ∀ (x : X) (p : Path x x), (p.map f.continuous).Homotopic (Path.refl (f x)) →
        (p.map u.continuous).Homotopic (Path.refl (u x)) := by
  obtain ⟨cy,⟨transport⟩⟩ := throughHomotopy W.high f y along
  let u : C(X,level H.h W.c) :=
    ⟨fun x => ⟨y x,(layerLevels W.high _ _ (along x)).2⟩,cy.subtype_mk _⟩
  exact ⟨u,fun _ => rfl,fun x p h =>
    reflectNull _ (inj (u x)) (p.map u.continuous) (moveNull transport p h)⟩


namespace DiskFrame
open SideMorse.Simultaneous.Avoidance

/-- Restrict a product tube to its closed unit wall, with both plot directions. -/
theorem markedOfExtension {w : Sheet C k j} (D : Extended H b w) : Marked H b w := by
  have inc : IsEmbedding (includeWall (i := k) (k := j) D.large) :=
    IsEmbedding.of_comp (g := fun p : Tube k j D.radius => (p.1,p.2.val))
      (by unfold includeWall; fun_prop) (by fun_prop) (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have eq : w = Subtype.val ∘ D.chart ∘ includeWall D.large := (funext D.onWall).symm
  rw [eq]
  refine ⟨IsEmbedding.subtypeVal.comp (D.product.1.toIsEmbedding.comp inc),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (D.chart _).property
  intro z n s f x _
  have plots : wallPlots k j s f x ↔ tubePlots k j D.radius s (includeWall D.large ∘ f) x :=
    Quadratic.ambientPair f
  exact plots.trans (D.product.2 _ n s (includeWall D.large ∘ f) x rfl)

/-- Use the inward radial vector and the product normal frame, taking
a uniform small radius to keep the whole wall off the closed obstacle. -/
theorem thinDisk {φ : HandleData.V (k+1) × HandleData.V r → level H.h b}
    (chart : openProduct (ambient id) (plotsOn C _) φ)
    {U : Set C.W.X} (closed : IsClosed U)
    (miss : ∀ s : HandleData.Sphere (k+1), (φ (s.val,0)).val ∉ U) :
    ∃ T : Sheet C (k+1) (r+1), Marked H b T ∧ Standard H b T ∧
      (∀ s, axis T s = (φ (s.val,0)).val) ∧ ∀ p, T p ∉ U := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let L : BirthTransport.Frame r := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,add_comm])
  let := (show CompactSpace (HandleData.Sphere (k+1)) from Surgery.Radial.sphereCompact)
  let := (show CompactSpace (Disk (r+1)) from Surgery.Radial.ballCompact)
  let f (t : ℝ) (p : Wall (k+1) (r+1)) :=
    (φ ((1-(L (t • p.2.val)).1) • p.1.val,(L (t • p.2.val)).2)).val
  have ct : Continuous (fun z : ℝ × Wall (k+1) (r+1) => f z.1 z.2) :=
    continuous_subtype_val.comp (chart.1.continuous.comp (by fun_prop))
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Wall (k+1) (r+1), f t p ∉ U := by
    have h := (isCompact_univ (X := Wall (k+1) (r+1))).eventually_forall_of_forall_eventually
      (x₀ := (0:ℝ)) (P := fun t p => f t p ∉ U) (fun p _ =>
        (ct.continuousAt (x := (0,p))).eventually (closed.isOpen_compl.eventually_mem
          (show f 0 p ∉ U by simpa [f] using miss p.1)))
    exact h.mono fun _ hh p => hh p (mem_univ _)
  obtain ⟨ε,hε,safe⟩ := BirthTransport.safeSmall L
  have small : ∀ᶠ t in 𝓝 (0:ℝ), t < ε := gt_mem_nhds hε
  obtain ⟨t,ht,hf,lt⟩ := (Filter.Eventually.and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)
    ((ev.and small).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  let M := (BirthTransport.scale _ ht).trans L
  let T := BirthTransport.roundWall φ M 1
  have mark : Marked H b T :=
    markedOfExtension (BirthTransport.Round.tube M (safe t ht lt) φ chart)
  refine ⟨T,mark,⟨φ,M,chart,?_⟩,?_,?_⟩
  · filter_upwards [show ∀ᶠ v : HandleData.V (r+1) in 𝓝 0, ‖v‖ < 1 from
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))] with v hv
    intro s
    simp [T,BirthTransport.roundWall,Crossing.disk,hv.le]
  · intro s
    simp [axis,T,BirthTransport.roundWall,Crossing.disk]
  intro p
  simp only [T,BirthTransport.roundWall,one_smul]
  exact hf p

end DiskFrame


/-- Only the core of S is used. Its thickening is rebuilt from the disk. -/
theorem testFromChart {W : Window H k (r+1)} {F : Sheet C (r+2) k}
    (chosen : F ∈ W.faces) (S : Sheet C (k+1) (r+1)) (once : Cross F S)
    (misses : ∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis S)))
    {φ : HandleData.V (k+1) × HandleData.V r → level H.h W.c}
    (chart : openProduct (ambient id) (plotsOn C _) φ)
    (transport : Through W.upper (axis S) (fun s => (φ (s.val,0)).val)) :
    Nonempty (Test W F) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := (show CompactSpace (HandleData.Sphere (r+1)) from Surgery.Radial.sphereCompact)
  let := (show CompactSpace (Disk (k+1)) from Surgery.Radial.ballCompact)
  have fin := (Longitude.finiteWalls W.high).2
  let U := ⋃ G ∈ W.nextFaces, range G
  have cl : IsClosed U := fin.isClosed_biUnion fun G hG =>
    (isCompact_range ((layerMarkings W.high).2 G hG).1.continuous).isClosed
  have miss (s : HandleData.Sphere (k+1)) : (φ (s.val,0)).val ∉ U := by
    intro h
    obtain ⟨G,hG,p,hp⟩ := mem_iUnion₂.mp h
    exact (freeOutside W.high G hG p).2 ⟨_,by rw [hp]; exact transport s⟩
  obtain ⟨T,marked,standard,core,avoid⟩ := DiskFrame.thinDisk chart cl miss
  have lift (p) : ∃ x, W.upper x (T p) := by
    apply (freeCover W.high _ (marked.2.1 (mem_range_self p))).resolve_right
    exact fun ⟨G,hG,h⟩ => avoid p (mem_iUnion₂.mpr ⟨G,hG,h⟩)
  choose early h using lift
  have e : axis early = axis S := by
    funext s
    exact (layerUnique W.high).2 _ _ _ (h (s,Crossing.disk 0))
      (by change W.upper _ (axis T s); rw [core]; exact transport s)
  refine ⟨⟨early,T,(throughMarked W.high h).mpr marked,h,marked,chosen,?_,?_,standard⟩⟩
  · unfold Cross
    rw [e]
    exact once
  rw [e]
  exact misses


namespace Shrink
open SideMorse.Simultaneous.Avoidance
theorem radial {R δ : ℝ} (hR : 1 < R) (hδ : 0 < δ) (j : ℕ) :
    ∃ F : Squeeze j R, (F.e (0,1)).1 = 0 ∧
      ∀ x, ‖x‖ ≤ 1 → ‖(F.e (x,1)).1‖ ≤ 1 ∧ ‖(F.e (x,1)).1‖ < δ := by
  obtain ⟨F,s,hs,le,lt,h⟩ := BirthTransport.squeezeScale hR hδ j
  refine ⟨F,by rw [h 0 (by simp),smul_zero],fun x hx => ?_⟩
  rw [h x hx]
  change ‖s • x‖ ≤ 1 ∧ ‖s • x‖ < δ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have e := mul_le_of_le_one_right hs.le hx
  exact ⟨e.trans le,e.trans_lt lt⟩

def Fits (M : Motion H b) (w : Sheet C k j) (U : Set C.W.X) :=
  ∀ (p : Wall k j) (x : level H.h b), x.val = w p →
    (M.e (x,1)).1.val ∈ range w ∧ (M.e (x,1)).1.val ∉ U ∧
      (p.2 = Crossing.disk 0 → (M.e (x,1)).1.val = w p)

theorem one {l t : ℝ} (band : SideMorse.Simultaneous.Avoidance.Band H l b t)
    (dim : k+j = d+1) {w : Sheet C k j} (mark : Marked H b w)
    {U K : Set C.W.X} (cl : IsClosed U) (miss : ∀ s, axis w s ∉ U)
    (ck : IsClosed K) (dis : Disjoint (range w) K) :
    ∃ M : Motion H b, (∀ x : level H.h b, x.val ∈ K → M.e (x,1) = (x,1)) ∧ Fits M w U := by
  let := (show CompactSpace (HandleData.Sphere k) from Surgery.Radial.sphereCompact)
  let := (show CompactSpace (Disk j) from Surgery.Radial.ballCompact)
  have cp := (cl.preimage mark.1.continuous).isCompact
  have good (p : Wall k j) (hp : p ∈ w ⁻¹' U) : 0 < ‖p.2.val‖ := by
    apply norm_pos_iff.mpr
    intro h
    have e : p.2 = Crossing.disk 0 := Subtype.ext (by simp [Crossing.disk,h])
    exact miss p.1 (by unfold axis; rw [← e]; exact hp)
  obtain ⟨δ,hδ,lb⟩ := cp.exists_forall_le' (f := fun p => ‖p.2.val‖) (by fun_prop) good
  obtain ⟨D,out⟩ := extendWall band dim mark.1 mark.2.1 mark.2.2 K ck dis
  obtain ⟨R,hR,hr⟩ := exists_between D.large
  obtain ⟨F,zero,fit⟩ := radial hR hδ j
  obtain ⟨M,off,eq⟩ := F.extend D hr
  refine ⟨M,fun x hx => off x (fun m => out x m hx) _,?_⟩
  intro p x hx
  obtain ⟨m,h⟩ := fit p.2.val p.2.property
  let v : Wall k j := (p.1,⟨_,m⟩)
  have ex : D.chart (includeWall D.large p) = x := Subtype.ext ((D.onWall p).trans hx.symm)
  have e : (M.e (x,1)).1.val = w v := by
    rw [← ex,← D.onWall]
    exact congrArg Subtype.val (eq (includeWall D.large p,1))
  rw [e]
  refine ⟨mem_range_self _,fun hv => h.not_ge (lb v hv),fun hp => congrArg w ?_⟩
  exact Prod.ext rfl (Subtype.ext (show (F.e (p.2.val,1)).1 = p.2.val by
    rw [hp]; simpa [Crossing.disk] using zero))
end Shrink


theorem footFacts (L : Layer H k j a b n g A B) :
    A.Finite ∧ ∀ F ∈ A, ∀ G ∈ A, ∀ p q, F p = G q → F = G := by
  refine ⟨(Longitude.finiteWalls L).1,?_⟩
  induction L with
  | empty => simp
  | one P =>
    rintro F (rfl : F = P.foot) G (rfl : G = P.foot) _ _ _
    rfl
  | join L R _ l t =>
    rintro F (hf|⟨U,hu,f⟩) G (hg|⟨V,hv,v⟩) p q eq
    · exact l _ hf _ hg p q eq
    · exact ((footOutside L F hf p).2 ⟨V q,by rw [eq]; exact v q⟩).elim
    · exact ((footOutside L G hg q).2 ⟨U p,by rw [← eq]; exact f p⟩).elim
    have e := (layerUnique L).1 _ _ (V q) (f p) (by rw [eq]; exact v q)
    obtain rfl := t _ hu _ hv p q e
    exact funext fun x => (layerUnique L).2 _ _ _ (f x) (v x)

namespace Shrink
open SideMorse.Simultaneous.Avoidance

theorem family {l t : ℝ} (band : SideMorse.Simultaneous.Avoidance.Band H l b t)
    (dim : k+j = d+1) {U : Set C.W.X} (cl : IsClosed U)
    (A : Set (Sheet C k j)) (fin : A.Finite)
    (marks : ∀ w ∈ A, Marked H b w)
    (sep : ∀ F ∈ A, ∀ G ∈ A, ∀ p q, F p = G q → F = G)
    (miss : ∀ w ∈ A, ∀ s, axis w s ∉ U)
    (K : Set C.W.X) (ck : IsClosed K) (dis : ∀ w ∈ A, Disjoint (range w) K) :
    ∃ M : Motion H b, (∀ x : level H.h b, x.val ∈ K → M.e (x,1) = (x,1)) ∧
      ∀ w ∈ A, Fits M w U := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := (show CompactSpace (HandleData.Sphere k) from Surgery.Radial.sphereCompact)
  let := (show CompactSpace (Disk j) from Surgery.Radial.ballCompact)
  induction A,fin using Set.Finite.induction_on generalizing K with
  | empty =>
    exact ⟨⟨Homeomorph.refl _,fun _ _ _ _ _ _ => Iff.rfl,fun _ => rfl,fun _ => rfl,
      ⟨∅,isCompact_empty,fun _ _ _ => rfl⟩⟩,fun _ _ => rfl,by simp⟩
  | @insert w S hw fs ih =>
    let T := ⋃ v ∈ S, range v
    have ct : IsClosed T := fs.isClosed_biUnion fun v hv =>
      (isCompact_range (marks v (.inr hv)).1.continuous).isClosed
    have cw := (isCompact_range (marks w (.inl rfl)).1.continuous).isClosed
    have dw : Disjoint (range w) T := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ h
      obtain ⟨v,hv,q,e⟩ := mem_iUnion₂.mp h
      exact hw (sep v (.inr hv) w (.inl rfl) q p e ▸ hv)
    obtain ⟨M,off,m⟩ := one band dim (marks w (.inl rfl)) cl (miss w (.inl rfl))
      (ck.union ct) (disjoint_union_right.mpr ⟨dis w (.inl rfl),dw⟩)
    obtain ⟨N,f,n⟩ := ih (fun v hv => marks v (.inr hv))
      (fun v hv u hu => sep v (.inr hv) u (.inr hu)) (fun v hv => miss v (.inr hv))
      (K ∪ range w) (ck.union cw) (fun v hv => disjoint_union_right.mpr
        ⟨dis v (.inr hv),dw.symm.mono_left (fun _ h => mem_iUnion₂.mpr ⟨v,hv,h⟩)⟩)
    refine ⟨M.thenDo N,fun x hx => (congrArg N.e (off x (.inl hx))).trans (f x (.inl hx)),?_⟩
    rintro v (rfl|hv) p x hx
    · have h := m p x hx
      have eq : ((M.e (x,1)).1,(1:unitInterval)) = M.e (x,1) :=
        Prod.ext rfl (M.time (x,1)).symm
      have e := (congrArg N.e eq.symm).trans ((f _ (.inr h.1)).trans eq)
      simp only [Motion.thenDo,Homeomorph.trans_apply,e]
      exact h
    have hx' : x.val ∈ T := mem_iUnion₂.mpr ⟨v,hv,p,hx.symm⟩
    simp only [Motion.thenDo,Homeomorph.trans_apply,off x (.inr hx')]
    exact n v hv p x hx

end Shrink


namespace Shrink
variable {s t : ℝ} (D : Batching.Band H s t) (I : Isotopy H t)

theorem changePiece (P : Piece H a b k j) :
    ∃ Q : Piece H a b k j, Q.foot = D.iso I ∘ P.foot ∧ Q.free = D.iso I ∘ P.free ∧
      ∀ x y, Q.graph (D.iso I x) (D.iso I y) ↔ P.graph x y := by
  let e := D.iso I
  have ht (x) : H.h (e x) = H.h x := D.height I x
  let base (f : Sheet C k j) := level H.h a \ f '' {p | ‖p.2.val‖ < 1}
  let u : ↥(base P.foot) ≃ₜ ↥(base (e ∘ P.foot)) :=
    e.subtype (by
      intro x
      change (H.h x = a ∧ x ∉ P.foot '' _) ↔ (H.h (e x) = a ∧ e x ∉ (e ∘ P.foot) '' _)
      rw [ht,image_comp,e.injective.mem_set_image])
  let v := u.prodCongr (Homeomorph.refl (Icc a b))
  let out := e ∘ P.outer ∘ v.symm
  have plot : ∀ z, matchesAt (pair (plotsOn C (base (e ∘ P.foot))) (ambient Subtype.val))
      (charts C.W.smooth) out z := by
    apply D.matchAct I
    intro z n S f x hx
    refine Iff.trans ?_ (P.exterior.2 _ n S (v.symm ∘ f) x rfl)
    exact and_congr ⟨D.plot (reverseIso I),fun h => by
      have m := D.plot I h
      change charts C.W.smooth S (e ∘ e.symm ∘ (fun y => (f y).1.val)) x at m
      simp only [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at m
      exact m⟩ Iff.rfl
  have innerMark {i q : ℕ} {c : ℝ} {w : Sheet C i q} (h : Marked H c w) :
      Marked H c (e ∘ w) := by
    refine ⟨e.isEmbedding.comp h.1,?_,D.matchAct I h.2.2⟩
    rintro _ ⟨p,rfl⟩
    exact (ht _).trans (h.2.1 (mem_range_self p))
  let Q : Piece H a b k j := {
    dim := P.dim
    interval := P.interval
    size := P.size
    pos := P.pos
    inner := e ∘ P.inner
    emb := e.isEmbedding.comp P.emb
    smooth := D.matchAct I P.smooth
    time := fun z => (ht _).trans (P.time z)
    foot := e ∘ P.foot
    free := e ∘ P.free
    low := by
      intro p
      obtain ⟨z,h,m⟩ := P.low p
      exact ⟨z,h,congrArg e m⟩
    high := by
      intro p
      obtain ⟨z,h,m⟩ := P.high p
      exact ⟨z,h,congrArg e m⟩
    left := innerMark P.left
    right := innerMark P.right
    critical := by
      obtain ⟨z,h,i,only⟩ := P.critical
      have fix : e (P.inner z) = P.inner z := by
        apply D.away
        intro m
        exact D.reg _ (Ioo_subset_Icc_self (D.sub m)) ((only _ (by
          change H.h _ ∈ Icc a b
          rw [P.time,h]
          simp [QuadraticData.f]
          constructor <;> linarith [P.interval.2.1])).mpr rfl)
      exact ⟨z,h,by rw [Function.comp_apply,fix]; exact ⟨i,only⟩⟩
    outer := out
    exterior := ⟨e.isEmbedding.comp (P.exterior.1.comp v.symm.isEmbedding),plot⟩
    start := by
      intro p hp
      exact (congrArg e (P.start (v.symm p) hp)).trans (e.apply_symm_apply p.1.val)
    height := fun p => (ht _).trans (P.height (v.symm p))
    cover := by
      unfold out
      rw [range_comp,range_comp, v.symm.surjective.range_comp, ← image_union,P.cover]
      ext x
      obtain ⟨x,rfl⟩ := e.surjective x
      rw [e.injective.mem_set_image]
      change H.h x ∈ Icc a b ↔ H.h (e x) ∈ Icc a b
      rw [ht]
    meet := by
      intro z p
      refine e.injective.eq_iff.trans ((P.meet z (v.symm p)).trans ?_)
      exact exists_congr fun u => and_congr Iff.rfl (e.symm_apply_eq)
    fixed := by
      obtain ⟨r,h⟩ := P.fixed
      obtain ⟨l,f⟩ := D.side I
      refine ⟨min r l,fun p hp y hy => ?_⟩
      obtain ⟨hr,hl⟩ := lt_min_iff.mp hp
      obtain ⟨no,z,m,w⟩ := h p hr y hy
      refine ⟨fun ⟨q,hq⟩ => no ⟨q,e.injective (hq.trans (f p hl y).symm)⟩,v z,?_,?_⟩
      · change e (P.outer (v.symm (v z))) = _
        rw [v.symm_apply_apply,m]
        exact f p hl y
      exact fun x hx => (congrArg e (w x hx)).trans (f p hl x)
  }
  refine ⟨Q,rfl,rfl,fun x y => ?_⟩
  unfold Piece.graph
  change (e x ∉ range (e ∘ P.foot) ∧ e y ∉ range (e ∘ P.free) ∧ _) ↔ _
  rw [range_comp,range_comp,e.injective.mem_set_image,e.injective.mem_set_image]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨z,h,m,w⟩
    exact ⟨v.symm z,e.symm_apply_eq.mpr h,m,e.injective w⟩
  rintro ⟨z,h,m,w⟩
  refine ⟨v z,congrArg e h,m,?_⟩
  change e (P.outer (v.symm (v z))) = e y
  rw [v.symm_apply_apply,w]

end Shrink


namespace Shrink

theorem changeLayer {s t : ℝ} (D : Batching.Band H s t) (I : Isotopy H t)
    (L : Layer H k j a b n g A B) :
    ∃ h E, Layer H k j a b n h ((fun F => D.iso I ∘ F) '' A) E ∧
      ∀ x y, h (D.iso I x) (D.iso I y) ↔ g x y := by
  let e := D.iso I
  induction L with
  | empty a =>
    rw [image_empty]
    refine ⟨_,_,.empty a,fun x y => ?_⟩
    change (H.h (e x) = a ∧ e x = e y) ↔ _
    exact and_congr (by rw [show H.h (e x) = H.h x from D.height I x]; rfl) e.injective.eq_iff
  | one P =>
    obtain ⟨Q,f,_,h⟩ := changePiece D I P
    rw [image_singleton,← f]
    exact ⟨_,_,.one Q,h⟩
  | @join a b c n m g h A B U V L R apart l r =>
    obtain ⟨g',B',l,gl⟩ := l
    obtain ⟨h',V',r,hr⟩ := r
    have ap : ∀ y ∈ level H.h b, (∃ x, g' x y) ∨ ∃ z, h' y z := by
      intro y hy
      obtain ⟨u,rfl⟩ := e.surjective y
      rcases apart u ((D.height I u).symm.trans hy) with ⟨x,p⟩|⟨z,p⟩
      · exact .inl ⟨_,(gl x u).mpr p⟩
      exact .inr ⟨_,(hr u z).mpr p⟩
    have eq : (fun F => e ∘ F) '' {f | ∃ w ∈ U, Through g f w} =
        {f | ∃ w ∈ (fun F => e ∘ F) '' U, Through g' f w} := by
      ext f
      constructor
      · rintro ⟨v,⟨w,hw,p⟩,rfl⟩
        exact ⟨_,⟨w,hw,rfl⟩,fun q => (gl _ _).mpr (p q)⟩
      rintro ⟨_,⟨w,hw,rfl⟩,p⟩
      refine ⟨e.symm ∘ f,⟨w,hw,fun q => (gl (e.symm (f q)) _).mp ?_⟩,?_⟩
      · change g' (e (e.symm (f q))) (e (w q))
        rw [e.apply_symm_apply]
        exact p q
      exact funext fun q => e.apply_symm_apply _
    rw [image_union,eq]
    refine ⟨_,_,.join l r ap,fun x z => ⟨?_,?_⟩⟩
    · rintro ⟨y,p,q⟩
      obtain ⟨u,rfl⟩ := e.surjective y
      exact ⟨u,(gl _ _).mp p,(hr _ _).mp q⟩
    rintro ⟨y,p,q⟩
    exact ⟨_,(gl _ _).mpr p,(hr _ _).mpr q⟩

end Shrink


namespace Shrink

theorem endPiece (L : Batch H k a b n g) : ∃ t j, Nonempty (Piece H t b k j) := by
  induction L with
  | single P => exact ⟨_,_,⟨P⟩⟩
  | join _ _ _ _ r => exact r

/-- Realize footprint shrinking on the same height, without changing the
lower graph or the tail. The obstacle may be any closed set missing the cores. -/
theorem thin (W : Window H k j) (chosen : W.faces.Nonempty)
    {U : Set C.W.X} (cl : IsClosed U) (miss : ∀ w ∈ W.nextFeet, ∀ s, axis w s ∉ U) :
    ∃ Z : Window H k j, Thinned W Z ∧ Z.lower = W.lower ∧
      ∀ w ∈ Z.nextFeet, ∀ p, w p ∉ U := by
  rcases layerSize W.high with ⟨_,empty,_⟩|⟨pos,dim⟩
  · refine ⟨W,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Isotopy.stationary H W.b,
      Equiv.refl _,fun f => ?_⟩,rfl,?_⟩
    · exact False.elim ((show f.val ∉ W.nextFeet by simp [empty]) f.property)
    simp [empty]
  have low : Batch H k 0 W.b W.n W.lower := by
    rcases layerBatch W.low with ⟨h,_,_⟩|L
    · rcases layerSize W.low with ⟨_,_,e⟩|⟨p,_⟩
      · exact (chosen.ne_empty e).elim
      exact (p.ne' h).elim
    exact L
  have high : Batch H (k+1) W.b W.c W.m W.upper :=
    (layerBatch W.high).resolve_left (fun h => pos.ne' h.1)
  obtain ⟨s,i,⟨P⟩⟩ := endPiece low
  obtain ⟨t,q,⟨Q⟩⟩ := Simultaneous.firstPiece high
  obtain ⟨D⟩ := Batching.Band.existsBand P Q
  have hb : W.b ∈ Ioo (0:ℝ) 1 :=
    ⟨low.increasing,Q.interval.2.1.trans_le Q.interval.2.2⟩
  obtain ⟨l,r,⟨band⟩⟩ := bandExists H hb (fun x hx => D.reg x
    (show H.h x ∈ Icc D.l D.r by rw [show H.h x = W.b from hx]; exact Ioo_subset_Icc_self D.mid))
  obtain ⟨fin,sep⟩ := footFacts W.high
  have marks := (layerMarkings W.high).1
  obtain ⟨M,_,fit⟩ := family band dim cl W.nextFeet fin marks sep miss ∅
    isClosed_empty (by simp)
  let e := D.iso M.isotopy
  obtain ⟨g,B,L,_⟩ := changeLayer D M.isotopy W.high
  let f : Sheet C (k+1) j → Sheet C (k+1) j := fun w => e ∘ w
  have inj : Function.Injective f := fun w v h => funext fun p => e.injective (congrFun h p)
  let Z : Window H k j := { W with upper := g, nextFeet := f '' W.nextFeet, nextFaces := B, high := L }
  have acts (w) (hw : w ∈ W.nextFeet) (p) :
      f w p ∈ range w ∧ f w p ∉ U ∧ (p.2 = Crossing.disk 0 → f w p = w p) := by
    let x : level H.h W.b := ⟨w p,(marks w hw).2.1 (mem_range_self p)⟩
    change D.act M.isotopy x.val ∈ range w ∧ D.act M.isotopy x.val ∉ U ∧
      (p.2 = Crossing.disk 0 → D.act M.isotopy x.val = w p)
    rw [D.atTop]
    exact fit w hw p x rfl
  refine ⟨Z,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,M.isotopy,
    Equiv.Set.image f W.nextFeet inj,?_⟩,rfl,?_⟩
  · intro w
    refine ⟨funext fun s => (acts _ w.property (s,Crossing.disk 0)).2.2 rfl,?_,?_⟩
    · rintro _ ⟨p,rfl⟩
      exact (acts _ w.property p).1
    intro p
    exact ⟨⟨_,(marks _ w.property).2.1 (mem_range_self p)⟩,rfl,(D.atTop M.isotopy _).symm⟩
  rintro _ ⟨w,hw,rfl⟩ p
  exact (acts w hw p).2.1

end Shrink


/-- Move a compact embedded submanifold past the upper handles. Only
avoidance of the cores is needed on input. -/
theorem liftCore {X : Type*} [TopologicalSpace X] [CompactSpace X] {P : Plots X}
    (W : Window H k j) (chosen : W.faces.Nonempty)
    (f : X → C.W.X) (emb : Embedded H W.b P f)
    (miss : ∀ w ∈ W.nextFeet, Disjoint (range (axis w)) (range f)) :
    ∃ Z : Window H k j, Thinned W Z ∧ Z.lower = W.lower ∧
      ∃ y : X → C.W.X, Through Z.upper f y ∧ Embedded H W.c P y ∧
        ((∀ x, Function.Injective (FundamentalGroup.map (inclMap (level H.h W.c)) x)) →
          ∃ u : C(X,level H.h W.c), (∀ x, (u x).val = y x) ∧
            ∀ (x : X) (p : Path x x),
              (p.map emb.1.continuous).Homotopic (Path.refl (f x)) →
              (p.map u.continuous).Homotopic (Path.refl (u x))) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨Z,thin,lower,avoid⟩ := Shrink.thin W chosen
    (isCompact_range emb.1.continuous).isClosed
    (fun w hw s => Set.disjoint_left.mp (miss w hw) (mem_range_self s))
  have lift (x : X) : ∃ z, Z.upper (f x) z := by
    apply footCover Z.high
    · rw [thin.1]
      exact emb.2.1 (mem_range_self x)
    rintro w hw ⟨p,e⟩
    exact avoid w hw p ⟨x,e.symm⟩
  choose y hy using lift
  refine ⟨Z,thin,lower,y,hy,?_,?_⟩
  · rw [← thin.2.1]
    apply (throughEmbedded P Z.high hy).mp
    rw [thin.1]
    exact emb
  rw [← thin.2.1]
  exact nullAbove Z ⟨f,emb.1.continuous⟩ y hy

/-- Correct the longitude in the incoming exterior, shrink the upper feet
off its core and pull the spanning disk framing back through the exterior. -/
theorem longitude : longitudeType.{u} := by
  intro d r C H W hd conn iso F chosen
  obtain ⟨paths,onto⟩ := TestOldExterior.exterior W hd conn iso F chosen
  obtain ⟨S,once,misses,avoid,emb,mem,smooth,null⟩ :=
    longitudeCore W hd conn iso F chosen paths (fun x => exteriorCorrection W iso x (onto x))
  let : CompactSpace (HandleData.Sphere 2) := Surgery.Radial.sphereCompact
  have core : Embedded H W.b (ambient Subtype.val) (axis S) := ⟨emb,mem,smooth⟩
  obtain ⟨Z,thin,_,y,along,ey,transport⟩ := liftCore W ⟨F,chosen⟩ (axis S) core avoid
  have faces : Z.faces = W.faces := thin.2.2.2.2.2.1
  have hz : F ∈ Z.faces := faces.symm ▸ chosen
  rw [← thin.2.1] at ey transport
  obtain ⟨u,hu,hn⟩ := transport (upperInjection Z hd conn iso F hz)
  have eu : Embedded H Z.c (ambient Subtype.val) (Subtype.val ∘ u) := by
    rw [show Subtype.val ∘ u = y from funext hu]
    exact ey
  obtain ⟨φ,chart,boundary⟩ := TestSpanningChart.spanningChart Z hd conn iso F hz u
    eu.1 eu.2.2 (fun x p => hn x p (null x p))
  refine ⟨H,Z,thin,testFromChart hz S once (by rw [faces]; exact misses) chart ?_⟩
  intro s
  change Z.upper (axis S s) (φ (s.val,0)).val
  rw [boundary,hu]
  exact along s

end
end IndexGeometry.TOP08.TestSphere
