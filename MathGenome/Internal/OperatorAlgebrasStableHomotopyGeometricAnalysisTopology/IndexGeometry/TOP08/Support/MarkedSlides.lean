import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MarkedSlides
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixRealize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ReplacementComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SlideLevelModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SlideReversal

noncomputable section
namespace IndexGeometry.TOP08.MarkedSlides
open IndexGeometry.TOP08.Geometry Surgery Set BandSpec CategoryTheory JointTopology.DiskCopies
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains KTheoryFoundations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {M : Space} {q r n : ℕ} {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
  {p : E → Y}

/-- One change on the level. The lifted point on the first sphere stays fixed.
The track after surgery avoids every protected footprint. -/
theorem oneBand (cl : ClosedSpace M) (orient : Nonempty (GEO12.Orientation M))
    (dim : 5 ≤ M.dim) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (A T : Datum M q r) {K : Type} [Fintype K] (F : K → Datum M q r)
    (sep : let family := Sum.elim (fun _ : Unit => T) (Sum.elim (fun _ : Unit => A) F)
           Pairwise fun i j => Disjoint (range (family i).a) (range (family j).a))
    (x y : S q) (hp : regularCover p) (W D : Set Y) (f : C(M,Y)) (hf : range f ⊆ W)
    (emb : Topology.IsEmbedding f) [PathConnectedSpace (fullLift p (range f))]
    (a t : spherePair q ⟶ liftedPair p W D)
    (ha : ∀ v : S q, p (a.map v).val = f (core A v))
    (ht : ∀ v : S q, p (t.map v).val = f (core T v))
    (ε : ℤˣ) (g : deckGroup p) :
    ∃ (B : Datum M q r) (U : Set (S q)),
      (let family := Sum.elim (fun _ : Unit => T) (Sum.elim (fun _ : Unit => B) F)
       Pairwise fun i j => Disjoint (range (family i).a) (range (family j).a)) ∧
      IsOpen U ∧ x ∉ closure U ∧ (∀ z : Foot q r, z.1 ∉ U → B.a z = A.a z) ∧
      Across A B T (⋃ k, range (F k).a) U ∧
      ∃ b : spherePair q ⟶ liftedPair p W D,
        (∀ v : S q, p (b.map v).val = f (core B v)) ∧ b.map x = a.map x ∧
        ∀ z : H (spherePair q) q, pushH q b z =
          (show H (liftedPair p W D) q from pushH q a z) +
            (show H (liftedPair p W D) q from
              (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom
                (MonoidAlgebra.single g ε.val) (pushH q t z)) := by
  obtain ⟨γ,l,hl⟩ := Bands.pathForLabel hp f emb (ha x) (ht y) g
  obtain ⟨B,U,start,patch,_,apart,_,edges⟩ := Bands.geometry cl orient dim hq hr
    (fun _ : Unit => T) (fun _ : Unit => A) F sep 1 (fun _ => ()) (fun _ => ())
    (fun _ => x) (fun _ => y) (fun _ => γ) (fun _ => ε)
  have step := edges ∅ 0 (by simp)
  dsimp only at step
  rw [start] at step
  obtain ⟨_,off,_,across,h,add⟩ := step
  refine ⟨B (insert 0 ∅) (), U 0, apart _, (patch 0).1, (patch 0).2, off, ?_, ?_⟩
  · simpa using across
  · exact add hp W D f hf (by simp) a t ha ht g l hl

section Matrix
variable {G : Type} [Group G] (A : FiniteGL (RingOf G) n) (i j : Fin n) (ne : i ≠ j)
include ne

theorem upperEntry (c : RingOf G) (a b : Fin n) :
    (finiteTransvection i j ne c * A).val a b =
      A.val a b + if a = i then c * A.val j b else 0 := by
  rw [Units.val_mul, finiteTransvection_val, add_mul, one_mul, Matrix.add_apply]
  by_cases h : a = i
  · subst a
    simp
  · simp [h]

theorem lowerEntry (c : RingOf G) (a b : Fin n) :
    (A * finiteTransvection i j ne c).val a b =
      A.val a b + if b = j then A.val a i * c else 0 := by
  rw [Units.val_mul, finiteTransvection_val, mul_add, mul_one, Matrix.add_apply]
  by_cases h : b = j
  · subst b
    simp
  · simp [h]

/-- The signed count in reversed order. -/
def dual (s : ℤˣ) (X : Matrix (Fin n) (Fin n) (RingOf G)) :=
  Matrix.of fun a b => s.val • bar (X b a)

/-- The common orientation sign is unchanged. The coefficient acts on
the left in the reversed presentation, and on the right before reversal. -/
theorem dualSlide (c : RingOf G) (s : ℤˣ) :
    dual s (A * finiteTransvection i j ne c).val =
      (finiteTransvection j i ne.symm (bar c)).val * dual s A.val := by
  ext a b : 1
  rw [finiteTransvection_val,add_mul,one_mul,Matrix.add_apply]
  simp only [dual,Matrix.of_apply,lowerEntry A i j ne]
  by_cases h : a = j
  · subst a
    simp [Bands.bar_mul,smul_add, ← mul_assoc, Int.cast_commute s.val (bar c) |>.eq]
  · simp [h]

end Matrix

/-- Split off the target and the moving sphere, keeping the remaining
indices available as the protected family in the framed track. -/
private theorem splitApart (A : Fin n → Datum M q r) (i j : Fin n) (ne : i ≠ j) :
    let K := {k : Fin n // k ≠ i ∧ k ≠ j}
    let family := Sum.elim (fun _ : Unit => A j)
      (Sum.elim (fun _ : Unit => A i) (fun k : K => A k.val))
    (Pairwise fun a b => Disjoint (range (family a).a) (range (family b).a)) ↔
      Pairwise fun a b => Disjoint (range (A a).a) (range (A b).a) := by
  intro K family
  let e : Unit ⊕ Unit ⊕ K → Fin n := Sum.elim (fun _ => j) (Sum.elim (fun _ => i) Subtype.val)
  have inj : Function.Injective e := by
    rintro (u | u | ⟨u,hu,hu'⟩) (v | v | ⟨v,hv,hv'⟩) <;>
      simp [e,ne,ne.symm] <;> grind
  have sur : Function.Surjective e := by
    intro k
    by_cases hi : k = i
    · exact ⟨.inr (.inl ()),hi.symm⟩
    by_cases hj : k = j
    · exact ⟨.inl (),hj.symm⟩
    exact ⟨.inr (.inr ⟨k,hi,hj⟩),rfl⟩
  have eq : family = A ∘ e := by
    funext a
    rcases a with _ | _ | _ <;> rfl
  rw [eq]
  constructor
  · intro h a b
    obtain ⟨u,rfl⟩ := sur a
    obtain ⟨v,rfl⟩ := sur b
    exact fun huv => h (fun eq => huv (congrArg e eq))
  · exact fun h _ _ huv => h (inj.ne huv)

/-- An indexed family of framed attaching maps, together with its lifts and
the full matrix of their relative classes. The matrix can already be in
reversed order. -/
theorem levelSlide {G : Type} [Group G]
    (cl : ClosedSpace M) (orient : Nonempty (GEO12.Orientation M))
    (dim : 5 ≤ M.dim) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (A : Fin n → Datum M q r)
    (sep : Pairwise fun i j => Disjoint (range (A i).a) (range (A j).a))
    (x : S q) (hp : regularCover p) (W D : Set Y) (f : C(M,Y)) (hf : range f ⊆ W)
    (emb : Topology.IsEmbedding f) [PathConnectedSpace (fullLift p (range f))]
    (a : Fin n → (spherePair q ⟶ liftedPair p W D))
    (ha : ∀ k (v : S q), p ((a k).map v).val = f (core (A k) v))
    (i j : Fin n) (ne : i ≠ j)
    (R R' : Matrix (Fin n) (Fin n) (RingOf G))
    (change : ∀ k l, R' k l = R k l + if k = i then R j l else 0)
    (φ : RingOf G →+* RingOf (deckGroup p))
    (c : Fin n → H (liftedPair p W D) q)
    (z : Fin n → H (spherePair q) q) (ε : ℤˣ) (sign : z j = ε.val • z i)
    (rows : ∀ k, pushH q (a k) (z k) =
      ∑ l, (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom (φ (R k l)) (c l)) :
    ∃ (B : Fin n → Datum M q r) (b : Fin n → (spherePair q ⟶ liftedPair p W D))
      (U : Set (S q)),
      (Pairwise fun k l => Disjoint (range (B k).a) (range (B l).a)) ∧
      (∀ k, k ≠ i → B k = A k ∧ b k = a k) ∧
      IsOpen U ∧ x ∉ closure U ∧ (∀ v : Foot q r, v.1 ∉ U → (B i).a v = (A i).a v) ∧
      Across (A i) (B i) (A j) (⋃ k : {k // k ≠ i ∧ k ≠ j}, range (A k.val).a) U ∧
      (∀ k (v : S q), p ((b k).map v).val = f (core (B k) v)) ∧
      (b i).map x = (a i).map x ∧
      ∀ k, pushH q (b k) (z k) =
        ∑ l, (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom (φ (R' k l)) (c l) := by
  obtain ⟨P,U,apart,op,base,off,track,u,pu,bu,add⟩ := oneBand cl orient dim hq hr
    (A i) (A j) (fun k : {k // k ≠ i ∧ k ≠ j} => A k.val)
    ((splitApart A i j ne).mpr sep) x x hp W D f hf emb (a i) (a j) (ha i) (ha j) ε 1
  let B := Function.update A i P
  let b := Function.update a i u
  have bi : b i = u := Function.update_self ..
  have Bi : B i = P := Function.update_self ..
  have keep : ∀ k, k ≠ i → B k = A k ∧ b k = a k :=
    fun k h => ⟨Function.update_of_ne h ..,Function.update_of_ne h ..⟩
  refine ⟨B,b,U,?_,keep,op,base,by rw [Bi]; exact off,by rw [Bi]; exact track,?_,
    by rw [bi]; exact bu,?_⟩
  · apply (splitApart B i j ne).mp
    have fixed : (fun k : {k // k ≠ i ∧ k ≠ j} => B k.val) =
        fun k => A k.val := funext fun k => (keep _ k.property.1).1
    rw [Bi,(keep j ne.symm).1,fixed]
    exact apart
  · intro k
    by_cases h : k = i
    · rw [h,bi,Bi]; exact pu
    · rw [(keep k h).1,(keep k h).2]; exact ha k
  · intro k
    by_cases h : k = i
    · subst k
      rw [bi,add]
      have term : (rep (action p (MonoidHom.id _) W D) q).asAlgebraHom
          (MonoidAlgebra.single 1 ε.val) (pushH q (a j) (z i)) = pushH q (a j) (z j) := by
        rw [sign]
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          simp only [Units.val_one,Units.val_neg,one_smul,neg_one_zsmul,MonoidAlgebra.single_neg,
            map_neg,← MonoidAlgebra.one_def,map_one] <;> rfl
      rw [term,rows,rows,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [change,ite_eq_left rfl,map_add,map_add]
      rfl
    · rw [(keep k h).2,rows]
      simp only [change,ite_eq_right h,add_zero]

open P202Specs.LocalOrientation

/-- Choose the orientation of the copy using the actual generators
of the two disks. This works after any common boundary map. -/
theorem boundarySign {V Z : Type} [AddCommGroup V] [m : Module ℤ V] [AddCommGroup Z]
    (δ : V →+ Z) {v w : V} (hv : IsGenerator ℤ v) (hw : IsGenerator ℤ w) :
    ∃ ε : ℤˣ, δ w = ε.val • δ v := by
  have eq : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  subst m
  obtain ⟨a,ha⟩ := hv.surjective w
  obtain ⟨b,hb⟩ := hw.surjective v
  change a • v = w at ha
  change b • w = v at hb
  have h : b * a = 1 := hv.injective (by
    change (b * a) • v = (1 : ℤ) • v
    rw [mul_smul,ha,hb,one_smul])
  exact ⟨⟨a,b,(mul_comm a b).trans h,h⟩,by change δ w = a • δ v; rw [← map_zsmul,ha]⟩

theorem forwardRows {G : Type} [Group G] (A : FiniteGL (RingOf G) n)
    (i j : Fin n) (ne : i ≠ j) (k l : Fin n) :
    (finiteTransvection i j ne 1 * A).val k l =
      A.val k l + if k = i then A.val j l else 0 := by
  rw [upperEntry,one_mul]

theorem backwardRows {G : Type} [Group G] (A : FiniteGL (RingOf G) n)
    (i j : Fin n) (ne : i ≠ j) (s : ℤˣ) (k l : Fin n) :
    dual s (A * finiteTransvection i j ne 1).val k l =
      dual s A.val k l + if k = j then dual s A.val i l else 0 := by
  simp only [dual,Matrix.of_apply,lowerEntry A i j ne,mul_one,map_add,smul_add]
  split <;> simp

open JointTopology JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskSpec JointTopology.Incidence HomologicalComplex
open P202Specs.SpheresDisks P202Specs.ChainLES P202Specs.CompactOrientation
open MatrixDualSpec MatrixPairedTrace

variable {d k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}

def boundaryClass (k : ℕ)
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))) :
    H (diskPair (k+1)) (↑(k+1 : ℕ)) →+ H (spherePair k) k :=
  (pushH k (Link.Double.param k)).hom.toAddMonoidHom.comp
    ((absoluteToSupported ℤ (Surface k) k).toAddMonoidHom.comp
      (connecting e (↑(k+1 : ℕ)) k (by simp)).hom.toAddMonoidHom)

/-- Recover the lifted attaching spheres from the actual lifted upper disks.
The lower disk lifts, orientations and order are kept throughout. -/
theorem sphereRows (T : TwoLayer C k) {p : E → C.W.X} (hp : regularCover p)
    {R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))} (h : incidenceAt T p R)
    (i : Fin n) :
    let Q := liftedPair p (range T.upper.old) (bottom T)
    ∃ (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
      (c : Fin n → (diskPair k ⟶ Q)) (z : Fin n → H (diskPair k) k)
      (a : Fin n → (spherePair k ⟶ Q))
      (w : Fin n → H (diskPair (k+1)) (↑(k+1 : ℕ)))
      (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))),
      (∀ l, IsGenerator ℤ (z l) ∧ IsGenerator ℤ (w l)) ∧
      (∀ l x, p ((c l).map x).val = T.upper.old (T.lower.afterStrip
        ((lo l).val.2 (axis k (d+1-k) (OneLayer.coord k x))))) ∧
      (∀ l (x : Surface k), p ((a l).map ((Link.Double.param k).map x)).val =
        T.upper.old (T.intermediate.outgoing.map ((hi l).val.1.a
          (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))) ∧
      ∀ l, pushH k (a l) (boundaryClass k e (w l)) =
        ∑ b, (rep (action p (MonoidHom.id _) (range T.upper.old) (bottom T)) k).asAlgebraHom
          (R l b) (pushH k (c b) (z b)) := by
  intro Q
  obtain ⟨lo,hi,seq,c,u,z,w,gen,lc,uc,rows⟩ := h
  have sub : bottom T ⊆ range T.upper.old := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨e,_⟩ := connectingDisk sub seq (u i) (w i)
  let b := fun l => sphereMap (bottom T) (u l)
  choose a pa ea using fun l => Link.Double.transport hp (b l)
    ⟨fun x => p ((b l).map x.1).val,
      (P202.Topology.coveringContinuous E C.W.X p hp.1).comp
        (continuous_subtype_val.comp ((b l).map.hom.continuous.comp continuous_fst))⟩
    (fun x => ((b l).map x.1).property) (fun _ => rfl)
  refine ⟨lo,hi,c,z,a,w,e,gen,lc,fun l x => (pa l x).trans
    (upperBoundary T (hi l) (u l) (uc l) x),fun l => ?_⟩
  obtain ⟨e',eq⟩ := connectingDisk sub seq (u l) (w l)
  exact (ea l (absoluteToSupported ℤ (Surface k) k
    (connecting e' (↑(k+1 : ℕ)) k (by simp) (w l)))).trans (eq.symm.trans (rows l))

/-- Reconstruct the differential after reattachment, allowing different
choices of orientation on all upper disks. -/
theorem ofSphereRows (T : TwoLayer C k) {p : E → C.W.X} [ConnectedSpace E]
    (hp : regularCover p) (hk : 1 ≤ k)
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)))
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
    (c : Fin n → (diskPair k ⟶ liftedPair p (range T.upper.old) (bottom T)))
    (z : Fin n → H (diskPair k) k)
    (a : Fin n → (spherePair k ⟶ liftedPair p (range T.upper.old) (bottom T)))
    (w : Fin n → H (diskPair (k+1)) (↑(k+1 : ℕ)))
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (gen : ∀ l, IsGenerator ℤ (z l) ∧ IsGenerator ℤ (w l))
    (lc : ∀ l x, p ((c l).map x).val = T.upper.old (T.lower.afterStrip
        ((lo l).val.2 (axis k (d+1-k) (OneLayer.coord k x)))))
    (pa : ∀ l (x : Surface k), p ((a l).map ((Link.Double.param k).map x)).val =
        T.upper.old (T.intermediate.outgoing.map ((hi l).val.1.a
          (⟨x.val.val,x.property⟩,⟨0,by simp⟩))))
    (rows : ∀ l, pushH k (a l) (boundaryClass k e (w l)) =
        ∑ b, (rep (action p (MonoidHom.id _) (range T.upper.old) (bottom T)) k).asAlgebraHom
          (R l b) (pushH k (c b) (z b))) : incidenceAt T p R := by
  let := surfaceConnected hk
  let b := fun l => Link.Double.param k ≫ a l
  choose u pu bu using fun l => upperLift hp T (hi l) (fun x => ((b l).map x).val)
    (continuous_subtype_val.comp (b l).map.hom.continuous) (pa l)
  obtain ⟨_,_,seq,_⟩ := Handles.stages T hp
  refine ⟨lo,hi,seq,c,u,z,w,gen,lc,pu,fun l => ?_⟩
  have sub : bottom T ⊆ range T.upper.old := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨_,eq⟩ := connectingDisk sub seq (u l) (w l)
  have be : sphereMap (bottom T) (u l) = b l := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact fun x => Subtype.ext (bu l x)
  rw [be,show pushH k (b l) = pushH k (Link.Double.param k) ≫ pushH k (a l) by
    simp only [b,pushH,Functor.map_comp]] at eq
  exact eq.trans (rows l)

omit [TopologicalSpace Y] in
/-- A comparison on the lifted lower pair suffices for reading the new
matrix. No equality of the old embeddings into the two bodies is required. -/
theorem transportSpheres {G : Type} [Group G] {p : E → Y} {V A : Set Y}
    (T : TwoLayer C k) {D : Type} [TopologicalSpace D] [ConnectedSpace D]
    {p' : D → C.W.X} (hp : regularCover p') (hk : 1 ≤ k)
    (R : Matrix (Fin n) (Fin n) (RingOf G))
    (σ : G →* deckGroup p) (τ : G →* deckGroup p')
    (u : liftedPair p V A ⟶ liftedPair p' (range T.upper.old) (bottom T))
    (comm : ∀ g, (pairAction p V A (σ g)).asHom ≫ u =
      u ≫ (pairAction p' (range T.upper.old) (bottom T) (τ g)).asHom)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
    (c : Fin n → (diskPair k ⟶ liftedPair p V A))
    (z : Fin n → H (diskPair k) k)
    (a : Fin n → (spherePair k ⟶ liftedPair p V A))
    (w : Fin n → H (diskPair (k+1)) (↑(k+1 : ℕ)))
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (gen : ∀ l, IsGenerator ℤ (z l) ∧ IsGenerator ℤ (w l))
    (lc : ∀ l x, p' (u.map ((c l).map x)).val = T.upper.old (T.lower.afterStrip
        ((lo l).val.2 (axis k (d+1-k) (OneLayer.coord k x)))))
    (pa : ∀ l (x : Surface k), p' (u.map ((a l).map ((Link.Double.param k).map x))).val =
        T.upper.old (T.intermediate.outgoing.map ((hi l).val.1.a
          (⟨x.val.val,x.property⟩,⟨0,by simp⟩))))
    (rows : ∀ l, pushH k (a l) (boundaryClass k e (w l)) =
        ∑ b, (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom
          (MonoidAlgebra.mapDomainRingHom ℤ σ (R l b)) (pushH k (c b) (z b))) :
    incidenceAt T p' (R.map (MonoidAlgebra.mapDomainRingHom ℤ τ)) := by
  refine ofSphereRows T hp hk _ lo hi (fun l => c l ≫ u) z (fun l => a l ≫ u)
    w e gen lc pa (fun l => ?_)
  have applyTwice {Q : P202Specs.RelativeSingularChains.Pair.{0}}
      (v : Q ⟶ liftedPair p V A) (t : H Q k) :
      pushH k (v ≫ u) t = pushH k u (pushH k v t) := by
    simp only [pushH,Functor.map_comp,ModuleCat.comp_apply]
  rw [applyTwice,rows,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [applyTwice]
  exact CoverMap.transportAction u σ τ comm _ (R l b) _

/-- Perform a row slide on a level representing the specified upper
attachments. The input differential is the full two-layer differential,
and the output rows are in its lifted intermediate pair. -/
theorem slideRows {G : Type} [Group G] (T : TwoLayer C k) {p : E → C.W.X}
    (hp : regularCover p) (σ : G →* deckGroup p)
    (R R' : Matrix (Fin n) (Fin n) (RingOf G)) (i j : Fin n) (ne : i ≠ j)
    (change : ∀ l m, R' l m = R l m + if l = i then R j m else 0)
    (inc : incidenceAt T p (R.map (MonoidAlgebra.mapDomainRingHom ℤ σ)))
    (cl : ClosedSpace M) (orient : Nonempty (GEO12.Orientation M))
    (dim : 5 ≤ M.dim) (hk : 1 ≤ k) (hr : 1 ≤ r) (x : S k)
    (f : C(M,C.W.X)) (hf : range f ⊆ range T.upper.old)
    (emb : Topology.IsEmbedding f) [PathConnectedSpace (fullLift p (range f))]
    (A : {m // m ∈ blocks T.upper} → Datum M k r)
    (sep : _root_.Pairwise fun l m => Disjoint (range (A l).a) (range (A m).a))
    (att : ∀ l (v : Surface k), f (core (A l) ((Link.Double.param k).map v)) =
        T.upper.old (T.intermediate.outgoing.map (l.val.1.a
          (⟨v.val.val,v.property⟩,⟨0,by simp⟩)))) :
    let Q := liftedPair p (range T.upper.old) (bottom T)
    ∃ (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
      (B : Fin n → Datum M k r) (U : Set (S k))
      (c : Fin n → (diskPair k ⟶ Q)) (z : Fin n → H (diskPair k) k)
      (b : Fin n → (spherePair k ⟶ Q))
      (w : Fin n → H (diskPair (k+1)) (↑(k+1 : ℕ)))
      (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))),
      (_root_.Pairwise fun l m => Disjoint (range (B l).a) (range (B m).a)) ∧
      (∀ l, l ≠ i → B l = A (hi l)) ∧
      IsOpen U ∧ x ∉ closure U ∧ (∀ v : Foot k r, v.1 ∉ U → (B i).a v = (A (hi i)).a v) ∧
      Across (A (hi i)) (B i) (A (hi j))
        (⋃ l : {l // l ≠ i ∧ l ≠ j}, range (A (hi l.val)).a) U ∧
      (∀ l, IsGenerator ℤ (z l) ∧ IsGenerator ℤ (w l)) ∧
      (∀ l v, p ((c l).map v).val = T.upper.old (T.lower.afterStrip
        ((lo l).val.2 (axis k (d+1-k) (OneLayer.coord k v))))) ∧
      (∀ l (v : S k), p ((b l).map v).val = f (core (B l) v)) ∧
      ∀ l, pushH k (b l) (boundaryClass k e (w l)) =
        ∑ m, (rep (action p (MonoidHom.id _) (range T.upper.old) (bottom T)) k).asAlgebraHom
          (MonoidAlgebra.mapDomainRingHom ℤ σ (R' l m)) (pushH k (c m) (z m)) := by
  intro Q
  obtain ⟨lo,hi,c,z,a,w,e,gen,lc,pa,rows⟩ := sphereRows T hp inc i
  have ha (l : Fin n) (v : S k) : p ((a l).map v).val = f (core (A (hi l)) v) := by
    obtain ⟨u,rfl⟩ := (P202.SpheresDisks.diskBoundaryHomeomorph (k+1)).surjective v
    exact (pa l u).trans (att _ u).symm
  obtain ⟨ε,hε⟩ := boundarySign (boundaryClass k e) (gen i).2 (gen j).2
  obtain ⟨B,b,U,apart,keep,op,base,off,track,pb,_,newRows⟩ :=
    levelSlide cl orient dim hk hr (A ∘ hi) (fun _ _ h => sep (hi.injective.ne h))
      x hp _ _ f hf emb a ha i j ne R R' change (MonoidAlgebra.mapDomainRingHom ℤ σ)
      (fun l => pushH k (c l) (z l)) (fun l => boundaryClass k e (w l)) ε hε rows
  exact ⟨lo,hi,B,U,c,z,b,w,e,apart,fun l h => (keep l h).1,op,base,off,track,
    gen,lc,pb,newRows⟩

namespace Reach
open Topology
open private compactCut from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
  {π : E → X}

/-- Connectedness of the full preimage is invariant under a strong
deformation in any embedded subspace of the base. -/
theorem deform (hp : regularCover π) {j : Z → X} (ej : IsEmbedding j)
    {A : Set Z} {H} (h : CoreData.Strong A H) :
    IsConnected (fullLift π (range j)) ↔ IsConnected (fullLift π (j '' A)) := by
  obtain ⟨_,K,_,_,⟨c,z,toA,fix⟩,_⟩ := LayerLift.motion hp ej h
  let U := fullLift π (range j)
  let V := fullLift π (j '' A)
  have sub : V ⊆ U := fun _ ⟨x,_,e⟩ => ⟨x,e⟩
  let r (x : U) := (K (1,x)).val
  have cr : Continuous r := continuous_subtype_val.comp (c.comp (continuous_const.prodMk continuous_id))
  constructor
  · intro hu
    let := isConnected_iff_connectedSpace.mp hu
    have eq : range r = V := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩
        exact toA u
      · exact fun hx => ⟨⟨x,sub hx⟩,congrArg Subtype.val (fix 1 ⟨x,sub hx⟩ hx)⟩
    change _root_.IsConnected V
    rw [← eq]
    exact isConnected_range cr
  · intro hv
    obtain ⟨a,ha⟩ := hv.nonempty
    refine ⟨⟨a,sub ha⟩,isPreconnected_of_forall a fun y hy => ?_⟩
    let u : U := ⟨y,hy⟩
    let f (t : unitInterval) := (K (t,u)).val
    have cf : Continuous f := continuous_subtype_val.comp (c.comp (continuous_id.prodMk continuous_const))
    refine ⟨V ∪ range f,union_subset sub (range_subset_iff.mpr fun t => (K (t,u)).property),
      .inl ha,.inr ⟨0,congrArg Subtype.val (z u)⟩,?_⟩
    exact hv.isPreconnected.union (f 1) (toA u) ⟨1,rfl⟩ (isConnected_range cf).isPreconnected

variable [T2Space X] [ConnectedSpace E]

/-- Adding one lifted block does not change connectedness when the
portion on the original set is connected in its block coordinates. -/
theorem block (hp : regularCover π) {b : Handle k q → X} (eb : IsEmbedding b)
    {A : Set X} (ca : IsClosed A) (meet : _root_.IsConnected (b ⁻¹' A)) :
    IsConnected (fullLift π A) ↔ IsConnected (fullLift π (A ∪ range b)) := by
  obtain ⟨ex,all⟩ := LayerLift.copies hp eb
  obtain ⟨l,cl,pl⟩ := ex
  obtain ⟨_,closed,uniq,lf,_⟩ := all l cl pl
  let f (g : deckGroup π) := g.val ∘ l
  let U := fullLift π A
  let V := fullLift π (A ∪ range b)
  have sub : U ⊆ V := fun _ hx => .inl hx
  have pr (g : deckGroup π) (x) : π (f g x) = b x :=
    (g.property _).trans (congrFun pl x)
  have conn (g : deckGroup π) : IsConnected (U ∩ range (f g)) := by
    have eq : U ∩ range (f g) = f g '' (b ⁻¹' A) := by
      ext y
      constructor
      · rintro ⟨h,x,rfl⟩
        exact ⟨x,show b x ∈ A from (pr g x) ▸ (show π (f g x) ∈ A from h),rfl⟩
      · rintro ⟨x,h,rfl⟩
        exact ⟨show π (f g x) ∈ A by rw [pr]; exact h,_,rfl⟩
    rw [eq]
    exact meet.image _ (closed g).continuous.continuousOn
  have cover (x) (hx : x ∈ V) : x ∈ U ∨ ∃ g, x ∈ range (f g) := by
    rcases hx with h|h
    · exact .inl h
    · exact .inr (uniq x h).exists
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h.nonempty
    refine ⟨⟨a,sub ha⟩,isPreconnected_of_forall a fun y hy => ?_⟩
    rcases cover y hy with u|⟨g,hg⟩
    · exact ⟨U,sub,ha,u,h.isPreconnected⟩
    have disks (m : ℕ) : ConnectedSpace (HandleData.Disk m) := by
      have cv : Convex ℝ {x : JointTopology.HandleData.V m | ‖x‖ ≤ 1} := by
        simpa [Metric.closedBall] using convex_closedBall (0 : JointTopology.HandleData.V m) (1 : ℝ)
      exact isConnected_iff_connectedSpace.mp (cv.isConnected ⟨0,by simp⟩)
    let := disks k
    let := disks q
    have connB : ConnectedSpace (Handle k q) := by unfold Handle; infer_instance
    exact ⟨U ∪ range (f g),union_subset sub (range_subset_iff.mpr fun x =>
      .inr ⟨x,(pr g x).symm⟩),.inl ha,.inr hg,h.isPreconnected.union'
        (conn g).nonempty (isConnected_range (closed g).continuous).isPreconnected⟩
  · intro h
    apply Access.removePieces h (ca.preimage (P202.Topology.covering_to_library hp.1).continuous)
      sub (fun g => range (f g)) _ _ conn cover
    · intro s
      rw [show (⋃ g ∈ s, range (f g)) = ⋃ g : s, range (f g.val) by ext; simp]
      exact (lf.comp_injective Subtype.val_injective).isClosed_iUnion
        (fun g => (closed g.val).isClosed_range)
    · intro g t ne
      apply disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ht
      obtain ⟨_,_,unique⟩ := uniq (f g x) ⟨x,(pr g x).symm⟩
      exact ne ((unique g ⟨x,rfl⟩).trans (unique t ht).symm)

variable {W P : Body.{0} (d+1)} {F : Face W L} {G : Face P N}
  {a : Framing L k q}

omit [T2Space X] in
theorem oldWall (S : Step F G a) {j : P.X → X} (ej : IsEmbedding j) (hk : 2 ≤ k) :
    _root_.IsConnected ((j ∘ S.glue.block) ⁻¹' range (j ∘ S.glue.old)) := by
  have eq : (j ∘ S.glue.block) ⁻¹' range (j ∘ S.glue.old) =
      range (@wall k q) := by
    ext y
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨z,_,e⟩ := (S.glue.meet x y).mp (ej.injective h)
      exact ⟨z,e⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,congrArg j ((S.glue.meet _ _).mpr ⟨z,rfl,rfl⟩)⟩
  rw [eq]
  let := Access.wallConnected hk q
  exact isConnected_range (by unfold wall; fun_prop)

omit [T2Space X] in
theorem newWall (S : Step F G a) {j : P.X → X} (ej : IsEmbedding j) (hq : 2 ≤ q) :
    _root_.IsConnected ((j ∘ S.glue.block) ⁻¹' range (j ∘ G.map)) := by
  have eq : (j ∘ S.glue.block) ⁻¹' range (j ∘ G.map) =
      range (@free k q) := by
    ext y
    constructor
    · rintro ⟨x,h⟩
      have he : G.map x = S.glue.block y := ej.injective h
      obtain ⟨u,rfl⟩ := S.endMap.quotientMap.surjective x
      rcases u with u|u
      · change G.map (S.endMap.keep u) = _ at he
        rw [S.oldEnd] at he
        obtain ⟨z,hz,rfl⟩ := (S.glue.meet _ _).mp he
        have ez : a.a z = u.val := (CollarMotion.faceInj F) hz
        have hy : ‖z.2.val‖ = 1 := z.2.property.eq_or_lt.resolve_right fun lt =>
          u.property ⟨z,lt,ez⟩
        exact ⟨(⟨z.2.val,hy⟩,⟨z.1.val,z.1.property.le⟩),rfl⟩
      · exact ⟨u,S.glue.blockEmb.injective ((S.newEnd u).symm.trans he)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,congrArg j (S.newEnd u)⟩
  rw [eq]
  let := Access.wallConnected hq k
  exact isConnected_range (by unfold free wall; fun_prop)

theorem stepLevel (hp : regularCover π) (S : Step F G a)
    {j : P.X → X} (ej : IsEmbedding j) (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hc : IsConnected (fullLift π (range (j ∘ S.glue.old ∘ F.map)))) :
    IsConnected (fullLift π (range (j ∘ G.map))) := by
  let := L.closed.1
  let := N.closed.1
  have eb := ej.comp S.glue.blockEmb
  have ca := isCompact_range (ej.continuous.comp (S.glue.oldEmb.continuous.comp
    (CollarMotion.faceEmbedding F).continuous))
  have cb := isCompact_range (ej.continuous.comp (CollarMotion.faceEmbedding G).continuous)
  have eq : range (j ∘ S.glue.old ∘ F.map) ∪ range (j ∘ S.glue.block) =
      range (j ∘ G.map) ∪ range (j ∘ S.glue.block) := by
    apply Subset.antisymm <;> refine union_subset ?_ subset_union_right
    · rintro _ ⟨x,rfl⟩
      by_cases hx : x ∈ SurgeryData.complement a
      · exact .inl ⟨_,congrArg j (S.oldEnd ⟨x,hx⟩)⟩
      · obtain ⟨z,_,rfl⟩ := not_not.mp hx
        exact .inr ⟨_,congrArg j ((S.glue.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨u,rfl⟩ := S.endMap.quotientMap.surjective x
      rcases u with u|u
      · exact .inl ⟨u.val,congrArg j (S.oldEnd u).symm⟩
      · exact .inr ⟨_,congrArg j (S.newEnd u).symm⟩
  have wallEq : (j ∘ S.glue.block) ⁻¹' range (j ∘ S.glue.old ∘ F.map) =
      (j ∘ S.glue.block) ⁻¹' range (j ∘ S.glue.old) := by
    ext y
    constructor
    · rintro ⟨x,h⟩
      exact ⟨F.map x,h⟩
    · rintro ⟨x,h⟩
      obtain ⟨z,ex,_⟩ := (S.glue.meet _ _).mp (ej.injective h)
      exact ⟨a.a z,(congrArg (j ∘ S.glue.old) ex).trans h⟩
  apply (block hp eb cb.isClosed (newWall S ej hq)).mpr
  rw [← eq]
  exact (block hp eb ca.isClosed (wallEq.symm ▸ oldWall S ej hk)).mp hc

/-- In a batch above a cylinder, connectivity of the lifted body
passes to the outgoing level. Only the lower bounds on the two
indices are used. -/
theorem batch (hp : regularCover π) {I : Cobordism N L} (cyl : Cylinder I)
    {L' : HandleData.Closed.{0} d} {G' : Face P L'} {u ms}
    (B : Batch I.outgoing k q G' u ms) (hk : 2 ≤ k) (hq : 2 ≤ q)
    {j : P.X → X} (ej : IsEmbedding j) (hc : IsConnected (fullLift π (range j))) :
    IsConnected (fullLift π (range (j ∘ G'.map))) ∧
      IsConnected (fullLift π (range (j ∘ u ∘ I.incoming.map))) := by
  induction B with
  | start G f hf hg =>
    obtain ⟨hf,g,hg',lg,rg⟩ := hf
    have ef : IsEmbedding f := (show I.W.X ≃ₜ _ from
      ⟨⟨f,g,lg,rg⟩,continuous_iff_continuousAt.mpr (fun x => (hf x).1),
        continuous_iff_continuousAt.mpr (fun x => (hg' x).1)⟩).isEmbedding
    let J := j ∘ f ∘ cyl.j
    have eJ := ej.comp (ef.comp cyl.product.1.1.isEmbedding)
    have hc' : IsConnected (fullLift π (range J)) := by
      unfold J
      rw [(rg.surjective.comp cyl.product.2).range_comp]
      exact hc
    let top (x : N.X) := (x,(1 : unitInterval))
    let H (z : unitInterval × (N.X × unitInterval)) :=
      (z.2.1,unitInterval.symm (unitInterval.symm z.2.2 * unitInterval.symm z.1))
    have hH : CoreData.Strong (range top) H := by
      refine ⟨by unfold H; fun_prop,?_,?_,?_⟩
      · intro x; simp [H]
      · intro x; exact ⟨x.1,by simp [H,top]⟩
      · rintro t _ ⟨x,rfl⟩; simp [H,top]
    have ht : J '' range top = range (j ∘ G.map) := by
      rw [Set.range_comp j G.map,hg,Set.range_comp f I.outgoing.map,← cyl.top]
      rw [← Set.range_comp,← Set.range_comp,← Set.range_comp]
      rfl
    rw [← ht]
    refine ⟨(deform hp eJ hH).mp hc',?_⟩
    obtain ⟨_,strong⟩ := Access.cylinderMotion cyl
    rw [show j ∘ f ∘ I.incoming.map = (j ∘ f) ∘ I.incoming.map from rfl, Set.range_comp]
    apply (deform hp (ej.comp ef) strong).mp
    rw [rg.surjective.range_comp]
    exact hc
  | @add W M H f ms prev P L' G a b S tr ap loc ih =>
    let := compactCut prev I.compact
    have old := ej.comp S.glue.oldEmb
    have eq : range (j ∘ S.glue.old) ∪ range (j ∘ S.glue.block) = range j := by
      apply Subset.antisymm
      · exact union_subset (range_comp_subset_range _ _) (range_comp_subset_range _ _)
      · rintro _ ⟨y,rfl⟩
        obtain ⟨x,rfl⟩ := S.glue.quotientMap.surjective y
        rcases x with x|x
        · exact .inl ⟨x,rfl⟩
        · exact .inr ⟨x,rfl⟩
    have co := (block hp (ej.comp S.glue.blockEmb)
      (isCompact_range old.continuous).isClosed (oldWall S ej hk)).mpr (eq.symm ▸ hc)
    obtain ⟨out,base⟩ := ih old co
    exact ⟨stepLevel hp S ej hk hq out,base⟩

omit [T2Space X] [ConnectedSpace E] in
theorem through (hp : regularCover π) {G' : Face P L} {s} (e : Extension F G' s)
    {j : P.X → X} (ej : IsEmbedding j)
    (hc : IsConnected (fullLift π (range (j ∘ s ∘ F.map)))) :
    IsConnected (fullLift π (range (j ∘ G'.map))) := by
  cases e with
  | skip => exact hc
  | strip G t bot top =>
    let botMap (x : L.X) := (x,(0 : unitInterval))
    let topMap (x : L.X) := (x,(1 : unitInterval))
    let H (z : unitInterval × (L.X × unitInterval)) :=
      (z.2.1,z.2.2 * unitInterval.symm z.1)
    let K (z : unitInterval × (L.X × unitInterval)) :=
      (z.2.1,unitInterval.symm (unitInterval.symm z.2.2 * unitInterval.symm z.1))
    have hH : CoreData.Strong (range botMap) H := by
      refine ⟨by unfold H; fun_prop,?_,?_,?_⟩
      · intro x; simp [H]
      · intro x; exact ⟨x.1,by simp [H,botMap]⟩
      · rintro v _ ⟨x,rfl⟩; simp [H,botMap]
    have hK : CoreData.Strong (range topMap) K := by
      refine ⟨by unfold K; fun_prop,?_,?_,?_⟩
      · intro x; simp [K]
      · intro x; exact ⟨x.1,by simp [K,topMap]⟩
      · rintro v _ ⟨x,rfl⟩; simp [K,topMap]
    have eb : (j ∘ t.strip) '' range botMap = range (j ∘ t.old ∘ F.map) := by
      rw [← Set.range_comp]
      exact congrArg range (funext fun x => congrArg j
        ((t.bottom x).trans (congrArg t.old (bot x))))
    have et : (j ∘ t.strip) '' range topMap = range (j ∘ G'.map) := by
      rw [← Set.range_comp]
      exact congrArg range (funext fun x => congrArg j (top x))
    have emb := ej.comp t.stripEmb
    rw [← et]
    rw [← eb] at hc
    exact (deform hp emb hK).mp ((deform hp emb hH).mpr hc)

omit [T2Space X] in
theorem levels (T : TwoLayer C k) {p : E → C.W.X} (hp : regularCover p)
    (hk : 2 ≤ k) (hq : 2 ≤ d+1-k) :
    PathConnectedSpace (fullLift p (range (T.upper.old ∘ T.intermediate.outgoing.map))) ∧
      IsConnected (fullLift p (range C.incoming.map)) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  have ec := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  have hc := Access.oldConnected T.upper (by omega) T.intermediate.compact hp
  obtain ⟨_,⟨H,hH⟩,_⟩ := LayerRetract.layerMotion T.lower (.inl T.initial.compact)
  have cut := (deform hp ec hH).mp hc
  rw [← Set.range_comp] at cut
  obtain ⟨level,base⟩ := batch hp T.cylinder T.lower.handles hk hq
    (ec.comp (Access.stripEmbedding T.lower)) cut
  have out := through hp T.lower.extension ec level
  let j := T.upper.old ∘ T.intermediate.outgoing.map
  let := isConnected_iff_connectedSpace.mp out
  have em := ec.comp (CollarMotion.faceEmbedding T.intermediate.outgoing)
  let : LocallyPathConnectedSpace T.middle.X :=
    (JointTopology.Surgery.SEndLift.manifoldGood T.middle.smooth).1
  let : LocallyPathConnectedSpace (range j) := em.toHomeomorph.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (fullLift p (range j)) :=
    Access.localPaths (((P202.Topology.covering_to_library hp.1).restrictPreimage (range j)).isLocalHomeomorph)
  refine ⟨PathConnectedSpace.of_locallyPathConnectedSpace,?_⟩
  rw [← T.upperBase,← T.lowerBase]
  exact base

end Reach
namespace Level
open PairedLowerLinks
abbrev space (L : HandleData.Closed.{0} d) (hd : 0 < d) :=
  Models.space L.toBody hd

def footprint (hd : 0 < d) {m : ℕ} (hr : r+1 = m) (a : Framing L (k+1) m) :
    Datum (space L hd) k r := by
  subst m
  exact PairedLowerLinks.Foot.ofFraming (M := space L hd) (cl := Models.closed L hd) a

theorem axisEq (hd : 0 < d) {m : ℕ} (hr : r+1 = m) (a : Framing L (k+1) m)
    (v : Surface k) :
    Surgery.core (footprint hd hr a) ((Link.Double.param k).map v) =
      a.a (⟨v.val.val,v.property⟩,⟨0,by simp⟩) := by
  subst m
  exact PairedLowerLinks.Foot.core_eq (M := space L hd) (cl := Models.closed L hd) a _

theorem inside (hd : 0 < d) {m : ℕ} (hr : r+1 = m) (a : Framing L (k+1) m)
    (z : Surgery.Foot k r) : (footprint hd hr a).a z ∈ range a.a := by
  subst m
  exact ⟨PairedLowerLinks.Foot.narrow z,rfl⟩

variable (T : TwoLayer C k)
abbrev High := {m // m ∈ blocks T.upper}
def family (hd : 0 < d) (hr : r+1 = d-k) (u : High T) :=
  footprint hd hr u.val.1

theorem disjoint (hd : 0 < d) (hr : r+1 = d-k) :
    _root_.Pairwise fun l m => Disjoint (range (family T hd hr l).a)
      (range (family T hd hr m).a) := by
  obtain ⟨_,meet,apart⟩ := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1
  intro l m ne
  have sep : Disjoint (range l.val.2) (range m.val.2) := by
    let : Std.Symm (fun a b : Mark T.middle C.W (k+1) (d-k) =>
      Disjoint (range a.2) (range b.2)) := ⟨fun _ _ h => h.symm⟩
    exact apart.forall l.property m.property (fun e => ne (Subtype.ext e))
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  obtain ⟨a,ea⟩ := inside hd hr l.val.1 x
  obtain ⟨b,eb⟩ := inside hd hr m.val.1 y
  have eq : m.val.1.a b = l.val.1.a a := eb.trans (h.trans ea.symm)
  apply disjoint_left.mp sep
    (show T.upper.old (T.intermediate.outgoing.map (l.val.1.a a)) ∈ range l.val.2 from
      ⟨wall a,((meet _ l.property).2 _ _ |>.mpr ⟨a,rfl,rfl⟩).symm⟩)
  exact ⟨wall b,((meet _ m.property).2 _ _ |>.mpr
    ⟨b,congrArg T.intermediate.outgoing.map eq,rfl⟩).symm⟩

def includeLevel (hd : 0 < d) : C(space T.middle hd,C.W.X) :=
  ⟨T.upper.old ∘ T.intermediate.outgoing.map,
    (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous.comp
      (CollarMotion.faceEmbedding T.intermediate.outgoing).continuous⟩

open Topology
variable {B : IncomingManifold} {L₀ N₀ : HandleData.Closed.{0} B.M.dim}
    {C₀ : Cobordism L₀ N₀}

def incoming (C₀ : Cobordism L₀ N₀) (hd : 0 < B.M.dim)
    (a : B.M → L₀.X) (ha : IsDiffeomorphism B.M.presentation L₀.smooth a) :
    BoundaryMarking B.M (Models.space C₀.W (Nat.succ_pos _)) where
  dim := rfl
  noBoundary := B.closed.2
  incl := C₀.incoming.map ∘ a
  embedding := by
    let := B.closed.1
    obtain ⟨g,hg,l,r⟩ := ha.2
    let e : B.M ≃ₜ L₀.X := ⟨⟨a,g,l,r⟩,continuous_iff_continuousAt.mpr (fun x => (ha.1 x).1),
      continuous_iff_continuousAt.mpr (fun x => (hg x).1)⟩
    have pa := C3_1.paramEmb (DGlue.embeddingOfMatches (f := a) e.isEmbedding ha.1
      (fun _ _ _ f x _ => DGlue.diffeoPlots ha f x))
    exact (Atlas.embeddings _ _ _).mpr ((pa.comp (C3_1.faceParam C₀.incoming)).embedding)
  face := by
    obtain ⟨g,hg,l,r⟩ := ha.2
    rw [r.surjective.range_comp]
    exact (Models.mark (M := space L₀ hd) (cl := Models.closed L₀ hd) C₀.incoming).face

open SmoothManifolds.OrientationCoverData SmoothManifolds.OrientationCover

theorem extendRays (T₀ : TwoLayer C₀ k) (hd : 0 < B.M.dim)
    (hk : 2 ≤ k) (a : B.M → L₀.X) (ha : IsDiffeomorphism B.M.presentation L₀.smooth a) :
    Signs.Extends (incoming T₀.intermediate hd a ha) := by
  intro u cu pu
  let W := Models.space T₀.intermediate.W (Nat.succ_pos _)
  obtain ⟨g,hg,l,r⟩ := ha.2
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hg x).1)
  have first : Signs.Over (W := W) (T₀.lower.old ∘ T₀.initial.incoming.map) (u ∘ g) := by
    refine ⟨cu.comp cg,fun x => ?_⟩
    rw [T₀.lowerBase]
    exact (pu (g x)).trans (congrArg T₀.intermediate.incoming.map (r x))
  obtain ⟨hm,_⟩ := LayerRetract.layerMotion T₀.lower (.inl T₀.initial.compact)
  obtain ⟨s,hs,es⟩ := Signs.cylinder (W := W) T₀.cylinder T₀.lower.old hm.1.continuous
    (u ∘ g) first
  obtain ⟨v,hv,ev⟩ := PairedUpperGlue.Orient.overLayer (X := W) hk T₀.initial.compact
    T₀.lower id continuous_id s hs
  refine ⟨v,hv.1,hv.2,fun x => ?_⟩
  change v ((T₀.intermediate.incoming.map) (a x)) = u x
  rw [← T₀.lowerBase]
  exact (ev _).trans ((es _).trans (congrArg u (l x)))

theorem oriented (T₀ : TwoLayer C₀ k) (hd : 0 < B.M.dim)
    (hk : 2 ≤ k) (a : B.M → L₀.X) (ha : IsDiffeomorphism B.M.presentation L₀.smooth a) :
    Nonempty (GEO12.Orientation (space T₀.middle hd)) := by
  obtain ⟨_,o,_⟩ := Signs.orientations (incoming T₀.intermediate hd a ha)
    (Models.mark (M := space T₀.middle hd) (cl := Models.closed T₀.middle hd)
      T₀.intermediate.outgoing) B.orientation (extendRays T₀ hd hk a ha)
  exact ⟨o⟩

end Level

namespace Reach
open Topology MatrixRealize.CellStep P202Specs.Topology

theorem universal [SimplyConnectedSpace E] (hp : regularCover p)
    {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
    (f : C(Z,Y)) (ef : IsEmbedding f) (hf : Preserves f) :
    SimplyConnectedSpace (fullLift p (range f)) := by
  let a := Classical.arbitrary Z
  let e := ef.toHomeomorph
  let := e.pathConnectedSpace
  let i : PointedMap Z (range f) a (e a) := ⟨⟨e,e.continuous⟩,rfl⟩
  let j : PointedMap (range f) Y (e a) (f a) := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  have hi : Function.Bijective i.induced := ofEquiv e.toHomotopyEquiv a
  have hc : Function.Bijective (j.comp i).induced := hf a
  rw [P202.Topology.induced_comp] at hc
  have hj : Function.Bijective j.induced := by
    constructor
    · intro u v h
      obtain ⟨x,rfl⟩ := hi.2 u
      obtain ⟨y,rfl⟩ := hi.2 v
      exact congrArg i.induced (hc.1 h)
    · intro v
      obtain ⟨x,hx⟩ := hc.2 v
      exact ⟨_,hx⟩
  exact (Covering.restriction p hp.1 (range f) (e a) hj).2

theorem intermediate (T : TwoLayer C k) [SimplyConnectedSpace E]
    {p : E → C.W.X} (hp : regularCover p) (hk : 2 ≤ k) :
    SimplyConnectedSpace (fullLift p (range T.upper.old)) := by
  let := T.intermediate.compact
  let := hp.1.1.connectedSpace (P202.Topology.covering_to_library hp.1).continuous
  let := layerConnected T.upper (by omega) (fun h => by omega)
  let := (JointTopology.Surgery.SEndLift.manifoldGood T.intermediate.W.smooth).1
  let : PathConnectedSpace T.intermediate.W.X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨_,c,hc⟩ := layer T.upper (by omega) (fun h => by omega)
  exact universal hp (upperInclusion T)
    (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding hc

end Reach
/-- The equivariant comparison between lifted intermediate pairs only
needs agreement on the incoming boundary. The connected full preimage
of that boundary fixes the lift over every sheet. -/
theorem comparison {Z : Type} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
    (hp : regularCover p) (f g : C(Z,Y)) (ef : Topology.IsEmbedding f)
    [SimplyConnectedSpace (fullLift p (range f))]
    (B : Set Y) (hb : _root_.IsConnected (fullLift p B))
    (sub : B ⊆ range f) (fix : ∀ z, f z ∈ B → g z = f z) (A : Set Z) :
    ∃ u : liftedPair p (range f) (f '' A) ⟶ liftedPair p (range g) (g '' A),
      (∀ t, (pairAction p (range f) (f '' A) t).asHom ≫ u =
        u ≫ (pairAction p (range g) (g '' A) t).asHom) ∧
      ∀ (x : fullLift p (range f)) (z : Z), p x.val = f z → p (u.map x).val = g z := by
  let cov := P202.Topology.covering_to_library hp.1
  let U := fullLift p (range f)
  let : LocallyPathConnectedSpace (range f) := ef.toHomeomorph.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace U := Access.localPaths
    (cov.restrictPreimage (range f)).isLocalHomeomorph
  let r (x : U) := ef.toHomeomorph.symm ⟨p x.val,x.property⟩
  have cr : Continuous r := ef.toHomeomorph.symm.continuous.comp
    ((cov.continuous.comp continuous_subtype_val).subtype_mk _)
  have er (x : U) : f (r x) = p x.val :=
    congrArg Subtype.val (ef.toHomeomorph.apply_symm_apply _)
  let j (x : fullLift p B) : U := ⟨x.val,sub x.property⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have fj (x : fullLift p B) : g (r (j x)) = p x.val :=
    (fix _ ((er (j x)).symm ▸ (show p (j x).val ∈ B from x.property))).trans (er _)
  let := isConnected_iff_connectedSpace.mp hb
  let a := Classical.arbitrary (fullLift p B)
  obtain ⟨K,⟨ka,pk⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ⟨g ∘ r,g.continuous.comp cr⟩ (j a) a.val (fj a).symm
  have lift (x : U) : p (K x) = g (r x) := congrFun pk x
  have stays : ⇑K ∘ j = Subtype.val := cov.eq_of_comp_eq (K.continuous.comp cj)
    continuous_subtype_val (funext fun x => (lift _).trans (fj x)) a ka
  let h : U → fullLift p (range g) := fun x => ⟨K x,r x,(lift x).symm⟩
  have ch : Continuous h := K.continuous.subtype_mk _
  have proj (x : U) (z : Z) (e : p x.val = f z) : p (h x).val = g z :=
    (lift x).trans (congrArg g (ef.injective ((er x).trans e)))
  let u : liftedPair p (range f) (f '' A) ⟶ liftedPair p (range g) (g '' A) :=
    ⟨TopCat.ofHom ⟨h,ch⟩,by
      rintro x ⟨z,hz,eq⟩
      exact ⟨z,hz,(proj x z eq.symm).symm⟩⟩
  refine ⟨u,fun t => ?_,proj⟩
  let τ (x : U) : U := (pairAction p (range f) (f '' A) t).asHom.map x
  have cτ : Continuous τ := (t.val.continuous.comp continuous_subtype_val).subtype_mk _
  have eq (x : U) : r (τ x) = r x :=
    ef.injective ((er _).trans ((t.property x.val).trans (er x).symm))
  let a' : fullLift p B := ⟨t.val a.val,show p (t.val a.val) ∈ B by rw [t.property]; exact a.property⟩
  have agree : ⇑K ∘ τ = t.val ∘ K := by
    apply cov.eq_of_comp_eq (K.continuous.comp cτ) (t.val.continuous.comp K.continuous) _ (j a)
    · exact (congrFun stays a').trans (congrArg t.val ka.symm)
    · exact funext fun x => (lift _).trans ((congrArg g (eq x)).trans
        (((t.property _).trans (lift x)).symm))
  apply P202Specs.RelativeSingularChains.PairMap.ext
  apply ConcreteCategory.hom_ext
  exact fun x => Subtype.ext (congrFun agree x)

/-- A new upper layer on the very same cobordism. The incoming
map stays fixed. The rest of the intermediate body may move. -/
structure UpperChange (T : TwoLayer C k) where
  layer : HandleLayer T.intermediate.outgoing C.outgoing (k+1) (d-k)
  base : layer.old ∘ T.intermediate.incoming.map = C.incoming.map

theorem UpperChange.collars {T : TwoLayer C k} (U : UpperChange T) :
    ∃ K : Collared C, ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < K.left.width ∧
      ∀ a (t : unitInterval) (s : Ico (0 : ℝ) K.left.width), t.val ≤ δ →
        s.val = r * t.val →
        U.layer.old (T.lower.old (T.cylinder.j (a,t))) = K.left.j (a,s) :=
  PairedUpperGlue.collars (C := C) (I := T.initial) (J := T.intermediate)
    T.cylinder T.lower U.layer T.lowerBase U.base

def UpperChange.result {T : TwoLayer C k} (U : UpperChange T) : TwoLayer C k :=
  ⟨U.collars.choose,T.initialLevel,T.middle,T.initial,T.cylinder,T.intermediate,
    T.lower,U.layer,T.lowerBase,U.base,U.collars.choose_spec⟩

theorem UpperChange.compare {T : TwoLayer C k} (U : UpperChange T)
    {p : E → C.W.X} [SimplyConnectedSpace E] (hp : regularCover p)
    (hk : 2 ≤ k) (hq : 2 ≤ d+1-k) :
    ∃ u : liftedPair p (range T.upper.old) (bottom T) ⟶
        liftedPair p (range U.layer.old) (bottom U.result),
      (∀ t, (pairAction p (range T.upper.old) (bottom T) t).asHom ≫ u =
        u ≫ (pairAction p (range U.layer.old) (bottom U.result) t).asHom) ∧
      ∀ (x : fullLift p (range T.upper.old)) (z : T.intermediate.W.X),
        p x.val = T.upper.old z → p (u.map x).val = U.layer.old z := by
  have e : MatrixDualSpec.bottom T = T.upper.old '' intermediateBottom T := (image_image T.upper.old T.lower.afterStrip (range T.lower.beforeStrip)).symm
  have e' : MatrixDualSpec.bottom U.result = U.layer.old '' intermediateBottom T := (image_image U.layer.old T.lower.afterStrip (range T.lower.beforeStrip)).symm
  rw [e,e']
  let := (JointTopology.Surgery.SEndLift.manifoldGood T.intermediate.W.smooth).1
  let : SimplyConnectedSpace (fullLift p (range (upperInclusion T))) := Reach.intermediate T hp hk
  have emb := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  refine comparison hp (upperInclusion T) (upperInclusion U.result)
    (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
    (range C.incoming.map) (Reach.levels T hp hk hq).2 ?_ ?_ (intermediateBottom T)
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,congrFun T.upperBase x⟩
  · rintro z ⟨x,hx⟩
    have hz : T.intermediate.incoming.map x = z := emb.injective
      ((congrFun T.upperBase x).trans hx)
    subst z
    exact (congrFun U.base x).trans (congrFun T.upperBase x).symm

namespace Level
open PairedLowerLinks
variable {B : IncomingManifold} {L₀ N₀ : HandleData.Closed.{0} B.M.dim}
    {C₀ : Cobordism L₀ N₀}

structure Slide (T : TwoLayer C k) (hd : 0 < d) (hr : r+1 = d-k)
    (i j : Fin n) where
  order : Fin n ≃ High T
  feet : Fin n → Datum (space T.middle hd) k r
  patch : Set (S k)
  apart : _root_.Pairwise fun l m => Disjoint (range (feet l).a) (range (feet m).a)
  fixed : ∀ l, l ≠ i → feet l = family T hd hr (order l)
  opened : IsOpen patch
  untouched : ∃ x, x ∉ closure patch
  outside : ∀ v : Surgery.Foot k r, v.1 ∉ patch →
    (feet i).a v = (family T hd hr (order i)).a v
  track : Across (family T hd hr (order i)) (feet i) (family T hd hr (order j))
    (⋃ l : {l // l ≠ i ∧ l ≠ j}, range (family T hd hr (order l.val)).a) patch

def Slide.Fits {T : TwoLayer C k} {hd : 0 < d} {hr : r+1 = d-k}
    {i j : Fin n} (s : Slide T hd hr i j) (U : UpperChange T) : Prop :=
  ∃ hi : Fin n ≃ High U.result, ∀ l (x : Surface k),
    Surgery.core (s.feet l) ((Link.Double.param k).map x) =
      (hi l).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)

/-- Disjoint footprints give distinct parametrized zero sections. -/
theorem distinctAxes {ι : Type} {P : ι → Datum M k r}
    (h : _root_.Pairwise fun l m => Disjoint (range (P l).a) (range (P m).a))
    (x : Surface k) :
    Function.Injective (fun l => fun y : Surface k =>
      Surgery.core (P l) ((Link.Double.param k).map y)) := by
  intro l m eq
  by_contra ne
  have e := congrFun eq x
  let z := (Link.Double.param k).map x
  apply disjoint_left.mp (h ne) (show Surgery.core (P l) z ∈ range (P l).a from
    ⟨(z,⟨0,by simp⟩),rfl⟩)
  exact ⟨(z,⟨0,by simp⟩),e.symm⟩

/-- Reordering during geometric gluing does not require a permutation
certificate. Equality of the sets of parametrized axes determines the labels. -/
theorem Slide.fitsOfRange {T : TwoLayer C k} {hd : 0 < d} {hr : r+1 = d-k}
    {i j : Fin n} (s : Slide T hd hr i j) (U : UpperChange T) (hk : 1 ≤ k)
    (h : range (fun l => fun x : Surface k =>
          Surgery.core (s.feet l) ((Link.Double.param k).map x)) =
      range (fun u : High U.result => fun x : Surface k =>
        u.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))) :
    s.Fits U := by
  let := surfaceConnected hk
  let x := Classical.choice (inferInstance : Nonempty (Surface k))
  let f := fun l => fun y : Surface k => Surgery.core (s.feet l) ((Link.Double.param k).map y)
  let g := fun u : High U.result => fun y : Surface k =>
    u.val.1.a (⟨y.val.val,y.property⟩,⟨0,by simp⟩)
  have inj : Function.Injective g := by
    intro a b eq
    apply distinctAxes (disjoint U.result hd hr) x
    funext v
    exact (axisEq hd hr a.val.1 v).trans ((congrFun eq v).trans (axisEq hd hr b.val.1 v).symm)
  change range f = range g at h
  choose t ht using fun l => (show f l ∈ range g from h ▸ mem_range_self l)
  refine ⟨Equiv.ofBijective t ⟨?_,?_⟩,fun l v => congrFun (ht l).symm v⟩
  · intro a b eq
    exact distinctAxes s.apart x ((ht a).symm.trans ((congrArg g eq).trans (ht b)))
  · intro b
    obtain ⟨a,ha⟩ := (show g b ∈ range f from h.symm ▸ mem_range_self b)
    exact ⟨a,inj ((ht a).trans ha)⟩

/-- Reuse the original upper strip after changing the batch at its cut.
Only the incoming restriction of the old map and the unordered axes of
the new framings have to be checked. -/
theorem Slide.ofBatch {T : TwoLayer C k} {hd : 0 < d} {hr : r+1 = d-k}
    {i j : Fin n} (s : Slide T hd hr i j) (hk : 1 ≤ k)
    {g : T.intermediate.W.X → T.upper.cut.X}
    {ms : List (Mark T.middle T.upper.cut (k+1) (d-k))}
    (b : Batch T.intermediate.outgoing (k+1) (d-k) T.upper.outgoing g ms)
    (base : g ∘ T.intermediate.incoming.map = T.upper.beforeStrip ∘ T.intermediate.incoming.map)
    (axes : range (fun l => fun x : Surface k =>
        Surgery.core (s.feet l) ((Link.Double.param k).map x)) =
      {f | ∃ a ∈ ms.map Prod.fst, (fun x : Surface k =>
        a.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)) = f}) :
    ∃ U : UpperChange T, s.Fits U := by
  let H : HandleLayer T.intermediate.outgoing C.outgoing (k+1) (d-k) :=
    ⟨T.upper.dim,T.upper.cut,T.upper.outgoing,g,ms,b,T.upper.afterStrip,T.upper.extension⟩
  have eq : H.old ∘ T.intermediate.incoming.map = C.incoming.map := by
    funext x
    exact (congrArg T.upper.afterStrip (congrFun base x)).trans (congrFun T.upperBase x)
  let U : UpperChange T := ⟨H,eq⟩
  refine ⟨U,s.fitsOfRange U hk ?_⟩
  rw [axes]
  ext f
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨_,List.mem_map_of_mem (f := fun m : Mark T.middle T.upper.cut (k+1) (d-k) =>
      (m.1,T.upper.afterStrip ∘ m.2)) hm⟩,rfl⟩
  · rintro ⟨⟨u,hu⟩,rfl⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
    exact ⟨_,List.mem_map_of_mem hm,rfl⟩

/-- On any two-layer presentation with marked oriented incoming end,
construct the actual slid family. Every reattachment with those axes
and the original incoming marking has the desired incidence matrix. -/
theorem perform {G : Type} [Group G] (T : TwoLayer C₀ k)
    (hd : 5 ≤ B.M.dim) (hk : 2 ≤ k) (hr : r+1 = B.M.dim-k) (pos : 1 ≤ r)
    (a : B.M → L₀.X) (ha : IsDiffeomorphism B.M.presentation L₀.smooth a)
    {p : E → C₀.W.X} [SimplyConnectedSpace E] (hp : regularCover p) (σ : G →* deckGroup p)
    (R R' : Matrix (Fin n) (Fin n) (RingOf G)) (i j : Fin n) (ne : i ≠ j)
    (change : ∀ l m, R' l m = R l m + if l = i then R j m else 0)
    (inc : incidenceAt T p (R.map (MonoidAlgebra.mapDomainRingHom ℤ σ))) :
    ∃ s : Slide T (by omega) hr i j, ∀ U : UpperChange T, s.Fits U →
      incidenceAt U.result p (R'.map (MonoidAlgebra.mapDomainRingHom ℤ σ)) := by
  have h : 0 < B.M.dim := by omega
  let f := includeLevel T h
  have emb : Topology.IsEmbedding f :=
    (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding.comp
      (CollarMotion.faceEmbedding T.intermediate.outgoing)
  let : PathConnectedSpace (fullLift p (range f)) := (Reach.levels T hp hk (by omega)).1
  let x : S k := ⟨EuclideanSpace.single 0 1,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨lo,hi,P,V,c,z,b,w,e,apart,fixed,op,unt,off,track,gen,lc,pb,rows⟩ :=
    slideRows T hp σ R R' i j ne change inc (Models.closed T.middle h)
      (oriented T h hk a ha) hd (by omega) pos x f (fun _ ⟨y,hy⟩ => ⟨_,hy⟩)
      emb (family T h hr) (disjoint T h hr) (fun l v =>
        congrArg (T.upper.old ∘ T.intermediate.outgoing.map) (axisEq h hr l.val.1 v))
  let s : Slide T h hr i j := ⟨hi,P,V,apart,fixed,op,⟨x,unt⟩,off,track⟩
  refine ⟨s,fun U fit => ?_⟩
  obtain ⟨order,axisEq'⟩ := fit
  obtain ⟨u,comm,proj⟩ := U.compare hp hk (by omega)
  refine transportSpheres U.result hp (by omega) R' σ σ u (fun g => comm (σ g))
    lo order c z b w e gen (fun l v => proj _ _ (lc l v)) ?_ rows
  intro l v
  have hproj := proj _ (T.intermediate.outgoing.map
    (Surgery.core (s.feet l) ((Link.Double.param k).map v))) (pb l _)
  rw [axisEq'] at hproj
  exact hproj

end Level
open TwoLevelSpec JointTopology.Homotopy P202Specs.Topology

/-- The geometric reattachment assertion, without any incidence data. -/
def Reattach : Prop :=
  ∀ {d k r n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k) (hd : 5 ≤ d), 2 ≤ k → ∀ (hr : r+1 = d-k), 1 ≤ r →
    ∀ i j : Fin n, i ≠ j → ∀ s : Level.Slide T (by omega) hr i j,
      ∃ U : UpperChange T, s.Fits U

/-- A common minus sign is realized by reversing the upper disk generators,
without moving any disk or changing its lift. -/
theorem negateRows (T : TwoLayer C k) {p : E → C.W.X}
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (h : incidenceAt T p R) :
    incidenceAt T p (-R) := by
  obtain ⟨i,t,e,c,u,z,w,gen,lo,hi,rows⟩ := h
  refine ⟨i,t,e,c,u,z,fun a => -w a,fun a => ⟨(gen a).1,?_⟩,lo,hi,fun a => ?_⟩
  · unfold IsGenerator
    simp only [smul_neg]
    exact (Equiv.neg _).bijective.comp (gen a).2
  · rw [map_neg,map_neg,rows,← Finset.sum_neg_distrib]
    simp only [Matrix.neg_apply,map_neg]
    rfl

theorem normalizeDual (T : TwoLayer C k) {p : E → C.W.X}
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (s : ℤˣ)
    (h : incidenceAt T p (dual s R)) : incidenceAt T p (dual 1 R) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact h
  · have eq : dual 1 R = -dual (-1) R := by
      ext i j : 1
      simp [dual]
    rw [eq]
    exact negateRows T _ h

theorem matchedDual (T : TwoLayer C 2) (U : TwoLayer (DualData.turn C) (d-2))
    (hd : 5 ≤ d) {p : E → C.W.X} [ConnectedSpace E] (hp : regularCover p)
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (h : Matched T U p R) :
    incidenceAt U p (dual 1 R) := by
  obtain ⟨s,S,eq,inc⟩ := MatrixDualIncidence.compare hd T U hp R h
  have he : S = dual s R := Matrix.ext fun i j => eq j i
  rw [he] at inc
  exact normalizeDual U R s inc

theorem middleOrientation (T : TwoLayer C k) (hd : 0 < d) (hk : 2 ≤ k)
    (B : IncomingManifold) (dim : d = B.M.dim) (a : B.M → L.X)
    (ha : IsDiffeomorphism B.M.presentation L.smooth a) :
    Nonempty (GEO12.Orientation (Level.space T.middle hd)) := by
  subst d
  exact Level.oriented T hd hk a ha

/-- Reverse the cut and exchange the layers on the same body and cover.
The common sign can be absorbed in the choice of upper disk generators. -/
def Reverse : Prop :=
  ∀ {d k l n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k) (hd : 5 ≤ d), 2 ≤ k → 2 ≤ l → k+l = d → (k = 2 ∨ l = 2) →
    Nonempty (GEO12.Orientation (Level.space T.middle (by omega))) →
    ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
      {p : E → C.W.X}, regularCover p →
    ∀ A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)), incidenceAt T p A →
      ∃ U : TwoLayer (DualData.turn C) l, incidenceAt U p (dual 1 A)

theorem outgoingConnected {B : IncomingManifold} (D : HCobordism B) :
    ConnectedSpace D.val.M₁ := by
  obtain ⟨e,_⟩ := D.property.1
  obtain ⟨f,_⟩ := D.property.2
  let g := e.trans f.symm
  let := B.connected
  obtain ⟨H⟩ := g.right_inv
  have c := isConnected_range g.continuous
  obtain ⟨x,hx⟩ := c.nonempty
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨x,trivial⟩,isPreconnected_of_forall x fun y _ => ?_⟩
  let u (t : unitInterval) := H (t,y)
  have cu : Continuous u := H.continuous.comp (continuous_id.prodMk continuous_const)
  exact ⟨range g ∪ range u,subset_univ _,.inl hx,.inr ⟨1,H.apply_one y⟩,
    c.isPreconnected.union (u 0) ⟨_,(H.apply_zero y).symm⟩ ⟨0,rfl⟩
      (isConnected_range cu).isPreconnected⟩

theorem updateRows (attach : Reattach) (T : TwoLayer C k) (hd : 5 ≤ d)
    (hk : 2 ≤ k) (hq : k+2 ≤ d) (B : IncomingManifold) (dim : d = B.M.dim)
    (a : B.M → L.X) (ha : IsDiffeomorphism B.M.presentation L.smooth a)
    {p : E → C.W.X} [SimplyConnectedSpace E] (hp : regularCover p)
    (R S : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (i j : Fin n) (ne : i ≠ j)
    (change : ∀ l m, S l m = R l m + if l = i then R j m else 0)
    (inc : incidenceAt T p R) : ∃ U : TwoLayer C k, incidenceAt U p S := by
  subst d
  let r := B.M.dim-k-1
  have hr : r+1 = B.M.dim-k := by omega
  have pos : 1 ≤ r := by omega
  have eq (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) :
      A.map (MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.id _)) = A := by
    ext l m : 1
    rw [MonoidAlgebra.mapDomainRingHom_id]
    rfl
  obtain ⟨s,calcRows⟩ := Level.perform T hd hk hr pos a ha hp (MonoidHom.id _) R S i j ne
    change (by rw [eq]; exact inc)
  obtain ⟨U,fit⟩ := attach T hd hk hr pos i j ne s
  exact ⟨U.result,by simpa only [eq] using calcRows U fit⟩

theorem undual {G : Type} [Group G] (R : Matrix (Fin n) (Fin n) (RingOf G)) :
    dual 1 (dual 1 R) = R := by
  ext i j : 1
  simp [dual,Bands.bar_bar]

theorem addOfGeometry (attach : Reattach) (turn : Reverse) : MarkedSlidesSpec.add := by
  intro B D hd x n A ex i j ne U
  obtain ⟨L,N,C,T,a,b,f,sa,sb,sf,left,right,_,sc,hp,m,e,pm,bij,act,inc⟩ := ex
  let y := f (D.val.incoming.incl x)
  let p : HCover.Spec.Total y → C.W.X := SubgroupCover.endpoint ⊥
  let φ := MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp m.induced)
  let R := A.val.map φ
  have wrap (V : FiniteGL (RingOf (Pi1 B.M x)) n)
      (h : ∃ P : TwoLayer C 2, incidenceAt P p (V.val.map φ)) :
      exhibits D x ⟨n,V⟩ false := by
    obtain ⟨P,hP⟩ := h
    exact ⟨L,N,C,P,a,b,f,sa,sb,sf,left,right,by simp,sc,hp,m,e,pm,bij,act,hP⟩
  have h : incidenceAt T p R := inc
  constructor
  · apply wrap
    refine updateRows attach T hd le_rfl (by omega) B rfl a sa hp R _ i j ne ?_ h
    intro l t
    change φ ((U * A).val l t) = φ (A.val l t) + if l = i then φ (A.val j t) else 0
    rw [forwardRows A i j ne,map_add]
    split <;> simp
  · apply wrap
    let B' : IncomingManifold := ⟨D.val.M₁,D.val.closed₁,outgoingConnected D,D.val.orientation₁⟩
    have dim : B.M.dim = B'.M.dim := Nat.succ.inj
      (D.val.incoming.dim.symm.trans D.val.outgoing.dim)
    obtain ⟨V,hV⟩ := turn (l := B.M.dim-2) T hd le_rfl (by omega) (by omega)
      (.inl rfl) (middleOrientation T (by omega) le_rfl B rfl a sa) hp R h
    let S := (A * U).val.map φ
    have row (l t : Fin n) : dual 1 S l t = dual 1 R l t +
        if l = j then dual 1 R i t else 0 := by
      simp only [dual,Matrix.of_apply,S,R,U,Matrix.map_apply,lowerEntry A i j ne,
        mul_one,map_add]
      split <;> simp
    obtain ⟨V',hV'⟩ := updateRows attach V hd (by omega) (by omega) B' dim b sb hp
      (dual 1 R) (dual 1 S) j i ne.symm row hV
    obtain ⟨W,hW⟩ := turn (l := 2) V' hd (by omega) le_rfl (by omega)
      (.inr rfl) (middleOrientation V' (by omega) (by omega) B' dim b sb) hp _ hV'
    rw [undual] at hW
    exact ⟨W,hW⟩


namespace Gluing
open JointTopology.ReorderData Upper Lower
variable {A M : HandleData.Closed.{0} d} {I : Cobordism A L}
  {Y Z : Body.{0} (d+1)} {G : Face Y M} {J : Face Z N}
  {a b : Framing L k q} {s t : List (Framing L k q)}

/-- A batch with only the incoming parametrization prescribed. -/
def Mounted (I : Cobordism A L) (J : Face Z N) (β : A.X → Z.X)
    (s : List (Framing L k q)) : Prop :=
  ∃ f, Realized I.outgoing J f s ∧ f ∘ I.incoming.map = β

theorem incomingUnused (I : Cobordism A L) (s : List (Framing L k q)) (x : A.X) :
    I.incoming.map x ∈ unused I.outgoing s := by
  refine ⟨(I.incoming.incl x).property,?_⟩
  rintro a _ ⟨y,hy⟩
  exact incomingSeparate I x _ hy.symm

variable {β : A.X → Z.X}

theorem Mounted.extract (h : Mounted I J β s) :
    ∃ f ms, Nonempty (Batch I.outgoing k q J f ms) ∧ ms.map Prod.fst = s ∧
      f ∘ I.incoming.map = β := by
  obtain ⟨f,⟨g,ms,b,e,eq⟩,base⟩ := h
  exact ⟨g,ms,b,e,funext fun x => (eq (incomingUnused I s x)).trans (congrFun base x)⟩

theorem Mounted.perm (hk : 0 < k) (hq : 0 < q)
    (h : Mounted I J β s) (p : s.Perm t) : Mounted I J β t := by
  let := I.compact
  obtain ⟨f,r,e⟩ := h
  have sq : Squeeze.{0} d k q := squeeze hk hq
  exact ⟨f,r.permute (localizeOfSqueeze sq)
    (exchangeOfSqueeze sq (separatedExchange hk)) p,e⟩

theorem pathAction (φ : LevelPath M) (G : Face Y M) :
    ∃ u : Y.X ≃ₜ Y.X, IsDiffeomorphism Y.smooth Y.smooth u ∧
      range G.map = range (u ∘ G.map) ∧
      (∀ y, u (G.map y) = G.map (φ.act 1 y)) ∧
      ∀ x ∈ boundary Y.smooth, x ∉ range G.map → u x = x := by
  obtain ⟨u,op,onG,off⟩ := extendLevelPath G φ
  refine ⟨u,⟨DGlue.smoothOfMatches u.continuous op.2,u.symm,?_,u.left_inv,u.right_inv⟩,
    ?_,onG,off⟩
  · apply DGlue.smoothOfMatches u.symm.continuous
    intro x n s g y hy
    have h := op.2 _ n s (u.symm ∘ g) y rfl
    rw [show u ∘ (u.symm ∘ g) = g from funext fun z => u.apply_symm_apply (g z)] at h
    exact h.symm
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨⟨t,z⟩,eq⟩ := φ.track.surjective (1,y)
      rw [φ.eval] at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨z,onG z⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,(onG y).symm⟩

/-- A motion on the level after all the other attachments sends the new
foot to the old one, with its entire disk parametrization. -/
def MovesAfter (I : Cobordism A L) (s : List (Framing L k q)) (a b : Framing L k q) : Prop :=
  ∀ {Y : Body.{0} (d+1)} {M : HandleData.Closed.{0} d} {G : Face Y M}
    {g : I.W.X → Y.X} {ms : List (Mark L Y k q)},
    Batch I.outgoing k q G g ms → ms.map Prod.fst = s →
    ∀ c e : Framing M k q,
      G.map ∘ c.a = g ∘ I.outgoing.map ∘ a.a →
      G.map ∘ e.a = g ∘ I.outgoing.map ∘ b.a →
      ∃ φ : LevelPath M, φ.act 1 ∘ e.a = c.a

theorem Mounted.replace (hk : 0 < k) (hq : 0 < q)
    (h : Mounted I J β (a :: s)) (sep : separate b s)
    (motion : MovesAfter I s a b) : Mounted I J β (b :: s) := by
  let := I.compact
  obtain ⟨f,r,base⟩ := h
  obtain ⟨Y,M,G,g,ms,c,S,⟨B⟩,list,_,tc,agree⟩ := r.detach
  obtain ⟨e,te⟩ := liftFoot B b (list.symm ▸ sep)
  obtain ⟨φ,move⟩ := motion B list c e tc te
  obtain ⟨u,hu,rg,onG,off⟩ := pathAction φ G
  have eq : G.map ∘ c.a = u ∘ G.map ∘ e.a := by
    funext z
    exact (congrArg G.map (congrFun move z).symm).trans (onG _).symm
  obtain ⟨R,old,_⟩ := pullStart (F := G) S hu rg eq
  have prev : Realized I.outgoing G g s := list ▸ realizedBatch B
  refine ⟨_,prev.attach (localizeOfSqueeze (squeeze hk hq)) sep R te,?_⟩
  funext x
  have hx := (I.incoming.incl x).property
  obtain ⟨emb,reg,miss⟩ := batchRegular B (x := I.incoming.map x) hx
    (by rintro ⟨y,hy⟩; exact incomingSeparate I x y hy.symm)
  have fix := off _ ((Upper.regularBoundary emb reg).mp hx) miss
  rw [old,Function.comp_apply,Function.comp_apply,Function.comp_apply,fix]
  exact (agree (incomingUnused I (a :: s) x)).trans (congrFun base x)

open JointTopology.Surgery.CollarLift Topology
open scoped ContDiff

/-- Flatten time at both ends so the ambient isotopy gives a real-time
level path. Properness over the time coordinate gives the inverse continuity. -/
theorem ambientPath {H : unitInterval × M.X → M.X} (h : IsAmbientIsotopy M.smooth H) :
    ∃ φ : LevelPath M, ∀ x, φ.act 1 x = H (1,x) := by
  let := M.closed.1
  let := M.smooth.topologicalManifold.hausdorff
  let τ : ℝ → unitInterval := fun x =>
    ⟨Real.smoothTransition x, Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have ct : Continuous τ := IsEmbedding.subtypeVal.continuous_iff.mpr (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous
  have zero : τ 0 = 0 := Subtype.ext Real.smoothTransition.zero
  have one : τ 1 = 1 := Subtype.ext Real.smoothTransition.one
  let f := fun p : ℝ × M.X => (p.1,H (τ p.1,p.2))
  have cf : Continuous f := continuous_fst.prodMk
    (h.1.1.comp ((ct.comp continuous_fst).prodMk continuous_snd))
  have proper : IsProperMap f := isProperMap_of_comp_of_t2 cf continuous_fst
    (show IsProperMap (Prod.fst ∘ f) from isProperMap_fst_of_compactSpace)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ he
      obtain ⟨rfl,e⟩ := Prod.mk.inj he
      obtain ⟨g,_,l,_⟩ := (h.2.1 (τ x)).2
      exact Prod.ext rfl (Function.LeftInverse.injective l e)
    · rintro ⟨x,y⟩
      obtain ⟨g,_,_,r⟩ := (h.2.1 (τ x)).2
      exact ⟨(x,g y),Prod.ext rfl (r y)⟩
  let e := (Equiv.ofBijective f bij).toHomeomorphOfContinuousClosed cf proper.isClosedMap
  refine ⟨⟨fun t y => H (τ t,y),funext fun y => ?_,e,fun _ => rfl,
    e.isOpenEmbedding,?_⟩,fun y => ?_⟩
  · rw [zero,h.2.2]; rfl
  · intro p n s g x _
    have time (ht : ambient (id : ℝ → ℝ) s (Prod.fst ∘ g) x) :
        ambient Subtype.val s (τ ∘ Prod.fst ∘ g) x := by
      obtain ⟨U,o,m,j,sj,eq⟩ := ht
      exact ⟨U,o,m,Real.smoothTransition ∘ j,Real.smoothTransition.contDiff.comp_contDiffOn sj,
        eq.fun_comp Real.smoothTransition⟩
    constructor
    · rintro ⟨t,w⟩
      exact ⟨t,(variableTime (L := M) h (time t) (p := Prod.snd ∘ g) w.1).mp w⟩
    · rintro ⟨t,w⟩
      have cg : ContinuousAt g x := e.isEmbedding.continuousAt_iff.mpr
        ((show ContinuousAt (Prod.fst ∘ g) x from by
          obtain ⟨U,o,m,j,sj,eq⟩ := t
          exact ((sj.continuousOn.continuousAt (o.mem_nhds m)).comp
            continuous_subtype_val.continuousAt).congr eq).prodMk w.1)
      exact ⟨t,(variableTime (L := M) h (time t) (p := Prod.snd ∘ g)
        (continuous_snd.continuousAt.comp cg)).mpr w⟩
  · change H (τ 1,y) = _
    rw [one]


theorem inversePath (φ : LevelPath M) :
    ∃ ψ : LevelPath M, ∀ x, ψ.act 1 (φ.act 1 x) = x := by
  let a := fun t x => (φ.track.symm (t,x)).2
  have inv (t x) : a t (φ.act t x) = x := by
    change (φ.track.symm (t,φ.act t x)).2 = x
    rw [← φ.eval (t,x),φ.track.symm_apply_apply]
  refine ⟨⟨a,funext fun y => ?_,φ.track.symm,?_,φ.track.symm.isOpenEmbedding,?_⟩,inv 1⟩
  · simpa only [φ.zero,id_eq] using inv 0 y
  · intro p
    refine Prod.ext ?_ rfl
    change (φ.track.symm p).1 = p.1
    exact (congrArg Prod.fst (φ.eval (φ.track.symm p))).symm.trans
      (congrArg Prod.fst (φ.track.apply_symm_apply p))
  · intro p n s g x _
    have h := φ.product.2 _ n s (φ.track.symm ∘ g) x rfl
    rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at h
    exact h.symm

theorem ofIsotopy (c e : Framing M k q) (v : unitInterval → Framing M k q)
    (hv : AttachTransport.Isotopy v) (start : v 0 = c) (stop : (v 1).a = e.a) :
    ∃ φ : LevelPath M, φ.act 1 ∘ e.a = c.a := by
  obtain ⟨H,_,iso,_,_,_,move⟩ := JointTopology.Surgery.extendAttachment v hv univ
    isOpen_univ (fun _ _ => trivial)
  obtain ⟨φ,act⟩ := ambientPath (M := M) iso
  obtain ⟨ψ,inv⟩ := inversePath φ
  refine ⟨ψ,funext fun z => ?_⟩
  have eq : φ.act 1 (c.a z) = e.a z := by
    rw [act,← start,move,stop]
  rw [Function.comp_apply,← eq,inv]

def halfWall (z : Wall k q) : Wall k q :=
  (z.1,⟨(2 : ℝ)⁻¹ • z.2.val,by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    linarith [z.2.property]⟩)

theorem radial (a : Framing L k q) :
    ∃ v : unitInterval → Framing L k q, AttachTransport.Isotopy v ∧ v 0 = a ∧
      (v 1).a = a.a ∘ halfWall := by
  obtain ⟨v,hv,e,h⟩ := JointTopology.Surgery.shrinkAttachment a (2:ℝ)⁻¹
    (by norm_num) (by norm_num)
  refine ⟨v,hv,e,funext fun z => ?_⟩
  obtain ⟨y,hy,ey⟩ := h 1 z
  apply ey.trans
  apply congrArg a.a
  exact Prod.ext rfl (Subtype.ext (by simpa [halfWall] using hy))

def half (a : Framing L k q) : Framing L k q := (radial a).choose 1

theorem half_a (a : Framing L k q) : (half a).a = a.a ∘ halfWall :=
  (radial a).choose_spec.2.2

theorem moveHalf (I : Cobordism A L) (s : List (Framing L k q)) (a : Framing L k q) :
    MovesAfter I s a (half a) := by
  intro Y M G g ms _ _ c e tc te
  obtain ⟨v,hv,z,o⟩ := radial c
  refine ofIsotopy c e v hv z ?_
  rw [o]
  funext w
  apply CollarMotion.faceInj G
  exact (congrFun tc (halfWall w)).trans (by rw [half_a] at te; exact (congrFun te w).symm)


theorem Mounted.separated (h : Mounted I J β (a :: s)) : separate a s := by
  obtain ⟨_,r,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,sep,_⟩ := r.detach
  exact sep

theorem Mounted.shrinkPrefix (hk : 0 < k) (hq : 0 < q)
    (h : Mounted I J β (s ++ t)) : Mounted I J β (s.map half ++ t) := by
  induction s generalizing t with
  | nil => exact h
  | cons a s ih =>
    have hs : separate (half a) (s ++ t) := by
      intro c hc
      apply Disjoint.mono_left _ (Mounted.separated (a := a) (s := s ++ t) h c hc)
      rw [half_a]
      exact range_comp_subset_range _ _
    have u := Mounted.replace hk hq h hs (moveHalf I (s ++ t) a)
    have v := ih (t := half a :: t) (u.perm hk hq List.perm_middle.symm)
    exact v.perm hk hq List.perm_middle

theorem Mounted.shrink (hk : 0 < k) (hq : 0 < q)
    (h : Mounted I J β s) : Mounted I J β (s.map half) := by
  simpa using Mounted.shrinkPrefix (s := s) (t := []) hk hq (by simpa using h :
    Mounted I J β (s ++ []))

open PairedUpperGlue

def frame (hd : 0 < d) {m : ℕ} (hr : r+1 = m) (dim : k+1+m = d+1)
    (P : Datum (Level.space L hd) k r) : Framing L (k+1) m := by
  subst m
  exact { dim := dim
          a := P.a ∘ wallFoot k r
          emb := P.embedding.comp (wallFoot k r).isEmbedding
          smooth := fun _ n s f x _ => Rounding.attaching_plots P _ n s (wallFoot k r ∘ f) x rfl }

theorem frameRange (hd : 0 < d) {m : ℕ} (hr : r+1 = m) (dim : k+1+m = d+1)
    (P : Datum (Level.space L hd) k r) : range (frame hd hr dim P).a = range P.a := by
  subst m
  exact (wallFoot k r).surjective.range_comp P.a

theorem frameAxis (hd : 0 < d) {m : ℕ} (hr : r+1 = m) (dim : k+1+m = d+1)
    (P : Datum (Level.space L hd) k r) (x : Surface k) :
    Surgery.core P ((Link.Double.param k).map x) =
      (frame hd hr dim P).a (⟨x.val.val,x.property⟩,⟨0,by simp⟩) := by
  subst m
  rfl

theorem frameHalf (hd : 0 < d) {m : ℕ} (hr : r+1 = m) (dim : k+1+m = d+1)
    (a : Framing L (k+1) m) : frame hd hr dim (Level.footprint hd hr a) = half a := by
  subst m
  have ext (x y : Framing L (k+1) (r+1)) (h : x.a = y.a) : x = y := by
    cases x; cases y; congr
  apply ext
  rw [half_a]
  rfl


theorem Mounted.pick (hk : 0 < k) (hq : 0 < q) (h : Mounted I J β s)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) :
    ∃ t, Mounted I J β (a :: b :: t) ∧ s.Perm (a :: b :: t) ∧
      separate a (b :: t) ∧ separate b t := by
  classical
  have p := List.perm_cons_erase ha
  have h' : b ∈ s.erase a := (List.mem_cons.mp (p.mem_iff.mp hb)).resolve_left ne.symm
  have p' := p.trans ((List.perm_cons_erase h').cons a)
  have m := h.perm hk hq p'
  refine ⟨_,m,p',m.separated,?_⟩
  obtain ⟨_,r,_⟩ := m
  obtain ⟨_,_,_,_,_,_,_,⟨B⟩,l,_⟩ := r.detach
  have u := realizedBatch B
  rw [l] at u
  obtain ⟨_,_,_,_,_,_,_,_,_,sep,_⟩ := u.detach
  exact sep

theorem Mounted.initial (T : TwoLayer C k) (hq : 0 < d-k) :
    Mounted T.intermediate T.upper.outgoing (T.upper.beforeStrip ∘ T.intermediate.incoming.map)
      ((T.upper.marks.map Prod.fst).map half) :=
  Mounted.shrink (Nat.succ_pos _) hq ⟨_,realizedBatch T.upper.handles,rfl⟩

open Level

theorem inventory (T : TwoLayer C k) (hd : 0 < d) (hr : r+1 = d-k)
    (order : Fin n ≃ High T) (a : Framing T.middle (k+1) (d-k)) :
    a ∈ (T.upper.marks.map Prod.fst).map half ↔
      ∃ l, frame hd hr T.upper.dim (family T hd hr (order l)) = a := by
  simp only [family,frameHalf]
  constructor
  · intro h
    obtain ⟨_,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
    let u : High T := ⟨(m.1,T.upper.afterStrip ∘ m.2),List.mem_map_of_mem hm⟩
    exact ⟨order.symm u,by rw [order.apply_symm_apply]⟩
  · rintro ⟨l,rfl⟩
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp (order l).property
    apply List.mem_map_of_mem
    rw [← eq]
    exact List.mem_map_of_mem hm


/-- The local compatibility needed between a framed sweep in the single
surgery presentation and the outgoing level of a batch. The target handle
is the last of the stationary handles. -/
def AcrossMoves : Prop :=
  ∀ {d k r : ℕ} {A L : HandleData.Closed.{0} d} (I : Cobordism A L)
    (hd : 5 ≤ d), 2 ≤ k → 1 ≤ r → ∀ (hr : r+1 = d-k) (dim : k+1+(d-k) = d+1)
    (P Q R : Datum (space L (by omega)) k r) (K : Set L.X) (U : Set (S k)),
    Across P Q R K U → ∀ t : List (Framing L (k+1) (d-k)),
    (∀ c ∈ t, range c.a ⊆ K) →
    let a := frame (by omega) hr dim P
    let b := frame (by omega) hr dim Q
    let z := frame (by omega) hr dim R
    separate a (z :: t) → separate b (z :: t) → separate z t →
    MovesAfter I (z :: t) a b

theorem nonemptyFoot (a : Framing L (k+1) q) : (range a.a).Nonempty := by
  let z : Wall (k+1) q := (⟨EuclideanSpace.single 0 1,by simp⟩,⟨0,by simp⟩)
  exact ⟨_,mem_range_self z⟩

theorem different {a b : Framing L (k+1) q} (dis : Disjoint (range a.a) (range b.a)) :
    a ≠ b := by
  rintro rfl
  obtain ⟨x,hx⟩ := nonemptyFoot a
  exact disjoint_left.mp dis hx hx

theorem reattach (motion : AcrossMoves) : Reattach := by
  intro d k r n L N C T hd hk hr pos i j ne S
  have h : 0 < d := by omega
  have hq : 0 < d-k := by omega
  let P := fun l => family T h hr (S.order l)
  let a := fun l => frame h hr T.upper.dim (P l)
  let b := frame h hr T.upper.dim (S.feet i)
  let xs := (T.upper.marks.map Prod.fst).map half
  have inv (c) : c ∈ xs ↔ ∃ l, a l = c := inventory T h hr S.order c
  have mem (l) : a l ∈ xs := (inv _).mpr ⟨l,rfl⟩
  have inj : Function.Injective a := by
    intro l m eq
    by_contra no
    apply different (a := a l) (b := a m) _ eq
    unfold a
    rw [frameRange,frameRange]
    exact disjoint T h hr (S.order.injective.ne no)
  obtain ⟨t,mt,perm,sa,sz⟩ := (Mounted.initial T hq).pick (Nat.succ_pos _) hq
    (mem i) (mem j) (inj.ne ne)
  have rest (c) : c ∈ a j :: t ↔ ∃ l, l ≠ i ∧ a l = c := by
    constructor
    · intro hc
      obtain ⟨l,rfl⟩ := (inv c).mp (perm.mem_iff.mpr (List.mem_cons_of_mem _ hc))
      exact ⟨l,fun e => different (sa _ hc) (congrArg a e.symm),rfl⟩
    · rintro ⟨l,hl,rfl⟩
      exact (List.mem_cons.mp (perm.mem_iff.mp (mem l))).resolve_left (inj.ne hl)
  have sb : separate b (a j :: t) := by
    intro c hc
    obtain ⟨l,hl,rfl⟩ := (rest _).mp hc
    unfold b a
    rw [frameRange,frameRange]
    have sep := S.apart hl.symm
    dsimp only at sep
    rw [S.fixed l hl] at sep
    exact sep
  have go : MovesAfter T.intermediate (a j :: t) (a i) b := by
    refine motion T.intermediate hd hk pos hr T.upper.dim _ _ _ _ _ S.track t ?_ sa sb sz
    intro c hc
    obtain ⟨l,hl,rfl⟩ := (rest _).mp (List.mem_cons_of_mem _ hc)
    have hj : l ≠ j := fun e => different (sz _ hc) (congrArg a e.symm)
    unfold a
    rw [frameRange]
    exact subset_iUnion (fun l : {l // l ≠ i ∧ l ≠ j} => range (P l.val).a) ⟨l,hl,hj⟩
  obtain ⟨g,ms,⟨B⟩,list,base⟩ := (mt.replace (Nat.succ_pos _) hq sb go).extract
  refine S.ofBatch (by omega) B base ?_
  rw [list]
  have members (c) : c ∈ b :: a j :: t ↔ ∃ l, frame h hr T.upper.dim (S.feet l) = c := by
    rw [List.mem_cons,rest]
    constructor
    · rintro (rfl|⟨l,hl,rfl⟩)
      · exact ⟨i,rfl⟩
      · exact ⟨l,by rw [S.fixed l hl]⟩
    · rintro ⟨l,rfl⟩
      by_cases hl : l = i
      · subst l; exact .inl rfl
      · exact .inr ⟨l,hl,by rw [S.fixed l hl]⟩
  ext f
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨_,(members _).mpr ⟨l,rfl⟩,(funext (frameAxis h hr T.upper.dim (S.feet l))).symm⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨l,rfl⟩ := (members c).mp hc
    exact ⟨l,funext (frameAxis h hr T.upper.dim (S.feet l))⟩



theorem pullFoot {U : Set M.X} {l : U → N.X}
    (hl : openProduct (Lower.patchPlots M U) (charts N.smooth) l)
    (a : Framing N k q) (sub : range a.a ⊆ range l) :
    ∃ c : Framing M k q, ∀ z, ∃ y : U, y.val = c.a z ∧ l y = a.a z := by
  choose g hg using fun z => sub (mem_range_self (f := a.a) z)
  have e : l ∘ g = a.a := funext hg
  have emb : IsEmbedding g := hl.1.isEmbedding.of_comp_iff.mp (by rw [e]; exact a.emb)
  refine ⟨⟨a.dim,Subtype.val ∘ g,IsEmbedding.subtypeVal.comp emb,?_⟩,fun z => ⟨g z,rfl,hg z⟩⟩
  intro z n s f x h
  have iff := hl.2 _ n s (g ∘ f) x rfl
  rw [← Function.comp_assoc,e] at iff
  exact (a.smooth z n s f x h).trans iff.symm

theorem pullFamily {U : Set M.X} {l : U → N.X}
    (hl : openProduct (Lower.patchPlots M U) (charts N.smooth) l)
    (v : unitInterval → Framing N k q) (hv : AttachTransport.Isotopy v)
    (sub : ∀ t, range (v t).a ⊆ range l) :
    ∃ w : unitInterval → Framing M k q, AttachTransport.Isotopy w ∧
      ∀ t z, ∃ y : U, y.val = (w t).a z ∧ l y = (v t).a z := by
  choose w hw using fun t => pullFoot hl (v t) (sub t)
  refine ⟨w,?_,hw⟩
  intro n s f x h
  choose g e eg using fun y => hw (f y).1 (f y).2
  have m := (hl.2 _ n s g x rfl).mpr (by
    rw [show l ∘ g = fun y => (v (f y).1).a (f y).2 from funext eg]
    exact hv n s f x h)
  change charts M.smooth s (Subtype.val ∘ g) x at m
  rw [show Subtype.val ∘ g = fun y => (w (f y).1).a (f y).2 from funext e] at m
  exact m

/-- A framed isotopy on an isolated replacement which avoids a protected set
in the retained part. -/
def Single (a b z : Framing L k q) (K : Set L.X) : Prop :=
  ∀ {N : HandleData.Closed.{0} d} (R : Replacement z N),
    ∃ v : unitInterval → Framing N k q, AttachTransport.Isotopy v ∧
      (∀ x, ∃ y : SurgeryData.complement z, y.val = a.a x ∧ R.keep y = (v 0).a x) ∧
      (∀ x, ∃ y : SurgeryData.complement z, y.val = b.a x ∧ R.keep y = (v 1).a x) ∧
      ∀ y : SurgeryData.complement z, y.val ∈ K → ∀ t, R.keep y ∉ range (v t).a

theorem Single.after {z : Framing L k q} {K : Set L.X} (h : Single a b z K)
    (prot : ∀ c ∈ t, range c.a ⊆ K) (sep : separate z t) (I : Cobordism A L) :
    MovesAfter I (z :: t) a b := by
  intro Y M G g ms B list c e tc te
  cases ms with
  | nil => simp at list
  | cons m ms =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj list
    let H : HandleLayer I.outgoing G k q :=
      ⟨a.dim,Y,G,g,m :: ms,B,id,.skip⟩
    let i : Index H := ⟨0,Nat.succ_pos _⟩
    obtain ⟨N,R,j,l,hj,hl,ho,_,hx,hr⟩ := Lower.smoothReplacement H i
    obtain ⟨v,hv,start,stop,avoid⟩ := h R
    have sub (u) : range (v u).a ⊆ range l := by
      rw [hr]
      rintro _ ⟨p,rfl⟩ r ne ⟨w,hw⟩
      have mem : (H.marks.get r).1 ∈ ms.map Prod.fst := by
        cases r with
        | mk n hn =>
          cases n with
          | zero => exact (ne rfl).elim
          | succ n => exact List.mem_map_of_mem (List.get_mem ms ⟨n,Nat.lt_of_succ_lt_succ hn⟩)
      let y : SurgeryData.complement m.1 := ⟨(H.marks.get r).1.a w,by
        rintro ⟨p,_,hp⟩
        exact disjoint_left.mp (sep _ mem) ⟨_,hp⟩ (mem_range_self w)⟩
      apply avoid y (prot _ mem (mem_range_self w)) u
      exact ⟨p,hj.injective (hw.symm.trans (ho y).symm)⟩
    obtain ⟨w,hw,eq⟩ := pullFamily hl v hv sub
    have ends (p : unitInterval) (x : Wall k q) (y : SurgeryData.complement m.1)
        (hy : R.keep y = (v p).a x) :
        G.map ((w p).a x) = g (I.outgoing.map y.val) := by
      obtain ⟨u,eu,lu⟩ := eq p x
      rw [← eu]
      exact (hx u).symm.trans ((congrArg j (lu.trans hy.symm)).trans (ho y))
    have first : (w 0).a = c.a := by
      funext x
      obtain ⟨y,ey,hy⟩ := start x
      apply CollarMotion.faceInj G
      rw [ends 0 x y hy,ey]
      exact (congrFun tc x).symm
    have last : (w 1).a = e.a := by
      funext x
      obtain ⟨y,ey,hy⟩ := stop x
      apply CollarMotion.faceInj G
      rw [ends 1 x y hy,ey]
      exact (congrFun te x).symm
    obtain ⟨φ,hφ⟩ := ofIsotopy (w 0) e w hw rfl last
    exact ⟨φ,hφ.trans first⟩

def SingleAcross : Prop :=
  ∀ {d k r : ℕ} {L : HandleData.Closed.{0} d} (hd : 5 ≤ d), 2 ≤ k → 1 ≤ r →
    ∀ (hr : r+1 = d-k) (dim : k+1+(d-k) = d+1)
    (P Q R : Datum (space L (by omega)) k r) (K : Set L.X) (U : Set (S k)),
    Across P Q R K U →
    Disjoint (range P.a) (range R.a) → Disjoint (range Q.a) (range R.a) →
    ∀ V : Set L.X, V ⊆ K → IsClosed V → Disjoint (range R.a) V →
    Single (frame (by omega) hr dim P) (frame (by omega) hr dim Q)
      (frame (by omega) hr dim R) V

theorem acrossMoves (s : SingleAcross) : AcrossMoves := by
  intro d k r A L I hd hk hq hr dim P Q R K U sweep t prot a b z sa sb sz
  let V : Set L.X := ⋃ i : Fin t.length, range (t.get i).a
  have sub : V ⊆ K := iUnion_subset fun i => prot _ (List.get_mem t i)
  have cl : IsClosed V := isClosed_iUnion_of_finite fun i => Upper.closedFoot _
  have dis : Disjoint (range R.a) V := by
    rw [← frameRange (by omega) hr dim R]
    exact disjoint_iUnion_right.mpr fun i => sz _ (List.get_mem t i)
  have mem (c) (hc : c ∈ t) : range c.a ⊆ V := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact subset_iUnion (fun i => range (t.get i).a) i
  intro Y M G g ms B list c e tc te
  refine Single.after (s hd hk hq hr dim P Q R K U sweep ?_ ?_ V sub cl dis) mem sz I B list c e tc te
  · rw [← frameRange (by omega) hr dim P,← frameRange (by omega) hr dim R]
    exact sa z List.mem_cons_self
  · rw [← frameRange (by omega) hr dim Q,← frameRange (by omega) hr dim R]
    exact sb z List.mem_cons_self

theorem addOfSingle (s : SingleAcross) (turn : Reverse) : MarkedSlidesSpec.add :=
  addOfGeometry (reattach (acrossMoves s)) turn


/-- Translate a framed track on a quotient presentation into the family
of framings tested by the handle attachment library. -/
theorem trackFamily {X : Space} (cl : ClosedSpace X) (dim : k+1+(r+1) = d+1)
    (f : X ≃ₜ N.X) (df : IsDiffeomorphism X.presentation N.smooth f)
    {P Q : Datum X k r} {H : unitInterval × Surgery.Foot k r → X}
    (track : Framed.Track P Q H) :
    ∃ v : unitInterval → Framing N (k+1) (r+1), AttachTransport.Isotopy v ∧
      ∀ t z, (v t).a z = f (H (t,wallFoot k r z)) := by
  obtain ⟨start,_,_,S,_,iso⟩ := track
  have : CompactSpace (D r) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using!
      isCompact_closedBall (0 : V (r+1)) 1
  obtain ⟨F,_,amb,_,_,act,_⟩ := IndexGeometry.TOP08.Isotopy.extension S X.presentation H
    inferInstance iso univ isOpen_univ (subset_univ _) (by
      rw [← Atlas.boundary,cl.2]; simp)
  let j := P.a ∘ wallFoot k r
  have matchJ : ∀ z, matchesAt (wallPlots (k+1) (r+1)) (charts X.presentation) j z :=
    fun _ n s g x _ => Rounding.attaching_plots P _ n s (wallFoot k r ∘ g) x rfl
  let v : unitInterval → Framing N (k+1) (r+1) := fun t =>
    { dim := dim
      a := f ∘ (fun y => F (t,y)) ∘ j
      emb := by
        obtain ⟨sm,g,sg,l,u⟩ := amb.2.1 t
        let e : X ≃ₜ X := ⟨⟨_,g,l,u⟩,continuous_iff_continuousAt.mpr fun y => (sm y).1,
          continuous_iff_continuousAt.mpr fun y => (sg y).1⟩
        exact f.isEmbedding.comp (e.isEmbedding.comp (P.embedding.comp (wallFoot k r).isEmbedding))
      smooth := by
        intro z n s g x hx
        exact ((matchJ z n s g x hx).trans (DGlue.diffeoPlots (amb.2.1 t) (j ∘ g) x)).trans
          (DGlue.diffeoPlots df _ x) }
  refine ⟨v,?_,fun t z => congrArg f (by
    change F (t,P.a (wallFoot k r z)) = _
    rw [← start,act])⟩
  intro n s g x test
  obtain ⟨U,o,hx,u,su,eq⟩ := test
  have ht : ambient Subtype.val s (Prod.fst ∘ g) x :=
    ⟨U,o,hx,Prod.fst ∘ u,su.fst,eq.fun_comp Prod.fst⟩
  have hw : wallPlots (k+1) (r+1) s (Prod.snd ∘ g) x :=
    ⟨U,o,hx,Prod.snd ∘ u,su.snd,eq.fun_comp Prod.snd⟩
  have hp := (matchJ _ n s (Prod.snd ∘ g) x rfl).mp hw
  have hf := (variableTime (L := PairedLowerLinks.Foot.closedModel X cl) amb ht
    (p := j ∘ Prod.snd ∘ g) hp.1).mp hp
  exact (DGlue.diffeoPlots df _ x).mp hf


/-- A comparison of two smooth surgery models, relative to a closed set
away from the attaching footprint. No agreement is needed at the seam. -/
def CompareLevels : Prop :=
  ∀ {d k r : ℕ} {L N : HandleData.Closed.{0} d} (hd : 5 ≤ d), 2 ≤ k → 1 ≤ r →
    ∀ (dim : k+1+(r+1) = d+1) (R : Datum (space L (by omega)) k r)
      (S : Replacement (frame (by omega) rfl dim R) N) (V : Set L.X),
      IsClosed V → Disjoint (range R.a) V →
      ∃ (G : Germs R) (P : Presentation R G) (f : P.N ≃ₜ N.X),
        ClosedSpace P.N ∧ IsDiffeomorphism P.N.presentation N.smooth f ∧
        ∀ (x : exterior R) (y : SurgeryData.complement (frame (by omega) rfl dim R)),
          x.val ∈ V → x.val = y.val → f (P.level (keep R x)) = S.keep y

theorem isolated (cmp : CompareLevels) (hd : 5 ≤ d) (hk : 2 ≤ k) (hq : 1 ≤ r)
    {m : ℕ} (hr : r+1 = m) (dim : k+1+m = d+1)
    (P Q R : Datum (space L (by omega)) k r) (K : Set L.X) (U : Set (S k))
    (sw : Across P Q R K U)
    (p : Disjoint (range P.a) (range R.a)) (q : Disjoint (range Q.a) (range R.a))
    (V : Set L.X) (sub : V ⊆ K) (cl : IsClosed V) (dis : Disjoint (range R.a) V) :
    Single (frame (by omega) hr dim P) (frame (by omega) hr dim Q)
      (frame (by omega) hr dim R) V := by
  subst m
  intro N S
  have h : 0 < d := by omega
  let W : Set L.X := (range P.a ∪ range Q.a) ∪ V
  have closed (D : Datum (space L h) k r) : IsClosed (range D.a) := by
    rw [← frameRange h rfl dim D]
    exact Upper.closedFoot _
  have dw : Disjoint (range R.a) W :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨p.symm,q.symm⟩,dis⟩
  obtain ⟨G,Z,f,cz,df,agree⟩ := cmp hd hk hq dim R S W (((closed P).union (closed Q)).union cl) dw
  obtain ⟨P',Q',H,left,right,track,_,miss⟩ := sw G Z
  obtain ⟨v,hv,eq⟩ := trackFamily cz dim f df track
  have away (x : L.X) (hx : x ∈ W) : x ∈ SurgeryData.complement (frame h rfl dim R) := by
    rintro ⟨w,_,hw⟩
    exact disjoint_left.mp dw (by rw [← frameRange h rfl dim R]; exact ⟨w,hw⟩) hx
  refine ⟨v,hv,?_,?_,?_⟩
  · intro z
    obtain ⟨x,ex,px⟩ := left (wallFoot k r z)
    have hx : x.val ∈ W := .inl (.inl ⟨_,ex.symm⟩)
    refine ⟨⟨x.val,away _ hx⟩,ex,?_⟩
    rw [eq,track.1,px]
    exact (agree x _ hx rfl).symm
  · intro z
    obtain ⟨x,ex,px⟩ := right (wallFoot k r z)
    have hx : x.val ∈ W := .inl (.inr ⟨_,ex.symm⟩)
    refine ⟨⟨x.val,away _ hx⟩,ex,?_⟩
    rw [eq,track.2.1,px]
    exact (agree x _ hx rfl).symm
  · rintro y hy t ⟨z,hz⟩
    let x : exterior R := ⟨y.val,by
      rintro ⟨u,_,hu⟩
      exact disjoint_left.mp dis ⟨u,hu⟩ hy⟩
    apply miss x (sub hy)
    exact ⟨(t,wallFoot k r z),f.injective ((eq t z).symm.trans
      (hz.trans (agree x y (.inr hy) rfl).symm))⟩

theorem singleAcross (cmp : CompareLevels) : SingleAcross := by
  intro d k r L hd hk hq hr dim P Q R K U sw p q V sub cl dis N S
  exact isolated cmp hd hk hq hr dim P Q R K U sw p q V sub cl dis S

theorem addOfComparison (cmp : CompareLevels) (turn : Reverse) : MarkedSlidesSpec.add :=
  addOfSingle (singleAcross cmp) turn

/-- Identify the rounded quotient with the prescribed replacement, keeping
the parametrization on the closed part of the exterior used by the slide. -/
theorem compareLevels : CompareLevels := by
  intro d k r L N hd hk hr dim R S V cl dis
  let a := frame (by omega) rfl dim R
  obtain ⟨G,P,B,T,f,closed,df,leg⟩ := SlideLevelModel.model (L := L) hd hk hr dim R a rfl
  have sep : Disjoint (range a.a) V := by
    rw [show range a.a = range R.a from frameRange _ rfl dim R]
    exact dis
  obtain ⟨e,de,fix⟩ := ReplacementComparison.compare hd hk hr a T S V cl sep
  refine ⟨G,P,f.trans e,closed,?_,?_⟩
  · obtain ⟨sf,g,sg,gf,fg⟩ := df
    obtain ⟨se,u,su,ue,eu⟩ := de
    have atlas := B.smooth.smoothStructure.property.1.1
    exact ⟨SmoothManifolds.manifoldContDiff_comp _ _ _ _ atlas f e sf se,
      g ∘ u,SmoothManifolds.manifoldContDiff_comp _ _ _ _ atlas u g su sg,
      fun x => (congrArg g (ue (f x))).trans (gf x),
      fun y => (congrArg e (fg (u y))).trans (eu y)⟩
  · intro x y hx eq
    exact (congrArg e (leg x y eq)).trans (fix y (eq ▸ hx))

end Gluing

/-- The two elementary additions on the original marked cobordism. -/
theorem add : MarkedSlidesSpec.add := by
  apply Gluing.addOfComparison Gluing.compareLevels
  intro d k l n L N C T hd hk hl sum side o E _ _ p hp A inc
  exact SlideReversal.reverse T hd hk hl sum side o hp A inc

end IndexGeometry.TOP08.MarkedSlides
