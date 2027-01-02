import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.TubeModels
open TubeModelsSpec P202.Cellular P202Specs.Topology P202.Topology
open KTheoryFoundations.RelativeObstructionStages Set
open scoped unitInterval
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] [CWStructure M] [CWStructure Y]

lemma unionSub (U L : Subcomplex M) :
    ∃ A : Subcomplex M, A.carrier = U.carrier ∪ L.carrier := by
  let C := fun n => U.cells n ∪ L.cells n
  have e : (⋃ (n : ℕ) (c : C n), openCell M n c.val) = U.carrier ∪ L.carrier := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,⟨c,hc⟩,hx⟩ := mem_iUnion₂.mp hx
      rcases hc with h|h
      · exact Or.inl (mem_iUnion₂.mpr ⟨n,⟨c,h⟩,hx⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨n,⟨c,h⟩,hx⟩)
    · rintro (hx|hx)
      · obtain ⟨n,c,hx⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨n,⟨c.val,Or.inl c.property⟩,hx⟩
      · obtain ⟨n,c,hx⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨n,⟨c.val,Or.inr c.property⟩,hx⟩
  refine ⟨⟨C,?_⟩,e⟩
  intro n c hc
  rw [e]
  rcases hc with h|h
  · exact (U.contains_closures n c h).trans subset_union_left
  · exact (L.contains_closures n c h).trans subset_union_right

open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

lemma skel (A : Subcomplex M) (x : A) (n : ℕ) :
    letI := subcomplexCWStructure A
    x ∈ skeleton A n ↔ x.val ∈ skeleton M n := by
  let := subcomplexCWStructure A
  simp only [skeleton,mem_iUnion]
  constructor
  · rintro ⟨j,hj,c,z,hz⟩
    exact ⟨j,hj,(show A.cells j from c).val,z,congrArg Subtype.val hz⟩
  · rintro ⟨j,hj,c,z,hz⟩
    have h := cell_selected x.property (show x.val ∈ openCell M j c from ⟨z,hz⟩)
    exact ⟨j,hj,⟨c,h⟩,z,Subtype.ext hz⟩

omit [CWStructure Y] in
lemma extendDisjoint (U L : Subcomplex M) (sep : Disjoint L.carrier U.carrier)
    (g : C(M,Y)) {l : C(L,Y)} (H : (g.comp (inc L)).Homotopy l) :
    ∃ (f : C(M,Y)) (F : g.Homotopy f),
      (∀ t x, x ∈ U.carrier → F (t,x) = g x) ∧ ∀ t (x : L), F (t,x.val) = H (t,x) := by
  classical
  obtain ⟨A,ha⟩ := unionSub U L
  let T : Set (I × A) := {z | z.2.val ∈ L.carrier}
  let S : Set (I × A) := {z | z.2.val ∈ U.carrier}
  let w : I × A → Y := fun z =>
    if h : z.2.val ∈ L.carrier then H (z.1,⟨z.2.val,h⟩) else g z.2.val
  have hu (z : I × A) (hz : z ∈ S) : w z = g z.2.val :=
    dite_eq_right (fun h => Set.disjoint_left.mp sep h hz)
  have hl (z : I × A) (hz : z ∈ T) : w z = H (z.1,⟨z.2.val,hz⟩) := dite_eq_left hz
  have cp : Continuous (fun z : I × A => z.2.val) := continuous_subtype_val.comp continuous_snd
  have ct : ContinuousOn w T := by
    rw [continuousOn_iff_continuous_domRestrict]
    let r : T → I × L := fun z => (z.val.1,⟨z.val.2.val,z.property⟩)
    have cr : Continuous r := (continuous_fst.comp continuous_subtype_val).prodMk
      ((cp.comp continuous_subtype_val).subtype_mk _)
    exact (H.continuous.comp cr).congr (fun z => (hl z.val z.property).symm)
  have cs : ContinuousOn w S := (g.continuous.comp cp).continuousOn.congr hu
  have cw := cs.union_of_isClosed ct ((subcomplexClosed U).preimage cp)
    ((subcomplexClosed L).preimage cp)
  have all : S ∪ T = univ := eq_univ_of_forall fun z =>
    show z.2.val ∈ U.carrier ∪ L.carrier from ha ▸ z.2.property
  rw [all,continuousOn_univ] at cw
  let p : C(A,Y) := ⟨fun x => w (1,x),cw.comp (continuous_const.prodMk continuous_id)⟩
  let W : (g.comp (inc A)).Homotopy p :=
    ⟨⟨w,cw⟩,by
      intro x
      change w (0,x) = g x.val
      unfold w
      split
      · exact H.apply_zero _
      · rfl,fun _ => rfl⟩
  obtain ⟨f,F,hF⟩ := cwHomotopyExtension M Y A g p W
  refine ⟨f,F,?_,?_⟩
  · intro t x hx
    let y : A := ⟨x,by rw [ha]; exact Or.inl hx⟩
    exact (hF t y).trans (hu (t,y) hx)
  · intro t x
    let y : A := ⟨x.val,by rw [ha]; exact Or.inr x.property⟩
    exact (hF t y).trans (hl (t,y) x.property)

theorem approximate (U L : Subcomplex M) (sep : Disjoint L.carrier U.carrier)
    (B : Subcomplex Y) (g : C(M,Y)) (hu : MapsTo g U.carrier (skeleton Y 0))
    (hl : MapsTo g L.carrier B.carrier) :
    ∃ (h : C(M,Y)) (H : g.Homotopy h), IsCellular h ∧
      (∀ t x, x ∈ U.carrier → H (t,x) = g x) ∧
      ∀ t x, x ∈ L.carrier → H (t,x) ∈ B.carrier := by
  let := subcomplexCWStructure L
  let := subcomplexCWStructure B
  let a : C(L,B) := ⟨fun x => ⟨g x.val,hl x.property⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨c,hc,⟨C⟩⟩ := cellularApproximation (emptySubcomplex L) a
    (by intro n x hx; simpa using hx.1)
  let D : (g.comp (inc L)).Homotopy ((inc B).comp c) :=
    ⟨(inc B).comp C.toHomotopy.toContinuousMap,fun x => congrArg Subtype.val (C.apply_zero x),
      fun x => congrArg Subtype.val (C.apply_one x)⟩
  obtain ⟨f,F,fU,fL⟩ := extendDisjoint U L sep g D
  have fu (x : M) (hx : x ∈ U.carrier) : f x = g x :=
    (F.apply_one x).symm.trans (fU 1 x hx)
  have fl (x : L) : f x.val = (c x).val :=
    (F.apply_one _).symm.trans ((fL 1 x).trans (D.apply_one x))
  obtain ⟨A,ha⟩ := unionSub U L
  have hon : IsCellularOn f A := by
    intro n x hx
    rw [ha] at hx
    rcases hx with ⟨hx|hx,hn⟩
    · rw [fu x hx]
      obtain ⟨m,hm,y⟩ := mem_iUnion₂.mp (hu hx)
      exact mem_iUnion₂.mpr ⟨m,by omega,y⟩
    · let z : L := ⟨x,hx⟩
      change f z.val ∈ _
      rw [fl z]
      exact (skel B (c z) n).mp (hc n ((skel L z n).mpr hn))
  obtain ⟨h,hh,⟨H⟩⟩ := cellularApproximation A f hon
  refine ⟨h,F.trans H.toHomotopy,hh,?_,?_⟩
  · intro t x hx
    have ax : x ∈ A.carrier := by rw [ha]; exact Or.inl hx
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact fU _ _ hx
    · exact (H.eq_fst _ ax).trans (fu x hx)
  · intro t x hx
    have ax : x ∈ A.carrier := by rw [ha]; exact Or.inr hx
    let z : L := ⟨x,hx⟩
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact (fL _ z).symm ▸ (show D (_,z) ∈ B.carrier from (C (_,z)).property)
    · exact (H.eq_fst _ ax).symm ▸ (show f z.val ∈ B.carrier by rw [fl z]; exact (c z).property)

open SimpleMaps DeckSpec KernelSpec TubeSpec JointTopology.Homotopy
open scoped MonoidAlgebra

omit [CWStructure M] [CWStructure Y] in
theorem relative {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Z] {ω : Orient} {i : C(X,M)} {p : C(Z,Y)}
    {f : C(X,Z)} {A : Subcomplex X} {B : Subcomplex Z} {b : Y} {T : Marked M b}
    (h : TubeModelsSpec.Real ω i p f A B T) : Relative f p b A B T.chain T.ker := by
  obtain ⟨_,_,l,k,W,V,P,Q,e,d,m,hm,ha,_⟩ := h
  exact ⟨⟨T.model⟩,ω,l,k,W,V,P,Q,e,d,m,hm,ha⟩

open HCover.Spec SubgroupCover SimpleMaps.GeometryRows SimpleMaps.Transport
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open private liftMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

/-- A common selection depending only on the disk in the coefficient space.
It is only evaluated on maps known to have lifts. -/
abbrev Selection (b : Y) := ∀ n : ℕ, (Disk n → Y) → C(Disk n, Total b)

def Valid {b : Y} (s : Selection b) : Prop :=
  ∀ n (f : Disk n → Y), (∃ w : C(Disk n,Total b), ∀ z, f z = endpoint ⊥ (w z)) →
    ∀ z, f z = endpoint ⊥ (s n f z)

omit [CWStructure Y] in
lemma selection (b : Y) (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Y b)))) :
    ∃ s : Selection b, Valid s := by
  classical
  obtain ⟨y,_⟩ := hp.1 b
  have aux (n : ℕ) (f : Disk n → Y) :
      ∃ w : C(Disk n,Total b), (∃ v : C(Disk n,Total b), ∀ z, f z = endpoint ⊥ (v z)) →
        ∀ z, f z = endpoint ⊥ (w z) := by
    by_cases h : ∃ v : C(Disk n,Total b), ∀ z, f z = endpoint ⊥ (v z)
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨ContinuousMap.const _ y,fun t => (h t).elim⟩
  choose s hs using aux
  exact ⟨s,hs⟩

omit [CWStructure Y] in
lemma selectedChoices (p : C(M,Y)) (A : Subcomplex M) {b : Y}
    (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Y b))))
    {s : Selection b} (hs : Valid s) :
    ∃ l : Choices p b A, ∀ n c z, ((l n c).val z).val.2 =
      s n (fun u => p (characteristic M n c.val u)) z := by
  have hh (n : ℕ) (c : RelCell A n) :
      ∀ z, p (characteristic M n c.val z) =
        endpoint ⊥ (s n (fun u => p (characteristic M n c.val u)) z) := by
    apply hs
    obtain ⟨l⟩ := (DeckChains.coordinates p b hp A n).1 c
    refine ⟨⟨fun z => (l.val z).val.2,
      continuous_snd.comp (continuous_subtype_val.comp l.val.continuous)⟩,fun z => ?_⟩
    exact (congrArg p (l.property z)).symm.trans (l.val z).property
  let l : Choices p b A := fun n c =>
    ⟨⟨fun z => ⟨(characteristic M n c.val z,s n (fun u => p (characteristic M n c.val u)) z),
      hh n c z⟩,((characteristic M n c.val).continuous.prodMk
        (s n (fun u => p (characteristic M n c.val u))).continuous).subtype_mk _⟩,fun _ => rfl⟩
  exact ⟨l,fun _ _ _ => rfl⟩

def Aligned {b : Y} (s : Selection b) (p : M → Y) {C : Chains (Pi1 Y b)}
    (a : Labels M b C) : Prop :=
  ∀ n j z, (a n j z).2 = s n (fun u => p (a n j u).1) z

def Common {b : Y} (s : Selection b) (h : C(M,Y)) (T : Marked M b) : Prop :=
  Aligned s h T.source ∧ Aligned s id T.target

open P202.Topology.MappingCylinder
omit [CWStructure M] in
theorem marked {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Z] [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Z n)]
    [ConnectedSpace Y] {b : Y} {s : Selection b} (hs : Valid s)
    (ω : Orient) (h : C(M,Y)) (i : C(X,M)) (p : C(Z,Y)) (f : C(X,Z))
    (A : Subcomplex X) (B : Subcomplex Z)
    (hf : IsCellular f) (hAB : MapsTo f A.carrier B.carrier)
    (hcomm : ∀ x, p (f x) = h (i x)) :
    ∃ T : Marked M b, TubeModelsSpec.Real ω i p f A B T ∧ Common s h T := by
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨l,hl⟩ := selectedChoices (p.comp f) A hp hs
  obtain ⟨k,hk⟩ := selectedChoices p B hp hs
  obtain ⟨W,w⟩ := DeckChains.frames (p.comp f) b hp
  obtain ⟨W',w'⟩ := DeckChains.frames p b hp
  obtain ⟨P⟩ := w A ω l
  obtain ⟨Q⟩ := w' B ω k
  obtain ⟨U,⟨e⟩⟩ := enumerate P
  obtain ⟨V,⟨d⟩⟩ := enumerate Q
  let F := liftMap P Q f (fun _ => rfl) (fun _ _ hx => Cells.cellular_skeletonLT f hf hx)
  have H : MapsTo F.map P.B.carrier Q.B.carrier := by
    rw [P.carrier,Q.carrier]
    exact fun _ hz => hAB hz
  obtain ⟨m,hm,_⟩ := DeckChains.Assembly.map_rows P Q f F H (fun _ => rfl)
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  obtain ⟨K,⟨r⟩⟩ := Kernel.existsFiberProof a
  let T : Marked M b := ⟨⟨U,V,a,K,r⟩,
    fun n j z => (i (characteristic X n (e.index n j).val z),((l n (e.index n j)).val z).val.2),
    fun n j z => (p (characteristic Z n (d.index n j).val z),((k n (d.index n j)).val z).val.2)⟩
  refine ⟨T,⟨hf,hAB,l,k,W,W',P,Q,e,d,m,hm,ha,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,?_,?_⟩
  · intro n j z
    refine (hl n (e.index n j) z).trans ?_
    exact congrArg (fun t => s n t z) (funext fun u => hcomm _)
  · exact fun n j z => hk n (d.index n j) z

lemma finitePart [Finite (Σ n, Cell M n)] (A : Subcomplex M) :
    letI := subcomplexCWStructure A
    Finite (Σ n, Cell A n) :=
  Finite.of_injective (fun c : Σ n, A.cells n => (⟨c.1,c.2.val⟩ : Σ n, Cell M n))
    (Function.Injective.sigma_map Function.injective_id fun _ => Subtype.val_injective)

variable [Finite (Σ n, Cell M n)] [Finite (Σ n, Cell Y n)] [ConnectedSpace Y]
    {b : Y} {s : Selection b} {h : C(M,Y)}

lemma part (hs : Valid s) (ω : Orient) (hh : IsCellular h)
    (A : Subcomplex M) (B : Subcomplex Y) (ab : MapsTo h A.carrier B.carrier) :
    ∃ T : Marked M b, Part ω h A B T ∧ Common s h T := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  let := finitePart A
  let := finitePart B
  let f : C(A,B) := ⟨fun x => ⟨h x.val,ab x.property⟩,
    (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : IsCellular f := fun n x hx => (skel B (f x) n).mpr (hh n ((skel A x n).mp hx))
  obtain ⟨T,ht,hc⟩ := marked hs ω h (inc A) (inc B) f (emptySubcomplex A)
    (emptySubcomplex B) hf (by simp) (fun _ => rfl)
  exact ⟨T,⟨f,fun _ => rfl,ht⟩,hc⟩

lemma outside (hs : Valid s) (ω : Orient) (hh : IsCellular h)
    (V A : Subcomplex M) (B : Subcomplex Y) (av : A.carrier ⊆ V.carrier)
    (ab : MapsTo h A.carrier B.carrier) :
    ∃ T : Marked M b, Exterior ω h V A.carrier B.carrier T ∧ Common s h T := by
  let := subcomplexCWStructure V
  let := finitePart V
  obtain ⟨D,hd,_⟩ := DeckChains.inside A V av
  have hf : IsCellular (h.comp (inc V)) := fun n x hx => hh n ((skel V x n).mp hx)
  obtain ⟨T,ht,hc⟩ := marked hs ω h (inc V) (ContinuousMap.id Y) _ D B hf
    (by rw [hd]; exact fun _ hx => ab hx) (fun _ => rfl)
  exact ⟨T,⟨D,B,hd,rfl,ht⟩,hc⟩

end IndexGeometry.TOP08.TubeModels
namespace IndexGeometry.TOP08.TubeModels
open TubeModelsSpec P202.Cellular P202Specs.Topology P202.Topology
open KTheoryFoundations.RelativeObstructionStages Set
open SimpleMaps DeckSpec KernelSpec TubeSpec JointTopology.Homotopy
open SimpleMaps.GeometryRows SimpleMaps.Transport
open scoped MonoidAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {M Y X : Type} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace X]
  [CWStructure M] [CWStructure X] {b : Y} {C : Chains (Pi1 Y b)}

def origin (n : ℕ) : OpenDisk n := ⟨0,by simp⟩

/-- Cells of an ambient CW pair supported on the indicated difference. -/
abbrev Active (D : Set M) (n : ℕ) :=
  {c : Cell M n // interiorMap M n c (origin n) ∈ D}

structure Region (i : C(X,M)) (A : Subcomplex X) (D : Set M) where
  embedding : Topology.IsEmbedding i
  skeletal : ∀ n : ℕ, ∀ x, x ∈ skeleton X n ↔ i x ∈ skeleton M n
  support : ∀ x, i x ∈ D ↔ x ∉ A.carrier
  cells : ∀ n, RelCell A n ≃ Active D n
  chart : ∀ n c z, i (characteristic X n c.val z) =
    characteristic M n (cells n c).val z

def whole (A : Subcomplex M) : Region (ContinuousMap.id M) A A.carrierᶜ where
  embedding := Topology.IsEmbedding.id
  skeletal := fun _ _ => Iff.rfl
  support := fun _ => Iff.rfl
  cells := fun n => Equiv.subtypeEquiv (Equiv.refl _) fun c =>
    not_congr (DeckChains.cell_mem A c (origin n))
  chart := fun _ _ _ => rfl

def within (V : Subcomplex M) :
    letI := subcomplexCWStructure V
    ∀ A : Subcomplex V, ∀ S : Set M, A.carrier = (inc V) ⁻¹' S →
    Region (inc V) A (V.carrier \ S) := by
  letI := subcomplexCWStructure V
  intro A S he
  have eq (n : ℕ) (c : V.cells n) : c ∈ A.cells n ↔ interiorMap M n c.val (origin n) ∈ S := by
    rw [DeckChains.cell_mem A c (origin n),he]
    rfl
  let e (n : ℕ) : RelCell A n ≃ Active (V.carrier \ S) n := {
    toFun := fun c =>
      let v : V.cells n := c.val
      ⟨v.val,(DeckChains.cell_mem V _ _).mp v.property,mt (eq n v).mpr c.property⟩
    invFun := fun c =>
      let v : V.cells n := ⟨c.val,(DeckChains.cell_mem V _ _).mpr c.property.1⟩
      ⟨v,mt (eq n v).mp c.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine ⟨Topology.IsEmbedding.subtypeVal,fun n x => skel V x n,?_,e,fun _ _ _ => rfl⟩
  intro x
  rw [he]
  exact ⟨fun hx => hx.2,fun hx => ⟨x.property,hx⟩⟩

structure Listing (D : Set M) (a : Labels M b C) where
  neg : ∀ i, i < 0 → C.r i = 0
  cells : ∀ n : ℕ, Fin (C.r n) ≃ Active D n
  chart : ∀ n j z, (a n j z).1 = characteristic M n (cells n j).val z

variable {D E : Set M} {s : Selection b} {a : Labels M b C} {K : Chains (Pi1 Y b)}
  {c : Labels M b K}

lemma sameLabel (A : Listing D a) (B : Listing E c) {p : M → Y}
    (ha : Aligned s p a) (hc : Aligned s p c)
    (n : ℕ) (j : Fin (C.r n)) (k : Fin (K.r n)) (he : (A.cells n j).val = (B.cells n k).val) :
    a n j = c n k := by
  have eq (z) : (a n j z).1 = (c n k z).1 := by rw [A.chart,B.chart,he]
  funext z
  apply Prod.ext (eq z)
  rw [ha,hc]
  exact congrArg (fun f => s n f z) (funext fun t => congrArg p (eq t))

structure Book (ω : Orient) (D : Set M) (a : Labels M b C) where
  X : Type
  [top : TopologicalSpace X]
  [cw : CWStructure X]
  i : C(X,M)
  p : C(X,Y)
  A : Subcomplex X
  region : Region i A D
  l : Choices p b A
  [cover : CWStructure (DeckSpec.Space p b)]
  P : Frame p b A ω l
  e : Enumeration P C
  label : ∀ n j z, a n j z = (i (characteristic X n (e.index n j).val z),
      ((l n (e.index n j)).val z).val.2)

attribute [instance] Book.top Book.cw Book.cover
variable {ω : Orient}

def Book.list (A : Book ω D a) : Listing D a where
  neg := A.e.negative
  cells := fun n => (A.e.index n).trans (A.region.cells n)
  chart := by
    intro n j z
    rw [A.label]
    exact A.region.chart n _ z

def Book.loc (A : Book ω D a) (w : DeckSpec.Space A.p b) :=
  (A.i w.val.1,w.val.2)

lemma Book.inj (A : Book ω D a) : Function.Injective A.loc := by
  intro x y h
  exact Subtype.ext (Prod.ext (A.region.embedding.injective (congrArg Prod.fst h))
    (show (A.loc x).2 = (A.loc y).2 from congrArg Prod.snd h))

variable {N : Type} [TopologicalSpace N] [CWStructure N] {F : Set N}
  {R : Chains (Pi1 Y b)} {r : Labels N b R}

def Push (A : Book ω D a) (B : Book ω F r) (f : M → N) (u : Map C R) : Prop :=
  ∃ (g : CellularMap (DeckSpec.Space A.p b) (DeckSpec.Space B.p b))
    (h : MapsTo g.map A.P.B.carrier B.P.B.carrier),
    (∀ x, B.loc (g.map x) = (f (A.loc x).1,(A.loc x).2)) ∧ Realizes A.e B.e u g h

lemma Push.unique {A : Book ω D a} {B : Book ω F r} {f : M → N} {u v : Map C R}
    (hu : Push A B f u) (hv : Push A B f v) :
    ∀ i x, u.app i x = v.app i x := by
  obtain ⟨g,h,hg,ug⟩ := hu
  obtain ⟨g',h',hg',vg⟩ := hv
  have e : g = g' := by
    have em : g.map = g'.map := ContinuousMap.ext fun x =>
      B.inj ((hg x).trans (hg' x).symm)
    cases g
    cases g'
    congr
  subst g'
  rintro (n|n) x
  · obtain ⟨y,rfl⟩ := (coord A.e n).surjective x
    exact (ug n y).trans (vg n y).symm
  · funext j
    have := B.e.negative (Int.negSucc n) (by omega)
    have := j.isLt
    omega

lemma Push.compose {J : Type} [TopologicalSpace J] [CWStructure J] {G : Set J} {d : Labels J b K} {A : Book ω D a} {B : Book ω G d} {T : Book ω F r}
    {f : M → J} {g : J → N} {u : Map C K} {v : Map K R}
    (hu : Push A B f u) (hv : Push B T g v) :
    Push A T (g ∘ f) (SimpleMaps.comp v u) := by
  obtain ⟨l,hl,el,ul⟩ := hu
  obtain ⟨m,hm,em,vm⟩ := hv
  refine ⟨m.comp l,hm.comp hl,?_,realizeComp A.e B.e T.e ul vm⟩
  intro x
  change T.loc (m.map (l.map x)) = _
  rw [em,el]
  rfl

open private liftMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open P202.Topology.MappingCylinder

lemma horizontal (A : Book ω D a) (B : Book ω E c) (p : M → Y)
    (ha : ∀ x, A.p x = p (A.i x)) (hb : ∀ x, B.p x = p (B.i x))
    (sub : range A.i ⊆ range B.i) (survive : ∀ x, A.i x ∈ E → A.i x ∈ D) :
    ∃ u, Push A B id u := by
  choose l hl using fun x => sub (mem_range_self (f := A.i) x)
  let f : C(A.X,B.X) := ⟨l,B.region.embedding.continuous_iff.mpr
    (by rw [show B.i ∘ l = A.i from funext hl]; exact A.i.continuous)⟩
  have eq (x) : B.i (f x) = A.i x := hl x
  have hf : IsCellular f := by
    intro n x hx
    rw [B.region.skeletal,eq]
    exact (A.region.skeletal n x).mp hx
  have hv (x) : B.p (f x) = A.p x := by rw [hb,eq,ha]
  have hs : MapsTo f A.A.carrier B.A.carrier := by
    intro x hx
    by_contra h
    have he := (B.region.support _).mpr h
    rw [eq] at he
    exact (A.region.support _).mp (survive x he) hx
  let L := liftMap A.P B.P f hv (fun _ _ hx => Cells.cellular_skeletonLT f hf hx)
  have hL : MapsTo L.map A.P.B.carrier B.P.B.carrier := by
    rw [A.P.carrier,B.P.carrier]
    exact fun _ hz => hs hz
  obtain ⟨u,hu⟩ := realize A.e B.e L hL (fun _ _ => rfl)
  exact ⟨u,L,hL,fun x => Prod.ext (eq x.val.1) rfl,hu⟩

lemma Book.generator (A : Book ω D a) (n : ℕ) (j : Fin (C.r n)) :
    coord A.e n (diskClass A.P.B n (A.P.idx n ⟨A.e.index n j,A.l n (A.e.index n j)⟩) (ω n)) =
      Pi.single j 1 := by
  change readRows _ (A.P.coord n _) = _
  unfold diskClass
  rw [A.P.gen,readRows_single]

lemma Book.disk (A : Book ω D a) (n : ℕ) (j : Fin (C.r n)) (z : Disk n) :
    A.loc (characteristic (DeckSpec.Space A.p b) n
      (A.P.idx n ⟨A.e.index n j,A.l n (A.e.index n j)⟩).val z) = a n j z := by
  rw [A.P.chart,A.label]
  exact Prod.ext (congrArg A.i ((A.l n (A.e.index n j)).property z)) rfl

lemma Push.single {A : Book ω D a} {B : Book ω E c} {u : Map C K}
    (hu : Push A B id u) (n : ℕ) (j : Fin (C.r n)) (k : Fin (K.r n))
    (eq : a n j = c n k) :
    u.app n (Pi.single j 1) = Pi.single k 1 := by
  obtain ⟨g,h,hg,ug⟩ := hu
  rw [← A.generator n j,← B.generator n k,ug]
  apply congrArg (coord B.e n)
  apply DeckChains.push_disk
  intro z
  apply B.inj
  rw [hg,A.disk,B.disk,eq]
  rfl

open JointTopology.CellChains JointTopology.CellQuotients P202Specs.RelativeSingularChains
open P202Specs.CellularChains CategoryTheory
lemma Push.kill {A : Book ω D a} {B : Book ω E c} {u : Map C K}
    (hu : Push A B id u) (n : ℕ) (j : Fin (C.r n)) (hz : ∀ z, (a n j z).1 ∉ E) :
    u.app n (Pi.single j 1) = 0 := by
  obtain ⟨g,h,hg,ug⟩ := hu
  rw [← A.generator n j,ug,← map_zero (coord B.e n)]
  apply congrArg (coord B.e n)
  let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  let k := A.P.idx n ⟨A.e.index n j,A.l n (A.e.index n j)⟩
  let t := diskMap A.P.B n k ≫ onLayer A.P.B B.P.B g h n
  have ht : ∀ x, t.map x ∈ (layer B.P.B n).subspace := by
    intro z
    apply Or.inl
    rw [B.P.carrier]
    let w := characteristic (DeckSpec.Space A.p b) n k.val z.down
    change (g.map w).val.1 ∈ B.A.carrier
    by_contra e
    have hh : (B.loc (g.map w)).1 ∈ E := (B.region.support _).mpr e
    rw [hg,show A.loc w = a n j z.down from A.disk n j z.down] at hh
    exact hz z.down hh
  change (H.map (diskMap A.P.B n k) ≫ H.map (onLayer A.P.B B.P.B g h n)) (ω n 1) = _
  rw [← H.map_comp]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (killed ℤ ℤ t ht (n : ℤ))) (ω n 1)

def partition {J : Set M} (he : E = D ∪ J) (hd : Disjoint D J) (n : ℕ) :
    Active D n ⊕ Active J n ≃ Active E n := by
  classical
  subst E
  exact {
    toFun := Sum.elim (fun x => ⟨x.val,Or.inl x.property⟩) (fun x => ⟨x.val,Or.inr x.property⟩)
    invFun := fun x => if h : interiorMap M n x.val (origin n) ∈ D then .inl ⟨x.val,h⟩
      else .inr ⟨x.val,x.property.resolve_left h⟩
    left_inv := by
      rintro (x|x)
      · dsimp only [Sum.elim_inl]
        rw [dite_eq_left x.property]
      · dsimp only [Sum.elim_inr]
        rw [dite_eq_right (fun h => disjoint_left.mp hd h x.property)]
    right_inv := by intro x; dsimp only; split <;> rfl }

open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

variable {J : Set M} {d : Labels M b R}
lemma blocks (A : Book ω D a) (B : Book ω E c) (T : Book ω J d)
    (he : E = D ∪ J) (hd : Disjoint D J) (hx : Disjoint (range A.i) J)
    {p : M → Y} (ha : Aligned s p a) (hc : Aligned s p c) (ht : Aligned s p d)
    {u : Map C K} {v : Map K R} (hu : Push A B id u) (hv : Push B T id v)
    (n : ℕ) :
    ∃ σ : Fin (C.r n) ⊕ Fin (R.r n) ≃ Fin (K.r n),
      (∀ j, a n j = c n (σ (.inl j)) ∧
        u.app n (Pi.single j 1) = Pi.single (σ (.inl j)) 1 ∧
        v.app n (Pi.single (σ (.inl j)) 1) = 0) ∧
      ∀ j, d n j = c n (σ (.inr j)) ∧
        v.app n (Pi.single (σ (.inr j)) 1) = Pi.single j 1 := by
  let e := partition he hd n
  let σ := ((A.list.cells n).sumCongr (T.list.cells n)).trans (e.trans (B.list.cells n).symm)
  have l (j) : (A.list.cells n j).val = (B.list.cells n (σ (.inl j))).val := by
    simp only [σ,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.apply_symm_apply]
    subst E
    rfl
  have r' (j) : (T.list.cells n j).val = (B.list.cells n (σ (.inr j))).val := by
    simp only [σ,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.apply_symm_apply]
    subst E
    rfl
  refine ⟨σ,?_,?_⟩
  · intro j
    have h := sameLabel A.list B.list ha hc n _ _ (l j)
    refine ⟨h,hu.single n _ _ h,hv.kill n _ ?_⟩
    intro z
    rw [← h,A.label]
    exact disjoint_left.mp hx (mem_range_self _)
  · intro j
    have h := sameLabel T.list B.list ht hc n _ _ (r' j)
    exact ⟨h,hv.single n _ _ h.symm⟩

lemma sequenceOf (A : Book ω D a) (B : Book ω E c) (T : Book ω J d)
    (he : E = D ∪ J) (hd : Disjoint D J) (hx : Disjoint (range A.i) J)
    {p : M → Y} (ha : Aligned s p a) (hc : Aligned s p c) (ht : Aligned s p d)
    {u : Map C K} {v : Map K R} (hu : Push A B id u) (hv : Push B T id v) :
    ∃ w : Seq C K R, Matches w a c d ∧ (∀ i x, w.e i (x,0) = u.app i x) ∧
      ∀ i y, ((w.e i).symm y).2 = v.app i y := by
  classical
  choose σ hl hr using blocks A B T he hd hx ha hc ht hu hv
  let τ : ∀ i : ℤ, Fin (C.r i) ⊕ Fin (R.r i) ≃ Fin (K.r i)
    | .ofNat n => σ n
    | .negSucc n => by
      rw [A.e.negative _ (by omega),B.e.negative _ (by omega),T.e.negative _ (by omega)]
      exact Equiv.equivOfIsEmpty _ _
  let e := fun i => joinRows (G := Pi1 Y b) (τ i)
  have left (i : ℤ) (x) : e i (x,0) = u.app i x := by
    have eq : (e i).toLinearMap.comp (LinearMap.inl _ _ _) = u.app i := by
      apply (Pi.basisFun _ _).ext
      intro j
      rw [Pi.basisFun_apply]
      change e i (Pi.single j 1,0) = _
      rw [show e i _ = _ from (joinBasis (G := Pi1 Y b) (τ i)).1 j]
      cases i with
      | ofNat n => exact (hl n j).2.1.symm
      | negSucc n => have := A.e.negative (Int.negSucc n) (by omega); have := j.isLt; omega
    exact DFunLike.congr_fun eq x
  have right (i : ℤ) (y) : ((e i).symm y).2 = v.app i y := by
    have eq : (v.app i).comp (e i).toLinearMap = LinearMap.snd _ _ _ := by
      apply ((Pi.basisFun _ _).prod (Pi.basisFun _ _)).ext
      rintro (j|j)
      · simp only [Module.Basis.prod_apply,Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,Pi.basisFun_apply,LinearMap.comp_apply,
          LinearEquiv.coe_coe,LinearMap.snd_apply]
        rw [show e i _ = _ from (joinBasis (G := Pi1 Y b) (τ i)).1 j]
        cases i with
        | ofNat n => exact (hl n j).2.2
        | negSucc n => have := A.e.negative (Int.negSucc n) (by omega); have := j.isLt; omega
      · simp only [Module.Basis.prod_apply,Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,Pi.basisFun_apply,LinearMap.comp_apply,
          LinearEquiv.coe_coe,LinearMap.snd_apply]
        rw [show e i _ = _ from (joinBasis (G := Pi1 Y b) (τ i)).2 j]
        cases i with
        | ofNat n => exact (hr n j).2
        | negSucc n => have := T.e.negative (Int.negSucc n) (by omega); have := j.isLt; omega
    have t : v.app i (e i ((e i).symm y)) = ((e i).symm y).2 := DFunLike.congr_fun eq _
    rwa [LinearEquiv.apply_symm_apply,eq_comm] at t
  have proj (i : ℤ) (x) (y) : v.app i (e i (x,y)) = y := by
    rw [← right,LinearEquiv.symm_apply_apply]
  let w : Seq C K R := {
    e := e
    basis := fun i => ⟨τ i,joinBasis (τ i)⟩
    inc := by intro i x; rw [left,left,u.comm]
    proj := by intro i x y; rw [right,← v.comm,proj] }
  refine ⟨w,?_,left,right⟩
  exact fun n => ⟨fun j => ⟨σ n (.inl j),(joinBasis (σ n)).1 j,(hl n j).1⟩,
    fun j => ⟨σ n (.inr j),(joinBasis (σ n)).2 j,(hr n j).1⟩⟩

variable [CWStructure Y] {h : C(M,Y)} {I₁ I₂ I₃ O₁ O₂ O₃ : Set M} {D' E' J' : Set Y}
    {U V W : Marked M b}

structure Record (ω : Orient) (s : Selection b) (h : C(M,Y)) (D : Set M) (E : Set Y)
    (I : Set M) (O : Set Y) (U : Marked M b) where
  src : Book ω D U.source
  dst : Book ω E U.target
  aligned : Common s h U
  source : ∀ x, src.p x = h (src.i x)
  target : ∀ x, dst.p x = dst.i x
  dom : range src.i = I
  cod : range dst.i = O
  push : Push src dst h U.chain

structure Cut (D E J I K L : Set M) : Prop where
  parts : E = D ∪ J
  sep : Disjoint D J
  drop : Disjoint I J
  inside : I ⊆ K
  ambient : K ⊆ L
  first : I ∩ E ⊆ D

variable {O P Q : Set Y}

private lemma subEq {Z : Type} {X Y : Set Z} (h : X = Y) : X ⊆ Y := h.le

lemma triangle (A : Record ω s h D D' I₁ O U) (B : Record ω s h E E' I₂ P V)
    (T : Record ω s h J J' I₃ Q W) (hs : Cut D E J I₁ I₂ I₃) (ht : Cut D' E' J' O P Q) :
    Nonempty (Triangle U V W) := by
  obtain ⟨i,hi⟩ := horizontal A.src B.src h A.source B.source
    (by rw [A.dom,B.dom]; exact hs.inside)
    (fun x hx => hs.first ⟨subEq A.dom (mem_range_self x),hx⟩)
  obtain ⟨q,hq⟩ := horizontal B.src T.src h B.source T.source
    (by rw [B.dom,T.dom]; exact hs.ambient)
    (fun _ hx => subEq hs.parts.symm (Or.inr hx))
  obtain ⟨j,hj⟩ := horizontal A.dst B.dst id A.target B.target
    (by rw [A.cod,B.cod]; exact ht.inside)
    (fun x hx => ht.first ⟨subEq A.cod (mem_range_self x),hx⟩)
  obtain ⟨r,hr⟩ := horizontal B.dst T.dst id B.target T.target
    (by rw [B.cod,T.cod]; exact ht.ambient)
    (fun _ hx => subEq ht.parts.symm (Or.inr hx))
  obtain ⟨l,hl,le,lq⟩ := sequenceOf A.src B.src T.src hs.parts hs.sep (by rw [A.dom]; exact hs.drop)
    A.aligned.1 B.aligned.1 T.aligned.1 hi hq
  obtain ⟨m,hm,me,mq⟩ := sequenceOf A.dst B.dst T.dst ht.parts ht.sep (by rw [A.cod]; exact ht.drop)
    A.aligned.2 B.aligned.2 T.aligned.2 hj hr
  refine ⟨⟨⟨l,m,?_,?_⟩,hl,hm⟩⟩
  · intro n x
    rw [le,me]
    exact (hi.compose B.push).unique (A.push.compose hj) n x
  · intro n x y
    rw [mq]
    have eq : r.app n (V.chain.app n (l.e n (x,y))) = W.chain.app n (q.app n (l.e n (x,y))) :=
      (B.push.compose hr).unique (hq.compose T.push) n _
    rw [eq,← lq,LinearEquiv.symm_apply_apply]

lemma recordOf {Z : Type} [TopologicalSpace Z] [CWStructure Z]
    {i : C(X,M)} {p : C(Z,Y)} {f : C(X,Z)} {A : Subcomplex X} {B : Subcomplex Z}
    (ra : Region i A D) (rb : Region p B D') (hc : ∀ x, p (f x) = h (i x))
    (hu : TubeModelsSpec.Real ω i p f A B U) (ha : Common s h U) :
    Nonempty (Record ω s h D D' (range i) (range p) U) := by
  obtain ⟨_,_,l,k,W₁,W₂,R,T,e,t,m,⟨⟨g,hg,hx,hm⟩,_⟩,he,hl,hk⟩ := hu
  let src : Book ω D U.source := ⟨X,i,p.comp f,A,ra,l,R,e,hl⟩
  let dst : Book ω D' U.target := ⟨Z,p,p,B,rb,k,T,t,hk⟩
  refine ⟨⟨src,dst,ha,hc,fun _ => rfl,rfl,rfl,g,hg,?_,realizeEntries e t U.chain m g hg hm he⟩⟩
  intro x
  change (p (g.map x).val.1,(g.map x).val.2) = (h (i x.val.1),x.val.2)
  rw [hx]
  exact Prod.ext (hc _) rfl

lemma partRecord {A : Subcomplex M} {B : Subcomplex Y}
    (hu : Part ω h A B U) (ha : Common s h U) :
    Nonempty (Record ω s h A.carrier B.carrier A.carrier B.carrier U) := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  obtain ⟨f,hf,hr⟩ := hu
  have t := recordOf (within A (emptySubcomplex A) ∅ (by simp))
    (within B (emptySubcomplex B) ∅ (by simp)) (f := f) (h := h) hf hr ha
  simpa only [sdiff_empty,inc,ContinuousMap.coe_mk,Subtype.range_coe] using t

lemma extRecord {V : Subcomplex M} {S : Set M} {Q : Set Y}
    (hu : Exterior ω h V S Q U) (ha : Common s h U) :
    Nonempty (Record ω s h (V.carrier \ S) Qᶜ V.carrier univ U) := by
  let := subcomplexCWStructure V
  obtain ⟨A,B,ha',hb,hr⟩ := hu
  have t := recordOf (within V A S ha') (whole B) (h := h) (f := h.comp (inc V))
    (fun _ => rfl) hr ha
  simpa only [inc,ContinuousMap.coe_mk,Subtype.range_coe,ContinuousMap.coe_id,range_id,hb] using t

lemma fullRecord {A : Subcomplex M} {B : Subcomplex Y}
    (hu : TubeModelsSpec.Real ω (ContinuousMap.id M) (ContinuousMap.id Y) h A B U)
    (ha : Common s h U) :
    Nonempty (Record ω s h A.carrierᶜ B.carrierᶜ univ univ U) := by
  have t := recordOf (whole A) (whole B) (h := h) (f := h) (fun _ => rfl) hu ha
  simpa only [ContinuousMap.coe_id,range_id] using t

omit [CWStructure Y] in
lemma reindex (A : Book ω D a) (B : Book ω D c) {p : M → Y}
    (ha : Aligned s p a) (hc : Aligned s p c)
    {u : Map C K} (hu : Push A B id u) :
    ∃ e : Enumeration B.P C,
      (∀ n j z, a n j z = (B.i (characteristic B.X n (e.index n j).val z),
        ((B.l n (e.index n j)).val z).val.2)) ∧
      ∀ (n : ℕ) x j, u.app n x ((B.e.index n).symm (e.index n j)) = x j := by
  let σ (n : ℕ) := (A.list.cells n).trans (B.list.cells n).symm
  have he (n : ℕ) j : a n j = c n (σ n j) :=
    sameLabel A.list B.list ha hc _ _ _ (by simp [σ])
  have un (n : ℕ) j := hu.single n j (σ n j) (he n j)
  have atidx (n : ℕ) x j : u.app n x (σ n j) = x j := by
    let L := LinearMap.proj (R := ℤ[Pi1 Y b]) (φ := fun _ : Fin (K.r n) => ℤ[Pi1 Y b]) (σ n j)
    have eq : L.comp (u.app n) = LinearMap.proj j := by
      apply (Pi.basisFun _ _).ext
      intro k
      rw [Pi.basisFun_apply]
      change u.app n (Pi.single k 1) (σ n j) = (Pi.single k 1 : C.V n) j
      rw [un]
      simp [Pi.single_apply]
    exact DFunLike.congr_fun eq x
  let e : Enumeration B.P C := {
    negative := A.e.negative
    index := fun n => (σ n).trans (B.e.index n)
    diff := by
      intro n i j
      change C.d n _ _ = B.P.diff n (Finsupp.single (B.e.index (n+1) (σ (n+1) i)) 1)
        (B.e.index n (σ n j))
      rw [← B.e.diff,← atidx n (C.d n (Pi.single i 1)) j,← u.comm]
      exact congrArg (fun x => K.d n x (σ n j)) (un (n+1) i) }
  refine ⟨e,fun n j z => (congrFun (he n j) z).trans (B.label n _ z),?_⟩
  intro n x j
  simpa only [e,Equiv.trans_apply,Equiv.symm_apply_apply] using atidx n x j

lemma excision {A : Subcomplex M} {B : Subcomplex Y}
    (L : Record ω s h A.carrierᶜ B.carrierᶜ I₁ univ U)
    (hv : TubeModelsSpec.Real ω (ContinuousMap.id M) (ContinuousMap.id Y) h A B V)
    (ha : Common s h V) :
    TubeModelsSpec.Real ω (ContinuousMap.id M) (ContinuousMap.id Y) h A B U := by
  obtain ⟨hh,hab,l,k,W₁,W₂,R,T,e,t,m,hm,he,hl,hk⟩ := hv
  obtain ⟨g,hg,hx,hm'⟩ := hm.1
  let src : Book ω A.carrierᶜ V.source :=
    ⟨M,ContinuousMap.id M,(ContinuousMap.id Y).comp h,A,whole A,l,R,e,hl⟩
  let dst : Book ω B.carrierᶜ V.target :=
    ⟨Y,ContinuousMap.id Y,ContinuousMap.id Y,B,whole B,k,T,t,hk⟩
  have push : Push src dst h V.chain :=
    ⟨g,hg,hx,realizeEntries e t V.chain m g hg hm' he⟩
  obtain ⟨u,hu⟩ := horizontal L.src src h L.source (fun _ => rfl)
    (fun x _ => ⟨x,rfl⟩) (fun _ z => z)
  obtain ⟨v,hv⟩ := horizontal L.dst dst id L.target (fun _ => rfl)
    (fun x _ => ⟨x,rfl⟩) (fun _ z => z)
  obtain ⟨e',le,ue⟩ := reindex L.src src L.aligned.1 ha.1 hu
  obtain ⟨t',lt,vt⟩ := reindex L.dst dst L.aligned.2 ha.2 hv
  refine ⟨hh,hab,l,k,W₁,W₂,R,T,e',t',m,hm,?_,le,lt⟩
  intro n i j
  let x := (e.index n).symm (e'.index n i)
  let y := (t.index n).symm (t'.index n j)
  have ei : e.index n x = e'.index n i := (e.index n).apply_symm_apply _
  have ej : t.index n y = t'.index n j := (t.index n).apply_symm_apply _
  have eq : U.source n i = V.source n x := by
    funext z
    rw [le,hl,ei]
  have uc := hu.single n i x eq
  have comm : v.app n (U.chain.app n (Pi.single i 1)) =
      V.chain.app n (u.app n (Pi.single i 1)) :=
    (L.push.compose hv).unique (hu.compose push) n _
  have hval : v.app n (U.chain.app n (Pi.single i 1)) y = U.chain.app n (Pi.single i 1) j :=
    vt n _ j
  rw [← hval,comm,uc,he,ei,ej]

private lemma cutAbs {X : Type} (U : Set X) :
    Cut U univ Uᶜ U univ univ := by
  constructor <;> grind

private lemma cutRel {X : Type} (S V L : Set X) (_hs : S ⊆ V) (hl : L ⊆ V)
    (hd : Disjoint L S) :
    Cut L (V \ S) (V \ (S ∪ L)) L V V := by
  rw [Set.disjoint_left] at hd
  constructor <;> (try rw [Set.disjoint_left]) <;> grind

private lemma cutSeam {X : Type} (S V : Set X) (hs : S ⊆ V) :
    Cut S V (V \ S) S V V := by
  constructor <;> (try rw [Set.disjoint_left]) <;> grind

lemma system [Finite (Σ n, Cell M n)] [Finite (Σ n, Cell Y n)] [ConnectedSpace Y]
    (U S V L : Subcomplex M) (Q B : Subcomplex Y) (b : Y)
    (cover : U.carrier ∪ V.carrier = univ) (meet : U.carrier ∩ V.carrier = S.carrier)
    (bd : L.carrier ⊆ V.carrier) (sep : Disjoint L.carrier U.carrier)
    (free : Disjoint Q.carrier B.carrier) (hh : IsCellular h)
    (hu : MapsTo h U.carrier Q.carrier) (hl : MapsTo h L.carrier B.carrier) :
    Nonempty (TubeModelsSpec.System U S V L Q B b h) := by
  obtain ⟨ω,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨s,hs⟩ := selection b (((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1)
  have su : S.carrier ⊆ U.carrier := meet.ge.trans inter_subset_left
  have sv : S.carrier ⊆ V.carrier := meet.ge.trans inter_subset_right
  have hS := hu.mono_left su
  obtain ⟨u,ru,cu⟩ := part hs ω hh U Q hu
  obtain ⟨t,rt,ct⟩ := part hs ω hh S Q hS
  obtain ⟨l,rl,cl⟩ := part hs ω hh L B hl
  obtain ⟨k,rk,ck⟩ := marked hs ω h (ContinuousMap.id M) (ContinuousMap.id Y) h
    (emptySubcomplex M) (emptySubcomplex Y) hh (by simp) (fun _ => rfl)
  obtain ⟨v,rv,cv⟩ := outside hs ω hh V (emptySubcomplex M) (emptySubcomplex Y)
    (by simp) (by simp)
  rw [emptySubcomplex_carrier,emptySubcomplex_carrier] at rv
  obtain ⟨r,rr,cr⟩ := outside hs ω hh V S Q sv hS
  obtain ⟨A,hA⟩ := unionSub S L
  obtain ⟨Z,hZ⟩ := unionSub Q B
  obtain ⟨d,rd,cd⟩ := outside hs ω hh V A Z (by rw [hA]; exact union_subset sv bd)
    (by rw [hA,hZ]; exact fun _ hx => hx.imp (fun z => hS z) (fun z => hl z))
  rw [hA,hZ] at rd
  obtain ⟨z,rz,cz⟩ := marked hs ω h (ContinuousMap.id M) (ContinuousMap.id Y) h
    U Q hh hu (fun _ => rfl)
  obtain ⟨au⟩ := partRecord ru cu
  obtain ⟨at'⟩ := partRecord rt ct
  obtain ⟨al⟩ := partRecord rl cl
  obtain ⟨ak⟩ := fullRecord rk ck
  rw [emptySubcomplex_carrier,emptySubcomplex_carrier,compl_empty,compl_empty] at ak
  obtain ⟨av⟩ := extRecord rv cv
  rw [sdiff_empty,compl_empty] at av
  obtain ⟨ar⟩ := extRecord rr cr
  obtain ⟨ad⟩ := extRecord rd cd
  have eq : V.carrier \ S.carrier = U.carrierᶜ := by
    ext x
    have hx : x ∈ U.carrier ∪ V.carrier := subEq cover.symm (mem_univ x)
    rw [← meet]
    simp only [mem_sdiff,mem_inter_iff,mem_compl_iff]
    exact ⟨fun z y => z.2 ⟨y,z.1⟩,fun z => ⟨hx.resolve_left z,fun a => z a.1⟩⟩
  have re := excision (A := U) (B := Q) (I₁ := V.carrier) (U := r) (s := s)
    (by rw [← eq]; exact ar) rz cz
  obtain ⟨ae⟩ := fullRecord re cr
  obtain ⟨first⟩ := triangle au ak ae (cutAbs _) (cutAbs _)
  obtain ⟨second⟩ := triangle at' av ar (cutSeam _ _ sv) (cutAbs _)
  have tc : Cut B.carrier Q.carrierᶜ (Q.carrier ∪ B.carrier)ᶜ B.carrier univ univ := by
    simpa only [compl_eq_univ_sdiff] using cutRel Q.carrier univ B.carrier (subset_univ _) (subset_univ _) free.symm
  obtain ⟨third⟩ := triangle al ar ad (cutRel _ _ _ sv bd (sep.mono_right su)) tc
  exact ⟨⟨ω,u,k,t,v,l,r,d,ru,rk,rt,rv,rl,rr,re,rd,first,second,third⟩⟩

open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec

theorem models : TubeModelsSpec.models := by
  intro N m k a A Y _ _ _ _ Q B b g vertices free hu hl
  let := A.pair.cw
  let := A.finite
  rw [← A.tube_eq] at hu
  rw [← A.pair.carrier] at hl
  obtain ⟨h,H,hh,hU,hL⟩ := approximate A.U A.pair.sub A.separate B g
    (hu.mono_right vertices) hl
  have fixed (t) (i) (z) : H (t,attach (a i) z) = g (attach (a i) z) :=
    hU t _ (by rw [A.tube_eq]; exact ⟨(i,z),rfl⟩)
  have u : MapsTo h A.U.carrier Q.carrier := by
    intro x hx
    rw [← H.apply_one x,hU 1 x hx]
    exact hu hx
  have l : MapsTo h A.pair.sub.carrier B.carrier := by
    intro x hx
    rw [← H.apply_one x]
    exact hL 1 x hx
  obtain ⟨T⟩ := system A.U A.S A.V A.pair.sub Q B b A.cover A.overlap A.boundary
    A.separate free hh u l
  exact ⟨⟨h,H,fixed,fun t x hx => hL t x (by rw [A.pair.carrier]; exact hx),T⟩⟩

/-- Specialization to the witnesses of expandedMove. The track on each
product is stationary throughout the extra cellular approximation, hence
also on its core and on the rim. The original prescribed track may be
concatenated with this stationary continuation. -/
theorem expanded {N : Manifold} {m k : ℕ} {a : Fin m → Tube N (k+1) (k+1)}
    (A : Adapted a) {Z : Type} [TopologicalSpace Z] [CWStructure Z] [ConnectedSpace Z]
    [CWStructure (Fin m)] (f : C(Fin m,Z)) (hf : IsCellular f)
    (vertices : ∃ e : Fin m ≃ Cell (Fin m) 0, ∀ i, openCell (Fin m) 0 (e i) = {i}) :
    letI := Cells.cwStructure f hf
    Finite (Σ n, Cell (MappingCylinder.Space f) n) →
    ∀ (B : Subcomplex (MappingCylinder.Space f)) (b : MappingCylinder.Space f)
      (g : C(N,MappingCylinder.Space f)),
    B.carrier ⊆ range (top f) →
    Disjoint (bottomSubcomplex f hf).carrier (range (top f)) →
    (∀ i z, g (attach (a i) z) = bottom f i) → MapsTo g (bd N) B.carrier →
    ∃ T : Models A (bottomSubcomplex f hf) B b g,
      (∀ t i z, T.H (t,attach (a i) z) = bottom f i) ∧
      (∀ i x, T.h (attach (a i) (x,center (k+1))) = bottom f i) ∧
      ∀ i x y, T.h (attach (a i) (x,rim y)) = bottom f i := by
  let := Cells.cwStructure f hf
  intro fin B b g hb hd hg hl
  let := (IndexGeometry.TOP08.Covering.cw Z).2.1
  have pc : PathConnectedSpace (MappingCylinder.Space f) := by
    refine ⟨⟨b⟩,fun x y => ?_⟩
    let p := (PathConnectedSpace.somePath (retract f x) (retract f y)).map (top f).continuous
    exact ⟨(((slide f).evalAt x).trans p).trans ((slide f).evalAt y).symm⟩
  have v : (bottomSubcomplex f hf).carrier ⊆ skeleton (MappingCylinder.Space f) 0 := by
    rw [bottomSubcomplex_carrier]
    obtain ⟨e,he⟩ := vertices
    rintro _ ⟨i,rfl⟩
    refine mem_iUnion₂.mpr ⟨0,le_rfl,mem_iUnion.mpr ⟨CellLabel.bottom (e i),?_⟩⟩
    erw [Cells.openCell_bottom]
    exact ⟨i,by rw [he]; exact rfl,rfl⟩
  have u : MapsTo g (unionTubes a) (bottomSubcomplex f hf).carrier := by
    rw [bottomSubcomplex_carrier]
    rintro _ ⟨⟨i,z⟩,rfl⟩
    exact ⟨i,(hg i z).symm⟩
  obtain ⟨T⟩ := models A (bottomSubcomplex f hf) B b g v (hd.mono_right hb) u hl
  have eq (t i z) := (T.fixed t i z).trans (hg i z)
  have final (i z) := (T.H.apply_one (attach (a i) z)).symm.trans (eq 1 i z)
  exact ⟨T,eq,fun i x => final i _,fun i x y => final i _⟩

end IndexGeometry.TOP08.TubeModels
