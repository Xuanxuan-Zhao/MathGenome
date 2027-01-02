import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Excision
import Mathlib.Topology.UrysohnsLemma

noncomputable section
open JointTopology.Homotopy.HRel.Spec P202.Cellular P202Specs.Topology
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Excision
open ExcisionSpec

variable {X : Type u} [TopologicalSpace X] {U V : Set X} {x : overlap U V}
  {P : Type} [TopologicalSpace P] {E : Set P} {n : ℕ}

abbrev Family (P : Type) [TopologicalSpace P] (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  C(P × UnitCube n × I, X)

def respects (x : overlap U V) (E : Set P) (F : Family P n X) : Prop :=
  (∀ p z, z ∈ J n → F (p,z) = x.val.val) ∧
  (∀ p z, z ∈ T n → F (p,z) ∈ V) ∧
  ∀ p ∈ E, ∀ z, F (p,z) ∈ U

/-- On each vertical line the image is in one member of the triad.
The closed sets record where the other choice might be impossible. -/
def separated (U V : Set X) (F : Family P n X) : Prop :=
  ∃ A B : Set (P × UnitCube n), IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
    (∀ p z t, F (p,z,t) ∉ U → (p,z) ∈ A) ∧
    (∀ p z t, F (p,z,t) ∉ V → (p,z) ∈ B)

theorem compress [CompactSpace P] [T2Space P] {F : Family P n X}
    (hf : respects x E F) (hs : separated U V F) :
    ∃ G, respects x E G ∧ F.HomotopicWith G (respects x E) ∧ ∀ z, G z ∈ U := by
  obtain ⟨A,B,hA,hB,hd,ha,hb⟩ := hs
  obtain ⟨f,h0,h1,hi⟩ := exists_continuous_zero_one_of_isClosed hA hB hd
  let r : C(P × UnitCube n,I) := ⟨fun z => ⟨f z,hi z⟩, f.continuous.subtype_mk _⟩
  have ra : ∀ z ∈ A, r z = 0 := fun z h => Subtype.ext (h0 h)
  have rb : ∀ z ∈ B, r z = 1 := fun z h => Subtype.ext (h1 h)
  let H : C(I × P × UnitCube n × I,X) :=
    ⟨fun w => F (w.2.1,w.2.2.1,w.2.2.2 * max (σ w.1) (r (w.2.1,w.2.2.1))),by fun_prop⟩
  have good (s : I) : respects x E (n := n)
      ⟨fun z => H (s,z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
    refine ⟨?_,?_,fun p hp z => hf.2.2 p hp _⟩
    · rintro p ⟨z,t⟩ (hz|ht)
      · exact hf.1 p _ (Or.inl hz)
      · apply hf.1
        exact Or.inr (show t * max (σ s) (r (p,z)) = 0 by rw [show t = 0 from ht, zero_mul])
    · rintro p ⟨z,t⟩ ht
      change F (p,z,t * max (σ s) (r (p,z))) ∈ V
      by_contra h
      have e := rb _ (hb _ _ _ h)
      rw [e, max_eq_right (show σ s ≤ 1 from (σ s).property.2), mul_one] at h
      exact h (hf.2.1 p _ ht)
  refine ⟨_,good 1,⟨{
                       toFun := H
                       continuous_toFun := H.continuous
                       map_zero_left := ?_
                       map_one_left := fun _ => rfl
                       prop' := good }⟩,?_⟩
  · rintro ⟨p,z,t⟩
    change F (p,z,t * max (σ 0) (r (p,z))) = _
    rw [unitInterval.symm_zero,max_eq_left (show r (p,z) ≤ 1 from (r (p,z)).property.2),mul_one]
  · rintro ⟨p,z,t⟩
    change F (p,z,t * max (σ 1) (r (p,z))) ∈ U
    rw [unitInterval.symm_one,max_eq_right (show 0 ≤ r (p,z) from (r (p,z)).property.1)]
    by_contra h
    have e := ra _ (ha _ _ _ h)
    rw [e,mul_zero,hf.1 p (z,0) (Or.inr rfl)] at h
    exact h x.val.property

def Separation (x : overlap U V) (E : Set P) (n : ℕ) : Prop :=
  ∀ F : Family P n X, respects x E F →
    ∃ G, respects x E G ∧ F.HomotopicWith G (respects x E) ∧ separated U V G

theorem deform [CompactSpace P] [T2Space P] (hs : Separation x E n)
    {F : Family P n X} (hf : respects x E F) :
    ∃ G, respects x E G ∧ F.HomotopicWith G (respects x E) ∧ ∀ z, G z ∈ U := by
  obtain ⟨_,hg,h,hs'⟩ := hs F hf
  obtain ⟨G,hG,k,hU⟩ := compress hg hs'
  exact ⟨G,hG,h.trans k,hU⟩

def slice {F : Family P n X} (hf : respects x E F)
    (hu : ∀ z, F z ∈ U) (p : P) : relativeCube n (overlap U V) x :=
  ⟨⟨fun z => ⟨F (p,z),hu _⟩, (F.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun z hz => Subtype.ext (hf.1 p z hz), fun _ hz => hf.2.1 p _ hz⟩

theorem onto (hs : Separation x (∅ : Set Unit) n) :
    Function.Surjective (inclusion U V x n) := by
  rintro q
  induction q using Quotient.inductionOn with
  | _ f =>
    let F : Family Unit n X := ⟨fun z => f.val z.2, f.val.continuous.comp continuous_snd⟩
    have hf : respects x ∅ F :=
      ⟨fun _ => f.property.1,fun _ _ hz => f.property.2 hz,fun _ h => h.elim⟩
    obtain ⟨G,hg,⟨H⟩,hu⟩ := deform hs hf
    refine ⟨Quotient.mk _ (slice hg hu ()), Eq.symm (Quotient.sound ?_)⟩
    refine ⟨{
      toFun := fun z => H (z.1,(),z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => H.apply_zero ((),z)
      map_one_left := fun z => H.apply_one ((),z)
      prop' := fun t => ⟨(H.prop t).1 (),fun _ hz => (H.prop t).2.1 () _ hz⟩ }⟩

theorem endpointDeformation {F G : Family P n X}
    (H : F.HomotopyWith G (respects x E)) (hg : respects x E G)
    (hu : ∀ z, G z ∈ U) (p : P) (hp : p ∈ E)
    (f : relativeCube n (overlap U V) x) (e : ∀ z, F (p,z) = (f.val z).val) :
    ContinuousMap.HomotopicWith f.val (slice hg hu p).val
      (admissible n (overlap U V) x) := by
  exact ⟨{
    toFun := fun z => ⟨H (z.1,p,z.2),(H.prop z.1).2.2 p hp z.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext ((H.apply_zero (p,z)).trans (e z))
    map_one_left := fun z => Subtype.ext (H.apply_one (p,z))
    prop' := fun t => ⟨fun z hz => Subtype.ext ((H.prop t).1 p z hz),
      fun _ hz => (H.prop t).2.1 p _ hz⟩ }⟩

theorem injective (hs : Separation x ({0,1} : Set I) n) :
    Function.Injective (inclusion U V x n) := by
  intro q q'
  induction q using Quotient.inductionOn with
  | _ f =>
    induction q' using Quotient.inductionOn with
    | _ g =>
      intro e
      obtain ⟨K⟩ := Quotient.exact e
      let F : Family I n X := K.toHomotopy.toContinuousMap
      have e0 : ∀ z, F (0,z) = (f.val z).val := K.apply_zero
      have e1 : ∀ z, F (1,z) = (g.val z).val := K.apply_one
      have hf : respects x ({0,1} : Set I) F := by
        refine ⟨fun t => (K.prop t).1,fun t _ hz => (K.prop t).2 hz,?_⟩
        rintro t (rfl|h) z
        · rw [e0]
          exact (f.val z).property
        · rw [show t = 1 from h,e1]
          exact (g.val z).property
      obtain ⟨G,hg,⟨H⟩,hu⟩ := deform hs hf
      have h0 := endpointDeformation H hg hu 0 (by simp) f e0
      have h1 := endpointDeformation H hg hu 1 (by simp) g e1
      apply Quotient.sound
      apply ContinuousMap.HomotopicWith.trans h0
      refine ContinuousMap.HomotopicWith.trans ?_ h1.symm
      exact ⟨{
        toFun := fun z => ⟨G z,hu z⟩
        continuous_toFun := G.continuous.subtype_mk _
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl
        prop' := fun t => ⟨fun z hz => Subtype.ext (hg.1 t z hz),
          fun _ hz => hg.2.1 t _ hz⟩ }⟩

/-- At least k horizontal coordinates lie in the indicated closed strips. -/
def many {D : Type} {m : ℕ} (S : Fin m → Set D) (k : ℕ) : Set D :=
  ⋃ L : Finset (Fin m), ⋃ (_ : k ≤ L.card), ⋂ i ∈ L, S i

theorem many_closed {D : Type} [TopologicalSpace D] {m : ℕ} {S : Fin m → Set D}
    (h : ∀ i, IsClosed (S i)) (k : ℕ) : IsClosed (many S k) := by
  apply isClosed_iUnion_of_finite
  intro L
  apply isClosed_iUnion_of_finite
  intro _
  exact isClosed_iInter fun i => isClosed_iInter fun _ => h i

theorem many_disjoint {D : Type} {m a b : ℕ} {S T' : Fin m → Set D}
    (h : ∀ i, Disjoint (S i) (T' i)) (hm : m < a+b) :
    Disjoint (many S a) (many T' b) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  simp only [many, Set.mem_iUnion, Set.mem_iInter] at hz hz'
  obtain ⟨L,hl,hs⟩ := hz
  obtain ⟨M,hr,ht⟩ := hz'
  have hd : Disjoint L M :=
    Finset.disjoint_left.mpr fun i hi hj => Set.disjoint_left.mp (h i) (hs i hi) (ht i hj)
  have hh := Finset.card_le_univ (L ∪ M)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hh
  omega

/-- Away from the strips where a coordinate varies, the corresponding
coordinate has been pushed to the grid. A k-connected side can then be
eliminated when fewer than k horizontal coordinates vary. -/
theorem strip_separation {m a b : ℕ} {F : Family P n X}
    (hm : m < a+b) (S R : Fin m → Set (P × UnitCube n))
    (hs : ∀ i, IsClosed (S i)) (hr : ∀ i, IsClosed (R i))
    (hd : ∀ i, Disjoint (S i) (R i))
    (hu : ∀ p z t, (p,z) ∉ many S b → F (p,z,t) ∈ U)
    (hv : ∀ p z t, (p,z) ∉ many R a → F (p,z,t) ∈ V) :
    separated U V F :=
  ⟨_,_,many_closed hs b,many_closed hr a,many_disjoint hd (by omega),
    fun p z t h => Classical.byContradiction fun e => h (hu p z t e),
    fun p z t h => Classical.byContradiction fun e => h (hv p z t e)⟩

theorem range_of_separation {a b : ℕ}
    (sur : ∀ k, k < a+b → Separation x (∅ : Set Unit) k)
    (inj : ∀ k, k+1 < a+b → Separation x ({0,1} : Set I) k) (k : ℕ) :
    (k + 1 < a + b → Function.Bijective (inclusion U V x k)) ∧
    (k + 1 = a + b → Function.Surjective (inclusion U V x k)) :=
  ⟨fun h => ⟨injective (inj k h), onto (sur k (by omega))⟩,
    fun _ => onto (sur k (by omega))⟩

theorem injective_low {a : ℕ} (h : relativeConnected a (overlap U V)) (hn : n+1 ≤ a) :
    Function.Injective (inclusion U V x n) := by
  have := h.2 n hn x
  exact fun _ _ _ => Subsingleton.elim _ _

/-- Interpolate the two reparametrizations using a time depending on the
whole point of the prism. This time selection respects all faces since
their conditions hold pointwise throughout the interpolation. -/
theorem select_time [CompactSpace P] [T2Space P] {F G : Family P n X}
    (H : F.HomotopyWith G (respects x E))
    (A B : Set (P × UnitCube n × I)) (ha : IsOpen A) (hb : IsOpen B)
    (hc : ∀ z, z ∈ A ∨ z ∈ B)
    (hu : ∀ z ∈ A, ∀ t, H (t,z) ∈ U)
    (hv : ∀ z ∈ B, ∀ t, H (t,z) ∈ V) :
    ∃ K, respects x E K ∧ F.HomotopicWith K (respects x E) ∧
      (∀ z, G z ∈ U → K z ∈ U) ∧ (∀ z, F z ∈ V → K z ∈ V) := by
  have hd : Disjoint Bᶜ Aᶜ := Set.disjoint_left.mpr fun z h k => (hc z).elim k h
  obtain ⟨f,h0,h1,hi⟩ := exists_continuous_zero_one_of_isClosed
    hb.isClosed_compl ha.isClosed_compl hd
  let r : C(P × UnitCube n × I,I) := ⟨fun z => ⟨f z,hi z⟩, f.continuous.subtype_mk _⟩
  let K : Family P n X := ⟨fun z => H (r z,z), by fun_prop⟩
  refine ⟨K,⟨fun p z hz => (H.prop (r (p,z))).1 p z hz,
    fun p z hz => (H.prop (r (p,z))).2.1 p z hz,
    fun p hp z => (H.prop (r (p,z))).2.2 p hp z⟩,⟨{
      toFun := fun w => H (w.1 * r w.2,w.2)
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := ?_
      prop' := fun t => ⟨fun p z hz => (H.prop (t * r (p,z))).1 p z hz,
        fun p z hz => (H.prop (t * r (p,z))).2.1 p z hz,
        fun p hp z => (H.prop (t * r (p,z))).2.2 p hp z⟩ }⟩,?_,?_⟩
  · intro z
    change H (0 * r z,z) = _
    rw [zero_mul,H.apply_zero]
  · intro z
    change H (1 * r z,z) = H (r z,z)
    rw [one_mul]
  · intro z hz
    by_cases h : z ∈ A
    · exact hu z h _
    change H (r z,z) ∈ U
    rw [show r z = 1 from Subtype.ext (h1 (show z ∈ Aᶜ from h)),H.apply_one]
    exact hz
  · intro z hz
    by_cases h : z ∈ B
    · exact hv z h _
    change H (r z,z) ∈ V
    rw [show r z = 0 from Subtype.ext (h0 (show z ∈ Bᶜ from h)),H.apply_zero]
    exact hz

theorem separate_of_interpolation [CompactSpace P] [T2Space P]
    {F G : Family P n X} {m a b : ℕ} (hm : m < a+b)
    (S R : Fin m → Set (P × UnitCube n))
    (hs : ∀ i, IsClosed (S i)) (hr : ∀ i, IsClosed (R i))
    (hd : ∀ i, Disjoint (S i) (R i))
    (H : F.HomotopyWith G (respects x E))
    (A B : Set (P × UnitCube n × I)) (ha : IsOpen A) (hb : IsOpen B)
    (hc : ∀ z, z ∈ A ∨ z ∈ B)
    (hu : ∀ z ∈ A, ∀ t, H (t,z) ∈ U)
    (hv : ∀ z ∈ B, ∀ t, H (t,z) ∈ V)
    (hG : ∀ p z t, (p,z) ∉ many S b → G (p,z,t) ∈ U)
    (hF : ∀ p z t, (p,z) ∉ many R a → F (p,z,t) ∈ V) :
    ∃ K, respects x E K ∧ F.HomotopicWith K (respects x E) ∧ separated U V K := by
  obtain ⟨K,hk,h,ku,kv⟩ := select_time H A B ha hb hc hu hv
  exact ⟨K,hk,h,strip_separation hm S R hs hr hd
    (fun p z t he => ku _ (hG p z t he)) (fun p z t he => kv _ (hF p z t he))⟩


section Collar
open JointTopology P202.Topology P202.Topology.HomotopyExtension

/-- Restrict the second subcomplex to the CW structure on the first. -/
theorem overlap_subcomplex [CWStructure X] (A B : Subcomplex X) :
    ∃ (_ : CWStructure A) (D : Subcomplex A), D.carrier = overlap A.carrier B.carrier := by
  obtain ⟨c,e,he⟩ := CWTopology.induced A
  let S := overlap A.carrier B.carrier
  have closed : IsClosed S := (CWTopology.closed B).preimage continuous_subtype_val
  let L (k : ℕ) : Set (Cell A k) := {d | openCell A k d ⊆ S}
  have cover : (⋃ k, ⋃ d : L k, openCell A k d.val) = S := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun k =>
      Set.iUnion_subset fun d => d.property) ?_
    intro y hy
    have mem : y ∈ ⋃ k, ⋃ d : Cell A k, openCell A k d := by
      rw [CWStructure.cover]
      trivial
    obtain ⟨k,hd⟩ := Set.mem_iUnion.mp mem
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hd
    obtain ⟨i,rfl⟩ := (e k).surjective d
    have lift (z : A) (hz : z ∈ openCell A k (e k i)) :
        z.val ∈ openCell X k i.val := by
      obtain ⟨w,rfl⟩ := hz
      exact ⟨w,(he k i _).symm⟩
    have sel := selected_of_openCell_mem B i.val (lift y hd) hy
    have hi : e k i ∈ L k := fun z hz =>
      Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨⟨i.val,sel⟩,lift z hz⟩⟩
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨⟨_,hi⟩,hd⟩⟩
  exact ⟨c,⟨L,fun k i hi => by rw [cover]; exact closure_minimal hi closed⟩,cover⟩

/-- Move a relative neighborhood of the intersection into the other side. -/
theorem side_collar [CWStructure X] (A B : Subcomplex X) :
    ∃ (H : C(I × A,X)) (O : Set X), IsOpen O ∧ B.carrier ⊆ O ∧
    (∀ y : A, H (0,y) = y.val) ∧ (∀ t (y : A), H (t,y) ∈ A.carrier) ∧
    (∀ t (y : A), y.val ∈ B.carrier → H (t,y) = y.val) ∧
    ∀ y : A, y.val ∈ O → H (1,y) ∈ B.carrier := by
  obtain ⟨c,D,hd⟩ := overlap_subcomplex A B
  let R := {p : A × I | p.2 = 0 ∨ p.1 ∈ D.carrier}
  let f : C(A,R) := ⟨fun y => ⟨(y,0),Or.inl rfl⟩,by fun_prop⟩
  let g : C(D,R) := ⟨fun y => ⟨(y.val,1),Or.inr y.property⟩,by fun_prop⟩
  obtain ⟨F,H,h⟩ := cwHomotopyExtension A R D f g {
    toFun := fun p => ⟨(p.2.val,p.1),Or.inr p.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  let Z : Set A := {y | (F y).val.2 = 0}
  have hz : IsClosed Z := isClosed_eq (by fun_prop) continuous_const
  have cl : IsClosed (Subtype.val '' Z : Set X) :=
    (CWTopology.closed A).isClosedEmbedding_subtypeVal.isClosedMap _ hz
  have eq (t : I) (y : A) (hy : y.val ∈ B.carrier) :
      (H (t,y)).val = (y,t) := by
    have d : y ∈ D.carrier := by rw [hd]; exact hy
    exact congrArg Subtype.val (h t ⟨y,d⟩)
  refine ⟨⟨fun p => (H p).val.1.val,by fun_prop⟩,_,cl.isOpen_compl,?_,?_,
    fun t y => (H (t,y)).val.1.property,?_,?_⟩
  · rintro _ hy ⟨y,hy',rfl⟩
    have e := eq 1 y hy
    rw [H.apply_one] at e
    exact zero_ne_one (α := I) ((show (F y).val.2 = 0 from hy').symm.trans
      (congrArg Prod.snd e))
  · intro y
    exact congrArg (fun z : R => z.val.1.val) (H.apply_zero y)
  · intro t y hy
    exact congrArg (fun z : A × I => z.1.val) (eq t y hy)
  · intro y hy
    change (H (1,y)).val.1.val ∈ B.carrier
    rw [H.apply_one]
    have d := (F y).property.resolve_left (fun h0 => hy ⟨y,h0,rfl⟩)
    rw [hd] at d
    exact d

theorem pasteClosed {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    (ha : IsClosed A) (hb : IsClosed B) (hc : A ∪ B = Set.univ)
    (f : C(A,X)) (g : C(B,X))
    (eq : ∀ y (h : y ∈ A) (k : y ∈ B), f ⟨y,h⟩ = g ⟨y,k⟩) :
    ∃ H : C(Y,X), (∀ y : A, H y.val = f y) ∧ (∀ y : B, H y.val = g y) := by
  classical
  have mem (y : Y) (h : y ∉ A) : y ∈ B :=
    (show y ∈ A ∪ B by rw [hc]; trivial).resolve_left h
  let H (y : Y) := if h : y ∈ A then f ⟨y,h⟩ else g ⟨y,mem y h⟩
  have a (y : A) : H y.val = f y := dite_eq_left y.property
  have b (y : B) : H y.val = g y := by
    by_cases h : y.val ∈ A
    · exact (a ⟨_,h⟩).trans (eq _ h y.property)
    · exact dite_eq_right h
  refine ⟨⟨H,?_⟩,a,b⟩
  rw [← continuousOn_univ,← hc]
  apply ContinuousOn.union_of_isClosed _ _ ha hb
  · rw [continuousOn_iff_continuous_domRestrict,show A.domRestrict H = ⇑f from funext a]
    exact f.continuous
  · rw [continuousOn_iff_continuous_domRestrict,show B.domRestrict H = ⇑g from funext b]
    exact g.continuous

structure Collar (U V : Set X) where
  H : C(I × X,X)
  left : Set X
  right : Set X
  leftOpen : IsOpen left
  rightOpen : IsOpen right
  containsLeft : U ⊆ left
  containsRight : V ⊆ right
  start : ∀ y, H (0,y) = y
  fixed : ∀ t y, y ∈ U → y ∈ V → H (t,y) = y
  preservesLeft : ∀ t y, y ∈ U → H (t,y) ∈ U
  preservesRight : ∀ t y, y ∈ V → H (t,y) ∈ V
  endLeft : ∀ y ∈ left, H (1,y) ∈ U
  endRight : ∀ y ∈ right, H (1,y) ∈ V

theorem collar_exists [CWStructure X] (A B : Subcomplex X)
    (hc : A.carrier ∪ B.carrier = Set.univ) : Nonempty (Collar A.carrier B.carrier) := by
  obtain ⟨F,R,hr,br,f0,fa,fb,fr⟩ := side_collar A B
  obtain ⟨G,L,hl,al,g0,gb,ga,gl⟩ := side_collar B A
  let S : Set (I × X) := Prod.snd ⁻¹' A.carrier
  let T' : Set (I × X) := Prod.snd ⁻¹' B.carrier
  have cover : S ∪ T' = Set.univ := by
    rw [show S ∪ T' = Prod.snd ⁻¹' (A.carrier ∪ B.carrier) from rfl,hc,Set.preimage_univ]
  let f : C(S,X) := ⟨fun z => F (z.val.1,⟨z.val.2,z.property⟩),by fun_prop⟩
  let g : C(T',X) := ⟨fun z => G (z.val.1,⟨z.val.2,z.property⟩),by fun_prop⟩
  obtain ⟨H,hf,hg⟩ := pasteClosed ((CWTopology.closed A).preimage continuous_snd)
    ((CWTopology.closed B).preimage continuous_snd) cover f g
    (fun z i j => (fb z.1 ⟨z.2,i⟩ j).trans (ga z.1 ⟨z.2,j⟩ i).symm)
  have cases' (y : X) : y ∈ A.carrier ∨ y ∈ B.carrier := by
    change y ∈ A.carrier ∪ B.carrier
    rw [hc]
    trivial
  have hF (t : I) (y : X) (ha : y ∈ A.carrier) : H (t,y) = F (t,⟨y,ha⟩) :=
    hf ⟨(t,y),ha⟩
  have hG (t : I) (y : X) (hb : y ∈ B.carrier) : H (t,y) = G (t,⟨y,hb⟩) :=
    hg ⟨(t,y),hb⟩
  refine ⟨⟨H,L,R,hl,hr,al,br,?_,fun t y ha hb => (hF t y ha).trans (fb t _ hb),
    fun t y ha => (hF t y ha).symm ▸ fa t ⟨y,ha⟩,
    fun t y hb => (hG t y hb).symm ▸ gb t ⟨y,hb⟩,?_,?_⟩⟩
  · intro y
    exact (cases' y).elim (fun h => (hF 0 y h).trans (f0 _)) (fun h => (hG 0 y h).trans (g0 _))
  · intro y hy
    rcases cases' y with h|h
    · rw [hF _ y h]
      exact fa _ _
    · rw [hG _ y h]
      exact gl _ hy
  · intro y hy
    rcases cases' y with h|h
    · rw [hF _ y h]
      exact fr _ hy
    · rw [hG _ y h]
      exact gb _ _
end Collar

section Cube
open JointTopology.Homotopy C1_2.Spec C1_4 HPrism.Spec

theorem boundary_closed (k : ℕ) : IsClosed (CubeBoundary k) := by
  have e : CubeBoundary k = ⋃ i : Fin k, {z : UnitCube k | z i = 0 ∨ z i = 1} := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

theorem extend_cube (f : C(UnitCube n,X)) (g : C(↥(CubeBoundary n) × I,X))
    (h : ∀ z : CubeBoundary n, g (z,0) = f z.val) :
    ∃ H : C(UnitCube n × I,X), (∀ z, H (z,0) = f z) ∧
      ∀ (z : CubeBoundary n) t, H (z.val,t) = g (z,t) := by
  let A : Set (faces n) := {z | z.val.2 = 0}
  let B : Set (faces n) := {z | z.val.1 ∈ CubeBoundary n}
  have ha : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have hb : IsClosed B := (boundary_closed n).preimage (by fun_prop)
  have hc : A ∪ B = Set.univ := Set.eq_univ_of_forall fun z => z.property
  let a : C(A,X) := ⟨fun z => f z.val.val.1,by fun_prop⟩
  let b : C(B,X) := ⟨fun z => g (⟨z.val.val.1,z.property⟩,z.val.val.2),by fun_prop⟩
  obtain ⟨k,ka,kb⟩ := pasteClosed ha hb hc a b (by
    intro z i j
    change f z.val.1 = g (⟨z.val.1,j⟩,z.val.2)
    rw [show z.val.2 = 0 from i,h])
  obtain ⟨r,hr⟩ := HPrism.prismRetraction n
  exact ⟨k.comp r,fun z => (congrArg k (hr ⟨(z,0),Or.inl rfl⟩)).trans
    (ka ⟨⟨(z,0),Or.inl rfl⟩,rfl⟩),fun z t =>
      (congrArg k (hr ⟨(z.val,t),Or.inr z.property⟩)).trans
        (kb ⟨⟨(z.val,t),Or.inr z.property⟩,z.property⟩)⟩

/-- Turn a deformation of pairs ending in U into one fixed on the boundary.
The retraction supplies the delay on the collar of the boundary. -/
theorem straighten (H : C(UnitCube n × I,X))
    (hb : ∀ z ∈ CubeBoundary n, ∀ t, H (z,t) ∈ U)
    (he : ∀ z, H (z,1) ∈ U) :
    ∃ K : C(UnitCube n × I,X), (∀ z, K (z,0) = H (z,0)) ∧
      (∀ z ∈ CubeBoundary n, ∀ t, K (z,t) = H (z,0)) ∧ ∀ z, K (z,1) ∈ U := by
  obtain ⟨r,hr⟩ := HPrism.prismRetraction n
  let d (t s : I) : I := ⟨max 0 ((t : ℝ) - s),le_max_left _ _,
    max_le zero_le_one ((sub_le_self _ s.property.1).trans t.property.2)⟩
  have dd (t : I) : d t t = 0 := Subtype.ext (by simp [d])
  have dz (t : I) : d t 0 = t := Subtype.ext (by simp [d,max_eq_right t.property.1])
  let K : C(UnitCube n × I,X) :=
    ⟨fun p => H ((r p).val.1,d p.2 (r p).val.2), by unfold d; fun_prop⟩
  have fixed (z : UnitCube n) (t : I) (h : (z,t) ∈ faces n) :
      K (z,t) = H (z,0) := by
    change H ((r (z,t)).val.1,d t (r (z,t)).val.2) = _
    rw [show r (z,t) = ⟨(z,t),h⟩ from hr ⟨_,h⟩]
    exact congrArg (fun s => H (z,s)) (dd t)
  refine ⟨K,fun z => fixed z 0 (Or.inl rfl),fun z hz t => fixed z t (Or.inr hz),?_⟩
  intro z
  change H ((r (z,1)).val.1,d 1 (r (z,1)).val.2) ∈ U
  rcases (r (z,1)).property with h|h
  · rw [h,dz]
    exact he _
  · exact hb _ h _

/-- Deform the boundary inside U until all faces except the top are constant. -/
theorem prepare_boundary (f : C(UnitCube (n+1),X))
    (hf : ∀ z ∈ CubeBoundary (n+1), f z ∈ U) :
    ∃ (a : U) (g : C(↥(CubeBoundary (n+1)) × I,U)),
      (∀ z : CubeBoundary (n+1), (g (z,0)).val = f z.val) ∧
      ∀ z : CubeBoundary (n+1), splitCube z.val ∈ J n → g (z,1) = a := by
  obtain ⟨r,hr⟩ := HPrism.prismRetraction n
  let q : C(Prism n,U) := ⟨fun p =>
    ⟨f (snoc (r p).val),hf _ (C1_2.snocBoundary _ (Or.inl (r p).property.symm))⟩,
    (f.continuous.comp (C1_2.snocContinuous.comp
      (continuous_subtype_val.comp r.continuous))).subtype_mk _⟩
  let D : C(Prism n × I,U) :=
    ⟨fun p => q (fun i => σ p.2 * p.1.1 i, σ p.2 * p.1.2),by fun_prop⟩
  have d0 (p : Prism n) (hp : p ∈ J n) : (D (p,0)).val = f (snoc p) := by
    have e : D (p,0) = q p := by simp [D]
    rw [e]
    exact congrArg (fun w : faces n => f (snoc w.val)) (hr ⟨p,hp.symm⟩)
  have d1 (p : Prism n) : D (p,1) = q (0,0) := by simp [D]; rfl
  let top : C(UnitCube n,U) :=
    ⟨fun z => ⟨f (snoc (z,1)),hf _ (C1_2.snocBoundary _ (Or.inr rfl))⟩,
      (f.continuous.comp (C1_2.snocContinuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  let side : C(↥(CubeBoundary n) × I,U) := ⟨fun p => D ((p.1.val,1),p.2),by fun_prop⟩
  obtain ⟨G,g0,gs⟩ := extend_cube top side (fun z =>
    Subtype.ext (d0 (z.val,1) (Or.inl z.property)))
  let w : C(↥(CubeBoundary (n+1)) × I,Prism n) := ⟨fun z => splitCube z.1.val,
    split_continuous.comp (continuous_subtype_val.comp continuous_fst)⟩
  let A := w ⁻¹' J n
  let B := w ⁻¹' T n
  have ha : IsClosed A := ((boundary_closed n).preimage w.continuous.fst).union
    (isClosed_eq w.continuous.snd continuous_const)
  have hb : IsClosed B := isClosed_eq w.continuous.snd continuous_const
  have hc : A ∪ B = Set.univ := Set.eq_univ_of_forall fun z => split_boundary _ z.1.property
  let l : C(A,U) := ⟨fun z => D (w z.val,z.val.2),by fun_prop⟩
  let k : C(B,U) := ⟨fun z => G ((w z.val).1,z.val.2),by fun_prop⟩
  obtain ⟨g,gl,gk⟩ := pasteClosed ha hb hc l k (by
    intro z hz h
    have ht : (w z).2 = 1 := h
    have hs : (w z).1 ∈ CubeBoundary n :=
      Or.resolve_right hz (fun e => zero_ne_one (e.symm.trans ht))
    change D (w z,z.2) = G ((w z).1,z.2)
    rw [gs ⟨_,hs⟩]
    exact congrArg (fun s => D (s,z.2)) (Prod.ext rfl ht))
  refine ⟨q (0,0),g,?_,fun z hz => (gl ⟨(z,1),hz⟩).trans (d1 _)⟩
  intro z
  rcases split_boundary _ z.property with hz|hz
  · rw [show g (z,0) = D (splitCube z.val,0) from gl ⟨_,hz⟩,d0 _ hz,join_split]
  · rw [show g (z,0) = G ((splitCube z.val).1,0) from gk ⟨_,hz⟩,g0]
    change f (snoc ((splitCube z.val).1,1)) = _
    rw [← show (splitCube z.val).2 = 1 from hz,Prod.mk.eta,join_split]

/-- A k-connected pair admits disk compression relative to the whole
boundary in dimensions up to and including k. -/
theorem push_cube {k : ℕ} (hc : relativeConnected k U) (hn : n ≤ k)
    (f : C(UnitCube n,X)) (hf : ∀ z ∈ CubeBoundary n, f z ∈ U) :
    ∃ H : C(UnitCube n × I,X), (∀ z, H (z,0) = f z) ∧
      (∀ z ∈ CubeBoundary n, ∀ t, H (z,t) = f z) ∧ ∀ z, H (z,1) ∈ U := by
  cases n with
  | zero =>
    obtain ⟨a,⟨p⟩⟩ := hc.1 (f 0)
    refine ⟨⟨fun z => p z.2,by fun_prop⟩,fun z =>
      p.source.trans (congrArg f (Subsingleton.elim _ _)),?_,fun z => ?_⟩
    · rintro _ ⟨i,_⟩
      exact Fin.elim0 i
    · change p 1 ∈ U
      rw [p.target]
      exact a.property
  | succ n =>
    obtain ⟨a,g,g0,g1⟩ := prepare_boundary f hf
    obtain ⟨G,h0,hs⟩ := extend_cube f
      ⟨fun p => (g p).val,continuous_subtype_val.comp g.continuous⟩ g0
    have hb (z) (hz : z ∈ CubeBoundary (n+1)) (t) : G (z,t) ∈ U :=
      (hs ⟨z,hz⟩ t).symm ▸ (g (⟨z,hz⟩,t)).property
    let F : C(UnitCube (n+1),X) := ⟨fun z => G (z,1),by fun_prop⟩
    let b : relativeCube n U a := ⟨F.comp ⟨snoc,C1_2.snocContinuous⟩,
      fun p hp => (hs ⟨snoc p,C1_2.snocBoundary p (Or.inl hp)⟩ 1).trans
        (congrArg Subtype.val (g1 _ (by dsimp; rw [split_join]; exact hp))),
      fun p hp => hb _ (C1_2.snocBoundary p (Or.inr hp)) 1⟩
    have eq : cls b = constantClass n U a := (hc.2 n hn a).elim _ _
    obtain ⟨L⟩ := Quotient.exact eq
    let Q (v : C(UnitCube (n+1),X)) := ∀ z ∈ CubeBoundary (n+1), v z ∈ U
    let H : f.HomotopyWith F Q := {
      toFun := fun p => G (p.2,p.1)
      continuous_toFun := G.continuous.comp continuous_swap
      map_zero_left := h0
      map_one_left := fun _ => rfl
      prop' := fun t z hz => hb z hz t }
    have hL : ∀ t z, z ∈ CubeBoundary (n+1) → L (t,splitCube z) ∈ U := by
      intro t z hz
      rcases split_boundary _ hz with h|h
      · rw [show L (t,splitCube z) = a.val from (L.prop t).1 _ h]
        exact a.property
      · exact (L.prop t).2 h
    let K : F.HomotopyWith (ContinuousMap.const _ a.val) Q := {
      toFun := fun p => L (p.1,splitCube p.2)
      continuous_toFun := L.continuous.comp
        (continuous_fst.prodMk (split_continuous.comp continuous_snd))
      map_zero_left := fun z => (L.apply_zero (splitCube z)).trans
        (congrArg F (join_split z))
      map_one_left := fun z => L.apply_one (splitCube z)
      prop' := hL }
    let M := H.trans K
    obtain ⟨D,d0,ds,de⟩ := straighten (U := U)
      (⟨fun p => M (p.2,p.1),M.continuous.comp continuous_swap⟩ : C(UnitCube (n+1) × I,X))
      (fun z hz t => M.prop t z hz)
      (fun z => (M.apply_one z).symm ▸ a.property)
    exact ⟨D,fun z => (d0 z).trans (M.apply_zero z),
      fun z hz t => (ds z hz t).trans (M.apply_zero z),de⟩
end Cube

section Grid
variable {Y : Type} [TopologicalSpace Y] {k : ℕ}

/-- The closed face of a point is the smallest closed box containing it. -/
structure Mesh (Y : Type) [TopologicalSpace Y] where
  face : Y → Set Y
  dim : Y → ℕ
  finite : (Set.range face).Finite
  mem : ∀ y, y ∈ face y
  sub : ∀ y z, z ∈ face y → face z ⊆ face y
  chart : ∀ y, ∃ c : C(UnitCube (dim y),Y), Function.Injective c ∧
    Set.range c = face y ∧
    (∀ w ∈ CubeBoundary (dim y), dim (c w) < dim y) ∧
    ∀ w ∉ CubeBoundary (dim y), face (c w) = face y ∧ dim (c w) = dim y

def fast (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * t)
def late (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * t - 1)
@[fun_prop] theorem fast_cont : Continuous fast := by unfold fast; fun_prop
@[fun_prop] theorem late_cont : Continuous late := by unfold late; fun_prop
@[simp] theorem fast_zero : fast 0 = 0 := by norm_num [fast,Set.projIcc]
@[simp] theorem fast_one : fast 1 = 1 := by norm_num [fast,Set.projIcc]
@[simp] theorem late_one : late 1 = 1 := by norm_num [late,Set.projIcc]

theorem fast_end (t : I) (h : 1/2 ≤ (t : ℝ)) : fast t = 1 := by
  apply Subtype.ext
  simp [fast,Set.projIcc,
    min_eq_left (show (1 : ℝ) ≤ 2*t by linarith)]

theorem attach_side (hc : relativeConnected k (overlap U V))
    (f : C(UnitCube n,X)) (hf : ∀ z, f z ∈ U)
    (g : C(↥(CubeBoundary n) × I,X)) (hg : ∀ p, g p ∈ U)
    (g0 : ∀ z : CubeBoundary n, g (z,0) = f z.val)
    (g1 : n ≤ k → ∀ z : CubeBoundary n, g (z,1) ∈ V) :
    ∃ H : C(UnitCube n × I,X), (∀ z, H (z,0) = f z) ∧
      (∀ (z : CubeBoundary n) t, H (z.val,t) = g (z,fast t)) ∧
      (∀ p, H p ∈ U) ∧ (n ≤ k → ∀ z, H (z,1) ∈ V) := by
  let F : C(UnitCube n,U) := ⟨fun z => ⟨f z,hf z⟩,f.continuous.subtype_mk _⟩
  let G : C(↥(CubeBoundary n) × I,U) := ⟨fun p => ⟨g p,hg p⟩,g.continuous.subtype_mk _⟩
  obtain ⟨A,h0,hs⟩ := extend_cube F G (fun z => Subtype.ext (g0 z))
  by_cases hn : n ≤ k
  · let b : C(UnitCube n,U) := ⟨fun z => A (z,1),by fun_prop⟩
    have hb (z) (hz : z ∈ CubeBoundary n) : b z ∈ overlap U V := by
      change A (z,1) ∈ overlap U V
      rw [hs ⟨z,hz⟩]
      exact g1 hn _
    obtain ⟨B,b0,bs,be⟩ := push_cube hc hn b hb
    let L (p : UnitCube n × I) := if (p.2 : ℝ) ≤ 1/2 then A (p.1,fast p.2)
      else B (p.1,late p.2)
    have cont : Continuous L := by
      apply continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
      intro p hp
      rw [fast_end p.2 hp.ge,show late p.2 = 0 by
        apply Subtype.ext
        norm_num [late,Set.projIcc,hp],b0]
      rfl
    refine ⟨⟨fun p => (L p).val,continuous_subtype_val.comp cont⟩,?_,?_,
      fun p => (L p).property,?_⟩
    · intro z
      change (L (z,0)).val = _
      simp [L,h0,F]
    · intro z t
      change (L (z.val,t)).val = _
      unfold L
      dsimp only
      split_ifs with h
      · exact congrArg Subtype.val (hs z (fast t))
      · rw [bs _ z.property,fast_end t (le_of_not_ge h)]
        exact congrArg Subtype.val (hs z 1)
    · intro _ z
      change L (z,1) ∈ overlap U V
      have h : ¬ ((1:I) : ℝ) ≤ 1/2 := by norm_num
      simpa only [L,ite_eq_right h, late_one] using be z
  · refine ⟨⟨fun p => (A (p.1,fast p.2)).val,by fun_prop⟩,?_,
      fun z t => congrArg Subtype.val (hs z _),fun p => (A _).property,fun h => (hn h).elim⟩
    intro z
    change (A (z,fast 0)).val = _
    rw [fast_zero,h0]
    rfl

variable [T2Space Y]

theorem attach_continuous {S : Set Y} (hs : IsClosed S)
    (H : Y × I → X) (hh : ContinuousOn H (S ×ˢ Set.univ))
    (c : C(UnitCube n,Y)) (hi : Function.Injective c)
    (L : C(UnitCube n × I,X))
    (he : ∀ w, c w ∈ S → ∀ t, L (w,t) = H (c w,fast t)) :
    ∃ K : Y × I → X, ContinuousOn K ((S ∪ Set.range c) ×ˢ Set.univ) ∧
      (∀ y ∈ S, ∀ t, K (y,t) = H (y,fast t)) ∧ ∀ w t, K (c w,t) = L (w,t) := by
  let j : UnitCube n × I → Y × I := Prod.map c id
  have emb : Topology.IsEmbedding j :=
    (c.continuous.isClosedEmbedding hi).isEmbedding.prodMap .id
  let D (p : Y × I) := H (p.1,fast p.2)
  let K := Function.extend j L D
  have e (p) : K (j p) = L p := emb.injective.extend_apply _ _ _
  have old (y : Y) (hy : y ∈ S) (t : I) : K (y,t) = H (y,fast t) := by
    by_cases h : (y,t) ∈ Set.range j
    · obtain ⟨⟨w,s⟩,h⟩ := h
      change (c w,s) = (y,t) at h
      cases h
      exact (e (w,t)).trans (he w hy t)
    · exact Function.extend_apply' _ _ _ h
  refine ⟨K,?_,old,fun w t => e (w,t)⟩
  have range : Set.range j = Set.range c ×ˢ (Set.univ : Set I) := by
    ext ⟨y,t⟩
    constructor
    · rintro ⟨⟨w,s⟩,hw⟩
      change (c w,s) = (y,t) at hw
      cases hw
      exact ⟨⟨w,rfl⟩,trivial⟩
    · rintro ⟨⟨w,rfl⟩,_⟩
      exact ⟨(w,t),rfl⟩
  rw [Set.union_prod,← range]
  apply ContinuousOn.union_of_isClosed _ _ (hs.prod isClosed_univ)
    (isCompact_range emb.continuous).isClosed
  · have hd : ContinuousOn D (S ×ˢ Set.univ) := hh.comp
      (show Continuous (fun p : Y × I => (p.1,fast p.2)) by fun_prop).continuousOn
      (fun _ h => ⟨h.1,trivial⟩)
    exact hd.congr fun p hp => old _ hp.1 _
  · rw [← Set.image_univ,emb.isInducing.continuousOn_image_iff,
      show K ∘ j = ⇑L from funext e]
    exact L.continuous.continuousOn

structure Good (M : Mesh Y) (f : C(Y,X)) (U V : Set X) (k : ℕ)
    (y : Y) (p : I → X) : Prop where
  start : p 0 = f y
  keep : Set.MapsTo f (M.face y) U → ∀ t, p t ∈ U
  fixed : Set.MapsTo f (M.face y) V → ∀ t, p t = f y
  finish : M.dim y ≤ k → p 1 ∈ V

variable (M : Mesh Y) (f : C(Y,X))

def Built (U V : Set X) (k : ℕ) (S : Set Y) : Prop :=
  ∃ H : Y × I → X, ContinuousOn H (S ×ˢ Set.univ) ∧
    ∀ y ∈ S, Good M f U V k y (fun t => H (y,t))

theorem attach_face (hc : relativeConnected k (overlap U V))
    (cover : ∀ y, Set.MapsTo f (M.face y) U ∨ Set.MapsTo f (M.face y) V)
    {S : Set Y} (hs : IsClosed S) (down : ∀ y ∈ S, M.face y ⊆ S)
    (built : Built M f U V k S)
    (y : Y) (hy : y ∉ S) (minimal : ∀ z, M.dim z < M.dim y → z ∈ S) :
    IsClosed (S ∪ M.face y) ∧ Built M f U V k (S ∪ M.face y) := by
  obtain ⟨H,hh,good⟩ := built
  obtain ⟨c,hi,hr,hd,ht⟩ := M.chart y
  have inside (w) : c w ∈ M.face y := by rw [← hr]; exact ⟨w,rfl⟩
  have old (w) (hw : w ∈ CubeBoundary (M.dim y)) := minimal _ (hd w hw)
  have bd (w) (hw : c w ∈ S) : w ∈ CubeBoundary (M.dim y) := by
    by_contra h
    exact hy (down _ hw ((ht w h).1.symm ▸ M.mem y))
  rw [← hr]
  refine ⟨hs.union (isCompact_range c.continuous).isClosed,?_⟩
  let g : C(↥(CubeBoundary (M.dim y)) × I,X) :=
    ⟨fun p => H (c p.1.val,p.2),hh.comp_continuous
      (show Continuous (fun p : ↥(CubeBoundary (M.dim y)) × I => (c p.1.val,p.2)) by fun_prop)
      (fun p => ⟨old _ p.1.property,trivial⟩)⟩
  have step : ∃ L : C(UnitCube (M.dim y) × I,X),
      (∀ w, c w ∈ S → ∀ t, L (w,t) = H (c w,fast t)) ∧
      ∀ w, c w ∉ S → Good M f U V k (c w) (fun t => L (w,t)) := by
    by_cases hv : Set.MapsTo f (M.face y) V
    · refine ⟨⟨fun p => f (c p.1),by fun_prop⟩,?_,?_⟩
      · intro w hw t
        exact ((good _ hw).fixed (hv.mono_left (M.sub y _ (inside w))) _).symm
      · intro w _
        exact ⟨rfl,fun h _ => h (M.mem _),fun _ _ => rfl,fun _ => hv (inside w)⟩
    have hu := (cover y).resolve_right hv
    obtain ⟨L,h0,hb,hU,hV⟩ := attach_side hc (f.comp c) (fun w => hu (inside w)) g
      (fun p => (good _ (old _ p.1.property)).keep
        (hu.mono_left (M.sub y _ (inside p.1.val))) p.2)
      (fun z => (good _ (old _ z.property)).start)
      (fun hn z => (good _ (old _ z.property)).finish ((hd _ z.property).le.trans hn))
    refine ⟨L,fun w hw t => hb ⟨w,bd w hw⟩ t,?_⟩
    intro w hw
    obtain ⟨e,d⟩ := ht w (fun h => hw (old _ h))
    exact ⟨h0 w,fun _ t => hU (w,t),fun h => (hv (e ▸ h)).elim,
      fun h => hV (d ▸ h) w⟩
  obtain ⟨L,he,hL⟩ := step
  obtain ⟨K,hk,ko,kn⟩ := attach_continuous hs H hh c hi L he
  refine ⟨K,hk,?_⟩
  intro z hz
  by_cases h : z ∈ S
  · have a := good z h
    simp only [ko z h]
    exact ⟨by simpa using a.start,fun m t => a.keep m _,fun m t => a.fixed m _,
      fun m => by simpa using a.finish m⟩
  · obtain ⟨w,rfl⟩ := hz.resolve_left h
    simp only [kn]
    exact hL w h

theorem deform_side (hc : relativeConnected k (overlap U V))
    (cover : ∀ y, Set.MapsTo f (M.face y) U ∨ Set.MapsTo f (M.face y) V) :
    ∃ H : C(Y × I,X), ∀ y, Good M f U V k y (fun t => H (y,t)) := by
  classical
  suffices Built M f U V k Set.univ by
    obtain ⟨H,h,g⟩ := this
    rw [Set.univ_prod_univ,continuousOn_univ] at h
    exact ⟨⟨H,h⟩,fun y => g y trivial⟩
  have all (m : ℕ) (S : Set Y) (hs : IsClosed S) (down : ∀ y ∈ S, M.face y ⊆ S)
      (built : Built M f U V k S) (hm : (M.face '' Sᶜ).ncard ≤ m) :
      Built M f U V k Set.univ := by
    induction m using Nat.strong_induction_on generalizing S with
    | h m ih =>
      by_cases e : S = Set.univ
      · rwa [← e]
      have ex : ∃ d, ∃ y ∉ S, M.dim y = d := by
        obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr e
        exact ⟨_,y,hy,rfl⟩
      obtain ⟨y,hy,ey⟩ := Nat.find_spec ex
      have minimal (z) (hz : M.dim z < M.dim y) : z ∈ S := by
        by_contra h
        exact Nat.find_min ex (ey ▸ hz : M.dim z < Nat.find ex) ⟨z,h,rfl⟩
      obtain ⟨cl,bu⟩ := attach_face M f hc cover hs down built y hy minimal
      have strict : M.face '' (S ∪ M.face y)ᶜ ⊂ M.face '' Sᶜ := by
        refine ⟨Set.image_mono (Set.compl_subset_compl.mpr Set.subset_union_left),?_⟩
        intro h
        obtain ⟨z,hz,he⟩ := h (show M.face y ∈ M.face '' Sᶜ from ⟨y,hy,rfl⟩)
        exact hz (Or.inr (he ▸ M.mem z : z ∈ M.face y))
      have lt := Set.ncard_lt_ncard strict (M.finite.subset (Set.image_subset_range _ _))
      refine ih _ (lt.trans_le hm) _ cl ?_ bu le_rfl
      rintro z (h|h)
      · exact Set.Subset.trans (down _ h) Set.subset_union_left
      · exact Set.Subset.trans (M.sub y z h) Set.subset_union_right
  apply all _ ∅ isClosed_empty (fun _ h => h.elim) _ le_rfl
  exact ⟨fun p => f p.1, (f.continuous.comp continuous_fst).continuousOn,fun _ h => h.elim⟩

def CarrierPreserving (M : Mesh Y) (f : C(Y,X)) (U V : Set X) (g : C(Y,X)) : Prop :=
  ∀ y, (Set.MapsTo f (M.face y) U → g y ∈ U) ∧
    (Set.MapsTo f (M.face y) V → g y ∈ V) ∧
    (Set.MapsTo f (M.face y) U → Set.MapsTo f (M.face y) V → g y = f y)

theorem push_skeleta {a b : ℕ} (ha : relativeConnected a (overlap U V))
    (hb : relativeConnected b (overlap V U))
    (cover : ∀ y, Set.MapsTo f (M.face y) U ∨ Set.MapsTo f (M.face y) V) :
    ∃ g : C(Y,X), f.HomotopicWith g (CarrierPreserving M f U V) ∧
      (∀ y, M.dim y ≤ a → g y ∈ V) ∧ (∀ y, M.dim y ≤ b → g y ∈ U) := by
  obtain ⟨H,h⟩ := deform_side M f ha cover
  let l : C(Y,X) := ⟨fun y => H (y,1),by fun_prop⟩
  have lu (y) (hu : Set.MapsTo f (M.face y) U) : Set.MapsTo l (M.face y) U :=
    fun z hz => (h z).keep (hu.mono_left (M.sub _ _ hz)) 1
  have lv (y) (hv : Set.MapsTo f (M.face y) V) : Set.MapsTo l (M.face y) V := by
    intro z hz
    change H (z,1) ∈ V
    rw [show H (z,1) = f z from (h z).fixed (hv.mono_left (M.sub _ _ hz)) 1]
    exact hv hz
  obtain ⟨K,k'⟩ := deform_side M l hb (fun y => (cover y).symm.imp (lv y) (lu y))
  let g : C(Y,X) := ⟨fun y => K (y,1),by fun_prop⟩
  let A : f.HomotopyWith l (CarrierPreserving M f U V) := {
    toFun := fun p => H (p.2,p.1)
    continuous_toFun := H.continuous.comp continuous_swap
    map_zero_left := fun y => (h y).start
    map_one_left := fun _ => rfl
    prop' := fun t y => ⟨fun hu => (h y).keep hu t,
      fun hv => ((h y).fixed hv t).symm ▸ hv (M.mem y),fun _ hv => (h y).fixed hv t⟩ }
  let B : l.HomotopyWith g (CarrierPreserving M f U V) := {
    toFun := fun p => K (p.2,p.1)
    continuous_toFun := K.continuous.comp continuous_swap
    map_zero_left := fun y => (k' y).start
    map_one_left := fun _ => rfl
    prop' := fun t y => ⟨fun hu => ((k' y).fixed (lu y hu) t).symm ▸ lu y hu (M.mem y),
      fun hv => (k' y).keep (lv y hv) t,
      fun hu hv => ((k' y).fixed (lu y hu) t).trans ((h y).fixed hv 1)⟩ }
  refine ⟨g,⟨A.trans B⟩,?_,fun y hy => (k' y).finish hy⟩
  intro y hy
  rcases cover y with hu|hv
  · exact ((k' y).fixed (lu y hu) 1).symm ▸ (h y).finish hy
  · exact (k' y).keep (lv y hv) 1
end Grid

section Division
open Set.Icc
structure Division where
  Index : Type
  finite : Finite Index
  arc : Index → C(I,I)
  mono : ∀ i, StrictMono (arc i)
  apart : ∀ i j, i ≠ j → arc i 1 ≤ arc j 0 ∨ arc j 1 ≤ arc i 0
  cover : ∀ y, ∃ i t, arc i t = y

attribute [instance] Division.finite

theorem divide (ε : ℝ) (he : 0 < ε) :
    ∃ D : Division, ∀ i t s, dist (D.arc i t) (D.arc i s) < ε := by
  obtain ⟨r,r0,hr,⟨N,r1⟩,small⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : I => Metric.ball x (ε/2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos he)⟩)
  let J' := {i : Fin N // r i < r (i.val+1)}
  let a (i : J') : C(I,I) := ⟨convexComb (r i.val) (r (i.val.val+1)),continuous_convexComb _ _⟩
  have lo (i : J') : a i 0 = r i.val := convexComb_zero _ _
  have hi (i : J') : a i 1 = r (i.val.val+1) := convexComb_one _ _
  have inc (i : J') : StrictMono (a i) := by
    intro s t h
    have h' : (r i.val : ℝ) < r (i.val.val+1) := i.property
    change (convexComb _ _ s : ℝ) < (convexComb _ _ t : ℝ)
    rw [coe_convexComb,coe_convexComb]
    nlinarith [mul_pos (sub_pos.mpr h') (sub_pos.mpr (show (s : ℝ) < t from h))]
  have mem (i : J') (t : I) : a i t ∈ Set.Icc (r i.val) (r (i.val.val+1)) :=
    ⟨le_convexComb i.property.le t,convexComb_le i.property.le t⟩
  have apart (i j : J') (h : i ≠ j) : a i 1 ≤ a j 0 ∨ a j 1 ≤ a i 0 := by
    rw [lo,lo,hi,hi]
    have ne : i.val.val ≠ j.val.val := fun e => h (Subtype.ext (Fin.ext e))
    exact (lt_or_gt_of_ne ne).imp (fun l => hr l) (fun l => hr l)
  have cover (y : I) : ∃ i t, a i t = y := by
    suffices ∃ j : ℕ, j < N ∧ r j < r (j+1) ∧ r j ≤ y ∧ y ≤ r (j+1) by
      obtain ⟨j,hj,h,l,u⟩ := this
      let i : J' := ⟨⟨j,hj⟩,h⟩
      have hmem : y ∈ Set.Icc (a i 0) (a i 1) := by rw [lo,hi]; exact ⟨l,u⟩
      obtain ⟨t,_,e⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
        (a i).continuous.continuousOn hmem
      exact ⟨i,t,e⟩
    classical
    let P' (m : ℕ) := 0 < r m ∧ y ≤ r m
    have ex : ∃ m, P' m := ⟨N,by unfold P'; rw [r1 N le_rfl]; exact ⟨zero_lt_one,y.property.2⟩⟩
    have h : 0 < r (Nat.find ex) ∧ y ≤ r (Nat.find ex) := Nat.find_spec ex
    have le := Nat.find_min' ex (m := N) (by unfold P'; rw [r1 N le_rfl]; exact ⟨zero_lt_one,y.property.2⟩)
    cases e : Nat.find ex with
    | zero => rw [e,r0] at h; exact (lt_irrefl _ h.1).elim
    | succ j =>
      have l : ¬ P' j := Nat.find_min ex (by omega)
      rw [e] at h
      by_cases hj : 0 < r j
      · have b := lt_of_not_ge (fun q => l ⟨hj,q⟩)
        exact ⟨j,by omega,b.trans_le h.2,b.le,h.2⟩
      · have b := le_of_not_gt hj
        exact ⟨j,by omega,b.trans_lt h.1,b.trans y.property.1,h.2⟩
  refine ⟨⟨J',inferInstance,a,inc,apart,cover⟩,?_⟩
  intro i t s
  obtain ⟨x,hx⟩ := small i.val.val
  exact lt_of_le_of_lt (dist_triangle_right (a i t) (a i s) x)
    (by have ht := Metric.mem_ball.mp (hx (mem i t))
        have hs := Metric.mem_ball.mp (hx (mem i s))
        linarith)

namespace Division
variable (D : Division)

def Active (y : I) := ∃ i, D.arc i 0 < y ∧ y < D.arc i 1
open scoped Classical in
def rank (y : I) : ℕ := if D.Active y then 1 else 0

def block (y : I) : Set I :=
  {z | z = y ∨ ∃ i, (D.arc i 0 < y ∧ y < D.arc i 1) ∧ z ∈ Set.range (D.arc i)}

theorem same {i j : D.Index} {y : I} (h : D.arc i 0 < y ∧ y < D.arc i 1)
    (k : y ∈ Set.range (D.arc j)) : i = j := by
  obtain ⟨s,rfl⟩ := k
  by_contra ne
  rcases D.apart i j ne with l|l
  · exact h.2.not_ge (l.trans ((D.mono j).monotone (show 0 ≤ s from s.property.1)))
  · exact h.1.not_ge (((D.mono j).monotone (show s ≤ 1 from s.property.2)).trans l)

theorem interior {i : D.Index} {s : I} (h : s ≠ 0) (k : s ≠ 1) :
    D.arc i 0 < D.arc i s ∧ D.arc i s < D.arc i 1 :=
  ⟨D.mono i (lt_of_le_of_ne s.property.1 h.symm),D.mono i (lt_of_le_of_ne s.property.2 k)⟩

theorem inactive (i : D.Index) (t : I) (ht : t = 0 ∨ t = 1) :
    ¬ D.Active (D.arc i t) := by
  rintro ⟨j,hj⟩
  obtain rfl := D.same hj (show D.arc i t ∈ Set.range (D.arc i) from ⟨t,rfl⟩)
  rcases ht with rfl|rfl
  · exact (lt_irrefl _ hj.1)
  · exact (lt_irrefl _ hj.2)

theorem end_inactive (y : I) (hy : y = 0 ∨ y = 1) : ¬ D.Active y := by
  rintro ⟨i,h⟩
  rcases hy with rfl|rfl
  · exact h.1.not_ge (D.arc i 0).property.1
  · exact h.2.not_ge (D.arc i 1).property.2

theorem mem (y) : y ∈ D.block y := Or.inl rfl
theorem sub_arc (i : D.Index) (s : I) : D.block (D.arc i s) ⊆ Set.range (D.arc i) := by
  rintro z (rfl|⟨j,hj,hz⟩)
  · exact ⟨s,rfl⟩
  · rwa [← D.same hj (show D.arc i s ∈ Set.range (D.arc i) from ⟨s,rfl⟩)]

theorem full {i : D.Index} {y} (h : D.arc i 0 < y ∧ y < D.arc i 1) :
    D.block y = Set.range (D.arc i) := by
  obtain ⟨j,s,rfl⟩ := D.cover y
  obtain rfl := D.same h (show D.arc j s ∈ Set.range (D.arc j) from ⟨s,rfl⟩)
  exact Set.Subset.antisymm (D.sub_arc _ _) (fun _ hz => Or.inr ⟨_,h,hz⟩)

theorem point {y} (h : ¬ D.Active y) : D.block y = {y} := by
  ext z
  exact ⟨fun e => e.elim id (fun ⟨i,hi,_⟩ => (h ⟨i,hi⟩).elim),Or.inl⟩

theorem sub (y z) (h : z ∈ D.block y) : D.block z ⊆ D.block y := by
  rcases h with rfl|⟨i,hi,s,rfl⟩
  · exact Set.Subset.rfl
  · rw [D.full hi]
    exact D.sub_arc i s

theorem finite_blocks : (Set.range D.block).Finite := by
  let S := Set.range fun i => Set.range (D.arc i)
  let L := Set.range fun i => ({D.arc i 0} : Set I)
  let R := Set.range fun i => ({D.arc i 1} : Set I)
  have fin : (S ∪ L ∪ R).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  apply fin.subset
  rintro _ ⟨y,rfl⟩
  by_cases h : D.Active y
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (Or.inl ⟨i,(D.full hi).symm⟩)
  rw [D.point h]
  obtain ⟨i,s,rfl⟩ := D.cover y
  by_cases e : s = 0
  · subst s; exact Or.inl (Or.inr ⟨i,rfl⟩)
  have : s = 1 := Classical.byContradiction fun k => h ⟨i,D.interior e k⟩
  subst s
  exact Or.inr ⟨i,rfl⟩

theorem convex {y s t : I} (hs : s ∈ D.block y) (ht : t ∈ D.block y) (u : I) :
    convexComb s t u ∈ D.block y := by
  by_cases h : D.Active y
  · obtain ⟨i,hi⟩ := h
    rw [D.full hi] at hs ht ⊢
    obtain ⟨p,rfl⟩ := hs
    obtain ⟨q,rfl⟩ := ht
    have range : Set.Icc (D.arc i 0) (D.arc i 1) ⊆ Set.range (D.arc i) :=
      (intermediate_value_Icc zero_le_one (D.arc i).continuous.continuousOn).trans
        (Set.image_subset_range _ _)
    apply range
    rcases le_total (D.arc i p) (D.arc i q) with e|e
    · exact ⟨((D.mono i).monotone p.property.1).trans (le_convexComb e u),
        (convexComb_le e u).trans ((D.mono i).monotone q.property.2)⟩
    · rw [← convexComb_symm]
      exact ⟨((D.mono i).monotone q.property.1).trans (le_convexComb e _),
        (convexComb_le e _).trans ((D.mono i).monotone p.property.2)⟩
  · rw [D.point h] at hs ht ⊢
    rw [Set.mem_singleton_iff.mp hs,Set.mem_singleton_iff.mp ht,convexComb_eq]
    exact rfl

theorem move (r : C(I,I)) (h0 : r 0 = 0) (h1 : r 1 = 1) :
    ∃ g : C(I,I), (∀ i t, g (D.arc i t) = D.arc i (r t)) ∧ ∀ y, g y ∈ D.block y := by
  let p (z : D.Index × I) := D.arc z.1 z.2
  let q (z : D.Index × I) := D.arc z.1 (r z.2)
  let : TopologicalSpace D.Index := ⊥
  let : DiscreteTopology D.Index := ⟨rfl⟩
  have cp : Continuous p :=
    (continuous_of_discreteTopology (f := D.arc)).comp continuous_fst |>.eval continuous_snd
  have cq : Continuous q := cp.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd))
  have sur : Function.Surjective p := by
    intro y
    obtain ⟨i,t,h⟩ := D.cover y
    exact ⟨(i,t),h⟩
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  have compat (i j : D.Index) (t u : I) (e : D.arc i t = D.arc j u) :
      D.arc i (r t) = D.arc j (r u) := by
    by_cases h : i = j
    · subst j
      rw [(D.mono i).injective e]
    have fix (i j : D.Index) (t u : I) (e : D.arc i t = D.arc j u) (ne : i ≠ j) :
        r t = t := by
      by_cases a : t = 0
      · rwa [a]
      by_cases b : t = 1
      · rwa [b]
      exact (ne (D.same (D.interior a b) ⟨u,e.symm⟩)).elim
    rw [fix i j t u e h,fix j i u t e.symm (Ne.symm h),e]
  have val (i t) : q (s (D.arc i t)) = D.arc i (r t) :=
    compat _ _ _ _ (hs (D.arc i t))
  have c : Continuous (q ∘ s) :=
    (cp.isClosedMap.isQuotientMap cp sur).continuous_iff.mpr
      (by rw [show (q ∘ s) ∘ p = q from funext fun z => val z.1 z.2]; exact cq)
  refine ⟨⟨_,c⟩,val,?_⟩
  intro y
  obtain ⟨i,t,rfl⟩ := D.cover y
  change q (s _) ∈ _
  rw [val]
  by_cases a : t = 0
  · rw [a,h0]; exact D.mem _
  by_cases b : t = 1
  · rw [b,h1]; exact D.mem _
  exact Or.inr ⟨i,D.interior a b,⟨_,rfl⟩⟩

def strip (a : ℝ) : Set I :=
  ⋃ i, D.arc i '' {t : I | a ≤ 5*(t:ℝ) ∧ 5*(t:ℝ) ≤ a+1}

theorem strip_closed (a : ℝ) : IsClosed (D.strip a) := by
  apply isClosed_iUnion_of_finite
  intro i
  have h : Continuous (fun t : I => 5*(t:ℝ)) := by fun_prop
  exact (D.arc i).continuous.isClosedMap _
    ((isClosed_le (continuous_const (y := a)) h).inter (isClosed_le h (continuous_const (y := a+1))))

theorem strips : Disjoint (D.strip 1) (D.strip 3) := by
  apply Set.disjoint_left.mpr
  intro y h k
  obtain ⟨i,t,⟨ht,ht'⟩,rfl⟩ := Set.mem_iUnion.mp h
  obtain ⟨j,s,⟨hs,hs'⟩,e⟩ := Set.mem_iUnion.mp k
  have e0 : t ≠ 0 := by intro a; rw [a] at ht; norm_num at ht
  have e1 : t ≠ 1 := by intro a; rw [a] at ht'; norm_num at ht'
  obtain rfl := D.same (D.interior e0 e1) (show D.arc i t ∈ Set.range (D.arc j) from ⟨_,e⟩)
  obtain rfl := (D.mono i).injective e
  linarith

theorem squeeze (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 3) :
    ∃ g : C(I,I), (∀ y, g y ∈ D.block y) ∧ ∀ y, D.Active (g y) → y ∈ D.strip a := by
  let r : C(I,I) := ⟨fun t => Set.projIcc 0 1 zero_le_one (5*t-a),by fun_prop⟩
  have lo (t : I) (h : 5*(t:ℝ) ≤ a) : r t = 0 := by
    apply Subtype.ext
    simp [r,Set.projIcc,min_eq_right (show 5*(t:ℝ)-a ≤ 1 by linarith),
      max_eq_left (sub_nonpos.mpr h)]
  have hi (t : I) (h : a+1 ≤ 5*(t:ℝ)) : r t = 1 := by
    apply Subtype.ext
    simp [r,Set.projIcc,min_eq_left (show 1 ≤ 5*(t:ℝ)-a by linarith)]
  obtain ⟨g,eq,hg⟩ := D.move r (lo 0 (by simp;linarith)) (hi 1 (by simp;linarith))
  refine ⟨g,hg,?_⟩
  intro y hy
  obtain ⟨i,t,rfl⟩ := D.cover y
  rw [eq] at hy
  exact Set.mem_iUnion.mpr ⟨i,t,
    ⟨le_of_not_ge fun h => D.inactive i _ (Or.inl (lo t h)) hy,
      le_of_not_ge fun h => D.inactive i _ (Or.inr (hi t h)) hy⟩,rfl⟩
end Division
end Division

namespace Division
open scoped Classical
variable (D : Division) {Y : Type} [TopologicalSpace Y] {d : ℕ} (e : Y ≃ₜ UnitCube d)

def moving (y : Y) := Finset.univ.filter fun i => D.Active (e y i)
def box (y : Y) : Set Y := {z | ∀ i, e z i ∈ D.block (e y i)}

theorem moving_iff (y : Y) (i) : i ∈ D.moving e y ↔ D.Active (e y i) := by
  simp [moving]

theorem move_subset {y z : Y} (hz : z ∈ D.box e y) : D.moving e z ⊆ D.moving e y := by
  intro i hi
  rw [moving_iff] at hi ⊢
  by_contra h
  have a := hz i
  rw [D.point h,Set.mem_singleton_iff] at a
  exact h (a ▸ hi)

theorem boxes_finite : (Set.range (D.box e)).Finite := by
  let S := Set.range D.block
  let : Finite S := D.finite_blocks
  let G (u : Fin d → S) : Set Y := {z | ∀ i, e z i ∈ (u i).val}
  exact (Set.finite_range G).subset (by
    rintro _ ⟨y,rfl⟩
    exact ⟨fun i => ⟨D.block (e y i),⟨_,rfl⟩⟩,rfl⟩)

theorem cube_chart (y : Y) :
    ∃ c : C(UnitCube (D.moving e y).card,Y), Function.Injective c ∧
      Set.range c = D.box e y ∧
      (∀ w ∈ CubeBoundary (D.moving e y).card,
        (D.moving e (c w)).card < (D.moving e y).card) ∧
      ∀ w ∉ CubeBoundary (D.moving e y).card,
        D.box e (c w) = D.box e y ∧ (D.moving e (c w)).card = (D.moving e y).card := by
  let L := D.moving e y
  let r := L.equivFin
  have active (i : L) : ∃ j, D.arc j 0 < e y i.val ∧ e y i.val < D.arc j 1 :=
    (D.moving_iff e y i.val).mp i.property
  choose a ha using active
  let g (i : Fin d) (w : UnitCube L.card) : I :=
    if h : i ∈ L then D.arc (a ⟨i,h⟩) (w (r ⟨i,h⟩)) else e y i
  have cg (i) : Continuous (g i) := by
    unfold g
    by_cases h : i ∈ L <;> simp only [h, ↓reduceDIte] <;> fun_prop
  let c : C(UnitCube L.card,Y) := ⟨fun w => e.symm (fun i => g i w),
    e.symm.continuous.comp (continuous_pi cg)⟩
  have val (w) (i) : e (c w) i = g i w := congrFun (e.apply_symm_apply _) i
  have onL (w) (i : L) : e (c w) i.val = D.arc (a i) (w (r i)) := by
    rw [val]; exact dite_eq_left i.property
  have off (w) (i) (h : i ∉ L) : e (c w) i = e y i := by
    rw [val]; exact dite_eq_right h
  have inside (w) : c w ∈ D.box e y := by
    intro i
    by_cases h : i ∈ L
    · let j : L := ⟨i,h⟩
      change e (c w) j.val ∈ D.block (e y j.val)
      rw [onL,D.full (ha j)]
      exact ⟨_,rfl⟩
    · rw [off _ _ h]
      exact D.mem _
  refine ⟨c,?_,?_,?_,?_⟩
  · intro w v h
    funext j
    obtain ⟨i,rfl⟩ := r.surjective j
    apply (D.mono (a i)).injective
    rw [← onL,← onL,h]
  · refine Set.Subset.antisymm (Set.range_subset_iff.mpr inside) ?_
    intro z hz
    have ex (i : L) : ∃ t, D.arc (a i) t = e z i.val := by
      have b := hz i.val
      rwa [D.full (ha i)] at b
    choose t ht using ex
    refine ⟨fun j => t (r.symm j),e.injective ?_⟩
    funext i
    by_cases h : i ∈ L
    · let j : L := ⟨i,h⟩
      change e (c _) j.val = e z j.val
      rw [onL,r.symm_apply_apply,ht]
    · rw [off _ _ h]
      have b := hz i
      rw [D.point (mt (D.moving_iff e y i).mpr h),Set.mem_singleton_iff] at b
      exact b.symm
  · rintro w ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := r.surjective j
    apply Finset.card_lt_card
    refine ⟨D.move_subset e (inside _),fun h => ?_⟩
    have b := (D.moving_iff e _ _).mp (h i.property)
    rw [onL] at b
    exact D.inactive _ _ hj b
  · intro w hw
    have act (i : L) : D.arc (a i) 0 < e (c w) i.val ∧ e (c w) i.val < D.arc (a i) 1 := by
      rw [onL]
      exact D.interior (fun h => hw ⟨_,Or.inl h⟩) (fun h => hw ⟨_,Or.inr h⟩)
    have blocks (i) : D.block (e (c w) i) = D.block (e y i) := by
      by_cases h : i ∈ L
      · exact (D.full (act ⟨i,h⟩)).trans (D.full (ha ⟨i,h⟩)).symm
      · rw [off _ _ h]
    refine ⟨by simp only [box,blocks],congrArg Finset.card (Finset.Subset.antisymm
      (D.move_subset e (inside _)) ?_)⟩
    intro i hi
    exact (D.moving_iff e _ _).mpr ⟨_,act ⟨i,hi⟩⟩

def mesh : Mesh Y where
  face := D.box e
  dim y := (D.moving e y).card
  finite := D.boxes_finite e
  mem _ _ := D.mem _
  sub _ _ h _ k i := D.sub _ _ (h i) (k i)
  chart := D.cube_chart e

end Division

section Prism
open JointTopology.Homotopy C1_2.Spec C1_4
variable {m a b : ℕ}

structure Coordinates (P : Type) [TopologicalSpace P] (E : Set P) (n m : ℕ) where
  e : (P × UnitCube n) ≃ₜ UnitCube m
  edge : ∀ D : Division, ∀ y z, z ∈ D.box e y →
    (y.2 ∈ CubeBoundary n → z.2 ∈ CubeBoundary n) ∧ (y.1 ∈ E → z.1 ∈ E)

theorem Division.ends (D : Division) {s t : I} (h : t ∈ D.block s)
    (hs : s = 0 ∨ s = 1) : t = s := by
  rw [D.point (D.end_inactive s hs)] at h
  exact h

def plain (n : ℕ) : Coordinates Unit ∅ n n where
  e := { toFun := Prod.snd
         invFun := fun z => ((),z)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
  edge D y z h := by
    refine ⟨?_,fun he => he.elim⟩
    rintro ⟨i,hi⟩
    have eq : z.2 i = y.2 i := D.ends (h i) hi
    exact ⟨i,eq.symm ▸ hi⟩

def parametrized (n : ℕ) : Coordinates I {0,1} n (n+1) where
  e := { toFun := fun z => snoc z.swap
         invFun := fun z => (splitCube z).swap
         left_inv := fun z => by simp [split_join,Prod.swap_swap]
         right_inv := fun z => by simp [Prod.swap_swap,join_split]
         continuous_toFun := C1_2.snocContinuous.comp continuous_swap
         continuous_invFun := continuous_swap.comp split_continuous }
  edge D y z h := by
    change ∀ i, snoc z.swap i ∈ D.block (snoc y.swap i) at h
    constructor
    · rintro ⟨i,hi⟩
      have a := h i.castSucc
      simp only [snoc,Fin.snoc_castSucc,Prod.fst_swap] at a
      exact ⟨i,(D.ends a hi).symm ▸ hi⟩
    · intro hy
      have a := h (Fin.last n)
      simp only [snoc,Fin.snoc_last,Prod.snd_swap] at a
      exact (D.ends a hy).symm ▸ hy

namespace Coordinates
variable (C₀ : Coordinates P E n m)

abbrev Domain (P : Type) (n : ℕ) := P × UnitCube n × I

def basePt (z : Domain P n) : P × UnitCube n := (z.1,z.2.1)
@[fun_prop] theorem basePt_cont : Continuous (basePt (P := P) (n := n)) := by
  unfold basePt; fun_prop

def full : Domain P n ≃ₜ UnitCube (m+1) where
  toFun z := snoc (C₀.e (basePt z),z.2.2)
  invFun w := ((C₀.e.symm (splitCube w).1).1,(C₀.e.symm (splitCube w).1).2,(splitCube w).2)
  left_inv z := by simp [split_join,basePt]
  right_inv w := by simp only [basePt,Prod.mk.eta,Homeomorph.apply_symm_apply,join_split]
  continuous_toFun := C1_2.snocContinuous.comp (by fun_prop)
  continuous_invFun := by have := split_continuous (n := m); fun_prop

@[simp] theorem full_cast (z : Domain P n) (i : Fin m) :
    C₀.full z i.castSucc = C₀.e (basePt z) i := by simp [full,snoc]
@[simp] theorem full_last (z : Domain P n) :
    C₀.full z (Fin.last m) = z.2.2 := by simp [full,snoc]

theorem box_iff (D : Division) (z w : Domain P n) :
    w ∈ D.box C₀.full z ↔ basePt w ∈ D.box C₀.e (basePt z) ∧ w.2.2 ∈ D.block z.2.2 := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc,by simpa using h (Fin.last m)⟩
  · intro h i
    induction i using Fin.lastCases with
    | last => simpa using h.2
    | cast i => simpa using h.1 i

theorem face_rules (D : Division) {z w : Domain P n} (h : w ∈ D.box C₀.full z) :
    (z.2 ∈ J n → w.2 ∈ J n) ∧ (z.2 ∈ T n → w.2 ∈ T n) ∧ (z.1 ∈ E → w.1 ∈ E) := by
  obtain ⟨h1,h2⟩ := (C₀.box_iff D z w).mp h
  obtain ⟨he,hp⟩ := C₀.edge D _ _ h1
  exact ⟨fun hj => Or.imp he (fun e => (D.ends h2 (Or.inl e)).trans e) hj,
    fun ht => (D.ends h2 (Or.inr ht)).trans ht,hp⟩

theorem dimension (D : Division) (z : Domain P n) :
    (D.mesh C₀.full).dim z ≤ (D.moving C₀.e (basePt z)).card + 1 := by
  classical
  let L := D.moving C₀.e (basePt z)
  have sub : D.moving C₀.full z ⊆ insert (Fin.last m) (L.image Fin.castSucc) := by
    intro i hi
    rw [Division.moving_iff] at hi
    induction i using Fin.lastCases with
    | last => exact Finset.mem_insert_self _ _
    | cast i =>
      rw [full_cast] at hi
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,(D.moving_iff _ _ _).mpr hi,rfl⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))

theorem preserves {F G : Family P n X} (D : Division) (hf : respects x E F)
    (hg : CarrierPreserving (D.mesh C₀.full) F U V G) : respects x E G := by
  refine ⟨?_,?_,?_⟩
  · intro p z hz
    have eq (w) (hw : w ∈ D.box C₀.full (p,z)) : F w = x.val.val :=
      hf.1 _ _ ((C₀.face_rules D hw).1 hz)
    exact ((hg (p,z)).2.2 (fun w hw => (eq w hw).symm ▸ x.val.property)
      (fun w hw => (eq w hw).symm ▸ x.property)).trans (hf.1 p z hz)
  · intro p z hz
    exact (hg (p,z)).2.1 (fun w hw => hf.2.1 _ _ ((C₀.face_rules D hw).2.1 hz))
  · intro p hp z
    exact (hg (p,z)).1 (fun w hw => hf.2.2 _ ((C₀.face_rules D hw).2.2 hp) _)

variable (R : Collar U V)
def applyAt (R : Collar U V) (s : I) (F : Family P n X) : Family P n X :=
  ⟨fun z => R.H (s,F z),by fun_prop⟩

theorem respects_at {F : Family P n X} (s : I) (h : respects x E F) :
    respects x E (applyAt R s F) := by
  refine ⟨?_,fun p z hz => R.preservesRight _ _ (h.2.1 p z hz),
    fun p hp z => R.preservesLeft _ _ (h.2.2 p hp z)⟩
  intro p z hz
  change R.H (s,F (p,z)) = _
  rw [h.1 p z hz,R.fixed _ _ x.val.property x.property]

theorem collar_hom {F : Family P n X} (h : respects x E F) :
    F.HomotopicWith (applyAt R 1 F) (respects x E) :=
  ⟨{ toFun := fun p => R.H (p.1,F p.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun z => R.start _
     map_one_left := fun _ => rfl
     prop' := fun t => respects_at R t h }⟩

include C₀ in
theorem fine_mesh (hc : U ∪ V = Set.univ) (F : Family P n X) :
    ∃ D : Division, ∀ y,
      Set.MapsTo (applyAt R 1 F) (D.box C₀.full y) U ∨
      Set.MapsTo (applyAt R 1 F) (D.box C₀.full y) V := by
  let g := F ∘ C₀.full.symm
  have cg : Continuous g := F.continuous.comp C₀.full.symm.continuous
  let S : Bool → Set (UnitCube (m+1)) := fun i => if i then g ⁻¹' R.left else g ⁻¹' R.right
  have op (i) : IsOpen (S i) := by
    cases i
    · exact R.rightOpen.preimage cg
    · exact R.leftOpen.preimage cg
  have cov : Set.univ ⊆ ⋃ i, S i := by
    intro w _
    have h : g w ∈ U ∪ V := by rw [hc]; trivial
    exact Set.mem_iUnion.mpr (h.elim (fun a => ⟨true,R.containsLeft a⟩)
      (fun b => ⟨false,R.containsRight b⟩))
  obtain ⟨δ,pos,hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cov
  obtain ⟨D,hd⟩ := divide δ pos
  refine ⟨D,fun y => ?_⟩
  obtain ⟨i,hi⟩ := hδ (C₀.full y) trivial
  have h (z) (hz : z ∈ D.box C₀.full y) : C₀.full z ∈ S i := by
    apply hi
    rw [Metric.mem_ball,dist_pi_lt_iff pos]
    intro j
    obtain ⟨r,t,e⟩ := D.cover (C₀.full y j)
    have a := hz j
    rw [← e] at a ⊢
    obtain ⟨s,eq⟩ := D.sub_arc r t a
    rw [← eq]
    exact hd _ _ _
  cases i
  · right
    intro z hz
    apply R.endRight
    simpa [S,g] using h z hz
  · left
    intro z hz
    apply R.endLeft
    simpa [S,g] using h z hz

include R in
theorem prepare [T2Space P] (hc : U ∪ V = Set.univ)
    (ha : relativeConnected a (overlap U V)) (hb : relativeConnected b (overlap V U))
    (F : Family P n X) (hf : respects x E F) :
    ∃ (D : Division) (G : Family P n X), respects x E G ∧
      F.HomotopicWith G (respects x E) ∧
      (∀ y, Set.MapsTo G (D.box C₀.full y) U ∨ Set.MapsTo G (D.box C₀.full y) V) ∧
      (∀ y, (D.mesh C₀.full).dim y ≤ a → G y ∈ V) ∧
      (∀ y, (D.mesh C₀.full).dim y ≤ b → G y ∈ U) := by
  obtain ⟨D,hD⟩ := C₀.fine_mesh R hc F
  obtain ⟨G,⟨H⟩,ha',hb'⟩ := push_skeleta (D.mesh C₀.full) (applyAt R 1 F) ha hb hD
  have fin : CarrierPreserving (D.mesh C₀.full) (applyAt R 1 F) U V G := by
    have eq : H.toHomotopy.curry 1 = G := ContinuousMap.ext H.apply_one
    rw [← eq]
    exact H.prop 1
  have hf' := respects_at R 1 hf
  refine ⟨D,G,C₀.preserves D hf' fin,(collar_hom R hf).trans
    ⟨⟨H.toHomotopy,fun t => C₀.preserves D hf' (H.prop t)⟩⟩,?_,ha',hb'⟩
  intro y
  exact (hD y).imp
    (fun h z hz => (fin z).1 (h.mono_left ((D.mesh C₀.full).sub y z hz)))
    (fun h z hz => (fin z).2.1 (h.mono_left ((D.mesh C₀.full).sub y z hz)))

def shift (r : C(I,I)) : C(Domain P n,Domain P n) :=
  ⟨fun z => C₀.full.symm (fun i => r (C₀.full z i)),by fun_prop⟩

theorem shift_inside (D : Division) {r : C(I,I)} (hr : ∀ t, r t ∈ D.block t) (z) :
    C₀.shift r z ∈ D.box C₀.full z := by
  intro i
  simp only [shift,ContinuousMap.coe_mk,Homeomorph.apply_symm_apply]
  exact hr _

def strips (S : Set I) (i : Fin m) : Set (P × UnitCube n) :=
  {z | C₀.e z i ∈ S}

theorem shift_dim (D : Division) {r : C(I,I)} {S : Set I}
    (hr : ∀ y, D.Active (r y) → y ∈ S) {k : ℕ} {z : Domain P n}
    (hz : basePt z ∉ many (C₀.strips S) k) :
    (D.mesh C₀.full).dim (C₀.shift r z) ≤ k := by
  apply (C₀.dimension D _).trans
  by_contra! h
  apply hz
  refine Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨Nat.le_of_lt_succ h,
    Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩⟩
  apply hr
  rw [Division.moving_iff,← C₀.full_cast] at hi
  change D.Active (C₀.full (C₀.full.symm (fun j => r (C₀.full z j))) i.castSucc) at hi
  rw [Homeomorph.apply_symm_apply,C₀.full_cast] at hi
  exact hi

open Set.Icc

def linear (C₀ : Coordinates P E n m) (l r : C(Domain P n,Domain P n)) : l.Homotopy r where
  toFun p := C₀.full.symm (fun i =>
    convexComb (C₀.full (l p.2) i) (C₀.full (r p.2) i) p.1)
  continuous_toFun := by
    apply C₀.full.symm.continuous.comp
    apply continuous_pi
    intro i
    unfold convexComb; fun_prop
  map_zero_left z := by simp
  map_one_left z := by simp

theorem linear_inside (D : Division) {l r : C(Domain P n,Domain P n)}
    (hl : ∀ z, l z ∈ D.box C₀.full z) (hr : ∀ z, r z ∈ D.box C₀.full z) (t : I) z :
    C₀.linear l r (t,z) ∈ D.box C₀.full z := by
  intro i
  change C₀.full (C₀.full.symm _) i ∈ _
  rw [Homeomorph.apply_symm_apply]
  exact D.convex (hl z i) (hr z i) t

theorem precompose {F : Family P n X} (hf : respects x E F) (D : Division)
    {l : C(Domain P n,Domain P n)} (hl : ∀ z, l z ∈ D.box C₀.full z) :
    respects x E (F.comp l) := by
  refine ⟨fun p z hz => ?_,fun p z hz => ?_,fun p hp z => ?_⟩
  · exact hf.1 _ _ ((C₀.face_rules D (hl (p,z))).1 hz)
  · exact hf.2.1 _ _ ((C₀.face_rules D (hl (p,z))).2.1 hz)
  · exact hf.2.2 _ ((C₀.face_rules D (hl (p,z))).2.2 hp) _

def run {F : Family P n X} (hf : respects x E F) (D : Division)
    {l r : C(Domain P n,Domain P n)}
    (hl : ∀ z, l z ∈ D.box C₀.full z) (hr : ∀ z, r z ∈ D.box C₀.full z) :
    (F.comp l).HomotopyWith (F.comp r) (respects x E) where
  toFun p := F (C₀.linear l r p)
  continuous_toFun := F.continuous.comp (C₀.linear l r).continuous
  map_zero_left z := congrArg F ((C₀.linear l r).apply_zero z)
  map_one_left z := congrArg F ((C₀.linear l r).apply_one z)
  prop' t := C₀.precompose hf D (l := (C₀.linear l r).curry t) (C₀.linear_inside D hl hr t)

def post {F G : Family P n X} (H : F.HomotopyWith G (respects x E)) :
    (applyAt R 1 F).HomotopyWith (applyAt R 1 G) (respects x E) where
  toFun p := R.H (1,H p)
  continuous_toFun := by fun_prop
  map_zero_left z := congrArg (fun y => R.H (1,y)) (H.apply_zero z)
  map_one_left z := congrArg (fun y => R.H (1,y)) (H.apply_one z)
  prop' t := respects_at R 1 (H.prop t)

def tube {F G : Family P n X} (H : F.HomotopyWith G (respects x E)) (O : Set X) :=
  {z | ∀ t, H (t,z) ∈ O}

theorem tube_open {F G : Family P n X} (H : F.HomotopyWith G (respects x E))
    {O : Set X} (hO : IsOpen O) : IsOpen (tube H O) := by
  have h := isClosedMap_snd_of_compactSpace _ (hO.isClosed_compl.preimage H.continuous)
  have eq : tube H O = (Prod.snd '' (H ⁻¹' Oᶜ))ᶜ := by
    ext z
    constructor
    · rintro hz ⟨⟨t,w⟩,hw,e⟩
      change w = z at e
      subst w
      exact hw (hz t)
    · intro hz t
      exact Classical.byContradiction fun he => hz ⟨(t,z),he,rfl⟩
  rw [eq]
  exact h.isOpen_compl

include C₀ R in
theorem separate [CompactSpace P] [T2Space P] (hc : U ∪ V = Set.univ)
    (ha : relativeConnected a (overlap U V)) (hb : relativeConnected b (overlap V U))
    (hm : m < a+b) : Separation x E n := by
  intro F hf
  obtain ⟨D,G,hg,hfg,cover,da,db⟩ := C₀.prepare R hc ha hb F hf
  obtain ⟨l,hl,al⟩ := D.squeeze 1 le_rfl (by norm_num)
  obtain ⟨r,hr,ar⟩ := D.squeeze 3 (by norm_num) le_rfl
  have L := C₀.shift_inside D hl
  have R' := C₀.shift_inside D hr
  let H := C₀.run hg D L R'
  have cov (z) : z ∈ tube H R.left ∨ z ∈ tube H R.right := by
    rcases cover z with h|h
    · exact Or.inl fun t => R.containsLeft (h (C₀.linear_inside D L R' t z))
    · exact Or.inr fun t => R.containsRight (h (C₀.linear_inside D L R' t z))
  have cl (a : ℝ) (i : Fin m) : IsClosed (C₀.strips (D.strip a) i) :=
    (D.strip_closed a).preimage ((continuous_apply i).comp C₀.e.continuous)
  have dis (i : Fin m) : Disjoint (C₀.strips (D.strip 3) i) (C₀.strips (D.strip 1) i) :=
    Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp D.strips k h
  obtain ⟨K,hk,hh,sep⟩ := separate_of_interpolation hm _ _ (cl 3) (cl 1) dis (post R H)
    _ _ (tube_open H R.leftOpen) (tube_open H R.rightOpen) cov
    (fun z hz t => R.endLeft _ (hz t)) (fun z hz t => R.endRight _ (hz t))
    (fun p z t h => R.preservesLeft _ _ (db _ (C₀.shift_dim D ar (z := (p,z,t)) h)))
    (fun p z t h => R.preservesRight _ _ (da _ (C₀.shift_dim D al (z := (p,z,t)) h)))
  have start : G.HomotopicWith (G.comp (C₀.shift l)) (respects x E) :=
    ⟨C₀.run hg D (l := ContinuousMap.id _) (fun z => (D.mesh C₀.full).mem z) L⟩
  exact ⟨K,hk,hfg.trans (start.trans ((collar_hom R (C₀.precompose hg D L)).trans hh)),sep⟩
end Coordinates
end Prism

theorem excision : ExcisionSpec.excision.{u} := by
  intro X _ _ A B hc _ a b _ _ ha hb x
  obtain ⟨R⟩ := collar_exists A B hc
  exact range_of_separation (a := a) (b := b)
    (fun n h => (plain n).separate R hc ha hb h)
    (fun n h => (parametrized n).separate R hc ha hb h)

end IndexGeometry.TOP05.Excision
