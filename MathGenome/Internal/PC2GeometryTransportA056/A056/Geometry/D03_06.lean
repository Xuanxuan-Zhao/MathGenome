import Mathlib.Tactic.Choose
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLines
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.Convex.Topology
open Set Module
open scoped Classical
noncomputable section
namespace A056.Arrangement
local notation "P" => E 2
local notation "Line" => PlanarLine

open AffineSubspace
variable {a b : Line} {L : Finset Line}
lemma inhabitedLine (a : Line) : (a.val : Set P).Nonempty := by
  by_contra h
  have e := direction_eq_bot_iff.mpr (show (a.val : Set P).Subsingleton from
    fun x hx _ _ => (h ⟨x,hx⟩).elim)
  have := a.property
  rw [e, finrank_bot] at this
  contradiction

def base (a : Line) := (inhabitedLine a).choose

lemma normal_exists (a : Line) : ∃ f : Dual ℝ P, f ≠ 0 ∧ f.ker = a.val.direction := by
  have h : a.val.direction < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    have := a.property
    rw [e, finrank_top, finrank_euclideanSpace_fin] at this
    contradiction
  obtain ⟨f,hf,hl⟩ := a.val.direction.exists_le_ker_of_lt_top h
  have d := Dual.finrank_ker_add_one_of_ne_zero hf
  rw [finrank_euclideanSpace_fin] at d
  exact ⟨f,hf,(Submodule.eq_of_le_of_finrank_eq hl (by rw [a.property]; omega)).symm⟩

def n (a : Line) := (normal_exists a).choose
def c (a : Line) := n a (base a)
lemma onLine (a : Line) (x : P) : x ∈ a.val ↔ n a x = c a := by
  have h : base a ∈ a.val := (inhabitedLine a).choose_spec
  rw [← sub_eq_zero, c, ← map_sub, ← LinearMap.mem_ker,
    show (n a).ker = _ from (normal_exists a).choose_spec.2]
  simpa using (vadd_mem_iff_mem_direction (x - base a) h)

abbrev Flat := AffineSubspace ℝ P
def Transverse (S : Flat) (a : Line) := ∃ v ∈ S.direction, n a v = 1

lemma transverse (S : Flat) (a : Line) (h : ¬ S.direction ≤ a.val.direction) :
    Transverse S a := by
  obtain ⟨v,hv,he⟩ := Set.not_subset.mp (show ¬ (S.direction : Set P) ⊆ a.val.direction from h)
  have hn : n a v ≠ 0 := by
    rw [Ne, ← LinearMap.mem_ker, show (n a).ker = _ from (normal_exists a).choose_spec.2]
    exact he
  exact ⟨(n a v)⁻¹ • v, S.direction.smul_mem _ hv, by simp [hn]⟩

lemma transLines (h : a.val.direction ≠ b.val.direction) : Transverse a.val b :=
  transverse _ _ fun le => h (Submodule.eq_of_le_of_finrank_eq le (a.property.trans b.property.symm))

lemma crossing (h : a.val.direction ≠ b.val.direction) :
    ∃! x : P, x ∈ a.val ∧ x ∈ b.val := by
  obtain ⟨v,hv,he⟩ := transLines h
  obtain ⟨p,hp⟩ := inhabitedLine a
  let x := (c b - n b p) • v + p
  have hx : x ∈ a.val := vadd_mem_of_mem_direction (a.val.direction.smul_mem _ hv) hp
  have hy : x ∈ b.val := by rw [onLine]; simp [x,he]
  refine ⟨x,⟨hx,hy⟩,fun y ⟨ya,yb⟩ => ?_⟩
  have lt : a.val.direction ⊓ b.val.direction < a.val.direction := by
    refine lt_of_le_of_ne inf_le_left fun e => h ?_
    exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp e) (a.property.trans b.property.symm)
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [a.property] at d
  have z := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ d))
  have m : y - x ∈ a.val.direction ⊓ b.val.direction :=
    ⟨vsub_mem_direction ya hx, vsub_mem_direction yb hy⟩
  rw [z, Submodule.mem_bot] at m
  exact sub_eq_zero.mp m


def free (L : Finset Line) (S : Set P) := {x ∈ S | ∀ a ∈ L, x ∉ a.val}
def signAt (L : Finset Line) (x : P) := L.filter fun a => c a < n a x
def patterns (L : Finset Line) (S : Set P) := signAt L '' free L S
def cell (L A : Finset Line) : Set P :=
  ⋂ a ∈ L, if a ∈ A then {x | c a < n a x} else {x | n a x < c a}

lemma cell_open (L A : Finset Line) : IsOpen (cell L A) := by
  apply isOpen_biInter_finset
  intro a _
  split
  · exact isOpen_lt continuous_const (n a).continuous_of_finiteDimensional
  · exact isOpen_lt (n a).continuous_of_finiteDimensional continuous_const

lemma cell_convex (L A : Finset Line) : Convex ℝ (cell L A) := by
  apply convex_iInter
  intro a
  apply convex_iInter
  intro _
  split
  · exact convex_halfSpace_gt (n a).isLinear (c a)
  · exact convex_halfSpace_lt (n a).isLinear (c a)

variable {S T : Set P} {x y : P}
lemma in_cell (hx : x ∈ free L S) : x ∈ cell L (signAt L x) := by
  apply mem_iInter₂.mpr
  intro a ha
  have h := hx.2 a ha
  rw [onLine] at h
  simp only [signAt, Finset.mem_filter, ha, true_and]
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt ‹_›) h

lemma same_cell (hy : y ∈ cell L (signAt L x)) (hs : y ∈ S) :
    y ∈ free L S ∧ signAt L y = signAt L x := by
  have key (a : Line) (ha : a ∈ L) :
      n a y ≠ c a ∧ (c a < n a y ↔ c a < n a x) := by
    have h := mem_iInter₂.mp hy a ha
    simp only [signAt, Finset.mem_filter, ha, true_and] at h
    split at h
    · change c a < n a y at h
      exact ⟨h.ne', iff_of_true h ‹_›⟩
    · change n a y < c a at h
      exact ⟨h.ne, iff_of_false h.not_gt ‹_›⟩
  refine ⟨⟨hs, fun a ha => mt (onLine a y).mp (key a ha).1⟩, ?_⟩
  ext a
  simp only [signAt, Finset.mem_filter]
  exact and_congr_right fun ha => (key a ha).2

lemma component (hS : Convex ℝ S) (hx : x ∈ free L S) :
    connectedComponentIn (free L S) x = S ∩ cell L (signAt L x) := by
  refine Subset.antisymm ?_ (((hS.inter (cell_convex _ _)).isPreconnected).subset_connectedComponentIn
    ⟨hx.1,in_cell hx⟩ (fun _ h => (same_cell h.2 h.1).1))
  intro y hy
  have h := connectedComponentIn_subset _ _ hy
  refine ⟨h.1,mem_iInter₂.mpr fun a ha => ?_⟩
  have no : c a ∉ n a '' connectedComponentIn (free L S) x := by
    rintro ⟨z,hz,e⟩
    exact (connectedComponentIn_subset _ _ hz).2 a ha ((onLine a z).mpr e)
  have ct := (n a).continuous_of_finiteDimensional.continuousOn
    (s := connectedComponentIn (free L S) x)
  simp only [signAt, Finset.mem_filter, ha, true_and]
  split
  · exact lt_of_not_ge fun le => no (isPreconnected_connectedComponentIn.intermediate_value
      hy (mem_connectedComponentIn hx) ct ⟨le,le_of_lt ‹_›⟩)
  · exact lt_of_not_ge fun le => no (isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hx) hy ct ⟨le_of_not_gt ‹_›,le⟩)

lemma pat_fin (L : Finset Line) (S : Set P) : (patterns L S).Finite := by
  refine L.powerset.finite_toSet.subset ?_
  rintro _ ⟨x,_,rfl⟩
  exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)

def pieces (L : Finset Line) (S : Set P) :=
  connectedComponentIn (free L S) '' free L S

lemma piece_card (L : Finset Line) (hS : Convex ℝ S) :
    (pieces L S).ncard = (patterns L S).ncard := by
  let f := fun A => S ∩ cell L A
  have e : pieces L S = f '' patterns L S := by
    unfold pieces patterns
    rw [image_image]
    exact image_congr fun _ hx => component hS hx
  rw [e]
  apply InjOn.ncard_image
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  have hh : x ∈ f (signAt L y) := he ▸ (show x ∈ f (signAt L x) from ⟨hx.1,in_cell hx⟩)
  exact (same_cell hh.2 hx.1).2


open Filter Topology

variable {F : Flat}
lemma perturb (tr : Transverse F a) (hx : x ∈ free L F) (ha : x ∈ a.val) :
    signAt L x ∈ patterns L ((F : Set P) ∩ {z | n a z < c a}) ∩
      patterns L ((F : Set P) ∩ {z | c a < n a z}) := by
  obtain ⟨v,hv,ev⟩ := tr
  let g := fun t : ℝ => t • v + x
  have cont : Continuous g := (continuous_id.smul continuous_const).add continuous_const
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ cell L (signAt L x) :=
    cont.continuousAt.eventually ((cell_open _ _).eventually_mem (by simpa [g] using in_cell hx))
  have mem (t : ℝ) : g t ∈ F := vadd_mem_of_mem_direction (F.direction.smul_mem _ hv) hx.1
  have val (t : ℝ) : n a (g t) = t + c a := by simp [g,ev,(onLine a x).mp ha]
  constructor
  · obtain ⟨t,ht,hl⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Iio (0:ℝ)))).and
      (eventually_mem_nhdsWithin)).exists
    exact ⟨g t, same_cell ht (show g t ∈ (F : Set P) ∩ {z | n a z < c a} from
      ⟨mem t, show n a (g t) < c a by rw [val]; exact add_lt_of_neg_left _ hl⟩)⟩
  · obtain ⟨t,ht,hl⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
      (eventually_mem_nhdsWithin)).exists
    exact ⟨g t, same_cell ht (show g t ∈ (F : Set P) ∩ {z | c a < n a z} from
      ⟨mem t, show c a < n a (g t) by rw [val]; exact lt_add_of_pos_left _ hl⟩)⟩

lemma pat_mono (L : Finset Line) (h : S ⊆ T) : patterns L S ⊆ patterns L T :=
  image_mono fun _ hx => ⟨h hx.1,hx.2⟩

lemma split_count (ha : a ∉ L) (tr : Transverse F a) :
    (patterns (insert a L) F).ncard =
      (patterns L F).ncard + (patterns L ((F : Set P) ∩ a.val)).ncard := by
  let U := patterns L ((F : Set P) ∩ {z | n a z < c a})
  let V := patterns L ((F : Set P) ∩ {z | c a < n a z})
  have un : U ∪ V = patterns L F := by
    refine Subset.antisymm (union_subset (pat_mono _ inter_subset_left)
      (pat_mono _ inter_subset_left)) ?_
    rintro _ ⟨x,hx,rfl⟩
    rcases lt_trichotomy (n a x) (c a) with l|e|g
    · exact .inl ⟨x,⟨⟨hx.1,l⟩,hx.2⟩,rfl⟩
    · exact .inl (perturb tr hx ((onLine a x).mpr e)).1
    · exact .inr ⟨x,⟨⟨hx.1,g⟩,hx.2⟩,rfl⟩
  have inter : U ∩ V = patterns L ((F : Set P) ∩ a.val) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
      have hcy := in_cell hy
      rw [e] at hcy
      obtain ⟨z,hz,ez⟩ := (F.convex.inter (cell_convex L (signAt L x))).isPreconnected.intermediate_value
        (show x ∈ (F : Set P) ∩ cell L (signAt L x) from ⟨hx.1.1,in_cell hx⟩)
        (show y ∈ (F : Set P) ∩ cell L (signAt L x) from ⟨hy.1.1,hcy⟩)
        (n a).continuous_of_finiteDimensional.continuousOn
        (show c a ∈ Icc (n a x) (n a y) from ⟨le_of_lt hx.1.2,le_of_lt hy.1.2⟩)
      exact ⟨z,same_cell hz.2 (show z ∈ (F : Set P) ∩ a.val from ⟨hz.1,(onLine a z).mpr ez⟩)⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact perturb tr ⟨hx.1.1,hx.2⟩ hx.1.2
  have ins : patterns (insert a L) F = U ∪ (insert a '' V) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      have h := hx.2 a (Finset.mem_insert_self _ _)
      rw [onLine] at h
      have old : ∀ b ∈ L, x ∉ b.val := fun b hb => hx.2 b (Finset.mem_insert_of_mem hb)
      unfold signAt
      rw [Finset.filter_insert]
      split
      · exact .inr ⟨signAt L x,⟨x,⟨⟨hx.1,‹_›⟩,old⟩,rfl⟩,rfl⟩
      · exact .inl ⟨x,⟨⟨hx.1,lt_of_le_of_ne (le_of_not_gt ‹_›) h⟩,old⟩,rfl⟩
    · have aux (x : P) (hx : x ∈ F) (h : n a x ≠ c a) (old : ∀ b ∈ L, x ∉ b.val) :
          x ∈ free (insert a L) F := by
        refine ⟨hx,fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact mt (onLine b x).mp h
        · exact old b hb
      rintro _ (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
      · have lt : n a x < c a := hx.1.2
        exact ⟨x,aux x hx.1.1 lt.ne hx.2,by simp [signAt,Finset.filter_insert,lt.not_gt]⟩
      · have lt : c a < n a x := hx.1.2
        exact ⟨x,aux x hx.1.1 lt.ne' hx.2,by simp [signAt,Finset.filter_insert,lt]⟩
  have miss (A : Finset Line) (h : A ∈ U ∪ V) : a ∉ A := by
    rw [un] at h
    obtain ⟨x,_,rfl⟩ := h
    exact fun m => ha (Finset.mem_filter.mp m).1
  have dis : Disjoint U (insert a '' V) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨A,_,rfl⟩
    exact miss _ (.inl h) (Finset.mem_insert_self _ _)
  have inj : InjOn (insert a) V := by
    intro A hA B hB e
    simpa [miss A (.inr hA),miss B (.inr hB)] using congrArg (fun s : Finset Line => s.erase a) e
  have fu : U.Finite := pat_fin _ _
  have fv : V.Finite := pat_fin _ _
  rw [ins,ncard_union_eq dis fu (fv.image _),inj.ncard_image,← un,← inter,
    ncard_union_add_ncard_inter _ _ fu fv]


lemma Simple.mono {M : Finset Line} (h : Simple L) (s : M ⊆ L) : Simple M :=
  ⟨fun a ha b hb => h.1 a (s ha) b (s hb),
    fun a ha b hb d hd => h.2 a (s ha) b (s hb) d (s hd)⟩

lemma Simple.drop (h : Simple (insert a L)) : Simple L :=
  h.mono (Finset.subset_insert _ _)

lemma Simple.dir (h : Simple (insert a L)) (ha : a ∉ L) (hb : b ∈ L) :
    a.val.direction ≠ b.val.direction :=
  h.1 a (by simp) b (by simp [hb]) (by rintro rfl; contradiction)

lemma Simple.noOld (h : Simple (insert a L)) (ha : a ∉ L) (hx : x ∈ a.val) :
    x ∉ arrangementVertices L := by
  rintro ⟨b,hb,d,hd,ne,xb,xd⟩
  exact h.2 b (by simp [hb]) d (by simp [hd]) a (by simp) ne
    (by rintro rfl; contradiction) (by rintro rfl; contradiction) x xb xd hx

lemma empty_pat (hS : S.Nonempty) : (patterns ∅ S).ncard = 1 := by
  obtain ⟨x,hx⟩ := hS
  have e : patterns ∅ S = {∅} := by
    ext y
    simp [patterns, signAt, free, show ∃ z, z ∈ S from ⟨x,hx⟩, eq_comm]
  rw [e,ncard_singleton]

lemma line_count (ha : a ∉ L) (h : Simple (insert a L)) :
    (patterns L a.val).ncard = L.card + 1 := by
  induction L using Finset.induction_on with
  | empty => simpa using empty_pat (inhabitedLine a)
  | @insert b L hb ih =>
    have haX : a ∉ L := fun m => ha (Finset.mem_insert_of_mem m)
    have d := h.dir ha (Finset.mem_insert_self b L)
    obtain ⟨x,⟨xa,xb⟩,uniq⟩ := crossing d
    have eq : free L ((a.val : Set P) ∩ b.val) = {x} := by
      apply Subset.antisymm
      · exact fun y hy => mem_singleton_iff.mpr (uniq y hy.1)
      · refine singleton_subset_iff.mpr ⟨⟨xa,xb⟩,fun k hk xk => ?_⟩
        exact h.noOld ha xa ⟨b,by simp,k,by simp [hk],by rintro rfl; contradiction,xb,xk⟩
    have small : Simple (insert a L) := h.mono (by intro k hk; simp at hk ⊢; tauto)
    rw [split_count hb (transLines d),ih haX small, Finset.card_insert_of_notMem hb]
    simp [patterns, eq]

lemma region_count (h : Simple L) :
    (patterns L (⊤ : Flat)).ncard = 1 + L.card + L.card.choose 2 := by
  induction L using Finset.induction_on with
  | empty => simpa using empty_pat (S := ((⊤ : Flat) : Set P)) ⟨0,by simp⟩
  | @insert a L ha ih =>
    have tr : Transverse ⊤ a := by
      apply transverse
      rw [direction_top,top_le_iff]
      intro e
      have := a.property
      rw [e,finrank_top,finrank_euclideanSpace_fin] at this
      contradiction
    have e : ((⊤ : Flat) : Set P) ∩ a.val = (a.val : Set P) := by simp
    rw [split_count ha tr,ih h.drop,e,line_count ha h,Finset.card_insert_of_notMem ha,
      Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 from rfl]; omega

lemma vertices (h : Simple L) :
    (arrangementVertices L).Finite ∧ (arrangementVertices L).ncard = L.card.choose 2 := by
  induction L using Finset.induction_on with
  | empty => simp [arrangementVertices]
  | @insert a L ha ih =>
    obtain ⟨fin,ct⟩ := ih h.drop
    have ex (b : Line) (hb : b ∈ L) := crossing (h.dir ha hb)
    choose! f hf using fun b hb => (ex b hb).exists
    have inj : InjOn f (L : Set Line) := by
      intro b hb d hd e
      by_contra ne
      exact h.noOld ha (hf b hb).1 ⟨b,hb,d,hd,ne,(hf b hb).2,e.symm ▸ (hf d hd).2⟩
    have dis : Disjoint (arrangementVertices L) (f '' (L : Set Line)) := by
      rw [Set.disjoint_left]
      rintro _ old ⟨b,hb,rfl⟩
      exact h.noOld ha (hf b hb).1 old
    have new (x : P) (b : Line) (hb : b ∈ L) (xa : x ∈ a.val) (xb : x ∈ b.val) :
        x ∈ f '' (L : Set Line) := ⟨b,hb,(ex b hb).unique (hf b hb) ⟨xa,xb⟩⟩
    have e : arrangementVertices (insert a L) = arrangementVertices L ∪ f '' (L : Set Line) := by
      apply Subset.antisymm
      · rintro x ⟨b,hb,d,hd,ne,xb,xd⟩
        rcases Finset.mem_insert.mp hb with eb|hb <;>
          rcases Finset.mem_insert.mp hd with ed|hd
        · subst b; subst d; contradiction
        · subst b; exact .inr (new x d hd xb xd)
        · subst d; exact .inr (new x b hb xd xb)
        · exact .inl ⟨b,hb,d,hd,ne,xb,xd⟩
      · rintro x (⟨b,hb,d,hd,ne,xb,xd⟩|⟨b,hb,rfl⟩)
        · exact ⟨b,by simp [hb],d,by simp [hd],ne,xb,xd⟩
        · exact ⟨a,by simp,b,by simp [show b ∈ L from hb],by rintro rfl; exact ha hb,hf b hb⟩
    rw [e,ncard_union_eq dis fin (L.finite_toSet.image f),ct,inj.ncard_image,
      Set.ncard_coe_finset,Finset.card_insert_of_notMem ha,Nat.choose_succ_succ,Nat.choose_one_right]
    exact ⟨fin.union (L.finite_toSet.image f),by rw [Nat.add_comm]⟩


def edgesOn (L : Finset Line) (a : Line) :=
  let s := (a.val : Set P) \ arrangementVertices L
  connectedComponentIn s '' s

lemma edges_card (ha : a ∈ L) (h : Simple L) : (edgesOn L a).ncard = L.card := by
  have eq : (a.val : Set P) \ arrangementVertices L = free (L.erase a) a.val := by
    ext x
    constructor
    · rintro ⟨xa,no⟩
      refine ⟨xa,fun b hb xb => ?_⟩
      obtain ⟨ne,hb⟩ := Finset.mem_erase.mp hb
      exact no ⟨a,ha,b,hb,ne.symm,xa,xb⟩
    · rintro ⟨xa,avoid⟩
      refine ⟨xa,?_⟩
      rintro ⟨b,hb,d,hd,ne,xb,xd⟩
      by_cases e : b = a
      · exact avoid d (Finset.mem_erase.mpr ⟨e ▸ ne.symm,hd⟩) xd
      · exact avoid b (Finset.mem_erase.mpr ⟨e,hb⟩) xb
  unfold edgesOn
  rw [eq]
  change (pieces (L.erase a) a.val).ncard = _
  rw [piece_card _ a.val.convex,line_count (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase ha]),
    Finset.card_erase_add_one ha]

lemma edges (pos : 1 ≤ L.card) (h : Simple L) : (arrangementEdges L).ncard = L.card ^ 2 := by
  have dis : (L : Set Line).PairwiseDisjoint (edgesOn L) := by
    intro a ha b hb ne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have mx := mem_connectedComponentIn hx
    rw [← e] at mx
    exact hx.2 ⟨a,ha,b,hb,ne,hx.1,(connectedComponentIn_subset _ _ mx).1⟩
  have fin (a : Line) (ha : a ∈ (L : Set Line)) : (edgesOn L a).Finite :=
    finite_of_ncard_pos (by rw [edges_card ha h]; exact pos)
  change (⋃ a ∈ (L : Set Line), edgesOn L a).ncard = _
  rw [L.finite_toSet.ncard_biUnion fin dis, finsum_mem_eq_finite_toFinset_sum _ L.finite_toSet]
  simp only [Finset.finite_toSet_toFinset]
  calc
    _ = ∑ _a ∈ L, L.card := Finset.sum_congr rfl fun _ ha => edges_card ha h
    _ = _ := by simp [sq]

theorem counts (L : Finset Line) (pos : 1 ≤ L.card) (h : Simple L) :
    (arrangementVertices L).ncard = L.card.choose 2 ∧
    (arrangementEdges L).ncard = L.card ^ 2 ∧
    (arrangementRegions L).ncard = 1 + L.card + L.card.choose 2 := by
  refine ⟨(vertices h).2, edges pos h, ?_⟩
  have eq : (⋃ a ∈ L, (a.val : Set P))ᶜ = free L (⊤ : Flat) := by
    ext x
    simp [free]
  unfold arrangementRegions
  rw [eq]
  exact (piece_card L (convex (⊤ : Flat))).trans (region_count h)

end A056.Arrangement

