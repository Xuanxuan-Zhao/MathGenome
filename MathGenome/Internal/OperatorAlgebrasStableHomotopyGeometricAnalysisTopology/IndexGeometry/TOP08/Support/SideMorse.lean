import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideRegularFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideTracePieces
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideCommute
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideBatchExchange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideCancellation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFilter
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideMorse

noncomputable section
namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set Filter Topology
universe u
variable {d : ℕ} {C : Region.{u} d} {H : Height C}
  {a b c : ℝ} {k q : ℕ} {xs ys : List Group}

theorem Runs.append (l : Runs H a b xs) (r : Runs H b c ys) :
    Runs H a c (xs ++ ys) := Trace.appendRun l r

theorem Runs.split (h : Runs H a c (xs ++ ys)) :
    ∃ b, Runs H a b xs ∧ Runs H b c ys := by
  induction xs generalizing a with
  | nil => exact ⟨a,.nil _,h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons l r =>
      obtain ⟨m,s,t⟩ := ih r
      exact ⟨m,.cons l s,t⟩

theorem Runs.exchangeAt (ex : exchangeType.{u}) {x y : Group}
    (h : Runs H 0 1 (xs ++ x :: y :: ys)) (le : y.1 ≤ x.1) :
    ∃ K : Height C, Runs K 0 1 (xs ++ swapOrMerge x y ++ ys) := by
  obtain ⟨a,l,r⟩ := h.split
  cases r with
  | cons p r =>
    cases r with
    | cons s t =>
      obtain ⟨K,_,mid,left,right⟩ := ex H _ _ _ _ _ _ _ p s le
      exact ⟨K,((left _ l).append mid).append (right _ t)⟩

private def weight : List Group → ℕ
  | [] => 0
  | x :: xs => x.1 * xs.length + weight xs

private theorem swap_lt (xs ys : List Group) (x y : Group) (h : y.1 < x.1) :
    weight (xs ++ y :: x :: ys) < weight (xs ++ x :: y :: ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,weight,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
  | cons z xs ih =>
    simp only [List.cons_append,weight,List.length_append,List.length_cons]
    exact Nat.add_lt_add_left ih _

private theorem descent (xs : List Group)
    (bad : ¬ xs.Pairwise (fun i j => i.1 < j.1)) :
    ∃ l x y r, xs = l ++ x :: y :: r ∧ y.1 ≤ x.1 := by
  induction xs with
  | nil => simp at bad
  | cons x xs ih =>
    by_cases h : xs.Pairwise (fun i j => i.1 < j.1)
    · cases xs with
      | nil => simp at bad
      | cons y ys =>
        refine ⟨[],x,y,ys,rfl,le_of_not_gt fun lt => bad ?_⟩
        refine List.pairwise_cons.mpr ⟨?_,h⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact lt
        exact lt_trans lt ((List.pairwise_cons.mp h).1 _ mem)
    obtain ⟨l,u,v,r,e,le⟩ := ih h
    exact ⟨x::l,u,v,r,by rw [e]; rfl,le⟩

/-- Minimize first the number of batches, then the sum of each index
times the number of batches after it. A strict descent improves the
second minimum and a tie improves the first. -/
theorem sortRuns (ex : exchangeType.{u}) (h : Runs H 0 1 xs) :
    ∃ (K : Height C) (ys : List Group), Runs K 0 1 ys ∧
      ys.Pairwise (fun i j => i.1 < j.1) := by
  classical
  have len : ∃ n : ℕ, ∃ (K : Height C) (l : List Group), Runs K 0 1 l ∧ l.length = n :=
    ⟨_,H,xs,h,rfl⟩
  have wt : ∃ n : ℕ, ∃ (K : Height C) (l : List Group),
      Runs K 0 1 l ∧ l.length = Nat.find len ∧ weight l = n := by
    obtain ⟨K,l,t,e⟩ := Nat.find_spec len
    exact ⟨_,K,l,t,e,rfl⟩
  obtain ⟨K,l,t,hl,hw⟩ := Nat.find_spec wt
  refine ⟨K,l,t,?_⟩
  by_contra bad
  obtain ⟨p,x,y,r,rfl,le⟩ := descent l bad
  obtain ⟨J,t'⟩ := t.exchangeAt ex le
  unfold swapOrMerge at t'
  split at t' <;> rename_i he
  · have m := Nat.find_min' len ⟨J,_,t',rfl⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at m hl
    omega
  · simp only [List.append_assoc,List.cons_append,List.nil_append] at t'
    have m := Nat.find_min' wt ⟨J,_,t',by simpa using hl,rfl⟩
    rw [← hw] at m
    exact (swap_lt p r x y (lt_of_le_of_ne le (Ne.symm he))).not_ge m

theorem orderPresentation (ex : exchangeType.{u}) (h : Presents H xs) :
    ∃ (K : Height C) (ys : List Group), Presents K ys ∧
      ys.Pairwise (fun i j => i.1 < j.1) := by
  rcases h with t | ⟨rfl,t⟩
  · obtain ⟨K,l,r,s⟩ := sortRuns ex t
    exact ⟨K,l,.inl r,s⟩
  exact ⟨H,[],.inr ⟨rfl,t⟩,.nil⟩


open SmoothManifolds MorseOpen Separation
open private JointTopology.MorseFilter.build JointTopology.MorseFilter.cont JointTopology.MorseFilter.gap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFilter
open private perturb uniform regularAway supportPerturb translate cutoffs preserved distinct from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate
open private nearby from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
open private jetContinuous from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseOpen

section Perturb
variable {n : ℕ} {m : ModelKind} {X : Type u} [TopologicalSpace X]
  {S : Manifold n m X} {ι : Type*} [Fintype ι]

private theorem criticalClosed (f : Functions S) :
    IsClosed {x | IsCritical S f.val x} := by
  rw [← isOpen_compl_iff,isOpen_iff_eventually]
  intro x hx
  obtain ⟨c,g,hg⟩ := extension f x
  have ne : fderiv ℝ g (c x).val ≠ 0 := fun hz => hx ⟨_,_,hg,hz⟩
  filter_upwards [nearby hg,(jetContinuous hg).snd.snd.fst.eventually
    (isOpen_ne.mem_nhds ne)] with y he hd
  rintro ⟨c',g',hg'⟩
  exact hd (Hessian.change S f.val y c c' g g' hg' he).1.2

private theorem compactFinite (f : Functions S) (hm : IsMorse S f.val)
    (hc : IsCompact {x | IsCritical S f.val x}) : {x | IsCritical S f.val x}.Finite := by
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U,hU,ho,hm'⟩ := mem_nhds_iff.mp (Hessian.isolated S _ x (hm.2 x hx))
  exact ⟨U,ho,Subset.antisymm (fun _ h => hU h.1 h.2) (singleton_subset_iff.mpr ⟨hm',hx⟩)⟩

/-- Uniform control is only needed where the perturbing functions live. -/
private theorem control (f : Functions S) (b : ι → Functions S)
    {U L V : Set X} (hl : IsCompact L) (sub : L ⊆ U)
    (support : ∀ i, tsupport (b i).val ⊆ L)
    (hv : IsOpen V) (crit : {x | IsCritical S f.val x} ⊆ V)
    (values : MapsTo f.val U (Ioo 0 1)) :
    ∀ᶠ t in 𝓝 (0 : ι → ℝ),
      MapsTo (perturb f b t).val U (Ioo 0 1) ∧
      EqOn (perturb f b t).val f.val Lᶜ ∧
      {x | IsCritical S (perturb f b t).val x} ⊆ V := by
  let := S.topologicalManifold.hausdorff
  have vals : ∀ᶠ t in 𝓝 (0 : ι → ℝ), ∀ x ∈ L, (perturb f b t).val x ∈ Ioo (0:ℝ) 1 := by
    apply uniform hl
    intro x hx
    have cf := JointTopology.MorseFilter.cont f.property
    have cb (i) := JointTopology.MorseFilter.cont (b i).property
    have cp : Continuous (fun y : (ι → ℝ) × X => (perturb f b y.1).val y.2) := by
      change Continuous (fun y : (ι → ℝ) × X => f.val y.2 + ∑ i, y.1 i * (b i).val y.2)
      exact (cf.comp continuous_snd).add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul ((cb i).comp continuous_snd))
    exact cp.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      simpa [perturb] using values (sub hx)))
  filter_upwards [vals,regularAway f b (hl.inter_right hv.isClosed_compl)
    (fun _ hx h => hx.2 (crit h))] with t ht hd
  have eq : EqOn (perturb f b t).val f.val Lᶜ := by
    intro x hx
    have hz (i) : (b i).val x = 0 := by
      by_contra ne
      exact hx (support i (subset_closure ne))
    simp [perturb,hz]
  refine ⟨fun x hx => ?_,eq,fun x hx => ?_⟩
  · by_cases h : x ∈ L
    · exact ht x h
    rw [eq h]
    exact values hx
  by_contra hn
  by_cases h : x ∈ L
  · exact hd x ⟨h,hn⟩ hx
  obtain ⟨c,g,hg⟩ := hx
  have he : ∀ᶠ y in 𝓝 x, f.val y = (perturb f b t).val y + 0 := by
    filter_upwards [hl.isClosed.isOpen_compl.mem_nhds h] with y hy
    rw [eq hy,add_zero]
  exact hn (crit ⟨_,_,(translate he hg).1⟩)

open MeasureTheory
/-- A compact critical locus in the open interior suffices, even for an
open manifold. Control the transition on L minus the spanning region. -/
theorem perturbInterior (f : Functions S) {U : Set X} (ho : IsOpen U)
    (inside : U ⊆ (boundary S)ᶜ) (values : MapsTo f.val U (Ioo 0 1))
    (hc : IsCompact {x | IsCritical S f.val x}) (hu : {x | IsCritical S f.val x} ⊆ U) :
    ∃ (g : Functions S) (L : Set X), IsCompact L ∧ L ⊆ U ∧ EqOn g.val f.val Lᶜ ∧
      MapsTo g.val U (Ioo 0 1) ∧ IsMorse S g.val ∧ {x | IsCritical S g.val x}.Finite ∧
      {x | IsCritical S g.val x} ⊆ U := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨l,h,V,_,hs,hv,hkv,hvu,_,ha⟩ :=
    JointTopology.Differential.finitePerturbations S _ U hc ho hu inside
  let b : Fin l → Functions S := fun i => ⟨h i,(hs i).1⟩
  let L := ⋃ i, tsupport (h i)
  have hl : IsCompact L := isCompact_iUnion fun i => (hs i).2.1
  have sub : L ⊆ U := iUnion_subset fun i => (hs i).2.2
  have ok := control f b hl sub (fun i => subset_iUnion (fun j => tsupport (h j)) i)
    hv hkv values
  obtain ⟨t,⟨ht,eq,htv⟩,good⟩ := mem_closure_iff_nhds.mp
    (Measure.dense_of_ae (ha f.val f.property) 0) _ ok
  let g := perturb f b t
  have gm : IsMorse S g.val := ⟨g.property,fun x hx => good x (htv hx) hx⟩
  refine ⟨g,L,hl,sub,eq,ht,gm,compactFinite g gm ?_,htv.trans hvu⟩
  apply (hc.union hl).of_isClosed_subset (criticalClosed g)
  intro x hx
  by_cases h : x ∈ L
  · exact .inr h
  obtain ⟨c,G,hG⟩ := hx
  have he : ∀ᶠ y in 𝓝 x, f.val y = g.val y + 0 := by
    filter_upwards [hl.isClosed.isOpen_compl.mem_nhds h] with y hy
    exact (eq hy).symm.trans (add_zero _).symm
  exact .inl ⟨_,_,(translate he hG).1⟩

/-- Separate the critical values by shifts supported on disjoint compact
subsets of U. The complement of their union need not be compact. -/
theorem separateInterior (f : Functions S) {U : Set X} (ho : IsOpen U)
    (inside : U ⊆ (boundary S)ᶜ) (values : MapsTo f.val U (Ioo 0 1))
    (hm : IsMorse S f.val) (fin : {x | IsCritical S f.val x}.Finite)
    (hu : {x | IsCritical S f.val x} ⊆ U) :
    ∃ (g : Functions S) (L : Set X), IsCompact L ∧ L ⊆ U ∧ EqOn g.val f.val Lᶜ ∧
      MapsTo g.val U (Ioo 0 1) ∧ IsMorse S g.val ∧
      {x | IsCritical S g.val x} = {x | IsCritical S f.val x} ∧
      InjOn g.val {x | IsCritical S g.val x} := by
  classical
  let := S.topologicalManifold.hausdorff
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let : Fintype (Points S f) := fin.fintype
  obtain ⟨D,hD,dis⟩ := fin.t2_separation
  choose A hac ham has using fun i : Points S f =>
    exists_compact_subset (ho.inter (hD i.val).2) ⟨hu i.property,(hD i.val).1⟩
  let L := ⋃ i, A i
  have hL : L ⊆ U := iUnion_subset fun i _ h => (has i h).1
  choose b hb V op mem sub one using cutoffs f A
    (fun i => mem_interior_iff_mem_nhds.mp (ham i)) (fun x h => inside (hu h))
  have cover : {x | IsCritical S f.val x} ⊆ ⋃ i, V i :=
    fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,mem _⟩
  have ok := control f b (isCompact_iUnion hac) hL
    (fun i => (hb i).trans (subset_iUnion A i)) (isOpen_iUnion op) cover values
  obtain ⟨t,⟨vals,eq,reg⟩,inj⟩ := distinct (fun i : Points S f => f.val i.val) _ ok
  let g := perturb f b t
  have localEq (i : Points S f) (x : X) (hx : x ∈ V i) : g.val x = f.val x + t i := by
    change f.val x + ∑ j, t j * (b j).val x = _
    rw [Finset.sum_eq_single i,one i x hx,mul_one]
    · intro j _ ne
      apply mul_eq_zero_of_right
      by_contra hn
      exact disjoint_left.mp (dis j.property i.property (mt Subtype.ext ne))
        (has j (hb j (subset_closure hn))).2 (has i (sub i hx)).2
    · simp
  obtain ⟨gm,crit,_⟩ := preserved (g := g) hm V op mem t localEq
    (fun _ hx h => hx (reg h))
  refine ⟨g,L,isCompact_iUnion hac,hL,eq,vals,gm,Set.ext crit,?_⟩
  intro x hx y hy e
  let i : Points S f := ⟨x,(crit x).mp hx⟩
  let j : Points S f := ⟨y,(crit y).mp hy⟩
  exact congrArg Subtype.val (inj (a₁ := i) (a₂ := j)
    ((localEq i _ (mem i)).symm.trans (e.trans (localEq j _ (mem j)))))

end Perturb

theorem Height.criticalValue (H : Height C) {x} (hx : IsCritical C.W.smooth H.h x) :
    H.h x ∈ Ioo (0:ℝ) 1 := by
  have h := H.interior x hx
  rw [← C.ends,← H.bottom,← H.top] at h
  exact ⟨lt_of_le_of_ne (H.bounds x).1 (fun e => h (.inl e.symm)),
    lt_of_le_of_ne (H.bounds x).2 (fun e => h (.inr e))⟩

/-- Regular cuts may be chosen with arbitrarily small critical slabs,
without requiring compactness of the levels after deleting the side. -/
theorem Height.filtration (H : Height C) (bound : C.W.X → ℝ)
    (pos : ∀ x, IsCritical C.W.smooth H.h x → 0 < bound x) :
    ∃ l : List (C.W.X × ℕ), (l.map Prod.fst).Nodup ∧
      (∀ x, x ∈ l.map Prod.fst ↔ IsCritical C.W.smooth H.h x) ∧
      MorseFilter.Steps C.W.smooth H.h bound 1 0 l :=
  JointTopology.MorseFilter.build H.morse ⟨H.finite,H.distinct⟩
    (fun _ h => (H.criticalValue h).2) pos {x | IsCritical C.W.smooth H.h x}
    0 zero_lt_one (fun x => ⟨fun h => ⟨h,(H.bounds x).1⟩,And.left⟩)
    (fun _ h => (H.criticalValue h).1)


/-- Initial scalar extension, before perturbation. -/
structure Prescribed (C : Region.{u} d) (f : C.W.X → ℝ) (r : Radius) : Prop where
  smooth : IsSmoothReal C.W.smooth f
  interior : MapsTo f (boundary C.W.smooth)ᶜ (Ioo 0 1)
  boundaryRegular : ∀ x ∈ boundary C.W.smooth, ¬ IsCritical C.W.smooth f x
  left : ∀ p, p.2.val < r.val → f (C.left.j p) = p.2.val
  right : ∀ p, p.2.val < r.val → f (C.right.j p) = 1 - p.2.val
  side : ∀ p, p.1.2.val < r.val →
    f (C.side p) = p.2.val ∧ ¬ IsCritical C.W.smooth f (C.side p)

variable {f : C.W.X → ℝ} {r : Radius}

theorem Prescribed.faces (h : Prescribed C f r) :
    (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ level f 0 = range C.lo ∧ level f 1 = range C.hi := by
  have l (x) : f (C.lo x) = 0 := by
    rw [← C.left.base x]
    exact h.left _ r.property.1
  have u (x) : f (C.hi x) = 1 := by
    rw [← C.right.base x]
    exact (h.right _ r.property.1).trans (sub_zero _)
  have cases' (x) : x ∈ range C.lo ∨ x ∈ range C.hi ∨ f x ∈ Ioo (0:ℝ) 1 := by
    by_cases hx : x ∈ boundary C.W.smooth
    · rw [← C.ends] at hx
      exact hx.imp_right Or.inl
    exact .inr (.inr (h.interior hx))
  refine ⟨fun x => ?_,Set.ext fun x => ⟨fun hx => ?_,?_⟩,Set.ext fun x => ⟨fun hx => ?_,?_⟩⟩
  · rcases cases' x with ⟨y,rfl⟩|⟨y,rfl⟩|hi
    · rw [l]; exact left_mem_Icc.mpr zero_le_one
    · rw [u]; exact right_mem_Icc.mpr zero_le_one
    exact Ioo_subset_Icc_self hi
  · change f x = 0 at hx
    rcases cases' x with lo|⟨y,rfl⟩|hi
    · exact lo
    · exact (one_ne_zero ((u y).symm.trans hx)).elim
    exact (hi.1.ne hx.symm).elim
  · rintro ⟨y,rfl⟩; exact l y
  · change f x = 1 at hx
    rcases cases' x with ⟨y,rfl⟩|top|hi
    · exact (zero_ne_one ((l y).symm.trans hx)).elim
    · exact top
    exact (hi.2.ne hx).elim
  · rintro ⟨y,rfl⟩; exact u y

/-- The side controls escape. A positive gap in the original height on
the compact supports protects uniform strips even on the noncompact ends. -/
theorem Prescribed.improve (h : Prescribed C f r) :
    ∃ (g : C.W.X → ℝ) (s : Radius), s.val ≤ r.val ∧ Prescribed C g s ∧
      IsMorse C.W.smooth g ∧ MorseFilter.Separated C.W.smooth g ∧
      ∃ L : Set C.W.X, IsCompact L ∧ L ⊆ (boundary C.W.smooth)ᶜ ∧ EqOn g f Lᶜ := by
  let U := (boundary C.W.smooth)ᶜ
  have ho : IsOpen U := (isClosed_intrinsicBoundary C.W.smooth).isOpen_compl
  have crit : {x | IsCritical C.W.smooth f x} ⊆ U :=
    fun x hx hb => h.boundaryRegular x hb hx
  have hc : IsCompact {x | IsCritical C.W.smooth f x} := by
    apply (C.compact r).of_isClosed_subset (criticalClosed (S := C.W.smooth) ⟨f,h.smooth⟩)
    rintro _ hx ⟨p,hp,rfl⟩
    exact (h.side p hp).2 hx
  obtain ⟨g,K,hK,ku,eqg,vg,mg,fin,cg⟩ :=
    perturbInterior (S := C.W.smooth) ⟨f,h.smooth⟩ ho Subset.rfl h.interior hc crit
  obtain ⟨j,T,hT,tu,eqj,vj,mj,cj,inj⟩ := separateInterior g ho Subset.rfl vg mg fin cg
  let L := K ∪ T
  have hl : IsCompact L := hK.union hT
  have sub : L ⊆ U := union_subset ku tu
  have eq : EqOn j.val f Lᶜ := fun _ hx =>
    (eqj (fun ht => hx (.inr ht))).trans (eqg (fun hk => hx (.inl hk)))
  have cf := JointTopology.MorseFilter.cont h.smooth
  obtain ⟨a,ha,la⟩ := JointTopology.MorseFilter.gap hl cf (fun _ hx => (h.interior (sub hx)).1)
  obtain ⟨b,hb,lb⟩ := JointTopology.MorseFilter.gap hl
    ((continuous_const (y := (1:ℝ))).sub cf) (fun _ hx => sub_pos.mpr (h.interior (sub hx)).2)
  obtain ⟨w,hw⟩ := C.escape L hl
  obtain ⟨v,hv,small⟩ := exists_between (lt_min r.property.1 (lt_min w.property.1 (lt_min ha hb)))
  simp only [lt_min_iff] at small
  obtain ⟨vr,vw,va,vb⟩ := small
  let s : Radius := ⟨v,hv,vr.trans r.property.2⟩
  have reg (x) (hx : x ∉ L) (old : ¬ IsCritical C.W.smooth f x) :
      ¬ IsCritical C.W.smooth j.val x := by
    let := C.W.smooth.topologicalManifold.hausdorff
    rintro ⟨c,G,hG⟩
    have e : ∀ᶠ y in 𝓝 x, f y = j.val y + 0 := by
      filter_upwards [hl.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [eq hy,add_zero]
    exact old ⟨_,_,(translate e hG).1⟩
  refine ⟨j.val,s,vr.le,⟨j.property,vj,fun x hx =>
    reg x (fun m => sub m hx) (h.boundaryRegular x hx),?_,?_,?_⟩,
    mj,⟨cj.symm ▸ fin,inj⟩,L,hl,sub,eq⟩
  · intro p hp
    have e := h.left p (lt_trans hp vr)
    exact (eq (fun m => (lt_trans hp va).not_ge ((la _ m).trans_eq e))).trans e
  · intro p hp
    have e := h.right p (lt_trans hp vr)
    refine (eq (fun m => (lt_trans hp vb).not_ge ?_)).trans e
    simpa [e] using lb _ m
  · intro p hp
    have ne := hw p (lt_trans hp vw)
    obtain ⟨e,o⟩ := h.side p (lt_trans hp vr)
    exact ⟨(eq ne).trans e,reg _ ne o⟩


/-- Restrict the slab product chart to a constant time slice. -/
private theorem slice (H : Height C) (ha : 0 ≤ a) (hb : b ≤ 1)
    (reg : regular C H.h a b) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    Continuous (fun x : level H.h t => H.flow.move x.val s) ∧
    ∀ z, matchesAt (plotsOn C (level H.h t)) (charts C.W.smooth)
      (fun x : level H.h t => H.flow.move x.val s) z := by
  obtain ⟨emb,_,smooth⟩ := (H.flow.travel a b ha hb reg).2 t ht
  let i := fun x : level H.h t => (x, (⟨s,hs⟩ : Icc a b))
  have ci : Continuous i := continuous_id.prodMk continuous_const
  refine ⟨emb.continuous.comp ci,?_⟩
  intro z n U f x e
  refine Iff.trans ?_ (smooth (i z) n U (i ∘ f) x (congrArg i e))
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => s,
    contDiffOn_const,Filter.EventuallyEq.rfl⟩,And.left⟩

/-- Restricting a diffeomorphism to a framed wall retains the entire disk
parametrization, including its rim. -/
theorem Carries.of_matchesAt {L M : Set C.W.X} {g : L ≃ₜ M}
    (sm : ∀ z, matchesAt (plotsOn C L) (plotsOn C M) g z) : Carries C L M g := by
  refine ⟨sm,?_⟩
  intro i j e he
  refine ⟨g.isEmbedding.comp he.1,?_⟩
  intro z n U f x hx
  exact (he.2 z n U f x hx).trans (sm (e z) n U (e ∘ f) x (congrArg e hx))

theorem Carries.symm {L M : Set C.W.X} {g : L ≃ₜ M} (h : Carries C L M g) :
    Carries C M L g.symm := by
  apply Carries.of_matchesAt
  intro z n U f x _
  have e := h.1 _ n U (g.symm ∘ f) x rfl
  rw [← Function.comp_assoc,Homeomorph.self_comp_symm,Function.id_comp] at e
  exact e.symm

/-- The ambient motion at any time transports all the framed attachments
on this level together. -/
theorem Isotopy.carries (F : Isotopy H b) (t : unitInterval) :
    ∃ g : level H.h b ≃ₜ level H.h b, Carries C _ _ g ∧ ∀ x, g x = F.move (x,t) := by
  have cont (G : Isotopy H b) : Continuous (fun x => G.move (x,t)) :=
    G.smooth.2.1.continuous.fst.comp (continuous_id.prodMk continuous_const)
  let g : level H.h b ≃ₜ level H.h b :=
    { toFun x := F.move (x,t)
      invFun x := (Batching.reverseIso F).move (x,t)
      left_inv x := Batching.undoIso F x t
      right_inv x := Batching.redoIso F x t
      continuous_toFun := cont F
      continuous_invFun := cont _ }
  refine ⟨g,Carries.of_matchesAt ?_,fun _ => rfl⟩
  intro z n U f x hx
  have vert : ambient Subtype.val U (fun _ => t) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => t.val,contDiffOn_const,EventuallyEq.rfl⟩
  have h := F.smooth.2.2 (z,t) n U (fun y => (f y,t)) x (Prod.ext hx rfl)
  exact ⟨fun l => (h.mp ⟨l,vert⟩).1,fun r => (h.mpr ⟨r,vert⟩).1⟩

theorem transport : transportType.{u} := by
  intro d C H a b ha ab hb reg
  have l : a ∈ Icc a b := ⟨le_rfl,ab⟩
  have r : b ∈ Icc a b := ⟨ab,le_rfl⟩
  have mem {t} (ht : t ∈ Icc a b) (x : level H.h t) : x.val ∈ slab H.h a b :=
    show H.h x.val ∈ Icc a b from (show H.h x.val = t from x.property).symm ▸ ht
  have travel := (H.flow.travel a b ha hb reg).1
  let move (t s : ℝ) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (x : level H.h t) :
      level H.h s := ⟨_,(travel _ (mem ht x) s hs).1⟩
  have inv (t s : ℝ) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (x : level H.h t) :
      move s t hs ht (move t s ht hs x) = x := by
    apply Subtype.ext
    refine ((travel _ (mem ht x) s hs).2 t ht).trans ?_
    exact (congrArg (H.flow.move x.val) (show H.h x.val = t from x.property).symm).trans
      (H.flow.stay _)
  let g : level H.h b ≃ₜ level H.h a :=
    { toFun := move b a r l
      invFun := move a b l r
      left_inv := inv b a r l
      right_inv := inv a b l r
      continuous_toFun := (slice H ha hb reg r l).1.subtype_mk _
      continuous_invFun := (slice H ha hb reg l r).1.subtype_mk _ }
  have sm : ∀ z, matchesAt (plotsOn C (level H.h b)) (plotsOn C (level H.h a)) g z :=
    (slice H ha hb reg r l).2
  refine ⟨g,Carries.of_matchesAt sm,fun _ => rfl,H.width,?_⟩
  intro p hp s t hs _ x hx
  change H.flow.move x.val a = _
  rw [hx,← hs]
  exact (H.side p hp t).2.2 s


section Reverse
open private JointTopology.Surgery.reflectCritical from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2
open JointTopology.Surgery

def Height.down (H : Height C) (x : C.W.X) := 1 - H.h x

theorem Height.downCrit (H : Height C) (x : C.W.X) :
    IsCritical C.W.smooth H.down x ↔ IsCritical C.W.smooth H.h x := by
  refine Iff.trans ?_ (JointTopology.Surgery.reflectCritical (h := H.h))
  constructor
  · rintro ⟨c,g,h⟩
    exact ⟨_,_,(translate (H := -H.h) (r := -1)
      (Eventually.of_forall fun y => by simp [down]; ring) h).1⟩
  · rintro ⟨c,g,h⟩
    exact ⟨_,_,(translate (H := H.down) (r := 1)
      (Eventually.of_forall fun y => by simp [down]; ring) h).1⟩

theorem Height.downMorse (H : Height C) : IsMorse C.W.smooth H.down := by
  have hm := reflectMorse H.morse
  constructor
  · intro p
    obtain ⟨hc,hs⟩ := H.morse.1 p
    refine ⟨(continuousAt_const (y := (1 : Fin 1 → ℝ))).sub hc,?_⟩
    intro c hC hp
    obtain ⟨U,ho,hx,g,hg,he⟩ := hs c hC hp
    exact ⟨U,ho,hx,fun z => (1 : Fin 1 → ℝ) - g z,contDiffOn_const.sub hg,
      he.mono fun _ hy => congrArg (fun v : Fin 1 → ℝ => 1 - v) hy⟩
  · intro p hp
    obtain ⟨c,g,T,hg,hn⟩ := hm.2 p (JointTopology.Surgery.reflectCritical.mpr ((H.downCrit p).mp hp))
    obtain ⟨h,e⟩ := translate (H := H.down) (r := 1)
      (Eventually.of_forall fun y => by simp [down]; ring) hg.1
    exact ⟨_,_,T,⟨h,hg.2.trans e.symm⟩,hn⟩

theorem Height.downIndex (H : Height C) (x : C.W.X)
    (hi : HasIndex C.W.smooth H.h x k) (hd : k + q = d+1) :
    HasIndex C.W.smooth H.down x q := by
  obtain ⟨c,g,T,hg,hn⟩ := reflectIndex H.morse hi hd
  obtain ⟨h,e⟩ := translate (H := H.down) (r := 1)
    (Eventually.of_forall fun y => by simp [down]; ring) hg.1
  exact ⟨_,_,T,⟨h,hg.2.trans e.symm⟩,hn⟩

private def revTime (a b : ℝ) : Icc a b ≃ₜ Icc (1-b) (1-a) where
  toFun x := ⟨1-x.val,sub_le_sub_left x.property.2 _,sub_le_sub_left x.property.1 _⟩
  invFun x := ⟨1-x.val,by have := x.property.2; linarith,by have := x.property.1; linarith⟩
  left_inv _ := Subtype.ext (sub_sub_cancel _ _)
  right_inv _ := Subtype.ext (sub_sub_cancel _ _)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem revPlot {n : ℕ} {s : Set (ModelData.Euclidean n)}
    (g : s → Icc a b) (x : s) :
    ambient Subtype.val s g x ↔ ambient Subtype.val s (revTime a b ∘ g) x := by
  constructor
  · rintro ⟨U,o,m,F,h,e⟩
    refine ⟨U,o,m,fun y => 1 - F y,contDiffOn_const.sub h,?_⟩
    filter_upwards [e] with y hy
    exact congrArg (fun z : ℝ => 1 - z) hy
  · rintro ⟨U,o,m,F,h,e⟩
    refine ⟨U,o,m,fun y => 1 - F y,contDiffOn_const.sub h,?_⟩
    filter_upwards [e] with y hy
    change F y.val = 1 - (g y).val at hy
    change 1 - F y.val = (g y).val
    rw [hy, sub_sub_cancel]

theorem Height.downSlab (H : Height C) (a b : ℝ) :
    slab H.down a b = slab H.h (1-b) (1-a) := by
  ext x
  change 1-H.h x ∈ Icc a b ↔ H.h x ∈ Icc _ _
  simp only [mem_Icc]; constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

theorem Height.downLevel (H : Height C) (a : ℝ) :
    level H.down a = level H.h (1-a) := by
  ext x
  change 1-H.h x = a ↔ H.h x = 1-a
  constructor <;> intro h <;> linarith


def Height.downFlow (H : Height C) : Flow C.reverse H.down where
  move x t := H.flow.move x (1-t)
  stay x := by simp [down]; exact H.flow.stay x
  travel a b ha hb reg := by
    have old : regular C H.h (1-b) (1-a) := by
      intro x hx h
      exact reg x (H.downSlab a b ▸ hx) ((H.downCrit x).mpr h)
    obtain ⟨tr,emb⟩ := H.flow.travel _ _ (sub_nonneg.mpr hb) (sub_le_self _ ha) old
    have tm (t) (ht : t ∈ Icc a b) : 1-t ∈ Icc (1-b) (1-a) :=
      ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
    constructor
    · intro x hx t ht
      obtain ⟨eq,m⟩ := tr x (by rw [← H.downSlab]; exact hx) _ (tm t ht)
      exact ⟨(congrArg (fun y : ℝ => 1-y) eq).trans (sub_sub_cancel _ _),
        fun s hs => m _ (tm s hs)⟩
    intro t ht
    erw [H.downLevel,H.downSlab]
    obtain ⟨e,r,h⟩ := emb _ (tm t ht)
    let j := (Homeomorph.refl (level H.h (1-t))).prodCongr (revTime a b)
    refine ⟨e.comp j.isEmbedding,?_,?_⟩
    · exact (Function.Surjective.range_comp j.surjective _).trans r
    intro z n U g x he
    exact (and_congr_right fun _ => revPlot (Prod.snd ∘ g) x).trans
      (h (j z) n U (j ∘ g) x (congrArg j he))

def Height.reverse (H : Height C) : Height C.reverse where
  h := H.down
  morse := H.downMorse
  bounds x := Icc.mem_iff_one_sub_mem.mp (H.bounds x)
  bottom := (H.downLevel 0).trans (by rw [sub_zero]; exact H.top)
  top := (H.downLevel 1).trans (by rw [sub_self]; exact H.bottom)
  finite := by
    apply H.finite.subset
    exact fun x h => (H.downCrit x).mp h
  distinct := fun x hx y hy h => H.distinct ((H.downCrit x).mp hx) ((H.downCrit y).mp hy)
    (sub_right_injective h)
  interior x h := H.interior x ((H.downCrit x).mp h)
  flow := H.downFlow
  width := H.width
  ends t ht := by
    obtain ⟨l,r⟩ := H.ends t ht
    constructor
    · intro x s hs
      obtain ⟨e,h⟩ := r x s hs
      exact ⟨(congrArg (fun z : ℝ => 1-z) e).trans (sub_sub_cancel _ _),h⟩
    intro x s hs
    obtain ⟨e,h⟩ := l x s hs
    refine ⟨congrArg (fun z : ℝ => 1-z) e,?_⟩
    change H.flow.move (C.lo x) (1-(1-s.val)) = _
    rw [sub_sub_cancel]; exact h
  side p hp t := by
    obtain ⟨e,h,m⟩ := H.side p hp (unitInterval.symm t)
    exact ⟨(congrArg (fun z : ℝ => 1-z) e).trans (sub_sub_cancel _ _),
      fun hx => h ((H.downCrit _).mp hx),fun s => m (unitInterval.symm s)⟩

end Reverse

open QuadraticData JointTopology.Surgery
namespace Piece
variable (P : Piece H a b k q)

abbrev lower := Exchange.Base P
abbrev upper := ↥(level H.h b \ P.free '' {p | ‖p.2.val‖ < 1})
abbrev finish := Exchange.finish P

/-- A rim point has the same exterior label at the two ends of the slab. -/
def rimBase (u : Rim k q) : P.lower :=
  ⟨P.foot (rim u),P.left.2.1 (mem_range_self _),by
    rintro ⟨v,hv,ev⟩
    have := P.left.1.injective ev
    subst v
    exact (not_lt_of_ge u.2.property.ge) hv⟩

theorem seam (x : P.lower) (u : Rim k q) :
    P.finish x = P.free (rim u.swap) ↔ x.val = P.foot (rim u) := by
  refine ⟨fun h => ?_,Exchange.onSeam P x u⟩
  have e : P.outer (x,Exchange.last P) = P.outer (P.rimBase u,Exchange.last P) :=
    h.trans (Exchange.onSeam P (P.rimBase u) u rfl).symm
  exact congrArg (fun p => p.1.val) (P.exterior.1.injective e)

theorem finish_mem (x : P.lower) : P.finish x ∈
    level H.h b \ P.free '' {p | ‖p.2.val‖ < 1} := by
  refine ⟨P.height _,?_⟩
  rintro ⟨p,hp,e⟩
  obtain ⟨z,_,h⟩ := P.high p
  obtain ⟨u,_,hu⟩ := (P.meet z (x,⟨b,P.interval.2.1.le,le_rfl⟩)).mp (h.trans e)
  have eq := P.right.1.injective (e.trans ((P.seam x u).mpr hu))
  subst p
  exact (not_lt_of_ge u.1.property.ge) hp

theorem finish_surj (y : P.upper) : ∃ x, P.finish x = y.val := by
  by_cases m : y.val ∈ range P.free
  · obtain ⟨p,hp⟩ := m
    have norm : ‖p.2.val‖ = 1 := le_antisymm p.2.property (le_of_not_gt fun lt =>
      y.property.2 ⟨p,lt,hp⟩)
    let u : Rim k q := (⟨p.2.val,norm⟩,p.1)
    exact ⟨P.rimBase u,((P.seam _ u).mpr rfl).trans hp⟩
  obtain ⟨x,_,e⟩ := Exchange.liftTop P y.property.1 m
  exact ⟨x,e⟩

end Piece

namespace Piece
variable (P : Piece H a b k q)

abbrev back := ↥(level H.reverse.h (1-b) \ P.free '' {p | ‖p.2.val‖ < 1})

private theorem liftBack (x : P.lower) : P.finish x ∈
    level H.reverse.h (1-b) \ P.free '' {p | ‖p.2.val‖ < 1} :=
  ⟨congrArg (fun v : ℝ => 1-v) (show H.h (P.finish x) = b from (P.finish_mem x).1),
    (P.finish_mem x).2⟩

private theorem backOnto (y : P.back) : ∃ x, P.finish x = y.val :=
  P.finish_surj ⟨y.val,sub_right_injective (show 1-H.h y.val = 1-b from y.property.1),
    y.property.2⟩

def rebase : P.lower ≃ₜ P.back where
  toFun x := ⟨P.finish x,P.liftBack x⟩
  invFun y := (P.backOnto y).choose
  left_inv x := congrArg Prod.fst (P.exterior.1.injective
    (show P.outer ((P.backOnto ⟨_,P.liftBack x⟩).choose,⟨b,P.interval.2.1.le,le_rfl⟩) =
      P.outer (x,⟨b,P.interval.2.1.le,le_rfl⟩) from (P.backOnto _).choose_spec))
  right_inv y := Subtype.ext (P.backOnto y).choose_spec
  continuous_toFun := (P.exterior.1.continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun y : P.back =>
        ((P.backOnto y).choose,(⟨b,P.interval.2.1.le,le_rfl⟩ : Icc a b))) :=
      P.exterior.1.isInducing.continuous_iff.mpr
        ((show Continuous (fun y : P.back => y.val) from continuous_subtype_val).congr fun y => (P.backOnto y).choose_spec.symm)
    exact h.fst

theorem inv_finish (y : P.back) : P.finish (P.rebase.symm y) = y.val :=
  congrArg Subtype.val (P.rebase.apply_symm_apply y)

theorem rebasePlot {n : ℕ} {s : Set (ModelData.Euclidean n)}
    (g : s → P.lower) (x : s) :
    charts C.W.smooth s (Subtype.val ∘ g) x ↔ charts C.W.smooth s (P.finish ∘ g) x := by
  let i := fun y : s => (g y,(⟨b,P.interval.2.1.le,le_rfl⟩ : Icc a b))
  refine Iff.trans ?_ (P.exterior.2 _ n s i x rfl)
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => b,
    contDiffOn_const,Filter.EventuallyEq.rfl⟩,And.left⟩

def revCylinder := P.rebase.symm.prodCongr (revTime a b).symm

theorem cylinderSmooth (z) : matchesAt
    (pair (plotsOn C.reverse _) (ambient Subtype.val))
    (charts C.reverse.W.smooth) (P.outer ∘ P.revCylinder) z := by
  intro n s g x hx
  refine Iff.trans ?_ (P.exterior.2 _ n s (P.revCylinder ∘ g) x rfl)
  have e := P.rebasePlot (P.rebase.symm ∘ Prod.fst ∘ g) x
  have eq : P.finish ∘ (P.rebase.symm ∘ Prod.fst ∘ g) = Subtype.val ∘ Prod.fst ∘ g :=
    funext fun y => P.inv_finish _
  rw [eq] at e
  have t := revPlot ((revTime a b).symm ∘ Prod.snd ∘ g) x
  rw [show revTime a b ∘ ((revTime a b).symm ∘ Prod.snd ∘ g) = Prod.snd ∘ g from funext fun y => (revTime a b).apply_symm_apply _] at t
  exact and_congr e.symm t.symm

theorem rim_equiv (y : P.back) (u : Rim k q) :
    (P.rebase.symm y).val = P.foot (rim u) ↔ y.val = P.free (rim u.swap) := by
  rw [← P.seam,P.inv_finish]; rfl


private theorem revMeet (z : block q k P.size) (p : P.back × Icc (1-b) (1-a)) :
    P.inner (blockExchange q k P.size z) = P.outer (P.revCylinder p) ↔
    ∃ u : Rim q k, z.val = recover (dirs u,2*(p.2.val-(1-b))/((1-a)-(1-b))-1,P.size) ∧
      p.1.val = P.free (rim u) := by
  rw [P.meet]
  let t := 2*(p.2.val-(1-b))/((1-a)-(1-b))-1
  have e : 2*((P.revCylinder p).2.val-a)/(b-a)-1 = -t := by
    change 2*(1-p.2.val-a)/(b-a)-1 = _
    unfold t
    rw [show 1-a-(1-b) = b-a by ring]
    have h := sub_ne_zero.mpr P.interval.2.1.ne'
    field_simp
    ring
  rw [e]
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨u.swap,?_,(P.rim_equiv _ u).mp h⟩
    change z.val.swap = recover (dirs u,-t,P.size) at hu
    simpa [recover,dirs,t] using congrArg Prod.swap hu
  · rintro ⟨u,hu,h⟩
    refine ⟨u.swap,?_,(P.rim_equiv _ u.swap).mpr h⟩
    change z.val.swap = recover (dirs u.swap,-t,P.size)
    simp [hu,recover,dirs,t]

private theorem revFixed : ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
    ∀ t : unitInterval, t.val ∈ Icc (1-b) (1-a) →
      C.reverse.side (p,t) ∉ range (P.inner ∘ blockExchange q k P.size) ∧
        ∃ z, P.outer (P.revCylinder z) = C.reverse.side (p,t) ∧
          ∀ s : unitInterval, s.val = 1-b → z.1.val = C.reverse.side (p,s) := by
  obtain ⟨r,h⟩ := P.fixed
  refine ⟨⟨min r.val H.width.val,lt_min r.property.1 H.width.property.1,(min_le_left _ _).trans_lt r.property.2⟩,fun p hp t ht => ?_⟩
  obtain ⟨hp,hwid⟩ := lt_min_iff.mp (show p.2.val < min r.val H.width.val from hp)
  have m : (unitInterval.symm t).val ∈ Icc a b := by
    rw [unitInterval.coe_symm_eq]
    obtain ⟨l,u⟩ := ht
    constructor <;> linarith
  obtain ⟨ne,z,hz,hs⟩ := h p hp _ m
  refine ⟨fun ⟨w,hw⟩ => ne ⟨_,hw⟩,P.revCylinder.symm z,by rw [Homeomorph.apply_symm_apply]; exact hz,?_⟩
  intro s e
  have es : (unitInterval.symm s).val = b := by rw [unitInterval.coe_symm_eq,e,sub_sub_cancel]
  obtain ⟨_,w,hw,hw'⟩ := h p hp (unitInterval.symm s) (es.symm ▸
    (show b ∈ Icc a b from ⟨P.interval.2.1.le,le_rfl⟩))
  let lo : unitInterval := ⟨a,P.interval.1,P.interval.2.1.le.trans P.interval.2.2⟩
  have ew : w.2.val = b := (P.height w).symm.trans ((congrArg H.h hw).trans
    ((H.side p hwid _).1.trans es))
  have eq : (z.1,(⟨b,P.interval.2.1.le,le_rfl⟩ : Icc a b)) = w :=
    Prod.ext (Subtype.ext ((hs lo rfl).trans (hw' lo rfl).symm)) (Subtype.ext ew.symm)
  change P.outer (z.1,⟨b,P.interval.2.1.le,le_rfl⟩) = _
  rw [eq]; exact hw

end Piece

namespace Piece
variable (P : Piece H a b k q)

def reverse : Piece H.reverse (1-b) (1-a) q k where
  dim := (Nat.add_comm _ _).trans P.dim
  interval := ⟨sub_nonneg.mpr P.interval.2.2,sub_lt_sub_left P.interval.2.1 _,
    sub_le_self _ P.interval.1⟩
  size := P.size
  pos := P.pos
  inner := P.inner ∘ blockExchange q k P.size
  emb := P.emb.comp (blockExchange q k P.size).isEmbedding
  smooth := by
    intro z n s g x hx
    refine Iff.trans ?_ (P.smooth _ n s (blockExchange q k P.size ∘ g) x rfl)
    change ambient (fun p => (p.val.1,p.val.2)) s g x ↔
      ambient (fun p => (p.val.2,p.val.1)) s g x
    rw [Quadratic.ambientPair,Quadratic.ambientPair,and_comm]
  time z := by
    change 1 - H.h (P.inner _) = _
    rw [P.time]
    change 1 - (a+(b-a)*((QuadraticData.f z.val.swap+1)/2)) = _
    simp only [QuadraticData.f,Prod.fst_swap,Prod.snd_swap]
    ring
  foot := P.free
  free := P.foot
  low p := by
    obtain ⟨z,h,e⟩ := P.high p
    exact ⟨blockExchange k q _ z, (congrArg Prod.swap h).trans rfl,e⟩
  high p := by
    obtain ⟨z,h,e⟩ := P.low p
    exact ⟨blockExchange k q _ z,congrArg Prod.swap h,e⟩
  left := ⟨P.right.1,fun _ hx => congrArg (fun v : ℝ => 1-v)
    (show H.h _ = b from P.right.2.1 hx),P.right.2.2⟩
  right := ⟨P.left.1,fun _ hx => congrArg (fun v : ℝ => 1-v)
    (show H.h _ = a from P.left.2.1 hx),P.left.2.2⟩
  critical := by
    obtain ⟨z,h,i,m⟩ := P.critical
    refine ⟨blockExchange k q _ z,congrArg Prod.swap h,H.downIndex _ i P.dim,?_⟩
    intro x hx
    change x ∈ slab H.down (1-b) (1-a) at hx
    rw [H.downSlab,sub_sub_cancel,sub_sub_cancel] at hx
    exact (H.downCrit x).trans (m x hx)
  outer := P.outer ∘ P.revCylinder
  exterior := ⟨P.exterior.1.comp P.revCylinder.isEmbedding,P.cylinderSmooth⟩
  start p hp := by
    have e : (P.revCylinder p).2 = (⟨b,P.interval.2.1.le,le_rfl⟩ : Icc a b) := by
      apply Subtype.ext
      change 1-p.2.val = b
      rw [hp,sub_sub_cancel]
    have E : P.revCylinder p = (P.rebase.symm p.1,⟨b,P.interval.2.1.le,le_rfl⟩) := Prod.ext rfl e
    exact (congrArg P.outer E).trans (P.inv_finish p.1)
  height p := by
    change 1 - H.h (P.outer (P.revCylinder p)) = _
    rw [P.height]
    exact sub_sub_cancel _ _
  cover := by
    change range (P.inner ∘ blockExchange q k P.size) ∪ range (P.outer ∘ P.revCylinder) =
      slab H.down (1-b) (1-a)
    rw [(blockExchange q k P.size).surjective.range_comp,P.revCylinder.surjective.range_comp,
      H.downSlab,sub_sub_cancel,sub_sub_cancel,P.cover]
  meet := P.revMeet
  fixed := P.revFixed

theorem reverseGraph (x y : C.W.X) : P.reverse.graph x y ↔ P.graph y x := by
  constructor
  · rintro ⟨hx,hy,⟨v,t⟩,rfl,ht,rfl⟩
    have e : (P.revCylinder (v,t)).2.val = a := by
      change 1-t.val = a
      change t.val = 1-a at ht
      rw [ht,sub_sub_cancel]
    have ey := P.start _ e
    refine ⟨hy,hx,(P.rebase.symm v,⟨b,P.interval.2.1.le,le_rfl⟩),ey.symm,rfl,P.inv_finish v⟩
  · rintro ⟨hy,hx,⟨w,t⟩,rfl,ht,rfl⟩
    change t.val = b at ht
    have : t = (⟨b,P.interval.2.1.le,le_rfl⟩ : Icc a b) := Subtype.ext ht
    subst t
    let s : Icc a b := ⟨a,le_rfl,P.interval.2.1.le⟩
    refine ⟨hx,hy,P.revCylinder.symm (w,s),rfl,rfl,?_⟩
    change P.outer (P.revCylinder (P.revCylinder.symm (w,s))) = w.val
    rw [Homeomorph.apply_symm_apply]; exact P.start _ rfl

end Piece

theorem Batch.reverse {n g} (h : Batch H k a b n g) :
    ∃ j, Batch H.reverse (d+1-k) (1-b) (1-a) n j ∧ ∀ x y, j x y ↔ g y x := by
  induction h with
  | @single a b q P =>
    have hd := P.dim
    rw [show d+1-k = q by omega]
    exact ⟨_,.single P.reverse,P.reverseGraph⟩
  | @join a b c n m g j L R apart il ir =>
    obtain ⟨g',l,eg⟩ := il
    obtain ⟨j',r,ej⟩ := ir
    rw [Nat.add_comm n m]
    refine ⟨_,.join r l ?_,?_⟩
    · intro y hy
      have e : H.h y = b := sub_right_injective (show 1-H.h y = 1-b from hy)
      rcases apart y e with ⟨x,hx⟩|⟨z,hz⟩
      · exact .inr ⟨x,(eg _ _).mpr hx⟩
      exact .inl ⟨z,(ej _ _).mpr hz⟩
    · intro x y
      exact exists_congr fun z => (and_congr (ej x z) (eg z y)).trans and_comm

theorem Runs.reverse (h : Runs H a b xs) :
    Runs H.reverse (1-b) (1-a) (xs.reverse.map (dual d)) := by
  induction h with
  | nil => exact .nil _
  | cons l _ ih =>
    obtain ⟨_,t,_⟩ := l.reverse
    rw [List.reverse_cons,List.map_append]
    exact ih.append (.cons t (.nil _))

theorem Presents.reverse (h : Presents H xs) :
    Presents H.reverse (xs.reverse.map (dual d)) := by
  rcases h with l|⟨rfl,h⟩
  · exact .inl (by simpa only [sub_self,sub_zero] using l.reverse)
  refine .inr ⟨rfl,?_⟩
  intro x hx e
  change x ∈ slab H.down 0 1 at hx
  rw [H.downSlab,sub_zero,sub_self] at hx
  exact h x hx ((H.downCrit x).mp e)

theorem reversal : reversalType.{u} := by
  intro d C H
  refine ⟨H.reverse,fun _ => rfl,?_,fun _ h => h.reverse⟩
  intro a b k q P
  exact ⟨P.reverse,rfl,rfl,P.reverseGraph,fun z => ⟨blockExchange k q P.size z,rfl,rfl⟩⟩

theorem Runs.bounds (h : Runs H a b xs) :
    ∀ z ∈ xs, z.1 ≤ d+1 ∧ 0 < z.2 := by
  induction h with
  | nil => simp
  | cons L _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · obtain ⟨_,_,⟨P⟩⟩ := Simultaneous.firstPiece L
      exact ⟨(Nat.le_add_right _ _).trans_eq P.dim,Batching.count L⟩
    exact ih z hz

/-- Dual indices in reverse chronology are still in strictly increasing
order. The dimension bound follows from the pieces in each batch. -/
theorem Presents.reverseOrdered (h : Presents H xs)
    (order : xs.Pairwise (fun i j => i.1 < j.1)) :
    Presents H.reverse (xs.reverse.map (dual d)) ∧
      (xs.reverse.map (dual d)).Pairwise (fun i j => i.1 < j.1) := by
  refine ⟨h.reverse,?_⟩
  rw [List.pairwise_map,List.pairwise_reverse]
  rcases h with r | ⟨rfl,_⟩
  · apply order.imp_of_mem
    intro x y _ hy xy
    have := (r.bounds y hy).1
    change d+1-y.1 < d+1-x.1
    omega
  exact .nil

theorem Piece.domain (P : Piece H a b k q) {x} (hx : x ∈ level H.h a) :
    (∃ y, P.graph x y) ↔ x ∉ range P.foot := by
  refine ⟨fun ⟨_,h⟩ => h.1,fun h => ?_⟩
  by_contra miss
  apply h
  rw [← Simultaneous.missingSingle]
  exact ⟨hx,miss⟩

theorem Piece.codomain (P : Piece H a b k q) {y} (hy : y ∈ level H.h b) :
    (∃ x, P.graph x y) ↔ y ∉ range P.free := by
  have m : y ∈ level H.reverse.h (1-b) :=
    congrArg (fun v : ℝ => 1-v) (show H.h y = b from hy)
  exact (exists_congr fun x => (P.reverseGraph y x).symm).trans (P.reverse.domain m)

open Simultaneous.Avoidance in
/-- Extend the free face across its rim even at the outgoing boundary.
Extend on an interior regular slice and transport the chart back. -/
private theorem Piece.extendFree (P : Piece H a b k q) :
    Nonempty (Extended H b P.free) := by
  obtain ⟨t,lt,tb⟩ := exists_between (show (a+b)/2 < b by linarith [P.interval.2.1])
  have at' : a < t := by linarith [P.interval.2.1]
  have tp := P.interval.1.trans_lt at'
  have reg := Exchange.regularSide P at'.le (le_refl b) (fun h => lt.not_ge h.1)
  obtain ⟨g,hg,_⟩ := transport H tp.le tb.le P.interval.2.2 reg
  let w : Wall q k → level H.h b := fun p => ⟨P.free p,P.right.2.1 (mem_range_self _)⟩
  have fr : Framed C _ w := ⟨IsEmbedding.subtypeVal.of_comp_iff.mp P.right.1,P.right.2.2⟩
  have moved := hg.2 w fr
  obtain ⟨_,_,⟨B⟩⟩ := bandExists H ⟨tp,tb.trans_le P.interval.2.2⟩
    (fun x hx => reg x ⟨le_of_eq (Eq.symm hx),(le_of_eq hx).trans tb.le⟩)
  obtain ⟨D,_⟩ := extendWall B (w := Subtype.val ∘ g ∘ w)
    ((Nat.add_comm _ _).trans P.dim) (IsEmbedding.subtypeVal.comp moved.1)
    (by rintro _ ⟨p,rfl⟩; exact (g (w p)).property) moved.2
    ∅ isClosed_empty (disjoint_empty _)
  refine ⟨⟨D.radius,D.large,g.symm ∘ D.chart,
    ⟨g.symm.isOpenEmbedding.comp D.product.1,?_⟩,?_⟩⟩
  · intro z n U f x hx
    exact (D.product.2 z n U f x hx).trans (hg.symm.1 _ n U (D.chart ∘ f) x rfl)
  intro p
  have e : D.chart (includeWall D.large p) = g (w p) := Subtype.ext (D.onWall p)
  exact congrArg Subtype.val ((congrArg g.symm e).trans (g.symm_apply_apply _))

/-- Move any compact part disjoint from the belt into the common open
exterior. No index bound is needed once the belt has been avoided. -/
theorem Piece.clearBelt (P : Piece H a b k q) {U : Set C.W.X}
    (comp : IsCompact U) (miss : ∀ v, P.free (v,Crossing.disk 0) ∉ U) :
    ∃ F : Isotopy H b, ∀ x : level H.h b, x.val ∈ U →
      ∃ y, P.graph y (F.move (x,1)).val := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere q) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Disk k) := Surgery.Radial.ballCompact
  have cp : IsCompact (P.free ⁻¹' U) := (comp.isClosed.preimage P.right.1.continuous).isCompact
  have pos (p) (hp : p ∈ P.free ⁻¹' U) : 0 < ‖p.2.val‖ := by
    refine norm_pos_iff.mpr fun zero => miss p.1 ?_
    have eq : p.2 = Crossing.disk 0 := Subtype.ext (by simpa [Crossing.disk] using zero)
    rwa [← eq]
  obtain ⟨δ,hδ,low⟩ := cp.exists_forall_le' (f := fun p : Wall q k => ‖p.2.val‖)
    (by fun_prop) pos
  obtain ⟨D⟩ := P.extendFree
  obtain ⟨F,fit⟩ := D.compress 0 (by simp) hδ
  refine ⟨F.inverse.isotopy,fun x hx => ?_⟩
  let z := F.e.symm (x,1)
  apply (P.codomain z.1.property).mpr
  intro hz
  obtain ⟨p,hp,ep⟩ := fit z.1 hz
  have t : z.2 = 1 := F.inverse.time (x,1)
  have e : F.e (z.1,1) = (x,1) := by
    rw [show (z.1,(1:unitInterval)) = z from Prod.ext rfl t.symm]
    exact F.e.apply_symm_apply _
  have ex : P.free p = x.val := ep.symm.trans (congrArg (fun v => v.1.val) e)
  rw [sub_zero] at hp
  exact hp.not_ge (low p (show P.free p ∈ U by rw [ex]; exact hx))

theorem Piece.apart_iff {i j} (P : Piece H a b k q) (Q : Piece H b c i j) :
    Disjoint (range P.free) (range Q.foot) ↔
      ∀ y ∈ level H.h b, (∃ x, P.graph x y) ∨ ∃ z, Q.graph y z := by
  constructor
  · intro dis y hy
    rw [P.codomain hy,Q.domain hy]
    exact or_iff_not_imp_left.mpr fun h => disjoint_left.mp dis (not_not.mp h)
  intro h
  apply disjoint_left.mpr
  intro y hp hq
  rcases h y (P.right.2.1 hp) with ⟨_,e⟩|⟨_,e⟩
  · exact e.2.1 hp
  exact e.1 hq

theorem Piece.merge {j} (P : Piece H a b k q) (Q : Piece H b c k j)
    (dis : Disjoint (range P.free) (range Q.foot)) :
    Batch H k a c 2 (fun x z => ∃ y, P.graph x y ∧ Q.graph y z) :=
  .join (.single P) (.single Q) ((P.apart_iff Q).mp dis)

private theorem noDirection (x : HandleData.Sphere 0) : False := by
  have h := x.property
  rw [Subsingleton.elim x.val 0,norm_zero] at h
  exact zero_ne_one h

open Crossing
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10

/-- On the middle level the isolated ball contributes exactly its belt.
Its exterior consists of the transported old level. -/
theorem Piece.ballBelt (P : Piece H a b 0 (q+1)) {y} (hy : y ∈ level H.h b) :
    y ∈ range P.inner ↔ ∃ v, P.free (v,Crossing.disk 0) = y := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Exchange.topFace P hy h
    exact ⟨p.1,(congrArg P.free (Prod.ext rfl (Subtype.ext (Subsingleton.elim _ _)) :
      (p.1,Crossing.disk 0) = p)).trans hp⟩
  rintro ⟨v,rfl⟩
  obtain ⟨z,_,e⟩ := P.high (v,Crossing.disk 0)
  exact ⟨z,e⟩

/-- The tube meets the newborn ball at one end and the old product
at the other. The derivative onto the zero normal space is automatic. -/
theorem joiningOnce (P : Piece H a b 0 (q+1)) (Q : Piece H b c 1 q)
    (i : HandleData.Sphere 1)
    (ball : ∀ p, p.1 = i → Q.foot p ∈ range P.inner)
    (old : ∀ p, p.1 ≠ i → Q.foot p ∈ range P.outer) : Once P Q := by
  obtain ⟨e,he,eq⟩ := JointTopology.Surgery.centered (k := 0) i
  have hit (v) : (∃ w, P.free (w,Crossing.disk 0) = Q.foot (v,Crossing.disk 0)) ↔
      v = e.symm 0 := by
    rw [eq,← P.ballBelt (Q.left.2.1 (mem_range_self _))]
    refine ⟨fun h => ?_,fun hv => ball _ hv⟩
    by_contra ne
    obtain ⟨z,hz⟩ := h
    obtain ⟨p,hp⟩ := old (v,Crossing.disk 0) ne
    obtain ⟨u,_⟩ := (P.meet z p).mp (hz.trans hp.symm)
    exact noDirection u.1
  refine ⟨e,he,hit,fun _ => 0,Eventually.of_forall fun u => ?_,
    fun v => ⟨0,Subsingleton.elim _ _⟩⟩
  obtain ⟨w,hw⟩ := (hit (e.symm u)).mpr (congrArg e.symm (Subsingleton.elim _ _))
  exact ⟨(w,Crossing.disk 0),hw,Subsingleton.elim _ _⟩


def Isotopy.stationary (H : Height C) (b : ℝ) : Isotopy H b where
  move := Prod.fst
  start _ := rfl
  smooth := ⟨Function.bijective_id,IsEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
  fixed := ⟨H.width,fun _ _ _ _ _ => rfl⟩

/-- Extreme indices do not require a transversality perturbation. -/
theorem avoidExtreme {i j} (P : Piece H a b k q) (Q : Piece H b c i j)
    (h : i = 0 ∨ q = 0) :
    ∃ F : Isotopy H b, ∀ p, (F.move (⟨Q.foot p,Q.left.2.1 (mem_range_self _)⟩,1)).val
      ∉ range P.free := by
  refine ⟨.stationary H b,?_⟩
  rintro p ⟨w,_⟩
  rcases h with rfl|rfl
  · exact noDirection p.1
  exact noDirection w.1

theorem Fixed.refl (H : Height C) (a b : ℝ) : Fixed H H a b :=
  ⟨univ,isOpen_univ,subset_univ _,⟨H.width,fun _ _ => mem_univ _⟩,
    fun _ _ => rfl,fun _ _ => Eventually.of_forall fun _ => rfl⟩

theorem combineEqual {n m g j} (L : Batch H k a b n g) (R : Batch H k b c m j)
    (apart : ∀ y ∈ level H.h b, (∃ x, g x y) ∨ ∃ z, j y z) :
    ∃ K : Height C, Fixed H K a c ∧ Runs K a c (swapOrMerge (k,n) (k,m)) ∧
      (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧
      (∀ ys, Runs H c 1 ys → Runs K c 1 ys) := by
  refine ⟨H,.refl _ _ _,?_,fun _ => id,fun _ => id⟩
  simp only [swapOrMerge,ite_true]
  exact .cons (.join L R apart) (.nil _)


variable {K : Height C}

/-- Reuse the common level and germ condition from disjoint exchange. -/
abbrev SameLevels (H K : Height C) (a b : ℝ) := Exchange.Preserved H K a b

theorem Piece.retain (P : Piece H a b k q) (h : SameLevels H K a b) :
    ∃ Q : Piece K a b k q, Q.foot = P.foot ∧ Q.free = P.free ∧ Q.graph = P.graph :=
  h.copyPiece P

theorem Batch.increasing {n g} (L : Batch H k a b n g) : a < b := Batching.inc L

theorem Runs.increasing (L : Runs H a b xs) : a ≤ b := by
  induction L with
  | nil => exact le_rfl
  | cons l _ r => exact l.increasing.le.trans r

theorem Batch.retain {n g} (L : Batch H k a b n g) (h : SameLevels H K a b) :
    Batch K k a b n g := (h.batches L).2

theorem Runs.retain (L : Runs H a b xs) (h : SameLevels H K a b) : Runs K a b xs :=
  h.runs L

theorem Fixed.localChange (h : Fixed H K a b)
    (sl : slab K.h a b = slab H.h a b)
    (lo : level K.h a = level H.h a) (hi : level K.h b = level H.h b) :
    Batching.LocalChange H K a b := by
  refine ⟨h,?_⟩
  obtain ⟨U,_,sub,_,eq,_⟩ := h
  intro v out
  ext x
  change K.h x = v ↔ H.h x = v
  refine ⟨fun hx => ?_,fun hx => (eq (sub (show H.h x ∉ Ioo a b by rwa [hx]))).trans hx⟩
  by_cases hx' : x ∈ slab H.h a b
  · rw [← sl] at hx'
    change K.h x ∈ Icc a b at hx'
    rw [hx] at hx'
    rcases hx'.1.eq_or_lt with e|l
    · rw [← e]
      exact (show x ∈ level H.h a by rw [← lo]; exact hx.trans e.symm)
    rcases hx'.2.eq_or_lt with e|r
    · rw [e]
      exact (show x ∈ level H.h b by rw [← hi]; exact hx.trans e)
    exact (out ⟨l,r⟩).elim
  exact (eq (sub (fun m => hx' (Ioo_subset_Icc_self m)))).symm.trans hx

theorem Fixed.outside (h : Fixed H K a b)
    (sl : slab K.h a b = slab H.h a b)
    (lo : level K.h a = level H.h a) (hi : level K.h b = level H.h b)
    {s t : ℝ} (outside : t ≤ a ∨ b ≤ s) : SameLevels H K s t :=
  (h.localChange sl lo hi).keep outside

/-- An exchange acts by the identity on the full outgoing level. This
also applies to the local changes used inside a longer sequence. -/
theorem Batching.LocalChange.carries (h : Batching.LocalChange H K a b) :
    ∃ g : level H.h b ≃ₜ level K.h b, Carries C _ _ g ∧ ∀ x, (g x).val = x.val := by
  let g := Homeomorph.setCongr (h.2 b (by simp)).symm
  exact ⟨g,Carries.of_matchesAt (fun _ _ _ _ _ _ => Iff.rfl),fun _ => rfl⟩

/-- A cancellation supported inside the slab preserves both lists of
remaining pieces. Their common levels keep the same exterior graphs. -/
theorem Fixed.retain (h : Fixed H K a b)
    (sl : slab K.h a b = slab H.h a b)
    (lo : level K.h a = level H.h a) (hi : level K.h b = level H.h b) :
    (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧
      (∀ ys, Runs H b 1 ys → Runs K b 1 ys) :=
  ⟨fun _ l => l.retain (h.outside sl lo hi (.inl le_rfl)),
   fun _ r => r.retain (h.outside sl lo hi (.inr le_rfl))⟩


namespace Extension


variable {W : Body.{u} (d+1)} {X : Type u} [TopologicalSpace X] {P : Plots X}
    {T : Set ℝ} {j : X × T → W.X}

/-- The time coordinate for either kind of strip. -/
def clock (j : X × T → W.X) : W.X → ℝ :=
  Function.extend j (fun p => p.2.val) (fun _ => 0)

theorem clock_apply (hj : IsOpenEmbedding j) (p) : clock (W := W) j (j p) = p.2.val :=
  hj.injective.extend_apply _ _ _


open private JointTopology.TraceMorse.descend from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceJoin

theorem smoothClock (hj : openProduct (pair P (ambient Subtype.val)) (charts W.smooth) j)
    (p) : PartitionData.ScalarContDiffAt ⊤ W.smooth.smoothStructure.val (clock j) (j p) := by
  apply JointTopology.TraceMorse.descend hj
  intro n s g x _ h
  rw [show clock j ∘ j = fun y => y.2.val from funext (clock_apply hj.1)]
  exact h.2

theorem vertical {f : W.X → ℝ} {φ : ℝ → ℝ} {v : ℝ}
    (hj : openProduct (pair P (ambient Subtype.val)) (charts W.smooth) j)
    (x : X) (t : T) (ht : UniqueDiffWithinAt ℝ T t.val)
    (hc : ∀ {n} (s : Set (ModelData.Euclidean n)) (y : s), P s (fun _ => x) y)
    (eq : ∀ᶠ u in 𝓝 t, f (j (x,u)) = φ u.val)
    (der : HasDerivAt φ v t.val) (ne : v ≠ 0) :
    ¬ IsCritical W.smooth f (j (x,t)) := by
  rintro ⟨c,g,⟨ca,cs,U,ou,mu,dg,e⟩,zero⟩
  let L : ℝ → ModelData.Euclidean 1 := fun r _ => r
  let s := {z : ModelData.Euclidean 1 | z 0 ∈ T}
  let a : T → s := fun u => ⟨L u.val,u.property⟩
  have dl : DifferentiableAt ℝ L t.val := by unfold L; fun_prop
  have ca' : ContinuousAt a t := IsInducing.subtypeVal.continuousAt_iff.mpr (dl.continuousAt.comp continuousAt_subtype_val)
  let γ : s → X × T := fun y => (x,⟨y.val 0,y.property⟩)
  have h := (hj.2 _ 1 s γ (a t) rfl).mp
    ⟨hc _ _,univ,isOpen_univ,mem_univ _,fun y => y 0,
      (contDiff_apply ℝ _ (0 : Fin 1)).contDiffOn,EventuallyEq.rfl⟩
  obtain ⟨V,o,m,G,dG,hG⟩ := h.2 c ca cs
  have et : (G ∘ L) t.val = (c (j (x,t))).val := hG.eq_of_nhds
  have d1 := (dg.contDiffAt (ou.mem_nhds mu)).differentiableAt (by simp)
  rw [← et] at d1 zero
  have d2 := ((dG.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).comp t.val dl
  have D := d1.hasFDerivAt.comp_hasDerivAt t.val d2.hasDerivAt
  rw [zero,zero_apply] at D
  have agree : ∀ᶠ u in 𝓝 t, (g ∘ G ∘ L) u.val = φ u.val := by
    filter_upwards [ca'.eventually hG,ca'.eventually (h.1.eventually e),eq] with u hu hv hw
    exact (congrArg g hu).trans (hv.trans hw)
  have ae : (g ∘ G ∘ L) =ᶠ[𝓝[T] t.val] φ := by
    rw [← map_nhds_subtype_val t]
    exact agree
  exact ne (ht.eq_deriv _ der.hasDerivWithinAt
    (D.hasDerivWithinAt.congr_of_eventuallyEq ae.symm agree.self_of_nhds.symm))


variable {A B : Body.{u} d} {i : A.X → W.X} {o : B.X → W.X}

theorem closedEnd (J : Collar A.smooth W i) (K : Collar B.smooth W o)
    (dis : Disjoint (range i) (range o)) (cover : range i ∪ range o = boundary W.smooth) :
    IsClosedEmbedding i := by
  have e : range i = boundary W.smooth \ range K.j := by
    rw [← cover]
    ext y
    constructor
    · intro h
      refine ⟨Or.inl h,?_⟩
      rintro ⟨⟨x,t⟩,rfl⟩
      have ht := (K.inward (x,t)).mp (cover ▸ (show K.j (x,t) ∈ range i ∪ range o from .inl h))
      have : t = (⟨0,le_rfl,K.pos⟩ : Ico (0:ℝ) K.width) := Subtype.ext ht
      subst t
      exact disjoint_left.mp dis h ⟨x,(K.base x).symm⟩
    rintro ⟨h|⟨x,rfl⟩,ne⟩
    · exact h
    exact (ne ⟨_,K.base x⟩).elim
  refine ⟨?_,by rw [e]; exact (isClosed_intrinsicBoundary _).sdiff K.product.1.isOpen_range⟩
  rw [show i = J.j ∘ (fun x => (x,(⟨0,le_rfl,J.pos⟩ : Ico (0:ℝ) J.width))) from
    funext fun x => (J.base x).symm]
  exact J.product.1.isEmbedding.comp (isEmbedding_graph continuous_const)

/-- Moving time by an affine injection inside the open side chart cannot
send an interior point of W to its intrinsic boundary. -/
theorem sideInterior (p : C.S.X × Radius) (s t : unitInterval)
    (hs : C.side (p,s) ∉ boundary C.W.smooth) (ht : t.val ∈ Ioo (0:ℝ) 1) :
    C.side (p,t) ∉ boundary C.W.smooth := by
  obtain ⟨ε,hε,hb⟩ := exists_between (lt_min ht.1 (sub_pos.mpr ht.2))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hb
  let l : unitInterval → unitInterval := fun z =>
    ⟨t.val + ε*(z.val-s.val),by
      have m := mul_le_mul_of_nonneg_left s.property.2 hε.le
      have n := mul_nonneg hε.le z.property.1
      nlinarith,by
      have m := mul_le_mul_of_nonneg_left z.property.2 hε.le
      have n := mul_nonneg hε.le s.property.1
      nlinarith⟩
  have inj : Function.Injective l := by
    intro x y e
    exact Subtype.ext (sub_left_injective (mul_left_cancel₀ hε.ne'
      (add_left_cancel (congrArg Subtype.val e))))
  have cl : Continuous l := by unfold l; fun_prop
  let L := Prod.map (id : C.S.X × Radius → _) l
  let : Nonempty ((C.S.X × Radius) × unitInterval) := ⟨(p,s)⟩
  let F := C.side ∘ L ∘ Function.invFun C.side
  have eq (x) : F (C.side x) = C.side (L x) := by
    simp only [F,Function.comp_apply,Function.leftInverse_invFun C.chart.1.injective x]
  have cf : ContinuousOn F (range C.side) := by
    have ci : ContinuousOn (Function.invFun C.side) (range C.side) :=
      C.chart.1.isEmbedding.continuousOn_iff.mpr
        (continuousOn_id.congr fun _ h => Function.invFun_eq h)
    exact (C.chart.1.continuous.comp (continuous_id.prodMap cl)).comp_continuousOn ci
  have hf : InjOn F (range C.side) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    rw [eq,eq] at e
    exact congrArg C.side ((Function.injective_id.prodMap inj) (C.chart.1.injective e))
  intro h
  apply hs
  apply Reorder.Germs.localBoundary (W := C.W) (Y := C.W)
    C.chart.1.isOpen_range cf hf (mem_range_self _)
  have e : l s = t := by apply Subtype.ext; simp [l]
  rw [eq,show L (p,s) = (p,t) from Prod.ext rfl e]
  exact h


/-- End terms vanish near the opposite face. Their signs keep the
total strictly between zero and one at every interior point. -/
theorem correction (J : Collar A.smooth W i) (K : Collar B.smooth W o)
    (dis : Disjoint (range i) (range o)) (cover : range i ∪ range o = boundary W.smooth) :
    ∃ g : W.X → ℝ, IsSmoothReal W.smooth g ∧
      (∀ x, g =ᶠ[𝓝 (i x)] fun y => clock J.j y + -(1/2)) ∧
      (∀ x, g =ᶠ[𝓝 (o x)] fun _ => 0) ∧
      MapsTo g (boundary W.smooth)ᶜ (Ioc (-(1/2)) 0) := by
  let U := J.j '' {p | p.2.val < 1/2}
  have ho : IsOpen U := J.product.1.isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have sub : range i ⊆ U := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,⟨0,le_rfl,J.pos⟩),show (0:ℝ) < 1/2 by norm_num,J.base x⟩
  obtain ⟨χ,sm,bd,⟨V,vop,vs,one⟩,supp⟩ := Partition.smoothCutoff W.smooth _ U
    (closedEnd J K dis cover).isClosed_range ho sub
  let g := fun y => χ y * (clock J.j y + -(1/2))
  have vanish (y) (hy : y ∉ tsupport χ) : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change χ z = 0 at hz
    simp [g,hz]
  refine ⟨g,?_,?_,?_,?_⟩
  · intro y
    by_cases m : y ∈ tsupport χ
    · obtain ⟨p,_,rfl⟩ := supp m
      exact ScalarContDiffAt.mul (sm _) (ScalarContDiffAt.add (smoothClock J.product p)
        (ScalarContDiffAt.const _ _ _ _))
    exact ScalarContDiffAt.congr (ScalarContDiffAt.const _ _ 0 _) (vanish y m).symm
  · intro x
    filter_upwards [vop.mem_nhds (vs (mem_range_self x))] with y hy
    simp [g,one hy]
  · intro x
    apply vanish
    intro hx
    obtain ⟨⟨y,t⟩,_,e⟩ := supp hx
    have m : J.j (y,t) ∈ boundary W.smooth := by rw [e,← cover]; exact .inr (mem_range_self _)
    have : t = (⟨0,le_rfl,J.pos⟩ : Ico (0:ℝ) J.width) := Subtype.ext ((J.inward _).mp m)
    subst t
    exact disjoint_left.mp dis ⟨y,(J.base y).symm.trans e⟩ (mem_range_self x)
  · intro y hy
    by_cases m : y ∈ tsupport χ
    · obtain ⟨p,hp,rfl⟩ := supp m
      have ht := lt_of_le_of_ne p.2.property.1 (Ne.symm (mt (J.inward p).mpr hy))
      change p.2.val < 1/2 at hp
      obtain ⟨hl,hu⟩ := bd (J.j p)
      unfold g
      rw [clock_apply J.product.1]
      constructor <;> nlinarith
    rw [(vanish y m).eq_of_nhds]
    norm_num

theorem endsHeight (C : Region.{u} d) : ∃ g : C.W.X → ℝ, IsSmoothReal C.W.smooth g ∧
    MapsTo g (boundary C.W.smooth)ᶜ (Ioo 0 1) ∧
    (∀ x, g =ᶠ[𝓝 (C.lo x)] clock C.left.j) ∧
    (∀ x, g =ᶠ[𝓝 (C.hi x)] fun y => 1 - clock C.right.j y) := by
  obtain ⟨l,sl,el,zl,bl⟩ := correction C.left C.right C.apart C.ends
  obtain ⟨r,sr,er,zr,br⟩ := correction C.right C.left C.apart.symm ((union_comm _ _).trans C.ends)
  refine ⟨fun y => 1/2 + l y + -r y,fun x => ScalarContDiffAt.add
    (ScalarContDiffAt.add (ScalarContDiffAt.const _ _ _ _) (sl x)) (ScalarContDiffAt.neg (sr x)),?_,?_,?_⟩
  · intro y hy
    obtain ⟨l1,l2⟩ := bl hy
    obtain ⟨r1,r2⟩ := br hy
    constructor <;> linarith
  · intro x
    filter_upwards [el x,zr x] with y h k
    simp only [h,k]; ring
  · intro x
    filter_upwards [er x,zl x] with y h k
    simp only [h,k]; ring


def Corners (C : Region.{u} d) (r : Radius) : Prop :=
  ∀ p : C.S.X × Radius, p.2.val < r.val →
    (∀ (s : Ico (0:ℝ) C.left.width) (t : unitInterval), s.val < r.val → t.val = s.val →
      C.left.j (C.bottom p,s) = C.side (p,t)) ∧
    (∀ (s : Ico (0:ℝ) C.right.width) (t : unitInterval), s.val < r.val → t.val = 1-s.val →
      C.right.j (C.top p,s) = C.side (p,t))

variable {r : Radius}

theorem Corners.flip (h : Corners C r) : Corners C.reverse r := by
  intro p hp
  refine ⟨fun s t hs ht => (h p hp).2 s (unitInterval.symm t) hs ?_,
    fun s t hs ht => (h p hp).1 s (unitInterval.symm t) hs ?_⟩
  · rw [unitInterval.coe_symm_eq,ht]
  rw [unitInterval.coe_symm_eq,ht,sub_sub_cancel]

theorem Corners.bottom (h : Corners C r) {p : C.S.X × Radius} (hp : p.2.val < r.val) :
    C.lo (C.bottom p) = C.side (p,0) :=
  (C.left.base _).symm.trans ((h p hp).1 _ _ r.property.1 rfl)

theorem Corners.top (h : Corners C r) {p : C.S.X × Radius} (hp : p.2.val < r.val) :
    C.hi (C.top p) = C.side (p,1) :=
  (C.right.base _).symm.trans ((h p hp).2 _ _ r.property.1 (sub_zero _).symm)

theorem Corners.interior (h : Corners C r) {p : C.S.X × Radius} (hp : p.2.val < r.val)
    (t : unitInterval) : C.side (p,t) ∉ boundary C.W.smooth ↔ t.val ∈ Ioo (0:ℝ) 1 := by
  constructor
  · intro m
    refine ⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩
    · intro e
      apply m
      rw [show t = 0 from Subtype.ext e.symm,← h.bottom hp,← C.ends]
      exact .inl (mem_range_self _)
    intro e
    apply m
    rw [show t = 1 from Subtype.ext e,← h.top hp,← C.ends]
    exact .inr (mem_range_self _)
  intro ht
  obtain ⟨v,hv,vs⟩ := exists_between (lt_min r.property.1 C.left.pos)
  obtain ⟨vr,vw⟩ := lt_min_iff.mp vs
  let s : unitInterval := ⟨v,hv.le,(vr.trans r.property.2).le⟩
  refine sideInterior p s t ?_ ht
  rw [← (h p hp).1 ⟨v,hv.le,vw⟩ s vr rfl,C.left.inward]
  exact hv.ne'

theorem Corners.low (h : Corners C r) {p : C.S.X × Radius} (hp : p.2.val < r.val)
    {t : unitInterval} (m : C.side (p,t) ∈ range C.lo) : t = 0 := by
  have ne : t.val ∉ Ioo (0:ℝ) 1 := fun x =>
    (h.interior hp t).mpr x (by rw [← C.ends]; exact .inl m)
  by_contra e
  have a := t.property.1.lt_of_ne (fun he => e (Subtype.ext he.symm))
  have b : t = 1 := Subtype.ext (t.property.2.eq_of_not_lt fun l => ne ⟨a,l⟩)
  subst t
  exact disjoint_left.mp C.apart m ⟨_,h.top hp⟩

/-- A patch can change the old height only within the side chart and
retains it wherever it already equals the vertical coordinate. -/
structure Patch (C : Region.{u} d) (r : Radius) (g f : C.W.X → ℝ) : Prop where
  change : ∀ x, f =ᶠ[𝓝 x] g ∨ ∃ p, p.1.2.val < r.val ∧ C.side p = x
  agree : ∀ p, g (C.side p) = p.2.val → f (C.side p) = p.2.val

variable {g f : C.W.X → ℝ}

theorem Patch.flip (h : Patch C r g f) :
    Patch C.reverse r (fun y => 1-g y) (fun y => 1-f y) := by
  constructor
  · intro x
    rcases h.change x with e|⟨p,hp,hx⟩
    · exact .inl (e.mono fun _ hy => congrArg (fun v : ℝ => 1-v) hy)
    exact .inr ⟨(p.1,unitInterval.symm p.2),hp,by
      change C.side (p.1,unitInterval.symm (unitInterval.symm p.2)) = x
      simpa using hx⟩
  intro p he
  let q := (p.1,unitInterval.symm p.2)
  have e : g (C.side q) = q.2.val := by
    change 1-g (C.side q) = p.2.val at he
    change _ = 1-p.2.val
    rw [← he,sub_sub_cancel]
  exact (congrArg (fun v : ℝ => 1-v) (h.agree q e)).trans (sub_sub_cancel _ _)

theorem Patch.germ (h : Patch C r g f) (corn : Corners C r)
    (ends : ∀ x, g =ᶠ[𝓝 (C.lo x)] clock C.left.j) (x) :
    f =ᶠ[𝓝 (C.lo x)] clock C.left.j := by
  rcases h.change (C.lo x) with e|⟨⟨p,t⟩,hp,hx⟩
  · exact e.trans (ends x)
  have := corn.low (p := p) hp (t := t) ⟨x,hx.symm⟩
  subst t
  let D := {v : (C.S.X × Radius) × unitInterval |
    v.1.2.val < r.val ∧ v.2.val < r.val ∧ v.2.val < C.left.width}
  have op : IsOpen D := by
    exact (isOpen_lt ((continuous_snd.comp continuous_fst).subtype_val) continuous_const).inter
      ((isOpen_lt (continuous_snd.subtype_val) continuous_const).inter
        (isOpen_lt (continuous_snd.subtype_val) continuous_const))
  have m : C.lo x ∈ C.side '' D := ⟨(p,0),⟨hp,r.property.1,C.left.pos⟩,hx⟩
  filter_upwards [ends x,(C.chart.1.isOpenMap D op).mem_nhds m] with y e hy
  obtain ⟨⟨z,u⟩,⟨hz,hu,hw⟩,rfl⟩ := hy
  have a : clock C.left.j (C.side (z,u)) = u.val := by
    rw [← (corn z hz).1 ⟨u.val,u.property.1,hw⟩ u hu rfl,clock_apply C.left.product.1]
  exact (h.agree (z,u) (e.trans a)).trans a.symm


/-- A compactly supported cutoff for the complement of the side strip
is zero sufficiently far down the end by the escape hypothesis. -/
theorem patchHeight (corn : Corners C r) (sm : IsSmoothReal C.W.smooth g)
    (bd : MapsTo g (boundary C.W.smooth)ᶜ (Ioo 0 1)) :
    ∃ (f : C.W.X → ℝ) (w : Radius), IsSmoothReal C.W.smooth f ∧
      MapsTo f (boundary C.W.smooth)ᶜ (Ioo 0 1) ∧ Patch C r g f ∧
      ∀ p, p.1.2.val < w.val → f (C.side p) = p.2.val := by
  obtain ⟨χ,sχ,bχ,⟨V,op,sub,one⟩,_,comp⟩ :=
    Partition.compactSmoothCutoff C.W.smooth _ univ (C.compact r) isOpen_univ (subset_univ _)
  obtain ⟨w,hw⟩ := C.escape _ comp
  let f := fun y => χ y * g y + (1 + -χ y) * clock C.side y
  have near (y) (m : y ∈ V) : f =ᶠ[𝓝 y] g := by
    filter_upwards [op.mem_nhds m] with z hz
    simp [f,one hz]
  have cases' (y) : y ∈ V ∨ ∃ p, p.1.2.val < r.val ∧ C.side p = y := by
    by_cases h : y ∈ V
    · exact .inl h
    exact .inr (by by_contra e; exact h (sub e))
  refine ⟨f,w,?_,?_,⟨fun y => (cases' y).imp_left (near y),?_⟩,?_⟩
  · intro y
    rcases cases' y with m|⟨p,_,rfl⟩
    · exact ScalarContDiffAt.congr (sm _) (near y m).symm
    exact ScalarContDiffAt.add (ScalarContDiffAt.mul (sχ _) (sm _))
      (ScalarContDiffAt.mul (ScalarContDiffAt.add (ScalarContDiffAt.const _ _ _ _)
        (ScalarContDiffAt.neg (sχ _))) (smoothClock C.chart p))
  · intro y hy
    rcases cases' y with m|⟨p,hp,rfl⟩
    · rw [(near y m).eq_of_nhds]; exact bd hy
    obtain ⟨hl,hu⟩ := bd hy
    obtain ⟨tl,tu⟩ := (corn.interior (p := p.1) hp p.2).mp hy
    obtain ⟨l,u⟩ := bχ (C.side p)
    unfold f
    rw [clock_apply C.chart.1]
    rcases l.eq_or_lt with e|e
    · rw [← e]; simpa using And.intro tl tu
    constructor
    · nlinarith [mul_pos e hl,mul_nonneg (sub_nonneg.mpr u) tl.le]
    nlinarith [mul_pos e (sub_pos.mpr hu),mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr tu.le)]
  · intro p he
    unfold f
    rw [clock_apply C.chart.1,he]
    ring
  intro p hp
  have ez : χ (C.side p) = 0 := (notMem_tsupport_iff_eventuallyEq.mp (hw p hp)).eq_of_nhds
  simp [f,ez,clock_apply C.chart.1]

open private JointTopology.Separation.uniform from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate

theorem uniformEnd (corn : Corners C r) (w : Radius)
    (side : ∀ p, p.1.2.val < w.val → f (C.side p) = p.2.val)
    (germ : ∀ x, f =ᶠ[𝓝 (C.lo x)] clock C.left.j) :
    ∃ a : ℝ, 0 < a ∧ ∀ p, p.2.val < a → f (C.left.j p) = p.2.val := by
  let ρ : Radius := ⟨min r.val w.val,lt_min r.property.1 w.property.1,
    (min_le_left _ _).trans_lt r.property.2⟩
  let K := C.lo ⁻¹' (C.side '' {p | p.1.2.val < ρ.val})ᶜ
  have comp : IsCompact K :=
    (closedEnd C.left C.right C.apart C.ends).isCompact_preimage (C.compact ρ)
  let z : Ico (0:ℝ) C.left.width := ⟨0,le_rfl,C.left.pos⟩
  have strip : ∀ᶠ t in 𝓝 z, ∀ x ∈ K, f (C.left.j (x,t)) = t.val := by
    apply JointTopology.Separation.uniform comp (fun t x => f (C.left.j (x,t)) = t.val)
    intro x _
    have h := germ x
    rw [← C.left.base x] at h
    have cont := C.left.product.1.continuous.comp continuous_swap
    filter_upwards [(cont.continuousAt (x := (z,x))).eventually h] with y hy
    exact hy.trans (clock_apply C.left.product.1 _)
  obtain ⟨a,ha,hs⟩ := Metric.eventually_nhds_iff.mp strip
  refine ⟨min a r.val,lt_min ha r.property.1,?_⟩
  rintro ⟨x,s⟩ h
  obtain ⟨sa,sr⟩ := lt_min_iff.mp (show s.val < min a r.val from h)
  by_cases m : x ∈ K
  · apply hs _ _ m
    rw [Subtype.dist_eq,Real.dist_eq,show z.val = 0 from rfl,sub_zero,abs_of_nonneg s.property.1]
    exact sa
  have hside : C.lo x ∈ C.side '' {p | p.1.2.val < ρ.val} := by
    by_contra he
    exact m he
  obtain ⟨⟨p,t⟩,hp,he⟩ := hside
  obtain ⟨pr,pw⟩ := lt_min_iff.mp (show p.2.val < min r.val w.val from hp)
  have et := corn.low (p := p) pr (t := t) ⟨x,he.symm⟩
  subst t
  have ex := (closedEnd C.left C.right C.apart C.ends).injective ((corn.bottom pr).trans he)
  subst x
  let u : unitInterval := ⟨s.val,s.property.1,(sr.trans r.property.2).le⟩
  rw [(corn p pr).1 s u sr rfl]
  exact side (p,u) pw


theorem constPlot {n m : ℕ} (B : Body.{u} n) {s : Set (ModelData.Euclidean m)}
    (x : B.X) (y : s) : charts B.smooth s (fun _ => x) y :=
  ⟨continuousAt_const,fun c _ _ =>
    ⟨univ,isOpen_univ,mem_univ _,fun _ => (c x).val,contDiffOn_const,EventuallyEq.rfl⟩⟩

theorem regularEnd (J : Collar A.smooth W i) {F : W.X → ℝ}
    {φ : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt φ v 0) (hn : v ≠ 0)
    {a : ℝ} (ha : 0 < a) (eq : ∀ p, p.2.val < a → F (J.j p) = φ p.2.val)
    (x) : ¬ IsCritical W.smooth F (i x) := by
  rw [← J.base x]
  refine vertical J.product x _ (uniqueDiffOn_Ico _ _ _ (left_mem_Ico.mpr J.pos))
    (fun _ y => constPlot A x y) ?_ hd hn
  filter_upwards [continuousAt_subtype_val (gt_mem_nhds ha)] with t ht
  exact eq _ ht

end Extension

open Extension
/-- Initial extension of all three product prescriptions on uniform
strips. The base levels may be noncompact after removing the side. -/
theorem Region.prescribed (C : Region.{u} d) :
    ∃ (f : C.W.X → ℝ) (r : Radius), Prescribed C f r := by
  obtain ⟨r,h⟩ := C.corners
  have corn : Corners C r := h
  obtain ⟨g,sm,bd,l,u⟩ := endsHeight C
  obtain ⟨f,w,sf,bf,patch,side⟩ := patchHeight corn sm bd
  obtain ⟨a,ha,left⟩ := uniformEnd corn w side (patch.germ corn l)
  have rev : ∀ p, p.1.2.val < w.val → 1 - f (C.reverse.side p) = p.2.val := by
    intro p hp
    exact (congrArg (fun v : ℝ => 1-v) (side (p.1,unitInterval.symm p.2) hp)).trans
      (sub_sub_cancel _ _)
  obtain ⟨b,hb,right⟩ := uniformEnd (C := C.reverse) (f := fun x => 1-f x) corn.flip w rev
    (patch.flip.germ corn.flip (fun x => by
      filter_upwards [u x] with y hy
      change 1-g y = clock C.right.j y
      rw [hy,sub_sub_cancel]))
  have top : ∀ p, p.2.val < b → f (C.right.j p) = 1-p.2.val := by
    intro p hp
    have e : 1-f (C.right.j p) = p.2.val := right p hp
    rw [← e,sub_sub_cancel]
  obtain ⟨v,hv,small⟩ := exists_between (lt_min w.property.1 (lt_min ha hb))
  obtain ⟨vw,m⟩ := lt_min_iff.mp small
  obtain ⟨va,vb⟩ := lt_min_iff.mp m
  refine ⟨f,⟨v,hv,vw.trans w.property.2⟩,sf,bf,?_,fun _ hp => left _ (lt_trans hp va),
    fun _ hp => top _ (lt_trans hp vb),?_⟩
  · intro y hy
    rw [← C.ends] at hy
    rcases hy with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact regularEnd C.left (hasDerivAt_id' _) one_ne_zero ha left x
    exact regularEnd C.right ((hasDerivAt_id' _).const_sub 1) (neg_ne_zero.mpr one_ne_zero) hb top x
  · rintro ⟨p,t⟩ hp
    have m : p.2.val < w.val := lt_trans hp vw
    refine ⟨side _ m,vertical C.chart p t (uniqueDiffOn_Icc zero_lt_one _ t.property)
      ?_ (Eventually.of_forall fun u => side (p,u) m) (hasDerivAt_id' _) one_ne_zero⟩
    exact fun _ y => ⟨constPlot C.S.toBody p.1 y,univ,isOpen_univ,mem_univ _,
      fun _ => p.2.val,contDiffOn_const,EventuallyEq.rfl⟩

theorem Region.morseHeight (C : Region.{u} d) :
    ∃ (f : C.W.X → ℝ) (r : Radius), Prescribed C f r ∧
      IsMorse C.W.smooth f ∧ MorseFilter.Separated C.W.smooth f := by
  obtain ⟨_,_,p⟩ := C.prescribed
  obtain ⟨f,r,_,h,m,s,_⟩ := p.improve
  exact ⟨f,r,h,m,s⟩


/-- Equip the prescribed Morse function with compatible regular products.
Boundary regularity is obtained from the collar formulas before perturbing. -/
theorem Region.height (C : Region.{u} d) : Nonempty (Height C) := by
  obtain ⟨f,r,h,m,fin,inj⟩ := C.morseHeight
  obtain ⟨bounds,lo,hi⟩ := h.faces
  obtain ⟨J,_⟩ := regularFlow C f r m fin (fun x hx hb => h.boundaryRegular x hb hx)
    inj bounds lo hi h.left h.right h.side
  exact ⟨J⟩

open Simultaneous in
/-- A single marked wall forms a family on the regular cut. The simultaneous
avoidance construction has no exchange hypothesis. It shrinks the disk
framing and moves it past the free face by an ambient isotopy. -/
theorem avoid : avoidType.{u} := by
  intro d k q i j C H a b c P Q le
  by_cases e : i = 0 ∨ q = 0
  · exact avoidExtreme P Q e
  have reg : regular C H.h b b :=
    Exchange.regularGap P Q (by linarith [P.interval.2.1]) (by linarith [Q.interval.2.1])
  obtain ⟨_,_,⟨B⟩⟩ := Avoidance.bandExists H
    (show b ∈ Ioo (0:ℝ) 1 from ⟨P.interval.1.trans_lt P.interval.2.1,
      Q.interval.2.1.trans_le Q.interval.2.2⟩)
    (fun x hx => reg x ⟨le_of_eq (Eq.symm hx),le_of_eq hx⟩)
  let M : Mark H b i := ⟨j,Q.dim,Q.foot,Q.left.1,Q.left.2.1,Q.left.2.2⟩
  obtain ⟨F,h⟩ := avoidFamily B P (.one M) le
  exact ⟨F,fun p => h _ (mem_range_self p)⟩

theorem commute : commuteType.{u} := commuteDisjoint

theorem exchange : exchangeType.{u} := exchangeBatches avoid

/-- Two batches can also be switched before merging equal indices.
The unchanged exterior intervals retain the original pieces, and the
outgoing identification keeps every framed attaching map pointwise. -/
theorem swapWithTransport {i n m : ℕ} {g j : C.W.X → C.W.X → Prop}
    (L : Batch H k a b n g) (R : Batch H i b c m j) (le : i ≤ k) :
    ∃ (K : Height C) (t : ℝ) (f u : C.W.X → C.W.X → Prop),
      Fixed H K a c ∧ Batch K i a t m f ∧ Batch K k t c n u ∧
      SameLevels H K 0 a ∧ SameLevels H K c 1 ∧
      ∃ e : level H.h c ≃ₜ level K.h c, Carries C _ _ e ∧ ∀ x, (e x).val = x.val := by
  obtain ⟨K,t,f,u,h,A,B⟩ := Batching.switch (Simultaneous.position avoid C) L R le
  exact ⟨K,t,f,u,h.1,A,B,h.keep (.inl le_rfl),h.keep (.inr le_rfl),h.carries⟩

/-- Decompose with the prescribed side and end germs, then order the batches.
The purely regular presentation is allowed when there are no handles. -/
theorem ordered : orderedType.{u} := by
  intro d C
  obtain ⟨H⟩ := C.height
  obtain ⟨K,xs,p⟩ := decompose C H
  exact orderPresentation exchange p

theorem cancel : cancelType.{u} := cancelPair

/-- Use the product left by cancellation on the original cut levels. The
prefix and suffix remain presentations, and the same outgoing map carries
every subsequent framed wall. On the side it changes only the time. -/
theorem cancelWithTransport (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q)
    (once : Once P Q) :
    ∃ K : Height C, Fixed H K a c ∧ regular C K.h a c ∧
      slab K.h a c = slab H.h a c ∧ level K.h a = level H.h a ∧ level K.h c = level H.h c ∧
      (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧ (∀ ys, Runs H c 1 ys → Runs K c 1 ys) ∧
      ∃ g : level H.h c ≃ₜ level H.h a, Carries C _ _ g ∧
        (∀ x, (g x).val = K.flow.move x.val a) ∧
        ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
          ∀ (s t : unitInterval), s.val = a → t.val = c →
            ∀ x, x.val = C.side (p,t) → (g x).val = C.side (p,s) := by
  obtain ⟨K,fixed,reg,sl,lo,hi⟩ := cancel P Q once
  obtain ⟨left,right⟩ := fixed.retain sl lo hi
  refine ⟨K,fixed,reg,sl,lo,hi,left,right,?_⟩
  rw [← lo,← hi]
  exact transport K P.interval.1 (P.interval.2.1.trans Q.interval.2.1).le Q.interval.2.2 reg

/-- An isolated birth cancels with a tube whose two ends lie on the new
ball and the old level respectively. No crossing data need be supplied. -/
theorem cancelJoining (P : Piece H a b 0 (q+1)) (Q : Piece H b c 1 q)
    (i : HandleData.Sphere 1)
    (ball : ∀ p, p.1 = i → Q.foot p ∈ range P.inner)
    (old : ∀ p, p.1 ≠ i → Q.foot p ∈ range P.outer) :
    ∃ K : Height C, Fixed H K a c ∧ regular C K.h a c ∧
      slab K.h a c = slab H.h a c ∧ level K.h a = level H.h a ∧ level K.h c = level H.h c ∧
      (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧ (∀ ys, Runs H c 1 ys → Runs K c 1 ys) ∧
      ∃ g : level H.h c ≃ₜ level H.h a, Carries C _ _ g ∧
        (∀ x, (g x).val = K.flow.move x.val a) ∧
        ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
          ∀ (s t : unitInterval), s.val = a → t.val = c →
            ∀ x, x.val = C.side (p,t) → (g x).val = C.side (p,s) :=
  cancelWithTransport P Q (joiningOnce P Q i ball old)

end IndexGeometry.TOP08.SideMorse
