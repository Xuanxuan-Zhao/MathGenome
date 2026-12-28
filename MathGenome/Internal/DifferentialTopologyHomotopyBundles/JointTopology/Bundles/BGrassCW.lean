import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover
import Mathlib.Analysis.Convex.GaugeRescale
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5

noncomputable section
namespace JointTopology.Bundles.Grass.Schubert
open P202.Cellular Charts Frames Set Topology TopologicalSpace
variable {K : Type} [RCLike K] {r N : ℕ} {s : WithTop ℕ}

def standardFrame (K : Type) [RCLike K] (h : (r : WithTop ℕ) ≤ s) : Stiefel K r s where
  eval := {
    toFun := fun x i => if hi : i < r then x ⟨i,hi⟩ else 0
    map_add' := by intros; ext i; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by intros; ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp }
  inj := by
    intro x y e
    ext i
    simpa [i.isLt] using congrFun e i.val
  orth := by
    refine ⟨r,h,?_,?_⟩
    · intro x i hi
      simp [Nat.not_lt.mpr hi]
    · intro x y
      simp [pairing]

lemma supported (a : Stiefel K r ↑N) (x : Std K r) : a.eval x ∈ flag K N := by
  obtain ⟨m,hm,hz,_⟩ := a.orth
  exact fun i hi => hz x i ((WithTop.coe_le_coe.mp hm).trans hi)

lemma full_space (a : Stiefel K N ↑N) : LinearMap.range a.eval = flag K N := by
  let f : Std K N →ₗ[K] Std K N := {
    toFun := fun x i => a.eval x i.val
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hi : Function.Injective f := by
    intro x y e
    apply a.inj
    ext i
    by_cases h : i < N
    · exact congrFun e ⟨i,h⟩
    · exact (supported a x i (le_of_not_gt h)).trans (supported a y i (le_of_not_gt h)).symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact supported a x
  · intro v hv
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi (fun i => v i.val)
    refine ⟨x, funext fun i => ?_⟩
    by_cases h : i < N
    · exact congrFun hx ⟨i,h⟩
    · exact (supported a x i (le_of_not_gt h)).trans (hv i (le_of_not_gt h)).symm

theorem start : startType := by
  intro K _
  constructor
  · intro s
    let a : Stiefel K 0 s := standardFrame K (by simp)
    have hz (b : Stiefel K 0 s) : LinearMap.range b.eval = ⊥ := by
      ext v
      constructor
      · rintro ⟨x,rfl⟩
        rw [Subsingleton.elim x 0, map_zero]
        exact Submodule.zero_mem _
      · intro h
        exact ⟨0,(map_zero _).trans (show v = 0 from h).symm⟩
    refine ⟨⟨⟨spanMap a⟩, ?_⟩⟩
    rintro ⟨w,b,rfl⟩
    exact Plane.mk.injEq .. |>.mpr ((hz b).trans (hz a).symm)
  · intro N
    let a : Stiefel K N ↑N := standardFrame K le_rfl
    refine ⟨⟨⟨spanMap a⟩, ?_⟩⟩
    rintro ⟨w,b,rfl⟩
    exact Plane.mk.injEq .. |>.mpr ((full_space b).trans (full_space a).symm)

lemma doubleCover [TopologicalSpace (Stiefel ℝ r s)] [TopologicalSpace (Plane ℝ r s)]
    [TopologicalSpace (Oriented r s)] (hm : MinorData ℝ r s) (hs : Special r s) :
    P202Specs.Topology.Covering (forget (r := r) (s := s)) := by
  apply (P202.Topology.coveringBridge _ _ _).mpr
  constructor
  · intro w
    obtain ⟨i,hi⟩ := hm.2.2.2.2.1 w
    obtain ⟨e,he⟩ := hs.2.2.1 i
    have ho := hm.2.2.2.1 i
    have h : IsEvenlyCovered (forget (r := r) (s := s)) w Bool :=
      ⟨inferInstance,_,hi,ho,ho.preimage hs.1,e,he⟩
    exact h.to_isEvenlyCovered_preimage
  · intro w
    obtain ⟨a,rfl⟩ := span_surjective w
    exact ⟨orientedSpan a,rfl⟩

lemma stage_preimage (r N : ℕ) :
    (forget (r := r) (s := ⊤)) ⁻¹' range (extendPlane (s := ↑N) le_top) =
      range (extendOriented (s := ↑N) le_top) := by
  ext y
  constructor
  · obtain ⟨a,rfl⟩ := oriented_surjective y
    rintro ⟨w,hw⟩
    obtain ⟨b,rfl⟩ := span_surjective w
    obtain ⟨g,hg⟩ := same_span (extend le_top b) a hw
    exact ⟨orientedSpan (Grass.right b g),congrArg orientedSpan hg⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := oriented_surjective x
    exact ⟨spanMap a,rfl⟩

lemma open_oriented (hr : 1 ≤ r) : IsOpenMap (orientedSpan (r := r) (s := ⊤)) := by
  intro U hU
  rw [← (orientedQuotient r hr).2.isOpen_preimage]
  have eq : orientedSpan ⁻¹' (orientedSpan '' U) =
      ⋃ g : rotationGroup r, (fun a => Grass.right a g.val) ⁻¹' U := by
    ext a
    constructor
    · rintro ⟨b,hb,e⟩
      obtain ⟨g,hg⟩ := Quotient.exact (s := rotationRel r ⊤) e.symm
      exact mem_iUnion.mpr ⟨g,show Grass.right a g.val ∈ U from hg.symm ▸ hb⟩
    · intro h
      obtain ⟨g,hg⟩ := mem_iUnion.mp h
      exact ⟨_,hg,(Quotient.sound (s := rotationRel r ⊤) ⟨g,rfl⟩).symm⟩
  rw [eq]
  exact isOpen_iUnion fun g => hU.preimage
    (union_act.comp (continuous_id.prodMk (continuous_const (y := g.val))))

lemma embedding_oriented (hr : 1 ≤ r) (N : ℕ) :
    IsEmbedding (extendOriented (r := r) (s := ↑N) le_top) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp
    (continuous_iSup_rng (i := N) continuous_coinduced_rng)) ?_⟩,injectiveOriented _⟩
  intro U hU
  have ho := (orientedQuotient r hr).1 N |>.continuous.isOpen_preimage U hU
  obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp ho
  apply isOpen_induced_iff.mpr
  refine ⟨_,open_oriented hr _ (hV.preimage union_columns),?_⟩
  ext x
  obtain ⟨a,rfl⟩ := oriented_surjective x
  constructor
  · rintro ⟨b,hb,he⟩
    change orientedSpan b = orientedSpan (extend le_top a) at he
    obtain ⟨g,hg⟩ := Quotient.exact (s := rotationRel r ⊤) he.symm
    have ha : Grass.right a g.val ∈ columns ⁻¹' V := by
      rw [← hg] at hb
      exact hb
    rw [e] at ha
    exact (show orientedSpan a = orientedSpan (Grass.right a g.val) from
      Quotient.sound (s := rotationRel r ↑N) ⟨g,rfl⟩).symm ▸
        (show orientedSpan (Grass.right a g.val) ∈ U from ha)
  · intro h
    have ha : a ∈ columns ⁻¹' V := by rw [e]; exact h
    exact ⟨extend le_top a,ha,rfl⟩

theorem oriented : orientedType := by
  intro r hr
  obtain ⟨hf,hu⟩ := minors ℝ r hr
  obtain ⟨sf,su⟩ := rotations r hr
  exact ⟨fun N [_] => (Homotopy.HCellCover.liftedStructure _ (doubleCover (hf N) (sf N))).2,
    fun [_] => (Homotopy.HCellCover.liftedStructure _ (doubleCover hu su)).2,
    fun N => ⟨stage_preimage r N, embedding_oriented hr N⟩⟩

def flagRank (w : Plane K r s) (n : ℕ) := Module.finrank K ↥(w.space ⊓ flag K n)

lemma plane_finite (w : Plane K r s) : Module.Finite K w.space := by
  obtain ⟨a,ha⟩ := w.represented
  rw [← ha]
  infer_instance

lemma plane_rank (w : Plane K r s) : Module.finrank K w.space = r := by
  obtain ⟨a,ha⟩ := w.represented
  rw [← ha, LinearMap.finrank_range_of_inj a.inj, Module.finrank_pi, Fintype.card_fin]

lemma flag_finite (K : Type) [RCLike K] (n : ℕ) : Module.Finite K (flag K n) := by
  rw [← full_space (standardFrame K (r := n) le_rfl)]
  infer_instance

lemma flag_mono (K : Type) [RCLike K] : Monotone (flag K) :=
  fun _ _ h _ hv i hi => hv i (h.trans hi)

lemma flagRank_mono (w : Plane K r s) : Monotone (flagRank w) := by
  intro m n h
  let := flag_finite K n
  exact Submodule.finrank_mono (inf_le_inf_left w.space (flag_mono K h))

lemma rank_zero (w : Plane K r s) : flagRank w 0 = 0 := by
  have h : flag K 0 = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact funext fun i => hx i (Nat.zero_le i)
  rw [flagRank,h,inf_bot_eq]
  simp

lemma rank_le (w : Plane K r s) (n : ℕ) : flagRank w n ≤ r := by
  let := plane_finite w
  exact (Submodule.finrank_mono (inf_le_left (a := w.space) (b := flag K n))).trans_eq
    (plane_rank w)

lemma rank_eventually (w : Plane K r s) : ∃ n, flagRank w n = r := by
  obtain ⟨a,ha⟩ := w.represented
  obtain ⟨n,_,hz,_⟩ := a.orth
  have le : w.space ≤ flag K n := by
    rw [← ha]
    rintro _ ⟨x,rfl⟩
    exact hz x
  exact ⟨n,by rw [flagRank,inf_eq_left.mpr le,plane_rank]⟩

lemma rank_step (w : Plane K r s) (n : ℕ) : flagRank w (n+1) ≤ flagRank w n + 1 := by
  let A := w.space ⊓ flag K (n+1)
  let := flag_finite K (n+1)
  let := flag_finite K n
  let f : A →ₗ[K] K := (LinearMap.proj n).comp A.subtype
  have h : f.ker.map A.subtype ≤ w.space ⊓ flag K n := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x.property.1,?_⟩
    intro i hi
    rcases eq_or_lt_of_le hi with rfl|h
    · exact LinearMap.mem_ker.mp hx
    · exact x.property.2 i h
  have hk := Submodule.finrank_mono h
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hr := f.range.finrank_le
  rw [Module.finrank_self] at hr
  unfold flagRank
  rw [← f.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add hk hr

lemma count_iff (a : Index r) (j : Fin r) (n : ℕ) :
    j.val < (Finset.univ.filter fun i => a i < n).card ↔ a j < n := by
  constructor
  · intro h
    by_contra hn
    have le : (Finset.univ.filter fun i => a i < n) ⊆
        (Finset.univ.filter fun i : Fin r => i.val < j.val) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        a.lt_iff_lt.mp (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (le_of_not_gt hn))⟩
    have := Finset.card_le_card le
    rw [Fin.card_filter_val_lt] at this
    omega
  · intro h
    have le : (Finset.univ.filter fun i : Fin r => i.val < j.val+1) ⊆
        (Finset.univ.filter fun i => a i < n) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (a.monotone (show i ≤ j from Nat.le_of_lt_succ
          (Finset.mem_filter.mp hi).2)) h⟩
    have := Finset.card_le_card le
    rw [Fin.card_filter_val_lt] at this
    omega

lemma pivot_test {w : Plane K r s} {a : Index r} (h : pivots a w) (j : Fin r) (n : ℕ) :
    j.val < flagRank w n ↔ a j < n := by
  rw [flagRank,h n,count_iff]

theorem unique_pivots (w : Plane K r s) : ∃! a, pivots a w := by
  obtain ⟨m,hm⟩ := rank_eventually w
  have ex (j : Fin r) : ∃ n, j.val < flagRank w (n+1) :=
    ⟨m,lt_of_lt_of_le (by rw [hm]; exact j.isLt) (flagRank_mono w (Nat.le_succ m))⟩
  let p (j : Fin r) := Nat.find (ex j)
  have test (j : Fin r) (n : ℕ) : j.val < flagRank w n ↔ p j < n := by
    cases n with
    | zero => simp [rank_zero]
    | succ n =>
      exact ⟨fun h => Nat.lt_succ_of_le (Nat.find_min' (ex j) h),
        fun h => lt_of_lt_of_le (Nat.find_spec (ex j))
          (flagRank_mono w (Nat.succ_le_of_lt h))⟩
  have strict : StrictMono p := by
    intro i j hij
    apply (test i (p j)).mp
    have h : j.val < flagRank w (p j+1) := Nat.find_spec (ex j)
    have := rank_step w (p j)
    omega
  let a : Index r := OrderEmbedding.ofStrictMono p strict
  refine ⟨a,?_,?_⟩
  · intro n
    have eq : (Finset.univ.filter fun j => a j < n) =
        (Finset.univ.filter fun j : Fin r => j.val < flagRank w n) := by
      ext j
      simp only [Finset.mem_filter, test]
      rfl
    rw [eq,Fin.card_filter_val_lt,min_eq_right (rank_le w n)]
    rfl
  · intro b hb
    ext j
    change b j = p j
    have he (n) := (pivot_test hb j n).symm.trans (test j n)
    have := he (b j+1)
    have := he (p j+1)
    omega

lemma stage_iff (w : Plane K r ⊤) (N : ℕ) :
    w ∈ range (extendPlane (s := ↑N) le_top) ↔ w.space ≤ flag K N := by
  obtain ⟨a,rfl⟩ := span_surjective w
  constructor
  · rintro ⟨b,hb⟩
    rw [← hb]
    obtain ⟨c,rfl⟩ := span_surjective b
    rintro _ ⟨x,rfl⟩
    exact supported c x
  · intro h
    have hz (x) : a.eval x ∈ flag K N := h ⟨x,rfl⟩
    obtain ⟨m,_,hm,hp⟩ := a.orth
    suffices orth : ∀ x y, pairing (n := N) (fun i => a.eval x i.val)
        (fun i => a.eval y i.val) = pairing x y from
      ⟨spanMap (s := ↑N) ⟨a.eval,a.inj,N,le_rfl,hz,orth⟩,rfl⟩
    intro x y
    rw [← hp]
    unfold pairing
    rw [Fin.sum_univ_eq_sum_range (fun i => star (a.eval x i) * a.eval y i),
        Fin.sum_univ_eq_sum_range (fun i => star (a.eval x i) * a.eval y i)]
    rcases le_total N m with hl|hl
    · apply Finset.sum_subset (Finset.range_mono hl)
      intro i _ hi
      rw [hz y i (le_of_not_gt (by simpa using hi)),mul_zero]
    · symm
      apply Finset.sum_subset (Finset.range_mono hl)
      intro i _ hi
      rw [hm y i (le_of_not_gt (by simpa using hi)),mul_zero]

lemma bounded_iff {a : Index r} {w : Plane K r s} (ha : pivots a w) (n : ℕ) :
    bounded a n ↔ w.space ≤ flag K n := by
  constructor
  · intro h
    let := plane_finite w
    have he : w.space ⊓ flag K n = w.space := by
      apply Submodule.eq_of_le_of_finrank_eq inf_le_left
      rw [ha n,Finset.filter_true_of_mem (fun j _ => h j), Finset.card_fin,plane_rank]
    exact inf_eq_left.mp he
  · intro h j
    apply (pivot_test ha j n).mp
    rw [flagRank,inf_eq_left.mpr h,plane_rank]
    exact j.isLt

lemma pivot_lower (a : Index r) (j : Fin r) : j.val ≤ a j := by
  cases r
  · exact Fin.elim0 j
  induction j using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := a.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

lemma dim_drop {a b : Index r} (hab : ∀ i, b i ≤ a i) (hlt : ∃ i, b i < a i) :
    dim K b < dim K a := by
  apply Nat.mul_lt_mul_of_pos_left _ (Module.finrank_pos (R := ℝ) (M := K))
  apply Finset.sum_lt_sum (fun i _ => Nat.sub_le_sub_right (hab i) _)
  obtain ⟨i,hi⟩ := hlt
  exact ⟨i,Finset.mem_univ _,Nat.sub_lt_sub_right (pivot_lower b i) hi⟩

lemma first_pivots {w : Plane K r ⊤} {v : Plane K (r+1) ⊤}
    {c : Index r} {b : Index (r+1)} (hw : pivots c w) (hv : pivots b v)
    (hle : w.space ≤ v.space) (j : Fin r) : b j.castSucc ≤ c j := by
  apply Nat.le_of_lt_succ
  apply (pivot_test hv j.castSucc _).mp
  let := flag_finite K (c j+1)
  exact lt_of_lt_of_le ((pivot_test hw j _).mpr (Nat.lt_succ_self _))
    (Submodule.finrank_mono (inf_le_inf_right (flag K (c j+1)) hle))

/-- Both kinds of face use the same comparison. A strict drop comes either from
the base characteristic disk or from the disappearance of coordinate N. -/
lemma face_drop {w : Plane K r ⊤} {v : Plane K (r+1) ⊤}
    {c : Index r} {a b : Index (r+1)} (hw : pivots c w) (hv : pivots b v)
    (hle : w.space ≤ v.space) (hc : ∀ j : Fin r, c j ≤ a j.castSucc)
    (hn : v.space ≤ flag K (a (Fin.last r) + 1))
    (hface : (∃ j : Fin r, c j < a j.castSucc) ∨ v.space ≤ flag K (a (Fin.last r))) :
    dim K b < dim K a := by
  have first := first_pivots hw hv hle
  apply dim_drop
  · intro i
    refine Fin.lastCases ?_ (fun j => (first j).trans (hc j)) i
    exact Nat.le_of_lt_succ ((bounded_iff hv _).mpr hn _)
  · rcases hface with ⟨j,hj⟩ | h
    · exact ⟨j.castSucc,lt_of_le_of_lt (first j) hj⟩
    · exact ⟨Fin.last r,(bounded_iff hv _).mpr h _⟩

def prefixIndex (a : Index (r+1)) : Index r :=
  OrderEmbedding.ofStrictMono (fun j : Fin r => a j.castSucc)
    (fun _ _ h => a.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h))

lemma prefix_bounded (a : Index (r+1)) :
    bounded (prefixIndex a) (a (Fin.last r)) :=
  fun j => a.strictMono (Fin.castSucc_lt_last j)

lemma dim_succ (K : Type) [RCLike K] (a : Index (r+1)) :
    dim K a = dim K (prefixIndex a) + Module.finrank ℝ K * (a (Fin.last r) - r) := by
  rw [dim,Fin.sum_univ_castSucc,mul_add]
  rfl

def lastVector (N : ℕ) (z : ℕ → K) : ℕ → K :=
  z + Pi.single N ((Real.sqrt (1 - lengthSq N z)) : K)

lemma lastVector_mem {z : ℕ → K} (hz : z ∈ flag K N) :
    lastVector N z ∈ flag K (N+1) := by
  intro i hi
  simp [lastVector,hz i (by omega),Pi.single_eq_of_ne (show i ≠ N by omega)]

lemma lastVector_coord {z : ℕ → K} (hz : z ∈ flag K N) :
    lastVector N z N = ((Real.sqrt (1 - lengthSq N z)) : K) := by
  simp [lastVector,hz N le_rfl]

lemma lastVector_boundary {z : ℕ → K} (hz : lengthSq N z = 1) :
    lastVector N z = z := by simp [lastVector,hz]

lemma lastVector_cut {w : Plane K r ⊤} {z : ℕ → K}
    (hw : w.space ≤ flag K N) (hz : z ∈ flag K N) (hi : lengthSq N z < 1)
    {n : ℕ} (hn : n ≤ N) :
    (w.space ⊔ Submodule.span K {lastVector N z}) ⊓ flag K n = w.space ⊓ flag K n := by
  refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
  rintro x ⟨hx,hxn⟩
  refine ⟨?_,hxn⟩
  obtain ⟨y,hy,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have e := hxn N hn
  have hne : lastVector N z N ≠ 0 := by
    rw [lastVector_coord hz,RCLike.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hi)).ne'
  rw [Pi.add_apply,hw hy N le_rfl,zero_add,Pi.smul_apply,smul_eq_mul] at e
  rw [(mul_eq_zero.mp e).resolve_right hne,zero_smul,add_zero]
  exact hy

lemma interior_pivots {a : Index (r+1)} {w : Plane K r ⊤} {v : Plane K (r+1) ⊤}
    {z : ℕ → K} (ha : a (Fin.last r) = N) (hw : pivots (prefixIndex a) w)
    (hz : z ∈ fiber N w) (hi : lengthSq N z < 1)
    (hv : v.space = w.space ⊔ Submodule.span K {lastVector N z}) : pivots a v := by
  have hle : w.space ≤ flag K N := (bounded_iff hw _).mp (ha ▸ prefix_bounded a)
  intro n
  rcases le_or_gt n N with hn|hn
  · rw [hv,lastVector_cut hle hz.1 hi hn,hw n,Finset.card_filter,Finset.card_filter,
      Fin.sum_univ_castSucc (n := r) (fun i => if a i < n then 1 else 0),ha,
      ite_eq_right (not_lt.mpr hn),add_zero]
    rfl
  · have le : v.space ≤ flag K n := by
      rw [hv]
      exact sup_le (hle.trans (flag_mono K hn.le))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (flag_mono K (Nat.succ_le_of_lt hn) (lastVector_mem hz.1)))
    have lt (j : Fin (r+1)) : a j < n :=
      lt_of_le_of_lt (a.monotone (Fin.le_last j)) (ha.symm ▸ hn)
    rw [inf_eq_left.mpr le,plane_rank,Finset.filter_true_of_mem (fun j _ => lt j),
      Finset.card_fin]

lemma attachment_face {a b : Index (r+1)} {c : Index r}
    {w : Plane K r ⊤} {v : Plane K (r+1) ⊤} {z : ℕ → K}
    (ha : a (Fin.last r) = N) (hw : pivots c w) (hb : pivots b v)
    (hc : ∀ j, c j ≤ prefixIndex a j) (hz : z ∈ fiber N w)
    (hv : v.space = w.space ⊔ Submodule.span K {lastVector N z})
    (h : c ≠ prefixIndex a ∨ lengthSq N z = 1) : dim K b < dim K a := by
  subst N
  have hle : w.space ≤ flag K (a (Fin.last r)) :=
    (bounded_iff hw _).mp (fun j => lt_of_le_of_lt (hc j) (prefix_bounded a j))
  apply face_drop hw hb (by rw [hv]; exact le_sup_left) hc
  · rw [hv]
    exact sup_le (hle.trans (flag_mono K (Nat.le_succ _)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (lastVector_mem hz.1))
  · rcases h with h|h
    · left
      by_contra! hn
      exact h (DFunLike.ext _ _ fun j => le_antisymm (hc j) (hn j))
    · right
      rw [hv,lastVector_boundary h]
      exact sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hz.1)

lemma union_t2 (K : Type) [RCLike K] (r : ℕ) : T2Space (Plane K r ⊤) := by
  cases r with
  | zero =>
    obtain ⟨h⟩ := (start K).1 ⊤
    infer_instance
  | succ r => exact (planesT2 K _ (Nat.succ_pos _)).2

lemma embedding_plane (K : Type) [RCLike K] (r N : ℕ) :
    IsEmbedding (extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top) := by
  have cont : Continuous (extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top) :=
    continuous_iSup_rng (i := N) continuous_coinduced_rng
  by_cases hr : 1 ≤ r
  · have op : IsOpenMap (spanMap (𝕜 := K) (r := r) (s := ⊤)) := by
      intro U hU
      rw [← (Charts.quotient K r hr).2.isOpen_preimage]
      have eq : spanMap ⁻¹' (spanMap '' U) =
          ⋃ g : isometryGroup K r, (fun a => Grass.right a g) ⁻¹' U := by
        ext a
        constructor
        · rintro ⟨b,hb,e⟩
          obtain ⟨g,hg⟩ := same_span a b e.symm
          exact mem_iUnion.mpr ⟨g,show Grass.right a g ∈ U from hg.symm ▸ hb⟩
        · intro h
          obtain ⟨g,hg⟩ := mem_iUnion.mp h
          exact ⟨_,hg,span_right a g⟩
      rw [eq]
      exact isOpen_iUnion fun g => hU.preimage
        (union_act.comp (continuous_id.prodMk (continuous_const (y := g))))
    refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp cont) ?_⟩,injectivePlane _⟩
    intro U hU
    have ho := (Charts.quotient K r hr).1 N |>.continuous.isOpen_preimage U hU
    obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp ho
    apply isOpen_induced_iff.mpr
    refine ⟨_,op _ (hV.preimage union_columns),?_⟩
    ext x
    obtain ⟨a,rfl⟩ := span_surjective x
    constructor
    · rintro ⟨b,hb,he⟩
      obtain ⟨g,hg⟩ := same_span (extend le_top a) b he.symm
      have ha : Grass.right a g ∈ columns ⁻¹' V := by
        rw [← hg] at hb
        exact hb
      rw [e] at ha
      exact span_right a g ▸ (show spanMap (Grass.right a g) ∈ U from ha)
    · intro h
      have ha : a ∈ columns ⁻¹' V := by rw [e]; exact h
      exact ⟨extend le_top a,ha,rfl⟩
  · obtain rfl : r = 0 := by omega
    obtain ⟨h⟩ := (start K).1 ↑N
    let := union_t2 K 0
    exact (cont.isClosedEmbedding (injectivePlane _)).isEmbedding

lemma bounded_finite (r N : ℕ) : {a : Index r | bounded a N}.Finite := by
  let f (a : {a : Index r | bounded a N}) (j : Fin r) : Fin N := ⟨a.val j,a.property j⟩
  exact Finite.of_injective f fun a b h => Subtype.ext
    (DFunLike.ext _ _ fun j => congrArg Fin.val (congrFun h j))

lemma some_bound (a : Index r) : ∃ N, bounded a N := by
  exact ⟨Finset.univ.sup a + 1,fun j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_univ j))⟩

/-- Disk data before passing to the weak topology. -/
structure Disks (K : Type) [RCLike K] (r : ℕ) where
  map : ∀ a : Index r, C(Disk (dim K a), Plane K r ⊤)
  inj : ∀ a, Function.Injective (map a ∘ interiorInclusion _)
  interior : ∀ a, range (map a ∘ interiorInclusion _) = {w | pivots a w}
  boundary : ∀ a z b, pivots b (map a (boundaryInclusion _ z)) → dim K b < dim K a
  support : ∀ a N, bounded a N → ∀ z, (map a z).space ≤ flag K N

lemma interior_embedding {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (f : C(Disk n,X)) (hi : Function.Injective (f ∘ interiorInclusion n))
    (hb : ∀ z, f (boundaryInclusion n z) ∉ range (f ∘ interiorInclusion n)) :
    IsEmbedding (f ∘ interiorInclusion n) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp
    (f.continuous.comp (continuous_subtype_val.subtype_mk _))) ?_⟩,hi⟩
  intro U hU
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp hU
  let D := (Subtype.val : Disk n → _) ⁻¹' Vᶜ
  have hd : IsCompact D := (hV.isClosed_compl.preimage continuous_subtype_val).isCompact
  apply isOpen_induced_iff.mpr
  refine ⟨_,(hd.image f.continuous).isClosed.isOpen_compl,?_⟩
  rw [← he]
  ext x
  constructor
  · intro h
    by_contra hx
    exact h ⟨interiorInclusion n x,hx,rfl⟩
  · rintro hx ⟨y,hy,ey⟩
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp y.property) with h|h
    · let u : OpenDisk n := ⟨y.val,Metric.mem_ball.mpr h⟩
      have hu : u = x := hi ey
      exact hy (show u ∈ Subtype.val ⁻¹' V from hu.symm ▸ hx)
    · exact hb ⟨y.val,Metric.mem_sphere.mpr h⟩ ⟨x,ey.symm⟩

namespace Disks
variable (D : Disks K r)
abbrev Label (K : Type) [RCLike K] (r n : ℕ) := {a : Index r // dim K a = n}

def disk (n : ℕ) (c : Label K r n) : C(Disk n, Plane K r ⊤) :=
  c.property ▸ D.map c.val

@[instance_reducible] def cells : CellStructure (Plane K r ⊤) where
  Cell := Label K r
  characteristic := D.disk

def labels (K : Type) [RCLike K] (r : ℕ) : (Σ n, Label K r n) ≃ Index r where
  toFun p := p.2.val
  invFun a := ⟨_,a,rfl⟩
  left_inv := by rintro ⟨_,a,rfl⟩; rfl
  right_inv := by intro; rfl

lemma open_eq (n : ℕ) (c : Label K r n) :
    range (D.disk n c ∘ interiorInclusion n) = {w | pivots c.val w} := by
  rcases c with ⟨a,rfl⟩
  exact D.interior a

lemma closed_test (U : Set (Plane K r ⊤))
    (h : ∀ a, IsClosed (D.map a ⁻¹' U)) : IsClosed U := by
  let := union_t2 K r
  apply isClosed_iSup_iff.mpr
  intro N
  apply isClosed_coinduced.mpr
  let i := extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top
  have eq : i ⁻¹' U = i ⁻¹' (⋃ a ∈ {a : Index r | bounded a N}, D.map a '' (D.map a ⁻¹' U)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨a,ha,_⟩ := unique_pivots (i w)
      have hb := (bounded_iff ha N).mpr ((stage_iff _ N).mp ⟨w,rfl⟩)
      have hm : i w ∈ range (D.map a ∘ interiorInclusion _) := by rw [D.interior]; exact ha
      obtain ⟨x,hx⟩ := hm
      change D.map a (interiorInclusion _ x) = i w at hx
      exact mem_iUnion₂.mpr ⟨a,hb,_,show D.map a (interiorInclusion _ x) ∈ U from hx.symm ▸
        (show i w ∈ U from hw), hx⟩
    · intro hw
      obtain ⟨a,_,x,hx,ex⟩ := mem_iUnion₂.mp hw
      exact show i w ∈ U from ex ▸ (show D.map a x ∈ U from hx)
  rw [eq]
  exact ((bounded_finite r N).isClosed_biUnion fun a _ =>
    ((h a).isCompact.image (D.map a).continuous).isClosed).preimage (embedding_plane K r N).continuous

lemma cw_exists : ∃ C : CWStructure (Plane K r ⊤), C.toCellStructure = D.cells := by
  classical
  let := union_t2 K r
  let _ := D.cells
  apply P202.Topology.weakCWConstructor
  · rintro _ ⟨a,rfl⟩
    apply interior_embedding (D.map a) (D.inj a)
    intro z h
    rw [D.interior] at h
    exact lt_irrefl _ (D.boundary a z a h)
  · rintro ⟨n,c⟩ _ ⟨m,d⟩ _ h
    apply disjoint_left.mpr
    intro x hx hy
    apply h
    apply (labels K r).injective
    apply (unique_pivots x).unique
    · exact show x ∈ {w | pivots c.val w} by rw [← D.open_eq n c]; exact hx
    · exact show x ∈ {w | pivots d.val w} by rw [← D.open_eq m d]; exact hy
  · apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha,_⟩ := unique_pivots x
    refine mem_iUnion₂.mpr ⟨dim K a,⟨a,rfl⟩,?_⟩
    change x ∈ range (D.map a ∘ interiorInclusion _)
    rw [D.interior]
    exact ha
  · rintro _ ⟨a,rfl⟩ z _
    obtain ⟨b,hb,_⟩ := unique_pivots (D.map a (boundaryInclusion _ z))
    refine mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨D.boundary a z b hb,
      mem_iUnion.mpr ⟨⟨b,rfl⟩,?_⟩⟩⟩
    change D.map a (boundaryInclusion _ z) ∈ range (D.map b ∘ interiorInclusion _)
    rw [D.interior]
    exact hb
  · rintro _ ⟨a,rfl⟩
    obtain ⟨N,hN⟩ := some_bound a
    refine ⟨((bounded_finite r N).image (labels K r).symm).toFinset,?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨b,hb,_⟩ := unique_pivots (D.map a z)
    refine mem_iUnion₂.mpr ⟨(labels K r).symm b,(Set.Finite.mem_toFinset _).mpr
      ⟨b,(bounded_iff hb N).mpr (D.support a N hN z),rfl⟩,?_⟩
    change D.map a z ∈ range (D.map b ∘ interiorInclusion _)
    rw [D.interior]
    exact hb
  · intro U
    exact ⟨fun h n c => h.preimage (D.disk n c).continuous,
      fun h => D.closed_test U fun a => h _ ⟨a,rfl⟩⟩

end Disks

section Transport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure Y]

@[instance_reducible] def pullCells (e : X ≃ₜ Y) : CellStructure X where
  Cell := Cell Y
  characteristic n c := ContinuousMap.comp ⟨e.symm,e.symm.continuous⟩ (characteristic Y n c)

lemma pullCW (e : X ≃ₜ Y) :
    ∃ C : CWStructure X, C.toCellStructure = pullCells e := by
  let _ := pullCells e
  let := e.symm.t2Space
  have mem (n) (c : Cell Y n) (x : X) : x ∈ openCell X n c ↔ e x ∈ openCell Y n c := by
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,(e.apply_symm_apply _).symm⟩
    · rintro ⟨z,h⟩
      exact ⟨z,e.symm_apply_eq.mpr h⟩
  apply P202.Topology.weakCWConstructor
  · intro n c
    exact e.symm.isEmbedding.comp (CWStructure.interior_embedding n c)
  · intro p hp q hq h
    apply disjoint_left.mpr
    intro x hx hy
    exact h (CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) (e x)
      ((mem _ _ _).mp hx) ((mem _ _ _).mp hy))
  · apply eq_univ_of_forall
    intro x
    have h : e x ∈ ⋃ n, ⋃ c : Cell Y n, openCell Y n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨n,c,(mem n c x).mpr hc⟩
  · intro n c z _
    have h := CWStructure.boundary_lands (X := Y) n c (mem_univ z)
    obtain ⟨m,hm,d,hd⟩ := by simpa only [skeletonLT,mem_iUnion] using h
    refine mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mem_iUnion.mpr ⟨d,(mem _ _ _).mpr ?_⟩⟩⟩
    exact (e.apply_symm_apply (boundaryMap Y n c z)).symm ▸ hd
  · intro n c
    obtain ⟨F,hF⟩ := CWStructure.closure_finite (X := Y) n c
    refine ⟨F,?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨d,hd,h⟩ := mem_iUnion₂.mp (hF ⟨z,rfl⟩)
    refine mem_iUnion₂.mpr ⟨d,hd,(mem _ _ _).mpr ?_⟩
    exact (e.apply_symm_apply (characteristic Y n c z)).symm ▸ h
  · intro U
    refine ⟨fun h n c => h.preimage (characteristic X n c).continuous,fun h => ?_⟩
    have hc : IsClosed (e.symm ⁻¹' U) :=
      (CWStructure.weak_topology _).mpr fun n c => h n c
    simpa using hc.preimage e.continuous

lemma restrictCW (i : X → Y) (hi : IsEmbedding i) (A : Subcomplex Y)
    (he : A.carrier = range i) :
    ∃ (_ : CWStructure X) (b : ∀ n, Cell X n ≃ A.cells n),
      ∀ n c z, i (characteristic X n c z) = characteristic Y n (b n c).val z := by
  let e : X ≃ₜ A := hi.toHomeomorph.trans (Homeomorph.setCongr he.symm)
  obtain ⟨C,b,hb⟩ := JointTopology.CWTopology.induced_conditional A
  obtain ⟨C₁,hs⟩ := pullCW e
  cases C₁
  rename_i S h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change S = pullCells e at hs
  subst S
  refine ⟨@CWStructure.mk _ _ (pullCells e) h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇,fun n => (b n).symm,?_⟩
  intro n c z
  have eq := hb n ((b n).symm c) z
  rw [Equiv.apply_symm_apply] at eq
  exact (congrArg Subtype.val (e.apply_symm_apply (characteristic A n c z))).trans eq

end Transport

namespace Disks
variable (D : Disks K r)


def assemble (D : Disks K r) (C : CWStructure (Plane K r ⊤))
    (he : C.toCellStructure = D.cells) :
    {M : Model K r // letI := M.cw
                      ∀ n (c : Cell (Plane K r ⊤) n), characteristic _ n c =
                        D.disk n ⟨M.label ⟨n,c⟩, M.dimension n c⟩} := by
  cases C
  rename_i S h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change S = D.cells at he
  subst S
  let C := @CWStructure.mk _ _ D.cells h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨⟨C,labels K r,fun n c => c.property, D.open_eq,?_⟩,?_⟩
  · intro N
    let sel (n : ℕ) : Set (Label K r n) := {c | bounded c.val N}
    have eq : (⋃ n, ⋃ c : sel n, openCell (Plane K r ⊤) n c.val) =
        range (extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top) := by
      ext w
      rw [stage_iff]
      constructor
      · intro hw
        obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hw
        have hp : pivots c.val.val w := by
          change w ∈ {v | pivots c.val.val v}
          rw [← D.open_eq n c.val]
          exact hc
        exact (bounded_iff hp N).mp c.property
      · intro hw
        obtain ⟨a,ha,_⟩ := unique_pivots w
        refine mem_iUnion₂.mpr ⟨_,⟨⟨a,rfl⟩,(bounded_iff ha N).mpr hw⟩,?_⟩
        change w ∈ range (D.map a ∘ interiorInclusion _)
        rw [D.interior]
        exact ha
    have cl : ∀ n (c : Label K r n), c ∈ sel n →
        closure (openCell (Plane K r ⊤) n c) ⊆ ⋃ m, ⋃ d : sel m, openCell _ m d.val := by
      rintro _ ⟨a,rfl⟩ ha
      rw [eq]
      apply closure_minimal _ (isCompact_range (D.map a).continuous).isClosed |>.trans
      · rintro _ ⟨z,rfl⟩
        exact (stage_iff _ N).mpr (D.support a N ha z)
      · rintro _ ⟨z,rfl⟩
        exact ⟨interiorInclusion _ z,rfl⟩
    let A : Subcomplex (Plane K r ⊤) := ⟨sel,cl⟩
    exact ⟨A,eq,fun _ _ => Iff.rfl,embedding_plane K r N,
      restrictCW _ (embedding_plane K r N) A eq⟩
  · exact fun _ _ => rfl

def model (D : Disks K r) := (D.assemble D.cw_exists.choose D.cw_exists.choose_spec).val

lemma characteristic_model (D : Disks K r) :
    letI := D.model.cw
    ∀ n (c : Cell (Plane K r ⊤) n), characteristic _ n c =
      D.disk n ⟨D.model.label ⟨n,c⟩, D.model.dimension n c⟩ :=
  (D.assemble D.cw_exists.choose D.cw_exists.choose_spec).property

end Disks

lemma disk_product {m n k : ℕ} (h : m = n + k) :
    ∃ e : (↥(Disk n) × ↥(Disk k)) ≃ₜ Disk m, ∀ x y,
      ‖(e (x,y)).val‖ < 1 ↔ ‖x.val‖ < 1 ∧ ‖y.val‖ < 1 := by
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,h])
  let S := Disk n ×ˢ Disk k
  have hc : Convex ℝ (L.toHomeomorph '' S) :=
    ((convex_closedBall _ _).prod (convex_closedBall _ _)).linear_image L.toLinearMap
  have hp : IsCompact (L.toHomeomorph '' S) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image L.continuous
  have hi : interior S = OpenDisk n ×ˢ OpenDisk k := by
    rw [interior_prod_eq,interior_closedBall _ one_ne_zero,interior_closedBall _ one_ne_zero]
  have hn : (interior (L.toHomeomorph '' S)).Nonempty := by
    rw [← L.toHomeomorph.image_interior,hi]
    exact ((Metric.nonempty_ball.mpr zero_lt_one).prod
      (Metric.nonempty_ball.mpr zero_lt_one)).image _
  obtain ⟨g,ho,he,_⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hp.isBounded
  rw [hp.isClosed.closure_eq] at he
  let e := L.toHomeomorph.trans g
  have hclosed : e '' S = Disk m := by rw [image_image] at he; exact he
  have hopen : e '' (OpenDisk n ×ˢ OpenDisk k) = OpenDisk m := by
    rw [← L.toHomeomorph.image_interior,hi,image_image] at ho; exact ho
  refine ⟨(Homeomorph.Set.prod _ _).symm.trans ((e.image S).trans
    (Homeomorph.setCongr hclosed)),?_⟩
  intro x y
  have ht : e (x.val,y.val) ∈ e '' (OpenDisk n ×ˢ OpenDisk k) ↔ (x.val,y.val) ∈ OpenDisk n ×ˢ OpenDisk k :=
    ⟨fun ⟨u,hu,h⟩ => e.injective h ▸ hu, fun hu => ⟨_,hu,rfl⟩⟩
  rw [hopen] at ht
  change ‖e (x.val,y.val)‖ < 1 ↔ _
  simpa only [OpenDisk,mem_prod,Metric.mem_ball,dist_zero_right] using ht

namespace Disks

def base (K : Type) [RCLike K] : Disks K 0 := by
  let := ((start K).1 ⊤).some
  let w := spanMap (standardFrame K (s := ⊤) (r := 0) le_top)
  have h0 (a : Index 0) : dim K a = 0 := by simp [dim]
  have uniq (a b : Index 0) : a = b := DFunLike.ext _ _ fun j => Fin.elim0 j
  refine ⟨fun _ => ContinuousMap.const _ w,?_,?_,?_,?_⟩
  · intro a
    rw [h0 a]
    exact fun _ _ _ => Subsingleton.elim _ _
  · intro a
    ext x
    obtain ⟨b,hb,_⟩ := unique_pivots x
    rw [uniq b a] at hb
    exact ⟨fun _ => hb,fun _ => ⟨⟨0,Metric.mem_ball_self zero_lt_one⟩,Subsingleton.elim _ _⟩⟩
  · intro a z
    exfalso
    generalize he : dim K a = n at z
    have hn := h0 a
    rw [hn] at he
    subst n
    have h := Metric.mem_sphere.mp z.property
    rw [Subsingleton.elim z.val 0,dist_self] at h
    exact zero_ne_one h
  · intro a N _ z
    obtain ⟨b,hb,_⟩ := unique_pivots w
    exact (bounded_iff hb N).mp (fun j => Fin.elim0 j)

def Step (D : Disks K r) (E : Disks K (r+1)) : Prop :=
  ∀ a : Index (r+1),
    let N := a (Fin.last r)
    let k := Module.finrank ℝ K * (N-r)
    let n := dim K (prefixIndex a)
    ∃ (e : (↥(Disk n) × ↥(Disk k)) ≃ₜ Disk (dim K a))
      (z : C(↥(Disk n) × ↥(Disk k), ℕ → K)),
      ∀ x : Disk n, let w := D.map (prefixIndex a) x
                    BijOn (fun y => z (x,y)) univ (fiber N w) ∧
                    ∀ y : Disk k,
                      (‖(e (x,y)).val‖ < 1 ↔ ‖x.val‖ < 1 ∧ ‖y.val‖ < 1) ∧
                      (lengthSq N (z (x,y)) < 1 ↔ ‖y.val‖ < 1) ∧
                      (E.map a (e (x,y))).space =
                        w.space ⊔ Submodule.span K {lastVector N (z (x,y))}

lemma recursive (D : ∀ r, Disks K r) (h : ∀ r, Step (D r) (D (r+1))) :
    recursiveDisks (fun r => (D r).model) := by
  intro r N
  dsimp only
  intro n c m b hc hb
  rw [(D r).characteristic_model n c,(D (r+1)).characteristic_model m b]
  generalize (D r).model.dimension n c = hn
  generalize (D (r+1)).model.dimension m b = hm
  generalize (D r).model.label ⟨n,c⟩ = d at *
  generalize (D (r+1)).model.label ⟨m,b⟩ = a at *
  have eq : prefixIndex a = d := DFunLike.ext _ _ hc
  subst d N
  clear c b hc
  subst n m
  exact h r a

theorem of_step (hs : ∀ (K : Type) [RCLike K] (r : ℕ) (D : Disks K r),
    ∃ E, Step D E) : ordinaryType := by
  intro K _
  let D : ∀ r, Disks K r := Nat.rec (base K) (fun r d => (hs K r d).choose)
  exact ⟨fun r => (D r).model, recursive D fun r => (hs K r (D r)).choose_spec⟩

end Disks

namespace Disks

abbrev kdim (K : Type) [RCLike K] (a : Index (r+1)) :=
  Module.finrank ℝ K * (a (Fin.last r) - r)
abbrev ProductDisk (K : Type) [RCLike K] (a : Index (r+1)) :=
  ↥(Disk (dim K (prefixIndex a))) × ↥(Disk (kdim K a))

structure Attachment (D : Disks K r) (a : Index (r+1)) where
  vector : C(ProductDisk K a, ℕ → K)
  bij : ∀ x, BijOn (fun y => vector (x,y)) univ
    (fiber (a (Fin.last r)) (D.map (prefixIndex a) x))
  norm : ∀ p, lengthSq (a (Fin.last r)) (vector p) < 1 ↔ ‖p.2.val‖ < 1
  plane : C(ProductDisk K a, Plane K (r+1) ⊤)
  formula : ∀ p, (plane p).space = (D.map (prefixIndex a) p.1).space ⊔
    Submodule.span K {lastVector (a (Fin.last r)) (vector p)}

def Recovers (K : Type) [RCLike K] (r : ℕ) : Prop :=
  ∀ (a : Index (r+1)) (v : Plane K (r+1) ⊤), pivots a v →
    let N := a (Fin.last r)
    ∃! p : Plane K r ⊤ × (ℕ → K), pivots (prefixIndex a) p.1 ∧
      p.2 ∈ fiber N p.1 ∧ lengthSq N p.2 < 1 ∧
      v.space = p.1.space ⊔ Submodule.span K {lastVector N p.2}

lemma dim_mono {a b : Index r} (h : ∀ j, b j ≤ a j) : dim K b ≤ dim K a :=
  Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (h j) _)

lemma disk_cases {n} (x : Disk n) :
    (∃ y, interiorInclusion n y = x) ∨ (∃ z, boundaryInclusion n z = x) := by
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp x.property) with h|h
  · exact .inl ⟨⟨x.val,Metric.mem_ball.mpr h⟩,rfl⟩
  · exact .inr ⟨⟨x.val,Metric.mem_sphere.mpr h⟩,rfl⟩

lemma disk_open {n} (x : Disk n) (h : ‖x.val‖ < 1) :
    ∃ y, interiorInclusion n y = x :=
  ⟨⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using h⟩,rfl⟩

lemma open_norm {n} (x : OpenDisk n) : ‖(interiorInclusion n x).val‖ < 1 := by
  simpa only [Metric.mem_ball,dist_zero_right,interiorInclusion] using x.property

lemma disk_dim (D : Disks K r) (a b : Index r) (x : Disk (dim K a))
    (h : pivots b (D.map a x)) : dim K b ≤ dim K a ∧ (dim K a ≤ dim K b → ‖x.val‖ < 1) := by
  rcases disk_cases x with ⟨y,rfl⟩ | ⟨z,rfl⟩
  · have hp : pivots a (D.map a (interiorInclusion _ y)) := by
      change D.map a _ ∈ {v | pivots a v}
      rw [← D.interior]
      exact ⟨y,rfl⟩
    have := (unique_pivots _).unique h hp
    subst b
    exact ⟨le_rfl,fun _ => open_norm y⟩
  · have hd := D.boundary a z b h
    exact ⟨hd.le,fun he => (hd.not_ge he).elim⟩

namespace Attachment
variable {D : Disks K r} {a : Index (r+1)} (A : Attachment D a)
lemma member (p : ProductDisk K a) :
    A.vector p ∈ fiber (a (Fin.last r)) (D.map (prefixIndex a) p.1) :=
  (A.bij p.1).mapsTo (mem_univ p.2)

lemma stage (p : ProductDisk K a) :
    (A.plane p).space ≤ flag K (a (Fin.last r)+1) := by
  rw [A.formula]
  exact sup_le ((D.support _ _ (prefix_bounded a) p.1).trans (flag_mono K (Nat.le_succ _)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (lastVector_mem (A.member p).1))

lemma drop (p : ProductDisk K a) {b : Index (r+1)} (hb : pivots b (A.plane p))
    (hd : ¬(‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1)) : dim K b < dim K a := by
  obtain ⟨c,hc,_⟩ := unique_pivots (D.map (prefixIndex a) p.1)
  have h1 : dim K (prefixIndex b) ≤ dim K c :=
    dim_mono (first_pivots hc hb (by rw [A.formula]; exact le_sup_left))
  have h2 := D.disk_dim _ _ _ hc
  have hl := Nat.le_of_lt_succ ((bounded_iff hb _).mpr (A.stage p) (Fin.last r))
  rw [dim_succ,dim_succ K a]
  by_cases hx : dim K c < dim K (prefixIndex a)
  · exact Nat.add_lt_add_of_lt_of_le (lt_of_le_of_lt h1 hx)
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hl _))
  · have hy : lengthSq (a (Fin.last r)) (A.vector p) = 1 :=
      le_antisymm (A.member p).2.1 (le_of_not_gt (fun h => hd
        ⟨h2.2 (le_of_not_gt hx),(A.norm p).mp h⟩))
    have l : (A.plane p).space ≤ flag K (a (Fin.last r)) := by
      rw [A.formula,lastVector_boundary hy]
      exact sup_le (D.support _ _ (prefix_bounded a) p.1)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (A.member p).1)
    have lt := (bounded_iff hb _).mpr l (Fin.last r)
    exact Nat.add_lt_add_of_le_of_lt (h1.trans h2.1)
      (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt_sub_right (pivot_lower b (Fin.last r)) lt)
        Module.finrank_pos)

def pair (p : ProductDisk K a) := (D.map (prefixIndex a) p.1,A.vector p)

lemma inside (p : ProductDisk K a) (h : ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1) :
    pivots (prefixIndex a) (A.pair p).1 ∧ pivots a (A.plane p) := by
  have hp : pivots (prefixIndex a) (D.map (prefixIndex a) p.1) := by
    obtain ⟨x,hx⟩ := disk_open _ h.1
    change D.map _ _ ∈ {v | pivots (prefixIndex a) v}
    rw [← D.interior]
    exact ⟨x,congrArg _ hx⟩
  exact ⟨hp,interior_pivots rfl hp (A.member p) ((A.norm p).mpr h.2) (A.formula p)⟩

lemma injective (recov : Recovers K r) (p q : ProductDisk K a)
    (hp : ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1) (hq : ‖q.1.val‖ < 1 ∧ ‖q.2.val‖ < 1)
    (he : A.plane p = A.plane q) : p = q := by
  have h := recov _ _ (A.inside p hp).2
  have e : A.pair p = A.pair q := h.unique
    ⟨(A.inside p hp).1,A.member p,(A.norm p).mpr hp.2,A.formula p⟩
    ⟨(A.inside q hq).1,A.member q,(A.norm q).mpr hq.2,by rw [he]; exact A.formula q⟩
  have eq : D.map (prefixIndex a) p.1 = D.map (prefixIndex a) q.1 := congrArg Prod.fst e
  have ex : p.1 = q.1 := by
    obtain ⟨x,hx⟩ := disk_open _ hp.1
    obtain ⟨y,hy⟩ := disk_open _ hq.1
    rw [← hx,← hy] at eq ⊢
    exact congrArg _ (D.inj _ eq)
  apply Prod.ext ex
  apply (A.bij p.1).injOn (mem_univ p.2) (mem_univ q.2)
  change A.vector p = A.vector (p.1,q.2)
  rw [ex]
  exact congrArg Prod.snd e

lemma onto (recov : Recovers K r) (v : Plane K (r+1) ⊤) (hv : pivots a v) :
    ∃ p, A.plane p = v ∧ ‖p.1.val‖ < 1 ∧ ‖p.2.val‖ < 1 := by
  obtain ⟨⟨w,z⟩,⟨hw,hz,hi,he⟩,_⟩ := recov a v hv
  have hm : w ∈ range (D.map (prefixIndex a) ∘ interiorInclusion _) := by
    rw [D.interior]
    exact hw
  obtain ⟨u,hu⟩ := hm
  let x := interiorInclusion _ u
  change D.map (prefixIndex a) x = w at hu
  subst w
  obtain ⟨y,_,hy⟩ := (A.bij x).surjOn hz
  change A.vector (x,y) = z at hy
  subst z
  refine ⟨(x,y),?_,open_norm u,(A.norm _).mp hi⟩
  have hspace : (A.plane (x,y)).space = v.space := (A.formula _).trans he.symm
  exact (Plane.mk.injEq ..).mpr hspace

end Attachment

lemma step (D : Disks K r) (recov : Recovers K r)
    (A : ∀ a, Attachment D a) : ∃ E, Step D E := by
  choose e he using fun a : Index (r+1) => disk_product (dim_succ K a)
  let f (a : Index (r+1)) : C(Disk (dim K a), Plane K (r+1) ⊤) :=
    ⟨fun x => (A a).plane ((e a).symm x),(A a).plane.continuous.comp (e a).symm.continuous⟩
  have hf (a : Index (r+1)) (x : Disk (dim K a)) :
      ‖x.val‖ < 1 ↔ ‖((e a).symm x).1.val‖ < 1 ∧ ‖((e a).symm x).2.val‖ < 1 := by
    simpa using he a ((e a).symm x).1 ((e a).symm x).2
  refine ⟨⟨f,?_,?_,?_,?_⟩,?_⟩
  · intro a x y h
    have eq := (A a).injective recov _ _ ((hf a _).mp (open_norm x))
      ((hf a _).mp (open_norm y)) h
    exact Subtype.ext (congrArg (Subtype.val : Disk (dim K a) → _) ((e a).symm.injective eq))
  · intro a
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ((A a).inside _ ((hf a _).mp (open_norm x))).2
    · intro hv
      obtain ⟨p,rfl,hp⟩ := (A a).onto recov v hv
      obtain ⟨x,hx⟩ := disk_open _ ((he a p.1 p.2).mpr hp)
      refine ⟨x,?_⟩
      change (A a).plane ((e a).symm (interiorInclusion _ x)) = _
      rw [hx,(e a).symm_apply_apply]
  · intro a z b hb
    apply (A a).drop _ hb
    intro h
    have lt := (hf a (boundaryInclusion _ z)).mpr h
    have eq : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    exact eq.not_lt lt
  · intro a N ha z
    exact ((A a).stage _).trans (flag_mono K (Nat.succ_le_of_lt (ha _)))
  · intro a
    refine ⟨e a,(A a).vector,fun x => ⟨(A a).bij x,fun y =>
      ⟨he a x y,(A a).norm (x,y),?_⟩⟩⟩
    change ((A a).plane ((e a).symm (e a (x,y)))).space = _
    rw [(e a).symm_apply_apply]
    exact (A a).formula (x,y)
end Disks

def clip (N : ℕ) : (ℕ → K) →ₗ[K] Euc K N :=
  eu.toLinearMap.comp (LinearMap.pi fun i => LinearMap.proj i.val)

def pad (N : ℕ) : Euc K N →ₗ[K] (ℕ → K) :=
  (standardFrame K (r := N) (s := ↑N) le_rfl).eval.comp eu.symm.toLinearMap

lemma clip_pad (v : Euc K N) : clip N (pad N v) = v := by
  ext i
  change (if h : i.val < N then v ⟨i.val,h⟩ else 0) = _
  rw [dite_eq_left i.isLt]

lemma pad_clip {x : ℕ → K} (hx : x ∈ flag K N) : pad N (clip N x) = x := by
  ext i
  change (if h : i < N then x i else 0) = _
  split
  · rfl
  · exact (hx i (by omega)).symm

lemma pad_mem (v : Euc K N) : pad N v ∈ flag K N :=
  supported (standardFrame K (r := N) le_rfl) _

lemma pad_inj (K : Type) [RCLike K] (N : ℕ) :
    Function.Injective (pad (K := K) N) := Function.LeftInverse.injective (g := clip N) clip_pad

lemma clip_inner (x y : ℕ → K) (N : ℕ) :
    inner K (clip N x) (clip N y) = ∑ i ∈ Finset.range N, star (x i) * y i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact eu_pair (fun i : Fin N => x i.val) (fun i => y i.val)

lemma clip_norm (x : ℕ → K) (N : ℕ) : ‖clip N x‖ ^ 2 = lengthSq N x := by
  rw [EuclideanSpace.norm_sq_eq,lengthSq,← Fin.sum_univ_eq_sum_range]
  rfl

def sectionSpace (N : ℕ) (S : Submodule K (ℕ → K)) := S.comap (pad N)

lemma section_map {S : Submodule K (ℕ → K)} (h : S ≤ flag K N) :
    (sectionSpace N S).map (pad N) = S := by
  rw [sectionSpace,Submodule.map_comap_eq,inf_eq_right]
  exact fun x hx => ⟨clip N x,pad_clip (h hx)⟩

lemma section_rank {S : Submodule K (ℕ → K)} (h : S ≤ flag K N) :
    Module.finrank K (sectionSpace N S) = Module.finrank K S := by
  have e := (Submodule.equivMapOfInjective _ (pad_inj K N) (sectionSpace N S)).finrank_eq
  rw [section_map h] at e
  exact e

lemma clip_mem {x : ℕ → K} {S : Submodule K (ℕ → K)} (h : S ≤ flag K N) (hx : x ∈ S) :
    clip N x ∈ sectionSpace N S := show pad N (clip N x) ∈ S by rw [pad_clip (h hx)]; exact hx

def isoBasis (S : Submodule K (Euc K N)) (h : Module.finrank K S = r) :
    Euc K r ≃ₗᵢ[K] S := ((stdOrthonormalBasis K S).reindex (finCongr h)).repr.symm

lemma basis_inner_aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace K E]
    (b : OrthonormalBasis (Fin r) K E) (x y : Euc K r) :
    inner K (b.repr.symm x) (b.repr.symm y) = inner K x y := b.repr.symm.inner_map_map x y

lemma basis_inner (T : Submodule K (Euc K N)) (h : Module.finrank K T = r) (x y : Euc K r) :
    inner K (isoBasis T h x).val (isoBasis T h y).val = inner K x y := by
  let B := isoBasis T h
  change inner K (B x) (B y) = _
  exact basis_inner_aux ((stdOrthonormalBasis K T).reindex (finCongr h)) x y

lemma represent {S : Submodule K (ℕ → K)} (h : S ≤ flag K N)
    (hr : Module.finrank K S = r) :
    ∃ a : Stiefel K r ↑N, LinearMap.range a.eval = S := by
  let B := isoBasis (sectionSpace N S) ((section_rank h).trans hr)
  let f : Std K r →ₗ[K] (ℕ → K) :=
    (pad N).comp ((sectionSpace N S).subtype.comp (B.toLinearEquiv.toLinearMap.comp eu.toLinearMap))
  have hi : Function.Injective f :=
    (pad_inj K N).comp (Subtype.val_injective.comp (B.injective.comp eu.injective))
  refine ⟨⟨f,hi,N,le_rfl,fun x => pad_mem (B (eu x)).val,?_⟩,?_⟩
  · intro x y
    have he (x : Std K r) : eu (fun i : Fin N => f x i.val) = (B (eu x)).val := clip_pad _
    rw [← eu_pair,he,he]
    exact (basis_inner (sectionSpace N S) ((section_rank h).trans hr) (eu x) (eu y)).trans (eu_pair x y)
  · change LinearMap.range f = _
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (B (eu x)).property
    · intro x hx
      let v : sectionSpace N S := ⟨clip N x,clip_mem h hx⟩
      obtain ⟨y,hy⟩ := B.surjective v
      obtain ⟨z,rfl⟩ := eu.surjective y
      exact ⟨z,(congrArg (fun b : sectionSpace N S => pad N b.val) hy).trans (pad_clip (h hx))⟩

lemma start_cut {a : Index (r+1)} {v : Plane K (r+1) ⊤} (hv : pivots a v)
    (hn : a (Fin.last r) = N) :
    ∃ w : Plane K r ⊤, w.space = v.space ⊓ flag K N ∧ pivots (prefixIndex a) w := by
  subst N
  have he (n : ℕ) (hn : n ≤ a (Fin.last r)) :
      flagRank v n = (Finset.univ.filter fun i => prefixIndex a i < n).card := by
    rw [flagRank,hv n,Finset.card_filter,Finset.card_filter,
      Fin.sum_univ_castSucc (n := r) (fun i => if a i < n then 1 else 0),
      ite_eq_right (not_lt.mpr hn),add_zero]
    rfl
  have hr : flagRank v (a (Fin.last r)) = r := by
    rw [he _ le_rfl,Finset.filter_true_of_mem (fun j _ => prefix_bounded a j),Finset.card_fin]
  obtain ⟨b,hb⟩ := represent inf_le_right (show Module.finrank K ↥(v.space ⊓
    flag K (a (Fin.last r))) = r from hr)
  refine ⟨extendPlane le_top (spanMap b),hb,?_⟩
  intro n
  change Module.finrank K ↥(LinearMap.range b.eval ⊓ flag K n) = _
  rw [hb]
  rcases le_total n (a (Fin.last r)) with h|h
  · rw [inf_assoc,inf_eq_right.mpr (flag_mono K h)]
    exact he n h
  · rw [inf_eq_left.mpr (inf_le_right.trans (flag_mono K h)),
      Finset.filter_true_of_mem (fun j _ => lt_of_lt_of_le (prefix_bounded a j) h),Finset.card_fin]
    exact hr

lemma clip_succ (x : ℕ → K) (N : ℕ) (h : x ∈ flag K (N+1)) :
    x = pad N (clip N x) + Pi.single N (x N) := by
  ext i
  change x i = (if _ : i < N then x i else 0) + (Pi.single N (x N) : ℕ → K) i
  rcases lt_trichotomy i N with hl|rfl|hl
  · simp [hl,hl.ne]
  · simp
  · simp [hl.not_gt,hl.ne',h i hl]

lemma clip_lastVector (z : ℕ → K) (N : ℕ) :
    clip N (lastVector N z) = clip N z := by
  ext i
  change lastVector N z i.val = z i.val
  simp [lastVector,i.isLt.ne]

lemma lastVector_unit {z : ℕ → K} {w : Plane K r ⊤} (hz : z ∈ fiber N w) :
    ‖clip (N+1) (lastVector N z)‖ = 1 := by
  have h : ‖clip (N+1) (lastVector N z)‖ ^ 2 = 1 := by
    rw [clip_norm,lengthSq,Finset.sum_range_succ,lastVector_coord hz.1,RCLike.norm_ofReal,
      sq_abs,Real.sq_sqrt (sub_nonneg.mpr hz.2.1)]
    rw [show (∑ i ∈ Finset.range N, ‖lastVector N z i‖ ^ 2) = lengthSq N z by
      exact (clip_norm (lastVector N z) N).symm.trans (by rw [clip_lastVector,clip_norm])]
    ring
  nlinarith [norm_nonneg (clip (N+1) (lastVector N z))]

lemma lastVector_ortho {w : Plane K r ⊤} (hw : w.space ≤ flag K N)
    {z : ℕ → K} (hz : z ∈ fiber N w) :
    clip (N+1) (lastVector N z) ∈ (sectionSpace (N+1) w.space)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  have h : pad (N+1) u ∈ w.space := hu
  have e := hz.2.2 _ h
  rw [← clip_inner,← clip_lastVector z N] at e
  have eq := clip_inner (pad (N+1) u) (lastVector N z) (N+1)
  rw [clip_pad,Finset.sum_range_succ,hw h _ le_rfl,star_zero,zero_mul,add_zero,
    ← clip_inner,e] at eq
  exact eq

lemma normalize_tail (u : Euc K N) :
    ∃ (t : ℝ), 0 < t ∧ lengthSq N (pad N ((t : K) • u)) < 1 ∧
      Real.sqrt (1 - lengthSq N (pad N ((t : K) • u))) = t := by
  let t := (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t ^ 2 * (1 + ‖u‖ ^ 2) = 1 := by
    rw [show t = _ from rfl,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  have eq : 1 - lengthSq N (pad N ((t : K) • u)) = t ^ 2 := by
    rw [← clip_norm,clip_pad,norm_smul,RCLike.norm_ofReal,abs_of_pos ht,mul_pow]
    nlinarith
  refine ⟨t,ht,by linarith [sq_pos_of_pos ht],?_⟩
  rw [eq,Real.sqrt_sq ht.le]

lemma lastVector_unique {z u : ℕ → K} {w : Plane K r ⊤} (hw : w.space ≤ flag K N)
    (hz : z ∈ fiber N w) (hu : u ∈ fiber N w)
    (hz' : lengthSq N z < 1) (_hu' : lengthSq N u < 1)
    (he : lastVector N u ∈ w.space ⊔ Submodule.span K {lastVector N z}) : u = z := by
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp he
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have eq : x = 0 := by
    have h1 := clip_mem (hw.trans (flag_mono K (Nat.le_succ N))) hx
    have h2 := (sectionSpace (N+1) w.space)ᗮ.sub_mem (lastVector_ortho hw hu)
      ((sectionSpace (N+1) w.space)ᗮ.smul_mem c (lastVector_ortho hw hz))
    rw [← map_smul,← map_sub,← he,add_sub_cancel_right] at h2
    have h3 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h2 _ h1)
    rw [← pad_clip (hw.trans (flag_mono K (Nat.le_succ N)) hx),h3,map_zero]
  rw [eq,zero_add] at he
  have hc := congrArg (fun f => ‖clip (N+1) f‖) he
  rw [map_smul,norm_smul,lastVector_unit hz,lastVector_unit hu,mul_one] at hc
  have h := congrFun he N
  rw [Pi.smul_apply,smul_eq_mul,lastVector_coord hz.1,lastVector_coord hu.1] at h
  have hn := congrArg norm h
  rw [norm_mul,hc,one_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg
    (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  rw [← hn] at h
  have one : c = 1 := mul_right_cancel₀ (RCLike.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (sub_pos.mpr hz')).ne' : ((Real.sqrt (1-lengthSq N z)) : K) ≠ 0)
    (h.trans (one_mul _).symm)
  rw [one,one_smul,lastVector,lastVector,hn] at he
  exact (add_right_cancel he).symm

lemma plane_span {v : Plane K (r+1) ⊤} {w : Plane K r ⊤} (hle : w.space ≤ v.space)
    {x : ℕ → K} (hx : x ∈ v.space) (hn : x ∉ w.space) :
    v.space = w.space ⊔ Submodule.span K {x} := by
  let := plane_finite v
  let := plane_finite w
  symm
  apply Submodule.eq_of_le_of_finrank_eq
    (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
  have hd := Submodule.disjoint_span_singleton.mpr (fun h => (hn h).elim)
  have hr := w.space.finrank_sup_add_finrank_inf_eq (Submodule.span K {x})
  rw [hd.eq_bot,finrank_bot,add_zero,plane_rank,finrank_span_singleton
    (show x ≠ 0 from fun h => hn (h.symm ▸ w.space.zero_mem))] at hr
  exact hr.trans (plane_rank v).symm

lemma outside_coord {v : Plane K (r+1) ⊤} {w : Plane K r ⊤}
    (hv : v.space ≤ flag K (N+1)) (hw : w.space = v.space ⊓ flag K N) :
    ∃ x ∈ v.space, x N = 1 := by
  by_contra! h
  have eq : v.space ≤ flag K N := by
    intro x hx i hi
    rcases eq_or_lt_of_le hi with rfl|hl
    · by_contra hn
      exact h _ (v.space.smul_mem (x N)⁻¹ hx) (inv_mul_cancel₀ hn)
    · exact hv hx i hl
  rw [inf_eq_left.mpr eq] at hw
  have := congrArg (fun S : Submodule K (ℕ → K) => Module.finrank K S) hw
  rw [plane_rank,plane_rank] at this
  omega

lemma recover_vector {v : Plane K (r+1) ⊤} {w : Plane K r ⊤}
    (hv : v.space ≤ flag K (N+1)) (hw : w.space = v.space ⊓ flag K N) :
    ∃ z ∈ fiber N w, lengthSq N z < 1 ∧
      v.space = w.space ⊔ Submodule.span K {lastVector N z} := by
  obtain ⟨x,hx,he⟩ := outside_coord hv hw
  have hwN : w.space ≤ flag K N := hw ▸ inf_le_right
  have hwv : w.space ≤ v.space := hw ▸ inf_le_left
  let T := sectionSpace N w.space
  let b := T.starProjection (clip N x)
  let u := clip N x - b
  obtain ⟨t,ht,hi,hs⟩ := normalize_tail u
  let z := pad N ((t : K) • u)
  have hz : z ∈ fiber N w := by
    refine ⟨pad_mem _,hi.le,?_⟩
    intro y hy
    rw [← clip_inner,show clip N z = _ from clip_pad _]
    exact (Submodule.mem_orthogonal _ _).mp
      (Tᗮ.smul_mem (t : K) (Submodule.sub_starProjection_mem_orthogonal _)) _
        (clip_mem hwN hy)
  have hx' := clip_succ x N (hv hx)
  rw [he] at hx'
  have eq : lastVector N z = (t : K) • (x - pad N b) := by
    unfold lastVector
    rw [show Real.sqrt (1 - lengthSq N z) = t from hs]
    change pad N ((t : K) • (clip N x - b)) + _ = _
    rw [map_smul,map_sub,show x - pad N b = pad N (clip N x) - pad N b + Pi.single N 1 from
      (congrArg (· - pad N b) hx').trans (by abel),smul_add]
    congr 1
    ext i
    by_cases hi : i = N <;> simp [hi]
  refine ⟨z,hz,hi,plane_span hwv ?_ ?_⟩
  · rw [eq]
    exact v.space.smul_mem _ (v.space.sub_mem hx (hwv (T.starProjection_apply_mem _)))
  · intro hh
    have en := hwN hh N le_rfl
    rw [lastVector_coord hz.1,show Real.sqrt (1 - lengthSq N z) = t from hs] at en
    exact (RCLike.ofReal_ne_zero.mpr ht.ne') en

theorem recovers (K : Type) [RCLike K] (r : ℕ) : Disks.Recovers K r := by
  intro a v hv
  let N := a (Fin.last r)
  have hle : v.space ≤ flag K (N+1) :=
    (bounded_iff hv _).mp (fun j => Nat.lt_succ_of_le (a.monotone (Fin.le_last j)))
  obtain ⟨w,hw,hp⟩ := start_cut hv (show a (Fin.last r) = N from rfl)
  obtain ⟨z,hz,hi,he⟩ := recover_vector hle hw
  refine ⟨(w,z),⟨hp,hz,hi,he⟩,?_⟩
  rintro ⟨w',z'⟩ ⟨hp',hz',hi',he'⟩
  change v.space = w'.space ⊔ Submodule.span K {lastVector N z'} at he'
  have h' : w'.space ≤ flag K N := (bounded_iff hp' N).mp (prefix_bounded a)
  have eq : w = w' := by
    have e : w.space = w'.space := by
      rw [hw,he',lastVector_cut h' hz'.1 hi' le_rfl,inf_eq_left.mpr h']
    exact (Plane.mk.injEq ..).mpr e
  subst w'
  have hm : lastVector N z' ∈ w.space ⊔ Submodule.span K {lastVector N z} := by
    rw [← he,he']
    exact Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
  exact Prod.ext rfl (lastVector_unique h' hz hz' hi hi' hm)

def isoSet (K : Type) [RCLike K] (r N : ℕ) : Set (Euc K r →L[K] Euc K N) :=
  {f | ∀ x y, inner K (f x) (f y) = inner K x y}

lemma compact_iso (K : Type) [RCLike K] (r N : ℕ) : CompactSpace (isoSet K r N) := by
  let := FiniteDimensional.proper K (Euc K r →L[K] Euc K N)
  have hc : IsClosed (isoSet K r N) := by
    rw [isoSet,ofPred_forall]
    apply isClosed_iInter
    intro x
    rw [ofPred_forall]
    apply isClosed_iInter
    intro y
    exact isClosed_eq ((continuous_id.clm_apply continuous_const).inner
      (continuous_id.clm_apply continuous_const)) continuous_const
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall 0 1).of_isClosed_subset hc
  intro f hf
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (LinearMap.isometryOfInner f.toLinearMap hf).norm_toContinuousLinearMap_le

def isoFrame (f : isoSet K r N) : Stiefel K r ↑N where
  eval := (pad N).comp (f.val.toLinearMap.comp eu.toLinearMap)
  inj := (pad_inj K N).comp ((LinearMap.isometryOfInner f.val.toLinearMap
    f.property).injective.comp eu.injective)
  orth := by
    refine ⟨N,le_rfl,fun x => pad_mem (f.val (eu x)),?_⟩
    intro x y
    change pairing (fun i : Fin N => pad N (f.val (eu x)) i.val)
      (fun i => pad N (f.val (eu y)) i.val) = _
    rw [← eu_pair]
    change inner K (clip N (pad N _)) (clip N (pad N _)) = _
    rw [clip_pad,clip_pad,f.property,eu_pair]

lemma compact_planes (K : Type) [RCLike K] (r N : ℕ) : CompactSpace (Plane K r ↑N) := by
  let := compact_iso K r N
  have hc : Continuous (isoFrame (K := K) (r := r) (N := N)) := by
    rw [continuous_induced_rng]
    refine continuous_pi fun j => ?_
    have cv : Continuous (fun f : isoSet K r N => f.val (eu (Pi.single j (1 : K)))) :=
      continuous_subtype_val.clm_apply continuous_const
    exact (pad (K := K) N).continuous_of_finiteDimensional.comp cv
  apply Function.Surjective.compactSpace (f := spanMap ∘ isoFrame)
    (continuous_coinduced_rng.comp hc)
  intro w
  have h : w.space ≤ flag K N := (stage_iff (extendPlane le_top w) _).mp ⟨w,rfl⟩
  let T := sectionSpace N w.space
  let hr : Module.finrank K T = r := (section_rank h).trans (plane_rank w)
  let f := T.subtype.comp (isoBasis T hr).toLinearEquiv.toLinearMap
  let F : isoSet K r N := ⟨LinearMap.toContinuousLinearMap f,basis_inner T hr⟩
  refine ⟨F,?_⟩
  have le : (spanMap (isoFrame F)).space ≤ w.space := by
    rintro _ ⟨x,rfl⟩
    exact (isoBasis T hr (eu x)).property
  let := plane_finite w
  exact (Plane.mk.injEq ..).mpr (Submodule.eq_of_le_of_finrank_eq le ((plane_rank (spanMap (isoFrame F))).trans (plane_rank w).symm))

lemma finite_inner (a : Stiefel K r ↑N) (x y : Std K r) :
    inner K (clip N (a.eval x)) (clip N (a.eval y)) = pairing x y := by
  obtain ⟨m,hm,hz,hp⟩ := a.orth
  rw [clip_inner,← hp,pairing,
    Fin.sum_univ_eq_sum_range (fun i => star (a.eval x i) * a.eval y i)]
  symm
  apply Finset.sum_subset (Finset.range_mono (WithTop.coe_le_coe.mp hm))
  intro i _ hi
  rw [hz y i (le_of_not_gt (by simpa using hi)),mul_zero]

def projAxes (w : Plane K r ↑N) (i : Fin N) :=
  (sectionSpace N w.space).starProjection (EuclideanSpace.single i 1)

lemma projAxes_span (a : Stiefel K r ↑N) (i : Fin N) :
    projAxes (spanMap a) i = clip N (a.eval (row a i.val)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change pad N (clip N _) ∈ LinearMap.range a.eval
    rw [pad_clip (supported a _)]
    exact ⟨_,rfl⟩
  · intro w hw
    obtain ⟨x,hx⟩ : pad N w ∈ LinearMap.range a.eval := hw
    have eq := congrArg (clip N) hx
    rw [clip_pad] at eq
    rw [← eq,inner_sub_left,EuclideanSpace.inner_single_left,finite_inner,pair_row,
      map_one,one_mul]
    exact sub_self _

lemma finite_supported (w : Plane K r ↑N) : w.space ≤ flag K N :=
  (stage_iff (extendPlane le_top w) N).mp ⟨w,rfl⟩

lemma clip_cont (K : Type) [RCLike K] (N : ℕ) : Continuous (clip (K := K) N) :=
  eu.continuous.comp (continuous_pi fun i : Fin N => continuous_apply i.val)

lemma axes_embedding (K : Type) [RCLike K] (r N : ℕ) :
    IsEmbedding (projAxes (K := K) (r := r) (N := N)) := by
  let := compact_planes K r N
  have hc : Continuous (projAxes (K := K) (r := r) (N := N)) := by
    apply continuous_coinduced_dom.mpr
    refine continuous_pi fun i => ?_
    simp only [Function.comp_apply,projAxes_span]
    apply (clip_cont K N).comp
    have h : Continuous (columns : Stiefel K r ↑N → _) := continuous_induced_dom
    refine continuous_pi fun j => ?_
    simp only [row_eval,row]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply j).comp ((continuous_apply k).comp h)).mul
        ((continuous_apply i.val).comp ((continuous_apply k).comp h)).star
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro w v he
  have hp : (sectionSpace N w.space).starProjection =
      (sectionSpace N v.space).starProjection := by
    ext x i
    have eq := congrArg (fun u => inner K u x) (congrFun he i)
    change inner K ((sectionSpace N w.space).starProjection (EuclideanSpace.single i 1)) x =
      inner K ((sectionSpace N v.space).starProjection (EuclideanSpace.single i 1)) x at eq
    rw [Submodule.inner_starProjection_left_eq_right,Submodule.inner_starProjection_left_eq_right,
      EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,map_one,one_mul,one_mul] at eq
    exact eq
  have eq : sectionSpace N w.space = sectionSpace N v.space := by
    ext x
    rw [← Submodule.starProjection_eq_self_iff,← Submodule.starProjection_eq_self_iff,hp]
  have h := congrArg (Submodule.map (pad N)) eq
  rw [section_map (finite_supported w),section_map (finite_supported v)] at h
  exact (Plane.mk.injEq ..).mpr h

variable {X : Type} [TopologicalSpace X]

lemma section_family (S : X → Submodule K (Euc K N))
    (hr : ∀ x, Module.finrank K (S x) = r)
    (hc : ∀ i, Continuous fun x => (S x).starProjection (EuclideanSpace.single i 1)) :
    ∃ w : C(X, Plane K r ↑N), ∀ x, (w x).space = (S x).map (pad N) := by
  have ex (x : X) : ∃ w : Plane K r ↑N, w.space = (S x).map (pad N) := by
    have hl : (S x).map (pad N) ≤ flag K N := by
      rintro _ ⟨u,_,rfl⟩
      exact pad_mem u
    have hd := (Submodule.equivMapOfInjective _ (pad_inj K N) (S x)).finrank_eq
    obtain ⟨a,ha⟩ := represent hl (hd.symm.trans (hr x))
    exact ⟨spanMap a,ha⟩
  choose w hw using ex
  refine ⟨⟨w,?_⟩,hw⟩
  apply (axes_embedding K r N).continuous_iff.mpr
  refine continuous_pi fun i => ?_
  have eq (x : X) : sectionSpace N (w x).space = S x :=
    Submodule.map_injective_of_injective (pad_inj K N)
      ((section_map (finite_supported _)).trans (hw x))
  simp only [Function.comp_apply,projAxes,eq]
  exact hc i

lemma section_cont {w : X → Plane K r ⊤} (hw : Continuous w)
    (hs : ∀ x, (w x).space ≤ flag K N) (i : Fin N) :
    Continuous fun x => (sectionSpace N (w x).space).starProjection (EuclideanSpace.single i 1) := by
  choose v hv using fun x => (stage_iff (w x) N).mpr (hs x)
  have hc : Continuous v := (embedding_plane K r N).continuous_iff.mpr
    ((show extendPlane le_top ∘ v = w from funext hv).symm ▸ hw)
  have h := ((continuous_apply i).comp (axes_embedding K r N).continuous).comp hc
  exact h.congr fun x => by rw [← hv x]; rfl

lemma complement_family (w : C(X, Plane K r ⊤)) (hs : ∀ x, (w x).space ≤ flag K N) :
    ∃ v : C(X, Plane K (N-r) ↑N), ∀ x,
      (v x).space = (sectionSpace N (w x).space)ᗮ.map (pad N) := by
  apply section_family
  · intro x
    have h := (sectionSpace N (w x).space).finrank_add_finrank_orthogonal
    rw [section_rank (hs x),plane_rank,finrank_euclideanSpace_fin] at h
    omega
  · intro i
    simp_rw [Submodule.starProjection_orthogonal_val]
    exact continuous_const.sub (section_cont w.continuous hs i)

lemma proj_sup {E : Type} [NormedAddCommGroup E] [InnerProductSpace K E]
    [FiniteDimensional K E] (T : Submodule K E) (u : E) (hu : u ∈ Tᗮ)
    (hn : ‖u‖ = 1) (x : E) :
    (T ⊔ Submodule.span K {u}).starProjection x =
    T.starProjection x + inner K u x • u := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.mem_sup.mpr ⟨_,T.starProjection_apply_mem _,_,
      Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩
  · have le : Tᗮ ⊓ (Submodule.span K {u})ᗮ ≤ (T ⊔ Submodule.span K {u})ᗮ := by
      intro y hy
      apply (Submodule.mem_orthogonal _ _).mpr
      intro b hb
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hb
      rw [inner_add_left,(Submodule.mem_orthogonal _ _).mp hy.1 v hv,
        (Submodule.mem_orthogonal _ _).mp hy.2 w hw,add_zero]
    apply le
    rw [Submodule.mem_inf,← sub_sub]
    refine ⟨Tᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal _) (Tᗮ.smul_mem _ hu),?_⟩
    have h0 := (Submodule.mem_orthogonal' _ _).mp hu _ (T.starProjection_apply_mem x)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,inner_sub_right,
      inner_smul_right,inner_self_eq_norm_sq_to_K,hn,h0]
    simp

lemma last_cont (K : Type) [RCLike K] (N : ℕ) :
    Continuous (lastVector (K := K) N) := by
  have h : Continuous (lengthSq (K := K) N) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2
  unfold lastVector
  apply continuous_id.add
  refine continuous_pi fun i => ?_
  by_cases hi : i = N
  · subst i
    simp only [Pi.single_eq_same]
    exact RCLike.continuous_ofReal.comp (continuous_const.sub h).sqrt
  · simp only [Pi.single_eq_of_ne hi]
    exact continuous_const

lemma attach_family (w : C(X, Plane K r ⊤)) (hs : ∀ x, (w x).space ≤ flag K N)
    (z : C(X,ℕ → K)) (hz : ∀ x, z x ∈ fiber N (w x)) :
    ∃ v : C(X, Plane K (r+1) ⊤), ∀ x,
      (v x).space = (w x).space ⊔ Submodule.span K {lastVector N (z x)} := by
  let T (x : X) := sectionSpace (N+1) (w x).space
  let u (x : X) := clip (N+1) (lastVector N (z x))
  have hc : Continuous u := (clip_cont K _).comp ((last_cont K N).comp z.continuous)
  have hl (x) : (w x).space ≤ flag K (N+1) := (hs x).trans (flag_mono K (Nat.le_succ _))
  have hr (x) : Module.finrank K ↥(T x ⊔ Submodule.span K {u x}) = r+1 := by
    have hn : u x ∉ T x := by
      intro h
      have eq := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
        (lastVector_ortho (hs x) (hz x)) _ h)
      have h1 : ‖u x‖ = 1 := lastVector_unit (hz x)
      rw [show u x = 0 from eq,norm_zero] at h1
      exact zero_ne_one h1
    rw [Submodule.finrank_sup_span_singleton hn,section_rank (hl x),plane_rank]
  have hp (i : Fin (N+1)) : Continuous fun x =>
      (T x ⊔ Submodule.span K {u x}).starProjection (EuclideanSpace.single i 1) := by
    apply ((section_cont w.continuous hl i).add
      ((hc.inner (𝕜 := K) (continuous_const (y := EuclideanSpace.single i 1))).smul hc)).congr
    intro x
    exact (proj_sup (T x) (u x) (lastVector_ortho (hs x) (hz x)) (lastVector_unit (hz x)) _).symm
  obtain ⟨v,hv⟩ := section_family _ hr hp
  refine ⟨⟨_,(embedding_plane K _ _).continuous.comp v.continuous⟩,?_⟩
  intro x
  change (v x).space = _
  rw [hv,Submodule.map_sup,section_map (hl x),Submodule.map_span,image_singleton]
  exact congrArg (fun y => (w x).space ⊔ Submodule.span K {y})
    (pad_clip (lastVector_mem (hz x).1))

lemma disk_frame {n : ℕ} (w : C(Disk n, Plane K r ↑N)) :
    ∃ a : C(Disk n, Stiefel K r ↑N), ∀ x, spanMap (a x) = w x := by
  by_cases hr : 1 ≤ r
  · obtain ⟨B,hB,_,num,_⟩ := (Charts.principal K r hr).1 N
    have lifts := (JointTopology.Covering.principal.{0,0} B num).1.2.1 (Disk n)
    rw [hB] at lifts
    let H : C(↥(Disk n) × unitInterval, Disk n) := {
      toFun p := ⟨p.2.val • p.1.val,by
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.2.property.1]
        have h : ‖p.1.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using p.1.property
        exact (mul_le_of_le_one_left (norm_nonneg _) p.2.property.2).trans h⟩
      continuous_toFun := by apply Continuous.subtype_mk; exact continuous_snd.subtype_val.smul continuous_fst.subtype_val }
    let o : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨a,ha⟩ := span_surjective (w o)
    obtain ⟨f,_,hf,_⟩ := lifts (w.comp H) (ContinuousMap.const _ a) (by
      intro x
      have he : H (x,0) = o := Subtype.ext (zero_smul ℝ x.val)
      exact ha.trans (congrArg w he.symm))
    refine ⟨⟨fun x => f (x,1),f.continuous.comp (continuous_id.prodMk continuous_const)⟩,?_⟩
    intro x
    exact (hf (x,1)).trans (congrArg w (show H (x,1) = x from Subtype.ext (one_smul ℝ x.val)))
  · obtain rfl : r = 0 := by omega
    let := ((start K).1 ↑N).some
    exact ⟨ContinuousMap.const _ (standardFrame K (by simp)),fun _ => Subsingleton.elim _ _⟩

def realCoordinates (K : Type) [RCLike K] (k : ℕ) :
    Euc ℝ (Module.finrank ℝ K * k) ≃ₗᵢ[ℝ] Euc K k :=
  ((stdOrthonormalBasis ℝ (Euc K k)).reindex (finCongr (by
    rw [← Module.finrank_mul_finrank ℝ K (Euc K k),finrank_euclideanSpace_fin]))).repr.symm

lemma fiber_iff {w : Plane K r ⊤} (h : w.space ≤ flag K N) (z : ℕ → K) :
    z ∈ fiber N w ↔ z ∈ (sectionSpace N w.space)ᗮ.map (pad N) ∧ lengthSq N z ≤ 1 := by
  constructor
  · rintro ⟨hz,hl,ho⟩
    refine ⟨⟨clip N z,?_,pad_clip hz⟩,hl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    have eq := ho _ (show pad N u ∈ w.space from hu)
    rw [← clip_inner,clip_pad] at eq
    exact eq
  · rintro ⟨⟨u,hu,rfl⟩,hl⟩
    refine ⟨pad_mem u,hl,?_⟩
    intro v hv
    rw [← clip_inner,clip_pad]
    exact (Submodule.mem_orthogonal _ _).mp hu _ (clip_mem h hv)

def frameEval (a : Stiefel K r ↑N) (x : Euc ℝ (Module.finrank ℝ K * r)) : ℕ → K :=
  a.eval (eu.symm (realCoordinates K r x))

lemma frame_length (a : Stiefel K r ↑N) (x : Euc ℝ (Module.finrank ℝ K * r)) :
    lengthSq N (frameEval a x) = ‖x‖ ^ 2 := by
  let y := eu.symm (realCoordinates K r x)
  have he := finite_inner a y y
  rw [← eu_pair,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  rw [← clip_norm]
  have hy : eu y = realCoordinates K r x := eu.apply_symm_apply _
  rw [hy,LinearIsometryEquiv.norm_map] at he
  apply RCLike.ofReal_injective (K := K)
  rw [RCLike.ofReal_pow,RCLike.ofReal_pow]
  exact he

lemma frame_cont {n : ℕ} (a : C(Disk n, Stiefel K r ↑N)) :
    Continuous fun p : ↥(Disk n) × ↥(Disk (Module.finrank ℝ K * r)) =>
      frameEval (a p.1) p.2.val := by
  have hc : Continuous (columns : Stiefel K r ↑N → _) := continuous_induced_dom
  refine continuous_pi fun i => ?_
  simp only [frameEval,row_eval]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).comp ((continuous_apply j).comp
      (hc.comp (a.continuous.comp continuous_fst)))).mul
      ((continuous_apply j).comp (eu.symm.continuous.comp
        ((realCoordinates K r).continuous.comp continuous_snd.subtype_val)))

lemma frame_bij {w : Plane K r ⊤} (h : w.space ≤ flag K N)
    (a : Stiefel K (N-r) ↑N)
    (ha : LinearMap.range a.eval = (sectionSpace N w.space)ᗮ.map (pad N)) :
    BijOn (fun y : Disk (Module.finrank ℝ K * (N-r)) => frameEval a y.val) univ (fiber N w) := by
  constructor
  · intro y _
    rw [fiber_iff h,← ha]
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [frame_length]
    have hy : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
    nlinarith [norm_nonneg y.val]
  constructor
  · intro x _ y _ e
    exact Subtype.ext ((realCoordinates K _).injective (eu.symm.injective (a.inj e)))
  · intro z hz
    rw [fiber_iff h,← ha] at hz
    obtain ⟨⟨y,rfl⟩,hl⟩ := hz
    obtain ⟨u,rfl⟩ := eu.symm.surjective y
    obtain ⟨x,rfl⟩ := (realCoordinates K (N-r)).surjective u
    change lengthSq N (frameEval a x) ≤ 1 at hl
    rw [frame_length] at hl
    have hx : ‖x‖ ≤ 1 := by nlinarith
    exact ⟨⟨x,by rwa [Metric.mem_closedBall,dist_zero_right]⟩,mem_univ _,rfl⟩

lemma attachment_exists (D : Disks K r) (a : Index (r+1)) : Nonempty (Disks.Attachment D a) := by
  let N := a (Fin.last r)
  let w := D.map (prefixIndex a)
  have hw : ∀ x, (w x).space ≤ flag K N := D.support _ _ (prefix_bounded a)
  obtain ⟨v,hv⟩ := complement_family w hw
  obtain ⟨f,hf⟩ := disk_frame v
  let z : C(Disks.ProductDisk K a, ℕ → K) :=
    ⟨fun p => frameEval (f p.1) p.2.val,frame_cont f⟩
  have bij (x) : BijOn (fun y => z (x,y)) univ (fiber N (w x)) := by
    exact frame_bij (hw x) (f x) ((congrArg Plane.space (hf x)).trans (hv x))
  let W : C(Disks.ProductDisk K a, Plane K r ⊤) := ⟨fun p => w p.1,w.continuous.comp continuous_fst⟩
  obtain ⟨g,hg⟩ := attach_family W (fun p => hw p.1) z
    (fun p => (bij p.1).mapsTo (mem_univ p.2))
  refine ⟨⟨z,bij,?_,g,hg⟩⟩
  intro p
  change lengthSq N (frameEval (f p.1) p.2.val) < 1 ↔ _
  rw [frame_length]
  constructor <;> intro h <;> nlinarith [norm_nonneg p.2.val]

theorem ordinary : ordinaryType := by
  apply Disks.of_step
  intro K _ r D
  exact D.step (recovers K r) (fun a => (attachment_exists D a).some)

end JointTopology.Bundles.Grass.Schubert
