import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellStep
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cells
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Set

set_option linter.style.haveILetI false
open private dCongr dPull dAnd dNot dImp dEx dAll dFiniteAll dLe dLt
  no_definable_cut from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F} {n : ℕ}

private local instance cellStepTopology : TopologicalSpace F := Preorder.topology F
private local instance cellStepOrderTopology : OrderTopology F := ⟨rfl⟩

private abbrev Form (E : Expansion F) {ι : Type*} (p : (ι → F) → Prop) :=
  Definable E {x | p x}

private theorem formIff {ι : Type*} {p q : (ι → F) → Prop}
    (hp : Form E p) (hq : Form E q) : Form E (fun z => p z ↔ q z) :=
  dCongr (dAnd (dImp hp hq) (dImp hq hp)) fun _ => iff_iff_implies_and_implies

private theorem formEq {ι : Type*} (i j : ι) : Form E (fun z => z i = z j) :=
  dCongr (dAnd (dLe i j) (dLe j i)) fun _ => le_antisymm_iff

private theorem formExScalar {ι : Type*} {p : (ι → F) → F → Prop}
    (hp : Form E (fun z : ι ⊕ Fin 1 → F => p (z ∘ Sum.inl) (z (Sum.inr 0)))) :
    Form E (fun x => ∃ t, p x t) := by
  apply dCongr (dEx hp)
  intro x
  simp only [Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

private theorem formAllScalar {ι : Type*} {p : (ι → F) → F → Prop}
    (hp : Form E (fun z : ι ⊕ Fin 1 → F => p (z ∘ Sum.inl) (z (Sum.inr 0)))) :
    Form E (fun x => ∀ t, p x t) := by
  apply dCongr (dAll hp)
  intro x
  simp only [Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun h y => h (y 0), fun h t => h (fun _ => t)⟩

private def verticalFiber (A : Set (Fin (n + 1) → F)) (x : Fin n → F) : Set F :=
  {t | Fin.snoc x t ∈ A}

private theorem formSnoc {ι : Type*} {A : Set (Fin (n + 1) → F)}
    (hA : Definable E A) (a : Fin n → ι) (b : ι) :
    Form E (fun z => Fin.snoc (z ∘ a) (z b) ∈ A) := by
  refine dCongr (dPull (P := fun z => z ∈ A) hA (Fin.snoc a b)) ?_
  intro z
  have he : Fin.snoc (z ∘ a) (z b) = z ∘ Fin.snoc a b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
  rw [he]

private theorem definableVerticalFiber {A : Set (Fin (n + 1) → F)}
    (hA : Definable E A) (x : Fin n → F) : Definable₁ E (verticalFiber A x) := by
  have h := formSnoc hA (Sum.inr : Fin n → Fin 1 ⊕ Fin n) (Sum.inl 0)
  letI := E.interpretation
  have hparam : ∀ i : Fin n, Form E (fun z : Fin 1 ⊕ Fin n → F => z (Sum.inr i) = x i) :=
    fun i => dPull (P := fun z : Fin 1 → F => z 0 = x i)
      (Set.Definable.singleton_of_mem E.language (mem_univ (x i))) (fun _ => Sum.inr i)
  refine dCongr (dEx (dAnd h (dFiniteAll hparam))) ?_
  intro t
  change Fin.snoc x (t 0) ∈ A ↔ ∃ y : Fin n → F, Fin.snoc y (t 0) ∈ A ∧ ∀ i, y i = x i
  exact ⟨fun ht => ⟨x, ht, fun _ => rfl⟩, fun ⟨y, hy, he⟩ => funext he ▸ hy⟩

omit [IsRealClosed F] in
private theorem finiteOpenIntervalFrontier (a : WithBot F) (b : WithTop F) :
    (frontier (openInterval a b)).Finite := by
  cases a using WithBot.recBotCoe <;> cases b using WithTop.recTopCoe
  · simp [Specs.JointGeometry.GEO13_OMin.openInterval]
  · rename_i b
    rw [show openInterval ⊥ (↑b : WithTop F) = Iio b by
          ext; simp [Specs.JointGeometry.GEO13_OMin.openInterval]]
    rw [frontier_Iio]
    exact finite_singleton _
  · rename_i a
    rw [show openInterval (↑a : WithBot F) ⊤ = Ioi a by
          ext; simp [Specs.JointGeometry.GEO13_OMin.openInterval]]
    rw [frontier_Ioi]
    exact finite_singleton _
  · rename_i a b
    rw [show openInterval (↑a) (↑b) = Ioo a b by
          ext; simp [Specs.JointGeometry.GEO13_OMin.openInterval]]
    by_cases h : a < b
    · rw [frontier_Ioo h]
      exact (finite_singleton _).insert _
    · simp [Ioo_eq_empty h]

private theorem finiteUnaryFrontier (ho : IsOMinimal E) {s : Set F}
    (hs : Definable₁ E s) : (frontier s).Finite := by
  obtain ⟨points, intervals, rfl⟩ := ho s hs
  have hp := points.finite_toSet
  have hi := intervals.finite_toSet
  refine ((hp.subset (hp.isClosed.frontier_subset)).union
    ((hi.biUnion fun p _ => finiteOpenIntervalFrontier p.1 p.2).subset
      (hi.frontier_biUnion_subset _))).subset ?_
  exact (frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)

private theorem definableVerticalFrontier {A : Set (Fin (n + 1) → F)}
    (hA : Definable E A) :
    Definable E {z : Fin (n + 1) → F | z (Fin.last n) ∈ frontier (verticalFiber A (Fin.init z))} := by
  let S : Set (Fin n ⊕ Fin 1 → F) := {z | Fin.snoc (z ∘ Sum.inl) (z (Sum.inr 0)) ∈ A}
  have hS : Definable E S := formSnoc hA Sum.inl (Sum.inr 0)
  have hc := definable_closure_family E hS
  have hc' := definable_closure_family E (dNot (P := fun z => z ∈ S) hS)
  let e : (Fin 1 → F) ≃ₜ F := Homeomorph.funUnique (Fin 1) F
  let m : Fin n ⊕ Fin 1 → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ => Fin.last n)
  refine dCongr (dPull (dAnd hc hc') m) ?_
  intro z
  have h₁ : (z ∘ m) ∘ Sum.inl = Fin.init z := rfl
  have h₂ : e ((z ∘ m) ∘ Sum.inr) = z (Fin.last n) := rfl
  have hpre : e ⁻¹' verticalFiber A (Fin.init z) =
      Specs.JointGeometry.GEO13_Definability.fiber S (Fin.init z) := by
    ext y
    rfl
  change z (Fin.last n) ∈ frontier (verticalFiber A (Fin.init z)) ↔
    ((z ∘ m) ∘ Sum.inr) ∈ closure (Specs.JointGeometry.GEO13_Definability.fiber S _) ∧
    ((z ∘ m) ∘ Sum.inr) ∈ closure (Specs.JointGeometry.GEO13_Definability.fiber Sᶜ _)
  rw [← h₂, ← mem_preimage, e.preimage_frontier, hpre, frontier_eq_closure_inter_closure, h₁]
  rfl


private def Enumerates {k : ℕ} (B : Set (Fin (n + 1) → F))
    (x : Fin n → F) (y : Fin k → F) : Prop :=
  StrictMono y ∧ range y = verticalFiber B x

omit [Field F] in
private theorem enumerates_iff {k : ℕ} {B : Set (Fin (n + 1) → F)}
    {x : Fin n → F} {y : Fin k → F} :
    Enumerates B x y ↔
      (∀ i j : Fin k, i < j → y i < y j) ∧
      ∀ t, (Fin.snoc x t ∈ B ↔ ∃ i, y i = t) := by
  simp only [Enumerates, Set.ext_iff, mem_range, verticalFiber, mem_ofPred_eq]
  exact and_congr_right fun _ => forall_congr' fun _ => iff_comm

private theorem formEnumerates {ι : Type*} {k : ℕ} {B : Set (Fin (n + 1) → F)}
    (hB : Definable E B) (a : Fin n → ι) (b : Fin k → ι) :
    Form E (fun z => Enumerates B (z ∘ a) (z ∘ b)) := by
  classical
  have ht : Form E (fun z : ι ⊕ Fin 1 → F =>
      ∃ i : Fin k, z (Sum.inl (b i)) = z (Sum.inr 0)) := by
    refine dCongr (dNot (dFiniteAll fun i : Fin k => dNot
      (formEq (Sum.inl (b i)) (Sum.inr (0 : Fin 1))))) ?_
    intro z
    exact not_forall_not.symm
  have htotal := formAllScalar
    (p := fun z t => Fin.snoc (z ∘ a) t ∈ B ↔ ∃ i, z (b i) = t)
    (formIff (formSnoc hB (Sum.inl ∘ a) (Sum.inr 0)) ht)
  have hmono : Form E (fun z : ι → F => ∀ i j : Fin k, i < j → z (b i) < z (b j)) := by
    apply dFiniteAll
    intro i
    apply dFiniteAll
    intro j
    by_cases hij : i < j
    · simpa [hij] using (dLt (E := E) (b i) (b j))
    · letI := E.interpretation
      simp only [hij, false_implies]
      exact Set.definable_univ
  exact dCongr (dAnd hmono htotal) fun _ => enumerates_iff

private def enumerationDomain (B : Set (Fin (n + 1) → F)) (k : ℕ) : Set (Fin n → F) :=
  {x | ∃ y : Fin k → F, Enumerates B x y}

private theorem definableEnumerationDomain {B : Set (Fin (n + 1) → F)}
    (hB : Definable E B) (k : ℕ) : Definable E (enumerationDomain B k) := by
  refine dCongr (dEx (formEnumerates hB Sum.inl (Sum.inr : Fin k → _))) ?_
  intro x
  simp

private noncomputable def entries {B : Set (Fin (n + 1) → F)} {k : ℕ}
    (x : enumerationDomain B k) : Fin k → F := Classical.choose x.property

omit [Field F] in
private theorem entries_enumerate {B : Set (Fin (n + 1) → F)} {k : ℕ}
    (x : enumerationDomain B k) : Enumerates B x.val (entries x) :=
  Classical.choose_spec x.property

omit [Field F] in
private theorem Enumerates.entries_eq {k : ℕ} {B : Set (Fin (n + 1) → F)}
    {x : enumerationDomain B k} {y : Fin k → F} (hy : Enumerates B x.val y) :
    y = entries x :=
  (hy.1.range_inj_of_wellFoundedLT (entries_enumerate x).1).mp
    (hy.2.trans (entries_enumerate x).2.symm)

omit [Field F] in
private theorem enumerate_finite {B : Set (Fin (n + 1) → F)} (x : Fin n → F)
    (hf : (verticalFiber B x).Finite) : x ∈ enumerationDomain B (verticalFiber B x).ncard := by
  have he : (hf.toFinset : Set F) = verticalFiber B x := hf.coe_toFinset
  have hc : hf.toFinset.card = (verticalFiber B x).ncard := by rw [← ncard_coe_finset, he]
  exact ⟨hf.toFinset.orderEmbOfFin hc, (hf.toFinset.orderEmbOfFin hc).strictMono,
    (Finset.range_orderEmbOfFin _ _).trans he⟩

private theorem definableEntry {k : ℕ} {B : Set (Fin (n + 1) → F)}
    (hB : Definable E B) (i : Fin k) :
    DefinableScalarMap E (fun x : enumerationDomain B k => entries x i) := by
  have hr : Form E (fun z : (Fin n ⊕ Fin 1) ⊕ Fin k → F =>
      Enumerates B (z ∘ (Sum.inl ∘ Sum.inl)) (z ∘ Sum.inr) ∧
        z (Sum.inr i) = z (Sum.inl (Sum.inr 0))) :=
    dAnd (formEnumerates hB (Sum.inl ∘ Sum.inl) Sum.inr)
      (formEq (Sum.inr i) (Sum.inl (Sum.inr 0)))
  refine dCongr (dEx hr) ?_
  intro z
  change (∃ x : enumerationDomain B k, z ∘ Sum.inl = x.val ∧
      z ∘ Sum.inr = fun _ => entries x i) ↔
    ∃ y : Fin k → F, Enumerates B (z ∘ Sum.inl) y ∧ y i = z (Sum.inr 0)
  constructor
  · rintro ⟨x, hx, hei⟩
    exact ⟨entries x, hx ▸ entries_enumerate x, (congrFun hei 0).symm⟩
  · rintro ⟨y, hy, hei⟩
    let x : enumerationDomain B k := ⟨z ∘ Sum.inl, y, hy⟩
    refine ⟨x, rfl, funext fun j => ?_⟩
    rw [Fin.eq_zero j]
    exact hei.symm.trans (congrFun (hy.entries_eq (x := x)) i)


private def InBand {k : ℕ} (y : Fin k → F) (j : Fin (k + 1)) (t : F) : Prop :=
  (∀ i : Fin k, i.val < j.val → y i < t) ∧
    (∀ i : Fin k, j.val ≤ i.val → t < y i)

private def InPosition {k : ℕ} (y : Fin k → F) :
    Fin k ⊕ Fin (k + 1) → F → Prop
  | .inl i => fun t => t = y i
  | .inr j => InBand y j

private theorem formGuard {ι : Type*} {p : (ι → F) → Prop} {q : Prop}
    (hp : Form E p) : Form E (fun z => q → p z) := by
  classical
  by_cases hq : q
  · simpa [hq] using hp
  · letI := E.interpretation
    simp only [hq, false_implies]
    exact Set.definable_univ

private theorem formPosition {ι : Type*} {k : ℕ} (a : Fin k → ι) (b : ι)
    (j : Fin k ⊕ Fin (k + 1)) : Form E (fun z => InPosition (z ∘ a) j (z b)) := by
  cases j with
  | inl i => exact formEq b (a i)
  | inr j =>
    exact dAnd (dFiniteAll fun i => formGuard (dLt (a i) b))
      (dFiniteAll fun i => formGuard (dLt b (a i)))

-- A band may be marked by the existence of a single point of the fiber.
-- Away from the frontier, membership is constant throughout the band.
private def positionMark {k : ℕ} (B A : Set (Fin (n + 1) → F))
    (j : Fin k ⊕ Fin (k + 1)) : Set (Fin n → F) :=
  {x | ∃ y : Fin k → F, Enumerates B x y ∧
    ∃ t, InPosition y j t ∧ t ∈ verticalFiber A x}

private theorem definablePositionMark {k : ℕ} {B A : Set (Fin (n + 1) → F)}
    (hB : Definable E B) (hA : Definable E A) (j : Fin k ⊕ Fin (k + 1)) :
    Definable E (positionMark B A j) := by
  have ht : Form E (fun z : Fin n ⊕ Fin k → F =>
      ∃ t, InPosition (z ∘ Sum.inr) j t ∧ t ∈ verticalFiber A (z ∘ Sum.inl)) :=
    formExScalar (dAnd (formPosition (Sum.inl ∘ Sum.inr) (Sum.inr 0) j)
      (formSnoc hA (Sum.inl ∘ Sum.inl) (Sum.inr 0)))
  refine dCongr (dEx (dAnd (formEnumerates hB Sum.inl Sum.inr) ht)) ?_
  intro x
  simp

omit [Field F] in
private theorem positionMark_iff {k : ℕ} {B A : Set (Fin (n + 1) → F)}
    (x : enumerationDomain B k) (j : Fin k ⊕ Fin (k + 1)) :
    x.val ∈ positionMark B A j ↔
      ∃ t, InPosition (entries x) j t ∧ t ∈ verticalFiber A x.val := by
  constructor
  · rintro ⟨y, hy, t, ht, hA⟩
    exact ⟨t, hy.entries_eq ▸ ht, hA⟩
  · rintro ⟨t, ht, hA⟩
    exact ⟨entries x, entries_enumerate x, t, ht, hA⟩

private theorem sameMembershipInPosition {k : ℕ} {s : Set F} (hs : Definable₁ E s)
    (ho : IsOMinimal E) {y : Fin k → F}
    (hy : frontier s ⊆ range y) {j : Fin k ⊕ Fin (k + 1)} {t u : F}
    (ht : InPosition y j t) (hu : InPosition y j u) (hsu : u ∈ s) : t ∈ s := by
  cases j with
  | inl i =>
    change t = y i at ht
    change u = y i at hu
    rwa [ht, ← hu]
  | inr j =>
    let J : Set F := {a | InBand y j a}
    have hj : OrdConnected J := by
      constructor
      intro a ha b hb c hc
      exact ⟨fun i hi => (ha.1 i hi).trans_le hc.1,
        fun i hi => hc.2.trans_lt (hb.2 i hi)⟩
    have hdisj : ∀ a ∈ J, a ∉ frontier s := by
      intro a ha h
      obtain ⟨i, rfl⟩ := hy h
      by_cases hij : i.val < j.val
      · exact (lt_irrefl _) (ha.1 i hij)
      · exact (lt_irrefl _) (ha.2 i (Nat.le_of_not_gt hij))
    have hopen (v : Set F) (hv : ∀ a ∈ J, a ∉ frontier v) :
        IsOpen ((Subtype.val : J → F) ⁻¹' v) := by
      rw [show (Subtype.val : J → F) ⁻¹' v = Subtype.val ⁻¹' interior v from
        ext fun a => by
          change a.val ∈ v ↔ a.val ∈ interior v
          exact ⟨fun h => (mem_interior_iff_notMem_frontier h).2 (hv a a.property),
            fun h => interior_subset h⟩]
      exact isOpen_interior.preimage continuous_subtype_val
    have hc : IsClopen ((Subtype.val : J → F) ⁻¹' s) :=
      ⟨isOpen_compl_iff.mp (hopen sᶜ (by simpa using hdisj)), hopen s hdisj⟩
    by_contra hnt
    exact no_definable_cut ho hj hs hc hu ht hsu hnt

private theorem definableBand {base : Cell F n} (stack : Stack base)
    (hbase : Definable E base.carrier)
    (hsections : ∀ i, Definable E (sectionCell stack i).carrier)
    (j : Fin (stack.count + 1)) : Definable E (bandCell stack j).carrier := by
  have lower (i : Fin stack.count) : Form E (fun z : Fin (n + 1) → F =>
      ∀ t, t ∈ verticalFiber (sectionCell stack i).carrier (Fin.init z) →
        (i.val < j.val → t < z (Fin.last n))) :=
    formAllScalar (dImp (formSnoc (hsections i) (Sum.inl ∘ Fin.castSucc) (Sum.inr 0))
      (formGuard (dLt (Sum.inr 0) (Sum.inl (Fin.last n)))))
  have upper (i : Fin stack.count) : Form E (fun z : Fin (n + 1) → F =>
      ∀ t, t ∈ verticalFiber (sectionCell stack i).carrier (Fin.init z) →
        (j.val ≤ i.val → z (Fin.last n) < t)) :=
    formAllScalar (dImp (formSnoc (hsections i) (Sum.inl ∘ Fin.castSucc) (Sum.inr 0))
      (formGuard (dLt (Sum.inl (Fin.last n)) (Sum.inr 0))))
  refine dCongr (dAnd (dPull (P := fun z => z ∈ base.carrier) hbase Fin.castSucc)
    (dAnd (dFiniteAll lower) (dFiniteAll upper))) ?_
  intro z
  have sec (h : Fin.init z ∈ base.carrier) (i : Fin stack.count) (t : F) :
      t ∈ verticalFiber (sectionCell stack i).carrier (Fin.init z) ↔
        t = stack.cut i ⟨Fin.init z, h⟩ := by
    change (∃ h' : Fin.init (Fin.snoc (Fin.init z) t) ∈ base.carrier,
      Fin.snoc (Fin.init z) t (Fin.last n) = stack.cut i ⟨_, h'⟩) ↔ _
    simp [Fin.init_snoc, Fin.snoc_last, h]
  change (∃ h : Fin.init z ∈ base.carrier, InBand (fun i => stack.cut i ⟨_, h⟩) j _) ↔ _
  constructor
  · rintro ⟨h, hlo, hhi⟩
    exact ⟨h, fun i t ht => (sec h i t).mp ht ▸ hlo i,
      fun i t ht => (sec h i t).mp ht ▸ hhi i⟩
  · rintro ⟨h, hlo, hhi⟩
    exact ⟨h, fun i hi => hlo i _ ((sec h i _).mpr rfl) hi,
      fun i hi => hhi i _ ((sec h i _).mpr rfl) hi⟩

private theorem definableLevelCarriers {n : ℕ} {cells : Set (Cell F n)}
    (L : CylindricalLevels F cells) (hL : DefinableLevels E L) :
    ∀ c ∈ cells, Definable E c.carrier := by
  induction L with
  | zero =>
    intro c hc
    rw [mem_singleton_iff.mp hc]
    letI := E.interpretation
    exact Set.definable_univ
  | succ previous stack ih =>
    intro c hc
    obtain ⟨base, j, rfl⟩ := hc
    cases j with
    | inl i => exact hL.2 base i
    | inr j => exact definableBand (stack base) (ih hL.1 base.val base.property) (hL.2 base) j


private theorem definableRestrictedSection {B : Set (Fin (n + 1) → F)} {base : Cell F n}
    (hB : Definable E B) (hbase : Definable E base.carrier)
    (stack : Stack base) (hd : base.carrier ⊆ enumerationDomain B stack.count)
    (hcut : ∀ i x, stack.cut i x = entries (⟨x.val, hd x.property⟩ :
      enumerationDomain B stack.count) i)
    (i : Fin stack.count) : Definable E (sectionCell stack i).carrier := by
  have hg := definableEntry hB i
  let m : Fin n ⊕ Fin 1 → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ => Fin.last n)
  have hh := dPull (P := fun z => z ∈ Specs.JointGeometry.GEO13_Definability.graph
    (fun x : enumerationDomain B stack.count => fun _ : Fin 1 => entries x i)) hg m
  refine dCongr (dAnd (dPull (P := fun x => x ∈ base.carrier) hbase Fin.castSucc) hh) ?_
  intro z
  change (∃ hz : Fin.init z ∈ base.carrier,
    z (Fin.last n) = stack.cut i ⟨Fin.init z, hz⟩) ↔
      Fin.init z ∈ base.carrier ∧ ∃ x : enumerationDomain B stack.count,
        Fin.init z = x.val ∧ (fun _ : Fin 1 => z (Fin.last n)) = fun _ => entries x i
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨hz, ⟨_, hd hz⟩, rfl, funext fun _ => he.trans (hcut i ⟨Fin.init z, hz⟩)⟩
  · rintro ⟨hz, x, hx, he⟩
    have hsub : x = ⟨Fin.init z, hd hz⟩ := Subtype.ext hx.symm
    exact ⟨hz, (congrFun he 0).trans ((congrArg (fun x => entries x i) hsub).trans
      (hcut i ⟨Fin.init z, hz⟩).symm)⟩

omit [Field F] in
private theorem compatible_cell_subset {d : CylindricalDecomposition F n} {marks}
    (hd : Compatible d marks) {s : Set (Fin n → F)} (hs : s ∈ marks)
    (c : d.1) {x : Fin n → F} (hx : x ∈ c.val.carrier) (hxs : x ∈ s) :
    c.val.carrier ⊆ s := by
  obtain ⟨cells, hcells, rfl⟩ := hd s hs
  obtain ⟨b, hb, hbx⟩ := hxs
  obtain ⟨a, _, ha⟩ := decompositionPartition d x
  have he : (⟨b, hcells hb⟩ : d.1) = c := (ha _ hbx).trans (ha _ hx).symm
  have hb' : b = c.val := congrArg Subtype.val he
  exact fun y hy => ⟨b, hb, hb'.symm ▸ hy⟩

omit [Field F] in
private theorem compatible_of_cell_subset {d : CylindricalDecomposition F n}
    {marks : Set (Set (Fin n → F))}
    (h : ∀ s ∈ marks, ∀ c : d.1, ∀ x ∈ c.val.carrier, x ∈ s → c.val.carrier ⊆ s) :
    Compatible d marks := by
  intro s hs
  refine ⟨{c | c ∈ d.1 ∧ c.carrier ⊆ s}, fun _ hc => hc.1, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, _⟩ := decompositionPartition d x
    exact ⟨c.val, ⟨c.property, h s hs c x hc hx⟩, hc⟩
  · rintro ⟨c, hc, hx⟩
    exact hc.2 hx

private theorem definableVerticalBoundaries
    {marked : Set (Set (Fin (n + 1) → F))} (hm : marked.Finite)
    (hdef : ∀ A ∈ marked, Definable E A) (ho : IsOMinimal E) :
    ∃ B : Set (Fin (n + 1) → F), Definable E B ∧
      (∀ x, (verticalFiber B x).Finite) ∧
      ∀ A ∈ marked, ∀ x, frontier (verticalFiber A x) ⊆ verticalFiber B x := by
  let B : Set (Fin (n + 1) → F) :=
    ⋃ A ∈ marked, {z | z (Fin.last n) ∈ frontier (verticalFiber A (Fin.init z))}
  haveI : Finite marked := hm.to_subtype
  have hd := (definable_finite_boolean E
    (fun A : marked => {z : Fin (n + 1) → F |
      z (Fin.last n) ∈ frontier (verticalFiber A.val (Fin.init z))})
    (fun A => definableVerticalFrontier (hdef _ A.property))).2
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [B, iUnion_subtype] using hd
  · intro x
    have he : verticalFiber B x = ⋃ A ∈ marked, frontier (verticalFiber A x) := by
      ext t
      simp [verticalFiber, B]
    rw [he]
    exact hm.biUnion fun A hA => finiteUnaryFrontier ho (definableVerticalFiber (hdef A hA) x)
  · intro A hA x t ht
    change Fin.snoc x t ∈ B
    apply mem_iUnion₂.mpr
    refine ⟨A, hA, ?_⟩
    simpa using ht

private theorem liftBoundaryDecomposition (ho : IsOMinimal E) (hp : P E n)
    {marked : Set (Set (Fin (n + 1) → F))} (hm : marked.Finite)
    (hdef : ∀ A ∈ marked, Definable E A) {B : Set (Fin (n + 1) → F)}
    (hB : Definable E B) (hfinite : ∀ x, (verticalFiber B x).Finite)
    (hfront : ∀ A ∈ marked, ∀ x, frontier (verticalFiber A x) ⊆ verticalFiber B x)
    (N : ℕ) (hN : ∀ x, (verticalFiber B x).ncard ≤ N) :
    ∃ d : CylindricalDecomposition F (n + 1),
      IsDefinableDecomposition E d ∧ Compatible d marked := by
  classical
  haveI : Finite marked := hm.to_subtype
  letI : Fintype marked := Fintype.ofFinite _
  let Index := Σ k : Fin (N + 1), Fin k.val
  let MarkIndex := marked × (Σ k : Fin (N + 1), Fin k.val ⊕ Fin (k.val + 1))
  let em : MarkIndex → Set (Fin n → F) :=
    fun ⟨A, k, j⟩ => positionMark B A.val j
  -- Count loci include the zero-cut case, which supplies no entry functions.
  let marks : Set (Set (Fin n → F)) :=
    range (fun k : Fin (N + 1) => enumerationDomain B k.val) ∪ range em
  have hmarks : marks.Finite := (finite_range _).union (finite_range _)
  have hmarksdef : ∀ s ∈ marks, Definable E s := by
    rintro s (⟨k, rfl⟩ | ⟨⟨A, k, j⟩, rfl⟩)
    · exact definableEnumerationDomain hB k
    · exact definablePositionMark hB (hdef A A.property) j
  let e : Index ≃ Fin (Fintype.card Index) := Fintype.equivFin Index
  let domains (i : Fin (Fintype.card Index)) := enumerationDomain B (e.symm i).1.val
  let cuts (i : Fin (Fintype.card Index)) (x : domains i) := entries x (e.symm i).2
  obtain ⟨d, hd, hcompat, hcontinuous⟩ :=
    hp marks hmarks hmarksdef _ domains cuts
      (fun i => definableEnumerationDomain hB _) (fun i => definableEntry hB _)
  have hcount (c : d.1) : ∃ k : Fin (N + 1), c.val.carrier ⊆ enumerationDomain B k.val := by
    obtain ⟨x, hx⟩ := decompositionCellNonempty d c
    let k : Fin (N + 1) := ⟨(verticalFiber B x).ncard, Nat.lt_succ_of_le (hN x)⟩
    refine ⟨k, compatible_cell_subset hcompat (Or.inl (Or.inl ⟨k, rfl⟩)) c hx ?_⟩
    exact enumerate_finite x (hfinite x)
  choose k hk using hcount
  have hcuts (c : d.1) (j : Fin (k c).val) :
      ContinuousOn (fun x : enumerationDomain B (k c).val => entries x j)
        (Subtype.val ⁻¹' c.val.carrier) := by
    let q : Index := ⟨k c, j⟩
    let continuousEntry (p : Index) : Prop :=
      ContinuousOn (fun x : enumerationDomain B p.1.val => entries x p.2)
        (Subtype.val ⁻¹' c.val.carrier)
    have h : continuousEntry (e.symm (e q)) := hcontinuous (e q) c.val c.property
    exact Eq.mp (congrArg continuousEntry (e.symm_apply_apply q)) h
  let stackOver (c : d.1) : Stack c.val :=
    { count := (k c).val
      cut := fun i x => entries (⟨x.val, hk c x.property⟩ : enumerationDomain B _) i
      continuous_cut := fun i => (hcuts c i).comp_continuous
        (continuous_subtype_val.subtype_mk _) (fun x => x.property)
      strictMono_cut := fun x => (entries_enumerate
        (⟨x.val, hk c x.property⟩ : enumerationDomain B _)).1 }
  let lifted : CylindricalDecomposition F (n + 1) := ⟨_, .succ d.2 stackOver⟩
  refine ⟨lifted, ⟨hd, ?_⟩, compatible_of_cell_subset ?_⟩
  · intro c i
    exact definableRestrictedSection hB (definableLevelCarriers d.2 hd c c.property)
      (stackOver c) (hk c) (fun _ _ => rfl) i
  · intro A hA cell z hz hzA
    obtain ⟨c, j, hc⟩ := cell.property
    have pos (p : Fin (n + 1) → F) :
        p ∈ cell.val.carrier ↔
        ∃ h : Fin.init p ∈ c.val.carrier, InPosition
          (entries (⟨Fin.init p, hk c h⟩ : enumerationDomain B (k c).val)) j (p (Fin.last n)) := by
      rw [hc]
      cases j <;> rfl
    obtain ⟨hzbase, hzpos⟩ := (pos z).mp hz
    have hpattern : c.val.carrier ⊆ positionMark B A j := by
      have hmark : positionMark B A j ∈ marks := by
        exact Or.inr (mem_range.mpr ⟨(⟨⟨A, hA⟩, k c, j⟩ : MarkIndex), rfl⟩)
      exact compatible_cell_subset hcompat (Or.inl hmark) c hzbase
        ((positionMark_iff ⟨_, hk c hzbase⟩ j).mpr
          ⟨z (Fin.last n), hzpos, by simpa [verticalFiber, Fin.snoc_init_self] using hzA⟩)
    intro p hpCell
    obtain ⟨hpbase, hppos⟩ := (pos p).mp hpCell
    let x : enumerationDomain B (k c).val := ⟨Fin.init p, hk c hpbase⟩
    obtain ⟨t, ht, htA⟩ := (positionMark_iff x j).mp (hpattern hpbase)
    have hf : frontier (verticalFiber A x.val) ⊆ range (entries x) :=
      (hfront A hA x.val).trans (entries_enumerate x).2.symm.subset
    have hmem := sameMembershipInPosition (definableVerticalFiber (hdef A hA) x.val)
      ho hf hppos ht htA
    simpa [verticalFiber, x, Fin.snoc_init_self] using hmem

/-- The decomposition step in the simultaneous induction for GEO13-C06-02. -/
theorem cell_step : Specs.JointGeometry.GEO13_CellStep.cellStepStatement.{u,v,w} := by
  intro F _ _ _ _ E ho dim hdim hU _ hP
  cases dim with
  | zero => omega
  | succ n =>
    intro marked hm hdef
    obtain ⟨B, hB, hfinite, hfront⟩ := definableVerticalBoundaries hm hdef ho
    obtain ⟨N, hN⟩ := hU B hB hfinite
    exact liftBoundaryDecomposition ho (hP n (Nat.lt_succ_self n))
      hm hdef hB hfinite hfront N hN

end JointGeometry.GEO13
