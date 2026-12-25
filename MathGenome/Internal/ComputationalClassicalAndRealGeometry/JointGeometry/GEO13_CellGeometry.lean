import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cells
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellGeometry
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13

open Set Topology Specs.JointGeometry.GEO13_CellGeometry

universe u v w

section Topology

variable {F : Type u} [LinearOrder F]

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private theorem continuous_init {n : ℕ} : Continuous (Fin.init : (Fin (n + 1) → F) → Fin n → F) :=
  continuous_pi fun i => continuous_apply i.castSucc

private theorem continuous_snoc {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → Fin n → F} {g : X → F} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (@Fin.snoc n (fun _ => F) (f x) (g x))) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using (continuous_apply j).comp hf

private def lastHomeomorph (n : ℕ) : (Fin (n + 1) → F) ≃ₜ (Fin n → F) × F where
  toFun z := (Fin.init z, z (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := by simp
  continuous_toFun := continuous_init.prodMk (continuous_apply (Fin.last n))
  continuous_invFun := continuous_snoc continuous_fst continuous_snd

private theorem isOpenMap_init {n : ℕ} :
    IsOpenMap (Fin.init : (Fin (n + 1) → F) → Fin n → F) :=
  isOpenMap_fst.comp (lastHomeomorph n).isOpenMap

private abbrev cylinder {n : ℕ} (base : Cell F n) : Set (Fin (n + 1) → F) :=
  Fin.init ⁻¹' base.carrier

private def cylinderBase {n : ℕ} {base : Cell F n} (z : cylinder base) : base.carrier :=
  ⟨Fin.init z.val, z.property⟩

private theorem continuous_cylinderBase {n : ℕ} {base : Cell F n} :
    Continuous (cylinderBase : cylinder base → base.carrier) :=
  (continuous_init.comp continuous_subtype_val).subtype_mk _

private theorem section_closed_in_cylinder {n : ℕ} {base : Cell F n}
    (s : Stack base) (i : Fin s.count) :
    IsClosed ((Subtype.val : cylinder base → _) ⁻¹' (sectionCell s i).carrier) := by
  convert isClosed_eq ((continuous_apply (Fin.last n)).comp continuous_subtype_val)
    ((s.continuous_cut i).comp continuous_cylinderBase) using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq]
  change (∃ h : Fin.init z.val ∈ base.carrier,
    z.val (Fin.last n) = s.cut i ⟨Fin.init z.val, h⟩) ↔
    z.val (Fin.last n) = s.cut i (cylinderBase z)
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.property, h⟩⟩

private theorem band_open_in_cylinder {n : ℕ} {base : Cell F n}
    (s : Stack base) (j : Fin (s.count + 1)) :
    IsOpen ((Subtype.val : cylinder base → _) ⁻¹' (bandCell s j).carrier) := by
  let low : {i : Fin s.count // i.val < j.val} → Set (cylinder base) :=
    fun i => {z | s.cut i.val (cylinderBase z) < z.val (Fin.last n)}
  let high : {i : Fin s.count // j.val ≤ i.val} → Set (cylinder base) :=
    fun i => {z | z.val (Fin.last n) < s.cut i.val (cylinderBase z)}
  have hlast := (continuous_apply (Fin.last n)).comp
    (continuous_subtype_val : Continuous (Subtype.val : cylinder base → _))
  have hlo : IsOpen (⋂ i, low i) := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((s.continuous_cut i.val).comp continuous_cylinderBase) hlast
  have hhi : IsOpen (⋂ i, high i) := isOpen_iInter_of_finite fun i =>
    isOpen_lt hlast ((s.continuous_cut i.val).comp continuous_cylinderBase)
  convert hlo.inter hhi using 1
  ext z
  simp only [low, high, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall, mem_preimage]
  change (∃ h : Fin.init z.val ∈ base.carrier,
    (∀ i : Fin s.count, i.val < j.val → s.cut i ⟨Fin.init z.val, h⟩ < z.val (Fin.last n)) ∧
    (∀ i : Fin s.count, j.val ≤ i.val → z.val (Fin.last n) < s.cut i ⟨Fin.init z.val, h⟩)) ↔ _
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.property, h⟩⟩

private theorem stack_subset_cylinder {n : ℕ} {base : Cell F n}
    (s : Stack base) (i : Fin s.count ⊕ Fin (s.count + 1)) :
    (stackCell s i).carrier ⊆ cylinder base := by
  cases i <;> exact fun _ h => h.choose

private theorem lift_locally_closed {n : ℕ} {base : Cell F n}
    (hbase : IsLocallyClosed base.carrier) (s : Stack base)
    (i : Fin s.count ⊕ Fin (s.count + 1)) : IsLocallyClosed (stackCell s i).carrier := by
  have hrel : IsLocallyClosed ((Subtype.val : cylinder base → _) ⁻¹' (stackCell s i).carrier) := by
    cases i with
    | inl j => exact (section_closed_in_cylinder s j).isLocallyClosed
    | inr j => exact (band_open_in_cylinder s j).isLocallyClosed
  have h := hrel.image IsEmbedding.subtypeVal.isInducing
    (by rw [Subtype.range_coe]; exact hbase.preimage continuous_init)
  rwa [image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.mpr (stack_subset_cylinder s i)] at h

theorem cell_locally_closed : cellLocallyClosedStatement.{u} := by
  intro F _ _ _ _ n d
  change ∀ c : d.1, IsLocallyClosed c.val.carrier
  rcases d with ⟨cells, levels⟩
  induction levels with
  | zero =>
    rintro ⟨c, hc⟩
    obtain rfl := Set.mem_singleton_iff.mp hc
    exact isOpen_univ.isLocallyClosed
  | succ _ stack ih =>
    rintro ⟨c, ⟨b, i, rfl⟩⟩
    exact lift_locally_closed (ih b) (stack b) i

variable [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F] [Nonempty F]

private theorem interior_empty_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenMap f) {s : Set X} {t : Set Y}
    (h : f '' s ⊆ t) (ht : interior t = ∅) : interior s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ho : IsOpen (f '' interior s) := hf _ isOpen_interior
  have hsub : f '' interior s ⊆ t := (image_mono interior_subset).trans h
  have hm := interior_maximal hsub ho (show f x ∈ f '' interior s from ⟨x, hx, rfl⟩)
  rwa [ht] at hm

omit [NoMaxOrder F] in
private theorem section_interior_empty {n : ℕ} {base : Cell F n}
    (s : Stack base) (i : Fin s.count) : interior (sectionCell s i).carrier = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  let line : F → Fin (n + 1) → F := Fin.snoc (Fin.init z)
  have hline : Continuous line := continuous_snoc continuous_const continuous_id
  have hmem : line (z (Fin.last n)) ∈ interior (sectionCell s i).carrier := by
    simpa only [line, Fin.snoc_init_self] using hz
  obtain ⟨a, b, hlt, hsub⟩ :=
    (isOpen_interior.preimage hline).exists_Ioo_subset ⟨_, hmem⟩
  obtain ⟨t, hat, htb⟩ := exists_between hlt
  obtain ⟨r, htr, hrb⟩ := exists_between htb
  have ht := interior_subset (hsub ⟨hat, htb⟩)
  have hr := interior_subset (hsub ⟨hat.trans htr, hrb⟩)
  rcases ht with ⟨htbase, htcut⟩
  rcases hr with ⟨_, hrcut⟩
  apply htr.ne
  have ht' : t = s.cut i ⟨Fin.init z, by simpa [line] using htbase⟩ := by
    simpa [line] using htcut
  have hr' : r = s.cut i ⟨Fin.init z, by simpa [line] using htbase⟩ := by
    simpa [line] using hrcut
  exact ht'.trans hr'.symm

omit [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F] [Nonempty F] in
private theorem band_open_of_base_open {n : ℕ} {base : Cell F n}
    (hbase : IsOpen base.carrier) (s : Stack base) (j : Fin (s.count + 1)) :
    IsOpen (bandCell s j).carrier := by
  have ho : IsOpen (cylinder base) := hbase.preimage continuous_init
  have h := ho.isOpenMap_subtype_val _ (band_open_in_cylinder s j)
  rw [image_preimage_eq_inter_range, Subtype.range_coe] at h
  exact (inter_eq_left.mpr (stack_subset_cylinder s (.inr j))) ▸ h

theorem cell_interior : cellInteriorStatement.{u} := by
  intro F _ _ _ _ n d
  change ∀ c : d.1, c.val.dimension ≤ n ∧
    (c.val.dimension = n → IsOpen c.val.carrier) ∧
    (c.val.dimension < n → interior c.val.carrier = ∅)
  rcases d with ⟨cells, levels⟩
  induction levels with
  | zero =>
    rintro ⟨c, hc⟩
    obtain rfl := Set.mem_singleton_iff.mp hc
    exact ⟨le_rfl, fun _ => isOpen_univ, fun h => (Nat.not_lt_zero _ h).elim⟩
  | @succ n cells _ stack ih =>
    rintro ⟨c, ⟨b, i, rfl⟩⟩
    obtain ⟨hd, ho, he⟩ := ih b
    cases i with
    | inl j =>
      change b.val.dimension ≤ n + 1 ∧
        (b.val.dimension = n + 1 → _) ∧ (b.val.dimension < n + 1 → _)
      refine ⟨by omega, fun h => ?_, fun _ => section_interior_empty (stack b) j⟩
      omega
    | inr j =>
      change b.val.dimension + 1 ≤ n + 1 ∧
        (b.val.dimension + 1 = n + 1 → _) ∧ (b.val.dimension + 1 < n + 1 → _)
      refine ⟨by omega, fun h => band_open_of_base_open (ho (by omega)) _ _, fun h => ?_⟩
      apply interior_empty_of_image isOpenMap_init _ (he (by omega))
      exact fun _ ⟨_, hz, heq⟩ => heq ▸ stack_subset_cylinder (stack b) (.inr j) hz

theorem full_cells_dense : fullCellsDenseStatement.{u} := by
  intro F _ _ _ _ n d
  change Dense {x | ∃ c : d.1, c.val.dimension = n ∧ x ∈ c.val.carrier}
  rcases d with ⟨cells, levels⟩
  induction levels with
  | zero =>
    apply dense_iff_inter_open.mpr
    rintro U _ ⟨x, hx⟩
    exact ⟨x, hx, ⟨⟨pointCell F, by simp⟩, rfl, trivial⟩⟩
  | @succ n cells levels stack ih =>
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨z, hz⟩
    let H : (Fin (n + 1) → F) ≃ₜ (Fin n → F) × F := lastHomeomorph n
    have ho : IsOpen (H.symm ⁻¹' U) := hU.preimage H.continuous_invFun
    have hz' : (Fin.init z, z (Fin.last n)) ∈ H.symm ⁻¹' U := by
      change Fin.snoc (Fin.init z) (z (Fin.last n)) ∈ U
      rwa [Fin.snoc_init_self]
    obtain ⟨V, W, hV, hW, hxV, htW, hVW⟩ := isOpen_prod_iff.mp ho _ _ hz'
    obtain ⟨x, hx, b, hb, hxb⟩ :=
      ih.inter_open_nonempty V hV ⟨_, hxV⟩
    obtain ⟨l, r, hlr, hsub⟩ := hW.exists_Ioo_subset ⟨_, htW⟩
    let heights := range (fun i => (stack b).cut i ⟨x, hxb⟩)
    have hfin : heights.Finite := finite_range _
    have hex : ∃ t ∈ Ioo l r, t ∉ heights := by
      by_contra! h
      exact Ioo_infinite hlr (hfin.subset h)
    obtain ⟨t, ht, hnot⟩ := hex
    have hzU : Fin.snoc x t ∈ U := hVW (show (x,t) ∈ V ×ˢ W from ⟨hx, hsub ht⟩)
    obtain ⟨c, hc, _⟩ := decompositionPartition ⟨_, .succ levels stack⟩ (Fin.snoc x t)
    obtain ⟨b', j, hj⟩ := c.property
    have hstack : Fin.snoc x t ∈ (stackCell (stack b') j).carrier := by change Fin.snoc x t ∈ (Specs.JointGeometry.GEO13_Cylinders.stackCell (stack b') j).carrier; rw [← hj]; exact hc
    have hxb' : x ∈ b'.val.carrier := by
      simpa using stack_subset_cylinder (stack b') j hstack
    obtain ⟨unique, _, huniq⟩ := decompositionPartition ⟨cells, levels⟩ x
    have heq : b' = b := (huniq b' hxb').trans (huniq b hxb).symm
    subst b'
    refine ⟨Fin.snoc x t, hzU, c, ?_, hc⟩
    cases j with
    | inl j =>
      exfalso
      obtain ⟨_, he⟩ := hstack
      exact hnot ⟨j, by simpa using he.symm⟩
    | inr j =>
      rw [hj]
      exact congrArg Nat.succ hb

end Topology

section Fibers

open private dCongr dPull dAnd dEx dFiniteAll dSingleton from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private levels_nonempty from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private theorem definable_slice {E : Expansion.{u,v,w} F} {m k : ℕ}
    (p : Fin m → F) {s : Set (Fin (m + k) → F)} (hs : Definable E s) :
    Definable E (slice p s) := by
  let indices : Fin (m + k) → Fin k ⊕ Fin m := Fin.addCases Sum.inr Sum.inl
  have h₁ := dPull hs indices
  have h₂ := dFiniteAll fun i : Fin m =>
    dPull (dSingleton E (p i)) (fun _ => Sum.inr (α := Fin k) i)
  apply dCongr (dEx (dAnd h₁ h₂))
  intro y
  have happ (q : Fin m → F) : Sum.elim y q ∘ indices = Fin.append q y := by
    funext i
    exact Fin.addCases (fun j => by simp [indices])
      (fun j => by simp [indices]) i
  constructor
  · intro hy
    refine ⟨p, ?_, fun _ => rfl⟩
    rwa [happ]
  · rintro ⟨q, h, he⟩
    have hqp : q = p := funext he
    rw [happ, hqp] at h
    exact h

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem continuous_append {n m : ℕ} (p : Fin m → F) :
    Continuous (Fin.append p : (Fin n → F) → Fin (m + n) → F) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (continuous_const : Continuous (fun _ : Fin n → F => p j))
  · simpa only [Fin.append_right] using (continuous_apply j : Continuous (fun x : Fin n → F => x j))

private def restrictStack {m k : ℕ} {c : Cell F (m + k)} {b : Cell F k}
    (p : Fin m → F) (h : b.carrier = slice p c.carrier) (s : Stack c) : Stack b := by
  let inc : b.carrier → c.carrier := fun y => ⟨Fin.append p y.val, (congrArg (fun S : Set (Fin k → F) => y.val ∈ S) h).mp y.property⟩
  exact
    { count := s.count
      cut := fun i => s.cut i ∘ inc
      continuous_cut := fun i => (s.continuous_cut i).comp
        (((continuous_append p).comp continuous_subtype_val).subtype_mk _)
      strictMono_cut := fun y => s.strictMono_cut (inc y) }

private theorem restrictStack_carrier {m k : ℕ} {c : Cell F (m + k)} {b : Cell F k}
    (p : Fin m → F) (h : b.carrier = slice p c.carrier) (s : Stack c)
    (i : Fin s.count ⊕ Fin (s.count + 1)) :
    (stackCell (restrictStack p h s) i).carrier = slice p (stackCell s i).carrier := by
  ext z
  rw [← Fin.snoc_init_self z]
  change _ ↔ Fin.append p (@Fin.snoc k (fun _ => F) (Fin.init z) (z (Fin.last k))) ∈ (stackCell s i).carrier
  rw [Fin.append_snoc]
  have hl : (@Fin.snoc (m + k) (fun _ => F) (Fin.append p (Fin.init z))
      (z (Fin.last k))) (Fin.last (m + k)) = z (Fin.last k) := Fin.snoc_last _ _
  have hb : Fin.init z ∈ b.carrier ↔ Fin.append p (Fin.init z) ∈ c.carrier :=
    iff_of_eq (congrArg (fun S : Set (Fin k → F) => Fin.init z ∈ S) h)
  cases i with
  | inl i =>
    simp only [Specs.JointGeometry.GEO13_Cylinders.stackCell,
      Specs.JointGeometry.GEO13_Cylinders.sectionCell, mem_ofPred_eq,
      Nat.add_succ, Fin.init_snoc, Fin.snoc_last, restrictStack, Function.comp_apply, hl]
    exact ⟨fun ⟨hbase, ht⟩ => ⟨hb.mp hbase, ht⟩,
      fun ⟨hbase, ht⟩ => ⟨hb.mpr hbase, ht⟩⟩
  | inr i =>
    simp only [Specs.JointGeometry.GEO13_Cylinders.stackCell,
      Specs.JointGeometry.GEO13_Cylinders.bandCell, mem_ofPred_eq,
      Nat.add_succ, Fin.init_snoc, Fin.snoc_last, restrictStack, Function.comp_apply, hl]
    exact ⟨fun ⟨hbase, ht⟩ => ⟨hb.mp hbase, ht⟩,
      fun ⟨hbase, ht⟩ => ⟨hb.mpr hbase, ht⟩⟩

private abbrev parameterProjection {m k : ℕ} (z : Fin (m + k) → F) : Fin m → F :=
  z ∘ Fin.castAdd k

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem parameterProjection_succ {m k : ℕ} :
    (parameterProjection (k := k + 1) : (Fin (m + (k + 1)) → F) → Fin m → F) =
      parameterProjection (k := k) ∘ Fin.init := rfl

private theorem stack_parameterProjection {m k : ℕ} {c : Cell F (m + k)} (s : Stack c)
    (i : Fin s.count ⊕ Fin (s.count + 1)) :
    parameterProjection (k := k + 1) '' (stackCell s i).carrier = parameterProjection (k := k) '' c.carrier := by
  rw [parameterProjection_succ]
  exact (image_image (parameterProjection (k := k)) (Fin.init : (Fin (m + k + 1) → F) → _) _).symm.trans
    (congrArg (Set.image (parameterProjection (k := k))) (stackCellProject s i))

/-- Every parameter-first decomposition has a prefix at the parameter dimension. -/
theorem exists_base_level {K : Type u} [LinearOrder K] {m k : ℕ}
    (total : CylindricalDecomposition K (m + k)) :
    ∃ base : CylindricalDecomposition K m, HasBaseLevel base k total := by
  induction k with
  | zero => exact ⟨total, .zero⟩
  | succ k ih =>
    rcases total with ⟨cells, levels⟩
    cases levels with
    | succ previous stack =>
      obtain ⟨base, h⟩ := ih ⟨_, previous⟩
      exact ⟨base, h.succ stack⟩

/-- Slice all the stacks over a fixed base cell, retaining their graph and band indices. -/
theorem fiber_cells : fiberCellsStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E m k base total hlevels
  induction hlevels with
  | zero =>
    intro _ b p
    let over := {c : base.1 | parameterProjection (k := 0) '' c.val.carrier = b.val.carrier}
    have hparameterProjection : (parameterProjection (k := 0) : (Fin m → F) → Fin m → F) = id := by
      funext z i
      exact congrArg z (Fin.ext rfl)
    have huniq : ∀ c : base.1, c ∈ over → c = b := by
      intro c hc
      have he : c.val.carrier = b.val.carrier := by
        simpa [over, hparameterProjection] using hc
      obtain ⟨d, _, hd⟩ := decompositionPartition base p.val
      exact (hd c ((congrArg (fun S : Set (Fin m → F) => p.val ∈ S) he).mpr p.property)).trans (hd b p.property).symm
    have hb : b ∈ over := by simp [over, hparameterProjection]
    let d : CylindricalDecomposition F 0 := ⟨{pointCell F}, .zero⟩
    let e : over ≃ d.1 :=
      { toFun := fun _ => ⟨pointCell F, by simp [d]⟩
        invFun := fun _ => ⟨b, hb⟩
        left_inv := fun c => Subtype.ext (huniq c.val c.property).symm
        right_inv := fun c => Subtype.ext (Set.mem_singleton_iff.mp c.property).symm }
    have happ (y : Fin 0 → F) : Fin.append p.val y = p.val := by
      funext i
      exact Fin.append_left p.val y ⟨i.val, i.isLt⟩
    refine ⟨d, trivial, e, ?_, ?_⟩
    · intro c
      have hc := huniq c.val c.property
      refine ⟨?_, by simpa [e, Specs.JointGeometry.GEO13_Cylinders.pointCell] using congrArg (fun c : base.1 => c.val.dimension) hc.symm⟩
      ext y
      change True ↔ Fin.append p.val y ∈ c.val.val.carrier
      rw [happ, hc]
      exact iff_of_true trivial p.property
    · intro c hc
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      change Fin.append p.val y ∈ c.val.carrier at hy
      rw [happ] at hy
      obtain ⟨d, _, hd⟩ := decompositionPartition base p.val
      have hcb := (hd c hy).trans (hd b p.property).symm
      exact hc (show c ∈ over by rw [hcb]; exact hb)
  | @succ k total hprev stack ih =>
    intro hdef b p
    obtain ⟨hdefPrev, hsections⟩ := hdef
    obtain ⟨d, hd, e, he, hnone⟩ := ih hdefPrev b p
    let fiberStack : ∀ a : d.1, Stack a.val := fun a =>
      restrictStack p.val (by simpa using (he (e.symm a)).1) (stack (e.symm a).val)
    let next : CylindricalDecomposition F (k + 1) := ⟨liftCells d.1 fiberStack, .succ d.2 fiberStack⟩
    let over := {c : (liftCells total.1 stack) |
      parameterProjection (k := k + 1) '' c.val.carrier = b.val.carrier}
    let restriction : over → Cell F (k + 1) := fun c =>
      ⟨slice p.val c.val.val.carrier, c.val.val.dimension - b.val.dimension⟩
    have hstack (a : d.1) (i : Fin (fiberStack a).count ⊕ Fin ((fiberStack a).count + 1)) :
        (stackCell (fiberStack a) i).carrier =
          slice p.val (stackCell (stack (e.symm a).val) i).carrier :=
      restrictStack_carrier p.val _ _ i
    have repr (a : d.1) (i : Fin (fiberStack a).count ⊕ Fin ((fiberStack a).count + 1)) :
        ∃ c : over, c.val.val = stackCell (stack (e.symm a).val) i ∧
          restriction c = stackCell (fiberStack a) i := by
      let c : liftCells total.1 stack := ⟨_, ⟨(e.symm a).val, i, rfl⟩⟩
      have hc : c ∈ over := (stack_parameterProjection _ i).trans (e.symm a).property
      refine ⟨⟨c, hc⟩, rfl, ?_⟩
      have hdim : a.val.dimension + b.val.dimension = (e.symm a).val.val.dimension := by
        simpa using (he (e.symm a)).2
      have hcarrier := hstack a i
      cases i with
      | inl i =>
        change Specs.JointGeometry.GEO13_Cylinders.Cell.mk _ (_ - _) = Specs.JointGeometry.GEO13_Cylinders.Cell.mk _ _
        congr 1
        · exact hcarrier.symm
        · change (e.symm a).val.val.dimension - b.val.dimension = a.val.dimension
          omega
      | inr i =>
        change Specs.JointGeometry.GEO13_Cylinders.Cell.mk _ (_ - _) = Specs.JointGeometry.GEO13_Cylinders.Cell.mk _ _
        congr 1
        · exact hcarrier.symm
        · change (e.symm a).val.val.dimension + 1 - b.val.dimension = a.val.dimension + 1
          omega
    have hmap : ∀ c : over, restriction c ∈ next.1 := by
      rintro ⟨⟨c, ⟨a, i, rfl⟩⟩, hc⟩
      have ha := (stack_parameterProjection (stack a) i).symm.trans hc
      let a' := e ⟨a, ha⟩
      have hre : e.symm a' = ⟨a, ha⟩ := e.symm_apply_apply _
      have transport (q q' : {a : total.1 // parameterProjection (k := k) '' a.val.carrier = b.val.carrier})
          (h : q = q') (i : Fin (stack q.val).count ⊕ Fin ((stack q.val).count + 1)) :
          ∃ j : Fin (stack q'.val).count ⊕ Fin ((stack q'.val).count + 1),
            stackCell (stack q'.val) j = stackCell (stack q.val) i := by
        subst q'
        exact ⟨i, rfl⟩
      obtain ⟨hi, hti⟩ := transport ⟨a, ha⟩ (e.symm a') hre.symm i
      change ∃ a'' : d.1, ∃ j, _ = stackCell (fiberStack a'') j
      refine ⟨a', hi, ?_⟩
      obtain ⟨c', hc', hr'⟩ := repr a' hi
      rw [← hr']
      have htotal : c'.val.val = stackCell (stack a) i := hc'.trans hti
      exact congrArg (fun d : Cell F (m + k + 1) =>
        Specs.JointGeometry.GEO13_Cylinders.Cell.mk (slice (k := k + 1) p.val d.carrier) (d.dimension - b.val.dimension)) htotal.symm
    let f : over → next.1 := fun c => ⟨restriction c, hmap c⟩
    have hinj : Function.Injective f := by
      intro c c' h
      obtain ⟨y, hy⟩ := levels_nonempty next.2 (f c)
      have hy' : y ∈ (f c').val.carrier := h ▸ hy
      obtain ⟨a, _, ha⟩ := decompositionPartition (n := m + (k + 1)) ⟨_, .succ total.2 stack⟩ (Fin.append p.val y)
      exact Subtype.ext ((ha c.val hy).trans (ha c'.val hy').symm)
    have hsurj : Function.Surjective f := by
      rintro ⟨c, ⟨a, i, rfl⟩⟩
      obtain ⟨a', _, ha'⟩ := repr a i
      exact ⟨a', Subtype.ext ha'⟩
    refine ⟨next, ⟨hd, ?_⟩, Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_⟩
    · intro a i
      rw [show (sectionCell (fiberStack a) i).carrier = (stackCell (fiberStack a) (.inl i)).carrier from rfl,
        hstack]
      exact definable_slice p.val (hsections (e.symm a).val i)
    · intro c
      refine ⟨rfl, ?_⟩
      change c.val.val.dimension - b.val.dimension + b.val.dimension = c.val.val.dimension
      have hle : b.val.dimension ≤ c.val.val.dimension := by
        obtain ⟨a, i, hc⟩ := c.val.property
        have hh := c.property
        change parameterProjection (k := k + 1) '' c.val.val.carrier = _ at hh
        rw [hc] at hh
        have hproj : parameterProjection (k := k) '' a.val.carrier = b.val.carrier :=
          (stack_parameterProjection (stack a) i).symm.trans hh
        have hdim := (he ⟨a, hproj⟩).2
        rw [hc]
        change _ + b.val.dimension = a.val.dimension at hdim
        cases i with
        | inl j => change b.val.dimension ≤ a.val.dimension; omega
        | inr j => change b.val.dimension ≤ a.val.dimension + 1; omega
      omega
    · rintro ⟨c, a, i, rfl⟩ hbad
      have ha : parameterProjection (k := k) '' a.val.carrier ≠ b.val.carrier :=
        fun h => hbad ((stack_parameterProjection (stack a) i).trans h)
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      change Fin.append p.val y ∈ (stackCell (stack a) i).carrier at hy
      have h := stack_subset_cylinder (stack a) i hy
      change (@Fin.init (m + k) (fun _ => F) (Fin.append (m := m) (n := k + 1) p.val y)) ∈ a.val.carrier at h
      rw [← Fin.snoc_init_self y, Fin.append_snoc] at h
      have hinit : (@Fin.init (m + k) (fun _ => F) (Fin.snoc (Fin.append p.val (Fin.init y)) (y (Fin.last k)))) = _ := Fin.init_snoc _ _
      rw [hinit] at h
      have hempty := hnone a ha
      have hm : Fin.init y ∈ slice p.val a.val.carrier := h
      rwa [hempty] at hm

end Fibers

section Rescaling

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private def compress (t : F) : F := t / (1 + |t|)
private def expand (t : F) : F := t / (1 - |t|)
/-- Compactify the height coordinate before applying the affine band rescaling. -/
private def squash (t : F) : F := (compress t + 1) / 2
private def stretch (t : F) : F := expand (2 * t - 1)

private theorem compress_mem (t : F) : |compress t| < 1 := by
  have hp : 0 < 1 + |t| := by positivity
  rw [compress, abs_div, abs_of_pos hp, div_lt_one hp]
  linarith

private theorem expand_compress (t : F) : expand (compress t) = t := by
  have hp : 0 < 1 + |t| := by positivity
  unfold expand compress
  rw [abs_div, abs_of_pos hp,
    show 1 - |t| / (1 + |t|) = 1 / (1 + |t|) by field_simp; ring]
  field_simp

private theorem compress_expand {t : F} (ht : |t| < 1) : compress (expand t) = t := by
  have hp : 0 < 1 - |t| := sub_pos.mpr ht
  unfold compress expand
  rw [abs_div, abs_of_pos hp,
    show 1 + |t| / (1 - |t|) = 1 / (1 - |t|) by field_simp; ring]
  field_simp

private theorem compress_strictMono : StrictMono (compress : F → F) := by
  intro x y hxy
  unfold compress
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  by_cases hxn : 0 ≤ x
  · have hyn := hxn.trans hxy.le
    rw [div_lt_div_iff₀ hx hy, abs_of_nonneg hxn, abs_of_nonneg hyn]
    nlinarith
  · by_cases hyn : 0 ≤ y
    · exact (div_neg_of_neg_of_pos (lt_of_not_ge hxn) hx).trans_le (div_nonneg hyn hy.le)
    · rw [div_lt_div_iff₀ hx hy, abs_of_neg (lt_of_not_ge hxn), abs_of_neg (lt_of_not_ge hyn)]
      nlinarith

private theorem squash_strictMono : StrictMono (squash : F → F) :=
  fun _ _ h => div_lt_div_of_pos_right (add_lt_add_left (compress_strictMono h) 1) (by norm_num)

private theorem squash_mem (t : F) : squash t ∈ Ioo 0 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (compress_mem t)
  constructor <;> unfold squash
  · exact div_pos (by linarith) (by norm_num)
  · exact (div_lt_one (by norm_num)).mpr (by linarith)

private theorem stretch_squash (t : F) : stretch (squash t) = t := by
  unfold stretch squash
  rw [show 2 * ((compress t + 1) / 2) - 1 = compress t by ring, expand_compress]

private theorem squash_stretch {t : F} (ht : t ∈ Ioo 0 1) : squash (stretch t) = t := by
  obtain ⟨h₀, h₁⟩ := ht
  unfold squash stretch
  rw [compress_expand (abs_lt.mpr ⟨by linarith, by linarith⟩)]
  ring

private theorem continuous_squash : Continuous (squash : F → F) := by
  unfold squash compress
  exact (((continuous_id.div (continuous_const.add continuous_abs) (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x)).ne')).add
    continuous_const).div_const 2)

private theorem continuous_stretch_comp {X : Type*} [TopologicalSpace X] {f : X → F}
    (hf : Continuous f) (h : ∀ x, f x ∈ Ioo 0 1) : Continuous (fun x => stretch (f x)) := by
  unfold stretch expand
  have hcont := (continuous_const (y := (2 : F))).mul hf |>.sub (continuous_const (y := (1 : F)))
  apply hcont.div (continuous_const.sub (continuous_abs.comp hcont))
  intro x
  have ha : |2 * f x - 1| < 1 := abs_lt.mpr ⟨by linarith [(h x).1], by linarith [(h x).2]⟩
  exact (sub_pos.mpr ha).ne'

end Rescaling

section DefinableCharts

noncomputable section

set_option linter.style.haveILetI false

open FirstOrder
open private dCongr dPull dAnd dEx dFiniteAll dLe dLt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

private local instance : E.language.Structure F := E.interpretation
private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private abbrev ScalarDefinable (E : Expansion.{u,v,w} F) {ι : Type*} (f : (ι → F) → F) :=
  (univ : Set F).DefinableFun E.language f

private theorem scalar_term {ι : Type*} (t : Language.ring.Term ι) {f : (ι → F) → F}
    (hf : ∀ x, f x = @Language.Term.realize _ _
      (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ x t) :
    ScalarDefinable E f := by
  letI : FirstOrder.Ring.CompatibleRing F := FirstOrder.Ring.compatibleRingOfRing F
  letI := orderedRingStructure F
  letI : E.inclusion.IsExpansionOn F := E.preserves
  let ϕ : Language.ring →ᴸ orderedRingLanguage := Language.LHom.sumInl
  have hϕ : ϕ.IsExpansionOn F := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h := ((E.inclusion.onTerm (ϕ.onTerm t)).definableFun_realize (M := F)).of_empty
    (A := (univ : Set F))
  have heq : (E.inclusion.onTerm (ϕ.onTerm t)).realize = f := by
    ext x
    rw [Language.LHom.realize_onTerm, Language.LHom.realize_onTerm]
    exact (hf x).symm
  exact heq ▸ h

private theorem scalar_coord {ι : Type*} (i : ι) : ScalarDefinable E (fun x => x i) :=
  Set.DefinableFun.proj E.language

private theorem scalar_const {ι : Type*} (c : F) : ScalarDefinable E (fun _ : ι → F => c) :=
  E.language.definableFun_const _ (mem_univ _)

private theorem scalar_binary {ι : Type*} {f g : (ι → F) → F}
    (hf : ScalarDefinable E f) (hg : ScalarDefinable E g)
    {op : F → F → F} (hop : ScalarDefinable E (fun x : Fin 2 → F => op (x 0) (x 1))) :
    ScalarDefinable E (fun x => op (f x) (g x)) := by
  exact Set.DefinableFun.comp (g := fun x => ![f x, g x])
    (fun i => by fin_cases i <;> assumption) hop

private theorem scalar_add {ι : Type*} {f g : (ι → F) → F}
    (hf : ScalarDefinable E f) (hg : ScalarDefinable E g) :
    ScalarDefinable E (fun x => f x + g x) := by
  apply scalar_binary hf hg
  apply scalar_term (Language.Term.var 0 + Language.Term.var 1)
  intro x
  letI : FirstOrder.Ring.CompatibleRing F := FirstOrder.Ring.compatibleRingOfRing F
  simp

private theorem scalar_mul {ι : Type*} {f g : (ι → F) → F}
    (hf : ScalarDefinable E f) (hg : ScalarDefinable E g) :
    ScalarDefinable E (fun x => f x * g x) := by
  apply scalar_binary hf hg
  apply scalar_term (Language.Term.var 0 * Language.Term.var 1)
  intro x
  letI : FirstOrder.Ring.CompatibleRing F := FirstOrder.Ring.compatibleRingOfRing F
  simp

private theorem scalar_neg {ι : Type*} {f : (ι → F) → F} (hf : ScalarDefinable E f) :
    ScalarDefinable E (fun x => -f x) := by
  have hneg : ScalarDefinable E (fun x : Fin 1 → F => -x 0) := by
    apply scalar_term (-Language.Term.var 0)
    intro x
    letI : FirstOrder.Ring.CompatibleRing F := FirstOrder.Ring.compatibleRingOfRing F
    simp
  exact Set.DefinableFun.comp (g := fun x _ => f x) (fun _ => hf) hneg

private theorem scalar_sub {ι : Type*} {f g : (ι → F) → F}
    (hf : ScalarDefinable E f) (hg : ScalarDefinable E g) :
    ScalarDefinable E (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using scalar_add hf (scalar_neg hg)

private theorem scalar_le {ι : Type*} {f g : (ι → F) → F}
    (hf : ScalarDefinable E f) (hg : ScalarDefinable E g) :
    Definable E {x | f x ≤ g x} := by
  exact (dLe (E := E) (0 : Fin 2) 1).preimage_map
    (F := fun x => ![f x, g x]) (fun i => by fin_cases i <;> assumption)

private theorem scalar_lt {ι : Type*} {f g : (ι → F) → F}
    (hf : ScalarDefinable E f) (hg : ScalarDefinable E g) :
    Definable E {x | f x < g x} := by
  exact (dLt (E := E) (0 : Fin 2) 1).preimage_map
    (F := fun x => ![f x, g x]) (fun i => by fin_cases i <;> assumption)

private theorem scalar_inv {ι : Type*} {f : (ι → F) → F} (hf : ScalarDefinable E f) :
    ScalarDefinable E (fun x => (f x)⁻¹) := by
  have hf' : ScalarDefinable E (fun x : Option ι → F => f (x ∘ some)) := by
    simpa [Set.DefinableFun, Function.tupleGraph, Function.comp_def] using
      hf.preimage_comp (fun | none => none | some j => some (some j))
  have hz := (scalar_coord (E := E) (none : Option ι)).ofPred_eq_const (mem_univ (0 : F))
  have ha := hf'.ofPred_eq_const (mem_univ (0 : F))
  have hb := (scalar_mul hf' (scalar_coord none)).ofPred_eq_const (mem_univ (1 : F))
  exact dCongr ((dAnd ha hz).union hb) (fun x => by
    change (f (x ∘ some))⁻¹ = x none ↔ (f (x ∘ some) = 0 ∧ x none = 0) ∨ f (x ∘ some) * x none = 1
    by_cases hx : f (x ∘ some) = 0
    · simp [hx, eq_comm]
    · simp only [hx, false_and, false_or]
      exact ⟨fun h => h ▸ mul_inv_cancel₀ hx,
        fun h => mul_left_cancel₀ hx ((mul_inv_cancel₀ hx).trans h.symm)⟩)

private theorem scalar_div {ι : Type*} {f g : (ι → F) → F}
    (hf : ScalarDefinable E f) (hg : ScalarDefinable E g) :
    ScalarDefinable E (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using scalar_mul hf (scalar_inv hg)

private theorem scalar_abs {ι : Type*} {f : (ι → F) → F} (hf : ScalarDefinable E f) :
    ScalarDefinable E (fun x => |f x|) := by
  have h : (fun x => |f x|) = fun x => if 0 ≤ f x then f x else -f x := by
    funext x
    split_ifs with hx
    · exact abs_of_nonneg hx
    · exact abs_of_neg (lt_of_not_ge hx)
  rw [h]
  exact Set.DefinableFun.ite (scalar_le (scalar_const 0) hf) hf (scalar_neg hf)

private theorem scalar_squash {ι : Type*} {f : (ι → F) → F} (hf : ScalarDefinable E f) :
    ScalarDefinable E (fun x => squash (f x)) :=
  scalar_div (scalar_add (scalar_div hf (scalar_add (scalar_const 1) (scalar_abs hf)))
    (scalar_const 1)) (scalar_const 2)

private theorem definable_inverse_graph {n k : ℕ} {s : Set (Fin n → F)} {t : Set (Fin k → F)}
    (e : s ≃ t) (he : DefinableMap E (fun x => (e x).val)) :
    DefinableMap E (fun y => (e.symm y).val) := by
  apply dCongr (dPull he (@Sum.swap (Fin n) (Fin k)))
  intro z
  change (∃ y : t, z ∘ Sum.inl = y.val ∧ z ∘ Sum.inr = (e.symm y).val) ↔
    (∃ x : s, z ∘ Sum.inr = x.val ∧ z ∘ Sum.inl = (e x).val)
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨e.symm y, hx, by simpa using hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨e x, hy, by simpa using hx⟩

private theorem definable_restrict_map {n k : ℕ} {s : Set (Fin n → F)}
    (hs : Definable E s) {f : (Fin n → F) → Fin k → F}
    (hf : ∀ i, ScalarDefinable E (fun x => f x i)) :
    DefinableMap E (fun x : s => f x.val) := by
  have h := dAnd (dPull hs (Sum.inl : Fin n → Fin n ⊕ Fin k)) (dFiniteAll fun i : Fin k =>
    (Set.DefinableFun.comp (fun j => scalar_coord (Sum.inl j)) (hf i)).ofPred_eq
      (scalar_coord (Sum.inr i)))
  apply dCongr h
  intro z
  change (∃ x : s, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = f x.val) ↔
    z ∘ Sum.inl ∈ s ∧ ∀ i, f (z ∘ Sum.inl) i = z (Sum.inr i)
  constructor
  · rintro ⟨x, hx, hfx⟩
    exact ⟨hx.symm ▸ x.property, fun i => by rw [hx, ← hfx]; rfl⟩
  · rintro ⟨hz, he⟩
    exact ⟨⟨_, hz⟩, rfl, (funext he).symm⟩

private theorem definable_domain {n k : ℕ} {s : Set (Fin n → F)} {f : s → Fin k → F}
    (hf : DefinableMap E f) : Definable E s := by
  apply dCongr (dEx hf)
  intro x
  change x ∈ s ↔ ∃ y : Fin k → F, ∃ z : s,
    Sum.elim x y ∘ Sum.inl = z.val ∧ Sum.elim x y ∘ Sum.inr = f z
  constructor
  · exact fun hx => ⟨f ⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩
  · rintro ⟨_, z, hz, _⟩
    change x = z.val at hz
    rw [hz]
    exact z.property

private def totalCut {n : ℕ} {base : Cell F n} (s : Stack base) (i : Fin s.count)
    (x : Fin n → F) : F :=
  haveI := Classical.propDecidable
  if h : x ∈ base.carrier then s.cut i ⟨x, h⟩ else 0

private theorem scalar_totalCut {n : ℕ} {base : Cell F n} {s : Stack base} {i : Fin s.count}
    (hb : Definable E base.carrier) (hs : Definable E (sectionCell s i).carrier) :
    ScalarDefinable E (totalCut s i) := by
  let f : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some
  have ha := dPull hs f
  have hn := (dPull hb some).compl
  have hzero := (scalar_coord (E := E) (none : Option (Fin n))).ofPred_eq_const (mem_univ 0)
  apply dCongr (ha.union (dAnd hn hzero))
  intro z
  have hf : Fin.init (z ∘ f) = z ∘ some := by ext j; simp [Fin.init, f]
  have hlast : (z ∘ f) (Fin.last n) = z none := by simp [f]
  change totalCut s i (z ∘ some) = z none ↔
    (∃ h : Fin.init (z ∘ f) ∈ base.carrier, (z ∘ f) (Fin.last n) = s.cut i _ ) ∨
      (z ∘ some ∉ base.carrier ∧ z none = 0)
  simp only [hf, hlast]
  by_cases hx : z ∘ some ∈ base.carrier
  · simp [totalCut, hx, eq_comm]
  · simp [totalCut, hx, eq_comm]

private def bandLower {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : Fin n → F) : F :=
  if h : 0 < j.val then squash (totalCut s ⟨j.val - 1, by omega⟩ x) else 0

private def bandUpper {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : Fin n → F) : F :=
  if h : j.val < s.count then squash (totalCut s ⟨j.val, h⟩ x) else 1

omit [IsRealClosed F] in
private theorem band_mem_iff {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (z : Fin (n + 1) → F) :
    z ∈ (bandCell s j).carrier ↔ Fin.init z ∈ base.carrier ∧
      squash (z (Fin.last n)) ∈ Ioo (bandLower s j (Fin.init z)) (bandUpper s j (Fin.init z)) := by
  let x := Fin.init z
  let t := z (Fin.last n)
  change (∃ h : x ∈ base.carrier, (∀ i : Fin s.count, i.val < j.val → s.cut i ⟨x, h⟩ < t) ∧
    (∀ i : Fin s.count, j.val ≤ i.val → t < s.cut i ⟨x, h⟩)) ↔ _
  have hlo (h : x ∈ base.carrier) :
      (∀ i : Fin s.count, i.val < j.val → s.cut i ⟨x, h⟩ < t) ↔ bandLower s j x < squash t := by
    by_cases hp : 0 < j.val
    · rw [bandLower, dite_eq_left hp, totalCut, dite_eq_left h, squash_strictMono.lt_iff_lt]
      exact ⟨fun hh => hh _ (show j.val - 1 < j.val by omega), fun hh i hi =>
        ((s.strictMono_cut ⟨x, h⟩).monotone (show i.val ≤ j.val - 1 by omega)).trans_lt hh⟩
    · rw [bandLower, dite_eq_right hp]
      exact iff_of_true (fun _ hi => by omega) (squash_mem t).1
  have hup (h : x ∈ base.carrier) :
      (∀ i : Fin s.count, j.val ≤ i.val → t < s.cut i ⟨x, h⟩) ↔ squash t < bandUpper s j x := by
    by_cases hp : j.val < s.count
    · rw [bandUpper, dite_eq_left hp, totalCut, dite_eq_left h, squash_strictMono.lt_iff_lt]
      exact ⟨fun hh => hh _ le_rfl, fun hh i hi =>
        hh.trans_le ((s.strictMono_cut ⟨x, h⟩).monotone hi)⟩
    · rw [bandUpper, dite_eq_right hp]
      exact iff_of_true (fun i hi => by have := i.isLt; omega) (squash_mem t).2
  exact ⟨fun ⟨h, hl, hu⟩ => ⟨h, (hlo h).mp hl, (hup h).mp hu⟩,
    fun ⟨h, hl, hu⟩ => ⟨h, (hlo h).mpr hl, (hup h).mpr hu⟩⟩

omit [IsRealClosed F] in
private theorem bandLower_nonneg {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : Fin n → F) : 0 ≤ bandLower s j x := by
  unfold bandLower
  split
  · exact (squash_mem _).1.le
  · exact le_rfl

omit [IsRealClosed F] in
private theorem bandUpper_le_one {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : Fin n → F) : bandUpper s j x ≤ 1 := by
  unfold bandUpper
  split
  · exact (squash_mem _).2.le
  · exact le_rfl

omit [IsRealClosed F] in
private theorem continuous_bandLower {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) : Continuous (fun x : base.carrier => bandLower s j x.val) := by
  by_cases hj : 0 < j.val
  · simpa [bandLower, hj, totalCut, Subtype.property, Function.comp_def] using
      continuous_squash.comp (s.continuous_cut ⟨j.val - 1, by omega⟩)
  · simpa [bandLower, hj] using (continuous_const : Continuous (fun _ : base.carrier => (0 : F)))

omit [IsRealClosed F] in
private theorem continuous_bandUpper {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) : Continuous (fun x : base.carrier => bandUpper s j x.val) := by
  by_cases hj : j.val < s.count
  · simpa [bandUpper, hj, totalCut, Subtype.property, Function.comp_def] using
      continuous_squash.comp (s.continuous_cut ⟨j.val, hj⟩)
  · simpa [bandUpper, hj] using (continuous_const : Continuous (fun _ : base.carrier => (1 : F)))

private theorem scalar_bandLower {ι : Type*} [Finite ι] {n : ℕ}
    {base : Cell F n} (s : Stack base) (j : Fin (s.count + 1))
    (hb : Definable E base.carrier) (hs : ∀ i, Definable E (sectionCell s i).carrier)
    (f : Fin n → ι) :
    ScalarDefinable E (fun z => bandLower s j (z ∘ f)) := by
  by_cases hj : 0 < j.val
  · simpa only [bandLower, dite_eq_left hj, Function.comp_def] using scalar_squash
      (Set.DefinableFun.comp (fun i => scalar_coord (f i)) (scalar_totalCut hb (hs ⟨j.val - 1, by omega⟩)))
  · simpa only [bandLower, dite_eq_right hj] using (scalar_const (E := E) (ι := ι) 0)

private theorem scalar_bandUpper {ι : Type*} [Finite ι] {n : ℕ}
    {base : Cell F n} (s : Stack base) (j : Fin (s.count + 1))
    (hb : Definable E base.carrier) (hs : ∀ i, Definable E (sectionCell s i).carrier)
    (f : Fin n → ι) :
    ScalarDefinable E (fun z => bandUpper s j (z ∘ f)) := by
  by_cases hj : j.val < s.count
  · simpa only [bandUpper, dite_eq_left hj, Function.comp_def] using scalar_squash
      (Set.DefinableFun.comp (fun i => scalar_coord (f i)) (scalar_totalCut hb (hs ⟨j.val, hj⟩)))
  · simpa only [bandUpper, dite_eq_right hj] using (scalar_const (E := E) (ι := ι) 1)

private theorem definable_band {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (hb : Definable E base.carrier)
    (hs : ∀ i, Definable E (sectionCell s i).carrier) : Definable E (bandCell s j).carrier := by
  have hlo := scalar_bandLower s j hb hs Fin.castSucc
  have hup := scalar_bandUpper s j hb hs Fin.castSucc
  have hz := scalar_squash (scalar_coord (E := E) (Fin.last n))
  exact dCongr (dAnd (dPull hb Fin.castSucc) (dAnd (scalar_lt hlo hz) (scalar_lt hz hup)))
    (band_mem_iff s j)

private def sectionHomeomorph {n : ℕ} {base : Cell F n} (s : Stack base) (i : Fin s.count) :
    (sectionCell s i).carrier ≃ₜ base.carrier := by
  let forward : (sectionCell s i).carrier → base.carrier :=
    fun z => ⟨Fin.init z.val, z.property.choose⟩
  let backward : base.carrier → (sectionCell s i).carrier := fun x =>
    ⟨Fin.snoc x.val (s.cut i x), by
      refine ⟨by simp, ?_⟩
      simp⟩
  refine ⟨⟨forward, backward, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change Fin.snoc (Fin.init z.val) (s.cut i (forward z)) = z.val
    have hz : z.val (Fin.last n) = s.cut i (forward z) := z.property.choose_spec
    rw [← hz, Fin.snoc_init_self]
  · intro x
    apply Subtype.ext
    change Fin.init (@Fin.snoc n (fun _ => F) x.val (s.cut i x)) = x.val
    exact Fin.init_snoc _ _
  · exact (continuous_init.comp continuous_subtype_val).subtype_mk _
  · exact (continuous_snoc continuous_subtype_val (s.continuous_cut i)).subtype_mk _

private theorem section_chart {n k : ℕ} {base : Cell F n} {target : Set (Fin k → F)}
    (s : Stack base) (i : Fin s.count) (hs : Definable E (sectionCell s i).carrier)
    (e : base.carrier ≃ₜ target) (he : DefinableMap E (fun x => (e x).val)) :
    HasDefinableHomeomorph E (sectionCell s i).carrier target := by
  let e' := (sectionHomeomorph s i).trans e
  have hf : DefinableMap E (fun x => (e' x).val) := by
    have hh := dAnd (dPull hs (Sum.inl : Fin (n + 1) → Fin (n + 1) ⊕ Fin k))
      (dPull he (Sum.map Fin.castSucc id))
    apply dCongr hh
    intro z
    change (∃ x : (sectionCell s i).carrier, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = _) ↔
      (z ∘ Sum.inl ∈ (sectionCell s i).carrier ∧
        ∃ y : base.carrier, Fin.init (z ∘ Sum.inl) = y.val ∧ z ∘ Sum.inr = (e y).val)
    constructor
    · rintro ⟨x, hx, hz⟩
      refine ⟨hx.symm ▸ x.property, sectionHomeomorph s i x, ?_, hz⟩
      change Fin.init (z ∘ Sum.inl) = Fin.init x.val
      exact congrArg Fin.init hx
    · rintro ⟨hx, y, hy, hz⟩
      refine ⟨⟨z ∘ Sum.inl, hx⟩, rfl, ?_⟩
      have hq : sectionHomeomorph s i ⟨z ∘ Sum.inl, hx⟩ = y := by
        apply Subtype.ext
        change Fin.init (z ∘ Sum.inl) = y.val
        exact hy
      exact hz.trans (congrArg (fun q : base.carrier => (e q).val) hq).symm
  exact ⟨e', hf, definable_inverse_graph e'.toEquiv hf⟩

open private exists_band_height from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders

private theorem band_bounds_lt {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : base.carrier) :
    bandLower s j x.val < bandUpper s j x.val := by
  obtain ⟨t, hl, hu⟩ := exists_band_height s x j
  have hz : Fin.snoc x.val t ∈ (bandCell s j).carrier := by
    refine ⟨by simp, ?_⟩
    simpa using And.intro hl hu
  have h := ((band_mem_iff s j _).mp hz).2
  exact (by simpa only [Fin.init_snoc] using h.1.trans h.2)

private def bandBase {n : ℕ} {base : Cell F n} {s : Stack base} {j : Fin (s.count + 1)}
    (z : (bandCell s j).carrier) : base.carrier := ⟨Fin.init z.val, z.property.choose⟩

private def bandFraction {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (z : Fin (n + 1) → F) : F :=
  (squash (z (Fin.last n)) - bandLower s j (Fin.init z)) /
    (bandUpper s j (Fin.init z) - bandLower s j (Fin.init z))

private theorem bandFraction_mem {n : ℕ} {base : Cell F n} {s : Stack base}
    {j : Fin (s.count + 1)} (z : (bandCell s j).carrier) :
    bandFraction s j z.val ∈ Ioo 0 1 := by
  have h := ((band_mem_iff s j z.val).mp z.property).2
  have hp := sub_pos.mpr (h.1.trans h.2)
  exact ⟨div_pos (sub_pos.mpr h.1) hp, (div_lt_one hp).mpr (sub_lt_sub_right h.2 _)⟩

private def bandInterpolation {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : base.carrier) (t : F) : F :=
  bandLower s j x.val + t * (bandUpper s j x.val - bandLower s j x.val)

private theorem bandInterpolation_mem {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : base.carrier) {t : F} (ht : t ∈ Ioo 0 1) :
    bandInterpolation s j x t ∈ Ioo (bandLower s j x.val) (bandUpper s j x.val) := by
  have hp := sub_pos.mpr (band_bounds_lt s j x)
  constructor
  · unfold bandInterpolation
    linarith [mul_pos ht.1 hp]
  · unfold bandInterpolation
    linarith [mul_lt_mul_of_pos_right ht.2 hp]

private theorem bandInterpolation_mem_unit {n : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (x : base.carrier) {t : F} (ht : t ∈ Ioo 0 1) :
    bandInterpolation s j x t ∈ Ioo 0 1 :=
  let h := bandInterpolation_mem s j x ht
  ⟨(bandLower_nonneg s j x.val).trans_lt h.1, h.2.trans_le (bandUpper_le_one s j x.val)⟩

private def bandHomeomorph {n k : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (e : base.carrier ≃ₜ unitCube F k) :
    (bandCell s j).carrier ≃ₜ unitCube F (k + 1) := by
  let inc : unitCube F (k + 1) → unitCube F k := fun y =>
    ⟨Fin.init y.val, fun i => y.property i.castSucc⟩
  let point : unitCube F (k + 1) → base.carrier := fun y => e.symm (inc y)
  let height : unitCube F (k + 1) → F := fun y =>
    bandInterpolation s j (point y) (y.val (Fin.last k))
  have height_mem (y : unitCube F (k + 1)) : height y ∈ Ioo 0 1 :=
    bandInterpolation_mem_unit s j _ (y.property (Fin.last k))
  have point_cont : Continuous point :=
    e.continuous_invFun.comp ((continuous_init.comp continuous_subtype_val).subtype_mk _)
  have height_cont : Continuous height :=
    ((continuous_bandLower s j).comp point_cont).add
      (((continuous_apply (Fin.last k)).comp continuous_subtype_val).mul
        (((continuous_bandUpper s j).comp point_cont).sub
          ((continuous_bandLower s j).comp point_cont)))
  have base_cont : Continuous (bandBase (s := s) (j := j)) :=
    (continuous_init.comp continuous_subtype_val).subtype_mk _
  let forward : (bandCell s j).carrier → unitCube F (k + 1) := fun z =>
    ⟨@Fin.snoc k (fun _ => F) (e (bandBase z)).val (bandFraction s j z.val), fun i =>
      Fin.lastCases (by simpa using bandFraction_mem z)
        (fun r => by simpa using (e (bandBase z)).property r) i⟩
  let backward : unitCube F (k + 1) → (bandCell s j).carrier := fun y =>
    ⟨@Fin.snoc n (fun _ => F) (point y).val (stretch (height y)), (band_mem_iff s j _).mpr (by
      rw [Fin.init_snoc, Fin.snoc_last, squash_stretch (height_mem y)]
      exact ⟨(point y).property, bandInterpolation_mem s j _ (y.property (Fin.last k))⟩)⟩
  refine ⟨⟨forward, backward, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    have hpoint : point (forward z) = bandBase z := by
      have hh : inc (forward z) = e (bandBase z) := by
        apply Subtype.ext
        change Fin.init (@Fin.snoc k (fun _ => F) (e (bandBase z)).val (bandFraction s j z.val)) = _
        exact Fin.init_snoc _ _
      exact (congrArg e.symm hh).trans (e.symm_apply_apply _)
    have hheight : height (forward z) = squash (z.val (Fin.last n)) := by
      change bandInterpolation s j (point (forward z)) _ = _
      rw [hpoint]
      simp only [forward, Fin.snoc_last, bandInterpolation, bandFraction, bandBase]
      have hne := (sub_pos.mpr (band_bounds_lt s j (bandBase z))).ne'
      change bandUpper s j (Fin.init z.val) - bandLower s j (Fin.init z.val) ≠ 0 at hne
      field_simp
      ring
    apply Subtype.ext
    change @Fin.snoc n (fun _ => F) (point (forward z)).val (stretch (height (forward z))) = z.val
    rw [hpoint, hheight, stretch_squash]
    exact Fin.snoc_init_self _
  · intro y
    have hbase : bandBase (backward y) = point y := by
      apply Subtype.ext
      change Fin.init (@Fin.snoc n (fun _ => F) (point y).val (stretch (height y))) = _
      exact Fin.init_snoc _ _
    have hpoint : e (point y) = inc y := e.apply_symm_apply _
    have ht : bandFraction s j (backward y).val = y.val (Fin.last k) := by
      unfold bandFraction
      simp only [backward, Fin.snoc_last, Fin.init_snoc, squash_stretch (height_mem y)]
      unfold height bandInterpolation
      have hne := (sub_pos.mpr (band_bounds_lt s j (point y))).ne'
      field_simp
      ring
    apply Subtype.ext
    change @Fin.snoc k (fun _ => F) (e (bandBase (backward y))).val (bandFraction s j (backward y).val) = y.val
    rw [hbase, hpoint, ht]
    exact Fin.snoc_init_self _
  · apply Continuous.subtype_mk
    refine continuous_snoc ((continuous_subtype_val.comp e.continuous_toFun).comp base_cont) ?_
    apply ((continuous_squash.comp ((continuous_apply (Fin.last n)).comp
      continuous_subtype_val)).sub ((continuous_bandLower s j).comp base_cont)).div
      (((continuous_bandUpper s j).comp base_cont).sub ((continuous_bandLower s j).comp base_cont))
    exact fun z => (sub_pos.mpr (band_bounds_lt s j (bandBase z))).ne'
  · exact (continuous_snoc (continuous_subtype_val.comp point_cont)
      (continuous_stretch_comp height_cont height_mem)).subtype_mk _

private theorem band_chart {n k : ℕ} {base : Cell F n} (s : Stack base)
    (j : Fin (s.count + 1)) (hs : ∀ i, Definable E (sectionCell s i).carrier)
    (e : base.carrier ≃ₜ unitCube F k) (he : DefinableMap E (fun x => (e x).val)) :
    HasDefinableHomeomorph E (bandCell s j).carrier (unitCube F (k + 1)) := by
  let e' := bandHomeomorph s j e
  have hb := definable_domain he
  let indices : Fin n → Fin (n + 1) ⊕ Fin (k + 1) := fun i => Sum.inl i.castSucc
  have hlo := scalar_bandLower s j hb hs indices
  have hup := scalar_bandUpper s j hb hs indices
  have hz := scalar_squash (scalar_coord (E := E) (Sum.inl (Fin.last n) : Fin (n + 1) ⊕ Fin (k + 1)))
  have hfrac := scalar_div (scalar_sub hz hlo) (scalar_sub hup hlo)
  have hf : DefinableMap E (fun x => (e' x).val) := by
    apply dCongr (dAnd (dPull (definable_band s j hb hs) Sum.inl)
      (dAnd (dPull he (Sum.map Fin.castSucc Fin.castSucc))
        ((scalar_coord (Sum.inr (Fin.last k))).ofPred_eq hfrac)))
    intro z
    change (∃ x : (bandCell s j).carrier, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = (e' x).val) ↔
      (z ∘ Sum.inl ∈ (bandCell s j).carrier ∧
        (∃ y : base.carrier, Fin.init (z ∘ Sum.inl) = y.val ∧
          Fin.init (z ∘ Sum.inr) = (e y).val) ∧
        z (Sum.inr (Fin.last k)) = bandFraction s j (z ∘ Sum.inl))
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨hx.symm ▸ x.property, ⟨bandBase x, congrArg Fin.init hx, ?_⟩, ?_⟩
      · rw [hy]
        change Fin.init (@Fin.snoc k (fun _ => F) (e (bandBase x)).val (bandFraction s j x.val)) = _
        exact Fin.init_snoc _ _
      · rw [hx, ← Function.comp_apply (f := z) (g := Sum.inr), hy]
        change @Fin.snoc k (fun _ => F) (e (bandBase x)).val (bandFraction s j x.val) (Fin.last k) = _
        exact Fin.snoc_last _ _
    · rintro ⟨hx, ⟨y, hy, heq⟩, hlast⟩
      refine ⟨⟨_, hx⟩, rfl, ?_⟩
      have hbase : bandBase (s := s) (j := j) ⟨z ∘ Sum.inl, hx⟩ = y := by
        apply Subtype.ext
        exact hy
      change z ∘ Sum.inr =
        @Fin.snoc k (fun _ => F) (e (bandBase (s := s) (j := j) ⟨z ∘ Sum.inl, hx⟩)).val
          (bandFraction s j (z ∘ Sum.inl))
      rw [hbase, ← heq, ← hlast]
      exact (Fin.snoc_init_self _).symm
  exact ⟨e', hf, definable_inverse_graph e'.toEquiv hf⟩

theorem cell_cube : cellCubeStatement.{u,v,w} := by
  intro F _ _ _ _ E n d hd
  rcases d with ⟨cells, levels⟩
  induction levels with
  | zero =>
    rintro ⟨c, hc⟩
    obtain rfl := Set.mem_singleton_iff.mp hc
    have h : (pointCell F).carrier = unitCube F 0 := by
      ext x
      exact iff_of_true trivial (fun i => Fin.elim0 i)
    let e := Homeomorph.setCongr h
    have he : DefinableMap E (fun x : (pointCell F).carrier => (e x).val) := by
      change DefinableMap E (fun x : (univ : Set (Fin 0 → F)) => x.val)
      exact definable_restrict_map (by
        letI := E.interpretation
        exact Set.definable_univ) (fun i => scalar_coord i)
    exact ⟨e, he, definable_inverse_graph e.toEquiv he⟩
  | @succ n cells levels stack ih =>
    change Specs.JointGeometry.GEO13_Cells.DefinableLevels E levels ∧ _ at hd
    obtain ⟨hb, hs⟩ := hd
    rintro ⟨c, ⟨b, i, rfl⟩⟩
    obtain ⟨e, he, _⟩ := ih hb b
    cases i with
    | inl i => exact section_chart (stack b) i (hs b i) e he
    | inr i => exact band_chart (stack b) i (hs b) e he

private def squashPower (k : ℕ) :
    (univ : Set (Fin k → F)) ≃ₜ unitCube F k where
  toFun x := ⟨fun i => squash (x.val i), fun _ => squash_mem _⟩
  invFun y := ⟨fun i => stretch (y.val i), mem_univ _⟩
  left_inv x := Subtype.ext (funext fun i => stretch_squash (x.val i))
  right_inv y := Subtype.ext (funext fun i => squash_stretch (y.property i))
  continuous_toFun := by
    have h (i : Fin k) : Continuous (fun x : (univ : Set (Fin k → F)) => squash (x.val i)) :=
      continuous_squash.comp ((continuous_apply i).comp continuous_subtype_val)
    exact (continuous_pi h).subtype_mk _
  continuous_invFun := by
    refine (continuous_pi (fun i : Fin k => ?_)).subtype_mk _
    change Continuous (fun y : unitCube F k => stretch (y.val i))
    apply continuous_stretch_comp ((continuous_apply i).comp continuous_subtype_val)
    exact fun y => y.property i

theorem cell_power : cellPowerStatement.{u,v,w} := by
  intro F _ _ _ _ E n d hd c
  obtain ⟨e, he, hei⟩ := cell_cube E d hd c
  let p := squashPower (F := F) c.val.dimension
  have hp : DefinableMap E (fun x => (p x).val) := by
    change DefinableMap E (fun x : (univ : Set (Fin c.val.dimension → F)) => fun i => squash (x.val i))
    have hu : Definable E (univ : Set (Fin c.val.dimension → F)) := by
      letI := E.interpretation
      exact Set.definable_univ
    exact definable_restrict_map hu (fun i => scalar_squash (scalar_coord i))
  have hpi := definable_inverse_graph p.toEquiv hp
  exact ⟨e.trans p.symm,
    definable_composition E he hpi (fun x => (e x).property),
    definable_composition E hp hei (fun y => (p y).property)⟩

theorem cell_paths : cellPathsStatement.{u,v,w} := by
  intro F _ _ _ _ E n d hd c
  obtain ⟨e, _, he⟩ := cell_power E d hd c
  refine ⟨⟨(e.symm ⟨fun _ => 0, mem_univ _⟩).val, (e.symm _).property⟩, ?_⟩
  intro x hx y hy
  let a := e ⟨x, hx⟩
  let b := e ⟨y, hy⟩
  let q : Set (Fin 1 → F) := {z | z 0 ∈ Icc 0 1}
  let line : (Fin 1 → F) → Fin c.val.dimension → F := fun z i =>
    (1 - z 0) * a.val i + z 0 * b.val i
  let γ : Icc (0 : F) 1 → Fin n → F := fun t =>
    (e.symm ⟨line (fun _ => t.val), mem_univ _⟩).val
  have hγ : Continuous γ := by
    have hl : Continuous (fun t : Icc (0 : F) 1 => line (fun _ => t.val)) := by
      apply continuous_pi
      intro i
      exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    exact continuous_subtype_val.comp (e.continuous_invFun.comp (hl.subtype_mk _))
  have hq : Definable E q :=
    dAnd (scalar_le (scalar_const 0) (scalar_coord 0)) (scalar_le (scalar_coord 0) (scalar_const 1))
  have hline : DefinableMap E (fun z : q => line z.val) :=
    definable_restrict_map hq (fun i =>
      scalar_add (scalar_mul (scalar_sub (scalar_const 1) (scalar_coord 0)) (scalar_const (a.val i)))
        (scalar_mul (scalar_coord 0) (scalar_const (b.val i))))
  have hm := definable_composition E hline he (fun _ => mem_univ _)
  refine ⟨γ, ⟨hγ, ?_⟩, (fun t => (e.symm _).property), ?_, ?_⟩
  · apply dCongr hm
    intro z
    change (∃ t : Icc (0 : F) 1, z (Sum.inl 0) = t.val ∧ z ∘ Sum.inr = γ t) ↔
      (∃ l : q, z ∘ Sum.inl = l.val ∧
        z ∘ Sum.inr = (e.symm ⟨line l.val, mem_univ _⟩).val)
    constructor
    · rintro ⟨t, ht, hz⟩
      exact ⟨⟨fun _ => t.val, t.property⟩, funext fun i => Fin.eq_zero i ▸ ht, hz⟩
    · rintro ⟨l, hl, hz⟩
      exact ⟨⟨l.val 0, l.property⟩, congrFun hl 0, hz⟩
  · have hh : (⟨line (fun _ => 0), mem_univ _⟩ : (univ : Set (Fin c.val.dimension → F))) = a :=
      Subtype.ext (funext fun i => by simp [line])
    change (e.symm ⟨line (fun _ => 0), mem_univ _⟩).val = x
    rw [hh]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · have hh : (⟨line (fun _ => 1), mem_univ _⟩ : (univ : Set (Fin c.val.dimension → F))) = b :=
      Subtype.ext (funext fun i => by simp [line])
    change (e.symm ⟨line (fun _ => 1), mem_univ _⟩).val = y
    rw [hh]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)

end

end DefinableCharts

end JointGeometry.GEO13
