import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Shear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Stack

namespace JointGeometry.GEO13

open Set Function Polynomial
open Specs.JointGeometry.GEO13_Stack

open private dCongr dPull from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private definable_cell_carrier from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
open private ScalarDefinable scalar_coord scalar_add scalar_sub definable_restrict_map continuous_snoc
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private scalar_polynomial_eval definable_substitute from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Shear
open private verticalFiber definableVerticalFiber formSnoc enumerationDomain entries
  definableEnumerationDomain entries_enumerate enumerate_finite definableEntry
  positionMark definablePositionMark positionMark_iff InPosition sameMembershipInPosition
  definableRestrictedSection compatible_cell_subset compatible_of_cell_subset
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}
private local instance stackFieldTopology : TopologicalSpace F := Preorder.topology F
private local instance stackFieldOrderTopology : OrderTopology F := ⟨rfl⟩

private theorem definable_closure_set {n : ℕ} {S : Set (Fin n → F)} (hS : Definable E S) :
    Definable E (closure S) := by
  let R : Set ((Fin 0 ⊕ Fin n) → F) := {z | z ∘ Sum.inr ∈ S}
  have hR : Definable E R := dPull (P := fun z => z ∈ S) hS Sum.inr
  let f : Fin 0 ⊕ Fin n → Fin n := Sum.elim Fin.elim0 id
  apply dCongr (dPull (definable_closure_family E hR) f)
  intro x
  change x ∘ f ∘ Sum.inr ∈ closure {y | Sum.elim (x ∘ f ∘ Sum.inl) y ∘ Sum.inr ∈ S}
    ↔ x ∈ closure S
  rfl

private theorem definable_frontier_set {n : ℕ} {S : Set (Fin n → F)} (hS : Definable E S) :
    Definable E (frontier S) := by
  rw [frontier_eq_closure_inter_closure]
  have hc := (definable_boolean E hS hS).2.2.1
  exact (definable_boolean E (definable_closure_set hS) (definable_closure_set hc)).1

theorem closed_markings : closedMarkingsStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n A hA marks hmarks hdef
  obtain ⟨d, hd, hc⟩ := cell_decomposition E ho n marks hmarks fun S hS => (hdef S hS).1
  -- Each selected cell is the difference of its closure and its closed relative frontier.
  let inside : Set (Cell F n) := {c ∈ d.1 | c.carrier ⊆ A}
  have hf : inside.Finite := (decompositionFinite d).subset fun _ hc => hc.1
  let cl := fun c : Cell F n => closure c.carrier
  let bd := fun c : Cell F n => closure c.carrier \ c.carrier
  have hcl (c : Cell F n) (hc : c ∈ inside) :
      Definable E (cl c) ∧ IsClosed (cl c) ∧ cl c ⊆ A :=
    ⟨definable_closure_set (definable_cell_carrier hd ⟨c, hc.1⟩),
      isClosed_closure, closure_minimal hc.2 hA⟩
  refine ⟨cl '' inside ∪ bd '' inside, (hf.image cl).union (hf.image bd), ?_, ?_⟩
  · rintro S (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact hcl c hc
    · exact ⟨(definable_boolean E (hcl c hc).1 (definable_cell_carrier hd ⟨c, hc.1⟩)).2.2.2,
        by simpa [coborder] using
          (cell_locally_closed d ⟨c, hc.1⟩).isOpen_coborder.isClosed_compl,
        sdiff_subset.trans (hcl c hc).2.2⟩
  · intro S hS
    let pieces := {c ∈ d.1 | c.carrier ⊆ S}
    have hpieces : pieces ⊆ inside := fun _ hc => ⟨hc.1, hc.2.trans (hdef S hS).2⟩
    refine ⟨(fun c : Cell F n => c.carrier) '' pieces, (hf.subset hpieces).image _, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨c, hcx, _⟩ := decompositionPartition d x
        exact mem_sUnion.mpr ⟨_, ⟨c.val, ⟨c.property, compatible_cell_subset hc hS c hcx hx⟩,
          rfl⟩, hcx⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
        exact hc.2 hx
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨Or.inl ⟨c, hpieces hc, rfl⟩, Or.inr ⟨c, hpieces hc, rfl⟩⟩

private theorem boundary_union_properties (ho : IsOMinimal E) {n : ℕ}
    {M : Set (Set (Fin (n + 1) → F))} (hM : M.Finite)
    (hS : ∀ S ∈ M, Definable E S ∧ IsClosed S) :
    let H := ⋃ S ∈ M, frontier S
    Definable E H ∧ IsClosed H ∧ intrinsicDimension E H < (↑(n + 1) : WithBot ℕ) := by
  classical
  have : Finite M := hM.to_subtype
  refine ⟨?_, hM.isClosed_biUnion (fun _ _ => isClosed_frontier), ?_⟩
  · simpa only [iUnion_subtype] using
      (definable_finite_boolean E (fun S : M => frontier S.val)
        (fun S => definable_frontier_set (hS _ S.property).1)).2
  · rw [← sUnion_image]
    have hdim := intrinsic_dimension_finite_union E ho (frontier '' M) (hM.image frontier)
    rw [show intrinsicDimension E (⋃₀ (frontier '' M)) = _ from hdim (by
      rintro _ ⟨S, hSM, rfl⟩
      exact definable_frontier_set (hS S hSM).1)]
    · refine lt_of_le_of_lt (b := (n : WithBot ℕ)) (csSup_le' ?_)
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
      rintro _ ⟨_, ⟨S, hSM, rfl⟩, rfl⟩
      have hd := definable_frontier_set (hS S hSM).1
      have hlt : intrinsicDimension E (frontier S) < (↑(n + 1) : WithBot ℕ) := by
        apply lt_of_le_of_ne (intrinsic_dimension_le_ambient E ho _)
        rw [ne_eq, intrinsic_dimension_full_iff_interior E ho hd, interior_frontier (hS S hSM).2]
        exact not_nonempty_empty
      change intrinsicDimension E (frontier S) ≤ (n : WithBot ℕ)
      generalize intrinsicDimension E (frontier S) = k at hlt ⊢
      cases k using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe k =>
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hlt))

private theorem definable_image_shear {n : ℕ}
    {p : Fin n → Polynomial F} {h : (Fin (n + 1) → F) ≃ₜ (Fin (n + 1) → F)}
    (hh : ∀ x t, h.symm (Fin.snoc x t) = Fin.snoc (fun i => x i + (p i).eval t) t)
    {S : Set (Fin (n + 1) → F)} (hS : Definable E S) : Definable E (h '' S) := by
  rw [← h.preimage_symm]
  apply definable_substitute hS
  intro i
  have he (z : Fin (n + 1) → F) := hh (Fin.init z) (z (Fin.last n))
  simp only [Fin.snoc_init_self] at he
  refine Fin.lastCases ?_ (fun j => ?_) i
  · convert scalar_coord (E := E) (Fin.last n) using 1
    funext z
    simp [he z]
  · convert scalar_add (scalar_coord (E := E) j.castSucc)
        (scalar_polynomial_eval (p j) (scalar_coord (Fin.last n))) using 1
    funext z
    simp [he z, Fin.init]

private theorem definable_shear_graph {n : ℕ}
    {p : Fin n → Polynomial F} {h : (Fin (n + 1) → F) ≃ₜ (Fin (n + 1) → F)}
    (hh : ∀ x t, h (Fin.snoc x t) = Fin.snoc (fun i => x i - (p i).eval t) t)
    {S : Set (Fin (n + 1) → F)} (hS : Definable E S) :
    DefinableMap E (fun x : S => h x.val) := by
  apply definable_restrict_map hS
  intro i
  have he (z : Fin (n + 1) → F) := hh (Fin.init z) (z (Fin.last n))
  simp only [Fin.snoc_init_self] at he
  refine Fin.lastCases ?_ (fun j => ?_) i
  · convert scalar_coord (E := E) (Fin.last n) using 1
    funext z
    simp [he z]
  · convert scalar_sub (scalar_coord (E := E) j.castSucc)
        (scalar_polynomial_eval (p j) (scalar_coord (Fin.last n))) using 1
    funext z
    simp [he z, Fin.init]

private theorem base_projection (ho : IsOMinimal E) {n : ℕ}
    {S : Set (Fin (n + 1) → F)} (hS : Definable E S) (hc : IsClosed S)
    (hb : ∃ B : F, ∀ z ∈ S, ∀ i, |z i| ≤ B) :
    Definable E (Fin.init '' S) ∧ IsClosed (Fin.init '' S) ∧
      (∃ B : F, ∀ x ∈ Fin.init '' S, ∀ i, |x i| ≤ B) := by
  let R : Set ((Fin n ⊕ Fin 1) → F) := {z | Fin.snoc (z ∘ Sum.inl) (z (Sum.inr 0)) ∈ S}
  have hR : Definable E R := formSnoc hS Sum.inl (Sum.inr 0)
  have hcR : IsClosed R := hc.preimage (continuous_snoc
    (continuous_pi fun i => continuous_apply (Sum.inl i)) (continuous_apply (Sum.inr 0)))
  obtain ⟨B, hB⟩ := hb
  have hproj : Fin.init '' S = {x | ∃ y : Fin 1 → F, Sum.elim x y ∈ R} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun _ => z (Fin.last n), by simpa [R] using hz⟩
    · rintro ⟨y, hy⟩
      exact ⟨Fin.snoc x (y 0), by simpa [R] using hy, Fin.init_snoc _ _⟩
  refine ⟨hproj ▸ (definable_projection E hR).1, ?_, ⟨B, ?_⟩⟩
  · rw [hproj]
    apply closed_projection E ho hR hcR
    refine ⟨B, fun z hz i => ?_⟩
    simpa [Fin.eq_zero i] using hB _ hz (Fin.last n)
  · rintro _ ⟨z, hz, rfl⟩ i
    exact hB z hz i.castSucc

private theorem fiber_extremes (ho : IsOMinimal E) {n : ℕ}
    {S : Set (Fin (n + 1) → F)} (hS : Definable E S) (hc : IsClosed S)
    (hb : ∃ B : F, ∀ z ∈ S, ∀ i, |z i| ≤ B) (x : Fin n → F)
    (hx : (verticalFiber S x).Nonempty) :
    ∃ a b : F, IsLeast (verticalFiber S x) a ∧ IsGreatest (verticalFiber S x) b ∧
      Fin.snoc x a ∈ frontier S ∧ Fin.snoc x b ∈ frontier S := by
  have hf : Continuous (fun t : F => @Fin.snoc n (fun _ => F) x t) :=
    continuous_snoc (f := fun _ : F => x) (g := id) continuous_const continuous_id
  have hclosed : IsClosed (verticalFiber S x) := hc.preimage hf
  obtain ⟨B, hB⟩ := hb
  have hbound (t : F) (ht : t ∈ verticalFiber S x) : |t| ≤ B := by
    simpa using hB _ ht (Fin.last n)
  obtain ⟨a, ha⟩ := exists_isGLB_of_definable E ho (definableVerticalFiber hS x) hx
    ⟨-B, fun t ht => (abs_le.mp (hbound t ht)).1⟩
  obtain ⟨b, hb⟩ := exists_isLUB_of_definable E ho (definableVerticalFiber hS x) hx
    ⟨B, fun t ht => (abs_le.mp (hbound t ht)).2⟩
  have hamin : IsLeast (verticalFiber S x) a := ⟨hclosed.isGLB_mem ha hx, ha.1⟩
  have hbmax : IsGreatest (verticalFiber S x) b := ⟨hclosed.isLUB_mem hb hx, hb.1⟩
  refine ⟨a, b, hamin, hbmax, hf.frontier_preimage_subset S ?_,
    hf.frontier_preimage_subset S ?_⟩
  · change a ∈ frontier (verticalFiber S x)
    refine ⟨subset_closure hamin.1, fun hi => ?_⟩
    have hai := interior_mono (t := Ici a) hamin.2 hi
    simp at hai
  · change b ∈ frontier (verticalFiber S x)
    refine ⟨subset_closure hbmax.1, fun hi => ?_⟩
    have hbi := interior_mono (t := Iic b) hbmax.2 hi
    simp at hbi


private theorem exact_stacks (ho : IsOMinimal E) {n : ℕ}
    {M : Set (Set (Fin (n + 1) → F))} (hM : M.Finite)
    (hdef : ∀ S ∈ M, Definable E S)
    {H : Set (Fin (n + 1) → F)} (hH : Definable E H)
    (hfinite : ∀ x, (verticalFiber H x).Finite)
    (hfront : ∀ S ∈ M, ∀ x, frontier (verticalFiber S x) ⊆ verticalFiber H x)
    {base : Set (Fin n → F)} (hbase : Definable E base) :
    ∃ (d : CylindricalDecomposition F n) (s : ∀ c : d.1, Stack c.val),
      Compatible d {base} ∧
      (∀ (c : d.1) (x : c.val.carrier), range (fun i => (s c).cut i x) = verticalFiber H x.val) ∧
      let lifted : CylindricalDecomposition F (n + 1) := ⟨liftCells d.1 s, .succ d.2 s⟩
      IsDefinableDecomposition E lifted ∧ Compatible lifted M := by
  classical
  have : Finite M := hM.to_subtype
  obtain ⟨N, hN⟩ := uniform_finiteness E ho n H hH hfinite
  -- Mark the fiber counts and the membership patterns of every section and band.
  let CutIndex := Σ k : Fin (N + 1), Fin k.val
  let PatternIndex := M × (Σ k : Fin (N + 1), Fin k.val ⊕ Fin (k.val + 1))
  let pattern : PatternIndex → Set (Fin n → F) := fun ⟨S, _, j⟩ => positionMark H S.val j
  let counts := range (fun k : Fin (N + 1) => enumerationDomain H k.val)
  let marks := insert base (counts ∪ range pattern)
  have hm : marks.Finite := ((finite_range _).union (finite_range _)).insert _
  have hdm : ∀ S ∈ marks, Definable E S := by
    rintro S (rfl | ⟨k, rfl⟩ | ⟨⟨T, k, j⟩, rfl⟩)
    · exact hbase
    · exact definableEnumerationDomain hH k
    · exact definablePositionMark hH (hdef T T.property) j
  let e : CutIndex ≃ Fin (Fintype.card CutIndex) := Fintype.equivFin CutIndex
  let domains (i : Fin (Fintype.card CutIndex)) := enumerationDomain H (e.symm i).1.val
  let cuts (i : Fin (Fintype.card CutIndex)) (x : domains i) := entries x (e.symm i).2
  obtain ⟨d, hd, hcompat, hcontinuous⟩ :=
    piecewise_continuity E ho n marks hm hdm _ domains cuts
      (fun i => definableEnumerationDomain hH _) (fun i => definableEntry hH _)
  have hcount (c : d.1) : ∃ k : Fin (N + 1), c.val.carrier ⊆ enumerationDomain H k.val := by
    obtain ⟨x, hx⟩ := decompositionCellNonempty d c
    let k : Fin (N + 1) := ⟨(verticalFiber H x).ncard, Nat.lt_succ_of_le (hN x)⟩
    exact ⟨k, compatible_cell_subset hcompat (Or.inl (Or.inr (Or.inl ⟨k, rfl⟩))) c hx
      (enumerate_finite x (hfinite x))⟩
  choose k hk using hcount
  let rankPoint (c : d.1) (x : c.val.carrier) : enumerationDomain H (k c).val :=
    ⟨x.val, hk c x.property⟩
  have hcuts (c : d.1) (j : Fin (k c).val) :
      ContinuousOn (fun x : enumerationDomain H (k c).val => entries x j)
        (Subtype.val ⁻¹' c.val.carrier) := by
    let q : CutIndex := ⟨k c, j⟩
    let continuousEntry (p : CutIndex) : Prop :=
      ContinuousOn (fun x : enumerationDomain H p.1.val => entries x p.2)
        (Subtype.val ⁻¹' c.val.carrier)
    exact Eq.mp (congrArg continuousEntry (e.symm_apply_apply q))
      (show continuousEntry (e.symm (e q)) from hcontinuous (e q) c.val c.property)
  let stack (c : d.1) : Stack c.val :=
    { count := (k c).val
      cut := fun i x => entries (rankPoint c x) i
      continuous_cut := fun i => (hcuts c i).comp_continuous
        (continuous_subtype_val.subtype_mk _) fun x => x.property
      strictMono_cut := fun x => (entries_enumerate (rankPoint c x)).1 }
  refine ⟨d, stack, ?_, fun c x => (entries_enumerate (rankPoint c x)).2,
    ⟨hd, ?_⟩, compatible_of_cell_subset ?_⟩
  · intro S hS
    exact hcompat S (Or.inl (Or.inl (mem_singleton_iff.mp hS)))
  · intro c i
    exact definableRestrictedSection hH (definable_cell_carrier hd c)
      (stack c) (hk c) (fun _ _ => rfl) i
  · intro S hS cell z hz hzS
    obtain ⟨c, j, hc⟩ := cell.property
    have pos (y : Fin (n + 1) → F) :
        y ∈ cell.val.carrier ↔ ∃ hy : Fin.init y ∈ c.val.carrier,
          InPosition (entries (rankPoint c ⟨Fin.init y, hy⟩)) j (y (Fin.last n)) := by
      rw [hc]
      cases j <;> rfl
    obtain ⟨hzbase, hzpos⟩ := (pos z).mp hz
    have hpmark : positionMark H S j ∈ marks :=
      Or.inr (Or.inr ⟨(⟨⟨S, hS⟩, k c, j⟩ : PatternIndex), rfl⟩)
    have hzmark := (positionMark_iff (rankPoint c ⟨_, hzbase⟩) j).mpr
      ⟨z (Fin.last n), hzpos, by simpa [verticalFiber, rankPoint, Fin.snoc_init_self] using hzS⟩
    have hpattern := compatible_cell_subset hcompat (Or.inl hpmark) c hzbase hzmark
    intro y hy
    obtain ⟨hybase, hypos⟩ := (pos y).mp hy
    let x := rankPoint c ⟨Fin.init y, hybase⟩
    obtain ⟨t, ht, htS⟩ := (positionMark_iff x j).mp (hpattern hybase)
    have hcut := (hfront S hS x.val).trans (entries_enumerate x).2.symm.subset
    have hyS := sameMembershipInPosition (definableVerticalFiber (hdef S hS) x.val)
      ho hcut hypos ht htS
    simpa [verticalFiber, x, rankPoint, Fin.snoc_init_self] using hyS

theorem compatible_boundary_stacks : compatibleBoundaryStacksStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n A hdA hcA hbA marks hm hdm
  obtain ⟨closedMarks, hcm, hcdef, hpieces⟩ := closed_markings E ho A hcA marks hm hdm
  let M := insert A closedMarks
  let H := ⋃ S ∈ M, frontier S
  have hM : M.Finite := hcm.insert A
  have hprop : ∀ S ∈ M, Definable E S ∧ IsClosed S ∧ S ⊆ A := by
    rintro S (rfl | hS)
    · exact ⟨hdA, hcA, subset_rfl⟩
    · exact hcdef S hS
  obtain ⟨hdH, hcH, hdim⟩ := boundary_union_properties ho hM
    (fun S hS => ⟨(hprop S hS).1, (hprop S hS).2.1⟩)
  have hHA : H ⊆ A := by
    intro z hz
    obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.mp hz
    exact (hprop S hS).2.2 ((hprop S hS).2.1.frontier_subset hzS)
  obtain ⟨p, h, hdeg, hh, hhi, hfin⟩ := polynomial_shear_finite_fibers E ho H hdH hdim
  let A' := h '' A
  let H' := h '' H
  let base := Fin.init '' A'
  have hdef_img {S : Set (Fin (n + 1) → F)} (hS : Definable E S) :
      Definable E (h '' S) := definable_image_shear hhi hS
  have hA' : Definable E A' := hdef_img hdA
  have hcA' : IsClosed A' := h.isClosedMap A hcA
  have hbA' : ∃ B : F, ∀ z ∈ A', ∀ i, |z i| ≤ B := by
    obtain ⟨_, hb⟩ := closed_bounded_image E ho hdA hcA hbA
      (definable_shear_graph hh hdA) (h.continuous.comp continuous_subtype_val)
    exact hb.imp fun B hB z ⟨a, ha, he⟩ i => hB z ⟨⟨a, ha⟩, he⟩ i
  have hbH' : ∃ B : F, ∀ z ∈ H', ∀ i, |z i| ≤ B :=
    hbA'.imp fun B hB z hz => hB z (image_mono hHA hz)
  obtain ⟨hdbase, hcbase, hbbase⟩ := base_projection ho hA' hcA' hbA'
  have hfrontH (S : Set (Fin (n + 1) → F)) (hS : S ∈ M) : frontier (h '' S) ⊆ H' := by
    rw [← h.image_frontier]
    exact image_mono (subset_iUnion₂_of_subset S hS subset_rfl)
  -- The least and greatest points of a nonempty fiber lie on the ambient frontier.
  have hends (z : Fin (n + 1) → F) (hz : z ∈ A') :
      ∃ a b : F, Fin.snoc (Fin.init z) a ∈ frontier A' ∧
        Fin.snoc (Fin.init z) b ∈ frontier A' ∧ a ≤ z (Fin.last n) ∧ z (Fin.last n) ≤ b := by
    have hlast : z (Fin.last n) ∈ verticalFiber A' (Fin.init z) := by
      simpa [verticalFiber, Fin.snoc_init_self] using hz
    obtain ⟨a, b, ha, hb, haf, hbf⟩ :=
      fiber_extremes ho hA' hcA' hbA' (Fin.init z) ⟨_, hlast⟩
    exact ⟨a, b, haf, hbf, ha.2 hlast, hb.2 hlast⟩
  have hproj : base = Fin.init '' frontier A' := by
    apply Subset.antisymm _ (image_mono hcA'.frontier_subset)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, _, ha, _, _, _⟩ := hends z hz
    exact ⟨Fin.snoc (Fin.init z) a, ha, Fin.init_snoc _ _⟩
  let M' := (fun S => h '' S) '' M
  obtain ⟨d, s, hcompatBase, henumerate, hdlift, hcompat⟩ :=
    exact_stacks ho (M := M') (hM.image _) (by
      rintro _ ⟨S, hS, rfl⟩
      exact hdef_img (hprop S hS).1) (hdef_img hdH) hfin (by
      rintro _ ⟨S, hS, rfl⟩ x t ht
      have hf : Continuous (fun t : F => @Fin.snoc n (fun _ => F) x t) :=
        continuous_snoc (f := fun _ : F => x) (g := id) continuous_const continuous_id
      exact hfrontH S hS (hf.frontier_preimage_subset _ ht)) hdbase
  let lifted : CylindricalDecomposition F (n + 1) := ⟨liftCells d.1 s, .succ d.2 s⟩
  have hAmark : A' ∈ M' := ⟨A, mem_insert A _, rfl⟩
  have hall : Compatible lifted ((fun S => h '' S) '' insert A (closedMarks ∪ marks)) := by
    apply compatible_of_cell_subset
    rintro _ ⟨S, hS, rfl⟩ c z hz hzS
    rcases hS with rfl | hS | hS
    · exact compatible_cell_subset hcompat hAmark c hz hzS
    · exact compatible_cell_subset hcompat ⟨S, Or.inr hS, rfl⟩ c hz hzS
    · obtain ⟨pieces, _, heq, hpc⟩ := hpieces S hS
      obtain ⟨y, hy, rfl⟩ := hzS
      obtain ⟨C, hC, hyC⟩ := mem_sUnion.mp (heq ▸ hy)
      obtain ⟨hCcl, hCbd⟩ := hpc C hC
      have hin : c.val.carrier ⊆ h '' closure C := compatible_cell_subset hcompat
        ⟨closure C, Or.inr hCcl, rfl⟩ c hz ⟨y, subset_closure hyC, rfl⟩
      intro w hw
      obtain ⟨v, hv, rfl⟩ := hin hw
      have hvC : v ∈ C := by
        by_contra hn
        have hbd := compatible_cell_subset hcompat
          ⟨closure C \ C, Or.inr hCbd, rfl⟩ c hw ⟨v, ⟨hv, hn⟩, rfl⟩ hz
        obtain ⟨y', hy', hy'e⟩ := hbd
        exact hy'.2 ((h.injective hy'e).symm ▸ hyC)
      exact ⟨v, heq.symm ▸ mem_sUnion.mpr ⟨C, hC, hvC⟩, rfl⟩
  refine ⟨closedMarks, hcm, hcdef, hdH, hcH, hHA, hdim, p, h, hdeg, hh, hhi, ?_,
    h.isClosedMap H hcH, hbH', hfin, hcA', hbA', hdbase, hcbase, hbbase, hproj, ?_,
    d, s, hcompatBase, ?_, hdlift, hall, ?_⟩
  · exact definable_shear_graph hh (by let _ := E.interpretation; exact Set.definable_univ)
  · intro z hz
    obtain ⟨a, b, ha, hb, hal, hbl⟩ := hends z hz
    exact ⟨a, b, hfrontH A (mem_insert A _) ha, hfrontH A (mem_insert A _) hb, hal, hbl⟩
  · intro c x t
    change t ∈ verticalFiber H' x.val ↔ _
    rw [← henumerate c x]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  · intro c e hc ⟨z, hz, hzcl⟩
    exact compatible_cell_subset hcompat hAmark e hz (closure_minimal hc hcA' hzcl)

end JointGeometry.GEO13
