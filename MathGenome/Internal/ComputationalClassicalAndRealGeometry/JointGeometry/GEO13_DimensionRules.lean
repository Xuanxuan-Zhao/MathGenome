import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Dimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Injection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_DimensionRules

namespace JointGeometry.GEO13

open Set
open Specs.JointGeometry.GEO13_DimensionRules

open private dPull from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private scalar_coord scalar_const definable_restrict_map definable_inverse_graph
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private compatible_cell_subset definable_cell_carrier definable_chart_preimage one_marked
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
open private definable_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Injection

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

private local instance dimensionRulesOrderTopology : TopologicalSpace F := Preorder.topology F
private local instance dimensionRulesExpansionStructure : E.language.Structure F := E.interpretation

private abbrev Power (F : Type u) (n : ℕ) := ↥(univ : Set (Fin n → F))

private theorem admits_le_ambient (ho : IsOMinimal E) {n k : ℕ}
    {X : Set (Fin n → F)} (h : AdmitsDefinableInjection E X k) : k ≤ n := by
  obtain ⟨f, hf, hinj, _⟩ := h
  exact le_of_not_gt fun hk => no_injection_lower_dimension E ho hk f hf hinj

private theorem dimension_le_of_admits {n : ℕ} {X : Set (Fin n → F)} {a : WithBot ℕ}
    (h : ∀ k, AdmitsDefinableInjection E X k → (k : WithBot ℕ) ≤ a) :
    intrinsicDimension E X ≤ a := by
  apply csSup_le'
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

theorem intrinsic_dimension_le_ambient : intrinsicDimensionLeAmbientStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X
  exact dimension_le_of_admits fun k hk => WithBot.coe_le_coe.mpr (admits_le_ambient ho hk)

private theorem le_dimension_of_admits (ho : IsOMinimal E) {n k : ℕ}
    {X : Set (Fin n → F)} (h : AdmitsDefinableInjection E X k) :
    (k : WithBot ℕ) ≤ intrinsicDimension E X := by
  refine le_csSup ?_ (mem_image_of_mem _ h)
  refine ⟨(n : WithBot ℕ), ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact WithBot.coe_le_coe.mpr (admits_le_ambient ho hj)

theorem intrinsic_dimension_mono (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    {n : ℕ} {X Y : Set (Fin n → F)} (hXY : X ⊆ Y) :
    intrinsicDimension E X ≤ intrinsicDimension E Y := by
  apply dimension_le_of_admits
  rintro k ⟨f, hf, hinj, hr⟩
  exact le_dimension_of_admits ho (show AdmitsDefinableInjection E Y k from
    ⟨f, hf, hinj, fun x => hXY (hr x)⟩)

private theorem admits_zero {n : ℕ} {X : Set (Fin n → F)} (hX : X.Nonempty) :
    AdmitsDefinableInjection E X 0 := by
  obtain ⟨a, ha⟩ := hX
  let : Subsingleton (Power F 0) :=
    ⟨fun x y => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  exact ⟨fun _ => a, definable_restrict_map Set.definable_univ (fun i => scalar_const (a i)),
    fun _ _ _ => Subsingleton.elim _ _, fun _ => ha⟩

theorem intrinsic_dimension_attained : intrinsicDimensionAttainedStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X hX
  have hbound : BddAbove {k | AdmitsDefinableInjection E X k} :=
    ⟨n, fun _ hk => admits_le_ambient ho hk⟩
  obtain ⟨k, hk⟩ := hbound.exists_isGreatest_of_nonempty ⟨0, admits_zero hX⟩
  exact ⟨k, hk, intrinsicDimension_eq_of_isGreatest E X hk⟩

private theorem admits_of_definable_injection {n m k : ℕ}
    {X : Set (Fin n → F)} {Y : Set (Fin m → F)} {g : X → Fin m → F}
    (hg : DefinableMap E g) (hi : Function.Injective g) (hr : ∀ x, g x ∈ Y)
    (h : AdmitsDefinableInjection E X k) : AdmitsDefinableInjection E Y k := by
  obtain ⟨f, hf, hfi, hfr⟩ := h
  refine ⟨fun x => g ⟨f x, hfr x⟩, definable_composition E hf hg hfr, ?_, fun x => hr _⟩
  intro x y hxy
  exact hfi (congrArg Subtype.val (hi hxy))

private theorem admits_equiv_iff {n m k : ℕ}
    {X : Set (Fin n → F)} {Y : Set (Fin m → F)} (e : X ≃ Y)
    (he : DefinableMap E (fun x => (e x).val)) :
    AdmitsDefinableInjection E X k ↔ AdmitsDefinableInjection E Y k := by
  constructor
  · exact admits_of_definable_injection he (fun _ _ h => e.injective (Subtype.ext h))
      (fun x => (e x).property)
  · exact admits_of_definable_injection (definable_inverse_graph e he)
      (fun _ _ h => e.symm.injective (Subtype.ext h)) (fun x => (e.symm x).property)

theorem intrinsic_dimension_bijection : intrinsicDimensionBijectionStatement.{u,v,w} := by
  intro F _ _ _ _ E n m X Y e he
  have h : {k | AdmitsDefinableInjection E X k} = {k | AdmitsDefinableInjection E Y k} :=
    Set.ext fun _ => admits_equiv_iff e he
  unfold Specs.JointGeometry.GEO13_Dimension.intrinsicDimension
  rw [h]

private theorem admits_power (E : Expansion.{u,v,w} F) (n : ℕ) :
    AdmitsDefinableInjection E (univ : Set (Fin n → F)) n :=
  ⟨Subtype.val, definable_restrict_map Set.definable_univ scalar_coord,
    Subtype.val_injective, fun _ => mem_univ _⟩

theorem intrinsic_dimension_cell : intrinsicDimensionCellStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n D hD c
  obtain ⟨e, he, _⟩ := cell_power E D hD c
  rw [intrinsic_dimension_bijection E e.toEquiv he]
  exact le_antisymm (intrinsic_dimension_le_ambient E ho _)
    (le_dimension_of_admits ho (admits_power E c.val.dimension))

private theorem admits_union_member (ho : IsOMinimal E) {n k : ℕ}
    {S : Set (Set (Fin n → F))} (hS : S.Finite) (hdef : ∀ X ∈ S, Definable E X)
    (h : AdmitsDefinableInjection E (⋃₀ S) k) :
    ∃ X ∈ S, AdmitsDefinableInjection E X k := by
  obtain ⟨f, hf, hi, hr⟩ := h
  let : Finite S := hS.to_subtype
  let pre (X : S) : Set (Fin k → F) := {z | ∃ x : Power F k, z = x.val ∧ f x ∈ X.val}
  obtain ⟨D, hD, hc⟩ := cell_decomposition E ho k (range pre) (finite_range _)
    (by rintro _ ⟨X, rfl⟩; exact definable_chart_preimage hf (hdef X X.property))
  obtain ⟨z, hz, c, hdim, hzc⟩ := (full_cells_dense D).inter_open_nonempty
    univ isOpen_univ ⟨fun _ => 0, mem_univ _⟩
  let x : Power F k := ⟨z, hz⟩
  obtain ⟨X, hXS, hfx⟩ := mem_sUnion.mp (hr x)
  have hsub : c.val.carrier ⊆ pre ⟨X, hXS⟩ :=
    compatible_cell_subset hc (mem_range_self ⟨X, hXS⟩) c hzc ⟨x, rfl, hfx⟩
  let incl (y : c.val.carrier) : Power F k := ⟨y.val, mem_univ _⟩
  have hincl : DefinableMap E (fun y => (incl y).val) :=
    definable_restrict_map (definable_cell_carrier hD c) scalar_coord
  have hhit (y : c.val.carrier) : f (incl y) ∈ X := by
    obtain ⟨a, ha, hfa⟩ := hsub y.property
    have heq : incl y = a := Subtype.ext ha
    rwa [heq]
  have hcell : AdmitsDefinableInjection E c.val.carrier c.val.dimension := by
    obtain ⟨e, _, he⟩ := cell_power E D hD c
    exact ⟨fun y => (e.symm y).val, he, Subtype.val_injective.comp e.symm.injective,
      fun y => (e.symm y).property⟩
  have hinclinj : Function.Injective incl := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Power F k => z.val) h)
  exact ⟨X, hXS, admits_of_definable_injection
    (definable_composition E hincl hf (fun y => (incl y).property))
    (hi.comp hinclinj) hhit (Eq.mp (congrArg (AdmitsDefinableInjection E c.val.carrier) hdim) hcell)⟩

theorem intrinsic_dimension_finite_union : intrinsicDimensionFiniteUnionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n S hS hdef
  have hbound := (hS.image (intrinsicDimension E)).bddAbove
  apply le_antisymm
  · apply dimension_le_of_admits
    intro k hk
    obtain ⟨X, hXS, hX⟩ := admits_union_member ho hS hdef hk
    exact (le_dimension_of_admits ho hX).trans (le_csSup hbound ⟨X, hXS, rfl⟩)
  · apply csSup_le'
    rintro _ ⟨X, hXS, rfl⟩
    exact intrinsic_dimension_mono E ho (subset_sUnion_of_mem hXS)

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem union_cells_eq {n : ℕ} {X : Set (Fin n → F)}
    {D : CylindricalDecomposition F n} (hc : Compatible D {X}) :
    ⋃₀ ((fun c : Cell F n => c.carrier) '' {c ∈ D.1 | c.carrier ⊆ X}) = X := by
  obtain ⟨S, hS, heq⟩ := hc X (mem_singleton X)
  ext x
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
    exact hc.2 hx
  · intro hx
    obtain ⟨c, hc, hxc⟩ := heq ▸ hx
    exact ⟨_, ⟨c, ⟨hS hc, fun y hy => heq.symm ▸ (show ∃ c ∈ S, y ∈ c.carrier from
      ⟨c, hc, hy⟩)⟩, rfl⟩, hxc⟩

theorem intrinsic_dimension_decomposition : intrinsicDimensionDecompositionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X D hD hc
  let C : Set (Cell F n) := {c ∈ D.1 | c.carrier ⊆ X}
  have hC : C.Finite := (decompositionFinite D).subset fun _ hc => hc.1
  have hdef : ∀ Y ∈ (fun c : Cell F n => c.carrier) '' C, Definable E Y := by
    rintro _ ⟨c, hc, rfl⟩
    exact definable_cell_carrier hD ⟨c, hc.1⟩
  calc
    intrinsicDimension E X =
        intrinsicDimension E (⋃₀ ((fun c : Cell F n => c.carrier) '' C)) :=
      congrArg (intrinsicDimension E) (union_cells_eq hc).symm
    _ = sSup (intrinsicDimension E '' ((fun c : Cell F n => c.carrier) '' C)) :=
      intrinsic_dimension_finite_union E ho _ (hC.image _) hdef
    _ = _ := by
      rw [Set.image_image]
      congr 1
      ext a
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hc, (intrinsic_dimension_cell E ho D hD ⟨c, hc.1⟩).symm⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c, hc, intrinsic_dimension_cell E ho D hD ⟨c, hc.1⟩⟩

theorem intrinsic_dimension_full_iff_interior : intrinsicDimensionFullIffInteriorStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X hdef
  constructor
  · intro hd
    have hne : X.Nonempty := by
      by_contra hn
      change intrinsicDimension E X = _ at hd
      rw [Set.not_nonempty_iff_eq_empty.mp hn, intrinsicDimension_empty] at hd
      exact WithBot.bot_ne_coe hd
    obtain ⟨k, hk, heq⟩ := intrinsic_dimension_attained E ho hne
    have hkn : k = n := WithBot.coe_injective (heq.symm.trans hd)
    subst k
    obtain ⟨f, hf, hi, hr⟩ := hk.1
    have h := injection_interior E ho Set.definable_univ hf hi
      (by simpa only [interior_univ] using
        (show (univ : Set (Fin n → F)).Nonempty from ⟨fun _ => 0, mem_univ _⟩))
    exact h.mono (interior_mono (range_subset_iff.mpr hr))
  · intro hi
    obtain ⟨D, hD, hc⟩ := one_marked (cell_decomposition E ho n) hdef
    obtain ⟨x, hx, c, hcn, hxc⟩ := (full_cells_dense D).inter_open_nonempty
      (interior X) isOpen_interior hi
    have hs := compatible_cell_subset hc (mem_singleton X) c hxc (interior_subset hx)
    apply le_antisymm (intrinsic_dimension_le_ambient E ho X)
    calc
      (n : WithBot ℕ) = (c.val.dimension : WithBot ℕ) := congrArg _ hcn.symm
      _ = intrinsicDimension E c.val.carrier := (intrinsic_dimension_cell E ho D hD c).symm
      _ ≤ intrinsicDimension E X := intrinsic_dimension_mono E ho hs

private theorem no_positive_admits_of_finite {n k : ℕ} {X : Set (Fin n → F)}
    (hX : X.Finite) (hk : 0 < k) (h : AdmitsDefinableInjection E X k) : False := by
  obtain ⟨f, _, hi, hr⟩ := h
  let : Finite X := hX.to_subtype
  let j (t : F) : X := ⟨f ⟨fun _ => t, mem_univ _⟩, hr _⟩
  have hinj : Function.Injective j := by
    intro t s hts
    exact congrFun (congrArg Subtype.val (hi (congrArg Subtype.val hts))) ⟨0, hk⟩
  have : Finite F := Finite.of_injective j hinj
  exact _root_.not_finite F

theorem intrinsic_dimension_zero_iff : intrinsicDimensionZeroIffStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X hdef
  constructor
  · intro hdim
    have hne : X.Nonempty := by
      by_contra hn
      change intrinsicDimension E X = _ at hdim
      rw [Set.not_nonempty_iff_eq_empty.mp hn, intrinsicDimension_empty] at hdim
      exact WithBot.bot_ne_coe hdim
    obtain ⟨D, hD, hc⟩ := one_marked (cell_decomposition E ho n) hdef
    refine ⟨?_, hne⟩
    rw [← union_cells_eq hc]
    apply ((decompositionFinite D).subset
      (show {c ∈ D.1 | c.carrier ⊆ X} ⊆ D.1 from fun _ hc => hc.1)).image
      (fun c : Cell F n => c.carrier) |>.sUnion
    rintro _ ⟨c, hc, rfl⟩
    have hle : (c.dimension : WithBot ℕ) ≤ (↑(0 : ℕ) : WithBot ℕ) := calc
      (c.dimension : WithBot ℕ) = intrinsicDimension E c.carrier :=
        (intrinsic_dimension_cell E ho D hD ⟨c, hc.1⟩).symm
      _ ≤ intrinsicDimension E X := intrinsic_dimension_mono E ho hc.2
      _ = (↑(0 : ℕ) : WithBot ℕ) := hdim.trans WithBot.coe_zero.symm
    have hz : c.dimension = 0 := Nat.eq_zero_of_le_zero (WithBot.coe_le_coe.mp hle)
    obtain ⟨e, _, _⟩ := cell_power E D hD ⟨c, hc.1⟩
    let : Finite (Power F c.dimension) := by
      rw [hz]
      infer_instance
    let : Finite c.carrier := Finite.of_injective e e.injective
    exact Set.toFinite _
  · rintro ⟨hfin, hne⟩
    obtain ⟨k, hk, heq⟩ := intrinsic_dimension_attained E ho hne
    have hz : k = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      no_positive_admits_of_finite hfin hpos hk.1
    calc
      intrinsicDimension E X = (k : WithBot ℕ) := heq
      _ = (↑(0 : ℕ) : WithBot ℕ) := congrArg ((↑) : ℕ → WithBot ℕ) hz
      _ = 0 := WithBot.coe_zero

theorem intrinsic_dimension_image : intrinsicDimensionImageStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n m X f hf
  obtain ⟨g, hg, hfg⟩ := definable_choice E ho (definable_range hf)
    (dPull hf (@Sum.swap (Fin n) (Fin m)))
    (by
      rintro y ⟨x, rfl⟩
      exact ⟨x.val, x, rfl, rfl⟩)
  have hhit (y : range f) : ∃ x : X, g y = x.val ∧ y.val = f x := by
    exact hfg y
  have hgX (y : range f) : g y ∈ X := by
    obtain ⟨x, hx, _⟩ := hhit y
    exact hx.symm ▸ x.property
  have hginj : Function.Injective g := by
    intro y z hyz
    obtain ⟨x, hx, hfx⟩ := hhit y
    obtain ⟨w, hw, hfw⟩ := hhit z
    have hxw : x = w := Subtype.ext (hx.symm.trans (hyz.trans hw))
    exact Subtype.ext (hfx.trans (hxw ▸ hfw.symm))
  exact dimension_le_of_admits fun _ hk =>
    le_dimension_of_admits ho (admits_of_definable_injection hg hginj hgX hk)

end JointGeometry.GEO13
