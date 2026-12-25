import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ContinuityStep

namespace JointGeometry.GEO13

open Set Filter Topology Specs.JointGeometry.GEO13_ContinuityStep
open Specs.JointGeometry.GEO13_Definability (fiber graph graphLimit)
open Specs.JointGeometry.GEO13_CellGeometry (HasDefinableHomeomorph)

open private dCongr dPull dAnd dImp dAll dLt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private ScalarDefinable scalar_coord scalar_const scalar_le scalar_lt
  definable_domain definable_restrict_map lastHomeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩
private local instance continuityStepStructure : E.language.Structure F := E.interpretation

private theorem scalar_comp {ι κ : Type*} [Finite κ] {f : (κ → F) → F}
    (hf : ScalarDefinable E f) {g : (ι → F) → κ → F}
    (hg : ∀ i, ScalarDefinable E (fun x => g x i)) :
    ScalarDefinable E (fun x => f (g x)) :=
  Set.DefinableFun.comp hg hf

private theorem scalar_snoc {ι : Type*} {n : ℕ} {f : (Fin (n + 1) → F) → F}
    (hf : ScalarDefinable E f) {g : (ι → F) → Fin n → F} {h : (ι → F) → F}
    (hg : ∀ i, ScalarDefinable E (fun x => g x i)) (hh : ScalarDefinable E h) :
    ScalarDefinable E (fun x => f (Fin.snoc (g x) (h x))) := by
  apply scalar_comp hf
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hh
  · simpa only [Fin.snoc_castSucc] using hg j

private theorem definable_totalize {n : ℕ} {s : Set (Fin n → F)}
    (hs : Definable E s) {f : s → F} (hf : DefinableScalarMap E f)
    [DecidablePred (· ∈ s)] :
    ScalarDefinable E (fun x => if hx : x ∈ s then f ⟨x, hx⟩ else 0) := by
  let idx : Fin n ⊕ Fin 1 → Option (Fin n) := Sum.elim some (fun _ => none)
  have hg := dPull hf idx
  have hb := dAnd (dPull (Set.Definable.compl hs) some)
    ((scalar_const (E := E) (ι := Option (Fin n)) (0 : F)).ofPred_eq (scalar_coord none))
  apply dCongr (Set.Definable.union hg hb)
  intro z
  change ((if hx : (z ∘ some) ∈ s then f ⟨z ∘ some, hx⟩ else 0) = z none) ↔
    (∃ x : s, z ∘ some = x.val ∧ (fun _ : Fin 1 => z none) = fun _ => f x) ∨
    ((z ∘ some) ∉ s ∧ 0 = z none)
  by_cases h : (z ∘ some) ∈ s
  · simp only [h, not_true_eq_false, false_and, or_false]
    constructor
    · intro he
      exact ⟨⟨_, h⟩, rfl, funext fun _ => he.symm⟩
    · rintro ⟨x, hx, he⟩
      obtain rfl : (⟨z ∘ some, h⟩ : s) = x := Subtype.ext hx
      exact (congrFun he 0).symm
  · rw [dite_eq_right h]
    exact ⟨fun he => Or.inr ⟨h, he⟩, fun hd => hd.elim
      (fun ⟨x, hx, _⟩ => (h (hx ▸ x.property)).elim) And.right⟩

private theorem definable_continuity_fiber {ι : Type*} [Finite ι] {m : ℕ}
    {f : ((ι ⊕ Fin m) → F) → F} (hf : ScalarDefinable E f) :
    Definable E {z | ContinuousAt (fun x : Fin m → F => f (Sum.elim (z ∘ Sum.inl) x))
      (z ∘ Sum.inr)} := by
  let r : Set ((ι ⊕ (Fin m ⊕ Fin 1)) → F) :=
    {z | f (z ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) = z (Sum.inr (Sum.inr 0))}
  have hr : Definable E r :=
    (scalar_comp hf (fun i => scalar_coord (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) i))).ofPred_eq
      (scalar_coord _)
  have h := definable_limit_family E hr
  let g : ((ι ⊕ Fin m) → F) → (ι ⊕ (Fin m ⊕ Fin 1)) → F :=
    fun z => Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (fun _ => f z))
  have hg : ∀ i, ScalarDefinable E (fun z => g z i) := by
    intro i
    rcases i with i | (i | i)
    · exact scalar_coord _
    · exact scalar_coord _
    · exact hf
  apply dCongr (Set.Definable.preimage_map hg h)
  intro z
  let G : ↥(univ : Set (Fin m → F)) → Fin 1 → F :=
    fun x _ => f (Sum.elim (z ∘ Sum.inl) x.val)
  have he : fiber r (g z ∘ Sum.inl) = graph G := by
    ext a
    have hargs : (Sum.elim (g z ∘ Sum.inl) a) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) =
        Sum.elim (z ∘ Sum.inl) (a ∘ Sum.inl) := by
      funext i
      cases i <;> rfl
    change f ((Sum.elim (g z ∘ Sum.inl) a) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) =
      a (Sum.inr 0) ↔ _
    rw [hargs]
    change f (Sum.elim (z ∘ Sum.inl) (a ∘ Sum.inl)) = a (Sum.inr 0) ↔
      ∃ x : (univ : Set (Fin m → F)), a ∘ Sum.inl = x.val ∧ a ∘ Sum.inr = G x
    constructor
    · intro ha
      refine ⟨⟨_, trivial⟩, rfl, funext fun i => ?_⟩
      rw [Fin.eq_zero i]
      exact ha.symm
    · rintro ⟨x, hx, ha⟩
      rw [hx]
      exact (congrFun ha 0).symm
  change ContinuousAt _ _ ↔ graphLimit (fiber r (g z ∘ Sum.inl))
    (z ∘ Sum.inr) (fun _ => f z)
  rw [he]
  let p : ↥(univ : Set (Fin m → F)) := ⟨z ∘ Sum.inr, trivial⟩
  have hG : G p = fun _ => f z := by
    simp only [G, p, Sum.elim_comp_inl_inr]
  rw [← hG]
  change ContinuousAt _ _ ↔ graphLimit (graph G) p.val (G p)
  rw [graphLimit_continuousAt_iff]
  rw [continuousAt_pi]
  constructor
  · intro hz i
    exact hz.comp_of_eq (f := Subtype.val) (x := p) continuous_subtype_val.continuousAt rfl
  · intro hz
    exact (isOpen_univ.isOpenEmbedding_subtypeVal.continuousAt_iff
      (g := fun x : Fin m → F => f (Sum.elim (z ∘ Sum.inl) x)) (x := p)).mp (hz 0)

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem compatible_cell_subset {n : ℕ} {d : CylindricalDecomposition F n}
    {S : Set (Set (Fin n → F))} (hd : Compatible d S)
    {s : Set (Fin n → F)} (hs : s ∈ S) (c : d.1)
    {x : Fin n → F} (hx : x ∈ c.val.carrier) (hxs : x ∈ s) :
    c.val.carrier ⊆ s := by
  obtain ⟨C, hC, he⟩ := hd s hs
  obtain ⟨b, hb, hxb⟩ := he ▸ hxs
  obtain ⟨a, _, ha⟩ := decompositionPartition d x
  have hb' : (⟨b, hC hb⟩ : d.1) = c := (ha _ hxb).trans (ha _ hx).symm
  have hc : c.val ∈ C := congrArg Subtype.val hb' ▸ hb
  intro y hy
  exact he.symm ▸ (show ∃ b ∈ C, y ∈ b.carrier from ⟨c.val, hc, hy⟩)

private theorem one_marked {n : ℕ} (hD : D E n) {s : Set (Fin n → F)}
    (hs : Definable E s) :
    ∃ d : CylindricalDecomposition F n, IsDefinableDecomposition E d ∧ Compatible d {s} :=
  hD {s} (finite_singleton s) (fun _ ht => (mem_singleton_iff.mp ht).symm ▸ hs)

private theorem continuity_dense_of_P {n : ℕ} (hP : P E n)
    {f : (Fin n → F) → F} (hf : ScalarDefinable E f) :
    Dense {x | ContinuousAt f x} := by
  let dom : Fin 1 → Set (Fin n → F) := fun _ => univ
  obtain ⟨d, _, _, hc⟩ := hP ∅ finite_empty (by simp) 1 dom
    (fun _ x => f x.val) (fun _ => Set.definable_univ)
    (fun _ => definable_restrict_map Set.definable_univ (fun _ => hf))
  apply (full_cells_dense d).mono
  rintro x ⟨c, hdim, hx⟩
  have ho := (cell_interior d c).2.1 hdim
  have h := hc 0 c.val c.property (⟨x, trivial⟩ : dom 0) hx
  have h' := h.continuousAt ((ho.preimage continuous_subtype_val).mem_nhds hx)
  exact isOpen_univ.isOpenEmbedding_subtypeVal.continuousAt_iff.mp h'


private theorem open_subset_of_dense_compatible {n : ℕ} (hD : D E n)
    {s U : Set (Fin n → F)} (hs : Definable E s) (hdense : Dense s)
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set (Fin n → F), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ s := by
  obtain ⟨d, _, hd⟩ := one_marked hD hs
  obtain ⟨x, hx, c, hc, hxc⟩ := (full_cells_dense d).inter_open_nonempty U hU hne
  have hopen := hU.inter ((cell_interior d c).2.1 hc)
  obtain ⟨y, hy, hys⟩ := hdense.inter_open_nonempty (U ∩ c.val.carrier) hopen ⟨x, hx, hxc⟩
  exact ⟨_, hopen, ⟨x, hx, hxc⟩, inter_subset_left,
    inter_subset_right.trans (compatible_cell_subset hd (mem_singleton _) c hy.2 hys)⟩

private theorem open_of_interval_fibers {n : ℕ} (hD : D E (n+1))
    {s : Set (Fin (n+1) → F)} (hs : Definable E s)
    {U : Set (Fin (n+1) → F)} (hU : IsOpen U)
    {B : Set (Fin n → F)} (hB : IsOpen B) (hne : B.Nonempty)
    (h : ∀ x ∈ B, ∃ l r : F, l < r ∧ ∀ t ∈ Ioo l r, Fin.snoc x t ∈ U ∩ s) :
    ∃ V : Set (Fin (n+1) → F), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ s := by
  obtain ⟨⟨cells, levels⟩, _, hd⟩ := one_marked hD hs
  cases levels with
  | succ levels stack =>
    obtain ⟨x, hx, c, hc, hxc⟩ := (full_cells_dense ⟨_, levels⟩).inter_open_nonempty B hB hne
    obtain ⟨l, r, hlr, hsub⟩ := h x hx
    let cuts := range (fun i => (stack c).cut i ⟨x, hxc⟩)
    have ht : ∃ t ∈ Ioo l r, t ∉ cuts := by
      by_contra! h'
      exact Ioo_infinite hlr ((finite_range _).subset h')
    obtain ⟨t, ht, htc⟩ := ht
    let d : CylindricalDecomposition F (n+1) := ⟨_, .succ levels stack⟩
    obtain ⟨b, hxb, _⟩ := decompositionPartition d (Fin.snoc x t)
    obtain ⟨c', i, hi⟩ := b.property
    have hi' : Fin.snoc x t ∈ (Specs.JointGeometry.GEO13_Cylinders.stackCell (stack c') i).carrier := by
      rwa [← hi]
    have hxc' : x ∈ c'.val.carrier := by
      have he := stackCellProject (stack c') i
      rw [← he]
      exact ⟨_, hi', Fin.init_snoc _ _⟩
    obtain ⟨a, _, ha⟩ := decompositionPartition ⟨_, levels⟩ x
    have heq : c' = c := (ha c' hxc').trans (ha c hxc).symm
    subst c'
    cases i with
    | inl i =>
      obtain ⟨_, he⟩ := hi'
      exact (htc ⟨i, by simpa using he.symm⟩).elim
    | inr i =>
      have hdim : b.val.dimension = n+1 := by
        rw [hi]
        exact congrArg Nat.succ hc
      exact ⟨U ∩ b.val.carrier, hU.inter ((cell_interior d b).2.1 hdim),
        ⟨_, (hsub t ht).1, hxb⟩, inter_subset_left,
        inter_subset_right.trans (compatible_cell_subset hd (mem_singleton _) b hxb (hsub t ht).2)⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem exists_initial_interval_avoiding {a b : F} (hab : a < b) (c : Finset F) :
    ∃ r : F, a < r ∧ Ioo a r ⊆ Ioo a b \ (c : Set F) := by
  classical
  induction c using Finset.induction_on with
  | empty => exact ⟨b, hab, by simp⟩
  | @insert p c hp ih =>
    obtain ⟨r, har, hr⟩ := ih
    by_cases hap : a < p
    · refine ⟨min r p, lt_min har hap, fun t ht => ?_⟩
      exact ⟨(hr ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).1,
        by simpa using ⟨ne_of_lt (ht.2.trans_le (min_le_right _ _)),
          (hr ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).2⟩⟩
    · refine ⟨r, har, fun t ht => ⟨(hr ht).1, ?_⟩⟩
      simpa using ⟨ne_of_gt ((le_of_not_gt hap).trans_lt ht.1), (hr ht).2⟩

private def brackets (l t r : F) : Prop :=
    (l ≤ t ∧ t ≤ r) ∨ (r ≤ t ∧ t ≤ l)

private def prefixBrackets {n : ℕ} (f : (Fin (n+1) → F) → F) (a : F)
    (z : Fin (n+1) → F) : Prop :=
  ∀ t : Fin 3 → F, a < t 0 ∧ t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < z (Fin.last n) →
    brackets (f (Fin.snoc (Fin.init z) (t 0))) (f (Fin.snoc (Fin.init z) (t 1)))
      (f (Fin.snoc (Fin.init z) (t 2)))

private theorem definable_prefixBrackets {n : ℕ} {f : (Fin (n+1) → F) → F}
    (hf : ScalarDefinable E f) (a : F) : Definable E {z | prefixBrackets f a z} := by
  let q (i : Fin 3) (z : (Fin (n+1) ⊕ Fin 3) → F) :=
    f (Fin.snoc (fun j => z (Sum.inl j.castSucc)) (z (Sum.inr i)))
  have hq (i : Fin 3) : ScalarDefinable E (q i) :=
    scalar_snoc hf (fun _ => scalar_coord _) (scalar_coord _)
  have h := dAll (dImp
    (dAnd (scalar_lt (scalar_const a) (scalar_coord (Sum.inr (0 : Fin 3))))
      (dAnd (dLt (Sum.inr (0 : Fin 3)) (Sum.inr 1))
        (dAnd (dLt (Sum.inr (1 : Fin 3)) (Sum.inr 2))
          (dLt (Sum.inr (2 : Fin 3)) (Sum.inl (Fin.last n))))))
    (Set.Definable.union
      (dAnd (scalar_le (hq 0) (hq 1)) (scalar_le (hq 1) (hq 2)))
      (dAnd (scalar_le (hq 2) (hq 1)) (scalar_le (hq 1) (hq 0)))))
  exact h

private theorem definable_vertical_continuity {n : ℕ} {f : (Fin (n+1) → F) → F}
    (hf : ScalarDefinable E f) :
    Definable E {z | ContinuousAt (fun t => f (Fin.snoc (Fin.init z) t)) (z (Fin.last n))} := by
  have h : ScalarDefinable E (fun z : (Fin n ⊕ Fin 1) → F =>
      f (Fin.snoc (z ∘ Sum.inl) (z (Sum.inr 0)))) :=
    scalar_snoc hf (fun _ => scalar_coord _) (scalar_coord _)
  apply dCongr (dPull (definable_continuity_fiber h) (Sum.elim Fin.castSucc (fun _ => Fin.last n)))
  intro z
  let g : F → F := fun t => f (Fin.snoc (Fin.init z) t)
  let t := z (Fin.last n)
  change ContinuousAt g t ↔ ContinuousAt (fun y : Fin 1 → F => g (y 0)) (fun _ => t)
  constructor
  · intro hc
    exact hc.comp_of_eq (continuousAt_apply (0 : Fin 1) (fun _ => t)) rfl
  · intro hc
    exact hc.comp_of_eq (f := fun y : F => fun _ : Fin 1 => y)
      (continuous_pi fun _ => continuous_id).continuousAt rfl

private theorem definable_horizontal_continuity {n : ℕ} {f : (Fin (n+1) → F) → F}
    (hf : ScalarDefinable E f) :
    Definable E {z | ContinuousAt (fun x => f (Fin.snoc x (z (Fin.last n)))) (Fin.init z)} := by
  have h : ScalarDefinable E (fun z : (Fin 1 ⊕ Fin n) → F =>
      f (Fin.snoc (z ∘ Sum.inr) (z (Sum.inl 0)))) :=
    scalar_snoc hf (fun _ => scalar_coord _) (scalar_coord _)
  exact dPull (definable_continuity_fiber h) (Sum.elim (fun _ => Fin.last n) Fin.castSucc)


private theorem initial_vertical_interval {n : ℕ} (ho : IsOMinimal E)
    {f : (Fin (n+1) → F) → F} (hf : ScalarDefinable E f)
    (x : Fin n → F) {a b : F} (hab : a < b) :
    ∃ r : F, a < r ∧ ∀ t ∈ Ioo a r,
      t ∈ Ioo a b ∧ prefixBrackets f a (Fin.snoc x t) ∧
        ContinuousAt (fun y => f (Fin.snoc x y)) t := by
  let g : F → F := fun t => f (Fin.snoc x t)
  have hg : ScalarDefinable E (fun z : Fin 2 → F => g (z 0)) :=
    scalar_snoc hf (fun i => scalar_const (x i)) (scalar_coord 0)
  have hgraph : Definable E {z : Fin 2 → F | z 0 ∈ Ioo a b ∧ g (z 0) = z 1} :=
    dAnd (dAnd (scalar_lt (scalar_const a) (scalar_coord 0))
      (scalar_lt (scalar_coord 0) (scalar_const b))) (hg.ofPred_eq (scalar_coord 1))
  obtain ⟨cuts, _, hc⟩ :=
    (monotonicity_and_one_sided_limits E ho ordConnected_Ioo hgraph).1
  obtain ⟨r, har, hr⟩ := exists_initial_interval_avoiding hab cuts
  have hne : (Ioo a r).Nonempty := nonempty_Ioo.mpr har
  obtain ⟨hcont, hmono⟩ := hc _ hne ordConnected_Ioo hr
  refine ⟨r, har, fun t ht => ⟨(hr ht).1, ?_, (hcont t ht).continuousAt (isOpen_Ioo.mem_nhds ht)⟩⟩
  intro y hy
  simp only [Fin.snoc_last] at hy
  simp only [Fin.init_snoc]
  have h₀ : y 0 ∈ Ioo a r := ⟨hy.1, hy.2.1.trans (hy.2.2.1.trans (hy.2.2.2.trans ht.2))⟩
  have h₁ : y 1 ∈ Ioo a r := ⟨hy.1.trans hy.2.1, hy.2.2.1.trans (hy.2.2.2.trans ht.2)⟩
  have h₂ : y 2 ∈ Ioo a r := ⟨hy.1.trans (hy.2.1.trans hy.2.2.1), hy.2.2.2.trans ht.2⟩
  rcases hmono with ⟨k, hk⟩ | hincr | hdecr
  · change brackets (g (y 0)) (g (y 1)) (g (y 2))
    rw [hk _ h₀, hk _ h₁, hk _ h₂]
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inl ⟨(hincr h₀ h₁ hy.2.1).le, (hincr h₁ h₂ hy.2.2.1).le⟩
  · exact Or.inr ⟨(hdecr h₁ h₂ hy.2.2.1).le, (hdecr h₀ h₁ hy.2.1).le⟩

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem open_rectangle {n : ℕ} {U : Set (Fin (n+1) → F)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (B : Set (Fin n → F)) (a b : F), IsOpen B ∧ B.Nonempty ∧ a < b ∧
      ∀ x ∈ B, ∀ y ∈ Ioo a b, Fin.snoc x y ∈ U := by
  let H := lastHomeomorph (F := F) n
  obtain ⟨z, hz⟩ := hne
  have ho : IsOpen (H.symm ⁻¹' U) := hU.preimage H.continuous_invFun
  have hp : (Fin.init z, z (Fin.last n)) ∈ H.symm ⁻¹' U := by
    change Fin.snoc (Fin.init z) (z (Fin.last n)) ∈ U
    rwa [Fin.snoc_init_self]
  obtain ⟨B, W, hB, hW, hx, hy, hsub⟩ := isOpen_prod_iff.mp ho _ _ hp
  obtain ⟨a, b, hab, habW⟩ := hW.exists_Ioo_subset ⟨_, hy⟩
  exact ⟨B, a, b, hB, ⟨_, hx⟩, hab, fun x hx y hy =>
    hsub (show (x,y) ∈ B ×ˢ W from ⟨hx, habW hy⟩)⟩

omit [IsRealClosed F] in
private theorem continuousAt_of_brackets {X : Type*} [TopologicalSpace X]
    {g : X → F → F} {B : Set X} {a b : F} {x : X} {y : F}
    (hB : B ∈ 𝓝 x) (hy : y ∈ Ioo a b)
    (hv : ContinuousAt (g x) y)
    (hh : ∀ t ∈ Ioo a b, ContinuousAt (fun w => g w t) x)
    (hm : ∀ w ∈ B, ∀ l t r : F, l ∈ Ioo a b → r ∈ Ioo a b → l < t → t < r →
      brackets (g w l) (g w t) (g w r)) :
    ContinuousAt (fun p : X × F => g p.1 p.2) (x,y) := by
  intro N hN
  obtain ⟨L, R, hLR, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨l', r', hyr, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds hy) (hv (isOpen_Ioo.mem_nhds hLR)))
  obtain ⟨l, hl⟩ := exists_between hyr.1
  obtain ⟨r, hr⟩ := exists_between hyr.2
  have hl' := hab (show l ∈ Ioo l' r' from ⟨hl.1, hl.2.trans hyr.2⟩)
  have hr' := hab (show r ∈ Ioo l' r' from ⟨hyr.1.trans hr.1, hr.2⟩)
  have hgood : B ∩ ((fun w => g w l) ⁻¹' Ioo L R ∩ (fun w => g w r) ⁻¹' Ioo L R) ∈ 𝓝 x :=
    Filter.inter_mem hB (Filter.inter_mem (hh l hl'.1 (isOpen_Ioo.mem_nhds hl'.2))
      (hh r hr'.1 (isOpen_Ioo.mem_nhds hr'.2)))
  apply mem_of_superset (prod_mem_nhds hgood (isOpen_Ioo.mem_nhds ⟨hl.2, hr.1⟩))
  rintro ⟨w, t⟩ ⟨⟨hw, hlw, hrw⟩, ht⟩
  apply hsub
  rcases hm w hw l t r hl'.1 hr'.1 ht.1 ht.2 with h | h
  · exact ⟨hlw.1.trans_le h.1, h.2.trans_lt hrw.2⟩
  · exact ⟨hrw.1.trans_le h.1, h.2.trans_lt hlw.2⟩

private theorem continuity_dense_at_succ {n : ℕ} (ho : IsOMinimal E)
    (hD : D E (n+1)) (hP : P E n) {f : (Fin (n+1) → F) → F}
    (hf : ScalarDefinable E f) :
    Dense {z | ContinuousAt f z} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨B, a, b, hB, hneB, hab, hBU⟩ := open_rectangle hU hne
  let R := (lastHomeomorph (F := F) n) ⁻¹' (B ×ˢ Ioo a b)
  have hR : IsOpen R := (hB.prod isOpen_Ioo).preimage (lastHomeomorph n).continuous
  have hRU : R ⊆ U := by
    intro z hz
    have h := hBU (Fin.init z) hz.1 (z (Fin.last n)) hz.2
    rwa [Fin.snoc_init_self] at h
  let S : Set (Fin (n+1) → F) := {z | prefixBrackets f a z} ∩
    {z | ContinuousAt (fun t => f (Fin.snoc (Fin.init z) t)) (z (Fin.last n))}
  have hS : Definable E S :=
    Set.Definable.inter (definable_prefixBrackets hf a) (definable_vertical_continuity hf)
  have hRS : ∀ x ∈ B, ∃ l r : F, l < r ∧ ∀ t ∈ Ioo l r, Fin.snoc x t ∈ R ∩ S := by
    intro x hx
    obtain ⟨r, har, h⟩ := initial_vertical_interval ho hf x hab
    refine ⟨a, r, har, fun t ht => ?_⟩
    obtain ⟨htab, hp, hc⟩ := h t ht
    exact ⟨by simpa [R, lastHomeomorph] using And.intro hx htab,
      hp, by simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using hc⟩
  obtain ⟨V, hV, hneV, hVR, hVS⟩ := open_of_interval_fibers hD hS hR hB hneB hRS
  let T : Set (Fin (n+1) → F) :=
    {z | ContinuousAt (fun x => f (Fin.snoc x (z (Fin.last n)))) (Fin.init z)}
  have hT : Dense T := by
    apply dense_iff_inter_open.mpr
    intro W hW hneW
    obtain ⟨C, c, d, hC, hneC, hcd, hCW⟩ := open_rectangle hW hneW
    obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hcd
    have hs : ScalarDefinable E (fun x => f (Fin.snoc x t)) :=
      scalar_snoc hf (fun _ => scalar_coord _) (scalar_const t)
    obtain ⟨x, hx, hc⟩ := (continuity_dense_of_P hP hs).inter_open_nonempty C hC hneC
    exact ⟨_, hCW x hx t ht, by simpa only [T, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using hc⟩
  obtain ⟨W, hW, hneW, hWV, hWT⟩ :=
    open_subset_of_dense_compatible hD (definable_horizontal_continuity hf) hT hV hneV
  obtain ⟨C, c, d, hC, hneC, hcd, hCW⟩ := open_rectangle hW hneW
  obtain ⟨x, hx⟩ := hneC
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hcd
  have hxy := hCW x hx y hy
  refine ⟨Fin.snoc x y, hRU (hVR (hWV hxy)), ?_⟩
  have hv : ContinuousAt (fun t => f (Fin.snoc x t)) y := by
    simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using (hVS (hWV hxy)).2
  have hh (t : F) (ht : t ∈ Ioo c d) :
      ContinuousAt (fun w => f (Fin.snoc w t)) x := by
    simpa only [T, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using hWT (hCW x hx t ht)
  have hm (w : Fin n → F) (hw : w ∈ C) (l t r : F) (hl : l ∈ Ioo c d)
      (hr : r ∈ Ioo c d) (hlt : l < t) (htr : t < r) :
      brackets (f (Fin.snoc w l)) (f (Fin.snoc w t)) (f (Fin.snoc w r)) := by
    obtain ⟨s, hrs, hsd⟩ := exists_between hr.2
    have hws := hWV (hCW w hw s ⟨hr.1.trans hrs, hsd⟩)
    have hal : a < l := by
      have hlR := hVR (hWV (hCW w hw l hl))
      simpa [lastHomeomorph] using hlR.2.1
    have hp := (hVS hws).1 (![l,t,r]) (by simpa using And.intro hal ⟨hlt, htr, hrs⟩)
    simpa [Fin.init_snoc] using hp
  have hc := continuousAt_of_brackets (hC.mem_nhds hx) hy hv hh hm
  have hcomp := hc.comp_of_eq (f := lastHomeomorph (F := F) n)
    (x := Fin.snoc x y) (lastHomeomorph n).continuous.continuousAt
    (by simp [lastHomeomorph])
  simpa [lastHomeomorph, Function.comp_def] using hcomp


private theorem definable_cell_carrier {n : ℕ} {d : CylindricalDecomposition F n}
    (hd : IsDefinableDecomposition E d) (c : d.1) : Definable E c.val.carrier := by
  obtain ⟨_, he, _⟩ := cell_power E d hd c
  exact definable_domain he

private theorem definable_chart_preimage {n m : ℕ} {s : Set (Fin n → F)}
    {t : Set (Fin m → F)} {e : s → Fin m → F} (he : DefinableMap E e)
    (ht : Definable E t) :
    Definable E {x | ∃ y : s, x = y.val ∧ e y ∈ t} := by
  have h := (definable_projection E
    (dAnd he (dPull ht (Sum.inr : Fin m → Fin n ⊕ Fin m)))).1
  apply dCongr h
  intro x
  change (∃ y : s, x = y.val ∧ e y ∈ t) ↔
    ∃ z : Fin m → F, (∃ y : s, x = y.val ∧ z = e y) ∧ z ∈ t
  exact ⟨fun ⟨y, hy, hy'⟩ => ⟨_, ⟨y, hy, rfl⟩, hy'⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, hy'⟩ => ⟨y, hy, hy'⟩⟩

private theorem continuity_pieces_on_cell {n : ℕ} (hP : ∀ m < n, P E m)
    {f : (Fin n → F) → F} (hf : ScalarDefinable E f)
    (hDens : Dense {x | ContinuousAt f x}) {d : CylindricalDecomposition F n}
    (hd : IsDefinableDecomposition E d)
    (hcomp : Compatible d {{x | ContinuousAt f x}}) (c : d.1) :
    ∃ S : Set (Set (Fin n → F)), S.Finite ∧
      (∀ s ∈ S, Definable E s ∧ ContinuousOn f s) ∧
      (∀ x ∈ c.val.carrier, ∃ s ∈ S, x ∈ s) := by
  obtain ⟨hle, hopen, _⟩ := cell_interior d c
  by_cases hdim : c.val.dimension = n
  · refine ⟨{c.val.carrier}, finite_singleton _, ?_, fun x hx => ⟨_, mem_singleton _, hx⟩⟩
    rintro s hs
    obtain rfl := mem_singleton_iff.mp hs
    refine ⟨definable_cell_carrier hd c, ?_⟩
    intro x hx
    obtain ⟨y, hy, hyf⟩ := hDens.inter_open_nonempty c.val.carrier (hopen hdim) ⟨x, hx⟩
    have hsub := compatible_cell_subset hcomp (mem_singleton _) c hy hyf
    exact (hsub hx : ContinuousAt f x).continuousWithinAt
  · let m := c.val.dimension
    have hm : m < n := lt_of_le_of_ne hle hdim
    let T : Set (Fin m → F) := univ
    obtain ⟨e, he, hei⟩ := cell_power E d hd c
    let g : T → F := fun y => f (e.symm y).val
    have hu : Definable E T := Set.definable_univ
    have hg : DefinableScalarMap E g := by
      exact definable_composition E hei
        (definable_restrict_map (s := (univ : Set (Fin n → F))) Set.definable_univ
          (f := fun x (_ : Fin 1) => f x) (fun _ => hf)) (fun _ => trivial)
    let dom : Fin 1 → Set (Fin m → F) := fun _ => T
    obtain ⟨d', hd', _, hc'⟩ := hP m hm ∅ finite_empty (by simp) 1 dom
      (fun _ => g) (fun _ => hu) (fun _ => hg)
    let piece (a : d'.1) : Set (Fin n → F) :=
      {x | ∃ y : c.val.carrier, x = y.val ∧ (e y).val ∈ a.val.carrier}
    let : Finite d'.1 := (decompositionFinite d').to_subtype
    refine ⟨range piece, finite_range _, ?_, ?_⟩
    · rintro s ⟨a, rfl⟩
      refine ⟨definable_chart_preimage he (definable_cell_carrier hd' a), ?_⟩
      have hsub : piece a ⊆ c.val.carrier := by
        rintro x ⟨y, rfl, _⟩
        exact y.property
      let j : piece a → c.val.carrier := fun x => ⟨x.val, hsub x.property⟩
      have hj : Continuous j := continuous_subtype_val.subtype_mk _
      have hmaps : MapsTo (e ∘ j) univ (Subtype.val ⁻¹' a.val.carrier) := by
        rintro x _
        obtain ⟨y, hy, hyp⟩ := x.property
        have heq : j x = y := Subtype.ext hy
        simpa only [Function.comp_def, heq, mem_preimage] using hyp
      have hc := (hc' 0 a.val a.property).comp
        (e.continuous.comp hj).continuousOn hmaps
      have hfun : (g ∘ (e ∘ j)) = (piece a).domRestrict f := by
        funext x
        simp [Function.comp_def, g, j]
      rw [hfun, continuousOn_univ] at hc
      exact continuousOn_iff_continuous_domRestrict.mpr hc
    · intro x hx
      let y : c.val.carrier := ⟨x, hx⟩
      obtain ⟨a, ha, _⟩ := decompositionPartition d' (e y).val
      exact ⟨piece a, mem_range_self a, ⟨y, rfl, ha⟩⟩

private theorem definable_continuity_locus {n : ℕ} {f : (Fin n → F) → F}
    (hf : ScalarDefinable E f) : Definable E {x | ContinuousAt f x} := by
  have h : ScalarDefinable E (fun z : (Fin 0 ⊕ Fin n) → F => f (z ∘ Sum.inr)) :=
    scalar_comp hf (fun _ => scalar_coord _)
  exact dPull (definable_continuity_fiber h) (Sum.elim Fin.elim0 id)

private theorem exists_continuity_cover {n : ℕ} (hD : D E n) (hP : ∀ m < n, P E m)
    {f : (Fin n → F) → F} (hf : ScalarDefinable E f)
    (hDens : Dense {x | ContinuousAt f x}) :
    ∃ S : Set (Set (Fin n → F)), S.Finite ∧
      (∀ s ∈ S, Definable E s ∧ ContinuousOn f s) ∧
      (∀ x : Fin n → F, ∃ s ∈ S, x ∈ s) := by
  classical
  obtain ⟨d, hd, hcomp⟩ := one_marked hD (definable_continuity_locus hf)
  choose S hSfin hSgood hScover using
    (fun c => continuity_pieces_on_cell hP hf hDens hd hcomp c)
  let : Finite d.1 := (decompositionFinite d).to_subtype
  refine ⟨⋃ c, S c, finite_iUnion hSfin, ?_, ?_⟩
  · intro s hs
    obtain ⟨c, hc⟩ := mem_iUnion.mp hs
    exact hSgood c s hc
  · intro x
    obtain ⟨c, hc, _⟩ := decompositionPartition d x
    obtain ⟨s, hs, hx⟩ := hScover c x hc
    exact ⟨s, mem_iUnion.mpr ⟨c, hs⟩, hx⟩

/-- The inductive piecewise-continuity assertion for a finite family of scalar maps. -/
theorem piecewise_continuity_step : continuityStepStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n hn hD _ hP
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    intro marked hmarked hdef k domain f hdomain hf
    let g (i : Fin k) (x : Fin (n+1) → F) :=
      if hx : x ∈ domain i then f i ⟨x, hx⟩ else 0
    have hg (i : Fin k) : ScalarDefinable E (g i) := definable_totalize (hdomain i) (hf i)
    choose S hSfin hSgood hScover using (fun i =>
      exists_continuity_cover hD hP (hg i)
        (continuity_dense_at_succ ho hD (hP n (Nat.lt_succ_self n)) (hg i)))
    let all := (marked ∪ range domain) ∪ ⋃ i, S i
    have hfin : all.Finite := (hmarked.union (finite_range _)).union (finite_iUnion hSfin)
    have hd (s) (hs : s ∈ all) : Definable E s := by
      rcases hs with (hm | ⟨i, rfl⟩) | hs
      · exact hdef s hm
      · exact hdomain i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hs
        exact (hSgood i s hi).1
    obtain ⟨d, hdd, hcompat⟩ := hD all hfin hd
    refine ⟨d, hdd, fun s hs => hcompat s (Or.inl hs), ?_⟩
    intro i c hc x hx
    obtain ⟨s, hi, hxs⟩ := hScover i x.val
    have hsubset := compatible_cell_subset hcompat (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
      ⟨c, hc⟩ hx hxs
    have hcont := (hSgood i s hi).2.mono hsubset
    have hrel := hcont.comp continuous_subtype_val.continuousOn
      (fun (y : domain i) (hy : y.val ∈ c.carrier) => hy)
    apply hrel.congr _ x hx
    intro y _
    simp [g, y.property]

end JointGeometry.GEO13
