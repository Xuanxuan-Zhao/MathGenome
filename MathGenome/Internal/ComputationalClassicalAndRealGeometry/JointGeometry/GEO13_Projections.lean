import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Projections
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Order.DenselyOrdered

namespace JointGeometry.GEO13

open Set Filter Topology FirstOrder
open Specs.JointGeometry.GEO13_Projections
open Specs.JointGeometry.GEO13_C06_01

open private D dCongr dPull dAnd dNot dEx dFiniteAll dLt dScalarSection
  nhds_openBox from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dRingEq dExistsScalar from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private definable_openInterval openInterval_ordConnected from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩
local instance : TopologicalSpace (WithBot (WithTop F)) := Preorder.topology _
local instance : OrderTopology (WithBot (WithTop F)) := ⟨rfl⟩

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

private theorem dCoordinateEq {ι : Type*} (a b : ι) :
    D E (fun z => z a = z b) := by
  letI := Ring.compatibleRingOfRing F
  simpa only [Language.Term.realize_var] using
    dRingEq (E := E) (Language.Term.var a) (Language.Term.var b)

private theorem dLtSum {ι : Type*} (a b c : ι) :
    D E (fun z => z a < z b + z c) := by
  apply dCongr (dExistsScalar (P := fun z y => y = z b + z c ∧ z a < y) ?_)
    (fun z => by simp)
  letI := Ring.compatibleRingOfRing F
  have he : D E (fun z : ι ⊕ Fin 1 → F => z (.inr 0) = z (.inl b) + z (.inl c)) := by
    exact dRingEq (E := E) (Language.Term.var (.inr 0 : ι ⊕ Fin 1))
        (Language.Term.var (.inl b) + Language.Term.var (.inl c))
  exact dAnd he (dLt (.inl a : ι ⊕ Fin 1) (.inr 0))

private theorem dRadius {ι : Type*} (t j : ι) (c : F) :
    D E (fun z => c - z t < z j ∧ z j < c + z t) := by
  have hl := dScalarSection (dLtSum (E := E) (.inr 0 : ι ⊕ Fin 1) (.inl j) (.inl t)) c
  have hr := dScalarSection (dLtSum (E := E) (.inl j : ι ⊕ Fin 1) (.inr 0) (.inl t)) c
  exact dCongr (dAnd hl hr) fun z => by
    change (c - z t < z j ∧ z j < c + z t) ↔ (c < z j + z t ∧ z j < c + z t)
    rw [sub_lt_iff_lt_add]

private theorem graph_elim_iff {ι κ : Type*} {s : Set (ι → F)} {f : s → κ → F}
    {x : ι → F} {y : κ → F} :
    (∃ p : s, Sum.elim x y ∘ Sum.inl = p.val ∧ Sum.elim x y ∘ Sum.inr = f p) ↔
    ∃ hx : x ∈ s, y = f ⟨x, hx⟩ := by
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨⟨_, hp⟩, rfl, hy⟩
    exact ⟨hp, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨x, hx⟩, rfl, hy⟩

private theorem definable_scalar_coordinate {κ : Type*} [Finite κ] {I : Set F}
    {f : {z : Fin 1 → F | z 0 ∈ I} → κ → F} (hf : DefinableMap E f)
    {q : F → κ → F} (hq : ∀ t (ht : t ∈ I), q t = f ⟨fun _ => t, ht⟩) (j : κ) :
    Definable E {z : Fin 2 → F | z 0 ∈ I ∧ q (z 0) j = z 1} := by
  let e : Fin 1 ⊕ κ → Fin 2 ⊕ κ := Sum.elim (fun _ => .inl 0) Sum.inr
  have hg := dPull hf e
  have he := dCoordinateEq (E := E) (.inr j : Fin 2 ⊕ κ) (.inl 1)
  apply dCongr (dEx (dAnd hg he))
  intro z
  change (_ ∧ _) ↔ ∃ y : κ → F,
    (∃ p : {z : Fin 1 → F | z 0 ∈ I},
      Sum.elim z y ∘ e ∘ Sum.inl = p.val ∧ Sum.elim z y ∘ e ∘ Sum.inr = f p) ∧ y j = z 1
  have eq : ∀ y : κ → F, Sum.elim z y ∘ e = Sum.elim (fun _ : Fin 1 => z 0) y := by
    intro y
    funext k
    cases k <;> rfl
  simp only [← Function.comp_assoc, eq, graph_elim_iff]
  constructor
  · rintro ⟨ht, hval⟩
    exact ⟨q (z 0), ⟨ht, hq _ ht⟩, hval⟩
  · rintro ⟨y, ⟨ht, rfl⟩, hy⟩
    exact ⟨ht, (congrFun (hq _ ht) j).trans hy⟩

private theorem bounded_scalar_lower_limit (ho : IsOMinimal E)
    {a : WithBot F} {b : WithTop F} {g : F → F}
    (hne : (openInterval a b).Nonempty)
    (hfilter : (lowerEndpointFilter a b).NeBot)
    (hg : Definable E {z : Fin 2 → F | z 0 ∈ openInterval a b ∧ g (z 0) = z 1})
    {B : F} (hB : ∀ t ∈ openInterval a b, |g t| ≤ B) :
    ∃ l : F, Tendsto g (lowerEndpointFilter a b) (𝓝 l) := by
  let L := lowerEndpointFilter a b
  letI : L.NeBot := hfilter
  obtain ⟨l, _, hl, _⟩ :=
    (monotonicity_and_one_sided_limits E ho (openInterval_ordConnected a b) hg).2
      a b hne Subset.rfl
  let coeF : F → WithBot (WithTop F) := fun x => ((x : WithTop F) : WithBot (WithTop F))
  have hb : l ∈ Icc (coeF (-B)) (coeF B) := by
    refine isClosed_Icc.mem_of_tendsto hl ?_
    have he : ∀ᶠ t in L, t ∈ openInterval a b :=
      (show L ≤ 𝓟 (openInterval a b) from inf_le_right) (by simp)
    filter_upwards [he] with t ht
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hB t ht)
    exact ⟨WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hlo),
      WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hhi)⟩
  have hcoe : IsEmbedding coeF := WithBot.isEmbedding_coe.comp WithTop.isEmbedding_coe
  cases l with
  | bot => exact (not_lt_of_ge hb.1 (WithBot.bot_lt_coe _)).elim
  | coe l =>
    cases l with
    | top => exact (not_lt_of_ge hb.2 (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top B))).elim
    | coe l => exact ⟨l, hcoe.tendsto_nhds_iff.mpr hl⟩

private theorem box_mem_nhds {m : ℕ} {a : Fin m → F} {t : F} (ht : 0 < t) :
    boxAround a t ∈ 𝓝 a := by
  apply (nhds_openBox a).mem_iff.mpr
  refine ⟨Sum.elim (fun j => a j - t) (fun j => a j + t), ?_, ?_⟩
  · exact fun j => ⟨sub_lt_self _ ht, lt_add_of_pos_right _ ht⟩
  · exact Subset.rfl

private theorem approach_tendsto {m : ℕ} {a : Fin m → F} {p : F → Fin m → F}
    (hp : ∀ t ∈ Ioo (0 : F) 1, p t ∈ boxAround a t) :
    Tendsto p (𝓝[Ioo (0 : F) 1] 0) (𝓝 a) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hd : 0 < min (a j - l) (r - a j) := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  have hnear : ∀ᶠ t in 𝓝[Ioo (0 : F) 1] 0, t < min (a j - l) (r - a j) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin, hnear] with t ht htd
  have hbox := hp t ht j
  apply hsub
  exact ⟨(lt_sub_comm.mp ((lt_min_iff.mp htd).1)).trans hbox.1,
    hbox.2.trans (lt_sub_iff_add_lt'.mp ((lt_min_iff.mp htd).2))⟩

theorem closed_projection : closedProjectionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n r hr hclosed hb
  classical
  obtain ⟨B, hB⟩ := hb
  let P : Set (Fin m → F) := {x | ∃ y : Fin n → F, Sum.elim x y ∈ r}
  change IsClosed P
  apply isClosed_of_closure_subset
  intro a ha
  let I : Set F := Ioo 0 1
  let S : Set (Fin 1 → F) := {z | z 0 ∈ I}
  have hI : Specs.JointGeometry.GEO13_OMin.openInterval
      ((0 : F) : WithBot F) ((1 : F) : WithTop F) = I := by
    ext t
    change ((0 : F) : WithBot F) < ↑t ∧ (↑t : WithTop F) < ↑(1 : F) ↔ _
    simp [I]
  have hS : Definable E S := by
    change Definable₁ E I
    rw [← hI]
    exact definable_openInterval E _ _
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let R : Set (Fin 1 ⊕ Fin (m + n) → F) :=
    {z | z ∘ Sum.inr ∘ e ∈ r ∧
      (fun j : Fin m => z (.inr (e (.inl j)))) ∈ boxAround a (z (.inl 0))}
  have hR : Definable E R :=
    dAnd (dPull hr (Sum.inr ∘ e))
      (dFiniteAll fun j : Fin m => dRadius (.inl 0 : Fin 1 ⊕ Fin (m + n)) (.inr (e (.inl j))) (a j))
  have hfib : ∀ x ∈ S, ∃ y : Fin (m + n) → F, Sum.elim x y ∈ R := by
    intro x hx
    obtain ⟨p, hp, hpP⟩ := mem_closure_iff_nhds.mp ha _ (box_mem_nhds hx.1)
    obtain ⟨y, hy⟩ := hpP
    refine ⟨Sum.elim p y ∘ e.symm, ?_, ?_⟩
    · simpa [Function.comp_def] using hy
    · simpa [Function.comp_def] using hp
  obtain ⟨f, hf, hmem⟩ := definable_choice E ho hS hR hfib
  let q : F → Fin (m + n) → F :=
    fun t => if ht : t ∈ I then f ⟨fun _ => t, ht⟩ else 0
  have hq (t : F) (ht : t ∈ I) : q t = f ⟨fun _ => t, ht⟩ := dite_eq_left ht
  have hqmem (t : F) (ht : t ∈ I) :
      q t ∘ e ∈ r ∧ (fun j : Fin m => q t (e (.inl j))) ∈ boxAround a t := by
    simpa [R, hq t ht, Function.comp_def] using hmem ⟨fun _ => t, ht⟩
  let L := 𝓝[I] (0 : F)
  have hL : lowerEndpointFilter ((0 : F) : WithBot F) ((1 : F) : WithTop F) = L := by rw [lowerEndpointFilter.eq_def, hI]; rfl
  haveI : L.NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  have hex (j : Fin n) : ∃ y : F, Tendsto (fun t => q t (e (.inr j))) L (𝓝 y) := by
    have hg := definable_scalar_coordinate hf hq (e (.inr j))
    rw [← hL]
    have hLP : (lowerEndpointFilter ((0 : F) : WithBot F) ((1 : F) : WithTop F)).NeBot := by rw [hL]; infer_instance
    have hne : (Specs.JointGeometry.GEO13_OMin.openInterval
        ((0 : F) : WithBot F) ((1 : F) : WithTop F)).Nonempty := by
      rw [hI]
      exact nonempty_Ioo.mpr zero_lt_one
    have hg' : Definable E {z : Fin 2 → F |
        z 0 ∈ Specs.JointGeometry.GEO13_OMin.openInterval
          ((0 : F) : WithBot F) ((1 : F) : WithTop F) ∧ q (z 0) (e (.inr j)) = z 1} := by
      rw [hI]
      exact hg
    apply bounded_scalar_lower_limit ho hne hLP hg'
    intro t ht
    exact hB _ (hqmem t (hI ▸ ht)).1 j
  choose y hy using hex
  have hp := approach_tendsto (a := a) (p := fun t j => q t (e (.inl j)))
    (fun t ht => (hqmem t ht).2)
  refine ⟨y, hclosed.mem_of_tendsto (f := fun t => q t ∘ e) (b := L) ?_ ?_⟩
  · apply tendsto_pi_nhds.mpr
    rintro (i | j)
    · exact tendsto_pi_nhds.mp hp i
    · exact hy j
  · filter_upwards [self_mem_nhdsWithin (a := (0 : F)) (s := I)] with t ht using (hqmem t ht).1


private theorem closed_relation_over_closed_set {ι κ : Type*} {s : Set (κ → F)}
    (hs : IsClosed s) {k : Set ((ι → F) × s)} (hk : IsClosed k) :
    IsClosed {z : ι ⊕ κ → F | ∃ p : s, z ∘ Sum.inr = p.val ∧ (z ∘ Sum.inl, p) ∈ k} := by
  let e := Homeomorph.sumPiEquivProdPi ι κ (fun _ => F)
  have h := (IsClosedEmbedding.id.prodMap hs.isClosedEmbedding_subtypeVal).isClosedMap k hk
  convert h.preimage e.continuous using 1
  ext z
  symm
  change (∃ p : (ι → F) × s, p ∈ k ∧ (p.1, p.2.val) = (z ∘ Sum.inl, z ∘ Sum.inr)) ↔ _
  constructor
  · rintro ⟨⟨x, p⟩, hk, he⟩
    have h₁ : x = z ∘ Sum.inl := congrArg Prod.fst he
    have h₂ : p.val = z ∘ Sum.inr := congrArg Prod.snd he
    exact ⟨p, h₂.symm, h₁ ▸ hk⟩
  · rintro ⟨p, hp, hk⟩
    exact ⟨(z ∘ Sum.inl, p), hk, Prod.ext rfl hp.symm⟩

private theorem dMulEqOne {ι : Type*} (a b : ι) :
    D E (fun z => z a * z b = 1) := by
  letI := Ring.compatibleRingOfRing F
  exact dRingEq (E := E) (Language.Term.var a * Language.Term.var b) 1

/-- Reciprocals of nonzero coordinate values form a closed set by closed
projection applied to `t * f x j = 1`. If the coordinate were unbounded,
that set would have zero in its closure. -/
private theorem image_coordinate_bounded (ho : IsOMinimal E)
    {m n : ℕ} {s : Set (Fin m → F)} {f : s → Fin n → F}
    (hs : IsClosed s) (hB : ∃ B, ∀ x ∈ s, ∀ i : Fin m, |x i| ≤ B)
    (hf : DefinableMap E f) (hc : Continuous f) (j : Fin n) :
    ∃ B : F, ∀ x : s, |f x j| ≤ B := by
  classical
  by_contra! hu
  let R : Set (Fin 1 ⊕ Fin m → F) :=
    {z | ∃ x : s, z ∘ Sum.inr = x.val ∧ z (.inl 0) * f x j = 1}
  have hRd : Definable E R := by
    let e : Fin m ⊕ Fin n → (Fin 1 ⊕ Fin m) ⊕ Fin n :=
      Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
    apply dCongr (dEx (dAnd (dPull hf e) (dMulEqOne (.inl (.inl 0)) (.inr j))))
    intro z
    change (∃ x : s, z ∘ Sum.inr = x.val ∧ z (.inl 0) * f x j = 1) ↔ ∃ y : Fin n → F,
      (∃ x : s, Sum.elim z y ∘ e ∘ Sum.inl = x.val ∧ Sum.elim z y ∘ e ∘ Sum.inr = f x) ∧
      z (.inl 0) * y j = 1
    change (∃ x : s, z ∘ Sum.inr = x.val ∧ z (.inl 0) * f x j = 1) ↔ ∃ y : Fin n → F,
      (∃ x : s, z ∘ Sum.inr = x.val ∧ y = f x) ∧ z (.inl 0) * y j = 1
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, he⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      exact ⟨x, hx, he⟩
  have hRc : IsClosed R := by
    apply closed_relation_over_closed_set hs (k := {p | p.1 0 * f p.2 j = 1})
    exact isClosed_eq (((continuous_apply 0).comp continuous_fst).mul
      ((continuous_apply j).comp (hc.comp continuous_snd))) continuous_const
  have hRb : ∃ B : F, ∀ z ∈ R, ∀ i : Fin m, |z (.inr i)| ≤ B := by
    obtain ⟨B, hB⟩ := hB
    refine ⟨B, ?_⟩
    rintro z ⟨x, hx, _⟩ i
    change |(z ∘ Sum.inr) i| ≤ B
    rw [hx]
    exact hB x.val x.property i
  let T : Set F := {t | ∃ x : s, t * f x j = 1}
  have hTc : IsClosed T := by
    have h := (closed_projection E ho hRd hRc hRb).preimage
      (continuous_pi fun _ : Fin 1 => continuous_id (X := F))
    convert h using 1
    ext t
    symm
    change (∃ y : Fin m → F, ∃ x : s, y = x.val ∧ t * f x j = 1) ↔ _
    exact ⟨fun ⟨_, x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x.val, x, rfl, hx⟩⟩
  have hzero : (0 : F) ∈ closure T := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    let d := min (-l) r
    have hd : 0 < d := lt_min (neg_pos.mpr hl) hr
    obtain ⟨x, hx⟩ := hu d⁻¹
    have hp : 0 < |f x j| := (inv_pos.mpr hd).trans hx
    have hsmall : |(f x j)⁻¹| < d := by
      rw [abs_inv]
      exact (inv_lt_comm₀ hp hd).mpr hx
    refine ⟨(f x j)⁻¹, hsub ?_, x, inv_mul_cancel₀ (abs_pos.mp hp)⟩
    have hpair := abs_lt.mp hsmall
    have hlow : l ≤ -d := by simpa [d] using neg_le_neg (min_le_left (-l) r)
    exact ⟨hlow.trans_lt hpair.1, hpair.2.trans_le (min_le_right (-l) r)⟩
  rw [hTc.closure_eq] at hzero
  obtain ⟨x, hx⟩ := hzero
  simp at hx

theorem closed_bounded_image : closedBoundedImageStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n s f _ hs hB hf hc
  classical
  let R : Set (Fin n ⊕ Fin m → F) :=
    {z | ∃ x : s, z ∘ Sum.inr = x.val ∧ z ∘ Sum.inl = f x}
  have hRd : Definable E R := dCongr (dPull hf (Sum.swap : Fin m ⊕ Fin n → _))
    (fun z => Iff.rfl)
  have hRc : IsClosed R := by
    apply closed_relation_over_closed_set hs (k := {p | p.1 = f p.2})
    exact isClosed_eq continuous_fst (hc.comp continuous_snd)
  have hRb : ∃ B : F, ∀ z ∈ R, ∀ i : Fin m, |z (.inr i)| ≤ B := by
    obtain ⟨B, hB⟩ := hB
    refine ⟨B, ?_⟩
    rintro z ⟨x, hx, _⟩ i
    change |(z ∘ Sum.inr) i| ≤ B
    rw [hx]
    exact hB x.val x.property i
  refine ⟨?_, ?_⟩
  · convert closed_projection E ho hRd hRc hRb using 1
    ext z
    symm
    change (∃ y : Fin m → F, ∃ x : s, y = x.val ∧ z = f x) ↔ z ∈ range f
    exact ⟨fun ⟨_, x, _, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x.val, x, rfl, hx.symm⟩⟩
  · choose b hb using image_coordinate_bounded ho hs hB hf hc
    refine ⟨∑ j : Fin n, max 0 (b j), ?_⟩
    rintro _ ⟨x, rfl⟩ j
    exact (hb j x).trans <| (le_max_right 0 (b j)).trans <|
      Finset.single_le_sum (fun i _ => le_max_left 0 (b i)) (Finset.mem_univ j)

theorem definable_extreme_value : extremeValueStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m s f hs hclosed hne hB hf hc
  let g : s → Fin 1 → F := fun x _ => f x
  obtain ⟨hgc, Bg, hgb⟩ :=
    closed_bounded_image E ho hs hclosed hB hf (show Continuous g from continuous_pi fun _ => hc)
  have hg_iff (y : Fin 1 → F) : y ∈ range g ↔ y 0 ∈ range f := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, funext fun j => Fin.eq_zero j ▸ hx⟩
  have hd : Definable₁ E (range f) := by
    apply dCongr (dEx (dPull hf (Sum.swap : Fin m ⊕ Fin 1 → _)))
    intro y
    rw [← hg_iff]
    change y ∈ range g ↔ ∃ z : Fin m → F, ∃ x : s, z = x.val ∧ y = g x
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x, rfl, hx.symm⟩, fun ⟨_, x, _, hx⟩ => ⟨x, hx.symm⟩⟩
  have hfc : IsClosed (range f) := by
    convert hgc.preimage (continuous_pi fun _ : Fin 1 => continuous_id (X := F)) using 1
    ext y
    symm
    exact hg_iff (fun _ => y)
  have hfn : (range f).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨f ⟨x, hx⟩, mem_range_self _⟩
  have hfb (y : F) (hy : y ∈ range f) : |y| ≤ Bg :=
    hgb (fun _ => y) ((hg_iff _).mpr hy) 0
  obtain ⟨a, ha⟩ := exists_isGLB_of_definable E ho hd hfn
    ⟨-Bg, fun y hy => (abs_le.mp (hfb y hy)).1⟩
  obtain ⟨b, hb⟩ := exists_isLUB_of_definable E ho hd hfn
    ⟨Bg, fun y hy => (abs_le.mp (hfb y hy)).2⟩
  have ham : a ∈ range f := hfc.closure_eq ▸ ha.mem_closure hfn
  have hbm : b ∈ range f := hfc.closure_eq ▸ hb.mem_closure hfn
  obtain ⟨p, hp⟩ := ham
  obtain ⟨q, hq⟩ := hbm
  exact ⟨p, q, fun x => ⟨hp.symm ▸ ha.1 (mem_range_self x), hq.symm ▸ hb.1 (mem_range_self x)⟩⟩

private theorem definable_fixed_box {n : ℕ} (l r : Fin n → F) :
    Definable E (openBox l r) :=
  dFiniteAll fun j => dAnd
    (dScalarSection (dLt (.inr 0 : Fin n ⊕ Fin 1) (.inl j)) (l j))
    (dScalarSection (dLt (.inl j : Fin n ⊕ Fin 1) (.inr 0)) (r j))

private theorem isOpen_fixed_box {n : ℕ} (l r : Fin n → F) :
    IsOpen (openBox l r) := by
  rw [show openBox l r = univ.pi (fun j => Ioo (l j) (r j)) from
    ext (fun z => by simp [Specs.JointGeometry.GEO13_OMin.openBox, Set.mem_pi])]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem continuous_inverse_of_closed_bounded : continuousInverseStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n s f hs hclosed hB hf hc hinj
  classical
  let e := Equiv.ofInjective f hinj
  change Continuous e.symm
  apply continuous_iff_continuousAt.mpr
  intro y
  apply (IsEmbedding.tendsto_nhds_iff (f := e.symm) IsEmbedding.subtypeVal).mpr
  change Tendsto (fun y => (e.symm y).val) (𝓝 y) (𝓝 (e.symm y).val)
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨z, hz, hsub⟩ := (nhds_openBox (e.symm y).val).mem_iff.mp hU
  let A := openBox (z ∘ Sum.inl) (z ∘ Sum.inr)
  let S := s \ A
  have hS : Definable E S := dAnd hs (dNot (definable_fixed_box _ _))
  have hSc : IsClosed S := hclosed.inter (isOpen_fixed_box _ _).isClosed_compl
  have hSB : ∃ B : F, ∀ x ∈ S, ∀ i : Fin m, |x i| ≤ B :=
    hB.imp (fun _ h x hx => h x hx.1)
  let emb : S → s := fun x => ⟨x.val, x.property.1⟩
  let g : S → Fin n → F := f ∘ emb
  have hg : DefinableMap E g := by
    apply dCongr (dAnd hf (dPull hS Sum.inl))
    intro t
    change (∃ x : S, t ∘ Sum.inl = x.val ∧ t ∘ Sum.inr = g x) ↔
      (∃ x : s, t ∘ Sum.inl = x.val ∧ t ∘ Sum.inr = f x) ∧ t ∘ Sum.inl ∈ S
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨emb x, hx, he⟩, hx ▸ x.property⟩
    · rintro ⟨⟨x, hx, he⟩, hmem⟩
      let p : S := ⟨t ∘ Sum.inl, hmem⟩
      have hpx : emb p = x := Subtype.ext hx
      exact ⟨p, rfl, by simpa only [g, Function.comp_apply, hpx] using he⟩
  have hgc : Continuous g :=
    hc.comp (continuous_subtype_val.subtype_mk fun x => x.property.1)
  have hgc' := (closed_bounded_image E ho hS hSc hSB hg hgc).1
  have hy : y.val ∉ range g := by
    rintro ⟨x, hx⟩
    have eq : emb x = e.symm y := hinj (hx.trans (Equiv.apply_ofInjective_symm hinj y).symm)
    exact x.property.2 (show (emb x).val ∈ A from eq.symm ▸ hz)
  have hV : (Subtype.val : range f → _) ⁻¹' (range g)ᶜ ∈ 𝓝 y :=
    (hgc'.isOpen_compl.preimage continuous_subtype_val).mem_nhds hy
  filter_upwards [hV] with p hp
  apply hsub
  show (e.symm p).val ∈ A
  by_contra hn
  exact hp ⟨⟨(e.symm p).val, (e.symm p).property, hn⟩, Equiv.apply_ofInjective_symm hinj p⟩

end JointGeometry.GEO13
