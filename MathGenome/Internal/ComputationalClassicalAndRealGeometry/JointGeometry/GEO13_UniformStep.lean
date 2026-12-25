import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniformStep
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RegularFibers
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Set Filter Topology
open Specs.JointGeometry.GEO13_RegularFibers
open Specs.JointGeometry.GEO13_UniformStep

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {E : Expansion.{u,v,w} F} {n : ℕ}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : E.language.Structure F := E.interpretation

open private dCongr dPull dAnd dNot dEx dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private compress compress_mem compress_strictMono ScalarDefinable scalar_coord scalar_div
  scalar_add scalar_const scalar_abs from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private open_box marked_cell from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RegularFibers

private theorem bounded_replacement {A : Set (Fin (n + 1) → F)} (hA : Definable E A) :
    ∃ B : Set (Fin n ⊕ Fin 1 → F), Definable E B ∧
      (∀ x, scalarFiber B x = compress '' {t | Fin.snoc x t ∈ A}) ∧
      ∀ x, scalarFiber B x ⊆ Ioo (-1) 1 := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let k : Fin n ⊕ Fin 1 → (Fin n ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hrel : Definable E {z : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → F |
      z ∘ k ∘ e.symm ∈ A ∧ compress (z (Sum.inr 0)) = z (Sum.inl (Sum.inr 0))} := by
    apply dAnd (dPull hA (k ∘ e.symm))
    have ht := scalar_coord (E := E) (F := F) (Sum.inr 0 : (Fin n ⊕ Fin 1) ⊕ Fin 1)
    have hc : ScalarDefinable E (fun z => compress (z (Sum.inr (0 : Fin 1)))) :=
      scalar_div ht (scalar_add (scalar_const 1) (scalar_abs ht))
    exact hc.ofPred_eq (scalar_coord (Sum.inl (Sum.inr 0)))
  refine ⟨_, dEx hrel, ?_, ?_⟩
  · intro x
    ext s
    change (∃ y : Fin 1 → F, Sum.elim (Sum.elim x (fun _ => s)) y ∘ k ∘ e.symm ∈ A ∧
      compress (y 0) = s) ↔ s ∈ compress '' {t | Fin.snoc x t ∈ A}
    have eq_snoc (y : Fin 1 → F) :
        Sum.elim (Sum.elim x (fun _ => s)) y ∘ k ∘ e.symm = Fin.snoc x (y 0) := by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      rcases i with i | i
      · simp [e, k, show Fin.castAdd 1 i = Fin.castSucc i from rfl]
      · have : i = 0 := Subsingleton.elim _ _
        subst i
        simp [e, k, show Fin.natAdd n (0 : Fin 1) = Fin.last n from rfl]
    constructor
    · rintro ⟨y, hy, hs⟩
      exact ⟨y 0, (show Fin.snoc x (y 0) ∈ A from eq_snoc y ▸ hy), hs⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨fun _ => t, by rw [eq_snoc]; exact ht, rfl⟩
  · intro x s
    rintro ⟨y, _, hy⟩
    change compress (y 0) = s at hy
    rw [← hy]
    exact abs_lt.mp (compress_mem (y 0))

private theorem definable_cardinality {B : Set (Fin n ⊕ Fin 1 → F)} (hB : Definable E B)
    (hfin : ∀ x, (scalarFiber B x).Finite) (k : ℕ) :
    Definable E {x | (scalarFiber B x).ncard = k} := by
  classical
  let T := (Fin n ⊕ Fin k) ⊕ Fin 1
  have hmem : Definable E {z : T → F |
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (fun _ => z (Sum.inr 0)) ∈ B} := by
    apply dCongr (dPull hB (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr))
    intro z
    apply Iff.of_eq
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · have : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  have heq : ∀ i : Fin k, Definable E {z : T → F | z (Sum.inl (Sum.inr i)) = z (Sum.inr 0)} :=
    fun i => (scalar_coord (E := E) (Sum.inl (Sum.inr i))).ofPred_eq (scalar_coord _)
  have hex : Definable E {z : T → F | ∃ i : Fin k, z (Sum.inl (Sum.inr i)) = z (Sum.inr 0)} := by
    exact dCongr (definable_finite_boolean E _ heq).2 (fun z => by
      change _ ↔ z ∈ ⋃ i : Fin k, {z : T → F | z (Sum.inl (Sum.inr i)) = z (Sum.inr 0)}
      rw [mem_iUnion]
      rfl)
  have hall : Definable E {z : Fin n ⊕ Fin k → F | ∀ t,
      t ∈ scalarFiber B (z ∘ Sum.inl) ↔ ∃ i : Fin k, z (Sum.inr i) = t} := by
    have hiff := dAnd (dNot (dAnd hmem (dNot hex))) (dNot (dAnd hex (dNot hmem)))
    have h := (definable_projection E hiff).2
    apply dCongr h
    intro z
    change (∀ t, t ∈ scalarFiber B (z ∘ Sum.inl) ↔ ∃ i : Fin k, z (Sum.inr i) = t) ↔
      ∀ y : Fin 1 → F,
        ¬ (y 0 ∈ scalarFiber B (z ∘ Sum.inl) ∧ ¬ ∃ i : Fin k, z (Sum.inr i) = y 0) ∧
        ¬ ((∃ i : Fin k, z (Sum.inr i) = y 0) ∧ y 0 ∉ scalarFiber B (z ∘ Sum.inl))
    constructor
    · intro ht y
      have := ht (y 0)
      tauto
    · intro hy t
      have := hy (fun _ => t)
      tauto
  have hinj : Definable E {z : Fin n ⊕ Fin k → F | Function.Injective (z ∘ Sum.inr)} := by
    have hpair (i j : Fin k) :
        Definable E {z : Fin n ⊕ Fin k → F | z (Sum.inr i) = z (Sum.inr j) → i = j} := by
      by_cases h : i = j
      · rw [h, show {z : Fin n ⊕ Fin k → F | z (Sum.inr j) = z (Sum.inr j) → j = j} = univ by simp]
        exact Set.definable_univ
      · exact dCongr (dNot ((scalar_coord (E := E) (Sum.inr i)).ofPred_eq
          (scalar_coord (Sum.inr j)))) (fun z => by simp [h])
    exact dFiniteAll (fun i => dFiniteAll (hpair i))
  apply dCongr (dEx (dAnd hinj hall))
  intro x
  symm
  change (∃ y : Fin k → F, Function.Injective y ∧
    ∀ t, t ∈ scalarFiber B x ↔ t ∈ range y) ↔ (scalarFiber B x).ncard = k
  constructor
  · rintro ⟨y, hy, hs⟩
    rw [Set.ext hs, ncard_range_of_injective hy, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro hk
    let s := scalarFiber B x
    let := (hfin x).fintype
    have hcard : Fintype.card s = k := (fintypeCard_eq_ncard s).trans hk
    let e := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_⟩
    intro t
    exact ⟨fun ht => ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
      fun ⟨i, hi⟩ => hi ▸ (e i).property⟩

open private no_definable_cut from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private theorem path_constant_of_definable_levels (ho : IsOMinimal E)
    {B : Set (Fin n ⊕ Fin 1 → F)} (hB : Definable E B)
    (hfin : ∀ x, (scalarFiber B x).Finite)
    {s : Set (Fin n → F)} (hp : DefinablyPathConnected E s)
    (hr : ∀ x ∈ s, RegularFiber B x) :
    ∃ N : ℕ, ∀ x ∈ s, (scalarFiber B x).ncard = N := by
  obtain ⟨x, hx⟩ := hp.1
  refine ⟨(scalarFiber B x).ncard, ?_⟩
  intro y hy
  obtain ⟨γ, hγ, hγs, hγ0, hγ1⟩ := hp.2 x hx y hy
  let S := Icc (0 : F) 1
  let T : Set F := {t | ∃ a : S, a.val = t ∧ (scalarFiber B (γ a)).ncard = (scalarFiber B x).ncard}
  have hT : Definable₁ E T := by
    apply dCongr (dEx (dAnd hγ.2 (dPull (definable_cardinality hB hfin _) Sum.inr)))
    intro z
    change (∃ a : S, a.val = z 0 ∧ _) ↔
      ∃ q : Fin n → F, (∃ a : S, z 0 = a.val ∧ q = γ a) ∧
        (scalarFiber B q).ncard = (scalarFiber B x).ncard
    exact ⟨fun ⟨a, ha, he⟩ => ⟨γ a, ⟨a, ha.symm, rfl⟩, he⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, he⟩ => ⟨a, ha.symm, he⟩⟩
  have ht_iff (a : S) : a.val ∈ T ↔ (scalarFiber B (γ a)).ncard = (scalarFiber B x).ncard := by
    exact ⟨fun ⟨b, hb, he⟩ => (Subtype.ext hb : b = a) ▸ he, fun he => ⟨a, rfl, he⟩⟩
  have hlocal (a : S) : ∀ᶠ b in 𝓝 a,
      (scalarFiber B (γ b)).ncard = (scalarFiber B (γ a)).ncard := by
    obtain ⟨l, r, ha, k, f, _, hinj, hf⟩ := hr (γ a) (hγs a)
    have hcount (b : S) (hb : γ b ∈ openBox l r) : (scalarFiber B (γ b)).ncard = k := by
      rw [hf ⟨γ b, hb⟩, ncard_range_of_injective (hinj ⟨γ b, hb⟩), Nat.card_eq_fintype_card, Fintype.card_fin]
    filter_upwards [(hγ.1.isOpen_preimage _ (open_box l r)).mem_nhds ha] with b hb
    exact (hcount b hb).trans (hcount a ha).symm
  have ht_clopen : IsClopen ((Subtype.val : S → F) ⁻¹' T) := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro a ha
      filter_upwards [hlocal a] with b hb
      exact fun ht => ha ((ht_iff a).mpr (hb.symm.trans ((ht_iff b).mp ht)))
    · apply isOpen_iff_mem_nhds.mpr
      intro a ha
      filter_upwards [hlocal a] with b hb
      exact (ht_iff b).mpr (hb.trans ((ht_iff a).mp ha))
  let a : S := ⟨0, le_rfl, zero_le_one⟩
  let b : S := ⟨1, zero_le_one, le_rfl⟩
  by_contra he
  apply no_definable_cut ho (s := S) (t := T) (by dsimp [S]; infer_instance)
    hT ht_clopen a.property b.property
  · exact (ht_iff a).mpr (by rw [show γ a = x from hγ0])
  · exact fun hb => he (by simpa only [show γ b = y from hγ1] using (ht_iff b).mp hb)

private theorem pullback_fiber_bound {k : ℕ} {s : Set (Fin n → F)}
    (e : (univ : Set (Fin k → F)) ≃ s)
    (he : DefinableMap E (fun x => (e x).val))
    {B : Set (Fin n ⊕ Fin 1 → F)} (hB : Definable E B)
    (hfin : ∀ x, (scalarFiber B x).Finite) (hu : U E (k + 1)) :
    ∃ N : ℕ, ∀ x ∈ s, (scalarFiber B x).ncard ≤ N := by
  let i : Fin k ⊕ Fin n → Fin (k + 1) ⊕ Fin n :=
    Sum.elim (Sum.inl ∘ Fin.castSucc) Sum.inr
  let j : Fin n ⊕ Fin 1 → Fin (k + 1) ⊕ Fin n :=
    Sum.elim Sum.inr (fun _ => Sum.inl (Fin.last k))
  let A : Set (Fin (k + 1) → F) :=
    {z | ∃ y : Fin n → F, Sum.elim z y ∘ i ∈
      {q | ∃ x : (univ : Set (Fin k → F)), q ∘ Sum.inl = x.val ∧ q ∘ Sum.inr = (e x).val}
      ∧ Sum.elim z y ∘ j ∈ B}
  have hA : Definable E A := dEx (dAnd (dPull he i) (dPull hB j))
  have hfib (x : Fin k → F) :
      {t | Fin.snoc x t ∈ A} = scalarFiber B (e ⟨x, mem_univ x⟩).val := by
    ext t
    let z : Fin (k + 1) → F := Fin.snoc x t
    have hsplit (y : Fin n → F) : Sum.elim z y ∘ j = Sum.elim y (fun _ => t) := by
      funext a
      cases a with
      | inl a => rfl
      | inr a => exact @Fin.snoc_last k (fun _ => F) t x
    change (∃ y : Fin n → F, (∃ a : (univ : Set (Fin k → F)),
        Fin.init z = a.val ∧ y = (e a).val) ∧ Sum.elim z y ∘ j ∈ B) ↔ _
    simp only [hsplit, z, Fin.init_snoc]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      have ea : a = ⟨x, mem_univ x⟩ := Subtype.ext ha.symm
      exact ea ▸ h
    · intro hx
      exact ⟨_, ⟨⟨x, mem_univ x⟩, rfl, rfl⟩, hx⟩
  obtain ⟨N, hN⟩ := hu A hA (fun x => hfib x ▸ hfin _)
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
  simpa only [hfib, Subtype.coe_eta, hy] using hN y.val

/-- Uniform finiteness follows from the three induction hypotheses in lower dimensions. -/
theorem uniform_step : uniformStepStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n hn hind
  cases n with
  | zero => omega
  | succ m =>
    have hm : 0 < m := by omega
    obtain ⟨_, hd, hp⟩ := hind m (by omega)
    intro A hA hfin
    obtain ⟨B, hB, hfib, hbounded⟩ := bounded_replacement hA
    have hfinB (x) : (scalarFiber B x).Finite := hfib x ▸ (hfin x).image _
    let R := {x | RegularFiber B x}
    obtain ⟨hR, _, hRd⟩ := regular_fiber_locus E ho hm hd hp B hB hfinB hbounded
    obtain ⟨d, hdef, hcompat⟩ := hd {R} (finite_singleton R)
      (fun s hs => (mem_singleton_iff.mp hs).symm ▸ hR)
    have hcell (c : d.1) : ∃ N : ℕ, ∀ x ∈ c.val.carrier, (scalarFiber B x).ncard ≤ N := by
      obtain ⟨hle, hopen, _⟩ := cell_interior d c
      by_cases he : c.val.dimension = m
      · have hpath := cell_paths E d hdef c
        obtain ⟨z, hz, hzR⟩ := hRd.inter_open_nonempty _ (hopen he) hpath.1
        have hcR : c.val.carrier ⊆ R := marked_cell hcompat (mem_singleton R) c hz hzR
        obtain ⟨N, hN⟩ := path_constant_of_definable_levels ho hB hfinB hpath hcR
        exact ⟨N, fun x hx => (hN x hx).le⟩
      · have hlt : c.val.dimension + 1 < m + 1 := by omega
        obtain ⟨e, _, hei⟩ := cell_power E d hdef c
        exact pullback_fiber_bound e.symm.toEquiv hei hB hfinB (hind _ hlt).1
    choose N hN using hcell
    let : Finite d.1 := (decompositionFinite d).to_subtype
    obtain ⟨M, hM⟩ := (finite_range N).bddAbove
    refine ⟨M, fun x => ?_⟩
    obtain ⟨c, hx, _⟩ := decompositionPartition d x
    have hcard := ncard_image_of_injective {t | Fin.snoc x t ∈ A}
      (compress_strictMono (F := F)).injective
    rw [← hcard, ← hfib]
    exact (hN c x hx).trans (hM (mem_range_self c))

end JointGeometry.GEO13
