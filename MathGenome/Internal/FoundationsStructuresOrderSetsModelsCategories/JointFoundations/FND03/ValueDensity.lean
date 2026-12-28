import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValueDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tame
import Batteries.Tactic.OpenPrivate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
namespace JointFoundations.FND03.ValueDensity
open JointFoundations.FND03.Valued
open private pow_small dense_near from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
open UniformSpace Topology
universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  {A : ValuationSubring K} {B : ValuationSubring F}
  {i : IsValuedEmbedding A B (algebraMap K F)} {p : ℕ} {t : F}

private lemma distinct (h : ValueCoordinate i p t) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {j n : ℤ} (hj : n < j) :
    B.valuation (algebraMap K F a * t ^ j) ≠ B.valuation (algebraMap K F b * t ^ n) := by
  obtain ⟨ht,hi⟩ := h.2.1
  intro e
  let d := (j - n).toNat
  have hd : (d : ℤ) = j - n := Int.toNat_of_nonneg (by omega)
  apply hi d (by omega)
  refine ⟨finiteValue A (Units.mk0 (b/a) (div_ne_zero hb ha)), ?_⟩
  change Valued.valueMap i _ = _
  rw [valueMap_finiteValue]
  change Units.map B.valuation.toMonoidHom _ =
    (Units.map B.valuation.toMonoidHom (Units.mk0 t ht)) ^ d
  apply Units.ext
  change B.valuation (algebraMap K F (b/a)) = B.valuation t ^ d
  rw [map_div₀, map_div₀, ← zpow_natCast, hd, zpow_sub₀ (by simp [ht])]
  simp only [map_mul, map_zpow₀] at e
  rw [div_eq_div_iff (by simp [ha]) (zpow_ne_zero _ (by simp [ht])), mul_comm _ (B.valuation (algebraMap K F a))]
  exact e.symm

private lemma leading (h : ValueCoordinate i p t) (c : ℤ →₀ K) (hc : c ≠ 0) :
    let f := fun j : ℤ => algebraMap K F (c j) * t ^ j
    ∃ n ∈ c.support, B.valuation ((∑ j ∈ c.support, f j) - f n) < B.valuation (f n) ∧
      ∀ j ∈ c.support, j ≠ n → B.valuation (f j) < B.valuation (f n) := by
  intro f
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image c.support (fun j => B.valuation (f j))
    (Finsupp.support_nonempty_iff.mpr hc)
  have hs : ∀ j ∈ c.support, j ≠ n → B.valuation (f j) < B.valuation (f n) := by
    intro j hj hne
    apply lt_of_le_of_ne (hm j hj)
    rcases hne.lt_or_gt with he|he
    · exact (distinct h (Finsupp.mem_support_iff.mp hn) (Finsupp.mem_support_iff.mp hj) he).symm
    · exact distinct h (Finsupp.mem_support_iff.mp hj) (Finsupp.mem_support_iff.mp hn) he
  refine ⟨n,hn,?_,hs⟩
  rw [← Finset.sum_erase_eq_sub hn]
  have hp : 0 < B.valuation (f n) := by
    obtain ⟨ht,_⟩ := h.2.1
    simp [zero_lt_iff, f, Finsupp.mem_support_iff.mp hn]
    exact zpow_ne_zero _ (by simp [ht])
  suffices ∀ s : Finset ℤ, s ⊆ c.support.erase n →
      B.valuation (∑ j ∈ s, f j) < B.valuation (f n) from this _ le_rfl
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hp]
  | @insert a s ha ih =>
    intro sub
    obtain ⟨he,hm'⟩ := Finset.mem_erase.mp (sub (Finset.mem_insert_self a s))
    rw [Finset.sum_insert ha]
    exact (B.valuation.map_add _ _).trans_lt (max_lt (hs a hm' he)
      (ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)))

theorem minimum : Laws.minimum.{u,v} := by
  intro K _ F _ _ A B i p t h c hc
  obtain ⟨n,hn,he,hs⟩ := leading h c hc
  let y := c.sum fun j a => algebraMap K F a * t ^ j
  let z := algebraMap K F (c n) * t ^ n
  change B.valuation (y-z) < B.valuation z at he
  have eq : B.valuation y = B.valuation z := by
    simpa [max_eq_right he.le] using B.valuation.map_add_of_distinct_val he.ne
  refine ⟨n,hn,?_,fun j hj hjn => ?_⟩
  · exact le_antisymm ((value_le_iff B _ _).mpr eq.ge) ((value_le_iff B _ _).mpr eq.le)
  · rw [← not_le, value_le_iff]
    exact (hs j hj hjn).not_ge

private lemma rank (h : ValueCoordinate i p t) : RankOne.IsRankOne (Gamma B) := by
  obtain ⟨ht,hi⟩ := h.2.1
  constructor
  · refine ⟨Valued.finiteValue B (Units.mk0 t ht), 0, fun e => hi 1 one_pos ?_⟩
    rw [one_smul, e]
    exact zero_mem _
  intro H hc hb
  by_contra hu
  have h1 := bot_lt_iff_ne_bot.mpr hb
  have h2 := lt_top_iff_ne_top.mpr hu
  let c : Fin 3 → AddSubgroup (Gamma B) := fun j => if j = 0 then ⊥ else if j = 1 then H else ⊤
  have hs : StrictMono c := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact h1 | exact h2 | exact h1.trans h2 | exact absurd hab (by decide)
  have hc' : ∀ j, Set.OrdConnected (c j : Set (Gamma B)) := by
    intro j
    fin_cases j
    · change Set.OrdConnected ({0} : Set (Gamma B))
      infer_instance
    · exact hc
    · exact Set.ordConnected_univ
  have hh : (2 : ℕ∞) ≤ Valued.valuationRank B :=
    le_iSup_of_le 2 (le_iSup_of_le ⟨c,hs,hc'⟩ le_rfl)
  rw [h.1.2.2.2.2.1] at hh
  exact absurd hh (by norm_num)

private def laurent (K : Type u) [Field K] [Algebra K F] (t : F) (ht : t ≠ 0) :
    Subalgebra K F :=
  (Submodule.span K (Set.range (fun j : ℤ => t ^ j))).toSubalgebra
    (Submodule.subset_span ⟨0,zpow_zero t⟩) (by
      intro x y hx hy
      have hm := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at hm
      refine Submodule.span_mono ?_ hm
      intro a ha
      obtain ⟨_,⟨j,rfl⟩,_,⟨n,rfl⟩,rfl⟩ := Set.mem_mul.mp ha
      exact ⟨j+n,zpow_add₀ ht j n⟩)

private lemma rational_near (h : ValueCoordinate i p t) (x : F) (z : Fˣ) :
    ∃ a ∈ IntermediateField.adjoin K ({t} : Set F), B.valuation (x-a) < B.valuation z := by
  let E := IntermediateField.adjoin K ({t} : Set F)
  let f := algebraMap E F
  let D := B.comap f
  have hh : IsHenselization.{v,v,v} D B := h.2.2
  let : _root_.Valued E B.ValueGroup := Valued.mk' (B.valuation.comap f)
  let g : E →+* Completion E := Completion.coeRingHom
  let w := Valued.v (R := Completion E)
  have he (a : E) : w (g a) = B.valuation (f a) := Valued.valuedCompletion_apply a
  have hg : Valued.IsValuedEmbedding D w.valuationSubring g := by
    intro a b
    rw [hh.2.1 a b]
    change B.valuation (f b) ≤ B.valuation (f a) ↔ _
    rw [← he, ← he]
    exact w.isEquiv_valuation_valuationSubring _ _
  obtain ⟨j,⟨hj,hjg⟩,_⟩ := hh.2.2.2 (Completion E) w.valuationSubring
    (RankOne.hensel (pow_small B (rank h))) g hg
  have near : ∀ᶠ y in 𝓝 (j x), w (y-j x) < w (j z) := by
    apply Valued.mem_nhds.mpr
    exact ⟨Units.mk0 (w.restrict (j z)) (by simp),fun _ hy => w.restrict_lt_iff.mp hy⟩
  have hd : DenseRange g := Completion.denseRange_coe
  obtain ⟨a,ha⟩ := dense_near hd near
  refine ⟨a,a.property,?_⟩
  rw [← hjg, RingHom.comp_apply, w.map_sub_swap, ← map_sub] at ha
  rw [← not_le, ← show Valued.Divides B (x-a) z ↔ B.valuation z ≤ B.valuation (x-a) from Iff.rfl,
    hj, Valued.Divides, ← w.isEquiv_valuation_valuationSubring _ _]
  exact ha.not_ge

private lemma representation {ht : t ≠ 0} {x : F} (hx : x ∈ laurent K t ht) :
    ∃ c : ℤ →₀ K, (c.sum fun j a => algebraMap K F a * t ^ j) = x := by
  change x ∈ Submodule.span K (Set.range fun j : ℤ => t ^ j) at hx
  simpa only [Algebra.smul_def] using Finsupp.mem_span_range_iff_exists_finsupp.mp hx

private lemma geometric (h : ValueCoordinate i p t) {R : Subalgebra K F}
    {r s l : F} (hr : r ∈ R) (hs : s ∈ R) (hl : l ∈ R) (hs0 : s ≠ 0)
    (he : B.valuation (1 - s*l) < 1) (z : Fˣ) :
    ∃ y ∈ R, B.valuation (r/s - y) < B.valuation z := by
  by_cases hz : r/s = 0
  · exact ⟨0,R.zero_mem,by simp [hz,zero_lt_iff]⟩
  let q := 1 - s*l
  have hq : q ∈ R := R.sub_mem R.one_mem (R.mul_mem hs hl)
  have hp : 0 < B.valuation (r/s) := by rw [zero_lt_iff, ne_eq, map_eq_zero]; exact hz
  obtain ⟨n,hn⟩ := pow_small B (rank h) (B.valuation q) (B.valuation z / B.valuation (r/s))
    he (div_ne_zero (by simp) hp.ne')
  let u := ∑ j ∈ Finset.range n, q ^ j
  have hu : u ∈ R := R.sum_mem fun j _ => R.pow_mem hq j
  refine ⟨u * (r*l),R.mul_mem hu (R.mul_mem hr hl),?_⟩
  have eq : r/s - u*(r*l) = q^n * (r/s) := by
    have e : u * (q-1) = q^n - 1 := geom_sum_mul q n
    rw [← sub_add_cancel (q^n) 1, ← e]
    dsimp only [q]
    field_simp
    ring
  rw [eq, map_mul, map_pow]
  exact (lt_div_iff₀ hp).mp hn

private lemma fraction_near (h : ValueCoordinate i p t) (ht : t ≠ 0)
    {x : F} (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) (z : Fˣ) :
    ∃ y ∈ laurent K t ht, B.valuation (x-y) < B.valuation z := by
  let R := laurent K t ht
  have powers (j : ℤ) : t ^ j ∈ R :=
    Submodule.subset_span (Set.mem_range_self (f := fun k : ℤ => t ^ k) j)
  have sub : Algebra.adjoin K ({t} : Set F) ≤ R := by
    apply Algebra.adjoin_le
    rintro _ (rfl : _ = t)
    simpa using powers 1
  obtain ⟨r,hr,s,hs,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases hs0 : s = 0
  · exact ⟨0,R.zero_mem,by simp [hs0,zero_lt_iff]⟩
  obtain ⟨c,hc⟩ := representation (sub hs)
  have cn : c ≠ 0 := by
    rintro rfl
    exact hs0 (by simpa using hc.symm)
  obtain ⟨n,hn,he,_⟩ := leading h c cn
  let m := algebraMap K F (c n) * t ^ n
  change B.valuation ((c.sum fun j a => algebraMap K F a * t ^ j) - m) < B.valuation m at he
  rw [hc] at he
  have hm : m ≠ 0 := mul_ne_zero (by simp [Finsupp.mem_support_iff.mp hn]) (zpow_ne_zero _ ht)
  have hl : m⁻¹ ∈ R := by
    simpa [m, mul_comm] using R.mul_mem (R.algebraMap_mem (c n)⁻¹) (powers (-n))
  refine geometric h (sub hr) (sub hs) hl hs0 ?_ z
  rw [← div_eq_mul_inv, show 1 - s / m = (m-s) / m by rw [sub_div, div_self hm], map_div₀, div_lt_one₀ (by simp [zero_lt_iff,hm]),
    B.valuation.map_sub_swap]
  exact he

theorem density : Laws.density.{u,v} := by
  intro K _ F _ _ A B i p t h x γ
  obtain ⟨ht,_⟩ := h.2.1
  obtain ⟨z,rfl⟩ := finiteValue_surjective B γ
  obtain ⟨a,ha,he⟩ := rational_near h x z
  obtain ⟨y,hy,hf⟩ := fraction_near h ht ha z
  obtain ⟨c,hc⟩ := representation hy
  refine ⟨c,?_⟩
  rw [hc, ← value_unit, ← not_le, value_le_iff]
  apply not_le.mpr
  simpa using (B.valuation.map_add (x-a) (a-y)).trans_lt (max_lt he hf)

end JointFoundations.FND03.ValueDensity
