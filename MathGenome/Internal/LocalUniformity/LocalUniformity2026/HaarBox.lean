import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HaarBox
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupGeometry
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarSubgroupFiltration
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace LocalUniformity.HaarBox

noncomputable section

universe u v

def logLebesgue : HaarBoxSpec.logLebesgueType.{v} :=
  @HaarBoxSpec.logLebesgue.{v}

def unitRegion : HaarBoxSpec.unitRegionType.{v} :=
  @HaarBoxSpec.unitRegion.{v}

def quotientProbability : HaarBoxSpec.quotientProbabilityType.{v} :=
  @HaarBoxSpec.quotientProbability.{v}

private theorem splitCoordinates {d : ℕ}
    (c : (Fin d → ℝ × ℤ) → Fin d → ℝ)
    (hc : ∀ j a b, (∀ i, i < j → a i = b i) → c a j = c b j)
    (x : Fin d → ℝ) :
    ∃! a : Fin d → ℝ × ℤ, ∀ j,
      (a j).1 ∈ Ico (0 : ℝ) 1 ∧ (a j).1 + (a j).2 + c a j = x j := by
  classical
  have hex : ∀ n ≤ d, ∃ a : Fin d → ℝ × ℤ, ∀ j : Fin d, j.val < n →
      (a j).1 ∈ Ico (0 : ℝ) 1 ∧ (a j).1 + (a j).2 + c a j = x j := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ => (0, 0), fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
        intro hn
        obtain ⟨a, ha⟩ := ih (by omega)
        let j : Fin d := ⟨n, hn⟩
        let r := x j - c a j
        let b := Function.update a j (Int.fract r, ⌊r⌋)
        have hbefore : ∀ i : Fin d, i < j → b i = a i := fun i hi =>
          Function.update_of_ne (ne_of_lt hi) _ _
        refine ⟨b, fun i hi => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · have hil : i < j := hlt
          rw [hbefore i hil, hc i b a (fun l hl => hbefore l (hl.trans hil))]
          exact ha i hlt
        · have hij : i = j := Fin.ext heq
          subst i
          rw [hc j b a hbefore]
          change ((Function.update a j (Int.fract r, ⌊r⌋) j).1 ∈ Ico _ _) ∧ _
          simp only [b, Function.update_self]
          refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
          simp only [Int.fract, r]
          ring
  obtain ⟨a, ha⟩ := hex d le_rfl
  refine ⟨a, fun j => ha j j.isLt, fun b hb => ?_⟩
  funext j
  induction j using (InvImage.wf Fin.val Nat.lt_wfRel.wf).induction with
  | h j ih =>
    have hcorr := hc j b a (fun i hi => ih i hi)
    have hj := (hb j).2.trans ((ha j j.isLt).2.symm)
    rw [hcorr, add_left_inj] at hj
    have hz := congrArg Int.floor hj
    rw [Int.floor_add_intCast, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr (hb j).1,
      Int.floor_eq_zero_iff.mpr (ha j j.isLt).1] at hz
    simp only [zero_add] at hz
    exact Prod.ext (by rw [hz, add_left_inj] at hj; exact hj) hz

private theorem coordinateShear_preservesVolume {d : ℕ} (j : Fin d)
    (c : (Fin d → ℝ) → ℝ) (hm : Measurable c)
    (hc : ∀ a b, (∀ i, i ≠ j → a i = b i) → c a = c b) :
    MeasurePreserving (fun t => Function.update t j (t j + c t)) volume volume := by
  classical
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have he : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
      volume_preserving_piFinSuccAbove _ j
    let m (w : Fin n → ℝ) := c (e.symm (0, w))
    have hm' : Measurable m := hm.comp (e.symm.measurable.comp
      (measurable_const.prodMk measurable_id))
    have hskew : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => (p.1, m p.1 + p.2))
        ((volume : Measure (Fin n → ℝ)).prod volume) (volume.prod volume) :=
      (MeasurePreserving.id _).skew_product
        ((hm'.comp measurable_fst).add measurable_snd)
        (Filter.Eventually.of_forall (fun w => Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := volume) (m w)))
    have hh := (he.symm e).comp (Measure.measurePreserving_swap.comp
      (hskew.comp (Measure.measurePreserving_swap.comp he)))
    convert hh using 1
    funext t
    apply e.injective
    simp only [Function.comp_apply, Prod.swap_prod_mk, e.apply_symm_apply]
    have hcorr : c t = m (e t).2 := by
      apply hc
      intro i hi
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [e, Fin.removeNth]
    apply Prod.ext
    · change Function.update t j (t j + c t) j = m (e t).2 + t j
      rw [Function.update_self, hcorr, add_comm]
    · funext i
      change Function.update t j (t j + c t) (j.succAbove i) = t (j.succAbove i)
      exact Function.update_of_ne (j.succAbove_ne i) _ _

/-- A measurable triangular translation of Euclidean coordinates preserves product Lebesgue
measure. Each correction depends only on coordinates of smaller index. -/
theorem triangular_preservesVolume {d : ℕ} (c : (Fin d → ℝ) → Fin d → ℝ)
    (hm : ∀ j, Measurable (fun t => c t j))
    (hc : ∀ j a b, (∀ i, i < j → a i = b i) → c a j = c b j) :
    MeasurePreserving (fun t j => t j + c t j) volume volume := by
  classical
  let shiftFrom (n : ℕ) (t : Fin d → ℝ) (j : Fin d) :=
    if n ≤ (j : ℕ) then t j + c t j else t j
  have hbase : shiftFrom d = id := by
    funext t j
    simp [shiftFrom, Nat.not_le_of_lt j.isLt]
  have hd : MeasurePreserving (shiftFrom d) volume volume := hbase ▸ MeasurePreserving.id _
  suffices h : ∀ n ≤ d, MeasurePreserving (shiftFrom n) volume volume by
    simpa [shiftFrom] using h 0 (Nat.zero_le d)
  refine fun n hn => Nat.decreasingInduction (motive := fun k _ =>
    MeasurePreserving (shiftFrom k) volume volume) ?_ hd hn
  clear n hn
  intro n hn hnext
  let j : Fin d := ⟨n, hn⟩
  have hshear := coordinateShear_preservesVolume j (fun t => c t j) (hm j)
    (fun a b h => hc j a b (fun i hi => h i (ne_of_lt hi)))
  have habove (t : Fin d → ℝ) : c (shiftFrom (n + 1) t) j = c t j := by
    apply hc
    intro i hi
    change i.val < n at hi
    simp [shiftFrom, show ¬n + 1 ≤ i.val by omega]
  convert hshear.comp hnext using 1
  funext t i
  change shiftFrom n t i =
    Function.update (shiftFrom (n + 1) t) j (shiftFrom (n + 1) t j + c (shiftFrom (n + 1) t) j) i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self, habove t]
    simp [shiftFrom, j]
  · have hstep : n ≤ i.val ↔ n + 1 ≤ i.val := by
      have hne : i.val ≠ n := fun he => hi (Fin.ext he)
      omega
    simp [Function.update_of_ne hi, shiftFrom, hstep]

theorem uniqueRepresentatives : HaarBoxSpec.uniqueRepresentativesStatement.{u,v} := by
  classical
  intro N k d M B
  let E := orderedExponential (fun j => B.basis j)
  let ψ := B.orderedChart
  have law := (Basis.triangularChartLaws B).2.2.1
  choose p hp he using law
  let input (a : Fin d → ℝ × ℤ) (q : Bool × Fin d) : ℝ :=
    if q.1 then ((a q.2).2 : ℝ) else (a q.2).1
  let c (a : Fin d → ℝ × ℤ) (j : Fin d) := (p j).eval (input a)
  have hc : ∀ j a b, (∀ i, i < j → a i = b i) → c a j = c b j := by
    intro j a b h
    apply HaarSubgroupGeometry.correctionCongr (fun z hz => (hp j z hz).2)
    intro q hq
    unfold input
    rw [h q.2 hq]
  have hmul (a : Fin d → ℝ × ℤ) (j : Fin d) :
      ψ (E (fun i => (a i).1) * E (fun i => ((a i).2 : ℝ))) j =
        (a j).1 + (a j).2 + c a j := by
    simpa [c, input, E, ψ] using he j (input a)
  have hInt (z : Fin d → ℤ) : E (fun i => (z i : ℝ)) ∈ M.lattice := by
    change E _ ∈ (M.lattice : Set N.G)
    rw [← B.integral]
    exact ⟨z, rfl⟩
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha, unique⟩ := splitCoordinates c hc (ψ g)
  have product : E (fun i => (a i).1) * E (fun i => ((a i).2 : ℝ)) = g := by
    apply ψ.injective
    funext j
    exact (hmul a j).trans (ha j).2
  have eqcoset : (QuotientGroup.mk (E (fun i => (a i).1)) : M.Quotient) =
      QuotientGroup.mk g := by
    apply (QuotientGroup.eq).mpr
    rw [← product, inv_mul_cancel_left]
    exact hInt _
  refine ⟨E (fun i => (a i).1), ⟨⟨_, (fun j _ => (ha j).1), rfl⟩,
    eqcoset⟩, ?_⟩
  rintro y ⟨⟨s, hs, rfl⟩, hcoset⟩
  obtain ⟨z, hz⟩ : (E s)⁻¹ * g ∈ Set.range (fun z : Fin d → ℤ => E (fun i => (z i : ℝ))) := by
    rw [B.integral]
    change (E s)⁻¹ * g ∈ M.lattice
    exact QuotientGroup.eq.mp hcoset
  have hz' : E s * E (fun i => (z i : ℝ)) = g := by
    change E (fun i => (z i : ℝ)) = (E s)⁻¹ * g at hz
    rw [hz, mul_inv_cancel_left]
  have hsz := unique (fun i => (s i, z i)) (fun j =>
    ⟨hs j (Set.mem_univ j), (hmul (fun i => (s i, z i)) j).symm.trans (by rw [hz'])⟩)
  congr 1
  exact funext fun j => congrArg Prod.fst (congrFun hsz j)

/-- Once exponential coordinates are topological coordinates, the algebraic
triangular laws yield the two invariances and the unit mass of the Borel box. -/
private theorem adaptedBox_measure {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) :
    letI : MeasurableSpace N.G := borel N.G
    let μ := HaarBoxSpec.logLebesgue (fun t => N.exp (B.basis.equivFun.symm t))
    let R := HaarBoxSpec.unitRegion (orderedExponential fun j => B.basis j)
    μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant ∧ MeasurableSet R ∧ μ R = 1 ∧
      SigmaFinite μ ∧ StandardBorelSpace N.G := by
  classical
  let : MeasurableSpace N.G := borel N.G
  let : BorelSpace N.G := ⟨rfl⟩
  let E := orderedExponential (fun j => B.basis j)
  let ψ := B.orderedChart
  let F (t : Fin d → ℝ) := N.exp (B.basis.equivFun.symm t)
  have hE : Continuous E := HaarSubgroupGeometry.orderedExponential_continuous _
  have hψ : Continuous ψ := HaarSubgroupGeometry.orderedChart_continuous B
  have Eψ (g : N.G) : E (ψ g) = g := ψ.symm_apply_apply g
  have ψE (t : Fin d → ℝ) : ψ (E t) = t := ψ.apply_symm_apply t
  choose p hp hchart using (Basis.triangularChartLaws B).2.1
  let unitInput (t : Fin d → ℝ) (q : Unit × Fin d) : ℝ := t q.2
  let c (t : Fin d → ℝ) (j : Fin d) := (p j).eval (unitInput t)
  have hchart' (t : Fin d → ℝ) (j : Fin d) : ψ (F t) j = t j + c t j := by
    simpa [F, ψ, c, unitInput] using hchart j (unitInput t)
  have hc (j : Fin d) : Continuous (fun t => c t j) :=
    (p j).continuous_eval.comp (continuous_pi fun q => continuous_apply q.2)
  have hchange : MeasurePreserving (ψ ∘ F) volume volume := by
    convert triangular_preservesVolume c (fun j => (hc j).measurable)
      (fun j a b h => HaarSubgroupGeometry.correctionCongr
        (fun z hz => (hp j z hz).2) (fun q hq => h q.2 hq)) using 1
    exact funext fun t => funext (hchart' t)
  let μ := HaarBoxSpec.logLebesgue F
  have hμ : μ = Measure.map E volume := by
    unfold μ HaarBoxSpec.logLebesgue
    calc
      Measure.map F volume = Measure.map E (Measure.map (ψ ∘ F) volume) := by
        rw [Measure.map_map hE.measurable hchange.measurable]
        congr 1
        exact funext fun t => (Eψ (F t)).symm
      _ = Measure.map E volume := by rw [hchange.map_eq]
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hregion : E '' box = ψ ⁻¹' box := by
    ext g
    exact ⟨fun ⟨t, ht, hg⟩ => by change ψ g ∈ box; rwa [← hg, ψE],
      fun hg => ⟨ψ g, hg, Eψ g⟩⟩
  have hR : MeasurableSet (E '' box) := hregion ▸ (hψ.measurable hbox)
  have hvol : μ (E '' box) = 1 := by
    have hpre : E ⁻¹' (E '' box) = box := preimage_image_eq _ B.bijective.injective
    rw [hμ, Measure.map_apply hE.measurable hR, hpre]
    simp [box, MeasureTheory.volume_pi_pi, Real.volume_Ico]
  choose P hP hmul using (Basis.triangularChartLaws B).2.2.1
  let inp (t s : Fin d → ℝ) (q : Bool × Fin d) : ℝ := if q.1 then s q.2 else t q.2
  have hmul' (t s : Fin d → ℝ) (j : Fin d) :
      ψ (E t * E s) j = t j + s j + (P j).eval (inp t s) := by
    simpa [ψ, E, inp] using hmul j (inp t s)
  have hmLeft (g : N.G) : MeasurePreserving (fun t => ψ (g * E t)) volume volume := by
    let c (t : Fin d → ℝ) (j : Fin d) := ψ g j + (P j).eval (inp (ψ g) t)
    have hm (j : Fin d) : Measurable (fun t => c t j) := by
      apply (continuous_const.add ((P j).continuous_eval.comp (continuous_pi fun q => ?_))).measurable
      by_cases h : q.1 = true
      · simpa [inp, h] using (continuous_apply q.2 : Continuous (fun t : Fin d → ℝ => t q.2))
      · simpa [inp, h] using (continuous_const : Continuous (fun _ : Fin d → ℝ => ψ g q.2))
    have hprefix (j a b) (h : ∀ i, i < j → a i = b i) : c a j = c b j := by
      unfold c
      congr 1
      apply HaarSubgroupGeometry.correctionCongr (fun z hz => (hP j z hz).2)
      intro q hq
      simp [inp, h q.2 hq]
    convert triangular_preservesVolume c hm hprefix using 1
    funext t j
    rw [← Eψ g, hmul']
    unfold c
    ring
  have hmRight (g : N.G) : MeasurePreserving (fun t => ψ (E t * g)) volume volume := by
    let c (t : Fin d → ℝ) (j : Fin d) := ψ g j + (P j).eval (inp t (ψ g))
    have hm (j : Fin d) : Measurable (fun t => c t j) := by
      apply (continuous_const.add ((P j).continuous_eval.comp (continuous_pi fun q => ?_))).measurable
      by_cases h : q.1 = true
      · simpa [inp, h] using (continuous_const : Continuous (fun _ : Fin d → ℝ => ψ g q.2))
      · simpa [inp, h] using (continuous_apply q.2 : Continuous (fun t : Fin d → ℝ => t q.2))
    have hprefix (j a b) (h : ∀ i, i < j → a i = b i) : c a j = c b j := by
      unfold c
      congr 1
      apply HaarSubgroupGeometry.correctionCongr (fun z hz => (hP j z hz).2)
      intro q hq
      simp [inp, h q.2 hq]
    convert triangular_preservesVolume c hm hprefix using 1
    funext t j
    rw [← Eψ g, hmul']
    unfold c
    ring
  let ψh : N.G ≃ₜ (Fin d → ℝ) :=
    ⟨ψ, hψ, hE⟩
  have : PolishSpace N.G := ψh.isClosedEmbedding.polishSpace
  let ψm : N.G ≃ᵐ (Fin d → ℝ) := ψh.toMeasurableEquiv
  have hsf : SigmaFinite μ := by
    rw [hμ]
    exact ψm.symm.sigmaFinite_map
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, hR, hvol, hsf, inferInstance⟩
  · change Measure.map (g * ·) μ = μ
    rw [hμ, Measure.map_map ((continuous_const_mul g).measurable) hE.measurable]
    have h := hmLeft g
    calc
      Measure.map (fun t => g * E t) volume =
          Measure.map E (Measure.map (fun t => ψ (g * E t)) volume) := by
        rw [Measure.map_map hE.measurable h.measurable]
        congr 1
        exact funext fun t => (Eψ (g * E t)).symm
      _ = Measure.map E volume := by rw [h.map_eq]
  · change Measure.map (· * g) μ = μ
    rw [hμ, Measure.map_map ((continuous_mul_const g).measurable) hE.measurable]
    have h := hmRight g
    calc
      Measure.map (fun t => E t * g) volume =
          Measure.map E (Measure.map (fun t => ψ (E t * g)) volume) := by
        rw [Measure.map_map hE.measurable h.measurable]
        congr 1
        exact funext fun t => (Eψ (E t * g)).symm
      _ = Measure.map E volume := by rw [h.map_eq]

private theorem rightFundamentalDomain {G : Type*} [Group G] [MeasurableSpace G]
    {Γ : Subgroup G} {R : Set G} {μ : Measure G} (hR : MeasurableSet R)
    (hrep : HaarBoxSpec.HasUniqueRepresentatives Γ R) :
    IsFundamentalDomain Γ.op R μ := by
  refine IsFundamentalDomain.mk' hR.nullMeasurableSet (fun g => ?_)
  obtain ⟨r, ⟨hr, hqr⟩, hu⟩ := hrep (QuotientGroup.mk g)
  have hmem : g⁻¹ * r ∈ Γ := QuotientGroup.eq.mp hqr.symm
  let γ : Γ.op := ⟨MulOpposite.op (g⁻¹ * r), hmem⟩
  have hγ : γ • g = r := by
    change g * (g⁻¹ * r) = r
    exact mul_inv_cancel_left g r
  refine ⟨γ, by change γ • g ∈ R; rwa [hγ], fun β hβ => ?_⟩
  have hβr := hu (β • g) ⟨hβ, QuotientGroup.eq.mpr (by
    change (g * MulOpposite.unop (β : Gᵐᵒᵖ))⁻¹ * g ∈ Γ
    simpa [mul_inv_rev, mul_assoc] using Γ.inv_mem β.property)⟩
  apply Subtype.ext
  apply MulOpposite.unop_injective
  apply mul_left_cancel (a := g)
  exact hβr.trans hγ.symm

theorem invariantProbability_of_region {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ]
    {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {R : Set G} (hR : MeasurableSet R) (hrep : HaarBoxSpec.HasUniqueRepresentatives Γ R)
    (hvol : μ R = 1) :
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    HaarBoxSpec.IsInvariantProbability Γ (HaarBoxSpec.quotientProbability Γ μ R) := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  let : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  let q : G → G ⧸ Γ := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  have hD : IsFundamentalDomain Γ.op R μ := rightFundamentalDomain hR hrep
  let ν := Measure.map q (μ.restrict R)
  have heq : HaarBoxSpec.quotientProbability Γ μ R = ν := by
    simp [HaarBoxSpec.quotientProbability, ν, q, hvol]
  change HaarBoxSpec.IsInvariantProbability Γ (HaarBoxSpec.quotientProbability Γ μ R)
  rw [heq]
  refine ⟨⟨?_⟩, fun g => ?_⟩
  · change Measure.map q (μ.restrict R) univ = 1
    rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
      hvol]
  · ext A hA
    have hg : Measurable (fun X : G ⧸ Γ => g • X) := (continuous_const_smul _).measurable
    have hg' : Measurable (fun x : G => g * x) := (continuous_const_mul _).measurable
    change Measure.map (fun X : G ⧸ Γ => g • X) (Measure.map q (μ.restrict R)) A =
      Measure.map q (μ.restrict R) A
    rw [Measure.map_apply hg hA, Measure.map_apply hq (hg hA), Measure.map_apply hq hA,
      Measure.restrict_apply (hq (hg hA)), Measure.restrict_apply (hq hA)]
    have hS : MeasurableSet (q ⁻¹' A) := hq hA
    have hpre : q ⁻¹' ((fun X : G ⧸ Γ => g • X) ⁻¹' A) ∩ R =
        (fun x : G => g * x) ⁻¹' (q ⁻¹' A ∩ g • R) := by
      ext x
      change (q (g * x) ∈ A ∧ x ∈ R) ↔ (q (g * x) ∈ A ∧ g * x ∈ g • R)
      change (q (g * x) ∈ A ∧ x ∈ R) ↔ (q (g * x) ∈ A ∧ g • x ∈ g • R)
      rw [smul_mem_smul_set_iff]
    rw [hpre, ← Measure.map_apply hg' (hS.inter (hR.const_smul g)),
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]
    refine (hD.measure_set_eq (hD.smul_of_comm g) hS (fun γ => ?_)).symm
    ext x
    have hγ : q (γ • x) = q x := by
      apply (QuotientGroup.eq).2
      change (x * MulOpposite.unop (γ : Gᵐᵒᵖ))⁻¹ * x ∈ Γ
      simpa [mul_inv_rev, mul_assoc] using Γ.inv_mem γ.property
    change q (γ • x) ∈ A ↔ q x ∈ A
    rw [hγ]

/-- Uniqueness on the coset space follows from uniqueness on the group by
lifting a probability measure to counting measure on each discrete fiber. -/
theorem invariantProbability_unique_of_section {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant] [SigmaFinite μ]
    {R : Set G} (hR : MeasurableSet R) (hrep : HaarBoxSpec.HasUniqueRepresentatives Γ R)
    (hmass : μ R = 1) :
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∀ (r : (G ⧸ Γ) → G), Measurable r →
      (∀ X, r X ∈ R ∧ QuotientGroup.mk (r X) = X) →
      ∀ ν, HaarBoxSpec.IsInvariantProbability Γ ν →
        ν = HaarBoxSpec.quotientProbability Γ μ R := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  let : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  intro r hr hrq ν hν
  have : IsProbabilityMeasure ν := hν.1
  let q : G → G ⧸ Γ := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  let liftMap (γ : Γ) (X : G ⧸ Γ) := r X * (γ : G)
  have hLiftMap (γ : Γ) : Measurable (liftMap γ) := (measurable_mul_const _).comp hr
  have hLiftQ (γ : Γ) (X : G ⧸ Γ) : q (liftMap γ X) = X := by
    calc
      q (liftMap γ X) = q (r X) := (QuotientGroup.eq).mpr (by
        change (r X * (γ : G))⁻¹ * r X ∈ Γ
        simp [mul_inv_rev, mul_assoc])
      _ = X := (hrq X).2
  let lifted := Measure.sum (fun γ : Γ => Measure.map (liftMap γ) ν)
  have hOnRegion (A : Set (G ⧸ Γ)) (hA : MeasurableSet A) : lifted (q ⁻¹' A ∩ R) = ν A := by
    rw [Measure.sum_apply _ ((hq hA).inter hR)]
    rw [tsum_eq_single 1]
    · rw [Measure.map_apply (hLiftMap _) ((hq hA).inter hR)]
      congr 1
      ext X
      simp [liftMap, q, (hrq X).1, (hrq X).2]
    · intro γ hγ
      rw [Measure.map_apply (hLiftMap _) ((hq hA).inter hR)]
      have hempty : (liftMap γ) ⁻¹' (q ⁻¹' A ∩ R) = ∅ := by
        ext X
        simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro _ hmem
        have he := (hrep X).unique ⟨hmem, hLiftQ γ X⟩ (hrq X)
        apply hγ
        exact Subtype.ext (mul_left_cancel (a := r X) (he.trans (mul_one _).symm))
      rw [hempty, measure_empty]
  have hliftedinv : lifted.IsMulLeftInvariant := by
    constructor
    intro g
    ext s hs
    have hg := (continuous_const_mul g).measurable
    rw [Measure.map_apply hg hs]
    let periodize (X : G ⧸ Γ) := ∑' γ : Γ, s.indicator (fun _ => (1 : ℝ≥0∞)) (liftMap γ X)
    have h_int (t : Set G) (ht : MeasurableSet t) :
        lifted t = ∫⁻ X, ∑' γ : Γ, t.indicator (fun _ => (1 : ℝ≥0∞)) (liftMap γ X) ∂ν := by
      rw [Measure.sum_apply _ ht]
      have hmeas (γ : Γ) : AEMeasurable (fun X => t.indicator
          (fun _ => (1 : ℝ≥0∞)) (liftMap γ X)) ν :=
        ((measurable_const.indicator ht).comp (hLiftMap γ)).aemeasurable
      rw [lintegral_tsum hmeas]
      congr 1
      funext γ
      rw [← lintegral_map (measurable_const.indicator ht) (hLiftMap γ),
        lintegral_indicator ht, setLIntegral_one]
    rw [h_int _ (hg hs), h_int _ hs]
    have hperiod : Measurable periodize := Measurable.tsum
      (fun γ => (measurable_const.indicator hs).comp (hLiftMap γ))
    have hsmul : Measurable (fun X : G ⧸ Γ => g • X) := (continuous_const_smul _).measurable
    conv_rhs => rw [← hν.2 g, lintegral_map hperiod hsmul]
    refine lintegral_congr (fun X => ?_)
    let a := r (g • X)
    have hcos : q a = q (g * r X) := by
      calc
        q a = g • X := (hrq _).2
        _ = g • q (r X) := congrArg (g • ·) (hrq X).2.symm
        _ = q (g * r X) := rfl
    let δ : Γ := ⟨a⁻¹ * (g * r X), QuotientGroup.eq.mp hcos⟩
    unfold periodize
    conv_rhs => rw [← (Equiv.mulLeft δ).tsum_eq (fun γ => s.indicator
      (fun _ => (1 : ℝ≥0∞)) (liftMap γ (g • X)))]
    congr 1
    funext γ
    have hprod : liftMap (δ * γ) (g • X) = g * liftMap γ X := by
      change a * ((a⁻¹ * (g * r X)) * (γ : G)) = g * (r X * (γ : G))
      simp [← mul_assoc]
    rw [show (Equiv.mulLeft δ) γ = δ * γ by rfl, hprod]
    rfl
  have hliftedmass : lifted R = 1 := by
    simpa using hOnRegion univ MeasurableSet.univ
  have hliftedσ : SigmaFinite lifted := by
    let C (γ : Γ) : Set G := (fun x => x * (γ : G)) '' R
    have hC (γ : Γ) : MeasurableSet (C γ) := by
      have heq : C γ = (fun x => x * (γ : G)⁻¹) ⁻¹' R := by
        ext x
        exact ⟨fun ⟨y, hy, hxy⟩ => by
          change x * (γ : G)⁻¹ ∈ R
          rw [← hxy, mul_inv_cancel_right]
          exact hy,
          fun hx => ⟨x * (γ : G)⁻¹, hx, inv_mul_cancel_right x (γ : G)⟩⟩
      rw [heq]
      exact (measurable_mul_const _) hR
    refine Measure.sigmaFinite_of_countable (S := Set.range C)
      (Set.countable_range C) (fun S ⟨γ, hγ⟩ => ?_) ?_
    · subst S
      rw [Measure.sum_apply _ (hC γ), tsum_eq_single γ]
      · rw [Measure.map_apply (hLiftMap _) (hC γ)]
        exact measure_lt_top _ _
      · intro η hη
        rw [Measure.map_apply (hLiftMap _) (hC γ)]
        have hempty : liftMap η ⁻¹' C γ = ∅ := by
          ext X
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨y, hy, hxy⟩
          have hqy : q y = X := by
            rw [← hLiftQ η X, ← hxy]
            exact QuotientGroup.eq.mpr (by simp)
          have hyr := (hrep X).unique ⟨hy, hqy⟩ (hrq X)
          apply hη
          apply Subtype.ext
          apply mul_left_cancel (a := r X)
          simpa [hyr, liftMap] using hxy.symm
        rw [hempty, measure_empty]
    · ext x
      simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
      have heq : (q (r (q x))) = q x := (hrq _).2
      refine ⟨⟨_, QuotientGroup.eq.mp heq⟩, r (q x), (hrq _).1, ?_⟩
      exact mul_inv_cancel_left _ _
  let : lifted.IsMulLeftInvariant := hliftedinv
  let : SigmaFinite lifted := hliftedσ
  have hμlifted : lifted = μ := by
    rw [measure_eq_div_smul lifted μ (s := R) (by simp [hmass]) (by simp [hmass]),
      hliftedmass, hmass]
    simp
  ext A hA
  rw [HaarBoxSpec.quotientProbability, hmass, inv_one, one_smul,
    Measure.map_apply hq hA, Measure.restrict_apply (hq hA)]
  rw [← hμlifted, hOnRegion A hA]

private theorem measurableSection {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace G]
    (Γ : Subgroup G) [T1Space (G ⧸ Γ)] [SecondCountableTopology (G ⧸ Γ)]
    {R : Set G} (hR : MeasurableSet R) (hrep : HaarBoxSpec.HasUniqueRepresentatives Γ R) :
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∃ r : (G ⧸ Γ) → G, Measurable r ∧ ∀ X, r X ∈ R ∧ QuotientGroup.mk (r X) = X := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  let : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  let : StandardBorelSpace R := hR.standardBorel
  let q : R → G ⧸ Γ := fun x => QuotientGroup.mk (x : G)
  have hbij : Function.Bijective q := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact (hrep (q x)).unique ⟨x.property, rfl⟩ ⟨y.property, h.symm⟩
    · intro X
      obtain ⟨x, hx, _⟩ := hrep X
      exact ⟨⟨x, hx.1⟩, hx.2⟩
  have hq : Measurable q :=
    QuotientGroup.continuous_mk.measurable.comp measurable_subtype_coe
  have hqe : MeasurableEmbedding q := hq.measurableEmbedding hbij.injective
  let e := Equiv.ofBijective q hbij
  have he : Measurable e.symm := by
    intro A hA
    have h : e.symm ⁻¹' A = q '' A := by
      ext X
      constructor
      · intro hh
        exact ⟨e.symm X, hh, e.apply_symm_apply X⟩
      · rintro ⟨x, hx, rfl⟩
        change e.symm (e x) ∈ A
        rwa [e.symm_apply_apply]
    rw [h]
    exact hqe.measurableSet_image.mpr hA
  exact ⟨fun X => (e.symm X : G), measurable_subtype_coe.comp he,
    fun X => ⟨(e.symm X).property, e.apply_symm_apply X⟩⟩

theorem adaptedHaarBox : HaarBoxSpec.adaptedHaarBoxStatement.{u,v} := by
  intro N k d M B
  let : MeasurableSpace N.G := borel N.G
  let : BorelSpace N.G := ⟨rfl⟩
  let μ := HaarBoxSpec.logLebesgue (fun t => N.exp (B.basis.equivFun.symm t))
  obtain ⟨hleft, hright, hR, hmass, hσ, hstan⟩ := adaptedBox_measure B
  let : μ.IsMulLeftInvariant := hleft
  let : μ.IsMulRightInvariant := hright
  let : SigmaFinite μ := hσ
  let : StandardBorelSpace N.G := hstan
  let : DiscreteTopology M.lattice := M.isLattice.1
  have : Countable M.lattice := countable_of_Lindelof_of_discrete
  have : T1Space M.Quotient := QuotientGroup.t1Space_iff.mpr Subgroup.isClosed_of_discreteTopology
  have hrep := uniqueRepresentatives B
  obtain ⟨r, hr, hrq⟩ := measurableSection M.lattice hR hrep
  exact ⟨hleft, hright, hR, hrep, hmass,
    invariantProbability_of_region M.lattice hR hrep hmass,
    invariantProbability_unique_of_section M.lattice hR hrep hmass r hr hrq⟩

private theorem map_invariantProbability {G K : Type*} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalGroup G] [IsTopologicalGroup K]
    (Γ : Subgroup G) (Δ : Subgroup K) (f : G ≃* K)
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    [MeasurableSpace (K ⧸ Δ)] [BorelSpace (K ⧸ Δ)]
    {F : (G ⧸ Γ) → K ⧸ Δ} (hF : Measurable F)
    (hcomm : ∀ g q, F (g • q) = f g • F q)
    {ν : Measure (G ⧸ Γ)} (hν : HaarBoxSpec.IsInvariantProbability Γ ν) :
    HaarBoxSpec.IsInvariantProbability Δ (Measure.map F ν) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hν.1, fun k => ?_⟩
  obtain ⟨g, rfl⟩ := f.surjective k
  have hg : Measurable (fun q : G ⧸ Γ => g • q) := (continuous_const_smul _).measurable
  have hfg : Measurable (fun q : K ⧸ Δ => f g • q) := (continuous_const_smul _).measurable
  rw [Measure.map_map hfg hF,
    ← (show F ∘ (fun q => g • q) = (fun q => f g • q) ∘ F from funext (hcomm g)),
    ← Measure.map_map hF hg, hν.2 g]

theorem automorphismInvariance : HaarBoxSpec.automorphismInvarianceStatement.{v} := by
  intro G _ _ _ Γ a ha hΓ ν hν uniq
  let f : (G ⧸ Γ) → G ⧸ Γ :=
    Quotient.map' a (fun x y h => by
      rw [QuotientGroup.leftRel_apply] at h
      rw [QuotientGroup.leftRel_apply]
      rw [← map_inv, ← map_mul, hΓ]
      exact h)
  have hmk (x : G) : f (QuotientGroup.mk x) = QuotientGroup.mk (a x) := rfl
  have hf : Continuous f :=
    (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr (QuotientGroup.continuous_mk.comp ha)
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  let : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  have hmf : Measurable f := hf.measurable
  have hcomm (g : G) (q : G ⧸ Γ) : f (g • q) = a g • f q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (a (g * x)) = QuotientGroup.mk (a g * a x)
    rw [map_mul]
  exact ⟨f, hf, hmk, hmf, uniq _ (map_invariantProbability Γ Γ a hmf hcomm hν)⟩

theorem conjugation_preserves_probability {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) (g : G)
    (hg : ∀ x, g * x * g⁻¹ ∈ Γ ↔ x ∈ Γ) :
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∀ ν, HaarBoxSpec.IsInvariantProbability Γ ν →
      (∀ ν', HaarBoxSpec.IsInvariantProbability Γ ν' → ν' = ν) →
      ∃ f : (G ⧸ Γ) → G ⧸ Γ,
        Continuous f ∧
        (∀ x : G, f (QuotientGroup.mk x) = QuotientGroup.mk (g * x * g⁻¹)) ∧
        MeasurePreserving f ν ν := by
  exact automorphismInvariance Γ (MulAut.conj g)
    ((continuous_mul_const g⁻¹).comp (continuous_const_mul g))
    hg

/-- A lattice element normalizing a subgroup preserves the probability on the
subgroup quotient by the intersection lattice. -/
theorem subgroup_conjugation_preserves_probability {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ H : Subgroup G) (γ : Γ)
    (hγ : (γ : G) ∈ Subgroup.normalizer H) :
    letI : MeasurableSpace (H ⧸ Γ.subgroupOf H) := borel (H ⧸ Γ.subgroupOf H)
    ∀ ν, HaarBoxSpec.IsInvariantProbability (Γ.subgroupOf H) ν →
      (∀ ν', HaarBoxSpec.IsInvariantProbability (Γ.subgroupOf H) ν' → ν' = ν) →
      ∃ F : (H ⧸ Γ.subgroupOf H) → (H ⧸ Γ.subgroupOf H),
        Continuous F ∧
        (∀ (x : H) (hx : (γ : G) * (x : G) * (γ : G)⁻¹ ∈ H),
          F (QuotientGroup.mk x) = QuotientGroup.mk (⟨_, hx⟩ : H)) ∧
        MeasurePreserving F ν ν := by
  intro ν hν hunique
  let a := MulAut.conj (γ : G)
  have hH : H.map a.toMonoidHom = H := Subgroup.mem_normalizer_iff_map_conj_eq.mp hγ
  let aH := (a.subgroupMap H).trans (MulEquiv.subgroupCongr hH)
  have haH (x : H) : (aH x : G) = (γ : G) * (x : G) * (γ : G)⁻¹ := rfl
  have hcont : Continuous aH :=
    ((continuous_mul_const (γ : G)⁻¹).comp
      ((continuous_const_mul (γ : G)).comp continuous_subtype_val)).subtype_mk _
  have hΔ (x : H) : aH x ∈ Γ.subgroupOf H ↔ x ∈ Γ.subgroupOf H := by
    change (aH x : G) ∈ Γ ↔ (x : G) ∈ Γ
    rw [haH]
    refine ⟨fun hx => ?_, fun hx => Γ.mul_mem (Γ.mul_mem γ.property hx) (Γ.inv_mem γ.property)⟩
    have hy := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem γ.property) hx) γ.property
    rwa [← mul_assoc (γ : G)⁻¹ ((γ : G) * (x : G)), inv_mul_cancel_left,
      inv_mul_cancel_right] at hy
  obtain ⟨F, hF, hmk, hmeasure⟩ :=
    automorphismInvariance (Γ.subgroupOf H) aH hcont hΔ ν hν hunique
  refine ⟨F, hF, fun x hx => ?_, hmeasure⟩
  rw [hmk]
  exact congrArg QuotientGroup.mk (Subtype.ext (haH x))

/-- A multiplicative homeomorphism induces a homeomorphism of the coset spaces. -/
private def quotientHomeomorph {G K : Type*} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] (Δ : Subgroup K)
    (f : G ≃* K) (hf : Continuous f) (hfInv : Continuous f.symm) :
    (G ⧸ Δ.comap f.toMonoidHom) ≃ₜ (K ⧸ Δ) := by
  let F : (G ⧸ Δ.comap f.toMonoidHom) ≃ (K ⧸ Δ) :=
    Quotient.congr f.toEquiv (fun x y => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change f (x⁻¹ * y) ∈ Δ ↔ (f x)⁻¹ * f y ∈ Δ
      rw [map_mul, map_inv])
  refine ⟨F, (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_,
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_⟩
  · exact QuotientGroup.continuous_mk.comp hf
  · exact QuotientGroup.continuous_mk.comp hfInv

/-- Transport the logarithmic measure, the region and the invariant quotient
probability along a multiplicative homeomorphism. -/
private theorem map_haarBoxLaws {G K : Type*} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalGroup G] [IsTopologicalGroup K]
    (Δ : Subgroup K) (f : G ≃* K) (hf : Continuous f) (hfInv : Continuous f.symm)
    {d : ℕ} {expChart orderedChartInv : (Fin d → ℝ) → G} (hExpChart : Continuous expChart)
    (h : HaarBoxSpec.HaarBoxLaws (Δ.comap f.toMonoidHom) expChart orderedChartInv) :
    HaarBoxSpec.HaarBoxLaws Δ (f ∘ expChart) (f ∘ orderedChartInv) := by
  let Γ := Δ.comap f.toMonoidHom
  let : MeasurableSpace G := borel G
  let : MeasurableSpace K := borel K
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  let : MeasurableSpace (K ⧸ Δ) := borel (K ⧸ Δ)
  let : BorelSpace G := ⟨rfl⟩
  let : BorelSpace K := ⟨rfl⟩
  let : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  let : BorelSpace (K ⧸ Δ) := ⟨rfl⟩
  let e : G ≃ᵐ K := (⟨f.toEquiv, hf, hfInv⟩ : G ≃ₜ K).toMeasurableEquiv
  let Q := (quotientHomeomorph Δ f hf hfInv).toMeasurableEquiv
  let R := HaarBoxSpec.unitRegion orderedChartInv
  let R' := HaarBoxSpec.unitRegion (f ∘ orderedChartInv)
  let μ := HaarBoxSpec.logLebesgue expChart
  let μ' := HaarBoxSpec.logLebesgue (f ∘ expChart)
  let ν := HaarBoxSpec.quotientProbability Γ μ R
  let ν' := HaarBoxSpec.quotientProbability Δ μ' R'
  change μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant ∧ MeasurableSet R ∧
    HaarBoxSpec.HasUniqueRepresentatives Γ R ∧ μ R = 1 ∧
    HaarBoxSpec.IsInvariantProbability Γ ν ∧
    (∀ ξ, HaarBoxSpec.IsInvariantProbability Γ ξ → ξ = ν) at h
  obtain ⟨hleft, hright, hR, hrep, hmass, hν, hunique⟩ := h
  have hμ : μ' = Measure.map f μ :=
    (Measure.map_map hf.measurable hExpChart.measurable).symm
  have hImage : R' = f '' R := by
    simp only [R', R, HaarBoxSpec.unitRegion, Set.image_image]
    rfl
  have hR' : MeasurableSet R' := hImage ▸ e.measurableSet_image.mpr hR
  have hPreimage : f ⁻¹' R' = R := by rw [hImage, f.injective.preimage_image]
  have hmass' : μ' R' = 1 := by
    rw [hμ, Measure.map_apply hf.measurable hR', hPreimage, hmass]
  have hQ_mk (x : G) : Q (QuotientGroup.mk x) = QuotientGroup.mk (f x) := rfl
  have hQ_smul (g : G) (q : G ⧸ Γ) : Q (g • q) = f g • Q q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change (QuotientGroup.mk (f (g * x)) : K ⧸ Δ) = QuotientGroup.mk (f g * f x)
    rw [map_mul]
  have hQ_symm_smul (k : K) (q : K ⧸ Δ) : Q.symm (k • q) = f.symm k • Q.symm q := by
    apply Q.injective
    rw [hQ_smul, Q.apply_symm_apply, Q.apply_symm_apply, f.apply_symm_apply]
  have hν' : ν' = Measure.map Q ν := by
    have hq : Measurable (QuotientGroup.mk : G → G ⧸ Γ) :=
      QuotientGroup.continuous_mk.measurable
    have hq' : Measurable (QuotientGroup.mk : K → K ⧸ Δ) :=
      QuotientGroup.continuous_mk.measurable
    have hrestrict := e.restrict_map μ R'
    change (Measure.map f μ).restrict R' = Measure.map f (μ.restrict (f ⁻¹' R')) at hrestrict
    change HaarBoxSpec.quotientProbability Δ μ' R' =
      Measure.map Q (HaarBoxSpec.quotientProbability Γ μ R)
    rw [HaarBoxSpec.quotientProbability, hmass', inv_one, one_smul,
      HaarBoxSpec.quotientProbability, hmass, inv_one, one_smul,
      hμ, hrestrict, hPreimage, Measure.map_map hq' hf.measurable, Measure.map_map Q.measurable hq]
    rfl
  change μ'.IsMulLeftInvariant ∧ μ'.IsMulRightInvariant ∧ MeasurableSet R' ∧
    HaarBoxSpec.HasUniqueRepresentatives Δ R' ∧ μ' R' = 1 ∧
    HaarBoxSpec.IsInvariantProbability Δ ν' ∧
    (∀ ξ, HaarBoxSpec.IsInvariantProbability Δ ξ → ξ = ν')
  refine ⟨?_, ?_, hR', ?_, hmass', ?_, ?_⟩
  · rw [hμ]
    have := hleft
    exact isMulLeftInvariant_map f.toMonoidHom.toMulHom hf.measurable f.surjective
  · rw [hμ]
    constructor
    intro k
    obtain ⟨g, rfl⟩ := f.surjective k
    rw [Measure.map_map (continuous_mul_const _).measurable hf.measurable,
      show (· * f g) ∘ f = f ∘ (· * g) from funext (fun x => (map_mul f x g).symm),
      ← Measure.map_map hf.measurable (continuous_mul_const _).measurable,
      hright.map_mul_right_eq_self]
  · intro q
    obtain ⟨p, rfl⟩ := Q.surjective q
    obtain ⟨x, ⟨hx, hxq⟩, huniq⟩ := hrep p
    refine ⟨f x, ⟨hImage ▸ mem_image_of_mem f hx, ?_⟩, ?_⟩
    · rw [← hQ_mk, hxq]
    · rintro y ⟨hy, hyq⟩
      rw [hImage] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact congrArg f (huniq z ⟨hz, Q.injective (by rwa [hQ_mk])⟩)
  · rw [hν']
    exact map_invariantProbability Γ Δ f Q.measurable hQ_smul hν
  · intro ξ hξ
    have hp := map_invariantProbability Δ Γ f.symm Q.symm.measurable hQ_symm_smul hξ
    calc
      ξ = Measure.map Q (Measure.map Q.symm ξ) := (Q.map_map_symm).symm
      _ = ν' := by rw [hunique _ hp, hν']

theorem rationalSubgroupHaarBox : HaarBoxSpec.rationalSubgroupHaarBoxStatement.{u,v} := by
  intro N k M H hH
  obtain ⟨S, N_H, f, A, M_H, hS, hf, hfInv, hexp, hlattice, _⟩ :=
    HaarSubgroupFiltration.intrinsicFiltration M H hH
  obtain ⟨d, ⟨B⟩⟩ := Basis.adaptedIntegralBasis N_H k M_H
  obtain ⟨hExp, hLog, hLeft, hRight⟩ := HaarSubgroupGeometry.exponential_topology B
  let Y := B.basis.map A
  let fHomeo : N_H.G ≃ₜ H := ⟨f.toEquiv, hf, hfInv⟩
  let expHomeo : N_H.Algebra ≃ₜ N_H.G :=
    ⟨⟨N_H.exp, N_H.log, hLeft, hRight⟩, hExp, hLog⟩
  let logCoordinates : (Fin d → ℝ) ≃ₜ N_H.G :=
    B.basis.equivFun.symm.toContinuousLinearEquiv.toHomeomorph.trans expHomeo
  let orderedCoordinates : (Fin d → ℝ) ≃ₜ N_H.G :=
    ⟨B.orderedChart.symm, HaarSubgroupGeometry.orderedExponential_continuous _,
      HaarSubgroupGeometry.orderedChart_continuous B⟩
  refine ⟨S, d, Y, logCoordinates.trans fHomeo, orderedCoordinates.trans fHomeo, hS, ?_, ?_, ?_, ?_⟩
  · intro t
    change (f (N_H.exp (B.basis.equivFun.symm t)) : N.G) =
      N.exp (Y.equivFun.symm t : S)
    rw [hexp]
    rfl
  · intro t
    let f' : N_H.G →* N.G := H.subtype.comp f.toMonoidHom
    change f' (orderedExponential (fun j => B.basis j) t) =
      orderedExponential (fun j => (Y j : N.Algebra)) t
    unfold orderedExponential
    rw [map_list_prod, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext j
    change (f (N_H.exp (t j • B.basis j)) : N.G) = N.exp (t j • (Y j : N.Algebra))
    rw [hexp, map_smul]
    rfl
  · change Set.range (f ∘ fun z : Fin d → ℤ =>
      orderedExponential (fun j => B.basis j) (fun j => (z j : ℝ))) = (M.lattice.subgroupOf H : Set H)
    rw [Set.range_comp, B.integral, hlattice]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨f.symm y, by simpa using hy, f.apply_symm_apply y⟩⟩
  · have h := adaptedHaarBox B
    rw [hlattice] at h
    exact map_haarBoxLaws (M.lattice.subgroupOf H) f hf hfInv logCoordinates.continuous h

end

end LocalUniformity.HaarBox
