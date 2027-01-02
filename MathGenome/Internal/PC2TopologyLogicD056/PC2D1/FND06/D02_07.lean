import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Tickets
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hypersmooth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_06
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace PC2D1.FND06.D02_07
open MeasureTheory Filter Tickets Set
open scoped Classical ENNReal
open private totalize from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_06
open private sumM from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Tickets
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem uniform (E : Setoid X) (h : Hyperfinite E) :
    ∃ p, Reiter E.r p := by
  obtain ⟨F, hm, hb, hf, hu⟩ := h
  let w (n : ℕ) (x z : X) : ℝ := if (F n).r x z then 1 else 0
  let d (n : ℕ) (x : X) := ∑' z, w n x z
  have mw (n) : Measurable (Function.uncurry (w n)) :=
    Measurable.ite (hb n) measurable_const measurable_const
  have sw (n x z) (hz : w n x z ≠ 0) : (F n).r x z := by
    by_contra he
    simp [w, he] at hz
  have md (n) : Measurable (d n) := by
    obtain ⟨g, hg⟩ := totalize (F n).r (F n).iseqv (hb n) fun x => (hf n x).countable
    exact sumM (E := (F n).r) (g := g) hg (w n) (mw n) (sw n)
  have nn (n x z) : 0 ≤ w n x z := by unfold w; split <;> norm_num
  refine ⟨fun n x z => w n x z / d n x, fun n => (mw n).div ((md n).comp measurable_fst),
    fun n x z => div_nonneg (nn n x z) (tsum_nonneg (nn n x)), ?_, ?_, ?_⟩
  · intro n x z hz
    exact (hu x z).mpr ⟨n, sw n x z (fun he => hz (by simp only [he, zero_div]))⟩
  · intro n x
    have hs : Summable (w n x) :=
      summable_of_ne_finset_zero (s := (hf n x).toFinset) fun z hz =>
        by_contra fun hn => hz ((hf n x).mem_toFinset.mpr (sw n x z hn))
    have hd : 0 < d n x := lt_of_lt_of_le (by simp [w] : 0 < w n x x)
      (hs.le_tsum x (fun j _ => nn n x j))
    have hsum : HasSum (w n x) (d n x) := hs.hasSum
    simpa only [div_eq_mul_inv, mul_inv_cancel₀ hd.ne'] using hsum.mul_right (d n x)⁻¹
  · intro x y he
    obtain ⟨k,hk⟩ := (hu x y).mp he
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have hxy := Setoid.le_def.mp (hm hn) hk
    have hw : w n x = w n y := by
      funext z
      have iff' : (F n).r x z ↔ (F n).r y z :=
        ⟨(F n).iseqv.trans ((F n).iseqv.symm hxy), (F n).iseqv.trans hxy⟩
      simp only [w, iff']
    simp [l1, d, hw]


private theorem agreement (μ : Measure X) [IsProbabilityMeasure μ]
    (E : Setoid X) (hb : MeasurableSet {p : X × X | E.r p.1 p.2})
    (hc : ∀ x, {y | E.r x y}.Countable)
    (p : ℕ → X → X → ℝ) (hp : Reiter E.r p) :
    ∃ s : ℕ → X → X, (∀ n, Measurable (s n)) ∧ (∀ n x, E.r x (s n x)) ∧
      ∀ᵐ x ∂μ, ∀ y, E.r x y → ∀ᶠ n in atTop, s n x = s n y := by
  obtain ⟨g,hg⟩ := totalize E.r E.iseqv hb hc
  obtain ⟨s,ms,es,hs⟩ := Tickets.selectors μ E.r E.iseqv g hg p hp
  have hi (i : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, s n x = s n (g i x) := by
    let U (n : ℕ) := {x | i < n ∧ s n x ≠ s n (g i x)}
    have bound (n : ℕ) : μ.real (U n) ≤ (2 : ℝ)⁻¹ ^ n := by
      by_cases h : i < n
      · simpa [U,h] using (hs n i h).le
      · simp [U,h]
    have summ : Summable (fun n => μ.real (U n)) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) bound
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have fin : ∑' n, μ (U n) ≠ ∞ := by
      have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) summ
      simp only [ofReal_measureReal (measure_ne_top μ _)] at eq
      rw [← eq]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem fin] with x hx
    filter_upwards [hx, eventually_gt_atTop i] with n hn h
    exact by_contra fun ne => hn ⟨h,ne⟩
  refine ⟨s,ms,es,?_⟩
  filter_upwards [ae_all_iff.mpr hi] with x hx
  intro y he
  obtain ⟨i,rfl⟩ := (hg.2 x y).mp he
  exact hx i

private theorem tails {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid X) (hb : MeasurableSet {p : X × X | E.r p.1 p.2})
    (hc : ∀ x, {y | E.r x y}.Countable)
    (s : ℕ → X → Y) (ms : ∀ n, Measurable (s n))
    (eq : ∀ x y, E.r x y ↔ ∀ᶠ n in atTop, s n x = s n y) : Hyperfinite E := by
  let f (k : ℕ) (x : X) (i : ℕ) := s (k+i) x
  have mf (k) : Measurable (f k) := Measurable.of_eval fun i => ms (k+i)
  apply Hypersmooth.hyperfinite_of_hypersmooth E hb hc
  refine ⟨fun k => Setoid.ker (f k), ?_, fun k =>
    measurableSet_eq_fun ((mf k).comp measurable_fst) ((mf k).comp measurable_snd),
    fun k => C04_01.smooth_of_invariant _ (f k) (mf k) (fun _ _ => Iff.rfl), ?_⟩
  · intro a b hab
    apply Setoid.le_def.mpr
    intro x y h
    change f a x = f a y at h
    change f b x = f b y
    funext i
    simpa [f, ← Nat.add_assoc, Nat.add_sub_of_le hab] using congrFun h (b-a+i)
  · intro x y
    rw [eq, eventually_atTop]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k, show f k x = f k y from funext fun i => hk (k+i) (Nat.le_add_right k i)⟩
    · rintro ⟨k,hk⟩
      change f k x = f k y at hk
      exact ⟨k,fun n hn => by simpa [f,Nat.add_sub_of_le hn] using congrFun hk (n-k)⟩

theorem modNull : Expected.modNull.{u} := by
  intro X m std μ prob E hb hc
  have borel (S : Set X) : MeasurableSet {q : S × S | E.r q.1.val q.2.val} :=
    hb.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))
  have count (S : Set X) (x : S) : {y : S | E.r x.val y.val}.Countable :=
    (hc x.val).preimage (f := fun y : S => y.val) Subtype.val_injective
  constructor
  · rintro ⟨A,ma,ha,p,hp⟩
    let := ma.standardBorel
    let ν : Measure A := Measure.comap Subtype.val μ
    haveI : IsProbabilityMeasure ν := by
      constructor
      change Measure.comap (fun x : A => x.val) μ univ = 1
      rw [comap_subtype_coe_apply ma, image_univ, Subtype.range_coe, ha]
    let R := Setoid.comap (fun x : A => x.val) E
    obtain ⟨s,ms,es,hs⟩ := agreement ν R (borel A) (count A) p hp
    obtain ⟨N,sub,mn,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hs)
    let B : Set X := Subtype.val '' (Nᶜ : Set A)
    have mb : MeasurableSet B := (MeasurableEmbedding.subtype_coe ma).measurableSet_image' mn.compl
    have full : μ B = 1 := by
      rw [show μ B = ν Nᶜ from (comap_subtype_coe_apply ma μ Nᶜ).symm]
      exact (prob_compl_eq_one_iff mn).mpr hn
    refine ⟨B,mb,full,?_⟩
    let := mb.standardBorel
    have ba : B ⊆ A := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    let j : B → A := fun x => ⟨x.val,ba x.property⟩
    have mj : Measurable j := measurable_subtype_coe.subtype_mk
    apply tails _ (borel B) (count B) (fun n x => s n (j x)) (fun n => (ms n).comp mj)
    intro x y
    change R.r (j x) (j y) ↔ _
    constructor
    · have good : j x ∉ N := by
        obtain ⟨z,hz,he⟩ := x.property
        rw [show j x = z from Subtype.ext he.symm]
        exact hz
      exact fun h => (not_not.mp (mt (@sub (j x)) good)) (j y) h
    · intro h
      obtain ⟨n,hn'⟩ := h.exists
      have rel := es n (j x)
      change s n (j x) = s n (j y) at hn'
      rw [hn'] at rel
      exact R.iseqv.trans rel (R.iseqv.symm (es n (j y)))
  · rintro ⟨B,mb,full,h⟩
    let := mb.standardBorel
    exact ⟨B,mb,full,uniform _ h⟩

end PC2D1.FND06.D02_07
