import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Graph
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpDivide
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpPair
open private eval_ofFn from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam

open private ratCode ratCode_injective from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridD

namespace LocalUniformity.Graph

open scoped BigOperators ComplexConjugate
open Filter Asymptotics SpScaleSpec SpecdefSpec SpDivideSpec SpRecordsSpec GridDSpec SpRelationSpec

universe w u v

noncomputable section

private theorem mem_fullBin {T : ℝ} {p : ℕ} :
    p ∈ fullBin T ↔ PrimeInBand T p := by
  simp only [fullBin, dyadicPrimeBand, primesUpTo, Finset.mem_filter, Finset.mem_Icc,
    PrimeInBand]
  constructor
  · rintro ⟨⟨⟨_, hp⟩, hlo⟩, hhi⟩
    exact ⟨hp, hlo, hhi⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨⟨⟨hp.one_lt.le, (Nat.le_floor_iff ((Nat.cast_nonneg p).trans hhi.le)).mpr hhi.le⟩, hp⟩, hlo⟩, hhi⟩

private theorem fullBin_eq_bandPrimes (T : ℝ) : fullBin T = bandPrimes T := by
  ext p
  rw [mem_fullBin]
  simp only [bandPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact ⟨fun h => ⟨h.2.2, h⟩, And.right⟩

private theorem windows_separated {ι : Type*} (I : ι → ShortInterval) (h : ℝ)
    (hh : 0 < h) (hlen : ∀ v, (I v).length = h)
    (hdisj : Pairwise fun v w => Disjoint (I v).points (I w).points) :
    ∀ v w, v ≠ w → 1 ≤ |(I v).v / h - (I w).v / h| := by
  intro v w hne
  rw [← sub_div, abs_div, abs_of_pos hh, le_div_iff₀ hh, one_mul, le_abs]
  by_contra! hbad
  have h₁ : max (I v).v (I w).v < (I v).v + h := max_lt (by linarith) (by linarith [hbad.2])
  have h₂ : max (I v).v (I w).v < (I w).v + h := max_lt (by linarith [hbad.1]) (by linarith)
  let x := min ((I v).v + h) ((I w).v + h)
  have hx : max (I v).v (I w).v < x := lt_min h₁ h₂
  exact Set.disjoint_left.mp (hdisj hne)
    ⟨(le_max_left _ _).trans_lt hx, by rw [hlen]; exact min_le_left _ _⟩
    ⟨(le_max_right _ _).trans_lt hx, by rw [hlen]; exact min_le_right _ _⟩

private theorem divided_in_double_cell {I : ShortInterval} {p T z h : ℝ}
    (hT : 0 < T) (hh : 0 < h) (hlen : I.length = h)
    (hp : T ≤ p) (hx : (I.divide p).v ∈ Set.Ico z (z + h / T)) :
    (I.divide p).integers ⊆ (⟨z, 2 * (h / T)⟩ : ShortInterval).integers := by
  have hs : (I.divide p).length ≤ h / T := by
    change I.length / p ≤ h / T
    rw [hlen]
    exact div_le_div_of_nonneg_left hh.le hT hp
  intro n hn
  rw [ShortInterval.integers, Finset.mem_Ioc, Int.floor_lt, Int.le_floor] at hn ⊢
  exact ⟨hx.1.trans_lt hn.1, hn.2.trans (by
    change (I.divide p).v + (I.divide p).length ≤ z + 2 * (h / T)
    linarith only [hx.2, hs])⟩

private theorem overlapProduct_eq_cell_sum {I J K : ShortInterval} (A B : IntegerSequence)
    (hI : I.integers ⊆ K.integers) :
    overlapProduct I J A B =
      ∑ n ∈ K.integers ∩ I.integers ∩ J.integers, A n * conjugate (B n) := by
  simp only [overlapProduct, Finset.inter_eq_right.mpr hI]

/-- Align the interval conventions of the divided-cell statement with the
double-cell pair theorem. This is uniform in the common rational model. -/
private theorem compare_cell_pair
    (comparison : SpPairSpec.comparisonStatement.{u,v}) (D k d : ℕ)
    (c b B hMax hLo : ℝ) (hLo_pos : 0 < hLo) (hk : 0 < k) (hc : 0 < c) (hb : 1 < b) (hbB : b < B)
    (hd : 0 < d) (hdD : d ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (h T : ℝ),
        0 < h → 0 < T → hLo * L X ^ (10 * B + 2) ≤ h → h ≤ L X ^ hMax →
        L X ^ b / 2 ≤ T → T ≤ L X ^ B →
      ∀ {G : NilpotentLieGroup.{u,v}}
        (M : FilteredNilmanifold G (d * filtrationStretch D k d))
        (basis : AdaptedIntegralBasis M d) (Z : G.Algebra)
        (v₁ v₂ : WindowTest M) (p q : ℕ) (z : ℝ) (frequency : ℤ),
        let Q := spectralEnvelope c X
        let R := spectralEnvelope C X
        let ell := h / T
        let J₁ := v₁.window.divide (p : ℝ)
        let J₂ := v₂.window.divide (q : ℝ)
        let g₁ := FilteredNilmanifold.dilate (p : ℝ) v₁.g
        let g₂ := FilteredNilmanifold.dilate (q : ℝ) v₂.g
        (∀ j, M.layer j = characteristicLayer G D k d j) →
        basis.structureConstantsHeightAtMost Q →
        (∀ U : G.Algebra, (∀ W : G.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) →
        HasCentralFrequency M Z frequency v₁.observable →
        frequency ≠ 0 → |(frequency : ℝ)| ≤ Q →
        (∀ v ∈ ({v₁, v₂} : Set (WindowTest M)),
          v.window.length = h ∧ M.IsAdapted v.g ∧
          IsSmoothMask Q v.smoothMask ∧ IsPeriodicMask Q v.periodicMask ∧
          basis.LipschitzObservable v.observable ∧ basis.lipschitzNorm v.observable ≤ Q ∧
          ∀ x, ‖v.observable x‖ ≤ 1) →
        PrimeInBand T p → PrimeInBand T q → p ≠ q →
        J₁.v ∈ Set.Ico z (z + ell) → J₂.v ∈ Set.Ico z (z + ell) →
        (¬ UnitGridObstruction M basis.basis g₁ J₁ R) →
        (¬ UnitGridObstruction M basis.basis g₂ J₂ R) →
        ell / Q ≤ ‖overlapProduct J₁ J₂ (dilateTest p v₁.test) (dilateTest q v₂.test)‖ →
        ∃ (φ : G.G ≃* G.G) (E γ : ℝ → G.G),
          SpPairSpec.RationalAutomorphismAtMost basis φ R ∧
          (∀ j x, φ x ∈ M.layer j ↔ x ∈ M.layer j) ∧
          basis.smoothOn E ⟨z, 2 * ell⟩ R ∧ basis.denominatorAtMost γ R ∧
          ∀ t, g₁ t = E t * φ (g₂ t) * γ t := by
  obtain ⟨C, hC, hcompare⟩ := comparison D k c b B hMax hk hc hb hbB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcompare hLo hLo_pos] with X hcompare
  intro h T hh hT hmin hmax hlo hhi G M basis Z v₁ v₂ p q z frequency
  dsimp only
  intro hlayers hmodel hcentre hfreq hfreq0 hfreqQ hv hp hq hpq hx hy hobs₁ hobs₂ hcorr
  obtain ⟨hlen₁, ⟨P₁, heval₁⟩, hv₁⟩ := hv v₁ (by simp)
  obtain ⟨hlen₂, ⟨P₂, heval₂⟩, hv₂⟩ := hv v₂ (by simp)
  let A₁ : SpPairSpec.WindowTest M := ⟨P₁, v₁.observable, v₁.smoothMask, v₁.periodicMask⟩
  let A₂ : SpPairSpec.WindowTest M := ⟨P₂, v₂.observable, v₂.smoothMask, v₂.periodicMask⟩
  have hinterval (I : ShortInterval) (hlen : I.length = h) :
      (⟨I.v, h⟩ : ShortInterval) = I := by
    cases I
    cases hlen
    rfl
  have hI₁ := hinterval v₁.window hlen₁
  have hI₂ := hinterval v₂.window hlen₂
  change FilteredNilmanifold.AdaptedPolynomial.eval M P₁ = v₁.g at heval₁
  change FilteredNilmanifold.AdaptedPolynomial.eval M P₂ = v₂.g at heval₂
  have hcorr' := hcorr
  rw [overlapProduct_eq_cell_sum _ _ (divided_in_double_cell hT hh hlen₁ hp.2.1 hx)] at hcorr'
  have htest₁ (n : ℤ) : A₁.value v₁.window n = v₁.test n := by
    exact congrArg (fun g : ℝ → G.G =>
      terminalAtomValue v₁.window v₁.smoothMask v₁.periodicMask
        (fun m => v₁.observable (QuotientGroup.mk (g (m : ℝ)))) n) heval₁
  have htest₂ (n : ℤ) : A₂.value v₂.window n = v₂.test n := by
    exact congrArg (fun g : ℝ → G.G =>
      terminalAtomValue v₂.window v₂.smoothMask v₂.periodicMask
        (fun m => v₂.observable (QuotientGroup.mk (g (m : ℝ)))) n) heval₂
  have happly := hcompare h T p q hmin hmax hlo hhi hp hq hpq d hd hdD G M basis
    Z A₁ A₂ frequency v₁.window.v v₂.window.v z
  dsimp only at happly
  rw [hI₁, hI₂] at happly
  exact happly hlayers hmodel hcentre hfreq hfreq0 hfreqQ hv₁ hv₂ hx hy
    (by simpa only [A₁, heval₁] using hobs₁)
    (by simpa only [A₂, heval₂] using hobs₂) (by simpa only [htest₁, htest₂, dilateTest, conjugate, starRingEnd_apply] using hcorr')
    |> fun h => by simpa only [A₁, A₂, heval₁, heval₂] using h

private theorem unitObstruction_mono {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold G k} {basis : Module.Basis (Fin d) ℝ G.Algebra}
    {g : ℝ → G.G} {I : ShortInterval} {A R : ℝ} (hAR : A ≤ R)
    (h : UnitGridObstruction M basis g I A) :
    UnitGridObstruction M basis g I R := by
  obtain ⟨χ, hm, hI, hA, hg, hχ, hhor, hint, hheight, E, P, hE, hP, hcoeff, hgrid, heq⟩ := h
  refine ⟨χ, hm, hI, hA.trans hAR, hg, hχ, hhor, hint, ?_,
    E, P, hE, hP, ?_, hgrid, heq⟩
  · intro i
    obtain ⟨a, ha, hab⟩ := hheight i
    exact ⟨a, ha, hab.trans hAR⟩
  · obtain ⟨c, hval, hbound⟩ := hcoeff
    exact ⟨c, hval, fun i hi => (hbound i hi).trans hAR⟩

private theorem tStar_tendsto : Tendsto tStar atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

private theorem envelope_mono {a b X : ℝ} (ht : 1 ≤ tStar X) (hab : a ≤ b) :
    spectralEnvelope a X ≤ spectralEnvelope b X :=
  Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht hab)

/-- The divided retention and pair comparison cutoffs can be chosen in order.
A larger pair input bound absorbs both the test bounds and overlap loss. -/
private theorem comparisonCutoffs
    {ι : Type w} (l : Filter ι) (X P Y h : ι → ℝ) (ν : ι → ℕ → ℝ)
    (ρ α : ι → ArithmeticSequence) (a b B : ℝ) (s D k d : ℕ)
    (second : Option (ℝ × ℝ)) (lo hi hLo F : ℝ)
    (scale : IsTerminalScale l B X Y h)
    (weight : IsTerminalWeightData l a b B s second X P ν)
    (relation : ∀ᶠ i in l, OneBounded (ρ i) ∧
      PrimeRelation (logPrimeBand (X i) b B) (ρ i) (α i))
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hhLo : 0 < hLo) (hF : 0 < F)
    (hk : 0 < k) (hd : 0 < d) (hdD : d ≤ D)
    (comparison : SpPairSpec.comparisonStatement.{u,v}) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᶠ i in l,
      ∀ (h' : ℝ), hLo * h i ≤ h' → h' ≤ h i / hLo →
      ∀ {G : NilpotentLieGroup.{u,v}}
        (M : FilteredNilmanifold G (d * filtrationStretch D k d))
        (basis : AdaptedIntegralBasis M d) (m : ℕ) (V : Fin m → WindowTest M)
        (Z : G.Algebra) (frequency : Fin m → ℤ) (R₁ : ℝ),
        let Q := spectralEnvelope F (X i)
        let K := spectralEnvelope C (X i)
        let U := spectralEnvelope R (X i)
        (∀ j, M.layer j = characteristicLayer G D k d j) →
        IsEnlargedBiasedList basis lo hi (Y i) h' Q
          (terminalWeight (X i) (P i) (ν i) s b B second) (ρ i) V →
        (∀ U : G.Algebra, (∀ W : G.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) →
        (∀ v, HasCentralFrequency M Z (frequency v) (V v).observable ∧
          frequency v ≠ 0 ∧ |(frequency v : ℝ)| ≤ Q) →
        U ≤ R₁ →
        (∀ v, ¬ UnitGridObstruction M basis.basis (V v).g (V v).window R₁) →
        ∃ (j : ℕ) (cells : Finset ℤ) (members : ℤ → Finset (Fin m × ℕ)),
          let T := (2 : ℝ) ^ j
          let ell := h' / T
          let J := fun ip : Fin m × ℕ => (V ip.1).window.divide (ip.2 : ℝ)
          let g := fun ip : Fin m × ℕ => FilteredNilmanifold.dilate (ip.2 : ℝ) (V ip.1).g
          L (X i) ^ b / 2 ≤ T ∧ T ≤ L (X i) ^ B ∧ N (Y i) h' / K ≤ (cells.card : ℝ) ∧
          ∀ z ∈ cells,
            (primeCount T : ℝ) / K ≤ ((members z).card : ℝ) ∧
            (∀ ip ∈ members z, PrimeInBand T ip.2 ∧
              (J ip).v ∈ Set.Ico ((z : ℝ) * ell) ((z : ℝ) * ell + ell)) ∧
            (∀ p : ℕ, ((members z).filter fun ip => ip.2 = p).card ≤ 2) ∧
            ∃ edges : Finset ((Fin m × ℕ) × (Fin m × ℕ)),
              ((members z).card : ℝ) ^ 2 / K ≤ (edges.card : ℝ) ∧
              ∀ e ∈ edges, e.1 ∈ members z ∧ e.2 ∈ members z ∧ e.1.2 ≠ e.2.2 ∧
                ∃ (φ : G.G ≃* G.G) (E γ : ℝ → G.G),
                  SpPairSpec.RationalAutomorphismAtMost basis φ U ∧
                  (∀ j x, φ x ∈ M.layer j ↔ x ∈ M.layer j) ∧
                  basis.smoothOn E ⟨(z : ℝ) * ell, 2 * ell⟩ U ∧
                  basis.denominatorAtMost γ U ∧
                  ∀ t, g e.1 t = E t * φ (g e.2 t) * γ t := by
  obtain ⟨C, hC, hdivide⟩ := SpDivide.comparison l X P Y h ν ρ α a b B s D k d second lo hi hLo F
    scale weight relation hlo hhi hhLo hF hd hdD
  obtain ⟨hMax, hMax0, hlength⟩ := scale.2.2
  obtain ⟨R, hR, hpair⟩ := compare_cell_pair comparison D k d (max F C) b B
    (hMax + 1) hLo hhLo hk (hF.trans_le (le_max_left _ _)) weight.2.2.1
    weight.2.2.2.1 hd hdD
  refine ⟨C, R, hC, hR, ?_⟩
  have ht : ∀ᶠ i in l, 1 ≤ tStar (X i) :=
    (tStar_tendsto.comp scale.1).eventually_ge_atTop 1
  have hL : ∀ᶠ i in l, max 1 (1 / hLo) ≤ L (X i) :=
    (Real.tendsto_log_atTop.comp scale.1).eventually_ge_atTop _
  filter_upwards [hdivide R hR, hlength, scale.1.eventually hpair, ht, hL]
    with i hdivide hlength hpair ht hL
  intro h' hh₁ hh₂ G M basis m V Z frequency R₁
  dsimp only
  intro hlayers hlist hcentre hfreq hR₁ hobs
  have hLc : 1 ≤ L (X i) := (le_max_left _ _).trans hL
  have hLg : 1 / hLo ≤ L (X i) := (le_max_right _ _).trans hL
  have hmin : hLo * L (X i) ^ (10 * B + 2) ≤ h' :=
    (mul_le_mul_of_nonneg_left hlength.1 hhLo.le).trans hh₁
  have hmax : h' ≤ L (X i) ^ (hMax + 1) := by
    rw [Real.rpow_add (zero_lt_one.trans_le hLc), Real.rpow_one]
    calc
      h' ≤ h i / hLo := hh₂
      _ ≤ L (X i) ^ hMax / hLo := div_le_div_of_nonneg_right hlength.2 hhLo.le
      _ ≤ L (X i) ^ hMax * L (X i) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hLg (Real.rpow_nonneg (by positivity) _)
  obtain ⟨j, hloT, hhiT, success, _, hsuccess, cells, members, hcells, hmembers⟩ :=
    hdivide h' hh₁ hh₂ M basis m V hlayers hlist
      (fun v hbad => hobs v (unitObstruction_mono hR₁ hbad))
  let T : ℝ := 2 ^ j
  let ell := h' / T
  have hT : 0 < T := by dsimp [T]; positivity
  have hell : 0 ≤ ell := (div_pos hlist.1 hT).le
  have hFK := envelope_mono ht (le_max_left F C)
  have hCK := envelope_mono ht (le_max_right F C)
  have hV := hlist.2.2.2.2.2
  refine ⟨j, cells, members, hloT, hhiT, hcells, ?_⟩
  intro z hz
  obtain ⟨hmem, hcard, hpos, hdup, edges, hecard, he⟩ := hmembers z hz
  have hpos' (ip) (hp : ip ∈ members z) :
      ((V ip.1).window.divide (ip.2 : ℝ)).v ∈
        Set.Ico ((z : ℝ) * ell) ((z : ℝ) * ell + ell) := by
    simpa only [add_mul, one_mul] using hpos ip hp
  have hp (ip) (hip : ip ∈ members z) : PrimeInBand T ip.2 :=
    mem_fullBin.mp (hsuccess ip (hmem hip)).2.1
  refine ⟨?_, fun ip hip => ⟨hp ip hip, hpos' ip hip⟩, hdup, edges, hecard, ?_⟩
  · simpa only [fullBin_eq_bandPrimes, primeCount] using hcard
  intro e hedge
  obtain ⟨he₁, he₂, _, hne, _, hprod⟩ := he e hedge
  refine ⟨he₁, he₂, hne, ?_⟩
  obtain ⟨hf, hf0, hfq⟩ := hfreq e.1.1
  have hbasis : basis.structureConstantsHeightAtMost (spectralEnvelope (max F C) (X i)) :=
    fun i₁ i₂ i₃ => by
      obtain ⟨q, hq, hq'⟩ := hlist.2.2.2.1 i₁ i₂ i₃
      exact ⟨q, hq, hq'.trans hFK⟩
  have hbnd (v : Fin m) :
      (V v).window.length = h' ∧ M.IsAdapted (V v).g ∧
      IsSmoothMask (spectralEnvelope (max F C) (X i)) (V v).smoothMask ∧
      IsPeriodicMask (spectralEnvelope (max F C) (X i)) (V v).periodicMask ∧
      basis.LipschitzObservable (V v).observable ∧
        basis.lipschitzNorm (V v).observable ≤ spectralEnvelope (max F C) (X i) ∧
      ∀ x, ‖(V v).observable x‖ ≤ 1 := by
    obtain ⟨_, _, hlen, had, hlip, hn, hv, ⟨hs, lip, hlipMask, hs'⟩, ⟨hm, t, ht, htQ, hper⟩, _⟩ := hV v
    exact ⟨hlen, had, ⟨hs, lip, hlipMask, hs'.trans hFK⟩, ⟨hm, t, ht, htQ.trans hFK, hper⟩,
      hlip, hn.trans hFK, hv⟩
  have hbnds : ∀ v ∈ ({V e.1.1, V e.2.1} : Set (WindowTest M)),
      v.window.length = h' ∧ M.IsAdapted v.g ∧
      IsSmoothMask (spectralEnvelope (max F C) (X i)) v.smoothMask ∧
      IsPeriodicMask (spectralEnvelope (max F C) (X i)) v.periodicMask ∧
      basis.LipschitzObservable v.observable ∧
      basis.lipschitzNorm v.observable ≤ spectralEnvelope (max F C) (X i) ∧
      ∀ x, ‖v.observable x‖ ≤ 1 := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> exact hbnd _
  exact hpair h' T hlist.1 hT hmin hmax hloT hhiT M basis Z (V e.1.1) (V e.2.1)
    e.1.2 e.2.2 ((z : ℝ) * ell) (frequency e.1.1) hlayers hbasis hcentre hf hf0
    (hfq.trans hFK) hbnds (hp _ he₁) (hp _ he₂) hne (hpos' _ he₁) (hpos' _ he₂)
    (hsuccess e.1 (hmem he₁)).2.2.2.2 (hsuccess e.2 (hmem he₂)).2.2.2.2
    ((div_le_div_of_nonneg_left hell (Real.exp_pos _) hCK).trans hprod)

private theorem cell_position_bound {x y h T z : ℝ} {p q : ℕ}
    (hh : 0 < h) (hT : 0 < T) (hp : PrimeInBand T p) (hq : PrimeInBand T q)
    (hx : x / (p : ℝ) ∈ Set.Ico z (z + h / T))
    (hy : y / (q : ℝ) ∈ Set.Ico z (z + h / T)) :
    |(q : ℝ) * (x / h) - (p : ℝ) * (y / h)| ≤ 4 * T := by
  have hp0 : 0 < (p : ℝ) := hT.trans_le hp.2.1
  have hq0 : 0 < (q : ℝ) := hT.trans_le hq.2.1
  have hb : |x / (p : ℝ) - y / (q : ℝ)| ≤ h / T := by
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  calc
    _ = ((p : ℝ) * (q : ℝ) / h) * |x / (p : ℝ) - y / (q : ℝ)| := by
      rw [← abs_of_pos (div_pos (mul_pos hp0 hq0) hh), ← abs_mul]
      congr 1
      field_simp
    _ ≤ ((p : ℝ) * (q : ℝ) / h) * (h / T) := by gcongr
    _ = (p : ℝ) * (q : ℝ) / T := by field_simp
    _ ≤ (2 * T) * (2 * T) / T := 
      div_le_div_of_nonneg_right
        (mul_le_mul hp.2.2.le hq.2.2.le hq0.le (by positivity)) hT.le
    _ = 4 * T := by field_simp; ring

private theorem exists_large_fiber {α β : Type*} (s : Finset α) (t : Finset β)
    [DecidableEq β] (f : α → β) (ht : t.Nonempty) (hf : ∀ a ∈ s, f a ∈ t) :
    ∃ b ∈ t, s.card ≤ t.card * (s.filter fun a => f a = b).card := by
  classical
  let n := fun b => (s.filter fun a => f a = b).card
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image t n ht
  refine ⟨b, hb, ?_⟩
  calc
    s.card = ∑ c ∈ t, n c := Finset.card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _c ∈ t, n b := Finset.sum_le_sum hmax
    _ = _ := by simp [n]

/-- A dense directed cell has a common reference and a large set of incoming
neighbours with a single colour. The colours will encode rational automorphisms. -/
private theorem exists_monochromatic_in_neighbourhood {α β : Type*}
    [DecidableEq α] [DecidableEq β] (members : Finset α) (colours : Finset β)
    (edges : Finset (α × α)) (f : α × α → β)
    (hm : members.Nonempty) (hc : colours.Nonempty)
    (he : ∀ e ∈ edges, e.1 ∈ members ∧ e.2 ∈ members)
    (hf : ∀ e ∈ edges, f e ∈ colours) :
    ∃ v ∈ members, ∃ c ∈ colours, ∃ leaves ⊆ members,
      edges.card ≤ members.card * colours.card * leaves.card ∧
      ∀ a ∈ leaves, (a,v) ∈ edges ∧ f (a,v) = c := by
  classical
  obtain ⟨v, hv, hvin⟩ := exists_large_fiber edges members Prod.snd hm
    (fun e he' => (he e he').2)
  let incoming := edges.filter fun e => e.2 = v
  obtain ⟨c, hc', hcin⟩ := exists_large_fiber incoming colours f hc
    (fun e he' => hf e (Finset.mem_filter.mp he').1)
  let retained := incoming.filter fun e => f e = c
  let leaves := retained.image Prod.fst
  have hcard : leaves.card = retained.card := by
    apply Finset.card_image_of_injOn
    intro e he' e' he'' hf'
    exact Prod.ext hf' ((Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp he'').1).2.symm)
  have hleaf : ∀ a ∈ leaves, (a,v) ∈ edges ∧ f (a,v) = c := by
    intro a ha
    obtain ⟨⟨a',v'⟩, hpair, hfst⟩ := Finset.mem_image.mp ha
    obtain ⟨hpair, hcol⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hedge, hsnd⟩ := Finset.mem_filter.mp hpair
    change a' = a at hfst
    change v' = v at hsnd
    subst a'
    subst v'
    exact ⟨hedge, hcol⟩
  refine ⟨v, hv, c, hc', leaves, fun a ha => (he _ (hleaf a ha).1).1, ?_, hleaf⟩
  rw [hcard, mul_assoc]
  exact hvin.trans (Nat.mul_le_mul_left _ hcin)

/-- Counting the pairs after excluding a class of size at most two
for each member, in particular its own label. -/
private theorem card_different_labels {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (label : α → β)
    (h : ∀ b, (s.filter fun a => label a = b).card ≤ 2) :
    s.card * (s.card - 2) ≤
      ((s ×ˢ s).filter fun e => label e.1 ≠ label e.2).card := by
  classical
  let pairs := (s ×ˢ s).filter fun e => label e.1 ≠ label e.2
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := pairs) (t := s)
    (fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1)]
  rw [← Finset.sum_const_nat (f := fun _ => s.card - 2) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro a ha
  have hcard : (s.filter (fun b => label b ≠ label a)).card =
      (pairs.filter fun e => e.1 = a).card := by
    apply Finset.card_nbij' (fun b => (a,b)) Prod.snd
    · intro b hb
      obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
        Ne.symm hn⟩, rfl⟩
    · intro e he
      obtain ⟨he, hfirst⟩ := Finset.mem_filter.mp he
      obtain ⟨he, hn⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp he).2, fun h =>
        hn (hfirst.symm ▸ h.symm)⟩
    · intro b _
      rfl
    · intro e he
      exact Prod.ext (Finset.mem_filter.mp he).2.symm rfl
  change s.card - 2 ≤ (pairs.filter fun e => e.1 = a).card
  have hc := Finset.card_filter_add_card_filter_not (s := s) (p := fun b => label b = label a)
  have hh := h (label a)
  calc
    s.card - 2 ≤ (s.filter (fun b => label b ≠ label a)).card := by
      apply Nat.sub_le_of_le_add
      rw [← hc]
      exact Nat.add_le_add_right hh _ |>.trans_eq (Nat.add_comm _ _)
    _ = _ := hcard

private theorem eliminate_reference {H : Type*} [Group H]
    {f g ref E₁ E₂ γ₁ γ₂ : ℝ → H}
    (h₁ : ∀ t, f t = E₁ t * ref t * γ₁ t)
    (h₂ : ∀ t, g t = E₂ t * ref t * γ₂ t) :
    ∀ t, f t = (E₁ t * (E₂ t)⁻¹) * g t * ((γ₂ t)⁻¹ * γ₁ t) := by
  intro t
  rw [h₁ t, h₂ t]
  group

private theorem cell_index_unique {ell x : ℝ} (hell : 0 < ell) {z z' : ℤ}
    (hz : x ∈ Set.Ico ((z : ℝ) * ell) ((z : ℝ) * ell + ell))
    (hz' : x ∈ Set.Ico ((z' : ℝ) * ell) ((z' : ℝ) * ell + ell)) :
    z = z' := by
  have hle {a b : ℤ}
      (ha : x ∈ Set.Ico ((a : ℝ) * ell) ((a : ℝ) * ell + ell))
      (hb : x ∈ Set.Ico ((b : ℝ) * ell) ((b : ℝ) * ell + ell)) : b ≤ a := by
    by_contra! hab
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
    have hh := mul_le_mul_of_nonneg_right hab' hell.le
    rw [add_mul, one_mul] at hh
    exact (not_lt_of_ge (hh.trans hb.1)) ha.2
  exact le_antisymm (hle hz' hz) (hle hz hz')

/-- Once a divided source member is fixed, all records from that member
come from a single cell. The target label then leaves at most two choices. -/
private theorem cell_record_multiplicity {α : Type*} [DecidableEq α]
    (cells : Finset ℤ) (members : ℤ → Finset (α × ℕ))
    (left : α × ℕ → ℝ) {ell : ℝ} (hell : 0 < ell)
    (hleft : ∀ z ∈ cells, ∀ a ∈ members z,
      left a ∈ Set.Ico ((z : ℝ) * ell) ((z : ℝ) * ell + ell))
    (hmult : ∀ z ∈ cells, ∀ p : ℕ, ((members z).filter fun a => a.2 = p).card ≤ 2)
    (records : Finset (ℤ × (α × ℕ) × (α × ℕ)))
    (hrecords : ∀ e ∈ records, e.1 ∈ cells ∧ e.2.1 ∈ members e.1 ∧ e.2.2 ∈ members e.1)
    (src : α) (p q : ℕ) :
    ((records.filter fun e => e.2.1 = (src, q) ∧ e.2.2.2 = p).card) ≤ 2 := by
  classical
  let fiber := records.filter fun e => e.2.1 = (src, q) ∧ e.2.2.2 = p
  by_cases hn : fiber.Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨hr, hsrc, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hac, has, _⟩ := hrecords a hr
    have hcell (b : ℤ × (α × ℕ) × (α × ℕ)) (hb : b ∈ fiber) : b.1 = a.1 := by
      obtain ⟨hr', hsrc', _⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbc, hbs, _⟩ := hrecords b hr'
      apply cell_index_unique hell (x := left (src, q))
      · rw [← hsrc']
        exact hleft b.1 hbc b.2.1 hbs
      · rw [← hsrc]
        exact hleft a.1 hac a.2.1 has
    refine (Finset.card_le_card_of_injOn (f := fun (e : ℤ × (α × ℕ) × (α × ℕ)) => e.2.2) ?_ ?_).trans (hmult a.1 hac p)
    · intro b hb
      obtain ⟨hr', _, hlabel⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨?_, hlabel⟩
      rw [← hcell b hb]
      exact (hrecords b hr').2.2
    · intro b hb c hc ht
      have hsrc' (e : ℤ × (α × ℕ) × (α × ℕ)) (he : e ∈ fiber) :
          e.2.1 = (src, q) := (Finset.mem_filter.mp he).2.1
      exact Prod.ext ((hcell b hb).trans (hcell c hc).symm)
        (Prod.ext ((hsrc' b hb).trans (hsrc' c hc).symm) ht)
  · change fiber.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- Encode the automorphisms by the images of a basis in logarithmic coordinates. -/
private theorem automorphism_colouring {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    (U : ℕ) {α : Type*} (φ : α → G.G ≃* G.G)
    (hφ : ∀ a, SpPairSpec.RationalAutomorphismAtMost B (φ a) U) :
    ∃ code : α → (Fin d → Fin d → Fin (2 * U + 1) × Fin (U + 1)),
      ∀ a b, code a = code b → φ a = φ b := by
  classical
  choose L hL hheight using hφ
  have hrat (a : α) (i j : Fin d) :
      ∃ r : {r : ℚ // rationalHeight r ≤ U}, (r.val : ℝ) = B.basis.repr (L a (B.basis i)) j := by
    obtain ⟨r, heq, hr⟩ := hheight a i j
    exact ⟨⟨r, by exact_mod_cast hr⟩, heq⟩
  choose r hr using hrat
  refine ⟨fun a i j => ratCode U (r a i j), ?_⟩
  intro a b hab
  have hlin : (L a).toLinearMap = (L b).toLinearMap := by
    apply B.basis.ext
    intro i
    apply B.basis.ext_elem
    intro j
    have hij := ratCode_injective U (congrFun (congrFun hab i) j)
    change B.basis.repr (L a (B.basis i)) j = B.basis.repr (L b (B.basis i)) j
    rw [← hr a i j, ← hr b i j, hij]
  ext g
  let z := G.log g
  have hg : G.exp z = g := (Bch.diffeomorphism G).2.1 g
  rw [← hg, hL a, hL b]
  exact congrArg G.exp (LinearMap.congr_fun hlin z)

/-- Select incoming comparisons with a common automorphism and a common
coefficient denominator before eliminating the reference. -/
private theorem cell_comparisons {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    {α : Type*} [DecidableEq α] (g : α → ℝ → G.G) (J : ShortInterval) (U : ℕ)
    (hU : 0 < U) (members : Finset α) (edges : Finset (α × α)) (hm : members.Nonempty)
    (hcompare : ∀ e ∈ edges, e.1 ∈ members ∧ e.2 ∈ members ∧
      ∃ (φ : G.G ≃* G.G) (E γ : ℝ → G.G),
        SpPairSpec.RationalAutomorphismAtMost B φ U ∧ B.smoothOn E J U ∧
        B.denominatorAtMost γ U ∧ ∀ t, g e.1 t = E t * φ (g e.2 t) * γ t) :
    ∃ q : ℕ, 0 < q ∧ q ≤ U ∧ ∃ leaves ⊆ members,
      edges.card ≤ members.card * ((((2 * U + 1) * (U + 1)) ^ (d * d)) * U) * leaves.card ∧
      ∃ (ref : ℝ → G.G) (E γ : α → ℝ → G.G),
        ∀ a ∈ leaves, B.smoothOn (E a) J U ∧
          (∃ p : M.toFilteredLieGroup.AdaptedPolynomial,
            p.eval = γ a ∧ NormalSublatticeSpec.CoefficientGrid B.basis q p) ∧
          ∀ t, g a t = E a t * ref t * γ a t := by
  classical
  have hex (e : ↥edges) := (hcompare e e.property).2.2
  choose φ E γ hφ hE hγ he using hex
  have hden (e : ↥edges) :
      ∃ q : ℕ, 0 < q ∧ q ≤ U ∧ ∃ p : M.toFilteredLieGroup.AdaptedPolynomial,
        p.eval = γ e ∧ NormalSublatticeSpec.CoefficientGrid B.basis q p := by
    obtain ⟨⟨p, hp⟩, q, hq, hqU, c, hc, hlog⟩ := hγ e
    refine ⟨q, hq, by exact_mod_cast hqU, p, hp, ?_⟩
    intro i j
    have hpoly : Polynomial.ofFn (k + 1) (fun m => B.basis.repr (p.coefficient m) j) =
        Polynomial.ofFn (k + 1) (fun m => B.basis.repr (c m) j) := by
      apply Polynomial.funext
      intro t
      have ht := hlog t
      rw [← hp, FilteredLieGroup.AdaptedPolynomial.eval, (Bch.diffeomorphism G).1] at ht
      simpa only [eval_ofFn, map_sum, Finsupp.finsetSum_apply, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_comm] using
        congrArg (fun x => B.basis.repr x j) ht
    have hi := congrArg (fun P : Polynomial ℝ => P.coeff i) hpoly
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt,
      Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt] at hi
    obtain ⟨z, hz⟩ := hc i j
    refine ⟨z, (eq_div_iff (by positivity)).2 ?_⟩
    rw [hi, mul_comm, hz]
  choose q hq hqU p hp hgrid using hden
  obtain ⟨code, hinj⟩ := automorphism_colouring B U φ hφ
  let colours : Finset ((Fin d → Fin d → Fin (2 * U + 1) × Fin (U + 1)) × ℕ) :=
    Finset.univ ×ˢ Finset.Icc 1 U
  let colour (e : α × α) :=
    if h : e ∈ edges then (code ⟨e, h⟩, q ⟨e, h⟩) else (fun _ _ => (0, 0), 1)
  obtain ⟨v, _, c, hc, leaves, hsub, hcount, hleaf⟩ :=
    exists_monochromatic_in_neighbourhood members colours edges colour hm
      (Finset.Nonempty.product Finset.univ_nonempty ⟨U, Finset.mem_Icc.mpr ⟨hU, le_rfl⟩⟩)
      (fun e hh => ⟨(hcompare e hh).1, (hcompare e hh).2.1⟩)
      (fun e hh => by
        simpa only [colour, dif_pos hh, colours, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_Icc] using And.intro (Nat.succ_le_of_lt (hq ⟨e, hh⟩)) (hqU ⟨e, hh⟩))
  obtain ⟨_, hc⟩ := Finset.mem_product.mp hc
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_Icc.mp hc
  let ref : ℝ → G.G := fun t =>
    if h : ∃ a : ↥edges, code a = c.1 then φ (Classical.choose h) (g v t) else 1
  let getE (a : α) := if h : (a,v) ∈ edges then E ⟨(a,v),h⟩ else fun _ => 1
  let getγ (a : α) := if h : (a,v) ∈ edges then γ ⟨(a,v),h⟩ else fun _ => 1
  refine ⟨c.2, hc₁, hc₂, leaves, hsub, ?_, ref, getE, getγ, ?_⟩
  · simpa [colours, Fintype.card_fun, pow_mul] using hcount
  intro a ha
  obtain ⟨hae, hac⟩ := hleaf a ha
  let ae : ↥edges := ⟨(a,v),hae⟩
  have hcode : (code ae, q ae) = c := by simpa [colour, hae, ae] using hac
  have href : ∃ a : ↥edges, code a = c.1 := ⟨ae, congrArg Prod.fst hcode⟩
  have hφeq : φ ae = φ (Classical.choose href) :=
    hinj _ _ ((congrArg Prod.fst hcode).trans (Classical.choose_spec href).symm)
  have hqeq := congrArg Prod.snd hcode
  simp only [getE, getγ, ref, dif_pos hae, dif_pos href]
  refine ⟨hE ae, ⟨p ae, hp ae, hqeq ▸ hgrid ae⟩, ?_⟩
  intro t
  simpa only [hφeq] using he ae t

/-- If every label occurs at most twice, discarding equal labels leaves at
least half the ordered pairs as soon as the retained set has size four. -/
private theorem different_label_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (label : α → β)
    (h : ∀ b, (s.filter fun a => label a = b).card ≤ 2) (hsize : 4 ≤ s.card) :
    (s.card : ℝ) ^ 2 / 2 ≤
      (((s ×ˢ s).filter fun e => label e.1 ≠ label e.2).card : ℝ) := by
  have hcard := card_different_labels s label h
  have hcast : ((s.card - 2 : ℕ) : ℝ) = (s.card : ℝ) - 2 :=
    Nat.cast_sub (by omega)
  have hcount : (s.card : ℝ) * ((s.card : ℝ) - 2) ≤
      (((s ×ˢ s).filter fun e => label e.1 ≠ label e.2).card : ℝ) := by
    rw [← hcast, ← Nat.cast_mul]
    exact_mod_cast hcard
  have hhalf : (s.card : ℝ) / 2 ≤ (s.card : ℝ) - 2 := by
    have : (4 : ℝ) ≤ s.card := by exact_mod_cast hsize
    linarith
  exact (show (s.card : ℝ) ^ 2 / 2 ≤ _ from by
    rw [sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)).trans hcount

/-- Selecting a denominator by finite averaging preserves reversal when both
orientations are assigned the same denominator. -/
private theorem symmetric_denominator_selection {α : Type*}
    (s : Finset α) (reverse : α → α) (denom : α → ℕ) (U : ℕ)
    (hU : 0 < U) (hs : ∀ a ∈ s, reverse a ∈ s)
    (hd : ∀ a ∈ s, 0 < denom a ∧ denom a ≤ U ∧ denom (reverse a) = denom a) :
    ∃ q : ℕ, 0 < q ∧ q ≤ U ∧
      let kept := s.filter fun a => denom a = q
      s.card ≤ U * kept.card ∧ ∀ a ∈ kept, reverse a ∈ kept := by
  classical
  have hne : (Finset.Icc 1 U).Nonempty := ⟨U, Finset.mem_Icc.mpr ⟨hU, le_rfl⟩⟩
  obtain ⟨q, hq, hcount⟩ := exists_large_fiber s (Finset.Icc 1 U) denom hne
    (fun a ha => Finset.mem_Icc.mpr ⟨(hd a ha).1, (hd a ha).2.1⟩)
  rw [Nat.card_Icc] at hcount
  obtain ⟨hq₁, hq₂⟩ := Finset.mem_Icc.mp hq
  refine ⟨q, hq₁, hq₂, by simpa using hcount, ?_⟩
  intro a ha
  obtain ⟨ha, haq⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hs a ha, (hd a ha).2.2.trans haq⟩

open private weight weight_spec repr_zero_of_layer AffinePoly eval_affinePoly
  natDegree_affinePoly eval_ofFn exponent_pos diameter_of_polys
  diameter_polys log_inv adapted_inv mem_basis_layer weight_exists weight_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam

private theorem basis_adapted {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d) :
    ChartSpec.RespectsFiltration B.basis M.toFilteredLieGroup := by
  intro j
  obtain ⟨r, _, hr⟩ := B.adapted_tail j
  exact ⟨{i | r ≤ (i : ℕ)}, hr⟩

/-- The normalized log coefficients of a smooth adapted error obey the
filtration weights, so a common smooth bound also bounds its diameter. -/
private theorem smooth_diameter {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    {E : ℝ → G.G} {I : ShortInterval} {Q D : ℝ}
    (hE : B.smoothOn E I Q) (hD : 2 ≤ D) (hQD : Q ≤ D) :
    HasDiameter M.toFilteredLieGroup B.basis I D E := by
  obtain ⟨had, hI, c, hnorm, hc⟩ := hE
  have hb := basis_adapted B
  obtain ⟨p, heval⟩ := had
  let f (i : Fin d) := Polynomial.ofFn (k + 1) (fun m => B.basis.repr (p.coefficient m) i)
  let q (i : Fin d) := Polynomial.ofFn (k + 1) (fun m => B.basis.repr (c m) i)
  have hf (i : Fin d) :
      (f i).natDegree ≤ weight M.toFilteredLieGroup B.basis i := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    by_cases hmk : m < k + 1
    · dsimp only [f]
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hmk]
      exact repr_zero_of_layer hb (p.mem_layer ⟨m, hmk⟩) hm
    · exact Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)
  have hq (i : Fin d) : q i = AffinePoly (f i) I.length I.v := by
    apply Polynomial.funext
    intro t
    rw [eval_affinePoly, add_comm (I.length * t)]
    have he := hc (I.v + I.length * t)
    have hnormarg : (I.v + I.length * t - I.v) / I.length = t := by
      field_simp [hI.ne']
      <;> ring
    rw [hnormarg, ← heval, FilteredLieGroup.AdaptedPolynomial.eval,
      (Bch.diffeomorphism G).1] at he
    have hcoord := congrArg (fun x => B.basis.repr x i) he.symm
    simpa only [f, q, eval_ofFn, map_sum, Finsupp.finsetSum_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul] using hcoord
  have hdeg i : (q i).natDegree ≤ weight M.toFilteredLieGroup B.basis i := by
    rw [hq]
    exact (natDegree_affinePoly ..).trans (hf i)
  refine ⟨hb, hI, hD, ⟨p, heval⟩, c, hc, ?_⟩
  intro i j hj m
  have hj' : j = weight M.toFilteredLieGroup B.basis i := by
    apply le_antisymm ((mem_basis_layer i j).1 hj.1)
    by_contra! h
    exact hj.2 ((mem_basis_layer i (j + 1)).2 h)
  subst j
  constructor
  · intro hm
    have hcoord := (norm_le_pi_norm (fun l => B.basis.repr (c m) l) i).trans (hnorm m)
    rw [Real.norm_eq_abs] at hcoord
    exact hcoord.trans (hQD.trans (by
      simpa using (pow_le_pow_right₀ (show 1 ≤ D by linarith)
        (show 1 ≤ _ from exponent_pos i hm))))
  · intro hm
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt hm)
    dsimp only [q] at hzero
    rwa [Polynomial.ofFn_coeff_eq_val_of_lt _ m.isLt] at hzero

private abbrev IndexedRecord (m : ℕ) := ℤ × (Fin m × ℕ) × (Fin m × ℕ)

/-- Build the graph on the original windows from a reversal-closed family of
records. The incidence labels are opposite to the divided-member labels. -/
private theorem assemble_graph {G : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    (V : Fin m → WindowTest M) (Y h T diam : ℝ) (C : PositionBounds)
    (hC : C.discrepancy = 4) (hY : 0 < Y) (hh : 0 < h) (hT : 0 < T)
    (hdiam : 4 ≤ diam)
    (hlen : ∀ a, (V a).window.length = h)
    (hdisj : Pairwise fun a b => Disjoint (V a).window.points (V b).window.points)
    (hpos : ∀ a, C.lower * Y ≤ (V a).window.v ∧ (V a).window.v ≤ C.upper * Y)
    (had : ∀ a, M.IsAdapted (V a).g)
    (cells : Finset ℤ) (members : ℤ → Finset (Fin m × ℕ))
    (hcell : ∀ z ∈ cells, ∀ a ∈ members z, PrimeInBand T a.2 ∧
      ((V a.1).window.divide (a.2 : ℝ)).v ∈
        Set.Ico ((z : ℝ) * (h / T)) ((z : ℝ) * (h / T) + h / T))
    (hmult : ∀ z ∈ cells, ∀ p : ℕ, ((members z).filter fun a => a.2 = p).card ≤ 2)
    (records : Finset (IndexedRecord m))
    (hrecords : ∀ e ∈ records, e.1 ∈ cells ∧ e.2.1 ∈ members e.1 ∧ e.2.2 ∈ members e.1 ∧
      e.2.1.2 ≠ e.2.2.2)
    (hrev : ∀ e ∈ records, (e.1, e.2.2, e.2.1) ∈ records)
    (Λ : Subgroup G.G) (hlat : IsLattice Λ) (hcontains : M.lattice ≤ Λ)
    (E γ : ↥records → ℝ → G.G)
    (he : ∀ e : ↥records,
      let a := e.val.2.1
      let b := e.val.2.2
      (∀ t, FilteredNilmanifold.dilate (a.2 : ℝ) (V a.1).g t =
        E e t * FilteredNilmanifold.dilate (b.2 : ℝ) (V b.1).g t * γ e t) ∧
      M.toFilteredLieGroup.OnGrid 1 Λ (γ e) ∧
      HasDiameter M.toFilteredLieGroup B.basis ((V a.1).window.divide (a.2 : ℝ)) diam (E e) ∧
      HasDiameter M.toFilteredLieGroup B.basis ((V b.1).window.divide (b.2 : ℝ)) diam
        (fun t => (E e t)⁻¹)) :
    ∃ A : ComparisonGraph M d (Fin m) (Fin records.card) C,
      A.Y = Y ∧ A.windows.length = h ∧
      (∀ a, A.windows.left a = (V a).window.v ∧ A.windows.trajectory a = (V a).g) ∧
      A.basis = B.basis ∧ A.T = T ∧ A.J₀ = 2 ∧ A.diameter = diam ∧ A.lattice = Λ ∧
      ∀ e, ∃ r : ↥records, A.error e = E r ∧
        A.incidence.src e = r.val.2.1.1 ∧ A.incidence.q e = r.val.2.1.2 := by
  classical
  let index : ↥records ≃ Fin records.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe records)
  let rev (e : ↥records) : ↥records := ⟨(e.val.1, e.val.2.2, e.val.2.1), hrev e e.property⟩
  let W : WindowFamily M.toFilteredLieGroup (Fin m) :=
    ⟨fun a => (V a).window.v, h, hh, windows_separated (fun a => (V a).window) h hh hlen hdisj,
      fun a => (V a).g, had⟩
  let I : Incidence (Fin m) (Fin records.card) :=
    { src := fun i => (index.symm i).val.2.1.1
      dst := fun i => (index.symm i).val.2.2.1
      p := fun i => (index.symm i).val.2.2.2
      q := fun i => (index.symm i).val.2.1.2
      reverse := fun i => index (rev (index.symm i))
      reverse_involutive := fun i => by simp [rev]
      reverse_src := fun i => by simp [rev]
      reverse_dst := fun i => by simp [rev]
      reverse_p := fun i => by simp [rev]
      reverse_q := fun i => by simp [rev] }
  have hwindow (a) : window W a = (V a).window := by
    change (⟨(V a).window.v, h⟩ : ShortInterval) = _
    rw [← hlen a]
  have hlabels (r : ↥records) :
      PrimeInBand T r.val.2.1.2 ∧ PrimeInBand T r.val.2.2.2 := by
    obtain ⟨hz, ha, hb, _⟩ := hrecords r r.property
    exact ⟨(hcell _ hz _ ha).1, (hcell _ hz _ hb).1⟩
  have hgap (i) : |(I.p i : ℝ) * position W (I.src i) -
      (I.q i : ℝ) * position W (I.dst i)| ≤ 4 * T := by
    let r := index.symm i
    obtain ⟨hz, ha, hb, _⟩ := hrecords r r.property
    exact cell_position_bound hh hT (hcell _ hz _ ha).1 (hcell _ hz _ hb).1
      (hcell _ hz _ ha).2 (hcell _ hz _ hb).2
  have hmu (a p q) : SpRecordsSpec.multiplicity I a p q ≤ 2 := by
    let filter := records.filter fun e => e.2.1 = (a,q) ∧ e.2.2.2 = p
    have hu : filter.card ≤ 2 :=
      cell_record_multiplicity cells members (fun ip => ((V ip.1).window.divide (ip.2 : ℝ)).v)
        (div_pos hh hT) (fun z hz ip hip => (hcell z hz ip hip).2) hmult records
        (fun e he' => ⟨(hrecords e he').1, (hrecords e he').2.1, (hrecords e he').2.2.1⟩)
        a p q
    let original : Finset (Fin records.card) :=
      Finset.univ.filter fun i => I.src i = a ∧ I.p i = p ∧ I.q i = q
    have hcard : SpRecordsSpec.multiplicity I a p q = original.card := by
      unfold SpRecordsSpec.multiplicity
      congr 1
      ext i
      simp [original]
    rw [hcard]
    apply le_trans _ hu
    have hmap : Set.MapsTo (fun i => (index.symm i).val) (↑original : Set (Fin records.card))
        (↑filter : Set (IndexedRecord m)) := by
      intro i hi
      change i ∈ original at hi
      have hm := (Finset.mem_filter.mp hi).2
      change (index.symm i).val ∈ filter
      exact Finset.mem_filter.mpr ⟨(index.symm i).property, Prod.ext hm.1 hm.2.2, hm.2.1⟩
    exact Finset.card_le_card_of_injOn _ hmap (fun i _ j _ h => index.symm.injective (Subtype.ext h))
  let A : ComparisonGraph M d (Fin m) (Fin records.card) C :=
    { windows := W
      Y := Y
      Y_pos := hY
      T := T
      T_pos := hT
      positions := fun a => by
        dsimp only [W, position, N]
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact ⟨div_le_div_of_nonneg_right (hpos a).1 hh.le,
          div_le_div_of_nonneg_right (hpos a).2 hh.le⟩
      incidence := I
      distinct_labels := fun i => (hrecords _ (index.symm i).property).2.2.2.symm
      position_comparison := fun i => hC ▸ hgap i
      J₀ := 2
      multiplicity_le := hmu
      basis := B.basis
      lattice := Λ
      isLattice := hlat
      contains_original := hcontains
      diameter := diam
      diameter_ge := by linarith
      error := E ∘ index.symm
      rightFactor := γ ∘ index.symm
      comparison := fun i => by
        have h := he (index.symm i)
        refine ⟨(hlabels _).2, (hlabels _).1, (hgap i).trans ?_, h.1, h.2.1, ?_, ?_⟩
        · exact mul_le_mul_of_nonneg_right hdiam hT.le
        · rw [hwindow]
          exact h.2.2.1
        · rw [hwindow]
          exact h.2.2.2 }
  exact ⟨A, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    fun i => ⟨index.symm i, rfl, rfl, rfl⟩⟩


private theorem diameter_smooth {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    {I : ShortInterval} {D : ℝ} {E : ℝ → G.G}
    (h : HasDiameter M.toFilteredLieGroup B.basis I D E) :
    B.smoothOn E I (D ^ ((k + 1) * k)) := by
  obtain ⟨_, hI, hD, hA, c, hc, hbound⟩ := h
  refine ⟨hA, hI, c, fun m => ?_, hc⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨j, hj⟩ := weight_exists (F := M.toFilteredLieGroup) (b := B.basis) i
  obtain ⟨hl, hz⟩ := hbound i j hj m
  by_cases hm : (m : ℕ) ≤ j
  · exact (hl hm).trans (pow_le_pow_right₀ (by linarith)
      (Nat.sub_le _ _ |>.trans (Nat.mul_le_mul_left _ (weight_le hj))))
  · rw [hz (Nat.lt_of_not_ge hm), abs_zero]
    positivity

/-- Form both diameter estimates by restricting the double-cell comparisons
to the two actual divided windows. -/
private theorem divided_error_bounds (k d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ {G : NilpotentLieGroup.{u,v}} {M : FilteredNilmanifold G k}
      (B : AdaptedIntegralBasis M d) (U : ℝ), 4 ≤ U →
      B.structureConstantsHeightAtMost U →
      ∀ (z h T : ℝ) (I₁ I₂ : ShortInterval) (p q : ℕ) (E₁ E₂ : ℝ → G.G),
        0 < h → 0 < T → I₁.length = h → I₂.length = h →
        PrimeInBand T p → PrimeInBand T q →
        let J := (⟨z, 2 * (h / T)⟩ : ShortInterval)
        let J₁ := I₁.divide (p : ℝ)
        let J₂ := I₂.divide (q : ℝ)
        J₁.v ∈ Set.Ico z (z + h / T) → J₂.v ∈ Set.Ico z (z + h / T) →
        B.smoothOn E₁ J U → B.smoothOn E₂ J U →
        HasDiameter M.toFilteredLieGroup B.basis J₁ (U ^ c) (fun t => E₁ t * (E₂ t)⁻¹) ∧
        HasDiameter M.toFilteredLieGroup B.basis J₂ (U ^ c) (fun t => (E₁ t * (E₂ t)⁻¹)⁻¹) := by
  obtain ⟨c, hC⟩ := @Diam.fixedOperations.{u,v} k d
  refine ⟨c * 3 + 1, by omega, ?_⟩
  intro G M B U hU hB z h T I₁ I₂ p q E₁ E₂ hh hT hl₁ hl₂ hp hq
  dsimp only
  intro hx hy he₁ he₂
  have h2 : 2 ≤ U := by linarith
  have hD₁ := smooth_diameter B he₁ h2 le_rfl
  have hD₂ := smooth_diameter B he₂ h2 le_rfl
  let J : ShortInterval := ⟨z, 2 * (h / T)⟩
  let F := M.toFilteredLieGroup
  let E : ℝ → G.G := fun t => E₁ t * (E₂ t)⁻¹
  have hop (I : ShortInterval) (p : ℕ) (hp : PrimeInBand T p) (hl : I.length = h)
      (hx : (I.divide (p : ℝ)).v ∈ Set.Ico z (z + h / T)) :
      DiamSpec.ErrorConstruction F B.basis U U 3 (I.divide (p : ℝ)) E := by
    have hp0 := hT.trans_le hp.2.1
    have hell := div_pos hh hT
    have hlen : (I.divide (p : ℝ)).length = h / (p : ℝ) := by
      change I.length / _ = _
      rw [hl]
    have hlen' := div_pos hh hp0
    have hsmall : h / (p : ℝ) ≤ h / T := div_le_div_of_nonneg_left hh.le hT hp.2.1
    have hscale : |(1 : ℝ) * (I.divide (p : ℝ)).length / J.length| ≤ U := by
      rw [one_mul, hlen, abs_of_nonneg (div_nonneg hlen'.le (by dsimp [J]; positivity))]
      apply (div_le_iff₀ (by dsimp [J]; positivity)).2
      change _ ≤ U * (2 * (h / T))
      nlinarith
    have hshift : |(1 * (I.divide (p : ℝ)).v + 0 - J.v) / J.length| ≤ U * U := by
      simp only [one_mul, add_zero]
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.1) (by dsimp [J]; positivity))]
      apply (div_le_iff₀ (by dsimp [J]; positivity)).2
      change (I.divide (p : ℝ)).v - z ≤ U * U * (2 * (h / T))
      exact (show (I.divide (p : ℝ)).v - z ≤ h / T by linarith [hx.2]).trans
        (by simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ U * U * 2 by nlinarith) hell.le)
    have hc : DiamSpec.ErrorConstruction F B.basis U U 2 J E :=
      .mul (.input hD₁) (.inv (.input hD₂))
    simpa only [one_mul, add_zero] using
      (.affine hc (hlen ▸ hlen') hscale hshift :
        DiamSpec.ErrorConstruction F B.basis U U 3 (I.divide (p : ℝ))
          (fun t => E (1 * t + 0)))
  have hcoord : ∀ i j l, |B.basis.repr ⁅B.basis i, B.basis j⁆ l| ≤ U :=
    fun i j l => Diam.abs_le_of_rationalEntryHeightAtMost (hB i j l)
  have hbound (I : ShortInterval) (p : ℕ) (hp : PrimeInBand T p) (hl : I.length = h)
      (hx : (I.divide (p : ℝ)).v ∈ Set.Ico z (z + h / T)) :=
    hC G F B.basis U U h2 hcoord 3 _ E (hop I p hp hl hx)
  rw [pow_succ]
  exact ⟨hbound I₁ p hp hl₁ hx, Diam.diameterInv _ _ _ (hbound I₂ q hq hl₂ hy)⟩

private theorem fromCoords_eq {G : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (x : Fin d → ℝ) :
    ChartSpec.fromCoords b x = b.equivFun.symm x := by
  rw [Module.Basis.equivFun_symm_apply]
  rfl

private theorem unit_entry (x : ℝ) (h : x = 0 ∨ x = 1) {H : ℝ} (hH : 1 ≤ H) :
    RationalEntryHeightAtMost x H := by
  rcases h with rfl | rfl
  · exact ⟨0, by norm_num, by simpa [rationalHeight] using hH⟩
  · exact ⟨1, by norm_num, by simpa [rationalHeight] using hH⟩

set_option maxHeartbeats 600000 in
private theorem central_series_exponential (G : NilpotentLieGroup.{u,v}) (j : ℕ) :
    ((⊤ : Subgroup G.G).lowerCentralSeries j : Set G.G) =
      G.exp '' (LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra j : Set G.Algebra) := by
  induction j with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, LieModule.lowerCentralSeries_zero]
    change Set.univ = G.exp '' Set.univ
    rw [Set.image_univ, Set.range_eq_univ.mpr (Bch.diffeomorphism G).2.1.surjective]
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
      Subgroup.commutator_comm]
    exact Bch.idealCommutator G _ _ ih

private theorem lowerCentral_spanned {G : NilpotentLieGroup.{u,v}} {D k d : ℕ}
    (M : FilteredNilmanifold G (d * filtrationStretch D k d))
    (B : AdaptedIntegralBasis M d) (he : 0 < filtrationStretch D k d)
    (hl : ∀ j, M.layer j = characteristicLayer G D k d j) (j : ℕ) :
    ∃ S : Set (Fin d), (G.lowerCentral j).toSubmodule = Submodule.span ℝ (B.basis '' S) := by
  let e := filtrationStretch D k d
  let i := e * (j - 1) + 1
  have he' : 0 < e := he
  have hceil : i ⌈/⌉ e = (j - 1) + 1 := by
    apply le_antisymm
    · apply (ceilDiv_le_iff_le_mul he').2
      dsimp [i]
      rw [Nat.mul_add, mul_one]
      omega
    · by_contra! hbad
      have hh : i ⌈/⌉ e ≤ j - 1 := by omega
      have hle := (ceilDiv_le_iff_le_mul he').1 hh
      dsimp [i] at hle
      omega
  obtain ⟨S, hS⟩ := basis_adapted B i
  refine ⟨S, SetLike.coe_injective ?_⟩
  rw [← hS]
  change (G.lowerCentral j : Set G.Algebra) = G.exp ⁻¹' ((M.layer i : Subgroup G.G) : Set G.G)
  rw [hl, characteristicLayer, show filtrationStretch D k d = e from rfl,
    hceil, Nat.add_sub_cancel, central_series_exponential]
  exact (Set.preimage_image_eq _ (Bch.diffeomorphism G).1.injective).symm

private theorem quotient_coordinates {G : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (I : LieIdeal ℝ G.Algebra)
    (S : Set (Fin d)) (hI : I.toSubmodule = Submodule.span ℝ (b '' S)) :
    ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (G.Algebra ⧸ I))
      (J : (G.Algebra ⧸ I) →ₗ[ℝ] G.Algebra) (i : Fin e ↪ Fin d),
      Function.RightInverse J I.mkQ ∧
      (∀ j l, a.repr (I.mkQ (b j)) l = if j = i l then 1 else 0) ∧
      (∀ l, J (a l) = b (i l)) := by
  classical
  let e := Fintype.card {j : Fin d // j ∉ S}
  let ind := Fintype.equivFin {j : Fin d // j ∉ S}
  let i : Fin e ↪ Fin d := ind.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let coord : G.Algebra →ₗ[ℝ] (Fin e → ℝ) :=
    LinearMap.pi (fun l => (Finsupp.lapply (i l)).comp b.repr.toLinearMap)
  have hcoord (x : G.Algebra) (l : Fin e) : coord x l = b.repr x (i l) := rfl
  let lift : (Fin e → ℝ) →ₗ[ℝ] G.Algebra :=
    (Pi.basisFun ℝ (Fin e)).constr ℝ (fun l => b (i l))
  have hlift (l : Fin e) : lift (Pi.single l 1) = b (i l) := by simp [lift]
  have hr : Function.RightInverse lift coord := by
    have heq : coord.comp lift = LinearMap.id := by
      apply (Pi.basisFun ℝ (Fin e)).ext
      intro l
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply, hlift]
      ext m
      rw [hcoord, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
      simp only [i.injective.eq_iff, eq_comm]
    intro x
    exact LinearMap.congr_fun heq x
  have hk : LinearMap.ker coord = I.toSubmodule := by
    rw [hI]
    ext x
    rw [LinearMap.mem_ker, b.mem_span_image]
    constructor
    · intro hx j hj
      by_contra hjs
      have hz := congrFun hx (ind ⟨j,hjs⟩)
      change b.repr x (i (ind ⟨j,hjs⟩)) = 0 at hz
      have hi : i (ind ⟨j,hjs⟩) = j := by simp [i]
      exact Finsupp.mem_support_iff.mp hj (hi ▸ hz)
    · intro hx
      funext l
      change b.repr x (i l) = 0
      apply Finsupp.notMem_support_iff.mp
      exact fun hl => (ind.symm l).property (hx hl)
  let L : (G.Algebra ⧸ I) ≃ₗ[ℝ] (Fin e → ℝ) :=
    (Submodule.quotEquivOfEq _ _ hk.symm).trans (coord.quotKerEquivOfSurjective hr.surjective)
  have hL (x : G.Algebra) : L (I.mkQ x) = coord x := rfl
  let a := (Pi.basisFun ℝ (Fin e)).map L.symm
  have harepr (x : G.Algebra ⧸ I) (l : Fin e) : a.repr x l = L x l := by simp [a]
  have ha (l : Fin e) : L (a l) = Pi.single l 1 := by simp [a]
  refine ⟨e, a, lift.comp L.toLinearMap, i, ?_, ?_, ?_⟩
  · intro x
    apply L.injective
    exact (hL _).trans (hr (L x))
  · intro j l
    rw [harepr, hL, hcoord, Module.Basis.repr_self, Finsupp.single_apply]
  · intro l
    change lift (L (a l)) = _
    rw [ha, hlift]

private theorem quotient_log_grids {G : NilpotentLieGroup.{u,v}} {d e inner outer : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (I : LieIdeal ℝ G.Algebra)
    (a : Module.Basis (Fin e) ℝ (G.Algebra ⧸ I))
    (J : (G.Algebra ⧸ I) →ₗ[ℝ] G.Algebra) (i : Fin e ↪ Fin d)
    (hJ : Function.RightInverse J I.mkQ)
    (ha : ∀ j l, a.repr (I.mkQ (b j)) l = if j = i l then 1 else 0)
    (hJi : ∀ l, J (a l) = b (i l)) (Γ : Subgroup G.G) (H : ℝ)
    (ho : (outer : ℝ) ≤ H) (hi : (inner : ℝ) ≤ H)
    (hg : GridsSpec.HasLogarithmicGrids b Γ outer inner) :
    QuotientLogGrids I a Γ H := by
  classical
  have hcoord (x : G.Algebra) (l : Fin e) :
      a.repr (I.mkQ x) l = b.repr x (i l) := by
    have hlin : (Finsupp.lapply l).comp (a.repr.toLinearMap.comp I.mkQ) =
        (Finsupp.lapply (i l)).comp b.repr.toLinearMap := by
      apply b.ext
      intro j
      change a.repr (I.mkQ (b j)) l = b.repr (b j) (i l)
      rw [ha, Module.Basis.repr_self, Finsupp.single_apply]
    exact LinearMap.congr_fun hlin x
  refine ⟨outer, inner, hg.1, hg.2.1, ho, hi, ?_, ?_⟩
  · intro z
    let x := a.equivFun.symm (fun j => (inner : ℝ) * (z j : ℝ))
    let w (j : Fin d) : ℤ := if h : ∃ l, i l = j then z (Classical.choose h) else 0
    have hw (l : Fin e) : w (i l) = z l := by
      have he : ∃ l', i l' = i l := ⟨l, rfl⟩
      simp only [w, dif_pos he, i.injective (Classical.choose_spec he)]
    let y := ChartSpec.fromCoords b (fun j => (inner : ℝ) * (w j : ℝ))
    refine ⟨G.exp y, hg.2.2.1 w, ?_⟩
    change I.mkQ (G.log (G.exp y)) = x
    rw [(Bch.diffeomorphism G).1]
    apply a.ext_elem
    intro l
    rw [hcoord]
    dsimp only [y]
    rw [fromCoords_eq]
    change b.equivFun (b.equivFun.symm _) (i l) = a.equivFun x l
    simp only [x, LinearEquiv.apply_symm_apply, hw]
  · rintro _ ⟨g, hg', rfl⟩ l
    obtain ⟨z, hz⟩ := hg.2.2.2 g hg'
    refine ⟨z (i l), ?_⟩
    rw [hcoord]
    change (outer : ℝ) * ChartSpec.logCoords b g (i l) = _
    rw [hz (i l), mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hg.1.ne')]

private theorem cast_height_mono {x H H' : ℝ} (h : H ≤ H') :
    RationalEntryHeightAtMost x H → RationalEntryHeightAtMost x H' :=
  fun ⟨r, hr, hh⟩ => ⟨r, hr, hh.trans h⟩

private theorem coordinate_change_grids {G : NilpotentLieGroup.{u,v}} {d M inner outer : ℕ}
    (a b : Module.Basis (Fin d) ℝ G.Algebra) (Γ : Subgroup G.G)
    (hM : 1 ≤ M) (hi : inner ≤ M) (ho : outer ≤ M)
    (hchange : GridsSpec.BoundedChange b a M)
    (hgrid : GridsSpec.HasLogarithmicGrids a Γ outer inner) :
    ∃ q r, q ≤ GridsSpec.budget d M 1 ∧ r ≤ GridsSpec.budget d M 1 ∧
      GridsSpec.HasLogarithmicGrids b Γ r q := by
  let L := a.equivFun.symm.trans b.equivFun
  have hL (i j) : RationalEntryHeightAtMost (L (Pi.single j 1) i) M := by
    simpa [L, Module.Basis.equivFun_symm_apply, Pi.single_apply] using hchange.1 j i
  have hJ (i j) : RationalEntryHeightAtMost (L.symm (Pi.single j 1) i) M := by
    simpa [L, Module.Basis.equivFun_symm_apply, Pi.single_apply] using hchange.2 j i
  simpa only [Subgroup.map_id] using
    GridsInducedCoordinates.logarithmicGrids_map a b Γ (MonoidHom.id _)
      L.toLinearMap L.symm.toLinearMap (fun x => L.apply_symm_apply x) hM le_rfl hi ho hL hJ
      (fun x => by simp [GridsInducedCoordinatesSpec.expCoords, L]) hgrid

open private cutoff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Diam
open private budget_mono_input from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice
open private budget_mono_depth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem lattice_cover (D k d : ℕ) :
    ∃ A c : ℕ, 0 < A ∧
    ∀ {G : NilpotentLieGroup.{u,v}}
      (M : FilteredNilmanifold G (d * filtrationStretch D k d))
      (B : AdaptedIntegralBasis M d) (U q : ℕ),
      4 ≤ U → 0 < q → q ≤ U → 0 < filtrationStretch D k d →
      ChartSpec.RationalBasis B.basis U →
      (∀ j, M.layer j = characteristicLayer G D k d j) →
      ∃ (Λ : Subgroup G.G) (H : ℝ),
        H ≤ (A : ℝ) * (U : ℝ) ^ c ∧ ControlledModel M Λ B.basis H ∧
        ∀ p : M.toFilteredLieGroup.AdaptedPolynomial,
          NormalSublatticeSpec.CoefficientGrid B.basis q p → M.OnGrid 1 Λ p.eval := by
  classical
  let K := d * filtrationStretch D k d
  obtain ⟨c₁, hcover⟩ := NormalSublattice.cover.{u,v} K K
  obtain ⟨c₂, hgrid⟩ := Grids.ambientGrids.{u,v} K K
  let c₃ := max c₁ c₂ + c₂ + 1
  obtain ⟨c₄, hc₄⟩ := Grids.budget.2.1 d (c₃ + c₂ + 3)
  refine ⟨2 ^ c₄, 2 * c₄, pow_pos (by decide) _, ?_⟩
  intro G M B U q hU hq hqU he hB hfil
  let V := U * U
  have hU1 : 1 ≤ U := by omega
  have hUV : U ≤ V := Nat.le_mul_of_pos_right U hU1
  have hV : 1 ≤ V := hU1.trans hUV
  let M₁ := GridsSpec.budget d V c₃
  have hVM : V ≤ M₁ := GridsInducedCoordinates.inputHeight_le_budget hV
  have hM₁ : 1 ≤ M₁ := hV.trans hVM
  have hcut := cutoff M.toFilteredLieGroup
  obtain ⟨_, Y, _, B', _, _, _, hsub, hcov⟩ :=
    hcover G d U M B B.basis hcut hU1 hB
      (fun i j => by
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        apply unit_entry (hH := by exact_mod_cast hU1)
        split_ifs <;> simp) q hq
  obtain ⟨_, _, hcontains, _, hchange, _, _, _, hB', _⟩ := hcov
  have hbudget : GridsSpec.budget d (U * q) c₁ ≤ M₁ := by
    apply (budget_mono_input (Nat.mul_le_mul_left U hqU)).trans
    exact budget_mono_depth hV (by dsimp [c₃]; omega)
  obtain ⟨i₀,o₀,hi₀,ho₀,hg₀,_⟩ := hgrid G d U M B hcut hU1 hB
  have hgrid₁_le : GridsSpec.budget d U c₂ ≤ M₁ :=
    (budget_mono_input hUV).trans (budget_mono_depth hV (by dsimp [c₃]; omega))
  obtain ⟨i₁,o₁,hi₁,ho₁,hg₁,_⟩ :=
    hgrid G d M₁ Y B' hcut hM₁ (fun i j l => cast_height_mono (by exact_mod_cast hbudget) (hB' i j l))
  let M₂ := GridsSpec.budget d V (c₃ + c₂ + 1)
  have hM12 : M₁ ≤ M₂ := budget_mono_depth hV (by omega)
  have hgrid₂_le : GridsSpec.budget d M₁ c₂ ≤ M₂ :=
    GridsInducedCoordinates.iteratedBudget_comp hV
  have hM₂ : 1 ≤ M₂ := hM₁.trans hM12
  obtain ⟨i₂,o₂,hi₂,ho₂,hg₂⟩ :=
    coordinate_change_grids B'.basis B.basis Y.lattice hM₂
      (hi₁.trans hgrid₂_le) (ho₁.trans hgrid₂_le)
      ⟨fun i j => cast_height_mono (by exact_mod_cast hbudget.trans hM12) (hchange.1 i j),
       fun i j => cast_height_mono (by exact_mod_cast hbudget.trans hM12) (hchange.2 i j)⟩ hg₁
  let H' := GridsSpec.budget d V (c₃ + c₂ + 3)
  have hMH' : M₁ ≤ H' := budget_mono_depth hV (by omega)
  have hgrid₃_le : GridsSpec.budget d M₂ 1 ≤ H' :=
    GridsInducedCoordinates.iteratedBudget_comp hV
  have hHU : (U : ℝ) ≤ H' := by exact_mod_cast hUV.trans (hVM.trans hMH')
  have hU4 : (4 : ℝ) ≤ U := by exact_mod_cast hU
  have hH₁ : 1 ≤ (H' : ℝ) := by linarith
  have hB_H (i j l : Fin d) := cast_height_mono hHU (hB i j l)
  refine ⟨Y.lattice, H', ?_, ⟨by linarith, Y.isLattice, hsub, basis_adapted B, hB_H,
    ⟨B, ?_, ?_, hB_H⟩, ?_, ?_, ?_⟩, ?_⟩
  · have h := hc₄ V hV
    change H' ≤ (2 * V) ^ c₄ at h
    exact_mod_cast (show H' ≤ 2 ^ c₄ * U ^ (2 * c₄) by
      convert h using 1
      dsimp [V]
      rw [mul_pow, ← pow_two U, pow_mul])
  · intro i j
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    apply unit_entry (hH := hH₁)
    split_ifs <;> simp
  · intro i j
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    apply unit_entry (hH := hH₁)
    split_ifs <;> simp
  · exact ⟨o₀, i₀, by exact_mod_cast ho₀.trans (hgrid₁_le.trans hMH'),
      by exact_mod_cast hi₀.trans (hgrid₁_le.trans hMH'), hg₀⟩
  · exact ⟨o₂, i₂, by exact_mod_cast ho₂.trans hgrid₃_le,
      by exact_mod_cast hi₂.trans hgrid₃_le, hg₂⟩
  · intro j
    obtain ⟨S, hS⟩ := lowerCentral_spanned M B he hfil j
    obtain ⟨e,a,J,i,hJ,ha,hi⟩ := quotient_coordinates B.basis (G.lowerCentral j) S hS
    refine ⟨e,a,J,hJ, ?_, ?_, ?_,
      quotient_log_grids B.basis _ a J i hJ ha hi _ _ ?_ ?_ hg₀,
      quotient_log_grids B.basis _ a J i hJ ha hi _ _ ?_ ?_ hg₂⟩
    · intro j l
      rw [ha]
      apply unit_entry (hH := hH₁)
      split_ifs <;> simp
    · intro j l
      rw [hi, Module.Basis.repr_self, Finsupp.single_apply]
      apply unit_entry (hH := hH₁)
      split_ifs <;> simp
    · intro x y z
      have hp (l : Fin e) : (G.lowerCentral j).mkQ (B.basis (i l)) = a l := by
        rw [← hi]
        exact hJ _
      rw [← hp x, ← hp y]
      change RationalEntryHeightAtMost
        (a.repr ((G.lowerCentral j).mkQ ⁅B.basis (i x), B.basis (i y)⁆) z) H' 
      have hcoord (v : G.Algebra) :
          a.repr ((G.lowerCentral j).mkQ v) z = B.basis.repr v (i z) := by
        have hlin : (Finsupp.lapply z).comp (a.repr.toLinearMap.comp (G.lowerCentral j).mkQ) =
            (Finsupp.lapply (i z)).comp B.basis.repr.toLinearMap := by
          apply B.basis.ext
          intro j
          change a.repr ((G.lowerCentral _).mkQ (B.basis j)) z = B.basis.repr (B.basis j) (i z)
          rw [ha, Module.Basis.repr_self, Finsupp.single_apply]
        exact LinearMap.congr_fun hlin v
      rw [hcoord]
      exact hB_H _ _ _
    · exact_mod_cast ho₀.trans (hgrid₁_le.trans hMH')
    · exact_mod_cast hi₀.trans (hgrid₁_le.trans hMH')
    · exact_mod_cast ho₂.trans hgrid₃_le
    · exact_mod_cast hi₂.trans hgrid₃_le
  · intro p hp
    refine ⟨⟨p,rfl⟩, ?_⟩
    intro n
    rw [one_mul]
    let x : G.Algebra := ∑ j : Fin (K + 1), (n : ℝ) ^ (j : ℕ) • p.coefficient j
    have hden : B.basis.equivFun x ∈ GridsSpec.DenominatorGrid d q := by
      intro i
      choose z hz using fun j => hp j i
      refine ⟨∑ j : Fin (K + 1), n ^ (j : ℕ) * z j, ?_⟩
      change (q : ℝ) * B.basis.repr x i = _
      simp only [x, map_sum, Finsupp.finsetSum_apply,
        map_smul, Finsupp.smul_apply, smul_eq_mul, hz, Int.cast_sum, Int.cast_mul, Int.cast_pow]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [show (q : ℝ) ≠ 0 by positivity]
    change G.exp x ∈ Y.lattice
    simpa only [GridsSpec.expCoords, LinearEquiv.symm_apply_apply] using
      (hcontains _ hden).1

private theorem combine_cells {G : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    (V : Fin m → WindowTest M) (Y h T : ℝ) (U : ℕ) (hU : 4 ≤ U)
    (cells : Finset ℤ) (members : ℤ → Finset (Fin m × ℕ))
    (hlarge : 4 * (U : ℝ) ^ (4*d*d+3) ≤ (primeCount T : ℝ))
    (hcells : N Y h / (U : ℝ) ≤ (cells.card : ℝ))
    (hmem : ∀ z ∈ cells,
      (primeCount T : ℝ) / (U : ℝ) ≤ ((members z).card : ℝ) ∧
      (∀ p : ℕ, ((members z).filter fun a => a.2 = p).card ≤ 2) ∧
      ∃ edges : Finset ((Fin m × ℕ) × (Fin m × ℕ)),
        ((members z).card : ℝ) ^ 2 / (U : ℝ) ≤ (edges.card : ℝ) ∧
        ∀ e ∈ edges, e.1 ∈ members z ∧ e.2 ∈ members z ∧
          ∃ (φ : G.G ≃* G.G) (E γ : ℝ → G.G),
            SpPairSpec.RationalAutomorphismAtMost B φ U ∧
            B.smoothOn E ⟨(z : ℝ) * (h/T), 2 * (h/T)⟩ U ∧ B.denominatorAtMost γ U ∧
            ∀ t, FilteredNilmanifold.dilate (e.1.2 : ℝ) (V e.1.1).g t =
              E t * φ (FilteredNilmanifold.dilate (e.2.2 : ℝ) (V e.2.1).g t) * γ t) :
    ∃ q : ℕ, 0 < q ∧ q ≤ U ∧
      ∃ records : Finset (IndexedRecord m),
        N Y h * (primeCount T : ℝ) ^ 2 / (2 * (U : ℝ) ^ (2 * (4*d*d+3) + 2)) ≤
          (records.card : ℝ) ∧
        (∀ e ∈ records, e.1 ∈ cells ∧ e.2.1 ∈ members e.1 ∧ e.2.2 ∈ members e.1 ∧
          e.2.1.2 ≠ e.2.2.2) ∧
        (∀ e ∈ records, (e.1, e.2.2, e.2.1) ∈ records) ∧
        ∀ e ∈ records, ∃ (E₁ E₂ : ℝ → G.G) (p₁ p₂ : M.toFilteredLieGroup.AdaptedPolynomial),
          B.smoothOn E₁ ⟨(e.1 : ℝ) * (h/T), 2 * (h/T)⟩ U ∧
          B.smoothOn E₂ ⟨(e.1 : ℝ) * (h/T), 2 * (h/T)⟩ U ∧
          NormalSublatticeSpec.CoefficientGrid B.basis q p₁ ∧
          NormalSublatticeSpec.CoefficientGrid B.basis q p₂ ∧
          ∀ t, FilteredNilmanifold.dilate (e.2.1.2 : ℝ) (V e.2.1.1).g t =
            (E₁ t * (E₂ t)⁻¹) * FilteredNilmanifold.dilate (e.2.2.2 : ℝ) (V e.2.2.1).g t *
              ((p₂.eval t)⁻¹ * p₁.eval t) := by
  classical
  let a := 4*d*d+3
  let Δ : ℝ := (U : ℝ) ^ a
  let P : ℝ := primeCount T
  let g (ip : Fin m × ℕ) := FilteredNilmanifold.dilate (ip.2 : ℝ) (V ip.1).g
  let J (z : ℤ) : ShortInterval := ⟨(z : ℝ) * (h/T), 2 * (h/T)⟩
  have hU0 : 0 < U := by omega
  have hUr : (4 : ℝ) ≤ U := by exact_mod_cast hU
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hP : 0 < P := lt_of_lt_of_le (by positivity : 0 < 4 * Δ) hlarge
  have hcolor :
      (((((2 * U + 1) * (U + 1)) ^ (d * d)) * U : ℕ) : ℝ) ≤
        (U : ℝ) ^ (4*d*d+1) := by
    push_cast
    rw [pow_succ, show 4*d*d = 4*(d*d) by ring, pow_mul (U : ℝ) 4 (d*d)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg U)
    apply pow_le_pow_left₀ (by positivity)
    calc
      (2 * (U : ℝ) + 1) * ((U : ℝ) + 1) ≤ (U : ℝ) ^ 2 * (U : ℝ) ^ 2 :=
        mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hselect (z : ↥cells) :
      ∃ q : ℕ, 0 < q ∧ q ≤ U ∧
        ∃ leaves ⊆ members z,
          P / Δ ≤ (leaves.card : ℝ) ∧
          ∃ (ref : ℝ → G.G) (E γ : (Fin m × ℕ) → ℝ → G.G),
            ∀ x ∈ leaves, B.smoothOn (E x) (J z) U ∧
              (∃ p : M.toFilteredLieGroup.AdaptedPolynomial,
                p.eval = γ x ∧ NormalSublatticeSpec.CoefficientGrid B.basis q p) ∧
              ∀ t, g x t = E x t * ref t * γ x t := by
    obtain ⟨hm, hd, edges, hEdge, hE⟩ := hmem z z.property
    have hm0 : 0 < ((members z).card : ℝ) := (div_pos hP (by positivity)).trans_le hm
    have hmne : (members z).Nonempty := Finset.card_pos.mp (by exact_mod_cast hm0)
    obtain ⟨q, hq, hqU, leaves, hsub, hcnt, ref, E, γ, hout⟩ :=
      cell_comparisons B g (J z) U hU0 (members z) edges hmne hE
    refine ⟨q,hq,hqU,leaves,hsub,?_,ref,E,γ,hout⟩
    have hs : (edges.card : ℝ) ≤ ((members z).card : ℝ) *
        (U : ℝ) ^ (4*d*d+1) * leaves.card := by
      have hh : (edges.card : ℝ) ≤ ((members z).card : ℝ) *
          (((((2 * U + 1) * (U + 1)) ^ (d*d)) * U : ℕ) : ℝ) * leaves.card := by exact_mod_cast hcnt
      exact hh.trans (by gcongr)
    have hs' := (div_le_iff₀ (show (0 : ℝ) < U by positivity)).1 (hEdge.trans hs)
    have hcancel : ((members z).card : ℝ) ≤ (U : ℝ) ^ (4*d*d+2) * leaves.card := by
      apply le_of_mul_le_mul_left _ hm0
      rw [show 4*d*d+2 = (4*d*d+1)+1 by omega, pow_succ]
      convert hs' using 1 <;> ring
    apply (div_le_iff₀ hΔ).2
    have hm' := (div_le_iff₀ (show (0 : ℝ) < U by positivity)).1 hm
    apply hm'.trans
    have hg := mul_le_mul_of_nonneg_right hcancel (show (0 : ℝ) ≤ U by positivity)
    convert hg using 1
    dsimp [Δ, a]
    rw [show 4*d*d+3 = (4*d*d+2)+1 by omega, pow_succ]
    ring
  choose q hq hqU leaves hsub hleaf ref E γ hE using hselect
  let pairs (z : ↥cells) := ((leaves z) ×ˢ (leaves z)).filter fun e => e.1.2 ≠ e.2.2
  let tag (z : ↥cells) :
      ((Fin m × ℕ) × (Fin m × ℕ)) ↪ IndexedRecord m :=
    ⟨fun e => (z, e), fun _ _ h => congrArg Prod.snd h⟩
  let records₀ : Finset (IndexedRecord m) := Finset.univ.biUnion fun z : ↥cells =>
    (pairs z).map (tag z)
  have htag {z : ↥cells} {e : IndexedRecord m} (he : e ∈ (pairs z).map (tag z)) :
      e.1 = z ∧ e.2 ∈ pairs z := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
    exact ⟨rfl,hp⟩
  have hcard₀ : records₀.card = ∑ z : ↥cells, (pairs z).card := by
    rw [Finset.card_biUnion]
    · simp
    · intro z _ z' _ hne
      apply Finset.disjoint_left.mpr
      intro e he he'
      exact hne (Subtype.ext ((htag he).1.symm.trans (htag he').1))
  have hpaircount (z : ↥cells) : P ^ 2 / (2 * Δ ^ 2) ≤ ((pairs z).card : ℝ) := by
    have hbig : 4 ≤ (leaves z).card := by
      have hn : (4 : ℝ) ≤ (leaves z).card :=
        ((le_div_iff₀ hΔ).2 hlarge).trans (hleaf z)
      exact_mod_cast hn
    apply le_trans _ (different_label_count (leaves z) Prod.snd
      (fun p => (Finset.card_le_card (Finset.filter_subset_filter (fun a => a.2 = p) (hsub z))).trans
        ((hmem z z.property).2.1 p)) hbig)
    rw [mul_comm 2, ← div_div, ← div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hleaf z) 2) (by norm_num)
  have hcnt₀ : N Y h * P ^ 2 / (2 * Δ ^ 2 * U) ≤ (records₀.card : ℝ) := by
    rw [hcard₀, Nat.cast_sum]
    calc
      _ = N Y h / (U : ℝ) * (P ^ 2 / (2 * Δ ^ 2)) := by ring
      _ ≤ (cells.card : ℝ) * (P ^ 2 / (2 * Δ ^ 2)) :=
        mul_le_mul_of_nonneg_right hcells (by positivity)
      _ = ∑ _z : ↥cells, P ^ 2 / (2 * Δ ^ 2) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun z _ => hpaircount z)
  have hcell (e : IndexedRecord m) (he : e ∈ records₀) : e.1 ∈ cells := by
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp he
    exact (htag hz).1 ▸ z.property
  let denom (e : IndexedRecord m) := if h : e.1 ∈ cells then q ⟨e.1,h⟩ else 1
  let rev (e : IndexedRecord m) : IndexedRecord m := (e.1, e.2.2, e.2.1)
  have hrev (e) (he : e ∈ records₀) : rev e ∈ records₀ := by
    obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_map.mpr ⟨(p.2,p.1),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₂,hp₁⟩,hn.symm⟩,rfl⟩⟩
  obtain ⟨q₀,hq₀,hq₀U,hcount,hreversal⟩ :=
    symmetric_denominator_selection records₀ rev denom U hU0 hrev
      (fun e he => by
        simp only [denom, rev, hcell e he, dif_pos]
        exact ⟨hq _, hqU _, trivial⟩)
  let records := records₀.filter fun e => denom e = q₀
  refine ⟨q₀,hq₀,hq₀U,records,?_,?_,hreversal,?_⟩
  · have hcount' : (records₀.card : ℝ) ≤ (U : ℝ) * (records.card : ℝ) := by exact_mod_cast hcount
    have hh : N Y h * P ^ 2 / (2 * Δ ^ 2 * U) / (U : ℝ) ≤ (records.card : ℝ) := by
      apply (div_le_iff₀ (show (0 : ℝ) < U by positivity)).2
      exact hcnt₀.trans (hcount'.trans_eq (mul_comm _ _))
    change N Y h * P ^ 2 / (2 * (U : ℝ) ^ (2 * a + 2)) ≤ _
    convert hh using 1
    rw [div_div]
    congr 1
    dsimp only [Δ]
    rw [pow_add, ← pow_mul, mul_comm 2 a, pow_two (U : ℝ)]
    ring
  · intro e he
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact ⟨z.property,hsub z ha,hsub z hb,hn⟩
  · intro e he
    obtain ⟨hz,hq'⟩ := Finset.mem_filter.mp he
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have hq' : q z = q₀ := by
      change (if h : z.val ∈ cells then q ⟨z.val,h⟩ else 1) = q₀ at hq'
      simpa only [dif_pos z.property] using hq'
    obtain ⟨hEA, ⟨p₁,hp₁,hg₁⟩, ha⟩ := hE z _ ha
    obtain ⟨hEB, ⟨p₂,hp₂,hg₂⟩, hb⟩ := hE z _ hb
    refine ⟨_,_,p₁,p₂,hEA,hEB,hq' ▸ hg₁,hq' ▸ hg₂,?_⟩
    intro t
    change g p.1 t = (E z p.1 t * (E z p.2 t)⁻¹) * g p.2 t *
      ((p₂.eval t)⁻¹ * p₁.eval t)
    rw [hp₁, hp₂]
    exact eliminate_reference ha hb t

open private eventual_full_bin_card eventually_envelope_le_logPower
  eventually_envelope_dominates from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpDivide

theorem comparisonGraph_conditional.{w₀,u₀,v₀}
    (comparison : SpPairSpec.comparisonStatement.{u₀,v₀}) :
    GraphSpec.comparisonGraphStatement.{w₀,u₀,v₀} := by
  classical
  intro ι l X P Y h ν ρ α a b B s D k d second lo hi hLo F
    hscale hweight hrel hlo hhi hhLo hF hk hd hdD
  let k' := d * filtrationStretch D k d
  let a₀ := 4*d*d+3
  let n := 2*a₀+2
  have hstretch : 0 < filtrationStretch D k d := by
    unfold filtrationStretch
    exact Nat.div_pos ((Nat.factorial_le hdD).trans (Nat.le_mul_of_pos_left _ hk)) (Nat.factorial_pos _)
  obtain ⟨C₀,R,hC₀,hR,hcut⟩ := comparisonCutoffs l X P Y h ν ρ α a b B s D k d
    second lo hi hLo F hscale hweight hrel hlo hhi hhLo hF hk hd hdD comparison
  obtain ⟨c,hc,herror⟩ := divided_error_bounds.{u₀,v₀} k' d
  obtain ⟨A,j₀,hA,hcover⟩ := lattice_cover.{u₀,v₀} D k d
  let S := max F (max C₀ R)
  let C := S + 1
  let e := max (max c (c * ((k' + 1) * k'))) (max j₀ n)
  let Z₀ : ℝ := (A : ℝ) + 2
  have hS : 0 < S := hF.trans_le (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,R,hC,hR,?_⟩
  have ht : ∀ᶠ i in l, 1 ≤ tStar (X i) :=
    (tStar_tendsto.comp hscale.1).eventually_ge_atTop 1
  have hb : 0 < b := zero_lt_one.trans hweight.2.2.1
  let ε := b / (8 * (a₀ + 1 : ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have henv := eventually_envelope_le_logPower hscale.1 S ε hε
  have hprime := eventual_full_bin_card PrimeEstimates.dyadicPrimes hscale.1 b hb
  have hL : ∀ᶠ i in l, 1 ≤ L (X i) :=
    (Real.tendsto_log_atTop.comp hscale.1).eventually_ge_atTop 1
  have hpower : ∀ᶠ i in l, 4 * (5 : ℝ) ^ a₀ ≤ L (X i) ^ (b / 8) :=
    ((tendsto_rpow_atTop (show 0 < b / 8 by positivity)).comp
      (Real.tendsto_log_atTop.comp hscale.1)).eventually_ge_atTop _
  have hfinal := eventually_envelope_dominates hscale.1 hS.le
      (show S < C by dsimp [C]; linarith)
      (show 0 < Z₀ * (5 : ℝ) ^ e by dsimp [Z₀]; positivity) e
  filter_upwards [hcut, ht, hprime, hL, hpower, henv, hfinal]
    with i hcut ht hprime hL hpower henv hfinal
  intro h' hlow hhigh G M basis m V Z frequency period R₁
  dsimp only
  intro hfil hlist hcenter hfrequency _ _ _ hR₁ hobs
  obtain ⟨j,cells,members,hTlo,hThi,hcells,hmem⟩ :=
    hcut h' hlow hhigh M basis m V Z frequency R₁ hfil hlist hcenter hfrequency hR₁ hobs
  let T : ℝ := 2 ^ j
  have hT : 0 < T := by dsimp [T]; positivity
  let Q := spectralEnvelope S (X i)
  have hQ : 1 ≤ Q := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  let U := max 4 ⌈Q⌉₊
  have hU : 4 ≤ U := le_max_left _ _
  have hU4 : (4 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hQU : Q ≤ (U : ℝ) :=
    (Nat.le_ceil Q).trans (by exact_mod_cast le_max_right 4 ⌈Q⌉₊)
  have hKU : spectralEnvelope C₀ (X i) ≤ (U : ℝ) :=
    (envelope_mono ht ((le_max_left C₀ R).trans (le_max_right F _))).trans hQU
  have hRU : spectralEnvelope R (X i) ≤ (U : ℝ) :=
    (envelope_mono ht ((le_max_right C₀ R).trans (le_max_right F _))).trans hQU
  have hFU : spectralEnvelope F (X i) ≤ (U : ℝ) :=
    (envelope_mono ht (le_max_left F _)).trans hQU
  have hUQ : (U : ℝ) ≤ 5 * Q := by
    dsimp [U]
    rw [Nat.cast_max]
    exact max_le (by norm_num; linarith)
      ((Nat.ceil_lt_add_one (zero_le_one.trans hQ)).le.trans (by linarith))
  have hZ₀ : 1 ≤ Z₀ := by dsimp [Z₀]; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hbr (e' : ℕ) (he' : e' ≤ e) : Z₀ * (U : ℝ) ^ e' ≤ spectralEnvelope C (X i) := by
    calc
      _ ≤ Z₀ * (U : ℝ) ^ e := by gcongr <;> linarith
      _ ≤ Z₀ * (5 * Q) ^ e := by gcongr
      _ = (Z₀ * (5 : ℝ) ^ e) * Q ^ e := by rw [mul_pow, mul_assoc]
      _ ≤ _ := hfinal
  have hlarge : 4 * (U : ℝ) ^ a₀ ≤ (primeCount T : ℝ) := by
    have hε' : ε * a₀ ≤ b / 8 := by
      dsimp [ε]
      push_cast
      have hp : (0 : ℝ) < 8 * ((a₀ : ℝ) + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      nlinarith
    calc
      _ ≤ 4 * (5 * Q) ^ a₀ := by gcongr
      _ = (4 * (5 : ℝ) ^ a₀) * Q ^ a₀ := by rw [mul_pow, mul_assoc]
      _ ≤ L (X i) ^ (b / 8) * L (X i) ^ (b / 8) := by
        apply mul_le_mul hpower _ (by positivity) (by positivity)
        apply le_trans (pow_le_pow_left₀ (by positivity : 0 ≤ Q) henv _)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hL hε'
      _ = L (X i) ^ (b / 4) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
      _ ≤ (primeCount T : ℝ) := by simpa only [primeCount, ← fullBin_eq_bandPrimes] using hprime j hTlo
  have hB : ChartSpec.RationalBasis basis.basis U :=
    fun i j l => cast_height_mono hFU (hlist.2.2.2.1 i j l)
  have hpos : ∀ v, lo * Y i ≤ (V v).window.v ∧ (V v).window.v ≤ hi * Y i :=
    fun v => ⟨(hlist.2.2.2.2.2 v).1, (hlist.2.2.2.2.2 v).2.1⟩
  have hlen : ∀ v, (V v).window.length = h' := fun v => (hlist.2.2.2.2.2 v).2.2.1
  have had : ∀ v, M.IsAdapted (V v).g := fun v => (hlist.2.2.2.2.2 v).2.2.2.1
  have hcell z hz := (hmem z hz).2.1
  obtain ⟨q,hq,hqU,records,hcount,hrecords,hrev,hcompare⟩ :=
    combine_cells basis V (Y i) h' T U hU cells members hlarge
      ((div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hlist.1.le) (Real.exp_pos _) hKU).trans hcells)
      (fun z hz => by
        obtain ⟨hm, _, hmul, edges, hcnt, hE⟩ := hmem z hz
        refine ⟨(div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _) hKU).trans hm, hmul,
          edges, (div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _) hKU).trans hcnt, ?_⟩
        intro e he
        obtain ⟨h₁,h₂,_,φ,E,γ,hφ,_,hE,hγ,heq⟩ := hE e he
        obtain ⟨L₀,hL₀,hh⟩ := hφ
        obtain ⟨hadE,hJ,cE,hcE,heval⟩ := hE
        obtain ⟨hadγ,b₀,hb₀,hb₀U,cγ,hcγ,hγeq⟩ := hγ
        exact ⟨h₁,h₂,φ,E,γ,⟨L₀,hL₀,fun i j => cast_height_mono hRU (hh i j)⟩,
          ⟨hadE,hJ,cE,fun j => (hcE j).trans hRU,heval⟩,
          ⟨hadγ,b₀,hb₀,hb₀U.trans hRU,cγ,hcγ,hγeq⟩,heq⟩)
  obtain ⟨Λ,H,hH,hmodel,hgrid⟩ := hcover M basis U q hU hq hqU hstretch hB hfil
  let diam : ℝ := (U : ℝ) ^ c
  have hdiam : 4 ≤ diam := hU4.trans (by
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ U by linarith) hc))
  have hfactor (r : ↥records) := hcompare r r.property
  choose E₁ E₂ p₁ p₂ hE₁ hE₂ hg₁ hg₂ heq using hfactor
  let E (r : ↥records) (t : ℝ) := E₁ r t * (E₂ r t)⁻¹
  let γ (r : ↥records) (t : ℝ) := ((p₂ r).eval t)⁻¹ * (p₁ r).eval t
  have hdiameter (r : ↥records) :
      HasDiameter M.toFilteredLieGroup basis.basis
        ((V r.val.2.1.1).window.divide (r.val.2.1.2 : ℝ)) diam (E r) ∧
      HasDiameter M.toFilteredLieGroup basis.basis
        ((V r.val.2.2.1).window.divide (r.val.2.2.2 : ℝ)) diam (fun t => (E r t)⁻¹) := by
    obtain ⟨hc,ha,hb,_⟩ := hrecords r r.property
    obtain ⟨hp,hx⟩ := hcell _ hc _ ha
    obtain ⟨hq,hy⟩ := hcell _ hc _ hb
    exact herror basis U hU4 hB _ h' T _ _ _ _ (E₁ r) (E₂ r) hlist.1 hT
      (hlen _) (hlen _) hp hq hx hy (hE₁ r) (hE₂ r)
  have hγ (r : ↥records) : M.OnGrid 1 Λ (γ r) := by
    have h₁ := hgrid (p₁ r) (hg₁ r)
    have h₂ := hgrid (p₂ r) (hg₂ r)
    have hgroup := Word.adaptedGroup G k' M.toFilteredLieGroup
    exact ⟨hgroup.2.1 _ _ (hgroup.2.2 _ h₂.1) h₁.1,
      fun n => Λ.mul_mem (Λ.inv_mem (h₂.2 n)) (h₁.2 n)⟩
  obtain ⟨graph,hY,hh,hlist',hbasis,hgraphT,hJ₀,hd',hΛ,hE⟩ :=
    assemble_graph basis V (Y i) h' T diam ⟨lo,hi,4,hlo,hhi,by norm_num⟩ rfl
      hlist.2.1 hlist.1 hT hdiam hlen hlist.2.2.2.2.1 hpos had cells members hcell
      (fun z hz => (hmem z hz).2.2.1) records hrecords hrev Λ hmodel.2.1 hmodel.2.2.1 E γ
      (fun r => ⟨heq r,hγ r,(hdiameter r).1,(hdiameter r).2⟩)
  refine ⟨records.card,j,graph,H,hY,hh,hlist',hbasis,hgraphT,?_,?_,?_,hJ₀.le,?_,?_,?_,?_⟩
  · simpa only [hgraphT] using hTlo
  · simpa only [hgraphT] using hThi
  · rw [hgraphT]
    exact (div_le_div_of_nonneg_left
      (mul_nonneg (div_nonneg hlist.2.1.le hlist.1.le) (sq_nonneg _)) (by positivity)
      ((mul_le_mul_of_nonneg_right (by dsimp [Z₀]; linarith) (by positivity)).trans
        (hbr n ((le_max_right j₀ n).trans (le_max_right _ _))))).trans hcount
  · rw [hd']
    exact (le_mul_of_one_le_left (by positivity) hZ₀).trans
      (hbr c ((le_max_left c _).trans (le_max_left _ _)))
  · exact hH.trans ((mul_le_mul_of_nonneg_right (by dsimp [Z₀]; linarith) (by positivity)).trans
      (hbr j₀ ((le_max_left j₀ n).trans (le_max_right _ _))))
  · rwa [hbasis,hΛ]
  · intro e'
    obtain ⟨r,hr,hs,hq⟩ := hE e'
    rw [hr,hs,hq]
    obtain ⟨h₁,h₂,c₀,hc₀,hEq⟩ := diameter_smooth basis (hdiameter r).1
    refine ⟨h₁,h₂,c₀,fun m => (hc₀ m).trans ?_,hEq⟩
    dsimp [diam]
    rw [← pow_mul]
    exact (le_mul_of_one_le_left (by positivity) hZ₀).trans
      (hbr _ ((le_max_right c _).trans (le_max_left _ _)))

end

end LocalUniformity.Graph

universe v8_closure_73b24d4d9c7bd016_u0 v8_closure_73b24d4d9c7bd016_u1 v8_closure_73b24d4d9c7bd016_u2
theorem _root_.«LocalUniformity».«Graph».«comparisonGraph» : _root_.«LocalUniformity».«GraphSpec».«comparisonGraphStatement».{v8_closure_73b24d4d9c7bd016_u0, v8_closure_73b24d4d9c7bd016_u1, v8_closure_73b24d4d9c7bd016_u2} :=
  @_root_.«LocalUniformity».«Graph».«comparisonGraph_conditional».{v8_closure_73b24d4d9c7bd016_u0, v8_closure_73b24d4d9c7bd016_u1, v8_closure_73b24d4d9c7bd016_u2} (@_root_.«LocalUniformity».«SpPair».«comparison».{v8_closure_73b24d4d9c7bd016_u1, v8_closure_73b24d4d9c7bd016_u2})
