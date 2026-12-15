import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralGraph
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralCells
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graph
import Batteries.Tactic.OpenPrivate

open LocalUniformity Filter
open scoped BigOperators ComplexConjugate

namespace OrdinaryV89.SpectralGraph

open SpScaleSpec SpecdefSpec SpDivideSpec SpRecordsSpec GridDSpec SpRelationSpec

universe w u v

noncomputable section

-- Reuse the geometric and finite graph steps of LU §8.
open private mem_fullBin fullBin_eq_bandPrimes compare_cell_pair unitObstruction_mono
  tStar_tendsto envelope_mono cast_height_mono divided_error_bounds lattice_cover combine_cells
  assemble_graph diameter_smooth
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graph

open private eventual_full_bin_card eventually_envelope_le_logPower
  eventually_envelope_dominates from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpDivide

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
    (hk : 0 < k) (hd : 0 < d) (hdD : d ≤ D) :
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
  obtain ⟨C, hC, hdivide⟩ := SpectralCells.comparison.{w,u,v}
    l X P Y h ν ρ α a b B s D k d second lo hi hLo F scale weight relation
    hlo hhi hhLo hF hd hdD
  obtain ⟨hMax, _, hlength⟩ := scale.2.2
  obtain ⟨R, hR, hpair⟩ := compare_cell_pair SpPair.comparison.{u,v} D k d (max F C) b B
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
  obtain ⟨j, hloT, hhiT, _, _, hsuccess, cells, members, hcells, hmembers⟩ :=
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

/-- The spectral comparison graph using the ordinary transfer prime estimates. -/
theorem comparisonGraph : SpectralGraphSpec.comparisonGraphStatement.{w,u,v} := by
  classical
  intro ι l X P Y h ν ρ α a b B s D k d second lo hi hLo F
    hscale hweight hrel hlo hhi hhLo hF hk hd hdD
  let k' := d * filtrationStretch D k d
  let a₀ := 4*d*d+3
  let n := 2*a₀+2
  have hstretch : 0 < filtrationStretch D k d := by
    unfold filtrationStretch
    exact Nat.div_pos ((Nat.factorial_le hdD).trans (Nat.le_mul_of_pos_left _ hk)) (Nat.factorial_pos _)
  obtain ⟨C₀,R,_,hR,hcut⟩ := comparisonCutoffs l X P Y h ν ρ α a b B s D k d
    second lo hi hLo F hscale hweight hrel hlo hhi hhLo hF hk hd hdD
  obtain ⟨c,hc,herror⟩ := divided_error_bounds.{u,v} k' d
  obtain ⟨A,j₀,_,hcover⟩ := lattice_cover.{u,v} D k d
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
  have hprime := eventual_full_bin_card OrdinaryV89.dyadicPrimes hscale.1 b hb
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
      _ ≤ Z₀ * (U : ℝ) ^ e := by
        gcongr
        exact hQ.trans hQU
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
  -- Cancel the common automorphisms and retain a reversal-closed set of records
  -- with a single coefficient denominator.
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

end OrdinaryV89.SpectralGraph
