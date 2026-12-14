import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonSpectrum
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Descent
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graph
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpCentral
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Obstr
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loc8
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpReconstruct
import Mathlib.NumberTheory.Bertrand
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Descent
open Filter Set Asymptotics
open scoped BigOperators

namespace LocalUniformity.CommonSpectrum

open CommonSpectrumSpec Loc8Spec SpecdefSpec SpDivideSpec SpScaleSpec SpRecordsSpec SpReconstructSpec DescentSpec
open FilteredNilmanifold (dilate)

universe u v

noncomputable section

private theorem normalized_mem (I : ShortInterval) (hI : 0 < I.length)
    {t : ℝ} (ht : t ∈ I.points) : (t - I.v) / I.length ∈ Icc (0 : ℝ) 1 := by
  change I.v < t ∧ t ≤ I.v + I.length at ht
  exact ⟨div_nonneg (by linarith) hI.le, (div_le_iff₀ hI).2 (by linarith)⟩

private theorem test_norm {I : ShortInterval} {Q : ℝ} {b : ℝ → ℂ}
    {v f : IntegerSequence} (hI : 0 < I.length) (hb : IsSmoothMask Q b)
    (hv : OneBoundedOnIntegers v) (hf : OneBoundedOnIntegers f)
    {n : ℤ} (hn : n ∈ I.integers) : ‖terminalAtomValue I b v f n‖ ≤ 1 := by
  have hn' : (n : ℝ) ∈ I.points := ((LocalUniformity.mem_integers _ _).mp hn)
  rw [terminalAtomValue, norm_mul, norm_mul]
  calc
    ‖b (((n : ℝ) - I.v) / I.length)‖ * ‖v n‖ * ‖f n‖ ≤ 1 * 1 * 1 := by
      gcongr
      · exact hb.1 _ (normalized_mem I hI hn')
      · exact hv n
      · exact hf n
    _ = 1 := by norm_num

private theorem zeroFrequencyApproximation {m : ℕ} (I : Fin m → ShortInterval)
    (b : Fin m → ℝ → ℂ) (v : Fin m → IntegerSequence) (z : Fin m → ℂ)
    (Q : ℕ) (H X C : ℝ)
    (hX : 2 ≤ L X) (hC : 3 ≤ C) (hQ : 0 < Q) (hQH : (Q : ℝ) ≤ H)
    (hH : H ≤ L X)
    (hI : ∀ i, 0 < (I i).length)
    (hb : ∀ i, IsSmoothMask H (b i)) (hv : ∀ i, OneBoundedOnIntegers (v i))
    (hp : ∀ i, Function.Periodic (v i) (Q : ℤ)) (hz : ∀ i, ‖z i‖ ≤ 1) :
    let M := Nat.ceil (L X ^ C)
    ∃ coeff : Fin m → Fin M → ZMod Q → ℝ → ℂ,
      (Q : ℝ) ≤ L X ^ C ∧ (↑({0} : Finset ℝ).card : ℝ) ≤ L X ^ C ∧
      ∀ i (j : Fin M),
        (∀ a : ZMod Q, ∀ t : ℝ, 0 < t → ‖spectralValue {0} (coeff i j) a t‖ ≤ 1) ∧
        (∀ a : ZMod Q, ∀ τ ∈ ({0} : Finset ℝ), ‖coeff i j a τ‖ ≤ 1) ∧
        ∀ n ∈ (piece (I i) M j).integers,
          ‖spectralValue {0} (coeff i j) (n : ZMod Q) (n : ℝ) -
            conjugate (terminalAtomValue (I i) (b i) (v i) (fun _ => z i) n)‖ ≤
            (L X ^ (2 : ℕ))⁻¹ := by
  classical
  letI : NeZero Q := ⟨hQ.ne'⟩
  let M := Nat.ceil (L X ^ C)
  change ∃ coeff : Fin m → Fin M → ZMod Q → ℝ → ℂ, _
  let t (i : Fin m) (j : Fin M) := (piece (I i) M j).v + (piece (I i) M j).length
  let s (i : Fin m) (j : Fin M) := (t i j - (I i).v) / (I i).length
  let coeff (i : Fin m) (j : Fin M) (a : ZMod Q) (_ : ℝ) :=
    conjugate (b i (s i j) * v i (a.val : ℤ) * z i)
  have ht (i : Fin m) (j : Fin M) := SpReconstruct.pieceGeometry (I i) (hI i) M j
  have hs (i : Fin m) (j : Fin M) : s i j ∈ Icc (0 : ℝ) 1 :=
    normalized_mem _ (hI i) (ht i j).1
  have hLc : L X ≤ L X ^ C := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L X) (show 1 ≤ C by linarith))
  have hcoeff (i : Fin m) (j : Fin M) (a : ZMod Q) : ‖coeff i j a 0‖ ≤ 1 := by
    simp only [coeff, conjugate, norm_star, norm_mul]
    calc
      ‖b i (s i j)‖ * ‖v i (a.val : ℤ)‖ * ‖z i‖ ≤ 1 * 1 * 1 := by
        gcongr
        · exact (hb i).1 _ (hs i j)
        · exact hv i _
        · exact hz i
      _ = 1 := by norm_num
  have hspec (i : Fin m) (j : Fin M) (a : ZMod Q) (x : ℝ) :
      spectralValue {0} (coeff i j) a x = coeff i j a 0 := by
    simp [spectralValue, realTwist]
  refine ⟨coeff, (hQH.trans hH).trans hLc, ?_, fun i j => ⟨?_, ?_, ?_⟩⟩
  · simpa using (show 1 ≤ L X ^ C by linarith)
  · intro a x _
    rw [hspec]
    exact hcoeff i j a
  · intro a τ hτ
    simpa only [Finset.mem_singleton.mp hτ] using hcoeff i j a
  · intro n hn
    have hn' := (ht i j).2 n ((LocalUniformity.mem_integers _ _).mp hn)
    let y := ((n : ℝ) - (I i).v) / (I i).length
    have hy := normalized_mem _ (hI i) hn'.1
    have hdist : |s i j - y| ≤ (M : ℝ)⁻¹ := by
      change |(t i j - (I i).v) / (I i).length -
        ((n : ℝ) - (I i).v) / (I i).length| ≤ _
      rw [← sub_div]
      have heq : t i j - (I i).v - ((n : ℝ) - (I i).v) = t i j - (n : ℝ) := by ring
      rw [heq, abs_div, abs_of_pos (hI i), div_le_iff₀ (hI i)]
      rw [mul_comm, ← div_eq_mul_inv]
      exact hn'.2
    obtain ⟨K, hlip, hK⟩ := (hb i).2
    have hK' : (K : ℝ) ≤ H := by
      apply le_trans _ hK
      apply le_add_of_nonneg_left
      apply le_ciSup_of_le
      · exact ⟨1, by rintro _ ⟨x,rfl⟩; exact (hb i).1 x x.property⟩
      · exact norm_nonneg _
      · exact (⟨0, by simp⟩ : Icc (0 : ℝ) 1)
    have hdiff : ‖b i (s i j) - b i y‖ ≤ (K : ℝ) * (M : ℝ)⁻¹ := by
      have ht' := hlip.dist_le_mul _ (hs i j) _ hy
      rw [dist_eq_norm, Real.dist_eq] at ht'
      exact ht'.trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
    have hval : v i (((n : ZMod Q).val : ℕ) : ℤ) = v i n := by
      exact LocalUniformity.SpReconstruct.periodic_eq_of_intCast_eq (dvd_refl Q)
        (v i) (hp i) (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    rw [hspec, terminalAtomValue]
    change ‖conjugate (b i (s i j) * v i _ * z i) -
      conjugate (b i y * v i n * z i)‖ ≤ _
    rw [hval, conjugate, conjugate, ← star_sub, norm_star]
    have heq : b i (s i j) * v i n * z i - b i y * v i n * z i =
        (b i (s i j) - b i y) * v i n * z i := by ring
    rw [heq, norm_mul, norm_mul]
    have hM : L X ^ C ≤ (M : ℝ) := Nat.le_ceil _
    have hMp : 0 < (M : ℝ) := Nat.cast_pos.mpr j.isLt.pos
    have hLpos : 0 < L X := by linarith
    calc
      _ ≤ (K : ℝ) * (M : ℝ)⁻¹ := by
        calc
          _ ≤ ((K : ℝ) * (M : ℝ)⁻¹) * 1 * 1 := by
            gcongr
            · exact hv i n
            · exact hz i
          _ = _ := by ring
      _ ≤ L X * (M : ℝ)⁻¹ := by gcongr; exact hK'.trans hH
      _ ≤ (L X ^ (2 : ℕ))⁻¹ := by
        have hpow : L X ^ 3 ≤ L X ^ C :=
          by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC
        rw [← div_eq_mul_inv, ← one_div]
        apply (div_le_div_iff₀ hMp (pow_pos hLpos 2)).2
        simpa only [one_mul, pow_succ' (L X) 2] using hpow.trans hM

private def comparisonWithoutRecords {N : NilpotentLieGroup.{u,v}} {k d m r : ℕ}
    {X : FilteredNilmanifold N k} {C : PositionBounds}
    (G : ComparisonGraph X d (Fin m) (Fin r) C)
    (U : Finset (Fin m)) :
    ComparisonGraph X d U (Fin 0) C where
  windows :=
    { left := fun a => G.windows.left a
      length := G.windows.length
      length_pos := G.windows.length_pos
      separated := fun a b hab => G.windows.separated a b (fun h => hab (Subtype.ext h))
      trajectory := fun a => G.windows.trajectory a
      adapted := fun a => G.windows.adapted a }
  Y := G.Y
  Y_pos := G.Y_pos
  T := G.T
  T_pos := G.T_pos
  positions := fun a => G.positions a
  incidence :=
    { src := Fin.elim0
      dst := Fin.elim0
      p := Fin.elim0
      q := Fin.elim0
      reverse := Fin.elim0
      reverse_involutive := fun e => Fin.elim0 e
      reverse_src := fun e => Fin.elim0 e
      reverse_dst := fun e => Fin.elim0 e
      reverse_p := fun e => Fin.elim0 e
      reverse_q := fun e => Fin.elim0 e }
  distinct_labels := fun e => Fin.elim0 e
  position_comparison := fun e => Fin.elim0 e
  J₀ := 0
  multiplicity_le := by intros; simp [SpRecordsSpec.multiplicity]
  basis := G.basis
  lattice := G.lattice
  isLattice := G.isLattice
  contains_original := G.contains_original
  diameter := G.diameter
  diameter_ge := G.diameter_ge
  error := Fin.elim0
  rightFactor := Fin.elim0
  comparison := fun e => Fin.elim0 e

private theorem liftWindow_eq {N : NilpotentLieGroup.{u,v}} {k d m r : ℕ}
    {X : FilteredNilmanifold N k} {C : PositionBounds}
    {G : ComparisonGraph X d (Fin m) (Fin r) C} {U : Finset (Fin m)}
    (A : Lift (comparisonWithoutRecords G U)) (a : U) :
    liftWindow A a =
      ⟨(A.factor : ℝ) * G.windows.left a, (A.factor : ℝ) * G.windows.length⟩ := by
  unfold liftWindow liftLength SpRelationSpec.position
  change ShortInterval.mk (((A.factor : ℝ) * G.windows.length) *
    (G.windows.left a / G.windows.length)) _ = _
  congr 1
  field_simp [G.windows.length_pos.ne']

/-- Reconstruction uses the retained trajectories and grid corrections. The
edge identities are used in descent and can be discarded before reconstruction. -/
private theorem retainedFlow_lift {N : NilpotentLieGroup.{u,v}} {k d m r : ℕ}
    {X : FilteredNilmanifold N k} {C : PositionBounds}
    (G : ComparisonGraph X d (Fin m) (Fin r) C)
    (Ch Cgroup Cgrid Cvector Cleft : ℕ) (b : ℝ)
    (hf : RetainedFlow G Ch Cgroup Cgrid Cvector Cleft b) :
    ∃ (U : Finset (Fin m)) (A : Lift (comparisonWithoutRecords G U))
      (labels : Finset ℕ) (Δ : U → ℝ → N.G),
      SpExpandSpec.graphScale G / b ≤ (U.card : ℝ) ∧ IsCompositeLift A labels Δ ∧
      HasCommonFlow A Finset.univ Cgroup Cgrid Cvector Cleft := by
  rcases hf with ⟨U, labels, P, Δ, g, K, w, q, hcard, hlabels, hprod, hP,
    _, _, hK, hwK, hw, hq, hqsize, hdata⟩
  let A : Lift (comparisonWithoutRecords G U) :=
    { factor := P
      factor_pos := hP
      trajectory := fun a => g a
      adapted := fun a => (hdata a a.property).2.1
      rightFactor := Fin.elim0
      sampled := fun e => Fin.elim0 e
      comparison := fun e => Fin.elim0 e }
  refine ⟨U, A, labels, (fun a => Δ a), hcard, ⟨hlabels, hprod, ?_⟩, ?_⟩
  · exact fun a => ⟨(hdata a a.property).1, (hdata a a.property).2.2.1⟩
  · refine ⟨K, w, q, hK, ?_, hw, hq, hqsize, ?_⟩
    · simpa using hwK 1
    · intro a _
      rw [liftWindow_eq A a]
      exact (hdata a a.property).2.2.2

private structure GraphData (C : PositionBounds) (k d : ℕ) where
  group : NilpotentLieGroup.{u,v}
  space : FilteredNilmanifold group k
  vertices : ℕ
  records : ℕ
  graph : ComparisonGraph space d (Fin vertices) (Fin records) C
  height : ℝ
  densityLower : ℝ

private def GraphData.controlled {C : PositionBounds} {k d : ℕ}
    (A : GraphData.{u,v} C k d) (R K : ℝ) : Prop :=
  GridDSpec.ControlledModel A.space A.graph.lattice A.graph.basis A.height ∧
  A.height ≤ R ∧ A.graph.diameter ≤ R ∧ (A.graph.J₀ : ℝ) ≤ R ∧
  SpExpandSpec.graphScale A.graph / R ≤ (A.vertices : ℝ) ∧
  (A.vertices : ℝ) ≤ K * SpExpandSpec.graphScale A.graph ∧
  R⁻¹ ≤ A.densityLower ∧ A.densityLower ≤ density A.graph Finset.univ

private def GraphData.unobstructed {C : PositionBounds} {k d : ℕ}
    (A : GraphData.{u,v} C k d) (R : ℝ) : Prop :=
  ∀ a, ¬ GridDSpec.UnitGridObstruction A.space A.graph.basis
    (A.graph.windows.trajectory a) (SpRelationSpec.window A.graph.windows a) R

private theorem unobstructed_mono {C : PositionBounds} {k d : ℕ}
    (A : GraphData.{u,v} C k d) {R R' : ℝ} (hle : R ≤ R')
    (h : A.unobstructed R') : A.unobstructed R := by
  intro a ho
  apply h a
  obtain ⟨χ, hm, hI, hR, hg, hn, hh, hi, hc, E, P, hE, hP,
    ⟨v, hv, hb⟩, hG, heq⟩ := ho
  refine ⟨χ, hm, hI, hR.trans hle, hg, hn, hh, hi, ?_, E, P, hE, hP,
    ⟨v, hv, fun j hj => (hb j hj).trans hle⟩, hG, heq⟩
  intro i
  obtain ⟨r, hr, h'⟩ := hc i
  exact ⟨r, hr, h'.trans hle⟩

private theorem envelope_mono {x p q : ℝ} (hx : 1 ≤ tStar x) (hpq : p ≤ q) :
    spectralEnvelope p x ≤ spectralEnvelope q x :=
  Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hx hpq)

private theorem retainedFlow_mono {N : NilpotentLieGroup.{u,v}} {k d m r : ℕ}
    {X : FilteredNilmanifold N k} {C : PositionBounds}
    (G : ComparisonGraph X d (Fin m) (Fin r) C)
    {Ch Cgroup Cgrid Cvector Cleft : ℕ} {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    RetainedFlow G Ch Cgroup Cgrid Cvector Cleft p →
    RetainedFlow G Ch Cgroup Cgrid Cvector Cleft q := by
  rintro ⟨U, labels, P, Δ, g, K, w, mstar, hcard, hrest⟩
  refine ⟨U, labels, P, Δ, g, K, w, mstar, ?_, hrest⟩
  refine (div_le_div_of_nonneg_left ?_ hp hpq).trans hcard
  exact div_nonneg G.Y_pos.le G.windows.length_pos.le

private theorem tendsto_tStar : Tendsto tStar atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

open scoped Topology in
/-- The descent hypothesis for varying graph families gives a single
obstruction exponent for all eligible graphs of a fixed shape. -/
private theorem uniformDescent
    (hdescent : DescentSpec.descentStatement.{0,u,v,0,0})
    {D kMax k d : ℕ} {δ : ℝ}
    (hpar : StructuralParametersAdmissible D kMax δ) (hδ : δ ≤ WidthSpec.delta)
    (hk : 0 < k) (hkm : k ≤ kMax) (hd : d ≤ D) :
    ∃ (bg : ℝ) (Ch Cgroup Cgrid Cvector Cleft : ℕ), IsGraphExponent D δ bg ∧ 0 < Ch ∧
      ∀ (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (b B : ℝ),
        bg + 2 ≤ b → b < B →
      ∀ (C : PositionBounds) (adm : ℕ → GraphData.{u,v} C k d → Prop)
        (Q₀ K : ℝ) (hQ₀ : 0 < Q₀),
        (∀ (f : ℕ → ℕ) (A : ℕ → GraphData.{u,v} C k d),
          (∀ j, j ≤ f j) → (∀ j, adm (f j) (A j)) →
          IsLogarithmicScale atTop (x ∘ f) (fun j => (A j).graph.Y) ∧
          HasFixedLogPowerSize atTop (x ∘ f) (fun j => (A j).graph.windows.length) ∧
          (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in atTop,
            L (x (f j)) ^ b / 2 ≤ (A j).graph.T ∧ (A j).graph.T ≤ L (x (f j)) ^ B ∧
            cₕ * L (x (f j)) ^ (10 * B + 2) ≤ (A j).graph.windows.length) ∧
          (∀ᶠ j in atTop, (A j).controlled (spectralEnvelope Q₀ (x (f j))) K)) →
        ∃ n : ℕ, ∀ᶠ i in atTop, ∀ A, adm i A →
          A.unobstructed (spectralEnvelope n (x i)) →
          RetainedFlow A.graph Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope n (x i)) := by
  cases k with
  | zero => omega
  | succ k =>
   obtain ⟨bg, Ch, Cgroup, Cgrid, Cvector, Cleft, hbg, hCh, hgo⟩ :=
    hdescent D kMax δ hpar hδ
   refine ⟨bg, Ch, Cgroup, Cgrid, Cvector, Cleft, hbg, hCh, ?_⟩
   intro x hx b B hb hB C adm Q₀ K hQ₀ hadm
   let good i := 1 ≤ tStar (x i)
   have hgood : ∀ᶠ i in atTop, good i :=
     (tendsto_tStar.comp hx).eventually_ge_atTop 1
   let P (i : ℕ) (A : GraphData.{u,v} C (k + 1) d) (n : ℕ) :=
     A.unobstructed (spectralEnvelope n (x i)) →
     RetainedFlow A.graph Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope n (x i))
   suffices h : ∃ n : ℕ, ∀ᶠ i in atTop, ∀ A, good i ∧ adm i A → P i A n by
     obtain ⟨n, hn⟩ := h
     refine ⟨n, ?_⟩
     filter_upwards [hgood, hn] with i hi hni A ha
     exact hni A ⟨hi, ha⟩
   by_contra! h
   have hbad (n : ℕ) : ∃ i, n ≤ i ∧ ∃ A, (good i ∧ adm i A) ∧
       A.unobstructed (spectralEnvelope n (x i)) ∧
       ¬RetainedFlow A.graph Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope n (x i)) := by
     obtain ⟨i, hi, A, ha, hp⟩ := (frequently_atTop.mp (h n)) n
     exact ⟨i, hi, A, ha, not_imp.mp hp⟩
   choose f hf A hA hunob hfail using hbad
   have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
   obtain ⟨hY, hlen, hT, hctl⟩ := hadm f A hf fun j => (hA j).2
   let shape : ℕ → Fin kMax × Fin (D+1) :=
     fun _ => (⟨k, by omega⟩, ⟨d, by omega⟩)
   have hctl' : ∀ᶠ j in atTop,
       let R := spectralEnvelope Q₀ ((x ∘ f) j)
       GridDSpec.ControlledModel (A j).space (A j).graph.lattice (A j).graph.basis (A j).height ∧
       (A j).height ≤ R ∧ (A j).graph.diameter ≤ R ∧ (((A j).graph).J₀ : ℝ) ≤ R ∧
       SpExpandSpec.graphScale (A j).graph / R ≤ (Fintype.card (Fin (A j).vertices) : ℝ) ∧
       (Fintype.card (Fin (A j).vertices) : ℝ) ≤ K * SpExpandSpec.graphScale (A j).graph ∧
       R⁻¹ ≤ (A j).densityLower ∧ (A j).densityLower ≤ density (A j).graph Finset.univ := by
     simpa [GraphData.controlled] using hctl
   obtain ⟨Q, Qsize, hQ, hQsize, hrun⟩ :=
     hgo atTop (x ∘ f) b B (hx.comp hf') hb hB shape
       (M := fun j => (A j).group) (X := fun j => (A j).space)
       (fun j => (A j).graph) (fun j => (A j).height)
       hY hlen hT Q₀ K (fun j => (A j).densityLower) hQ₀ hctl'
   let n := Nat.ceil (max Q Qsize)
   have hnQ : Q ≤ (n : ℝ) := (le_max_left Q Qsize).trans (Nat.le_ceil _)
   have hnsize : Qsize ≤ (n : ℝ) := (le_max_right Q Qsize).trans (Nat.le_ceil _)
   have hno : ∀ᶠ j in atTop, (A j).unobstructed (spectralEnvelope Q (x (f j))) := by
     filter_upwards [eventually_ge_atTop n] with j hj
     have hle := hnQ.trans (Nat.cast_le.mpr hj)
     exact unobstructed_mono _ (envelope_mono (hA j).1 hle) (hunob j)
   have hflow := hrun hno
   obtain ⟨j, hj, hnj⟩ := (hflow.and (eventually_ge_atTop n)).exists
   exact hfail j (retainedFlow_mono _ (Real.exp_pos _)
     (envelope_mono (hA j).1 (hnsize.trans (Nat.cast_le.mpr hnj))) hj)

private theorem terminalBias_congr {I : ShortInterval} {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    {Q : ℝ} {A B : IntegerSequence} (heq : ∀ n ∈ I.integers, A n = B n) :
    HasTerminalBias Q I W ρ A ↔ HasTerminalBias Q I W ρ B := by
  have h : I.average (fun n => zeroExtend ρ n * conjugate (A n)) (intervalWeight W) =
      I.average (fun n => zeroExtend ρ n * conjugate (B n)) (intervalWeight W) := by
    unfold ShortInterval.average
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only
    rw [heq n hn]
  simp only [HasTerminalBias, h]

private theorem terminalBias_mono {I : ShortInterval} {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    {Q R : ℝ} {A : IntegerSequence} (hQ : 0 < Q) (hQR : Q ≤ R)
    (ha : HasTerminalBias Q I W ρ A) : HasTerminalBias R I W ρ A :=
  ⟨ha.1, (inv_anti₀ hQ hQR).trans ha.2⟩

/-- Relabel the retained windows and extend each test by zero away from
its samples. The weighted averages and the approximations are unchanged. -/
private theorem finishOnSublist {m : ℕ} (U : Finset (Fin m))
    (I : Fin m → ShortInterval) (A : U → IntegerSequence)
    {X Y h h' H lo hi lengthLo lengthHi : ℝ} {C : ℝ} {C₁ : ℕ}
    {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    (hlength : 0 < h' ∧ lengthLo * h ≤ h' ∧ h' ≤ lengthHi * h)
    (hcount : (Y / h) / H ≤ (U.card : ℝ))
    (hdisj : Pairwise (fun i j => Disjoint (I i).points (I j).points))
    (hI : ∀ i : U, lo * Y ≤ (I i).v ∧ (I i).v ≤ hi * Y ∧ (I i).length = h')
    (hA : ∀ i : U, HasTerminalBias H (I i) W ρ (A i) ∧
      ∀ n ∈ (I i).integers, ‖A i n‖ ≤ 1)
    (Q : ℕ) (Ω : Finset ℝ) (coeff : U → Fin (Nat.ceil (L X ^ C)) → ZMod Q → ℝ → ℂ)
    (hQ : 0 < Q) (hQL : (Q : ℝ) ≤ L X ^ C)
    (hΩ : (Ω.card : ℝ) ≤ L X ^ C) (hτ : ∀ τ ∈ Ω, |τ| ≤ Y ^ C₁)
    (hcoeff : ∀ (i : U) (j : Fin (Nat.ceil (L X ^ C))),
      (∀ a : ZMod Q, ∀ t : ℝ, 0 < t → ‖spectralValue Ω (coeff i j) a t‖ ≤ 1) ∧
      (∀ a : ZMod Q, ∀ τ ∈ Ω, ‖coeff i j a τ‖ ≤ 1) ∧
      ∀ n ∈ (piece (I i) (Nat.ceil (L X ^ C)) j).integers,
        ‖spectralValue Ω (coeff i j) (n : ZMod Q) (n : ℝ) - conjugate (A i n)‖ ≤
          (L X ^ (2 : ℕ))⁻¹) :
    HasCommonSpectrumReal X Y h H lo hi lengthLo lengthHi 1 C C₁ W ρ := by
  classical
  let e : Fin U.card ≃ U := (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
  let I' (i : Fin U.card) := I (e i)
  let A' (i : Fin U.card) (n : ℤ) := if n ∈ (I' i).integers then A (e i) n else 0
  refine ⟨h', U.card, I', A', Q, Ω, (fun i => coeff (e i)),
    hlength.1, hlength.2.1, hlength.2.2, hcount, ?_, hQ, hQL, hΩ, hτ, ?_⟩
  · intro i j hij
    apply hdisj
    exact fun hh => hij (e.injective (Subtype.ext hh))
  · intro i
    obtain ⟨hl, hu, hlen⟩ := hI (e i)
    have hEq (n : ℤ) (hn : n ∈ (I' i).integers) : A' i n = A (e i) n := if_pos hn
    refine ⟨hl, hu, hlen, ?_, (terminalBias_congr hEq).2 (hA (e i)).1, ?_⟩
    · intro n
      by_cases hn : n ∈ (I' i).integers
      · rw [hEq n hn]
        exact (hA (e i)).2 n hn
      · simp [A', hn]
    · intro j
      obtain ⟨hone, hc, happ⟩ := hcoeff (e i) j
      refine ⟨hone, hc, fun n hn => ?_⟩
      have hIn : n ∈ (I' i).integers :=
        (LocalUniformity.mem_integers _ _).mpr
          ((SpReconstruct.pieceGeometry (I' i) (by rw [hlen]; exact hlength.1) _ j).2
            _ ((LocalUniformity.mem_integers _ _).mp hn)).1
      rw [hEq n hIn, one_mul]
      exact happ n hn

/-- Either the normalized interval fits inside one grid piece or it contains
an interior grid boundary strictly between its endpoints. -/
private theorem grid_piece_or_boundary (m : ℕ) (hm : 0 < m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∃ i : Fin m, (i : ℝ) / m ≤ a ∧ b ≤ ((i : ℝ) + 1) / m) ∨
    ∃ j : ℕ, 0 < j ∧ j < m ∧ a < (j : ℝ) / m ∧ (j : ℝ) / m < b := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let i := ⌊a * (m : ℝ)⌋₊
  have hi : i < m := (Nat.floor_lt (mul_nonneg ha hm'.le)).2 (by nlinarith)
  have hl : (i : ℝ) / m ≤ a := (div_le_iff₀ hm').2 (Nat.floor_le (mul_nonneg ha hm'.le))
  have hr : a < ((i : ℝ) + 1) / m := (lt_div_iff₀ hm').2 (Nat.lt_floor_add_one _)
  by_cases h : b ≤ ((i : ℝ) + 1) / m
  · exact Or.inl ⟨⟨i, hi⟩, hl, h⟩
  · have hlt := lt_of_not_ge h
    have hi' : (i : ℝ) + 1 < m := (div_lt_iff₀ hm').1 (hlt.trans_le hb) |>.trans_eq (one_mul _)
    exact Or.inr ⟨i + 1, by omega, by exact_mod_cast hi',
      by simpa only [Nat.cast_add, Nat.cast_one] using hr,
      by simpa only [Nat.cast_add, Nat.cast_one] using hlt⟩

/-- Adjacent denominators have disjoint interior boundaries, separated by
at least the reciprocal of their product. -/
private theorem grid_boundary_separation {m j k : ℕ}
    (hj : 0 < j) (hjm : j < m) :
    ((m : ℝ) * (m + 1))⁻¹ ≤ |(j : ℝ) / m - (k : ℝ) / (m + 1)| := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast hjm.pos
  have hp : 0 < (m : ℝ) * ((m : ℝ) + 1) := by positivity
  have hne : j * (m + 1) ≠ k * m := by
    intro h
    have hd : m ∣ j * (m + 1) := h.symm ▸ dvd_mul_left m k
    rw [Nat.mul_add, Nat.mul_one] at hd
    exact (not_le_of_gt hjm) (Nat.le_of_dvd hj ((Nat.dvd_add_iff_right (dvd_mul_left m j)).mpr hd))
  let z : ℤ := (j : ℤ) * (m + 1) - (k : ℤ) * m
  have hz : z ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    exact hne (by exact_mod_cast he)
  have hz1 : 1 ≤ |z| := by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [abs_of_neg h]
      omega
    · rw [abs_of_pos h]
      omega
  have hzR : 1 ≤ |(j : ℝ) * (m + 1) - (k : ℝ) * m| := by
    have hh : (1 : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast hz1
    simpa only [Int.cast_abs, z, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_one] using hh
  have he : (j : ℝ) / m - (k : ℝ) / (m + 1) =
      ((j : ℝ) * (m + 1) - (k : ℝ) * m) / ((m : ℝ) * (m + 1)) := by
    field_simp
  rw [he, abs_div, abs_of_pos hp, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hzR hp.le

private theorem piece_in_neighboring_grid (I : ShortInterval) (hI : 0 < I.length)
    {m M : ℕ} (hm : 0 < m) (hM : m * (m + 1) ≤ M) (i : Fin M) :
    (∃ j : Fin m, (piece I M i).points ⊆ (piece I m j).points) ∨
    ∃ j : Fin (m + 1), (piece I M i).points ⊆ (piece I (m + 1) j).points := by
  let a : ℝ := (i : ℝ) / M
  let b : ℝ := ((i : ℝ) + 1) / M
  have hMp : 0 < (M : ℝ) := Nat.cast_pos.mpr i.isLt.pos
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hMp
  have hb : b ≤ 1 := (div_le_iff₀ hMp).2 (by simpa using (show (i : ℝ) + 1 ≤ M by exact_mod_cast i.isLt))
  have hsubset {p : ℕ} (j : Fin p)
      (hl : (j : ℝ) / p ≤ a) (hr : b ≤ ((j : ℝ) + 1) / p) :
      (piece I M i).points ⊆ (piece I p j).points := by
    intro t ht
    change I.v + (i : ℝ) * (I.length / M) < t ∧
      t ≤ I.v + (i : ℝ) * (I.length / M) + I.length / M at ht
    change I.v + (j : ℝ) * (I.length / p) < t ∧
      t ≤ I.v + (j : ℝ) * (I.length / p) + I.length / p
    have h₁ := mul_le_mul_of_nonneg_right hl hI.le
    have h₂ := mul_le_mul_of_nonneg_right hr hI.le
    dsimp [a, b] at h₁ h₂
    simp only [add_div, div_mul_eq_mul_div, add_mul, one_mul] at h₁ h₂
    simp only [mul_div_assoc] at h₁ h₂
    constructor <;> linarith only [h₁, h₂, ht.1, ht.2]
  rcases grid_piece_or_boundary m hm ha hab hb with ⟨j, h₁, h₂⟩ | ⟨j, hj, hjm, hja, hjb⟩
  · exact Or.inl ⟨j, hsubset j h₁ h₂⟩
  rcases grid_piece_or_boundary (m + 1) (by omega) ha hab hb with
    ⟨k, h₁, h₂⟩ | ⟨k, _, _, hka, hkb⟩
  · exact Or.inr ⟨k, hsubset k h₁ h₂⟩
  exfalso
  have hgap : |(j : ℝ) / m - (k : ℝ) / ((m : ℝ) + 1)| < b - a := by
    push_cast at hka hkb
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlen : b - a = (M : ℝ)⁻¹ := by dsimp [a, b]; rw [← sub_div]; ring
  rw [hlen] at hgap
  have hmR : 0 < (m : ℝ) * ((m : ℝ) + 1) := by positivity
  have hMR : (m : ℝ) * ((m : ℝ) + 1) ≤ M := by exact_mod_cast hM
  exact (not_lt_of_ge ((inv_anti₀ hmR hMR).trans (grid_boundary_separation hj hjm))) hgap

private def SpectrumTables {ι : Type*} (I : ι → ShortInterval) (A : ι → IntegerSequence)
    (M Q : ℕ) (Ω : Finset ℝ) (err : ℝ)
    (coeff : ι → Fin M → ZMod Q → ℝ → ℂ) : Prop :=
  ∀ i j,
    (∀ b : ZMod Q, ∀ t : ℝ, 0 < t → ‖spectralValue Ω (coeff i j) b t‖ ≤ 1) ∧
    (∀ b : ZMod Q, ∀ τ ∈ Ω, ‖coeff i j b τ‖ ≤ 1) ∧
    ∀ n ∈ (piece (I i) M j).integers,
      ‖spectralValue Ω (coeff i j) (n : ZMod Q) (n : ℝ) - conjugate (A i n)‖ ≤ err

private theorem extend_spectral_table {Q P : ℕ} (hdiv : Q ∣ P)
    {Ω Ω' : Finset ℝ} (hsub : Ω ⊆ Ω') (coeff : ZMod Q → ℝ → ℂ) :
    let extend (b : ZMod P) (τ : ℝ) :=
      if τ ∈ Ω then coeff (ZMod.castHom hdiv (ZMod Q) b) τ else 0
    ∀ b t, spectralValue Ω' extend b t =
      spectralValue Ω coeff (ZMod.castHom hdiv (ZMod Q) b) t := by
  classical
  intro extend b t
  unfold spectralValue
  calc
    _ = ∑ τ ∈ Ω, extend b τ * realTwist τ t := by
      symm
      exact Finset.sum_subset hsub (fun τ _ hn => by simp [extend, hn])
    _ = _ := Finset.sum_congr rfl (fun τ hτ => by simp [extend, hτ])

private theorem merge_grid_tables {ι : Type*} (I : ι → ShortInterval)
    (A : ι → IntegerSequence) (hI : ∀ i, 0 < (I i).length)
    {m M q₁ q₂ : ℕ} {Ω₁ Ω₂ : Finset ℝ} {err : ℝ}
    (hm : 0 < m) (hM : m * (m + 1) ≤ M)
    (c₁ : ι → Fin m → ZMod q₁ → ℝ → ℂ)
    (c₂ : ι → Fin (m + 1) → ZMod q₂ → ℝ → ℂ)
    (h₁ : SpectrumTables I A m q₁ Ω₁ err c₁)
    (h₂ : SpectrumTables I A (m + 1) q₂ Ω₂ err c₂) :
    ∃ c, SpectrumTables I A M (q₁ * q₂) (Ω₁ ∪ Ω₂) err c := by
  classical
  have changeTable {P q R : ℕ} {Ω Ω' : Finset ℝ} (hdiv : q ∣ P) (hsub : Ω ⊆ Ω')
      {c : ι → Fin R → ZMod q → ℝ → ℂ}
      (hc : SpectrumTables I A R q Ω err c)
      (i : ι) (j : Fin M) (k : Fin R)
      (hk : (piece (I i) M j).points ⊆ (piece (I i) R k).points) :
      ∃ coeff : ZMod P → ℝ → ℂ,
        (∀ b : ZMod P, ∀ t : ℝ, 0 < t → ‖spectralValue Ω' coeff b t‖ ≤ 1) ∧
        (∀ b : ZMod P, ∀ τ ∈ Ω', ‖coeff b τ‖ ≤ 1) ∧
        ∀ n ∈ (piece (I i) M j).integers,
          ‖spectralValue Ω' coeff (n : ZMod P) (n : ℝ) - conjugate (A i n)‖ ≤ err := by
    let f (b : ZMod P) (τ : ℝ) :=
      if τ ∈ Ω then c i k (ZMod.castHom hdiv (ZMod q) b) τ else 0
    have hf := extend_spectral_table hdiv hsub (c i k)
    change ∀ b t, spectralValue Ω' f b t = _ at hf
    obtain ⟨hb, hcoeff, hs⟩ := hc i k
    refine ⟨f, fun b t ht => ?_, fun b τ _ => ?_, fun n hn => ?_⟩
    · rw [hf]
      exact hb _ _ ht
    · by_cases hτ : τ ∈ Ω
      · simpa [f, hτ] using hcoeff (ZMod.castHom hdiv (ZMod q) b) τ hτ
      · simp [f, hτ]
    · rw [hf, map_intCast]
      exact hs n ((LocalUniformity.mem_integers _ _).2
        (hk ((LocalUniformity.mem_integers _ _).1 hn)))
  have hc (i : ι) (j : Fin M) : ∃ coeff : ZMod (q₁ * q₂) → ℝ → ℂ,
      (∀ b : ZMod (q₁ * q₂), ∀ t : ℝ, 0 < t → ‖spectralValue (Ω₁ ∪ Ω₂) coeff b t‖ ≤ 1) ∧
      (∀ b : ZMod (q₁ * q₂), ∀ τ ∈ Ω₁ ∪ Ω₂, ‖coeff b τ‖ ≤ 1) ∧
      ∀ n ∈ (piece (I i) M j).integers,
        ‖spectralValue (Ω₁ ∪ Ω₂) coeff (n : ZMod (q₁ * q₂)) (n : ℝ) - conjugate (A i n)‖ ≤ err := by
    rcases piece_in_neighboring_grid (I i) (hI i) hm hM j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact changeTable (dvd_mul_right q₁ q₂) Finset.subset_union_left h₁ i j k hk
    · exact changeTable (dvd_mul_left q₂ q₁) Finset.subset_union_right h₂ i j k hk
  choose c hc using hc
  exact ⟨c, hc⟩

/-- The two consecutive coarse piece counts are obtained with the same
integer exponent at nearby logarithmic bases. -/
private theorem neighboring_log_bases {l : ℝ} {C : ℕ} (hl : 2 ≤ l) (hC : 2 ≤ C) :
    ∃ l' : ℝ, l ≤ l' ∧ l' ≤ 3 / 2 * l ∧
      (l' ^ C) = (Nat.ceil (l ^ C) : ℝ) + 1 := by
  let m := Nat.ceil (l ^ C)
  have hCp : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hm : 0 ≤ (m : ℝ) + 1 := by positivity
  let l' := ((m : ℝ) + 1) ^ (C : ℝ)⁻¹
  have he : l' ^ C = (m : ℝ) + 1 := by
    rw [← Real.rpow_natCast]
    dsimp [l']
    rw [← Real.rpow_mul hm, inv_mul_cancel₀ hCp.ne', Real.rpow_one]
  have hl' : 0 ≤ l' := Real.rpow_nonneg hm _
  have hp {a b : ℝ} (hb : 0 ≤ b) (hab : a ^ C ≤ b ^ C) : a ≤ b := by
    by_contra! hn
    exact (not_lt_of_ge hab) (pow_lt_pow_left₀ hn hb (by omega))
  have hmle : l ^ C ≤ (m : ℝ) := Nat.le_ceil _
  have hmup : (m : ℝ) < l ^ C + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : 4 ≤ l ^ C := calc
    4 = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) hl _
    _ ≤ l ^ C := pow_le_pow_right₀ (by linarith) hC
  refine ⟨l', ?_, ?_, he⟩
  · exact hp hl' (by rw [he]; linarith)
  · apply hp (by positivity)
    rw [he, mul_pow]
    have h32 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ C :=
      (by norm_num : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ 2).trans
        (pow_le_pow_right₀ (by norm_num) hC)
    have hprod := mul_le_mul_of_nonneg_right h32 (by positivity : 0 ≤ l ^ C)
    linarith

private theorem neighboring_grid_budget {l : ℝ} {C : ℕ} {A : ℝ}
    (hl : 2 ≤ l) (hC : 2 ≤ C) (hA : (2 * C + 2 : ℕ) ≤ A) :
    let m := Nat.ceil (l ^ C)
    let M := Nat.ceil (l ^ A)
    m * (m + 1) ≤ M ∧
    ((m : ℝ) * (m + 1)) ≤ l ^ A ∧ (m : ℝ) + ((m : ℝ) + 1) ≤ l ^ A := by
  intro m M
  have hlp : 0 < l := by linarith
  have hm : l ^ C ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : (m : ℝ) < l ^ C + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : 4 ≤ l ^ C := calc
    4 = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) hl _
    _ ≤ l ^ C := pow_le_pow_right₀ (by linarith) hC
  have hm' : 1 ≤ (m : ℝ) := by linarith
  have hb : (m : ℝ) * ((m : ℝ) + 1) ≤ l ^ A := calc
    _ ≤ (2 * l ^ C) * (2 * l ^ C) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ l ^ (2 * C + 2 : ℕ) := by
      rw [pow_add, mul_comm 2 C, pow_mul]
      have hh : 4 ≤ l ^ 2 := by nlinarith
      calc
        _ = (l ^ C) ^ 2 * 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ l ^ A := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hA
  have hM : l ^ A ≤ (M : ℝ) := Nat.le_ceil _
  refine ⟨?_, hb, ?_⟩
  · exact_mod_cast hb.trans hM
  · have h₄ : 4 ≤ (m : ℝ) := h4.trans hm
    have hdiff := mul_nonneg (show 0 ≤ (m : ℝ) - 4 by linarith)
      (show 0 ≤ (m : ℝ) + 2 by positivity)
    exact le_trans (show (m : ℝ) + ((m : ℝ) + 1) ≤ _ by nlinarith) hb

private theorem pointSpectrum (D k : ℕ) {m : ℕ}
    (U : Finset (Fin m)) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence)
    {X Y h h' Qloss H lo hi lengthLo lengthHi : ℝ} {C : ℝ} {C₁ : ℕ}
    {W : ℕ → ℝ} {ρ : ArithmeticSequence} {q : ℕ}
    (hlist : IsBiasedList.{u,v} D k Y h Qloss lo hi lengthLo lengthHi h' W ρ I A)
    (hcard : (Y / h) / H ≤ (U.card : ℝ))
    (hX : 2 ≤ L X) (hC : 3 ≤ C) (hQloss : Qloss ≤ H) (hH : H ≤ L X)
    (hq : 0 < q) (hqH : (q : ℝ) ≤ Qloss)
    (hmodel : ∀ i ∈ U, ∃ b v f,
      IsSmoothMask Qloss b ∧ OneBoundedOnIntegers v ∧
      Function.Periodic v (q : ℤ) ∧ SpTestsSpec.Realizes Qloss (.point (D := D) (k := k)) f ∧
      ∀ n ∈ (I i).integers, A i n = terminalAtomValue (I i) b v f n) :
    HasCommonSpectrumReal X Y h H lo hi lengthLo lengthHi 1 C C₁ W ρ := by
  classical
  obtain ⟨hh, hY, hQpos, _, _, hlo, hlenlo, hlenhi, _, hdisj, hI⟩ := hlist
  have hlen : 0 < h' := (mul_pos hlo hh).trans_le hlenlo
  let e : Fin U.card ≃ U := (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
  have hmodel' (i : Fin U.card) := hmodel (e i) (e i).property
  choose b v f hb hv hp hf htest using hmodel'
  have hconstant (i : Fin U.card) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ n, f i n = z := by
    obtain ⟨z, hz, _, heq⟩ := hf i
    exact ⟨z, hz, heq⟩
  choose z hz hzEq using hconstant
  have hb' (i : Fin U.card) : IsSmoothMask H (b i) :=
    ⟨(hb i).1, let ⟨K, hK, hKn⟩ := (hb i).2; ⟨K, hK, hKn.trans hQloss⟩⟩
  obtain ⟨table, hqL, hΩ, htable⟩ :=
    zeroFrequencyApproximation (fun i => I (e i)) b v z q H X C hX hC hq
      (hqH.trans hQloss) hH (fun i => (hI (e i)).2.2.1.symm ▸ hlen) hb' hv hp hz
  let A' (i : U) := terminalAtomValue (I i) (b (e.symm i)) (v (e.symm i))
    (fun _ => z (e.symm i))
  have hAgree (i : U) (n : ℤ) (hn : n ∈ (I i).integers) : A i n = A' i n := by
    have he := htest (e.symm i) n (by simpa using hn)
    have hf' : f (e.symm i) = fun _ => z (e.symm i) := funext (hzEq _)
    simpa only [A', Equiv.apply_symm_apply, hf'] using he
  refine finishOnSublist U I A' ⟨hlen, hlenlo, hlenhi⟩ hcard hdisj
    (fun i => ⟨(hI i).1, (hI i).2.1, (hI i).2.2.1⟩) ?_ q {0}
    (fun i => table (e.symm i)) hq hqL hΩ ?_ ?_
  · intro i
    refine ⟨(terminalBias_congr (hAgree i)).1
      (terminalBias_mono hQpos hQloss (hI i).2.2.2.2), ?_⟩
    exact fun n hn => test_norm (by rw [(hI i).2.2.1]; exact hlen)
      (hb' _) (hv _) (fun _ => hz _) hn
  · intro τ hτ
    simpa only [Finset.mem_singleton.mp hτ, abs_zero] using (pow_nonneg
      hY.le C₁)
  · intro i j
    simpa [A'] using htable (e.symm i) j

/-- Apply reconstruction with a height allowance covering both the retained
count and the input tests. The original graph geometry identifies the output
samples with the biased windows. -/
private theorem positiveSpectrum (d k Ch Cgroup Cgrid Cvector Cleft Hmodel : ℕ) :
    ∃ C₀ C₁ : ℕ, 2 ≤ C₀ ∧ 2 ≤ C₁ ∧
    ∀ {m r : ℕ} {N : NilpotentLieGroup.{u,v}} {M : FilteredNilmanifold N k}
      {Cpos : PositionBounds} (G : ComparisonGraph M d (Fin m) (Fin r) Cpos)
      (B : AdaptedIntegralBasis M d) (V : Fin m → SpDivideSpec.WindowTest M)
      (x h lengthLo lengthHi H C : ℝ) (qmask : ℕ)
      (W : ℕ → ℝ) (ρ : ArithmeticSequence),
      let S₀ := S G.Y G.windows.length
      (C₀ : ℝ) ≤ C → 2 ≤ H → H ≤ S₀ ^ Hmodel →
      N.lowerCentral (d + 1) = ⊥ → 1 ≤ G.windows.length → 2 ≤ L x →
      2 ≤ S₀ → 3 / 4 * L x ≤ S₀ → S₀ ≤ 2 * L x →
      GridDSpec.ControlledModel M G.lattice G.basis H →
      G.basis = B.basis →
      (0 < h ∧ lengthLo * h ≤ G.windows.length ∧ G.windows.length ≤ lengthHi * h) →
      (∀ i, (V i).window = SpRelationSpec.window G.windows i ∧
        (V i).g = G.windows.trajectory i) →
      SpDivideSpec.IsEnlargedBiasedList B Cpos.lower Cpos.upper G.Y G.windows.length H W ρ V →
      (0 < qmask ∧ (qmask : ℝ) ≤ H ∧
        ∀ i, Function.Periodic (V i).periodicMask (qmask : ℤ)) →
      RetainedFlow G Ch Cgroup Cgrid Cvector Cleft H →
      HasCommonSpectrumReal x G.Y h (max 1 lengthHi * H) Cpos.lower Cpos.upper
        lengthLo lengthHi 1 C C₁ W ρ := by
  classical
  obtain ⟨C₀, C₁, hC₀, hC₁, hrec⟩ :=
    SpReconstruct.spectralReconstruction.{u,v,0,0} d k d Hmodel Cgroup Cgrid Cvector Cleft
  refine ⟨2 * C₀ + 2, C₁, by omega, hC₁, ?_⟩
  intro m r N M Cpos G B V x h lengthLo lengthHi H C qmask W ρ S₀
    hC hH hHsize hnil hlen hL hS hLS hSL hmodel hB hl hW hlist hmask hflow
  obtain ⟨U, A, labels, Δ, hU, hcomp, hflow'⟩ :=
    retainedFlow_lift G Ch Cgroup Cgrid Cvector Cleft H hflow
  let G' := comparisonWithoutRecords G U
  have hcoord : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (G'.basis i) j) H ∧
      RationalEntryHeightAtMost (G'.basis.repr (B.basis i) j) H := by
    intro i j
    change RationalEntryHeightAtMost (B.basis.repr (G.basis i) j) H ∧
      RationalEntryHeightAtMost (G.basis.repr (B.basis i) j) H
    rw [hB]
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    have h0 : RationalEntryHeightAtMost (0 : ℝ) H :=
      ⟨(0 : ℚ), by norm_num, by norm_num [rationalHeight]; linarith⟩
    have h1 : RationalEntryHeightAtMost (1 : ℝ) H :=
      ⟨(1 : ℚ), by norm_num, by norm_num [rationalHeight]; linarith⟩
    split_ifs <;> exact ⟨by first | exact h0 | exact h1, by first | exact h0 | exact h1⟩
  have hcard : SpScaleSpec.N G'.Y G'.windows.length / H ≤
      ((Finset.univ : Finset U).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact hU
  have htest (a : U) (_ : a ∈ (Finset.univ : Finset U)) :
      let I := SpRelationSpec.window G'.windows a
      HasTerminalBias H I W ρ (V a).test ∧ IsSmoothMask H (V a).smoothMask ∧
      OneBoundedOnIntegers (V a).periodicMask ∧
      Function.Periodic (V a).periodicMask (qmask : ℤ) ∧
      B.LipschitzObservable (V a).observable ∧ B.lipschitzNorm (V a).observable ≤ H ∧
      (∀ z, ‖(V a).observable z‖ ≤ 1) ∧
      ∀ n ∈ I.integers, (V a).test n = terminalAtomValue I (V a).smoothMask (V a).periodicMask
         (fun n => (V a).observable (QuotientGroup.mk (G'.windows.trajectory a (n : ℝ)))) n := by
    have hs : SpRelationSpec.window G'.windows a = (V a).window := (hW a).1.symm
    rw [hs]
    obtain ⟨_, _, _, _, hLip, hLipN, hBound, hb, hv, hBias⟩ := hlist.2.2.2.2.2 a
    refine ⟨hBias, hb, hv.1, hmask.2.2 a, hLip, hLipN, hBound, fun n _ => ?_⟩
    unfold SpDivideSpec.WindowTest.test
    rw [(hW a).2]
    rfl
  let m₀ := Nat.ceil (L x ^ C₀)
  let M₀ := Nat.ceil (L x ^ C)
  obtain ⟨l', hl', hl'up, hl'pow⟩ := neighboring_log_bases hL hC₀
  obtain ⟨hM₀, hprod, hsum⟩ := neighboring_grid_budget hL hC₀ hC
  have hm₀ : 0 < m₀ := Nat.one_le_ceil_iff.mpr (by positivity)
  let x' := Real.exp l'
  have hx' : L x' = l' := Real.log_exp l'
  have haux : L x' ^ C₀ = (m₀ : ℝ) + 1 := by rw [hx', hl'pow]
  have hceil : Nat.ceil (L x' ^ C₀) = m₀ + 1 := by
    rw [haux, ← Nat.cast_one, ← Nat.cast_add, Nat.ceil_natCast]
  have hrun (y : ℝ) (hly : 2 ≤ L y) (hlo : L y / 2 ≤ S₀)
      (hhi : S₀ ≤ 2 * L y) :=
    hrec N M U (Fin 0) Cpos G' A labels Δ Finset.univ y B H
      (fun a => (V a).smoothMask) (fun a => (V a).periodicMask)
      (fun a => (V a).observable) (fun a => (V a).test) qmask W ρ
      hnil hlen hly hS hlo hhi hH hHsize hmodel hcoord hlist.2.2.2.1 hcomp hflow'
      hcard hmask.1 hmask.2.1 htest C₀ le_rfl
  obtain ⟨Q₁, Ω₁, table₁, hQ₁, _, hQ₁size, hΩ₁, hτ₁, htable₁⟩ :=
    hrun x hL (by linarith) hSL
  have hrun' := hrun x' (by rw [hx']; exact hL.trans hl')
    (by rw [hx']; linarith) (by rw [hx']; linarith)
  dsimp only at hrun'
  rw [hceil] at hrun'
  obtain ⟨Q₂, Ω₂, table₂, hQ₂, _, hQ₂size, hΩ₂, hτ₂, htable₂⟩ := hrun'
  have herr : (L x' ^ (2 : ℕ))⁻¹ ≤ (L x ^ (2 : ℕ))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hx'.symm ▸ hl') 2)
  let I (a : U) := SpRelationSpec.window G'.windows a
  have ht₁ : SpectrumTables I (fun a => (V a).test) m₀ Q₁ Ω₁ (L x ^ (2 : ℕ))⁻¹ table₁ :=
    fun i => htable₁ i (Finset.mem_univ i)
  have ht₂ : SpectrumTables I (fun a => (V a).test) (m₀ + 1) Q₂ Ω₂ (L x ^ (2 : ℕ))⁻¹ table₂ := by
    intro i j
    obtain ⟨h₁,h₂,h₃⟩ := htable₂ i (Finset.mem_univ i) j
    exact ⟨h₁,h₂,fun n hn => (h₃ n hn).trans herr⟩
  obtain ⟨table, htable⟩ :=
    merge_grid_tables I (fun a => (V a).test) (fun _ => G.windows.length_pos)
      hm₀ hM₀ table₁ table₂ ht₁ ht₂
  let Q := Q₁ * Q₂
  let Ω := Ω₁ ∪ Ω₂
  have hQ : 0 < Q := Nat.mul_pos hQ₁ hQ₂
  have hQsize : (Q : ℝ) ≤ L x ^ C := by
    simp only [Q, Nat.cast_mul]
    rw [haux] at hQ₂size
    exact (mul_le_mul (hQ₁size.trans (Nat.le_ceil _)) hQ₂size (by positivity)
      (by positivity)).trans hprod
  have hΩ : (Ω.card : ℝ) ≤ L x ^ C := by
    rw [haux] at hΩ₂
    have hu := Finset.card_union_le Ω₁ Ω₂
    exact (show (Ω.card : ℝ) ≤ (Ω₁.card : ℝ) + Ω₂.card by exact_mod_cast hu).trans
      ((add_le_add (hΩ₁.trans (Nat.le_ceil _)) hΩ₂).trans hsum)
  have hτ : ∀ τ ∈ Ω, |τ| ≤ G.Y ^ C₁ := fun τ hτ =>
    (Finset.mem_union.mp hτ).elim (hτ₁ τ) (hτ₂ τ)
  obtain ⟨hG, _, _, _, hd, hdata⟩ := hlist
  have hRH : H ≤ max 1 lengthHi * H := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 lengthHi) (by linarith : 0 ≤ H)
  refine finishOnSublist U (fun i => (V i).window) (fun i => (V i).test)
    ⟨hG, hl.2⟩ ?_ hd (fun i => ⟨(hdata i).1, (hdata i).2.1, (hdata i).2.2.1⟩)
    ?_ Q Ω table hQ hQsize hΩ hτ ?_
  · refine le_trans ?_ hU
    have hratio : G.windows.length ≤ max 1 lengthHi * h :=
      hl.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 lengthHi) hl.1.le)
    have hr : 0 < max 1 lengthHi := zero_lt_one.trans_le (le_max_left _ _)
    have hHp : 0 < H := by linarith
    change (G.Y / h) / (max 1 lengthHi * H) ≤ (G.Y / G.windows.length) / H
    rw [div_div, div_div]
    apply div_le_div_of_nonneg_left G.Y_pos.le (mul_pos hG hHp)
    simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_right hratio hHp.le
  · intro i
    obtain ⟨_, _, hlen, _, _, _, hf, hb, hv, hbiased⟩ := hdata i
    refine ⟨terminalBias_mono (by linarith) hRH hbiased, ?_⟩
    rw [← hlen] at hG
    exact fun n hn => test_norm hG hb hv.1 (fun n => hf _) hn
  · intro i j
    rw [(hW i).1]
    exact htable i j

private theorem oneDimensionalCenter {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (a : Module.Basis (Fin 1) ℝ (SpCentralSpec.Center N))
    (ha : InvVerticalSpec.IsPeriodBasis (X := M) a)
    {η : SpCentralSpec.Center N →ₗ[ℝ] ℝ} {F : M.Quotient → ℂ} {H : ℝ}
    (hη : η ≠ 0) (hF : InvPolySpec.HasVerticalFrequency M η F)
    (hH : InvVerticalSpec.FrequencyHeight a H η) :
    let Z := (a 0 : N.Algebra)
    (∀ U : N.Algebra, (∀ W : N.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) ∧
    ∃ m : ℤ, m ≠ 0 ∧ |(m : ℝ)| ≤ H ∧ HasCentralFrequency M Z m F := by
  classical
  let z := a 0
  let Z := (z : N.Algebra)
  have hz : ∀ w : SpCentralSpec.Center N, w = (a.repr w 0) • z := by
    intro w
    simpa [z, Fin.sum_univ_one] using (a.sum_repr w).symm
  have hrepr (t : ℝ) : a.repr (t • z) 0 = t := by
    simp [z]
  have hper (t : ℝ) : N.exp (t • Z) ∈ M.lattice ↔ ∃ m : ℤ, t = (m : ℝ) := by
    change N.exp ((t • z : SpCentralSpec.Center N) : N.Algebra) ∈ M.lattice ↔ _
    rw [ha]
    simp only [Fin.forall_fin_one, hrepr]
  obtain ⟨m, hm⟩ := hF.2.1 z (by simpa [Z] using (hper 1).2 ⟨1, by norm_num⟩)
  refine ⟨?_, m, ?_, ?_, ?_⟩
  · intro U hU
    have hc : U ∈ SpCentralSpec.Center N := by
      change U ∈ LieModule.maxTrivSubmodule ℝ N.Algebra N.Algebra
      rw [LieModule.mem_maxTrivSubmodule]
      intro W
      rw [← lie_skew, hU, neg_zero]
    exact ⟨a.repr ⟨U,hc⟩ 0, congrArg Subtype.val (hz ⟨U,hc⟩)⟩
  · intro hm0
    apply hη
    ext w
    change η w = 0
    have hw := congrArg η (hz w)
    rw [map_smul, smul_eq_mul, hm, hm0, Int.cast_zero, mul_zero] at hw
    exact hw
  · rw [← hm]
    exact SpReconstruct.abs_le_height (hH 0)
  · refine ⟨⟨?_, hF.1 z, hper⟩, ?_⟩
    · intro h0
      apply a.ne_zero 0
      exact Subtype.ext h0
    · intro t y
      have ht := hF.2.2 (t • z) y
      rw [map_smul, smul_eq_mul, hm, mul_comm t (m : ℝ)] at ht
      exact ht

private theorem reindexBiasedList {D k m n : ℕ} {Y h Q R lo hi loLen hiLen h' : ℝ}
    {W : ℕ → ℝ} {ρ : ArithmeticSequence} {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
    (old : IsBiasedList.{u,v} D k Y h Q lo hi loLen hiLen h' W ρ I A)
    (e : Fin n ↪ Fin m) (test : Fin n → IntegerSequence) (hR : 0 < R)
    (hn : (Y / h) / R ≤ (n : ℝ))
    (ht : ∀ i, (∃ r, IsTerminalAtom.{u,v} D k r R (I (e i)) (test i)) ∧
      HasTerminalBias R (I (e i)) W ρ (test i)) :
    IsBiasedList.{u,v} D k Y h R lo hi loLen hiLen h' W ρ (I ∘ e) test := by
  obtain ⟨hh, hy, _, hlo, hhi, hLen, hLb, hUb, _, hdisj, hI⟩ := old
  refine ⟨hh, hy, hR, hlo, hhi, hLen, hLb, hUb, hn,
    fun _ _ h => hdisj (e.injective.ne h), fun i => ?_⟩
  exact ⟨(hI (e i)).1, (hI (e i)).2.1, (hI (e i)).2.2.1, ht i⟩

private theorem graphVertexBound {N : NilpotentLieGroup.{u,v}} {k d m r : ℕ}
    {M : FilteredNilmanifold N k} {C : PositionBounds}
    (G : ComparisonGraph M d (Fin m) (Fin r) C)
    (hN : 1 ≤ SpExpandSpec.graphScale G) :
    (m : ℝ) ≤ (C.upper + 1) * SpExpandSpec.graphScale G := by
  classical
  let top := ⌊C.upper * SpExpandSpec.graphScale G⌋
  let y := SpRelationSpec.position G.windows
  have hsub : (Finset.univ.image (fun i : Fin m => ⌊y i⌋)) ⊆ Finset.Icc 0 top := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr ?_, Int.floor_mono (G.positions a).2⟩
    exact (mul_nonneg C.lower_pos.le (zero_le_one.trans hN)).trans (G.positions a).1
  have hinj : Function.Injective (fun i : Fin m => ⌊y i⌋) := by
    intro a b heq
    by_contra hab
    have ha := Int.floor_le (y a)
    have hb := Int.floor_le (y b)
    have ha' := Int.lt_floor_add_one (y a)
    have hb' := Int.lt_floor_add_one (y b)
    change ⌊y a⌋ = ⌊y b⌋ at heq
    rw [heq] at ha ha'
    have hd : 1 ≤ |y a - y b| := G.windows.separated a b hab
    exact (not_lt_of_ge hd) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have htop : 0 ≤ top := Int.floor_nonneg.mpr
    (mul_nonneg (C.lower_pos.le.trans C.lower_le_upper) (zero_le_one.trans hN))
  have hsize : ((Finset.Icc 0 top).card : ℝ) = (top : ℝ) + 1 := by
    have h := Int.card_Icc_of_le 0 top (by omega)
    rw [sub_zero] at h
    exact_mod_cast h
  have hm : m ≤ (Finset.Icc 0 top).card := by
    have hc := Finset.card_le_card hsub
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] using hc
  calc
    (m : ℝ) ≤ ((Finset.Icc 0 top).card : ℝ) := by exact_mod_cast hm
    _ = (top : ℝ) + 1 := hsize
    _ ≤ (C.upper + 1) * SpExpandSpec.graphScale G := by
      have := Int.floor_le (C.upper * SpExpandSpec.graphScale G)
      nlinarith

private theorem graphEdgeDensity {N : NilpotentLieGroup.{u,v}} {k d m r : ℕ}
    {M : FilteredNilmanifold N k} {C : PositionBounds}
    (G : ComparisonGraph M d (Fin m) (Fin r) C) {H K : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hprime : 0 < primeCount G.T)
    (hm : 0 < m) (hV : (m : ℝ) ≤ K * SpExpandSpec.graphScale G)
    (hE : SpExpandSpec.graphScale G * (primeCount G.T : ℝ) ^ 2 / H ≤ (r : ℝ)) :
    (H * K)⁻¹ ≤ density G Finset.univ := by
  have hp : 0 < (primeCount G.T : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hprime) _
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he : edgeCount G.incidence Finset.univ Finset.univ = r := by
    simp [edgeCount, recordsBetween]
  rw [density, he, Finset.card_univ, Fintype.card_fin]
  apply (le_div_iff₀ (mul_pos hm' hp)).2
  calc
    (H * K)⁻¹ * ((m : ℝ) * (primeCount G.T : ℝ) ^ 2) ≤
        (H * K)⁻¹ * ((K * SpExpandSpec.graphScale G) * (primeCount G.T : ℝ) ^ 2) := by
      gcongr
    _ = SpExpandSpec.graphScale G * (primeCount G.T : ℝ) ^ 2 / H := by field_simp
    _ ≤ _ := hE

private theorem rationalHeight_mono {x H H' : ℝ}
    (h : RationalEntryHeightAtMost x H) (hle : H ≤ H') : RationalEntryHeightAtMost x H' :=
  let ⟨a, ha, hb⟩ := h
  ⟨a, ha, hb.trans hle⟩

private theorem basisHeight_mono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) {H H' : ℝ}
    (h : B.structureConstantsHeightAtMost H) (hle : H ≤ H') :
    B.structureConstantsHeightAtMost H' :=
  fun i j l => rationalHeight_mono (h i j l) hle

private theorem controlledModel_mono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} {Λ : Subgroup N.G} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {H H' : ℝ} (h : GridDSpec.ControlledModel M Λ b H) (hle : H ≤ H') :
    GridDSpec.ControlledModel M Λ b H' := by
  obtain ⟨hH, hlat, hsub, hfil, hstr, ⟨B,hB₁,hB₂,hB⟩, hgrid₁, hgrid₂, hquo⟩ := h
  refine ⟨hH.trans hle, hlat, hsub, hfil, (fun i j l => rationalHeight_mono (hstr i j l) hle),
    ⟨B, (fun i j => rationalHeight_mono (hB₁ i j) hle),
      (fun i j => rationalHeight_mono (hB₂ i j) hle), basisHeight_mono B hB hle⟩,
    ?_, ?_, ?_⟩
  · obtain ⟨a,b,ha,hb,h⟩ := hgrid₁
    exact ⟨a,b,ha.trans hle,hb.trans hle,h⟩
  · obtain ⟨a,b,ha,hb,h⟩ := hgrid₂
    exact ⟨a,b,ha.trans hle,hb.trans hle,h⟩
  · intro j
    obtain ⟨e,a,J,hJ,hproj,hlift,hbr,hg₁,hg₂⟩ := hquo j
    refine ⟨e,a,J,hJ,(fun i l => rationalHeight_mono (hproj i l) hle),
      (fun i l => rationalHeight_mono (hlift i l) hle),
      (fun i l r => rationalHeight_mono (hbr i l r) hle), ?_, ?_⟩
    · obtain ⟨a,b,ha,hb,ha',hb',h⟩ := hg₁
      exact ⟨a,b,ha,hb,ha'.trans hle,hb'.trans hle,h⟩
    · obtain ⟨a,b,ha,hb,ha',hb',h⟩ := hg₂
      exact ⟨a,b,ha,hb,ha'.trans hle,hb'.trans hle,h⟩

private theorem smoothMask_mono {b : ℝ → ℂ} {Q R : ℝ} (hb : IsSmoothMask Q b) (hle : Q ≤ R) :
    IsSmoothMask R b := by
  rcases hb with ⟨hb, K, hLip, hK⟩
  exact ⟨hb, K, hLip, hK.trans hle⟩

private theorem periodicMask_mono {v : IntegerSequence} {Q R : ℝ}
    (hv : IsPeriodicMask Q v) (hle : Q ≤ R) : IsPeriodicMask R v := by
  rcases hv with ⟨hv, q, hq, hqQ, hp⟩
  exact ⟨hv, q, hq, hqQ.trans hle, hp⟩

private theorem enlargedList_mono {N : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d}
    {lo hi Y h Q R : ℝ} {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    {V : Fin m → SpDivideSpec.WindowTest M} (hQ : 0 < Q) (hle : Q ≤ R)
    (hlist : SpDivideSpec.IsEnlargedBiasedList B lo hi Y h Q W ρ V) :
    SpDivideSpec.IsEnlargedBiasedList B lo hi Y h R W ρ V := by
  obtain ⟨hh, hY, hcnt, hB, hdisj, hd⟩ := hlist
  refine ⟨hh, hY, (div_le_div_of_nonneg_left (div_nonneg hY.le hh.le) hQ hle).trans hcnt,
    basisHeight_mono B hB hle, hdisj, ?_⟩
  intro i
  obtain ⟨hlo,hhi,hlen,hg,hF,hFQ,hF₁,hb,hv,hbias⟩ := hd i
  exact ⟨hlo,hhi,hlen,hg,hF,hFQ.trans hle,hF₁,smoothMask_mono hb hle,periodicMask_mono hv hle,
    terminalBias_mono hQ hle hbias⟩

private theorem spectrum_mono {X Y h Q R lo hi loLen hiLen err : ℝ} {C : ℝ} {C₁ C₂ : ℕ}
    {W : ℕ → ℝ} {ρ : ArithmeticSequence} (hY : 1 ≤ Y) (hQ : 0 < Q) (hle : Q ≤ R) (hC : C₁ ≤ C₂)
    (hA : HasCommonSpectrumReal X Y h Q lo hi loLen hiLen err C C₁ W ρ) (hh : 0 < h) :
    HasCommonSpectrumReal X Y h R lo hi loLen hiLen err C C₂ W ρ := by
  obtain ⟨h', m, I, A, q, Ω, table, hp, hlo, hhi, hcnt, hdisj, hq, hqL, hΩ, hτ, hd⟩ := hA
  refine ⟨h', m, I, A, q, Ω, table, hp, hlo, hhi, ?_, hdisj, hq, hqL, hΩ, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left (div_nonneg (zero_le_one.trans hY) hh.le) hQ hle).trans hcnt
  · exact fun τ h => (hτ τ h).trans (pow_le_pow_right₀ hY hC)
  · intro i
    obtain ⟨hlo,hhi,hlen,hAb,hbias,htab⟩ := hd i
    exact ⟨hlo,hhi,hlen,hAb,terminalBias_mono hQ hle hbias,htab⟩

private theorem realizes_nilsequence {D k : ℕ} (T : SpTestsSpec.TestModel.{u,v} D k)
    {Q R : ℝ} {f : IntegerSequence} (h : SpTestsSpec.Realizes Q T f) (hle : Q ≤ R) :
    IsTerminalNilsequence.{u,v} D k
      (match T with | .point => 0 | .positive r _ => r) R f := by
  cases T with
  | point =>
    obtain ⟨z, hz, hzQ, hval⟩ := h
    simpa only [IsTerminalNilsequence, if_true] using
      (show ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ‖c‖ ≤ R ∧ ∀ n, f n = c from ⟨z, hz, hzQ.trans hle, hval⟩)
  | positive r A =>
    obtain ⟨hr, hD, hfil, hB, p, F, hF, hval⟩ := h
    simp only [IsTerminalNilsequence, ite_eq_right hr.ne']
    refine ⟨hD, A.group, A.space, A.basis, FilteredNilmanifold.AdaptedPolynomial.eval A.space p, F,
      hfil, basisHeight_mono _ hB hle, ⟨p, rfl⟩, hF.2.1, hF.2.2.trans hle, hF.1, ?_⟩
    rw [hval]
    exact fun _ => rfl

/-- The selected length ranges between fixed multiples of the original
length. All scale comparisons below are uniform on that whole range. -/
private theorem selectedScale
    (hbudget : BudgetSpec.logarithmicBudgetStatement.{0})
    {X Y h : ℕ → ℝ} {B a b : ℝ} (hB : 1 < B)
    (hsc : IsTerminalScale atTop B X Y h) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ l : ℝ, a * h i ≤ l → l ≤ b * h i →
      1 ≤ l ∧ 1 ≤ N (Y i) l ∧ 2 ≤ L (X i) ∧ 2 ≤ S (Y i) l ∧
      3 / 4 * L (X i) ≤ S (Y i) l ∧ S (Y i) l ≤ 2 * L (X i) ∧
      L (X i) ^ (-C) ≤ l ∧ l ≤ L (X i) ^ C ∧ a * L (X i) ^ (10 * B + 2) ≤ l := by
  obtain ⟨hX, hY, C, hC, hlen⟩ := hsc
  have hb : 0 < b := ha.trans_le hab
  have hL : Tendsto (fun i => L (X i)) atTop atTop := Real.tendsto_log_atTop.comp hX
  have hunif : ∀ᶠ i in atTop, ∀ l : ℝ, a * h i ≤ l → l ≤ b * h i →
      1 ≤ l ∧ L (X i) ^ (-(C + 1)) ≤ l ∧ l ≤ L (X i) ^ (C + 1) ∧
      a * L (X i) ^ (10 * B + 2) ≤ l := by
    filter_upwards [hlen, hL.eventually_ge_atTop (max 1 (max a⁻¹ b))] with i hi hLi l hlo hhi
    have h1 : 1 ≤ L (X i) := (le_max_left _ _).trans hLi
    have hp : 0 < L (X i) := zero_lt_one.trans_le h1
    have ha' : a⁻¹ ≤ L (X i) := (le_max_left _ _).trans ((le_max_right _ _).trans hLi)
    have hb' : b ≤ L (X i) := (le_max_right _ _).trans ((le_max_right _ _).trans hLi)
    have hpower : L (X i) ≤ L (X i) ^ (10 * B + 2) := by
      simpa using (Real.rpow_le_rpow_of_exponent_le h1 (show 1 ≤ 10 * B + 2 by linarith))
    have hlarge : 1 ≤ a * L (X i) := by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ ha).mp ha'
    have hlow : 1 ≤ l := hlarge.trans ((mul_le_mul_of_nonneg_left (hpower.trans hi.1) ha.le).trans hlo)
    refine ⟨hlow, (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans hlow,
      hhi.trans ?_, (mul_le_mul_of_nonneg_left hi.1 ha.le).trans hlo⟩
    rw [Real.rpow_add hp, Real.rpow_one, mul_comm (L (X i) ^ C)]
    exact mul_le_mul hb' hi.2 ((Real.rpow_nonneg hp.le _).trans hi.1) hp.le
  have hpow (c : ℝ) (hc : a ≤ c ∧ c ≤ b) :
      HasFixedLogPowerSize atTop X (fun i => c * h i) := by
    refine ⟨C + 1, by linarith, ?_⟩
    filter_upwards [hunif, hlen, hL.eventually_ge_atTop 1] with i hi hli hL'
    have hh : 0 ≤ h i := (Real.rpow_nonneg (zero_le_one.trans hL') _).trans hli.1
    have he := hi (c * h i) (mul_le_mul_of_nonneg_right hc.1 hh) (mul_le_mul_of_nonneg_right hc.2 hh)
    exact ⟨he.2.1, he.2.2.1⟩
  obtain ⟨hNa, hSa, _, _⟩ := hbudget atTop X Y (fun i => a * h i) hX hY (hpow a ⟨le_rfl,hab⟩)
  obtain ⟨hNb, hSb, _, _⟩ := hbudget atTop X Y (fun i => b * h i) hX hY (hpow b ⟨hab,le_rfl⟩)
  have hnum := hL.eventually_ge_atTop 4
  have quarter : 0 < (1 / 4 : ℝ) := by norm_num
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [hnum, hNa.eventually_ge_atTop 1, hNb.eventually_ge_atTop 1,
    hSa.isLittleO.bound quarter, hSb.isLittleO.bound quarter, hunif, hlen] with i hLi hNa hNb hSa hSb hu hh l hlo hhi
  obtain ⟨hl, hp₁, hp₂, hp₃⟩ := hu l hlo hhi
  have hhp : 0 < h i := (Real.rpow_pos_of_pos (by linarith : 0 < L (X i)) _).trans_le hh.1
  have hYp : 0 < Y i := by
    have hz : 0 < Y i / (b * h i) := zero_lt_one.trans_le hNb
    exact (div_pos_iff.mp hz).resolve_right (fun h => (mul_pos hb hhp).not_gt h.2) |>.1
  have hdivb : N (Y i) (b * h i) ≤ N (Y i) l :=
    div_le_div_of_nonneg_left hYp.le (zero_lt_one.trans_le hl) hhi
  have hdiva : N (Y i) l ≤ N (Y i) (a * h i) :=
    div_le_div_of_nonneg_left hYp.le (mul_pos ha hhp) hlo
  have hsb : S (Y i) (b * h i) ≤ S (Y i) l :=
    Real.log_le_log (zero_lt_one.trans_le hNb) hdivb
  have hsa : S (Y i) l ≤ S (Y i) (a * h i) :=
    Real.log_le_log (zero_lt_one.trans_le (hNb.trans hdivb)) hdiva
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ L (X i) by linarith),
    abs_le] at hSa hSb
  have hLS : 3 / 4 * L (X i) ≤ S (Y i) l := by linarith [hSb.1]
  exact ⟨hl, hNb.trans hdivb, by linarith, by linarith,
    hLS, by linarith [hSa.2], hp₁, hp₂, hp₃⟩

private theorem envelope_subpower (c e : ℝ) (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, spectralEnvelope c x ≤ L x ^ e := by
  have ht := (isLittleO_rpow_exp_atTop c).bound he
  have hL := Real.tendsto_log_atTop.eventually_gt_atTop 1
  filter_upwards [tendsto_tStar.eventually ht, hL] with x hx hL
  have hp : 0 < L x := zero_lt_one.trans hL
  have ht' : Real.exp (tStar x) = Real.log (L x) := Real.exp_log (Real.log_pos hL)
  have hh : tStar x ^ c ≤ e * Real.log (L x) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ht'] at hx
    have hlog : 0 < Real.log (L x) := Real.log_pos hL
    rw [abs_of_pos hlog] at hx
    exact (le_abs_self _).trans hx
  rw [spectralEnvelope, Real.rpow_def_of_pos hp e, mul_comm (Real.log (L x)) e]
  exact Real.exp_le_exp.mpr hh

private theorem envelope_le_half_log (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, spectralEnvelope c x ≤ L x / 2 := by
  filter_upwards [envelope_subpower c (1 / 2) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 : ℝ)] with x hx hl
  change 4 ≤ L x at hl
  refine hx.trans ?_
  rw [← Real.sqrt_eq_rpow]
  have hs := Real.sq_sqrt (show 0 ≤ L x by linarith)
  have hs' : 2 ≤ Real.sqrt (L x) := by
    convert Real.sqrt_le_sqrt hl using 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  nlinarith

private theorem envelope_absorb (c K : ℝ) (hc : 0 < c) (hK : 1 ≤ K)
    (hloss : SpTestsSpec.spectralLossStatement) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ spectralEnvelope c x ∧
      K * spectralEnvelope c x ≤ spectralEnvelope (c + 1) x := by
  have he : ∀ᶠ x : ℝ in atTop, K ≤ spectralEnvelope c x := by
    have ht := (tendsto_rpow_atTop hc).comp tendsto_tStar
    exact (Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop K
  filter_upwards [he, hloss 1 c hc] with x hx ⟨h₂,hb⟩
  refine ⟨h₂, le_trans ?_ hb⟩
  rw [pow_one, mul_comm K]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private theorem selectedLengthGraphBounds {a b h l : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hlo : a * h ≤ l) (hhi : l ≤ b * h) :
    let c := min a b⁻¹
    0 < c ∧ c * h ≤ l ∧ l ≤ h / c := by
  have hb : 0 < b := ha.trans_le hab
  let c := min a b⁻¹
  have hc : 0 < c := lt_min ha (inv_pos.mpr hb)
  refine ⟨hc, (mul_le_mul_of_nonneg_right (min_le_left ..) hh.le).trans hlo, hhi.trans ?_⟩
  have h := inv_anti₀ hc (min_le_right a b⁻¹)
  rw [inv_inv] at h
  exact (mul_le_mul_of_nonneg_right h hh.le).trans_eq (by rw [div_eq_mul_inv, mul_comm])

open private class_le_dimension from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpCentral
open private primeDrawWeight_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpWeight

private theorem terminalWeight_nonnegative {X P : ℝ} {ν : ℕ → ℝ} {s : ℕ}
    {b B : ℝ} {second : Option (ℝ × ℝ)}
    (hν : IsProbabilityWeight (dyadicPrimeBand P) ν) :
    ∀ n, 0 ≤ terminalWeight X P ν s b B second n := by
  intro n
  have hBand (b B : ℝ) : 0 ≤ logPrimeBandWeight X b B n := by
    unfold logPrimeBandWeight bandWeight harmonicMass
    positivity
  have hInit : 0 ≤ initialWeight P ν s n := primeDrawWeight_nonneg hν.1 s n
  unfold terminalWeight intermediateWeight
  cases second with
  | none => exact mul_nonneg hInit (hBand b B)
  | some exponents =>
    exact mul_nonneg (mul_nonneg hInit (hBand exponents.1 exponents.2)) (hBand b B)

private theorem positiveDimensionUnobstructed
    (hdescent : DescentSpec.descentStatement.{0,u,v,0,0})
    {D k kMax d : ℕ} {δ : ℝ}
    (hpar : StructuralParametersAdmissible D kMax δ) (hδ : δ ≤ WidthSpec.delta)
    (hk : 0 < k) (hd : 0 < d) (hdD : d ≤ D)
    (hdeg : 0 < d * filtrationStretch D k d) (hkm : d * filtrationStretch D k d ≤ kMax) :
    ∃ (bg : ℝ) (CP CV : ℕ), 2 ≤ bg ∧ 2 ≤ CP ∧ 2 ≤ CV ∧
    ∀ (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (ρ α : ℕ → ArithmeticSequence)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ))
      (lo hi loLen hiLen F : ℝ) (hlo : 0 < lo) (hhi : lo ≤ hi),
      0 < loLen → loLen ≤ hiLen → 0 < F → bg + 2 ≤ b →
      IsTerminalScale atTop B X Y h →
      IsTerminalWeightData atTop a b B s second X P ν →
      (∀ᶠ i in atTop, OneBounded (ρ i) ∧ PrimeRelation (logPrimeBand (X i) b B) (ρ i) (α i)) →
      ∀ C : ℝ, (CP : ℝ) ≤ C →
      ∃ R E : ℝ, 0 < R ∧ F ≤ R ∧ F ≤ E ∧
      ∀ᶠ i in atTop,
        ∀ (l : ℝ), loLen * h i ≤ l → l ≤ hiLen * h i →
        ∀ {G : NilpotentLieGroup.{u,v}}
          (M : FilteredNilmanifold G (d * filtrationStretch D k d))
          (basis : AdaptedIntegralBasis M d) (m : ℕ) (V : Fin m → SpDivideSpec.WindowTest M)
          (Z : G.Algebra) (frequency : Fin m → ℤ) (period : ℕ),
          let Q := spectralEnvelope F (X i)
          let W := terminalWeight (X i) (P i) (ν i) s b B second
          (∀ j, M.layer j = characteristicLayer G D k d j) →
          SpDivideSpec.IsEnlargedBiasedList basis lo hi (Y i) l Q W (ρ i) V →
          (∀ U : G.Algebra, (∀ W : G.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) →
          (∀ v, HasCentralFrequency M Z (frequency v) (V v).observable ∧
            frequency v ≠ 0 ∧ |(frequency v : ℝ)| ≤ Q) →
          0 < period → (period : ℝ) ≤ Q →
          (∀ v, Function.Periodic (V v).periodicMask (period : ℤ)) →
          (∀ v, ¬ GridDSpec.UnitGridObstruction M basis.basis (V v).g (V v).window
            (spectralEnvelope R (X i))) →
          HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope E (X i))
            lo hi loLen hiLen 1 C CV W (ρ i) := by
  obtain ⟨bg, Ch, Cgroup, Cgrid, Cvector, Cleft, hbg, _, hdes⟩ :=
    uniformDescent hdescent hpar hδ hdeg hkm hdD
  have hbg' : 2 ≤ bg := (by norm_num : (2 : ℝ) ≤ 1100).trans
    ((le_max_left _ _).trans hbg.le)
  obtain ⟨CP, CV, hCP, hCV, hspec⟩ :=
    positiveSpectrum.{u,v} d (d * filtrationStretch D k d) Ch Cgroup Cgrid Cvector Cleft 1
  refine ⟨bg, CP, CV, hbg', hCP, hCV, ?_⟩
  intro X Y h P ν ρ α a b B s second lo hi loLen hiLen F hlo hhi
    hLo hLoHi hF hb hsc hw hρ C hC
  let c := min loLen hiLen⁻¹
  have hc : 0 < c := lt_min hLo (inv_pos.mpr (hLo.trans_le hLoHi))
  have hb1 : 1 < b := hw.2.2.1
  have hbB : b < B := hw.2.2.2.1
  obtain ⟨Cgraph, Rgraph, hCg, hRg, hgraph⟩ :=
    Graph.comparisonGraph.{0,u,v} atTop X P Y h ν ρ α a b B s D k d second lo hi c F
      hsc hw hρ hlo hhi hc hF hk hd hdD
  obtain ⟨Cscale, hCscale, hscale⟩ :=
    selectedScale Budget.logarithmicBudget (hb1.trans hbB) hsc hLo hLoHi
  let pos : PositionBounds := ⟨lo, hi, 4, hlo, hhi, by norm_num⟩
  let K := hi + 1
  have hK : 1 ≤ K := by linarith [hlo.trans_le hhi]
  let F₀ := max F (Cgraph + 1)
  have hF₀ : 0 < F₀ := hF.trans_le (le_max_left ..)
  let adm (i : ℕ) (A : GraphData.{u,v} pos (d * filtrationStretch D k d) d) :=
    A.graph.Y = Y i ∧
    loLen * h i ≤ A.graph.windows.length ∧ A.graph.windows.length ≤ hiLen * h i ∧
    L (X i) ^ b / 2 ≤ A.graph.T ∧ A.graph.T ≤ L (X i) ^ B ∧
    A.controlled (spectralEnvelope F₀ (X i)) K
  have hadm (f : ℕ → ℕ) (A : ℕ → GraphData.{u,v} pos (d * filtrationStretch D k d) d)
      (hf : ∀ j, j ≤ f j) (hA : ∀ j, adm (f j) (A j)) :
      IsLogarithmicScale atTop (X ∘ f) (fun j => (A j).graph.Y) ∧
      HasFixedLogPowerSize atTop (X ∘ f) (fun j => (A j).graph.windows.length) ∧
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in atTop,
        L (X (f j)) ^ b / 2 ≤ (A j).graph.T ∧ (A j).graph.T ≤ L (X (f j)) ^ B ∧
        cₕ * L (X (f j)) ^ (10 * B + 2) ≤ (A j).graph.windows.length) ∧
      (∀ᶠ j in atTop, (A j).controlled (spectralEnvelope F₀ ((X ∘ f) j)) K) := by
    have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
    obtain ⟨C, hC, hY⟩ := hsc.2.1
    refine ⟨⟨C, hC, ?_⟩, ⟨Cscale, hCscale, ?_⟩, ⟨loLen, hLo, ?_⟩,
      Eventually.of_forall fun j => (hA j).2.2.2.2.2⟩
    · filter_upwards [hf'.eventually hY] with j hj
      dsimp only [Function.comp_apply]
      rw [(hA j).1]
      exact hj
    · filter_upwards [hf'.eventually hscale] with j hj
      obtain ⟨_,_,_,_,_,_,hlo,hhi,_⟩ := hj _ (hA j).2.1 (hA j).2.2.1
      exact ⟨hlo,hhi⟩
    · filter_upwards [hf'.eventually hscale] with j hj
      exact ⟨(hA j).2.2.2.1, (hA j).2.2.2.2.1,
        (hj _ (hA j).2.1 (hA j).2.2.1).2.2.2.2.2.2.2.2⟩
  obtain ⟨n, hflow⟩ := hdes X hsc.1 b B hb hbB pos adm F₀ K hF₀ hadm
  let R := max F (max Rgraph (n : ℝ))
  let E₀ := max (max F F₀) (max (n : ℝ) 1)
  have hE₀ : 0 < E₀ := hF.trans_le ((le_max_left ..).trans (le_max_left ..))
  refine ⟨R, E₀ + 1, hF.trans_le (le_max_left ..), le_max_left ..,
    (show F ≤ E₀ by exact (le_max_left ..).trans (le_max_left ..)).trans (by linarith), ?_⟩
  have hmono := (tendsto_tStar.comp hsc.1).eventually_ge_atTop 1
  have hGabs := hsc.1.eventually (envelope_absorb Cgraph K hCg hK SpTests.spectralLoss)
  have hEabs := hsc.1.eventually
    (envelope_absorb E₀ (max 1 hiLen) hE₀ (le_max_left _ _) SpTests.spectralLoss)
  have hEsmall := hsc.1.eventually (envelope_le_half_log E₀)
  have hTlarge : ∀ᶠ i in atTop, (2 : ℝ) ≤ L (X i) ^ b / 2 := by
    have ht := (tendsto_rpow_atTop (show 0 < b by linarith)).comp (Real.tendsto_log_atTop.comp hsc.1)
    filter_upwards [ht.eventually_ge_atTop (4 : ℝ)] with i hi
    change 4 ≤ L (X i) ^ b at hi
    linarith
  filter_upwards [hgraph, hscale, hflow, hmono, hGabs, hEabs, hEsmall, hTlarge] with
    i hg hsi hf ht hGa hEa hEs hTl
  intro l hll hlu G M basis m V Z freq period Q W hfil hlist hcenter hfreq hperiod hpQ hpper hunob
  obtain ⟨hl, hn, hL, hS, hLS, hSL, _, _, _⟩ := hsi l hll hlu
  have hₕ : 0 < h i := by
    by_contra! h
    exact (not_lt_of_ge (hlu.trans (mul_nonpos_of_nonneg_of_nonpos (hLo.trans_le hLoHi).le h)))
      (zero_lt_one.trans_le hl)
  obtain ⟨_, hcl, hcu⟩ := selectedLengthGraphBounds hLo hLoHi hₕ hll hlu
  obtain ⟨r, j, A, H, hAY, hAlen, hAV, hAB, hAT, hTl', hTu, hEdges, hJ, hDiam, hH, hCtl, _⟩ :=
    hg l hcl hcu M basis m V Z freq period (spectralEnvelope R (X i))
      hfil hlist hcenter hfreq hperiod hpQ hpper
      (envelope_mono ht ((le_max_left ..).trans (le_max_right ..))) hunob
  have hScale : SpExpandSpec.graphScale A = N (Y i) l := by
    change N A.Y A.windows.length = _
    rw [hAY, hAlen]
  have hWin (v : Fin m) : (V v).window = SpRelationSpec.window A.windows v ∧
      (V v).g = A.windows.trajectory v := by
    refine ⟨?_, (hAV v).2.symm⟩
    have hv := (hAV v).1
    have hl := (hlist.2.2.2.2.2 v).2.2.1.trans hAlen.symm
    generalize (V v).window = I at hv hl ⊢
    cases I
    simp only [SpRelationSpec.window, ShortInterval.mk.injEq]
    exact ⟨hv.symm, hl⟩
  have hV := graphVertexBound A (hScale.symm ▸ hn)
  have hm : 0 < m := by
    have h : 0 < (m : ℝ) :=
      (div_pos (zero_lt_one.trans_le hn) (Real.exp_pos _)).trans_le hlist.2.2.1
    exact_mod_cast h
  have hPrime : 0 < primeCount A.T := by
    have h₂ : (2 : ℝ) ≤ A.T := hTl.trans hTl'
    rw [hAT] at h₂ ⊢
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity)
    apply Finset.card_pos.mpr
    have hne : p ≠ 2 * 2 ^ j := by
      intro h
      have hd : 2 ∣ p := h ▸ dvd_mul_right 2 (2 ^ j)
      have he := (Nat.dvd_prime hp).mp hd
      have htwo : 2 ≤ (2 : ℕ) ^ j := by exact_mod_cast h₂
      omega
    have hband : GridDSpec.PrimeInBand ((2 : ℝ) ^ j) p :=
      ⟨hp, by exact_mod_cast hlt.le, by exact_mod_cast lt_of_le_of_ne hle hne⟩
    refine ⟨p, ?_⟩
    simp only [bandPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    exact ⟨hband.2.2, hband⟩
  let Hgraph := spectralEnvelope Cgraph (X i)
  let datum : GraphData.{u,v} pos (d * filtrationStretch D k d) d :=
    ⟨G, M, m, r, A, H, (Hgraph * K)⁻¹⟩
  have hE₀F : F ≤ E₀ := (le_max_left ..).trans (le_max_left ..)
  have hE₀F₀ : F₀ ≤ E₀ := (le_max_right ..).trans (le_max_left ..)
  have hCF₀ : Cgraph ≤ F₀ := (show Cgraph ≤ Cgraph + 1 by linarith).trans (le_max_right ..)
  have hCtl' : datum.controlled (spectralEnvelope F₀ (X i)) K := by
    have h₁ := envelope_mono (x := X i) ht hCF₀
    have h₂ : Hgraph * K ≤ spectralEnvelope F₀ (X i) := by
      rw [mul_comm]
      exact hGa.2.trans (envelope_mono ht (le_max_right ..))
    refine ⟨hCtl, hH.trans h₁, hDiam.trans h₁, ?_, ?_, hV, ?_,
      graphEdgeDensity A (H := Hgraph) (K := K) (Real.exp_pos _) (zero_lt_one.trans_le hK) hPrime hm hV ?_⟩
    · exact (show (A.J₀ : ℝ) ≤ 2 by exact_mod_cast hJ).trans (hGa.1.trans h₁)
    · rw [hScale]
      exact (div_le_div_of_nonneg_left (le_trans zero_le_one hn) (Real.exp_pos _)
        (envelope_mono ht (le_max_left ..))).trans hlist.2.2.1
    · exact inv_anti₀ (mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hK)) h₂
    · rw [hScale]
      exact hEdges
  have hAdm : adm i datum := ⟨hAY, hAlen.symm ▸ hll, hAlen.symm ▸ hlu, hTl', hTu, hCtl'⟩
  have hUn : datum.unobstructed (spectralEnvelope (n : ℝ) (X i)) := by
    apply unobstructed_mono datum (envelope_mono ht ((le_max_right ..).trans (le_max_right ..)))
    intro v
    change ¬ GridDSpec.UnitGridObstruction M A.basis (A.windows.trajectory v)
      (SpRelationSpec.window A.windows v) _
    rw [hAB, ← (hWin v).1, ← (hWin v).2]
    exact hunob v
  have hnE : (n : ℝ) ≤ E₀ := (le_max_left ..).trans (le_max_right ..)
  have hret : RetainedFlow A Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope E₀ (X i)) :=
    retainedFlow_mono A (Real.exp_pos _) (envelope_mono ht hnE) (hf datum hAdm hUn)
  have hQH := envelope_mono (x := X i) ht hE₀F
  have hList' := enlargedList_mono (Real.exp_pos _) hQH hlist
  have hListA : SpDivideSpec.IsEnlargedBiasedList basis pos.lower pos.upper A.Y
      A.windows.length (spectralEnvelope E₀ (X i)) W (ρ i) V := by
    rw [hAY, hAlen]
    exact hList'
  have hSA : S A.Y A.windows.length = S (Y i) l := by rw [hAY, hAlen]
  have hAns := hspec A basis V (X i) (h i) loLen hiLen (spectralEnvelope E₀ (X i)) C
    period W (ρ i) hC hEa.1 (by rw [hSA, pow_one]; linarith) (class_le_dimension basis)
    (hAlen.symm ▸ hl) hL (hSA.symm ▸ hS) (hSA.symm ▸ hLS) (hSA.symm ▸ hSL)
    (controlledModel_mono hCtl (hH.trans (envelope_mono ht (hCF₀.trans hE₀F₀)))) hAB
    ⟨hₕ, hAlen.symm ▸ hll, hAlen.symm ▸ hlu⟩ hWin hListA ⟨hperiod, hpQ.trans hQH, hpper⟩ hret
  rw [hAY] at hAns
  exact spectrum_mono (hl.trans ((one_le_div₀ (zero_lt_one.trans_le hl)).mp hn))
    (mul_pos (zero_lt_one.trans_le (le_max_left ..)) (Real.exp_pos _)) hEa.2 le_rfl hAns hₕ


/-- Reducing the dimension cap changes the nominal degree parameter, while
keeping the characteristic filtration at each dimension exactly the same. -/
private theorem rebase_nilsequence {D k d r : ℕ} (hd : d ≤ D) (hr : r ≤ d)
    {Q : ℝ} {f : IntegerSequence} :
    IsTerminalNilsequence.{u,v} D k r Q f ↔
      IsTerminalNilsequence.{u,v} d (filtrationStretch D k d) r Q f := by
  have hmul : filtrationStretch D k d * d.factorial = k * D.factorial :=
    Nat.div_mul_cancel ((Nat.factorial_dvd_factorial hd).trans (dvd_mul_left ..))
  have hs : filtrationStretch d (filtrationStretch D k d) r = filtrationStretch D k r := by
    change (filtrationStretch D k d * d.factorial) / r.factorial =
      (k * D.factorial) / r.factorial
    rw [hmul]
  by_cases hz : r = 0
  · simp [IsTerminalNilsequence, hz]
  simp only [IsTerminalNilsequence, if_neg hz, characteristicLayer, hr, hr.trans hd, true_and]
  apply exists_congr
  intro N
  have he (s t : ℕ) (hst : s = t) :
      (∃ (M : FilteredNilmanifold N (r * s))
          (basis : AdaptedIntegralBasis M r) (g : ℝ → N.G) (F : M.Quotient → ℂ),
        (∀ i, M.layer i = (⊤ : Subgroup N.G).lowerCentralSeries ((i ⌈/⌉ s) - 1)) ∧
        basis.structureConstantsHeightAtMost Q ∧
        M.IsAdapted g ∧ basis.LipschitzObservable F ∧ basis.lipschitzNorm F ≤ Q ∧
        (∀ x, ‖F x‖ ≤ 1) ∧
        ∀ n : ℤ, f n = F (QuotientGroup.mk (g (n : ℝ)) : M.Quotient)) =
      (∃ (M : FilteredNilmanifold N (r * t))
          (basis : AdaptedIntegralBasis M r) (g : ℝ → N.G) (F : M.Quotient → ℂ),
        (∀ i, M.layer i = (⊤ : Subgroup N.G).lowerCentralSeries ((i ⌈/⌉ t) - 1)) ∧
        basis.structureConstantsHeightAtMost Q ∧
        M.IsAdapted g ∧ basis.LipschitzObservable F ∧ basis.lipschitzNorm F ≤ Q ∧
        (∀ x, ‖F x‖ ≤ 1) ∧
        ∀ n : ℤ, f n = F (QuotientGroup.mk (g (n : ℝ)) : M.Quotient)) := by subst t; rfl
  exact (he _ _ hs.symm).to_iff

private theorem rebase_atom {D k d r : ℕ} (hd : d ≤ D) (hr : r ≤ d)
    {Q : ℝ} {I : ShortInterval} {A : IntegerSequence} :
    IsTerminalAtom.{u,v} D k r Q I A ↔
      IsTerminalAtom.{u,v} d (filtrationStretch D k d) r Q I A := by
  unfold IsTerminalAtom
  simp only [rebase_nilsequence hd hr]

private theorem rebase_list {D k d m : ℕ} (hd : d ≤ D)
    {Y h Q lo hi loLen hiLen l : ℝ} {W : ℕ → ℝ} {ρ : ArithmeticSequence}
    {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
    (hlist : IsBiasedList.{u,v} D k Y h Q lo hi loLen hiLen l W ρ I A)
    (hr : ∀ i, ∃ r ≤ d, IsTerminalAtom.{u,v} D k r Q (I i) (A i)) :
    IsBiasedList.{u,v} d (filtrationStretch D k d) Y h Q lo hi loLen hiLen l W ρ I A := by
  obtain ⟨hh,hY,hQ,hlo,hhi,hLo,hll,hlu,hcard,hdisj,hdata⟩ := hlist
  refine ⟨hh,hY,hQ,hlo,hhi,hLo,hll,hlu,hcard,hdisj,fun i => ?_⟩
  obtain ⟨r, hrd, hatom⟩ := hr i
  obtain ⟨hl,hu,hlen,_,hbias⟩ := hdata i
  exact ⟨hl,hu,hlen,⟨r,(rebase_atom hd hrd).1 hatom⟩,hbias⟩

private def modelDimension {D k : ℕ}
    (T : SpTestsSpec.TestModel.{u,v} D k) : ℕ :=
  match T with
  | .point => 0
  | .positive r _ => r

private theorem rebase_model {D k d : ℕ} (hd : d ≤ D)
    (T : SpTestsSpec.TestModel.{u,v} d (filtrationStretch D k d))
    (hr : modelDimension T ≤ d) :
    ∃ U : SpTestsSpec.TestModel.{u,v} D k, modelDimension U = modelDimension T ∧
      ∀ Q f, SpTestsSpec.Realizes Q T f → SpTestsSpec.Realizes Q U f := by
  cases T with
  | point => exact ⟨.point,rfl,fun _ _ h => h⟩
  | positive r M =>
    change r ≤ d at hr
    have hmul : filtrationStretch D k d * d.factorial = k * D.factorial :=
      Nat.div_mul_cancel ((Nat.factorial_dvd_factorial hd).trans (dvd_mul_left ..))
    have hs : filtrationStretch d (filtrationStretch D k d) r = filtrationStretch D k r := by
      change (filtrationStretch D k d * d.factorial) / r.factorial =
        (k * D.factorial) / r.factorial
      rw [hmul]
    have htransport (s t : ℕ) (he : s = t)
        (A : FiniteModelsSpec.Model.{u,v} (r * s) r) :
        ∃ B : FiniteModelsSpec.Model.{u,v} (r * t) r, ∀ Q f,
          (0 < r ∧ r ≤ d ∧
            (∀ i, A.space.layer i = (⊤ : Subgroup A.group.G).lowerCentralSeries ((i ⌈/⌉ s) - 1)) ∧
            A.basis.structureConstantsHeightAtMost Q ∧
            ∃ (p : A.space.AdaptedPolynomial) (F : A.space.Quotient → ℂ),
              FiniteModelsSpec.Observable A Q F ∧ f = AtomSpec.nilsequence F p) →
          (0 < r ∧ r ≤ D ∧
            (∀ i, B.space.layer i = (⊤ : Subgroup B.group.G).lowerCentralSeries ((i ⌈/⌉ t) - 1)) ∧
            B.basis.structureConstantsHeightAtMost Q ∧
            ∃ (p : B.space.AdaptedPolynomial) (F : B.space.Quotient → ℂ),
              FiniteModelsSpec.Observable B Q F ∧ f = AtomSpec.nilsequence F p) := by
      subst t
      exact ⟨A,fun Q f h => ⟨h.1, h.2.1.trans hd, h.2.2⟩⟩
    obtain ⟨B, hB⟩ := htransport _ _ hs M
    exact ⟨.positive r B, rfl, hB⟩

private theorem commonBiasedSublist_bounded
    (hcommon : SpTestsSpec.commonBiasedSublistStatement.{u,v})
    {D k d : ℕ} (hd : d ≤ D) :
    ∃ C : ℕ, ∀ (Y h Q lo hi loLen hiLen l : ℝ) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
      (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence),
      2 ≤ Q → IsBiasedList.{u,v} D k Y h Q lo hi loLen hiLen l W ρ I A →
      (∀ i, ∃ r ≤ d, IsTerminalAtom.{u,v} D k r Q (I i) (A i)) →
      ∃ (J : Finset (Fin m)) (T : SpTestsSpec.TestModel.{u,v} D k) (q : ℕ),
        modelDimension T ≤ d ∧
        (Y / h) / (Q * (2 * Q) ^ C) ≤ (J.card : ℝ) ∧ 0 < q ∧ (q : ℝ) ≤ Q ∧
        ∀ i ∈ J, HasTerminalBias Q (I i) W ρ (A i) ∧
          ∃ (b : ℝ → ℂ) (v f : IntegerSequence),
            IsSmoothMask Q b ∧ OneBoundedOnIntegers v ∧ Function.Periodic v (q : ℤ) ∧
            SpTestsSpec.Realizes Q T f ∧ ∀ n ∈ (I i).integers, A i n = terminalAtomValue (I i) b v f n := by
  obtain ⟨C,hC⟩ := hcommon d (filtrationStretch D k d)
  refine ⟨C,?_⟩
  intro Y h Q lo hi loLen hiLen l W ρ m I A hQ hlist hr
  obtain ⟨J,T,q,hJ,hq,hqQ,hdata⟩ :=
    hC Y h Q lo hi loLen hiLen l W ρ m I A hQ (rebase_list hd hlist hr)
  have hT : modelDimension T ≤ d := by
    cases T with
    | point => exact Nat.zero_le _
    | positive r A =>
      have hpos : 0 < (J.card : ℝ) := (div_pos (div_pos hlist.2.1 hlist.1)
        (by positivity : 0 < Q * (2 * Q) ^ C)).trans_le hJ
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
      obtain ⟨_,b,v,f,_,_,_,hreal,_⟩ := hdata i hi
      exact hreal.2.1
  obtain ⟨U,hU,hchange⟩ := rebase_model hd T hT
  refine ⟨J,U,q,hU.trans_le hT,hJ,hq,hqQ,fun i hi => ?_⟩
  obtain ⟨hBias,b,v,f,hb,hv,hp,hf,hEq⟩ := hdata i hi
  exact ⟨hBias,b,v,f,hb,hv,hp,hchange Q f hf,hEq⟩

private theorem terminalNilsequence_dimension {D k r : ℕ} {Q : ℝ} {f : IntegerSequence}
    (h : IsTerminalNilsequence.{u,v} D k r Q f) : r ≤ D := by
  by_cases hr : r = 0
  · simp [hr]
  · exact (show r ≤ D ∧ _ by simpa only [IsTerminalNilsequence, if_neg hr] using h).1

private theorem terminalAtom_dimension {D k r : ℕ} {Q : ℝ} {I : ShortInterval}
    {A : IntegerSequence} (h : IsTerminalAtom.{u,v} D k r Q I A) : r ≤ D := by
  obtain ⟨_,b,v,f,_,_, hf,_⟩ := h
  exact terminalNilsequence_dimension hf

private def RankedBiasedList (D k d : ℕ) (Y h Q lo hi loLen hiLen l : ℝ)
    (W : ℕ → ℝ) (ρ : ArithmeticSequence) {m : ℕ}
    (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence) : Prop :=
  IsBiasedList.{u,v} D k Y h Q lo hi loLen hiLen l W ρ I A ∧
  ∀ i, ∃ r ≤ d, IsTerminalAtom.{u,v} D k r Q (I i) (A i)

private def CentredList (D k d : ℕ) (Y h Q lo hi loLen hiLen l : ℝ)
    (W : ℕ → ℝ) (ρ : ArithmeticSequence) : Prop :=
  ∃ (G : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold G (d * filtrationStretch D k d))
    (basis : AdaptedIntegralBasis M d) (m : ℕ) (V : Fin m → WindowTest M)
    (Z : G.Algebra) (freq : Fin m → ℤ) (q : ℕ),
    IsBiasedList.{u,v} D k Y h Q lo hi loLen hiLen l W ρ (fun i => (V i).window) (fun i => (V i).test) ∧
    (∀ j, M.layer j = characteristicLayer G D k d j) ∧
    (∀ U : G.Algebra, (∀ W : G.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) ∧
    basis.structureConstantsHeightAtMost Q ∧
    (∀ i, M.IsAdapted (V i).g ∧ basis.LipschitzObservable (V i).observable ∧
      basis.lipschitzNorm (V i).observable ≤ Q ∧ (∀ x, ‖(V i).observable x‖ ≤ 1) ∧
      IsSmoothMask Q (V i).smoothMask ∧ OneBoundedOnIntegers (V i).periodicMask ∧
      Function.Periodic (V i).periodicMask (q : ℤ) ∧
      HasCentralFrequency M Z (freq i) (V i).observable ∧
      freq i ≠ 0 ∧ |(freq i : ℝ)| ≤ Q) ∧
    0 < q ∧ (q : ℝ) ≤ Q

private theorem sublist_count {P Q H : ℝ} {m n : ℕ}
    (hP : 0 ≤ P) (hQ : 0 < Q) (hH : 0 < H) (hm : P / Q ≤ (m : ℝ))
    (hn : (m : ℝ) / H ≤ (n : ℝ)) : P / (Q * H) ≤ (n : ℝ) := by
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hm hH.le).trans hn

private theorem terminalAtom_from_realizes {D k : ℕ} {Q R : ℝ}
    (T : SpTestsSpec.TestModel.{u,v} D k) {I : ShortInterval} {A : IntegerSequence}
    {b : ℝ → ℂ} {v f : IntegerSequence} {q : ℕ}
    (hI : 0 < I.length) (hQR : Q ≤ R) (hb : IsSmoothMask Q b)
    (hv : OneBoundedOnIntegers v) (hq : 0 < q) (hqQ : (q : ℝ) ≤ Q)
    (hper : Function.Periodic v (q : ℤ))
    (hf : SpTestsSpec.Realizes Q T f)
    (hA : ∀ n ∈ I.integers, A n = terminalAtomValue I b v f n) :
    IsTerminalAtom.{u,v} D k (modelDimension T) R I A :=
  ⟨hI,b,v,f,smoothMask_mono hb hQR,⟨hv,q,hq,hqQ.trans hQR,hper⟩,
    (by cases T <;> exact realizes_nilsequence _ hf hQR),hA⟩

private theorem centre_cases
    (hcentral : SpCentralSpec.centralReductionStatement.{u,v})
    {D k d : ℕ} (hk : 0 < k) (hd : 0 < d) (hdD : d ≤ D) :
    ∃ C : ℕ, ∀ {m : ℕ} {Y h Q lo hi loLen hiLen l : ℝ}
      {W : ℕ → ℝ} {ρ : ArithmeticSequence}
      (A : FiniteModelsSpec.Model.{u,v} (d * filtrationStretch D k d) d)
      (I : Fin m → ShortInterval) (test : Fin m → IntegerSequence) (q : ℕ),
      IsBiasedList.{u,v} D k Y h Q lo hi loLen hiLen l W ρ I test →
      (∀ n, 0 ≤ W n) → OneBounded ρ → 2 ≤ Q → 0 < q → (q : ℝ) ≤ Q →
      (∀ i, ∃ b v f, IsSmoothMask Q b ∧ OneBoundedOnIntegers v ∧
        Function.Periodic v (q : ℤ) ∧ SpTestsSpec.Realizes Q (.positive d A) f ∧
        ∀ n ∈ (I i).integers, test i n = terminalAtomValue (I i) b v f n) →
      ∀ R : ℝ, Q * (2 * Q) ^ C ≤ R →
      (∃ (m' : ℕ) (I' : Fin m' → ShortInterval) (A' : Fin m' → IntegerSequence),
        RankedBiasedList.{u,v} D k (d - 1) Y h R lo hi loLen hiLen l W ρ I' A') ∨
      CentredList.{u,v} D k d Y h R lo hi loLen hiLen l W ρ := by
  classical
  obtain ⟨C,hC⟩ := hcentral D k d
  refine ⟨C,?_⟩
  intro m Y h Q lo hi loLen hiLen l W ρ A I test q hlist hW hρ hQ hq hqQ hdata R hR
  have hQp : 0 < Q := by linarith
  let H := (2 * Q) ^ C
  have hH : 1 ≤ H := one_le_pow₀ (by linarith)
  have hQR : Q ≤ R := (by nlinarith : Q ≤ Q * H).trans hR
  have hHR : H ≤ R := (by nlinarith : H ≤ Q * H).trans hR
  have hRp : 0 < R := hQp.trans_le hQR
  have hm : 0 < m := by
    have he := (div_pos (div_pos hlist.2.1 hlist.1) hQp).trans_le hlist.2.2.2.2.2.2.2.2.1
    exact_mod_cast he
  let i₀ : Fin m := ⟨0,hm⟩
  choose b v f hb hv hper hf heval using hdata
  have hfil := (hf i₀).2.2.1
  have hB := (hf i₀).2.2.2.1
  choose p F hF hfEq using fun i => (hf i).2.2.2.2
  have hlen : 0 < l := (mul_pos (hlist.2.2.2.2.2.1) hlist.1).trans_le hlist.2.2.2.2.2.2.1
  have htests (i : Fin m) :
      0 < (I i).length ∧ IsSmoothMask Q (b i) ∧ OneBoundedOnIntegers (v i) ∧
      Function.Periodic (v i) (q : ℤ) ∧ FiniteModelsSpec.Observable A Q (F i) ∧
      HasTerminalBias Q (I i) W ρ (SpCentralSpec.replaceObservable (I i) (b i) (v i) (p i) (F i)) := by
    have hI := hlist.2.2.2.2.2.2.2.2.2.2 i
    refine ⟨hI.2.2.1.symm ▸ hlen,hb i,hv i,hper i,hF i,?_⟩
    apply (terminalBias_congr (fun n hn => ?_)).mp hI.2.2.2.2
    rw [heval i n hn, hfEq i]
    rfl
  obtain ⟨J,hJ,hcases⟩ :=
    hC Q m q A I W ρ b v p F hk hd hdD hQ hm hq hqQ hW hρ hfil hB htests
  let e : Fin J.card ≃ J := (finCongr (Fintype.card_coe J).symm).trans (Fintype.equivFin J).symm
  let inj : Fin J.card ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hcount : (Y / h) / R ≤ (J.card : ℝ) :=
    (div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hlist.1.le) (mul_pos hQp (by linarith))
      hR).trans (sublist_count (div_nonneg hlist.2.1.le hlist.1.le) hQp (by linarith)
        hlist.2.2.2.2.2.2.2.2.1 hJ)
  rcases hcases with ⟨T,hT,_,_,_,_,hchoose⟩ | ⟨basis,hperBasis,hchoose⟩
  · left
    have hchoose' i := hchoose (e i) (e i).property
    choose f' η F' _ _ _ _ _ hf' hBias using hchoose'
    let A' (i : Fin J.card) := terminalAtomValue (I (inj i)) (b (inj i)) (v (inj i)) (f' i)
    have hAtom (i : Fin J.card) : IsTerminalAtom.{u,v} D k (modelDimension T) R (I (inj i)) (A' i) :=
      ⟨(hlist.2.2.2.2.2.2.2.2.2.2 (inj i)).2.2.1.symm ▸ hlen,
        b (inj i),v (inj i),f' i,smoothMask_mono (hb (inj i)) hQR,
        ⟨hv (inj i),q,hq,hqQ.trans hQR,hper (inj i)⟩,
        (by cases T <;> exact realizes_nilsequence _ (hf' i) hHR),fun _ _ => rfl⟩
    refine ⟨J.card,I ∘ inj,A',reindexBiasedList hlist inj A' hRp hcount
      (fun i => ⟨⟨_, hAtom i⟩, terminalBias_mono (by linarith) hHR (hBias i)⟩),?_⟩
    intro i
    refine ⟨modelDimension T, ?_, hAtom i⟩
    cases T with
    | point => exact Nat.zero_le _
    | positive r _ => exact Nat.le_sub_one_of_lt hT
  · right
    have hchoose' i := hchoose (e i) (e i).property
    choose η F' hnz hfreq hfh hObs hBias using hchoose'
    have hfreq' i := oneDimensionalCenter basis hperBasis (hnz i) (hfreq i) (hfh i)
    choose freq hfreq₁ hfreq₂ hfreq₃ using fun i => (hfreq' i).2
    let V (i : Fin J.card) : WindowTest A.space :=
      ⟨I (inj i),FilteredNilmanifold.AdaptedPolynomial.eval A.space (p (inj i)),
        F' i,b (inj i),v (inj i)⟩
    have hObs' (i : Fin J.card) : FiniteModelsSpec.Observable A R (F' i) :=
      ⟨(hObs i).1,(hObs i).2.1,(hObs i).2.2.trans hHR⟩
    have hAtom (i : Fin J.card) :
        IsTerminalAtom.{u,v} D k d R (I (inj i)) (V i).test := by
      refine terminalAtom_from_realizes (.positive d A)
        ((hlist.2.2.2.2.2.2.2.2.2.2 (inj i)).2.2.1.symm ▸ hlen)
        (le_rfl : R ≤ R) (smoothMask_mono (hb (inj i)) hQR) (hv (inj i)) hq
        (hqQ.trans hQR) (hper (inj i)) ?_ (fun _ _ => rfl)
      exact ⟨hd,hdD,hfil,basisHeight_mono _ hB hQR,p (inj i),F' i,hObs' i,rfl⟩
    refine ⟨A.group,A.space,A.basis,J.card,V,(basis 0 : A.group.Algebra),freq,q,
      reindexBiasedList hlist inj (fun i => (V i).test) hRp hcount
        (fun i => ⟨⟨d,hAtom i⟩,terminalBias_mono (by linarith) hHR (hBias i)⟩),
      hfil,(hfreq' ⟨0,?_⟩).1,basisHeight_mono _ hB hQR,?_,hq,hqQ.trans hQR⟩
    · exact_mod_cast (div_pos (div_pos hlist.2.1 hlist.1) hRp).trans_le hcount
    · intro i
      exact ⟨⟨p (inj i),rfl⟩,(hObs i).2.1,(hObs' i).2.2,(hObs i).1,
        smoothMask_mono (hb (inj i)) hQR,hv (inj i),hper (inj i),
        hfreq₃ i,hfreq₁ i,(hfreq₂ i).trans hHR⟩

private theorem obstruction_cases
    (hobstr : ObstrSpec.listReductionStatement.{u,v})
    {D k d : ℕ} (hk : 0 < k) (hd : 0 < d) (hdD : d ≤ D) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {Y h Q R Qgraph lo hi loLen hiLen l : ℝ} {W : ℕ → ℝ} {ρ : ArithmeticSequence},
      CentredList.{u,v} D k d Y h Q lo hi loLen hiLen l W ρ →
      2 ≤ Q → Q ≤ R → Q ≤ Qgraph → 2 * Q ≤ loLen * Qgraph →
      OneBounded ρ → (∀ n, 0 ≤ W n) →
      GridDSpec.gridConstant (d * filtrationStretch D k d) * R ≤ l →
      (∃ (m' : ℕ) (I' : Fin m' → ShortInterval) (A' : Fin m' → IntegerSequence),
        RankedBiasedList.{u,v} D k (d - 1) Y h ((2 * R) ^ C) lo hi loLen hiLen l W ρ I' A') ∨
      ∃ (G : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold G (d * filtrationStretch D k d))
        (basis : AdaptedIntegralBasis M d) (m : ℕ) (V : Fin m → WindowTest M)
        (Z : G.Algebra) (freq : Fin m → ℤ) (q : ℕ),
        (∀ j, M.layer j = characteristicLayer G D k d j) ∧
        IsEnlargedBiasedList basis lo hi Y l Qgraph W ρ V ∧
        (∀ U : G.Algebra, (∀ W : G.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) ∧
        (∀ i, HasCentralFrequency M Z (freq i) (V i).observable ∧
          freq i ≠ 0 ∧ |(freq i : ℝ)| ≤ Qgraph) ∧
        0 < q ∧ (q : ℝ) ≤ Qgraph ∧
        (∀ i, Function.Periodic (V i).periodicMask (q : ℤ)) ∧
        ∀ i, ¬ GridDSpec.UnitGridObstruction M basis.basis (V i).g (V i).window R := by
  obtain ⟨C,hC,hstep⟩ := hobstr D k d hk hd hdD
  refine ⟨C,hC,?_⟩
  intro Y h Q R Qgraph lo hi loLen hiLen l W ρ hcentre hQ hR hQR hQRlen hρ hW hgrid
  obtain ⟨G,M,basis,m,V,Z,freq,q,hlist,hfil,hZ,hB,hdata,hq,hqQ⟩ := hcentre
  have htests (i : Fin m) :=
    let ⟨hg,hF,hFQ,hF₁,hb,hv,hp,_,_,_⟩ := hdata i
    And.intro hg (And.intro hF (And.intro hFQ (And.intro hF₁
      (And.intro hb (And.intro (show IsPeriodicMask Q (V i).periodicMask from ⟨hv,q,hq,hqQ,hp⟩)
        (show ∀ n ∈ (V i).window.integers, (V i).test n = _ from fun _ _ => rfl))))))
  rcases hstep Y h Q R R lo hi loLen hiLen l W ρ m (fun i => (V i).window)
      (fun i => (V i).test) hQ hR (by linarith) le_rfl hρ hW hlist hgrid
      G M basis (fun i => (V i).g) (fun i => (V i).observable) (fun i => (V i).smoothMask)
      (fun i => (V i).periodicMask) hfil hB htests with ⟨J,hJ,hunob⟩ | ⟨m',e,A',_,_,hA',hr⟩
  · right
    let e : Fin J.card ≃ J := (finCongr (Fintype.card_coe J).symm).trans (Fintype.equivFin J).symm
    let j (i : Fin J.card) : Fin m := e i
    let V' := V ∘ j
    obtain ⟨hh,hY,_,_,_,hlo,hll,_,hcnt,hdisj,hAll⟩ := hlist
    have hl : 0 < l := (mul_pos hlo hh).trans_le hll
    have hc : (m : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hJ
    have hbound : N Y l / Qgraph ≤ (J.card : ℝ) := by
      have hpQ : 0 < Q := by linarith
      have hpG : 0 < Qgraph := hpQ.trans_le hQR
      have hdiv : (Y / h) / Q ≤ 2 * (J.card : ℝ) := hcnt.trans hc
      have hmul : 2 * (h * Q) ≤ l * Qgraph := calc
        _ = h * (2 * Q) := by ring
        _ ≤ h * (loLen * Qgraph) := mul_le_mul_of_nonneg_left hQRlen hh.le
        _ = (loLen * h) * Qgraph := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hll hpG.le
      calc
        _ = Y / (l * Qgraph) := div_div ..
        _ ≤ Y / (2 * (h * Q)) :=
          div_le_div_of_nonneg_left hY.le (by positivity) hmul
        _ = ((Y / h) / Q) / 2 := by rw [div_div, div_div]; ring_nf
        _ ≤ _ := (div_le_iff₀ (by norm_num)).2 (by linarith)
    refine ⟨G,M,basis,J.card,V',Z,freq ∘ j,q,hfil,
      ⟨hl,hY,hbound,basisHeight_mono _ hB hQR,?_ ,?_⟩,hZ,?_,hq,hqQ.trans hQR,
      fun i => (hdata (j i)).2.2.2.2.2.2.1,fun i => hunob (e i) (e i).property⟩
    · intro i i' hne
      exact hdisj (fun he => hne (e.injective (Subtype.ext he)))
    · intro i
      obtain ⟨hL,hU,hLen,_,hBias⟩ := hAll (j i)
      obtain ⟨hg,hF,hFQ,hF₁,hb,hv,hp,_,_,_⟩ := hdata (j i)
      exact ⟨hL,hU,hLen,hg,hF,hFQ.trans hQR,hF₁,smoothMask_mono hb hQR,
        ⟨hv,q,hq,hqQ.trans hQR,hp⟩,terminalBias_mono (by linarith) hQR hBias⟩
    · intro i
      obtain ⟨_,_,_,_,_,_,_,hfreq,hnz,hfQ⟩ := hdata (j i)
      exact ⟨hfreq,hnz,hfQ.trans hQR⟩
  · exact Or.inl ⟨m',_,A',hA',fun i => ⟨d - 1,le_rfl,hr i⟩⟩

private theorem lift_common_choice
    {D k m : ℕ} {Y h Q R lo hi loLen hiLen l : ℝ}
    {W : ℕ → ℝ} {ρ : ArithmeticSequence} {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
    (hlist : IsBiasedList.{u,v} D k Y h Q lo hi loLen hiLen l W ρ I A)
    (J : Finset (Fin m)) (T : SpTestsSpec.TestModel.{u,v} D k) (q : ℕ)
    (hQR : Q ≤ R) (hcount : (Y / h) / R ≤ (J.card : ℝ))
    (hq : 0 < q) (hqQ : (q : ℝ) ≤ Q)
    (hJ : ∀ i ∈ J, HasTerminalBias Q (I i) W ρ (A i) ∧
      ∃ (b : ℝ → ℂ) (v f : IntegerSequence),
        IsSmoothMask Q b ∧ OneBoundedOnIntegers v ∧ Function.Periodic v (q : ℤ) ∧
        SpTestsSpec.Realizes Q T f ∧ ∀ n ∈ (I i).integers, A i n = terminalAtomValue (I i) b v f n) :
    ∃ (m' : ℕ) (I' : Fin m' → ShortInterval) (A' : Fin m' → IntegerSequence),
      RankedBiasedList.{u,v} D k (modelDimension T) Y h R lo hi loLen hiLen l W ρ I' A' ∧
      ∀ i, ∃ b v f, IsSmoothMask R b ∧ OneBoundedOnIntegers v ∧ Function.Periodic v (q : ℤ) ∧
        SpTestsSpec.Realizes Q T f ∧ ∀ n ∈ (I' i).integers, A' i n = terminalAtomValue (I' i) b v f n := by
  classical
  let e : Fin J.card ≃ J := (finCongr (Fintype.card_coe J).symm).trans (Fintype.equivFin J).symm
  let e' : Fin J.card ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hd (i : Fin J.card) := hJ (e i) (e i).property
  have hp := hlist.2.2.1
  have hl : 0 < l := (mul_pos hlist.2.2.2.2.2.1 hlist.1).trans_le hlist.2.2.2.2.2.2.1
  have hAtom (i : Fin J.card) : IsTerminalAtom.{u,v} D k (modelDimension T) R (I (e' i)) (A (e' i)) := by
    obtain ⟨_, b,v,f,hb,hv,hper,hf,hEq⟩ := hd i
    exact terminalAtom_from_realizes T ((hlist.2.2.2.2.2.2.2.2.2.2 (e' i)).2.2.1.symm ▸ hl)
      hQR hb hv hq hqQ hper hf hEq
  refine ⟨J.card,I ∘ e',A ∘ e',
    ⟨reindexBiasedList hlist e' _ (hp.trans_le hQR) hcount
      (fun i => ⟨⟨_,hAtom i⟩,terminalBias_mono hp hQR (hd i).1⟩),
      fun i => ⟨_,le_rfl,hAtom i⟩⟩,fun i => ?_⟩
  obtain ⟨b,v,f,hb,hv,hper,hf,hEq⟩ := (hd i).2
  exact ⟨b,v,f,smoothMask_mono hb hQR,hv,hper,hf,hEq⟩

private theorem realizes_mono {D k : ℕ} (T : SpTestsSpec.TestModel.{u,v} D k)
    {Q R : ℝ} {f : IntegerSequence} (hle : Q ≤ R) (hf : SpTestsSpec.Realizes Q T f) :
    SpTestsSpec.Realizes R T f := by
  cases T with
  | point =>
    obtain ⟨z,hz,hzQ,hEq⟩ := hf
    exact ⟨z,hz,hzQ.trans hle,hEq⟩
  | positive r A =>
    obtain ⟨hr,hD,hfil,hB,p,F,hF,hEq⟩ := hf
    exact ⟨hr,hD,hfil,basisHeight_mono _ hB hle,p,F,
      ⟨hF.1,hF.2.1,hF.2.2.trans hle⟩,hEq⟩

private theorem rankedList_relaxRank {D k r r' m : ℕ} {Y h Q lo hi loLen hiLen l : ℝ}
    {W : ℕ → ℝ} {ρ : ArithmeticSequence} {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
    (hr : r ≤ r') (hRank : RankedBiasedList.{u,v} D k r Y h Q lo hi loLen hiLen l W ρ I A) :
    RankedBiasedList.{u,v} D k r' Y h Q lo hi loLen hiLen l W ρ I A :=
  ⟨hRank.1,fun i => let ⟨d,hd,hA⟩ := hRank.2 i; ⟨d,hd.trans hr,hA⟩⟩

set_option maxHeartbeats 2000000 in
theorem commonSpectrum_conditional
    (hdescent : DescentSpec.descentStatement.{0,u,v,0,0}) :
    commonSpectrumStatement.{u,v} := by
  classical
  intro D k δ hpar hδ
  let kMax := D * (k * D.factorial)
  have hMax : StructuralParametersAdmissible D kMax δ :=
    ⟨hpar.1, Nat.succ_le_of_lt (Nat.mul_pos hpar.1 (Nat.mul_pos hpar.2.1 (Nat.factorial_pos _))), hpar.2.2⟩
  have hstep (d : Fin D) :=
    let hd : 0 < d.val + 1 := Nat.succ_pos _
    let hD : d.val + 1 ≤ D := d.isLt
    let hs := (SpTests.fullLayers D k (d.val + 1) hpar.2.1 hd hD).1
    positiveDimensionUnobstructed hdescent hMax hδ hpar.2.1 hd hD
      (Nat.mul_pos hd (lt_of_lt_of_le hpar.2.1 hs))
      (Nat.mul_le_mul hD (Nat.div_le_self _ _))
  choose bg CP CV hbg hCP hCV hrun using hstep
  let bgMax := max 2 (Finset.univ.sup fun d => Nat.ceil (bg d))
  let cp := max 3 (Finset.univ.sup CP)
  let cv := max 2 (Finset.univ.sup CV)
  have hbg' (d : Fin D) : bg d ≤ (bgMax : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Finset.le_sup (f := fun d => Nat.ceil (bg d)) (Finset.mem_univ d)).trans (le_max_right ..)))
  have hcp (d : Fin D) : CP d ≤ cp := (Finset.le_sup (f := CP) (Finset.mem_univ d)).trans (le_max_right ..)
  have hcv (d : Fin D) : CV d ≤ cv := (Finset.le_sup (f := CV) (Finset.mem_univ d)).trans (le_max_right ..)
  refine ⟨bgMax,cp,cv,by exact_mod_cast le_max_left 2 _,by exact (by decide : 2 ≤ 3).trans (le_max_left ..),
    le_max_left ..,?_⟩
  intro C hC r hr G M basis F hF X Y h P ν a b B s second hgb hw hsc ρ α hρ
    proportional loIn hiIn c hloIn hhiIn hc W hcorr
  obtain ⟨Finitial,hFinit,lo,hi,loLen,hiLen,hSelected⟩ :=
    Loc8.biasedLists.{u,v,0} atTop D k r hpar.1 hpar.2.1 hr G M basis F hF
      X Y h P ν a b B s second hw hsc ρ (hρ.mono fun _ hi => hi.1)
      proportional loIn hiIn c hloIn hhiIn hc hcorr
  obtain ⟨i₀,hi₀⟩ := hSelected.exists
  obtain ⟨l₀,m₀,I₀,A₀,hlist₀⟩ := hi₀
  obtain ⟨hh₀,_,_,hlo,hhi,hLo,hll₀,hlu₀,_,_,_⟩ := hlist₀
  have hLoHi : loLen ≤ hiLen :=
    le_of_mul_le_mul_right (hll₀.trans hlu₀) hh₀
  have hL := (Real.tendsto_log_atTop.comp hsc.1).eventually_ge_atTop 2
  have ht := (tendsto_tStar.comp hsc.1).eventually_ge_atTop 1
  have hWT : ∀ᶠ i in atTop, ∀ n, 0 ≤ W i n :=
    hw.2.2.2.2.2.2.1.mono (fun i hi => terminalWeight_nonnegative hi.2.2)
  have hexp (F : ℝ) : ∀ᶠ i in atTop, spectralEnvelope F (X i) ≤ L (X i) :=
    hsc.1.eventually (by
      simpa only [Real.rpow_one] using envelope_subpower F 1 (by norm_num))
  have hSc : ∀ᶠ i in atTop, ∀ l, loLen * h i ≤ l → l ≤ hiLen * h i → 1 ≤ N (Y i) l := by
    have hB : 1 < B := hw.2.2.1.trans hw.2.2.2.1
    obtain ⟨_,_,hscale⟩ := selectedScale Budget.logarithmicBudget hB hsc hLo hLoHi
    exact hscale.mono (fun i hi l h₁ h₂ => (hi l h₁ h₂).2.1)
  have hY₁ (i : ℕ) (hsc : ∀ l, loLen * h i ≤ l → l ≤ hiLen * h i → 1 ≤ N (Y i) l)
      {l : ℝ} {Q : ℝ} {m : ℕ} {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
      (hl : IsBiasedList.{u,v} D k (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) I A)
      (h₁ : 1 ≤ l) : 1 ≤ Y i :=
    h₁.trans ((one_le_div₀ (zero_lt_one.trans_le h₁)).mp
      (hsc l hl.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.1))
  have main : ∀ d ≤ D, ∀ F₀ : ℝ, 0 < F₀ →
      ∃ E : ℝ, F₀ ≤ E ∧
      ∀ᶠ i in atTop, ∀ (Q l : ℝ) (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence),
        2 ≤ Q → Q ≤ spectralEnvelope F₀ (X i) →
        RankedBiasedList.{u,v} D k d (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) I A →
        HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope E (X i)) lo hi loLen hiLen 1
          C cv (W i) (ρ i) := by
    intro d
    induction d with
    | zero =>
      intro hd F₀ hF₀
      obtain ⟨Cc,hcommon⟩ := commonBiasedSublist_bounded SpTests.commonBiasedSublist hd
      have hLoss := hsc.1.eventually (SpTests.spectralLoss Cc F₀ hF₀)
      refine ⟨F₀ + 1,by linarith,?_⟩
      filter_upwards [hL, hLoss, hexp (F₀ + 1)] with i hLi hLoss hsmall
      intro Q l m I A hQ hQE hr
      obtain ⟨J,T,q,hT,hcnt,hq,hqQ,hdata⟩ :=
        hcommon (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) m I A hQ hr.1 hr.2
      have hQp : 0 < Q := by linarith
      have hE : Q * (2 * Q) ^ Cc ≤ spectralEnvelope (F₀ + 1) (X i) :=
        (mul_le_mul hQE (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)
          (Real.exp_pos _).le).trans hLoss.2
      have hcnt' := (div_le_div_of_nonneg_left (div_nonneg hr.1.2.1.le hr.1.1.le)
        (by positivity : 0 < Q * (2 * Q) ^ Cc) hE).trans hcnt
      cases T with
      | point =>
        exact pointSpectrum D k J I A hr.1 hcnt' hLi
          ((Nat.cast_le.mpr (le_max_left 3 _)).trans hC)
          ((le_mul_of_one_le_right hQp.le (one_le_pow₀ (by linarith))).trans hE)
          hsmall hq hqQ (fun j hj => (hdata j hj).2)
      | positive r A' =>
        have hr₀ : r = 0 := Nat.eq_zero_of_le_zero hT
        have hJpos := (div_pos (div_pos hr.1.2.1 hr.1.1) (by positivity)).trans_le hcnt
        obtain ⟨j,hj⟩ := Finset.card_pos.mp (by exact_mod_cast hJpos)
        obtain ⟨_,_,_,_,_,_,_,hf,_⟩ := hdata j hj
        exact (Nat.ne_of_gt hf.1 hr₀).elim
    | succ d ih =>
      intro hd F₀ hF₀
      have hdpos : 0 < d + 1 := Nat.succ_pos _
      let dj : Fin D := ⟨d,hd⟩
      let F₁ := F₀ + 1
      let F₂ := F₁ + 1
      let F₃ := F₂ + 1
      have hF₁ : 0 < F₁ := by dsimp [F₁]; linarith
      have hF₂ : 0 < F₂ := by dsimp [F₂]; linarith
      have hF₃ : 0 < F₃ := by dsimp [F₃]; linarith
      obtain ⟨Cc,hcommon⟩ := commonBiasedSublist_bounded SpTests.commonBiasedSublist hd
      obtain ⟨Cz,hcentre⟩ := centre_cases SpCentral.centralReduction hpar.2.1 hdpos hd
      obtain ⟨Co,hCo,hobstr⟩ := obstruction_cases Obstr.listReduction hpar.2.1 hdpos hd
      obtain ⟨R,E₁,hR,hRF,hE₁,hpos⟩ :=
        hrun dj X Y h P ν ρ α a b B s second lo hi loLen hiLen F₃ hlo hhi
          hLo hLoHi hF₃ (by linarith [hbg' dj]) hsc hw hρ C ((Nat.cast_le.mpr (hcp dj)).trans hC)
      obtain ⟨E₂,hE₂,hchild⟩ := ih (Nat.le_of_succ_le hd) (R + 1) (by linarith)
      let E := max E₁ E₂
      have hFE : F₀ ≤ E := by
        have := hE₁.trans (le_max_left E₁ E₂)
        dsimp [F₃,F₂,F₁] at this
        linarith
      let K := max 1 (2 / loLen)
      have hK := hsc.1.eventually
        (envelope_absorb F₂ K hF₂ (le_max_left _ _) SpTests.spectralLoss)
      have hRf := hsc.1.eventually (SpTests.spectralLoss Co R hR)
      have hRc := hsc.1.eventually (SpTests.spectralLoss Cc F₀ hF₀)
      have hRz := hsc.1.eventually (SpTests.spectralLoss Cz F₁ hF₁)
      have hlen := hsc.2.2.choose_spec.2
      have hgrid : ∀ᶠ i in atTop, ∀ l, loLen * h i ≤ l →
          GridDSpec.gridConstant ((d+1) * filtrationStretch D k (d+1)) * spectralEnvelope R (X i) ≤ l := by
        let g := GridDSpec.gridConstant ((d+1) * filtrationStretch D k (d+1))
        filter_upwards [hL, hlen, hexp R, (Real.tendsto_log_atTop.comp hsc.1).eventually_ge_atTop (g / loLen)] with
          i hLi hhi hsmall hg l hlow
        change 2 ≤ L (X i) at hLi
        change g / loLen ≤ L (X i) at hg
        have hB : 1 < B := hw.2.2.1.trans hw.2.2.2.1
        have hp : L (X i) ^ (2 : ℕ) ≤ L (X i) ^ (10 * B + 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        have hg₀ : 0 ≤ g := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left ..)
        exact (mul_le_mul_of_nonneg_left hsmall hg₀).trans (calc
          g * L (X i) ≤ (loLen * L (X i)) * L (X i) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            rw [mul_comm]
            exact (div_le_iff₀ hLo).mp hg
          _ = loLen * L (X i) ^ (2 : ℕ) := by ring
          _ ≤ loLen * h i := mul_le_mul_of_nonneg_left (hp.trans hhi.1) hLo.le
          _ ≤ l := hlow)
      have hlen1 : ∀ᶠ i in atTop, ∀ l, loLen * h i ≤ l → l ≤ hiLen * h i → 1 ≤ l := by
        obtain ⟨_,_,hs⟩ := selectedScale Budget.logarithmicBudget
          (hw.2.2.1.trans hw.2.2.2.1) hsc hLo hLoHi
        exact hs.mono (fun i hi l h₁ h₂ => (hi l h₁ h₂).1)
      refine ⟨E,hFE,?_⟩
      filter_upwards [hpos,hchild,hL,ht,hWT,hρ,hSc,hlen1,hK,hRf,hRc,hRz,hgrid,hexp E] with
        i hpos hchild hLi hti hWi hρi hSi hlen1 hKi hRfi hRci hRzi hgi hsmall
      intro Q l m I A hQ hQE hr
      have hlist := hr.1
      have hlow := hlist.2.2.2.2.2.2.1
      have hupp := hlist.2.2.2.2.2.2.2.1
      have hY := hY₁ i hSi hlist (hlen1 l hlow hupp)
      have hhh := hlist.1
      have child {Q : ℝ} {m : ℕ} {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
          (hQ : 2 ≤ Q) (hQR : Q ≤ spectralEnvelope (R + 1) (X i))
          (hRank : RankedBiasedList.{u,v} D k d (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) I A) :
          HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope E (X i)) lo hi loLen hiLen 1
            C cv (W i) (ρ i) :=
        spectrum_mono hY (Real.exp_pos _) (envelope_mono hti (le_max_right ..)) le_rfl
          (hchild Q l m I A hQ hQR hRank) hhh
      obtain ⟨J,T,q,hT,hcnt,hq,hqQ,hdata⟩ :=
        hcommon (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) m I A hQ hlist hr.2
      let Q₁ := spectralEnvelope F₁ (X i)
      let Q₂ := spectralEnvelope F₂ (X i)
      let Q₃ := spectralEnvelope F₃ (X i)
      let R₀ := spectralEnvelope R (X i)
      have hQp : 0 < Q := by linarith
      have hFle : F₀ ≤ F₁ := by dsimp [F₁]; linarith
      have hFle' : F₁ ≤ F₂ := by dsimp [F₂]; linarith
      have hFle'' : F₂ ≤ F₃ := by dsimp [F₃]; linarith
      have hQQ₁ : Q ≤ Q₁ := hQE.trans (envelope_mono hti hFle)
      have hQ₁₂ : Q₁ ≤ Q₂ := envelope_mono hti hFle'
      have hQ₂₃ : Q₂ ≤ Q₃ := envelope_mono hti hFle''
      have hQ₂R : Q₂ ≤ R₀ := hQ₂₃.trans (envelope_mono hti hRF)
      have hE_Q : Q ≤ spectralEnvelope E (X i) := hQE.trans (envelope_mono hti hFE)
      have hLoss : Q * (2 * Q) ^ Cc ≤ Q₁ :=
        (mul_le_mul hQE (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)
          (Real.exp_pos _).le).trans hRci.2
      have hcnt' := (div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hhh.le)
        (by positivity : 0 < Q * (2 * Q) ^ Cc) hLoss).trans hcnt
      cases T with
      | point =>
        have hJ := (div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hhh.le)
          (Real.exp_pos _) (envelope_mono hti (hFle'.trans
            (hFle''.trans (hE₁.trans (le_max_left E₁ E₂)))))).trans hcnt'
        exact pointSpectrum D k J I A hlist hJ hLi
          ((Nat.cast_le.mpr (le_max_left 3 _)).trans hC) hE_Q hsmall hq hqQ
          (fun j hj => (hdata j hj).2)
      | positive e A' =>
        obtain ⟨m',I',A'',hr',hdata'⟩ := lift_common_choice hlist J (.positive e A') q
          hQQ₁ hcnt' hq hqQ hdata
        have hQ₁p := hQ.trans hQQ₁
        have hQ₁R := (hQ₁₂.trans hQ₂R).trans (envelope_mono hti (by linarith : R ≤ R+1))
        by_cases he : e ≤ d
        · exact child hQ₁p hQ₁R (rankedList_relaxRank he hr')
        have heq : e = d + 1 := by change e ≤ d + 1 at hT; omega
        subst e
        have hdata'' (i : Fin m') : ∃ b v f, IsSmoothMask Q₁ b ∧ OneBoundedOnIntegers v ∧
            Function.Periodic v (q : ℤ) ∧ SpTestsSpec.Realizes Q₁ (.positive (d+1) A') f ∧
            ∀ n ∈ (I' i).integers, A'' i n = terminalAtomValue (I' i) b v f n := by
          obtain ⟨b,v,f,hb,hv,hp,hf,hA⟩ := hdata' i
          exact ⟨b,v,f,hb,hv,hp,realizes_mono (.positive (d+1) A') hQQ₁ hf,hA⟩
        rcases hcentre A' I' A'' q hr'.1 hWi hρi.1 hQ₁p hq (hqQ.trans hQQ₁)
            hdata'' Q₂ hRzi.2 with ⟨m'',I'',A''',hr''⟩ | hCentre
        · exact child (hQ₁p.trans hQ₁₂)
            (hQ₂R.trans (envelope_mono hti (by linarith : R ≤ R+1))) hr''
        have hprod : 2 * Q₂ ≤ loLen * Q₃ := calc
          _ = loLen * ((2 / loLen) * Q₂) := by field_simp
          _ ≤ loLen * (K * Q₂) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_right 1 (2 / loLen)) (Real.exp_pos _).le) hLo.le
          _ ≤ _ := mul_le_mul_of_nonneg_left hKi.2 hLo.le
        rcases hobstr hCentre (hQ₁p.trans hQ₁₂) hQ₂R hQ₂₃ hprod hρi.1 hWi (hgi l hlow) with
          ⟨m'',I'',A''',hr''⟩ | ⟨G,M,basis,m'',V,Z,freq,q',hfil,hlist',hZ,hfreq,hq',hq'Q,hper,hunob⟩
        · have hlow : 2 ≤ (2 * R₀) ^ Co :=
            (by linarith : 2 ≤ 2 * R₀).trans
              (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 2 * R₀) hCo)
          exact child hlow
            ((le_mul_of_one_le_left (by positivity : 0 ≤ (2 * R₀) ^ Co)
              (by linarith : 1 ≤ R₀)).trans hRfi.2) hr''
        · exact spectrum_mono hY (Real.exp_pos _) (envelope_mono hti (le_max_left ..)) (hcv dj)
            (hpos l hlow hupp M basis m'' V Z freq q' hfil hlist' hZ hfreq hq' hq'Q hper hunob) hhh
  obtain ⟨E,hE,hmain⟩ := main D le_rfl Finitial hFinit
  refine ⟨max c E,lo,hi,loLen,hiLen,1,le_max_left ..,hlo,hhi,hLo,hLoHi,by norm_num,?_⟩
  have hQ₂ := hsc.1.eventually (SpTests.spectralLoss 0 Finitial hFinit)
  apply Eventually.frequently
  filter_upwards [hmain,hSelected,hQ₂,ht] with i hiMain hsel hQ₂ ht
  obtain ⟨l,m,I,A,hlist⟩ := hsel
  have hRank : RankedBiasedList.{u,v} D k D (Y i) (h i) (spectralEnvelope Finitial (X i))
      lo hi loLen hiLen l (W i) (ρ i) I A :=
    ⟨hlist,fun j => let ⟨r,hr⟩ := (hlist.2.2.2.2.2.2.2.2.2.2 j).2.2.2.1
      ⟨r,terminalAtom_dimension hr,hr⟩⟩
  have hAns := hiMain _ l m I A hQ₂.1 le_rfl hRank
  obtain ⟨l',m',I',A',q,Ω,table,hlen,hll,hlu,hcnt,hdisj,hq,hqQ,hΩ,hτ,hA⟩ := hAns
  have hEE := envelope_mono (x := X i) ht (le_max_right c E)
  refine ⟨l',m',I',A',q,Ω,table,hlen,hll,hlu,?_,hdisj,hq,hqQ,hΩ,hτ,?_⟩
  · exact (div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hlist.1.le)
      (Real.exp_pos _) hEE).trans hcnt
  · intro j
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hA j
    exact ⟨ha,hb,hc,hd,terminalBias_mono (Real.exp_pos _) hEE he,hf⟩

end
end LocalUniformity.CommonSpectrum

universe v8_closure_788a071c53ddd42e_u0 v8_closure_788a071c53ddd42e_u1
theorem _root_.«LocalUniformity».«CommonSpectrum».«commonSpectrum» : _root_.«LocalUniformity».«CommonSpectrumSpec».«commonSpectrumStatement».{v8_closure_788a071c53ddd42e_u0, v8_closure_788a071c53ddd42e_u1} :=
  @_root_.«LocalUniformity».«CommonSpectrum».«commonSpectrum_conditional».{v8_closure_788a071c53ddd42e_u0, v8_closure_788a071c53ddd42e_u1} (@_root_.«LocalUniformity».«Descent».«descent».{0, v8_closure_788a071c53ddd42e_u0, v8_closure_788a071c53ddd42e_u1, 0, 0})
