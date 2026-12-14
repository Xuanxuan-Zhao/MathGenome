import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvObstructionCharacters
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.InvObstructionCharacters

open InvObstructionSpec InvObstructionCharactersSpec InvSizeSpec
open PolarSpec InvPolarizeSpec InvMultidegreeDataSpec

noncomputable section

private theorem phase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  unfold additivePhase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_nat_mul (m : ℕ) (v : ℝ) :
    additivePhase ((m : ℝ) * v) = additivePhase v ^ m := by
  unfold additivePhase
  rw [show (↑(2 * Real.pi * ((m : ℝ) * v)) : ℂ) * Complex.I =
      (m : ℂ) * ((↑(2 * Real.pi * v) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul _ _

private theorem phase_conj (x : ℝ) : conjugate (additivePhase x) = additivePhase (-x) := by
  unfold additivePhase
  change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg]
  ring

universe a b

private theorem topTagFrequency_eq {G : NilpotentLieGroup.{a,b}} {t k : ℕ}
    {L : Filtration G (inputDegree t)} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {c : ℕ}
    (P : PolarizedTests φ η A c) (Z : P.top) :
    (t.factorial : ℝ) * P.η₁ Z = topTagFrequency P Z := by
  let w : L.layer (inputTop t) :=
    ⟨((P.grid.coordinates.symm Z.val).val (fullTag t) : G.Algebra),
      by rw [← weight_full]; exact ((P.grid.coordinates.symm Z.val).val (fullTag t)).property⟩
  change (t.factorial : ℝ) * P.η₁ Z = η w
  rw [(P.frequency_values Z w rfl).1]
  have h : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero t)
  field_simp

private theorem Q_pos (A : ℝ) (c : ℕ) : 0 < Q A c := Real.exp_pos _

private theorem Q_absorbs {A : ℝ} (hA : 2 ≤ A) (c B p : ℕ) :
    (B : ℝ) * Q A c ^ p ≤ Q A (c + (B + p)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have h1 : 1 ≤ A ^ c := one_le_pow₀ hA1
  have hb : (B : ℝ) ≤ Real.exp ((B : ℝ) * A ^ c) := by
    have h0 := Real.add_one_le_exp ((B : ℝ) * A ^ c)
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ A ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hn : 1 ≤ A ^ n := one_le_pow₀ hA1
      nlinarith
  unfold Q power
  rw [← Real.exp_nat_mul, pow_add]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hBp := hpow (B + p)
  push_cast at hBp
  nlinarith

private theorem Q_mono {A : ℝ} (hA : 2 ≤ A) {c d : ℕ} (h : c ≤ d) :
    Q A c ≤ Q A d :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) h)

private theorem observable_mono {G : NilpotentLieGroup.{a,b}} {k d c C : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d} {A : ℝ} {F : M.Quotient → ℂ}
    (hA : 2 ≤ A) (hc : c ≤ C) (h : ControlledObservable B A c F) :
    ControlledObservable B A C F := by
  obtain ⟨s, l, hs, hl, hsl, hf, hf'⟩ := h
  exact ⟨s, l, hs, hl, hsl.trans (Q_mono hA hc), hf, hf'⟩

/-- The factorial repetitions recover the full top-tag frequency. -/
theorem taggedProductFrequency : taggedProductFrequencyStatement.{a,b} := by
  intro G t k L M φ η A c P i₁ i₂ Z W x y lower
  unfold polarizedObservable
  simp only [P.freq_χ.2.2, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← phase_nat_mul, ← phase_nat_mul, topTagFrequency_eq, topTagFrequency_eq,
    sub_eq_add_neg, phase_add]
  rw [show ∀ v w : ℂ, conjugate (v * w) = conjugate v * conjugate w from
    fun v w => map_mul (starRingEnd ℂ) v w, phase_conj]
  ring

open private prod_ofFn_eq_at_index integer_single_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private quotientDistance_le chainDistance_le_stepCost quotientDistance_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem axisDistance {G : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d) (i : Fin d) (r : ℝ) :
    B.quotientDistance (QuotientGroup.mk (G.exp (r • B.basis i))) (QuotientGroup.mk 1) ≤ |r| := by
  classical
  let t (l : Fin d) := if l = i then r else 0
  have ht : orderedExponential (fun l => B.basis l) t = G.exp (r • B.basis i) := by
    unfold orderedExponential
    rw [prod_ofFn_eq_at_index _ i (fun l hl => by simp [t, hl, (ExpDerivative.exponential G).1.1])]
    simp [t]
  have hchart : B.orderedChart (G.exp (r • B.basis i)) = t :=
    (B.orderedChart.symm_apply_eq.mp ht).symm
  exact (quotientDistance_le B _ _).trans ((chainDistance_le_stepCost B _ _).trans (by
    apply (min_le_left _ _).trans
    rw [inv_one, mul_one, hchart]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg r)).2 (fun l => by
      by_cases h : l = i <;> simp [t, h, abs_nonneg])))

private theorem axisFrequencyBound {G : NilpotentLieGroup} {k d m : ℕ}
    {M : FilteredNilmanifold G k} (B : AdaptedIntegralBasis M d)
    {T : Submodule ℝ G.Algebra} (ξ : T →ₗ[ℝ] ℝ)
    (F : M.Quotient → EuclideanSpace ℂ (Fin m)) (A : ℝ) (C : ℕ)
    (hF : ControlledObservable B A C F) (hu : IsUnitVectorObservable F)
    (hf : HasVectorVerticalFrequency ξ F) (i : Fin d) (hi : B.basis i ∈ T) :
    |ξ ⟨B.basis i, hi⟩| ≤ Q A C := by
  let Z : T := ⟨B.basis i, hi⟩
  by_cases hz : ξ Z = 0
  · simpa only [Z, hz, abs_zero] using (Q_pos A C).le
  -- A half turn of the central character takes the unit vector to its negative.
  let r : ℝ := 1 / (2 * ξ Z)
  have hr : r * ξ Z = 1 / 2 := by dsimp [r]; field_simp
  have hphase : additivePhase (ξ (r • Z)) = -1 := by
    rw [map_smul, smul_eq_mul, hr]
    unfold additivePhase
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    exact Complex.exp_pi_mul_I
  let x : M.Quotient := QuotientGroup.mk 1
  let y : M.Quotient := QuotientGroup.mk (G.exp (r • B.basis i))
  have hvec : F y = -F x := by
    ext l
    have h := hf.2.2 (r • Z) x l
    rw [hphase] at h
    change F (QuotientGroup.mk (G.exp (r • B.basis i) * 1)) l = _ at h
    simpa [y, x] using h
  obtain ⟨s, l, hs, hl, hsl, -, hLip⟩ := hF
  have hdiff : ‖F y - F x‖ = 2 := by
    rw [hvec, show -F x - F x = (-2 : ℂ) • F x by module,
      norm_smul, hu, mul_one]
    norm_num
  have h := (hLip y x).trans (mul_le_mul_of_nonneg_left (axisDistance B i r) hl)
  rw [hdiff, show |r| = 1 / (2 * |ξ Z|) by
    simp [r, abs_mul], ← mul_div_assoc, mul_one] at h
  have hh := (le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr hz))).1 (by simpa using h :
    2 ≤ l / (2 * |ξ Z|))
  change |ξ Z| ≤ _
  linarith [abs_nonneg (ξ Z)]

private theorem integral_entry {x H : ℝ} (hH : 1 ≤ H) (hx : |x| ≤ H)
    (h : ∃ z : ℤ, x = (z : ℝ)) : RationalEntryHeightAtMost x H := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨(z : ℚ), by simp, ?_⟩
  simpa [LocalUniformity.rationalHeight, Nat.cast_max, Nat.cast_natAbs] using max_le hx hH

section Model

variable {G : NilpotentLieGroup.{a,b}} {j k : ℕ}
    {L : Filtration G (inputDegree (j+1))} {M : FilteredNilmanifold G k}
    {φ : ScalarTest L M} {η : L.layer (inputTop (j+1)) →ₗ[ℝ] ℝ} {A : ℝ}
    {cp C : ℕ} {P : PolarizedTests φ η A cp} (X : ObstructionModel P C)

private theorem projectAction (z : X.top) (x : X.space.Quotient) :
    X.project₁ (X.group.exp z.val • x) = P.grid.group.exp (X.lieProject₁ z).val • X.project₁ x ∧
    X.project₂ (X.group.exp z.val • x) = P.grid.group.exp (X.lieProject₂ z).val • X.project₂ x ∧
    X.projectLower (X.group.exp z.val • x) = X.projectLower x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [X.project₁_mk, X.project₂_mk, X.projectLower_mk]
  change X.project₁ (QuotientGroup.mk (X.group.exp z.val * g)) =
      QuotientGroup.mk (P.grid.group.exp (X.lieProject₁ z).val * (X.coordinates g).1) ∧
    X.project₂ (QuotientGroup.mk (X.group.exp z.val * g)) =
      QuotientGroup.mk (P.grid.group.exp (X.lieProject₂ z).val * (X.coordinates g).2.1) ∧
    X.projectLower (QuotientGroup.mk (X.group.exp z.val * g)) =
      QuotientGroup.mk (X.coordinates g).2.2
  simp only [X.project₁_mk, X.project₂_mk, X.projectLower_mk, map_mul, X.exp_coordinates,
    X.lieProject₁_eq, X.lieProject₂_eq, Prod.fst_mul, Prod.snd_mul, true_and]
  rw [(X.top_coordinates _).1 z.property |>.2.2,
    (ExpDerivative.exponential X.lowerGroup).1.1, one_mul]

private theorem liftVectorFrequency {n : ℕ} {ξ : P.top →ₗ[ℝ] ℝ}
    {F : P.grid.space.Quotient → EuclideanSpace ℂ (Fin n)}
    (hf : HasVectorVerticalFrequency ξ F) :
    HasVectorVerticalFrequency (ξ.comp X.lieProject₁) (F ∘ X.project₁) ∧
    HasVectorVerticalFrequency (ξ.comp X.lieProject₂) (F ∘ X.project₂) := by
  -- The product lattice sends each logarithmic period to periods in both factors.
  have hperiod (z : X.top) (hz : X.group.exp z.val ∈ X.space.lattice) :
      P.grid.group.exp (X.lieProject₁ z).val ∈ P.grid.space.lattice ∧
      P.grid.group.exp (X.lieProject₂ z).val ∈ P.grid.space.lattice := by
    have h := (X.lattice_coordinates _).mp hz
    rw [X.exp_coordinates] at h
    rw [X.lieProject₁_eq, X.lieProject₂_eq]
    exact ⟨h.1, h.2.1⟩
  exact ⟨⟨X.topRational.1, fun z hz => hf.2.1 _ (hperiod z hz).1, fun z x i => by
      simpa only [Function.comp_apply, LinearMap.comp_apply, (projectAction X z x).1]
        using hf.2.2 (X.lieProject₁ z) (X.project₁ x) i⟩,
    ⟨X.topRational.1, fun z hz => hf.2.1 _ (hperiod z hz).2, fun z x i => by
      simpa only [Function.comp_apply, LinearMap.comp_apply, (projectAction X z x).2.1]
        using hf.2.2 (X.lieProject₂ z) (X.project₂ x) i⟩⟩

private theorem vectorFrequency_difference_integral {n : ℕ} {ξ₁ ξ₂ : X.top →ₗ[ℝ] ℝ}
    {F₁ F₂ : X.space.Quotient → EuclideanSpace ℂ (Fin n)}
    (h₁ : HasVectorVerticalFrequency ξ₁ F₁) (h₂ : HasVectorVerticalFrequency ξ₂ F₂) :
    InvPolySpec.IntegralFrequency X.space (ξ₁ - ξ₂) := by
  intro z hz
  obtain ⟨w₁, e₁⟩ := h₁.2.1 z hz
  obtain ⟨w₂, e₂⟩ := h₂.2.1 z hz
  exact ⟨w₁ - w₂, by simp [e₁, e₂]⟩

private theorem rescaledFrequency_eq (z : P.top) :
    P.η₁ z = (j + 2 : ℕ) * P.η₀ z := by
  let w : L.layer (inputTop (j+1)) :=
    ⟨((P.grid.coordinates.symm z.val).val (fullTag (j+1)) : G.Algebra),
      by rw [← weight_full]; exact ((P.grid.coordinates.symm z.val).val (fullTag (j+1))).property⟩
  obtain ⟨h₁,h₂⟩ := P.frequency_values z w rfl
  rw [h₁, h₂]
  push_cast
  have hf : ((j+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j+1)
  field_simp
  ring

private theorem modelVertical :
    InvPolySpec.HasVerticalFrequency X.space X.frequency X.observable ∧
    X.frequency = (((j+2) * (j+1).factorial : ℕ) : ℝ) • X.swapFrequency ∧
    InvPolySpec.IntegralFrequency X.space X.swapFrequency ∧
    ∀ a b, InvPolySpec.HasVerticalFrequency X.space X.swapFrequency (X.swapObservable a b) := by
  obtain ⟨hχ₁,hχ₂⟩ := liftVectorFrequency X P.freq_χ
  obtain ⟨hχ₀₁,hχ₀₂⟩ := liftVectorFrequency X P.freq_χ₀
  have hInt₀ := vectorFrequency_difference_integral X hχ₀₁ hχ₀₂
  refine ⟨⟨X.topRational.1, ?_, ?_⟩, ?_, hInt₀, fun a b => ⟨X.topRational.1,hInt₀,?_⟩⟩
  · intro z hz
    obtain ⟨w, hw⟩ := vectorFrequency_difference_integral X hχ₁ hχ₂ z hz
    exact ⟨((j+1).factorial : ℤ) * w, by
      simp [ObstructionModel.frequency, LinearMap.smul_apply, smul_eq_mul, ← hw]⟩
  · intro z x
    obtain ⟨h₁,h₂,h₃⟩ := projectAction X z x
    unfold ObstructionModel.observable ObstructionModel.frequency
    rw [h₁,h₂,h₃]
    convert taggedProductFrequency P X.coord₁ X.coord₂ (X.lieProject₁ z) (X.lieProject₂ z)
      (X.project₁ x) (X.project₂ x) (X.lowerObservable (X.projectLower x)) using 3
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, smul_eq_mul,
      ← topTagFrequency_eq]
    ring
  · ext z
    simp only [ObstructionModel.frequency, ObstructionModel.swapFrequency, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, smul_eq_mul, Nat.cast_mul, rescaledFrequency_eq]
    ring
  · intro z x
    obtain ⟨h₁,h₂,_⟩ := projectAction X z x
    unfold ObstructionModel.swapObservable ObstructionModel.swapFrequency
    rw [h₁,h₂,P.freq_χ₀.2.2,P.freq_χ₀.2.2, sub_eq_add_neg]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, phase_add]
    rw [show ∀ v w : ℂ, conjugate (v*w) = conjugate v * conjugate w from
      fun v w => map_mul (starRingEnd ℂ) v w, phase_conj]
    ring

end Model

private theorem controlled_pull {G H : NilpotentLieGroup} {k l d e : ℕ}
    {M : FilteredNilmanifold G k} {Y : FilteredNilmanifold H l}
    {B : AdaptedIntegralBasis M d} {E : AdaptedIntegralBasis Y e}
    {S : Type*} [NormedAddCommGroup S] {F : Y.Quotient → S}
    {A : ℝ} {c : ℕ} (π : M.Quotient → Y.Quotient)
    (hd : ∀ x y, E.quotientDistance (π x) (π y) ≤ B.quotientDistance x y)
    (hf : ControlledObservable E A c F) : ControlledObservable B A c (F ∘ π) := by
  obtain ⟨s,l,hs,hl,hsl,hn,hLip⟩ := hf
  exact ⟨s,l,hs,hl,hsl,fun x => hn (π x), fun x y =>
    (hLip (π x) (π y)).trans (mul_le_mul_of_nonneg_left (hd x y) hl)⟩

private theorem controlled_coordinate {G : NilpotentLieGroup} {k d m : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} {c : ℕ} {F : M.Quotient → EuclideanSpace ℂ (Fin m)}
    (hf : ControlledObservable B A c F) (i : Fin m) :
    ControlledObservable B A c (fun x => F x i) := by
  obtain ⟨s,l,hs,hl,hsl,hn,hLip⟩ := hf
  exact ⟨s,l,hs,hl,hsl,fun x => (PiLp.norm_apply_le (F x) i).trans (hn x),
    fun x y => (PiLp.norm_apply_le (F x - F y) i).trans (hLip x y)⟩

private theorem controlled_conj {G : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} {c : ℕ} {F : M.Quotient → ℂ} (hf : ControlledObservable B A c F) :
    ControlledObservable B A c (fun x => conjugate (F x)) := by
  obtain ⟨s,l,hs,hl,hsl,hn,hLip⟩ := hf
  exact ⟨s,l,hs,hl,hsl,by simpa [conjugate] using hn,
    fun x y => by simpa [conjugate, ← map_sub] using hLip x y⟩

private theorem controlled_mul {G : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} {c : ℕ} {F H : M.Quotient → ℂ} (hA : 2 ≤ A)
    (hf : ControlledObservable B A c F) (hh : ControlledObservable B A c H) :
    ControlledObservable B A (c+3) (fun x => F x * H x) := by
  obtain ⟨s,l,hs,hl,hsl,hn,hLip⟩ := hf
  obtain ⟨s',l',hs',hl',hsl',hn',hLip'⟩ := hh
  refine ⟨s*s', l*s'+s*l', mul_nonneg hs hs', by positivity, ?_, ?_, ?_⟩
  · calc
      _ ≤ (s+l)*(s'+l') := by nlinarith [mul_nonneg hl hl']
      _ ≤ Q A c ^ 2 := by
        rw [pow_two]
        exact mul_le_mul hsl hsl' (add_nonneg hs' hl') (Q_pos A c).le
      _ ≤ Q A (c+3) := by
        simpa using Q_absorbs hA c 1 2
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hn x) (hn' x) (norm_nonneg _) hs
  · intro x y
    rw [show F x * H x - F y * H y =
        (F x - F y) * H x + F y * (H x - H y) by ring]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]
      refine (add_le_add (mul_le_mul (hLip x y) (hn' x) (norm_nonneg _) (by
        exact mul_nonneg hl (quotientDistance_nonneg B _ _)))
        (mul_le_mul (hn y) (hLip' x y) (norm_nonneg _) hs)).trans_eq ?_
      ring)

private theorem controlled_finprod {G : NilpotentLieGroup} {k d n : ℕ}
    {M : FilteredNilmanifold G k} {B : AdaptedIntegralBasis M d}
    {A : ℝ} {c : ℕ} (hA : 2 ≤ A) (f : Fin n → M.Quotient → ℂ)
    (hf : ∀ i, ControlledObservable B A c (f i)) :
    ControlledObservable B A (c+3*n) (fun x => ∏ i, f i x) := by
  induction n with
  | zero =>
    simpa using (show ControlledObservable B A c (fun _ => (1 : ℂ)) from
      ⟨1,0,zero_le_one,le_rfl,by simpa using (show 1 ≤ Q A c from Real.one_le_exp (by unfold power; positivity)),
        by simp, by simp⟩)
  | succ n ih =>
    have h := controlled_mul hA (observable_mono hA (show c ≤ c+3*n by omega) (hf 0))
      (ih (fun i => f i.succ) (fun i => hf i.succ))
    simpa only [Fin.prod_univ_succ, Nat.mul_succ, ← Nat.add_assoc] using h


/-- Control both characters on the supplied product with a budget independent of its construction. -/
theorem modelCharacters : modelCharactersStatement.{a,b} := by
  intro j cp cl
  let t := j + 1
  let cbase := max cp cl
  let D := max (cbase + 3 * t.factorial + 6) (cp + (2 * t.factorial + 1))
  have hbase : cbase + 3 * t.factorial + 6 ≤ D := le_max_left _ _
  have hbudget : cp + (2 * t.factorial + 1) ≤ D := le_max_right _ _
  have hcp : cp ≤ cbase := le_max_left _ _
  have hcl : cl ≤ cbase := le_max_right _ _
  refine ⟨D, ?_⟩
  intro G k C L M φ η A P X e E hA hAxes hπ₁ hπ₂ hπlower hLF
  have ctlLower := observable_mono hA hcl (controlled_pull X.projectLower hπlower hLF)
  have ctlχ₁ := controlled_pull X.project₁ hπ₁ P.controlled_χ.2
  have ctlχ₂ := controlled_pull X.project₂ hπ₂ P.controlled_χ.2
  have ctlχ₀₁ := controlled_pull X.project₁ hπ₁ P.controlled_χ₀.2
  have ctlχ₀₂ := controlled_pull X.project₂ hπ₂ P.controlled_χ₀.2
  have hObs : ControlledObservable X.basis A D X.observable := by
    have h₁ := controlled_finprod hA (fun i x => P.χ (X.project₁ x) (X.coord₁ i))
      (fun i => observable_mono hA hcp (controlled_coordinate ctlχ₁ (X.coord₁ i)))
    have h₂ := controlled_conj (controlled_finprod hA (fun i x => P.χ (X.project₂ x) (X.coord₂ i))
      (fun i => observable_mono hA hcp (controlled_coordinate ctlχ₂ (X.coord₂ i))))
    exact observable_mono hA hbase (controlled_mul hA (controlled_mul hA h₁ h₂)
      (observable_mono hA (show cbase ≤ cbase+3*t.factorial+3 by omega) ctlLower))
  obtain ⟨hVert,hscale,hInt₀,hVert₀⟩ := modelVertical X
  have hAxis {n : ℕ} {ξ : X.top →ₗ[ℝ] ℝ} {F : X.space.Quotient → EuclideanSpace ℂ (Fin n)}
      (hc : ControlledObservable X.basis A cp F) (hu : IsUnitVectorObservable F)
      (hv : HasVectorVerticalFrequency ξ F) (i : Fin X.topDim) :
      |ξ (X.topBasis i)| ≤ Q A cp := by
    obtain ⟨l,hl⟩ := hAxes i
    have hm : X.basis.basis l ∈ X.top := hl ▸ (X.topBasis i).property
    have heq : X.topBasis i = ⟨X.basis.basis l,hm⟩ := Subtype.ext hl
    rw [heq]
    exact axisFrequencyBound X.basis ξ F A cp hc hu hv l hm
  have hQ : 1 ≤ Q A D := Real.one_le_exp (by unfold power; positivity)
  have hfreqBudget : (2 * (t.factorial : ℝ)) * Q A cp ≤ Q A D := by
    have hh := Q_absorbs hA cp (2*t.factorial) 1
    push_cast at hh
    rw [pow_one] at hh
    exact hh.trans (Q_mono hA hbudget)
  have hfact : (1 : ℝ) ≤ t.factorial := by exact_mod_cast Nat.factorial_pos t
  obtain ⟨hχ₁,hχ₂⟩ := liftVectorFrequency X P.freq_χ
  obtain ⟨hχ₀₁,hχ₀₂⟩ := liftVectorFrequency X P.freq_χ₀
  have hη₁ : InvVerticalSpec.FrequencyHeight X.topBasis (Q A D) X.frequency := by
    intro i
    apply integral_entry hQ _ (hVert.2.1 _ (by
      obtain ⟨l,hl⟩ := hAxes i
      rw [hl]
      simpa using integer_single_exp X.basis Bch.integerPower l 1))
    simp only [ObstructionModel.frequency, LinearMap.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (t.factorial : ℝ) * (Q A cp + Q A cp) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (hAxis ctlχ₁ (fun x => P.unit_χ _) hχ₁ i)
          (hAxis ctlχ₂ (fun x => P.unit_χ _) hχ₂ i))) (by positivity)
      _ ≤ _ := (by rw [← two_mul]; linarith only [hfreqBudget])
  have hη₀ : InvVerticalSpec.FrequencyHeight X.topBasis (Q A D) X.swapFrequency := by
    intro i
    apply integral_entry hQ _ (hInt₀ _ (by
      obtain ⟨l,hl⟩ := hAxes i
      rw [hl]
      simpa using integer_single_exp X.basis Bch.integerPower l 1))
    unfold ObstructionModel.swapFrequency
    exact ((abs_sub _ _).trans (add_le_add
      (hAxis ctlχ₀₁ (fun x => P.unit_χ₀ _) hχ₀₁ i)
      (hAxis ctlχ₀₂ (fun x => P.unit_χ₀ _) hχ₀₂ i))).trans (by
        rw [← two_mul]
        exact (mul_le_mul_of_nonneg_right (by linarith) (Q_pos _ _).le).trans hfreqBudget)

  refine ⟨hObs, hVert, hη₁, hscale, hη₀, fun a b => ⟨?_, hVert₀ a b, ?_⟩⟩
  · exact observable_mono hA (show cp + 3 ≤ D by omega)
      (controlled_mul hA (controlled_coordinate ctlχ₀₁ a)
        (controlled_conj (controlled_coordinate ctlχ₀₂ b)))
  · intro x
    simp only [ObstructionModel.swapObservable, X.project₁_mk, X.project₂_mk,
      X.polynomial_coordinates, rescaledValue]

end
end LocalUniformity.InvObstructionCharacters
