import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralGroup
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralCharacter
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
import Batteries.Tactic.OpenPrivate

open Filter
open scoped RealInnerProductSpace Matrix

namespace OrdinaryV89.SpectralGroup

open LocalUniformity CharacterGroupSpec CharacterGroup CharacterTestSpec SpGapsSpec SpGaussianSpec

universe u v w

noncomputable section

open private latticePoint_one matrix_one_toEuclideanLin pullback_character HorizontalCoordinates.project_defect from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
open private CentreApprox CharacterAlternative RecordBounds exponentBase base_ge_b base_scale from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
open private finite_real_bound eventually_on_subtype eventually_by_dimension eventually_log_ge from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
open private rpow_mono_exp log_power_add_bound characterAlternative_mono list_ratio_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
open private CentreQuotient HorizontalQuotient geometry_bounds mem_centre_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup
open private projected_direction_bound test_direction_bound adjoint_defect_power from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup

open private CentreQuotient.group CentreQuotient.model CentreQuotient.basis CentreQuotient.map CentreQuotient.cutoff CentreQuotient.height CentreQuotient.project_bound CentreQuotient.lift_bound CentreQuotient.kernel
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup

open private HorizontalQuotient.coord HorizontalQuotient.kernel HorizontalQuotient.lift HorizontalQuotient.inverse HorizontalQuotient.project_bound HorizontalQuotient.lift_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterGroup

/-- The projected lattice has identity matrix in its own basis. -/
private theorem horizontal_test (hf : SpectralCharacterSpec.characterTestStatement.{u}) (a : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (m D : ℕ) (b C K H p : ℝ),
      1 ≤ D →
      1 ≤ b → C₀ ≤ C → 1 ≤ K → 0 ≤ H → 0 ≤ p →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
      (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
      (E : (i : ι) → Finset (Record (n i)))
      (G : ι → NilpotentLieGroup.{v,w}) (k d : ℕ)
      (X : (i : ι) → FilteredNilmanifold (G i) k)
      (B : (i : ι) → AdaptedIntegralBasis (X i) d)
      (P : (i : ι) → HorizontalCoordinates (X i) a)
      (W : (i : ι) → (G i).Algebra) (γ : (i : ι) → Record (n i) → (G i).G)
      (M : ι → Space a →L[ℝ] Space m),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (fun i => Real.log (N i)) T →
      (∀ᶠ i in l,
        1 ≤ Real.log (N i) ∧
        IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i) (E i) ∧
        ‖(P i).project (W i)‖ ≤ N i ^ H ∧ ‖M i‖ ≤ N i ^ H ∧
        (∀ j, ‖(P i).project ((B i).basis j)‖ ≤ Real.log (N i) ^ p) ∧
        ∀ e ∈ E i, γ i e ∈ (X i).lattice ∧
          let x := (P i).project (logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e)
          ‖x‖ + ‖M i x‖ ≤ Real.log (N i) ^ b) →
      ∀ᶠ i in l,
        let S := Real.log (N i)
        let Q := S ^ (C * (1 + b + (SpScaleSpec.a0 D : ℝ) + (SpScaleSpec.A1 D : ℝ)))
        ‖M i‖ ≤ Q ∨
        ∃ χ : (G i).Algebra →ₗ[ℝ] ℝ, χ ≠ 0 ∧ IsHorizontalCharacter (X i).lattice χ ∧
          (∀ j : Fin d, ∃ q : ℚ, (q : ℝ) = χ ((B i).basis j) ∧
            (RationalOpsSpec.height q : ℝ) ≤ Q * S ^ p) ∧
          |χ (W i)| ≤ K₁ * (U i / r i) ∧
          ∀ e ∈ E i,
            |χ (logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e)| ≤
              K₂ * Real.sqrt (Real.log S) := by
  classical
  obtain ⟨C₀, hC₀, ha⟩ := hf a
  refine ⟨C₀, hC₀, ?_⟩
  intro m D b C K H p hD hb hC hK hH hp
  obtain ⟨K₁, K₂, hK₁, hK₂, hF⟩ := ha m D b C K H hD hb hC hK hH
  refine ⟨K₁, K₂, hK₁, hK₂, ?_⟩
  intro ι l N T r c ε U n z E G k d X B P W γ M hN hGram hData
  let index (i : ι) (e : Record (n i)) : Indices a :=
    if h : γ i e ∈ (X i).lattice then Classical.choose ((P i).integrality (γ i e) h)
    else 0
  have hindex (i : ι) (e : Record (n i)) (h : γ i e ∈ (X i).lattice) :
      (P i).project ((G i).log (γ i e)) = integerVector (index i e) := by
    change _ = integerVector (if hh : γ i e ∈ (X i).lattice then Classical.choose ((P i).integrality (γ i e) hh) else 0)
    rw [dite_eq_left h]
    exact Classical.choose_spec ((P i).integrality (γ i e) h)
  have hDef (i : ι) (e : Record (n i)) (h : γ i e ∈ (X i).lattice) :
      (P i).project (logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e) =
        defect (N i) (z i) (c i) (ε i) (U i) 1 ((P i).project (W i)) (index i) e := by
    rw [HorizontalCoordinates.project_defect (P i), defect, hindex i e h, latticePoint_one]
  have hI : ‖(1 : Mat a).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    rw [matrix_one_toEuclideanLin]
    exact ContinuousLinearMap.norm_id_le
  have hRes := hF l N T r c ε U n z E (fun _ => 1)
    (fun i => (P i).project (W i)) M index hN hGram (by
    filter_upwards [hData] with i hi
    obtain ⟨hS, hlist, hw, hm, _, he⟩ := hi
    have hbS := Real.one_le_rpow hS (by linarith : 0 ≤ b)
    refine ⟨hlist, by simp, hI.trans hbS, ?_, hw, hm, ?_⟩
    · simpa using hI.trans hbS
    · intro e hem
      obtain ⟨hγ, hh⟩ := he e hem
      dsimp only at hh ⊢
      rwa [← hDef i e hγ])
  filter_upwards [hData, hRes] with i hi hr
  obtain ⟨hS, _, _, _, hPnorm, he⟩ := hi
  rcases hr with hm | ⟨χ, hχ, hint, hnorm, hw, hall⟩
  · exact Or.inl hm
  · right
    obtain ⟨ψ, hψ, hhor, hheight, hval⟩ :=
      pullback_character (B i) (P i).project (P i).surjective (P i).bracket_zero
        (P i).integrality χ hχ hint _
        (one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow hS (mul_nonneg (hC₀.le.trans hC) (by positivity))) (Real.one_le_rpow hS hp)) (fun j =>
          mul_le_mul hnorm (hPnorm j) (norm_nonneg _) (by positivity))
    refine ⟨ψ, hψ, hhor, hheight, ?_, ?_⟩
    · simpa only [hval] using hw
    · intro e hem
      rw [hval, hDef i e (he e hem).1]
      exact hall e hem

private def GroupBound (d s k : ℕ) (C : ℝ) : Prop :=
    ∀ (D : ℕ) (b K H : ℝ),
      1 ≤ D → 1 ≤ b → 1 ≤ K → 0 ≤ H →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
      (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
      (E : (i : ι) → Finset (Record (n i)))
      (G : ι → NilpotentLieGroup.{v,w}) (X : (i : ι) → FilteredNilmanifold (G i) k)
      (B : (i : ι) → AdaptedIntegralBasis (X i) d)
      (W : (i : ι) → (G i).Algebra) (γ : (i : ι) → Record (n i) → (G i).G),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (fun i => Real.log (N i)) T →
      (∀ᶠ i in l,
        IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i) (E i) ∧
        (G i).lowerCentral (s + 1) = ⊥ ∧
        (∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Real.log (N i) ^ b ∧
          ChartSpec.RationalBasis (B i).basis M) ∧
        coordinateNorm (B i).basis (W i) ≤ N i ^ H ∧
        RecordBounds (B i) (N i) (c i) (ε i) (U i) (z i) (E i) (W i) (γ i)
          (Real.log (N i) ^ b)) →
      ∀ᶠ i in l,
        let S := Real.log (N i)
        let a := C * exponentBase D b
        CentreApprox (B i).basis (W i) (S ^ a) ∨
        CharacterAlternative (B i) (N i) (r i) (c i) (ε i) (U i)
          (z i) (E i) (W i) (γ i) (S ^ a) K₁ K₂

set_option maxHeartbeats 1400000 in
private theorem groupBound_succ (hf : SpectralCharacterSpec.characterTestStatement.{u}) {s k : ℕ}
    (ih : ∀ d, ∃ C : ℝ, 0 < C ∧ GroupBound.{u,v,w} d s k C) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ GroupBound.{u,v,w} d (s+1) k C := by
  classical
  obtain ⟨p, F, hp, hF, hd, hgeometry⟩ := geometry_bounds.{v,w} d s k
  choose ci hci hi using fun a : Fin (d+1) => ih a.val
  obtain ⟨I, hI, hIc⟩ := finite_real_bound ci
  choose cf hcf htest using fun a : Fin (d+1) => horizontal_test.{u,v,w} hf a.val
  obtain ⟨J, hJ, hJc⟩ := finite_real_bound cf
  let q := p + 1
  let e := p + I*q
  let t := p + e + 3
  let C := e + J*(t+1) + 2*p + 4
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have he : 1 ≤ e := by dsimp [e]; nlinarith
  have ht : 1 ≤ t := by dsimp [t]; linarith
  refine ⟨C, by dsimp [C]; nlinarith, ?_⟩
  intro D b K H hD hb hK hH
  let β := exponentBase D b
  have hβb : b ≤ β := base_ge_b D b
  have hβ : 1 ≤ β := hb.trans hβb
  let g := p*b
  let e' := e*β
  let b' := t*β
  let H' := 2*g+H+e'+1
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have he' : 0 ≤ e' := by dsimp [e']; positivity
  have hb' : 1 ≤ b' := by dsimp [b']; nlinarith
  have hH' : 0 ≤ H' := by dsimp [H']; linarith
  have hgb : g + b = q*b := by dsimp [g,q]; ring
  have hqb : 1 ≤ q*b := by nlinarith
  have hhq : 0 ≤ g + H := by linarith
  have hbase : exponentBase D (q*b) ≤ q*β := base_scale D hq
  have htbase : exponentBase D b' ≤ (t+1)*β := by
    have hu := base_ge_b D b
    unfold exponentBase at hu ⊢
    dsimp [b']
    change 1 + t*β + (SpScaleSpec.a0 D : ℝ) + (SpScaleSpec.A1 D : ℝ) ≤ (t+1)*β
    unfold β exponentBase
    nlinarith
  choose ki₁ ki₂ hki₁ hki₂ hquot using fun a =>
    hi a D (q*b) K (g+H) hD hqb hK hhq
  choose kf₁ kf₂ hkf₁ hkf₂ hhor using fun a =>
    htest a d D b' J K H' g hD hb' (hJc a) hK hH' hg
  obtain ⟨K₁, hK₁, hK₁c⟩ := finite_real_bound (fun a => max (ki₁ a) (kf₁ a))
  obtain ⟨K₂, hK₂, hK₂c⟩ := finite_real_bound (fun a => max (ki₂ a) (kf₂ a))
  refine ⟨K₁, K₂, by linarith, by linarith, ?_⟩
  intro ι l N T r c ε U n z E G X B W γ hN hGram hData
  let S := fun i => Real.log (N i)
  let good := fun i => (F ≤ S i ∧ 3 ≤ S i ∧ 2 ≤ N i) ∧
    IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i) (E i) ∧
    (G i).lowerCentral ((s+1)+1) = ⊥ ∧
    (∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ S i ^ b ∧ ChartSpec.RationalBasis (B i).basis M) ∧
    coordinateNorm (B i).basis (W i) ≤ N i ^ H ∧
    RecordBounds (B i) (N i) (c i) (ε i) (U i) (z i) (E i) (W i) (γ i) (S i ^ b)
  have hgood : ∀ᶠ i in l, good i := by
    filter_upwards [eventually_log_ge hN F, eventually_log_ge hN 3,
      (tendsto_atTop.1 hN) 2, hData] with i h1 h2 h3 hi
    exact ⟨⟨h1,h2,h3⟩, hi⟩
  let ι₀ := Subtype good
  let l₀ : Filter ι₀ := Filter.comap Subtype.val l
  have hS₀ (i : ι₀) : 1 ≤ S i := by have := i.property.1.2.1; linarith
  have hN₀ (i : ι₀) : 0 ≤ N i := by have := i.property.1.2.2; linarith
  choose m hm hmS hmB using fun i : ι₀ => i.property.2.2.2.1
  have geo (i : ι₀) := hgeometry (B i) i.property.2.2.1 (hm i) (hmB i) i.property.1.1 hb (hmS i)
  choose aq haq using fun i : ι₀ => (geo i).1
  choose ah hah using fun i : ι₀ => (geo i).2.1
  let Q (i : ι₀) : CentreQuotient (B i) (aq i).val s (S i ^ g) := (haq i).some
  let P (i : ι₀) : HorizontalQuotient (B i) (ah i).val (S i ^ g) := (hah i).some
  let outcome (i : ι) := CharacterAlternative (B i) (N i) (r i) (c i) (ε i) (U i)
          (z i) (E i) (W i) (γ i) (S i ^ (C*β)) K₁ K₂
  let lifted (i : ι) := ∃ V : (G i).Algebra,
    (∀ x y : (G i).Algebra, ⁅⁅V,x⁆,y⁆ = 0) ∧
    coordinateNorm (B i).basis (W i - V) ≤ S i ^ e'
  -- Recurse on each dimension of the centre quotient at the same Gram width.
  have hclose : ∀ᶠ i : ι₀ in l₀, lifted i.val ∨ outcome i.val := by
    apply eventually_by_dimension aq
    intro a
    let ι₁ := {i : ι₀ // aq i = a}
    let j (i : ι₁) : ι := i.val.val
    let l₁ : Filter ι₁ := Filter.comap Subtype.val l₀
    have hj : Tendsto j l₁ l := tendsto_comap.comp tendsto_comap
    let Q' (i : ι₁) : CentreQuotient (B (j i)) a.val s (S (j i) ^ g) :=
      i.property ▸ Q i.val
    have hres := hquot a l₁ (N ∘ j) (T ∘ j) (r ∘ j) (c ∘ j) (ε ∘ j) (U ∘ j)
      (n ∘ j) (fun i => z (j i)) (fun i => E (j i))
      (fun i => (CentreQuotient.group (Q' i))) (fun i => (CentreQuotient.model (Q' i))) (fun i => (CentreQuotient.basis (Q' i)))
      (fun i => (CentreQuotient.map (Q' i)).lieMap (W (j i))) (fun i x => (CentreQuotient.map (Q' i)).groupMap (γ (j i) x))
      (hN.comp hj) (hGram.comp_tendsto hj) (Filter.Eventually.of_forall (fun i => by
        have hi := i.val.property
        refine ⟨hi.2.1, (CentreQuotient.cutoff (Q' i)), ?_, ?_, ?_⟩
        · obtain ⟨M, hM, hMb, hB⟩ := (CentreQuotient.height (Q' i))
          exact ⟨M, hM, hMb.trans (rpow_mono_exp (hS₀ i.val) (by rw [← hgb]; linarith)), hB⟩
        · exact projected_direction_bound (B (j i)).basis (CentreQuotient.basis (Q' i)).basis
            (CentreQuotient.map (Q' i)).lieMap.toLinearMap (hN₀ i.val) (hS₀ i.val) hg hi.2.2.2.2.1 (CentreQuotient.project_bound (Q' i))
        · intro x hx
          obtain ⟨hγ, hx'⟩ := hi.2.2.2.2.2 x hx
          obtain ⟨hγ', hx''⟩ := (CentreQuotient.map (Q' i)).project_record (B (j i)).basis
            (CentreQuotient.basis (Q' i)).basis (Real.rpow_nonneg (by linarith [hS₀ i.val]) _) (CentreQuotient.project_bound (Q' i)) (N (j i)) (z (j i))
            (c (j i)) (ε (j i)) (U (j i)) (W (j i)) (γ (j i)) x hγ hx'
          refine ⟨hγ', hx''.trans ?_⟩
          exact (Real.rpow_add (by linarith [hS₀ i.val]) g b).symm.le.trans (by rw [hgb]; rfl)))
    filter_upwards [hres] with i hi
    have hs := hS₀ i.val
    have hsp : 0 < S (j i) := by linarith
    have hic : ci a * exponentBase D (q*b) ≤ I*q*β := by
      calc
        _ ≤ I * (q*β) := mul_le_mul (hIc a) hbase (by
          exact le_trans (le_trans (by norm_num) hqb) (base_ge_b D _)) (by linarith)
        _ = _ := by ring
    rcases hi with ⟨Z, hZ, hdist⟩ | ⟨χ, hχ, hχY, hheight, hw, hχe⟩
    · left
      obtain ⟨V, hV, hker⟩ := (CentreQuotient.map (Q' i)).lift_central_approximation (W (j i)) Z hZ
      refine ⟨V, fun x y => ?_, ?_⟩
      · have hx := hker x
        rw [(CentreQuotient.kernel (Q' i))] at hx
        exact (mem_centre_iff _).mp hx y
      · rw [hV]
        refine ((CentreQuotient.lift_bound (Q' i)) _).trans ?_
        calc
          _ ≤ S (j i) ^ g * S (j i) ^ (I*q*β) := by
            exact mul_le_mul_of_nonneg_left (hdist.trans (rpow_mono_exp hs hic)) (by positivity)
          _ ≤ _ := by
            rw [← Real.rpow_add hsp]
            exact rpow_mono_exp hs (by dsimp [e',e,g]; nlinarith)
    · right
      have ha : (a.val : ℝ) ≤ S (j i) := by
        have ha' : a.val ≤ d := Nat.le_of_lt_succ a.isLt
        exact (show (a.val : ℝ) ≤ d by exact_mod_cast ha').trans (hd.trans i.val.property.1.1)
      have hh := (CentreQuotient.map (Q' i)).pullback_height (B (j i)) (CentreQuotient.basis (Q' i)) χ hχ hχY
        (show 0 ≤ S (j i) ^ (ci a * exponentBase D (q*b)) by positivity)
        (H := S (j i) ^ (C*β)) (Real.one_le_rpow hs (by dsimp [C]; positivity)) hheight
        (L := S (j i) ^ g) (fun x => by simpa [coordinateNorm_basis] using (CentreQuotient.project_bound (Q' i)) ((B (j i)).basis x))
        (by
          calc
            _ ≤ S (j i) * S (j i) ^ (I*q*β) * S (j i) ^ g := by
              gcongr
            _ ≤ _ := by
              conv_lhs => lhs; lhs; rw [← Real.rpow_one (S (j i))]
              rw [← Real.rpow_add hsp, ← Real.rpow_add hsp]
              exact rpow_mono_exp hs (by dsimp [C,e,g]; nlinarith [mul_nonneg (show 0 ≤ J*(t+1) by positivity) (show 0 ≤ β by linarith)]))
      obtain ⟨hn, hh, hhheight⟩ := hh
      apply characterAlternative_mono (K₁ := ki₁ a) (K₂ := ki₂ a) ?_ le_rfl
        ((le_max_left _ _).trans (hK₁c a)) ((le_max_left _ _).trans (hK₂c a))
        (list_ratio_nonneg i.val.property.2.1 hs)
      refine ⟨χ.comp (CentreQuotient.map (Q' i)).lieMap.toLinearMap, hn, hh, hhheight, hw, ?_⟩
      intro x hx
      change |χ ((CentreQuotient.map (Q' i)).lieMap (logDefect _ _ _ _ _ _ _ _))| ≤ _
      rw [(CentreQuotient.map (Q' i)).map_logDefect]
      exact hχe x hx
  -- Test the adjoint of the lift on the horizontal lattice using the new F.1.
  have hfinish : ∀ᶠ i : ι₀ in l₀, CentreApprox (B i).basis (W i) (S i ^ (C*β)) ∨ outcome i := by
    let able := fun i : ι₀ => lifted i.val
    have hab : ∀ᶠ i : Subtype able in Filter.comap Subtype.val l₀,
        CentreApprox (B i.val).basis (W i.val) (S i.val ^ (C*β)) ∨ outcome i.val := by
      apply eventually_by_dimension (fun i : Subtype able => ah i.val)
      intro a
      let ι₂ := {i : Subtype able // ah i.val = a}
      let l₂ : Filter ι₂ := Filter.comap Subtype.val (Filter.comap Subtype.val l₀)
      let j (i : ι₂) : ι := i.val.val.val
      have hj : Tendsto j l₂ l := tendsto_comap.comp (tendsto_comap.comp tendsto_comap)
      let P' (i : ι₂) : HorizontalQuotient (B (j i)) a.val (S (j i) ^ g) :=
        i.property ▸ P i.val.val
      choose V hV hv using fun i : ι₂ => i.val.property
      choose A hA hAn using fun i : ι₂ =>
        adjoint_test_operator (HorizontalQuotient.coord (P' i)) (HorizontalQuotient.kernel (P' i)) (B (j i)).basis (HorizontalQuotient.lift (P' i)) (HorizontalQuotient.inverse (P' i))
          (V i) (hV i) (Real.rpow_nonneg (by linarith [hS₀ i.val.val]) _)
          (Real.rpow_nonneg (by linarith [hS₀ i.val.val]) _) (HorizontalQuotient.lift_bound (P' i)) (geo i.val.val).2.2.1
      have hpb (i : ι₂) (x : Fin d) : ‖(HorizontalQuotient.coord (P' i)).project ((B (j i)).basis x)‖ ≤ S (j i) ^ g := by
        simpa [coordinateNorm_basis] using (HorizontalQuotient.project_bound (P' i)) ((B (j i)).basis x)
      have hres := hhor a l₂ (N ∘ j) (T ∘ j) (r ∘ j) (c ∘ j) (ε ∘ j) (U ∘ j)
        (n ∘ j) (fun i => z (j i)) (fun i => E (j i)) (G ∘ j) k d
        (fun i => X (j i)) (fun i => B (j i)) (fun i => (HorizontalQuotient.coord (P' i)))
        (fun i => W (j i)) (fun i => γ (j i)) A (hN.comp hj) (hGram.comp_tendsto hj)
        (Filter.Eventually.of_forall (fun i => by
          have hi := i.val.val.property
          have hs := hS₀ i.val.val
          have ⟨hw, hAnorm⟩ := test_direction_bound (P' i) (W (j i)) (V i) (A i)
            (show 2 ≤ S (j i) by linarith [hi.1.2.1]) (hN₀ i.val.val) hg hH he'
            hi.2.2.2.2.1 (hv i) (hAn i)
          refine ⟨hs, hi.2.1, hw, hAnorm, hpb i, ?_⟩
          intro x hx
          obtain ⟨hγ, hx'⟩ := hi.2.2.2.2.2 x hx
          refine ⟨hγ, (adjoint_test_defect_bound (HorizontalQuotient.coord (P' i)) (B (j i)).basis (A i) (V i)
            (W (j i)) _ (hA := by positivity) (hp := by positivity) (hM := hA i)
            (geo i.val.val).2.2.1 hx' (hv i) ((HorizontalQuotient.project_bound (P' i)) _)).trans ?_⟩
          exact (adjoint_defect_power hi.1.2.1 hg he').trans
            (rpow_mono_exp hs (by dsimp [g,e',b',t]; nlinarith))))
      filter_upwards [hres] with i hi
      have hs := hS₀ i.val.val
      have hsp : 0 < S (j i) := by linarith
      have hJb : J * exponentBase D b' ≤ J*(t+1)*β := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left htbase (by linarith)
      have hpow : S (j i) ^ (J * exponentBase D b') ≤ S (j i) ^ (J*(t+1)*β) :=
        rpow_mono_exp hs hJb
      rcases hi with hsmall | hchar
      · left
        obtain ⟨Z, hZ, herror⟩ := centre_from_small_adjoint_test (HorizontalQuotient.coord (P' i)) (B (j i)).basis
          (A i) (V i) (W (j i)) (hA i) (hm i.val.val) (hmB i.val.val)
          (show 0 ≤ S (j i) ^ g by positivity) (hsmall.trans hpow) (hpb i) (hv i)
        refine ⟨Z, hZ, herror.trans ?_⟩
        calc
          _ ≤ S (j i) ^ e' + S (j i) ^ g * (S (j i) ^ (J*(t+1)*β) * S (j i) ^ g) := by
            gcongr
            exact (geo i.val.val).2.2.2
          _ ≤ _ := by
            rw [← Real.rpow_add hsp, ← Real.rpow_add hsp]
            refine (log_power_add_bound (show 2 ≤ S (j i) by linarith [i.val.val.property.1.2.1])
              (show e' ≤ e' + (g + (J*(t+1)*β + g)) by linarith [show 0 ≤ J*(t+1)*β by positivity])
              (show g + (J*(t+1)*β + g) ≤ e' + (g + (J*(t+1)*β + g)) by linarith)).trans ?_
            exact rpow_mono_exp hs (by dsimp [C,e',g]; nlinarith)
      · right
        apply characterAlternative_mono (K₁ := kf₁ a) (K₂ := kf₂ a) hchar
          ?_ ((le_max_right _ _).trans (hK₁c a)) ((le_max_right _ _).trans (hK₂c a))
          (list_ratio_nonneg i.val.val.property.2.1 hs)
        calc
          _ ≤ S (j i) ^ (J*(t+1)*β) * S (j i) ^ g :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          _ ≤ _ := by
            rw [← Real.rpow_add hsp]
            exact rpow_mono_exp hs (by dsimp [C,g]; nlinarith [mul_nonneg (show 0 ≤ e by linarith) (show 0 ≤ β by linarith)])
    filter_upwards [hclose, Filter.eventually_comap.mp hab] with i hc hi
    exact hc.elim (fun h => hi ⟨i, h⟩ rfl) Or.inr
  exact eventually_on_subtype hfinish hgood

private theorem groupBound_all (hf : SpectralCharacterSpec.characterTestStatement.{u}) (s k : ℕ) :
    ∀ d, ∃ C : ℝ, 0 < C ∧ GroupBound.{u,v,w} d s k C := by
  induction s with
  | zero =>
    intro d
    refine ⟨1, by norm_num, ?_⟩
    intro D b K H hD hb hK hH
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro ι l N T r c ε U n z E G X B W γ hN hGram hData
    filter_upwards [hData, eventually_log_ge hN 1] with i hi hS
    left
    have hG : (G i).lowerCentral 2 = ⊥ := by
      apply le_antisymm _ bot_le
      rw [← hi.2.1]
      exact LieModule.antitone_lowerCentralSeries _ _ _ (by decide : 0 ≤ 1)
    exact abelian_central_alternative hG (B i).basis (W i) (by positivity)
  | succ s ih => exact groupBound_succ hf ih

/-- Corollary F.2 at the ordinary Gram width, conditional on the new Euclidean test. -/
theorem character_group_conditional
    (hf : SpectralCharacterSpec.characterTestStatement.{u}) :
    SpectralGroupSpec.characterGroupStatement.{u,v,w} := by
  intro d s k
  exact groupBound_all hf s k d

/-- Corollary F.2 with the fixed-width character test from the adopted transfer estimates. -/
theorem character_group : SpectralGroupSpec.characterGroupStatement.{u,v,w} :=
  character_group_conditional SpectralCharacter.character_test

end

end OrdinaryV89.SpectralGroup
