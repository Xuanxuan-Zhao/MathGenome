import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CExpPull
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit

open Function Set
open Specs.YeChenExp.CPuzzle

namespace YeChenExp

private theorem continuous_f (c : ℂ) : Continuous (f c) :=
  continuous_const.mul Complex.continuous_exp

theorem puzzleBoundaryAt_mono {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ) :
    Monotone (puzzleBoundaryAt c Γ) := by
  intro m n hmn z hz
  change (f c)^[m] z ∈ Γ at hz
  change (f c)^[n] z ∈ Γ
  rw [← Nat.sub_add_cancel hmn, iterate_add_apply]
  exact (hΓ.2.2.2.1.iterate (n - m)) hz

private theorem mem_puzzlePiece {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hz : PuzzlePieceDefined c Γ n z) : z ∈ puzzlePiece c Γ n z :=
  mem_connectedComponentIn hz

private theorem puzzlePiece_subset {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ} :
    puzzlePiece c Γ n z ⊆ (puzzleBoundaryAt c Γ n)ᶜ :=
  connectedComponentIn_subset _ _

private theorem puzzlePiece_eq_of_mem {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z w : ℂ}
    (hw : w ∈ puzzlePiece c Γ n z) : puzzlePiece c Γ n z = puzzlePiece c Γ n w :=
  connectedComponentIn_eq hw

theorem puzzlePiece_nested : puzzlePiece_nested_type := by
  intro c Γ m n z w hΓ hmn h
  obtain ⟨u, hu, hw⟩ := h
  change puzzlePiece c Γ n z ⊆ puzzlePiece c Γ m w
  rw [puzzlePiece_eq_of_mem hu, puzzlePiece_eq_of_mem hw]
  exact connectedComponentIn_mono _ (compl_subset_compl.mpr (puzzleBoundaryAt_mono hΓ hmn))

private theorem puzzlePiece_isOpen {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hΓ : IsClosed Γ) : IsOpen (puzzlePiece c Γ n z) :=
  (hΓ.preimage ((continuous_f c).iterate n)).isOpen_compl.connectedComponentIn

theorem puzzlePiece_mapsTo {c : ℂ} {Γ : Set ℂ} {n k : ℕ} {z : ℂ}
    (hz : PuzzlePieceDefined c Γ (n + k) z) :
    MapsTo ((f c)^[k]) (puzzlePiece c Γ (n + k) z) (puzzlePiece c Γ n ((f c)^[k] z)) := by
  have h₀ : MapsTo ((f c)^[k]) (puzzleBoundaryAt c Γ (n + k))ᶜ
      (puzzleBoundaryAt c Γ n)ᶜ := by
    intro w hw
    change (f c)^[n] ((f c)^[k] w) ∉ Γ
    rw [← iterate_add_apply]
    exact hw
  have hp := (isPreconnected_connectedComponentIn (x := z)
    (F := (puzzleBoundaryAt c Γ (n + k))ᶜ)).image _ ((continuous_f c).iterate k).continuousOn
  exact mapsTo_iff_image_subset.mpr (hp.subset_connectedComponentIn
    (mem_image_of_mem _ (mem_puzzlePiece hz)) ((h₀.mono_left puzzlePiece_subset).image_subset))

private theorem puzzlePiece_pullback {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hz : PuzzlePieceDefined c Γ (n + 1) z) :
    puzzlePiece c Γ (n + 1) z =
      connectedComponentIn (f c ⁻¹' puzzlePiece c Γ n (f c z)) z := by
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_puzzlePiece hz)
      (by
        change MapsTo (f c) (puzzlePiece c Γ (n + 1) z) (puzzlePiece c Γ n (f c z))
        simpa only [iterate_one] using puzzlePiece_mapsTo hz)
  · apply connectedComponentIn_mono
    intro w hw
    have h := puzzlePiece_subset hw
    change (f c)^[n + 1] w ∉ Γ
    rw [iterate_succ_apply]
    exact h

private theorem puzzlePiece_target_defined {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hz : PuzzlePieceDefined c Γ (n + 1) z) : PuzzlePieceDefined c Γ n (f c z) := by
  change (f c)^[n] (f c z) ∉ Γ
  rw [← iterate_succ_apply]
  exact hz

private theorem simplyConnected_of_pair {U V : Set ℂ} {F G : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair U V F G) (hV : IsSimplyConnected V) :
    IsSimplyConnected U := by
  rcases h with ⟨hF, hG, hFV, hGU, hleft, hright⟩
  let e : U ≃ₜ V :=
    { toFun := fun z => ⟨F z, hFV z.2⟩
      invFun := fun z => ⟨G z, hGU z.2⟩
      left_inv := fun z => Subtype.ext (hleft z.2)
      right_inv := fun z => Subtype.ext (hright z.2)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hF.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hG.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _ }
  let _ : SimplyConnectedSpace V := hV
  exact e.toHomotopyEquiv.simplyConnectedSpace

private theorem puzzlePiece_step_of_domain {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}
    (hc : c ≠ 0) (hz : PuzzlePieceDefined c Γ (n + 1) z)
    (hU : IsOpen (puzzlePiece c Γ n (f c z)))
    (hsc : IsSimplyConnected (puzzlePiece c Γ n (f c z)))
    (hpr : puzzlePiece c Γ n (f c z) ≠ univ) :
    let U := puzzlePiece c Γ n (f c z)
    let V := puzzlePiece c Γ (n + 1) z
    (0 ∉ U → ∃ g : ℂ → ℂ, D12Complex.BiholomorphicPair V U (f c) g) ∧
    (0 ∈ U → V = f c ⁻¹' U ∧ IsSimplyConnected V ∧
      PlaneHolomorphicCover V (U \ {0}) (f c)) := by
  dsimp only
  rw [puzzlePiece_pullback hz]
  have hz' : z ∈ f c ⁻¹' puzzlePiece c Γ n (f c z) :=
    mem_puzzlePiece (puzzlePiece_target_defined hz)
  constructor
  · intro h0
    exact f_preimage_biholomorphic hc hU hsc hpr h0 _ hz'
  · intro h0
    obtain ⟨hconn, hsc', hcov⟩ := f_preimage_universal hc hU hsc hpr h0
    change IsConnected (f c ⁻¹' puzzlePiece c Γ n (f c z)) at hconn
    rw [hconn.isPreconnected.connectedComponentIn hz']
    exact ⟨rfl, hsc', hcov⟩

theorem puzzlePiece_domain : puzzlePiece_domain_type := by
  intro c Γ n z hΓ
  have hproper (n : ℕ) (z : ℂ) : puzzlePiece c Γ n z ≠ univ := by
    obtain ⟨w, hw⟩ := hΓ.2.1
    have hw' := puzzleBoundaryAt_mono hΓ (Nat.zero_le n) (show w ∈ puzzleBoundaryAt c Γ 0 from hw)
    intro heq
    exact puzzlePiece_subset (z := z) (heq ▸ mem_univ w) hw'
  intro hz
  refine ⟨⟨⟨z, mem_puzzlePiece hz⟩, puzzlePiece_isOpen hΓ.2.2.1,
    isPreconnected_connectedComponentIn⟩, ?_, hproper n z⟩
  induction n generalizing z with
  | zero => exact hΓ.2.2.2.2.2 _ hz
  | succ n ih =>
    have hsc := ih (puzzlePiece_target_defined hz)
    have hstep := puzzlePiece_step_of_domain hΓ.1 hz (puzzlePiece_isOpen hΓ.2.2.1)
      hsc (hproper n (f c z))
    by_cases h0 : 0 ∈ puzzlePiece c Γ n (f c z)
    · exact (hstep.2 h0).2.1
    · obtain ⟨g, hg⟩ := hstep.1 h0
      exact simplyConnected_of_pair hg hsc

theorem puzzlePiece_step : puzzlePiece_step_type := by
  intro c Γ n z hΓ hz
  obtain ⟨hdom, hsc, hpr⟩ := puzzlePiece_domain hΓ (puzzlePiece_target_defined hz)
  exact puzzlePiece_step_of_domain hΓ.1 hz hdom.2.1 hsc hpr

theorem puzzleAdmissible_iff : puzzleAdmissible_iff_type := by
  intro c Γ x q m
  constructor
  · intro h
    exact h 0 (Nat.zero_le _)
  · intro h i hi
    change (f c)^[m + i] ((f c)^[q - i] x) ∉ Γ
    rw [← iterate_add_apply, Nat.add_assoc, Nat.add_comm i, Nat.sub_add_cancel hi]
    change (f c)^[m] ((f c)^[q - 0] x) ∉ Γ at h
    simpa only [Nat.sub_zero, ← iterate_add_apply] using h

theorem puzzleActive_iff : puzzleActive_iff_type := by
  intro c Γ x q m i hi hd
  constructor
  · intro h
    exact puzzlePiece_eq_of_mem h.2
  · intro h
    refine ⟨hi, ?_⟩
    rw [h]
    have hn : (Specs.YeChenExp.CPuzzleDef.centralPiece c Γ (m + i)).Nonempty := by
      rw [← h]
      exact ⟨_, mem_puzzlePiece hd⟩
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hn)

theorem recurs_centralOrbitAvoids : recurs_centralOrbitAvoids_type := by
  intro c Γ hΓ hr n
  exact orbit_avoids_pullbacks hΓ.2.2.1 hΓ.2.2.2.1 hΓ.2.2.2.2.1
    ((recurs_iff_cluster hΓ.1).mp hr) n

private theorem exists_ne_same_f {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    ∃ w, w ≠ z ∧ f c w = f c z := by
  let p : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hp : p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨z + p, ?_, (f_eq_iff hc _ _).2 ⟨1, by simp [p]⟩⟩
  intro heq
  exact hp (add_left_cancel (heq.trans (add_zero z).symm))

private theorem punctured_image_delete {c : ℂ} (hc : c ≠ 0) (U : Set ℂ) (t : ℂ) :
    f c '' (f c ⁻¹' U \ {t}) = U \ {0} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, f_ne_zero hc z⟩
  · intro hy
    let z := Complex.log (y / c)
    have hz : f c z = y := by
      change c * Complex.exp (Complex.log (y / c)) = y
      rw [Complex.exp_log (div_ne_zero hy.2 hc), mul_comm, div_mul_cancel₀ _ hc]
    by_cases hzt : z = t
    · obtain ⟨w, hw, he⟩ := exists_ne_same_f hc z
      exact ⟨w, ⟨show f c w ∈ U by rw [he, hz]; exact hy.1,
        by simpa only [mem_singleton_iff, ← hzt] using hw⟩, he.trans hz⟩
    · exact ⟨z, ⟨show f c z ∈ U by rw [hz]; exact hy.1, hzt⟩, hz⟩

private theorem lagPoint_step (c x : ℂ) {q j : ℕ} (hj : j < q) :
    f c (lagPoint c x q (j + 1)) = lagPoint c x q j := by
  change f c ((f c)^[q - (j + 1)] x) = (f c)^[q - j] x
  rw [show q - j = (q - (j + 1)) + 1 by omega, iterate_succ_apply']

private theorem lagPiece_step {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m j : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hj : j < q) :
    let U := lagPiece c Γ x q m
    (0 ∉ U j → ∃ g : ℂ → ℂ, D12Complex.BiholomorphicPair (U (j + 1)) (U j) (f c) g) ∧
    (0 ∈ U j → U (j + 1) = f c ⁻¹' U j) := by
  have h := puzzlePiece_step (n := m + j) (z := lagPoint c x q (j + 1)) hΓ
    (by simpa only [Nat.add_assoc] using hadm (j + 1) (by omega))
  dsimp only at h ⊢
  have hmark : Specs.YeChenExp.Exp.f c (lagPoint c x q (j + 1)) = lagPoint c x q j :=
    lagPoint_step c x hj
  rw [hmark] at h
  have heq : puzzlePiece c Γ (m + j + 1) (lagPoint c x q (j + 1)) =
      lagPiece c Γ x q m (j + 1) := by
    rw [Nat.add_assoc]
    rfl
  rw [← heq]
  exact ⟨h.1, fun h0 => (h.2 h0).1⟩

private theorem lagPiece_image_cases {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hiq : i ≤ q)
    {j : ℕ} (hji : j ≤ i) :
    let U := lagPiece c Γ x q m
    ((∀ k ∈ Ico j i, 0 ∉ U k) ∧ (f c)^[i - j] '' U i = U j) ∨
    ∃ k ∈ Ico j i, 0 ∈ U k ∧ (∀ l ∈ Ico j k, 0 ∉ U l) ∧
      a c (k - j) ∈ U j ∧ (f c)^[i - j] '' U i = U j \ {a c (k - j)} := by
  let U := lagPiece c Γ x q m
  change ((∀ k ∈ Ico j i, 0 ∉ U k) ∧ (f c)^[i - j] '' U i = U j) ∨
    ∃ k ∈ Ico j i, 0 ∈ U k ∧ (∀ l ∈ Ico j k, 0 ∉ U l) ∧
      a c (k - j) ∈ U j ∧ (f c)^[i - j] '' U i = U j \ {a c (k - j)}
  generalize hd : i - j = d
  induction d generalizing j with
  | zero =>
    have hEq : j = i := by omega
    subst j
    simp
  | succ d ih =>
    have hj : j < i := by omega
    have ht := ih (j := j + 1) (by omega) (by omega)
    have hstep := lagPiece_step hΓ hadm (show j < q by omega)
    have hiter : (f c)^[d + 1] '' U i = f c '' ((f c)^[d] '' U i) := by
      rw [iterate_succ', image_comp]
    by_cases h0 : 0 ∈ U j
    · right
      refine ⟨j, ⟨le_rfl, hj⟩, h0, by simp, by simpa [a] using h0, ?_⟩
      have hpre : U (j + 1) = f c ⁻¹' U j := hstep.2 h0
      have hdelete (t : ℂ) : f c '' (U (j + 1) \ {t}) = U j \ {0} := by
        rw [hpre, punctured_image_delete hΓ.1]
      simp only [Nat.sub_self, a, iterate_zero, id_eq]
      rw [hiter]
      rcases ht with ⟨_, heq⟩ | ⟨k, _, _, _, _, heq⟩
      · rw [heq]
        have hfull : f c '' U (j + 1) = U j \ {0} := by
          apply Subset.antisymm
          · rw [hpre]
            rintro y ⟨z, hz, rfl⟩
            exact ⟨hz, f_ne_zero hΓ.1 z⟩
          · rw [← hdelete 0]
            exact image_mono sdiff_subset
        exact hfull
      · rw [heq, hdelete]
    · obtain ⟨g, hg⟩ := hstep.1 h0
      rcases hg with ⟨_, _, hmap, hback, hleft, hright⟩
      have hsurj : SurjOn (f c) (U (j + 1)) (U j) :=
        fun _ hy => ⟨g _, hback hy, hright hy⟩
      have hfull := hsurj.image_eq_of_mapsTo hmap
      rcases ht with ⟨hnone, heq⟩ | ⟨k, hk, hk0, hnone, ha, heq⟩
      · left
        refine ⟨fun l hl => ?_, by rw [hiter, heq, hfull]⟩
        by_cases he : l = j
        · subst l
          exact h0
        · exact hnone l ⟨by have := hl.1; omega, hl.2⟩
      · right
        have haeq : a c (k - j) = f c (a c (k - (j + 1))) := by
          change (f c)^[k - j] 0 = f c ((f c)^[k - (j + 1)] 0)
          rw [show k - j = (k - (j + 1)) + 1 by have := hk.1; omega, iterate_succ_apply']
        refine ⟨k, ⟨(Nat.le_succ j).trans hk.1, hk.2⟩, hk0, ?_, haeq ▸ hmap ha, ?_⟩
        · intro l hl
          by_cases he : l = j
          · subst l
            exact h0
          · exact hnone l ⟨by have := hl.1; omega, hl.2⟩
        · rw [hiter, heq, hleft.injOn.image_sdiff_subset (singleton_subset_iff.mpr ha),
            hfull, image_singleton, haeq]

theorem lagPiece_iterate_image : lagPiece_iterate_image_type := by
  intro c Γ x q m i j hΓ hadm hji hiq
  rcases lagPiece_image_cases hΓ hadm hiq hji.le with ⟨hnone, heq⟩ |
    ⟨k, hk, h0, hbefore, ha, heq⟩
  · exact ⟨fun _ => heq, fun l hl hl0 _ => (hnone l hl hl0).elim⟩
  · refine ⟨fun h => (h k hk h0).elim, fun l hl hl0 hlbefore => ?_⟩
    have he : l = k := by
      rcases lt_trichotomy l k with hlt | he | hgt
      · exact (hbefore l ⟨hl.1, hlt⟩ hl0).elim
      · exact he
      · exact (hlbefore k ⟨hk.1, hgt⟩ h0).elim
    subst l
    exact ⟨ha, heq⟩

/-- The lag formula specialized to an arbitrary depth and number of forward steps. -/
theorem puzzlePiece_iterate_image {c : ℂ} {Γ : Set ℂ} {n d : ℕ} {z : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hz : PuzzlePieceDefined c Γ n z) (hd : 0 < d) (hdn : d ≤ n) :
    let U := fun j => puzzlePiece c Γ (n - d + j) ((f c)^[d - j] z)
    ((∀ k < d, 0 ∉ U k) → (f c)^[d] '' puzzlePiece c Γ n z = U 0) ∧
    (∀ k < d, 0 ∈ U k → (∀ l < k, 0 ∉ U l) →
      a c k ∈ U 0 ∧ (f c)^[d] '' puzzlePiece c Γ n z = U 0 \ {a c k}) := by
  have hadm : PuzzleAdmissible c Γ z d (n - d) := by
    intro j hj
    change (f c)^[n - d + j] ((f c)^[d - j] z) ∉ Γ
    rw [← iterate_add_apply, Nat.add_assoc, Nat.add_comm j, Nat.sub_add_cancel hj,
      Nat.sub_add_cancel hdn]
    exact hz
  let U := lagPiece c Γ z d (n - d)
  have hstart : U d = puzzlePiece c Γ n z := by
    change puzzlePiece c Γ (n - d + d) ((f c)^[d - d] z) = puzzlePiece c Γ n z
    rw [Nat.sub_add_cancel hdn, Nat.sub_self, iterate_zero, id_eq]
  have h := lagPiece_iterate_image hΓ hadm hd (le_refl d)
  change ((∀ k ∈ Ico 0 d, 0 ∉ U k) → (f c)^[d - 0] '' U d = U 0) ∧
    (∀ k ∈ Ico 0 d, 0 ∈ U k → (∀ l ∈ Ico 0 k, 0 ∉ U l) →
      a c (k - 0) ∈ U 0 ∧ (f c)^[d - 0] '' U d = U 0 \ {a c (k - 0)}) at h
  simp only [Nat.sub_zero, hstart, mem_Ico, Nat.zero_le, true_and] at h
  exact h

theorem puzzlePiece_compl_nontrivial : puzzlePiece_compl_nontrivial_type := by
  intro c Γ n z hΓ hz
  let U := puzzlePiece c Γ n z
  obtain ⟨_, hsc, hproper⟩ := puzzlePiece_domain hΓ hz
  obtain ⟨p, hp⟩ : Uᶜ.Nonempty := nonempty_compl.mpr hproper
  by_contra h
  have hs : Uᶜ = {p} := not_ne_iff.mp ((nontrivial_iff_ne_singleton hp).not.mp h)
  let e := Homeomorph.addLeft p
  have he : e ⁻¹' U = ({0} : Set ℂ)ᶜ := by
    ext w
    have hm : p + w ∈ Uᶜ ↔ p + w = p := by rw [hs, mem_singleton_iff]
    change p + w ∈ U ↔ w ∉ ({0} : Set ℂ)
    simpa using not_congr hm
  have hsc₀ : IsSimplyConnected (({0} : Set ℂ)ᶜ) :=
    he ▸ e.isSimplyConnected_preimage.mpr hsc
  have hpre : f c ⁻¹' (({0} : Set ℂ)ᶜ) = univ := by
    ext w
    simp [f_ne_zero hΓ.1 w]
  obtain ⟨g, hg⟩ := f_preimage_biholomorphic (U := ({0} : Set ℂ)ᶜ) hΓ.1
    isClosed_singleton.isOpen_compl hsc₀ (by simp) (by simp) 0
    (show f c 0 ≠ 0 from f_ne_zero hΓ.1 0)
  change D12Complex.BiholomorphicPair (connectedComponentIn (f c ⁻¹' ({0} : Set ℂ)ᶜ) 0)
    ({0} : Set ℂ)ᶜ (f c) g at hg
  rw [hpre, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hg
  obtain ⟨w, hw, hfw⟩ := exists_ne_same_f hΓ.1 0
  exact hw (hg.2.2.2.2.1.injOn (mem_univ w) (mem_univ 0) hfw)

/-- In the whole plane the iterate omits at least two points. -/
theorem puzzlePiece_iterate_image_compl_nontrivial {c : ℂ} {Γ : Set ℂ}
    {m k : ℕ} {z : ℂ} (hΓ : PuzzleBoundary c Γ)
    (hz : PuzzlePieceDefined c Γ (m + k) z) :
    ((f c)^[k] '' puzzlePiece c Γ (m + k) z)ᶜ.Nontrivial := by
  have htarget : PuzzlePieceDefined c Γ m ((f c)^[k] z) := by
    change (f c)^[m] ((f c)^[k] z) ∉ Γ
    rw [← iterate_add_apply]
    exact hz
  exact (puzzlePiece_compl_nontrivial hΓ htarget).mono
    (compl_subset_compl.mpr (puzzlePiece_mapsTo hz).image_subset)

end YeChenExp
