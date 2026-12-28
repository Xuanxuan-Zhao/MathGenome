import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LocalIndex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeData
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.OrientationPaths
import Mathlib.Analysis.Calculus.FDeriv.Equiv

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Set Filter Topology Metric
open Specs.FourVolumeAnalysis.AN17.Brouwer (localRules admissibleValue)
variable {n : ℕ} {D : (E n → E n) → Set (E n) → E n → ℤ}

local notation "B" => Metric.ball

private theorem interiorAvoid {U : Set (E n)} (ho : IsOpen U) {x : E n}
    (hx : x ∈ frontier U) : x ∉ U := by
  simpa [ho.interior_eq] using (show x ∉ interior U from hx.2)

private theorem excise (h : localRules D) {F : E n → E n} {U V : Set (E n)} {y : E n}
    (hu : admissibleValue F U y) (hv : IsOpen V) (hs : V ⊆ U)
    (hc : ∀ x ∈ closure U, F x = y → x ∈ V) : D F U y = D F V y := by
  simpa using h.2.2.1 F U y hu 1 (fun _ => V) (fun _ => hv) (fun _ => hs)
    (fun _ _ hn => (hn (Subsingleton.elim _ _)).elim)
    (fun x hx e => ⟨0, hc x hx e⟩)

private theorem agree (h : localRules D) {F G : E n → E n} {U : Set (E n)} {y : E n}
    (hu : admissibleValue F U y) (he : EqOn F G (closure U)) :
    D F U y = D G U y := by
  let H := fun (t : unitInterval) (x : E n) => if t = 0 then F x else G x
  have eq : ∀ t x, x ∈ closure U → H t x = F x := by
    intro t x hx
    unfold H
    split
    · rfl
    · exact (he hx).symm
  have c : ContinuousOn (Function.uncurry H) (univ ×ˢ closure U) :=
    (hu.2.2.1.comp continuous_snd.continuousOn (fun _ hx => hx.2)).congr
      (fun z hz => eq z.1 z.2 hz.2)
  have q := h.2.1 U hu.1 hu.2.1 H (fun _ => y) c continuous_const
    (fun t x hx e => hu.2.2.2 ⟨x, hx, (eq t x (frontier_subset_closure hx)).symm.trans e⟩)
  simpa [H] using q

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private def reflM (i : Fin n) : Mat n :=
  Matrix.diagonal (fun j => if j = i then -1 else 1)

private theorem detM (M : Mat n) : M.toEuclideanLin.det = M.det :=
  LinearMap.det_toLin (standardBasis n) M

private theorem refCoord (i : Fin n) (x : E n) (j : Fin n) :
    (reflM i).toEuclideanLin x j = if j = i then -x j else x j := by
  change (Matrix.diagonal _).mulVec x.ofLp j = _
  rw [Matrix.mulVec_diagonal]
  split <;> simp

private theorem matrixIndex (h : localRules D) (hn : 1 ≤ n) (a : E n)
    (r : ℝ) (hr : 0 < r) (A : E n →L[ℝ] E n) (ha : A.toLinearMap.det ≠ 0) :
    D (fun x => A (x - a)) (B a r) 0 =
      if 0 < A.toLinearMap.det then 1 else
        D ((reflM ⟨0,hn⟩).toEuclideanLin) (B a r) ((reflM ⟨0,hn⟩).toEuclideanLin a) := by
  let M := Matrix.toEuclideanLin.symm A.toLinearMap
  have em : M.toEuclideanLin = A.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have dm : M.det = A.toLinearMap.det := by rw [← detM, em]
  obtain ⟨p,hp⟩ := orientationPaths n hn M (dm ▸ ha)
  let L := fun t => (p t).toEuclideanLin
  let H := fun (t : unitInterval) (x : E n) => L t x - (1 - (t : ℝ)) • L t a
  let y := fun (t : unitInterval) => (t : ℝ) • L t a
  have cL : Continuous (fun t => (L t).toContinuousLinearMap) :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap : Mat n ≃ₗ[ℝ] (E n →L[ℝ] E n)).toLinearMap.continuous_of_finiteDimensional.comp p.continuous)
  have c : Continuous (Function.uncurry H) := by
    change Continuous (fun z : unitInterval × E n =>
      (L z.1).toContinuousLinearMap z.2 - (1 - (z.1 : ℝ)) • (L z.1).toContinuousLinearMap a)
    exact ((cL.comp continuous_fst).clm_apply continuous_snd).sub ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ((cL.comp continuous_fst).clm_apply continuous_const))
  have cy : Continuous y := by
    change Continuous (fun t : unitInterval => (t : ℝ) • (L t).toContinuousLinearMap a)
    fun_prop (disch := assumption)
  have q := h.2.1 (B a r) isOpen_ball isBounded_ball H y c.continuousOn cy
    (by
      intro t x hx e
      have inj : Function.Injective (L t) :=
        ((L t).equivOfDetNeZero (by unfold L; rw [detM]; exact hp t)).injective
      have ex : L t x = L t a := by
        unfold H y at e
        rw [sub_smul, one_smul] at e
        exact sub_eq_iff_eq_add.mp e |>.trans (by abel)
      exact interiorAvoid isOpen_ball hx (inj ex ▸ mem_ball_self hr))
  have one : (1 : Mat n).toEuclideanLin = LinearMap.id := by
    ext x j
    change (1 : Mat n).mulVec x.ofLp j = x j
    simp
  simp [H, y, L, em, dm] at q
  simp only [map_sub]
  split_ifs at q ⊢
  · rw [q, one]
    exact h.1 _ _ isOpen_ball isBounded_ball (mem_ball_self hr)
  · exact q

/-- Excision into a common larger ball permits a moving target along the image
    of the segment joining the two preimages. -/
private theorem transport (h : localRules D) (R : E n →ₗ[ℝ] E n)
    (inj : Function.Injective R) {U V : Set (E n)} (hu : IsOpen U)
    (bu : Bornology.IsBounded U) (hv : IsOpen V) (bv : Bornology.IsBounded V)
    {a b : E n} (ha : a ∈ U) (hb : b ∈ V) :
    D R U (R a) = D R V (R b) := by
  let p := fun t : unitInterval => (1 - (t : ℝ)) • a + (t : ℝ) • b
  have cp : Continuous p := by unfold p; fun_prop
  obtain ⟨r, sub⟩ := ((bu.union bv).union (isCompact_range cp).isBounded).subset_ball 0
  have c := R.continuous_of_finiteDimensional
  have step (W : Set (E n)) (hw : IsOpen W) (hs : W ⊆ U ∪ V) (x : E n) (hx : x ∈ W) :
      D R (B 0 r) (R x) = D R W (R x) := by
    have ss : W ⊆ B 0 r := fun _ hz => sub (Or.inl (hs hz))
    exact excise h ⟨isOpen_ball, isBounded_ball, c.continuousOn, by
      rintro ⟨z,hz,e⟩
      exact interiorAvoid isOpen_ball hz ((inj e).symm ▸ ss hx)⟩ hw ss
      (fun _ _ e => (inj e).symm ▸ hx)
  rw [← step U hu subset_union_left a ha, ← step V hv subset_union_right b hb]
  have q := h.2.1 (B 0 r) isOpen_ball isBounded_ball (fun _ => R) (fun t => R (p t))
    (c.comp continuous_snd).continuousOn (c.comp cp) (by
      intro t x hx e
      exact interiorAvoid isOpen_ball hx ((inj e).symm ▸ sub (Or.inr ⟨t,rfl⟩)))
  simpa [p] using q

private theorem twoParts (h : localRules D) {F : E n → E n} {U V W : Set (E n)} {y : E n}
    (hu : admissibleValue F U y) (hv : IsOpen V) (hw : IsOpen W)
    (sv : V ⊆ U) (sw : W ⊆ U) (hd : Disjoint V W)
    (hc : ∀ x, F x = y → x ∈ V ∨ x ∈ W) :
    D F U y = D F V y + D F W y := by
  rw [h.2.2.1 F U y hu 2 ![V,W]]
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  · intro x _ e
    exact (hc x e).elim (fun hx => ⟨0,hx⟩) (fun hx => ⟨1,hx⟩)

/-- Fold along coordinate i. A target on the positive side has one preimage in
    each half-ball, while a target on the negative side has none. -/
private theorem reflectionIndex (h : localRules D) (i : Fin n) (a : E n)
    (r : ℝ) (hr : 0 < r) :
    D (reflM i).toEuclideanLin (B a r) ((reflM i).toEuclideanLin a) = -1 := by
  let R := (reflM i).toEuclideanLin
  have cR := R.continuous_of_finiteDimensional
  have ri (x : E n) : R x i = -x i := by simp [R, refCoord]
  have rr (x : E n) : R (R x) = x := by
    ext j
    simp only [R, refCoord]
    split <;> simp
  have inj : Function.Injective R := Function.LeftInverse.injective rr
  have ci : Continuous (fun x : E n => x i) := by fun_prop
  let F := fun x : E n => if x i ≤ 0 then R x else x
  have tie (x : E n) (hx : x i = 0) : R x = x := by
    ext j
    by_cases e : j = i
    · subst j; simp [ri,hx]
    · simp [R,refCoord,e]
  have c : Continuous F :=
    continuous_if_le ci continuous_const cR.continuousOn continuous_id.continuousOn tie
  let b : E n := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have bi : b i = 1 := rfl
  let y := fun t : unitInterval => (1 - 2 * (t : ℝ)) • b
  have cy : Continuous y := by unfold y; fun_prop
  obtain ⟨s,hs⟩ := ((isCompact_range cy).isBounded.union
    (isCompact_range (cR.comp cy)).isBounded).subset_ball 0
  let U := B (0 : E n) s
  have roots (x z : E n) (e : F x = z) : x = z ∨ x = R z := by
    unfold F at e
    split at e
    · exact Or.inr (by rw [← e,rr])
    · exact Or.inl e
  have avoid (t : unitInterval) (x : E n) (hx : x ∈ frontier U) (e : F x = y t) : False := by
    apply interiorAvoid isOpen_ball hx
    apply hs
    rcases roots _ _ e with h1|h1
    · exact Or.inl ⟨t,h1.symm⟩
    · exact Or.inr ⟨t,h1.symm⟩
  have hom := h.2.1 U isOpen_ball isBounded_ball (fun _ => F) y
    (c.comp continuous_snd).continuousOn cy avoid
  have y0 : y 0 = b := by simp [y]
  have y1 : y 1 = -b := by norm_num [y]
  rw [y0,y1] at hom
  have none (x : E n) : F x ≠ -b := by
    intro e
    have eq := congrArg (fun z : E n => z i) e
    change F x i = -(b i) at eq
    rw [bi] at eq
    unfold F at eq
    split at eq
    · rw [ri] at eq; linarith
    · linarith
  have zero : D F U b = 0 := by
    rw [hom, ← h.2.2.2 F (-b)]
    exact excise h ⟨isOpen_ball,isBounded_ball,c.continuousOn, by
      rintro ⟨x,_,e⟩; exact none x e⟩ isOpen_empty (empty_subset _)
      (fun x _ e => (none x e).elim)
  have hu : admissibleValue F U b := by
    refine ⟨isOpen_ball,isBounded_ball,c.continuousOn,?_⟩
    rintro ⟨x,hx,e⟩
    exact avoid 0 x hx (e.trans y0.symm)
  let V := U ∩ {x : E n | 0 < x i}
  let W := U ∩ {x : E n | x i < 0}
  have hv : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const ci)
  have hw : IsOpen W := isOpen_ball.inter (isOpen_lt ci continuous_const)
  have v : b ∈ V := ⟨hs (Or.inl ⟨0,y0⟩), show 0 < b i by rw [bi]; norm_num⟩
  have w : R b ∈ W := ⟨hs (Or.inr ⟨0,congrArg R y0⟩), show R b i < 0 by rw [ri,bi]; norm_num⟩
  have bv : Bornology.IsBounded V := hu.2.1.subset inter_subset_left
  have bw : Bornology.IsBounded W := hu.2.1.subset inter_subset_left
  have sum := twoParts h hu hv hw inter_subset_left inter_subset_left
    (disjoint_left.mpr fun x hx hy => lt_asymm (show 0 < x i from hx.2) hy.2)
    (fun x e => (roots x b e).elim (fun eq => Or.inl (eq.symm ▸ v)) (fun eq => Or.inr (eq.symm ▸ w)))
  have pos : D F V b = 1 := by
    rw [← h.1 V b hv bv v]
    symm
    apply agree h ⟨hv,bv,continuous_id.continuousOn,by
      rintro ⟨x,hx,rfl⟩; exact interiorAvoid hv hx v⟩
    intro x hx
    have hx' : 0 ≤ x i := closure_minimal (s := V) (fun z hz => le_of_lt hz.2)
      (isClosed_le continuous_const ci) hx
    change x = F x
    unfold F
    split
    · exact (tie x (le_antisymm ‹_› hx')).symm
    · rfl
  have neg : D R W (R (R b)) = D F W b := by
    rw [rr]
    apply agree h ⟨hw,bw,cR.continuousOn,by
      rintro ⟨x,hx,e⟩
      exact interiorAvoid hw hx ((inj (e.trans (rr b).symm)).symm ▸ w)⟩
    intro x hx
    have hx' : x i ≤ 0 := closure_minimal (s := W) (fun z hz => le_of_lt hz.2)
      (isClosed_le ci continuous_const) hx
    exact (ite_eq_left hx' : F x = R x).symm
  rw [transport h R inj isOpen_ball isBounded_ball hw bw (mem_ball_self hr) w,neg]
  omega

/-- Invertibility makes the Taylor remainder little-o of the linear term. -/
private theorem linearize (h : localRules D) (F : E n → E n) (a : E n)
    (A : E n →L[ℝ] E n) (hc : ∃ U ∈ 𝓝 a, ContinuousOn F U)
    (hf : HasFDerivAt F A a) (ha : A.toLinearMap.det ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ →
      admissibleValue F (B a r) (F a) ∧
      D F (B a r) (F a) = D (fun x => A (x - a)) (B a r) 0 := by
  let L := (A.toLinearMap.equivOfDetNeZero ha).toContinuousLinearEquiv
  let g := fun x => F x - F a - A (x - a)
  have small : g =o[𝓝 a] (fun x => A (x - a)) :=
    hf.isLittleO.trans_isBigO (L.isBigO_comp_rev (fun x => x - a) _)
  obtain ⟨U,hu,cu⟩ := hc
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hu (small.bound (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨δ,hδ,?_⟩
  intro r hr rd
  have ss : closure (B a r) ⊆ B a δ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball rd)
  have cf := cu.mono (show closure (B a r) ⊆ U from fun _ hx => (sub (ss hx)).1)
  let H := fun (t : unitInterval) (x : E n) => F x - (t : ℝ) • (F x - A (x - a))
  let y := fun t : unitInterval => F a - (t : ℝ) • F a
  have c : ContinuousOn (Function.uncurry H) (univ ×ˢ closure (B a r)) := by
    have cs : ContinuousOn (fun z : unitInterval × E n => F z.2) (univ ×ˢ closure (B a r)) :=
      cf.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    exact cs.sub ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
      (cs.sub (A.continuous.comp (continuous_snd.sub continuous_const)).continuousOn))
  have avoid : ∀ t x, x ∈ frontier (B a r) → H t x ≠ y t := by
    intro t x hx e
    have hne : x ≠ a := fun he => interiorAvoid isOpen_ball hx (he.symm ▸ mem_ball_self hr)
    have pos : 0 < ‖A (x - a)‖ := norm_pos_iff.mpr (by
      intro hz
      exact hne (sub_eq_zero.mp (L.injective (hz.trans (map_zero L).symm))))
    have bound : ‖g x‖ ≤ 1/2 * ‖A (x - a)‖ := (sub (ss (frontier_subset_closure hx))).2
    have eq : (1 - (t : ℝ)) • g x = -A (x - a) := by
      unfold H y at e
      unfold g
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      rw [smul_sub] at e
      linear_combination (norm := module) e
    have le : ‖A (x - a)‖ ≤ ‖g x‖ := by
      rw [← norm_neg (A _), ← eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)
    linarith
  have q := h.2.1 (B a r) isOpen_ball isBounded_ball H y c (by unfold y; fun_prop) avoid
  refine ⟨⟨isOpen_ball,isBounded_ball,cf,?_⟩,by simpa [H,y] using q⟩
  rintro ⟨x,hx,e⟩
  exact avoid 0 x hx (by simpa [H,y] using e)

/-- At a regular preimage, the degree axioms force the determinant sign
    on every sufficiently small ball. -/
theorem localIndex {n : ℕ} (hn : 1 ≤ n)
    (D : (E n → E n) → Set (E n) → E n → ℤ) (h : localRules D)
    (F : E n → E n) (a y : E n) (A : E n →L[ℝ] E n)
    (hy : F a = y) (hc : ∃ U ∈ 𝓝 a, ContinuousOn F U)
    (hf : HasFDerivAt F A a) (ha : A.toLinearMap.det ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ →
      admissible F (B a r) y ∧
      D F (B a r) y = if 0 < A.toLinearMap.det then 1 else -1 := by
  subst y
  obtain ⟨δ,hδ,q⟩ := linearize h F a A hc hf ha
  refine ⟨δ,hδ,?_⟩
  intro r hr rd
  obtain ⟨adm,eq⟩ := q r hr rd
  exact ⟨adm, eq.trans (by rw [matrixIndex h hn a r hr A ha, reflectionIndex h _ a r hr])⟩

end FourVolumeAnalysis.AN17.Brouwer
