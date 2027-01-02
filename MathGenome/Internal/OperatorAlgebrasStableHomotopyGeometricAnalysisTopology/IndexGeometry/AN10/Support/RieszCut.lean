import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RieszCut
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.RieszSplitting
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

noncomputable section
namespace IndexGeometry.AN10.Riesz
open ExpandedFA.BanachAlgebra Filter Set
open ContourCalculus HolomorphicHomomorphism HolomorphicSpectralMapping
open scoped Topology
universe u v
variable {A : Type u} [CStarAlgebra A] {b : A}

private lemma ban (A : Type u) [CStarAlgebra A] [Nontrivial A] :
    IsUnitalBanachAlgebra A := ⟨inferInstance, inferInstance, inferInstance⟩

lemma ro : IsOpen right := isOpen_lt continuous_const Complex.continuous_re
lemma lo : IsOpen left := isOpen_lt Complex.continuous_re continuous_const
lemma dop : IsOpen domain := ro.union lo
lemma sep : Disjoint right left := Set.disjoint_left.mpr fun z h k => lt_asymm (show 1/2 < z.re from h) k
lemma sr : EqOn step (fun _ => 1) right := fun _ h => indicator_of_mem h _
lemma sl : EqOn step (fun _ => 0) left :=
  fun _ h => indicator_of_notMem (fun k => Set.disjoint_left.mp sep k h) _
lemma ds : DifferentiableOn ℂ step domain := RieszSplitting.cutoff_differentiable ro lo sr sl

private lemma corner [Nontrivial A] {U V : Set ℂ} {f : ℂ → ℂ}
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hb : spectrum ℂ b ⊆ U ∪ V) (hf : EqOn f (fun _ => 1) U)
    (hk : EqOn f (fun _ => 0) V) (z : ℂ) (hz : z ∉ U) :
    CornerRegular (holomorphicValue A b (U ∪ V) f) b z := by
  classical
  let g := U.indicator (fun w => (z - w)⁻¹)
  have gu : EqOn g (fun w => (z - w)⁻¹) U := fun _ h => indicator_of_mem h _
  have gv : EqOn g (fun _ => 0) V :=
    fun _ h => indicator_of_notMem (fun k => Set.disjoint_left.mp hd k h) _
  have nz : ∀ w ∈ U, z - w ≠ 0 := fun w h => sub_ne_zero.mpr (fun e => hz (e ▸ h))
  have df := RieszSplitting.cutoff_differentiable hu hv hf hk
  have dz : DifferentiableOn ℂ (fun w => z - w) (U ∪ V) :=
    (differentiableOn_const z).sub differentiableOn_id
  have dg : DifferentiableOn ℂ g (U ∪ V) :=
    (differentiableOn_union_iff_of_isOpen hu hv).mpr
      ⟨(((differentiableOn_const z).sub differentiableOn_id).inv nz).congr gu,
       (differentiableOn_const _).congr gv⟩
  let p := holomorphicValue A b (U ∪ V) f
  let x := holomorphicValue A b (U ∪ V) g
  have h := hu.union hv
  have px : p * x = x := by
    rw [← multiplicativity A (ban A) b _ f g h hb df dg]
    apply holomorphicValue_congr (ban A) b h hb
    rintro w (hw|hw)
    · simp [hf hw]
    · simp [gv hw]
  have xp : x * p = x := by
    rw [← multiplicativity A (ban A) b _ g f h hb dg df]
    apply holomorphicValue_congr (ban A) b h hb
    rintro w (hw|hw)
    · simp [hf hw]
    · simp [gv hw]
  have eq : algebraMap ℂ A z - b = holomorphicValue A b (U ∪ V) (fun w => z - w) := by
    change _ = holomorphicValue A b (U ∪ V) (fun w => z - id w)
    rw [holomorphicValue_const_sub (ban A) b h hb differentiableOn_id z]
    exact congrArg (fun y => algebraMap ℂ A z - y) (coordinate A (ban A) b _ h hb).symm
  have zx : (algebraMap ℂ A z - b) * x = p := by
    rw [eq, ← multiplicativity A (ban A) b _ _ g h hb dz dg]
    apply holomorphicValue_congr (ban A) b h hb
    rintro w (hw|hw)
    · simp [hf hw, gu hw, nz w hw]
    · simp [hk hw, gv hw]
  have xz : x * (algebraMap ℂ A z - b) = p := by
    rw [eq, ← multiplicativity A (ban A) b _ g _ h hb dg dz]
    apply holomorphicValue_congr (ban A) b h hb
    rintro w (hw|hw)
    · simp [hf hw, gu hw, nz w hw]
    · simp [hk hw, gv hw]
  have c : Commute b p := commutation A (ban A) b b _ f h hb df (Commute.refl b)
  refine ⟨x, px, xp, ?_, ?_⟩
  · change (z • p - p * b) * x = p
    rw [← c.eq, Algebra.smul_def, ← sub_mul, mul_assoc, px, zx]
  · change x * (z • p - p * b) = p
    rw [show z • p - p * b = p * (algebraMap ℂ A z - b) by
      rw [mul_sub, ← Algebra.commutes, Algebra.smul_def], ← mul_assoc, xp, xz]

private lemma empty_side [Nontrivial A] (hb : Gap b) {U : Set ℂ}
    (ho : IsOpen U) (hs : U ⊆ domain) (hu : spectrum ℂ b ⊆ U)
    {c : ℂ} (hc : EqOn step (fun _ => c) U) : cut b = algebraMap ℂ A c := by
  change holomorphicValue A b domain step = _
  rw [holomorphicValue_restrict (ban A) b dop ho hb hu hs ds,
      holomorphicValue_congr (ban A) b ho hu hc, holomorphicValue_const (ban A) b ho hu]

theorem splitting : Expected.splitting.{u} := by
  intro A _ b hb
  cases subsingleton_or_nontrivial A
  · have reg : ∀ p z, CornerRegular p b z := fun p z =>
      ⟨0, Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩
    exact ⟨Subsingleton.elim .., Subsingleton.elim .., fun z _ => reg _ z,
      fun z _ => reg _ z, fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩
  refine ⟨?_, commutation A (ban A) b b domain step dop hb ds (Commute.refl b),
    corner ro lo sep hb sr sl, ?_, ?_, ?_⟩
  · change holomorphicValue A b domain step * holomorphicValue A b domain step = _
    rw [← multiplicativity A (ban A) b domain step step dop hb ds ds]
    apply holomorphicValue_congr (ban A) b dop hb (g := step)
    rintro w (hw|hw)
    · simp [sr hw]
    · simp [sl hw]
  · have eq : 1 - cut b = holomorphicValue A b (left ∪ right) (fun w => 1 - step w) := by
      erw [union_comm, holomorphicValue_const_sub (ban A) b dop hb ds, map_one]
      rfl
    rw [eq]
    apply corner lo ro sep.symm
    · rw [union_comm]; exact hb
    · intro z hz; simp [sl hz]
    · intro z hz; simp [sr hz]
  · intro h
    simpa using empty_side hb lo subset_union_right
      (fun _ hz => (hb hz).resolve_left (Set.disjoint_left.mp h hz)) sl
  · intro h
    simpa using empty_side hb ro subset_union_left
      (fun _ hz => (hb hz).resolve_right (Set.disjoint_left.mp h hz)) sr

theorem deformation : Expected.deformation.{u} := by
  intro A _ b hb s hs
  cases subsingleton_or_nontrivial A
  · intro z hz
    have all : ∀ x : A, IsUnit x := fun x => by rw [Subsingleton.elim x 1]; exact isUnit_one
    exact False.elim (hz (all _))
  let f := fun z : ℂ => (1 - (s : ℂ)) * id z + s * step z
  have df : DifferentiableOn ℂ f domain :=
    ((differentiableOn_const _).mul differentiableOn_id).add ((differentiableOn_const _).mul ds)
  have he : holomorphicValue A b domain f = ((1 : ℂ) - s) • b + (s : ℂ) • cut b := by
    unfold f
    exact (scalar_linearity A (ban A) b domain id step (1-s) s dop hb differentiableOn_id ds).trans
      (congrArg (fun y : A => ((1 : ℂ)-s) • y + (s : ℂ) • cut b)
        (coordinate A (ban A) b domain dop hb))
  rw [← he]
  have hm : spectrum ℂ (holomorphicValue A b domain f) = f '' spectrum ℂ b :=
    spectral_mapping A (ban A) b domain f dop hb df
  unfold Gap
  rw [hm]
  rintro _ ⟨w, hw, rfl⟩
  rcases hb hw with h|h
  · left
    change 1/2 < (f w).re
    simp [f, sr h]
    change 1/2 < w.re at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h.le), hs.1]
  · right
    change (f w).re < 1/2
    simp [f, sl h]
    change w.re < 1/2 at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h.le), hs.1]

lemma spectrum_near {U : Set ℂ} (ho : IsOpen U) (hu : spectrum ℂ b ⊆ U) :
    ∀ᶠ a in 𝓝 b, spectrum ℂ a ⊆ U := by
  cases subsingleton_or_nontrivial A
  · have all : ∀ x : A, IsUnit x := fun x => by rw [Subsingleton.elim x 1]; exact isUnit_one
    exact Eventually.of_forall fun a z hz => False.elim (hz (all _))
  let K := Metric.closedBall (0 : ℂ) (‖b‖ + 1) \ U
  have hk : IsCompact K := (isCompact_closedBall _ _).diff ho
  have hn : IsOpen {p : A × ℂ | IsUnit (algebraMap ℂ A p.2 - p.1)} :=
    Units.isOpen.preimage (((continuous_algebraMap ℂ A).comp continuous_snd).sub continuous_fst)
  have hp : ({b} : Set A) ×ˢ K ⊆ {p : A × ℂ | IsUnit (algebraMap ℂ A p.2 - p.1)} := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    change a = b at ha
    subst a
    exact not_not.mp (show z ∉ spectrum ℂ b from fun h => hz.2 (hu h))
  obtain ⟨W,V,hw,_,hW,hV,h⟩ := generalized_tube_lemma isCompact_singleton hk hn hp
  filter_upwards [hw.mem_nhds (hW (mem_singleton b)),
    (isOpen_lt continuous_norm (continuous_const (y := ‖b‖ + 1))).mem_nhds
      (show ‖b‖ < ‖b‖ + 1 by linarith)] with a ha hn'
  intro z hz
  by_contra he
  have hzK : z ∈ K := ⟨Metric.closedBall_subset_closedBall
    (show ‖a‖ < ‖b‖ + 1 from hn').le (spectrum.subset_closedBall_norm a hz), he⟩
  exact hz (h (show (a,z) ∈ W ×ˢ V from ⟨ha,hV hzK⟩))

lemma formula (hb : Gap b) {Γ : Cycle} (h : Γ.Admissible (spectrum ℂ b) domain) :
    cut b = Spec.ContourValueValue A Γ b step := by
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  exact holomorphic_formula A (ban A) b domain step dop hb ds Γ h

theorem persistence : Expected.persistence.{u} := by
  intro A _ b Γ hb h
  obtain ⟨V,ho,hs,hd,hw⟩ := h.2.2.1
  filter_upwards [spectrum_near dop hb, spectrum_near ho hs] with a ha hv
  have he : Γ.Admissible (spectrum ℂ a) domain :=
    ⟨fun z hz => ⟨(h.1 hz).1, fun k => Set.disjoint_left.mp hd (hv k) hz⟩,
     h.2.1, ⟨V,ho,hv,hd,hw⟩, h.2.2.2⟩
  exact ⟨ha, he, formula ha he⟩

private lemma contour_cont (Γ : Cycle) {W : Set A}
    (hw : ∀ a ∈ W, Γ.Admissible (spectrum ℂ a) domain) :
    ContinuousOn (fun a => Spec.ContourValueValue A Γ a step) W := by
  let F := fun (a : A) (z : ℂ) => step z • Ring.inverse (algebraMap ℂ A z - a)
  have hf : ContinuousOn F.uncurry (W ×ˢ Γ.trace) := by
    have hstep : ContinuousOn (fun p : A × ℂ => step p.2) (W ×ˢ Γ.trace) :=
      ds.continuousOn.comp continuous_snd.continuousOn
        (fun p hp => ((hw p.1 hp.1).1 hp.2).1)
    apply hstep.smul
    intro p hp
    have hu : IsUnit (algebraMap ℂ A p.2 - p.1) :=
      not_not.mp (show p.2 ∉ spectrum ℂ p.1 from ((hw p.1 hp.1).1 hp.2).2)
    have hc : ContinuousAt Ring.inverse (algebraMap ℂ A p.2 - p.1) :=
      NormedRing.inverse_continuousAt hu.unit
    exact (hc.comp (f := fun q : A × ℂ => algebraMap ℂ A q.2 - q.1)
      (((continuous_algebraMap ℂ A).comp continuous_snd).sub continuous_fst).continuousAt).continuousWithinAt
  have hi : ContinuousOn (fun a => cycleIntegral Γ (F a)) W := by
    unfold cycleIntegral
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_vector_intervalIntegral
    have hp : ContinuousOn (fun q : A × ℝ => (Γ.arc i).path q.2) (W ×ˢ Icc 0 1) :=
      (Γ.arc i).continuousOn_path.comp continuous_snd.continuousOn (fun q h => h.2)
    have hv : ContinuousOn (fun q : A × ℝ => (Γ.arc i).velocity q.2) (W ×ˢ Icc 0 1) :=
      (Γ.arc i).continuousOn_velocity.comp continuous_snd.continuousOn (fun q h => h.2)
    exact hv.smul (hf.comp (continuous_fst.continuousOn.prodMk hp)
      (fun q h => ⟨h.1, Γ.path_mem_trace i h.2⟩))
  exact continuousOn_const.smul hi

theorem continuity : Expected.continuity.{u} := by
  intro A _ b hb
  obtain ⟨Γ,hΓ⟩ := admissible_cycles_exist (spectrum ℂ b) domain (spectrum.isCompact b) dop hb
  have he := persistence A b Γ hb hΓ
  obtain ⟨W,hs,ho,hw⟩ := mem_nhds_iff.mp he
  have hc := contour_cont Γ (W := W) (fun a ha => (hs ha).2.1)
  exact ((hc.congr (fun a ha => (hs ha).2.2)).continuousAt
    (ho.mem_nhds hw)).continuousWithinAt

private lemma resolvent_map {B : Type v} [CStarAlgebra B] {a : A} {d : B}
    (L : A →L[ℂ] B) (h : ∀ x, L (a * x) = d * L x) (z : ℂ)
    (ha : IsUnit (algebraMap ℂ A z - a)) (hd : IsUnit (algebraMap ℂ B z - d)) :
    L (algebraResolvent ℂ A a z) = algebraResolvent ℂ B d z * L 1 := by
  have eq (x : A) : L ((algebraMap ℂ A z - a) * x) =
      (algebraMap ℂ B z - d) * L x := by
    rw [sub_mul, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def, map_sub, map_smul, h]
  change L (Ring.inverse _) = Ring.inverse (algebraMap ℂ B z - d) * L 1
  have e := eq (Ring.inverse (algebraMap ℂ A z - a))
  rw [Ring.mul_inverse_cancel _ ha] at e
  rw [e, ← mul_assoc, Ring.inverse_mul_cancel _ hd, one_mul]

theorem blocks : Expected.blocks.{u,v} := by
  intro A _ B _ a b L ha hb h
  obtain ⟨Γ,hΓ⟩ := admissible_cycles_exist (spectrum ℂ a ∪ spectrum ℂ b) domain
    ((spectrum.isCompact a).union (spectrum.isCompact b)) dop (union_subset ha hb)
  have h₁ := admissible_mono_compact hΓ subset_union_left
  have h₂ := admissible_mono_compact hΓ subset_union_right
  rw [formula ha h₁, formula hb h₂]
  have hc := ds.continuousOn.mono (show Γ.trace ⊆ domain from fun _ h => (hΓ.1 h).1)
  have ca := contour_integrand_continuous Γ a (fun _ hz => not_not.mp ((h₁.1 hz).2)) hc
  have cb := contour_integrand_continuous Γ b (fun _ hz => not_not.mp ((h₂.1 hz).2)) hc
  let R := (ContinuousLinearMap.mul ℂ B).flip (L 1)
  change L (Spec.ContourValueValue A Γ a step) = R (Spec.ContourValueValue B Γ b step)
  unfold Spec.ContourValueValue
  rw [map_smul, map_smul]
  congr 1
  erw [map_cycleIntegral Γ L ca, map_cycleIntegral Γ R cb]
  apply cycleIntegral_congr
  intro z hz
  dsimp only
  rw [map_smul, map_smul]
  exact congrArg (fun y : B => step z • y)
    (resolvent_map L h z (not_not.mp ((h₁.1 hz).2)) (not_not.mp ((h₂.1 hz).2)))

section Matrices
variable {n : Type} [Fintype n]
open scoped ComplexOrder

def insertBlock (p : A) : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n A := by
  let e : Matrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ := CStarMatrix.ofMatrixₗ
  letI : FiniteDimensional ℂ (CStarMatrix n n ℂ) :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  exact LinearMap.toContinuousLinearMap (CStarMatrix.mapₗ (LinearMap.toSpanSingleton ℂ A p))

lemma insert_apply (p : A) (x : CStarMatrix n n ℂ) (i j : n) :
    insertBlock p x i j = x i j • p := rfl

lemma insert_mul (p q : A) (x y : CStarMatrix n n ℂ) :
    insertBlock p x * insertBlock q y = insertBlock (p * q) (x * y) := by
  apply CStarMatrix.ext
  intro i j
  simp only [CStarMatrix.mul_apply, insert_apply, Finset.sum_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  simp only [mul_comm (y _ _) (x _ _)]

lemma insert_zero (x : CStarMatrix n n ℂ) : insertBlock (0 : A) x = 0 := by
  apply CStarMatrix.ext
  intro i j
  simp [insert_apply]

variable [DecidableEq n]
lemma insert_units (p : A) :
    insertBlock p (1 : CStarMatrix n n ℂ) + insertBlock (1-p) 1 = 1 := by
  apply CStarMatrix.ext
  intro i j
  by_cases h : i = j <;> simp [insert_apply, CStarMatrix.one_apply, h]

variable [PartialOrder A] [StarOrderedRing A]
theorem scalar_blocks (p : A) (hp : p * p = p) (x y : CStarMatrix n n ℂ)
    (hx : Gap x) (hy : Gap y) :
    Gap (insertBlock p x + insertBlock (1-p) y) ∧
    cut (insertBlock p x + insertBlock (1-p) y) =
      insertBlock p (cut x) + insertBlock (1-p) (cut y) := by
  have pq : p * (1-p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have qp : (1-p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have qq : (1-p) * (1-p) = 1-p := by rw [sub_mul, one_mul, pq, sub_zero]
  let b := insertBlock p x + insertBlock (1-p) y
  have hb : Gap b := by
    intro z hz
    by_contra hn
    have unit {w : CStarMatrix n n ℂ} (hw : Gap w) :
        IsUnit (algebraMap ℂ _ z - w) := not_not.mp (fun h => hn (hw h))
    obtain ⟨r,hr,hr'⟩ := isUnit_iff_exists.mp (unit hx)
    obtain ⟨s,hs,hs'⟩ := isUnit_iff_exists.mp (unit hy)
    apply hz
    have he : algebraMap ℂ _ z - b =
        insertBlock p (algebraMap ℂ _ z - x) + insertBlock (1-p) (algebraMap ℂ _ z - y) := by
      rw [map_sub, map_sub, ← add_sub_add_comm, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, map_smul, map_smul, ← smul_add, insert_units]
    change IsUnit (algebraMap ℂ _ z - b)
    rw [he]
    apply isUnit_iff_exists.mpr
    refine ⟨insertBlock p r + insertBlock (1-p) s, ?_, ?_⟩ <;>
      simp only [add_mul, mul_add, insert_mul, pq, qp, qq, hp, insert_zero,
        hr, hr', hs, hs', zero_add, add_zero, insert_units]
  have ex := blocks _ _ x b (insertBlock p) hx hb (by
    intro a
    simp only [b, add_mul, insert_mul, hp, qp, insert_zero, add_zero])
  have ey := blocks _ _ y b (insertBlock (1-p)) hy hb (by
    intro a
    simp only [b, add_mul, insert_mul, pq, qq, insert_zero, zero_add])
  refine ⟨hb, ?_⟩
  rw [ex, ey, ← mul_add, insert_units, mul_one]
end Matrices
end IndexGeometry.AN10.Riesz
