import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Kaplansky
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.KaplanskySelf
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StrongUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.ApproximateIdentity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star.Spec Filter Topology
open private strong both joint from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "B" => Operator H
private abbrev DoubleH (H : Type u) [NormedAddCommGroup H] := PiLp 2 (fun _ : Bool => H)
local notation "D" => DoubleH H
local notation "E" => Operator D
open ContinuousLinearMap
private def P (i : Bool) : D →L[ℂ] H := PiLp.proj 2 _ i
private def J (i : Bool) : H →L[ℂ] D := ContinuousLinearMap.adjoint (P i)
private lemma Japp (i : Bool) (x : H) : J i x = (PiLp.single 2 i x : D) := by
  apply ext_inner_right ℂ
  intro y
  rw [J, adjoint_inner_left, PiLp.inner_apply]
  change inner ℂ x (y i) = _
  cases i <;> simp [PiLp.single_apply]

private def entry (i j : Bool) (X : E) : B := P i ∘L X ∘L J j
private def block (i j : Bool) (x : B) : E := J i ∘L x ∘L P j

private lemma estar (i j : Bool) (X : E) : star (entry i j X) = entry j i (star X) := by
  simp only [entry, J, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

private lemma bstar (i j : Bool) (x : B) : star (block i j x) = block j i (star x) := by
  simp only [block, J, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

private lemma splitVec (x : D) : J true (x true) + J false (x false) = x := by
  ext i
  cases i <;> simp [Japp]

private lemma emul (i j : Bool) (X Y : E) :
    entry i j (X * Y) = entry i true X * entry true j Y + entry i false X * entry false j Y := by
  ext x
  change (X (Y (J j x))) i = (X (J true ((Y (J j x)) true))) i +
    (X (J false ((Y (J j x)) false))) i
  rw [← PiLp.add_apply, ← map_add, splitVec]

private def matrices (A : StarSubalgebra ℂ B) : StarSubalgebra ℂ E where
  carrier := {X | ∀ i j, entry i j X ∈ A}
  add_mem' := by
    intro X Y h k i j
    exact A.add_mem (h i j) (k i j)
  mul_mem' := by
    intro X Y h k i j
    rw [emul]
    exact A.add_mem (A.mul_mem (h _ _) (k _ _)) (A.mul_mem (h _ _) (k _ _))
  algebraMap_mem' := by
    intro r i j
    have he : entry i j (algebraMap ℂ E r) = if i = j then algebraMap ℂ B r else 0 := by
      ext x
      by_cases h : i = j <;> simp [h, entry, Algebra.algebraMap_eq_smul_one, Japp, P]
    rw [he]
    split
    · exact A.algebraMap_mem _
    · exact A.zero_mem
  star_mem' := by
    intro X h i j
    rw [← estar]
    exact A.star_mem' (h _ _)

private lemma blockMem (A : StarSubalgebra ℂ B) (i j : Bool) {x : B} (hx : x ∈ A) :
    block i j x ∈ matrices A := by
  intro k l
  have he : entry k l (block i j x) = if k = i ∧ j = l then x else 0 := by
    ext y
    change (J i (x ((J l y) j))) k = _
    simp only [Japp]
    split_ifs <;> simp_all
  rw [he]
  split
  · exact hx
  · exact A.zero_mem

private lemma closedMatrices (A : StarSubalgebra ℂ B) (h : IsClosed (A : Set B)) :
    IsClosed (matrices A : Set E) := by
  change IsClosed {X : E | ∀ i j, entry i j X ∈ A}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => h.preimage ?_
  exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

private lemma approxFilter {α : Type*} {t : TopologicalSpace α} {s : Set α} {x : α}
    (h : x ∈ @closure _ t s) :
    ∃ l : Filter α, l.NeBot ∧ (∀ᶠ y in l, y ∈ s) ∧ Tendsto id l (@nhds _ t x) :=
  ⟨𝓝[s] x, mem_closure_iff_nhdsWithin_neBot.mp h, eventually_mem_nhdsWithin,
    tendsto_id.mono_left nhdsWithin_le_nhds⟩

private lemma closedByLimit {α ι : Type*} {t : TopologicalSpace α} {s : Set α} {x : α}
    {l : Filter ι} [l.NeBot] {f : ι → α} (h : Tendsto f l (@nhds _ t x))
    (hm : ∀ᶠ i in l, f i ∈ s) : x ∈ @closure _ t s :=
  mem_closure_of_tendsto h hm

private lemma mapLim {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (a : H →L[ℂ] K) (b : K →L[ℂ] H) {l : Filter B} {x : B}
    (ht : Tendsto id l (@nhds _ (sot H) x)) :
    Tendsto (fun y : B => a ∘L y ∘L b) l (@nhds _ (sot K) (a ∘L x ∘L b)) := by
  apply strong.mpr
  intro v
  exact (a.continuous.tendsto _).comp (strong.mp ht (b v))

private lemma blockLim {l : Filter B} {x : B} (ht : Tendsto id l (@nhds _ (sot H) x))
    (i j : Bool) : Tendsto (block i j) l (@nhds _ (sot D) (block i j x)) :=
  mapLim (H := H) (K := D) (J (H := H) i) (P (H := H) j) ht

private lemma blockBicom (A : StarSubalgebra ℂ B) (i j : Bool) {x : B}
    (hx : x ∈ Set.centralizer (Set.centralizer (A : Set B))) :
    block i j x ∈ Set.centralizer (Set.centralizer (matrices A : Set E)) := by
  obtain ⟨l, hl, hm, ht⟩ := approxFilter ((double_commutant H A).1.subset hx)
  apply (double_commutant D (matrices A)).1.symm.subset
  exact closedByLimit (blockLim ht i j) (hm.mono fun y h => blockMem A i j h)

private lemma starCentral {s : Set B} (hs : ∀ x ∈ s, star x ∈ s) :
    ∀ x ∈ Set.centralizer s, star x ∈ Set.centralizer s := by
  intro x hx y hy
  simpa only [star_mul, star_star] using congrArg star (hx _ (hs y hy)).symm

private def dilation (x : B) : E := block true false x + block false true (star x)

private lemma dilTrue (x : B) (v : D) : dilation x v true = x (v false) := by
  simp [dilation, block, Japp, P]
private lemma dilFalse (x : B) (v : D) : dilation x v false = star x (v true) := by
  simp [dilation, block, Japp, P]

private lemma dilNorm (x : B) (h : ‖x‖ ≤ 1) : ‖dilation x‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, Fintype.sum_bool,
    dilTrue, dilFalse, add_comm]
  apply add_le_add
  · have hs : ‖star x‖ ≤ 1 := by simpa using h
    gcongr
    simpa using (star x).le_of_opNorm_le hs (v true)
  · gcongr
    simpa using x.le_of_opNorm_le h (v false)

private lemma entryNorm (X : E) (h : ‖X‖ ≤ 1) : ‖entry true false X‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  exact (PiLp.norm_apply_le (X (J false x)) true).trans
    ((X.le_of_opNorm_le h _).trans (by rw [Japp, PiLp.norm_single]))


private lemma entryLim {l : Filter E} {X : E} (h : Tendsto id l (@nhds _ (sot D) X))
    (i j : Bool) : Tendsto (entry i j) l (@nhds _ (sot H) (entry i j X)) := by
  apply strong.mpr
  intro v
  exact ((P i).continuous.tendsto _).comp (strong.mp h (J j v))

set_option maxHeartbeats 900000 in
private lemma unitalDensity (A : StarSubalgebra ℂ B) (hA : IsClosed (A : Set B)) :
    Spec.contractionDensity (A : Set B) := by
  intro x hx hn
  refine ⟨fun hp => KaplanskySelf.positiveDensity H A hA x hx hp hn,
    fun hs => KaplanskySelf.selfAdjointDensity H A hA x hx hs hn, ?_⟩
  have hs : IsSelfAdjoint (dilation x) := by
    unfold IsSelfAdjoint dilation
    rw [star_add, bstar, bstar, star_star, add_comm]
  have hm : dilation x ∈ Set.centralizer (Set.centralizer (matrices A : Set E)) :=
    Set.add_mem_centralizer (blockBicom A _ _ hx)
      (blockBicom A _ _ (starCentral (starCentral (fun _ h => A.star_mem' h)) x hx))
  obtain ⟨l, hl, ha, ht⟩ := approxFilter (KaplanskySelf.selfAdjointDensity D
    (matrices A) (closedMatrices A hA) _ hm hs (dilNorm x hn))
  have he : entry true false (dilation x) = x := by
    ext y
    change dilation x (J false y) true = x y
    rw [dilTrue, Japp, PiLp.single_eq_same]
  refine closedByLimit (l := l) (f := entry true false) ((both (sot H)).mpr ⟨?_, ?_⟩) ?_
  · exact he ▸ entryLim ht true false
  · have he' : entry false true (dilation x) = star x := by
      exact ((estar true false (dilation x)).trans (congrArg (entry false true) hs.star_eq)).symm.trans (congrArg star he)
    have h := entryLim ht false true
    rw [he'] at h
    apply h.congr'
    filter_upwards [ha] with Y hY
    rw [estar, hY.2.1.star_eq]
  · exact ha.mono fun Y hY => ⟨hY.1 true false, entryNorm Y hY.2.2⟩

private lemma strongApprox (A : NonUnitalStarSubalgebra ℂ B) (hA : IsClosed (A : Set B))
    (hd : Dense (Submodule.span ℂ {y : H | ∃ (a : B), a ∈ A ∧ ∃ x : H, a x = y} : Set H)) :
    ∃ (ι : Type u) (l : Filter ι) (e : ι → B), l.NeBot ∧
      (∀ i, e i ∈ A ∧ IsSelfAdjoint (e i) ∧ ‖e i‖ ≤ 1) ∧
      Tendsto e l (@nhds _ (sot H) 1) := by
  let I : ClosedTwoSidedIdeal A :=
    { toSubmodule := ⊤
      isClosed := isClosed_univ
      isTwoSided := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩ }
  obtain ⟨ι, hi, hn, hi', e, he⟩ := (C02.ideals_and_approximate_identities A I).2
  let π : Representation A H := NonUnitalStarSubalgebraClass.subtype A
  have hπ : Nondegenerate A H π := by
    apply hd.mono
    apply Submodule.span_mono
    rintro _ ⟨a, ha, x, rfl⟩
    exact ⟨⟨a, ha⟩, x, rfl⟩
  refine ⟨ι, atTop, fun i => π (e i), inferInstance, fun i =>
    ⟨(e i).property, ?_, (he.1 i).2.2⟩, strong.mpr ?_⟩
  · obtain ⟨a, ha⟩ := (C02.Positivity.starSquare A _).mp (he.1 i).2.1
    change IsSelfAdjoint (π (e i))
    rw [ha, map_mul, map_star]
    unfold IsSelfAdjoint
    rw [star_mul, star_star]
  · exact StrongUnit.strongConvergence A H π hπ ι e he

private def unitAlg (A : NonUnitalStarSubalgebra ℂ B) : StarSubalgebra ℂ B :=
  (StarAlgebra.adjoin ℂ (A : Set B)).topologicalClosure

private lemma sandwichMem (A : NonUnitalStarSubalgebra ℂ B) (hA : IsClosed (A : Set B))
    {e x : B} (he : e ∈ A) (hx : x ∈ unitAlg A) : e * x * e ∈ A := by
  apply A.mul_mem _ he
  have hs : (StarAlgebra.adjoin ℂ (A : Set B) : Set B) ⊆
      (fun y => e * y) ⁻¹' (A : Set B) := by
    intro y hy
    change y ∈ (StarAlgebra.adjoin ℂ (A : Set B)).toSubalgebra.toSubmodule at hy
    rw [StarAlgebra.adjoin_nonUnitalStarSubalgebra_eq_span] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    change e * (r • (1 : B) + b) ∈ A
    rw [mul_add, mul_smul_comm, mul_one]
    exact A.add_mem (A.smul_mem r he) (A.mul_mem he hb)
  exact closure_minimal hs (hA.preimage (continuous_const.mul continuous_id)) hx

private lemma sandwichLim {ι : Type u} {l : Filter ι} {e : ι → B}
    (hn : ∀ i, ‖e i‖ ≤ 1) (ht : Tendsto e l (@nhds _ (sot H) 1)) (x : B) :
    Tendsto (fun i => e i * x * e i) l (@nhds _ (sot H) x) := by
  have h : Tendsto (fun _ : ι => x) l (@nhds _ (sot H) x) := strong.mpr fun _ => tendsto_const_nhds
  have h' := joint (C := ‖x‖) (.of_forall fun _ => le_rfl) h ht
  have h'' := joint (.of_forall hn) ht h'
  simpa only [one_mul, mul_one, mul_assoc] using h''

private lemma closeTwice {α : Type*} {t : TopologicalSpace α} {s r : Set α} {x : α}
    (h : x ∈ @closure _ t s) (hs : ∀ y ∈ s, y ∈ @closure _ t r) :
    x ∈ @closure _ t r :=
  closure_minimal (fun y hy => hs y hy) isClosed_closure h

theorem kaplansky : Spec.kaplansky.{u} := by
  intro H _ _ _
  refine ⟨unitalDensity, ?_⟩
  intro A hA hd x hx hn
  have sub : (A : Set (Operator H)) ⊆ (unitAlg A : Set (Operator H)) :=
    fun _ ha => subset_closure (StarAlgebra.subset_adjoin ℂ (A : Set (Operator H)) ha)
  obtain ⟨hp, hs, hb⟩ := unitalDensity (unitAlg A) isClosed_closure x
    (Set.centralizer_subset (Set.centralizer_subset sub) hx) hn
  obtain ⟨ι, l, e, hl, he, ht⟩ := strongApprox A hA hd
  have hm (y : (Operator H)) (hy : y ∈ unitAlg A) (i : ι) : e i * y * e i ∈ A :=
    sandwichMem A hA (he i).1 hy
  have bound (y : (Operator H)) (hy : ‖y‖ ≤ 1) (i : ι) : ‖e i * y * e i‖ ≤ 1 := by
    have h := (he i).2.2
    calc
      _ ≤ ‖e i * y‖ * ‖e i‖ := norm_mul_le _ _
      _ ≤ (‖e i‖ * ‖y‖) * ‖e i‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have lim := sandwichLim (fun i => (he i).2.2) ht
  have adj (y : (Operator H)) (i : ι) : star (e i * y * e i) = e i * star y * e i := by
    rw [star_mul, star_mul, (he i).2.1.star_eq, mul_assoc]
  refine ⟨fun h => closeTwice (hp h) ?_, fun h => closeTwice (hs h) ?_, closeTwice hb ?_⟩
  · rintro y ⟨hy, hpy, hny⟩
    refine closedByLimit (lim y) (.of_forall fun i => ⟨hm y hy i, ?_, bound y hny i⟩)
    obtain ⟨z, hz⟩ := (C02.Positivity.starSquare (Operator H) y).mp hpy
    apply (C02.Positivity.starSquare (Operator H) _).mpr
    exact ⟨z * e i, by rw [hz, star_mul, (he i).2.1.star_eq]; simp only [mul_assoc]⟩
  · rintro y ⟨hy, hsy, hny⟩
    refine closedByLimit (lim y) (.of_forall fun i => ⟨hm y hy i, ?_, bound y hny i⟩)
    exact (adj y i).trans (by rw [hsy.star_eq])
  · rintro y ⟨hy, hny⟩
    refine closedByLimit (l := l) (f := fun i => e i * y * e i)
      ((both (sot H)).mpr ⟨lim y, ?_⟩) (.of_forall fun i => ⟨hm y hy i, bound y hny i⟩)
    exact (lim (star y)).congr' (.of_forall fun i => (adj y i).symm)

end IndexGeometry.AN10.C05


