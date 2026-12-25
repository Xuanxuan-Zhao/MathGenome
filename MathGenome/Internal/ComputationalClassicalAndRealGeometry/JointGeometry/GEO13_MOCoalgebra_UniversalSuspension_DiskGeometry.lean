import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension_DiskGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_BundleGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomIso
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory
open scoped unitInterval Topology
open JointGeometry.UniversalBundle JointGeometry.MO.Specs
open JointGeometry.UniversalClassifying (universalVector)
open JointGeometry.BO.BundleGeometry (continuous_universalVector continuous_universalTotal_of_coordinates)
open JointGeometry.MOClasses.Specs (pointPair stageZeroDisk)
open JointGeometry.Homology.Specs (Pair)

namespace JointGeometry.MOCoalgebra.DiskGeometry

abbrev diskProjection := Specs.diskProjection
abbrev universalDiskPair := Specs.universalDiskPair
abbrev diskCylinderPair := Specs.diskCylinderPair
abbrev universalDiskCollapse := Specs.universalDiskCollapse

open private stabilizeUniversalDisk stabilizeDisk_boundary_iff continuous_lineParameter
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private continuousLimit_iff continuousBlockDisk
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem continuous_stabilizeDisk_product (n N : ℕ) :
    Continuous (fun p : LineDisk × Disk n (Fin N) => stabilizeDisk n N p.1 p.2) := by
  have hLine : Continuous lineDisk := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.prodMk (continuous_pi fun _ => continuous_subtype_val)
  have h := (@continuousBlockDisk 1 n (Fin 1) (Fin N) _ _).comp
    ((hLine.comp (continuous_fst : Continuous (Prod.fst : LineDisk × Disk n (Fin N) → _))).prodMk
      continuous_snd)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    exact ((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp h))))).matrix_elem
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  · exact continuous_pi fun i => (continuous_apply (finSumFinEquiv.symm i)).comp
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp h)))

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_stageStabilization (n N : ℕ) :
    Continuous (fun z : I × Disk n (Fin N) =>
      ofStage (includeDisk (n + 1)) (1 + N) (stabilizeDisk n N (lineParameter z.1) z.2)) := by
  let stage : Disk (n + 1) (Fin (1 + N)) → UniversalDisk (n + 1) :=
    ofStage (includeDisk (n + 1)) (1 + N)
  have hm : Continuous (Quot.mk (Next (f := includeDisk (n + 1)))) := continuous_quot_mk
  have hi : Continuous (Sigma.mk (β := fun j => Disk (n + 1) (Fin j)) (1 + N)) := continuous_sigmaMk
  have hs : Continuous stage := hm.comp hi
  let adjust : I × Disk n (Fin N) → LineDisk × Disk n (Fin N) := fun z =>
    (lineParameter z.1, z.2)
  let stabilizeProduct : LineDisk × Disk n (Fin N) → Disk (n + 1) (Fin (1 + N)) := fun z =>
    stabilizeDisk n N z.1 z.2
  have hl : Continuous adjust :=
    (continuous_lineParameter.comp continuous_fst).prodMk continuous_snd
  have hf : Continuous stabilizeProduct := continuous_stabilizeDisk_product n N
  change Continuous (stage ∘ (stabilizeProduct ∘ adjust))
  exact Continuous.comp (g := stage) (f := stabilizeProduct ∘ adjust) hs
    (Continuous.comp (g := stabilizeProduct) (f := adjust) hf hl)

set_option backward.isDefEq.respectTransparency false in
/-- The disk-level lift of line stabilization in the interval model. -/
def diskStabilizationCylinder (n : ℕ) : C(I × UniversalDisk n, UniversalDisk (n + 1)) := by
  let F (x : UniversalDisk n) : C(I, UniversalDisk (n + 1)) :=
    ⟨fun t => stabilizeUniversalDisk n (lineParameter t) x, by
      induction x using Quot.inductionOn with
      | _ z =>
        obtain ⟨N, p⟩ := z
        have hp : Continuous (fun t : I => (t, p)) := continuous_id.prodMk continuous_const
        exact Continuous.comp (g := fun z : I × Disk n (Fin N) =>
          ofStage (includeDisk (n + 1)) (1 + N) (stabilizeDisk n N (lineParameter z.1) z.2))
          (f := fun t : I => (t, p)) (continuous_stageStabilization n N) hp⟩
  have hF : Continuous F := by
    apply (@continuousLimit_iff (fun j => Disk n (Fin j)) (C(I, UniversalDisk (n + 1)))
      (fun _ => inferInstance) inferInstance (includeDisk n) F).2
    intro N
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hs : Continuous (Prod.swap : Disk n (Fin N) × I → I × Disk n (Fin N)) := continuous_swap
    exact Continuous.comp (g := fun z : I × Disk n (Fin N) =>
      ofStage (includeDisk (n + 1)) (1 + N) (stabilizeDisk n N (lineParameter z.1) z.2))
      (f := Prod.swap) (continuous_stageStabilization n N) hs
  exact (ContinuousMap.uncurry ⟨F, hF⟩).comp ⟨Prod.swap, continuous_swap⟩

theorem diskStabilizationCylinder_boundary (n : ℕ) (t : I) (p : UniversalDisk n) :
    universalOnSphere (n + 1) (diskStabilizationCylinder n (t, p)) ↔
      (lineParameter t).val ^ 2 = 1 ∨ universalOnSphere n p := by
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N, p⟩ := z
    exact stabilizeDisk_boundary_iff n N (lineParameter t) p

theorem diskStabilizationCylinder_projection (n : ℕ) (f : C(BO n, BO (n + 1)))
    (hf : JointGeometry.BO.Specs.IsStabilization f) (t : I) (p : UniversalDisk n) :
    diskProjection (n + 1) (diskStabilizationCylinder n (t, p)) = f (diskProjection n p) := by
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N, p⟩ := z
    exact (hf N p.val.val.1).symm

private theorem lineParameter_endpoint_iff (t : I) :
    (lineParameter t).val ^ 2 = 1 ↔ t = 0 ∨ t = 1 := by
  change (2 * (t : ℝ) - 1) ^ 2 = 1 ↔ t = 0 ∨ t = 1
  rw [sq_eq_one_iff]
  constructor
  · rintro (h | h)
    · right
      apply Subtype.ext
      change (t : ℝ) = 1
      linarith
    · left
      apply Subtype.ext
      change (t : ℝ) = 0
      linarith
  · rintro (rfl | rfl) <;> norm_num


def diskStabilizationPairMap (n : ℕ) : diskCylinderPair n ⟶ universalDiskPair (n + 1) :=
  ⟨TopCat.ofHom (diskStabilizationCylinder n), fun ⟨t, p⟩ hp => by
    change universalOnSphere (n + 1) (diskStabilizationCylinder n (t, p))
    rw [diskStabilizationCylinder_boundary, lineParameter_endpoint_iff]
    exact or_assoc.mpr hp⟩

theorem diskStabilizationCylinder_formula :
    Specs.StabilizationFormula diskStabilizationCylinder :=
  fun _ _ _ _ => rfl

theorem diskStabilizationPairMap_formula :
    Specs.PairMapFormula diskStabilizationCylinder diskStabilizationPairMap :=
  fun _ _ => rfl

theorem diskStabilizationMaps : Specs.Expected.diskStabilizationMaps :=
  ⟨diskStabilizationCylinder, diskStabilizationCylinder_formula,
    diskStabilizationPairMap, diskStabilizationPairMap_formula⟩

open private advance ofStage_advance ofStage_injective includeDisk_injective
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private stabilizeDisk_includeDisk stabilizeDisk_inj stabilizeUniversalDisk stabilizeDisk_surj
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

private theorem advance_stabilizeDisk (n : ℕ) {N M : ℕ} (h : N ≤ M)
    (t : LineDisk) (p : Disk n (Fin N)) :
    advance (includeDisk (n + 1)) (Nat.add_le_add_left h 1) (stabilizeDisk n N t p) =
      stabilizeDisk n M t (advance (includeDisk n) h p) := by
  induction M, h using Nat.le_induction with
  | base => simp only [advance, Nat.leRecOn_self]
  | succ M h ih =>
    change advance (includeDisk (n+1)) (Nat.le_succ_of_le (Nat.add_le_add_left h 1)) _ =
      stabilizeDisk n (M+1) t (advance (includeDisk n) (Nat.le_succ_of_le h) p)
    rw [show advance (includeDisk (n+1)) (Nat.le_succ_of_le (Nat.add_le_add_left h 1))
        (stabilizeDisk n N t p) =
        includeDisk (n+1) (1+M) (advance (includeDisk (n+1)) (Nat.add_le_add_left h 1)
          (stabilizeDisk n N t p)) from Nat.leRecOn_succ _ _,
      show advance (includeDisk n) (Nat.le_succ_of_le h) p =
        includeDisk n M (advance (includeDisk n) h p) from Nat.leRecOn_succ _ _,
      ih, stabilizeDisk_includeDisk]

private theorem lineParameter_injective : Function.Injective lineParameter := by
  intro t s h
  have h' := congrArg Subtype.val h
  change 2 * (t : ℝ) - 1 = 2 * (s : ℝ) - 1 at h'
  apply Subtype.ext
  linarith

set_option maxHeartbeats 700000 in
/-- Distinct points of the universal product disk remain distinct after
rounding and adjoining the fixed line. -/
theorem diskStabilizationCylinder_injective (n : ℕ) :
    Function.Injective (diskStabilizationCylinder n) := by
  rintro ⟨t, p⟩ ⟨s, q⟩ h
  revert h
  induction p using Quot.inductionOn with
  | _ p =>
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨N, p⟩ := p
      obtain ⟨M, q⟩ := q
      intro h
      change ofStage (includeDisk (n+1)) (1+N) (stabilizeDisk n N (lineParameter t) p) =
        ofStage (includeDisk (n+1)) (1+M) (stabilizeDisk n M (lineParameter s) q) at h
      let i := max N M
      let hN : N ≤ i := le_max_left _ _
      let hM : M ≤ i := le_max_right _ _
      have ht := ofStage_advance (includeDisk (n+1)) (Nat.add_le_add_left hN 1)
        (stabilizeDisk n N (lineParameter t) p)
      have hs := ofStage_advance (includeDisk (n+1)) (Nat.add_le_add_left hM 1)
        (stabilizeDisk n M (lineParameter s) q)
      rw [advance_stabilizeDisk n hN (lineParameter t) p] at ht
      rw [advance_stabilizeDisk n hM (lineParameter s) q] at hs
      have hs' := (ofStage_injective (includeDisk (n+1)) (includeDisk_injective (n+1)) (1+i))
        (ht.trans (h.trans hs.symm))
      have he : ((lineParameter t, advance (includeDisk n) hN p) : LineDisk × Disk n (Fin i)) =
          (lineParameter s, advance (includeDisk n) hM q) :=
        stabilizeDisk_inj n i hs'
      have htS := congrArg (fun z : LineDisk × Disk n (Fin i) => z.1) he
      have hpQ := congrArg (fun z : LineDisk × Disk n (Fin i) => z.2) he
      exact Prod.ext (lineParameter_injective htS)
        ((ofStage_advance (includeDisk n) hN p).symm.trans
          ((congrArg (ofStage (includeDisk n) i) hpQ).trans
            (ofStage_advance (includeDisk n) hM q)))

private theorem lineParameter_surjective : Function.Surjective lineParameter := by
  intro t
  have h := t.property
  have hB : -1 ≤ t.val ∧ t.val ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg t.val]
  refine ⟨⟨(t.val + 1) / 2, ⟨by linarith [hB.1], by linarith [hB.2]⟩⟩, ?_⟩
  apply Subtype.ext
  change 2 * ((t.val + 1) / 2) - 1 = t.val
  ring

private theorem cylinder_preimage (n : ℕ) (f : C(BO n, BO (n + 1)))
    (hf : JointGeometry.BO.Specs.IsStabilization f)
    (P : BO n) (q : UniversalDisk (n + 1))
    (hq : f P = diskProjection (n + 1) q) :
    ∃ z : I × UniversalDisk n, diskProjection n z.2 = P ∧ diskStabilizationCylinder n z = q := by
  revert hq
  induction P using Quot.inductionOn with
  | _ P =>
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨N, P⟩ := P
      obtain ⟨M, q⟩ := q
      intro hP
      let i := max N M
      let hN : N ≤ i := le_max_left _ _
      let hM : M ≤ 1+i := by dsimp [i]; omega
      let P' := advance (coordinateInclusion n) hN P
      let q' := advance (includeDisk (n+1)) hM q
      have hbase := ofStage_advance (coordinateInclusion n) hN P
      have hdisk := ofStage_advance (includeDisk (n+1)) hM q
      change f (ofStage (coordinateInclusion n) N P) =
        diskProjection (n+1) (ofStage (includeDisk (n+1)) M q) at hP
      rw [← hbase, ← hdisk, hf i P'] at hP
      have hplane := ofStage_injective (coordinateInclusion (n+1))
        (fun j => (isEmbeddingCoordinateInclusion (n+1) j).injective) (1+i) hP
      obtain ⟨l,p,h⟩ := stabilizeDisk_surj n i q' ⟨P',hplane⟩
      obtain ⟨t,ht⟩ := lineParameter_surjective l
      have hp : p.val.val.1 = P' := by
        have e := (congrArg (fun d : Disk (n+1) (Fin (1+i)) => d.val.val.1) h).trans hplane.symm
        have e' (j k : Fin i) := congrArg
          (fun Q : Grassmannian (n+1) (1+i) => Q.val (Fin.natAdd 1 j) (Fin.natAdd 1 k)) e
        apply Subtype.ext
        ext j k
        simpa [stabilize, stabilizeDisk, reindexDisk, reindexTotal, changeTotalRank, changeRank,
          UniversalBundle.reindex, Matrix.reindex_apply, blockDisk, roundBlock,
          blockTotal, scaleTotal, blockSum] using e' j k
      refine ⟨(t, ofStage (includeDisk n) i p), ?_, ?_⟩
      · change ofStage (coordinateInclusion n) i p.val.val.1 = _
        rw [hp]
        exact hbase
      · rw [diskStabilizationCylinder_formula, ht, h]
        exact hdisk

private def diskToTotal (n : ℕ) : UniversalDisk n → UniversalTotal n :=
  colimitDesc (fun N p => ofStage (includeTotal n) N p.val)
    (fun N p => (Quot.sound (Next.step (f := includeTotal n) N p.val)).symm)

private theorem continuous_diskToTotal (n : ℕ) : Continuous (diskToTotal n) := by
  apply (continuousLimit_iff _).2
  intro N
  exact (continuous_quot_mk.comp continuous_sigmaMk).comp continuous_subtype_val

private theorem includeTotal_scale (n N : ℕ) (c : ℝ) (p : Tautological n (Fin N)) :
    includeTotal n N (scaleTotal c p) = scaleTotal c (includeTotal n N p) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  change Sum.elim (c • p.val.2) (0 : Fin 1 → ℝ) (finSumFinEquiv.symm i) =
    c * Sum.elim p.val.2 (0 : Fin 1 → ℝ) (finSumFinEquiv.symm i)
  cases finSumFinEquiv.symm i <;> simp

private def clipToDisk {n N : ℕ} (p : Tautological n (Fin N)) : Disk n (Fin N) :=
  let d := squaredLength p.val.2
  let r := max 1 (Real.sqrt d)
  ⟨scaleTotal r⁻¹ p, by
    have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg d) (le_max_right (1 : ℝ) (Real.sqrt d)) 2
    rw [Real.sq_sqrt (squaredLength_nonneg _)] at h
    change squaredLength (r⁻¹ • p.val.2) ≤ 1
    rw [squaredLength_smul, inv_pow, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hr), one_mul]
    exact h⟩

private theorem clipToDisk_include (n N : ℕ) (p : Tautological n (Fin N)) :
    clipToDisk (includeTotal n N p) = includeDisk n N (clipToDisk p) := by
  apply Subtype.ext
  change scaleTotal (max 1 (Real.sqrt (squaredLength (includeTotal n N p).val.2)))⁻¹
    (includeTotal n N p) =
      includeTotal n N (scaleTotal (max 1 (Real.sqrt (squaredLength p.val.2)))⁻¹ p)
  rw [squaredLength_includeTotal, includeTotal_scale]

private theorem clipToDisk_of_disk {n N : ℕ} (p : Disk n (Fin N)) :
    clipToDisk p.val = p := by
  apply Subtype.ext
  change scaleTotal (max 1 (Real.sqrt (squaredLength p.val.val.2)))⁻¹ p.val = p.val
  have h : Real.sqrt (squaredLength p.val.val.2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by simpa using p.property⟩
  rw [max_eq_left h, inv_one]
  exact Subtype.ext (Prod.ext rfl (one_smul ℝ _))

private theorem continuous_clipToDisk (n N : ℕ) :
    Continuous (clipToDisk : Tautological n (Fin N) → Disk n (Fin N)) := by
  have hv : Continuous (fun p : Tautological n (Fin N) => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hlen : Continuous (fun p : Tautological n (Fin N) => squaredLength p.val.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).pow 2
  have hr := continuous_const.max (Real.continuous_sqrt.comp hlen)
    (f := fun _ : Tautological n (Fin N) => (1 : ℝ))
  have hinv := hr.inv₀ (fun p => (zero_lt_one.trans_le
    (le_max_left (1 : ℝ) (Real.sqrt (squaredLength p.val.2)))).ne')
  exact ((continuous_fst.comp continuous_subtype_val).prodMk (hinv.smul hv)).subtype_mk _ |>.subtype_mk _

private def clipUniversal (n : ℕ) : UniversalTotal n → UniversalDisk n :=
  colimitDesc (f := includeTotal n) (fun N p => ofStage (includeDisk n) N (clipToDisk p)) (by
    intro N p
    rw [clipToDisk_include]
    exact (Quot.sound (Next.step (f := includeDisk n) N (clipToDisk p))).symm)

private theorem continuous_clipUniversal (n : ℕ) : Continuous (clipUniversal n) := by
  apply (continuousLimit_iff _).2
  intro N
  exact (continuous_quot_mk.comp continuous_sigmaMk).comp (continuous_clipToDisk n N)

private theorem clipUniversal_diskToTotal (n : ℕ) (p : UniversalDisk n) :
    clipUniversal n (diskToTotal n p) = p := by
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N, p⟩ := z
    exact congrArg (ofStage (includeDisk n) N) (clipToDisk_of_disk p)

private theorem continuous_diskSquaredLength (n : ℕ) : Continuous (universalSquaredLength n) := by
  apply (continuousLimit_iff _).2
  intro N
  have hv : Continuous (fun p : Disk n (Fin N) => p.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  change Continuous (fun p : Disk n (Fin N) => ∑ i : Fin N, (p.val.val.2 i) ^ 2)
  exact continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).comp hv).pow 2

private def diskVector (n : ℕ) (p : UniversalDisk n) : ℕ → ℝ :=
  universalVector n (diskToTotal n p)

private theorem continuous_diskVector (n : ℕ) : Continuous (diskVector n) :=
  (continuous_universalVector n).comp (continuous_diskToTotal n)


private theorem diskStabilizationCylinder_length (n : ℕ) (t : I) (p : UniversalDisk n) :
    universalSquaredLength (n + 1) (diskStabilizationCylinder n (t, p)) =
      1 - (1 - (lineParameter t).val ^ 2) * (1 - universalSquaredLength n p) := by
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N, p⟩ := z
    change squaredLength ((roundBlock (lineDisk (lineParameter t)) p).val.2 ∘
      finSumFinEquiv.symm) = _
    rw [squaredLength_reindex, roundBlock_length]
    change _ = 1 - (1 - _) * (1 - squaredLength p.val.val.2)
    simp [lineDisk, squaredLength]

private theorem diskStabilizationCylinder_first (n : ℕ) (t : I) (p : UniversalDisk n) :
    diskVector (n + 1) (diskStabilizationCylinder n (t, p)) 0 =
      Real.sqrt (1 - universalSquaredLength n p / 2) * (lineParameter t).val := by
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N, p⟩ := z
    change (if h : 0 < 1 + N then (stabilizeDisk n N (lineParameter t) p).val.val.2
      ⟨0, h⟩ else 0) = _
    rw [dite_eq_left (by omega : 0 < 1 + N)]
    rfl

private theorem diskStabilizationCylinder_tail (n : ℕ) (t : I) (p : UniversalDisk n) (j : ℕ) :
    diskVector (n + 1) (diskStabilizationCylinder n (t, p)) (j + 1) =
      Real.sqrt (1 - (lineParameter t).val ^ 2 / 2) * diskVector n p j := by
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N, p⟩ := z
    change (if h : j + 1 < 1 + N then (stabilizeDisk n N (lineParameter t) p).val.val.2
      ⟨j + 1, h⟩ else 0) = _ * (if h : j < N then p.val.val.2 ⟨j, h⟩ else 0)
    by_cases hj : j < N
    · rw [dite_eq_left hj, dite_eq_left (by omega : j + 1 < 1 + N)]
      rw [show (⟨j + 1, by omega⟩ : Fin (1 + N)) = Fin.natAdd 1 ⟨j, hj⟩ by
        apply Fin.ext
        change j + 1 = 1 + j
        omega]
      have hl : squaredLength (lineDisk (lineParameter t)).val.val.2 =
          (lineParameter t).val ^ 2 := by simp [lineDisk, squaredLength]
      simp only [stabilizeDisk, reindexDisk, changeTotalRank, reindexTotal, blockDisk, roundBlock,
        blockTotal, scaleTotal, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr, hl, Pi.smul_apply, smul_eq_mul]
    · rw [dite_eq_right hj, dite_eq_right (by omega : ¬ j + 1 < 1 + N), mul_zero]

private theorem diskSquaredLength_bounds (n : ℕ) (p : UniversalDisk n) :
    0 ≤ universalSquaredLength n p ∧ universalSquaredLength n p ≤ 1 := by
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N, p⟩ := z
    change 0 ≤ squaredLength p.val.val.2 ∧ squaredLength p.val.val.2 ≤ 1
    exact ⟨squaredLength_nonneg _, p.property⟩

private theorem isDiskZero_iff (n : ℕ) (p : UniversalDisk n) :
    Specs.IsDiskZero n p ↔ universalSquaredLength n p = 0 := by
  constructor
  · rintro ⟨N, P, rfl⟩
    change squaredLength (0 : Fin N → ℝ) = 0
    simp [squaredLength]
  · induction p using Quot.inductionOn with
    | _ z =>
      obtain ⟨N, p⟩ := z
      intro hz
      change (∑ i, (p.val.val.2 i) ^ 2) = 0 at hz
      refine ⟨N, p.val.val.1, congrArg (ofStage (includeDisk n) N) ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p.val.val.2 j))).mp
        hz i (Finset.mem_univ i)
      change p.val.val.2 i = 0
      exact sq_eq_zero_iff.mp hi

private theorem diskStabilizationCylinder_zero (n : ℕ) (t : I) (p : UniversalDisk n) :
    (lineParameter t).val = 0 ∧ Specs.IsDiskZero n p ↔
      Specs.IsDiskZero (n + 1) (diskStabilizationCylinder n (t, p)) := by
  rw [isDiskZero_iff, isDiskZero_iff, diskStabilizationCylinder_length]
  set a := (lineParameter t).val
  set b := universalSquaredLength n p
  have ha : a ^ 2 ≤ 1 := (lineParameter t).property
  have hb := diskSquaredLength_bounds n p
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [h₁, h₂]
    norm_num
  · intro h
    have hb0 : b = 0 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - a ^ 2 by linarith) hb.1]
    rw [hb0] at h
    exact ⟨sq_eq_zero_iff.mp (by linarith : a ^ 2 = 0), hb0⟩

/-- Inverse radius for either factor of the rounded product disk. -/
private def unroundSquared (x total : ℝ) : ℝ :=
  1 + (x - total / 2) - Real.sqrt (1 - total + (x - total / 2)^2)

private theorem unroundSquared_round (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    unroundSquared (a * (1 - b / 2)) (1 - (1 - a) * (1 - b)) = a := by
  unfold unroundSquared
  rw [show a * (1 - b / 2) - (1 - (1 - a) * (1 - b)) / 2 = (a - b) / 2 by ring]
  rw [show 1 - (1 - (1 - a) * (1 - b)) + ((a - b) / 2)^2 = (1 - (a+b)/2)^2 by ring,
    Real.sqrt_sq (by linarith : 0 ≤ 1 - (a+b)/2)]
  ring

private theorem continuous_unroundSquared {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => unroundSquared (a p) (b p)) := by
  unfold unroundSquared
  fun_prop

private theorem recovered_squared (n : ℕ) (t : I) (p : UniversalDisk n) :
    let q := diskStabilizationCylinder n (t, p)
    let x := diskVector (n + 1) q 0 ^ 2
    let l := universalSquaredLength (n + 1) q
    unroundSquared x l = (lineParameter t).val ^ 2 ∧
      unroundSquared (l - x) l = universalSquaredLength n p := by
  dsimp only
  rw [diskStabilizationCylinder_length, diskStabilizationCylinder_first, mul_pow,
    Real.sq_sqrt (by linarith [(diskSquaredLength_bounds n p).2])]
  have ha := (lineParameter t).property
  have hb := (diskSquaredLength_bounds n p).2
  constructor
  · rw [mul_comm]
    exact unroundSquared_round _ _ ha hb
  · rw [show 1 - (1 - (lineParameter t).val ^ 2) * (1 - universalSquaredLength n p) -
        (1 - universalSquaredLength n p / 2) * (lineParameter t).val ^ 2 =
        universalSquaredLength n p * (1 - (lineParameter t).val ^ 2 / 2) by ring,
      mul_comm (1 - (lineParameter t).val ^ 2)]
    exact unroundSquared_round _ _ hb ha

private theorem pullback_of_formula {lift}
    (h : Specs.StabilizationFormula lift) : lift = diskStabilizationCylinder := by
  funext n
  ext z
  rcases z with ⟨t, p⟩
  induction p using Quot.inductionOn with
  | _ z =>
    obtain ⟨N,p⟩ := z
    exact (h n N t p).trans (diskStabilizationCylinder_formula n N t p).symm

set_option maxHeartbeats 900000 in
private def diskPullbackHomeomorph (n : ℕ) (f : C(BO n, BO (n+1)))
    (hf : JointGeometry.BO.Specs.IsStabilization f) :
    I × UniversalDisk n ≃ₜ Specs.DiskPullback f := by
  let F : C(I × UniversalDisk n, Specs.DiskPullback f) :=
    ⟨fun p => ⟨(diskProjection n p.2, diskStabilizationCylinder n p),
        (diskStabilizationCylinder_projection n f hf p.1 p.2).symm⟩,
      (((diskProjection n).continuous.comp continuous_snd).prodMk
        (diskStabilizationCylinder n).continuous).subtype_mk _⟩
  let e := Equiv.ofBijective F
    ⟨fun _ _ h => diskStabilizationCylinder_injective n
        (congrArg (fun q : Specs.DiskPullback f => q.val.2) h),
      fun q => by
        obtain ⟨z, hp, hq⟩ := cylinder_preimage n f hf q.val.1 q.val.2 q.property
        exact ⟨z, Subtype.ext (Prod.ext hp hq)⟩⟩
  refine ⟨e, F.continuous, ?_⟩
  have e₂ (q : Specs.DiskPullback f) : diskStabilizationCylinder n (e.symm q) = q.val.2 :=
    congrArg (fun p : Specs.DiskPullback f => p.val.2) (e.apply_symm_apply q)
  have e₁ (q : Specs.DiskPullback f) : diskProjection n (e.symm q).2 = q.val.1 :=
    congrArg (fun p : Specs.DiskPullback f => p.val.1) (e.apply_symm_apply q)
  let coord (q : Specs.DiskPullback f) (j : ℕ) := diskVector (n + 1) q.val.2 j
  let l (q : Specs.DiskPullback f) := universalSquaredLength (n + 1) q.val.2
  let a (q : Specs.DiskPullback f) := unroundSquared (coord q 0 ^ 2) (l q)
  let b (q : Specs.DiskPullback f) := unroundSquared (l q - coord q 0 ^ 2) (l q)
  have hcoord (j : ℕ) : Continuous fun q => coord q j :=
    (continuous_apply j).comp ((continuous_diskVector (n + 1)).comp
      (continuous_snd.comp continuous_subtype_val))
  have hl : Continuous l := (continuous_diskSquaredLength (n+1)).comp
    (continuous_snd.comp continuous_subtype_val)
  have ha : Continuous a := continuous_unroundSquared ((hcoord 0).pow 2) hl
  have hb : Continuous b := continuous_unroundSquared (hl.sub ((hcoord 0).pow 2)) hl
  have hab (q : Specs.DiskPullback f) :
      a q = (lineParameter (e.symm q).1).val ^ 2 ∧
      b q = universalSquaredLength n (e.symm q).2 := by
    have h := recovered_squared n (e.symm q).1 (e.symm q).2
    dsimp only at h
    simpa only [a, b, coord, l, Prod.mk.eta, e₂ q] using h
  have apos (q : Specs.DiskPullback f) : 0 < Real.sqrt (1 - a q / 2) := by
    rw [(hab q).1]
    exact Real.sqrt_pos.2 (by linarith [(lineParameter (e.symm q).1).property])
  have bpos (q : Specs.DiskPullback f) : 0 < Real.sqrt (1 - b q / 2) := by
    rw [(hab q).2]
    exact Real.sqrt_pos.2 (by linarith [(diskSquaredLength_bounds n (e.symm q).2).2])
  have hc (u : Specs.DiskPullback f → ℝ) (hu : Continuous u) :
      Continuous fun q => Real.sqrt (1 - u q / 2) := by fun_prop
  apply Continuous.prodMk
  · apply continuous_induced_rng.2
    have h := ((hcoord 0).div (hc b hb) (fun q => (bpos q).ne')).add (continuous_const (y := (1 : ℝ)))
    apply (h.div_const 2).congr
    intro q
    have hq : coord q 0 = Real.sqrt (1 - universalSquaredLength n (e.symm q).2 / 2) *
        (lineParameter (e.symm q).1).val := by
      simpa only [coord, Prod.mk.eta, e₂ q] using
        diskStabilizationCylinder_first n (e.symm q).1 (e.symm q).2
    change (coord q 0 / Real.sqrt (1 - b q / 2) + 1) / 2 = ((e.symm q).1 : ℝ)
    rw [(hab q).2, show coord q 0 = _ from hq,
      mul_comm (Real.sqrt _), mul_div_cancel_right₀ _ (by rw [← (hab q).2]; exact (bpos q).ne')]
    change (2 * ((e.symm q).1 : ℝ) - 1 + 1) / 2 = _
    ring
  · apply ((continuous_clipUniversal n).comp
        (show Continuous (fun q => diskToTotal n (e.symm q).2) from ?_)).congr
      (fun q => clipUniversal_diskToTotal n (e.symm q).2)
    apply continuous_universalTotal_of_coordinates
    · exact (continuous_fst.comp continuous_subtype_val).congr (fun q => (e₁ q).symm)
    · apply continuous_pi
      intro j
      apply ((hcoord (j + 1)).div (hc a ha) (fun q => (apos q).ne')).congr
      intro q
      have hq : coord q (j+1) = Real.sqrt (1 - (lineParameter (e.symm q).1).val ^ 2 / 2) *
          diskVector n (e.symm q).2 j := by
        simpa only [coord, Prod.mk.eta, e₂ q] using
          diskStabilizationCylinder_tail n (e.symm q).1 (e.symm q).2 j
      change coord q (j+1) / Real.sqrt (1-a q/2) = diskVector n (e.symm q).2 j
      rw [(hab q).1, show coord q (j+1) = _ from hq,
        mul_comm (Real.sqrt _), mul_div_cancel_right₀ _ (by rw [← (hab q).1]; exact (apos q).ne')]

private theorem diskPullbackHomeomorph_apply (n : ℕ) (f : C(BO n, BO (n+1)))
    (hf : JointGeometry.BO.Specs.IsStabilization f) (p : I × UniversalDisk n) :
    (diskPullbackHomeomorph n f hf p).val = (diskProjection n p.2, diskStabilizationCylinder n p) := by
  unfold diskPullbackHomeomorph
  rfl

theorem diskStabilizationPullback : Specs.Expected.diskStabilizationPullback := by
  intro lift h
  have hsame := pullback_of_formula h
  subst lift
  intro n f hf
  refine ⟨diskPullbackHomeomorph n f hf, diskPullbackHomeomorph_apply n f hf, ?_, ?_⟩
  · rintro ⟨t,p⟩
    rw [diskPullbackHomeomorph_apply]
    change (t = 0 ∨ t = 1 ∨ universalOnSphere n p) ↔
      universalOnSphere (n+1) (diskStabilizationCylinder n (t,p))
    rw [diskStabilizationCylinder_boundary, lineParameter_endpoint_iff, or_assoc]
  · rintro ⟨t,p⟩
    rw [diskPullbackHomeomorph_apply]
    exact diskStabilizationCylinder_zero n t p

private structure RadialSpace (X : Type*) [TopologicalSpace X] where
  radius : X → ℝ
  continuous_radius : Continuous radius
  radius_nonneg : ∀ x, 0 ≤ radius x
  scale : ℝ → X → X
  continuous_scale : Continuous (fun p : ℝ × X => scale p.1 p.2)
  scale_one : ∀ x, scale 1 x = x
  scale_mul : ∀ a b x, scale a (scale b x) = scale (a * b) x
  radius_scale : ∀ a x, 0 ≤ a → radius (scale a x) = a * radius x

namespace RadialSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : RadialSpace X) (B : RadialSpace Y)

private abbrev UnitDisk := {x : X // A.radius x ≤ 1}

private def factor (x : X) : ℝ := max 1 (A.radius x)

private theorem factor_pos (x : X) : 0 < A.factor x :=
  zero_lt_one.trans_le (le_max_left _ _)

private def normalize (x : X) : A.UnitDisk :=
  ⟨A.scale (A.factor x)⁻¹ x, by
    rw [A.radius_scale _ _ (inv_nonneg.mpr (A.factor_pos x).le), inv_mul_eq_div,
      div_le_iff₀ (A.factor_pos x), one_mul]
    exact le_max_right _ _⟩

private theorem continuous_factor : Continuous A.factor :=
  continuous_const.max A.continuous_radius

private theorem continuous_normalize : Continuous A.normalize :=
  ((A.continuous_scale.comp
    ((A.continuous_factor.inv₀ (fun x => (A.factor_pos x).ne')).prodMk continuous_id))).subtype_mk _

private theorem normalize_disk (x : A.UnitDisk) : A.normalize x.val = x := by
  apply Subtype.ext
  change A.scale (max 1 (A.radius x.val))⁻¹ x.val = x.val
  rw [max_eq_left x.property, inv_one, A.scale_one]

private def extend (e : A.UnitDisk → B.UnitDisk) (x : X) : Y :=
  B.scale (A.factor x) (e (A.normalize x)).val

private theorem continuous_extend {e : A.UnitDisk → B.UnitDisk} (he : Continuous e) :
    Continuous (A.extend B e) :=
  B.continuous_scale.comp (A.continuous_factor.prodMk
    (continuous_subtype_val.comp (he.comp A.continuous_normalize)))

private theorem extend_disk (e : A.UnitDisk → B.UnitDisk) (x : A.UnitDisk) :
    A.extend B e x.val = (e x).val := by
  unfold extend factor
  rw [max_eq_left x.property, A.normalize_disk x, B.scale_one]

private theorem factor_extend (e : A.UnitDisk → B.UnitDisk)
    (he : ∀ x, A.radius x.val = 1 → B.radius (e x).val = 1) (x : X) :
    B.factor (A.extend B e x) = A.factor x := by
  have hx := A.factor_pos x
  unfold factor at ⊢
  rw [extend, B.radius_scale _ _ hx.le]
  by_cases h : A.radius x ≤ 1
  · have h' : A.factor x = 1 := max_eq_left h
    rw [h', one_mul, max_eq_left (e (A.normalize x)).property, max_eq_left h]
  · have h' : A.factor x = A.radius x := max_eq_right (le_of_not_ge h)
    have hn : A.radius (A.normalize x).val = 1 := by
      change A.radius (A.scale (A.factor x)⁻¹ x) = 1
      rw [A.radius_scale _ _ (inv_nonneg.mpr hx.le), ← h', inv_mul_cancel₀ hx.ne']
    rw [he _ hn, mul_one, h', max_eq_right (le_of_not_ge h)]

private theorem normalize_extend (e : A.UnitDisk → B.UnitDisk)
    (he : ∀ x, A.radius x.val = 1 → B.radius (e x).val = 1) (x : X) :
    B.normalize (A.extend B e x) = e (A.normalize x) := by
  apply Subtype.ext
  change B.scale (B.factor (A.extend B e x))⁻¹ (A.extend B e x) = _
  rw [factor_extend A B e he x, extend, B.scale_mul, inv_mul_cancel₀ (A.factor_pos x).ne',
    B.scale_one]

private theorem extend_inverse (e : A.UnitDisk ≃ₜ B.UnitDisk)
    (he : ∀ x, A.radius x.val = 1 → B.radius (e x).val = 1) (x : X) :
    B.extend A e.symm (A.extend B e x) = x := by
  rw [extend, factor_extend A B e he, normalize_extend A B e he, e.symm_apply_apply]
  change A.scale (A.factor x) (A.scale (A.factor x)⁻¹ x) = x
  rw [A.scale_mul, mul_inv_cancel₀ (A.factor_pos x).ne', A.scale_one]

private def extendHomeomorph (e : A.UnitDisk ≃ₜ B.UnitDisk)
    (he : ∀ x, A.radius x.val = 1 ↔ B.radius (e x).val = 1) : X ≃ₜ Y := by
  have hs (y : B.UnitDisk) : B.radius y.val = 1 → A.radius (e.symm y).val = 1 := by
    intro h
    apply (he (e.symm y)).2
    simpa using h
  exact ⟨⟨A.extend B e, B.extend A e.symm, extend_inverse A B e (fun x => (he x).1),
    extend_inverse B A e.symm hs⟩, continuous_extend A B e.continuous,
    continuous_extend B A e.symm.continuous⟩

private theorem extend_zero_iff (e : A.UnitDisk → B.UnitDisk)
    (he : ∀ x, A.radius x.val = 0 ↔ B.radius (e x).val = 0) (x : X) :
    A.radius x = 0 ↔ B.radius (A.extend B e x) = 0 := by
  have hx := A.factor_pos x
  rw [extend, B.radius_scale _ _ hx.le, mul_eq_zero, or_iff_right hx.ne', ← he]
  change A.radius x = 0 ↔ A.radius (A.scale (A.factor x)⁻¹ x) = 0
  rw [A.radius_scale _ _ (inv_nonneg.mpr hx.le), mul_eq_zero,
    or_iff_right (inv_ne_zero hx.ne')]

end RadialSpace

open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open Geo0702.Thom.Spec (project_continuous)
open private scale continuous_scale from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

private theorem lineDisk_abs_le (x : ℝ) : |x| ≤ 1 ↔ x^2 ≤ 1 := by
  simpa only [sq_abs, one_pow] using
    (sq_le_sq₀ (abs_nonneg x) zero_le_one).symm

private def intervalLineHomeomorph : I ≃ₜ LineDisk := by
  let e := Equiv.ofBijective lineParameter ⟨lineParameter_injective, lineParameter_surjective⟩
  refine ⟨e, continuous_lineParameter, ?_⟩
  apply continuous_induced_rng.2
  have hf : Continuous fun x : LineDisk => (x.val + 1) / 2 :=
    (continuous_subtype_val.add continuous_const).div_const 2
  apply hf.congr
  intro x
  have h := congrArg Subtype.val (e.apply_symm_apply x)
  change 2 * ((e.symm x : I) : ℝ) - 1 = x.val at h
  change (x.val + 1) / 2 = ((e.symm x : I) : ℝ)
  linarith

section RadialAtlas

variable {n : ℕ} {ι : Type} {V : BO n → Type}
  [∀ P, AddCommGroup (V P)] [∀ P, Module ℝ (V P)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean n) V)]
  (B : RealBundleAtlas n ι V) (m : ThomIso.Specs.FiberNorm B)

private def sourceRadial : RadialSpace (ℝ × Bundle.TotalSpace (Euclidean n) V) where
  radius x := max |x.1| (m.length x.2)
  continuous_radius := continuous_fst.abs.max (m.continuous_length.comp continuous_snd)
  radius_nonneg x := (abs_nonneg _).trans (le_max_left _ _)
  scale a x := (a * x.1, scale B a x.2)
  continuous_scale :=
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_scale B).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  scale_one x := by rcases x with ⟨a, p, v⟩; simp [scale]
  scale_mul a b x := by rcases x with ⟨c, p, v⟩; simp [scale, mul_assoc, mul_smul]; rfl
  radius_scale a x ha := by
    rcases x with ⟨c, p, v⟩
    change max |a*c| (m.length ⟨p, a • v⟩) = a * max |c| (m.length ⟨p, v⟩)
    rw [abs_mul, m.smul, abs_of_nonneg ha, mul_max_of_nonneg _ _ ha]

private def targetRadial {k : ℕ} (f : C(BO k, BO n)) :
    RadialSpace (Specs.AtlasTotalPullback f B) where
  radius x := m.length x.val.2
  continuous_radius := m.continuous_length.comp (continuous_snd.comp continuous_subtype_val)
  radius_nonneg x := m.nonnegative x.val.2
  scale a x := ⟨(x.val.1, scale B a x.val.2), x.property⟩
  continuous_scale := by
    have hp : Continuous (fun x : ℝ × Specs.AtlasTotalPullback f B => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (hp.fst.prodMk ((continuous_scale B).comp (continuous_fst.prodMk hp.snd))).subtype_mk _
  scale_one x := by rcases x with ⟨⟨q, p, v⟩, h⟩; apply Subtype.ext; simp [scale]
  scale_mul a b x := by
    rcases x with ⟨⟨q, p, v⟩, h⟩
    apply Subtype.ext
    simp [scale, mul_smul]
    rfl
  radius_scale a x ha := by
    rcases x with ⟨⟨q, p, v⟩, h⟩
    exact (m.smul a p v).trans (by rw [abs_of_nonneg ha])

private def atlasSourceDisk : I × ThomIso.Specs.Disk B m ≃ₜ (sourceRadial B m).UnitDisk :=
  (intervalLineHomeomorph.prodCongr (Homeomorph.refl _)).trans
    ((Homeomorph.Set.prod {x : ℝ | x^2 ≤ 1} {x | m.length x ≤ 1}).symm.trans
      ((Homeomorph.refl _).subtype fun x => by
        change x.1 ^ 2 ≤ 1 ∧ m.length x.2 ≤ 1 ↔ max |x.1| (m.length x.2) ≤ 1
        rw [max_le_iff, lineDisk_abs_le]))

private def atlasTargetDisk {k : ℕ} (f : C(BO k, BO n)) :
    Specs.AtlasDiskPullback f B m ≃ₜ (targetRadial B m f).UnitDisk where
  toFun x := ⟨⟨(x.val.1,x.val.2.val),x.property⟩,x.val.2.property⟩
  invFun x := ⟨(x.val.val.1,⟨x.val.val.2,x.property⟩),x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous (fun x : Specs.AtlasDiskPullback f B m => x.val) := continuous_subtype_val
    exact ((h.fst.prodMk (continuous_subtype_val.comp h.snd)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun x : (targetRadial B m f).UnitDisk => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h₂ : Continuous (fun x : (targetRadial B m f).UnitDisk =>
        (⟨x.val.val.2, x.property⟩ : ThomIso.Specs.Disk B m)) := h.snd.subtype_mk _
    exact (h.fst.prodMk h₂).subtype_mk _

private theorem atlasDiskZero_iff
    (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
    (hg : Specs.AtlasDiskCoordinates B m g) (x : ThomIso.Specs.Disk B m) :
    Specs.IsDiskZero n (g x) ↔ x.val.snd = 0 := by
  rw [isDiskZero_iff, hg.2.1 x]
  exact ⟨fun h => (m.zero_iff x.val).1 (sq_eq_zero_iff.mp h), fun h => by
    rw [(m.zero_iff x.val).2 h, zero_pow (by decide : 2 ≠ 0)]⟩

private theorem atlasDiskSphere_iff
    (g : ThomIso.Specs.Disk B m ≃ₜ UniversalDisk n)
    (hg : Specs.AtlasDiskCoordinates B m g) (x : ThomIso.Specs.Disk B m) :
    universalOnSphere n (g x) ↔ m.length x.val = 1 := by
  unfold universalOnSphere
  rw [hg.2.1 x]
  simpa only [one_pow] using (sq_eq_sq₀ (m.nonnegative x.val) zero_le_one)

end RadialAtlas

set_option maxHeartbeats 1500000 in
theorem diskStabilizationAtlasPullback : Specs.Expected.diskStabilizationAtlasPullback := by
  intro lift hLift
  have hsame := pullback_of_formula hLift
  subst lift
  intro n f hf ι κ V W a a' mV mW topV topW B D m l g h hg hh
  let K : Specs.DiskPullback f ≃ₜ Specs.AtlasDiskPullback f D l :=
    ((Homeomorph.refl (BO n)).prodCongr h.symm).subtype fun x => by
      change f x.1 = diskProjection (n+1) x.2 ↔ f x.1 = (h.symm x.2).val.proj
      rw [← hh.1, h.apply_symm_apply]
  let e := (Homeomorph.refl I).prodCongr g |>.trans (diskPullbackHomeomorph n f hf) |>.trans K
  have he (p : I × ThomIso.Specs.Disk B m) :
      (e p).val = (p.2.val.proj, h.symm (diskStabilizationCylinder n (p.1, g p.2))) := by
    change ((diskPullbackHomeomorph n f hf (p.1, g p.2)).val.1,
      h.symm (diskPullbackHomeomorph n f hf (p.1, g p.2)).val.2) = _
    rw [diskPullbackHomeomorph_apply, hg.1]
  let A := sourceRadial B m
  let T := targetRadial D l f
  let j := atlasSourceDisk B m
  let k := atlasTargetDisk D l f
  let d := j.symm.trans (e.trans k)
  have hj (p : I × ThomIso.Specs.Disk B m) :
      (j p).val = ((lineParameter p.1).val, p.2.val) := rfl
  have hk (p : Specs.AtlasDiskPullback f D l) :
      (k p).val.val = (p.val.1, p.val.2.val) := rfl
  have hboundary (p : I × ThomIso.Specs.Disk B m) :
      A.radius (j p).val = 1 ↔ T.radius (k (e p)).val = 1 := by
    rcases p with ⟨t, p⟩
    have hAbs := (lineDisk_abs_le (lineParameter t).val).2 (lineParameter t).property
    have hEndpoint : |(lineParameter t).val| = 1 ↔ (lineParameter t).val ^ 2 = 1 := by
      simpa only [sq_abs, one_pow] using
        (sq_eq_sq₀ (abs_nonneg (lineParameter t).val) zero_le_one).symm
    change max |(lineParameter t).val| (m.length p.val) = 1 ↔ l.length (e (t,p)).val.2.val = 1
    rw [← atlasDiskSphere_iff D l h hh, show (e (t,p)).val.2 = _ from congrArg Prod.snd (he _),
      h.apply_symm_apply, diskStabilizationCylinder_boundary, atlasDiskSphere_iff B m g hg,
      ← hEndpoint]
    constructor
    · intro H
      rcases le_max_iff.mp H.ge with H₁ | H₂
      · exact Or.inl (le_antisymm hAbs H₁)
      · exact Or.inr (le_antisymm p.property H₂)
    · rintro (h | h)
      · rw [h, max_eq_left p.property]
      · rw [h, max_eq_right hAbs]
  have hzero (p : I × ThomIso.Specs.Disk B m) :
      A.radius (j p).val = 0 ↔ T.radius (k (e p)).val = 0 := by
    rcases p with ⟨t, p⟩
    change max |(lineParameter t).val| (m.length p.val) = 0 ↔ l.length (e (t,p)).val.2.val = 0
    rw [l.zero_iff, ← atlasDiskZero_iff D l h hh,
      show (e (t,p)).val.2 = _ from congrArg Prod.snd (he _),
      h.apply_symm_apply, ← diskStabilizationCylinder_zero, atlasDiskZero_iff B m g hg,
      ← m.zero_iff]
    constructor
    · intro hx
      have h₁ := (le_max_left |(lineParameter t).val| (m.length p.val)).trans_eq hx
      have h₂ := (le_max_right |(lineParameter t).val| (m.length p.val)).trans_eq hx
      exact ⟨abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _)),
        le_antisymm h₂ (m.nonnegative _)⟩
    · rintro ⟨h₁,h₂⟩
      simp [h₁,h₂]
  have hd (p : A.UnitDisk) : A.radius p.val = 1 ↔ T.radius (d p).val = 1 := by
    have h := hboundary (j.symm p)
    rwa [j.apply_symm_apply] at h
  have hz (p : A.UnitDisk) : A.radius p.val = 0 ↔ T.radius (d p).val = 0 := by
    have h := hzero (j.symm p)
    rwa [j.apply_symm_apply] at h
  refine ⟨e, A.extendHomeomorph T d hd, he, ?_, ?_, ?_⟩
  · intro p
    have hb (x : A.UnitDisk) : (d x).val.val.1 = x.val.2.proj := by
      have h₁ := congrArg Prod.fst (he (j.symm x))
      have h₂ := congrArg (fun z : A.UnitDisk => z.val.2.proj) (j.apply_symm_apply x)
      exact h₁.trans (by simpa only [hj] using h₂)
    exact hb (A.normalize p)
  · intro p
    have hz' := RadialSpace.extend_zero_iff A T d hz p
    have hsrc : A.radius p = 0 ↔ p.1 = 0 ∧ p.2.snd = 0 := by
      change max |p.1| (m.length p.2) = 0 ↔ _
      rw [← m.zero_iff (show (bundlePair B).space from p.2)]
      constructor
      · intro H
        exact ⟨abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq H) (abs_nonneg _)),
          le_antisymm ((le_max_right _ _).trans_eq H) (m.nonnegative _)⟩
      · rintro ⟨h₁,h₂⟩; simp [h₁,h₂]
    rw [← not_and_or, ← hsrc]
    exact not_congr (hz'.trans (l.zero_iff _))
  · intro p
    have H := RadialSpace.extend_disk A T d (j p)
    change (A.extend T d (j p).val).val = _
    rw [H]
    change ((k (e (j.symm (j p)))).val).val = _
    rw [j.symm_apply_apply]
    exact hk _

end JointGeometry.MOCoalgebra.DiskGeometry
