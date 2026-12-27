import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.InteriorBoxes
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ExteriorCubes

open Set TopologicalSpace ExpandedFA.Distributions ExpandedFA.PartIV.HardyWhitney
open scoped NNReal
namespace JointAnalysis.AN11
noncomputable section
namespace Interior
variable {n : ℕ}

def lower (B : ℝ) (Q : DyadicCube (n+1)) : Domain (n+1) :=
  fun i => Q.center i + if i = Fin.last n then B * Q.side else -(6 * Q.side)

def upper (B : ℝ) (Q : DyadicCube (n+1)) : Domain (n+1) :=
  fun i => Q.center i + if i = Fin.last n then 13 * B * Q.side else 6 * Q.side

theorem contains {B : ℝ} (hb : 30 ≤ B) (Q T : DyadicCube (n+1))
    (h : (Q.star ∩ T.star).Nonempty) (ht : Q.side ≤ 3*T.side ∧ T.side ≤ 3*Q.side) :
    raisedCube (4*B) T ⊆ Icc (lower B Q) (upper B Q) := by
  obtain ⟨z,hz,hw⟩ := h
  change dist z Q.center ≤ 9/8 * Q.side / 2 at hz
  change dist z T.center ≤ 9/8 * T.side / 2 at hw
  rintro _ ⟨x,hx,rfl⟩
  change dist x T.center ≤ 1*T.side/2 at hx
  have hd : dist x Q.center ≤ 4*Q.side := by
    linarith [dist_triangle x T.center z, dist_triangle x z Q.center,
      dist_comm z T.center, ht.2, Q.side_pos]
  have hs := mul_le_mul_of_nonneg_right hb Q.side_nonneg
  have h₁ := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ B by linarith)
  have h₂ := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ B by linarith)
  constructor <;> intro i <;>
    have hi := (dist_le_pi_dist x Q.center i).trans hd <;>
    rw [Real.dist_eq, abs_le] at hi <;>
    by_cases e : i = Fin.last n <;> simp only [lower, upper, e, ↓reduceIte] at hi ⊢ <;>
    linarith [Q.side_pos]

abbrev eu (n : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm

theorem contract (x y : Domain (n+1)) : dist x y ≤ dist (eu n x) (eu n y) := by
  have h := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin (n+1) => ℝ)).dist_le_mul (eu n x) (eu n y)
  rw [NNReal.coe_one, one_mul] at h
  change dist ((eu n).symm (eu n x)) ((eu n).symm (eu n y)) ≤ _ at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem overlap {d : ℕ} {S : Set (DyadicCube d)}
    (hs : S.Pairwise (fun Q T => Disjoint (interior Q.carrier) (interior T.carrier)))
    (P : DyadicCube d → Prop) (x : Domain d) (C D : ℝ) (hc : 0 < C)
    (h : ∀ Q ∈ S, P Q → Q.side ≤ D ∧ D ≤ C * Q.side ∧ dist x Q.center ≤ C * Q.side) :
    {Q : S | P Q.val}.Finite ∧ {Q : S | P Q.val}.ncard ≤ ⌈(2*(C+1)*C)^d⌉₊ := by
  let T := {Q | Q ∈ S ∧ P Q}
  suffices H : T.Finite ∧ T.ncard ≤ ⌈(2*(C+1)*C)^d⌉₊ from subtype_counting_bound S P _ H.1 H.2
  by_cases he : T.Nonempty
  · obtain ⟨Q,hQ,hP⟩ := he
    have hd := Q.side_pos.trans_le (h Q hQ hP).1
    have ha : 0 < D/C := by positivity
    have hl : ∀ q ∈ T, D/C ≤ q.side := by
      intro q hq
      rw [div_le_iff₀ hc, mul_comm]
      exact (h q hq.1 hq.2).2.1
    have hu : ∀ q ∈ T, q.carrier ⊆ Metric.closedBall x ((C+1)*D) := by
      intro q hq y hy
      change dist y q.center ≤ 1*q.side/2 at hy
      obtain ⟨h₁,_,h₂⟩ := h q hq.1 hq.2
      rw [Metric.mem_closedBall]
      linarith [dist_triangle y q.center x, dist_comm x q.center,
        mul_le_mul_of_nonneg_left h₁ hc.le]
    obtain ⟨hf,hb⟩ := cube_packing T (hs.mono (fun _ hq => hq.1)) x
      (D/C) ((C+1)*D) ha (by positivity) hl hu
    refine ⟨hf, ?_⟩
    have eq : 2*((C+1)*D) = (2*(C+1)*C)*(D/C) := by
      rw [mul_assoc (2*(C+1)), mul_div_cancel₀ _ hc.ne', mul_assoc]
    rw [eq, mul_pow] at hb
    have H := ((mul_le_mul_iff_left₀ (pow_pos ha d)).mp hb).trans (Nat.le_ceil _)
    exact_mod_cast H
  · have ht : T = ∅ := not_nonempty_iff_eq_empty.mp he
    simp [ht]

def hor (x : Domain (n+1)) : Domain n := fun i => x i.castSucc

theorem far {L : ℝ≥0} {a : Domain n → ℝ} (ha : LipschitzWith L a)
    (Q : DyadicCube (n+1)) (x y : Domain (n+1))
    (hy : y (Fin.last n) = a (hor y)) (hd : dist Q.center y ≤ 22 * Q.side)
    (hx : x ∈ Icc (lower (30+30*L) Q) (upper (30+30*L) Q))
    (z : Domain (n+1)) (hz : dist x z ≤ Q.side) :
    a (hor z) < z (Fin.last n) := by
  have hs := Q.side_pos
  have hh : dist (hor z) (hor y) ≤ 29 * Q.side := by
    apply (dist_pi_le_iff (by positivity : 0 ≤ 29*Q.side)).mpr
    intro i
    have hl := hx.1 i.castSucc
    have hu := hx.2 i.castSucc
    simp only [lower,upper,Fin.castSucc_ne_last,↓reduceIte] at hl hu
    have h₁ := (dist_le_pi_dist x z i.castSucc).trans hz
    have h₂ := (dist_le_pi_dist Q.center y i.castSucc).trans hd
    simp only [hor,Real.dist_eq,abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hv := hx.1 (Fin.last n)
  simp only [lower,↓reduceIte] at hv
  have h₁ := (dist_le_pi_dist x z (Fin.last n)).trans hz
  have h₂ := (dist_le_pi_dist Q.center y (Fin.last n)).trans hd
  have h₃ := (ha.dist_le_mul (hor z) (hor y)).trans (mul_le_mul_of_nonneg_left hh L.coe_nonneg)
  simp only [Real.dist_eq,abs_le] at h₁ h₂ h₃
  linarith [mul_nonneg L.coe_nonneg hs.le]

theorem near {B : ℝ} (hb : 30 ≤ B) (Q : DyadicCube (n+1)) (x : Domain (n+1))
    (hx : x ∈ Icc (lower B Q) (upper B Q)) :
    dist x Q.center ≤ 13*B*Q.side := by
  have hs := Q.side_pos
  have h := mul_le_mul_of_nonneg_right hb hs.le
  apply (dist_pi_le_iff (show 0 ≤ 13*B*Q.side by linarith)).mpr
  intro i
  have hl := hx.1 i
  have hu := hx.2 i
  rw [Real.dist_eq, abs_le]
  by_cases e : i = Fin.last n <;> simp only [lower,upper,e,↓reduceIte] at hl hu ⊢ <;>
    constructor <;> linarith

end Interior
open Interior

set_option maxHeartbeats 800000 in
theorem interiorBoxes : interiorBoxesType := by
  intro n L
  let B : ℝ := 30 + 30 * L
  have hb : 30 ≤ B := by unfold B; linarith [L.coe_nonneg]
  let M := max 1 ‖(eu n).toContinuousLinearMap‖
  have hm : 1 ≤ M := le_max_left _ _
  have hm' : 0 ≤ M := by linarith
  let C := M * (13*B+22)
  have hc : 13*B+22 ≤ C := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (show 0 ≤ 13*B+22 by linarith)
  have cp : 0 < C := by linarith
  refine ⟨4*B, C, ⌈(2*(C+1)*C)^(n+1)⌉₊, by linarith, by linarith, ?_⟩
  intro a ha U S height E graph hU hg
  let t : Domain (n+1) → ℝ := fun x => x (Fin.last n)
  have ht : Continuous t := continuous_apply _
  have hh : Continuous height := ha.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc)
  have hne : (U : Set (Domain (n+1)))ᶜ.Nonempty := by
    rw [hU]
    refine ⟨Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (0 : Domain n) (a 0), ?_⟩
    simp [height]
    exact le_rfl
  have sub (Q T : S) (h : (Q.val.star ∩ T.val.star).Nonempty) :
      raisedCube (4*B) T.val ⊆ Icc (lower B Q.val) (upper B Q.val) :=
    Interior.contains hb _ _ h (hg.2.2.2.2.2.1 Q T h)
  have self (Q : S) := sub Q Q ⟨_, Q.val.center_mem_star, Q.val.center_mem_star⟩
  have bound (Q : S) (x : Domain (n+1)) (hx : x ∈ Icc (lower B Q.val) (upper B Q.val)) :
      height x < x (Fin.last n) ∧ dist (E x) (E Q.val.center) ≤ C * Q.val.side ∧
      Q.val.side ≤ Metric.infDist (E x) graph ∧
      Metric.infDist (E x) graph ≤ C * Q.val.side := by
    have hu : Q.val.center ∈ (U : Set (Domain (n+1))) :=
      (hg.2.2.1 Q).2 Q.val.center_mem_star
    obtain ⟨y,hy,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hu (nonempty_compl.mp hne)
    rw [hU] at hy
    have hy' : t y = height y := frontier_lt_subset_eq ht hh hy
    have hyG : E y ∈ graph := mem_image_of_mem E (show y ∈ {z | t z = height z} from hy')
    have hd := (hg.2.2.2.2.2.2 _ Q.property _ Q.val.center_mem_star).2
    rw [he] at hd
    have hf := far ha Q.val x y hy' hd hx
    have hn := near hb Q.val x hx
    have up (z : Domain (n+1)) (hz : dist x z ≤ (13*B+22)*Q.val.side) :
        dist (E x) (E z) ≤ C*Q.val.side := by
      unfold C
      rw [mul_assoc]
      exact ((eu n).toContinuousLinearMap.dist_le_opNorm x z).trans
        (mul_le_mul (le_max_right _ _) hz dist_nonneg hm')
    refine ⟨hf x (by simp), up _ (by linarith [Q.val.side_nonneg]), ?_,
      (Metric.infDist_le_dist_of_mem hyG).trans (up _ (by linarith [dist_triangle x Q.val.center y]))⟩
    apply (Metric.le_infDist ⟨_, hyG⟩).mpr
    rintro _ ⟨z,hz,rfl⟩
    exact le_of_not_gt fun h => (hf z ((contract x z).trans h.le)).ne (Eq.symm hz)
  have ov (x : Domain (n+1)) := overlap hg.2.1
    (fun q => x ∈ Icc (lower B q) (upper B q)) x C (Metric.infDist (E x) graph) cp
    (by
      intro q hq hx
      obtain ⟨_,hd,hl,hu⟩ := bound ⟨q,hq⟩ x hx
      exact ⟨hl, hu, (contract x q.center).trans hd⟩)
  refine ⟨fun Q => lower B Q.val, fun Q => upper B Q.val, ?_, ov, ?_⟩
  · intro Q
    refine ⟨?_, self Q, sub Q, bound Q⟩
    intro i
    have hs := Q.val.side_pos
    have h₁ := mul_le_mul_of_nonneg_right hb hs.le
    have h₂ := mul_le_mul_of_nonneg_right hc hs.le
    by_cases e : i = Fin.last n <;> simp only [lower,upper,e,↓reduceIte] <;>
      constructor <;> linarith
  · intro x
    have hs : {Q : S | x ∈ raisedCube (4*B) Q.val} ⊆
        {Q : S | x ∈ Icc (lower B Q.val) (upper B Q.val)} := fun Q h => self Q h
    exact ⟨(ov x).1.subset hs, (ncard_le_ncard hs (ov x).1).trans (ov x).2⟩

end

/-- Multiplicity when a common rectangle is counted once for each ordered
neighbor pair. The second input bound is supplied by exteriorCubes. -/
theorem neighborBoxOverlap {d N K : ℕ} {S : Set (DyadicCube d)}
    (R : S → Set (Domain d))
    (hr : ∀ x, {Q : S | x ∈ R Q}.Finite ∧ {Q : S | x ∈ R Q}.ncard ≤ N)
    (hn : ∀ Q : S, {T : S | (Q.val.star ∩ T.val.star).Nonempty}.Finite ∧
      {T : S | (Q.val.star ∩ T.val.star).Nonempty}.ncard ≤ K)
    (x : Domain d) :
    let pairs := {p : S × S | x ∈ R p.1 ∧ (p.1.val.star ∩ p.2.val.star).Nonempty}
    pairs.Finite ∧ pairs.ncard ≤ N * K := by
  classical
  intro pairs
  let f (Q : S) := (hn Q).1.toFinset.image (Prod.mk Q)
  let u := (hr x).1.toFinset.biUnion f
  have hs : pairs ⊆ (u : Set (S × S)) := by
    rintro ⟨Q,T⟩ ⟨hQ,hT⟩
    exact Finset.mem_biUnion.mpr ⟨Q, (hr x).1.mem_toFinset.mpr hQ,
      Finset.mem_image.mpr ⟨T, (hn Q).1.mem_toFinset.mpr hT, rfl⟩⟩
  refine ⟨u.finite_toSet.subset hs, (ncard_le_ncard hs u.finite_toSet).trans ?_⟩
  rw [ncard_coe_finset]
  have hk (Q : S) (_ : Q ∈ (hr x).1.toFinset) : (f Q).card ≤ K := by
    refine Finset.card_image_le.trans ?_
    rw [← ncard_eq_toFinset_card _ (hn Q).1]
    exact (hn Q).2
  refine (Finset.card_biUnion_le_card_mul _ f K hk).trans (Nat.mul_le_mul_right K ?_)
  rw [← ncard_eq_toFinset_card _ (hr x).1]
  exact (hr x).2

end JointAnalysis.AN11
