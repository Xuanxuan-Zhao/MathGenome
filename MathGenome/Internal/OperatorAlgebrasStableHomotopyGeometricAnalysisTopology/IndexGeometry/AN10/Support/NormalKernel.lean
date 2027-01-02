import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormalKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.NormalKernel
open IndexGeometry.AN10.Star IndexGeometry.AN10.C05 Filter Topology
open scoped InnerProductSpace
open private weak strong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : StarSubalgebra ℂ (Operator H)} (π : M →⋆ₐ[ℂ] Operator K)

private def kerSet : Set (Operator H) := {a | ∃ ha : a ∈ M, π ⟨a, ha⟩ = 0}

variable (hM : isVonNeumann H M)
  (hn : @Continuous M (Operator K) (.induced Subtype.val (ultraweak H)) (ultraweak K) π)

include hM hn in
private lemma limitKer {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (A : ι → Operator H) (ha : ∀ i, A i ∈ kerSet π) (hp : ∀ i, 0 ≤ A i)
    (hm : Monotone A) (hb : ∀ i, ‖A i‖ ≤ 1) :
    ∃ L ∈ kerSet π, 0 ≤ L ∧ IsLUB (Set.range A) L ∧
      Tendsto A atTop (@nhds _ (sot H) L) := by
  choose mem zero using ha
  obtain ⟨L, hL, pos, lub, lim⟩ := MonotoneNets.vonNeumannSupremum H M hM ι A mem hp hm ⟨1,hb⟩
  refine ⟨L, ⟨hL, ?_⟩, pos, lub, lim⟩
  have hu := (boundedConvergence H ι atTop A L 1 (.of_forall hb)).1.mp
    (weak.mpr fun x y => tendsto_const_nhds.inner (strong.mp lim x))
  let B : ι → M := fun i => ⟨A i, mem i⟩
  let b : M := ⟨L,hL⟩
  have ht : Tendsto B atTop (@nhds M (.induced Subtype.val (ultraweak H)) b) := by
    rw [@nhds_induced _ _ (ultraweak H), tendsto_comap_iff]
    exact hu
  have ho : Tendsto (fun _ : ι => (0 : Operator K)) atTop (@nhds _ (ultraweak K) (π b)) :=
    ((@Continuous.tendsto _ _ (.induced Subtype.val (ultraweak H)) (ultraweak K) π hn b).comp ht).congr (fun i => zero i)
  have hw := (boundedConvergence K ι atTop (fun _ => 0) (π b) 0
    (.of_forall fun _ => le_of_eq norm_zero)).1.mpr ho
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  exact tendsto_nhds_unique (weak.mp hw x y) tendsto_const_nhds

private def projs := {a ∈ kerSet π | IsStarProjection a}

include hM hn in
private lemma supportSmall (a : Operator H) (ha : a ∈ kerSet π) (hp : 0 ≤ a)
    (hb : ‖a‖ ≤ 1) :
    ∃ p ∈ projs π, p * a = a ∧ ∀ q : Operator H, q * a = a → q * p = p := by
  let A := fun n : ℕ => 1 - (1 - a) ^ n
  have h0 : 0 ≤ 1 - a := sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg a hp).mp hb)
  have h1 : 1 - a ≤ 1 := sub_le_self _ hp
  have hm : Monotone A := fun _ _ h =>
    sub_le_sub_left (CStarAlgebra.pow_antitone h1 h0 h) _
  have pos (n) : 0 ≤ A n := by simpa [A] using hm (Nat.zero_le n)
  have bd (n) : ‖A n‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (pos n)).mpr
      (sub_le_self _ (CStarAlgebra.pow_nonneg _ n h0))
  have mem (n) : A n ∈ kerSet π := by
    obtain ⟨ha, hz⟩ := ha
    refine ⟨M.sub_mem M.one_mem (M.pow_mem (M.sub_mem M.one_mem ha) n), ?_⟩
    change π (1 - (1 - (⟨a,ha⟩ : M)) ^ n) = 0
    simp [hz]
  obtain ⟨p, hpk, pp, _, lim⟩ := limitKer π hM hn A mem pos hm bd
  have recA (n) : A (n+1) = A n * (1-a) + a := by
    unfold A
    rw [pow_succ, sub_mul, one_mul]
    abel
  have pa : p * a = a := by
    have eq : p = p * (1-a) + a := by
      apply ContinuousLinearMap.ext
      intro x
      apply tendsto_nhds_unique ((strong.mp lim x).comp (tendsto_add_atTop_nat 1))
      change Tendsto (fun n => A (n+1) x) atTop _
      simp_rw [recA]
      exact (strong.mp lim ((1-a) x)).add tendsto_const_nhds
    rw [mul_sub, mul_one] at eq
    exact add_left_cancel ((sub_add_cancel p (p*a)).trans eq)
  have fixP (q : Operator H) (hq : q * a = a) : q * p = p := by
    have fixA (n) : q * A n = A n := by
      induction n with
      | zero => simp [A]
      | succ n ih => rw [recA, mul_add, ← mul_assoc, ih, hq]
    apply ContinuousLinearMap.ext
    intro x
    have t : Tendsto (fun n => (q * A n) x) atTop (𝓝 ((q * p) x)) :=
      (q.continuous.tendsto _).comp (strong.mp lim x)
    simp_rw [fixA] at t
    exact tendsto_nhds_unique t (strong.mp lim x)
  exact ⟨p, ⟨hpk, ⟨fixP p pa, (ContinuousLinearMap.nonneg_iff_isPositive.mp pp).isSelfAdjoint⟩⟩,
    pa, fixP⟩

include hM hn in
private lemma support (a : Operator H) (ha : a ∈ kerSet π) (hp : 0 ≤ a) :
    ∃ p ∈ projs π, p * a = a ∧ ∀ q : Operator H, IsStarProjection q → q * a = a → p ≤ q := by
  let c := (‖a‖ + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hk : c • a ∈ kerSet π := by
    rw [← Complex.coe_smul]
    obtain ⟨hm,hz⟩ := ha
    refine ⟨M.smul_mem hm (c : ℂ), ?_⟩
    change π ((c : ℂ) • (⟨a,hm⟩ : M)) = 0
    rw [map_smul,hz,smul_zero]
  have bd : ‖c • a‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖a‖ + 1)).mpr (by linarith)
  obtain ⟨p, pP, pa, fixP⟩ := supportSmall π hM hn _ hk (smul_nonneg hc.le hp) bd
  rw [mul_smul_comm] at pa
  refine ⟨p, pP, smul_right_injective _ hc.ne' pa, fun q hq qa =>
    (pP.2.le_iff_mul_eq_right hq).mpr (fixP q ?_)⟩
  rw [mul_smul_comm, qa]

private lemma below {p r a : Operator H} (hp : IsStarProjection p)
    (hr : IsStarProjection r) (h : p ≤ a) (e : r * a = a) : p ≤ r := by
  have l := star_left_conjugate_le_conjugate h (1-r)
  rw [star_sub, star_one, hr.isSelfAdjoint.star_eq, sub_mul _ _ a, one_mul, e,
    sub_self, zero_mul] at l
  have he : p * (1-r) = 0 := by
    apply star_mul_self_eq_zero.mp
    apply le_antisymm _ (star_mul_self_nonneg _)
    rw [star_mul, star_sub, star_one, hr.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc _ p p, hp.isIdempotentElem.eq]
    exact l
  rw [mul_sub, mul_one, sub_eq_zero] at he
  exact (hp.le_iff_mul_eq_left hr).mpr he.symm

include hM hn in
private lemma pairJoin {p q : Operator H} (hp : p ∈ projs π) (hq : q ∈ projs π) :
    ∃ r ∈ projs π, p ≤ r ∧ q ≤ r ∧
      ∀ t : Operator H, IsStarProjection t → p ≤ t → q ≤ t → r ≤ t := by
  have ha : p + q ∈ kerSet π := by
    obtain ⟨pm,pz⟩ := hp.1
    obtain ⟨qm,qz⟩ := hq.1
    refine ⟨M.add_mem pm qm, ?_⟩
    change π ((⟨p,pm⟩ : M) + ⟨q,qm⟩) = 0
    rw [map_add,pz,qz,add_zero]
  obtain ⟨r,hr,e,least⟩ := support π hM hn _ ha (add_nonneg hp.2.nonneg hq.2.nonneg)
  refine ⟨r,hr,below hp.2 hr.2 (le_add_of_nonneg_right hq.2.nonneg) e,
    below hq.2 hr.2 (le_add_of_nonneg_left hp.2.nonneg) e, ?_⟩
  intro t ht pt qt
  apply least t ht
  rw [mul_add,(hp.2.le_iff_mul_eq_right ht).mp pt,(hq.2.le_iff_mul_eq_right ht).mp qt]

include hM hn in
private lemma supProj (D : Set (Operator H)) (hd : D ⊆ projs π)
    (hne : D.Nonempty) (dir : DirectedOn (· ≤ ·) D) :
    ∃ z ∈ projs π, IsLUB D z ∧
      Tendsto (fun p : D => p.val) atTop (@nhds _ (sot H) z) := by
  letI : Nonempty D := hne.to_subtype
  letI : IsDirectedOrder D := ⟨directedOn_iff_directed.mp dir⟩
  let A := fun p : D => p.val
  have proj (p : D) : IsStarProjection (A p) := (hd p.property).2
  have bd (p) : ‖A p‖ ≤ 1 := (proj p).norm_le _
  obtain ⟨z,hz,pos,lub,lim⟩ := limitKer π hM hn A (fun p => (hd p.property).1)
    (fun p => (proj p).nonneg) (fun _ _ h => h) bd
  change IsLUB (Set.range (@Subtype.val _ D)) z at lub
  rw [Subtype.range_coe] at lub
  refine ⟨z,⟨hz,⟨?_,(ContinuousLinearMap.nonneg_iff_isPositive.mp pos).isSelfAdjoint⟩⟩,lub,lim⟩
  have ev : ∀ᶠ p in atTop, ‖A p‖ ≤ 1 := .of_forall bd
  have t := ((boundedConvergence H D atTop A z 1 ev).2.2.2 A z 1 ev).1 lim lim
  have e : (fun p => A p * A p) = A := funext fun p => (proj p).isIdempotentElem.eq
  rw [e] at t
  exact ContinuousLinearMap.ext fun x => tendsto_nhds_unique (strong.mp t x) (strong.mp lim x)

private lemma zeroP : (0 : Operator H) ∈ projs π :=
  ⟨⟨M.zero_mem, map_zero π⟩, IsStarProjection.zero _⟩

include hM hn in
private lemma joins (S : Set (Operator H)) (hs : S ⊆ projs π) :
    ∃ p ∈ projs π, S ⊆ Set.Iic p ∧
      ∀ q : Operator H, IsStarProjection q → S ⊆ Set.Iic q → p ≤ q := by
  let D := {p ∈ projs π | ∀ q : Operator H, IsStarProjection q → S ⊆ Set.Iic q → p ≤ q}
  have ne : D.Nonempty := ⟨0, zeroP π, fun _ h _ => h.nonneg⟩
  have dir : DirectedOn (· ≤ ·) D := by
    intro p hp q hq
    obtain ⟨r,hr,pr,qr,least⟩ := pairJoin π hM hn hp.1 hq.1
    exact ⟨r,⟨hr,fun t ht st => least t ht (hp.2 t ht st) (hq.2 t ht st)⟩,pr,qr⟩
  obtain ⟨p,hp,lub,_⟩ := supProj π hM hn D (fun _ h => h.1) ne dir
  exact ⟨p,hp,fun _ h => lub.1 ⟨hs h,fun _ _ ht => ht h⟩,
    fun q hq sq => lub.2 fun _ h => h.2 q hq sq⟩

private lemma leftMul {a b : Operator H} (ha : a ∈ M) (hb : b ∈ kerSet π) :
    a * b ∈ kerSet π := by
  obtain ⟨hm,hz⟩ := hb
  refine ⟨M.mul_mem ha hm, ?_⟩
  change π ((⟨a,ha⟩ : M) * ⟨b,hm⟩) = 0
  rw [map_mul,hz,mul_zero]

private lemma starKer {a : Operator H} (ha : a ∈ kerSet π) : star a ∈ kerSet π := by
  obtain ⟨hm,hz⟩ := ha
  refine ⟨star_mem hm, ?_⟩
  change π (star (⟨a,hm⟩ : M)) = 0
  rw [map_star,hz,star_zero]

include hM hn in
private lemma rightId {z : Operator H} (hz : z ∈ projs π) (lub : IsLUB (projs π) z)
    {a : Operator H} (ha : a ∈ kerSet π) : a * z = a := by
  have mem : a ∈ M := ha.choose
  obtain ⟨p,hp,pa,_⟩ := support π hM hn _ (leftMul π (star_mem mem) ha)
    (star_mul_self_nonneg a)
  have zp := (hp.2.le_iff_mul_eq_right hz.2).mp (lub.1 hp)
  have e : z * (star a * a) = star a * a := by
    calc
      _ = z * (p * (star a * a)) := by rw [pa]
      _ = _ := by rw [← mul_assoc,zp,pa]
  have t : a * (1-z) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul, star_sub, star_one, hz.2.isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc _ (star a) a, sub_mul, one_mul, e, sub_self, zero_mul]
  rw [mul_sub,mul_one,sub_eq_zero] at t
  exact t.symm

theorem normalKernel : Spec.normalKernel.{u,v} := by
  intro H _ _ _ K _ _ _ M hM π hn
  refine ⟨support π hM hn, joins π hM hn, ?_⟩
  have dir : DirectedOn (· ≤ ·) (projs π) := by
    intro p hp q hq
    obtain ⟨r,hr,pr,qr,_⟩ := pairJoin π hM hn hp hq
    exact ⟨r,hr,pr,qr⟩
  obtain ⟨z,hz,lub,lim⟩ := supProj π hM hn _ (Set.Subset.rfl) ⟨0,zeroP π⟩ dir
  have rid := @rightId H _ _ _ K _ _ _ M π hM hn z hz lub
  have lid (a) (ha : a ∈ kerSet π) : z * a = a := by
    have e := congrArg star (rid (starKer π ha))
    rwa [star_mul, hz.2.isSelfAdjoint.star_eq,star_star] at e
  have central (a) (ha : a ∈ M) : a * z = z * a := by
    have za : z * a ∈ kerSet π := by
      have t := starKer π (leftMul π (star_mem ha) hz.1)
      rwa [star_mul, hz.2.isSelfAdjoint.star_eq,star_star] at t
    exact (lid _ (leftMul π ha hz.1)).symm.trans ((mul_assoc z a z).symm.trans (rid za))
  refine ⟨z,hz,lub,lim,central,?_,?_⟩
  · intro a ha hu
    rw [central a ha,mul_assoc,(show a * star a = 1 from hu.2),mul_one]
  · ext a
    constructor
    · intro ha
      exact ⟨a,ha.choose,rid ha⟩
    · rintro ⟨b,hb,rfl⟩
      exact leftMul π hb hz.1

end IndexGeometry.AN10.NormalKernel
