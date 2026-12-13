import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaContinuous
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSylowTransfer
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Abel
noncomputable section
namespace GeoVolumeTwo.EtaSylowTransfer
open Filter Topology GaloisFormalization GaloisFormalization.GH.Model EtaContinuous
universe u v
set_option backward.isDefEq.respectTransparency false

/-- Stabilize the images of arbitrary Sylow preimages along a cofinal ultrafilter.
Compactness lifts each element of a stabilized image to the intersection. -/
theorem existence : Specs.existence.{u} := by
  classical
  intro G _ _ _ _ _ _ p hp
  have small := @ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one G _ _ _ _ _
  let : Nonempty (OpenNormalSubgroup G) := ⟨(small isOpen_univ (Set.mem_univ _)).choose⟩
  let π (U : OpenNormalSubgroup G) := QuotientGroup.mk' U.toSubgroup
  let (U : OpenNormalSubgroup G) : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let (U : OpenNormalSubgroup G) : DiscreteTopology (G ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  let A (U : OpenNormalSubgroup G) : Sylow p (G ⧸ U.toSubgroup) := Sylow.nonempty.some
  let T (V : OpenNormalSubgroup G) := (A V).toSubgroup.comap (π V)
  let F := Ultrafilter.of (atBot : Filter (OpenNormalSubgroup G))
  have stable (U : OpenNormalSubgroup G) : ∃ P : Sylow p (G ⧸ U.toSubgroup),
      ∀ᶠ V in (F : Filter _), (T V).map (π U) = P.toSubgroup := by
    let f := fun V => (T V).map (π U)
    obtain ⟨B,hB⟩ := Ultrafilter.eq_pure_of_finite (F.map f)
    have he : ∀ᶠ V in (F : Filter _), f V = B := by
      change {B} ∈ F.map f
      rw [hB]
      exact Set.mem_singleton _
    have hl : ∀ᶠ V in (F : Filter _), V ≤ U :=
      (eventually_le_atBot U).filter_mono (Ultrafilter.of_le _)
    obtain ⟨V,hv,h⟩ := (he.and hl).exists
    let φ := QuotientGroup.map V.toSubgroup U.toSubgroup (MonoidHom.id G) h
    have sur : Function.Surjective φ :=
      QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup (MonoidHom.id G) (QuotientGroup.mk'_surjective U.toSubgroup) h
    refine ⟨(A V).mapSurjective sur, ?_⟩
    have eq : f V = (A V).toSubgroup.map φ := by
      change (T V).map (φ.comp (π V)) = _
      rw [← Subgroup.map_map]
      unfold T
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]
    exact he.mono fun W hw => hw.trans (hv.symm.trans eq)
  choose P hP using stable
  let S := ⨅ U, (P U).toSubgroup.comap (π U)
  have closed (U : OpenNormalSubgroup G) (B : Set (G ⧸ U.toSubgroup)) : IsClosed (π U ⁻¹' B) :=
    (isClosed_discrete B).preimage (show Continuous (π U) from QuotientGroup.continuous_mk)
  have img (U) : S.map (π U) = (P U).toSubgroup := by
    apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr (iInf_le _ U))
    intro y hy
    have pick (V) : ∃ x : G, x ∈ T V ∧ ((T V).map (π U) = (P U).toSubgroup → π U x = y) := by
      by_cases h : (T V).map (π U) = (P U).toSubgroup
      · obtain ⟨x,hx,e⟩ := Subgroup.mem_map.mp (h.symm ▸ hy : y ∈ (T V).map (π U))
        exact ⟨x,hx,fun _ => e⟩
      exact ⟨1,(T V).one_mem,fun e => (h e).elim⟩
    choose x hx ex using pick
    have lim : Tendsto x (F : Filter _) (𝓝 (F.map x).lim) := by
      rw [Tendsto, ← Ultrafilter.coe_map]
      exact Ultrafilter.le_nhds_lim _
    refine ⟨(F.map x).lim, Subgroup.mem_iInf.mpr fun W => ?_, ?_⟩
    · apply (closed W (P W).toSubgroup).mem_of_tendsto lim
      filter_upwards [hP W] with V hv
      exact show π W (x V) ∈ (P W).toSubgroup from hv ▸ Subgroup.mem_map_of_mem (π W) (hx V)
    · exact (closed U {y}).mem_of_tendsto lim ((hP U).mono ex)
  refine ⟨S,?_,fun U => ⟨P U,img U⟩,?_⟩
  · rw [show (S : Set G) = ⋂ U, π U ⁻¹' ((P U).toSubgroup : Set _) by
          ext x
          exact Subgroup.mem_iInf.trans Set.mem_iInter.symm]
    exact isClosed_iInter fun U => closed U _
  intro V
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp V.isOpen
  obtain ⟨U,hu⟩ := small ho (show (1 : S) ∈ S.subtype ⁻¹' O by
    change (1 : S) ∈ Subtype.val ⁻¹' O
    rw [he]
    exact V.one_mem)
  let f := (π U).comp S.subtype
  have hf : f.range = (P U).toSubgroup := by
    unfold f
    rw [MonoidHom.range_comp, S.range_subtype, img]
  have hq : IsPGroup p f.range := hf.symm ▸ (P U).isPGroup'
  have hk : f.ker ≤ V.toSubgroup := by
    intro x hx
    change x ∈ (V.toOpenSubgroup : Set S)
    rw [← he]
    exact hu ((QuotientGroup.eq_one_iff x.val).mp hx)
  exact (hq.of_equiv (QuotientGroup.quotientKerEquivRange f).symm).of_surjective
    (QuotientGroup.map _ _ (MonoidHom.id S) hk)
    (QuotientGroup.map_surjective_of_surjective f.ker V.toSubgroup (MonoidHom.id S) (QuotientGroup.mk'_surjective V.toSubgroup) hk)

section Finite
variable {Q : Type u} [Group Q] {M : Type v} [AddCommGroup M] [DistribMulAction Q M]

private theorem localIdentity (f : Q → Q → M)
    (hf : ∀ g h k, f g h + f (g*h) k = g • f h k + f g (h*k))
    (P : Subgroup Q) (b : P → M)
    (hb : ∀ s t : P, b s + s.val • b t - b (s*t) = f s.val t.val)
    (g h x y z : Q) (s t : P) (hs : g*y = z*s.val) (ht : h*x = y*t.val) :
    (f g y + z • b s - f z s.val) + g • (f h x + y • b t - f y t.val) -
    (f (g*h) x + z • b (s*t) - f z (s*t).val) = f g h := by
  have A := hf g h x
  have B := hf g y t.val
  have C := hf z s.val t.val
  have D := congrArg (fun m : M => z • m) (hb s t)
  rw [ht] at A
  rw [hs] at B
  rw [smul_sub,smul_add,← mul_smul] at D
  rw [smul_sub,smul_add,← mul_smul,hs,Subgroup.coe_mul]
  linear_combination (norm := abel) B - A - C + D

/-- Inhomogeneous transfer. For g r(x) = r(gx) s, the correction terms
f(g,r(x)) - f(r(gx),s) account for changing representatives. -/
private theorem indexPrimitive [Finite Q] (f : Q → Q → M)
    (hf : ∀ g h k, f g h + f (g*h) k = g • f h k + f g (h*k))
    (P : Subgroup Q) (b : P → M)
    (hb : ∀ s t : P, b s + s.val • b t - b (s*t) = f s.val t.val) :
    ∃ a : Q → M, ∀ g h, a g + g • a h - a (g*h) = P.index • f g h := by
  classical
  let := Fintype.ofFinite (Q ⧸ P)
  choose r hr using (QuotientGroup.mk_surjective (s := P))
  have decomp (g : Q) (x : Q ⧸ P) : ∃ s : P, g * r x = r (g • x) * s.val := by
    have e : (↑(r (g • x)) : Q ⧸ P) = ↑(g * r x) := by
      rw [hr]
      exact congrArg (g • ·) (hr x).symm
    exact ⟨⟨_,QuotientGroup.eq.mp e⟩,(mul_inv_cancel_left _ _).symm⟩
  choose s hs using decomp
  let B := fun (g : Q) (x : Q ⧸ P) =>
    f g (r x) + r (g • x) • b (s g x) - f (r (g • x)) (s g x).val
  refine ⟨fun g => ∑ x, B g x, fun g h => ?_⟩
  have eq (x : Q ⧸ P) : B g (h • x) + g • B h x - B (g*h) x = f g h := by
    have e : s (g*h) x = s g (h • x) * s h x := by
      apply Subtype.ext
      apply mul_left_cancel (a := r ((g*h) • x))
      rw [← hs, mul_assoc,hs h,← mul_assoc,hs g,mul_assoc,mul_smul,Subgroup.coe_mul]
    unfold B
    rw [e,mul_smul]
    exact localIdentity f hf P b hb _ _ _ _ _ _ _ (hs g _) (hs h _)
  have perm : ∑ x, B g (h • x) = ∑ x, B g x :=
    Equiv.sum_comp (MulAction.toPerm h) (B g)
  dsimp only
  rw [← perm,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp only [eq,Finset.sum_const,Finset.card_univ,P.index_eq_card,Nat.card_eq_fintype_card]


private theorem cancelIndex {p d : ℕ} (hp : Nat.Prime p) (hd : ¬ p ∣ d)
    (hM : ∀ m : M, ∃ n : ℕ, (p ^ n) • m = 0) (m : M) :
    ∃ k : ℤ, k • (d • m) = m := by
  obtain ⟨n,hn⟩ := hM m
  have h := Nat.gcd_eq_gcd_ab d (p^n)
  rw [(((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right n).gcd_eq_one,Nat.cast_one,
    mul_comm (d : ℤ),mul_comm ((↑(p^n : ℕ)) : ℤ)] at h
  have e := congrArg (fun z : ℤ => z • m) h
  simp only [one_smul,add_smul,mul_smul,Nat.cast_smul_eq_nsmul,hn,smul_zero,add_zero] at e
  exact ⟨_,e.symm⟩

private theorem unscale {p d : ℕ} (hp : Nat.Prime p) (hd : ¬ p ∣ d)
    (hM : ∀ m : M, ∃ n : ℕ, (p ^ n) • m = 0)
    (a : Q → M) (f : Q → Q → M) (ha : ∀ g h, a g + g • a h - a (g*h) = d • f g h) :
    ∃ t : Q → M, ∀ g h, t g + g • t h - t (g*h) = f g h := by
  have sur (m : M) : ∃ y : M, d • y = m := by
    obtain ⟨k,hk⟩ := cancelIndex hp hd hM m
    exact ⟨k • m, (smul_comm d k m).trans hk⟩
  choose t ht using fun g => sur (a g)
  refine ⟨t,fun g h => ?_⟩
  apply sub_eq_zero.mp
  obtain ⟨k,hk⟩ := cancelIndex hp hd hM (t g + g • t h - t (g*h) - f g h)
  rw [smul_sub d, smul_sub d, smul_add d,smul_comm d g,ht,ht,ht,ha,sub_self,smul_zero] at hk
  exact hk.symm

end Finite

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

private theorem zeroCriterion (c : continuousCocycles G M 2) :
    continuousClass G M 2 c = 0 ↔
    ∃ t : continuousCochains G M 1, continuousDifferential G M 1 t = c.val := by
  rw [← map_zero (continuousClass G M 2), GH.continuousClass_eq_iff,sub_zero]
  exact ⟨fun ⟨t,h⟩ => ⟨t,congrArg Subtype.val h⟩,fun ⟨t,h⟩ => ⟨t,Subtype.ext h⟩⟩

private abbrev res (S : Subgroup G) (c : continuousCocycles G M 2) :=
  continuousCocycleMap S.subtype continuous_subtype_val (AddMonoidHom.id M)
    (fun _ _ => rfl) 2 c

private theorem finiteStep [Finite G] [DiscreteTopology G] {p : ℕ}
    (hp : Nat.Prime p) (P : Subgroup G) (hd : ¬ p ∣ P.index)
    (hM : ∀ m : M, ∃ n : ℕ, (p ^ n) • m = 0)
    (c : continuousCocycles G M 2) (t : continuousCochains P M 1)
    (ht : continuousDifferential P M 1 t = (res P c).val) :
    continuousClass G M 2 c = 0 := by
  let f := fun g h : G => c.val.val ![g,h]
  let b := fun s : P => t.val ![s]
  have hb (s r : P) : b s + s.val • b r - b (s*r) = f s.val r.val := by
    have e := GH.differential_one t s r
    rw [ht] at e
    convert e.symm using 1
    change c.val.val ![s.val,r.val] = c.val.val (fun i => (![s,r] : Fin 2 → P) i |>.val)
    apply congrArg c.val.val
    funext i
    fin_cases i <;> rfl
  obtain ⟨a,ha⟩ := indexPrimitive f ((GH.mem_continuousCocycles_two _).mp c.property) P b hb
  obtain ⟨y,hy⟩ := unscale hp hd hM a f ha
  let Y : continuousCochains G M 1 := ⟨fun x => y (x 0),continuous_of_discreteTopology⟩
  apply (zeroCriterion c).mpr
  refine ⟨Y,Subtype.ext (funext fun x => ?_)⟩
  have e : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  rw [← e,GH.differential_one]
  exact hy _ _

private theorem layerStep (L : Layer G M) [Finite L.Q] [DiscreteTopology L.Q]
    (S : Subgroup G) {p : ℕ} (hp : Nat.Prime p)
    (hd : ¬ p ∣ (L.π.comp S.subtype).range.index)
    (hM : ∀ m : M, ∃ n : ℕ, (p ^ n) • m = 0)
    (c : continuousCocycles G M 2) (t : continuousCochains S M 1)
    (ht : continuousDifferential S M 1 t = (res S c).val)
    (hc : c.val ∈ LinearMap.range (L.co 2))
    (hb : t ∈ LinearMap.range ((L.restrict S).co 1)) :
    continuousClass G M 2 c = 0 := by
  obtain ⟨d,rfl⟩ := L.liftCycle c hc
  obtain ⟨b,rfl⟩ := hb
  let P := (L.π.comp S.subtype).range
  have he : continuousDifferential P L.A.obj 1 b = (res P d).val := by
    apply (L.restrict S).injective 2
    exact ((L.restrict S).incoming 2 b).trans ht
  have primary (a : L.A.obj) : ∃ n : ℕ, (p^n) • a = 0 := by
    obtain ⟨n,hn⟩ := hM (L.i a)
    refine ⟨n,L.inj ?_⟩
    rw [map_nsmul, hn, map_zero]
  have e := finiteStep hp P hd primary d b he
  exact (congrArg (L.H 2) e).trans (map_zero _)

theorem transfer : Specs.transfer.{u,v} := by
  intro G _ _ _ _ _ _ p hp S hS hSyl M _ _ _ _ _ hM
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨c,rfl⟩ := GH.continuousClass_surjective 2 x
  obtain ⟨t,ht⟩ := (zeroCriterion (res S c)).mp hx
  obtain ⟨fin,comp,rest⟩ := finiteComparison G M
  obtain ⟨U,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := G) isOpen_univ (Set.mem_univ _)
  obtain ⟨V,_,hc⟩ := (comp 2).2.2.1 U c.val
  obtain ⟨W,hw,hb⟩ := ((rest S hS).1 1).2.2.1 V t
  have hc' := (comp 2).2.1 V W hw hc
  let L := finiteLayer G M W
  let : Finite L.Q := fin W
  let : DiscreteTopology L.Q := QuotientGroup.discreteTopology W.isOpen
  apply layerStep L S hp.out _ hM c t ht hc' hb
  rw [MonoidHom.range_comp,S.range_subtype]
  obtain ⟨P,hP⟩ := hSyl W
  change ¬ p ∣ (S.map (QuotientGroup.mk' W.toSubgroup)).index
  rw [hP]
  let : Finite (G ⧸ W.toSubgroup) := fin W
  exact P.not_dvd_index

end GeoVolumeTwo.EtaSylowTransfer
