import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitInterior
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitWeights
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Batteries.Tactic.OpenPrivate
noncomputable section
universe u
namespace GeoVolumeTwo.GitInterior
open Toric GitWeights MvPolynomial ConeDual
open Filter Topology
variable {k M I A : Type u} [Field k] [AddCommGroup M] [CommRing A] [Algebra k A]

variable {J : Type u} [Fintype J]
private lemma cone_of_inside (v : J → RealSpace M)
    (hi : letI := moduleTopology ℝ (RealSpace M)
          (0 : RealSpace M) ∈ interior (convexHull ℝ (Set.range v))) :
    ∀ y, y ∈ Comb v := by
  let := moduleTopology ℝ (RealSpace M)
  intro y
  have hc := combCone v
  have hsub : convexHull ℝ (Set.range v) ⊆ Comb v :=
    convexHull_min (Set.range_subset_iff.mpr (combMem v))
      (fun _ hx _ hy _ _ ha hb _ => hc.add (hc.scale ha hx) (hc.scale hb hy))
  have h : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • y ∈ convexHull ℝ (Set.range v) :=
    (h.continuousAt.eventually (mem_interior_iff_mem_nhds.mp
      (by simpa using hi : (0 : ℝ) • y ∈ interior (convexHull ℝ (Set.range v))))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (he.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  simpa [inv_smul_smul₀ ht'.ne'] using hc.scale (inv_pos.mpr ht').le (hsub ht)

private lemma inside_of_cone [Nonempty J] (v : J → RealSpace M)
    (ht : ∀ y, y ∈ Comb v) :
    letI := moduleTopology ℝ (RealSpace M)
    (0 : RealSpace M) ∈ interior (convexHull ℝ (Set.range v)) := by
  let := moduleTopology ℝ (RealSpace M)
  let f : (J → ℝ) →ₗ[ℝ] RealSpace M :=
    { toFun := fun a => ∑ j, a j • v j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have hf (a) : f a = ∑ j, a j • v j := rfl
  have ho : IsOpenMap f := IsModuleTopology.isOpenMap_of_surjective (by
    intro y
    obtain ⟨a,_,ha⟩ := ht y
    exact ⟨a,ha.symm⟩)
  obtain ⟨a,ha,he⟩ := ht (-(∑ j, v j))
  let b := fun j => a j + 1
  have hb j : 0 < b j := add_pos_of_nonneg_of_pos (ha j) zero_lt_one
  have hz : f b = 0 := by simp [hf,b,add_smul,Finset.sum_add_distrib,← he]
  let S := ∑ j, b j
  have hs : 0 < S := Finset.sum_pos (fun j _ => hb j) Finset.univ_nonempty
  have hzero := Finset.univ.centerMass_mem_convexHull (w := b) (z := v)
    (s := Set.range v) (fun j _ => (hb j).le) hs (fun j _ => ⟨j,rfl⟩)
  rw [Finset.centerMass,← hf,hz,smul_zero] at hzero
  let c := (2*S)⁻¹ • b
  have hcp : ∀ᶠ d in 𝓝 c, ∀ j, 0 < d j := by
    rw [eventually_all]
    intro j
    exact (continuous_apply j).continuousAt.eventually (lt_mem_nhds
      (show 0 < c j from mul_pos (by positivity) (hb j)))
  have hcs : ∀ᶠ d in 𝓝 c, ∑ j, d j < 1 := by
    have h : Continuous (fun d : J → ℝ => ∑ j, d j) := continuous_finsetSum _ fun j _ => continuous_apply j
    refine h.continuousAt.eventually (p := fun s => s < 1) (gt_mem_nhds ?_)
    change ∑ j, (2*S)⁻¹ * b j < 1
    rw [← Finset.mul_sum, inv_mul_lt_iff₀ (by positivity)]
    change S < _
    linarith
  apply mem_interior_iff_mem_nhds.mpr
  rw [← show f c = 0 by rw [show c = (2*S)⁻¹ • b from rfl, map_smul,hz,smul_zero]]
  apply Filter.mem_of_superset (ho.image_mem_nhds (hcp.and hcs))
  rintro _ ⟨d,⟨hd,hd'⟩,rfl⟩
  have hp := Finset.sum_pos (s := Finset.univ) (fun j _ => hd j) Finset.univ_nonempty
  have hm := Finset.univ.centerMass_mem_convexHull (w := d) (z := v)
    (s := Set.range v) (fun j _ => (hd j).le) hp (fun j _ => ⟨j,rfl⟩)
  have hh := convex_convexHull ℝ _ hm hzero hp.le (sub_nonneg.mpr hd'.le) (add_sub_cancel _ _)
  simpa [Finset.centerMass,smul_inv_smul₀ hp.ne',hf] using hh

private lemma multiples (hl : IsLattice M) (v : J → M)
    (ht : ∀ y, y ∈ Comb (toReal M ∘ v)) (m : M) :
    ∃ (D : ℕ) (b : J → ℕ), 0 < D ∧ D • m = ∑ j, b j • v j := by
  classical
  obtain ⟨a,ha,he⟩ := ht (toReal M m)
  obtain ⟨hf,hr⟩ := hl
  obtain ⟨g,hg,hgpos⟩ := positiveProjection (Set.finite_range a)
  let f := (g 1)⁻¹ • g
  have h1 : f 1 = 1 := inv_mul_cancel₀ hg.ne'
  have hpos := fun x hx ht => mul_pos (inv_pos.mpr hg) (hgpos x hx ht)
  let q := fun j => f (a j)
  have hq (j) : 0 ≤ q j := by
    rcases (ha j).eq_or_lt with h|h
    · simp [q, ← h]
    exact (hpos _ ⟨j,rfl⟩ h).le
  let D := ∏ j, (q j).den
  let b := fun j => (∏ i ∈ Finset.univ.erase j, (q i).den) * (q j).num.toNat
  have hb (j) : (b j : ℚ) = D * q j := by
    dsimp [D,b]
    rw [← Finset.prod_erase_mul _ (fun i => (q i).den) (Finset.mem_univ j),
      Nat.cast_mul,Nat.cast_mul,mul_assoc,Rat.den_mul_eq_num]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq j))
  refine ⟨D,b,Finset.prod_pos fun j _ => (q j).den_pos,?_⟩
  apply (Module.bijective_dual_eval ℤ M).injective
  ext n
  have ht' : (n m : ℝ) = ∑ j, a j * (n (v j) : ℝ) := by
    have ev (z : M) : extendCharacter M n (toReal M z) = (n z : ℝ) := pairing_lattice n z
    simpa only [Function.comp_apply,map_sum,map_smul,smul_eq_mul,ev] using
      congrArg (extendCharacter M n) he
  have hz : (n m : ℚ) = ∑ j, q j * (n (v j) : ℚ) := by
    have ev (x : ℝ) (z : ℤ) : f (x * z) = f x * z := by
      simpa [zsmul_eq_mul,mul_comm] using map_zsmul f z x
    have ec (z : ℤ) : f (z : ℝ) = z := by simpa [h1] using ev 1 z
    simpa only [q,map_sum,ev,ec] using congrArg f ht'
  change n (D • m) = n (∑ j, b j • v j)
  simp only [map_sum,map_nsmul,nsmul_eq_mul]
  rw [← Int.cast_inj (α := ℚ), Int.cast_sum]
  simp only [Int.cast_mul,Int.cast_natCast,hb,mul_assoc,← Finset.mul_sum,hz]

private lemma supportPlane (hl : IsLattice M) (v : J → M)
    (ht : ¬ ∀ y, y ∈ Comb (toReal M ∘ v)) :
    ∃ l : Character M, l ≠ 0 ∧ ∀ j, 0 ≤ l (v j) := by
  classical
  have hp : RationalPolyhedral (Comb (toReal M ∘ v)) := by
    apply finiteComb (e := toReal M) (Set.finite_range v) (combCone _)
    · rintro _ ⟨i,rfl⟩
      exact combMem _ i
    · intro D hd hi
      exact combSubset hd fun i => hi _ ⟨i,rfl⟩
  obtain ⟨S,hS⟩ := inequalities hl hp
  obtain ⟨y,hy⟩ := not_forall.mp ht
  rw [hS] at hy
  push Not at hy
  obtain ⟨l,hlS,hl'⟩ := hy
  refine ⟨l,fun h => by simp [h] at hl',fun j => ?_⟩
  have h : 0 ≤ (l (v j) : ℝ) := by
    rw [← pairing_lattice]
    exact (hS _).mp (combMem _ j) l hlS
  exact_mod_cast h

private lemma selfOrbit (w : I → M) (x : I → k) : inOrbit w x x :=
  ⟨0,1,fun i => by simp⟩

private lemma sameSupport {w : I → M} {x y : I → k} (h : inOrbit w x y) (i : I) :
    y i = 0 ↔ x i = 0 := by
  obtain ⟨t,c,hc⟩ := h
  rw [hc,mul_eq_zero]
  simp

private lemma scaleMono {w : I → M} {x y : I → k} (t : Point M k) (c : kˣ)
    (hc : ∀ i, y i = (c * (t (w i)).toMul : kˣ).val * x i)
    (d : I →₀ ℕ) (a : k) :
    eval y (monomial d a) =
      (c ^ d.degree * (t (Finsupp.weight w d)).toMul : kˣ).val * eval x (monomial d a) := by
  classical
  rw [eval_monomial, eval_monomial, Finsupp.weight_apply, Finsupp.degree_apply]
  simp only [Finsupp.prod,Finsupp.sum,hc,mul_pow,Finset.prod_mul_distrib,
    map_sum,map_nsmul,toMul_sum,toMul_nsmul,Units.val_mul,Units.val_pow_eq_pow_val,
    Units.coe_prod,Finset.prod_pow_eq_pow_sum]
  ring

private def oneParam (l : Character M) (a : kˣ) : Point M k :=
  (LinearMap.toSpanSingleton ℤ (Additive kˣ) (Additive.ofMul a)).comp l

private lemma limit [Infinite k] (w : I → M) (x : I → k) (l : Character M)
    (hl : ∀ i, x i ≠ 0 → 0 ≤ l (w i)) :
    specializes w x (facePoint w x l) := by
  intro n p _ hp
  let f := fun i => Polynomial.X ^ (l (w i)).toNat * Polynomial.C (x i)
  let r := eval₂Hom Polynomial.C f p
  have he (a : k) : Polynomial.eval a r =
      eval (fun i => a ^ (l (w i)).toNat * x i) p := by
    change ((Polynomial.evalRingHom a).comp (eval₂Hom Polynomial.C f)) p = _
    congr 1
    ext <;> simp [f,mul_comm]
  have hz : r = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0) |>.mono
    intro a ha
    have h : a ≠ 0 := ha.2
    change Polynomial.eval a r = 0
    rw [he]
    apply hp
    refine ⟨oneParam l (Units.mk0 a h),1,fun i => ?_⟩
    by_cases hx : x i = 0
    · simp [hx]
    have ht : (oneParam l (Units.mk0 a h) (w i)).toMul = (Units.mk0 a h) ^ (l (w i)).toNat := by
      change (Units.mk0 a h) ^ (l (w i)) = _
      rw [← zpow_natCast,Int.toNat_of_nonneg (hl i hx)]
    simp [ht]
  have hf : facePoint w x l = fun i => (0 : k) ^ (l (w i)).toNat * x i := by
    funext i
    by_cases hx : x i = 0
    · simp [facePoint,hx]
    rcases (hl i hx).eq_or_lt with h|h
    · simp [facePoint,← h]
    simp [facePoint,h.ne',h]
  rw [hf,← he,hz,Polynomial.eval_zero]

private lemma invariantLimit [Infinite k] (w : I → M) (x : I → k) (l : Character M)
    (hl : ∀ i, x i ≠ 0 → 0 ≤ l (w i)) (q : MvPolynomial I k →ₐ[k] A)
    (hx : ∀ z, inOrbit w x z → ∀ p, q p = 0 → eval z p = 0)
    (n : ℕ) (p : MvPolynomial I k) (hp : p.IsHomogeneous n) (hf : fixed w q p) :
    eval (facePoint w x l) p = eval x p := by
  obtain ⟨r,hr,hrf,hqr⟩ := liftInvariant w q n p hp hf
  have hh z (hz : inOrbit w x z) : eval z (r-p) = 0 :=
    hx z hz _ (by rw [map_sub,hqr,sub_self])
  have h1 := limit w x l hl n _ (hr.sub hp) hh
  have h2 := hh x (selfOrbit w x)
  rw [map_sub,sub_eq_zero] at h1 h2
  rw [← h1,← h2,r.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := (invariantForms w r).mp hrf d hd
  by_cases h : ∃ i ∈ d.support, l (w i) ≠ 0 ∧ x i = 0
  · obtain ⟨i,hi,_,hi'⟩ := h
    have hz (z : I → k) (hz : z i = 0) : eval z (monomial d (r.coeff d)) = 0 := by
      rw [eval_monomial,Finsupp.prod,Finset.prod_eq_zero hi (by
        rw [hz,zero_pow (Finsupp.mem_support_iff.mp hi)]),mul_zero]
    rw [hz _ (by simp [facePoint,hi']),hz _ hi']
  push Not at h
  have hn i (hi : i ∈ d.support) : 0 ≤ l (w i) := by
    by_cases he : l (w i) = 0
    · exact he.ge
    exact hl i (h i hi he)
  have hs := congrArg l hw
  rw [Finsupp.weight_apply,Finsupp.sum,map_sum,map_zero] at hs
  simp only [map_nsmul,nsmul_eq_mul] at hs
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg
    (Int.natCast_nonneg (d i)) (hn i hi))).mp hs
  rw [eval_monomial,eval_monomial,Finsupp.prod,Finsupp.prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have h0 := (mul_eq_zero.mp (he i hi)).resolve_left
    (by exact_mod_cast Finsupp.mem_support_iff.mp hi)
  simp [facePoint,h0]

@[instance_reducible] private def divisible [IsAlgClosed k] : DivisibleBy (Additive kˣ) ℤ := by
  classical
  have hr (a : Additive kˣ) (n : ℕ) (hn : n ≠ 0) : ∃ b : Additive kˣ, n • b = a := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a.toMul.val (Nat.pos_of_ne_zero hn)
    have h : z ≠ 0 := by
      intro he
      rw [he,zero_pow hn] at hz
      exact a.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z h),Additive.toMul.injective (Units.ext ?_)⟩
    rw [toMul_nsmul,Units.val_pow_eq_pow_val]
    exact hz
  let : DivisibleBy (Additive kˣ) ℕ :=
    { div := fun a n => if h : n = 0 then 0 else (hr a n h).choose
      div_zero := by simp
      div_cancel := by intro n a hn; simp [hn,(hr a n hn).choose_spec] }
  exact AddGroup.divisibleByIntOfDivisibleByNat _

private lemma infiniteStab [IsAlgClosed k] (w : I → M) (x : I → k)
    (l : Character M) (hne : l ≠ 0) (hz : ∀ i, x i ≠ 0 → l (w i) = 0) :
    ¬ finiteStab w x := by
  classical
  let := divisible (k := k)
  obtain ⟨m,hm⟩ : ∃ m, l m ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  intro hf
  have he := Set.Finite.image (fun t : Point M k => (t m).toMul.val) hf
  apply ((Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0))
  apply he.subset
  intro a ha
  let u := Units.mk0 a (show a ≠ 0 from ha.2)
  let b := DivisibleBy.div (Additive.ofMul u) (l m)
  refine ⟨oneParam l b.toMul,⟨1, fun i => ?_⟩,congrArg (fun z : Additive kˣ => z.toMul.val) (DivisibleBy.div_cancel (Additive.ofMul u) hm)⟩
  by_cases h : x i = 0
  · simp [h]
  simp [oneParam,hz i h]

private lemma finiteOfCone (hl : IsLattice M) (w : I → M) (x : I → k)
    (i : J → I) (hi : ∀ j, x (i j) ≠ 0)
    (ht : ∀ y, y ∈ Comb (toReal M ∘ (w ∘ i)))
    (a : J → ℕ) (ha : 0 < ∑ j, a j) (hz : ∑ j, a j • w (i j) = 0) :
    finiteStab w x := by
  classical
  let S := {t | moves w x x t}
  have hfin (m : M) : Set.Finite ((fun t : Point M k => (t m).toMul.val) '' S) := by
    obtain ⟨D,b,hD,hb⟩ := multiples hl (w ∘ i) ht m
    let n := (∑ j, a j) * D
    apply (Polynomial.nthRoots n (1 : k)).toFinset.finite_toSet.subset
    rintro _ ⟨t,⟨c,hc⟩,rfl⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots (mul_pos ha hD)]
    let r := Additive.ofMul c⁻¹
    have hr j : t (w (i j)) = r := by
      apply Additive.toMul.injective
      apply eq_inv_iff_mul_eq_one.mpr
      rw [mul_comm]
      apply Units.ext
      apply mul_right_cancel₀ (hi j)
      rw [← hc,Units.val_one,one_mul]
    have hr0 : (∑ j, a j) • r = 0 := by
      simpa only [map_sum,map_nsmul,hr,← Finset.sum_smul,map_zero] using congrArg t hz
    have htm : D • t m = (∑ j, b j) • r := by
      simpa only [Function.comp_apply,map_sum,map_nsmul,hr,← Finset.sum_smul] using congrArg t hb
    have hzero : n • t m = 0 := by
      rw [show n = _ * D from rfl,mul_smul,htm,smul_comm,hr0,smul_zero]
    rw [← Units.val_pow_eq_pow_val,← toMul_nsmul,hzero]
    rfl
  obtain ⟨hf,hr⟩ := hl
  let B := Module.finBasis ℤ M
  let T := fun j => (fun t : Point M k => (t (B j)).toMul.val) '' S
  let : ∀ j, Finite (T j) := fun j => (hfin (B j)).to_subtype
  let f : S → ∀ j, T j := fun t j => ⟨_,t,t.property,rfl⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro s t h
  apply Subtype.ext
  apply B.ext
  intro j
  exact Additive.toMul.injective (Units.ext (congrArg Subtype.val (congrFun h j)))

private def expo (i : J → I) (a : J → ℕ) := ∑ j, Finsupp.single (i j) (a j)
private lemma deg (i : J → I) (a : J → ℕ) :
    (expo i a).degree = ∑ j, a j := by simp [expo,Finsupp.degree_single]
private lemma wt (w : I → M) (i : J → I) (a : J → ℕ) :
    Finsupp.weight w (expo i a) = ∑ j, a j • w (i j) := by
  simp only [expo,map_sum,Finsupp.weight_single]
private lemma ev (x : I → k) (i : J → I) (a : J → ℕ) :
    eval x (monomial (expo i a) 1) = ∏ j, x (i j) ^ a j := by
  simp [expo,monomial_sum_one,eval_monomial,Finsupp.prod_single_index]

private lemma binomial (w : I → M) (i : J → I) (x y : I → k)
    (h : specializes w x y) (a b : J → ℕ)
    (hd : ∑ j, a j = ∑ j, b j) (hw : ∑ j, a j • w (i j) = ∑ j, b j • w (i j)) :
    (∏ j, y (i j) ^ a j) * (∏ j, x (i j) ^ b j) =
    (∏ j, y (i j) ^ b j) * (∏ j, x (i j) ^ a j) := by
  let A := monomial (expo i a) (1 : k)
  let B := monomial (expo i b) (1 : k)
  have hA : A.IsHomogeneous (∑ j, a j) := isHomogeneous_monomial _ (deg i a)
  have hB : B.IsHomogeneous (∑ j, a j) := isHomogeneous_monomial _ ((deg i b).trans hd.symm)
  have hh : (A * C (eval x B) - B * C (eval x A)).IsHomogeneous ((∑ j, a j) + 0) :=
    (hA.mul (isHomogeneous_C _ _)).sub (hB.mul (isHomogeneous_C _ _))
  have he := h _ _ hh (by
    rintro z ⟨t,c,hc⟩
    simp only [map_sub,map_mul,eval_C,A,B,scaleMono t c hc,deg,wt,hd,hw]
    ring)
  simpa only [map_sub,map_mul,eval_C,A,B,ev,sub_eq_zero] using he


private lemma extendRatios [IsAlgClosed k] (v : J → M) (r : J → Additive kˣ)
    (h : ∀ a b : J → ℕ, ∑ j, a j • v j = ∑ j, b j • v j →
      ∑ j, a j • r j = ∑ j, b j • r j) :
    ∃ t : Point M k, ∀ j, t (v j) = r j := by
  classical
  let f := Finsupp.linearCombination ℤ v
  let g := Finsupp.linearCombination ℤ r
  have hk : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    intro d hd
    have he : f d = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hd)
    let a := fun j => (d j).toNat
    let b := fun j => (-d j).toNat
    have calcSum {N : Type u} [AddCommGroup N] (u : J → N) :
        Finsupp.linearCombination ℤ u d = (∑ j, a j • u j) - ∑ j, b j • u j := by
      rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype _ _ (by simp),
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← natCast_zsmul,← natCast_zsmul,← sub_smul]
      congr 1
      dsimp [a,b]
      omega
    rw [show f = Finsupp.linearCombination ℤ v from rfl,calcSum,sub_eq_zero] at he
    exact LinearMap.mem_ker.mpr ((calcSum r).trans (sub_eq_zero.mpr (h a b he)))
  have hs : Function.Surjective f.rangeRestrict :=
    LinearMap.range_eq_top.mp f.range_rangeRestrict
  let g' := LinearMap.liftOfSurjective hs ⟨g,hk⟩
  let := divisible (k := k)
  let := (Module.Baer.of_divisible (Additive kˣ)).injective
  obtain ⟨t,ht⟩ := Module.Injective.out f.range.subtype f.range.subtype_injective g'
  refine ⟨t,fun j => ?_⟩
  have he : t (f (Finsupp.single j 1)) = g (Finsupp.single j 1) :=
    (ht (f.rangeRestrict (Finsupp.single j 1))).trans (LinearMap.equivOfSurjective_apply hs hk)
  simpa [f,g,Finsupp.linearCombination_single] using he

private lemma onStratum [IsAlgClosed k] (w : I → M) (x y : I → k)
    (h : specializes w x y) (i : J → I) (hx : ∀ j, x (i j) ≠ 0)
    (hy : ∀ j, y (i j) ≠ 0) :
    ∃ (t : Point M k) (c : kˣ), ∀ j, y (i j) = (c * (t (w (i j))).toMul : kˣ).val * x (i j) := by
  let v := fun j => (w (i j), (1 : ℤ))
  let r := fun j => Additive.ofMul (Units.mk0 (y (i j) / x (i j)) (div_ne_zero (hy j) (hx j)))
  have hr (a : J → ℕ) : (∑ j, a j • r j).toMul.val =
      (∏ j, y (i j) ^ a j) / (∏ j, x (i j) ^ a j) := by
    simp [r,toMul_sum,toMul_nsmul,Units.coe_prod,div_pow,Finset.prod_div_distrib]
  have he (a b : J → ℕ) (hab : ∑ j, a j • v j = ∑ j, b j • v j) :
      ∑ j, a j • r j = ∑ j, b j • r j := by
    have hd : ∑ j, a j = ∑ j, b j := by
      have H := congrArg (LinearMap.snd ℤ M ℤ) hab
      simp [v,map_sum] at H
      exact_mod_cast H
    have hw : ∑ j, a j • w (i j) = ∑ j, b j • w (i j) := by
      simpa [v,map_sum,map_nsmul] using congrArg (LinearMap.fst ℤ M ℤ) hab
    apply Additive.toMul.injective
    apply Units.ext
    rw [hr,hr,div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j))
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j))]
    exact binomial w i x y h a b hd hw
  obtain ⟨t,ht⟩ := extendRatios v r he
  refine ⟨t.comp (LinearMap.inl ℤ M ℤ),(t (0,1)).toMul,fun j => ?_⟩
  have hh : t (0,1) + t (w (i j),0) = r j := by
    rw [← map_add]
    simpa [v] using ht j
  change y (i j) = (t (0,1) + t (w (i j),0)).toMul.val * _
  rw [hh]
  exact (div_mul_cancel₀ _ (hx j)).symm

private lemma closedChart [IsAlgClosed k] (w : I → M) (x : I → k)
    (i : J → I) (hi : ∀ j, x (i j) ≠ 0) (hs : ∀ u, x u ≠ 0 → ∃ j, i j = u)
    (a : J → ℕ) (ha : ∀ j, 0 < a j) :
    closedIn w x (monomial (expo i a) 1) := by
  classical
  intro y hy he
  rw [ev] at he
  have hn (j : J) : y (i j) ≠ 0 := by
    intro hz
    exact he (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz,zero_pow (ha j).ne']))
  obtain ⟨t,c,hc⟩ := onStratum w x y hy i hi hn
  refine ⟨t,c,fun u => ?_⟩
  by_cases hu : x u = 0
  · have hz := hy 1 (X u) (isHomogeneous_X k u) (by
      intro z hz
      rw [eval_X]
      exact (sameSupport hz u).mpr hu)
    rw [eval_X] at hz
    rw [hz,hu,mul_zero]
  obtain ⟨j,rfl⟩ := hs u hu
  exact hc j

open private translateMono from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitWeights

private lemma positiveChart [IsAlgClosed k] [Nonempty J] (hl : IsLattice M)
    (w : I → M) (q : MvPolynomial I k →ₐ[k] A) (x : I → k)
    (i : J → I) (hi : ∀ j, x (i j) ≠ 0) (hs : ∀ u, x u ≠ 0 → ∃ j, i j = u)
    (ht : ∀ y, y ∈ Comb (toReal M ∘ (w ∘ i))) :
    finiteStab w x ∧ ∃ d : I →₀ ℕ, 0 < d.degree ∧
      Finsupp.weight w d = 0 ∧ (∀ u, u ∈ d.support ↔ x u ≠ 0) ∧
      fixed w q (monomial d 1) ∧ eval x (monomial d 1) ≠ 0 ∧
      closedIn w x (monomial d 1) := by
  classical
  obtain ⟨D,b,hD,hb⟩ := multiples hl (w ∘ i) ht (-(∑ j, w (i j)))
  let a := fun j => b j + D
  have ha (j) : 0 < a j := add_pos_of_nonneg_of_pos (Nat.zero_le _) hD
  have hp : 0 < ∑ j, a j := Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty
  have hz : ∑ j, a j • w (i j) = 0 := by
    simp only [Function.comp_apply] at hb
    simp only [a,add_smul,Finset.sum_add_distrib,← hb,← Finset.smul_sum,smul_neg,neg_add_cancel]
  have hw := (wt w i a).trans hz
  refine ⟨finiteOfCone hl w x i hi ht a hp hz,expo i a,by rwa [deg],hw,?_,?_,?_,
    closedChart w x i hi hs a ha⟩
  · intro u
    rw [Finsupp.mem_support_iff,expo,Finsupp.finsetSum_apply]
    constructor
    · intro h hu
      apply h
      apply Finset.sum_eq_zero
      intro j _
      exact Finsupp.single_eq_of_ne (fun h => hi j (h ▸ hu))
    · intro hu
      obtain ⟨j,rfl⟩ := hs u hu
      exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,Finset.mem_univ _,
        by rw [Finsupp.single_eq_same]; exact ha j⟩).ne'
  · rw [fixed,translateMono,hw,neg_zero]
    rfl
  · rw [ev]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hi j)

theorem stability : criterion.{u} := by
  classical
  intro k M I A _ _ _ _ _ _ hl w q x hx hq
  let J := {i // x i ≠ 0}
  let i : J → I := Subtype.val
  have hi (j : J) : x (i j) ≠ 0 := j.property
  have hs (u) (hu : x u ≠ 0) : ∃ j, i j = u := ⟨⟨u,hu⟩,rfl⟩
  have : Nonempty J := by
    obtain ⟨u,hu⟩ := Function.ne_iff.mp hx
    exact ⟨⟨u,hu⟩⟩
  let v := toReal M ∘ (w ∘ i)
  have he : active w x = Set.range v := by
    ext u
    exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩,fun ⟨j,h⟩ => ⟨i j,hi j,h⟩⟩
  have ht : inside w x ↔ ∀ y, y ∈ Comb v := by
    unfold inside
    rw [he]
    exact ⟨cone_of_inside v,inside_of_cone v⟩
  have good := fun h => positiveChart hl w q x i hi hs (ht.mp h)
  refine ⟨?_,good,?_⟩
  · constructor
    · rintro ⟨hf,n,hn,p,hp,hfix,hne,hc⟩
      by_contra h
      obtain ⟨l,hl',hlv⟩ := supportPlane hl (w ∘ i) (mt ht.mpr h)
      have hn' u (hu : x u ≠ 0) : 0 ≤ l (w u) := hlv ⟨u,hu⟩
      have ho := hc _ (limit w x l hn') (by rwa [invariantLimit w x l hn' q hq n p hp hfix])
      apply infiniteStab w x l hl' _ hf
      intro u hu
      by_contra hh
      exact hu ((sameSupport ho u).mp (by simp [facePoint,hh]))
    · intro h
      obtain ⟨hf,d,hd,_,_,hfix,hne,hc⟩ := good h
      exact ⟨hf,d.degree,hd,_,isHomogeneous_monomial _ rfl,hfix,hne,hc⟩
  · rintro ⟨n,hn,p,hp,hfix,hne⟩ h
    obtain ⟨l,hl',hlv⟩ := supportPlane hl (w ∘ i) (mt ht.mpr h)
    have hn' u (hu : x u ≠ 0) : 0 ≤ l (w u) := hlv ⟨u,hu⟩
    have heq := invariantLimit w x l hn' q hq
    refine ⟨l,hl',hn',?_,limit w x l hn',heq,?_⟩
    · intro hz
      have hv := heq n p hp hfix
      rw [hz,eval_zero] at hv
      have hd : (0 : I →₀ ℕ).degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        apply hp
        rw [← constantCoeff_eq]
        exact hv.symm ▸ hne
      simp at hd
      omega
    · by_cases ho : inOrbit w x (facePoint w x l)
      · have h0 u (hu : x u ≠ 0) : l (w u) = 0 := by
          by_contra hh
          exact hu ((sameSupport ho u).mp (by simp [facePoint,hh]))
        exact Or.inl ⟨h0,infiniteStab w x l hl' h0⟩
      exact Or.inr ho

open LinearAlgebraicGroups LinearAlgebraicGroups.Specs.DiagonalizableGroups
open scoped TensorProduct

/-- Specialization to the projective space of a rational representation. -/
theorem representationStability [IsAlgClosed k] {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hl : IsLattice M)
    (ρ : RightComodule k (MonoidAlgebra k (Multiplicative M)) V) :
    ∃ (J : Type u) (_ : Fintype J) (b : Module.Basis J k V) (w : J → M),
      (∀ j, ρ.coaction (b j) = b j ⊗ₜ[k] MonoidAlgebra.of k _ (Multiplicative.ofAdd (w j))) ∧
      ∀ v : V, v ≠ 0 →
        (stable w (AlgHom.id k _) (b.repr v) ↔ inside w (b.repr v)) := by
  obtain ⟨J,inst,b,w,hw⟩ := weightBasis ρ
  refine ⟨J,inst,b,w,hw,fun v hv => (stability hl w (AlgHom.id k _) (b.repr v) ?_ ?_).1⟩
  · intro h
    apply hv
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext (congrFun h)
  · intro z _ p hp
    change p = 0 at hp
    rw [hp,map_zero]

end GeoVolumeTwo.GitInterior
