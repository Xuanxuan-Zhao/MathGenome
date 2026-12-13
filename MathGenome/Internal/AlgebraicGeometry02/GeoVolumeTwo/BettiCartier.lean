import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiOrientationGerm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCapGerm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiBranchParameters
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiComponentTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiNormalizationComponents
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiPrincipalModels
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCartier
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiPush
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCap
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GraphOrders
import Mathlib.RingTheory.RootsOfUnity.Complex
import Batteries.Tactic.OpenPrivate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.PrismHomotopy P202Specs.SingularChains
namespace GeoVolumeTwo.Betti.Cartier
open Fundamental

abbrev fundamentalPlane : H plane 2 := standardClass 1 0

theorem generatorThm : generator := by
  let b : ℚ →ₗ[ℚ] H plane 2 := LinearMap.toSpanSingleton ℚ _ fundamentalPlane
  let e := LinearEquiv.ofBijective b (SimplexLocal.standard_generator 1 0)
  let A := Duality.evaluate plane 2
  refine ⟨A.symm e.symm.toLinearMap, ?_, ?_⟩
  · intro z hz
    have he : e 1 = z := by
      change (1 : ℚ) • fundamentalPlane = z
      rw [one_smul]
      exact Shuffles.rep_unique (standard_rep 1 0) hz
    change A (A.symm _) z = _
    rw [LinearEquiv.apply_symm_apply, ← he]
    exact e.symm_apply_apply 1
  · intro a ha
    apply A.injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro z
    obtain ⟨r,rfl⟩ := e.surjective z
    have h : A a fundamentalPlane = 1 := ha _ (standard_rep 1 0)
    change A a (r • fundamentalPlane) = e.symm (e r)
    rw [map_smul, h, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

lemma evaluate_pull {P Q : Pair.{0}} (f : P ⟶ Q) (q : ℕ) (a : HC Q q) (z : H P q) :
    Duality.evaluate P q (pull f q a) z = Duality.evaluate Q q a (Betti.push f q z) := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural ℚ ℚ ℚ
    (relativeMap (ordinaryFunctor ℚ ℚ) f) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (q : ℤ) a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

lemma pairing {P Q : Pair.{0}} (f : P ⟶ Q) (a : HC Q 2) (z : H P 2) :
    Duality.evaluate P 2 (pull f 2 a) z = Duality.evaluate Q 2 a (Betti.push f 2 z) :=
  evaluate_pull f 2 a z

lemma line_ext {x y : E 1} (h : x 0 = y 0) : x = y := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact h

lemma unit_invariance {T : Type} [TopologicalSpace T] [T2Space T] (x : T)
    (f g : localPair T x ⟶ plane) (u : T → ℂ) (hu : Continuous u) (hn : u x ≠ 0)
    (he : ∀ y : T, g.map y 0 = u y * f.map y 0) :
    Betti.push f 2 = Betti.push g 2 := by
  let V := u ⁻¹' Metric.ball (u x) ‖u x‖
  have hv : IsOpen V := Metric.isOpen_ball.preimage hu
  let a : V := ⟨x,Metric.mem_ball_self (norm_pos_iff.mpr hn)⟩
  let j := openLocalInclusion V a
  let F := relativeHomologyFunctor ℚ ℚ 2
  have : IsIso (F.map j) := P202.LocalOrientation.openLocalInclusion_isIso ℚ V hv a 2
  suffices H : F.map (j ≫ f) = F.map (j ≫ g) by
    rw [F.map_comp,F.map_comp] at H
    exact congrArg ModuleCat.Hom.hom ((cancel_epi (F.map j)).mp H)
  let v : V → E 1 := fun y => f.map y.val
  have cv : Continuous v := f.map.hom.continuous.comp continuous_subtype_val
  have nv (y : V) (hy : y ≠ a) : v y ≠ 0 := f.mapsTo (show y.val ≠ x from
    fun h => hy (Subtype.ext h))
  let k : localPair V a ⟶ plane :=
    ⟨TopCat.ofHom ⟨fun y => u x • v y,(continuous_const (y := u x)).smul cv⟩,
      fun y hy => smul_ne_zero hn (nv y hy)⟩
  have pc := (Set.countable_singleton (0 : ℂ)).isPathConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  obtain ⟨p,hp⟩ := pc.joinedIn 1 one_ne_zero (u x) hn
  have L : PairHomotopy (j ≫ f) k := by
    refine ⟨⟨⟨fun z => p z.1 • v z.2,
      (p.continuous.comp continuous_fst).smul (cv.comp continuous_snd)⟩,?_,?_⟩,?_⟩
    · intro y; simp only [Path.source,one_smul]; rfl
    · intro y; simp only [Path.target]; rfl
    · intro t y; exact smul_ne_zero (show p t ≠ 0 from hp t) (nv _ y.property)
  let w : unitInterval × V → ℂ := fun z => u x + (z.1 : ℝ) • (u z.2.val - u x)
  have cw : Continuous w := by unfold w; fun_prop
  have R : PairHomotopy k (j ≫ g) := by
    refine ⟨⟨⟨fun z => w z • v z.2,cw.smul (cv.comp continuous_snd)⟩,?_,?_⟩,?_⟩
    · intro y; simp only [w,Set.Icc.coe_zero,zero_smul,add_zero]; rfl
    · intro y; simp only [w,Set.Icc.coe_one,one_smul,add_sub_cancel]; exact line_ext (he y.val).symm
    · intro t y
      suffices h : w (t,y.val) ≠ 0 from smul_ne_zero h (nv _ y.property)
      have ht : dist (w (t,y.val)) (u x) < ‖u x‖ := by
        rw [dist_eq_norm]
        simp only [w,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt
          (by simpa only [dist_eq_norm] using Metric.mem_ball.mp y.val.property)
      intro h
      rw [h,dist_zero_left] at ht
      exact lt_irrefl _ ht
  exact (P202.PrismHomotopy.relativeHomology ℚ ℚ L 2).1.trans
    (P202.PrismHomotopy.relativeHomology ℚ ℚ R 2).1

def power (m : ℕ) (hm : 0 < m) : plane ⟶ plane :=
  ⟨TopCat.ofHom ⟨fun z : E 1 => fun _ : Fin 1 => z 0 ^ m,by fun_prop⟩,
    fun z hz h => hz (line_ext ((pow_eq_zero_iff hm.ne').mp (congrFun h 0)))⟩

abbrev diskSet := Metric.closedBall (0 : E 1) 1
abbrev diskPair := supportedPair (E 1) diskSet
lemma zero_in : (0 : E 1) ∈ diskSet := Metric.mem_closedBall_self zero_le_one

lemma outside_large {z : E 1} (hz : z ∉ diskSet) {m : ℕ} (hm : 0 < m) :
    1 < ‖z 0 ^ m‖ := by
  rw [norm_pow]
  apply one_lt_pow₀ _ hm.ne'
  by_contra! h
  apply hz
  rw [diskSet,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonempty]
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact h

def shifted (m : ℕ) (hm : 0 < m) : diskPair ⟶ plane :=
  ⟨TopCat.ofHom ⟨fun z : E 1 => fun _ : Fin 1 => z 0 ^ m - 1,by fun_prop⟩,
    fun z hz h => by
      have he : z 0 ^ m = 1 := sub_eq_zero.mp (congrFun h 0)
      have ht := outside_large hz hm
      rw [he,norm_one] at ht
      exact lt_irrefl _ ht⟩

def shiftHomotopy (m : ℕ) (hm : 0 < m) :
    PairHomotopy (pointMap zero_in ≫ power m hm) (shifted m hm) := by
  refine ⟨⟨⟨fun z : unitInterval × E 1 => fun _ : Fin 1 => z.2 0 ^ m - (z.1 : ℝ),
    by fun_prop⟩,?_,?_⟩,?_⟩
  · intro z; apply line_ext; simp only [Set.Icc.coe_zero,Complex.ofReal_zero,sub_zero]; rfl
  · intro z; apply line_ext; simp only [Set.Icc.coe_one,Complex.ofReal_one]; rfl
  · intro t z h
    have he : z.val 0 ^ m = ((t : ℝ) : ℂ) := sub_eq_zero.mp (congrFun h 0)
    have ht := outside_large z.property hm
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1] at ht
    exact ht.not_ge t.property.2

def rootEquiv (m : ℕ) (hm : 0 < m) :
    {z : E 1 // z 0 ^ m - 1 = 0} ≃ Fin m := by
  letI : NeZero m := ⟨hm.ne'⟩
  let e : {z : E 1 // z 0 ^ m - 1 = 0} ≃ rootsOfUnity m ℂ :=
    { toFun := fun z => rootsOfUnity.mkOfPowEq (z.val 0) (sub_eq_zero.mp z.property)
      invFun := fun z => ⟨fun _ => z.val.val, sub_eq_zero.mpr ((mem_rootsOfUnity' _ _).mp z.property)⟩
      left_inv := fun _ => Subtype.ext (line_ext rfl)
      right_inv := fun _ => rootsOfUnity.coe_injective rfl }
  letI := Fintype.ofFinite (rootsOfUnity m ℂ)
  exact e.trans (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]))

open ProperPush ComplexOrientation
lemma comp2 {P Q R : Pair.{0}} (i : P ⟶ Q) (j : Q ⟶ R) (z : H P 2) :
    Betti.push j 2 (Betti.push i 2 z) = Betti.push (i ≫ j) 2 z := composite i j 2 z

abbrev zeroPt : plane.space := (0 : E 1)
lemma zero_out : zeroPt ∉ plane.subspace := fun h => h rfl

lemma roots (m : ℕ) (hm : 0 < m) (z : E 1) :
    z ∈ fibre (shifted m hm) zeroPt ↔ z 0 ^ m - 1 = 0 :=
  ⟨fun h => congrFun h 0, fun h => line_ext h⟩

def enumerate (m : ℕ) (hm : 0 < m) : fibre (shifted m hm) zeroPt ≃ Fin m :=
  (Equiv.subtypeEquivRight (roots m hm)).trans (rootEquiv m hm)

lemma positiveSheet (m : ℕ) (hm : 0 < m) (z : H diskPair 2)
    (hz : ∀ x : E 1, ∀ h : x ∈ diskSet,
      Betti.push (translate x) 2 (Betti.push (pointMap h) 2 z) = fundamentalPlane)
    (r : fibre (shifted m hm) zeroPt) :
    Sheet (shifted m hm) zeroPt r 2 z fundamentalPlane zero_out := by
  let a : E 1 := r.val
  have ha : a 0 ^ m = 1 := sub_eq_zero.mp ((roots m hm a).mp r.property)
  have hn : a 0 ≠ 0 := by
    intro he
    rw [he,zero_pow hm.ne'] at ha
    exact zero_ne_one ha
  have hd : a ∈ diskSet := by
    by_contra h
    have ht := outside_large h hm
    rw [ha,norm_one] at ht
    exact lt_irrefl _ ht
  let u : E 1 → ℂ := fun y => ∑ i ∈ Finset.range m, y 0 ^ i * a 0 ^ (m - 1 - i)
  have cu : Continuous u := by unfold u; fun_prop
  have nu : u a ≠ 0 := by
    unfold u
    rw [geom_sum₂_self]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hn)
  let V := {y | u y ≠ 0}
  have hv : IsOpen V := isOpen_ne_fun cu continuous_const
  let x : V := ⟨a,nu⟩
  let i : localPair V x ⟶ supportedPair diskPair.space (fibre (shifted m hm) zeroPt) :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,by
      intro y h e
      have ht : u y.val * (y.val 0 - a 0) = 0 := by
        unfold u
        rw [geom_sum₂_mul,ha]
        exact (roots m hm y.val).mp e
      exact h (Subtype.ext (line_ext (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left y.property))))⟩
  let j := openLocalInclusion V x
  let F := relativeHomologyFunctor ℚ ℚ 2
  have : IsIso (F.map j) := P202.LocalOrientation.openLocalInclusion_isIso ℚ V hv x 2
  obtain ⟨v,hv'⟩ := (asIso (F.map j)).toLinearEquiv.surjective (Betti.push (pointMap hd) 2 z)
  change Betti.push j 2 v = Betti.push (pointMap hd) 2 z at hv'
  refine ⟨V,inferInstance,x,i,v,rfl,hv',?_⟩
  have eq := unit_invariance x (j ≫ translate a) (i ≫ fromFibre (shifted m hm) zeroPt)
    (fun y => u y.val) (cu.comp continuous_subtype_val) nu (by
      intro y
      change y.val 0 ^ m - 1 = u y.val * (y.val 0 - a 0)
      unfold u
      rw [geom_sum₂_mul,ha])
  change Betti.push (i ≫ fromFibre (shifted m hm) zeroPt) 2 v = Betti.push (𝟙 plane) 2 fundamentalPlane
  refine (DFunLike.congr_fun eq.symm v).trans ?_
  refine (comp2 j (translate a) v).symm.trans ?_
  refine (congrArg (Betti.push (translate a) 2) hv').trans ?_
  refine (hz a hd).trans ?_
  change fundamentalPlane = Betti.push (𝟙 plane) 2 fundamentalPlane
  unfold Betti.push
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma power_degree (m : ℕ) (hm : 0 < m) :
    Betti.push (power m hm) 2 fundamentalPlane = (m : ℚ) • fundamentalPlane := by
  obtain ⟨z,hz⟩ := euclidean_values diskSet (isCompact_closedBall _ _)
  have h0 : Betti.push (pointMap zero_in) 2 z = fundamentalPlane := by
    have ht := hz 0 zero_in
    have he : translate (0 : E 1) = 𝟙 plane := by
      apply PairMap.ext
      ext y
      exact @sub_zero (E 1) _ y
    rw [he] at ht
    unfold Betti.push at ht
    rw [CategoryTheory.Functor.map_id] at ht
    exact ht
  let : T2Space diskPair.space := inferInstanceAs (T2Space (E 1))
  have h := localDegree (shifted m hm) zeroPt zero_out (enumerate m hm) 2 z fundamentalPlane
    (positiveSheet m hm z hz)
  change Betti.push (𝟙 plane) 2 (Betti.push (shifted m hm) 2 z) =
    (m : ℚ) • Betti.push (𝟙 plane) 2 fundamentalPlane at h
  have eh : Betti.push (pointMap zero_in ≫ power m hm) 2 = Betti.push (shifted m hm) 2 :=
    congrArg ModuleCat.Hom.hom (P202.PrismHomotopy.relativeHomology ℚ ℚ (shiftHomotopy m hm) 2).1
  rw [← eh, ← comp2, h0] at h
  unfold Betti.push at h
  rw [CategoryTheory.Functor.map_id] at h
  exact h

theorem windingThm : winding := by
  intro V hV h m hm u hu hn t ht a _
  let x : V := ⟨0,h⟩
  let j := localMap Subtype.val hV.isOpenEmbedding_subtypeVal x
  have eq := unit_invariance x (j ≫ power m hm) t u hu (hn x) ht
  apply (Duality.evaluate _ 2).injective
  apply LinearMap.ext
  intro z
  change Duality.evaluate _ 2 (pull t 2 a) z = Duality.evaluate _ 2 ((m : ℚ) • pull j 2 a) z
  rw [pairing, ← eq, ← comp2, map_smul, LinearMap.smul_apply, pairing]
  obtain ⟨r,hr⟩ := (SimplexLocal.standard_generator 1 0).2 (Betti.push j 2 z)
  change r • fundamentalPlane = Betti.push j 2 z at hr
  rw [← hr, map_smul,power_degree,map_smul,map_smul,smul_comm, map_smul]

open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
open SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)
open _root_.Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
attribute [local instance] specializationOrder

/-- The coefficient of a regular equation on a singular support, expressed
using all branches in the scheme-theoretic normalization. -/
theorem length_branches (X : Scheme.{0}) [IsIntegral X]
    (p : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p] [QuasiCompact p] :
    let ν := fromNormalization X
    ∃ (_ : IsIntegral (normalization X)) (_ : IsFinite ν) (_ : IsDominant ν),
      letI := noetherianOfFiniteType (ν ≫ p)
      ∀ y : X, Order.coheight y = 1 →
      ∀ a : nonZeroDivisors (X.presheaf.stalk y),
        let R := X.presheaf.stalk y
        ((Module.length R (R ⧸ Ideal.span {a.val})).toNat : ℤ) =
          ∑ᶠ x : {x : normalization X // ν x = y},
            (ν.residueDegree x.val : ℤ) *
              Scheme.ord (genericStalkMap ν (algebraMap R X.functionField a.val)) x.val := by
  let ν := fromNormalization X
  obtain ⟨hi,hf,hd,h⟩ := GraphOrders.normalizationFibre p
  refine ⟨hi,hf,hd,?_⟩
  let := noetherianOfFiniteType p
  let := noetherianOfFiniteType (ν ≫ p)
  intro y hy a
  let R := X.presheaf.stalk y
  have ha := (GraphOrders.normalizationOrder p y hy a 1).1
  have ho : Module.length R (R ⧸ Ideal.span {(1 : R)}) = 0 := by
    apply Module.length_eq_zero_iff.mpr
    rw [Ideal.span_singleton_one]
    infer_instance
  change Scheme.ord (IsLocalization.mk' X.functionField a.val (1 : nonZeroDivisors R)) y =
    _ - ((Module.length R (R ⧸ Ideal.span {(1 : R)})).toNat : ℤ) at ha
  rw [IsLocalization.mk'_one, ho, ENat.toNat_zero, Nat.cast_zero, sub_zero] at ha
  exact ha.symm.trans (h y hy (IsLocalization.map_units X.functionField a).unit)

/-- Descent of a supported cap identity along a degree-one map. The
branch classes may have arbitrary integral weights and residue degrees. -/
theorem descend {D E : Cap.Data} (h : Cap.Good D) (k : Cap.Good E)
    (g : Cap.Map D E) {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (d : ℕ) (a : HC (Cap.co E) 2) (z : H D.rightPair (2*(d+1) : ℕ))
    {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (u : ∀ i, J i → H (Cap.out D) (2*d : ℕ))
    (v : I → H (Cap.out E) (2*d : ℕ))
    (m : ∀ i, J i → ℤ) (e : ∀ i, J i → ℕ) (n : I → ℕ)
    (hs : ∀ i j, Betti.push g.onSupport (2*d : ℕ) (u i j) = (e i j : ℚ) • v i)
    (hn : ∀ i, (n i : ℤ) = ∑ j, (e i j : ℤ) * m i j)
    (hz : HEq (c D h 2 (2*(d+1) : ℕ) (pull g.back 2 a) z)
      (∑ i, ∑ j, (m i j : ℚ) • u i j)) :
    HEq (c E k 2 (2*(d+1) : ℕ) a (Betti.push g.f (2*(d+1) : ℕ) z))
      (∑ i, (n i : ℚ) • v i) := by
  rw [← Cap.natural_of_formula hc D E h k g 2 (2*(d+1) : ℕ) a z]
  have transport {r s : ℤ} (hr : r = s) (x : H (Cap.out D) r)
      (y : H (Cap.out D) s) (he : HEq x y) :
      HEq (Betti.push g.onSupport r x) (Betti.push g.onSupport s y) := by
    subst s
    rw [eq_of_heq he]
  apply HEq.trans (transport (by omega) _ _ hz)
  apply heq_of_eq
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (n i : ℚ) = ∑ j, (e i j : ℚ) * (m i j : ℚ) := by exact_mod_cast hn i
  rw [map_sum,he,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,hs,smul_smul,mul_comm (m i j : ℚ)]

open GeoVolumeTwo.Analytification
open private genericStalkMap_normalization_isIso dimension_normalization
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

lemma birationalDegree {X Y : Variety} [IsIntegral X.left] [IsIntegral Y.left]
    (f : X ⟶ Y) [IsDominant f.left] [IsIso (genericStalkMap f.left)]
    {n : ℕ} (h : Degree f n) : n = 1 := by
  obtain ⟨_,_,he,hh⟩ := h
  rw [stalkTransport _ he.symm] at hh
  let := (genericStalkMap f.left).hom.toAlgebra
  have hn : Module.finrank Y.left.functionField X.left.functionField = n := hh.2
  rw [← hn]
  exact Module.finrank_of_bijective_algebraMap
    (asIso (genericStalkMap f.left)).commRingCatIsoToRingEquiv.bijective

abbrev normalized (X : Variety) [IsIntegral X.left] : Variety :=
  Over.mk (fromNormalization X.left ≫ X.hom)

def normalizeMap (X : Variety) [IsIntegral X.left] : normalized X ⟶ X :=
  Over.homMk (fromNormalization X.left) rfl

theorem normalizationPush (X : Variety) [IsIntegral X.left] (d : ℕ) (hx : IntegralDim X d) :
    IntegralDim (normalized X) d ∧
    ∀ (P Q : Pair.{0}) (M : Model (normalized X) P) (N : Model X Q) (F : P ⟶ Q),
      Presents (normalizeMap X) M N F → ∀ z w, Positive M d z → Positive N d w →
        Betti.push F (2*d : ℕ) z = w := by
  obtain ⟨⟨hlt,hq,hs⟩,_,hd⟩ := hx
  obtain ⟨hi,hf,hdom,_⟩ := GraphOrders.normalizationFibre X.hom
  have hn : IntegralDim (normalized X) d := by
    refine ⟨?_,hi,(dimension_normalization X.left X.hom).trans hd⟩
    change LocallyOfFiniteType (fromNormalization X.left ≫ X.hom) ∧
      QuasiCompact (fromNormalization X.left ≫ X.hom) ∧ IsSeparated (fromNormalization X.left ≫ X.hom)
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  have hsur : Function.Surjective (fromNormalization X.left) :=
    by
      rw [← Set.range_eq_univ, ← (fromNormalization X.left).isClosedMap.isClosed_range.closure_eq,
        (fromNormalization X.left).denseRange.closure_range]
  obtain ⟨n,hdeg,h⟩ := equalThm _ _ (normalizeMap X) d hn
    ⟨⟨hlt,hq,hs⟩,inferInstance,hd⟩ (inferInstanceAs (IsProper (fromNormalization X.left))) hsur
  have : IsIntegral (normalized X).left := hi
  have : IsDominant (normalizeMap X).left := hdom
  have : IsIso (genericStalkMap (normalizeMap X).left) := genericStalkMap_normalization_isIso X.left
  have he := birationalDegree (normalizeMap X) hdeg
  subst n
  refine ⟨hn,?_⟩
  intro P Q M N F hp z w hz hw
  rw [h P Q M N F hp z w hz hw,Nat.cast_one,one_smul]

open private residueDegree_generic
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private residueDegree_preimmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

/-- Push one reduced branch onto its image inside the support. The scalar
is the residue degree of the ambient finite map at the branch point. -/
lemma branchPush {X Y V W : Variety} [IsIntegral V.left]
    (f : X ⟶ Y) (i : V ⟶ X) (j : W ⟶ Y) [IsClosedImmersion i.left]
    [IsClosedImmersion j.left] (g : V ⟶ W) (comm : i.left ≫ f.left = g.left ≫ j.left)
    (hp : IsProper g.left) (hs : Function.Surjective g.left)
    {d : ℕ} (hv : IntegralDim V d) (hw : IntegralDim W d)
    {P Q : Pair.{0}} (M : Model V P) (N : Model W Q) (G : P ⟶ Q)
    (hG : Presents g M N G) {z w} (hz : Positive M d z) (hw' : Positive N d w) :
    Betti.push G (2*d : ℕ) z =
      (f.left.residueDegree (i.left (genericPoint V.left)) : ℚ) • w := by
  have := hw.2.1
  have : IsDominant g.left := ⟨hs.denseRange⟩
  obtain ⟨n,hn,h⟩ := equalThm V W g d hv hw hp hs
  obtain ⟨_,_,he,hh⟩ := hn
  rw [stalkTransport _ he.symm] at hh
  have hc := congrArg (fun m : V.left ⟶ Y.left => m.residueDegree (genericPoint V.left)) comm
  simp only [residueDegree_comp, residueDegree_preimmersion i.left,
    residueDegree_preimmersion j.left, mul_one, one_mul] at hc
  have heq : f.left.residueDegree (i.left (genericPoint V.left)) = n :=
    hc.trans ((residueDegree_generic g.left).trans hh.2)
  rw [heq]
  exact h P Q M N G hG z w hz hw'

open private principalQuotient_length_of_ringEquiv
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

variable {X : Variety} {D : Cap.Data} {M : Model X D.rightPair} {d : ℕ} {I : Type}

abbrev Branch [IsIntegral X.left] (y : X.left) :=
  {x : normalization X.left // fromNormalization X.left x = y}

section Reduction
variable [IsIntegral X.left]

def branchOrder [IsIntegral (normalization X.left)] [IsDominant (fromNormalization X.left)]
    [IsLocallyNoetherian (normalization X.left)] (y : X.left)
    (a : nonZeroDivisors (X.left.presheaf.stalk y)) (x : Branch (X := X) y) : ℤ :=
  Scheme.ord (genericStalkMap (fromNormalization X.left)
    (algebraMap (X.left.presheaf.stalk y) X.left.functionField a.val)) x.val

end Reduction

section Transverse
open HomologicalComplex CohomologyPairs RelativeCupProduct
open Shuffles Relative P202.RelativeCupProduct P202.CapProducts

def reducedCap (L : Mixed.{0}) (T : Cap.Data) (e : Excisive T) (p q : ℕ)
    (a : HC T.leftPair p) (z : H T.unionPair (p+q : ℕ)) : H T.rightPair q :=
  (show ((p+q : ℕ) : ℤ) - p = q by omega) ▸ L.cap T e p (p+q : ℕ) a z

lemma reducedCap_rep (L : Mixed.{0}) (T : Cap.Data) (e : Excisive T) (p q : ℕ)
    (a : (relativeCochains ℚ ℚ T.leftPair).cycles (p : ℤ))
    {z : H T.unionPair (p+q : ℕ)} {c : Chains ℚ T.space (p+q)}
    (hc : Relative.Closed (sumProjection ℚ T) c) (hz : Represents T.unionPair (p+q) c z) :
    Represents T.rightPair q
      (CapProducts.capAt ℚ T.space p (p+q) q rfl (relativeCocycleValue ℚ T.leftPair p a) c)
      (reducedCap L T e p q ((relativeCochains ℚ ℚ T.leftPair).homologyπ _ a) z) := by
  obtain ⟨b,hb⟩ := cycle_exists (sumProjection ℚ T)
    (ModuleCat.subsingleton_of_isZero (sumQuotient_negative ℚ T _ (by decide))) c hc
  rw [rep_unique hz (union_rep T c b hb)]
  obtain ⟨v,hv,he⟩ := L.represents T e p (p+q : ℕ) a b
    ((ordinaryNonnegativeIso ℚ ℚ T.space (p+q)).inv c) hb
  unfold reducedCap
  rw [he]
  apply rep_cast T.rightPair _ _ _ v _ hv
  have h := cap_nonnegative ℚ T.space p (p+q) q rfl (relativeCocycleValue ℚ T.leftPair p a)
    ((ordinaryNonnegativeIso ℚ ℚ T.space (p+q)).inv c)
  rw [Iso.inv_hom_id_apply] at h
  exact h

lemma pull_cycle {P Q : Pair.{0}} (f : P ⟶ Q) (p : ℕ)
    (a : (relativeCochains ℚ ℚ Q).cycles (p : ℤ)) :
    pull f p ((relativeCochains ℚ ℚ Q).homologyπ _ a) =
      (relativeCochains ℚ ℚ P).homologyπ _
        (cyclesMap ((relativeCochainFunctor ℚ ℚ).map f.op) (p : ℤ) a) :=
  congrArg (fun k => k a) (homologyπ_naturality ((relativeCochainFunctor ℚ ℚ).map f.op) (p : ℤ))

/-- Cap in the transverse factor and project to the tangential factor.
The order of the shuffle puts the transverse orientation first. -/
theorem transverse (L : Mixed.{0}) (C : Cross.{0}) (P Q : Pair.{0})
    (e : Excisive (box P Q)) (p q : ℕ) (a : HC P p) (x : H P p) (y : H Q q) :
    Betti.push (second P Q) q
      (reducedCap L (box P Q) e p q (pull (first P Q) p a) (cross C P Q p q x y)) =
      Duality.evaluate P p a x • y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  obtain ⟨b,rfl⟩ := (Duality.evaluate Q q).surjective φ
  rw [map_sub,sub_eq_zero,map_smul,smul_eq_mul]
  refine (evaluate_pull (second P Q) q b _).symm.trans ?_
  obtain ⟨a,ha,rfl⟩ := relative_normal_exists P p a
  obtain ⟨b,hb,rfl⟩ := relative_normal_exists Q q b
  obtain ⟨c,hc⟩ := exists_rep P p x
  obtain ⟨d,hd⟩ := exists_rep Q q y
  erw [pull_cycle,pull_cycle,evaluate_rep P p a hc,evaluate_rep Q q b hd]
  have h := reducedCap_rep L (box P Q) e p q
    (cyclesMap ((relativeCochainFunctor ℚ ℚ).map (first P Q).op) (p : ℤ) a)
    (sh_closed (closed_of_rep hc) (closed_of_rep hd)) (C.shuffle P Q p q c d x y hc hd)
  erw [evaluate_rep _ _ _ h,relativeCocycleValue_pullback,relativeCocycleValue_pullback,
    cap_pairing]
  exact eval_match ha hb c d

end Transverse


/-- A transverse coordinate chart times a contractible tangential chart.
Only the unit is deformed during contraction, so the zero set stays fixed. -/
theorem product_winding (V : Set (E 1)) (hV : IsOpen V) (h : 0 ∈ V)
    (Q : Pair.{0}) (q₀ : Q.space)
    (s : unitInterval × Q.space → Q.space) (cs : Continuous s)
    (hs : ∀ y, s (0,y) = q₀) (ht : ∀ y, s (1,y) = y)
    (m : ℕ) (hm : 0 < m) (u : V × Q.space → ℂ) (cu : Continuous u) (hu : ∀ z, u z ≠ 0)
    (t : (box (localPair V ⟨0,h⟩) Q).leftPair ⟶ plane)
    (he : ∀ z : V × Q.space, t.map z 0 = u z * z.1.val 0 ^ m)
    (a : HC plane 2) (ha : PositiveOrigin a) :
    ∃ b : HC (localPair V ⟨0,h⟩) 2,
      pull t 2 a = pull (first (localPair V ⟨0,h⟩) Q) 2 b ∧
      ∀ x : H (localPair V ⟨0,h⟩) 2,
        Betti.push (localMap Subtype.val hV.isOpenEmbedding_subtypeVal ⟨0,h⟩) 2 x =
          fundamentalPlane → Duality.evaluate _ 2 b x = (m : ℚ) := by
  let P := localPair V (⟨0,h⟩ : V)
  let i : P ⟶ (box P Q).leftPair :=
    ⟨TopCat.ofHom ⟨fun z => (z,q₀), continuous_id.prodMk continuous_const⟩,fun _ hz => hz⟩
  let t₀ := i ≫ t
  refine ⟨pull t₀ 2 a,?_,?_⟩
  · have H : PairHomotopy (first P Q ≫ t₀) t := by
      refine ⟨⟨⟨fun z : unitInterval × (V × Q.space) =>
        (t.map (z.2.1,s (z.1,z.2.2)) : E 1),?_⟩,?_,?_⟩,?_⟩
      · exact t.map.hom.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (cs.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      · intro z; exact congrArg (fun y => t.map (z.1,y)) (hs z.2)
      · intro z; exact congrArg (fun y => t.map (z.1,y)) (ht z.2)
      · intro r z; exact t.mapsTo (show z.val.1 ≠ (⟨0,h⟩ : V) from z.property)
    rw [Cap.pull_comp]
    apply (Duality.evaluate _ 2).injective
    apply LinearMap.ext
    intro z
    rw [pairing, pairing, Cap.push_homotopy H]
  · intro x hx
    have eq := windingThm V hV h m hm (fun y => u (y,q₀))
      (cu.comp (continuous_id.prodMk continuous_const)) (fun y => hu _) t₀
      (fun y => he (y,q₀)) a ha
    have hp : Duality.evaluate plane 2 a fundamentalPlane = 1 := ha _ (standard_rep 1 0)
    rw [eq, map_smul, LinearMap.smul_apply, pairing, hx, hp, smul_eq_mul, mul_one]

/-- Restrict the supported class to a chart mapping into a cap window.
This requires only a lift modulo the union of the two relative sets. -/
theorem chart_cap {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (h : Cap.Good D) (W : Cap.Window D) (T : Cap.Data) (e : Excisive T)
    (g : T.Map (Cap.localData W)) (p : ℕ) (j : ℤ)
    (a : HC (Cap.co D) p) (b : HC T.leftPair p)
    (ha : pull (g.leftMap ≫ Cap.restrict W) p a = b)
    (x : H D.rightPair j) (y : H T.unionPair j)
    (hy : Betti.push (g.unionMap ≫ Cap.exc W) j y = Betti.push (Cap.expand W) j x) :
    Betti.push (Cap.inc W) (j-p) (c D h p j a x) =
      Betti.push g.rightMap (j-p) (L.cap T e p j b y) := by
  rw [← Cap.push_comp] at hy
  rw [← ha, ← Cap.pull_comp, L.natural e (Cap.openLocal h W)]
  exact ((hc D h W).2 j).2 (Cap.openLocal h W) p a x _ hy

def slice (P Q : Pair.{0}) (x : P.space) : Q ⟶ (box P Q).rightPair :=
  ⟨TopCat.ofHom ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩,fun _ hy => hy⟩

lemma recover_slice (P Q : Pair.{0}) (x : P.space)
    (r : unitInterval × P.space → P.space) (cr : Continuous r)
    (h₀ : ∀ y, r (0,y) = x) (h₁ : ∀ y, r (1,y) = y)
    (q : ℕ) (z : H (box P Q).rightPair q) :
    Betti.push (slice P Q x) q (Betti.push (second P Q) q z) = z := by
  have H : PairHomotopy (second P Q ≫ slice P Q x) (𝟙 (box P Q).rightPair) := by
    refine ⟨⟨⟨fun t : unitInterval × (P.space × Q.space) => (r (t.1,t.2.1),t.2.2),
      (cr.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩,?_,?_⟩,?_⟩
    · intro y; exact Prod.ext (h₀ y.1) rfl
    · intro y; exact Prod.ext (h₁ y.1) rfl
    · intro _ y; exact y.property
  rw [composite,Cap.push_homotopy H]
  unfold Betti.push
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- In an open product chart the supported cap, viewed in the thickened
support pair, is m times the image of the tangential class. -/
theorem chart_multiplicity {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (hD : Cap.Good D) (W : Cap.Window D) (C : Cross.{0})
    (V : Set (E 1)) (hV : IsOpen V) (h : 0 ∈ V)
    (r : unitInterval × V → V) (cr : Continuous r)
    (hr₀ : ∀ y, r (0,y) = ⟨0,h⟩) (hr₁ : ∀ y, r (1,y) = y)
    (Q : Pair.{0}) (q₀ : Q.space)
    (s : unitInterval × Q.space → Q.space) (cs : Continuous s)
    (hs : ∀ y, s (0,y) = q₀) (ht : ∀ y, s (1,y) = y)
    (m : ℕ) (hm : 0 < m) (u : V × Q.space → ℂ) (cu : Continuous u) (hu : ∀ z, u z ≠ 0)
    (a : HC plane 2) (ha : PositiveOrigin a) (b : HC (Cap.co D) 2)
    (q : ℕ) (z : H D.rightPair (2+q : ℕ)) (y : H Q q) :
    let P := localPair V (⟨0,h⟩ : V)
    ∀ (x : H P 2), Betti.push (localMap Subtype.val hV.isOpenEmbedding_subtypeVal ⟨0,h⟩) 2 x =
      fundamentalPlane → ∀ (t : (box P Q).leftPair ⟶ plane),
    (∀ z : V × Q.space, t.map z 0 = u z * z.1.val 0 ^ m) →
    Excisive (box P Q) → ∀ g : (box P Q).Map (Cap.localData W),
    pull (g.leftMap ≫ Cap.restrict W) 2 b = pull t 2 a →
    Betti.push (g.unionMap ≫ Cap.exc W) (2+q : ℕ) (cross C P Q 2 q x y) =
      Betti.push (Cap.expand W) (2+q : ℕ) z →
    HEq (Betti.push (Cap.inc W) (((2+q : ℕ) : ℤ)-2) (c D hD 2 (2+q : ℕ) b z))
      ((m : ℚ) • Betti.push (slice P Q (⟨0,h⟩ : V) ≫ g.rightMap) q y) := by
  intro P x hx t he e g hb hz
  obtain ⟨v,hv,hmul⟩ := product_winding V hV h Q q₀ s cs hs ht m hm u cu hu t he a ha
  have hc' := chart_cap hc hD W (box P Q) e g 2 (2+q : ℕ) b _ (hb.trans hv) z _ hz
  let w := reducedCap L (box P Q) e 2 q (pull (first P Q) 2 v) (cross C P Q 2 q x y)
  have hw : Betti.push (second P Q) q w = (m : ℚ) • y :=
    (transverse L C P Q e 2 q v x y).trans (congrArg (fun t : ℚ => t • y) (hmul x hx))
  have hr := recover_slice P Q (⟨0,h⟩ : V) r cr hr₀ hr₁ q w
  rw [hw,map_smul] at hr
  have tr {i j : ℤ} (eq : i = j) (v : H (box P Q).rightPair i) :
      HEq (Betti.push g.rightMap i v)
        (Betti.push g.rightMap j (eq ▸ v : H (box P Q).rightPair j)) := by
    subst j
    rfl
  refine HEq.trans (heq_of_eq hc') ?_
  refine HEq.trans (tr (by omega : ((2+q : ℕ) : ℤ) - 2 = q) _) ?_
  apply heq_of_eq
  change Betti.push g.rightMap q w = _
  rw [← hr,map_smul,composite]


/-- A transverse cut K is closed in the ambient compactification. Only its
intersection with the open chart matters, provided its rim misses the support. -/
structure Tube (D : Cap.Data) {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (s : S) (t : T) where
  f : S × T → D.space
  emb : IsOpenEmbedding f
  support : ∀ x, f x ∈ D.left ↔ x.1 = s
  K : Set D.space
  closed : IsClosed K
  cut : ∀ x, f x ∈ K ↔ x.2 = t
  rim : D.left ∩ K ⊆ range f
  away : Disjoint D.right K

namespace Tube
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {s : S} {t : T} {D : Cap.Data} (A : Tube D s t)

def tangent (y : T) : D.left := ⟨A.f (s,y),(A.support _).mpr rfl⟩

lemma tangent_open : IsOpenEmbedding A.tangent := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (A.emb.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  · exact fun _ _ e => congrArg Prod.snd (A.emb.injective (congrArg Subtype.val e))
  intro B hb
  have h : A.tangent '' B = Subtype.val ⁻¹' (A.f '' (Prod.snd ⁻¹' B)) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(s,z),hz,rfl⟩
    · rintro ⟨⟨x,z⟩,hz,he⟩
      have hx : x = s := (A.support (x,z)).mp (he.symm ▸ y.property)
      subst x
      exact ⟨z,hz,Subtype.ext he⟩
  rw [h]
  exact (A.emb.isOpenMap _ (hb.preimage continuous_snd)).preimage continuous_subtype_val

lemma meet {x : D.space} (h : x ∈ D.left) (k : x ∈ A.K) : x = A.f (s,t) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := A.rim ⟨h,k⟩
  exact congrArg A.f (Prod.ext ((A.support _).mp h) ((A.cut _).mp k))

lemma center_out : A.f (s,t) ∉ D.right :=
  fun h => Set.disjoint_left.mp A.away h ((A.cut _).mpr rfl)

def window : Cap.Window D where
  U := range A.f ∪ A.Kᶜ
  V := A.Kᶜ
  inside := by
    rw [(A.emb.isOpen_range.union A.closed.isOpen_compl).interior_eq]
    intro x hx
    exact or_iff_not_imp_right.mpr fun h => A.rim ⟨hx,not_not.mp h⟩
  boundary := fun _ hx => Set.disjoint_left.mp A.away hx
  opened := A.closed.isOpen_compl

abbrev triad (s : S) (t : T) := box (localPair S s) (localPair T t)

def lift (x : S × T) : A.window.U := ⟨A.f x, Or.inl (mem_range_self x)⟩

lemma lift_open : IsOpenEmbedding A.lift := by
  have ho : IsOpen A.window.U := A.emb.isOpen_range.union A.closed.isOpen_compl
  exact ho.isOpenEmbedding_subtypeVal.of_comp _ A.emb

def chart : (triad s t).Map (Cap.localData A.window) :=
  ⟨TopCat.ofHom ⟨A.lift,A.lift_open.continuous⟩,
    fun x hx hy => hx ((A.support x).mp hy), fun x hx hy => hx ((A.cut x).mp hy)⟩

def test : localPair D.left (A.tangent t) ⟶ (Cap.localData A.window).rightPair :=
  ⟨(Cap.inc A.window).map,fun x hx k => hx (Subtype.ext (A.meet x.property k))⟩

lemma chart_right (q : ℕ) : Function.Bijective (Betti.push A.chart.rightMap q) := by
  let K : Set A.window.U := Subtype.val ⁻¹' A.K
  have hk : IsClosed K := A.closed.preimage continuous_subtype_val
  have hr : K ⊆ range A.lift := by
    rintro ⟨x,hx⟩ h
    obtain ⟨y,hy⟩ := hx.resolve_right (fun n => n h)
    exact ⟨y,Subtype.ext hy⟩
  let F := relativeHomologyFunctor ℚ ℚ q
  let i := Duality.pairIso (triad s t).rightPair
    (supportedPair (range A.lift) (Subtype.val ⁻¹' K))
    A.lift_open.toIsEmbedding.toHomeomorph (fun x => not_congr (A.cut x))
  let j := P202.LocalOrientation.openSupportInclusion (range A.lift) K
  have : IsIso (F.map j) := P202.LocalOrientation.openSupportInclusion_isIso ℚ _
    A.lift_open.isOpen_range K hk hr q
  have : IsIso (F.map (i.hom ≫ j)) := by rw [F.map_comp]; infer_instance
  exact (asIso (F.map (i.hom ≫ j))).toLinearEquiv.bijective

/-- Restrict a chart to a relatively compact transverse disk. The rim
is the only part added to the cut when taking the larger compact disk. -/
def ofCompact [T2Space D.space] {R : Type} [TopologicalSpace R]
    (f : R × T → D.space) (hf : IsOpenEmbedding f) (i : S → R)
    (hi : IsOpenEmbedding i) (s : S) (t : T)
    (hs : ∀ x, f x ∈ D.left ↔ x.1 = i s)
    (hb : ∀ x, f x ∉ D.right) (B : Set R) (hB : IsCompact B) (hsub : range i ⊆ B) :
    Tube D s t where
  f := f ∘ Prod.map i id
  emb := hf.comp (hi.prodMap .id)
  support x := (hs _).trans hi.injective.eq_iff
  K := (fun y => f (y,t)) '' B
  closed := (hB.image (hf.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed
  cut x := by
    constructor
    · rintro ⟨y,_,he⟩
      exact congrArg Prod.snd (hf.injective he.symm)
    · rintro (he : x.2 = t)
      exact ⟨i x.1,hsub (mem_range_self _),congrArg f (Prod.ext rfl he.symm)⟩
  rim := by
    rintro _ ⟨hx,y,hy,rfl⟩
    exact ⟨(s,t),congrArg f (Prod.ext ((hs _).mp hx).symm rfl)⟩
  away := Set.disjoint_left.mpr (by
    rintro _ hx ⟨y,_,rfl⟩
    exact hb _ hx)

open ProductOrientation ComplexOrientation

lemma test_injective (hD : Cap.Good D) (q : ℕ) :
    Function.Injective (Betti.push A.test q) := by
  have := hD.2.1
  have sur : Function.Surjective (Betti.push (localMap A.tangent A.tangent_open t) q) :=
    (at_bijective A.tangent_open t _ rfl q).2
  intro x y e
  obtain ⟨x,rfl⟩ := sur x
  obtain ⟨y,rfl⟩ := sur y
  let i := slice (localPair S s) (localPair T t) s
  have sq : localMap A.tangent A.tangent_open t ≫ A.test = i ≫ A.chart.rightMap :=
    PairMap.ext _ _ rfl
  rw [composite,composite,sq,← composite,← composite] at e
  have h := congrArg (Betti.push (second (localPair S s) (localPair T t)) q)
    ((A.chart_right q).1 e)
  have hi : i ≫ second (localPair S s) (localPair T t) = 𝟙 (localPair T t) :=
    PairMap.ext _ _ rfl
  rw [composite,composite,hi] at h
  unfold Betti.push at h
  rw [CategoryTheory.Functor.map_id] at h
  exact congrArg _ (show x = y from h)

/-- The relative set after enlargement is exactly the punctured space. -/
def enlarge : localPair D.space (A.f (s,t)) ⟶ Cap.large A.window :=
  ⟨𝟙 _, by
    intro x hx
    by_cases hl : x ∈ D.left
    · exact Or.inr (fun hk => hx (A.meet hl hk))
    · exact Or.inl hl⟩

lemma lift_eq (q : ℕ) (z : H D.rightPair q) (w : H (triad s t).unionPair q)
    (hw : Betti.push (asLocal s t ≫ localMap A.f A.emb (s,t)) q w =
      Betti.push (point D.rightPair _ A.center_out) q z) :
    Betti.push (A.chart.unionMap ≫ Cap.exc A.window) q w =
      Betti.push (Cap.expand A.window) q z := by
  have e := congrArg (Betti.push A.enlarge q) hw
  rw [composite,composite] at e
  exact e

/-- Recover a value in the support itself from a calculation in the
relative pair of the window. -/
lemma value (hD : Cap.Good D) (n : ℤ) (q : ℕ) (hn : n = q)
    (z : H (Cap.out D) n) (y : H (localPair T t) q) (m : ℚ)
    (hz : HEq (Betti.push (Cap.inc A.window) n z)
      (m • Betti.push (slice (localPair S s) (localPair T t) s ≫ A.chart.rightMap) q y)) :
    HEq (Betti.push (point (Cap.out D) (A.tangent t) A.center_out) n z)
      (m • Betti.push (localMap A.tangent A.tangent_open t) q y) := by
  subst n
  apply heq_of_eq
  apply A.test_injective hD
  rw [map_smul,composite,composite]
  exact eq_of_heq hz

end Tube

section Orientation
open ProductOrientation ComplexOrientation
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {P : Pair.{0}}

lemma shuffle_value {b : ℕ} {g : S → E b} {l : T → E d}
    (s : S) (t : T) (C : Cross.{0}) (hg : IsOpenEmbedding g) (hl : IsOpenEmbedding l)
    (hp : IsOpenEmbedding (paired g l))
    (x : H (localPair S s) (2*b : ℕ)) (y : H (localPair T t) (2*d : ℕ))
    (hx : Betti.push (localMap g hg s) (2*b : ℕ) x = standardClass b (g s))
    (hy : Betti.push (localMap l hl t) (2*d : ℕ) y = standardClass d (l t)) :
    Represents (localPair (E (b+d)) (paired g l (s,t))) (2*(b+d))
      (Finsupp.single (positiveSimplex (b+d) (paired g l (s,t))) 1)
      (Betti.push (localMap (paired g l) hp (s,t)) (2*(b+d) : ℕ)
        (reindex (P := localPair (S × T) (s,t)) (show 2*b+2*d = 2*(b+d) by omega)
          (Betti.push (asLocal s t) (2*b+2*d : ℕ)
            (cross C (localPair S s) (localPair T t) (2*b) (2*d) x y)))) := by
  have rep {n : ℕ} (a : E n) (w : H (localPair (E n) a) (2*n : ℕ))
      (hw : w = standardClass n a) :
      Represents (localPair (E n) a) (2*n) (Finsupp.single (positiveSimplex n a) 1) w :=
    hw.symm ▸ standard_rep n a
  have hrep := ComplexShuffle.productThm C b d (g s) (l t) _ _ _ (centered _) (centered _)
    (centered _) _ _ (rep _ _ hx) (rep _ _ hy)
  have sq : asLocal s t ≫ localMap (paired g l) hp (s,t) =
      boxMap (localMap g hg s) (localMap l hl t) ≫ ComplexShuffle.concat (g s) (l t) :=
    PairMap.ext _ _ rfl
  rw [push_reindex,push_comp_apply,sq,← push_comp_apply,cross_natural]
  exact hrep

lemma from_normalized {n k : ℕ} (e : n = 2*k)
    {f : S → P.space} {g : S → E k} (s : S)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hout : f s ∉ P.subspace)
    (z : H P n) (w : H (localPair S s) n)
    (hz : Normalized (P := P) f g s (reindex (P := P) e z))
    (hw : Represents (localPair (E k) (g s)) (2*k) (Finsupp.single (positiveSimplex k (g s)) 1)
      (Betti.push (localMap g hg s) (2*k : ℕ) (reindex (P := localPair S s) e w))) :
    Betti.push (localMap f hf s) n w = Betti.push (point P _ hout) n z := by
  subst n
  obtain ⟨_,_,_,v,hv,hr⟩ := hz
  have eq : w = v := local_injective _ hg s (2*k) (Shuffles.rep_unique hw hr)
  exact (congrArg (Betti.push (localMap f hf s) (2*k : ℕ)) eq).trans hv

/-- A positive value in compatible product coordinates is a shuffle of
the given positive values on the two coordinate disks. -/
lemma normalized_lift {b : ℕ} {f : S × T → P.space} {g : S → E b} {l : T → E d}
    (s : S) (t : T) (C : Cross.{0}) (hg : IsOpenEmbedding g) (hl : IsOpenEmbedding l)
    (hf : IsOpenEmbedding f) (hout : f (s,t) ∉ P.subspace)
    (z : H P (2*b+2*d : ℕ))
    (hz : Normalized (P := P) f (paired g l) (s,t)
      (reindex (P := P) (show 2*b+2*d = 2*(b+d) by omega) z))
    (x : H (localPair S s) (2*b : ℕ)) (y : H (localPair T t) (2*d : ℕ))
    (hx : Betti.push (localMap g hg s) (2*b : ℕ) x = standardClass b (g s))
    (hy : Betti.push (localMap l hl t) (2*d : ℕ) y = standardClass d (l t)) :
    Betti.push (asLocal s t ≫ localMap f hf (s,t)) (2*b+2*d : ℕ)
      (cross C _ _ (2*b) (2*d) x y) = Betti.push (point P _ hout) (2*b+2*d : ℕ) z := by
  rw [← composite]
  exact from_normalized (P := P) (show 2*b+2*d = 2*(b+d) by omega)
    (s,t) hf (paired_open hg hl) hout z _ hz (shuffle_value s t C hg hl _ x y hx hy)

/-- A smooth transverse product chart determines the local homology value
of the supported cap. The tangential class is characterized in its own
complex coordinates. -/
theorem tube_multiplicity {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (hD : Cap.Good D) (V : Set (E 1)) (hV : IsOpen V) (h : 0 ∈ V)
    (r : unitInterval × V → V) (cr : Continuous r)
    (hr₀ : ∀ y, r (0,y) = ⟨0,h⟩) (hr₁ : ∀ y, r (1,y) = y)
    (t : T) (s : unitInterval × T → T) (cs : Continuous s)
    (hs : ∀ y, s (0,y) = t) (ht : ∀ y, s (1,y) = y)
    (A : Tube D (⟨0,h⟩ : V) t) (l : T → E d) (hl : IsOpenEmbedding l)
    (m : ℕ) (hm : 0 < m) (u : V × T → ℂ) (cu : Continuous u) (hu : ∀ z, u z ≠ 0)
    (a : HC plane 2) (ha : PositiveOrigin a) (b : HC (Cap.co D) 2)
    (k : (Tube.triad (⟨0,h⟩ : V) t).leftPair ⟶ plane)
    (he : ∀ z : V × T, k.map z 0 = u z * z.1.val 0 ^ m)
    (hb : pull (A.chart.leftMap ≫ Cap.restrict A.window) 2 b = pull k 2 a)
    (z : H D.rightPair (2+2*d : ℕ))
    (hz : Normalized (P := D.rightPair) A.f (paired Subtype.val l) (⟨0,h⟩,t)
      (reindex (P := D.rightPair) (show 2+2*d = 2*(1+d) by omega) z))
    (y : H (localPair T t) (2*d : ℕ))
    (hy : Betti.push (localMap l hl t) (2*d : ℕ) y = standardClass d (l t)) :
    HEq (Betti.push (point (Cap.out D) (A.tangent t) A.center_out) (((2+2*d : ℕ) : ℤ)-2)
      (c D hD 2 (2+2*d : ℕ) b z))
      ((m : ℚ) • Betti.push (localMap A.tangent A.tangent_open t) (2*d : ℕ) y) := by
  let o : V := ⟨0,h⟩
  have : T2Space T := hl.toIsEmbedding.t2Space
  obtain ⟨C⟩ := relativeKunnethThm.{0}.1
  obtain ⟨x,hx⟩ := (at_bijective hV.isOpenEmbedding_subtypeVal o _ rfl 2).2 fundamentalPlane
  have e : Excisive (Tube.triad o t) := by
    apply openComparisonThm
    exact ⟨(isClosed_singleton (x := o)).isOpen_compl.preimage continuous_fst,
      (isClosed_singleton (x := t)).isOpen_compl.preimage continuous_snd⟩
  have lift := normalized_lift o t C hV.isOpenEmbedding_subtypeVal hl A.emb
    (P := D.rightPair) A.center_out z hz x y hx hy
  apply A.value hD _ _ (by omega)
  exact chart_multiplicity hc hD A.window C V hV h r cr hr₀ hr₁ (localPair T t) t
    s cs hs ht m hm u cu hu a ha b (2*d) z y x hx k he e A.chart hb
    (A.lift_eq _ z _ lift)

end Orientation

section Output
open P202.Cellular P202Specs.RelativeParametrizations.Simplicial

/-- Intersect the boundary subcomplex with the support subcomplex. -/
lemma out_polyhedral {D : Cap.Data} (h : Compatible D) : Polyhedral (Cap.out D) := by
  obtain ⟨m,K,A,B,e,ha,hb⟩ := h
  let C : P202.Cellular.AbstractSimplicialComplex (Fin m) :=
    ⟨A.complex.simplices ∩ B.complex.simplices,fun s hs => A.complex.nonempty s hs.1,
      fun hs ht hn => ⟨A.complex.face hs.1 ht hn,B.complex.face hs.2 ht hn⟩⟩
  let L : Subcomplex A.complex := ⟨C,fun _ hs => hs.1⟩
  have iffA (x : D.space) : x ∈ D.left ↔ e x ∈ A.carrier K := Set.ext_iff.mp ha x
  let i : A.complex.Realization → K.Realization := fun z => ⟨z.val,A.subset z.property⟩
  have ci : Continuous i := (P202.Topology.finiteRealization_coordinateEmbedding K (Set.toFinite _)).continuous_iff.mpr
    (continuous_pi fun v => P202.Topology.continuous_realization_weight A.complex v)
  let f : D.left ≃ₜ A.complex.Realization :=
    { toFun := fun x => ⟨(e x.val).val,(iffA _).mp x.property⟩
      invFun := fun z => ⟨e.symm (i z),(iffA _).mpr (by rw [e.apply_symm_apply]; exact z.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun z => Subtype.ext (congrArg (fun x : K.Realization => x.val) (e.apply_symm_apply (i z)))
      continuous_toFun := (P202.Topology.finiteRealization_coordinateEmbedding A.complex (Set.toFinite _)).continuous_iff.mpr
        (continuous_pi fun v => (P202.Topology.continuous_realization_weight K v).comp (e.continuous.comp continuous_subtype_val))
      continuous_invFun := (e.symm.continuous.comp ci).subtype_mk _ }
  refine ⟨m,A.complex,L,f,?_⟩
  ext x
  exact (Set.ext_iff.mp hb x.val).trans
    ⟨fun hx => ⟨(iffA _).mp x.property,hx⟩,fun hx => hx.2⟩

open GeoVolumeTwo.Analytification

lemma support_model {D : Cap.Data} (h : Cap.Good D) {X Y : Variety}
    (M : Model X D.rightPair) (j : Y ⟶ X) [IsClosedImmersion j.left]
    (hs : ∀ x, M.incl x ∈ D.left ↔ underlying x ∈ range j.left.base) :
    ∃ N : Model Y (Cap.out D), ∀ y, (N.incl y).val = M.incl (Analytification.push j y) := by
  have := h.1
  have := h.2.1
  let := isCompact_iff_compactSpace.mp h.2.2.1.isCompact
  obtain ⟨hj,hr⟩ := immersion_points j
  let f : Points Y → D.left := fun y =>
    ⟨M.incl (Analytification.push j y),(hs _).mpr (show Analytification.push j y ∈
      underlying ⁻¹' range j.left.base from hr ▸ mem_range_self _)⟩
  have he : IsEmbedding f := IsEmbedding.of_comp
    (g := Subtype.val) (M.embedding.continuous.comp hj.continuous |>.subtype_mk _)
    continuous_subtype_val (M.embedding.isEmbedding.comp hj)
  have hi : range f = (Subtype.val ⁻¹' D.right : Set D.left)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact outside M _
    · intro hx
      obtain ⟨p,hp⟩ := (show x.val ∈ range M.incl from M.image.symm ▸ hx)
      have hm : p ∈ range (Analytification.push j) := by
        rw [hr]
        exact (hs p).mp (hp.symm ▸ x.property)
      obtain ⟨y,rfl⟩ := hm
      exact ⟨y,Subtype.ext hp⟩
  have ho : IsOpen (range f) := hi.symm ▸
    (h.2.2.2.1.preimage continuous_subtype_val).isOpen_compl
  exact ⟨⟨inferInstanceAs (CompactSpace D.left),inferInstanceAs (T2Space D.left),
    out_polyhedral h.2.2.2.2,f,⟨he,ho⟩,hi⟩,fun _ => rfl⟩

namespace Components
open Scheme.IdealSheafData
variable [Finite I] (B : Components X D M d I)

def closedSet : TopologicalSpace.Closeds X.left :=
  ⟨⋃ r, closure {B.η r},isClosed_iUnion_of_finite fun _ => isClosed_closure⟩

abbrev reduced : Variety :=
  Over.mk ((vanishingIdeal B.closedSet).subschemeι ≫ X.hom)

def inclusion : B.reduced ⟶ X := Over.homMk (vanishingIdeal B.closedSet).subschemeι rfl

lemma inclusion_closed : IsClosedImmersion B.inclusion.left :=
  inferInstanceAs (IsClosedImmersion (vanishingIdeal B.closedSet).subschemeι)

lemma inclusion_range : range B.inclusion.left.base = ⋃ r, closure {B.η r} := by
  change range (vanishingIdeal B.closedSet).subschemeι = _
  rw [range_subschemeι,coe_support_vanishingIdeal]
  rfl

lemma model (h : Cap.Good D) :
    ∃ N : Model B.reduced (Cap.out D),
      ∀ y, (N.incl y).val = M.incl (Analytification.push B.inclusion y) := by
  have := B.inclusion_closed
  apply support_model h M B.inclusion
  intro x
  rw [B.support,B.inclusion_range,Set.mem_iUnion]

lemma reduced_good (hx : good X) : good B.reduced := by
  obtain ⟨hl,hq,hs⟩ := hx
  have := B.inclusion_closed
  unfold good
  rw [← Over.w B.inclusion]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end Components
end Output

section ComponentValues
open ProductOrientation

/-- A closed component has at most one preimage of an interior point,
even if its compactifying boundary has nontrivial fibres. -/
lemma Components.unique {B : Components X D M d I} (r : I) (x y : (B.C r).pair.space)
    (h : (B.C r).inclusion.map x ∉ (Cap.out D).subspace)
    (e : (B.C r).inclusion.map y = (B.C r).inclusion.map x) : y = x := by
  have := B.closed r
  have hx : x ∈ range (B.C r).model.incl := by
    rw [(B.C r).model.image]
    exact fun h' => h ((B.C r).inclusion.mapsTo h')
  have hy : y ∈ range (B.C r).model.incl := by
    rw [(B.C r).model.image]
    exact fun h' => h (e ▸ (B.C r).inclusion.mapsTo h')
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have he := congrArg Subtype.val e
  rw [B.presents,B.presents] at he
  exact congrArg _ ((immersion_points (B.i r)).1.injective (M.embedding.injective he))

lemma component_value {P Q : Pair.{0}} (i : P ⟶ Q)
    {T : Type} [TopologicalSpace T] {t : T} {f : T → P.space} {g : T → Q.space}
    (hg : IsOpenEmbedding g) (ho : g t ∉ Q.subspace)
    (he : ∀ x, i.map (f x) = g x) (hu : ∀ x, i.map x = g t → x = f t)
    {l : T → E d} {w : H P (2*d : ℕ)} (hw : Normalized (P := P) f l t w) :
    ∃ y : H (localPair T t) (2*d : ℕ), ∃ hl : IsOpenEmbedding l,
      Betti.push (localMap l hl t) (2*d : ℕ) y = standardClass d (l t) ∧
      Betti.push (point Q _ ho) (2*d : ℕ) (Betti.push i (2*d : ℕ) w) =
        Betti.push (localMap g hg t) (2*d : ℕ) y := by
  obtain ⟨hf,hl,hp,y,hy,hr⟩ := hw
  refine ⟨y,hl,Shuffles.rep_unique hr (standard_rep d (l t)),?_⟩
  let j : localPair P.space (f t) ⟶ localPair Q.space (g t) :=
    ⟨i.map,fun x hx h => hx (hu x h)⟩
  have sq : localMap f hf t ≫ j = localMap g hg t := by
    apply PairMap.ext
    ext x
    exact he x
  rw [← sq, ← composite,hy,composite,composite]
  rfl

lemma off_component {P Q : Pair.{0}} (i : P ⟶ Q) (q : ℕ)
    {x : Q.space} (hx : x ∉ Q.subspace) (h : x ∉ range i.map) (w : H P q) :
    Betti.push (point Q _ hx) q (Betti.push i q w) = 0 := by
  have hr : ∀ y, (i ≫ point Q _ hx).map y ∈ (localPair Q.space x).subspace :=
    fun y he => h ⟨y,he⟩
  rw [composite]
  unfold Betti.push
  rw [P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset ℚ ℚ _ hr]
  rfl

end ComponentValues

/-- Geometric data on the smooth locus of a single branch. Both systems
of étale coordinates are given before taking any homology classes. -/
structure BranchChart (N : Model X D.rightPair) (C : I → Component (Cap.out D) d)
    (n : I → ℚ) (a : HC plane 2) (b : HC (Cap.co D) 2) (x : D.left) where
  index : I
  V : Set (E 1)
  opened : IsOpen V
  center : 0 ∈ V
  contract : unitInterval × V → V
  cont : Continuous contract
  start : ∀ y, contract (0,y) = ⟨0,center⟩
  finish : ∀ y, contract (1,y) = y
  T : Type
  [top : TopologicalSpace T]
  t : T
  deform : unitInterval × T → T
  cont' : Continuous deform
  start' : ∀ y, deform (0,y) = t
  finish' : ∀ y, deform (1,y) = y
  tube : Tube D (⟨0,center⟩ : V) t
  atPoint : tube.tangent t = x
  l : T → E d
  openCoord : IsOpenEmbedding l
  U : Variety
  j : U ⟶ X
  hj : IsOpenImmersion j.left
  p : U ⟶ A (1+d)
  hp : Etale p.left
  α : V × T → Points U
  hα : IsOpenEmbedding α
  ambient : (fun y => N.incl (Analytification.push j (α y))) = tube.f
  ambientCoord : (fun y => coords (1+d) (Analytification.push p (α y))) =
    ProductOrientation.paired Subtype.val l
  W : Variety
  i : W ⟶ (C index).scheme
  hi : IsOpenImmersion i.left
  q : W ⟶ A d
  hq : Etale q.left
  β : T → Points W
  hβ : IsOpenEmbedding β
  tangential : ∀ y, (C index).inclusion.map
    ((C index).model.incl (Analytification.push i (β y))) = tube.tangent y
  tangentCoord : (fun y => coords d (Analytification.push q (β y))) = l
  single : ∀ y, (C index).inclusion.map y = x →
    y = (C index).model.incl (Analytification.push i (β t))
  avoids : ∀ r, r ≠ index → x ∉ range (C r).inclusion.map
  m : ℕ
  positive : 0 < m
  order : n index = (m : ℚ)
  unit : V × T → ℂ
  continuous : Continuous unit
  nonzero : ∀ y, unit y ≠ 0
  k : (Tube.triad (⟨0,center⟩ : V) t).leftPair ⟶ plane
  equation : ∀ y : V × T, k.map y 0 = unit y * y.1.val 0 ^ m
  pullback : pull (tube.chart.leftMap ≫ Cap.restrict tube.window) 2 b = pull k 2 a

section Geometric
open ProductOrientation
attribute [local instance] BranchChart.top

lemma positive_reindex {P : Pair.{0}} (N : Model X P) {n m : ℕ} (h : n = m)
    {z : H P (2*n : ℕ)} (hz : Positive N n z) :
    Positive N m (reindex (P := P) (congrArg (2 * ·) h) z) := by
  subst m
  exact hz

lemma reindex_twice {P : Pair.{0}} {n m k : ℕ} (e : n = m) (h : m = k)
    (z : H P n) :
    reindex (P := P) h (reindex (P := P) e z) = reindex (P := P) (e.trans h) z := by
  subst m k
  rfl

lemma BranchChart.oriented {C : I → Component (Cap.out D) d}
    {n : I → ℚ} {a : HC plane 2} {b : HC (Cap.co D) 2} {x : D.left}
    (B : BranchChart M C n a b x) {z : H D.rightPair (2*(d+1) : ℕ)}
    (hz : Positive M (d+1) z) :
    Normalized (P := D.rightPair) B.tube.f (paired Subtype.val B.l) (⟨0,B.center⟩,B.t)
      (reindex (P := D.rightPair) (show 2+2*d = 2*(1+d) by omega)
        (reindex (P := D.rightPair) (show 2*(d+1) = 2+2*d by omega) z)) := by
  rw [reindex_twice]
  have he : IsOpenEmbedding (fun y => coords (1+d) (Analytification.push B.p (B.α y))) := by
    rw [B.ambientCoord]
    exact paired_open B.opened.isOpenEmbedding_subtypeVal B.openCoord
  have h := normalized_of_positive M (positive_reindex M (Nat.add_comm d 1) hz)
    B.j B.p B.hj B.hp B.α B.hα (⟨0,B.center⟩,B.t) he
  rw [B.ambient,B.ambientCoord] at h
  exact h

variable {L : Mixed.{0}} {c : Cap.Operation} {C : I → Component (Cap.out D) d}
  {n : I → ℚ} {a : HC plane 2} {b : HC (Cap.co D) 2}

private lemma transfer_point {P : Pair.{0}} {x x' : P.space} (h : x = x')
    (hx : x ∉ P.subspace) (hx' : x' ∉ P.subspace) {i j : ℤ} {z : H P i} {w : H P j}
    (e : HEq (Betti.push (point P x hx) i z) (Betti.push (point P x hx) j w)) :
    HEq (Betti.push (point P x' hx') i z) (Betti.push (point P x' hx') j w) := by
  subst x'
  exact e

lemma BranchChart.local_eq [Fintype I] (hc : Cap.formula L c) (h : Cap.Good D)
    (ha : PositiveOrigin a) {x : D.left} (hx : x ∉ (Cap.out D).subspace)
    (B : BranchChart M C n a b x) {z : H D.rightPair (2*(d+1) : ℕ)}
    (hz : Positive M (d+1) z)
    (w : ∀ i, H (C i).pair (2*d : ℕ)) (hw : ∀ i, Positive (C i).model d (w i)) :
    HEq (Betti.push (point (Cap.out D) x hx) (((2+2*d : ℕ) : ℤ)-2)
      (c D h 2 (2+2*d : ℕ) b (reindex (P := D.rightPair) (by omega) z)))
      (Betti.push (point (Cap.out D) x hx) (2*d : ℕ)
        (∑ i, n i • Betti.push (C i).inclusion (2*d : ℕ) (w i))) := by
  have he : IsOpenEmbedding (fun y => coords d (Analytification.push B.q (B.β y))) :=
    B.tangentCoord.symm ▸ B.openCoord
  have ht := normalized_of_positive (C B.index).model (hw B.index)
    B.i B.q B.hi B.hq B.β B.hβ B.t he
  rw [B.tangentCoord] at ht
  have single : ∀ y, (C B.index).inclusion.map y = B.tube.tangent B.t →
      y = (C B.index).model.incl (Analytification.push B.i (B.β B.t)) :=
    fun y e => B.single y (e.trans B.atPoint)
  obtain ⟨y,hl,hy,eq⟩ := component_value (C B.index).inclusion B.tube.tangent_open
    B.tube.center_out B.tangential single ht
  have val := tube_multiplicity hc h B.V B.opened B.center B.contract B.cont B.start B.finish
    B.t B.deform B.cont' B.start' B.finish' B.tube B.l hl B.m B.positive B.unit
    B.continuous B.nonzero a ha b B.k B.equation B.pullback _ (B.oriented hz) y hy
  refine transfer_point (P := Cap.out D) B.atPoint B.tube.center_out hx ?_
  rw [map_sum,Finset.sum_eq_single B.index]
  · rw [map_smul, B.order]
    exact val.trans (heq_of_eq (congrArg ((B.m : ℚ) • ·) eq.symm))
  · intro i _ hi
    rw [map_smul,off_component _ _ B.tube.center_out (by rw [B.atPoint]; exact B.avoids i hi),smul_zero]
  · simp

end Geometric

section BranchFactor
open private dvr_at_codimOne from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private genericStalkMap_algebraMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
lemma stalk_factor {Y Z : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]
    [IsLocallyNoetherian Y] (hn : Y.IsNormal) (f : Y ⟶ Z) [IsDominant f]
    (x : Y) (hx : Order.coheight x = 1) (q : nonZeroDivisors (Z.presheaf.stalk (f x)))
    (hu : ¬ IsUnit q.val) :
    ∃ (π : Y.presheaf.stalk x) (u : (Y.presheaf.stalk x)ˣ) (m : ℕ),
      Irreducible π ∧ 0 < m ∧ f.stalkMap x q.val = u.val * π ^ m ∧
      Scheme.ord (genericStalkMap f (algebraMap (Z.presheaf.stalk (f x)) Z.functionField q.val))
        x = (m : ℤ) := by
  let R := Y.presheaf.stalk x
  let : IsDiscreteValuationRing R := dvr_at_codimOne hn x hx
  have hnz : algebraMap R Y.functionField (f.stalkMap x q.val) ≠ 0 := by
    rw [← genericStalkMap_algebraMap]
    exact ((IsLocalization.map_units Z.functionField q).map (genericStalkMap f).hom).ne_zero
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (mt IsFractionRing.to_map_eq_zero_iff.mpr hnz) hπ
  refine ⟨π,u,m,hπ,?_,he,?_⟩
  · by_contra! hm
    apply hu
    apply isUnit_of_map_unit (f.stalkMap x).hom
    rw [Nat.eq_zero_of_le_zero hm,pow_zero,mul_one] at he
    exact he.symm ▸ u.isUnit
  rw [genericStalkMap_algebraMap]
  apply (Scheme.ord_eq_iff hx hnz).mpr
  change Ring.ordFrac R (algebraMap R Y.functionField (f.stalkMap x q.val)) = _
  rw [he,map_mul,map_pow,map_mul,map_pow,
    Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing.mp u.isUnit,one_mul,
    Ring.ordFrac_irreducible hπ,← WithZero.exp_nsmul,nsmul_eq_mul,mul_one]
  rfl


end BranchFactor


section Disks
open Metric
variable {d : ℕ}
def radial (a : E d) {r : ℝ} (_hr : 0 < r) :
    unitInterval × ball a r → ball a r := fun x =>
  ⟨a + x.1.val • (x.2.val - a), by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg x.1.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) x.1.property.2)
      (by rw [← dist_eq_norm]; exact x.2.property)⟩

lemma radial_cont (a : E d) {r : ℝ} (hr : 0 < r) : Continuous (radial a hr) :=
  (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
    ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).subtype_mk _

lemma radial_start (a : E d) {r : ℝ} (hr : 0 < r) (x : ball a r) :
    radial a hr (0,x) = ⟨a,mem_ball_self hr⟩ := by
  apply Subtype.ext
  simp [radial]

lemma radial_end (a : E d) {r : ℝ} (hr : 0 < r) (x : ball a r) :
    radial a hr (1,x) = x := by
  apply Subtype.ext
  simp [radial]

lemma disk_compact (a : E d) {r : ℝ} (hr : 0 < r) :
    ∃ B : Set (ball a r), IsCompact B ∧
      range (Set.inclusion (ball_subset_ball (half_le_self hr.le) :
        ball a (r/2) ⊆ ball a r)) ⊆ B := by
  let i := Set.inclusion (closedBall_subset_ball (half_lt_self hr) :
    closedBall a (r/2) ⊆ ball a r)
  let := isCompact_iff_compactSpace.mp (isCompact_closedBall a (r/2))
  refine ⟨range i,isCompact_range (continuous_subtype_val.subtype_mk _),?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,ball_subset_closedBall x.property⟩,rfl⟩

variable {S T R : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace R]

lemma lift_patch {f : S → T} {I : Set S} (hi : IsOpen I)
    (hf : IsOpenEmbedding (fun x : I => f x.val))
    {g : R → T} (hg : IsOpenEmbedding g) (h : ∀ x, g x ∈ f '' I) :
    ∃ a : R → S, IsOpenEmbedding a ∧ ∀ x, a x ∈ I ∧ f (a x) = g x := by
  let e := hf.toIsEmbedding.toHomeomorph
  have hm (x : R) : g x ∈ range (fun y : I => f y.val) := by
    obtain ⟨y,hy,he⟩ := h x
    exact ⟨⟨y,hy⟩,he⟩
  let k := fun x => (⟨g x,hm x⟩ : range (fun y : I => f y.val))
  have hk : IsOpenEmbedding k :=
    IsOpenEmbedding.of_comp k hf.isOpen_range.isOpenEmbedding_subtypeVal hg
  refine ⟨fun x => (e.symm (k x)).val,hi.isOpenEmbedding_subtypeVal.comp
    (e.symm.isOpenEmbedding.comp hk),fun x => ⟨(e.symm (k x)).property,?_⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply (k x))

lemma patch_inj {f : S → T} {I : Set S}
    (hf : IsOpenEmbedding (fun x : I => f x.val)) : InjOn f I :=
  fun x hx y hy he => congrArg Subtype.val (hf.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)

lemma patch_open {f : S → T} {I : Set S}
    (hf : IsOpenEmbedding (fun x : I => f x.val)) {J : Set S} (hj : IsOpen J) (h : J ⊆ I) :
    IsOpen (f '' J) := by
  have he : f '' J = (fun x : I => f x.val) '' (Subtype.val ⁻¹' J) := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => ⟨⟨y,h hy⟩,hy,e⟩,fun ⟨y,hy,e⟩ => ⟨y.val,hy,e⟩⟩
  rw [he]
  exact hf.isOpenMap _ (hj.preimage continuous_subtype_val)

/-- Simultaneously invert ambient and tangential coordinates on a product of balls. -/
lemma simultaneous_disks (f : S → E (1+d)) (g : T → E d) (j : T → S)
    (hj : Continuous j) (he : ∀ y, f (j y) = Fin.append (0 : E 1) (g y))
    (y : T) {I : Set S} (hi : IsOpen I) (hx : j y ∈ I)
    (hf : IsOpenEmbedding (fun x : I => f x.val))
    {J : Set T} (ho : IsOpen J) (hy : y ∈ J)
    (hg : IsOpenEmbedding (fun x : J => g x.val)) :
    ∃ (r : ℝ) (hr : 0 < r)
      (a : ball (0 : E 1) r × ball (g y) r → S) (b : ball (g y) r → T),
      IsOpenEmbedding a ∧ IsOpenEmbedding b ∧ b ⟨g y,mem_ball_self hr⟩ = y ∧
      (∀ z, f (a z) = Fin.append z.1.val z.2.val) ∧
      (∀ z, g (b z) = z.val) ∧
      ∀ z, j (b z) = a (⟨0,mem_ball_self hr⟩,z) := by
  let K := J ∩ j ⁻¹' I
  have hk : IsOpen K := ho.inter (hi.preimage hj)
  let e : E 1 × E d ≃ₜ E (1+d) := Fin.appendHomeomorph 1 d
  have hu : IsOpen (e ⁻¹' (f '' I) ∩ Prod.snd ⁻¹' (g '' K)) :=
    ((patch_open hf hi Subset.rfl).preimage e.continuous).inter
      ((patch_open hg hk inter_subset_left).preimage continuous_snd)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu (0,g y)
    ⟨⟨j y,hx,he y⟩,⟨y,⟨hy,hx⟩,rfl⟩⟩
  rw [← ball_prod_same] at hs
  let u := fun z : ball (0 : E 1) r × ball (g y) r => e (z.1.val,z.2.val)
  have hu' : IsOpenEmbedding u := e.isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)
  obtain ⟨a,ha,ea⟩ := lift_patch hi hf hu' (fun z => (hs
    (show (z.1.val,z.2.val) ∈ _ from ⟨z.1.property,z.2.property⟩)).1)
  have hg' : IsOpenEmbedding (fun z : K => g z.val) :=
    hg.comp (IsOpenEmbedding.inclusion inter_subset_left (hk.preimage continuous_subtype_val))
  obtain ⟨b,hb,eb⟩ := lift_patch hk hg'
    (show IsOpenEmbedding (Subtype.val : ball (g y) r → E d) from isOpen_ball.isOpenEmbedding_subtypeVal)
    (fun z => (hs (show ((0 : E 1),z.val) ∈ _ from ⟨mem_ball_self hr,z.property⟩)).2)
  refine ⟨r,hr,a,b,ha,hb,patch_inj hg' (eb _).1 ⟨hy,hx⟩ (eb _).2,
    fun z => (ea z).2,fun z => (eb z).2,?_⟩
  intro z
  apply patch_inj hf (eb z).1.2 (ea _).1
  rw [he,(eb z).2,(ea _).2]
  rfl

end Disks

section EtaleCoordinates
open Metric ProductOrientation
open GeoVolumeTwo.ComplexPoints
variable {C : I → Component (Cap.out D) d} {n : I → ℚ}
  {a : HC plane 2} {b : HC (Cap.co D) 2} {x : D.left}

def normalCoord {U : Variety} (p : U ⟶ A (1+d)) (y : Points U) : ℂ :=
  coords (1+d) (Analytification.push p y) (Fin.castAdd d (0 : Fin 1))

/-- A pair of compatible étale charts and a factorization of the local equation.
No analytic shrinking or homology data are required. -/
structure EtaleBranch (N : Model X D.rightPair) (F : I → Component (Cap.out D) d)
    (coeff : I → ℚ) (u : HC plane 2) (v : HC (Cap.co D) 2) (z : D.left) where
  index : I
  U : Variety
  gu : good U
  j : U ⟶ X
  hj : IsOpenImmersion j.left
  p : U ⟶ A (1+d)
  hp : Etale p.left
  W : Variety
  gw : good W
  i : W ⟶ (F index).scheme
  hi : IsOpenImmersion i.left
  q : W ⟶ A d
  hq : Etale q.left
  h : W ⟶ U
  along : ∀ y, coords (1+d) (Analytification.push p (Analytification.push h y)) =
    Fin.append (0 : E 1) (coords d (Analytification.push q y))
  comm : ∀ y, ((F index).inclusion.map
    ((F index).model.incl (Analytification.push i y))).val =
      N.incl (Analytification.push j (Analytification.push h y))
  center : Points W
  atPoint : (F index).inclusion.map
    ((F index).model.incl (Analytification.push i center)) = z
  single : ∀ y, (F index).inclusion.map y = z →
    y = (F index).model.incl (Analytification.push i center)
  avoids : ∀ r, r ≠ index → z ∉ range (F r).inclusion.map
  support : ∀ y, N.incl (Analytification.push j y) ∈ D.left ↔ normalCoord p y = 0
  m : ℕ
  positive : 0 < m
  order : coeff index = (m : ℚ)
  unit : Points U → ℂ
  continuous : Continuous unit
  nonzero : ∀ y, unit y ≠ 0
  k : chartPair (D := D) N j ⟶ Cap.co D
  t : chartPair (D := D) N j ⟶ plane
  inc : ∀ y, k.map y = N.incl (Analytification.push j y)
  equation : ∀ y, t.map y 0 = unit y * normalCoord p y ^ m
  pullback : pull k 2 v = pull t 2 u

lemma EtaleBranch.chart (B : EtaleBranch M C n a b x) :
    Nonempty (BranchChart M C n a b x) := by
  let := M.separated
  let f := fun y => coords (1+d) (Analytification.push B.p y)
  let g := fun y => coords d (Analytification.push B.q y)
  let j := Analytification.push B.h
  obtain ⟨U,hu,hx,hf⟩ := coord_patch B.p B.gu B.hp (j B.center)
  obtain ⟨W,hw,hy,hg⟩ := coord_patch B.q B.gw B.hq B.center
  obtain ⟨r,hr,α,β,hα,hβ,hc,hp,hq,he⟩ := simultaneous_disks f g j
    (continuousMaps B.h) B.along B.center hu hx hf hw hy hg
  let R := ball (0 : E 1) r
  let V := ball (0 : E 1) (r/2)
  let T := ball (g B.center) r
  let s : V := ⟨0,mem_ball_self (half_pos hr)⟩
  let t : T := ⟨g B.center,mem_ball_self hr⟩
  let i : V → R := Set.inclusion (ball_subset_ball (half_le_self hr.le))
  have hi : IsOpenEmbedding i :=
    .inclusion _ (isOpen_ball.preimage continuous_subtype_val)
  let F := fun y => M.incl (Analytification.push B.j (α y))
  have hF : IsOpenEmbedding F := M.embedding.comp ((openMaps B.j B.hj).comp hα)
  have hn (z : R × T) : normalCoord B.p (α z) = z.1.val 0 := by
    change f (α z) _ = _
    rw [hp,Fin.append_left]
  have hs (z : R × T) : F z ∈ D.left ↔ z.1 = i s := by
    refine (B.support _).trans ?_
    rw [hn]
    constructor
    · intro e
      apply Subtype.ext
      funext k
      rw [Subsingleton.elim k 0]
      exact e
    · intro e
      rw [e]
      rfl
  obtain ⟨K,hK,hiK⟩ := disk_compact (0 : E 1) hr
  let A := Tube.ofCompact (D := D) F hF i hi s t hs (fun _ => outside M _) K hK hiK
  have ht (y : T) : (C B.index).inclusion.map
      ((C B.index).model.incl (Analytification.push B.i (β y))) = A.tangent y := by
    apply Subtype.ext
    rw [B.comm]
    change M.incl (Analytification.push B.j (j (β y))) = _
    rw [he]
    rfl
  let φ := Prod.map i (id : T → T)
  have hφ : IsOpenEmbedding (α ∘ φ) := hα.comp (hi.prodMap .id)
  let L : (Tube.triad s t).leftPair ⟶ chartPair (D := D) M B.j :=
    ⟨TopCat.ofHom ⟨_,hφ.continuous⟩,fun z hz h => hz ((A.support z).mp h)⟩
  have sq : A.chart.leftMap ≫ Cap.restrict A.window = L ≫ B.k := by
    apply PairMap.ext
    ext y
    exact (B.inc _).symm
  refine ⟨⟨B.index,V,isOpen_ball,s.property,radial 0 (half_pos hr),radial_cont _ _,
    radial_start _ _,radial_end _ _,T,t,radial _ hr,radial_cont _ _,radial_start _ _,
    radial_end _ _,A,?_,Subtype.val,isOpen_ball.isOpenEmbedding_subtypeVal,
    B.U,B.j,B.hj,B.p,B.hp,α ∘ φ,hφ,rfl,?_,B.W,B.i,B.hi,B.q,B.hq,β,hβ,ht,funext hq,
    ?_,B.avoids,B.m,B.positive,B.order,B.unit ∘ α ∘ φ,B.continuous.comp hφ.continuous,
    fun _ => B.nonzero _,L ≫ B.t,?_,?_⟩⟩
  · rw [← ht]
    exact (congrArg (fun y => (C B.index).inclusion.map
      ((C B.index).model.incl (Analytification.push B.i y))) hc).trans B.atPoint
  · exact funext fun z => hp (φ z)
  · intro y e
    rw [B.single y e]
    exact congrArg (fun y => (C B.index).model.incl (Analytification.push B.i y)) hc.symm
  · intro z
    exact (B.equation (α (φ z))).trans (by rw [hn]; rfl)
  · rw [sq,← Cap.pull_comp,B.pullback,Cap.pull_comp]

end EtaleCoordinates

section PullEquation
open GeoVolumeTwo.ComplexPoints

/-- A relative equation on an open chart, including its zero set. -/
structure EquationOn (N : Model X D.rightPair) (a : HC plane 2) (b : HC (Cap.co D) 2)
    {U : Variety} (j : U ⟶ X) (s : Γ(U.left,⊤)) where
  k : chartPair (D := D) N j ⟶ Cap.co D
  t : chartPair (D := D) N j ⟶ plane
  inc : ∀ y, k.map y = N.incl (Analytification.push j y)
  equation : ∀ y, t.map y 0 = value (X := U) s y
  zero : ∀ y, N.incl (Analytification.push j y) ∈ D.left ↔ value (X := U) s y = 0
  pullback : pull k 2 b = pull t 2 a

variable {a : HC plane 2} {b : HC (Cap.co D) 2}

variable {U V Y : Variety} {j : U ⟶ X} {s : Γ(U.left,⊤)} {E' : Cap.Data}

def chartInclusion (N : Model X D.rightPair) (j : U ⟶ X) :
    chartPair (D := D) N j ⟶ Cap.co D :=
  ⟨TopCat.ofHom ⟨_,N.embedding.continuous.comp (continuousMaps j)⟩,fun _ h => h⟩

/-- Restrict the original cohomology identity along a commuting square.
In particular, the horizontal map on compact pairs may be the normalization. -/
def EquationOn.baseChange (H : EquationOn M a b j s)
    (N : Model Y E'.rightPair) (f : Y ⟶ X) (g : Cap.Map E' D) (hp : Presents f N M g.f)
    (i : V ⟶ Y) (l : V ⟶ U) (sq : i ≫ f = l ≫ j) :
    EquationOn N a (pull g.back 2 b) i (l.left.appTop s) := by
  have comm (y : Points V) :
      g.f.map (N.incl (Analytification.push i y)) =
        M.incl (Analytification.push j (Analytification.push l y)) := by
    rw [hp,← push_comp,sq,push_comp]
  have supp (y : Points V) : N.incl (Analytification.push i y) ∈ E'.left ↔
      M.incl (Analytification.push j (Analytification.push l y)) ∈ D.left := by
    rw [g.support,comm]
  let L : chartPair (D := E') N i ⟶ chartPair (D := D) M j :=
    ⟨TopCat.ofHom ⟨_,continuousMaps l⟩,fun y hy h => hy ((supp y).mpr h)⟩
  refine ⟨chartInclusion N i,L ≫ H.t,fun _ => rfl,fun y => H.equation _,?_,?_⟩
  · intro y
    rw [supp,H.zero,value_push]
  · have e : chartInclusion N i ≫ g.back = L ≫ H.k := by
      apply PairMap.ext
      ext y
      exact (comm y).trans (H.inc _).symm
    rw [Cap.pull_comp,e,← Cap.pull_comp,H.pullback,Cap.pull_comp]

end PullEquation


section AffineCharts
open GeoVolumeTwo.ComplexPoints

private lemma affine_fraction {Y : Scheme.{0}} [IsAffine Y] (x : Y)
    (π : Y.presheaf.stalk x) :
    ∃ p q : Γ(Y,⊤), IsUnit (Y.presheaf.germ ⊤ x trivial q) ∧
      π * Y.presheaf.germ ⊤ x trivial q = Y.presheaf.germ ⊤ x trivial p := by
  let y : (⊤ : Y.Opens) := ⟨x,trivial⟩
  let := Y.presheaf.algebra_section_stalk y
  have := (isAffineOpen_top Y).isLocalization_stalk y
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj
    ((isAffineOpen_top Y).primeIdealOf y).asIdeal.primeCompl π
  exact ⟨p,q.val,IsLocalization.map_units (Y.presheaf.stalk x) q,e⟩

/-- Clear denominators in the stalk factorization. The quotient v/w is
a regular unit on the intersection of the two indicated basic opens. -/
private lemma clear_factor {Y : Scheme.{0}} [IsAffine Y] [IsIntegral Y] (x : Y)
    (s : Γ(Y,⊤)) (π : Y.presheaf.stalk x) (u : (Y.presheaf.stalk x)ˣ)
    (m : ℕ) (hπ : Irreducible π)
    (he : Y.presheaf.germ ⊤ x trivial s = u.val * π ^ m) :
    ∃ p v w : Γ(Y,⊤), Irreducible (Y.presheaf.germ ⊤ x trivial p) ∧
      x ∈ Y.basicOpen v ∧ x ∈ Y.basicOpen w ∧ s * w = v * p ^ m := by
  obtain ⟨p,q,hq,ep⟩ := affine_fraction x π
  obtain ⟨v,t,ht,ev⟩ := affine_fraction x u.val
  refine ⟨p,v,t * q ^ m,?_,?_,?_,?_⟩
  · rw [← ep,irreducible_mul_isUnit hq]
    exact hπ
  · rw [Scheme.mem_basicOpen_top,← ev]
    exact u.isUnit.mul ht
  · rw [Scheme.mem_basicOpen_top,map_mul,map_pow]
    exact ht.mul (hq.pow m)
  · apply germ_injective_of_isIntegral Y (U := ⊤) x trivial
    simp only [map_mul,map_pow,he,← ep,← ev,mul_pow]
    ac_rfl

private lemma closed_generic {Y Z : Scheme.{0}} [IsIntegral Z] (i : Z ⟶ Y)
    (η : Y) (he : Set.range i.base = closure {η}) : i (genericPoint Z) = η := by
  have h := (genericPoint_spec Z).image i.continuous
  rw [Set.image_univ, show Set.range i = closure {η} from he, closure_closure] at h
  exact h.eq (show IsGenericPoint η (closure {η}) from rfl)

def EquationOn.restrictOpen {U V : Variety} {a : HC plane 2} {b : HC (Cap.co D) 2}
    {j : U ⟶ X} {s : Γ(U.left,⊤)} (H : EquationOn M a b j s) (i : V ⟶ U) :
    EquationOn M a b (i ≫ j) (i.left.appTop s) := by
  have supp (y : Points V) : M.incl (Analytification.push (i ≫ j) y) ∈ D.left ↔
      M.incl (Analytification.push j (Analytification.push i y)) ∈ D.left := by
    rw [push_comp]
  let L : chartPair (D := D) M (i ≫ j) ⟶ chartPair (D := D) M j :=
    ⟨TopCat.ofHom ⟨_,continuousMaps i⟩,fun y hy h => hy ((supp y).mpr h)⟩
  refine ⟨L ≫ H.k,L ≫ H.t,?_,fun _ => H.equation _,?_,?_⟩
  · intro y
    rw [push_comp]
    exact H.inc _
  · intro y
    rw [supp,H.zero,value_push]
  · rw [← Cap.pull_comp,H.pullback,Cap.pull_comp]

private lemma Components.misses {C : Components X D M d I} {r i : I}
    (x : Points (C.C r).scheme)
    (hx : (C.i r).left (underlying x) ∉ range (C.i i).left.base) :
    (C.C r).inclusion.map ((C.C r).model.incl x) ∉ range (C.C i).inclusion.map := by
  rintro ⟨z,hz⟩
  have hy : z ∈ range (C.C i).model.incl := by
    rw [(C.C i).model.image]
    intro h
    have hs := (C.C i).inclusion.mapsTo h
    rw [hz] at hs
    change ((C.C r).inclusion.map ((C.C r).model.incl x)).val ∈ D.right at hs
    rw [C.presents] at hs
    exact outside M _ hs
  obtain ⟨y,rfl⟩ := hy
  have he := congrArg Subtype.val hz
  rw [C.presents,C.presents] at he
  exact hx ⟨underlying y,congrArg underlying (M.embedding.injective he)⟩

private lemma chart_factor {U : Variety} (j : U ⟶ X)
    {s p v w : Γ(X.left,⊤)} {m : ℕ} (eq : s*w = v*p^m)
    (hv : ∀ y, j.left y ∈ X.left.basicOpen v)
    (hw : ∀ y, j.left y ∈ X.left.basicOpen w) :
    ∃ unit : Points U → ℂ, Continuous unit ∧ (∀ y, unit y ≠ 0) ∧
      ∀ y : Points U, value (X := U) (j.left.appTop s) y =
        unit y * value (X := X) p (Analytification.push j y) ^ m := by
  let ev := fun (r : Γ(X.left,⊤)) (y : Points U) => value (X := X) r (Analytification.push j y)
  have hn (y : Points U) : ev w y ≠ 0 :=
    (mem_basic _ _).mp (hw (underlying y))
  have cont (r : Γ(X.left,⊤)) : Continuous (ev r) :=
    (continuous_value X r).comp (continuousMaps j)
  refine ⟨fun y => ev v y / ev w y,(cont v).div (cont w) hn,
    fun y => div_ne_zero ((mem_basic _ _).mp (hv (underlying y))) (hn y),?_⟩
  intro y
  have h := congrArg (fun r => ev r y) eq
  simp only [ev,value,map_mul,map_pow] at h
  rw [div_mul_eq_mul_div,eq_div_iff (hn y)]
  exact h

/-- At the generic point clear denominators of the uniformizer and unit.
On the resulting open set use compatible étale coordinates to apply the
analytic transverse calculation. -/
lemma branch_charts {C : Components X D M d I} {a : HC plane 2} {b : HC (Cap.co D) 2}
    {n : I → ℚ} [IsIntegral X.left] [IsAffine X.left]
    (hx : IntegralDim X (d+1)) (hn : X.left.IsNormal) (r : I)
    (s : Γ(X.left,⊤)) (H : EquationOn M a b (𝟙 X) s)
    (π : X.left.presheaf.stalk (C.η r)) (u : (X.left.presheaf.stalk (C.η r))ˣ)
    (m : ℕ) (hπ : Irreducible π) (hm : 0 < m)
    (he : X.left.presheaf.germ ⊤ (C.η r) trivial s = u.val * π ^ m)
    (ho : n r = (m : ℚ)) :
    ∃ V : (C.C r).scheme.left.Opens, (V : Set (C.C r).scheme.left).Nonempty ∧
      ∀ x : Points (C.C r).scheme, underlying x ∈ V →
      (∀ i, i ≠ r → (C.i r).left (underlying x) ∉ range (C.i i).left.base) →
      Nonempty (BranchChart M C.C n a b ((C.C r).inclusion.map ((C.C r).model.incl x))) := by
  have := (C.C r).dim.2.1
  have eg := closed_generic (C.i r).left (C.η r) (C.image r)
  obtain ⟨p,v,w,hp,hv,hw,eq⟩ := clear_factor (C.η r) s π u m hπ he
  let L := X.left.basicOpen v ⊓ X.left.basicOpen w
  have hmem : C.η r ∈ L := ⟨hv,hw⟩
  obtain ⟨U,W,j,k,h,f,g,gu,gw,hj,hk,_,disj,nw,sq,ef,eg',_,_,_,normal,along⟩ :=
    BranchParameters.simultaneous X (C.C r).scheme d (C.i r) hx hn (C.C r).dim (C.closed r)
      (by rw [eg]; exact C.codim r) p (by rw [eg]; exact hp) (L : Set X.left)ᶜ
      L.isOpen.isClosed_compl (by rw [eg]; exact not_not.mpr hmem)
  have hin (y : U.left) : j.left y ∈ L := not_not.mp (Set.disjoint_left.mp disj (mem_range_self y))
  obtain ⟨unit,cu,nu,eu⟩ := chart_factor j eq (fun y => (hin y).1) (fun y => (hin y).2)
  have H' : EquationOn M a b j (j.left.appTop s) := by
    simpa only [Category.comp_id] using H.restrictOpen j
  refine ⟨k.left.opensRange,⟨k.left nw.some,mem_range_self _⟩,?_⟩
  intro x hx' ho'
  obtain ⟨y,rfl⟩ := (GeoVolumeTwo.ComplexPoints.mem_range k x).mpr hx'
  let z := (C.C r).inclusion.map ((C.C r).model.incl (Analytification.push k y))
  have hz : z ∉ (Cap.out D).subspace := by
    change ((C.C r).inclusion.map ((C.C r).model.incl _)).val ∉ D.right
    rw [C.presents]
    exact outside M _
  apply EtaleBranch.chart
  refine ⟨r,U,gu,j,hj,f,ef,W,gw,k,hk,g,eg',h,along,?_,y,rfl,
    fun z' e => Components.unique (B := C) r _ z' hz e,
    fun i hi => Components.misses (C := C) _ (ho' i hi),?_,m,hm,ho,unit,cu,nu,
    H'.k,H'.t,H'.inc,?_,H'.pullback⟩
  · intro t
    rw [C.presents,← push_comp,← sq,push_comp]
  · intro t
    rw [H'.zero,eu,normalCoord,normal,mul_eq_zero,or_iff_right (nu t),pow_eq_zero_iff hm.ne']
  · intro t
    rw [H'.equation,eu,normalCoord,normal]

end AffineCharts

section Affine
open GeoVolumeTwo.ComplexPoints
structure AffineChart (B : Components X D M d I) (n : I → ℕ)
    (a : HC plane 2) (b : HC (Cap.co D) 2) (r : I) where
  U : Variety
  Z : Variety
  j : U ⟶ X
  i : Z ⟶ U
  k : Z ⟶ (B.C r).scheme
  hj : IsOpenImmersion j.left
  hi : IsClosedImmersion i.left
  hk : IsOpenImmersion k.left
  sq : i ≫ j = k ≫ B.i r
  hu : IntegralDim U (d+1)
  hz : IntegralDim Z d
  aff : IsAffine U.left
  η : U.left
  gen : letI := hz.2.1
        i.left (genericPoint Z.left) = η
  codim : Order.coheight η = 1
  s : Γ(U.left,⊤)
  ne : s ≠ 0
  eqn : EquationOn M a b j s
  zero : ∀ x : U.left, ¬ IsUnit (U.left.presheaf.germ ⊤ x trivial s) ↔ x ∈ range i.left.base
  len : n r = (Module.length (U.left.presheaf.stalk η)
    ((U.left.presheaf.stalk η) ⧸ Ideal.span {U.left.presheaf.germ ⊤ η trivial s})).toNat

private lemma isolate {T : Scheme.{0}} [Finite I] (η : I → T)
    (hd : Function.Injective η) (hc : ∀ r, Order.coheight (η r) = 1)
    (r : I) (O : T.Opens) (h : η r ∈ O) :
    ∃ W : T.Opens, IsAffineOpen W ∧ η r ∈ W ∧ W ≤ O ∧
      ∀ y : T, y ∈ W → ((∃ i, y ∈ closure {η i}) ↔ y ∈ closure {η r}) := by
  let F := ⋃ i : {i // i ≠ r}, closure {η i.val}
  have hf : IsClosed F := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hr : η r ∉ F := by
    intro e
    obtain ⟨⟨i,hi⟩,hri⟩ := mem_iUnion.mp e
    have hlt : η r < η i :=
      lt_of_le_of_ne (specializes_iff_mem_closure.mpr hri) (fun he => hi (hd he.symm))
    have hbad := Order.coheight_add_one_le hlt
    rw [hc,hc] at hbad
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) hbad
  let V : T.Opens := O ⊓ ⟨Fᶜ,hf.isOpen_compl⟩
  obtain ⟨W,hw,hx,hl⟩ := exists_isAffineOpen_mem_and_subset (show η r ∈ V from ⟨h,hr⟩)
  refine ⟨W,hw,hx,fun _ hy => (hl hy).1,fun y hy => ⟨?_,fun e => ⟨r,e⟩⟩⟩
  rintro ⟨i,e⟩
  by_cases he : i = r
  · exact he ▸ e
  exact False.elim ((hl hy).2 (mem_iUnion.mpr ⟨⟨i,he⟩,e⟩))

private lemma restrict_range {Y T : Scheme.{0}} (f : Y ⟶ T) (W : T.Opens)
    (y : W.toScheme) : W.ι y ∈ range f.base ↔ y ∈ range (f ∣_ W).base := by
  constructor
  · rintro ⟨z,hz⟩
    have h : f z ∈ W := hz.symm ▸ y.property
    exact ⟨⟨z,h⟩,Subtype.ext ((morphismRestrict_base_coe f W _).trans hz)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,(morphismRestrict_base_coe f W z).symm⟩

private lemma restrict_length {U V : Scheme.{0}} (l : U ⟶ V)
    [IsOpenImmersion l] (y : U) (s : Γ(V,⊤)) :
    Module.length (U.presheaf.stalk y)
        ((U.presheaf.stalk y) ⧸ Ideal.span {U.presheaf.germ ⊤ y trivial (l.appTop s)}) =
      Module.length (V.presheaf.stalk (l y))
        ((V.presheaf.stalk (l y)) ⧸ Ideal.span {V.presheaf.germ ⊤ (l y) trivial s}) := by
  let e := (asIso (l.stalkMap y)).commRingCatIsoToRingEquiv
  have he : U.presheaf.germ ⊤ y trivial (l.appTop s) =
      e (V.presheaf.germ ⊤ (l y) trivial s) := (l.germ_stalkMap_apply ⊤ y trivial s).symm
  rw [he]
  exact principalQuotient_length_of_ringEquiv e _

private lemma integral_open {Y : Variety} (d : ℕ) (hy : IntegralDim Y d)
    (W : Y.left.Opens) [Nonempty W] :
    IntegralDim (Over.mk (W.ι ≫ Y.hom) : Variety) d := by
  have := hy.1.1
  have := hy.1.2.1
  have := hy.1.2.2
  have := hy.2.1
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian Y.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace Y.hom }
  have : Nonempty (Over.mk (W.ι ≫ Y.hom) : Variety).left := inferInstanceAs (Nonempty W)
  refine ⟨?_,isIntegral_of_isOpenImmersion W.ι,
    (SchemeFoundations.IntegralSchemeDimension.open_dimension ℂ Y.left Y.hom W).trans hy.2.2⟩
  change LocallyOfFiniteType (W.ι ≫ Y.hom) ∧ QuasiCompact (W.ι ≫ Y.hom) ∧
    IsSeparated (W.ι ≫ Y.hom)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

/-- On an affine neighborhood of a generic point, discard every other branch.
The quotient length in this chart is computed in the original local ring
up to its canonical open-immersion isomorphism. -/
lemma affine_chart [Fintype I] {B : Components X D M d I}
    {n : I → ℕ} {a : HC plane 2} {b : HC (Cap.co D) 2}
    (hx : IntegralDim X (d+1)) (h : LocalEquations B n a b) (r : I) :
    Nonempty (AffineChart B n a b r) := by
  obtain ⟨Y,f,hf,s,k₀,t,hy,hn,hs,ht,he,hl⟩ := h (B.η r)
  have e₀ : EquationOn M a b f s := by
    refine ⟨k₀,t,fun z => (ht z).1,fun z => (ht z).2,?_,he⟩
    intro z
    rw [B.support,← not_ne_iff,← mem_basic,Scheme.mem_basicOpen_top,hs]
    rfl
  obtain ⟨W,hw,hη,hlw,his⟩ := isolate B.η B.distinct B.codim r f.left.opensRange hy
  let V := (B.i r).left ⁻¹ᵁ W
  let U : Variety := Over.mk (W.ι ≫ X.hom)
  let Z : Variety := Over.mk (V.ι ≫ (B.C r).scheme.hom)
  let j : U ⟶ X := Over.homMk W.ι rfl
  let k : Z ⟶ (B.C r).scheme := Over.homMk V.ι rfl
  let i : Z ⟶ U := Over.homMk ((B.i r).left ∣_ W) (by
    change _ ≫ W.ι ≫ X.hom = _
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc,Over.w]
    rfl)
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hk : IsOpenImmersion k.left := inferInstanceAs (IsOpenImmersion V.ι)
  have := B.closed r
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion ((B.i r).left ∣_ W))
  have sq : i ≫ j = k ≫ B.i r := Over.OverMorphism.ext (morphismRestrict_ι _ W)
  let η : U.left := (⟨B.η r,hη⟩ : W)
  have : Nonempty W := ⟨η⟩
  have := (B.C r).dim.2.1
  have hg : (B.i r).left (genericPoint (B.C r).scheme.left) = B.η r :=
    closed_generic _ _ (B.image r)
  have : Nonempty V := ⟨⟨genericPoint (B.C r).scheme.left,(show (B.i r).left (genericPoint (B.C r).scheme.left) ∈ W from hg.symm ▸ hη)⟩⟩
  have hu : IntegralDim U (d+1) := integral_open _ hx W
  have hz : IntegralDim Z d := integral_open _ (B.C r).dim V
  have hr : range j.left ⊆ range f.left := by
    change range W.ι ⊆ _
    rw [W.range_ι]
    exact hlw
  let g := IsOpenImmersion.lift f.left j.left hr
  have hg' : g ≫ f.left = j.left := IsOpenImmersion.lift_fac _ _ _
  let l : U ⟶ Y := Over.homMk g (by rw [← Over.w f,← Category.assoc,hg',Over.w])
  have hℓ : l ≫ f = j := Over.OverMorphism.ext hg'
  have ho : IsOpenImmersion l.left := inferInstanceAs (IsOpenImmersion g)
  have hlx (x : U.left) : f.left (l.left x) = j.left x := by
    change (g ≫ f.left) x = _
    rw [hg']
  have := hz.2.1
  have := hx.2.1
  have : Nonempty Y.left := ⟨l.left η⟩
  have : IsIntegral Y.left := isIntegral_of_isOpenImmersion f.left
  refine ⟨⟨U,Z,j,i,k,hj,hi,hk,sq,hu,hz,hw,η,?_,?_,l.left.appTop s,?_,?_,?_,?_⟩⟩
  · apply j.left.isOpenEmbedding.injective
    change (i ≫ j).left (genericPoint Z.left) = B.η r
    rw [sq,Over.comp_left,Scheme.Hom.comp_apply,genericPoint_eq_of_isOpenImmersion,hg]
  · rw [← coheight_eq_of_isOpenImmersion j.left]
    exact B.codim r
  · intro z
    have e : l.left.stalkMap η (Y.left.presheaf.germ ⊤ (l.left η) trivial s) = 0 := by
      have hh := l.left.germ_stalkMap_apply ⊤ η trivial s
      change _ = U.left.presheaf.germ ⊤ η trivial (l.left.appTop s) at hh
      rw [hh,z,map_zero]
    exact nonZeroDivisors.ne_zero (hn (l.left η))
      ((asIso (l.left.stalkMap η)).commRingCatIsoToRingEquiv.injective (e.trans (map_zero _).symm))
  · rw [← hℓ]
    exact e₀.restrictOpen l
  · intro x
    have hh := l.left.germ_stalkMap_apply ⊤ x trivial s
    change (l.left.stalkMap x).hom (Y.left.presheaf.germ ⊤ (l.left x) trivial s) =
      U.left.presheaf.germ ⊤ x trivial (l.left.appTop s) at hh
    rw [← hh,isUnit_map_iff,hs,hlx,his (j.left x) x.property,← B.image]
    exact restrict_range (B.i r).left W x
  · rw [restrict_length l.left]
    exact hl r _ (hlx η)

end Affine

section GermComparison
open GeoVolumeTwo.ComplexPoints
open Cap.Germ

private lemma pull_to_chart {U : Variety} {a : HC plane 2} {b : HC (Cap.co D) 2}
    {j : U ⟶ X} {s : Γ(U.left,⊤)} (e : EquationOn M a b j s)
    {F : Set (Points U)} (A : Chart D F)
    (h : ∀ x, A.f x = M.incl (Analytification.push j x)) :
    ∃ t : (⟨TopCat.of (Points U),Fᶜ⟩ : Pair) ⟶ plane,
      pull A.back 2 b = pull t 2 a ∧ ∀ x, t.map x 0 = value (X := U) s x := by
  let f : (⟨TopCat.of (Points U),Fᶜ⟩ : Pair) ⟶ chartPair (D := D) M j :=
    ⟨𝟙 _,fun y hy hm => hy ((A.support y).mpr (by rw [h]; exact hm))⟩
  have eq : A.back = f ≫ e.k := by
    apply PairMap.ext
    ext y
    exact (h y).trans (e.inc y).symm
  refine ⟨f ≫ e.t,?_,fun x => e.equation x⟩
  rw [eq,← Cap.pull_comp,e.pullback,Cap.pull_comp]

private lemma chart_comparison {P Q : Pair.{0}} [T2Space Q.space]
    {T : Type} [TopologicalSpace T] (x : T)
    (f : T → P.space) (g : T → Q.space) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hf' : f x ∉ P.subspace) (hg' : g x ∉ Q.subspace)
    (k : ℤ) (m : ℕ) (h : k = m)
    {z : H P k} {z' : H Q k} {w : H P m} {w' : H Q m}
    (u : H (localPair T x) k) (v : H (localPair T x) m)
    (h₁ : Betti.push (localMap f hf x) k u = Betti.push (point P _ hf') k z)
    (h₂ : Betti.push (localMap g hg x) k u = Betti.push (point Q _ hg') k z')
    (h₃ : Betti.push (localMap f hf x) m v = Betti.push (point P _ hf') m w)
    (h₄ : Betti.push (localMap g hg x) m v = Betti.push (point Q _ hg') m w')
    (eq : HEq z' w') :
    HEq (Betti.push (point P _ hf') k z) (Betti.push (point P _ hf') m w) := by
  subst k
  rw [eq_of_heq eq] at h₂
  rw [← h₁,← h₃,local_injective g hg x m (h₂.trans h₄.symm)]

private lemma chart_cycle {P Q : Pair.{0}} {T F : Type} [TopologicalSpace T] [TopologicalSpace F]
    {i : P ⟶ Q} {x : T} {f : T → P.space} {g : T → F} {a : F → Q.space}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (ha : IsOpenEmbedding a)
    (hp : f x ∉ P.subspace) (hq : a (g x) ∉ Q.subspace)
    (he : ∀ y, i.map (f y) = a (g y))
    (hu : ∀ y, i.map y = i.map (f x) → y = f x)
    {m : ℕ} {v : H (localPair T x) m} {w : H P m}
    (hv : Betti.push (localMap f hf x) m v = Betti.push (point P _ hp) m w) :
    Betti.push (localMap a ha (g x)) m (Betti.push (localMap g hg x) m v) =
      Betti.push (point Q _ hq) m (Betti.push i m w) := by
  let l : localPair P.space (f x) ⟶ localPair Q.space (a (g x)) :=
    ⟨i.map,fun y hy e => hy (hu y (e.trans (he x).symm))⟩
  have eq : localMap g hg x ≫ localMap a ha (g x) = localMap f hf x ≫ l := by
    apply PairMap.ext
    ext y
    exact (he y).symm
  rw [composite,eq,← composite,hv,composite,composite]
  rfl

/-- Compare the two caps using their common equation on U. The two input
orientation germs agree even when the tested point is singular in X. -/
lemma affine_transfer {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    {B : Components X D M d I} {a : HC plane 2} {b : HC (Cap.co D) 2}
    (hx : IntegralDim X (d+1)) (h : Cap.Good D) (r : I)
    {U Z : Variety} (hu : IntegralDim U (d+1)) (hz : IntegralDim Z d)
    (i : Z ⟶ U) (j : U ⟶ X) (k : Z ⟶ (B.C r).scheme)
    (hj : IsOpenImmersion j.left) (hk : IsOpenImmersion k.left) (sq : i ≫ j = k ≫ B.i r)
    (s : Γ(U.left,⊤)) (H : EquationOn M a b j s)
    {E : Cap.Data} (he : Cap.Good E) (N : Model U E.rightPair) (R : Model Z (Cap.out E))
    (hi : ∀ x, (R.incl x).val = N.incl (Analytification.push i x))
    {b' : HC (Cap.co E) 2} (H' : EquationOn N a b' (𝟙 U) s)
    {z w z' w'} (oz : Positive M (d+1) z) (ow : Positive (B.C r).model d w)
    (oz' : Positive N (d+1) z') (ow' : Positive R d w') (n : ℕ)
    (eq : HEq (c E he 2 (2*(d+1) : ℕ) b' z') ((n : ℚ) • w'))
    (x : Points Z)
    (out : (B.C r).inclusion.map ((B.C r).model.incl (Analytification.push k x)) ∉
      (Cap.out D).subspace) :
    HEq (Betti.push (point (Cap.out D) _ out) (((2*(d+1) : ℕ) : ℤ)-2)
      (c D h 2 (2*(d+1) : ℕ) b z))
      (Betti.push (point (Cap.out D) _ out) (2*d : ℕ)
        ((n : ℚ) • Betti.push (B.C r).inclusion (2*d : ℕ) w)) := by
  obtain ⟨hj',hZ⟩ := orientationGermThm _ _ j _ _ M N _ hx hu hj z z' oz oz'
  obtain ⟨hk',hW⟩ := orientationGermThm _ _ k _ _ (B.C r).model R _ (B.C r).dim
    hz hk w w' ow ow'
  have H₀ (y : Points U) : Analytification.push (𝟙 U) y = y :=
    Category.comp_id (y : origin ⟶ U)
  let F := {y : Points U | N.incl y ∈ E.left}
  have hs (y : Points U) : y ∈ F ↔ M.incl (Analytification.push j y) ∈ D.left := by
    rw [H.zero,← H'.zero,H₀]
    rfl
  let A : Chart D F := ⟨_,hj',hs,fun _ => outside M _⟩
  let A' : Chart E F := ⟨_,N.embedding,fun _ => Iff.rfl,fun _ => outside N _⟩
  let G : Points Z → F := fun y =>
    ⟨Analytification.push i y,show N.incl (Analytification.push i y) ∈ E.left by
      rw [← hi]
      exact (R.incl y).property⟩
  have eG (y : Points Z) : R.incl y = A'.onF (G y) := Subtype.ext (hi y)
  have hG : IsOpenEmbedding G := by
    apply IsOpenEmbedding.of_comp _ A'.onF_open
    rw [show A'.onF ∘ G = R.incl from funext fun y => (eG y).symm]
    exact R.embedding
  have eG' (y : Points Z) : (B.C r).inclusion.map
      ((B.C r).model.incl (Analytification.push k y)) = A.onF (G y) := by
    apply Subtype.ext
    rw [B.presents,← push_comp,← sq,push_comp]
    rfl
  have hb : pull A.back 2 b = pull A'.back 2 b' := by
    obtain ⟨t,ht,ht'⟩ := pull_to_chart H A (fun _ => rfl)
    obtain ⟨p,hp,hp'⟩ := pull_to_chart H' A' (fun y => congrArg N.incl (H₀ y).symm)
    have et : t = p := by
      apply PairMap.ext
      ext y
      funext l
      rw [Subsingleton.elim l 0,ht',hp']
    rw [ht,hp,et]
  obtain ⟨z₀,h₁,h₂⟩ := hZ (G x).val
  obtain ⟨u,hu₁,hu₂⟩ := localityThm L c hc D E h he _ F A A' (G x) 2
    (2*(d+1) : ℕ) b b' z z' z₀ hb h₁ h₂
  obtain ⟨v,hv₁,hv₂⟩ := hW x
  have : T2Space (Cap.out E).space := R.separated
  refine transfer_point (P := Cap.out D) (eG' x).symm (A.away _) out ?_
  refine chart_comparison (P := Cap.out D) (Q := Cap.out E) (G x) A.onF A'.onF
    A.onF_open A'.onF_open (A.away _) (A'.away _) _ (2*d) (by omega)
    u ((n : ℚ) • Betti.push (localMap G hG x) (2*d : ℕ) v) hu₁ hu₂ ?_ ?_ eq
  · rw [map_smul,map_smul]
    exact congrArg ((n : ℚ) • ·) (chart_cycle (i := (B.C r).inclusion) hk' hG
      A.onF_open (outside (B.C r).model _) (A.away _) eG'
        (fun y hy => Components.unique (B := B) r _ y out hy) hv₁)
  · rw [map_smul,map_smul]
    have hv := chart_cycle (P := Cap.out E) (Q := Cap.out E) (i := 𝟙 (Cap.out E))
      (x := x) (m := 2*d) (v := v) (w := w') R.embedding hG A'.onF_open (outside R x)
      (A'.away _) eG (fun y e => e) hv₂
    rw [composite (𝟙 (Cap.out E)),Category.id_comp] at hv
    exact congrArg ((n : ℚ) • ·) hv

end GermComparison

open private range_generic from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiNormalizationComponents

namespace Components
open Scheme.IdealSheafData
variable (B : Components X D M d I)

lemma centerOutside (r : I) (x : Points (B.C r).scheme) :
    (B.C r).inclusion.map ((B.C r).model.incl x) ∉ (Cap.out D).subspace := by
  change ((B.C r).inclusion.map ((B.C r).model.incl x)).val ∉ D.right
  rw [B.presents]
  exact outside M _

variable [Finite I]

lemma factor_component (r : I) :
    ∃ f : (B.C r).scheme ⟶ B.reduced, IsClosedImmersion f.left ∧ f ≫ B.inclusion = B.i r := by
  have := B.inclusion_closed
  have := B.closed r
  have := (B.C r).dim.2.1
  have hk : B.inclusion.left.ker ≤ (B.i r).left.ker := by
    rw [← map_bot (B.i r).left,le_map_iff_comap_le,le_bot_iff,← support_eq_top_iff,support_comap]
    apply top_unique
    intro z _
    apply B.inclusion.left.range_subset_ker_support
    rw [B.inclusion_range]
    apply mem_iUnion.mpr
    exact ⟨r,(B.image r) ▸ show (B.i r).left z ∈ range (B.i r).left.base from mem_range_self z⟩
  let g := IsClosedImmersion.lift B.inclusion.left (B.i r).left hk
  have hg : g ≫ B.inclusion.left = (B.i r).left := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (g ≫ B.inclusion.left) := hg.symm ▸ B.closed r
  exact ⟨Over.homMk g (by rw [← Over.w B.inclusion,← Category.assoc,hg,Over.w]),
    IsClosedImmersion.of_comp g B.inclusion.left,Over.OverMorphism.ext hg⟩

/-- Test a supported identity on one nonempty open per component, excluding
all other components. The compactification of the support is inherited. -/
lemma determine (hx : good X) (h : Cap.Good D) (q : ℤ) (eq : q = (2*d : ℕ))
    (z : H (Cap.out D) q) (w : H (Cap.out D) (2*d : ℕ))
    (test : ∀ r, ∃ V : (B.C r).scheme.left.Opens, (V : Set (B.C r).scheme.left).Nonempty ∧
      ∀ x : Points (B.C r).scheme, underlying x ∈ V →
      (∀ i, i ≠ r → (B.i r).left (underlying x) ∉ range (B.i i).left.base) →
      HEq (Betti.push (point (Cap.out D) _ (B.centerOutside r x)) q z)
        (Betti.push (point (Cap.out D) _ (B.centerOutside r x)) (2*d : ℕ) w)) :
    HEq z w := by
  subst q
  obtain ⟨N,hN⟩ := B.model h
  have := B.inclusion_closed
  have red : IsReduced B.reduced.left :=
    (SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure X.left B.closedSet).1
  choose f hf he using B.factor_component
  have comp (r : I) : (f r).left ≫ B.inclusion.left = (B.i r).left :=
    congrArg (fun m : (B.C r).scheme ⟶ X => m.left) (he r)
  have he' (r : I) (x : (B.C r).scheme.left) :
      B.inclusion.left ((f r).left x) = (B.i r).left x :=
    congrArg (fun m : (B.C r).scheme.left ⟶ X.left => m x) (comp r)
  let η (r : I) : B.reduced.left :=
    haveI := (B.C r).dim.2.1
    (f r).left (genericPoint (B.C r).scheme.left)
  have him (r : I) : B.inclusion.left (η r) = B.η r := by
    have := (B.C r).dim.2.1
    have := B.closed r
    have hr := B.image r
    change range (B.i r).left = _ at hr
    rw [range_generic] at hr
    unfold η
    rw [he']
    exact (Inseparable.eq (inseparable_iff_closure_eq.mpr hr))
  have inj : Function.Injective η := by
    intro r i hri
    apply B.distinct
    rw [← him,← him,hri]
  have image (r : I) : range (f r).left.base = closure {η r} := by
    have := (B.C r).dim.2.1
    have := hf r
    exact range_generic (f r).left
  have cov (y : B.reduced.left) : ∃ r, y ∈ range (f r).left.base := by
    have hm : B.inclusion.left y ∈ range B.inclusion.left.base := mem_range_self _
    rw [B.inclusion_range,mem_iUnion] at hm
    obtain ⟨r,hr⟩ := hm
    rw [← B.image] at hr
    obtain ⟨x,hx⟩ := hr
    exact ⟨r,x,B.inclusion.left.isClosedEmbedding.injective ((he' r x).trans hx)⟩
  choose V hv tests using test
  apply heq_of_eq
  apply ComponentTests.onComponentsThm _ _ N d (B.reduced_good hx) red I
    (fun r => (B.C r).scheme) f η (fun r => (B.C r).dim) hf inj image cov V hv z w
  intro r x hx' ho
  have hs : ∀ i, i ≠ r → (B.i r).left (underlying x) ∉ range (B.i i).left.base := by
    rintro i hi ⟨y,hy⟩
    exact ho i hi ⟨y,B.inclusion.left.isClosedEmbedding.injective
      (((he' i y).trans hy).trans (he' r _).symm)⟩
  have ep : (B.C r).inclusion.map ((B.C r).model.incl x) =
      N.incl (Analytification.push (f r) x) := by
    apply Subtype.ext
    rw [B.presents,hN,← ComplexPoints.push_comp,he]
  exact eq_of_heq (transfer_point (P := Cap.out D) ep (B.centerOutside r x)
    (outside N _) (tests r x hx' hs))

end Components

section Principal
open ProductOrientation
variable {L : Mixed.{0}} {c : Cap.Operation} {a : HC plane 2} {b : HC (Cap.co D) 2}

/-- A single equation on a normal affine variety, allowing multiple
irreducible components with different orders. -/
lemma normal_supported [Fintype I] [IsIntegral X.left] [IsAffine X.left]
    (hc : Cap.formula L c) (hx : IntegralDim X (d+1)) (hn : X.left.IsNormal)
    (h : Cap.Good D) (B : Components X D M d I)
    (ha : PositiveOrigin a) (s : Γ(X.left,⊤)) (H₀ : EquationOn M a b (𝟙 X) s)
    (n : I → ℚ) (hf : ∀ r, ∃ (π : X.left.presheaf.stalk (B.η r))
      (u : (X.left.presheaf.stalk (B.η r))ˣ) (m : ℕ),
      Irreducible π ∧ 0 < m ∧ X.left.presheaf.germ ⊤ (B.η r) trivial s = u.val * π ^ m ∧
        n r = (m : ℚ))
    {z : H D.rightPair (2*(d+1) : ℕ)} (hz : Positive M (d+1) z)
    (w : ∀ i, H (B.C i).pair (2*d : ℕ)) (hw : ∀ i, Positive (B.C i).model d (w i)) :
    HEq (c D h 2 (2*(d+1) : ℕ) b z)
      (∑ i, n i • Betti.push (B.C i).inclusion (2*d : ℕ) (w i)) := by
  have recast {r t : ℕ} (e : r = t) (v : H D.rightPair r) :
      HEq (c D h 2 r b v) (c D h 2 t b (reindex (P := D.rightPair) e v)) := by
    subst t
    rfl
  refine HEq.trans (recast (show 2*(d+1) = 2+2*d by omega) z) ?_
  refine B.determine hx.1 h _ (by omega) _ _ ?_
  intro r
  obtain ⟨π,u,m,hπ,hm,he,ho⟩ := hf r
  obtain ⟨V,hv,hs⟩ := branch_charts (C := B) (n := n) hx hn r s H₀ π u m hπ hm he ho
  exact ⟨V,hv,fun x hx' hother =>
    BranchChart.local_eq hc h ha _ (hs x hx' hother).some hz w hw⟩

/-- Push all the branches over a single component, weighting each order
by the degree of the extension of its generic residue field. -/
lemma one_descent {E : Cap.Data} (he : Cap.Good E) (h : Cap.Good D)
    (g : Cap.Map E D) (hc : Cap.formula L c)
    (d : ℕ) (b : HC (Cap.co D) 2) (z : H E.rightPair (2*(d+1) : ℕ))
    [Fintype I] (u : I → H (Cap.out E) (2*d : ℕ)) (v : H (Cap.out D) (2*d : ℕ))
    (m : I → ℤ) (e : I → ℕ) (n : ℕ)
    (hs : ∀ i, Betti.push g.onSupport (2*d : ℕ) (u i) = (e i : ℚ) • v)
    (hn : (n : ℤ) = ∑ i, (e i : ℤ) * m i)
    (hz : HEq (c E he 2 (2*(d+1) : ℕ) (pull g.back 2 b) z)
      (∑ i, (m i : ℚ) • u i)) :
    HEq (c D h 2 (2*(d+1) : ℕ) b (Betti.push g.f (2*(d+1) : ℕ) z))
      ((n : ℚ) • v) := by
  have t := descend he h g hc d b z (I := Unit) (J := fun _ => I) (fun _ => u)
    (fun _ => v) (fun _ => m) (fun _ => e) (fun _ => n) (fun _ => hs)
    (fun _ => hn) (by simpa only [Fintype.sum_unique] using hz)
  simpa only [Fintype.sum_unique] using t

open private fibre_coheight_eq_one
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

variable {Y Z : Variety} {f : Y ⟶ X} {s : Γ(X.left,⊤)} {i : Z ⟶ X}
    {W : I → Variety} {j : ∀ r, W r ⟶ Y} {p : ∀ r, W r ⟶ Z}

lemma extend_equation (P : PrincipalModels.Presentation f s i j p) (a : HC plane 2) :
    ∃ b : HC (Cap.co P.D) 2, Nonempty (EquationOn P.M a b (𝟙 X) s) := by
  obtain ⟨b,k,t,hk,ht,he⟩ := P.extendClass a
  let Q : Pair := ⟨TopCat.of (Points X),{x | P.M.incl x ∉ P.D.left}⟩
  have eid (x : Points X) : Analytification.push (𝟙 X) x = x :=
    Category.comp_id (x : origin ⟶ X)
  let L : chartPair (D := P.D) P.M (𝟙 X) ⟶ Q :=
    ⟨𝟙 _,fun x h e => h (by rw [eid]; exact e)⟩
  refine ⟨b,⟨⟨L ≫ k,L ≫ t,?_,fun y => ht y,?_,?_⟩⟩⟩
  · intro y
    rw [eid]
    exact hk y
  · intro y
    rw [eid,P.zero]
  · rw [← Cap.pull_comp,he,Cap.pull_comp]

variable [IsIntegral X.left] [IsIntegral (normalization X.left)]
    [IsFinite (fromNormalization X.left)] [IsDominant (fromNormalization X.left)]
    [IsLocallyNoetherian (normalization X.left)]

lemma pull_factor (hx : good X) (hn : (normalization X.left).IsNormal)
    (s : Γ(X.left,⊤)) (η : X.left) (hη : Order.coheight η = 1)
    (q : nonZeroDivisors (X.left.presheaf.stalk η))
    (hq : X.left.presheaf.germ ⊤ η trivial s = q.val) (hu : ¬ IsUnit q.val)
    (r : Branch (X := X) η) :
    let N := normalization X.left
    let ν := fromNormalization X.left
    ∃ (π : N.presheaf.stalk r.val) (u : (N.presheaf.stalk r.val)ˣ) (m : ℕ),
      Irreducible π ∧ 0 < m ∧ N.presheaf.germ ⊤ r.val trivial (ν.appTop s) = u.val * π ^ m ∧
        (branchOrder (X := X) η q r : ℚ) = (m : ℚ) := by
  have := hx.1
  have := hx.2.1
  rcases r with ⟨r,rfl⟩
  let ν := fromNormalization X.left
  have hr := fibre_coheight_eq_one X.hom ν (dimension_normalization X.left X.hom) r hη
  obtain ⟨π,u,m,hπ,hm,he,ho⟩ := stalk_factor hn ν r hr q hu
  refine ⟨π,u,m,hπ,hm,?_,?_⟩
  · exact ((ν.germ_stalkMap_apply ⊤ r trivial s).symm.trans
      (congrArg (ν.stalkMap r) hq)).trans he
  · exact (congrArg (Int.cast : ℤ → ℚ) ho).trans (Int.cast_natCast _)

def normalized_support {η : X.left} (hη : Order.coheight η = 1)
    (hx : good X) (i : Z ⟶ X) {s : Γ(X.left,⊤)}
    (hs : ∀ x : X.left, ¬ IsUnit (X.left.presheaf.germ ⊤ x trivial s) ↔ x ∈ range i.left.base)
    (W : Branch (X := X) η → Variety) (hw : ∀ r, IntegralDim (W r) d)
    (j : ∀ r, W r ⟶ normalized X) (p : ∀ r, W r ⟶ Z)
    (hj : ∀ r, IsClosedImmersion (j r).left)
    (hg : ∀ r, letI := (hw r).2.1;
                (j r).left (genericPoint (W r).left) = r.val)
    (hcov : ∀ y : normalization X.left, fromNormalization X.left y ∈ range i.left.base ↔
      ∃ r, y ∈ range (j r).left.base)
    (P : PrincipalModels.Presentation (normalizeMap X) s i j p) :
    Components (normalized X) P.E P.N d (Branch (X := X) η) := by
  have := hx.1
  have := hx.2.1
  have image (r : Branch (X := X) η) : range (j r).left.base = closure {r.val} := by
    have := (hw r).2.1
    have := hj r
    change range (j r).left = _
    rw [range_generic,hg]
  refine ⟨fun r => ⟨W r,hw r,P.P r,P.R r,P.u r⟩,j,hj,Subtype.val,Subtype.val_injective,
    ?_,image,P.branch,?_⟩
  · intro r
    exact fibre_coheight_eq_one X.hom (fromNormalization X.left)
      (dimension_normalization X.left X.hom) r.val (r.property.symm ▸ hη)
  · intro y
    rw [P.preimage,← not_ne_iff,← ComplexPoints.mem_basic,Scheme.mem_basicOpen_top,hs]
    exact (hcov (underlying y)).trans (exists_congr fun r => by rw [image])

end Principal

/-- The affine principal case is calculated on compatible compactifications
of the normalization and its image. The given ambient model will enter
only through comparison on the open set. -/
lemma affine_principal {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    {X Z : Variety} [IsIntegral X.left] [IsIntegral Z.left] [IsAffine X.left]
    {d : ℕ} (hx : IntegralDim X (d+1)) (hz : IntegralDim Z d) (i : Z ⟶ X)
    [IsClosedImmersion i.left] (η : X.left) (gen : i.left (genericPoint Z.left) = η)
    (codim : Order.coheight η = 1) (s : Γ(X.left,⊤)) (ne : s ≠ 0)
    (zero : ∀ x : X.left, ¬ IsUnit (X.left.presheaf.germ ⊤ x trivial s) ↔ x ∈ range i.left.base)
    (n : ℕ) (len : n = (Module.length (X.left.presheaf.stalk η)
      ((X.left.presheaf.stalk η) ⧸ Ideal.span {X.left.presheaf.germ ⊤ η trivial s})).toNat)
    {a : HC plane 2} (ha : PositiveOrigin a) :
    ∃ (D : Cap.Data) (h : Cap.Good D) (M : Model X D.rightPair) (R : Model Z (Cap.out D)),
      (∀ x, (R.incl x).val = M.incl (Analytification.push i x)) ∧
      ∃ (b : HC (Cap.co D) 2) (_ : EquationOn M a b (𝟙 X) s), ∃ z w,
        Positive M (d+1) z ∧ Positive R d w ∧
        HEq (c D h 2 (2*(d+1) : ℕ) b z) ((n : ℚ) • w) := by
  classical
  have := hx.1.1
  have := hx.1.2.1
  let ν := fromNormalization X.left
  obtain ⟨hi,hf,hd,hl⟩ := length_branches X.left X.hom
  let := noetherianOfFiniteType (ν ≫ X.hom)
  have hn := (SchemeFoundations.FiniteNormalizationTheorem.finiteNormalization ℂ X.left X.hom).1
  obtain ⟨hy,hyz⟩ := normalizationPush X _ hx
  let J := Branch (X := X) η
  let : Fintype J := (ν.finite_preimage_singleton η).fintype
  obtain ⟨W,hw,j,p,hj,hg,_,hp,hsur,sq,cov⟩ :=
    BettiNormalizationComponents.decomposition X Z d hx hz i η gen codim s ne zero
  have cover (y : normalization X.left) : ν y ∈ range i.left.base ↔
      ∃ r, y ∈ range (j r).left.base := by
    change y ∈ ν.base ⁻¹' range i.left.base ↔ _
    rw [← cov,Set.mem_iUnion]
  have onto : Function.Surjective ν := by
    rw [← Set.range_eq_univ,← ν.isClosedMap.isClosed_range.closure_eq,ν.denseRange.closure_range]
  have hyAff : IsAffine (normalized X).left := isAffine_of_isAffineHom ν
  obtain ⟨P⟩ := PrincipalModels.existenceThm X (normalized X) Z (normalizeMap X) s i
    hx.1 hy.1 hz.1 inferInstance hyAff inferInstance hi hf onto inferInstance inferInstance
    (fun y => (zero y).symm) J W j p (fun r => (hw r).1) (fun r => (hw r).2.1)
    hj sq cover
  obtain ⟨b,⟨H⟩⟩ := extend_equation P a
  obtain ⟨z,hz',_⟩ := integralThm _ _ P.M _ hx
  obtain ⟨w,hw',_⟩ := integralThm _ _ P.L _ hz
  refine ⟨P.D,P.hd,P.M,P.L,P.inc,b,H,z,w,hz',hw',?_⟩
  obtain ⟨y,hy',_⟩ := integralThm _ _ P.N _ hy
  choose v hv using fun r => (integralThm _ _ (P.R r) _ (hw r)).exists
  have hq : X.left.presheaf.germ ⊤ η trivial s ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral X.left (U := ⊤) η trivial)).mpr ne
  let q : nonZeroDivisors (X.left.presheaf.stalk η) :=
    ⟨_,mem_nonZeroDivisors_of_ne_zero hq⟩
  have hu : ¬ IsUnit q.val := (zero η).mpr ⟨genericPoint Z.left,gen⟩
  let m (r : J) := branchOrder (X := X) η q r
  rw [← hyz _ _ P.N P.M P.g.f P.pres y z hy' hz']
  refine one_descent P.he P.hd P.g hc d b y
    (fun r => Betti.push (P.u r) (2*d : ℕ) (v r)) w m
    (fun r => ν.residueDegree r.val) n ?_ ?_ ?_
  · intro r
    have := (hw r).2.1
    have := hj r
    have := hp r
    have e := branchPush (normalizeMap X) (j r) i (p r) (sq r)
      (inferInstanceAs (IsProper (p r).left)) (hsur r) (hw r) hz (P.R r) P.L
      (P.F r) (P.realizes r) (hv r) hw'
    rw [hg] at e
    rw [composite,P.commutes]
    exact e
  · rw [len,← finsum_eq_sum_of_fintype]
    exact hl η codim q
  · let B := normalized_support codim hx.1 i zero W hw j p hj hg cover P
    have := hy.2.1
    let H' := H.baseChange P.N (normalizeMap X) P.g P.pres (𝟙 (normalized X))
      (normalizeMap X) (by simp)
    exact normal_supported hc hy hn P.he B ha (ν.appTop s) H'
      (fun r => (m r : ℚ)) (fun r => pull_factor hx.1 hn s η codim q rfl hu r)
      hy' v hv

/-- Localize at the generic components, compare with compatible affine
presentations, and use the point values to recover the supported equality. -/
theorem divisorThm : divisor := by
  classical
  intro L c hc X d hx D h M I _ B n a b ha hb z hz w hw
  refine B.determine hx.1 h _ (by omega) _ _ ?_
  intro r
  obtain ⟨A⟩ := affine_chart hx hb r
  have := A.hu.2.1
  have := A.hz.2.1
  have := A.aff
  have := A.hi
  have := A.hk
  obtain ⟨E,he,N,R,hR,b',H',z',w',oz,ow,eq⟩ :=
    affine_principal hc A.hu A.hz A.i A.η A.gen A.codim A.s A.ne A.zero (n r) A.len ha
  refine ⟨A.k.left.opensRange,⟨A.k.left (genericPoint A.Z.left),genericPoint A.Z.left,rfl⟩,?_⟩
  intro x hx' ho
  have hm : x ∈ range (Analytification.push A.k) := by
    rw [(immersion_points A.k).2]
    exact hx'
  obtain ⟨y,rfl⟩ := hm
  have hloc := affine_transfer hc hx h r A.hu A.hz A.i A.j A.k A.hj A.hk A.sq A.s A.eqn
    he N R hR H' hz (hw r) oz ow (n r) eq y (B.centerOutside r _)
  rw [map_sum,Finset.sum_eq_single r]
  · exact hloc
  · intro i _ hi
    rw [map_smul,off_component _ _ _ (Components.misses (C := B) (r := r) (i := i) _ (ho i hi)),smul_zero]
  · simp

end GeoVolumeTwo.Betti.Cartier
