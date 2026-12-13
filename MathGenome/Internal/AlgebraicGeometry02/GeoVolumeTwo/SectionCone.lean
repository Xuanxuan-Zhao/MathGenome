import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCartier
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricProper
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SectionCone
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ConeDual
import Mathlib.Analysis.Convex.Combination

noncomputable section
open AlgebraicGeometry SchemeFoundations.DivisorSpecs Order
universe u
namespace GeoVolumeTwo.SectionCone
open Toric Birational ConeDual
attribute [local instance] Model.integral Model.locNoeth
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ : Set (Set (RealSpace N))} {a : FanRay Δ → ℚ} {d : FanRay Δ → ℤ}
  {q : ℕ} {σ : Set (RealSpace (N × ℤ))}

lemma lattice (h : IsLattice N) : IsLattice (N × ℤ) := by
  obtain ⟨hf,hr⟩ := h
  exact ⟨inferInstance,inferInstance⟩

abbrev projN : RealSpace (N × ℤ) →ₗ[ℝ] RealSpace N :=
  realMap (LinearMap.fst ℤ N ℤ)
abbrev incN : RealSpace N →ₗ[ℝ] RealSpace (N × ℤ) :=
  realMap (LinearMap.inl ℤ N ℤ)
abbrev height : RealDual (N × ℤ) :=
  extendCharacter _ (LinearMap.snd ℤ N ℤ)
abbrev upN : RealSpace (N × ℤ) := toReal _ (0,1)

lemma splitSpace (x : RealSpace (N × ℤ)) :
    x = incN (projN x) + height x • upN := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,add_smul]
    exact (congrArg₂ (· + ·) hx hy).trans (add_add_add_comm _ _ _ _)
  | tmul r z =>
    have e : z = (z.1, (0 : ℤ)) + z.2 • ((0 : N), (1 : ℤ)) := by ext <;> simp
    have h : height (toReal _ z) = (z.2 : ℝ) := pairing_lattice _ _
    have eq : toReal _ z = incN (projN (toReal _ z)) + height (toReal _ z) • upN := by
      rw [h]
      change toReal _ z = toReal _ (z.1, (0 : ℤ)) + _
      rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_add,← e]
    rw [show TensorProduct.tmul ℤ r z = r • toReal _ z by
      change _ = r • TensorProduct.tmul ℤ (1 : ℝ) z
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
    simpa [smul_add,smul_smul] using congrArg (r • ·) eq

def lifts (d : FanRay Δ → ℤ) : Option (FanRay Δ) → N × ℤ
  | none => (0,1)
  | some v => (v.val,d v)

def cut (d : FanRay Δ → ℤ) : Set (RealDual (N × ℤ)) :=
  {l | 0 ≤ l upN ∧ ∀ v, 0 ≤ l (toReal _ (v.val,d v))}

lemma cone [Finite (FanRay Δ)] (d : FanRay Δ → ℤ) :
    ∃ σ, RationalPolyhedral σ ∧ dualCone σ = cut d := by
  classical
  let := Fintype.ofFinite (Option (FanRay Δ))
  let e := (Fintype.equivFin (Option (FanRay Δ))).symm
  refine ⟨Comb (toReal _ ∘ (lifts d ∘ e)),⟨_,_,rfl⟩,?_⟩
  rw [dualComb]
  ext l
  constructor
  · intro h
    have all (v) : 0 ≤ l (toReal _ (lifts d v)) := by
      obtain ⟨i,rfl⟩ := e.surjective v
      exact h i
    exact ⟨all none,fun v => all (some v)⟩
  · intro h i
    change 0 ≤ l (toReal _ (lifts d (e i)))
    cases e i with
    | none => exact h.1
    | some v => exact h.2 v

def liftForm (m : RealDual N) (q : ℕ) : RealDual (N × ℤ) :=
  (q : ℝ) • (m.comp projN) + height

lemma lift_mem (hd : ∀ v, (d v : ℝ) = q * (a v : ℝ)) {m} (hm : m ∈ poly a) :
    liftForm m q ∈ cut d := by
  have ev (z : N × ℤ) : liftForm m q (toReal _ z) =
      q * m (toReal _ z.1) + (z.2 : ℝ) := by
    exact congrArg (_ + ·) (pairing_lattice (LinearMap.snd ℤ N ℤ) z)
  constructor
  · unfold upN
    simp [ev]
  · intro v
    rw [ev,hd,← mul_add]
    exact mul_nonneg (by positivity) (neg_le_iff_add_nonneg.mp (hm v))

lemma pointed (hd : ∀ v, (d v : ℝ) = q * (a v : ℝ)) (hq : 0 < q)
    (hp : (poly a).Nonempty) (hf : full (poly a)) (hs : dualCone σ = cut d) :
    StronglyConvex σ := by
  intro x hx hy
  have h (m) (hm : m ∈ poly a) : (q : ℝ) * m (projN x) + height x = 0 := by
    have hmem : liftForm m q ∈ dualCone σ := hs.symm ▸ lift_mem hd hm
    have hneg : 0 ≤ liftForm m q (-x) := hmem _ hy
    rw [map_neg] at hneg
    exact le_antisymm (neg_nonneg.mp hneg) (hmem _ hx)
  have hn := hf (projN x) (-height x / q) fun m hm =>
    (eq_div_iff (by positivity : (q : ℝ) ≠ 0)).mpr (by linarith [h m hm])
  obtain ⟨m,hm⟩ := hp
  have hz := h m hm
  simp [hn] at hz
  exact (splitSpace x).trans (by simp [hn,hz])

def Recession (Δ : Set (Set (RealSpace N))) : Prop :=
  ∀ m : Character N, (∀ v : FanRay Δ, 0 ≤ m v.val) → m = 0

open ToricCartier ToricWeil
open private supportInChart from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01
attribute [local instance] Atlas.immersion chartNonempty
variable {A : Model k Δ} {p : FanRay Δ ≃ BoundaryPrime A}
  {B : (FanRay Δ → ℤ) →+ WeilDiv A.X.left}

lemma recession (hp : IsProper A.X.hom) (ho : RayOrders A p) (hb : BoundaryMap A p B) :
    Recession Δ := by
  intro m hm
  have nonneg (x : RealSpace N) : 0 ≤ extendCharacter N m x := by
    obtain ⟨τ,ht,hx⟩ : x ∈ support Δ := by rw [(ToricProper.completeness A).mp hp]; trivial
    obtain ⟨s,hs⟩ := Divisors.regular_on_affine (normal A) (chartAffine A ht)
      ((chi_isUnit k m).map (laurentGerm A)).ne_zero (fun y _ => by
        rw [← character_divisor ho hb]
        by_cases h : y.val ∈ Set.range (fun v => (p v).val)
        · obtain ⟨v,hv⟩ := h
          change (p v).val = y.val at hv
          rw [← hv,(hb _).1]
          exact hm v
        · rw [(hb _).2 _ h])
    obtain ⟨r,rfl⟩ := chartOnto (A.j τ ht) s
    rw [chartGerm] at hs
    have hmem : m ∈ chartMonoid τ := supportInChart _ r m (by rw [germ_inj A hs];simp [chi])
    exact hmem x hx
  ext z
  have h := nonneg (-(toReal N z))
  rw [map_neg] at h
  have e : pairing (extendCharacter N m) (toReal N z) = 0 :=
    le_antisymm (neg_nonneg.mp h) (nonneg _)
  rw [pairing_lattice] at e
  exact_mod_cast e

abbrev wt (t : Character (N × ℤ)) : Character N := t.comp (LinearMap.inl ℤ N ℤ)
abbrev deg (t : Character (N × ℤ)) : ℤ := t (0,1)

lemma decomp (t : Character (N × ℤ)) (x : N) (z : ℤ) :
    t (x,z) = wt t x + z * deg t := by
  rw [show (x,z) = (x,(0 : ℤ)) + z • ((0 : N),(1 : ℤ)) by ext <;> simp,
    map_add,map_zsmul,smul_eq_mul]
  rfl

lemma test (hs : dualCone σ = cut d) (t : Character (N × ℤ)) :
    t ∈ chartMonoid σ ↔ 0 ≤ deg t ∧ ∀ v, -(deg t * d v) ≤ wt t v.val := by
  change extendCharacter _ t ∈ dualCone σ ↔ _
  rw [hs]
  have ev (z) : extendCharacter _ t (toReal _ z) = (t z : ℝ) := pairing_lattice _ _
  simp only [cut,Set.mem_ofPred_eq,upN,ev,Int.cast_nonneg_iff]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  rw [decomp,mul_comm,neg_le_iff_add_nonneg]

lemma testPair (hs : dualCone σ = cut d) (m : Character N) (n : ℕ) :
    pair m n ∈ chartMonoid σ ↔ ∀ v, -((n : ℤ) * d v) ≤ m v.val := by
  rw [test hs]
  simp [deg,wt,pair]

lemma extReal (h : IsLattice N) {m l : RealDual N}
    (he : ∀ x, m (toReal N x) = l (toReal N x)) : m = l := by
  obtain ⟨hf,hr⟩ := h
  apply ((Module.Free.chooseBasis ℤ N).baseChange ℝ).ext
  intro i
  rw [Module.Basis.baseChange_apply]
  exact he _

lemma sectionSet (_h : IsLattice N) (hr : Recession Δ) (hp : (poly a).Nonempty)
    (hd : ∀ v, (d v : ℝ) = q * (a v : ℝ)) (hq : 0 < q)
    (hs : dualCone σ = cut d) (t : Character (N × ℤ)) :
    t ∈ chartMonoid σ ↔ ∃ (m : Character N) (n : ℕ), t = pair m n ∧
      extendCharacter N m ∈ (fun x => ((n : ℝ) * q) • x) '' poly a := by
  have aux (m : Character N) (n : ℕ) : pair m n ∈ chartMonoid σ ↔
      extendCharacter N m ∈ (fun x => ((n : ℝ) * q) • x) '' poly a := by
    rw [testPair hs]
    have ev (z) : extendCharacter _ m (toReal _ z) = (m z : ℝ) := pairing_lattice _ _
    constructor
    · intro hm
      by_cases hn : n = 0
      · have hz := hr m (by simpa [hn] using hm)
        exact ⟨_,hp.choose_spec,by simp [hz,hn]⟩
      have pos : 0 < (n : ℝ) * q := by positivity
      refine ⟨((n : ℝ) * q)⁻¹ • extendCharacter N m,?_,smul_inv_smul₀ pos.ne' _⟩
      intro v
      rw [LinearMap.smul_apply,smul_eq_mul,ev,le_inv_mul_iff₀ pos]
      have hv : -((n : ℝ) * (d v : ℝ)) ≤ m v.val := by exact_mod_cast hm v
      rwa [hd,← mul_assoc,← mul_neg] at hv
    · rintro ⟨l,hl,he⟩ v
      dsimp only at he
      have hv := mul_le_mul_of_nonneg_left (hl v) (by positivity : 0 ≤ (n : ℝ) * q)
      change (n : ℝ) * q * _ ≤ (((n : ℝ) * q) • l : RealDual N) (toReal _ v.val) at hv
      rw [he,ev,mul_neg,mul_assoc,← hd] at hv
      exact_mod_cast hv
  constructor
  · intro ht
    have hn := ((test hs t).mp ht).1
    have e : t = pair (wt t) (deg t).toNat := by
      apply LinearMap.ext
      rintro ⟨x,z⟩
      rw [decomp]
      simp [pair,Int.toNat_of_nonneg hn,mul_comm]
    exact ⟨_,_,e,(aux _ _).mp (e ▸ ht)⟩
  · rintro ⟨m,n,rfl,hx⟩
    exact (aux _ _).mpr hx

lemma hull (h : IsLattice N) (hr : Recession Δ) (hp : (poly a).Nonempty)
    (hd : ∀ v, (d v : ℝ) = q * (a v : ℝ)) (hq : 0 < q)
    (hrat : RationalPolyhedral σ) (hs : dualCone σ = cut d) :
    ∃ S : Set (RealDual N), S.Finite ∧ poly a = convexHull ℝ S ∧
      ∀ x ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ m, (n : ℝ) • x = extendCharacter N m := by
  classical
  obtain ⟨r,w,hw⟩ := genDual (lattice h) hrat
  have hw' (i) : w i ∈ chartMonoid σ := by
    change extendCharacter _ (w i) ∈ dualCone σ
    rw [hw]
    exact combMem _ i
  have ex (i) := (sectionSet h hr hp hd hq hs (w i)).mp (hw' i)
  simp only [Set.mem_image] at ex
  choose m n he x hx eq using ex
  let I := Finset.univ.filter fun i => 0 < n i
  let S := x '' (I : Set (Fin r))
  refine ⟨S,I.finite_toSet.image _,Set.Subset.antisymm ?_ ?_,?_⟩
  · intro l hl
    have hm : liftForm l q ∈ dualCone σ := hs.symm ▸ lift_mem hd hl
    rw [hw] at hm
    obtain ⟨b,hb,hbe⟩ := hm
    have ev (z : N × ℤ) : (q : ℝ) * l (toReal N z.1) + (z.2 : ℝ) =
        ∑ i, b i * ((m i z.1 : ℝ) + (n i : ℝ) * (z.2 : ℝ)) := by
      have heval := congrArg (fun f : RealDual (N × ℤ) => f (toReal _ z)) hbe
      have ew (i) : extendCharacter _ (w i) (toReal _ z) =
          (m i z.1 : ℝ) + (n i : ℝ) * (z.2 : ℝ) := by
        change pairing (extendCharacter _ (w i)) _ = _
        rw [pairing_lattice,he]
        simp [pair]
      have el : liftForm l q (toReal _ z) = q * l (toReal N z.1) + (z.2 : ℝ) :=
        congrArg (_ + ·) (pairing_lattice (LinearMap.snd ℤ N ℤ) z)
      simpa only [el,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Function.comp_apply,ew] using heval
    let c := fun i => b i * (n i : ℝ)
    have hc : ∑ i ∈ I, c i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by
        simp [I] at hi
        simp [c,hi])]
      simpa [c] using (ev (0,1)).symm
    have sum : ∑ i ∈ I, c i • x i = l := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by
        simp [I] at hi
        simp [c,hi])]
      apply extReal h
      intro z
      apply mul_left_cancel₀ (by positivity : (q : ℝ) ≠ 0)
      rw [LinearMap.sum_apply,Finset.mul_sum]
      have hz : q * l (toReal N z) = ∑ i, b i * (m i z : ℝ) := by
        simpa using ev (z,0)
      rw [hz]
      apply Finset.sum_congr rfl
      intro i _
      have hi := congrArg (fun f : RealDual N => f (toReal N z)) (eq i)
      have em : extendCharacter N (m i) (toReal N z) = (m i z : ℝ) := pairing_lattice _ _
      simp only [LinearMap.smul_apply,smul_eq_mul,em] at hi
      rw [← hi]
      simp only [LinearMap.smul_apply,smul_eq_mul,c]
      ring
    rw [← sum]
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => mul_nonneg (hb i) (by positivity))
      hc (fun i hi => subset_convexHull ℝ S ⟨i,hi,rfl⟩)
  · apply convexHull_min
    · rintro _ ⟨i,_,rfl⟩
      exact hx i
    · intro y hy z hz b c hb hc hbc v
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hy v) hb,mul_le_mul_of_nonneg_left (hz v) hc,
        congrArg (fun t => t * (a v : ℝ)) hbc]
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨n i * q,Nat.mul_pos (Finset.mem_filter.mp hi).2 hq,m i,by rw [Nat.cast_mul];exact eq i⟩

lemma clearHull {S : Set (RealDual N)} (hs : S.Finite) (he : poly a = convexHull ℝ S)
    (hd : ∀ x ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ m, (n : ℝ) • x = extendCharacter N m) :
    ∃ r : ℕ, 0 < r ∧ ∀ q : ℕ, r ∣ q →
      ∃ T : Set (Character N), T.Finite ∧
        (fun x => (q : ℝ) • x) '' poly a = convexHull ℝ (extendCharacter N '' T) := by
  classical
  let := hs.fintype
  choose n hn m hm using fun x : S => hd x x.property
  refine ⟨∏ x, n x,Finset.prod_pos (fun x _ => hn x),?_⟩
  intro q hq
  have ex (x : S) : ∃ l : Character N, (q : ℝ) • x.val = extendCharacter N l := by
    obtain ⟨b,hb⟩ := dvd_trans (Finset.dvd_prod_of_mem n (Finset.mem_univ x)) hq
    refine ⟨b • m x,?_⟩
    rw [hb,Nat.mul_comm,Nat.cast_mul,mul_smul,hm,map_nsmul,Nat.cast_smul_eq_nsmul]
  choose l hl using ex
  refine ⟨Set.range l,Set.finite_range _,?_⟩
  have him : extendCharacter N '' Set.range l = (fun x => (q : ℝ) • x) '' S := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,x.property,hl x⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,(hl ⟨x,hx⟩).symm⟩
  rw [him,he]
  exact (convexHull_smul (q : ℝ) S).symm

open SchemeFoundations.CartierAndWeilDivisors (exists_equation)
variable {D : QDiv A.X.left} {C : CartierDiv A.X.left}
  {w : CartierDiv A.X.left →+ WeilDiv A.X.left}

lemma coefficients (hi : invariant A p D a) (hb : BoundaryMap A p B)
    (hw : ComputesWeil w) (hc : CartierMultiple D q C) :
    ∃ d : FanRay Δ → ℤ, w C = B d ∧ ∀ v, (d v : ℝ) = q * (a v : ℝ) := by
  have val (x : A.X.left) (hx : coheight x = 1) :
      (weilCoefficient (w C) x : ℚ) = q * D.val x := by
    obtain ⟨U,hu,f,hf⟩ := exists_equation C x
    rw [hw C U f hf ⟨x,hu⟩]
    exact (hc.2 U f hf ⟨x,hu⟩ hx).symm
  let d := fun v => weilCoefficient (w C) (p v).val
  refine ⟨d,?_,?_⟩
  · apply Subtype.ext
    apply DFunLike.ext
    intro x
    change weilCoefficient (w C) x = weilCoefficient (B d) x
    by_cases h : x ∈ Set.range (fun v => (p v).val)
    · obtain ⟨v,rfl⟩ := h
      exact ((hb d).1 v).symm
    rw [(hb d).2 x h]
    by_cases hx : coheight x = 1
    · have e := val x hx
      rw [hi.2 x h,mul_zero] at e
      exact_mod_cast e
    exact by_contra fun hn => hx ((w C).property hn)
  · intro v
    have e := val (p v).val (p v).property.1
    rw [hi.1] at e
    change (d v : ℚ) = _ at e
    exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) e

lemma multiple (hw : ComputesWeil w) (hc : CartierMultiple D q C)
    (b : ℕ) (h : 0 < q * b) : CartierMultiple D (q*b) (b • C) := by
  refine ⟨h,?_⟩
  intro U f hf x hx
  obtain ⟨V,hv,g,hg⟩ := exists_equation C x.val
  have e := hc.2 V g hg ⟨_,hv⟩ hx
  rw [← hw C V g hg ⟨_,hv⟩] at e
  rw [← hw _ _ _ hf x,map_nsmul]
  change _ = ((b • weilCoefficient (w C) x.val : ℤ) : ℚ)
  rw [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,← e,Nat.cast_mul]
  ring

lemma realize (ho : RayOrders A p) (hb : BoundaryMap A p B) (hw : ComputesWeil w)
    (he : w C = B d) (hs : dualCone σ = cut d) : realizes A C σ := by
  refine ⟨germ_inj A,?_⟩
  intro n b
  have en : w (n • C) = B (n • d) := by rw [map_nsmul,he,map_nsmul]
  rw [ToricCartier.sections A p ho B hb w hw _ _ en b]
  simp only [testPair hs, Pi.smul_apply,nsmul_eq_mul]

open AddMonoidAlgebra

def coordinates (σ : Set (RealSpace (N × ℤ))) : chartMonoid σ →+ ℤ × Character N where
  toFun t := (deg t.val,wt t.val)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coord_inj : Function.Injective (coordinates σ) := by
  intro a b e
  have hd : deg a.val = deg b.val := congrArg Prod.fst e
  have hw : wt a.val = wt b.val := congrArg Prod.snd e
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨x,z⟩
  rw [decomp,decomp b.val,hd,hw]

lemma coord_pair (m : Character N) (n : ℕ) (h : pair m n ∈ chartMonoid σ) :
    coordinates σ ⟨pair m n,h⟩ = ((n : ℤ),m) := by
  apply Prod.ext
  · simp [coordinates,deg,pair]
  · apply LinearMap.ext
    intro z
    simp [coordinates,wt,pair]

lemma curry_coeff (f : AddMonoidAlgebra k (ℤ × Character N)) (i : ℤ) (m : Character N) :
    ((curryRingEquiv f).coeff i).coeff m = f.coeff (i,m) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single z c =>
    obtain ⟨j,l⟩ := z
    by_cases hi : j = i <;> by_cases hm : l = m <;>
      simp only [curryRingEquiv_single,coeff_single,Finsupp.single_apply,Prod.mk.injEq,hi,hm, and_true, and_false, ↓reduceIte, coeff_zero,Finsupp.zero_apply]

set_option maxHeartbeats 800000 in
lemma identify (hs : dualCone σ = cut d) (hr : realizes A C σ) : ringImage A C σ := by
  classical
  let G : MonoidRing k (chartMonoid σ) →+* AddMonoidAlgebra k (ℤ × Character N) :=
    mapDomainRingHom k (coordinates σ)
  let F := (mapRingHom ℤ (laurentGerm A)).comp (curryRingEquiv.toRingHom.comp G)
  have mon (m : Character N) (n : ℕ) (h : pair m n ∈ chartMonoid σ) (c : k) :
      F (single ⟨pair m n,h⟩ c) = single (n : ℤ) (laurentGerm A (single m c)) := by
    change mapRingHom ℤ (laurentGerm A) (curryRingEquiv (mapDomain (coordinates σ)
      (single ⟨pair m n,h⟩ c))) = _
    rw [mapDomain_single,coord_pair m n h,curryRingEquiv_single,mapRingHom_single]
  refine ⟨F,?_,mon,?_⟩
  · have injG : Function.Injective G := mapDomain_injective coord_inj
    have injM : Function.Injective (mapRingHom ℤ (laurentGerm A)) :=
      map_injective (laurentGerm A).toAddMonoidHom hr.1
    exact injM.comp (curryRingEquiv.injective.comp injG)
  intro g
  constructor
  · rintro ⟨f,rfl⟩ i hi
    let u := (curryRingEquiv (G f)).coeff i
    have ei : (F f).coeff i = laurentGerm A u := coeff_mapRingHom (laurentGerm A) (curryRingEquiv (G f)) i
    have supp (m) (hm : u.coeff m ≠ 0) :
        ∃ n : ℕ, i = n ∧ pair m n ∈ chartMonoid σ := by
      change ((curryRingEquiv (G f)).coeff i).coeff m ≠ 0 at hm
      rw [curry_coeff] at hm
      change (mapDomain (coordinates σ) f).coeff (i,m) ≠ 0 at hm
      rw [coeff_mapDomain] at hm
      obtain ⟨t,_,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
        (Finsupp.mem_support_iff.mpr hm))
      have ed : deg t.val = i := congrArg Prod.fst e
      have ew : wt t.val = m := congrArg Prod.snd e
      obtain ⟨hn,ht⟩ := (test hs t.val).mp t.property
      rw [ed] at hn
      rw [ed,ew] at ht
      exact ⟨i.toNat,(Int.toNat_of_nonneg hn).symm,(testPair hs _ _).mpr
        (by rwa [Int.toNat_of_nonneg hn])⟩
    have hn : ∃ m, u.coeff m ≠ 0 := by
      by_contra! ha
      have hz : u = 0 := by ext m;exact ha m
      exact hi (by rw [ei,hz,map_zero])
    obtain ⟨m,hm⟩ := hn
    obtain ⟨n,e,_⟩ := supp m hm
    refine ⟨n,e,(hr.2 n _).mpr ⟨u,ei.symm,?_⟩⟩
    intro l hl
    obtain ⟨j,hj,hh⟩ := supp l hl
    rwa [show j = n by omega] at hh
  · intro hg
    rw [← sum_coeff_single g,Finsupp.sum]
    apply F.range.sum_mem
    intro i hi
    obtain ⟨n,rfl,s⟩ := hg i (Finsupp.mem_support_iff.mp hi)
    obtain ⟨f,hf,supp⟩ := (hr.2 n _).mp s
    rw [← hf]
    let L := (singleAddHom (n : ℤ) :
      A.X.left.functionField →+ AddMonoidAlgebra A.X.left.functionField ℤ).comp
      (laurentGerm A).toAddMonoidHom
    change L f ∈ F.range
    rw [← sum_coeff_single f,Finsupp.sum,map_sum]
    apply F.range.sum_mem
    intro m hm
    exact ⟨_,mon m n (supp m (Finsupp.mem_support_iff.mp hm)) _⟩

theorem sectionCone : result.{u} := by
  intro k _ N _ Δ A hprop p _ ho D a hi hcart hp hf
  have := finite_rays A.fan
  obtain ⟨B,hb⟩ := boundaryMap_exists p
  obtain ⟨w,hw,_⟩ := Divisors.comparison A.X.left (fun x => ⟨inferInstance,A.normal x⟩)
  obtain ⟨j,C,hc⟩ := hcart
  have hr := recession hprop ho hb
  obtain ⟨d,_,hd⟩ := coefficients hi hb hw hc
  obtain ⟨σ,hs,he⟩ := cone d
  obtain ⟨S,hS,hullS,den⟩ := hull A.fan.1 hr hp hd hc.1 hs he
  obtain ⟨r,hrpos,clear⟩ := clearHull hS hullS den
  refine ⟨⟨S,hS,hullS⟩,j*r,Nat.mul_pos hc.1 hrpos,?_⟩
  intro q hq hdiv
  have hlat := clear q (dvd_trans (dvd_mul_left _ _) hdiv)
  obtain ⟨b,rfl⟩ := dvd_trans (dvd_mul_right j r) hdiv
  have hc' := multiple hw hc b hq
  obtain ⟨e,hwe,he'⟩ := coefficients hi hb hw hc'
  obtain ⟨τ,ht,ht'⟩ := cone e
  have hcone : IsCone τ := ⟨ht,pointed he' hq hp hf ht'⟩
  have hl := lattice A.fan.1
  obtain ⟨dom,norm⟩ := TOR01.normal hl hcone k
  refine ⟨_,hc',hlat,τ,hcone,sectionSet A.fan.1 hr hp he' hq ht',
    realize ho hb hw hwe ht',identify ht' (realize ho hb hw hwe ht'),dom,norm,?_⟩
  apply AddMonoidAlgebra.finiteType_iff_fg.mpr
  apply (AddMonoid.fg_iff_addSubmonoid_fg _).mpr
  obtain ⟨s,fin,e⟩ := (TOR01.monoid hl hcone).1
  exact (AddSubmonoid.fg_iff _).mpr ⟨s,e,fin⟩

end GeoVolumeTwo.SectionCone
