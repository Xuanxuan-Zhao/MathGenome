import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MULifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section
namespace IndexGeometry.TOP05.MULifting
open MUAdamsSpec TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication Couples
open MilnorGradedModelSpec (b Exp)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Complete
variable {p : Nat.Primes} {A : Type*} [AddCommGroup A]
local notation "Z" => PadicInt p.val

structure Complete (p : Nat.Primes) (F : ℕ → AddSubgroup A) : Prop where
  sep : ∀ x, (∀ s, x ∈ F s) → x = 0
  lim : ∀ a : ℕ → A, (∀ s, a (s+1) - a s ∈ F s) → ∃ x, ∀ s, x - a s ∈ F s
  pow : ∀ s (x : A), p.val^s • x ∈ F s

variable {F : ℕ → AddSubgroup A}

lemma approx (x : Z) (s : ℕ) : (p.val : Z)^s ∣ x - x.appr s :=
  Ideal.mem_span_singleton.mp (PadicInt.appr_spec s x)

lemma Complete.extend (H : Complete p F) (x : A) :
    ∃ a : Z →+ A, a 1 = x := by
  have aux (r : Z) : ∃ y : A, ∀ s (i : ℤ), (p.val : Z)^s ∣ r - i →
      y - i • x ∈ F s := by
    have diff (s : ℕ) (i j : ℤ) (hi : (p.val : Z)^s ∣ r - i)
        (hj : (p.val : Z)^s ∣ r - j) : i • x - j • x ∈ F s := by
      have h : (p.val : ℤ)^s ∣ i-j := by
        apply (PadicInt.pow_p_dvd_int_iff (p := p.val) _ _).mp
        have h := dvd_sub hj hi
        rw [sub_sub_sub_cancel_left] at h
        rwa [Int.cast_sub]
      obtain ⟨k,hk⟩ := h
      rw [← sub_smul,hk,mul_smul,← Nat.cast_pow, natCast_zsmul]
      exact H.pow _ _
    obtain ⟨y,hy⟩ := H.lim (fun s => (r.appr s : ℤ) • x) (fun s =>
      diff s _ _ (by rw [Int.cast_natCast]; exact dvd_trans (pow_dvd_pow _ (Nat.le_succ s)) (approx r _))
        (by rw [Int.cast_natCast]; exact approx r _))
    refine ⟨y,fun s i hi => ?_⟩
    have h := (F s).add_mem (hy s) (diff s (r.appr s) i (by rw [Int.cast_natCast]; exact approx r _) hi)
    rwa [sub_add_sub_cancel] at h
  choose a ha using aux
  have add (r t : Z) : a (r+t) = a r + a t := by
    apply sub_eq_zero.mp
    apply H.sep
    intro s
    have hr := ha r s (r.appr s) (by rw [Int.cast_natCast]; exact approx r _)
    have ht := ha t s (t.appr s) (by rw [Int.cast_natCast]; exact approx t _)
    have h := ha (r+t) s ((r.appr s : ℤ) + t.appr s) (by
      rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast,add_sub_add_comm]
      exact dvd_add (approx r _) (approx t _))
    rw [add_smul] at h
    convert (F s).sub_mem h ((F s).add_mem hr ht) using 1
    abel
  refine ⟨AddMonoidHom.mk' a add,sub_eq_zero.mp (H.sep _ fun s => ?_)⟩
  change a 1 - x ∈ F s
  simpa using ha 1 s 1 (by simp)

lemma Complete.ext (H : Complete p F) {f g : Z → A}
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (h : f 1 = g 1) (r : Z) : f r = g r := by
  let d := AddMonoidHom.mk' f hf - AddMonoidHom.mk' g hg
  have hd : d 1 = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  change d r = 0
  apply H.sep
  intro s
  obtain ⟨k,hk⟩ := approx r s
  have e : r = p.val^s • k + r.appr s • (1 : Z) := by
    rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,mul_one]
    exact sub_eq_iff_eq_add.mp hk
  rw [e,map_add,map_nsmul,map_nsmul,hd,smul_zero,add_zero]
  exact H.pow _ _
end Complete


open ThomHomologySpec (weight)
instance rowFinite (n : ℤ) : Finite (Row n) := by
  let k := (-n).toNat / 2
  have h (i : Row n) : weight i.val = k := by
    have e := i.property
    unfold column at e
    unfold k
    omega
  let f : Row n → ThomHomologySpec.Mono k k := fun i =>
    ⟨i.val,h i,(ThomHomology.length_le i.val).trans (h i).le⟩
  exact Finite.of_injective f fun _ _ e => Subtype.ext (congrArg (fun z : ThomHomologySpec.Mono k k => z.val) e)

section Layers
variable {p : Nat.Primes} {n : ℤ} {A : Type*} [AddCommGroup A]
local notation "Z" => PadicInt p.val
abbrev idx {s : ℕ} (i : Cell p.val s n) : Row n := ⟨i.val,i.property.1⟩
abbrev shift (p : Nat.Primes) (s : ℕ) (i : Row n) := s - cost p.val i.val
def scale (p : Nat.Primes) (s : ℕ) (i : Row n) : PadicInt p.val :=
  (p.val : PadicInt p.val) ^ shift p s i

structure Layers (p : Nat.Primes) (n : ℤ) (F : ℕ → AddSubgroup A) where
  top : ∀ x, x ∈ F 0
  anti : Antitone F
  D : ∀ s, F s →+ (Cell p.val s n →₀ ZMod p.val)
  ker : ∀ s x, D s x = 0 ↔ x.val ∈ F (s+1)

variable {F : ℕ → AddSubgroup A} (L : Layers p n F)
section
include L
lemma Layers.step (s : ℕ) (x : A) (h : x ∈ F s) : p.val • x ∈ F (s+1) := by
  apply (L.ker s (p.val • (⟨x,h⟩ : F s))).mp
  rw [map_nsmul]
  ext
  simp [nsmul_eq_mul]

lemma Layers.deep (s r : ℕ) (x : A) (h : x ∈ F s) : p.val^r • x ∈ F (s+r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ',mul_smul]
    exact L.step _ _ ih

lemma Layers.multiple (a : Z →+ A) (s : ℕ) (h : a 1 ∈ F s) (r : Z) : a r ∈ F s := by
  obtain ⟨k,hk⟩ := approx r s
  have e : r = p.val^s • k + r.appr s • (1 : Z) := by
    rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,mul_one]
    exact sub_eq_iff_eq_add.mp hk
  rw [e,map_add,map_nsmul,map_nsmul]
  exact (F s).add_mem (by simpa using L.deep 0 s (a k) (L.top _)) ((F s).nsmul_mem h _)

end
structure Basis (L : Layers p n F) (a : Row n → Z →+ A) : Prop where
  base : ∀ i, a i 1 ∈ F (cost p.val i.val)
  digit : ∀ s (i : Cell p.val s n) (h : a (idx i) (scale p s (idx i)) ∈ F s),
    L.D s ⟨_,h⟩ = b p.val i

variable {L} {a : Row n → PadicInt p.val →+ A}
variable (B : Basis L a)
include B
lemma Basis.mem (s : ℕ) (i : Row n) (r : Z) :
    a i (scale p s i * r) ∈ F s := by
  rw [scale,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul]
  apply L.anti (show s ≤ cost p.val i.val + shift p s i by unfold shift; omega)
  exact L.deep _ _ _ (L.multiple _ _ (B.base i) _)

lemma Basis.coeff (s : ℕ) (i : Cell p.val s n) (r : Z) :
    L.D s ⟨_,B.mem s (idx i) r⟩ = Finsupp.single i (PadicInt.toZMod r) := by
  let v : Z →+ F s := AddMonoidHom.mk' (fun t => ⟨_,B.mem s (idx i) t⟩)
    (fun x y => Subtype.ext (by simp [mul_add]))
  have e : L.D s (v 1) = b p.val i := by
    have h : a (idx i) (scale p s (idx i)) ∈ F s := by simpa using B.mem s (idx i) 1
    rw [show v 1 = ⟨_,h⟩ from Subtype.ext (by simp [v])]
    exact B.digit s i h
  obtain ⟨k,hk⟩ := approx r 1
  rw [pow_one] at hk
  have hr : r = p.val • k + r.appr 1 • (1 : Z) := by
    rw [nsmul_eq_mul,nsmul_eq_mul,mul_one]
    exact sub_eq_iff_eq_add.mp hk
  change L.D s (v r) = _
  rw [hr,map_add,map_nsmul,map_nsmul,map_add,map_nsmul,map_nsmul,e,
    map_add,map_nsmul,map_nsmul,map_one]
  ext j
  by_cases hj : i = j <;> simp [b,hj,nsmul_eq_mul]


lemma Basis.coord (s : ℕ) (i : Row n) (r : Z) (j : Cell p.val s n) :
    L.D s ⟨_,B.mem s i r⟩ j = if idx j = i then PadicInt.toZMod r else 0 := by
  by_cases h : cost p.val i.val ≤ s
  · let k : Cell p.val s n := ⟨i.val,i.property,h⟩
    have e : k = j ↔ idx j = i := ⟨fun h => by subst j; rfl,
      fun h => Subtype.ext (congrArg (fun z : Row n => z.val) h.symm)⟩
    change L.D s ⟨_,B.mem s (idx k) r⟩ j = _
    simp only [B.coeff,Finsupp.single_apply,e]
  · have e : idx j ≠ i := by rintro rfl; exact h j.property.2
    rw [ite_eq_right e,(L.ker _ _).mpr, Finsupp.zero_apply]
    exact L.anti (Nat.lt_of_not_ge h) (L.multiple _ _ (B.base i) _)

lemma Basis.sum (s : ℕ) (f : Coeff p n) (g : Row n → Z)
    (h : ∀ i, f i = scale p s i * g i) :
    ∃ hx : Finsupp.liftAddHom a f ∈ F s, ∀ j : Cell p.val s n,
      L.D s ⟨_,hx⟩ j = PadicInt.toZMod (g (idx j)) := by
  let := Fintype.ofFinite (Row n)
  let w : Row n → F s := fun i => ⟨_,B.mem s i (g i)⟩
  have eq : Finsupp.liftAddHom a f = (∑ i, w i).val := by
    change f.sum (fun i t => a i t) = _
    rw [Finsupp.sum_fintype _ _ (fun i => map_zero _)]
    change _ = (F s).subtype (∑ i, w i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h]; rfl
  rw [eq]
  refine ⟨(∑ i, w i).property,fun j => ?_⟩
  change L.D s (∑ i, w i) j = _
  rw [map_sum,Finsupp.finsetSum_apply]
  simp [w,B.coord]

lemma Basis.criterion (s : ℕ) (f : Coeff p n) :
    Finsupp.liftAddHom a f ∈ F s ↔ ∀ i, scale p s i ∣ f i := by
  refine ⟨?_,fun h => ?_⟩
  · induction s with
    | zero => simp [scale,shift]
    | succ s ih =>
      intro h
      choose g hg using ih (L.anti (Nat.le_succ s) h)
      obtain ⟨hx,he⟩ := B.sum s f g hg
      intro i
      by_cases hi : cost p.val i.val ≤ s
      · let j : Cell p.val s n := ⟨i.val,i.property,hi⟩
        have hz := he j
        rw [(L.ker _ _).mpr h,Finsupp.zero_apply] at hz
        have hd : (p.val : Z) ∣ g i := by
          rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
            ← PadicInt.ker_toZMod,RingHom.mem_ker]
          exact hz.symm
        rw [hg,scale,shift,Nat.succ_sub hi,pow_succ]
        exact mul_dvd_mul_left _ hd
      · simp [scale,shift,Nat.sub_eq_zero_of_le (Nat.lt_of_not_ge hi)]
  · choose g hg using h
    exact (B.sum s f g hg).choose


lemma Basis.injective : Function.Injective (Finsupp.liftAddHom a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply Finsupp.ext
  intro i
  apply PadicInt.ext_of_toZModPow.mp
  intro s
  rw [Finsupp.zero_apply,map_zero,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  have e := (B.criterion (s+cost p.val i.val) f).mp (by rw [h]; exact AddSubgroup.zero_mem _) i
  simpa [scale,shift] using e

lemma Basis.dense (x : A) (s : ℕ) : ∃ f, x - Finsupp.liftAddHom a f ∈ F s := by
  induction s with
  | zero => exact ⟨0,L.top _⟩
  | succ s ih =>
    obtain ⟨f,hf⟩ := ih
    let y : F s := ⟨_,hf⟩
    let g : Row n → Z := fun i =>
      if h : cost p.val i.val ≤ s then ((L.D s y ⟨i.val,i.property,h⟩).val : Z) else 0
    let t : Coeff p n := Finsupp.equivFunOnFinite.symm (fun i => scale p s i * g i)
    obtain ⟨ht,he⟩ := B.sum s t g (fun i => congrFun
      (Finsupp.equivFunOnFinite.apply_symm_apply (fun i : Row n => scale p s i * g i)) i)
    refine ⟨f+t,?_⟩
    rw [map_add,← sub_sub]
    apply (L.ker s (y - ⟨_,ht⟩)).mp
    rw [map_sub,sub_eq_zero]
    ext j
    rw [he]
    simp [g,idx,j.property.2]

lemma Basis.surjective (sep : ∀ x, (∀ s, x ∈ F s) → x = 0) :
    Function.Surjective (Finsupp.liftAddHom a) := by
  intro x
  choose f hf using B.dense x
  let u : ℕ → Row n → Z := fun s i => f s i
  obtain ⟨v,φ,hφ,hv⟩ := CompactSpace.tendsto_subseq u
  let t : Coeff p n := Finsupp.equivFunOnFinite.symm v
  refine ⟨t,Eq.symm (sub_eq_zero.mp (sep _ fun s => ?_))⟩
  have near : ∀ᶠ k in Filter.atTop, ∀ i : Row n,
      scale p s i ∣ (f (φ k) - t) i := by
    apply Filter.eventually_all.mpr
    intro i
    have hv' := tendsto_pi_nhds.mp hv i
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    filter_upwards [Metric.tendsto_nhds.mp hv' ((p.val : ℝ) ^ (-(shift p s i : ℤ)))
      (by positivity)] with k hk
    rw [Finsupp.sub_apply,show t i = v i from congrFun
      (Finsupp.equivFunOnFinite.apply_symm_apply v) i,scale,
      ← Ideal.mem_span_singleton,← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [dist_eq_norm] at hk
    exact hk.le
  obtain ⟨k,hk,hks⟩ := (near.and (hφ.tendsto_atTop.eventually (Filter.eventually_ge_atTop s))).exists
  have h := (F s).add_mem (L.anti hks (hf (φ k))) ((B.criterion s _).mpr hk)
  rwa [map_sub,sub_add_sub_cancel] at h
end Layers


lemma freeLift {M : Type*} [CommMonoid M] (Q : Exp → M → Prop)
    (unit : Q 0 1) (prod : ∀ i j x y, Q i x → Q j y → Q (i+j) (x*y))
    (gen : ∀ i, ∃ x, Q (Finsupp.single i 1) x) :
    ∃ f : Exp → M, (∀ i, Q i (f i)) ∧ ∀ i j, f (i+j) = f i * f j := by
  choose g hg using gen
  let f : Exp → M := fun i => i.prod fun j k => g j ^ k
  have add (i j) : f (i+j) = f i * f j :=
    Finsupp.prod_add_index' (h := fun j k => g j ^ k)
      (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)
  refine ⟨f,?_,add⟩
  intro i
  induction i using Finsupp.induction_linear with
  | zero => simpa [f] using unit
  | add i j hi hj => rw [add]; exact prod _ _ _ _ hi hj
  | single i k =>
    induction k with
    | zero => simpa [f] using unit
    | succ k ih =>
      rw [Finsupp.single_add,add]
      exact prod _ _ _ _ ih (by simpa [f] using hg i)

lemma cost_add (q : ℕ) (i j : Exp) : cost q (i+j) = cost q i + cost q j := by
  unfold cost
  apply Finsupp.sum_add_index'
  · simp
  · intros; split <;> simp

variable {P : Presentation.{0}} {E X : Ho.{0}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F X} {V : Data D} {U : Symbols V}
  {J : Degrees P} {m : Quiver.Hom (smash P X X) X}
  {p : Nat.Primes} {c : Chart p.val V}

abbrev G (V : Data D) (n : ℤ) := group V.lim.target (-n)
abbrev Total (V : Data D) := Σ n : ℤ, G V n

def Good (c : Chart p.val V) (i : Exp) (a : Total V) : Prop :=
  ∃ z : Cell p.val (cost p.val i) a.1, z.val = i ∧
    Leading V _ _ a.2 (c _ _ (b p.val z))

lemma family (W : Pair V U J m) (laws : RingLaws p W c)
    (gen : ∀ i, ∃ a, Good c (Finsupp.single i 1) a)
    (prod : ∀ (s t : ℕ) (n k : ℤ) (i : Cell p.val s n) (j : Cell p.val t k)
      (x : G V n) (y : G V k),
      Leading V s n x (c s n (b p.val i)) → Leading V t k y (c t k (b p.val j)) →
      ∃ z : Cell p.val (s+t) (n+k), z.val = i.val + j.val ∧
        Leading V (s+t) (n+k) (W.mul n k x y) (c _ _ (b p.val z))) :
    ∃ f : Exp → Total V, (∀ i, Good c i (f i)) ∧
      ∀ i j, f (i+j) = ⟨(f i).1+(f j).1,W.mul _ _ (f i).2 (f j).2⟩ := by
  obtain ⟨assoc,comm,u,hu,lead,_⟩ := laws
  let : CommMonoid (Total V) := {
    mul := fun a b => ⟨a.1+b.1,W.mul _ _ a.2 b.2⟩
    one := ⟨0,u⟩
    mul_assoc := fun a b d => Sigma.ext (add_assoc a.1 b.1 d.1) (assoc _ _ _ _ _ _)
    mul_comm := fun a b => Sigma.ext (add_comm a.1 b.1) (comm _ _ _ _)
    one_mul := fun a => Sigma.ext (zero_add a.1) (hu _ _)
    mul_one := fun a => Sigma.ext (add_zero a.1) ((comm _ _ a.2 u).trans (hu _ _)) }
  apply freeLift (Good c) _ _ gen
  · exact ⟨unitCell p.val 0,rfl,lead⟩
  · intro i j a d ha hd
    obtain ⟨x,hx,lx⟩ := ha
    obtain ⟨y,hy,ly⟩ := hd
    obtain ⟨z,hz,lz⟩ := prod _ _ _ _ x y a.2 d.2 lx ly
    unfold Good
    rw [cost_add]
    exact ⟨z,by rw [hz,hx,hy],lz⟩


lemma rep {i : Exp} {a : Total V} (h : Good c i a) {n : ℤ} (hi : column i = n) :
    ∃ x : G V n, a = ⟨n,x⟩ := by
  obtain ⟨k,y⟩ := a
  obtain ⟨z,hz,_⟩ := h
  have e : k = n := z.property.1.symm.trans (hz.symm ▸ hi : column z.val = n)
  subst k
  exact ⟨y,rfl⟩

lemma powerIndex {s t : ℕ} {n : ℤ} {x : G V n} {i : Cell p.val s n}
    {j : Cell p.val t n} (h : s = t) (e : i.val = j.val)
    (l : Leading V s n x (c s n (b p.val i))) : Leading V t n x (c t n (b p.val j)) := by
  subst t
  cases Subtype.ext e
  exact l

lemma bilinear {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {T : ℕ → AddSubgroup C} (H : Complete p T)
    (μ : A →+ B →+ C) (a : PadicInt p.val →+ A) (d : PadicInt p.val →+ B)
    (e : PadicInt p.val →+ C) (h : μ (a 1) (d 1) = e 1)
    (r u : PadicInt p.val) : μ (a r) (d u) = e (r*u) := by
  refine H.ext (f := fun r => μ (a r) (d u)) (g := fun r => e (r*u))
    (by intros; simp) (by intros; simp [add_mul]) ?_ r
  rw [one_mul]
  exact H.ext (f := fun u => μ (a 1) (d u)) (g := e)
    (by intros; simp) (map_add _) h u

theorem lift : MULiftingSpec.lifting := by
  intro p P E X R F D V U J m W c conv laws _ gr prod powers
  obtain ⟨e,he,_⟩ := gr
  have gen (i : ℕ) : ∃ a, Good c (Finsupp.single i 1) a := by
    let y : Exp := Finsupp.single i 1
    let s := cost p.val y
    let n := column y
    let j : Cell p.val s n := ⟨y,rfl,le_rfl⟩
    obtain ⟨z,hz⟩ := (e s n).surjective (c s n (b p.val j))
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    exact ⟨⟨n,x.val⟩,j,rfl,(he s n x _).mpr hz⟩
  obtain ⟨f,hf,mf⟩ := family W laws gen prod
  choose x hx using fun (n : ℤ) (i : Row n) => rep (hf i.val) i.property
  have lead (s : ℕ) (n : ℤ) (i : Cell p.val s n) :
      Leading V s n (p.val^(shift p s (idx i)) • x n (idx i)) (c s n (b p.val i)) := by
    have h := hf i.val
    rw [hx n (idx i)] at h
    obtain ⟨z,hz,lz⟩ := h
    exact powerIndex (Nat.add_sub_of_le i.property.2) hz
      (powers _ _ z _ lz (s-cost p.val i.val))
  let T := fun (n : ℤ) => filtration V.lim (-n)
  let L : ∀ n, Layers p n (T n) := fun n => {
    top := (conv.2 (-n)).1
    anti := antitone_nat_of_succ_le (conv.2 (-n)).2.1
    D := fun s => ((e s n).trans (c s n).symm).toAddMonoidHom.comp (V.cls s n)
    ker := by
      intro s y
      let d := (e s n).trans (c s n).symm
      change d (V.cls s n y) = 0 ↔ _
      rw [map_eq_zero_iff d d.injective]
      exact QuotientAddGroup.eq_zero_iff y }
  have H (n : ℤ) : Complete p (T n) :=
    ⟨(conv.2 (-n)).2.2.1,(conv.2 (-n)).2.2.2.1,
      fun s y => by simpa using (L n).deep 0 s y ((L n).top y)⟩
  choose a ha using fun n i => (H n).extend (x n i)
  have basis (n : ℤ) : Basis (L n) (a n) := by
    constructor
    · intro i
      rw [ha]
      have h := (lead (cost p.val i.val) n ⟨i.val,i.property,le_rfl⟩).1
      simpa [shift,idx] using h
    · intro s i h
      have l : Leading V s n (a n (idx i) (scale p s (idx i))) (c s n (b p.val i)) := by
        rw [scale,← Nat.cast_pow,← mul_one ((p.val ^ shift p s (idx i) : ℕ) : PadicInt p.val),
          ← nsmul_eq_mul,map_nsmul,ha]
        exact lead s n i
      change (c s n).symm (e s n (V.cls s n ⟨_,h⟩)) = _
      rw [(he s n ⟨_,h⟩ _).mp l,AddEquiv.symm_apply_apply]
  let equiv := fun n => AddEquiv.ofBijective (Finsupp.liftAddHom (a n))
    ⟨(basis n).injective,(basis n).surjective (H n).sep⟩
  have single (n : ℤ) (i : Row n) (r : PadicInt p.val) :
      equiv n (Finsupp.single i r) = a n i r := Finsupp.liftAddHom_apply_single _ _ _
  refine ⟨equiv,?_,fun n s t => (basis n).criterion s t,?_⟩
  · intro n k i j r u
    have col : column (i.val+j.val) = n+k := by
      refine Eq.trans (b := column i.val + column j.val) ?_ (congrArg₂ (· + ·) i.property j.property)
      simp [column,ThomHomology.add_weight,mul_add,add_comm]
    let z : Row (n+k) := ⟨_,col⟩
    refine ⟨z,rfl,?_⟩
    rw [single,single,single]
    apply bilinear (H (n+k))
    rw [ha,ha,ha]
    have eq := mf i.val j.val
    rw [hx n i,hx k j,hx (n+k) z] at eq
    exact eq_of_heq (Sigma.mk.inj eq.symm).2
  · intro s n i
    rw [single,ha]
    exact lead s n i

end IndexGeometry.TOP05.MULifting

