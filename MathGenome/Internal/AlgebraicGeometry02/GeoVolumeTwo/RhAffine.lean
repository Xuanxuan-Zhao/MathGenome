import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopGood
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.Tactic.NoncommRing
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhAffine
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopDelta
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section
namespace GeoVolumeTwo.RhAffine
open GeoVolumeTwo.Differential DOP01 DopDelta RH RH.Affine
attribute [local instance] scalars
set_option backward.isDefEq.respectTransparency false

/- Point support. A basis of ker z gives a map from a direct sum of delta modules. Injectivity is detected on ker z and surjectivity follows by lifting successive powers of z. -/
lemma vac_ne : vacuum 1 ≠ 0 := by
  intro h
  have e := evOne 1
  rw [h,map_zero] at e
  exact zero_ne_one e

lemma delta_nil (s : Delta 1) : ∃ n : ℕ, z ^ n • s = 0 := by
  obtain ⟨n,hn⟩ := exhausted s
  refine ⟨n+1, ?_⟩
  induction n generalizing s with
  | zero =>
    have h := lowerX 0 _ _ hn
    rw [Nat.cast_zero, zero_sub, bottom, Submodule.mem_bot] at h
    rw [pow_one]
    exact h
  | succ n ih =>
    have h := lowerX 0 _ _ hn
    rw [Nat.cast_succ, add_sub_cancel_right] at h
    rw [pow_succ, mul_smul]
    exact ih _ h

lemma delta_simple : IsSimpleModule LineD (Delta 1) := by
  let : Nontrivial (Delta 1) := ⟨_,_,vac_ne⟩
  apply (isSimpleModule_iff _ _).mpr
  refine { eq_bot_or_eq_top := ?_ }
  intro S
  by_cases h : S = ⊥
  · exact Or.inl h
  obtain ⟨s,hs,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact Or.inr (simpleD S s hs hne)

lemma killed (s : Delta 1) (h : z • s = 0) :
    s = (evDelta 1 s).coeff 0 • vacuum 1 :=
  constant_of_killed s fun i => by rw [Subsingleton.elim i 0]; exact h

theorem delta : Specs.GeoVolumeTwo.RhAffine.delta := by
  refine ⟨delta_nil,delta_simple,?_⟩
  intro f
  have hv := killed (f (vacuum 1)) (by rw [← map_smul]; unfold z; rw [killVac,map_zero])
  refine ⟨(evDelta 1 (f (vacuum 1))).coeff 0, ?_, ?_⟩
  · intro s
    obtain ⟨n,hn⟩ := exhausted s
    obtain ⟨P,_,rfl⟩ := (generated _ _).mp hn
    rw [map_smul]; conv => lhs; rw [hv,smul_comm]
  · intro c hc
    have h := (hc (vacuum 1)).symm.trans hv
    exact smul_left_injective ℂ vac_ne h

variable {M : ModD} {ι : Type}

def fromDelta (v : zeroSpace M) : Delta 1 →ₗ[LineD] M :=
  (deltaIdeal 1).liftQ (LinearMap.toSpanSingleton LineD M v.val) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Subsingleton.elim i 0]
    exact v.property)

lemma fromVac (v : zeroSpace M) : fromDelta v (vacuum 1) = v.val := by
  change (1 : LineD) • v.val = _
  rw [one_smul]

def assembly (b : Module.Basis ι ℂ (zeroSpace M)) : (ι →₀ Delta 1) →ₗ[LineD] M :=
  Finsupp.lsum ℕ fun i => fromDelta (b i)

lemma assembly_vac (b : Module.Basis ι ℂ (zeroSpace M)) (i : ι) :
    assembly b (Finsupp.single i (vacuum 1)) = (b i).val := by
  unfold assembly
  rw [Finsupp.lsum_single,fromVac]

def seeds (ι : Type) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ Delta 1) :=
  Finsupp.linearCombination ℂ fun i => Finsupp.single i (vacuum 1)

lemma seeds_apply (c : ι →₀ ℂ) (i : ι) : seeds ι c i = c i • vacuum 1 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp; exact (zero_smul ℂ (vacuum 1)).symm
  | add a b ha hb => simp [ha,hb]; exact (add_smul (a i) (b i) (vacuum 1)).symm
  | single j a => by_cases h : j = i <;> simp [seeds,h]; exact (zero_smul ℂ (vacuum 1)).symm

lemma assembly_seeds (b : Module.Basis ι ℂ (zeroSpace M)) (c : ι →₀ ℂ) :
    assembly b (seeds ι c) = (b.repr.symm c).val := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a d ha hd => simp [ha,hd]
  | single i a =>
    rw [seeds,Finsupp.linearCombination_single,← IsScalarTower.algebraMap_smul LineD,
      map_smul,assembly_vac]
    change a • (b i).val = _
    simp [Module.Basis.repr_symm_apply]

lemma sum_nil (x : ι →₀ Delta 1) : ∃ n : ℕ, z ^ n • x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,smul_zero _⟩
  | single i v =>
    obtain ⟨n,h⟩ := delta_nil v
    exact ⟨n, by rw [Finsupp.smul_single,h,Finsupp.single_zero]⟩
  | add x y hx hy =>
    obtain ⟨n,h⟩ := hx
    obtain ⟨m,k⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [smul_add]
    conv => lhs; lhs; rw [pow_add,mul_smul,h,smul_zero]
    rw [add_comm m n,pow_add,mul_smul,k,smul_zero,zero_add]

lemma assembly_inj (b : Module.Basis ι ℂ (zeroSpace M)) :
    Function.Injective (assembly b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,h⟩ := sum_nil x
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,mul_smul] at h
    have hz := ih (z • x) (by rw [map_smul,hx,smul_zero]) h
    let c := x.mapRange (fun v => (evDelta 1 v).coeff 0) (by simp)
    have he : x = seeds ι c := by
      ext i
      rw [seeds_apply]
      simp only [c,Finsupp.mapRange_apply]
      exact killed _ (congrArg (fun w : ι →₀ Delta 1 => w i) hz)
    rw [he, assembly_seeds] at hx
    have hc : c = 0 := b.repr.symm.injective (by rw [map_zero]; exact Subtype.ext hx)
    rw [he,hc,map_zero]

lemma dz : partialZ * z = z * partialZ + 1 := by
  simpa [partialZ,z] using dx (0 : Fin 1) 0

lemma dz_pow (n : ℕ) : partialZ * z^(n+1) =
    z^(n+1) * partialZ + (n+1 : LineD) * z^n := by
  induction n with
  | zero => simpa using dz
  | succ n ih =>
    rw [pow_succ z (n+1), ← mul_assoc, ih,add_mul,mul_assoc _ partialZ,dz,
      mul_assoc _ (z^n),← pow_succ,Nat.cast_succ]
    noncomm_ring

local instance tower (M : ModD) : IsScalarTower ℂ LineD M := IsScalarTower.of_compHom ℂ LineD M

lemma lift_power (S : Submodule LineD M) (x : M) (hx : x ∈ S) (hz : z • x = 0)
    (n : ℕ) : ∃ y ∈ S, z^n • y = x := by
  induction n with
  | zero => exact ⟨x,hx,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    have h := congrArg (fun a : LineD => a • y) (dz_pow n)
    change (partialZ * z^(n+1)) • y = _ at h
    simp only [add_smul,mul_smul,pow_succ' z n,he,hz,smul_zero] at h
    let c : ℂ := n+1
    have hc : c ≠ 0 := by unfold c; exact_mod_cast Nat.succ_ne_zero n
    have hd : z^(n+1) • (partialZ • y) = -(c • x) := by
      rw [← IsScalarTower.algebraMap_smul LineD c x]
      simp only [c,map_add,map_natCast,map_one,pow_succ',mul_smul,add_smul]
      exact eq_neg_of_add_eq_zero_left h.symm
    refine ⟨-(c⁻¹ • (partialZ • y)), S.neg_mem ((S.restrictScalars ℂ).smul_mem _
      (S.smul_mem _ hy)), ?_⟩
    rw [smul_neg,smul_comm,hd,smul_neg,neg_neg,inv_smul_smul₀ hc]

lemma assembly_surj (b : Module.Basis ι ℂ (zeroSpace M)) (hp : PointSupported M) :
    Function.Surjective (assembly b) := by
  intro x
  change x ∈ LinearMap.range (assembly b)
  obtain ⟨n,h⟩ := hp x
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_smul] at h
    rw [h]; exact Submodule.zero_mem _
  | succ n ih =>
    rw [pow_succ',mul_smul] at h
    let v : zeroSpace M := ⟨z^n • x,h⟩
    have hv : v.val ∈ LinearMap.range (assembly b) :=
      ⟨seeds ι (b.repr v), by rw [assembly_seeds,LinearEquiv.symm_apply_apply]⟩
    obtain ⟨y,hy,he⟩ := lift_power _ _ hv h n
    have hh := ih (x-y) (by rw [smul_sub,he]; exact sub_self _)
    simpa using (LinearMap.range (assembly b)).add_mem hh hy

lemma finite_indices [Module.Finite LineD (ι →₀ Delta 1)] : Finite ι := by
  classical
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := LineD) (M := ι →₀ Delta 1)
  let t := Finset.univ.biUnion fun j => (s j).support
  suffices ∀ i : ι, i ∈ t from Finite.of_injective (fun i => (⟨i,this i⟩ : t))
    (fun _ _ h => congrArg Subtype.val h)
  intro i
  by_contra hi
  have h : Finsupp.single i (vacuum 1) ∈ Submodule.span LineD (Set.range s) := by
    rw [hs]; trivial
  have aux (x : ι →₀ Delta 1) (hx : x ∈ Submodule.span LineD (Set.range s)) : x i = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      by_contra hn
      exact hi (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _, Finsupp.mem_support_iff.mpr hn⟩)
    | zero => rfl
    | add x y _ _ ha hb => simp [ha,hb]
    | smul a x _ ha => simp [ha]
  exact vac_ne (by simpa using aux _ h)

theorem torsion : Specs.GeoVolumeTwo.RhAffine.torsion := by
  classical
  intro M hp
  have decomp (ι : Type) (b : Module.Basis ι ℂ (zeroSpace M)) :
      ∃ e : (ι →₀ Delta 1) ≃ₗ[LineD] M,
        ∀ i, e (Finsupp.single i (vacuum 1)) = (b i).val :=
    ⟨LinearEquiv.ofBijective (assembly b) ⟨assembly_inj b,assembly_surj b hp⟩,assembly_vac b⟩
  let ι := Module.Free.ChooseBasisIndex ℂ (zeroSpace M)
  let b : Module.Basis ι ℂ (zeroSpace M) := Module.Free.chooseBasis ℂ _
  obtain ⟨e,_⟩ := decomp ι b
  refine ⟨decomp, ?_, ?_⟩
  · intro h
    let := Module.Finite.equiv e.symm
    let : Finite ι := finite_indices
    let := Fintype.ofFinite ι
    exact ⟨Module.Finite.of_basis b, Fintype.card ι,
      ⟨e.symm.trans ((Finsupp.domLCongr (Fintype.equivFin ι)).trans
        (Finsupp.linearEquivFunOnFinite _ _ _))⟩⟩
  · intro h
    let := IsSimpleModule.nontrivial LineD M
    let := delta_simple
    have hi : Nonempty ι := by
      by_contra! hh
      obtain ⟨m,hm⟩ := exists_ne (0 : M)
      exact hm (e.symm.injective (by ext i; exact isEmptyElim i))
    obtain ⟨i⟩ := hi
    have hf : fromDelta (b i) ≠ 0 := by
      intro h0
      apply b.ne_zero i
      exact Subtype.ext ((fromVac (b i)).symm.trans (by rw [h0]; rfl))
    exact ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hf)).symm⟩

/- Order filtration. The initial coefficient ideals increase with the order. Stabilization along the diagonal of a chain controls all sufficiently high orders at once. -/
namespace Order
open Polynomial
abbrev R := Polynomial ℂ
abbrev ev : R →ₐ[ℂ] LineD := aeval z

lemma comm (p : R) : ∃ q : R, partialZ * ev p = ev p * partialZ + ev q := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    rw [map_zero,add_zero,aeval_C,Algebra.commutes]
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b, ?_⟩
    rw [map_add,map_add,mul_add,ha,hb,add_mul,add_add_add_comm]
  | monomial n c ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨C c * X^n + a*X,?_⟩
    rw [pow_succ,← mul_assoc,map_mul _ (C c * X^n),map_add,map_mul _ a,aeval_X,
      ← mul_assoc,ha,add_mul,mul_assoc _ partialZ,dz]
    noncomm_ring

def lower : ℕ → LineD → Prop
  | 0, x => x = 0
  | n+1, x => ∃ (p : R) (y : LineD), lower n y ∧ x = ev p * partialZ^n + y

variable {n : ℕ} {x y : LineD}

lemma step (h : lower n x) : lower (n+1) x :=
  ⟨0,x,h,by rw [map_zero,zero_mul,zero_add]⟩

lemma mono {m : ℕ} (h : lower n x) (le : n ≤ m) : lower m x := by
  induction le with
  | refl => exact h
  | step _ ih => exact step ih

lemma zero (n : ℕ) : lower n 0 := mono (n := 0) rfl (Nat.zero_le n)

lemma plus (h : lower n x) (k : lower n y) : lower n (x+y) := by
  induction n generalizing x y with
  | zero => simp [lower] at *
            simp [h,k]
  | succ n ih =>
    obtain ⟨p,a,ha,rfl⟩ := h
    obtain ⟨q,b,hb,rfl⟩ := k
    exact ⟨p+q,a+b,ih ha hb, by rw [map_add,add_mul,add_add_add_comm]⟩

lemma left (p : R) (h : lower n x) : lower n (ev p * x) := by
  induction n generalizing x with
  | zero => change x = 0 at h; rw [h,mul_zero]; rfl
  | succ n ih =>
    obtain ⟨q,y,hy,rfl⟩ := h
    exact ⟨p*q,_,ih hy,by rw [map_mul,mul_add,mul_assoc]⟩

lemma minus (h : lower n x) (k : lower n y) : lower n (x-y) := by
  have t := left (-1) k
  rw [map_neg,map_one,show (-1 : LineD) * y = -y from neg_one_mul y] at t
  rw [sub_eq_add_neg]
  exact plus h t

lemma term (p : R) (n : ℕ) : lower (n+1) (ev p * partialZ^n) :=
  ⟨p,0,zero _,by rw [add_zero]⟩

lemma raise (h : lower n x) : lower (n+1) (partialZ * x) := by
  induction n generalizing x with
  | zero => change x = 0 at h; rw [h,mul_zero]; exact zero _
  | succ n ih =>
    obtain ⟨p,y,hy,rfl⟩ := h
    obtain ⟨q,hq⟩ := comm p
    refine ⟨p,_,plus (term q n) (ih hy),?_⟩
    rw [mul_add,← mul_assoc,hq,add_mul,mul_assoc,pow_succ',add_assoc]

lemma exhaust (x : LineD) : ∃ n, lower n x := by
  have aux (t : LineD) : ∀ y, (∃ n, lower n y) → ∃ n, lower n (t*y) := by
    obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel 1) t
    induction w using FreeAlgebra.induction with
    | grade0 c =>
      rintro y ⟨n,h⟩
      rw [AlgHom.commutes]
      exact ⟨n, by simpa using left (C c) h⟩
    | grade1 a =>
      rintro y ⟨n,h⟩
      cases a with
      | inl i =>
        rw [Subsingleton.elim i 0]
        change ∃ k, lower k (z*y)
        exact ⟨n, by simpa using left X h⟩
      | inr i =>
        rw [Subsingleton.elim i 0]
        exact ⟨n+1,raise h⟩
    | mul a b ha hb => intro y h; rw [map_mul,mul_assoc]; exact ha _ (hb _ h)
    | add a b ha hb =>
      intro y h
      obtain ⟨n,hn⟩ := ha _ h
      obtain ⟨m,hm⟩ := hb _ h
      rw [map_add,add_mul]
      exact ⟨max n m,plus (mono hn (le_max_left _ _)) (mono hm (le_max_right _ _))⟩
  simpa using aux x 1 ⟨1,by simpa using term 1 0⟩

def initial (I : Submodule LineD LineD) (n : ℕ) : Ideal R where
  carrier := {p | ∃ y, lower n y ∧ ev p * partialZ^n + y ∈ I}
  zero_mem' := ⟨0, zero _,by rw [map_zero,zero_mul,zero_add]; exact I.zero_mem⟩
  add_mem' := by
    rintro p q ⟨x,hx,h⟩ ⟨y,hy,k⟩
    refine ⟨_,plus hx hy, ?_⟩
    rw [map_add,add_mul,add_add_add_comm]
    exact I.add_mem h k
  smul_mem' := by
    rintro p q ⟨x,hx,h⟩
    refine ⟨_,left p hx,?_⟩
    rw [smul_eq_mul,map_mul,mul_assoc,← mul_add]
    exact I.smul_mem _ h

variable {I J : Submodule LineD LineD}

lemma initial_mono (h : I ≤ J) {m : ℕ} (k : n ≤ m) : initial I n ≤ initial J m := by
  induction k with
  | refl =>
    rintro p ⟨x,hx,hp⟩
    exact ⟨x,hx,h hp⟩
  | @step m _ ih =>
    apply le_trans ih
    rintro p ⟨x,hx,hp⟩
    obtain ⟨q,hq⟩ := comm p
    refine ⟨_,plus (term q m) (raise hx),?_⟩
    have t := J.smul_mem partialZ hp
    rw [smul_eq_mul,mul_add,← mul_assoc,hq,add_mul,mul_assoc,← pow_succ',add_assoc] at t
    exact t

lemma initial_le (inc : J ≤ I) (h : ∀ n, initial I n ≤ initial J n) : I ≤ J := by
  intro x hx
  obtain ⟨n,hn⟩ := exhaust x
  induction n generalizing x with
  | zero => change x = 0 at hn; rw [hn]; exact J.zero_mem
  | succ n ih =>
    obtain ⟨p,y,hy,rfl⟩ := hn
    obtain ⟨w,hw,hj⟩ := h n (show p ∈ initial I n from ⟨y,hy,hx⟩)
    -- Descent needs the comparison ideal to be contained in the original.
    have hi : ev p * partialZ^n + w ∈ I := inc hj
    have hs := I.sub_mem hx hi
    rw [add_sub_add_left_eq_sub] at hs
    have hh := J.add_mem hj (ih hs (minus hy hw))
    rwa [add_assoc,add_sub_cancel] at hh

end Order
open GeoVolumeTwo.RhAffine.Order

theorem noetherian : Specs.GeoVolumeTwo.RhAffine.noetherian := by
  apply monotone_stabilizes_iff_noetherian.mp
  intro f
  have acc := (monotone_stabilizes_iff_noetherian (R := Order.R) (M := Order.R)).mpr
    (inferInstance : IsNoetherianRing Order.R)
  obtain ⟨N,hN⟩ := acc ⟨fun n => initial (f n) n,
    fun _ _ h => initial_mono (f.monotone h) h⟩
  change ∀ m, N ≤ m → initial (f N) N = initial (f m) m at hN
  have localAcc (n : ℕ) : ∃ j, ∀ k, j ≤ k → initial (f j) n = initial (f k) n :=
    acc ⟨fun i => initial (f i) n, fun _ _ h => initial_mono (f.monotone h) le_rfl⟩
  choose j hj using localAcc
  let B := max N ((Finset.range N).sup j)
  refine ⟨B, fun m hm => le_antisymm (f.monotone hm) (initial_le (f.monotone hm) ?_)⟩
  intro n
  by_cases h : n < N
  · have hb : j n ≤ B := le_trans (Finset.le_sup (f := j) (Finset.mem_range.mpr h))
      (le_max_right _ _)
    rw [← hj n m (hb.trans hm),hj n B hb]
  · have hn := not_lt.mp h
    apply le_trans (initial_mono (f.monotone (le_max_left m n)) (le_max_right m n))
    rw [← hN _ (hn.trans (le_max_right m n))]
    exact initial_mono (f.monotone (le_max_left _ _)) hn

/- Restriction to the punctured line. A polynomial clearing denominators for an entire stable lattice can be differentiated until a nonzero constant remains. -/
namespace Torus
open Polynomial
abbrev A := Algebra.adjoin ℂ ({Z,Z⁻¹} : Set K)
abbrev pol := algebraMap Order.R K

local instance noethA : IsNoetherianRing A := by
  let : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton Z⁻¹).insert Z)
  exact Algebra.FiniteType.isNoetherianRing ℂ A

lemma pol_ne {p : Order.R} (h : p ≠ 0) : pol p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Order.R K)).mpr h

lemma pol_mem (p : Order.R) : pol p ∈ A := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [RatFunc.algebraMap_C]
    exact A.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,RatFunc.algebraMap_X]
    exact A.mul_mem ih (Algebra.subset_adjoin (by simp [Z]))

variable {C : TorusConnection}

lemma leibniz (C : TorusConnection) (p : Order.R) (v : C.V) :
    C.nabla (pol p • v) = pol p • C.nabla v + pol (derivative p) • v := by
  induction p using Polynomial.induction_on generalizing v with
  | C c =>
    rw [derivative_C,map_zero,zero_smul,add_zero,RatFunc.algebraMap_C]
    exact C.constant c v
  | add p q hp hq =>
    rw [map_add,map_add,map_add,add_smul,map_add,hp,hq,add_smul,add_smul,add_add_add_comm]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul,map_mul _ (derivative _),RatFunc.algebraMap_X,mul_smul,ih]
    rw [show (RatFunc.X : K) = Z by rfl,C.coordinate,smul_add,add_smul,mul_smul,mul_smul]
    abel

def genericSpan (U : Submodule A C.V) := Submodule.span K (U : Set C.V)

lemma clear (U : Submodule A C.V) (v : C.V) (h : v ∈ genericSpan (C := C) U) :
    ∃ p : Order.R, p ≠ 0 ∧ pol p • v ∈ U := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,one_ne_zero,by simpa using (show x ∈ U from hx)⟩
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,hx⟩ := hx
    obtain ⟨q,hq,hy⟩ := hy
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    rw [map_mul,smul_add,mul_smul,mul_smul,smul_comm (pol p) (pol q) x]
    exact U.add_mem (U.smul_mem (⟨_,pol_mem q⟩ : A) hx)
      (U.smul_mem (⟨_,pol_mem p⟩ : A) hy)
  | smul a x _ hx =>
    obtain ⟨p,hp,hx⟩ := hx
    induction a using RatFunc.induction_on with
    | f r s hs =>
      refine ⟨p*s,mul_ne_zero hp hs,?_⟩
      change pol (p*s) • ((pol r / pol s) • x) ∈ U
      rw [map_mul,← mul_smul,mul_assoc,mul_div_cancel₀ _ (pol_ne hs),mul_comm,mul_smul]
      exact U.smul_mem (⟨_,pol_mem r⟩ : A) hx

lemma stable_span (U : Submodule A C.V) (hU : ∀ v ∈ U, C.nabla v ∈ U)
    (v : C.V) (hv : v ∈ genericSpan U) : C.nabla v ∈ genericSpan U := by
  obtain ⟨p,hp,h⟩ := clear U v hv
  have hh : C.nabla (pol p • v) ∈ genericSpan U := Submodule.subset_span (hU _ h)
  rw [leibniz] at hh
  have ht := (genericSpan U).sub_mem hh ((genericSpan U).smul_mem (pol (derivative p)) hv)
  rw [add_sub_cancel_right] at ht
  simpa [inv_smul_smul₀ (pol_ne hp)] using (genericSpan U).smul_mem (pol p)⁻¹ ht

lemma uniform (U W : Submodule A C.V) (fg : W.FG) (h : ∀ v ∈ W, v ∈ genericSpan U) :
    ∃ p : Order.R, p ≠ 0 ∧ ∀ v ∈ W, pol p • v ∈ U := by
  classical
  obtain ⟨n,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  have aux (i : Fin n) := clear U (s i) (h _ (by rw [← hs]; exact Submodule.subset_span ⟨i,rfl⟩))
  choose p hp hm using aux
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i),?_⟩
  rw [← hs]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    rw [hq,mul_comm,map_mul,mul_smul]
    exact U.smul_mem (⟨_,pol_mem q⟩ : A) (hm i)
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact U.add_mem ha hb
  | smul a x _ hx => rw [smul_comm]; exact U.smul_mem _ hx

lemma saturated (U W : Submodule A C.V) (fg : W.FG) (h : ∀ v ∈ W, v ∈ genericSpan U)
    (hU : ∀ v ∈ U, C.nabla v ∈ U) (hW : ∀ v ∈ W, C.nabla v ∈ W) : W ≤ U := by
  obtain ⟨p,hp,hv⟩ := uniform U W fg h
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hd : derivative p = 0
    · have hc := eq_C_of_derivative_eq_zero hd
      let a := p.coeff 0
      have ha : a ≠ 0 := by intro he; apply hp; rw [hc,show p.coeff 0 = 0 from he,map_zero]
      intro v h
      have t := hv v h
      rw [hc,RatFunc.algebraMap_C] at t
      have w : RatFunc.C a⁻¹ • (RatFunc.C a • v) ∈ U :=
        U.smul_mem (⟨_,A.algebraMap_mem a⁻¹⟩ : A) t
      rwa [← mul_smul,← map_mul,inv_mul_cancel₀ ha,map_one,one_smul] at w
    · refine ih (derivative p) (natDegree_derivative_lt (derivative_ne_zero.mp hd)) hd ?_
      intro v h
      have hh := hU _ (hv v h)
      rw [leibniz] at hh
      simpa using U.sub_mem hh (hv _ (hW v h))

lemma sets_eq {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}
    (s : Fin n → V) (v : V) :
    v ∈ Submodule.span A (Set.range s) ↔
      ∃ a : Fin n → K, (∀ i, a i ∈ LaurentRing) ∧ v = ∑ i, a i • s i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨fun i => a i,fun i => (a i).property,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun i => ⟨a i,ha i⟩,rfl⟩

lemma sections_fg (C : TorusConnection) :
    ∃ U : Submodule A C.V, U.FG ∧ ∀ v, v ∈ U ↔ v ∈ C.sections := by
  obtain ⟨n,s,_,h⟩ := C.bundle
  exact ⟨_,Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n,s,rfl⟩,
    fun v => (sets_eq s v).trans (h v).symm⟩

lemma lattice (B : GenericConnection) (U : Submodule A B.V) (fg : U.FG)
    (full : Submodule.span K (U : Set B.V) = ⊤) :
    Lattice B LaurentRing (U : Set B.V) := by
  obtain ⟨n,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  refine ⟨n,s,?_,fun v => by change v ∈ U ↔ _; rw [← hs]; exact sets_eq s v⟩
  rw [← top_le_iff,← full]
  apply Submodule.span_le.mpr
  change U ≤ (Submodule.span K (Set.range s)).restrictScalars A
  rw [← hs]
  exact Submodule.span_le.mpr (fun _ h => Submodule.subset_span h)

structure Action (M : ModD) (C : TorusConnection) where
  r : M →+ C.V
  c : ∀ (a : ℂ) m, r (algebraMap ℂ LineD a • m) = algebraMap ℂ K a • r m
  coord : ∀ m, r (z • m) = Z • r m
  d : ∀ m, r (partialZ • m) = C.nabla (r m)
  mem : ∀ m, r m ∈ C.sections
  ker : ∀ m, r m = 0 ↔ ∃ n : ℕ, z ^ n • m = 0

variable (a : Action M C)

def frac (v : C.V) := ∃ n : ℕ, Z^n • v ∈ Set.range a.r

lemma up (v : C.V) {n m : ℕ} (le : n ≤ m) (h : Z^n • v ∈ Set.range a.r) :
    Z^m • v ∈ Set.range a.r := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨z • x,by rw [a.coord,hx,pow_succ',mul_smul]⟩

lemma frac_add {u v : C.V} (hu : frac a u) (hv : frac a v) : frac a (u+v) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨m,hm⟩ := hv
  obtain ⟨x,hx⟩ := up a u (le_max_left n m) hn
  obtain ⟨y,hy⟩ := up a v (le_max_right n m) hm
  exact ⟨max n m,x+y,by rw [map_add,hx,hy,smul_add]⟩

lemma Zne : Z ≠ 0 := RatFunc.X_ne_zero

lemma frac_smul (t : K) (ht : t ∈ A) : ∀ v, frac a v → frac a (t • v) := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rintro v ⟨n,y,hy⟩
    rcases hx with rfl | hx
    · exact ⟨n,z • y, by rw [a.coord,hy,smul_comm]⟩
    · have he : x = Z⁻¹ := hx
      subst x
      exact ⟨n+1,y, by rw [hy,← mul_smul,pow_succ,mul_assoc,mul_inv_cancel₀ Zne,mul_one]⟩
  | algebraMap c =>
    rintro v ⟨n,y,hy⟩
    exact ⟨n,algebraMap ℂ LineD c • y,by rw [a.c,hy,smul_comm]⟩
  | add x y _ _ hx hy => intro v h; rw [add_smul]; exact frac_add a (hx v h) (hy v h)
  | mul x y _ _ hx hy => intro v h; rw [mul_smul]; exact hx _ (hy v h)

def localized : Submodule A C.V where
  carrier := frac a
  zero_mem' := ⟨0,0, by simp⟩
  add_mem' := frac_add a
  smul_mem' := fun t _ h => frac_smul a _ t.property _ h

lemma image_mem (m : M) : a.r m ∈ localized a := ⟨0,m,by simp⟩

lemma frac_mem (v : C.V) (h : v ∈ localized a) : v ∈ C.sections := by
  obtain ⟨U,_,e⟩ := sections_fg C
  obtain ⟨n,m,hm⟩ := h
  have h1 := (e _).mpr (a.mem m)
  rw [hm] at h1
  have h2 : (Z⁻¹)^n • (Z^n • v) ∈ U :=
    U.smul_mem (⟨_,A.pow_mem (Algebra.subset_adjoin (by simp)) n⟩ : A) h1
  rw [inv_pow,inv_smul_smul₀ (pow_ne_zero _ Zne)] at h2
  exact (e _).mp h2

lemma frac_stable (v : C.V) (h : v ∈ localized a) : C.nabla v ∈ localized a := by
  obtain ⟨n,m,hm⟩ := (show frac a v from h)
  have h1 := image_mem a (partialZ • m)
  rw [a.d,hm,show Z^n = pol (X^n) by rw [map_pow,RatFunc.algebraMap_X];rfl,leibniz] at h1
  have h2 := (localized a).smul_mem (⟨_,pol_mem (derivative (X^n))⟩ : A)
    (show v ∈ localized a from ⟨n,m,hm⟩)
  have h3 := (localized a).sub_mem h1 h2
  change pol (X^n) • C.nabla v + _ - pol (derivative (X^n)) • v ∈ localized a at h3
  rw [add_sub_cancel_right,map_pow,RatFunc.algebraMap_X] at h3
  have h4 : (Z⁻¹)^n • (Z^n • C.nabla v) ∈ localized a :=
    (localized a).smul_mem (⟨_,A.pow_mem (Algebra.subset_adjoin (by simp)) n⟩ : A) h3
  rwa [inv_pow,inv_smul_smul₀ (pow_ne_zero _ Zne)] at h4

lemma realize (B : GenericConnection) (U : Submodule A B.V) (fg : U.FG)
    (hs : ∀ v ∈ U, B.nabla v ∈ U)
    (hg : ∀ v ∈ Submodule.span K (U : Set B.V), B.nabla v ∈ Submodule.span K (U : Set B.V))
    (r : M →+ B.V)
    (hc : ∀ (a : ℂ) m, r (algebraMap ℂ LineD a • m) = algebraMap ℂ K a • r m)
    (hz : ∀ m, r (z • m) = Z • r m)
    (hd : ∀ m, r (partialZ • m) = B.nabla (r m))
    (hm : ∀ m, r m ∈ U)
    (hk : ∀ m, r m = 0 ↔ ∃ n : ℕ, z ^ n • m = 0)
    (hf : ∀ v ∈ U, ∃ n : ℕ, Z^n • v ∈ Set.range r) :
    ∃ T : TorusConnection, Restriction M T := by
  let W := Submodule.span K (U : Set B.V)
  let : FiniteDimensional K B.V := B.finite
  let D : GenericConnection := {
    V := ModuleCat.of K W
    finite := inferInstanceAs (FiniteDimensional K W)
    nabla := {
      toFun := fun x => ⟨B.nabla x.val,hg _ x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    constant := fun c v => Subtype.ext (B.constant c v.val)
    coordinate := fun v => Subtype.ext (B.coordinate v.val) }
  let L := U.comap (W.subtype.restrictScalars A)
  have eq : L.map (W.subtype.restrictScalars A) = U :=
    Submodule.map_comap_eq_self (by
      intro x hx
      exact ⟨⟨x,Submodule.subset_span hx⟩,rfl⟩)
  have fgL : L.FG := Submodule.fg_of_fg_map_injective (W.subtype.restrictScalars A)
    Subtype.val_injective (by rw [eq]; exact fg)
  have full : Submodule.span K (L : Set W) = ⊤ := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_span,Submodule.map_subtype_top]
    have e : W.subtype '' (L : Set W) = (U : Set B.V) :=
      congrArg (fun H : Submodule A B.V => (H : Set B.V)) eq
    rw [e]
  let T : TorusConnection := {
    toGenericConnection := D
    sections := (L : Set W)
    bundle := lattice D L fgL full
    stable := fun x hx => hs x.val hx }
  let t : M →+ W := {
    toFun := fun m => ⟨r m,Submodule.subset_span (hm m)⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  refine ⟨T,t,fun c m => Subtype.ext (hc c m),fun m => Subtype.ext (hz m),
    fun m => Subtype.ext (hd m),hm,?_,?_⟩
  · intro m
    exact (show t m = 0 ↔ r m = 0 from ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩).trans (hk m)
  · intro v hv
    obtain ⟨n,m,e⟩ := hf v.val hv
    exact ⟨n,m,Subtype.ext e⟩

lemma descend {X Y T : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]
    (f : X →+ Y) (hf : Function.Surjective f) (g : X →+ T)
    (h : ∀ x, f x = 0 → g x = 0) : ∃ l : Y →+ T, ∀ x, l (f x) = g x := by
  choose s hs using hf
  have he (x : X) : g (s (f x)) = g x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ (by rw [map_sub,hs,sub_self])
  refine ⟨{ toFun := fun y => g (s y)
            map_zero' := h _ (hs 0)
            map_add' := ?_ },he⟩
  intro x y
  simpa only [map_add,hs] using he (s x + s y)

lemma frac_iff (v : C.V) (hv : v ∈ C.sections) :
    v ∈ genericSpan (localized a) ↔ v ∈ localized a := by
  refine ⟨fun h => ?_,fun h => Submodule.subset_span h⟩
  obtain ⟨U,fg,e⟩ := sections_fg C
  let W := U ⊓ (genericSpan (localized a)).restrictScalars A
  have hw : ∀ x ∈ W, C.nabla x ∈ W := fun x hx =>
    ⟨(e _).mpr (C.stable _ ((e _).mp hx.1)),stable_span _ (frac_stable a) _ hx.2⟩
  exact saturated _ W (fg.of_le inf_le_left) (fun _ hx => hx.2)
    (frac_stable a) hw (show v ∈ W from ⟨(e _).mpr hv,h⟩)

def subAction (N : Submodule LineD M) : Action (ModuleCat.of LineD N) C where
  r := a.r.comp N.subtype.toAddMonoidHom
  c := fun c m => a.c c m.val
  coord := fun m => a.coord m.val
  d := fun m => a.d m.val
  mem := fun m => a.mem m.val
  ker := fun m => (a.ker m.val).trans (exists_congr fun _ =>
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)

lemma rpow (m : M) (n : ℕ) : a.r (z^n • m) = Z^n • a.r m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_smul,a.coord,ih,pow_succ',mul_smul]

include a in
lemma quotient (S : ModD) (f : M →ₗ[LineD] S) (hf : Function.Surjective f) :
    ∃ T : TorusConnection, Restriction S T := by
  let b := subAction a (LinearMap.ker f)
  let W := genericSpan (localized b)
  let q := W.mkQ
  have q0 (x : C.V) : q x = 0 ↔ x ∈ W := Submodule.Quotient.mk_eq_zero _
  obtain ⟨d,hd⟩ := descend q.toAddMonoidHom W.mkQ_surjective
    (q.toAddMonoidHom.comp C.nabla) (fun x hx =>
      (q0 _).mpr (stable_span _ (frac_stable b) x ((q0 _).mp hx)))
  change ∀ x, d (q x) = q (C.nabla x) at hd
  let : FiniteDimensional K C.V := C.finite
  let B : GenericConnection := {
    V := ModuleCat.of K (C.V ⧸ W)
    finite := Module.Finite.of_surjective q W.mkQ_surjective
    nabla := d
    constant := by
      intro c v
      obtain ⟨x,rfl⟩ := W.mkQ_surjective v
      change d (_ • q x) = _ • d (q x)
      rw [← map_smul,hd,C.constant,map_smul,hd]
    coordinate := by
      intro v
      obtain ⟨x,rfl⟩ := W.mkQ_surjective v
      change d (Z • q x) = q x + Z • d (q x)
      rw [← map_smul,hd,C.coordinate,map_add,map_smul,hd] }
  obtain ⟨r,hr⟩ := descend f.toAddMonoidHom hf (q.toAddMonoidHom.comp a.r)
    (fun x hx => (q0 _).mpr (Submodule.subset_span (image_mem b ⟨x,hx⟩)))
  change ∀ x, r (f x) = q (a.r x) at hr
  let U := (localized a).map (q.restrictScalars A)
  have fg : (localized a).FG := by
    obtain ⟨L,hL,e⟩ := sections_fg C
    exact hL.of_le (fun x hx => (e x).mpr (frac_mem a x hx))
  refine realize B U (fg.map _) ?_ ?_ r ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    change d (q x) ∈ U
    rw [hd]
    exact ⟨_,frac_stable a x hx,rfl⟩
  · have e : Submodule.span K (U : Set (C.V ⧸ W)) = (genericSpan (localized a)).map q := by
      rw [genericSpan,Submodule.map_span]
      rfl
    change ∀ v ∈ Submodule.span K (U : Set (C.V ⧸ W)), d v ∈ Submodule.span K (U : Set (C.V ⧸ W))
    rw [e]
    rintro _ ⟨x,hx,rfl⟩
    rw [hd]
    exact ⟨_,stable_span _ (frac_stable a) x hx,rfl⟩
  · intro c s
    obtain ⟨x,rfl⟩ := hf s
    rw [← map_smul,hr,a.c,map_smul,hr]
  · intro s
    obtain ⟨x,rfl⟩ := hf s
    rw [← map_smul,hr,a.coord,map_smul,hr]
  · intro s
    obtain ⟨x,rfl⟩ := hf s
    change r (partialZ • f x) = d (r (f x))
    rw [← map_smul,hr,a.d,hr,hd]
  · intro s
    obtain ⟨x,rfl⟩ := hf s
    rw [hr]
    exact ⟨_,image_mem a x,rfl⟩
  · intro s
    obtain ⟨x,rfl⟩ := hf s
    rw [hr,q0,frac_iff b _ (a.mem x)]
    constructor
    · rintro ⟨n,y,hy⟩
      have h : a.r (z^n • x - y.val) = 0 := by
        rw [map_sub,rpow]
        exact sub_eq_zero.mpr hy.symm
      obtain ⟨m,hm⟩ := (a.ker _).mp h
      have hh := congrArg f hm
      rw [map_smul,map_sub,map_smul,show f y.val = 0 from y.property,sub_zero,map_zero] at hh
      exact ⟨m+n,by rw [pow_add,mul_smul,hh]⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,⟨z^n • x,by rw [LinearMap.mem_ker,map_smul,hn]⟩,rpow a x n⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨n,x,hx⟩ := (show frac a v from hv)
    exact ⟨n,f x,by rw [hr,hx,map_smul];rfl⟩

end Torus

theorem subquotients : Specs.GeoVolumeTwo.RhAffine.subquotients := by
  rintro M C ⟨r,hc,hz,hd,hm,hk,_⟩ N S f hf
  let a : Torus.Action M C := ⟨r,hc,hz,hd,hm,hk⟩
  exact Torus.quotient (Torus.subAction a N) S f hf

/- Affine comparison. We first prove full faithfulness, then recover localization from the sheaf coherence conditions and construct the inverse on objects. -/
namespace Comparison
open AlgebraicGeometry CategoryTheory
open Specs.GeoVolumeTwo.DopParts
variable {X : Space} {L T : LeftModule X} {N : ModD}
    {g : Poly 1 →+* Γ(X.left,⊤)} {D : Fin 1 → Op X ⊤}
    {e : M ≃+ Global L} {u : N ≃+ Global T}

lemma global_map (he : Represents g D L M e) (hu : Represents g D T N u)
    (a : ∀ U, Sections L U →+ Sections T U) (ha : DMap L T a) :
    ∃! f : M →ₗ[LineD] N, ∀ m, a ⊤ (e m) = u (f m) := by
  let t := u.symm.toAddMonoidHom.comp ((a ⊤).comp e.toAddMonoidHom)
  have ht (m : M) : u (t m) = a ⊤ (e m) := u.apply_symm_apply _
  have h (P : LineD) : ∀ m : M, t (P • m) = P • t m := by
    obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel 1) P
    induction w using FreeAlgebra.induction with
    | grade0 c =>
      intro m
      apply u.injective
      rw [AlgHom.commutes,ht,he.1,hu.1,ht,← L.functions,ha.2,T.functions]
    | grade1 x =>
      intro m
      apply u.injective
      cases x with
      | inl i =>
        rw [Subsingleton.elim i 0]
        change u (t (z • m)) = u (z • t m)
        rw [ht,he.2.1,hu.2.1,ht,← L.functions,ha.2,T.functions]
      | inr i =>
        rw [Subsingleton.elim i 0]
        change u (t (partialZ • m)) = u (partialZ • t m)
        rw [ht,he.2.2.1,hu.2.2.1,ht,ha.2]
    | add x y hx hy => intro m; rw [map_add,add_smul,map_add,hx,hy,add_smul]
    | mul x y hx hy => intro m; rw [map_mul,mul_smul,hx,hy,mul_smul]
  refine ⟨{ toAddHom := t.toAddHom, map_smul' := h },fun m => (ht m).symm,?_⟩
  intro f hf
  exact LinearMap.ext fun m => u.injective ((hf m).symm.trans (ht m).symm)

lemma principal (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (U : X.left.Opens) :
    ∃ f : R X ⊤, X.left.basicOpen f = U := by
  let : IsPrincipalIdealRing (Poly 1) := IsPrincipalIdealRing.of_surjective
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (AlgEquiv.surjective _)
  let : IsPrincipalIdealRing (R X ⊤) := IsPrincipalIdealRing.of_surjective g hg
  let V : TopologicalSpace.Opens (PrimeSpectrum (R X ⊤)) := h.1.fromSpec ⁻¹ᵁ U
  obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp
    (show IsClosed ((V : Set (PrimeSpectrum (R X ⊤)))ᶜ) from V.isOpen.isClosed_compl)
  obtain ⟨f,hf⟩ := (show (Ideal.span s).IsPrincipal from inferInstance).principal
  change Ideal.span s = Ideal.span {f} at hf
  have he : PrimeSpectrum.basicOpen f = V := by
    apply TopologicalSpace.Opens.ext
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl,← PrimeSpectrum.zeroLocus_span,← hf,
      PrimeSpectrum.zeroLocus_span,← hs,compl_compl]
  refine ⟨f,?_⟩
  rw [← h.1.fromSpec_image_basicOpen,he]
  unfold V
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf,h.1.opensRange_fromSpec,top_inf_eq]

variable {U V : X.left.Opens}

lemma rest_smul (h : V ≤ U) (c : R X U) (v : Sections L U) :
    rest L h (c • v) = rs h c • rest L h v := L.M.map_smul _ _ _

lemma rest_trans (h : V ≤ U) (s : Global L) :
    rest L h (rest L le_top s) = rest L le_top s := by
  unfold rest
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma local_unit (h : IsAffineOpen (⊤ : X.left.Opens)) (f : R X ⊤) :
    IsUnit (rs (show X.left.basicOpen f ≤ ⊤ from le_top) f) := by
  have := h.isLocalization_basicOpen f
  exact IsLocalization.Away.algebraMap_isUnit f (S := R X (X.left.basicOpen f))

lemma global_scalar (hg : Function.Surjective g) (he : Represents g D L M e)
    (hu : Represents g D T N u) (f : M →ₗ[LineD] N)
    (t : Global L →+ Global T) (ht : ∀ m, t (e m) = u (f m))
    (c : R X ⊤) (x : Global L) : t (c • x) = c • t x := by
  obtain ⟨p,rfl⟩ := hg c
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    obtain ⟨m,rfl⟩ := e.surjective x
    rw [← he.1,ht,map_smul,hu.1,ht]
  | add p q hp hq => rw [map_add,add_smul,map_add,hp,hq,add_smul]
  | mul_X p i ih =>
    obtain ⟨m,rfl⟩ := e.surjective x
    rw [Subsingleton.elim i 0,map_mul,mul_smul,ih,← he.2.1,ht,map_smul,hu.2.1,ht,mul_smul]

abbrev actR (L : LeftModule X) (U : X.left.Opens) : Module (R X ⊤) (Sections L U) :=
  Module.compHom _ (rs (show U ≤ ⊤ from le_top))

def localize (L : LeftModule X) (U : X.left.Opens) :
    letI := actR L U
    Global L →ₗ[R X ⊤] Sections L U :=
  letI := actR L U
  { toFun := rest L le_top
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := fun _ _ => rest_smul _ _ _ }

lemma isLocal (h : IsAffineOpen (⊤ : X.left.Opens)) (he : Represents g D L M e)
    (f : R X ⊤) :
    letI := actR L (X.left.basicOpen f)
    IsLocalizedModule.Away f (localize L (X.left.basicOpen f)) := by
  let := actR L (X.left.basicOpen f)
  apply IsLocalizedModule.Away.mk_of_addCommGroup
  · apply (Module.End.isUnit_iff _).mpr
    exact (local_unit h f).smul_bijective
  · intro s
    obtain ⟨n,m,hm⟩ := (he.2.2.2 f).1 s
    exact ⟨n,e m,hm.symm⟩
  · intro v
    obtain ⟨m,rfl⟩ := e.surjective v
    exact ((he.2.2.2 f).2 m).mp

lemma local_maps (h : chart X ⊤ 1 g) (hg : Function.Surjective g)
    (he : Represents g D L M e) (hu : Represents g D T N u)
    (t : Global L →ₗ[R X ⊤] Global T) (U : X.left.Opens) :
    ∃ a : Sections L U →+ Sections T U,
      (∀ x, a (rest L le_top x) = rest T le_top (t x)) ∧
      ∀ (c : R X U) x, a (c • x) = c • a x := by
  obtain ⟨f,rfl⟩ := principal h hg U
  let V := X.left.basicOpen f
  let := actR L V
  let := actR T V
  have := isLocal h.1 he f
  have := isLocal h.1 hu f
  let a := IsLocalizedModule.map (Submonoid.powers f) (localize L V) (localize T V) t
  refine ⟨a.toAddMonoidHom,fun x => IsLocalizedModule.map_apply _ _ _ t x,?_⟩
  intro c x
  have ha (b : R X ⊤) (v : Sections L V) :
      a (rs (show V ≤ ⊤ from le_top) b • v) = rs (show V ≤ ⊤ from le_top) b • a v := a.map_smul b v
  have := h.1.isLocalization_basicOpen f
  obtain ⟨k,b,eq⟩ := IsLocalization.Away.surj f c
  change c * rs (show V ≤ ⊤ from le_top) f ^ k = rs le_top b at eq
  change a (c • x) = c • a x
  apply ((local_unit h.1 f).pow k).smul_left_cancel.mp
  rw [← map_pow,← ha,← mul_smul,← mul_smul,map_pow,mul_comm,eq,ha]

lemma prod_valid {P Q : Op X U} (hp : P ∈ operators X U) (hq : Q ∈ operators X U) :
    P*Q ∈ operators X U := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact ⟨i+j,fNat.mpr (fProd (fNat.mp hi) (fNat.mp hj))⟩

lemma multi (c : R X U) : mult c ∈ operators X U := ⟨0,fNat.mpr (fMult c)⟩

lemma endMul {Y : Type} [AddCommGroup Y] (p q : AddMonoid.End Y) (y : Y) : (p*q) y = p (q y) := rfl

lemma leibniz (L : LeftModule X) {P : Op X U} (hp : tangent P) (c : R X U) (v : Sections L U) :
    L.act P (c • v) = P ⟨U,show U ≤ U from le_rfl⟩ c • v + c • L.act P v := by
  have eq : P * mult c = mult (P ⟨U,show U ≤ U from le_rfl⟩ c) + mult c * P := by
    apply sub_eq_iff_eq_add.mp
    funext W
    apply AddMonoidHom.ext
    intro a
    change P W (rs W.property c * a) - rs W.property c * P W a =
      rs W.property (P ⟨U,show U ≤ U from le_rfl⟩ c) * a
    rw [hp.2,add_sub_cancel_left,mul_comm a]
    exact congrArg (fun y => y*a) ((hp.1 U le_rfl c).2 W.val W.property).symm
  have hv : P ∈ operators X U := ⟨1,fNat.mpr (fDer hp)⟩
  rw [← L.functions c,← endMul,← L.comp _ _ hv (multi _),eq,
    L.add _ _ (multi _) (prod_valid (multi _) hv),AddMonoidHom.add_apply,L.functions,
    L.comp _ _ (multi _) hv,endMul,L.functions]

lemma opAdd {P Q : Op X U} (p : P ∈ operators X U) (q : Q ∈ operators X U) :
    P + Q ∈ operators X U := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  exact ⟨max i j,fNat.mpr (fBin
    (fMono (fNat.mp hi) (Nat.succ_le_succ (le_max_left i j)))
    (fMono (fNat.mp hj) (Nat.succ_le_succ (le_max_right i j)))).2⟩

lemma normal_induction (P : Fin 1 → Op X U) (hn : normal P) (hp : P 0 ∈ operators X U) (motive : Op X U → Prop)
    (hm : ∀ c, motive (mult c)) (hd : motive (P 0))
    (ha : ∀ A B, A ∈ operators X U → B ∈ operators X U → motive A → motive B → motive (A+B))
    (hc : ∀ A B, A ∈ operators X U → B ∈ operators X U → motive A → motive B → motive (A*B))
    (Q : Op X U) (hq : Q ∈ operators X U) : motive Q := by
  let H (A : Op X U) := A ∈ operators X U ∧ motive A
  have mul {A B : Op X U} (a : H A) (b : H B) : H (A*B) :=
    ⟨prod_valid a.1 b.1,hc _ _ a.1 b.1 a.2 b.2⟩
  have add {A B : Op X U} (a : H A) (b : H B) : H (A+B) :=
    ⟨opAdd a.1 b.1,ha _ _ a.1 b.1 a.2 b.2⟩
  have funH (c : R X U) : H (mult c) := ⟨multi _,hm _⟩
  suffices H Q from this.2
  obtain ⟨m,ho⟩ := hq
  obtain ⟨c,⟨_,rfl⟩,_⟩ := (hn m Q).mp ho
  have pw (n : ℕ) : H (P 0 ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero,← map_one (DopGood.mu (X := X) U)]
      exact funH _
    | succ n ih => rw [pow_succ]; exact mul ih ⟨hp,hd⟩
  unfold act Finsupp.sum
  generalize c.support = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,← map_zero (DopGood.mu (X := X) U)]
    exact funH _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply add _ ih
    apply mul (funH _)
    simpa [powerWord] using pw (i 0)

def respects (a : Sections L U →+ Sections T U) (P : Op X U) : Prop :=
  P ∈ operators X U ∧ ∀ v, a (L.act P v) = T.act P (a v)

lemma respects_mul {a : Sections L U →+ Sections T U} {P Q : Op X U}
    (hp : respects a P) (hq : respects a Q) : respects a (P*Q) := by
  refine ⟨prod_valid hp.1 hq.1,fun v => ?_⟩
  rw [L.comp _ _ hp.1 hq.1,T.comp _ _ hp.1 hq.1,endMul,
    endMul,hp.2,hq.2]

lemma respects_add {a : Sections L U →+ Sections T U} {P Q : Op X U}
    (hp : respects a P) (hq : respects a Q) : respects a (P+Q) := by
  refine ⟨opAdd hp.1 hq.1,?_⟩
  · intro v
    rw [L.add _ _ hp.1 hq.1,T.add _ _ hp.1 hq.1,AddMonoidHom.add_apply,
      AddMonoidHom.add_apply,map_add,hp.2,hq.2]

lemma by_normal (a : Sections L U →+ Sections T U) (P : Fin 1 → Op X U)
    (hn : normal P) (ha : ∀ (c : R X U) v, a (c • v) = c • a v)
    (hp : respects a (P 0)) (Q : Op X U) (v : Sections L U) :
    a (L.act Q v) = T.act Q (a v) := by
  by_cases h : Q ∈ operators X U
  · suffices respects a Q from this.2 v
    exact normal_induction P hn hp.1 (respects a)
      (fun c => ⟨multi _,fun x => by rw [L.functions,T.functions,ha]⟩) hp
      (fun _ _ _ _ => respects_add) (fun _ _ _ _ => respects_mul) Q h
  · rw [L.outside _ h,T.outside _ h,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,map_zero]

lemma natural_rest (L : LeftModule X) (k : V ≤ U) {P : Op X U} (hp : P ∈ operators X U) (v : Sections L U) :
    rest L k (L.act P v) = L.act (res k P) (rest L k v) := L.natural k P hp v

lemma sheaf_map (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (hd : partialFrame g D)
    (he : Represents g D L M e) (hu : Represents g D T N u) (f : M →ₗ[LineD] N) :
    ∃! a, DMap L T a ∧ ∀ m, a ⊤ (e m) = u (f m) := by
  let t := u.toAddMonoidHom.comp (f.toAddMonoidHom.comp e.symm.toAddMonoidHom)
  have ht (m : M) : t (e m) = u (f m) := by change u (f (e.symm (e m))) = _; simp
  let l : Global L →ₗ[R X ⊤] Global T :=
    { toAddHom := t.toAddHom, map_smul' := global_scalar hg he hu f t ht }
  choose a ha hs using local_maps h hg he hu l
  have base (m : M) : a ⊤ (e m) = u (f m) := by
    have eq := ha ⊤ (e m)
    have idR (B : LeftModule X) (s : Global B) : rest B (le_refl ⊤) s = s := by
      unfold rest
      change B.M.presheaf.map (𝟙 _) s = s
      rw [B.M.presheaf.map_id]; rfl
    rw [idR,idR] at eq
    exact eq.trans (ht m)
  refine ⟨a,⟨⟨?_,?_⟩,base⟩,?_⟩
  · intro U V k s
    obtain ⟨r,rfl⟩ := principal h hg U
    obtain ⟨n,m,hm⟩ := (he.2.2.2 r).1 s
    let i : X.left.basicOpen r ≤ ⊤ := le_top
    change rest L i (e m) = rs i (r^n) • s at hm
    apply (((local_unit h.1 r).pow n).map (rs k)).smul_left_cancel.mp
    rw [← map_pow,← hs,← rest_smul,← hm,rest_trans,ha,← rest_smul,← hs,← hm,ha,rest_trans]
  · intro U
    have hc : localChart g := fun _ k hw => subChart h k hw
    have hn := normalThm (locSub hc (show U ≤ ⊤ from le_top)) (subPartial hd _)
    apply by_normal (a U) _ hn (hs U)
    have p := hd.1 0
    refine ⟨⟨1,fNat.mpr (fDer (tanRes _ p))⟩,?_⟩
    intro v
    obtain ⟨r,rfl⟩ := principal h hg U
    obtain ⟨n,m,hm⟩ := (he.2.2.2 r).1 v
    let i : X.left.basicOpen r ≤ ⊤ := le_top
    change rest L i (e m) = rs i (r^n) • v at hm
    have valid : D 0 ∈ operators X ⊤ := ⟨1,fNat.mpr (fDer p)⟩
    have eq : a _ (L.act (res i (D 0)) (rest L i (e m))) =
        T.act (res i (D 0)) (a _ (rest L i (e m))) := by
      rw [← natural_rest L i valid,ha,ha,← natural_rest T i valid,← he.2.2.1]
      change rest T i (t (e _)) = rest T i (T.act (D 0) (t (e m)))
      rw [ht,ht,map_smul,hu.2.2.1]
    rw [hm,leibniz L (tanRes i p),map_add,hs,hs,hs,leibniz T (tanRes i p)] at eq
    apply ((local_unit h.1 r).pow n).smul_left_cancel.mp
    rw [← map_pow]
    exact add_left_cancel eq
  · rintro b ⟨hb,hb0⟩
    funext U
    apply AddMonoidHom.ext
    intro s
    obtain ⟨r,rfl⟩ := principal h hg U
    obtain ⟨n,m,hm⟩ := (he.2.2.2 r).1 s
    let i : X.left.basicOpen r ≤ ⊤ := le_top
    change rest L i (e m) = rs i (r^n) • s at hm
    apply ((local_unit h.1 r).pow n).smul_left_cancel.mp
    rw [← map_pow,← hs,← hm,ha,← T.functions,← hb.2,L.functions,← hm,hb.1,hb0]
    exact congrArg (rest T i) (ht m).symm

def Localizes (L : LeftModule X) : Prop :=
  ∀ r : R X ⊤, let U := X.left.basicOpen r
    (∀ s : Sections L U, ∃ n : ℕ, ∃ x : Global L,
       rest L le_top x = rs (show U ≤ ⊤ from le_top) (r^n) • s) ∧
    ∀ x : Global L, rest L (show U ≤ ⊤ from le_top) x = 0 ↔ ∃ n : ℕ, r^n • x = 0

lemma global_action (h : chart X ⊤ 1 g) (hd : partialFrame g D)
    (hl : Localizes L) : ∃ M : ModD, ∃ e, Represents g D L M e := by
  let : Module ℂ (Global L) := Module.compHom _ (g.comp MvPolynomial.C)
  let Xop : Module.End ℂ (Global L) := {
    toFun := fun x => g (MvPolynomial.X 0) • x
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := fun c x => smul_comm (g (MvPolynomial.X 0)) (g (MvPolynomial.C c)) x }
  let DOp : Module.End ℂ (Global L) := {
    toAddHom := (L.act (D 0)).toAddHom
    map_smul' := by
      intro c x
      change L.act (D 0) (g (MvPolynomial.C c) • x) = g (MvPolynomial.C c) • L.act (D 0) x
      rw [leibniz L (hd.1 0),h.2.2]
      let t := D 0 ⟨⊤,show (⊤ : X.left.Opens) ≤ ⊤ from le_rfl⟩
      have h1 : t 1 = 0 := by
        have e1 : t 1 = t 1 + t 1 := by
          simpa [t] using (hd.1 0).2 ⊤ le_rfl 1 1
        exact add_left_cancel ((add_zero _).trans e1)
          |>.symm
      have hc : t (constant X ⊤ c) = 0 := by
        have e1 : t (constant X ⊤ c * 1) = constant X ⊤ c * t 1 :=
          ((hd.1 0).1 ⊤ le_rfl 1).1 c
        rwa [mul_one,h1,mul_zero] at e1
      change t _ • x + _ = _
      rw [hc,zero_smul,zero_add] }
  let w : Words 1 →ₐ[ℂ] Module.End ℂ (Global L) :=
    FreeAlgebra.lift ℂ (Sum.elim (fun _ => Xop) (fun _ => DOp))
  have rel : ∀ a b, WeylRel 1 a b → w a = w b := by
    intro a b r
    cases r with
    | xx i j => rw [Subsingleton.elim i j]
    | dd i j => rw [Subsingleton.elim i j]
    | dx i j =>
      rw [Subsingleton.elim i j,ite_eq_left rfl,map_sub,map_mul,map_mul,map_one]
      simp only [w,Xgen,Dgen,FreeAlgebra.lift_ι_apply,Sum.elim_inr,Sum.elim_inl]
      apply LinearMap.ext
      intro x
      change L.act (D 0) (g (MvPolynomial.X 0) • x) - g (MvPolynomial.X 0) • L.act (D 0) x = x
      rw [leibniz L (hd.1 0),hd.2,ite_eq_left rfl,one_smul,add_sub_cancel_right]
  let ρ : LineD →ₐ[ℂ] Module.End ℂ (Global L) := RingQuot.liftAlgHom ℂ ⟨w,rel⟩
  let : Module LineD (Global L) := Module.compHom _ ρ.toRingHom
  refine ⟨ModuleCat.of LineD (Global L),AddEquiv.refl _,?_,?_,?_,hl⟩
  · intro c m
    change ρ (algebraMap ℂ LineD c) m = _
    rw [AlgHom.commutes]
    rfl
  · intro m
    change ρ z m = _
    rw [z,coord,letter,show ρ = RingQuot.liftAlgHom ℂ ⟨w,rel⟩ from rfl,
      RingQuot.liftAlgHom_mkAlgHom_apply]
    simp only [w,FreeAlgebra.lift_ι_apply,Sum.elim_inl]
    rfl
  · intro m
    change ρ partialZ m = _
    rw [partialZ,deriv,letter,show ρ = RingQuot.liftAlgHom ℂ ⟨w,rel⟩ from rfl,
      RingQuot.liftAlgHom_mkAlgHom_apply]
    simp only [w,FreeAlgebra.lift_ι_apply,Sum.elim_inr]
    rfl

def globalSub (e : M ≃+ Global L) (S : Submodule LineD M)
    (hg : Function.Surjective g) (he : Represents g D L M e) : Submodule (R X ⊤) (Global L) where
  carrier := e '' (S : Set M)
  zero_mem' := ⟨0,S.zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
    exact ⟨_,S.add_mem hm hn,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨m,hm,rfl⟩
    obtain ⟨p,rfl⟩ := hg c
    induction p using MvPolynomial.induction_on generalizing m with
    | C a => exact ⟨_,S.smul_mem _ hm,he.1 a m⟩
    | add p q hp hq =>
      obtain ⟨a,ha,ea⟩ := hp m hm
      obtain ⟨b,hb,eb⟩ := hq m hm
      exact ⟨_,S.add_mem ha hb,by rw [map_add,ea,eb,map_add,add_smul]⟩
    | mul_X p i ih =>
      rw [Subsingleton.elim i 0,map_mul,mul_smul,← he.2.1]
      exact ih _ (S.smul_mem _ hm)

def locSubmodule (A : Submodule (R X ⊤) (Global L)) (U : X.left.Opens) :=
  Submodule.span (R X U) (rest L (show U ≤ ⊤ from le_top) '' (A : Set (Global L)))

lemma loc_stable (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (hd : partialFrame g D)
    (he : Represents g D L M e) (S : Submodule LineD M)
    (P : Op X U) (hp : P ∈ operators X U) :
    ∀ v ∈ locSubmodule (globalSub e S hg he) U,
      L.act P v ∈ locSubmodule (globalSub e S hg he) U := by
  let B := locSubmodule (globalSub e S hg he) U
  have hc : localChart g := fun _ k hw => subChart h k hw
  let i : U ≤ ⊤ := le_top
  have hn := normalThm (locSub hc i) (subPartial hd i)
  have tan := tanRes i (hd.1 0)
  refine normal_induction _ hn ⟨1,fNat.mpr (fDer tan)⟩ (fun Q => ∀ v ∈ B, L.act Q v ∈ B) ?_ ?_ ?_ ?_ P hp
  · intro c v hv
    rw [L.functions]
    exact B.smul_mem _ hv
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨_,⟨m,hm,rfl⟩,rfl⟩ := hv
      rw [← natural_rest _ _ (show D 0 ∈ operators X ⊤ from ⟨1,fNat.mpr (fDer (hd.1 0))⟩),
        ← he.2.2.1]
      exact Submodule.subset_span ⟨_,⟨_,S.smul_mem _ hm,rfl⟩,rfl⟩
    | zero => rw [map_zero]; exact B.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | smul c x hx ih =>
      rw [leibniz L tan]
      exact B.add_mem (B.smul_mem _ hx) (B.smul_mem _ ih)
  · intro A Q ha hq ea eq v hv
    rw [L.add _ _ ha hq,AddMonoidHom.add_apply]
    exact B.add_mem (ea v hv) (eq v hv)
  · intro A Q ha hq ea eq v hv
    rw [L.comp _ _ ha hq,endMul]
    exact ea _ (eq v hv)

open Filter

lemma clear_loc (h : IsAffineOpen (⊤ : X.left.Opens)) (A : Submodule (R X ⊤) (Global L))
    (f : R X ⊤) (v : Sections L (X.left.basicOpen f)) (hv : v ∈ locSubmodule A _) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ A, rest L le_top x = rs (DopGood.incB f) f ^ n • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hx,rfl⟩ := hv
    exact Eventually.of_forall fun n => ⟨_,A.smul_mem (f^n) hx,by rw [rest_smul,map_pow]⟩
  | zero =>
    exact Eventually.of_forall fun n => ⟨0,A.zero_mem,by simp [rest]⟩
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with n hn hm
    obtain ⟨a,ha,ea⟩ := hn
    obtain ⟨b,hb,eb⟩ := hm
    exact ⟨_,A.add_mem ha hb,by unfold rest at *; rw [map_add,ea,eb,smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨k,b,eb⟩ := (DopGood.clearCoeff h f c).exists
    obtain ⟨l,hl⟩ := eventually_atTop.1 hx
    filter_upwards [eventually_ge_atTop (k+l)] with n hn
    obtain ⟨a,ha,ea⟩ := hl (n-k) (by omega)
    refine ⟨_,A.smul_mem b ha,?_⟩
    rw [rest_smul,ea,eb,← mul_smul,← mul_smul,mul_right_comm,← pow_add,
      Nat.add_sub_of_le (by omega : k ≤ n)]

lemma detect_mem (h : chart X ⊤ 1 g) (hg : Function.Surjective g)
    (he : Represents g D L M e) (A : Submodule (R X ⊤) (Global L)) (v : Global L)
    (hl : ∀ x : X.left, ∃ U, x ∈ U ∧ rest L (show U ≤ ⊤ from le_top) v ∈ locSubmodule A U) :
    v ∈ A := by
  let I := A.comap (LinearMap.toSpanSingleton (R X ⊤) (Global L) v)
  suffices I = ⊤ by
    have ht : (1 : R X ⊤) ∈ I := this.symm ▸ Submodule.mem_top
    change (1 : R X ⊤) • v ∈ A at ht
    rwa [one_smul] at ht
  have hi : Ideal.span (I : Set (R X ⊤)) = ⊤ := by
    apply h.1.self_le_iSup_basicOpen_iff.mp
    intro x _
    obtain ⟨U,hx,hu⟩ := hl x
    obtain ⟨r,rfl⟩ := principal h hg U
    obtain ⟨n,y,hy,ey⟩ := (clear_loc h.1 A r _ hu).exists
    obtain ⟨m,hm⟩ := e.surjective (r ^ n • v - y)
    have hz : rest L (DopGood.incB r) (e m) = 0 := by
      rw [hm]
      unfold rest at *
      rw [map_sub,L.M.map_smul,map_pow,ey]; exact sub_self _
    obtain ⟨k,hk⟩ := ((he.2.2.2 r).2 m).mp hz
    rw [hm,smul_sub,sub_eq_zero,← mul_smul,← pow_add] at hk
    have hi : r^(k+n+1) ∈ I := by
      change r^(k+n+1) • v ∈ A
      rw [pow_succ',mul_smul,hk]
      exact A.smul_mem _ (A.smul_mem _ hy)
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨_,hi⟩,by change x ∈ X.left.basicOpen (r^(k+n+1)); rwa [X.left.basicOpen_pow _ (by omega)]⟩
  rwa [Ideal.span_eq] at hi

lemma finite_global (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (hd : partialFrame g D)
    (he : Represents g D L M e) (coh : Coherent L) : Module.Finite LineD M := by
  classical
  have local_gen (x : X.left) :
      ∃ B : X.left.Opens, x ∈ B ∧ ∃ t : Finset M,
        ∀ (S : Submodule LineD M), (∀ m ∈ t, m ∈ S) → ∀ v : Global L, ∀ y ∈ B,
          ∃ U, y ∈ U ∧ rest L (show U ≤ ⊤ from le_top) v ∈
            locSubmodule (globalSub e S hg he) U := by
    obtain ⟨B,_,hx,k,d,b,_,gen⟩ := coh.1 x trivial
    obtain ⟨r,rfl⟩ := principal h hg B
    choose n m hm using fun i => (he.2.2.2 r).1 (b i)
    refine ⟨_,hx,Finset.univ.image m,?_⟩
    intro S hS v y hy
    obtain ⟨W,w,yw,p,hp,ep⟩ := gen _ le_rfl 0 (rest L le_top v) trivial y hy
    refine ⟨W,yw,?_⟩
    have eq : rest L le_top v = ∑ i, L.act (p i) (rest L w (b i)) := by
      rw [← rest_trans w]
      exact sub_eq_zero.mp ep
    rw [eq]
    apply Submodule.sum_mem
    intro i _
    apply loc_stable h hg hd he S (p i) (hp i)
    have hmi : m i ∈ S := hS _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hmem : rest L le_top (e (m i)) ∈ locSubmodule (globalSub e S hg he) W :=
      Submodule.subset_span ⟨_,⟨_,hmi,rfl⟩,rfl⟩
    have hmi' : rest L le_top (e (m i)) = rs (DopGood.incB r) (r^n i) • b i := hm i
    rw [← rest_trans w,hmi',rest_smul,map_pow] at hmem
    obtain ⟨a,ha⟩ := (((local_unit h.1 r).pow (n i)).map (rs w)).exists_left_inv
    have hh := (locSubmodule (globalSub e S hg he) W).smul_mem a hmem
    rwa [← mul_smul,ha,one_smul] at hh
  choose B hb t ht using local_gen
  obtain ⟨s,hs⟩ := h.1.isCompact.elim_finite_subcover (fun x => (B x : Set X.left))
    (fun x => (B x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hb x⟩)
  let F := s.biUnion t
  let S := Submodule.span LineD (F : Set M)
  refine ⟨F,top_unique ?_⟩
  intro m _
  have hm : e m ∈ globalSub e S hg he := by
    apply detect_mem h hg he
    intro y
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hs (show y ∈ (⊤ : X.left.Opens) from trivial))
    exact ht x S (fun a ha => Submodule.subset_span (Finset.mem_biUnion.mpr ⟨x,hx,ha⟩)) _ y hy
  obtain ⟨v,hv,eq⟩ := hm
  exact e.injective eq ▸ hv

open DopGood hiding Represents

lemma radical_cover (h : IsAffineOpen U) (r : R X U) (I : Ideal (R X U))
    (hc : ∀ x ∈ basic r, ∃ f ∈ I, x ∈ basic f) : ∃ n : ℕ, r^n ∈ I := by
  change r ∈ I.radical
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  by_contra hr
  have hx : h.fromSpec p ∈ basic r := by
    change p ∈ h.fromSpec ⁻¹ᵁ X.left.basicOpen r
    rw [h.fromSpec_preimage_basicOpen]
    exact hr
  obtain ⟨f,hf,hx⟩ := hc _ hx
  change p ∈ h.fromSpec ⁻¹ᵁ X.left.basicOpen f at hx
  rw [h.fromSpec_preimage_basicOpen] at hx
  exact hx ((PrimeSpectrum.mem_zeroLocus _ _).mp hp hf)

/- On a chart where relations for s are generated, extend local order-zero relations using the filtered relation calculation. Their coefficients generate an ideal containing a power of r. -/
lemma kill_local (h : chart X ⊤ 1 g) (hd : partialFrame g D) (coh : Coherent L)
    (s : Sections L U) (r : R X U) (hs : rest L (incB r) s = 0)
    (x : X.left) (hx : x ∈ U) :
    ∃ V, ∃ i : V ≤ U, x ∈ V ∧ ∃ n : ℕ, rs i r ^ n • rest L i s = 0 := by
  let v : Fin 1 → Sections L U := fun _ => s
  obtain ⟨Y,k,xy,m,_,b,hb,gen⟩ := coh.2 U le_top 1 0 v (fun _ => trivial) x hx
  obtain ⟨V,hv,xv,vy⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens xy
  let i := vy.trans k
  let I := LinearMap.ker (LinearMap.toSpanSingleton (R X V) (Sections L V) (rest L i s))
  refine ⟨V,i,xv,?_⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (rs i r)^n ∈ I := by
    apply radical_cover hv
    intro y hy
    have hi : basic (rs i r) ≤ basic r := X.left.basicOpen_restrict (homOfLE i) r
    let j := (incB (rs i r)).trans vy
    have rel : Relation (ordinary L) 0 v (j.trans k) 0 (fun _ => 1) := by
      constructor
      · intro l
        change (1 : Op X _) ∈ operators X _
        rw [← map_one (mu _)]
        exact multi _
      · change ∑ _ : Fin 1, L.act (1 : Op X _) (rest L (j.trans k) s) = 0
        have e : rest L (j.trans k) s = 0 := by
          rw [← rest_comp (incB r) hi,hs]; simp [rest]
        simp [e]
    obtain ⟨W,l,yw,c,hc,ec⟩ := gen _ j 0 _ rel y hy
    obtain ⟨f,fw,yf⟩ := hv.exists_basicOpen_le ⟨y,yw⟩ (incB _ (l yw))
    let B := fun q a => res vy (b q a)
    have hB (q) : Rel v i (B q) := relRest (show Rel v k (b q) from hb q) vy
    have hc' (q) : res fw (c q) ∈ operators X (basic f) := by
      obtain ⟨n,hq⟩ := (show c q ∈ operators X W from hc q)
      exact ⟨n,restrictOp _ hq⟩
    have eq (a : Fin 1) : 1 = ∑ q, res fw (c q) * res (incB f) (B q a) := by
      have e := congrArg (restriction fw) (sub_eq_zero.mp
        (show res l (1 : Op X _) - ∑ q, c q * res (l.trans j) (b q a) = 0 from ec a))
      rw [map_sum] at e
      simp only [map_mul] at e
      exact e
    have H : localChart g := fun _ k hw => subChart h k hw
    let d := fun a => res (show V ≤ ⊤ from le_top) (D a)
    have hd' := subPartial hd (show V ≤ ⊤ from le_top)
    have H' := locSub H (show V ≤ ⊤ from le_top)
    have ho (a : Fin 1) : orderLE ((0 : ℤ) - (0 : Fin 1 → ℤ) a) (1 : Op X (basic f)) := by
      rw [← map_one (mu _)]
      exact fMult _
    obtain ⟨t,ht,u,hu⟩ := extendCombo hv (frameThm H' hd') hd' (normalThm H' hd') f
      (normalThm (locSub H' (incB f)) (subPartial hd' _)) hB hc' eq ho
    let z := t 0 ⟨V,show V ≤ V from le_rfl⟩ 1
    have hz : t 0 = mult z := asMult (show F 1 (t 0) from ht.2 0)
    refine ⟨z,?_,?_⟩
    · have e := ht.1.2
      rw [Fin.sum_univ_one,hz,L.functions] at e
      exact e
    · have e := hu 0
      rw [hz] at e
      change 1 = mu _ u * restriction (incB f) (mu V z) at e
      rw [resMu,← map_mul] at e
      have eu : IsUnit (rs (incB f) z) := by
        have e' := congrArg (fun P : Op X (basic f) => topEv _ P 1) e
        change 1 = topEv _ (mult _) 1 at e'
        rw [topMult,mul_one] at e'
        exact isUnit_of_mul_isUnit_right (e' ▸ isUnit_one)
      have e' := X.left.basicOpen_of_isUnit eu
      change X.left.basicOpen (X.left.presheaf.map (homOfLE (incB f)).op z) = _ at e'
      rw [X.left.basicOpen_res] at e'
      exact (inf_eq_left.mp e') yf
  exact ⟨n,hn⟩

lemma affine_all (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (U : X.left.Opens) :
    IsAffineOpen U := by
  obtain ⟨r,rfl⟩ := principal h hg U
  exact h.1.basicOpen r

lemma kill (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (hd : partialFrame g D)
    (coh : Coherent L) (s : Sections L U) (r : R X U) (hs : rest L (incB r) s = 0) :
    ∀ᶠ n : ℕ in atTop, r^n • s = 0 := by
  classical
  choose V i xv k hk using fun x : U => kill_local h hd coh s r hs x x.property
  obtain ⟨t,ht⟩ := (affine_all h hg U).isCompact.elim_finite_subcover
    (fun x => (V x : Set X.left)) (fun x => (V x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,xv ⟨x,hx⟩⟩)
  filter_upwards [eventually_ge_atTop (t.sup k)] with n hn
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_,L.M.isSheaf⟩ (fun x : t => V x) U
    (fun x => homOfLE (i x)) ?_ _ _ ?_
  · intro y hy
    obtain ⟨x,xt,xy⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,xt⟩,xy⟩
  · intro x
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le
      ((Finset.le_sup (f := k) x.property).trans hn)
    change rest L (i x) (r ^ (k x + m) • s) = rest L (i x) 0
    rw [rest_smul,map_pow,add_comm,pow_add,mul_smul,hk,smul_zero]
    simp [rest]

lemma basic_res (i : V ≤ U) (r : R X U) : basic (rs i r) = V ⊓ basic r :=
  X.left.basicOpen_res _ _

lemma kill_on (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (hd : partialFrame g D)
    (coh : Coherent L) (s t : Sections L U) (r : R X U) (i : V ≤ U)
    (hv : basic r ≤ V) (hs : rest L i s = rest L i t) :
    ∀ᶠ n : ℕ in atTop, r^n • s = r^n • t := by
  have e : rest L (incB r) (s-t) = 0 := by
    rw [← rest_comp i hv]
    unfold rest at *
    rw [map_sub,hs,sub_self,map_zero]
  filter_upwards [kill h hg hd coh _ _ e] with n hn
  rwa [smul_sub,sub_eq_zero] at hn

def extendsIdeal (r : R X U) (s : Sections L (basic r)) : Ideal (R X U) where
  carrier := {a | ∃ t : Sections L U, rest L (incB r) t = rs (incB r) a • s}
  zero_mem' := ⟨0,by simp [rest]⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by unfold rest at *; rw [map_add,hx,hy,map_add,add_smul]⟩
  smul_mem' := by
    rintro c a ⟨x,hx⟩
    exact ⟨c • x,by rw [rest_smul,hx,smul_eq_mul,map_mul,mul_smul]⟩

lemma extend_gen (h : chart X ⊤ 1 g) (hg : Function.Surjective g) (hd : partialFrame g D)
    (coh : Coherent L) {m : ℕ} {v : Fin m → Sections L U} {d : Fin m → ℤ}
    (gen : Generates (ordinary L) d v) (r : R X U) (s : Sections L (basic r)) :
    ∀ᶠ n : ℕ in atTop, ∃ t : Sections L U, rest L (incB r) t = rs (incB r) (r^n) • s := by
  let I := extendsIdeal r s
  have hu := affine_all h hg U
  have aux (y : X.left) (hy : y ∈ basic r) : ∃ f ∈ I, y ∈ basic f := by
    obtain ⟨W,w,yw,p,hp,ep⟩ := gen _ (incB r) 0 s trivial y hy
    obtain ⟨f,fw,yf⟩ := hu.exists_basicOpen_le ⟨y,yw⟩ (incB r hy)
    let k := fw.trans w
    have H : localChart g := fun _ j hj => subChart h j hj
    have H' := locSub H (show U ≤ ⊤ from le_top)
    have hd' := subPartial hd (show U ≤ ⊤ from le_top)
    have hn := normalThm (locSub H' (incB f)) (subPartial hd' (incB f))
    have hp' (i) : res fw (p i) ∈ operators X (basic f) := by
      obtain ⟨n,o⟩ := (show p i ∈ operators X W from hp i)
      exact ⟨n,restrictOp fw o⟩
    obtain ⟨n,hn⟩ := (eventually_all.mpr fun i =>
      clearOp hu (frameThm H' hd') f hn (hp' i)).exists
    choose q hq eq using hn
    let t := ∑ i, L.act (q i) (v i)
    have et : rest L (incB f) t = rs (incB f) f ^ n • rest L k s := by
      have ew : rest L w s = ∑ i, L.act (p i) (rest L (w.trans (incB r)) (v i)) :=
        sub_eq_zero.mp ep
      rw [← rest_comp w fw,ew]
      unfold t rest
      rw [map_sum,map_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [L.natural _ _ (hq i),eq,show mu (basic f) (rs (incB f) f ^ n) = mult (rs (incB f) f ^ n) from rfl,L.comp _ _ (multi _) (hp' i),endMul,L.functions,
        L.natural _ _ (hp i)]
      exact congrArg (fun x => rs (incB f) f ^ n • L.act (res fw (p i)) x)
        (rest_comp _ fw (v i)).symm
    have he : rest L k (rest L (incB r) t) =
        rest L k (rs (incB r) (f^n) • s) := by
      rw [rest_comp,rest_smul,transRs,map_pow]
      exact et
    obtain ⟨j,hj⟩ := (kill_on h hg hd coh _ _ (rs (incB r) f) k
      (by rw [basic_res]; exact inf_le_right) he).exists
    refine ⟨f^(j+n+1),?_,by unfold basic; rw [X.left.basicOpen_pow _ (by omega)]; exact yf⟩
    have hmem : f^(j+n) ∈ I := by
      refine ⟨f^j • t,?_⟩
      rw [rest_smul,map_pow,hj,← mul_smul,pow_add,map_mul,map_pow,map_pow]
    rw [pow_succ']
    exact I.mul_mem_left _ hmem
  obtain ⟨n,hn⟩ := radical_cover hu r I aux
  filter_upwards [eventually_ge_atTop n] with j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm,pow_add]
  exact I.mul_mem_left _ hn

lemma localizes_of_coherent (h : chart X ⊤ 1 g) (hg : Function.Surjective g)
    (hd : partialFrame g D) (coh : Coherent L) : Localizes L := by
  classical
  intro r
  constructor
  · intro s
    have aux (x : X.left) : ∃ V : X.left.Opens, x ∈ V ∧
        ∀ᶠ n : ℕ in atTop, ∃ t : Sections L V,
          ∀ (W : X.left.Opens) (k : W ≤ V) (l : W ≤ basic r),
            rest L k t = rs (show W ≤ ⊤ from le_top) (r^n) • rest L l s := by
      obtain ⟨V,i,xv,m,d,b,_,gen⟩ := coh.1 x trivial
      have j : basic (rs i r) ≤ basic r := by rw [basic_res]; exact inf_le_right
      refine ⟨V,xv,?_⟩
      filter_upwards [extend_gen h hg hd coh gen (rs i r) (rest L j s)] with n hn
      obtain ⟨t,ht⟩ := hn
      refine ⟨t,?_⟩
      intro W k l
      have e : W ≤ basic (rs i r) := by rw [basic_res]; exact le_inf k l
      rw [← rest_comp (incB (rs i r)) e,ht,rest_smul,rest_comp,transRs,← map_pow,transRs]
    choose V hx hv using aux
    obtain ⟨F,hF⟩ := h.1.isCompact.elim_finite_subcover (fun x => (V x : Set X.left))
      (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
    let B : F → X.left.Opens := fun x => V x
    have hb : (⊤ : X.left.Opens) ≤ ⨆ x, B x := by
      intro y hy
      obtain ⟨x,xt,yx⟩ := Set.mem_iUnion₂.mp (hF hy)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,xt⟩,yx⟩
    obtain ⟨n,hn⟩ := (eventually_all.mpr fun x : F => hv x).exists
    choose t ht using hn
    have agree (x y : F) :
        ∀ᶠ k : ℕ in atTop, rs (show B x ⊓ B y ≤ ⊤ from le_top) r ^ k •
          rest L (inf_le_left (a := B x) (b := B y)) (t x) =
          rs (show B x ⊓ B y ≤ ⊤ from le_top) r ^ k • rest L (inf_le_right (a := B x) (b := B y)) (t y) := by
      apply kill_on h hg hd coh _ _ _ (incB _) le_rfl
      have w : basic (rs (show B x ⊓ B y ≤ ⊤ from le_top) r) ≤ basic r := by
        rw [basic_res]; exact inf_le_right
      rw [rest_comp,rest_comp,ht x _ _ w,ht y _ _ w]
    obtain ⟨k,hk⟩ := (eventually_all.mpr fun x => eventually_all.mpr (agree x)).exists
    let a (x : F) := rs (show B x ≤ ⊤ from le_top) r ^ k • t x
    have compat : TopCat.Presheaf.IsCompatible L.M.presheaf B a := by
      intro x y
      change rest L (inf_le_left (a := B x) (b := B y)) (a x) = rest L inf_le_right (a y)
      unfold a
      rw [rest_smul,rest_smul,map_pow,map_pow,transRs,transRs]
      exact hk x y
    obtain ⟨v,ev,_⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_,L.M.isSheaf⟩ B ⊤
      (fun x => homOfLE le_top) hb a compat
    refine ⟨k+n,v,?_⟩
    let J := fun x => B x ⊓ basic r
    have hj : basic r ≤ ⨆ x, J x := by
      intro y hy
      obtain ⟨x,hx⟩ := TopologicalSpace.Opens.mem_iSup.mp (hb (show y ∈ (⊤ : X.left.Opens) from trivial))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx,hy⟩
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_,L.M.isSheaf⟩ J (basic r)
      (fun x => homOfLE inf_le_right) hj _ _ ?_
    intro x
    have e : rest L le_top v = a x := ev x
    change rest L (show J x ≤ basic r from inf_le_right) (rest L le_top v) =
      rest L inf_le_right (rs (incB r) (r^(k+n)) • s)
    rw [rest_comp,← rest_comp (show B x ≤ ⊤ from le_top) (show J x ≤ B x from inf_le_left),e]
    unfold a
    rw [rest_smul,map_pow,transRs,ht x _ _ inf_le_right,rest_smul,transRs,pow_add,
      map_mul,map_pow,map_pow,mul_smul]
  · intro v
    constructor
    · intro e
      exact (kill h hg hd coh v r e).exists
    · rintro ⟨n,hn⟩
      apply ((local_unit h.1 r).pow n).smul_left_cancel.mp
      rw [smul_zero,← map_pow,← rest_smul,hn]
      simp [rest]

lemma from_coherent (h : chart X ⊤ 1 g) (hg : Function.Surjective g)
    (hd : partialFrame g D) (coh : Coherent L) :
    ∃ M : ModD, Module.Finite LineD M ∧ ∃ e, Represents g D L M e := by
  obtain ⟨M,e,he⟩ := global_action h hd (localizes_of_coherent h hg hd coh)
  exact ⟨M,finite_global h hg hd he coh,e,he⟩

/- The global operator ring in a coordinate chart. Faithfulness is checked on polynomials and generation follows by normal ordering. -/
structure Model (g : Poly 1 →+* Γ(X.left,⊤)) (D : Fin 1 → Op X ⊤) where
  h : chart X ⊤ 1 g
  hg : Function.Bijective g
  hd : partialFrame g D
  W : LineD →+* Op X ⊤
  inj : Function.Injective W
  valid : ∀ p, W p ∈ operators X ⊤
  onto : ∀ P ∈ operators X ⊤, ∃ p, W p = P
  const : ∀ a, W (algebraMap ℂ LineD a) = mult (g (MvPolynomial.C a))
  coord : W z = mult (g (MvPolynomial.X 0))
  diff : W partialZ = D 0

lemma model (h : chart X ⊤ 1 g) (hg : Function.Bijective g) (hd : partialFrame g D) :
    Nonempty (Model g D) := by
  obtain ⟨ρ,inj,hx,hd',_⟩ := (DOP01.weyl 1).2
  let F (p : LineD) (P : Op X ⊤) := P ∈ operators X ⊤ ∧
    ∀ a, topEv _ P (g a) = g (ρ p a)
  have plus {p q P Q} (hp : F p P) (hq : F q Q) : F (p+q) (P+Q) := by
    refine ⟨opAdd hp.1 hq.1,fun a => ?_⟩
    rw [map_add,AddMonoidHom.add_apply,hp.2,hq.2,map_add,LinearMap.add_apply,map_add]
  have times {p q P Q} (hp : F p P) (hq : F q Q) : F (p*q) (P*Q) := by
    refine ⟨prod_valid hp.1 hq.1,fun a => ?_⟩
    rw [map_mul,endMul,hq.2,hp.2,map_mul,Module.End.mul_apply]
  have fc (a : ℂ) : F (algebraMap ℂ LineD a) (mu ⊤ (g (MvPolynomial.C a))) := by
    refine ⟨multi _,fun b => ?_⟩
    rw [AlgHom.commutes]
    change topEv _ (mult _) _ = g (a • b)
    rw [topMult,← MvPolynomial.C_mul',map_mul]
  have fx : F z (mu ⊤ (g (MvPolynomial.X 0))) := by
    refine ⟨multi _,fun a => ?_⟩
    rw [z,hx]
    change topEv _ (mult _) _ = g (MvPolynomial.X 0 * a)
    rw [topMult,map_mul]
  have fd : F partialZ (D 0) := by
    refine ⟨⟨1,fNat.mpr (fDer (hd.1 0))⟩,fun a => ?_⟩
    rw [partialZ,hd']
    let t := topEv _ (D 0)
    change t (g a) = g (MvPolynomial.pderiv 0 a)
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.pderiv_C,map_zero,h.2.2]
      have h1 : t 1 = 0 := by
        have e1 : t 1 = t 1 + t 1 := by
          simpa [t,topEv] using (hd.1 0).2 ⊤ le_rfl 1 1
        exact (add_left_cancel ((add_zero _).trans e1)).symm
      have e : t (constant X ⊤ c * 1) = constant X ⊤ c * t 1 :=
        ((hd.1 0).1 ⊤ le_rfl 1).1 c
      rwa [mul_one,h1,mul_zero] at e
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | mul_X p i ih =>
      rw [Subsingleton.elim i 0,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
        MvPolynomial.pderiv_X_self,mul_one,map_add,map_mul g]
      have e : t (g p * g (MvPolynomial.X 0)) =
          g p * t (g (MvPolynomial.X 0)) + g (MvPolynomial.X 0) * t (g p) :=
        (hd.1 0).2 ⊤ le_rfl _ _
      have e0 : t (g (MvPolynomial.X 0)) = 1 := (hd.2 0 0).trans (ite_eq_left rfl)
      rw [e,e0,mul_one,ih]
  have ex (p : LineD) : ∃ P, F p P := by
    obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel 1) p
    induction w using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact ⟨_,fc c⟩
    | grade1 a =>
      cases a with
      | inl i => rw [Subsingleton.elim i 0]; exact ⟨_,fx⟩
      | inr i => rw [Subsingleton.elim i 0]; exact ⟨_,fd⟩
    | add a b ha hb => rw [map_add]; exact ⟨_,plus ha.choose_spec hb.choose_spec⟩
    | mul a b ha hb => rw [map_mul]; exact ⟨_,times ha.choose_spec hb.choose_spec⟩
  choose w hw using ex
  have H : localChart g := fun _ k hv => subChart h k hv
  have uniq {p P} (e : F p P) : w p = P := by
    obtain ⟨m,hm⟩ := (hw p).1
    obtain ⟨n,hn⟩ := e.1
    apply detect H (fMono (fNat.mp hm) (Nat.succ_le_succ (le_max_left m n)))
      (fMono (fNat.mp hn) (Nat.succ_le_succ (le_max_right m n)))
    intro a
    let := DOP01.alg X ⊤
    have l : topLin hm.1 = topLin hn.1 := by
      apply LinearMap.ext
      intro b
      obtain ⟨c,rfl⟩ := hg.2 b
      exact ((hw p).2 _).trans (e.2 _).symm
    unfold probe
    rw [l]
  let W : LineD →+* Op X ⊤ := {
    toFun := w
    map_add' := fun p q => uniq (plus (hw p) (hw q))
    map_mul' := fun p q => uniq (times (hw p) (hw q))
    map_zero' := by simpa using uniq (fc 0)
    map_one' := by simpa using uniq (fc 1) }
  refine ⟨h,hg,hd,W,?_,fun p => (hw p).1,?_,fun c => uniq (fc c),uniq fx,uniq fd⟩
  · intro p q hp
    apply inj
    apply LinearMap.ext
    intro a
    apply hg.1
    change w p = w q at hp
    rw [← (hw p).2,hp,(hw q).2]
  · intro P hp
    refine normal_induction D (normalThm H hd) fd.1 (fun Q => ∃ p, w p = Q)
      ?_ ⟨_,uniq fd⟩ ?_ ?_ P hp
    · intro c
      obtain ⟨a,rfl⟩ := hg.2 c
      change ∃ p, W p = mu _ (g a)
      induction a using MvPolynomial.induction_on with
      | C c => exact ⟨_,uniq (fc c)⟩
      | add a b ha hb =>
        obtain ⟨p,hp⟩ := ha
        obtain ⟨q,hq⟩ := hb
        exact ⟨p+q,by rw [map_add,hp,hq,map_add,map_add]⟩
      | mul_X p i ih =>
        obtain ⟨a,ha⟩ := ih
        exact ⟨a*z,by rw [Subsingleton.elim i 0,map_mul,ha,show W z = _ from uniq fx,map_mul,map_mul]⟩
    · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨_,uniq (plus (hw a) (hw b))⟩
    · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨_,uniq (times (hw a) (hw b))⟩

namespace Model
variable (H : Model g D)

def coeff : R X ⊤ →+* LineD where
  toFun a := (H.onto (mult a) (multi a)).choose
  map_zero' := H.inj (by
    rw [map_zero,(H.onto _ (multi _)).choose_spec]
    exact (mu ⊤).map_zero)
  map_one' := H.inj (by
    rw [map_one,(H.onto _ (multi _)).choose_spec]
    exact (mu ⊤).map_one)
  map_add' a b := H.inj (by
    rw [map_add,(H.onto _ (multi _)).choose_spec,(H.onto _ (multi _)).choose_spec,(H.onto _ (multi _)).choose_spec]
    exact (mu ⊤).map_add a b)
  map_mul' a b := H.inj (by
    rw [map_mul,(H.onto _ (multi _)).choose_spec,(H.onto _ (multi _)).choose_spec,(H.onto _ (multi _)).choose_spec]
    exact (mu ⊤).map_mul a b)

lemma coeff_eq (a : R X ⊤) : H.W (H.coeff a) = mu ⊤ a := (H.onto _ (multi _)).choose_spec

def atOp (U : X.left.Opens) := (restriction (show U ≤ ⊤ from le_top)).comp H.W

lemma at_coeff (a : R X ⊤) : H.atOp U (H.coeff a) =
    mu U (rs (show U ≤ ⊤ from le_top) a) := by
  rw [atOp,RingHom.comp_apply,coeff_eq,resMu]

lemma at_valid (U : X.left.Opens) (p : LineD) : H.atOp U p ∈ operators X U := by
  obtain ⟨i,hi⟩ := H.valid p
  exact ⟨i,restrictOp le_top hi⟩

lemma at_restrict (k : V ≤ U) (p : LineD) :
    restriction k (H.atOp U p) = H.atOp V p := rfl

include H in
lemma localChart' : localChart g := fun _ k hv => subChart H.h k hv

lemma clear_op (r : R X ⊤) (P : Op X (basic r)) (hp : P ∈ operators X (basic r)) :
    ∀ᶠ n : ℕ in atTop, ∃ p, H.atOp (basic r) p = mu _ (rs (incB r) r ^ n) * P := by
  have hn := normalThm (locSub H.localChart' (incB r)) (subPartial H.hd (incB r))
  filter_upwards [clearOp H.h.1 (frameThm H.localChart' H.hd) r hn hp] with n hn
  obtain ⟨Q,hQ,e⟩ := hn
  obtain ⟨p,rfl⟩ := H.onto Q hQ
  exact ⟨p,e⟩

lemma kill_op (r : R X ⊤) (p : LineD) (hp : H.atOp (basic r) p = 0) :
    ∃ n : ℕ, H.coeff (r^n) * p = 0 := by
  have ho : orderLE (-1) (res (incB r) (H.W p)) := by
    change orderLE _ (H.atOp _ p)
    rw [hp]; exact zeroOp
  obtain ⟨n,hn⟩ := (lowerOrder H.h.1 (frameThm H.localChart' H.hd) H.hd
    (normalThm H.localChart' H.hd) r (H.valid p) ho).exists
  refine ⟨n,H.inj ?_⟩
  rw [map_mul,coeff_eq,map_zero]
  exact f0 hn
end Model

abbrev glob (U : X.left.Opens) := rs (show U ≤ ⊤ from le_top)

/- The underlying associated sheaf, with its global sections and the two tests for localization. -/
structure Family (H : Model g D) (M : ModD) where
  B : X.left.Modules
  r : ∀ U, M →+ ↥Γ(B,U)
  compat : ∀ U V (i : V ≤ U) (m : M), B.presheaf.map (homOfLE i).op (r U m) = r V m
  linear : ∀ U c (m : M), r U (H.coeff c • m) = glob U c • r U m
  bij : Function.Bijective (r ⊤)
  clear : ∀ (f : R X ⊤) (s : Γ(B,basic f)), ∃ n : ℕ, ∃ m,
    r (basic f) m = glob (basic f) (f^n) • s
  kill : ∀ (f : R X ⊤) m, r (basic f) m = 0 → ∃ n : ℕ, H.coeff (f^n) • m = 0

lemma family (H : Model g D) (M : ModD) : Nonempty (Family H M) := by
  let : Module (R X ⊤) M := Module.compHom _ H.coeff
  let A := Γ(X.left,⊤)
  let N : ModuleCat A := ModuleCat.of (R X ⊤) M
  let j := H.h.1.fromSpec
  let B := (Scheme.Modules.pushforward j).obj (tilde N)
  let r (U : X.left.Opens) : M →+ ↥Γ(B,U) := (tilde.toOpen N (j ⁻¹ᵁ U)).hom.toAddMonoidHom
  have lin (U : X.left.Opens) (c : R X ⊤) (m : M) :
      r U (H.coeff c • m) = glob U c • r U m := by
    change (tilde.toOpen N (j ⁻¹ᵁ U)).hom (c • m) =
      (j.app U (glob U c)) • (show Γ(tilde N,j ⁻¹ᵁ U) from r U m)
    rw [map_smul]
    have eq : j.app U (glob U c) = (Spec A).presheaf.map (j ⁻¹ᵁ U).leTop.op
        ((Scheme.ΓSpecIso A).inv c) := by
      change j.app U (X.left.presheaf.map (homOfLE le_top).op c) = _
      rw [← CommRingCat.comp_apply,j.naturality,H.h.1.fromSpec_app_self,Category.assoc,
        ← Functor.map_comp]
      rfl
    rw [eq]; rfl
  refine ⟨B,r,fun U V i m => rfl,lin,?_,?_,?_⟩
  · change Function.Bijective (tilde.toOpen N (j ⁻¹ᵁ ⊤)).hom
    rw [show j ⁻¹ᵁ ⊤ = ⊤ from H.h.1.fromSpec_preimage_self]
    exact (asIso (tilde.toOpen N ⊤)).toLinearEquiv.bijective
  · intro f s
    have aux (U : (Spec A).Opens) (hu : U = PrimeSpectrum.basicOpen f)
        (v : Γ(tilde N,U)) : ∃ n : ℕ, ∃ m : M, (tilde.toOpen N U).hom m = f^n • v := by
      subst U
      obtain ⟨n,m,hm⟩ := IsLocalizedModule.Away.surj (tilde.toOpen N (PrimeSpectrum.basicOpen f)).hom f v
      exact ⟨n,m,hm.symm⟩
    obtain ⟨n,m,hm⟩ := aux _ (H.h.1.fromSpec_preimage_basicOpen f) s
    refine ⟨n,m,?_⟩
    have e : j.app (basic f) (glob (basic f) (f^n)) =
        (Spec A).presheaf.map (j ⁻¹ᵁ basic f).leTop.op ((Scheme.ΓSpecIso A).inv (f^n)) := by
      change j.app _ (X.left.presheaf.map (homOfLE le_top).op _) = _
      rw [← CommRingCat.comp_apply,j.naturality,H.h.1.fromSpec_app_self,Category.assoc,
        ← Functor.map_comp]
      rfl
    change (tilde.toOpen N (j ⁻¹ᵁ basic f)).hom m = j.app (basic f) (glob _ (f^n)) •
      (show Γ(tilde N,j ⁻¹ᵁ basic f) from s)
    rw [e]; exact hm
  · intro f m hm
    change (tilde.toOpen N (j ⁻¹ᵁ basic f)).hom m = 0 at hm
    rw [show j ⁻¹ᵁ basic f = PrimeSpectrum.basicOpen f from H.h.1.fromSpec_preimage_basicOpen _] at hm
    rw [← map_zero (tilde.toOpen N _).hom] at hm
    obtain ⟨n,hn⟩ := IsLocalizedModule.Away.exists_of_eq f hm
    rw [smul_zero] at hn
    exact ⟨n,hn⟩

namespace Family
variable {H : Model g D} (A : Family H M)
abbrev Sec (U : X.left.Opens) := ↥Γ(A.B,U)
abbrev down (i : V ≤ U) (s : A.Sec U) : A.Sec V := A.B.presheaf.map (homOfLE i).op s

lemma clear_section (s : A.Sec U) :
    ∃ (a : R X ⊤) (m : M), IsUnit (glob U a) ∧ glob U a • s = A.r U m := by
  obtain ⟨f,rfl⟩ := principal H.h H.hg.2 U
  obtain ⟨n,m,hm⟩ := A.clear f s
  exact ⟨f^n,m,by rw [map_pow]; exact (local_unit H.h.1 f).pow n,hm.symm⟩

lemma kill_section (m : M) (h : A.r U m = 0) :
    ∃ a : R X ⊤, IsUnit (glob U a) ∧ H.coeff a • m = 0 := by
  obtain ⟨f,rfl⟩ := principal H.h H.hg.2 U
  obtain ⟨n,hn⟩ := A.kill f m h
  exact ⟨f^n,by rw [map_pow]; exact (local_unit H.h.1 f).pow n,hn⟩

lemma clear_operator (H : Model g D) (P : Op X U) (hp : P ∈ operators X U) :
    ∃ (a : R X ⊤) (p : LineD), IsUnit (glob U a) ∧
      mu U (glob U a) * P = H.atOp U p := by
  obtain ⟨f,rfl⟩ := principal H.h H.hg.2 U
  obtain ⟨n,p,he⟩ := (H.clear_op f P hp).exists
  refine ⟨f^n,p,by rw [map_pow]; exact (local_unit H.h.1 f).pow n,?_⟩
  rw [map_pow]
  exact he.symm

lemma eval_eq {p q : LineD} (h : H.atOp U p = H.atOp U q) (m : M) :
    A.r U (p • m) = A.r U (q • m) := by
  obtain ⟨f,rfl⟩ := principal H.h H.hg.2 U
  obtain ⟨n,hn⟩ := H.kill_op f (p-q) (by rw [map_sub,h,sub_self])
  apply ((local_unit H.h.1 f).pow n).smul_left_cancel.mp
  change glob (basic f) f ^ n • _ = glob (basic f) f ^ n • _
  rw [← map_pow,← A.linear,← A.linear,← mul_smul,← mul_smul]
  rw [mul_sub,sub_eq_zero] at hn
  rw [hn]

lemma mu_comm (a b : R X U) : mu U a * mu U b = mu U b * mu U a := by
  rw [← map_mul,mul_comm,map_mul]

/- To evaluate a local operator on a global vector, clear its coefficients on the left. The characterization holds for every choice of denominator. -/
lemma eval_exists (P : Op X U) (hp : P ∈ operators X U) (m : M) :
    ∃ v : A.Sec U, ∀ a p, IsUnit (glob U a) →
    mu U (glob U a) * P = H.atOp U p → glob U a • v = A.r U (p • m) := by
  obtain ⟨b,q,hb,hq⟩ := clear_operator H P hp
  obtain ⟨v,hv⟩ := hb.smul_bijective.2 (A.r U (q • m))
  change glob U b • v = _ at hv
  refine ⟨v,?_⟩
  intro a p _ ep
  apply hb.smul_left_cancel.mp
  rw [smul_comm,hv,← A.linear,← A.linear,← mul_smul,← mul_smul]
  apply A.eval_eq
  rw [map_mul,map_mul,H.at_coeff,H.at_coeff,← ep,← hq,← mul_assoc,mu_comm,mul_assoc]

open scoped Classical in
def eval (P : Op X U) (m : M) : A.Sec U :=
  if hp : P ∈ operators X U then (A.eval_exists P hp m).choose else 0

variable {P Q : Op X U}

lemma eval_clear (hp : P ∈ operators X U) {a : R X ⊤} {p : LineD}
    (ha : IsUnit (glob U a)) (e : mu U (glob U a) * P = H.atOp U p) (m : M) :
    glob U a • A.eval P m = A.r U (p • m) := by
  rw [eval,dite_eq_left hp]
  exact (A.eval_exists P hp m).choose_spec _ _ ha e

lemma eval_global (U : X.left.Opens) (p : LineD) (m : M) :
    A.eval (H.atOp U p) m = A.r U (p • m) := by
  simpa only [map_one,one_smul] using A.eval_clear (H.at_valid U p) (a := 1) (p := p)
    (by rw [map_one]; exact isUnit_one) (by rw [map_one,map_one,one_mul]) m

lemma eval_prod (hp : P ∈ operators X U) (q : LineD) (m : M) :
    A.eval (P * H.atOp U q) m = A.eval P (q • m) := by
  obtain ⟨a,p,ha,he⟩ := clear_operator H P hp
  apply ha.smul_left_cancel.mp
  rw [A.eval_clear (opMul hp (H.at_valid _ q)) ha
    (show mu U (glob U a) * (P * H.atOp U q) = H.atOp U (p*q) by
      rw [← mul_assoc,he,map_mul]),A.eval_clear hp ha he,mul_smul]

lemma eval_sum (hp : P ∈ operators X U) (hq : Q ∈ operators X U) (m : M) :
    A.eval (P+Q) m = A.eval P m + A.eval Q m := by
  obtain ⟨a,p,ha,he⟩ := clear_operator H P hp
  obtain ⟨b,q,hb,hf⟩ := clear_operator H Q hq
  have hu : IsUnit (glob U (a*b)) := by rw [map_mul]; exact ha.mul hb
  have hh : mu U (glob U (a*b)) * (P+Q) = H.atOp U (H.coeff b*p + H.coeff a*q) := by
    rw [map_mul,map_mul,mul_add,map_add,map_mul,map_mul,H.at_coeff,H.at_coeff,
      mul_assoc _ _ Q,hf,mu_comm,mul_assoc,he]
  apply hu.smul_left_cancel.mp
  rw [A.eval_clear (opAdd hp hq) hu hh,add_smul,map_add,mul_smul,mul_smul,A.linear,A.linear,
    map_mul,smul_add,mul_smul,mul_smul,smul_comm _ _ (A.eval P m),A.eval_clear hp ha he,
    A.eval_clear hq hb hf]

lemma eval_scale (c : R X U) (hp : P ∈ operators X U) (m : M) :
    A.eval (mu U c * P) m = c • A.eval P m := by
  obtain ⟨a,p,ha,he⟩ := clear_operator H P hp
  obtain ⟨b,d,hb,hf⟩ : ∃ b d, IsUnit (glob U b) ∧ glob U b * c = glob U d := by
    obtain ⟨f,rfl⟩ := principal H.h H.hg.2 U
    obtain ⟨n,d,hd⟩ := (clearCoeff H.h.1 f c).exists
    exact ⟨f^n,d,by rw [map_pow]; exact (local_unit H.h.1 f).pow n,by rw [map_pow]; exact hd.symm⟩
  have hu : IsUnit (glob U (a*b)) := by rw [map_mul]; exact ha.mul hb
  have hh : mu U (glob U (a*b)) * (mu U c * P) = H.atOp U (H.coeff d*p) := by
    rw [map_mul,map_mul,mul_assoc,← mul_assoc (mu U (glob U b)),← map_mul,hf,← mul_assoc,
      mu_comm,mul_assoc,he,map_mul,H.at_coeff]
  apply hu.smul_left_cancel.mp
  rw [A.eval_clear (muValid c hp) hu hh,mul_smul,A.linear,map_mul,mul_smul,
    ← mul_smul (glob U b),hf,smul_comm,A.eval_clear hp ha he]

lemma eval_add (hp : P ∈ operators X U) (m n : M) :
    A.eval P (m+n) = A.eval P m + A.eval P n := by
  obtain ⟨a,p,ha,he⟩ := clear_operator H P hp
  apply ha.smul_left_cancel.mp
  rw [smul_add,A.eval_clear hp ha he,A.eval_clear hp ha he,A.eval_clear hp ha he,smul_add,map_add]

lemma eval_zero (hp : P ∈ operators X U) : A.eval P 0 = 0 := by
  obtain ⟨a,p,ha,he⟩ := clear_operator H P hp
  apply ha.smul_left_cancel.mp
  rw [A.eval_clear hp ha he,smul_zero,smul_zero,map_zero]

lemma eval_kill (hp : P ∈ operators X U) {m : M} (hm : A.r U m = 0) : A.eval P m = 0 := by
  obtain ⟨a,ha,ea⟩ := A.kill_section _ hm
  obtain ⟨n,hn⟩ := hp
  suffices ∀ k : ℕ, ∀ Q : Op X U, F k Q → A.eval Q m = 0 from this _ _ (fNat.mp hn)
  intro k
  induction k with
  | zero =>
    intro Q hq
    rw [f0 hq,← map_zero (H.atOp U),A.eval_global,zero_smul,map_zero]
  | succ k ih =>
    intro Q hq
    have h : Q ∈ operators X U := ⟨k,fNat.mpr hq⟩
    let T := comm Q (mu U (glob U a))
    have ht : F k T := fComm hq le_rfl _
    have tv : T ∈ operators X U := ⟨k,fNat.mpr (fMono ht (Nat.le_succ _))⟩
    have e : Q * H.atOp U (H.coeff a) = T + mu U (glob U a) * Q := by
      rw [H.at_coeff]; exact (sub_add_cancel _ _).symm
    have hh := A.eval_prod h (H.coeff a) m
    rw [e,A.eval_sum tv (muValid _ h),ih _ ht,zero_add,A.eval_scale _ h,ea,A.eval_zero h] at hh
    exact ha.smul_eq_zero.mp hh

lemma eval_congr (hp : P ∈ operators X U) {m n : M} (h : A.r U m = A.r U n) :
    A.eval P m = A.eval P n := by
  have e := A.eval_add hp (m-n) n
  rw [sub_add_cancel,A.eval_kill (m := m-n) hp (by rw [map_sub,h,sub_self]),zero_add] at e
  exact e

lemma prod_mu (hp : P ∈ operators X U) (a : R X U) : P * mu _ a ∈ operators X U :=
  opMul hp (multi _)

lemma eval_denom (hp : P ∈ operators X U) {a : R X ⊤} {m : M}
    (_ha : IsUnit (glob U a)) {v : A.Sec U} (hm : glob U a • v = A.r U m)
    {b : R X ⊤} {n : M} (hn : glob U b • v = A.r U n) (u : R X U)
    (hu : u * glob U b = 1) (i : R X U) (hi : i * glob U a = 1) :
    A.eval (P * mu U i) m = A.eval (P * mu U u) n := by
  have e : A.r U (H.coeff b • m) = A.r U (H.coeff a • n) := by
    rw [A.linear,A.linear,← hm,← hn,smul_comm]
  have eq := A.eval_congr (prod_mu (prod_mu hp i) u) e
  rw [← A.eval_prod (prod_mu (prod_mu hp i) u),← A.eval_prod (prod_mu (prod_mu hp i) u),
    H.at_coeff,H.at_coeff,mul_assoc (P * _),← map_mul,hu,map_one,mul_one] at eq
  rwa [mul_assoc P,mu_comm i,← mul_assoc,mul_assoc (P * _),← map_mul,hi,map_one,mul_one] at eq

/- For a local section represented as i times a global vector, evaluate the composite of the operator with multiplication by i. The fraction comparison proves independence of the presentation. -/
lemma act_exists (hp : P ∈ operators X U) (v : A.Sec U) :
    ∃ y : A.Sec U, ∀ a m, glob U a • v = A.r U m → ∀ i : R X U, i * glob U a = 1 →
      y = A.eval (P * mu U i) m := by
  obtain ⟨a,m,ha,hm⟩ := A.clear_section v
  obtain ⟨i,hi⟩ := ha.exists_left_inv
  exact ⟨_,fun _ _ hn _ hu => A.eval_denom hp ha hm hn _ hu i hi⟩

open scoped Classical in
def applyOp (P : Op X U) (v : A.Sec U) : A.Sec U :=
  if h : P ∈ operators X U then (A.act_exists h v).choose else 0

lemma apply_frac (hp : P ∈ operators X U) {v : A.Sec U} {a : R X ⊤} {m : M}
    (hm : glob U a • v = A.r U m) {i : R X U} (hi : i * glob U a = 1) :
    A.applyOp P v = A.eval (P * mu U i) m := by
  rw [applyOp,dite_eq_left hp]
  exact (A.act_exists hp v).choose_spec _ _ hm _ hi

lemma apply_global (hp : P ∈ operators X U) (m : M) :
    A.applyOp P (A.r U m) = A.eval P m := by
  simpa only [map_one,mul_one] using A.apply_frac hp (a := 1) (m := m) (i := 1)
    (v := A.r U m) (by rw [map_one,one_smul]) (by rw [map_one,mul_one])

lemma apply_add (P : Op X U) (x y : A.Sec U) :
    A.applyOp P (x+y) = A.applyOp P x + A.applyOp P y := by
  by_cases hp : P ∈ operators X U
  · obtain ⟨a,m,ha,hm⟩ := A.clear_section x
    obtain ⟨b,n,hb,hn⟩ := A.clear_section y
    have h1 : glob U (a*b) • x = A.r U (H.coeff b • m) := by
      rw [map_mul,mul_comm,mul_smul,hm,A.linear]
    have h2 : glob U (a*b) • y = A.r U (H.coeff a • n) := by
      rw [map_mul,mul_smul,hn,A.linear]
    obtain ⟨i,hi⟩ := (show IsUnit (glob U (a*b)) by rw [map_mul]; exact ha.mul hb).exists_left_inv
    rw [A.apply_frac hp h1 hi,A.apply_frac hp h2 hi,
      A.apply_frac hp (a := a*b) (m := H.coeff b • m + H.coeff a • n)
        (by rw [smul_add,h1,h2,map_add]) hi,A.eval_add (prod_mu hp i)]
  · simp [applyOp,hp]

def action (P : Op X U) : AddMonoid.End (A.Sec U) where
  toFun := A.applyOp P
  map_zero' := by
    have h := A.apply_add P 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  map_add' := A.apply_add P

lemma apply_comp (hp : P ∈ operators X U) (hq : Q ∈ operators X U) (v : A.Sec U) :
    A.applyOp (P*Q) v = A.applyOp P (A.applyOp Q v) := by
  obtain ⟨a,m,ha,hm⟩ := A.clear_section v
  obtain ⟨i,hi⟩ := ha.exists_left_inv
  rw [A.apply_frac (opMul hp hq) hm hi,A.apply_frac hq hm hi,mul_assoc]
  obtain ⟨b,q,hb,eq⟩ := clear_operator H _ (prod_mu hq i)
  obtain ⟨u,hu⟩ := hb.exists_left_inv
  rw [A.apply_frac hp (A.eval_clear (prod_mu hq i) hb eq m) hu,← A.eval_prod (prod_mu hp u),
    ← eq,mul_assoc,← mul_assoc (mu U u),← map_mul,hu,map_one,one_mul]

lemma apply_mu (c : R X U) (v : A.Sec U) : A.applyOp (mu U c) v = c • v := by
  obtain ⟨a,m,ha,hm⟩ := A.clear_section v
  obtain ⟨i,hi⟩ := ha.exists_left_inv
  have e : A.eval (mu U i) m = i • A.r U m := by
    have hh := A.eval_scale i (H.at_valid U 1) m
    rwa [A.eval_global,map_one,mul_one,one_smul] at hh
  rw [A.apply_frac (show mu U c ∈ operators X U from multi c) hm hi,
    A.eval_scale _ (show mu U i ∈ operators X U from multi i),e,← hm,← mul_smul i,hi,one_smul]

lemma eval_natural (k : V ≤ U) (hp : P ∈ operators X U) (m : M) :
    A.down k (A.eval P m) = A.eval (restriction k P) m := by
  obtain ⟨a,p,ha,he⟩ := clear_operator H P hp
  have hu : IsUnit (glob V a) := by rw [glob,← transRs k le_top]; exact ha.map (rs k)
  have e := congrArg (restriction k) he
  rw [map_mul,resMu,H.at_restrict] at e
  have hv : restriction k P ∈ operators X V := by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,restrictOp k hi⟩
  apply hu.smul_left_cancel.mp
  rw [A.eval_clear hv hu (p := p) (by rw [glob,← transRs k le_top]; exact e)]
  have t := congrArg (A.down k) (A.eval_clear hp ha he m)
  unfold down at t
  rw [A.B.map_smul,A.compat] at t
  change rs k (glob U a) • _ = _ at t
  rw [glob,transRs] at t
  exact t

def sheaf : LeftModule X where
  M := A.B
  act := A.action
  outside := by
    intro U P hp
    apply AddMonoidHom.ext
    intro v
    change A.applyOp P v = 0
    simp [applyOp,hp]
  add := by
    intro U P Q hp hq
    apply AddMonoidHom.ext
    intro v
    obtain ⟨a,m,ha,hm⟩ := A.clear_section v
    obtain ⟨i,hi⟩ := ha.exists_left_inv
    change A.applyOp (P+Q) v = A.applyOp P v + A.applyOp Q v
    rw [A.apply_frac (opAdd hp hq) hm hi,A.apply_frac hp hm hi,A.apply_frac hq hm hi,
      add_mul,A.eval_sum (prod_mu hp i) (prod_mu hq i)]
  comp := fun _ _ hp hq => AddMonoidHom.ext (A.apply_comp hp hq)
  functions := A.apply_mu
  natural := by
    intro U V k P hp s
    obtain ⟨a,m,ha,hm⟩ := A.clear_section s
    obtain ⟨i,hi⟩ := ha.exists_left_inv
    have hv : restriction k P ∈ operators X V := by
      obtain ⟨l,h⟩ := hp
      exact ⟨l,restrictOp k h⟩
    have hh : glob V a • A.down k s = A.r V m := by
      have t := congrArg (A.down k) hm
      unfold down at t
      rw [A.B.map_smul,A.compat] at t
      rw [glob,← transRs k le_top]
      exact t
    have hi' : rs k i * glob V a = 1 := by
      rw [glob,← transRs k le_top,← map_mul,show i * rs (show U ≤ ⊤ from le_top) a = 1 from hi,map_one]
    change A.down k (A.applyOp P s) = A.applyOp (restriction k P) (A.down k s)
    rw [A.apply_frac hp hm hi,A.eval_natural _ (prod_mu hp i),map_mul,resMu,A.apply_frac hv hh hi']

lemma action_r (U : X.left.Opens) (p : LineD) (m : M) :
    A.sheaf.act (H.atOp U p) (A.r U m) = A.r U (p • m) :=
  (A.apply_global (H.at_valid U p) m).trans (A.eval_global U p m)

lemma represents : ∃ e, RH.Affine.Represents g D A.sheaf M e := by
  let e : M ≃+ Global A.sheaf := AddEquiv.ofBijective (A.r ⊤) A.bij
  have eq (a : R X ⊤) (m : M) : e (H.coeff a • m) = a • e m := by
    have t := A.linear ⊤ a m
    rw [glob,rsId] at t
    exact t
  refine ⟨e,?_,?_,?_,?_⟩
  · intro c m
    have ec : H.coeff (g (MvPolynomial.C c)) = algebraMap ℂ LineD c :=
      H.inj (by rw [H.coeff_eq,H.const];rfl)
    rw [← ec,eq]
  · intro m
    have ec : H.coeff (g (MvPolynomial.X 0)) = z :=
      H.inj (by rw [H.coeff_eq,H.coord];rfl)
    rw [← ec,eq]
  · intro m
    have ed : H.atOp ⊤ partialZ = D 0 := by
      rw [Model.atOp,RingHom.comp_apply,H.diff]; rfl
    rw [← ed]
    exact (A.action_r ⊤ partialZ m).symm
  · intro r
    have er (m : M) : rest A.sheaf (incB r) (e m) = A.r (basic r) m := A.compat _ _ _ _
    constructor
    · intro s
      obtain ⟨n,m,hm⟩ := A.clear r s
      exact ⟨n,m,(er m).trans hm⟩
    · intro m
      rw [er]
      constructor
      · intro h
        obtain ⟨n,hn⟩ := A.kill r m h
        exact ⟨n,by rw [← eq,hn,map_zero]⟩
      · rintro ⟨n,hn⟩
        have hz : H.coeff (r^n) • m = 0 := e.injective (by rw [eq,hn,map_zero])
        have hh := A.linear (basic r) (r^n) m
        rw [hz,map_zero,map_pow] at hh
        exact ((local_unit H.h.1 r).pow n).smul_eq_zero.mp hh.symm

variable {n : ℕ}

lemma global_relations (v : Fin n → M) :
    ∃ k : ℕ, ∃ b : Fin k → Fin n → LineD,
      (∀ j, ∑ i, b j i • v i = 0) ∧
      ∀ a : Fin n → LineD, ∑ i, a i • v i = 0 →
        ∃ c : Fin k → LineD, ∀ i, a i = ∑ j, c j * b j i := by
  let t : (Fin n → LineD) →ₗ[LineD] M := {
    toFun := fun a => ∑ i, a i • v i
    map_add' := fun a b => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun c a => by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
      RingHom.id_apply] }
  have : IsNoetherianRing LineD := GeoVolumeTwo.RhAffine.noetherian
  obtain ⟨k,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker t))
  refine ⟨k,b,?_,?_⟩
  · intro j
    suffices b j ∈ LinearMap.ker t from this
    rw [← hb]
    exact Submodule.subset_span ⟨_,rfl⟩
  · intro a ha
    have hh : a ∈ LinearMap.ker t := ha
    rw [← hb,Submodule.mem_span_range_iff_exists_fun] at hh
    obtain ⟨c,rfl⟩ := hh
    exact ⟨c,fun i => by rw [Finset.sum_apply];rfl⟩

lemma clear_tuple (v : Fin n → A.Sec U) :
    ∃ c : R X U, IsUnit c ∧ ∃ w : Fin n → M, ∀ i, c • v i = A.r U (w i) := by
  obtain ⟨f,rfl⟩ := principal H.h H.hg.2 U
  have aux (i : Fin n) : ∀ᶠ j : ℕ in atTop, ∃ m, glob (basic f) (f^j) • v i = A.r (basic f) m := by
    obtain ⟨k,m,hm⟩ := A.clear f (v i)
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨H.coeff (f^l) • m,?_⟩
    rw [add_comm,pow_add,map_mul,mul_smul,A.linear,hm]
  obtain ⟨j,hj⟩ := (eventually_all.mpr aux).exists
  choose w hw using hj
  exact ⟨_,by rw [map_pow]; exact (local_unit H.h.1 f).pow j,w,hw⟩

lemma globalize_relation (w : Fin n → M) (a : Fin n → Op X U)
    (ha : ∀ i, a i ∈ operators X U)
    (he : ∑ i, A.sheaf.act (a i) (A.r U (w i)) = 0) :
    ∃ c : R X U, IsUnit c ∧ ∃ p : Fin n → LineD,
      (∀ i, mu U c * a i = H.atOp U (p i)) ∧ ∑ i, p i • w i = 0 := by
  obtain ⟨r,rfl⟩ := principal H.h H.hg.2 U
  obtain ⟨j,hj⟩ := (eventually_all.mpr fun i => H.clear_op r _ (ha i)).exists
  choose p hp using hj
  let V := basic r
  let t := glob V r ^ j
  have hz : A.r V (∑ i, p i • w i) = 0 := by
    rw [map_sum]
    have eq (i : Fin n) : A.r V (p i • w i) = t • A.sheaf.act (a i) (A.r V (w i)) := by
      rw [← A.action_r,hp,A.sheaf.comp _ _ (show mu _ _ ∈ operators X _ from multi _) (ha i),endMul]
      exact A.sheaf.functions _ _
    simp only [eq,← Finset.smul_sum]
    rw [he,smul_zero]
  obtain ⟨b,hb,eb⟩ := A.kill_section _ hz
  refine ⟨glob V b * t,hb.mul ((local_unit H.h.1 r).pow j),fun i => H.coeff b * p i,?_,?_⟩
  · intro i
    rw [map_mul,mul_assoc,map_mul,H.at_coeff,hp]
  · simp only [mul_smul,← Finset.smul_sum]
    exact eb

lemma generated_global (w : Fin n → M) (hw : Submodule.span LineD (Set.range w) = ⊤) :
    Generates (ordinary A.sheaf) 0 (fun i => A.r ⊤ (w i)) := by
  intro V k t v _ x hx
  obtain ⟨a,m,ha,hm⟩ := A.clear_section (U := V) v
  obtain ⟨b,hb⟩ := ha.exists_left_inv
  obtain ⟨p,hp⟩ := (Submodule.mem_span_range_iff_exists_fun LineD).mp
    (show m ∈ Submodule.span LineD (Set.range w) by rw [hw]; trivial)
  refine ⟨V,le_rfl,hx,fun i => mu V b * H.atOp V (p i),fun i => muValid _ (H.at_valid _ _),?_⟩
  apply sub_eq_zero.mpr
  rw [rest_self]
  have eq (i : Fin n) : A.sheaf.act (mu V b * H.atOp V (p i)) (rest A.sheaf k (A.r ⊤ (w i))) =
      b • A.r V (p i • w i) := by
    rw [A.sheaf.comp _ _ (show mu V b ∈ operators X V from multi _) (H.at_valid _ _),endMul,
      show rest A.sheaf k (A.r ⊤ (w i)) = _ from A.compat _ _ k _,A.action_r]
    exact A.sheaf.functions _ _
  simp only [eq,← Finset.smul_sum]
  change (show A.Sec V from v) = b • ∑ i, A.r V (p i • w i)
  rw [← map_sum,hp,← hm,← mul_smul,hb,one_smul]

lemma finite_kernel (d : Fin n → ℤ) (v : Fin n → Sections A.sheaf U) :
    FiniteKernel (ordinary A.sheaf) d v := by
  obtain ⟨c,hc,w,hw⟩ := A.clear_tuple (U := U) v
  obtain ⟨u,hu⟩ := hc.exists_left_inv
  obtain ⟨m,b,hb,hgen⟩ := global_relations w
  let B (j : Fin m) (i : Fin n) := H.atOp U (b j i) * mu U c
  intro x hx
  refine ⟨U,le_rfl,hx,m,0,B,?_,?_⟩
  · intro j
    refine ⟨fun i => prod_mu (H.at_valid U (b j i)) c,?_⟩
    have ee (i : Fin n) : A.sheaf.act (B j i) (rest A.sheaf (le_refl U) (v i)) =
        A.r U (b j i • w i) := by
      unfold B
      rw [rest_self,A.sheaf.comp _ _ (H.at_valid _ _) (show mu U c ∈ operators X U from multi _),
        endMul,show A.sheaf.act (mu U c) (v i) = _ from (A.sheaf.functions c (v i)).trans (hw i),
        A.action_r]
    change ∑ i, A.sheaf.act (B j i) (rest A.sheaf (le_refl U) (v i)) = 0
    simp only [ee]
    change ∑ i, A.r U (b j i • w i) = 0
    rw [← map_sum,hb,map_zero]
  · intro W k t a ha y hy
    have av (i) : a i ∈ operators X W := ha.1 i
    let q := fun i => a i * mu W (rs k u)
    have eq (i) : A.sheaf.act (q i) (A.r W (w i)) =
        A.sheaf.act (a i) (rest A.sheaf k (v i)) := by
      unfold q
      rw [A.sheaf.comp _ _ (av i) (show mu W (rs k u) ∈ operators X W from multi _),endMul]
      congr 1
      have e : rest A.sheaf k (c • v i) = A.r W (w i) := by
        change A.down k (c • v i) = _
        rw [hw]
        exact A.compat U W k _
      rw [← e,rest_smul]
      change A.sheaf.act (mult _) _ = _
      rw [A.sheaf.functions,← mul_smul,← map_mul,hu,map_one,one_smul]
    have eh : ∑ i, A.sheaf.act (q i) (A.r W (w i)) = 0 := by
      simp only [eq]
      exact ha.2
    obtain ⟨z,hz,p,ep,hp⟩ := A.globalize_relation w q (fun i => prod_mu (av i) _) eh
    obtain ⟨s,hs⟩ := hz.exists_left_inv
    obtain ⟨l,el⟩ := hgen p hp
    refine ⟨W,le_rfl,hy,fun j => mu W s * H.atOp W (l j),
      fun j => muValid _ (H.at_valid _ _),?_⟩
    intro i
    apply sub_eq_zero.mpr
    change a i = ∑ j, mu W s * H.atOp W (l j) * restriction k (B j i)
    have h1 : a i = mu W s * H.atOp W (p i) * mu W (rs k c) := by
      rw [← ep,← mul_assoc,← map_mul,hs,map_one,one_mul]
      unfold q
      rw [mul_assoc,← map_mul,← map_mul,hu,map_one,map_one,mul_one]
    rw [h1,el,map_sum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold B
    rw [map_mul,map_mul,H.at_restrict,resMu]
    simp only [mul_assoc]

lemma coherent (h : Module.Finite LineD M) : Coherent A.sheaf := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := LineD) (M := M)
  exact ⟨fun x hx => ⟨⊤,le_rfl,hx,n,0,_,fun _ => trivial,A.generated_global v hv⟩,
    fun _ _ _ d w _ => A.finite_kernel d w⟩

end Family

/-- The standard line in the upstream analytification interface has the
required global chart, with the usual coordinate and its derivative. -/
lemma standard_chart :
    ∃ g : Poly 1 →+* Γ((Analytification.A 1).left,⊤),
      chart (Analytification.A 1) ⊤ 1 g ∧ Function.Bijective g ∧
      g (MvPolynomial.X 0) = AffineSpace.coord Analytification.base (0 : Fin 1) ∧
      ∃ D, partialFrame (X := Analytification.A 1) g D := by
  let R := CommRingCat.of ℂ
  let X := Analytification.A 1
  let g : Poly 1 →+* Γ(X.left,⊤) := MvPolynomial.eval₂Hom
    ((Scheme.ΓSpecIso R).inv ≫ X.hom.appTop).hom (AffineSpace.coord Analytification.base)
  have hg : Function.Bijective g := by
    let e := AffineSpace.SpecIso (Fin 1) R
    have he : (Scheme.ΓSpecIso (CommRingCat.of (Poly 1))).inv ≫ e.hom.appTop =
        CommRingCat.ofHom g := by
      rw [show e = AffineSpace.SpecIso (Fin 1) R from rfl,AffineSpace.SpecIso_hom_appTop,
        Iso.inv_hom_id_assoc]
      rfl
    have b := ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso (CommRingCat.of (Poly 1))).inv ≫ e.hom.appTop)
    rw [he] at b
    exact b
  have hc : chart X ⊤ 1 g := by
    refine ⟨isAffineOpen_top (AffineSpace (Fin 1) Analytification.base),
      RingHom.Etale.of_bijective hg,?_⟩
    intro c
    unfold g
    rw [MvPolynomial.eval₂Hom_C]
    exact (rsId (X := X) (X.hom.appTop ((Scheme.ΓSpecIso R).inv c))).symm
  have hl : localChart g := fun _ k hv => subChart hc k hv
  exact ⟨g,hc,hg,MvPolynomial.eval₂Hom_X' ((Scheme.ΓSpecIso R).inv ≫ X.hom.appTop).hom
    (AffineSpace.coord Analytification.base (n := Fin 1)) 0,_,fdFrame hl⟩

end Comparison
open Comparison

theorem affine : Specs.GeoVolumeTwo.RhAffine.affine := by
  intro X g h hg D hd
  refine ⟨fun _ hc => from_coherent h hg.2 hd hc,?_,?_⟩
  · intro M hm
    obtain ⟨H⟩ := model h hg hd
    obtain ⟨A⟩ := family H M
    exact ⟨A.sheaf,A.coherent hm,A.represents⟩
  · intro L T M N e u he hu
    exact ⟨sheaf_map h hg.2 hd he hu,global_map he hu⟩

end GeoVolumeTwo.RhAffine
