import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG02
import Mathlib.Algebra.Module.LocalizedModule.Basic

open CategoryTheory DerivedFormalization.Affine
open NonpositiveCDGA
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open Specs.GeoVolumeTwo.DAG02
open Specs.DerivedFormalization.Affine.Tensor (act term regular restrict act_assoc_at signedLeft)
open Specs.GeoVolumeTwo.DgModels (signedTensor coproduct algebraTensor comparisonMap)

universe u v
namespace GeoVolumeTwo.DAG02
noncomputable section
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] [CharZero k] {A B C D : NonpositiveCDGA.{u,v} k}
  {i j n : ℤ} {a b : A.DegreeZero} {p : A ⟶ B}

local notation "T[" X "]" => times (A := X)
local notation "Bd[" X "]" => Boundary (A := X)

theorem t_one (x : A.complex.X i) : T[A] 1 x = x :=
  A.toDGAlgebra.comp_id i x

theorem t_zero (a : A.DegreeZero) : T[A] a (0 : A.complex.X i) = 0 :=
  map_zero ((A.mul i 0 i (add_zero i)).flip a)

theorem t_mul (a b : A.DegreeZero) (x : A.complex.X i) :
    T[A] (a*b) x = T[A] b (T[A] a x) :=
  (act_assoc_at (regular A.toCommDGAlgebra) i 0 0 i 0 i (add_zero i) rfl (add_zero i) x a b).symm

theorem t_map (p : A ⟶ B) (a : A.DegreeZero) (x : A.complex.X i) :
    p.chainMap.f i (T[A] a x) = T[B] (image p a) (p.chainMap.f i x) :=
  p.map_mul i 0 i (add_zero i) x a

theorem d_map (p : A ⟶ B) (x : A.complex.X i) (j : ℤ) :
    B.complex.d i j (p.chainMap.f i x) = p.chainMap.f j (A.complex.d i j x) :=
  CategoryTheory.congr_fun (p.chainMap.comm i j) x

theorem t_d (a : A.DegreeZero) (x : A.complex.X i) (h : i+1=j) :
    A.complex.d i j (T[A] a x) = T[A] a (A.complex.d i j x) := by
  subst j
  have e := A.toDGAlgebra.leibniz (a := ()) (b := ()) (c := ()) i 0 i (add_zero i) x a
  change _ = T[A] a (A.complex.d i (i+1) x) +
    i.negOnePow • A.mul i 1 (i+1) rfl x (A.complex.d 0 1 a) at e
  rw [d_zero_apply, map_zero, smul_zero, add_zero] at e
  exact e

theorem t_inj (ha : IsUnit a) : Function.Injective (fun x : A.complex.X i => T[A] a x) := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ha
  exact Function.LeftInverse.injective (g := fun x : A.complex.X i => T[A] b x)
    (fun x => by dsimp only; rw [← t_mul, hb, t_one])

theorem bd_times (a : A.DegreeZero) {x : A.complex.X i} (h : Bd[A] x) :
    Bd[A] (T[A] a x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨T[A] a y, t_d a y (by omega)⟩

theorem cohomology (h : Graded a p) : Cohomology a p where
  fractions i y hy := by
    obtain ⟨n,x,hx⟩ := h.clear i y
    obtain ⟨m,hm⟩ := h.torsion _ (A.complex.d i (i+1) x) (by
      rw [← d_map, ← hx, t_d _ _ rfl, hy, t_zero])
    refine ⟨n+m,T[A] (a^m) x, (t_d _ _ rfl).trans hm, ?_⟩
    rw [pow_add, t_mul, hx, t_map, map_pow]
  kernel i x _ := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨n,z,hz⟩ := h.clear _ y
      have he : p.chainMap.f i (A.complex.d (i-1) i z - T[A] (a^n) x) = 0 := by
        rw [map_sub, ← d_map, ← hz, t_d _ _ (by omega), hy, t_map, map_pow, sub_self]
      obtain ⟨m,hm⟩ := h.torsion _ _ he
      change (A.mul i 0 i (add_zero i)).flip (a^m) (_ - _) = 0 at hm
      rw [map_sub, sub_eq_zero] at hm
      exact ⟨n+m,T[A] (a^m) z, by rw [t_d _ _ (by omega), pow_add,t_mul]; exact hm⟩
    · rintro ⟨n,z,hz⟩
      obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (h.unit.pow n)
      refine ⟨T[B] b (p.chainMap.f _ z), ?_⟩
      rw [t_d _ _ (by omega),d_map,hz,t_map,map_pow,← t_mul,hb,t_one]

theorem truncation (h : Graded a p) :
    letI := (h0Map p).toRingHom.toAlgebra
    IsLocalization.Away (A.h0Class a) B.H0 := by
  let := (h0Map p).toRingHom.toAlgebra
  apply IsLocalization.Away.mk
  · exact h.unit.map B.h0Class
  · intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n,x,hx⟩ := h.clear 0 z
    refine ⟨n,A.h0Class x,?_⟩
    change B.h0Class z * B.h0Class (image p a) ^ n = B.h0Class (image p x)
    rw [← map_pow, ← map_mul]
    exact congrArg B.h0Class hx
  · intro x y e
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x-y)
    change A.h0Class z = x-y at hz
    have he : B.h0Class (image p z) = 0 := by
      change algebraMap A.H0 B.H0 (A.h0Class z) = 0
      rw [hz,map_sub,e,sub_self]
    obtain ⟨n,hn⟩ := ((cohomology h).kernel 0 z (d_zero_apply A z)).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp he)
    refine ⟨n,?_⟩
    rw [← sub_eq_zero, ← mul_sub, ← hz, mul_comm, ← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn

theorem bd_diff (c : A.DegreeZero) (hc : A.h0Class c = 1)
    (x : A.complex.X i) (hx : A.complex.d i (i+1) x = 0) :
    Bd[A] (T[A] c x - x) := by
  have h : c - 1 ∈ A.boundaryIdeal := Ideal.Quotient.eq_zero_iff_mem.mp
    (show A.h0Class (c-1) = 0 by rw [map_sub,hc,map_one,sub_self])
  obtain ⟨y,hy⟩ := h
  refine ⟨A.mul (-1) i (i-1) (by omega) y x, ?_⟩
  have e := A.toDGAlgebra.leibniz (a := ()) (b := ()) (c := ()) (-1) i (i-1) (by omega) y x
  have aux (j : ℤ) (hj : i-1+1 = j) :
      A.complex.d (i-1) j (A.mul (-1) i (i-1) (by omega) y x) =
      A.mul 0 i j (by omega) (c-1) x := by
    subst j
    change _ = A.mul 0 i (i-1+1) _ (A.complex.d (-1) 0 y) x +
      (-1 : ℤ).negOnePow • A.mul (-1) (i+1) _ _ y (A.complex.d i (i+1) x) at e
    rw [hy,hx,map_zero,smul_zero,add_zero] at e
    exact e
  rw [aux i (by omega),A.toCommDGAlgebra.graded_comm 0 i i (zero_add i)]
  simp only [Int.zero_mul,Int.negOnePow_zero,one_smul,map_sub]
  exact congrArg (T[A] c x - ·) (t_one x)

theorem bd_sub {x y : A.complex.X i} (hx : Bd[A] x) (hy : Bd[A] y) : Bd[A] (x-y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u-v,map_sub _ _ _⟩

open HomologicalComplex
theorem class_zero (z : A.complex.cycles i) :
    A.complex.homologyπ i z = 0 ↔ Bd[A] (A.complex.iCycles i z) := by
  let S := A.complex.sc i
  have hi := (ModuleCat.mono_iff_injective S.homologyι).1 inferInstance
  change S.cycles at z
  change S.homologyπ z = 0 ↔ _
  rw [← hi.eq_iff, map_zero, ← ModuleCat.comp_apply, S.homology_π_ι,
    ModuleCat.comp_apply, S.moduleCat_pOpcycles_eq_zero_iff]
  change (∃ y : A.complex.X ((ComplexShape.up ℤ).prev i),
    A.complex.d _ i y = A.complex.iCycles i z) ↔ _
  rw [(ComplexShape.up ℤ).prev_eq' (show i-1+1=i by omega)]
  rfl

theorem closed (z : A.complex.cycles i) :
    A.complex.d i (i+1) (A.complex.iCycles i z) = 0 := by
  rw [← ModuleCat.comp_apply,iCycles_d]
  rfl

theorem qi (h : Graded a p) (hu : IsUnit (A.h0Class a)) : IsQuasiIso p := by
  change QuasiIso p.chainMap
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have invPow (n : ℕ) : ∃ b, A.h0Class (a^n*b) = 1 := by
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (hu.pow n)
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨b,by rw [map_mul,map_pow]; exact hu⟩
  have nat (z : A.complex.cycles i) :
      homologyMap p.chainMap i (A.complex.homologyπ i z) =
        B.complex.homologyπ i (cyclesMap p.chainMap i z) :=
    CategoryTheory.congr_fun (homologyπ_naturality p.chainMap i) z
  have inc (z : A.complex.cycles i) :
      B.complex.iCycles i (cyclesMap p.chainMap i z) = p.chainMap.f i (A.complex.iCycles i z) :=
    CategoryTheory.congr_fun (cyclesMap_i p.chainMap i) z
  constructor
  · apply (injective_iff_map_eq_zero (homologyMap p.chainMap i).hom).2
    intro x hx
    change homologyMap p.chainMap i x = 0 at hx
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (A.complex.homologyπ i)).mp inferInstance x
    rw [nat,class_zero,inc] at hx
    obtain ⟨n,hn⟩ := ((cohomology h).kernel i _ (closed z)).mp hx
    obtain ⟨b,hb⟩ := invPow n
    have e := bd_times b hn
    rw [← t_mul] at e
    have r := bd_sub e (bd_diff _ hb _ (closed z))
    rw [sub_sub_cancel] at r
    exact (class_zero z).mpr r
  · intro x
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (B.complex.homologyπ i)).mp inferInstance x
    obtain ⟨n,y,hy,he⟩ := (cohomology h).fractions i _ (closed z)
    obtain ⟨b,hb⟩ := invPow n
    let S := A.complex.sc i
    have hc : A.complex.d i ((ComplexShape.up ℤ).next i) (T[A] b y) = 0 := by
      rw [(ComplexShape.up ℤ).next_eq' (show i+1=i+1 from rfl), t_d _ _ rfl,hy,t_zero]
    let w : A.complex.cycles i := S.moduleCatCyclesIso.inv ⟨T[A] b y,hc⟩
    have hw : A.complex.iCycles i w = T[A] b y :=
      congr($(S.moduleCatCyclesIso_inv_iCycles) (⟨T[A] b y,hc⟩ : S.moduleCatLeftHomologyData.K))
    refine ⟨A.complex.homologyπ i w,?_⟩
    change homologyMap p.chainMap i _ = _
    rw [nat,← sub_eq_zero,← map_sub,class_zero,map_sub,inc,hw,t_map,← he,← t_mul,
      ← map_pow,← map_mul]
    apply bd_diff _ _ _ (closed z)
    change h0Map p (A.h0Class _) = 1
    rw [hb,map_one]

theorem t_swap (a b : A.DegreeZero) (x : A.complex.X i) :
    T[A] a (T[A] b x) = T[A] b (T[A] a x) := by rw [← t_mul,mul_comm,t_mul]

theorem restrictions : Specs.GeoVolumeTwo.DAG02.restrictions.{u,v} := by
  intro k _ _ A B C a b p q hp hq
  constructor
  · constructor
    · rw [map_mul]
      exact (hp.unit.map (image q)).mul hq.unit
    · intro i y
      obtain ⟨m,z,hz⟩ := hq.clear i y
      obtain ⟨n,x,hx⟩ := hp.clear i z
      refine ⟨m+n,T[A] (a^m*b^n) x,?_⟩
      change T[C] (image (p ≫ q) (a*b) ^ (m+n)) y = q.chainMap.f i (p.chainMap.f i _)
      have e : (a*b)^(m+n) = b^m*a^n*(a^m*b^n) := by rw [mul_pow,pow_add,pow_add]; ring
      rw [← map_pow,e,map_mul,map_mul,t_mul,t_mul, t_map p,t_map q,← hx,t_map q,
        map_pow,map_pow]
      change T[C] _ (T[C] _ (T[C] (image q (image p b)^m) y)) = _
      rw [hz,map_pow (image q)]
      rfl
    · intro i x he
      obtain ⟨m,hm⟩ := hq.torsion i (p.chainMap.f i x) he
      obtain ⟨n,hn⟩ := hp.torsion i (T[A] (b^m) x) (by rw [t_map,map_pow]; exact hm)
      refine ⟨m+n,?_⟩
      have e : (a*b)^(m+n) = b^m*a^n*(a^m*b^n) := by rw [mul_pow,pow_add,pow_add]; ring
      rw [e,t_mul,t_mul (b^m),hn,t_zero]
  · intro e
    apply qi hq
    change IsUnit (h0Map p (A.h0Class b))
    rw [← e]
    exact hp.unit.map B.h0Class

theorem cancelLoc (q : A ⟶ B) (s : B ⟶ C) (hq : Graded b q)
    (h : Graded (a*b) (q ≫ s)) : Graded (image q a) s where
  unit := by
    have hu := h.unit
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  clear i y := by
    obtain ⟨n,x,hx⟩ := h.clear i y
    obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (hq.unit.pow n)
    refine ⟨n,T[B] d (q.chainMap.f i x),?_⟩
    rw [map_mul,mul_pow,t_mul] at hx
    rw [t_map]
    change _ = T[C] (image s d) ((q ≫ s).chainMap.f i x)
    rw [← hx, ← t_mul]
    change _ = T[C] (image s (image q b)^n * image s d) _
    rw [← map_pow (image s) (image q b),← map_mul,hd,map_one,t_one]
    rfl
  torsion i y hy := by
    obtain ⟨n,x,hx⟩ := hq.clear i y
    obtain ⟨m,hm⟩ := h.torsion i x (by
      change s.chainMap.f i (q.chainMap.f i x) = 0
      rw [← hx,t_map,hy,t_zero])
    have he := congrArg (fun x => q.chainMap.f i x) hm
    dsimp only at he
    rw [t_map,map_pow,map_mul,mul_pow,t_mul,← hx,t_swap _ (image q b ^ n),map_zero] at he
    refine ⟨m,?_⟩
    apply t_inj (hq.unit.pow m)
    apply t_inj (hq.unit.pow n)
    dsimp only
    rw [t_zero,t_zero,t_swap (image q b^n)]
    exact he

section Extension
variable {Y : Type v} [AddCommGroup Y] [Module k Y]

/-- Extend a linear map by clearing denominators. The operators u n on the
    target represent multiplication by the nth power of the denominator. -/
theorem extend (h : Graded a p) (f : A.complex.X i →ₗ[k] Y)
    (u : ℕ → Y →ₗ[k] Y) (hu : ∀ n, Function.Bijective (u n))
    (hf : ∀ n x, f (T[A] (a^n) x) = u n (f x))
    (hm : ∀ m n x, u m (u n x) = u (m+n) x) :
    ∃ g : B.complex.X i →ₗ[k] Y, ∀ n x y, T[B] (image p a^n) y = p.chainMap.f i x →
      u n (g y) = f x := by
  have aux (y : B.complex.X i) : ∃ z, ∀ n x,
      T[B] (image p a^n) y = p.chainMap.f i x → u n z = f x := by
    obtain ⟨m,w,hw⟩ := h.clear _ y
    obtain ⟨z,hz⟩ := (hu m).2 (f w)
    refine ⟨z,fun n x hx => (hu m).1 ?_⟩
    rw [hm,add_comm,← hm,hz,← hf,← hf]
    obtain ⟨l,hl⟩ := h.torsion i (T[A] (a^n) w - T[A] (a^m) x)
      (by rw [map_sub,t_map,t_map,map_pow,map_pow,← hw,← hx,t_swap,sub_self])
    apply (hu l).1
    rw [← hf,← hf]
    change (A.mul i 0 i (add_zero i)).flip _ (_ - _) = 0 at hl
    rw [map_sub,sub_eq_zero] at hl
    exact congrArg f hl
  choose g hg using aux
  have later (y : B.complex.X i) (m n : ℕ) (x : A.complex.X i)
      (hx : T[B] (image p a^n) y = p.chainMap.f i x) :
      T[B] (image p a^(m+n)) y = p.chainMap.f i (T[A] (a^m) x) := by
    rw [add_comm,pow_add,t_mul,hx,t_map,map_pow]
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, fun n x y => hg y n x⟩
  · intro y z
    obtain ⟨m,w,hw⟩ := h.clear _ y
    obtain ⟨n,x,hx⟩ := h.clear _ z
    have e := later y n m w hw
    have d := later z m n x hx
    rw [add_comm] at d
    apply (hu (n+m)).1
    rw [map_add,hg _ _ _ e,hg _ _ _ d,← map_add]
    apply hg
    change (B.mul i 0 i (add_zero i)).flip _ (y+z) = _
    rw [map_add,map_add]; exact congrArg₂ (· + ·) e d
  · intro c y
    obtain ⟨m,w,hw⟩ := h.clear _ y
    apply (hu m).1
    change u m _ = u m (c • g y)
    rw [map_smul,hg _ _ _ hw,← map_smul]
    apply hg
    change (B.mul i 0 i (add_zero i)).flip _ (c • y) = _
    rw [map_smul,map_smul]; exact congrArg (c • ·) hw
end Extension

theorem t_bij (ha : IsUnit a) : Function.Bijective (fun x : A.complex.X i => T[A] a x) := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ha
  exact ⟨t_inj ha, fun x => ⟨T[A] b x, by dsimp only; rw [← t_mul,mul_comm,hb,t_one]⟩⟩

theorem t_right (h : i+j=n) (x : A.complex.X i) (y : A.complex.X j) (b : A.DegreeZero) :
    T[A] b (A.mul i j n h x y) = A.mul i j n h x (T[A] b y) :=
  act_assoc_at (regular A.toCommDGAlgebra) i j 0 n j n h (add_zero j) (add_zero n) x y b

theorem t_left (h : i+j=n) (x : A.complex.X i) (y : A.complex.X j) (b : A.DegreeZero) :
    T[A] b (A.mul i j n h x y) = A.mul i j n h (T[A] b x) y := by
  rw [A.toCommDGAlgebra.graded_comm i j n h x y,
    A.toCommDGAlgebra.graded_comm i j n h (T[A] b x) y]
  change (A.mul n 0 n (add_zero n)).flip _ (_ • _) = _
  rw [Units.smul_def,map_zsmul]
  exact congrArg (_ • ·) (t_right _ y x b)

theorem scale_pair (h : i+j=n) (x : A.complex.X i) (y : A.complex.X j)
    (a : A.DegreeZero) (m l : ℕ) :
    T[A] (a^(m+l)) (A.mul i j n h x y) =
      A.mul i j n h (T[A] (a^m) x) (T[A] (a^l) y) := by
  rw [pow_add,t_mul,t_left h x y (a^m),t_right]

theorem universal (h : Graded a p) (C : NonpositiveCDGA.{u,v} k)
    (g : A ⟶ C) (hu : IsUnit (image g a)) : ∃! l : B ⟶ C, p ≫ l = g := by
  have ex (i : ℤ) := extend h (g.chainMap.f i).hom
    (fun n => (C.mul i 0 i (add_zero i)).flip (image g a ^ n))
    (fun n => t_bij (hu.pow n))
    (by intro n x; exact (t_map g (a^n) x).trans (by rw [map_pow];rfl))
    (by intro m n x; change T[C] _ (T[C] _ x) = T[C] _ x; rw [add_comm,pow_add,t_mul])
  choose L hL using ex
  have eq (i : ℤ) (m : ℕ) (x : A.complex.X i) (y : B.complex.X i)
      (e : T[B] (image p a^m) y = p.chainMap.f i x) :
      T[C] (image g a^m) (L i y) = g.chainMap.f i x := hL i m x y e
  have base (i : ℤ) (x : A.complex.X i) : L i (p.chainMap.f i x) = g.chainMap.f i x := by
    simpa only [pow_zero,t_one] using eq i 0 x _ (by rw [pow_zero,t_one])
  let l : B ⟶ C := {
    chainMap := Tensor.chainOfDegrees L (by
      intro i y
      obtain ⟨m,x,e⟩ := h.clear i y
      apply t_inj (hu.pow m)
      dsimp only
      rw [← t_d _ _ rfl,eq _ _ _ _ e,d_map]
      exact (eq _ m _ _ (by rw [← t_d _ _ rfl,e,d_map])).symm)
    map_one := by
      change L 0 B.toCommDGAlgebra.one = _
      rw [← p.map_one,base,g.map_one]
    map_mul := by
      intro i j n hij y z
      change L n _ = C.mul i j n hij (L i y) (L j z)
      obtain ⟨m,x,e⟩ := h.clear i y
      obtain ⟨r,w,d⟩ := h.clear j z
      apply t_inj (hu.pow (m+r))
      dsimp only
      rw [scale_pair,eq _ _ _ _ e,eq _ _ _ _ d,← g.map_mul]
      apply eq
      rw [scale_pair,e,d,p.map_mul] }
  refine ⟨l,?_,?_⟩
  · apply CommDGAlgebra.Hom.ext_chainMap
    apply HomologicalComplex.hom_ext
    intro i
    exact ModuleCat.hom_ext (LinearMap.ext (base i))
  intro r er
  apply CommDGAlgebra.Hom.ext_chainMap
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨m,x,e⟩ := h.clear i y
  change r.chainMap.f i y = L i y
  apply t_inj (hu.pow m)
  dsimp only
  rw [eq _ _ _ _ e, ← er]
  change T[C] (image r (image p a)^m) _ = r.chainMap.f i (p.chainMap.f i x)
  rw [← map_pow,← t_map,e]

section Modules
open Tensor
open Specs.DerivedFormalization.Affine.Tensor (pure)

abbrev dg (p : A ⟶ B) : A.toCommDGAlgebra ⟶ B.toCommDGAlgebra := p
abbrev changeBase (p : A ⟶ B) (M : A.Module) := Tensor.tensor (dg p) M (regular B.toCommDGAlgebra)
abbrev scale (M : A.Module) (i : ℤ) (a : A.DegreeZero) : term M i →ₗ[k] term M i :=
  (act M i 0 i (add_zero i)).flip a
abbrev inc (p : A ⟶ B) (M : A.Module) (i : ℤ) : term M i →ₗ[k] term (changeBase p M) i :=
  (pair (dg p) (M := M) (N := regular B.toCommDGAlgebra) i 0 i (add_zero i)).flip B.one

theorem scale_one (M : A.Module) (x : term M i) : scale M i (1 : A.DegreeZero) x = x :=
  M.act_id () i x

theorem scale_mul (M : A.Module) (a b : A.DegreeZero) (x : term M i) :
    scale M i (a*b) x = scale M i a (scale M i b x) := by
  rw [mul_comm]
  exact (act_assoc_at M i 0 0 i 0 i (add_zero i) rfl (add_zero i) x b a).symm

theorem scale_d (M : A.Module) (a : A.DegreeZero) (x : term M i) (e : i+1=j) :
    (M.complex ()).d i j (scale M i a x) = scale M j a ((M.complex ()).d i j x) := by
  subst j
  have h := M.leibniz (a := ()) (b := ()) i 0 i (add_zero i) x a
  change _ = _ + i.negOnePow • act M i 1 (i+1) rfl x (A.complex.d 0 1 a) at h
  rw [d_zero_apply,map_zero,smul_zero,add_zero] at h
  exact h

theorem scale_act (M : A.Module) (a : A.DegreeZero) (h : i+j=n)
    (x : term M i) (y : A.complex.X j) :
    scale M n a (act M i j n h x y) = act M i j n h x (T[A] a y) :=
  act_assoc_at M i j 0 n j n h (add_zero j) (add_zero n) x y a

theorem sl (h : i+j=n) (x : A.complex.X i) (y : A.complex.X j) :
    signedLeft (regular A.toCommDGAlgebra) i j n h x y = A.mul i j n h x y :=
  (A.toCommDGAlgebra.graded_comm i j n h x y).symm

theorem inc_act (p : A ⟶ B) (M : A.Module) (h : i+j=n) (x : term M i) (y : A.complex.X j) :
    inc p M n (act M i j n h x y) =
    pure (dg p) (M := M) (N := regular B.toCommDGAlgebra) i j n h x (p.chainMap.f j y) := by
  have e := pure_balance (dg p) (M := M) (N := regular B.toCommDGAlgebra)
    i j 0 n j n h (add_zero j) (add_zero n) x y B.one
  rw [sl,show B.mul j 0 j (add_zero j) ((dg p).chainMap.f j y) B.one =
    p.chainMap.f j y from t_one _] at e
  exact e

theorem scale_pure (p : A ⟶ B) (M : A.Module) (h : i+j=n) (x : term M i)
    (y : B.complex.X j) (b : B.DegreeZero) :
    scale (changeBase p M) n b (pure (dg p) i j n h x y) =
    pure (dg p) (M := M) (N := regular B.toCommDGAlgebra) i j n h x (T[B] b y) := by
  have e (l : ℤ) (hl : j+0=l) :
      act (changeBase p M) n 0 n (add_zero n)
        (pure (dg p) (M := M) (N := regular B.toCommDGAlgebra) i j n h x y) b =
      pure (dg p) (M := M) (N := regular B.toCommDGAlgebra) i l n (by omega) x
        (B.mul j 0 l hl y b) := by
    subst l
    exact act_pure (dg p) (M := M) (N := regular B.toCommDGAlgebra) i j n 0 n h (add_zero n) x y b
  exact e j (add_zero j)

theorem scale_inc (p : A ⟶ B) (M : A.Module) (x : term M i) (a : A.DegreeZero) :
    scale (changeBase p M) i (image p a) (inc p M i x) = inc p M i (scale M i a x) := by
  have e := scale_pure p M (add_zero i) x B.one (image p a)
  rw [show T[B] (image p a) B.one = image p a from one_mul _] at e
  exact e.trans (inc_act p M (add_zero i) x a).symm

theorem inc_d (p : A ⟶ B) (M : A.Module) (x : term M i) (e : i+1=j) :
    ((changeBase p M).complex ()).d i j (inc p M i x) = inc p M j ((M.complex ()).d i j x) := by
  subst j
  have h := d_pure (dg p) (M := M) (N := regular B.toCommDGAlgebra) i 0 i (add_zero i) x B.one
  rw [show differential (regular B.toCommDGAlgebra) 0 B.one = 0 from d_zero_apply B _,
    ← pair_apply,← pair_apply,← pair_apply,map_zero,smul_zero,add_zero] at h
  exact h

theorem moduleLocal (M : A.Module) (i : ℤ) (a : A.DegreeZero) :
    ∃ (Y : ModuleCat.{v} k) (f : term M i →ₗ[k] Y) (u : ℕ → Y →ₗ[k] Y),
    (∀ n, Function.Bijective (u n)) ∧
    (∀ n x, f (scale M i (a^n) x) = u n (f x)) ∧
    (∀ m n x, u m (u n x) = u (m+n) x) ∧
    (∀ x, u 0 x = x) ∧
    ∀ x, f x = 0 → ∃ n : ℕ, scale M i (a^n) x = 0 := by
  let : Module A.DegreeZero (term M i) := {
    smul := fun r x => scale M i r x
    one_smul := scale_one M
    mul_smul := fun r s x => scale_mul M r s x
    smul_zero := fun r => map_zero (scale M i r)
    smul_add := fun r => map_add (scale M i r)
    add_smul := fun r s x => map_add (act M i 0 i (add_zero i) x) r s
    zero_smul := fun x => map_zero (act M i 0 i (add_zero i) x) }
  let : IsScalarTower k A.DegreeZero (term M i) :=
    ⟨fun c r x => map_smul (act M i 0 i (add_zero i) x) c r⟩
  let S := Submonoid.powers a
  let Y := LocalizedModule S (term M i)
  let : IsScalarTower k A.DegreeZero Y := by
    constructor
    intro c r x
    induction x using LocalizedModule.induction_on with
    | _ x s => rw [LocalizedModule.smul'_mk,LocalizedModule.smul'_mk,LocalizedModule.smul'_mk,smul_assoc]
  let f := LocalizedModule.mkLinearMap S (term M i)
  let u (n : ℕ) := algebraMap A.DegreeZero (Module.End A.DegreeZero Y) (a^n)
  refine ⟨ModuleCat.of k Y, f.restrictScalars k, fun n => (u n).restrictScalars k,
    fun n => (Module.End.isUnit_iff (u n)).mp
      (IsLocalizedModule.map_units f (⟨a^n,n,rfl⟩ : S)), fun n x => map_smul f (a^n) x, ?_, ?_, ?_⟩
  · intro m n x
    change a^m • a^n • (x : Y) = a^(m+n) • x
    rw [pow_add,mul_smul]
  · intro x
    change a^0 • (x : Y) = x
    rw [pow_zero,one_smul]
  · intro x hx
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalizedModule.eq_zero_iff S f).mp hx
    exact ⟨n,hn⟩

/-- Detect the kernel using a balanced pairing into the ordinary localization
    of the nth module term. This works for unbounded DG modules. -/
theorem tensor_torsion (h : Graded a p) (M : A.Module) (n : ℤ)
    (x : term M n) (hx : inc p M n x = 0) : ∃ m : ℕ, scale M n (a^m) x = 0 := by
  obtain ⟨Y,f,u,hu,hf,hm,hz,ht⟩ := moduleLocal M n a
  have ex (i j : ℤ) (e : i+j=n) :=
    extend h ((LinearMap.llcomp k (term M i) (term M n) Y f).comp (act M i j n e).flip)
      (fun m => LinearMap.llcomp k (term M i) Y Y (u m))
      (by
        intro m
        let U := LinearEquiv.ofBijective (u m) (hu m)
        constructor
        · intro l r e
          exact LinearMap.ext fun x => (hu m).1 (LinearMap.congr_fun e x)
        · intro l
          exact ⟨U.symm.toLinearMap.comp l,LinearMap.ext fun x => U.apply_symm_apply (l x)⟩)
      (by
        intro m y
        apply LinearMap.ext
        intro z
        change f (act M i j n e z (T[A] (a^m) y)) = u m (f (act M i j n e z y))
        rw [← scale_act,hf])
      (by intro m l z; exact LinearMap.ext fun x => hm m l (z x))
  choose F hF using ex
  have formula (i j : ℤ) (e : i+j=n) (z : term M i) (m : ℕ)
      (w : A.complex.X j) (y : B.complex.X j) (hy : T[B] (image p a^m) y = p.chainMap.f j w) :
      u m (F i j e y z) = f (act M i j n e z w) :=
    LinearMap.congr_fun (hF i j e m w y hy) z
  have bal (i l j : ℤ) (e : i+l+j=n) (z : term M i) (b : A.complex.X l) (y : B.complex.X j) :
      F (i+l) j e y (act M i l (i+l) rfl z b) =
        F i (l+j) (by omega) (signedLeft (regular B.toCommDGAlgebra) l j (l+j) rfl
          (p.chainMap.f l b) y) z := by
    obtain ⟨m,w,hw⟩ := h.clear _ y
    apply (hu m).1
    rw [sl,formula _ _ _ _ _ _ _ hw,act_assoc_at M i l j (i+l) (l+j) n rfl rfl e]
    symm
    apply formula
    rw [t_right,hw,p.map_mul]
  let L := liftDegree (f := dg p) (M := M) (N := regular B.toCommDGAlgebra) (n := n)
    (fun i j e => (F i j e).flip) bal
  have he : L (inc p M n x) = F n 0 (add_zero n) B.one x :=
    liftDegree_pure _ _ _ _ _ _ _
  rw [hx,map_zero] at he
  apply ht
  have eq := formula n 0 (add_zero n) x 0 A.one B.one (by
    rw [pow_zero,t_one]; exact p.map_one.symm)
  rw [hz,← he,show act M n 0 n (add_zero n) x A.one = x from M.act_id () n x] at eq
  exact eq.symm

/-- Fractions form a submodule containing all pure tensors. -/
theorem tensor_clear (h : Graded a p) (M : A.Module) (n : ℤ) (y : term (changeBase p M) n) :
    ∃ (m : ℕ) (x : term M n), scale (changeBase p M) n (image p a^m) y = inc p M n x := by
  let N := changeBase p M
  let b := image p a
  let V : Submodule k (term N n) := {
    carrier := {z | ∃ (m : ℕ) (x : term M n), scale N n (b^m) z = inc p M n x}
    zero_mem' := ⟨0,0,by rw [map_zero,map_zero]⟩
    add_mem' := by
      rintro z w ⟨m,x,hx⟩ ⟨l,t,ht⟩
      refine ⟨l+m,scale M n (a^l) x + scale M n (a^m) t,?_⟩
      rw [map_add,map_add,pow_add,scale_mul,hx,mul_comm,scale_mul,ht]
      dsimp only [b]
      rw [← map_pow,← map_pow,scale_inc,scale_inc]
    smul_mem' := by
      rintro c z ⟨m,x,hx⟩
      exact ⟨m,c • x,by rw [map_smul,map_smul,hx]⟩ }
  have he : V.mkQ = 0 := by
    apply pure_ext (f := dg p) (M := M) (N := regular B.toCommDGAlgebra)
    intro i j e x z
    apply (Submodule.Quotient.mk_eq_zero V).mpr
    obtain ⟨m,w,hw⟩ := h.clear j z
    refine ⟨m,act M i j n e x w,?_⟩
    exact (scale_pure p M e x z (image p a^m)).trans (by rw [hw,inc_act])
  exact (Submodule.Quotient.mk_eq_zero V).mp (LinearMap.congr_fun he y)

open private cycles_are_boundaries from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.FlatFiltration

theorem flat (h : Graded a p) : (signedTensor k).KFlat (underlying p) := by
  intro M hM
  suffices DerivedFormalization.RightDGModule.Acyclic (changeBase p M) from by
    rintro ⟨⟩
    exact this ()
  apply (cycles_are_boundaries _).mpr
  intro i y hy
  obtain ⟨m,x,hx⟩ := tensor_clear h M i y
  obtain ⟨l,hl⟩ := tensor_torsion h M (i+1) ((M.complex ()).d i (i+1) x) (by
    rw [← inc_d p M x rfl,← hx,scale_d _ _ _ rfl]
    change _ = 0 at hy
    exact (congrArg (scale (changeBase p M) (i+1) (image p a^m)) hy).trans (map_zero _))
  obtain ⟨w,hw⟩ := (cycles_are_boundaries M).mp hM i (scale M i (a^l) x)
    ((scale_d M _ _ rfl).trans hl)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (h.unit.pow (l+m))
  refine ⟨scale (changeBase p M) _ b (inc p M _ w),?_⟩
  rw [scale_d _ _ _ (by omega),inc_d _ _ _ (by omega),hw,← scale_inc,map_pow,← hx,
    ← scale_mul,← scale_mul,mul_assoc,← pow_add,mul_comm,hb,scale_one]
end Modules

open private tensorMap_first_quasiIso from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.TensorResolutionComparison

theorem pullback : Specs.GeoVolumeTwo.DAG02.pullback.{u,v} := by
  intro k _ _ A B C a p g h
  let l := (coproduct k).inl g p
  let r := (coproduct k).inr g p
  have comm : g ≫ l = p ≫ r := ((coproduct k).formulas g p).base
  have he : image l (image g a) = image r (image p a) :=
    congrArg (fun t : A ⟶ algebraTensor g p => image t a) comm
  constructor
  · change Graded (image g a) l
    constructor
    · rw [he]
      exact h.unit.map (image r)
    · intro i y
      obtain ⟨m,x,hx⟩ := tensor_clear h (underlying g) i y
      refine ⟨m,x,?_⟩
      rw [he,← map_pow]
      exact (Tensor.algebraTensor_action (dg g) (dg p) i 0 i (add_zero i) y (image p a^m)).trans hx
    · intro i x hx
      obtain ⟨m,hm⟩ := tensor_torsion h (underlying g) i x hx
      exact ⟨m,by rw [← map_pow]; exact hm⟩
  · intro P
    exact tensorMap_first_quasiIso P.augmentation P.commutes P.quasiIso (flat h)

theorem properties : Specs.GeoVolumeTwo.DAG02.properties.{u,v} := by
  intro k _ _ A B a p h
  exact ⟨cohomology h,flat h,truncation h,universal h,qi h⟩

section Construction
open private ordinary_eq_zero from
  MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.NonpositiveAlgebras

abbrev discreteZero (A : NonpositiveCDGA.{u,v} k) := ordinary (CommAlgCat.of k A.DegreeZero)

def includeZero (A : NonpositiveCDGA.{u,v} k) : discreteZero A ⟶ A := by
  let L (i : ℤ) : (discreteZero A).complex.X i →ₗ[k] A.complex.X i :=
    if h : i = 0 then by subst i; exact LinearMap.id else 0
  have zero (i : ℤ) (h : i ≠ 0) (x : (discreteZero A).complex.X i) : x = 0 :=
    ordinary_eq_zero _ i h x
  let f := Tensor.chainOfDegrees (X := (discreteZero A).complex) (Y := A.complex) L (by
    intro i x
    by_cases hi : i = 0
    · subst i
      exact (A.nonpositive 1 (by decide)).elim _ _
    · rw [zero i hi x,map_zero,map_zero,map_zero,map_zero])
  refine ⟨f,rfl,?_⟩
  intro i j n e x y
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j n
      rfl
    · rw [zero j hj y,map_zero,map_zero,map_zero,map_zero]
  · simp only [zero i hi x,map_zero,LinearMap.zero_apply]

def asOrdinary (S : CommAlgCat.{v} k) : S →* (ordinary S).DegreeZero where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ordinaryLoc (R S : Type v) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] (a : R) [IsLocalization.Away a S] :
    Graded (asOrdinary (CommAlgCat.of k R) a)
      (ordinaryMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S))) := by
  let r := CommAlgCat.of k R
  let s := CommAlgCat.of k S
  constructor
  · exact (IsLocalization.Away.algebraMap_isUnit (S := S) a).map (asOrdinary s)
  · intro i y
    by_cases hi : i = 0
    · subst i
      change S at y
      obtain ⟨m,x,hx⟩ := IsLocalization.Away.surj a (y : S)
      refine ⟨m,x,?_⟩
      change T[ordinary s] (i := 0) ((asOrdinary s (algebraMap R S a))^m) y = _
      rw [← map_pow]
      exact hx
    · exact ⟨0,0,(ordinary_eq_zero s i hi _).trans (map_zero _).symm⟩
  · intro i x hx
    by_cases hi : i = 0
    · subst i
      change R at x
      have e : algebraMap R S x = algebraMap R S 0 := hx.trans (map_zero _).symm
      obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq a e
      rw [mul_zero,mul_comm] at hm
      refine ⟨m,?_⟩
      rw [← map_pow]
      exact hm
    · exact ⟨0,ordinary_eq_zero r i hi _⟩

/-- Base change the ordinary localization of the degree-zero ring along
    the inclusion of the degree-zero subalgebra. -/
theorem existsLoc (a : A.DegreeZero) :
    ∃ (B : NonpositiveCDGA.{u,v} k) (p : A ⟶ B), Graded a p := by
  let S := Localization.Away a
  have h := ordinaryLoc (k := k) A.DegreeZero S a
  exact ⟨_,_,(pullback _ _ (includeZero A) h).1⟩

theorem principal : Specs.GeoVolumeTwo.DAG02.principal.{u,v} := by
  intro k _ _ A f
  exact ⟨Ideal.Quotient.mk_surjective f,fun a _ => existsLoc a⟩

theorem independence : Specs.GeoVolumeTwo.DAG02.independence.{u,v} := by
  intro k _ _ A B C a b p q hp hq e
  obtain ⟨D,r,hr⟩ := existsLoc (image p b)
  obtain ⟨h,hi⟩ := restrictions a b p r hp hr
  have hu := h.unit
  rw [map_mul] at hu
  obtain ⟨s,hs,_⟩ := universal hq D (p ≫ r) (isUnit_of_mul_isUnit_right hu)
  have hl := cancelLoc q s hq (a := a) (by rw [hs]; exact h)
  exact ⟨D,r,s,hs.symm,h,hi e,(restrictions b a q s hq hl).2 e.symm⟩

end Construction

theorem fractionRules : Specs.GeoVolumeTwo.DAG02.fractionRules.{u,v} := by
  intro k _ _ A B a p _
  constructor
  · intro i n x y e
    rw [← t_d _ _ rfl,e,d_map]
  · intro i x hx b e
    have hc : A.h0Class (a-b+1) = 1 := by rw [map_add,map_sub,e,sub_self,zero_add,map_one]
    have h := bd_diff _ hc x hx
    unfold times at h ⊢
    rw [map_add,map_sub,show A.mul i 0 i (add_zero i) x 1 = x from t_one x,
      add_sub_cancel_right] at h
    exact h

theorem geometry : Specs.GeoVolumeTwo.DAG02.geometry.{u,v} := by
  intro k _ _ A B a p h
  let := (h0Map p).toRingHom.toAlgebra
  have : IsLocalization.Away (A.h0Class a) B.H0 := truncation h
  refine ⟨AlgebraicGeometry.IsOpenImmersion.of_isLocalization (S := B.H0) (A.h0Class a),
    PrimeSpectrum.localization_away_comap_range B.H0 (A.h0Class a),?_,fun C g => rfl⟩
  intro b
  rw [map_mul,PrimeSpectrum.basicOpen_mul]

end
end GeoVolumeTwo.DAG02
