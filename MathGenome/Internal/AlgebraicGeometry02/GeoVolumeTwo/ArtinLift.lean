import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NilAffine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ArtinLift
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
namespace GeoVolumeTwo.ArtinLift
open Deformations
variable {k : Type u} [Field k] {A B : ArtinBase k}

lemma resKer (A : ArtinBase k) :
    RingHom.ker A.residue.toRingHom = IsLocalRing.maximalIdeal A.ring :=
  IsLocalRing.ker_eq_maximalIdeal _ fun x => ⟨algebraMap k _ x, A.residue.commutes x⟩

lemma maxNil (A : ArtinBase k) : IsNilpotent (IsLocalRing.maximalIdeal A.ring) := by
  rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

lemma kerLe (e : SmallExtension A B) : kernel e ≤ IsLocalRing.maximalIdeal A.ring :=
  IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)

lemma coeff_smul (e : SmallExtension A B) (a : A.ring) (i : coeff e) :
    a • i = A.residue a • i := by
  apply Subtype.ext
  have h : a - algebraMap k _ (A.residue a) ∈ IsLocalRing.maximalIdeal A.ring := by
    rw [← resKer, RingHom.mem_ker]
    change A.residue (_ - _) = 0
    rw [map_sub, A.residue.commutes, Algebra.algebraMap_self_apply, sub_self]
  have t := e.killed _ h i.val i.property
  rw [sub_mul, sub_eq_zero, ← Algebra.smul_def] at t
  exact t

theorem finiteKernel : Specs.GeoVolumeTwo.ArtinLift.finiteKernel.{u} := by
  intro k _ A B e
  have : Module.Finite A.ring (coeff e) := Module.Finite.of_fg (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := A.ring) (M := coeff e))
  refine ⟨s, top_unique ?_⟩
  intro x hx0; clear hx0
  have hx : x ∈ Submodule.span A.ring (s : Set (coeff e)) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h g => exact Submodule.add_mem _ h g
  | smul a y _ h => rw [coeff_smul]; exact Submodule.smul_mem _ _ h

/-- The difference from the identity raises the J-adic filtration. This argument works even for modules of infinite rank. -/
lemma bijEnd {C R : Type u} [CommRing C] [CommRing R] [Algebra C R]
    (J : Ideal C) (hn : IsNilpotent J) (f : R →ₐ[C] R)
    (hf : ∀ x, f x - x ∈ J.map (algebraMap C R)) : Function.Bijective f := by
  let d : Module.End C R := f.toLinearMap - 1
  have h : ∀ n : ℕ, ∀ x, (d ^ n) x ∈ J ^ n • (⊤ : Submodule C R) := by
    intro n
    induction n with
    | zero => simp [Ideal.map_top]
    | succ n ih =>
      intro x
      rw [pow_succ' d, Module.End.mul_apply, pow_succ, mul_smul]
      refine Submodule.smul_induction_on (ih x) ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (by rw [Ideal.smul_top_eq_map]; exact hf y)
      · intro y z hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz
  obtain ⟨n,hn⟩ := hn
  have hd : IsNilpotent d := by
    refine ⟨n, ?_⟩
    ext x
    simpa [hn] using h n x
  have hu := hd.isUnit_one_add
  simp only [d, add_sub_cancel] at hu
  exact (Module.End.isUnit_iff _).mp hu


lemma nilMap {C R : Type u} [CommRing C] [CommRing R] (a : C →+* R)
    {J : Ideal C} (h : IsNilpotent J) : IsNilpotent (J.map a) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n, by rw [← Ideal.map_pow, hn]; exact Ideal.map_bot⟩

lemma kerNil (e : SmallExtension A B) : IsNilpotent (kernel e) :=
  ⟨2, by rw [sq]; exact bot_unique (Ideal.mul_le.mpr fun x hx y hy =>
    e.killed x (kerLe e hx) y hy)⟩

theorem compare : Specs.GeoVolumeTwo.ArtinLift.compare.{u} := by
  intro k _ A B e R T _ _ _ _ _ _ g
  let I := (kernel e).map (algebraMap A.ring R)
  let J := (kernel e).map (algebraMap A.ring T)
  let f := Algebra.FormallySmooth.lift J (nilMap _ (kerNil e))
    (g.toAlgHom.comp (Ideal.Quotient.mkₐ A.ring I))
  let l := Algebra.FormallySmooth.lift I (nilMap _ (kerNil e))
    (g.symm.toAlgHom.comp (Ideal.Quotient.mkₐ A.ring J))
  have hf (x : R) : Ideal.Quotient.mk J (f x) = g (Ideal.Quotient.mk I x) :=
    Algebra.FormallySmooth.mk_lift _ _ _ _
  have hl (x : T) : Ideal.Quotient.mk I (l x) = g.symm (Ideal.Quotient.mk J x) :=
    Algebra.FormallySmooth.mk_lift _ _ _ _
  have hi : Function.Bijective (l ∘ f) := bijEnd _ (kerNil e) (l.comp f) fun x =>
    Ideal.Quotient.eq.mp (show Ideal.Quotient.mk I (l (f x)) = _ by rw [hl,hf,g.symm_apply_apply])
  have hs : Function.Bijective (f ∘ l) := bijEnd _ (kerNil e) (f.comp l) fun x =>
    Ideal.Quotient.eq.mp (show Ideal.Quotient.mk J (f (l x)) = _ by rw [hf,hl,g.apply_symm_apply])
  exact ⟨AlgEquiv.ofBijective f ⟨hi.1.of_comp,hs.2.of_comp⟩,hf⟩


open scoped TensorProduct
open Algebra.TensorProduct

lemma liftBetween {C R T S : Type u} [CommRing C] [CommRing R] [CommRing T] [CommRing S]
    [Algebra C R] [Algebra C T] [Algebra C S] [Algebra.Smooth C R] [Algebra.Smooth C T]
    (J : Ideal C) (hn : IsNilpotent J) (q : R →ₐ[C] S) (p : T →ₐ[C] S)
    (hq : Function.Surjective q) (hp : Function.Surjective p)
    (eq : RingHom.ker q.toRingHom = J.map (algebraMap C R))
    (ep : RingHom.ker p.toRingHom = J.map (algebraMap C T)) : Nonempty (R ≃ₐ[C] T) := by
  have nq : IsNilpotent (RingHom.ker q.toRingHom) := eq.symm ▸ nilMap _ hn
  have np : IsNilpotent (RingHom.ker p.toRingHom) := ep.symm ▸ nilMap _ hn
  let f := Algebra.FormallySmooth.liftOfSurjective q p hp np
  let g := Algebra.FormallySmooth.liftOfSurjective p q hq nq
  have hf (x) : p (f x) = q x := Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _
  have hg (x) : q (g x) = p x := Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _
  have hi : Function.Bijective (g ∘ f) := by
    apply bijEnd J hn (g.comp f)
    intro x
    rw [← eq, RingHom.mem_ker]
    change q (g (f x) - x) = 0
    rw [map_sub,hg,hf,sub_self]
  have hs : Function.Bijective (f ∘ g) := by
    apply bijEnd J hn (f.comp g)
    intro x
    rw [← ep, RingHom.mem_ker]
    change p (f (g x) - x) = 0
    rw [map_sub,hf,hg,sub_self]
  exact ⟨AlgEquiv.ofBijective f ⟨hi.1.of_comp,hs.2.of_comp⟩⟩


lemma fibreMap {C D S : Type u} [CommRing C] [CommRing D] [CommRing S]
    [Algebra C D] [Algebra C S] (h : Function.Surjective (algebraMap C D)) :
    RingHom.ker (includeRight : S →ₐ[C] D ⊗[C] S).toRingHom =
    (RingHom.ker (algebraMap C D)).map (algebraMap C S) := by
  let f := Algebra.ofId C D
  let l := Algebra.TensorProduct.lid C S
  have he : (includeRight : S →ₐ[C] D ⊗[C] S).comp l.toAlgHom =
      Algebra.TensorProduct.map f (AlgHom.id C S) := by
    ext; simp [f,l]
  have hker := Algebra.TensorProduct.rTensor_ker (R := C) (C := S) f h
  rw [← he, AlgHom.ker_coe, AlgHom.comp_toRingHom, ← RingHom.comap_ker] at hker
  apply_fun Ideal.map l.toAlgHom.toRingHom at hker
  erw [Ideal.map_comap_of_surjective l.toAlgHom.toRingHom l.surjective, AlgHom.coe_ideal_map, Ideal.map_map] at hker
  have hh : l.toAlgHom.toRingHom.comp
      (includeLeft : C →ₐ[C] C ⊗[C] S).toRingHom = algebraMap C S := by
    ext x
    simp [l,Algebra.smul_def]
  erw [hh] at hker
  exact hker

/-- Compare the smooth affine algebra with the constant family on its special fibre. Formal smoothness gives maps in both directions, and bijEnd applies to both composites. -/
lemma trivialModel (B : ArtinBase k) {S : Type u} [CommRing S] [Algebra B.ring S]
    [Algebra.Smooth B.ring S] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T), Algebra.Smooth k T ∧
      Nonempty ((B.ring ⊗[k] T) ≃ₐ[B.ring] S) := by
  let : Algebra B.ring k := B.residue.toRingHom.toAlgebra
  let T := k ⊗[B.ring] S
  have hs : Function.Surjective (algebraMap B.ring k) :=
    fun x => ⟨algebraMap k _ x, B.residue.commutes x⟩
  have ht : Algebra.Smooth k T := Algebra.Smooth.baseChange B.ring S k
  refine ⟨T, inferInstance, inferInstance, ht, ?_⟩
  let m := Algebra.TensorProduct.map B.residue (AlgHom.id k T)
  let v := (Algebra.TensorProduct.lid k T).toAlgHom.comp m
  let q : B.ring ⊗[k] T →ₐ[B.ring] T :=
    { v.toRingHom with
      commutes' := by
        intro x
        change v (x ⊗ₜ[k] 1) = _
        simp [v,m]
        rw [Algebra.smul_def,mul_one,IsScalarTower.algebraMap_apply B.ring k T]; rfl }
  apply liftBetween (IsLocalRing.maximalIdeal B.ring) (maxNil B) q
    (includeRight : S →ₐ[B.ring] T)
  · exact (Algebra.TensorProduct.lid k T).surjective.comp
      (Algebra.TensorProduct.map_surjective _ _ hs (Function.surjective_id))
  · exact includeRight_surjective S hs
  · change RingHom.ker ((Algebra.TensorProduct.lid k T).toAlgHom.toRingHom.comp m.toRingHom) = _
    exact (RingHom.ker_comp_of_injective (f := (Algebra.TensorProduct.lid k T).toAlgHom.toRingHom) m.toRingHom (Algebra.TensorProduct.lid k T).injective).trans (by
      rw [← resKer]; exact Algebra.TensorProduct.rTensor_ker (C := T) B.residue hs)
  · rw [fibreMap hs, ← resKer]
    rfl


theorem liftAffine : Specs.GeoVolumeTwo.ArtinLift.liftAffine.{u} := by
  intro k _ A B e S _ b hb
  let := b.toAlgebra
  have : Algebra.Smooth B.ring S := hb
  obtain ⟨T, _, _, ht, ⟨l⟩⟩ := trivialModel (S := S) B
  let f := Algebra.TensorProduct.map e.π (AlgHom.id k T)
  refine ⟨A.ring ⊗[k] T, inferInstance, algebraMap A.ring _, l.toAlgHom.toRingHom.comp
    f.toRingHom, RingHom.smooth_algebraMap.mpr (Algebra.Smooth.baseChange k T _),
    l.surjective.comp (Algebra.TensorProduct.map_surjective _ _ e.onto Function.surjective_id),
    ?_, ?_⟩
  · ext x
    change l (f (x ⊗ₜ[k] 1)) = _
    rw [show f (x ⊗ₜ[k] 1) = algebraMap B.ring _ (e.π x) by
      simp [f,Algebra.TensorProduct.algebraMap_apply], l.commutes]
    rfl
  · rw [RingHom.ker_comp_of_injective _ l.injective]
    exact Algebra.TensorProduct.rTensor_ker (C := T) e.π e.onto



section Coordinates
variable {e : SmallExtension A B} {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra A.ring R] [Algebra k R]
  [IsScalarTower k A.ring R] [Algebra k S] (q : R →ₐ[k] S) (hq : Fibre A q)
include hq

lemma qsmul (a : A.ring) (x : R) : q (a • x) = A.residue a • q x := by
  have h : a - algebraMap k _ (A.residue a) ∈ IsLocalRing.maximalIdeal A.ring := by
    rw [← resKer, RingHom.mem_ker]
    change A.residue (_ - _) = 0
    rw [map_sub, A.residue.commutes, Algebra.algebraMap_self_apply, sub_self]
  have t := Ideal.mem_map_of_mem (algebraMap A.ring R) h
  rw [← hq.2, RingHom.mem_ker] at t
  change q (algebraMap A.ring R _) = 0 at t
  rw [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply, q.commutes] at t
  rw [Algebra.smul_def, map_mul,t, Algebra.smul_def]

/-- Flatness embeds I ⊗[A] R in R. Pair a relation in this tensor product with the j-th coordinate on I and reduction on R. -/
lemma independent [Module.Flat A.ring R] (y : Fin n → R)
    (h : ∑ i, (b i).val • y i = 0) (j : Fin n) : q (y j) = 0 := by
  let f := (kernel e).subtype.rTensor R
  have hi : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hz : ∑ i, (b i) ⊗ₜ[A.ring] y i = 0 := by
    apply hi
    apply (TensorProduct.lid A.ring R).injective
    simpa [f,map_sum] using h
  let q' : R →ₛₗ[A.residue.toRingHom] S :=
    { q.toAddMonoidHom with map_smul' := qsmul q hq }
  let L : coeff e →ₛₗ[A.residue.toRingHom] R →ₛₗ[A.residue.toRingHom] S :=
    { toFun := fun x => (b.coord j x) • q'
      map_add' := by intros; rw [map_add,add_smul]
      map_smul' := by intro a x; rw [coeff_smul,map_smul,smul_assoc]; rfl }
  apply_fun TensorProduct.lift L at hz
  rw [map_sum, map_zero] at hz
  change ∑ i, (b.coord j (b i)) • q (y i) = 0 at hz
  simpa [Finsupp.single_apply,ite_smul] using hz


omit [IsScalarTower k A.ring R] in
lemma kill (i : coeff e) {x : R} (h : q x = 0) : i.val • x = 0 := by
  have hx : x ∈ IsLocalRing.maximalIdeal A.ring • (⊤ : Submodule A.ring R) := by
    rw [Ideal.smul_top_eq_map, ← hq.2]
    exact h
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z _
    rw [smul_smul,mul_comm,e.killed r hr i.val i.property,zero_smul]
  · intro y z hy hz
    rw [smul_add,hy,hz,add_zero]

def pack (v : Fin n → S) : R := ∑ i, (b i).val • Function.surjInv hq.1 (v i)

omit [IsScalarTower k A.ring R] in
lemma pack_eq (v : Fin n → S) (y : Fin n → R) (hy : ∀ i, q (y i) = v i) :
    pack b q hq v = ∑ i, (b i).val • y i := by
  apply Finset.sum_congr rfl
  intro i _
  apply sub_eq_zero.mp
  rw [← smul_sub]
  apply kill q hq
  rw [map_sub, Function.surjInv_eq hq.1,hy,sub_self]

lemma pack_inj [Module.Flat A.ring R] : Function.Injective (pack b q hq) := by
  intro v w h
  let y := Function.surjInv hq.1
  have hz : ∑ i, (b i).val • (y (v i) - y (w i)) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext j
  have := independent b q hq _ hz j
  simpa [y,Function.surjInv_eq,sub_eq_zero] using this


omit [IsScalarTower k A.ring R] in
lemma pack_add (v w : Fin n → S) : pack b q hq (v+w) = pack b q hq v + pack b q hq w := by
  let t := Function.surjInv hq.1
  rw [pack_eq b q hq _ (fun i => t (v i) + t (w i)) (by
    intro i; rw [map_add,Function.surjInv_eq hq.1,Function.surjInv_eq hq.1]; rfl)]
  simp only [smul_add, Finset.sum_add_distrib]
  rfl

omit [IsScalarTower k A.ring R] in
lemma pack_mul (r : R) (v : Fin n → S) :
    pack b q hq (q r • v) = r * pack b q hq v := by
  rw [pack_eq b q hq _ (fun i => r * Function.surjInv hq.1 (v i)) (by
    intro i; rw [map_mul,Function.surjInv_eq hq.1]; rfl)]
  simp [pack,Finset.mul_sum]

omit [IsScalarTower k A.ring R] in
lemma pack_zero : pack b q hq 0 = 0 := by
  simpa using pack_mul b q hq 0 0

lemma qpack (v : Fin n → S) : q (pack b q hq v) = 0 := by
  unfold pack
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h := kerLe e (b i).property
  rw [← resKer] at h
  rw [qsmul q hq, show A.residue (b i).val = 0 from h, zero_smul]

omit [IsScalarTower k A.ring R] in
lemma pack_mem (v : Fin n → S) :
    pack b q hq v ∈ (kernel e).map (algebraMap A.ring R) := by
  apply Submodule.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (b i).property)

lemma pack_surj {r : R} (h : r ∈ (kernel e).map (algebraMap A.ring R)) :
    ∃ v, pack b q hq v = r := by
  have hr : r ∈ kernel e • (⊤ : Submodule A.ring R) := by
    rw [Ideal.smul_top_eq_map]; exact h
  clear h
  refine Submodule.smul_induction_on hr ?_ ?_
  · intro a ha x _
    let z : coeff e := ⟨a,ha⟩
    let y := fun i => (b.repr z i) • x
    refine ⟨fun i => q (y i), ?_⟩
    rw [pack_eq b q hq _ y (fun _ => rfl)]
    have he : ∑ i, (b.repr z i) • (b i).val = a := by
      have hh := congrArg Subtype.val (b.sum_repr z)
      rw [Submodule.coe_sum] at hh
      exact hh
    simp only [y,smul_comm (b _).val, ← smul_assoc, ← Finset.sum_smul, he]
  · rintro x y ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v+w,pack_add b q hq v w⟩


lemma pack_sq (v w : Fin n → S) : pack b q hq v * pack b q hq w = 0 := by
  rw [← pack_mul,qpack b q hq,zero_smul,pack_zero]

omit [IsScalarTower k A.ring R] in
lemma diff_zero (f : markedAut e R) {x : R} (h : q x = 0) : f.val x = x := by
  have hx : x ∈ IsLocalRing.maximalIdeal A.ring • (⊤ : Submodule A.ring R) := by
    rw [Ideal.smul_top_eq_map, ← hq.2]
    exact h
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    rw [map_smul, ← sub_eq_zero, ← smul_sub]
    have hy : f.val y - y ∈ kernel e • (⊤ : Submodule A.ring R) := by
      rw [Ideal.smul_top_eq_map]; exact f.property y
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro i hi t _
      rw [smul_smul,e.killed a ha i hi,zero_smul]
    · intro r s hr hs
      rw [smul_add,hr,hs,add_zero]
  · intro y z hy hz
    rw [map_add,hy,hz]

/-- The difference f − id kills the extended maximal ideal. Its coordinates on the special fibre satisfy Leibniz because products of two errors vanish. -/
lemma exists_delta [Module.Flat A.ring R] (f : markedAut e R) :
    ∃ d : Fin n → Derivation k S S, ∀ x, pack b q hq (fun i => d i (q x)) = f.val x - x := by
  choose v hv using fun s => pack_surj b q hq (f.property (Function.surjInv hq.1 s))
  have h (x : R) : pack b q hq (v (q x)) = f.val x - x := by
    rw [hv]
    have hz := diff_zero q hq f (x := Function.surjInv hq.1 (q x) - x)
      (by rw [map_sub, Function.surjInv_eq hq.1, sub_self])
    rw [map_sub] at hz
    linear_combination hz
  have add (x y : S) : v (x+y) = v x + v y := by
    obtain ⟨x,rfl⟩ := hq.1 x
    obtain ⟨y,rfl⟩ := hq.1 y
    apply pack_inj b q hq
    rw [← map_add,pack_add,h,h,h,map_add]
    abel
  have mul (x y : S) : v (x*y) = x • v y + y • v x := by
    obtain ⟨x,rfl⟩ := hq.1 x
    obtain ⟨y,rfl⟩ := hq.1 y
    apply pack_inj b q hq
    rw [← map_mul,pack_add,pack_mul,pack_mul,h,h,h,map_mul]
    have hz := pack_sq b q hq (v (q x)) (v (q y))
    rw [h,h] at hz
    linear_combination hz
  have scalar (a : k) : v (algebraMap k S a) = 0 := by
    apply pack_inj b q hq
    rw [← q.commutes,h,pack_zero,IsScalarTower.algebraMap_apply k A.ring R,
      f.val.commutes,sub_self]
  have smul (a : k) (x : S) : v (a • x) = a • v x := by
    rw [Algebra.smul_def,mul,scalar,smul_zero,add_zero,algebraMap_smul]
  refine ⟨fun i => { toFun := fun x => v x i
                     map_add' := fun x y => congrFun (add x y) i
                     map_smul' := fun a x => congrFun (smul a x) i
                     map_one_eq_zero' := by simpa using congrFun (scalar 1) i
                     leibniz' := fun x y => congrFun (mul x y) i },h⟩


lemma integrate (d : Fin n → Derivation k S S) :
    ∃ f : markedAut e R, ∀ x, pack b q hq (fun i => d i (q x)) = f.val x - x := by
  let v := fun x : R => fun i => d i (q x)
  let F : R →ₐ[A.ring] R :=
    { toFun := fun x => x + pack b q hq (v x)
      map_zero' := by
        rw [show v 0 = 0 by ext; simp [v],pack_zero,add_zero]
      map_one' := by
        rw [show v 1 = 0 by ext; simp [v],pack_zero,add_zero]
      map_add' := by
        intro x y
        rw [show v (x+y) = v x + v y by ext; simp [v],pack_add]
        abel
      map_mul' := by
        intro x y
        rw [show v (x*y) = q x • v y + q y • v x by ext; simp [v,Derivation.leibniz],
          pack_add,pack_mul,pack_mul,add_mul,mul_add,mul_add,pack_sq,mul_comm _ y]
        ring
      commutes' := by
        intro a
        have ha : q (algebraMap A.ring R a) = algebraMap k S (A.residue a) := by
          simpa [Algebra.smul_def] using qsmul q hq a 1
        rw [show v (algebraMap A.ring R a) = 0 by ext; simp [v,ha],pack_zero,add_zero] }
  have h (x : R) : pack b q hq (v x) = F x - x := (add_sub_cancel_left x _).symm
  have hm (x) : F x - x ∈ (kernel e).map (algebraMap A.ring R) :=
    (h x) ▸ pack_mem b q hq (v x)
  exact ⟨⟨AlgEquiv.ofBijective F (bijEnd _ (kerNil e) F hm),hm⟩,h⟩

lemma pack_ext [Module.Flat A.ring R] {d l : Fin n → Derivation k S S}
    (h : ∀ x, pack b q hq (fun i => d i (q x)) = pack b q hq (fun i => l i (q x))) : d = l := by
  ext i s
  obtain ⟨x,rfl⟩ := hq.1 s
  exact congrFun (pack_inj b q hq (h x)) i

end Coordinates

theorem automorphisms : Specs.GeoVolumeTwo.ArtinLift.automorphisms.{u} := by
  intro k _ A B e n b R S _ _ _ _ _ _ _ q hq
  choose E h using exists_delta b q hq
  have hi : Function.Injective E := by
    intro f g he
    apply Subtype.ext
    ext x
    exact sub_left_inj.mp ((h f x).symm.trans (he ▸ h g x))
  have hs : Function.Surjective E := by
    intro d
    obtain ⟨f,hf⟩ := integrate b q hq d
    exact ⟨f, pack_ext b q hq fun x => (h f x).trans (hf x).symm⟩
  refine ⟨Equiv.ofBijective E ⟨hi,hs⟩,?_,?_⟩
  · intro f x y hy
    rw [← pack_eq b q hq (fun i => E f i (q x)) y hy, h, add_sub_cancel]
  · intro f g l hl
    apply pack_ext b q hq (d := E l) (l := E f + E g)
    intro x
    change pack b q hq (fun i => E l i (q x)) =
      pack b q hq ((fun i => E f i (q x)) + (fun i => E g i (q x)))
    rw [pack_add,h,h,h,hl,AlgEquiv.trans_apply]
    have hf : q (f.val x) = q x := by
      apply sub_eq_zero.mp
      rw [← map_sub,← h,qpack]
    have ht := h g (f.val x)
    rw [hf] at ht
    rw [← h g x,ht]
    abel


theorem natural : Specs.GeoVolumeTwo.ArtinLift.natural.{u} := by
  intro k _ A B e n b R S T U _ _ _ _ _ _ _ _ _ _ _ _ _ _ q p hq hp a c hac f g d l hf hg
  have he (x : R) : a (f.val x) = g.val (a x) ↔
      (fun i => c (d i (q x))) = (fun i => l i (c (q x))) := by
    let y := fun i => Function.surjInv hq.1 (d i (q x))
    let z := fun i => Function.surjInv hp.1 (l i (p (a x)))
    rw [hf x y (fun _ => Function.surjInv_eq hq.1 _),
        hg (a x) z (fun _ => Function.surjInv_eq hp.1 _), map_add, map_sum,
        add_right_inj]
    simp_rw [map_smul]
    rw [← pack_eq b p hp (fun i => c (d i (q x))) (fun i => a (y i))
      (by intro i; rw [hac]; simp [y,Function.surjInv_eq hq.1]),
      ← pack_eq b p hp (fun i => l i (c (q x))) z (by
        intro i; simp [z,Function.surjInv_eq hp.1,hac]), (pack_inj b p hp).eq_iff]
  simp_rw [he]
  constructor
  · intro h i s
    obtain ⟨x,rfl⟩ := hq.1 s
    exact congrFun (h x) i
  · exact fun h x => funext fun i => h i _


open CategoryTheory.Limits Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency false

lemma affinePull {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (I : Y.IdealSheafData) (n : ℕ) (hn : I ^ n = 0) :
    I.comap f ^ n = 0 := by
  let J := (I.ideal ⟨⊤,isAffineOpen_top Y⟩).map f.appTop.hom
  have h : I.comap f ≤ ofIdealTop J := by
    apply le_map_iff_comap_le.mp
    apply le_of_isAffine
    rw [ideal_map_of_isAffineHom]
    change _ ≤ Ideal.comap f.appTop.hom ((ofIdealTop J).ideal ⟨⊤,isAffineOpen_top X⟩)
    simp only [ofIdealTop_ideal]
    simpa [J] using (Ideal.le_comap_map (f := f.appTop.hom)
      (I := I.ideal ⟨⊤,isAffineOpen_top Y⟩))
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (I.comap f).ideal _ ^ n = ⊥
  apply bot_unique
  apply le_trans (Ideal.pow_right_mono (h _) n)
  rw [ofIdealTop_ideal, ← Ideal.map_pow]
  have hj : J ^ n = ⊥ := by
    unfold J
    rw [← Ideal.map_pow]
    change Ideal.map _ ((I ^ n).ideal _) = ⊥
    rw [hn]; exact Ideal.map_bot
  rw [hj,Ideal.map_bot]

/-- On each affine open the same nilpotence exponent works. This avoids any quasi-compactness assumption on the source. -/
lemma nilPull {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) (I : Y.IdealSheafData)
    (hn : IsNilpotent I) : IsNilpotent (I.comap f) := by
  obtain ⟨n,hn⟩ := hn
  refine ⟨n, Scheme.IdealSheafData.ext ?_⟩
  funext U
  let V := U.val
  have : IsAffine V.toScheme := U.property
  have h := affinePull (V.ι ≫ f) I n hn
  rw [comap_comp] at h
  have ht := congrArg (fun L : V.toScheme.IdealSheafData => L.ideal ⟨⊤,isAffineOpen_top _⟩) h
  change ((I.comap f).comap V.ι).ideal _ ^ n = ⊥ at ht
  rw [ideal_comap_of_isOpenImmersion] at ht
  let g := (V.ι.appIso ⊤).inv
  apply_fun Ideal.map g.hom at ht
  rw [Ideal.map_pow, Ideal.map_comap_of_surjective g.hom
    (ConcreteCategory.bijective_of_isIso g).2,Ideal.map_bot] at ht
  change (I.comap f).ideal U ^ n = ⊥
  have hh : (⟨V.ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion V.ι⟩ : X.affineOpens) = U := Subtype.ext V.ι_image_top
  exact Eq.mp (congrArg (fun W : X.affineOpens => (I.comap f).ideal W ^ n = ⊥) hh) ht

lemma pointNil (B : ArtinBase k) : IsNilpotent (closedPoint B).ker := by
  let φ := CommRingCat.ofHom B.residue.toRingHom
  let a := (Scheme.ΓSpecIso (.of B.ring)).hom
  have he : RingHom.ker (Spec.map φ).appTop.hom =
      (RingHom.ker B.residue.toRingHom).comap a.hom := by
    rw [RingHom.comap_ker]
    change _ = RingHom.ker (a ≫ φ).hom
    unfold a
    rw [← Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp]
    exact (RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso _).1).symm
  obtain ⟨n,hn⟩ := maxNil B
  refine ⟨n, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  change ((Spec.map φ).ker.ideal ⟨⊤,isAffineOpen_top _⟩) ^ n = ⊥
  rw [Scheme.ker_of_isAffine,ofIdealTop_ideal,he,resKer,← Ideal.map_pow]
  have hh : (Ideal.comap a.hom (IsLocalRing.maximalIdeal B.ring)) ^ n = ⊥ := by
    apply bot_unique
    intro x hx
    apply (ConcreteCategory.bijective_of_isIso a).1
    have hm := Ideal.mem_map_of_mem a.hom hx
    rw [Ideal.map_pow,Ideal.map_comap_of_surjective a.hom (ConcreteCategory.bijective_of_isIso a).2,hn] at hm
    rw [map_zero]; exact hm
  rw [hh,Ideal.map_bot]

lemma affineThick {X Y Z : Scheme.{u}} [IsAffine Z] (i : X ⟶ Y) [IsClosedImmersion i]
    (f : Y ⟶ Z) (I : Z.IdealSheafData) (h : i.ker = I.comap f) (hn : IsNilpotent I)
    (U : Y.Opens) (ha : IsAffineOpen (i ⁻¹ᵁ U)) : IsAffineOpen U := by
  have ht : IsAffine (pullback U.ι i) :=
    (IsAffine.iff_of_isIso ((pullbackSymmetry U.ι i) ≪≫
      pullbackRestrictIsoRestrict i U).hom).mpr ha
  apply (NilAffine.affine_iff (pullback.fst U.ι i) _).mp ht
  rw [ker_fst_of_isClosedImmersion,h,← comap_comp]
  exact nilPull _ _ hn


lemma chartSmooth (D : SchemeOverRing B.ring) [Smooth D.hom]
    {U : D.left.Opens} (hu : IsAffineOpen U) : (chartMap (B := B) D U).Smooth := by
  have h := D.hom.smooth_appLE (isAffineOpen_top _) hu (by simp)
  exact (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (.of B.ring)).inv.hom)
    (ConcreteCategory.bijective_of_isIso _)).comp h

lemma charts (D : SchemeOverRing B.ring) [Smooth D.hom] [CompactSpace D.left]
    (e : SmallExtension A B) :
    ∃ (n : ℕ) (U : Fin n → D.left.Opens), (⨆ i, U i) = ⊤ ∧
      ∀ i, IsAffineOpen (U i) ∧ (chartMap (B := B) D (U i)).Smooth ∧
        HasLift e (chartMap (B := B) D (U i)) := by
  let C := D.left.affineCover.finiteSubcover
  let : Fintype C.I₀ := Fintype.ofFinite _
  let σ := (Fintype.equivFin C.I₀).symm
  refine ⟨_,fun i => (C.f (σ i)).opensRange,?_,?_⟩
  · exact (σ.surjective.iSup_comp (fun i => (C.f i).opensRange)).trans C.iSup_opensRange
  · intro i
    have : IsAffine (C.X (σ i)) := by
      unfold C
      rw [Scheme.OpenCover.finiteSubcover_X]
      apply Scheme.isAffine_affineCover
    have hu := isAffineOpen_opensRange (C.f (σ i))
    have hs := chartSmooth (B := B) D hu
    exact ⟨hu,hs,liftAffine e _ hs⟩

open private GeoVolumeTwo.NilAffine.surj from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NilAffine

theorem cover : Specs.GeoVolumeTwo.ArtinLift.cover.{u} := by
  intro k _ A B e X _ _ D
  have : Smooth D.space.hom := D.smooth
  have : IsClosedImmersion (closedPoint B) :=
    IsClosedImmersion.spec_of_surjective _ fun x => ⟨algebraMap k _ x, B.residue.commutes x⟩
  let i := D.marking.inv.left ≫ projection D.space (closedPoint B)
  have : IsIso D.marking.inv.left := by infer_instance
  have : IsClosedImmersion i := by
    unfold i projection
    infer_instance
  have hi : i.ker = (closedPoint B).ker.comap D.space.hom := by
    unfold i
    rw [Scheme.Hom.ker_comp_of_isIso]
    exact ker_fst_of_isClosedImmersion _ _
  have hs : Function.Surjective i :=
    GeoVolumeTwo.NilAffine.surj i (by rw [hi]; exact nilPull _ _ (pointNil B))
  have : CompactSpace X.left := by
    rw [← isCompact_univ_iff]
    simpa using QuasiCompact.isCompact_preimage (f := X.hom) _ isOpen_univ isCompact_univ
  have : CompactSpace D.space.left := hs.compactSpace i.continuous
  have : X.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from X.hom]
    infer_instance
  refine ⟨charts D.space e, ?_⟩
  intro U V hu hv
  apply affineThick i D.space.hom _ hi (pointNil B)
  exact (hu.preimage i).inf (hv.preimage i)






open KaehlerDifferential

/-- Étale base change of differentials extends a derivation to each principal open. -/
lemma extendDer {R T : Type u} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
    [Algebra R T] [IsScalarTower k R T] [Algebra.FormallyEtale R T]
    (d : Derivation k R R) :
    ∃ l : Derivation k T T, ∀ x, l (algebraMap R T x) = algebraMap R T (d x) := by
  let L := ((Algebra.linearMap R T).comp d.liftKaehlerDifferential).liftBaseChange T
  let e := tensorKaehlerEquivOfFormallyEtale k R T
  refine ⟨(L.comp e.symm.toLinearMap).compDer (D k T), fun x => ?_⟩
  change L (e.symm (D k T (algebraMap R T x))) = _
  simp [e,L,tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

lemma derivUnique {R T P : Type u} [CommRing R] [CommRing T] [CommRing P]
    [Algebra k T] [Algebra k P] [Algebra R T] (M : Submonoid R) [IsLocalization M T]
    (d : Derivation k T T) (l : Derivation k P P) (r : T →+* P)
    (h : ∀ x, r (d (algebraMap R T x)) = l (r (algebraMap R T x))) (y : T) :
    r (d y) = l (r y) := by
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj M y
  change y * algebraMap R T s.val = algebraMap R T a at ha
  have ht := h a
  rw [← ha, d.leibniz, map_add, map_mul r y, l.leibniz, smul_eq_mul, smul_eq_mul,
      map_mul,map_mul, h, smul_eq_mul,smul_eq_mul, add_right_inj] at ht
  exact ((IsLocalization.map_units T s).map r).mul_left_cancel ht

section Tangent
variable (Y : SchemeOverRing k) {U V W : Y.left.Opens}
attribute [local instance] GeoVolumeTwo.Deformations.sectionAlgebra

lemma resComp (h : V ≤ U) (i : W ≤ V) (s : Γ(Y.left,U)) :
    restrictSection Y i (restrictSection Y h s) = restrictSection Y (i.trans h) s := by
  change (Y.left.presheaf.map (homOfLE h).op ≫ Y.left.presheaf.map (homOfLE i).op).hom s = _
  rw [← Functor.map_comp]
  rfl

lemma principalDer (hu : IsAffineOpen U) (d : Derivation k Γ(Y.left,U) Γ(Y.left,U))
    (f : Γ(Y.left,U)) :
    ∃ l : Derivation k Γ(Y.left,Y.left.basicOpen f) Γ(Y.left,Y.left.basicOpen f),
      ∀ x, l (restrictSection Y (Y.left.basicOpen_le f) x) =
        restrictSection Y (Y.left.basicOpen_le f) (d x) := by
  let T := Γ(Y.left,Y.left.basicOpen f)
  have := hu.isLocalization_basicOpen f
  have : Algebra.FormallyEtale Γ(Y.left,U) T :=
    Algebra.FormallyEtale.of_isLocalization (.powers f)
  have : IsScalarTower k Γ(Y.left,U) T := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact (resComp Y le_top (Y.left.basicOpen_le f)
      (((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop).hom a)).symm
  exact extendDer d


abbrev basics (U V : Y.left.Opens) := {f : Γ(Y.left,U) // Y.left.basicOpen f ≤ V}

lemma basicCover (hu : IsAffineOpen U) (h : V ≤ U) :
    V ≤ ⨆ f : basics Y U V, Y.left.basicOpen f.val := by
  intro x hx
  obtain ⟨f,hf,hx⟩ := hu.exists_basicOpen_le (V := V) ⟨x,hx⟩ (h hx)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f,hf⟩,hx⟩

lemma basicExt (hu : IsAffineOpen U) (h : V ≤ U) {x y : Γ(Y.left,V)}
    (he : ∀ f : basics Y U V, restrictSection Y f.property x =
      restrictSection Y f.property y) : x = y :=
  Y.left.sheaf.eq_of_locally_eq' _ _ (fun f => homOfLE f.property) (basicCover Y hu h) x y he

lemma principalCompat (hu : IsAffineOpen U) (d : Derivation k Γ(Y.left,U) Γ(Y.left,U))
    (l : ∀ f : Γ(Y.left,U), Derivation k Γ(Y.left,Y.left.basicOpen f) Γ(Y.left,Y.left.basicOpen f))
    (hl : ∀ f x, l f (restrictSection Y (Y.left.basicOpen_le f) x) =
        restrictSection Y (Y.left.basicOpen_le f) (d x))
    (f g : Γ(Y.left,U)) (h : Y.left.basicOpen g ≤ Y.left.basicOpen f)
    (x : Γ(Y.left,Y.left.basicOpen f)) :
    restrictSection Y h (l f x) = l g (restrictSection Y h x) := by
  have := hu.isLocalization_basicOpen f
  apply derivUnique (.powers f)
  intro a
  change restrictSection Y h (l f (restrictSection Y (Y.left.basicOpen_le f) a)) =
    l g (restrictSection Y h (restrictSection Y (Y.left.basicOpen_le f) a))
  rw [hl,resComp,resComp,hl]

lemma glueDer (hu : IsAffineOpen U) (d : Derivation k Γ(Y.left,U) Γ(Y.left,U))
    (l : ∀ f : Γ(Y.left,U), Derivation k Γ(Y.left,Y.left.basicOpen f) Γ(Y.left,Y.left.basicOpen f))
    (hl : ∀ f x, l f (restrictSection Y (Y.left.basicOpen_le f) x) =
        restrictSection Y (Y.left.basicOpen_le f) (d x))
    (h : V ≤ U) (x : Γ(Y.left,V)) :
    ∃ y : Γ(Y.left,V), ∀ f : basics Y U V, restrictSection Y f.property y =
      l f.val (restrictSection Y f.property x) := by
  refine (Y.left.sheaf.existsUnique_gluing'
    (fun f : basics Y U V => Y.left.basicOpen f.val) V (fun f => homOfLE f.property)
    (basicCover Y hu h) (fun f => l f.val (restrictSection Y f.property x)) ?_).exists
  intro f g
  suffices ∀ (W : Y.left.Opens) (i : W ≤ Y.left.basicOpen f.val)
      (j : W ≤ Y.left.basicOpen g.val), W = Y.left.basicOpen (f.val*g.val) →
      restrictSection Y i (l f.val (restrictSection Y f.property x)) =
        restrictSection Y j (l g.val (restrictSection Y g.property x)) from
    this _ inf_le_left inf_le_right (Y.left.basicOpen_mul _ _).symm
  rintro W i j rfl
  rw [principalCompat Y hu d l hl _ _ i,principalCompat Y hu d l hl _ _ j,resComp,resComp]


def evalTangent (U : Y.left.Opens) :
    tangentSections Y U →ₗ[k] Derivation k Γ(Y.left,U) Γ(Y.left,U) where
  toFun d := d.val ⟨U,show U ≤ U from le_rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalInj (hu : IsAffineOpen U) : Function.Injective (evalTangent Y U) := by
  intro d l he
  apply Subtype.ext
  funext V
  ext x
  apply basicExt Y hu V.property
  intro f
  rw [d.property _ _ V.property f.property, l.property _ _ V.property f.property]
  let T := Γ(Y.left,Y.left.basicOpen f.val)
  have := hu.isLocalization_basicOpen f.val
  apply derivUnique (.powers f.val) _ _ (RingHom.id T)
  intro a
  have hd := d.property U _ le_rfl (Y.left.basicOpen_le f.val) a
  have hl := l.property U _ le_rfl (Y.left.basicOpen_le f.val) a
  change restrictSection Y _ (evalTangent Y U d a) = _ at hd
  rw [he] at hd
  exact hd.symm.trans hl

/-- Glue the values of the principal-open derivations on each subopen, then check the derivation laws and compatibility on the same basis. -/
lemma evalSurj (hu : IsAffineOpen U) : Function.Surjective (evalTangent Y U) := by
  intro d
  choose l hl using principalDer Y hu d
  choose v hv using fun (V : Y.left.Opens) (h : V ≤ U) => glueDer Y hu d l hl h
  let D : ∀ V : Set.Iic U, Derivation k Γ(Y.left,V.val) Γ(Y.left,V.val) := fun V =>
    { toFun := v V.val V.property
      map_add' := by
        intro x y
        apply basicExt Y hu V.property
        intro f
        rw [hv _ _ _ f,map_add,map_add,map_add,hv _ _ _ f,hv _ _ _ f]
      map_smul' := by
        intro a x
        apply basicExt Y hu V.property
        intro f
        change restrictSection Y _ (v _ _ (a • x)) = restrictSection Y _ (a • v _ _ x)
        rw [hv _ _ _ f,restrict_smul,restrict_smul,hv _ _ _ f]
        exact (l f.val).toLinearMap.map_smul a _
      map_one_eq_zero' := by
        apply basicExt Y hu V.property
        intro f
        change restrictSection Y _ (v _ _ 1) = _
        rw [hv _ _ _ f,map_one,Derivation.map_one_eq_zero,map_zero]
      leibniz' := by
        intro x y
        apply basicExt Y hu V.property
        intro f
        change restrictSection Y _ (v _ _ (x*y)) =
          restrictSection Y _ (x * v _ _ y + y * v _ _ x)
        rw [hv _ _ _ f,map_mul,Derivation.leibniz,map_add,map_mul,map_mul,
          hv _ _ _ f,hv _ _ _ f,smul_eq_mul,smul_eq_mul] }
  have hm : D ∈ tangentSections Y U := by
    intro V W h i x
    apply basicExt Y hu (i.trans h)
    intro f
    change restrictSection Y _ (restrictSection Y i (v V h x)) =
      restrictSection Y _ (v W _ (restrictSection Y i x))
    rw [resComp,hv _ _ _ (⟨f.val,f.property.trans i⟩ : basics Y U V),hv _ _ _ f,resComp]
  refine ⟨⟨D,hm⟩,?_⟩
  ext x
  apply basicExt Y hu le_rfl
  intro f
  exact (hv U le_rfl x f).trans (hl f.val x)

end Tangent


theorem affineTangent : Specs.GeoVolumeTwo.ArtinLift.affineTangent.{u} := by
  intro k _ Y U hu
  let := sectionAlgebra Y U
  let L := LinearEquiv.ofBijective (evalTangent Y U) ⟨evalInj Y hu,evalSurj Y hu⟩
  refine ⟨L,fun _ => rfl,?_⟩
  intro A B e n b
  refine ⟨TensorProduct.equivFinsuppOfBasisRight b ≪≫ₗ
    Finsupp.linearEquivFunOnFinite k (tangentSections Y U) (Fin n) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => L), ?_⟩
  intro d i j
  change L (TensorProduct.equivFinsuppOfBasisRight b (d ⊗ₜ[k] b i) j) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, b.repr_self,
    Finsupp.single_apply]
  split <;> simp_all

end GeoVolumeTwo.ArtinLift


