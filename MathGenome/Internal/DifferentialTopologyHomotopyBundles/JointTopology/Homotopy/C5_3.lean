import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Algebra.Module.ZMod
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBChange
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.CohomologyPairs P202Specs.SingularChains
open JointTopology.Homotopy.HLocalData.Spec
universe u v w
namespace JointTopology.Homotopy.C5_3
set_option backward.isDefEq.respectTransparency false

theorem modules : Spec.modules.{u,v,w} := by
  intro R _ X Y f h M _ _ n
  exact ((HBChange.comparison R f h).2 M n).1

section
variable {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{w} R) ℤ}
  (g : K ⟶ L) {i j k l : ℤ}

private lemma bdy (C : CochainComplex (ModuleCat.{w} R) ℤ) (h : i+1 = j)
    (a : C.cycles j) :
    C.homologyπ j a = 0 ↔ ∃ x, C.d i j x = C.iCycles j a := by
  let S := ShortComplex.mk _ _ (C.toCycles_comp_homologyπ i j)
  have he := S.exact_of_g_is_cokernel
    (C.homologyIsCokernel i j ((ComplexShape.up ℤ).prev_eq' h))
  constructor
  · intro ha
    obtain ⟨x,hx⟩ := (S.moduleCat_exact_iff.mp he) a ha
    change C.toCycles i j x = a at hx
    exact ⟨x, by rw [← hx, ← ModuleCat.comp_apply, toCycles_i]⟩
  · rintro ⟨x,hx⟩
    have heq : C.toCycles i j x = a := by
      apply (ModuleCat.mono_iff_injective (C.iCycles j)).mp inferInstance
      rw [← ModuleCat.comp_apply, toCycles_i, hx]
    rw [← heq, ← ModuleCat.comp_apply, toCycles_comp_homologyπ]
    rfl

private lemma cyc (C : CochainComplex (ModuleCat.{w} R) ℤ) (h : i+1 = j)
    (x : C.X i) (hx : C.d i j x = 0) : ∃ a, C.iCycles i a = x :=
  ⟨C.cyclesMk x j ((ComplexShape.up ℤ).next_eq' h) hx, C.i_cyclesMk x j _ hx⟩

private lemma dz (C : CochainComplex (ModuleCat.{w} R) ℤ) (a : C.cycles i) (j : ℤ) :
    C.d i j (C.iCycles i a) = 0 := by
  rw [← ModuleCat.comp_apply, iCycles_d]; rfl

private lemma cm (a : K.cycles i) :
    L.iCycles i (cyclesMap g i a) = g.f i (K.iCycles i a) := by
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]

private lemma hm (a : K.cycles i) :
    L.homologyπ i (cyclesMap g i a) = homologyMap g i (K.homologyπ i a) := by
  rw [← ModuleCat.comp_apply, ← homologyπ_naturality, ModuleCat.comp_apply]

/- The cone criterion in consecutive cohomological degrees i, j, k, l.
The inputs satisfy da = 0 and g a = db. The outputs satisfy dx = a and g x − dy = b. -/
private def Pairs (i j k l : ℤ) : Prop :=
  ∀ (a : K.X k) (b : L.X j), K.d k l a = 0 → g.f k a = L.d j k b →
    ∃ (x : K.X j) (y : L.X i), K.d j k x = a ∧ g.f j x - L.d i j y = b

private lemma pairs_of_iso (h : ∀ n, IsIso (homologyMap g n))
    (hi : i+1 = j) (hj : j+1 = k) (hk : k+1 = l) : Pairs g i j k l := by
  intro a b ha hb
  obtain ⟨a,rfl⟩ := cyc K hk a ha
  have hz : K.homologyπ k a = 0 := by
    apply (ModuleCat.mono_iff_injective (homologyMap g k)).mp inferInstance
    rw [map_zero, ← hm, bdy L hj, cm]
    exact ⟨b,hb.symm⟩
  obtain ⟨x,hx⟩ := (bdy K hj a).mp hz
  obtain ⟨c,hc⟩ := cyc L hj (b - g.f j x) (by
    rw [map_sub, ← ModuleCat.comp_apply, g.comm, ModuleCat.comp_apply, hx, hb, sub_self])
  obtain ⟨t,ht⟩ := (ModuleCat.epi_iff_surjective (homologyMap g j)).mp inferInstance
    (L.homologyπ j c)
  obtain ⟨s,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).mp inferInstance t
  obtain ⟨y,hy⟩ := (bdy L hi (cyclesMap g j s - c)).mp (by rw [map_sub, hm, ht, sub_self])
  rw [map_sub, cm, hc] at hy
  exact ⟨x + K.iCycles j s,y,by rw [map_add,hx,dz,add_zero],by rw [map_add,hy]; abel⟩

private lemma iso_of_pairs
    (h : ∀ i j k l, i+1 = j → j+1 = k → k+1 = l → Pairs g i j k l)
    (n : ℤ) : IsIso (homologyMap g n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance t
    obtain ⟨b,hb⟩ := (bdy L (show n-1+1=n by omega) (cyclesMap g n a)).mp
      (by rw [hm]; exact ht)
    rw [cm] at hb
    obtain ⟨x,_,hx,_⟩ := h (n-2) (n-1) n _ (by omega) (by omega) rfl _ b (dz K a _) hb.symm
    exact (bdy K (show n-1+1=n by omega) a).mpr ⟨x,hx⟩
  · intro t
    obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance t
    obtain ⟨x,y,hx,hy⟩ := h (n-1) n _ _ (by omega) rfl rfl 0 (L.iCycles n b)
      (map_zero _) (by rw [map_zero,dz])
    obtain ⟨a,rfl⟩ := cyc K rfl x hx
    refine ⟨K.homologyπ n a, ?_⟩
    change homologyMap g n _ = _
    rw [← hm, ← sub_eq_zero, ← map_sub, bdy L (show n-1+1=n by omega),map_sub,cm]
    exact ⟨y, by rw [← hy]; abel⟩
end
section
variable {A B C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module ℤ A] [Module ℤ B] [Module ℤ C]
  (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C)

/- Exactness of the dual of A → B → C at Hom(B,M). -/
private def Solve (M : Type v) [AddCommGroup M] : Prop :=
  ∀ z : B →ₗ[ℤ] M, (∀ a, z (d a) = 0) → ∃ w : C →ₗ[ℤ] M, ∀ b, w (e b) = z b

variable (p : ℕ) [Module.Projective ℤ C]
private abbrev I (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}
private abbrev Q (p : ℕ) (M : Type v) [AddCommGroup M] (n : ℕ) :=
  M ⧸ ((I p)^n • ⊤ : Submodule ℤ M)

/- Lift a primitive along a surjection with kernel killed by p. Projectivity
provides a preliminary lift and the residual cocycle takes values in the kernel. -/
include p in
private lemma step (hd : ∀ a, e (d a) = 0)
    (base : ∀ (U : Type v) [AddCommGroup U], (∀ u : U, p • u = 0) → Solve d e U)
    {M N : Type v} [AddCommGroup M] [AddCommGroup N] (q : M →ₗ[ℤ] N)
    (hq : Function.Surjective q) (hp : ∀ x, q x = 0 → p • x = 0)
    (z : B →ₗ[ℤ] M) (hz : ∀ a, z (d a) = 0)
    (w : C →ₗ[ℤ] N) (hw : ∀ b, w (e b) = q (z b)) :
    ∃ v : C →ₗ[ℤ] M, (∀ b, v (e b) = z b) ∧ q.comp v = w := by
  obtain ⟨t,ht⟩ := Module.projective_lifting_property q w hq
  let r := (z - t.comp e).codRestrict q.ker (by
    intro b
    change q (z b - t (e b)) = 0
    rw [map_sub, show q (t (e b)) = w (e b) from DFunLike.congr_fun ht _, hw, sub_self])
  obtain ⟨s,hs⟩ := base q.ker (fun x => Subtype.ext (hp x x.property)) r (by
    intro a
    apply Subtype.ext
    change z (d a) - t (e (d a)) = 0
    rw [hz, hd, map_zero, sub_zero])
  refine ⟨q.ker.subtype.comp s + t, ?_, ?_⟩
  · intro b
    change (s (e b)).val + t (e b) = z b
    rw [hs]
    exact sub_add_cancel _ _
  · ext c
    change q ((s c).val + t c) = w c
    rw [map_add, show q (s c).val = 0 from (s c).property,zero_add]
    exact DFunLike.congr_fun ht c

private lemma finiteSolve (hd : ∀ a, e (d a) = 0)
    (base : ∀ (U : Type v) [AddCommGroup U], (∀ u : U, p • u = 0) → Solve d e U)
    (n : ℕ) (M : Type v) [AddCommGroup M] (h : ∀ x : M, (p^n) • x = 0) :
    Solve d e M := by
  induction n generalizing M with
  | zero =>
    intro z _
    exact ⟨0, fun b => by simpa using (h (z b)).symm⟩
  | succ n ih =>
    let q : M →ₗ[ℤ] M := p • LinearMap.id
    have hr := ih q.range (by
      rintro ⟨_,x,rfl⟩
      apply Subtype.ext
      change (p^n) • p • x = 0
      rw [← mul_smul, ← pow_succ, h])
    intro z hz
    obtain ⟨w,hw⟩ := hr (q.rangeRestrict.comp z) (by intro a; rw [LinearMap.comp_apply,hz,map_zero])
    obtain ⟨v,hv,_⟩ := step d e p hd base q.rangeRestrict q.surjective_rangeRestrict
      (fun x hx => congrArg Subtype.val hx) z hz w hw
    exact ⟨v,hv⟩

/- Start at the zero quotient and recursively lift compatible primitives.
Integer grading also covers degree zero, where negative chains vanish. -/
private lemma adicSolve (hd : ∀ a, e (d a) = 0)
    (base : ∀ (U : Type v) [AddCommGroup U], (∀ u : U, p • u = 0) → Solve d e U)
    (M : Type v) [AddCommGroup M] : Solve d e (AdicCompletion (I p) M) := by
  intro z hz
  let W (n : ℕ) := {w : C →ₗ[ℤ] Q p M n // ∀ b, w (e b) = (z b).val n}
  have init : W 0 := ⟨0, by
    intro b
    obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ ((z b).val 0)
    rw [← hx]
    symm
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    simp⟩
  have next (n : ℕ) (w : W n) : ∃ v : W (n+1),
      (AdicCompletion.transitionMap (I p) M n.le_succ).comp v.val = w.val := by
    let q := AdicCompletion.transitionMap (I p) M n.le_succ
    have hp : ∀ x, q x = 0 → p • x = 0 := by
      intro x
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      intro hx
      have hm : x ∈ (I p)^n • (⊤ : Submodule ℤ M) :=
        (Submodule.Quotient.mk_eq_zero _).mp hx
      rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) hm
    obtain ⟨v,hv,hq⟩ := step d e p hd base q (Submodule.factor_surjective _) hp
      ((AdicCompletion.eval (I p) M (n+1)).comp z) (by simp [hz]) w.val
      (fun b => (w.property b).trans ((z b).property n.le_succ).symm)
    exact ⟨⟨v,hv⟩,hq⟩
  let w : ∀ n, W n := Nat.rec init (fun n t => (next n t).choose)
  have hw {m n : ℕ} (h : m ≤ n) :
      (AdicCompletion.transitionMap (I p) M h).comp (w n).val = (w m).val := by
    ext c
    symm
    refine Submodule.eq_factor_of_eq_factor_succ
      (p := fun i => (I p)^i • (⊤ : Submodule ℤ M))
      (fun _ _ le => Submodule.smul_mono_left (Ideal.pow_le_pow_right le))
      (fun i => (w i).val c) ?_ h
    intro i
    exact (DFunLike.congr_fun (next i (w i)).choose_spec c).symm
  exact ⟨AdicCompletion.lift (I p) (fun i => (w i).val) hw,
    fun b => AdicCompletion.ext (fun i => (w i).property b)⟩
end

section
variable {R : Type} [CommRing R] {X Y : ChainComplex (ModuleCat.{w} R) ℤ}
  (f : X ⟶ Y) (i j k l : ℤ)

/- Integral or field cone differential (y,x) ↦ (∂y + f x, −∂x). -/
private def D : (Y.X k × X.X j) →ₗ[R] (Y.X j × X.X i) :=
  (((Y.d k j).hom.comp (LinearMap.fst _ _ _) +
    (f.f j).hom.comp (LinearMap.snd _ _ _))).prod
    (-((X.d j i).hom.comp (LinearMap.snd _ _ _)))

private lemma zeroApp {M N : ModuleCat.{w} R} (x : M) : (0 : M ⟶ N) x = 0 := rfl
private lemma DD (a : Y.X l × X.X k) : D f i j k (D f j k l a) = 0 := by
  ext
  · change Y.d k j (Y.d l k a.1 + f.f k a.2) + f.f j (-(X.d k j a.2)) = 0
    rw [map_add,map_neg,← ModuleCat.comp_apply,d_comp_d,zeroApp,
      ← ModuleCat.comp_apply,f.comm,ModuleCat.comp_apply,zero_add,add_neg_cancel]
  · change -(X.d j i (-(X.d k j a.2))) = 0
    rw [map_neg,← ModuleCat.comp_apply,d_comp_d,zeroApp,neg_zero,neg_zero]

private def DualSolve (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ z : (Y.X k × X.X j) →ₗ[R] M, (∀ a, z (D f j k l a) = 0) →
    ∃ w : (Y.X j × X.X i) →ₗ[R] M, ∀ b, w (D f i j k b) = z b

private lemma pair_equiv (M : Type v) [AddCommGroup M] [Module R M] :
    Pairs ((dualComplexFunctor R M (.down ℤ)).map f.op) i j k l ↔ DualSolve f i j k l M := by
  change (∀ (a : Y.X k →ₗ[R] M) (b : X.X j →ₗ[R] M),
    a.comp (Y.d l k).hom = 0 → a.comp (f.f k).hom = b.comp (X.d k j).hom →
    ∃ (x : Y.X j →ₗ[R] M) (y : X.X i →ₗ[R] M),
      x.comp (Y.d k j).hom = a ∧ x.comp (f.f j).hom - y.comp (X.d j i).hom = b) ↔ _
  constructor
  · intro h z hz
    let a := z.comp (LinearMap.inl R _ _)
    let b := z.comp (LinearMap.inr R _ _)
    have he (u : Y.X k) (v : X.X j) : z (u,v) = a u + b v :=
      by simpa [a,b] using (map_add z (u,0) (0,v))
    obtain ⟨x,y,hx,hy⟩ := h a b (by
      ext u
      have eq := hz (u,0)
      change z (Y.d l k u + f.f k 0, -(X.d k j 0)) = 0 at eq
      rw [map_zero,map_zero,add_zero,neg_zero] at eq
      exact eq) (by
      ext v
      have eq := hz (0,v)
      change z (Y.d l k 0 + f.f k v, -(X.d k j v)) = 0 at eq
      rw [map_zero,zero_add,he,map_neg,← sub_eq_add_neg] at eq
      exact sub_eq_zero.mp eq)
    refine ⟨x.coprod y, ?_⟩
    rintro ⟨u,v⟩
    change x (Y.d k j u + f.f j v) + y (-(X.d j i v)) = z (u,v)
    rw [map_add,map_neg,he]
    have hx' : x (Y.d k j u) = a u := DFunLike.congr_fun hx u
    have hy' : x (f.f j v) - y (X.d j i v) = b v := DFunLike.congr_fun hy v
    rw [hx',← hy']; abel
  · intro h a b ha hb
    obtain ⟨w,hw⟩ := h (a.coprod b) (by
      rintro ⟨u,v⟩
      change a (Y.d l k u + f.f k v) + b (-(X.d k j v)) = 0
      rw [map_add,map_neg,show a (Y.d l k u) = 0 from DFunLike.congr_fun ha u,
        show a (f.f k v) = b (X.d k j v) from DFunLike.congr_fun hb v,zero_add,add_neg_cancel])
    refine ⟨w.comp (LinearMap.inl _ _ _),w.comp (LinearMap.inr _ _ _),?_,?_⟩
    · ext u
      have eq := hw (u,0)
      change w (Y.d k j u + f.f j 0, -(X.d j i 0)) = a u + b 0 at eq
      simp only [map_zero,add_zero,neg_zero] at eq
      exact eq
    · ext v
      have eq := hw (0,v)
      change w (Y.d k j 0 + f.f j v, -(X.d j i v)) = a 0 + b v at eq
      rw [map_zero,map_zero,zero_add,zero_add] at eq
      change w (f.f j v,0) - w (0,X.d j i v) = b v
      rw [← map_sub,← eq]
      simp
end

section
variable (R : Type) [CommRing R] (X : TopCat.{w})
private abbrev C := ordinaryComplex R R X
private abbrev F {X Y : TopCat.{w}} (f : X ⟶ Y) : C R X ⟶ C R Y :=
  (ordinaryFunctor R R).map f

private def basis (n : ℕ) : Module.Basis (Simplex X n) R ((C R X).X n) :=
  Finsupp.basisSingleOne.map (ordinaryNonnegativeIso R R X n).toLinearEquiv.symm

private lemma gen (n : ℕ) (s : Simplex X n) :
    basis R X n s = (ordinaryNonnegativeIso R R X n).inv (Finsupp.single s 1) := by
  rw [basis, Module.Basis.map_apply,Finsupp.coe_basisSingleOne]; rfl

private lemma gen_d (n : ℕ) (s : Simplex X (n+1)) :
    (C R X).d ↑(n+1) ↑n (basis R X (n+1) s) =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • basis R X n (face i s) := by
  rw [gen]
  apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso R R X n).hom).mp inferInstance
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,P202.SingularChains.ordinary_boundary,
    map_sum]
  change boundary R R X n (Finsupp.single s 1) = _
  rw [P202.SingularChains.boundary_single]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,gen,← ModuleCat.comp_apply,Iso.inv_hom_id]
  rfl

private lemma gen_f {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) (s : Simplex X n) :
    (F R f).f n (basis R X n s) =
      basis R Y n ((TopCat.toSSet.map f).app _ s) := by
  have he : (F R f).f n = (ordinaryNonnegativeIso R R X n).hom ≫
      (chainMap R R f).f n ≫ (ordinaryNonnegativeIso R R Y n).inv :=
    extendMap_f (chainMap R R f) (degreeEmbedding 0)
      (i := n) (i' := (n : ℤ)) (by change (0:ℤ) + n = n; omega)
  rw [he, gen, gen, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc,ModuleCat.comp_apply]
  congr 1
  exact Finsupp.mapDomain_single

private lemma neg (n : ℤ) (hn : n < 0) : Subsingleton ((C R X).X n) :=
  ModuleCat.subsingleton_of_isZero (P202.SingularChains.ordinary_negative_chains R R X n hn)

private lemma free (n : ℤ) : Module.Free R ((C R X).X n) := by
  cases n with
  | ofNat m => exact Module.Free.of_basis (basis R X m)
  | negSucc m =>
    let := neg R X (.negSucc m) (by omega)
    infer_instance

variable (p : ℕ)
/- Reduce integral simplex coefficients modulo p, using the ordinary chain basis. -/
private def red (n : ℤ) : (C ℤ X).X n →ₗ[ℤ] (C (ZMod p) X).X n :=
  match n with
  | .ofNat m => (basis ℤ X m).constr ℤ (basis (ZMod p) X m)
  | .negSucc _ => 0

private lemma red_gen (n : ℕ) (s : Simplex X n) :
    red X p n (basis ℤ X n s) = basis (ZMod p) X n s :=
  (basis ℤ X n).constr_basis ℤ (basis (ZMod p) X n) s

private lemma surj (n : ℤ) : Function.Surjective (red X p n) := by
  intro x
  cases n with
  | negSucc m =>
    let := neg (ZMod p) X (.negSucc m) (by omega)
    exact ⟨0, Subsingleton.elim _ _⟩
  | ofNat m =>
    let b := basis (ZMod p) X m
    let t := b.repr x
    refine ⟨∑ s ∈ t.support, ((t s).cast : ℤ) • basis ℤ X m s, ?_⟩
    have h := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
    rw [map_sum, ← h]
    exact Finset.sum_congr rfl fun s _ => by
      rw [map_zsmul]
      change ((t s).cast : ℤ) • red X p (m : ℤ) (basis ℤ X m s) = t s • basis (ZMod p) X m s
      rw [red_gen,← Int.cast_smul_eq_zsmul (ZMod p), ZMod.intCast_zmod_cast]

private lemma descend (n : ℤ) {M : Type v} [AddCommGroup M] [Module (ZMod p) M]
    (z : (C ℤ X).X n →ₗ[ℤ] M) :
    ∃ w : (C (ZMod p) X).X n →ₗ[ZMod p] M, ∀ x, w (red X p n x) = z x := by
  cases n with
  | negSucc m =>
    let := neg ℤ X (.negSucc m) (by omega)
    exact ⟨0,fun x => by rw [Subsingleton.elim x 0,map_zero z]; rfl⟩
  | ofNat m =>
    let w := (basis (ZMod p) X m).constr (ZMod p) (fun s => z (basis ℤ X m s))
    have h : (w.restrictScalars ℤ).comp (red X p m) = z := by
      apply (basis ℤ X m).ext
      intro s
      rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,red_gen]
      exact Module.Basis.constr_basis _ _ _ _
    exact ⟨w,DFunLike.congr_fun h⟩

private lemma red_d (i j : ℤ) (h : i+1=j) (x : (C ℤ X).X j) :
    red X p i ((C ℤ X).d j i x) = (C (ZMod p) X).d j i (red X p j x) := by
  by_cases hi : i < 0
  · exact (neg (ZMod p) X i hi).elim _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  have hj : j = ↑(n+1) := by omega
  subst j
  suffices (red X p ↑n).comp ((C ℤ X).d ↑(n+1) ↑n).hom =
      (((C (ZMod p) X).d ↑(n+1) ↑n).hom.restrictScalars ℤ).comp (red X p ↑(n+1)) from
    DFunLike.congr_fun this x
  apply (basis ℤ X (n+1)).ext
  intro s
  change red X p ↑n ((C ℤ X).d ↑(n+1) ↑n (basis ℤ X (n+1) s)) =
    (C (ZMod p) X).d ↑(n+1) ↑n (red X p ↑(n+1) (basis ℤ X (n+1) s))
  rw [red_gen, gen_d, gen_d,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul,red_gen]

variable {X Y : TopCat.{w}} (f : X ⟶ Y)
private lemma red_f (i : ℤ) (x : (C ℤ X).X i) :
    red Y p i ((F ℤ f).f i x) = (F (ZMod p) f).f i (red X p i x) := by
  by_cases hi : i < 0
  · exact (neg (ZMod p) Y i hi).elim _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  suffices (red Y p n).comp ((F ℤ f).f n).hom =
      (((F (ZMod p) f).f n).hom.restrictScalars ℤ).comp (red X p n) from
    DFunLike.congr_fun this x
  apply (basis ℤ X n).ext
  intro s
  change red Y p ↑n ((F ℤ f).f n (basis ℤ X n s)) =
    (F (ZMod p) f).f n (red X p ↑n (basis ℤ X n s))
  rw [red_gen,gen_f,gen_f,red_gen]

attribute [local instance 1200] Prod.instModule
private abbrev rho (X Y : TopCat.{w}) (i j : ℤ) :=
  (red Y p j).prodMap (red X p i)

private lemma red_D {i j k : ℤ} (hi : i+1=j) (hj : j+1=k)
    (a : (C ℤ Y).X k × (C ℤ X).X j) :
    rho p X Y i j (D (F ℤ f) i j k a) =
    D (F (ZMod p) f) i j k (rho p X Y j k a) := by
  apply Prod.ext
  · change red Y p j ((C ℤ Y).d k j a.1 + (F ℤ f).f j a.2) = _
    rw [map_add,red_d Y p j k hj,red_f]; rfl
  · change red X p i (-((C ℤ X).d j i a.2)) = _
    rw [map_neg,red_d X p i j hi]; rfl

/- Descend the cocycle through reduction, solve over the field and pull the
primitive back to integral chains. Surjectivity detects the cocycle equation. -/
private lemma integral {i j k l : ℤ} (hi : i+1=j) (hj : j+1=k) (hk : k+1=l)
    (M : Type v) [AddCommGroup M] [Module (ZMod p) M]
    (h : DualSolve (F (ZMod p) f) i j k l M) :
    Solve (D (F ℤ f) j k l) (D (F ℤ f) i j k) M := by
  intro z hz
  obtain ⟨a,ha⟩ := descend Y p k (z.comp (LinearMap.inl _ _ _))
  obtain ⟨b,hb⟩ := descend X p j (z.comp (LinearMap.inr _ _ _))
  have he (t) : (a.coprod b) (rho p X Y j k t) = z t := by
    change a (red Y p k t.1) + b (red X p j t.2) = z t
    rw [ha,hb]
    change z (t.1,0) + z (0,t.2) = z t
    rw [← map_add]; simp
  obtain ⟨w,hw⟩ := h (a.coprod b) (by
    rintro ⟨u,v⟩
    obtain ⟨u,rfl⟩ := surj Y p l u
    obtain ⟨v,rfl⟩ := surj X p k v
    change (a.coprod b) (D (F (ZMod p) f) j k l (rho p X Y k l (u,v))) = 0
    rw [← red_D p f hj hk, he,hz])
  refine ⟨(w.restrictScalars ℤ).comp (rho p X Y i j),fun t => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,red_D p f hi hj,hw,he]
end

section
attribute [local instance 1200] Prod.instModule
variable (p : Nat.Primes) {X Y : TopCat.{w}} (f : X ⟶ Y)
    (h : ∀ n : ℤ, IsIso ((P202Specs.SingularChains.homologyFunctor (primeField p)
      (primeField p) n).map f))

include h in
private lemma base {i j k l : ℤ} (hi : i+1=j) (hj : j+1=k) (hk : k+1=l)
    (M : Type v) [AddCommGroup M] (hp : ∀ x : M, p.val • x = 0) :
    Solve (D (F ℤ f) j k l) (D (F ℤ f) i j k) M := by
  let : Module (ZMod p.val) M := AddCommGroup.zmodModule hp
  apply integral p.val f hi hj hk M
  apply (pair_equiv _ _ _ _ _ _).mp
  exact pairs_of_iso _ (fun n => modules (ZMod p.val) f h M n) hi hj hk

include h in
/- Apply the lifting argument separately to each completed coordinate and use
a uniform exponent for the finite group. -/
private lemma combined {i j k l : ℤ} (hi : i+1=j) (hj : j+1=k) (hk : k+1=l)
    (r : ℕ) (T : Type v) [AddCommGroup T] [Finite T]
    (ht : ∀ t : T, ∃ k : ℕ, (p.val ^ k) • t = 0) :
    DualSolve (F ℤ f) i j k l ((Fin r → padicIntegers p) × T) := by
  let := free ℤ Y j
  let := free ℤ X i
  have ha := adicSolve (D (F ℤ f) j k l) (D (F ℤ f) i j k) p.val
    (DD _ _ _ _ _) (base p f h hi hj hk) ℤ
  choose m hm using ht
  obtain ⟨N,hN⟩ := Finite.exists_le m
  have hb := finiteSolve (D (F ℤ f) j k l) (D (F ℤ f) i j k) p.val
    (DD _ _ _ _ _) (base p f h hi hj hk) N T (by
      intro t
      obtain ⟨a,he⟩ := Nat.exists_eq_add_of_le (hN t)
      rw [he,pow_add,mul_comm,mul_smul,hm,smul_zero])
  intro z hz
  have sol (s : Fin r) := ha
    (((LinearMap.proj s).comp (LinearMap.fst ℤ _ _)).comp z)
    (by intro a; rw [LinearMap.comp_apply,hz,map_zero])
  choose u hu using sol
  obtain ⟨v,hv⟩ := hb ((LinearMap.snd ℤ _ _).comp z)
    (by intro a; rw [LinearMap.comp_apply,hz,map_zero])
  exact ⟨(LinearMap.pi u).prod v,fun b => Prod.ext (funext fun s => hu s b) (hv b)⟩
end

theorem complete : Spec.complete.{v,w} := by
  intro p X Y f h r T _ _ ht n
  apply iso_of_pairs ((ordinaryCochainFunctor ℤ ((Fin r → padicIntegers p) × T)).map f.op) _ n
  intro i j k l hi hj hk
  exact (pair_equiv (F ℤ f) i j k l _).mpr (combined p f h hi hj hk r T ht)

end JointTopology.Homotopy.C5_3
