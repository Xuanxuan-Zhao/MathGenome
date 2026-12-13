import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhLength
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhAffine
import Mathlib.RingTheory.Localization.Module

noncomputable section
namespace GeoVolumeTwo.RhLength
open GeoVolumeTwo.Differential DopDelta RH RhAffine RhAffine.Torus
set_option backward.isDefEq.respectTransparency false
variable {M N : ModD} {B : TorusConnection}

section Euler
open Polynomial
-- Divide the relation by its common power of X in the generic fiber.
lemma relation (v : ℕ → B.V) :
    ∃ (s : Finset ℕ) (p : ℕ → Order.R), (∑ i ∈ s, pol (p i) • v i) = 0 ∧
      ∃ i ∈ s, (p i).coeff 0 ≠ 0 := by
  classical
  let := B.finite
  let : Module Order.R B.V := Module.compHom B.V pol
  let : IsScalarTower Order.R K B.V := IsScalarTower.of_compHom Order.R K B.V
  have dep : ¬ LinearIndependent Order.R v := by
    rw [LinearIndependent.iff_fractionRing Order.R K]
    exact fun h => @_root_.not_finite ℕ _ h.finite
  obtain ⟨s,p,h,i,hi,hp⟩ := not_linearIndependent_iff.mp dep
  change ∑ j ∈ s, pol (p j) • v j = 0 at h
  induction p using WellFounded.induction (measure fun q : ℕ → Order.R => (q i).natDegree).wf with
  | h p ih =>
    by_cases e : ∃ j ∈ s, (p j).coeff 0 ≠ 0
    · exact ⟨s,p,h,e⟩
    push Not at e
    have div (j : ℕ) : ∃ q, j ∈ s → p j = X * q := by
      by_cases hj : j ∈ s
      · obtain ⟨q,hq⟩ := X_dvd_iff.mpr (e j hj)
        exact ⟨q,fun _ => hq⟩
      exact ⟨0,fun k => (hj k).elim⟩
    choose q hq using div
    have ne : q i ≠ 0 := by intro he; apply hp; rw [hq i hi,he,mul_zero]
    have lt : (q i).natDegree < (p i).natDegree := by rw [hq i hi,natDegree_X_mul ne]; omega
    have eq : pol X • (∑ j ∈ s, pol (q j) • v j) = 0 := by
      rw [Finset.smul_sum,← h]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hq j hj,map_mul,mul_smul]
    exact ih q lt ne ((smul_eq_zero.mp eq).resolve_left (pol_ne X_ne_zero))

lemma action_poly (a : Action M B) (p : Order.R) (m : M) :
    a.r (Order.ev p • m) = pol p • a.r m := by
  induction p using Polynomial.induction_on generalizing m with
  | C c => rw [aeval_C,a.c,RatFunc.algebraMap_C]; rfl
  | add p q hp hq => rw [map_add,add_smul,map_add,hp,hq,map_add,add_smul]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,mul_smul,ih,a.coord,map_mul pol _ X,
      RatFunc.algebraMap_X,mul_smul]; rfl

lemma at_zero (p : Order.R) (x : Delta 1) (hx : z • x = 0) :
    Order.ev p • x = p.coeff 0 • x := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C,coeff_C_zero,algebraMap_smul]
  | add p q hp hq => rw [map_add,add_smul,hp,hq,coeff_add,add_smul (p.coeff 0) (q.coeff 0) x]
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,mul_smul,hx,smul_zero,coeff_mul_X_zero,zero_smul ℂ x]

def weight (n : ℕ) : ℂ := -((n : ℂ) + 1)

lemma euler_top (n : ℕ) (x : Delta 1) (hx : z^(n+1) • x = 0) (j : ℕ) :
    z^n • (E^j • x) = weight n ^ j • (z^n • x) := by
  induction j generalizing x with
  | zero => simp only [pow_zero,one_smul,one_smul ℂ (z^n • x)]
  | succ j ih =>
    have step (k : ℕ) : z^k • (E • x) =
        partialZ • (z^(k+1) • x) + weight k • (z^k • x) := by
      rw [← mul_smul partialZ,dz_pow,add_smul,mul_smul ((k : LineD)+1),weight,neg_smul ((k : ℂ)+1) (z^k • x),
        ← algebraMap_smul LineD ((k : ℂ) + 1),map_add,map_natCast,map_one,
        ← sub_eq_add_neg,add_sub_cancel_right,E,← mul_smul,← mul_assoc,pow_succ]
    have h' : z^(n+1) • (E • x) = 0 := by
      rw [step,pow_succ' z (n+1),mul_smul,hx,smul_zero,smul_zero,smul_zero (weight (n+1)) (A := Delta 1),add_zero]
    rw [pow_succ,mul_smul,ih _ h',step,hx,smul_zero,zero_add,pow_succ,mul_smul (weight n ^ j) (weight n) (z^n • x)]

lemma commute_z (n : ℕ) (p : Order.R) : z^n * Order.ev p = Order.ev p * z^n := by
  simpa using congrArg Order.ev (mul_comm (X^n) p)

lemma bounded_image (a : Action M B) (m : M) :
    ∃ k : ℕ, ∀ f : M →ₗ[LineD] Delta 1, z^k • f m = 0 := by
  classical
  obtain ⟨s,p,h,i,hi,hp⟩ := relation (B := B) (fun j => a.r (E^j • m))
  let w := ∑ j ∈ s, Order.ev (p j) • (E^j • m)
  have hw : a.r w = 0 := by simp only [w,map_sum,action_poly]; exact h
  obtain ⟨k,hk⟩ := (a.ker w).mp hw
  let P : Order.R := ∑ j ∈ s, C ((p j).coeff 0) * X^j
  have ne : P ≠ 0 := by
    have e : P.coeff i = (p i).coeff 0 := by
      simp [P,coeff_C_mul,coeff_X_pow,hi]
    intro he
    apply hp
    rw [← e,he,coeff_zero]
  have inj : Function.Injective weight := by
    intro i j hij
    simpa [weight] using hij
  obtain ⟨b,hb⟩ := ((finite_setOfPred_isRoot ne).preimage inj.injOn).bddAbove
  refine ⟨max k (b+1),fun f => ?_⟩
  by_contra bad
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, z^(n+1) • f m = 0 ∧ z^n • f m ≠ 0 := by
    have h0 : f m ≠ 0 := by intro e; exact bad (by rw [e,smul_zero])
    obtain ⟨l,hl⟩ := delta_nil (f m)
    induction l with
    | zero => simp [h0] at hl
    | succ l ih =>
      by_cases e : z^l • f m = 0
      · exact ih e
      exact ⟨l,hl,e⟩
  have up (y : Delta 1) {u v : ℕ} (le : u ≤ v) (hy : z^u • y = 0) : z^v • y = 0 := by
    rw [← Nat.sub_add_cancel le,pow_add,mul_smul,hy,smul_zero]
  have le : max k (b+1) ≤ n := by
    by_contra! e
    exact bad (up _ e hn)
  have eq : z^n • f w = 0 := up _ (le_trans (le_max_left _ _) le)
    (by rw [← map_smul,hk,map_zero])
  have calcEq : z^n • f w = P.eval (weight n) • (z^n • f m) := by
    simp only [w,P,map_sum,map_smul,Finset.smul_sum,eval_finsetSum]
    rw [Finset.sum_smul (R := ℂ) (x := z^n • f m)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← mul_smul,commute_z,mul_smul,euler_top n _ hn,at_zero,
        eval_mul,eval_C,eval_pow,eval_X]
    · exact (mul_smul ((p j).coeff 0) (weight n ^ j) (z^n • f m)).symm
    · rw [smul_comm,← mul_smul,← pow_succ',hn,smul_zero (weight n ^ j) (A := Delta 1)]
  rw [calcEq] at eq
  have root : P.IsRoot (weight n) := (smul_eq_zero.mp eq).resolve_right hn'
  exact (not_lt.mpr (hb (show n ∈ weight ⁻¹' {x | P.IsRoot x} from root)))
    (le_trans (le_max_right _ _) le)
end Euler

def jet (n : ℕ) (m : M) : (M →ₗ[LineD] Delta 1) →ₗ[ℂ] ℂ where
  toFun f := (evDelta 1 (z^n • f m)).coeff 0
  map_add' f g := by rw [LinearMap.add_apply,smul_add,map_add]; rfl
  map_smul' c f := by
    rw [LinearMap.smul_apply,smul_comm,map_smul,MvPolynomial.coeff_smul]; rfl

lemma jet_zero (n : ℕ) (x : Delta 1) (h : z^n • x = 0)
    (e : ∀ i < n, (evDelta 1 (z^i • x)).coeff 0 = 0) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    · rw [pow_succ',mul_smul] at h
      rw [killed _ h,e n (by omega),zero_smul ℂ (vacuum 1)]
    · exact fun i hi => e i (by omega)

lemma finiteHom (a : Action M B) [Module.Finite LineD M] :
    FiniteDimensional ℂ (M →ₗ[LineD] Delta 1) := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := LineD) (M := M)
  choose k hk using fun i => bounded_image a (v i)
  let F : (M →ₗ[LineD] Delta 1) →ₗ[ℂ] ((i : Fin n) → Fin (k i) → ℂ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => jet j.val (v i)
  apply Module.Finite.of_injective F
  apply (injective_iff_map_eq_zero F).mpr
  intro f hf
  apply LinearMap.ext_on hv
  rintro _ ⟨i,rfl⟩
  exact jet_zero _ _ (hk i f) fun j hj => congrFun (congrFun hf i) ⟨j,hj⟩


def vanishing (T : Submodule LineD M) : Submodule ℂ (M →ₗ[LineD] Delta 1) where
  carrier := {f | ∀ x ∈ T, f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg x hx
    rw [LinearMap.add_apply,hf x hx,hg x hx,zero_add]
  smul_mem' := by
    intro c f hf x hx
    rw [LinearMap.smul_apply,hf x hx,smul_zero (A := Delta 1) c]

lemma separate [Module.Finite LineD M] (T : Submodule LineD M)
    (ht : ∀ x : M, ∃ n : ℕ, z^n • x ∈ T)
    (x : M) (hx : ∀ f ∈ vanishing T, f x = 0) : x ∈ T := by
  let Q := ModuleCat.of LineD (M ⧸ T)
  have supp : PointSupported Q := by
    intro y
    obtain ⟨m,rfl⟩ := T.mkQ_surjective y
    obtain ⟨k,hk⟩ := ht m
    exact ⟨k,by rw [← map_smul]; exact (Submodule.Quotient.mk_eq_zero T).mpr hk⟩
  have fin : Module.Finite LineD Q := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  obtain ⟨n,⟨e⟩⟩ := ((torsion Q supp).2.1 fin).2
  apply (Submodule.Quotient.mk_eq_zero T).mp
  change T.mkQ x = 0
  apply e.injective
  rw [map_zero]
  funext i
  let f : M →ₗ[LineD] Delta 1 := (LinearMap.proj i).comp (e.toLinearMap.comp T.mkQ)
  apply hx f
  intro y hy
  have h : T.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hy
  change e (T.mkQ y) i = 0
  rw [h,map_zero]; rfl

def generic (a : Action M B) (P : Submodule LineD M) :=
  genericSpan (localized (subAction a P))

lemma gen_mono (a : Action M B) {P Q : Submodule LineD M} (h : P ≤ Q) :
    generic a P ≤ generic a Q := by
  apply Submodule.span_mono
  rintro v ⟨n,x,hx⟩
  exact ⟨n,⟨x.val,h x.property⟩,hx⟩

lemma in_smaller (a : Action M B) {P Q : Submodule LineD M} (h : generic a P ≤ generic a Q)
    (x : M) (hx : x ∈ P) : ∃ n : ℕ, z^n • x ∈ Q := by
  have mem : a.r x ∈ generic a P :=
    Submodule.subset_span (image_mem (subAction a P) ⟨x,hx⟩)
  obtain ⟨n,y,hy⟩ := (frac_iff (subAction a Q) _ (a.mem x)).mp (h mem)
  change a.r y.val = _ at hy
  obtain ⟨k,hk⟩ := (a.ker (z^n • x - y.val)).mp (by rw [map_sub,rpow,hy,sub_self])
  rw [smul_sub,sub_eq_zero] at hk
  exact ⟨k+n,by rw [pow_add,mul_smul,hk]; exact Q.smul_mem _ y.property⟩

theorem length : Specs.GeoVolumeTwo.RhLength.length := by
  rintro M B fin ⟨r,hc,hz,hd,hm,hk,_⟩
  let a : Action M B := ⟨r,hc,hz,hd,hm,hk⟩
  let : IsNoetherianRing LineD := noetherian
  refine ⟨finiteHom a,isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,?_⟩⟩
  apply monotone_stabilizes_iff_artinian.mp
  intro f
  let S : ℕ → Submodule LineD M := fun i => f i
  have anti : Antitone S := fun _ _ h => f.monotone h
  let := B.finite
  obtain ⟨d,hd⟩ := IsArtinian.monotone_stabilizes (R := K) (M := B.V)
    ⟨fun i => generic a (S i), fun _ _ h => gen_mono a (anti h)⟩
  change ∀ j, d ≤ j → generic a (S d) = generic a (S j) at hd
  let P := ModuleCat.of LineD (S d)
  let T : ℕ → Submodule LineD P := fun i => (S i).comap (S d).subtype
  let : Module.Finite LineD P := inferInstanceAs (Module.Finite LineD (S d))
  let : FiniteDimensional ℂ (P →ₗ[LineD] Delta 1) := finiteHom (subAction a (S d))
  obtain ⟨u,hu⟩ := (monotone_stabilizes_iff_noetherian (R := ℂ)
    (M := P →ₗ[LineD] Delta 1)).mpr inferInstance
      ⟨fun i => vanishing (T i),fun _ _ h g hg x hx => hg x (anti h hx)⟩
  change ∀ j, u ≤ j → vanishing (T u) = vanishing (T j) at hu
  let b := max d u
  refine ⟨b,fun j hj => ?_⟩
  change S b = S j
  apply le_antisymm _ (anti hj)
  intro x hx
  let y : P := ⟨x,anti (le_max_left _ _) hx⟩
  have hj' := le_trans (le_max_left d u) hj
  apply separate (M := P) (T j) _ y
  · intro g hg
    rw [← hu j (le_trans (le_max_right _ _) hj),hu b (le_max_right _ _)] at hg
    exact hg y hx
  · intro v
    exact in_smaller a (hd j hj').le v.val v.property

def preimage (a : Action M B) (U : Submodule K B.V)
    (stable : ∀ v ∈ U, B.nabla v ∈ U) : Submodule LineD M where
  carrier := {x | a.r x ∈ U}
  zero_mem' := by change a.r 0 ∈ U; rw [map_zero]; exact U.zero_mem
  add_mem' := by
    intro x y hx hy
    change a.r (x+y) ∈ U
    rw [map_add]
    exact U.add_mem hx hy
  smul_mem' := by
    intro t x hx
    change a.r x ∈ U at hx
    change a.r (t • x) ∈ U
    obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel 1) t
    induction w using FreeAlgebra.induction generalizing x with
    | grade0 c => rw [AlgHom.commutes,a.c]; exact U.smul_mem _ hx
    | grade1 i =>
      cases i with
      | inl j =>
        rw [Subsingleton.elim j 0]
        change a.r (z • x) ∈ U
        rw [a.coord]; exact U.smul_mem _ hx
      | inr j =>
        rw [Subsingleton.elim j 0]
        change a.r (partialZ • x) ∈ U
        rw [a.d]; exact stable _ hx
    | mul s t hs ht => rw [map_mul,mul_smul]; exact hs (ht hx)
    | add s t hs ht => rw [map_add,add_smul,map_add]; exact U.add_mem (hs hx) (ht hx)

def full (a : Action M B) : Prop :=
  ∀ v ∈ B.sections, ∃ n : ℕ, Z ^ n • v ∈ Set.range a.r

lemma represent (a : Action M B) (ha : full a) (v : B.V) :
    ∃ t : K, t ≠ 0 ∧ ∃ x, a.r x = t • v := by
  obtain ⟨n,s,hs,mem⟩ := B.bundle
  have h : v ∈ genericSpan (localized a) := by
    apply (show Submodule.span K (Set.range s) ≤ genericSpan (localized a) from ?_)
    · rw [hs]; trivial
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    apply ha
    exact (mem _).mpr ((sets_eq s _).mp (Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨p,hp,k,x,hx⟩ := Torus.clear (localized a) v h
  exact ⟨Z^k * pol p,mul_ne_zero (pow_ne_zero _ Zne) (pol_ne hp),x,by rw [mul_smul]; exact hx⟩

lemma simple (a : Action M B) (ha : full a) [IsSimpleModule LineD M] [Nontrivial B.V] :
    MinimalExtension M B ∧ SimpleConnection B := by
  let := (isSimpleModule_iff LineD M).mp ‹_›
  obtain ⟨v,hv⟩ := exists_ne (0 : B.V)
  obtain ⟨t,ht,x,hx⟩ := represent a ha v
  have nx : a.r x ≠ 0 := hx.symm ▸ smul_ne_zero ht hv
  refine ⟨⟨⟨a.r,a.c,a.coord,a.d,a.mem,a.ker,ha⟩,?_,?_⟩,inferInstance,?_⟩
  · intro P h
    rcases IsSimpleOrder.eq_bot_or_eq_top P with e|e
    · exact e
    exact (nx ((a.ker x).mpr (h x (by rw [e]; trivial)))).elim
  · intro P h
    rcases IsSimpleOrder.eq_bot_or_eq_top P with e|e
    · obtain ⟨n,hn⟩ := h x
      rw [e,Submodule.mem_bot] at hn
      exact (nx ((a.ker x).mpr ⟨n,hn⟩)).elim
    exact e
  · intro U hu
    rcases IsSimpleOrder.eq_bot_or_eq_top (preimage a U hu) with e|e
    · left
      apply eq_bot_iff.mpr
      intro w hw
      obtain ⟨c,hc,m,hm⟩ := represent a ha w
      have h : m ∈ preimage a U hu := show a.r m ∈ U from hm.symm ▸ U.smul_mem c hw
      rw [e,Submodule.mem_bot] at h
      rw [h,map_zero] at hm
      exact (smul_eq_zero.mp hm.symm).resolve_left hc
    · right
      apply top_le_iff.mp
      intro w _
      obtain ⟨c,hc,m,hm⟩ := represent a ha w
      have h : a.r m ∈ U := show m ∈ preimage a U hu by rw [e]; trivial
      have h' := U.smul_mem c⁻¹ h
      rwa [hm,inv_smul_smul₀ hc] at h'

theorem factors : Specs.GeoVolumeTwo.RhLength.factors := by
  rintro M C h S ⟨hs,N,f,hf⟩
  refine ⟨subquotients M C h N S f hf,?_⟩
  rintro B ⟨r,c,u,d,m,k,l⟩ nt
  exact simple (M := S) (B := B) ⟨r,c,u,d,m,k⟩ l

lemma embed (a : Action M B) (h : MinimalExtension M B) : Function.Injective a.r := by
  let U := preimage a ⊥ (fun v hv => by
    rw [Submodule.mem_bot] at hv
    rw [hv,map_zero]; exact Submodule.zero_mem _)
  have hu : U = ⊥ := h.2.1 U fun x hx => (a.ker x).mp hx
  apply (injective_iff_map_eq_zero a.r).mpr
  intro x hx
  have hx' : x ∈ U := hx
  rwa [hu,Submodule.mem_bot] at hx'

lemma compatible (a : Action M B) (b : Action N B) (t : LineD) :
    ∀ x y, a.r x = b.r y → a.r (t • x) = b.r (t • y) := by
  obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel 1) t
  induction w using FreeAlgebra.induction with
  | grade0 c => intro x y h; rw [AlgHom.commutes,a.c,b.c,h]
  | grade1 i =>
    intro x y h
    cases i with
    | inl j =>
      rw [Subsingleton.elim j 0]
      change a.r (z • x) = b.r (z • y)
      rw [a.coord,b.coord,h]
    | inr j =>
      rw [Subsingleton.elim j 0]
      change a.r (partialZ • x) = b.r (partialZ • y)
      rw [a.d,b.d,h]
  | mul s t hs ht =>
    intro x y h
    rw [map_mul,mul_smul,mul_smul]
    exact hs _ _ (ht x y h)
  | add s t hs ht =>
    intro x y h
    rw [map_add,add_smul,add_smul,map_add,map_add,hs x y h,ht x y h]

lemma overlap (a : Action M B) (b : Action N B) (h : MinimalExtension M B)
    (hb : full b) (x : M) : ∃ y, b.r y = a.r x := by
  let U : Submodule LineD M := {
    carrier := {m | ∃ y, b.r y = a.r m}
    zero_mem' := ⟨0,by rw [map_zero,map_zero]⟩
    add_mem' := by
      rintro m n ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v,by rw [map_add,map_add,hu,hv]⟩
    smul_mem' := by
      rintro t m ⟨y,hy⟩
      exact ⟨t • y,compatible b a t y m hy⟩ }
  have hu : U = ⊤ := by
    apply h.2.2
    intro m
    obtain ⟨k,y,hy⟩ := hb _ (a.mem m)
    exact ⟨k,y,hy.trans (rpow a m k).symm⟩
  exact show x ∈ U by rw [hu]; trivial

theorem uniqueness : Specs.GeoVolumeTwo.RhLength.uniqueness := by
  rintro M N B hm hn f g ⟨fc,fz,fd,fm,fk,fl⟩ ⟨gc,gz,gd,gm,gk,gl⟩
  let a : Action M B := ⟨f,fc,fz,fd,fm,fk⟩
  let b : Action N B := ⟨g,gc,gz,gd,gm,gk⟩
  have ia := embed a hm
  have ib := embed b hn
  choose u hu using overlap a b hm gl
  let F : M →ₗ[LineD] N := {
    toFun := u
    map_add' := fun x y => ib (by rw [hu,map_add,map_add,hu,hu])
    map_smul' := by
      intro t x
      apply ib
      rw [hu,RingHom.id_apply]
      exact compatible a b t _ _ (hu x).symm }
  have bij : Function.Bijective F := by
    constructor
    · intro x y e
      exact ia ((hu x).symm.trans ((congrArg b.r e).trans (hu y)))
    · intro y
      obtain ⟨x,hx⟩ := overlap b a hn fl y
      exact ⟨x,ib ((hu x).trans hx)⟩
  refine ⟨LinearEquiv.ofBijective F bij,hu,?_⟩
  intro e he
  apply LinearEquiv.ext
  intro x
  exact ib ((he x).trans (hu x).symm)

end GeoVolumeTwo.RhLength
