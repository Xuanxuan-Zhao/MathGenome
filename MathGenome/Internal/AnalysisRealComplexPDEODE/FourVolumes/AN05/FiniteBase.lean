import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_PREPARATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GoodDirection
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiniteBase
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open Filter Topology Polynomial
namespace FourVolumes.AN05
namespace Normalization
variable {S A : Type} [CommRing S] [CommRing A] {n d : ℕ}

def Steps (d : ℕ) (T : ℕ → Subring S) (z : Fin n → S) : Prop :=
  ∀ i : Fin n, d ≤ i.val → T i.val ≤ T (i.val+1) ∧ ∃ m : ℕ, 0 < m ∧
    z i ∈ T (i.val+1) ∧ ∀ x ∈ T (i.val+1), ∃ c : ℕ → S,
      (∀ j, c j ∈ T i.val) ∧ x = ∑ j ∈ Finset.range m, c j * z i ^ j

variable {T : ℕ → Subring S} {z : Fin n → S}

lemma Steps.finite (h : Steps d T z) (le : d ≤ n) (f : A →+* S)
    (hd : T d = f.range) (hn : T n = ⊤) : f.Finite := by
  classical
  let := f.toAlgebra
  have aux (k : ℕ) (hk : d ≤ k) (kn : k ≤ n) :
      ∃ s : Finset S, ∀ x ∈ T k, x ∈ Submodule.span A (s : Set S) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [hd]
      refine ⟨{1}, ?_⟩
      rintro _ ⟨a,rfl⟩
      have ha : a • (1 : S) = f a := by rw [Algebra.smul_def, mul_one]; rfl
      rw [← ha]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    | succ k hk ih =>
      obtain ⟨s,hs⟩ := ih (by omega)
      let i : Fin n := ⟨k,kn⟩
      obtain ⟨_,m,_,_,H⟩ := h i hk
      let t := (s ×ˢ Finset.range m).image (fun p => p.1 * z i ^ p.2)
      refine ⟨t, fun x hx => ?_⟩
      obtain ⟨c,hc,rfl⟩ := H x hx
      apply Submodule.sum_mem
      intro j hj
      have hy := hs _ (hc j)
      generalize c j = y at hy ⊢
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_image.mpr
          ⟨(y,j), Finset.mem_product.mpr ⟨hy,hj⟩, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy
  obtain ⟨s,hs⟩ := aux n le le_rfl
  exact Module.Finite.of_fg_top ⟨s,eq_top_iff.mpr fun x _ => hs x (by rw [hn]; trivial)⟩

lemma Steps.generate (h : Steps d T z) (le : d ≤ n) (hn : T n = ⊤)
    {L : Type} [Field L] (g : S →+* L) (F : Subfield L)
    (hd : ∀ x ∈ T d, g x ∈ F) (hz : ∀ i, d ≤ i.val → g (z i) ∈ F) :
    ∀ x, g x ∈ F := by
  have aux (k : ℕ) (hk : d ≤ k) (kn : k ≤ n) : ∀ x ∈ T k, g x ∈ F := by
    induction k, hk using Nat.le_induction with
    | base => exact hd
    | succ k hk ih =>
      let i : Fin n := ⟨k,kn⟩
      obtain ⟨_,m,_,_,H⟩ := h i hk
      intro x hx
      obtain ⟨c,hc,rfl⟩ := H x hx
      rw [map_sum]
      apply F.sum_mem
      intro j _
      rw [map_mul,map_pow]
      exact F.mul_mem (ih (by omega) _ (hc j)) (F.pow_mem (hz i hk) _)
  exact fun x => aux n le le_rfl x (by rw [hn]; trivial)

structure Chart (n d : ℕ) where
  le : d ≤ n
  coords : Cn n ≃ₗ[ℂ] Cn n
  z : Fin n → Rn n
  z_eq : ∀ i, (z i).val = ((fun x => coords x i) : Germ (𝓝 (0 : Cn n)) ℂ)
  pull : Rn d →+* Rn n
  pull_eq : ∀ (b : Rn d) (f : Cn d → ℂ),
    b.val = (f : Germ (𝓝 (0 : Cn d)) ℂ) →
    (pull b).val = ((fun x => f (fun j => coords x (Fin.castLE le j))) :
      Germ (𝓝 (0 : Cn n)) ℂ)

def standard (n : ℕ) : Chart n n where
  le := le_rfl
  coords := LinearEquiv.refl ℂ _
  z := coordinateGerm
  z_eq _ := rfl
  pull := RingHom.id _
  pull_eq _ _ e := e

def extend (u : Cn n ≃ₗ[ℂ] Cn n) : Cn (n+1) ≃ₗ[ℂ] Cn (n+1) where
  toFun x := Fin.snoc (u (fun j => x j.castSucc)) (x (Fin.last n))
  invFun x := Fin.snoc (u.symm (fun j => x j.castSucc)) (x (Fin.last n))
  left_inv x := by ext i; induction i using Fin.lastCases <;> simp
  right_inv x := by ext i; induction i using Fin.lastCases <;> simp
  map_add' x y := by
    have e : (fun j : Fin n => (x+y) j.castSucc) =
        (fun j : Fin n => x j.castSucc) + fun j => y j.castSucc := rfl
    rw [e,map_add]
    ext i; induction i using Fin.lastCases <;> simp
  map_smul' a x := by
    have e : (fun j : Fin n => (a • x) j.castSucc) =
        a • (fun j : Fin n => x j.castSucc) := rfl
    rw [e,map_smul]
    ext i; induction i using Fin.lastCases <;> simp


def Pulls (L : Cn n ≃L[ℂ] Cn n) (e : Rn n ≃+* Rn n) : Prop :=
  ∀ (b : Rn n) (f : Cn n → ℂ), (f : Germ (𝓝 (0 : Cn n)) ℂ) = b.val →
    (e b).val = (↑(f ∘ L) : Germ (𝓝 (0 : Cn n)) ℂ)

lemma adjoinRep (b : Rn n) (f : Cn n → ℂ) (h : b.val = (f : Germ (𝓝 (0 : Cn n)) ℂ)) :
    (adjoinLast n b).val = ((fun x : Cn (n+1) => f (fun j => x j.castSucc)) :
      Germ (𝓝 (0 : Cn (n+1))) ℂ) := by
  rcases b with ⟨_,g,_,rfl⟩
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp h).comp_tendsto
    (show Tendsto (fun x : Cn (n+1) => fun j : Fin n => x j.castSucc) (𝓝 0) (𝓝 0) from
      (show Continuous (fun x : Cn (n+1) => fun j : Fin n => x j.castSucc) by fun_prop).tendsto 0))

def enlarge (b : Chart n d) (L : Cn (n+1) ≃L[ℂ] Cn (n+1))
    (e : Rn (n+1) ≃+* Rn (n+1)) (he : Pulls L e) : Chart (n+1) d where
  le := b.le.trans (Nat.le_succ _)
  coords := L.toLinearEquiv.trans (extend b.coords)
  z := Fin.snoc (fun j => e (adjoinLast n (b.z j))) (e (coordinateGerm (Fin.last n)))
  z_eq i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last,he _ (fun x => x (Fin.last n)) rfl]
      simp [extend,Function.comp_def]
    | cast j =>
      rw [Fin.snoc_castSucc,he _ _ (adjoinRep _ _ (b.z_eq j)).symm]
      simp [extend,Function.comp_def]
  pull := e.toRingHom.comp ((adjoinLast n).comp b.pull)
  pull_eq a f h := by
    rw [RingHom.comp_apply,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom,he _ _ (adjoinRep _ _ (b.pull_eq a f h)).symm]
    have eq (j : Fin d) :
        Fin.castLE (b.le.trans (Nat.le_succ _)) j = (Fin.castLE b.le j).castSucc := rfl
    apply congrArg (fun g : Cn (n+1) → ℂ => (g : Germ (𝓝 (0 : Cn (n+1))) ℂ))
    funext x
    apply congrArg f
    funext j
    rw [eq]
    exact (Fin.snoc_castSucc (n := n) (α := fun _ => ℂ) (L x (Fin.last n)) (b.coords (fun i => L x i.castSucc)) _).symm

variable [Nontrivial S]

lemma positiveOrder (r : Rn (n+1) →+* S) (f : Rn (n+1)) (hf : r f = 0)
    (h : RegularInLast f d) : 0 < d := by
  by_contra! hd
  have : d = 0 := by omega
  subst d
  obtain ⟨u,hu,h⟩ := h
  rw [pow_zero,one_mul] at h
  apply (show IsUnit f from (germUnit f).2 ?_).map r |>.ne_zero <;> try exact hf
  rcases f with ⟨_,g,_,rfl⟩
  change g 0 ≠ 0
  change Germ.value u.val ≠ 0 at hu
  rw [← h] at hu
  have H : Fin.snoc (0 : Cn n) ((0 : Cn 1) 0) = (0 : Cn (n+1)) := by
    ext i; induction i using Fin.lastCases <;> simp
  change g (Fin.snoc (0 : Cn n) ((0 : Cn 1) 0)) ≠ 0 at hu
  rwa [H] at hu

omit [Nontrivial S] in
lemma regularize (r : Rn (n+1) →+* S) (hr : ¬ Function.Injective r) :
    ∃ (L : Cn (n+1) ≃L[ℂ] Cn (n+1)) (e : Rn (n+1) ≃+* Rn (n+1)),
      Pulls L e ∧ ∃ (g : Rn (n+1)) (m : ℕ), r (e g) = 0 ∧ RegularInLast g m := by
  rw [injective_iff_map_eq_zero] at hr
  push Not at hr
  obtain ⟨f,hf,hne⟩ := hr
  obtain ⟨L,H⟩ := goodDirection (fun _ : Unit => f) (fun _ => hne)
  obtain ⟨g,hg,m,hm⟩ := H ()
  obtain ⟨e,he⟩ := germChange L.symm L Set.univ Set.univ
    ((holomorphicMapIff isOpen_univ).mpr L.symm.differentiable.differentiableOn)
    ((holomorphicMapIff isOpen_univ).mpr L.differentiable.differentiableOn)
    (Set.mem_univ _) (Set.mem_univ _) (map_zero _) (map_zero _)
    (Eventually.of_forall fun x => L.apply_symm_apply x)
    (Eventually.of_forall fun x => L.symm_apply_apply x)
  refine ⟨L.symm,e,he,g,m,?_,hm⟩
  suffices e g = f by rwa [this]
  obtain ⟨F,_,hF⟩ := f.property
  rw [← hF] at hg
  apply Subtype.ext
  rw [he g (fun x => F (0 + L x)) hg.symm, ← hF]
  simp [Function.comp_def]

lemma lastExpansion (r : Rn (n+1) →+* S) (g : Rn (n+1)) {m : ℕ}
    (hg : r g = 0) (hm : RegularInLast g m) (x : S) (hx : x ∈ r.range) :
    ∃ c : ℕ → S, (∀ j, c j ∈ (r.comp (adjoinLast n)).range) ∧
      x = ∑ j ∈ Finset.range m, c j * r (coordinateGerm (Fin.last n)) ^ j := by
  obtain ⟨a,rfl⟩ := hx
  have hp := positiveOrder r g hg hm
  obtain ⟨⟨q,p⟩,⟨hdeg,ha⟩,_⟩ := (weierstrassPreparation g hp hm).2 a
  change p.degree < _ at hdeg
  have hd : p.natDegree < m := by
    by_cases h : p = 0
    · simpa [h] using hp
    exact (natDegree_lt_iff_degree_lt h).2 hdeg
  refine ⟨fun j => r (adjoinLast n (p.coeff j)), fun j => ⟨_,rfl⟩,?_⟩
  change a = g * q + evalLast n p at ha
  rw [ha,map_add,map_mul,hg,zero_mul,zero_add]
  change r (eval₂ _ _ p) = _
  rw [eval₂_eq_sum_range' _ hd,map_sum]
  simp only [map_mul,map_pow]

lemma normalize (r : Rn n →+* S) :
    ∃ (d : ℕ) (b : Chart n d) (T : ℕ → Subring S),
      (Function.Injective r → d = n ∧ b.coords = LinearEquiv.refl ℂ _) ∧
      Function.Injective (r.comp b.pull) ∧ T d = (r.comp b.pull).range ∧
      T n = r.range ∧ Steps d T (fun i => r (b.z i)) := by
  induction n with
  | zero =>
    have h : Function.Injective r := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra h
      have he : germValue 0 x ≠ 0 := fun e =>
        h (germZeroDim.1 (e.trans (map_zero _).symm))
      exact (((germUnit x).2 he).map r).ne_zero hx
    exact ⟨0,standard _,fun _ => r.range,fun _ => ⟨rfl,rfl⟩,h,rfl,rfl,fun i => i.elim0⟩
  | succ n ih =>
    by_cases hr : Function.Injective r
    · exact ⟨n+1,standard _,fun _ => r.range,fun _ => ⟨rfl,rfl⟩,hr,rfl,rfl,
        fun i h => (Nat.not_le_of_lt i.isLt h).elim⟩
    obtain ⟨L,e,he,g,m,hg,hm⟩ := regularize r hr
    let s := r.comp e.toRingHom
    let t := s.comp (adjoinLast n)
    obtain ⟨d,b,T,_,hi,hd,hn,hT⟩ := ih t
    let U := fun k => if k ≤ n then T k else r.range
    have hu (k) (hk : k ≤ n) : U k = T k := ite_eq_left hk
    have top : U (n+1) = r.range := ite_eq_right (by omega)
    have es : r.range = s.range := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨e.symm a,congrArg r (e.apply_symm_apply a)⟩
      · rintro ⟨a,rfl⟩
        exact ⟨e a,rfl⟩
    refine ⟨d,enlarge b L e he,U,fun h => (hr h).elim,hi,(hu _ b.le).trans hd,top,?_⟩
    intro i
    induction i using Fin.lastCases with
    | cast i =>
      intro h
      simp only [Fin.val_castSucc,hu _ i.isLt.le,hu _ i.isLt, enlarge,Fin.snoc_castSucc]
      exact hT i h
    | last =>
      intro _
      simp only [Fin.val_last,hu n le_rfl,hn,top,es,enlarge,Fin.snoc_last]
      refine ⟨?_,m,positiveOrder s g hg hm,⟨coordinateGerm (Fin.last n),rfl⟩,
        lastExpansion s g hg hm⟩
      rintro _ ⟨x,rfl⟩
      exact ⟨adjoinLast n x,rfl⟩

end Normalization
open Normalization

theorem finiteBase : Expected.finiteBase := by
  intro n P hp
  let r := Ideal.Quotient.mk P
  obtain ⟨d,c,T,h0,hi,hd,hn,hT⟩ := normalize r
  have ht : T n = ⊤ := hn.trans (RingHom.range_eq_top.mpr Ideal.Quotient.mk_surjective)
  let b : ProjectionBase P d :=
    ⟨hp,c.le,c.coords,c.z,c.z_eq,c.pull,c.pull_eq,hi,hT.finite c.le _ hd ht⟩
  refine ⟨d,b,fun h => h0 ((RingHom.injective_iff_ker_eq_bot r).mpr
    (Ideal.mk_ker.trans h)),⟨T,hd,ht,hT⟩,fun i => b.finite.to_isIntegral _,?_⟩
  let j := algebraMap (ProjectionR P) (ProjectionL P)
  have hj : Function.Injective (j.comp (projectionInclusion b)) :=
    (IsFractionRing.injective (ProjectionR P) (ProjectionL P)).comp hi
  let ι : ProjectionK d →+* ProjectionL P := IsFractionRing.lift hj
  have he (x : ProjectionA d) :
      ι (algebraMap (ProjectionA d) (ProjectionK d) x) = j (projectionInclusion b x) :=
    IsFractionRing.lift_algebraMap hj x
  refine ⟨ι,ι.injective,he,?_⟩
  intro F hF hz
  have hmem : ∀ x, j x ∈ F := by
    apply hT.generate c.le ht j F _ hz
    rw [hd]
    rintro _ ⟨a,rfl⟩
    change j (projectionInclusion b a) ∈ F
    rw [← he]
    exact hF _
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨a,v,_,rfl⟩ := IsFractionRing.div_surjective (ProjectionR P) y
  exact F.div_mem (hmem a) (hmem v)

end FourVolumes.AN05
