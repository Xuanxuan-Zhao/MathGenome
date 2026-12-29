import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiberFactors
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_RESULTANT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NewtonCluster
import Mathlib.Algebra.Polynomial.RingDivision

noncomputable section
open Filter Topology Polynomial
open scoped Classical
namespace FourVolumes.AN05.FiberFactors.Proof

abbrev constantGerm := FiberFactors.constantGerm

theorem constantRepresentative : FiberFactors.constantRepresentative := by
  intro n c
  rfl

variable {n : ℕ} {b : Cn n} {V : Set (Cn n)}

private def Represents (b : Cn n) (P : (Rn n)[X]) (W : Cn n → ℂ[X]) : Prop :=
  ∀ j, (P.coeff j).val =
    (fun y : Cn n => (W (y + b)).coeff j : Germ (𝓝 (0 : Cn n)) ℂ)

private lemma localEq (o : IsOpen V) (hb : b ∈ V) {f g : Cn n → ℂ}
    (h : ∀ x ∈ V, f x = g x) :
    (fun y => f (y + b) : Germ (𝓝 (0 : Cn n)) ℂ) =
    (fun y => g (y + b) : Germ (𝓝 (0 : Cn n)) ℂ) := by
  apply Germ.coe_eq.mpr
  have ht : Tendsto (fun y => y + b) (𝓝 (0 : Cn n)) (𝓝 b) := by
    simpa using! (continuous_id.add continuous_const : Continuous (fun y => y + b)).tendsto 0
  exact (ht.eventually (o.eventually_mem hb)).mono fun y hy => h _ hy

private lemma liftFamily (o : IsOpen V) (hb : b ∈ V) (W : Cn n → ℂ[X]) (m : ℕ)
    (hw : ∀ x ∈ V, (W x).Monic ∧ (W x).natDegree = m)
    (hh : ∀ j, HolomorphicOn (fun x => (W x).coeff j) V) :
    ∃ P : (Rn n)[X], Represents b P W ∧ P.Monic ∧ P.natDegree = m ∧
      P.map (germValue 0) = W b := by
  let c (j : ℕ) : Rn n := translateGerm b 0
    ⟨_, fun x => (W x).coeff j, ⟨V,o,hb,hh j⟩,rfl⟩
  have rep (j) : (c j).val =
      (fun y : Cn n => (W (y + b)).coeff j : Germ (𝓝 (0 : Cn n)) ℂ) := by
    change (fun y => (W (y - 0 + b)).coeff j : Germ (𝓝 (0 : Cn n)) ℂ) = _
    simp
  let P := ∑ i ∈ Finset.range (m+1), monomial i (c i)
  have pc (j) : P.coeff j = c j := by
    simp only [P, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    next h =>
      symm
      apply Subtype.ext
      rw [rep]
      exact localEq o hb (f := fun x => (W x).coeff j) (g := fun _ => 0)
        fun x hx => coeff_eq_zero_of_natDegree_lt (by rw [(hw x hx).2]; omega)
  have top : P.coeff m = 1 := by
    rw [pc]
    apply Subtype.ext
    rw [rep]
    exact localEq o hb (f := fun x => (W x).coeff m) (g := fun _ => 1)
      fun x hx => by rw [← (hw x hx).2]; exact (hw x hx).1
  have deg : P.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [top]; exact one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [P, finsetSum_coeff, coeff_monomial, Nat.not_lt.mpr hj]
  refine ⟨P, fun j => by rw [pc, rep], ?_, deg, ?_⟩
  · change P.coeff P.natDegree = 1
    rwa [deg]
  · ext j
    rw [coeff_map, pc]
    change (W (0 - 0 + b)).coeff j = _
    simp

private lemma repProd (S : Finset ℂ) (A : ℂ → (Rn n)[X]) (F : ℂ → Cn n → ℂ[X])
    (h : ∀ a ∈ S, Represents b (A a) (F a)) :
    Represents b (∏ a ∈ S, A a) (fun x => ∏ a ∈ S, F a x) := by
  induction S using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty, coeff_one]
    split <;> rfl
  | @insert a S ha ih =>
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih fun c hc => h c (Finset.mem_insert_of_mem hc)
    intro j
    simp only [Finset.prod_insert ha, coeff_mul]
    change (germRing (0 : Cn n)).subtype _ =
      Germ.coeRingHom (𝓝 (0 : Cn n)) (fun y =>
        ∑ p ∈ Finset.antidiagonal j, (F a (y+b)).coeff p.1 *
          (∏ c ∈ S, F c (y+b)).coeff p.2)
    rw [map_sum]
    let f (p : ℕ × ℕ) (y : Cn n) :=
      (F a (y+b)).coeff p.1 * (∏ c ∈ S, F c (y+b)).coeff p.2
    have e : (fun y => ∑ p ∈ Finset.antidiagonal j, f p y) =
        ∑ p ∈ Finset.antidiagonal j, f p := by
      funext y
      rw [Finset.sum_apply]
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (h₁ p.1) (h₂ p.2)

private lemma shifted {A : (Rn n)[X]} {a : ℂ} {e : ℕ}
    (hm : A.Monic) (hd : A.natDegree = e)
    (hs : A.map (germValue 0) = (X - C a) ^ e) :
    Distinguished (A.comp (X + C (constantGerm n a))) e := by
  refine ⟨hm.comp_X_add_C _, by rw [natDegree_comp, hd, natDegree_X_add_C, mul_one], ?_⟩
  intro j hj
  rw [← coeff_map, map_comp, hs, Polynomial.map_add, map_X, map_C,
    show germValue 0 (constantGerm n a) = a from rfl, pow_comp, sub_comp,
    X_comp, C_comp, add_sub_cancel_right, coeff_X_pow]
  simp [hj.ne]

theorem factorization : FiberFactors.factorization := by
  intro n m V b W o hb _ hw hh
  let S := (W b).roots.toFinset
  obtain ⟨P,hP,mp,dp,_⟩ := liftFamily o hb W m hw hh
  obtain ⟨U,u,bu,_,_,_,_,F,hF,hprod⟩ := NewtonCluster.clusterFactors b W hb o
    (fun x hx => ⟨(hw x hx).1, (hw x hx).2.trans (hw b hb).2.symm⟩) hh
  have lifts (a : ℂ) (ha : a ∈ S) := liftFamily u bu (F a) ((W b).rootMultiplicity a)
    (fun x hx => ⟨((hF a ha).2.2 x hx).1, ((hF a ha).2.2 x hx).2.1⟩) (hF a ha).1
  choose! A hA using lifts
  have spec (a : ℂ) (ha : a ∈ S) :
      (A a).map (germValue 0) = (X - C a) ^ (W b).rootMultiplicity a :=
    (hA a ha).2.2.2.trans (hF a ha).2.1
  refine ⟨P,A,mp,dp,hP,?_,?_,?_⟩
  · have rp := repProd S A F (b := b) fun a ha => (hA a ha).1
    ext j
    refine (hP j).trans (Eq.trans ?_ (rp j).symm)
    exact localEq u bu (f := fun x => (W x).coeff j)
      (g := fun x => (∏ a ∈ S, F a x).coeff j)
      fun x hx => congrArg (fun p : ℂ[X] => p.coeff j) (hprod x hx)
  · intro a ha c hc hac
    apply clusterBezout (hA a ha).2.1
    rw [spec a ha, spec c hc]
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hac).isUnit).pow
  · intro a ha
    obtain ⟨_,ma,da,_⟩ := hA a ha
    refine ⟨?_, ma, da, spec a ha, shifted ma da (spec a ha)⟩
    rw [← count_roots]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)

end FourVolumes.AN05.FiberFactors.Proof
