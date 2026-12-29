import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TaylorRelations
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GermBridge
import MathGenome.Internal.AlgebraCore.P103.Ch07.ArtinRees
import Mathlib.RingTheory.Nakayama

noncomputable section
open Filter Topology FourVolumes.AN05
namespace JointExpansions.AN19
open GermSpec TaylorSpec FiberSeries
namespace Taylor
set_option maxHeartbeats 1000000
variable {n m r s : ℕ}
open MvPolynomial
def ev (n m : ℕ) := eval₂Hom (liftBase n m) (@fiberVar n m)
def wt (a : Fin m →₀ ℕ) : ℤ := ∑ i, (a i : ℤ)

lemma evMono (a : Fin m →₀ ℕ) (x : Rn n) :
    ev n m (monomial a x) = liftBase n m x * ∏ j, fiberVar n j ^ a j := by
  rw [ev, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]

lemma approx (N : ℕ) (u : Rn (n+m)) :
    ∃ p : Poly n m, u - ev n m p ∈ fiberIdeal n m ^ N := by
  choose a ha using slice (n := n) (m := m) u
  refine ⟨∑ β ∈ below m N, monomial (Finsupp.equivFunOnFinite.symm β) (a β), ?_⟩
  apply tail
  intro γ hg
  rw [map_sub,Pi.sub_apply,map_sum,map_sum,Finset.sum_apply]
  simp only [evMono, Finsupp.coe_equivFunOnFinite_symm, term]
  rw [Finset.sum_eq_single_of_mem (rightPart n m γ) (below_mem hg)]
  · rw [ite_eq_left rfl,ha,show Fin.append (leftPart n m γ) (rightPart n m γ) = γ from
      Fin.append_castAdd_natAdd,sub_self]
  · intro β _ ne
    exact ite_eq_right (Ne.symm ne)

open GermSeries in
lemma vanish (N : ℕ) (u : Rn (n+m)) (hu : u ∈ fiberIdeal n m ^ N)
    (γ) (hg : degree n m γ < N) : GermSeries.coeff (n+m) u γ = 0 := by
  induction N generalizing u γ with
  | zero => omega
  | succ N ih =>
    rw [pow_succ] at hu
    obtain ⟨a,ha,rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum
      (fiberIdeal n m ^ N) (@fiberVar n m) u).mp hu
    simp only [Finsupp.sum,smul_eq_mul,map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [fiberVar,GermSeries.coeff_mul]
    split
    · rename_i l
      apply ih _ (ha i)
      have E := degree_add (γ - step (Fin.natAdd n i)) i
      rw [show γ - step (Fin.natAdd n i) + step (Fin.natAdd n i) = γ by
        ext j; exact Nat.sub_add_cancel (l j)] at E
      omega
    · rfl

lemma readCoeff (p : Poly n m) (γ : MultiIndex (n+m)) (a : Fin m →₀ ℕ)
    (h : rightPart n m γ = ⇑a) :
    GermSeries.coeff (n+m) (ev n m p) γ =
    GermSeries.coeff n (p.coeff a) (leftPart n m γ) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum,map_sum,Finset.sum_apply]
  simp only [evMono,term,h]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ ne
    exact ite_eq_right (fun e => ne (Finsupp.ext (congrFun e.symm)))
  · intro ha
    simp [notMem_support_iff.mp ha]

lemma low (p : Poly n m) (N : ℕ) (hp : ev n m p ∈ fiberIdeal n m ^ N)
    (a : Fin m →₀ ℕ) (ha : wt a < N) : p.coeff a = 0 := by
  apply GermSeries.coeff_injective
  rw [map_zero]
  funext α
  have h : rightPart n m (Fin.append α ⇑a) = ⇑a := by funext i; simp [rightPart]
  have e : leftPart n m (Fin.append α ⇑a) = α := by funext i; simp [leftPart]
  have v := readCoeff p _ a h
  rw [e] at v
  rw [← v]
  apply vanish N _ hp
  rw [degree,h]
  unfold wt at ha
  exact_mod_cast ha

def part (d : ℤ) (p : Poly n m) : Poly n m :=
  ∑ a ∈ p.support, monomial a (if wt a = d then p.coeff a else 0)

lemma partCoeff (d : ℤ) (p : Poly n m) (a : Fin m →₀ ℕ) :
    (part d p).coeff a = if wt a = d then p.coeff a else 0 := by
  rw [part,coeff_sum,Finset.sum_eq_single a]
  · simp
  · intro b _ ne; simp [coeff_monomial,ne]
  · intro h; simp [notMem_support_iff.mp h]

lemma partHom (d : ℤ) (p : Poly n m) : Hom d (part d p) := by
  intro a ha
  by_contra h
  exact (mem_support_iff.mp ha) (by rw [partCoeff,ite_eq_right (show wt a ≠ d from h)])

lemma mulPart (p q : Poly n m) (b c d : ℤ) (h : Hom (b-c) p)
    (a : Fin m →₀ ℕ) :
    (p * part (d-b) q).coeff a =
      if wt a = d-c then (p*q).coeff a else 0 := by
  rw [coeff_mul,coeff_mul]
  simp_rw [partCoeff]
  split <;> rename_i he
  · apply Finset.sum_congr rfl
    intro x hx
    by_cases hx0 : p.coeff x.1 = 0
    · simp [hx0]
    have hw : wt x.1 = b-c := h _ (mem_support_iff.mpr hx0)
    have eq : wt x.1 + wt x.2 = wt a := by rw [← Finset.mem_antidiagonal.mp hx]; simp [wt,Finset.sum_add_distrib]
    rw [ite_eq_left (by omega)]
  · apply Finset.sum_eq_zero
    intro x hx
    by_cases hx0 : p.coeff x.1 = 0
    · simp [hx0]
    have hw : wt x.1 = b-c := h _ (mem_support_iff.mpr hx0)
    have eq : wt x.1 + wt x.2 = wt a := by rw [← Finset.mem_antidiagonal.mp hx]; simp [wt,Finset.sum_add_distrib]
    rw [ite_eq_right (by omega),mul_zero]

lemma partRel (b : Fin r → ℤ) (c d : ℤ) (p q : Fin r → Poly n m)
    (h : ∀ j, Hom (b j-c) (p j)) (M : ℕ) (hd : d-c < M)
    (hp : ev n m (∑ j, p j * q j) ∈ fiberIdeal n m ^ M) :
    ∑ j, p j * part (d-b j) (q j) = 0 := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_sum]
  change _ = (0 : Rn n)
  simp only [mulPart _ _ _ _ _ (h _)]
  by_cases e : wt a = d-c
  · simpa only [e,ite_true,coeff_sum] using low _ M hp a (by omega)
  · simp [e]

def degrees (m N : ℕ) (b : Fin r → ℤ) :=
  Finset.univ.biUnion fun j => (below m N).image fun β => (∑ k, (β k : ℤ)) + b j

lemma cut (N : ℕ) (b : Fin r → ℤ) (j : Fin r) (p : Poly n m) :
    ev n m p - ∑ d ∈ degrees m N b, ev n m (part (d-b j) p) ∈ fiberIdeal n m ^ N := by
  apply tail
  intro γ hg
  let a : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (rightPart n m γ)
  have e : rightPart n m γ = ⇑a := by simp [a]
  have hm : wt a + b j ∈ degrees m N b :=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨rightPart n m γ,below_mem hg,by simp [wt,a]⟩⟩
  rw [← map_sum,← map_sub,readCoeff _ _ a e,coeff_sub,coeff_sum,
    Finset.sum_eq_single_of_mem _ hm]
  · simp [partCoeff]
  · intro d _ hd
    rw [partCoeff,ite_eq_right (by omega)]


lemma generate {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (K : Submodule R (Fin r → R)) {P : Type} (f : P → Fin r → R) (G : Set P)
    (hG : ∀ v ∈ G, f v ∈ K)
    (h : ∀ N : ℕ, ∀ u ∈ K, ∃ w ∈ Submodule.span R (f '' G), ∀ j, u j - w j ∈ I ^ N) :
    ∃ S : Finset P, ↑S ⊆ G ∧ K = Submodule.span R (f '' (S : Set P)) := by
  classical
  let H := Submodule.span R (f '' G)
  have hle : H ≤ K := Submodule.span_le.mpr (by rintro _ ⟨v,hv,rfl⟩; exact hG v hv)
  obtain ⟨c,hc⟩ := P103.Ch07.ArtinRees.artin_rees R I (Fin r → R) K
  have kfg : K.FG := isNoetherian_def.mp inferInstance K
  have ke : K = H := by
    refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot kfg hI ?_) hle
    intro u hu
    obtain ⟨w,hw,he⟩ := h (c+1) u hu
    refine Submodule.mem_sup.mpr ⟨w,hw,u-w,?_,by abel⟩
    have ht : u-w ∈ I ^ (c+1) • (⊤ : Submodule R (Fin r → R)) := by
      rw [← Finset.univ_sum_single (u-w)]
      apply Submodule.sum_mem
      intro j _
      have hs := Submodule.smul_mem_smul (he j)
        (show (Pi.single j (1 : R) : Fin r → R) ∈ (⊤ : Submodule R (Fin r → R)) from trivial)
      rw [← Pi.single_smul,smul_eq_mul,mul_one] at hs
      exact hs
    have ht' := Submodule.mem_inf.mpr ⟨ht,K.sub_mem hu (hle hw)⟩
    rw [hc (c+1) (by omega),show c+1-c = 1 by omega,pow_one] at ht'
    exact Submodule.smul_mono le_rfl inf_le_right ht'
  obtain ⟨T,hT,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (f '' G)).mp
    (show H.FG from ke ▸ kfg)
  obtain ⟨S,hS,fin,eq⟩ := T.finite_toSet.exists_subset_finite_image_eq hT
  obtain ⟨S',rfl⟩ := fin.exists_finset_coe
  exact ⟨S',hS,by rw [eq,ke]; exact e⟩

def ker (D : Matrix (Fin s) (Fin r) (Poly n m)) :
    Submodule (Rn (n+m)) (Fin r → Rn (n+m)) where
  carrier := {u | ∀ i, ∑ j, ev n m (D i j) * u j = 0}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro u v hu hv i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hu i,hv i,add_zero]
  smul_mem' := by
    intro a u hu i
    simp only [Pi.smul_apply,smul_eq_mul, mul_left_comm (ev n m _) a, ← Finset.mul_sum,hu i,mul_zero]

def good (b : Fin r → ℤ) (D : Matrix (Fin s) (Fin r) (Poly n m)) :
    Set (Fin r → Poly n m) :=
  {v | (∃ d : ℤ, ∀ j, Hom (d - b j) (v j)) ∧ ∀ i, ∑ j, D i j * v j = 0}

lemma density (b : Fin r → ℤ) (c : Fin s → ℤ) (D : Matrix (Fin s) (Fin r) (Poly n m))
    (h : ∀ i j, Hom (b j - c i) (D i j)) (N : ℕ) (u) (hu : u ∈ ker D) :
    ∃ w ∈ Submodule.span (Rn (n+m)) ((fun v j => ev n m (v j)) '' good b D),
      ∀ j, u j - w j ∈ fiberIdeal n m ^ N := by
  let T := degrees m N b
  let bound := fun d : ℤ => ∑ i, (d - c i).toNat
  let M := N + (∑ d ∈ T, bound d) + 1
  have hM : N ≤ M := by unfold M; omega
  have large (d) (hd : d ∈ T) (i) : d - c i < M := by
    have e : (d - c i).toNat ≤ bound d :=
      Finset.single_le_sum (f := fun i => (d - c i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have e' := Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) hd
    unfold M
    omega
  choose q hq using fun j => approx (n := n) (m := m) M (u j)
  have rem (i) : ev n m (∑ j, D i j * q j) ∈ fiberIdeal n m ^ M := by
    have hz : ∑ j, ev n m (D i j) * u j = 0 := hu i
    rw [map_sum,← sub_zero (∑ j, ev n m (D i j * q j)),← hz,← Finset.sum_sub_distrib]
    apply Ideal.sum_mem
    intro j _
    rw [map_mul,← mul_sub]
    exact Ideal.mul_mem_left _ _ (by simpa using (fiberIdeal n m ^ M).neg_mem (hq j))
  let v := fun d j => part (d - b j) (q j)
  refine ⟨∑ d ∈ T, fun j => ev n m (v d j), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro d hd
    apply Submodule.subset_span
    exact ⟨v d,⟨⟨d,fun j => partHom _ _⟩,
      fun i => partRel b (c i) d (D i) q (h i) M (large d hd i) (rem i)⟩,rfl⟩
  · intro j
    rw [Finset.sum_apply]
    have a := (Ideal.pow_le_pow_right hM : fiberIdeal n m ^ M ≤ fiberIdeal n m ^ N) (hq j)
    simpa only [sub_add_sub_cancel] using (fiberIdeal n m ^ N).add_mem a (cut N b j (q j))

end Taylor
open Taylor
set_option maxHeartbeats 500000

lemma Taylor.finish {n m r s : ℕ} (b : Fin r → ℤ) (c : Fin s → ℤ)
    (D : Matrix (Fin s) (Fin r) (Poly n m)) (hD : ∀ i j, Hom (b j - c i) (D i j)) :
    ∃ S : Finset (Fin r → Poly n m), ↑S ⊆ good b D ∧
    ker D = Submodule.span (Rn (n+m)) ((fun v j => ev n m (v j)) '' (S : Set (Fin r → Poly n m))) := by
  let := (localGerms (n+m)).1
  let := (localGerms (n+m)).2
  have hI : fiberIdeal n m ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top,germMaximal]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change germValue 0 (fiberVar n j) = 0
    rfl
  have hg : ∀ v ∈ good b D, (fun j => ev n m (v j)) ∈ ker D := by
    intro v hv i
    have hv0 : ∑ j, D i j * v j = 0 := hv.2 i
    have he := congrArg (ev n m) hv0
    simp only [map_sum,map_mul,map_zero] at he
    exact he
  exact generate (P := Fin r → Poly n m) (fiberIdeal n m) hI (ker D)
    (fun v j => ev n m (v j)) (good b D) hg (density b c D hD)

theorem taylorRelations : TaylorSpec.generators := by
  intro n m r s L hL b c D hD
  have e : L = liftBase n m := by
    ext a
    obtain ⟨f,hf,_⟩ := GermSeries.rep a
    rw [hL a f hf]
    change _ = a.val.compTendsto _ (tends n m)
    rw [← hf]
    rfl
  rw [e]
  let F := Taylor.finish b c D hD
  refine ⟨F.choose,fun v hv => F.choose_spec.1 hv,fun u => ?_⟩
  exact (show u ∈ ker D ↔ _ from SetLike.ext_iff.mp F.choose_spec.2 u)

end JointExpansions.AN19
