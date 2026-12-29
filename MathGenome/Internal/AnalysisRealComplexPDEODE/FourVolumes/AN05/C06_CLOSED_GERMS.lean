import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_CLOSED_GERMS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HoloLimits
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open Filter Topology
namespace FourVolumes.AN05
namespace ClosedGerms
open GermSeries
variable {n r : ℕ}

private lemma separated {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : Submodule R (Fin r → R)) (u : Fin r → R)
    (h : ∀ k : ℕ, ∃ v ∈ M, ∀ j, u j - v j ∈ IsLocalRing.maximalIdeal R ^ k) :
    u ∈ M := by
  let I := IsLocalRing.maximalIdeal R
  apply (Submodule.Quotient.mk_eq_zero M).mp
  change M.mkQ u = 0
  rw [← Submodule.mem_bot (R := R), ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
    I (IsLocalRing.maximalIdeal.isMaximal R).ne_top]
  apply (Submodule.mem_iInf _).mpr
  intro k
  obtain ⟨v,hv,he⟩ := h k
  have hz : M.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hv
  rw [← sub_zero (M.mkQ u), ← hz, ← map_sub, ← Finset.univ_sum_single (u - v), map_sum]
  apply Submodule.sum_mem
  intro j _
  have e : Pi.single j ((u - v) j) = (u j - v j) • (Pi.single j 1 : Fin r → R) := by
    ext i
    by_cases hi : i = j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  rw [e, map_smul]
  exact Submodule.smul_mem_smul (he j) Submodule.mem_top

private lemma finiteJet (n k : ℕ) : Finite (JetIndex n k) := by
  let b : JetIndex n k → Fin n → Fin k := fun α j =>
    ⟨α.val j, lt_of_le_of_lt (Finset.single_le_sum (f := α.val)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)) α.property⟩
  apply Finite.of_injective b
  intro α β e
  exact Subtype.ext (funext fun j => congrArg Fin.val (congrFun e j))

private lemma constant (a : ℂ) : ∃ u : Rn n,
    (fun _ : Cn n => a : Germ (𝓝 (0 : Cn n)) ℂ) = u.val := by
  let c : MultiIndex n → ℂ := fun α => if α = 0 then a else 0
  have H : ∀ᶠ z in 𝓝 (0 : Cn n), HasSum (fun α => c α * multiPow z α) a := by
    apply Eventually.of_forall
    intro z
    apply (hasSum_ite_eq (0 : MultiIndex n) a).congr_fun
    intro α
    by_cases h : α = 0 <;> simp [h,c,multiPow]
  obtain ⟨s,hs⟩ := localSeries (f := fun _ => a) H
  exact ⟨⟨_,_,⟨_,discOpen s,discZero s,powerReexpand hs⟩,rfl⟩,rfl⟩

private lemma scale (a : ℂ) : ∃ t : Rn n, ∀ u : Rn n,
    coeff n (t * u) = a • coeff n u := by
  obtain ⟨t,ht⟩ := constant (n := n) a
  refine ⟨t,fun u => (rep _).unique ?_⟩
  obtain ⟨f,hf,H⟩ := rep u
  refine ⟨fun z => a * f z,?_,H.mono fun z hz => ?_⟩
  · change _ = t.val * u.val
    rw [← ht, ← hf]; rfl
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hz.mul_left a

private def jetImage (M : Submodule (Rn n) (Fin r → Rn n)) (k : ℕ) :
    Submodule ℂ (Fin r → JetIndex n k → ℂ) where
  carrier := {y | ∃ v ∈ M, ∀ j α, coeff n (v j) α.val = y j α}
  zero_mem' := ⟨0,M.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨v,hv,ev⟩ ⟨w,hw,ew⟩
    exact ⟨v+w,M.add_mem hv hw,by simp [ev,ew]⟩
  smul_mem' := by
    rintro a _ ⟨v,hv,ev⟩
    obtain ⟨t,ht⟩ := scale (n := n) a
    exact ⟨t • v,M.smul_mem t hv,by simp [ht,ev]⟩

private lemma closedAtZero {ι : Type} {p : Filter ι} [p.NeBot]
    (M : Submodule (Rn n) (Fin r → Rn n)) (v : ι → Fin r → Rn n) (u : Fin r → Rn n)
    (hv : ∀ i, v i ∈ M)
    (h : ∀ j α, Tendsto (fun i => coeff n (v i j) α) p (𝓝 (coeff n (u j) α))) :
    u ∈ M := by
  let := (isNoetherianRing_iff_ideal_fg (Rn n)).2 (germNoetherian n)
  apply separated
  intro k
  let := finiteJet n k
  let J := fun (w : Fin r → Rn n) j (α : JetIndex n k) => coeff n (w j) α.val
  have hl : Tendsto (fun i => J (v i)) p (𝓝 (J u)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun α => h j α.val
  have hm : J u ∈ jetImage M k := (jetImage M k).closed_of_finiteDimensional.mem_of_tendsto
    hl (Eventually.of_forall fun i => ⟨v i,hv i,fun _ _ => rfl⟩)
  obtain ⟨w,hw,ew⟩ := hm
  refine ⟨w,hw,fun j => ?_⟩
  rw [germMaximal, germCoordinates]
  apply mem_pow
  intro α hα
  rw [map_sub, Pi.sub_apply, ew j ⟨α,hα⟩]
  exact sub_self _

private lemma back (x : Cn n) (u : germRing x) :
    translateGerm 0 x (translateGerm x 0 u) = u := by
  obtain ⟨u, f, hf, e⟩ := u
  subst u
  apply Subtype.ext
  change ((fun z => f (z - x + 0 - 0 + x)) : Germ (𝓝 x) ℂ) = ↑f
  simp

private lemma coefficient {x : Cn n} {U : Set (Cn n)} {f : Cn n → ℂ}
    (hx : x ∈ U) (hf : HolomorphicOn f U) (u : germRing x)
    (e : (f : Germ (𝓝 x) ℂ) = u.val) (α : MultiIndex n) :
    coeff n (translateGerm x 0 u) α = mixedDeriv α f x / (multiFactorial α : ℂ) := by
  obtain ⟨s,_,c,hc⟩ := hf x hx
  have ht : Represents (translateGerm x 0 u) c := by
    refine ⟨fun z => f (z - 0 + x),?_,((discOpen s).eventually_mem (discZero s)).mono
      fun z hz => ?_⟩
    · obtain ⟨u,hu⟩ := u
      change (f : Germ (𝓝 x) ℂ) = u at e
      subst u
      rfl
    · have h : z - 0 + x ∈ polydisc x s := by
        intro j
        simpa using hz j
      simpa using hc.2 _ h
  have hn : multiFactorial α ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  rw [(rep _).unique ht, (powerMixed hc α).2.2.2.2, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

end ClosedGerms
open ClosedGerms GermSeries

theorem closedGerms : Expected.closedGerms := by
  intro n r ι p hp U x M F f ho hx hF hv h
  choose v hM he using hv
  have H (j : Fin r) := holomorphicLimit (F := fun i => F i j) (f := f j) (p := p)
    ho (fun i => hF i j) (by
      intro K _
      exact ((h j).comp (Subtype.val : U → Cn n)).mono fun z _ => z.property)
  let u : Fin r → germRing x := fun j => ⟨_, f j, ⟨U,ho,hx,(H j).1⟩,rfl⟩
  refine ⟨fun j => (H j).1,u,?_,fun j => rfl⟩
  let N : Submodule (Rn n) (Fin r → Rn n) :=
    { carrier := {w | (fun j => translateGerm 0 x (w j)) ∈ M}
      zero_mem' := by simp only [Set.mem_setOf_eq, Pi.zero_apply, map_zero]; exact M.zero_mem
      add_mem' := by
        intro a b ha hb
        change (fun j => translateGerm 0 x ((a+b) j)) ∈ M
        simp only [Pi.add_apply,map_add]
        exact M.add_mem ha hb
      smul_mem' := by
        intro a b hb
        change (fun j => translateGerm 0 x ((a • b) j)) ∈ M
        simp only [Pi.smul_apply,smul_eq_mul,map_mul]
        exact M.smul_mem (translateGerm 0 x a) hb }
  let T := fun (w : Fin r → germRing x) j => translateGerm x 0 (w j)
  have iffT (w) : T w ∈ N ↔ w ∈ M := by
    change (fun j => translateGerm 0 x (translateGerm x 0 (w j))) ∈ M ↔ _
    simp only [back]
  apply (iffT u).mp
  apply closedAtZero (p := p) N (fun i => T (v i)) _ (fun i => (iffT _).mpr (hM i))
  intro j α
  have hl := ((H j).2 α _ (isCompact_singleton (x := (⟨x,hx⟩ : U)))).tendsto_at
    (Set.mem_singleton _)
  simp only [T, fun i => coefficient hx (hF i j) (v i j) (he i j) α,
    coefficient hx (H j).1 (u j) rfl α]
  exact hl.div_const _

end FourVolumes.AN05
