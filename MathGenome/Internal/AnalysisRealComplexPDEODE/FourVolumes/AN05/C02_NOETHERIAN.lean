import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_NOETHERIAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_PREPARATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GoodDirection
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Ideal

open Filter Topology
namespace FourVolumes.AN05
variable {n : ℕ}

private lemma regularChange (f : Rn (n+1)) (hf : f ≠ 0) :
    ∃ e : Rn (n+1) ≃+* Rn (n+1), ∃ d, RegularInLast (e f) d := by
  obtain ⟨L,H⟩ := goodDirection (n := n) (a := 0) (fun _ : Unit => f) (fun _ => hf)
  obtain ⟨g,hg,d,hd⟩ := H ()
  have holo (T : Cn (n+1) ≃L[ℂ] Cn (n+1)) : HolomorphicMapOn T Set.univ := by
    refine ⟨isOpen_univ, fun j => (holomorphicIff isOpen_univ).2 ?_⟩
    apply Differentiable.differentiableOn
    fun_prop
  obtain ⟨e,he⟩ := germChange L L.symm _ _ (holo L) (holo L.symm)
    (Set.mem_univ _) (Set.mem_univ _) (map_zero _) (map_zero _)
    (Eventually.of_forall fun z => L.symm_apply_apply z)
    (Eventually.of_forall fun z => L.apply_symm_apply z)
  obtain ⟨F,_,hF⟩ := f.property
  have eq : e f = g := by
    apply Subtype.ext
    rw [he f F hF,hg]
    rw [← hF]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => by simp
  exact ⟨e,d,eq.symm ▸ hd⟩

private lemma regularZeroUnit {f : Rn (n+1)} (h : RegularInLast f 0) : IsUnit f := by
  obtain ⟨u,hu,he⟩ := h
  rw [pow_zero,one_mul] at he
  apply (germUnit f).2
  change f.val.value ≠ 0
  change u.val.value ≠ 0 at hu
  rw [← he] at hu
  obtain ⟨F,_,hF⟩ := f.property
  rw [← hF] at hu ⊢
  have ez : (Fin.snoc (0 : Cn n) ((0 : Cn 1) 0) : Cn (n+1)) = 0 := by
    ext i
    induction i using Fin.lastCases <;> simp
  change F (Fin.snoc (0 : Cn n) ((0 : Cn 1) 0)) ≠ 0 at hu
  rw [ez] at hu
  exact hu

/-- Division shows that polynomial members generate the ideal. -/
private lemma regularIdealFG [IsNoetherianRing (Rn n)] (I : Ideal (Rn (n+1)))
    {f : Rn (n+1)} (hf : f ∈ I) {d : ℕ} (h : RegularInLast f d) : I.FG := by
  cases d with
  | zero =>
    rw [I.eq_top_of_isUnit_mem hf (regularZeroUnit h)]
    exact Ideal.fg_top _
  | succ d =>
    obtain ⟨⟨⟨u,P⟩,⟨hu,_,e⟩,_⟩,div⟩ := weierstrassPreparation f (Nat.succ_pos d) h
    dsimp only at hu e
    obtain ⟨u,rfl⟩ := hu
    let J := I.comap (evalLast n)
    have hp : P ∈ J := by
      change evalLast n P ∈ I
      rw [e] at hf
      simpa using I.mul_mem_left (↑u⁻¹) hf
    have eq : J.map (evalLast n) = I := by
      refine le_antisymm Ideal.map_comap_le ?_
      intro g hg
      obtain ⟨⟨q,R⟩,⟨_,eg⟩,_⟩ := div g
      dsimp only at eg
      have hr : R ∈ J := by
        change evalLast n R ∈ I
        rw [eg] at hg
        exact (I.add_mem_iff_right (I.mul_mem_right q hf)).mp hg
      rw [eg,e]
      exact Submodule.add_mem _ (Ideal.mul_mem_right q _
        (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (evalLast n) hp)))
        (Ideal.mem_map_of_mem (evalLast n) hr)
    rw [← eq]
    exact Ideal.FG.map J.fg_of_isNoetherianRing _

theorem germNoetherian (n : ℕ) (I : Ideal (Rn n)) : I.FG := by
  induction n with
  | zero =>
    let _ := isNoetherianRing_of_ringEquiv ℂ
      (RingEquiv.ofBijective (germValue (0 : Cn 0)) germZeroDim).symm
    exact I.fg_of_isNoetherianRing
  | succ n ih =>
    let _ := (isNoetherianRing_iff_ideal_fg (Rn n)).2 ih
    by_cases hz : I = ⊥
    · rw [hz]
      exact Submodule.fg_bot
    obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨e,d,hd⟩ := regularChange f hn
    have hm : e f ∈ I.comap e.symm.toRingHom := by
      change e.symm (e f) ∈ I
      rwa [e.symm_apply_apply]
    have H := Ideal.FG.map (regularIdealFG _ hm hd) e.symm.toRingHom
    rwa [Ideal.map_comap_of_surjective e.symm.toRingHom e.symm.surjective] at H

end FourVolumes.AN05
