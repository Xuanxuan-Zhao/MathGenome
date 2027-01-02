import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ParityDiagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_06

namespace PC2D1.FND04.D01_07
open BinaryTheory BinaryLanguage Omniscience Kleene Programs PairData

private theorem uniqueRealizer :
    ∃ u : Nat, ∀ (ρ : Env) (a : Nat → Nat),
      (∀ m n, a m = 1 → a n = 1 → m = n) →
      realizes (setVar ρ .seq 0 a) u (U (.var 0)) := by
  obtain ⟨c,hc⟩ := totalCode (Computable.const 0)
  obtain ⟨d,hd⟩ := totalCode (Computable.const c)
  obtain ⟨u,hu⟩ := totalCode (Computable.const d)
  refine ⟨u,fun ρ a h => ?_⟩
  simp only [U, realizes]
  intro i m hi
  refine ⟨d,by rw [hu]; exact Part.mem_some _,?_⟩
  intro j n hj
  refine ⟨c,by rw [hd]; exact Part.mem_some _,?_⟩
  intro e he
  exact ⟨0,by rw [hc]; exact Part.mem_some _,h m n he.1 he.2⟩

private theorem noLLPO (ρ : Env) (r : Nat) (hr : realizes ρ r LLPO) : False := by
  obtain ⟨u,hu⟩ := uniqueRealizer
  let b := fun a => ((app r a).bind fun v => app v u).map fstT
  have univ : Partrec₂ app := Kleene.universal
  have first : Partrec (app r) := univ.comp (.const r) .id
  have second : Partrec₂ (fun (_ : Nat) v => app v u) :=
    univ.comp Computable.snd (.const u)
  have hb : Partrec b :=
    (first.bind (g := fun _ v => app v u) second).map (g := fun _ => fstT)
      (Pair.fstT_pr.to_comp.comp Computable.snd)
  obtain ⟨_,_,a,f,_,ha,bits,uniq,_,hit⟩ := ParityDiagonal.diagonal b hb
  have name : Names .seq a f := fun n => ⟨by rw [ha]; exact Part.mem_some _, bits n⟩
  unfold LLPO at hr
  rw [realizes] at hr
  obtain ⟨v,hv,q⟩ := hr a f name
  rw [realizes] at q
  obtain ⟨w,hw,answer⟩ := q u (hu ρ f uniq)
  have mem : fstT w ∈ b a := Part.mem_map fstT (Part.mem_bind hv hw)
  simp only [realizes,Z₀,Z₁] at answer
  rcases answer with ⟨tag,z⟩ | ⟨tag,z⟩
  · rw [tag] at mem
    obtain ⟨k,_,one⟩ := hit 0 mem (by decide)
    obtain ⟨_,_,zero⟩ := z k k rfl
    change f (k * 2) = 0 at zero
    rw [Nat.mul_comm, Nat.add_zero, zero] at one
    contradiction
  · rw [tag] at mem
    obtain ⟨k,_,one⟩ := hit 1 mem (by decide)
    obtain ⟨_,_,zero⟩ := z k k rfl
    change f (k * 2 + 1) = 0 at zero
    rw [Nat.mul_comm, zero] at one
    contradiction

-- Use one named environment throughout, so the extracted implications can
-- be applied directly to other realizers in that environment.
private theorem soundAt : ∃ ρ : Env, ∀ (S : Set Form), S ⊆ {MP} →
    ∀ C, HA_bin S C → ∃ e, realizes ρ e C := by
  obtain ⟨z,hz⟩ := totalCode (Computable.const 0)
  let ρ : Env := fun k => match k with
    | .num => fun _ => (0 : Nat)
    | .seq => fun _ _ => 0
  let names : BinaryTheory.Name → Nat := fun p => match p.1 with
    | .num => 0
    | .seq => z
  have named : ∀ p, Names p.1 (names p) (ρ p.1 p.2) := by
    rintro ⟨k,x⟩
    cases k with
    | num => rfl
    | seq =>
      change Names .seq z (fun _ => 0)
      exact fun n => ⟨by rw [hz]; exact Part.mem_some _, Or.inl rfl⟩
  refine ⟨ρ,?_⟩
  intro S sub C proofC
  let Γ : Context := [(0,MP)]
  have deriv : HA_bin {B | ∃ i, (i,B) ∈ Γ} C := by
    obtain ⟨Δ,nd,hyps,d⟩ := proofC
    refine ⟨Δ,nd,?_,d⟩
    intro h hh
    rcases hyps h hh with ax | extra
    · exact Or.inl ax
    · have eq : h.2 = MP := sub extra
      exact Or.inr ⟨0,by simp [Γ,eq]⟩
  obtain ⟨m,hm⟩ := D01_06.uniformMP
  obtain ⟨e,he⟩ := uniformBinary Γ C (by simp [Γ]) deriv (C.fv ∪ MP.fv).toList
    (by simp; exact fun _ _ h => Or.inl h) (by simp [Γ]; exact fun _ _ h => Or.inr h)
  obtain ⟨v,_,hv⟩ := he ρ names (fun _ => m) (fun p _ => named p)
    (by simp [Γ,hm])
  exact ⟨v,hv⟩

theorem separation : Expected.separation := by
  obtain ⟨ρ,sound⟩ := soundAt
  obtain ⟨l,hl⟩ := sound ∅ (Set.empty_subset _) _ D01_06.lesser
  obtain ⟨c,hc⟩ := sound ∅ (Set.empty_subset _) _ D01_06.comparison
  rw [realizes] at hl
  rw [realizes] at hc
  have noW (w : Nat) (hw : realizes ρ w WLPO) : False := by
    obtain ⟨v,_,hv⟩ := hl w hw
    exact noLLPO ρ v hv
  have noL (r : Nat) (hr : realizes ρ r LPO) : False := by
    have forward := hc.1
    rw [realizes] at forward
    obtain ⟨v,_,hv⟩ := forward r hr
    rw [realizes] at hv
    exact noW _ hv.1
  have fails (A : Form) (h : ∀ e, realizes ρ e A → False) : ¬ HA_bin {MP} A := by
    intro d
    obtain ⟨e,he⟩ := sound {MP} (Set.Subset.refl _) A d
    exact h e he
  exact ⟨fun ⟨e,h⟩ => noLLPO ρ e (h ρ),
    fun ⟨e,h⟩ => noW e (h ρ), fun ⟨e,h⟩ => noL e (h ρ),
    fails .bot (by simp [realizes]), fails LLPO (noLLPO ρ), fails WLPO noW, fails LPO noL⟩

end PC2D1.FND04.D01_07
