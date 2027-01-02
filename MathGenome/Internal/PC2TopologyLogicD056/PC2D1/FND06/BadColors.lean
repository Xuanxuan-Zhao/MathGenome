import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BadColors
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PermutationSpace

namespace PC2D1.FND06.BadColors
open PermutationSpace
universe u
variable {L : Type u} {a : L → ℕ} {M : Str a} {A B : Finset ℕ} {r : ℕ}

theorem finiteConstraints (hr : 0 < r) (h : ¬ Ramsey M A B r)
    (s : Finset (Emb M B)) :
    (⋂ b ∈ s, constraint M A B r b).Nonempty := by
  classical
  let C := s.biUnion fun b => Finset.univ.image b.val
  have inside (b : Emb M B) (hb : b ∈ s) (x : B) : b.val x ∈ C :=
    Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  unfold Ramsey at h
  obtain ⟨c, hc⟩ := not_forall.mp (not_exists.mp h C)
  let d : Colors M A r := fun e =>
    if he : ∀ x, e.val x ∈ C then c ⟨e, he⟩ else ⟨0, hr⟩
  have restrict (e : Into M A C) : d e.val = c e := dite_eq_left e.property
  refine ⟨d, Set.mem_iInter.mpr fun b => Set.mem_iInter.mpr fun hb => ?_⟩
  intro mono
  let i : Into M B C := ⟨b, inside b hb⟩
  apply hc
  refine ⟨i, fun e f => ?_⟩
  rw [← restrict, ← restrict]
  exact mono e f

theorem closedConstraint (b : Emb M B) : IsClosed (constraint M A B r b) := by
  have : Finite (Into M A B) :=
    Finite.of_injective (fun e : Into M A B => fun x : A => (⟨e.val.val x, e.property x⟩ : B))
      (fun _ _ h => Subtype.ext (Subtype.ext (funext fun x => congrArg Subtype.val (congrFun h x))))
  change IsClosed ({c : Colors M A r | ∀ e f : Into M A B, c (comp b e) = c (comp b f)}ᶜ)
  apply isClosed_compl_iff.mpr
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun f => ?_
  have hp : Continuous (fun c : Colors M A r => (c (comp b e), c (comp b f))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact (isOpen_discrete {p : Fin r × Fin r | p.1 = p.2}).preimage hp

def move (g : Aut M) (e : Emb M A) : Emb M A :=
  ⟨g.val ∘ e.val, g.val.injective.comp e.property.1, fun i t =>
    (e.property.2 i t).trans ((smul_eq_iff g.val M M).mp
      (MulAction.mem_stabilizer_iff.mp g.property) i (e.val ∘ t))⟩

def transport (g : Aut M) (c : bad M A B r) : bad M A B r :=
  ⟨fun e => c.val (move g⁻¹ e), Set.mem_iInter.mpr fun b =>
    fun mono => (Set.mem_iInter.mp c.property (move g⁻¹ b)) mono⟩

@[instance_reducible] def badAction (M : Str a) (A B : Finset ℕ) (r : ℕ) :
    MulAction (Aut M) (bad M A B r) where
  smul := transport
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem continuousTransport :
    Continuous (fun p : Aut M × bad M A B r => transport p.1 p.2) := by
  have ev : Continuous (fun p : Colors M A r × Emb M A => p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr fun e => continuous_apply e
  have hc : Continuous (fun p : Aut M × bad M A B r => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  apply Continuous.subtype_mk
  apply continuous_pi
  intro e
  have hm : Continuous (fun p : Aut M × bad M A B r => move p.1⁻¹ e) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x =>
      (inverse_coordinate (e.val x)).comp (continuous_subtype_val.comp continuous_fst)
  exact ev.comp (hc.prodMk hm)

def inclusion (M : Str a) (A : Finset ℕ) : Emb M A :=
  ⟨Subtype.val, Subtype.val_injective, fun _ _ => rfl⟩

theorem noFixed (hu : Ultra M) (c : bad M A B r)
    (h : ∀ g : Aut M, transport g c = c) : False := by
  have constant (e : Emb M A) : c.val e = c.val (inclusion M A) := by
    obtain ⟨g, hg⟩ := hu A e
    have he : move (g⁻¹)⁻¹ (inclusion M A) = e := by
      rw [inv_inv]
      exact Subtype.ext (funext hg)
    have eq := congrArg (fun d : bad M A B r => d.val (inclusion M A)) (h g⁻¹)
    change c.val (move (g⁻¹)⁻¹ (inclusion M A)) = _ at eq
    rwa [he] at eq
  apply Set.mem_iInter.mp c.property (inclusion M B)
  exact fun e f => (constant _).trans (constant _).symm

theorem badColors :
  ∀ {L : Type u} {a : L → ℕ} (M : Str a), Ultra M →
    ∀ (A B : Finset ℕ) (r : ℕ), 0 < r → ¬ Ramsey M A B r →
    (∀ s : Finset (Emb M B), (⋂ b ∈ s, constraint M A B r b).Nonempty) ∧
    IsClosed (bad M A B r) ∧ (bad M A B r).Nonempty ∧
    CompactSpace (bad M A B r) ∧ T2Space (bad M A B r) ∧
    ∃ _act : MulAction (Aut M) (bad M A B r),
      ContinuousSMul (Aut M) (bad M A B r) ∧
      (∀ (g : Aut M) (c : bad M A B r) (e f : Emb M A),
        (∀ x, f.val x = g.val.symm (e.val x)) → (g • c).val e = c.val f) ∧
      ¬ ∃ c : bad M A B r, ∀ g : Aut M, g • c = c := by
  intro L a M hu A B r hr h
  have hf := finiteConstraints hr h
  have hc : ∀ b : Emb M B, IsClosed (constraint M A B r b) := fun _ => closedConstraint _
  have closed : IsClosed (bad M A B r) := isClosed_iInter hc
  let act := badAction M A B r
  refine ⟨hf, closed, CompactSpace.iInter_nonempty hc hf,
    isCompact_iff_compactSpace.mp closed.isCompact, inferInstance,
    badAction M A B r, ⟨continuousTransport⟩, ?_, ?_⟩
  · intro g c e f hfe
    exact congrArg c.val (show move g⁻¹ e = f from Subtype.ext (funext fun x => (hfe x).symm))
  · rintro ⟨c, hfix⟩
    exact noFixed hu c hfix

end PC2D1.FND06.BadColors
