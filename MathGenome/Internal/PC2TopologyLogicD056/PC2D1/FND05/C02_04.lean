import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C02_04
open Register Enumeration FND04 PairData
open private roundtrip from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RegisterToExpr

theorem graphInvariant : Spec.graphInvariant := by
  intro P e d h
  have eq : phi e = phi d := funext fun x => Part.ext (h x)
  change phi e ∈ P ↔ phi d ∈ P
  rw [eq]

private theorem haltFirst (p : Program) (x : ℕ) :
    Register.eval (.halt :: p) x = Part.some x := by
  classical
  have h : ∃ t, haltsAt (.halt :: p) (initial x) t := ⟨1, rfl⟩
  have one : Nat.find h = 1 := by
    have le := Nat.find_min' h (show haltsAt (.halt :: p) (initial x) 1 from rfl)
    have nz : Nat.find h ≠ 0 := by
      intro hz
      have hs := Nat.find_spec h
      rw [hz] at hs
      cases hs
    omega
  apply Part.eq_some_iff.mpr
  refine ⟨h, ?_⟩
  change (run (.halt :: p) (initial x) (Nat.find h)).regs 0 = x
  rw [one]
  change (Finsupp.single 0 x : Registers) 0 = x
  simp

theorem parityExample : Spec.parityExample := by
  refine ⟨encodeProgram [.halt,.halt] 0, encodeProgram [.halt] 0, ?_, ?_, ?_⟩
  · funext x
    simp only [phi, roundtrip, haltFirst]
  · rw [roundtrip]
    rfl
  · rw [roundtrip]
    rfl

/-- Specialize the program that runs the diagonal test before computing f. -/
theorem waitIndex (f : ℕ → Part ℕ) (hf : Partrec f) :
    ∃ q : ℕ → ℕ, Computable q ∧
      ∀ e x, phi (q e) x = (phi e e).bind (fun _ => f x) := by
  have hw : Partrec (fun u => (phi (fstT u) (fstT u)).bind (fun _ => f (sndT u))) :=
    Partrec.bind (g := fun u _ => f (sndT u))
      (C01_06.universal.comp Pair.fstT_pr.to_comp Pair.fstT_pr.to_comp)
      (hf.comp (Pair.sndT_pr.to_comp.comp Computable.fst))
  obtain ⟨d,hd⟩ := C01_06.acceptable.1 _ hw
  obtain ⟨s,_,cs,_,hs⟩ := C01_06.specialization
  refine ⟨s d, cs.comp (.const d) .id, fun e x => ?_⟩
  rw [hs,hd]
  simp only [(Pair.projections e x).1, (Pair.projections e x).2]

private theorem outside (P : Set (ℕ → Part ℕ)) (hn : (fun _ => Part.none) ∉ P)
    (hi : ∃ f ∈ P, Partrec f) : ¬ DecidableSet (indexSet P) := by
  obtain ⟨f,hf,cf⟩ := hi
  obtain ⟨q,cq,hq⟩ := waitIndex f cf
  have red (e : ℕ) : e ∈ K ↔ q e ∈ indexSet P := by
    change (phi e e).Dom ↔ phi (q e) ∈ P
    constructor
    · intro h
      have eq : phi (q e) = f := funext fun x =>
        (hq e x).trans (Part.bind_of_mem (Part.get_mem h) _)
      rwa [eq]
    · intro hp
      by_contra h
      have eq : phi (q e) = fun _ => Part.none := by
        funext x
        rw [hq, Part.eq_none_iff'.mpr h, Part.bind_none]
      exact hn (eq ▸ hp)
  rintro ⟨b,cb,hb⟩
  apply C02_02.diagonal.2.1
  exact ⟨_,cb.comp cq,fun e =>
    ⟨fun h => (hb _).1 ((red e).mp h), fun h => (hb _).2 (mt (red e).mpr h)⟩⟩

theorem rice : Spec.rice := by
  intro P hi ho
  by_cases hn : (fun _ => Part.none) ∈ P
  · intro hd
    apply outside Pᶜ (fun h => h hn) ho
    change DecidableSet (indexSet P)ᶜ
    obtain ⟨a,b⟩ := (C02_01.decisions.2.2 _).mp hd
    exact (C02_01.decisions.2.2 _).mpr ⟨b, by rwa [compl_compl]⟩
  · exact outside P hn hi

end PC2D1.FND05.C02_04
