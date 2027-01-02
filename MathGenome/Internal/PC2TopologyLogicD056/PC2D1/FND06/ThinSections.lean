import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinSections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_08
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.ThinSections
open FND05 SequenceTrees Lightface Oracle C05_01 C05_02 FND04.PairData FND04.Pair
open private evenBit oddBit bitJoin from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
open private graph_eq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_05
noncomputable section
universe u v
set_option maxHeartbeats 800000

theorem countable : Expected.countable.{u} := by
  intro X t z D h A ha hc x hx
  have hs := (FastCodes.sigmaImage h .canon A).mp ha
  exact C05_08.countable z (Presented.canonical D '' A) hs
    (hc.image _) (Set.mem_image_of_mem _ hx)

theorem singleton : Expected.singleton := by
  intro z x h
  exact C05_08.countable z {x} (FastCodes.sigmaArith h)
    (Set.countable_singleton _) (Set.mem_singleton x)

private def extend (z : Base) (p : Baire) : Base :=
  some (Oracle.join (oracle z) (graph p))

-- The old base bits move from 2i to 4i. Input columns keep their addresses.
private theorem liftTest {z : Base} (p : Baire) {m r} {P : Lightface.Relation m r}
    (h : RecursiveTest z P) : RecursiveTest (extend z p) P := by
  obtain ⟨e,he⟩ := h
  let E := ctx (extend z p) m r
  let Y : Numbers m × Reals r → Set ℕ := fun a => inputOracle z a.2
  have access : C E.more (fun b => characteristic (Y b.1) b.2) := by
    have j := C.last E
    apply ((j.bin (.const _ 2) Primrec.nat_mod).pick
      (j.map Primrec.nat_double).query j.query).eq
    rintro ⟨a,i⟩
    change (if i % 2 = 0 then characteristic (inputOracle (extend z p) a.2) (2*i)
      else characteristic (inputOracle (extend z p) a.2) i) =
        characteristic (inputOracle z a.2) i
    let B := graph (real a.2)
    change (if i % 2 = 0 then characteristic (Oracle.join (Oracle.join (oracle z) (graph p)) B) (2*i)
      else characteristic (Oracle.join (Oracle.join (oracle z) (graph p)) B) i) =
        characteristic (Oracle.join (oracle z) B) i
    rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with hi|hi
    · generalize i/2 = k at hi
      subst i
      simp [characteristic,evenBit]
    · generalize i/2 = k at hi
      subst i
      simp [characteristic,oddBit]
  obtain ⟨d,hd⟩ := ((C.const E e).simulate (C.input E) (Y := Y)
    (v := fun a => characteristic {_t : ℕ | P a.1 a.2} 0) access
    (fun a => he a.1 a.2)).program
  exact ⟨d,fun a x => hd (a,x)⟩

private theorem liftArith {z : Base} (p : Baire) {m r} {P : Lightface.Relation m r}
    (h : Arithmetic z P) : Arithmetic (extend z p) P := by
  induction h with
  | atom h => exact Arith.atom (liftTest p h)
  | neg _ ih => exact Arith.neg ih
  | conj _ _ ih jh => exact Arith.conj ih jh
  | ex _ ih => exact Arith.ex ih

private theorem readParameter (z : Base) (p : Baire) :
    RC (ctx (extend z p) 0 1) (fun _ => p) := by
  let E := ctx (extend z p) 0 1
  obtain ⟨e,h⟩ := OracleBlocks.graphConversions.2.1
  apply (C.const E.more e).simulate (Y := fun _ => OracleBlocks.graph p)
    (C.last E) _ (fun a => h p a.2)
  have j := C.last E.more
  apply ((((j.map Primrec.nat_double).bin (.const _ 1) Primrec.nat_add).map
    Primrec.nat_double).query).eq
  intro a
  change characteristic (Oracle.join (Oracle.join (oracle z) (graph p))
    (graph (real a.1.1.2))) (2*(2*a.2+1)) = characteristic (OracleBlocks.graph p) a.2
  rw [← graph_eq]
  simp only [characteristic,evenBit,oddBit]

theorem graphDelta {z : Base} {p : Baire} (h : p ∈ C05_05.HYP z) :
    Delta11 (m := 2) (r := 0) z (fun a _ => p (a 0) = a 1) := by
  let f : Numbers 2 → Reals 0 → Numbers 1 := fun a _ => one (pairT (a 0) (a 1))
  have hf : C (ctx z 2 0) (fun b => num (f b.1 b.2)) := by
    apply (C.input _).eq
    intro b
    simp [ctx,f,oneNum,num,List.ofFn_succ,tupleT,one,Fin.tail]
  have hg := combine (x := fun b : Numbers 2 × Reals 0 => b.2) (parts z 2 0)
  have eq (a : Numbers 2) (x : Reals 0) :
      f a x 0 ∈ graph p ↔ p (a 0) = a 1 := by
    rw [graph_eq]
    change p (fstT (pairT (a 0) (a 1))) = sndT (pairT (a 0) (a 1)) ↔ _
    simp
  change Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ graph p) at h
  exact ⟨sigmaEq (mapSigma h.1 f (fun _ x => x) hf hg) eq,
    sigmaEq (mapSigma h.2 f (fun _ x => x) hf hg) (fun a x => not_congr (eq a x))⟩

theorem sections : Expected.sections.{u,v} := by
  rintro X t Y s z D E h R ⟨P,hP,he⟩ x hc y hy
  let p := Presented.canonical D x
  let Z := extend z p
  have hE : FastCodes.Available Z E := by
    rcases h with ⟨h₁,h₂⟩ | h'
    · exact Or.inl ⟨liftTest p h₁,liftTest p h₂⟩
    · exact Or.inr h'
  have hz : Sigma11 Z P := by
    obtain ⟨Q,hq,e⟩ := hP
    exact ⟨Q,liftArith p hq,e⟩
  have hs : Presented.Sigma11 Z E {b | R x b} := by
    refine ⟨_,mapSigma (m := 0) (r := 1) hz (fun a _ => a) (fun _ w => Fin.cons p w)
      (C.input _) (combine (rcCons (x := Prod.snd) (readParameter z p) (parts Z 0 1))),?_⟩
    exact he x
  exact graphDelta (countable Z E hE _ hs hc y hy)

end
end PC2D1.FND06.ThinSections
