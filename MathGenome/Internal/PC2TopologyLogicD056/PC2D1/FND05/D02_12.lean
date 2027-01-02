import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniversalMachine
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Kraft
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D02_12
open BinaryTrees PrefixMachine WordWeight BoundedRun
open scoped Classical ENat
noncomputable section
open private code_pr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniversalMachine
open private take_initial from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight

def U : Machine := Classical.choose UniversalMachine.exists_universal
def K := complexity U

theorem optimal : Optimal U :=
  (Classical.choose_spec UniversalMachine.exists_universal).2

theorem numeral_injective : Function.Injective numeral := by
  intro m n h
  simpa [numeral] using congrArg List.length h

theorem numeral_effective : Primrec (fun n => code (numeral n)) := by
  apply code_pr.comp
  refine (Primrec.nat_rec₁ (f := fun _ l => true :: l) [false]
    (Primrec.list_cons.comp (.const true) .snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral, List.replicate_succ] at ih ⊢; exact ih

private def graph (w u : BitWord) : Prop :=
  ∃ p, w = p ++ u ∧ numeral u.length ∈ U.val p

private theorem comparable {w z u v : BitWord} (hu : graph w u) (hv : graph z v)
    (h : List.IsPrefix w z) : w = z ∧ u = v := by
  obtain ⟨p,rfl,hp⟩ := hu
  obtain ⟨q,rfl,hq⟩ := hv
  have dp := Part.dom_iff_mem.mpr ⟨_,hp⟩
  have dq := Part.dom_iff_mem.mpr ⟨_,hq⟩
  have eq : p = q := (List.prefix_or_prefix_of_prefix
    ((List.prefix_append p u).trans h) (List.prefix_append q v)).elim
      (U.property.2 _ dp _ dq) (fun a => (U.property.2 _ dq _ dp a).symm)
  subst q
  have len := numeral_injective (Part.mem_unique hp hq)
  have same := h.eq_of_length (by simp [len])
  exact ⟨same,List.append_cancel_left same⟩

-- Each stage tries one program, suffix and run bound, including empty words.
private abbrev Trial := BitWord × BitWord × ℕ
private def trial (n : ℕ) := (Encodable.decode (α := Trial) n).getD default
private def test (e : ℕ) (a : Trial) :=
  H e (code a.1) a.2.2 = 1 ∧ V e (code a.1) a.2.2 = code (numeral a.2.1.length)
private def attempt (e x n : ℕ) : Option BitWord :=
  if test e (trial n) ∧ code ((trial n).1 ++ (trial n).2.1) = x
    then some (trial n).2.1 else none
private def readWord (e : ℕ) (w : BitWord) := Nat.rfindOpt (attempt e (code w))

private theorem effective (e : ℕ) : PartialComputable (readWord e) := by
  have run : Primrec (fun a : Trial => (e,code a.1,a.2.2)) :=
    .pair (.const e) (.pair (code_pr.comp .fst) (.comp .snd .snd))
  have ok : PrimrecPred (test e) :=
    .and (Primrec.eq.comp (H_pr.comp run) (.const 1))
      (Primrec.eq.comp (V_pr.comp run) (numeral_effective.comp
        (Primrec.list_length.comp (.comp .fst .snd))))
  have t : Primrec trial := Primrec.option_getD_default.comp .decode
  have w : Primrec (fun a : Trial => code (a.1 ++ a.2.1)) :=
    code_pr.comp (Primrec.list_append.comp .fst (.comp .fst .snd))
  have a : Primrec₂ (attempt e) :=
    (Primrec.ite (((ok.comp t).comp .snd).and
      (Primrec.eq.comp ((w.comp t).comp .snd) .fst))
      (Primrec.option_some.comp (.comp .fst (.comp .snd (t.comp .snd)))) (.const none)).to₂
  have b : Partrec (fun x => Part.map code (Nat.rfindOpt (attempt e x))) :=
    (Partrec.rfindOpt a.to_comp).map (g := fun _ y => code y) (code_pr.comp .snd).to_comp
  obtain ⟨i,hi⟩ := C01_06.acceptable.1 _ b
  exact ⟨i,fun p => congrFun hi (code p)⟩

private theorem decoder : ∃ D : Machine, ∀ w u, u ∈ D.val w ↔ graph w u := by
  obtain ⟨e,he⟩ := U.property.1
  have stages (w u : BitWord) : (∃ n, u ∈ attempt e (code w) n) ↔ graph w u := by
    simp only [attempt, Option.mem_def]
    constructor
    · rintro ⟨n,h⟩
      split at h
      · next a =>
          obtain ⟨ht,hw⟩ := a
          obtain rfl := Option.some.inj h
          refine ⟨_,(code_injective hw).symm,?_⟩
          have hx : code (numeral (trial n).2.1.length) ∈
              Register.phi e (code (trial n).1) :=
            (EnumConversions.memPhi _ _ _).mpr ⟨(trial n).2.2,ht⟩
          rw [he, Part.mem_map_iff] at hx
          obtain ⟨v,hv,eq⟩ := hx
          exact code_injective eq ▸ hv
      · contradiction
    · rintro ⟨p,rfl,hp⟩
      have hx : code (numeral u.length) ∈ Register.phi e (code p) := by
        rw [he,Part.mem_map_iff]
        exact ⟨_,hp,rfl⟩
      obtain ⟨s,hs⟩ := (EnumConversions.memPhi _ _ _).mp hx
      refine ⟨Encodable.encode (p,u,s),?_⟩
      simp [trial,test,hs]
  have read (w u : BitWord) : u ∈ readWord e w ↔ graph w u := by
    refine ⟨fun h => (stages w u).mp (Nat.rfindOpt_spec h),fun h => ?_⟩
    obtain ⟨n,hn⟩ := (stages w u).mpr h
    have d : (readWord e w).Dom := Nat.rfindOpt_dom.mpr ⟨n,u,hn⟩
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp d
    have eq := (comparable ((stages w v).mp (Nat.rfindOpt_spec hv)) h
      (List.prefix_refl w)).2
    exact eq ▸ hv
  have free : PrefixFree {w | (readWord e w).Dom} := by
    intro w hw z hz h
    obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp hw
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hz
    exact (comparable ((read w u).mp hu) ((read z v).mp hv) h).1
  exact ⟨⟨_,effective e,free⟩,read⟩

theorem shortest (u : BitWord) : ∃ p : BitWord, u ∈ U.val p ∧ (p.length : ℕ∞) = K u := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, K u = n :=
    ⟨(K u).toNat,(ENat.natCast_toNat (optimal.2.2 u).ne).symm⟩
  change complexity U u = _ at hn
  obtain ⟨p,hp,lt⟩ := (complexity_lt_iff U u (n+1)).mp (by rw [hn]; exact_mod_cast Nat.lt_succ_self n)
  refine ⟨p,hp,le_antisymm ?_ (iInf_le_of_le p (iInf_le _ hp))⟩
  unfold K
  rw [hn]
  exact_mod_cast Nat.le_of_lt_succ lt

theorem description : Description U := by
  obtain ⟨D,hD⟩ := decoder
  obtain ⟨t,ht⟩ := optimal.1 D
  refine ⟨D,t,hD,ht,?_⟩
  rintro n u rfl
  have bound (p : BitWord) (hp : numeral u.length ∈ U.val p) :
      u ∈ U.val (t ++ p ++ u) ∧
      complexity U u ≤ (u.length : ℕ∞) + p.length + t.length := by
    have h : u ∈ U.val (t ++ p ++ u) := by
      rw [List.append_assoc,ht,hD]
      exact ⟨p,rfl,hp⟩
    refine ⟨h,le_trans (iInf_le_of_le (t ++ p ++ u) (iInf_le _ h)) ?_⟩
    simp [add_comm]
  refine ⟨bound,?_⟩
  obtain ⟨p,hp,hk⟩ := shortest (numeral u.length)
  unfold K at hk
  rw [← hk]
  exact (bound p hp).2

theorem prefixWeight : PrefixWeight := by
  intro S hS
  apply CylinderWeight.disjointSum
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hx hy
  have pref (a b : BitWord) (ha : x ∈ cylinder a) (hb : x ∈ cylinder b)
      (le : a.length ≤ b.length) : List.IsPrefix a b := by
    change SequenceTrees.initial x a.length = a at ha
    change SequenceTrees.initial x b.length = b at hb
    rw [List.prefix_iff_eq_take]
    exact ha.symm.trans ((take_initial x le).symm.trans
      (congrArg (List.take a.length) hb))
  apply hpq
  apply Subtype.ext
  rcases le_total p.val.length q.val.length with h|h
  · exact hS _ p.property _ q.property (pref _ _ hx hy h)
  · exact (hS _ q.property _ p.property (pref _ _ hy hx h)).symm

theorem prefixMachines : Spec :=
  ⟨⟨U,optimal,description⟩, numeral_injective, numeral_effective, Kraft.allocation,
    prefixWeight, CylinderWeight.single, CylinderWeight.refinement,
    CylinderWeight.presentation, CylinderWeight.subadditive, CylinderWeight.disjointSum⟩

end
end PC2D1.FND05.D02_12
