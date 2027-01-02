import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_05b
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResidualCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_02
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

namespace PC2D1.FND06.C05_05b
open FND05 SequenceTrees Lightface C05_01 FastCodes ResidualCodes
noncomputable section
universe u
attribute [local instance] PiNat.dist in
theorem baire : Expected.baire := by
  refine ⟨isClosed_univ, ?_, ?_⟩
  · intro F hF
    obtain ⟨k,hk⟩ := (hF.image (fun x => x 0)).exists_notMem
    refine ⟨fun _ => k, fun y hy => lt_of_not_ge fun h => hk ⟨y,hy,?_⟩⟩
    have hm : (fun _ : ℕ => k) ∈ PiNat.cylinder y 1 :=
      PiNat.mem_cylinder_iff_dist_le.mpr (by simpa using h)
    exact (PiNat.mem_cylinder_iff.mp hm 0 (by decide)).symm
  · intro L hL
    choose x hx using fun n => ((hL n).image (continuous_apply n)).finite_of_discrete.exists_notMem
    exact ⟨x,fun n h => hx n ⟨x,h,rfl⟩⟩

open D03_01
set_option maxHeartbeats 800000

private lemma cylinderArithmetic (z : Base) (p : Paths) (n : ℕ) :
    Arithmetic (m := 0) (r := 2) z (fun _ x => rows x ∈ PiNat.cylinder p n) := by
  have h : A (m := 0) (r := 2) z
      (fun a => ∀ i < n, rows a.2 i = p i) := by
    induction n with
    | zero =>
      exact (relA (z := z) (m := 0) (r := 2) Primrec.eq (C.const _ 0)
        (C.const _ 0)).iff fun a => by simp
    | succ n ih =>
      have digit (j : Fin 2) : A (m := 0) (r := 2) z (fun a => a.2 j n = p n j) :=
        relA Primrec.eq ((parts z 0 2 j).atIndex (C.const _ n)) (C.const _ _)
      apply (ih.and ((digit 0).and (digit 1))).iff
      intro a
      rw [Nat.forall_lt_succ_right]
      exact and_congr_right fun _ => ⟨fun h => funext fun j => by
        fin_cases j
        · exact h.1
        · exact h.2,fun e => ⟨congrFun e 0,congrFun e 1⟩⟩
  exact h

variable {Y : Type u} [TopologicalSpace Y] {z : Base} {D : Presented.Data Y}
    {T : Trees 0 1}

private lemma nodeSigma (ht : RecursiveFamily z T) (D : Presented.Data Y)
    (p : Paths) (n : ℕ) :
    Presented.Sigma11 z D {y | ∃ w, pack (Presented.canonical D y,w) ∈ body (T Fin.elim0) ∧
      pack (Presented.canonical D y,w) ∈ PiNat.cylinder p n} := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨k,_,hk⟩ := path 0 1
  have test : RecursiveTest (m := 1) (r := 2) z
      (fun a x => SequenceTrees.initial (rows x) (a 0) ∈ (T (Fin.tail a)).val) :=
    ⟨k e,hk z T e he⟩
  refine ⟨_,⟨_,Arith.conj (allArith (Arith.atom test)) (cylinderArithmetic z p n),
    fun _ _ => Iff.rfl⟩,fun y => ?_⟩
  simp only [Fin.cons_zero,Fin.tail_cons]
  rfl

private lemma cylinderInCover (S : SequenceTrees.Tree (Numbers 2))
    (h : (body S).Nonempty) (F : ℕ → Set (body S)) (hc : ∀ i, IsClosed (F i))
    (hu : ∀ q, ∃ i, q ∈ F i) :
    ∃ (i : ℕ) (p : body S) (n : ℕ), ∀ q : body S, q.val ∈ PiNat.cylinder p.val n → q ∈ F i := by
  let := (closedPaths S).isCompletelyMetrizableSpace
  let : Nonempty (body S) := h.to_subtype
  have e : ⋃ i, F i = Set.univ := Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr (hu q)
  obtain ⟨i,p,hp⟩ := nonempty_interior_of_iUnion_of_closed hc e
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F i))
  rw [← he] at hp
  obtain ⟨n,hn⟩ := PiNat.exists_disjoint_cylinder ho.isClosed_compl
    (x := p.val) (by exact fun h => h hp)
  refine ⟨i,p,n,fun q hq => interior_subset ?_⟩
  rw [← he]
  exact Classical.byContradiction fun h => Set.disjoint_left.mp hn h hq

private lemma repack (p : Paths) : pack (unpack p) = p := by
  funext i j
  fin_cases j <;> rfl

theorem cover : Expected.cover.{u} := by
  intro Y t z D hd B hb hL y hy
  obtain ⟨L,hl,eL⟩ := hL
  by_contra hmiss
  let R := remainder z D B
  have yr : y ∈ R := ⟨hy,hmiss⟩
  have hr := ResidualCodes.analytic z D hd B hb
  obtain ⟨⟨T,ht,eq⟩,_⟩ := D03_02.names z D hd R hr .canon
  let S := T Fin.elim0
  have repr (a : Baire) :
      (∃ x ∈ R, Presented.canonical D x = a) ↔ ∃ w, pack (a,w) ∈ body S := by
    have h := projectRows T Fin.elim0 (fun _ => a)
    rw [← eq] at h
    exact h
  obtain ⟨w,hw⟩ := (repr _).mp ⟨y,yr,rfl⟩
  have valid (q : body S) : ∃ x ∈ R, Presented.canonical D x = (unpack q.val).1 :=
    (repr _).mpr ⟨(unpack q.val).2,by rw [Prod.mk.eta,repack]; exact q.property⟩
  let name : body S → Set.range (Presented.canonical D) := fun q =>
    ⟨(unpack q.val).1,by obtain ⟨x,_,hx⟩ := valid q; exact ⟨x,hx⟩⟩
  obtain ⟨_,_,d,cd,inv⟩ := (FastCodes.topology D).2 (Presented.canonical D) (by simp)
  let f := d ∘ name
  have cf : Continuous f :=
    cd.comp ((unpackCont.comp continuous_subtype_val).fst.subtype_mk _)
  have fx (q : body S) (x : Y) (h : Presented.canonical D x = (unpack q.val).1) :
      f q = x := by
    have hn : name q = ⟨Presented.canonical D x,x,rfl⟩ := Subtype.ext h.symm
    exact (congrArg d hn).trans (inv x)
  have fr (q : body S) : f q ∈ R := by
    obtain ⟨x,hx,ex⟩ := valid q
    rw [fx q x ex]
    exact hx
  have : T2Space Y := by
    rw [← D.compatible]
    let := D.metric
    infer_instance
  have unionL (q : body S) : ∃ i, f q ∈ L i := by
    have h : f q ∈ B := (fr q).1
    rw [eL] at h
    exact Set.mem_iUnion.mp h
  obtain ⟨i,p,n,hp⟩ := cylinderInCover S ⟨_,hw⟩ (fun i => f ⁻¹' L i)
    (fun i => (hl i).isClosed.preimage cf) unionL
  apply ResidualCodes.escape z D hd B hb _ (nodeSigma ht D p.val n) _ _ (L i) (hl i)
    (by rw [eL]; exact Set.subset_iUnion L i)
  · rintro x ⟨v,hv,hn⟩
    let q : body S := ⟨_,hv⟩
    rw [← fx q x rfl]
    exact hp q hn
  · obtain ⟨x,_,ex⟩ := valid p
    refine ⟨x,(unpack p.val).2,?_⟩
    rw [ex,Prod.mk.eta,repack]
    exact ⟨p.property,PiNat.self_mem_cylinder _ _⟩
  · rintro x ⟨v,hv,_⟩
    let q : body S := ⟨_,hv⟩
    rw [← fx q x rfl]
    exact fr q

end
end PC2D1.FND06.C05_05b
