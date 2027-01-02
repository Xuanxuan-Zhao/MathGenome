import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HypClass

namespace PC2D1.FND05.C05_06
open Lightface SequenceTrees Oracle OracleBlocks C05_01 StringCodes FND04.PairData FND04.Pair
noncomputable section

theorem coanalytic : Expected.coanalytic := HypClass.coanalytic

private theorem outside (z : Base) : ∃ x, x ∉ C05_05.HYP z := by
  by_contra! h
  obtain ⟨f,hf⟩ := (HypClass.countable z).exists_surjective ⟨_, h (fun _ => 0)⟩
  let d : Baire := fun i => (f i).val i + 1
  obtain ⟨i,hi⟩ := hf ⟨d,h d⟩
  exact Nat.succ_ne_self _ (congrArg (fun x : C05_05.HYP z => x.val i) hi).symm

theorem firstProjection {z : Base} {x : Baire} (hx : x ∈ C05_05.HYP z) :
    (fun i => fstT (x i)) ∈ C05_05.HYP z := by
  obtain ⟨c,hc,hr,H,hh,e,he⟩ := (C05_05.reals z x).mp hx
  apply (C05_05.reals z _).mpr
  refine ⟨c,hc,hr,H,hh,?_⟩
  let E : Env ℕ := ⟨fun _ => JumpHierarchy.fullJoin z H,id⟩
  have h : C E x := (C.const E e).run (C.input E) he
  exact h.left.program

-- The witness occupies column zero in the projection normal form.
private def row (q : ℕ) : Numbers 2 := fun j => if j = 0 then sndT q else fstT q

private def paired (T : Trees 0 1) : SequenceTrees.Tree ℕ :=
  ⟨{s | s.map row ∈ (T Fin.elim0).val}, by
    rintro s _ ⟨u,rfl⟩ h
    exact (T Fin.elim0).property ⟨u.map row, List.map_append.symm⟩ h⟩

private def translate (q : ℕ) := recode (m := 0) (r := 1) Fin.elim0 ((decode q).map row)

private theorem translatePR : Primrec translate := by
  have h : Primrec row := Primrec.fin_curry.mpr
    (Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0))
      (sndT_pr.comp .fst) (fstT_pr.comp .fst))
  exact (recodePR 0 1).comp (.const Fin.elim0)
    (Primrec.list_map decode_pr (h.comp Primrec.snd).to₂)

private theorem membership (T : Trees 0 1) (q : ℕ) :
    q ∈ code '' (paired T).val ↔ translate q ∈ nodeSet T := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    unfold translate
    rw [decode_code]
    exact ⟨Fin.elim0,s.map row,hs,rfl⟩
  · rintro ⟨a,s,hs,eq⟩
    have ha : a = Fin.elim0 := Subsingleton.elim _ _
    subst a
    have e := congrArg (rest 0 1) eq
    change rest 0 1 (translate q) = rest 0 1 (recode (m := 0) (r := 1) Fin.elim0 s) at e
    rw [translate,restOk,restOk] at e
    refine ⟨decode q,?_,code_decode q⟩
    change (decode q).map row ∈ (T Fin.elim0).val
    rwa [e]

private theorem recursivePaired {z : Base} {T : Trees 0 1} (ht : RecursiveFamily z T) :
    RecursiveTree z (paired T) := by
  change turingLE (nodeSet T) (oracle z) at ht
  obtain ⟨e,he⟩ := ht
  let E : Env ℕ := ⟨fun _ => oracle z,id⟩
  have h : C E (fun q => characteristic (nodeSet T) (translate q)) :=
    (C.const E e).run ((C.input E).map translatePR) (fun q => he _)
  obtain ⟨d,hd⟩ := h.program
  refine ⟨d,fun q => ?_⟩
  have eq : characteristic (code '' (paired T).val) q =
      characteristic (nodeSet T) (translate q) := by
    unfold characteristic
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [bit,decide_eq_true_eq]
    exact membership T q
  rw [eq]
  exact hd q

private theorem pathIff (T : Trees 0 1) (y : Baire) :
    y ∈ body (paired T) ↔
      rows (Fin.cons (fun i => sndT (y i)) (fun _ : Fin 1 => fun i => fstT (y i)) :
        Reals 2) ∈ body (T Fin.elim0) := by
  apply forall_congr'
  intro n
  change (SequenceTrees.initial y n).map row ∈ (T Fin.elim0).val ↔ _
  have eq : (SequenceTrees.initial y n).map row =
      SequenceTrees.initial (rows (Fin.cons (fun i => sndT (y i))
        (fun _ : Fin 1 => fun i => fstT (y i)) : Reals 2)) n := by
    unfold SequenceTrees.initial
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i j
    cases j using Fin.cases <;> simp [row,rows]
  rw [eq]

theorem kleeneTree : Expected.kleeneTree := by
  intro z
  let P : Lightface.Relation 0 1 := fun _ x => x 0 ∉ C05_05.HYP z
  obtain ⟨T,ht,hp⟩ := (trees z P).mp (coanalytic z)
  have proj (x : Baire) : x ∉ C05_05.HYP z ↔
      ∃ w : Baire, rows (Fin.cons w (fun _ : Fin 1 => x) : Reals 2) ∈ body (T Fin.elim0) := by
    change P Fin.elim0 (fun _ => x) ↔ _
    rw [hp]
    rfl
  refine ⟨paired T,recursivePaired ht,?_,?_⟩
  · obtain ⟨x,hx⟩ := outside z
    obtain ⟨w,hw⟩ := (proj x).mp hx
    refine ⟨fun i => pairT (x i) (w i), (pathIff T _).mpr ?_⟩
    simpa only [Machine.left,Machine.right] using hw
  · intro y hy h
    exact (proj _).mpr ⟨_,(pathIff T y).mp hy⟩ (firstProjection h)

end
end PC2D1.FND05.C05_06
