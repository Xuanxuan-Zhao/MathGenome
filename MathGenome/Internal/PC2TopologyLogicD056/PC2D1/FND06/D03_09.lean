import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EffScale

namespace PC2D1.FND06.D03_09
open FND05 Lightface SequenceTrees C05_01 C05_02 EffScale Filter
noncomputable section

theorem scale : Expected.scale := EffScale.scale

variable {A : Set Baire} {r : Labels} {z : Base}

theorem splitZip (x y : Baire) : columns 0 2 (zip x y) = ![x,y] :=
  (unpack (m := 0) Fin.elim0 (![x,y] : Reals 2)).2

theorem joinColumns (u : Baire) : real (columns 0 2 u) = u := by
  have h := repack 0 2 (by decide) u
  rw [show numbers (m := 0) u = Fin.elim0 from Subsingleton.elim _ _] at h
  exact h

theorem minimumEq {x y w n} (p : Minimum A r x n y) (q : Minimum A r x n w) :
    value r n (zip x y) = value r n (zip x w) :=
  le_antisymm (p.2 w q.1) (q.2 y p.1)

theorem simultaneous (s : Stable A r) (t : Nested A r) (x : Baire)
    (h : ∃ y, zip x y ∈ A) : ∃! y, sectionGraph A r x y := by
  obtain ⟨m,d⟩ := t x h
  choose y hy using m
  have fixed : ∀ n, ∀ᶠ i in atTop, value r n (zip x (y i)) = value r n (zip x (y n)) :=
    fun n => (eventually_ge_atTop n).mono fun i hi =>
      minimumEq (d n i hi _ (hy i)) (hy n)
  obtain ⟨u,hu,_,bound,digits⟩ := s (fun i => zip x (y i))
    (fun n => value r n (zip x (y n))) (fun i => (hy i).1) fixed
  have left : columns 0 2 u 0 = x := by
    funext j
    obtain ⟨_,_,p⟩ := digits (address 0 2 j 0)
    obtain ⟨i,_,e⟩ := p.exists
    exact e.symm.trans (congrFun (congrFun (splitZip x (y i)) 0) j)
  let v := columns 0 2 u 1
  have eq : zip x v = u := by
    have a : (![x,v] : Reals 2) = columns 0 2 u := by
      funext i
      fin_cases i
      · exact left.symm
      · rfl
    unfold zip
    rw [a,joinColumns]
  have hv : sectionGraph A r x v := by
    intro n
    unfold Minimum
    rw [eq]
    exact ⟨hu,fun w hw => (bound n).trans ((hy n).2 w hw)⟩
  refine ⟨v,hv,fun w hw => ?_⟩
  have e : zip x w = zip x v := funext fun i =>
    digit_eq (minimumEq (hw i) (hv i)) le_rfl
  have f := congrArg (columns 0 2) e
  rw [splitZip,splitZip] at f
  exact congrFun f 1

theorem graphPi (c : Comparisons z A r) :
    Pi11 (m := 0) (r := 2) z (fun _ x => sectionGraph A r (x 0) (x 1)) := by
  obtain ⟨_,_,_,_,_,_,weak⟩ := c
  have pair (j : Fin 3) : RC (ctx z 1 3) (fun b => zip (b.2 1) (b.2 j)) := by
    unfold zip
    apply combine
    intro i
    fin_cases i
    · exact parts z _ _ 1
    · exact parts z _ _ j
  have p := mapSigma (m := 1) (r := 3) weak (fun a _ => a)
    (fun _ x => ![zip (x 1) (x 2),zip (x 1) (x 0)]) (C.input _)
    (by
      apply combine
      intro i
      fin_cases i
      · exact pair 2
      · exact pair 0)
  apply sigmaEq (sigmaNum (C05_01.projection z _ p)).1
  intro a x
  simp only [sectionGraph,Minimum,not_forall]
  change (∃ n w, ¬ (zip (x 0) (x 1) ∈ A ∧ (zip (x 0) w ∉ A ∨
    value r n (zip (x 0) (x 1)) ≤ value r n (zip (x 0) w)))) ↔ _
  apply exists_congr
  intro n
  rw [← not_forall]
  simp only [← imp_iff_not_or, forall_and, forall_const]

theorem uniformization : Expected.uniformization := by
  intro z R h
  let A : Set Baire := {u | R (columns 0 2 u 0) (columns 0 2 u 1)}
  have equiv (x y) : zip x y ∈ A ↔ R x y := by
    simp [A,splitZip]
  have ha : Pi11 z (reals A) := by
    exact mapSigma (m := 0) (r := 1) h (fun a _ => a) (fun _ x => columns 0 2 (x 0))
      (C.input _) (by simp only [joinColumns]; exact parts z _ _ 0)
  obtain ⟨T,r,reg,c,s,t⟩ := EffScale.scale z A ha
  refine ⟨A,T,r,equiv,reg,c,s,t,graphPi c,?_,?_⟩
  · intro p hp
    exact (equiv p.1 p.2).mp ((show sectionGraph A r p.1 p.2 from hp) 0).1
  · rintro x ⟨y,hy⟩
    exact simultaneous s t x ⟨y,(equiv x y).mpr hy⟩

theorem leastDigit : Expected.leastDigit := by
  let u : ℕ → Baire := fun n i => if i = n then 1 else 0
  have mem (n) : (∀ i, u n i ≤ 1) ∧ ∃ i, u n i = 1 := by
    exact ⟨fun i => by unfold u; split <;> decide,n,by simp [u]⟩
  refine ⟨fun n => ⟨u n,mem n,fun i hi => if_neg hi.ne⟩,by simp,u,mem,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n hn =>
    (if_neg hn.ne : u n i = 0).symm)

end
end PC2D1.FND06.D03_09
