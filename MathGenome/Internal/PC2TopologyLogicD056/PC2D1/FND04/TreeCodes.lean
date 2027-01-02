import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TreeCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BinaryTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorCompare

namespace PC2D1.FND04.TreeCodes
open Arithmetic PABase Graph HilbertSyntax PACollect FiniteRecords PARecCodes CantorCompare BinaryTrees
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
attribute [local simp] ez es ev eqn impn alln exn conjn len ltn negn disjn
variable {N : Model}

def treeStep (x r : N) :=
  sel x Z (S Z) (sel (pk (fst x) (snd x)) x
    (sel (PARecCodes.get r (fst x)) (S Z)
      (sel (PARecCodes.get r (snd x)) (S Z) (S Z) Z) Z) Z)

theorem gt : Good (@treeStep) :=
  chooseGood gx gz go1 (chooseGood (gp.comp gf gr) gx
    (chooseGood (gg.comp gy gf) go1 (chooseGood (gg.comp gy gr) go1 go1 gz) gz) gz)

def test (x : N) := treeStep x (hist gt x)
theorem gd : Good (fun _ x _ => test x) := gt.comp gx (gh gt)

def embStep (i r : N) :=
  let x := snd i
  let y := fst i
  sel (test x) (S Z) (sel (test y) (S Z)
    (sel x Z (S Z) (sel y Z Z
      (sel (PARecCodes.get r (pk (fst y) x)) (S Z) (S Z)
        (sel (PARecCodes.get r (pk (snd y) x)) (S Z) (S Z)
          (sel (PARecCodes.get r (pk (fst y) (fst x))) (S Z)
            (sel (PARecCodes.get r (pk (snd y) (snd x))) (S Z) (S Z) Z) Z))))) Z) Z

theorem ge : Good (@embStep) :=
  chooseGood (gd.comp gr gz) go1 (chooseGood (gd.comp gf gz) go1
    (chooseGood gr gz go1 (chooseGood gf gz gz
      (chooseGood (gg.comp gy (gp.comp (gf.comp gf gz) gr)) go1 go1
        (chooseGood (gg.comp gy (gp.comp (gr.comp gf gz) gr)) go1 go1
          (chooseGood (gg.comp gy (gp.comp (gf.comp gf gz) (gf.comp gr gz))) go1
            (chooseGood (gg.comp gy (gp.comp (gr.comp gf gz) (gr.comp gr gz))) go1 go1 gz) gz))))) gz) gz

def emb (x y : N) := embStep (pk y x) (hist ge (pk y x))
theorem gemb : Good (@emb) := ge.comp (gp.comp gy gx) ((gh ge).comp (gp.comp gy gx) gz)

def IsTree (x : N) := S Z = test x
def Fits (x y : N) := S Z = emb x y

theorem tBit (x : N) : Z = test x ∨ IsTree x := by
  unfold IsTree test treeStep sel
  split_ifs <;> simp

theorem eBit (x y : N) : Z = emb x y ∨ Fits x y := by
  unfold Fits emb
  simp only [embStep,sel,fstPk,sndPk]
  split_ifs <;> first | exact .inl rfl | exact .inr rfl

theorem tZero : IsTree (N := N) Z := by simp [IsTree,test,treeStep,sel]
theorem tPair (a b : N) : IsTree (pk a b) ↔ IsTree a ∧ IsTree b := by
  unfold IsTree test
  conv => lhs; rhs; rw [treeStep]
  simp only [fstPk,sndPk,sel,pk_ne,ite_false,ite_true,entry gt (pairBounds a b).1,
    entry gt (pairBounds a b).2]
  split_ifs <;> simp [eq_comm (a := S (Z : N)), *,(nz (M := N) Z).symm]

theorem tShape {x : N} (h : IsTree x) : x = Z ∨ ∃ a b, x = pk a b ∧ IsTree a ∧ IsTree b := by
  by_cases e : x = Z
  · exact .inl e
  have p : x = pk (fst x) (snd x) := by
    by_contra k
    simp [IsTree,test,treeStep,sel,e,Ne.symm k,nz] at h
  exact .inr ⟨_,_,p,(tPair _ _).mp (p ▸ h : IsTree (pk (fst x) (snd x)))⟩

theorem domain {x y : N} (h : Fits x y) : IsTree x ∧ IsTree y := by
  by_cases a : test x = S Z
  · by_cases b : test y = S Z
    · exact ⟨a.symm,b.symm⟩
    simp [Fits,emb,embStep,sel,b,nz] at h
  simp [Fits,emb,embStep,sel,a,nz] at h

theorem bottom (y : N) : Fits Z y ↔ IsTree y := by
  refine ⟨fun h => (domain h).2,fun h => ?_⟩
  simp [Fits,emb,embStep,sel,(show test (N := N) Z = S Z from tZero.symm),
    (show test y = S Z from h.symm)]

theorem noNode (a b : N) : ¬ Fits (pk a b) Z := by
  simp [Fits,emb,embStep,sel,pk_ne,nz]

theorem step (a b c d : N) (h : IsTree (pk a b)) (k : IsTree (pk c d)) :
    Fits (pk a b) (pk c d) ↔ Fits (pk a b) c ∨ Fits (pk a b) d ∨ Fits a c ∧ Fits b d := by
  unfold Fits emb
  conv => lhs; rhs; rw [embStep]
  simp only [fstPk,sndPk,sel,pk_ne,ite_false,ite_true,← show S Z = test (pk a b) from h,
    ← show S Z = test (pk c d) from k,
    entry ge (pkLt (pairBounds c d).1 (reflD (pk a b))),
    entry ge (pkLt (pairBounds c d).2 (reflD (pk a b))),
    entry ge (pkLt (pairBounds c d).1 (weakR (pairBounds a b).1)),
    entry ge (pkLt (pairBounds c d).2 (weakR (pairBounds a b).2))]
  split_ifs <;> simp [eq_comm (a := S (Z : N)), *,(nz (M := N) Z).symm]

local infixr:30 " ⟹ " => Formula.imp
local infixr:32 " ⋎ " => Formula.disj
local infix:50 " ≐ " => Formula.equal

theorem inclusion : ∀ x : N, OK x → IsTree x := by
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨d,_,hd⟩ := unaryGraph (fun _ => test) _ (fun _ => rfl) gd.rep
  refine strong (fun x : N => OK x → IsTree x)
    (yes a (v 1) ⟹ yes d (v 1)) ?_ ?_
  · intro ρ
    simp [yes,ha N,hd N,OK,IsTree]
  intro x ih hx
  rcases casesOK hx with rfl|⟨a,b,rfl⟩
  · exact tZero
  obtain ⟨ha,hb,_⟩ := (checkPair _ _).mp hx
  exact (tPair a b).mpr ⟨ih _ (pairBounds a b).1 ha,ih _ (pairBounds a b).2 hb⟩

theorem compareFits : ∀ y : N, OK y → ∀ x, OK x → Fits x y → x = y ∨ LTc x y := by
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨c,hc⟩ := cGraph
  obtain ⟨e,_,he⟩ := binaryGraph (@emb) _ (fun _ _ => rfl) gemb.rep
  refine strong (fun y : N => OK y → ∀ x, OK x → Fits x y → x = y ∨ LTc x y)
    (yes a (v 1) ⟹ .all 2 (yes a (v 2) ⟹ before e (v 2) (v 1) ⟹
      v 2 ≐ v 1 ⋎ before c (v 2) (v 1))) ?_ ?_
  · intro ρ
    simp [yes,before,ha N,hc N,he N,OK,Fits,LTc]
  intro y ih hy x hx h
  rcases casesOK hx with rfl|⟨s,t,rfl⟩
  · by_cases k : y = Z
    · exact .inl k.symm
    exact .inr ((first _).1.mpr k)
  rcases casesOK hy with rfl|⟨u,v,rfl⟩
  · exact (noNode _ _ h).elim
  obtain ⟨hs,ht,_⟩ := (checkPair _ _).mp hx
  obtain ⟨hu,hv,_⟩ := (checkPair _ _).mp hy
  have L := ih u (pairBounds u v).1 hu
  have R' := ih v (pairBounds u v).2 hv
  obtain ⟨lu,lv⟩ := subterm _ hy u v rfl
  rcases (step s t u v (inclusion _ hx) (inclusion _ hy)).mp h with l|r|⟨p,q⟩
  · rcases L _ hx l with eq|lt
    · exact .inr (by rw [eq]; exact lu)
    exact .inr (transC _ hx _ _ hu hy lt lu)
  · rcases R' _ hx r with eq|lt
    · exact .inr (by rw [eq]; exact lv)
    exact .inr (transC _ hx _ _ hv hy lt lv)
  rw [lexEq]
  rcases L _ hs p with rfl|lt
  · rcases R' _ ht q with rfl|lt
    · exact .inl rfl
    exact .inr (.inr ⟨rfl,lt⟩)
  exact .inr (.inl lt)

theorem injective : Function.Injective code := by
  intro s
  induction s with
  | leaf =>
    intro t h
    cases t with
    | leaf => rfl
    | node a b =>
        have k := (Pack.bounds (code a) (code b)).1
        change 0 = Pack.pack (code a) (code b) at h
        omega
  | node a b i j =>
    intro t h
    cases t with
    | leaf =>
      have k := (Pack.bounds (code a) (code b)).1
      change Pack.pack (code a) (code b) = 0 at h
      omega
    | node u v =>
      obtain ⟨l,r⟩ := Pack.injective (x := code a) (y := code b) (a := code u) (b := code v) h
      rw [i l,j r]

theorem codeTree (s : Tree) : IsTree (N := std) (code s) := by
  induction s with
  | leaf => exact tZero
  | node s t i j =>
    erw [code,← Update.packStd,tPair]
    exact ⟨i,j⟩

theorem recoverTree (x : Nat) : IsTree (N := std) x → ∃ s, code s = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro h
    rcases tShape h with e|⟨a,b,e,ha,hb⟩
    · exact ⟨.leaf,e.symm⟩
    have q : x = Pack.pack a b := e.trans (Update.packStd a b)
    rw [q] at ih ⊢
    obtain ⟨s,hs⟩ := ih a (Pack.bounds a b).1 ha
    obtain ⟨t,ht⟩ := ih b (Pack.bounds a b).2 hb
    exact ⟨.node s t,by rw [code,hs,ht]⟩

theorem matchesTree (s t : Tree) : Fits (N := std) (code s) (code t) ↔ Embeds s t := by
  induction t generalizing s with
  | leaf =>
    cases s with
    | leaf => exact iff_of_true ((bottom _).mpr tZero) (leaf_embeds _)
    | node a b =>
      erw [code,code,← Update.packStd]
      exact iff_of_false (noNode _ _) (node_not_embeds_leaf _ _)
  | node u v i j =>
    cases s with
    | leaf => exact iff_of_true ((bottom _).mpr (codeTree _)) (leaf_embeds _)
    | node a b =>
      have h := codeTree (.node a b)
      have k := codeTree (.node u v)
      erw [code,← Update.packStd] at h
      erw [code,← Update.packStd] at k
      rw [node_embeds_node,← i,← j,← i,← j]
      erw [code,code,← Update.packStd,← Update.packStd]
      exact step _ _ _ _ h k

def rows (n : N) := hist ge (S (pk n n))
def trees (n : N) := hist gt (S n)
theorem grows : Good (fun _ n _ => rows n) :=
  (gh ge).comp (gs.comp (gp.comp gx gx) gz) gz
theorem gtrees : Good (fun _ n _ => trees n) := (gh gt).comp gs gz

theorem rules {g c a d e h k : F}
    (hg : V (@PARecCodes.get) g) (hc : V (@cmp) c) (ha : U (fun _ => check) a)
    (hd : U (fun _ => test) d) (he : V (@emb) e)
    (hh : U (fun _ => rows) h) (hk : U (fun _ => trees) k) : Rules g c a d e h k := by
  constructor
  · intro n x t z
    apply validOf
    intro M ρ
    simp only [impn,len,hk M,equivSat,hg M,hd M]
    intro hx ht
    rw [ht,trees,entry gt (succD.mpr hx)]
    rfl
  · intro n x y t z
    apply validOf
    intro M ρ
    simp only [impn,len,hh M,equivSat,hg M,he M,evalPair]
    intro hx hy ht
    rw [ht,rows,entry ge (succD.mpr (pkLe hy hx))]
    rfl
  · intro x
    apply validOf
    intro M ρ
    simp only [yes,disjn,hd M,ez,es]
    exact tBit _
  · intro x y
    apply validOf
    intro M ρ
    simp only [before,disjn,he M,ez,es]
    exact eBit _ _
  · apply validOf
    intro M ρ
    simp only [yes,hd M,ez,es]
    exact tZero
  · intro x y
    apply validOf
    intro M ρ
    simp only [equivSat,yes,hd M,evalPair,conjn,ez,es]
    exact tPair _ _
  · apply validOf
    intro M ρ
    simp [yes,hd M]
    exact tShape
  · intro x y
    apply validOf
    intro M ρ
    simp only [impn,yes,before,hd M,he M,conjn,ez,es]
    exact domain
  · intro y
    apply validOf
    intro M ρ
    simp only [equivSat,yes,before,hd M,he M,ez,es]
    exact bottom _
  · intro x t
    apply validOf
    intro M ρ
    simp only [negn,before,he M,evalPair,ez,es]
    exact noNode _ _
  · intro x t y u
    apply validOf
    intro M ρ
    simp only [impn,equivSat,yes,before,hd M,he M,evalPair,disjn,conjn,ez,es]
    exact step _ _ _ _
  · intro x
    apply validOf
    intro M ρ
    simp only [impn,yes,ha M,hd M,ez,es]
    exact inclusion _
  · intro x y
    apply validOf
    intro M ρ
    simp only [impn,yes,before,ha M,he M,hc M,disjn,eqn,ez,es]
    exact fun hx hy => compareFits _ hy _ hx

theorem treeCodes : TreeCodes.expected := by
  obtain ⟨l,ul,hl⟩ := unaryGraph (@fst) Pack.left (fun x => (decodeStd x).1) gf.rep
  obtain ⟨r,ur,hr⟩ := unaryGraph (@snd) Pack.right (fun x => (decodeStd x).2) gr.rep
  obtain ⟨g,ug,hg⟩ := binaryGraph (@PARecCodes.get) Records.read getStd gg.rep
  obtain ⟨c,uc,hc⟩ := binaryGraph (@cmp) _ cmpStd gcmp.rep
  obtain ⟨a,ua,ha⟩ := unaryGraph (fun _ => check) _ checkStd gcheck.rep
  obtain ⟨b,ub,hb⟩ := unaryGraph (fun _ => square) _ (fun _ => rfl) squareGood.rep
  obtain ⟨f,uf,hf⟩ := unaryGraph (fun _ => line) _ (fun _ => rfl) lineGood.rep
  obtain ⟨d,ud,hd⟩ := unaryGraph (fun _ => test) _ (fun _ => rfl) gd.rep
  obtain ⟨e,ue,he⟩ := binaryGraph (@emb) _ (fun _ _ => rfl) gemb.rep
  obtain ⟨h,uh,hh⟩ := unaryGraph (fun _ => rows) _ (fun _ => rfl) grows.rep
  obtain ⟨k,uk,hk⟩ := unaryGraph (fun _ => trees) _ (fun _ => rfl) gtrees.rep
  refine ⟨injective,l,r,g,c,a,b,f,d,e,h,k,_,_,_,_,_,_,ul,ur,ug,uc,ua,
    squareGood.pr.comp .id (.const 0),lineGood.pr.comp .id (.const 0),ub,uf,
    tableLaws hl hr hg hc ha hb hf,gd.pr.comp .id (.const 0),gemb.pr,
    grows.pr.comp .id (.const 0),gtrees.pr.comp .id (.const 0),ud,ue,uh,uk,
    rules hg hc ha hd he hh hk,?_,?_,?_,?_⟩
  · intro x
    exact (tBit (N := std) x).imp Eq.symm Eq.symm
  · intro x y
    exact (eBit (N := std) x y).imp Eq.symm Eq.symm
  · intro x
    constructor
    · exact fun h => recoverTree x h.symm
    rintro ⟨s,rfl⟩
    exact Eq.symm (codeTree s)
  · intro x y
    constructor
    · intro w
      have m : Fits (N := std) x y := w.symm
      obtain ⟨s,rfl⟩ := recoverTree x (domain m).1
      obtain ⟨t,rfl⟩ := recoverTree y (domain m).2
      exact ⟨s,t,rfl,rfl,(matchesTree s t).mp m⟩
    rintro ⟨s,t,rfl,rfl,w⟩
    exact Eq.symm ((matchesTree s t).mpr w)

end
end PC2D1.FND04.TreeCodes
